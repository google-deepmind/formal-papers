/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Sandpile.Duality
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Subdivided Banana Multigraphs, Spanning Trees, and Cyclic Jacobians

This module formalizes the `s`-subdivided banana multigraph `B_s` on two poles `v₀, v₁` joined by
`m` paths of positive lengths `s : Fin m → ℕ` (`0 < s i`), proves its looplessness,
connectedness (`0 < m`), and simplicity (`∀ i, 2 ≤ s i`), establishes an explicit bijection for
its spanning-tree edge sets yielding `τ(B_s) = ∑ i, ∏ j ≠ i, s j`, constructs the integer
potential function `bananaPotential` whose reduced Laplacian equals `-τ(B_s) • (v₀ - v₁)`,
derives the branch-generator presentation of `SandpileGroup`, proves the potential formula for the
canonical sandpile pairing, and establishes the cyclic Jacobian and monodromy-pairing proposition
of Gaudet--Jensen--Ranganathan--Wawrykow--Weisman (2018): when `∑ i, b_i = p^r` with `p` prime
and `gcd(s i, p) = 1` for all `i`, `v₀ - v₁` generates a cyclic sandpile group isomorphic to
`ZMod (p ^ r)` with monodromy pairing `⟨x, y⟩ = ((∏ i, s i) * x * y / p ^ r) mod ℤ`.

## Main declarations

- `Sandpile.BananaVertex`, `Sandpile.bananaPoleZero`, `Sandpile.bananaPoleOne`,
  `Sandpile.bananaBranchVertex`, `Sandpile.BananaEdge`, `Sandpile.bananaPathEndpoint`,
  `Sandpile.subdividedBananaGraph`, `Sandpile.subdividedBananaGraph_connected`,
  `Sandpile.simple_subdividedBananaGraph`.
- `Sandpile.bananaBranchWeight`, `Sandpile.bananaSpanningTreeEdgeSet`,
  `Sandpile.mem_spanningTreeSets_subdividedBananaGraph_iff`, `Sandpile.bananaSpanningTreeEquiv`,
  `Sandpile.spanningTreeCount_subdividedBananaGraph`.
- `Sandpile.bananaSink`, `Sandpile.bananaPoleZeroNonSink`, `Sandpile.bananaBranchVertexNonSink`,
  `Sandpile.bananaPathEndpointNonSink`, `Sandpile.bananaPoleDiff`, `Sandpile.bananaPotential`,
  `Sandpile.reducedLaplacianMatrix_mulVec_bananaPotential`, `Sandpile.bananaPotentialEval`,
  `Sandpile.bananaPotentialToZMod`, `Sandpile.bananaBranchGen`,
  `Sandpile.smul_bananaBranchGen_eq_poleDiff`, `Sandpile.sum_bananaBranchGen_eq_zero`,
  `Sandpile.sandpileGroup_subdividedBananaGraph_span`.
- `Sandpile.bananaMonodromyPairing`, `Sandpile.bananaPotential_pairing_eq`,
  `Sandpile.pos_of_sum_bananaBranchWeight_eq_prime_pow`,
  `Sandpile.bananaSandpileGroupEquivZMod`,
  `Sandpile.subdividedBananaGraph_isAddCyclic`,
  `Sandpile.subdividedBananaGraph_pairing_formula`, `Sandpile.bananaMonodromyPairing_formula`.
- `Sandpile.bananaOneTwoLengths`, `Sandpile.bananaOneTwo_witness`,
  `Sandpile.bananaThreeThreeThreeLengths`, `Sandpile.bananaThreeThreeThree_witness`.

## References

* Krisztián Dsupin, Szabolcs Tengely, *Discrete logarithm problem in some families of sandpile
  groups*, arXiv:2011.08296 (2020) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped Graph

namespace Sandpile

/-! ### 1. Vertex and Edge Types and the Subdivided Banana Multigraph -/

section GraphDefinition

variable {m : ℕ} (s : Fin m → ℕ)

/-- Vertices of `B_s`: poles `v₀, v₁` (`Fin 2`) and `s i - 1` internal vertices per branch. -/
abbrev BananaVertex : Type := Fin 2 ⊕ Σ i : Fin m, Fin (s i - 1)

/-- The initial pole `v₀` of `B_s`. -/
def bananaPoleZero : BananaVertex s := Sum.inl 0

/-- The terminal pole `v₁` of `B_s`. -/
def bananaPoleOne : BananaVertex s := Sum.inl 1

/-- The `(k + 1)`-st internal vertex on branch `i` of `B_s`, ordered from `v₀` toward `v₁`. -/
def bananaBranchVertex (i : Fin m) (k : Fin (s i - 1)) : BananaVertex s := Sum.inr ⟨i, k⟩

theorem bananaPoleZero_def : bananaPoleZero s = Sum.inl 0 := (rfl)

theorem bananaPoleOne_def : bananaPoleOne s = Sum.inl 1 := (rfl)

theorem bananaBranchVertex_def (i : Fin m) (k : Fin (s i - 1)) :
    bananaBranchVertex s i k = Sum.inr ⟨i, k⟩ := (rfl)

@[simp] theorem bananaPoleZero_ne_bananaPoleOne : bananaPoleZero s ≠ bananaPoleOne s := by
  simp [bananaPoleZero_def, bananaPoleOne_def]

@[simp] theorem bananaPoleOne_ne_bananaPoleZero : bananaPoleOne s ≠ bananaPoleZero s :=
  (bananaPoleZero_ne_bananaPoleOne s).symm

@[simp] theorem bananaPoleZero_ne_bananaBranchVertex (i : Fin m) (k : Fin (s i - 1)) :
    bananaPoleZero s ≠ bananaBranchVertex s i k := by
  simp [bananaPoleZero_def, bananaBranchVertex_def]

@[simp] theorem bananaBranchVertex_ne_bananaPoleZero (i : Fin m) (k : Fin (s i - 1)) :
    bananaBranchVertex s i k ≠ bananaPoleZero s :=
  (bananaPoleZero_ne_bananaBranchVertex s i k).symm

@[simp] theorem bananaPoleOne_ne_bananaBranchVertex (i : Fin m) (k : Fin (s i - 1)) :
    bananaPoleOne s ≠ bananaBranchVertex s i k := by
  simp [bananaPoleOne_def, bananaBranchVertex_def]

@[simp] theorem bananaBranchVertex_ne_bananaPoleOne (i : Fin m) (k : Fin (s i - 1)) :
    bananaBranchVertex s i k ≠ bananaPoleOne s := (bananaPoleOne_ne_bananaBranchVertex s i k).symm

@[simp, grind =] theorem bananaBranchVertex_inj_same (i : Fin m) (k l : Fin (s i - 1)) :
    bananaBranchVertex s i k = bananaBranchVertex s i l ↔ k = l := by
  simp [bananaBranchVertex_def]

theorem bananaBranchVertex_ne_of_ne {i j : Fin m} (hij : i ≠ j) (k : Fin (s i - 1))
    (l : Fin (s j - 1)) : bananaBranchVertex s i k ≠ bananaBranchVertex s j l := by
  simp [bananaBranchVertex_def, hij]

theorem bananaVertex_eq_cases {s : Fin m → ℕ} (v : BananaVertex s) :
    v = bananaPoleZero s ∨ v = bananaPoleOne s ∨
      ∃ (i : Fin m) (k : Fin (s i - 1)), v = bananaBranchVertex s i k := by
  rcases v with x | ⟨i, k⟩
  · fin_cases x <;> [exact Or.inl (bananaPoleZero_def s).symm;
      exact Or.inr (Or.inl (bananaPoleOne_def s).symm)]
  · exact Or.inr (Or.inr ⟨i, k, (bananaBranchVertex_def s i k).symm⟩)

/-- Edges of `B_s`: `s i` edges along each branch `i`. -/
abbrev BananaEdge : Type := Σ i : Fin m, Fin (s i)

variable (hs : ∀ i, 0 < s i)

/-- The `k`-th vertex along branch `i` (`0 ↦ v₀`, `1 ≤ k < s i ↦ internal`, `k ≥ s i ↦ v₁`). -/
def bananaPathEndpoint (_hs : ∀ i, 0 < s i) (i : Fin m) (k : ℕ) : BananaVertex s :=
  if hk0 : k = 0 then bananaPoleZero s
  else if hk : k < s i then bananaBranchVertex s i ⟨k - 1, by omega⟩
  else bananaPoleOne s

theorem bananaPathEndpoint_def (i : Fin m) (k : ℕ) : bananaPathEndpoint s hs i k =
    if hk0 : k = 0 then bananaPoleZero s
    else if hk : k < s i then bananaBranchVertex s i ⟨k - 1, by omega⟩
    else bananaPoleOne s := (rfl)

@[simp, grind =] theorem bananaPathEndpoint_zero (i : Fin m) :
    bananaPathEndpoint s hs i 0 = bananaPoleZero s := by simp [bananaPathEndpoint_def]

@[simp, grind =] theorem bananaPathEndpoint_of_ge (i : Fin m) {k : ℕ} (hk : s i ≤ k) :
    bananaPathEndpoint s hs i k = bananaPoleOne s := by
  have := hs i; simp [bananaPathEndpoint_def, show k ≠ 0 by omega, show ¬ k < s i by omega]

@[grind =] theorem bananaPathEndpoint_self (i : Fin m) :
    bananaPathEndpoint s hs i (s i) = bananaPoleOne s := bananaPathEndpoint_of_ge s hs i le_rfl

theorem bananaPathEndpoint_of_pos_lt (i : Fin m) {k : ℕ} (hk0 : 0 < k) (hki : k < s i) :
    bananaPathEndpoint s hs i k = bananaBranchVertex s i ⟨k - 1, by omega⟩ := by
  simp [bananaPathEndpoint_def, hk0.ne', hki]

theorem bananaPathEndpoint_succ_of_lt (i : Fin m) {k : ℕ} (hk : k + 1 < s i) :
    bananaPathEndpoint s hs i (k + 1) = bananaBranchVertex s i ⟨k, by omega⟩ := by
  simpa using bananaPathEndpoint_of_pos_lt s hs i (Nat.succ_pos k) hk

theorem bananaPathEndpoint_injOn (i : Fin m) {k l : ℕ} (hk : k ≤ s i) (hl : l ≤ s i) :
    bananaPathEndpoint s hs i k = bananaPathEndpoint s hs i l ↔ k = l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [bananaPathEndpoint_def, bananaPathEndpoint_def] at h
  simp only [bananaPoleZero_def, bananaPoleOne_def, bananaBranchVertex_def] at h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, true_and,
    heq_eq_eq, Fin.ext_iff, Fin.isValue, zero_ne_one, one_ne_zero] at h <;> omega

theorem bananaPathEndpoint_ne_of_ne_branch {i j : Fin m} (hij : i ≠ j) {k : ℕ}
    (hk0 : 0 < k) (hki : k < s i) (l : ℕ) :
    bananaPathEndpoint s hs i k ≠ bananaPathEndpoint s hs j l := by
  rw [bananaPathEndpoint_of_pos_lt s hs i hk0 hki, bananaPathEndpoint_def]
  simp only [bananaPoleZero_def, bananaPoleOne_def, bananaBranchVertex_def]
  split_ifs <;> simp [hij]

theorem bananaPathEndpoint_ne_succ (i : Fin m) {k : ℕ} (hk : k < s i) :
    bananaPathEndpoint s hs i k ≠ bananaPathEndpoint s hs i (k + 1) :=
  fun h ↦ by have := (bananaPathEndpoint_injOn s hs i (by omega) hk).mp h; omega

/-- The `s`-subdivided banana multigraph `B_s` on `BananaVertex s` and `BananaEdge s`. -/
def subdividedBananaGraph : Graph (BananaVertex s) (BananaEdge s) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    let u := bananaPathEndpoint s hs e.1 e.2.val; let v := bananaPathEndpoint s hs e.1 (e.2.val + 1)
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink _ := ⟨fun _ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp, grind =] theorem subdividedBananaGraph_vertexSet :
    V(subdividedBananaGraph s hs) = Set.univ := (rfl)

@[simp, grind =] theorem subdividedBananaGraph_edgeSet :
    E(subdividedBananaGraph s hs) = Set.univ := (rfl)

@[simp, grind =] theorem subdividedBananaGraph_isLink (e : BananaEdge s) (x y : BananaVertex s) :
    (subdividedBananaGraph s hs).IsLink e x y ↔
      (x = bananaPathEndpoint s hs e.1 e.2.val ∧ y = bananaPathEndpoint s hs e.1 (e.2.val + 1)) ∨
      (x = bananaPathEndpoint s hs e.1 (e.2.val + 1) ∧ y = bananaPathEndpoint s hs e.1 e.2.val) :=
  Iff.rfl

theorem subdividedBananaGraph_inc_iff (e : BananaEdge s) (x : BananaVertex s) :
    (subdividedBananaGraph s hs).Inc e x ↔
      x = bananaPathEndpoint s hs e.1 e.2.val ∨ x = bananaPathEndpoint s hs e.1 (e.2.val + 1) :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.1),
   fun h ↦ h.elim (fun hx ↦ ⟨_, Or.inl ⟨hx, rfl⟩⟩) (fun hx ↦ ⟨_, Or.inr ⟨hx, rfl⟩⟩)⟩

/-- Finite-type instance on `V(subdividedBananaGraph s hs)`. -/
instance instFintypeVertexSetSubdividedBananaGraph : Fintype V(subdividedBananaGraph s hs) :=
  inferInstanceAs (Fintype (Set.univ : Set (BananaVertex s)))

/-- Finite-type instance on `E(subdividedBananaGraph s hs)`. -/
instance instFintypeEdgeSetSubdividedBananaGraph : Fintype E(subdividedBananaGraph s hs) :=
  inferInstanceAs (Fintype (Set.univ : Set (BananaEdge s)))

/-- Looplessness instance for `subdividedBananaGraph s hs`. -/
instance instLooplessSubdividedBananaGraph : (subdividedBananaGraph s hs).Loopless where
  not_isLoopAt e _ h := by
    rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact bananaPathEndpoint_ne_succ s hs e.1 e.2.isLt h2
    · exact bananaPathEndpoint_ne_succ s hs e.1 e.2.isLt h2.symm

private lemma bananaPath_reachable_interval {T : Set (BananaEdge s)} (j : Fin m) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → b ≤ s j →
      (∀ t, a ≤ t → t < b → ∀ ht : t < s j, ⟨j, ⟨t, ht⟩⟩ ∈ T) →
      ((subdividedBananaGraph s hs).restrict T).Reachable
        (bananaPathEndpoint s hs j a) (bananaPathEndpoint s hs j b)
  | 0, hab, _, _ => by
    have ha : a = 0 := by omega
    subst ha; exact Graph.Reachable.refl (Set.mem_univ _)
  | b + 1, hab, hbs, hT => by
    by_cases heq : a = b + 1
    · subst heq; exact Graph.Reachable.refl (Set.mem_univ _)
    · exact (bananaPath_reachable_interval j a b (by omega) (by omega)
        fun t ht1 ht2 ↦ hT t ht1 (by omega)).trans
        (Graph.IsLink.reachable ⟨hT b (by omega) (Nat.lt_succ_self b) hbs, Or.inl ⟨rfl, rfl⟩⟩)

/-- When `0 < m`, `subdividedBananaGraph s hs` is connected. -/
theorem subdividedBananaGraph_connected (hm : 0 < m) :
    (subdividedBananaGraph s hs).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨bananaPoleZero s, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have hreach : ∀ {j b}, b ≤ s j → (subdividedBananaGraph s hs).Reachable (bananaPoleZero s)
      (bananaPathEndpoint s hs j b) := fun {j b} hb ↦ by
    have hr := bananaPath_reachable_interval s hs (T := Set.univ) j 0 b (Nat.zero_le _) hb
      fun _ _ _ _ ↦ Set.mem_univ _
    rw [bananaPathEndpoint_zero] at hr; exact hr.mono Graph.restrict_le
  have h0 : ∀ z, (subdividedBananaGraph s hs).Reachable (bananaPoleZero s) z := fun z ↦ by
    rcases bananaVertex_eq_cases z with rfl | rfl | ⟨i, k, rfl⟩
    · exact Graph.Reachable.refl (Set.mem_univ _)
    · have hr := hreach (j := ⟨0, hm⟩) le_rfl; rwa [bananaPathEndpoint_self] at hr
    · have hr := hreach (j := i) (b := k.val + 1) (by omega)
      rwa [bananaPathEndpoint_succ_of_lt s hs i (by omega)] at hr
  exact (h0 x).symm.trans (h0 y)

private lemma eq_branch_of_isLink (hs2 : ∀ i, 2 ≤ s i) {i j : Fin m} {k : Fin (s i)}
    {l : Fin (s j)} {x y : BananaVertex s}
    (he : x = bananaPathEndpoint s hs i k.val ∧ y = bananaPathEndpoint s hs i (k.val + 1))
    (hf : (subdividedBananaGraph s hs).IsLink ⟨j, l⟩ x y) : i = j := by
  by_contra hne; rcases he with ⟨rfl, rfl⟩; have hsi := hs2 i
  rcases hf with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> by_cases hk0 : k.val = 0
  · exact bananaPathEndpoint_ne_of_ne_branch s hs hne (Nat.succ_pos _) (by omega) (l.val + 1) hy
  · exact bananaPathEndpoint_ne_of_ne_branch s hs hne (Nat.pos_of_ne_zero hk0) k.isLt l.val hx
  · exact bananaPathEndpoint_ne_of_ne_branch s hs hne (Nat.succ_pos _) (by omega) l.val hy
  · exact bananaPathEndpoint_ne_of_ne_branch s hs hne (Nat.pos_of_ne_zero hk0) k.isLt (l.val + 1) hx

/-- If every branch has length at least `2`, then `subdividedBananaGraph s hs` is simple. -/
theorem simple_subdividedBananaGraph (hs2 : ∀ i, 2 ≤ s i) :
    (subdividedBananaGraph s hs).Simple where
  toLoopless := instLooplessSubdividedBananaGraph s hs
  eq_of_isLink := by
    rintro ⟨i, k⟩ ⟨j, l⟩ x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hf
    · obtain rfl := eq_branch_of_isLink s hs hs2 ⟨rfl, rfl⟩ hf
      rcases hf with ⟨hx, _⟩ | ⟨hx, hy⟩
      · exact congrArg (Sigma.mk i) <|
          Fin.ext ((bananaPathEndpoint_injOn s hs i k.isLt.le l.isLt.le).mp hx)
      · have := (bananaPathEndpoint_injOn s hs i k.isLt.le l.isLt).mp hx
        have := (bananaPathEndpoint_injOn s hs i k.isLt l.isLt.le).mp hy; omega
    · obtain rfl := eq_branch_of_isLink s hs hs2 ⟨rfl, rfl⟩ hf.symm
      rcases hf with ⟨hx, hy⟩ | ⟨_, hy⟩
      · have := (bananaPathEndpoint_injOn s hs i k.isLt l.isLt.le).mp hx
        have := (bananaPathEndpoint_injOn s hs i k.isLt.le l.isLt).mp hy; omega
      · exact congrArg (Sigma.mk i) <|
          Fin.ext ((bananaPathEndpoint_injOn s hs i k.isLt.le l.isLt.le).mp hy)

end GraphDefinition

/-! ### 2. Spanning-Tree Characterization and Counting Formula -/

section SpanningTrees

variable {m : ℕ} (s : Fin m → ℕ)

/-- The branch weight `b_i = ∏_{j ≠ i} s_j` for branch `i : Fin m`. -/
def bananaBranchWeight (i : Fin m) : ℕ := ∏ j ∈ Finset.univ.erase i, s j

theorem bananaBranchWeight_def (i : Fin m) :
    bananaBranchWeight s i = ∏ j ∈ Finset.univ.erase i, s j := (rfl)

theorem mul_bananaBranchWeight (i : Fin m) : s i * bananaBranchWeight s i = ∏ j : Fin m, s j := by
  rw [bananaBranchWeight_def]; exact Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)

theorem bananaBranchWeight_pos (hs : ∀ j, 0 < s j) (i : Fin m) : 0 < bananaBranchWeight s i := by
  rw [bananaBranchWeight_def]; exact Finset.prod_pos fun j _ ↦ hs j

/-- Spanning-tree edge set keeping all of branch `i` and omitting `⟨j, f j⟩` on each `j ≠ i`. -/
def bananaSpanningTreeEdgeSet (i : Fin m) (f : ∀ j : {j : Fin m // j ≠ i}, Fin (s j)) :
    Set (BananaEdge s) := {e : BananaEdge s | ∀ h : e.1 ≠ i, e.2 ≠ f ⟨e.1, h⟩}

theorem bananaSpanningTreeEdgeSet_def (i : Fin m) (f : ∀ j : {j : Fin m // j ≠ i}, Fin (s j)) :
    bananaSpanningTreeEdgeSet s i f =
      {e : BananaEdge s | ∀ h : e.1 ≠ i, e.2 ≠ f ⟨e.1, h⟩} := (rfl)

@[simp, grind =] theorem mem_bananaSpanningTreeEdgeSet_iff (i : Fin m)
    (f : ∀ j : {j : Fin m // j ≠ i}, Fin (s j)) (e : BananaEdge s) :
    e ∈ bananaSpanningTreeEdgeSet s i f ↔ ∀ h : e.1 ≠ i, e.2 ≠ f ⟨e.1, h⟩ := by
  rw [bananaSpanningTreeEdgeSet_def]; rfl

variable (hs : ∀ i, 0 < s i)

private lemma subdividedBananaGraph_ncard_eq :
    V(subdividedBananaGraph s hs).ncard = 2 + ∑ j : Fin m, (s j - 1) ∧
      (∑ j : Fin m, s j) = (∑ j : Fin m, (s j - 1)) + m := by
  refine ⟨?_, ?_⟩
  · rw [subdividedBananaGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]; simp
  · calc ∑ j : Fin m, s j = ∑ j : Fin m, ((s j - 1) + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by have := hs j; omega
      _ = (∑ j : Fin m, (s j - 1)) + m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

private lemma bananaSpanningTreeEdgeSet_connected (i : Fin m)
    (f : ∀ j : {j : Fin m // j ≠ i}, Fin (s j)) :
    ((subdividedBananaGraph s hs).restrict (bananaSpanningTreeEdgeSet s i f)).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨bananaPoleZero s, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have hfull : ∀ {b}, b ≤ s i →
      ((subdividedBananaGraph s hs).restrict (bananaSpanningTreeEdgeSet s i f)).Reachable
        (bananaPoleZero s) (bananaPathEndpoint s hs i b) := fun {b} hb ↦ by
    have hr := bananaPath_reachable_interval s hs (T := bananaSpanningTreeEdgeSet s i f)
      i 0 b (Nat.zero_le _) hb fun _ _ _ _ h ↦ (h rfl).elim
    rwa [bananaPathEndpoint_zero] at hr
  have h01 : ((subdividedBananaGraph s hs).restrict (bananaSpanningTreeEdgeSet s i f)).Reachable
      (bananaPoleZero s) (bananaPoleOne s) := by
    have hr := hfull le_rfl; rwa [bananaPathEndpoint_self] at hr
  have h0 : ∀ z : BananaVertex s,
      ((subdividedBananaGraph s hs).restrict (bananaSpanningTreeEdgeSet s i f)).Reachable
        (bananaPoleZero s) z := fun z ↦ by
    rcases bananaVertex_eq_cases z with rfl | rfl | ⟨j, k, rfl⟩
    · exact Graph.Reachable.refl (Set.mem_univ _)
    · exact h01
    · by_cases hji : j = i
      · subst hji; have hr := hfull (b := k.val + 1) (by omega)
        rwa [bananaPathEndpoint_succ_of_lt s hs j (by omega)] at hr
      · by_cases hle : k.val + 1 ≤ (f ⟨j, hji⟩).val
        · have hr := bananaPath_reachable_interval s hs (T := bananaSpanningTreeEdgeSet s i f)
            j 0 (k.val + 1) (Nat.zero_le _) (by omega) fun t _ htb ht _ hval ↦ by
              have : t = (f ⟨j, hji⟩).val := congrArg Fin.val hval; omega
          rwa [bananaPathEndpoint_zero, bananaPathEndpoint_succ_of_lt s hs j (by omega)] at hr
        · have hr := bananaPath_reachable_interval s hs (T := bananaSpanningTreeEdgeSet s i f)
            j (k.val + 1) (s j) (by omega) le_rfl fun t hat _ ht _ hval ↦ by
              have : t = (f ⟨j, hji⟩).val := congrArg Fin.val hval; omega
          rw [bananaPathEndpoint_succ_of_lt s hs j (by omega), bananaPathEndpoint_self] at hr
          exact h01.trans hr.symm
  exact (h0 x).symm.trans (h0 y)

private lemma bananaSpanningTreeEdgeSet_mem (i : Fin m)
    (f : ∀ j : {j : Fin m // j ≠ i}, Fin (s j)) :
    bananaSpanningTreeEdgeSet s i f ∈ (subdividedBananaGraph s hs).spanningTreeSets := by
  refine (Graph.mem_spanningTreeSets_iff_connected_and_ncard).mpr
    ⟨fun _ _ ↦ Set.mem_univ _, bananaSpanningTreeEdgeSet_connected s hs i f, ?_⟩
  obtain ⟨hV, hS⟩ := subdividedBananaGraph_ncard_eq s hs
  have hcompl_eq : (bananaSpanningTreeEdgeSet s i f)ᶜ =
      Set.range (fun j : {j : Fin m // j ≠ i} ↦ (⟨j.val, f j⟩ : BananaEdge s)) := by
    ext ⟨j, k⟩; simp only [Set.mem_compl_iff, mem_bananaSpanningTreeEdgeSet_iff, not_forall,
      Classical.not_not, Set.mem_range]
    refine ⟨fun ⟨hj, hk⟩ ↦ ⟨⟨j, hj⟩, by simp [hk]⟩, fun ⟨⟨j', hj'⟩, hjk⟩ ↦ ?_⟩
    obtain rfl : j' = j := congrArg Sigma.fst hjk
    exact ⟨hj', (eq_of_heq (Sigma.ext_iff.mp hjk).2).symm⟩
  have hinj : Function.Injective
      (fun j : {j : Fin m // j ≠ i} ↦ (⟨j.val, f j⟩ : BananaEdge s)) :=
    fun ⟨j₁, _⟩ ⟨j₂, _⟩ hjk ↦ by obtain rfl : j₁ = j₂ := congrArg Sigma.fst hjk; rfl
  have hcompl := Set.ncard_add_ncard_compl (bananaSpanningTreeEdgeSet s i f)
  rw [hcompl_eq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Nat.card_eq_fintype_card,
    Fintype.card_sigma] at hcompl
  simp only [Fintype.card_fin] at hcompl; have hm := Fin.pos i; omega

private lemma walk_iff_of_edge_invariant {α β : Type*} {G : Graph α β} (P : α → Prop)
    (hstep : ∀ ⦃e x y⦄, G.IsLink e x y → (P x ↔ P y)) {x y : α} (w : G.Walk x y) : P x ↔ P y := by
  induction w with | nil => rfl | cons _ he _ ih => exact (hstep he).trans ih

private lemma exists_full_branch_of_connected {T : Set (BananaEdge s)}
    (hconn : ((subdividedBananaGraph s hs).restrict T).Connected) :
    ∃ i : Fin m, ∀ k : Fin (s i), ⟨i, k⟩ ∈ T := by
  by_contra hnone; push Not at hnone; choose g hg using hnone
  let inZero : BananaVertex s → Prop
    | Sum.inl 0 => True | Sum.inl 1 => False | Sum.inr ⟨i, k⟩ => k.val + 1 ≤ (g i).val
  have hin : ∀ (i : Fin m) (t : ℕ), t ≤ s i →
      (inZero (bananaPathEndpoint s hs i t) ↔ t ≤ (g i).val) := fun i t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0; rw [bananaPathEndpoint_zero, bananaPoleZero_def]; simp [inZero]
    · by_cases hti : t < s i
      · rw [bananaPathEndpoint_of_pos_lt s hs i (Nat.pos_of_ne_zero ht0) hti,
          bananaBranchVertex_def]; change (t - 1 + 1 ≤ (g i).val) ↔ t ≤ (g i).val; omega
      · obtain rfl : t = s i := (by omega)
        rw [bananaPathEndpoint_self, bananaPoleOne_def]; simp [inZero, (g i).isLt]
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp
    (hconn.reachable (Set.mem_univ (bananaPoleZero s)) (Set.mem_univ (bananaPoleOne s)))
  have hiff := walk_iff_of_edge_invariant inZero (fun ⟨i, t⟩ x y ⟨heT, hlink⟩ ↦ by
    have hne : t.val ≠ (g i).val := fun h ↦ hg i (Fin.ext h ▸ heT)
    rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [hin i t.val t.isLt.le, hin i (t.val + 1) t.isLt] <;> omega) w
  have ho := hiff.mp (by rw [bananaPoleZero_def]; trivial)
  rw [bananaPoleOne_def] at ho; exact ho

private lemma at_most_one_missing_of_connected {T : Set (BananaEdge s)}
    (hconn : ((subdividedBananaGraph s hs).restrict T).Connected)
    (j : Fin m) : ∀ {k₁ k₂ : Fin (s j)}, ⟨j, k₁⟩ ∉ T → ⟨j, k₂⟩ ∉ T → k₁ = k₂ := by
  intro k₁ k₂ hk₁ hk₂; by_contra hne
  wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
  · exact this hk₂ hk₁ (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
  let inTrap : BananaVertex s → Prop
    | Sum.inl _ => False | Sum.inr ⟨i, l⟩ => i = j ∧ k₁.val ≤ l.val ∧ l.val < k₂.val
  have hin : ∀ (i : Fin m) (t : ℕ), t ≤ s i →
      (inTrap (bananaPathEndpoint s hs i t) ↔ i = j ∧ k₁.val < t ∧ t ≤ k₂.val) := fun i t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0; rw [bananaPathEndpoint_zero, bananaPoleZero_def]
      simp only [inTrap, false_iff, not_and]; intro _ _; omega
    · by_cases hti : t < s i
      · rw [bananaPathEndpoint_of_pos_lt s hs i (Nat.pos_of_ne_zero ht0) hti,
          bananaBranchVertex_def]
        change (i = j ∧ k₁.val ≤ t - 1 ∧ t - 1 < k₂.val) ↔ i = j ∧ k₁.val < t ∧ t ≤ k₂.val; omega
      · obtain rfl : t = s i := (by omega)
        rw [bananaPathEndpoint_self, bananaPoleOne_def]
        simp only [inTrap, false_iff, not_and, not_le]; rintro rfl _; exact k₂.isLt
  let vMid : BananaVertex s := bananaBranchVertex s j ⟨k₁.val, by have := k₂.isLt; omega⟩
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp
    (hconn.reachable (Set.mem_univ (bananaPoleZero s)) (Set.mem_univ vMid))
  have hiff := walk_iff_of_edge_invariant inTrap (fun ⟨i, t⟩ x y ⟨heT, hlink⟩ ↦ by
    rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [hin i t.val t.isLt.le, hin i (t.val + 1) t.isLt] <;> by_cases hij : i = j
    · subst hij; have h1 : t.val ≠ k₁.val := fun h ↦ hk₁ (Fin.ext h ▸ heT)
      have h2 : t.val ≠ k₂.val := fun h ↦ hk₂ (Fin.ext h ▸ heT); omega
    · simp [hij]
    · subst hij; have h1 : t.val ≠ k₁.val := fun h ↦ hk₁ (Fin.ext h ▸ heT)
      have h2 : t.val ≠ k₂.val := fun h ↦ hk₂ (Fin.ext h ▸ heT); omega
    · simp [hij]) w
  have h0 : ¬ inTrap (bananaPoleZero s) := by rw [bananaPoleZero_def]; simp [inTrap]
  exact h0 (hiff.mpr (by
    dsimp only [vMid]; rw [bananaBranchVertex_def]; exact ⟨rfl, le_rfl, hlt⟩))

/-- Characterization of spanning-tree edge sets of `subdividedBananaGraph s hs`. -/
theorem mem_spanningTreeSets_subdividedBananaGraph_iff {T : Set (BananaEdge s)} :
    T ∈ (subdividedBananaGraph s hs).spanningTreeSets ↔
      ∃ (i : Fin m) (f : ∀ j : {j : Fin m // j ≠ i}, Fin (s j)),
        T = bananaSpanningTreeEdgeSet s i f := by
  classical
  refine ⟨fun hT ↦ ?_, fun ⟨i, f, h⟩ ↦ h ▸ bananaSpanningTreeEdgeSet_mem s hs i f⟩
  obtain ⟨_, hconn, hcard⟩ := (Graph.mem_spanningTreeSets_iff_connected_and_ncard).mp hT
  obtain ⟨i, hi_full⟩ := exists_full_branch_of_connected s hs hconn
  have hatmost := at_most_one_missing_of_connected s hs hconn; have hm := Fin.pos i
  obtain ⟨hV, hS⟩ := subdividedBananaGraph_ncard_eq s hs
  have hcompl_card : (Tᶜ).ncard = m - 1 := by
    have hadd := Set.ncard_add_ncard_compl T
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at hadd
    simp only [Fintype.card_fin] at hadd; omega
  let φ : (Tᶜ : Set (BananaEdge s)) → {j : Fin m // j ≠ i} :=
    fun ⟨⟨j, k⟩, hjk⟩ ↦ ⟨j, fun hji ↦ by subst hji; exact hjk (hi_full k)⟩
  have hinj : Function.Injective φ := fun ⟨⟨j₁, k₁⟩, h₁⟩ ⟨⟨j₂, k₂⟩, h₂⟩ h ↦ by
    obtain rfl : j₁ = j₂ := congrArg Subtype.val h
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (hatmost j₁ h₁ h₂)))
  have hcard_dom : Fintype.card (Tᶜ : Set (BananaEdge s)) =
      Fintype.card {j : Fin m // j ≠ i} := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcompl_card,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hsurj := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_dom⟩ |>.2
  have hex_missing : ∀ j : {j : Fin m // j ≠ i}, ∃ k : Fin (s j), ⟨j.val, k⟩ ∉ T := fun j ↦ by
    obtain ⟨⟨⟨j', k⟩, hk⟩, hφ⟩ := hsurj j
    obtain rfl : j' = j.val := congrArg Subtype.val hφ; exact ⟨k, hk⟩
  choose f hf using hex_missing; refine ⟨i, f, ?_⟩; ext ⟨j, k⟩
  simp only [mem_bananaSpanningTreeEdgeSet_iff]
  refine ⟨fun hjk hj hk ↦ hf ⟨j, hj⟩ (hk ▸ hjk), fun h ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; exact hi_full k
  · by_contra hnot; exact h hji (hatmost j hnot (hf ⟨j, hji⟩))

private lemma bananaSpanningTreeEdgeSet_inj {i₁ i₂ : Fin m}
    {f₁ : ∀ j : {j : Fin m // j ≠ i₁}, Fin (s j)}
    {f₂ : ∀ j : {j : Fin m // j ≠ i₂}, Fin (s j)}
    (h : bananaSpanningTreeEdgeSet s i₁ f₁ = bananaSpanningTreeEdgeSet s i₂ f₂) :
    (⟨i₁, f₁⟩ : (i : Fin m) × (∀ j : {j : Fin m // j ≠ i}, Fin (s j))) = ⟨i₂, f₂⟩ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hm1 : ⟨i₂, f₁ ⟨i₂, Ne.symm hne⟩⟩ ∈ bananaSpanningTreeEdgeSet s i₂ f₂ :=
      fun h2 ↦ (h2 rfl).elim
    rw [← h] at hm1; exact hm1 (Ne.symm hne) rfl
  subst hi; congr 1; funext ⟨j, hj⟩; by_contra hne
  have hm1 : ⟨j, f₁ ⟨j, hj⟩⟩ ∈ bananaSpanningTreeEdgeSet s i₁ f₂ := fun _ hval ↦ hne hval
  rw [← h] at hm1; exact hm1 hj rfl

/-- Explicit bijection between `(subdividedBananaGraph s hs).spanningTreeSets` and
`(i : Fin m) × (∀ j : {j : Fin m // j ≠ i}, Fin (s j))`. -/
noncomputable def bananaSpanningTreeEquiv :
    (subdividedBananaGraph s hs).spanningTreeSets ≃
      (i : Fin m) × (∀ j : {j : Fin m // j ≠ i}, Fin (s j)) :=
  Equiv.symm <| Equiv.ofBijective
    (fun p ↦ ⟨bananaSpanningTreeEdgeSet s p.1 p.2, bananaSpanningTreeEdgeSet_mem s hs p.1 p.2⟩)
    ⟨fun _ _ h ↦ bananaSpanningTreeEdgeSet_inj s (congrArg Subtype.val h), fun ⟨_, hT⟩ ↦ by
      obtain ⟨i, f, rfl⟩ := (mem_spanningTreeSets_subdividedBananaGraph_iff s hs).mp hT
      exact ⟨⟨i, f⟩, rfl⟩⟩

theorem bananaSpanningTreeEquiv_symm_apply (i : Fin m)
    (f : ∀ j : {j : Fin m // j ≠ i}, Fin (s j)) :
    ((bananaSpanningTreeEquiv s hs).symm ⟨i, f⟩ : Set (BananaEdge s)) =
      bananaSpanningTreeEdgeSet s i f := (rfl)

/-- **Spanning-tree formula for `B_s`**: `τ(B_s) = ∑ i, ∏ j ≠ i, s j`. -/
theorem spanningTreeCount_subdividedBananaGraph :
    (subdividedBananaGraph s hs).spanningTreeCount = ∑ i : Fin m, bananaBranchWeight s i := by
  rw [Graph.spanningTreeCount_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (bananaSpanningTreeEquiv s hs), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_pi, bananaBranchWeight_def]; simp only [Fintype.card_fin]
  exact (Finset.prod_subtype (Finset.univ.erase i) (by simp) (fun j ↦ s j)).symm

end SpanningTrees

/-! ### 3. Sink, Pole Divisor, Potential Function, and Cyclic Presentation -/

section PotentialAndPresentation

variable {m : ℕ} (s : Fin m → ℕ)

section PotentialOnly

/-- Potential on `B_s`: `f(v₀) = ∏ s_j`, `f(v₁) = 0`, `f(v_{i, k}) = (s_i - k - 1) * b_i`. -/
def bananaPotential : BananaVertex s → ℤ
  | Sum.inl 0 => (∏ j : Fin m, s j : ℤ)
  | Sum.inl 1 => 0
  | Sum.inr ⟨i, k⟩ => ((s i - (k.val + 1) : ℕ) : ℤ) * (bananaBranchWeight s i : ℤ)

theorem bananaPotential_def (v : BananaVertex s) : bananaPotential s v = match v with
    | Sum.inl 0 => (∏ j : Fin m, s j : ℤ) | Sum.inl 1 => 0
    | Sum.inr ⟨i, k⟩ => ((s i - (k.val + 1) : ℕ) : ℤ) * (bananaBranchWeight s i : ℤ) := (rfl)

@[simp, grind =] theorem bananaPotential_poleZero :
    bananaPotential s (bananaPoleZero s) = (∏ j : Fin m, s j : ℤ) := by
  rw [bananaPotential_def, bananaPoleZero_def]

@[simp, grind =] theorem bananaPotential_poleOne :
    bananaPotential s (bananaPoleOne s) = 0 := by rw [bananaPotential_def, bananaPoleOne_def]

@[simp, grind =] theorem bananaPotential_branchVertex (i : Fin m) (k : Fin (s i - 1)) :
    bananaPotential s (bananaBranchVertex s i k) =
      ((s i - (k.val + 1) : ℕ) : ℤ) * (bananaBranchWeight s i : ℤ) := by
  rw [bananaPotential_def, bananaBranchVertex_def]

end PotentialOnly

variable (hs : ∀ i, 0 < s i)

/-- The distinguished sink vertex `v₁ = bananaPoleOne s` of `subdividedBananaGraph s hs`. -/
def bananaSink : V(subdividedBananaGraph s hs) := ⟨bananaPoleOne s, Set.mem_univ _⟩

theorem bananaSink_def : (bananaSink s hs).val = bananaPoleOne s := (rfl)

/-- The pole `v₀` viewed as a non-sink vertex of
`(subdividedBananaGraph s hs, bananaSink s hs)`. -/
def bananaPoleZeroNonSink : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) :=
  ⟨⟨bananaPoleZero s, Set.mem_univ _⟩,
   fun h ↦ bananaPoleZero_ne_bananaPoleOne s (congrArg Subtype.val h)⟩

theorem bananaPoleZeroNonSink_def : (bananaPoleZeroNonSink s hs).val.val = bananaPoleZero s := (rfl)

/-- An internal branch vertex viewed as a non-sink vertex. -/
def bananaBranchVertexNonSink (i : Fin m) (k : Fin (s i - 1)) :
    NonSink (subdividedBananaGraph s hs) (bananaSink s hs) :=
  ⟨⟨bananaBranchVertex s i k, Set.mem_univ _⟩,
   fun h ↦ bananaBranchVertex_ne_bananaPoleOne s i k (congrArg Subtype.val h)⟩

theorem bananaBranchVertexNonSink_def (i : Fin m) (k : Fin (s i - 1)) :
    (bananaBranchVertexNonSink s hs i k).val.val = bananaBranchVertex s i k := (rfl)

/-- The `k`-th vertex along branch `i` (`k < s i`) viewed as a non-sink vertex. -/
def bananaPathEndpointNonSink (i : Fin m) {k : ℕ} (hk : k < s i) :
    NonSink (subdividedBananaGraph s hs) (bananaSink s hs) :=
  ⟨⟨bananaPathEndpoint s hs i k, Set.mem_univ _⟩, fun h ↦ by
    have hv := congrArg Subtype.val h; by_cases hk0 : k = 0
    · subst hk0; rw [bananaPathEndpoint_zero] at hv; exact bananaPoleZero_ne_bananaPoleOne s hv
    · rw [bananaPathEndpoint_of_pos_lt s hs i (Nat.pos_of_ne_zero hk0) hk] at hv
      exact bananaBranchVertex_ne_bananaPoleOne s i _ hv⟩

theorem bananaPathEndpointNonSink_def (i : Fin m) {k : ℕ} (hk : k < s i) :
    (bananaPathEndpointNonSink s hs i hk).val.val = bananaPathEndpoint s hs i k := (rfl)

@[simp, grind =] theorem bananaPathEndpointNonSink_zero (i : Fin m) :
    bananaPathEndpointNonSink s hs i (hs i) = bananaPoleZeroNonSink s hs := by
  exact Subtype.ext (Subtype.ext (by
    rw [bananaPathEndpointNonSink_def, bananaPathEndpoint_zero, bananaPoleZeroNonSink_def]))

@[simp, grind =] theorem bananaPathEndpointNonSink_succ (i : Fin m) (k : Fin (s i - 1)) :
    bananaPathEndpointNonSink s hs i (by omega : k.val + 1 < s i) =
      bananaBranchVertexNonSink s hs i k := by
  exact Subtype.ext (Subtype.ext (by
    rw [bananaPathEndpointNonSink_def, bananaPathEndpoint_succ_of_lt s hs i (by omega),
      bananaBranchVertexNonSink_def]))

/-- The pole-difference divisor `D = v₀ - v₁` on `NonSink B_s v₁`. -/
noncomputable def bananaPoleDiff : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → ℤ :=
  Pi.single (bananaPoleZeroNonSink s hs) 1

theorem bananaPoleDiff_def :
    bananaPoleDiff s hs = Pi.single (bananaPoleZeroNonSink s hs) 1 := (rfl)

@[simp, grind =] theorem bananaPoleDiff_apply_poleZero :
    bananaPoleDiff s hs (bananaPoleZeroNonSink s hs) = 1 := by
  rw [bananaPoleDiff_def, Pi.single_eq_same]

@[simp, grind =] theorem bananaPoleDiff_apply_of_ne
    {v : NonSink (subdividedBananaGraph s hs) (bananaSink s hs)}
    (hv : v ≠ bananaPoleZeroNonSink s hs) : bananaPoleDiff s hs v = 0 := by
  rw [bananaPoleDiff_def, Pi.single_eq_of_ne hv]

theorem bananaPotential_bananaPathEndpoint (i : Fin m) {k : ℕ} (hk : k ≤ s i) :
    bananaPotential s (bananaPathEndpoint s hs i k) =
      ((s i : ℤ) - (k : ℤ)) * (bananaBranchWeight s i : ℤ) := by
  by_cases hk0 : k = 0
  · subst hk0; rw [bananaPathEndpoint_zero, bananaPotential_poleZero]
    simp only [Nat.cast_zero, sub_zero]; exact_mod_cast (mul_bananaBranchWeight s i).symm
  · by_cases hki : k < s i
    · rw [bananaPathEndpoint_of_pos_lt s hs i (Nat.pos_of_ne_zero hk0) hki,
        bananaPotential_branchVertex, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0),
        Int.ofNat_sub hki.le]
    · obtain rfl : k = s i := (by omega)
      rw [bananaPathEndpoint_self, bananaPotential_poleOne]; simp

private def extendByZeroSink {A : Type*} [AddCommGroup A]
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → A) : BananaVertex s → A :=
  fun x ↦ if hx : x = bananaPoleOne s then 0 else
    f ⟨⟨x, Set.mem_univ _⟩, fun h ↦ hx (congrArg Subtype.val h)⟩

private lemma extendByZeroSink_poleOne {A : Type*} [AddCommGroup A]
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → A) :
    extendByZeroSink s hs f (bananaPoleOne s) = 0 := by simp [extendByZeroSink]

private lemma extendByZeroSink_nonSink {A : Type*} [AddCommGroup A]
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → A)
    (v : NonSink (subdividedBananaGraph s hs) (bananaSink s hs)) :
    extendByZeroSink s hs f v.val.val = f v := by
  simp [extendByZeroSink, show v.val.val ≠ bananaPoleOne s from fun h ↦ v.property (Subtype.ext h)]

private lemma sum_erase_ite_eq_extend {A : Type*} [AddCommGroup A]
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → A)
    (v : NonSink (subdividedBananaGraph s hs) (bananaSink s hs))
    {z : BananaVertex s} (hzv : z ≠ v.val.val) :
    (∑ w ∈ Finset.univ.erase v, if w.val.val = z then f w else 0) = extendByZeroSink s hs f z := by
  classical
  by_cases hz1 : z = bananaPoleOne s
  · rw [hz1, extendByZeroSink_poleOne]; exact Finset.sum_eq_zero fun w _ ↦ by
      simp [show w.val.val ≠ bananaPoleOne s from fun h ↦ w.property (Subtype.ext h)]
  · let w₀ : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) :=
      ⟨⟨z, Set.mem_univ _⟩, fun h ↦ hz1 (congrArg Subtype.val h)⟩
    rw [Finset.sum_eq_single w₀]
    · rw [← extendByZeroSink_nonSink s hs f w₀]; simp [w₀]
    · intro w _ hww₀; simp [show w.val.val ≠ z from fun h ↦ hww₀ (Subtype.ext (Subtype.ext h))]
    · exact fun h ↦ (h (Finset.mem_erase.mpr
        ⟨fun h' ↦ hzv (congrArg (fun t ↦ t.val.val) h'), Finset.mem_univ _⟩)).elim

private lemma reducedLaplacianHom_banana_eq_sum_edges {A : Type*} [AddCommGroup A]
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → A)
    (v : NonSink (subdividedBananaGraph s hs) (bananaSink s hs)) :
    reducedLaplacianHom (subdividedBananaGraph s hs) (bananaSink s hs) A f v =
      ∑ e : BananaEdge s,
        if v.val.val = bananaPathEndpoint s hs e.1 e.2.val then
          extendByZeroSink s hs f (bananaPathEndpoint s hs e.1 (e.2.val + 1)) - f v
        else if v.val.val = bananaPathEndpoint s hs e.1 (e.2.val + 1) then
          extendByZeroSink s hs f (bananaPathEndpoint s hs e.1 e.2.val) - f v
        else 0 := by
  classical
  have hdiag : reducedLaplacianMatrix (subdividedBananaGraph s hs) (bananaSink s hs) v v =
      -(∑ e : BananaEdge s, if (subdividedBananaGraph s hs).Inc e v.val.val then
          (1 : ℤ) else 0) := by
    rw [reducedLaplacianMatrix_apply_self_of_loopless]
    change -(∑ᶠ e ∈ (Set.univ : Set (BananaEdge s)),
      @ite ℤ ((subdividedBananaGraph s hs).Inc e v.val.val) (Classical.propDecidable _) 1 0) = _
    rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  have hoff : ∀ w ≠ v, reducedLaplacianMatrix (subdividedBananaGraph s hs) (bananaSink s hs) v w =
      ∑ e : BananaEdge s,
        if (subdividedBananaGraph s hs).IsLink e v.val.val w.val.val then (1 : ℤ) else 0 :=
            fun w hne ↦ by
    rw [reducedLaplacianMatrix_apply_of_ne (subdividedBananaGraph s hs) (bananaSink s hs)
      hne.symm]
    change (∑ᶠ e ∈ (Set.univ : Set (BananaEdge s)),
      @ite ℤ ((subdividedBananaGraph s hs).IsLink e v.val.val w.val.val)
        (Classical.propDecidable _) 1 0) = _
    rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  rw [reducedLaplacianHom_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdiag,
    show (-(∑ e : BananaEdge s,
          if (subdividedBananaGraph s hs).Inc e v.val.val then (1 : ℤ) else 0)) • f v =
        ∑ e : BananaEdge s,
          (-(if (subdividedBananaGraph s hs).Inc e v.val.val then (1 : ℤ) else 0)) • f v by
      rw [← Finset.sum_neg_distrib, Finset.sum_smul],
    show ∑ w ∈ Finset.univ.erase v,
        reducedLaplacianMatrix (subdividedBananaGraph s hs) (bananaSink s hs) v w • f w =
        ∑ e : BananaEdge s, ∑ w ∈ Finset.univ.erase v,
          (if (subdividedBananaGraph s hs).IsLink e v.val.val w.val.val then f w else 0) by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w hw ↦ by
        rw [hoff w (Finset.mem_erase.mp hw).1, Finset.sum_smul]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne := bananaPathEndpoint_ne_succ s hs e.1 e.2.isLt; rw [subdividedBananaGraph_inc_iff]
  by_cases h1 : v.val.val = bananaPathEndpoint s hs e.1 e.2.val
  · have h2 : v.val.val ≠ bananaPathEndpoint s hs e.1 (e.2.val + 1) := h1 ▸ hne
    rw [show (∑ w ∈ Finset.univ.erase v,
        if (subdividedBananaGraph s hs).IsLink e v.val.val w.val.val then f w else 0) =
        extendByZeroSink s hs f (bananaPathEndpoint s hs e.1 (e.2.val + 1)) from by
      rw [← sum_erase_ite_eq_extend s hs f v h2.symm]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [subdividedBananaGraph_isLink, h1, hne]]
    simp [h1, add_comm, sub_eq_add_neg]
  · by_cases h2 : v.val.val = bananaPathEndpoint s hs e.1 (e.2.val + 1)
    · rw [show (∑ w ∈ Finset.univ.erase v,
          if (subdividedBananaGraph s hs).IsLink e v.val.val w.val.val then f w else 0) =
          extendByZeroSink s hs f (bananaPathEndpoint s hs e.1 e.2.val) from by
        rw [← sum_erase_ite_eq_extend s hs f v (Ne.symm h1)]
        exact Finset.sum_congr rfl fun w _ ↦ by simp [subdividedBananaGraph_isLink, h2, hne.symm]]
      simp [h2, hne.symm, add_comm, sub_eq_add_neg]
    · rw [Finset.sum_eq_zero fun w _ ↦ by simp [subdividedBananaGraph_isLink, h1, h2]]
      simp [h1, h2]

private lemma reducedLaplacianHom_banana_poleZero {A : Type*} [AddCommGroup A]
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → A) :
    reducedLaplacianHom (subdividedBananaGraph s hs) (bananaSink s hs) A f
        (bananaPoleZeroNonSink s hs) =
      ∑ i : Fin m, (extendByZeroSink s hs f (bananaPathEndpoint s hs i 1) -
        f (bananaPoleZeroNonSink s hs)) := by
  rw [reducedLaplacianHom_banana_eq_sum_edges, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single (⟨0, hs i⟩ : Fin (s i))
    (fun t _ ht0 ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
  have hne1 : bananaPoleZero s ≠ bananaPathEndpoint s hs i t.val := by
    rw [bananaPathEndpoint_of_pos_lt s hs i (Nat.pos_of_ne_zero fun h ↦ ht0 (Fin.ext h)) t.isLt]
    exact bananaPoleZero_ne_bananaBranchVertex s i _
  have hne2 : bananaPoleZero s ≠ bananaPathEndpoint s hs i (t.val + 1) := by
    by_cases hlt : t.val + 1 < s i
    · rw [bananaPathEndpoint_succ_of_lt s hs i hlt]
      exact bananaPoleZero_ne_bananaBranchVertex s i _
    · rw [bananaPathEndpoint_of_ge s hs i (by omega)]; exact bananaPoleZero_ne_bananaPoleOne s
  simp [bananaPoleZeroNonSink_def, hne1, hne2]

private lemma reducedLaplacianHom_banana_branchVertex {A : Type*} [AddCommGroup A]
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → A) (i : Fin m)
    (k : Fin (s i - 1)) :
    reducedLaplacianHom (subdividedBananaGraph s hs) (bananaSink s hs) A f
        (bananaBranchVertexNonSink s hs i k) =
      extendByZeroSink s hs f (bananaPathEndpoint s hs i k.val) -
        (2 : ℤ) • f (bananaBranchVertexNonSink s hs i k) +
        extendByZeroSink s hs f (bananaPathEndpoint s hs i (k.val + 2)) := by
  rw [reducedLaplacianHom_banana_eq_sum_edges, Fintype.sum_sigma]
  have hlt1 : k.val < s i := by omega
  have hlt2 : k.val + 1 < s i := by omega
  have hv : (bananaBranchVertexNonSink s hs i k).val.val =
      bananaPathEndpoint s hs i (k.val + 1) := by
    rw [bananaBranchVertexNonSink_def, ← bananaPathEndpoint_succ_of_lt s hs i hlt2]
  rw [Finset.sum_eq_single i]
  · let e₁ : Fin (s i) := ⟨k.val, hlt1⟩; let e₂ : Fin (s i) := ⟨k.val + 1, hlt2⟩
    have he12 : e₁ ≠ e₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [e₁, e₂] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e₂⟩),
      show ∑ t ∈ (Finset.univ.erase e₁).erase e₂,
          (if (bananaBranchVertexNonSink s hs i k).val.val = bananaPathEndpoint s hs i t.val then
            extendByZeroSink s hs f (bananaPathEndpoint s hs i (t.val + 1)) -
              f (bananaBranchVertexNonSink s hs i k)
          else if (bananaBranchVertexNonSink s hs i k).val.val =
              bananaPathEndpoint s hs i (t.val + 1)
          then extendByZeroSink s hs f (bananaPathEndpoint s hs i t.val) -
            f (bananaBranchVertexNonSink s hs i k) else 0) = 0 from
        Finset.sum_eq_zero fun t ht ↦ by
          have hte2 := (Finset.mem_erase.mp ht).1
          have hte1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have h1 : (bananaBranchVertexNonSink s hs i k).val.val ≠
              bananaPathEndpoint s hs i t.val := by
            rw [hv]; exact fun h ↦
              hte2 (Fin.ext ((bananaPathEndpoint_injOn s hs i hlt2.le t.isLt.le).mp h).symm)
          have h2 : (bananaBranchVertexNonSink s hs i k).val.val ≠
              bananaPathEndpoint s hs i (t.val + 1) := by
            rw [hv]; exact fun h ↦ hte1
              (Fin.ext (Nat.succ.inj ((bananaPathEndpoint_injOn s hs i hlt2.le t.isLt).mp h)).symm)
          simp [h1, h2],
      add_zero]
    have hneq := (bananaPathEndpoint_ne_succ s hs i hlt1).symm
    simp only [e₁, e₂, hv, hneq, ↓reduceIte, two_zsmul]; abel
  · intro j _ hij; exact Finset.sum_eq_zero fun t _ ↦ by
      simp [hv, bananaPathEndpoint_ne_of_ne_branch s hs hij.symm (Nat.succ_pos k.val) hlt2 t.val,
        bananaPathEndpoint_ne_of_ne_branch s hs hij.symm (Nat.succ_pos k.val) hlt2 (t.val + 1)]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

private lemma extendByZeroSink_bananaPotential :
    extendByZeroSink s hs (fun v ↦ bananaPotential s v.val) = bananaPotential s := by
  ext x; by_cases hx : x = bananaPoleOne s
  · rw [hx, extendByZeroSink_poleOne, bananaPotential_poleOne]
  · exact extendByZeroSink_nonSink s hs (fun w ↦ bananaPotential s w.val)
      ⟨⟨x, Set.mem_univ _⟩, fun h ↦ hx (congrArg Subtype.val h)⟩

/-- **Potential Laplacian identity**: `Δ(bananaPotential|_{NonSink}) = -τ(B_s) • (v₀ - v₁)`. -/
theorem reducedLaplacianHom_bananaPotential :
    reducedLaplacianHom (subdividedBananaGraph s hs) (bananaSink s hs) ℤ
        (fun v ↦ bananaPotential s v.val) =
      -((subdividedBananaGraph s hs).spanningTreeCount : ℤ) • bananaPoleDiff s hs := by
  ext v; rcases bananaVertex_eq_cases v.val.val with h0 | h1 | ⟨i, k, hik⟩
  · obtain rfl : v = bananaPoleZeroNonSink s hs := Subtype.ext (Subtype.ext h0)
    rw [reducedLaplacianHom_banana_poleZero, extendByZeroSink_bananaPotential]
    have hterm : ∀ i : Fin m, bananaPotential s (bananaPathEndpoint s hs i 1) -
        bananaPotential s (bananaPoleZero s) = -(bananaBranchWeight s i : ℤ) := fun i ↦ by
      rw [← bananaPathEndpoint_zero s hs i, bananaPotential_bananaPathEndpoint s hs i (hs i),
        bananaPotential_bananaPathEndpoint s hs i (Nat.zero_le _)]
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero]; ring
    simp only [bananaPoleZeroNonSink_def, hterm, Finset.sum_neg_distrib, Pi.smul_apply,
      smul_eq_mul, bananaPoleDiff_apply_poleZero, mul_one,
      spanningTreeCount_subdividedBananaGraph s hs, Nat.cast_sum]
  · exact (v.property (Subtype.ext h1)).elim
  · obtain rfl : v = bananaBranchVertexNonSink s hs i k := Subtype.ext (Subtype.ext hik)
    rw [reducedLaplacianHom_banana_branchVertex, extendByZeroSink_bananaPotential,
      bananaPotential_bananaPathEndpoint s hs i (by omega),
      bananaPotential_bananaPathEndpoint s hs i (by omega), bananaBranchVertexNonSink_def,
      ← bananaPathEndpoint_succ_of_lt s hs i (by omega),
      bananaPotential_bananaPathEndpoint s hs i (by omega)]
    have hne : bananaBranchVertexNonSink s hs i k ≠ bananaPoleZeroNonSink s hs := fun h ↦
      bananaBranchVertex_ne_bananaPoleZero s i k (congrArg (fun t ↦ t.val.val) h)
    simp only [Pi.smul_apply, smul_eq_mul, bananaPoleDiff_apply_of_ne s hs hne, mul_zero,
      Nat.cast_add, Nat.cast_ofNat]; ring

/-- Matrix-vector form of the potential Laplacian identity. -/
theorem reducedLaplacianMatrix_mulVec_bananaPotential :
    reducedLaplacianMatrix (subdividedBananaGraph s hs) (bananaSink s hs) *ᵥ
        (fun v ↦ bananaPotential s v.val) =
      -((subdividedBananaGraph s hs).spanningTreeCount : ℤ) • bananaPoleDiff s hs := by
  rw [← Matrix.mulVecLin_apply, ← reducedLaplacianHom_int_eq_mulVecLin]
  exact reducedLaplacianHom_bananaPotential s hs

/-- The `ℤ`-linear potential evaluation functional `f ↦ ∑ v, f v * bananaPotential s v.1`. -/
noncomputable def bananaPotentialEval :
    (NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → ℤ) →+ ℤ where
  toFun f := ∑ v, f v * bananaPotential s v.val
  map_zero' := by simp
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem bananaPotentialEval_apply
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → ℤ) :
    bananaPotentialEval s hs f = ∑ v, f v * bananaPotential s v.val := (rfl)

theorem bananaPotentialEval_reducedLaplacianHom
    (u : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → ℤ) :
    bananaPotentialEval s hs
        (reducedLaplacianHom (subdividedBananaGraph s hs) (bananaSink s hs) ℤ u) =
      -((subdividedBananaGraph s hs).spanningTreeCount : ℤ) * u (bananaPoleZeroNonSink s hs) := by
  rw [bananaPotentialEval_apply]
  calc ∑ v, reducedLaplacianHom (subdividedBananaGraph s hs) (bananaSink s hs) ℤ u v *
        bananaPotential s v.val
      = ∑ w, u w * (∑ v, reducedLaplacianMatrix (subdividedBananaGraph s hs)
          (bananaSink s hs) w v * bananaPotential s v.val) := by
        simp only [reducedLaplacianHom_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hsymm := congrFun (congrFun
          (reducedLaplacianMatrix_isSymm (subdividedBananaGraph s hs) (bananaSink s hs)) v) w
        rw [Matrix.transpose_apply] at hsymm; rw [← hsymm]; ring
    _ = ∑ w, u w * -(((subdividedBananaGraph s hs).spanningTreeCount : ℤ) *
          bananaPoleDiff s hs w) := Finset.sum_congr rfl fun w _ ↦ by
        have hw := congrFun (reducedLaplacianHom_bananaPotential s hs) w
        simp only [reducedLaplacianHom_apply, smul_eq_mul, Pi.smul_apply] at hw; rw [hw]; ring
    _ = -(((subdividedBananaGraph s hs).spanningTreeCount : ℤ)) *
          u (bananaPoleZeroNonSink s hs) := by
        rw [Finset.sum_eq_single (bananaPoleZeroNonSink s hs)]
        · simp [bananaPoleDiff_apply_poleZero]; ring
        · intro w _ hne; simp [bananaPoleDiff_apply_of_ne s hs hne]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The potential invariant `SandpileGroup B_s →+ ZMod (τ(B_s))`. -/
noncomputable def bananaPotentialToZMod :
    SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) →+
      ZMod (subdividedBananaGraph s hs).spanningTreeCount :=
  (Submodule.liftQ _ (AddMonoidHom.toIntLinearMap
      ((Int.castAddHom (ZMod (subdividedBananaGraph s hs).spanningTreeCount)).comp
        (bananaPotentialEval s hs))) fun _ hy ↦ by
      rcases hy with ⟨u, hu⟩
      simp only [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
        ← hu, bananaPotentialEval_reducedLaplacianHom, Int.coe_castAddHom, Int.cast_mul,
        Int.cast_neg, Int.cast_natCast, ZMod.natCast_self, neg_zero, zero_mul]).toAddMonoidHom

@[simp, grind =] theorem bananaPotentialToZMod_mk
    (f : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → ℤ) :
    bananaPotentialToZMod s hs (Submodule.Quotient.mk f) =
      ((∑ v, f v * bananaPotential s v.val : ℤ) :
        ZMod (subdividedBananaGraph s hs).spanningTreeCount) := by rw [bananaPotentialToZMod]; rfl

theorem bananaPotentialToZMod_poleDiff :
    bananaPotentialToZMod s hs (Submodule.Quotient.mk (bananaPoleDiff s hs)) =
      ((∏ i : Fin m, s i : ℕ) : ZMod (subdividedBananaGraph s hs).spanningTreeCount) := by
  rw [bananaPotentialToZMod_mk, Finset.sum_eq_single (bananaPoleZeroNonSink s hs)]
  · simp [bananaPoleDiff_apply_poleZero, bananaPoleZeroNonSink_def]
  · intro v _ hne; simp [bananaPoleDiff_apply_of_ne s hs hne]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The branch generator `x_i = [δ_{w_{i, s_i - 1}}]` in `SandpileGroup`. -/
noncomputable def bananaBranchGen (i : Fin m) :
    SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) :=
  Submodule.Quotient.mk
    (Pi.single (bananaPathEndpointNonSink s hs i (Nat.sub_lt (hs i) zero_lt_one)) 1)

theorem bananaBranchGen_def (i : Fin m) : bananaBranchGen s hs i =
    Submodule.Quotient.mk
      (Pi.single (bananaPathEndpointNonSink s hs i (Nat.sub_lt (hs i) zero_lt_one)) 1) := (rfl)

private noncomputable def bananaSandpileVertexClass :
    NonSink (subdividedBananaGraph s hs) (bananaSink s hs) →
      SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) :=
  fun v ↦ Submodule.Quotient.mk (Pi.single v (1 : ℤ))

private lemma reducedLaplacianHom_bananaSandpileVertexClass
    (w : NonSink (subdividedBananaGraph s hs) (bananaSink s hs)) :
    reducedLaplacianHom (subdividedBananaGraph s hs) (bananaSink s hs)
      (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs))
      (bananaSandpileVertexClass s hs) w = 0 := by
  rw [reducedLaplacianHom_apply]
  have hsum : (∑ v, reducedLaplacianMatrix (subdividedBananaGraph s hs) (bananaSink s hs) w v •
      bananaSandpileVertexClass s hs v) = Submodule.Quotient.mk (∑ v,
        reducedLaplacianMatrix (subdividedBananaGraph s hs) (bananaSink s hs) w v •
          Pi.single v (1 : ℤ)) := by
    simp only [bananaSandpileVertexClass, ← Submodule.mkQ_apply, ← map_zsmul, ← map_sum]
  rw [hsum, Submodule.Quotient.mk_eq_zero]
  refine ⟨Pi.single w (1 : ℤ), funext fun v ↦ ?_⟩
  rw [reducedLaplacianHom_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsymm := congrFun (congrFun
    (reducedLaplacianMatrix_isSymm (subdividedBananaGraph s hs) (bananaSink s hs)) v) w
  rw [Matrix.transpose_apply] at hsymm; exact hsymm.symm

private lemma extendByZeroSink_bananaPathEndpoint_lt (i : Fin m) {k : ℕ} (hk : k < s i) :
    extendByZeroSink s hs (bananaSandpileVertexClass s hs) (bananaPathEndpoint s hs i k) =
      bananaSandpileVertexClass s hs (bananaPathEndpointNonSink s hs i hk) := by
  rw [← bananaPathEndpointNonSink_def s hs i hk]
  exact extendByZeroSink_nonSink s hs (bananaSandpileVertexClass s hs) _

/-- Along branch `i`, `[δ_{w_{i, k}}] = (s_i - k) • x_i` in `SandpileGroup` for all `k < s_i`. -/
theorem bananaPathEndpoint_class_eq (i : Fin m) {k : ℕ} (hk : k < s i) :
    Submodule.Quotient.mk (Pi.single (bananaPathEndpointNonSink s hs i hk) (1 : ℤ)) =
      ((s i - k : ℕ) : ℤ) • bananaBranchGen s hs i := by
  let g : ℕ → SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) := fun t ↦
    extendByZeroSink s hs (bananaSandpileVertexClass s hs) (bananaPathEndpoint s hs i (s i - t))
  have hg : ∀ t : ℕ, t ≤ s i → g t = (t : ℤ) • bananaBranchGen s hs i := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht; rcases t with _ | _ | t₀
      · dsimp [g]; rw [bananaPathEndpoint_self, extendByZeroSink_poleOne]; simp
      · dsimp [g]; rw [extendByZeroSink_bananaPathEndpoint_lt s hs i
          (Nat.sub_lt (hs i) zero_lt_one)]; simp [bananaBranchGen_def, bananaSandpileVertexClass]
      · let k₀ : Fin (s i - 1) := ⟨s i - (t₀ + 2), by omega⟩
        have hlap := reducedLaplacianHom_bananaSandpileVertexClass s hs
          (bananaBranchVertexNonSink s hs i k₀)
        rw [reducedLaplacianHom_banana_branchVertex] at hlap
        have hk0 : bananaSandpileVertexClass s hs (bananaBranchVertexNonSink s hs i k₀) =
            g (t₀ + 1) := by
          dsimp [g]; rw [← extendByZeroSink_nonSink s hs (bananaSandpileVertexClass s hs),
            bananaBranchVertexNonSink_def, ← bananaPathEndpoint_succ_of_lt s hs i (by omega)]
          congr 2; omega
        rw [show k₀.val = s i - (t₀ + 2) from rfl, hk0,
          show k₀.val + 2 = s i - t₀ by dsimp [k₀]; omega] at hlap
        change g (t₀ + 2) - (2 : ℤ) • g (t₀ + 1) + g t₀ = 0 at hlap
        rw [ih (t₀ + 1) (by omega) (by omega), ih t₀ (by omega) (by omega)] at hlap
        have hcoef : (2 : ℤ) * ((t₀ + 1 : ℕ) : ℤ) - (t₀ : ℤ) = ((t₀ + 2 : ℕ) : ℤ) := by
          push_cast; ring
        calc g (t₀ + 2) = (g (t₀ + 2) - (2 : ℤ) • (((t₀ + 1 : ℕ) : ℤ) • bananaBranchGen s hs i) +
              ((t₀ : ℕ) : ℤ) • bananaBranchGen s hs i) +
              ((2 : ℤ) • (((t₀ + 1 : ℕ) : ℤ) • bananaBranchGen s hs i) -
                ((t₀ : ℕ) : ℤ) • bananaBranchGen s hs i) := by abel
          _ = ((t₀ + 2 : ℕ) : ℤ) • bananaBranchGen s hs i := by
              rw [hlap, zero_add, smul_smul, sub_eq_add_neg, ← sub_zsmul, hcoef]
  have hev := hg (s i - k) (by omega); dsimp [g] at hev
  rwa [show s i - (s i - k) = k by omega, extendByZeroSink_bananaPathEndpoint_lt s hs i hk] at hev

/-- For every branch `i`, `s_i • x_i = [v₀ - v₁]` in `SandpileGroup`. -/
theorem smul_bananaBranchGen_eq_poleDiff (i : Fin m) :
    (s i : ℤ) • bananaBranchGen s hs i = Submodule.Quotient.mk (bananaPoleDiff s hs) := by
  have h := bananaPathEndpoint_class_eq s hs i (hs i)
  rw [bananaPathEndpointNonSink_zero, Nat.sub_zero, ← bananaPoleDiff_def] at h; exact h.symm

/-- The branch generators sum to zero: `∑ i, x_i = 0` in `SandpileGroup`. -/
theorem sum_bananaBranchGen_eq_zero : ∑ i : Fin m, bananaBranchGen s hs i = 0 := by
  have hlap := reducedLaplacianHom_bananaSandpileVertexClass s hs (bananaPoleZeroNonSink s hs)
  rw [reducedLaplacianHom_banana_poleZero] at hlap
  have hterm : ∀ i : Fin m,
      extendByZeroSink s hs (bananaSandpileVertexClass s hs) (bananaPathEndpoint s hs i 1) -
        bananaSandpileVertexClass s hs (bananaPoleZeroNonSink s hs) =
        -bananaBranchGen s hs i := fun i ↦ by
    have h0 : bananaSandpileVertexClass s hs (bananaPoleZeroNonSink s hs) =
        (s i : ℤ) • bananaBranchGen s hs i := by
      rw [bananaSandpileVertexClass, ← bananaPoleDiff_def]
      exact (smul_bananaBranchGen_eq_poleDiff s hs i).symm
    by_cases h1 : 1 < s i
    · rw [extendByZeroSink_bananaPathEndpoint_lt s hs i h1]
      have heq := bananaPathEndpoint_class_eq s hs i h1
      change bananaSandpileVertexClass s hs (bananaPathEndpointNonSink s hs i h1) =
        ((s i - 1 : ℕ) : ℤ) • bananaBranchGen s hs i at heq
      rw [heq, h0, Int.ofNat_sub (hs i), sub_zsmul]; simp
    · have hs1 : (s i : ℤ) = 1 := (by have := hs i; omega)
      rw [bananaPathEndpoint_of_ge s hs i (by have := hs i; omega), extendByZeroSink_poleOne, h0,
        hs1]; simp
  simp only [hterm, Finset.sum_neg_distrib, neg_eq_zero] at hlap; exact hlap

/-- For `0 < m`, the branch generators `{x_i | i : Fin m}` generate `SandpileGroup B_s`. -/
theorem sandpileGroup_subdividedBananaGraph_span (hm : 0 < m) :
    AddSubgroup.closure (Set.range (bananaBranchGen s hs)) = ⊤ := by
  rw [eq_top_iff]; intro z _
  induction z using Submodule.Quotient.induction_on with
  | H f =>
    have hf : f = ∑ v, f v • Pi.single v (1 : ℤ) := by
      ext w; simp [Finset.sum_apply, Pi.single_apply]
    rw [hf, ← Submodule.mkQ_apply, map_sum]; refine AddSubgroup.sum_mem _ fun v _ ↦ ?_
    rw [map_zsmul, Submodule.mkQ_apply]; refine AddSubgroup.zsmul_mem _ ?_ _
    rcases bananaVertex_eq_cases v.val.val with h0 | h1 | ⟨i, k, hik⟩
    · obtain rfl : v = bananaPoleZeroNonSink s hs := Subtype.ext (Subtype.ext h0)
      change Submodule.Quotient.mk (bananaPoleDiff s hs) ∈ _
      rw [← smul_bananaBranchGen_eq_poleDiff s hs ⟨0, hm⟩]
      refine AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _; exact ⟨⟨0, hm⟩, rfl⟩
    · exact (v.property (Subtype.ext h1)).elim
    · obtain rfl : v = bananaBranchVertexNonSink s hs i k := Subtype.ext (Subtype.ext hik)
      rw [← bananaPathEndpointNonSink_succ s hs i k, bananaPathEndpoint_class_eq]
      refine AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _; exact ⟨i, rfl⟩

end PotentialAndPresentation

/-! ### 4. Pairing Identity and Cyclic Jacobian Theorem -/

section PairingAndCyclic

variable {m : ℕ} (s : Fin m → ℕ) (hs : ∀ i, 0 < s i)

/-- The monodromy pairing `-sandpilePairingSelf` (matching the `D - A` sign convention). -/
noncomputable def bananaMonodromyPairing (hm : 0 < m) :
    SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) →+
      SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) →+ AddCircle (1 : ℝ) :=
  -sandpilePairingSelf (subdividedBananaGraph s hs) (bananaSink s hs)
    (subdividedBananaGraph_connected s hs hm)

theorem bananaMonodromyPairing_def (hm : 0 < m) : bananaMonodromyPairing s hs hm =
    -sandpilePairingSelf (subdividedBananaGraph s hs) (bananaSink s hs)
      (subdividedBananaGraph_connected s hs hm) := (rfl)

@[simp, grind =] theorem bananaMonodromyPairing_apply (hm : 0 < m)
    (x y : SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs)) :
    bananaMonodromyPairing s hs hm x y = -sandpilePairingSelf (subdividedBananaGraph s hs)
      (bananaSink s hs) (subdividedBananaGraph_connected s hs hm) x y := by
  rw [bananaMonodromyPairing_def]; rfl

/-- Evaluation of `sandpilePairingSelf` against `[v₀ - v₁]` via `bananaPotential`. -/
theorem bananaPotential_pairing_eq (hm : 0 < m)
    (D₁ : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → ℤ) :
    sandpilePairingSelf (subdividedBananaGraph s hs) (bananaSink s hs)
        (subdividedBananaGraph_connected s hs hm)
        (Submodule.Quotient.mk (bananaPoleDiff s hs)) (Submodule.Quotient.mk D₁) =
      -((((∑ v, D₁ v * bananaPotential s v.val : ℤ) : ℝ) /
        ((subdividedBananaGraph s hs).spanningTreeCount : ℝ)) : AddCircle (1 : ℝ)) := by
  let G := subdividedBananaGraph s hs; let s₀ := bananaSink s hs
  have hG := subdividedBananaGraph_connected s hs hm
  let M : Matrix (NonSink G s₀) (NonSink G s₀) ℝ :=
    (reducedLaplacianMatrix G s₀).map (Int.cast : ℤ → ℝ)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (reducedLaplacianR_det_ne_zero G s₀ hG)
  have hNpos : (0 : ℝ) < (G.spanningTreeCount : ℝ) := Nat.cast_pos.mpr hG.spanningTreeCount_pos
  have hMpot : M *ᵥ (fun v ↦ (bananaPotential s v.val : ℝ)) =
      -((G.spanningTreeCount : ℝ) • (fun v ↦ (bananaPoleDiff s hs v : ℝ))) := by
    ext v; have hv := congrArg (Int.cast : ℤ → ℝ)
      (congrFun (reducedLaplacianMatrix_mulVec_bananaPotential s hs) v)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, neg_smul, Pi.neg_apply, zsmul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_natCast, M, Matrix.map_apply] at hv ⊢
    exact hv
  have hMinv : M⁻¹ *ᵥ (fun w ↦ (bananaPoleDiff s hs w : ℝ)) =
      fun v ↦ -((bananaPotential s v.val : ℝ) / (G.spanningTreeCount : ℝ)) := by
    have h1 := congrArg (M⁻¹ *ᵥ ·) hMpot
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_smul] at h1
    ext v; have hv := congrFun h1 v; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hv
    have hne : (G.spanningTreeCount : ℝ) ≠ 0 := hNpos.ne'; field_simp [hne]; linarith
  rw [sandpilePairingSelf_mk, hMinv, dotProduct]
  have hsum : (∑ v : NonSink G s₀,
      (D₁ v : ℝ) * -((bananaPotential s v.val : ℝ) / (G.spanningTreeCount : ℝ))) =
      -(((∑ v : NonSink G s₀, D₁ v * bananaPotential s v.val : ℤ) : ℝ) /
        (G.spanningTreeCount : ℝ)) := by
    simp only [div_eq_mul_inv, mul_neg, ← mul_assoc]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; push_cast; ring
  rw [hsum, AddCircle.coe_neg]

theorem bananaMonodromyPairing_poleDiff_eq (hm : 0 < m)
    (D₁ : NonSink (subdividedBananaGraph s hs) (bananaSink s hs) → ℤ) :
    bananaMonodromyPairing s hs hm (Submodule.Quotient.mk (bananaPoleDiff s hs))
        (Submodule.Quotient.mk D₁) =
      ((((∑ v, D₁ v * bananaPotential s v.val : ℤ) : ℝ) /
        ((subdividedBananaGraph s hs).spanningTreeCount : ℝ)) : AddCircle (1 : ℝ)) := by
  rw [bananaMonodromyPairing_apply, bananaPotential_pairing_eq s hs hm, neg_neg]

/-- If `∑ i, b_i = p ^ r` for a prime `p`, then `0 < m`. -/
theorem pos_of_sum_bananaBranchWeight_eq_prime_pow {s : Fin m → ℕ} {p r : ℕ}
    (hp : p.Prime) (hsum : ∑ i : Fin m, bananaBranchWeight s i = p ^ r) : 0 < m := by
  by_contra hm0; obtain rfl : m = 0 := (by omega)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  have hpos : 0 < p ^ r := pow_pos hp.pos r; omega

private noncomputable def bananaPoleZModHom {p r : ℕ} (hp : p.Prime)
    (hsum : ∑ i : Fin m, bananaBranchWeight s i = p ^ r) :
    ZMod (p ^ r) →+ SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) :=
  let hG := subdividedBananaGraph_connected s hs
    (pos_of_sum_bananaBranchWeight_eq_prime_pow hp hsum)
  let D₀ : SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) :=
    Submodule.Quotient.mk (bananaPoleDiff s hs)
  have hcard :
      Nat.card (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs)) = p ^ r := by
    rw [natCard_sandpileGroup_eq_spanningTreeCount _ _ hG,
      spanningTreeCount_subdividedBananaGraph s hs, hsum]
  have hkill : (zmultiplesHom _ D₀) ((p ^ r : ℕ) : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← hcard]
    have : Finite (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs)) :=
      finite_sandpileGroup _ _ hG
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (x := D₀))
  ZMod.lift (p ^ r) ⟨zmultiplesHom _ D₀, hkill⟩

private lemma bananaPoleZModHom_coe_int {p r : ℕ} (hp : p.Prime)
    (hsum : ∑ i : Fin m, bananaBranchWeight s i = p ^ r) (k : ℤ) :
    bananaPoleZModHom s hs hp hsum (k : ZMod (p ^ r)) =
      k • Submodule.Quotient.mk (bananaPoleDiff s hs) := by
  rw [bananaPoleZModHom, ZMod.lift_coe, zmultiplesHom_apply]

section CyclicProposition

variable {p r : ℕ} (hp : p.Prime) (hsum : ∑ i : Fin m, bananaBranchWeight s i = p ^ r)
  (hcop : ∀ i : Fin m, Nat.Coprime (s i) p)
include hp hsum hcop

private lemma bananaPoleZModHom_bijective :
    Function.Bijective (bananaPoleZModHom s hs hp hsum) := by
  let hm := pos_of_sum_bananaBranchWeight_eq_prime_pow hp hsum
  let hG := subdividedBananaGraph_connected s hs hm
  let D₀ : SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) :=
    Submodule.Quotient.mk (bananaPoleDiff s hs)
  have hcard :
      Nat.card (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs)) = p ^ r := by
    rw [natCard_sandpileGroup_eq_spanningTreeCount _ _ hG,
      spanningTreeCount_subdividedBananaGraph s hs, hsum]
  have hzmult : AddSubgroup.zmultiples D₀ = ⊤ := by
    rw [eq_top_iff, ← sandpileGroup_subdividedBananaGraph_span s hs hm, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have hcop_card : (Nat.card (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs))).gcd
        (s i) = 1 := by rw [hcard]; exact ((hcop i).pow_right r).symm
    have hinv := zmod_val_inv_nsmul_nsmul hcop_card (bananaBranchGen s hs i)
    have hs_eq : s i • bananaBranchGen s hs i = D₀ := by
      rw [← natCast_zsmul]; exact smul_bananaBranchGen_eq_poleDiff s hs i
    rw [hs_eq] at hinv; rw [← hinv]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples D₀) _
  have hsurj : Function.Surjective (bananaPoleZModHom s hs hp hsum) := fun z ↦ by
    obtain ⟨k, hk⟩ :=
      AddSubgroup.mem_zmultiples_iff.mp (hzmult ▸ trivial : z ∈ AddSubgroup.zmultiples D₀)
    exact ⟨(k : ZMod (p ^ r)), (bananaPoleZModHom_coe_int s hs hp hsum k).trans hk⟩
  have hne0 : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : Finite (ZMod (p ^ r)) := inferInstance
  have : Finite (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs)) :=
    finite_sandpileGroup _ _ hG
  let _ : Fintype (ZMod (p ^ r)) := Fintype.ofFinite _
  let _ : Fintype (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs)) :=
    Fintype.ofFinite _
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨hsurj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩

/-- **Gaudet--Jensen--Ranganathan--Wawrykow--Weisman (2018) Cyclic Jacobian Proposition**:
if `p` is prime, `∑ i, b_i = p^r`, and `gcd(s_i, p) = 1` for all `i`, then `SandpileGroup B_s ≃+
ZMod (p ^ r)` via an isomorphism sending `[v₀ - v₁]` to `1`. -/
noncomputable def bananaSandpileGroupEquivZMod :
    SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) ≃+ ZMod (p ^ r) :=
  (AddEquiv.ofBijective (bananaPoleZModHom s hs hp hsum)
    (bananaPoleZModHom_bijective s hs hp hsum hcop)).symm

@[simp, grind =] theorem bananaSandpileGroupEquivZMod_symm_intCast (k : ℤ) :
    (bananaSandpileGroupEquivZMod s hs hp hsum hcop).symm k =
      k • Submodule.Quotient.mk (bananaPoleDiff s hs) :=
  bananaPoleZModHom_coe_int s hs hp hsum k

@[simp, grind =] theorem bananaSandpileGroupEquivZMod_symm_natCast (k : ℕ) :
    (bananaSandpileGroupEquivZMod s hs hp hsum hcop).symm k =
      k • Submodule.Quotient.mk (bananaPoleDiff s hs) := by
  simpa [natCast_zsmul] using
    bananaSandpileGroupEquivZMod_symm_intCast s hs hp hsum hcop (k : ℤ)

@[simp, grind =] theorem bananaSandpileGroupEquivZMod_symm_one :
    (bananaSandpileGroupEquivZMod s hs hp hsum hcop).symm 1 =
      Submodule.Quotient.mk (bananaPoleDiff s hs) := by
  simpa using bananaSandpileGroupEquivZMod_symm_intCast s hs hp hsum hcop 1

@[simp, grind =] theorem bananaSandpileGroupEquivZMod_poleDiff :
    bananaSandpileGroupEquivZMod s hs hp hsum hcop
        (Submodule.Quotient.mk (bananaPoleDiff s hs)) = 1 := by
  rw [← bananaSandpileGroupEquivZMod_symm_one s hs hp hsum hcop,
    AddEquiv.apply_symm_apply]

/-- Under the Gaudet--Jensen--Ranganathan--Wawrykow--Weisman hypotheses, `SandpileGroup B_s` is
cyclic. -/
theorem subdividedBananaGraph_isAddCyclic :
    IsAddCyclic (SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs)) :=
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let e := bananaSandpileGroupEquivZMod s hs hp hsum hcop
  ⟨⟨e.symm 1, fun z ↦ ⟨((e z).val : ℤ), by
    dsimp only; rw [bananaSandpileGroupEquivZMod_symm_one,
      ← bananaSandpileGroupEquivZMod_symm_intCast s hs hp hsum hcop,
      Int.cast_natCast, ZMod.natCast_zmod_val, e.symm_apply_apply]⟩⟩⟩

/-- **Pairing formula for `sandpilePairingSelf`** under
`bananaSandpileGroupEquivZMod`. -/
theorem subdividedBananaGraph_pairing_formula (x y : ZMod (p ^ r)) :
    sandpilePairingSelf (subdividedBananaGraph s hs) (bananaSink s hs)
        (subdividedBananaGraph_connected s hs
          (pos_of_sum_bananaBranchWeight_eq_prime_pow hp hsum))
        ((bananaSandpileGroupEquivZMod s hs hp hsum hcop).symm x)
        ((bananaSandpileGroupEquivZMod s hs hp hsum hcop).symm y) =
      -((((∏ i : Fin m, s i : ℕ) : ℝ) * (x.val : ℝ) * (y.val : ℝ)) /
        ((p : ℝ) ^ r) : AddCircle (1 : ℝ)) := by
  have hne0 : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let hm := pos_of_sum_bananaBranchWeight_eq_prime_pow hp hsum
  let e := bananaSandpileGroupEquivZMod s hs hp hsum hcop
  let D₀ : SandpileGroup (subdividedBananaGraph s hs) (bananaSink s hs) :=
    Submodule.Quotient.mk (bananaPoleDiff s hs)
  have hx : e.symm x = x.val • D₀ := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact bananaSandpileGroupEquivZMod_symm_natCast s hs hp hsum hcop x.val
  have hy : e.symm y = y.val • D₀ := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    exact bananaSandpileGroupEquivZMod_symm_natCast s hs hp hsum hcop y.val
  change sandpilePairingSelf (subdividedBananaGraph s hs) (bananaSink s hs)
      (subdividedBananaGraph_connected s hs hm) (e.symm x) (e.symm y) = _
  rw [hx, hy, map_nsmul, map_nsmul, AddMonoidHom.smul_apply, smul_comm, ← mul_smul]
  have hbase : sandpilePairingSelf (subdividedBananaGraph s hs) (bananaSink s hs)
      (subdividedBananaGraph_connected s hs hm) D₀ D₀ =
      -((((∏ i : Fin m, s i : ℕ) : ℝ) / ((p : ℝ) ^ r)) : AddCircle (1 : ℝ)) := by
    rw [bananaPotential_pairing_eq s hs hm (bananaPoleDiff s hs),
      Finset.sum_eq_single (bananaPoleZeroNonSink s hs)]
    · rw [bananaPoleDiff_apply_poleZero, one_mul]
      change -((((bananaPotential s (bananaPoleZero s) : ℤ) : ℝ) /
          ((subdividedBananaGraph s hs).spanningTreeCount : ℝ)) : AddCircle (1 : ℝ)) = _
      rw [bananaPotential_poleZero, spanningTreeCount_subdividedBananaGraph s hs, hsum]
      push_cast; rfl
    · intro v _ hne; simp [bananaPoleDiff_apply_of_ne s hs hne]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hbase, smul_neg, ← AddCircle.coe_nsmul, nsmul_eq_mul]; congr 2; push_cast; ring

/-- **Monodromy pairing formula** (`-sandpilePairingSelf`, positive-definite `D - A` sign
convention) matching Gaudet--Jensen--Ranganathan--Wawrykow--Weisman (2018):
`⟨e.symm x, e.symm y⟩ = ((∏ i, s_i) * x * y / p ^ r) mod ℤ`. -/
theorem bananaMonodromyPairing_formula (x y : ZMod (p ^ r)) :
    bananaMonodromyPairing s hs (pos_of_sum_bananaBranchWeight_eq_prime_pow hp hsum)
        ((bananaSandpileGroupEquivZMod s hs hp hsum hcop).symm x)
        ((bananaSandpileGroupEquivZMod s hs hp hsum hcop).symm y) =
      ((((∏ i : Fin m, s i : ℕ) : ℝ) * (x.val : ℝ) * (y.val : ℝ)) /
        ((p : ℝ) ^ r) : AddCircle (1 : ℝ)) := by
  rw [bananaMonodromyPairing_apply,
    subdividedBananaGraph_pairing_formula s hs hp hsum hcop x y, neg_neg]

end CyclicProposition

end PairingAndCyclic

/-! ### 5. Concrete Cyclic and Sharpness Witnesses -/

section Witnesses

/-- Branch lengths `(1, 2)` for the cyclic witness `B_{(1, 2)}` (`p = 3`, `r = 1`). -/
def bananaOneTwoLengths : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2

theorem bananaOneTwoLengths_def :
    bananaOneTwoLengths = fun i : Fin 2 ↦ if i = 0 then 1 else 2 := (rfl)

@[simp, grind =] theorem bananaOneTwoLengths_zero : bananaOneTwoLengths 0 = 1 := by
  simp [bananaOneTwoLengths_def]

@[simp, grind =] theorem bananaOneTwoLengths_one : bananaOneTwoLengths 1 = 2 := by
  simp [bananaOneTwoLengths_def]

theorem bananaOneTwo_pos : ∀ i : Fin 2, 0 < bananaOneTwoLengths i := fun i ↦ by
  fin_cases i <;> simp

/-- Concrete cyclic witness `B_{(1, 2)}`: `p = 3`, `r = 1`, `τ = 3`, `SandpileGroup ≃+ ZMod 3`,
`[v₀ - v₁]` has order `3`, and `⟨[v₀ - v₁], [v₀ - v₁]⟩ = 2/3 ≠ 0`. -/
theorem bananaOneTwo_witness :
    let G := subdividedBananaGraph bananaOneTwoLengths bananaOneTwo_pos
    let s₀ := bananaSink bananaOneTwoLengths bananaOneTwo_pos
    G.spanningTreeCount = 3 ∧ Nat.card (SandpileGroup G s₀) = 3 ∧
      IsAddCyclic (SandpileGroup G s₀) ∧
      addOrderOf (Submodule.Quotient.mk (bananaPoleDiff bananaOneTwoLengths bananaOneTwo_pos) :
        SandpileGroup G s₀) = 3 ∧
      (∃ e : SandpileGroup G s₀ ≃+ ZMod 3,
        e (Submodule.Quotient.mk (bananaPoleDiff bananaOneTwoLengths bananaOneTwo_pos)) = 1 ∧
        bananaMonodromyPairing bananaOneTwoLengths bananaOneTwo_pos (by omega : 0 < 2)
          (e.symm 1) (e.symm 1) = ((2 / 3 : ℝ) : AddCircle (1 : ℝ)) ∧
        ((2 / 3 : ℝ) : AddCircle (1 : ℝ)) ≠ 0) := by
  intro G s₀
  have hp : Nat.Prime 3 := by decide
  have hsum : ∑ i : Fin 2, bananaBranchWeight bananaOneTwoLengths i = 3 ^ 1 := by
    rw [Fin.sum_univ_two, bananaBranchWeight_def, bananaBranchWeight_def,
      show Finset.univ.erase (0 : Fin 2) = {1} from by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} from by decide]; simp
  have hcop : ∀ i : Fin 2, Nat.Coprime (bananaOneTwoLengths i) 3 := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [bananaOneTwoLengths_zero]; decide
    · rw [bananaOneTwoLengths_one]; decide
  have hst : G.spanningTreeCount = 3 := by
    rw [spanningTreeCount_subdividedBananaGraph bananaOneTwoLengths bananaOneTwo_pos, hsum]
    norm_num
  have hcard : Nat.card (SandpileGroup G s₀) = 3 := by
    rw [natCard_sandpileGroup_eq_spanningTreeCount G s₀
      (subdividedBananaGraph_connected bananaOneTwoLengths bananaOneTwo_pos (by omega)), hst]
  have hcyc := subdividedBananaGraph_isAddCyclic bananaOneTwoLengths bananaOneTwo_pos hp hsum hcop
  let e := bananaSandpileGroupEquivZMod bananaOneTwoLengths bananaOneTwo_pos hp hsum hcop
  have hord : addOrderOf (Submodule.Quotient.mk
      (bananaPoleDiff bananaOneTwoLengths bananaOneTwo_pos) : SandpileGroup G s₀) = 3 := by
    have h1 := e.addOrderOf_eq
      (Submodule.Quotient.mk (bananaPoleDiff bananaOneTwoLengths bananaOneTwo_pos))
    rw [bananaSandpileGroupEquivZMod_poleDiff] at h1
    simpa [ZMod.addOrderOf_one] using h1.symm
  have hpair := bananaMonodromyPairing_formula bananaOneTwoLengths bananaOneTwo_pos hp hsum hcop
    (1 : ZMod 3) (1 : ZMod 3)
  have hprod : (∏ i : Fin 2, bananaOneTwoLengths i : ℕ) = 2 := by rw [Fin.prod_univ_two]; simp
  have hval1 : (1 : ZMod (3 ^ 1)).val = 1 := by decide
  have hpair' : bananaMonodromyPairing bananaOneTwoLengths bananaOneTwo_pos (by omega : 0 < 2)
      (e.symm 1) (e.symm 1) = ((2 / 3 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hpair, hprod, hval1]; norm_num
  have hne0 : ((2 / 3 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0; obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    have hn3 : (3 * n : ℤ) = 2 := by
      have : ((3 * n : ℤ) : ℝ) = (2 : ℝ) := by
        push_cast; linarith [show (n : ℝ) = 2 / 3 by simpa using hn]
      exact_mod_cast this
    omega
  exact ⟨hst, hcard, hcyc, hord, e, bananaSandpileGroupEquivZMod_poleDiff
    bananaOneTwoLengths bananaOneTwo_pos hp hsum hcop, hpair', hne0⟩

/-- Branch lengths `(3, 3, 3)` for the sharpness witness `B_{(3, 3, 3)}` (`p = 3`, `r = 3`). -/
def bananaThreeThreeThreeLengths : Fin 3 → ℕ := fun _ ↦ 3

theorem bananaThreeThreeThreeLengths_def :
    bananaThreeThreeThreeLengths = fun _ : Fin 3 ↦ 3 := (rfl)

@[simp, grind =] theorem bananaThreeThreeThreeLengths_apply (i : Fin 3) :
    bananaThreeThreeThreeLengths i = 3 := by rw [bananaThreeThreeThreeLengths_def]

theorem bananaThreeThreeThree_pos : ∀ i : Fin 3, 0 < bananaThreeThreeThreeLengths i :=
  fun _ ↦ by simp

/-- Sharpness witness `B_{(3, 3, 3)}`: `τ(B_{(3, 3, 3)}) = 27 = 3 ^ 3`, `B_{(3, 3, 3)}` is
simple, `gcd(s_i, 3) = 3 ≠ 1`, `[v₀ - v₁] ≠ 0` yet `3 • [v₀ - v₁] = 0`, and every element is
killed by `9` so `SandpileGroup` is not cyclic. -/
theorem bananaThreeThreeThree_witness :
    let G := subdividedBananaGraph bananaThreeThreeThreeLengths bananaThreeThreeThree_pos
    let s₀ := bananaSink bananaThreeThreeThreeLengths bananaThreeThreeThree_pos
    let D₀ : SandpileGroup G s₀ := Submodule.Quotient.mk
      (bananaPoleDiff bananaThreeThreeThreeLengths bananaThreeThreeThree_pos)
    G.Simple ∧ G.spanningTreeCount = 27 ∧ Nat.card (SandpileGroup G s₀) = 27 ∧
      (∀ i : Fin 3, ¬ Nat.Coprime (bananaThreeThreeThreeLengths i) 3) ∧
      D₀ ≠ 0 ∧ (3 : ℕ) • D₀ = 0 ∧ AddSubgroup.zmultiples D₀ ≠ ⊤ ∧
      (∀ z : SandpileGroup G s₀, (9 : ℕ) • z = 0) ∧ ¬ IsAddCyclic (SandpileGroup G s₀) := by
  intro G s₀ D₀
  have hsimp := simple_subdividedBananaGraph bananaThreeThreeThreeLengths
    bananaThreeThreeThree_pos fun _ ↦ by simp
  have hst : G.spanningTreeCount = 27 := by
    rw [spanningTreeCount_subdividedBananaGraph]
    have hbw : ∀ i : Fin 3, bananaBranchWeight bananaThreeThreeThreeLengths i = 9 := fun i ↦ by
      rw [bananaBranchWeight_def,
        Finset.prod_congr rfl fun j _ ↦ bananaThreeThreeThreeLengths_apply j, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      norm_num
    simp [hbw]
  have hconn := subdividedBananaGraph_connected bananaThreeThreeThreeLengths
    bananaThreeThreeThree_pos (by omega)
  have hcard : Nat.card (SandpileGroup G s₀) = 27 := by
    rw [natCard_sandpileGroup_eq_spanningTreeCount G s₀ hconn, hst]
  have hncop : ∀ i : Fin 3, ¬ Nat.Coprime (bananaThreeThreeThreeLengths i) 3 := fun i ↦ by
    rw [bananaThreeThreeThreeLengths_apply]; decide
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0; rw [show D₀ = Submodule.Quotient.mk
        (bananaPoleDiff bananaThreeThreeThreeLengths bananaThreeThreeThree_pos) from rfl,
      Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u, hu⟩ := h0
    let s := bananaThreeThreeThreeLengths; let hs := bananaThreeThreeThree_pos
    let uExt := extendByZeroSink s hs u
    have hstep : ∀ (i : Fin 3) (k : Fin 2),
        uExt (bananaPathEndpoint s hs i k.val) - 2 * uExt (bananaPathEndpoint s hs i (k.val + 1)) +
          uExt (bananaPathEndpoint s hs i (k.val + 2)) = 0 := fun i k ↦ by
      have hk := congrFun hu (bananaBranchVertexNonSink s hs i ⟨k.val, by simp [s]; omega⟩)
      rw [reducedLaplacianHom_banana_branchVertex, bananaPoleDiff_apply_of_ne _ _
        (fun h ↦ bananaBranchVertex_ne_bananaPoleZero _ i _ (congrArg (fun t ↦ t.val.val) h)),
        ← extendByZeroSink_nonSink s hs u, bananaBranchVertexNonSink_def,
        ← bananaPathEndpoint_succ_of_lt s hs i (by simp [s]; omega)] at hk
      simpa only [smul_eq_mul] using hk
    have hbranch : ∀ i : Fin 3,
        uExt (bananaPoleZero s) = 3 * uExt (bananaPathEndpoint s hs i 2) ∧
        uExt (bananaPathEndpoint s hs i 1) = 2 * uExt (bananaPathEndpoint s hs i 2) := fun i ↦ by
      have h0 := hstep i 0; have h1 := hstep i 1
      have he3 : uExt (bananaPathEndpoint s hs i 3) = 0 := by
        dsimp only [uExt]
        rw [bananaPathEndpoint_of_ge s hs i (by simp [s]), extendByZeroSink_poleOne]
      dsimp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd] at h0 h1
      rw [bananaPathEndpoint_zero] at h0; rw [he3, add_zero] at h1; constructor <;> linarith
    have hv0 := congrFun hu (bananaPoleZeroNonSink s hs)
    rw [reducedLaplacianHom_banana_poleZero, bananaPoleDiff_apply_poleZero,
      ← extendByZeroSink_nonSink s hs u, bananaPoleZeroNonSink_def] at hv0
    have hterm : ∀ i : Fin 3,
        uExt (bananaPathEndpoint s hs i 1) - uExt (bananaPoleZero s) =
          -uExt (bananaPathEndpoint s hs 0 2) := fun i ↦ by
      have h1 := (hbranch i).2; have h0' := (hbranch i).1
      have hconst : uExt (bananaPathEndpoint s hs i 2) = uExt (bananaPathEndpoint s hs 0 2) := by
        have h00 := (hbranch 0).1; linarith
      rw [h1, h0', hconst]; ring
    change ∑ i : Fin 3, (uExt (bananaPathEndpoint s hs i 1) - uExt (bananaPoleZero s)) = 1 at hv0
    simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hv0; omega
  have h3D₀ : (3 : ℕ) • D₀ = 0 := by
    have h1 : (3 : ℤ) • D₀ = ∑ i : Fin 3, (bananaThreeThreeThreeLengths i : ℤ) •
        bananaBranchGen bananaThreeThreeThreeLengths bananaThreeThreeThree_pos i := by
      rw [Fin.sum_univ_three, show (3 : ℤ) = 1 + 1 + 1 by norm_num,
        add_zsmul, add_zsmul, one_zsmul]
      simp only [smul_bananaBranchGen_eq_poleDiff]; rfl
    rw [← natCast_zsmul]; refine h1.trans ?_
    simp only [bananaThreeThreeThreeLengths_apply, Nat.cast_ofNat, ← Finset.smul_sum,
      sum_bananaBranchGen_eq_zero, smul_zero]
  have hnotgen : AddSubgroup.zmultiples D₀ ≠ ⊤ := by
    intro htop
    have hcard_sub : Nat.card (AddSubgroup.zmultiples D₀) = 27 := by rw [htop]; simpa using hcard
    have hord_le : addOrderOf D₀ ≤ 3 :=
      Nat.le_of_dvd (by decide) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3D₀)
    rw [Nat.card_zmultiples] at hcard_sub; omega
  have h9kill : ∀ z : SandpileGroup G s₀, (9 : ℕ) • z = 0 := by
    have hkill_gen : ∀ i : Fin 3, (9 : ℕ) •
        bananaBranchGen bananaThreeThreeThreeLengths bananaThreeThreeThree_pos i = 0 := fun i ↦ by
      rw [show (9 : ℕ) = 3 * 3 from rfl, mul_comm, mul_nsmul,
        show (3 : ℕ) • bananaBranchGen bananaThreeThreeThreeLengths bananaThreeThreeThree_pos i =
          (bananaThreeThreeThreeLengths i : ℤ) •
            bananaBranchGen bananaThreeThreeThreeLengths bananaThreeThreeThree_pos i by
          rw [natCast_zsmul, bananaThreeThreeThreeLengths_apply],
        smul_bananaBranchGen_eq_poleDiff]
      exact h3D₀
    have hsub : AddSubgroup.closure
          (Set.range (bananaBranchGen bananaThreeThreeThreeLengths bananaThreeThreeThree_pos)) ≤
        AddMonoidHom.ker (nsmulAddMonoidHom (α := SandpileGroup G s₀) 9) := by
      rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hkill_gen i
    rw [sandpileGroup_subdividedBananaGraph_span bananaThreeThreeThreeLengths
      bananaThreeThreeThree_pos (by omega), top_le_iff] at hsub
    exact fun z ↦ hsub.ge trivial
  have hncyc : ¬ IsAddCyclic (SandpileGroup G s₀) := by
    rintro ⟨g, hg⟩; have : Finite (SandpileGroup G s₀) := finite_sandpileGroup G s₀ hconn
    have htop : AddSubgroup.zmultiples g = ⊤ := by
      rw [eq_top_iff]; intro z _; obtain ⟨k, hk⟩ := hg z; exact ⟨k, hk⟩
    have hord : addOrderOf g = 27 := by rw [← Nat.card_zmultiples, htop]; simpa using hcard
    have hle : addOrderOf g ≤ 9 :=
      Nat.le_of_dvd (by decide) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h9kill g))
    omega
  exact ⟨hsimp, hst, hcard, hncop, hD₀_ne, h3D₀, hnotgen, h9kill, hncyc⟩

end Witnesses

end Sandpile
