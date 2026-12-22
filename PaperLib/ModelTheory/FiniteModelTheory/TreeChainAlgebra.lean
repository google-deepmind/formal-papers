/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ternary-Tree Chain Algebra for Cyclic Prime-Power CFI Structures

This module constructs invertible group-algebra elements in `AddMonoidAlgebra (ZMod p) (Chain m q)`
(where `q = 2 ^ i` and `Chain m q` is the group of oriented `1`-chains on the complete graph `K_m`
with coefficients in `ZMod q`) supported on an embedded complete `3`-ary tree of height `h`.

For any subset `U ⊆ Fin m` of cardinality at most `h`, projecting the group-algebra element onto
the edges incident to `U` produces a formal linear combination of local `1`-chains whose boundary
equals `2 ^ (i - 1)` at the tree root and `0` at every other vertex of `U`. Both the characteristic
`2` case (splitting flow `2 ^ h = 2 ^ (h - 1) + 2 ^ (h - 1)` across two of three subtrees) and
the odd-prime case (using `2⁻¹ (A₀ + A₁ + A₂ - A₀ A₁ A₂)` with involutive flow `2 ^ (i - 1)`)
yield invertible elements in `AddMonoidAlgebra (ZMod p) (Chain m q)`, powering the prime-uniform
invertible-map game for `FP + rk`.

## Main definitions

* `PaperLib.FiniteModelTheory.EdgeIdx`, `PaperLib.FiniteModelTheory.Chain`: oriented edges of
  `K_m` and `1`-chains with coefficients in `ZMod q`.
* `PaperLib.FiniteModelTheory.directedEdgeChain`, `PaperLib.FiniteModelTheory.boundary`,
  `PaperLib.FiniteModelTheory.projChain`: elementary edge chains, boundary map, and projection onto
  edges touching a vertex subset.
* `PaperLib.FiniteModelTheory.EmbeddedTree`: complete rooted `3`-ary tree of height `h` embedded
  in `Fin m`.
* `PaperLib.FiniteModelTheory.treeAlphaTwo`, `PaperLib.FiniteModelTheory.treeAlphaOdd`: recursive
  invertible group-algebra elements over `ZMod 2` and `ZMod p` (`p` odd prime).

## Main results

* `PaperLib.FiniteModelTheory.sum_boundary`: the sum of `boundary c v` over all vertices is `0`.
* `PaperLib.FiniteModelTheory.exists_embeddedTree`: any vertex subset of size `≥ 3 ^ (h + 1)`
  containing `u₀` admits a vertex-disjoint `EmbeddedTree m h` rooted at `u₀`.
* `PaperLib.FiniteModelTheory.treeAlphaTwo_pow_eq_one`,
  `PaperLib.FiniteModelTheory.treeAlphaOdd_sq_eq_one`: explicit invertibility of `treeAlphaTwo`
  and `treeAlphaOdd`.
* `PaperLib.FiniteModelTheory.treeAlphaTwo_clean`, `PaperLib.FiniteModelTheory.treeAlphaOdd_clean`:
  for every `U` with `(U ∩ T.verts).card ≤ h`, every chain in the support of the `U`-projection
  satisfies the exact root-twist boundary condition on `U ∩ T.verts`.
* `PaperLib.FiniteModelTheory.exists_chain_extension`: every locally valid `1`-chain on `U`
  vanishing on `P` extends to a global `1`-chain moving the twist `2 ^ (i - 1)` to an untouched
  vertex outside `P ∪ U`.

## References

* M. Lichter, *Separating Rank Logic from Polynomial Time*, Journal of the ACM **70**(2),
  pp. 14:1–14:53, 2023, DOI `10.1145/3572916`.
* A. Dawar and B. Holm, *Pebble games with algebraic rules*, Fundamenta Informaticae **150**(3–4),
  pp. 281–316, 2017.
* Anatole Dahan, *Group Order Logic*, arXiv:2505.15359 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteModelTheory

/-! ### 1. Oriented Edges, 1-Chains, Boundary, and Edge Projection -/

/-- An oriented edge `(src, dst)` of the complete graph `K_m` with `src < dst`. -/
@[ext] structure EdgeIdx (m : ℕ) : Type where
  /-- Smaller endpoint of the oriented edge. -/
  src : Fin m
  /-- Larger endpoint of the oriented edge. -/
  dst : Fin m
  /-- Strict ordering `src < dst`. -/
  lt : src < dst
deriving DecidableEq

/-- `Fintype` instance on `EdgeIdx m`. -/
instance instFintypeEdgeIdx (m : ℕ) : Fintype (EdgeIdx m) :=
  Fintype.ofEquiv {p : Fin m × Fin m // p.1 < p.2}
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun e => ⟨(e.src, e.dst), e.lt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The additive abelian group of `1`-chains on `K_m` with coefficients in `ZMod q`. -/
abbrev Chain (m q : ℕ) : Type := EdgeIdx m → ZMod q

/-- The elementary `1`-chain sending flow `s` from `u` to `w` along the edge `{u, w}`. -/
@[expose] def directedEdgeChain {m q : ℕ} (u w : Fin m) (s : ZMod q) : Chain m q :=
  fun e =>
    if e.src = u ∧ e.dst = w then s
    else if e.src = w ∧ e.dst = u then -s
    else 0

/-- `directedEdgeChain u w s` vanishes on every edge whose endpoints differ from `{u, w}`. -/
theorem directedEdgeChain_eq_zero {m q : ℕ} {u w : Fin m} {s : ZMod q} {e : EdgeIdx m}
    (h1 : ¬ (e.src = u ∧ e.dst = w)) (h2 : ¬ (e.src = w ∧ e.dst = u)) :
    directedEdgeChain u w s e = 0 := by
  simp [directedEdgeChain, h1, h2]

/-- The boundary `(∂ c)(v) = ∑_{e = (v, ·)} c(e) - ∑_{e = (·, v)} c(e)` of a `1`-chain `c`. -/
@[expose] def boundary {m q : ℕ} (c : Chain m q) (v : Fin m) : ZMod q :=
  ∑ e : EdgeIdx m, ((if e.src = v then c e else 0) - (if e.dst = v then c e else 0))

/-- Expansion of `boundary c v` as a sum over oriented edges of `K_m`. -/
theorem boundary_eq_sum {m q : ℕ} (c : Chain m q) (v : Fin m) :
    boundary c v =
      ∑ e : EdgeIdx m, ((if e.src = v then c e else 0) - (if e.dst = v then c e else 0)) :=
  rfl

/-- `boundary 0 v = 0`. -/
@[simp] theorem boundary_zero {m q : ℕ} (v : Fin m) : boundary (0 : Chain m q) v = 0 := by
  simp [boundary]

/-- `boundary` is additive in the chain. -/
theorem boundary_add {m q : ℕ} (c₁ c₂ : Chain m q) (v : Fin m) :
    boundary (c₁ + c₂) v = boundary c₁ v + boundary c₂ v := by
  simp only [boundary, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- `boundary` respects negation. -/
theorem boundary_neg {m q : ℕ} (c : Chain m q) (v : Fin m) :
    boundary (-c) v = -boundary c v := by
  simp only [boundary, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- `boundary` commutes with finite sums. -/
theorem boundary_sum {m q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain m q) (v : Fin m) :
    boundary (∑ a ∈ s, f a) v = ∑ a ∈ s, boundary (f a) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, boundary_add, ih, Finset.sum_insert ha]

/-- The sum of `boundary c v` over all vertices `v : Fin m` vanishes identically. -/
theorem sum_boundary {m q : ℕ} (c : Chain m q) : ∑ v : Fin m, boundary c v = 0 := by
  simp only [boundary]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp

/-- Boundary of an elementary directed edge chain. -/
theorem boundary_directedEdgeChain {m q : ℕ} (u w : Fin m) (s : ZMod q) (v : Fin m) :
    boundary (directedEdgeChain u w s) v = (if u = v then s else 0) - (if w = v then s else 0) := by
  rcases lt_trichotomy u w with hlt | rfl | hgt
  · let e₀ : EdgeIdx m := ⟨u, w, hlt⟩
    have hsum : boundary (directedEdgeChain u w s) v =
        (if e₀.src = v then directedEdgeChain u w s e₀ else 0) -
          (if e₀.dst = v then directedEdgeChain u w s e₀ else 0) := by
      unfold boundary
      refine Finset.sum_eq_single e₀ (fun e _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have h1 : ¬ (e.src = u ∧ e.dst = w) := fun ⟨hs, hd⟩ => hne (EdgeIdx.ext hs hd)
      have h2 : ¬ (e.src = w ∧ e.dst = u) := fun ⟨hs, hd⟩ => by
        have := e.lt; rw [hs, hd] at this; exact lt_asymm hlt this
      simp [directedEdgeChain, h1, h2]
    rw [hsum]
    simp [e₀, directedEdgeChain]
  · simp only [sub_self]
    unfold boundary
    refine Finset.sum_eq_zero fun e _ => ?_
    have h1 : ¬ (e.src = u ∧ e.dst = u) := fun ⟨hs, hd⟩ => by
      have := e.lt; rw [hs, hd] at this; exact lt_irrefl _ this
    simp [directedEdgeChain, h1]
  · let e₀ : EdgeIdx m := ⟨w, u, hgt⟩
    have hsum : boundary (directedEdgeChain u w s) v =
        (if e₀.src = v then directedEdgeChain u w s e₀ else 0) -
          (if e₀.dst = v then directedEdgeChain u w s e₀ else 0) := by
      unfold boundary
      refine Finset.sum_eq_single e₀ (fun e _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have h1 : ¬ (e.src = u ∧ e.dst = w) := fun ⟨hs, hd⟩ => by
        have := e.lt; rw [hs, hd] at this; exact lt_asymm hgt this
      have h2 : ¬ (e.src = w ∧ e.dst = u) := fun ⟨hs, hd⟩ => hne (EdgeIdx.ext hs hd)
      simp [directedEdgeChain, h1, h2]
    rw [hsum]
    have hne : ¬ (w = u ∧ u = w) := fun ⟨h, _⟩ => ne_of_lt hgt h
    simp only [e₀, directedEdgeChain, hne, ↓reduceIte, and_self]
    split_ifs <;> ring

/-- Projection endomorphism of `Chain m q` keeping only edges with at least one endpoint in `U`. -/
@[expose] def projChain {m q : ℕ} (U : Finset (Fin m)) : Chain m q →+ Chain m q where
  toFun c e := if e.src ∈ U ∨ e.dst ∈ U then c e else 0
  map_zero' := by funext e; simp
  map_add' c₁ c₂ := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp

/-- `projChain U c` agrees with `c` on every edge touching `U`. -/
theorem projChain_apply_of_mem {m q : ℕ} (U : Finset (Fin m)) (c : Chain m q)
    {e : EdgeIdx m} (he : e.src ∈ U ∨ e.dst ∈ U) :
    projChain U c e = c e := by
  simp [projChain, he]

/-- `projChain U c` vanishes on every edge disjoint from `U`. -/
theorem projChain_apply_of_notMem {m q : ℕ} (U : Finset (Fin m)) (c : Chain m q)
    {e : EdgeIdx m} (he1 : e.src ∉ U) (he2 : e.dst ∉ U) :
    projChain U c e = 0 := by
  simp [projChain, he1, he2]

/-- `projChain U` preserves `boundary` at every vertex `v ∈ U`. -/
theorem boundary_projChain_of_mem {m q : ℕ} (U : Finset (Fin m)) (c : Chain m q)
    {v : Fin m} (hv : v ∈ U) :
    boundary (projChain U c) v = boundary c v := by
  unfold boundary
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : e.src = v
  · by_cases h2 : e.dst = v
    · exact absurd (h1.trans h2.symm) (ne_of_lt e.lt)
    · simp [projChain, h1, h2, hv]
  · by_cases h2 : e.dst = v
    · simp [projChain, h1, h2, hv]
    · simp [h1, h2]

/-- `projChain U` kills `directedEdgeChain u w s` when neither `u` nor `w` lies in `U`. -/
theorem projChain_directedEdgeChain_of_notMem {m q : ℕ} {U : Finset (Fin m)}
    {u w : Fin m} (hu : u ∉ U) (hw : w ∉ U) (s : ZMod q) :
    projChain U (directedEdgeChain u w s) = 0 := by
  funext e
  simp only [projChain, AddMonoidHom.coe_mk, ZeroHom.coe_mk, directedEdgeChain, Pi.zero_apply]
  split_ifs with hU h1 h2
  · rcases hU with h | h
    · rw [h1.1] at h; exact absurd h hu
    · rw [h1.2] at h; exact absurd h hw
  · rcases hU with h | h
    · rw [h2.1] at h; exact absurd h hw
    · rw [h2.2] at h; exact absurd h hu
  · rfl
  · rfl

/-- If `c` is supported on edges with both endpoints in `V` and `v ∉ V`, then `boundary c v = 0`. -/
theorem boundary_eq_zero_of_notMem_verts {m q : ℕ} {V : Finset (Fin m)} {c : Chain m q}
    (hc : ∀ e : EdgeIdx m, c e ≠ 0 → e.src ∈ V ∧ e.dst ∈ V) {v : Fin m} (hv : v ∉ V) :
    boundary c v = 0 := by
  unfold boundary
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases hce : c e = 0
  · simp [hce]
  · have hV := hc e hce
    have h1 : e.src ≠ v := fun h => hv (h ▸ hV.1)
    have h2 : e.dst ≠ v := fun h => hv (h ▸ hV.2)
    simp [h1, h2]

/-! ### 2. Embedded Complete 3-ary Trees in `Fin m` -/

/-- A complete rooted `3`-ary tree of height `h` whose nodes are labeled by vertices in `Fin m`. -/
inductive EmbeddedTree (m : ℕ) : ℕ → Type
  /-- A leaf labeled by `v`. -/
  | leaf (v : Fin m) : EmbeddedTree m 0
  /-- An internal node `v` with three subtrees of height `h`. -/
  | branch {h : ℕ} (v : Fin m) (c : Fin 3 → EmbeddedTree m h) : EmbeddedTree m (h + 1)

namespace EmbeddedTree

/-- Root vertex of an `EmbeddedTree`. -/
@[expose] def root {m : ℕ} : {h : ℕ} → EmbeddedTree m h → Fin m
  | _, .leaf v => v
  | _, .branch v _ => v

/-- Finset of all vertices appearing in an `EmbeddedTree`. -/
@[expose] def verts {m : ℕ} : {h : ℕ} → EmbeddedTree m h → Finset (Fin m)
  | _, .leaf v => {v}
  | _, .branch v c => insert v (Finset.univ.biUnion fun j : Fin 3 => (c j).verts)

/-- The root always belongs to `T.verts`. -/
theorem root_mem_verts {m : ℕ} : {h : ℕ} → (T : EmbeddedTree m h) → T.root ∈ T.verts
  | _, .leaf _ => Finset.mem_singleton_self _
  | _, .branch _ _ => Finset.mem_insert_self _ _

/-- A tree is vertex-disjoint if every node label appears at most once. -/
@[expose] def IsDisjoint {m : ℕ} : {h : ℕ} → EmbeddedTree m h → Prop
  | _, .leaf _ => True
  | _, .branch v c =>
      (∀ j : Fin 3, v ∉ (c j).verts) ∧
      (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (c j₁).verts (c j₂).verts) ∧
      (∀ j : Fin 3, (c j).IsDisjoint)

/-- For a disjoint branch `branch v c`, the cardinality of `U ∩ T.verts` splits additively across
`{v}` and the three child subtrees. -/
theorem card_inter_branch {m h : ℕ} (v : Fin m) (c : Fin 3 → EmbeddedTree m h)
    (hdisj : (EmbeddedTree.branch v c).IsDisjoint) (U : Finset (Fin m)) :
    (U ∩ (EmbeddedTree.branch v c).verts).card =
      (if v ∈ U then 1 else 0) +
        ((U ∩ (c 0).verts).card + (U ∩ (c 1).verts).card + (U ∩ (c 2).verts).card) := by
  rcases hdisj with ⟨hv_not, hpair, _⟩
  have hsub : U ∩ (EmbeddedTree.branch v c).verts =
      (U ∩ {v}) ∪ ((U ∩ (c 0).verts) ∪ ((U ∩ (c 1).verts) ∪ (U ∩ (c 2).verts))) := by
    ext x
    simp only [verts, Finset.mem_inter, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hxU, rfl | ⟨j, hj⟩⟩
      · exact Or.inl ⟨hxU, rfl⟩
      · fin_cases j
        · exact Or.inr (Or.inl ⟨hxU, hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hxU, hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hxU, hj⟩))
    · rintro (⟨hxU, rfl⟩ | ⟨hxU, h0⟩ | ⟨hxU, h1⟩ | ⟨hxU, h2⟩)
      · exact ⟨hxU, Or.inl rfl⟩
      · exact ⟨hxU, Or.inr ⟨0, h0⟩⟩
      · exact ⟨hxU, Or.inr ⟨1, h1⟩⟩
      · exact ⟨hxU, Or.inr ⟨2, h2⟩⟩
  rw [hsub]
  have hd01 : Disjoint (U ∩ (c 0).verts) (U ∩ (c 1).verts) :=
    (hpair 0 1 (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd02 : Disjoint (U ∩ (c 0).verts) (U ∩ (c 2).verts) :=
    (hpair 0 2 (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd12 : Disjoint (U ∩ (c 1).verts) (U ∩ (c 2).verts) :=
    (hpair 1 2 (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right
  have hdv : Disjoint (U ∩ {v}) ((U ∩ (c 0).verts) ∪ ((U ∩ (c 1).verts) ∪ (U ∩ (c 2).verts))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxv : x = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hx1).2
    subst hxv
    rcases Finset.mem_union.mp hx2 with h0 | h12
    · exact hv_not 0 (Finset.mem_inter.mp h0).2
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hv_not 1 (Finset.mem_inter.mp h1).2
      · exact hv_not 2 (Finset.mem_inter.mp h2).2
  rw [Finset.card_union_of_disjoint hdv,
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
    Finset.card_union_of_disjoint hd12]
  have hv_card : (U ∩ {v}).card = if v ∈ U then 1 else 0 := by
    by_cases hv : v ∈ U
    · simp [hv]
    · have : U ∩ {v} = ∅ := Finset.inter_singleton_of_notMem hv
      simp [this, hv]
  rw [hv_card]; omega

end EmbeddedTree

/-! ### 3. Exact Tree Size Bound and Existence of Disjoint Embedded Trees -/

/-- Number of vertices in a complete `3`-ary tree of height `h`. -/
@[expose] def treeSize : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + 3 * treeSize h

/-- Exact identity `2 * treeSize h + 1 = 3 ^ (h + 1)`. -/
theorem two_mul_treeSize_add_one (h : ℕ) : 2 * treeSize h + 1 = 3 ^ (h + 1) := by
  induction h with
  | zero => simp [treeSize]
  | succ h ih =>
    simp only [treeSize, pow_succ']
    omega

/-- `treeSize h ≤ 3 ^ (h + 1)`. -/
theorem treeSize_le_three_pow (h : ℕ) : treeSize h ≤ 3 ^ (h + 1) := by
  have := two_mul_treeSize_add_one h
  omega

/-- `1 ≤ treeSize h`. -/
theorem one_le_treeSize (h : ℕ) : 1 ≤ treeSize h := by
  cases h <;> simp [treeSize]

/-- Any vertex subset `avail ⊆ Fin m` of cardinality at least `treeSize h` containing `u₀` admits
a vertex-disjoint `EmbeddedTree m h` rooted at `u₀` with vertices inside `avail`. -/
theorem exists_embeddedTree_of_treeSize {m : ℕ} :
    ∀ (h : ℕ) (avail : Finset (Fin m)) (u₀ : Fin m),
      u₀ ∈ avail → treeSize h ≤ avail.card →
      ∃ T : EmbeddedTree m h, T.IsDisjoint ∧ T.root = u₀ ∧ T.verts ⊆ avail
  | 0, avail, u₀, hu₀, _ =>
    ⟨.leaf u₀, trivial, rfl, Finset.singleton_subset_iff.mpr hu₀⟩
  | h + 1, avail, u₀, hu₀, hcard => by
    let rest := avail.erase u₀
    have hrest : 3 * treeSize h ≤ rest.card := by
      rw [Finset.card_erase_of_mem hu₀]
      simp only [treeSize] at hcard
      omega
    obtain ⟨s0, hs0_sub, hs0_card⟩ :=
      Finset.exists_subset_card_eq (show treeSize h ≤ rest.card by omega)
    have hrest1 : 2 * treeSize h ≤ (rest \ s0).card := by
      rw [Finset.card_sdiff_of_subset hs0_sub, hs0_card]; omega
    obtain ⟨s1, hs1_sub, hs1_card⟩ :=
      Finset.exists_subset_card_eq (show treeSize h ≤ (rest \ s0).card by omega)
    let s2 := (rest \ s0) \ s1
    have hs2_card : treeSize h ≤ s2.card := by
      rw [Finset.card_sdiff_of_subset hs1_sub, hs1_card]; omega
    have hpos : 0 < treeSize h := one_le_treeSize h
    obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < s0.card)
    obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
    obtain ⟨r2, hr2⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
    obtain ⟨T0, hT0d, _, hT0v⟩ := exists_embeddedTree_of_treeSize h s0 r0 hr0 (by omega)
    obtain ⟨T1, hT1d, _, hT1v⟩ := exists_embeddedTree_of_treeSize h s1 r1 hr1 (by omega)
    obtain ⟨T2, hT2d, _, hT2v⟩ := exists_embeddedTree_of_treeSize h s2 r2 hr2 hs2_card
    have hd01 : Disjoint s0 s1 :=
      (Finset.disjoint_sdiff (s := s0) (t := rest)).mono_right hs1_sub
    have hd02 : Disjoint s0 s2 :=
      (Finset.disjoint_sdiff (s := s0) (t := rest)).mono_right Finset.sdiff_subset
    have hd12 : Disjoint s1 s2 := Finset.disjoint_sdiff
    have hs1_rest : s1 ⊆ rest := hs1_sub.trans Finset.sdiff_subset
    have hs2_rest : s2 ⊆ rest := Finset.sdiff_subset.trans Finset.sdiff_subset
    let children : Fin 3 → EmbeddedTree m h := fun j =>
      match j with
      | 0 => T0
      | 1 => T1
      | 2 => T2
    refine ⟨.branch u₀ children, ⟨?_, ?_, ?_⟩, rfl, ?_⟩
    · intro j
      have hnot : u₀ ∉ rest := Finset.notMem_erase u₀ avail
      fin_cases j
      · exact fun h => hnot (hs0_sub (hT0v h))
      · exact fun h => hnot (hs1_rest (hT1v h))
      · exact fun h => hnot (hs2_rest (hT2v h))
    · intro j₁ j₂ hne
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hne
      · exact hd01.mono hT0v hT1v
      · exact hd02.mono hT0v hT2v
      · exact hd01.symm.mono hT1v hT0v
      · exact absurd rfl hne
      · exact hd12.mono hT1v hT2v
      · exact hd02.symm.mono hT2v hT0v
      · exact hd12.symm.mono hT2v hT1v
      · exact absurd rfl hne
    · intro j; fin_cases j
      · exact hT0d
      · exact hT1d
      · exact hT2d
    · intro x hx
      simp only [EmbeddedTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx
      rcases hx with rfl | ⟨j, hj⟩
      · exact hu₀
      · fin_cases j
        · exact Finset.erase_subset u₀ avail (hs0_sub (hT0v hj))
        · exact Finset.erase_subset u₀ avail (hs1_rest (hT1v hj))
        · exact Finset.erase_subset u₀ avail (hs2_rest (hT2v hj))

/-- Any vertex subset `avail ⊆ Fin m` of cardinality at least `3 ^ (h + 1)` containing `u₀` admits
a vertex-disjoint `EmbeddedTree m h` rooted at `u₀` with vertices inside `avail`. -/
theorem exists_embeddedTree {m : ℕ} (h : ℕ) (avail : Finset (Fin m)) (u₀ : Fin m)
    (hu₀ : u₀ ∈ avail) (hcard : 3 ^ (h + 1) ≤ avail.card) :
    ∃ T : EmbeddedTree m h, T.IsDisjoint ∧ T.root = u₀ ∧ T.verts ⊆ avail :=
  exists_embeddedTree_of_treeSize h avail u₀ hu₀ ((treeSize_le_three_pow h).trans hcard)

/-! ### 4. Augmentation, Frobenius Power, and Recursive Tree Group-Algebra Elements -/

/-- If every element in the support of `x` is sent to `0` by `f : M →+ N`, then
`mapDomainRingHom R f x = single 0 (Bialgebra.counitAlgHom R (AddMonoidAlgebra R M) x)`. -/
theorem mapDomainRingHom_eq_single_aug_of_support_zero {R M N : Type*}
    [CommSemiring R] [AddMonoid M] [AddMonoid N]
    (f : M →+ N) (x : AddMonoidAlgebra R M) (hzero : ∀ c ∈ x.coeff.support, f c = 0) :
    AddMonoidAlgebra.mapDomainRingHom R f x =
      AddMonoidAlgebra.single 0 (Bialgebra.counitAlgHom R (AddMonoidAlgebra R M) x) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum, map_sum, ← AddMonoidAlgebra.lsingle_apply (R := R), map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp [hzero c hc]

/-- Over `ZMod 2`, any element `x : AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i))` satisfies
`x ^ (2 ^ i) = single 0 (Bialgebra.counitAlgHom (ZMod 2) _ x)`. -/
theorem pow_two_pow_eq_single_aug {m i : ℕ}
    (x : AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i))) :
    x ^ (2 ^ i) =
      AddMonoidAlgebra.single 0
        (Bialgebra.counitAlgHom (ZMod 2) (AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i))) x) := by
  classical
  have hchar : CharP (AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i))) 2 := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h
      have haug :=
        congrArg (Bialgebra.counitAlgHom (ZMod 2) (AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i)))) h
      rw [map_natCast, map_zero] at haug
      exact (ZMod.natCast_eq_zero_iff n 2).mp haug
    · rintro ⟨k, rfl⟩
      have h2 : (2 : AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i))) = 0 := by
        ext c
        simp only [AddMonoidAlgebra.coeff_ofNat, AddMonoidAlgebra.coeff_zero, Finsupp.single_apply,
          FunLike.coe_zero, Pi.zero_apply]
        split_ifs
        · decide
        · rfl
      rw [Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
  have hsingle : ∀ (c : Chain m (2 ^ i)) (r : ZMod 2),
      (AddMonoidAlgebra.single c r) ^ (2 ^ i) = AddMonoidAlgebra.single 0 r := by
    intro c r
    rw [AddMonoidAlgebra.single_pow]
    have hc0 : (2 ^ i) • c = 0 := by
      funext e
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hr : r ^ (2 ^ i) = r := by
      fin_cases r
      · exact zero_pow (Nat.ne_of_gt (Nat.two_pow_pos i))
      · exact one_pow _
    rw [hc0, hr]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum]
  induction x.coeff.support using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, AddMonoidAlgebra.single_zero]
    exact zero_pow (Nat.ne_of_gt (Nat.two_pow_pos i))
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, add_pow_char_pow, hsingle, ih,
      AddMonoidAlgebra.single_add]
    simp

/-- Recursive group-algebra element over `ZMod 2` on an `EmbeddedTree m h` splitting flow `2 ^ h`
across two of three subtrees at each internal vertex. -/
@[expose] noncomputable def treeAlphaTwo {m i : ℕ} :
    {h : ℕ} → EmbeddedTree m h → AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i))
  | 0, .leaf _ => 1
  | h + 1, .branch v c =>
      let s : ZMod (2 ^ i) := ((2 ^ h : ℕ) : ZMod (2 ^ i))
      let A : Fin 3 → AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i)) :=
        fun j => AddMonoidAlgebra.single (directedEdgeChain v (c j).root s) 1 * treeAlphaTwo (c j)
      A 1 * A 2 + A 0 * A 2 + A 0 * A 1

/-- Recursive group-algebra element over `ZMod p` (`p` odd prime) on an `EmbeddedTree m h` using
the involutive formula `2⁻¹ (A₀ + A₁ + A₂ - A₀ A₁ A₂)` with edge flow `2 ^ (i - 1)`. -/
@[expose] noncomputable def treeAlphaOdd {m i p : ℕ} :
    {h : ℕ} → EmbeddedTree m h → AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i))
  | 0, .leaf _ => 1
  | _ + 1, .branch v c =>
      let s : ZMod (2 ^ i) := ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))
      let A : Fin 3 → AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i)) :=
        fun j => AddMonoidAlgebra.single (directedEdgeChain v (c j).root s) 1 * treeAlphaOdd (c j)
      ((2 : ZMod p)⁻¹) • (A 0 + A 1 + A 2 - A 0 * A 1 * A 2)

/-- `Bialgebra.counitAlgHom (ZMod 2) _ (treeAlphaTwo T) = 1`. -/
theorem counitAlgHom_treeAlphaTwo {m i : ℕ} :
    ∀ {h : ℕ} (T : EmbeddedTree m h),
      Bialgebra.counitAlgHom (ZMod 2) (AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i)))
        (treeAlphaTwo T) = 1
  | 0, .leaf _ => by simp [treeAlphaTwo]
  | h + 1, .branch v c => by
    simp only [treeAlphaTwo, map_add, map_mul,
      counitAlgHom_treeAlphaTwo (c 0), counitAlgHom_treeAlphaTwo (c 1),
      counitAlgHom_treeAlphaTwo (c 2)]
    simp only [Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single,
      CommSemiring.counit_apply, one_mul]
    decide

/-- `Bialgebra.counitAlgHom (ZMod p) _ (treeAlphaOdd T) = 1` for every odd prime `p`. -/
theorem counitAlgHom_treeAlphaOdd {m i p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∀ {h : ℕ} (T : EmbeddedTree m h),
      Bialgebra.counitAlgHom (ZMod p) (AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i)))
        (treeAlphaOdd T) = 1
  | 0, .leaf _ => by simp [treeAlphaOdd]
  | h + 1, .branch v c => by
    simp only [treeAlphaOdd, map_smul, map_sub, map_add, map_mul, smul_eq_mul,
      counitAlgHom_treeAlphaOdd hp (c 0), counitAlgHom_treeAlphaOdd hp (c 1),
      counitAlgHom_treeAlphaOdd hp (c 2)]
    simp only [Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single,
      CommSemiring.counit_apply, one_mul]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hge := (Fact.out : p.Prime).two_le
      omega
    have h1 : (1 : ZMod p) + 1 + 1 - 1 = 2 := by ring
    rw [h1, inv_mul_cancel₀ h2]

/-- `(treeAlphaTwo T) ^ (2 ^ i) = 1`. -/
theorem treeAlphaTwo_pow_eq_one {m i h : ℕ} (T : EmbeddedTree m h) :
    (treeAlphaTwo (i := i) T) ^ (2 ^ i) = 1 := by
  rw [pow_two_pow_eq_single_aug, counitAlgHom_treeAlphaTwo T, AddMonoidAlgebra.one_def]

/-- `(treeAlphaOdd T) ^ 2 = 1` for every odd prime `p` and `i ≥ 1`. -/
theorem treeAlphaOdd_sq_eq_one {m i p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hi : 1 ≤ i) :
    ∀ {h : ℕ} (T : EmbeddedTree m h), (treeAlphaOdd (i := i) (p := p) T) ^ 2 = 1
  | 0, .leaf _ => by simp [treeAlphaOdd]
  | h + 1, .branch v c => by
    have h2z : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hge := (Fact.out : p.Prime).two_le
      omega
    have hs2 : ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) + ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) = 0 := by
      rw [← Nat.cast_add, show 2 ^ (i - 1) + 2 ^ (i - 1) = 2 ^ i by
        cases i with | zero => omega | succ k => simp [pow_succ]; ring]
      exact ZMod.natCast_self (2 ^ i)
    have hA_sq : ∀ j : Fin 3,
        (AddMonoidAlgebra.single
            (directedEdgeChain v (c j).root ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))) (1 : ZMod p) *
          treeAlphaOdd (i := i) (p := p) (c j)) ^ 2 = 1 := fun j => by
      rw [mul_pow, treeAlphaOdd_sq_eq_one hp hi (c j), mul_one, AddMonoidAlgebra.single_pow,
        one_pow]
      have hc0 : (2 : ℕ) • directedEdgeChain v (c j).root ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) = 0 :=
        by
          funext e
          simp only [Pi.smul_apply, Pi.zero_apply, two_nsmul, directedEdgeChain]
          split_ifs
          · exact hs2
          · rw [← neg_add, hs2, neg_zero]
          · simp
      rw [hc0, AddMonoidAlgebra.one_def]
    simp only [treeAlphaOdd]
    set A : Fin 3 → AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i)) :=
      fun j => AddMonoidAlgebra.single
        (directedEdgeChain v (c j).root ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))) 1 *
        treeAlphaOdd (c j)
    have h0 := hA_sq 0
    have h1 := hA_sq 1
    have h2 := hA_sq 2
    rw [smul_pow]
    have hexp : (A 0 + A 1 + A 2 - A 0 * A 1 * A 2) ^ 2 = (4 : ZMod p) • (1 : _) := by
      have h4 : (A 0 + A 1 + A 2 - A 0 * A 1 * A 2) ^ 2 =
          A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 0 ^ 2 * A 1 ^ 2 * A 2 ^ 2 +
            2 * A 0 * A 1 * (1 - A 2 ^ 2) + 2 * A 0 * A 2 * (1 - A 1 ^ 2) +
            2 * A 1 * A 2 * (1 - A 0 ^ 2) := by ring
      rw [h4, h0, h1, h2]
      have hcast : (4 : AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i))) = (4 : ZMod p) • 1 := by
        ext c
        simp only [AddMonoidAlgebra.coeff_ofNat, AddMonoidAlgebra.coeff_smul,
          AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, FunLike.coe_smul, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> simp
      calc (1 : AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i))) + 1 + 1 + 1 * 1 * 1 +
            2 * A 0 * A 1 * (1 - 1) + 2 * A 0 * A 2 * (1 - 1) + 2 * A 1 * A 2 * (1 - 1)
          = 4 := by ring
        _ = (4 : ZMod p) • 1 := hcast
    rw [hexp, smul_smul]
    have hinv : ((2 : ZMod p)⁻¹) ^ 2 * (4 : ZMod p) = 1 := by
      have h4 : (4 : ZMod p) = 2 * 2 := by ring
      rw [h4, sq]
      calc (2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹ * (2 * 2)
          = ((2 : ZMod p)⁻¹ * 2) * ((2 : ZMod p)⁻¹ * 2) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ h2z]
        _ = 1 := one_mul 1
    rw [hinv, one_smul]

/-! ### 5. Support Bounds and the 3-ary Tree Boundary Cancellation Theorem -/

private theorem mem_support_add {R M : Type*} [Semiring R] [AddCommMonoid M]
    {x y : AddMonoidAlgebra R M} {c : M}
    (hc : c ∈ (x + y).coeff.support) : c ∈ x.coeff.support ∨ c ∈ y.coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_add] at hc
  exact Finset.mem_union.mp (Finsupp.support_add hc)

private theorem mem_support_sub {R M : Type*} [Ring R] [AddCommMonoid M]
    {x y : AddMonoidAlgebra R M} {c : M}
    (hc : c ∈ (x - y).coeff.support) : c ∈ x.coeff.support ∨ c ∈ y.coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sub] at hc
  exact Finset.mem_union.mp (Finsupp.support_sub hc)

private theorem mem_support_smul {R M : Type*} [Semiring R]
    {r : R} {x : AddMonoidAlgebra R M} {c : M}
    (hc : c ∈ (r • x).coeff.support) : c ∈ x.coeff.support := by
  rw [AddMonoidAlgebra.coeff_smul] at hc
  exact Finsupp.support_smul hc

open scoped Pointwise in
private theorem mem_support_mul {R M : Type*} [Semiring R] [AddCommMonoid M]
    {x y : AddMonoidAlgebra R M} {c : M}
    (hc : c ∈ (x * y).coeff.support) :
    ∃ c₁ ∈ x.coeff.support, ∃ c₂ ∈ y.coeff.support, c₁ + c₂ = c := by
  classical
  exact Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset x y hc)

private theorem mem_support_single {R M : Type*} [Semiring R]
    {a c : M} {r : R} (hc : c ∈ (AddMonoidAlgebra.single a r).coeff.support) : c = a := by
  rw [AddMonoidAlgebra.coeff_single] at hc
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hc)

open scoped Pointwise in
private theorem mem_support_one {R M : Type*} [Semiring R] [AddCommMonoid M]
    {c : M} (hc : c ∈ (1 : AddMonoidAlgebra R M).coeff.support) : c = 0 :=
  Finset.mem_zero.mp (AddMonoidAlgebra.support_coeff_one_subset hc)

private theorem directedEdgeChain_support_verts {m q : ℕ} {V : Finset (Fin m)}
    {u w : Fin m} (hu : u ∈ V) (hw : w ∈ V) (s : ZMod q) :
    ∀ e : EdgeIdx m, directedEdgeChain u w s e ≠ 0 → e.src ∈ V ∧ e.dst ∈ V := by
  intro e he
  simp only [directedEdgeChain] at he
  split_ifs at he with h1 h2
  · rw [h1.1, h1.2]; exact ⟨hu, hw⟩
  · rw [h2.1, h2.2]; exact ⟨hw, hu⟩
  · exact absurd rfl he

private theorem support_verts_add {m q : ℕ} {V : Finset (Fin m)} {c₁ c₂ : Chain m q}
    (h1 : ∀ e : EdgeIdx m, c₁ e ≠ 0 → e.src ∈ V ∧ e.dst ∈ V)
    (h2 : ∀ e : EdgeIdx m, c₂ e ≠ 0 → e.src ∈ V ∧ e.dst ∈ V) :
    ∀ e : EdgeIdx m, (c₁ + c₂) e ≠ 0 → e.src ∈ V ∧ e.dst ∈ V := by
  intro e he
  by_cases hc1 : c₁ e = 0
  · refine h2 e ?_; rw [Pi.add_apply, hc1, zero_add] at he; exact he
  · exact h1 e hc1

private theorem support_verts_projChain {m q : ℕ} {V U : Finset (Fin m)} {c : Chain m q}
    (h : ∀ e : EdgeIdx m, c e ≠ 0 → e.src ∈ V ∧ e.dst ∈ V) :
    ∀ e : EdgeIdx m, projChain U c e ≠ 0 → e.src ∈ V ∧ e.dst ∈ V := by
  intro e he
  simp only [projChain, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at he
  split_ifs at he
  · exact h e he
  · exact absurd rfl he

private theorem mem_support_mapDomain {R M N : Type*} [Semiring R]
    (f : M → N) {x : AddMonoidAlgebra R M} {d : N}
    (hd : d ∈ (AddMonoidAlgebra.mapDomain f x).coeff.support) :
    ∃ c ∈ x.coeff.support, f c = d := by
  classical
  rw [AddMonoidAlgebra.coeff_mapDomain] at hd
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hd)

/-- Every chain in the support of `treeAlphaTwo T` is supported on edges within `T.verts`. -/
theorem treeAlphaTwo_support_verts {m i : ℕ} :
    ∀ {h : ℕ} (T : EmbeddedTree m h) (c : Chain m (2 ^ i)),
      c ∈ (treeAlphaTwo T).coeff.support →
      ∀ e : EdgeIdx m, c e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts
  | 0, .leaf _, c, hc => by
    have := mem_support_one hc; subst this; intro e he; exact absurd rfl he
  | h + 1, .branch v c, d, hd => by
    have hsub : ∀ j : Fin 3, (c j).verts ⊆ (EmbeddedTree.branch v c).verts := fun j x hx => by
      simp only [EmbeddedTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨j, hx⟩
    have hA : ∀ (j : Fin 3) (x : Chain m (2 ^ i)),
        x ∈ (AddMonoidAlgebra.single (directedEdgeChain v (c j).root ((2 ^ h : ℕ) : ZMod (2 ^ i)))
            (1 : ZMod 2) * treeAlphaTwo (c j)).coeff.support →
        ∀ e : EdgeIdx m, x e ≠ 0 →
          e.src ∈ (EmbeddedTree.branch v c).verts ∧ e.dst ∈ (EmbeddedTree.branch v c).verts := by
      intro j x hx
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_support_mul hx
      have h1 := mem_support_single hc₁
      subst h1
      refine support_verts_add
        (directedEdgeChain_support_verts (Finset.mem_insert_self v _)
          (hsub j (c j).root_mem_verts) _)
        (fun e he => ?_)
      have hv2 := treeAlphaTwo_support_verts (c j) c₂ hc₂ e he
      exact ⟨hsub j hv2.1, hsub j hv2.2⟩
    simp only [treeAlphaTwo] at hd
    rcases mem_support_add hd with h12 | h01
    · rcases mem_support_add h12 with h1 | h2
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul h1
        exact support_verts_add (hA 1 x hx) (hA 2 y hy)
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul h2
        exact support_verts_add (hA 0 x hx) (hA 2 y hy)
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul h01
      exact support_verts_add (hA 0 x hx) (hA 1 y hy)

/-- Every chain in the support of `treeAlphaOdd T` is supported on edges within `T.verts`. -/
theorem treeAlphaOdd_support_verts {m i p : ℕ} :
    ∀ {h : ℕ} (T : EmbeddedTree m h) (c : Chain m (2 ^ i)),
      c ∈ (treeAlphaOdd (p := p) T).coeff.support →
      ∀ e : EdgeIdx m, c e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts
  | 0, .leaf _, c, hc => by
    have := mem_support_one hc; subst this; intro e he; exact absurd rfl he
  | h + 1, .branch v c, d, hd => by
    have hsub : ∀ j : Fin 3, (c j).verts ⊆ (EmbeddedTree.branch v c).verts := fun j x hx => by
      simp only [EmbeddedTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨j, hx⟩
    have hA : ∀ (j : Fin 3) (x : Chain m (2 ^ i)),
        x ∈ (AddMonoidAlgebra.single
            (directedEdgeChain v (c j).root ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))) (1 : ZMod p) *
            treeAlphaOdd (c j)).coeff.support →
        ∀ e : EdgeIdx m, x e ≠ 0 →
          e.src ∈ (EmbeddedTree.branch v c).verts ∧ e.dst ∈ (EmbeddedTree.branch v c).verts := by
      intro j x hx
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_support_mul hx
      have h1 := mem_support_single hc₁
      subst h1
      refine support_verts_add
        (directedEdgeChain_support_verts (Finset.mem_insert_self v _)
          (hsub j (c j).root_mem_verts) _)
        (fun e he => ?_)
      have hv2 := treeAlphaOdd_support_verts (c j) c₂ hc₂ e he
      exact ⟨hsub j hv2.1, hsub j hv2.2⟩
    simp only [treeAlphaOdd] at hd
    have hd' := mem_support_smul hd
    rcases mem_support_sub hd' with hsum | hprod
    · rcases mem_support_add hsum with h01 | h2
      · rcases mem_support_add h01 with h0 | h1
        · exact hA 0 d h0
        · exact hA 1 d h1
      · exact hA 2 d h2
    · obtain ⟨x01, hx01, x2, hx2, rfl⟩ := mem_support_mul hprod
      obtain ⟨x0, hx0, x1, hx1, rfl⟩ := mem_support_mul hx01
      exact support_verts_add (support_verts_add (hA 0 x0 hx0) (hA 1 x1 hx1)) (hA 2 x2 hx2)

/-- Every chain in the support of the `U`-projection of `treeAlphaTwo T` is supported on edges
within `T.verts`. -/
theorem treeAlphaTwo_proj_support_verts {m i h : ℕ} (T : EmbeddedTree m h)
    (U : Finset (Fin m)) {c : Chain m (2 ^ i)}
    (hc : c ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (projChain U)
      (treeAlphaTwo (i := i) T)).coeff.support) :
    ∀ e : EdgeIdx m, c e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts := by
  rw [AddMonoidAlgebra.mapDomainRingHom_apply] at hc
  obtain ⟨d₀, hd₀, rfl⟩ := mem_support_mapDomain (projChain U) hc
  exact support_verts_projChain (treeAlphaTwo_support_verts T d₀ hd₀)

/-- Every chain in the support of the `U`-projection of `treeAlphaOdd T` is supported on edges
within `T.verts`. -/
theorem treeAlphaOdd_proj_support_verts {m i p h : ℕ} (T : EmbeddedTree m h)
    (U : Finset (Fin m)) {c : Chain m (2 ^ i)}
    (hc : c ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U)
      (treeAlphaOdd (i := i) (p := p) T)).coeff.support) :
    ∀ e : EdgeIdx m, c e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts := by
  rw [AddMonoidAlgebra.mapDomainRingHom_apply] at hc
  obtain ⟨d₀, hd₀, rfl⟩ := mem_support_mapDomain (projChain U) hc
  exact support_verts_projChain (treeAlphaOdd_support_verts T d₀ hd₀)

/-- **3-ary Tree Boundary Cancellation Lemma (`p = 2`)**: for any disjoint `EmbeddedTree m h`
and any vertex subset `U` with `(U ∩ T.verts).card ≤ h`, every chain `c₀` in the support of the
`U`-projection of `treeAlphaTwo T` satisfies `boundary c₀ u = 0` for `u ∈ (U ∩ T.verts) \ {root}`
and `boundary c₀ root = 2 ^ h` whenever `root ∈ U`. -/
theorem treeAlphaTwo_clean {m i : ℕ} :
    ∀ {h : ℕ} (T : EmbeddedTree m h), T.IsDisjoint →
      ∀ (U : Finset (Fin m)), (U ∩ T.verts).card ≤ h →
        ∀ c₀ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (projChain U)
            (treeAlphaTwo (i := i) T)).coeff.support,
          (∀ u ∈ U ∩ T.verts, u ≠ T.root → boundary c₀ u = 0) ∧
          (T.root ∈ U → boundary c₀ T.root = ((2 ^ h : ℕ) : ZMod (2 ^ i)))
  | 0, .leaf v, _, U, hcard, c₀, _ => by
    have hvU : v ∉ U := by
      intro hv
      have hmem : v ∈ U ∩ (EmbeddedTree.leaf v).verts :=
        Finset.mem_inter.mpr ⟨hv, Finset.mem_singleton_self v⟩
      have := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    refine ⟨fun u hu hne => ?_, fun hv => absurd hv hvU⟩
    exact absurd (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2) hne
  | h + 1, .branch v c, hdisj, U, hcard, c₀, hc₀ => by
    rcases hdisj with ⟨hv_not, hpair, hcd⟩
    let φ := AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (projChain (q := 2 ^ i) U)
    let s : ZMod (2 ^ i) := ((2 ^ h : ℕ) : ZMod (2 ^ i))
    let A : Fin 3 → AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i)) :=
      fun j => AddMonoidAlgebra.single (directedEdgeChain v (c j).root s) 1 * treeAlphaTwo (c j)
    have hφ_eq : φ (treeAlphaTwo (.branch v c)) =
        φ (A 1) * φ (A 2) + φ (A 0) * φ (A 2) + φ (A 0) * φ (A 1) := by
      simp only [treeAlphaTwo, A, s, map_add, map_mul]
    have hcard_split := EmbeddedTree.card_inter_branch v c ⟨hv_not, hpair, hcd⟩ U
    -- Helper: if `U ∩ (c j).verts = ∅` and `v ∉ U`, then `φ (A j) = 1`.
    have hφA_one : ∀ j : Fin 3, v ∉ U → (U ∩ (c j).verts).card = 0 → φ (A j) = 1 := by
      intro j hvU hj0
      have hdisjU : Disjoint U (c j).verts :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hj0)
      have hrootU : (c j).root ∉ U := fun h =>
        Finset.disjoint_left.mp hdisjU h (c j).root_mem_verts
      have h1 : φ (AddMonoidAlgebra.single (directedEdgeChain v (c j).root s) 1) = 1 := by
        simp [φ, projChain_directedEdgeChain_of_notMem hvU hrootU s, AddMonoidAlgebra.one_def]
      have h2 : φ (treeAlphaTwo (c j)) = 1 := by
        rw [mapDomainRingHom_eq_single_aug_of_support_zero, counitAlgHom_treeAlphaTwo,
          AddMonoidAlgebra.one_def]
        intro d hd
        funext e
        by_cases hde : d e = 0
        · simp [projChain, hde]
        · have heV := treeAlphaTwo_support_verts (c j) d hd e hde
          exact projChain_apply_of_notMem U d
            (fun h => Finset.disjoint_left.mp hdisjU h heV.1)
            (fun h => Finset.disjoint_left.mp hdisjU h heV.2)
      simp only [A, map_mul, h1, h2, one_mul]
    by_cases hall : ∀ j : Fin 3, (U ∩ (c j).verts).card ≤ h
    · -- Case A: all 3 child subtrees have at most `h` vertices of `U`.
      have hclean_A : ∀ (j : Fin 3) (d : Chain m (2 ^ i)), d ∈ (φ (A j)).coeff.support →
          (∀ u ∈ U ∩ (c j).verts, boundary d u = 0) ∧
          (∀ u ∈ U, u ≠ v → u ∉ (c j).verts → boundary d u = 0) ∧
          (v ∈ U → boundary d v = s) := by
        intro j d hd
        rw [show φ (A j) = AddMonoidAlgebra.single (projChain U (directedEdgeChain v (c j).root s))
            1 * φ (treeAlphaTwo (c j)) by simp [A, φ, map_mul]] at hd
        obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_support_mul hd
        have h1 := mem_support_single hc₁
        subst h1
        have hc2' : c₂ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (projChain U)
            (treeAlphaTwo (i := i) (c j))).coeff.support := hc₂
        have ihj := treeAlphaTwo_clean (i := i) (c j) (hcd j) U (hall j) c₂ hc2'
        have hc2_supp := treeAlphaTwo_proj_support_verts (c j) U hc2'
        refine ⟨fun u hu => ?_, fun u hu hne hnot => ?_, fun hvU => ?_⟩
        · have huU : u ∈ U := (Finset.mem_inter.mp hu).1
          have huv : u ≠ v := fun h => hv_not j (h ▸ (Finset.mem_inter.mp hu).2)
          rw [boundary_add, boundary_projChain_of_mem U _ huU, boundary_directedEdgeChain]
          simp only [huv.symm, ↓reduceIte]
          by_cases hur : u = (c j).root
          · subst hur
            simp only [↓reduceIte, ihj.2 huU]; ring
          · simp only [Ne.symm hur, ↓reduceIte, ihj.1 u hu hur]; ring
        · rw [boundary_add, boundary_projChain_of_mem U _ hu, boundary_directedEdgeChain,
            boundary_eq_zero_of_notMem_verts hc2_supp hnot]
          have hnr : (c j).root ≠ u := fun h => hnot (h ▸ (c j).root_mem_verts)
          simp only [hne.symm, hnr, ↓reduceIte]; ring
        · rw [boundary_add, boundary_projChain_of_mem U _ hvU, boundary_directedEdgeChain,
            boundary_eq_zero_of_notMem_verts hc2_supp (hv_not j)]
          have hnr : (c j).root ≠ v := fun h => hv_not j (h ▸ (c j).root_mem_verts)
          simp only [hnr, ↓reduceIte]; ring
      have hpair_clean : ∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
          ∀ d ∈ (φ (A j₁) * φ (A j₂)).coeff.support,
            (∀ u ∈ U ∩ (EmbeddedTree.branch v c).verts, u ≠ v → boundary d u = 0) ∧
            (v ∈ U → boundary d v = ((2 ^ (h + 1) : ℕ) : ZMod (2 ^ i))) := by
        intro j₁ j₂ hne d hd
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_support_mul hd
        have hc1 := hclean_A j₁ d₁ hd₁
        have hc2 := hclean_A j₂ d₂ hd₂
        refine ⟨fun u hu huv => ?_, fun hvU => ?_⟩
        · have huU : u ∈ U := (Finset.mem_inter.mp hu).1
          have hu_sub : ∃ j : Fin 3, u ∈ (c j).verts := by
            have := (Finset.mem_inter.mp hu).2
            simp only [EmbeddedTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
              true_and] at this
            exact this.resolve_left huv
          obtain ⟨j, hj⟩ := hu_sub
          have hb1 : boundary d₁ u = 0 := by
            by_cases hjj : j = j₁
            · subst hjj; exact hc1.1 u (Finset.mem_inter.mpr ⟨huU, hj⟩)
            · exact hc1.2.1 u huU huv (fun h => Finset.disjoint_left.mp (hpair j j₁ hjj) hj h)
          have hb2 : boundary d₂ u = 0 := by
            by_cases hjj : j = j₂
            · subst hjj; exact hc2.1 u (Finset.mem_inter.mpr ⟨huU, hj⟩)
            · exact hc2.2.1 u huU huv (fun h => Finset.disjoint_left.mp (hpair j j₂ hjj) hj h)
          rw [boundary_add, hb1, hb2, add_zero]
        · rw [boundary_add, hc1.2.2 hvU, hc2.2.2 hvU]
          simp only [s, ← Nat.cast_add, pow_succ]
          ring_nf
      rw [hφ_eq] at hc₀
      rcases mem_support_add hc₀ with h12 | h01
      · rcases mem_support_add h12 with h1 | h2
        · exact hpair_clean 1 2 (by decide) c₀ h1
        · exact hpair_clean 0 2 (by decide) c₀ h2
      · exact hpair_clean 0 1 (by decide) c₀ h01
    · -- Case B: some child `j₀` has `(U ∩ (c j₀).verts).card = h + 1`, so `v ∉ U` and the other
      -- two subtrees are disjoint from `U`, forcing `φ (treeAlphaTwo) = 1`.
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have htwo : ∀ x : AddMonoidAlgebra (ZMod 2) (Chain m (2 ^ i)), x + x = 0 := fun x => by
        ext e; simp only [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
          AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
        have : ∀ a : ZMod 2, a + a = 0 := by decide
        exact this _
      have hvU : v ∉ U := by
        intro hv
        simp only [hv, ↓reduceIte] at hcard_split
        fin_cases j₀ <;> (dsimp at hj₀; omega)
      simp only [hvU, ↓reduceIte, zero_add] at hcard_split
      have hφ_one : φ (treeAlphaTwo (.branch v c)) = 1 := by
        rw [hφ_eq]
        fin_cases j₀
        · dsimp at hj₀
          have h1 := hφA_one 1 hvU (by omega)
          have h2 := hφA_one 2 hvU (by omega)
          rw [h1, h2, one_mul, mul_one, add_assoc, htwo, add_zero]
        · dsimp at hj₀
          have h0 := hφA_one 0 hvU (by omega)
          have h2 := hφA_one 2 hvU (by omega)
          rw [h0, h2, one_mul, mul_one, add_comm (φ (A 1)), add_assoc, one_mul, htwo, add_zero]
        · dsimp at hj₀
          have h0 := hφA_one 0 hvU (by omega)
          have h1 := hφA_one 1 hvU (by omega)
          rw [h0, h1, one_mul, mul_one, add_comm (φ (A 2) + φ (A 2)), htwo, add_zero]
      rw [hφ_one] at hc₀
      have h0 := mem_support_one hc₀
      subst h0
      exact ⟨fun u _ _ => boundary_zero u, fun hv => absurd hv hvU⟩

/-- Iterated power version of `treeAlphaTwo_clean`: for every `k : ℕ`, every chain `c₀` in the
support of the `U`-projection of `(treeAlphaTwo T) ^ k` is supported on `T.verts` and satisfies
`boundary c₀ u = 0` on `(U ∩ T.verts) \ {root}` and `boundary c₀ root = k * 2 ^ h` if `root ∈ U`. -/
theorem treeAlphaTwo_pow_clean {m i h : ℕ} (T : EmbeddedTree m h) (hdisj : T.IsDisjoint)
    (U : Finset (Fin m)) (hcard : (U ∩ T.verts).card ≤ h) :
    ∀ (k : ℕ) (c₀ : Chain m (2 ^ i)),
      c₀ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (projChain U)
        ((treeAlphaTwo (i := i) T) ^ k)).coeff.support →
      (∀ e : EdgeIdx m, c₀ e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts) ∧
      (∀ u ∈ U ∩ T.verts, u ≠ T.root → boundary c₀ u = 0) ∧
      (T.root ∈ U → boundary c₀ T.root = (k : ZMod (2 ^ i)) * ((2 ^ h : ℕ) : ZMod (2 ^ i)))
  | 0, c₀, hc₀ => by
    rw [pow_zero, map_one] at hc₀
    have h0 := mem_support_one hc₀
    subst h0
    exact ⟨fun _ he => absurd rfl he, fun u _ _ => boundary_zero u, fun _ => by simp⟩
  | k + 1, c₀, hc₀ => by
    rw [pow_succ, map_mul] at hc₀
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_support_mul hc₀
    have ih := treeAlphaTwo_pow_clean T hdisj U hcard k c₁ hc₁
    have h2v := treeAlphaTwo_proj_support_verts T U hc₂
    have h2c := treeAlphaTwo_clean T hdisj U hcard c₂ hc₂
    refine ⟨support_verts_add ih.1 h2v, fun u hu hne => ?_, fun hr => ?_⟩
    · rw [boundary_add, ih.2.1 u hu hne, h2c.1 u hu hne, add_zero]
    · rw [boundary_add, ih.2.2 hr, h2c.2 hr, Nat.cast_succ]; ring

/-- **3-ary Tree Boundary Cancellation Lemma (`p` odd prime)**: for any disjoint `EmbeddedTree m h`,
any odd prime `p`, `i ≥ 1`, and any vertex subset `U` with `(U ∩ T.verts).card ≤ h`, every chain
`c₀` in the support of the `U`-projection of `treeAlphaOdd T` satisfies `boundary c₀ u = 0` for
`u ∈ (U ∩ T.verts) \ {root}` and `boundary c₀ root = 2 ^ (i - 1)` whenever `root ∈ U`. -/
theorem treeAlphaOdd_clean {m i p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hi : 1 ≤ i) :
    ∀ {h : ℕ} (T : EmbeddedTree m h), T.IsDisjoint →
      ∀ (U : Finset (Fin m)), (U ∩ T.verts).card ≤ h →
        ∀ c₀ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U)
            (treeAlphaOdd (i := i) (p := p) T)).coeff.support,
          (∀ u ∈ U ∩ T.verts, u ≠ T.root → boundary c₀ u = 0) ∧
          (T.root ∈ U → boundary c₀ T.root = ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)))
  | 0, .leaf v, _, U, hcard, _, _ => by
    have hvU : v ∉ U := by
      intro hv
      have hmem : v ∈ U ∩ (EmbeddedTree.leaf v).verts :=
        Finset.mem_inter.mpr ⟨hv, Finset.mem_singleton_self v⟩
      have := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    refine ⟨fun u hu hne => ?_, fun hv => absurd hv hvU⟩
    exact absurd (Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2) hne
  | h + 1, .branch v c, hdisj, U, hcard, c₀, hc₀ => by
    rcases hdisj with ⟨hv_not, hpair, hcd⟩
    let φ := AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain (q := 2 ^ i) U)
    let s : ZMod (2 ^ i) := ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))
    have hs3 : s + s + s = s := by
      have hs2 : s + s = 0 := by
        simp only [s, ← Nat.cast_add]
        rw [show 2 ^ (i - 1) + 2 ^ (i - 1) = 2 ^ i by
          cases i with | zero => omega | succ k => simp [pow_succ]; ring]
        exact ZMod.natCast_self (2 ^ i)
      rw [hs2, zero_add]
    let A : Fin 3 → AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i)) :=
      fun j => AddMonoidAlgebra.single (directedEdgeChain v (c j).root s) 1 * treeAlphaOdd (c j)
    have hφ_smul : ∀ (r : ZMod p) (x : AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i))),
        φ (r • x) = r • φ x := fun r x => by
      have h1 : r • x = AddMonoidAlgebra.single 0 r * x := by
        ext e; simp
      have h2 : r • φ x = AddMonoidAlgebra.single 0 r * φ x := by
        ext e; simp
      rw [h1, map_mul, h2]
      simp [φ]
    have hφ_eq : φ (treeAlphaOdd (.branch v c)) =
        ((2 : ZMod p)⁻¹) • (φ (A 0) + φ (A 1) + φ (A 2) - φ (A 0) * φ (A 1) * φ (A 2)) := by
      simp only [treeAlphaOdd, A, s, hφ_smul, map_sub, map_add, map_mul]
    have hcard_split := EmbeddedTree.card_inter_branch v c ⟨hv_not, hpair, hcd⟩ U
    have hφA_one : ∀ j : Fin 3, v ∉ U → (U ∩ (c j).verts).card = 0 → φ (A j) = 1 := by
      intro j hvU hj0
      have hdisjU : Disjoint U (c j).verts :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hj0)
      have hrootU : (c j).root ∉ U := fun h =>
        Finset.disjoint_left.mp hdisjU h (c j).root_mem_verts
      have h1 : φ (AddMonoidAlgebra.single (directedEdgeChain v (c j).root s) 1) = 1 := by
        simp [φ, projChain_directedEdgeChain_of_notMem hvU hrootU s, AddMonoidAlgebra.one_def]
      have h2 : φ (treeAlphaOdd (c j)) = 1 := by
        rw [mapDomainRingHom_eq_single_aug_of_support_zero, counitAlgHom_treeAlphaOdd hp,
          AddMonoidAlgebra.one_def]
        intro d hd
        funext e
        by_cases hde : d e = 0
        · simp [projChain, hde]
        · have heV := treeAlphaOdd_support_verts (c j) d hd e hde
          exact projChain_apply_of_notMem U d
            (fun h => Finset.disjoint_left.mp hdisjU h heV.1)
            (fun h => Finset.disjoint_left.mp hdisjU h heV.2)
      simp only [A, map_mul, h1, h2, one_mul]
    by_cases hall : ∀ j : Fin 3, (U ∩ (c j).verts).card ≤ h
    · have hclean_A : ∀ (j : Fin 3) (d : Chain m (2 ^ i)), d ∈ (φ (A j)).coeff.support →
          (∀ u ∈ U ∩ (c j).verts, boundary d u = 0) ∧
          (∀ u ∈ U, u ≠ v → u ∉ (c j).verts → boundary d u = 0) ∧
          (v ∈ U → boundary d v = s) := by
        intro j d hd
        rw [show φ (A j) = AddMonoidAlgebra.single (projChain U (directedEdgeChain v (c j).root s))
            1 * φ (treeAlphaOdd (c j)) by simp [A, φ, map_mul]] at hd
        obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_support_mul hd
        have h1 := mem_support_single hc₁
        subst h1
        have hc2' : c₂ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U)
            (treeAlphaOdd (i := i) (p := p) (c j))).coeff.support := hc₂
        have ihj := treeAlphaOdd_clean (i := i) (p := p) hp hi (c j) (hcd j) U (hall j) c₂ hc2'
        have hc2_supp := treeAlphaOdd_proj_support_verts (c j) U hc2'
        refine ⟨fun u hu => ?_, fun u hu hne hnot => ?_, fun hvU => ?_⟩
        · have huU : u ∈ U := (Finset.mem_inter.mp hu).1
          have huv : u ≠ v := fun h => hv_not j (h ▸ (Finset.mem_inter.mp hu).2)
          rw [boundary_add, boundary_projChain_of_mem U _ huU, boundary_directedEdgeChain]
          simp only [huv.symm, ↓reduceIte]
          by_cases hur : u = (c j).root
          · subst hur
            simp only [↓reduceIte, ihj.2 huU]; ring
          · simp only [Ne.symm hur, ↓reduceIte, ihj.1 u hu hur]; ring
        · rw [boundary_add, boundary_projChain_of_mem U _ hu, boundary_directedEdgeChain,
            boundary_eq_zero_of_notMem_verts hc2_supp hnot]
          have hnr : (c j).root ≠ u := fun h => hnot (h ▸ (c j).root_mem_verts)
          simp only [hne.symm, hnr, ↓reduceIte]; ring
        · rw [boundary_add, boundary_projChain_of_mem U _ hvU, boundary_directedEdgeChain,
            boundary_eq_zero_of_notMem_verts hc2_supp (hv_not j)]
          have hnr : (c j).root ≠ v := fun h => hv_not j (h ▸ (c j).root_mem_verts)
          simp only [hnr, ↓reduceIte]; ring
      have hsingle_clean : ∀ (j₀ : Fin 3) (d : Chain m (2 ^ i)), d ∈ (φ (A j₀)).coeff.support →
          (∀ u ∈ U ∩ (EmbeddedTree.branch v c).verts, u ≠ v → boundary d u = 0) ∧
          (v ∈ U → boundary d v = s) := by
        intro j₀ d hd
        have hc0 := hclean_A j₀ d hd
        refine ⟨fun u hu huv => ?_, hc0.2.2⟩
        have huU : u ∈ U := (Finset.mem_inter.mp hu).1
        have hu_sub : ∃ j : Fin 3, u ∈ (c j).verts := by
          have := (Finset.mem_inter.mp hu).2
          simp only [EmbeddedTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
            true_and] at this
          exact this.resolve_left huv
        obtain ⟨j, hj⟩ := hu_sub
        by_cases hjj : j = j₀
        · subst hjj; exact hc0.1 u (Finset.mem_inter.mpr ⟨huU, hj⟩)
        · exact hc0.2.1 u huU huv (fun h => Finset.disjoint_left.mp (hpair j j₀ hjj) hj h)
      rw [hφ_eq] at hc₀
      have hc₀' := mem_support_smul hc₀
      rcases mem_support_sub hc₀' with hsum | hprod
      · rcases mem_support_add hsum with h01 | h2
        · rcases mem_support_add h01 with h0 | h1
          · exact hsingle_clean 0 c₀ h0
          · exact hsingle_clean 1 c₀ h1
        · exact hsingle_clean 2 c₀ h2
      · obtain ⟨d01, hd01, d2, hd2, rfl⟩ := mem_support_mul hprod
        obtain ⟨d0, hd0, d1, hd1, rfl⟩ := mem_support_mul hd01
        have h0 := hsingle_clean 0 d0 hd0
        have h1 := hsingle_clean 1 d1 hd1
        have h2 := hsingle_clean 2 d2 hd2
        refine ⟨fun u hu huv => ?_, fun hvU => ?_⟩
        · rw [boundary_add, boundary_add, h0.1 u hu huv, h1.1 u hu huv, h2.1 u hu huv]; ring
        · simp only [EmbeddedTree.root]
          rw [boundary_add, boundary_add, h0.2 hvU, h1.2 hvU, h2.2 hvU, hs3]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hvU : v ∉ U := by
        intro hv
        simp only [hv, ↓reduceIte] at hcard_split
        fin_cases j₀ <;> (dsimp at hj₀; omega)
      simp only [hvU, ↓reduceIte, zero_add] at hcard_split
      have h2z : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have hle := Nat.le_of_dvd (by decide) hdvd
        have hge := (Fact.out : p.Prime).two_le
        omega
      have h2smul : ((2 : ZMod p)⁻¹) • ((1 : AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i))) + 1) =
          1 := by
        have h11 : (1 : AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i))) + 1 = (2 : ZMod p) • 1 := by
          simp [two_smul]
        rw [h11, smul_smul, inv_mul_cancel₀ h2z, one_smul]
      have hφ_one : φ (treeAlphaOdd (.branch v c)) = 1 := by
        rw [hφ_eq]
        fin_cases j₀
        · dsimp at hj₀
          have h1 := hφA_one 1 hvU (by omega)
          have h2 := hφA_one 2 hvU (by omega)
          rw [h1, h2]
          have : φ (A 0) + 1 + 1 - φ (A 0) * 1 * 1 = 1 + 1 := by ring
          rw [this, h2smul]
        · dsimp at hj₀
          have h0 := hφA_one 0 hvU (by omega)
          have h2 := hφA_one 2 hvU (by omega)
          rw [h0, h2]
          have : 1 + φ (A 1) + 1 - 1 * φ (A 1) * 1 = 1 + 1 := by ring
          rw [this, h2smul]
        · dsimp at hj₀
          have h0 := hφA_one 0 hvU (by omega)
          have h1 := hφA_one 1 hvU (by omega)
          rw [h0, h1]
          have : 1 + 1 + φ (A 2) - 1 * 1 * φ (A 2) = 1 + 1 := by ring
          rw [this, h2smul]
      rw [hφ_one] at hc₀
      have h0 := mem_support_one hc₀
      subst h0
      exact ⟨fun u _ _ => boundary_zero u, fun hv => absurd hv hvU⟩

/-! ### 6. Global Extension of Locally Valid Chains -/

/-- Any local `1`-chain `c₀` vanishing on edges incident to `P` and having boundary
`Pi.single u_* (2 ^ (i - 1))` on `U` extends (without modifying any edge incident to `P ∪ U`) to
a global `1`-chain `c_ext` whose boundary is
`Pi.single u_* (2 ^ (i - 1)) - Pi.single w (2 ^ (i - 1))` for some untouched vertex `w ∉ P ∪ U`. -/
theorem exists_chain_extension {m i : ℕ} (P U : Finset (Fin m)) (u₀ : Fin m)
    (huP : u₀ ∉ P) (hcard : (P ∪ U).card < m) (c₀ : Chain m (2 ^ i))
    (hP : ∀ e : EdgeIdx m, (e.src ∈ P ∨ e.dst ∈ P) → c₀ e = 0)
    (hU : ∀ u ∈ U, boundary c₀ u = if u = u₀ then ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) else 0) :
    ∃ (w : Fin m) (c_ext : Chain m (2 ^ i)),
      w ∉ P ∪ U ∧
      (∀ e : EdgeIdx m, (e.src ∈ P ∪ U ∨ e.dst ∈ P ∪ U) → c_ext e = c₀ e) ∧
      (∀ v : Fin m, boundary c_ext v =
        (if v = u₀ then ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) else 0) -
          (if v = w then ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) else 0)) := by
  classical
  have hPU_boundary : ∀ u ∈ P ∪ U,
      boundary c₀ u = if u = u₀ then ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) else 0 := by
    intro u hu
    rcases Finset.mem_union.mp hu with hPu | hUu
    · have hne : u ≠ u₀ := fun h => huP (h ▸ hPu)
      simp only [hne, ↓reduceIte]
      unfold boundary
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : e.src = u
      · rw [hP e (Or.inl (h1.symm ▸ hPu))]; simp
      · by_cases h2 : e.dst = u
        · rw [hP e (Or.inr (h2.symm ▸ hPu))]; simp
        · simp [h1, h2]
    · exact hU u hUu
  let s : ZMod (2 ^ i) := ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))
  have hex_w : ∃ w : Fin m, w ∉ P ∪ U ∧ (u₀ ∉ U → w = u₀) := by
    by_cases huU : u₀ ∈ U
    · have hlt : (P ∪ U).card < (Finset.univ : Finset (Fin m)).card := by simpa using hcard
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨w, hw, fun h => absurd huU h⟩
    · exact ⟨u₀, fun h => (Finset.mem_union.mp h).elim huP huU, fun _ => rfl⟩
  obtain ⟨w, hwPU, hwu⟩ := hex_w
  let outside : Finset (Fin m) := (Finset.univ \ (P ∪ U)).erase w
  let c_ext : Chain m (2 ^ i) :=
    c₀ + ∑ x ∈ outside, directedEdgeChain w x (boundary c₀ x)
  refine ⟨w, c_ext, hwPU, ?_, ?_⟩
  · intro e he
    have hsum0 : (∑ x ∈ outside, directedEdgeChain w x (boundary c₀ x)) e = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxPU : x ∉ P ∪ U := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2
      simp only [directedEdgeChain]
      split_ifs with h1 h2
      · rcases he with h | h
        · rw [h1.1] at h; exact absurd h hwPU
        · rw [h1.2] at h; exact absurd h hxPU
      · rcases he with h | h
        · rw [h2.1] at h; exact absurd h hxPU
        · rw [h2.2] at h; exact absurd h hwPU
      · rfl
    simp [c_ext, Pi.add_apply, hsum0]
  · have hnotw : ∀ v : Fin m, v ≠ w →
        boundary c_ext v = (if v = u₀ then s else 0) := by
      intro v hvw
      rw [boundary_add, boundary_sum]
      simp only [boundary_directedEdgeChain, hvw.symm, ↓reduceIte, zero_sub, Finset.sum_neg_distrib]
      by_cases hvPU : v ∈ P ∪ U
      · have hv_out : v ∉ outside := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 hvPU
        have hsum0 : (∑ x ∈ outside, if x = v then boundary c₀ x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hxv : x ≠ v := fun h => hv_out (h ▸ hx)
            simp only [hxv, ↓reduceIte]
        rw [hsum0, neg_zero, add_zero]
        exact hPU_boundary v hvPU
      · have hv_out : v ∈ outside :=
          Finset.mem_erase.mpr ⟨hvw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvPU⟩⟩
        have hsumv : (∑ x ∈ outside, if x = v then boundary c₀ x else 0) = boundary c₀ v := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro x _ hxv; simp only [hxv, ↓reduceIte]
          · intro h; exact absurd hv_out h
        rw [hsumv, add_neg_cancel]
        have hvu0 : v ≠ u₀ := by
          intro h; subst h
          have huU : v ∉ U := fun hu => hvPU (Finset.mem_union_right P hu)
          exact hvw (hwu huU).symm
        simp only [hvu0, ↓reduceIte]
    intro v
    by_cases hvw : v = w
    · subst hvw
      have htot := sum_boundary c_ext
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at htot
      have hrest : ∑ x ∈ Finset.univ.erase v, boundary c_ext x =
          ∑ x ∈ Finset.univ.erase v, (if x = u₀ then s else 0) :=
        Finset.sum_congr rfl fun x hx => hnotw x (Finset.ne_of_mem_erase hx)
      rw [hrest] at htot
      have htarget : ∑ x ∈ Finset.univ.erase v, (if x = u₀ then s else 0) =
          if v = u₀ then 0 else s := by
        by_cases hvu : v = u₀
        · subst hvu
          simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun x hx => by
            simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
        · simp only [hvu, ↓reduceIte]
          rw [Finset.sum_eq_single u₀]
          · simp
          · intro x _ hxu; simp only [hxu, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hvu, Finset.mem_univ _⟩) h
      rw [htarget] at htot
      by_cases hvu : v = u₀
      · simp only [hvu, ↓reduceIte, add_zero] at htot ⊢
        rw [htot, sub_self]
      · simp only [hvu, ↓reduceIte, zero_sub] at htot ⊢
        exact eq_neg_of_add_eq_zero_left htot
    · simp only [hnotw v hvw, hvw, ↓reduceIte, sub_zero]; rfl

end PaperLib.FiniteModelTheory
