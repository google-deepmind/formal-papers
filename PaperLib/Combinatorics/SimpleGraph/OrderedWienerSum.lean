/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Ordered Wiener Sums and Unordered Wiener Indices of Simple Graphs

This module develops the ordered Wiener distance sum `SimpleGraph.orderedWienerSum` and the
unconditional unordered Wiener index `SimpleGraph.unorderedWienerIndex` on simple graphs, together
with their poset specializations for Hasse diagrams `SimpleGraph.hasse`:

- `SimpleGraph.orderedWienerSum`: the ordered pair sum `∑ᶠ u : V, ∑ᶠ v : V, G.dist u v` (taking
  the junk value `0` when the outer or inner support is infinite; equal to the exact double sum
  over `V × V` whenever `V` is finite). This is the quantity called the Wiener index in lattice and
  poset combinatorics (e.g. Defant et al. and Bourn–Erickson).
- `SimpleGraph.unorderedWienerIndex`: half of `G.orderedWienerSum`, matching the classical
  unordered-pair sum over `Sym2 V` and `Finset.powersetCard 2` on finite graphs.
- Unconditional parity `SimpleGraph.two_dvd_orderedWienerSum` and
  `SimpleGraph.two_mul_unorderedWienerIndex_eq_orderedWienerSum`, isomorphism invariance
  `SimpleGraph.Iso.orderedWienerSum_eq` and `SimpleGraph.Iso.unorderedWienerIndex_eq`, poset
  Hasse-dual invariance, complete-graph evaluations, and concrete `Fin 3` path/complete/edgeless
  witnesses.

## Main declarations

- `SimpleGraph.orderedWienerSum`, `SimpleGraph.orderedWienerSum_def`,
  `SimpleGraph.orderedWienerSum_eq_sum`, `SimpleGraph.orderedWienerSum_eq_zero_of_subsingleton`,
  `SimpleGraph.orderedWienerSum_bot`, `SimpleGraph.orderedWienerSum_top`.
- `SimpleGraph.unorderedWienerIndex`, `SimpleGraph.unorderedWienerIndex_def`,
  `SimpleGraph.sym2Dist`, `SimpleGraph.unorderedWienerIndex_eq_sum_sym2`,
  `SimpleGraph.unorderedWienerIndex_eq_sum_sym2_not_isDiag`,
  `SimpleGraph.unorderedWienerIndex_eq_sum_powersetCard_two`,
  `SimpleGraph.two_dvd_orderedWienerSum`,
  `SimpleGraph.two_mul_unorderedWienerIndex_eq_orderedWienerSum`,
  `SimpleGraph.unorderedWienerIndex_eq_zero_of_subsingleton`,
  `SimpleGraph.unorderedWienerIndex_bot`, `SimpleGraph.unorderedWienerIndex_top`.
- `SimpleGraph.Iso.orderedWienerSum_eq`, `SimpleGraph.Iso.unorderedWienerIndex_eq`,
  `SimpleGraph.posetWienerSum`, `SimpleGraph.posetWienerIndex`,
  `SimpleGraph.posetWienerSum_dual`, `SimpleGraph.posetWienerIndex_dual`.
- `SimpleGraph.orderedWienerSum_pathGraph_three`,
  `SimpleGraph.unorderedWienerIndex_pathGraph_three`,
  `SimpleGraph.orderedWienerSum_top_fin_three`, `SimpleGraph.orderedWienerSum_bot_fin_three`.

## References

* Rebecca Bourn, William Q. Erickson, *Palindromicity of the numerator of a statistical
  generating function*, arXiv:2307.02652 (2023) (source licensed under CC BY 4.0).
-/

open scoped Finset

namespace SimpleGraph

variable {V W : Type*}

/-! ### Ordered Wiener sum and unordered Wiener index -/

/-- The ordered Wiener sum of a simple graph `G`: the finitely supported double sum
`∑ᶠ u : V, ∑ᶠ v : V, G.dist u v` (evaluating to `0` if the support is infinite, and equal to
`∑ u : V, ∑ v : V, G.dist u v` when `V` is finite). -/
@[expose] public noncomputable def orderedWienerSum (G : SimpleGraph V) : ℕ :=
  ∑ᶠ u : V, ∑ᶠ v : V, G.dist u v

/-- Definitional unfolding of `SimpleGraph.orderedWienerSum`. -/
public theorem orderedWienerSum_def (G : SimpleGraph V) :
    G.orderedWienerSum = ∑ᶠ u : V, ∑ᶠ v : V, G.dist u v := (rfl)

/-- The unconditional unordered Wiener index of a simple graph `G`: half the ordered Wiener sum
`G.orderedWienerSum / 2`. -/
@[expose] public noncomputable def unorderedWienerIndex (G : SimpleGraph V) : ℕ :=
  G.orderedWienerSum / 2

/-- Definitional unfolding of `SimpleGraph.unorderedWienerIndex`. -/
public theorem unorderedWienerIndex_def (G : SimpleGraph V) :
    G.unorderedWienerIndex = G.orderedWienerSum / 2 := (rfl)

/-- Symmetric distance lifted to unordered pairs `Sym2 V`. -/
@[expose] public noncomputable def sym2Dist (G : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩

/-- Evaluating `sym2Dist G` on `s(u, v)` recovers `G.dist u v`. -/
@[simp, grind =]
public theorem sym2Dist_mk (G : SimpleGraph V) (u v : V) :
    G.sym2Dist s(u, v) = G.dist u v := (rfl)

/-- On any finite vertex type, `G.orderedWienerSum` equals the double finite sum of `G.dist`. -/
public theorem orderedWienerSum_eq_sum [Fintype V] (G : SimpleGraph V) :
    G.orderedWienerSum = ∑ u : V, ∑ v : V, G.dist u v := by
  rw [orderedWienerSum_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ finsum_eq_sum_of_fintype _

/-- If `V` has at most one vertex, then `G.orderedWienerSum = 0`. -/
public theorem orderedWienerSum_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.orderedWienerSum = 0 := by
  have h0 : ∀ u v : V, G.dist u v = 0 := fun u v ↦ by
    rw [Subsingleton.elim u v, dist_self]
  simp [orderedWienerSum_def, h0]

/-- The edgeless graph `⊥` has ordered Wiener sum `0`. -/
@[simp]
public theorem orderedWienerSum_bot : (⊥ : SimpleGraph V).orderedWienerSum = 0 := by
  simp [orderedWienerSum_def]

/-- The edgeless graph `⊥` has unordered Wiener index `0`. -/
@[simp]
public theorem unorderedWienerIndex_bot : (⊥ : SimpleGraph V).unorderedWienerIndex = 0 := by
  simp [unorderedWienerIndex_def]

private theorem sum_symm_eq_two_mul_sym2 {α : Type*} (S : Finset α)
    (d : α → α → ℕ) (hdiag : ∀ u, d u u = 0) (hsymm : ∀ u v, d u v = d v u) :
    ∑ u ∈ S, ∑ v ∈ S, d u v = 2 * ∑ x ∈ S.sym2, Sym2.lift ⟨d, hsymm⟩ x := by
  classical
  rw [← Finset.sum_product']
  have hfib : ∑ p ∈ S ×ˢ S, d p.1 p.2 =
      ∑ x ∈ S.sym2, ∑ p ∈ (S ×ˢ S).filter (fun p ↦ s(p.1, p.2) = x), d p.1 p.2 :=
    (Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := S.sym2) (g := fun p ↦ s(p.1, p.2))
      (fun p hp ↦ Finset.mk_mem_sym2_iff.mpr (Finset.mem_product.mp hp))
      (fun p ↦ d p.1 p.2)).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  induction x using Sym2.ind with
  | _ a b =>
    obtain ⟨haS, hbS⟩ := Finset.mk_mem_sym2_iff.mp hx
    by_cases hab : a = b
    · subst hab
      have hl : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ s(p.1, p.2) = s(a, a)), d p.1 p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rcases p with ⟨u, v⟩
        have hmk : (u = a ∧ v = a) ∨ (u = a ∧ v = a) :=
          Sym2.eq_iff.mp (Finset.mem_filter.mp hp).2
        rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hdiag _
      have hlift : Sym2.lift ⟨d, hsymm⟩ s(a, a) = 0 := by
        change d a a = 0
        exact hdiag a
      rw [hl, hlift, mul_zero]
    · have hsub : (S ×ˢ S).filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨haS, hbS⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hbS, haS⟩, Or.inr ⟨rfl, rfl⟩⟩
      have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.ext_iff.mp h).1
      have hlift : Sym2.lift ⟨d, hsymm⟩ s(a, b) = d a b := rfl
      rw [hsub, Finset.sum_pair hne, hlift, hsymm b a, ← two_mul]

private theorem mem_dist_support_of_dist_ne_zero {G : SimpleGraph V} {u v : V}
    (hu : (Function.support fun w ↦ G.dist u w).Finite) (huv : G.dist u v ≠ 0) :
    (Function.support fun w ↦ G.dist v w).Finite ∧ (∑ᶠ w : V, G.dist v w) ≠ 0 := by
  have hru : G.Reachable u v := Reachable.of_dist_ne_zero huv
  have hsub :
      (Function.support fun w ↦ G.dist v w) ⊆ insert u (Function.support fun w ↦ G.dist u w) := by
    intro w hw
    simp only [Function.mem_support, ne_eq, Set.mem_insert_iff] at hw ⊢
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      have hrw : G.Reachable v w := Reachable.of_dist_ne_zero hw
      exact fun h0 ↦ hwu (Eq.symm ((hru.trans hrw).dist_eq_zero_iff.mp h0))
  have hfin : (Function.support fun w ↦ G.dist v w).Finite := (hu.insert u).subset hsub
  refine ⟨hfin, fun hsum ↦ ?_⟩
  have hle : G.dist v u ≤ ∑ᶠ w : V, G.dist v w := by
    rw [finsum_eq_sum _ hfin]
    have hmem : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by simp [G.dist_comm, huv])
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  rw [hsum, G.dist_comm] at hle
  exact huv (Nat.eq_zero_of_le_zero hle)

/-- For every simple graph `G` (finite or infinite), `2` divides `G.orderedWienerSum`. -/
public theorem two_dvd_orderedWienerSum (G : SimpleGraph V) : 2 ∣ G.orderedWienerSum := by
  classical
  let outerFn : V → ℕ := fun u ↦ ∑ᶠ v : V, G.dist u v
  by_cases hS : (Function.support outerFn).Finite
  · have hclosed : ∀ u ∈ hS.toFinset, ∀ v : V, G.dist u v ≠ 0 → v ∈ hS.toFinset := by
      intro u hu v huv
      have hu_fin : (Function.support fun w ↦ G.dist u w).Finite := by
        by_contra hinf
        have hzero : outerFn u = 0 := finsum_of_infinite_support (Set.not_finite.mp hinf)
        exact (hS.mem_toFinset.mp hu) hzero
      exact hS.mem_toFinset.mpr (mem_dist_support_of_dist_ne_zero hu_fin huv).2
    have houter : G.orderedWienerSum = ∑ u ∈ hS.toFinset, ∑ v ∈ hS.toFinset, G.dist u v := by
      rw [orderedWienerSum_def, finsum_eq_sum _ hS]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_fin : (Function.support fun w ↦ G.dist u w).Finite := by
        by_contra hinf
        have hzero : outerFn u = 0 := finsum_of_infinite_support (Set.not_finite.mp hinf)
        exact (hS.mem_toFinset.mp hu) hzero
      change ∑ᶠ v : V, G.dist u v = ∑ v ∈ hS.toFinset, G.dist u v
      rw [finsum_eq_sum _ hu_fin]
      refine Finset.sum_subset
        (fun v hv ↦ hclosed u hu v (by simpa using hu_fin.mem_toFinset.mp hv))
        (fun v _ hv' ↦ ?_)
      by_contra hne
      exact hv' (hu_fin.mem_toFinset.mpr hne)
    rw [houter, sum_symm_eq_two_mul_sym2 hS.toFinset G.dist (fun _ ↦ G.dist_self)
      (fun _ _ ↦ G.dist_comm)]
    exact dvd_mul_right 2 _
  · rw [orderedWienerSum_def, finsum_of_infinite_support (Set.not_finite.mp hS)]
    exact dvd_zero 2

/-- Unconditionally, twice `G.unorderedWienerIndex` equals `G.orderedWienerSum`. -/
public theorem two_mul_unorderedWienerIndex_eq_orderedWienerSum (G : SimpleGraph V) :
    2 * G.unorderedWienerIndex = G.orderedWienerSum := by
  rw [unorderedWienerIndex_def]
  exact Nat.mul_div_cancel' G.two_dvd_orderedWienerSum

/-- Twice `G.unorderedWienerIndex` equals the finite double sum of `G.dist` over `[Fintype V]`. -/
public theorem two_mul_unorderedWienerIndex_eq_sum [Fintype V] (G : SimpleGraph V) :
    2 * G.unorderedWienerIndex = ∑ u : V, ∑ v : V, G.dist u v := by
  rw [two_mul_unorderedWienerIndex_eq_orderedWienerSum, orderedWienerSum_eq_sum]

/-- On a finite vertex type, `G.unorderedWienerIndex` equals the sum of `G.sym2Dist` over
`Sym2 V`. -/
public theorem unorderedWienerIndex_eq_sum_sym2 [Fintype V] (G : SimpleGraph V) :
    G.unorderedWienerIndex = ∑ x : Sym2 V, G.sym2Dist x := by
  classical
  have h2 : 2 * G.unorderedWienerIndex = 2 * ∑ x : Sym2 V, G.sym2Dist x := by
    rw [two_mul_unorderedWienerIndex_eq_sum,
      sum_symm_eq_two_mul_sym2 Finset.univ G.dist (fun _ ↦ G.dist_self) (fun _ _ ↦ G.dist_comm),
      Finset.sym2_univ]
    rfl
  omega

/-- On a finite vertex type with decidable equality, `G.unorderedWienerIndex` equals the sum of
`G.sym2Dist` over non-diagonal unordered pairs in `Sym2 V`. -/
public theorem unorderedWienerIndex_eq_sum_sym2_not_isDiag [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.unorderedWienerIndex =
      ∑ x ∈ (Finset.univ : Finset (Sym2 V)).filter (fun x ↦ ¬ x.IsDiag), G.sym2Dist x := by
  have hdiag :
      ∑ x ∈ (Finset.univ : Finset (Sym2 V)).filter (fun x ↦ x.IsDiag), G.sym2Dist x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    induction x using Sym2.ind with
    | _ a b =>
      have hab : a = b := Sym2.mk_isDiag_iff.mp (Finset.mem_filter.mp hx).2
      subst hab; simp
  rw [unorderedWienerIndex_eq_sum_sym2,
    ← Finset.sum_filter_not_add_sum_filter (Finset.univ : Finset (Sym2 V)) (fun x ↦ x.IsDiag),
    hdiag, add_zero]

private theorem sup_pair_dist [DecidableEq V] (G : SimpleGraph V) (a b : V) :
    ({a, b} : Finset V).sup (fun u ↦ ({a, b} : Finset V).sup fun v ↦ G.dist u v) = G.dist a b := by
  have hba : G.dist b a = G.dist a b := G.dist_comm
  simp only [Finset.sup_insert, Finset.sup_singleton, dist_self, hba]
  change max (max 0 (G.dist a b)) (max (G.dist a b) 0) = G.dist a b
  omega

/-- On a finite vertex type, `G.unorderedWienerIndex` equals the sum of `G.dist` over unordered
`2`-element subsets `{u, v} ∈ Finset.univ.powersetCard 2`, where
`p.sup (fun u ↦ p.sup (fun v ↦ G.dist u v))` evaluates to `G.dist u v` on `p = {u, v}`. -/
public theorem unorderedWienerIndex_eq_sum_powersetCard_two [Fintype V] (G : SimpleGraph V) :
    G.unorderedWienerIndex = ∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
      p.sup fun u ↦ p.sup fun v ↦ G.dist u v := by
  classical
  rw [unorderedWienerIndex_eq_sum_sym2_not_isDiag]
  refine Finset.sum_nbij Sym2.toFinset ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Sym2.card_toFinset_of_not_isDiag z (Finset.mem_filter.mp hz).2⟩
  · intro z₁ hz₁ z₂ _hz₂ h
    induction z₁ using Sym2.ind with
    | _ a b =>
      induction z₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp hz₁).2
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h
        have ha : a = c ∨ a = d := by
          have := Finset.ext_iff.mp h a; simpa using this
        have hb : b = c ∨ b = d := by
          have := Finset.ext_iff.mp h b; simpa using this
        rw [Sym2.eq_iff]
        rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases hb with rfl | rfl
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab
  · intro p hp
    obtain ⟨a, b, hab, rfl⟩ :=
      Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hp)).2
    refine ⟨s(a, b), ?_, Sym2.toFinset_mk_eq⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Sym2.mk_isDiag_iff, true_and]
    exact hab
  · intro z _
    induction z using Sym2.ind with
    | _ a b =>
      rw [Sym2.toFinset_mk_eq, sup_pair_dist, sym2Dist_mk]

/-- If `V` has at most one vertex, then `G.unorderedWienerIndex = 0`. -/
public theorem unorderedWienerIndex_eq_zero_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) : G.unorderedWienerIndex = 0 := by
  simp [unorderedWienerIndex_def, orderedWienerSum_eq_zero_of_subsingleton]

/-! ### Invariance, complete graphs, and poset Wiener invariants -/

/-- Graph isomorphisms preserve `orderedWienerSum` unconditionally. -/
public theorem Iso.orderedWienerSum_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.orderedWienerSum = H.orderedWienerSum := by
  rw [orderedWienerSum_def, orderedWienerSum_def, ← finsum_comp_equiv φ.toEquiv]
  refine congrArg (finsum (M := ℕ)) (funext fun u ↦ ?_)
  rw [← finsum_comp_equiv φ.toEquiv]
  exact congrArg (finsum (M := ℕ)) (funext fun v ↦ (φ.dist_eq u v).symm)

/-- Graph isomorphisms preserve `unorderedWienerIndex` unconditionally. -/
public theorem Iso.unorderedWienerIndex_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.unorderedWienerIndex = H.unorderedWienerIndex := by
  simp only [unorderedWienerIndex_def, φ.orderedWienerSum_eq]

/-- On a finite vertex type of cardinality `n`, the complete graph `⊤` has ordered Wiener sum
`n * (n - 1)`. -/
@[simp]
public theorem orderedWienerSum_top [Fintype V] :
    (⊤ : SimpleGraph V).orderedWienerSum = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [orderedWienerSum_eq_sum]
  have hrow : ∀ u : V, ∑ v : V, (⊤ : SimpleGraph V).dist u v = Fintype.card V - 1 := by
    intro u
    have hdiag : ∑ v : V, (⊤ : SimpleGraph V).dist u v =
        ∑ v : V, if v = u then 0 else 1 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v = u
      · subst hv; simp
      · simp [hv, dist_top_of_ne (Ne.symm hv)]
    rw [hdiag, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- On a finite vertex type of cardinality `n`, the complete graph `⊤` has unordered Wiener index
`(Fintype.card V).choose 2`. -/
@[simp]
public theorem unorderedWienerIndex_top [Fintype V] :
    (⊤ : SimpleGraph V).unorderedWienerIndex = (Fintype.card V).choose 2 := by
  rw [unorderedWienerIndex_def, orderedWienerSum_top, Nat.choose_two_right]

/-- The ordered poset Wiener sum `d(P)` of a preordered type `P`, defined as the ordered Wiener
sum of its Hasse diagram `SimpleGraph.hasse P`. -/
@[expose] public noncomputable def posetWienerSum (P : Type*) [Preorder P] : ℕ :=
  (hasse P).orderedWienerSum

/-- Definitional unfolding of `SimpleGraph.posetWienerSum`. -/
public theorem posetWienerSum_def (P : Type*) [Preorder P] :
    posetWienerSum P = (hasse P).orderedWienerSum := (rfl)

/-- The poset Wiener index `W(P)` of a preordered type `P`, defined as the unordered Wiener index
of its Hasse diagram `SimpleGraph.hasse P`. -/
@[expose] public noncomputable def posetWienerIndex (P : Type*) [Preorder P] : ℕ :=
  (hasse P).unorderedWienerIndex

/-- Definitional unfolding of `SimpleGraph.posetWienerIndex`. -/
public theorem posetWienerIndex_def (P : Type*) [Preorder P] :
    posetWienerIndex P = (hasse P).unorderedWienerIndex := (rfl)

/-- Order-dual posets have the same ordered poset Wiener sum. -/
@[simp]
public theorem posetWienerSum_dual (P : Type*) [Preorder P] :
    posetWienerSum Pᵒᵈ = posetWienerSum P :=
  (hasseDualIso (α := P)).orderedWienerSum_eq

/-- Order-dual posets have the same unordered poset Wiener index. -/
@[simp]
public theorem posetWienerIndex_dual (P : Type*) [Preorder P] :
    posetWienerIndex Pᵒᵈ = posetWienerIndex P :=
  (hasseDualIso (α := P)).unorderedWienerIndex_eq

/-! ### Three-vertex witnesses -/

/-- Exact ordered Wiener sum of the path graph `pathGraph 3`: `d(P_3) = 8`. -/
public theorem orderedWienerSum_pathGraph_three : (pathGraph 3).orderedWienerSum = 8 := by
  have h01 : (pathGraph 3).dist 0 1 = 1 :=
    dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl (by decide)))
  have h12 : (pathGraph 3).dist 1 2 = 1 :=
    dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl (by decide)))
  have h02 : (pathGraph 3).dist 0 2 = 2 := by
    have hle : (pathGraph 3).dist 0 2 ≤ 2 := by
      have e01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl (by decide))
      have e12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl (by decide))
      let hw : (pathGraph 3).Walk 0 2 := Walk.cons e01 (Walk.cons e12 .nil)
      exact (dist_le hw).trans_eq rfl
    have hgt : 1 < (pathGraph 3).dist 0 2 :=
      (connected_pathGraph_add_one 2).one_lt_dist_of_ne_of_not_adj (by decide)
        (by rw [pathGraph_adj]; decide)
    omega
  have h10 : (pathGraph 3).dist 1 0 = 1 := (pathGraph 3).dist_comm.trans h01
  have h20 : (pathGraph 3).dist 2 0 = 2 := (pathGraph 3).dist_comm.trans h02
  have h21 : (pathGraph 3).dist 2 1 = 1 := (pathGraph 3).dist_comm.trans h12
  rw [orderedWienerSum_eq_sum]
  simp only [Fin.sum_univ_three, dist_self, h01, h12, h02, h10, h20, h21]
  omega

/-- Exact unordered Wiener index of `pathGraph 3`: `W(P_3) = 4`. -/
public theorem unorderedWienerIndex_pathGraph_three :
    (pathGraph 3).unorderedWienerIndex = 4 := by
  rw [unorderedWienerIndex_def, orderedWienerSum_pathGraph_three]

/-- Concrete witness for the complete graph on `Fin 3`: `d(K_3) = 6` and `W(K_3) = 3`. -/
public theorem orderedWienerSum_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).orderedWienerSum = 6 ∧
      (⊤ : SimpleGraph (Fin 3)).unorderedWienerIndex = 3 := by
  simp

/-- Concrete witness for the edgeless graph on `Fin 3`: `d(⊥) = 0` and `W(⊥) = 0`. -/
public theorem orderedWienerSum_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).orderedWienerSum = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).unorderedWienerIndex = 0 := by
  simp

end SimpleGraph
