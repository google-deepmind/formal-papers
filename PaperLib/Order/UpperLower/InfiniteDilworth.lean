/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.UpperLower.Dilworth

import Mathlib.Topology.Compactness.Compact

/-!
# Infinite Dilworth Theorem via Compactness

Arbitrary-cardinality (infinite) version of Dilworth's chain-partition theorem, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via
Tychonoff compactness of `P → Fin w` applied to finite subposets partitioned by
`Finset.exists_chain_partition_of_forall_antichain_le`. Includes weak duality for chain colorings
and finite chain coverings, equivalence with `Order.HasBoundedAntichainWidth`, indexed and
unindexed chain-partition formulations, order-isomorphism invariance, and positive/negative
witnesses on infinite and finite partial orders.

## Main results

- `Order.HasBoundedAntichainWidth.mono`, `Order.hasBoundedAntichainWidth_zero_iff_isEmpty`,
  `Order.pos_of_hasBoundedAntichainWidth_of_nonempty`, `OrderIso.hasBoundedAntichainWidth_iff`,
  `Order.HasBoundedAntichainWidth.finite_of_isAntichain`,
  `Order.HasBoundedAntichainWidth.ncard_le_of_isAntichain`,
  `Order.hasBoundedAntichainWidth_iff_forall_set`: monotonicity, empty/nonempty boundary
  characterizations, order-isomorphism invariance, and arbitrary-subset antichain finiteness and
  cardinality bounds.
- `Order.card_le_of_chain_coloring`, `Order.hasBoundedAntichainWidth_of_chain_coloring`,
  `Order.card_le_of_chain_family`, `Order.hasBoundedAntichainWidth_of_chain_family`: weak duality
  between finite antichains and finite chain colorings or chain coverings.
- `Order.exists_chain_coloring_of_hasBoundedAntichainWidth`,
  `Order.hasBoundedAntichainWidth_iff_exists_chain_coloring`: Dilworth's chain-coloring theorem for
  arbitrary (possibly infinite) partial orders of bounded antichain width.
- `Order.exists_chain_family_of_hasBoundedAntichainWidth`,
  `Order.hasBoundedAntichainWidth_iff_exists_chain_family`,
  `Order.exists_chain_set_partition_of_hasBoundedAntichainWidth`: indexed and unindexed
  pairwise-disjoint chain-partition formulations of the infinite Dilworth theorem.
- `Order.exists_chain_coloring_int_sum_int`, `Order.hasBoundedAntichainWidth_int_sum_int`,
  `Order.exists_chain_family_int_sum_int`, `Order.not_hasBoundedAntichainWidth_int_sum_int_one`,
  `Order.not_exists_chain_coloring_int_sum_int_one`,
  `Order.not_exists_chain_coloring_of_antichain_fin_succ`,
  `Order.not_exists_chain_coloring_bool_prod_one`,
  `Order.not_hasBoundedAntichainWidth_nat_prod_dual`,
  `Order.not_exists_chain_coloring_nat_prod_dual`: positive infinite width-2 witness on `ℤ ⊕ ℤ`
  and negative/sharpness witnesses on `ℤ ⊕ ℤ`, `Bool × Bool`, and `ℕ × ℕᵒᵈ`.

## References

- R. P. Dilworth, *A Decomposition Theorem for Partially Ordered Sets*, Annals of Mathematics 51
  (1950), 161–166, `doi:10.2307/1969503`.
- N. G. de Bruijn and P. Erdős, *A Colour Problem for Infinite Graphs and a Problem in the Theory
  of Relations*, Indagationes Mathematicae 13 (1951), 371–373,
  `doi:10.1016/s1385-7258(51)50053-7`.
- K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications 65, Cambridge
  University Press, 1997, `doi:10.1017/cbo9780511574719`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4.
* Talia Fernós, *Le Conte de la Mesure sur les Complexes Cubiques CAT(0)*, arXiv:2403.16360
  (2024) (source licensed under CC BY 4.0).

## Tags

Dilworth theorem, infinite poset, antichain width, chain partition, Tychonoff compactness
-/

public section

namespace Order

/-! ### Bounded antichain width API and weak duality -/

section WeakDuality

/-- `Order.HasBoundedAntichainWidth` is monotone in the width bound. -/
theorem HasBoundedAntichainWidth.mono {P : Type*} [Preorder P] {w₁ w₂ : ℕ}
    (hw : HasBoundedAntichainWidth P w₁) (h : w₁ ≤ w₂) :
    HasBoundedAntichainWidth P w₂ :=
  fun A hA ↦ (hw A hA).trans h

/-- A preorder has antichain width at most `0` if and only if its carrier is empty. -/
theorem hasBoundedAntichainWidth_zero_iff_isEmpty {P : Type*} [Preorder P] :
    HasBoundedAntichainWidth P 0 ↔ IsEmpty P := by
  refine ⟨fun hw ↦ ⟨fun x ↦ ?_⟩, fun _ A _ ↦ ?_⟩
  · have hle : ({x} : Finset P).card ≤ 0 := hw {x} (by simp)
    simp at hle
  · simp [Finset.eq_empty_of_isEmpty A]

/-- Any nonempty preorder with antichain width at most `w` satisfies `0 < w`. -/
theorem pos_of_hasBoundedAntichainWidth_of_nonempty {P : Type*} [Preorder P] [Nonempty P]
    {w : ℕ} (hw : HasBoundedAntichainWidth P w) : 0 < w := by
  obtain ⟨x⟩ := ‹Nonempty P›
  have hle : 1 ≤ w := by simpa using hw {x} (by simp)
  omega

private lemma hasBoundedAntichainWidth_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {w : ℕ} (hw : HasBoundedAntichainWidth P w) :
    HasBoundedAntichainWidth Q w := by
  classical
  intro B hB
  let A : Finset P := B.image e.symm
  have hA : IsAntichain (· ≤ ·) (A : Set P) := by
    rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
    exact hB hx hy (fun h ↦ hne (congrArg e.symm h)) (e.symm.le_iff_le.mp hle)
  have hcard : B.card = A.card := (Finset.card_image_of_injective B e.symm.injective).symm
  exact hcard ▸ hw A hA

/-- `Order.HasBoundedAntichainWidth` is invariant under order isomorphism. -/
theorem _root_.OrderIso.hasBoundedAntichainWidth_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (w : ℕ) :
    HasBoundedAntichainWidth P w ↔ HasBoundedAntichainWidth Q w :=
  ⟨hasBoundedAntichainWidth_of_orderIso e, hasBoundedAntichainWidth_of_orderIso e.symm⟩

/-- Under `Order.HasBoundedAntichainWidth P w`, every antichain subset `S : Set P` is finite. -/
theorem HasBoundedAntichainWidth.finite_of_isAntichain {P : Type*} [Preorder P] {w : ℕ}
    (hw : HasBoundedAntichainWidth P w) {S : Set P} (hS : IsAntichain (· ≤ ·) S) :
    S.Finite := by
  by_contra hinf
  obtain ⟨A, hAS, hcard⟩ := (show S.Infinite from hinf).exists_subset_card_eq (w + 1)
  have hle := hw A (hS.subset hAS)
  omega

/-- Under `Order.HasBoundedAntichainWidth P w`, every antichain subset `S : Set P` has `S.ncard`
at most `w`. -/
theorem HasBoundedAntichainWidth.ncard_le_of_isAntichain {P : Type*} [Preorder P] {w : ℕ}
    (hw : HasBoundedAntichainWidth P w) {S : Set P} (hS : IsAntichain (· ≤ ·) S) :
    S.ncard ≤ w := by
  have hfin : S.Finite := hw.finite_of_isAntichain hS
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact hw hfin.toFinset (by simpa [hfin.coe_toFinset] using hS)

/-- `Order.HasBoundedAntichainWidth P w` holds if and only if every antichain `S : Set P` is
finite of cardinality at most `w`. -/
theorem hasBoundedAntichainWidth_iff_forall_set {P : Type*} [Preorder P] (w : ℕ) :
    HasBoundedAntichainWidth P w ↔
      ∀ S : Set P, IsAntichain (· ≤ ·) S → S.Finite ∧ S.ncard ≤ w :=
  ⟨fun hw S hS ↦ ⟨hw.finite_of_isAntichain hS, hw.ncard_le_of_isAntichain hS⟩,
    fun h A hA ↦ by
      have hcard := (h (A : Set P) hA).2
      rwa [Set.ncard_coe_finset] at hcard⟩

private lemma card_le_of_fin_coloring_ne {P : Type*} [LE P] {w : ℕ}
    {c : P → Fin w} (hc : ∀ ⦃a b : P⦄, a ≠ b → c a = c b → a ≤ b ∨ b ≤ a)
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    A.card ≤ w := by
  classical
  have hinj : Set.InjOn c (A : Set P) := fun a ha b hb hab ↦ by_contra fun hne ↦
    (hc hne hab).elim (hA ha hb hne) (hA hb ha (Ne.symm hne))
  calc
    A.card = (A.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_le_univ _
    _ = w := Finset.card_fin w

/-- Weak duality for chain colorings: if `c : P → Fin w` assigns equal colors only to comparable
elements, then every finite antichain in `P` has cardinality at most `w`. -/
theorem card_le_of_chain_coloring {P : Type*} [LE P] {w : ℕ}
    {c : P → Fin w} (hc : ∀ ⦃a b : P⦄, c a = c b → a ≤ b ∨ b ≤ a)
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    A.card ≤ w :=
  card_le_of_fin_coloring_ne (fun _ _ _ hab ↦ hc hab) hA

/-- Weak duality: admitting a `Fin w`-valued chain coloring implies
`Order.HasBoundedAntichainWidth P w`. -/
theorem hasBoundedAntichainWidth_of_chain_coloring {P : Type*} [Preorder P] {w : ℕ}
    {c : P → Fin w} (hc : ∀ ⦃a b : P⦄, c a = c b → a ≤ b ∨ b ≤ a) :
    HasBoundedAntichainWidth P w :=
  fun _ hA ↦ card_le_of_chain_coloring hc hA

/-- Weak duality for chain families: if `P` is covered by `w` chains `C : Fin w → Set P`, then
every finite antichain in `P` has cardinality at most `w`. -/
theorem card_le_of_chain_family {P : Type*} [LE P] {w : ℕ} {C : Fin w → Set P}
    (hC : ∀ i, IsChain (· ≤ ·) (C i)) (hcov : (⋃ i, C i) = Set.univ)
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    A.card ≤ w := by
  let pick : P → Fin w := fun x ↦ (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)).choose
  have hpick : ∀ x : P, x ∈ C (pick x) :=
    fun x ↦ (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)).choose_spec
  exact card_le_of_fin_coloring_ne (c := pick)
    (fun a b hne hab ↦ hC (pick a) (hpick a) (hab ▸ hpick b) hne) hA

/-- Weak duality: a covering of `P` by `w` chains implies `Order.HasBoundedAntichainWidth P w`. -/
theorem hasBoundedAntichainWidth_of_chain_family {P : Type*} [Preorder P] {w : ℕ}
    {C : Fin w → Set P} (hC : ∀ i, IsChain (· ≤ ·) (C i)) (hcov : (⋃ i, C i) = Set.univ) :
    HasBoundedAntichainWidth P w :=
  fun _ hA ↦ card_le_of_chain_family hC hcov hA

end WeakDuality

/-! ### Infinite Dilworth theorem via compactness -/

section InfiniteDilworth

/-- **Infinite Dilworth theorem (chain-coloring form)**: if an arbitrary (possibly infinite)
partial order `P` satisfies `Order.HasBoundedAntichainWidth P w`, then there exists a coloring
`c : P → Fin w` whose monochromatic fibers are chains. -/
theorem exists_chain_coloring_of_hasBoundedAntichainWidth {P : Type*} [PartialOrder P] {w : ℕ}
    (hw : HasBoundedAntichainWidth P w) :
    ∃ c : P → Fin w, ∀ ⦃a b : P⦄, c a = c b → a ≤ b ∨ b ≤ a := by
  classical
  -- Step 1: reduce to the nonempty case and define the closed incompatibility constraints.
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩
  have hw_pos : 0 < w := pos_of_hasBoundedAntichainWidth_of_nonempty hw
  let ι : Type _ := { p : P × P // ¬ (p.1 ≤ p.2 ∨ p.2 ≤ p.1) }
  let K : ι → Set (P → Fin w) := fun p ↦ { c : P → Fin w | c p.val.1 ≠ c p.val.2 }
  have hK_closed : ∀ p : ι, IsClosed (K p) := fun p ↦
    (isClosed_discrete { q : Fin w × Fin w | q.1 ≠ q.2 }).preimage
      (f := fun c : P → Fin w ↦ (c p.val.1, c p.val.2))
      ((continuous_apply p.val.1).prodMk (continuous_apply p.val.2))
  -- Step 2: verify the finite intersection property via finite Dilworth on touched vertices.
  have hK_fin : ∀ t : Finset ι, (⋂ p ∈ t, K p).Nonempty := fun t ↦ by
    let s : Finset P := t.biUnion fun p ↦ {p.val.1, p.val.2}
    obtain ⟨𝒞, hcard, hmem, -, hunion⟩ :=
      Finset.exists_chain_partition_of_forall_antichain_le s (fun A _ hA ↦ hw A hA)
    let e : { C : Finset P // C ∈ 𝒞 } ≃ Fin 𝒞.card :=
      (Fintype.equivFin _).trans (Fin.castOrderIso (Fintype.card_coe 𝒞)).toEquiv
    let chainOf (x : P) (hx : x ∈ s) : Finset P :=
      (Finset.mem_biUnion.mp (hunion.symm ▸ hx)).choose
    have chainOf_mem (x : P) (hx : x ∈ s) : chainOf x hx ∈ 𝒞 :=
      (Finset.mem_biUnion.mp (hunion.symm ▸ hx)).choose_spec.1
    have mem_chainOf (x : P) (hx : x ∈ s) : x ∈ chainOf x hx :=
      (Finset.mem_biUnion.mp (hunion.symm ▸ hx)).choose_spec.2
    let c₀ : P → Fin w := fun x ↦
      if hx : x ∈ s then Fin.castLE hcard (e ⟨chainOf x hx, chainOf_mem x hx⟩)
      else ⟨0, hw_pos⟩
    refine ⟨c₀, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    have ha_s : p.val.1 ∈ s := Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
    have hb_s : p.val.2 ∈ s := Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩
    have hne : p.val.1 ≠ p.val.2 := fun heq ↦ p.property (Or.inl heq.le)
    intro hceq
    simp only [c₀, dite_eq_left ha_s, dite_eq_left hb_s] at hceq
    have hC_eq : chainOf p.val.1 ha_s = chainOf p.val.2 hb_s :=
      congrArg Subtype.val (e.injective (Fin.castLE_injective hcard hceq))
    have hC_chain := (hmem _ (chainOf_mem p.val.1 ha_s)).2.2
    exact p.property (hC_chain (mem_chainOf p.val.1 ha_s) (hC_eq ▸ mem_chainOf p.val.2 hb_s) hne)
  -- Step 3: apply Tychonoff compactness to extract a global chain coloring.
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hK_closed hK_fin
  refine ⟨c, fun a b hcab ↦ ?_⟩
  by_contra hnot
  exact Set.mem_iInter.mp hc ⟨(a, b), hnot⟩ hcab

/-- **Infinite Dilworth duality (chain-coloring characterization)**: an arbitrary partial order
has antichain width at most `w` if and only if it admits a `Fin w`-valued chain coloring. -/
theorem hasBoundedAntichainWidth_iff_exists_chain_coloring {P : Type*} [PartialOrder P]
    (w : ℕ) :
    HasBoundedAntichainWidth P w ↔
      ∃ c : P → Fin w, ∀ ⦃a b : P⦄, c a = c b → a ≤ b ∨ b ≤ a :=
  ⟨exists_chain_coloring_of_hasBoundedAntichainWidth,
    fun ⟨_, hc⟩ ↦ hasBoundedAntichainWidth_of_chain_coloring hc⟩

/-- **Infinite Dilworth theorem (indexed chain-family form)**: if a partial order `P` satisfies
`Order.HasBoundedAntichainWidth P w`, then `P` is partitioned into `w` pairwise-disjoint
(possibly empty) chains `C : Fin w → Set P`. -/
theorem exists_chain_family_of_hasBoundedAntichainWidth {P : Type*} [PartialOrder P] {w : ℕ}
    (hw : HasBoundedAntichainWidth P w) :
    ∃ C : Fin w → Set P,
      (∀ i, IsChain (· ≤ ·) (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
        (⋃ i, C i) = Set.univ := by
  obtain ⟨c, hc⟩ := exists_chain_coloring_of_hasBoundedAntichainWidth hw
  refine ⟨fun i ↦ { x : P | c x = i }, fun i x hx y hy _ ↦ hc (hx.trans hy.symm),
    fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ hij (hxi.symm.trans hxj), ?_⟩
  exact Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨c x, rfl⟩

/-- **Infinite Dilworth duality (chain-family characterization)**: an arbitrary partial order has
antichain width at most `w` if and only if it is covered by `w` pairwise-disjoint chains. -/
theorem hasBoundedAntichainWidth_iff_exists_chain_family {P : Type*} [PartialOrder P]
    (w : ℕ) :
    HasBoundedAntichainWidth P w ↔
      ∃ C : Fin w → Set P,
        (∀ i, IsChain (· ≤ ·) (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
          (⋃ i, C i) = Set.univ :=
  ⟨exists_chain_family_of_hasBoundedAntichainWidth,
    fun ⟨_, hC, _, hcov⟩ ↦ hasBoundedAntichainWidth_of_chain_family hC hcov⟩

/-- **Infinite Dilworth theorem (nonempty set-partition form)**: if a partial order `P` satisfies
`Order.HasBoundedAntichainWidth P w`, then `P` admits a partition into a finite family `𝒞` of at
most `w` nonempty pairwise-disjoint chains. -/
theorem exists_chain_set_partition_of_hasBoundedAntichainWidth {P : Type*} [PartialOrder P]
    {w : ℕ} (hw : HasBoundedAntichainWidth P w) :
    ∃ 𝒞 : Finset (Set P), 𝒞.card ≤ w ∧
      (∀ S ∈ 𝒞, S.Nonempty ∧ IsChain (· ≤ ·) S) ∧
      (𝒞 : Set (Set P)).PairwiseDisjoint id ∧
      ⋃₀ (𝒞 : Set (Set P)) = Set.univ := by
  classical
  obtain ⟨C, hC, hdisj, hcov⟩ := exists_chain_family_of_hasBoundedAntichainWidth hw
  let I : Finset (Fin w) := Finset.univ.filter (fun i ↦ (C i).Nonempty)
  let 𝒞 : Finset (Set P) := I.image C
  refine ⟨𝒞, ?_, ?_, ?_, ?_⟩
  · calc
      𝒞.card ≤ I.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_filter_le _ _
      _ = w := Finset.card_fin w
  · intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨(Finset.mem_filter.mp hi).2, hC i⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hS₂
    exact hdisj fun hij ↦ hne (congrArg C hij)
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hxi⟩
    exact Set.mem_sUnion.mpr ⟨C i, Finset.mem_coe.mpr (Finset.mem_image_of_mem C hi), hxi⟩

end InfiniteDilworth

/-! ### Positive infinite witness and negative/sharpness witnesses -/

section Witnesses

/-- Positive infinite witness: the disjoint sum `ℤ ⊕ ℤ` admits a `2`-chain coloring. -/
theorem exists_chain_coloring_int_sum_int :
    ∃ c : ℤ ⊕ ℤ → Fin 2, ∀ ⦃a b : ℤ ⊕ ℤ⦄, c a = c b → a ≤ b ∨ b ≤ a := by
  refine ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), fun a b hab ↦ ?_⟩
  rcases a with x | x <;> rcases b with y | y
  · exact (le_total x y).imp Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr
  · simp at hab
  · simp at hab
  · exact (le_total x y).imp Sum.inr_le_inr_iff.mpr Sum.inr_le_inr_iff.mpr

/-- Positive infinite witness: `ℤ ⊕ ℤ` has bounded antichain width `2`. -/
theorem hasBoundedAntichainWidth_int_sum_int : HasBoundedAntichainWidth (ℤ ⊕ ℤ) 2 :=
  let ⟨_, hc⟩ := exists_chain_coloring_int_sum_int
  hasBoundedAntichainWidth_of_chain_coloring hc

/-- Positive infinite witness: `ℤ ⊕ ℤ` decomposes into `2` pairwise-disjoint chains. -/
theorem exists_chain_family_int_sum_int :
    ∃ C : Fin 2 → Set (ℤ ⊕ ℤ),
      (∀ i, IsChain (· ≤ ·) (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
        (⋃ i, C i) = Set.univ :=
  exists_chain_family_of_hasBoundedAntichainWidth hasBoundedAntichainWidth_int_sum_int

/-- Sharpness on `ℤ ⊕ ℤ`: the infinite partial order `ℤ ⊕ ℤ` does not have antichain width at
most `1`. -/
theorem not_hasBoundedAntichainWidth_int_sum_int_one :
    ¬ HasBoundedAntichainWidth (ℤ ⊕ ℤ) 1 := by
  intro hw
  let A : Finset (ℤ ⊕ ℤ) := {Sum.inl 0, Sum.inr 0}
  have hanti : IsAntichain (· ≤ ·) (A : Set (ℤ ⊕ ℤ)) := fun x hx y hy hne hle ↦ by
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · exact absurd hle (by simp)
    · exact absurd hle (by simp)
    · exact hne rfl
  have hle := hw A hanti
  have hcard : A.card = 2 := by decide
  omega

/-- Sharpness on `ℤ ⊕ ℤ`: `ℤ ⊕ ℤ` admits no `1`-chain coloring. -/
theorem not_exists_chain_coloring_int_sum_int_one :
    ¬ ∃ c : ℤ ⊕ ℤ → Fin 1, ∀ ⦃a b : ℤ ⊕ ℤ⦄, c a = c b → a ≤ b ∨ b ≤ a :=
  fun ⟨_, hc⟩ ↦ not_hasBoundedAntichainWidth_int_sum_int_one
    (hasBoundedAntichainWidth_of_chain_coloring hc)

/-- General sharpness obstruction: any partial order containing an injective antichain of
cardinality `w + 1` admits no `Fin w`-valued chain coloring. -/
theorem not_exists_chain_coloring_of_antichain_fin_succ {P : Type*} [LE P] {w : ℕ}
    {f : Fin (w + 1) → P} (hf : Function.Injective f)
    (hanti : IsAntichain (· ≤ ·) (Set.range f)) :
    ¬ ∃ c : P → Fin w, ∀ ⦃a b : P⦄, c a = c b → a ≤ b ∨ b ≤ a := by
  classical
  rintro ⟨c, hc⟩
  have hA : IsAntichain (· ≤ ·) ((Finset.univ.image f : Finset P) : Set P) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hanti
  have hle := card_le_of_chain_coloring hc hA
  rw [Finset.card_image_of_injective _ hf, Finset.card_fin] at hle
  omega

/-- Negative witness on `Bool × Bool`: `Bool × Bool` admits no `1`-chain coloring. -/
theorem not_exists_chain_coloring_bool_prod_one :
    ¬ ∃ c : Bool × Bool → Fin 1, ∀ ⦃a b : Bool × Bool⦄, c a = c b → a ≤ b ∨ b ≤ a :=
  fun ⟨_, hc⟩ ↦ not_hasBoundedAntichainWidth_bool_prod_one
    (hasBoundedAntichainWidth_of_chain_coloring hc)

/-- Negative infinite witness: `ℕ × ℕᵒᵈ` fails `Order.HasBoundedAntichainWidth` for every `w : ℕ`
(the anti-diagonal `k ↦ (k, toDual k)` is an infinite antichain). -/
theorem not_hasBoundedAntichainWidth_nat_prod_dual (w : ℕ) :
    ¬ HasBoundedAntichainWidth (ℕ × ℕᵒᵈ) w := by
  intro hw
  let f : Fin (w + 1) → ℕ × ℕᵒᵈ := fun i ↦ (i.val, OrderDual.toDual i.val)
  have hf : Function.Injective f := fun i j hij ↦
    Fin.ext (congrArg Prod.fst hij)
  have hanti :
      IsAntichain (· ≤ ·) ((Finset.univ.image f : Finset (ℕ × ℕᵒᵈ)) : Set (ℕ × ℕᵒᵈ)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
    rcases lt_or_gt_of_ne (fun hij ↦ hne (congrArg f (Fin.ext hij))) with hlt | hlt
    · exact absurd hle.2 (not_le_of_gt (OrderDual.toDual_lt_toDual.mpr hlt))
    · exact absurd hle.1 (not_le_of_gt hlt)
  have hle := hw (Finset.univ.image f) hanti
  rw [Finset.card_image_of_injective _ hf, Finset.card_fin] at hle
  omega

/-- Negative infinite witness: `ℕ × ℕᵒᵈ` admits no `Fin w`-chain coloring for any `w : ℕ`. -/
theorem not_exists_chain_coloring_nat_prod_dual (w : ℕ) :
    ¬ ∃ c : ℕ × ℕᵒᵈ → Fin w, ∀ ⦃a b : ℕ × ℕᵒᵈ⦄, c a = c b → a ≤ b ∨ b ≤ a :=
  fun ⟨_, hc⟩ ↦ not_hasBoundedAntichainWidth_nat_prod_dual w
    (hasBoundedAntichainWidth_of_chain_coloring hc)

end Witnesses

end Order
