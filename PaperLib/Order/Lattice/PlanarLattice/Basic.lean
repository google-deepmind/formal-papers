module

public import PaperLib.Order.Lattice.PlanarLattice.Defs
public import Mathlib.Order.Sublattice

import Mathlib.Data.Finset.Sort

/-!
# Maximal Chains, Side Decomposition, Kelly–Rival Sublattices, and Boundaries

Finite maximal chains, half-plane side decomposition, the Kelly–Rival sublattice theorem, and
left/right boundary chains on top of `PaperLib.Order.Lattice.PlanarLattice.Defs`:
- **Chains & curves**: `PaperLib.Order.exists_saturatedChain_of_le`,
  `PaperLib.Order.exists_isMaxChain_mem`, `PaperLib.Order.exists_isMaxChain_mem_two`,
  `PaperLib.Order.maxChainList`, `PaperLib.Order.mem_maxChainList_iff`,
  `PaperLib.Order.maxChainList_isChain_covBy`, `PaperLib.Order.maxChainX`,
  `PaperLib.Order.maxChainX_continuousOn`, `PaperLib.Order.maxChainX_mem`,
  `PaperLib.Order.mem_isMaxChain_iff_x_eq_maxChainX`, `PaperLib.Order.maxChainX_reflect`,
  `PaperLib.Order.maxChainX_dual`, `PaperLib.Order.exists_mem_inter_of_maxChainX_cross`.
- **Sides & dominance**: `PaperLib.Order.LeftOfChainStrict`, `PaperLib.Order.RightOfChainStrict`,
  `PaperLib.Order.LeftOfChain`, `PaperLib.Order.RightOfChain`,
  `PaperLib.Order.leftOfChain_trichotomy`, `PaperLib.Order.exists_mem_inter_of_le_of_side_cross`,
  `PaperLib.Order.covBy_of_covBy_leftOfChain`,
  `PaperLib.Order.isMaxChain_of_isMaxChain_leftOfChain`,
  `PaperLib.Order.maxChainX_le_iff_subset_leftOfChain`,
  `PaperLib.Order.maxChainX_le_iff_subset_rightOfChain`,
  `PaperLib.Order.exists_strict_side_of_ne_maxChain`.
- **Sublattices & boundaries**: `PaperLib.Order.leftOfChainSublattice`,
  `PaperLib.Order.rightOfChainSublattice`, `PaperLib.Order.IsLeftBoundary`,
  `PaperLib.Order.IsRightBoundary`, `PaperLib.Order.isLeftBoundary_unique`,
  `PaperLib.Order.exists_isLeftBoundary`, `PaperLib.Order.leftBoundary`,
  `PaperLib.Order.rightBoundary`, `PaperLib.Order.leftBoundary_maxChainX_le`,
  `PaperLib.Order.le_rightBoundary_maxChainX`,
  `PaperLib.Order.leftBoundary_fin2ProdPlanarDiagram`,
  `PaperLib.Order.rightBoundary_fin2ProdPlanarDiagram`.

## References

* G. Grätzer, *Atom-generated planar lattices*, arXiv:2104.13532 (2021) (source licensed under
  CC0 1.0).
-/

public section

namespace PaperLib.Order

/-! ### 1. Finite Saturated and Maximal Chains -/

section MaximalChains
/-- Every element of a preorder belongs to at least one maximal chain. -/
theorem exists_isMaxChain_mem {P : Type*} [Preorder P] (x : P) :
    ∃ C : Set P, IsMaxChain (· ≤ ·) C ∧ x ∈ C :=
  let ⟨C, hC, hx⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := x)).exists_maxChain; ⟨C, hC, hx rfl⟩

/-- Every comparable pair `u ≤ v` in a preorder belongs to a common maximal chain. -/
theorem exists_isMaxChain_mem_two {P : Type*} [Preorder P] {u v : P} (huv : u ≤ v) :
    ∃ C : Set P, IsMaxChain (· ≤ ·) C ∧ u ∈ C ∧ v ∈ C :=
  let ⟨C, hC, hsub⟩ := (IsChain.pair (r := (· ≤ ·)) huv).exists_maxChain
  ⟨C, hC, hsub (by simp), hsub (by simp)⟩

/-- Maximality of a chain is preserved under order duality `OrderDual.toDual`. -/
theorem isMaxChain_toDual_image {P : Type*} [LE P] {C : Set P} (hC : IsMaxChain (· ≤ ·) C) :
    IsMaxChain (· ≤ ·) (OrderDual.toDual '' C) := hC.symm.image ⟨OrderDual.toDual, Iff.rfl⟩

theorem isMaxChain_toDual_image_iff {P : Type*} [LE P] {C : Set P} :
    IsMaxChain (· ≤ ·) (OrderDual.toDual '' C) ↔ IsMaxChain (· ≤ ·) C := by
  refine ⟨fun h ↦ ?_, isMaxChain_toDual_image⟩
  let e : (fun x y : P ↦ y ≤ x) ≃r (fun x y : Pᵒᵈ ↦ x ≤ y) := ⟨OrderDual.toDual, Iff.rfl⟩
  have heq : OrderDual.ofDual '' (OrderDual.toDual '' C) = C := by ext x; simp
  exact heq ▸ (h.image e.symm).symm

private lemma exists_mem_btwn_of_notMem_isMaxChain {P : Type*} [PartialOrder P]
    {C : Set P} (hC : IsMaxChain (· ≤ ·) C) {z₁ z₂ w : P}
    (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C) (h₁ : z₁ < w) (h₂ : w < z₂) (hw : w ∉ C) :
    ∃ z ∈ C, z₁ < z ∧ z < z₂ := by
  by_contra hno; push Not at hno
  have hchain : IsChain (· ≤ ·) (insert w C) := hC.isChain.insert fun c hc _ ↦
    (hC.isChain.total hc hz₁).elim (fun hcz₁ ↦ Or.inr (hcz₁.trans h₁.le)) fun hz₁c ↦
      (eq_or_lt_of_le hz₁c).elim (fun e ↦ Or.inr (e ▸ h₁.le)) fun hlt ↦
        Or.inl (h₂.le.trans ((hC.isChain.not_lt hc hz₂).mp fun hc2 ↦ hno c hc hlt hc2))
  exact hw ((hC.2 hchain (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _)
end MaximalChains

section FiniteChains
variable {P : Type*} [PartialOrder P] [Finite P]
/-- Every comparable pair `u ≤ v` in a finite partial order is connected by a nonempty saturated
covering chain starting at `u` and ending at `v`. -/
theorem exists_saturatedChain_of_le {u v : P} (huv : u ≤ v) :
    ∃ (l : List P) (hne : l ≠ []), l.IsChain (· ⋖ ·) ∧ l.head hne = u ∧ l.getLast hne = v := by
  obtain ⟨a, ha0, n, han, hcov⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le huv
  let l : List P := List.ofFn (fun i : Fin (n + 1) ↦ a i.val)
  have hne : l ≠ [] := fun h ↦ by simpa [l] using congrArg List.length h
  refine ⟨l, hne, (List.isChain_iff_getElem).mpr fun i hi ↦ ?_, ?_, ?_⟩
  · simp only [l, List.length_ofFn, List.getElem_ofFn] at hi ⊢; exact hcov i (by omega)
  · rw [List.head_eq_getElem]; simp only [l, List.getElem_ofFn]; exact ha0
  · rw [List.getLast_eq_getElem]; simp only [l, List.length_ofFn, List.getElem_ofFn,
      Nat.add_sub_cancel]; exact han

/-- Canonical sorted list of elements of a maximal chain `C` in a finite partial order `P`. -/
noncomputable def maxChainList (C : Set P) (hC : IsMaxChain (· ≤ ·) C) : List P :=
  (@Finset.sort C (@Finset.univ C (Fintype.ofFinite C)) (· ≤ ·) (Classical.decRel _)
    inferInstance inferInstance ⟨fun a b ↦ hC.isChain.total a.property b.property⟩).map Subtype.val

@[simp, grind =] theorem mem_maxChainList_iff (C : Set P) (hC : IsMaxChain (· ≤ ·) C) {a : P} :
    a ∈ maxChainList C hC ↔ a ∈ C := by
  unfold maxChainList; rw [List.mem_map]
  refine ⟨fun ⟨⟨_, hx⟩, _, h⟩ ↦ h ▸ hx, fun ha ↦ ⟨⟨a, ha⟩, ?_, rfl⟩⟩
  exact (@Finset.mem_sort C (@Finset.univ C (Fintype.ofFinite C)) (· ≤ ·) (Classical.decRel _)
    inferInstance inferInstance ⟨fun a b ↦ hC.isChain.total a.property b.property⟩ ⟨a, ha⟩).mpr
    (@Finset.mem_univ C (Fintype.ofFinite C) ⟨a, ha⟩)

/-- `PaperLib.Order.maxChainList C hC` is strictly increasing. -/
theorem maxChainList_sortedLT (C : Set P) (hC : IsMaxChain (· ≤ ·) C) :
    (maxChainList C hC).SortedLT := by
  unfold maxChainList
  have hle : ((@Finset.sort C (@Finset.univ C (Fintype.ofFinite C)) (· ≤ ·) (Classical.decRel _)
      inferInstance inferInstance ⟨fun a b ↦ hC.isChain.total a.property b.property⟩).map
      Subtype.val).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    exact @Finset.pairwise_sort C (@Finset.univ C (Fintype.ofFinite C)) (· ≤ ·)
      (Classical.decRel _) inferInstance inferInstance ⟨fun a b ↦ hC.isChain.total a.property
          b.property⟩
  exact hle.sortedLT_of_nodup <| (@Finset.sort_nodup C (@Finset.univ C (Fintype.ofFinite C))
    (· ≤ ·) (Classical.decRel _) inferInstance inferInstance
    ⟨fun a b ↦ hC.isChain.total a.property b.property⟩).map Subtype.coe_injective

/-- `PaperLib.Order.maxChainList C hC` is a saturated covering chain `(· ⋖ ·)` by maximality of `C`.
-/
theorem maxChainList_isChain_covBy (C : Set P) (hC : IsMaxChain (· ≤ ·) C) :
    (maxChainList C hC).IsChain (· ⋖ ·) := by
  rw [List.isChain_iff_getElem]; intro i hi
  have hs := (maxChainList_sortedLT C hC).pairwise
  refine ⟨List.pairwise_iff_getElem.mp hs i (i + 1) (by omega) hi (by omega), fun w h₁ h₂ ↦ ?_⟩
  have not_span : ∀ {z : P}, z ∈ C → (maxChainList C hC)[i] < z →
      z < (maxChainList C hC)[i + 1] → False := fun {z} hz hzl hzr ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_maxChainList_iff C hC).mpr hz)
    rcases Nat.lt_trichotomy j i with hji | rfl | hij
    · exact hzl.not_ge (List.pairwise_iff_getElem.mp hs j i (by omega) (by omega) hji).le
    · exact lt_irrefl _ hzl
    · exact (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij)).elim
        (fun e ↦ by subst e; exact lt_irrefl _ hzr) fun hi1j ↦
          hzr.not_ge (List.pairwise_iff_getElem.mp hs (i + 1) j hi hj hi1j).le
  have hz₁ : (maxChainList C hC)[i] ∈ C := (mem_maxChainList_iff C hC).mp (List.getElem_mem _)
  have hz₂ : (maxChainList C hC)[i + 1] ∈ C := (mem_maxChainList_iff C hC).mp (List.getElem_mem _)
  exact (Classical.em (w ∈ C)).elim (fun hw ↦ not_span hw h₁ h₂) fun hw ↦
    let ⟨_, hz, hz1, hz2⟩ := exists_mem_btwn_of_notMem_isMaxChain hC hz₁ hz₂ h₁ h₂ hw
    not_span hz hz1 hz2

theorem maxChainList_ne_nil [Nonempty P] (C : Set P) (hC : IsMaxChain (· ≤ ·) C) :
    maxChainList C hC ≠ [] := fun h ↦ by
  obtain ⟨x, hx⟩ := hC.nonempty_iff.mp ‹Nonempty P›
  have hmem := (mem_maxChainList_iff C hC).mpr hx; rw [h] at hmem; exact List.not_mem_nil hmem

@[simp, grind =] theorem maxChainList_head [BoundedOrder P] (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) : (maxChainList C hC).head (maxChainList_ne_nil C hC) = ⊥ := by
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ((mem_maxChainList_iff C hC).mpr hC.bot_mem)
  refine le_bot_iff.mp ?_; rw [List.head_eq_getElem (maxChainList_ne_nil C hC), ← hj_eq]
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (maxChainList_sortedLT C hC).pairwise 0 j (by omega) hj
      hp).le

@[simp, grind =] theorem maxChainList_getLast [BoundedOrder P] (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) : (maxChainList C hC).getLast (maxChainList_ne_nil C hC) = ⊤ := by
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ((mem_maxChainList_iff C hC).mpr hC.top_mem)
  refine top_le_iff.mp ?_; rw [List.getLast_eq_getElem (maxChainList_ne_nil C hC), ← hj_eq]
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with hjeq | hlt
  · simp [hjeq]
  · exact (List.pairwise_iff_getElem.mp (maxChainList_sortedLT C hC).pairwise j
      ((maxChainList C hC).length - 1) hj (by omega) hlt).le

/-- Canonical list of `OrderDual.toDual '' C` equals the dualized reverse of `maxChainList`. -/
theorem maxChainList_toDual {C : Set P} (hC : IsMaxChain (· ≤ ·) C)
    (hC' : IsMaxChain (· ≤ ·) (OrderDual.toDual '' C)) :
    maxChainList (OrderDual.toDual '' C) hC' =
      (maxChainList C hC).reverse.map OrderDual.toDual := by
  refine (maxChainList_sortedLT (OrderDual.toDual '' C) hC').eq_of_mem_iff ?_ fun x ↦ ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map, List.pairwise_reverse]
    exact (maxChainList_sortedLT C hC).pairwise.imp fun {_ _} h ↦ OrderDual.toDual_lt_toDual.mpr h
  · rw [mem_maxChainList_iff, List.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, List.mem_reverse.mpr ((mem_maxChainList_iff C hC).mpr ha), h⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a, (mem_maxChainList_iff C hC).mp (List.mem_reverse.mp ha), h⟩⟩
end FiniteChains

/-! ### 2. Maximal-Chain Curves `maxChainX` -/

section ChainXHelpers
variable {P : Type*} [PartialOrder P]
private lemma chainX_eq_edgeX_of_infix_basic (D : PlanarOrderDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) {u v : P} (huv : u ⋖ v),
      [u, v] <:+: l → ∀ s ∈ Set.Icc (D.y u) (D.y v), chainX D l hl s = D.edgeX huv s
  | [], _, _, _, _, ⟨_, _, hs⟩, _, _ => by simp at hs
  | [_], _, _, _, _, ⟨_, _, hs⟩, _, _ => by have := congrArg List.length hs; simp at this; omega
  | [_, _], _, _, _, _, ⟨s₁, _, hs⟩, _, _ => by
    have := congrArg List.length hs; simp at this
    have hs₁ : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega); subst hs₁; rw [List.nil_append]
      at hs; obtain ⟨rfl, h⟩ := List.cons.inj hs; obtain ⟨rfl, _⟩ := List.cons.inj h; rfl
  | a :: b :: c :: rest, hl, u, v, huv, hinf, s, hs_mem => by
    have hcons := List.isChain_cons_cons.mp hl
    rcases eq_or_ne a u with rfl | hau
    · have hv : v = b := by
        obtain ⟨s₁, _, hs⟩ := hinf; cases s₁ with
        | nil => rw [List.nil_append] at hs; exact (List.cons.inj (List.cons.inj hs).2).1
        | cons _ _ =>
          exfalso; rw [List.cons_append] at hs
          exact absurd (by rw [← (List.cons.inj hs).2]; simp : a ∈ b :: c :: rest)
            fun hm ↦ lt_irrefl a ((hl.imp fun _ _ h ↦ CovBy.lt h).rel_cons hm)
      subst hv; exact ite_eq_left hs_mem.2
    · have hinf_tail : [u, v] <:+: b :: c :: rest := by
        obtain ⟨s₁, s₂, hs⟩ := hinf; cases s₁ with
        | nil => rw [List.nil_append] at hs; exact (hau (List.cons.inj hs).1.symm).elim
        | cons _ xs => rw [List.cons_append] at hs; exact ⟨xs, s₂, (List.cons.inj hs).2⟩
      have hbu : b ≤ u := (List.mem_cons.mp (hinf_tail.subset (List.mem_cons_self ..))).elim
        (fun h ↦ h ▸ le_rfl) fun hu' ↦ ((hcons.2.imp fun _ _ h ↦ CovBy.lt h).rel_cons hu').le
      rcases ((D.y_le_y hbu).trans hs_mem.1).eq_or_lt with hbeq | hblt
      · have hbu_eq : b = u := hbu.eq_or_lt.resolve_right fun hlt ↦
          (D.y_lt_y hlt).ne (le_antisymm (D.y_le_y hbu) (hs_mem.1.trans hbeq.symm.le))
        subst hbu_eq; subst hbeq; rw [show chainX D (a :: b :: c :: rest) hl (D.y b) =
          D.edgeX hcons.1 (D.y b) from ite_eq_left le_rfl, D.edgeX_right hcons.1, D.edgeX_left huv]
      · change (if s ≤ D.y b then D.edgeX hcons.1 s else chainX D (b :: c :: rest) hcons.2 s) = _
        rw [ite_eq_right hblt.not_ge]; exact chainX_eq_edgeX_of_infix_basic D hcons.2 huv hinf_tail
          s hs_mem

private lemma infix_pair_of_pairwise_lt_of_covBy :
    ∀ {l : List P}, l.Pairwise (· < ·) → ∀ {u v : P}, u ∈ l → v ∈ l → u ⋖ v → [u, v] <:+: l
  | [], _, _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | a :: t, hpw, u, v, hu, hv, huv => by
    rcases List.mem_cons.mp hu with rfl | hut
    · have hvt : v ∈ t := (List.mem_cons.mp hv).resolve_left huv.ne'
      cases t with
      | nil => exact (List.not_mem_nil hvt).elim
      | cons b t' =>
        have hab : u < b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hbv : b ≤ v := (List.mem_cons.mp hvt).elim (fun h ↦ h ▸ le_rfl)
          fun hvt' ↦ ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 v hvt').le
        obtain rfl : b = v := (huv.eq_or_eq hab.le hbv).resolve_left hab.ne'
        exact ⟨[], t', rfl⟩
    · exact (infix_pair_of_pairwise_lt_of_covBy (List.pairwise_cons.mp hpw).2 hut
        ((List.mem_cons.mp hv).resolve_left fun hva ↦
          ((List.pairwise_cons.mp hpw).1 u hut).not_ge (hva ▸ huv.le)) huv).trans
        ⟨[a], [], by simp⟩
end ChainXHelpers

section MaxChainX
variable {P : Type*} [PartialOrder P] [Finite P]
/-- Piecewise x-coordinate profile `PaperLib.Order.chainX` along `PaperLib.Order.maxChainList C hC`.
-/
@[expose]
noncomputable def maxChainX (D : PlanarOrderDiagram P) (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) : ℝ → ℝ :=
  chainX D (maxChainList C hC) (maxChainList_isChain_covBy C hC)

theorem maxChainX_def (D : PlanarOrderDiagram P) (C : Set P) (hC : IsMaxChain (· ≤ ·) C) (t : ℝ) :
    maxChainX D C hC t = chainX D (maxChainList C hC) (maxChainList_isChain_covBy C hC) t := rfl

/-- `PaperLib.Order.maxChainX D C hC` is continuous on `[D.y ⊥, D.y ⊤]`. -/
theorem maxChainX_continuousOn [BoundedOrder P] (D : PlanarOrderDiagram P) (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) : ContinuousOn (maxChainX D C hC) (Set.Icc (D.y ⊥) (D.y ⊤)) := by
  simpa [maxChainX, maxChainList_head, maxChainList_getLast] using continuousOn_chainX D
    (maxChainList C hC) (maxChainList_isChain_covBy C hC) (maxChainList_ne_nil C hC)

/-- Evaluating `PaperLib.Order.maxChainX D C hC` at `D.y a` for `a ∈ C` yields `D.x a`. -/
theorem maxChainX_mem (D : PlanarOrderDiagram P) {C : Set P} (hC : IsMaxChain (· ≤ ·) C)
    {a : P} (ha : a ∈ C) : maxChainX D C hC (D.y a) = D.x a :=
  chainX_mem D (maxChainList_isChain_covBy C hC) ((mem_maxChainList_iff C hC).mpr ha)

@[simp, grind =] theorem maxChainX_bot [BoundedOrder P] (D : PlanarOrderDiagram P) (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) : maxChainX D C hC (D.y ⊥) = D.x ⊥ := maxChainX_mem D hC hC.bot_mem

@[simp, grind =] theorem maxChainX_top [BoundedOrder P] (D : PlanarOrderDiagram P) (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) : maxChainX D C hC (D.y ⊤) = D.x ⊤ := maxChainX_mem D hC hC.top_mem

/-- Vertex membership in a maximal chain `C` is equivalent to lying on `PaperLib.Order.maxChainX`.
-/
theorem mem_isMaxChain_iff_x_eq_maxChainX [BoundedOrder P] (D : PlanarOrderDiagram P)
    {C : Set P} (hC : IsMaxChain (· ≤ ·) C) {a : P} :
    a ∈ C ↔ D.x a = maxChainX D C hC (D.y a) := by
  refine ⟨fun ha ↦ (maxChainX_mem D hC ha).symm, fun hx ↦ ?_⟩
  rw [← mem_maxChainList_iff C hC]
  exact mem_of_x_eq_chainX D (maxChainList_isChain_covBy C hC) (maxChainList_ne_nil C hC)
    (by rw [maxChainList_head]; exact D.y_le_y bot_le)
    (by rw [maxChainList_getLast]; exact D.y_le_y le_top) hx

@[simp, grind =] theorem maxChainX_reflect (D : PlanarOrderDiagram P) (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) (t : ℝ) : maxChainX D.reflect C hC t = -maxChainX D C hC t :=
  chainX_reflect D (maxChainList C hC) (maxChainList_isChain_covBy C hC) t

/-- Order-dual inversion evaluates `PaperLib.Order.maxChainX` at `-t`. -/
theorem maxChainX_dual (D : PlanarOrderDiagram P) {C : Set P} (hC : IsMaxChain (· ≤ ·) C)
    (hC' : IsMaxChain (· ≤ ·) (OrderDual.toDual '' C)) (t : ℝ) :
    maxChainX D.dual (OrderDual.toDual '' C) hC' t = maxChainX D C hC (-t) := by
  have hrev : ((maxChainList C hC).reverse.map OrderDual.toDual).IsChain (· ⋖ ·) := by
    rw [List.isChain_map, List.isChain_reverse]; simpa using maxChainList_isChain_covBy C hC
  have hc : ∀ {l₁ l₂ : List Pᵒᵈ} (_ : l₁ = l₂) (hl₁ : l₁.IsChain (· ⋖ ·))
      (hl₂ : l₂.IsChain (· ⋖ ·)), chainX D.dual l₁ hl₁ t = chainX D.dual l₂ hl₂ t := by
    rintro _ _ rfl _ _; rfl
  rw [maxChainX_def, hc (maxChainList_toDual hC hC') (maxChainList_isChain_covBy _ hC') hrev]
  exact chainX_dual D (maxChainList_isChain_covBy C hC) hrev t

/-- **Maximal-Chain Crossing Theorem**: crossing of two maximal chains across `t₁ < t₂` inside
`[D.y ⊥, D.y ⊤]` yields a common vertex `c ∈ C₁ ∩ C₂` with `t₁ < D.y c < t₂`. -/
theorem exists_mem_inter_of_maxChainX_cross [BoundedOrder P] (D : PlanarOrderDiagram P)
    {C₁ C₂ : Set P} (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ < t₂) (ht₁ : t₁ ∈ Set.Icc (D.y ⊥) (D.y ⊤)) (ht₂ : t₂ ∈ Set.Icc (D.y ⊥) (D.y ⊤))
    (hc₁ : maxChainX D C₁ h₁ t₁ < maxChainX D C₂ h₂ t₁)
    (hc₂ : maxChainX D C₂ h₂ t₂ < maxChainX D C₁ h₁ t₂) :
    ∃ c ∈ C₁, c ∈ C₂ ∧ t₁ < D.y c ∧ D.y c < t₂ := by
  have hs : ∀ (C : Set P) (hC : IsMaxChain (· ≤ ·) C) {s : ℝ}, s ∈ Set.Icc (D.y ⊥) (D.y ⊤) →
      s ∈ Set.Icc (D.y ((maxChainList C hC).head (maxChainList_ne_nil C hC)))
        (D.y ((maxChainList C hC).getLast (maxChainList_ne_nil C hC))) :=
    fun _ _ _ h ↦ by rwa [maxChainList_head, maxChainList_getLast]
  obtain ⟨c, h1, h2, hlo, hhi⟩ := exists_mem_inter_of_chainX_cross D
    (maxChainList_isChain_covBy C₁ h₁) (maxChainList_isChain_covBy C₂ h₂)
    (maxChainList_ne_nil C₁ h₁) (maxChainList_ne_nil C₂ h₂) ht₁₂
    (hs C₁ h₁ ht₁) (hs C₁ h₁ ht₂) (hs C₂ h₂ ht₁) (hs C₂ h₂ ht₂) hc₁ hc₂
  exact ⟨c, (mem_maxChainList_iff C₁ h₁).mp h1, (mem_maxChainList_iff C₂ h₂).mp h2, hlo, hhi⟩
end MaxChainX
/-! ### 3. Side Decomposition and Covering Dominance -/
section SideDecomposition
variable {P : Type*} [PartialOrder P] [Finite P]
section SidePreds
variable (D : PlanarOrderDiagram P) (C : Set P) (hC : IsMaxChain (· ≤ ·) C)
/-- Strict left side of a maximal chain `C`: `D.x z < maxChainX D C hC (D.y z)`. -/
@[expose]
def LeftOfChainStrict (z : P) : Prop := D.x z < maxChainX D C hC (D.y z)

/-- Strict right side of a maximal chain `C`: `maxChainX D C hC (D.y z) < D.x z`. -/
@[expose]
def RightOfChainStrict (z : P) : Prop := maxChainX D C hC (D.y z) < D.x z

/-- Weak left side of a maximal chain `C`: `D.x z ≤ maxChainX D C hC (D.y z)`. -/
@[expose]
def LeftOfChain (z : P) : Prop := D.x z ≤ maxChainX D C hC (D.y z)

/-- Weak right side of a maximal chain `C`: `maxChainX D C hC (D.y z) ≤ D.x z`. -/
@[expose]
def RightOfChain (z : P) : Prop := maxChainX D C hC (D.y z) ≤ D.x z

theorem leftOfChainStrict_def (z : P) :
    LeftOfChainStrict D C hC z = (D.x z < maxChainX D C hC (D.y z)) := rfl

@[simp, grind =] theorem leftOfChainStrict_iff (z : P) :
    LeftOfChainStrict D C hC z ↔ D.x z < maxChainX D C hC (D.y z) := Iff.rfl

theorem rightOfChainStrict_def (z : P) :
    RightOfChainStrict D C hC z = (maxChainX D C hC (D.y z) < D.x z) := rfl

@[simp, grind =] theorem rightOfChainStrict_iff (z : P) :
    RightOfChainStrict D C hC z ↔ maxChainX D C hC (D.y z) < D.x z := Iff.rfl

theorem leftOfChain_def (z : P) :
    LeftOfChain D C hC z = (D.x z ≤ maxChainX D C hC (D.y z)) := rfl

@[simp, grind =] theorem leftOfChain_iff (z : P) :
    LeftOfChain D C hC z ↔ D.x z ≤ maxChainX D C hC (D.y z) := Iff.rfl

theorem rightOfChain_def (z : P) :
    RightOfChain D C hC z = (maxChainX D C hC (D.y z) ≤ D.x z) := rfl

@[simp, grind =] theorem rightOfChain_iff (z : P) :
    RightOfChain D C hC z ↔ maxChainX D C hC (D.y z) ≤ D.x z := Iff.rfl

theorem leftOfChain_or_rightOfChain (z : P) : LeftOfChain D C hC z ∨ RightOfChain D C hC z :=
  le_total (D.x z) (maxChainX D C hC (D.y z))

/-- The strict left and strict right sides of a maximal chain are disjoint. -/
theorem not_leftOfChainStrict_and_rightOfChainStrict (z : P) :
    ¬ (LeftOfChainStrict D C hC z ∧ RightOfChainStrict D C hC z) := fun ⟨h1, h2⟩ ↦ lt_asymm h1 h2

theorem not_leftOfChain_iff (z : P) : ¬ LeftOfChain D C hC z ↔ RightOfChainStrict D C hC z := not_le

theorem not_rightOfChain_iff (z : P) :
    ¬ RightOfChain D C hC z ↔ LeftOfChainStrict D C hC z := not_le

@[grind =] theorem leftOfChainStrict_reflect_iff (z : P) :
    LeftOfChainStrict D.reflect C hC z ↔ RightOfChainStrict D C hC z := by simp [neg_lt_neg_iff]

@[grind =] theorem rightOfChainStrict_reflect_iff (z : P) :
    RightOfChainStrict D.reflect C hC z ↔ LeftOfChainStrict D C hC z := by simp [neg_lt_neg_iff]

@[grind =] theorem leftOfChain_reflect_iff (z : P) :
    LeftOfChain D.reflect C hC z ↔ RightOfChain D C hC z := by simp [neg_le_neg_iff]

@[grind =] theorem rightOfChain_reflect_iff (z : P) :
    RightOfChain D.reflect C hC z ↔ LeftOfChain D C hC z := by simp [neg_le_neg_iff]
end SidePreds
section SideDot
variable {D : PlanarOrderDiagram P} {C : Set P} {hC : IsMaxChain (· ≤ ·) C} {z : P}
theorem LeftOfChainStrict.leftOfChain (h : LeftOfChainStrict D C hC z) : LeftOfChain D C hC z :=
  le_of_lt h

theorem RightOfChainStrict.rightOfChain (h : RightOfChainStrict D C hC z) : RightOfChain D C hC z :=
  le_of_lt h

theorem LeftOfChainStrict.not_mem (h : LeftOfChainStrict D C hC z) : z ∉ C :=
  fun hz ↦ h.ne (maxChainX_mem D hC hz).symm

theorem RightOfChainStrict.not_mem (h : RightOfChainStrict D C hC z) : z ∉ C :=
  fun hz ↦ h.ne (maxChainX_mem D hC hz)

theorem LeftOfChain.of_mem (hz : z ∈ C) : LeftOfChain D C hC z := (maxChainX_mem D hC hz).symm.le

theorem RightOfChain.of_mem (hz : z ∈ C) : RightOfChain D C hC z := (maxChainX_mem D hC hz).le
end SideDot
section SideDual
variable (D : PlanarOrderDiagram P) {C : Set P}
  (hC : IsMaxChain (· ≤ ·) C) (hC' : IsMaxChain (· ≤ ·) (OrderDual.toDual '' C)) (z : Pᵒᵈ)
theorem leftOfChainStrict_dual_iff : LeftOfChainStrict D.dual (OrderDual.toDual '' C) hC' z ↔
    LeftOfChainStrict D C hC (OrderDual.ofDual z) := by simp [maxChainX_dual D hC hC']

theorem rightOfChainStrict_dual_iff : RightOfChainStrict D.dual (OrderDual.toDual '' C) hC' z ↔
    RightOfChainStrict D C hC (OrderDual.ofDual z) := by simp [maxChainX_dual D hC hC']

theorem leftOfChain_dual_iff : LeftOfChain D.dual (OrderDual.toDual '' C) hC' z ↔
    LeftOfChain D C hC (OrderDual.ofDual z) := by simp [maxChainX_dual D hC hC']

theorem rightOfChain_dual_iff : RightOfChain D.dual (OrderDual.toDual '' C) hC' z ↔
    RightOfChain D C hC (OrderDual.ofDual z) := by simp [maxChainX_dual D hC hC']
end SideDual
section BoundedSide
variable [BoundedOrder P]
section BoundedSideBasic
variable (D : PlanarOrderDiagram P) (C : Set P) (hC : IsMaxChain (· ≤ ·) C) (z : P)
theorem leftOfChain_iff_mem_or_strict :
    LeftOfChain D C hC z ↔ z ∈ C ∨ LeftOfChainStrict D C hC z := by
  rw [leftOfChain_iff, le_iff_eq_or_lt, mem_isMaxChain_iff_x_eq_maxChainX D hC,
    leftOfChainStrict_iff, or_comm]

theorem rightOfChain_iff_mem_or_strict :
    RightOfChain D C hC z ↔ z ∈ C ∨ RightOfChainStrict D C hC z := by
  rw [rightOfChain_iff, le_iff_eq_or_lt, eq_comm, mem_isMaxChain_iff_x_eq_maxChainX D hC,
    rightOfChainStrict_iff, or_comm]

theorem leftOfChain_and_rightOfChain_iff_mem :
    LeftOfChain D C hC z ∧ RightOfChain D C hC z ↔ z ∈ C := by
  rw [leftOfChain_iff, rightOfChain_iff, ← le_antisymm_iff, mem_isMaxChain_iff_x_eq_maxChainX D hC]

/-- **Side-decomposition trichotomy**: every vertex lies strictly left of `C`, on `C`, or strictly
right of `C`. -/
theorem leftOfChain_trichotomy :
    LeftOfChainStrict D C hC z ∨ z ∈ C ∨ RightOfChainStrict D C hC z :=
  (lt_trichotomy (D.x z) (maxChainX D C hC (D.y z))).elim (fun h ↦ Or.inl h) fun h ↦ h.elim
    (fun h ↦ Or.inr (Or.inl ((mem_isMaxChain_iff_x_eq_maxChainX D hC).mpr h)))
    fun h ↦ Or.inr (Or.inr h)
end BoundedSideBasic
private lemma exists_mem_inter_of_le_of_left_right (D : PlanarOrderDiagram P)
    {C : Set P} (hC : IsMaxChain (· ≤ ·) C) {u v : P} (huv : u ≤ v)
    (hu : LeftOfChain D C hC u) (hv : RightOfChain D C hC v) :
    ∃ c ∈ C, u ≤ c ∧ c ≤ v ∧ (u ∉ C → u < c) ∧ (v ∉ C → c < v) := by
  by_cases huC : u ∈ C
  · exact ⟨u, huC, le_rfl, huv, fun h ↦ absurd huC h,
      fun h ↦ lt_of_le_of_ne huv fun e ↦ h (e ▸ huC)⟩
  · by_cases hvC : v ∈ C
    · exact ⟨v, hvC, huv, le_rfl, fun _ ↦ lt_of_le_of_ne huv fun e ↦ huC (e ▸ hvC),
        fun h ↦ absurd hvC h⟩
    · have hu_lt := ((leftOfChain_iff_mem_or_strict D C hC u).mp hu).resolve_left huC
      have hv_gt := ((rightOfChain_iff_mem_or_strict D C hC v).mp hv).resolve_left hvC
      obtain ⟨l, hne, hl, hhead, hlast⟩ := exists_saturatedChain_of_le huv
      have hy_C : ∀ x : P, D.y x ∈ Set.Icc
          (D.y ((maxChainList C hC).head (maxChainList_ne_nil C hC)))
          (D.y ((maxChainList C hC).getLast (maxChainList_ne_nil C hC))) := fun x ↦ by
        rw [maxChainList_head, maxChainList_getLast]; exact ⟨D.y_le_y bot_le, D.y_le_y le_top⟩
      obtain ⟨c, hcl, hcC, _, _⟩ := exists_mem_inter_of_chainX_cross D hl
        (maxChainList_isChain_covBy C hC) hne (maxChainList_ne_nil C hC)
        (D.y_lt_y (lt_of_le_of_ne huv fun h ↦
          (not_leftOfChainStrict_and_rightOfChainStrict D C hC u) ⟨hu_lt, h ▸ hv_gt⟩))
        (by rw [hhead, hlast]; exact ⟨le_rfl, D.y_le_y huv⟩)
        (by rw [hhead, hlast]; exact ⟨D.y_le_y huv, le_rfl⟩) (hy_C u) (hy_C v)
        (by rw [chainX_mem D hl (hhead ▸ List.head_mem hne)]; exact hu_lt)
        (by rw [chainX_mem D hl (hlast ▸ List.getLast_mem hne)]; exact hv_gt)
      have hcC' : c ∈ C := (mem_maxChainList_iff C hC).mp hcC
      have huc : u < c := lt_of_le_of_ne (by
        cases l with | nil => exact absurd rfl hne | cons x _ =>
          have hxu : x = u := hhead
          exact (List.mem_cons.mp hcl).elim (fun h ↦ (h ▸ hxu).symm.le)
            fun hxs ↦ hxu ▸ ((hl.imp fun _ _ h ↦ CovBy.lt h).rel_cons hxs).le)
        fun h ↦ huC (h ▸ hcC')
      have hcv : c < v := lt_of_le_of_ne (hlast ▸
        (hl.imp fun _ _ h ↦ CovBy.le h).backwards_induction (· ≤ l.getLast hne) l
          (fun _ _ hxy hy ↦ hxy.trans hy) (fun _ ↦ le_rfl) c hcl) fun h ↦ hvC (h ▸ hcC')
      exact ⟨c, hcC', huc.le, hcv.le, fun _ ↦ huc, fun _ ↦ hcv⟩

/-- If `u ≤ v` and `u` and `v` lie on opposite sides of a maximal chain `C`, then there exists
`c ∈ C` with `u ≤ c ≤ v`, strictly `<` whenever the corresponding endpoint is outside `C`. -/
theorem exists_mem_inter_of_le_of_side_cross (D : PlanarOrderDiagram P) {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) {u v : P} (huv : u ≤ v)
    (hcross : (LeftOfChain D C hC u ∧ RightOfChain D C hC v) ∨
      (RightOfChain D C hC u ∧ LeftOfChain D C hC v)) :
    ∃ c ∈ C, u ≤ c ∧ c ≤ v ∧ (u ∉ C → u < c) ∧ (v ∉ C → c < v) :=
  hcross.elim (fun ⟨hu, hv⟩ ↦ exists_mem_inter_of_le_of_left_right D hC huv hu hv)
    fun ⟨hu, hv⟩ ↦ exists_mem_inter_of_le_of_left_right D.reflect hC huv
      ((leftOfChain_reflect_iff D C hC u).mpr hu) ((rightOfChain_reflect_iff D C hC v).mpr hv)

/-- Every covering pair in `{z : P // LeftOfChain D C hC z}` is a covering pair in `P`. -/
theorem covBy_of_covBy_leftOfChain (D : PlanarOrderDiagram P) {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) {u v : {z : P // LeftOfChain D C hC z}} (huv : u ⋖ v) :
    (u : P) ⋖ (v : P) := by
  refine ⟨Subtype.coe_lt_coe.mpr huv.lt, fun w h₁ h₂ ↦ ?_⟩
  by_cases hw : LeftOfChain D C hC w
  · exact huv.2 (Subtype.coe_lt_coe.mp h₁) (Subtype.coe_lt_coe.mp h₂) (c := ⟨w, hw⟩)
  · have hwR := (not_leftOfChain_iff D C hC w).mp hw
    obtain ⟨z₁, hz₁, huz₁, _, _, hw₁⟩ :=
      exists_mem_inter_of_le_of_side_cross D hC h₁.le (Or.inl ⟨u.property, hwR.rightOfChain⟩)
    obtain ⟨z₂, hz₂, _, hz₂v, hw₂, _⟩ :=
      exists_mem_inter_of_le_of_side_cross D hC h₂.le (Or.inr ⟨hwR.rightOfChain, v.property⟩)
    obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_btwn_of_notMem_isMaxChain hC hz₁ hz₂
      (hw₁ hwR.not_mem) (hw₂ hwR.not_mem) hwR.not_mem
    exact huv.2 (c := ⟨z, LeftOfChain.of_mem hz⟩) (Subtype.mk_lt_mk.mpr (lt_of_le_of_lt huz₁ hz1))
      (Subtype.mk_lt_mk.mpr (lt_of_lt_of_le hz2 hz₂v))

/-- Every maximal chain of `{z : P // LeftOfChain D C hC z}` is a maximal chain of `P`. -/
theorem isMaxChain_of_isMaxChain_leftOfChain (D : PlanarOrderDiagram P) {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) {S : Set {z : P // LeftOfChain D C hC z}}
    (hS : IsMaxChain (· ≤ ·) S) : IsMaxChain (· ≤ ·) (Subtype.val '' S) := by
  refine ⟨hS.isChain.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h, fun T hT hsub ↦ ?_⟩
  let botS : {z : P // LeftOfChain D C hC z} := ⟨⊥, LeftOfChain.of_mem hC.bot_mem⟩
  let topS : {z : P // LeftOfChain D C hC z} := ⟨⊤, LeftOfChain.of_mem hC.top_mem⟩
  have hbotS : botS ∈ S := (hS.2 (hS.isChain.insert fun _ _ _ ↦ Or.inl
    (Subtype.mk_le_mk.mpr bot_le)) (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _
  have htopS : topS ∈ S := (hS.2 (hS.isChain.insert fun _ _ _ ↦ Or.inr
    (Subtype.mk_le_mk.mpr le_top)) (Set.subset_insert _ _)).symm ▸ Set.mem_insert _ _
  refine hsub.antisymm fun w hwT ↦ ?_; by_contra hwS
  obtain ⟨u, hu⟩ := (Set.toFinite {z ∈ S | (z : P) < w}).exists_maximal
    ⟨botS, hbotS, lt_of_le_of_ne bot_le fun h ↦ hwS ⟨botS, hbotS, h⟩⟩
  obtain ⟨v, hv⟩ := (Set.toFinite {z ∈ S | w < (z : P)}).exists_minimal
    ⟨topS, htopS, lt_of_le_of_ne le_top fun h ↦ hwS ⟨topS, htopS, h.symm⟩⟩
  exact (covBy_of_covBy_leftOfChain D hC ⟨Subtype.coe_lt_coe.mp (hu.1.2.trans hv.1.2),
    fun c hc1 hc2 ↦ (Classical.em (c ∈ S)).elim (fun hcS ↦
      (hT.lt_of_le (hsub ⟨c, hcS, rfl⟩) hwT fun e ↦ hwS ⟨c, hcS, e⟩).elim
        (fun hcw ↦ hc1.not_ge (hu.2 ⟨hcS, hcw⟩ hc1.le))
        fun hwc ↦ hc2.not_ge (hv.2 ⟨hcS, hwc⟩ hc2.le)) fun hcS ↦
      hcS ((hS.2 (hS.isChain.insert fun s hs _ ↦
        (hT.lt_of_le (hsub ⟨s, hs, rfl⟩) hwT fun e ↦ hwS ⟨s, hs, e⟩).elim
          (fun hsw ↦ Or.inr ((hS.isChain.le_of_not_gt hu.1.1 hs fun hus ↦
            hus.not_ge (hu.2 ⟨hs, hsw⟩ hus.le)).trans hc1.le))
          fun hw_s ↦ Or.inl (hc2.le.trans (hS.isChain.le_of_not_gt hs hv.1.1 fun hsv ↦
            hsv.not_ge (hv.2 ⟨hs, hw_s⟩ hsv.le)))) (Set.subset_insert _ _)).symm ▸
        Set.mem_insert _ _)⟩).2 hu.1.2 hv.1.2

private def rightReflectIso (D : PlanarOrderDiagram P) (C : Set P) (hC : IsMaxChain (· ≤ ·) C) :
    {z : P // RightOfChain D C hC z} ≃o {z : P // LeftOfChain D.reflect C hC z} where
  toFun z := ⟨z.val, (leftOfChain_reflect_iff D C hC z.val).mpr z.property⟩
  invFun z := ⟨z.val, (leftOfChain_reflect_iff D C hC z.val).mp z.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Every covering pair in `{z : P // RightOfChain D C hC z}` is a covering pair in `P`. -/
theorem covBy_of_covBy_rightOfChain (D : PlanarOrderDiagram P) {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) {u v : {z : P // RightOfChain D C hC z}} (huv : u ⋖ v) :
    (u : P) ⋖ (v : P) := by
  let e := rightReflectIso D C hC
  exact covBy_of_covBy_leftOfChain D.reflect hC (u := e u) (v := e v) ⟨e.lt_iff_lt.mpr huv.1,
    fun c h1 h2 ↦ huv.2 (e.symm_apply_apply u ▸ e.symm.lt_iff_lt.mpr h1)
      (e.symm_apply_apply v ▸ e.symm.lt_iff_lt.mpr h2)⟩

/-- Every maximal chain of `{z : P // RightOfChain D C hC z}` is a maximal chain of `P`. -/
theorem isMaxChain_of_isMaxChain_rightOfChain (D : PlanarOrderDiagram P) {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) {S : Set {z : P // RightOfChain D C hC z}}
    (hS : IsMaxChain (· ≤ ·) S) : IsMaxChain (· ≤ ·) (Subtype.val '' S) := by
  let e := rightReflectIso D C hC
  have himg : Subtype.val '' (e '' S) = Subtype.val '' S := by
    ext x; exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, h⟩⟩
  exact himg ▸ isMaxChain_of_isMaxChain_leftOfChain D.reflect hC (hS.image e)

private lemma exists_root_Ico_of_continuousOn {g : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hg : ContinuousOn g (Set.Icc a t)) (ha : g a ≤ 0) (ht : 0 < g t) :
    ∃ t₁ ∈ Set.Icc a t, t₁ < t ∧ g t₁ = 0 ∧ ∀ s ∈ Set.Ioo t₁ t, 0 < g s := by
  let S := Set.Icc a t ∩ g ⁻¹' Set.Iic 0; have hb : BddAbove S := ⟨t, fun _ hx ↦ hx.1.2⟩
  let t₁ := sSup S; have hm : t₁ ∈ S :=
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem ⟨a, ⟨le_rfl, hat⟩, ha⟩ hb
  have hlt : t₁ < t := lt_of_le_of_ne hm.1.2 fun e ↦ ht.not_ge (e ▸ hm.2)
  refine ⟨t₁, hm.1, hlt, le_antisymm hm.2 ?_, fun s hs ↦ ?_⟩
  · by_contra h'; push Not at h'
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hlt.le
      (hg.mono (Set.Icc_subset_Icc_left hm.1.1)) ⟨h'.le, ht.le⟩
    exact (lt_of_le_of_ne hs.1 fun e ↦ h'.ne (e ▸ hgs)).not_ge
      (le_csSup hb ⟨⟨hm.1.1.trans hs.1, hs.2⟩, hgs.le⟩)
  · by_contra hle; exact hs.1.not_ge (le_csSup hb ⟨⟨hm.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hle⟩)

private lemma mem_inter_of_maxChainX_eq_of_pos_on_Ioo (D : PlanarOrderDiagram P)
    {C₁ C₂ : Set P} (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) {a b t : ℝ}
    (hab : a < b) (ht : t = a ∨ t = b) (ht_icc : t ∈ Set.Icc (D.y ⊥) (D.y ⊤))
    (heq : maxChainX D C₁ h₁ t = maxChainX D C₂ h₂ t)
    (hpos : ∀ s ∈ Set.Ioo a b, maxChainX D C₂ h₂ s < maxChainX D C₁ h₁ s) :
    ∃ z ∈ C₁, z ∈ C₂ ∧ D.y z = t := by
  have hs : ∀ (C : Set P) (hC : IsMaxChain (· ≤ ·) C), t ∈ Set.Icc (D.y ((maxChainList C hC).head
      (maxChainList_ne_nil C hC))) (D.y ((maxChainList C hC).getLast (maxChainList_ne_nil C hC))) :=
    fun _ _ ↦ by rwa [maxChainList_head, maxChainList_getLast]
  rcases exists_mem_inter_of_chainX_eq D (maxChainList_isChain_covBy C₁ h₁)
      (maxChainList_isChain_covBy C₂ h₂) (maxChainList_ne_nil C₁ h₁)
      (maxChainList_ne_nil C₂ h₂) (hs C₁ h₁) (hs C₂ h₂) heq with
    ⟨c, h1, h2, hyc⟩ | ⟨u, v, _, _, _, _, _, htu, htv, _, hag⟩
  · exact ⟨c, (mem_maxChainList_iff C₁ h₁).mp h1, (mem_maxChainList_iff C₂ h₂).mp h2, hyc⟩
  · exfalso; rcases ht with rfl | rfl
    · let s := (t + min b (D.y v)) / 2; have _ := lt_min hab htv
      have h := hag s ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [min_le_right b (D.y v)]⟩
      exact (hpos s ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [min_le_left b (D.y v)]⟩).ne
        (h.2.trans h.1.symm)
    · let s := (max a (D.y u) + t) / 2; have _ := max_lt hab htu
      have h := hag s ⟨by dsimp [s]; linarith [le_max_right a (D.y u)], by dsimp [s]; linarith⟩
      exact (hpos s ⟨by dsimp [s]; linarith [le_max_left a (D.y u)], by dsimp [s]; linarith⟩).ne
        (h.2.trans h.1.symm)

/-- **Covering Dominance Lemma**: `maxChainX D C₁ h₁ ≤ maxChainX D C₂ h₂` on `[D.y ⊥, D.y ⊤]`
holds iff every vertex of `C₁` lies weakly to the left of `C₂`. -/
theorem maxChainX_le_iff_subset_leftOfChain (D : PlanarOrderDiagram P)
    {C₁ C₂ : Set P} (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) :
    (∀ t ∈ Set.Icc (D.y ⊥) (D.y ⊤), maxChainX D C₁ h₁ t ≤ maxChainX D C₂ h₂ t) ↔
      ∀ x ∈ C₁, LeftOfChain D C₂ h₂ x := by
  refine ⟨fun hle x hx ↦ ?_, fun hsub t ht ↦ ?_⟩
  · rw [leftOfChain_iff, ← maxChainX_mem D h₁ hx]
    exact hle (D.y x) ⟨D.y_le_y bot_le, D.y_le_y le_top⟩
  · by_contra hgt; push Not at hgt
    let g : ℝ → ℝ := fun s ↦ maxChainX D C₁ h₁ s - maxChainX D C₂ h₂ s
    have hgc : ContinuousOn g (Set.Icc (D.y ⊥) (D.y ⊤)) :=
      (maxChainX_continuousOn D C₁ h₁).sub (maxChainX_continuousOn D C₂ h₂)
    have hgt0 : 0 < g t := sub_pos.mpr hgt
    obtain ⟨t₁, ht₁m, ht₁_lt, hgt₁, hgl⟩ := exists_root_Ico_of_continuousOn ht.1
      (hgc.mono (Set.Icc_subset_Icc_right ht.2)) (by simp [g]) hgt0
    obtain ⟨u, hum, hu_lt, hgu, hgr⟩ := exists_root_Ico_of_continuousOn
      (g := fun s ↦ g (-s)) (neg_le_neg ht.2) ((hgc.mono (Set.Icc_subset_Icc_left ht.1)).comp
        continuousOn_neg fun _ hx ↦ ⟨le_neg.mp hx.2, neg_le.mp hx.1⟩) (by simp [g]) (by simpa)
    let t₂ := -u; have ht₂_lt : t < t₂ := lt_neg.mp hu_lt
    have hg_pos : ∀ s ∈ Set.Ioo t₁ t₂, maxChainX D C₂ h₂ s < maxChainX D C₁ h₁ s := fun s hs ↦
      sub_pos.mp <| (lt_trichotomy s t).elim (fun h ↦ hgl s ⟨hs.1, h⟩) fun h ↦ h.elim
        (fun e ↦ e ▸ hgt0) fun h ↦ by simpa only [neg_neg] using hgr (-s) ⟨lt_neg.mp hs.2,
          neg_lt_neg h⟩
    obtain ⟨z₁, hz₁₁, hz₁₂, hyz₁⟩ := mem_inter_of_maxChainX_eq_of_pos_on_Ioo D h₁ h₂
      (ht₁_lt.trans ht₂_lt) (Or.inl rfl) ⟨ht₁m.1, ht₁_lt.le.trans ht.2⟩ (sub_eq_zero.mp hgt₁) hg_pos
    obtain ⟨z₂, hz₂₁, hz₂₂, hyz₂⟩ := mem_inter_of_maxChainX_eq_of_pos_on_Ioo D h₁ h₂
      (ht₁_lt.trans ht₂_lt) (Or.inr rfl) ⟨ht.1.trans ht₂_lt.le, neg_le.mp hum.1⟩
      (sub_eq_zero.mp hgu) hg_pos
    have hz₁₂_lt : z₁ < z₂ := h₁.isChain.lt_of_not_ge hz₂₁ hz₁₁ fun hle ↦
      (ht₁_lt.trans ht₂_lt).not_ge (hyz₁ ▸ hyz₂ ▸ D.y_le_y hle)
    by_cases hbtwn : ∃ w ∈ C₁, z₁ < w ∧ w < z₂
    · obtain ⟨w, hwC₁, h₁w, hw₂⟩ := hbtwn
      have hl := hsub w hwC₁; rw [leftOfChain_iff, ← maxChainX_mem D h₁ hwC₁] at hl
      exact (hg_pos (D.y w) ⟨hyz₁ ▸ D.y_lt_y h₁w, hyz₂ ▸ D.y_lt_y hw₂⟩).not_ge hl
    · push Not at hbtwn
      have hcov : z₁ ⋖ z₂ := ⟨hz₁₂_lt, fun w h₁w hw₂ ↦ (Classical.em (w ∈ C₁)).elim
        (fun hw ↦ hbtwn w hw h₁w hw₂) fun hw ↦
          let ⟨z, hz, hz1, hz2⟩ := exists_mem_btwn_of_notMem_isMaxChain h₁ hz₁₁ hz₂₁ h₁w hw₂ hw
          hbtwn z hz hz1 hz2⟩
      have hs : t ∈ Set.Icc (D.y z₁) (D.y z₂) :=
        ⟨hyz₁.symm ▸ ht₁_lt.le, ht₂_lt.le.trans hyz₂.symm.le⟩
      exact hgt.ne ((chainX_eq_edgeX_of_infix_basic D (maxChainList_isChain_covBy C₂ h₂) hcov
        (infix_pair_of_pairwise_lt_of_covBy (maxChainList_sortedLT C₂ h₂).pairwise
          ((mem_maxChainList_iff C₂ h₂).mpr hz₁₂) ((mem_maxChainList_iff C₂ h₂).mpr hz₂₂) hcov) t
        hs).trans (chainX_eq_edgeX_of_infix_basic D (maxChainList_isChain_covBy C₁ h₁) hcov
        (infix_pair_of_pairwise_lt_of_covBy (maxChainList_sortedLT C₁ h₁).pairwise
          ((mem_maxChainList_iff C₁ h₁).mpr hz₁₁) ((mem_maxChainList_iff C₁ h₁).mpr hz₂₁) hcov) t
        hs).symm)

/-- Symmetric dominance equivalence for `PaperLib.Order.RightOfChain`. -/
theorem maxChainX_le_iff_subset_rightOfChain (D : PlanarOrderDiagram P) {C₁ C₂ : Set P}
    (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) :
    (∀ t ∈ Set.Icc (D.y ⊥) (D.y ⊤), maxChainX D C₂ h₂ t ≤ maxChainX D C₁ h₁ t) ↔
      ∀ x ∈ C₁, RightOfChain D C₂ h₂ x := by
  simpa [neg_le_neg_iff] using maxChainX_le_iff_subset_leftOfChain D.reflect h₁ h₂

/-- Weak left dominance between curves is equivalent to inclusion of weak left sides. -/
theorem subset_leftOfChain_iff_subset (D : PlanarOrderDiagram P) {C₁ C₂ : Set P}
    (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) :
    (∀ x : P, LeftOfChain D C₁ h₁ x → LeftOfChain D C₂ h₂ x) ↔ ∀ x ∈ C₁, LeftOfChain D C₂ h₂ x :=
  ⟨fun h x hx ↦ h x (LeftOfChain.of_mem hx), fun h x hx ↦ hx.trans
    ((maxChainX_le_iff_subset_leftOfChain D h₁ h₂).mpr h (D.y x)
      ⟨D.y_le_y bot_le, D.y_le_y le_top⟩)⟩

/-- Weak right dominance between curves is equivalent to inclusion of weak right sides. -/
theorem subset_rightOfChain_iff_subset (D : PlanarOrderDiagram P) {C₁ C₂ : Set P}
    (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂) :
    (∀ x : P, RightOfChain D C₁ h₁ x → RightOfChain D C₂ h₂ x) ↔
      ∀ x ∈ C₁, RightOfChain D C₂ h₂ x := by
  simpa using subset_leftOfChain_iff_subset D.reflect h₁ h₂

/-- If two distinct maximal chains satisfy `C₁ ⊆ Left(C₂)`, then `C₁` contains an element strictly
to the left of `C₂` and `C₂` contains an element strictly to the right of `C₁`. -/
theorem exists_strict_side_of_ne_maxChain (D : PlanarOrderDiagram P)
    {C₁ C₂ : Set P} (h₁ : IsMaxChain (· ≤ ·) C₁) (h₂ : IsMaxChain (· ≤ ·) C₂)
    (hne : C₁ ≠ C₂) (hsub : ∀ x ∈ C₁, LeftOfChain D C₂ h₂ x) :
    (∃ c ∈ C₁, LeftOfChainStrict D C₂ h₂ c) ∧ (∃ c ∈ C₂, RightOfChainStrict D C₁ h₁ c) := by
  have hle := (maxChainX_le_iff_subset_leftOfChain D h₁ h₂).mpr hsub
  obtain ⟨c₁, hc₁₁, hc₁₂⟩ := Set.not_subset.mp fun h ↦ hne (h₁.2 h₂.isChain h)
  obtain ⟨c₂, hc₂₂, hc₂₁⟩ := Set.not_subset.mp fun h ↦ hne (h₂.2 h₁.isChain h).symm
  have hc₁_left := ((leftOfChain_iff_mem_or_strict D C₂ h₂ c₁).mp (hsub c₁ hc₁₁)).resolve_left hc₁₂
  have hc₂_right : RightOfChain D C₁ h₁ c₂ := by
    rw [rightOfChain_iff, ← maxChainX_mem D h₂ hc₂₂]
    exact hle (D.y c₂) ⟨D.y_le_y bot_le, D.y_le_y le_top⟩
  exact ⟨⟨c₁, hc₁₁, hc₁_left⟩,
    ⟨c₂, hc₂₂, ((rightOfChain_iff_mem_or_strict D C₁ h₁ c₂).mp hc₂_right).resolve_left hc₂₁⟩⟩
end BoundedSide
end SideDecomposition

/-! ### 4. Kelly–Rival Sublattice Theorem -/

section KellyRivalSublattice
variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
  (D : PlanarOrderDiagram L) (C : Set L) (hC : IsMaxChain (· ≤ ·) C)
theorem leftOfChain_sup_mem {a b : L} (ha : LeftOfChain D C hC a) (hb : LeftOfChain D C hC b) :
    LeftOfChain D C hC (a ⊔ b) := by
  by_contra hw; have hwR := (not_leftOfChain_iff D C hC _).mp hw
  obtain ⟨z₁, hz₁, haz₁, _, _, hz₁w⟩ :=
    exists_mem_inter_of_le_of_side_cross D hC le_sup_left (Or.inl ⟨ha, hwR.rightOfChain⟩)
  obtain ⟨z₂, hz₂, hbz₂, _, _, hz₂w⟩ :=
    exists_mem_inter_of_le_of_side_cross D hC le_sup_right (Or.inl ⟨hb, hwR.rightOfChain⟩)
  exact (hC.isChain.total hz₁ hz₂).elim
    (fun h12 ↦ (sup_le (haz₁.trans h12) hbz₂).not_gt (hz₂w hwR.not_mem))
    fun h21 ↦ (sup_le haz₁ (hbz₂.trans h21)).not_gt (hz₁w hwR.not_mem)

theorem leftOfChain_inf_mem {a b : L} (ha : LeftOfChain D C hC a) (hb : LeftOfChain D C hC b) :
    LeftOfChain D C hC (a ⊓ b) := by
  have hC' := isMaxChain_toDual_image hC
  exact (leftOfChain_dual_iff D hC hC' (OrderDual.toDual (a ⊓ b))).mp (leftOfChain_sup_mem D.dual
    _ hC' ((leftOfChain_dual_iff D hC hC' _).mpr ha) ((leftOfChain_dual_iff D hC hC' _).mpr hb))

/-- **Kelly–Rival Sublattice Theorem (left side)**: weak left side of a maximal chain. -/
@[expose]
noncomputable def leftOfChainSublattice : Sublattice L where
  carrier := {z : L | LeftOfChain D C hC z}
  supClosed' _ ha _ hb := leftOfChain_sup_mem D C hC ha hb
  infClosed' _ ha _ hb := leftOfChain_inf_mem D C hC ha hb

/-- **Kelly–Rival Sublattice Theorem (right side)**: weak right side of a maximal chain. -/
@[expose]
noncomputable def rightOfChainSublattice : Sublattice L where
  carrier := {z : L | RightOfChain D C hC z}
  supClosed' _ ha _ hb := by
    rw [Set.mem_ofPred_eq, ← leftOfChain_reflect_iff] at ha hb ⊢
    exact leftOfChain_sup_mem D.reflect C hC ha hb
  infClosed' _ ha _ hb := by
    rw [Set.mem_ofPred_eq, ← leftOfChain_reflect_iff] at ha hb ⊢
    exact leftOfChain_inf_mem D.reflect C hC ha hb

@[simp, grind =] theorem mem_leftOfChainSublattice_iff {z : L} :
    z ∈ leftOfChainSublattice D C hC ↔ LeftOfChain D C hC z := Iff.rfl

@[simp, grind =] theorem mem_rightOfChainSublattice_iff {z : L} :
    z ∈ rightOfChainSublattice D C hC ↔ RightOfChain D C hC z := Iff.rfl

@[simp] theorem coe_leftOfChainSublattice :
    (leftOfChainSublattice D C hC : Set L) = {z : L | LeftOfChain D C hC z} := rfl

@[simp] theorem coe_rightOfChainSublattice :
    (rightOfChainSublattice D C hC : Set L) = {z : L | RightOfChain D C hC z} := rfl

theorem bot_mem_leftOfChainSublattice : (⊥ : L) ∈ leftOfChainSublattice D C hC :=
  LeftOfChain.of_mem hC.bot_mem

theorem top_mem_leftOfChainSublattice : (⊤ : L) ∈ leftOfChainSublattice D C hC :=
  LeftOfChain.of_mem hC.top_mem

theorem bot_mem_rightOfChainSublattice : (⊥ : L) ∈ rightOfChainSublattice D C hC :=
  RightOfChain.of_mem hC.bot_mem

theorem top_mem_rightOfChainSublattice : (⊤ : L) ∈ rightOfChainSublattice D C hC :=
  RightOfChain.of_mem hC.top_mem

theorem subset_leftOfChainSublattice : C ⊆ leftOfChainSublattice D C hC :=
  fun _ hz ↦ LeftOfChain.of_mem hz

theorem subset_rightOfChainSublattice : C ⊆ rightOfChainSublattice D C hC :=
  fun _ hz ↦ RightOfChain.of_mem hz

@[simp, grind =] theorem leftOfChainSublattice_reflect :
    leftOfChainSublattice D.reflect C hC = rightOfChainSublattice D C hC :=
  Sublattice.ext fun _ ↦ by simp

@[simp, grind =] theorem rightOfChainSublattice_reflect :
    rightOfChainSublattice D.reflect C hC = leftOfChainSublattice D C hC :=
  Sublattice.ext fun _ ↦ by simp

theorem leftOfChainSublattice_inf_rightOfChainSublattice :
    ((leftOfChainSublattice D C hC ⊓ rightOfChainSublattice D C hC :
      Sublattice L) : Set L) = C := by
  ext z; simp only [Sublattice.coe_inf', Set.mem_inter_iff, SetLike.mem_coe,
    mem_leftOfChainSublattice_iff, mem_rightOfChainSublattice_iff]
  exact leftOfChain_and_rightOfChain_iff_mem D C hC z
end KellyRivalSublattice
/-! ### 5. Left and Right Boundaries -/
section Boundaries
variable {P : Type*} [PartialOrder P] [Finite P]
/-- A maximal chain `C` is a **left boundary** of `D` if every vertex lies weakly right of `C`. -/
@[expose]
def IsLeftBoundary (D : PlanarOrderDiagram P) (C : Set P) : Prop :=
  ∃ hC : IsMaxChain (· ≤ ·) C, ∀ x : P, RightOfChain D C hC x

/-- A maximal chain `C` is a **right boundary** of `D` if every vertex lies weakly left of `C`. -/
@[expose]
def IsRightBoundary (D : PlanarOrderDiagram P) (C : Set P) : Prop :=
  ∃ hC : IsMaxChain (· ≤ ·) C, ∀ x : P, LeftOfChain D C hC x

theorem isLeftBoundary_def (D : PlanarOrderDiagram P) (C : Set P) :
    IsLeftBoundary D C = (∃ hC : IsMaxChain (· ≤ ·) C, ∀ x : P, RightOfChain D C hC x) := rfl

@[grind =] theorem isLeftBoundary_iff (D : PlanarOrderDiagram P) (C : Set P) :
    IsLeftBoundary D C ↔ ∃ hC : IsMaxChain (· ≤ ·) C, ∀ x : P, RightOfChain D C hC x := Iff.rfl

theorem isRightBoundary_def (D : PlanarOrderDiagram P) (C : Set P) :
    IsRightBoundary D C = (∃ hC : IsMaxChain (· ≤ ·) C, ∀ x : P, LeftOfChain D C hC x) := rfl

@[grind =] theorem isRightBoundary_iff (D : PlanarOrderDiagram P) (C : Set P) :
    IsRightBoundary D C ↔ ∃ hC : IsMaxChain (· ≤ ·) C, ∀ x : P, LeftOfChain D C hC x := Iff.rfl

theorem IsLeftBoundary.isMaxChain {D : PlanarOrderDiagram P} {C : Set P} (h : IsLeftBoundary D C) :
    IsMaxChain (· ≤ ·) C := h.1

theorem IsRightBoundary.isMaxChain {D : PlanarOrderDiagram P} {C : Set P}
    (h : IsRightBoundary D C) : IsMaxChain (· ≤ ·) C := h.1

theorem IsLeftBoundary.rightOfChain {D : PlanarOrderDiagram P} {C : Set P} (h : IsLeftBoundary D C)
    (x : P) : RightOfChain D C h.isMaxChain x := h.2 x

theorem IsRightBoundary.leftOfChain {D : PlanarOrderDiagram P} {C : Set P} (h : IsRightBoundary D C)
    (x : P) : LeftOfChain D C h.isMaxChain x := h.2 x

@[grind =] theorem isLeftBoundary_reflect_iff (D : PlanarOrderDiagram P) (C : Set P) :
    IsLeftBoundary D.reflect C ↔ IsRightBoundary D C := by
  simp [isLeftBoundary_iff, isRightBoundary_iff]

@[grind =] theorem isRightBoundary_reflect_iff (D : PlanarOrderDiagram P) (C : Set P) :
    IsRightBoundary D.reflect C ↔ IsLeftBoundary D C := by
  simp [isLeftBoundary_iff, isRightBoundary_iff]

theorem isLeftBoundary_dual_iff (D : PlanarOrderDiagram P) (C : Set P) :
    IsLeftBoundary D.dual (OrderDual.toDual '' C) ↔ IsLeftBoundary D C :=
  ⟨fun ⟨hC', hR'⟩ ↦ let hC := isMaxChain_toDual_image_iff.mp hC'; ⟨hC, fun x ↦
    (rightOfChain_dual_iff D hC hC' (OrderDual.toDual x)).mp (hR' (OrderDual.toDual x))⟩,
   fun ⟨hC, hR⟩ ↦ let hC' := isMaxChain_toDual_image hC; ⟨hC', fun z ↦
    (rightOfChain_dual_iff D hC hC' z).mpr (hR (OrderDual.ofDual z))⟩⟩

theorem isRightBoundary_dual_iff (D : PlanarOrderDiagram P) (C : Set P) :
    IsRightBoundary D.dual (OrderDual.toDual '' C) ↔ IsRightBoundary D C :=
  ⟨fun ⟨hC', hL'⟩ ↦ let hC := isMaxChain_toDual_image_iff.mp hC'; ⟨hC, fun x ↦
    (leftOfChain_dual_iff D hC hC' (OrderDual.toDual x)).mp (hL' (OrderDual.toDual x))⟩,
   fun ⟨hC, hL⟩ ↦ let hC' := isMaxChain_toDual_image hC; ⟨hC', fun z ↦
    (leftOfChain_dual_iff D hC hC' z).mpr (hL (OrderDual.ofDual z))⟩⟩
section BoundedBoundaries
variable [BoundedOrder P] (D : PlanarOrderDiagram P)
/-- Uniqueness of the left boundary chain. -/
theorem isLeftBoundary_unique {B₁ B₂ : Set P}
    (hB₁ : IsLeftBoundary D B₁) (hB₂ : IsLeftBoundary D B₂) : B₁ = B₂ := by
  rcases hB₁ with ⟨h₁, hR₁⟩; rcases hB₂ with ⟨h₂, hR₂⟩
  have h12 := (maxChainX_le_iff_subset_rightOfChain D h₂ h₁).mpr fun x _ ↦ hR₁ x
  have h21 := (maxChainX_le_iff_subset_rightOfChain D h₁ h₂).mpr fun x _ ↦ hR₂ x
  ext x; have hx : D.y x ∈ Set.Icc (D.y ⊥) (D.y ⊤) := ⟨D.y_le_y bot_le, D.y_le_y le_top⟩
  rw [mem_isMaxChain_iff_x_eq_maxChainX D h₁, mem_isMaxChain_iff_x_eq_maxChainX D h₂,
    le_antisymm (h12 (D.y x) hx) (h21 (D.y x) hx)]

/-- Uniqueness of the right boundary chain. -/
theorem isRightBoundary_unique {B₁ B₂ : Set P}
    (hB₁ : IsRightBoundary D B₁) (hB₂ : IsRightBoundary D B₂) : B₁ = B₂ :=
  isLeftBoundary_unique D.reflect ((isLeftBoundary_reflect_iff D B₁).mpr hB₁)
    ((isLeftBoundary_reflect_iff D B₂).mpr hB₂)

/-- Existence of a left boundary chain in any finite bounded planar poset. -/
theorem exists_isLeftBoundary : ∃ B : Set P, IsLeftBoundary D B := by
  classical
  let cardL : ∀ (C : Set P), IsMaxChain (· ≤ ·) C → ℕ :=
    fun C hC ↦ (Set.toFinite {x : P | LeftOfChain D C hC x}).toFinset.card
  have hex : ∃ n, ∃ (C : Set P) (hC : IsMaxChain (· ≤ ·) C), cardL C hC = n :=
    let ⟨C, hC, _⟩ := exists_isMaxChain_mem (⊥ : P); ⟨_, C, hC, rfl⟩
  obtain ⟨B, hB, hBc⟩ := Nat.find_spec hex; refine ⟨B, hB, fun x ↦ ?_⟩; by_contra hxR
  have hxL := (not_rightOfChain_iff D B hB x).mp hxR
  obtain ⟨S, hS, hxS⟩ := exists_isMaxChain_mem (⟨x, hxL.leftOfChain⟩ : {z // LeftOfChain D B hB z})
  let C' : Set P := Subtype.val '' S; have hC' := isMaxChain_of_isMaxChain_leftOfChain D hB hS
  have hsub : ∀ z ∈ C', LeftOfChain D B hB z := by rintro z ⟨⟨z, hz⟩, _, rfl⟩; exact hz
  obtain ⟨_, ⟨c, hcB, hcs⟩⟩ := exists_strict_side_of_ne_maxChain D hC' hB
    (fun h ↦ hxL.not_mem (h ▸ ⟨⟨x, hxL.leftOfChain⟩, hxS, rfl⟩)) hsub
  have hss : (Set.toFinite {z : P | LeftOfChain D C' hC' z}).toFinset ⊂
      (Set.toFinite {z : P | LeftOfChain D B hB z}).toFinset :=
    (Finset.ssubset_iff_of_subset fun z hz ↦ by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢
      exact (subset_leftOfChain_iff_subset D hC' hB).mpr hsub z hz).mpr
      ⟨c, (Set.Finite.mem_toFinset _).mpr (LeftOfChain.of_mem hcB), by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact (not_leftOfChain_iff D C' hC' c).mpr hcs⟩
  exact Nat.find_min hex (hBc ▸ Finset.card_lt_card hss) ⟨C', hC', rfl⟩

/-- Existence of a right boundary chain in any finite bounded planar poset. -/
theorem exists_isRightBoundary : ∃ B : Set P, IsRightBoundary D B :=
  let ⟨B, hB⟩ := exists_isLeftBoundary D.reflect; ⟨B, (isLeftBoundary_reflect_iff D B).mp hB⟩

/-- The unique left boundary chain `B_L` of a planar diagram of a finite bounded poset. -/
noncomputable def leftBoundary : Set P := (exists_isLeftBoundary D).choose

/-- The unique right boundary chain `B_R` of a planar diagram of a finite bounded poset. -/
noncomputable def rightBoundary : Set P := (exists_isRightBoundary D).choose

theorem leftBoundary_isLeftBoundary : IsLeftBoundary D (leftBoundary D) :=
  (exists_isLeftBoundary D).choose_spec

theorem rightBoundary_isRightBoundary : IsRightBoundary D (rightBoundary D) :=
  (exists_isRightBoundary D).choose_spec

theorem isMaxChain_leftBoundary : IsMaxChain (· ≤ ·) (leftBoundary D) :=
  (leftBoundary_isLeftBoundary D).isMaxChain

theorem isMaxChain_rightBoundary : IsMaxChain (· ≤ ·) (rightBoundary D) :=
  (rightBoundary_isRightBoundary D).isMaxChain

theorem rightOfChain_leftBoundary (x : P) :
    RightOfChain D (leftBoundary D) (isMaxChain_leftBoundary D) x :=
  (leftBoundary_isLeftBoundary D).rightOfChain x

theorem leftOfChain_rightBoundary (x : P) :
    LeftOfChain D (rightBoundary D) (isMaxChain_rightBoundary D) x :=
  (rightBoundary_isRightBoundary D).leftOfChain x

theorem eq_leftBoundary_of_isLeftBoundary {C : Set P} (hC : IsLeftBoundary D C) :
    C = leftBoundary D := isLeftBoundary_unique D hC (leftBoundary_isLeftBoundary D)

theorem eq_rightBoundary_of_isRightBoundary {C : Set P} (hC : IsRightBoundary D C) :
    C = rightBoundary D := isRightBoundary_unique D hC (rightBoundary_isRightBoundary D)

@[simp, grind =] theorem leftBoundary_reflect : leftBoundary D.reflect = rightBoundary D :=
  eq_rightBoundary_of_isRightBoundary D
    ((isLeftBoundary_reflect_iff D _).mp (leftBoundary_isLeftBoundary D.reflect))

@[simp, grind =] theorem rightBoundary_reflect : rightBoundary D.reflect = leftBoundary D :=
  eq_leftBoundary_of_isLeftBoundary D
    ((isRightBoundary_reflect_iff D _).mp (rightBoundary_isRightBoundary D.reflect))

theorem leftBoundary_dual : leftBoundary D.dual = OrderDual.toDual '' leftBoundary D :=
  (eq_leftBoundary_of_isLeftBoundary D.dual
    ((isLeftBoundary_dual_iff D _).mpr (leftBoundary_isLeftBoundary D))).symm

theorem rightBoundary_dual : rightBoundary D.dual = OrderDual.toDual '' rightBoundary D :=
  (eq_rightBoundary_of_isRightBoundary D.dual
    ((isRightBoundary_dual_iff D _).mpr (rightBoundary_isRightBoundary D))).symm

/-- Pointwise lower envelope property of the left boundary profile `B_L`. -/
theorem leftBoundary_maxChainX_le {C : Set P} (hC : IsMaxChain (· ≤ ·) C)
    {t : ℝ} (ht : t ∈ Set.Icc (D.y ⊥) (D.y ⊤)) :
    maxChainX D (leftBoundary D) (isMaxChain_leftBoundary D) t ≤ maxChainX D C hC t :=
  (maxChainX_le_iff_subset_rightOfChain D hC (isMaxChain_leftBoundary D)).mpr
    (fun x _ ↦ rightOfChain_leftBoundary D x) t ht

/-- Pointwise upper envelope property of the right boundary profile `B_R`. -/
theorem le_rightBoundary_maxChainX {C : Set P} (hC : IsMaxChain (· ≤ ·) C)
    {t : ℝ} (ht : t ∈ Set.Icc (D.y ⊥) (D.y ⊤)) :
    maxChainX D C hC t ≤ maxChainX D (rightBoundary D) (isMaxChain_rightBoundary D) t :=
  (maxChainX_le_iff_subset_leftOfChain D hC (isMaxChain_rightBoundary D)).mpr
    (fun x _ ↦ leftOfChain_rightBoundary D x) t ht
end BoundedBoundaries
end Boundaries

/-! ### 6. Concrete Boundary Witness on `Fin 2 × Fin 2` -/

section Witness
private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma fin2Prod_isMaxChain_mid {m : Fin 2 × Fin 2} (hm : m = (1, 0) ∨ m = (0, 1)) :
    IsMaxChain (· ≤ ·) ({(0, 0), m, (1, 1)} : Set (Fin 2 × Fin 2)) := by
  refine ⟨fun x hx y hy _ ↦ ?_, fun T hT hBT ↦ hBT.antisymm fun ⟨a, b⟩ hab ↦ ?_⟩
  · rcases hm with rfl | rfl <;>
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  · rcases hm with rfl | rfl <;> rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
    all_goals first
      | exact absurd (hT hab (hBT (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (by decide))
          (by decide)
      | simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, true_or]

/-- Left boundary of `PaperLib.Order.fin2ProdPlanarDiagram` is `{(0, 0), (1, 0), (1, 1)}`. -/
theorem leftBoundary_fin2ProdPlanarDiagram :
    leftBoundary fin2ProdPlanarDiagram = ({(0, 0), (1, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by
  have hB := fin2Prod_isMaxChain_mid (m := (1, 0)) (Or.inl rfl)
  refine (eq_leftBoundary_of_isLeftBoundary fin2ProdPlanarDiagram ⟨hB, fun ⟨a, b⟩ ↦ ?_⟩).symm
  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;> first
    | exact RightOfChain.of_mem (by decide)
    | (rw [rightOfChain_iff, show fin2ProdPlanarDiagram.y (0, 1) = fin2ProdPlanarDiagram.y (1, 0)
        by simp [fin2ProdPlanarDiagram_y], maxChainX_mem _ hB (by simp)]
       simp [fin2ProdPlanarDiagram_x])

/-- Right boundary of `PaperLib.Order.fin2ProdPlanarDiagram` is `{(0, 0), (0, 1), (1, 1)}`. -/
theorem rightBoundary_fin2ProdPlanarDiagram :
    rightBoundary fin2ProdPlanarDiagram = ({(0, 0), (0, 1), (1, 1)} : Set (Fin 2 × Fin 2)) := by
  have hB := fin2Prod_isMaxChain_mid (m := (0, 1)) (Or.inr rfl)
  refine (eq_rightBoundary_of_isRightBoundary fin2ProdPlanarDiagram ⟨hB, fun ⟨a, b⟩ ↦ ?_⟩).symm
  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;> first
    | exact LeftOfChain.of_mem (by decide)
    | (rw [leftOfChain_iff, show fin2ProdPlanarDiagram.y (1, 0) = fin2ProdPlanarDiagram.y (0, 1)
        by simp [fin2ProdPlanarDiagram_y], maxChainX_mem _ hB (by simp)]
       simp [fin2ProdPlanarDiagram_x])
end Witness
end PaperLib.Order
end
