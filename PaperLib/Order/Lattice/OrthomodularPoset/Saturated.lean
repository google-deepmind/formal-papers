module

public import PaperLib.Order.Lattice.OrthomodularPoset.Basic
public import PaperLib.Order.Lattice.OrthomodularPoset.Greechie
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ModularLattice

/-!
# Saturated, Modular, and Distributive Posets

This module develops Chajda–Länger saturated posets (`PaperLib.Order.IsSaturatedPoset`), Galois
cone idempotence (`PaperLib.Order.lowerBounds_upperBounds_lowerBounds`,
`PaperLib.Order.upperBounds_lowerBounds_upperBounds`), and Larmerová–Rachůnek modular
(`PaperLib.Order.IsModularPoset`) and distributive (`PaperLib.Order.IsDistributivePoset`)
partially ordered sets, together with permanence properties, order-dual characterizations, lattice
specializations, and concrete separation witnesses (`ℝ`, `PaperLib.Greechie3x3`,
`PaperLib.Order.NatTwoTops`, and `BenzeneO6`).

## Main declarations

- `PaperLib.Order.IsSaturatedPoset`, `PaperLib.Order.isSaturatedPoset_def`,
  `PaperLib.Order.isSaturatedPoset_iff`: posets in which every binary lower cone
  `lowerBounds {a, b}` is cofinally dominated by `maximalElements (lowerBounds {a, b})` and every
  binary upper cone `upperBounds {a, b}` is coinitially dominated by
  `minimalElements (upperBounds {a, b})`.
- `PaperLib.Order.IsSaturatedPoset.of_wellFounded`,
  `PaperLib.Order.instIsSaturatedPosetOfFinite`, `PaperLib.Order.instIsSaturatedPosetOfLattice`,
  `PaperLib.Order.instIsSaturatedPosetOrderDual`, `PaperLib.Order.isSaturatedPoset_orderDual_iff`,
  `PaperLib.Order.OrderIso.isSaturatedPoset_iff`, `PaperLib.Order.instIsSaturatedPosetProd`,
  `PaperLib.Order.maximalElements_lowerBounds_nonempty`,
  `PaperLib.Order.minimalElements_upperBounds_nonempty`,
  `PaperLib.Order.IsSaturatedPoset.upperBounds_maximalElements_lowerBounds`,
  `PaperLib.Order.IsSaturatedPoset.lowerBounds_minimalElements_upperBounds`: chain-condition,
  finite, lattice, dual, order-isomorphism, and binary-product permanence together with
  extremal-cone nonemptiness and cone-closure identities.
- `PaperLib.Order.real_isSaturatedPoset_and_not_wellFounded`,
  `PaperLib.Order.greechie3x3_isSaturatedPoset_and_not_lattice`, `PaperLib.Order.NatTwoTops`,
  `PaperLib.Order.maximalElements_lowerBounds_natTwoTops_empty`,
  `PaperLib.Order.not_isSaturatedPoset_natTwoTops`: benchmark witnesses separating
  `PaperLib.Order.IsSaturatedPoset` from chain conditions, lattices, and arbitrary bounded posets.
- `PaperLib.Order.lowerBounds_upperBounds_lowerBounds`,
  `PaperLib.Order.upperBounds_lowerBounds_upperBounds`: Galois triple-cone closure identities
  `L(U(L(s))) = L(s)` and `U(L(U(s))) = U(s)`.
- `PaperLib.Order.IsModularPoset`, `PaperLib.Order.isModularPoset_def`,
  `PaperLib.Order.isModularPoset_iff`,
  `PaperLib.Order.IsModularPoset.upperBounds_singleton_union_lowerBounds_of_le`,
  `PaperLib.Order.isModularPoset_iff_upperBounds`, `PaperLib.Order.instIsModularPosetOrderDual`,
  `PaperLib.Order.isModularPoset_orderDual_iff`, `PaperLib.Order.OrderIso.isModularPoset_iff`,
  `PaperLib.Order.instIsModularPosetOfIsModularLattice`,
  `PaperLib.Order.isModularPoset_iff_isModularLattice`,
  `PaperLib.Order.not_isModularPoset_benzeneO6`, `PaperLib.Order.not_isModularPoset_greechie3x3`:
  Larmerová–Rachůnek modular posets, dual upper-cone characterization, lattice equivalence with
  `IsModularLattice`, and non-modularity of `BenzeneO6` and `PaperLib.Greechie3x3`.
- `PaperLib.Order.IsDistributivePoset`, `PaperLib.Order.isDistributivePoset_def`,
  `PaperLib.Order.isDistributivePoset_iff`,
  `PaperLib.Order.IsDistributivePoset.upperBounds_singleton_union_lowerBounds`,
  `PaperLib.Order.isDistributivePoset_iff_upperBounds`,
  `PaperLib.Order.instIsModularPosetOfIsDistributivePoset`,
  `PaperLib.Order.instIsDistributivePosetOrderDual`,
  `PaperLib.Order.isDistributivePoset_orderDual_iff`,
  `PaperLib.Order.OrderIso.isDistributivePoset_iff`,
  `PaperLib.Order.instIsDistributivePosetOfDistribLattice`,
  `PaperLib.Order.isDistributivePoset_iff_inf_sup_le`: Larmerová–Rachůnek distributive posets,
  self-dual upper-cone equivalence, implication to modularity, and characterization on lattices via
  `(x ⊔ y) ⊓ z ≤ (x ⊓ z) ⊔ (y ⊓ z)`.

## References

* Ivan Chajda, Helmut Länger, *Adjointness of generalized Sasaki operations in posets*,
  arXiv:2411.19347 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Order

open _root_.Order (maximalElements mem_maximalElements_iff
  exists_le_mem_maximalElements_of_wellFoundedGT)

/-! ### Private order-dual and order-isomorphism cone helpers -/

section PrivateHelpers

private lemma ofDual_preimage_pair {P : Type*} (a b : Pᵒᵈ) :
    OrderDual.ofDual ⁻¹' ({OrderDual.ofDual a, OrderDual.ofDual b} : Set P) = {a, b} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  rfl

private lemma lowerBounds_ofDual_preimage {P : Type*} [Preorder P] (s : Set P) :
    lowerBounds (OrderDual.ofDual ⁻¹' s) = OrderDual.ofDual ⁻¹' upperBounds s := by
  ext x
  simp only [Set.mem_preimage, mem_lowerBounds, mem_upperBounds, OrderDual.forall]
  rfl

private lemma upperBounds_ofDual_preimage {P : Type*} [Preorder P] (s : Set P) :
    upperBounds (OrderDual.ofDual ⁻¹' s) = OrderDual.ofDual ⁻¹' lowerBounds s := by
  ext x
  simp only [Set.mem_preimage, mem_upperBounds, mem_lowerBounds, OrderDual.forall]
  rfl

private lemma image_minimalElements_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (s : Set P) :
    e '' minimalElements s = minimalElements (e '' s) := by
  ext q
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rw [mem_minimalElements_iff] at hp ⊢
    refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
    rintro _ ⟨p', hp', rfl⟩ hle
    exact congrArg e (hp.2 p' hp' (e.le_iff_le.mp hle))
  · intro hq
    rw [mem_minimalElements_iff] at hq
    obtain ⟨⟨p, hp, rfl⟩, hmin⟩ := hq
    refine ⟨p, ?_, rfl⟩
    rw [mem_minimalElements_iff]
    exact ⟨hp, fun p' hp' hle ↦ e.injective (hmin (e p') ⟨p', hp', rfl⟩ (e.monotone hle))⟩

private lemma image_maximalElements_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (s : Set P) :
    e '' maximalElements s = maximalElements (e '' s) := by
  ext q
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rw [mem_maximalElements_iff] at hp ⊢
    refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
    rintro _ ⟨p', hp', rfl⟩ hle
    exact congrArg e (hp.2 p' hp' (e.le_iff_le.mp hle))
  · intro hq
    rw [mem_maximalElements_iff] at hq
    obtain ⟨⟨p, hp, rfl⟩, hmax⟩ := hq
    refine ⟨p, ?_, rfl⟩
    rw [mem_maximalElements_iff]
    exact ⟨hp, fun p' hp' hle ↦ e.injective (hmax (e p') ⟨p', hp', rfl⟩ (e.monotone hle))⟩

end PrivateHelpers

/-! ### Saturated posets -/

/-- A partially ordered set `P` is *saturated* (in the sense of Chajda and Länger) if for every
binary pair `{a, b}`, every lower bound `x ∈ lowerBounds {a, b}` lies below some maximal element of
`lowerBounds {a, b}`, and dually every upper bound `x ∈ upperBounds {a, b}` lies above some minimal
element of `upperBounds {a, b}`. -/
class IsSaturatedPoset (P : Type*) [PartialOrder P] : Prop where
  /-- Every lower bound of `{a, b}` lies below a maximal lower bound of `{a, b}`. -/
  exists_le_maximal_lowerBounds :
    ∀ ⦃a b x : P⦄, x ∈ lowerBounds {a, b} → ∃ m ∈ maximalElements (lowerBounds {a, b}), x ≤ m
  /-- Every upper bound of `{a, b}` lies above a minimal upper bound of `{a, b}`. -/
  exists_minimal_upperBounds_le :
    ∀ ⦃a b x : P⦄, x ∈ upperBounds {a, b} → ∃ m ∈ minimalElements (upperBounds {a, b}), m ≤ x

section SaturatedCalculus

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

variable (P) in
/-- Definitional unfolding of `Order.IsSaturatedPoset`. -/
theorem isSaturatedPoset_def :
    IsSaturatedPoset P ↔
      (∀ ⦃a b x : P⦄, x ∈ lowerBounds {a, b} →
        ∃ m ∈ maximalElements (lowerBounds {a, b}), x ≤ m) ∧
      (∀ ⦃a b x : P⦄, x ∈ upperBounds {a, b} →
        ∃ m ∈ minimalElements (upperBounds {a, b}), m ≤ x) :=
  ⟨fun h ↦ ⟨h.exists_le_maximal_lowerBounds, h.exists_minimal_upperBounds_le⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[grind =]
theorem isSaturatedPoset_iff :
    IsSaturatedPoset P ↔
      (∀ a b x : P, x ∈ lowerBounds {a, b} →
        ∃ m ∈ maximalElements (lowerBounds {a, b}), x ≤ m) ∧
      (∀ a b x : P, x ∈ upperBounds {a, b} →
        ∃ m ∈ minimalElements (upperBounds {a, b}), m ≤ x) :=
  ⟨fun h ↦ ⟨fun _ _ _ hx ↦ h.exists_le_maximal_lowerBounds hx,
      fun _ _ _ hx ↦ h.exists_minimal_upperBounds_le hx⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun _ _ _ hx ↦ h₁ _ _ _ hx, fun _ _ _ hx ↦ h₂ _ _ _ hx⟩⟩

/-- In a saturated poset, `maximalElements (lowerBounds {a, b})` is cofinal in
`lowerBounds {a, b}`. -/
theorem IsSaturatedPoset.isCofinalFor_maximalElements_lowerBounds [IsSaturatedPoset P]
    (a b : P) :
    IsCofinalFor (lowerBounds {a, b}) (maximalElements (lowerBounds {a, b})) :=
  fun _ hx ↦ IsSaturatedPoset.exists_le_maximal_lowerBounds hx

/-- In a saturated poset, `minimalElements (upperBounds {a, b})` is coinitial in
`upperBounds {a, b}`. -/
theorem IsSaturatedPoset.isCoinitialFor_minimalElements_upperBounds [IsSaturatedPoset P]
    (a b : P) :
    IsCoinitialFor (upperBounds {a, b}) (minimalElements (upperBounds {a, b})) :=
  fun _ hx ↦ IsSaturatedPoset.exists_minimal_upperBounds_le hx

/-- In a saturated poset, replacing `lowerBounds {a, b}` by its maximal elements preserves the
upper cone. -/
theorem IsSaturatedPoset.upperBounds_maximalElements_lowerBounds [IsSaturatedPoset P]
    (a b : P) :
    upperBounds (maximalElements (lowerBounds {a, b})) = upperBounds (lowerBounds {a, b}) :=
  Set.Subset.antisymm
    (upperBounds_mono_of_isCofinalFor
      (IsSaturatedPoset.isCofinalFor_maximalElements_lowerBounds a b))
    (upperBounds_mono_set (maximalElements_subset _))

/-- In a saturated poset, replacing `upperBounds {a, b}` by its minimal elements preserves the
lower cone. -/
theorem IsSaturatedPoset.lowerBounds_minimalElements_upperBounds [IsSaturatedPoset P]
    (a b : P) :
    lowerBounds (minimalElements (upperBounds {a, b})) = lowerBounds (upperBounds {a, b}) :=
  Set.Subset.antisymm
    (lowerBounds_mono_of_isCoinitialFor
      (IsSaturatedPoset.isCoinitialFor_minimalElements_upperBounds a b))
    (lowerBounds_mono_set (minimalElements_subset _))

/-- Every partially ordered set satisfying both the descending chain condition (`WellFoundedLT`)
and the ascending chain condition (`WellFoundedGT`) is saturated. -/
theorem IsSaturatedPoset.of_wellFounded [WellFoundedLT P] [WellFoundedGT P] :
    IsSaturatedPoset P where
  exists_le_maximal_lowerBounds {_ _ _} hx :=
    exists_le_mem_maximalElements_of_wellFoundedGT hx
  exists_minimal_upperBounds_le {_ _ _} hx :=
    exists_mem_minimalElements_le_of_wellFoundedLT hx

/-- Every finite partially ordered set is saturated. -/
instance (priority := 100) instIsSaturatedPosetOfFinite [Finite P] : IsSaturatedPoset P :=
  IsSaturatedPoset.of_wellFounded

/-- Every lattice is a saturated poset, as binary lower cones have greatest element `a ⊓ b` and
binary upper cones have least element `a ⊔ b`. -/
instance (priority := 100) instIsSaturatedPosetOfLattice {L : Type*} [Lattice L] :
    IsSaturatedPoset L where
  exists_le_maximal_lowerBounds {a b x} hx := by
    refine ⟨a ⊓ b, ?_, isGLB_pair.2 hx⟩
    rw [maximalElements_lowerBounds_eq_singleton_of_isGLB isGLB_pair]
    exact Set.mem_singleton _
  exists_minimal_upperBounds_le {a b x} hx := by
    refine ⟨a ⊔ b, ?_, isLUB_pair.2 hx⟩
    rw [minimalElements_upperBounds_eq_singleton_of_isLUB isLUB_pair]
    exact Set.mem_singleton _

/-- The opposite poset `Pᵒᵈ` of a saturated poset `P` is saturated. -/
instance instIsSaturatedPosetOrderDual [IsSaturatedPoset P] : IsSaturatedPoset Pᵒᵈ where
  exists_le_maximal_lowerBounds {a b x} hx := by
    rw [← ofDual_preimage_pair a b, lowerBounds_ofDual_preimage] at hx ⊢
    have hx' : OrderDual.ofDual x ∈ upperBounds {OrderDual.ofDual a, OrderDual.ofDual b} := hx
    obtain ⟨m, hm, hle⟩ := IsSaturatedPoset.exists_minimal_upperBounds_le hx'
    exact ⟨OrderDual.toDual m, mem_maximalElements_ofDual_iff.mpr hm, hle⟩
  exists_minimal_upperBounds_le {a b x} hx := by
    rw [← ofDual_preimage_pair a b, upperBounds_ofDual_preimage] at hx ⊢
    have hx' : OrderDual.ofDual x ∈ lowerBounds {OrderDual.ofDual a, OrderDual.ofDual b} := hx
    obtain ⟨m, hm, hle⟩ := IsSaturatedPoset.exists_le_maximal_lowerBounds hx'
    exact ⟨OrderDual.toDual m, mem_minimalElements_ofDual_iff.mpr hm, hle⟩

/-- `Pᵒᵈ` is a saturated poset if and only if `P` is a saturated poset. -/
theorem isSaturatedPoset_orderDual_iff : IsSaturatedPoset Pᵒᵈ ↔ IsSaturatedPoset P :=
  ⟨fun h ↦ @instIsSaturatedPosetOrderDual Pᵒᵈ _ h, fun _ ↦ inferInstance⟩

private lemma isSaturatedPoset_of_orderIso (e : P ≃o Q) [IsSaturatedPoset P] :
    IsSaturatedPoset Q where
  exists_le_maximal_lowerBounds {a b x} hx := by
    have hx' : e.symm x ∈ lowerBounds {e.symm a, e.symm b} := by
      intro y hy
      rcases hy with rfl | rfl
      · exact e.symm.monotone (hx (Set.mem_insert a {b}))
      · exact e.symm.monotone (hx (Set.mem_insert_of_mem a rfl))
    obtain ⟨m, hm, hle⟩ := IsSaturatedPoset.exists_le_maximal_lowerBounds hx'
    refine ⟨e m, ?_, by simpa only [e.apply_symm_apply] using e.monotone hle⟩
    have hmem : e m ∈ e '' maximalElements (lowerBounds {e.symm a, e.symm b}) := ⟨m, hm, rfl⟩
    rwa [image_maximalElements_orderIso, ← e.lowerBounds_image, Set.image_pair,
      e.apply_symm_apply, e.apply_symm_apply] at hmem
  exists_minimal_upperBounds_le {a b x} hx := by
    have hx' : e.symm x ∈ upperBounds {e.symm a, e.symm b} := by
      intro y hy
      rcases hy with rfl | rfl
      · exact e.symm.monotone (hx (Set.mem_insert a {b}))
      · exact e.symm.monotone (hx (Set.mem_insert_of_mem a rfl))
    obtain ⟨m, hm, hle⟩ := IsSaturatedPoset.exists_minimal_upperBounds_le hx'
    refine ⟨e m, ?_, by simpa only [e.apply_symm_apply] using e.monotone hle⟩
    have hmem : e m ∈ e '' minimalElements (upperBounds {e.symm a, e.symm b}) := ⟨m, hm, rfl⟩
    rwa [image_minimalElements_orderIso, ← e.upperBounds_image, Set.image_pair,
      e.apply_symm_apply, e.apply_symm_apply] at hmem

/-- Saturation of posets is preserved and reflected by order isomorphisms. -/
theorem OrderIso.isSaturatedPoset_iff (e : P ≃o Q) :
    IsSaturatedPoset P ↔ IsSaturatedPoset Q :=
  ⟨fun _ ↦ isSaturatedPoset_of_orderIso e, fun _ ↦ isSaturatedPoset_of_orderIso e.symm⟩

/-- Maximal lower bounds of pairs in `P × Q` factor componentwise as Cartesian products. -/
theorem maximalElements_lowerBounds_prod (a b : P × Q) :
    maximalElements (lowerBounds {a, b}) =
      maximalElements (lowerBounds {a.1, b.1}) ×ˢ maximalElements (lowerBounds {a.2, b.2}) := by
  ext m
  simp only [Set.mem_prod, mem_maximalElements_iff, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Prod.le_def]
  refine ⟨fun ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, hmax⟩ ↦ ⟨⟨⟨ha₁, hb₁⟩, fun q₁ ⟨hqa, hqb⟩ hmq ↦ ?_⟩,
      ⟨⟨ha₂, hb₂⟩, fun q₂ ⟨hqa, hqb⟩ hmq ↦ ?_⟩⟩,
    fun ⟨⟨⟨ha₁, hb₁⟩, hmax₁⟩, ⟨⟨ha₂, hb₂⟩, hmax₂⟩⟩ ↦
      ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, fun q ⟨⟨hqa₁, hqa₂⟩, ⟨hqb₁, hqb₂⟩⟩ ⟨hmq₁, hmq₂⟩ ↦
        Prod.ext (hmax₁ q.1 ⟨hqa₁, hqb₁⟩ hmq₁) (hmax₂ q.2 ⟨hqa₂, hqb₂⟩ hmq₂)⟩⟩
  · exact congrArg Prod.fst
      (hmax (q₁, m.2) ⟨⟨hqa, ha₂⟩, ⟨hqb, hb₂⟩⟩ ⟨hmq, le_rfl⟩)
  · exact congrArg Prod.snd
      (hmax (m.1, q₂) ⟨⟨ha₁, hqa⟩, ⟨hb₁, hqb⟩⟩ ⟨le_rfl, hmq⟩)

/-- Minimal upper bounds of pairs in `P × Q` factor componentwise as Cartesian products. -/
theorem minimalElements_upperBounds_prod (a b : P × Q) :
    minimalElements (upperBounds {a, b}) =
      minimalElements (upperBounds {a.1, b.1}) ×ˢ minimalElements (upperBounds {a.2, b.2}) := by
  ext m
  simp only [Set.mem_prod, mem_minimalElements_iff, mem_upperBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Prod.le_def]
  refine ⟨fun ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, hmin⟩ ↦ ⟨⟨⟨ha₁, hb₁⟩, fun q₁ ⟨hqa, hqb⟩ hqm ↦ ?_⟩,
      ⟨⟨ha₂, hb₂⟩, fun q₂ ⟨hqa, hqb⟩ hqm ↦ ?_⟩⟩,
    fun ⟨⟨⟨ha₁, hb₁⟩, hmin₁⟩, ⟨⟨ha₂, hb₂⟩, hmin₂⟩⟩ ↦
      ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, fun q ⟨⟨hqa₁, hqa₂⟩, ⟨hqb₁, hqb₂⟩⟩ ⟨hqm₁, hqm₂⟩ ↦
        Prod.ext (hmin₁ q.1 ⟨hqa₁, hqb₁⟩ hqm₁) (hmin₂ q.2 ⟨hqa₂, hqb₂⟩ hqm₂)⟩⟩
  · exact congrArg Prod.fst
      (hmin (q₁, m.2) ⟨⟨hqa, ha₂⟩, ⟨hqb, hb₂⟩⟩ ⟨hqm, le_rfl⟩)
  · exact congrArg Prod.snd
      (hmin (m.1, q₂) ⟨⟨ha₁, hqa⟩, ⟨hb₁, hqb⟩⟩ ⟨le_rfl, hqm⟩)

/-- The direct product `P × Q` of two saturated posets is saturated. -/
instance instIsSaturatedPosetProd [IsSaturatedPoset P] [IsSaturatedPoset Q] :
    IsSaturatedPoset (P × Q) where
  exists_le_maximal_lowerBounds {a b x} hx := by
    have ha : x ≤ a := hx (Set.mem_insert a {b})
    have hb : x ≤ b := hx (Set.mem_insert_of_mem a rfl)
    have hx₁ : x.1 ∈ lowerBounds {a.1, b.1} := by
      simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨ha.1, hb.1⟩
    have hx₂ : x.2 ∈ lowerBounds {a.2, b.2} := by
      simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨ha.2, hb.2⟩
    obtain ⟨m₁, hm₁, hle₁⟩ := IsSaturatedPoset.exists_le_maximal_lowerBounds hx₁
    obtain ⟨m₂, hm₂, hle₂⟩ := IsSaturatedPoset.exists_le_maximal_lowerBounds hx₂
    refine ⟨(m₁, m₂), ?_, ⟨hle₁, hle₂⟩⟩
    rw [maximalElements_lowerBounds_prod]
    exact ⟨hm₁, hm₂⟩
  exists_minimal_upperBounds_le {a b x} hx := by
    have ha : a ≤ x := hx (Set.mem_insert a {b})
    have hb : b ≤ x := hx (Set.mem_insert_of_mem a rfl)
    have hx₁ : x.1 ∈ upperBounds {a.1, b.1} := by
      simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨ha.1, hb.1⟩
    have hx₂ : x.2 ∈ upperBounds {a.2, b.2} := by
      simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨ha.2, hb.2⟩
    obtain ⟨m₁, hm₁, hle₁⟩ := IsSaturatedPoset.exists_minimal_upperBounds_le hx₁
    obtain ⟨m₂, hm₂, hle₂⟩ := IsSaturatedPoset.exists_minimal_upperBounds_le hx₂
    refine ⟨(m₁, m₂), ?_, ⟨hle₁, hle₂⟩⟩
    rw [minimalElements_upperBounds_prod]
    exact ⟨hm₁, hm₂⟩

/-- In a saturated poset with bottom element `⊥`, `maximalElements (lowerBounds {a, b})` is
nonempty for every `a, b : P`. -/
theorem maximalElements_lowerBounds_nonempty [OrderBot P] [IsSaturatedPoset P] (a b : P) :
    (maximalElements (lowerBounds {a, b})).Nonempty :=
  let ⟨m, hm, _⟩ := IsSaturatedPoset.exists_le_maximal_lowerBounds (bot_mem_lowerBounds {a, b})
  ⟨m, hm⟩

/-- In a saturated poset with top element `⊤`, `minimalElements (upperBounds {a, b})` is
nonempty for every `a, b : P`. -/
theorem minimalElements_upperBounds_nonempty [OrderTop P] [IsSaturatedPoset P] (a b : P) :
    (minimalElements (upperBounds {a, b})).Nonempty :=
  let ⟨m, hm, _⟩ := IsSaturatedPoset.exists_minimal_upperBounds_le (top_mem_upperBounds {a, b})
  ⟨m, hm⟩

end SaturatedCalculus

/-! ### Separation witnesses for saturated posets -/

section SaturatedSeparations

/-- The real line `ℝ` is a saturated poset via its linear lattice structure, yet satisfies neither
the ascending chain condition (`WellFoundedGT ℝ`) nor the descending chain condition
(`WellFoundedLT ℝ`), witnessed by `n ↦ (n : ℝ)` and `n ↦ -(n : ℝ)`. -/
theorem real_isSaturatedPoset_and_not_wellFounded :
    IsSaturatedPoset ℝ ∧ ¬ WellFoundedGT ℝ ∧ ¬ WellFoundedLT ℝ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro hgt
    obtain ⟨_, ⟨⟨n, rfl⟩, hmax⟩⟩ :=
      @exists_maximal_of_wellFoundedGT ℝ _ hgt (fun x : ℝ ↦ ∃ k : ℕ, x = (k : ℝ))
        ⟨0, 0, by simp⟩
    have hle : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      hmax ⟨n + 1, rfl⟩ (by exact_mod_cast Nat.le_succ n)
    exact Nat.not_succ_le_self n (by exact_mod_cast hle)
  · intro hlt
    obtain ⟨_, ⟨⟨n, rfl⟩, hmin⟩⟩ :=
      @exists_minimal_of_wellFoundedLT ℝ _ hlt (fun x : ℝ ↦ ∃ k : ℕ, x = -(k : ℝ))
        ⟨0, 0, by simp⟩
    have hle : -(n : ℝ) ≤ -((n + 1 : ℕ) : ℝ) :=
      hmin ⟨n + 1, rfl⟩ (neg_le_neg (by exact_mod_cast Nat.le_succ n))
    exact Nat.not_succ_le_self n (by exact_mod_cast neg_le_neg_iff.mp hle)

/-- Greechie's 20-element orthomodular poset `Greechie3x3` is a saturated poset (by finiteness)
that admits no compatible lattice structure. -/
theorem greechie3x3_isSaturatedPoset_and_not_lattice :
    IsSaturatedPoset Greechie3x3 ∧
      ¬ ∃ l : Lattice Greechie3x3,
        l.toPartialOrder = (inferInstance : PartialOrder Greechie3x3) :=
  ⟨inferInstance, Greechie3x3.not_exists_lattice⟩

/-- Bounded poset obtained by adjoining two incomparable upper bounds `leftTop` and `rightTop`
above the natural-number chain `nat n` together with a global top element `top`. -/
inductive NatTwoTops : Type
  /-- Element `n` along the infinite ascending chain `ℕ`. -/
  | nat (n : ℕ)
  /-- Left incomparable upper bound of the `ℕ`-chain. -/
  | leftTop
  /-- Right incomparable upper bound of the `ℕ`-chain. -/
  | rightTop
  /-- Global top element `⊤`. -/
  | top
  deriving DecidableEq

namespace NatTwoTops

/-- Partial order on `Order.NatTwoTops` ordering `nat m ≤ nat n ↔ m ≤ n`, placing every `nat n`
below both `leftTop` and `rightTop`, leaving `leftTop` and `rightTop` incomparable, and placing
every element below `top`. -/
instance instPartialOrder : PartialOrder NatTwoTops where
  le
    | .nat m, .nat n => m ≤ n
    | .nat _, .leftTop => True
    | .nat _, .rightTop => True
    | _, .top => True
    | .leftTop, .leftTop => True
    | .rightTop, .rightTop => True
    | _, _ => False
  le_refl x := by cases x <;> simp
  le_trans x y z := by
    cases x <;> cases y <;> cases z
    all_goals
      try exact fun _ _ ↦ trivial
      try exact False.elim
      try exact fun _ h ↦ False.elim h
    exact Nat.le_trans
  le_antisymm x y := by
    cases x <;> cases y
    all_goals
      try exact fun _ _ ↦ rfl
      try exact False.elim
      try exact fun _ h ↦ False.elim h
    exact fun h₁ h₂ ↦ congrArg nat (Nat.le_antisymm h₁ h₂)

/-- Bounded order on `Order.NatTwoTops` with `⊥ = nat 0` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder NatTwoTops where
  bot := .nat 0
  bot_le x := by
    cases x with
    | nat n => exact Nat.zero_le n
    | leftTop | rightTop | top => trivial
  top := .top
  le_top x := by cases x <;> trivial

@[simp, grind =]
theorem nat_le_nat_iff {m n : ℕ} : nat m ≤ nat n ↔ m ≤ n := Iff.rfl

@[simp]
theorem nat_le_leftTop (n : ℕ) : nat n ≤ leftTop := trivial

@[simp]
theorem nat_le_rightTop (n : ℕ) : nat n ≤ rightTop := trivial

/-- An element of `NatTwoTops` lies below both `leftTop` and `rightTop` iff it is of the form
`nat n`. -/
theorem lowerBounds_leftTop_rightTop :
    lowerBounds ({leftTop, rightTop} : Set NatTwoTops) = Set.range nat := by
  ext x
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Set.mem_range]
  cases x with
  | nat n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ ⟨trivial, trivial⟩⟩
  | leftTop => exact ⟨fun ⟨_, h⟩ ↦ False.elim h, fun ⟨_, h⟩ ↦ nomatch h⟩
  | rightTop => exact ⟨fun ⟨h, _⟩ ↦ False.elim h, fun ⟨_, h⟩ ↦ nomatch h⟩
  | top => exact ⟨fun ⟨h, _⟩ ↦ False.elim h, fun ⟨_, h⟩ ↦ nomatch h⟩

end NatTwoTops

/-- In `Order.NatTwoTops`, the binary lower cone `lowerBounds {leftTop, rightTop}` equals the
infinite ascending chain `Set.range NatTwoTops.nat` and therefore has no maximal elements. -/
theorem maximalElements_lowerBounds_natTwoTops_empty :
    maximalElements (lowerBounds ({NatTwoTops.leftTop, NatTwoTops.rightTop} : Set NatTwoTops)) =
      ∅ := by
  rw [NatTwoTops.lowerBounds_leftTop_rightTop]
  ext x
  simp only [mem_maximalElements_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨n, rfl⟩ hmax
  have heq := hmax (NatTwoTops.nat (n + 1)) ⟨n + 1, rfl⟩ (Nat.le_succ n)
  exact Nat.succ_ne_self n (NatTwoTops.nat.inj heq)

/-- The bounded poset `Order.NatTwoTops` is not saturated. -/
theorem not_isSaturatedPoset_natTwoTops : ¬ IsSaturatedPoset NatTwoTops := by
  intro h
  obtain ⟨m, hm⟩ :=
    @maximalElements_lowerBounds_nonempty NatTwoTops _ _ h NatTwoTops.leftTop NatTwoTops.rightTop
  rw [maximalElements_lowerBounds_natTwoTops_empty] at hm
  exact hm

end SaturatedSeparations

/-! ### Galois cone closure identities -/

section GaloisConeClosure

variable {P : Type*} [Preorder P]

/-- Galois triple-cone closure identity for lower bounds: `L(U(L(s))) = L(s)`. -/
@[simp, grind =]
theorem lowerBounds_upperBounds_lowerBounds (s : Set P) :
    lowerBounds (upperBounds (lowerBounds s)) = lowerBounds s :=
  Set.Subset.antisymm (lowerBounds_mono_set (subset_upperBounds_lowerBounds s))
    (subset_lowerBounds_upperBounds (lowerBounds s))

/-- Galois triple-cone closure identity for upper bounds: `U(L(U(s))) = U(s)`. -/
@[simp, grind =]
theorem upperBounds_lowerBounds_upperBounds (s : Set P) :
    upperBounds (lowerBounds (upperBounds s)) = upperBounds s :=
  Set.Subset.antisymm (upperBounds_mono_set (subset_lowerBounds_upperBounds s))
    (subset_upperBounds_lowerBounds (upperBounds s))

end GaloisConeClosure

/-! ### Larmerová–Rachůnek modular posets -/

/-- A partially ordered set `P` is a *modular poset* (in the sense of Larmerová and Rachůnek) if
whenever `x ≤ z`, the binary cone identity `L(U(x, y) ∪ {z}) = L(U({x} ∪ L(y, z)))` holds for
every `y : P`. -/
class IsModularPoset (P : Type*) [PartialOrder P] : Prop where
  /-- Larmerová–Rachůnek modular law: `x ≤ z` implies
  `lowerBounds (upperBounds {x, y} ∪ {z}) = lowerBounds (upperBounds ({x} ∪ lowerBounds {y, z}))`.
-/
  lowerBounds_upperBounds_union_singleton_of_le :
    ∀ ⦃x y z : P⦄, x ≤ z →
      lowerBounds (upperBounds {x, y} ∪ {z}) = lowerBounds (upperBounds ({x} ∪ lowerBounds {y, z}))

section ModularPosetCalculus

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

variable (P) in
/-- Definitional unfolding of `Order.IsModularPoset`. -/
theorem isModularPoset_def :
    IsModularPoset P ↔
      ∀ ⦃x y z : P⦄, x ≤ z →
        lowerBounds (upperBounds {x, y} ∪ {z}) =
          lowerBounds (upperBounds ({x} ∪ lowerBounds {y, z})) :=
  ⟨fun h ↦ h.lowerBounds_upperBounds_union_singleton_of_le, fun h ↦ ⟨h⟩⟩

@[grind =]
theorem isModularPoset_iff :
    IsModularPoset P ↔
      ∀ x y z : P, x ≤ z →
        lowerBounds (upperBounds {x, y} ∪ {z}) =
          lowerBounds (upperBounds ({x} ∪ lowerBounds {y, z})) :=
  ⟨fun h _ _ _ hxz ↦ h.lowerBounds_upperBounds_union_singleton_of_le hxz,
    fun h ↦ ⟨fun _ _ _ hxz ↦ h _ _ _ hxz⟩⟩

/-- Dual upper-cone modular law: in a modular poset, `x ≤ z` implies
`U({x} ∪ L(y, z)) = U(L(U(x, y) ∪ {z}))`. -/
theorem IsModularPoset.upperBounds_singleton_union_lowerBounds_of_le [IsModularPoset P]
    {x y z : P} (h : x ≤ z) :
    upperBounds ({x} ∪ lowerBounds {y, z}) =
      upperBounds (lowerBounds (upperBounds {x, y} ∪ {z})) := by
  have hlow :=
    congrArg upperBounds (IsModularPoset.lowerBounds_upperBounds_union_singleton_of_le (y := y) h)
  rwa [upperBounds_lowerBounds_upperBounds, eq_comm] at hlow

/-- Characterization of `PaperLib.Order.IsModularPoset` via the dual upper-cone identity. -/
theorem isModularPoset_iff_upperBounds :
    IsModularPoset P ↔
      ∀ ⦃x y z : P⦄, x ≤ z →
        upperBounds ({x} ∪ lowerBounds {y, z}) =
          upperBounds (lowerBounds (upperBounds {x, y} ∪ {z})) := by
  refine ⟨fun _ _ _ _ h ↦ IsModularPoset.upperBounds_singleton_union_lowerBounds_of_le h,
    fun h ↦ ⟨fun x y z hxz ↦ ?_⟩⟩
  have hup := congrArg lowerBounds (h (y := y) hxz)
  rwa [lowerBounds_upperBounds_lowerBounds, eq_comm] at hup

/-- The opposite poset `Pᵒᵈ` of a modular poset `P` is modular. -/
instance instIsModularPosetOrderDual [IsModularPoset P] : IsModularPoset Pᵒᵈ where
  lowerBounds_upperBounds_union_singleton_of_le {x y z} hxz := by
    have hzx : OrderDual.ofDual z ≤ OrderDual.ofDual x := hxz
    have hdual := IsModularPoset.upperBounds_singleton_union_lowerBounds_of_le
      (y := OrderDual.ofDual y) hzx
    have hlhs : lowerBounds (upperBounds ({x, y} : Set Pᵒᵈ) ∪ {z}) =
        OrderDual.ofDual ⁻¹' upperBounds ({OrderDual.ofDual z} ∪
          lowerBounds {OrderDual.ofDual y, OrderDual.ofDual x}) := by
      have hp : ({x, y} : Set Pᵒᵈ) =
          OrderDual.ofDual ⁻¹' {OrderDual.ofDual x, OrderDual.ofDual y} :=
        (ofDual_preimage_pair x y).symm
      have hs : ({z} : Set Pᵒᵈ) = OrderDual.ofDual ⁻¹' {OrderDual.ofDual z} := rfl
      rw [hp, hs, upperBounds_ofDual_preimage, ← Set.preimage_union, lowerBounds_ofDual_preimage,
        Set.union_comm, Set.pair_comm (OrderDual.ofDual x)]
    have hrhs : lowerBounds (upperBounds (({x} : Set Pᵒᵈ) ∪ lowerBounds {y, z})) =
        OrderDual.ofDual ⁻¹' upperBounds (lowerBounds
          (upperBounds {OrderDual.ofDual z, OrderDual.ofDual y} ∪ {OrderDual.ofDual x})) := by
      have hp : ({y, z} : Set Pᵒᵈ) =
          OrderDual.ofDual ⁻¹' {OrderDual.ofDual y, OrderDual.ofDual z} :=
        (ofDual_preimage_pair y z).symm
      have hs : ({x} : Set Pᵒᵈ) = OrderDual.ofDual ⁻¹' {OrderDual.ofDual x} := rfl
      rw [hp, hs, lowerBounds_ofDual_preimage, ← Set.preimage_union, upperBounds_ofDual_preimage,
        lowerBounds_ofDual_preimage, Set.union_comm, Set.pair_comm (OrderDual.ofDual y)]
    rw [hlhs, hrhs, hdual]

/-- `Pᵒᵈ` is a modular poset if and only if `P` is a modular poset. -/
theorem isModularPoset_orderDual_iff : IsModularPoset Pᵒᵈ ↔ IsModularPoset P :=
  ⟨fun h ↦ @instIsModularPosetOrderDual Pᵒᵈ _ h, fun _ ↦ inferInstance⟩

private lemma isModularPoset_of_orderIso (e : P ≃o Q) [IsModularPoset P] :
    IsModularPoset Q where
  lowerBounds_upperBounds_union_singleton_of_le {x y z} hxz := by
    have hlow := congrArg (e '' ·)
      (IsModularPoset.lowerBounds_upperBounds_union_singleton_of_le
        (y := e.symm y) (e.symm.monotone hxz))
    simpa only [← e.lowerBounds_image, ← e.upperBounds_image, Set.image_union, Set.image_pair,
      Set.image_singleton, e.apply_symm_apply] using hlow

/-- Modularity of posets is preserved and reflected by order isomorphisms. -/
theorem OrderIso.isModularPoset_iff (e : P ≃o Q) :
    IsModularPoset P ↔ IsModularPoset Q :=
  ⟨fun _ ↦ isModularPoset_of_orderIso e, fun _ ↦ isModularPoset_of_orderIso e.symm⟩

private lemma lattice_lowerBounds_upperBounds_union_singleton {L : Type*} [Lattice L]
    (x y z : L) :
    lowerBounds (upperBounds {x, y} ∪ {z}) = Set.Iic ((x ⊔ y) ⊓ z) := by
  rw [lowerBounds_union, isLUB_pair.upperBounds_eq, isLeast_Ici.lowerBounds_eq,
    lowerBounds_singleton]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_Iic, le_inf_iff]

private lemma lattice_lowerBounds_upperBounds_singleton_union_lowerBounds {L : Type*} [Lattice L]
    (x y z : L) :
    lowerBounds (upperBounds ({x} ∪ lowerBounds {y, z})) = Set.Iic (x ⊔ (y ⊓ z)) := by
  have hup : upperBounds ({x} ∪ lowerBounds {y, z}) = Set.Ici (x ⊔ (y ⊓ z)) := by
    rw [upperBounds_union, upperBounds_singleton, isGLB_pair.lowerBounds_eq, upperBounds_Iic]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_Ici, sup_le_iff]
  rw [hup, isLeast_Ici.lowerBounds_eq]

/-- A lattice `L` is a modular poset (in the sense of Larmerová and Rachůnek) if and only if it is
a modular lattice (`IsModularLattice L`). -/
theorem isModularPoset_iff_isModularLattice {L : Type*} [Lattice L] :
    IsModularPoset L ↔ IsModularLattice L := by
  refine ⟨fun h ↦ ⟨fun {x} y {z} hxz ↦ ?_⟩, fun h ↦ ⟨fun {x y z} hxz ↦ ?_⟩⟩
  · have heq := h.lowerBounds_upperBounds_union_singleton_of_le (y := y) hxz
    rw [lattice_lowerBounds_upperBounds_union_singleton,
      lattice_lowerBounds_upperBounds_singleton_union_lowerBounds] at heq
    have hmem : (x ⊔ y) ⊓ z ∈ Set.Iic (x ⊔ (y ⊓ z)) := heq ▸ Set.self_mem_Iic
    exact Set.mem_Iic.mp hmem
  · rw [lattice_lowerBounds_upperBounds_union_singleton,
      lattice_lowerBounds_upperBounds_singleton_union_lowerBounds]
    exact congrArg Set.Iic (@sup_inf_assoc_of_le L _ h x y z hxz)

/-- Every modular lattice is a modular poset. -/
instance (priority := 100) instIsModularPosetOfIsModularLattice {L : Type*} [Lattice L]
    [IsModularLattice L] : IsModularPoset L :=
  isModularPoset_iff_isModularLattice.mpr inferInstance

/-- The six-element benzene ortholattice `BenzeneO6` is not a modular poset. -/
theorem not_isModularPoset_benzeneO6 : ¬ IsModularPoset BenzeneO6 := by
  intro h
  have hmod : IsModularLattice BenzeneO6 := isModularPoset_iff_isModularLattice.mp h
  apply Ortholattice.not_orthomodular_benzeneO6
  intro x y hxy
  have hassoc := @sup_inf_assoc_of_le BenzeneO6 _ hmod x xᶜ y hxy
  rwa [Ortholattice.sup_compl_eq_top, top_inf_eq, inf_comm] at hassoc

/-- Greechie's 20-element orthomodular poset `PaperLib.Greechie3x3` is not a modular poset,
witnessed by `atom 0 0 ≤ coatom 1 2` with middle element `atom 1 1`. -/
theorem not_isModularPoset_greechie3x3 : ¬ IsModularPoset Greechie3x3 := by
  intro h
  have hxz : Greechie3x3.atom 0 0 ≤ Greechie3x3.coatom 1 2 := by decide
  have heq := h.lowerBounds_upperBounds_union_singleton_of_le (y := Greechie3x3.atom 1 1) hxz
  have hlub : IsLUB {Greechie3x3.atom 0 0, Greechie3x3.atom 1 1} (Greechie3x3.coatom 2 2) :=
    Greechie3x3.isLUB_atom_pair_of_ne (by decide) (by decide)
  have hmem_lhs : Greechie3x3.atom 0 1 ∈
      lowerBounds (upperBounds {Greechie3x3.atom 0 0, Greechie3x3.atom 1 1} ∪
        {Greechie3x3.coatom 1 2}) := by
    rw [lowerBounds_union, hlub.upperBounds_eq, isLeast_Ici.lowerBounds_eq, lowerBounds_singleton]
    exact ⟨by decide, by decide⟩
  rw [heq] at hmem_lhs
  have hglb : IsGLB {Greechie3x3.atom 1 1, Greechie3x3.coatom 1 2} ⊥ :=
    Greechie3x3.isGLB_atom_coatom_of_not_le (by decide)
  have hup : Greechie3x3.atom 0 0 ∈
      upperBounds ({Greechie3x3.atom 0 0} ∪
        lowerBounds {Greechie3x3.atom 1 1, Greechie3x3.coatom 1 2}) := by
    rw [hglb.lowerBounds_eq]
    rintro w (rfl | hw)
    · exact le_rfl
    · exact (le_bot_iff.mp (Set.mem_Iic.mp hw)).symm ▸ bot_le
  have hle : Greechie3x3.atom 0 1 ≤ Greechie3x3.atom 0 0 := hmem_lhs hup
  exact absurd hle (by decide)

end ModularPosetCalculus

/-! ### Larmerová–Rachůnek distributive posets -/

/-- A partially ordered set `P` is a *distributive poset* (in the sense of Larmerová and Rachůnek)
if `L(U(x, y) ∪ {z}) = L(U(L(x, z) ∪ L(y, z)))` holds for all `x, y, z : P`. -/
class IsDistributivePoset (P : Type*) [PartialOrder P] : Prop where
  /-- Larmerová–Rachůnek distributive law:
  `lowerBounds (upperBounds {x, y} ∪ {z}) =
    lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}))`. -/
  lowerBounds_upperBounds_union_singleton :
    ∀ x y z : P,
      lowerBounds (upperBounds {x, y} ∪ {z}) =
        lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}))

section DistributivePosetCalculus

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

variable (P) in
/-- Definitional unfolding of `PaperLib.Order.IsDistributivePoset`. -/
theorem isDistributivePoset_def :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        lowerBounds (upperBounds {x, y} ∪ {z}) =
          lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) :=
  ⟨fun h ↦ h.lowerBounds_upperBounds_union_singleton, fun h ↦ ⟨h⟩⟩

@[grind =]
theorem isDistributivePoset_iff :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        lowerBounds (upperBounds {x, y} ∪ {z}) =
          lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) :=
  isDistributivePoset_def P

/-- Every distributive poset is a modular poset. -/
instance (priority := 100) instIsModularPosetOfIsDistributivePoset [IsDistributivePoset P] :
    IsModularPoset P where
  lowerBounds_upperBounds_union_singleton_of_le {x y z} hxz := by
    rw [IsDistributivePoset.lowerBounds_upperBounds_union_singleton x y z]
    have hup : upperBounds (lowerBounds {x, z}) = upperBounds {x} := by
      ext u
      simp only [mem_upperBounds, mem_lowerBounds, Set.mem_singleton_iff, forall_eq,
        Set.mem_insert_iff, forall_eq_or_imp]
      exact ⟨fun hu ↦ hu x ⟨le_rfl, hxz⟩, fun hxu t ⟨htx, _⟩ ↦ htx.trans hxu⟩
    rw [upperBounds_union, hup, ← upperBounds_union]

/-- Self-dual upper-cone distributive law (Larmerová–Rachůnek): in a distributive poset,
`U({x} ∪ L(y, z)) = U(L(U(x, y) ∪ U(x, z)))` holds for all `x, y, z : P`. -/
theorem IsDistributivePoset.upperBounds_singleton_union_lowerBounds [IsDistributivePoset P]
    (x y z : P) :
    upperBounds ({x} ∪ lowerBounds {y, z}) =
      upperBounds (lowerBounds (upperBounds {x, y} ∪ upperBounds {x, z})) := by
  refine Set.Subset.antisymm (fun u hu w hw ↦ ?_) (upperBounds_mono_set fun t ht v hv ↦ ?_)
  · have hxu : x ≤ u := hu (Or.inl (Set.mem_singleton x))
    have hyzu : ∀ t ∈ lowerBounds {y, z}, t ≤ u := fun t ht ↦ hu (Or.inr ht)
    have hw_xy : ∀ v ∈ upperBounds {x, y}, w ≤ v := fun v hv ↦ hw (Or.inl hv)
    have hw_xz : ∀ v ∈ upperBounds {x, z}, w ≤ v := fun v hv ↦ hw (Or.inr hv)
    have hu_xyz : u ∈ upperBounds (lowerBounds {x, y} ∪ lowerBounds {z, y}) := by
      rintro t (ht | ht)
      · exact (ht (Set.mem_insert x {y})).trans hxu
      · rw [Set.pair_comm] at ht
        exact hyzu t ht
    have hyw_le_u : ∀ t ∈ lowerBounds {y, w}, t ≤ u := by
      intro t ht
      have ht_mem : t ∈ lowerBounds (upperBounds {x, z} ∪ {y}) := by
        rintro v (hv | hv)
        · exact (ht (Set.mem_insert_of_mem y rfl)).trans (hw_xz v hv)
        · rw [Set.mem_singleton_iff.mp hv]
          exact ht (Set.mem_insert y {w})
      rw [IsDistributivePoset.lowerBounds_upperBounds_union_singleton x z y] at ht_mem
      exact ht_mem hu_xyz
    have hu_xwy : u ∈ upperBounds (lowerBounds {x, w} ∪ lowerBounds {y, w}) := by
      rintro t (ht | ht)
      · exact (ht (Set.mem_insert x {w})).trans hxu
      · exact hyw_le_u t ht
    have hw_mem : w ∈ lowerBounds (upperBounds {x, y} ∪ {w}) := by
      rintro v (hv | hv)
      · exact hw_xy v hv
      · rw [Set.mem_singleton_iff.mp hv]
    rw [IsDistributivePoset.lowerBounds_upperBounds_union_singleton x y w] at hw_mem
    exact hw_mem hu_xwy
  · rcases ht with rfl | ht
    · rcases hv with hv | hv
      · exact hv (Set.mem_insert t {y})
      · exact hv (Set.mem_insert t {z})
    · rcases hv with hv | hv
      · exact (ht (Set.mem_insert y {z})).trans (hv (Set.mem_insert_of_mem x rfl))
      · exact (ht (Set.mem_insert_of_mem y rfl)).trans (hv (Set.mem_insert_of_mem x rfl))

private lemma isDistributivePoset_orderDual_of_upperBounds
    (h : ∀ x y z : P,
      upperBounds ({x} ∪ lowerBounds {y, z}) =
        upperBounds (lowerBounds (upperBounds {x, y} ∪ upperBounds {x, z}))) :
    IsDistributivePoset Pᵒᵈ where
  lowerBounds_upperBounds_union_singleton x y z := by
    have hdual := h (OrderDual.ofDual z) (OrderDual.ofDual x) (OrderDual.ofDual y)
    have hlhs : lowerBounds (upperBounds ({x, y} : Set Pᵒᵈ) ∪ {z}) =
        OrderDual.ofDual ⁻¹' upperBounds ({OrderDual.ofDual z} ∪
          lowerBounds {OrderDual.ofDual x, OrderDual.ofDual y}) := by
      have hp : ({x, y} : Set Pᵒᵈ) =
          OrderDual.ofDual ⁻¹' {OrderDual.ofDual x, OrderDual.ofDual y} :=
        (ofDual_preimage_pair x y).symm
      have hs : ({z} : Set Pᵒᵈ) = OrderDual.ofDual ⁻¹' {OrderDual.ofDual z} := rfl
      rw [hp, hs, upperBounds_ofDual_preimage, ← Set.preimage_union, lowerBounds_ofDual_preimage,
        Set.union_comm]
    have hrhs : lowerBounds (upperBounds (lowerBounds ({x, z} : Set Pᵒᵈ) ∪ lowerBounds {y, z})) =
        OrderDual.ofDual ⁻¹' upperBounds (lowerBounds
          (upperBounds {OrderDual.ofDual z, OrderDual.ofDual x} ∪
            upperBounds {OrderDual.ofDual z, OrderDual.ofDual y})) := by
      have hp₁ : ({x, z} : Set Pᵒᵈ) =
          OrderDual.ofDual ⁻¹' {OrderDual.ofDual x, OrderDual.ofDual z} :=
        (ofDual_preimage_pair x z).symm
      have hp₂ : ({y, z} : Set Pᵒᵈ) =
          OrderDual.ofDual ⁻¹' {OrderDual.ofDual y, OrderDual.ofDual z} :=
        (ofDual_preimage_pair y z).symm
      rw [hp₁, hp₂, lowerBounds_ofDual_preimage, lowerBounds_ofDual_preimage, ← Set.preimage_union,
        upperBounds_ofDual_preimage, lowerBounds_ofDual_preimage,
        Set.pair_comm (OrderDual.ofDual x), Set.pair_comm (OrderDual.ofDual y)]
    rw [hlhs, hrhs, hdual]

/-- The opposite poset `Pᵒᵈ` of a distributive poset `P` is distributive. -/
instance instIsDistributivePosetOrderDual [IsDistributivePoset P] :
    IsDistributivePoset Pᵒᵈ :=
  isDistributivePoset_orderDual_of_upperBounds
    IsDistributivePoset.upperBounds_singleton_union_lowerBounds

/-- `Pᵒᵈ` is a distributive poset if and only if `P` is a distributive poset. -/
theorem isDistributivePoset_orderDual_iff :
    IsDistributivePoset Pᵒᵈ ↔ IsDistributivePoset P :=
  ⟨fun h ↦ @instIsDistributivePosetOrderDual Pᵒᵈ _ h, fun _ ↦ inferInstance⟩

/-- Characterization of `PaperLib.Order.IsDistributivePoset` via the dual upper-cone identity. -/
theorem isDistributivePoset_iff_upperBounds :
    IsDistributivePoset P ↔
      ∀ x y z : P,
        upperBounds ({x} ∪ lowerBounds {y, z}) =
          upperBounds (lowerBounds (upperBounds {x, y} ∪ upperBounds {x, z})) :=
  ⟨fun _ ↦ IsDistributivePoset.upperBounds_singleton_union_lowerBounds,
    fun h ↦ isDistributivePoset_orderDual_iff.mp (isDistributivePoset_orderDual_of_upperBounds h)⟩

private lemma isDistributivePoset_of_orderIso (e : P ≃o Q) [IsDistributivePoset P] :
    IsDistributivePoset Q where
  lowerBounds_upperBounds_union_singleton x y z := by
    have hlow := congrArg (e '' ·)
      (IsDistributivePoset.lowerBounds_upperBounds_union_singleton
        (e.symm x) (e.symm y) (e.symm z))
    simpa only [← e.lowerBounds_image, ← e.upperBounds_image, Set.image_union, Set.image_pair,
      Set.image_singleton, e.apply_symm_apply] using hlow

/-- Distributivity of posets is preserved and reflected by order isomorphisms. -/
theorem OrderIso.isDistributivePoset_iff (e : P ≃o Q) :
    IsDistributivePoset P ↔ IsDistributivePoset Q :=
  ⟨fun _ ↦ isDistributivePoset_of_orderIso e, fun _ ↦ isDistributivePoset_of_orderIso e.symm⟩

private lemma lattice_lowerBounds_upperBounds_lowerBounds_union {L : Type*} [Lattice L]
    (x y z : L) :
    lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) =
      Set.Iic ((x ⊓ z) ⊔ (y ⊓ z)) := by
  have hup : upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) =
      Set.Ici ((x ⊓ z) ⊔ (y ⊓ z)) := by
    rw [upperBounds_union, isGLB_pair.lowerBounds_eq, isGLB_pair.lowerBounds_eq,
      upperBounds_Iic, upperBounds_Iic]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_Ici, sup_le_iff]
  rw [hup, isLeast_Ici.lowerBounds_eq]

/-- A lattice `L` is a distributive poset (in the sense of Larmerová and Rachůnek) if and only if
`(x ⊔ y) ⊓ z ≤ (x ⊓ z) ⊔ (y ⊓ z)` holds for all `x, y, z : L`. -/
theorem isDistributivePoset_iff_inf_sup_le {L : Type*} [Lattice L] :
    IsDistributivePoset L ↔ ∀ x y z : L, (x ⊔ y) ⊓ z ≤ (x ⊓ z) ⊔ (y ⊓ z) := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ⟨fun x y z ↦ ?_⟩⟩
  · have heq := h.lowerBounds_upperBounds_union_singleton x y z
    rw [lattice_lowerBounds_upperBounds_union_singleton,
      lattice_lowerBounds_upperBounds_lowerBounds_union] at heq
    have hmem : (x ⊔ y) ⊓ z ∈ Set.Iic ((x ⊓ z) ⊔ (y ⊓ z)) := heq ▸ Set.self_mem_Iic
    exact Set.mem_Iic.mp hmem
  · rw [lattice_lowerBounds_upperBounds_union_singleton,
      lattice_lowerBounds_upperBounds_lowerBounds_union]
    exact congrArg Set.Iic
      (le_antisymm (h x y z)
        (sup_le (inf_le_inf_right z le_sup_left) (inf_le_inf_right z le_sup_right)))

/-- Every distributive lattice is a distributive poset. -/
instance (priority := 100) instIsDistributivePosetOfDistribLattice {L : Type*}
    [DistribLattice L] : IsDistributivePoset L :=
  isDistributivePoset_iff_inf_sup_le.mpr fun x y z ↦ (inf_sup_right x y z).le

end DistributivePosetCalculus

end Order

end PaperLib
