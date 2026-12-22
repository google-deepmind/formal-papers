module

public import PaperLib.Order.UpperLower.CompactPoset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.Disjoint

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Height Layers, KLYM Posets, and Sperner Posets

Strict point height (`Order.strictPointHeight`), strict-height antichain layers
(`Order.heightLayer`), maximum height-layer cardinality (`Order.maxHeightLayerCard`), Sperner
posets (`Order.IsSpernerPoset`) and Kleitman–Lubell–Yamamoto–Meshalkin (KLYM) posets
(`Order.IsKlymPoset`, Daykin–Frankl 1983), the automorphism-transitive layer and full-height chain
criterion (`Order.isKlymPoset_of_exists_chain_of_forall_exists_orderIso`), subadditivity of
antichain width across finite subposet unions (`Order.antichainWidth_subtype_le_add`,
`Order.antichainWidth_subtype_le_sum_biUnion`), the Boolean hypercube specialization (`Finset α`),
and strict separation witnesses (`IsKlymPoset ⊊ IsSpernerPoset ⊊ PartialOrder`).

## Main declarations

- `Order.strictPointHeight`, `Order.strictPointHeight_eq_strictPointDepth_toDual`,
  `Order.le_strictPointHeight_of_strictMono`, `Order.exists_strictMono_lt_strictPointHeight`,
  `Order.strictPointHeight_eq_iff`, `Order.strictPointHeight_eq_zero_iff_isMin`,
  `Order.strictPointHeight_monotone`, `Order.strictPointHeight_strict_mono`,
  `Order.strictPointHeight_lt_card`, `Order.strictPointHeight_le_card`,
  `OrderIso.strictPointHeight_apply`, `Order.strictPointHeight_inl`,
  `Order.strictPointHeight_inr`: strict point height, duality with `Order.strictPointDepth`, chain
  attainment, monotonicity, and invariance under order isomorphisms and disjoint-union inclusions.
- `Order.heightLayer`, `Order.isAntichain_heightLayer`, `Order.disjoint_heightLayer`,
  `Order.biUnion_range_heightLayer_eq_univ`, `Order.heightLayer_eq_empty_of_card_le`,
  `Order.card_heightLayer_strictPointHeight_pos`, `Order.card_heightLayer_le_antichainWidth`,
  `OrderIso.card_heightLayer_eq`, `Order.maxHeightLayerCard`,
  `Order.card_heightLayer_le_maxHeightLayerCard`, `Order.maxHeightLayerCard_le_antichainWidth`,
  `Order.exists_heightLayer_card_eq_maxHeightLayerCard`, `OrderIso.maxHeightLayerCard_eq`:
  strict-height antichain layers and maximum layer cardinality.
- `Order.IsSpernerPoset`, `Order.antichainWidth_eq_maxHeightLayerCard`,
  `OrderIso.isSpernerPoset_iff`, `Order.IsKlymPoset`, `OrderIso.isKlymPoset_iff`,
  `Order.IsKlymPoset.sum_inv_card_heightLayer_le_one_of_semifield`,
  `Order.IsKlymPoset.sum_card_inter_heightLayer_div_le_one`,
  `Order.antichainWidth_eq_maxHeightLayerCard_of_isKlymPoset`,
  `Order.IsKlymPoset.toIsSpernerPoset`: Sperner and KLYM poset classes, semifield and slice-density
  transfers, and proof that every KLYM poset is a Sperner poset.
- `Order.isKlymPoset_of_exists_chain_of_forall_exists_orderIso`: automorphism-transitive height
  layers together with a chain hitting every nonempty height layer imply `Order.IsKlymPoset`.
- `Order.antichainWidth_subtype_le_add`, `Order.antichainWidth_subtype_le_sum_biUnion`:
  subadditivity of `Order.antichainWidth` across binary and indexed finite subposet unions.
- `Finset.strictPointHeight_eq_card`, `Finset.heightLayer_eq_powersetCard_univ`,
  `Finset.card_heightLayer_eq_choose`, `Finset.maxHeightLayerCard_eq_choose_half`,
  `Finset.instIsKlymPoset`, `Finset.antichainWidth_eq_choose_half`: Boolean lattice height layers,
  KLYM instance, and Sperner's theorem for `Order.antichainWidth (Finset α)`.
- `Order.isKlymPoset_bool_prod`, `Order.isSpernerPoset_bool_sum_unit`,
  `Order.not_isKlymPoset_bool_sum_unit`, `Order.not_isSpernerPoset_withBot_sum_withTop_two`:
  automorphism-criterion witness and nontrivial separation witnesses for
  `IsKlymPoset ⊊ IsSpernerPoset ⊊ PartialOrder`.

## References

* Kada Williams, *The Width of a Ball in a Hypercube*, arXiv:2403.09943 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped NNRat

namespace Order

/-! ### Strict point height -/

section StrictPointHeight

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- The strict point height of `x` in a finite partial order `P`: the maximum length of a strictly
ascending chain in `Set.Iio x`. -/
noncomputable def strictPointHeight (x : P) : ℕ :=
  sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, f i < x) ∧ StrictMono f}

/-- Definitional characterization of `Order.strictPointHeight`. -/
theorem strictPointHeight_def (x : P) :
    strictPointHeight x =
      sSup {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, f i < x) ∧ StrictMono f} := rfl

private lemma strictPointHeight_set_nonempty (x : P) :
    {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, f i < x) ∧ StrictMono f}.Nonempty :=
  ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

private lemma strictPointHeight_set_bddAbove (x : P) :
    BddAbove {m : ℕ | m ≤ Fintype.card P ∧ ∃ f : Fin m → P, (∀ i, f i < x) ∧ StrictMono f} :=
  ⟨Fintype.card P, fun _ hm ↦ hm.1⟩

/-- `Order.strictPointHeight x` equals `Order.strictPointDepth` in the dual poset `Pᵒᵈ`. -/
@[grind =] theorem strictPointHeight_eq_strictPointDepth_toDual (x : P) :
    strictPointHeight x = strictPointDepth (OrderDual.toDual x) := by
  rw [strictPointHeight_def, strictPointDepth_def]
  congr 1
  ext m
  refine ⟨fun ⟨hm, f, hlt, hf⟩ ↦ ⟨by simpa using hm, fun i ↦ OrderDual.toDual (f i.rev),
      fun i ↦ hlt i.rev, fun i j hij ↦ hf (Fin.rev_lt_rev.mpr hij)⟩,
    fun ⟨hm, g, hlt, hg⟩ ↦ ⟨by simpa using hm, fun i ↦ OrderDual.ofDual (g i.rev),
      fun i ↦ hlt i.rev, fun i j hij ↦ hg (Fin.rev_lt_rev.mpr hij)⟩⟩

/-- Every strictly monotone chain of length `m` strictly below `x` gives
`m ≤ strictPointHeight x`. -/
theorem le_strictPointHeight_of_strictMono {x : P} {m : ℕ} {f : Fin m → P}
    (hlt : ∀ i, f i < x) (hf : StrictMono f) : m ≤ strictPointHeight x :=
  le_csSup (strictPointHeight_set_bddAbove x) ⟨hf.card_le_fintype_card, f, hlt, hf⟩

/-- `Order.strictPointHeight x` is achieved by a strictly monotone chain strictly below `x`. -/
theorem exists_strictMono_lt_strictPointHeight (x : P) :
    ∃ f : Fin (strictPointHeight x) → P, (∀ i, f i < x) ∧ StrictMono f := by
  obtain ⟨_, f, hlt, hf⟩ :=
    Nat.sSup_mem (strictPointHeight_set_nonempty x) (strictPointHeight_set_bddAbove x)
  exact ⟨f, hlt, hf⟩

/-- Exact characterization of `Order.strictPointHeight x = h` via attainment and maximality. -/
theorem strictPointHeight_eq_iff {x : P} {h : ℕ} :
    strictPointHeight x = h ↔
      (∃ f : Fin h → P, (∀ i, f i < x) ∧ StrictMono f) ∧
        ∀ (m : ℕ) (g : Fin m → P), (∀ i, g i < x) → StrictMono g → m ≤ h := by
  refine ⟨?_, fun ⟨⟨f, hlt, hf⟩, hub⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨exists_strictMono_lt_strictPointHeight x,
      fun _ _ hlt hg ↦ le_strictPointHeight_of_strictMono hlt hg⟩
  · obtain ⟨g, hglt, hg⟩ := exists_strictMono_lt_strictPointHeight x
    exact le_antisymm (hub _ g hglt hg) (le_strictPointHeight_of_strictMono hlt hf)

/-- A point `x` in a finite partial order has strict height `0` if and only if `x` is minimal. -/
theorem strictPointHeight_eq_zero_iff_isMin {x : P} : strictPointHeight x = 0 ↔ IsMin x := by
  rw [strictPointHeight_eq_strictPointDepth_toDual, strictPointDepth_eq_zero_iff_isMax,
    isMax_toDual_iff]

/-- Strict point height is monotone: `x ≤ y` implies `strictPointHeight x ≤ strictPointHeight y`. -/
theorem strictPointHeight_monotone {x y : P} (hxy : x ≤ y) :
    strictPointHeight x ≤ strictPointHeight y := by
  rw [strictPointHeight_eq_strictPointDepth_toDual x,
    strictPointHeight_eq_strictPointDepth_toDual y]
  exact strictPointDepth_antitone (OrderDual.toDual_le_toDual.mpr hxy)

/-- Strict point height is strictly monotone: `x < y` implies
`strictPointHeight x + 1 ≤ strictPointHeight y`. -/
theorem strictPointHeight_strict_mono {x y : P} (hxy : x < y) :
    strictPointHeight x + 1 ≤ strictPointHeight y := by
  rw [strictPointHeight_eq_strictPointDepth_toDual x,
    strictPointHeight_eq_strictPointDepth_toDual y]
  exact strictPointDepth_strict_anti (OrderDual.toDual_lt_toDual.mpr hxy)

/-- Every element `x : P` satisfies `strictPointHeight x < Fintype.card P`. -/
theorem strictPointHeight_lt_card (x : P) : strictPointHeight x < Fintype.card P := by
  obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
  let g : Fin (strictPointHeight x) ⊕ Unit → P := Sum.elim f (fun _ ↦ x)
  have hg : Function.Injective g := by
    rintro (i | ⟨⟩) (j | ⟨⟩) hij
    · exact congrArg Sum.inl (hf.injective hij)
    · exact ((hlt i).ne hij).elim
    · exact ((hlt j).ne hij.symm).elim
    · rfl
  have hle := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique] at hle
  omega

/-- Every element `x : P` satisfies `strictPointHeight x ≤ Fintype.card P`. -/
theorem strictPointHeight_le_card (x : P) : strictPointHeight x ≤ Fintype.card P :=
  (strictPointHeight_lt_card x).le

end StrictPointHeight

section StrictPointHeightIsoAndSum

variable {P Q : Type*} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]

private lemma strictPointHeight_le_map_orderIso (e : P ≃o Q) (x : P) :
    strictPointHeight x ≤ strictPointHeight (e x) := by
  obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
  exact le_strictPointHeight_of_strictMono (f := e ∘ f)
    (fun i ↦ e.lt_iff_lt.mpr (hlt i)) (e.strictMono.comp hf)

/-- Order isomorphisms preserve `Order.strictPointHeight`. -/
@[simp, grind =] theorem _root_.OrderIso.strictPointHeight_apply (e : P ≃o Q) (x : P) :
    strictPointHeight (e x) = strictPointHeight x :=
  le_antisymm
    (by simpa only [e.symm_apply_apply] using strictPointHeight_le_map_orderIso e.symm (e x))
    (strictPointHeight_le_map_orderIso e x)

/-- Left disjoint-union inclusion `Sum.inl` preserves `Order.strictPointHeight`. -/
@[simp, grind =] theorem strictPointHeight_inl (x : P) :
    strictPointHeight (Sum.inl x : P ⊕ Q) = strictPointHeight x := by
  apply le_antisymm
  · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight (Sum.inl x : P ⊕ Q)
    have hleft : ∀ i, ∃ u : P, f i = Sum.inl u ∧ u < x := fun i ↦ by
      rcases hfi : f i with u | v
      · exact ⟨u, rfl, Sum.inl_lt_inl_iff.mp (hfi ▸ hlt i)⟩
      · exact (Sum.not_inr_le_inl (hfi ▸ (hlt i).le)).elim
    let g : Fin (strictPointHeight (Sum.inl x : P ⊕ Q)) → P := fun i ↦ (hleft i).choose
    refine le_strictPointHeight_of_strictMono (f := g) (fun i ↦ (hleft i).choose_spec.2)
      fun i j hij ↦ ?_
    have hij' : (Sum.inl (g i) : P ⊕ Q) < Sum.inl (g j) := by
      rw [← (hleft i).choose_spec.1, ← (hleft j).choose_spec.1]
      exact hf hij
    exact Sum.inl_lt_inl_iff.mp hij'
  · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    exact le_strictPointHeight_of_strictMono (f := fun i ↦ (Sum.inl (f i) : P ⊕ Q))
      (fun i ↦ Sum.inl_lt_inl_iff.mpr (hlt i))
      (fun _ _ hij ↦ Sum.inl_lt_inl_iff.mpr (hf hij))

/-- Right disjoint-union inclusion `Sum.inr` preserves `Order.strictPointHeight`. -/
@[simp, grind =] theorem strictPointHeight_inr (y : Q) :
    strictPointHeight (Sum.inr y : P ⊕ Q) = strictPointHeight y := by
  let swap : P ⊕ Q ≃o Q ⊕ P :=
    { toEquiv := Equiv.sumComm P Q
      map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> simp }
  rw [← swap.strictPointHeight_apply (Sum.inr y)]
  exact strictPointHeight_inl (P := Q) (Q := P) y

end StrictPointHeightIsoAndSum

/-! ### Height layers and maximum height-layer cardinality -/

section HeightLayers

/-- The `h`-th strict-height layer of a finite partial order `P`: all `x : P` with
`strictPointHeight x = h`. -/
noncomputable def heightLayer (P : Type*) [PartialOrder P] [Fintype P] (h : ℕ) : Finset P :=
  Finset.univ.filter (fun x : P ↦ strictPointHeight x = h)

/-- Definitional characterization of `Order.heightLayer`. -/
theorem heightLayer_def (P : Type*) [PartialOrder P] [Fintype P] (h : ℕ) :
    heightLayer P h = Finset.univ.filter (fun x : P ↦ strictPointHeight x = h) := rfl

section LayerBasic

variable {P : Type*} [PartialOrder P] [Fintype P]

@[simp, grind =] lemma mem_heightLayer_iff {h : ℕ} {x : P} :
    x ∈ heightLayer P h ↔ strictPointHeight x = h := by
  simp [heightLayer_def]

variable (P) in
/-- Every height layer `Order.heightLayer P h` is an antichain in `P`. -/
theorem isAntichain_heightLayer (h : ℕ) : IsAntichain (· ≤ ·) (heightLayer P h : Set P) := by
  intro x hx y hy hne hle
  have hstep := strictPointHeight_strict_mono (lt_of_le_of_ne hle hne)
  simp only [Finset.mem_coe, mem_heightLayer_iff] at hx hy
  omega

/-- Distinct height layers of `P` are disjoint. -/
theorem disjoint_heightLayer {h₁ h₂ : ℕ} (hne : h₁ ≠ h₂) :
    Disjoint (heightLayer P h₁) (heightLayer P h₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((mem_heightLayer_iff.mp hx₁).symm.trans (mem_heightLayer_iff.mp hx₂))

/-- The height layers for `0 ≤ h ≤ Fintype.card P` cover `Finset.univ`. -/
theorem biUnion_range_heightLayer_eq_univ [DecidableEq P] :
    (Finset.range (Fintype.card P + 1)).biUnion (heightLayer P) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_heightLayer_iff, Finset.mem_univ, iff_true]
  exact ⟨strictPointHeight x, Nat.lt_succ_of_le (strictPointHeight_le_card x), rfl⟩

/-- Any height layer at index `h ≥ Fintype.card P` is empty. -/
theorem heightLayer_eq_empty_of_card_le {h : ℕ} (hh : Fintype.card P ≤ h) :
    heightLayer P h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_heightLayer_iff] at hx
  have := strictPointHeight_lt_card x
  omega

/-- The height layer containing `x` has positive cardinality. -/
theorem card_heightLayer_strictPointHeight_pos (x : P) :
    0 < (heightLayer P (strictPointHeight x)).card :=
  Finset.card_pos.mpr ⟨x, mem_heightLayer_iff.mpr rfl⟩

/-- Every height layer has cardinality at most `Order.antichainWidth P`. -/
theorem card_heightLayer_le_antichainWidth (h : ℕ) :
    (heightLayer P h).card ≤ antichainWidth P :=
  card_le_antichainWidth (isAntichain_heightLayer P h)

end LayerBasic

/-- Order isomorphisms preserve the cardinality of every height layer. -/
theorem _root_.OrderIso.card_heightLayer_eq {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (h : ℕ) :
    (heightLayer P h).card = (heightLayer Q h).card := by
  refine Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ mem_heightLayer_iff.mpr ((e.strictPointHeight_apply x).trans
      (mem_heightLayer_iff.mp hx)))
    (fun _ _ _ _ hxy ↦ e.injective hxy)
    (fun y hy ↦ ⟨e.symm y, mem_heightLayer_iff.mpr ?_, e.apply_symm_apply y⟩)
  rw [← e.strictPointHeight_apply (e.symm y), e.apply_symm_apply]
  exact mem_heightLayer_iff.mp hy

/-- The maximum cardinality of a strict-height layer of a finite partial order `P`. -/
noncomputable def maxHeightLayerCard (P : Type*) [PartialOrder P] [Fintype P] : ℕ :=
  (Finset.range (Fintype.card P + 1)).sup (fun h ↦ (heightLayer P h).card)

/-- Definitional characterization of `Order.maxHeightLayerCard`. -/
theorem maxHeightLayerCard_def (P : Type*) [PartialOrder P] [Fintype P] :
    maxHeightLayerCard P =
      (Finset.range (Fintype.card P + 1)).sup (fun h ↦ (heightLayer P h).card) := rfl

section MaxLayerAPI

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Every height layer `Order.heightLayer P h` has cardinality at most `maxHeightLayerCard P`. -/
theorem card_heightLayer_le_maxHeightLayerCard (h : ℕ) :
    (heightLayer P h).card ≤ maxHeightLayerCard P := by
  by_cases hh : h < Fintype.card P + 1
  · exact Finset.le_sup (f := fun k ↦ (heightLayer P k).card) (Finset.mem_range.mpr hh)
  · rw [heightLayer_eq_empty_of_card_le (by omega), Finset.card_empty]
    exact Nat.zero_le _

/-- `Order.maxHeightLayerCard P` is bounded above by `Order.antichainWidth P`. -/
theorem maxHeightLayerCard_le_antichainWidth : maxHeightLayerCard P ≤ antichainWidth P := by
  rw [maxHeightLayerCard_def]
  exact Finset.sup_le fun h _ ↦ card_heightLayer_le_antichainWidth h

variable (P) in
/-- `Order.maxHeightLayerCard P` is achieved by some height index `h ≤ Fintype.card P`. -/
theorem exists_heightLayer_card_eq_maxHeightLayerCard :
    ∃ h ≤ Fintype.card P, (heightLayer P h).card = maxHeightLayerCard P := by
  have hne : (Finset.range (Fintype.card P + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨h, hh, heq⟩ :=
    Finset.exists_mem_eq_sup (Finset.range (Fintype.card P + 1)) hne
      (fun k ↦ (heightLayer P k).card)
  exact ⟨h, Nat.lt_succ_iff.mp (Finset.mem_range.mp hh), heq.symm⟩

end MaxLayerAPI

/-- Order isomorphisms preserve `Order.maxHeightLayerCard`. -/
theorem _root_.OrderIso.maxHeightLayerCard_eq {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) :
    maxHeightLayerCard P = maxHeightLayerCard Q := by
  simp only [maxHeightLayerCard_def, Fintype.card_congr e.toEquiv, e.card_heightLayer_eq]

end HeightLayers

/-! ### Sperner posets and KLYM posets (Daykin–Frankl 1983) -/

section SpernerAndKlym

/-- A finite partially ordered set `P` is a *Sperner poset* if its antichain width equals its
maximum height-layer cardinality (`antichainWidth P = maxHeightLayerCard P`). -/
class IsSpernerPoset (P : Type*) [PartialOrder P] [Fintype P] : Prop where
  /-- The antichain width of `P` equals `maxHeightLayerCard P`. -/
  antichainWidth_eq_maxHeightLayerCard : antichainWidth P = maxHeightLayerCard P

/-- Definitional characterization of `Order.IsSpernerPoset`. -/
theorem isSpernerPoset_def (P : Type*) [PartialOrder P] [Fintype P] :
    IsSpernerPoset P ↔ antichainWidth P = maxHeightLayerCard P :=
  ⟨fun h ↦ h.antichainWidth_eq_maxHeightLayerCard, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Order.IsSpernerPoset`. -/
lemma isSpernerPoset_iff {P : Type*} [PartialOrder P] [Fintype P] :
    IsSpernerPoset P ↔ antichainWidth P = maxHeightLayerCard P :=
  isSpernerPoset_def P

/-- In a Sperner poset `P`, `Order.antichainWidth P = Order.maxHeightLayerCard P`. -/
theorem antichainWidth_eq_maxHeightLayerCard {P : Type*} [PartialOrder P] [Fintype P]
    [IsSpernerPoset P] : antichainWidth P = maxHeightLayerCard P :=
  IsSpernerPoset.antichainWidth_eq_maxHeightLayerCard

/-- Being a Sperner poset is invariant under order isomorphism. -/
theorem _root_.OrderIso.isSpernerPoset_iff {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) : IsSpernerPoset P ↔ IsSpernerPoset Q := by
  simp only [Order.isSpernerPoset_iff, e.antichainWidth_eq, e.maxHeightLayerCard_eq]

/-- A finite partially ordered set `P` is a *KLYM poset* (Kleitman–Lubell–Yamamoto–Meshalkin
poset, Daykin–Frankl 1983) if every antichain `A : Finset P` satisfies
`∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹ ≤ 1`. -/
class IsKlymPoset (P : Type*) [PartialOrder P] [Fintype P] : Prop where
  /-- Every antichain in `P` has reciprocal height-layer cardinality sum at most `1`. -/
  sum_inv_card_heightLayer_le_one :
    ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) →
      ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹ ≤ 1

/-- Definitional characterization of `Order.IsKlymPoset`. -/
theorem isKlymPoset_def (P : Type*) [PartialOrder P] [Fintype P] :
    IsKlymPoset P ↔ ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) →
      ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹ ≤ 1 :=
  ⟨fun h ↦ h.sum_inv_card_heightLayer_le_one, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `Order.IsKlymPoset`. -/
lemma isKlymPoset_iff {P : Type*} [PartialOrder P] [Fintype P] :
    IsKlymPoset P ↔ ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) →
      ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹ ≤ 1 :=
  isKlymPoset_def P

private lemma isKlymPoset_of_orderIso {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (hP : IsKlymPoset P) : IsKlymPoset Q where
  sum_inv_card_heightLayer_le_one A hA := by
    let B : Finset P := A.map e.symm.toEquiv.toEmbedding
    have hB : IsAntichain (· ≤ ·) (B : Set P) := by
      rintro _ hx _ hy hne hle
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hA ha hb (fun h ↦ hne (congrArg e.symm h)) (e.symm.le_iff_le.mp hle)
    have hsum := hP.sum_inv_card_heightLayer_le_one B hB
    simpa only [B, Finset.sum_map, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv,
      e.symm.strictPointHeight_apply, e.card_heightLayer_eq] using hsum

/-- Being a KLYM poset is invariant under order isomorphism. -/
theorem _root_.OrderIso.isKlymPoset_iff {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) : IsKlymPoset P ↔ IsKlymPoset Q :=
  ⟨isKlymPoset_of_orderIso e, isKlymPoset_of_orderIso e.symm⟩

/-- Semifield transfer of the KLYM inequality from `ℚ` (via `ℚ≥0`) to any strictly linearly
ordered semifield `𝕜`. -/
theorem IsKlymPoset.sum_inv_card_heightLayer_le_one_of_semifield
    {P : Type*} [PartialOrder P] [Fintype P] [IsKlymPoset P]
    {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : 𝕜)⁻¹ ≤ 1 := by
  let q : ℚ≥0 := ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ≥0)⁻¹
  have hq : q ≤ 1 := by
    rw [← NNRat.coe_le_coe]
    simpa [q, NNRat.cast_sum] using IsKlymPoset.sum_inv_card_heightLayer_le_one A hA
  have hnum_le : q.num ≤ q.den := by simpa using NNRat.le_def.mp hq
  have hden_pos : 0 < (q.den : 𝕜) := Nat.cast_pos.mpr q.den_pos
  have hmul_eq : (q : 𝕜) * (q.den : 𝕜) = (q.num : 𝕜) := by
    have h := congrArg (NNRat.cast (K := 𝕜)) q.mul_den_eq_num
    simpa only [NNRat.cast_mul, NNRat.cast_natCast] using h
  have h𝕜 : (q : 𝕜) ≤ 1 := le_of_mul_le_mul_right
    (by rw [hmul_eq, one_mul]; exact Nat.cast_le.mpr hnum_le) hden_pos
  simpa [q, NNRat.cast_sum] using h𝕜

/-- Layer-slice density form of the KLYM inequality over any strictly linearly ordered semifield
`𝕜`. -/
theorem IsKlymPoset.sum_card_inter_heightLayer_div_le_one
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [IsKlymPoset P]
    {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    ∑ h ∈ Finset.range (Fintype.card P + 1),
      (((A ∩ heightLayer P h).card : 𝕜) / (heightLayer P h).card) ≤ 1 := by
  have hmaps : ∀ x ∈ A, strictPointHeight x ∈ Finset.range (Fintype.card P + 1) :=
    fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (strictPointHeight_le_card x))
  calc
    ∑ h ∈ Finset.range (Fintype.card P + 1),
        (((A ∩ heightLayer P h).card : 𝕜) / (heightLayer P h).card)
      = ∑ h ∈ Finset.range (Fintype.card P + 1),
          ∑ x ∈ A with strictPointHeight x = h,
            ((heightLayer P (strictPointHeight x)).card : 𝕜)⁻¹ := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hflt : A.filter (fun x ↦ strictPointHeight x = h) = A ∩ heightLayer P h := by
          ext x; simp [mem_heightLayer_iff]
        calc
          (((A ∩ heightLayer P h).card : 𝕜) / (heightLayer P h).card)
            = ((A ∩ heightLayer P h).card : 𝕜) * ((heightLayer P h).card : 𝕜)⁻¹ :=
              div_eq_mul_inv _ _
          _ = ∑ _x ∈ A ∩ heightLayer P h, ((heightLayer P h).card : 𝕜)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ x ∈ A with strictPointHeight x = h,
                ((heightLayer P (strictPointHeight x)).card : 𝕜)⁻¹ := by
              rw [← hflt]
              exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : 𝕜)⁻¹ :=
        Finset.sum_fiberwise_of_maps_to hmaps _
    _ ≤ 1 := IsKlymPoset.sum_inv_card_heightLayer_le_one_of_semifield hA

/-- Every finite KLYM poset has antichain width equal to its maximum height-layer cardinality. -/
theorem antichainWidth_eq_maxHeightLayerCard_of_isKlymPoset
    {P : Type*} [PartialOrder P] [Fintype P] [IsKlymPoset P] :
    antichainWidth P = maxHeightLayerCard P := by
  refine le_antisymm ?_ maxHeightLayerCard_le_antichainWidth
  obtain ⟨A, hA, hAcard⟩ := exists_isAntichain_card_eq_antichainWidth P
  rw [← hAcard]
  rcases isEmpty_or_nonempty P with hEmpty | ⟨⟨x₀⟩⟩
  · rw [Finset.eq_empty_of_isEmpty A, Finset.card_empty]
    exact Nat.zero_le _
  · let M : ℕ := maxHeightLayerCard P
    have hM_pos : 0 < (M : ℚ) := Nat.cast_pos.mpr <|
      lt_of_lt_of_le (card_heightLayer_strictPointHeight_pos x₀)
        (card_heightLayer_le_maxHeightLayerCard _)
    have hsum : (A.card : ℚ) * (M : ℚ)⁻¹ ≤ 1 := calc
      (A.card : ℚ) * (M : ℚ)⁻¹
        = ∑ _x ∈ A, (M : ℚ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹ := by
          refine Finset.sum_le_sum fun x _ ↦ inv_anti₀ ?_ ?_
          · exact Nat.cast_pos.mpr (card_heightLayer_strictPointHeight_pos x)
          · exact Nat.cast_le.mpr (card_heightLayer_le_maxHeightLayerCard _)
      _ ≤ 1 := IsKlymPoset.sum_inv_card_heightLayer_le_one A hA
    have hcard_le : (A.card : ℚ) ≤ (M : ℚ) := by
      have hmul := mul_le_mul_of_nonneg_right hsum hM_pos.le
      rwa [inv_mul_cancel_right₀ hM_pos.ne', one_mul] at hmul
    exact Nat.cast_le.mp hcard_le

/-- Every KLYM poset is a Sperner poset. -/
instance (priority := 100) IsKlymPoset.toIsSpernerPoset
    {P : Type*} [PartialOrder P] [Fintype P] [IsKlymPoset P] : IsSpernerPoset P :=
  ⟨antichainWidth_eq_maxHeightLayerCard_of_isKlymPoset⟩

end SpernerAndKlym

/-! ### Automorphism-transitive layer and full-height chain KLYM criterion -/

section AutomorphismCriterion

private def IsOrderAutPerm {P : Type*} [PartialOrder P] (e : Equiv.Perm P) : Prop :=
  ∀ a b : P, e a ≤ e b ↔ a ≤ b

private noncomputable def orderAutFinset (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableEq P] : Finset (Equiv.Perm P) := by
  classical exact Finset.univ.filter IsOrderAutPerm

private lemma mem_orderAutFinset_iff {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {e : Equiv.Perm P} :
    e ∈ orderAutFinset P ↔ ∀ a b : P, e a ≤ e b ↔ a ≤ b := by
  classical simp [orderAutFinset, IsOrderAutPerm]

private def orderIsoOfMemOrderAut {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {e : Equiv.Perm P} (he : e ∈ orderAutFinset P) : P ≃o P where
  toEquiv := e
  map_rel_iff' := (mem_orderAutFinset_iff.mp he) _ _

private lemma mul_mem_orderAutFinset {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {e₁ e₂ : Equiv.Perm P} (h₁ : e₁ ∈ orderAutFinset P) (h₂ : e₂ ∈ orderAutFinset P) :
    e₁ * e₂ ∈ orderAutFinset P :=
  mem_orderAutFinset_iff.mpr fun a b ↦
    ((mem_orderAutFinset_iff.mp h₁) (e₂ a) (e₂ b)).trans ((mem_orderAutFinset_iff.mp h₂) a b)

private lemma inv_mem_orderAutFinset {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {e : Equiv.Perm P} (he : e ∈ orderAutFinset P) : e⁻¹ ∈ orderAutFinset P :=
  mem_orderAutFinset_iff.mpr fun a b ↦ by
    simpa using ((mem_orderAutFinset_iff.mp he) (e⁻¹ a) (e⁻¹ b)).symm

private lemma card_orderAutFinset_hit_mul_layer {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P))
    (hC_hit : ∀ h, (heightLayer P h).Nonempty → (C ∩ heightLayer P h).Nonempty)
    (htrans : ∀ h, ∀ x ∈ heightLayer P h, ∀ y ∈ heightLayer P h, ∃ e : P ≃o P, e x = y)
    (x : P) :
    ((orderAutFinset P).filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card *
      (heightLayer P (strictPointHeight x)).card = (orderAutFinset P).card := by
  let G := orderAutFinset P
  let h := strictPointHeight x
  have hxL : x ∈ heightLayer P h := mem_heightLayer_iff.mpr rfl
  obtain ⟨z, hzInter⟩ := hC_hit h ⟨x, hxL⟩
  obtain ⟨hzC, hzL⟩ := Finset.mem_inter.mp hzInter
  have huniq : ∀ {w : P}, w ∈ C → w ∈ heightLayer P h → w = z := fun {w} hwC hwL ↦ by
    by_contra hne
    rcases hC hwC hzC hne with hle | hle
    · exact isAntichain_heightLayer P h hwL hzL hne hle
    · exact isAntichain_heightLayer P h hzL hwL (Ne.symm hne) hle
  have hiff : ∀ e ∈ G, (x ∈ C.image ⇑e ↔ e z = x) := fun e he ↦ by
    refine ⟨fun hximg ↦ ?_, fun hez ↦ Finset.mem_image.mpr ⟨z, hzC, hez⟩⟩
    obtain ⟨w, hwC, rfl⟩ := Finset.mem_image.mp hximg
    have hwL : w ∈ heightLayer P h := by
      rw [mem_heightLayer_iff, ← (orderIsoOfMemOrderAut he).strictPointHeight_apply w]
      exact mem_heightLayer_iff.mp hxL
    rw [huniq hwC hwL]
  have hflt : G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e) =
      G.filter (fun e : Equiv.Perm P ↦ e z = x) := Finset.filter_congr hiff
  have hmaps : ∀ e ∈ G, e z ∈ heightLayer P h := fun e he ↦ by
    rw [mem_heightLayer_iff]
    change strictPointHeight ((orderIsoOfMemOrderAut he) z) = h
    rw [(orderIsoOfMemOrderAut he).strictPointHeight_apply z]
    exact mem_heightLayer_iff.mp hzL
  have hfib_eq : ∀ y ∈ heightLayer P h,
      (G.filter (fun e : Equiv.Perm P ↦ e z = y)).card =
        (G.filter (fun e : Equiv.Perm P ↦ e z = x)).card := fun y hyL ↦ by
    obtain ⟨e₀, he₀⟩ := htrans h x hxL y hyL
    have hg₀ : e₀.toEquiv ∈ G := mem_orderAutFinset_iff.mpr fun _ _ ↦ e₀.map_rel_iff
    refine (Finset.card_bij (fun e _ ↦ e₀.toEquiv * e) (fun e he ↦ ?_)
      (fun _ _ _ _ hmul ↦ mul_left_cancel hmul) (fun f hf ↦ ?_)).symm
    · obtain ⟨heG, hez⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨mul_mem_orderAutFinset hg₀ heG, by simp [hez, he₀]⟩
    · obtain ⟨hfG, hfz⟩ := Finset.mem_filter.mp hf
      refine ⟨e₀.toEquiv⁻¹ * f, Finset.mem_filter.mpr ⟨mul_mem_orderAutFinset
        (inv_mem_orderAutFinset hg₀) hfG, ?_⟩, by simp⟩
      simpa [← he₀] using congrArg e₀.symm hfz
  calc
    (G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card * (heightLayer P h).card
      = (heightLayer P h).card * (G.filter (fun e : Equiv.Perm P ↦ e z = x)).card := by
          rw [hflt, mul_comm]
    _ = ∑ _y ∈ heightLayer P h, (G.filter (fun e : Equiv.Perm P ↦ e z = x)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ y ∈ heightLayer P h, (G.filter (fun e : Equiv.Perm P ↦ e z = y)).card :=
        Finset.sum_congr rfl fun y hy ↦ (hfib_eq y hy).symm
    _ = G.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- **Automorphism-transitive layer criterion for KLYM posets**: if a finite poset `P` (when
nonempty) admits a chain `C` meeting every nonempty strict-height layer and the order automorphism
group of `P` acts transitively on each strict-height layer, then `P` is a KLYM poset. -/
theorem isKlymPoset_of_exists_chain_of_forall_exists_orderIso
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (hchain : (Finset.univ : Finset P).Nonempty →
      ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧
        ∀ h, (heightLayer P h).Nonempty → (C ∩ heightLayer P h).Nonempty)
    (htrans : ∀ h, ∀ x ∈ heightLayer P h, ∀ y ∈ heightLayer P h,
      ∃ e : P ≃o P, e x = y) :
    IsKlymPoset P where
  sum_inv_card_heightLayer_le_one A hA := by
    by_cases huniv : (Finset.univ : Finset P).Nonempty
    · obtain ⟨C, hC_chain, hC_hit⟩ := hchain huniv
      let G := orderAutFinset P
      have h1G : (1 : Equiv.Perm P) ∈ G := mem_orderAutFinset_iff.mpr fun _ _ ↦ Iff.rfl
      have hG_pos : 0 < (G.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1G⟩)
      have hterm : ∀ x : P,
          ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹ =
            ((G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card : ℚ) / G.card := fun x ↦ by
        have hL_pos : 0 < ((heightLayer P (strictPointHeight x)).card : ℚ) :=
          Nat.cast_pos.mpr (card_heightLayer_strictPointHeight_pos x)
        have hmul : ((G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card : ℚ) *
            ((heightLayer P (strictPointHeight x)).card : ℚ) = G.card := by
          exact_mod_cast card_orderAutFinset_hit_mul_layer hC_chain hC_hit htrans x
        rw [eq_div_iff hG_pos.ne', inv_mul_eq_iff_eq_mul₀ hL_pos.ne', mul_comm, hmul]
      have hdouble :
          ∑ x ∈ A, (G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card ≤ G.card := by
        calc
          ∑ x ∈ A, (G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card
            = ∑ x ∈ A, ∑ e ∈ G, if x ∈ C.image ⇑e then 1 else 0 := by
                simp only [Finset.card_filter]
          _ = ∑ e ∈ G, ∑ x ∈ A, if x ∈ C.image ⇑e then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ G, (A.filter (fun x ↦ x ∈ C.image ⇑e)).card := by
                simp only [Finset.card_filter]
          _ ≤ ∑ _e ∈ G, 1 := by
                refine Finset.sum_le_sum fun e he ↦ Finset.card_le_one.mpr fun u hu v hv ↦ ?_
                by_contra hne
                obtain ⟨huA, huC⟩ := Finset.mem_filter.mp hu
                obtain ⟨hvA, hvC⟩ := Finset.mem_filter.mp hv
                obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp huC
                obtain ⟨b, hbC, rfl⟩ := Finset.mem_image.mp hvC
                have hab : a ≠ b := fun h ↦ hne (congrArg e h)
                rcases hC_chain haC hbC hab with hle | hle
                · exact hA huA hvA hne ((orderIsoOfMemOrderAut he).le_iff_le.mpr hle)
                · exact hA hvA huA (Ne.symm hne) ((orderIsoOfMemOrderAut he).le_iff_le.mpr hle)
          _ = G.card := by simp
      calc
        ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹
          = ∑ x ∈ A, (((G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card : ℚ) / G.card) :=
              Finset.sum_congr rfl fun x _ ↦ hterm x
        _ = (∑ x ∈ A, ((G.filter (fun e : Equiv.Perm P ↦ x ∈ C.image ⇑e)).card : ℚ)) / G.card := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
        _ ≤ (G.card : ℚ) / G.card := by
              refine div_le_div_of_nonneg_right ?_ hG_pos.le
              rw [← Nat.cast_sum]
              exact Nat.cast_le.mpr hdouble
        _ = 1 := div_self hG_pos.ne'
    · rw [Finset.not_nonempty_iff_eq_empty] at huniv
      have hA_empty : A = ∅ := Finset.subset_empty.mp (huniv ▸ A.subset_univ)
      simp [hA_empty]

end AutomorphismCriterion

/-! ### Subposet union antichain-width subadditivity -/

section SubposetUnionWidth

private lemma card_le_antichainWidth_subtype_of_subset {P : Type*} [PartialOrder P]
    {t B : Finset P} (hBt : B ⊆ t) (hB : IsAntichain (· ≤ ·) (B : Set P)) :
    B.card ≤ antichainWidth ↥t := by
  classical
  let Bt : Finset ↥t := t.attach.filter (fun x ↦ x.val ∈ B)
  have hBt_anti : IsAntichain (· ≤ ·) (Bt : Set ↥t) := fun x hx y hy hne hle ↦
    hB (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (fun h ↦ hne (Subtype.ext h)) hle
  have hBt_card : Bt.card = B.card :=
    Finset.card_bij (fun x _ ↦ x.val) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, hBt hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb⟩, rfl⟩)
  rw [← hBt_card]
  exact card_le_antichainWidth hBt_anti

/-- Binary subadditivity of `Order.antichainWidth` on finite subposets: if `s ⊆ t₁ ∪ t₂`, then
`antichainWidth ↥s ≤ antichainWidth ↥t₁ + antichainWidth ↥t₂`. -/
theorem antichainWidth_subtype_le_add {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t₁ t₂ : Finset P} (hs : s ⊆ t₁ ∪ t₂) :
    antichainWidth ↥s ≤ antichainWidth ↥t₁ + antichainWidth ↥t₂ := by
  obtain ⟨A, hA, hAcard⟩ := exists_isAntichain_card_eq_antichainWidth ↥s
  let A' : Finset P := A.image Subtype.val
  have hA'_anti : IsAntichain (· ≤ ·) (A' : Set P) := by
    rintro _ hx _ hy hne hle
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hA hu hv (fun h ↦ hne (congrArg Subtype.val h)) hle
  have hA'_sub : A' ⊆ (A' ∩ t₁) ∪ (A' ∩ t₂) := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp (hs u.property) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h2⟩)
  calc
    antichainWidth ↥s = A'.card := by
      rw [← hAcard, Finset.card_image_of_injective _ Subtype.val_injective]
    _ ≤ ((A' ∩ t₁) ∪ (A' ∩ t₂)).card := Finset.card_le_card hA'_sub
    _ ≤ (A' ∩ t₁).card + (A' ∩ t₂).card := Finset.card_union_le _ _
    _ ≤ antichainWidth ↥t₁ + antichainWidth ↥t₂ :=
      Nat.add_le_add
        (card_le_antichainWidth_subtype_of_subset Finset.inter_subset_right
          (hA'_anti.subset (Finset.coe_subset.mpr Finset.inter_subset_left)))
        (card_le_antichainWidth_subtype_of_subset Finset.inter_subset_right
          (hA'_anti.subset (Finset.coe_subset.mpr Finset.inter_subset_left)))

/-- Indexed finite union subadditivity of `Order.antichainWidth`: if `s ⊆ I.biUnion f`, then
`antichainWidth ↥s ≤ ∑ i ∈ I, antichainWidth ↥(f i)`. -/
theorem antichainWidth_subtype_le_sum_biUnion {P ι : Type*} [PartialOrder P] [DecidableEq P]
    {s : Finset P} {I : Finset ι} {f : ι → Finset P} (hs : s ⊆ I.biUnion f) :
    antichainWidth ↥s ≤ ∑ i ∈ I, antichainWidth ↥(f i) := by
  obtain ⟨A, hA, hAcard⟩ := exists_isAntichain_card_eq_antichainWidth ↥s
  let A' : Finset P := A.image Subtype.val
  have hA'_anti : IsAntichain (· ≤ ·) (A' : Set P) := by
    rintro _ hx _ hy hne hle
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hA hu hv (fun h ↦ hne (congrArg Subtype.val h)) hle
  have hA'_sub : A' ⊆ I.biUnion (fun i ↦ A' ∩ f i) := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, huf⟩ := Finset.mem_biUnion.mp (hs u.property)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hx, huf⟩⟩
  calc
    antichainWidth ↥s = A'.card := by
      rw [← hAcard, Finset.card_image_of_injective _ Subtype.val_injective]
    _ ≤ (I.biUnion (fun i ↦ A' ∩ f i)).card := Finset.card_le_card hA'_sub
    _ ≤ ∑ i ∈ I, (A' ∩ f i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, antichainWidth ↥(f i) := Finset.sum_le_sum fun i _ ↦
        card_le_antichainWidth_subtype_of_subset Finset.inter_subset_right
          (hA'_anti.subset (Finset.coe_subset.mpr Finset.inter_subset_left))

end SubposetUnionWidth

end Order

/-! ### Boolean hypercube (`Finset α`) specialization -/

namespace Finset

section BooleanHypercube

variable {α : Type*} [Fintype α]

/-- In the Boolean lattice `Finset α`, the strict point height of `s` equals `s.card`. -/
@[simp, grind =] theorem strictPointHeight_eq_card (s : Finset α) :
    Order.strictPointHeight s = s.card := by
  apply le_antisymm
  · obtain ⟨f, hlt, hf⟩ := Order.exists_strictMono_lt_strictPointHeight s
    let g : Fin (Order.strictPointHeight s) → Fin s.card :=
      fun i ↦ ⟨(f i).card, Finset.card_lt_card (hlt i)⟩
    have hg : StrictMono g := fun _ _ hij ↦ Finset.card_lt_card (hf hij)
    simpa using Fintype.card_le_of_injective g hg.injective
  · classical
    induction s using Finset.induction_on with
    | empty => exact Nat.zero_le _
    | @insert a t ha ih =>
      have hstep := Order.strictPointHeight_strict_mono (Finset.ssubset_insert ha)
      rw [Finset.card_insert_of_notMem ha]
      omega

/-- The `k`-th height layer of `Finset α` is `Finset.powersetCard k Finset.univ`. -/
theorem heightLayer_eq_powersetCard_univ (k : ℕ) :
    Order.heightLayer (Finset α) k = Finset.powersetCard k Finset.univ := by
  ext s
  simp [Order.mem_heightLayer_iff, strictPointHeight_eq_card, Finset.mem_powersetCard]

/-- The `k`-th height layer of `Finset α` has cardinality `(Fintype.card α).choose k`. -/
@[simp, grind =] theorem card_heightLayer_eq_choose (k : ℕ) :
    (Order.heightLayer (Finset α) k).card = (Fintype.card α).choose k := by
  rw [heightLayer_eq_powersetCard_univ, Finset.card_powersetCard, Finset.card_univ]

/-- The maximum height-layer cardinality of `Finset α` equals the central binomial coefficient
`(Fintype.card α).choose (Fintype.card α / 2)`. -/
theorem maxHeightLayerCard_eq_choose_half :
    Order.maxHeightLayerCard (Finset α) = (Fintype.card α).choose (Fintype.card α / 2) := by
  apply le_antisymm
  · rw [Order.maxHeightLayerCard_def]
    refine Finset.sup_le fun k _ ↦ ?_
    rw [card_heightLayer_eq_choose]
    exact Nat.choose_le_middle k (Fintype.card α)
  · calc
      (Fintype.card α).choose (Fintype.card α / 2)
        = (Order.heightLayer (Finset α) (Fintype.card α / 2)).card :=
          (card_heightLayer_eq_choose _).symm
      _ ≤ Order.maxHeightLayerCard (Finset α) :=
          Order.card_heightLayer_le_maxHeightLayerCard _

/-- The Boolean lattice `Finset α` is a KLYM poset by the Lubell–Yamamoto–Meshalkin inequality. -/
instance instIsKlymPoset : Order.IsKlymPoset (Finset α) where
  sum_inv_card_heightLayer_le_one A hA := by
    simpa only [strictPointHeight_eq_card, card_heightLayer_eq_choose] using
      (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hA)

/-- **Sperner's theorem** for `Order.antichainWidth`: the antichain width of `Finset α` equals
`(Fintype.card α).choose (Fintype.card α / 2)`. -/
theorem antichainWidth_eq_choose_half :
    Order.antichainWidth (Finset α) = (Fintype.card α).choose (Fintype.card α / 2) := by
  rw [Order.antichainWidth_eq_maxHeightLayerCard, maxHeightLayerCard_eq_choose_half]

end BooleanHypercube

end Finset

/-! ### Non-vacuity and separation witnesses (`IsKlymPoset ⊊ IsSpernerPoset ⊊ PartialOrder`) -/

namespace Order

section SeparationWitnesses

private lemma antichainWidth_sum (P Q : Type*) [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] :
    antichainWidth (P ⊕ Q) = antichainWidth P + antichainWidth Q := by
  classical
  apply le_antisymm
  · refine (antichainWidth_le_iff _).mpr fun C hC ↦ ?_
    let CP : Finset P := Finset.univ.filter (fun p : P ↦ (Sum.inl p : P ⊕ Q) ∈ C)
    let CQ : Finset Q := Finset.univ.filter (fun q : Q ↦ (Sum.inr q : P ⊕ Q) ∈ C)
    have hCP : IsAntichain (· ≤ ·) (CP : Set P) := fun _ ha _ hb hne hle ↦
      hC (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (fun h ↦ hne (Sum.inl.inj h)) (Sum.inl_le_inl_iff.mpr hle)
    have hCQ : IsAntichain (· ≤ ·) (CQ : Set Q) := fun _ ha _ hb hne hle ↦
      hC (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (fun h ↦ hne (Sum.inr.inj h)) (Sum.inr_le_inr_iff.mpr hle)
    have hsub : C ⊆ CP.image Sum.inl ∪ CQ.image Sum.inr := fun x hx ↦ by
      rcases x with p | q
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hx⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hx⟩, rfl⟩)
    calc
      C.card ≤ (CP.image Sum.inl ∪ CQ.image Sum.inr).card := Finset.card_le_card hsub
      _ ≤ (CP.image Sum.inl).card + (CQ.image Sum.inr).card := Finset.card_union_le _ _
      _ = CP.card + CQ.card := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
      _ ≤ antichainWidth P + antichainWidth Q :=
          Nat.add_le_add (card_le_antichainWidth hCP) (card_le_antichainWidth hCQ)
  · obtain ⟨A, hA, hAcard⟩ := exists_isAntichain_card_eq_antichainWidth P
    obtain ⟨B, hB, hBcard⟩ := exists_isAntichain_card_eq_antichainWidth Q
    let C : Finset (P ⊕ Q) := A.image Sum.inl ∪ B.image Sum.inr
    have hdisj : Disjoint (A.image (Sum.inl : P → P ⊕ Q)) (B.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hxB
      cases h
    have hC_anti : IsAntichain (· ≤ ·) (C : Set (P ⊕ Q)) := by
      intro x hx y hy hne hle
      rcases Finset.mem_union.mp hx with hxA | hxB <;>
        rcases Finset.mem_union.mp hy with hyA | hyB
      · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hyA
        exact hA ha₁ ha₂ (fun h ↦ hne (congrArg Sum.inl h)) (Sum.inl_le_inl_iff.mp hle)
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hyB
        exact Sum.not_inl_le_inr hle
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxB
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hyA
        exact Sum.not_inr_le_inl hle
      · obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hxB
        obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hyB
        exact hB hb₁ hb₂ (fun h ↦ hne (congrArg Sum.inr h)) (Sum.inr_le_inr_iff.mp hle)
    calc
      antichainWidth P + antichainWidth Q = A.card + B.card := by rw [hAcard, hBcard]
      _ = (A.image (Sum.inl : P → P ⊕ Q)).card + (B.image Sum.inr).card := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
      _ = C.card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ antichainWidth (P ⊕ Q) := card_le_antichainWidth hC_anti

private lemma strictPointHeight_unit (u : Unit) : strictPointHeight u = 0 :=
  strictPointHeight_eq_zero_iff_isMin.mpr fun _ _ ↦ le_rfl

private lemma strictPointHeight_bool_false : strictPointHeight false = 0 :=
  strictPointHeight_eq_zero_iff_isMin.mpr isMin_bot

private lemma strictPointHeight_bool_true : strictPointHeight true = 1 := by
  refine le_antisymm ?_ ?_
  · have hlt := strictPointHeight_lt_card true
    simp only [Fintype.card_bool] at hlt
    omega
  · have hstep := strictPointHeight_strict_mono (show false < true by decide)
    rw [strictPointHeight_bool_false] at hstep
    exact hstep

private lemma strictPointHeight_bool_prod :
    strictPointHeight ((false, false) : Bool × Bool) = 0 ∧
      strictPointHeight ((false, true) : Bool × Bool) = 1 ∧
      strictPointHeight ((true, false) : Bool × Bool) = 1 ∧
      strictPointHeight ((true, true) : Bool × Bool) = 2 := by
  have h00 : strictPointHeight ((false, false) : Bool × Bool) = 0 :=
    strictPointHeight_eq_zero_iff_isMin.mpr fun ⟨a, b⟩ _ ↦ by
      cases a <;> cases b <;> exact ⟨Bool.false_le _, Bool.false_le _⟩
  have hlt1 : ((false, false) : Bool × Bool) < (false, true) :=
    lt_of_le_of_ne ⟨le_rfl, Bool.false_le _⟩ (by decide)
  have hlt2 : ((false, true) : Bool × Bool) < (true, true) :=
    lt_of_le_of_ne ⟨Bool.false_le _, le_rfl⟩ (by decide)
  have h01_ge : 1 ≤ strictPointHeight ((false, true) : Bool × Bool) := by
    simpa [h00] using strictPointHeight_strict_mono hlt1
  have h11_ge : strictPointHeight ((false, true) : Bool × Bool) + 1 ≤
      strictPointHeight ((true, true) : Bool × Bool) :=
    strictPointHeight_strict_mono hlt2
  have h11_le : strictPointHeight ((true, true) : Bool × Bool) ≤ 2 := by
    obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight ((true, true) : Bool × Bool)
    have hwt : ∀ {u v : Bool × Bool}, u < v →
        (if u.1 then 1 else 0) + (if u.2 then 1 else 0) <
          (if v.1 then 1 else 0) + (if v.2 then 1 else 0) := fun {u v} huv ↦ by
      have hle : u ≤ v := huv.le
      have hne : u ≠ v := huv.ne
      rcases u with ⟨a1, b1⟩; rcases v with ⟨a2, b2⟩
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
        simp only [Prod.mk_le_mk, ne_eq, Prod.mk.injEq] at hle hne <;>
        revert hle hne <;> decide
    let g : Fin (strictPointHeight ((true, true) : Bool × Bool)) → Fin 2 := fun i ↦
      ⟨(if (f i).1 then 1 else 0) + (if (f i).2 then 1 else 0), hwt (hlt i)⟩
    have hg : StrictMono g := fun _ _ hij ↦ Fin.mk_lt_mk.mpr (hwt (hf hij))
    simpa using Fintype.card_le_of_injective g hg.injective
  have hswap : strictPointHeight ((true, false) : Bool × Bool) =
      strictPointHeight ((false, true) : Bool × Bool) :=
    (OrderIso.prodComm (α := Bool) (β := Bool)).strictPointHeight_apply (false, true)
  exact ⟨h00, by omega, by omega, by omega⟩

/-- Non-vacuity witness for `Order.isKlymPoset_of_exists_chain_of_forall_exists_orderIso` on the
nontrivial non-linear poset `Bool × Bool`. -/
theorem isKlymPoset_bool_prod : IsKlymPoset (Bool × Bool) := by
  obtain ⟨h00, h01, h10, h11⟩ := strictPointHeight_bool_prod
  refine isKlymPoset_of_exists_chain_of_forall_exists_orderIso (fun _ ↦ ?_) (fun h x hx y hy ↦ ?_)
  · refine ⟨{(false, false), (false, true), (true, true)}, ?_, fun h ⟨⟨a, b⟩, hab⟩ ↦ ?_⟩
    · intro u hu v hv _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
    · rw [mem_heightLayer_iff] at hab
      cases a <;> cases b
      · rw [h00] at hab; subst hab
        exact ⟨(false, false), Finset.mem_inter.mpr ⟨by simp, mem_heightLayer_iff.mpr h00⟩⟩
      · rw [h01] at hab; subst hab
        exact ⟨(false, true), Finset.mem_inter.mpr ⟨by simp, mem_heightLayer_iff.mpr h01⟩⟩
      · rw [h10] at hab; subst hab
        exact ⟨(false, true), Finset.mem_inter.mpr ⟨by simp, mem_heightLayer_iff.mpr h01⟩⟩
      · rw [h11] at hab; subst hab
        exact ⟨(true, true), Finset.mem_inter.mpr ⟨by simp, mem_heightLayer_iff.mpr h11⟩⟩
  · rw [mem_heightLayer_iff] at hx hy
    rcases x with ⟨ax, bx⟩; rcases y with ⟨ay, by_⟩
    cases ax <;> cases bx <;> cases ay <;> cases by_ <;>
      simp only [h00, h01, h10, h11] at hx hy
    all_goals
      first
      | (exfalso; omega)
      | exact ⟨OrderIso.refl _, rfl⟩
      | exact ⟨OrderIso.prodComm, rfl⟩

private lemma heightLayer_bool_sum_unit_zero :
    heightLayer (Bool ⊕ Unit) 0 = {Sum.inl false, Sum.inr ()} := by
  ext x
  simp only [mem_heightLayer_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases x with b | u
  · cases b
    · simp [strictPointHeight_inl, strictPointHeight_bool_false]
    · simp [strictPointHeight_inl, strictPointHeight_bool_true]
  · cases u; simp [strictPointHeight_inr, strictPointHeight_unit]

private lemma heightLayer_bool_sum_unit_one :
    heightLayer (Bool ⊕ Unit) 1 = {Sum.inl true} := by
  ext x
  simp only [mem_heightLayer_iff, Finset.mem_singleton]
  rcases x with b | u
  · cases b
    · simp [strictPointHeight_inl, strictPointHeight_bool_false]
    · simp [strictPointHeight_inl, strictPointHeight_bool_true]
  · cases u; simp [strictPointHeight_inr, strictPointHeight_unit]

/-- On the 3-element poset `Bool ⊕ Unit` (disjoint union of a 2-chain and a singleton),
`Order.maxHeightLayerCard (Bool ⊕ Unit) = 2`. -/
theorem maxHeightLayerCard_bool_sum_unit : maxHeightLayerCard (Bool ⊕ Unit) = 2 := by
  have h0 : (heightLayer (Bool ⊕ Unit) 0).card = 2 := by
    rw [heightLayer_bool_sum_unit_zero, Finset.card_pair Sum.inl_ne_inr]
  have h1 : (heightLayer (Bool ⊕ Unit) 1).card = 1 := by
    rw [heightLayer_bool_sum_unit_one, Finset.card_singleton]
  refine le_antisymm ?_ (h0 ▸ card_heightLayer_le_maxHeightLayerCard 0)
  rw [maxHeightLayerCard_def]
  refine Finset.sup_le fun h _ ↦ ?_
  rcases h with _ | _ | h
  · exact h0.le
  · exact Nat.le_succ_of_le h1.le
  · have hemp : heightLayer (Bool ⊕ Unit) (h + 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_heightLayer_iff] at hx
      rcases x with b | u
      · cases b
        · rw [strictPointHeight_inl, strictPointHeight_bool_false] at hx; omega
        · rw [strictPointHeight_inl, strictPointHeight_bool_true] at hx; omega
      · cases u; rw [strictPointHeight_inr, strictPointHeight_unit] at hx; omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- On `Bool ⊕ Unit`, `Order.antichainWidth (Bool ⊕ Unit) = 2`. -/
theorem antichainWidth_bool_sum_unit : antichainWidth (Bool ⊕ Unit) = 2 := by
  have hB : antichainWidth Bool = 1 := by
    refine le_antisymm ((antichainWidth_le_iff 1).mpr fun A hA ↦
      Finset.card_le_one.mpr fun a ha b hb ↦ ?_) (antichainWidth_pos_of_nonempty Bool)
    by_contra hne
    exact (le_total a b).elim (hA ha hb hne) (hA hb ha (Ne.symm hne))
  have hU : antichainWidth Unit = 1 := by
    refine le_antisymm ?_ (antichainWidth_pos_of_nonempty Unit)
    simpa using antichainWidth_le_card Unit
  rw [antichainWidth_sum, hB, hU]

/-- Separation witness (part 1): the 3-element poset `Bool ⊕ Unit` is a Sperner poset. -/
theorem isSpernerPoset_bool_sum_unit : IsSpernerPoset (Bool ⊕ Unit) :=
  ⟨antichainWidth_bool_sum_unit.trans maxHeightLayerCard_bool_sum_unit.symm⟩

/-- Separation witness (part 2): `Bool ⊕ Unit` is *not* a KLYM poset (`1 + 1/2 = 3/2 > 1`). -/
theorem not_isKlymPoset_bool_sum_unit : ¬ IsKlymPoset (Bool ⊕ Unit) := fun hK ↦ by
  let A : Finset (Bool ⊕ Unit) := {Sum.inl true, Sum.inr ()}
  have hA : IsAntichain (· ≤ ·) (A : Set (Bool ⊕ Unit)) := by
    intro x hx y hy hne hle
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · exact Sum.not_inl_le_inr hle
    · exact Sum.not_inr_le_inl hle
    · exact hne rfl
  have hsum := hK.sum_inv_card_heightLayer_le_one A hA
  have hne : (Sum.inl true : Bool ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  rw [Finset.sum_pair hne] at hsum
  have ht : strictPointHeight (Sum.inl true : Bool ⊕ Unit) = 1 := by
    rw [strictPointHeight_inl, strictPointHeight_bool_true]
  have hu : strictPointHeight (Sum.inr () : Bool ⊕ Unit) = 0 := by
    rw [strictPointHeight_inr, strictPointHeight_unit]
  have hc0 : (heightLayer (Bool ⊕ Unit) 0).card = 2 := by
    rw [heightLayer_bool_sum_unit_zero, Finset.card_pair Sum.inl_ne_inr]
  have hc1 : (heightLayer (Bool ⊕ Unit) 1).card = 1 := by
    rw [heightLayer_bool_sum_unit_one, Finset.card_singleton]
  rw [ht, hu, hc1, hc0] at hsum
  simp only [Nat.cast_one, inv_one, add_le_iff_nonpos_right] at hsum
  exact not_le_of_gt (inv_pos.mpr (by exact_mod_cast Nat.zero_lt_two)) hsum

private lemma strictPointHeight_withBot_two (x : WithBot (Unit ⊕ Unit)) :
    strictPointHeight x = if x = ⊥ then 0 else 1 := by
  cases x with
  | bot =>
    simp only [↓reduceIte]
    exact strictPointHeight_eq_zero_iff_isMin.mpr isMin_bot
  | coe u =>
    simp only [WithBot.coe_ne_bot, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight (↑u : WithBot (Unit ⊕ Unit))
      have hbot : ∀ i, f i = ⊥ := fun i ↦ by
        have hi := hlt i
        revert hi
        generalize f i = w
        intro hi
        cases w with
        | bot => rfl
        | coe v =>
          exfalso
          have hvu : v < u := WithBot.coe_lt_coe.mp hi
          have hle : v ≤ u := hvu.le
          have hne : v ≠ u := hvu.ne
          rcases v with ⟨⟩ | ⟨⟩ <;> rcases u with ⟨⟩ | ⟨⟩ <;> simp_all
      by_contra hgt
      have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
      rw [hbot ⟨0, by omega⟩, hbot ⟨1, by omega⟩] at h01
      exact lt_irrefl _ h01
    · have h0 : strictPointHeight (⊥ : WithBot (Unit ⊕ Unit)) = 0 :=
        strictPointHeight_eq_zero_iff_isMin.mpr isMin_bot
      have hstep := strictPointHeight_strict_mono (WithBot.bot_lt_coe u)
      rw [h0, Nat.zero_add] at hstep
      exact hstep

private lemma strictPointHeight_withTop_two (x : WithTop (Unit ⊕ Unit)) :
    strictPointHeight x = if x = ⊤ then 1 else 0 := by
  cases x with
  | coe u =>
    simp only [WithTop.coe_ne_top, ↓reduceIte]
    refine strictPointHeight_eq_zero_iff_isMin.mpr fun y hy ↦ ?_
    cases y with
    | top => exact absurd hy (not_le_of_gt (WithTop.coe_lt_top u))
    | coe v =>
      have hvu : v ≤ u := WithTop.coe_le_coe.mp hy
      rcases v with ⟨⟩ | ⟨⟩ <;> rcases u with ⟨⟩ | ⟨⟩ <;> simp_all
  | top =>
    simp only [↓reduceIte]
    refine le_antisymm ?_ ?_
    · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight (⊤ : WithTop (Unit ⊕ Unit))
      by_contra hgt
      have h0 : f ⟨0, by omega⟩ < ⊤ := hlt ⟨0, by omega⟩
      have h1 : f ⟨1, by omega⟩ < ⊤ := hlt ⟨1, by omega⟩
      have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
      revert h0 h1 h01
      generalize f ⟨0, by omega⟩ = w0
      generalize f ⟨1, by omega⟩ = w1
      intro h0 h1 h01
      cases w0 with
      | top => exact lt_irrefl _ h0
      | coe u0 =>
        cases w1 with
        | top => exact lt_irrefl _ h1
        | coe u1 =>
          have hu01 : u0 < u1 := WithTop.coe_lt_coe.mp h01
          have hle : u0 ≤ u1 := hu01.le
          have hne : u0 ≠ u1 := hu01.ne
          rcases u0 with ⟨⟩ | ⟨⟩ <;> rcases u1 with ⟨⟩ | ⟨⟩ <;> simp_all
    · have h0 : strictPointHeight (↑(Sum.inl () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit)) = 0 := by
        refine strictPointHeight_eq_zero_iff_isMin.mpr fun y hy ↦ ?_
        cases y with
        | top => exact absurd hy (not_le_of_gt (WithTop.coe_lt_top _))
        | coe v =>
          have hvl : v ≤ Sum.inl () := WithTop.coe_le_coe.mp hy
          rcases v with ⟨⟩ | ⟨⟩ <;> simp_all
      have hstep := strictPointHeight_strict_mono (WithTop.coe_lt_top (Sum.inl () : Unit ⊕ Unit))
      rw [h0, Nat.zero_add] at hstep
      exact hstep

private lemma heightLayer_withBot_sum_withTop_two_zero :
    heightLayer (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) 0 =
      {Sum.inl ⊥, Sum.inr ↑(Sum.inl () : Unit ⊕ Unit),
        Sum.inr ↑(Sum.inr () : Unit ⊕ Unit)} := by
  ext x
  simp only [mem_heightLayer_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases x with y | z
  · rw [strictPointHeight_inl, strictPointHeight_withBot_two]
    cases y with
    | bot => simp
    | coe u => rcases u with ⟨⟩ | ⟨⟩ <;> simp
  · rw [strictPointHeight_inr, strictPointHeight_withTop_two]
    cases z with
    | top => simp
    | coe u => rcases u with ⟨⟩ | ⟨⟩ <;> simp

private lemma heightLayer_withBot_sum_withTop_two_one :
    heightLayer (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) 1 =
      {Sum.inl ↑(Sum.inl () : Unit ⊕ Unit), Sum.inl ↑(Sum.inr () : Unit ⊕ Unit),
        Sum.inr ⊤} := by
  ext x
  simp only [mem_heightLayer_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases x with y | z
  · rw [strictPointHeight_inl, strictPointHeight_withBot_two]
    cases y with
    | bot => simp
    | coe u => rcases u with ⟨⟩ | ⟨⟩ <;> simp
  · rw [strictPointHeight_inr, strictPointHeight_withTop_two]
    cases z with
    | top => simp
    | coe u => rcases u with ⟨⟩ | ⟨⟩ <;> simp

private lemma heightLayer_withBot_sum_withTop_two_ge_two {h : ℕ} (hh : 2 ≤ h) :
    heightLayer (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_heightLayer_iff] at hx
  rcases x with y | z
  · rw [strictPointHeight_inl, strictPointHeight_withBot_two] at hx
    cases y with
    | bot => simp only [↓reduceIte] at hx; omega
    | coe u => simp only [WithBot.coe_ne_bot, ↓reduceIte] at hx; omega
  · rw [strictPointHeight_inr, strictPointHeight_withTop_two] at hx
    cases z with
    | top => simp only [↓reduceIte] at hx; omega
    | coe u => simp only [WithTop.coe_ne_top, ↓reduceIte] at hx; omega

/-- On the 6-element poset `WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)` (disjoint union of a
Y-poset `1 + 2` and an inverted Y-poset `2 + 1`), `maxHeightLayerCard = 3`. -/
theorem maxHeightLayerCard_withBot_sum_withTop_two :
    maxHeightLayerCard (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) = 3 := by
  have h0 : (heightLayer (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) 0).card = 3 := by
    rw [heightLayer_withBot_sum_withTop_two_zero, Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]
  have h1 : (heightLayer (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) 1).card = 3 := by
    rw [heightLayer_withBot_sum_withTop_two_one, Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]
  refine le_antisymm ?_ (h0 ▸ card_heightLayer_le_maxHeightLayerCard 0)
  rw [maxHeightLayerCard_def]
  refine Finset.sup_le fun h _ ↦ ?_
  rcases h with _ | _ | h
  · exact h0.le
  · exact h1.le
  · rw [heightLayer_withBot_sum_withTop_two_ge_two (by omega), Finset.card_empty]
    exact Nat.zero_le _

/-- On `WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)`, `antichainWidth = 4`. -/
theorem antichainWidth_withBot_sum_withTop_two :
    antichainWidth (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) = 4 := by
  have hBot : antichainWidth (WithBot (Unit ⊕ Unit)) = 2 := by
    let A : Finset (WithBot (Unit ⊕ Unit)) :=
      {↑(Sum.inl () : Unit ⊕ Unit), ↑(Sum.inr () : Unit ⊕ Unit)}
    have hAc : A.card = 2 := Finset.card_pair (by simp)
    have hA : IsAntichain (· ≤ ·) (A : Set (WithBot (Unit ⊕ Unit))) := by
      intro x hx y hy hne hle
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    refine le_antisymm ((antichainWidth_le_iff 2).mpr fun B hB ↦ ?_)
      (hAc ▸ card_le_antichainWidth hA)
    by_cases hb : (⊥ : WithBot (Unit ⊕ Unit)) ∈ B
    · have hsub : B ⊆ {⊥} := fun y hy ↦ Finset.mem_singleton.mpr <| by
        by_contra hne; exact hB hb hy (Ne.symm hne) bot_le
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : B ⊆ A := fun y hy ↦ by
        cases y with
        | bot => exact (hb hy).elim
        | coe u => rcases u with ⟨⟩ | ⟨⟩ <;> simp [A]
      exact (Finset.card_le_card hsub).trans hAc.le
  have hTop : antichainWidth (WithTop (Unit ⊕ Unit)) = 2 := by
    let A : Finset (WithTop (Unit ⊕ Unit)) :=
      {↑(Sum.inl () : Unit ⊕ Unit), ↑(Sum.inr () : Unit ⊕ Unit)}
    have hAc : A.card = 2 := Finset.card_pair (by simp)
    have hA : IsAntichain (· ≤ ·) (A : Set (WithTop (Unit ⊕ Unit))) := by
      intro x hx y hy hne hle
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    refine le_antisymm ((antichainWidth_le_iff 2).mpr fun B hB ↦ ?_)
      (hAc ▸ card_le_antichainWidth hA)
    by_cases ht : (⊤ : WithTop (Unit ⊕ Unit)) ∈ B
    · have hsub : B ⊆ {⊤} := fun y hy ↦ Finset.mem_singleton.mpr <| by
        by_contra hne; exact hB hy ht hne le_top
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : B ⊆ A := fun y hy ↦ by
        cases y with
        | top => exact (ht hy).elim
        | coe u => rcases u with ⟨⟩ | ⟨⟩ <;> simp [A]
      exact (Finset.card_le_card hsub).trans hAc.le
  rw [antichainWidth_sum, hBot, hTop]

/-- Separation witness (part 3): the 6-element poset `WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)`
is *not* a Sperner poset (`maxHeightLayerCard = 3 < 4 = antichainWidth`). -/
theorem not_isSpernerPoset_withBot_sum_withTop_two :
    ¬ IsSpernerPoset (WithBot (Unit ⊕ Unit) ⊕ WithTop (Unit ⊕ Unit)) := by
  rw [isSpernerPoset_iff, antichainWidth_withBot_sum_withTop_two,
    maxHeightLayerCard_withBot_sum_withTop_two]
  omega

end SeparationWitnesses

end Order
