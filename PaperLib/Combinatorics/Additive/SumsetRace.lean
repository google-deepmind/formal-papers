/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Combinatorics.Additive.ShapleyFolkman

/-!
# Sumset Size Races, Order Normalization, and Realization Theorems

This module formalizes relative order types and order normalization of finite tuples, interval and
iterated sumset calculus for `Finset` and `Set`, discrete sumset-size race realization theorems in
`ℤ`, and Haar-measure sumset races in non-torsion locally compact Hausdorff abelian groups, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Order normalization and relative order types (`Tuple.orderNorm`,
   `PaperLib.Fin.HasSameOrderType`, `PaperLib.Fin.orderTypeRank`)**:
   Order normalization `i ↦ #{v ∈ Finset.univ.image u | v ≤ u i}`, preorder-level relative order
   equivalence `u i ≤ u j ↔ v i ≤ v j`, canonical positive integer ranks
   `1 + #{j | u j < u i}`, invariance under strictly monotone maps and positive scaling/shifts,
   bridge equivalences, and concrete 6-tuple evaluations.
2. **Interval and iterated sumset calculus (`Finset` and `Set`)**:
   Exact sumset and `j`-fold iterated sumset formulas for integer intervals `Finset.Icc a b`,
   binomial-style expansion `j • (A ∪ B)` for unions, middle-third hole filling
   `Finset.nsmul_Icc_sdiff_eq`, order-interval and `Set.sumsetNsmul` identities, openness under
   `Set.sumsetNsmul`, and null-measurability of `Set.Icc 0 L + S` on `ℝ`.
3. **Discrete sumset-size race theorems (`PaperLib.Finset`, `Finset`)**:
   - **Fox–Kravitz–Zhang (`PaperLib.Finset.fox_kravitz_zhang_n`,
     `PaperLib.Finset.fox_kravitz_zhang`, `Finset.exists_card_nsmul_sub_eq`)**: realizing
     arbitrary prescribed cardinality differences for `1 ≤ h ≤ H`.
   - **Péringuey–de Roton (`Finset.exists_oscillating_card_nsmul`)**: constructing equal-size sets
     `A, B ⊆ ℤ` whose iterated sumset cardinalities alternate strictly in inequality direction.
   - **Kravitz (`PaperLib.Finset.kravitz_sumset_race`, `Finset.exists_orderNorm_card_nsmul_eq`,
     `Finset.exists_orderNorm_card_nsmul_eq_nat`)**: realizing arbitrary finite-horizon order types
     for `1 ≤ h ≤ H` together with an arbitrary asymptotic order type for all `h > H`.
4. **Haar-measure sumset races (`PaperLib.MeasureTheory.lca_nonTorsion_haar_sumset_race`)**:
   Realizing arbitrary finite-horizon order types by Haar measures of open, Borel measurable,
   nonempty, finite-measure subsets in any non-torsion locally compact Hausdorff abelian group.

## Main definitions

* `Tuple.orderNorm`: order normalization of a finite tuple into a linear order.
* `PaperLib.Fin.HasSameOrderType`: equivalence of relative order types for two `Fin n`-indexed
  tuples in arbitrary preorders.
* `PaperLib.Fin.orderTypeRank`: canonical positive integer rank `1 + #{j | u j < u i}` of
  coordinate `i` in a linearly ordered tuple `u`.

## Main results

* `Tuple.orderNorm_def`, `Tuple.orderNorm_apply`, `Tuple.orderNorm_pos`,
  `Tuple.orderNorm_le_card`, `Tuple.orderNorm_le_iff`, `Tuple.orderNorm_lt_iff`,
  `Tuple.orderNorm_eq_iff`, `Tuple.orderNorm_eq_orderNorm_iff`,
  `Tuple.orderNorm_comp_of_strictMono`, `Tuple.orderNorm_comp_of_strictMonoOn`,
  `Tuple.orderNorm_mul_left_of_pos`, `Tuple.orderNorm_add_right`,
  `Tuple.orderNorm_concrete_examples`.
* `PaperLib.Fin.hasSameOrderType_def`, `PaperLib.Fin.hasSameOrderType_iff`,
  `PaperLib.Fin.HasSameOrderType.refl`, `PaperLib.Fin.HasSameOrderType.symm`,
  `PaperLib.Fin.HasSameOrderType.trans`, `PaperLib.Fin.HasSameOrderType.le_iff`,
  `PaperLib.Fin.HasSameOrderType.lt_iff`, `PaperLib.Fin.HasSameOrderType.eq_iff`,
  `PaperLib.Fin.HasSameOrderType.comp_strictMono`, `PaperLib.Fin.HasSameOrderType.smul_pos`,
  `PaperLib.Fin.HasSameOrderType.mul_pos_right`, `PaperLib.Fin.orderTypeRank_def`,
  `PaperLib.Fin.orderTypeRank_pos`, `PaperLib.Fin.orderTypeRank_le`,
  `PaperLib.Fin.hasSameOrderType_orderTypeRank`, `PaperLib.Fin.hasSameOrderType_orderNorm`,
  `PaperLib.Fin.hasSameOrderType_iff_orderNorm_eq`.
* `Finset.Icc_add_Icc_int`, `Finset.nsmul_Icc_int`, `Finset.nsmul_union_eq_biUnion`,
  `Finset.nsmul_Icc_sdiff_eq`.
* `Set.Icc_add_Icc_of_le`, `Set.sumsetNsmul_Icc`, `Set.sumsetNsmul_union`,
  `Set.sumsetNsmul_vadd`, `Set.smul_sumsetNsmul`, `Set.sumsetNsmul_mono_of_zero_mem`,
  `Set.isOpen_sumsetNsmul`, `Set.Icc_add_nullMeasurableSet_real`.
* `Finset.card_zero_nsmul_eq_one`, `PaperLib.Finset.fox_kravitz_zhang_n`,
  `PaperLib.Finset.fox_kravitz_zhang`, `Finset.exists_card_nsmul_sub_eq`,
  `Finset.exists_oscillating_card_nsmul`, `PaperLib.Finset.kravitz_sumset_race`,
  `Finset.exists_orderNorm_card_nsmul_eq`, `Finset.exists_orderNorm_card_nsmul_eq_nat`,
  `PaperLib.MeasureTheory.lca_nonTorsion_haar_sumset_race`.

## References

* P. Erdős and M. B. Nathanson, *Oscillations of bases for the natural numbers*,
  Proc. Amer. Math. Soc. 53 (1975), 253–258, `doi:10.1090/s0002-9939-1975-0384739-8`.
* M. B. Nathanson, *Additive Number Theory*, Graduate Texts in Mathematics, vol. 164, Springer,
  1996, `doi:10.1007/978-1-4757-3845-2`.
* M. B. Nathanson and I. Z. Ruzsa, *Polynomial growth of sumsets in abelian semigroups*,
  J. Théor. Nombres Bordeaux 14 (2002), 553–560, `doi:10.5802/jtnb.374`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511755149`.
* B. Bukh, *Sums of dilates*, Combin. Probab. Comput. 17 (2008), 627–639,
  `doi:10.1017/s096354830800919x`.
* B. Bajnok, *Additive Combinatorics*, Chapman and Hall/CRC, 2018,
  `doi:10.1201/9781351137621`.
* N. Kravitz, *Relative sizes of iterated sumsets*, J. Number Theory 270 (2025), 114–129,
  `doi:10.1016/j.jnt.2025.01.007`.
* J. Fox, N. Kravitz, and S. Zhang, *Finer control on relative sizes of iterated sumsets*,
  Electron. J. Combin. 33 (2026), `doi:10.37236/14406`.
* Melvyn B. Nathanson, *Sumset size races for measurable sets*, arXiv:2601.11490 (2026) (source
  licensed under CC BY 4.0).
## Tags

additive combinatorics, iterated sumset, sumset race, order normalization, order type, Haar measure
-/

public section

open scoped BigOperators Pointwise ENNReal Topology

/-! ### Order normalization and relative order types -/

namespace Tuple

section OrderNorm

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- The order normalization of a finite tuple `u : Fin n → α`, assigning to each index `i` the
rank of `u i` among the distinct values of `u` (starting at `1`). -/
@[expose]
def orderNorm (u : Fin n → α) : Fin n → ℕ :=
  fun i ↦ ((Finset.univ.image u).filter (· ≤ u i)).card

theorem orderNorm_def (u : Fin n → α) :
    orderNorm u = fun i ↦ ((Finset.univ.image u).filter (· ≤ u i)).card :=
  rfl

theorem orderNorm_apply (u : Fin n → α) (i : Fin n) :
    orderNorm u i = ((Finset.univ.image u).filter (· ≤ u i)).card :=
  rfl

@[simp]
theorem orderNorm_pos (u : Fin n → α) (i : Fin n) : 0 < orderNorm u i := by
  rw [orderNorm_apply]
  exact Finset.card_pos.mpr ⟨u i, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), le_rfl⟩⟩

theorem orderNorm_le_card (u : Fin n → α) (i : Fin n) :
    orderNorm u i ≤ (Finset.univ.image u).card := by
  rw [orderNorm_apply]
  exact Finset.card_filter_le _ _

@[simp]
theorem orderNorm_le_iff {u : Fin n → α} {i j : Fin n} :
    orderNorm u i ≤ orderNorm u j ↔ u i ≤ u j := by
  rw [orderNorm_apply, orderNorm_apply]
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hss : (Finset.univ.image u).filter (· ≤ u j) ⊂
        (Finset.univ.image u).filter (· ≤ u i) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.trans hlt.le⟩
      · have hmem : u i ∈ (Finset.univ.image u).filter (· ≤ u i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), le_rfl⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact (not_le_of_gt hlt) hmem.2
    have hlt_card := Finset.card_lt_card hss
    omega
  · intro hij
    refine Finset.card_le_card fun v hv ↦ ?_
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.trans hij⟩

@[simp]
theorem orderNorm_lt_iff {u : Fin n → α} {i j : Fin n} :
    orderNorm u i < orderNorm u j ↔ u i < u j := by
  rw [← not_le, ← not_le, orderNorm_le_iff]

@[simp]
theorem orderNorm_eq_iff {u : Fin n → α} {i j : Fin n} :
    orderNorm u i = orderNorm u j ↔ u i = u j := by
  rw [le_antisymm_iff, le_antisymm_iff, orderNorm_le_iff, orderNorm_le_iff]

/-- Two tuples (possibly with values in different linear orders) have equal order normalizations
if and only if they induce the same coordinatewise `≤` preorder on `Fin n`. -/
theorem orderNorm_eq_orderNorm_iff {β : Type*} [LinearOrder β] (u : Fin n → α) (v : Fin n → β) :
    orderNorm u = orderNorm v ↔ ∀ i j : Fin n, (u i ≤ u j ↔ v i ≤ v j) := by
  classical
  constructor
  · intro h i j
    rw [← orderNorm_le_iff (u := u), ← orderNorm_le_iff (u := v), h]
  · intro h
    ext i
    rw [orderNorm_apply, orderNorm_apply]
    have hex : ∀ w ∈ (Finset.univ.image u).filter (· ≤ u i), ∃ k : Fin n, u k = w := fun w hw ↦
      let ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1; ⟨k, hk⟩
    refine Finset.card_bij (fun w hw ↦ v (Classical.choose (hex w hw))) ?_ ?_ ?_
    · intro w hw
      have hk := Classical.choose_spec (hex w hw)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ _),
        (h _ i).mp (hk.symm ▸ (Finset.mem_filter.mp hw).2)⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [← Classical.choose_spec (hex w₁ hw₁), ← Classical.choose_spec (hex w₂ hw₂)]
      exact le_antisymm ((h _ _).mpr heq.le) ((h _ _).mpr heq.symm.le)
    · intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
      have hmem : u k ∈ (Finset.univ.image u).filter (· ≤ u i) := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem u (Finset.mem_univ k), (h k i).mpr (Finset.mem_filter.mp hz).2⟩
      have hk := Classical.choose_spec (hex (u k) hmem)
      exact ⟨u k, hmem, le_antisymm ((h _ k).mp hk.le) ((h k _).mp hk.symm.le)⟩

theorem orderNorm_comp_of_strictMonoOn {β : Type*} [LinearOrder β] {f : α → β} {s : Set α}
    (hf : StrictMonoOn f s) {u : Fin n → α} (hu : ∀ i, u i ∈ s) :
    orderNorm (f ∘ u) = orderNorm u :=
  (orderNorm_eq_orderNorm_iff (f ∘ u) u).mpr fun i j ↦ hf.le_iff_le (hu i) (hu j)

theorem orderNorm_comp_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (u : Fin n → α) :
    orderNorm (f ∘ u) = orderNorm u :=
  orderNorm_comp_of_strictMonoOn (hf.strictMonoOn Set.univ) fun _ ↦ Set.mem_univ _

end OrderNorm

theorem orderNorm_mul_left_of_pos {n : ℕ} {α : Type*} [Mul α] [Zero α] [LinearOrder α]
    [PosMulStrictMono α] {c : α} (hc : 0 < c) (u : Fin n → α) :
    orderNorm (fun i ↦ c * u i) = orderNorm u :=
  orderNorm_comp_of_strictMono (fun _ _ h ↦ mul_lt_mul_of_pos_left h hc) u

theorem orderNorm_add_right {n : ℕ} {α : Type*} [Add α] [LinearOrder α] [AddRightStrictMono α]
    (u : Fin n → α) (c : α) :
    orderNorm (fun i ↦ u i + c) = orderNorm u :=
  orderNorm_comp_of_strictMono (fun _ _ h ↦ add_lt_add_left h c) u

/-- Concrete 6-tuple verification of `Tuple.orderNorm` on the four benchmark tuples. -/
theorem orderNorm_concrete_examples :
    orderNorm ![(1 : ℤ), 2, 3, 4, 5, 6] = ![1, 2, 3, 4, 5, 6] ∧
    orderNorm ![(-2 : ℤ), 13, 11, 0, 22, 4] = ![1, 5, 4, 2, 6, 3] ∧
    orderNorm ![(7 : ℤ), 3, 2, 9, 3, 5] = ![4, 2, 1, 5, 2, 3] ∧
    orderNorm ![(9 : ℤ), 7, 8, 9, 7, 8] = ![3, 1, 2, 3, 1, 2] := by
  decide

end Tuple

namespace PaperLib.Fin

section OrderType

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ] {n : ℕ}

/-- Two `n`-tuples in preorders have the same relative order type when `u i ≤ u j ↔ v i ≤ v j`. -/
@[expose]
def HasSameOrderType (u : Fin n → α) (v : Fin n → β) : Prop :=
  ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j

/-- Definitional unfolding of `PaperLib.Fin.HasSameOrderType`. -/
theorem hasSameOrderType_def (u : Fin n → α) (v : Fin n → β) :
    HasSameOrderType u v = ∀ i j : Fin n, (u i ≤ u j ↔ v i ≤ v j) := rfl

/-- Characterization of `PaperLib.Fin.HasSameOrderType` via pairwise comparisons. -/
@[grind =]
theorem hasSameOrderType_iff {u : Fin n → α} {v : Fin n → β} :
    HasSameOrderType u v ↔ ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j := Iff.rfl

/-- Reflexivity of relative order equivalence. -/
theorem HasSameOrderType.refl (u : Fin n → α) : HasSameOrderType u u := fun _ _ ↦ Iff.rfl

/-- Symmetry of relative order equivalence. -/
theorem HasSameOrderType.symm {u : Fin n → α} {v : Fin n → β} (h : HasSameOrderType u v) :
    HasSameOrderType v u := fun i j ↦ (h i j).symm

/-- Transitivity of relative order equivalence. -/
theorem HasSameOrderType.trans {u : Fin n → α} {v : Fin n → β} {w : Fin n → γ}
    (huv : HasSameOrderType u v) (hvw : HasSameOrderType v w) : HasSameOrderType u w :=
  fun i j ↦ (huv i j).trans (hvw i j)

/-- Pairwise non-strict comparison equivalence from `PaperLib.Fin.HasSameOrderType`. -/
theorem HasSameOrderType.le_iff {u : Fin n → α} {v : Fin n → β} (h : HasSameOrderType u v)
    (i j : Fin n) : u i ≤ u j ↔ v i ≤ v j := h i j

/-- Pairwise strict comparison equivalence from `PaperLib.Fin.HasSameOrderType` in arbitrary
preorders. -/
theorem HasSameOrderType.lt_iff {u : Fin n → α} {v : Fin n → β} (h : HasSameOrderType u v)
    (i j : Fin n) : u i < u j ↔ v i < v j := by
  simp only [lt_iff_le_not_ge, h i j, h j i]

/-- Pairwise equality equivalence from `PaperLib.Fin.HasSameOrderType` in partial orders. -/
theorem HasSameOrderType.eq_iff {α' β' : Type*} [PartialOrder α'] [PartialOrder β']
    {u : Fin n → α'} {v : Fin n → β'} (h : HasSameOrderType u v) (i j : Fin n) :
    u i = u j ↔ v i = v j := by
  simp only [le_antisymm_iff, h i j, h j i]

/-- Composing a linearly ordered tuple with a strictly monotone map preserves order type. -/
theorem HasSameOrderType.comp_strictMono {α' : Type*} [LinearOrder α']
    {u : Fin n → α'} {v : Fin n → β} {f : α' → γ} (hf : StrictMono f)
    (h : HasSameOrderType u v) : HasSameOrderType (f ∘ u) v :=
  fun i j ↦ hf.le_iff_le.trans (h i j)

/-- Left-multiplying an `ℝ≥0∞`-valued tuple by a positive finite scalar preserves order type. -/
theorem HasSameOrderType.smul_pos {u : Fin n → ℝ≥0∞} {v : Fin n → β} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : HasSameOrderType u v) :
    HasSameOrderType (fun i ↦ c * u i) v :=
  fun i j ↦ (ENNReal.mul_le_mul_iff_right hc0 hctop).trans (h i j)

/-- Right-multiplying an `ℝ≥0∞`-valued tuple by a positive finite scalar preserves order type. -/
theorem HasSameOrderType.mul_pos_right {u : Fin n → ℝ≥0∞} {v : Fin n → β} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : HasSameOrderType u v) :
    HasSameOrderType (fun i ↦ u i * c) v :=
  fun i j ↦ (ENNReal.mul_le_mul_iff_left hc0 hctop).trans (h i j)

end OrderType

section Rank

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Canonical positive integer rank `1 + #{j | u j < u i}` of coordinate `i` in `u`. -/
@[expose]
def orderTypeRank (u : Fin n → α) (i : Fin n) : ℕ :=
  1 + (Finset.univ.filter fun j : Fin n ↦ u j < u i).card

/-- Definitional unfolding of `PaperLib.Fin.orderTypeRank`. -/
theorem orderTypeRank_def (u : Fin n → α) (i : Fin n) :
    orderTypeRank u i = 1 + (Finset.univ.filter fun j : Fin n ↦ u j < u i).card := rfl

/-- Every coordinate of `PaperLib.Fin.orderTypeRank u` is at least `1`. -/
theorem orderTypeRank_pos (u : Fin n → α) (i : Fin n) : 1 ≤ orderTypeRank u i :=
  Nat.le_add_right 1 _

/-- Every coordinate of `PaperLib.Fin.orderTypeRank u` is at most `n`. -/
theorem orderTypeRank_le (u : Fin n → α) (i : Fin n) : orderTypeRank u i ≤ n := by
  have hc := Finset.card_le_card
    (Finset.subset_univ (insert i (Finset.univ.filter fun j : Fin n ↦ u j < u i)))
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_univ, Fintype.card_fin] at hc
  simpa [orderTypeRank, add_comm] using hc

/-- The rank tuple `PaperLib.Fin.orderTypeRank u` has the same relative order type as `u`. -/
theorem hasSameOrderType_orderTypeRank (u : Fin n → α) : HasSameOrderType (orderTypeRank u) u := by
  intro i j
  refine ⟨fun hij ↦ ?_, fun hij ↦ Nat.add_le_add_left (Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hij⟩) 1⟩
  by_contra hji
  have hlt : u j < u i := lt_of_not_ge hji
  have hss : (Finset.univ.filter fun k : Fin n ↦ u k < u j) ⊂
      (Finset.univ.filter fun k : Fin n ↦ u k < u i) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hlt⟩,
        fun heq ↦ by
          have hj : j ∈ Finset.univ.filter (fun k ↦ u k < u i) := by simp [hlt]
          rw [← heq] at hj
          simp at hj⟩
  have hcard := Finset.card_lt_card hss
  simp only [orderTypeRank] at hij
  omega

/-- `Tuple.orderNorm u` has the same relative order type as `u`. -/
theorem hasSameOrderType_orderNorm (u : Fin n → α) :
    HasSameOrderType (Tuple.orderNorm u) u :=
  fun _ _ ↦ Tuple.orderNorm_le_iff

/-- Two tuples in linear orders have the same relative order type if and only if they have the
same order normalization `Tuple.orderNorm`. -/
theorem hasSameOrderType_iff_orderNorm_eq {β : Type*} [LinearOrder β]
    (u : Fin n → α) (v : Fin n → β) :
    HasSameOrderType u v ↔ Tuple.orderNorm u = Tuple.orderNorm v :=
  (Tuple.orderNorm_eq_orderNorm_iff u v).symm

end Rank

example :
    HasSameOrderType (orderTypeRank ![(7 : ℤ), 3, 2, 9, 3, 5]) ![(7 : ℤ), 3, 2, 9, 3, 5] :=
  hasSameOrderType_orderTypeRank _

end PaperLib.Fin

/-! ### Interval and iterated sumset calculus (`Finset` and `Set`) -/

namespace Finset

/-- Exact formula for the pointwise sumset of two nonempty integer intervals `Finset.Icc`. -/
theorem Icc_add_Icc_int {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨hac, hbd⟩
    by_cases hbc : z ≤ b + c
    · exact ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

/-- Exact formula for the `j`-fold pointwise sumset of a nonempty integer interval when `1 ≤ j`. -/
theorem nsmul_Icc_int {a b : ℤ} (hab : a ≤ b) {j : ℕ} (hj : 1 ≤ j) :
    j • Icc a b = Icc ((j : ℤ) * a) ((j : ℤ) * b) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hka : (k : ℤ) * a ≤ (k : ℤ) * b :=
      mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)
    rw [succ_nsmul, ih, Icc_add_Icc_int hka hab]
    congr 1 <;> push_cast <;> ring

/-- Binomial-index union formula for the `j`-fold iterated sumset of a binary union `A ∪ B`. -/
theorem nsmul_union_eq_biUnion {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (j : ℕ) (A B : Finset G) :
    j • (A ∪ B) = (Finset.range (j + 1)).biUnion fun k ↦ (j - k) • A + k • B := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ih, add_union]
    ext x
    simp only [mem_union, mem_add, mem_biUnion, mem_range]
    constructor
    · rintro (⟨y, ⟨k, hk, hy⟩, a, ha, rfl⟩ | ⟨y, ⟨k, hk, hy⟩, b, hb, rfl⟩)
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k, Nat.lt_succ_of_lt hk, u + a, ?_, v, hv, by ac_rfl⟩
        rw [show j + 1 - k = (j - k) + 1 by omega, succ_nsmul]
        exact add_mem_add hu ha
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k + 1, Nat.succ_lt_succ hk, u, ?_, v + b, ?_, by ac_rfl⟩
        · rwa [show j + 1 - (k + 1) = j - k by omega]
        · rw [succ_nsmul]
          exact add_mem_add hv hb
    · rintro ⟨k, hk, u, hu, v, hv, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · left
        rw [Nat.sub_zero, succ_nsmul] at hu
        obtain ⟨u', hu', a, ha, rfl⟩ := mem_add.mp hu
        refine ⟨u' + v, ⟨0, Nat.succ_pos j, u', hu', v, hv, rfl⟩, a, ha, by ac_rfl⟩
      · right
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [succ_nsmul] at hv
        obtain ⟨v', hv', b, hb, rfl⟩ := mem_add.mp hv
        refine ⟨u + v', ⟨k', by omega, u, ?_, v', hv', rfl⟩, b, hb, by ac_rfl⟩
        rwa [show j - k' = j + 1 - (k' + 1) by omega]

/-- Middle-third hole-filling lemma: removing a proper subset `Y` of the middle third
`[ℓ, 2 * ℓ - 1]` from `[0, 3 * ℓ - 1]` produces a set whose `j`-fold sumset for every `j ≥ 2`
equals the full interval `[0, j * (3 * ℓ - 1)]`. -/
theorem nsmul_Icc_sdiff_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {Y : Finset ℤ}
    (hY : Y ⊆ Icc (ℓ : ℤ) (2 * (ℓ : ℤ) - 1))
    (hx : ∃ x ∈ Icc (ℓ : ℤ) (2 * (ℓ : ℤ) - 1), x ∉ Y)
    {j : ℕ} (hj : 2 ≤ j) :
    j • (Icc 0 (3 * (ℓ : ℤ) - 1) \ Y) = Icc 0 ((j : ℤ) * (3 * (ℓ : ℤ) - 1)) := by
  set S : Finset ℤ := Icc 0 (3 * (ℓ : ℤ) - 1) \ Y
  have hS_sub : S ⊆ Icc 0 (3 * (ℓ : ℤ) - 1) := sdiff_subset
  have h0S : (0 : ℤ) ∈ S := mem_sdiff.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  have htopS : (3 * (ℓ : ℤ) - 1) ∈ S := mem_sdiff.mpr
    ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  have hL_sub : Icc (0 : ℤ) ((ℓ : ℤ) - 1) ⊆ S := fun z hz ↦ by
    have hz' := mem_Icc.mp hz
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hz'.1, by omega⟩,
      fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  have hR_sub : Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1) ⊆ S := fun z hz ↦ by
    have hz' := mem_Icc.mp hz
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hz'.2⟩,
      fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_nY⟩ := hx
  have hx₀_bounds := mem_Icc.mp hx₀_Icc
  have hx₀_S : x₀ ∈ S := mem_sdiff.mpr
    ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hx₀_nY⟩
  have h2 : 2 • S = Icc 0 (2 * (3 * (ℓ : ℤ) - 1)) := by
    apply Subset.antisymm
    · have hsub := nsmul_subset_nsmul_left (n := 2) hS_sub
      rwa [nsmul_Icc_int (by omega) (by omega), Nat.cast_ofNat, mul_zero] at hsub
    · intro z hz
      have hz' := mem_Icc.mp hz
      rw [two_nsmul, mem_add]
      by_cases h1 : z ≤ 2 * (ℓ : ℤ) - 2
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (by
          rw [Icc_add_Icc_int (by omega) (by omega)]
          exact mem_Icc.mpr ⟨hz'.1, by omega⟩ :
          z ∈ Icc (0 : ℤ) ((ℓ : ℤ) - 1) + Icc 0 ((ℓ : ℤ) - 1))
        exact ⟨u, hL_sub hu, v, hL_sub hv, rfl⟩
      · by_cases h2' : z = 2 * (ℓ : ℤ) - 1
        · exact ⟨x₀, hx₀_S, z - x₀, hL_sub (mem_Icc.mpr ⟨by omega, by omega⟩), by ring⟩
        · by_cases h3 : z ≤ 4 * (ℓ : ℤ) - 2
          · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (by
              rw [Icc_add_Icc_int (by omega) (by omega)]
              exact mem_Icc.mpr ⟨by omega, by omega⟩ :
              z ∈ Icc (0 : ℤ) ((ℓ : ℤ) - 1) + Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1))
            exact ⟨u, hL_sub hu, v, hR_sub hv, rfl⟩
          · by_cases h4 : z = 4 * (ℓ : ℤ) - 1
            · exact ⟨x₀, hx₀_S, z - x₀, hR_sub (mem_Icc.mpr ⟨by omega, by omega⟩), by ring⟩
            · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (by
                rw [Icc_add_Icc_int (by omega) (by omega)]
                exact mem_Icc.mpr ⟨by omega, by omega⟩ :
                z ∈ Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1) + Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1))
              exact ⟨u, hR_sub hu, v, hR_sub hv, rfl⟩
  induction j, hj using Nat.le_induction with
  | base => exact h2
  | succ k hk ih =>
    apply Subset.antisymm
    · have hsub := nsmul_subset_nsmul_left (n := k + 1) hS_sub
      rwa [nsmul_Icc_int (by omega) (by omega), mul_zero] at hsub
    · intro z hz
      have hz' := mem_Icc.mp hz
      rw [succ_nsmul, ih, mem_add]
      by_cases hzk : z ≤ (k : ℤ) * (3 * (ℓ : ℤ) - 1)
      · exact ⟨z, mem_Icc.mpr ⟨hz'.1, hzk⟩, 0, h0S, add_zero z⟩
      · have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
        have hmul_le : 3 * (ℓ : ℤ) - 1 ≤ (k : ℤ) * (3 * (ℓ : ℤ) - 1) :=
          le_mul_of_one_le_left (by omega) (by omega)
        have hz_sub_le : z - (3 * (ℓ : ℤ) - 1) ≤ (k : ℤ) * (3 * (ℓ : ℤ) - 1) := by
          have : ((k + 1 : ℕ) : ℤ) * (3 * (ℓ : ℤ) - 1) =
              (k : ℤ) * (3 * (ℓ : ℤ) - 1) + (3 * (ℓ : ℤ) - 1) := by
            push_cast; ring
          omega
        refine ⟨z - (3 * (ℓ : ℤ) - 1), mem_Icc.mpr ⟨by omega, hz_sub_le⟩,
          3 * (ℓ : ℤ) - 1, htopS, by ring⟩

/-- The `0`-fold pointwise sumset of any finset is `{0}`, so its cardinality is `1`. -/
@[simp]
theorem card_zero_nsmul_eq_one {G : Type*} [AddMonoid G] [DecidableEq G] (A : Finset G) :
    #(0 • A) = 1 := by
  simp

end Finset

namespace Set

section SumsetCalculus

theorem Icc_add_Icc_of_le {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d) :=
  Set.Icc_add_Icc hab hcd

theorem sumsetNsmul_Icc {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {a b : α} (hab : a ≤ b) {h : ℕ} (hh : 1 ≤ h) :
    Set.sumsetNsmul h (Set.Icc a b) = Set.Icc (h • a) (h • b) := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Set.sumsetNsmul_succ, ih, Icc_add_Icc_of_le (nsmul_le_nsmul_right hab k) hab,
      succ_nsmul, succ_nsmul]

theorem sumsetNsmul_union {G : Type*} [AddCommMonoid G] (h : ℕ) (S T : Set G) :
    Set.sumsetNsmul h (S ∪ T) =
      ⋃ k ∈ Finset.range (h + 1), Set.sumsetNsmul (h - k) S + Set.sumsetNsmul k T := by
  induction h with
  | zero => simp [Set.sumsetNsmul_zero]
  | succ h ih =>
    rw [Set.sumsetNsmul_succ, ih, Set.add_union]
    ext x
    simp only [Set.mem_union, Set.mem_add, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro (⟨y, ⟨k, hk, hy⟩, a, ha, rfl⟩ | ⟨y, ⟨k, hk, hy⟩, b, hb, rfl⟩)
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k, Nat.lt_succ_of_lt hk, u + a, ?_, v, hv, by ac_rfl⟩
        rw [show h + 1 - k = (h - k) + 1 by omega, Set.sumsetNsmul_succ]
        exact Set.add_mem_add hu ha
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k + 1, Nat.succ_lt_succ hk, u, ?_, v + b, ?_, by ac_rfl⟩
        · rwa [show h + 1 - (k + 1) = h - k by omega]
        · rw [Set.sumsetNsmul_succ]
          exact Set.add_mem_add hv hb
    · rintro ⟨k, hk, u, hu, v, hv, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · left
        rw [Nat.sub_zero, Set.sumsetNsmul_succ] at hu
        obtain ⟨u', hu', a, ha, rfl⟩ := hu
        refine ⟨u' + v, ⟨0, Nat.succ_pos h, u', hu', v, hv, rfl⟩, a, ha, by ac_rfl⟩
      · right
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [Set.sumsetNsmul_succ] at hv
        obtain ⟨v', hv', b, hb, rfl⟩ := hv
        refine ⟨u + v', ⟨k', by omega, u, ?_, v', hv', rfl⟩, b, hb, by ac_rfl⟩
        rwa [show h - k' = h + 1 - (k' + 1) by omega]

theorem sumsetNsmul_vadd {G : Type*} [AddCommMonoid G] (h : ℕ) (x : G) (S : Set G) :
    Set.sumsetNsmul h (x +ᵥ S) = (h • x) +ᵥ Set.sumsetNsmul h S := by
  induction h with
  | zero => simp [Set.sumsetNsmul_zero]
  | succ h ih =>
    rw [Set.sumsetNsmul_succ, ih, Set.sumsetNsmul_succ]
    ext z
    simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by rw [succ_nsmul]; ac_rfl⟩
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨h • x + u, ⟨u, hu, rfl⟩, x + v, ⟨v, hv, rfl⟩, by rw [succ_nsmul]; ac_rfl⟩

theorem smul_sumsetNsmul {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (r : R) (h : ℕ) (S : Set E) :
    r • Set.sumsetNsmul h S = Set.sumsetNsmul h (r • S) := by
  induction h with
  | zero => simp [Set.sumsetNsmul_zero]
  | succ h ih =>
    rw [Set.sumsetNsmul_succ, Set.sumsetNsmul_succ, ← ih]
    ext z
    simp only [Set.mem_smul_set, Set.mem_add]
    constructor
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨r • u, ⟨u, hu, rfl⟩, r • v, ⟨v, hv, rfl⟩, (smul_add r u v).symm⟩
    · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, smul_add r u v⟩

theorem sumsetNsmul_mono_of_zero_mem {G : Type*} [AddCommMonoid G] {S : Set G}
    (h0 : (0 : G) ∈ S) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    Set.sumsetNsmul h₁ S ⊆ Set.sumsetNsmul h₂ S := by
  have h_eq : h₂ = h₁ + (h₂ - h₁) := (Nat.add_sub_of_le hh).symm
  rw [h_eq, Set.sumsetNsmul_add]
  intro x hx
  have h0' : (0 : G) ∈ Set.sumsetNsmul (h₂ - h₁) S := by
    simpa only [nsmul_zero] using Set.nsmul_mem_sumsetNsmul h0 (h₂ - h₁)
  simpa only [add_zero] using Set.add_mem_add hx h0'

theorem isOpen_sumsetNsmul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {S : Set G} (hS : IsOpen S) {h : ℕ} (hh : 1 ≤ h) :
    IsOpen (Set.sumsetNsmul h S) := by
  induction h, hh using Nat.le_induction with
  | base => rwa [Set.sumsetNsmul_one]
  | succ k _ _ =>
    rw [Set.sumsetNsmul_succ]
    exact IsOpen.add_left hS

/-- Adding a closed interval `[0, L]` (`0 ≤ L`) to a Lebesgue null-measurable subset `S ⊆ ℝ`
yields a Lebesgue null-measurable subset of `ℝ`. -/
theorem Icc_add_nullMeasurableSet_real {L : ℝ} (hL : 0 ≤ L) {S : Set ℝ}
    (hS : MeasureTheory.NullMeasurableSet S MeasureTheory.volume) :
    MeasureTheory.NullMeasurableSet (Set.Icc 0 L + S) MeasureTheory.volume := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simpa using hS
  · have hIcc : Set.Icc (0 : ℝ) L = Set.Ioo 0 L ∪ {0} ∪ {L} := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · intro ⟨h0, hL'⟩
        rcases eq_or_lt_of_le h0 with rfl | hx0
        · exact Or.inl (Or.inr rfl)
        · rcases eq_or_lt_of_le hL' with rfl | hxL
          · exact Or.inr rfl
          · exact Or.inl (Or.inl ⟨hx0, hxL⟩)
      · rintro ((⟨h0, hL'⟩ | rfl) | rfl)
        · exact ⟨h0.le, hL'.le⟩
        · exact ⟨le_rfl, hL_pos.le⟩
        · exact ⟨hL_pos.le, le_rfl⟩
    have h0S : ({0} : Set ℝ) + S = S := by simp
    have hLS : ({L} : Set ℝ) + S = L +ᵥ S := by
      ext z
      simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left, Set.mem_vadd_set, vadd_eq_add]
    have hsum : Set.Icc (0 : ℝ) L + S = (Set.Ioo 0 L + S) ∪ S ∪ (L +ᵥ S) := by
      rw [hIcc, Set.union_add, Set.union_add, h0S, hLS]
    rw [hsum]
    exact ((isOpen_Ioo.add_right.nullMeasurableSet).union hS).union (hS.vadd L)

end SumsetCalculus

end Set

/-! ### Iterative interval-gadget construction, Fox–Kravitz–Zhang, and Kravitz -/

namespace PaperLib.Finset

open _root_.Finset

private lemma mul_mem_nsmul_nat {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : ∀ h : ℕ, h * a ∈ h • S
  | 0 => by simp
  | h + 1 => by
    rw [succ_nsmul, Nat.add_mul, one_mul]
    exact add_mem_add (mul_mem_nsmul_nat ha h) ha

private lemma mem_nsmul_of_zero_mem {S : Finset ℕ} (h0 : 0 ∈ S) {x : ℕ} (hx : x ∈ S)
    {h : ℕ} (hh : 1 ≤ h) : x ∈ h • S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have h0k : 0 ∈ k • S := by simpa using mul_mem_nsmul_nat h0 k
  rw [succ_nsmul]
  simpa using add_mem_add h0k hx

private lemma mem_nsmul_zero_one : ∀ {h x : ℕ}, x ≤ h → x ∈ h • ({0, 1} : Finset ℕ)
  | 0, _, hx => by simp [Nat.eq_zero_of_le_zero hx]
  | k + 1, x, hx => by
    rw [succ_nsmul]
    by_cases hxk : x ≤ k
    · simpa using add_mem_add (mem_nsmul_zero_one hxk) (by simp : (0 : ℕ) ∈ ({0, 1} : Finset ℕ))
    · have hadd := add_mem_add (mem_nsmul_zero_one (by omega : x - 1 ≤ k))
        (by simp : (1 : ℕ) ∈ ({0, 1} : Finset ℕ))
      rwa [show x - 1 + 1 = x by omega] at hadd

private lemma Icc_add_Icc_nat {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  refine ⟨fun ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ?_⟩
  by_cases hmid : z ≤ b + c
  · exact ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
  · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

private lemma nsmul_Icc_nat_eq {a b : ℕ} (hab : a ≤ b) :
    ∀ h : ℕ, h • Icc a b = Icc (h * a) (h * b)
  | 0 => by simp only [zero_nsmul, zero_mul, Icc_self]; rfl
  | h + 1 => by
    rw [succ_nsmul, nsmul_Icc_nat_eq hab h, Icc_add_Icc_nat (Nat.mul_le_mul_left h hab) hab,
      Nat.add_mul, Nat.add_mul, one_mul, one_mul]

private lemma nsmul_add_Icc_eq {S : Finset ℕ} {M a_lo a_hi : ℕ}
    (h0 : 0 ∈ S) (hM : M ∈ S) (hsub : S ⊆ Icc 0 M) (hlen : a_lo + M ≤ a_hi) :
    ∀ a : ℕ, a • S + Icc a_lo a_hi = Icc a_lo (a_hi + a * M)
  | 0 => by simp
  | a + 1 => by
    rw [succ_nsmul, add_comm (a • S), add_assoc, nsmul_add_Icc_eq h0 hM hsub hlen a]
    ext x
    simp only [mem_add, mem_Icc, Nat.add_mul, one_mul]
    refine ⟨fun ⟨_, hs, _, _, _⟩ ↦ by have := (mem_Icc.mp (hsub hs)).2; omega, fun _ ↦ ?_⟩
    by_cases hle : x ≤ a_hi + a * M
    · exact ⟨0, h0, x, ⟨by omega, hle⟩, zero_add x⟩
    · exact ⟨M, hM, x - M, ⟨by omega, by omega⟩, by omega⟩

private lemma add_image_add_left (X Y : Finset ℕ) (c : ℕ) :
    X + Y.image (c + ·) = (X + Y).image (c + ·) := by
  ext z
  simp only [mem_add, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by omega⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, c + y, ⟨y, hy, rfl⟩, by omega⟩

private lemma nsmul_image_add_left (S : Finset ℕ) (K : ℕ) :
    ∀ b : ℕ, b • S.image (K + ·) = (b • S).image (b * K + ·)
  | 0 => by ext z; simp
  | b + 1 => by
    rw [succ_nsmul, succ_nsmul, nsmul_image_add_left S K b, add_image_add_left]
    ext z
    simp only [mem_image, mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by rw [Nat.add_mul, one_mul]; omega⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨b * K + x + y, ⟨b * K + x, ⟨x, hx, rfl⟩, y, hy, rfl⟩,
        by rw [Nat.add_mul, one_mul]; omega⟩

private lemma nsmul_union_eq_biUnion_Icc (S I : Finset ℕ) (h : ℕ) :
    h • (S ∪ I) = (Icc 0 h).biUnion fun b ↦ (h - b) • S + b • I := by
  rw [_root_.Finset.nsmul_union_eq_biUnion]
  congr 1
  ext b
  simp only [mem_range, mem_Icc]
  omega

private lemma nsmul_le_mul {A : Finset ℕ} {hi : ℕ} (hA : ∀ a ∈ A, a ≤ hi) :
    ∀ {h x : ℕ}, x ∈ h • A → x ≤ h * hi
  | 0, x, hx => by simp only [zero_nsmul, mem_zero] at hx; subst hx; simp
  | h + 1, x, hx => by
    rw [succ_nsmul, mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    have hy_le := nsmul_le_mul hA hy
    have ha_le := hA a ha
    rw [Nat.add_mul, one_mul]
    omega

private lemma card_nsmul_union_shift {A J : Finset ℕ} {M N H K m : ℕ}
    (hA : ∀ a ∈ A, a ≤ M) (hJ : ∀ a ∈ J, a ≤ N) (hMN : M ≤ N) (hK : H * N < K) (hm : m ≤ H) :
    #(m • (A ∪ J.image (K + ·))) = ∑ b ∈ Icc 0 m, #((m - b) • A + b • J) := by
  rw [nsmul_union_eq_biUnion_Icc, card_biUnion]
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [nsmul_image_add_left, add_image_add_left, card_image_of_injective _ (add_right_injective _)]
  · have hb : ∀ b ∈ Icc 0 m, ∀ y ∈ (m - b) • A + b • J.image (K + ·),
        b * K ≤ y ∧ y < (b + 1) * K := fun b hb y hy ↦ by
      rw [nsmul_image_add_left, add_image_add_left] at hy
      rcases mem_image.mp hy with ⟨w, hw, rfl⟩
      rcases mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
      have hu_le := nsmul_le_mul hA hu
      have hv_le := nsmul_le_mul hJ hv
      have hm_le := Nat.mul_le_mul_left (m - b) hMN
      have hmH := Nat.mul_le_mul_right N hm
      have hsumN : b * N + (m - b) * N = m * N := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (mem_Icc.mp hb).2]
      have hKadd : (b + 1) * K = b * K + K := by ring
      omega
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, disjoint_left]
    intro z hz1 hz2
    have h1 := hb b₁ (mem_coe.mp hb₁) z hz1
    have h2 := hb b₂ (mem_coe.mp hb₂) z hz2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right K (show b₁ + 1 ≤ b₂ by omega)
      omega
    · have := Nat.mul_le_mul_right K (show b₂ + 1 ≤ b₁ by omega)
      omega

private def triGadget (L r : ℕ) : Finset ℕ :=
  ({0, 1} : Finset ℕ) ∪ Icc (r + 1) L

private lemma mem_nsmul_triGadget_bound {L r : ℕ} :
    ∀ {h x : ℕ}, x ∈ h • triGadget L r → x ≤ h ∨ r + 1 ≤ x
  | 0, _, hx => by simp only [zero_nsmul, mem_zero] at hx; omega
  | h + 1, _, hx => by
    rw [succ_nsmul, mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    have hy_bd := mem_nsmul_triGadget_bound hy
    simp only [triGadget, mem_union, mem_insert, mem_singleton, mem_Icc] at ha
    omega

private lemma nsmul_triGadget_inter_Icc_eq {L r h : ℕ} (hh : 1 ≤ h) :
    (h • triGadget L r) ∩ Icc 0 L = Icc 0 (min h L) ∪ Icc (r + 1) L := by
  ext x
  simp only [mem_inter, mem_union, mem_Icc]
  refine ⟨fun ⟨hx, _, hxL⟩ ↦ (mem_nsmul_triGadget_bound hx).imp
    (fun h1 ↦ ⟨Nat.zero_le _, le_min h1 hxL⟩) (fun h2 ↦ ⟨h2, hxL⟩), ?_⟩
  rintro (⟨_, hxm⟩ | ⟨hxr, hxL⟩)
  · exact ⟨(nsmul_subset_nsmul subset_union_left (by simp) le_rfl)
      (mem_nsmul_zero_one (hxm.trans (min_le_left _ _))),
      Nat.zero_le _, hxm.trans (min_le_right _ _)⟩
  · exact ⟨mem_nsmul_of_zero_mem (by simp)
      (mem_union_right _ (mem_Icc.mpr ⟨hxr, hxL⟩)) hh, Nat.zero_le _, hxL⟩

private lemma card_nsmul_triGadget_inter_Icc {L r h : ℕ} (hr : r ≤ L) (hh : 1 ≤ h) :
    #((h • triGadget L r) ∩ Icc 0 L) = L + 1 - (r - h) := by
  rw [nsmul_triGadget_inter_Icc_eq hh]
  by_cases hhr : h ≤ r
  · rw [min_eq_left (hhr.trans hr), card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [mem_Icc] at h1 h2; omega), Nat.card_Icc, Nat.card_Icc]
    omega
  · rw [show Icc 0 (min h L) ∪ Icc (r + 1) L = Icc 0 L by
      ext x; simp only [mem_union, mem_Icc]; omega, Nat.card_Icc]
    omega

private lemma nsmul_unshifted_block {L N : ℕ} {P : Finset ℕ} (h0 : 0 ∈ P) (hP : P ⊆ Icc 0 L)
    (hN : 2 * L + 2 ≤ N) :
    ∀ {b : ℕ}, 1 ≤ b → b • (P ∪ Icc (L + 1) N) = ((b • P) ∩ Icc 0 L) ∪ Icc (L + 1) (b * N)
  | 0, hb => by omega
  | 1, _ => by simp only [one_nsmul, one_mul, inter_eq_left.mpr hP]
  | b + 2, _ => by
    set m := b + 1
    rw [show b + 2 = m + 1 from rfl, succ_nsmul,
      nsmul_unshifted_block h0 hP hN (b := m) (by omega)]
    have hmN := Nat.le_mul_of_pos_left N (show 1 ≤ m by omega)
    have hmul : (m + 1) * N = m * N + N := by ring
    ext x
    simp only [mem_add, mem_union, mem_inter, mem_Icc]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      have hzN : z ≤ N := hz.elim (fun h ↦ (mem_Icc.mp (hP h)).2.trans (by omega)) (·.2)
      have hyN : y ≤ m * N := hy.elim (fun h ↦ h.2.2.trans (by omega)) (·.2)
      by_cases hhi : L + 1 ≤ y + z
      · exact Or.inr ⟨hhi, by omega⟩
      · have hmem : y + z ∈ (m + 1) • P := by
          rw [succ_nsmul]
          exact add_mem_add (hy.elim (·.1) (by omega)) (hz.elim id (by omega))
        exact Or.inl ⟨hmem, Nat.zero_le _, by omega⟩
    · rintro (⟨hu, _, huL⟩ | ⟨hlo, hhi⟩)
      · rw [succ_nsmul, mem_add] at hu
        rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        exact ⟨u₁, Or.inl ⟨hu₁, Nat.zero_le _, by omega⟩, u₂, Or.inl hu₂, rfl⟩
      · by_cases hlow : x ≤ N
        · exact ⟨0, Or.inl ⟨by simpa using mul_mem_nsmul_nat h0 m, le_rfl, Nat.zero_le _⟩,
            x, Or.inr ⟨hlo, hlow⟩, zero_add x⟩
        · have hx : x ∈ Icc (L + 1) (m * N) + Icc (L + 1) N := by
            rw [Icc_add_Icc_nat (by omega) (by omega), mem_Icc]
            omega
          rcases mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
          exact ⟨y, Or.inr (mem_Icc.mp hy), z, Or.inr (mem_Icc.mp hz), rfl⟩

private lemma append_gadget_step {n H L M : ℕ} (hH : 1 ≤ H) (hL : 1 ≤ L)
    (A : Fin n → Finset ℕ) (hIcc : ∀ i, Icc 0 L ⊆ A i) (hM : ∀ i, M ∈ A i)
    (hsub : ∀ i, A i ⊆ Icc 0 M) (P : Fin n → Finset ℕ)
    (hP0 : ∀ i, 0 ∈ P i) (hPsub : ∀ i, P i ⊆ Icc 0 L) :
    ∃ (A' : Fin n → Finset ℕ) (M' : ℕ) (C_step : Fin H → ℕ),
      (∀ i, Icc 0 L ⊆ A' i) ∧ (∀ i, M' ∈ A' i) ∧ (∀ i, A' i ⊆ Icc 0 M') ∧
      (∀ h : Fin H, ∀ i : Fin n,
        #((h.val + 1) • A' i) =
          #((h.val + 1) • A i) + C_step h + #(((h.val + 1) • P i) ∩ Icc 0 L)) ∧
      (∀ h : ℕ, H < h → ∀ i j : Fin n, h • A i = h • A j →
        (h • P i) ∩ Icc 0 L = Icc 0 L → (h • P j) ∩ Icc 0 L = Icc 0 L → h • A' i = h • A' j) := by
  -- Step 1: Set block size `N` and shift `K`, and bound elements of `J i`.
  let N : ℕ := M + 2 * L + 2
  let K : ℕ := H * N + 1
  let J : Fin n → Finset ℕ := fun i ↦ P i ∪ Icc (L + 1) N
  let A' : Fin n → Finset ℕ := fun i ↦ A i ∪ (J i).image (K + ·)
  have h0A : ∀ i, 0 ∈ A i := fun i ↦ hIcc i (mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hJ_bds : ∀ i, ∀ u ∈ J i, u ≤ N := fun i u hu ↦ (mem_union.mp hu).elim
    (fun h ↦ (mem_Icc.mp (hPsub i h)).2.trans (by omega)) (fun h ↦ (mem_Icc.mp h).2)
  -- Step 2: Identify every intermediate mixed block `(h - b) • A i + b • J i` as a full interval.
  have hmid : ∀ (i : Fin n) {h b : ℕ}, 1 ≤ b → b < h →
      (h - b) • A i + b • J i = Icc 0 (b * N + (h - b) * M) := fun i h b hb1 hbh ↦ by
    have hbl := nsmul_unshifted_block (N := N) (hP0 i) (hPsub i) (by omega) hb1
    have hlen : L + 1 + M ≤ b * N := (by omega : L + 1 + M ≤ N).trans (Nat.le_mul_of_pos_left N hb1)
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
      have hu_le := nsmul_le_mul (fun a ha ↦ (mem_Icc.mp (hsub i ha)).2) hu
      have hv_le := nsmul_le_mul (hJ_bds i) hv
      exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · have hx2 := (mem_Icc.mp hx).2
      by_cases hlow : x ≤ L
      · exact mem_add.mpr ⟨x, mem_nsmul_of_zero_mem (h0A i)
          (hIcc i (mem_Icc.mpr ⟨Nat.zero_le _, hlow⟩)) (by omega), 0,
          hbl ▸ mem_union_left _ (mem_inter.mpr ⟨by simpa using mul_mem_nsmul_nat (hP0 i) b,
            mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩), add_zero x⟩
      · have hxmem : x ∈ (h - b) • A i + Icc (L + 1) (b * N) := by
          rw [nsmul_add_Icc_eq (h0A i) (hM i) (hsub i) hlen (h - b), mem_Icc]
          exact ⟨by omega, hx2⟩
        rcases mem_add.mp hxmem with ⟨u, hu, v, hv, rfl⟩
        exact mem_add.mpr ⟨u, hu, v, hbl ▸ mem_union_right _ hv, rfl⟩
  -- Step 3: Verify invariants, finite-horizon cardinalities, and post-horizon stabilization.
  refine ⟨A', K + N, fun h ↦
      (∑ b ∈ Icc 1 h.val, (b * N + (h.val + 1 - b) * M + 1)) + ((h.val + 1) * N - L),
    fun i ↦ (hIcc i).trans subset_union_left,
    fun i ↦ mem_union_right _ (mem_image.mpr ⟨N, mem_union_right _ (mem_Icc.mpr ⟨by omega, le_rfl⟩),
      rfl⟩),
    fun i z hz ↦ (mem_union.mp hz).elim
      (fun h1 ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp (hsub i h1)).2.trans (by omega)⟩)
      (fun h2 ↦ by
        rcases mem_image.mp h2 with ⟨u, hu, rfl⟩
        have := hJ_bds i u hu
        exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
    fun h i ↦ ?_, fun h hh i j hAeq hPi hPj ↦ ?_⟩
  · set m := h.val + 1
    have hm1 : 1 ≤ m := Nat.succ_pos h.val
    rw [card_nsmul_union_shift (fun a ha ↦ (mem_Icc.mp (hsub i ha)).2) (hJ_bds i) (by omega)
        (by omega) (Nat.succ_le_of_lt h.isLt),
      show Icc 0 m = insert 0 (insert m (Icc 1 h.val)) by
        ext b; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp [m]), sum_insert (by simp [m]),
      show #((m - 0) • A i + 0 • J i) = #(m • A i) by simp,
      show #((m - m) • A i + m • J i) = #((m • P i) ∩ Icc 0 L) + (m * N - L) by
        simp only [Nat.sub_self, zero_nsmul, zero_add]
        rw [nsmul_unshifted_block (N := N) (hP0 i) (hPsub i) (by omega) hm1,
          card_union_of_disjoint (disjoint_left.mpr fun z hz1 hz2 ↦ by
            have := (mem_Icc.mp (mem_inter.mp hz1).2).2
            have := (mem_Icc.mp hz2).1
            omega),
          Nat.card_Icc]
        have := Nat.le_mul_of_pos_left N hm1
        omega,
      sum_congr rfl fun b hb ↦ show #((m - b) • A i + b • J i) = b * N + (m - b) * M + 1 by
        rw [hmid i (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega), Nat.card_Icc]
        omega]
    dsimp only [m]
    omega
  · rw [nsmul_union_eq_biUnion_Icc, nsmul_union_eq_biUnion_Icc]
    refine biUnion_congr rfl fun b hb ↦ ?_
    have hbh := (mem_Icc.mp hb).2
    by_cases hb0 : b = 0
    · subst hb0; simp [hAeq]
    · by_cases hbm : b = h
      · subst hbm
        simp only [Nat.sub_self, zero_nsmul, zero_add, nsmul_image_add_left]
        rw [nsmul_unshifted_block (N := N) (hP0 i) (hPsub i) (by omega) (by omega),
          nsmul_unshifted_block (N := N) (hP0 j) (hPsub j) (by omega) (by omega), hPi, hPj]
      · simp only [nsmul_image_add_left, add_image_add_left]
        rw [hmid i (by omega) (by omega), hmid j (by omega) (by omega)]

private theorem exists_finset_nat_horizon_control {n H : ℕ} (hH : 1 ≤ H)
    (w : Fin n → Fin H → ℕ) :
    ∃ (A : Fin n → Finset ℕ) (C_fin : Fin H → ℕ) (M_A : ℕ),
      (∀ i, Icc 0 (H + 1) ⊆ A i) ∧ (∀ i, M_A ∈ A i) ∧ (∀ i, A i ⊆ Icc 0 M_A) ∧
      (∀ h : Fin H, ∀ i : Fin n, #((h.val + 1) • A i) = C_fin h + w i h) ∧
      (∀ h : ℕ, H < h → ∀ i j : Fin n, h • A i = h • A j) := by
  classical
  -- Step 1: Set `L = H + 1` and record basic `triGadget` invariants for induction on weight sum.
  set L := H + 1
  have hL : 1 ≤ L := by omega
  have htri0 : ∀ r, 0 ∈ triGadget L r := fun r ↦ by simp [triGadget]
  have htriS : ∀ r, triGadget L r ⊆ Icc 0 L := fun r x hx ↦ by
    simp only [triGadget, mem_union, mem_insert, mem_singleton, mem_Icc] at hx ⊢
    omega
  have htrifull : ∀ {h r}, H < h → (h • triGadget L r) ∩ Icc 0 L = Icc 0 L := fun {h r} hh ↦ by
    rw [nsmul_triGadget_inter_Icc_eq (by omega), min_eq_right (by omega)]
    ext x
    simp only [mem_union, mem_Icc]
    omega
  -- Step 2: Induct on the total weight `s = ∑ p, w p.1 p.2`.
  generalize hs : (∑ p : Fin n × Fin H, w p.1 p.2) = s
  induction s generalizing w with
  | zero =>
    have hw0 : ∀ i r, w i r = 0 := fun i r ↦ Nat.eq_zero_of_le_zero
      ((single_le_sum (f := fun p : Fin n × Fin H ↦ w p.1 p.2) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ (i, r))).trans hs.le)
    refine ⟨fun _ ↦ Icc 0 L, fun h ↦ (h.val + 1) * L + 1, L, fun _ ↦ Subset.rfl,
      fun _ ↦ mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, fun _ ↦ Subset.rfl, fun h i ↦ ?_,
      fun _ _ _ _ ↦ rfl⟩
    rw [nsmul_Icc_nat_eq (Nat.zero_le L), Nat.card_Icc, hw0 i h, mul_zero]
    dsimp only
    omega
  | succ s ih =>
    -- Step 3: Decrement one positive weight `(i₀, r₀)` and apply `append_gadget_step` twice.
    have hex : ∃ p₀ : Fin n × Fin H, 0 < w p₀.1 p₀.2 := by
      by_contra hnone
      push Not at hnone
      have := sum_eq_zero fun p (_ : p ∈ univ) ↦ Nat.eq_zero_of_le_zero (hnone p)
      omega
    rcases hex with ⟨⟨i₀, r₀⟩, hpos⟩
    dsimp only at hpos
    let w' : Fin n → Fin H → ℕ := fun i r ↦ if (i, r) = (i₀, r₀) then w i r - 1 else w i r
    have hsum' : (∑ p : Fin n × Fin H, w' p.1 p.2) = s := by
      have h1 :
          ∑ p ∈ univ.erase (i₀, r₀), w' p.1 p.2 = ∑ p ∈ univ.erase (i₀, r₀), w p.1 p.2 :=
        sum_congr rfl fun ⟨i, r⟩ hp ↦ by
          dsimp only [w']
          split_ifs with h
          · exact absurd h (mem_erase.mp hp).1
          · rfl
      have h2 := add_sum_erase univ (fun p : Fin n × Fin H ↦ w' p.1 p.2) (mem_univ (i₀, r₀))
      have h3 := add_sum_erase univ (fun p : Fin n × Fin H ↦ w p.1 p.2) (mem_univ (i₀, r₀))
      have h4 : w' i₀ r₀ = w i₀ r₀ - 1 := by simp [w']
      dsimp only at h2 h3
      omega
    obtain ⟨A, C_fin, M_A, hIcc, hMA, hsub, hfin, hgt⟩ := ih w' hsum'
    obtain ⟨A₁, M₁, C₁, hIcc₁, hM₁, hsub₁, hfin₁, hgt₁⟩ := append_gadget_step hH hL A hIcc hMA hsub
      (fun i ↦ triGadget L (if i =
          i₀ then r₀.val + 1 else r₀.val)) (fun _ ↦ htri0 _) (fun _ ↦ htriS _)
    obtain ⟨A₂, M₂, C₂, hIcc₂, hM₂, hsub₂, hfin₂, hgt₂⟩ := append_gadget_step hH hL A₁ hIcc₁ hM₁
      hsub₁ (fun i ↦ triGadget L (if i = i₀ then r₀.val + 1 else r₀.val + 2))
      (fun _ ↦ htri0 _) (fun _ ↦ htriS _)
    refine ⟨A₂, fun h ↦ C_fin h + C₁ h + C₂ h + #(((h.val + 1) • triGadget L r₀.val) ∩ Icc 0 L) +
        #(((h.val + 1) • triGadget L (r₀.val + 2)) ∩ Icc 0 L),
      M₂, hIcc₂, hM₂, hsub₂, fun h i ↦ ?_, fun h hh i j ↦
      hgt₂ h hh i j (hgt₁ h hh i j (hgt h hh i j) (htrifull hh) (htrifull hh))
        (htrifull hh) (htrifull hh)⟩
    rw [hfin₂ h i, hfin₁ h i, hfin h i]
    have hsd : #(((h.val + 1) • triGadget L (r₀.val + 1)) ∩ Icc 0 L) +
        #(((h.val + 1) • triGadget L (r₀.val + 1)) ∩ Icc 0 L) =
        #(((h.val + 1) • triGadget L r₀.val) ∩ Icc 0 L) +
        #(((h.val + 1) • triGadget L (r₀.val + 2)) ∩ Icc 0 L) + if h = r₀ then 1 else 0 := by
      have hr2 := r₀.isLt
      rw [card_nsmul_triGadget_inter_Icc (by omega) (Nat.succ_pos _),
        card_nsmul_triGadget_inter_Icc (by omega) (Nat.succ_pos _),
        card_nsmul_triGadget_inter_Icc (by omega) (Nat.succ_pos _)]
      by_cases hr : h = r₀
      · subst hr; simp; omega
      · have : h.val ≠ r₀.val := fun e ↦ hr (Fin.ext e)
        simp [hr]
        omega
    simp only [w', Prod.mk.injEq]
    by_cases hi : i = i₀
    · subst hi
      by_cases hr : h = r₀
      · subst hr; simp only [↓reduceIte, and_self] at hsd ⊢; omega
      · simp only [↓reduceIte, hr, and_false] at hsd ⊢; omega
    · simp [hi]; omega

private lemma card_nsmul_image_intCast (A : Finset ℕ) (h : ℕ) :
    #(h • A.image (Nat.cast : ℕ → ℤ)) = #(h • A) := by
  have heq : h • A.image (Nat.cast : ℕ → ℤ) = (h • A).image (Nat.cast : ℕ → ℤ) := by
    induction h with
    | zero => ext z; simp
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul, ih]
      ext z
      simp only [mem_add, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Nat.cast_add a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨(a : ℤ), ⟨a, ha, rfl⟩, (b : ℤ), ⟨b, hb, rfl⟩, (Nat.cast_add a b).symm⟩
  rw [heq, card_image_of_injective _ Nat.cast_injective]

/-- **Fox–Kravitz–Zhang exact difference theorem (`n + 1` sets)**: for any `n, H : ℕ` and any
integer difference table `t : Fin H → Fin n → ℤ`, there exist nonempty finite subsets
`B : Fin (n + 1) → Finset ℤ` such that
`(#((h.1 + 1) • B i.castSucc) : ℤ) - (#((h.1 + 1) • B i.succ) : ℤ) = t h i` for all `h, i`. -/
theorem fox_kravitz_zhang_n {n H : ℕ} (t : Fin H → Fin n → ℤ) :
    ∃ B : Fin (n + 1) → Finset ℤ, (∀ i, (B i).Nonempty) ∧
      ∀ h : Fin H, ∀ i : Fin n,
        (#((h.val + 1) • B i.castSucc) : ℤ) - (#((h.val + 1) • B i.succ) : ℤ) = t h i := by
  by_cases hH : H = 0
  · subst hH
    exact ⟨fun _ ↦ {0}, fun _ ↦ singleton_nonempty 0, fun h ↦ Fin.elim0 h⟩
  · -- Step 1: Convert prescribed differences `t` into nonnegative weights `w` via shifted cumsums.
    let s : Fin H → Fin (n + 1) → ℤ := fun h j ↦
      - ∑ k ∈ univ.filter (fun k : Fin n ↦ k.val < j.val), t h k
    have hs_diff : ∀ h : Fin H, ∀ i : Fin n, s h i.castSucc - s h i.succ = t h i := fun h i ↦ by
      have hf : univ.filter (fun k : Fin n ↦ k.val < i.succ.val) =
          insert i (univ.filter (fun k : Fin n ↦ k.val < i.castSucc.val)) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ,
          Fin.val_castSucc, Fin.ext_iff]
        omega
      dsimp only [s]
      rw [hf, sum_insert (by simp)]
      ring
    let m : Fin H → ℕ := fun h ↦ univ.sup fun j : Fin (n + 1) ↦ (- s h j).toNat
    let w : Fin (n + 1) → Fin H → ℕ := fun j h ↦ (s h j + (m h : ℤ)).toNat
    have hw_cast : ∀ j h, (w j h : ℤ) = s h j + (m h : ℤ) := fun j h ↦ Int.toNat_of_nonneg (by
      have : (- s h j).toNat ≤ m h :=
        le_sup (f := fun x : Fin (n + 1) ↦ (- s h x).toNat) (mem_univ j)
      omega)
    -- Step 2: Realize `w` on `ℕ` using `exists_finset_nat_horizon_control` and embed into `ℤ`.
    obtain ⟨A, C_fin, _, hIcc, _, _, hfin, _⟩ :=
      exists_finset_nat_horizon_control (Nat.pos_of_ne_zero hH) w
    refine ⟨fun i ↦ (A i).image (Nat.cast : ℕ → ℤ),
      fun i ↦ ⟨0, mem_image.mpr ⟨0, hIcc i (mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩), rfl⟩⟩,
      fun h i ↦ ?_⟩
    rw [card_nsmul_image_intCast, card_nsmul_image_intCast, hfin h i.castSucc, hfin h i.succ]
    push_cast
    rw [hw_cast i.castSucc h, hw_cast i.succ h]
    linarith [hs_diff h i]

/-- **Fox–Kravitz–Zhang exact difference theorem (`2` sets)**: for any `H : ℕ` and any integer
sequence `t : Fin H → ℤ`, there exist nonempty finite subsets `A, B : Finset ℤ` such that
`(#((h.1 + 1) • A) : ℤ) - (#((h.1 + 1) • B) : ℤ) = t h` for all `h : Fin H`. -/
theorem fox_kravitz_zhang {H : ℕ} (t : Fin H → ℤ) :
    ∃ A B : Finset ℤ, A.Nonempty ∧ B.Nonempty ∧
      ∀ h : Fin H, (#((h.val + 1) • A) : ℤ) - (#((h.val + 1) • B) : ℤ) = t h := by
  obtain ⟨B, hne, hdiff⟩ := fox_kravitz_zhang_n (n := 1) (fun h (_ : Fin 1) ↦ t h)
  exact ⟨B 0, B 1, hne 0, hne 1, fun h ↦ hdiff h 0⟩

/-- **Kravitz all-horizon sumset size race theorem**: for any `n, H : ℕ`, any finite sequence of
relative order types `τ : Fin H → Fin n → α`, and any asymptotic order type `τ_inf : Fin n → β`
in linear orders, there exist nonempty finite subsets `A : Fin n → Finset ℤ` such that
`PaperLib.Fin.HasSameOrderType (fun i ↦ #((h.1 + 1) • A i)) (τ h)` for every `h : Fin H` and
`PaperLib.Fin.HasSameOrderType (fun i ↦ #(h • A i)) τ_inf` for every `h > H`. -/
theorem kravitz_sumset_race {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n H : ℕ} (τ : Fin H → Fin n → α) (τ_inf : Fin n → β) :
    ∃ A : Fin n → Finset ℤ, (∀ i, (A i).Nonempty) ∧
      (∀ h : Fin H, PaperLib.Fin.HasSameOrderType (fun i ↦ #((h.val + 1) • A i)) (τ h)) ∧
      (∀ h : ℕ, H < h → PaperLib.Fin.HasSameOrderType (fun i ↦ #(h • A i)) τ_inf) := by
  -- Step 1: Normalize `τ_inf` to positive integer ranks `r i ≤ n` and handle `H = 0` directly.
  let r : Fin n → ℕ := PaperLib.Fin.orderTypeRank τ_inf
  have hr_le : ∀ i, r i ≤ n := PaperLib.Fin.orderTypeRank_le τ_inf
  have hr_ord : PaperLib.Fin.HasSameOrderType r τ_inf :=
    PaperLib.Fin.hasSameOrderType_orderTypeRank τ_inf
  by_cases hH : H = 0
  · subst hH
    refine ⟨fun i ↦ (Icc 0 (r i)).image (Nat.cast : ℕ → ℤ),
      fun i ↦ ⟨0, mem_image.mpr ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, rfl⟩⟩,
      fun h ↦ Fin.elim0 h, fun h hh i j ↦ ?_⟩
    dsimp only
    rw [card_nsmul_image_intCast, card_nsmul_image_intCast,
      nsmul_Icc_nat_eq (Nat.zero_le _), nsmul_Icc_nat_eq (Nat.zero_le _),
      Nat.card_Icc, Nat.card_Icc, mul_zero]
    exact (by
      simp only [Nat.sub_zero, Nat.add_le_add_iff_right]
      exact mul_le_mul_iff_right₀ hh :
        h * r i + 1 - 0 ≤ h * r j + 1 - 0 ↔ r i ≤ r j).trans (hr_ord i j)
  · -- Step 2: For `H ≥ 1`, realize compensating finite-horizon weights `w` via `S i`,
    -- then adjoin shifted intervals `J i = Icc 0 (M_S + r i)` at separation `K`.
    let tri : ℕ → ℕ := fun m ↦ ∑ b ∈ Icc 1 m, b
    let w : Fin n → Fin H → ℕ := fun i h ↦
      (n - r i) * tri (h.val + 1) + PaperLib.Fin.orderTypeRank (τ h) i
    obtain ⟨S, C_fin, M_S, hIcc, hMS, hsub, hfin, hgt⟩ :=
      exists_finset_nat_horizon_control (Nat.pos_of_ne_zero hH) w
    have h0 : ∀ i, 0 ∈ S i := fun i ↦ hIcc i (mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
    let K : ℕ := H * (M_S + n) + 1
    let J : Fin n → Finset ℕ := fun i ↦ Icc 0 (M_S + r i)
    let A_nat : Fin n → Finset ℕ := fun i ↦ S i ∪ (J i).image (K + ·)
    have hblk : ∀ (i : Fin n) {h b : ℕ}, 1 ≤ b → b ≤ h →
        (h - b) • S i + b • J i = Icc 0 (h * M_S + b * r i) := fun i h b hb1 hbh ↦ by
      have hlen : 0 + M_S ≤ b * (M_S + r i) := by
        have := Nat.le_mul_of_pos_left M_S hb1
        rw [mul_add]
        omega
      rw [nsmul_Icc_nat_eq (Nat.zero_le _) b, mul_zero,
        nsmul_add_Icc_eq (h0 i) (hMS i) (hsub i) hlen (h - b)]
      congr 1
      zify [hbh]
      ring
    refine ⟨fun i ↦ (A_nat i).image (Nat.cast : ℕ → ℤ),
      fun i ↦ ⟨0, mem_image.mpr ⟨0, mem_union_left _ (h0 i), rfl⟩⟩, fun h i j ↦ ?_,
      fun h hh i j ↦ ?_⟩
    · -- Step 3: Finite-horizon exact order-type verification for `1 ≤ h.1 + 1 ≤ H`.
      dsimp only
      set m := h.val + 1
      have hcard : ∀ k : Fin n, #(m • A_nat k) =
          C_fin h + m * (m * M_S + 1) + n * tri m +
            PaperLib.Fin.orderTypeRank (τ h) k := fun k ↦ by
        rw [card_nsmul_union_shift (fun a ha ↦ (mem_Icc.mp (hsub k ha)).2)
            (fun a ha ↦ (mem_Icc.mp ha).2.trans (by have := hr_le k; omega))
            (Nat.le_add_right M_S n) (by omega) (Nat.succ_le_of_lt h.isLt),
          show Icc 0 m = insert 0 (Icc 1 m) by ext b; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), Nat.sub_zero, zero_nsmul, add_zero, hfin h k,
          sum_congr rfl fun b hb ↦ show #((m - b) • S k + b • J k) = (m * M_S + 1) + r k * b by
            rw [hblk k (mem_Icc.mp hb).1 (mem_Icc.mp hb).2, Nat.card_Icc]
            have := mul_comm b (r k)
            omega,
          sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, ← mul_sum,
          show m + 1 - 1 = m by omega]
        have htri_sum : (n - r k) * tri m + r k * tri m = n * tri m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (hr_le k)]
        change C_fin h + ((n - r k) * tri m + PaperLib.Fin.orderTypeRank (τ h) k) +
          (m * (m * M_S + 1) + r k * tri m) = _
        omega
      rw [card_nsmul_image_intCast, card_nsmul_image_intCast, hcard i, hcard j]
      exact (by
        omega : C_fin h + m * (m * M_S + 1) + n * tri m + PaperLib.Fin.orderTypeRank (τ h) i ≤
          C_fin h + m * (m * M_S + 1) + n * tri m + PaperLib.Fin.orderTypeRank (τ h) j ↔
          PaperLib.Fin.orderTypeRank (τ h) i ≤ PaperLib.Fin.orderTypeRank (τ h) j).trans
        (PaperLib.Fin.hasSameOrderType_orderTypeRank (τ h) i j)
    · -- Step 4: Post-horizon (`h > H`) inclusion monotonicity and strict maximum separation.
      dsimp only
      rw [card_nsmul_image_intCast, card_nsmul_image_intCast]
      have hsub_le : ∀ a b : Fin n, r a ≤ r b → h • A_nat a ⊆ h • A_nat b := fun a b hab ↦ by
        rw [nsmul_union_eq_biUnion_Icc, nsmul_union_eq_biUnion_Icc]
        refine biUnion_mono fun c hc ↦ ?_
        by_cases hc0 : c = 0
        · subst hc0; simp [hgt h hh a b]
        · rw [nsmul_image_add_left, add_image_add_left, nsmul_image_add_left, add_image_add_left,
            hblk a (by omega) (mem_Icc.mp hc).2, hblk b (by omega) (mem_Icc.mp hc).2]
          exact image_subset_image
            (Icc_subset_Icc_right (by have := Nat.mul_le_mul_left c hab; omega))
      refine (show #(h • A_nat i) ≤ #(h • A_nat j) ↔ r i ≤ r j from
        ⟨fun hij ↦ by
          by_contra hlt
          have hji : r j < r i := lt_of_not_ge hlt
          have hss : h • A_nat j ⊂ h • A_nat i := _root_.Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub_le j i hji.le, fun heq ↦ by
              have hmem : h * (K + (M_S + r i)) ∈ h • A_nat i :=
                mul_mem_nsmul_nat (mem_union_right _ (mem_image.mpr
                  ⟨M_S + r i, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩)) h
              have hle := nsmul_le_mul (hi := K + (M_S + r j)) (fun a ha ↦ (mem_union.mp ha).elim
                (fun hS ↦ (mem_Icc.mp (hsub j hS)).2.trans (by omega))
                (fun hI ↦ by
                  rcases mem_image.mp hI with ⟨u, hu, rfl⟩
                  have := (mem_Icc.mp hu).2
                  omega)) (heq ▸ hmem)
              have hlt_mul := Nat.mul_lt_mul_of_pos_left
                (by omega : K + (M_S + r j) < K + (M_S + r i)) (by omega : 0 < h)
              omega⟩
          exact absurd (card_lt_card hss) (not_lt.mpr hij),
        fun hij ↦ card_le_card (hsub_le i j hij)⟩).trans (hr_ord i j)

end PaperLib.Finset

/-! ### Discrete sumset-size race API (`Finset`) -/

namespace Finset

/-- **Fox–Kravitz–Zhang sumset difference realization**: for any `n, H : ℕ` and any prescribed
differences `m : ℕ → ℕ → ℤ`, there exist nonempty finite sets `A : Fin n → Finset ℤ` such that
`(#(h • A i) : ℤ) - (#(h • A (i + 1)) : ℤ) = m i h` for all `i + 1 < n` and `1 ≤ h ≤ H`. -/
theorem exists_card_nsmul_sub_eq (n H : ℕ) (m : ℕ → ℕ → ℤ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
        (#(h • A ⟨i, Nat.lt_of_succ_lt hi⟩) : ℤ) - (#(h • A ⟨i + 1, hi⟩) : ℤ) = m i h := by
  rcases n with _ | n'
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ hi ↦ by omega⟩
  · obtain ⟨B, hBne, hBdiff⟩ := PaperLib.Finset.fox_kravitz_zhang_n (n := n') (H := H)
      (fun h i ↦ m i.val (h.val + 1))
    refine ⟨B, hBne, fun i hi h hh1 hhH ↦ ?_⟩
    have hstep := hBdiff ⟨h - 1, by omega⟩ ⟨i, by omega⟩
    simpa [Fin.castSucc_mk, Fin.succ_mk, show h - 1 + 1 = h by omega] using hstep

example :
    let A : Fin 2 → Finset ℤ := ![{0, 1, 2}, {0, 1, 3}]
    (∀ i, (A i).Nonempty) ∧
      ((#(1 • A 0) : ℤ) - (#(1 • A 1) : ℤ) = 0) ∧
      ((#(2 • A 0) : ℤ) - (#(2 • A 1) : ℤ) = -1) := by
  decide

/-- **Péringuey–de Roton oscillating sumset race**: for every `m : ℕ`, there exist nonempty
finite sets `A, B ⊆ ℤ` of equal cardinality `#A = #B` and a strictly increasing sequence of
positive multiplicities `h 0 < h 1 < ... < h (m - 1)` along which `#(h i • A)` and `#(h i • B)`
alternate strictly in inequality direction (`<` for `Odd (i + 1)`, `>` for `Even (i + 1)`). -/
theorem exists_oscillating_card_nsmul (m : ℕ) :
    ∃ (A B : Finset ℤ) (h : Fin m → ℕ),
      A.Nonempty ∧ B.Nonempty ∧ StrictMono h ∧ (∀ i, 0 < h i) ∧ #A = #B ∧
      ∀ i : Fin m,
        (Odd (i.val + 1) → #(h i • A) < #(h i • B)) ∧
        (Even (i.val + 1) → #(h i • A) > #(h i • B)) := by
  let diff : ℕ → ℕ → ℤ := fun _ k ↦ if k ≤ 1 then 0 else if Even k then -1 else 1
  obtain ⟨C, hC_ne, hC_diff⟩ := exists_card_nsmul_sub_eq 2 (m + 1) diff
  let h : Fin m → ℕ := fun i ↦ i.val + 2
  refine ⟨C 0, C 1, h, hC_ne 0, hC_ne 1, fun i j hij ↦ by simpa [h] using hij,
    fun i ↦ by simp [h], ?_, fun i ↦ ?_⟩
  · have h1 := hC_diff 0 (by omega) 1 le_rfl (by omega)
    simp only [one_nsmul, diff, le_refl, ↓reduceIte] at h1
    change (#(C 0) : ℤ) - (#(C 1) : ℤ) = 0 at h1; omega
  · have hi := hC_diff 0 (by omega) (h i) (by simp [h]) (by dsimp [h]; omega)
    change (#(h i • C 0) : ℤ) - (#(h i • C 1) : ℤ) = diff 0 (h i) at hi
    have hne1 : ¬ h i ≤ 1 := by simp [h]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hev : Even (h i) := ⟨k + 1, by simp [h]; omega⟩
      simp only [diff, hne1, ↓reduceIte, hev] at hi; omega
    · have hnev : ¬ Even (h i) := fun ⟨r, hr⟩ ↦ by simp only [h] at hr; omega
      simp only [diff, hne1, ↓reduceIte, hnev] at hi; omega

/-- **Kravitz's sumset-size race theorem**: for any `n, H : ℕ`, any finite sequence of `n`-tuples
`u 1, ..., u H : Fin n → ℤ`, and any asymptotic `n`-tuple `uInf : Fin n → ℤ`, there exist
nonempty finite sets `A : Fin n → Finset ℤ` such that the order normalization of `i ↦ #(h • A i)`
agrees with `Tuple.orderNorm (u h)` for `1 ≤ h ≤ H` and with `Tuple.orderNorm uInf` for all
`h > H`. -/
theorem exists_orderNorm_card_nsmul_eq (n H : ℕ) (u : ℕ → Fin n → ℤ) (uInf : Fin n → ℤ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm (u h)) ∧
      (∀ h, H < h → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm uInf) := by
  obtain ⟨A, hAne, h_le, h_gt⟩ :=
    PaperLib.Finset.kravitz_sumset_race (fun h : Fin H ↦ u (h.val + 1)) uInf
  refine ⟨A, hAne, fun h hh1 hhH ↦ ?_, fun h hh ↦
    (Tuple.orderNorm_eq_orderNorm_iff _ _).mpr (h_gt h hh)⟩
  simpa [show h - 1 + 1 = h by omega] using
    (Tuple.orderNorm_eq_orderNorm_iff _ _).mpr (h_le ⟨h - 1, by omega⟩)

/-- Natural-number version of `Finset.exists_orderNorm_card_nsmul_eq`: realizing any prescribed
sequence of `ℕ`-valued order-normalized profiles `u 1, ..., u H` and asymptotic profile `uInf`. -/
theorem exists_orderNorm_card_nsmul_eq_nat (n H : ℕ) (u : ℕ → Fin n → ℕ) (uInf : Fin n → ℕ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm (u h)) ∧
      (∀ h, H < h → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm uInf) := by
  obtain ⟨A, hA_ne, h_le, h_gt⟩ :=
    exists_orderNorm_card_nsmul_eq n H (fun h i ↦ (u h i : ℤ)) (fun i ↦ (uInf i : ℤ))
  exact ⟨A, hA_ne,
    fun h hh1 hh2 ↦ (h_le h hh1 hh2).trans
      (Tuple.orderNorm_comp_of_strictMono Nat.strictMono_cast _),
    fun h hh ↦ (h_gt h hh).trans (Tuple.orderNorm_comp_of_strictMono Nat.strictMono_cast _)⟩

end Finset

/-! ### Haar-measure sumset races in non-torsion LCA groups -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

private lemma zsmul_injective_of_addOrderOf_eq_zero {G : Type*} [AddCommGroup G]
    {g : G} (hg : addOrderOf g = 0) : Function.Injective (fun k : ℤ ↦ k • g) := by
  intro k₁ k₂ hEq
  dsimp only at hEq
  by_contra hne
  have hsub : (k₁ - k₂) • g = 0 := by rw [sub_zsmul, hEq]; abel
  have hnat : (k₁ - k₂).natAbs • g = 0 := by
    rcases Int.natAbs_eq (k₁ - k₂) with h | h
    · simpa [← natCast_zsmul, ← h] using hsub
    · have hneg : -(((k₁ - k₂).natAbs : ℤ) • g) = 0 := by rw [← neg_zsmul, ← h]; exact hsub
      simpa [← natCast_zsmul] using neg_eq_zero.mp hneg
  exact (addOrderOf_eq_zero_iff'.mp hg _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))) hnat

private lemma exists_open_nhds_zero_sumsetNsmul_subset {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] :
    ∀ (m : ℕ) {W : Set G}, W ∈ 𝓝 (0 : G) →
      ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ Set.sumsetNsmul m U ⊆ W
  | 0, _, hW => ⟨Set.univ, isOpen_univ, trivial, by simp [mem_of_mem_nhds hW]⟩
  | m + 1, W, hW => by
    have hpre : (fun p : G × G ↦ p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0 : G), (0 : G)) := by
      simpa using continuous_add.continuousAt.preimage_mem_nhds (by simpa using hW)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨T₁, hT₁, T₂, hT₂, hsub⟩
    obtain ⟨U₁, hU₁o, hU₁0, hU₁s⟩ := exists_open_nhds_zero_sumsetNsmul_subset m hT₁
    obtain ⟨V₂, hV₂s, hV₂o, hV₂0⟩ := mem_nhds_iff.mp hT₂
    refine ⟨U₁ ∩ V₂, hU₁o.inter hV₂o, ⟨hU₁0, hV₂0⟩, fun z hz ↦ ?_⟩
    rw [Set.sumsetNsmul_succ] at hz
    rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact hsub (Set.mk_mem_prod
      (hU₁s (Set.sumsetNsmul_mono m Set.inter_subset_left hx)) (hV₂s hy.2))

private lemma neg_mem_sumsetNsmul {G : Type*} [AddCommGroup G] {U : Set G}
    (hsym : ∀ x ∈ U, -x ∈ U) : ∀ {h : ℕ} {x : G}, x ∈ Set.sumsetNsmul h U →
      -x ∈ Set.sumsetNsmul h U
  | 0, _, hx => by simp only [Set.sumsetNsmul_zero, Set.mem_singleton_iff] at hx ⊢; simp [hx]
  | h + 1, _, hx => by
    rw [Set.sumsetNsmul_succ, Set.mem_add] at hx ⊢
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    exact ⟨-y, neg_mem_sumsetNsmul hsym hy, -z, hsym z hz, (neg_add y z).symm⟩

private lemma isCompact_sumsetNsmul {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] {K : Set G} (hK : IsCompact K) : ∀ h : ℕ, IsCompact (Set.sumsetNsmul h K)
  | 0 => by simp
  | h + 1 => by
    rw [Set.sumsetNsmul_succ]
    exact (isCompact_sumsetNsmul hK h).add hK

private lemma sumsetNsmul_biUnion_vadd {G : Type*} [AddCommGroup G] (g : G) (S : Finset ℤ)
    (U : Set G) : ∀ h : ℕ,
      Set.sumsetNsmul h (⋃ b ∈ S, b • g +ᵥ U) = ⋃ c ∈ h • S, c • g +ᵥ Set.sumsetNsmul h U
  | 0 => by simp
  | h + 1 => by
    rw [Set.sumsetNsmul_succ, sumsetNsmul_biUnion_vadd g S U h, succ_nsmul]
    ext z
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_vadd_set, _root_.Finset.mem_add, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, hc, x, hx, rfl⟩, _, ⟨b, hb, y, hy, rfl⟩, rfl⟩
      exact ⟨c + b, ⟨c, hc, b, hb, rfl⟩, x + y, Set.add_mem_add hx hy, by simp [add_zsmul]; abel⟩
    · rintro ⟨_, ⟨c, hc, b, hb, rfl⟩, _, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨c • g + x, ⟨c, hc, x, hx, rfl⟩, b • g + y, ⟨b, hb, y, hy, rfl⟩,
        by simp [add_zsmul]; abel⟩

/-- **Haar-measure sumset race theorem for non-torsion LCA groups**: in any locally compact
Hausdorff topological abelian group `G` containing an element of infinite additive order and
equipped with an additive Haar measure `μ`, any finite sequence of relative order types
`u : Fin H → Fin n → α` in a linear order is realized by the Haar measures
`μ (Set.sumsetNsmul (h.1 + 1) (A i))` of open, measurable, nonempty, finite-measure subsets
`A i ⊆ G`. -/
theorem lca_nonTorsion_haar_sumset_race {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    (hnt : ∃ g : G, addOrderOf g = 0) {α : Type*} [LinearOrder α]
    {n H : ℕ} (u : Fin H → Fin n → α) :
    ∃ A : Fin n → Set G,
      (∀ i, IsOpen (A i)) ∧ (∀ i, MeasurableSet (A i)) ∧
      (∀ i, (A i).Nonempty) ∧ (∀ i, μ (A i) < ⊤) ∧
      ∀ h : Fin H, PaperLib.Fin.HasSameOrderType
        (fun i ↦ μ (Set.sumsetNsmul (h.val + 1) (A i))) (u h) := by
  classical
  -- Step 1: Realize the order types in `ℤ` via `kravitz_sumset_race` and embed via `k ↦ k • g₀`.
  obtain ⟨g₀, hg₀⟩ := hnt
  have hginj := zsmul_injective_of_addOrderOf_eq_zero hg₀
  obtain ⟨B, hBne, hBrace, _⟩ := PaperLib.Finset.kravitz_sumset_race u (fun _ : Fin n ↦ (0 : ℕ))
  let S : Finset ℤ := _root_.Finset.univ.biUnion fun i ↦
    _root_.Finset.univ.biUnion fun h : Fin H ↦ (h.val + 1) • B i
  let F : Finset G := ((S - S).erase 0).image fun d ↦ d • g₀
  have h0F : (0 : G) ∉ (F : Set G) := by
    simp only [_root_.Finset.mem_coe, F, _root_.Finset.mem_image, _root_.Finset.mem_erase]
    rintro ⟨d, ⟨hd0, _⟩, hdg⟩
    exact hd0 (hginj (by simpa using hdg))
  -- Step 2: Isolate a symmetric, precompact, open `0`-neighborhood `U` with `(2H) U ∩ F = ∅`.
  obtain ⟨U₀, hU₀o, hU₀0, hU₀s⟩ := exists_open_nhds_zero_sumsetNsmul_subset (2 * H)
    (F.finite_toSet.isClosed.isOpen_compl.mem_nhds h0F)
  obtain ⟨K, hKcpt, hKnhds⟩ := exists_compact_mem_nhds (0 : G)
  let V : Set G := U₀ ∩ (-U₀)
  let U : Set G := V ∩ interior K
  have hUo : IsOpen U := (hU₀o.inter hU₀o.neg).inter isOpen_interior
  have hU0 : (0 : G) ∈ U := ⟨⟨hU₀0, by simpa using hU₀0⟩, mem_interior_iff_mem_nhds.mpr hKnhds⟩
  have hVsym : ∀ x ∈ V, -x ∈ V := fun x ⟨h1, h2⟩ ↦ ⟨by simpa using h2, by simpa using h1⟩
  have hUK : U ⊆ K := Set.inter_subset_right.trans interior_subset
  -- Step 3: Form the fattened open sets `A i = ⋃ b ∈ B i, b • g₀ +ᵥ U` and check regularity.
  let A : Fin n → Set G := fun i ↦ ⋃ b ∈ B i, b • g₀ +ᵥ U
  have hAo : ∀ i, IsOpen (A i) := fun i ↦ isOpen_biUnion fun b _ ↦ hUo.vadd (b • g₀)
  refine ⟨A, hAo, fun i ↦ (hAo i).measurableSet,
    fun i ↦ let ⟨b, hb⟩ := hBne i; ⟨b • g₀ + 0, Set.mem_biUnion hb ⟨0, hU0, rfl⟩⟩,
    fun i ↦ lt_of_le_of_lt (measure_mono (Set.iUnion₂_mono fun _ _ _ ⟨x, hx, hzx⟩ ↦
      ⟨x, hUK hx, hzx⟩ : A i ⊆ ⋃ b ∈ B i, b • g₀ +ᵥ K))
      ((B i).isCompact_biUnion fun b _ ↦ hKcpt.vadd (b • g₀)).measure_lt_top, fun h ↦ ?_⟩
  -- Step 4: For each `m = h.1 + 1`, verify disjointness of `m U`-translates and scale order type.
  set m := h.val + 1
  set Um := Set.sumsetNsmul m U
  have hUmo : IsOpen Um := by
    dsimp only [Um, m]
    rw [Set.sumsetNsmul_succ]
    exact hUo.add_left
  have hUm0 : μ Um ≠ 0 :=
    hUmo.measure_ne_zero μ ⟨0, by simpa [Um] using Set.nsmul_mem_sumsetNsmul hU0 m⟩
  have hUmtop : μ Um ≠ ⊤ := (lt_of_le_of_lt (measure_mono (Set.sumsetNsmul_mono m hUK))
    (isCompact_sumsetNsmul hKcpt m).measure_lt_top).ne
  have hmeas : ∀ i : Fin n, μ (Set.sumsetNsmul m (A i)) = ((m • B i).card : ℝ≥0∞) * μ Um := by
    intro i
    rw [sumsetNsmul_biUnion_vadd g₀ (B i) U m]
    have hdisj : Set.PairwiseDisjoint (↑(m • B i) : Set ℤ) (fun c ↦ c • g₀ +ᵥ Um) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have hdiff : (c₁ - c₂) • g₀ = y - x := by
        rw [sub_zsmul]
        simp only [vadd_eq_add] at hxy
        exact eq_sub_of_add_eq (by rw [add_assoc, add_comm (-(c₂ • g₀)), ← add_assoc, ← hxy]; abel)
      have hcS : ∀ c ∈ m • B i, c ∈ S := fun c hc ↦ _root_.Finset.mem_biUnion.mpr
        ⟨i, _root_.Finset.mem_univ _, _root_.Finset.mem_biUnion.mpr
          ⟨h, _root_.Finset.mem_univ _, hc⟩⟩
      have hmemF : (c₁ - c₂) • g₀ ∈ (F : Set G) := _root_.Finset.mem_coe.mpr
        (_root_.Finset.mem_image.mpr ⟨c₁ - c₂, _root_.Finset.mem_erase.mpr
          ⟨sub_ne_zero.mpr hne, _root_.Finset.sub_mem_sub
            (hcS c₁ (_root_.Finset.mem_coe.mp hc₁)) (hcS c₂ (_root_.Finset.mem_coe.mp hc₂))⟩, rfl⟩)
      have h1 : y - x ∈ Set.sumsetNsmul (m + m) U₀ := by
        simpa [sub_eq_add_neg] using Set.sumsetNsmul_mono (m + m) Set.inter_subset_left
          (Set.sumsetNsmul_add m m V ▸ Set.add_mem_add
            (Set.sumsetNsmul_mono m Set.inter_subset_left hy)
            (neg_mem_sumsetNsmul hVsym (Set.sumsetNsmul_mono m Set.inter_subset_left hx)))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + m ≤ 2 * H by have := h.isLt; omega)
      have h0k : (0 : G) ∈ Set.sumsetNsmul k U₀ := by simpa using Set.nsmul_mem_sumsetNsmul hU₀0 k
      exact hU₀s (by rw [hk, Set.sumsetNsmul_add]; simpa using Set.add_mem_add h1 h0k)
        (hdiff ▸ hmemF)
    rw [measure_biUnion_finset hdisj fun c _ ↦ (hUmo.vadd (c • g₀)).measurableSet]
    have hvadd : ∀ c : ℤ, μ (c • g₀ +ᵥ Um) = μ Um := fun c ↦ by
      rw [show c • g₀ +ᵥ Um = (fun z ↦ -(c • g₀) + z) ⁻¹' Um by
        ext z
        simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
        exact ⟨fun ⟨x, hx, hzx⟩ ↦ by rw [← hzx]; simpa using hx,
          fun hz ↦ ⟨-(c • g₀) + z, hz, by abel⟩⟩, measure_preimage_add]
    simp [hvadd]
  have hscaled := ((hBrace h).comp_strictMono Nat.strictMono_cast).mul_pos_right hUm0 hUmtop
  intro i j
  simpa only [hmeas i, hmeas j, Function.comp_apply, m] using hscaled i j

example : ∃ g : ℤ, addOrderOf g = 0 :=
  ⟨1, addOrderOf_eq_zero_iff'.mpr fun n hn ↦ by simpa using hn.ne'⟩

end PaperLib.MeasureTheory
