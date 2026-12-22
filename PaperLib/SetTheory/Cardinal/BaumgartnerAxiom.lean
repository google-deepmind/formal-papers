/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CountableDenseLinearOrder

/-!
# $\aleph_1$-Dense Sets of Reals and Baumgartner's Axiom

This module develops the order-theoretic and topological properties of $\aleph_1$-dense subsets of
the real line $\mathbb{R}$, formulates Baumgartner's Axiom (`PaperLib.Order.BaumgartnerAxiom`),
proves its order-reversing self-duality and refutation of the Continuum Hypothesis
(`Cardinal.ContinuumHypothesis`), and establishes the Cantor--Bendixson condensation and
Dedekind-cut realization theorem embedding an $\aleph_1$-sized subset of any uncountable real set
order-isomorphically onto an $\aleph_1$-dense set of reals. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **$\aleph_1$-dense subsets of $\mathbb{R}$**:
   `PaperLib.Set.IsAlephOneDenseReal A` asserts that `#↥(A ∩ Set.Ioo a b) = ℵ₁` for all `a < b`
   in `ℝ`. We prove exact cardinality `#A = ℵ₁` via integer-interval covering, characterization by
   nonempty Euclidean open sets, topological density `Dense A`, endpoint-free dense linear order
   properties (`NoMinOrder A`, `NoMaxOrder A`, `DenselyOrdered A`), stability under removing
   countable sets and taking unions with sets of cardinality at most `ℵ₁`, invariance under nonzero
   affine maps and negation (`Neg.neg '' A` and `(Neg.neg : ℝ → ℝ) ⁻¹' A`), negative benchmarks
   on countable sets (`∅` and `Set.range ((↑) : ℚ → ℝ)`), and positive benchmarks on `Set.univ`
   and `{x : ℝ | Irrational x}` under `Cardinal.ContinuumHypothesis`.
2. **Baumgartner's Axiom, order duality, and refutation of `CH`**:
   `PaperLib.Order.BaumgartnerAxiom` asserts that any two $\aleph_1$-dense subsets of `ℝ` are
   order-isomorphic. Composing with negation yields `Nonempty (A ≃o Aᵒᵈ)` for every
   $\aleph_1$-dense `A : Set ℝ`. Separating `Set.univ` from `{x : ℝ | Irrational x}` via a
   Dedekind cut at `0` shows that `PaperLib.Order.BaumgartnerAxiom` implies
   `¬ Cardinal.ContinuumHypothesis` and `ℵ₁ < 𝔠`.
3. **Cantor--Bendixson condensation and Dedekind-cut realization**:
   `PaperLib.Set.exists_subset_mk_eq_aleph_one_orderIso_isAlephOneDenseReal` shows unconditionally
   that every uncountable `X : Set ℝ` contains a subset `Y ⊆ X` with `#Y = ℵ₁` order-isomorphic
   to an $\aleph_1$-dense set `D : Set ℝ`, via rational-interval condensation, removal of
   one-sided isolated points, extraction of a countable order-dense skeleton isomorphic to `ℚ`, and
   a Dedekind-cut supremum map. Combining with `PaperLib.Order.BaumgartnerAxiom` yields
   `PaperLib.Order.BaumgartnerAxiom.exists_subset_mk_eq_aleph_one_strictAnti_bijective`.

## Main definitions

- `PaperLib.Set.IsAlephOneDenseReal`: predicate for $\aleph_1$-dense subsets of `ℝ`.
- `PaperLib.Order.BaumgartnerAxiom`: Baumgartner's Axiom (`BA`) asserting that all
  $\aleph_1$-dense subsets of `ℝ` are pairwise order-isomorphic.

## Main results

- `PaperLib.Set.isAlephOneDenseReal_def`, `PaperLib.Set.isAlephOneDenseReal_iff`,
  `PaperLib.Set.isAlephOneDenseReal_iff_isOpen`, `PaperLib.Set.IsAlephOneDenseReal.card_inter_Ioo`,
  `PaperLib.Set.IsAlephOneDenseReal.not_countable_inter_Ioo`,
  `PaperLib.Set.IsAlephOneDenseReal.inter_Ioo_nonempty`,
  `PaperLib.Set.IsAlephOneDenseReal.card_eq_aleph_one`,
  `PaperLib.Set.IsAlephOneDenseReal.card_inter_isOpen`,
  `PaperLib.Set.IsAlephOneDenseReal.nonempty`, `PaperLib.Set.IsAlephOneDenseReal.not_countable`,
  `PaperLib.Set.IsAlephOneDenseReal.dense`, `PaperLib.Set.IsAlephOneDenseReal.noMinOrder`,
  `PaperLib.Set.IsAlephOneDenseReal.noMaxOrder`,
  `PaperLib.Set.IsAlephOneDenseReal.denselyOrdered`: cardinality, open-set characterization,
  topological density, and induced linear order properties.
- `PaperLib.Set.IsAlephOneDenseReal.sdiff_countable`,
  `PaperLib.Set.IsAlephOneDenseReal.union_of_mk_le_aleph_one`,
  `PaperLib.Set.IsAlephOneDenseReal.union_countable`, `PaperLib.Set.IsAlephOneDenseReal.union`,
  `PaperLib.Set.IsAlephOneDenseReal.image_mul_add`, `PaperLib.Set.IsAlephOneDenseReal.neg`,
  `PaperLib.Set.IsAlephOneDenseReal.preimage_neg`: set-algebraic and affine/negation invariance.
- `PaperLib.Set.not_isAlephOneDenseReal_countable`, `PaperLib.Set.not_isAlephOneDenseReal_empty`,
  `PaperLib.Set.not_isAlephOneDenseReal_range_ratCast`,
  `PaperLib.Set.isAlephOneDenseReal_univ_of_continuumHypothesis`,
  `PaperLib.Set.isAlephOneDenseReal_irrational_of_continuumHypothesis`: countable negative
  witnesses and `CH` positive witnesses.
- `PaperLib.Order.baumgartnerAxiom_def`, `PaperLib.Order.baumgartnerAxiom_iff`,
  `PaperLib.Order.BaumgartnerAxiom.nonempty_orderIso`,
  `PaperLib.Order.BaumgartnerAxiom.nonempty_orderIso_dual`,
  `PaperLib.Order.not_nonempty_orderIso_univ_irrational`,
  `PaperLib.Order.BaumgartnerAxiom.not_continuumHypothesis`,
  `PaperLib.Order.BaumgartnerAxiom.aleph_one_lt_continuum`,
  `PaperLib.Cardinal.ContinuumHypothesis.not_baumgartnerAxiom`: Baumgartner's Axiom, self-duality,
  and incompatibility with `CH`.
- `PaperLib.Set.exists_subset_mk_eq_aleph_one_orderIso_isAlephOneDenseReal`,
  `PaperLib.Order.BaumgartnerAxiom.exists_subset_mk_eq_aleph_one_orderIso`,
  `PaperLib.Order.BaumgartnerAxiom.exists_subset_mk_eq_aleph_one_strictAnti_bijective`:
  Cantor--Bendixson condensation, Dedekind-cut realization, and strictly decreasing bijections on
  $\aleph_1$-subsets under `BA`.

## References

- J. E. Baumgartner, *All $\aleph_1$-dense sets of reals can be isomorphic*, Fundamenta
  Mathematicae 79(2) (1973), 101--106, `doi:10.4064/fm-79-2-101-106`.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
- S. Shelah, *Proper and Improper Forcing*, 2nd ed., Springer-Verlag, Berlin, 1998,
  `doi:10.1007/978-3-662-12831-2`, ISBN `978-3-540-51700-9`.
- S. Todorčević, *Walks on Ordinals and Their Characteristics*, Birkhäuser, Basel, 2007,
  `doi:10.1007/978-3-7643-8529-3`, ISBN `978-3-7643-8528-6`.
* Paul Szeptycki, Hongwei Wen, *Normality in the square of the Sorgenfrey Line*,
  arXiv:2511.12327 (2025) (source licensed under CC BY 4.0).

## Tags

set theory, real line, aleph1-dense, Baumgartner's axiom, Continuum Hypothesis, Cantor-Bendixson
-/

public section

namespace PaperLib

open _root_.Cardinal

namespace Set

open _root_.Set

/-! ### 1. $\aleph_1$-Dense Subsets of the Real Line -/

/-- A subset `A` of the real line `ℝ` is *$\aleph_1$-dense* if its intersection `A ∩ Set.Ioo a b`
with every nonempty bounded open interval `(a, b)` (`a < b`) has cardinality `ℵ₁`. -/
@[expose] def IsAlephOneDenseReal (A : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b → Cardinal.mk ↥(A ∩ Set.Ioo a b) = Cardinal.aleph 1

/-- Definitional equality unfolding `PaperLib.Set.IsAlephOneDenseReal`. -/
theorem isAlephOneDenseReal_def (A : Set ℝ) :
    IsAlephOneDenseReal A =
      (∀ a b : ℝ, a < b → Cardinal.mk ↥(A ∩ Set.Ioo a b) = Cardinal.aleph 1) :=
  rfl

/-- Equivalence characterizing `PaperLib.Set.IsAlephOneDenseReal`. -/
@[grind =]
theorem isAlephOneDenseReal_iff {A : Set ℝ} :
    IsAlephOneDenseReal A ↔
      ∀ a b : ℝ, a < b → Cardinal.mk ↥(A ∩ Set.Ioo a b) = Cardinal.aleph 1 :=
  Iff.rfl

/-- Every open-interval trace `A ∩ Set.Ioo a b` (`a < b`) of an $\aleph_1$-dense set `A : Set ℝ`
has cardinality `ℵ₁`. -/
theorem IsAlephOneDenseReal.card_inter_Ioo {A : Set ℝ} (hA : IsAlephOneDenseReal A) {a b : ℝ}
    (hab : a < b) : Cardinal.mk ↥(A ∩ Set.Ioo a b) = Cardinal.aleph 1 :=
  hA a b hab

/-- Every open-interval trace `A ∩ Set.Ioo a b` (`a < b`) of an $\aleph_1$-dense set `A : Set ℝ`
is uncountable. -/
theorem IsAlephOneDenseReal.not_countable_inter_Ioo {A : Set ℝ} (hA : IsAlephOneDenseReal A)
    {a b : ℝ} (hab : a < b) : ¬ (A ∩ Set.Ioo a b).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, hA.card_inter_Ioo hab, not_le]
  exact Cardinal.aleph0_lt_aleph_one

/-- Every open-interval trace `A ∩ Set.Ioo a b` (`a < b`) of an $\aleph_1$-dense set `A : Set ℝ`
is nonempty. -/
theorem IsAlephOneDenseReal.inter_Ioo_nonempty {A : Set ℝ} (hA : IsAlephOneDenseReal A) {a b : ℝ}
    (hab : a < b) : (A ∩ Set.Ioo a b).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact hA.not_countable_inter_Ioo hab (hne ▸ Set.countable_empty)

/-- Every $\aleph_1$-dense subset `A : Set ℝ` has total cardinality `ℵ₁`. -/
theorem IsAlephOneDenseReal.card_eq_aleph_one {A : Set ℝ} (hA : IsAlephOneDenseReal A) :
    Cardinal.mk A = Cardinal.aleph 1 := by
  refine le_antisymm ?_ ?_
  · have hcov : A = ⋃ n : ℤ, A ∩ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioo]
      refine ⟨fun hx ↦ ⟨⌊x⌋, hx, ?_, Int.lt_floor_add_one x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
      exact (sub_lt_self (⌊x⌋ : ℝ) zero_lt_one).trans_le (Int.floor_le x)
    calc
      Cardinal.mk A
        = Cardinal.mk ↥(⋃ n : ℤ, A ∩ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1)) := by rw [← hcov]
      _ ≤ Cardinal.sum (fun n : ℤ ↦ Cardinal.mk ↥(A ∩ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1))) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ = Cardinal.sum (fun _ : ℤ ↦ Cardinal.aleph 1) := by
        congr 1
        ext n
        exact hA ((n : ℝ) - 1) ((n : ℝ) + 1) (by linarith)
      _ = Cardinal.mk ℤ * Cardinal.aleph 1 := Cardinal.sum_const' _ _
      _ = Cardinal.aleph 1 := by
        rw [Cardinal.mk_int, Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph 1)]
  · calc
      Cardinal.aleph 1 = Cardinal.mk ↥(A ∩ Set.Ioo 0 1) := (hA 0 1 zero_lt_one).symm
      _ ≤ Cardinal.mk A := Cardinal.mk_le_mk_of_subset Set.inter_subset_left

/-- Every $\aleph_1$-dense subset of `ℝ` is nonempty. -/
theorem IsAlephOneDenseReal.nonempty {A : Set ℝ} (hA : IsAlephOneDenseReal A) : A.Nonempty :=
  (hA.inter_Ioo_nonempty zero_lt_one).mono Set.inter_subset_left

/-- Every $\aleph_1$-dense subset of `ℝ` is uncountable. -/
theorem IsAlephOneDenseReal.not_countable {A : Set ℝ} (hA : IsAlephOneDenseReal A) :
    ¬ A.Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, hA.card_eq_aleph_one, not_le]
  exact Cardinal.aleph0_lt_aleph_one

/-- For an $\aleph_1$-dense set `A : Set ℝ` and any nonempty Euclidean open set `U : Set ℝ`, the
intersection `A ∩ U` has cardinality `ℵ₁`. -/
theorem IsAlephOneDenseReal.card_inter_isOpen {A U : Set ℝ} (hA : IsAlephOneDenseReal A)
    (hU : IsOpen U) (hne : U.Nonempty) : Cardinal.mk ↥(A ∩ U) = Cardinal.aleph 1 := by
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  rw [Real.ball_eq_Ioo] at hsub
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk ↥(A ∩ U) ≤ Cardinal.mk A := Cardinal.mk_le_mk_of_subset Set.inter_subset_left
      _ = Cardinal.aleph 1 := hA.card_eq_aleph_one
  · calc
      Cardinal.aleph 1 = Cardinal.mk ↥(A ∩ Set.Ioo (x - ε) (x + ε)) :=
        (hA (x - ε) (x + ε) (by linarith)).symm
      _ ≤ Cardinal.mk ↥(A ∩ U) :=
        Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right A hsub)

/-- Euclidean-open characterization of `PaperLib.Set.IsAlephOneDenseReal`: `A` is
$\aleph_1$-dense iff `#(A ∩ U) = ℵ₁` for every nonempty open set `U ⊆ ℝ`. -/
theorem isAlephOneDenseReal_iff_isOpen {A : Set ℝ} :
    IsAlephOneDenseReal A ↔
      ∀ U : Set ℝ, IsOpen U → U.Nonempty → Cardinal.mk ↥(A ∩ U) = Cardinal.aleph 1 :=
  ⟨fun hA _ hU hne ↦ hA.card_inter_isOpen hU hne,
   fun h a b hab ↦ h (Set.Ioo a b) isOpen_Ioo (Set.nonempty_Ioo.mpr hab)⟩

/-- Every $\aleph_1$-dense subset of `ℝ` is topologically dense in `ℝ`. -/
theorem IsAlephOneDenseReal.dense {A : Set ℝ} (hA : IsAlephOneDenseReal A) : Dense A := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨y, hyA, hyI⟩ := hA.inter_Ioo_nonempty (by linarith : x - ε < x + ε)
  exact ⟨y, hsub hyI, hyA⟩

/-- Every $\aleph_1$-dense subset `A : Set ℝ` has no minimum element in the induced linear order. -/
theorem IsAlephOneDenseReal.noMinOrder {A : Set ℝ} (hA : IsAlephOneDenseReal A) : NoMinOrder A :=
  ⟨fun ⟨x, _⟩ ↦
    let ⟨y, hyA, hy⟩ := hA.inter_Ioo_nonempty (sub_lt_self x zero_lt_one)
    ⟨⟨y, hyA⟩, hy.2⟩⟩

/-- Every $\aleph_1$-dense subset `A : Set ℝ` has no maximum element in the induced linear order. -/
theorem IsAlephOneDenseReal.noMaxOrder {A : Set ℝ} (hA : IsAlephOneDenseReal A) : NoMaxOrder A :=
  ⟨fun ⟨x, _⟩ ↦
    let ⟨y, hyA, hy⟩ := hA.inter_Ioo_nonempty (lt_add_of_pos_right x zero_lt_one)
    ⟨⟨y, hyA⟩, hy.1⟩⟩

/-- Every $\aleph_1$-dense subset `A : Set ℝ` is densely ordered under the induced linear order. -/
theorem IsAlephOneDenseReal.denselyOrdered {A : Set ℝ} (hA : IsAlephOneDenseReal A) :
    DenselyOrdered A :=
  ⟨fun _ _ hxy ↦
    let ⟨z, hzA, hz⟩ := hA.inter_Ioo_nonempty (Subtype.coe_lt_coe.mpr hxy)
    ⟨⟨z, hzA⟩, hz.1, hz.2⟩⟩

private lemma mk_sdiff_countable_eq_aleph_one {α : Type*} {S C : Set α}
    (hS : Cardinal.mk S = Cardinal.aleph 1) (hC : C.Countable) :
    Cardinal.mk ↥(S \ C) = Cardinal.aleph 1 := by
  have hS_inf : S.Infinite := by
    rw [← Cardinal.aleph0_le_mk_set, hS]
    exact Cardinal.aleph0_le_aleph 1
  have hlt : Cardinal.mk C < Cardinal.mk S := by
    rw [hS]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hC).trans_lt Cardinal.aleph0_lt_aleph_one
  exact (Cardinal.mk_sdiff_eq_left hS_inf hlt).trans hS

/-- Removing any countable set `C : Set ℝ` from an $\aleph_1$-dense set `A : Set ℝ` preserves
$\aleph_1$-density. -/
theorem IsAlephOneDenseReal.sdiff_countable {A C : Set ℝ} (hA : IsAlephOneDenseReal A)
    (hC : C.Countable) : IsAlephOneDenseReal (A \ C) := by
  intro a b hab
  have heq : (A \ C) ∩ Set.Ioo a b = (A ∩ Set.Ioo a b) \ C := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [heq]
  exact mk_sdiff_countable_eq_aleph_one (hA a b hab) hC

/-- Taking the union of an $\aleph_1$-dense set `A : Set ℝ` with any set `B : Set ℝ` of cardinality
at most `ℵ₁` preserves $\aleph_1$-density. -/
theorem IsAlephOneDenseReal.union_of_mk_le_aleph_one {A B : Set ℝ} (hA : IsAlephOneDenseReal A)
    (hB : Cardinal.mk B ≤ Cardinal.aleph 1) : IsAlephOneDenseReal (A ∪ B) := by
  intro a b hab
  rw [Set.union_inter_distrib_right]
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk ↥(A ∩ Set.Ioo a b ∪ B ∩ Set.Ioo a b)
        ≤ Cardinal.mk ↥(A ∩ Set.Ioo a b) + Cardinal.mk ↥(B ∩ Set.Ioo a b) :=
          Cardinal.mk_union_le _ _
      _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := by
        rw [hA a b hab]
        exact add_le_add_right ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans hB) _
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  · calc
      Cardinal.aleph 1 = Cardinal.mk ↥(A ∩ Set.Ioo a b) := (hA a b hab).symm
      _ ≤ Cardinal.mk ↥(A ∩ Set.Ioo a b ∪ B ∩ Set.Ioo a b) :=
        Cardinal.mk_le_mk_of_subset Set.subset_union_left

/-- Taking the union of an $\aleph_1$-dense set `A : Set ℝ` with a countable set `C : Set ℝ`
preserves $\aleph_1$-density. -/
theorem IsAlephOneDenseReal.union_countable {A C : Set ℝ} (hA : IsAlephOneDenseReal A)
    (hC : C.Countable) : IsAlephOneDenseReal (A ∪ C) :=
  hA.union_of_mk_le_aleph_one
    ((Cardinal.le_aleph0_iff_set_countable.mpr hC).trans (Cardinal.aleph0_le_aleph 1))

/-- The union of two $\aleph_1$-dense subsets of `ℝ` is $\aleph_1$-dense. -/
theorem IsAlephOneDenseReal.union {A B : Set ℝ} (hA : IsAlephOneDenseReal A)
    (hB : IsAlephOneDenseReal B) : IsAlephOneDenseReal (A ∪ B) :=
  hA.union_of_mk_le_aleph_one hB.card_eq_aleph_one.le

private lemma affine_preimage_Ioo {c d a b : ℝ} (hc : c ≠ 0) :
    ((fun x : ℝ ↦ c * x + d) ⁻¹' Set.Ioo a b) =
      if 0 < c then Set.Ioo (c⁻¹ * (a - d)) (c⁻¹ * (b - d))
      else Set.Ioo (c⁻¹ * (b - d)) (c⁻¹ * (a - d)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioo]
  split_ifs with hpos
  · have hcinv : 0 < c⁻¹ := inv_pos.mpr hpos
    constructor
    · rintro ⟨ha, hb⟩
      have h1 : c⁻¹ * (a - d) < c⁻¹ * ((c * x + d) - d) :=
        mul_lt_mul_of_pos_left (sub_lt_sub_right ha d) hcinv
      have h2 : c⁻¹ * ((c * x + d) - d) < c⁻¹ * (b - d) :=
        mul_lt_mul_of_pos_left (sub_lt_sub_right hb d) hcinv
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨ha, hb⟩
      have h1 : c * (c⁻¹ * (a - d)) < c * x := mul_lt_mul_of_pos_left ha hpos
      have h2 : c * x < c * (c⁻¹ * (b - d)) := mul_lt_mul_of_pos_left hb hpos
      rw [mul_inv_cancel_left₀ hc] at h1 h2
      exact ⟨by linarith, by linarith⟩
  · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
    have hcinv : c⁻¹ < 0 := inv_lt_zero.mpr hneg
    constructor
    · rintro ⟨ha, hb⟩
      have h1 : c⁻¹ * (b - d) < c⁻¹ * ((c * x + d) - d) :=
        mul_lt_mul_of_neg_left (sub_lt_sub_right hb d) hcinv
      have h2 : c⁻¹ * ((c * x + d) - d) < c⁻¹ * (a - d) :=
        mul_lt_mul_of_neg_left (sub_lt_sub_right ha d) hcinv
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hb, ha⟩
      have h1 : c * (c⁻¹ * (a - d)) < c * x := mul_lt_mul_of_neg_left ha hneg
      have h2 : c * x < c * (c⁻¹ * (b - d)) := mul_lt_mul_of_neg_left hb hneg
      rw [mul_inv_cancel_left₀ hc] at h1 h2
      exact ⟨by linarith, by linarith⟩

/-- Nonzero affine transformations `x ↦ c * x + d` (`c ≠ 0`) preserve $\aleph_1$-density in `ℝ`. -/
theorem IsAlephOneDenseReal.image_mul_add {A : Set ℝ} (hA : IsAlephOneDenseReal A) {c : ℝ}
    (hc : c ≠ 0) (d : ℝ) : IsAlephOneDenseReal ((fun x ↦ c * x + d) '' A) := by
  intro a b hab
  let f : ℝ → ℝ := fun x ↦ c * x + d
  have hf_inj : Function.Injective f := fun _ _ h ↦ mul_left_cancel₀ hc (add_right_cancel h)
  rw [← Set.image_inter_preimage f A (Set.Ioo a b), Cardinal.mk_image_eq hf_inj,
    affine_preimage_Ioo hc]
  split_ifs with hpos
  · exact hA _ _ (mul_lt_mul_of_pos_left (sub_lt_sub_right hab d) (inv_pos.mpr hpos))
  · have hcinv : c⁻¹ < 0 := inv_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hpos) hc)
    exact hA _ _ (mul_lt_mul_of_neg_left (sub_lt_sub_right hab d) hcinv)

/-- Negation image invariance: if `A : Set ℝ` is $\aleph_1$-dense, then `Neg.neg '' A` is
$\aleph_1$-dense. -/
theorem IsAlephOneDenseReal.neg {A : Set ℝ} (hA : IsAlephOneDenseReal A) :
    IsAlephOneDenseReal (Neg.neg '' A) := by
  have heq : Neg.neg '' A = (fun x : ℝ ↦ (-1) * x + 0) '' A := by
    ext x
    simp
  rw [heq]
  exact hA.image_mul_add (by norm_num) 0

/-- Negation preimage invariance: if `A : Set ℝ` is $\aleph_1$-dense, then
`(Neg.neg : ℝ → ℝ) ⁻¹' A` is $\aleph_1$-dense. -/
theorem IsAlephOneDenseReal.preimage_neg {A : Set ℝ} (hA : IsAlephOneDenseReal A) :
    IsAlephOneDenseReal ((Neg.neg : ℝ → ℝ) ⁻¹' A) := by
  have heq : (Neg.neg : ℝ → ℝ) ⁻¹' A = Neg.neg '' A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨_, hy, hyx⟩ ↦ by rwa [← hyx, neg_neg]⟩
  rw [heq]
  exact hA.neg

/-- No countable subset of `ℝ` is $\aleph_1$-dense. -/
theorem not_isAlephOneDenseReal_countable {A : Set ℝ} (hA : A.Countable) :
    ¬ IsAlephOneDenseReal A :=
  fun h ↦ h.not_countable hA

/-- The empty set `∅ : Set ℝ` is not $\aleph_1$-dense. -/
theorem not_isAlephOneDenseReal_empty : ¬ IsAlephOneDenseReal (∅ : Set ℝ) :=
  not_isAlephOneDenseReal_countable Set.countable_empty

/-- The set `Set.range ((↑) : ℚ → ℝ)` of rational reals is countable and hence not
$\aleph_1$-dense. -/
theorem not_isAlephOneDenseReal_range_ratCast :
    ¬ IsAlephOneDenseReal (Set.range ((↑) : ℚ → ℝ)) :=
  not_isAlephOneDenseReal_countable (Set.countable_range _)

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), the full real line
`Set.univ : Set ℝ` is $\aleph_1$-dense. -/
theorem isAlephOneDenseReal_univ_of_continuumHypothesis (hch : ContinuumHypothesis) :
    IsAlephOneDenseReal (Set.univ : Set ℝ) := by
  intro a b hab
  rw [Set.univ_inter, _root_.Cardinal.mk_Ioo_real hab, ← continuumHypothesis_iff.mp hch]

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), the set of irrational real
numbers `{x : ℝ | Irrational x}` is $\aleph_1$-dense. -/
theorem isAlephOneDenseReal_irrational_of_continuumHypothesis (hch : ContinuumHypothesis) :
    IsAlephOneDenseReal {x : ℝ | Irrational x} := by
  have heq : {x : ℝ | Irrational x} = Set.univ \ Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp [Irrational]
  rw [heq]
  exact (isAlephOneDenseReal_univ_of_continuumHypothesis hch).sdiff_countable
    (Set.countable_range _)

end Set

namespace Order

/-! ### 2. Baumgartner's Axiom, Order Duality, and Refutation of `CH` -/

/-- **Baumgartner's Axiom (`BA`)**: every two $\aleph_1$-dense subsets `A, B : Set ℝ` of the real
line are order-isomorphic under the induced linear order (`Nonempty (A ≃o B)`).

Introduced by J. E. Baumgartner, *All $\aleph_1$-dense sets of reals can be isomorphic*, Fundamenta
Mathematicae 79(2) (1973), 101--106, where its consistency with the standard axioms of set theory
(together with `𝔠 = ℵ₂`) is proved via iterated countable-chain-condition forcing. Baumgartner's
Axiom is independent of the standard axioms of set theory (refuted by `CH`, and a classical
consequence of the Proper Forcing Axiom). -/
@[expose] def BaumgartnerAxiom : Prop :=
  ∀ ⦃A B : Set ℝ⦄, Set.IsAlephOneDenseReal A → Set.IsAlephOneDenseReal B → Nonempty (A ≃o B)

/-- Definitional equality unfolding `PaperLib.Order.BaumgartnerAxiom`. -/
theorem baumgartnerAxiom_def :
    BaumgartnerAxiom =
      (∀ ⦃A B : Set ℝ⦄, Set.IsAlephOneDenseReal A → Set.IsAlephOneDenseReal B →
        Nonempty (A ≃o B)) :=
  rfl

/-- Equivalence characterizing `PaperLib.Order.BaumgartnerAxiom`. -/
@[grind =]
theorem baumgartnerAxiom_iff :
    BaumgartnerAxiom ↔
      ∀ ⦃A B : Set ℝ⦄, Set.IsAlephOneDenseReal A → Set.IsAlephOneDenseReal B →
        Nonempty (A ≃o B) :=
  Iff.rfl

/-- Direct projection of `PaperLib.Order.BaumgartnerAxiom` producing `Nonempty (A ≃o B)` for any
two $\aleph_1$-dense subsets `A, B : Set ℝ`. -/
theorem BaumgartnerAxiom.nonempty_orderIso (hBA : BaumgartnerAxiom) {A B : Set ℝ}
    (hA : Set.IsAlephOneDenseReal A) (hB : Set.IsAlephOneDenseReal B) : Nonempty (A ≃o B) :=
  hBA hA hB

/-- Negation induces an order isomorphism `(Neg.neg '' A) ≃o Aᵒᵈ` for any `A : Set ℝ`. -/
private def imageNegOrderIsoDual (A : _root_.Set ℝ) : (Neg.neg '' A : _root_.Set ℝ) ≃o Aᵒᵈ where
  toFun y := OrderDual.toDual ⟨-y.val, by
    rcases y.property with ⟨x, hxA, hxy⟩
    rwa [← hxy, neg_neg]⟩
  invFun x := ⟨-(OrderDual.ofDual x).val, (OrderDual.ofDual x).val,
      (OrderDual.ofDual x).property, rfl⟩
  left_inv y := Subtype.ext (neg_neg y.val)
  right_inv x := OrderDual.toDual.injective (Subtype.ext (neg_neg (OrderDual.ofDual x).val))
  map_rel_iff' {y₁ y₂} := by
    change -y₂.val ≤ -y₁.val ↔ y₁.val ≤ y₂.val
    exact neg_le_neg_iff

/-- **Order-Reversing Self-Duality under Baumgartner's Axiom**: under
`PaperLib.Order.BaumgartnerAxiom`, every $\aleph_1$-dense subset `A : Set ℝ` is order-isomorphic
to its dual linear order `Aᵒᵈ`. -/
theorem BaumgartnerAxiom.nonempty_orderIso_dual (hBA : BaumgartnerAxiom) {A : _root_.Set ℝ}
    (hA : Set.IsAlephOneDenseReal A) : Nonempty (A ≃o Aᵒᵈ) := by
  obtain ⟨e⟩ := hBA hA hA.neg
  exact ⟨e.trans (imageNegOrderIsoDual A)⟩

/-- Under standard Lean axioms, the full real line `Set.univ : Set ℝ` is not order-isomorphic to
the set of irrational numbers `{x : ℝ | Irrational x}`, because `{y | Irrational y ∧ y < 0}` is a
nonempty bounded-above cut with no least upper bound in `{x : ℝ | Irrational x}`. -/
theorem not_nonempty_orderIso_univ_irrational :
    ¬ Nonempty ((_root_.Set.univ : _root_.Set ℝ) ≃o {x : ℝ | Irrational x}) := by
  rintro ⟨e⟩
  let I : _root_.Set ℝ := {x : ℝ | Irrational x}
  let C : _root_.Set I := {y : I | y.val < 0}
  -- Step 1: Show `e.symm '' C` is nonempty and bounded above in `Set.univ : Set ℝ`, hence has a
  -- least upper bound `s` whose image `z = e s` is a least upper bound of `C` in `I`.
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let y_neg : I := ⟨-Real.sqrt 2, irrational_sqrt_two.neg⟩
  let y_pos : I := ⟨Real.sqrt 2, irrational_sqrt_two⟩
  have hS_ne : (e.symm '' C).Nonempty := ⟨e.symm y_neg, y_neg, neg_lt_zero.mpr hsqrt2_pos, rfl⟩
  have hS_bdd : BddAbove (e.symm '' C) := by
    refine ⟨e.symm y_pos, ?_⟩
    rintro _ ⟨y, hyC, rfl⟩
    exact e.symm.monotone (Subtype.mk_le_mk.mpr (hyC.trans hsqrt2_pos).le)
  let S_R : _root_.Set ℝ := Subtype.val '' (e.symm '' C)
  have hSR_ne : S_R.Nonempty := hS_ne.image _
  have hSR_bdd : BddAbove S_R := by
    obtain ⟨M, hM⟩ := hS_bdd
    exact ⟨M.val, fun _ ⟨u, hu, hux⟩ ↦ hux ▸ Subtype.coe_le_coe.mpr (hM hu)⟩
  let s : (_root_.Set.univ : _root_.Set ℝ) := ⟨sSup S_R, trivial⟩
  have hs_lub : IsLUB (e.symm '' C) s := by
    refine ⟨fun u hu ↦ Subtype.mk_le_mk.mpr (le_csSup hSR_bdd ⟨u, hu, rfl⟩),
      fun b hb ↦ Subtype.mk_le_mk.mpr (csSup_le hSR_ne ?_)⟩
    rintro _ ⟨u, hu, rfl⟩
    exact Subtype.coe_le_coe.mpr (hb hu)
  let z : I := e s
  have hz_ub : ∀ y ∈ C, y ≤ z := fun y hy ↦ by
    simpa using e.monotone (hs_lub.1 ⟨y, hy, rfl⟩)
  have hz_lub : ∀ b : I, (∀ y ∈ C, y ≤ b) → z ≤ b := fun b hb ↦ by
    have hle : s ≤ e.symm b := hs_lub.2 fun u ⟨y, hyC, huy⟩ ↦ huy ▸ e.symm.monotone (hb y hyC)
    simpa using e.monotone hle
  -- Step 2: Use density of irrational numbers between `z` and `0` to contradict `IsLUB C z`.
  have hz_ne_zero : z.val ≠ 0 := fun h0 ↦ not_irrational_zero (h0 ▸ z.property)
  rcases lt_or_gt_of_ne hz_ne_zero with hz_neg | hz_pos
  · obtain ⟨w, hw_irr, hzw, hw0⟩ := exists_irrational_btwn hz_neg
    have hw_le : (⟨w, hw_irr⟩ : I) ≤ z := hz_ub ⟨w, hw_irr⟩ hw0
    exact not_lt_of_ge (Subtype.coe_le_coe.mpr hw_le) hzw
  · obtain ⟨w, hw_irr, h0w, hwz⟩ := exists_irrational_btwn hz_pos
    have hw_ub : ∀ y ∈ C, y ≤ (⟨w, hw_irr⟩ : I) :=
      fun y hyC ↦ Subtype.mk_le_mk.mpr (hyC.trans h0w).le
    have hz_le : z ≤ ⟨w, hw_irr⟩ := hz_lub ⟨w, hw_irr⟩ hw_ub
    exact not_lt_of_ge (Subtype.coe_le_coe.mpr hz_le) hwz

/-- **Baumgartner's Axiom Refutes `CH`**: `PaperLib.Order.BaumgartnerAxiom` implies the negation of
`Cardinal.ContinuumHypothesis`. -/
theorem BaumgartnerAxiom.not_continuumHypothesis (hBA : BaumgartnerAxiom) :
    ¬ ContinuumHypothesis := fun hch ↦
  not_nonempty_orderIso_univ_irrational
    (hBA (Set.isAlephOneDenseReal_univ_of_continuumHypothesis hch)
      (Set.isAlephOneDenseReal_irrational_of_continuumHypothesis hch))

/-- Under `PaperLib.Order.BaumgartnerAxiom`, the continuum strictly exceeds `ℵ₁` (`ℵ₁ < 𝔠`). -/
theorem BaumgartnerAxiom.aleph_one_lt_continuum (hBA : BaumgartnerAxiom) :
    Cardinal.aleph 1 < Cardinal.continuum.{0} :=
  lt_of_le_of_ne Cardinal.aleph_one_le_continuum fun heq ↦
    hBA.not_continuumHypothesis (continuumHypothesis_iff.mpr heq.symm)

end Order

namespace Cardinal

/-- Contrapositively, the Continuum Hypothesis refutes `PaperLib.Order.BaumgartnerAxiom`. -/
theorem ContinuumHypothesis.not_baumgartnerAxiom (hch : _root_.Cardinal.ContinuumHypothesis) :
    ¬ PaperLib.Order.BaumgartnerAxiom :=
  fun hBA ↦ hBA.not_continuumHypothesis hch

end Cardinal

namespace Set

open _root_.Set

/-! ### 3. Cantor--Bendixson Condensation and Dedekind-Cut Realization -/

private lemma countable_right_isolated (S : Set ℝ) :
    {x ∈ S | ∃ r > x, S ∩ Set.Ioo x r = ∅}.Countable := by
  classical
  let R := {x ∈ S | ∃ r > x, S ∩ Set.Ioo x r = ∅}
  have hq : ∀ x : R, ∃ q : ℚ, x.val < (q : ℝ) ∧ S ∩ Set.Ioo x.val (q : ℝ) = ∅ := by
    rintro ⟨x, _, r, hxr, hemp⟩
    obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn hxr
    refine ⟨q, hxq, Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
    have hz' : z ∈ S ∩ Set.Ioo x r := ⟨hz.1, hz.2.1, hz.2.2.trans hqr⟩
    rw [hemp] at hz'
    exact hz'
  choose f hf_gt hf_emp using hq
  have hfinj : Function.Injective f := by
    intro x₁ x₂ hfeq
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
    · have hmem : x₂.val ∈ S ∩ Set.Ioo x₁.val (f x₁ : ℝ) := ⟨x₂.property.1, hlt, hfeq ▸ hf_gt x₂⟩
      rw [hf_emp x₁] at hmem
      exact hmem
    · have hmem : x₁.val ∈ S ∩ Set.Ioo x₂.val (f x₂ : ℝ) :=
        ⟨x₁.property.1, hgt, hfeq.symm ▸ hf_gt x₁⟩
      rw [hf_emp x₂] at hmem
      exact hmem
  exact Set.countable_coe_iff.mp (Function.Injective.countable hfinj)

private lemma countable_left_isolated (S : Set ℝ) :
    {x ∈ S | ∃ l < x, S ∩ Set.Ioo l x = ∅}.Countable := by
  have heq : {x ∈ S | ∃ l < x, S ∩ Set.Ioo l x = ∅} =
      Neg.neg ⁻¹' {y ∈ Neg.neg ⁻¹' S | ∃ r > y, (Neg.neg ⁻¹' S) ∩ Set.Ioo y r = ∅} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, neg_neg]
    refine and_congr_right fun _ ↦ ⟨fun ⟨l, hlx, hemp⟩ ↦ ⟨-l, neg_lt_neg hlx, ?_⟩,
      fun ⟨r, hxr, hemp⟩ ↦ ⟨-r, neg_lt.mp hxr, ?_⟩⟩
    · refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzS, hxz, hzl⟩ ↦ ?_
      have hmz : -z ∈ S ∩ Set.Ioo l x := ⟨hzS, lt_neg.mp hzl, neg_lt.mp hxz⟩
      rw [hemp] at hmz
      exact hmz
    · refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzS, hrz, hzx⟩ ↦ ?_
      have hmz : -z ∈ (Neg.neg ⁻¹' S) ∩ Set.Ioo (-x) r :=
        ⟨by simpa using hzS, neg_lt_neg hzx, neg_lt.mp hrz⟩
      rw [hemp] at hmz
      exact hmz
  rw [heq]
  exact (countable_right_isolated _).preimage neg_injective

private lemma nonempty_of_mk_eq_aleph_one {α : Type*} {S : Set α}
    (hS : Cardinal.mk S = Cardinal.aleph 1) : S.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hle : Cardinal.mk S ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr (hemp ▸ Set.countable_empty)
  rw [hS] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

private lemma mk_trace_sdiff_eq_aleph_one {X₁ C : Set ℝ} {a b : ℝ}
    (hX₁_nbhd : ∀ {x u v : ℝ}, x ∈ X₁ → u < x → x < v →
      Cardinal.mk ↥(X₁ ∩ Set.Ioo u v) = Cardinal.aleph 1)
    (hC : C.Countable) (hne : (X₁ ∩ Set.Ioo a b).Nonempty) :
    Cardinal.mk ↥((X₁ \ C) ∩ Set.Ioo a b) = Cardinal.aleph 1 := by
  obtain ⟨z, hzX₁, haz, hzb⟩ := hne
  have hcard_X₁ : Cardinal.mk ↥(X₁ ∩ Set.Ioo a b) = Cardinal.aleph 1 := hX₁_nbhd hzX₁ haz hzb
  have heq : (X₁ \ C) ∩ Set.Ioo a b = (X₁ ∩ Set.Ioo a b) \ C := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [heq]
  exact mk_sdiff_countable_eq_aleph_one hcard_X₁ hC

/-- **Cantor--Bendixson Condensation and Dedekind-Cut Realization**: every uncountable subset
`X : Set ℝ` contains a subset `Y ⊆ X` of exact cardinality `ℵ₁` that is order-isomorphic to an
$\aleph_1$-dense subset `D : Set ℝ` of the real line. -/
theorem exists_subset_mk_eq_aleph_one_orderIso_isAlephOneDenseReal {X : Set ℝ}
    (hX : ¬ X.Countable) :
    ∃ Y D : Set ℝ, Y ⊆ X ∧ Cardinal.mk Y = Cardinal.aleph 1 ∧
      IsAlephOneDenseReal D ∧ Nonempty (Y ≃o D) := by
  classical
  -- Step 1: Extract `X₀ ⊆ X` with `#X₀ = ℵ₁`.
  obtain ⟨X₀, hX₀_sub, hX₀_mk, _⟩ := Set.exists_mk_eq_aleph_one_subset_of_not_countable hX
  -- Step 2: Remove all rational open intervals meeting `X₀` countably.
  let I_idx := {p : ℚ × ℚ // p.1 < p.2 ∧ (X₀ ∩ Set.Ioo (p.1 : ℝ) p.2).Countable}
  let U : Set ℝ := ⋃ p : I_idx, Set.Ioo (p.val.1 : ℝ) p.val.2
  have hX₀U_cnt : (X₀ ∩ U).Countable := by
    have heq : X₀ ∩ U = ⋃ p : I_idx, X₀ ∩ Set.Ioo (p.val.1 : ℝ) p.val.2 := Set.inter_iUnion _ _
    rw [heq]
    exact Set.countable_iUnion fun p ↦ p.property.2
  let X₁ : Set ℝ := X₀ \ U
  have hX₁_mk : Cardinal.mk X₁ = Cardinal.aleph 1 := by
    have heq : X₁ = X₀ \ (X₀ ∩ U) := by
      ext x
      simp only [X₁, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [heq]
    exact mk_sdiff_countable_eq_aleph_one hX₀_mk hX₀U_cnt
  have hX₁_nbhd : ∀ {x a b : ℝ}, x ∈ X₁ → a < x → x < b →
      Cardinal.mk ↥(X₁ ∩ Set.Ioo a b) = Cardinal.aleph 1 := by
    intro x a b hx hax hxb
    obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hax
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
    have hpq : p < q := Rat.cast_lt.mp (hpx.trans hxq)
    have hnot_cnt_X₀ : ¬ (X₀ ∩ Set.Ioo (p : ℝ) q).Countable := by
      intro hcnt
      exact hx.2 (Set.mem_iUnion.mpr ⟨⟨(p, q), hpq, hcnt⟩, hpx, hxq⟩)
    have hnot_cnt_X₁ : ¬ (X₁ ∩ Set.Ioo (p : ℝ) q).Countable := by
      intro hcnt
      have hsub : X₀ ∩ Set.Ioo (p : ℝ) q ⊆ (X₁ ∩ Set.Ioo (p : ℝ) q) ∪ (X₀ ∩ U) := by
        intro z hz
        by_cases hzU : z ∈ U
        · exact Or.inr ⟨hz.1, hzU⟩
        · exact Or.inl ⟨⟨hz.1, hzU⟩, hz.2⟩
      exact hnot_cnt_X₀ ((hcnt.union hX₀U_cnt).mono hsub)
    have hge : Cardinal.aleph 1 ≤ Cardinal.mk ↥(X₁ ∩ Set.Ioo a b) := by
      have hlt : Cardinal.aleph0 < Cardinal.mk ↥(X₁ ∩ Set.Ioo (p : ℝ) q) :=
        not_le.mp (mt Cardinal.le_aleph0_iff_set_countable.mp hnot_cnt_X₁)
      have hsub : Set.Ioo (p : ℝ) q ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hap.le hqb.le
      exact (Cardinal.aleph_one_le_iff.mpr hlt).trans
        (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right X₁ hsub))
    have hle : Cardinal.mk ↥(X₁ ∩ Set.Ioo a b) ≤ Cardinal.aleph 1 :=
      (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_eq hX₁_mk
    exact le_antisymm hle hge
  -- Step 3: Remove right-isolated and left-isolated points of `X₁`.
  let R : Set ℝ := {x ∈ X₁ | ∃ r > x, X₁ ∩ Set.Ioo x r = ∅}
  let L : Set ℝ := {x ∈ X₁ | ∃ l < x, X₁ ∩ Set.Ioo l x = ∅}
  have hRL_cnt : (R ∪ L).Countable :=
    (countable_right_isolated X₁).union (countable_left_isolated X₁)
  -- Step 4: Form `Y := X₁ \ (R ∪ L)` and prove `#Y = ℵ₁` and one-sided `ℵ₁`-density in `Y`.
  let Y : Set ℝ := X₁ \ (R ∪ L)
  have hY_sub : Y ⊆ X := Set.sdiff_subset.trans (Set.sdiff_subset.trans hX₀_sub)
  have hY_mk : Cardinal.mk Y = Cardinal.aleph 1 := mk_sdiff_countable_eq_aleph_one hX₁_mk hRL_cnt
  have hY_right : ∀ {y r : ℝ}, y ∈ Y → y < r →
      Cardinal.mk ↥(Y ∩ Set.Ioo y r) = Cardinal.aleph 1 := by
    intro y r hy hyr
    refine mk_trace_sdiff_eq_aleph_one hX₁_nbhd hRL_cnt ?_
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hy.2 (Or.inl ⟨hy.1, r, hyr, hemp⟩)
  have hY_left : ∀ {y l : ℝ}, y ∈ Y → l < y →
      Cardinal.mk ↥(Y ∩ Set.Ioo l y) = Cardinal.aleph 1 := by
    intro y l hy hly
    refine mk_trace_sdiff_eq_aleph_one hX₁_nbhd hRL_cnt ?_
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hy.2 (Or.inr ⟨hy.1, l, hly, hemp⟩)
  have hY_ne : Y.Nonempty := nonempty_of_mk_eq_aleph_one hY_mk
  -- Step 5: Extract a countable order-dense, coinitial, cofinal skeleton `Q₀ ⊆ Y`.
  let J_idx := {p : ℚ × ℚ // p.1 < p.2 ∧ (Y ∩ Set.Ioo (p.1 : ℝ) p.2).Nonempty}
  let pick : J_idx → ℝ := fun p ↦ p.property.2.choose
  have hpick_mem : ∀ p : J_idx, pick p ∈ Y ∩ Set.Ioo (p.val.1 : ℝ) p.val.2 :=
    fun p ↦ p.property.2.choose_spec
  let Q₀ : Set ℝ := Set.range pick
  have hQ₀_sub : Q₀ ⊆ Y := by
    rintro _ ⟨p, rfl⟩
    exact (hpick_mem p).1
  have hQ₀_cnt : Q₀.Countable := Set.countable_range pick
  have hQ₀_hit : ∀ {a b : ℝ}, (Y ∩ Set.Ioo a b).Nonempty → (Q₀ ∩ Set.Ioo a b).Nonempty := by
    rintro a b ⟨y, hyY, hay, hyb⟩
    obtain ⟨p, hap, hpy⟩ := exists_rat_btwn hay
    obtain ⟨q, hyq, hqb⟩ := exists_rat_btwn hyb
    have hpq : p < q := Rat.cast_lt.mp (hpy.trans hyq)
    let j : J_idx := ⟨(p, q), hpq, ⟨y, hyY, hpy, hyq⟩⟩
    exact ⟨pick j, ⟨j, rfl⟩, hap.trans (hpick_mem j).2.1, (hpick_mem j).2.2.trans hqb⟩
  have hY_right_ne : ∀ {y r : ℝ}, y ∈ Y → y < r → (Y ∩ Set.Ioo y r).Nonempty :=
    fun hy hyr ↦ nonempty_of_mk_eq_aleph_one (hY_right hy hyr)
  have hY_left_ne : ∀ {y l : ℝ}, y ∈ Y → l < y → (Y ∩ Set.Ioo l y).Nonempty :=
    fun hy hly ↦ nonempty_of_mk_eq_aleph_one (hY_left hy hly)
  have hQ₀_below : ∀ y : Y, ∃ q : Q₀, q.val < y.val := fun y ↦
    let ⟨q, hqQ, _, hqy⟩ := hQ₀_hit (hY_left_ne y.property (sub_lt_self y.val zero_lt_one))
    ⟨⟨q, hqQ⟩, hqy⟩
  have hQ₀_above : ∀ y : Y, ∃ q : Q₀, y.val < q.val := fun y ↦
    let ⟨q, hqQ, hyq, _⟩ := hQ₀_hit (hY_right_ne y.property (lt_add_of_pos_right y.val zero_lt_one))
    ⟨⟨q, hqQ⟩, hyq⟩
  have hQ₀_between : ∀ {y₁ y₂ : Y}, y₁ < y₂ → ∃ q : Q₀, y₁.val < q.val ∧ q.val < y₂.val :=
    fun {y₁ _} hlt ↦
      let ⟨q, hqQ, h1, h2⟩ := hQ₀_hit (hY_right_ne y₁.property (Subtype.coe_lt_coe.mpr hlt))
      ⟨⟨q, hqQ⟩, h1, h2⟩
  have : Countable Q₀ := hQ₀_cnt.to_subtype
  have : Nonempty Q₀ :=
    let ⟨y₀, hy₀⟩ := hY_ne
    let ⟨q, _⟩ := hQ₀_below ⟨y₀, hy₀⟩
    ⟨q⟩
  have : NoMinOrder Q₀ :=
    ⟨fun q ↦
      let ⟨q', hq'⟩ := hQ₀_below ⟨q.val, hQ₀_sub q.property⟩
      ⟨q', hq'⟩⟩
  have : NoMaxOrder Q₀ :=
    ⟨fun q ↦
      let ⟨q', hq'⟩ := hQ₀_above ⟨q.val, hQ₀_sub q.property⟩
      ⟨q', hq'⟩⟩
  have : DenselyOrdered Q₀ :=
    ⟨fun q₁ q₂ hlt ↦
      let ⟨q, h1, h2⟩ :=
        hQ₀_between (y₁ := ⟨q₁.val, hQ₀_sub q₁.property⟩) (y₂ := ⟨q₂.val, hQ₀_sub q₂.property⟩)
          (Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr hlt))
      ⟨q, h1, h2⟩⟩
  -- Step 6: Cantor isomorphism `φ : Q₀ ≃o ℚ` and Dedekind-cut map `Φ : Y → ℝ`.
  obtain ⟨φ⟩ := _root_.Order.iso_of_countable_dense Q₀ ℚ
  let cutSet : Y → Set ℝ := fun y ↦ (fun q : Q₀ ↦ (φ q : ℝ)) '' {q : Q₀ | q.val < y.val}
  have hcut_ne : ∀ y : Y, (cutSet y).Nonempty := fun y ↦
    let ⟨q, hqy⟩ := hQ₀_below y
    ⟨(φ q : ℝ), q, hqy, rfl⟩
  have hcut_bdd_of_le : ∀ {y : Y} {q : Q₀}, y.val ≤ q.val → ∀ r ∈ cutSet y, r ≤ (φ q : ℝ) := by
    rintro y q hyq _ ⟨q', hq'y, rfl⟩
    exact Rat.cast_le.mpr (φ.monotone (Subtype.mk_lt_mk.mpr (hq'y.trans_le hyq)).le)
  have hcut_bdd : ∀ y : Y, BddAbove (cutSet y) := fun y ↦
    let ⟨q, hyq⟩ := hQ₀_above y
    ⟨(φ q : ℝ), hcut_bdd_of_le hyq.le⟩
  let Φ : Y → ℝ := fun y ↦ sSup (cutSet y)
  have hΦ_le_of_le : ∀ {y : Y} {q : Q₀}, y.val ≤ q.val → Φ y ≤ (φ q : ℝ) :=
    fun hyq ↦ csSup_le (hcut_ne _) (hcut_bdd_of_le hyq)
  have hle_Φ_of_lt : ∀ {q : Q₀} {y : Y}, q.val < y.val → (φ q : ℝ) ≤ Φ y :=
    fun {q _} hqy ↦ le_csSup (hcut_bdd _) ⟨q, hqy, rfl⟩
  have hΦ_strictMono : StrictMono Φ := by
    intro y₁ y₂ hlt
    obtain ⟨q₁, hy₁q₁, hq₁y₂⟩ := hQ₀_between hlt
    obtain ⟨q₂, hq₁q₂, hq₂y₂⟩ :=
      hQ₀_between (y₁ := ⟨q₁.val, hQ₀_sub q₁.property⟩) (y₂ := y₂) (Subtype.mk_lt_mk.mpr hq₁y₂)
    have hqlt : q₁ < q₂ := Subtype.mk_lt_mk.mpr hq₁q₂
    have hφlt : (φ q₁ : ℝ) < (φ q₂ : ℝ) := Rat.cast_lt.mpr (φ.strictMono hqlt)
    exact ((hΦ_le_of_le hy₁q₁.le).trans_lt hφlt).trans_le (hle_Φ_of_lt hq₂y₂)
  let D : Set ℝ := Set.range Φ
  let e : Y ≃o D := hΦ_strictMono.orderIso Φ
  have hD_mk : Cardinal.mk D = Cardinal.aleph 1 :=
    (Cardinal.mk_congr e.toEquiv.symm).trans hY_mk
  have hD_dense : IsAlephOneDenseReal D := by
    intro u v huv
    obtain ⟨r₁, hur₁, hr₁v⟩ := exists_rat_btwn huv
    obtain ⟨r₂, hr₁r₂, hr₂v⟩ := exists_rat_btwn hr₁v
    have hrr : r₁ < r₂ := Rat.cast_lt.mp hr₁r₂
    let q₁ : Q₀ := φ.symm r₁
    let q₂ : Q₀ := φ.symm r₂
    have hq₁q₂ : q₁.val < q₂.val := Subtype.coe_lt_coe.mpr (φ.symm.strictMono hrr)
    have hcard_mid : Cardinal.mk ↥(Y ∩ Set.Ioo q₁.val q₂.val) = Cardinal.aleph 1 :=
      hY_right (hQ₀_sub q₁.property) hq₁q₂
    let g : ↥(Y ∩ Set.Ioo q₁.val q₂.val) → ↥(D ∩ Set.Ioo u v) := fun z ↦
      ⟨Φ ⟨z.val, z.property.1⟩, ⟨⟨z.val, z.property.1⟩, rfl⟩, by
        have hlo : u < Φ ⟨z.val, z.property.1⟩ := by
          have h1 : (r₁ : ℝ) ≤ Φ ⟨z.val, z.property.1⟩ := by
            simpa [q₁] using (hle_Φ_of_lt z.property.2.1 : (φ q₁ : ℝ) ≤ Φ ⟨z.val, z.property.1⟩)
          exact hur₁.trans_le h1
        have hhi : Φ ⟨z.val, z.property.1⟩ < v := by
          have h2 : Φ ⟨z.val, z.property.1⟩ ≤ (r₂ : ℝ) := by
            simpa [q₂] using (hΦ_le_of_le z.property.2.2.le : Φ ⟨z.val, z.property.1⟩ ≤ (φ q₂ : ℝ))
          exact h2.trans_lt hr₂v
        exact ⟨hlo, hhi⟩⟩
    have hg_inj : Function.Injective g := fun z₁ z₂ hgeq ↦ by
      have hΦeq : Φ ⟨z₁.val, z₁.property.1⟩ = Φ ⟨z₂.val, z₂.property.1⟩ := congrArg Subtype.val hgeq
      have hYeq : (⟨z₁.val, z₁.property.1⟩ : Y) = ⟨z₂.val, z₂.property.1⟩ :=
          hΦ_strictMono.injective hΦeq
      exact Subtype.ext (congrArg (Subtype.val : Y → ℝ) hYeq)
    refine le_antisymm ?_ ?_
    · exact (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_eq hD_mk
    · rw [← hcard_mid]
      exact Cardinal.mk_le_of_injective hg_inj
  exact ⟨Y, D, hY_sub, hY_mk, hD_dense, ⟨e⟩⟩

end Set

namespace Order

/-- Under `PaperLib.Order.BaumgartnerAxiom`, any two uncountable subsets `X₁, X₂ : Set ℝ` contain
subsets `Y₁ ⊆ X₁` and `Y₂ ⊆ X₂` of cardinality `ℵ₁` satisfying both `Nonempty (Y₁ ≃o Y₂)` and
`Nonempty (Y₁ ≃o Y₂ᵒᵈ)`. -/
theorem BaumgartnerAxiom.exists_subset_mk_eq_aleph_one_orderIso (hBA : BaumgartnerAxiom)
    {X₁ X₂ : _root_.Set ℝ} (hX₁ : ¬ X₁.Countable) (hX₂ : ¬ X₂.Countable) :
    ∃ Y₁ Y₂ : _root_.Set ℝ, Y₁ ⊆ X₁ ∧ Y₂ ⊆ X₂ ∧ Cardinal.mk Y₁ = Cardinal.aleph 1 ∧
      Cardinal.mk Y₂ = Cardinal.aleph 1 ∧ Nonempty (Y₁ ≃o Y₂) ∧ Nonempty (Y₁ ≃o Y₂ᵒᵈ) := by
  obtain ⟨Y₁, D₁, hY₁, hmk₁, hD₁, ⟨e₁⟩⟩ :=
    Set.exists_subset_mk_eq_aleph_one_orderIso_isAlephOneDenseReal hX₁
  obtain ⟨Y₂, D₂, hY₂, hmk₂, hD₂, ⟨e₂⟩⟩ :=
    Set.exists_subset_mk_eq_aleph_one_orderIso_isAlephOneDenseReal hX₂
  obtain ⟨g⟩ := hBA hD₁ hD₂
  obtain ⟨h⟩ := hBA.nonempty_orderIso_dual hD₂
  exact ⟨Y₁, Y₂, hY₁, hY₂, hmk₁, hmk₂, ⟨(e₁.trans g).trans e₂.symm⟩,
    ⟨((e₁.trans g).trans h).trans e₂.dual.symm⟩⟩

/-- **Order-Reversing Bijection on an $\aleph_1$-Subset under Baumgartner's Axiom**: assuming
`PaperLib.Order.BaumgartnerAxiom`, every uncountable subset `X : Set ℝ` contains a subset
`Y ⊆ X` of cardinality `ℵ₁` admitting a strictly decreasing bijection `f : Y → Y`. -/
theorem BaumgartnerAxiom.exists_subset_mk_eq_aleph_one_strictAnti_bijective
    (hBA : BaumgartnerAxiom) {X : _root_.Set ℝ} (hX : ¬ X.Countable) :
    ∃ (Y : _root_.Set ℝ) (f : Y → Y), Y ⊆ X ∧ Cardinal.mk Y = Cardinal.aleph 1 ∧
      StrictAnti f ∧ Function.Bijective f := by
  obtain ⟨Y, D, hY_sub, hY_mk, hD, ⟨e⟩⟩ :=
    Set.exists_subset_mk_eq_aleph_one_orderIso_isAlephOneDenseReal hX
  obtain ⟨d⟩ := hBA.nonempty_orderIso_dual hD
  let ψ : Y ≃o Yᵒᵈ := (e.trans d).trans e.dual.symm
  let f : Y → Y := fun y ↦ OrderDual.ofDual (ψ y)
  have hf_anti : StrictAnti f := fun y₁ y₂ hlt ↦ by
    change ψ y₁ < ψ y₂
    exact ψ.strictMono hlt
  have hf_bij : Function.Bijective f := OrderDual.ofDual.bijective.comp ψ.bijective
  exact ⟨Y, f, hY_sub, hY_mk, hf_anti, hf_bij⟩

end Order

end PaperLib
