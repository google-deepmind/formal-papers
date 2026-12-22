/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.BigOperators.Finset.Swap
import TauCeti.Algebra.Order.BigOperators.Sum.LtSum
import TauCeti.Combinatorics.Young.StandardTableau.Order

/-!
# Characteristic-Free Two-Row Standard Basis and Hook-Length Dimension Formula

This module develops the characteristic-free standard basis theorem and hook-length dimension
formula for two-row Specht modules `S^{(m - j, j)}` over arbitrary commutative rings `R`
and arbitrary fields `F`:

1. **Standard tableau count for two-row shapes**:
   `SymmetricGroup.standardCount_ofPartition_twoRow` proves
   `f^{(m-j, j)} = m.choose j - (if j = 0 then 0 else m.choose (j - 1))` directly from the
   Frobenius determinant formula.
2. **Characteristic-free linear independence of standard polytabloids**:
   `SymmetricGroup.linearIndependent_polytabloid_commRing` extends
   `TauCeti.linearIndependent_polytabloid` from `ℚ` to any commutative ring `R` via tabloid
   dominance triangularity.
3. **Division-free two-row Garnir straightening and standard basis**:
   `TauCeti.YoungTableau.polytabloid_eq_add_swap_of_twoRow` and
   `TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_standard_twoRow` straighten every
   two-row polytabloid into an `R`-linear combination of standard polytabloids over any commutative
   ring `R`, yielding the basis `SymmetricGroup.twoRowStandardPolytabloidBasis` and the
   field-independent dimension formula `SymmetricGroup.finrank_spechtModule_twoRow`.

## Main declarations

- `SymmetricGroup.standardCount_ofPartition_twoRow`: exact formula for `standardCount` of
  `(m - j, j)`.
- `SymmetricGroup.linearIndependent_polytabloid_commRing`: linear independence of standard
  polytabloids over any commutative ring `R`.
- `TauCeti.YoungTableau.polytabloid_eq_add_swap_of_twoRow`,
  `TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_standard_twoRow`,
  `SymmetricGroup.spechtSubrepresentation_eq_span_standard_twoRow`: division-free two-row Garnir
  relation and standard-polytabloid spanning.
- `SymmetricGroup.twoRowStandardPolytabloidBasis`,
  `SymmetricGroup.coe_twoRowStandardPolytabloidBasis`,
  `SymmetricGroup.finrank_spechtSubrepresentation_twoRow`,
  `SymmetricGroup.finrank_spechtModule_twoRow`:
  characteristic-free standard basis and hook-length dimension formula.

## References

* Joshua E. Ducey, Colby J. Sherwood, *A representation-theoretic computation of the rank of
  $1$-intersection incidence matrices: $2$-subsets vs. $n$-subsets*, arXiv:2205.04660 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

namespace SymmetricGroup

open TauCeti

/-- Exact count of standard Young tableaux of two-row shape `(m - j, j)`:
`f^{(m-j, j)} = m.choose j - (if j = 0 then 0 else m.choose (j - 1))`. -/
theorem standardCount_ofPartition_twoRow (m j : ℕ) (h : 2 * j ≤ m) :
    standardCount (YoungDiagram.ofPartition (Nat.Partition.twoRow m j h)) =
      Nat.choose m j - (if j = 0 then 0 else Nat.choose m (j - 1)) := by
  set μ := YoungDiagram.ofPartition (Nat.Partition.twoRow m j h)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [↓reduceIte, Nat.sub_zero, Nat.choose_zero_right]
    have hcol : μ.colLen 0 ≤ 1 := by
      simp only [μ, YoungDiagram.colLen_ofPartition_twoRow]
      split_ifs <;> omega
    exact standardCount_eq_one_of_colLen_le_one hcol
  · simp only [hj.ne', ↓reduceIte]
    have hcol : μ.colLen 0 ≤ 2 := YoungDiagram.colLen_zero_ofPartition_twoRow_le m j h
    have hfrob := standardCount_mul_prod_factorial_betaNumber μ hcol
    have hcard : μ.card = m := YoungDiagram.card_ofPartition_twoRow m j h
    have hb0 : μ.betaNumber 2 0 = m - j + 1 := by
      rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition_twoRow_zero]
    have hb1 : μ.betaNumber 2 1 = j := by
      rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition_twoRow_one]
      omega
    have hprod_fact : (∏ i ∈ Finset.range 2, (μ.betaNumber 2 i)!) =
        Nat.factorial (m - j + 1) * j ! := by
      rw [Finset.prod_range_succ, Finset.prod_range_one, hb0, hb1]
    have hprod_diff : (∏ k ∈ Finset.range 2, ∏ l ∈ Finset.Ico (k + 1) 2,
        (μ.betaNumber 2 k - μ.betaNumber 2 l)) = m - 2 * j + 1 := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      have h1 : Finset.Ico 1 2 = {1} := Nat.Ico_succ_singleton 1
      have h2 : Finset.Ico 2 2 = ∅ := Finset.Ico_self 2
      rw [h1, h2, Finset.prod_singleton, Finset.prod_empty, mul_one, hb0, hb1]
      omega
    rw [hprod_fact, hprod_diff, hcard] at hfrob
    have hch1 : Nat.choose m j * (j ! * (m - j)!) = m ! := by
      simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (n := m) (k := j) (by omega)
    have hch2 : Nat.choose m (j - 1) * ((j - 1)! * (m - (j - 1))!) = m ! := by
      simpa [mul_assoc] using
        Nat.choose_mul_factorial_mul_factorial (n := m) (k := j - 1) (by omega)
    have hsub1 : m - (j - 1) = m - j + 1 := by omega
    rw [hsub1] at hch2
    have hfact_j : j * (j - 1)! = j ! := Nat.mul_factorial_pred hj.ne'
    have hfact_mj : (m - j + 1) * (m - j)! = (m - j + 1)! := Nat.factorial_succ (m - j)
    have h1 : Nat.choose m j * ((m - j + 1)! * j !) = m ! * (m - j + 1) := by
      calc Nat.choose m j * ((m - j + 1)! * j !)
          = Nat.choose m j * (j ! * (m - j)!) * (m - j + 1) := by rw [← hfact_mj]; ring
        _ = m ! * (m - j + 1) := by rw [hch1]
    have h2 : Nat.choose m (j - 1) * ((m - j + 1)! * j !) = m ! * j := by
      calc Nat.choose m (j - 1) * ((m - j + 1)! * j !)
          = Nat.choose m (j - 1) * ((j - 1)! * (m - j + 1)!) * j := by rw [← hfact_j]; ring
        _ = m ! * j := by rw [hch2]
    have hpos : 0 < (m - j + 1)! * j ! := by positivity
    have hle_choose : Nat.choose m (j - 1) ≤ Nat.choose m j :=
      Nat.le_of_mul_le_mul_right (by rw [h1, h2]; exact Nat.mul_le_mul_left _ (by omega)) hpos
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [hfrob, Nat.sub_mul, h1, h2, ← Nat.mul_sub_left_distrib]
    congr 1
    omega

private def myRowCount {μ : YoungDiagram} (t : YoungTableau μ) (m i : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin μ.card ↦ (k : ℕ) < m ∧ YoungTableau.rowIndex t k ≤ i).card

private theorem myRowCount_congr {μ : YoungDiagram} {t u : YoungTableau μ}
    (h : YoungTableau.rowIndex t = YoungTableau.rowIndex u) (m i : ℕ) :
    myRowCount t m i = myRowCount u m i := by
  rw [myRowCount, myRowCount, h]

private theorem myRowCount_succ {μ : YoungDiagram} (t : YoungTableau μ)
    (k : Fin μ.card) (i : ℕ) :
    myRowCount t ((k : ℕ) + 1) i =
      myRowCount t (k : ℕ) i + if YoungTableau.rowIndex t k ≤ i then 1 else 0 := by
  classical
  have hsingle : (if YoungTableau.rowIndex t k ≤ i then 1 else 0) =
      ∑ x : Fin μ.card, if x = k then (if YoungTableau.rowIndex t x ≤ i then 1 else 0) else 0 := by
    simp
  rw [myRowCount, myRowCount, Finset.card_filter, Finset.card_filter, hsingle,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases lt_trichotomy (x : ℕ) (k : ℕ) with h | h | h
  · have hx : x ≠ k := fun he ↦ absurd (congrArg Fin.val he) h.ne
    simp [h, Nat.lt_succ_of_lt h, hx]
  · have hx : x = k := Fin.ext h
    subst hx
    simp
  · have hx : x ≠ k := fun he ↦ absurd (congrArg Fin.val he) h.ne'
    simp [Nat.not_lt.mpr h.le, Nat.not_lt.mpr h, hx]

private theorem rowIndex_eq_of_myRowCount_eq {μ : YoungDiagram} {t u : YoungTableau μ}
    (h : ∀ m ≤ μ.card, ∀ i < μ.colLen 0, myRowCount t m i = myRowCount u m i) :
    YoungTableau.rowIndex t = YoungTableau.rowIndex u := by
  funext k
  have key : ∀ i < μ.colLen 0, (YoungTableau.rowIndex t k ≤ i ↔ YoungTableau.rowIndex u k ≤ i) := by
    intro i hi
    have h1 := h ((k : ℕ) + 1) k.isLt i hi
    rw [myRowCount_succ, myRowCount_succ, h (k : ℕ) k.isLt.le i hi] at h1
    have h2 : (if YoungTableau.rowIndex t k ≤ i then 1 else 0) =
        if YoungTableau.rowIndex u k ≤ i then (1 : ℕ) else 0 :=
      Nat.add_left_cancel h1
    constructor
    · intro hp
      by_contra hq
      rw [ite_eq_left hp, ite_eq_right hq] at h2
      exact absurd h2 one_ne_zero
    · intro hq
      by_contra hp
      rw [ite_eq_right hp, ite_eq_left hq] at h2
      exact absurd h2 zero_ne_one
  exact le_antisymm ((key _ (YoungTableau.rowIndex_lt_colLen_zero u k)).mpr le_rfl)
    ((key _ (YoungTableau.rowIndex_lt_colLen_zero t k)).mp le_rfl)

private def rowWeight (μ : YoungDiagram) (t : YoungTableau μ) : ℕ :=
  ∑ m ∈ Finset.range (μ.card + 1), ∑ i ∈ Finset.range (μ.colLen 0), myRowCount t m i

private theorem rowWeight_congr {μ : YoungDiagram} {t u : YoungTableau μ}
    (h : YoungTableau.rowIndex t = YoungTableau.rowIndex u) :
    rowWeight μ t = rowWeight μ u :=
  Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ myRowCount_congr h m i

private theorem myRowCount_le_of_colSubgroup {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ YoungTableau.colSubgroup T.toTableau)
    (m i : ℕ) :
    myRowCount (YoungTableau.relabel q T.toTableau) m i ≤ myRowCount T.toTableau m i := by
  classical
  have hcol : ∀ k, YoungTableau.colIndex T.toTableau (q k) = YoungTableau.colIndex T.toTableau k :=
    YoungTableau.mem_colSubgroup.mp hq
  have hreindex : myRowCount (YoungTableau.relabel q T.toTableau) m i =
      (Finset.univ.filter fun x : Fin μ.card ↦
        ((q x : Fin μ.card) : ℕ) < m ∧ YoungTableau.rowIndex T.toTableau x ≤ i).card := by
    rw [myRowCount]
    refine Finset.card_equiv (q⁻¹ : Equiv.Perm (Fin μ.card)) fun k ↦ ?_
    simp [YoungTableau.rowIndex_relabel]
  have hmemJ : ∀ x : Fin μ.card,
      YoungTableau.colIndex T.toTableau x ∈
        Finset.image (YoungTableau.colIndex T.toTableau) Finset.univ := fun x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [hreindex, myRowCount,
    Finset.card_eq_sum_card_fiberwise (f := YoungTableau.colIndex T.toTableau)
      (t := Finset.image (YoungTableau.colIndex T.toTableau) Finset.univ) fun x _ ↦ hmemJ x,
    Finset.card_eq_sum_card_fiberwise (f := YoungTableau.colIndex T.toTableau)
      (t := Finset.image (YoungTableau.colIndex T.toTableau) Finset.univ) fun x _ ↦ hmemJ x]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set A : Finset (Fin μ.card) :=
    Finset.univ.filter fun x ↦
      YoungTableau.colIndex T.toTableau x = j ∧ YoungTableau.rowIndex T.toTableau x ≤ i with hA
  have hleft : ((Finset.univ.filter fun x : Fin μ.card ↦
        ((q x : Fin μ.card) : ℕ) < m ∧ YoungTableau.rowIndex T.toTableau x ≤ i).filter
      fun x ↦ YoungTableau.colIndex T.toTableau x = j) =
      A.filter fun x ↦ ((q x : Fin μ.card) : ℕ) < m := by
    ext x
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hright : ((Finset.univ.filter fun x : Fin μ.card ↦
        (x : ℕ) < m ∧ YoungTableau.rowIndex T.toTableau x ≤ i).filter
      fun x ↦ YoungTableau.colIndex T.toTableau x = j) =
      A.filter fun x : Fin μ.card ↦ (x : ℕ) < m := by
    ext x
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hleft, hright]
  have himage : (A.filter fun x : Fin μ.card ↦ ((q x : Fin μ.card) : ℕ) < m).card =
      ((A.image q).filter fun y : Fin μ.card ↦ (y : ℕ) < m).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ q.injective]
  rw [himage]
  set p : Fin μ.card → Prop := fun y ↦ (y : ℕ) < m
  by_cases hall : ∀ x ∈ A, p x
  · rw [Finset.filter_true_of_mem hall]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (le_of_eq (Finset.card_image_of_injective _ q.injective))
  · obtain ⟨a, ha, hpa⟩ : ∃ a ∈ A, ¬ p a := by
      by_contra hc
      exact hall fun x hx ↦ not_not.mp fun hpx ↦ hc ⟨x, hx, hpx⟩
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨hyC, hpy⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyC
    have hca : YoungTableau.colIndex T.toTableau (q x) = YoungTableau.colIndex T.toTableau a := by
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ha
      rw [hcol x, hx.1, ha.1]
    have hlt : q x < a := by
      rcases lt_trichotomy (q x) a with h | h | h
      · exact h
      · exact absurd (h ▸ hpy) hpa
      · exact absurd (lt_trans (Fin.lt_def.mp h) hpy) hpa
    have hmemA : q x ∈ A := by
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨(hcol x).trans (by
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.1),
        le_of_lt (lt_of_lt_of_le ((T.lt_iff_rowIndex_lt hca).mp hlt) ha.2)⟩
    exact Finset.mem_filter.mpr ⟨hmemA, hpy⟩

private theorem rowIndex_eq_of_rowWeight_le {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ YoungTableau.colSubgroup T.toTableau)
    (hw : rowWeight μ T.toTableau ≤ rowWeight μ (YoungTableau.relabel q T.toTableau)) :
    YoungTableau.rowIndex (YoungTableau.relabel q T.toTableau) =
      YoungTableau.rowIndex T.toTableau := by
  have hle' := myRowCount_le_of_colSubgroup T hq
  have hle : rowWeight μ (YoungTableau.relabel q T.toTableau) ≤ rowWeight μ T.toTableau :=
    Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦ hle' m i
  have hinner := (Finset.sum_eq_sum_iff_of_le
    fun m (_ : m ∈ Finset.range (μ.card + 1)) ↦ Finset.sum_le_sum fun i _ ↦ hle' m i).mp
      (le_antisymm hle hw)
  refine rowIndex_eq_of_myRowCount_eq fun m hm i hi ↦ ?_
  exact (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle' m i).mp
    (hinner m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) i (Finset.mem_range.mpr hi)

/-- Over **any** commutative ring `R`, the standard polytabloids of any Young diagram `μ` are
`R`-linearly independent. -/
theorem linearIndependent_polytabloid_commRing (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    LinearIndependent R fun T : StandardYoungTableau μ ↦
      YoungTableau.polytabloid (R := R) T.toTableau := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum T₁ hT₁
  by_contra hg
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image (s.filter fun T ↦ g T ≠ 0)
    (fun T ↦ rowWeight μ T.toTableau) ⟨T₁, Finset.mem_filter.mpr ⟨hT₁, hg⟩⟩
  obtain ⟨hT₀s, hg₀⟩ := Finset.mem_filter.mp hT₀
  have hzero : ∀ T ∈ s, T ≠ T₀ →
      (g T • YoungTableau.polytabloid (R := R) T.toTableau).coeff
        (YoungTableau.tabloid T₀.toTableau) = 0 := by
    intro T hTs hTne
    rcases eq_or_ne (g T) 0 with h0 | h0
    · simp [h0]
    have hvanish : (YoungTableau.polytabloid (R := R) T.toTableau).coeff
        (YoungTableau.tabloid T₀.toTableau) = 0 := by
      refine YoungTableau.polytabloid_coeff_eq_zero_of_forall_ne _ fun q hq hcontra ↦ hTne ?_
      have hrow : YoungTableau.rowIndex (YoungTableau.relabel q T.toTableau) =
          YoungTableau.rowIndex T₀.toTableau := by
        rw [← YoungTableau.tabloid_eq_iff_rowIndex_eq, YoungTableau.tabloid_relabel, hcontra]
      have hw : rowWeight μ T.toTableau ≤ rowWeight μ (YoungTableau.relabel q T.toTableau) := by
        rw [rowWeight_congr hrow]
        exact hmax T (Finset.mem_filter.mpr ⟨hTs, h0⟩)
      exact StandardYoungTableau.rowIndex_injective μ
        ((rowIndex_eq_of_rowWeight_le T hq hw).symm.trans hrow)
    simp [hvanish]
  have hcoeff : (∑ T ∈ s, g T • YoungTableau.polytabloid (R := R) T.toTableau).coeff
      (YoungTableau.tabloid T₀.toTableau) = 0 := by
    rw [hsum]; simp
  rw [MonoidAlgebra.coeff_sum, sum_apply,
    Finset.sum_eq_single_of_mem T₀ hT₀s hzero] at hcoeff
  simp only [MonoidAlgebra.coeff_smul, smul_apply, YoungTableau.polytabloid_coeff_tabloid,
    smul_eq_mul, mul_one] at hcoeff
  exact hg₀ hcoeff

end SymmetricGroup

namespace TauCeti.YoungTableau

open TauCeti SymmetricGroup

private theorem threeElem_antisymmetrizer_apply_eq_zero {R : Type*} [CommRing R]
    {α V : Type*} [DecidableEq α] [AddCommGroup V] [Module R V]
    (ρ : Representation R (Equiv.Perm α) V)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {v : V}
    (hfix : ρ (Equiv.swap a b) v = v ∨ ρ (Equiv.swap a c) v = v ∨ ρ (Equiv.swap b c) v = v) :
    ρ.asAlgebraHom
      ((1 - MonoidAlgebra.single (Equiv.swap a c) 1 - MonoidAlgebra.single (Equiv.swap b c) 1) *
        (1 - MonoidAlgebra.single (Equiv.swap a b) 1)) v = 0 := by
  have hexp :
      ρ.asAlgebraHom
        ((1 - MonoidAlgebra.single (Equiv.swap a c) 1 - MonoidAlgebra.single (Equiv.swap b c) 1) *
          (1 - MonoidAlgebra.single (Equiv.swap a b) 1)) v =
      v - ρ (Equiv.swap a b) v - ρ (Equiv.swap a c) v +
        ρ (Equiv.swap a c * Equiv.swap a b) v - ρ (Equiv.swap b c) v +
        ρ (Equiv.swap b c * Equiv.swap a b) v := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, map_sub, map_one, map_mul,
      LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      Representation.asAlgebraHom_single_one]
    abel
  rw [hexp]
  have h_ac_ab_ac : Equiv.swap a c * Equiv.swap a b = Equiv.swap b c * Equiv.swap a c := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have h_bc_ab_ac : Equiv.swap b c * Equiv.swap a b = Equiv.swap a b * Equiv.swap a c := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have h_ac_ab_bc : Equiv.swap a c * Equiv.swap a b = Equiv.swap a b * Equiv.swap b c := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have h_bc_ab_bc : Equiv.swap b c * Equiv.swap a b = Equiv.swap a c * Equiv.swap b c := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rcases hfix with hfix | hfix | hfix
  · simp only [map_mul, mul_apply_eq_comp, hfix]
    abel
  · rw [h_ac_ab_ac, h_bc_ab_ac]
    simp only [map_mul, mul_apply_eq_comp, hfix]
    abel
  · rw [h_ac_ab_bc, h_bc_ab_bc]
    simp only [map_mul, mul_apply_eq_comp, hfix]
    abel

/-- **Characteristic-free 3-element Garnir relation for two-row shapes**: if `μ.rowLen 2 = 0`,
`a` and `b` lie in the same column of `t` with `a ≠ b`, and `c` lies in a different column, then
over **any** commutative ring `R`, `e_t = e_{(a c) t} + e_{(b c) t}`. -/
theorem polytabloid_eq_add_swap_of_twoRow (R : Type*) [CommRing R] {μ : YoungDiagram}
    (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ) {a b c : Fin μ.card}
    (hab_col : colIndex t a = colIndex t b) (hab : a ≠ b) (hca_col : colIndex t c ≠ colIndex t a) :
    polytabloid (R := R) t =
      polytabloid (R := R) (relabel (Equiv.swap a c) t) +
        polytabloid (R := R) (relabel (Equiv.swap b c) t) := by
  classical
  have hac : a ≠ c := fun h ↦ hca_col (by rw [h])
  have hbc : b ≠ c := fun h ↦ hca_col (by rw [← h, hab_col])
  let H' : Subgroup (Equiv.Perm (Fin μ.card)) :=
    { carrier := {q | q ∈ colSubgroup t ∧ q a = a}
      mul_mem' := fun {p q} hp hq ↦ ⟨mul_mem hp.1 hq.1, by simp [hp.2, hq.2]⟩
      one_mem' := ⟨one_mem _, rfl⟩
      inv_mem' := fun {q} hq ↦ ⟨inv_mem hq.1, q.injective (by simp [hq.2])⟩ }
  have hcol_a : ∀ k : Fin μ.card, colIndex t k = colIndex t a → k = a ∨ k = b := by
    intro k hk
    have hrow_lt : ∀ x : Fin μ.card, rowIndex t x < 2 := fun x ↦ by
      by_contra hge
      have hmem : (2, colIndex t x) ∈ μ :=
        μ.up_left_mem (Nat.le_of_not_lt hge) le_rfl (rowIndex_colIndex_mem t x)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    have hrab : rowIndex t a ≠ rowIndex t b := fun h ↦
      hab (rowIndex_colIndex_injective t (Prod.ext h hab_col))
    have hra := hrow_lt a
    have hrb := hrow_lt b
    have hrk := hrow_lt k
    by_cases hka : rowIndex t k = rowIndex t a
    · exact Or.inl (rowIndex_colIndex_injective t (Prod.ext hka hk))
    · have hrkb : rowIndex t k = rowIndex t b := by omega
      exact Or.inr (rowIndex_colIndex_injective t (Prod.ext hrkb (hk.trans hab_col)))
  have hswap_col : Equiv.swap a b ∈ colSubgroup t := swap_mem_colSubgroup hab_col
  let b' : MonoidAlgebra R (Equiv.Perm (Fin μ.card)) :=
    subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R (Fin μ.card))) H'
  have hfactor : columnAntisymmetrizer (R := R) t =
      (1 - MonoidAlgebra.single (Equiv.swap a b) 1) * b' := by
    ext σ
    rw [columnAntisymmetrizer_coeff, sub_mul, one_mul, MonoidAlgebra.coeff_sub, sub_apply,
      MonoidAlgebra.coeff_single_mul_apply, one_mul]
    simp only [b', subgroupCharSum_coeff, MonoidHom.coe_comp, Function.comp_apply,
      Units.coeHom_apply, coe_signLinearCharacter_apply]
    have hinv : (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.swap_inv a b
    rw [hinv]
    by_cases hσ : σ ∈ colSubgroup t
    · rw [ite_eq_left hσ]
      have hcol_σa : colIndex t (σ a) = colIndex t a := mem_colSubgroup.mp hσ a
      rcases hcol_a (σ a) hcol_σa with hσa | hσa
      · have h1 : σ ∈ H' := ⟨hσ, hσa⟩
        have h2' : Equiv.swap a b * σ ∉ H' := fun hm ↦ by
          have := hm.2
          rw [Equiv.Perm.mul_apply, hσa, Equiv.swap_apply_left] at this
          exact hab this.symm
        rw [ite_eq_left h1, ite_eq_right h2', sub_zero]
      · have h1 : σ ∉ H' := fun hm ↦ hab (hσa.symm.trans hm.2).symm
        have h2' : Equiv.swap a b * σ ∈ H' :=
          ⟨mul_mem hswap_col hσ, by rw [Equiv.Perm.mul_apply, hσa, Equiv.swap_apply_right]⟩
        rw [ite_eq_right h1, ite_eq_left h2', zero_sub, map_mul, Equiv.Perm.sign_swap hab,
          Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, Int.cast_neg, neg_neg]
    · rw [ite_eq_right hσ]
      have h1 : σ ∉ H' := fun hm ↦ hσ hm.1
      have h2' : Equiv.swap a b * σ ∉ H' := fun hm ↦ by
        apply hσ
        have := mul_mem hswap_col hm.1
        rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at this
      rw [ite_eq_right h1, ite_eq_right h2', sub_self]
  let ρ := (permutationModule (R := R) (shapePartition μ)).ρ
  let g : MonoidAlgebra R (Equiv.Perm (Fin μ.card)) :=
    1 - MonoidAlgebra.single (Equiv.swap a c) 1 - MonoidAlgebra.single (Equiv.swap b c) 1
  have hzero : ρ.asAlgebraHom g (polytabloid (R := R) t) = 0 := by
    rw [polytabloid_def, hfactor, map_mul, mul_apply_eq_comp]
    rw [show ρ.asAlgebraHom g
        (ρ.asAlgebraHom (1 - MonoidAlgebra.single (Equiv.swap a b) 1)
          (ρ.asAlgebraHom b' (MonoidAlgebra.single (tabloid t) 1))) =
      ρ.asAlgebraHom (g * (1 - MonoidAlgebra.single (Equiv.swap a b) 1))
        (ρ.asAlgebraHom b' (MonoidAlgebra.single (tabloid t) 1)) by
      rw [map_mul, mul_apply_eq_comp]]
    rw [asAlgebraHom_subgroupCharSum_apply, map_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [map_smul, Representation.ofMulAction_single]
    refine smul_eq_zero_of_right _ ?_
    have hrow_lt : ∀ x : Fin μ.card, rowIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) x < 2 := by
      intro x
      by_contra hge
      have hmem : (2, colIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) x) ∈ μ :=
        μ.up_left_mem (Nat.le_of_not_lt hge) le_rfl (rowIndex_colIndex_mem _ x)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    have hra := hrow_lt a
    have hrb := hrow_lt b
    have hrc := hrow_lt c
    have hfix : ρ (Equiv.swap a b)
          (MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1) =
          MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1 ∨
        ρ (Equiv.swap a c) (MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1) =
          MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1 ∨
        ρ (Equiv.swap b c) (MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1) =
          MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1 := by
      have hmk : ∀ x y : Fin μ.card,
          rowIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) x =
            rowIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) y →
          ρ (Equiv.swap x y) (MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1) =
            MonoidAlgebra.single ((q : Equiv.Perm (Fin μ.card)) • tabloid t) 1 := by
        intro x y hxy
        rw [Representation.ofMulAction_single, ← tabloid_relabel,
          smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hxy)]
      by_cases h1 : rowIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) a =
          rowIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) b
      · exact Or.inl (hmk a b h1)
      · by_cases h2' : rowIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) a =
            rowIndex (relabel (q : Equiv.Perm (Fin μ.card)) t) c
        · exact Or.inr (Or.inl (hmk a c h2'))
        · exact Or.inr (Or.inr (hmk b c (by omega)))
    exact threeElem_antisymmetrizer_apply_eq_zero ρ hab hac hbc hfix
  simp only [g, map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self,
    Representation.asAlgebraHom_single_one] at hzero
  rw [sub_eq_zero, sub_eq_iff_eq_add] at hzero
  rw [polytabloid_relabel, polytabloid_relabel]
  exact hzero.trans (add_comm _ _)

private def colMoment2 {μ : YoungDiagram} (t : YoungTableau μ) : ℕ :=
  ∑ k : Fin μ.card, colIndex t k * (k : ℕ)

private def rowMoment2 {μ : YoungDiagram} (t : YoungTableau μ) : ℕ :=
  ∑ k : Fin μ.card, rowIndex t k * (k : ℕ)

private def straightWeight2 {μ : YoungDiagram} (t : YoungTableau μ) : ℕ :=
  (μ.card ^ 3 + 1) * colMoment2 t + rowMoment2 t

private def straightBound2 (μ : YoungDiagram) : ℕ :=
  (μ.card ^ 3 + 1) * μ.card ^ 3 + μ.card ^ 3

private theorem colMoment2_le {μ : YoungDiagram} (t : YoungTableau μ) :
    colMoment2 t ≤ μ.card ^ 3 := by
  calc colMoment2 t ≤ ∑ _k : Fin μ.card, μ.card * μ.card :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul (by
          refine le_of_lt ((colIndex_lt_rowLen t k).trans_le ?_)
          rw [YoungDiagram.rowLen_eq_card]
          exact Finset.card_le_card (Finset.filter_subset _ _)) (le_of_lt k.isLt)
    _ = μ.card * (μ.card * μ.card) := by simp
    _ = μ.card ^ 3 := by ring

private theorem rowMoment2_le {μ : YoungDiagram} (t : YoungTableau μ) :
    rowMoment2 t ≤ μ.card ^ 3 := by
  calc rowMoment2 t ≤ ∑ _k : Fin μ.card, μ.card * μ.card :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul (by
          refine le_of_lt ((rowIndex_lt_colLen_zero t k).trans_le ?_)
          rw [YoungDiagram.colLen_eq_card]
          exact Finset.card_le_card (Finset.filter_subset _ _)) (le_of_lt k.isLt)
    _ = μ.card * (μ.card * μ.card) := by simp
    _ = μ.card ^ 3 := by ring

private theorem straightWeight2_le {μ : YoungDiagram} (t : YoungTableau μ) :
    straightWeight2 t ≤ straightBound2 μ :=
  Nat.add_le_add (Nat.mul_le_mul le_rfl (colMoment2_le t)) (rowMoment2_le t)

private theorem colMoment2_relabel {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) :
    colMoment2 (relabel σ t) = ∑ k : Fin μ.card, colIndex t k * ((σ k : Fin μ.card) : ℕ) := by
  rw [colMoment2]
  simp only [colIndex_relabel]
  rw [← Equiv.sum_comp σ fun k ↦ colIndex t (σ⁻¹ k) * (k : ℕ)]
  simp

private theorem rowMoment2_relabel {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ) :
    rowMoment2 (relabel σ t) = ∑ k : Fin μ.card, rowIndex t k * ((σ k : Fin μ.card) : ℕ) := by
  rw [rowMoment2]
  simp only [rowIndex_relabel]
  rw [← Equiv.sum_comp σ fun k ↦ rowIndex t (σ⁻¹ k) * (k : ℕ)]
  simp

private theorem colMoment2_lt_of_swap {μ : YoungDiagram} {t : YoungTableau μ}
    {x y : Fin μ.card} (hcol : colIndex t x < colIndex t y) (hyx : y < x) :
    colMoment2 t < colMoment2 (relabel (Equiv.swap x y) t) := by
  have hc := sum_swap_apply_add (fun k l ↦ colIndex t k * (l : ℕ)) (Finset.mem_univ x)
    (Finset.mem_univ y)
  rw [colMoment2_relabel]
  have hstep : colMoment2 t + (colIndex t x * (x : ℕ) + colIndex t y * (y : ℕ)) <
      colMoment2 t + (colIndex t x * (y : ℕ) + colIndex t y * (x : ℕ)) :=
    Nat.add_lt_add_left (mul_add_mul_lt_mul_add_mul hcol (Fin.lt_def.mp hyx)) _
  rw [colMoment2, ← hc] at hstep
  exact lt_of_add_lt_add_right hstep

private theorem straightWeight2_lt_of_colMoment2_lt {μ : YoungDiagram} {t t' : YoungTableau μ}
    (h : colMoment2 t < colMoment2 t') : straightWeight2 t < straightWeight2 t' :=
  calc straightWeight2 t = (μ.card ^ 3 + 1) * colMoment2 t + rowMoment2 t := rfl
    _ < (μ.card ^ 3 + 1) * colMoment2 t + (μ.card ^ 3 + 1) :=
        Nat.add_lt_add_left (Nat.lt_succ_of_le (rowMoment2_le t)) _
    _ = (μ.card ^ 3 + 1) * (colMoment2 t + 1) := (Nat.mul_succ _ _).symm
    _ ≤ (μ.card ^ 3 + 1) * colMoment2 t' := Nat.mul_le_mul le_rfl h
    _ ≤ straightWeight2 t' := Nat.le_add_right _ _

private theorem straightWeight2_lt_of_col_swap {μ : YoungDiagram} {t : YoungTableau μ}
    {x y : Fin μ.card} (hcol : colIndex t x = colIndex t y)
    (hrow : rowIndex t x < rowIndex t y) (hyx : y < x) :
    straightWeight2 t < straightWeight2 (relabel (Equiv.swap x y) t) := by
  have hc := sum_swap_apply_add (fun k l ↦ colIndex t k * (l : ℕ)) (Finset.mem_univ x)
    (Finset.mem_univ y)
  have hr := sum_swap_apply_add (fun k l ↦ rowIndex t k * (l : ℕ)) (Finset.mem_univ x)
    (Finset.mem_univ y)
  rw [hcol] at hc
  have hcol' : colMoment2 (relabel (Equiv.swap x y) t) = colMoment2 t := by
    rw [colMoment2_relabel, colMoment2]
    refine Nat.add_right_cancel (m := colIndex t y * (x : ℕ) + colIndex t y * (y : ℕ)) ?_
    rw [hc]; ring
  have hrow' : rowMoment2 t < rowMoment2 (relabel (Equiv.swap x y) t) := by
    rw [rowMoment2_relabel]
    have hstep : rowMoment2 t + (rowIndex t x * (x : ℕ) + rowIndex t y * (y : ℕ)) <
        rowMoment2 t + (rowIndex t x * (y : ℕ) + rowIndex t y * (x : ℕ)) :=
      Nat.add_lt_add_left (mul_add_mul_lt_mul_add_mul hrow (Fin.lt_def.mp hyx)) _
    rw [rowMoment2, ← hr] at hstep
    exact lt_of_add_lt_add_right hstep
  rw [straightWeight2, straightWeight2, hcol']
  exact Nat.add_lt_add_left hrow' _

/-- **Characteristic-free two-row straightening**: for any two-row Young diagram (`μ.rowLen 2 = 0`)
and any commutative ring `R`, every polytabloid `e_t` is an `R`-linear combination of the standard
polytabloids of shape `μ`. -/
theorem polytabloid_mem_span_polytabloid_standard_twoRow (R : Type*) [CommRing R]
    {μ : YoungDiagram} (h2 : μ.rowLen 2 = 0) (t : YoungTableau μ) :
    polytabloid (R := R) t ∈
      Submodule.span R
        (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) := by
  classical
  suffices H : ∀ (N : ℕ) (u : YoungTableau μ), straightBound2 μ - straightWeight2 u ≤ N →
      polytabloid (R := R) u ∈
        Submodule.span R
          (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) from
    H _ t le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u hu
    have hstep : ∀ u' : YoungTableau μ, straightWeight2 u < straightWeight2 u' →
        polytabloid (R := R) u' ∈
          Submodule.span R
            (Set.range fun T : StandardYoungTableau μ ↦ polytabloid (R := R) T.toTableau) := by
      intro u' hlt
      refine ih (straightBound2 μ - straightWeight2 u') ?_ u' le_rfl
      exact lt_of_lt_of_le
        (Nat.sub_lt_sub_left (lt_of_lt_of_le hlt (straightWeight2_le u')) hlt) hu
    by_cases hcol_inc : ∀ x y : Fin μ.card,
        colIndex u x = colIndex u y → rowIndex u x < rowIndex u y → x < y
    · by_cases hrow_inc : ∀ x y : Fin μ.card,
          rowIndex u x = rowIndex u y → colIndex u x < colIndex u y → x < y
      · obtain ⟨T, rfl⟩ := (exists_standardYoungTableau_toTableau_eq_iff u).mpr ⟨hcol_inc, hrow_inc⟩
        exact Submodule.subset_span ⟨T, rfl⟩
      · push Not at hrow_inc
        obtain ⟨x, y, hrow_xy, hcol_xy, hyx⟩ := hrow_inc
        have hne_xy : x ≠ y := fun h ↦ absurd (congrArg (colIndex u) h) hcol_xy.ne
        have hyx_lt : y < x := lt_of_le_of_ne hyx hne_xy.symm
        have hrow_lt : rowIndex u x < 2 := by
          by_contra hge
          have hmem : (2, colIndex u x) ∈ μ :=
            μ.up_left_mem (Nat.le_of_not_lt hge) le_rfl (rowIndex_colIndex_mem u x)
          have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hrow_lt with hrow0 | hrow1
        · have hrx : rowIndex u x = 0 := by omega
          have hry : rowIndex u y = 0 := by omega
          by_cases hcx : colIndex u x < μ.rowLen 1
          · obtain ⟨d, hrd, hcd⟩ :=
              exists_rowIndex_colIndex u (YoungDiagram.mem_iff_lt_rowLen.mpr hcx)
            have hxd_ne : x ≠ d := fun h ↦ by
              have := congrArg (rowIndex u) h; omega
            have hxd_lt : x < d := hcol_inc x d hcd.symm (by omega)
            have hyd_lt : y < d := hyx_lt.trans hxd_lt
            have hrel := polytabloid_eq_add_swap_of_twoRow R h2 u hcd.symm hxd_ne hcol_xy.ne'
            rw [hrel]
            exact Submodule.add_mem _
              (hstep _ (straightWeight2_lt_of_colMoment2_lt (colMoment2_lt_of_swap hcol_xy hyx_lt)))
              (hstep _ (straightWeight2_lt_of_colMoment2_lt
                (colMoment2_lt_of_swap (hcd.symm ▸ hcol_xy) hyd_lt)))
          · have hswap_row : Equiv.swap x y ∈ rowSubgroup u :=
              swap_mem_rowSubgroup hrow_xy
            have hswap_comm : ∀ q ∈ colSubgroup u, Equiv.swap x y * q = q * Equiv.swap x y := by
              intro q hq
              have hfix : ∀ z : Fin μ.card, μ.rowLen 1 ≤ colIndex u z → q z = z := by
                intro z hz
                have hq' : q ∈ prefixColSubgroup u (μ.rowLen 1) := by
                  rwa [prefixColSubgroup_eq_colSubgroup_of_rowLen_one_le u le_rfl]
                exact (mem_prefixColSubgroup.mp hq' z).2 hz
              have hqx : q x = x := hfix x (Nat.le_of_not_lt hcx)
              have hqy : q y = y := hfix y ((Nat.le_of_not_lt hcx).trans hcol_xy.le)
              ext z
              by_cases hzx : z = x
              · subst hzx; simp [Equiv.Perm.mul_apply, hqx, hqy]
              by_cases hzy : z = y
              · subst hzy; simp [Equiv.Perm.mul_apply, hqx, hqy]
              have hqzx : q z ≠ x := fun h ↦ hzx (q.injective (h.trans hqx.symm))
              have hqzy : q z ≠ y := fun h ↦ hzy (q.injective (h.trans hqy.symm))
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy,
                Equiv.swap_apply_of_ne_of_ne hqzx hqzy]
            have hpoly_eq : polytabloid (R := R) (relabel (Equiv.swap x y) u) =
                polytabloid (R := R) u := by
              rw [polytabloid_relabel, polytabloid_eq_sum, map_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [map_smul, Representation.ofMulAction_single, smul_smul,
                hswap_comm q q.property, mul_smul, smul_tabloid_eq_self_iff.mpr hswap_row]
            rw [← hpoly_eq]
            exact hstep _ (straightWeight2_lt_of_colMoment2_lt
              (colMoment2_lt_of_swap hcol_xy hyx_lt))
        · have hrx : rowIndex u x = 1 := hrow1
          have hry : rowIndex u y = 1 := hrow_xy.symm.trans hrow1
          have hcell_b : (0, colIndex u y) ∈ μ :=
            μ.up_left_mem (Nat.zero_le 1) le_rfl (hry ▸ rowIndex_colIndex_mem u y)
          obtain ⟨b, hrb, hcb⟩ := exists_rowIndex_colIndex u hcell_b
          have hby_ne : b ≠ y := fun h ↦ by
            have := congrArg (rowIndex u) h; omega
          have hby_lt : b < y := hcol_inc b y hcb (by omega)
          have hbx_lt : b < x := hby_lt.trans hyx_lt
          have hne_col : colIndex u x ≠ colIndex u b := by
            rw [hcb]
            exact hcol_xy.ne
          have hrel := polytabloid_eq_add_swap_of_twoRow R h2 u hcb hby_ne hne_col
          rw [hrel, Equiv.swap_comm b x, Equiv.swap_comm y x]
          exact Submodule.add_mem _
            (hstep _ (straightWeight2_lt_of_colMoment2_lt
              (colMoment2_lt_of_swap (by rw [hcb]; exact hcol_xy) hbx_lt)))
            (hstep _ (straightWeight2_lt_of_colMoment2_lt (colMoment2_lt_of_swap hcol_xy hyx_lt)))
    · push Not at hcol_inc
      obtain ⟨x, y, hcol_xy, hrow_xy, hyx⟩ := hcol_inc
      have hne_xy : x ≠ y := fun h ↦ absurd (congrArg (rowIndex u) h) hrow_xy.ne
      have hswap : Equiv.swap x y ∈ colSubgroup u := swap_mem_colSubgroup hcol_xy
      have hsign : polytabloid (R := R) (relabel (Equiv.swap x y) u) =
          -polytabloid (R := R) u := by
        rw [polytabloid_relabel_of_mem_colSubgroup hswap, Equiv.Perm.sign_swap hne_xy]
        simp
      have hmem := hstep _ (straightWeight2_lt_of_col_swap hcol_xy hrow_xy
        (lt_of_le_of_ne hyx hne_xy.symm))
      rw [hsign] at hmem
      simpa using neg_mem hmem

end TauCeti.YoungTableau

namespace SymmetricGroup

open TauCeti

/-- Over any commutative ring `R`, the standard polytabloids span the two-row Specht
subrepresentation `spechtSubrepresentation μ` (`μ.rowLen 2 = 0`). -/
theorem spechtSubrepresentation_eq_span_standard_twoRow (R : Type*) [CommRing R]
    {μ : YoungDiagram} (h2 : μ.rowLen 2 = 0) :
    (spechtSubrepresentation (R := R) μ).toSubmodule =
      Submodule.span R
        (Set.range fun T : StandardYoungTableau μ ↦
          YoungTableau.polytabloid (R := R) T.toTableau) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [spechtSubrepresentation_toSubmodule, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact YoungTableau.polytabloid_mem_span_polytabloid_standard_twoRow R h2 t
  · rintro _ ⟨T, rfl⟩
    exact polytabloid_mem_spechtSubrepresentation T.toTableau

/-- **Standard basis of a two-row Specht module over any commutative ring `R`**
(and in particular over any field `F`). -/
noncomputable def twoRowStandardPolytabloidBasis (R : Type*) [CommRing R]
    {m j : ℕ} (h : 2 * j ≤ m) :
    Module.Basis (StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j h))) R
      (spechtSubrepresentation (R := R)
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m j h))).toSubmodule :=
  (Module.Basis.span (linearIndependent_polytabloid_commRing R _)).map
    (LinearEquiv.ofEq _ _
      (spechtSubrepresentation_eq_span_standard_twoRow R
        (YoungDiagram.rowLen_ofPartition_twoRow_of_two_le h le_rfl)).symm)

@[simp]
theorem coe_twoRowStandardPolytabloidBasis (R : Type*) [CommRing R]
    {m j : ℕ} (h : 2 * j ≤ m)
    (T : StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j h))) :
    ((twoRowStandardPolytabloidBasis R h T :
        (spechtSubrepresentation (R := R)
          (YoungDiagram.ofPartition (Nat.Partition.twoRow m j h))).toSubmodule) :
        (permutationModule (R := R)
          (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m j h)))).V) =
      YoungTableau.polytabloid (R := R) T.toTableau := by
  simp [twoRowStandardPolytabloidBasis]

/-- **Hook-length dimension formula for two-row Specht subrepresentations over any field `F`**:
`dim_F S^{(m-j, j)} = m.choose j - (if j = 0 then 0 else m.choose (j - 1))`. -/
theorem finrank_spechtSubrepresentation_twoRow (F : Type*) [Field F] {m j : ℕ} (h : 2 * j ≤ m) :
    Module.finrank F
        (spechtSubrepresentation (R := F)
          (YoungDiagram.ofPartition (Nat.Partition.twoRow m j h))).toSubmodule =
      Nat.choose m j - (if j = 0 then 0 else Nat.choose m (j - 1)) := by
  rw [Module.finrank_eq_card_basis (twoRowStandardPolytabloidBasis F h), ← standardCount_def]
  exact standardCount_ofPartition_twoRow m j h

/-- **Hook-length dimension formula for two-row Specht modules over any field `F`**:
`dim_F S^{(m-j, j)} = m.choose j - (if j = 0 then 0 else m.choose (j - 1))`. -/
theorem finrank_spechtModule_twoRow (F : Type*) [Field F] {m j : ℕ} (h : 2 * j ≤ m) :
    Module.finrank F (spechtModule (R := F) (Nat.Partition.twoRow m j h)) =
      Nat.choose m j - (if j = 0 then 0 else Nat.choose m (j - 1)) :=
  finrank_spechtSubrepresentation_twoRow F h

end SymmetricGroup
