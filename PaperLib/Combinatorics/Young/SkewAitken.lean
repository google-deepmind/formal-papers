module

public import PaperLib.Combinatorics.Young.SkewDecomposition
public import PaperLib.Combinatorics.Young.SkewExcited
public import PaperLib.Combinatorics.Young.SkewReflection
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Young.HookLength.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Diagram

/-!
# Jacobi–Trudi–Aitken Formula, Column-Drop Reduction, and Linear Extensions

Establishes the Jacobi–Trudi–Aitken determinantal formula for `YoungDiagram.skewStandardCount`,
column-drop invariance (`YoungDiagram.dropCols`), and canonical linear-extension bijections for
`TauCeti.SkewStandardYoungTableau` and `TauCeti.StandardYoungTableau` under standard Lean axioms.

## References

* Albin Jaldevik, Jan Snellman, *Poset probability in two-row partition posets*,
  arXiv:2501.11073 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace YoungDiagram

open scoped BigOperators Nat
open PaperLib.YoungDiagram

/-! ### 1. Jacobi–Trudi–Aitken determinantal formula -/

section AitkenDeterminant

/-- Reciprocal-factorial entry `(m.toNat)!⁻¹` in `ℚ` for `m ≥ 0`, and `0` for `m < 0`. -/
def aitkenEntry (m : ℤ) : ℚ := if m < 0 then 0 else ((m.toNat)! : ℚ)⁻¹

/-- Unfolding equation for `YoungDiagram.aitkenEntry`. -/
theorem aitkenEntry_def (m : ℤ) :
    aitkenEntry m = if m < 0 then 0 else ((m.toNat)! : ℚ)⁻¹ := by unfold aitkenEntry; rfl

/-- `YoungDiagram.aitkenEntry` vanishes on negative integers. -/
@[simp]
theorem aitkenEntry_of_neg {m : ℤ} (hm : m < 0) : aitkenEntry m = 0 := by
  unfold aitkenEntry; exact ite_eq_left_iff.mpr fun h ↦ (h hm).elim

/-- Evaluation of `YoungDiagram.aitkenEntry` on nonnegative integers. -/
theorem aitkenEntry_of_nonneg {m : ℤ} (hm : 0 ≤ m) : aitkenEntry m = ((m.toNat)! : ℚ)⁻¹ := by
  unfold aitkenEntry; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hm h).elim

/-- Evaluation of `YoungDiagram.aitkenEntry` on natural numbers cast to `ℤ`. -/
@[simp]
theorem aitkenEntry_natCast (n : ℕ) : aitkenEntry (n : ℤ) = ((n ! : ℕ) : ℚ)⁻¹ := by
  rw [aitkenEntry_of_nonneg (Int.natCast_nonneg n), Int.toNat_natCast]

/-- `YoungDiagram.aitkenEntry 0 = 1`. -/
@[simp]
theorem aitkenEntry_zero : aitkenEntry 0 = 1 := by simpa using aitkenEntry_natCast 0

/-- The `n × n` Aitken matrix of `lam / μ`, with `(i, j)` entry
`aitkenEntry (lam.rowLen i - μ.rowLen j - i + j)`. -/
def aitkenMatrix (μ lam : YoungDiagram) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ aitkenEntry ((lam.rowLen i : ℤ) - (μ.rowLen j : ℤ) - i + j)

/-- Entrywise evaluation of `YoungDiagram.aitkenMatrix`. -/
@[simp]
theorem aitkenMatrix_apply (μ lam : YoungDiagram) (n : ℕ) (i j : Fin n) :
    μ.aitkenMatrix lam n i j = aitkenEntry ((lam.rowLen i : ℤ) - (μ.rowLen j : ℤ) - i + j) := by
  unfold aitkenMatrix; rfl

private theorem sum_rowLen_sub_shiftedImage {μ lam : YoungDiagram} (h : μ ≤ lam) {n : ℕ}
    (hn : lam.colLen 0 ≤ n) (w : Equiv.Perm (Fin n))
    (hle : ∀ i : Fin n, shiftedImage n w μ i ≤ rowLenInt n lam i) :
    ∑ i : Fin n, (rowLenInt n lam i - shiftedImage n w μ i).toNat = lam.card - μ.card := by
  have hμn : μ.colLen 0 ≤ n := (colLen_le_of_le h 0).trans hn
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, Nat.cast_sub (Finset.card_le_card (cells_subset_iff.mpr h))]
  have hterm : ∑ i : Fin n, ((rowLenInt n lam i - shiftedImage n w μ i).toNat : ℤ) =
      (∑ i : Fin n, (lam.rowLen i : ℤ)) - (∑ i : Fin n, (μ.rowLen (w i) : ℤ)) -
        (∑ i : Fin n, (i : ℤ)) + (∑ i : Fin n, (w i : ℤ)) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hle i)), rowLenInt_def, shiftedImage_def]; ring
  have hw1 := Equiv.sum_comp w (fun i : Fin n ↦ (μ.rowLen i : ℤ))
  have hw2 := Equiv.sum_comp w (fun i : Fin n ↦ (i : ℤ))
  have hlam_sum : ∑ i : Fin n, (lam.rowLen i : ℤ) = (lam.card : ℤ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range, ← card_eq_sum_range_rowLen lam hn]
  have hμ_sum : ∑ i : Fin n, (μ.rowLen i : ℤ) = (μ.card : ℤ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range, ← card_eq_sum_range_rowLen μ hμn]
  change (∑ i : Fin n, ((rowLenInt n lam i - shiftedImage n w μ i).toNat : ℤ)) =
    (lam.card : ℤ) - (μ.card : ℤ)
  omega

private theorem factorial_mul_prod_aitkenEntry_eq_walkCount
    {μ lam : YoungDiagram} (h : μ ≤ lam) {n : ℕ} (hn : lam.colLen 0 ≤ n)
    (w : Equiv.Perm (Fin n)) :
    ((lam.card - μ.card)! : ℚ) * (∏ i : Fin n, μ.aitkenMatrix lam n i (w i)) =
      (walkCount n (shiftedImage n w μ) (rowLenInt n lam) : ℚ) := by
  have hdiff : ∀ i : Fin n, μ.aitkenMatrix lam n i (w i) =
      aitkenEntry (rowLenInt n lam i - shiftedImage n w μ i) := fun i ↦ by
    rw [aitkenMatrix_apply, rowLenInt_def, shiftedImage_def]; congr 1; ring
  simp_rw [hdiff]
  by_cases hle : ∀ i : Fin n, shiftedImage n w μ i ≤ rowLenInt n lam i
  · have hpos : ∏ i : Fin n, aitkenEntry (rowLenInt n lam i - shiftedImage n w μ i) =
        (∏ i : Fin n, (((rowLenInt n lam i - shiftedImage n w μ i).toNat)! : ℚ))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ aitkenEntry_of_nonneg (sub_nonneg.mpr (hle i))
    have hP_ne : (∏ i : Fin n, (((rowLenInt n lam i - shiftedImage n w μ i).toNat)! : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnat := prod_factorial_mul_walkCount hle
    rw [sum_rowLen_sub_shiftedImage h hn w hle] at hnat
    have hrat : (∏ i : Fin n, (((rowLenInt n lam i - shiftedImage n w μ i).toNat)! : ℚ)) *
        (walkCount n (shiftedImage n w μ) (rowLenInt n lam) : ℚ) =
        ((lam.card - μ.card)! : ℚ) := by exact_mod_cast hnat
    rw [hpos, ← hrat, mul_comm (∏ i : Fin n, _) _, mul_inv_cancel_right₀ hP_ne]
  · push Not at hle; obtain ⟨i₀, hi₀⟩ := hle
    have hprod0 : ∏ i : Fin n, aitkenEntry (rowLenInt n lam i - shiftedImage n w μ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (aitkenEntry_of_neg (sub_neg.mpr hi₀))
    rw [hprod0, mul_zero, walkCount_eq_zero_of_lt ⟨i₀, hi₀⟩, Nat.cast_zero]

private theorem det_aitkenMatrix_eq (μ lam : YoungDiagram) (n : ℕ) :
    (μ.aitkenMatrix lam n).det =
      ∑ w : Equiv.Perm (Fin n),
        (Equiv.Perm.sign w : ℚ) * ∏ i : Fin n, μ.aitkenMatrix lam n i (w i) := by
  rw [Matrix.det_apply]
  refine (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))).symm _ _ fun w ↦ ?_).symm
  simp only [Equiv.inv_symm, Equiv.inv_apply, Equiv.Perm.sign_inv]
  exact congrArg _ (Fintype.prod_equiv w (fun j ↦ μ.aitkenMatrix lam n j (w j))
    (fun i ↦ μ.aitkenMatrix lam n (w⁻¹ i) i) fun j ↦ by simp)

/-- **Jacobi–Trudi–Aitken determinantal formula** over `ℚ`: for `μ ≤ lam` and
`lam.colLen 0 ≤ n`, `(μ.skewStandardCount lam : ℚ) =
  (lam.card - μ.card)! * det (aitkenMatrix μ lam n)`. -/
theorem skewStandardCount_eq_aitken {μ lam : YoungDiagram} (h : μ ≤ lam) {n : ℕ}
    (hn : lam.colLen 0 ≤ n) :
    (μ.skewStandardCount lam : ℚ) =
      ((lam.card - μ.card)! : ℚ) * (μ.aitkenMatrix lam n).det := by
  have hgz := congrArg (Int.cast : ℤ → ℚ) (skewStandardCount_eq_gesselZeilbergerSum h hn)
  rw [gesselZeilbergerSum_def] at hgz; push_cast at hgz
  rw [hgz, det_aitkenMatrix_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← mul_assoc, mul_comm ((lam.card - μ.card)! : ℚ) (Equiv.Perm.sign w : ℚ), mul_assoc,
    factorial_mul_prod_aitkenEntry_eq_walkCount h hn w]

/-- Characteristic-zero field cast version of `YoungDiagram.skewStandardCount_eq_aitken`. -/
theorem skewStandardCount_eq_aitken_cast {K : Type*} [Field K] [CharZero K]
    {μ lam : YoungDiagram} (h : μ ≤ lam) {n : ℕ} (hn : lam.colLen 0 ≤ n) :
    (μ.skewStandardCount lam : K) =
      ((lam.card - μ.card)! : K) * ((μ.aitkenMatrix lam n).map (Rat.castHom K)).det := by
  have hq := congrArg (Rat.castHom K) (skewStandardCount_eq_aitken h hn)
  rw [map_mul, map_natCast, map_natCast, RingHom.map_det] at hq; exact hq

end AitkenDeterminant

/-! ### 2. Column-drop reduction -/

section DropCols

private theorem add_right_injOn (k : ℕ) (s : Set (ℕ × ℕ)) :
    Set.InjOn (fun c : ℕ × ℕ ↦ (c.1, c.2 + k)) s :=
  fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)

/-- The Young diagram obtained from `lam` by dropping its first `k` columns: cell `(i, j)`
belongs to `lam.dropCols k` if and only if `(i, j + k) ∈ lam`. -/
noncomputable def dropCols (lam : YoungDiagram) (k : ℕ) : YoungDiagram where
  cells := lam.cells.preimage (fun c : ℕ × ℕ ↦ (c.1, c.2 + k)) (add_right_injOn k _)
  isLowerSet _ _ hba ha := (@Finset.mem_preimage _ _ _ _ (add_right_injOn k _) _).mpr
    ((mem_cells _).mpr (lam.up_left_mem hba.1 (Nat.add_le_add_right hba.2 k)
      ((mem_cells _).mp ((@Finset.mem_preimage _ _ _ _ (add_right_injOn k _) _).mp ha))))

/-- Unfolding equation for the cell finset of `YoungDiagram.dropCols`. -/
theorem dropCols_def (lam : YoungDiagram) (k : ℕ) :
    (lam.dropCols k).cells =
      lam.cells.preimage (fun c : ℕ × ℕ ↦ (c.1, c.2 + k))
        (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)) := by
  unfold dropCols; rfl

/-- Cell membership characterization for `YoungDiagram.dropCols`. -/
@[simp]
theorem mem_dropCols {lam : YoungDiagram} {k : ℕ} {c : ℕ × ℕ} :
    c ∈ lam.dropCols k ↔ (c.1, c.2 + k) ∈ lam := by
  unfold dropCols; exact @Finset.mem_preimage _ _ _ _ (add_right_injOn k _) c

/-- Row lengths of `lam.dropCols k` are decreased by `k` (truncated at `0`). -/
@[simp]
theorem rowLen_dropCols (lam : YoungDiagram) (k i : ℕ) :
    (lam.dropCols k).rowLen i = lam.rowLen i - k := by
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (not_lt.mp fun h ↦ ?_)
  · have hlt : lam.rowLen i - k + k < lam.rowLen i :=
      mem_iff_lt_rowLen.mp (mem_dropCols.mp (mem_iff_lt_rowLen.mpr h))
    omega
  · exact (lt_irrefl _ (mem_iff_lt_rowLen.mp
      (mem_dropCols.mpr (mem_iff_lt_rowLen.mpr (Nat.lt_sub_iff_add_lt.mp h))))).elim

/-- Column lengths of `lam.dropCols k` are shifted by `k`. -/
@[simp]
theorem colLen_dropCols (lam : YoungDiagram) (k j : ℕ) :
    (lam.dropCols k).colLen j = lam.colLen (j + k) := by
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (not_lt.mp fun h ↦ ?_)
  · exact (lt_irrefl _ (mem_iff_lt_colLen.mp (mem_dropCols.mp (mem_iff_lt_colLen.mpr h)))).elim
  · exact (lt_irrefl _ (mem_iff_lt_colLen.mp (mem_dropCols.mpr (mem_iff_lt_colLen.mpr h)))).elim

/-- `YoungDiagram.dropCols k` is monotone in the Young diagram. -/
theorem dropCols_mono (k : ℕ) : Monotone (fun lam : YoungDiagram ↦ lam.dropCols k) :=
  fun _ _ h _ hc ↦ mem_dropCols.mpr (h (mem_dropCols.mp hc))

/-- Dropping `0` columns leaves a Young diagram unchanged. -/
@[simp]
theorem dropCols_zero (lam : YoungDiagram) : lam.dropCols 0 = lam := by ext _; simp

/-- Dropping `k` columns preserves hook lengths on shifted cells. -/
theorem hookLength_dropCols (lam : YoungDiagram) (k : ℕ) (c : ℕ × ℕ) :
    (lam.dropCols k).hookLength c = lam.hookLength (c.1, c.2 + k) := by
  rw [hookLength_def, hookLength_def, armLength_def, armLength_def, legLength_def, legLength_def,
    rowLen_dropCols, colLen_dropCols]
  dsimp only; omega

private theorem dropCols_sdiff_mem {μ lam : YoungDiagram} {k : ℕ}
    (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i) {c : ℕ × ℕ} (hc : c ∈ lam.cells \ μ.cells) :
    k ≤ c.2 ∧ (c.1, c.2 - k) ∈ (lam.dropCols k).cells \ (μ.dropCols k).cells := by
  have hlam : c ∈ lam := (mem_cells _).mp (Finset.mem_sdiff.mp hc).1
  have hnotμ : c ∉ μ := fun hm ↦ (Finset.mem_sdiff.mp hc).2 ((mem_cells _).mpr hm)
  have hkj : k ≤ c.2 := le_trans (hk c.1 (lt_colLen_zero_of_mem hlam))
    (not_lt.mp fun hlt ↦ hnotμ (mem_iff_lt_rowLen.mpr hlt))
  refine ⟨hkj, Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr ?_, fun hm ↦ hnotμ ?_⟩⟩
  · rw [mem_dropCols, Nat.sub_add_cancel hkj]; exact hlam
  · have hm' := mem_dropCols.mp ((mem_cells _).mp hm); rwa [Nat.sub_add_cancel hkj] at hm'

private theorem dropCols_add_mem {μ lam : YoungDiagram} {k : ℕ}
    {c : ℕ × ℕ} (hc : c ∈ (lam.dropCols k).cells \ (μ.dropCols k).cells) :
    (c.1, c.2 + k) ∈ lam.cells \ μ.cells :=
  Finset.mem_sdiff.mpr
    ⟨(mem_cells _).mpr (mem_dropCols.mp ((mem_cells _).mp (Finset.mem_sdiff.mp hc).1)),
     fun hm ↦ (Finset.mem_sdiff.mp hc).2
       ((mem_cells _).mpr (mem_dropCols.mpr ((mem_cells _).mpr hm)))⟩

private noncomputable def skewCellsDropColsEquiv {μ lam : YoungDiagram} {k : ℕ}
    (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i) :
    ↥(lam.cells \ μ.cells) ≃ ↥((lam.dropCols k).cells \ (μ.dropCols k).cells) where
  toFun c := ⟨(c.val.1, c.val.2 - k), (dropCols_sdiff_mem hk c.property).2⟩
  invFun c := ⟨(c.val.1, c.val.2 + k), dropCols_add_mem c.property⟩
  left_inv c := Subtype.ext (Prod.ext rfl (Nat.sub_add_cancel (dropCols_sdiff_mem hk c.property).1))
  right_inv _ := Subtype.ext (Prod.ext rfl (Nat.add_sub_cancel _ _))

private theorem card_sdiff_dropCols {μ lam : YoungDiagram} (h : μ ≤ lam) {k : ℕ}
    (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i) :
    (lam.dropCols k).card - (μ.dropCols k).card = lam.card - μ.card := by
  rw [← Finset.card_sdiff_of_subset (cells_subset_iff.mpr (dropCols_mono k h)),
    ← Finset.card_sdiff_of_subset (cells_subset_iff.mpr h), ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (skewCellsDropColsEquiv hk)).symm

/-- Explicit bijection between standard skew Young tableaux of shape `lam / μ` and those of
`(lam.dropCols k) / (μ.dropCols k)` when every nonempty row of `lam` has `≥ k` cells in `μ`. -/
noncomputable def skewStandardYoungTableauDropColsEquiv {μ lam : YoungDiagram} (h : μ ≤ lam)
    {k : ℕ} (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i) :
    TauCeti.SkewStandardYoungTableau μ lam ≃
      TauCeti.SkewStandardYoungTableau (μ.dropCols k) (lam.dropCols k) where
  toFun T :=
    { le := dropCols_mono k h
      labeling := (skewCellsDropColsEquiv hk).symm.trans
        (T.labeling.trans (finCongr (card_sdiff_dropCols h hk).symm))
      row_strict' := fun a b hi hj ↦ T.row_strict ((skewCellsDropColsEquiv hk).symm a)
        ((skewCellsDropColsEquiv hk).symm b) hi (Nat.add_lt_add_right hj k)
      col_strict' := fun a b hj hi ↦ T.col_strict ((skewCellsDropColsEquiv hk).symm a)
        ((skewCellsDropColsEquiv hk).symm b) (congrArg (· + k) hj) hi }
  invFun T :=
    { le := h
      labeling := (skewCellsDropColsEquiv hk).trans
        (T.labeling.trans (finCongr (card_sdiff_dropCols h hk)))
      row_strict' := fun a b hi hj ↦ by
        have hka := (dropCols_sdiff_mem hk a.property).1
        exact T.row_strict (skewCellsDropColsEquiv hk a) (skewCellsDropColsEquiv hk b) hi
          (by change a.val.2 - k < b.val.2 - k; omega)
      col_strict' := fun a b hj hi ↦ T.col_strict (skewCellsDropColsEquiv hk a)
        (skewCellsDropColsEquiv hk b) (congrArg (· - k) hj) hi }
  left_inv T := TauCeti.SkewStandardYoungTableau.ext fun c ↦ Fin.ext <|
    congrArg (fun x ↦ (T.labeling x).val) (Equiv.symm_apply_apply _ c)
  right_inv T := TauCeti.SkewStandardYoungTableau.ext fun c ↦ Fin.ext <|
    congrArg (fun x ↦ (T.labeling x).val) (Equiv.apply_symm_apply _ c)

/-- Value formula for `YoungDiagram.skewStandardYoungTableauDropColsEquiv`. -/
@[simp]
theorem skewStandardYoungTableauDropColsEquiv_apply_val {μ lam : YoungDiagram} (h : μ ≤ lam)
    {k : ℕ} (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i)
    (T : TauCeti.SkewStandardYoungTableau μ lam)
    (c : ↥((lam.dropCols k).cells \ (μ.dropCols k).cells)) :
    (skewStandardYoungTableauDropColsEquiv h hk T c).val =
      (T ⟨(c.val.1, c.val.2 + k), Finset.mem_sdiff.mpr
        ⟨(mem_cells _).mpr (mem_dropCols.mp ((mem_cells _).mp (Finset.mem_sdiff.mp c.property).1)),
         fun hm ↦ (Finset.mem_sdiff.mp c.property).2
           ((mem_cells _).mpr (mem_dropCols.mpr ((mem_cells _).mpr hm)))⟩⟩).val := by
  unfold skewStandardYoungTableauDropColsEquiv; rfl

/-- Value formula for the inverse of `YoungDiagram.skewStandardYoungTableauDropColsEquiv`. -/
@[simp]
theorem skewStandardYoungTableauDropColsEquiv_symm_apply_val {μ lam : YoungDiagram} (h : μ ≤ lam)
    {k : ℕ} (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i)
    (T : TauCeti.SkewStandardYoungTableau (μ.dropCols k) (lam.dropCols k))
    (c : ↥(lam.cells \ μ.cells)) :
    ((skewStandardYoungTableauDropColsEquiv h hk).symm T c).val =
      (T ⟨(c.val.1, c.val.2 - k), by
        have hlam : c.val ∈ lam := (mem_cells _).mp (Finset.mem_sdiff.mp c.property).1
        have hnotμ : c.val ∉ μ := fun hm ↦ (Finset.mem_sdiff.mp c.property).2 ((mem_cells _).mpr hm)
        have hkj : k ≤ c.val.2 := le_trans (hk c.val.1 (lt_colLen_zero_of_mem hlam))
          (not_lt.mp fun hlt ↦ hnotμ (mem_iff_lt_rowLen.mpr hlt))
        refine Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr ?_, fun hm ↦ hnotμ ?_⟩
        · rw [mem_dropCols, Nat.sub_add_cancel hkj]; exact hlam
        · have hm' := mem_dropCols.mp ((mem_cells _).mp hm)
          rwa [Nat.sub_add_cancel hkj] at hm'⟩).val := by
  unfold skewStandardYoungTableauDropColsEquiv; rfl

/-- Column-drop invariance of `YoungDiagram.skewStandardCount`. -/
theorem skewStandardCount_dropCols {μ lam : YoungDiagram} (h : μ ≤ lam) {k : ℕ}
    (hk : ∀ i < lam.colLen 0, k ≤ μ.rowLen i) :
    (μ.dropCols k).skewStandardCount (lam.dropCols k) = μ.skewStandardCount lam := by
  rw [skewStandardCount_def, skewStandardCount_def]
  exact (Fintype.card_congr (skewStandardYoungTableauDropColsEquiv h hk)).symm

end DropCols

/-! ### 3. Linear-extension bridge -/

section LinearExtensionBridge

private theorem strictMono_of_row_col_strict {P : Type*} [PartialOrder P] {N : ℕ}
    (coord : P → ℕ × ℕ) (hinj : Function.Injective coord)
    (hle : ∀ a b : P, a ≤ b ↔ coord a ≤ coord b)
    (mid : ∀ a b : P, a < b → ∃ m : P, coord m = ((coord a).1, (coord b).2))
    (f : P → Fin N)
    (hrow : ∀ a b : P, (coord a).1 = (coord b).1 → (coord a).2 < (coord b).2 → f a < f b)
    (hcol : ∀ a b : P, (coord a).2 = (coord b).2 → (coord a).1 < (coord b).1 → f a < f b) :
    StrictMono f := by
  intro a b hab
  obtain ⟨m, hm⟩ := mid a b hab
  have habc := (hle a b).mp hab.le
  have h2 : f m ≤ f b := by
    rcases eq_or_lt_of_le habc.1 with hr | hr
    · have hmb : m = b := hinj (Prod.ext (hm ▸ hr) (hm ▸ rfl)); rw [hmb]
    · exact (hcol m b (hm ▸ rfl) (hm ▸ hr)).le
  rcases eq_or_lt_of_le habc.2 with hc | hc
  · have hr : (coord a).1 < (coord b).1 :=
      by_contra fun hge ↦ hab.ne (hinj (Prod.ext (le_antisymm habc.1 (not_lt.mp hge)) hc))
    have ham : a = m := hinj (Prod.ext (hm ▸ rfl) (hm ▸ hc)); rw [ham]
    exact hcol m b (hm ▸ rfl) (hm ▸ hr)
  · exact lt_of_lt_of_le (hrow a m (hm ▸ rfl) (hm ▸ hc)) h2

/-- Canonical equivalence between `TauCeti.SkewStandardYoungTableau μ lam` and
`PaperLib.YoungDiagram.SkewSYT μ lam` when `μ ≤ lam`. -/
def skewStandardYoungTableauEquivSkewSYT {μ lam : YoungDiagram} (h : μ ≤ lam) :
    TauCeti.SkewStandardYoungTableau μ lam ≃ PaperLib.YoungDiagram.SkewSYT μ lam where
  toFun T :=
    { toEquiv := T.labeling.trans (finCongr (card_skewCell_eq_sub h).symm)
      strictMono := strictMono_of_row_col_strict Subtype.val Subtype.val_injective
        (fun _ _ ↦ Iff.rfl)
        (fun a b hab ↦ ⟨⟨(a.val.1, b.val.2), Finset.mem_sdiff.mpr
          ⟨lam.up_left_mem hab.1.1 le_rfl (Finset.mem_sdiff.mp b.property).1,
           fun hm ↦ (Finset.mem_sdiff.mp a.property).2 (μ.up_left_mem le_rfl hab.1.2 hm)⟩⟩, rfl⟩)
        _ T.row_strict T.col_strict }
  invFun S :=
    { le := h
      labeling := S.toEquiv.trans (finCongr (card_skewCell_eq_sub h))
      row_strict' := fun _ _ hi hj ↦ S.strictMono (lt_of_le_of_ne ⟨hi.le, hj.le⟩
        fun heq ↦ hj.ne (congrArg (fun x : SkewCell μ lam ↦ x.val.2) heq))
      col_strict' := fun _ _ hj hi ↦ S.strictMono (lt_of_le_of_ne ⟨hi.le, hj.le⟩
        fun heq ↦ hi.ne (congrArg (fun x : SkewCell μ lam ↦ x.val.1) heq)) }
  left_inv _ := TauCeti.SkewStandardYoungTableau.ext fun _ ↦ Fin.ext rfl
  right_inv _ := SkewSYT.ext (Equiv.ext fun _ ↦ Fin.ext rfl)

/-- Value formula for `YoungDiagram.skewStandardYoungTableauEquivSkewSYT`. -/
@[simp]
theorem skewStandardYoungTableauEquivSkewSYT_apply_val {μ lam : YoungDiagram} (h : μ ≤ lam)
    (T : TauCeti.SkewStandardYoungTableau μ lam) (c : SkewCell μ lam) :
    ((skewStandardYoungTableauEquivSkewSYT h T).toEquiv c).val = (T c).val := by
  unfold skewStandardYoungTableauEquivSkewSYT; rfl

/-- For `μ ≤ lam`, `μ.skewStandardCount lam` equals
`Order.linearExtensionCount (SkewCell μ lam)`. -/
theorem skewStandardCount_eq_linearExtensionCount_skewCell
    {μ lam : YoungDiagram} (h : μ ≤ lam) :
    μ.skewStandardCount lam = Order.linearExtensionCount (SkewCell μ lam) := by
  rw [skewStandardCount_def, ← card_skewSYT_eq_linearExtensionCount]
  exact Fintype.card_congr (skewStandardYoungTableauEquivSkewSYT h)

/-- Canonical equivalence between `TauCeti.StandardYoungTableau lam` and linear extensions of
the cell poset `lam.cells`. -/
def standardYoungTableauEquivLinearExtension (lam : YoungDiagram) :
    TauCeti.StandardYoungTableau lam ≃
      {e : Fin (Fintype.card ↥lam.cells) ≃ ↥lam.cells // e.IsLinearExtension} where
  toFun T :=
    ⟨(T.toTableau.trans (finCongr (Fintype.card_coe lam.cells).symm)).symm,
      Equiv.isLinearExtension_iff_strictMono_symm.mpr
        (strictMono_of_row_col_strict Subtype.val Subtype.val_injective (fun _ _ ↦ Iff.rfl)
          (fun a b hab ↦ ⟨⟨(a.val.1, b.val.2), lam.up_left_mem hab.1.1 le_rfl b.property⟩, rfl⟩)
          (fun c ↦ (T.toTableau.trans (finCongr (Fintype.card_coe lam.cells).symm)) c)
          (fun a b hi hj ↦ (Subtype.ext (Prod.ext hi rfl) :
            a = ⟨(b.val.1, a.val.2), lam.up_left_mem le_rfl hj.le b.property⟩) ▸
              T.row_strict hj b.property)
          (fun a b hj hi ↦ (Subtype.ext (Prod.ext rfl hj) :
            a = ⟨(a.val.1, b.val.2), lam.up_left_mem hi.le le_rfl b.property⟩) ▸
              T.col_strict hi b.property))⟩
  invFun e :=
    { toTableau := e.val.symm.trans (finCongr (Fintype.card_coe lam.cells))
      row_strict' := fun {_ _ _} hj _ ↦
        (Equiv.isLinearExtension_iff_strictMono_symm.mp e.property) (lt_of_le_of_ne ⟨le_rfl, hj.le⟩
          fun heq ↦ hj.ne (congrArg (fun x : ↥lam.cells ↦ x.val.2) heq))
      col_strict' := fun {_ _ _} hi _ ↦
        (Equiv.isLinearExtension_iff_strictMono_symm.mp e.property) (lt_of_le_of_ne ⟨hi.le, le_rfl⟩
          fun heq ↦ hi.ne (congrArg (fun x : ↥lam.cells ↦ x.val.1) heq)) }
  left_inv _ := TauCeti.StandardYoungTableau.ext fun _ ↦ Fin.ext rfl
  right_inv e := Subtype.ext (Equiv.ext fun _ ↦ congrArg e.val (Fin.ext rfl))

/-- Value formula for the inverse of `YoungDiagram.standardYoungTableauEquivLinearExtension`. -/
@[simp]
theorem standardYoungTableauEquivLinearExtension_apply_symm (lam : YoungDiagram)
    (T : TauCeti.StandardYoungTableau lam) (c : ↥lam.cells) :
    (standardYoungTableauEquivLinearExtension lam T).val.symm c =
      finCongr (Fintype.card_coe lam.cells).symm (T c) := by
  unfold standardYoungTableauEquivLinearExtension; rfl

/-- The number of linear extensions of `lam.cells` equals `TauCeti.standardCount lam`. -/
theorem linearExtensionCount_cell_eq_standardCount (lam : YoungDiagram) :
    Order.linearExtensionCount ↥lam.cells = TauCeti.standardCount lam := by
  classical
  have _ : Fintype {e : Fin (Fintype.card ↥lam.cells) ≃ ↥lam.cells // e.IsLinearExtension} :=
    Fintype.ofFinite _
  rw [Order.linearExtensionCount_eq_card, TauCeti.standardCount_def]
  exact Fintype.card_congr (standardYoungTableauEquivLinearExtension lam).symm

end LinearExtensionBridge

/-! ### 4. Concrete witness -/

section Witness

private theorem le_ofRowLens {w₁ w₂ : List ℕ} {hw₁ : w₁.SortedGE} {hw₂ : w₂.SortedGE}
    (hlen : w₁.length ≤ w₂.length)
    (hrows : ∀ i : Fin w₁.length, w₁[i.val] ≤ w₂[i.val]'(lt_of_lt_of_le i.isLt hlen)) :
    ofRowLens w₁ hw₁ ≤ ofRowLens w₂ hw₂ := fun ⟨_, _⟩ hij ↦
  mem_ofRowLens.mpr ⟨lt_of_lt_of_le (mem_ofRowLens.mp hij).1 hlen,
    lt_of_lt_of_le (mem_ofRowLens.mp hij).2 (hrows ⟨_, (mem_ofRowLens.mp hij).1⟩)⟩

private theorem colLen_zero_ofRowLens_le (w : List ℕ) (hw : w.SortedGE) :
    (ofRowLens w hw).colLen 0 ≤ w.length := by
  by_contra hc; exact lt_irrefl _ (mem_ofRowLens.mp (mem_iff_lt_colLen.mpr (Nat.not_le.mp hc))).1

private theorem rowLen_ofRowLens_eq (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (ofRowLens w hw).rowLen i = w.getD i 0 := by
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (not_lt.mp fun h ↦ ?_)
  · rcases mem_ofRowLens.mp (mem_iff_lt_rowLen.mpr h) with ⟨hi, hj⟩
    rw [List.getD_eq_getElem w 0 hi] at hj; exact (lt_irrefl _ hj).elim
  · have hi : i < w.length := by_contra fun hni ↦ by
      rw [List.getD_eq_default w 0 (not_lt.mp hni)] at h; exact Nat.not_lt_zero _ h
    rw [List.getD_eq_getElem w 0 hi] at h
    exact (lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_ofRowLens.mpr ⟨hi, h⟩))).elim

/-- Concrete column-drop witness: dropping the first column reduces `(4, 3, 2) / (2, 1, 1)` to
`(3, 2, 1) / (1)`, both having `16` standard skew Young tableaux. -/
theorem skewStandardCount_dropCols_witness :
    (ofRowLens [2, 1, 1] (by decide)).skewStandardCount (ofRowLens [4, 3, 2] (by decide)) = 16 ∧
      (ofRowLens [1] (by decide)).skewStandardCount (ofRowLens [3, 2, 1] (by decide)) = 16 := by
  let μ : YoungDiagram := ofRowLens [2, 1, 1] (by decide)
  let lam : YoungDiagram := ofRowLens [4, 3, 2] (by decide)
  let μ' : YoungDiagram := ofRowLens [1] (by decide)
  let lam' : YoungDiagram := ofRowLens [3, 2, 1] (by decide)
  have hle' : μ' ≤ lam' := le_ofRowLens (by decide) (by decide)
  have hn' : lam'.colLen 0 ≤ 3 := colLen_zero_ofRowLens_le [3, 2, 1] (by decide)
  have hr' : lam'.rowLen 0 = 3 ∧ lam'.rowLen 1 = 2 ∧ lam'.rowLen 2 = 1 ∧
      μ'.rowLen 0 = 1 ∧ μ'.rowLen 1 = 0 ∧ μ'.rowLen 2 = 0 :=
    ⟨rowLen_ofRowLens_eq _ _ 0, rowLen_ofRowLens_eq _ _ 1, rowLen_ofRowLens_eq _ _ 2,
     rowLen_ofRowLens_eq _ _ 0, rowLen_ofRowLens_eq _ _ 1, rowLen_ofRowLens_eq _ _ 2⟩
  have hlam'c : lam'.card = 6 := by
    rw [card_eq_sum_range_rowLen lam' hn', Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hr'.1, hr'.2.1, hr'.2.2.1]
  have hμ'c : μ'.card = 1 := by
    rw [card_eq_sum_range_rowLen μ'
      ((colLen_zero_ofRowLens_le [1] (by decide)).trans (by decide : [1].length ≤ 1)),
      Finset.sum_range_one, hr'.2.2.2.1]
  have haitken : (μ'.skewStandardCount lam' : ℚ) = 16 := by
    rw [skewStandardCount_eq_aitken hle' hn', Matrix.det_fin_three]
    simp only [aitkenMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hr'.1,
      hr'.2.1, hr'.2.2.1, hr'.2.2.2.1, hr'.2.2.2.2.1, hr'.2.2.2.2.2, hlam'c, hμ'c, aitkenEntry_def]
    norm_num
  have hdrop_μ : μ.dropCols 1 = μ' := by
    ext ⟨i, j⟩; rw [mem_cells, mem_cells, mem_dropCols, mem_ofRowLens, mem_ofRowLens]
    rcases i with _ | _ | _ | n <;> simp
  have hdrop_lam : lam.dropCols 1 = lam' := by
    ext ⟨i, j⟩; rw [mem_cells, mem_cells, mem_dropCols, mem_ofRowLens, mem_ofRowLens]
    rcases i with _ | _ | _ | n <;> simp <;> omega
  have hk : ∀ i < lam.colLen 0, 1 ≤ μ.rowLen i := fun i hi ↦ by
    have hi3 : i < 3 := by
      simpa using lt_of_lt_of_le hi (colLen_zero_ofRowLens_le [4, 3, 2] (by decide))
    rw [rowLen_ofRowLens_eq]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have hcount' : μ'.skewStandardCount lam' = 16 := by exact_mod_cast haitken
  have hdrop := skewStandardCount_dropCols (le_ofRowLens (by decide) (by decide)) hk
  rw [hdrop_μ, hdrop_lam, hcount'] at hdrop; exact ⟨hdrop.symm, hcount'⟩

end Witness

end YoungDiagram
