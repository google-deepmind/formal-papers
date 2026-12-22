module

public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Young.HookLength.Erase
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Fun
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path
import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Rim-Hook Weight Estimates and Skew-Tableau Bounds for Roichman's Theorem

This module develops the combinatorial Young-diagram and skew-tableau estimates used in the
unconditional proof of Roichman's (1996) symmetric-group character ratio bound
(`TauCeti.roichman_spechtChar_bound`):

1. **Iterated rim-hook weight** `PaperLib.Roichman.rimHookWeight` and its Murnaghan–Nakayama upper
   bound on `|TauCeti.spechtChar μ σ|`.
2. **Skew-SYT branching identity** and lower bounds on `Fintype.card (SkewStandardYoungTableau)`
   for bent rim hooks (`≥ 2`) and corner-split rim hooks (`≥ (|A₁| + |A₂|).choose |A₁|`).

## Main declarations

- `PaperLib.Roichman.rimHookRemovals`, `PaperLib.Roichman.rimHookWeight`.
- `PaperLib.Roichman.isRimHook_transpose_iff`, `PaperLib.Roichman.rimHookWeight_transpose`.
- `PaperLib.Roichman.abs_spechtChar_le_rimHookWeight`.
- `PaperLib.Roichman.standardCount_eq_sum_skewSYT_mul`,
  `PaperLib.Roichman.rimHookWeight_le_standardCount`.
- `PaperLib.Roichman.choose_le_card_skewSYT_of_split`,
  `PaperLib.Roichman.two_le_card_skewSYT_of_bent`.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open YoungDiagram

/-! ### 1. Iterated Rim-Hook Weight and Murnaghan–Nakayama Upper Bound -/

/-- The finite set of sub-diagrams `ν ≤ μ` such that `μ / ν` is a rim hook of size `r`. -/
noncomputable def rimHookRemovals (μ : YoungDiagram) (r : ℕ) : Finset YoungDiagram :=
  @Finset.filter _ (fun ν => μ.IsRimHook ν ∧ μ.card = ν.card + r) (Classical.decPred _)
    ((Finset.univ : Finset (μ.card - r).Partition).map ⟨ofPartition, ofPartition_injective⟩)

/-- Membership characterization for `PaperLib.Roichman.rimHookRemovals`. -/
theorem mem_rimHookRemovals {μ ν : YoungDiagram} {r : ℕ} :
    ν ∈ rimHookRemovals μ r ↔ μ.IsRimHook ν ∧ μ.card = ν.card + r := by
  classical
  simp only [rimHookRemovals, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and, and_iff_right_iff_imp]
  rintro ⟨_, hcard⟩
  refine ⟨ν.toPartition (by omega : ν.card = μ.card - r), ?_⟩
  exact ofPartition_toPartition _

/-- The **iterated rim-hook weight** $W(\mu; [r_1, \dots, r_m])$, summing $f^{\nu}$ over all
sequences of rim-hook removals of sizes $r_1, \dots, r_m$ from $\mu$. -/
noncomputable def rimHookWeight (μ : YoungDiagram) : List ℕ → ℕ
  | [] => TauCeti.standardCount μ
  | r :: rs => ∑ ν ∈ rimHookRemovals μ r, rimHookWeight ν rs

/-- Unfolding formula for `PaperLib.Roichman.rimHookWeight` on `[]`. -/
@[simp]
theorem rimHookWeight_nil (μ : YoungDiagram) :
    rimHookWeight μ [] = TauCeti.standardCount μ := by
  unfold rimHookWeight; rfl

/-- Unfolding formula for `PaperLib.Roichman.rimHookWeight` on `r :: rs`. -/
theorem rimHookWeight_cons (μ : YoungDiagram) (r : ℕ) (rs : List ℕ) :
    rimHookWeight μ (r :: rs) = ∑ ν ∈ rimHookRemovals μ r, rimHookWeight ν rs := by
  rw [rimHookWeight]

/-- Helper: if `μᵀ / νᵀ` is a rim hook, then `μ / ν` is a rim hook. -/
private theorem isRimHook_of_transpose {μ ν : YoungDiagram}
    (h : μ.transpose.IsRimHook ν.transpose) : μ.IsRimHook ν := by
  have hle : ν ≤ μ := by
    intro c hc
    have hc' : c.swap ∈ ν.transpose := by simpa [mem_transpose] using hc
    simpa [mem_transpose] using h.le hc'
  have hne : ν ≠ μ := fun heq => h.ne (by rw [heq])
  refine isRimHook_of_forall hle hne ?_ ?_ ?_
  · rw [Set.ordConnected_iff]
    intro i₁ hi₁ i₂ hi₂ _ i ⟨hi1, hi2⟩
    simp only [Set.mem_ofPred_eq] at hi₁ hi₂ ⊢
    by_contra hnot
    have heq : ν.rowLen i = μ.rowLen i := le_antisymm (rowLen_le_of_le hle i) (by omega)
    have hc2 : (i₂, ν.rowLen i₂) ∈ μ ∧ (i₂, ν.rowLen i₂) ∉ ν :=
      ⟨mem_iff_lt_rowLen.mpr hi₂, fun hm => by have := mem_iff_lt_rowLen.mp hm; omega⟩
    have hc1 : (i₁, ν.rowLen i₁) ∈ μ ∧ (i₁, ν.rowLen i₁) ∉ ν :=
      ⟨mem_iff_lt_rowLen.mpr hi₁, fun hm => by have := mem_iff_lt_rowLen.mp hm; omega⟩
    have hj1 : ν.transpose.rowLen (ν.rowLen i₁) < μ.transpose.rowLen (ν.rowLen i₁) := by
      rw [rowLen_transpose, rowLen_transpose]
      have h1 := mem_iff_lt_colLen.mp hc1.1
      have h2 : ¬ i₁ < ν.colLen (ν.rowLen i₁) := fun hm => hc1.2 (mem_iff_lt_colLen.mpr hm)
      omega
    have hj2 : ν.transpose.rowLen (ν.rowLen i₂) < μ.transpose.rowLen (ν.rowLen i₂) := by
      rw [rowLen_transpose, rowLen_transpose]
      have h1 := mem_iff_lt_colLen.mp hc2.1
      have h2 : ¬ i₂ < ν.colLen (ν.rowLen i₂) := fun hm => hc2.2 (mem_iff_lt_colLen.mpr hm)
      omega
    have hanti1 : μ.rowLen i ≤ μ.rowLen i₁ := μ.rowLen_anti _ _ hi1
    have hanti2 : ν.rowLen i₂ ≤ ν.rowLen i := ν.rowLen_anti _ _ hi2
    rcases lt_or_ge (ν.rowLen i) (ν.rowLen i₁) with hlt | hge
    · have hjmid_t : ν.transpose.rowLen (ν.rowLen i) < μ.transpose.rowLen (ν.rowLen i) :=
        h.ordConnected.out' hj2 hj1 ⟨hanti2, hlt.le⟩
      have hjmid := hjmid_t
      rw [rowLen_transpose, rowLen_transpose] at hjmid
      have hcol_le : μ.colLen (ν.rowLen i) ≤ i := by
        by_contra hgt
        have hm : (i, ν.rowLen i) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
        have := mem_iff_lt_rowLen.mp hm
        omega
      have hj2_lt : ν.rowLen i₂ < ν.rowLen i := by
        have := μ.rowLen_anti i i₂ hi2; omega
      have hjpred : ν.transpose.rowLen (ν.rowLen i - 1) <
          μ.transpose.rowLen (ν.rowLen i - 1) :=
        h.ordConnected.out' hj2 hj1 ⟨by omega, by omega⟩
      have hstep := h.rowLen_succ (ν.rowLen i - 1) hjpred
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ ν.rowLen i)])
      rw [Nat.sub_add_cancel (by omega : 1 ≤ ν.rowLen i), rowLen_transpose,
        rowLen_transpose] at hstep
      have hmem_v : (i, ν.rowLen i - 1) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
      have hvcol := mem_iff_lt_colLen.mp hmem_v
      omega
    · have heq1 : ν.rowLen i₁ = μ.rowLen i := by
        by_contra hne1
        have hm : (i, ν.rowLen i₁) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
        exact hc1.2 (ν.up_left_mem hi1 le_rfl hm)
      have hj2_lt : ν.rowLen i₂ < μ.rowLen i := by
        have := μ.rowLen_anti i i₂ hi2; omega
      have hj1' : ν.transpose.rowLen (μ.rowLen i) < μ.transpose.rowLen (μ.rowLen i) := by
        rwa [← heq1]
      have hjpred : ν.transpose.rowLen (μ.rowLen i - 1) <
          μ.transpose.rowLen (μ.rowLen i - 1) :=
        h.ordConnected.out' hj2 hj1' ⟨by omega, by omega⟩
      have hstep := h.rowLen_succ (μ.rowLen i - 1) hjpred
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ μ.rowLen i)])
      rw [Nat.sub_add_cancel (by omega : 1 ≤ μ.rowLen i), rowLen_transpose,
        rowLen_transpose] at hstep
      have hmem_v : (i, μ.rowLen i - 1) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
      have hvcol := mem_iff_lt_colLen.mp hmem_v
      have hcol_le : μ.colLen (μ.rowLen i) ≤ i := by
        by_contra hgt
        have hm : (i, μ.rowLen i) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
        have := mem_iff_lt_rowLen.mp hm
        omega
      omega
  · intro i j hμ hν hμ'
    have h1 : (j, i) ∈ μ.transpose := mem_transpose.mpr hμ
    have h2 : (j, i) ∉ ν.transpose := fun hm => hν (mem_transpose.mp hm)
    have h3 : (j + 1, i + 1) ∈ μ.transpose := mem_transpose.mpr hμ'
    exact mem_transpose.mp (h.mem_succ_succ_of_notMem h1 h2 h3)
  · intro i hi hi'
    have hanti : ν.rowLen (i + 1) ≤ ν.rowLen i := ν.rowLen_anti i (i + 1) (Nat.le_succ i)
    rcases eq_or_lt_of_le hanti with heq | hlt
    · rw [← heq]
      exact mem_iff_lt_rowLen.mpr hi'
    · have hj1 : ν.transpose.rowLen (ν.rowLen (i + 1)) <
          μ.transpose.rowLen (ν.rowLen (i + 1)) := by
        rw [rowLen_transpose, rowLen_transpose]
        have h1 : i + 1 < μ.colLen (ν.rowLen (i + 1)) :=
          mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hi')
        have h2 : ¬ i + 1 < ν.colLen (ν.rowLen (i + 1)) := fun hm => by
          have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hm); omega
        omega
      have hj2 : ν.transpose.rowLen (ν.rowLen i) < μ.transpose.rowLen (ν.rowLen i) := by
        rw [rowLen_transpose, rowLen_transpose]
        have h1 : i < μ.colLen (ν.rowLen i) :=
          mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hi)
        have h2 : ¬ i < ν.colLen (ν.rowLen i) := fun hm => by
          have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hm); omega
        omega
      have hjpred : ν.transpose.rowLen (ν.rowLen i - 1) <
          μ.transpose.rowLen (ν.rowLen i - 1) :=
        h.ordConnected.out' hj1 hj2 ⟨by omega, by omega⟩
      have hstep := h.rowLen_succ (ν.rowLen i - 1) hjpred
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ ν.rowLen i)])
      rw [Nat.sub_add_cancel (by omega : 1 ≤ ν.rowLen i), rowLen_transpose,
        rowLen_transpose] at hstep
      have hmem_v : (i, ν.rowLen i - 1) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
      have hvcol := mem_iff_lt_colLen.mp hmem_v
      exact mem_iff_lt_colLen.mpr (by omega)

/-- Transposition preserves rim-hook removals. -/
theorem isRimHook_transpose_iff {μ ν : YoungDiagram} :
    μ.transpose.IsRimHook ν.transpose ↔ μ.IsRimHook ν :=
  ⟨isRimHook_of_transpose,
    fun h => isRimHook_of_transpose (by simpa [transpose_transpose] using h)⟩

/-- Transposition preserves `PaperLib.Roichman.rimHookWeight`. -/
theorem rimHookWeight_transpose (μ : YoungDiagram) :
    ∀ rs : List ℕ, rimHookWeight μ.transpose rs = rimHookWeight μ rs
  | [] => TauCeti.standardCount_transpose μ
  | r :: rs => by
    rw [rimHookWeight_cons, rimHookWeight_cons]
    refine Finset.sum_nbij YoungDiagram.transpose ?_ ?_ ?_ ?_
    · intro ν hν
      rw [mem_rimHookRemovals] at hν ⊢
      refine ⟨?_, by simpa [card_transpose] using hν.2⟩
      have := isRimHook_transpose_iff.mpr hν.1
      simpa [transpose_transpose] using this
    · intro ν₁ _ ν₂ _ heq
      simpa [transpose_transpose] using congrArg transpose heq
    · intro ν hν
      rw [Finset.mem_coe, mem_rimHookRemovals] at hν
      refine ⟨ν.transpose, ?_, transpose_transpose ν⟩
      rw [Finset.mem_coe, mem_rimHookRemovals]
      exact ⟨isRimHook_transpose_iff.mpr hν.1, by simpa [card_transpose] using hν.2⟩
    · intro ν _
      exact (rimHookWeight_transpose ν rs).symm

/-- Iterated Murnaghan–Nakayama upper bound on `|TauCeti.spechtCharValue μ ρ|`: if `ρ.parts`
consists of the positive parts in `rs` together with `1`-parts, then
`|spechtCharValue μ ρ| ≤ rimHookWeight (ofPartition μ) rs`. -/
theorem abs_spechtCharValue_le_rimHookWeight :
    ∀ (rs : List ℕ) {n : ℕ} (μ ρ : n.Partition),
      ρ.parts = (rs : Multiset ℕ) + Multiset.replicate (n - rs.sum) 1 →
      |(TauCeti.spechtCharValue μ ρ : ℤ)| ≤ (rimHookWeight (ofPartition μ) rs : ℤ)
  | [], n, μ, ρ, hρ => by
    have hones : ρ = TauCeti.Nat.Partition.ones n := by
      apply Nat.Partition.ext
      simpa [TauCeti.Nat.Partition.ones_parts] using hρ
    rw [hones, rimHookWeight_nil]
    have h1 : TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones n) =
        TauCeti.spechtChar μ 1 := by
      rw [TauCeti.spechtChar_eq_value]
      congr 1
      apply Nat.Partition.ext
      rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition]
      simp [TauCeti.Nat.Partition.ones_parts]
    rw [h1, TauCeti.spechtChar_one, TauCeti.finrank_spechtModule, abs_of_nonneg (by positivity)]
  | r :: rs, n, μ, ρ, hρ => by
    classical
    have hr_mem : r ∈ ρ.parts := by rw [hρ]; simp
    have hr_pos : 0 < r := ρ.parts_pos hr_mem
    have hsum_le : r + rs.sum ≤ n := by
      have htot := ρ.parts_sum
      rw [hρ, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul,
        mul_one] at htot
      simp only [List.sum_cons] at htot ⊢
      omega
    let m : ℕ := n - r
    have hnm : n = m + r := by omega
    let ν : m.Partition :=
      { parts := (rs : Multiset ℕ) + Multiset.replicate (m - rs.sum) 1
        parts_pos := fun {x} hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx | hx
          · have hx' : x ∈ (r :: rs : List ℕ) := List.mem_cons_of_mem r (Multiset.mem_coe.mp hx)
            exact ρ.parts_pos (by
              rw [hρ]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx')))
          · rw [Multiset.mem_replicate] at hx; omega
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one]
          omega }
    have hρ_cons : ρ.parts = r ::ₘ ν.parts := by
      have hsub : n - (r :: rs).sum = m - rs.sum := by simp [m]; omega
      rw [hρ, hsub]
      change (r ::ₘ (rs : Multiset ℕ)) + Multiset.replicate (m - rs.sum) 1 =
        r ::ₘ ((rs : Multiset ℕ) + Multiset.replicate (m - rs.sum) 1)
      exact Multiset.cons_add r (rs : Multiset ℕ) (Multiset.replicate (m - rs.sum) 1)
    rw [TauCeti.spechtCharValue_eq_sum_rimHook μ ρ ν hρ_cons, rimHookWeight_cons, Nat.cast_sum]
    calc
      |∑ τ : m.Partition with (ofPartition μ).IsRimHook (ofPartition τ),
          (-1 : ℤ) ^ (ofPartition μ).rimHookHeight (ofPartition τ) *
            TauCeti.spechtCharValue τ ν|
        ≤ ∑ τ : m.Partition with (ofPartition μ).IsRimHook (ofPartition τ),
            |(-1 : ℤ) ^ (ofPartition μ).rimHookHeight (ofPartition τ) *
              TauCeti.spechtCharValue τ ν| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ : m.Partition with (ofPartition μ).IsRimHook (ofPartition τ),
            |(TauCeti.spechtCharValue τ ν : ℤ)| := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ τ : m.Partition with (ofPartition μ).IsRimHook (ofPartition τ),
            (rimHookWeight (ofPartition τ) rs : ℤ) :=
            Finset.sum_le_sum fun τ _ =>
              abs_spechtCharValue_le_rimHookWeight rs τ ν rfl
      _ = ∑ D ∈ rimHookRemovals (ofPartition μ) r, (rimHookWeight D rs : ℤ) := by
            refine Finset.sum_nbij ofPartition ?_ ?_ ?_ ?_
            · intro τ hτ
              rw [Finset.mem_filter] at hτ
              rw [mem_rimHookRemovals, card_ofPartition, card_ofPartition]
              exact ⟨hτ.2, hnm⟩
            · intro τ₁ _ τ₂ _ h
              exact ofPartition_injective h
            · intro D hD
              rw [Finset.mem_coe, mem_rimHookRemovals, card_ofPartition] at hD
              refine ⟨D.toPartition (by omega : D.card = m), ?_, ofPartition_toPartition _⟩
              rw [Finset.mem_coe, Finset.mem_filter, ofPartition_toPartition]
              exact ⟨Finset.mem_univ _, hD.1⟩
            · intro _ _; rfl

/-- Murnaghan–Nakayama upper bound on `|TauCeti.spechtChar μ σ|`: for any list `rs` of the
non-trivial cycle lengths of `σ` (`(rs : Multiset ℕ) = σ.cycleType`),
`|spechtChar μ σ| ≤ rimHookWeight (ofPartition μ) rs`. -/
theorem abs_spechtChar_le_rimHookWeight {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n))
    (rs : List ℕ) (hrs : (rs : Multiset ℕ) = σ.cycleType) :
    |(TauCeti.spechtChar μ σ : ℤ)| ≤ (rimHookWeight (ofPartition μ) rs : ℤ) := by
  rw [TauCeti.spechtChar_eq_value]
  apply abs_spechtCharValue_le_rimHookWeight rs μ
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition, Fintype.card_fin]
  have hsum : rs.sum = σ.supportFinset.card := by
    have := congrArg Multiset.sum hrs
    simpa [Equiv.Perm.sum_cycleType] using this
  rw [hrs, hsum]

/-! ### 2. Skew-SYT Branching Identity and Lower Bounds -/

/-- Forward map of `skewSYTCornerEquiv`: delete the cell carrying the maximum label. -/
private noncomputable def skewSYTCornerToFun {D E : YoungDiagram} (hle : E ≤ D)
    (hlt : E.card < D.card) (T : TauCeti.SkewStandardYoungTableau E D) :
    Σ c : {c : ℕ × ℕ // D.IsCorner c ∧ c ∉ E},
      TauCeti.SkewStandardYoungTableau E (D.erase c.val) := by
  have hdiff_pos : 0 < D.card - E.card := by omega
  let lastIdx : Fin (D.card - E.card) := ⟨D.card - E.card - 1, by omega⟩
  let cSub := T.labeling.symm lastIdx
  have hc_mem : cSub.val ∈ D ∧ cSub.val ∉ E := Finset.mem_sdiff.mp cSub.property
  have hc_val : (T cSub).val = D.card - E.card - 1 := by
    have := T.labeling.apply_symm_apply lastIdx
    exact congrArg Fin.val this
  have hc_corner : D.IsCorner cSub.val := by
    rw [isCorner_def]
    refine ⟨hc_mem.1, fun hright => ?_, fun hbelow => ?_⟩
    · have hr_notE : (cSub.val.1, cSub.val.2 + 1) ∉ E := fun h =>
        hc_mem.2 (E.up_left_mem le_rfl (Nat.le_succ _) h)
      have hlt_val := T.row_strict cSub ⟨_, Finset.mem_sdiff.mpr ⟨hright, hr_notE⟩⟩
        rfl (Nat.lt_succ_self _)
      have := (T ⟨(cSub.val.1, cSub.val.2 + 1), Finset.mem_sdiff.mpr ⟨hright, hr_notE⟩⟩).isLt
      omega
    · have hb_notE : (cSub.val.1 + 1, cSub.val.2) ∉ E := fun h =>
        hc_mem.2 (E.up_left_mem (Nat.le_succ _) le_rfl h)
      have hlt_val := T.col_strict cSub ⟨_, Finset.mem_sdiff.mpr ⟨hbelow, hb_notE⟩⟩
        rfl (Nat.lt_succ_self _)
      have := (T ⟨(cSub.val.1 + 1, cSub.val.2), Finset.mem_sdiff.mpr ⟨hbelow, hb_notE⟩⟩).isLt
      omega
  have hE_le : E ≤ D.erase cSub.val := by
    intro x hx
    rw [hc_corner.mem_erase_iff]
    exact ⟨hle hx, fun heq => hc_mem.2 (heq ▸ hx)⟩
  have hcard_er : (D.erase cSub.val).card - E.card = D.card - E.card - 1 := by
    have := hc_corner.card_erase; omega
  let f : ↥((D.erase cSub.val).cells \ E.cells) → Fin ((D.erase cSub.val).card - E.card) := fun x =>
    let hxD : x.val ∈ D.cells \ E.cells := by
      have hx := Finset.mem_sdiff.mp x.property
      exact Finset.mem_sdiff.mpr ⟨mem_of_mem_erase hx.1, hx.2⟩
    ⟨(T ⟨x.val, hxD⟩).val, by
      have hlt_tot := (T ⟨x.val, hxD⟩).isLt
      have hne : (⟨x.val, hxD⟩ : ↥(D.cells \ E.cells)) ≠ cSub := by
        intro heq
        have hx1 := (hc_corner.mem_erase_iff.mp (Finset.mem_sdiff.mp x.property).1).2
        exact hx1 (congrArg Subtype.val heq)
      have hval_ne : (T ⟨x.val, hxD⟩).val ≠ D.card - E.card - 1 := fun h =>
        hne (T.labeling.injective (Fin.ext (h.trans hc_val.symm)))
      omega⟩
  have hf_bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun x y hxy => ?_, ?_⟩
    · have hv0 : (f x).val = (f y).val := congrArg Fin.val hxy
      have hv : (T ⟨x.val, Finset.mem_sdiff.mpr
          ⟨mem_of_mem_erase (Finset.mem_sdiff.mp x.property).1,
            (Finset.mem_sdiff.mp x.property).2⟩⟩).val =
          (T ⟨y.val, Finset.mem_sdiff.mpr
            ⟨mem_of_mem_erase (Finset.mem_sdiff.mp y.property).1,
              (Finset.mem_sdiff.mp y.property).2⟩⟩).val :=
        hv0
      have heq := T.labeling.injective (Fin.ext hv)
      exact Subtype.ext (congrArg (fun z : ↥(D.cells \ E.cells) => z.val) heq)
    · rw [Fintype.card_coe, Fintype.card_fin,
        Finset.card_sdiff_of_subset (show E.cells ⊆ (D.erase cSub.val).cells from hE_le)]
  exact ⟨⟨cSub.val, hc_corner, hc_mem.2⟩,
    { le := hE_le
      labeling := Equiv.ofBijective f hf_bij
      row_strict' := fun a b hr hc => by
        change (f a).val < (f b).val
        exact T.row_strict _ _ hr hc
      col_strict' := fun a b hc hr => by
        change (f a).val < (f b).val
        exact T.col_strict _ _ hc hr }⟩

private theorem skewSYTCornerToFun_fst_val {D E : YoungDiagram} (hle : E ≤ D)
    (hlt : E.card < D.card) (T : TauCeti.SkewStandardYoungTableau E D) :
    (skewSYTCornerToFun hle hlt T).1.val =
      (T.labeling.symm ⟨D.card - E.card - 1, by omega⟩).val := rfl

private theorem skewSYTCornerToFun_snd_val {D E : YoungDiagram} (hle : E ≤ D)
    (hlt : E.card < D.card) (T : TauCeti.SkewStandardYoungTableau E D)
    (x : ↥((D.erase (skewSYTCornerToFun hle hlt T).1.val).cells \ E.cells)) :
    ((skewSYTCornerToFun hle hlt T).2 x).val =
      (T ⟨x.val, Finset.mem_sdiff.mpr
        ⟨mem_of_mem_erase (Finset.mem_sdiff.mp x.property).1,
          (Finset.mem_sdiff.mp x.property).2⟩⟩).val := rfl

/-- Inverse map of `skewSYTCornerEquiv`: place the maximum label at corner `c`. -/
private noncomputable def skewSYTCornerInvFun {D E : YoungDiagram} (hle : E ≤ D)
    (hlt : E.card < D.card)
    (p : Σ c : {c : ℕ × ℕ // D.IsCorner c ∧ c ∉ E},
      TauCeti.SkewStandardYoungTableau E (D.erase c.val)) :
    TauCeti.SkewStandardYoungTableau E D := by
  classical
  rcases p with ⟨⟨c, hc, hcE⟩, U⟩
  have hcard_er : (D.erase c).card - E.card + 1 = D.card - E.card := by
    have := hc.card_erase
    have : E.card ≤ (D.erase c).card :=
      Finset.card_le_card (show E.cells ⊆ (D.erase c).cells from U.le)
    omega
  let g : ↥(D.cells \ E.cells) → Fin (D.card - E.card) := fun x =>
    if hx : x.val = c then ⟨D.card - E.card - 1, by omega⟩
    else
      have hx' : x.val ∈ (D.erase c).cells \ E.cells := by
        have hxDE := Finset.mem_sdiff.mp x.property
        exact Finset.mem_sdiff.mpr ⟨hc.mem_erase_iff.mpr ⟨hxDE.1, hx⟩, hxDE.2⟩
      ⟨(U ⟨x.val, hx'⟩).val, by
        have hltU : (U ⟨x.val, hx'⟩).val < (D.erase c).card - E.card := (U ⟨x.val, hx'⟩).isLt
        omega⟩
  have hg_bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x y hxy => ?_, ?_⟩
    · have hv := congrArg Fin.val hxy
      by_cases hx : x.val = c <;> by_cases hy : y.val = c
      · exact Subtype.ext (hx.trans hy.symm)
      · have hgx : (g x).val = D.card - E.card - 1 := by simp [g, hx]
        have hgy : (g y).val < (D.erase c).card - E.card := by
          simp only [g, dite_eq_right hy]; exact (U _).isLt
        omega
      · have hgy : (g y).val = D.card - E.card - 1 := by simp [g, hy]
        have hgx : (g x).val < (D.erase c).card - E.card := by
          simp only [g, dite_eq_right hx]; exact (U _).isLt
        omega
      · have hgx : (g x).val = (U ⟨x.val, Finset.mem_sdiff.mpr
            ⟨hc.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp x.property).1, hx⟩,
             (Finset.mem_sdiff.mp x.property).2⟩⟩).val := by simp [g, hx]
        have hgy : (g y).val = (U ⟨y.val, Finset.mem_sdiff.mpr
            ⟨hc.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp y.property).1, hy⟩,
             (Finset.mem_sdiff.mp y.property).2⟩⟩).val := by simp [g, hy]
        have heq := U.labeling.injective (Fin.ext (hgx.symm.trans (hv.trans hgy)))
        exact Subtype.ext (congrArg (fun z : ↥((D.erase c).cells \ E.cells) => z.val) heq)
    · rw [Fintype.card_coe, Fintype.card_fin,
        Finset.card_sdiff_of_subset (show E.cells ⊆ D.cells from hle)]
  exact
    { le := hle
      labeling := Equiv.ofBijective g hg_bij
      row_strict' := fun a b hr hc_lt => by
        change (g a).val < (g b).val
        by_cases ha : a.val = c
        · exfalso
          have hbD := (Finset.mem_sdiff.mp b.property).1
          have h1 : c.1 ≤ b.val.1 := by rw [← ha, hr]
          have h2 : c.2 + 1 ≤ b.val.2 := by
            have : a.val.2 = c.2 := congrArg Prod.snd ha
            omega
          exact hc.right_notMem (D.up_left_mem h1 h2 hbD)
        · by_cases hb : b.val = c
          · have hga : (g a).val < (D.erase c).card - E.card := by
              simp only [g, dite_eq_right ha]; exact (U _).isLt
            have hgb : (g b).val = D.card - E.card - 1 := by simp [g, hb]
            omega
          · simp only [g, dite_eq_right ha, dite_eq_right hb]
            exact U.row_strict _ _ hr hc_lt
      col_strict' := fun a b hc_eq hr_lt => by
        change (g a).val < (g b).val
        by_cases ha : a.val = c
        · exfalso
          have hbD := (Finset.mem_sdiff.mp b.property).1
          have h1 : c.1 + 1 ≤ b.val.1 := by
            have : a.val.1 = c.1 := congrArg Prod.fst ha
            omega
          have h2 : c.2 ≤ b.val.2 := by rw [← ha, hc_eq]
          exact hc.below_notMem (D.up_left_mem h1 h2 hbD)
        · by_cases hb : b.val = c
          · have hga : (g a).val < (D.erase c).card - E.card := by
              simp only [g, dite_eq_right ha]; exact (U _).isLt
            have hgb : (g b).val = D.card - E.card - 1 := by simp [g, hb]
            omega
          · simp only [g, dite_eq_right ha, dite_eq_right hb]
            exact U.col_strict _ _ hc_eq hr_lt }

private theorem skewSYTCornerInvFun_val_of_eq {D E : YoungDiagram} (hle : E ≤ D)
    (hlt : E.card < D.card) (c : {c : ℕ × ℕ // D.IsCorner c ∧ c ∉ E})
    (U : TauCeti.SkewStandardYoungTableau E (D.erase c.val))
    (x : ↥(D.cells \ E.cells)) (hx : x.val = c.val) :
    (skewSYTCornerInvFun hle hlt ⟨c, U⟩ x).val = D.card - E.card - 1 := by
  rcases c with ⟨c, hc, hcE⟩
  change (if hx' : x.val = c then _ else _ : Fin (D.card - E.card)).val = _
  rw [dite_eq_left hx]

private theorem skewSYTCornerInvFun_val_of_ne {D E : YoungDiagram} (hle : E ≤ D)
    (hlt : E.card < D.card) (c : {c : ℕ × ℕ // D.IsCorner c ∧ c ∉ E})
    (U : TauCeti.SkewStandardYoungTableau E (D.erase c.val))
    (x : ↥(D.cells \ E.cells)) (hx : x.val ≠ c.val) :
    (skewSYTCornerInvFun hle hlt ⟨c, U⟩ x).val =
      (U ⟨x.val, Finset.mem_sdiff.mpr
        ⟨c.property.1.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp x.property).1, hx⟩,
         (Finset.mem_sdiff.mp x.property).2⟩⟩).val := by
  rcases c with ⟨c, hc, hcE⟩
  change (if hx' : x.val = c then _ else _ : Fin (D.card - E.card)).val = _
  rw [dite_eq_right hx]

/-- Equivalence between skew standard Young tableaux of `D / E` (when `E < D`) and pairs of a
corner `c` of `D` outside `E` together with a skew SYT of `(D.erase c) / E`. -/
private noncomputable def skewSYTCornerEquiv {D E : YoungDiagram} (hle : E ≤ D)
    (hlt : E.card < D.card) :
    TauCeti.SkewStandardYoungTableau E D ≃
      Σ c : {c : ℕ × ℕ // D.IsCorner c ∧ c ∉ E},
        TauCeti.SkewStandardYoungTableau E (D.erase c.val) where
  toFun := skewSYTCornerToFun hle hlt
  invFun := skewSYTCornerInvFun hle hlt
  left_inv T := by
    apply TauCeti.SkewStandardYoungTableau.ext
    intro x
    apply Fin.ext
    by_cases hx : x.val = (skewSYTCornerToFun hle hlt T).1.val
    · rw [skewSYTCornerInvFun_val_of_eq hle hlt _ _ x hx]
      rw [skewSYTCornerToFun_fst_val] at hx
      have hsub : x = T.labeling.symm ⟨D.card - E.card - 1, by omega⟩ := Subtype.ext hx
      rw [hsub]
      change D.card - E.card - 1 =
        (T.labeling (T.labeling.symm ⟨D.card - E.card - 1, by omega⟩)).val
      exact (congrArg Fin.val (T.labeling.apply_symm_apply ⟨D.card - E.card - 1, by omega⟩)).symm
    · rw [skewSYTCornerInvFun_val_of_ne hle hlt _ _ x hx, skewSYTCornerToFun_snd_val]
  right_inv := by
    rintro ⟨⟨c, hc, hcE⟩, U⟩
    have hlast : (skewSYTCornerInvFun hle hlt ⟨⟨c, hc, hcE⟩, U⟩).labeling.symm
        ⟨D.card - E.card - 1, by omega⟩ = ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcE⟩⟩ := by
      apply (skewSYTCornerInvFun hle hlt ⟨⟨c, hc, hcE⟩, U⟩).labeling.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      exact (skewSYTCornerInvFun_val_of_eq hle hlt ⟨c, hc, hcE⟩ U
        ⟨c, Finset.mem_sdiff.mpr ⟨hc.mem, hcE⟩⟩ rfl).symm
    have hfst : (skewSYTCornerToFun hle hlt (skewSYTCornerInvFun hle hlt ⟨⟨c, hc, hcE⟩, U⟩)).1 =
        ⟨c, hc, hcE⟩ :=
      Subtype.ext (by rw [skewSYTCornerToFun_fst_val]; exact congrArg Subtype.val hlast)
    refine Sigma.ext hfst ?_
    have hval_eq : ∀ (p : {c : ℕ × ℕ // D.IsCorner c ∧ c ∉ E})
        (T₁ : TauCeti.SkewStandardYoungTableau E (D.erase p.val))
        (T₂ : TauCeti.SkewStandardYoungTableau E (D.erase c))
        (hp : p = ⟨c, hc, hcE⟩),
        (∀ x : ↥((D.erase c).cells \ E.cells),
          (T₁ ⟨x.val, by rw [congrArg Subtype.val hp]; exact x.property⟩).val = (T₂ x).val) →
        HEq T₁ T₂ := by
      rintro p T₁ T₂ rfl hvals
      rw [heq_eq_eq]
      apply TauCeti.SkewStandardYoungTableau.ext
      intro x
      exact Fin.ext (hvals x)
    refine hval_eq _ _ _ hfst fun x => ?_
    have hne : x.val ≠ c := (hc.mem_erase_iff.mp (Finset.mem_sdiff.mp x.property).1).2
    rw [skewSYTCornerToFun_snd_val, skewSYTCornerInvFun_val_of_ne hle hlt ⟨c, hc, hcE⟩ U _ hne]

/-- Corner recurrence for the number of skew standard Young tableaux. -/
theorem card_skewSYT_eq_sum_corners {D E : YoungDiagram} (hle : E ≤ D) (hlt : E.card < D.card) :
    Fintype.card (TauCeti.SkewStandardYoungTableau E D) =
      ∑ c ∈ D.corners.filter (· ∉ E),
        Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) := by
  classical
  let eIdx :
      (Σ c : {c : ℕ × ℕ // D.IsCorner c ∧ c ∉ E},
        TauCeti.SkewStandardYoungTableau E (D.erase c.val)) ≃
      (Σ c : ↥(D.corners.filter (· ∉ E)),
        TauCeti.SkewStandardYoungTableau E (D.erase c.val)) :=
    { toFun := fun ⟨c, T⟩ => ⟨⟨c.val, Finset.mem_filter.mpr ⟨mem_corners.mpr c.property.1,
      c.property.2⟩⟩, T⟩
      invFun := fun ⟨c, T⟩ => ⟨⟨c.val, mem_corners.mp (Finset.mem_filter.mp c.property).1,
        (Finset.mem_filter.mp c.property).2⟩, T⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e : TauCeti.SkewStandardYoungTableau E D ≃
      Σ c : ↥(D.corners.filter (· ∉ E)),
        TauCeti.SkewStandardYoungTableau E (D.erase c.val) :=
    (skewSYTCornerEquiv hle hlt).trans eIdx
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach]
  exact Finset.sum_attach (D.corners.filter (· ∉ E))
    (fun c => Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)))

/-- When `E = D`, there is a unique skew standard Young tableau of shape `D / D`. -/
theorem card_skewSYT_self (D : YoungDiagram) :
    Fintype.card (TauCeti.SkewStandardYoungTableau D D) = 1 := by
  have he1 : IsEmpty ↥(D.cells \ D.cells) :=
    ⟨fun a => Finset.notMem_empty a.val (by simpa using a.property)⟩
  have he2 : IsEmpty (Fin (D.card - D.card)) := ⟨fun a => by have := a.isLt; omega⟩
  have huniq : Unique (TauCeti.SkewStandardYoungTableau D D) :=
    { default :=
        { le := le_rfl
          labeling := @Equiv.equivOfIsEmpty _ _ he1 he2
          row_strict' := fun a => (he1.false a).elim
          col_strict' := fun a => (he1.false a).elim }
      uniq := fun T => by
        apply TauCeti.SkewStandardYoungTableau.ext
        intro a
        exact (he1.false a).elim }
  exact Fintype.card_unique

/-- Every skew shape `D / E` with `E ≤ D` admits at least one skew standard Young tableau. -/
theorem card_skewSYT_pos {D E : YoungDiagram} (hle : E ≤ D) :
    0 < Fintype.card (TauCeti.SkewStandardYoungTableau E D) := by
  suffices ∀ k (D E : YoungDiagram), E ≤ D → D.card - E.card = k →
      0 < Fintype.card (TauCeti.SkewStandardYoungTableau E D) from this _ D E hle rfl
  intro k
  induction k with
  | zero =>
    intro D E hle h0
    have hE_le : E.card ≤ D.card := Finset.card_le_card (show E.cells ⊆ D.cells from hle)
    have hcard : E.card = D.card := by omega
    have heq : E = D := by
      have hsub : E.cells ⊆ D.cells := hle
      exact YoungDiagram.ext_iff.mpr (Finset.eq_of_subset_of_card_le hsub (by
        change D.card ≤ E.card; omega))
    subst heq
    rw [card_skewSYT_self]
    exact Nat.one_pos
  | succ k ih =>
    intro D E hle hk
    have hlt : E.card < D.card := by omega
    rw [card_skewSYT_eq_sum_corners hle hlt]
    have hne : (D.cells \ E.cells).Nonempty :=
      Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (show E.cells ⊆ D.cells from hle)]
        change 0 < D.card - E.card; omega)
    obtain ⟨c, hc, hmax⟩ := (D.cells \ E.cells).exists_max_image (fun d => d.1 + d.2) hne
    have hc_mem := Finset.mem_sdiff.mp hc
    have hc_corner : D.IsCorner c := by
      rw [isCorner_def]
      refine ⟨hc_mem.1, fun hr => ?_, fun hb => ?_⟩
      · have hrE : (c.1, c.2 + 1) ∉ E := fun h =>
          hc_mem.2 (E.up_left_mem le_rfl (Nat.le_succ _) h)
        have := hmax _ (Finset.mem_sdiff.mpr ⟨hr, hrE⟩); omega
      · have hbE : (c.1 + 1, c.2) ∉ E := fun h =>
          hc_mem.2 (E.up_left_mem (Nat.le_succ _) le_rfl h)
        have := hmax _ (Finset.mem_sdiff.mpr ⟨hb, hbE⟩); omega
    have hE_le' : E ≤ D.erase c := fun x hx =>
      hc_corner.mem_erase_iff.mpr ⟨hle hx, fun heq => hc_mem.2 (heq ▸ hx)⟩
    have hpos := ih (D.erase c) E hE_le' (by have := hc_corner.card_erase; omega)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun x => Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase x)))
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨mem_corners.mpr hc_corner, hc_mem.2⟩))

/-- The finite set of sub-diagrams `E ≤ D` with `D.card = E.card + r`. -/
noncomputable def subdiagramsOfSub (D : YoungDiagram) (r : ℕ) : Finset YoungDiagram :=
  @Finset.filter _ (fun E => E ≤ D ∧ D.card = E.card + r) (Classical.decPred _)
    ((Finset.univ : Finset (D.card - r).Partition).map ⟨ofPartition, ofPartition_injective⟩)

/-- Membership characterization for `PaperLib.Roichman.subdiagramsOfSub`. -/
theorem mem_subdiagramsOfSub {D E : YoungDiagram} {r : ℕ} :
    E ∈ subdiagramsOfSub D r ↔ E ≤ D ∧ D.card = E.card + r := by
  classical
  simp only [subdiagramsOfSub, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and, and_iff_right_iff_imp]
  rintro ⟨_, hcard⟩
  exact ⟨E.toPartition (by omega : E.card = D.card - r), ofPartition_toPartition _⟩

/-- **Skew-SYT branching identity**: for every `r ≤ D.card`,
`standardCount D = ∑_{E ≤ D, |D| = |E| + r} card (SkewSYT E D) * standardCount E`. -/
theorem standardCount_eq_sum_skewSYT_mul :
    ∀ (r : ℕ) (D : YoungDiagram), r ≤ D.card →
      TauCeti.standardCount D =
        ∑ E ∈ subdiagramsOfSub D r,
          Fintype.card (TauCeti.SkewStandardYoungTableau E D) * TauCeti.standardCount E
  | 0, D, _ => by
    have hsing : subdiagramsOfSub D 0 = {D} := by
      ext E
      rw [mem_subdiagramsOfSub, Finset.mem_singleton]
      constructor
      · rintro ⟨hle, hcard⟩
        have hsub : E.cells ⊆ D.cells := hle
        exact YoungDiagram.ext_iff.mpr (Finset.eq_of_subset_of_card_le hsub (by
          change D.card ≤ E.card; omega))
      · rintro rfl; exact ⟨le_rfl, rfl⟩
    rw [hsing, Finset.sum_singleton, card_skewSYT_self, one_mul]
  | r + 1, D, hr => by
    classical
    have hD_pos : 0 < D.card := by omega
    rw [TauCeti.standardCount_eq_sum_corners hD_pos]
    have hstep : ∀ c ∈ D.corners,
        TauCeti.standardCount (D.erase c) =
          ∑ E ∈ subdiagramsOfSub (D.erase c) r,
            Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) *
              TauCeti.standardCount E := fun c hc => by
      have hcor := mem_corners.mp hc
      exact standardCount_eq_sum_skewSYT_mul r (D.erase c) (by have := hcor.card_erase; omega)
    rw [Finset.sum_congr rfl hstep]
    have hswap :
        (∑ c ∈ D.corners, ∑ E ∈ subdiagramsOfSub (D.erase c) r,
            Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) *
              TauCeti.standardCount E) =
          ∑ E ∈ subdiagramsOfSub D (r + 1),
            (∑ c ∈ D.corners.filter (· ∉ E),
              Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c))) *
              TauCeti.standardCount E := by
      simp_rw [Finset.sum_mul]
      calc
        (∑ c ∈ D.corners, ∑ E ∈ subdiagramsOfSub (D.erase c) r,
            Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) *
              TauCeti.standardCount E)
          = ∑ c ∈ D.corners, ∑ E ∈ subdiagramsOfSub D (r + 1),
              if c ∉ E then
                Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) *
                  TauCeti.standardCount E
              else 0 := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have hcor := mem_corners.mp hc
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext E
              rw [Finset.mem_filter, mem_subdiagramsOfSub, mem_subdiagramsOfSub]
              constructor
              · rintro ⟨hE_er, hcard⟩
                refine ⟨⟨hE_er.trans (fun x hx => mem_of_mem_erase hx),
                  by have := hcor.card_erase; omega⟩,
                  fun hcE => (hcor.mem_erase_iff.mp (hE_er hcE)).2 rfl⟩
              · rintro ⟨⟨hE_D, hcard⟩, hcE⟩
                refine ⟨fun x hx => hcor.mem_erase_iff.mpr ⟨hE_D hx, fun heq => hcE (heq ▸ hx)⟩,
                  by have := hcor.card_erase; omega⟩
        _ = ∑ E ∈ subdiagramsOfSub D (r + 1), ∑ c ∈ D.corners,
              if c ∉ E then
                Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) *
                  TauCeti.standardCount E
              else 0 := Finset.sum_comm
        _ = ∑ E ∈ subdiagramsOfSub D (r + 1), ∑ c ∈ D.corners.filter (· ∉ E),
              Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) *
                TauCeti.standardCount E := by
              refine Finset.sum_congr rfl fun E _ => (Finset.sum_filter _ _).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [mem_subdiagramsOfSub] at hE
    rw [card_skewSYT_eq_sum_corners hE.1 (by omega)]

/-- Trivial upper bound: `rimHookWeight D rs ≤ standardCount D` for any list `rs`. -/
theorem rimHookWeight_le_standardCount (D : YoungDiagram) :
    ∀ rs : List ℕ, rimHookWeight D rs ≤ TauCeti.standardCount D
  | [] => le_rfl
  | r :: rs => by
    rw [rimHookWeight_cons]
    by_cases hr : r ≤ D.card
    · calc
        ∑ ν ∈ rimHookRemovals D r, rimHookWeight ν rs
          ≤ ∑ ν ∈ rimHookRemovals D r, TauCeti.standardCount ν :=
            Finset.sum_le_sum fun ν _ => rimHookWeight_le_standardCount ν rs
        _ ≤ ∑ ν ∈ rimHookRemovals D r,
              Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν := by
            refine Finset.sum_le_sum fun ν hν => ?_
            rw [mem_rimHookRemovals] at hν
            exact Nat.le_mul_of_pos_left _ (card_skewSYT_pos hν.1.le)
        _ ≤ ∑ ν ∈ subdiagramsOfSub D r,
              Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν := by
            refine Finset.sum_le_sum_of_subset fun ν hν => ?_
            rw [mem_rimHookRemovals] at hν
            rw [mem_subdiagramsOfSub]
            exact ⟨hν.1.le, hν.2⟩
        _ = TauCeti.standardCount D := (standardCount_eq_sum_skewSYT_mul r D hr).symm
    · have hempty : rimHookRemovals D r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ν hν
        rw [mem_rimHookRemovals] at hν
        omega
      rw [hempty, Finset.sum_empty]
      exact Nat.zero_le _

/-- If `D.cells \ E.cells` is partitioned into `A₁ ∪ A₂ ∪ {x}` where `x` is maximal in `D \ E`
and `A₁, A₂` are mutually incomparable, then
`(A₁.card + A₂.card).choose A₁.card ≤ Fintype.card (SkewStandardYoungTableau E D)`. -/
theorem choose_le_card_skewSYT_of_split {D E : YoungDiagram} (hle : E ≤ D)
    (A₁ A₂ : Finset (ℕ × ℕ)) (x : ℕ × ℕ)
    (hpart : D.cells \ E.cells = insert x (A₁ ∪ A₂))
    (hx_notMem : x ∉ A₁ ∪ A₂)
    (hdisj : Disjoint A₁ A₂)
    (hx_max : ∀ y ∈ A₁ ∪ A₂, ¬ (x.1 ≤ y.1 ∧ x.2 ≤ y.2))
    (hincomp : ∀ a ∈ A₁, ∀ b ∈ A₂, a.1 ≠ b.1 ∧ a.2 ≠ b.2) :
    (A₁.card + A₂.card).choose A₁.card ≤ Fintype.card (TauCeti.SkewStandardYoungTableau E D) := by
  classical
  have hcard_tot : D.card - E.card = A₁.card + A₂.card + 1 := by
    have h1 := Finset.card_sdiff_of_subset (show E.cells ⊆ D.cells from hle)
    rw [hpart, Finset.card_insert_of_notMem hx_notMem, Finset.card_union_of_disjoint hdisj] at h1
    exact h1.symm
  have hmem_part : ∀ c : ℕ × ℕ, c ∈ D.cells \ E.cells → c = x ∨ c ∈ A₁ ∨ c ∈ A₂ := by
    intro c hc
    rw [hpart, Finset.mem_insert, Finset.mem_union] at hc
    exact hc
  let cellKey : ℕ × ℕ → ℕ × ℕ := fun c => (c.1 + c.2, c.1)
  have hkey_inj : Function.Injective cellKey := fun a b h => by
    simp only [cellKey, Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have hkey_lt_row : ∀ a b : ℕ × ℕ, a.1 = b.1 → a.2 < b.2 →
      Prod.Lex (· < ·) (· < ·) (cellKey a) (cellKey b) := fun a b hr hc =>
    Prod.Lex.left _ _ (show a.1 + a.2 < b.1 + b.2 by omega)
  have hkey_lt_col : ∀ a b : ℕ × ℕ, a.2 = b.2 → a.1 < b.1 →
      Prod.Lex (· < ·) (· < ·) (cellKey a) (cellKey b) := fun a b hc hr =>
    Prod.Lex.left _ _ (show a.1 + a.2 < b.1 + b.2 by omega)
  let toKey : ℕ × ℕ ↪ ℕ ×ₗ ℕ := ⟨fun c => toLex (cellKey c), fun _ _ h => hkey_inj h⟩
  let e₁ : Fin A₁.card ≃o ↥(A₁.map toKey) :=
    (A₁.map toKey).orderIsoOfFin (Finset.card_map toKey)
  let e₂ : Fin A₂.card ≃o ↥(A₂.map toKey) :=
    (A₂.map toKey).orderIsoOfFin (Finset.card_map toKey)
  let m : ℕ := A₁.card + A₂.card
  let build : {S : Finset (Fin m) // S.card = A₁.card} → TauCeti.SkewStandardYoungTableau E D :=
    fun ⟨S, hS⟩ =>
      have hSc : Sᶜ.card = A₂.card := by
        have := Finset.card_compl S
        rw [Fintype.card_fin, hS] at this
        omega
      let o₁ : Fin A₁.card ↪o Fin m := S.orderEmbOfFin hS
      let o₂ : Fin A₂.card ↪o Fin m := Sᶜ.orderEmbOfFin hSc
      let lbl : ↥(D.cells \ E.cells) → Fin (D.card - E.card) := fun c =>
        if hc1 : c.val ∈ A₁ then
          let idx := e₁.symm ⟨toKey c.val, Finset.mem_map.mpr ⟨c.val, hc1, rfl⟩⟩
          ⟨(o₁ idx).val, by have := (o₁ idx).isLt; omega⟩
        else if hc2 : c.val ∈ A₂ then
          let idx := e₂.symm ⟨toKey c.val, Finset.mem_map.mpr ⟨c.val, hc2, rfl⟩⟩
          ⟨(o₂ idx).val, by have := (o₂ idx).isLt; omega⟩
        else
          ⟨m, by omega⟩
      have hlbl_bij : Function.Bijective lbl := by
        refine (Fintype.bijective_iff_injective_and_card lbl).mpr ⟨fun a b hab => ?_, ?_⟩
        · have hv := congrArg Fin.val hab
          have ha_mem := hmem_part a.val a.property
          have hb_mem := hmem_part b.val b.property
          by_cases ha1 : a.val ∈ A₁ <;> by_cases hb1 : b.val ∈ A₁
          · simp only [lbl, dite_eq_left ha1, dite_eq_left hb1] at hv
            have hidx := o₁.injective (Fin.ext hv)
            have hkey := congrArg Subtype.val (e₁.symm.injective hidx)
            exact Subtype.ext (toKey.injective hkey)
          · by_cases hb2 : b.val ∈ A₂
            · exfalso
              simp only [lbl, dite_eq_left ha1, dite_eq_right hb1, dite_eq_left hb2] at hv
              have hm1 : o₁ (e₁.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha1, rfl⟩⟩) ∈ S :=
                Finset.orderEmbOfFin_mem S hS _
              have hm2 : o₂ (e₂.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb2, rfl⟩⟩) ∈ Sᶜ :=
                Finset.orderEmbOfFin_mem Sᶜ hSc _
              rw [Finset.mem_compl] at hm2
              exact hm2 (by rwa [Fin.ext hv] at hm1)
            · exfalso
              simp only [lbl, dite_eq_left ha1, dite_eq_right hb1, dite_eq_right hb2] at hv
              have := (o₁ (e₁.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha1, rfl⟩⟩)).isLt
              omega
          · by_cases ha2 : a.val ∈ A₂
            · exfalso
              simp only [lbl, dite_eq_right ha1, dite_eq_left ha2, dite_eq_left hb1] at hv
              have hm1 : o₁ (e₁.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb1, rfl⟩⟩) ∈ S :=
                Finset.orderEmbOfFin_mem S hS _
              have hm2 : o₂ (e₂.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha2, rfl⟩⟩) ∈ Sᶜ :=
                Finset.orderEmbOfFin_mem Sᶜ hSc _
              rw [Finset.mem_compl] at hm2
              exact hm2 (by rwa [← Fin.ext hv] at hm1)
            · exfalso
              simp only [lbl, dite_eq_right ha1, dite_eq_right ha2, dite_eq_left hb1] at hv
              have := (o₁ (e₁.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb1, rfl⟩⟩)).isLt
              omega
          · by_cases ha2 : a.val ∈ A₂ <;> by_cases hb2 : b.val ∈ A₂
            · simp only [lbl, dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hb1,
                dite_eq_left hb2] at hv
              have hidx := o₂.injective (Fin.ext hv)
              have hkey := congrArg Subtype.val (e₂.symm.injective hidx)
              exact Subtype.ext (toKey.injective hkey)
            · exfalso
              simp only [lbl, dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hb1,
                dite_eq_right hb2] at hv
              have := (o₂ (e₂.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha2, rfl⟩⟩)).isLt
              omega
            · exfalso
              simp only [lbl, dite_eq_right ha1, dite_eq_right ha2, dite_eq_right hb1,
                dite_eq_left hb2] at hv
              have := (o₂ (e₂.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb2, rfl⟩⟩)).isLt
              omega
            · have hax : a.val = x := by tauto
              have hbx : b.val = x := by tauto
              exact Subtype.ext (hax.trans hbx.symm)
        · rw [Fintype.card_coe, Fintype.card_fin,
            Finset.card_sdiff_of_subset (show E.cells ⊆ D.cells from hle)]
      { le := hle
        labeling := Equiv.ofBijective lbl hlbl_bij
        row_strict' := fun a b hr hc => by
          change (lbl a).val < (lbl b).val
          have ha_mem := hmem_part a.val a.property
          have hb_mem := hmem_part b.val b.property
          by_cases ha1 : a.val ∈ A₁
          · by_cases hb1 : b.val ∈ A₁
            · simp only [lbl, dite_eq_left ha1, dite_eq_left hb1]
              have hlt_key : toKey a.val < toKey b.val := hkey_lt_row a.val b.val hr hc
              have hlt_idx : e₁.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha1, rfl⟩⟩ <
                  e₁.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb1, rfl⟩⟩ :=
                e₁.symm.strictMono hlt_key
              exact Fin.lt_def.mp (o₁.strictMono hlt_idx)
            · by_cases hb2 : b.val ∈ A₂
              · exact ((hincomp a.val ha1 b.val hb2).1 hr).elim
              · simp only [lbl, dite_eq_left ha1, dite_eq_right hb1, dite_eq_right hb2]
                exact (o₁ _).isLt
          · by_cases ha2 : a.val ∈ A₂
            · by_cases hb1 : b.val ∈ A₁
              · exact ((hincomp b.val hb1 a.val ha2).1 hr.symm).elim
              · by_cases hb2 : b.val ∈ A₂
                · simp only [lbl, dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hb1,
                    dite_eq_left hb2]
                  have hlt_key : toKey a.val < toKey b.val := hkey_lt_row a.val b.val hr hc
                  have hlt_idx : e₂.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha2, rfl⟩⟩ <
                      e₂.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb2, rfl⟩⟩ :=
                    e₂.symm.strictMono hlt_key
                  exact Fin.lt_def.mp (o₂.strictMono hlt_idx)
                · simp only [lbl, dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hb1,
                    dite_eq_right hb2]
                  exact (o₂ _).isLt
            · have hax : a.val = x := by tauto
              rcases hb_mem with hbx | hb1 | hb2
              · have : a.val.2 = b.val.2 := by rw [hax, hbx]
                omega
              · exact (hx_max b.val (Finset.mem_union_left _ hb1)
                  ⟨by rw [← hax, hr], by rw [← hax]; exact hc.le⟩).elim
              · exact (hx_max b.val (Finset.mem_union_right _ hb2)
                  ⟨by rw [← hax, hr], by rw [← hax]; exact hc.le⟩).elim
        col_strict' := fun a b hc hr => by
          change (lbl a).val < (lbl b).val
          have ha_mem := hmem_part a.val a.property
          have hb_mem := hmem_part b.val b.property
          by_cases ha1 : a.val ∈ A₁
          · by_cases hb1 : b.val ∈ A₁
            · simp only [lbl, dite_eq_left ha1, dite_eq_left hb1]
              have hlt_key : toKey a.val < toKey b.val := hkey_lt_col a.val b.val hc hr
              have hlt_idx : e₁.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha1, rfl⟩⟩ <
                  e₁.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb1, rfl⟩⟩ :=
                e₁.symm.strictMono hlt_key
              exact Fin.lt_def.mp (o₁.strictMono hlt_idx)
            · by_cases hb2 : b.val ∈ A₂
              · exact ((hincomp a.val ha1 b.val hb2).2 hc).elim
              · simp only [lbl, dite_eq_left ha1, dite_eq_right hb1, dite_eq_right hb2]
                exact (o₁ _).isLt
          · by_cases ha2 : a.val ∈ A₂
            · by_cases hb1 : b.val ∈ A₁
              · exact ((hincomp b.val hb1 a.val ha2).2 hc.symm).elim
              · by_cases hb2 : b.val ∈ A₂
                · simp only [lbl, dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hb1,
                    dite_eq_left hb2]
                  have hlt_key : toKey a.val < toKey b.val := hkey_lt_col a.val b.val hc hr
                  have hlt_idx : e₂.symm ⟨toKey a.val, Finset.mem_map.mpr ⟨a.val, ha2, rfl⟩⟩ <
                      e₂.symm ⟨toKey b.val, Finset.mem_map.mpr ⟨b.val, hb2, rfl⟩⟩ :=
                    e₂.symm.strictMono hlt_key
                  exact Fin.lt_def.mp (o₂.strictMono hlt_idx)
                · simp only [lbl, dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hb1,
                    dite_eq_right hb2]
                  exact (o₂ _).isLt
            · have hax : a.val = x := by tauto
              rcases hb_mem with hbx | hb1 | hb2
              · have : a.val.1 = b.val.1 := by rw [hax, hbx]
                omega
              · exact (hx_max b.val (Finset.mem_union_left _ hb1)
                  ⟨by rw [← hax]; exact hr.le, by rw [← hax, hc]⟩).elim
              · exact (hx_max b.val (Finset.mem_union_right _ hb2)
                  ⟨by rw [← hax]; exact hr.le, by rw [← hax, hc]⟩).elim }
  have hbuild_left : ∀ (S : {S : Finset (Fin m) // S.card = A₁.card}) (c : ℕ × ℕ) (hc1 : c ∈ A₁)
      (hcDE : c ∈ D.cells \ E.cells),
      (build S ⟨c, hcDE⟩).val =
        (S.val.orderEmbOfFin S.property (e₁.symm ⟨toKey c, Finset.mem_map.mpr ⟨c, hc1,
          rfl⟩⟩)).val := by
    rintro ⟨S, hS⟩ c hc1 hcDE
    change (if hc : c ∈ A₁ then _ else _ : Fin (D.card - E.card)).val = _
    rw [dite_eq_left hc1]
  have hbuild_inj : Function.Injective build := by
    rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
    apply Subtype.ext
    ext k
    constructor
    · intro hk
      let o₁ : Fin A₁.card ↪o Fin m := S₁.orderEmbOfFin hS₁
      obtain ⟨idx, hidx⟩ : ∃ idx, o₁ idx = k := by
        have hrange := Finset.range_orderEmbOfFin S₁ hS₁
        have : k ∈ Set.range o₁ := by rw [hrange]; exact hk
        exact this
      obtain ⟨c, hc1, hc_eq⟩ := Finset.mem_map.mp (e₁ idx).property
      have hcDE : c ∈ D.cells \ E.cells := by
        rw [hpart]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hc1)
      have hval := congrArg (fun T : TauCeti.SkewStandardYoungTableau E D => (T ⟨c, hcDE⟩).val) heq
      rw [hbuild_left ⟨S₁, hS₁⟩ c hc1 hcDE, hbuild_left ⟨S₂, hS₂⟩ c hc1 hcDE] at hval
      have he1_eq : e₁.symm ⟨toKey c, Finset.mem_map.mpr ⟨c, hc1, rfl⟩⟩ = idx := by
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        exact Subtype.ext hc_eq
      rw [he1_eq, hidx] at hval
      have hm2 : (S₂.orderEmbOfFin hS₂) idx ∈ S₂ := Finset.orderEmbOfFin_mem S₂ hS₂ idx
      rwa [Fin.ext hval]
    · intro hk
      let o₂ : Fin A₁.card ↪o Fin m := S₂.orderEmbOfFin hS₂
      obtain ⟨idx, hidx⟩ : ∃ idx, o₂ idx = k := by
        have hrange := Finset.range_orderEmbOfFin S₂ hS₂
        have : k ∈ Set.range o₂ := by rw [hrange]; exact hk
        exact this
      obtain ⟨c, hc1, hc_eq⟩ := Finset.mem_map.mp (e₁ idx).property
      have hcDE : c ∈ D.cells \ E.cells := by
        rw [hpart]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hc1)
      have hval := congrArg (fun T : TauCeti.SkewStandardYoungTableau E D => (T ⟨c, hcDE⟩).val) heq
      rw [hbuild_left ⟨S₁, hS₁⟩ c hc1 hcDE, hbuild_left ⟨S₂, hS₂⟩ c hc1 hcDE] at hval
      have he1_eq : e₁.symm ⟨toKey c, Finset.mem_map.mpr ⟨c, hc1, rfl⟩⟩ = idx := by
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        exact Subtype.ext hc_eq
      rw [he1_eq, hidx] at hval
      have hm1 : (S₁.orderEmbOfFin hS₁) idx ∈ S₁ := Finset.orderEmbOfFin_mem S₁ hS₁ idx
      rwa [← Fin.ext hval]
  calc
    (A₁.card + A₂.card).choose A₁.card
      = (Finset.powersetCard A₁.card (Finset.univ : Finset (Fin m))).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = Fintype.card {S : Finset (Fin m) // S.card = A₁.card} := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
              invFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
    _ ≤ Fintype.card (TauCeti.SkewStandardYoungTableau E D) :=
          Fintype.card_le_of_injective build hbuild_inj

/-- A rim hook `D / E` of size `r ≥ 3` that is **bent** (meets at least two rows AND at least two
columns) admits at least `2` skew standard Young tableaux. -/
theorem two_le_card_skewSYT_of_bent {D E : YoungDiagram} (h : D.IsRimHook E)
    (hcard : 3 ≤ D.card - E.card)
    (hrows : 2 ≤ (D.rimHookRows E).card)
    (hcols : 2 ≤ (D.transpose.rimHookRows E.transpose).card) :
    2 ≤ Fintype.card (TauCeti.SkewStandardYoungTableau E D) := by
  classical
  have hlt : E.card < D.card := h.card_lt
  rw [card_skewSYT_eq_sum_corners h.le hlt]
  let S := D.corners.filter (· ∉ E)
  by_cases hS : 2 ≤ S.card
  · calc
      2 ≤ S.card := hS
      _ = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ c ∈ S, Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hc' := Finset.mem_filter.mp hc
            have hcor := mem_corners.mp hc'.1
            exact card_skewSYT_pos fun y hy =>
              hcor.mem_erase_iff.mpr ⟨h.le hy, fun heq => hc'.2 (heq ▸ hy)⟩
  · have hne_diff : (D.cells \ E.cells).Nonempty :=
      Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset (show E.cells ⊆ D.cells from h.le)]
        change 0 < D.card - E.card; omega)
    obtain ⟨x, hx, hmax⟩ := (D.cells \ E.cells).exists_max_image (fun d => d.1 + d.2) hne_diff
    have hx_mem := Finset.mem_sdiff.mp hx
    have hx_cor : D.IsCorner x := by
      rw [isCorner_def]
      refine ⟨hx_mem.1, fun hr => ?_, fun hb => ?_⟩
      · have hrE : (x.1, x.2 + 1) ∉ E := fun hm =>
          hx_mem.2 (E.up_left_mem le_rfl (Nat.le_succ _) hm)
        have := hmax _ (Finset.mem_sdiff.mpr ⟨hr, hrE⟩); omega
      · have hbE : (x.1 + 1, x.2) ∉ E := fun hm =>
          hx_mem.2 (E.up_left_mem (Nat.le_succ _) le_rfl hm)
        have := hmax _ (Finset.mem_sdiff.mpr ⟨hb, hbE⟩); omega
    -- If `y ∈ D \ E` has `y.1 > x.1` or `y.2 > x.2`, then a maximal cell of `{z ∈ D \ E | y ≤ z}`
    -- would be a second corner in `S`, contradicting `S.card ≤ 1`.
    have hall_le : ∀ y ∈ D.cells \ E.cells, y.1 ≤ x.1 ∧ y.2 ≤ x.2 := by
      intro y hy
      let U := (D.cells \ E.cells).filter fun z => y.1 ≤ z.1 ∧ y.2 ≤ z.2
      have hU_ne : U.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, le_rfl, le_rfl⟩⟩
      obtain ⟨z, hz, hz_max⟩ := U.exists_max_image (fun d => d.1 + d.2) hU_ne
      have hz' := Finset.mem_filter.mp hz
      have hz_mem := Finset.mem_sdiff.mp hz'.1
      have hz_cor : D.IsCorner z := by
        rw [isCorner_def]
        refine ⟨hz_mem.1, fun hr => ?_, fun hb => ?_⟩
        · have hrE : (z.1, z.2 + 1) ∉ E := fun hm =>
            hz_mem.2 (E.up_left_mem le_rfl (Nat.le_succ _) hm)
          have hmemU : (z.1, z.2 + 1) ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr, hrE⟩, hz'.2.1, by omega⟩
          have := hz_max _ hmemU; omega
        · have hbE : (z.1 + 1, z.2) ∉ E := fun hm =>
            hz_mem.2 (E.up_left_mem (Nat.le_succ _) le_rfl hm)
          have hmemU : (z.1 + 1, z.2) ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbE⟩, by omega, hz'.2.2⟩
          have := hz_max _ hmemU; omega
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨mem_corners.mpr hz_cor, hz_mem.2⟩
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨mem_corners.mpr hx_cor, hx_mem.2⟩
      have hzx : z = x := by
        by_contra hne
        have hsub : ({z, x} : Finset (ℕ × ℕ)) ⊆ S := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this
        omega
      rw [← hzx]
      exact hz'.2
    -- Since `hrows : 2 ≤ (D.rimHookRows E).card` and `hcols : 2 ≤ (Dᵀ.rimHookRows Eᵀ).card`,
    -- `D \ E` has a cell with `y.1 < x.1` and a cell with `y.2 < x.2`,
    -- hence `(x.1 - 1, x.2)` and `(x.1, x.2 - 1)` are BOTH in `D \ E`!
    -- Even better: `D.erase x \ E` has TWO distinct corners of `D.erase x`, namely
    -- `(x.1 - 1, x.2)` and `(x.1, x.2 - 1)`!
    have hx1_pos : 0 < x.1 := by
      by_contra h0
      have hx0 : x.1 = 0 := by omega
      have hsub : D.rimHookRows E ⊆ {0} := by
        intro i hi
        have hmem : (i, E.rowLen i) ∈ D.cells \ E.cells := Finset.mem_sdiff.mpr
          ⟨mem_iff_lt_rowLen.mpr (mem_rimHookRows.mp hi),
           fun hm => by have := mem_iff_lt_rowLen.mp hm; omega⟩
        have := (hall_le _ hmem).1
        simp [hx0] at this ⊢; omega
      have := Finset.card_le_card hsub; simp at this; omega
    have hx2_pos : 0 < x.2 := by
      by_contra h0
      have hx0 : x.2 = 0 := by omega
      have hsub : D.transpose.rimHookRows E.transpose ⊆ {0} := by
        intro j hj
        have hj' := mem_rimHookRows.mp hj
        rw [rowLen_transpose, rowLen_transpose] at hj'
        have hmem : (E.colLen j, j) ∈ D.cells \ E.cells := Finset.mem_sdiff.mpr
          ⟨mem_iff_lt_colLen.mpr hj',
           fun hm => by have := mem_iff_lt_colLen.mp hm; omega⟩
        have := (hall_le _ hmem).2
        simp [hx0] at this ⊢; omega
      have := Finset.card_le_card hsub; simp at this; omega
    have hL_mem : (x.1, x.2 - 1) ∈ D.cells \ E.cells := by
      refine Finset.mem_sdiff.mpr ⟨D.up_left_mem le_rfl (Nat.sub_le _ 1) hx_mem.1, fun hE => ?_⟩
      -- If `(x.1, x.2 - 1) ∈ E`, then every cell `(i, j) ∈ D \ E` has `j ≥ x.2` (otherwise
      -- `i ≤ x.1` and `j ≤ x.2 - 1` would put `(i, j) ∈ E`!). That forces all cells of `D \ E`
      -- to lie in column `x.2`, contradicting `2 ≤ hcols`!
      have hsub : D.transpose.rimHookRows E.transpose ⊆ {x.2} := by
        intro j hj
        have hj' := mem_rimHookRows.mp hj
        rw [rowLen_transpose, rowLen_transpose] at hj'
        have hmem : (E.colLen j, j) ∈ D.cells \ E.cells := Finset.mem_sdiff.mpr
          ⟨mem_iff_lt_colLen.mpr hj',
           fun hm => by have := mem_iff_lt_colLen.mp hm; omega⟩
        have hle' := hall_le _ hmem
        have hj_ge : x.2 ≤ j := by
          by_contra hltj
          exact (Finset.mem_sdiff.mp hmem).2 (E.up_left_mem hle'.1 (by omega) hE)
        simp; omega
      have := Finset.card_le_card hsub; simp at this; omega
    have hU_mem : (x.1 - 1, x.2) ∈ D.cells \ E.cells := by
      refine Finset.mem_sdiff.mpr ⟨D.up_left_mem (Nat.sub_le _ 1) le_rfl hx_mem.1, fun hE => ?_⟩
      have hsub : D.rimHookRows E ⊆ {x.1} := by
        intro i hi
        have hmem : (i, E.rowLen i) ∈ D.cells \ E.cells := Finset.mem_sdiff.mpr
          ⟨mem_iff_lt_rowLen.mpr (mem_rimHookRows.mp hi),
           fun hm => by have := mem_iff_lt_rowLen.mp hm; omega⟩
        have hle' := hall_le _ hmem
        have hi_ge : x.1 ≤ i := by
          by_contra hlti
          exact (Finset.mem_sdiff.mp hmem).2 (E.up_left_mem (by omega) hle'.2 hE)
        simp; omega
      have := Finset.card_le_card hsub; simp at this; omega
    -- Now in `D.erase x`, BOTH `(x.1, x.2 - 1)` and `(x.1 - 1, x.2)` are corners of `D.erase x`
    -- outside `E`!
    have hE_le' : E ≤ D.erase x := fun y hy =>
      hx_cor.mem_erase_iff.mpr ⟨h.le hy, fun heq => hx_mem.2 (heq ▸ hy)⟩
    have hL_cor : (D.erase x).IsCorner (x.1, x.2 - 1) := by
      rw [isCorner_def]
      refine ⟨hx_cor.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp hL_mem).1,
        fun heq => by have := congrArg Prod.snd heq; omega⟩,
        fun hr => ?_, fun hb => ?_⟩
      · have hr' := hx_cor.mem_erase_iff.mp hr
        rw [Nat.sub_add_cancel hx2_pos] at hr'
        exact hr'.2 rfl
      · have hbD := mem_of_mem_erase hb
        have hbE : (x.1 + 1, x.2 - 1) ∈ E := by
          by_contra hnot
          have := (hall_le _ (Finset.mem_sdiff.mpr ⟨hbD, hnot⟩)).1; omega
        exact (Finset.mem_sdiff.mp hL_mem).2 (E.up_left_mem (Nat.le_succ _) le_rfl hbE)
    have hU_cor : (D.erase x).IsCorner (x.1 - 1, x.2) := by
      rw [isCorner_def]
      refine ⟨hx_cor.mem_erase_iff.mpr ⟨(Finset.mem_sdiff.mp hU_mem).1,
        fun heq => by have := congrArg Prod.fst heq; omega⟩,
        fun hr => ?_, fun hb => ?_⟩
      · have hrD := mem_of_mem_erase hr
        have hrE : (x.1 - 1, x.2 + 1) ∈ E := by
          by_contra hnot
          have := (hall_le _ (Finset.mem_sdiff.mpr ⟨hrD, hnot⟩)).2; omega
        exact (Finset.mem_sdiff.mp hU_mem).2 (E.up_left_mem le_rfl (Nat.le_succ _) hrE)
      · have hb' := hx_cor.mem_erase_iff.mp hb
        rw [Nat.sub_add_cancel hx1_pos] at hb'
        exact hb'.2 rfl
    have hLU_ne : (x.1, x.2 - 1) ≠ (x.1 - 1, x.2) := fun heq => by
      have := congrArg Prod.fst heq; omega
    have hcard_er : E.card < (D.erase x).card := by have := hx_cor.card_erase; omega
    have hterm : 2 ≤ Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase x)) := by
      rw [card_skewSYT_eq_sum_corners hE_le' hcard_er]
      let T := (D.erase x).corners.filter (· ∉ E)
      have hL_in : (x.1, x.2 - 1) ∈ T :=
        Finset.mem_filter.mpr ⟨mem_corners.mpr hL_cor, (Finset.mem_sdiff.mp hL_mem).2⟩
      have hU_in : (x.1 - 1, x.2) ∈ T :=
        Finset.mem_filter.mpr ⟨mem_corners.mpr hU_cor, (Finset.mem_sdiff.mp hU_mem).2⟩
      have hsub : ({(x.1, x.2 - 1), (x.1 - 1, x.2)} : Finset (ℕ × ℕ)) ⊆ T := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      calc
        2 = ({(x.1, x.2 - 1), (x.1 - 1, x.2)} : Finset (ℕ × ℕ)).card :=
            (Finset.card_pair hLU_ne).symm
        _ = ∑ _ ∈ ({(x.1, x.2 - 1), (x.1 - 1, x.2)} : Finset (ℕ × ℕ)), 1 := by simp
        _ ≤ ∑ c ∈ ({(x.1, x.2 - 1), (x.1 - 1, x.2)} : Finset (ℕ × ℕ)),
              Fintype.card (TauCeti.SkewStandardYoungTableau E ((D.erase x).erase c)) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcT := Finset.mem_filter.mp (hsub hc)
            have hcor := mem_corners.mp hcT.1
            exact card_skewSYT_pos fun y hy =>
              hcor.mem_erase_iff.mpr ⟨hE_le' hy, fun heq => hcT.2 (heq ▸ hy)⟩
        _ ≤ ∑ c ∈ T, Fintype.card (TauCeti.SkewStandardYoungTableau E ((D.erase x).erase c)) :=
            Finset.sum_le_sum_of_subset hsub
    exact hterm.trans (Finset.single_le_sum
      (f := fun c => Fintype.card (TauCeti.SkewStandardYoungTableau E (D.erase c)))
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨mem_corners.mpr hx_cor, hx_mem.2⟩))

end PaperLib.Roichman
