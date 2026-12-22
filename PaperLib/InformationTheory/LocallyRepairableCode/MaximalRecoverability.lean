module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.LocallyRepairableCode.CoordLocality
public import PaperLib.InformationTheory.LocallyRepairableCode.DualCheckLocality
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Reindex

import PaperLib.InformationTheory.LocallyRepairableCode.InfoLocality
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximally Recoverable Locally Repairable Codes

This module formalizes block-structured Maximally Recoverable Locally Repairable Codes
(MR-LRCs) via their two-layer parity-check matrix $H = [\mathrm{diag}(A_0, \dots, A_{g-1}) ; B]$,
correctable erasure patterns, parity-check column-independence and square-submatrix invertibility
characterizations, the all-symbol $(r - a, a + 1)_a$ locality bridge, structural redundancy of
local parity checks when $h \le (g - 1)(r - a)$, dimension and minimum-distance bounds, and
concrete positive and negative witnesses over $\mathbb{F}_3$ and $\mathbb{F}_2$.

## Main declarations

* `CodingTheory.lrcParityCheckMatrix`, `CodingTheory.lrcCode`: the block-diagonal local
  parity-check plus dense global parity-check matrix and its checked linear code.
* `TauCeti.LinearCode.IsCorrectableErasure`,
  `TauCeti.LinearCode.isCorrectableErasure_checkedBy_iff_linearIndepOn_col`,
  `TauCeti.LinearCode.isCorrectableErasure_checkedBy_finset_iff_linearIndependent`: linear erasure
  recoverability and its parity-check column-independence equivalence.
* `CodingTheory.IsLocalErasurePattern`, `CodingTheory.IsLocalErasureFinset`,
  `CodingTheory.IsBlockMRLRC`, `TauCeti.LinearCode.IsMRLRC`: canonical MR-LRC erasure patterns,
  block-structured MR-LRCs, and coordinate-partition-invariant MR-LRCs.
* `CodingTheory.isBlockMRLRC_iff_linearIndepOn_col`, `CodingTheory.isBlockMRLRC_iff_finset`,
  `CodingTheory.isBlockMRLRC_iff_isUnit_submatrix`: column-independence and square-submatrix
  invertibility / determinant characterizations of MR-LRCs, together with the local MDS
  characterization `CodingTheory.isMDS_checkedBy_of_forall_card_eq_linearIndependent`.
* `CodingTheory.hasAllSymbolLocality_lrcCode_of_puncture_ne_bot`,
  `CodingTheory.hasAllSymbolLocality_lrcCode_of_isBlockMRLRC`,
  `TauCeti.LinearCode.IsMRLRC.hasAllSymbolLocality`: the $(r - a, a + 1)_a$ all-symbol locality
  bridge.
* `CodingTheory.forall_card_eq_linearIndependent_of_forall_isLocalErasureFinset`,
  `CodingTheory.isBlockMRLRC_iff_forall_isLocalErasurePattern`: structural redundancy of local MDS
  checks under $h \le (g - 1)(r - a)$ and $a \le r$.
* `CodingTheory.finrank_lrcCode_of_isBlockMRLRC`,
  `CodingTheory.le_hammingMinDist_lrcCode_of_isBlockMRLRC`,
  `CodingTheory.hammingMinDist_lrcCode_eq_of_isBlockMRLRC_of_lt`: dimension and minimum-distance
  bounds and Singleton-type bound attainment for MR-LRCs.
* `CodingTheory.exists_isBlockMRLRC_zmod3`, `CodingTheory.exists_isMRLRC_zmod3`,
  `CodingTheory.exists_not_isBlockMRLRC_zmod2`: positive MR-LRC witness over $\mathbb{F}_3$ and
  negative witness over $\mathbb{F}_2$.

## References

* Manik Dhar, Sivakanth Gopi, *A construction of Maximally Recoverable LRCs for small number of
  local groups*, arXiv:2212.12123 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace CodingTheory

open TauCeti

/-! ### 1. Two-layer parity-check matrix and checked linear code -/

section ParityCheck

/-- Block-diagonal local parity-check plus dense global parity-check matrix
$H = [\mathrm{diag}(A_0, \dots, A_{g-1}) ; B]$ for an MR-LRC with `g` local groups of size `r`,
`a` local checks per group, and `h` global checks. -/
def lrcParityCheckMatrix {F : Type*} [Zero F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    Matrix ((Fin g × Fin a) ⊕ Fin h) (Fin g × Fin r) F :=
  Matrix.fromRows
    (Matrix.of fun (i, l) (i', j) ↦ if i = i' then A i l j else 0)
    (Matrix.of fun k (i', j) ↦ B i' k j)

/-- Definitional expansion of `CodingTheory.lrcParityCheckMatrix`. -/
theorem lrcParityCheckMatrix_def {F : Type*} [Zero F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    lrcParityCheckMatrix A B =
      Matrix.fromRows
        (Matrix.of fun (i, l) (i', j) ↦ if i = i' then A i l j else 0)
        (Matrix.of fun k (i', j) ↦ B i' k j) :=
  rfl

/-- Diagonal local-block entry of `lrcParityCheckMatrix`. -/
@[simp, grind =]
theorem lrcParityCheckMatrix_apply_inl_eq {F : Type*} [Zero F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    (i : Fin g) (l : Fin a) (j : Fin r) :
    lrcParityCheckMatrix A B (Sum.inl (i, l)) (i, j) = A i l j := by
  simp [lrcParityCheckMatrix_def]

/-- Off-diagonal local-block entry of `lrcParityCheckMatrix`. -/
@[simp, grind =]
theorem lrcParityCheckMatrix_apply_inl_ne {F : Type*} [Zero F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    {i i' : Fin g} (hii : i ≠ i') (l : Fin a) (j : Fin r) :
    lrcParityCheckMatrix A B (Sum.inl (i, l)) (i', j) = 0 := by
  simp [lrcParityCheckMatrix_def, hii]

/-- Global-block entry of `lrcParityCheckMatrix`. -/
@[simp, grind =]
theorem lrcParityCheckMatrix_apply_inr {F : Type*} [Zero F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    (k : Fin h) (i' : Fin g) (j : Fin r) :
    lrcParityCheckMatrix A B (Sum.inr k) (i', j) = B i' k j :=
  rfl

/-- Local syndrome evaluation of `lrcParityCheckMatrix A B *ᵥ x`. -/
theorem lrcParityCheckMatrix_mulVec_inl {F : Type*} [CommSemiring F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    (x : Fin g × Fin r → F) (i : Fin g) (l : Fin a) :
    (lrcParityCheckMatrix A B *ᵥ x) (Sum.inl (i, l)) =
      (A i *ᵥ fun j ↦ x (i, j)) l := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [lrcParityCheckMatrix_apply_inl_eq]
  · intro i' _ hii'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [lrcParityCheckMatrix_apply_inl_ne A B hii'.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Global syndrome evaluation of `lrcParityCheckMatrix A B *ᵥ x`. -/
theorem lrcParityCheckMatrix_mulVec_inr {F : Type*} [CommSemiring F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    (x : Fin g × Fin r → F) (k : Fin h) :
    (lrcParityCheckMatrix A B *ᵥ x) (Sum.inr k) =
      ∑ i : Fin g, (B i *ᵥ fun j ↦ x (i, j)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lrcParityCheckMatrix_apply_inr]

/-- The linear code over `F` on `Fin g × Fin r` checked by `lrcParityCheckMatrix A B`. -/
def lrcCode {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    LinearCode F (Fin g × Fin r) :=
  (lrcParityCheckMatrix A B).checkedBy

/-- Definitional expansion of `CodingTheory.lrcCode`. -/
theorem lrcCode_def {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    lrcCode A B = (lrcParityCheckMatrix A B).checkedBy :=
  rfl

/-- `lrcParityCheckMatrix A B` is a parity-check matrix for `lrcCode A B`. -/
theorem isParityCheckMatrix_lrcCode {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    (lrcCode A B).IsParityCheckMatrix (lrcParityCheckMatrix A B) :=
  Matrix.isParityCheckMatrix_checkedBy (lrcParityCheckMatrix A B)

/-- Membership characterization for `lrcCode A B` in terms of local and global syndromes. -/
@[simp, grind =]
theorem mem_lrcCode_iff {F : Type*} [Field F] {g r a h : ℕ}
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    {x : Fin g × Fin r → F} :
    x ∈ lrcCode A B ↔
      (∀ i : Fin g, A i *ᵥ (fun j ↦ x (i, j)) = 0) ∧
        ∑ i : Fin g, B i *ᵥ (fun j ↦ x (i, j)) = 0 := by
  rw [lrcCode_def, Matrix.mem_checkedBy_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ funext fun l ↦ ?_, funext fun k ↦ ?_⟩
    · simpa [lrcParityCheckMatrix_mulVec_inl] using congrFun hx (Sum.inl (i, l))
    · simpa [lrcParityCheckMatrix_mulVec_inr] using congrFun hx (Sum.inr k)
  · rintro ⟨hA, hB⟩
    funext r_idx
    rcases r_idx with ⟨i, l⟩ | k
    · simp [lrcParityCheckMatrix_mulVec_inl, hA i]
    · simp [lrcParityCheckMatrix_mulVec_inr, ← Finset.sum_apply, hB]

/-- Membership characterization for `lrcCode A B` via local checked codes `(A i).checkedBy`. -/
theorem mem_lrcCode_iff_checkedBy {F : Type*} [Field F] {g r a h : ℕ}
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    {x : Fin g × Fin r → F} :
    x ∈ lrcCode A B ↔
      (∀ i : Fin g, (fun j ↦ x (i, j)) ∈ (A i).checkedBy) ∧
        ∑ i : Fin g, B i *ᵥ (fun j ↦ x (i, j)) = 0 := by
  simp only [mem_lrcCode_iff, Matrix.mem_checkedBy_iff]

end ParityCheck

end CodingTheory

/-! ### 2. Correctable erasure patterns -/

namespace TauCeti.LinearCode

section CorrectableErasure

/-- An erasure pattern `E : Set ι` is **correctable** by a linear code `C : LinearCode F ι` if
every codeword supported inside `E` vanishes identically. -/
def IsCorrectableErasure {F ι : Type*} [Field F] (C : LinearCode F ι) (E : Set ι) : Prop :=
  ∀ c ∈ C, (∀ j ∉ E, c j = 0) → c = 0

/-- Definitional expansion of `TauCeti.LinearCode.IsCorrectableErasure`. -/
theorem isCorrectableErasure_def {F ι : Type*} [Field F] (C : LinearCode F ι) (E : Set ι) :
    IsCorrectableErasure C E = ∀ c ∈ C, (∀ j ∉ E, c j = 0) → c = 0 :=
  rfl

/-- Simp characterization of `IsCorrectableErasure`. -/
@[simp, grind =]
theorem isCorrectableErasure_iff {F ι : Type*} [Field F] {C : LinearCode F ι} {E : Set ι} :
    IsCorrectableErasure C E ↔ ∀ c ∈ C, (∀ j ∉ E, c j = 0) → c = 0 :=
  Iff.rfl

/-- Any subset of a correctable erasure pattern is correctable. -/
theorem IsCorrectableErasure.mono {F ι : Type*} [Field F] {C : LinearCode F ι}
    {E E' : Set ι} (hsub : E' ⊆ E) (h : IsCorrectableErasure C E) :
    IsCorrectableErasure C E' :=
  fun c hc hc0 ↦ h c hc fun j hj ↦ hc0 j fun hj' ↦ hj (hsub hj')

/-- Coordinate reindexing preserves erasure correctability. -/
theorem isCorrectableErasure_reindex_iff {F ι κ : Type*} [Field F] (C : LinearCode F ι)
    (e : κ ≃ ι) (E : Set ι) :
    IsCorrectableErasure (reindex C e) (e ⁻¹' E) ↔ IsCorrectableErasure C E := by
  constructor
  · intro h c hc hc0
    have hy_mem : c ∘ e ∈ reindex C e := mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩
    have hy0 : ∀ k ∉ e ⁻¹' E, (c ∘ e) k = 0 := fun k hk ↦ hc0 (e k) hk
    have hy_eq : c ∘ e = 0 := h (c ∘ e) hy_mem hy0
    funext i
    simpa using congrFun hy_eq (e.symm i)
  · intro h y hy hy0
    rcases mem_reindex.mp hy with ⟨c, hc, hce⟩
    have hc0 : ∀ i ∉ E, c i = 0 := fun i hi ↦ by
      have hk : e.symm i ∉ e ⁻¹' E := by simpa using hi
      have hy_eq0 : y (e.symm i) = 0 := hy0 (e.symm i) hk
      rwa [← hce (e.symm i), e.apply_symm_apply] at hy_eq0
    have hc_eq : c = 0 := h c hc hc0
    funext k
    rw [← hce k, hc_eq]
    rfl

/-- Transfer of `IsCorrectableErasure` along a coordinate equivalence. -/
theorem IsCorrectableErasure.reindex {F ι κ : Type*} [Field F] {C : LinearCode F ι}
    {E : Set ι} (h : IsCorrectableErasure C E) (e : κ ≃ ι) :
    IsCorrectableErasure (reindex C e) (e ⁻¹' E) :=
  (isCorrectableErasure_reindex_iff C e E).mpr h

/-- For a parity-check matrix `H`, an erasure set `E` is correctable by `H.checkedBy` if and
only if the columns of `H` indexed by `E` are linearly independent over `F`. -/
theorem isCorrectableErasure_checkedBy_iff_linearIndepOn_col
    {F ι ρ : Type*} [Field F] [Fintype ι] (H : Matrix ρ ι F) (E : Set ι) :
    IsCorrectableErasure H.checkedBy E ↔ LinearIndepOn F H.col E := by
  classical
  constructor
  · intro h
    rw [linearIndepOn_iff']
    intro t g ht hsum j hjt
    let c : ι → F := fun i ↦ if i ∈ t then g i else 0
    have hc_mem : c ∈ H.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      funext r
      have hsum_r : (∑ i ∈ t, g i • H.col i) r = 0 := congrFun hsum r
      rw [Finset.sum_apply] at hsum_r
      rw [Pi.zero_apply, Matrix.mulVec_apply, ← hsum_r]
      simp only [dotProduct, Matrix.row_apply]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ t)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [c, hi, mul_comm]
      · intro i _ hit
        simp [c, hit]
    have hc_zero : ∀ i ∉ E, c i = 0 := fun i hi ↦ by
      have hit : i ∉ t := fun hit ↦ hi (ht hit)
      simp [c, hit]
    have hc0 : c = 0 := h c hc_mem hc_zero
    simpa [c, hjt] using congrFun hc0 j
  · intro hli c hc hc0
    rw [Matrix.mem_checkedBy_iff] at hc
    rw [linearIndepOn_iff'] at hli
    let t : Finset ι := Finset.univ.filter fun i ↦ c i ≠ 0
    have ht : (t : Set ι) ⊆ E := by
      intro i hi
      simp only [Finset.mem_coe, t, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiE
      exact hi (hc0 i hiE)
    have hsum : ∑ i ∈ t, c i • H.col i = 0 := by
      funext r
      rw [Finset.sum_apply]
      have hcr : (H *ᵥ c) r = 0 := congrFun hc r
      rw [Matrix.mulVec_apply] at hcr
      rw [Pi.zero_apply, ← hcr]
      simp only [dotProduct, Matrix.row_apply]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ t)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      · intro i _ hit
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hit
        simp [hit]
    funext i
    by_cases hci : c i = 0
    · exact hci
    · have hit : i ∈ t := by simp [t, hci]
      exact hli t c ht hsum i hit

/-- Finset formulation of `isCorrectableErasure_checkedBy_iff_linearIndepOn_col`. -/
theorem isCorrectableErasure_checkedBy_finset_iff_linearIndependent
    {F ι ρ : Type*} [Field F] [Fintype ι] (H : Matrix ρ ι F) (E : Finset ι) :
    IsCorrectableErasure H.checkedBy (E : Set ι) ↔
      LinearIndependent F (fun j : E ↦ H.col j) :=
  isCorrectableErasure_checkedBy_iff_linearIndepOn_col H (E : Set ι)

/-- Parity-check matrix column-independence criterion for erasure correctability. -/
theorem isCorrectableErasure_iff_linearIndepOn_col_of_isParityCheckMatrix
    {F ι ρ : Type*} [Field F] [Fintype ι] {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (E : Set ι) :
    IsCorrectableErasure C E ↔ LinearIndepOn F H.col E := by
  rw [LinearCode.isParityCheckMatrix_def] at hH
  subst hH
  exact isCorrectableErasure_checkedBy_iff_linearIndepOn_col H E

end CorrectableErasure

end TauCeti.LinearCode

/-! ### 3. Local erasure patterns and MR-LRC predicates -/

namespace CodingTheory

open TauCeti TauCeti.LinearCode

section MRLRCDefs

/-- A coordinate subset `E : Set (Fin g × Fin r)` is a **local erasure pattern** for parameters
`(g, r, a, h)` if `|E| = g * a + h` and every local group `i : Fin g` contains at least `a`
erased coordinates. -/
def IsLocalErasurePattern (g r a h : ℕ) (E : Set (Fin g × Fin r)) : Prop :=
  E.ncard = g * a + h ∧ ∀ i : Fin g, a ≤ {j : Fin r | (i, j) ∈ E}.ncard

/-- Definitional expansion of `CodingTheory.IsLocalErasurePattern`. -/
theorem isLocalErasurePattern_def (g r a h : ℕ) (E : Set (Fin g × Fin r)) :
    IsLocalErasurePattern g r a h E =
      (E.ncard = g * a + h ∧ ∀ i : Fin g, a ≤ {j : Fin r | (i, j) ∈ E}.ncard) :=
  rfl

/-- Simp characterization of `IsLocalErasurePattern`. -/
@[simp, grind =]
theorem isLocalErasurePattern_iff {g r a h : ℕ} {E : Set (Fin g × Fin r)} :
    IsLocalErasurePattern g r a h E ↔
      E.ncard = g * a + h ∧ ∀ i : Fin g, a ≤ {j : Fin r | (i, j) ∈ E}.ncard :=
  Iff.rfl

/-- Finset formulation of `IsLocalErasurePattern`. -/
def IsLocalErasureFinset (g r a h : ℕ) (E : Finset (Fin g × Fin r)) : Prop :=
  E.card = g * a + h ∧ ∀ i : Fin g, a ≤ (Finset.univ.filter fun j ↦ (i, j) ∈ E).card

/-- Definitional expansion of `CodingTheory.IsLocalErasureFinset`. -/
theorem isLocalErasureFinset_def (g r a h : ℕ) (E : Finset (Fin g × Fin r)) :
    IsLocalErasureFinset g r a h E =
      (E.card = g * a + h ∧ ∀ i : Fin g, a ≤ (Finset.univ.filter fun j ↦ (i, j) ∈ E).card) :=
  rfl

/-- Simp characterization of `IsLocalErasureFinset`. -/
@[simp, grind =]
theorem isLocalErasureFinset_iff {g r a h : ℕ} {E : Finset (Fin g × Fin r)} :
    IsLocalErasureFinset g r a h E ↔
      E.card = g * a + h ∧ ∀ i : Fin g, a ≤ (Finset.univ.filter fun j ↦ (i, j) ∈ E).card :=
  Iff.rfl

/-- Coercing a `Finset` to a `Set` identifies `IsLocalErasurePattern` with
`IsLocalErasureFinset`. -/
theorem isLocalErasurePattern_coe_iff (g r a h : ℕ) (E : Finset (Fin g × Fin r)) :
    IsLocalErasurePattern g r a h (E : Set (Fin g × Fin r)) ↔ IsLocalErasureFinset g r a h E := by
  rw [isLocalErasurePattern_iff, isLocalErasureFinset_iff, Set.ncard_coe_finset]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hset : {j : Fin r | (i, j) ∈ (E : Set (Fin g × Fin r))} =
      ((Finset.univ.filter fun j : Fin r ↦ (i, j) ∈ E) : Set (Fin r)) := by
    ext j
    simp
  rw [hset, Set.ncard_coe_finset]

/-- A pair `(A, B)` of local and global parity-check matrices defines a **block-structured
Maximally Recoverable Locally Repairable Code (MR-LRC)** if every `a`-element erasure in each
local code `(A i).checkedBy` is correctable and every local erasure pattern `E` is correctable by
`lrcCode A B`. -/
def IsBlockMRLRC {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) : Prop :=
  (∀ i : Fin g, ∀ S : Set (Fin r), S.ncard = a → IsCorrectableErasure (A i).checkedBy S) ∧
    (∀ E : Set (Fin g × Fin r), IsLocalErasurePattern g r a h E →
      IsCorrectableErasure (lrcCode A B) E)

/-- Definitional expansion of `CodingTheory.IsBlockMRLRC`. -/
theorem isBlockMRLRC_def {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    IsBlockMRLRC A B =
      ((∀ i : Fin g, ∀ S : Set (Fin r), S.ncard = a → IsCorrectableErasure (A i).checkedBy S) ∧
        (∀ E : Set (Fin g × Fin r), IsLocalErasurePattern g r a h E →
          IsCorrectableErasure (lrcCode A B) E)) :=
  rfl

/-- Simp characterization of `IsBlockMRLRC`. -/
@[simp, grind =]
theorem isBlockMRLRC_iff {F : Type*} [Field F] {g r a h : ℕ}
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F} :
    IsBlockMRLRC A B ↔
      (∀ i : Fin g, ∀ S : Set (Fin r), S.ncard = a → IsCorrectableErasure (A i).checkedBy S) ∧
        (∀ E : Set (Fin g × Fin r), IsLocalErasurePattern g r a h E →
          IsCorrectableErasure (lrcCode A B) E) :=
  Iff.rfl

end MRLRCDefs
end CodingTheory

namespace TauCeti.LinearCode
open CodingTheory
section MRLRC

/-- A linear code `C : LinearCode F ι` is a **Maximally Recoverable Locally Repairable Code
(MR-LRC)** with parameters `(g, r, a, h)` if it is coordinate-equivalent to `lrcCode A B` for some
block-structured MR-LRC `(A, B)`. -/
def IsMRLRC {F ι : Type*} [Field F] (C : LinearCode F ι) (g r a h : ℕ) : Prop :=
  ∃ (e : ι ≃ Fin g × Fin r) (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F),
    C = reindex (lrcCode A B) e ∧ IsBlockMRLRC A B

/-- Definitional expansion of `TauCeti.LinearCode.IsMRLRC`. -/
theorem isMRLRC_def {F ι : Type*} [Field F] (C : LinearCode F ι) (g r a h : ℕ) :
    IsMRLRC C g r a h =
      ∃ (e : ι ≃ Fin g × Fin r) (A : Fin g → Matrix (Fin a) (Fin r) F)
        (B : Fin g → Matrix (Fin h) (Fin r) F),
        C = reindex (lrcCode A B) e ∧ IsBlockMRLRC A B :=
  rfl

/-- Simp characterization of `IsMRLRC`. -/
@[simp, grind =]
theorem isMRLRC_iff {F ι : Type*} [Field F] {C : LinearCode F ι} {g r a h : ℕ} :
    IsMRLRC C g r a h ↔
      ∃ (e : ι ≃ Fin g × Fin r) (A : Fin g → Matrix (Fin a) (Fin r) F)
        (B : Fin g → Matrix (Fin h) (Fin r) F),
        C = reindex (lrcCode A B) e ∧ IsBlockMRLRC A B :=
  Iff.rfl

/-- Coordinate reindexing preserves `IsMRLRC`. -/
theorem IsMRLRC.reindex {F ι κ : Type*} [Field F] {C : LinearCode F ι} {g r a h : ℕ}
    (hMR : IsMRLRC C g r a h) (e : κ ≃ ι) :
    IsMRLRC (TauCeti.reindex C e) g r a h := by
  rcases hMR with ⟨e₀, A, B, rfl, hAB⟩
  exact ⟨e.trans e₀, A, B, reindex_reindex _ _ _, hAB⟩

/-- Coordinate reindexing invariance for `IsMRLRC`. -/
theorem isMRLRC_reindex_iff {F ι κ : Type*} [Field F] (C : LinearCode F ι) (e : κ ≃ ι)
    (g r a h : ℕ) :
    IsMRLRC (TauCeti.reindex C e) g r a h ↔ IsMRLRC C g r a h := by
  refine ⟨fun hMR ↦ ?_, fun hMR ↦ hMR.reindex e⟩
  have h' := hMR.reindex e.symm
  rwa [reindex_reindex, Equiv.symm_trans_self, reindex_refl] at h'

end MRLRC
end TauCeti.LinearCode

namespace CodingTheory
open TauCeti TauCeti.LinearCode

/-- Every block-structured MR-LRC `lrcCode A B` satisfies `IsMRLRC`. -/
theorem IsBlockMRLRC.isMRLRC {F : Type*} [Field F] {g r a h : ℕ}
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsBlockMRLRC A B) :
    IsMRLRC (lrcCode A B) g r a h :=
  ⟨Equiv.refl _, A, B, (reindex_refl _).symm, hMR⟩

/-! ### 4. Parity-check column and square-submatrix characterizations -/

section Characterization

/-- **Parity-check column-independence characterization of MR-LRCs** (`Set` form):
`(A, B)` defines a block-structured MR-LRC if and only if every `a`-element column subset of each
`A i` is linearly independent and every local erasure pattern `E` indexes linearly independent
columns of `lrcParityCheckMatrix A B`. -/
theorem isBlockMRLRC_iff_linearIndepOn_col {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    IsBlockMRLRC A B ↔
      (∀ i : Fin g, ∀ S : Set (Fin r), S.ncard = a → LinearIndepOn F (A i).col S) ∧
        (∀ E : Set (Fin g × Fin r), IsLocalErasurePattern g r a h E →
          LinearIndepOn F (lrcParityCheckMatrix A B).col E) := by
  rw [isBlockMRLRC_iff, lrcCode_def]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ forall₂_congr fun S _ ↦ ?_
    exact isCorrectableErasure_checkedBy_iff_linearIndepOn_col (A i) S
  · refine forall₂_congr fun E _ ↦ ?_
    exact isCorrectableErasure_checkedBy_iff_linearIndepOn_col (lrcParityCheckMatrix A B) E

/-- **Parity-check column-independence characterization of MR-LRCs** (`Finset` form). -/
theorem isBlockMRLRC_iff_finset {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    IsBlockMRLRC A B ↔
      (∀ i : Fin g, ∀ S : Finset (Fin r), S.card = a →
        LinearIndependent F (fun j : S ↦ (A i).col j)) ∧
      (∀ E : Finset (Fin g × Fin r), IsLocalErasureFinset g r a h E →
        LinearIndependent F (fun e : E ↦ (lrcParityCheckMatrix A B).col e)) := by
  classical
  rw [isBlockMRLRC_iff_linearIndepOn_col]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ⟨fun hA S hS ↦ ?_, fun hA S hS ↦ ?_⟩
    · exact hA (S : Set (Fin r)) (by rwa [Set.ncard_coe_finset])
    · have hli : LinearIndepOn F (A i).col (S.toFinset : Set (Fin r)) :=
        hA S.toFinset (by rwa [← Set.ncard_eq_toFinset_card'])
      rwa [Set.coe_toFinset] at hli
  · refine ⟨fun hGlob E hE ↦ ?_, fun hGlob E hE ↦ ?_⟩
    · exact hGlob (E : Set (Fin g × Fin r)) ((isLocalErasurePattern_coe_iff g r a h E).mpr hE)
    · have hEF : IsLocalErasureFinset g r a h E.toFinset := by
        rw [← isLocalErasurePattern_coe_iff, Set.coe_toFinset]
        exact hE
      have hli : LinearIndepOn F (lrcParityCheckMatrix A B).col
          (E.toFinset : Set (Fin g × Fin r)) := hGlob E.toFinset hEF
      rwa [Set.coe_toFinset] at hli

/-- Canonical equivalence identifying the `(Fin g × Fin a) ⊕ Fin h` row index type of
`lrcParityCheckMatrix` with `Fin (g * a + h)`. -/
def lrcRowEquiv (g a h : ℕ) : (Fin g × Fin a) ⊕ Fin h ≃ Fin (g * a + h) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin h))).trans finSumFinEquiv

private theorem linearIndependent_col_submatrix_iff_isUnit
    {F ρ σ ι : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (H : Matrix ρ ι F) {E : Finset ι} (eRow : ρ ≃ σ) (eCol : σ ≃ E) :
    LinearIndependent F (fun x : E ↦ H.col x) ↔
      IsUnit (H.submatrix eRow.symm (fun k ↦ (eCol k).val)) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit, ← linearIndependent_equiv eCol]
  have hcol : (H.submatrix eRow.symm (fun k ↦ (eCol k).val)).col =
      fun k : σ ↦ (H.col (eCol k).val) ∘ eRow.symm := by
    funext k r
    rfl
  rw [hcol, Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  refine forall_congr' fun g ↦ ⟨fun hg hsum k ↦ hg ?_ k, fun hg hsum k ↦ hg ?_ k⟩
  · funext s
    simpa [Finset.sum_apply] using congrFun hsum (eRow s)
  · funext r
    simpa [Finset.sum_apply] using congrFun hsum (eRow.symm r)

/-- Square-submatrix invertibility characterization of column independence on a `(g * a + h)`-set
enumerated by `e : Fin (g * a + h) ≃ E`. -/
theorem linearIndependent_col_lrcParityCheckMatrix_iff_isUnit
    {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    {E : Finset (Fin g × Fin r)} (e : Fin (g * a + h) ≃ E) :
    LinearIndependent F (fun x : E ↦ (lrcParityCheckMatrix A B).col x) ↔
      IsUnit ((lrcParityCheckMatrix A B).submatrix
        (lrcRowEquiv g a h).symm (fun k ↦ (e k).val)) :=
  linearIndependent_col_submatrix_iff_isUnit (lrcParityCheckMatrix A B) (lrcRowEquiv g a h) e

/-- Determinant characterization of column independence on a `(g * a + h)`-set enumerated by
`e : Fin (g * a + h) ≃ E`. -/
theorem linearIndependent_col_lrcParityCheckMatrix_iff_det_ne_zero
    {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    {E : Finset (Fin g × Fin r)} (e : Fin (g * a + h) ≃ E) :
    LinearIndependent F (fun x : E ↦ (lrcParityCheckMatrix A B).col x) ↔
      ((lrcParityCheckMatrix A B).submatrix
        (lrcRowEquiv g a h).symm (fun k ↦ (e k).val)).det ≠ 0 := by
  rw [linearIndependent_col_lrcParityCheckMatrix_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Square-submatrix invertibility characterization of column independence when `E` is indexed
directly by `(Fin g × Fin a) ⊕ Fin h`. -/
theorem linearIndependent_col_lrcParityCheckMatrix_iff_isUnit_id
    {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    {E : Finset (Fin g × Fin r)} (e : (Fin g × Fin a) ⊕ Fin h ≃ E) :
    LinearIndependent F (fun x : E ↦ (lrcParityCheckMatrix A B).col x) ↔
      IsUnit ((lrcParityCheckMatrix A B).submatrix id (fun k ↦ (e k).val)) :=
  linearIndependent_col_submatrix_iff_isUnit (lrcParityCheckMatrix A B) (Equiv.refl _) e

/-- Square-submatrix invertibility characterization of `IsBlockMRLRC`. -/
theorem isBlockMRLRC_iff_isUnit_submatrix {F : Type*} [Field F] {g r a h : ℕ}
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    IsBlockMRLRC A B ↔
      (∀ i : Fin g, ∀ S : Finset (Fin r), ∀ eS : Fin a ≃ S,
        IsUnit ((A i).submatrix id (fun l ↦ (eS l).val))) ∧
      (∀ E : Finset (Fin g × Fin r), IsLocalErasureFinset g r a h E →
        ∀ e : Fin (g * a + h) ≃ E,
          IsUnit ((lrcParityCheckMatrix A B).submatrix
            (lrcRowEquiv g a h).symm (fun k ↦ (e k).val))) := by
  rw [isBlockMRLRC_iff_finset]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ⟨fun hA S eS ↦ ?_, fun hA S hS ↦ ?_⟩
    · have hScard : S.card = a := by
        simpa using (Fintype.card_congr eS).symm
      exact (linearIndependent_col_submatrix_iff_isUnit (A i) (Equiv.refl _) eS).mp (hA S hScard)
    · have hcard : Fintype.card (Fin a) = Fintype.card S := by simp [hS]
      let eS : Fin a ≃ S := Fintype.equivOfCardEq hcard
      exact (linearIndependent_col_submatrix_iff_isUnit (A i) (Equiv.refl _) eS).mpr (hA S eS)
  · refine ⟨fun hGlob E hE e ↦ ?_, fun hGlob E hE ↦ ?_⟩
    · exact (linearIndependent_col_lrcParityCheckMatrix_iff_isUnit A B e).mp (hGlob E hE)
    · have hcard : Fintype.card (Fin (g * a + h)) = Fintype.card E := by simp [hE.1]
      let e : Fin (g * a + h) ≃ E := Fintype.equivOfCardEq hcard
      exact (linearIndependent_col_lrcParityCheckMatrix_iff_isUnit A B e).mpr (hGlob E hE e)

private lemma rank_eq_of_forall_card_eq_linearIndependent
    {F : Type*} [Field F] {r a : ℕ} (ha : a ≤ r)
    {M : Matrix (Fin a) (Fin r) F}
    (hM : ∀ S : Finset (Fin r), S.card = a → LinearIndependent F (fun j : S ↦ M.col j)) :
    M.rank = a := by
  have hle_univ : a ≤ (Finset.univ : Finset (Fin r)).card := by simp [ha]
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle_univ
  have hli := hM S hScard
  have hlow : a ≤ M.rank := by
    have hcard : Fintype.card S =
        Module.finrank F ↥(Submodule.span F (Set.range fun j : S ↦ M.col j)) := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank]
    rw [Fintype.card_coe, hScard] at hcard
    rw [← Matrix.finrank_span_range_col]
    refine hcard.trans_le (Submodule.finrank_mono (R := F) (Submodule.span_le.mpr ?_))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.val, rfl⟩
  have hhigh : M.rank ≤ a := M.rank_le_height
  omega

/-- When `1 ≤ a` and `a < r`, `a`-wise column independence of `A i` implies that `(A i).checkedBy`
is Maximum Distance Separable (`IsMDS`). -/
theorem isMDS_checkedBy_of_forall_card_eq_linearIndependent
    {F : Type*} [Field F] [DecidableEq F] {g r a : ℕ}
    (ha1 : 1 ≤ a) (har : a < r)
    {A : Fin g → Matrix (Fin a) (Fin r) F}
    (hA : ∀ i : Fin g, ∀ S : Finset (Fin r), S.card = a →
      LinearIndependent F (fun j : S ↦ (A i).col j))
    (i : Fin g) :
    IsMDS (A i).checkedBy := by
  classical
  have hrk : (A i).rank = a := rank_eq_of_forall_card_eq_linearIndependent har.le (hA i)
  have hdim : Module.finrank F (A i).checkedBy = r - a := by
    rw [Matrix.finrank_checkedBy, Fintype.card_fin, hrk]
  have hne : (A i).checkedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hne
    (Matrix.isParityCheckMatrix_checkedBy (A i)), Fintype.card_fin, hdim]
  intro t ht
  have ht' : t.toFinset.card = a := by
    rw [← Set.ncard_eq_toFinset_card']
    omega
  have hli : LinearIndepOn F (A i).col (t.toFinset : Set (Fin r)) := hA i t.toFinset ht'
  rwa [Set.coe_toFinset] at hli

/-- When `a < r` and each local parity-check matrix `A i` has linearly independent rows,
`a`-wise column independence of `A i` is equivalent to `(A i).checkedBy` being MDS. -/
theorem forall_card_eq_linearIndependent_iff_isMDS_of_linearIndependent_row
    {F : Type*} [Field F] [DecidableEq F] {g r a : ℕ}
    (har : a < r)
    {A : Fin g → Matrix (Fin a) (Fin r) F}
    (hrow : ∀ i : Fin g, LinearIndependent F (A i).row) :
    (∀ i : Fin g, ∀ S : Finset (Fin r), S.card = a →
      LinearIndependent F (fun j : S ↦ (A i).col j)) ↔
    (∀ i : Fin g, IsMDS (A i).checkedBy) := by
  classical
  refine forall_congr' fun i ↦ ?_
  have hrk : (A i).rank = a := by
    rw [(hrow i).rank_matrix, Fintype.card_fin]
  have hdim : Module.finrank F (A i).checkedBy = r - a := by
    rw [Matrix.finrank_checkedBy, Fintype.card_fin, hrk]
  have hne : (A i).checkedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hne
    (Matrix.isParityCheckMatrix_checkedBy (A i)), Fintype.card_fin, hdim]
  have hsub : r - (r - a) = a := by omega
  rw [hsub]
  constructor
  · intro hA S hS
    have hli : LinearIndepOn F (A i).col (S.toFinset : Set (Fin r)) :=
      hA S.toFinset (by rwa [← Set.ncard_eq_toFinset_card'])
    rwa [Set.coe_toFinset] at hli
  · intro hMDS S hS
    exact hMDS (S : Set (Fin r)) (by rwa [Set.ncard_coe_finset])

end Characterization

/-! ### 5. All-symbol locality bridge and structural redundancy -/

section LocalityAndRedundancy

/-- Helper splitting `Fin r` into a low subset of size `a` and a high subset of size `r - a`, and
picking `m` extra coordinates in `G ×ˢ T_high`. -/
private lemma exists_group_balanced_finset {g r a m : ℕ} (ha : a ≤ r) (G : Finset (Fin g))
    (hm : m ≤ G.card * (r - a)) :
    ∃ E : Finset (Fin g × Fin r),
      E.card = G.card * a + m ∧
      (∀ p ∈ E, p.1 ∈ G) ∧
      (∀ i ∈ G, a ≤ (Finset.univ.filter fun j ↦ (i, j) ∈ E).card) := by
  let T_low : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ j.val < a
  let T_high : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ a ≤ j.val
  have hT_low_card : T_low.card = a := by
    have himg : T_low = Finset.univ.image (Fin.castLE ha) := by
      ext j
      simp only [T_low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, ?_⟩
      rintro ⟨k, rfl⟩
      exact k.isLt
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective ha), Finset.card_univ,
      Fintype.card_fin]
  have hT_disj : Disjoint T_low T_high := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [T_low, T_high, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  have hT_union : T_low ∪ T_high = Finset.univ := by
    ext j
    simp only [T_low, T_high, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hT_high_card : T_high.card = r - a := by
    have hsum := Finset.card_union_of_disjoint hT_disj
    rw [hT_union, Finset.card_univ, Fintype.card_fin, hT_low_card] at hsum
    omega
  let E_base : Finset (Fin g × Fin r) := G ×ˢ T_low
  let E_pool : Finset (Fin g × Fin r) := G ×ˢ T_high
  have hE_base_card : E_base.card = G.card * a := by
    rw [Finset.card_product, hT_low_card]
  have hE_pool_card : E_pool.card = G.card * (r - a) := by
    rw [Finset.card_product, hT_high_card]
  obtain ⟨E_extra, hE_extra_sub, hE_extra_card⟩ :=
    Finset.exists_subset_card_eq (hm.trans hE_pool_card.symm.le)
  let E : Finset (Fin g × Fin r) := E_base ∪ E_extra
  have hdisj : Disjoint E_base E_extra := by
    refine Finset.disjoint_of_subset_right hE_extra_sub ?_
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hT_disj (Finset.mem_product.mp hp1).2
      (Finset.mem_product.mp hp2).2
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hE_base_card, hE_extra_card]
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_product.mp hp).1
    · exact (Finset.mem_product.mp (hE_extra_sub hp)).1
  · intro i hiG
    have hsub : T_low ⊆ Finset.univ.filter fun j ↦ (i, j) ∈ E := fun j hj ↦ by
      simp [E, E_base, hiG, hj]
    exact hT_low_card.symm.le.trans (Finset.card_le_card hsub)

/-- Helper constructing a local erasure finset `E` of size `g * a + h` whose `i`-th group slice is
precisely `S`. -/
private lemma exists_isLocalErasureFinset_slice_eq {g r a h : ℕ}
    (ha : a ≤ r) (hh : h ≤ (g - 1) * (r - a)) (i : Fin g)
    {S : Finset (Fin r)} (hS : S.card = a) :
    ∃ E : Finset (Fin g × Fin r),
      IsLocalErasureFinset g r a h E ∧ ∀ j : Fin r, (i, j) ∈ E ↔ j ∈ S := by
  have hg1 : 1 ≤ g := Nat.succ_le_of_lt i.pos
  let G_other : Finset (Fin g) := Finset.univ.erase i
  have hG_card : G_other.card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  obtain ⟨E_rest, hE_rest_card, hE_rest_G, hE_rest_low⟩ :=
    exists_group_balanced_finset (m := h) ha G_other (by rw [hG_card]; exact hh)
  rw [hG_card] at hE_rest_card
  let E_i : Finset (Fin g × Fin r) := S.image fun j ↦ (i, j)
  have hE_i_card : E_i.card = a := by
    rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ (Prod.mk.inj hEq).2), hS]
  have hdisj : Disjoint E_i E_rest := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
    exact (Finset.mem_erase.mp (hE_rest_G (i, j) hp2)).1 rfl
  let E : Finset (Fin g × Fin r) := E_i ∪ E_rest
  refine ⟨E, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hE_i_card, hE_rest_card]
    have hmul : a + (g - 1) * a = g * a := by
      have hg : 1 + (g - 1) = g := by omega
      calc a + (g - 1) * a = (1 + (g - 1)) * a := by ring
        _ = g * a := by rw [hg]
    omega
  · intro i'
    by_cases hii' : i' = i
    · subst hii'
      have hsub : S ⊆ Finset.univ.filter fun j ↦ (i', j) ∈ E := fun j hj ↦ by
        simp [E, E_i, hj]
      exact hS.symm.le.trans (Finset.card_le_card hsub)
    · have hi'G : i' ∈ G_other := Finset.mem_erase.mpr ⟨hii', Finset.mem_univ i'⟩
      have hsub : (Finset.univ.filter fun j ↦ (i', j) ∈ E_rest) ⊆
          Finset.univ.filter fun j ↦ (i', j) ∈ E := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, Finset.mem_union] at hj ⊢
        exact Or.inr hj
      exact (hE_rest_low i' hi'G).trans (Finset.card_le_card hsub)
  · intro j
    constructor
    · intro hj
      rcases Finset.mem_union.mp hj with hj | hj
      · rcases Finset.mem_image.mp hj with ⟨j', hj', hEq⟩
        exact (Prod.mk.inj hEq).2 ▸ hj'
      · exact absurd rfl (Finset.mem_erase.mp (hE_rest_G (i, j) hj)).1
    · intro hj
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)

private lemma le_hammingMinDist_local_checkedBy
    {F : Type*} [Field F] [DecidableEq F] {r a : ℕ}
    (ha1 : 1 ≤ a) (har : a < r) {M : Matrix (Fin a) (Fin r) F}
    (hM : ∀ S : Finset (Fin r), S.card = a → LinearIndependent F (fun j : S ↦ M.col j))
    (hne : M.checkedBy ≠ ⊥) :
    a + 1 ≤ (M.checkedBy : Set (Fin r → F)).hammingMinDist := by
  rw [LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hne
    (Matrix.isParityCheckMatrix_checkedBy M) (by omega)]
  intro T hT
  have hT_le : T.card ≤ a := by omega
  have hle_univ : a ≤ (Finset.univ : Finset (Fin r)).card := by simp [har.le]
  obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq hT_le hle_univ
  exact (hM S hScard).comp (fun x : T ↦ ⟨x.val, hTS x.property⟩)
    fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : S ↦ z.val) hxy)

private lemma le_hammingMinDist_puncture_lrcCode
    {F : Type*} [Field F] [DecidableEq F] {g r a h : ℕ}
    (ha1 : 1 ≤ a) (har : a < r)
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    (hA : ∀ i : Fin g, ∀ S : Finset (Fin r), S.card = a →
      LinearIndependent F (fun j : S ↦ (A i).col j))
    (i : Fin g)
    (hne : puncture (lrcCode A B)
      ((Finset.univ.image fun j : Fin r ↦ (i, j) : Finset (Fin g × Fin r)) :
        Set (Fin g × Fin r)) ≠ ⊥) :
    a + 1 ≤ (puncture (lrcCode A B)
      ((Finset.univ.image fun j : Fin r ↦ (i, j) : Finset (Fin g × Fin r)) :
        Set (Fin g × Fin r)) :
      Set (↥((Finset.univ.image fun j : Fin r ↦ (i, j) : Finset (Fin g × Fin r)) :
        Set (Fin g × Fin r)) → F)).hammingMinDist := by
  let S_i : Finset (Fin g × Fin r) := Finset.univ.image fun j : Fin r ↦ (i, j)
  have hne_add : (puncture (lrcCode A B) (S_i : Set (Fin g × Fin r))).toAddSubgroup ≠ ⊥ :=
    fun hbot ↦ hne (Submodule.toAddSubgroup_injective (by simpa using hbot))
  change a + 1 ≤
    ((puncture (lrcCode A B) (S_i : Set (Fin g × Fin r))).toAddSubgroup :
      Set (↥(S_i : Set (Fin g × Fin r)) → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
  intro y hy hy0
  rcases mem_puncture.mp hy with ⟨c, hc, hcy⟩
  let w : Fin r → F := fun j ↦ c (i, j)
  have hw_mem : w ∈ (A i).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    exact (mem_lrcCode_iff.mp hc).1 i
  have hw0 : w ≠ 0 := by
    intro hw
    apply hy0
    funext ⟨p, hp⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨j, _, rfl⟩
    rw [← hcy ⟨(i, j), hp⟩]
    exact congrFun hw j
  have hAi_ne : (A i).checkedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hw_mem
    exact hw0 hw_mem
  have hnorm_w : a + 1 ≤ hammingNorm w :=
    (le_hammingMinDist_local_checkedBy ha1 har (hA i) hAi_ne).trans
      (Set.hammingMinDist_le_hammingNorm (A i).checkedBy.zero_mem hw_mem hw0)
  have hnorm_eq : hammingNorm y = hammingNorm w := by
    let eS : Fin r ≃ ↥(S_i : Set (Fin g × Fin r)) :=
      { toFun := fun j ↦
          ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
        invFun := fun p ↦ p.val.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨p, hp⟩ ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨j, _, rfl⟩
          rfl }
    simp only [hammingNorm]
    refine Finset.card_bij (fun p _ ↦ eS.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change c (i, p.val.2) ≠ 0
      rcases Finset.mem_image.mp (Finset.mem_coe.mp p.property) with ⟨j, _, hj⟩
      have h1 : (i, p.val.2) = p.val := by rw [← hj]
      rw [h1, hcy p]
      exact hp
    · intro _ _ _ _ hEq
      exact eS.symm.injective hEq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨eS j, ?_, eS.symm_apply_apply j⟩
      rw [← hcy (eS j)]
      exact hj
  omega

/-- **All-symbol locality bridge (non-degenerate local slices)**: when `1 ≤ a`, `a < r`, every
`a`-subset of columns of each `A i` is linearly independent, and no local repair group punctures
`lrcCode A B` to `⊥`, `lrcCode A B` has all-symbol `(r - a, a + 1)_a` locality. -/
theorem hasAllSymbolLocality_lrcCode_of_puncture_ne_bot
    {F : Type*} [Field F] [DecidableEq F] {g r a h : ℕ}
    (ha1 : 1 ≤ a) (har : a < r)
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    (hA : ∀ i : Fin g, ∀ S : Finset (Fin r), S.card = a →
      LinearIndependent F (fun j : S ↦ (A i).col j))
    (hne : ∀ i : Fin g,
      puncture (lrcCode A B)
        ((Finset.univ.image fun j : Fin r ↦ (i, j) : Finset (Fin g × Fin r)) :
          Set (Fin g × Fin r)) ≠ ⊥) :
    HasAllSymbolLocality (lrcCode A B) (r - a) (a + 1) := by
  rw [hasAllSymbolLocality_iff]
  rintro ⟨i, j₀⟩
  rw [hasCoordLocality_iff]
  let S_i : Finset (Fin g × Fin r) := Finset.univ.image fun j : Fin r ↦ (i, j)
  refine ⟨S_i, Finset.mem_image_of_mem _ (Finset.mem_univ j₀), ?_, ?_⟩
  · have hcard : S_i.card = r := by
      rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ (Prod.mk.inj hEq).2),
        Finset.card_univ, Fintype.card_fin]
    omega
  · exact le_hammingMinDist_puncture_lrcCode ha1 har A B hA i (hne i)

/-- **Structural redundancy of local parity checks**: when `a ≤ r` and `h ≤ (g - 1) * (r - a)`,
linear independence of the columns of `lrcParityCheckMatrix A B` on every local erasure pattern `E`
automatically implies `a`-wise column independence of every local parity-check matrix `A i`. -/
theorem forall_card_eq_linearIndependent_of_forall_isLocalErasureFinset
    {F : Type*} [Field F] {g r a h : ℕ}
    (ha : a ≤ r) (hh : h ≤ (g - 1) * (r - a))
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F)
    (hGlob : ∀ E : Finset (Fin g × Fin r), IsLocalErasureFinset g r a h E →
      LinearIndependent F (fun e : E ↦ (lrcParityCheckMatrix A B).col e)) :
    ∀ i : Fin g, ∀ S : Finset (Fin r), S.card = a →
      LinearIndependent F (fun j : S ↦ (A i).col j) := by
  classical
  intro i S hS
  have hcardS : Fintype.card (Fin a) = Fintype.card S := by simp [hS]
  let eS : Fin a ≃ S := Fintype.equivOfCardEq hcardS
  let P : Matrix (Fin a) (Fin a) F := (A i).submatrix id (fun l ↦ (eS l).val)
  rw [linearIndependent_col_submatrix_iff_isUnit (A i) (Equiv.refl _) eS,
    ← Matrix.linearIndependent_row_iff_isUnit]
  by_contra hdepP
  rw [Fintype.not_linearIndependent_iff] at hdepP
  rcases hdepP with ⟨u, hu_sum, l₀, hul₀⟩
  have huS : ∀ j ∈ S, ∑ l : Fin a, u l * A i l j = 0 := by
    intro j hj
    let l_idx : Fin a := eS.symm ⟨j, hj⟩
    have hl_eq : (eS l_idx).val = j := congrArg Subtype.val (eS.apply_symm_apply ⟨j, hj⟩)
    have h0 := congrFun hu_sum l_idx
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.submatrix_apply, hl_eq] at h0
    exact h0
  obtain ⟨E, hE, hE_slice⟩ := exists_isLocalErasureFinset_slice_eq ha hh i hS
  have hcardE : Fintype.card ((Fin g × Fin a) ⊕ Fin h) = Fintype.card E := by
    simp [hE.1]
  let eE : (Fin g × Fin a) ⊕ Fin h ≃ E := Fintype.equivOfCardEq hcardE
  let M : Matrix ((Fin g × Fin a) ⊕ Fin h) ((Fin g × Fin a) ⊕ Fin h) F :=
    (lrcParityCheckMatrix A B).submatrix id (fun x ↦ (eE x).val)
  have hM_row : LinearIndependent F M.row := by
    rw [Matrix.linearIndependent_row_iff_isUnit]
    exact (linearIndependent_col_lrcParityCheckMatrix_iff_isUnit_id A B eE).mp (hGlob E hE)
  let w : (Fin g × Fin a) ⊕ Fin h → F := fun r_idx ↦
    match r_idx with
    | Sum.inl (i', l) => if i' = i then u l else 0
    | Sum.inr _ => 0
  have hw_sum : ∑ r_idx, w r_idx • M.row r_idx = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply,
      M, Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type, w, zero_mul, Finset.sum_const_zero,
      add_zero, Fintype.sum_prod_type]
    let p : Fin g × Fin r := (eE x).val
    have hpE : p ∈ E := (eE x).property
    change ∑ i' : Fin g, ∑ l : Fin a,
      (if i' = i then u l else 0) * lrcParityCheckMatrix A B (Sum.inl (i', l)) p = 0
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      by_cases hpi : p.1 = i
      · have hp_eq : p = (i, p.2) := Prod.ext hpi rfl
        have hpS : p.2 ∈ S := (hE_slice p.2).mp (hp_eq ▸ hpE)
        have hrew : ∀ l : Fin a,
            lrcParityCheckMatrix A B (Sum.inl (i, l)) p = A i l p.2 := fun l ↦ by
          rw [hp_eq, lrcParityCheckMatrix_apply_inl_eq]
        simp_rw [hrew]
        exact huS p.2 hpS
      · refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne_i : i ≠ p.1 := Ne.symm hpi
        have hp_eq : p = (p.1, p.2) := rfl
        rw [hp_eq, lrcParityCheckMatrix_apply_inl_ne A B hne_i, mul_zero]
    · intro i' _ hii'
      simp [hii']
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hw0 := Fintype.linearIndependent_iff.mp hM_row w hw_sum (Sum.inl (i, l₀))
  simp [w, hul₀] at hw0

/-- When `a ≤ r` and `h ≤ (g - 1) * (r - a)`, `IsBlockMRLRC A B` holds if and only if every
local erasure pattern `E` is correctable by `lrcCode A B`. -/
theorem isBlockMRLRC_iff_forall_isLocalErasurePattern
    {F : Type*} [Field F] {g r a h : ℕ}
    (ha : a ≤ r) (hh : h ≤ (g - 1) * (r - a))
    (A : Fin g → Matrix (Fin a) (Fin r) F)
    (B : Fin g → Matrix (Fin h) (Fin r) F) :
    IsBlockMRLRC A B ↔
      ∀ E : Set (Fin g × Fin r), IsLocalErasurePattern g r a h E →
        IsCorrectableErasure (lrcCode A B) E := by
  classical
  refine ⟨fun hMR ↦ hMR.2, fun hGlob ↦ ⟨?_, hGlob⟩⟩
  have hGlob_fin : ∀ E : Finset (Fin g × Fin r), IsLocalErasureFinset g r a h E →
      LinearIndependent F (fun e : E ↦ (lrcParityCheckMatrix A B).col e) := fun E hE ↦
    (isCorrectableErasure_checkedBy_finset_iff_linearIndependent (lrcParityCheckMatrix A B) E).mp
      (hGlob (E : Set (Fin g × Fin r)) ((isLocalErasurePattern_coe_iff g r a h E).mpr hE))
  have hA := forall_card_eq_linearIndependent_of_forall_isLocalErasureFinset ha hh A B hGlob_fin
  intro i S hS
  rw [isCorrectableErasure_checkedBy_iff_linearIndepOn_col]
  have hli : LinearIndepOn F (A i).col (S.toFinset : Set (Fin r)) :=
    hA i S.toFinset (by rwa [← Set.ncard_eq_toFinset_card'])
  rwa [Set.coe_toFinset] at hli

/-- For a block-structured MR-LRC with `a < r` and `h ≤ (g - 1) * (r - a)`, puncturing
`lrcCode A B` to any local repair group yields a nonzero code. -/
theorem puncture_lrcCode_ne_bot_of_isBlockMRLRC
    {F : Type*} [Field F] {g r a h : ℕ}
    (har : a < r) (hh : h ≤ (g - 1) * (r - a))
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsBlockMRLRC A B) (i : Fin g) :
    puncture (lrcCode A B)
      ((Finset.univ.image fun j : Fin r ↦ (i, j) : Finset (Fin g × Fin r)) :
        Set (Fin g × Fin r)) ≠ ⊥ := by
  classical
  let j₀ : Fin r := ⟨0, by omega⟩
  have hj₀_card : a ≤ (Finset.univ.erase j₀ : Finset (Fin r)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hj₀_card
  have hj₀_not_S : j₀ ∉ S := fun hj₀S ↦ (Finset.mem_erase.mp (hS_sub hj₀S)).1 rfl
  obtain ⟨E₁, hE₁, hE₁_slice⟩ := exists_isLocalErasureFinset_slice_eq har.le hh i hS_card
  have hp₀_not_E₁ : (i, j₀) ∉ E₁ := fun hp ↦ hj₀_not_S ((hE₁_slice j₀).mp hp)
  let E₂ : Finset (Fin g × Fin r) := insert (i, j₀) E₁
  have hE₂_card : E₂.card = g * a + h + 1 := by
    rw [Finset.card_insert_of_notMem hp₀_not_E₁, hE₁.1]
  have hdep : ¬ LinearIndependent F (fun x : E₂ ↦ (lrcParityCheckMatrix A B).col x) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hE₂_card, Module.finrank_fintype_fun_eq_card] at hcard
    simp at hcard
  have hnot_corr : ¬ IsCorrectableErasure (lrcCode A B) (E₂ : Set (Fin g × Fin r)) := by
    rw [lrcCode_def, isCorrectableErasure_checkedBy_finset_iff_linearIndependent]
    exact hdep
  rw [isCorrectableErasure_iff] at hnot_corr
  push Not at hnot_corr
  rcases hnot_corr with ⟨c, hc_mem, hc_supp, hc_ne⟩
  have hcj₀ : c (i, j₀) ≠ 0 := by
    intro h0
    apply hc_ne
    refine hMR.2 (E₁ : Set (Fin g × Fin r))
      ((isLocalErasurePattern_coe_iff g r a h E₁).mpr hE₁) c hc_mem ?_
    intro p hp
    by_cases hpeq : p = (i, j₀)
    · rw [hpeq, h0]
    · refine hc_supp p ?_
      simp [E₂, hpeq, hp]
  let S_i : Finset (Fin g × Fin r) := Finset.univ.image fun j : Fin r ↦ (i, j)
  have hp₀_mem : (i, j₀) ∈ (S_i : Set (Fin g × Fin r)) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j₀))
  intro hbot
  let y : ↥(S_i : Set (Fin g × Fin r)) → F := fun p ↦ c p.val
  have hy_mem : y ∈ puncture (lrcCode A B) (S_i : Set (Fin g × Fin r)) :=
    mem_puncture.mpr ⟨c, hc_mem, fun _ ↦ rfl⟩
  rw [hbot, Submodule.mem_bot] at hy_mem
  exact hcj₀ (congrFun hy_mem ⟨(i, j₀), hp₀_mem⟩)

/-- **All-symbol locality of block-structured MR-LRCs**: when `1 ≤ a`, `a < r`, and
`h ≤ (g - 1) * (r - a)`, every block-structured MR-LRC `lrcCode A B` has all-symbol
`(r - a, a + 1)_a` locality. -/
theorem hasAllSymbolLocality_lrcCode_of_isBlockMRLRC
    {F : Type*} [Field F] [DecidableEq F] {g r a h : ℕ}
    (ha1 : 1 ≤ a) (har : a < r) (hh : h ≤ (g - 1) * (r - a))
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsBlockMRLRC A B) :
    HasAllSymbolLocality (lrcCode A B) (r - a) (a + 1) :=
  hasAllSymbolLocality_lrcCode_of_puncture_ne_bot ha1 har A B
    ((isBlockMRLRC_iff_finset A B).mp hMR).1
    (puncture_lrcCode_ne_bot_of_isBlockMRLRC har hh hMR)

end LocalityAndRedundancy
end CodingTheory

namespace TauCeti.LinearCode
open CodingTheory

/-- **All-symbol locality of MR-LRCs**: every MR-LRC with parameters `(g, r, a, h)` satisfying
`1 ≤ a`, `a < r`, and `h ≤ (g - 1) * (r - a)` has all-symbol `(r - a, a + 1)_a` locality. -/
theorem IsMRLRC.hasAllSymbolLocality
    {F ι : Type*} [Field F] [DecidableEq F] {C : LinearCode F ι} {g r a h : ℕ}
    (ha1 : 1 ≤ a) (har : a < r) (hh : h ≤ (g - 1) * (r - a))
    (hMR : IsMRLRC C g r a h) :
    HasAllSymbolLocality C (r - a) (a + 1) := by
  rcases hMR with ⟨e, A, B, rfl, hAB⟩
  exact (hasAllSymbolLocality_reindex_iff e).mpr
    (hasAllSymbolLocality_lrcCode_of_isBlockMRLRC ha1 har hh hAB)

end TauCeti.LinearCode

namespace CodingTheory
open TauCeti TauCeti.LinearCode

/-! ### 6. Dimension, minimum distance, and Singleton-type bound attainment -/

section DimensionAndDistance

/-- Dimension of a block-structured MR-LRC with `a ≤ r` and `g * a + h ≤ g * r`. -/
theorem finrank_lrcCode_of_isBlockMRLRC
    {F : Type*} [Field F] {g r a h : ℕ}
    (ha : a ≤ r) (hgh : g * a + h ≤ g * r)
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsBlockMRLRC A B) :
    Module.finrank F (lrcCode A B) = g * r - (g * a + h) := by
  have hh_le : h ≤ (Finset.univ : Finset (Fin g)).card * (r - a) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hmul : g * r = g * a + g * (r - a) := by
      calc g * r = g * (a + (r - a)) := by rw [Nat.add_sub_of_le ha]
        _ = g * a + g * (r - a) := by ring
    omega
  obtain ⟨E, hE_card, _, hE_low⟩ := exists_group_balanced_finset ha Finset.univ hh_le
  rw [Finset.card_univ, Fintype.card_fin] at hE_card
  have hE : IsLocalErasureFinset g r a h E := ⟨hE_card, fun i ↦ hE_low i (Finset.mem_univ i)⟩
  have hli := ((isBlockMRLRC_iff_finset A B).mp hMR).2 E hE
  have hlow : g * a + h ≤ (lrcParityCheckMatrix A B).rank := by
    have hcard : Fintype.card E =
        Module.finrank F ↥(Submodule.span F (Set.range fun x : E ↦
          (lrcParityCheckMatrix A B).col x)) := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank]
    rw [Fintype.card_coe, hE.1] at hcard
    rw [hcard, ← Matrix.finrank_span_range_col]
    refine Submodule.finrank_mono (R := F) (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x.val, rfl⟩
  have hhigh : (lrcParityCheckMatrix A B).rank ≤ g * a + h := by
    simpa using (lrcParityCheckMatrix A B).rank_le_card_height
  have hrk : (lrcParityCheckMatrix A B).rank = g * a + h := by omega
  rw [lrcCode_def, Matrix.finrank_checkedBy, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    hrk]

/-- Minimum Hamming distance lower bound `a + h + 1 ≤ d_min(lrcCode A B)` for any block-structured
MR-LRC with `1 ≤ g`, `1 ≤ a`, `a < r`, and `g * a + h < g * r`. -/
theorem le_hammingMinDist_lrcCode_of_isBlockMRLRC
    {F : Type*} [Field F] [DecidableEq F] {g r a h : ℕ}
    (hg1 : 1 ≤ g) (ha1 : 1 ≤ a) (har : a < r) (hgh : g * a + h < g * r)
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsBlockMRLRC A B) :
    a + h + 1 ≤ ((lrcCode A B) : Set (Fin g × Fin r → F)).hammingMinDist := by
  have hdim := finrank_lrcCode_of_isBlockMRLRC har.le hgh.le hMR
  have hne : lrcCode A B ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hne_add : (lrcCode A B).toAddSubgroup ≠ ⊥ :=
    fun hbot ↦ hne (Submodule.toAddSubgroup_injective (by simpa using hbot))
  change a + h + 1 ≤ ((lrcCode A B).toAddSubgroup : Set (Fin g × Fin r → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
  intro c hc hc0
  by_contra hlt
  have hwt : hammingNorm c ≤ a + h := by omega
  let S : Finset (Fin g × Fin r) := wordSupport c
  have hScard : S.card ≤ a + h := by
    simpa [S, card_wordSupport] using hwt
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hc0
  let i₀ : Fin g := p₀.1
  let slice : Fin g → Finset (Fin r) := fun i ↦ Finset.univ.filter fun j ↦ (i, j) ∈ S
  have hslice_sum : ∑ i : Fin g, (slice i).card = S.card := by
    have hbi : Finset.univ.biUnion (fun i : Fin g ↦ (slice i).image (fun j ↦ (i, j))) = S := by
      ext ⟨i, j⟩
      simp [slice]
    have hdisj : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint
        (fun i : Fin g ↦ (slice i).image (fun j ↦ (i, j))) := by
      intro i₁ _ i₂ _ hii
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j₂, _, h2⟩
      exact hii (Prod.mk.inj h2).1.symm
    rw [← hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ (Prod.mk.inj hEq).2)]
  have hi₀_min : a + 1 ≤ (slice i₀).card := by
    let w : Fin r → F := fun j ↦ c (i₀, j)
    have hw_mem : w ∈ (A i₀).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      exact (mem_lrcCode_iff.mp hc).1 i₀
    have hw0 : w ≠ 0 := fun hw ↦ hp₀ (congrFun hw p₀.2)
    have hAi_ne : (A i₀).checkedBy ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hw_mem
      exact hw0 hw_mem
    have hnorm : hammingNorm w = (slice i₀).card := by
      simp only [hammingNorm, slice, S, mem_wordSupport]
      rfl
    rw [← hnorm]
    exact (le_hammingMinDist_local_checkedBy ha1 har (((isBlockMRLRC_iff_finset A B).mp hMR).1 i₀)
      hAi_ne).trans (Set.hammingMinDist_le_hammingNorm (A i₀).checkedBy.zero_mem hw_mem hw0)
  have hex : ∀ i : Fin g, ∃ T : Finset (Fin r),
      slice i ⊆ T ∧ T.card = max a (slice i).card := by
    intro i
    by_cases hle : a ≤ (slice i).card
    · exact ⟨slice i, Finset.Subset.refl _, by omega⟩
    · have hsub_le : a - (slice i).card ≤ (Finset.univ \ slice i).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hsub_le
      refine ⟨slice i ∪ D, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint (slice i) D :=
        Finset.disjoint_of_subset_right hD_sub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hD_card]
      omega
  choose T hT_sub hT_card using hex
  let E₀ : Finset (Fin g × Fin r) :=
    Finset.univ.biUnion fun i : Fin g ↦ (T i).image fun j ↦ (i, j)
  have hE₀_disj : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint
      (fun i : Fin g ↦ (T i).image fun j ↦ (i, j)) := by
    intro i₁ _ i₂ _ hii
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j₂, _, h2⟩
    exact hii (Prod.mk.inj h2).1.symm
  have hE₀_card : E₀.card ≤ g * a + h := by
    rw [Finset.card_biUnion hE₀_disj]
    have hcongr : ∑ i : Fin g, ((T i).image fun j ↦ (i, j)).card = ∑ i : Fin g, (T i).card :=
      Finset.sum_congr rfl fun i _ ↦
        Finset.card_image_of_injective _ (fun _ _ hEq ↦ (Prod.mk.inj hEq).2)
    rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hTi₀ : (T i₀).card = (slice i₀).card := by
      rw [hT_card i₀]
      omega
    have herase_le : ∑ i ∈ Finset.univ.erase i₀, (T i).card ≤
        ∑ i ∈ Finset.univ.erase i₀, (a + (slice i).card) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hT_card i]
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at herase_le
    have hsum_er := Finset.add_sum_erase _ (fun i ↦ (slice i).card) (Finset.mem_univ i₀)
    rw [hslice_sum] at hsum_er
    have hmul : (g - 1) * a + a = g * a := by
      have hg : (g - 1) + 1 = g := by omega
      calc (g - 1) * a + a = ((g - 1) + 1) * a := by ring
        _ = g * a := by rw [hg]
    omega
  have hadd_le : (g * a + h) - E₀.card ≤ (Finset.univ \ E₀).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨E_add, hE_add_sub, hE_add_card⟩ := Finset.exists_subset_card_eq hadd_le
  let E : Finset (Fin g × Fin r) := E₀ ∪ E_add
  have hE : IsLocalErasureFinset g r a h E := by
    refine ⟨?_, fun i ↦ ?_⟩
    · have hdisj : Disjoint E₀ E_add :=
        Finset.disjoint_of_subset_right hE_add_sub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hE_add_card]
      omega
    · have hsub : T i ⊆ Finset.univ.filter fun j ↦ (i, j) ∈ E := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, E₀, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_image]
        exact Or.inl ⟨i, j, hj, rfl⟩
      have hlow_i : a ≤ (T i).card := by
        rw [hT_card i]
        exact le_max_left _ _
      exact hlow_i.trans (Finset.card_le_card hsub)
  have hSE : S ⊆ E := by
    intro ⟨i, j⟩ hp
    have hj_slice : j ∈ slice i := by simp [slice, hp]
    simp only [E, E₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image]
    exact Or.inl ⟨i, j, hT_sub i hj_slice, rfl⟩
  have hc_zero : ∀ p ∉ (E : Set (Fin g × Fin r)), c p = 0 := fun p hp ↦ by
    by_contra hcp
    exact hp (Finset.mem_coe.mpr (hSE (mem_wordSupport.mpr hcp)))
  exact hc0 (hMR.2 (E : Set (Fin g × Fin r))
    ((isLocalErasurePattern_coe_iff g r a h E).mpr hE) c hc hc_zero)

/-- **Singleton-type bound attainment for MR-LRCs**: when `2 ≤ g`, `1 ≤ a`, `a < r`, and
`h < r - a`, every block-structured MR-LRC attains the Prakash--Kamath--Lalitha--Kumar
Singleton-type minimum-distance bound with `d_min(lrcCode A B) = a + h + 1`. -/
theorem hammingMinDist_lrcCode_eq_of_isBlockMRLRC_of_lt
    {F : Type*} [Field F] [DecidableEq F] {g r a h : ℕ}
    (hg2 : 2 ≤ g) (ha1 : 1 ≤ a) (har : a < r) (hh : h < r - a)
    {A : Fin g → Matrix (Fin a) (Fin r) F} {B : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsBlockMRLRC A B) :
    ((lrcCode A B) : Set (Fin g × Fin r → F)).hammingMinDist = a + h + 1 := by
  have hh_le : h ≤ (g - 1) * (r - a) := by
    have hg1 : 1 ≤ g - 1 := by omega
    calc h ≤ r - a := hh.le
      _ = 1 * (r - a) := (one_mul _).symm
      _ ≤ (g - 1) * (r - a) := Nat.mul_le_mul_right (r - a) hg1
  have hmul : g * r = g * a + (g - 1) * (r - a) + (r - a) := by
    have hg : g = (g - 1) + 1 := by omega
    calc g * r = ((g - 1) + 1) * (a + (r - a)) := by rw [← hg, Nat.add_sub_of_le har.le]
      _ = ((g - 1) + 1) * a + (g - 1) * (r - a) + (r - a) := by ring
      _ = g * a + (g - 1) * (r - a) + (r - a) := by rw [← hg]
  have hgh : g * a + h < g * r := by omega
  have hlow := le_hammingMinDist_lrcCode_of_isBlockMRLRC (by omega) ha1 har hgh hMR
  have hloc := (hasAllSymbolLocality_lrcCode_of_isBlockMRLRC ha1 har hh_le hMR).hasInfoLocality
  have hdim := finrank_lrcCode_of_isBlockMRLRC har.le hgh.le hMR
  have hne : lrcCode A B ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hub := (hammingMinDist_le_localityBound_of_hasInfoLocality hne (by omega : 1 ≤ r - a)
    (by omega : 1 ≤ a + 1) hloc).2
  rw [localityBound_eq_nat_div _ _ (by omega : 1 ≤ r - a), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, hdim] at hub
  have hdiv : (g * r - (g * a + h) + (r - a) - 1) / (r - a) = g := by
    have hnum : g * r - (g * a + h) + (r - a) - 1 = (g - 1) * (r - a) + (2 * (r - a) - h - 1) := by
      omega
    rw [hnum, mul_comm (g - 1) (r - a), Nat.mul_add_div (by omega : 0 < r - a)]
    have hrem : (2 * (r - a) - h - 1) / (r - a) = 1 := by
      have h1 : 2 * (r - a) - h - 1 = (r - a) + (r - a - h - 1) := by omega
      rw [h1, Nat.add_div_left _ (by omega : 0 < r - a), Nat.div_eq_of_lt (by omega)]
    rw [hrem]
    omega
  rw [hdiv] at hub
  have hga : (g - 1) * a + a = g * a := by
    calc (g - 1) * a + a = ((g - 1) + 1) * a := by ring
      _ = g * a := by rw [Nat.sub_add_cancel (by omega)]
  simp only [Nat.add_sub_cancel] at hub
  omega

end DimensionAndDistance

/-! ### 7. Concrete non-vacuity and sharpness witnesses over `ZMod 3` and `ZMod 2` -/

section ConcreteWitnesses

/-- Local parity-check matrices `[1, 1]` for a `2`-group, length-`4` MR-LRC over `ZMod 3`. -/
def mrLRCWitnessLocalZMod3 : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 3) :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

/-- Global parity-check matrices `[0, 1]` and `[1, 2]` for a `2`-group, length-`4` MR-LRC over
`ZMod 3`. -/
def mrLRCWitnessGlobalZMod3 : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 3)
  | 0 => Matrix.of fun _ j ↦ (j.val : ZMod 3)
  | 1 => Matrix.of fun _ j ↦ ((j.val + 1 : ℕ) : ZMod 3)

/-- The `ZMod 3` witness `(mrLRCWitnessLocalZMod3, mrLRCWitnessGlobalZMod3)` is a block-structured
MR-LRC with parameters `(g, r, a, h) = (2, 2, 1, 1)`. -/
theorem isBlockMRLRC_mrLRCWitnessZMod3 :
    IsBlockMRLRC mrLRCWitnessLocalZMod3 mrLRCWitnessGlobalZMod3 := by
  refine ⟨fun i S hS ↦ ?_, fun E hE c hc hc0 ↦ ?_⟩
  · rw [isCorrectableErasure_checkedBy_iff_linearIndepOn_col]
    obtain ⟨j₀, rfl⟩ := Set.ncard_eq_one.mp hS
    rw [linearIndepOn_singleton_iff]
    intro h0
    have h1 := congrFun h0 0
    simp [mrLRCWitnessLocalZMod3] at h1
  · have hmem := mem_lrcCode_iff.mp hc
    have heq0 : c (0, 0) + c (0, 1) = 0 := by
      simpa [mrLRCWitnessLocalZMod3, Matrix.mulVec, dotProduct] using congrFun (hmem.1 0) 0
    have heq1 : c (1, 0) + c (1, 1) = 0 := by
      simpa [mrLRCWitnessLocalZMod3, Matrix.mulVec, dotProduct] using congrFun (hmem.1 1) 0
    have heq_glob : c (0, 1) + c (1, 0) + 2 * c (1, 1) = 0 := by
      have h0 := congrFun hmem.2 0
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        mrLRCWitnessGlobalZMod3, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_one,
        one_mul, zero_add, Nat.reduceAdd, Nat.cast_ofNat, Pi.zero_apply] at h0
      linear_combination h0
    have hc00 : c (0, 0) = -c (0, 1) := eq_neg_of_add_eq_zero_left heq0
    have hc11 : c (1, 1) = -c (1, 0) := eq_neg_of_add_eq_zero_right heq1
    have hc10 : c (1, 0) = c (0, 1) := by rw [hc11] at heq_glob; linear_combination -heq_glob
    have hne_univ : E ≠ Set.univ := by
      intro huniv; have hcard := hE.1
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
        at hcard
      omega
    obtain ⟨⟨i, j⟩, hq⟩ : ∃ q : Fin 2 × Fin 2, q ∉ E := by
      by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    have hq0 := hc0 (i, j) hq
    have hval : c (0, 1) = 0 := by
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hq0
      · rwa [hc00, neg_eq_zero] at hq0
      · exact hq0
      · rwa [hc10] at hq0
      · rwa [hc11, hc10, neg_eq_zero] at hq0
    funext ⟨i', j'⟩
    fin_cases i' <;> fin_cases j' <;> simp [hc00, hc10, hc11, hval]

/-- Non-vacuity witness: `lrcCode mrLRCWitnessLocalZMod3 mrLRCWitnessGlobalZMod3` is an MR-LRC
with parameters `(2, 2, 1, 1)` over `ZMod 3`. -/
theorem isMRLRC_lrcCode_mrLRCWitnessZMod3 :
    IsMRLRC (lrcCode mrLRCWitnessLocalZMod3 mrLRCWitnessGlobalZMod3) 2 2 1 1 :=
  isBlockMRLRC_mrLRCWitnessZMod3.isMRLRC

/-- Existential non-vacuity witness for `IsBlockMRLRC` over `ZMod 3`. -/
theorem exists_isBlockMRLRC_zmod3 :
    ∃ (A : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 3))
      (B : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 3)),
      IsBlockMRLRC A B :=
  ⟨mrLRCWitnessLocalZMod3, mrLRCWitnessGlobalZMod3, isBlockMRLRC_mrLRCWitnessZMod3⟩

/-- Existential non-vacuity witness for `IsMRLRC` over `ZMod 3`. -/
theorem exists_isMRLRC_zmod3 :
    ∃ C : LinearCode (ZMod 3) (Fin 2 × Fin 2), IsMRLRC C 2 2 1 1 :=
  ⟨_, isMRLRC_lrcCode_mrLRCWitnessZMod3⟩

/-- Local parity-check matrices `[1, 1]` over `ZMod 2`. -/
def mrLRCWitnessLocalZMod2 : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

/-- Global parity-check matrices `[0, 1]` and `[1, 1]` over `ZMod 2`, which satisfy local MDS
recoverability in every group yet fail global MR-LRC recoverability. -/
def mrLRCWitnessGlobalZMod2 : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2)
  | 0 => Matrix.of fun _ j ↦ (j.val : ZMod 2)
  | 1 => Matrix.of fun _ _ ↦ 1

private def mrLRCWitnessZMod2Word : Fin 2 × Fin 2 → ZMod 2 :=
  fun p ↦ if p.1 = 1 then 1 else 0

private lemma mrLRCWitnessZMod2Word_mem :
    mrLRCWitnessZMod2Word ∈ lrcCode mrLRCWitnessLocalZMod2 mrLRCWitnessGlobalZMod2 := by
  rw [mem_lrcCode_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> decide
  · decide

/-- Negative witness over `ZMod 2`: `(mrLRCWitnessLocalZMod2, mrLRCWitnessGlobalZMod2)` fails
`IsBlockMRLRC`. -/
theorem not_isBlockMRLRC_mrLRCWitnessZMod2 :
    ¬ IsBlockMRLRC mrLRCWitnessLocalZMod2 mrLRCWitnessGlobalZMod2 := by
  intro hMR
  let E : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0), (1, 1)}
  have hE : IsLocalErasureFinset 2 2 1 1 E := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have hc_supp : ∀ p ∉ (E : Set (Fin 2 × Fin 2)), mrLRCWitnessZMod2Word p = 0 := by
    intro ⟨i, j⟩ hp
    fin_cases i <;> fin_cases j <;> simp [E, mrLRCWitnessZMod2Word] at hp ⊢
  have hc0 : mrLRCWitnessZMod2Word = 0 := hMR.2 (E : Set (Fin 2 × Fin 2))
    ((isLocalErasurePattern_coe_iff 2 2 1 1 E).mpr hE) mrLRCWitnessZMod2Word
    mrLRCWitnessZMod2Word_mem hc_supp
  have h10 : mrLRCWitnessZMod2Word (1, 0) = 1 := rfl
  rw [hc0, Pi.zero_apply] at h10
  exact zero_ne_one h10

/-- Negative coordinate-invariant witness over `ZMod 2`:
`lrcCode mrLRCWitnessLocalZMod2 mrLRCWitnessGlobalZMod2` is not a `(2, 2, 1, 1)` MR-LRC. -/
theorem not_isMRLRC_lrcCode_mrLRCWitnessZMod2 :
    ¬ IsMRLRC (lrcCode mrLRCWitnessLocalZMod2 mrLRCWitnessGlobalZMod2) 2 2 1 1 := by
  intro hMR
  rcases hMR with ⟨e, A, B, heq, hAB⟩
  have hlow : 3 ≤ ((lrcCode A B) : Set (Fin 2 × Fin 2 → ZMod 2)).hammingMinDist :=
    le_hammingMinDist_lrcCode_of_isBlockMRLRC (by omega) (by omega) (by omega) (by omega) hAB
  have hdist : 3 ≤
      ((lrcCode mrLRCWitnessLocalZMod2 mrLRCWitnessGlobalZMod2) :
        Set (Fin 2 × Fin 2 → ZMod 2)).hammingMinDist := by
    rw [heq, hammingMinDist_reindex]; exact hlow
  have hne : mrLRCWitnessZMod2Word ≠ 0 := by decide
  have hwt : hammingNorm mrLRCWitnessZMod2Word = 2 := by decide
  have hle := Set.hammingMinDist_le_hammingNorm
    (lrcCode mrLRCWitnessLocalZMod2 mrLRCWitnessGlobalZMod2).zero_mem
    mrLRCWitnessZMod2Word_mem hne
  omega

/-- Existential non-tautology witness for `¬ IsBlockMRLRC` over `ZMod 2`. -/
theorem exists_not_isBlockMRLRC_zmod2 :
    ∃ (A : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2))
      (B : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2)),
      ¬ IsBlockMRLRC A B :=
  ⟨mrLRCWitnessLocalZMod2, mrLRCWitnessGlobalZMod2, not_isBlockMRLRC_mrLRCWitnessZMod2⟩

end ConcreteWitnesses

end CodingTheory
