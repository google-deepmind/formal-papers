module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler

/-!
# Block-Diagonal Matrices and Gantmacher's Block-Diagonal Criterion

This module defines `Matrix.IsBlockDiagonal` (complete reducibility into two nonempty blocks),
establishes its equivalence with simultaneous permutation similarity to
`Matrix.fromBlocks A₁ 0 0 A₂`, and proves Gantmacher's block-diagonal criterion: any
block-reducible Metzler (in particular, entrywise nonnegative) real matrix admitting strictly
positive left and right eigenvectors for the same real eigenvalue is block-diagonal.

## Main declarations

* `Matrix.IsBlockDiagonal`, `Matrix.isBlockDiagonal_def`, `Matrix.isBlockDiagonal_iff`,
  `Matrix.IsBlockDiagonal.isBlockReducible`, `Matrix.isBlockDiagonal_transpose_iff`,
  `Matrix.isBlockDiagonal_iff_exists_equiv_fromBlocks`.
* `Matrix.IsMetzler.isBlockDiagonal_of_pos_eigenvectors`,
  `Matrix.IsBlockReducible.isBlockDiagonal_of_pos_eigenvectors`.

## References

* Amartya Goswami, *Multidimensional population modeling with transition structures*,
  arXiv:2209.12514 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Block-diagonal matrices and Gantmacher's block-diagonal criterion -/

section BlockDiagonal

variable {ι R : Type*} [Fintype ι] [Zero R]

/-- A finite square matrix `A : Matrix ι ι R` is **block-diagonal** (completely reducible into two
nonempty blocks) if there exists a proper nonempty subset `s : Finset ι` such that all entries
between `s` and `sᶜ` vanish in both directions. -/
def IsBlockDiagonal (A : Matrix ι ι R) : Prop :=
  ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧
    (∀ i ∉ s, ∀ j ∈ s, A i j = 0) ∧ (∀ i ∈ s, ∀ j ∉ s, A i j = 0)

/-- Definitional expansion of `Matrix.IsBlockDiagonal`. -/
theorem isBlockDiagonal_def (A : Matrix ι ι R) :
    A.IsBlockDiagonal ↔
      ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧
        (∀ i ∉ s, ∀ j ∈ s, A i j = 0) ∧ (∀ i ∈ s, ∀ j ∉ s, A i j = 0) := Iff.rfl

/-- Characterization of `Matrix.IsBlockDiagonal`. -/
@[simp, grind =]
theorem isBlockDiagonal_iff {A : Matrix ι ι R} :
    A.IsBlockDiagonal ↔
      ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧
        (∀ i ∉ s, ∀ j ∈ s, A i j = 0) ∧ (∀ i ∈ s, ∀ j ∉ s, A i j = 0) := Iff.rfl

/-- Every block-diagonal matrix is block-reducible. -/
theorem IsBlockDiagonal.isBlockReducible {A : Matrix ι ι R} (hA : A.IsBlockDiagonal) :
    A.IsBlockReducible :=
  let ⟨s, hs, hne, hzero, _⟩ := hA
  ⟨s, hs, hne, hzero⟩

/-- `Matrix.IsBlockDiagonal` is invariant under transposition. -/
theorem isBlockDiagonal_transpose_iff {A : Matrix ι ι R} :
    Aᵀ.IsBlockDiagonal ↔ A.IsBlockDiagonal := by
  constructor <;> rintro ⟨s, hs, hne, h1, h2⟩ <;>
    exact ⟨s, hs, hne, fun i hi j hj ↦ h2 j hj i hi, fun i hi j hj ↦ h1 j hj i hi⟩

end BlockDiagonal

section BlockDiagonalFromBlocks

/-- `Matrix.IsBlockDiagonal` is equivalent to simultaneous permutation similarity to a nontrivial
`2 × 2` block-diagonal matrix `fromBlocks A₁ 0 0 A₂`. -/
theorem isBlockDiagonal_iff_exists_equiv_fromBlocks.{u, v} {ι : Type u} {R : Type v}
    [Fintype ι] [Zero R] {A : Matrix ι ι R} :
    A.IsBlockDiagonal ↔
      ∃ (κ₁ κ₂ : Type u), Nonempty κ₁ ∧ Nonempty κ₂ ∧
        ∃ (e : κ₁ ⊕ κ₂ ≃ ι) (A₁ : Matrix κ₁ κ₁ R) (A₂ : Matrix κ₂ κ₂ R),
          A.submatrix e e = fromBlocks A₁ 0 0 A₂ := by
  classical
  constructor
  · rintro ⟨s, ⟨x₁, hx₁⟩, hne, h21, h12⟩
    have ⟨x₂, hx₂⟩ : ∃ x, x ∉ s := by
      by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
    let e : {x : ι // x ∈ s} ⊕ {x : ι // x ∉ s} ≃ ι :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x ↦ if hx : x ∈ s then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
        left_inv := fun z ↦ by rcases z with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx]
        right_inv := fun x ↦ by by_cases hx : x ∈ s <;> simp [hx] }
    refine ⟨{x : ι // x ∈ s}, {x : ι // x ∉ s}, ⟨⟨x₁, hx₁⟩⟩, ⟨⟨x₂, hx₂⟩⟩, e,
      A.submatrix Subtype.val Subtype.val, A.submatrix Subtype.val Subtype.val, ?_⟩
    ext (r | r) (c | c)
    · rfl
    · exact h12 r.val r.property c.val c.property
    · exact h21 r.val r.property c.val c.property
    · rfl
  · rintro ⟨κ₁, κ₂, ⟨k₁⟩, ⟨k₂⟩, e, A₁, A₂, heq⟩
    let s : Finset ι := Finset.univ.filter fun x ↦ (e.symm x).isLeft
    have hs : s.Nonempty := ⟨e (Sum.inl k₁), by simp [s]⟩
    have hne : s ≠ Finset.univ := fun huniv ↦ by
      have hmem : e (Sum.inr k₂) ∈ s := huniv ▸ Finset.mem_univ _
      simp [s] at hmem
    refine ⟨s, hs, hne, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
    · have hi' : ¬ (e.symm i).isLeft := by simpa [s] using hi
      have hj' : (e.symm j).isLeft := by simpa [s] using hj
      cases hri : e.symm i with
      | inl a => simp [hri] at hi'
      | inr a =>
        cases hcj : e.symm j with
        | inr b => simp [hcj] at hj'
        | inl b =>
          have hi_eq : e (Sum.inr a) = i := by rw [← hri, e.apply_symm_apply]
          have hj_eq : e (Sum.inl b) = j := by rw [← hcj, e.apply_symm_apply]
          simpa [hi_eq, hj_eq] using congr_fun₂ heq (Sum.inr a) (Sum.inl b)
    · have hi' : (e.symm i).isLeft := by simpa [s] using hi
      have hj' : ¬ (e.symm j).isLeft := by simpa [s] using hj
      cases hri : e.symm i with
      | inr a => simp [hri] at hi'
      | inl a =>
        cases hcj : e.symm j with
        | inl b => simp [hcj] at hj'
        | inr b =>
          have hi_eq : e (Sum.inl a) = i := by rw [← hri, e.apply_symm_apply]
          have hj_eq : e (Sum.inr b) = j := by rw [← hcj, e.apply_symm_apply]
          simpa [hi_eq, hj_eq] using congr_fun₂ heq (Sum.inl a) (Sum.inr b)

end BlockDiagonalFromBlocks

section GantmacherBlockDiagonal

variable {ι : Type*} [Fintype ι]

private lemma blockDiagonal_of_cut_bilinear_eq {A : Matrix ι ι ℝ} (hMetz : A.IsMetzler)
    {s : Finset ι} (hs : s.Nonempty) (hne : s ≠ Finset.univ)
    (hcut : ∀ i ∉ s, ∀ j ∈ s, A i j = 0) {r : ℝ} {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) :
    A.IsBlockDiagonal := by
  classical
  have hsum_left : ∑ i ∈ s, ∑ j : ι, w i * A i j * v j = r * ∑ i ∈ s, w i * v i := by
    calc ∑ i ∈ s, ∑ j : ι, w i * A i j * v j
        = ∑ i ∈ s, w i * (A *ᵥ v) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i ∈ s, w i * (r * v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hAv i, Pi.smul_apply, smul_eq_mul]
      _ = r * ∑ i ∈ s, w i * v i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_right : ∑ i ∈ s, ∑ j ∈ s, w i * A i j * v j = r * ∑ j ∈ s, w j * v j := by
    have hsplit : ∀ j ∈ s, ∑ i : ι, w i * A i j = ∑ i ∈ s, w i * A i j := fun j hj ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ s)]
      have hcompl : ∑ i ∈ Finset.univ \ s, w i * A i j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' : i ∉ s := (Finset.mem_sdiff.mp hi).2
          rw [hcut i hi' j hj, mul_zero]
      rw [hcompl, zero_add]
    calc ∑ i ∈ s, ∑ j ∈ s, w i * A i j * v j
        = ∑ j ∈ s, (∑ i ∈ s, w i * A i j) * v j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      _ = ∑ j ∈ s, (∑ i : ι, w i * A i j) * v j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hsplit j hj]
      _ = ∑ j ∈ s, (w ᵥ* A) j * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.vecMul, dotProduct]
      _ = ∑ j ∈ s, (r * w j) * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [congrFun hwA j, Pi.smul_apply, smul_eq_mul]
      _ = r * ∑ j ∈ s, w j * v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit_inner : ∀ i ∈ s,
      (∑ j : ι, w i * A i j * v j) =
        (∑ j ∈ s, w i * A i j * v j) + (∑ j ∈ Finset.univ \ s, w i * A i j * v j) := by
    intro i _
    rw [← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
  have hzero_sum : ∑ i ∈ s, ∑ j ∈ Finset.univ \ s, w i * A i j * v j = 0 := by
    have hadd : (∑ i ∈ s, ∑ j ∈ s, w i * A i j * v j) +
        (∑ i ∈ s, ∑ j ∈ Finset.univ \ s, w i * A i j * v j) =
        ∑ i ∈ s, ∑ j : ι, w i * A i j * v j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ (hsplit_inner i hi).symm
    linarith [hsum_left, hsum_right, hadd]
  have hnonneg : ∀ i ∈ s, 0 ≤ ∑ j ∈ Finset.univ \ s, w i * A i j * v j := fun i hi ↦
    Finset.sum_nonneg fun j hj ↦ by
      have hij : i ≠ j := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)
      exact mul_nonneg (mul_nonneg (hw i).le (hMetz i j hij)) (hv j).le
  have hvanish : ∀ i ∈ s, ∀ j ∉ s, A i j = 0 := fun i hi j hj ↦ by
    have hrow0 : ∑ j' ∈ Finset.univ \ s, w i * A i j' * v j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero_sum i hi
    have hjmem : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    have hterm : w i * A i j * v j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦ by
        have hij' : i ≠ j' := fun heq ↦ (Finset.mem_sdiff.mp hj').2 (heq ▸ hi)
        exact mul_nonneg (mul_nonneg (hw i).le (hMetz i j' hij')) (hv j').le).mp hrow0 j hjmem
    have hw_ne : w i ≠ 0 := (hw i).ne'
    have hv_ne : v j ≠ 0 := (hv j).ne'
    rcases mul_eq_zero.mp hterm with hwa | hv0
    · exact (mul_eq_zero.mp hwa).resolve_left hw_ne
    · exact absurd hv0 hv_ne
  exact ⟨s, hs, hne, hcut, hvanish⟩

/-- **Gantmacher's block-diagonal criterion for reducible Metzler matrices**: if a block-reducible
Metzler matrix admits both a strictly positive right eigenvector and a strictly positive left
eigenvector for the same real eigenvalue `r`, then it is block-diagonal. -/
theorem IsMetzler.isBlockDiagonal_of_pos_eigenvectors {A : Matrix ι ι ℝ} (hMetz : A.IsMetzler)
    (hred : A.IsBlockReducible) {r : ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 < w i) (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) :
    A.IsBlockDiagonal := by
  obtain ⟨s, hs, hne, hcut⟩ := hred
  exact blockDiagonal_of_cut_bilinear_eq hMetz hs hne hcut hv hw hAv hwA

/-- **Gantmacher's block-diagonal criterion for reducible nonnegative matrices**: if an entrywise
nonnegative, block-reducible real matrix admits both a strictly positive right eigenvector and a
strictly positive left eigenvector for a real eigenvalue `r` (such as its spectral radius), then it
is block-diagonal. -/
theorem IsBlockReducible.isBlockDiagonal_of_pos_eigenvectors {A : Matrix ι ι ℝ}
    (hnn : A.IsEntrywiseNonneg) (hred : A.IsBlockReducible) {r : ℝ} {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) :
    A.IsBlockDiagonal :=
  hnn.isMetzler.isBlockDiagonal_of_pos_eigenvectors hred hv hw hAv hwA

end GantmacherBlockDiagonal

end Matrix
