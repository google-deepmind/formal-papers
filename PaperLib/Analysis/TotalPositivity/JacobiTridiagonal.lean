module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Lattice.Nat
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Total Nonnegativity of Jacobi Tridiagonal Matrices and Tridiagonal Toeplitz Determinants

This module establishes Pinkus's contiguous-principal-minor characterization of total nonnegativity
for finite (`Fin n × Fin n`) and infinite (`ℕ × ℕ`) tridiagonal (Jacobi) matrices over ordered
commutative rings, together with exact characteristic-root determinant identities and negative-
discriminant sign oscillation for tridiagonal Toeplitz matrices:

1. **Contiguous principal minors and Pinkus's Jacobi total nonnegativity criterion
   (`Matrix.HasNonnegContiguousPrincipalMinors`,
   `Matrix.IsTridiagonal.isTotallyNonneg_iff_hasNonnegContiguousPrincipalMinors`)**:
   over any ordered commutative ring `R`, an `n × n` tridiagonal matrix `A` is totally nonnegative
   if and only if every entry of `A` and every contiguous principal minor
   `A.contiguousSubmatrix k h h` is nonnegative.
2. **Infinite tridiagonal total nonnegativity (`Matrix.IsInfTridiagonal`,
   `Matrix.infContiguousPrincipalSubmatrix`, `Matrix.IsInfTridiagonal.isTotallyNonneg_iff`)**:
   an `ℕ × ℕ` tridiagonal matrix is totally nonnegative if and only if all of its entries and
   finite contiguous principal minors are nonnegative.
3. **Tridiagonal Toeplitz determinants, total nonnegativity, and sign oscillation
   (`Matrix.tridiagonalToeplitz`, `Matrix.det_tridiagonalToeplitz_eq_sum_pow`,
   `Matrix.isTotallyNonneg_tridiagonalToeplitz_of_discrim_nonneg`,
   `Matrix.exists_det_tridiagonalToeplitz_lt_zero`)**:
   homogeneous symmetric root-power expansion `(tridiagonalToeplitz a₂ a₁ a₀ n).det =
   ∑ k ∈ Finset.range (n + 1), r₁ ^ (n - k) * r₂ ^ k` when `r₁ + r₂ = a₁` and `r₁ * r₂ = a₂ * a₀`,
   distinct-root and repeated-root closed forms, total nonnegativity over `ℝ` for nonnegative
   entries and nonnegative discriminant `a₁ ^ 2 - 4 * a₀ * a₂ ≥ 0`, and existence of `n ≥ 1` with
   negative determinant over `ℝ` whenever `a₁ ^ 2 - 4 * a₀ * a₂ < 0`.
4. **Sharpness counterexample
   (`Matrix.exists_isTridiagonal_leadPrincipal_nonneg_not_isTotallyNonneg`)**:
   a `3 × 3` tridiagonal matrix over `ℝ` showing that nonnegativity of leading principal minors
   alone does not imply total nonnegativity when a leading diagonal entry vanishes.

## Main declarations

* `Matrix.HasNonnegContiguousPrincipalMinors`, `Matrix.hasNonnegContiguousPrincipalMinors_def`,
  `Matrix.hasNonnegContiguousPrincipalMinors_iff`,
  `Matrix.IsTotallyNonneg.hasNonnegContiguousPrincipalMinors`,
  `Matrix.IsTridiagonal.isTotallyNonneg_of_hasNonnegContiguousPrincipalMinors`,
  `Matrix.IsTridiagonal.isTotallyNonneg_iff_hasNonnegContiguousPrincipalMinors`
* `Matrix.IsInfTridiagonal`, `Matrix.isInfTridiagonal_def`, `Matrix.isInfTridiagonal_iff`,
  `Matrix.infContiguousPrincipalSubmatrix`, `Matrix.infContiguousPrincipalSubmatrix_def`,
  `Matrix.infContiguousPrincipalSubmatrix_apply`,
  `Matrix.IsInfTridiagonal.isTotallyNonneg_of_contiguousPrincipal`,
  `Matrix.IsInfTridiagonal.isTotallyNonneg_iff`
* `Matrix.tridiagonalToeplitz`, `Matrix.tridiagonalToeplitz_def`,
  `Matrix.tridiagonalToeplitz_apply`, `Matrix.isTridiagonal_tridiagonalToeplitz`,
  `Matrix.det_tridiagonalToeplitz_zero`, `Matrix.det_tridiagonalToeplitz_one`,
  `Matrix.det_tridiagonalToeplitz_two`, `Matrix.det_tridiagonalToeplitz_add_two`,
  `Matrix.det_tridiagonalToeplitz_eq_sum_pow`, `Matrix.det_tridiagonalToeplitz_succ_of_roots`,
  `Matrix.sub_mul_det_tridiagonalToeplitz_eq_pow_sub_pow`,
  `Matrix.det_tridiagonalToeplitz_of_double_root`,
  `Matrix.det_tridiagonalToeplitz_nonneg_of_discrim_nonneg`,
  `Matrix.isTotallyNonneg_tridiagonalToeplitz_of_discrim_nonneg`,
  `Matrix.exists_det_tridiagonalToeplitz_lt_zero`
* `Matrix.exists_isTridiagonal_leadPrincipal_nonneg_not_isTotallyNonneg`
-/

public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Finite Jacobi / Tridiagonal Contiguous-Principal-Minor Criterion -/

section FiniteJacobi

/-- Every contiguous principal minor `A.contiguousSubmatrix k h h` (`i₀ + k ≤ n`) of a square
`Fin n × Fin n` matrix `A` has nonnegative determinant. -/
def HasNonnegContiguousPrincipalMinors {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ ⦃k i₀ : ℕ⦄ (h : i₀ + k ≤ n), 0 ≤ (A.contiguousSubmatrix k h h).det

/-- Definitional unfolding of `Matrix.HasNonnegContiguousPrincipalMinors`. -/
theorem hasNonnegContiguousPrincipalMinors_def {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.HasNonnegContiguousPrincipalMinors =
      (∀ ⦃k i₀ : ℕ⦄ (h : i₀ + k ≤ n), 0 ≤ (A.contiguousSubmatrix k h h).det) := by
  rfl

/-- Pointwise characterization of `Matrix.HasNonnegContiguousPrincipalMinors`. -/
theorem hasNonnegContiguousPrincipalMinors_iff {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} :
    A.HasNonnegContiguousPrincipalMinors ↔
      ∀ ⦃k i₀ : ℕ⦄ (h : i₀ + k ≤ n), 0 ≤ (A.contiguousSubmatrix k h h).det := by
  rfl

/-- Every totally nonnegative square matrix has nonnegative contiguous principal minors. -/
theorem IsTotallyNonneg.hasNonnegContiguousPrincipalMinors {n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) :
    A.HasNonnegContiguousPrincipalMinors := by
  intro k i₀ h
  have hsm : StrictMono (fun a : Fin k ↦ (⟨i₀ + a.val, by omega⟩ : Fin n)) :=
    fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) i₀)
  exact hA hsm hsm

private lemma det_split_block_upper_zero {R : Type*} [CommRing R] {k m : ℕ} (hm : m + 1 < k)
    (S : Matrix (Fin k) (Fin k) R)
    (hzero : ∀ a b : Fin k, a.val ≤ m → m + 1 ≤ b.val → S a b = 0) :
    S.det =
      (S.submatrix (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)
        (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)).det *
      (S.submatrix (fun v : Fin (k - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)
        (fun v : Fin (k - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)).det := by
  let p : Fin k → Prop := fun i ↦ i.val ≤ m
  classical
  let e : Fin k ≃ {i : Fin k // p i} ⊕ {i : Fin k // ¬ p i} := (Equiv.sumCompl p).symm
  let e₁ : Fin (m + 1) ≃ {i : Fin k // p i} :=
    { toFun := fun u ↦ ⟨⟨u.val, by omega⟩, Nat.lt_succ_iff.mp u.isLt⟩
      invFun := fun x ↦ ⟨x.val.val, Nat.lt_succ_iff.mpr x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : Fin (k - (m + 1)) ≃ {i : Fin k // ¬ p i} :=
    { toFun := fun v ↦ ⟨⟨m + 1 + v.val, by omega⟩, by dsimp [p]; omega⟩
      invFun := fun x ↦ ⟨x.val.val - (m + 1), by have := x.property; dsimp [p] at this; omega⟩
      left_inv := fun v ↦ by ext; dsimp; omega
      right_inv := fun x ↦ by ext; have := x.property; dsimp [p] at this ⊢; omega }
  let eSum : Fin (m + 1) ⊕ Fin (k - (m + 1)) ≃ Fin k := (Equiv.sumCongr e₁ e₂).trans e.symm
  have hdet : S.det = (S.submatrix eSum eSum).det := (Matrix.det_submatrix_equiv_self eSum S).symm
  let B₁₁ := S.submatrix (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)
    (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)
  let B₂₁ := S.submatrix (fun v : Fin (k - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)
    (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)
  let B₂₂ := S.submatrix (fun v : Fin (k - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)
    (fun v : Fin (k - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)
  have hblocks : S.submatrix eSum eSum = Matrix.fromBlocks B₁₁ 0 B₂₁ B₂₂ := by
    ext x y
    rcases x with u | v <;> rcases y with u' | v'
    · rfl
    · simp only [submatrix_apply, fromBlocks_apply₁₂]
      exact hzero (eSum (Sum.inl u)) (eSum (Sum.inr v')) (Nat.lt_succ_iff.mp u.isLt) (by
        change m + 1 ≤ m + 1 + v'.val
        omega)
    · rfl
    · rfl
  rw [hdet, hblocks, Matrix.det_fromBlocks_zero₁₂]

private lemma det_split_block_lower_zero {R : Type*} [CommRing R] {k m : ℕ} (hm : m + 1 < k)
    (S : Matrix (Fin k) (Fin k) R)
    (hzero : ∀ a b : Fin k, m + 1 ≤ a.val → b.val ≤ m → S a b = 0) :
    S.det =
      (S.submatrix (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)
        (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)).det *
      (S.submatrix (fun v : Fin (k - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)
        (fun v : Fin (k - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)).det := by
  have hT := det_split_block_upper_zero hm Sᵀ (fun a b ha hb ↦ hzero b a hb ha)
  rw [Matrix.det_transpose] at hT
  rw [hT]
  congr 1 <;> rw [← Matrix.det_transpose] <;> rfl

/-- **Pinkus's Jacobi Total Nonnegativity Sufficiency.** Over an ordered commutative ring `R`, if an
`n × n` tridiagonal matrix `A` has nonnegative entries and nonnegative contiguous principal minors,
then `A` is totally nonnegative. -/
theorem IsTridiagonal.isTotallyNonneg_of_hasNonnegContiguousPrincipalMinors {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {A : Matrix (Fin n) (Fin n) R}
    (hTri : A.IsTridiagonal) (hEntry : ∀ i j : Fin n, 0 ≤ A i j)
    (hPrin : A.HasNonnegContiguousPrincipalMinors) :
    A.IsTotallyNonneg := by
  suffices hmain : ∀ k : ℕ, ∀ rows cols : Fin k → Fin n,
      StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det by
    intro k rows cols hr hc
    exact hmain k rows cols hr hc
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro rows cols hr hc
    cases k with
    | zero => simp [zero_le_one]
    | succ r =>
      let S := A.submatrix rows cols
      change 0 ≤ S.det
      rcases lt_trichotomy (rows 0).val (cols 0).val with hrc | hrc | hrc
      · rw [Matrix.det_succ_row_zero S, Finset.sum_eq_single 0]
        · have hsub : S.submatrix Fin.succ ((0 : Fin (r + 1)).succAbove) =
              A.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := by
            ext a b; rfl
          rw [Fin.val_zero, pow_zero, one_mul, hsub]
          exact mul_nonneg (hEntry (rows 0) (cols 0))
            (ih r (Nat.lt_succ_self r) _ _ (hr.comp Fin.strictMono_succ)
              (hc.comp Fin.strictMono_succ))
        · intro j _ hj
          have hcj : (cols 0).val + 1 ≤ (cols j).val := by
            have := Fin.lt_def.mp (hc (Fin.pos_of_ne_zero hj))
            omega
          have htri0 : S 0 j = 0 := hTri (rows 0) (cols j) (Or.inl (by omega))
          rw [htri0, mul_zero, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
      · by_cases hall : ∀ u : Fin (r + 1),
            (rows u).val = (rows 0).val + u.val ∧ (cols u).val = (rows 0).val + u.val
        · have hbound : (rows 0).val + (r + 1) ≤ n := by
            have hlast := (hall (Fin.last r)).1
            have hlt := (rows (Fin.last r)).isLt
            rw [Fin.val_last] at hlast
            omega
          have hsub : S = A.contiguousSubmatrix (r + 1) hbound hbound := by
            ext a b
            simp only [S, submatrix_apply, contiguousSubmatrix_apply]
            have ha : rows a = ⟨(rows 0).val + a.val, by omega⟩ := Fin.ext (hall a).1
            have hb : cols b = ⟨(rows 0).val + b.val, by omega⟩ := Fin.ext (hall b).2
            rw [ha, hb]
          rw [hsub]
          exact hPrin hbound
        · classical
          let bad : Set ℕ := {u : ℕ | ∃ hu : u < r + 1,
            ¬ ((rows ⟨u, hu⟩).val = (rows 0).val + u ∧ (cols ⟨u, hu⟩).val = (rows 0).val + u)}
          have hbad_ne : bad.Nonempty := by
            obtain ⟨u, hu⟩ := not_forall.mp hall
            exact ⟨u.val, u.isLt, hu⟩
          let u₀ : ℕ := sInf bad
          have hu₀_mem : u₀ ∈ bad := Nat.sInf_mem hbad_ne
          rcases hu₀_mem with ⟨hu₀_lt, hu₀_bad⟩
          have hu₀_ne : u₀ ≠ 0 := by
            intro hz
            apply hu₀_bad
            simp [hz, hrc]
          let m : ℕ := u₀ - 1
          have hm_succ : m + 1 = u₀ := by omega
          have hm_lt : m + 1 < r + 1 := by omega
          have hprev : ∀ u : ℕ, (hu : u ≤ m) →
              (rows ⟨u, by omega⟩).val = (rows 0).val + u ∧
              (cols ⟨u, by omega⟩).val = (rows 0).val + u := by
            intro u hu
            by_contra hnot
            have hmem : u ∈ bad := ⟨by omega, hnot⟩
            have hle := Nat.sInf_le hmem
            change u₀ ≤ u at hle
            omega
          have hm_eq := hprev m le_rfl
          have hr_step : (rows 0).val + m + 1 ≤ (rows ⟨m + 1, hm_lt⟩).val := by
            have hlt := Fin.lt_def.mp (hr (show (⟨m, by omega⟩ : Fin (r + 1)) < ⟨m + 1, hm_lt⟩ by
              simp [Fin.lt_def]))
            omega
          have hc_step : (rows 0).val + m + 1 ≤ (cols ⟨m + 1, hm_lt⟩).val := by
            have hlt := Fin.lt_def.mp (hc (show (⟨m, by omega⟩ : Fin (r + 1)) < ⟨m + 1, hm_lt⟩ by
              simp [Fin.lt_def]))
            omega
          have hgap : (rows 0).val + (m + 1) < (rows ⟨m + 1, hm_lt⟩).val ∨
              (rows 0).val + (m + 1) < (cols ⟨m + 1, hm_lt⟩).val := by
            by_contra hboth
            push Not at hboth
            apply hu₀_bad
            have heqr : (rows ⟨u₀, hu₀_lt⟩).val = (rows 0).val + u₀ := by
              have : (rows ⟨m + 1, hm_lt⟩).val = (rows 0).val + (m + 1) := by omega
              simpa [hm_succ] using this
            have heqc : (cols ⟨u₀, hu₀_lt⟩).val = (rows 0).val + u₀ := by
              have : (cols ⟨m + 1, hm_lt⟩).val = (rows 0).val + (m + 1) := by omega
              simpa [hm_succ] using this
            exact ⟨heqr, heqc⟩
          have hbound1 : (rows 0).val + (m + 1) ≤ n := by
            have := (rows ⟨m, by omega⟩).isLt
            omega
          have htop : S.submatrix (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩)
                (fun u : Fin (m + 1) ↦ ⟨u.val, by omega⟩) =
              A.contiguousSubmatrix (m + 1) hbound1 hbound1 := by
            ext a b
            simp only [S, submatrix_apply, contiguousSubmatrix_apply]
            have ha := (hprev a.val (Nat.lt_succ_iff.mp a.isLt)).1
            have hb := (hprev b.val (Nat.lt_succ_iff.mp b.isLt)).2
            have ha' : rows ⟨a.val, by omega⟩ = ⟨(rows 0).val + a.val, by omega⟩ := Fin.ext ha
            have hb' : cols ⟨b.val, by omega⟩ = ⟨(rows 0).val + b.val, by omega⟩ := Fin.ext hb
            rw [ha', hb']
          let rows₂ : Fin (r + 1 - (m + 1)) → Fin n :=
            fun v ↦ rows ⟨m + 1 + v.val, by omega⟩
          let cols₂ : Fin (r + 1 - (m + 1)) → Fin n :=
            fun v ↦ cols ⟨m + 1 + v.val, by omega⟩
          have hr₂ : StrictMono rows₂ := fun a b hab ↦
            hr (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) (m + 1)))
          have hc₂ : StrictMono cols₂ := fun a b hab ↦
            hc (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) (m + 1)))
          have hbot : S.submatrix (fun v : Fin (r + 1 - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩)
                (fun v : Fin (r + 1 - (m + 1)) ↦ ⟨m + 1 + v.val, by omega⟩) =
              A.submatrix rows₂ cols₂ := by
            ext a b; rfl
          rcases hgap with hgap_r | hgap_c
          · rw [det_split_block_lower_zero hm_lt S (fun a b ha hb ↦ by
              have hra : (rows 0).val + (m + 1) < (rows a).val :=
                lt_of_lt_of_le hgap_r
                  (Fin.le_def.mp (hr.monotone (Fin.le_def.mpr ha)))
              have hcb : (cols b).val = (rows 0).val + b.val := (hprev b.val hb).2
              exact hTri (rows a) (cols b) (Or.inr (by omega)))]
            rw [htop, hbot]
            exact mul_nonneg (hPrin hbound1) (ih _ (by omega) rows₂ cols₂ hr₂ hc₂)
          · rw [det_split_block_upper_zero hm_lt S (fun a b ha hb ↦ by
              have hcb : (rows 0).val + (m + 1) < (cols b).val :=
                lt_of_lt_of_le hgap_c
                  (Fin.le_def.mp (hc.monotone (Fin.le_def.mpr hb)))
              have hra : (rows a).val = (rows 0).val + a.val := (hprev a.val ha).1
              exact hTri (rows a) (cols b) (Or.inl (by omega)))]
            rw [htop, hbot]
            exact mul_nonneg (hPrin hbound1) (ih _ (by omega) rows₂ cols₂ hr₂ hc₂)
      · rw [Matrix.det_succ_column_zero S, Finset.sum_eq_single 0]
        · have hsub : S.submatrix ((0 : Fin (r + 1)).succAbove) Fin.succ =
              A.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := by
            ext a b; rfl
          rw [Fin.val_zero, pow_zero, one_mul, hsub]
          exact mul_nonneg (hEntry (rows 0) (cols 0))
            (ih r (Nat.lt_succ_self r) _ _ (hr.comp Fin.strictMono_succ)
              (hc.comp Fin.strictMono_succ))
        · intro i _ hi
          have hri : (rows 0).val + 1 ≤ (rows i).val := by
            have := Fin.lt_def.mp (hr (Fin.pos_of_ne_zero hi))
            omega
          have htri0 : S i 0 = 0 := hTri (rows i) (cols 0) (Or.inr (by omega))
          rw [htri0, mul_zero, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ 0)).elim

/-- **Pinkus's Jacobi Total Nonnegativity Criterion.** An `n × n` tridiagonal matrix `A` over an
ordered commutative ring `R` is totally nonnegative if and only if all of its entries and all of its
contiguous principal minors are nonnegative. -/
theorem IsTridiagonal.isTotallyNonneg_iff_hasNonnegContiguousPrincipalMinors {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {A : Matrix (Fin n) (Fin n) R}
    (hTri : A.IsTridiagonal) :
    A.IsTotallyNonneg ↔
      (∀ i j : Fin n, 0 ≤ A i j) ∧ A.HasNonnegContiguousPrincipalMinors := by
  refine ⟨fun hA ↦ ⟨fun i j ↦ ?_, hA.hasNonnegContiguousPrincipalMinors⟩,
    fun ⟨hE, hP⟩ ↦ hTri.isTotallyNonneg_of_hasNonnegContiguousPrincipalMinors hE hP⟩
  have h1 : IsTotallyNonnegRect A := hA
  exact h1.entry_nonneg i j

end FiniteJacobi

/-! ### 2. Infinite `ℕ × ℕ` Tridiagonal Matrices -/

section InfiniteJacobi

/-- An infinite matrix `A : Matrix ℕ ℕ R` is *tridiagonal* when `A i j = 0` whenever `i + 1 < j`
or `j + 1 < i`. -/
def IsInfTridiagonal {R : Type*} [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, (i + 1 < j ∨ j + 1 < i) → A i j = 0

/-- Definitional unfolding of `Matrix.IsInfTridiagonal`. -/
theorem isInfTridiagonal_def {R : Type*} [Zero R] (A : Matrix ℕ ℕ R) :
    A.IsInfTridiagonal = (∀ i j : ℕ, (i + 1 < j ∨ j + 1 < i) → A i j = 0) := by
  rfl

/-- Pointwise characterization of `Matrix.IsInfTridiagonal`. -/
theorem isInfTridiagonal_iff {R : Type*} [Zero R] {A : Matrix ℕ ℕ R} :
    A.IsInfTridiagonal ↔ ∀ i j : ℕ, (i + 1 < j ∨ j + 1 < i) → A i j = 0 := by
  rfl

/-- The `k × k` contiguous principal submatrix of `A : Matrix ℕ ℕ R` starting at row/column `i₀`. -/
def infContiguousPrincipalSubmatrix {R : Type*} (A : Matrix ℕ ℕ R) (i₀ k : ℕ) :
    Matrix (Fin k) (Fin k) R :=
  A.submatrix (fun a ↦ i₀ + a.val) (fun b ↦ i₀ + b.val)

/-- Definitional unfolding of `Matrix.infContiguousPrincipalSubmatrix`. -/
theorem infContiguousPrincipalSubmatrix_def {R : Type*} (A : Matrix ℕ ℕ R) (i₀ k : ℕ) :
    A.infContiguousPrincipalSubmatrix i₀ k =
      A.submatrix (fun a ↦ i₀ + a.val) (fun b ↦ i₀ + b.val) := by
  rfl

/-- Entrywise evaluation of `Matrix.infContiguousPrincipalSubmatrix`. -/
@[simp, grind =]
theorem infContiguousPrincipalSubmatrix_apply {R : Type*} (A : Matrix ℕ ℕ R) (i₀ k : ℕ)
    (a b : Fin k) :
    A.infContiguousPrincipalSubmatrix i₀ k a b = A (i₀ + a.val) (i₀ + b.val) := by
  rfl

/-- Sufficiency of Pinkus's Jacobi criterion for infinite `ℕ × ℕ` tridiagonal matrices. -/
theorem IsInfTridiagonal.isTotallyNonneg_of_contiguousPrincipal {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {A : Matrix ℕ ℕ R} (hTri : A.IsInfTridiagonal)
    (hEntry : ∀ i j : ℕ, 0 ≤ A i j)
    (hPrin : ∀ i₀ k : ℕ, 0 ≤ (A.infContiguousPrincipalSubmatrix i₀ k).det) :
    A.IsTotallyNonneg := by
  intro k rows cols hr hc
  let N : ℕ := (Finset.univ.sup rows ⊔ Finset.univ.sup cols) + 1
  let B : Matrix (Fin N) (Fin N) R := A.submatrix Fin.val Fin.val
  have hBTri : B.IsTridiagonal := fun i j hij ↦ hTri i.val j.val hij
  have hBEntry : ∀ i j : Fin N, 0 ≤ B i j := fun i j ↦ hEntry i.val j.val
  have hBPrin : B.HasNonnegContiguousPrincipalMinors := by
    intro m i₀ hm
    have heq : B.contiguousSubmatrix m hm hm = A.infContiguousPrincipalSubmatrix i₀ m := by
      ext a b; rfl
    rw [heq]
    exact hPrin i₀ m
  have hBTP : B.IsTotallyNonneg :=
    hBTri.isTotallyNonneg_of_hasNonnegContiguousPrincipalMinors hBEntry hBPrin
  let rows' : Fin k → Fin N := fun a ↦
    ⟨rows a, Nat.lt_succ_of_le (le_trans (Finset.le_sup (Finset.mem_univ a)) le_sup_left)⟩
  let cols' : Fin k → Fin N := fun b ↦
    ⟨cols b, Nat.lt_succ_of_le (le_trans (Finset.le_sup (Finset.mem_univ b)) le_sup_right)⟩
  have hr' : StrictMono rows' := fun a b hab ↦ Fin.lt_def.mpr (hr hab)
  have hc' : StrictMono cols' := fun a b hab ↦ Fin.lt_def.mpr (hc hab)
  have hsub : A.submatrix rows cols = B.submatrix rows' cols' := by ext a b; rfl
  rw [hsub]
  exact hBTP hr' hc'

/-- **Infinite Jacobi Total Nonnegativity Criterion.** An `ℕ × ℕ` tridiagonal matrix `A` over an
ordered commutative ring `R` is totally nonnegative if and only if all of its entries and all of its
finite contiguous principal minors are nonnegative. -/
theorem IsInfTridiagonal.isTotallyNonneg_iff {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix ℕ ℕ R} (hTri : A.IsInfTridiagonal) :
    A.IsTotallyNonneg ↔
      (∀ i j : ℕ, 0 ≤ A i j) ∧
      ∀ i₀ k : ℕ, 0 ≤ (A.infContiguousPrincipalSubmatrix i₀ k).det := by
  refine ⟨fun hA ↦ ⟨fun i j ↦ ?_, fun i₀ k ↦ ?_⟩,
    fun ⟨hE, hP⟩ ↦ hTri.isTotallyNonneg_of_contiguousPrincipal hE hP⟩
  · have h1 : IsTotallyNonnegRect A := hA
    exact h1.entry_nonneg i j
  · have hsm : StrictMono (fun a : Fin k ↦ i₀ + a.val) :=
      fun a b hab ↦ Nat.add_lt_add_left (Fin.lt_def.mp hab) i₀
    exact hA hsm hsm

end InfiniteJacobi

/-! ### 3. Tridiagonal Toeplitz Determinants and Negative-Discriminant Sign Oscillation -/

section TridiagonalToeplitz

/-- The `n × n` tridiagonal Toeplitz matrix with subdiagonal `a₂`, main diagonal `a₁`, and
superdiagonal `a₀`. -/
def tridiagonalToeplitz {R : Type*} [Zero R] (a₂ a₁ a₀ : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  tridiagonalMatrix (fun _ ↦ a₂) (fun _ ↦ a₁) (fun _ ↦ a₀) n

/-- Definitional unfolding of `Matrix.tridiagonalToeplitz`. -/
theorem tridiagonalToeplitz_def {R : Type*} [Zero R] (a₂ a₁ a₀ : R) (n : ℕ) :
    tridiagonalToeplitz a₂ a₁ a₀ n =
      tridiagonalMatrix (fun _ ↦ a₂) (fun _ ↦ a₁) (fun _ ↦ a₀) n := by
  rfl

/-- Entrywise evaluation of `Matrix.tridiagonalToeplitz`. -/
@[simp, grind =]
theorem tridiagonalToeplitz_apply {R : Type*} [Zero R] (a₂ a₁ a₀ : R) {n : ℕ} (i j : Fin n) :
    tridiagonalToeplitz a₂ a₁ a₀ n i j =
      if (i : ℕ) = j then a₁
      else if (i : ℕ) + 1 = j then a₀
      else if (i : ℕ) = (j : ℕ) + 1 then a₂
      else 0 := by
  rfl

/-- Every `Matrix.tridiagonalToeplitz` matrix satisfies `Matrix.IsTridiagonal`. -/
@[simp]
theorem isTridiagonal_tridiagonalToeplitz {R : Type*} [Zero R] (a₂ a₁ a₀ : R) (n : ℕ) :
    (tridiagonalToeplitz a₂ a₁ a₀ n).IsTridiagonal :=
  isTridiagonal_tridiagonalMatrix _ _ _ n

/-- Determinant of `tridiagonalToeplitz a₂ a₁ a₀ 0`. -/
theorem det_tridiagonalToeplitz_zero {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) :
    (tridiagonalToeplitz a₂ a₁ a₀ 0).det = 1 :=
  det_tridiagonalMatrix_zero _ _ _

/-- Determinant of `tridiagonalToeplitz a₂ a₁ a₀ 1`. -/
theorem det_tridiagonalToeplitz_one {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) :
    (tridiagonalToeplitz a₂ a₁ a₀ 1).det = a₁ :=
  det_tridiagonalMatrix_one _ _ _

/-- Three-term determinant recurrence for `Matrix.tridiagonalToeplitz`. -/
theorem det_tridiagonalToeplitz_add_two {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) (n : ℕ) :
    (tridiagonalToeplitz a₂ a₁ a₀ (n + 2)).det =
      a₁ * (tridiagonalToeplitz a₂ a₁ a₀ (n + 1)).det -
        a₂ * a₀ * (tridiagonalToeplitz a₂ a₁ a₀ n).det :=
  det_tridiagonalMatrix_add_two (fun _ ↦ a₂) (fun _ ↦ a₁) (fun _ ↦ a₀) n

/-- Determinant of `tridiagonalToeplitz a₂ a₁ a₀ 2`. -/
theorem det_tridiagonalToeplitz_two {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) :
    (tridiagonalToeplitz a₂ a₁ a₀ 2).det = a₁ ^ 2 - a₂ * a₀ := by
  rw [det_tridiagonalToeplitz_add_two, det_tridiagonalToeplitz_one, det_tridiagonalToeplitz_zero]
  ring

/-- **Symmetric homogeneous characteristic-root expansion.** Over any commutative ring `R`, if
`r₁ + r₂ = a₁` and `r₁ * r₂ = a₂ * a₀`, then
`(tridiagonalToeplitz a₂ a₁ a₀ n).det = ∑ k ∈ Finset.range (n + 1), r₁ ^ (n - k) * r₂ ^ k`. -/
theorem det_tridiagonalToeplitz_eq_sum_pow {R : Type*} [CommRing R] {a₂ a₁ a₀ r₁ r₂ : R}
    (hsum : r₁ + r₂ = a₁) (hprod : r₁ * r₂ = a₂ * a₀) (n : ℕ) :
    (tridiagonalToeplitz a₂ a₁ a₀ n).det =
      ∑ k ∈ Finset.range (n + 1), r₁ ^ (n - k) * r₂ ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [det_tridiagonalToeplitz_one, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum]
    | m + 2 =>
      rw [det_tridiagonalToeplitz_add_two, ih (m + 1) (by omega), ih m (by omega),
        ← hsum, ← hprod]
      have hstep : ∀ s : ℕ,
          ∑ k ∈ Finset.range (s + 2), r₁ ^ (s + 1 - k) * r₂ ^ k =
            r₁ * (∑ k ∈ Finset.range (s + 1), r₁ ^ (s - k) * r₂ ^ k) + r₂ ^ (s + 1) := by
        intro s
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : s + 1 - k = (s - k) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      rw [hstep (m + 1), hstep m]
      ring

/-- One-step root recurrence `(tridiagonalToeplitz a₂ a₁ a₀ (n + 1)).det =
r₁ * (tridiagonalToeplitz a₂ a₁ a₀ n).det + r₂ ^ (n + 1)`. -/
theorem det_tridiagonalToeplitz_succ_of_roots {R : Type*} [CommRing R] {a₂ a₁ a₀ r₁ r₂ : R}
    (hsum : r₁ + r₂ = a₁) (hprod : r₁ * r₂ = a₂ * a₀) (n : ℕ) :
    (tridiagonalToeplitz a₂ a₁ a₀ (n + 1)).det =
      r₁ * (tridiagonalToeplitz a₂ a₁ a₀ n).det + r₂ ^ (n + 1) := by
  rw [det_tridiagonalToeplitz_eq_sum_pow hsum hprod (n + 1),
    det_tridiagonalToeplitz_eq_sum_pow hsum hprod n, Finset.sum_range_succ, Nat.sub_self,
    pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hsub, pow_succ']
  ring

/-- Telescoping distinct-root identity `(r₁ - r₂) * (tridiagonalToeplitz a₂ a₁ a₀ n).det =
r₁ ^ (n + 1) - r₂ ^ (n + 1)`. -/
theorem sub_mul_det_tridiagonalToeplitz_eq_pow_sub_pow {R : Type*} [CommRing R]
    {a₂ a₁ a₀ r₁ r₂ : R} (hsum : r₁ + r₂ = a₁) (hprod : r₁ * r₂ = a₂ * a₀) (n : ℕ) :
    (r₁ - r₂) * (tridiagonalToeplitz a₂ a₁ a₀ n).det = r₁ ^ (n + 1) - r₂ ^ (n + 1) := by
  induction n with
  | zero =>
    rw [det_tridiagonalToeplitz_zero]
    ring
  | succ m ih =>
    rw [det_tridiagonalToeplitz_succ_of_roots hsum hprod m]
    linear_combination r₁ * ih

/-- Repeated-root closed form `(tridiagonalToeplitz a₂ a₁ a₀ n).det = (n + 1) * r ^ n` when
`2 * r = a₁` and `r ^ 2 = a₂ * a₀`. -/
theorem det_tridiagonalToeplitz_of_double_root {R : Type*} [CommRing R] {a₂ a₁ a₀ r : R}
    (hsum : 2 * r = a₁) (hprod : r ^ 2 = a₂ * a₀) (n : ℕ) :
    (tridiagonalToeplitz a₂ a₁ a₀ n).det = (n + 1 : R) * r ^ n := by
  have hs : r + r = a₁ := by linear_combination hsum
  have hp : r * r = a₂ * a₀ := by linear_combination hprod
  rw [det_tridiagonalToeplitz_eq_sum_pow hs hp n]
  have hconst : ∀ k ∈ Finset.range (n + 1), r ^ (n - k) * r ^ k = r ^ n := by
    intro k hk
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- Over `ℝ`, if `0 ≤ a₀`, `0 ≤ a₁`, `0 ≤ a₂`, and `0 ≤ a₁ ^ 2 - 4 * a₀ * a₂`, then every
tridiagonal Toeplitz determinant `(tridiagonalToeplitz a₂ a₁ a₀ n).det` is nonnegative. -/
theorem det_tridiagonalToeplitz_nonneg_of_discrim_nonneg {a₂ a₁ a₀ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀) (hΔ : 0 ≤ a₁ ^ 2 - 4 * a₀ * a₂) (n : ℕ) :
    0 ≤ (tridiagonalToeplitz a₂ a₁ a₀ n).det := by
  let s : ℝ := Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)
  let r₁ : ℝ := (a₁ + s) / 2
  let r₂ : ℝ := (a₁ - s) / 2
  have hs_le : s ≤ a₁ := by
    rw [← Real.sqrt_sq ha₁]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hr₁ : 0 ≤ r₁ := div_nonneg (add_nonneg ha₁ (Real.sqrt_nonneg _)) (by norm_num)
  have hr₂ : 0 ≤ r₂ := div_nonneg (sub_nonneg.mpr hs_le) (by norm_num)
  have hsum : r₁ + r₂ = a₁ := by ring
  have hprod : r₁ * r₂ = a₂ * a₀ := by
    have hsq : s ^ 2 = a₁ ^ 2 - 4 * a₀ * a₂ := Real.sq_sqrt hΔ
    dsimp [r₁, r₂]
    nlinarith
  rw [det_tridiagonalToeplitz_eq_sum_pow hsum hprod n]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hr₁ _) (pow_nonneg hr₂ _)

/-- Over `ℝ`, if `0 ≤ a₂`, `0 ≤ a₁`, `0 ≤ a₀`, and `0 ≤ a₁ ^ 2 - 4 * a₀ * a₂`, then the `n × n`
tridiagonal Toeplitz matrix `tridiagonalToeplitz a₂ a₁ a₀ n` is totally nonnegative. -/
theorem isTotallyNonneg_tridiagonalToeplitz_of_discrim_nonneg {a₂ a₁ a₀ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀) (hΔ : 0 ≤ a₁ ^ 2 - 4 * a₀ * a₂) (n : ℕ) :
    (tridiagonalToeplitz a₂ a₁ a₀ n).IsTotallyNonneg := by
  have htri : (tridiagonalToeplitz a₂ a₁ a₀ n).IsTridiagonal :=
    isTridiagonal_tridiagonalToeplitz a₂ a₁ a₀ n
  refine htri.isTotallyNonneg_of_hasNonnegContiguousPrincipalMinors
    (fun i j ↦ ?_) (fun k i₀ h ↦ ?_)
  · rw [tridiagonalToeplitz_apply]
    split_ifs
    · exact ha₁
    · exact ha₀
    · exact ha₂
    · exact le_rfl
  · have hsub : (tridiagonalToeplitz a₂ a₁ a₀ n).contiguousSubmatrix k h h =
        tridiagonalToeplitz a₂ a₁ a₀ k := by
      ext a b
      simp only [contiguousSubmatrix_apply, tridiagonalToeplitz_apply]
      split_ifs <;> first | rfl | omega
    rw [hsub]
    exact det_tridiagonalToeplitz_nonneg_of_discrim_nonneg ha₂ ha₁ ha₀ hΔ k

/-- **Negative-discriminant sign oscillation.** For any `a₂, a₁, a₀ : ℝ` satisfying
`a₁ ^ 2 - 4 * a₀ * a₂ < 0`, there exists `n ≥ 1` such that
`(tridiagonalToeplitz a₂ a₁ a₀ n).det < 0`. -/
theorem exists_det_tridiagonalToeplitz_lt_zero {a₂ a₁ a₀ : ℝ}
    (hΔ : a₁ ^ 2 - 4 * a₀ * a₂ < 0) :
    ∃ n : ℕ, 1 ≤ n ∧ (tridiagonalToeplitz a₂ a₁ a₀ n).det < 0 := by
  by_cases ha₁ : a₁ < 0
  · exact ⟨1, le_rfl, by simpa using ha₁⟩
  · push Not at ha₁
    have hprod_pos : 0 < a₀ * a₂ := by nlinarith [sq_nonneg a₁]
    let r : ℝ := Real.sqrt (a₀ * a₂)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hprod_pos
    have hr_sq : r ^ 2 = a₀ * a₂ := Real.sq_sqrt hprod_pos.le
    let x : ℝ := a₁ / (2 * r)
    have hx_nonneg : 0 ≤ x := div_nonneg ha₁ (by positivity)
    have hx_lt_one : x < 1 := by
      rw [div_lt_one (by positivity)]
      have hlt : a₁ ^ 2 < (2 * r) ^ 2 := by nlinarith [hr_sq]
      nlinarith [ha₁, hr_pos]
    let θ : ℝ := Real.arccos x
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hx_lt_one
    have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx_nonneg
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hcos : Real.cos θ = x := Real.cos_arccos (by linarith) hx_lt_one.le
    have h2rcos : 2 * r * Real.cos θ = a₁ := by
      rw [hcos]
      dsimp [x]
      field_simp [hr_pos.ne']
    have hcheb : ∀ m : ℕ,
        (tridiagonalToeplitz a₂ a₁ a₀ m).det * Real.sin θ =
          r ^ m * Real.sin ((m + 1 : ℝ) * θ) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        match m with
        | 0 => simp
        | 1 =>
          rw [det_tridiagonalToeplitz_one]
          have h2 : ((1 : ℕ) + 1 : ℝ) * θ = 2 * θ := by push_cast; ring
          rw [h2, Real.sin_two_mul, pow_one]
          linear_combination -Real.sin θ * h2rcos
        | k + 2 =>
          rw [det_tridiagonalToeplitz_add_two, sub_mul, mul_assoc a₁,
            ih (k + 1) (by omega), mul_assoc (a₂ * a₀), ih k (by omega)]
          have htrig :
              Real.sin ((k + 2 + 1 : ℕ) * θ) =
                2 * Real.cos θ * Real.sin ((k + 1 + 1 : ℕ) * θ) -
                  Real.sin ((k + 1 : ℝ) * θ) := by
            have ha : ((k + 2 + 1 : ℕ) : ℝ) * θ = ((k + 1 + 1 : ℕ) : ℝ) * θ + θ := by
              push_cast; ring
            have hb : ((k + 1 : ℝ) * θ) = ((k + 1 + 1 : ℕ) : ℝ) * θ - θ := by
              push_cast; ring
            rw [ha, hb, Real.sin_add, Real.sin_sub]
            ring
          push_cast at htrig ⊢
          rw [htrig, ← h2rcos]
          have hr2 : a₂ * a₀ = r ^ 2 := by linarith [hr_sq]
          rw [hr2]
          ring
    let m : ℕ := Nat.floor (Real.pi / θ)
    have hdiv_ge_two : 2 ≤ Real.pi / θ := by
      rw [le_div_iff₀ hθ_pos]
      linarith
    have hm_ge_two : 2 ≤ m := Nat.le_floor hdiv_ge_two
    have hm_le : (m : ℝ) ≤ Real.pi / θ := Nat.floor_le (by positivity)
    have hlt_succ : Real.pi / θ < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.pi / θ)
    have hpi_lt : Real.pi < ((m : ℝ) + 1) * θ := (div_lt_iff₀ hθ_pos).mp hlt_succ
    have hlt_2pi : ((m : ℝ) + 1) * θ < 2 * Real.pi := by
      have hm_theta : (m : ℝ) * θ ≤ Real.pi := (le_div_iff₀ hθ_pos).mp hm_le
      linarith [Real.pi_pos]
    have hsin_neg : Real.sin (((m : ℝ) + 1) * θ) < 0 := by
      have hpos' : 0 < Real.sin ((((m : ℝ) + 1) * θ) - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hpos'
      linarith
    have hrhs_neg : r ^ m * Real.sin (((m : ℝ) + 1) * θ) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hr_pos m) hsin_neg
    have hdet_sin_neg : (tridiagonalToeplitz a₂ a₁ a₀ m).det * Real.sin θ < 0 := by
      rw [hcheb m]
      exact hrhs_neg
    refine ⟨m, by omega, ?_⟩
    by_contra hge
    push Not at hge
    linarith [mul_nonneg hge hsin_pos.le]

end TridiagonalToeplitz

/-! ### 4. Sharpness Counterexample -/

section Witnesses

/-- Sharpness counterexample on `Fin 3`: there exists a `3 × 3` tridiagonal matrix over `ℝ` with
nonnegative entries and nonnegative leading principal minors (`i₀ = 0`) that is not totally
nonnegative because its trailing `2 × 2` contiguous principal minor (`i₀ = 1`) is `-1 < 0`. -/
theorem exists_isTridiagonal_leadPrincipal_nonneg_not_isTotallyNonneg :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsTridiagonal ∧
      (∀ i j : Fin 3, 0 ≤ A i j) ∧
      (∀ (k : ℕ) (h : 0 + k ≤ 3), 0 ≤ (A.contiguousSubmatrix k h h).det) ∧
      ¬ A.IsTotallyNonneg := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 1 => 1
      | 1, 1 => 1
      | 1, 2 => 1
      | 2, 1 => 2
      | 2, 2 => 1
      | _, _ => 0
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro k h
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · simp
    · rw [Matrix.det_fin_one]
      norm_num [A, contiguousSubmatrix_apply]
    · rw [Matrix.det_fin_two]
      norm_num [A, contiguousSubmatrix_apply]
    · rw [Matrix.det_fin_three]
      norm_num [A, contiguousSubmatrix_apply]
  · intro hTP
    have hprin := hTP.hasNonnegContiguousPrincipalMinors (k := 2) (i₀ := 1) (by omega)
    rw [Matrix.det_fin_two] at hprin
    norm_num [A, contiguousSubmatrix_apply] at hprin

end Witnesses

end Matrix
