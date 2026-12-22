module

public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.Optimization.Complementarity.Basic

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# N-Matrices, Pivot Schur Complements, and Parthasarathy–Ravindran Characterizations

This module defines N-matrices (`Matrix.IsNMatrix`)—square matrices whose nonempty finite
principal minors are strictly negative—and develops their algebraic closure properties, their
`1 × 1` pivot Schur complement bridge to P-matrices, and the Parthasarathy–Ravindran sign
non-reversal and linear complementarity characterizations:

1. **Definition, negativity, and nonsingularity**: `Matrix.IsNMatrix`, `Matrix.isNMatrix_def`,
   `Matrix.isNMatrix_iff`, negativity of diagonal entries (`Matrix.IsNMatrix.diag_neg`), full
   determinant negativity on nonempty finite index types (`Matrix.IsNMatrix.det_neg`), determinant
   nonvanishing (`Matrix.IsNMatrix.det_ne_zero`), injectivity of `Matrix.mulVec`
   (`Matrix.IsNMatrix.mulVec_injective`), invertibility over partially ordered fields
   (`Matrix.IsNMatrix.isUnit`), impossibility of nontrivial diagonal N-matrices
   (`Matrix.not_isNMatrix_diagonal`), and the `2 × 2` criterion (`Matrix.isNMatrix_fin_two_iff`).
2. **Closure properties**: invariance under injective principal submatrices and simultaneous
   permutations (`Matrix.IsNMatrix.submatrix_injective`, `Matrix.IsNMatrix.submatrix_equiv`,
   `Matrix.isNMatrix_submatrix_equiv_iff`), transposition (`Matrix.IsNMatrix.transpose`,
   `Matrix.isNMatrix_transpose_iff`), positive scalar multiplication (`Matrix.IsNMatrix.smul`,
   `Matrix.isNMatrix_smul_iff`), and positive left and right diagonal scaling
   (`Matrix.IsNMatrix.diagonal_mul`, `Matrix.isNMatrix_diagonal_mul_iff`,
   `Matrix.IsNMatrix.mul_diagonal`, `Matrix.isNMatrix_mul_diagonal_iff`).
3. **Pivot `1 × 1` Schur complement and P-matrix bridge**: `Matrix.schurComplementEntry` at a
   pivot index `k : Fin (m + 1)`, exact principal minor quotient formula
   `Matrix.principalMinor_schurComplementEntry`, vector action identity
   `Matrix.schurComplementEntry_mulVec` (and kernel specialization
   `Matrix.schurComplementEntry_mulVec_of_eq_zero`), and the theorems that every `1 × 1` pivot
   Schur complement of either a P-matrix or an N-matrix over a linearly ordered field is a P-matrix
   (`Matrix.IsPMatrix.schurComplement_isPMatrix`, `Matrix.IsNMatrix.schurComplement_isPMatrix`).
4. **Parthasarathy–Ravindran sign non-reversal characterization**: for an entrywise strictly
   negative matrix `A : Matrix ι ι R` over a linearly ordered field, `A` is an N-matrix if and
   only if every mixed-sign vector `x : ι → R` (having both a positive and a negative coordinate)
   admits a coordinate `i` with `0 < x i * (A *ᵥ x) i` (`Matrix.IsNMatrix.exists_mul_mulVec_pos`,
   `Matrix.isNMatrix_of_forall_exists_mul_mulVec_pos`,
   `Matrix.isNMatrix_iff_forall_exists_mul_mulVec_pos`).
5. **Parthasarathy–Ravindran linear complementarity characterization**: for an entrywise strictly
   negative real matrix `A : Matrix ι ι ℝ` on a nonempty finite index type, `A` is an N-matrix if
   and only if for every strictly positive vector `q : ι → ℝ`, `Complementarity.IsLCPSolution A q`
   has a unique nonzero solution `x ≠ 0` and hence solution set `{0, x}` of cardinality two
   (`Matrix.IsNMatrix.eq_of_isLCPSolution_ne_zero`,
   `Matrix.IsNMatrix.exists_nonzero_isLCPSolution`,
   `Matrix.IsNMatrix.existsUnique_nonzero_isLCPSolution`, `Matrix.IsNMatrix.lcp_two_solutions`,
   `Matrix.isNMatrix_of_lcp_two_solutions`, `Matrix.isNMatrix_iff_lcp_two_solutions`,
   `Matrix.isNMatrix_iff_existsUnique_nonzero_isLCPSolution`).
6. **Nontrivial and sharpness witnesses**: an entrywise negative `2 × 2` real N-matrix, a
   non-symmetric `2 × 2` real N-matrix with positive off-diagonal entries violating mixed-sign
   non-reversal (demonstrating sharpness of `∀ i j, A i j < 0`), and an entrywise negative `2 × 2`
   real matrix with positive determinant failing `Matrix.IsNMatrix`.

## Main declarations

- `Matrix.IsNMatrix`, `Matrix.isNMatrix_def`, `Matrix.isNMatrix_iff`,
  `Matrix.IsNMatrix.principalMinor_neg`, `Matrix.IsNMatrix.diag_neg`, `Matrix.IsNMatrix.det_neg`,
  `Matrix.IsNMatrix.det_ne_zero`, `Matrix.IsNMatrix.mulVec_injective`, `Matrix.IsNMatrix.isUnit`,
  `Matrix.not_isNMatrix_diagonal`, `Matrix.isNMatrix_fin_two_iff`.
- `Matrix.IsNMatrix.submatrix_injective`, `Matrix.IsNMatrix.submatrix_equiv`,
  `Matrix.isNMatrix_submatrix_equiv_iff`, `Matrix.IsNMatrix.transpose`,
  `Matrix.isNMatrix_transpose_iff`, `Matrix.IsNMatrix.smul`, `Matrix.isNMatrix_smul_iff`,
  `Matrix.isNMatrix_diagonal_mul_iff`, `Matrix.IsNMatrix.diagonal_mul`,
  `Matrix.isNMatrix_mul_diagonal_iff`, `Matrix.IsNMatrix.mul_diagonal`.
- `Matrix.schurComplementEntry`, `Matrix.schurComplementEntry_def`,
  `Matrix.schurComplementEntry_apply`, `Matrix.principalMinor_schurComplementEntry`,
  `Matrix.schurComplementEntry_mulVec`, `Matrix.schurComplementEntry_mulVec_of_eq_zero`,
  `Matrix.IsPMatrix.schurComplement_isPMatrix`, `Matrix.IsNMatrix.schurComplement_isPMatrix`.
- `Matrix.IsNMatrix.exists_mul_mulVec_pos`, `Matrix.isNMatrix_of_forall_exists_mul_mulVec_pos`,
  `Matrix.isNMatrix_iff_forall_exists_mul_mulVec_pos`.
- `Matrix.IsNMatrix.eq_of_isLCPSolution_ne_zero`,
  `Matrix.IsNMatrix.exists_nonzero_isLCPSolution`,
  `Matrix.IsNMatrix.existsUnique_nonzero_isLCPSolution`, `Matrix.IsNMatrix.lcp_two_solutions`,
  `Matrix.isNMatrix_of_lcp_two_solutions`, `Matrix.isNMatrix_iff_lcp_two_solutions`,
  `Matrix.isNMatrix_iff_existsUnique_nonzero_isLCPSolution`.
- `Matrix.exists_isNMatrix_entry_neg_twoByTwo`,
  `Matrix.exists_isNMatrix_entry_pos_not_snr_twoByTwo`,
  `Matrix.exists_entry_neg_not_isNMatrix_twoByTwo`.

## References

* Projesh Nath Choudhury, *Total negativity: Characterizations and single-vector tests*,
  arXiv:2103.13384 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Definition, diagonal negativity, and nonsingularity -/

section Definition

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- A square matrix `A : Matrix ι ι R` is an **N-matrix** if every nonempty finite principal minor
`A.principalMinor s` is strictly negative. -/
def IsNMatrix (A : Matrix ι ι R) : Prop :=
  ∀ s : Finset ι, s.Nonempty → A.principalMinor s < 0

/-- Definitional expansion of `Matrix.IsNMatrix`. -/
theorem isNMatrix_def (A : Matrix ι ι R) :
    A.IsNMatrix ↔ ∀ s : Finset ι, s.Nonempty → A.principalMinor s < 0 :=
  Iff.rfl

/-- `A.IsNMatrix` holds if and only if every nonempty finite principal minor is negative. -/
@[simp, grind =]
theorem isNMatrix_iff {A : Matrix ι ι R} :
    A.IsNMatrix ↔ ∀ s : Finset ι, s.Nonempty → A.principalMinor s < 0 :=
  Iff.rfl

/-- Every nonempty finite principal minor of an N-matrix is strictly negative. -/
theorem IsNMatrix.principalMinor_neg {A : Matrix ι ι R} (hA : A.IsNMatrix) {s : Finset ι}
    (hs : s.Nonempty) : A.principalMinor s < 0 :=
  hA s hs

/-- Every diagonal entry of an N-matrix is strictly negative. -/
theorem IsNMatrix.diag_neg {A : Matrix ι ι R} (hA : A.IsNMatrix) (i : ι) : A i i < 0 := by
  simpa [principalMinor_singleton] using hA.principalMinor_neg (Finset.singleton_nonempty i)

/-- No diagonal matrix over a strict ordered commutative ring on a nontrivial index type can be
an N-matrix, because two negative diagonal entries force a positive `2 × 2` principal minor. -/
theorem not_isNMatrix_diagonal [Nontrivial ι] [IsStrictOrderedRing R] (d : ι → R) :
    ¬ (diagonal d).IsNMatrix := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  have hneg : (diagonal d).principalMinor ({a, b} : Finset ι) < 0 :=
    h.principalMinor_neg ⟨a, Finset.mem_insert_self a {b}⟩
  rw [principalMinor_def, det_submatrix_diagonal d Subtype.val_injective, Finset.prod_coe_sort,
    Finset.prod_pair hab] at hneg
  have hda : d a < 0 := by simpa using h.diag_neg a
  have hdb : d b < 0 := by simpa using h.diag_neg b
  exact not_lt_of_ge (mul_pos_of_neg_of_neg hda hdb).le hneg

end Definition

section FinTwo

/-- Explicit characterization of `2 × 2` N-matrices: `A : Matrix (Fin 2) (Fin 2) R` is an
N-matrix if and only if both diagonal entries and `A.det` are strictly negative. -/
theorem isNMatrix_fin_two_iff {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin 2) (Fin 2) R} :
    A.IsNMatrix ↔ A 0 0 < 0 ∧ A 1 1 < 0 ∧ A.det < 0 := by
  refine ⟨fun hA ↦ ⟨hA.diag_neg 0, hA.diag_neg 1, ?_⟩, fun ⟨h0, h1, hdet⟩ ↦ ?_⟩
  · rw [← principalMinor_univ]
    exact hA.principalMinor_neg Finset.univ_nonempty
  · rw [isNMatrix_iff]
    intro s hs
    by_cases hs0 : (0 : Fin 2) ∈ s <;> by_cases hs1 : (1 : Fin 2) ∈ s
    · have hsu : s = Finset.univ := by ext i; fin_cases i <;> simp [hs0, hs1]
      rwa [hsu, principalMinor_univ]
    · have hsu : s = {0} := by ext i; fin_cases i <;> simp [hs0, hs1]
      rwa [hsu, principalMinor_singleton]
    · have hsu : s = {1} := by ext i; fin_cases i <;> simp [hs0, hs1]
      rwa [hsu, principalMinor_singleton]
    · exfalso
      obtain ⟨i, hi⟩ := hs
      fin_cases i <;> simp_all

end FinTwo

section DetAndUnit

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- Every finite N-matrix on a nonempty index type has strictly negative determinant. -/
theorem IsNMatrix.det_neg [Nonempty ι] {A : Matrix ι ι R} (hA : A.IsNMatrix) : A.det < 0 := by
  rw [← principalMinor_univ]
  exact hA.principalMinor_neg Finset.univ_nonempty

/-- Every finite N-matrix over a nontrivial partially ordered commutative ring has nonzero
determinant (including empty index types, where `det = 1`). -/
theorem IsNMatrix.det_ne_zero [NeZero (1 : R)] {A : Matrix ι ι R} (hA : A.IsNMatrix) :
    A.det ≠ 0 := by
  rw [← principalMinor_univ]
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h | h
  · rw [h, principalMinor_empty]
    exact one_ne_zero
  · exact (hA.principalMinor_neg h).ne

/-- Every finite N-matrix over a partially ordered domain acts injectively via `Matrix.mulVec`. -/
theorem IsNMatrix.mulVec_injective [IsDomain R] {A : Matrix ι ι R} (hA : A.IsNMatrix) :
    Function.Injective A.mulVec :=
  mulVec_injective_of_det_ne_zero hA.det_ne_zero

end DetAndUnit

section FieldUnit

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R] [PartialOrder R]

/-- Every finite N-matrix over a partially ordered field is a unit. -/
theorem IsNMatrix.isUnit {A : Matrix ι ι R} (hA : A.IsNMatrix) : IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr hA.det_ne_zero.isUnit

end FieldUnit

/-! ### Closure properties -/

section Closure

variable {ι κ R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- Any principal submatrix of an N-matrix along an injective index map is an N-matrix. -/
theorem IsNMatrix.submatrix_injective [DecidableEq κ] {A : Matrix ι ι R} (hA : A.IsNMatrix)
    {e : κ → ι} (he : Function.Injective e) : (A.submatrix e e).IsNMatrix := by
  rw [isNMatrix_iff]
  intro s hs
  let emb : κ ↪ ι := ⟨e, he⟩
  change (A.submatrix emb emb).principalMinor s < 0
  rw [principalMinor_submatrix A emb s]
  exact hA.principalMinor_neg (Finset.Nonempty.map hs)

/-- Simultaneous permutation of rows and columns preserves `Matrix.IsNMatrix`. -/
theorem IsNMatrix.submatrix_equiv [DecidableEq κ] {A : Matrix ι ι R} (hA : A.IsNMatrix)
    (e : κ ≃ ι) : (A.submatrix e e).IsNMatrix :=
  hA.submatrix_injective e.injective

/-- Simultaneous permutation of rows and columns preserves and reflects `Matrix.IsNMatrix`. -/
@[grind =]
theorem isNMatrix_submatrix_equiv_iff [DecidableEq κ] {A : Matrix ι ι R} (e : κ ≃ ι) :
    (A.submatrix e e).IsNMatrix ↔ A.IsNMatrix :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-- The transpose of an N-matrix is an N-matrix. -/
theorem IsNMatrix.transpose {A : Matrix ι ι R} (hA : A.IsNMatrix) : Aᵀ.IsNMatrix := by
  rw [isNMatrix_iff]
  intro s hs
  rw [principalMinor_transpose]
  exact hA.principalMinor_neg hs

/-- A square matrix is an N-matrix if and only if its transpose is an N-matrix. -/
@[grind =]
theorem isNMatrix_transpose_iff {A : Matrix ι ι R} : Aᵀ.IsNMatrix ↔ A.IsNMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsNMatrix.transpose⟩

/-- Positive scalar multiplication preserves `Matrix.IsNMatrix`. -/
theorem IsNMatrix.smul [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsNMatrix) {c : R}
    (hc : 0 < c) : (c • A).IsNMatrix := by
  rw [isNMatrix_iff]
  intro s hs
  rw [principalMinor_smul]
  exact mul_neg_of_pos_of_neg (pow_pos hc s.card) (hA.principalMinor_neg hs)

/-- Positive scalar multiplication preserves and reflects `Matrix.IsNMatrix`. -/
theorem isNMatrix_smul_iff [IsStrictOrderedRing R] [PosMulReflectLT R] {A : Matrix ι ι R} {c : R}
    (hc : 0 < c) : (c • A).IsNMatrix ↔ A.IsNMatrix := by
  refine ⟨fun h ↦ isNMatrix_iff.mpr fun s hs ↦ ?_, fun h ↦ h.smul hc⟩
  have hpos : 0 < c ^ s.card * (-A.principalMinor s) := by
    rw [mul_neg, neg_pos, ← principalMinor_smul]
    exact h.principalMinor_neg hs
  exact neg_pos.mp (pos_of_mul_pos_right hpos (pow_nonneg hc.le s.card))

/-- Left multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsNMatrix`. -/
theorem isNMatrix_diagonal_mul_iff [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} {d : ι → R} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsNMatrix ↔ A.IsNMatrix := by
  have hmul : diagonal d * A = of fun i j ↦ d i * A i j := by ext i j; exact diagonal_mul d A i j
  refine ⟨fun h ↦ isNMatrix_iff.mpr fun s hs ↦ ?_, fun h ↦ isNMatrix_iff.mpr fun s hs ↦ ?_⟩
  · have hpos : 0 < (∏ i ∈ s, d i) * (-A.principalMinor s) := by
      rw [mul_neg, neg_pos, ← principalMinor_mul_column, ← hmul]
      exact h.principalMinor_neg hs
    exact neg_pos.mp (pos_of_mul_pos_right hpos (Finset.prod_nonneg fun i _ ↦ (hd i).le))
  · rw [hmul, principalMinor_mul_column]
    exact mul_neg_of_pos_of_neg (Finset.prod_pos fun i _ ↦ hd i) (h.principalMinor_neg hs)

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsNMatrix`. -/
theorem IsNMatrix.diagonal_mul [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} (hA : A.IsNMatrix) {d : ι → R} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsNMatrix :=
  (isNMatrix_diagonal_mul_iff hd).mpr hA

/-- Right multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsNMatrix`. -/
theorem isNMatrix_mul_diagonal_iff [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} {d : ι → R} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsNMatrix ↔ A.IsNMatrix := by
  rw [← isNMatrix_transpose_iff, transpose_mul, diagonal_transpose,
    isNMatrix_diagonal_mul_iff hd, isNMatrix_transpose_iff]

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsNMatrix`. -/
theorem IsNMatrix.mul_diagonal [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} (hA : A.IsNMatrix) {d : ι → R} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsNMatrix :=
  (isNMatrix_mul_diagonal_iff hd).mpr hA

end Closure

/-! ### Pivot `1 × 1` Schur complement and the P-matrix bridge -/

section SchurComplement

/-- The `m × m` Schur complement of `B : Matrix (Fin (m + 1)) (Fin (m + 1)) K` with respect to
the `1 × 1` pivot entry `(k, k)`, obtained by eliminating row and column `k`. -/
def schurComplementEntry {m : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin (m + 1)) : Matrix (Fin m) (Fin m) K :=
  of fun u v ↦ B (k.succAbove u) (k.succAbove v) - B (k.succAbove u) k * B k (k.succAbove v) / B k k

/-- Definitional matrix formula for `Matrix.schurComplementEntry`. -/
theorem schurComplementEntry_def {m : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin (m + 1)) :
    B.schurComplementEntry k = of fun u v ↦
      B (k.succAbove u) (k.succAbove v) - B (k.succAbove u) k * B k (k.succAbove v) / B k k := by
  rfl

/-- Entrywise evaluation of `Matrix.schurComplementEntry`. -/
@[simp, grind =]
theorem schurComplementEntry_apply {m : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin (m + 1)) (u v : Fin m) :
    B.schurComplementEntry k u v =
      B (k.succAbove u) (k.succAbove v) - B (k.succAbove u) k * B k (k.succAbove v) / B k k := by
  rfl

/-- **Quotient formula for principal minors of a `1 × 1` Schur complement**: whenever the pivot
`B k k` is nonzero, the principal minor of `B.schurComplementEntry k` on `T : Finset (Fin m)`
equals the principal minor of `B` on `insert k (T.map ⟨k.succAbove, _⟩)` divided by `B k k`. -/
theorem principalMinor_schurComplementEntry {m : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin (m + 1)) (hk : B k k ≠ 0)
    (T : Finset (Fin m)) :
    (B.schurComplementEntry k).principalMinor T =
      B.principalMinor (insert k (T.map ⟨k.succAbove, Fin.succAbove_right_injective⟩)) / B k k := by
  classical
  let emb : Fin m ↪ Fin (m + 1) := ⟨k.succAbove, Fin.succAbove_right_injective⟩
  let S : Finset (Fin (m + 1)) := insert k (T.map emb)
  let f : Unit ⊕ T → S := fun x ↦ match x with
    | Sum.inl () => ⟨k, Finset.mem_insert_self k _⟩
    | Sum.inr u => ⟨k.succAbove u.val, Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩)⟩
  have hf_inj : Function.Injective f := by
    rintro (⟨⟩ | u) (⟨⟩ | v) h
    · rfl
    · exact absurd (Subtype.ext_iff.mp h).symm (Fin.succAbove_ne k v.val)
    · exact absurd (Subtype.ext_iff.mp h) (Fin.succAbove_ne k u.val)
    · exact congrArg Sum.inr (Subtype.ext (Fin.succAbove_right_injective (Subtype.ext_iff.mp h)))
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases Finset.mem_insert.mp hy with rfl | hyT
    · exact ⟨Sum.inl (), rfl⟩
    · rcases Finset.mem_map.mp hyT with ⟨u, hu, rfl⟩
      exact ⟨Sum.inr ⟨u, hu⟩, rfl⟩
  let e : Unit ⊕ T ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let A₁₁ : Matrix Unit Unit K := of fun _ _ ↦ B k k
  let G : Matrix Unit Unit K := of fun _ _ ↦ (B k k)⁻¹
  let B₁₂ : Matrix Unit T K := of fun _ v ↦ B k (k.succAbove v.val)
  let C₂₁ : Matrix T Unit K := of fun u _ ↦ B (k.succAbove u.val) k
  let D₂₂ : Matrix T T K := of fun u v ↦ B (k.succAbove u.val) (k.succAbove v.val)
  have hblocks : (B.submatrix (Subtype.val : S → Fin (m + 1)) Subtype.val).submatrix e e =
      fromBlocks A₁₁ B₁₂ C₂₁ D₂₂ := by
    ext (⟨⟩ | u) (⟨⟩ | v) <;> rfl
  have hC : C₂₁ * G * A₁₁ = C₂₁ := by
    ext u ⟨⟩
    simp [C₂₁, G, A₁₁, Matrix.mul_apply, inv_mul_cancel_right₀ hk]
  have hschur : D₂₂ - C₂₁ * G * B₁₂ =
      (B.schurComplementEntry k).submatrix (Subtype.val : T → Fin m) Subtype.val := by
    ext u v
    change D₂₂ u v - (C₂₁ * G * B₁₂) u v = B.schurComplementEntry k u.val v.val
    rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.mul_apply,
      Fintype.univ_punit, Finset.sum_singleton, schurComplementEntry_apply, div_eq_mul_inv]
    dsimp only [D₂₂, C₂₁, G, B₁₂, of_apply]
    ring
  have hdetS : B.principalMinor S =
      B k k * (B.schurComplementEntry k).principalMinor T := by
    rw [principalMinor_def, ← det_submatrix_equiv_self e, hblocks,
      det_fromBlocks_of_mul_eq_left B₁₂ D₂₂ hC, hschur, ← principalMinor_def]
    congr 1
    simp [A₁₁]
  rw [eq_div_iff hk, mul_comm]
  exact hdetS.symm

/-- **Gaussian elimination action of `Matrix.schurComplementEntry`**: for `B k k ≠ 0`, applying
`B.schurComplementEntry k` to the restricted vector `x ∘ k.succAbove` eliminates coordinate `k`
from `B *ᵥ x`. -/
theorem schurComplementEntry_mulVec {m : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin (m + 1)) (hk : B k k ≠ 0)
    (x : Fin (m + 1) → K) (u : Fin m) :
    (B.schurComplementEntry k *ᵥ (x ∘ k.succAbove)) u =
      (B *ᵥ x) (k.succAbove u) - B (k.succAbove u) k * (B *ᵥ x) k / B k k := by
  have hrow_u : (B *ᵥ x) (k.succAbove u) =
      B (k.succAbove u) k * x k +
        ∑ v : Fin m, B (k.succAbove u) (k.succAbove v) * x (k.succAbove v) := by
    simp only [mulVec, dotProduct]
    exact Fin.sum_univ_succAbove (fun j ↦ B (k.succAbove u) j * x j) k
  have hrow_k : (B *ᵥ x) k =
      B k k * x k + ∑ v : Fin m, B k (k.succAbove v) * x (k.succAbove v) := by
    simp only [mulVec, dotProduct]
    exact Fin.sum_univ_succAbove (fun j ↦ B k j * x j) k
  have hsum : (B.schurComplementEntry k *ᵥ (x ∘ k.succAbove)) u =
      (∑ v : Fin m, B (k.succAbove u) (k.succAbove v) * x (k.succAbove v)) -
        (B (k.succAbove u) k / B k k) *
          (∑ v : Fin m, B k (k.succAbove v) * x (k.succAbove v)) := by
    simp only [mulVec, dotProduct, schurComplementEntry_apply, Function.comp_apply, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rw [hsum, hrow_u, hrow_k]
  field_simp [hk]
  ring

/-- When `(B *ᵥ x) k = 0` and `B k k ≠ 0`, `B.schurComplementEntry k *ᵥ (x ∘ k.succAbove)` agrees
entrywise with `(B *ᵥ x) ∘ k.succAbove`. -/
theorem schurComplementEntry_mulVec_of_eq_zero {m : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin (m + 1)) (hk : B k k ≠ 0)
    {x : Fin (m + 1) → K} (hxk : (B *ᵥ x) k = 0) (u : Fin m) :
    (B.schurComplementEntry k *ᵥ (x ∘ k.succAbove)) u = (B *ᵥ x) (k.succAbove u) := by
  rw [schurComplementEntry_mulVec B k hk x u, hxk, mul_zero, zero_div, sub_zero]

/-- Over any linearly ordered field, every `1 × 1` pivot Schur complement
`B.schurComplementEntry k` of a P-matrix `B` is again a P-matrix. -/
theorem IsPMatrix.schurComplement_isPMatrix {m : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {B : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hB : B.IsPMatrix)
    (k : Fin (m + 1)) : (B.schurComplementEntry k).IsPMatrix := by
  rw [isPMatrix_iff]
  intro T _
  have hkk : 0 < B k k := hB.diag_pos k
  rw [principalMinor_schurComplementEntry B k hkk.ne' T]
  exact div_pos (hB.principalMinor_pos (Finset.insert_nonempty k _)) hkk

/-- **Pivot Schur complement P-matrix bridge**: over any linearly ordered field, every `1 × 1`
pivot Schur complement `B.schurComplementEntry k` of an N-matrix `B` is a P-matrix. -/
theorem IsNMatrix.schurComplement_isPMatrix {m : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {B : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hB : B.IsNMatrix)
    (k : Fin (m + 1)) : (B.schurComplementEntry k).IsPMatrix := by
  rw [isPMatrix_iff]
  intro T _
  have hkk : B k k < 0 := hB.diag_neg k
  rw [principalMinor_schurComplementEntry B k hkk.ne T]
  exact div_pos_of_neg_of_neg (hB.principalMinor_neg (Finset.insert_nonempty k _)) hkk

end SchurComplement

/-! ### Parthasarathy–Ravindran sign non-reversal characterization -/

section SignNonReversal

private lemma exists_pos_and_neg_of_mulVec_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] {B : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hneg : ∀ i j, B i j < 0) {y : Fin (n + 1) → K} (hy : y ≠ 0) (hk : ∃ k, (B *ᵥ y) k = 0) :
    (∃ i, 0 < y i) ∧ (∃ j, y j < 0) := by
  obtain ⟨k, hByk⟩ := hk
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy
  have h_not_nonneg : ¬ ∀ i, 0 ≤ y i := by
    intro hnn
    have hy_pos : 0 < y u₀ := lt_of_le_of_ne (hnn u₀) hu₀.symm
    have hsum_neg : (B *ᵥ y) k < 0 := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_neg' (fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg k j).le (hnn j))
        ⟨u₀, Finset.mem_univ u₀, mul_neg_of_neg_of_pos (hneg k u₀) hy_pos⟩
    exact hsum_neg.ne hByk
  have h_not_nonpos : ¬ ∀ i, y i ≤ 0 := by
    intro hnp
    have hy_neg : y u₀ < 0 := lt_of_le_of_ne (hnp u₀) hu₀
    have hsum_pos : 0 < (B *ᵥ y) k := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hneg k j).le (hnp j))
        ⟨u₀, Finset.mem_univ u₀, mul_pos_of_neg_of_neg (hneg k u₀) hy_neg⟩
    exact hsum_pos.ne' hByk
  push Not at h_not_nonneg h_not_nonpos
  exact ⟨h_not_nonpos, h_not_nonneg⟩

private lemma snrn_forward_fin {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      A.IsNMatrix → (∀ i j, A i j < 0) →
      ∀ x : Fin n → K, (∃ i, 0 < x i) → (∃ j, x j < 0) → ∃ i, 0 < x i * (A *ᵥ x) i
  | 0, _, _, _, _, ⟨i, _⟩, _ => Fin.elim0 i
  | 1, _, _, _, _, ⟨i, hi⟩, ⟨j, hj⟩ => by
      rw [Subsingleton.elim i j] at hi
      exact absurd hi (not_lt_of_gt hj)
  | m + 2, A, hA, hneg, x, hpos, hneg_x => by
      by_contra hno
      push Not at hno
      have hdeg_contra : ∀ z : Fin (m + 2) → K,
          (∃ i, 0 < z i) → (∃ j, z j < 0) → (∀ i, z i * (A *ᵥ z) i ≤ 0) →
          ((∃ k, z k = 0) ∨ (∃ k, (A *ᵥ z) k = 0)) → False := by
        intro z hz_pos hz_neg hz_le hdeg
        by_cases hzk : ∃ k, z k = 0
        · obtain ⟨k, hzk0⟩ := hzk
          obtain ⟨ip, hip⟩ := hz_pos
          obtain ⟨jm, hjm⟩ := hz_neg
          have hi_ne : ip ≠ k := fun h ↦ by rw [h, hzk0] at hip; exact lt_irrefl 0 hip
          have hj_ne : jm ≠ k := fun h ↦ by rw [h, hzk0] at hjm; exact lt_irrefl 0 hjm
          obtain ⟨up, rfl⟩ := Fin.exists_succAbove_eq hi_ne
          obtain ⟨um, rfl⟩ := Fin.exists_succAbove_eq hj_ne
          let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K := A.submatrix k.succAbove k.succAbove
          let y : Fin (m + 1) → K := z ∘ k.succAbove
          have hB_N : B.IsNMatrix := hA.submatrix_injective Fin.succAbove_right_injective
          have hB_neg : ∀ u v, B u v < 0 := fun u v ↦ hneg (k.succAbove u) (k.succAbove v)
          have hBy : ∀ u, (B *ᵥ y) u = (A *ᵥ z) (k.succAbove u) := fun u ↦ by
            have hsplit : (A *ᵥ z) (k.succAbove u) =
                A (k.succAbove u) k * z k +
                  ∑ v : Fin (m + 1), A (k.succAbove u) (k.succAbove v) * z (k.succAbove v) := by
              simp only [mulVec, dotProduct]
              exact Fin.sum_univ_succAbove (fun j ↦ A (k.succAbove u) j * z j) k
            rw [hsplit, hzk0, mul_zero, zero_add]
            rfl
          obtain ⟨u, hu⟩ := snrn_forward_fin (m + 1) B hB_N hB_neg y ⟨up, hip⟩ ⟨um, hjm⟩
          rw [hBy u] at hu
          exact not_lt_of_ge (hz_le (k.succAbove u)) hu
        · push Not at hzk
          obtain ⟨k, hAz_k⟩ := hdeg.resolve_left (not_exists.mpr hzk)
          let S : Matrix (Fin (m + 1)) (Fin (m + 1)) K := A.schurComplementEntry k
          let y : Fin (m + 1) → K := z ∘ k.succAbove
          have hy_ne : y ≠ 0 := fun h0 ↦ hzk (k.succAbove 0) (congrFun h0 0)
          obtain ⟨u, hu⟩ := (hA.schurComplement_isPMatrix k).exists_mul_mulVec_pos hy_ne
          rw [schurComplementEntry_mulVec_of_eq_zero A k (hneg k k).ne hAz_k u] at hu
          exact not_lt_of_ge (hz_le (k.succAbove u)) hu
      by_cases hx_deg : (∃ k, x k = 0) ∨ (∃ k, (A *ᵥ x) k = 0)
      · exact hdeg_contra x hpos hneg_x hno hx_deg
      · push Not at hx_deg
        rcases hx_deg with ⟨hx_ne, hAx_ne⟩
        have hAx_neg_of_pos : ∀ i, 0 < x i → (A *ᵥ x) i < 0 := fun i hxi ↦ by
          rcases lt_trichotomy ((A *ᵥ x) i) 0 with hlt | heq | hgt
          · exact hlt
          · exact absurd heq (hAx_ne i)
          · exact absurd (mul_pos hxi hgt) (not_lt_of_ge (hno i))
        have hAx_pos_of_neg : ∀ j, x j < 0 → 0 < (A *ᵥ x) j := fun j hxj ↦ by
          rcases lt_trichotomy ((A *ᵥ x) j) 0 with hlt | heq | hgt
          · exact absurd (mul_pos_of_neg_of_neg hxj hlt) (not_lt_of_ge (hno j))
          · exact absurd heq (hAx_ne j)
          · exact hgt
        obtain ⟨p₀, hp₀⟩ := hpos
        obtain ⟨q₀, hq₀⟩ := hneg_x
        let P : Finset (Fin (m + 2)) := Finset.univ.filter fun i ↦ 0 < x i
        have hp₀_mem : p₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩
        have hP_ne : P.Nonempty := ⟨p₀, hp₀_mem⟩
        let rMin : K := P.inf' hP_ne fun i ↦ (A *ᵥ x) i / A i p₀
        have hrMin_pos : 0 < rMin :=
          (Finset.lt_inf'_iff hP_ne).mpr fun i hi ↦
            div_pos_of_neg_of_neg (hAx_neg_of_pos i (Finset.mem_filter.mp hi).2) (hneg i p₀)
        let t : K := min (x p₀) rMin
        have ht_pos : 0 < t := lt_min hp₀ hrMin_pos
        let z : Fin (m + 2) → K := x - t • Pi.single p₀ 1
        have hAz : ∀ i, (A *ᵥ z) i = (A *ᵥ x) i - t * A i p₀ := fun i ↦ by
          dsimp only [z]
          rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            mulVec_single_one]
          rfl
        have hz_neg_coord : ∀ j, x j < 0 → z j = x j := fun j hxj ↦ by
          have hne : j ≠ p₀ := fun h ↦ by rw [h] at hxj; exact not_lt_of_gt hp₀ hxj
          simp [z, hne]
        have hz_nonneg_of_pos : ∀ i, 0 < x i → 0 ≤ z i := fun i hxi ↦ by
          by_cases hip : i = p₀
          · subst hip
            simp only [z, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
              sub_nonneg]
            exact min_le_left _ _
          · simp [z, hip, hxi.le]
        have hAz_nonpos_of_pos : ∀ i, 0 < x i → (A *ᵥ z) i ≤ 0 := fun i hxi ↦ by
          have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          have ht_le : t ≤ (A *ᵥ x) i / A i p₀ :=
            le_trans (min_le_right _ _) (Finset.inf'_le _ hiP)
          have hAip_pos : 0 < -A i p₀ := neg_pos.mpr (hneg i p₀)
          have hmul : t * (-A i p₀) ≤ ((A *ᵥ x) i / A i p₀) * (-A i p₀) :=
            mul_le_mul_of_nonneg_right ht_le hAip_pos.le
          have hdiv : ((A *ᵥ x) i / A i p₀) * (-A i p₀) = -(A *ᵥ x) i := by
            have hne := (hneg i p₀).ne
            field_simp [hne]
          rw [hdiv] at hmul
          rw [hAz i]
          linarith
        have hz_le : ∀ i, z i * (A *ᵥ z) i ≤ 0 := fun i ↦ by
          rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
          · rw [hz_neg_coord i hlt, hAz i]
            have hAz_pos : 0 < (A *ᵥ x) i - t * A i p₀ := by
              have h1 := hAx_pos_of_neg i hlt
              have h2 : t * A i p₀ < 0 := mul_neg_of_pos_of_neg ht_pos (hneg i p₀)
              linarith
            exact (mul_neg_of_neg_of_pos hlt hAz_pos).le
          · exact absurd heq (hx_ne i)
          · exact mul_nonpos_of_nonneg_of_nonpos (hz_nonneg_of_pos i hgt)
              (hAz_nonpos_of_pos i hgt)
        have hzq₀ : z q₀ < 0 := by rw [hz_neg_coord q₀ hq₀]; exact hq₀
        have hz_pos : ∃ i, 0 < z i := by
          by_contra hnp
          push Not at hnp
          have hAz_p₀_pos : 0 < (A *ᵥ z) p₀ := by
            simp only [mulVec, dotProduct]
            exact Finset.sum_pos'
              (fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (hneg p₀ j).le (hnp j))
              ⟨q₀, Finset.mem_univ q₀, mul_pos_of_neg_of_neg (hneg p₀ q₀) hzq₀⟩
          exact not_lt_of_ge (hAz_nonpos_of_pos p₀ hp₀) hAz_p₀_pos
        have hz_deg : (∃ k, z k = 0) ∨ (∃ k, (A *ᵥ z) k = 0) := by
          rcases min_choice (x p₀) rMin with ht_eq | ht_eq
          · left
            refine ⟨p₀, ?_⟩
            simp [z, t, ht_eq]
          · right
            obtain ⟨i₀, _, hi₀_eq⟩ :=
              Finset.exists_mem_eq_inf' hP_ne (fun i ↦ (A *ᵥ x) i / A i p₀)
            refine ⟨i₀, ?_⟩
            rw [hAz i₀]
            dsimp only [t, rMin] at ht_eq ⊢
            rw [ht_eq, hi₀_eq, div_mul_cancel₀ _ (hneg i₀ p₀).ne, sub_self]
        exact hdeg_contra z hz_pos ⟨q₀, hzq₀⟩ hz_le hz_deg

/-- **Parthasarathy–Ravindran sign non-reversal theorem (forward direction)**: if `A` is an
entrywise strictly negative N-matrix over a linearly ordered field and `x` has both a strictly
positive coordinate and a strictly negative coordinate, then `0 < x i * (A *ᵥ x) i` at some `i`. -/
theorem IsNMatrix.exists_mul_mulVec_pos {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsNMatrix)
    (hneg : ∀ i j, A i j < 0) {x : ι → R} (hpos : ∃ i, 0 < x i) (hneg_x : ∃ j, x j < 0) :
    ∃ i : ι, 0 < x i * (A *ᵥ x) i := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R := A.submatrix e e
  obtain ⟨ip, hip⟩ := hpos
  obtain ⟨jm, hjm⟩ := hneg_x
  have hy_pos : ∃ u, 0 < (x ∘ e) u := ⟨e.symm ip, by simpa [Function.comp_apply] using hip⟩
  have hy_neg : ∃ v, (x ∘ e) v < 0 := ⟨e.symm jm, by simpa [Function.comp_apply] using hjm⟩
  obtain ⟨u, hu⟩ := snrn_forward_fin (Fintype.card ι) B (hA.submatrix_equiv e)
    (fun u v ↦ hneg (e u) (e v)) (x ∘ e) hy_pos hy_neg
  have hBe : (B *ᵥ (x ∘ e)) u = (A *ᵥ x) (e u) := by
    simp only [mulVec, dotProduct, B, submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp e fun k ↦ A (e u) k * x k
  exact ⟨e u, by rwa [hBe] at hu⟩

/-- **Parthasarathy–Ravindran sign non-reversal theorem (converse direction)**: if `A` is an
entrywise strictly negative matrix over a linearly ordered field such that every vector `x` with
both positive and negative coordinates satisfies `0 < x i * (A *ᵥ x) i` at some `i`, then `A` is
an N-matrix. -/
theorem isNMatrix_of_forall_exists_mul_mulVec_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} (hneg : ∀ i j, A i j < 0)
    (hsnr : ∀ x : ι → R, (∃ i, 0 < x i) → (∃ j, x j < 0) → ∃ i : ι, 0 < x i * (A *ᵥ x) i) :
    A.IsNMatrix := by
  have hcard : ∀ (k : ℕ) (s : Finset ι), s.card = k + 1 → A.principalMinor s < 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      rw [principalMinor_singleton]
      exact hneg i i
    | succ m ih =>
      intro s hs
      let e : Fin (m + 2) ≃ s := (s.equivFinOfCardEq hs).symm
      let emb : Fin (m + 2) ↪ ι := ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩
      let B : Matrix (Fin (m + 2)) (Fin (m + 2)) R := A.submatrix emb emb
      have hB_det : B.det = A.principalMinor s := by
        rw [principalMinor_def, ← det_submatrix_equiv_self e]
        rfl
      have hB_neg : ∀ u v, B u v < 0 := fun u v ↦ hneg (emb u) (emb v)
      have hB_snr : ∀ y : Fin (m + 2) → R,
          (∃ u, 0 < y u) → (∃ v, y v < 0) → ∃ u, 0 < y u * (B *ᵥ y) u := by
        intro y ⟨up, hup⟩ ⟨vm, hvm⟩
        let x : ι → R := fun i ↦ if hi : i ∈ s then y (e.symm ⟨i, hi⟩) else 0
        have hx_emb : ∀ u, x (emb u) = y u := fun u ↦ by
          simp [x, emb, (e u).property]
        obtain ⟨i, hi⟩ := hsnr x ⟨emb up, by rw [hx_emb]; exact hup⟩
          ⟨emb vm, by rw [hx_emb]; exact hvm⟩
        have his : i ∈ s := by
          by_contra hni
          have hxi : x i = 0 := by simp [x, hni]
          rw [hxi, zero_mul] at hi
          exact lt_irrefl 0 hi
        let u : Fin (m + 2) := e.symm ⟨i, his⟩
        have heu : emb u = i := by simp [emb, u]
        have hBy : (B *ᵥ y) u = (A *ᵥ x) i := by
          simp only [mulVec, dotProduct, B, submatrix_apply]
          have h1 : ∑ v : Fin (m + 2), A (emb u) (emb v) * y v =
              ∑ v : Fin (m + 2), A (emb u) (e v).val * x (e v).val :=
            Finset.sum_congr rfl fun v _ ↦ by rw [← hx_emb v]; rfl
          rw [h1, Equiv.sum_comp e (fun k : s ↦ A (emb u) k.val * x k.val), heu,
            Finset.sum_coe_sort s (fun k ↦ A i k * x k)]
          exact Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by simp [x, hk]
        exact ⟨u, by rw [hBy, ← hx_emb u, heu]; exact hi⟩
      rw [← hB_det]
      by_contra hnonneg
      push Not at hnonneg
      rcases eq_or_lt_of_le hnonneg with hdet0 | hdet_pos
      · obtain ⟨y, hy_ne, hBy0⟩ := exists_mulVec_eq_zero_iff.mpr hdet0.symm
        obtain ⟨hy_pos, hy_neg⟩ :=
          exists_pos_and_neg_of_mulVec_eq_zero hB_neg hy_ne ⟨0, congrFun hBy0 0⟩
        obtain ⟨u, hu⟩ := hB_snr y hy_pos hy_neg
        rw [hBy0, Pi.zero_apply, mul_zero] at hu
        exact lt_irrefl 0 hu
      · let y : Fin (m + 2) → R := B.adjugate *ᵥ Pi.single 0 1
        have hy0_eq : y 0 = (B.submatrix Fin.succ Fin.succ).det := by
          simp [y, adjugate_fin_succ_eq_det_submatrix]
        have hy0_neg : y 0 < 0 := by
          let emb' : Fin (m + 1) ↪ ι := ⟨emb ∘ Fin.succ, emb.injective.comp (Fin.succ_injective _)⟩
          have hsub_eq : (B.submatrix Fin.succ Fin.succ).det =
              A.principalMinor ((Finset.univ : Finset (Fin (m + 1))).map emb') := by
            rw [← principalMinor_submatrix A emb' Finset.univ, principalMinor_univ]
            rfl
          rw [hy0_eq, hsub_eq]
          exact ih _ (by simp)
        have hBy : B *ᵥ y = B.det • Pi.single 0 1 := by
          dsimp only [y]
          rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
        have hBy1 : (B *ᵥ y) 1 = 0 := by
          have h10 : (1 : Fin (m + 2)) ≠ 0 := fun h ↦ by simp at h
          rw [hBy, Pi.smul_apply, Pi.single_eq_of_ne h10, smul_zero]
        have hy_ne : y ≠ 0 := fun h0 ↦ hy0_neg.ne (congrFun h0 0)
        obtain ⟨hy_pos, hy_neg⟩ := exists_pos_and_neg_of_mulVec_eq_zero hB_neg hy_ne ⟨1, hBy1⟩
        obtain ⟨u, hu⟩ := hB_snr y hy_pos hy_neg
        have hle : y u * (B *ᵥ y) u ≤ 0 := by
          rw [hBy, Pi.smul_apply, smul_eq_mul]
          by_cases hu0 : u = 0
          · subst hu0
            simp only [Pi.single_eq_same, mul_one]
            exact (mul_neg_of_neg_of_pos hy0_neg hdet_pos).le
          · simp [Pi.single_eq_of_ne hu0]
        exact not_lt_of_ge hle hu
  rw [isNMatrix_iff]
  intro s hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hs)
  exact hcard k s hk

/-- **Parthasarathy–Ravindran sign non-reversal characterization**: an entrywise strictly negative
square matrix `A : Matrix ι ι R` over a linearly ordered field is an N-matrix if and only if every
mixed-sign vector `x : ι → R` satisfies `0 < x i * (A *ᵥ x) i` at some coordinate `i`. -/
theorem isNMatrix_iff_forall_exists_mul_mulVec_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hneg : ∀ i j, A i j < 0) :
    A.IsNMatrix ↔
      ∀ x : ι → R, (∃ i, 0 < x i) → (∃ j, x j < 0) → ∃ i : ι, 0 < x i * (A *ᵥ x) i :=
  ⟨fun hA _ hp hn ↦ hA.exists_mul_mulVec_pos hneg hp hn,
    isNMatrix_of_forall_exists_mul_mulVec_pos hneg⟩

end SignNonReversal

/-! ### Parthasarathy–Ravindran linear complementarity characterization -/

section LinearComplementarity

private lemma eq_of_le_isLCPSolution_of_entry_neg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hneg : ∀ i j, A i j < 0) {q u v : ι → ℝ} (hu : Complementarity.IsLCPSolution A q u)
    (hv : Complementarity.IsLCPSolution A q v) (huv : ∀ i, u i ≤ v i) (hu_ne : u ≠ 0) : u = v := by
  by_contra hne
  obtain ⟨j, huj_ne⟩ := Function.ne_iff.mp hu_ne
  have huj_pos : 0 < u j := lt_of_le_of_ne (hu.nonneg j) huj_ne.symm
  have hvj_pos : 0 < v j := lt_of_lt_of_le huj_pos (huv j)
  have hu_act : (A *ᵥ u + q) j = 0 := (mul_eq_zero.mp (hu.mul_eq_zero j)).resolve_left huj_pos.ne'
  have hv_act : (A *ᵥ v + q) j = 0 := (mul_eq_zero.mp (hv.mul_eq_zero j)).resolve_left hvj_pos.ne'
  have hdiff_act : (A *ᵥ (v - u)) j = 0 := by
    rw [mulVec_sub, Pi.sub_apply]
    have h1 : (A *ᵥ u) j + q j = 0 := hu_act
    have h2 : (A *ᵥ v) j + q j = 0 := hv_act
    linarith
  obtain ⟨k, hvk_ne⟩ := Function.ne_iff.mp hne
  have hvk_pos : 0 < (v - u) k := sub_pos.mpr (lt_of_le_of_ne (huv k) hvk_ne)
  have hdiff_neg : (A *ᵥ (v - u)) j < 0 := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_neg'
      (fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg j r).le (sub_nonneg.mpr (huv r)))
      ⟨k, Finset.mem_univ k, mul_neg_of_neg_of_pos (hneg j k) hvk_pos⟩
  exact hdiff_neg.ne hdiff_act

/-- **Uniqueness of nonzero LCP solutions for entrywise negative N-matrices**: for any `q : ι → ℝ`
whatsoever, an entrywise strictly negative real N-matrix `A` admits at most one nonzero solution
to `Complementarity.IsLCPSolution A q`. -/
theorem IsNMatrix.eq_of_isLCPSolution_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNMatrix) (hneg : ∀ i j, A i j < 0) {q z₁ z₂ : ι → ℝ}
    (hz₁ : Complementarity.IsLCPSolution A q z₁) (hz₂ : Complementarity.IsLCPSolution A q z₂)
    (hne₁ : z₁ ≠ 0) (hne₂ : z₂ ≠ 0) : z₁ = z₂ := by
  let w : ι → ℝ := z₁ - z₂
  have hw_le : ∀ i, w i * (A *ᵥ w) i ≤ 0 := fun i ↦ by
    have hAw : (A *ᵥ w) i = (A *ᵥ z₁ + q) i - (A *ᵥ z₂ + q) i := by
      simp [w, mulVec_sub]
    have hprod : w i * (A *ᵥ w) i =
        z₁ i * (A *ᵥ z₁ + q) i - z₁ i * (A *ᵥ z₂ + q) i -
          z₂ i * (A *ᵥ z₁ + q) i + z₂ i * (A *ᵥ z₂ + q) i := by
      rw [hAw]; dsimp only [w, Pi.sub_apply]; ring
    rw [hprod, hz₁.mul_eq_zero i, hz₂.mul_eq_zero i]
    have h12 : 0 ≤ z₁ i * (A *ᵥ z₂ + q) i := mul_nonneg (hz₁.nonneg i) (hz₂.map_nonneg i)
    have h21 : 0 ≤ z₂ i * (A *ᵥ z₁ + q) i := mul_nonneg (hz₂.nonneg i) (hz₁.map_nonneg i)
    linarith
  by_cases hw_pos : ∃ i, 0 < w i
  · by_cases hw_neg : ∃ j, w j < 0
    · obtain ⟨i, hi⟩ := hA.exists_mul_mulVec_pos hneg hw_pos hw_neg
      exact absurd hi (not_lt_of_ge (hw_le i))
    · push Not at hw_neg
      exact (eq_of_le_isLCPSolution_of_entry_neg hneg hz₂ hz₁
        (fun i ↦ sub_nonneg.mp (hw_neg i)) hne₂).symm
  · push Not at hw_pos
    exact eq_of_le_isLCPSolution_of_entry_neg hneg hz₁ hz₂
      (fun i ↦ sub_nonpos.mp (hw_pos i)) hne₁

private lemma exists_isLCPSolution_of_isPMatrix_fin :
    ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ),
      S.IsPMatrix → ∀ q : Fin n → ℝ, ∃ y : Fin n → ℝ, Complementarity.IsLCPSolution S q y
  | 0, _, _, _ =>
      ⟨0, Complementarity.isLCPSolution_iff.mpr
        ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  | m + 1, S, hS, q => by
      have hS00 : 0 < S 0 0 := hS.diag_pos 0
      let B : Matrix (Fin m) (Fin m) ℝ := S.submatrix Fin.succ Fin.succ
      let q' : Fin m → ℝ := q ∘ Fin.succ
      obtain ⟨yB, hyB⟩ := exists_isLCPSolution_of_isPMatrix_fin m B
        (hS.submatrix_injective (Fin.succ_injective _)) q'
      let S' : Matrix (Fin m) (Fin m) ℝ := S.schurComplementEntry 0
      let qtilde : Fin m → ℝ := fun u ↦ q u.succ - S u.succ 0 * q 0 / S 0 0
      obtain ⟨yStar, hyStar⟩ := exists_isLCPSolution_of_isPMatrix_fin m S'
        (hS.schurComplement_isPMatrix 0) qtilde
      let r : Fin m → ℝ := fun u ↦ S 0 u.succ
      let sB : ℝ := q 0 + r ⬝ᵥ yB
      let sStar : ℝ := q 0 + r ⬝ᵥ yStar
      let zB : Fin (m + 1) → ℝ := Fin.cons 0 yB
      have hzB_0 : (S *ᵥ zB + q) 0 = sB := by
        simp only [Pi.add_apply, mulVec, dotProduct, zB, sB, r]
        rw [Fin.sum_univ_succ]
        simp [add_comm]
      have hzB_succ : ∀ u : Fin m, (S *ᵥ zB + q) u.succ = (B *ᵥ yB + q') u := fun u ↦ by
        simp only [Pi.add_apply, mulVec, dotProduct, zB, B, q', submatrix_apply,
          Function.comp_apply]
        rw [Fin.sum_univ_succ]
        simp
      let t₀ : ℝ := -sStar / S 0 0
      let zStar : Fin (m + 1) → ℝ := Fin.cons t₀ yStar
      have hSzStar_0 : (S *ᵥ zStar) 0 = -q 0 := by
        have hsum : (S *ᵥ zStar) 0 = S 0 0 * t₀ + r ⬝ᵥ yStar := by
          simp only [mulVec, dotProduct, zStar, r]
          rw [Fin.sum_univ_succ]
          simp
        rw [hsum]
        dsimp only [t₀, sStar]
        rw [mul_div_cancel₀ _ hS00.ne']
        ring
      have hzStar_0 : (S *ᵥ zStar + q) 0 = 0 := by
        simp [Pi.add_apply, hSzStar_0]
      have hzStar_succ : ∀ u : Fin m,
          (S *ᵥ zStar + q) u.succ = (S' *ᵥ yStar + qtilde) u := fun u ↦ by
        have hsch := schurComplementEntry_mulVec S 0 hS00.ne' zStar u
        have hcomp : zStar ∘ (0 : Fin (m + 1)).succAbove = yStar := by ext v; simp [zStar]
        rw [hcomp, Fin.succAbove_zero, hSzStar_0] at hsch
        simp only [S', Pi.add_apply, qtilde]
        rw [hsch]
        ring
      by_cases hsB : 0 ≤ sB
      · refine ⟨zB, Complementarity.isLCPSolution_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
        · exact Fin.cases (le_refl 0) (fun u ↦ hyB.nonneg u) i
        · exact Fin.cases (by rw [hzB_0]; exact hsB)
            (fun u ↦ by rw [hzB_succ u]; exact hyB.map_nonneg u) i
        · exact Fin.cases (by simp [zB])
            (fun u ↦ by simp only [zB, Fin.cons_succ, hzB_succ u]; exact hyB.mul_eq_zero u) i
      · push Not at hsB
        by_cases hsStar : sStar ≤ 0
        · have ht₀_nn : 0 ≤ t₀ := div_nonneg (neg_nonneg.mpr hsStar) hS00.le
          refine ⟨zStar,
            Complementarity.isLCPSolution_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
          · exact Fin.cases ht₀_nn (fun u ↦ hyStar.nonneg u) i
          · exact Fin.cases (by rw [hzStar_0])
              (fun u ↦ by rw [hzStar_succ u]; exact hyStar.map_nonneg u) i
          · exact Fin.cases (by rw [hzStar_0, mul_zero])
              (fun u ↦ by
                simp only [zStar, Fin.cons_succ, hzStar_succ u]
                exact hyStar.mul_eq_zero u) i
        · push Not at hsStar
          exfalso
          have ht₀_neg : t₀ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hsStar) hS00
          let w : Fin (m + 1) → ℝ := zB - zStar
          have hw0 : 0 < w 0 := by simp [w, zB, zStar, ht₀_neg]
          have hw_ne : w ≠ 0 := fun h0 ↦ hw0.ne' (congrFun h0 0)
          have hSw : ∀ i, (S *ᵥ w) i = (S *ᵥ zB + q) i - (S *ᵥ zStar + q) i := fun i ↦ by
            simp [w, mulVec_sub]
          have hw_le : ∀ i, w i * (S *ᵥ w) i ≤ 0 := by
            refine Fin.cases ?_ (fun u ↦ ?_)
            · rw [hSw 0, hzB_0, hzStar_0, sub_zero]
              exact (mul_neg_of_pos_of_neg hw0 hsB).le
            · rw [hSw u.succ, hzB_succ u, hzStar_succ u]
              have hw_u : w u.succ = yB u - yStar u := by simp [w, zB, zStar]
              rw [hw_u]
              have hexp : (yB u - yStar u) * ((B *ᵥ yB + q') u - (S' *ᵥ yStar + qtilde) u) =
                  yB u * (B *ᵥ yB + q') u - yB u * (S' *ᵥ yStar + qtilde) u -
                    yStar u * (B *ᵥ yB + q') u + yStar u * (S' *ᵥ yStar + qtilde) u := by ring
              rw [hexp, hyB.mul_eq_zero u, hyStar.mul_eq_zero u]
              have h12 := mul_nonneg (hyB.nonneg u) (hyStar.map_nonneg u)
              have h21 := mul_nonneg (hyStar.nonneg u) (hyB.map_nonneg u)
              linarith
          obtain ⟨i, hi⟩ := hS.exists_mul_mulVec_pos hw_ne
          exact not_lt_of_ge (hw_le i) hi

private lemma exists_nonzero_isLCPSolution_fin :
    ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      A.IsNMatrix → (∀ i j, A i j < 0) →
      ∀ q : Fin (n + 1) → ℝ, (∀ i, 0 < q i) →
        ∃ x : Fin (n + 1) → ℝ, x ≠ 0 ∧ Complementarity.IsLCPSolution A q x
  | 0, A, _, hneg, q, hq => by
      let x : Fin 1 → ℝ := fun _ ↦ -q 0 / A 0 0
      have hx0 : 0 < x 0 := div_pos_of_neg_of_neg (neg_neg_of_pos (hq 0)) (hneg 0 0)
      have hAx : ∀ i : Fin 1, (A *ᵥ x + q) i = 0 := fun i ↦ by
        rw [Fin.eq_zero i]
        simp only [Pi.add_apply, mulVec, dotProduct, x]
        rw [Fin.sum_univ_succ]
        simp [mul_div_cancel₀ _ (hneg 0 0).ne]
      refine ⟨x, fun h0 ↦ hx0.ne' (congrFun h0 0), Complementarity.isLCPSolution_iff.mpr
        ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hx0.le,
          fun i ↦ by rw [hAx i], fun i ↦ by rw [hAx i, mul_zero]⟩⟩
  | m + 1, A, hA, hneg, q, hq => by
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.submatrix Fin.succ Fin.succ
      let q' : Fin (m + 1) → ℝ := q ∘ Fin.succ
      obtain ⟨yB, hyB_ne, hyB_sol⟩ := exists_nonzero_isLCPSolution_fin m B
        (hA.submatrix_injective (Fin.succ_injective _)) (fun u v ↦ hneg u.succ v.succ)
        q' (fun u ↦ hq u.succ)
      let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.schurComplementEntry 0
      let qtilde : Fin (m + 1) → ℝ := fun u ↦ q u.succ - A u.succ 0 * q 0 / A 0 0
      obtain ⟨yStar, hyStar_sol⟩ :=
        exists_isLCPSolution_of_isPMatrix_fin (m + 1) S (hA.schurComplement_isPMatrix 0) qtilde
      let r : Fin (m + 1) → ℝ := fun u ↦ A 0 u.succ
      let sB : ℝ := q 0 + r ⬝ᵥ yB
      let sStar : ℝ := q 0 + r ⬝ᵥ yStar
      let zB : Fin (m + 2) → ℝ := Fin.cons 0 yB
      have hzB_0 : (A *ᵥ zB + q) 0 = sB := by
        simp only [Pi.add_apply, mulVec, dotProduct, zB, sB, r]
        rw [Fin.sum_univ_succ]
        simp [add_comm]
      have hzB_succ : ∀ u : Fin (m + 1), (A *ᵥ zB + q) u.succ = (B *ᵥ yB + q') u := fun u ↦ by
        simp only [Pi.add_apply, mulVec, dotProduct, zB, B, q', submatrix_apply,
          Function.comp_apply]
        rw [Fin.sum_univ_succ]
        simp
      let t₀ : ℝ := -sStar / A 0 0
      let zStar : Fin (m + 2) → ℝ := Fin.cons t₀ yStar
      have hAzStar_0 : (A *ᵥ zStar) 0 = -q 0 := by
        have hsum : (A *ᵥ zStar) 0 = A 0 0 * t₀ + r ⬝ᵥ yStar := by
          simp only [mulVec, dotProduct, zStar, r]
          rw [Fin.sum_univ_succ]
          simp
        rw [hsum]
        dsimp only [t₀, sStar]
        rw [mul_div_cancel₀ _ (hneg 0 0).ne]
        ring
      have hzStar_0 : (A *ᵥ zStar + q) 0 = 0 := by
        simp [Pi.add_apply, hAzStar_0]
      have hzStar_succ : ∀ u : Fin (m + 1),
          (A *ᵥ zStar + q) u.succ = (S *ᵥ yStar + qtilde) u := fun u ↦ by
        have hsch := schurComplementEntry_mulVec A 0 (hneg 0 0).ne zStar u
        have hcomp : zStar ∘ (0 : Fin (m + 2)).succAbove = yStar := by
          ext v; simp [zStar]
        rw [hcomp, Fin.succAbove_zero, hAzStar_0] at hsch
        simp only [S, Pi.add_apply, qtilde]
        rw [hsch]
        ring
      by_cases hsB : 0 ≤ sB
      · refine ⟨zB, fun h0 ↦ hyB_ne (funext fun u ↦ by simpa [zB] using congrFun h0 u.succ),
          Complementarity.isLCPSolution_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
        · refine Fin.cases (le_refl 0) (fun u ↦ hyB_sol.nonneg u) i
        · refine Fin.cases (by rw [hzB_0]; exact hsB)
            (fun u ↦ by rw [hzB_succ u]; exact hyB_sol.map_nonneg u) i
        · refine Fin.cases (by simp [zB])
            (fun u ↦ by simp only [zB, Fin.cons_succ, hzB_succ u]; exact hyB_sol.mul_eq_zero u) i
      · push Not at hsB
        by_cases hsStar : 0 ≤ sStar
        · have ht₀_nn : 0 ≤ t₀ :=
            div_nonneg_of_nonpos (neg_nonpos.mpr hsStar) (hneg 0 0).le
          have hzStar_ne : zStar ≠ 0 := by
            intro h0
            have ht0 : t₀ = 0 := by simpa [zStar] using congrFun h0 0
            have hy0 : yStar = 0 := funext fun u ↦ by simpa [zStar] using congrFun h0 u.succ
            have hs0 : sStar = 0 := by
              dsimp only [t₀] at ht0
              have := (div_eq_zero_iff.mp ht0).resolve_right (hneg 0 0).ne
              linarith
            have hsq : sStar = q 0 := by simp [sStar, hy0]
            linarith [hq 0]
          refine ⟨zStar, hzStar_ne,
            Complementarity.isLCPSolution_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
          · refine Fin.cases ht₀_nn (fun u ↦ hyStar_sol.nonneg u) i
          · refine Fin.cases (by rw [hzStar_0])
              (fun u ↦ by rw [hzStar_succ u]; exact hyStar_sol.map_nonneg u) i
          · refine Fin.cases (by rw [hzStar_0, mul_zero])
              (fun u ↦ by
                simp only [zStar, Fin.cons_succ, hzStar_succ u]
                exact hyStar_sol.mul_eq_zero u) i
        · push Not at hsStar
          exfalso
          have ht₀_neg : t₀ < 0 :=
            div_neg_of_pos_of_neg (neg_pos.mpr hsStar) (hneg 0 0)
          let w : Fin (m + 2) → ℝ := zB - zStar
          have hw0 : 0 < w 0 := by simp [w, zB, zStar, ht₀_neg]
          have hAw : ∀ i, (A *ᵥ w) i = (A *ᵥ zB + q) i - (A *ᵥ zStar + q) i := fun i ↦ by
            simp [w, mulVec_sub]
          have hw_le : ∀ i, w i * (A *ᵥ w) i ≤ 0 := by
            refine Fin.cases ?_ (fun u ↦ ?_)
            · rw [hAw 0, hzB_0, hzStar_0, sub_zero]
              exact (mul_neg_of_pos_of_neg hw0 hsB).le
            · rw [hAw u.succ, hzB_succ u, hzStar_succ u]
              have hw_u : w u.succ = yB u - yStar u := by simp [w, zB, zStar]
              rw [hw_u]
              have hexp : (yB u - yStar u) * ((B *ᵥ yB + q') u - (S *ᵥ yStar + qtilde) u) =
                  yB u * (B *ᵥ yB + q') u - yB u * (S *ᵥ yStar + qtilde) u -
                    yStar u * (B *ᵥ yB + q') u + yStar u * (S *ᵥ yStar + qtilde) u := by ring
              rw [hexp, hyB_sol.mul_eq_zero u, hyStar_sol.mul_eq_zero u]
              have h12 := mul_nonneg (hyB_sol.nonneg u) (hyStar_sol.map_nonneg u)
              have h21 := mul_nonneg (hyStar_sol.nonneg u) (hyB_sol.map_nonneg u)
              linarith
          have hw_neg : ∃ j, w j < 0 := by
            by_contra hnn
            push Not at hnn
            by_cases hy0 : yStar = 0
            · have hsq : sStar = q 0 := by simp [sStar, hy0]
              linarith [hq 0]
            · obtain ⟨u₀, hu₀_ne⟩ := Function.ne_iff.mp hy0
              have hu₀_pos : 0 < yStar u₀ :=
                lt_of_le_of_ne (hyStar_sol.nonneg u₀) hu₀_ne.symm
              have hle_u₀ : yStar u₀ ≤ yB u₀ := by
                have h := hnn u₀.succ
                simp only [w, Pi.sub_apply, zB, zStar, Fin.cons_succ, sub_nonneg] at h
                exact h
              have hyB_pos : 0 < yB u₀ := lt_of_lt_of_le hu₀_pos hle_u₀
              have hact_B : (B *ᵥ yB + q') u₀ = 0 :=
                (mul_eq_zero.mp (hyB_sol.mul_eq_zero u₀)).resolve_left hyB_pos.ne'
              have hact_S : (S *ᵥ yStar + qtilde) u₀ = 0 :=
                (mul_eq_zero.mp (hyStar_sol.mul_eq_zero u₀)).resolve_left hu₀_pos.ne'
              have hAw_zero : (A *ᵥ w) u₀.succ = 0 := by
                rw [hAw u₀.succ, hzB_succ u₀, hzStar_succ u₀, hact_B, hact_S, sub_self]
              have hAw_neg : (A *ᵥ w) u₀.succ < 0 := by
                simp only [mulVec, dotProduct]
                exact Finset.sum_neg'
                  (fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg u₀.succ j).le (hnn j))
                  ⟨0, Finset.mem_univ 0, mul_neg_of_neg_of_pos (hneg u₀.succ 0) hw0⟩
              exact hAw_neg.ne hAw_zero
          obtain ⟨i, hi⟩ := hA.exists_mul_mulVec_pos hneg ⟨0, hw0⟩ hw_neg
          exact not_lt_of_ge (hw_le i) hi

/-- **Existence of a nonzero LCP solution for entrywise negative N-matrices**: on any nonempty
finite index type, if `A : Matrix ι ι ℝ` is an entrywise strictly negative N-matrix and `q` is
entrywise strictly positive, then `Complementarity.IsLCPSolution A q` admits a nonzero solution. -/
theorem IsNMatrix.exists_nonzero_isLCPSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsNMatrix) (hneg : ∀ i j, A i j < 0) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ Complementarity.IsLCPSolution A q x := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  obtain ⟨x', hx'_ne, hx'_sol⟩ := exists_nonzero_isLCPSolution_fin m (A.submatrix e e)
    (hA.submatrix_equiv e) (fun u v ↦ hneg (e u) (e v)) (q ∘ e) (fun u ↦ hq (e u))
  let x : ι → ℝ := x' ∘ e.symm
  have hxe : ∀ u, x (e u) = x' u := fun u ↦ by simp [x]
  have hAx : ∀ i, (A *ᵥ x + q) i = ((A.submatrix e e) *ᵥ x' + (q ∘ e)) (e.symm i) := fun i ↦ by
    simp only [Pi.add_apply, mulVec, dotProduct, submatrix_apply, Function.comp_apply, x]
    rw [← Equiv.sum_comp e (fun k ↦ A i k * x' (e.symm k))]
    simp
  refine ⟨x, fun h0 ↦ hx'_ne (funext fun u ↦ by simpa [hxe u] using congrFun h0 (e u)),
    Complementarity.isLCPSolution_iff.mpr
      ⟨fun i ↦ hx'_sol.nonneg (e.symm i),
        fun i ↦ by rw [hAx i]; exact hx'_sol.map_nonneg (e.symm i),
        fun i ↦ by rw [hAx i]; exact hx'_sol.mul_eq_zero (e.symm i)⟩⟩

/-- **Unique nonzero LCP solution for entrywise negative N-matrices**: under `A.IsNMatrix`,
`∀ i j, A i j < 0`, and `∀ i, 0 < q i` on a nonempty finite index type, there exists a unique
nonzero solution `x ≠ 0` to `Complementarity.IsLCPSolution A q x`. -/
theorem IsNMatrix.existsUnique_nonzero_isLCPSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsNMatrix) (hneg : ∀ i j, A i j < 0) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    ∃! x : ι → ℝ, x ≠ 0 ∧ Complementarity.IsLCPSolution A q x := by
  obtain ⟨x, hx_ne, hx_sol⟩ := hA.exists_nonzero_isLCPSolution hneg hq
  exact ⟨x, ⟨hx_ne, hx_sol⟩, fun y ⟨hy_ne, hy_sol⟩ ↦
    hA.eq_of_isLCPSolution_ne_zero hneg hy_sol hx_sol hy_ne hx_ne⟩

/-- **Parthasarathy–Ravindran two-solution LCP theorem (forward direction)**: on a nonempty finite
index type, if `A : Matrix ι ι ℝ` is an entrywise strictly negative N-matrix and `∀ i, 0 < q i`,
then there is a nonzero vector `x ≠ 0` such that the solutions of `LCP(A, q)` are precisely `0`
and `x`. -/
theorem IsNMatrix.lcp_two_solutions {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNMatrix) (hneg : ∀ i j, A i j < 0) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ z : ι → ℝ, Complementarity.IsLCPSolution A q z ↔ z = 0 ∨ z = x := by
  obtain ⟨x, ⟨hx_ne, hx_sol⟩, huniq⟩ := hA.existsUnique_nonzero_isLCPSolution hneg hq
  refine ⟨x, hx_ne, fun z ↦ ⟨fun hz ↦ ?_, fun hor ↦ ?_⟩⟩
  · by_cases hz0 : z = 0
    · exact Or.inl hz0
    · exact Or.inr (huniq z ⟨hz0, hz⟩)
  · rcases hor with rfl | rfl
    · exact Complementarity.isLCPSolution_iff.mpr
        ⟨fun _ ↦ le_refl 0, fun i ↦ by simpa using (hq i).le, fun _ ↦ by simp⟩
    · exact hx_sol

/-- **Parthasarathy–Ravindran two-solution LCP theorem (converse direction)**: if `A : Matrix ι ι ℝ`
is entrywise strictly negative on a finite index type and for every strictly positive `q` the
problem `LCP(A, q)` has solution set `{0, x}` for some `x ≠ 0`, then `A` is an N-matrix. -/
theorem isNMatrix_of_lcp_two_solutions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hneg : ∀ i j, A i j < 0)
    (hlcp : ∀ q : ι → ℝ, (∀ i, 0 < q i) →
      ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ z : ι → ℝ, Complementarity.IsLCPSolution A q z ↔ z = 0 ∨ z = x) :
    A.IsNMatrix := by
  refine isNMatrix_of_forall_exists_mul_mulVec_pos hneg fun x ⟨ip, hip⟩ ⟨jm, hjm⟩ ↦ ?_
  by_contra hno
  push Not at hno
  let v : ι → ℝ := A *ᵥ x
  let xp : ι → ℝ := fun i ↦ max (x i) 0
  let xm : ι → ℝ := fun i ↦ max (-x i) 0
  let vp : ι → ℝ := fun i ↦ max (v i) 0
  let vm : ι → ℝ := fun i ↦ max (-v i) 0
  let q : ι → ℝ := vp - A *ᵥ xp
  have hx_split : xp - xm = x := by
    ext i
    simp only [Pi.sub_apply, xp, xm]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hv_split : vp - vm = v := by
    ext i
    simp only [Pi.sub_apply, vp, vm]
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hxp_i : 0 < xp ip := lt_max_of_lt_left hip
  have hxm_j : 0 < xm jm := lt_max_of_lt_left (neg_pos.mpr hjm)
  have hhq : ∀ i, 0 < q i := fun i ↦ by
    have hAxp_neg : (A *ᵥ xp) i < 0 := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_neg'
        (fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg i k).le (le_max_right _ _))
        ⟨ip, Finset.mem_univ ip, mul_neg_of_neg_of_pos (hneg i ip) hxp_i⟩
    have hvp_nn : 0 ≤ vp i := le_max_right _ _
    simp only [q, Pi.sub_apply]
    linarith
  have hAxp : A *ᵥ xp + q = vp := by simp [q]
  have hAxm : A *ᵥ xm + q = vm := by
    have hsub : A *ᵥ xp - A *ᵥ xm = v := by rw [← mulVec_sub, hx_split]
    ext i
    have hi_sub := congrFun hsub i
    have hi_v := congrFun hv_split i
    simp only [q, Pi.add_apply, Pi.sub_apply] at hi_sub hi_v ⊢
    linarith
  have hsol_p : Complementarity.IsLCPSolution A q xp := by
    rw [Complementarity.isLCPSolution_iff, hAxp]
    refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩
    rcases le_or_gt (x i) 0 with hle | hgt
    · simp [xp, max_eq_right hle]
    · have hvi_le : v i ≤ 0 := by
        by_contra hv_pos
        push Not at hv_pos
        exact not_lt_of_ge (hno i) (mul_pos hgt hv_pos)
      simp [vp, max_eq_right hvi_le]
  have hsol_m : Complementarity.IsLCPSolution A q xm := by
    rw [Complementarity.isLCPSolution_iff, hAxm]
    refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩
    rcases le_or_gt 0 (x i) with hge | hlt
    · simp [xm, max_eq_right (neg_nonpos.mpr hge)]
    · have hvi_ge : 0 ≤ v i := by
        by_contra hv_neg
        push Not at hv_neg
        exact not_lt_of_ge (hno i) (mul_pos_of_neg_of_neg hlt hv_neg)
      simp [vm, max_eq_right (neg_nonpos.mpr hvi_ge)]
  have hxp_ne : xp ≠ 0 := fun h0 ↦ hxp_i.ne' (congrFun h0 ip)
  have hxm_ne : xm ≠ 0 := fun h0 ↦ hxm_j.ne' (congrFun h0 jm)
  have hpm_ne : xp ≠ xm := by
    intro heq
    have hxm_i : xm ip = 0 := max_eq_right (neg_nonpos.mpr hip.le)
    exact hxp_i.ne' (by rw [congrFun heq ip, hxm_i])
  obtain ⟨xStar, _, hiff⟩ := hlcp q hhq
  have hp_eq : xp = xStar := ((hiff xp).mp hsol_p).resolve_left hxp_ne
  have hm_eq : xm = xStar := ((hiff xm).mp hsol_m).resolve_left hxm_ne
  exact hpm_ne (hp_eq.trans hm_eq.symm)

/-- **Parthasarathy–Ravindran LCP characterization (two-solution form)**: on a nonempty finite
index type, an entrywise strictly negative real matrix `A : Matrix ι ι ℝ` is an N-matrix if and
only if for every strictly positive vector `q : ι → ℝ`, `LCP(A, q)` has solution set `{0, x}` for
some `x ≠ 0`. -/
theorem isNMatrix_iff_lcp_two_solutions {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hneg : ∀ i j, A i j < 0) :
    A.IsNMatrix ↔ ∀ q : ι → ℝ, (∀ i, 0 < q i) →
      ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ z : ι → ℝ, Complementarity.IsLCPSolution A q z ↔ z = 0 ∨ z = x :=
  ⟨fun hA _ hq ↦ hA.lcp_two_solutions hneg hq, isNMatrix_of_lcp_two_solutions hneg⟩

/-- **Parthasarathy–Ravindran LCP characterization (unique-nonzero-solution form)**: on a nonempty
finite index type, an entrywise strictly negative real matrix `A : Matrix ι ι ℝ` is an N-matrix if
and only if for every strictly positive vector `q : ι → ℝ`, `LCP(A, q)` admits a unique nonzero
solution. -/
theorem isNMatrix_iff_existsUnique_nonzero_isLCPSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hneg : ∀ i j, A i j < 0) :
    A.IsNMatrix ↔
      ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∃! x : ι → ℝ, x ≠ 0 ∧ Complementarity.IsLCPSolution A q x := by
  refine ⟨fun hA _ hq ↦ hA.existsUnique_nonzero_isLCPSolution hneg hq, fun huniq ↦ ?_⟩
  refine isNMatrix_of_lcp_two_solutions hneg fun q hq ↦ ?_
  obtain ⟨x, ⟨hx_ne, hx_sol⟩, hx_u⟩ := huniq q hq
  refine ⟨x, hx_ne, fun z ↦ ⟨fun hz ↦ ?_, fun hor ↦ ?_⟩⟩
  · by_cases hz0 : z = 0
    · exact Or.inl hz0
    · exact Or.inr (hx_u z ⟨hz0, hz⟩)
  · rcases hor with rfl | rfl
    · exact Complementarity.isLCPSolution_iff.mpr
        ⟨fun _ ↦ le_refl 0, fun i ↦ by simpa using (hq i).le, fun _ ↦ by simp⟩
    · exact hx_sol

end LinearComplementarity

/-! ### Concrete `Fin 2` witnesses and sharpness examples -/

section Witnesses

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: `Matrix.of ![![-1, -2], ![-2, -1]]` is an
entrywise strictly negative N-matrix (`det = -3 < 0`). -/
theorem exists_isNMatrix_entry_neg_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, A i j < 0) ∧ A.IsNMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![(-1 : ℝ), -2], ![-2, -1]]
  have hneg : ∀ i j : Fin 2, A i j < 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hN : A.IsNMatrix := by
    rw [isNMatrix_fin_two_iff, det_fin_two]
    norm_num [A]
  exact ⟨A, hneg, hN⟩

/-- Separation and sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: the non-symmetric matrix
`Matrix.of ![![-1, 2], ![1, -1]]` is an N-matrix (`det = -1 < 0`) with strictly positive
off-diagonal entries, and the mixed-sign vector `x = ![1, -1]` satisfies `x i * (A *ᵥ x) i < 0` at
both coordinates, showing that `∀ i j, A i j < 0` cannot be omitted in
`Matrix.IsNMatrix.exists_mul_mulVec_pos`. -/
theorem exists_isNMatrix_entry_pos_not_snr_twoByTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A.IsNMatrix ∧ ¬ A.IsSymm ∧ 0 < A 0 1 ∧ 0 < x 0 ∧ x 1 < 0 ∧
        ∀ i, x i * (A *ᵥ x) i < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of ![![(-1 : ℝ), 2], ![1, -1]]
  let x : Fin 2 → ℝ := ![1, -1]
  have hN : A.IsNMatrix := by
    rw [isNMatrix_fin_two_iff, det_fin_two]
    norm_num [A]
  have hns : ¬ A.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [A] at h01
  have hsnr_fail : ∀ i : Fin 2, x i * (A *ᵥ x) i < 0 := fun i ↦ by
    fin_cases i <;> norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨A, x, hN, hns, by norm_num [A], by norm_num [x], by norm_num [x], hsnr_fail⟩

/-- Non-tautology witness on `Matrix (Fin 2) (Fin 2) ℝ`: `Matrix.of ![![-2, -1], ![-1, -2]]` is
entrywise strictly negative yet has positive determinant `3 > 0`, and therefore fails
`Matrix.IsNMatrix`. -/
theorem exists_entry_neg_not_isNMatrix_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, B i j < 0) ∧ 0 < B.det ∧ ¬ B.IsNMatrix := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := of ![![(-2 : ℝ), -1], ![-1, -2]]
  have hneg : ∀ i j : Fin 2, B i j < 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hdet : 0 < B.det := by
    rw [det_fin_two]
    norm_num [B]
  exact ⟨B, hneg, hdet, fun hN ↦ absurd hN.det_neg (not_lt_of_gt hdet)⟩

end Witnesses

end Matrix
