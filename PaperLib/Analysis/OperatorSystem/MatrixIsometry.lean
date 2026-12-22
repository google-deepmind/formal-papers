module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Hermitian Matrix Order Isomorphisms and Easy Matrix Isometries

Self-contained matrix-algebra theory of unital `⋆`-preserving Hermitian order isomorphisms
(equivalently, unital `⋆`-preserving spectral-norm isometries on Hermitian matrices)
$\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ and the four-way algebraic
characterization of easy block-diagonal matrix isometries.

## Main declarations

- `Matrix.IsHermitianOrderIso`: unital `⋆`-preserving `ℂ`-linear maps
  $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ preserving and reflecting
  positive semidefiniteness on Hermitian matrices (`IsHermitianOrderIso.injective`,
  `IsHermitianOrderIso.posSemidef_iff_of_all`, `Matrix.isHermitianOrderIso_iff_cstarNorm_eq`,
  `Matrix.isHermitianOrderIso_of_cstarNorm_eq`).
- `Matrix.blockDiagSplit`, `Matrix.IsEasyMatrixIsometry`: block-diagonal splitting along
  $d + (r - d) = r$ and easy matrix isometries unitary-conjugate to $A \oplus \psi(A)$ or
  $A^{\mathsf{T}} \oplus \psi(A)$.
- `Matrix.IsHermitianOrderIso.easyMatrixIsometry_tfae`,
  `Matrix.IsHermitianOrderIso.easyMatrixIsometry_euclidean_tfae`: equivalence of Kraus-sum
  compression, single isometric compression, easy block-diagonalization, and matrix-unit vector
  systems.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### Unital Hermitian order isomorphisms and C⋆-spectral norm bridge -/

section HermitianOrderIso

variable {d r : ℕ}

/-- A `ℂ`-linear map $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ is a
unital Hermitian order isomorphism if it preserves the identity matrix, commutes with conjugate
transposition, and preserves and reflects positive semidefiniteness on Hermitian matrices. -/
def IsHermitianOrderIso (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop :=
  φ 1 = 1 ∧ (∀ A, φ Aᴴ = (φ A)ᴴ) ∧
    ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian → (A.PosSemidef ↔ (φ A).PosSemidef)

/-- Explicit conjunction defining `Matrix.IsHermitianOrderIso`. -/
theorem isHermitianOrderIso_def (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) :
    IsHermitianOrderIso φ =
      (φ 1 = 1 ∧ (∀ A, φ Aᴴ = (φ A)ᴴ) ∧
        ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian → (A.PosSemidef ↔ (φ A).PosSemidef)) := rfl

@[grind =]
theorem isHermitianOrderIso_iff {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} :
    IsHermitianOrderIso φ ↔
      φ 1 = 1 ∧ (∀ A, φ Aᴴ = (φ A)ᴴ) ∧
        ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian → (A.PosSemidef ↔ (φ A).PosSemidef) :=
  Iff.rfl

namespace IsHermitianOrderIso

variable {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}

/-- A unital Hermitian order isomorphism sends the identity matrix to the identity matrix. -/
theorem map_one (hφ : IsHermitianOrderIso φ) : φ 1 = 1 := hφ.1

/-- A unital Hermitian order isomorphism commutes with the conjugate transpose. -/
theorem map_conjTranspose (hφ : IsHermitianOrderIso φ) (A : Matrix (Fin d) (Fin d) ℂ) :
    φ Aᴴ = (φ A)ᴴ := hφ.2.1 A

/-- A unital Hermitian order isomorphism preserves and reflects positive semidefiniteness on
Hermitian matrices. -/
theorem posSemidef_iff (hφ : IsHermitianOrderIso φ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : A.PosSemidef ↔ (φ A).PosSemidef := hφ.2.2 A hA

/-- A unital Hermitian order isomorphism maps Hermitian matrices to Hermitian matrices. -/
theorem isHermitian_map (hφ : IsHermitianOrderIso φ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (φ A).IsHermitian := by
  rw [IsHermitian, ← hφ.map_conjTranspose, hA.eq]

private lemma eq_zero_of_isHermitian_of_map_eq_zero (hφ : IsHermitianOrderIso φ)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (h0 : φ H = 0) : H = 0 := by
  have hpos : H.PosSemidef := (hφ.posSemidef_iff hH).mpr (h0 ▸ PosSemidef.zero)
  have hneg : (-H).PosSemidef :=
    (hφ.posSemidef_iff hH.neg).mpr (by rw [map_neg, h0, neg_zero]; exact PosSemidef.zero)
  exact le_antisymm (by simpa [Matrix.le_iff] using hneg) hpos.nonneg

/-- Every unital Hermitian order isomorphism $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to
\mathrm{Mat}_r(\mathbb{C})$ is injective, proved via the Cartesian decomposition
$A = H_1 + i H_2$ into Hermitian parts. -/
theorem injective (hφ : IsHermitianOrderIso φ) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]; intro A hA
  have hAstar : φ Aᴴ = 0 := by rw [hφ.map_conjTranspose, hA, conjTranspose_zero]
  let H₁ : Matrix (Fin d) (Fin d) ℂ := (2⁻¹ : ℂ) • (A + Aᴴ)
  let H₂ : Matrix (Fin d) (Fin d) ℂ := (-Complex.I * 2⁻¹) • (A - Aᴴ)
  have hH₁ : H₁ = 0 := hφ.eq_zero_of_isHermitian_of_map_eq_zero
    (by ext i j; simp [H₁, add_comm]) (by simp [H₁, map_add, hA, hAstar])
  have hH₂ : H₂ = 0 := hφ.eq_zero_of_isHermitian_of_map_eq_zero
    (by
      ext i j
      change star ((-Complex.I * 2⁻¹) * (A j i - star (A i j))) =
        (-Complex.I * 2⁻¹) * (A i j - star (A j i))
      simp only [star_mul, star_sub, star_neg, Complex.star_def, Complex.conj_I,
        RingHomCompTriple.comp_apply, RingHom.id_apply, map_inv₀, map_ofNat]
      ring)
    (by simp [H₂, map_sub, hA, hAstar])
  have hdecomp : A = H₁ + Complex.I • H₂ := by
    ext i j
    change A i j = 2⁻¹ * (A i j + Aᴴ i j) + Complex.I * ((-Complex.I * 2⁻¹) * (A i j - Aᴴ i j))
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    linear_combination -(2⁻¹ * (A i j - Aᴴ i j)) * hI
  rw [hdecomp, hH₁, hH₂, smul_zero, add_zero]

/-- A unital Hermitian order isomorphism preserves and reflects Hermiticity on all matrices. -/
theorem isHermitian_iff (hφ : IsHermitianOrderIso φ) (A : Matrix (Fin d) (Fin d) ℂ) :
    A.IsHermitian ↔ (φ A).IsHermitian := by
  rw [IsHermitian, IsHermitian, ← hφ.injective.eq_iff, hφ.map_conjTranspose]

/-- Every unital Hermitian order isomorphism preserves and reflects positive semidefiniteness on
arbitrary (not a priori Hermitian) matrices. -/
theorem posSemidef_iff_of_all (hφ : IsHermitianOrderIso φ) (A : Matrix (Fin d) (Fin d) ℂ) :
    A.PosSemidef ↔ (φ A).PosSemidef :=
  ⟨fun hA ↦ (hφ.posSemidef_iff hA.isHermitian).mp hA,
    fun hφA ↦ (hφ.posSemidef_iff ((hφ.isHermitian_iff A).mpr hφA.isHermitian)).mpr hφA⟩

/-- A unital Hermitian order isomorphism preserves and reflects positive semidefiniteness of
differences. -/
theorem posSemidef_sub_iff (hφ : IsHermitianOrderIso φ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (B - A).PosSemidef ↔ (φ B - φ A).PosSemidef := by
  rw [← map_sub]; exact hφ.posSemidef_iff_of_all (B - A)

end IsHermitianOrderIso

private lemma isSelfAdjoint_ofMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsSelfAdjoint (CStarMatrix.ofMatrix A) ↔ A.IsHermitian :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ congrArg (fun M ↦ M i j) h,
    fun h ↦ CStarMatrix.ext fun i j ↦ congrArg (fun M ↦ M i j) h⟩

private lemma isHermitian_real_smul_one {n : ℕ} (t : ℝ) :
    ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma algebraMap_real_cstarMatrix {n : ℕ} (t : ℝ) :
    algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) t = CStarMatrix.ofMatrix ((t : ℂ) • 1) := by
  ext i j; simp [CStarMatrix.algebraMap_apply, Matrix.one_apply]

private lemma algebraMap_real_cstarMatrix_mono {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) s ≤
      algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) t := by
  rw [← sub_nonneg, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hst) zero_le_one

private lemma norm_algebraMap_real_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ‖algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) t‖ ≤ t := by
  rw [algebraMap_real_cstarMatrix, ← CStarMatrix.smul_of, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht]
  by_cases hn : n = 0
  · subst hn
    have hzero : CStarMatrix.ofMatrix (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 :=
      CStarMatrix.ext fun i ↦ Fin.elim0 i
    simp [hzero, ht]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hone : CStarMatrix.ofMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := rfl
    simp [hone]

private lemma cstarNorm_le_iff_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖CStarMatrix.ofMatrix A‖ ≤ t ↔
      ((t : ℂ) • 1 + A).PosSemidef ∧ ((t : ℂ) • 1 - A).PosSemidef := by
  have hx : IsSelfAdjoint (CStarMatrix.ofMatrix A) := (isSelfAdjoint_ofMatrix_iff A).mpr hA
  have hleft : (-algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) t ≤ CStarMatrix.ofMatrix A) ↔
      ((t : ℂ) • 1 + A).PosSemidef := by
    rw [← sub_nonneg, sub_neg_eq_add, algebraMap_real_cstarMatrix, CStarMatrix.of_add_of,
      add_comm A, CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
  have hright : (CStarMatrix.ofMatrix A ≤ algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) t) ↔
      ((t : ℂ) • 1 - A).PosSemidef := by
    rw [← sub_nonneg, algebraMap_real_cstarMatrix, CStarMatrix.of_sub_of,
      CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
  rw [← hleft, ← hright]
  refine ⟨fun hle ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hmono := algebraMap_real_cstarMatrix_mono (n := n) hle
    refine ⟨?_, (IsSelfAdjoint.le_algebraMap_norm_self _ hx).trans hmono⟩
    rw [neg_le]
    have hnorm_neg : ‖-CStarMatrix.ofMatrix A‖ = ‖CStarMatrix.ofMatrix A‖ := norm_neg _
    rw [← hnorm_neg] at hmono
    exact (IsSelfAdjoint.le_algebraMap_norm_self _ hx.neg).trans hmono
  · refine (hx.norm_le_max_of_le_of_le h1 h2).trans ?_
    rw [norm_neg, max_self]
    exact norm_algebraMap_real_le ht

private lemma posSemidef_iff_cstarNorm_sub_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {t : ℝ} (ht : ‖CStarMatrix.ofMatrix A‖ ≤ t) :
    A.PosSemidef ↔ ‖CStarMatrix.ofMatrix ((t : ℂ) • 1 - A)‖ ≤ t := by
  have hx : IsSelfAdjoint (CStarMatrix.ofMatrix A) := (isSelfAdjoint_ofMatrix_iff A).mpr hA
  have ht0 : 0 ≤ t := (norm_nonneg (CStarMatrix.ofMatrix A)).trans ht
  rw [show CStarMatrix.ofMatrix ((t : ℂ) • 1 - A) =
      algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) t - CStarMatrix.ofMatrix A by
      rw [← CStarMatrix.of_sub_of, ← algebraMap_real_cstarMatrix],
    show A.PosSemidef ↔ 0 ≤ CStarMatrix.ofMatrix A by
      rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]]
  refine ⟨fun hx_pos ↦ ?_, fun hnorm ↦ ?_⟩
  · have hxc := (IsSelfAdjoint.le_algebraMap_norm_self _ hx).trans
      (algebraMap_real_cstarMatrix_mono ht)
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ ht0 (sub_nonneg.mpr hxc)).mpr
      (sub_le_self _ hx_pos)
  · have hcsa : IsSelfAdjoint (algebraMap ℝ (CStarMatrix (Fin n) (Fin n) ℂ) t) := by
      rw [algebraMap_real_cstarMatrix, isSelfAdjoint_ofMatrix_iff]
      exact isHermitian_real_smul_one t
    have hle := (IsSelfAdjoint.le_algebraMap_norm_self _ (hcsa.sub hx)).trans
      (algebraMap_real_cstarMatrix_mono hnorm)
    exact sub_nonneg.mp (by simpa using sub_le_sub_left hle (algebraMap ℝ _ t))

/-- Every unital Hermitian order isomorphism is isometric on Hermitian matrices with respect to the
C⋆-algebra operator norm on `CStarMatrix`. -/
theorem IsHermitianOrderIso.cstarNorm_eq
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ‖CStarMatrix.ofMatrix (φ A)‖ = ‖CStarMatrix.ofMatrix A‖ := by
  have hiff : ∀ {t : ℝ}, 0 ≤ t →
      (‖CStarMatrix.ofMatrix (φ A)‖ ≤ t ↔ ‖CStarMatrix.ofMatrix A‖ ≤ t) := fun ht ↦ by
    rw [cstarNorm_le_iff_posSemidef (hφ.isHermitian_map hA) ht, cstarNorm_le_iff_posSemidef hA ht,
      ← show φ ((_ : ℂ) • 1 + A) = _ + φ A by rw [map_add, map_smul, hφ.map_one],
      ← show φ ((_ : ℂ) • 1 - A) = _ - φ A by rw [map_sub, map_smul, hφ.map_one],
      ← hφ.posSemidef_iff_of_all, ← hφ.posSemidef_iff_of_all]
  exact le_antisymm ((hiff (norm_nonneg _)).mpr le_rfl) ((hiff (norm_nonneg _)).mp le_rfl)

/-- For a unital `⋆`-preserving `ℂ`-linear map $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to
\mathrm{Mat}_r(\mathbb{C})$, being a Hermitian order isomorphism is equivalent to preserving the
C⋆-spectral norm on all Hermitian matrices. -/
theorem isHermitianOrderIso_iff_cstarNorm_eq
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (h1 : φ 1 = 1) (hstar : ∀ A, φ Aᴴ = (φ A)ᴴ) :
    IsHermitianOrderIso φ ↔
      ∀ A : Matrix (Fin d) (Fin d) ℂ,
        A.IsHermitian → ‖CStarMatrix.ofMatrix (φ A)‖ = ‖CStarMatrix.ofMatrix A‖ := by
  refine ⟨fun hφ A hA ↦ hφ.cstarNorm_eq hA, fun hnorm ↦ ⟨h1, hstar, fun A hA ↦ ?_⟩⟩
  have hφA : (φ A).IsHermitian := by rw [IsHermitian, ← hstar, hA.eq]
  let t : ℝ := ‖CStarMatrix.ofMatrix A‖
  rw [posSemidef_iff_cstarNorm_sub_le hA (le_rfl : _ ≤ t),
    posSemidef_iff_cstarNorm_sub_le hφA (by rw [hnorm A hA] : _ ≤ t),
    ← show φ ((t : ℂ) • 1 - A) = (t : ℂ) • 1 - φ A by rw [map_sub, map_smul, h1],
    hnorm _ ((isHermitian_real_smul_one t).sub hA)]

/-- Every unital `⋆`-preserving `ℂ`-linear map between matrix algebras that is isometric for the
full C⋆-operator norm is a unital Hermitian order isomorphism. -/
theorem isHermitianOrderIso_of_cstarNorm_eq
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (h1 : φ 1 = 1) (hstar : ∀ A, φ Aᴴ = (φ A)ᴴ)
    (hnorm : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      ‖CStarMatrix.ofMatrix (φ A)‖ = ‖CStarMatrix.ofMatrix A‖) :
    IsHermitianOrderIso φ :=
  (isHermitianOrderIso_iff_cstarNorm_eq h1 hstar).mpr fun A _ ↦ hnorm A

end HermitianOrderIso

/-! ### Block-diagonal splitting and easy matrix isometries -/

section EasyIsometry

/-- Block-diagonal matrix in $\mathrm{Mat}_r(\mathbb{C})$ placing $X \in \mathrm{Mat}_d(\mathbb{C})$
in the top-left $d \times d$ block and $Y \in \mathrm{Mat}_{r - d}(\mathbb{C})$ in the bottom-right
$(r - d) \times (r - d)$ block, with zeros off-diagonal. -/
def blockDiagSplit {d r : ℕ} (h : d ≤ r)
    (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun (i j : Fin r) ↦
    if hi : (i : ℕ) < d then
      if hj : (j : ℕ) < d then X ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if hj : (j : ℕ) < d then 0
      else Y ⟨(i : ℕ) - d, by omega⟩ ⟨(j : ℕ) - d, by omega⟩

/-- Explicit entrywise formula for `Matrix.blockDiagSplit`. -/
theorem blockDiagSplit_def {d r : ℕ} (h : d ≤ r)
    (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) :
    blockDiagSplit h X Y = Matrix.of fun (i j : Fin r) ↦
      if hi : (i : ℕ) < d then
        if hj : (j : ℕ) < d then X ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : (j : ℕ) < d then 0
        else Y ⟨(i : ℕ) - d, by omega⟩ ⟨(j : ℕ) - d, by omega⟩ := rfl

@[simp, grind =]
theorem blockDiagSplit_apply {d r : ℕ} (h : d ≤ r)
    (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) (i j : Fin r) :
    blockDiagSplit h X Y i j =
      if hi : (i : ℕ) < d then
        if hj : (j : ℕ) < d then X ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : (j : ℕ) < d then 0
        else Y ⟨(i : ℕ) - d, by omega⟩ ⟨(j : ℕ) - d, by omega⟩ := rfl

private def finSplitEquiv {d r : ℕ} (h : d ≤ r) : Fin d ⊕ Fin (r - d) ≃ Fin r where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨d + j.val, by omega⟩
  invFun k := if hk : (k : ℕ) < d then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨(k : ℕ) - d, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr j => by simp [show ¬ d + (j : ℕ) < d by omega]
  right_inv k := by
    by_cases hk : (k : ℕ) < d
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; exact Fin.ext (by simp; omega)

private lemma blockDiagSplit_eq_reindex_fromBlocks {d r : ℕ} (h : d ≤ r)
    (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) :
    blockDiagSplit h X Y = Matrix.reindex (finSplitEquiv h) (finSplitEquiv h)
      (Matrix.fromBlocks X 0 0 Y) := by
  ext i j
  simp only [blockDiagSplit_apply, reindex_apply, submatrix_apply, finSplitEquiv,
    Equiv.coe_fn_symm_mk]
  by_cases hi : (i : ℕ) < d <;> by_cases hj : (j : ℕ) < d <;> simp [hi, hj]

@[simp]
theorem blockDiagSplit_zero {d r : ℕ} (h : d ≤ r) :
    blockDiagSplit h (0 : Matrix (Fin d) (Fin d) ℂ) 0 = 0 := by
  ext i j; by_cases hi : (i : ℕ) < d <;> by_cases hj : (j : ℕ) < d <;> simp [hi, hj]

@[simp]
theorem blockDiagSplit_one {d r : ℕ} (h : d ≤ r) :
    blockDiagSplit h (1 : Matrix (Fin d) (Fin d) ℂ) 1 = 1 := by
  rw [blockDiagSplit_eq_reindex_fromBlocks, Matrix.fromBlocks_one]
  exact (reindexAlgEquiv ℂ ℂ (finSplitEquiv h)).map_one

@[simp]
theorem blockDiagSplit_add {d r : ℕ} (h : d ≤ r)
    (X₁ X₂ : Matrix (Fin d) (Fin d) ℂ) (Y₁ Y₂ : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) :
    blockDiagSplit h (X₁ + X₂) (Y₁ + Y₂) =
      blockDiagSplit h X₁ Y₁ + blockDiagSplit h X₂ Y₂ := by
  ext i j; by_cases hi : (i : ℕ) < d <;> by_cases hj : (j : ℕ) < d <;> simp [hi, hj]

@[simp]
theorem blockDiagSplit_smul {d r : ℕ} (h : d ≤ r) (c : ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) :
    blockDiagSplit h (c • X) (c • Y) = c • blockDiagSplit h X Y := by
  ext i j; by_cases hi : (i : ℕ) < d <;> by_cases hj : (j : ℕ) < d <;> simp [hi, hj]

@[simp]
theorem blockDiagSplit_conjTranspose {d r : ℕ} (h : d ≤ r)
    (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) :
    (blockDiagSplit h X Y)ᴴ = blockDiagSplit h Xᴴ Yᴴ := by
  ext i j; simp only [conjTranspose_apply, blockDiagSplit_apply]
  by_cases hi : (i : ℕ) < d <;> by_cases hj : (j : ℕ) < d <;> simp [hi, hj]

@[simp]
theorem blockDiagSplit_mul {d r : ℕ} (h : d ≤ r)
    (X₁ X₂ : Matrix (Fin d) (Fin d) ℂ) (Y₁ Y₂ : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) :
    blockDiagSplit h (X₁ * X₂) (Y₁ * Y₂) =
      blockDiagSplit h X₁ Y₁ * blockDiagSplit h X₂ Y₂ := by
  rw [blockDiagSplit_eq_reindex_fromBlocks, blockDiagSplit_eq_reindex_fromBlocks,
    blockDiagSplit_eq_reindex_fromBlocks,
    show Matrix.fromBlocks (X₁ * X₂) (0 : Matrix (Fin d) (Fin (r - d)) ℂ)
      (0 : Matrix (Fin (r - d)) (Fin d) ℂ) (Y₁ * Y₂) =
      Matrix.fromBlocks X₁ 0 0 Y₁ * Matrix.fromBlocks X₂ 0 0 Y₂ by
      simp [Matrix.fromBlocks_multiply]]
  exact (reindexAlgEquiv ℂ ℂ (finSplitEquiv h)).map_mul _ _

@[simp]
theorem posSemidef_blockDiagSplit_iff {d r : ℕ} (h : d ≤ r)
    {X : Matrix (Fin d) (Fin d) ℂ} {Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ} :
    (blockDiagSplit h X Y).PosSemidef ↔ X.PosSemidef ∧ Y.PosSemidef := by
  rw [blockDiagSplit_eq_reindex_fromBlocks, reindex_apply,
    posSemidef_submatrix_equiv (finSplitEquiv h).symm]
  refine ⟨fun hpsd ↦ ⟨?_, ?_⟩, fun ⟨hX, hY⟩ ↦ ?_⟩
  · convert hpsd.submatrix Sum.inl using 1; ext; rfl
  · convert hpsd.submatrix Sum.inr using 1; ext; rfl
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext (i | i) (j | j) <;> simp [hX.1.apply, hY.1.apply], fun z ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr z]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fromBlocks_mulVec, zero_mulVec,
      add_zero, zero_add, dotProduct]
    exact add_nonneg (hX.dotProduct_mulVec_nonneg _) (hY.dotProduct_mulVec_nonneg _)

/-- A `ℂ`-linear map $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ is an
easy matrix isometry if after conjugation by some $U \in \mathrm{U}(r)$ it splits block-diagonally
as $A \oplus \psi(A)$ or $A^{\mathsf{T}} \oplus \psi(A)$ for a unital `⋆`-preserving positive
linear map $\psi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_{r - d}(\mathbb{C})$. -/
def IsEasyMatrixIsometry {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∃ (h : d ≤ r) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r - d)) (Fin (r - d)) ℂ),
      ψ 1 = 1 ∧ (∀ A, ψ Aᴴ = (ψ A)ᴴ) ∧ (∀ A, A.PosSemidef → (ψ A).PosSemidef) ∧
        ((∀ A, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ) =
            blockDiagSplit h A (ψ A)) ∨
          (∀ A, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ) =
            blockDiagSplit h Aᵀ (ψ A)))

/-- Explicit existential definition of `Matrix.IsEasyMatrixIsometry`. -/
theorem isEasyMatrixIsometry_def {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) :
    IsEasyMatrixIsometry φ =
      (∃ (h : d ≤ r) (U : Matrix.unitaryGroup (Fin r) ℂ)
        (ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r - d)) (Fin (r - d)) ℂ),
          ψ 1 = 1 ∧ (∀ A, ψ Aᴴ = (ψ A)ᴴ) ∧ (∀ A, A.PosSemidef → (ψ A).PosSemidef) ∧
            ((∀ A, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ) =
                blockDiagSplit h A (ψ A)) ∨
              (∀ A, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ) =
                blockDiagSplit h Aᵀ (ψ A)))) := rfl

@[grind =]
theorem isEasyMatrixIsometry_iff {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} :
    IsEasyMatrixIsometry φ ↔
      ∃ (h : d ≤ r) (U : Matrix.unitaryGroup (Fin r) ℂ)
        (ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r - d)) (Fin (r - d)) ℂ),
          ψ 1 = 1 ∧ (∀ A, ψ Aᴴ = (ψ A)ᴴ) ∧ (∀ A, A.PosSemidef → (ψ A).PosSemidef) ∧
            ((∀ A, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ) =
                blockDiagSplit h A (ψ A)) ∨
              (∀ A, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ) =
                blockDiagSplit h Aᵀ (ψ A))) := Iff.rfl

/-- Every easy matrix isometry has codomain dimension at least its domain dimension ($d \le r$). -/
theorem IsEasyMatrixIsometry.le {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsEasyMatrixIsometry φ) : d ≤ r := hφ.choose

/-- Every easy matrix isometry is a unital Hermitian order isomorphism. -/
theorem IsEasyMatrixIsometry.isHermitianOrderIso {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsEasyMatrixIsometry φ) : IsHermitianOrderIso φ := by
  rcases hφ with ⟨h, U, ψ, hψ1, hψstar, hψpos, hbranch⟩
  have hU_mul : (U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp U.property
  have inv_conj : ∀ {M N : Matrix (Fin r) (Fin r) ℂ},
      (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * M * (U : Matrix (Fin r) (Fin r) ℂ) = N →
        M = (U : Matrix (Fin r) (Fin r) ℂ) * N * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := fun hMN ↦ by
    rw [← hMN]; simp only [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hU_mul, Matrix.mul_one]
  rcases hbranch with hU | hU
  · refine ⟨by rw [inv_conj (hU 1), hψ1, blockDiagSplit_one, Matrix.mul_one, hU_mul],
      fun A ↦ by
        rw [inv_conj (hU Aᴴ), inv_conj (hU A), hψstar, ← blockDiagSplit_conjTranspose]
        simp [Matrix.mul_assoc],
      fun A _ ↦ ⟨fun hA ↦ by
        rw [inv_conj (hU A)]
        simpa using ((posSemidef_blockDiagSplit_iff h).mpr ⟨hA, hψpos A hA⟩)
          |>.mul_mul_conjTranspose_same (U : Matrix (Fin r) (Fin r) ℂ),
        fun hφA ↦ ((posSemidef_blockDiagSplit_iff h).mp
          (hU A ▸ hφA.conjTranspose_mul_mul_same (U : Matrix (Fin r) (Fin r) ℂ))).1⟩⟩
  · refine ⟨by rw [inv_conj (hU 1), transpose_one, hψ1, blockDiagSplit_one, Matrix.mul_one, hU_mul],
      fun A ↦ by
        have hct : Aᴴᵀ = Aᵀᴴ := by ext p q; rfl
        rw [inv_conj (hU Aᴴ), inv_conj (hU A), hct, hψstar, ← blockDiagSplit_conjTranspose]
        simp [Matrix.mul_assoc],
      fun A _ ↦ ⟨fun hA ↦ by
        rw [inv_conj (hU A)]
        simpa using ((posSemidef_blockDiagSplit_iff h).mpr ⟨hA.transpose, hψpos A hA⟩)
          |>.mul_mul_conjTranspose_same (U : Matrix (Fin r) (Fin r) ℂ),
        fun hφA ↦ posSemidef_transpose_iff.mp ((posSemidef_blockDiagSplit_iff h).mp
          (hU A ▸ hφA.conjTranspose_mul_mul_same (U : Matrix (Fin r) (Fin r) ℂ))).1⟩⟩

/-! #### Elementary PSD nullspace and rank-one projection helpers -/

private lemma mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) {u : Fin n → ℂ}
    (hu : star u ⬝ᵥ (M *ᵥ u) = 0) : M *ᵥ u = 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (show 0 ≤ CStarMatrix.ofMatrix M by rwa [CStarMatrix.nonneg_iff_posSemidef])
  let S : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm R
  have hMS : M = Sᴴ * S := by simpa [S] using congrArg CStarMatrix.ofMatrix.symm hR
  have h0 : star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hMS]; exact hu
  rw [hMS, ← mulVec_mulVec, dotProduct_star_self_eq_zero.mp h0, mulVec_zero]

private lemma isHermitian_vecMulVec_self {n : ℕ} (u : Fin n → ℂ) :
    (vecMulVec u (star u)).IsHermitian := by ext i j; simp [vecMulVec_apply, mul_comm]

private lemma vecMulVec_self_mulVec {n : ℕ} (u x : Fin n → ℂ) :
    vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
  ext i; change ∑ j : Fin n, u i * star (u j) * x j = (∑ j : Fin n, star (u j) * x j) * u i
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_vecMulVec_self {n : ℕ} (u : Fin n → ℂ) :
    (vecMulVec u (star u)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_vecMulVec_self u, fun x ↦ ?_⟩
  rw [vecMulVec_self_mulVec, dotProduct_smul, smul_eq_mul,
    show star x ⬝ᵥ u = star (star u ⬝ᵥ x) by simp [dotProduct, star_sum, mul_comm]]
  exact mul_star_self_nonneg (star u ⬝ᵥ x)

private lemma posSemidef_one_sub_vecMulVec_of_dotProduct_eq_one {n : ℕ} {u : Fin n → ℂ}
    (hu : star u ⬝ᵥ u = 1) : (1 - vecMulVec u (star u)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one.sub (isHermitian_vecMulVec_self u), fun x ↦ ?_⟩
  let w : Fin n → ℂ := x - (star u ⬝ᵥ x) • u
  have huw : star u ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hu]
  have hxw : star x ⬝ᵥ w = star w ⬝ᵥ w := by
    conv_lhs => rw [show x = (star u ⬝ᵥ x) • u + w by simp [w]]
    simp [star_add, star_smul, add_dotProduct, smul_dotProduct, huw]
  rw [sub_mulVec, one_mulVec, vecMulVec_self_mulVec, hxw]
  exact dotProduct_star_self_nonneg w

private lemma posSemidef_one_sub_two_vecMulVec {n : ℕ} {u v : Fin n → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    (1 - vecMulVec u (star u) - vecMulVec v (star v)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_one.sub (isHermitian_vecMulVec_self u)).sub
    (isHermitian_vecMulVec_self v), fun x ↦ ?_⟩
  have hvu : star v ⬝ᵥ u = 0 := by simpa [dotProduct, star_sum, mul_comm] using congrArg star huv
  let w : Fin n → ℂ := x - (star u ⬝ᵥ x) • u - (star v ⬝ᵥ x) • v
  have huw : star u ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hu, huv]
  have hvw : star v ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hv, hvu]
  have hxw : star x ⬝ᵥ w = star w ⬝ᵥ w := by
    conv_lhs => rw [show x = (star u ⬝ᵥ x) • u + (star v ⬝ᵥ x) • v + w by simp [w]]
    simp [star_add, star_smul, add_dotProduct, smul_dotProduct, huw, hvw]
  rw [sub_mulVec, sub_mulVec, one_mulVec, vecMulVec_self_mulVec, vecMulVec_self_mulVec, hxw]
  exact dotProduct_star_self_nonneg w

private lemma eq_sum_smul_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hi; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma inv_sqrt_two_mul_self :
    star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
  have hsqrt : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, hsqrt, Complex.ofReal_ofNat]

private lemma linearMap_eq_of_forall_vecMulVec_eq {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {L₁ L₂ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] E}
    (h : ∀ u : Fin n → ℂ, star u ⬝ᵥ u = 1 →
      L₁ (vecMulVec u (star u)) = L₂ (vecMulVec u (star u))) :
    L₁ = L₂ := by
  have hdiag : ∀ i : Fin n, L₁ (Matrix.single i i 1) = L₂ (Matrix.single i i 1) := fun i ↦ by
    rw [Matrix.single_eq_single_vecMulVec_single]
    simpa only [Pi.star_single, star_one] using h (Pi.single i 1) (by simp)
  have hbasis : ∀ i j : Fin n, L₁ (Matrix.single i j 1) = L₂ (Matrix.single i j 1) := by
    intro i j
    by_cases hij : i = j
    · exact hij ▸ hdiag i
    · have hji : j ≠ i := Ne.symm hij
      let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      have hr_self : r * star r = (2⁻¹ : ℂ) := (mul_comm _ _).trans inv_sqrt_two_mul_self
      have hr1 : (2 : ℂ) * (r * star r) = 1 := by rw [hr_self]; norm_num
      have hphase : ∀ z : ℂ, star z * z = 1 →
          L₁ (star z • Matrix.single i j 1 + z • Matrix.single j i 1) =
            L₂ (star z • Matrix.single i j 1 + z • Matrix.single j i 1) := fun z hz ↦ by
        let u : Fin n → ℂ := r • (Pi.single i 1 + z • Pi.single j 1)
        have hu : star u ⬝ᵥ u = 1 := by
          simp only [u, star_smul, star_add, Pi.star_single, star_one, smul_dotProduct,
            dotProduct_smul, add_dotProduct, dotProduct_add, single_dotProduct,
            Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hji,
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          linear_combination ((1 + star z * z) / 2) * hr1 + 2⁻¹ * hz
        have hPu : (2 : ℂ) • vecMulVec u (star u) =
            (Matrix.single i i 1 + Matrix.single j j 1) +
              (star z • Matrix.single i j 1 + z • Matrix.single j i 1) := by
          have hu1 : u = r • Pi.single i 1 + (r * z) • Pi.single j 1 := by
            simp [u, smul_add, smul_smul]
          have hu2 : star u = star r • Pi.single i 1 + (star r * star z) • Pi.single j 1 := by
            rw [hu1]; simp [star_add, star_smul, Pi.star_single, mul_comm]
          rw [hu2, hu1, add_vecMulVec, vecMulVec_add, vecMulVec_add, smul_vecMulVec, smul_vecMulVec,
            vecMulVec_smul, vecMulVec_smul, smul_vecMulVec, vecMulVec_smul, smul_vecMulVec,
            vecMulVec_smul]
          simp_rw [← Matrix.single_eq_single_vecMulVec_single, smul_add, smul_smul,
            hr1, show (2 : ℂ) * ((r * z) * (star r * star z)) = 1 by
              linear_combination (star z * z) * hr1 + hz,
            show (2 : ℂ) * (r * (star r * star z)) = star z by linear_combination star z * hr1,
            show (2 : ℂ) * ((r * z) * star r) = z by linear_combination z * hr1, one_smul]
          abel
        have h2 := congrArg ((2 : ℂ) • ·) (h u hu)
        rw [← map_smul, ← map_smul, hPu] at h2
        conv_lhs at h2 => rw [map_add, map_add, hdiag i, hdiag j]
        conv_rhs at h2 => rw [map_add, map_add]
        exact add_left_cancel h2
      have h_one := hphase 1 (by simp)
      have h_I := hphase Complex.I (by simp)
      simp only [star_one, one_smul, Complex.star_def, Complex.conj_I, neg_smul] at h_one h_I
      have hlin : (2 : ℂ) • Matrix.single i j (1 : ℂ) =
          (Matrix.single i j 1 + Matrix.single j i 1) +
            Complex.I •
              (-(Complex.I • Matrix.single i j 1) + Complex.I • Matrix.single j i 1) := by
        ext a b
        change (2 : ℂ) * Matrix.single i j (1 : ℂ) a b =
          (Matrix.single i j 1 a b + Matrix.single j i 1 a b) +
            Complex.I * (-(Complex.I * Matrix.single i j 1 a b) +
              Complex.I * Matrix.single j i 1 a b)
        linear_combination (Matrix.single i j (1 : ℂ) a b - Matrix.single j i 1 a b) *
          Complex.I_sq
      have hcomb : L₁ ((2 : ℂ) • Matrix.single i j 1) = L₂ ((2 : ℂ) • Matrix.single i j 1) := by
        rw [hlin, map_add, map_smul, h_one, h_I, ← map_smul, ← map_add]
      have hhalf := congrArg ((2⁻¹ : ℂ) • ·) hcomb
      rwa [← map_smul, ← map_smul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hhalf
  ext A; rw [eq_sum_smul_single A, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, hbasis i j]

/-! #### Kraus-sum rigidity and TFAE for easy matrix isometries under standard Lean axioms -/

private lemma exists_smul_id_of_sum_posSemidef_eq_id {d m : ℕ}
    (Φ : Fin m → Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hpos : ∀ j A, A.PosSemidef → (Φ j A).PosSemidef)
    (hsum : ∀ A, ∑ j, Φ j A = A) :
    ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧ (1 ≤ d → ∑ j, c j = 1) ∧
      ∀ j A, Φ j A = (c j : ℂ) • A := by
  have h_one_sub : ∀ (j : Fin m) {u : Fin d → ℂ}, star u ⬝ᵥ u = 1 →
      Φ j (1 - vecMulVec u (star u)) *ᵥ u = 0 := fun j {u} hu ↦ by
    let Q := 1 - vecMulVec u (star u)
    have hQ : Q.PosSemidef := posSemidef_one_sub_vecMulVec_of_dotProduct_eq_one hu
    have htot : ∑ k : Fin m, (star u ⬝ᵥ (Φ k Q *ᵥ u)) = 0 := by
      rw [← dotProduct_sum, ← sum_mulVec, hsum Q]
      simp [Q, sub_mulVec, one_mulVec, vecMulVec_self_mulVec, hu]
    have hsum_zero : ∑ k : Fin m, (star u ⬝ᵥ (Φ k Q *ᵥ u)).re = 0 := by
      simpa using congrArg Complex.re htot
    have hj_re : (star u ⬝ᵥ (Φ j Q *ᵥ u)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        (Complex.nonneg_iff.mp ((hpos k Q hQ).dotProduct_mulVec_nonneg u)).1).mp
        hsum_zero j (Finset.mem_univ j)
    exact mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero (hpos j Q hQ)
      (Complex.ext hj_re (Complex.nonneg_iff.mp ((hpos j Q hQ).dotProduct_mulVec_nonneg u)).2.symm)
  have h_orth_zero : ∀ (j : Fin m) {u w : Fin d → ℂ}, star u ⬝ᵥ u = 1 → star u ⬝ᵥ w = 0 →
      Φ j (vecMulVec u (star u)) *ᵥ w = 0 := fun j {u w} hu huw ↦ by
    by_cases hw0 : w = 0
    · simp [hw0]
    · let nw : ℝ := Real.sqrt (star w ⬝ᵥ w).re
      have hww_pos : 0 < (star w ⬝ᵥ w).re := by
        have hnn := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)
        refine lt_of_le_of_ne hnn.1 fun h0 ↦
          mt dotProduct_star_self_eq_zero.mp hw0 (Complex.ext h0.symm hnn.2.symm)
      have hnw_pos : 0 < nw := Real.sqrt_pos.mpr hww_pos
      let v : Fin d → ℂ := ((nw : ℂ)⁻¹) • w
      have hv : star v ⬝ᵥ v = 1 := by
        have hww_eq : star w ⬝ᵥ w = ((nw ^ 2 : ℝ) : ℂ) :=
          Complex.ext (by simp [nw, Real.sq_sqrt hww_pos.le])
            ((Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)).2.symm.trans
              (Complex.ofReal_im (nw ^ 2)).symm)
        simp only [v, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hww_eq,
          map_inv₀, Complex.star_def, Complex.conj_ofReal]
        have hne : (nw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw_pos.ne'
        push_cast; field_simp [hne]
      have huv : star v ⬝ᵥ u = 0 := by
        simp [v, star_smul, smul_dotProduct,
          show star w ⬝ᵥ u = 0 by simpa [dotProduct, star_sum, mul_comm] using congrArg star huw]
      have hle_psd : (Φ j (1 - vecMulVec v (star v)) - Φ j (vecMulVec u (star u))).PosSemidef := by
        rw [← map_sub]; exact hpos j _ (posSemidef_one_sub_two_vecMulVec hv hu huv)
      have hq := hle_psd.dotProduct_mulVec_nonneg v
      rw [sub_mulVec, dotProduct_sub, h_one_sub j hv, dotProduct_zero, zero_sub,
        Left.nonneg_neg_iff] at hq
      have hv_res := mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero
        (hpos j _ (posSemidef_vecMulVec_self u))
        (le_antisymm hq ((hpos j _ (posSemidef_vecMulVec_self u)).dotProduct_mulVec_nonneg v))
      rw [show w = (nw : ℂ) • v by
        simp [v, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnw_pos.ne')],
        mulVec_smul, hv_res, smul_zero]
  have h_eig : ∀ (j : Fin m) {u : Fin d → ℂ}, star u ⬝ᵥ u = 1 →
      Φ j (vecMulVec u (star u)) = (star u ⬝ᵥ (Φ j 1 *ᵥ u)) • vecMulVec u (star u) ∧
        Φ j 1 *ᵥ u = (star u ⬝ᵥ (Φ j 1 *ᵥ u)) • u := fun j {u} hu ↦ by
    let P := vecMulVec u (star u)
    have hM_herm : (Φ j P).IsHermitian := (hpos j P (posSemidef_vecMulVec_self u)).isHermitian
    have hPu_orth : ∀ w : Fin d → ℂ, star u ⬝ᵥ w = 0 → star w ⬝ᵥ (Φ j P *ᵥ u) = 0 := fun w huw ↦ by
      rw [← hM_herm.eq, dotProduct_mulVec, ← star_mulVec, h_orth_zero j hu huw, star_zero,
        zero_dotProduct]
    let μ : ℂ := star u ⬝ᵥ (Φ j P *ᵥ u)
    have hPu_eq : Φ j P *ᵥ u = μ • u := by
      let w : Fin d → ℂ := Φ j P *ᵥ u - μ • u
      have huw : star u ⬝ᵥ w = 0 := by simp [w, μ, dotProduct_sub, dotProduct_smul, hu]
      have hwu : star w ⬝ᵥ u = 0 := by
        simpa [dotProduct, star_sum, mul_comm] using congrArg star huw
      have hww : star w ⬝ᵥ w = 0 := by
        calc
          star w ⬝ᵥ w = star w ⬝ᵥ (Φ j P *ᵥ u) - μ * (star w ⬝ᵥ u) := by
            simp [w, dotProduct_sub, dotProduct_smul]
          _ = 0 := by rw [hPu_orth w huw, hwu, mul_zero, sub_zero]
      exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hww)
    have h1u_eq : Φ j 1 *ᵥ u = Φ j P *ᵥ u :=
      sub_eq_zero.mp (by rw [← sub_mulVec, ← map_sub]; exact h_one_sub j hu)
    refine ⟨?_, by rw [h1u_eq, hPu_eq, dotProduct_smul, hu, smul_eq_mul, mul_one]⟩
    have hact : ∀ x : Fin d → ℂ, Φ j P *ᵥ x = (star u ⬝ᵥ (Φ j 1 *ᵥ u)) • (P *ᵥ x) := fun x ↦ by
      let w : Fin d → ℂ := x - (star u ⬝ᵥ x) • u
      have huw : star u ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hu]
      rw [show x = (star u ⬝ᵥ x) • u + w by simp [w], mulVec_add, mulVec_smul,
        h_orth_zero j hu huw, add_zero, hPu_eq, show μ = star u ⬝ᵥ (Φ j 1 *ᵥ u) by rw [h1u_eq],
        mulVec_add, mulVec_smul, show P *ᵥ w = 0 by rw [vecMulVec_self_mulVec, huw, zero_smul],
        add_zero, show P *ᵥ u = u by rw [vecMulVec_self_mulVec, hu, one_smul], smul_comm]
    ext a b; simpa [mulVec_single_one] using congrFun (hact (Pi.single b 1)) a
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun h ↦ by omega, fun _ _ ↦ Matrix.ext fun i ↦ Fin.elim0 i⟩
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let i₀ : Fin d := ⟨0, hd1⟩
    let c : Fin m → ℝ := fun j ↦ (Φ j 1 i₀ i₀).re
    have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦
      (Complex.nonneg_iff.mp ((hpos j 1 PosSemidef.one).diag_nonneg)).1
    have hc_coe : ∀ j, (c j : ℂ) = Φ j 1 i₀ i₀ := fun j ↦
      Complex.ext rfl (Complex.nonneg_iff.mp ((hpos j 1 PosSemidef.one).diag_nonneg)).2
    have hΦ1 : ∀ j (p : Fin d), Φ j 1 *ᵥ Pi.single p 1 = (c j : ℂ) • Pi.single p 1 := by
      intro j p
      have hp_eig := (h_eig j (u := Pi.single p 1) (by simp)).2
      rw [show star (Pi.single p (1 : ℂ)) ⬝ᵥ (Φ j 1 *ᵥ Pi.single p 1) = Φ j 1 p p by simp]
        at hp_eig
      by_cases hp0 : p = i₀
      · subst hp0; rwa [hc_coe]
      · have hi0_eig := (h_eig j (u := Pi.single i₀ 1) (by simp)).2
        rw [show star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (Φ j 1 *ᵥ Pi.single i₀ 1) = (c j : ℂ) by
          rw [hc_coe]; simp] at hi0_eig
        let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        let u : Fin d → ℂ := r • (Pi.single i₀ 1 + Pi.single p 1)
        have hu : star u ⬝ᵥ u = 1 := by
          have hr_self : r * star r = (2⁻¹ : ℂ) := (mul_comm _ _).trans inv_sqrt_two_mul_self
          simp only [u, star_smul, star_add, Pi.star_single, star_one, smul_dotProduct,
            dotProduct_smul, add_dotProduct, dotProduct_add, single_dotProduct,
            Pi.single_eq_same, Pi.single_eq_of_ne hp0, Pi.single_eq_of_ne (Ne.symm hp0),
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          calc r * (star r + star r) = 2 * (r * star r) := by ring
            _ = 1 := by rw [hr_self]; norm_num
        have hu_eig := (h_eig j hu).2
        let μ : ℂ := star u ⬝ᵥ (Φ j 1 *ᵥ u)
        change Φ j 1 *ᵥ u = μ • u at hu_eig
        rw [show Φ j 1 *ᵥ u = r • ((c j : ℂ) • Pi.single i₀ 1 + (Φ j 1 p p) • Pi.single p 1) by
          simp [u, mulVec_smul, mulVec_add, hi0_eig, hp_eig]] at hu_eig
        have hr_ne : r ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        have h_i0 := congrFun hu_eig i₀
        have h_p := congrFun hu_eig p
        simp only [u, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hp0, Pi.single_eq_of_ne (Ne.symm hp0), smul_eq_mul,
          mul_one, mul_zero, add_zero, zero_add] at h_i0 h_p
        have hμ1 : (c j : ℂ) = μ := mul_left_cancel₀ hr_ne (h_i0.trans (mul_comm μ r))
        have hμ2 : Φ j 1 p p = μ := mul_left_cancel₀ hr_ne (h_p.trans (mul_comm μ r))
        rwa [hμ2, ← hμ1] at hp_eig
    have hΦ1_mat : ∀ j, Φ j 1 = (c j : ℂ) • 1 := fun j ↦ by
      ext a b; by_cases hab : a = b <;>
        simpa [mulVec_single_one, Pi.single_apply, Matrix.one_apply, hab, eq_comm] using
          congrFun (hΦ1 j b) a
    have hΦ_all : ∀ j A, Φ j A = (c j : ℂ) • A := fun j ↦ by
      have h_eq : Φ j = (c j : ℂ) • LinearMap.id :=
        linearMap_eq_of_forall_vecMulVec_eq fun u hu ↦ by
          rw [(h_eig j hu).1, hΦ1_mat j, smul_mulVec, one_mulVec, dotProduct_smul, hu,
            smul_eq_mul, mul_one]
          rfl
      exact fun A ↦ congrArg (· A) h_eq
    have hc_sum : ∑ j, c j = 1 := by
      have h1 := congrArg (fun M ↦ (M i₀ i₀).re) (hsum 1)
      simpa [Matrix.sum_apply, hΦ_all] using h1
    exact ⟨c, hc_nonneg, fun _ ↦ hc_sum, hΦ_all⟩

private lemma compression_of_kraus_sum {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ_pos : ∀ A, A.PosSemidef → (φ A).PosSemidef)
    {m : ℕ} {V : Fin m → Matrix (Fin r) (Fin d) ℂ}
    (hV : ∀ A, ∑ j, (V j)ᴴ * φ A * V j = A) :
    ∃ W : Matrix (Fin r) (Fin d) ℂ, ∀ A, Wᴴ * φ A * W = A := by
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨0, fun _ ↦ Matrix.ext fun i ↦ Fin.elim0 i⟩
  · let Φ : Fin m → Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ := fun j ↦
      { toFun := fun A ↦ (V j)ᴴ * φ A * V j
        map_add' := fun A B ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
    obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := exists_smul_id_of_sum_posSemidef_eq_id Φ
      (fun j A hA ↦ (hφ_pos A hA).conjTranspose_mul_mul_same (V j)) hV
    have hsum1 : ∑ j, c j = 1 := hc_sum (Nat.pos_of_ne_zero hd0)
    obtain ⟨j, hj⟩ : ∃ j : Fin m, 0 < c j := by
      by_contra! hall
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ le_antisymm (hall j) (hc_nonneg j)]
    let s : ℂ := ((Real.sqrt (c j) : ℝ) : ℂ)⁻¹
    refine ⟨s • V j, fun A ↦ ?_⟩
    have hs_sq : star s * s = ((c j : ℂ)⁻¹) := by
      simp only [s, map_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hj.le]
    have hΦA : (V j)ᴴ * φ A * V j = (c j : ℂ) • A := hc_eq j A
    calc
      (s • V j)ᴴ * φ A * (s • V j) = (star s * s) • ((V j)ᴴ * φ A * V j) := by
        simp [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = ((c j : ℂ)⁻¹ * (c j : ℂ)) • A := by rw [hs_sq, hΦA, smul_smul]
      _ = A := by rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hj.ne'), one_smul]

private lemma easy_of_single_compression_id {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) {V : Matrix (Fin r) (Fin d) ℂ}
    (hV : ∀ A, Vᴴ * φ A * V = A) :
    ∃ (h : d ≤ r) (U : Matrix.unitaryGroup (Fin r) ℂ)
      (ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r - d)) (Fin (r - d)) ℂ),
        ψ 1 = 1 ∧ (∀ A, ψ Aᴴ = (ψ A)ᴴ) ∧ (∀ A, A.PosSemidef → (ψ A).PosSemidef) ∧
          ∀ A, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ) =
            blockDiagSplit h A (ψ A) := by
  have hVV : Vᴴ * V = 1 := by simpa [hφ.map_one] using hV 1
  let colVec : Fin d → EuclideanSpace ℂ (Fin r) := fun j ↦ WithLp.toLp 2 (Vᵀ j)
  have h_ortho : Orthonormal ℂ colVec := by
    rw [orthonormal_iff_ite]; intro i j
    have hij := congrArg (fun M ↦ M i j) hVV
    rw [← inner_matrix_col_col] at hij; simpa [colVec, Matrix.one_apply] using hij
  have hdr : d ≤ r := by
    simpa [finrank_euclideanSpace] using h_ortho.linearIndependent.fintype_card_le_finrank
  let s : Set (Fin r) := {k : Fin r | (k : ℕ) < d}
  let vExt : Fin r → EuclideanSpace ℂ (Fin r) :=
    fun k ↦ if hk : (k : ℕ) < d then colVec ⟨k.val, hk⟩ else 0
  have hv_ortho : Orthonormal ℂ (s.domRestrict vExt) := by
    let e : s ≃ Fin d :=
      { toFun := fun k ↦ ⟨k.val.val, k.property⟩
        invFun := fun i ↦ ⟨⟨i.val, by omega⟩, i.isLt⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    rw [show s.domRestrict vExt = colVec ∘ e by
      funext k; simp [Set.domRestrict, vExt, show (k.val : ℕ) < d from k.property, e]]
    exact h_ortho.comp e e.injective
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let U : Matrix.unitaryGroup (Fin r) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin r) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin r) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hU_col : ∀ (k : Fin r) (j : Fin d),
      (U : Matrix (Fin r) (Fin r) ℂ) k ⟨j.val, by omega⟩ = V k j := fun k j ↦ by
    have hentry : (U : Matrix (Fin r) (Fin r) ℂ) k ⟨j.val, by omega⟩ =
        (b ⟨j.val, by omega⟩).ofLp k := by
      simp [U, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hentry, hb ⟨j.val, by omega⟩ j.isLt]; simp [vExt, j.isLt, colVec]
  let M : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun A ↦ (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ A * (U : Matrix (Fin r) (Fin r) ℂ)
      map_add' := fun _ _ ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hM_one : M 1 = 1 := by
    change (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ 1 * (U : Matrix (Fin r) (Fin r) ℂ) = 1
    rw [hφ.map_one, Matrix.mul_one]; exact mem_unitaryGroup_iff'.mp U.property
  have hM_star : ∀ A, M Aᴴ = (M A)ᴴ := fun A ↦ by
    change (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * φ Aᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = _
    rw [hφ.map_conjTranspose]; simp [M, Matrix.mul_assoc]
  have hM_pos : ∀ A, A.PosSemidef → (M A).PosSemidef := fun A hA ↦
    ((hφ.posSemidef_iff_of_all A).mp hA).conjTranspose_mul_mul_same (U : Matrix (Fin r) (Fin r) ℂ)
  have hM_tl : ∀ (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d),
      M A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = A i j := fun A i j ↦ by
    rw [show M A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = (Vᴴ * φ A * V) i j by
      simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, conjTranspose_apply, hU_col],
      hV A]
  let ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r - d)) (Fin (r - d)) ℂ :=
    { toFun := fun A ↦ Matrix.of fun p q ↦ M A ⟨d + p.val, by omega⟩ ⟨d + q.val, by omega⟩
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun _ _ ↦ by ext; simp [map_smul] }
  have hψ1 : ψ 1 = 1 := by
    ext p q
    change M 1 ⟨d + p.val, by omega⟩ ⟨d + q.val, by omega⟩ =
      (1 : Matrix (Fin (r - d)) (Fin (r - d)) ℂ) p q
    rw [hM_one]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, show (⟨d + p.val, by omega⟩ : Fin r) ≠ ⟨d + q.val, by omega⟩ from
        fun heq ↦ hpq (Fin.ext (by simpa using congrArg Fin.val heq))]
  let embedVec : (Fin d → ℂ) → (Fin r → ℂ) :=
    fun x k ↦ if hk : (k : ℕ) < d then x ⟨k.val, hk⟩ else 0
  have hM_mulVec_lt : ∀ (A : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ),
      star (embedVec x) ⬝ᵥ (M A *ᵥ embedVec x) = star x ⬝ᵥ (A *ᵥ x) := fun A x ↦ by
    have hsum1 : ∀ k : Fin d, (M A *ᵥ embedVec x) ⟨k.val, by omega⟩ = (A *ᵥ x) k := fun k ↦ by
      change ∑ m : Fin r, M A ⟨k.val, by omega⟩ m * embedVec x m = ∑ j : Fin d, A k j * x j
      rw [← (finSplitEquiv hdr).sum_comp, Fintype.sum_sum_type]
      have hright : ∑ b : Fin (r - d), M A ⟨k.val, by omega⟩ (finSplitEquiv hdr (Sum.inr b)) *
          embedVec x (finSplitEquiv hdr (Sum.inr b)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hnb : ¬ d + (b : ℕ) < d := by omega
          simp [finSplitEquiv, embedVec, hnb]
      rw [hright, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [finSplitEquiv, embedVec, j.isLt, hM_tl]
    change ∑ m : Fin r, star (embedVec x m) * (M A *ᵥ embedVec x) m =
      ∑ k : Fin d, star (x k) * (A *ᵥ x) k
    rw [← (finSplitEquiv hdr).sum_comp, Fintype.sum_sum_type]
    have hright : ∑ b : Fin (r - d), star (embedVec x (finSplitEquiv hdr (Sum.inr b))) *
        (M A *ᵥ embedVec x) (finSplitEquiv hdr (Sum.inr b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        have hnb : ¬ d + (b : ℕ) < d := by omega
        simp [finSplitEquiv, embedVec, hnb]
    rw [hright, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [finSplitEquiv, embedVec, k.isLt, hsum1 k]
  have hoff_bl : ∀ (u : Fin d → ℂ), star u ⬝ᵥ u = 1 →
      ∀ (p : Fin (r - d)) (j : Fin d),
        M (vecMulVec u (star u)) ⟨d + p.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := fun u hu p j ↦ by
    let P := vecMulVec u (star u)
    have h_orth : ∀ w : Fin d → ℂ, star u ⬝ᵥ w = 0 →
        (M P *ᵥ embedVec w) ⟨d + p.val, by omega⟩ = 0 := fun w huw ↦
      congrFun (mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero
        (hM_pos P (posSemidef_vecMulVec_self u))
        (by rw [hM_mulVec_lt, vecMulVec_self_mulVec, huw, zero_smul, dotProduct_zero]))
        ⟨d + p.val, by omega⟩
    have h_u : (M P *ᵥ embedVec u) ⟨d + p.val, by omega⟩ = 0 := by
      have hzero := congrFun (mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero
        (hM_pos (1 - P) (posSemidef_one_sub_vecMulVec_of_dotProduct_eq_one hu))
        (by rw [hM_mulVec_lt, sub_mulVec, one_mulVec, vecMulVec_self_mulVec, hu, one_smul,
          sub_self, dotProduct_zero])) ⟨d + p.val, by omega⟩
      have hnb : ¬ d + (p : ℕ) < d := by omega
      rw [map_sub, sub_mulVec, hM_one, one_mulVec, Pi.sub_apply, Pi.zero_apply,
        show embedVec u ⟨d + p.val, by omega⟩ = 0 by simp [embedVec, hnb],
        zero_sub, neg_eq_zero] at hzero
      exact hzero
    let x : Fin d → ℂ := Pi.single j 1
    let w : Fin d → ℂ := x - (star u ⬝ᵥ x) • u
    have huw : star u ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hu]
    have hact : (M P *ᵥ embedVec x) ⟨d + p.val, by omega⟩ = 0 := by
      rw [show embedVec x = (star u ⬝ᵥ x) • embedVec u + embedVec w by
        ext k; by_cases hk : (k : ℕ) < d <;> simp [embedVec, hk, w],
        mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, h_u, h_orth w huw, smul_zero,
        add_zero]
    have hembs : embedVec x = Pi.single (⟨j.val, by omega⟩ : Fin r) 1 := by
      ext k; by_cases hk : (k : ℕ) < d
      · simp only [embedVec, hk, ↓reduceDIte, x, Pi.single_apply, Fin.ext_iff]
      · have hkj : k ≠ ⟨j.val, by omega⟩ := fun h ↦ hk (h ▸ j.isLt)
        simp [embedVec, hk, Pi.single_eq_of_ne hkj]
    have hentry : (M P *ᵥ embedVec x) ⟨d + p.val, by omega⟩ =
        M P ⟨d + p.val, by omega⟩ ⟨j.val, by omega⟩ := by rw [hembs, mulVec_single_one]; rfl
    exact hentry.symm.trans hact
  let rhs : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun A ↦ blockDiagSplit hdr A (ψ A)
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hM_eq_rhs : M = rhs := linearMap_eq_of_forall_vecMulVec_eq fun u hu ↦ by
    let P := vecMulVec u (star u)
    have hMP_herm : (M P).IsHermitian := by
      rw [IsHermitian, ← hM_star, (isHermitian_vecMulVec_self u).eq]
    ext i j
    simp only [rhs, LinearMap.coe_mk, AddHom.coe_mk, blockDiagSplit_apply]
    by_cases hi : (i : ℕ) < d <;> by_cases hj : (j : ℕ) < d
    · simp only [hi, hj, ↓reduceDIte]; simpa using hM_tl P ⟨i, hi⟩ ⟨j, hj⟩
    · simp only [hi, hj, ↓reduceDIte]
      have hj_eq : (⟨d + ((j : ℕ) - d), by omega⟩ : Fin r) = j := Fin.ext (by simp; omega)
      have hsym : star (M P ⟨d + ((j : ℕ) - d), by omega⟩ ⟨i.val, i.isLt⟩) = 0 := by
        simpa using congrArg star (hoff_bl u hu ⟨(j : ℕ) - d, by omega⟩ ⟨i, hi⟩)
      have hji : M P i j = star (M P ⟨d + ((j : ℕ) - d), by omega⟩ ⟨i.val, i.isLt⟩) := by
        rw [hj_eq, show (⟨i.val, i.isLt⟩ : Fin r) = i from rfl, ← conjTranspose_apply, hMP_herm.eq]
      exact hji.trans hsym
    · simp only [hi, hj, ↓reduceDIte]
      have hi_eq : i = ⟨d + ((i : ℕ) - d), by omega⟩ := Fin.ext (by simp; omega)
      rw [hi_eq]; exact hoff_bl u hu ⟨(i : ℕ) - d, by omega⟩ ⟨j, hj⟩
    · simp only [hi, hj, ↓reduceDIte, ψ, LinearMap.coe_mk, AddHom.coe_mk, of_apply]
      have hi_eq : (⟨d + ((i : ℕ) - d), by omega⟩ : Fin r) = i := Fin.ext (by simp; omega)
      have hj_eq : (⟨d + ((j : ℕ) - d), by omega⟩ : Fin r) = j := Fin.ext (by simp; omega)
      rw [hi_eq, hj_eq]
  exact ⟨hdr, U, ψ, hψ1, fun A ↦ by ext p q; simp [ψ, hM_star A],
    fun A hA ↦ (hM_pos A hA).submatrix (fun p : Fin (r - d) ↦ ⟨d + p.val, by omega⟩),
    fun A ↦ congrArg (· A) hM_eq_rhs⟩

private def compTransposeLinearMap {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun A := φ Aᵀ
  map_add' _ _ := by simp [transpose_add]
  map_smul' _ _ := by simp [transpose_smul]

private lemma isHermitianOrderIso_compTranspose {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) :
    IsHermitianOrderIso (compTransposeLinearMap φ) := by
  refine ⟨by simp [compTransposeLinearMap, hφ.map_one], fun A ↦ ?_, fun A _ ↦ ?_⟩
  · change φ Aᴴᵀ = (φ Aᵀ)ᴴ; rw [show Aᴴᵀ = Aᵀᴴ by ext; rfl, hφ.map_conjTranspose]
  · simp only [compTransposeLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← posSemidef_transpose_iff (M := A), hφ.posSemidef_iff_of_all]

namespace IsHermitianOrderIso

variable {d r : ℕ} {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}

/-- **Characterizations of Easy Matrix Isometries** (`List.TFAE` form): for any unital Hermitian
order isomorphism $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$, Kraus-sum
compression to $\mathrm{id}$ or transposition, single isometric compression, easy unitary
block-diagonalization, and the existence of a normalized matrix-unit vector family in
$\mathbb{C}^r$ are all equivalent. -/
theorem easyMatrixIsometry_tfae (hφ : IsHermitianOrderIso φ) :
    List.TFAE [
      (∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ), ∀ A, ∑ j, (V j)ᴴ * φ A * V j = A) ∨
        (∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ), ∀ A, ∑ j, (V j)ᴴ * φ A * V j = Aᵀ),
      ∃ V : Matrix (Fin r) (Fin d) ℂ, (∀ A, Vᴴ * φ A * V = A) ∨ (∀ A, Vᴴ * φ A * V = Aᵀ),
      IsEasyMatrixIsometry φ,
      ∃ h : Fin d → (Fin r → ℂ), (∀ s, ∑ k, ‖h s k‖ ^ 2 = 1) ∧
        ((∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if j = s then h i else 0) ∨
          (∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if i = s then h j else 0))] := by
  tfae_have 1 → 2 := by
    rintro (⟨m, V, hV⟩ | ⟨m, V, hV⟩)
    · obtain ⟨W, hW⟩ := compression_of_kraus_sum
        (fun A hA ↦ (hφ.posSemidef_iff_of_all A).mp hA) hV
      exact ⟨W, Or.inl hW⟩
    · have hφT := isHermitianOrderIso_compTranspose hφ
      obtain ⟨W, hW⟩ := compression_of_kraus_sum
        (fun A hA ↦ (hφT.posSemidef_iff_of_all A).mp hA)
        (fun A ↦ by simpa [compTransposeLinearMap] using hV Aᵀ)
      exact ⟨W, Or.inr fun A ↦ by simpa [compTransposeLinearMap] using hW Aᵀ⟩
  tfae_have 2 → 3 := by
    rintro ⟨V, hV | hV⟩
    · obtain ⟨h, U, ψ, hψ1, hψstar, hψpos, hU⟩ := easy_of_single_compression_id hφ hV
      exact ⟨h, U, ψ, hψ1, hψstar, hψpos, Or.inl hU⟩
    · obtain ⟨h, U, ψ, hψ1, hψstar, hψpos, hU⟩ := easy_of_single_compression_id
        (isHermitianOrderIso_compTranspose hφ)
        (fun A ↦ by simpa [compTransposeLinearMap] using hV Aᵀ)
      let ψ' : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (r - d)) (Fin (r - d)) ℂ :=
        { toFun := fun A ↦ ψ Aᵀ
          map_add' := fun _ _ ↦ by simp [transpose_add]
          map_smul' := fun _ _ ↦ by simp [transpose_smul] }
      refine ⟨h, U, ψ', by simp [ψ', hψ1], fun A ↦ ?_, fun A hA ↦ hψpos Aᵀ hA.transpose,
        Or.inr fun A ↦ by simpa [compTransposeLinearMap, ψ'] using hU Aᵀ⟩
      change ψ Aᴴᵀ = (ψ Aᵀ)ᴴ; rw [show Aᴴᵀ = Aᵀᴴ by ext; rfl, hψstar]
  tfae_have 3 → 4 := by
    rintro ⟨hdr, U, ψ, -, -, -, hbranch⟩
    let hvec : Fin d → (Fin r → ℂ) := fun s k ↦
      (U : Matrix (Fin r) (Fin r) ℂ) k ⟨s.val, by omega⟩
    have hU_mul : (U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp U.property
    have hU_star_mul : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U.property
    have hnorm : ∀ s : Fin d, ∑ k : Fin r, ‖hvec s k‖ ^ 2 = 1 := fun s ↦ by
      have hentry := congrArg (fun M ↦ (M ⟨s.val, by omega⟩ ⟨s.val, by omega⟩).re) hU_star_mul
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re]
        at hentry
      rw [← hentry, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
    have hmul_bd : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin (r - d)) (Fin (r - d)) ℂ)
        (s : Fin d),
        ((U : Matrix (Fin r) (Fin r) ℂ) * blockDiagSplit hdr X Y) *ᵥ
          Pi.single (⟨s.val, by omega⟩ : Fin r) 1 = ∑ p : Fin d, X p s • hvec p := fun X Y s ↦ by
      ext k; rw [← mulVec_mulVec, mulVec_single_one]
      have hlhs : ((U : Matrix (Fin r) (Fin r) ℂ) *ᵥ
          (blockDiagSplit hdr X Y).col ⟨s.val, by omega⟩) k =
          ∑ m : Fin r, (U : Matrix (Fin r) (Fin r) ℂ) k m *
            blockDiagSplit hdr X Y m ⟨s.val, by omega⟩ := rfl
      rw [hlhs, Finset.sum_apply]
      change ∑ m : Fin r, (U : Matrix (Fin r) (Fin r) ℂ) k m *
        blockDiagSplit hdr X Y m ⟨s.val, by omega⟩ = ∑ p : Fin d, X p s * hvec p k
      rw [← (finSplitEquiv hdr).sum_comp, Fintype.sum_sum_type]
      have hright : ∑ b : Fin (r - d),
          (U : Matrix (Fin r) (Fin r) ℂ) k (finSplitEquiv hdr (Sum.inr b)) *
            blockDiagSplit hdr X Y (finSplitEquiv hdr (Sum.inr b)) ⟨s.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hnb : ¬ d + (b : ℕ) < d := by omega
          simp [finSplitEquiv, blockDiagSplit_apply, s.isLt, hnb]
      rw [hright, add_zero]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [finSplitEquiv, p.isLt, s.isLt, hvec, mul_comm]
    have hconj_mul : ∀ {M N : Matrix (Fin r) (Fin r) ℂ},
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * M * (U : Matrix (Fin r) (Fin r) ℂ) = N →
          M * (U : Matrix (Fin r) (Fin r) ℂ) = (U : Matrix (Fin r) (Fin r) ℂ) * N := fun hMN ↦ by
      rw [← hMN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    have hvec_eq : ∀ s : Fin d, hvec s = (U : Matrix (Fin r) (Fin r) ℂ) *ᵥ
        Pi.single (⟨s.val, by omega⟩ : Fin r) 1 := fun s ↦ by ext k; simp [hvec]
    refine ⟨hvec, hnorm, ?_⟩
    rcases hbranch with hU | hU
    · refine Or.inl fun i j s ↦ ?_
      rw [hvec_eq, mulVec_mulVec, hconj_mul (hU _), hmul_bd]
      by_cases hjs : j = s
      · subst hjs; rw [Finset.sum_eq_single i]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · simp [hjs]
    · refine Or.inr fun i j s ↦ ?_
      rw [hvec_eq, mulVec_mulVec, hconj_mul (hU _), hmul_bd]
      by_cases his : i = s
      · subst his; rw [Finset.sum_eq_single j]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · simp [his]
  tfae_have 4 → 2 := by
    rintro ⟨hvec, hnorm, hact⟩
    have hdiag_act : ∀ i s : Fin d,
        (φ (Matrix.single i i 1)).mulVec (hvec s) = if i = s then hvec i else 0 := fun i s ↦
      hact.elim (fun h1 ↦ h1 i i s) (fun h2 ↦ h2 i i s)
    have hdot : ∀ p q : Fin d, star (hvec p) ⬝ᵥ hvec q = if p = q then 1 else 0 := fun p q ↦ by
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte]
        change ∑ k : Fin r, star (hvec p k) * hvec p k = 1
        rw [show ∑ k : Fin r, star (hvec p k) * hvec p k =
            ∑ k : Fin r, ((‖hvec p k‖ ^ 2 : ℝ) : ℂ) from Finset.sum_congr rfl fun k _ ↦ by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq],
          ← Complex.ofReal_sum, hnorm p, Complex.ofReal_one]
      · simp only [hpq, ↓reduceIte]
        have hherm : (φ (Matrix.single p p 1))ᴴ = φ (Matrix.single p p 1) := by
          rw [← hφ.map_conjTranspose]; congr 1; ext a b; simp [Matrix.single_apply, and_comm]
        calc
          star (hvec p) ⬝ᵥ hvec q =
              star ((φ (Matrix.single p p 1)).mulVec (hvec p)) ⬝ᵥ hvec q := by
            rw [show (φ (Matrix.single p p 1)).mulVec (hvec p) = hvec p by
              simpa using hdiag_act p p]
          _ = star (hvec p) ⬝ᵥ ((φ (Matrix.single p p 1)).mulVec (hvec q)) := by
            rw [star_mulVec, dotProduct_mulVec, hherm]
          _ = 0 := by
            rw [show (φ (Matrix.single p p 1)).mulVec (hvec q) = 0 by
              simpa [hpq] using hdiag_act p q, dotProduct_zero]
    let V : Matrix (Fin r) (Fin d) ℂ := Matrix.of fun k s ↦ hvec s k
    have hentry : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (p q : Fin d),
        (Vᴴ * M * V) p q = star (hvec p) ⬝ᵥ (M.mulVec (hvec q)) := fun M p q ↦ by
      change ∑ m : Fin r, (∑ k : Fin r, star (hvec p k) * M k m) * hvec q m =
        ∑ k : Fin r, star (hvec p k) * ∑ m : Fin r, M k m * hvec q m
      simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]; exact Finset.sum_comm
    let Lcomp : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
      { toFun := fun A ↦ Vᴴ * φ A * V
        map_add' := fun _ _ ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
    refine ⟨V, ?_⟩
    rcases hact with h1 | h2
    · refine Or.inl fun A ↦ ?_
      have hsingle : ∀ i j : Fin d, Lcomp (Matrix.single i j 1) = Matrix.single i j 1 :=
          fun i j ↦ by
        ext p q; change (Vᴴ * φ (Matrix.single i j 1) * V) p q = Matrix.single i j 1 p q
        rw [hentry, h1 i j q]
        by_cases hjq : j = q
        · subst hjq; by_cases hpi : p = i
          · subst hpi; simpa using hdot p p
          · simp [hdot p i, hpi, Ne.symm hpi]
        · simp [hjq]
      change Lcomp A = A
      conv_lhs => rw [eq_sum_smul_single A]
      conv_rhs => rw [eq_sum_smul_single A]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hsingle i j]
    · refine Or.inr fun A ↦ ?_
      have hsingle : ∀ i j : Fin d, Lcomp (Matrix.single i j 1) = (Matrix.single i j 1)ᵀ :=
          fun i j ↦ by
        ext p q; change (Vᴴ * φ (Matrix.single i j 1) * V) p q = (Matrix.single i j 1)ᵀ p q
        rw [hentry, h2 i j q]
        by_cases hiq : i = q
        · subst hiq; by_cases hpj : p = j
          · subst hpj; simpa using hdot p p
          · simp [hdot p j, hpj, Ne.symm hpj]
        · simp [hiq]
      change Lcomp A = Aᵀ
      conv_lhs => rw [eq_sum_smul_single A]
      conv_rhs => rw [eq_sum_smul_single A]
      rw [map_sum, transpose_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, transpose_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, transpose_smul, hsingle i j]
  tfae_have 2 → 1 := by
    rintro ⟨V, hV | hV⟩
    · exact Or.inl ⟨1, fun _ ↦ V, fun A ↦ by simpa using hV A⟩
    · exact Or.inr ⟨1, fun _ ↦ V, fun A ↦ by simpa using hV A⟩
  tfae_finish

/-- `EuclideanSpace` norm (`‖h s‖ = 1`) form of `easyMatrixIsometry_tfae`. -/
theorem easyMatrixIsometry_euclidean_tfae (hφ : IsHermitianOrderIso φ) :
    List.TFAE [
      (∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ), ∀ A, ∑ j, (V j)ᴴ * φ A * V j = A) ∨
        (∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ), ∀ A, ∑ j, (V j)ᴴ * φ A * V j = Aᵀ),
      ∃ V : Matrix (Fin r) (Fin d) ℂ, (∀ A, Vᴴ * φ A * V = A) ∨ (∀ A, Vᴴ * φ A * V = Aᵀ),
      IsEasyMatrixIsometry φ,
      ∃ h : Fin d → EuclideanSpace ℂ (Fin r), (∀ s, ‖h s‖ = 1) ∧
        ((∀ i j s,
            toEuclideanLin (φ (Matrix.single i j 1)) (h s) = if j = s then h i else 0) ∨
          (∀ i j s,
            toEuclideanLin (φ (Matrix.single i j 1)) (h s) = if i = s then h j else 0))] := by
  have ht := hφ.easyMatrixIsometry_tfae
  tfae_have 1 ↔ 3 := ht.out 1 3
  tfae_have 2 ↔ 3 := ht.out 2 3
  tfae_have 3 ↔ 4 := by
    refine (ht.out 3 4).trans ⟨?_, ?_⟩
    · rintro ⟨hvec, hnorm, hact⟩
      let hE : Fin d → EuclideanSpace ℂ (Fin r) := fun s ↦ WithLp.toLp 2 (hvec s)
      have hnormE : ∀ s, ‖hE s‖ = 1 := fun s ↦ by
        have hsq : ‖hE s‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simpa [hE] using hnorm s
        nlinarith [norm_nonneg (hE s)]
      refine ⟨hE, hnormE, ?_⟩
      rcases hact with h1 | h2
      · exact Or.inl fun i j s ↦ by
          ext k; by_cases hjs : j = s <;> simpa [hE, hjs] using congrFun (h1 i j s) k
      · exact Or.inr fun i j s ↦ by
          ext k; by_cases his : i = s <;> simpa [hE, his] using congrFun (h2 i j s) k
    · rintro ⟨hE, hnormE, hact⟩
      let hvec : Fin d → (Fin r → ℂ) := fun s ↦ (hE s).ofLp
      have hnorm : ∀ s, ∑ k, ‖hvec s k‖ ^ 2 = 1 := fun s ↦ by
        rw [← EuclideanSpace.norm_sq_eq, hnormE s]; norm_num
      refine ⟨hvec, hnorm, ?_⟩
      rcases hact with h1 | h2
      · exact Or.inl fun i j s ↦ by
          ext k; by_cases hjs : j = s <;>
            simpa [hvec, hjs] using
              congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v.ofLp k) (h1 i j s)
      · exact Or.inr fun i j s ↦ by
          ext k; by_cases his : i = s <;>
            simpa [hvec, his] using
              congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v.ofLp k) (h2 i j s)
  tfae_finish

/-- Equivalence between `IsEasyMatrixIsometry φ` and Kraus-sum compression to `id` or
transposition. -/
theorem isEasyMatrixIsometry_iff_exists_kraus (hφ : IsHermitianOrderIso φ) :
    IsEasyMatrixIsometry φ ↔
      (∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ), ∀ A, ∑ j, (V j)ᴴ * φ A * V j = A) ∨
        (∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ), ∀ A, ∑ j, (V j)ᴴ * φ A * V j = Aᵀ) :=
  (hφ.easyMatrixIsometry_tfae).out 3 1

/-- Equivalence between `IsEasyMatrixIsometry φ` and single-matrix isometric compression. -/
theorem isEasyMatrixIsometry_iff_exists_compression (hφ : IsHermitianOrderIso φ) :
    IsEasyMatrixIsometry φ ↔
      ∃ V : Matrix (Fin r) (Fin d) ℂ, (∀ A, Vᴴ * φ A * V = A) ∨ (∀ A, Vᴴ * φ A * V = Aᵀ) :=
  (hφ.easyMatrixIsometry_tfae).out 3 2

/-- Equivalence between `IsEasyMatrixIsometry φ` and a normalized matrix-unit vector family. -/
theorem isEasyMatrixIsometry_iff_exists_matrixUnits (hφ : IsHermitianOrderIso φ) :
    IsEasyMatrixIsometry φ ↔
      ∃ h : Fin d → (Fin r → ℂ), (∀ s, ∑ k, ‖h s k‖ ^ 2 = 1) ∧
        ((∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if j = s then h i else 0) ∨
          (∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if i = s then h j else 0)) :=
  (hφ.easyMatrixIsometry_tfae).out 3 4

end IsHermitianOrderIso

end EasyIsometry

/-- The identity map on `Mat_d(ℂ)` is an easy matrix isometry for every `d` (witnessing
non-vacuity of `Matrix.IsEasyMatrixIsometry` and `Matrix.IsHermitianOrderIso` for all `d ≥ 2`). -/
theorem isEasyMatrixIsometry_id (d : ℕ) :
    IsEasyMatrixIsometry
      (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨le_rfl, 1, 0, ?_, ?_, ?_, Or.inl fun A ↦ ?_⟩
  · ext i; exact Fin.elim0 (Nat.sub_self d ▸ i)
  · simp
  · intro _ _; exact Matrix.PosSemidef.zero
  · ext i j
    simp [blockDiagSplit_apply, i.isLt, j.isLt]

/-- The identity map on `Mat_d(ℂ)` is a unital Hermitian order isomorphism for every `d`. -/
theorem isHermitianOrderIso_id (d : ℕ) :
    IsHermitianOrderIso
      (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
  (isEasyMatrixIsometry_id d).isHermitianOrderIso

end Matrix
