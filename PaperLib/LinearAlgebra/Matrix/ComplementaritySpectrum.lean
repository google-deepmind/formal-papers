module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Complementarity Eigenvalues and Nonnegative Matrix Complementarity Spectra

Complementarity eigenpairs, complementarity spectra `Matrix.complSpectrum`, basic invariances
(including reindexing, permutation similarity, and spectral radius reindexing invariance),
principal submatrix lifting, the complete principal-submatrix characterization of the
complementarity spectrum of entrywise nonnegative real square matrices, finiteness, compactness,
spectral maximum, transpose invariance, strict positivity and irreducible extremality results, and
concrete `Fin 2` witnesses.

## Main declarations

* `Matrix.IsComplementarityEigenpair`, `Matrix.isComplementarityEigenpair_def`,
  `Matrix.isComplementarityEigenpair_iff`, `Matrix.isComplementarityEigenpair_iff_forall`,
  `Matrix.complSpectrum`, `Matrix.complSpectrum_def`, `Matrix.mem_complSpectrum_iff`.
* `Matrix.IsComplementarityEigenpair.smul`, `Matrix.complSpectrum_isEmpty`,
  `Matrix.IsComplementarityEigenpair.nonneg_eigenvalue`,
  `Matrix.nonneg_of_mem_complSpectrum_of_nonneg`,
  `Matrix.isComplementarityEigenpair_smul_iff`, `Matrix.complSpectrum_smul_of_pos`,
  `Matrix.complSpectrum_zero`.
* `Matrix.isComplementarityEigenpair_submatrix_iff`,
  `Matrix.IsComplementarityEigenpair.reindex`, `Matrix.complSpectrum_reindex`,
  `Matrix.complSpectrum_conj_permMatrix`, `Matrix.isIrreducible_submatrix_iff`,
  `Matrix.perronRoot_reindex`, `Matrix.perronRoot_singleton`,
  `Matrix.complSpectrum_eq_singleton_of_unique`.
* `Matrix.perronRoot_eq_of_pos_mulVec`, `Matrix.perronRoot_mem_complSpectrum_of_nonneg`,
  `Matrix.perronRoot_mem_complSpectrum_of_isIrreducible`,
  `Matrix.complSpectrum_submatrixClass_subset`,
  `Matrix.perronRoot_submatrixClass_set_mem_complSpectrum_of_nonneg`,
  `Matrix.perronRoot_submatrixClass_mem_complSpectrum_of_nonneg`,
  `Matrix.mem_complSpectrum_iff_exists_finset_submatrix`.
* `Matrix.complSpectrum_subset_image_finset`, `Matrix.complSpectrum_eq_image_finset`,
  `Matrix.complSpectrum_finite_of_nonneg`, `Matrix.complSpectrum_nonempty_of_nonneg`,
  `Matrix.complSpectrum_bddBelow_of_nonneg`, `Matrix.le_perronRoot_of_mem_complSpectrum`,
  `Matrix.complSpectrum_bddAbove_of_nonneg`, `Matrix.sSup_complSpectrum_eq_perronRoot`,
  `Matrix.complSpectrum_isCompact_of_nonneg`, `Matrix.complSpectrum_transpose_of_nonneg`.
* `Matrix.pos_of_mem_complSpectrum_of_pos_diag`, `Matrix.pos_of_mem_complSpectrum_of_pos`,
  `Matrix.complSpectrum_diagonal`, `Matrix.exists_pos_mem_complSpectrum_of_isIrreducible`,
  `Matrix.perronRoot_submatrixClass_lt_of_isIrreducible`,
  `Matrix.eq_perronRoot_of_isComplementarityEigenpair_pos`,
  `Matrix.eq_perronRoot_iff_forall_pos_of_isIrreducible`.
* Concrete `Fin 2` witnesses: `Matrix.complSpectrum_fin_two_of_nonneg`,
  `Matrix.complSpectrum_fin_two_diag_one_two`, `Matrix.complSpectrum_fin_two_swap`,
  `Matrix.complSpectrum_fin_two_upper_nilpotent`, `Matrix.complSpectrum_fin_two_strictly_pos`,
  `Matrix.not_complSpectrum_transpose_eq_of_neg`, `Matrix.neg_mem_complSpectrum_fin_two_neg_id`.

## References

* Diego Bravo, Florencia Cubría, Marcelo Fiori, Vilmar Trevisan, *Characterization of digraphs
  with three complementarity eigenvalues*, arXiv:2112.04097 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Complementarity eigenpairs, spectrum, and basic properties -/

section Basics

variable {ι : Type*} [Fintype ι]

/-- A pair `(r, x)` is a complementarity eigenpair of `A` if `x` is nonzero and entrywise
nonnegative, `r • x ≤ A *ᵥ x` entrywise, and `x ⬝ᵥ (A *ᵥ x - r • x) = 0`. -/
def IsComplementarityEigenpair (A : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) : Prop :=
  x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, r * x i ≤ (A *ᵥ x) i) ∧ x ⬝ᵥ (A *ᵥ x - r • x) = 0

theorem isComplementarityEigenpair_def (A : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) :
    A.IsComplementarityEigenpair r x ↔
      x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, r * x i ≤ (A *ᵥ x) i) ∧
        x ⬝ᵥ (A *ᵥ x - r • x) = 0 := Iff.rfl

@[simp, grind =]
theorem isComplementarityEigenpair_iff (A : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) :
    A.IsComplementarityEigenpair r x ↔
      x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, r * x i ≤ (A *ᵥ x) i) ∧
        x ⬝ᵥ (A *ᵥ x - r • x) = 0 := Iff.rfl

/-- Componentwise characterization of complementarity eigenpairs: orthogonality
`x ⬝ᵥ (A *ᵥ x - r • x) = 0` is equivalent to `x i = 0 ∨ (A *ᵥ x) i = r * x i` for all `i`. -/
theorem isComplementarityEigenpair_iff_forall (A : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) :
    A.IsComplementarityEigenpair r x ↔
      x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, r * x i ≤ (A *ᵥ x) i) ∧
        ∀ i, x i = 0 ∨ (A *ᵥ x) i = r * x i := by
  rw [isComplementarityEigenpair_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hx_nn ↦ and_congr_right fun hle ↦ ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ x i * ((A *ᵥ x) i - r * x i) := fun i _ ↦
    mul_nonneg (hx_nn i) (sub_nonneg.mpr (hle i))
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_eq_zero_iff_of_nonneg hterm, Finset.mem_univ, true_implies, mul_eq_zero,
    sub_eq_zero]

/-- Positive scalar multiples of complementarity eigenvectors remain complementarity eigenvectors
for the same eigenvalue. -/
theorem IsComplementarityEigenpair.smul {A : Matrix ι ι ℝ} {r c : ℝ} {x : ι → ℝ} (hc : 0 < c)
    (hx : A.IsComplementarityEigenpair r x) : A.IsComplementarityEigenpair r (c • x) := by
  rw [isComplementarityEigenpair_def] at hx ⊢
  rcases hx with ⟨hx0, hx_nn, hle, hdot⟩
  refine ⟨fun h ↦ hx0 ((smul_eq_zero.mp h).resolve_left hc.ne'),
    fun i ↦ mul_nonneg hc.le (hx_nn i), fun i ↦ ?_, ?_⟩
  · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle i) hc.le
  · rw [mulVec_smul, smul_comm r c x, ← smul_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hdot, mul_zero, mul_zero]

/-- Every complementarity eigenvalue of an entrywise nonnegative matrix is nonnegative. -/
theorem IsComplementarityEigenpair.nonneg_eigenvalue {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {x : ι → ℝ} (hx : A.IsComplementarityEigenpair r x) :
    0 ≤ r := by
  rw [isComplementarityEigenpair_iff_forall] at hx
  rcases hx with ⟨hx0, hx_nn, _, hcomp⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  have hxi_pos : 0 < x i₀ := lt_of_le_of_ne (hx_nn i₀) (Ne.symm hi₀)
  have heq : (A *ᵥ x) i₀ = r * x i₀ := (hcomp i₀).resolve_left hi₀
  have hAx_nn : 0 ≤ (A *ᵥ x) i₀ := mulVec_nonneg hA hx_nn i₀
  rw [heq] at hAx_nn
  exact nonneg_of_mul_nonneg_left hAx_nn hxi_pos

/-- Positive scalar scaling invariance of complementarity eigenpairs. -/
theorem isComplementarityEigenpair_smul_iff (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ)
    (x : ι → ℝ) :
    (c • A).IsComplementarityEigenpair (c * r) x ↔ A.IsComplementarityEigenpair r x := by
  rw [isComplementarityEigenpair_def, isComplementarityEigenpair_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmulVec : (c • A) *ᵥ x = c • (A *ᵥ x) := by
    ext i
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hmulVec]
  constructor
  · rintro ⟨hle, hdot⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hle i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [mul_assoc] at hi
      exact le_of_mul_le_mul_left hi hc
    · rw [mul_smul, ← smul_sub, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hdot
      exact hdot.resolve_left hc.ne'
  · rintro ⟨hle, hdot⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hle i) hc.le
    · rw [mul_smul, ← smul_sub, dotProduct_smul, smul_eq_mul, hdot, mul_zero]

/-- The complementarity spectrum of a square real matrix `A`: all real scalars admitting a
complementarity eigenvector. -/
def complSpectrum (A : Matrix ι ι ℝ) : Set ℝ :=
  {r : ℝ | ∃ x : ι → ℝ, A.IsComplementarityEigenpair r x}

theorem complSpectrum_def (A : Matrix ι ι ℝ) :
    A.complSpectrum = {r : ℝ | ∃ x : ι → ℝ, A.IsComplementarityEigenpair r x} := rfl

@[simp, grind =]
theorem mem_complSpectrum_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    r ∈ A.complSpectrum ↔ ∃ x : ι → ℝ, A.IsComplementarityEigenpair r x := Iff.rfl

/-- The complementarity spectrum of any matrix on an empty index type is empty. -/
@[simp]
theorem complSpectrum_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) : A.complSpectrum = ∅ := by
  ext r
  simp only [mem_complSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro x hx
  rw [isComplementarityEigenpair_def] at hx
  exact hx.1 (Subsingleton.elim x 0)

/-- Every element of the complementarity spectrum of a nonnegative matrix is nonnegative. -/
theorem nonneg_of_mem_complSpectrum_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : ℝ} (hr : r ∈ A.complSpectrum) : 0 ≤ r := by
  obtain ⟨_, hx⟩ := hr
  exact hx.nonneg_eigenvalue hA

/-- Positive scaling of a matrix scales its complementarity spectrum by the same factor. -/
theorem complSpectrum_smul_of_pos (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    (c • A).complSpectrum = (c * ·) '' A.complSpectrum := by
  ext s
  simp only [mem_complSpectrum_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨s / c, ⟨x, ?_⟩, mul_div_cancel₀ s hc.ne'⟩
    rwa [← isComplementarityEigenpair_smul_iff A hc, mul_div_cancel₀ s hc.ne']
  · rintro ⟨r, ⟨x, hx⟩, rfl⟩
    exact ⟨x, (isComplementarityEigenpair_smul_iff A hc r x).mpr hx⟩

/-- On any nonempty finite index type, the complementarity spectrum of the zero matrix is `{0}`. -/
theorem complSpectrum_zero [Nonempty ι] : (0 : Matrix ι ι ℝ).complSpectrum = {0} := by
  ext r
  rw [mem_complSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx⟩
    rw [isComplementarityEigenpair_iff_forall] at hx
    rcases hx with ⟨hx0, _, _, hcomp⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
    have heq : ((0 : Matrix ι ι ℝ) *ᵥ x) i₀ = r * x i₀ := (hcomp i₀).resolve_left hi₀
    rw [zero_mulVec, Pi.zero_apply] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right hi₀
  · rintro rfl
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun _ ↦ 1, (isComplementarityEigenpair_def _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · exact fun h ↦ one_ne_zero (congrFun h i₀)
    · intro _; exact zero_le_one
    · intro _; simp
    · simp

end Basics

/-! ### 2. Reindexing, permutation similarity, and spectral radius invariance -/

section Invariance

/-- Reindexing equivalence for complementarity eigenpairs along an equivalence of index types. -/
theorem isComplementarityEigenpair_submatrix_iff {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (A : Matrix ι ι ℝ) (r : ℝ) (y : ι' → ℝ) :
    (A.submatrix e e).IsComplementarityEigenpair r y ↔
      A.IsComplementarityEigenpair r (y ∘ e.symm) := by
  rw [isComplementarityEigenpair_def, isComplementarityEigenpair_def]
  have hne : y ≠ 0 ↔ y ∘ e.symm ≠ 0 := by
    refine not_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i' ↦ ?_⟩
    · simp [Function.comp_apply, h]
    · simpa using congrFun h (e i')
  have hnn : (∀ i', 0 ≤ y i') ↔ (∀ i, 0 ≤ (y ∘ e.symm) i) :=
    ⟨fun h i ↦ h (e.symm i), fun h i' ↦ by simpa using h (e i')⟩
  have hmulVec (i' : ι') : ((A.submatrix e e) *ᵥ y) i' = (A *ᵥ (y ∘ e.symm)) (e i') := by
    rw [submatrix_mulVec_equiv]
    rfl
  have hle : (∀ i', r * y i' ≤ ((A.submatrix e e) *ᵥ y) i') ↔
      (∀ i, r * (y ∘ e.symm) i ≤ (A *ᵥ (y ∘ e.symm)) i) := by
    constructor
    · intro h i
      simpa [hmulVec (e.symm i)] using h (e.symm i)
    · intro h i'
      simpa [hmulVec i'] using h (e i')
  have hdot : y ⬝ᵥ ((A.submatrix e e) *ᵥ y - r • y) =
      (y ∘ e.symm) ⬝ᵥ (A *ᵥ (y ∘ e.symm) - r • (y ∘ e.symm)) := by
    rw [dotProduct, dotProduct, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hmulVec]
  rw [hne, hnn, hle, hdot]

/-- Transport of a complementarity eigenpair along a reindexing equivalence. -/
theorem IsComplementarityEigenpair.reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) {A : Matrix ι ι ℝ} {r : ℝ} {x : ι → ℝ}
    (hx : A.IsComplementarityEigenpair r x) :
    (A.submatrix e e).IsComplementarityEigenpair r (x ∘ e) := by
  rw [isComplementarityEigenpair_submatrix_iff]
  simpa [Function.comp_assoc] using hx

/-- The complementarity spectrum is invariant under simultaneous row and column reindexing. -/
theorem complSpectrum_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (A : Matrix ι ι ℝ) : (A.submatrix e e).complSpectrum = A.complSpectrum := by
  ext r
  simp only [mem_complSpectrum_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ e.symm, (isComplementarityEigenpair_submatrix_iff e A r y).mp hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ e, hx.reindex e⟩

private lemma permMatrix_mul_mul_transpose_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (A : Matrix ι ι ℝ) :
    σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = A.submatrix σ σ := by
  rw [Matrix.transpose_permMatrix]
  change σ.toPEquiv.toMatrix * A * (σ⁻¹).toPEquiv.toMatrix = A.submatrix σ σ
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Equiv.Perm.inv_def]

/-- The complementarity spectrum is invariant under permutation similarity `P * A * Pᵀ`. -/
theorem complSpectrum_conj_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (A : Matrix ι ι ℝ) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ).complSpectrum = A.complSpectrum := by
  rw [permMatrix_mul_mul_transpose_permMatrix, complSpectrum_reindex]

private lemma isIrreducible_submatrix_of_isIrreducible {ι ι' : Type*} (e : ι' ≃ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) : (A.submatrix e e).IsIrreducible := by
  refine ⟨fun i j ↦ hA.nonneg (e i) (e j), fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected (e i) (e j)
  have hrec : ∀ {a b : ι} (q : @Quiver.Path ι (toQuiver A) a b),
      ∃ q' : @Quiver.Path ι' (toQuiver (A.submatrix e e)) (e.symm a) (e.symm b),
        @Quiver.Path.length _ (toQuiver (A.submatrix e e)) _ _ q' =
          @Quiver.Path.length _ (toQuiver A) _ _ q := by
    intro a b q
    induction q with
    | nil => exact ⟨@Quiver.Path.nil _ (toQuiver (A.submatrix e e)) _, rfl⟩
    | @cons b c q' edge ih =>
      obtain ⟨q'', hlen⟩ := ih
      refine ⟨@Quiver.Path.cons _ (toQuiver (A.submatrix e e)) _ _ _ q''
        ⟨by simpa [Matrix.submatrix_apply] using edge.down⟩, ?_⟩
      change (@Quiver.Path.length _ (toQuiver (A.submatrix e e)) _ _ q'' + 1) =
        (@Quiver.Path.length _ (toQuiver A) _ _ q' + 1)
      rw [hlen]
  obtain ⟨q, hq⟩ := hrec p
  have h1 : e.symm (e i) = i := e.symm_apply_apply i
  have h2 : e.symm (e j) = j := e.symm_apply_apply j
  have hlen_cast : ∀ {a₁ a₂ b₁ b₂ : ι'} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (q₀ : @Quiver.Path ι' (toQuiver (A.submatrix e e)) a₁ b₁),
      0 < @Quiver.Path.length _ (toQuiver (A.submatrix e e)) _ _ q₀ →
      ∃ q₁ : @Quiver.Path ι' (toQuiver (A.submatrix e e)) a₂ b₂,
        0 < @Quiver.Path.length _ (toQuiver (A.submatrix e e)) _ _ q₁ := by
    rintro _ _ _ _ rfl rfl q₀ hq₀
    exact ⟨q₀, hq₀⟩
  exact hlen_cast h1 h2 q (hq ▸ hp)

/-- Irreducibility is invariant under simultaneous row and column reindexing by an equivalence. -/
theorem isIrreducible_submatrix_iff {ι ι' : Type*} (e : ι' ≃ ι) (A : Matrix ι ι ℝ) :
    (A.submatrix e e).IsIrreducible ↔ A.IsIrreducible := by
  refine ⟨fun h ↦ ?_, isIrreducible_submatrix_of_isIrreducible e⟩
  have hEq : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [← hEq]
  exact isIrreducible_submatrix_of_isIrreducible e.symm h

/-- The real Perron root is invariant under simultaneous row and column reindexing. -/
theorem perronRoot_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (A : Matrix ι ι ℝ) : perronRoot (A.submatrix e e) = perronRoot A := by
  classical
  rw [perronRoot_def, perronRoot_def]
  have hmap : (A.submatrix e e).map Complex.ofReal =
      Matrix.reindexAlgEquiv ℂ ℂ e.symm (A.map Complex.ofReal) := by
    ext i j
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  have hspec : spectrum ℂ ((A.submatrix e e).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) := by
    rw [hmap, AlgEquiv.spectrum_eq]
  simp_rw [spectralRadius_eq_of_unital, hspec]

end Invariance

/-! ### 3. Principal submatrix lifting and full characterization for nonnegative matrices -/

section SubmatrixCharacterization

variable {ι : Type*} [Fintype ι]

/-- **Perron root criterion**: for an entrywise nonnegative matrix on a nonempty finite index type,
the eigenvalue `r` of any strictly positive eigenvector `u` equals `perronRoot A`. -/
theorem perronRoot_eq_of_pos_mulVec [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hAu : A *ᵥ u = r • u) :
    perronRoot A = r := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr_nn : 0 ≤ r := by
    have hnn : 0 ≤ (A *ᵥ u) i₀ := mulVec_nonneg hA (fun j ↦ (hu j).le) i₀
    rw [hAu, Pi.smul_apply, smul_eq_mul] at hnn
    exact nonneg_of_mul_nonneg_left hnn (hu i₀)
  rw [perronRoot_def, spectralRadius_eq_of_mulVec_eq_smul hA hu hAu, ENNReal.toReal_ofReal hr_nn]

/-- On a `1 × 1` index type (`Unique ι`), the Perron root of a nonnegative matrix equals its sole
diagonal entry. -/
theorem perronRoot_singleton [Unique ι] (A : Matrix ι ι ℝ) (hA : 0 ≤ A default default) :
    perronRoot A = A default default := by
  refine perronRoot_eq_of_pos_mulVec (fun i j ↦ ?_) (u := fun _ ↦ 1) (fun _ ↦ one_pos) ?_
  · rw [Unique.eq_default i, Unique.eq_default j]
    exact hA
  · ext i
    rw [Unique.eq_default i]
    simp [mulVec, dotProduct, Finset.univ_unique]

/-- On a `1 × 1` index type (`Unique ι`), the complementarity spectrum of a nonnegative matrix is
the singleton `{perronRoot A}`. -/
theorem complSpectrum_eq_singleton_of_unique [Unique ι] {A : Matrix ι ι ℝ}
    (hA : 0 ≤ A default default) : A.complSpectrum = {perronRoot A} := by
  rw [perronRoot_singleton A hA]
  ext r
  simp_rw [mem_complSpectrum_iff, isComplementarityEigenpair_iff_forall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx0, _, _, hcomp⟩
    have hxd : x default ≠ 0 := fun h ↦ hx0 (funext fun i ↦ by rw [Unique.eq_default i, h]; rfl)
    have heq : (A *ᵥ x) default = r * x default := (hcomp default).resolve_left hxd
    simp only [mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton] at heq
    exact (mul_right_cancel₀ hxd heq).symm
  · rintro rfl
    refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h default), fun _ ↦ zero_le_one,
      fun i ↦ ?_, fun i ↦ Or.inr ?_⟩ <;>
      · rw [Unique.eq_default i]
        simp [mulVec, dotProduct, Finset.univ_unique]

/-- The Perron root of any entrywise nonnegative matrix on a nonempty finite index type belongs to
its complementarity spectrum. -/
theorem perronRoot_mem_complSpectrum_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : perronRoot A ∈ A.complSpectrum := by
  obtain ⟨r, hr, hspec, v, hv_nn, hv0, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : perronRoot A = r := by
    rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  rw [hr_eq]
  refine ⟨v, (isComplementarityEigenpair_def A r v).mpr ⟨hv0, hv_nn, fun i ↦ ?_, ?_⟩⟩
  · rw [hAv, Pi.smul_apply, smul_eq_mul]
  · rw [hAv, sub_self, dotProduct_zero]

/-- The Perron root of any irreducible matrix on a nonempty finite index type belongs to its
complementarity spectrum. -/
theorem perronRoot_mem_complSpectrum_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : perronRoot A ∈ A.complSpectrum :=
  perronRoot_mem_complSpectrum_of_nonneg hA.nonneg

private lemma mulVec_extendZero (A : Matrix ι ι ℝ) (J : Set ι) [Fintype J]
    [DecidablePred (· ∈ J)] (u : J → ℝ) (i : ι) :
    (A *ᵥ fun j ↦ if hj : j ∈ J then u ⟨j, hj⟩ else 0) i = ∑ j : J, A i j.val * u j := by
  rw [mulVec, dotProduct, ← (Equiv.Set.sumCompl J).sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property]
  · exact Finset.sum_eq_zero fun j _ ↦ by
      have hj : j.val ∉ J := j.property
      simp [hj]

omit [Fintype ι] in
private lemma perronRoot_submatrixClass_singleton (A : Matrix ι ι ℝ) (i₀ : ι)
    (hA : 0 ≤ A i₀ i₀) :
    perronRoot (submatrixClass A (({i₀} : Finset ι) : Set ι)) = A i₀ i₀ := by
  have _ : Unique (({i₀} : Finset ι) : Set ι) :=
    ⟨⟨⟨i₀, by simp⟩⟩, fun a ↦ Subtype.ext (by simpa using a.property)⟩
  have hdef : (default : (({i₀} : Finset ι) : Set ι)).val = i₀ :=
    congrArg Subtype.val (Unique.eq_default (⟨i₀, by simp⟩ : (({i₀} : Finset ι) : Set ι))).symm
  rw [perronRoot_singleton _ (by rw [submatrixClass_apply, hdef]; exact hA),
    submatrixClass_apply, hdef]

/-- For an entrywise nonnegative matrix, the complementarity spectrum of any principal submatrix is
contained in the complementarity spectrum of the ambient matrix (via zero-extension). -/
theorem complSpectrum_submatrixClass_subset {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (J : Set ι) [Fintype J] : (submatrixClass A J).complSpectrum ⊆ A.complSpectrum := by
  classical
  rintro r ⟨u, hu⟩
  rw [isComplementarityEigenpair_iff_forall] at hu
  rcases hu with ⟨hu0, hu_nn, hu_le, hu_comp⟩
  let x : ι → ℝ := fun i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else 0
  have hmulVec (i : ι) : (A *ᵥ x) i = ∑ j : J, A i j.val * u j := mulVec_extendZero A J u i
  refine ⟨x, (isComplementarityEigenpair_iff_forall A r x).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨⟨j, hj⟩, hju⟩ := Function.ne_iff.mp hu0
    exact fun h ↦ hju (by simpa [x, hj] using congrFun h j)
  · intro i
    dsimp only [x]
    split_ifs with hi
    · exact hu_nn ⟨i, hi⟩
    · exact le_rfl
  · intro i
    by_cases hi : i ∈ J
    · simp only [x, hi, ↓reduceDIte, hmulVec]
      simpa [mulVec, dotProduct, submatrixClass_apply] using hu_le ⟨i, hi⟩
    · simp only [x, hi, ↓reduceDIte, mul_zero, hmulVec]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j.val) (hu_nn j)
  · intro i
    by_cases hi : i ∈ J
    · simp only [x, hi, ↓reduceDIte, hmulVec]
      simpa [mulVec, dotProduct, submatrixClass_apply] using hu_comp ⟨i, hi⟩
    · left; simp [x, hi]

/-- The Perron root of any nonempty `Set`-indexed principal submatrix of a nonnegative matrix lies
in the complementarity spectrum. -/
theorem perronRoot_submatrixClass_set_mem_complSpectrum_of_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {J : Set ι} [Fintype J] (hJ : J.Nonempty) :
    perronRoot (submatrixClass A J) ∈ A.complSpectrum := by
  have _ : Nonempty J := ⟨⟨hJ.some, hJ.some_mem⟩⟩
  exact complSpectrum_submatrixClass_subset hA J
    (perronRoot_mem_complSpectrum_of_nonneg fun a b ↦ hA a.val b.val)

/-- The Perron root of any nonempty `Finset`-indexed principal submatrix of a nonnegative matrix
lies in the complementarity spectrum. -/
theorem perronRoot_submatrixClass_mem_complSpectrum_of_nonneg {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {S : Finset ι} (hS : S.Nonempty) :
    perronRoot (submatrixClass A (S : Set ι)) ∈ A.complSpectrum :=
  perronRoot_submatrixClass_set_mem_complSpectrum_of_nonneg hA (Finset.coe_nonempty.mpr hS)

private lemma exists_irreducible_finset_of_pos_mulVec {ι' : Type*} [Fintype ι'] [Nonempty ι']
    {B : Matrix ι' ι' ℝ} (hB : ∀ i j, 0 ≤ B i j) {r : ℝ} (hr : 0 < r) {u : ι' → ℝ}
    (hu : ∀ i, 0 < u i) (hBu : B *ᵥ u = r • u) :
    ∃ K : Finset ι', K.Nonempty ∧ (submatrixClass B (K : Set ι')).IsIrreducible ∧
      perronRoot (submatrixClass B (K : Set ι')) = r := by
  classical
  let reach (a : ι') : Finset ι' := Finset.univ.filter fun b ↦ b = a ∨ HasAccess B a b
  have hmem_reach (a b : ι') : b ∈ reach a ↔ b = a ∨ HasAccess B a b := by simp [reach]
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset ι')
    (fun a ↦ (reach a).card) Finset.univ_nonempty
  have hstep : ∀ a : ι', (a = x ∨ Communicates B x a) → ∀ b : ι', 0 < B a b →
      HasAccess B x b ∧ (b = x ∨ HasAccess B b x) := by
    intro a ha b hab
    have hxb : HasAccess B x b := by
      rcases ha with rfl | hcomm
      · exact hasAccess_of_pos hab
      · exact hcomm.1.trans hB (hasAccess_of_pos hab)
    have hsub : reach b ⊆ reach x := fun c hc ↦ (hmem_reach x c).mpr <| by
      rcases (hmem_reach b c).mp hc with rfl | hbc
      · exact Or.inr hxb
      · exact Or.inr (hxb.trans hB hbc)
    have heq : reach b = reach x :=
      Finset.eq_of_subset_of_card_le hsub (hmin b (Finset.mem_univ b))
    have hx_in : x ∈ reach b := by rw [heq]; exact (hmem_reach x x).mpr (Or.inl rfl)
    exact ⟨hxb, ((hmem_reach b x).mp hx_in).imp Eq.symm id⟩
  have hsum_pos : 0 < ∑ b : ι', B x b * u b := by
    have h1 : (B *ᵥ u) x = r * u x := congrFun hBu x
    rw [mulVec, dotProduct] at h1
    rw [h1]
    exact mul_pos hr (hu x)
  obtain ⟨b₀, _, hb₀⟩ := (Finset.sum_pos_iff_of_nonneg fun b _ ↦ mul_nonneg (hB x b) (hu b).le).mp
    hsum_pos
  have hBxb₀ : 0 < B x b₀ := lt_of_le_of_ne (hB x b₀) fun h0 ↦ hb₀.ne' (by rw [← h0, zero_mul])
  have hxx : HasAccess B x x := by
    obtain ⟨hxb₀, hb₀x⟩ := hstep x (Or.inl rfl) b₀ hBxb₀
    rcases hb₀x with rfl | hb₀x'
    · exact hxb₀
    · exact hxb₀.trans hB hb₀x'
  let J : Set ι' := communicatingClass B x
  have hJ : IsCommunicatingClass B J := isCommunicatingClass_communicatingClass hB hxx
  have hxJ : x ∈ J := ⟨hxx, hxx⟩
  let K : Finset ι' := Finset.univ.filter fun a ↦ a ∈ J
  have hK_coe : (K : Set ι') = J := by ext a; simp [K]
  have hK_ne : K.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxJ⟩⟩
  have hK_comm : IsCommunicatingClass B (K : Set ι') := by rwa [hK_coe]
  have hK_irr : (submatrixClass B (K : Set ι')).IsIrreducible :=
    isIrreducible_submatrixClass hB hK_comm
  have _ : Nonempty (K : Set ι') :=
    ⟨⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxJ⟩)⟩⟩
  have hKu : submatrixClass B (K : Set ι') *ᵥ (fun a : (K : Set ι') ↦ u a.val) =
      r • (fun a : (K : Set ι') ↦ u a.val) := by
    ext a
    have haJ : a.val ∈ J := by simpa [K] using a.property
    have hEq : (B *ᵥ u) a.val = r * u a.val := congrFun hBu a.val
    rw [Pi.smul_apply, smul_eq_mul, ← hEq, mulVec, dotProduct, mulVec, dotProduct]
    have hmap : ∑ b : (K : Set ι'), submatrixClass B (K : Set ι') a b * u b.val =
        ∑ b ∈ K, B a.val b * u b := by
      rw [← Finset.sum_coe_sort K]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [submatrixClass_apply]
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ K) fun b _ hbK ↦ ?_
    have hbJ : b ∉ J := fun hmem ↦ hbK (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmem⟩)
    by_cases hBab : B a.val b = 0
    · rw [hBab, zero_mul]
    · exfalso
      have hpos : 0 < B a.val b := lt_of_le_of_ne (hB a.val b) (Ne.symm hBab)
      obtain ⟨hxb, hbx⟩ := hstep a.val (Or.inr haJ) b hpos
      rcases hbx with rfl | hbx'
      · exact hbJ hxJ
      · exact hbJ ⟨hxb, hbx'⟩
  exact ⟨K, hK_ne, hK_irr,
    perronRoot_eq_of_isIrreducible_mulVec hK_irr hr.le (fun a ↦ hu a.val) hKu⟩

/-- **Principal submatrix characterization of the complementarity spectrum**: for an entrywise
nonnegative matrix `A`, a real scalar `r` lies in `A.complSpectrum` if and only if `r` is the
Perron root of some nonempty principal submatrix `submatrixClass A (S : Set ι)` that is either a
singleton (`S.card = 1`) or irreducible. -/
theorem mem_complSpectrum_iff_exists_finset_submatrix {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : ℝ} :
    r ∈ A.complSpectrum ↔
      ∃ S : Finset ι, S.Nonempty ∧
        (S.card = 1 ∨ (submatrixClass A (S : Set ι)).IsIrreducible) ∧
        perronRoot (submatrixClass A (S : Set ι)) = r := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hr_nn : 0 ≤ r := hx.nonneg_eigenvalue hA
    rw [isComplementarityEigenpair_iff_forall] at hx
    rcases hx with ⟨hx0, hx_nn, _, hcomp⟩
    let P : Finset ι := Finset.univ.filter fun i ↦ 0 < x i
    have hP_ne : P.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
        lt_of_le_of_ne (hx_nn i₀) (Ne.symm hi₀)⟩⟩
    let PSet : Set ι := (P : Set ι)
    have _ : Nonempty PSet := ⟨⟨hP_ne.choose, Finset.mem_coe.mpr hP_ne.choose_spec⟩⟩
    let B : Matrix PSet PSet ℝ := submatrixClass A PSet
    have hB_nn : ∀ a b : PSet, 0 ≤ B a b := fun a b ↦ hA a.val b.val
    let u : PSet → ℝ := fun a ↦ x a.val
    have hu_pos : ∀ a : PSet, 0 < u a := fun a ↦ (Finset.mem_filter.mp a.property).2
    have hx_eq : x = fun j ↦ if hj : j ∈ PSet then u ⟨j, hj⟩ else 0 := funext fun j ↦ by
      by_cases hj : j ∈ PSet
      · simp [u, hj]
      · have hj0 : ¬ 0 < x j := by simpa [PSet, P] using hj
        simp [hj, le_antisymm (not_lt.mp hj0) (hx_nn j)]
    have hBu : B *ᵥ u = r • u := funext fun a ↦ by
      have hAx : (A *ᵥ x) a.val = r * x a.val := (hcomp a.val).resolve_left (hu_pos a).ne'
      rw [Pi.smul_apply, smul_eq_mul, show u a = x a.val from rfl, ← hAx]
      conv_rhs => rw [hx_eq]
      rw [mulVec_extendZero A PSet u a.val]
      simp [B, mulVec, dotProduct, submatrixClass_apply]
    rcases eq_or_lt_of_le hr_nn with rfl | hr_pos
    · obtain ⟨i₀, hi₀⟩ := hP_ne
      have hB0 : B ⟨i₀, hi₀⟩ ⟨i₀, hi₀⟩ = 0 := by
        have hsum0 : ∑ b : PSet, B ⟨i₀, hi₀⟩ b * u b = 0 := by
          simpa [mulVec, dotProduct] using congrFun hBu ⟨i₀, hi₀⟩
        have hterm0 : B ⟨i₀, hi₀⟩ ⟨i₀, hi₀⟩ * u ⟨i₀, hi₀⟩ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
            mul_nonneg (hB_nn _ b) (hu_pos b).le).mp hsum0 ⟨i₀, hi₀⟩ (Finset.mem_univ _)
        exact (mul_eq_zero.mp hterm0).resolve_right (hu_pos ⟨i₀, hi₀⟩).ne'
      have hA00 : A i₀ i₀ = 0 := by simpa [B, submatrixClass_apply] using hB0
      refine ⟨{i₀}, Finset.singleton_nonempty i₀, Or.inl (Finset.card_singleton i₀), ?_⟩
      rw [perronRoot_submatrixClass_singleton A i₀ (hA i₀ i₀), hA00]
    · obtain ⟨K, hK_ne, hK_irr, hK_per⟩ :=
        exists_irreducible_finset_of_pos_mulVec hB_nn hr_pos hu_pos hBu
      let S : Finset ι := K.image Subtype.val
      have hS_ne : S.Nonempty := hK_ne.image Subtype.val
      have hmemP : ∀ {a : ι}, a ∈ S → a ∈ PSet := fun {a} haS ↦ by
        obtain ⟨b, _, hab⟩ := Finset.mem_image.mp haS
        exact hab ▸ Finset.mem_coe.mpr b.property
      let e : (S : Set ι) ≃ (K : Set PSet) :=
        { toFun := fun a ↦
            ⟨⟨a.val, hmemP (Finset.mem_coe.mp a.property)⟩, by
              obtain ⟨b, hbK, hab⟩ := Finset.mem_image.mp (Finset.mem_coe.mp a.property)
              have hbeq : (⟨a.val, hmemP (Finset.mem_coe.mp a.property)⟩ : PSet) = b :=
                Subtype.ext hab.symm
              rw [hbeq]
              exact Finset.mem_coe.mpr hbK⟩
          invFun := fun b ↦
            ⟨b.val.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val
              (Finset.mem_coe.mp b.property))⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      have hsub_eq : submatrixClass A (S : Set ι) =
          (submatrixClass B (K : Set PSet)).submatrix e e := by
        ext a b
        simp [submatrixClass_apply, B, e]
      refine ⟨S, hS_ne, Or.inr ?_, ?_⟩
      · rw [hsub_eq, isIrreducible_submatrix_iff]
        exact hK_irr
      · rw [hsub_eq, perronRoot_reindex, hK_per]
  · rintro ⟨S, hS, _, rfl⟩
    exact perronRoot_submatrixClass_mem_complSpectrum_of_nonneg hA hS

end SubmatrixCharacterization

/-! ### 4. Finiteness, compactness, spectral bound, transpose invariance, and irreducibility -/

section StructureAndIrreducibility

variable {ι : Type*} [Fintype ι]

/-- For an entrywise nonnegative matrix `A`, `A.complSpectrum` is contained in the finite image of
`perronRoot (submatrixClass A (S : Set ι))` over nonempty `S : Finset ι`. -/
theorem complSpectrum_subset_image_finset {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.complSpectrum ⊆
      ↑((Finset.univ.filter Finset.Nonempty).image
        fun S : Finset ι ↦ perronRoot (submatrixClass A (S : Set ι))) := by
  classical
  intro r hr
  obtain ⟨S, hS, _, rfl⟩ := (mem_complSpectrum_iff_exists_finset_submatrix hA).mp hr
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, rfl⟩)

/-- For an entrywise nonnegative matrix `A`, `A.complSpectrum` equals the set of Perron roots of
all nonempty principal submatrices of `A`. -/
theorem complSpectrum_eq_image_finset {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.complSpectrum =
      ↑((Finset.univ.filter Finset.Nonempty).image
        fun S : Finset ι ↦ perronRoot (submatrixClass A (S : Set ι))) := by
  classical
  refine Set.Subset.antisymm (complSpectrum_subset_image_finset hA) fun r hr ↦ ?_
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
  exact perronRoot_submatrixClass_mem_complSpectrum_of_nonneg hA (Finset.mem_filter.mp hS).2

/-- The complementarity spectrum of any entrywise nonnegative square matrix is finite. -/
theorem complSpectrum_finite_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.complSpectrum.Finite :=
  (Finset.finite_toSet _).subset (complSpectrum_subset_image_finset hA)

/-- The complementarity spectrum of an entrywise nonnegative matrix on a nonempty finite index type
is nonempty. -/
theorem complSpectrum_nonempty_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : A.complSpectrum.Nonempty :=
  ⟨perronRoot A, perronRoot_mem_complSpectrum_of_nonneg hA⟩

/-- The complementarity spectrum of an entrywise nonnegative matrix is bounded below (by `0`). -/
theorem complSpectrum_bddBelow_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    BddBelow A.complSpectrum :=
  ⟨0, fun _ hr ↦ nonneg_of_mem_complSpectrum_of_nonneg hA hr⟩

/-- Every complementarity eigenvalue of a nonnegative matrix is at most `perronRoot A`. -/
theorem le_perronRoot_of_mem_complSpectrum {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : ℝ} (hr : r ∈ A.complSpectrum) : r ≤ perronRoot A := by
  obtain ⟨S, _, _, rfl⟩ := (mem_complSpectrum_iff_exists_finset_submatrix hA).mp hr
  exact perronRoot_submatrixClass_le hA (S : Set ι)

/-- The complementarity spectrum of an entrywise nonnegative matrix is bounded above (by
`perronRoot A`). -/
theorem complSpectrum_bddAbove_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    BddAbove A.complSpectrum :=
  ⟨perronRoot A, fun _ hr ↦ le_perronRoot_of_mem_complSpectrum hA hr⟩

/-- On a nonempty finite index type, the supremum of the complementarity spectrum of an entrywise
nonnegative matrix equals its Perron root. -/
theorem sSup_complSpectrum_eq_perronRoot [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : sSup A.complSpectrum = perronRoot A :=
  le_antisymm
    (csSup_le (complSpectrum_nonempty_of_nonneg hA)
      fun _ hr ↦ le_perronRoot_of_mem_complSpectrum hA hr)
    (le_csSup (complSpectrum_bddAbove_of_nonneg hA) (perronRoot_mem_complSpectrum_of_nonneg hA))

/-- The complementarity spectrum of any entrywise nonnegative square matrix is compact. -/
theorem complSpectrum_isCompact_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsCompact A.complSpectrum :=
  (complSpectrum_finite_of_nonneg hA).isCompact

private lemma perronRoot_transpose_aux (A : Matrix ι ι ℝ) : perronRoot Aᵀ = perronRoot A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [perronRoot_def, perronRoot_def, hmap, spectralRadius_transpose]

/-- For any entrywise nonnegative matrix `A`, `Aᵀ.complSpectrum = A.complSpectrum`. -/
theorem complSpectrum_transpose_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Aᵀ.complSpectrum = A.complSpectrum := by
  have hAT : ∀ i j, 0 ≤ Aᵀ i j := fun i j ↦ hA j i
  rw [complSpectrum_eq_image_finset hAT, complSpectrum_eq_image_finset hA]
  congr 1
  ext r
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨S, hS, rfl⟩ <;> refine ⟨S, hS, ?_⟩
  · have hsub : submatrixClass Aᵀ (S : Set ι) = (submatrixClass A (S : Set ι))ᵀ := by ext a b; rfl
    rw [hsub, perronRoot_transpose_aux]
  · have hsub : submatrixClass Aᵀ (S : Set ι) = (submatrixClass A (S : Set ι))ᵀ := by ext a b; rfl
    rw [hsub, perronRoot_transpose_aux]

/-- If `A` is entrywise nonnegative with strictly positive diagonal entries, then every element of
`A.complSpectrum` is strictly positive. -/
theorem pos_of_mem_complSpectrum_of_pos_diag {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) {r : ℝ} (hr : r ∈ A.complSpectrum) : 0 < r := by
  obtain ⟨x, hx⟩ := hr
  rw [isComplementarityEigenpair_iff_forall] at hx
  rcases hx with ⟨hx0, hx_nn, _, hcomp⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  have hxi_pos : 0 < x i₀ := lt_of_le_of_ne (hx_nn i₀) (Ne.symm hi₀)
  have heq : (A *ᵥ x) i₀ = r * x i₀ := (hcomp i₀).resolve_left hi₀
  have hlow : A i₀ i₀ * x i₀ ≤ (A *ᵥ x) i₀ := by
    rw [mulVec, dotProduct]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA i₀ j) (hx_nn j)) (Finset.mem_univ i₀)
  rw [heq] at hlow
  exact lt_of_lt_of_le (hdiag i₀) (le_of_mul_le_mul_right hlow hxi_pos)

/-- If every entry of `A` is strictly positive, then every element of `A.complSpectrum` is
strictly positive. -/
theorem pos_of_mem_complSpectrum_of_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : r ∈ A.complSpectrum) : 0 < r :=
  pos_of_mem_complSpectrum_of_pos_diag (fun i j ↦ (hA i j).le) (fun i ↦ hA i i) hr

/-- For any vector `d : ι → ℝ`, the complementarity spectrum of the diagonal matrix `diagonal d`
is `Set.range d`. -/
theorem complSpectrum_diagonal [DecidableEq ι] (d : ι → ℝ) :
    (diagonal d).complSpectrum = Set.range d := by
  ext r
  rw [mem_complSpectrum_iff, Set.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    rw [isComplementarityEigenpair_iff_forall] at hx
    rcases hx with ⟨hx0, _, _, hcomp⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
    have heq : ((diagonal d) *ᵥ x) i₀ = r * x i₀ := (hcomp i₀).resolve_left hi₀
    rw [mulVec_diagonal] at heq
    exact ⟨i₀, mul_right_cancel₀ hi₀ heq⟩
  · rintro ⟨i₀, rfl⟩
    refine ⟨Pi.single i₀ (1 : ℝ), (isComplementarityEigenpair_def _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro h
      simpa using congrFun h i₀
    · intro j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · intro j
      rw [mulVec_diagonal]
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · rw [dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = i₀
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]

/-- Every irreducible matrix on a nonempty finite index type admits a strictly positive element
(namely `perronRoot A`) in its complementarity spectrum. -/
theorem exists_pos_mem_complSpectrum_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : ∃ r ∈ A.complSpectrum, 0 < r :=
  ⟨perronRoot A, perronRoot_mem_complSpectrum_of_isIrreducible hA,
    perronRoot_pos_of_isIrreducible hA⟩

/-- For an irreducible matrix `A` on a nonempty finite index type, every proper principal
submatrix `submatrixClass A (S : Set ι)` (`S ≠ Finset.univ`) has strictly smaller Perron root
than `perronRoot A`. -/
theorem perronRoot_submatrixClass_lt_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {S : Finset ι} (hS : S ≠ Finset.univ) :
    perronRoot (submatrixClass A (S : Set ι)) < perronRoot A := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have _ : IsEmpty (({} : Finset ι) : Set ι) := by
      rw [Finset.coe_empty]
      exact Set.isEmpty_coe_sort.mpr rfl
    have h0 : perronRoot (submatrixClass A (({} : Finset ι) : Set ι)) = 0 := by
      rw [perronRoot_def, spectralRadius_of_subsingleton]
      simp
    rw [h0]
    exact perronRoot_pos_of_isIrreducible hA
  · refine lt_of_le_of_ne (perronRoot_submatrixClass_le hA.nonneg (S : Set ι)) fun heq ↦ ?_
    let SSet : Set ι := (S : Set ι)
    have _ : Nonempty SSet := ⟨⟨hSne.choose, Finset.mem_coe.mpr hSne.choose_spec⟩⟩
    obtain ⟨r, hr_nn, hspec, u, hu_nn, hu0, hBu⟩ :=
      exists_mulVec_eq_smul_of_nonneg (A := submatrixClass A SSet)
        fun a b ↦ hA.nonneg a.val b.val
    have hr_eq : r = perronRoot A := by
      rw [← heq, perronRoot_def, hspec, ENNReal.toReal_ofReal hr_nn]
    subst hr_eq
    let y : ι → ℝ := fun i ↦ if hi : i ∈ SSet then u ⟨i, hi⟩ else 0
    have hy_nn : 0 ≤ y := fun i ↦ by
      dsimp only [y]
      split_ifs with hi
      · exact hu_nn ⟨i, hi⟩
      · exact le_rfl
    have hy0 : y ≠ 0 := by
      obtain ⟨⟨j, hj⟩, hju⟩ := Function.ne_iff.mp hu0
      exact fun h ↦ hju (by simpa [y, hj] using congrFun h j)
    have hmulVec (i : ι) : (A *ᵥ y) i = ∑ j : SSet, A i j.val * u j :=
      mulVec_extendZero A SSet u i
    have hAy_ge : perronRoot A • y ≤ A *ᵥ y := fun i ↦ by
      by_cases hi : i ∈ SSet
      · simp only [Pi.smul_apply, smul_eq_mul, y, hi, ↓reduceDIte, hmulVec]
        have hEq : (submatrixClass A SSet *ᵥ u) ⟨i, hi⟩ = perronRoot A * u ⟨i, hi⟩ :=
          congrFun hBu ⟨i, hi⟩
        simpa [mulVec, dotProduct, submatrixClass_apply] using hEq.ge
      · simp only [Pi.smul_apply, smul_eq_mul, y, hi, ↓reduceDIte, mul_zero, hmulVec]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i j.val) (hu_nn j)
    obtain ⟨s, hs, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
    have hs_eq : perronRoot A = s := perronRoot_eq_of_isIrreducible_mulVec hA hs.le hv hAv
    rw [← hs_eq] at hAv
    have hAy_eq : A *ᵥ y = perronRoot A • y := hA.mulVec_eq_smul_of_smul_le_mulVec hv hAv hAy_ge
    have hy_pos : ∀ i, 0 < y i := hA.pos_of_mulVec_eq_smul hy_nn hy0 hAy_eq
    have hex_not : ∃ i₀ : ι, i₀ ∉ S := by
      by_contra h
      push Not at h
      exact hS (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨i₀, hi₀⟩ := hex_not
    have hi₀' : i₀ ∉ SSet := by simpa [SSet] using hi₀
    have hyi₀ := hy_pos i₀
    simp [y, hi₀'] at hyi₀

/-- For an irreducible matrix on a nonempty finite index type, any strictly positive complementarity
eigenvector has complementarity eigenvalue equal to `perronRoot A`. -/
theorem eq_perronRoot_of_isComplementarityEigenpair_pos [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {r : ℝ} {x : ι → ℝ} (hx : A.IsComplementarityEigenpair r x)
    (hpos : ∀ i, 0 < x i) : r = perronRoot A := by
  have hr_nn : 0 ≤ r := hx.nonneg_eigenvalue hA.nonneg
  rw [isComplementarityEigenpair_iff_forall] at hx
  have hAx : A *ᵥ x = r • x := funext fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (hx.2.2.2 i).resolve_left (hpos i).ne'
  exact (perronRoot_eq_of_isIrreducible_mulVec hA hr_nn hpos hAx).symm

/-- For an irreducible matrix on a nonempty finite index type and any complementarity eigenpair
`(r, x)` of `A`, `r = perronRoot A` holds if and only if `x` is entrywise strictly positive. -/
theorem eq_perronRoot_iff_forall_pos_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {r : ℝ} {x : ι → ℝ} (hx : A.IsComplementarityEigenpair r x) :
    r = perronRoot A ↔ ∀ i, 0 < x i := by
  refine ⟨fun heq ↦ ?_, eq_perronRoot_of_isComplementarityEigenpair_pos hA hx⟩
  subst heq
  rw [isComplementarityEigenpair_def] at hx
  rcases hx with ⟨hx0, hx_nn, hle, _⟩
  obtain ⟨s, hs, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
  have hs_eq : perronRoot A = s := perronRoot_eq_of_isIrreducible_mulVec hA hs.le hv hAv
  rw [← hs_eq] at hAv
  have hsmul : perronRoot A • x ≤ A *ᵥ x := fun i ↦ hle i
  have hAx : A *ᵥ x = perronRoot A • x := hA.mulVec_eq_smul_of_smul_le_mulVec hv hAv hsmul
  exact hA.pos_of_mulVec_eq_smul hx_nn hx0 hAx

end StructureAndIrreducibility

/-! ### 5. Concrete `Fin 2` witnesses -/

section Witnesses

private theorem fin_two_nonempty_finset_cases (T : Finset (Fin 2)) (hT : T.Nonempty) :
    T = {0} ∨ T = {1} ∨ T = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
  · right; right; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · exfalso
    obtain ⟨i, hi⟩ := hT
    fin_cases i
    · exact h0 hi
    · exact h1 hi

/-- Exact complementarity spectrum of any entrywise nonnegative `2 × 2` real matrix:
`A.complSpectrum = {A 0 0, A 1 1, perronRoot A}`. -/
theorem complSpectrum_fin_two_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : A.complSpectrum = {A 0 0, A 1 1, perronRoot A} := by
  rw [complSpectrum_eq_image_finset hA]
  have hsub0 : perronRoot (submatrixClass A (({0} : Finset (Fin 2)) : Set (Fin 2))) = A 0 0 :=
    perronRoot_submatrixClass_singleton A 0 (hA 0 0)
  have hsub1 : perronRoot (submatrixClass A (({1} : Finset (Fin 2)) : Set (Fin 2))) = A 1 1 :=
    perronRoot_submatrixClass_singleton A 1 (hA 1 1)
  have hsubU : perronRoot (submatrixClass A ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))) =
      perronRoot A := by
    let e : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ≃ Fin 2 :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, by simp⟩
        left_inv := fun a ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    have hmat : submatrixClass A ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) =
        A.submatrix e e := rfl
    rw [hmat, perronRoot_reindex]
  ext r
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rcases fin_two_nonempty_finset_cases T hT with rfl | rfl | rfl
    · exact Or.inl hsub0
    · exact Or.inr (Or.inl hsub1)
    · exact Or.inr (Or.inr hsubU)
  · rintro (rfl | rfl | rfl)
    · exact ⟨{0}, Finset.singleton_nonempty 0, hsub0⟩
    · exact ⟨{1}, Finset.singleton_nonempty 1, hsub1⟩
    · exact ⟨Finset.univ, Finset.univ_nonempty, hsubU⟩

/-- Concrete diagonal `2 × 2` witness: `diag(1, 2)` has complementarity spectrum `{1, 2}`. -/
theorem complSpectrum_fin_two_diag_one_two :
    (diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)).complSpectrum = {1, 2} := by
  rw [complSpectrum_diagonal]
  ext r
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- Concrete irreducible periodic witness: the `2 × 2` swap matrix `[[0, 1], [1, 0]]` is
irreducible with Perron root `1` and complementarity spectrum `{0, 1}`. -/
theorem complSpectrum_fin_two_swap :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
    S.IsIrreducible ∧ perronRoot S = 1 ∧ S.complSpectrum = {0, 1} := by
  intro S
  have hnn : ∀ i j : Fin 2, 0 ≤ S i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [S]
  have hirr : S.IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by omega, by norm_num [S, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, le_rfl, by norm_num [S]⟩
    · exact ⟨1, le_rfl, by norm_num [S]⟩
    · exact ⟨2, by omega, by norm_num [S, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hρ : perronRoot S = 1 := by
    refine perronRoot_eq_of_pos_mulVec hnn (u := fun _ ↦ 1) (fun _ ↦ one_pos) ?_
    ext i
    fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_two]
  have hspec : S.complSpectrum = {0, 1} := by
    rw [complSpectrum_fin_two_of_nonneg hnn, hρ]
    have h00 : S 0 0 = 0 := by simp [S]
    have h11 : S 1 1 = 0 := by simp [S]
    rw [h00, h11]
    ext r
    simp [or_comm]
  exact ⟨hirr, hρ, hspec⟩

/-- Concrete nilpotent witness: the upper-triangular nilpotent matrix `[[0, 1], [0, 0]]` has
Perron root `0` and complementarity spectrum `{0}`. -/
theorem complSpectrum_fin_two_upper_nilpotent :
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i.val + 1 = j.val then 1 else 0
    perronRoot N = 0 ∧ N.complSpectrum = {0} := by
  intro N
  have hnn : ∀ i j : Fin 2, 0 ≤ N i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [N]
  have hsq : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply]
  have hρ : perronRoot N = 0 := by
    refine le_antisymm ?_ (perronRoot_nonneg N)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (N ^ 2) i j < ε ^ 2 := fun i ↦ by
      rw [hsq]
      simp [pow_pos hε 2]
    have hlt := perronRoot_lt_of_pow_rowSum_lt hnn (by omega : 0 < 2) hrow
    exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg N) hε.le (by omega)).mp hlt)
  have hspec : N.complSpectrum = {0} := by
    rw [complSpectrum_fin_two_of_nonneg hnn, hρ]
    have h00 : N 0 0 = 0 := by simp [N]
    have h11 : N 1 1 = 0 := by simp [N]
    rw [h00, h11]
    ext r
    simp
  exact ⟨hρ, hspec⟩

/-- Concrete strictly positive witness: `[[2, 1], [1, 2]]` is entrywise strictly positive (hence
irreducible) with Perron root `3` and complementarity spectrum `{2, 3}`, showing `2` lies in its
complementarity spectrum and `complSpectrum` is not a singleton. -/
theorem complSpectrum_fin_two_strictly_pos :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1
    (∀ i j, 0 < P i j) ∧ P.IsIrreducible ∧ perronRoot P = 3 ∧
      P.complSpectrum = {2, 3} ∧ (2 : ℝ) ∈ P.complSpectrum ∧ P.complSpectrum ≠ {perronRoot P} := by
  intro P
  have hpos : ∀ i j : Fin 2, 0 < P i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [P]
  have hnn : ∀ i j : Fin 2, 0 ≤ P i j := fun i j ↦ (hpos i j).le
  have hirr : P.IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hnn]
    exact fun i j ↦ ⟨1, le_rfl, by simpa using hpos i j⟩
  have hρ : perronRoot P = 3 := by
    refine perronRoot_eq_of_pos_mulVec hnn (u := fun _ ↦ 1) (fun _ ↦ one_pos) ?_
    ext i
    fin_cases i <;> norm_num [P, mulVec, dotProduct, Fin.sum_univ_two]
  have hspec : P.complSpectrum = {2, 3} := by
    rw [complSpectrum_fin_two_of_nonneg hnn, hρ]
    have h00 : P 0 0 = 2 := by simp [P]
    have h11 : P 1 1 = 2 := by simp [P]
    rw [h00, h11]
    ext r
    simp [or_comm]
  have h2mem : (2 : ℝ) ∈ P.complSpectrum := by rw [hspec]; simp
  have hne : P.complSpectrum ≠ {perronRoot P} := by
    rw [hspec, hρ]
    intro heq
    have : (2 : ℝ) ∈ ({3} : Set ℝ) := heq ▸ Set.mem_insert 2 {3}
    norm_num at this
  exact ⟨hpos, hirr, hρ, hspec, h2mem, hne⟩

/-- Negative sharpness witness for transpose invariance: nonnegativity cannot be omitted in
`complSpectrum_transpose_of_nonneg`, as `M = [[0, -1], [0, 1]]` satisfies `1 ∉ M.complSpectrum`
while `1 ∈ Mᵀ.complSpectrum`. -/
theorem not_complSpectrum_transpose_eq_of_neg :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 1 then 1 else 0
    (1 : ℝ) ∉ M.complSpectrum ∧ (1 : ℝ) ∈ Mᵀ.complSpectrum ∧
      Mᵀ.complSpectrum ≠ M.complSpectrum := by
  intro M
  have hnot : (1 : ℝ) ∉ M.complSpectrum := by
    rintro ⟨x, hx⟩
    rw [isComplementarityEigenpair_def] at hx
    rcases hx with ⟨hx0, hx_nn, hle, _⟩
    have h0 := hle 0
    have h0_eval : (M *ᵥ x) 0 = -x 1 := by simp [M, mulVec, dotProduct]
    rw [one_mul, h0_eval] at h0
    have hx1_zero : x 1 = 0 := by linarith [hx_nn 0, hx_nn 1]
    have hx0_pos : 0 < x 0 := by
      have hx0_ne : x 0 ≠ 0 := fun h ↦ hx0 (funext fun i ↦ by fin_cases i <;> simp [h, hx1_zero])
      exact lt_of_le_of_ne (hx_nn 0) (Ne.symm hx0_ne)
    linarith [hx_nn 0, hx1_zero]
  have hmem : (1 : ℝ) ∈ Mᵀ.complSpectrum := by
    refine ⟨fun i : Fin 2 ↦ if i = 1 then 1 else 0,
      (isComplementarityEigenpair_def _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro h
      have := congrFun h 1
      simp at this
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [M, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [M, mulVec, dotProduct, Function.swap]
  have hne : Mᵀ.complSpectrum ≠ M.complSpectrum := fun h ↦ hnot (h ▸ hmem)
  exact ⟨hnot, hmem, hne⟩

/-- Negative sharpness witness for eigenvalue nonnegativity: nonnegativity cannot be omitted in
`nonneg_of_mem_complSpectrum_of_nonneg`, as `-1` lies in the complementarity spectrum of
`-I_2 = [[-1, 0], [0, -1]]`. -/
theorem neg_mem_complSpectrum_fin_two_neg_id :
    (-1 : ℝ) ∈ (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).complSpectrum := by
  refine ⟨fun i : Fin 2 ↦ if i = 0 then 1 else 0,
    (isComplementarityEigenpair_def _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h
    have := congrFun h 0
    simp at this
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct]

end Witnesses

end Matrix
