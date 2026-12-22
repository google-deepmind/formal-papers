/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Simultaneous Diagonalization of Square Matrices by Similarity

This module develops simultaneous similarity diagonalization for indexed families of square
matrices `M : ι → Matrix n n R` over commutative rings and fields (following Horn and Johnson,
*Matrix Analysis*, 2nd ed., Theorems 1.3.12 and 1.3.21):

1. **Definition and permanence over commutative rings**:
   `PaperLib.Matrix.IsSimultaneouslyDiagonalizable`, defined by the existence of a single matrix
   unit `P : (Matrix n n R)ˣ` and eigenvalues `d : ι → n → R` with
   `P⁻¹ * M j * P = Matrix.diagonal (d j)` for all `j : ι`; determinantal intertwining equivalence
   `M j * P = P * Matrix.diagonal (d j)` with `IsUnit P.det`; individual diagonalizability and
   pairwise commutativity; permanence under diagonal families, unit conjugation, reindexing of the
   family and of matrix indices, subsingleton index types, and entrywise ring homomorphisms.
2. **Simultaneous eigenbasis and Horn–Johnson theorem over arbitrary fields**: equivalence of
   `IsSimultaneouslyDiagonalizable M` with existence of a common eigenbasis of `n → K`, and the
   Horn–Johnson characterization showing that a family of square matrices over any field `K` is
   simultaneously diagonalizable by similarity if and only if each matrix is diagonalizable and the
   family commutes pairwise.
3. **Concrete witnesses**: a commuting pair of non-diagonal `2 × 2` matrices over `ℚ` that is
   simultaneously diagonalizable, and a commuting family of complex symmetric nilpotent `2 × 2`
   matrices showing that commutativity alone does not imply simultaneous diagonalizability.

## Main declarations

- `PaperLib.Matrix.IsSimultaneouslyDiagonalizable`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_def`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_iff`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_iff_exists_isUnit_det`: simultaneous similarity
  diagonalizability and determinantal intertwining characterization.
- `PaperLib.Matrix.IsSimultaneouslyDiagonalizable.isDiagonalizable`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizable.commute`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_diagonal`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_of_forall_isDiag`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizable.conj`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_conj_iff`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizable.comp`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_of_subsingleton`,
  `PaperLib.Matrix.IsSimultaneouslyDiagonalizable.map`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_submatrix_equiv_iff`: algebraic permanence
  properties.
- `PaperLib.Matrix.isSimultaneouslyDiagonalizable_iff_exists_basis`,
  `PaperLib.Matrix.isSimultaneouslyDiagonalizable_iff_forall_isDiagonalizable_and_commute`:
  simultaneous eigenbasis equivalence and Horn–Johnson simultaneous diagonalization theorem over
  arbitrary fields.
- `PaperLib.Matrix.isSimultaneouslyDiagonalizable_commuting_fin_two_rat`,
  `PaperLib.Matrix.not_isSimultaneouslyDiagonalizable_nilpotent_symm_fin_two_complex`: positive and
  sharpness witnesses over `ℚ` and `ℂ`.

## References

* Miguel D. Bustamante, Pauline Mellon, M. Victoria Velasco, *Determining when an algebra is an
  evolution algebra*, arXiv:2102.04493 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Simultaneous similarity diagonalizability over commutative rings -/

section CommRing

variable {ι n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- An indexed family `M : ι → Matrix n n R` of square matrices over a commutative ring `R` is
simultaneously diagonalizable by similarity if there exist a single matrix unit
`P : (Matrix n n R)ˣ` and eigenvalues `d : ι → n → R` such that
`P⁻¹ * M j * P = Matrix.diagonal (d j)` for every `j : ι`. -/
def IsSimultaneouslyDiagonalizable (M : ι → Matrix n n R) : Prop :=
  ∃ (P : (Matrix n n R)ˣ) (d : ι → n → R),
    ∀ j, (↑P⁻¹ : Matrix n n R) * M j * (P : Matrix n n R) = Matrix.diagonal (d j)

/-- Definitional unfolding of `PaperLib.Matrix.IsSimultaneouslyDiagonalizable`. -/
theorem isSimultaneouslyDiagonalizable_def (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizable M =
      (∃ (P : (Matrix n n R)ˣ) (d : ι → n → R),
        ∀ j, (↑P⁻¹ : Matrix n n R) * M j * (P : Matrix n n R) = Matrix.diagonal (d j)) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsSimultaneouslyDiagonalizable` by simultaneous similarity
to diagonal matrices. -/
@[grind =]
theorem isSimultaneouslyDiagonalizable_iff (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizable M ↔
      ∃ (P : (Matrix n n R)ˣ) (d : ι → n → R),
        ∀ j, (↑P⁻¹ : Matrix n n R) * M j * (P : Matrix n n R) = Matrix.diagonal (d j) := by
  rfl

/-- Over a commutative ring `R`, a family `M : ι → Matrix n n R` is simultaneously diagonalizable
by similarity if and only if there exist `P : Matrix n n R` with `IsUnit P.det` and
`d : ι → n → R` satisfying `M j * P = P * Matrix.diagonal (d j)` for all `j : ι`. -/
theorem isSimultaneouslyDiagonalizable_iff_exists_isUnit_det (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizable M ↔
      ∃ (P : Matrix n n R) (d : ι → n → R),
        IsUnit P.det ∧ ∀ j, M j * P = P * Matrix.diagonal (d j) := by
  rw [isSimultaneouslyDiagonalizable_iff]
  constructor
  · rintro ⟨P, d, hP⟩
    refine ⟨(P : Matrix n n R), d, (isUnit_iff_isUnit_det _).mp P.isUnit, fun j ↦ ?_⟩
    calc
      M j * (P : Matrix n n R) =
          (P : Matrix n n R) * ((↑P⁻¹ : Matrix n n R) * M j * (P : Matrix n n R)) := by
        simp [Matrix.mul_assoc]
      _ = (P : Matrix n n R) * Matrix.diagonal (d j) := by rw [hP j]
  · rintro ⟨P, d, hdet, hMP⟩
    obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det P).mpr hdet
    refine ⟨u, d, fun j ↦ ?_⟩
    calc
      (↑u⁻¹ : Matrix n n R) * M j * (u : Matrix n n R) =
          (↑u⁻¹ : Matrix n n R) * (M j * (u : Matrix n n R)) := by rw [Matrix.mul_assoc]
      _ = (↑u⁻¹ : Matrix n n R) * ((u : Matrix n n R) * Matrix.diagonal (d j)) := by rw [hMP j]
      _ = Matrix.diagonal (d j) := by simp [← Matrix.mul_assoc]

/-- Every member of a simultaneously diagonalizable family is individually diagonalizable. -/
theorem IsSimultaneouslyDiagonalizable.isDiagonalizable {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizable M) (j : ι) :
    IsDiagonalizable (M j) := by
  obtain ⟨P, d, hP⟩ := hM
  exact (isDiagonalizable_iff (M j)).mpr ⟨P, d j, hP j⟩

/-- Matrices in a simultaneously diagonalizable family over a commutative ring commute pairwise. -/
theorem IsSimultaneouslyDiagonalizable.commute {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizable M) (i j : ι) :
    M i * M j = M j * M i := by
  obtain ⟨P, d, hP⟩ := hM
  have hrec : ∀ k, M k =
      (P : Matrix n n R) * Matrix.diagonal (d k) * (↑P⁻¹ : Matrix n n R) := by
    intro k
    calc
      M k = (P : Matrix n n R) * ((↑P⁻¹ : Matrix n n R) * M k * (P : Matrix n n R)) *
          (↑P⁻¹ : Matrix n n R) := by simp [Matrix.mul_assoc]
      _ = (P : Matrix n n R) * Matrix.diagonal (d k) * (↑P⁻¹ : Matrix n n R) := by rw [hP k]
  rw [hrec i, hrec j]
  have hdiag_comm : Matrix.diagonal (d i) * Matrix.diagonal (d j) =
      Matrix.diagonal (d j) * Matrix.diagonal (d i) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    exact mul_comm (d i k) (d j k)
  calc
    (P : Matrix n n R) * Matrix.diagonal (d i) * (↑P⁻¹ : Matrix n n R) *
        ((P : Matrix n n R) * Matrix.diagonal (d j) * (↑P⁻¹ : Matrix n n R)) =
      (P : Matrix n n R) * (Matrix.diagonal (d i) *
        (((↑P⁻¹ : Matrix n n R) * (P : Matrix n n R)) * Matrix.diagonal (d j))) *
        (↑P⁻¹ : Matrix n n R) := by simp only [Matrix.mul_assoc]
    _ = (P : Matrix n n R) * (Matrix.diagonal (d i) * Matrix.diagonal (d j)) *
        (↑P⁻¹ : Matrix n n R) := by simp
    _ = (P : Matrix n n R) * (Matrix.diagonal (d j) * Matrix.diagonal (d i)) *
        (↑P⁻¹ : Matrix n n R) := by rw [hdiag_comm]
    _ = (P : Matrix n n R) * (Matrix.diagonal (d j) *
        (((↑P⁻¹ : Matrix n n R) * (P : Matrix n n R)) * Matrix.diagonal (d i))) *
        (↑P⁻¹ : Matrix n n R) := by simp
    _ = (P : Matrix n n R) * Matrix.diagonal (d j) * (↑P⁻¹ : Matrix n n R) *
        ((P : Matrix n n R) * Matrix.diagonal (d i) * (↑P⁻¹ : Matrix n n R)) := by
      simp only [Matrix.mul_assoc]

/-- Every family of diagonal matrices is simultaneously diagonalizable. -/
theorem isSimultaneouslyDiagonalizable_diagonal (d : ι → n → R) :
    IsSimultaneouslyDiagonalizable (fun j ↦ Matrix.diagonal (d j)) :=
  ⟨1, d, fun _ ↦ by simp⟩

/-- Every family of matrices satisfying `IsDiag` is simultaneously diagonalizable. -/
theorem isSimultaneouslyDiagonalizable_of_forall_isDiag {M : ι → Matrix n n R}
    (h : ∀ j, (M j).IsDiag) :
    IsSimultaneouslyDiagonalizable M := by
  refine ⟨1, fun j ↦ (M j).diag, fun j ↦ ?_⟩
  simpa using (h j).diagonal_diag.symm

/-- Conjugating every member of a simultaneously diagonalizable family by the same matrix unit
`Q : (Matrix n n R)ˣ` preserves simultaneous diagonalizability. -/
theorem IsSimultaneouslyDiagonalizable.conj {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizable M) (Q : (Matrix n n R)ˣ) :
    IsSimultaneouslyDiagonalizable
      (fun j ↦ (↑Q⁻¹ : Matrix n n R) * M j * (Q : Matrix n n R)) := by
  obtain ⟨P, d, hP⟩ := hM
  refine ⟨Q⁻¹ * P, d, fun j ↦ ?_⟩
  have hinv : (↑(Q⁻¹ * P)⁻¹ : Matrix n n R) = (↑P⁻¹ : Matrix n n R) * (Q : Matrix n n R) := by
    apply Units.inv_eq_of_mul_eq_one_right
    simp [Matrix.mul_assoc]
  rw [hinv, Units.val_mul]
  calc
    (↑P⁻¹ : Matrix n n R) * (Q : Matrix n n R) *
        ((↑Q⁻¹ : Matrix n n R) * M j * (Q : Matrix n n R)) *
        ((↑Q⁻¹ : Matrix n n R) * (P : Matrix n n R)) =
      (↑P⁻¹ : Matrix n n R) * ((Q : Matrix n n R) * (↑Q⁻¹ : Matrix n n R)) * M j *
        ((Q : Matrix n n R) * (↑Q⁻¹ : Matrix n n R)) * (P : Matrix n n R) := by
      simp only [Matrix.mul_assoc]
    _ = (↑P⁻¹ : Matrix n n R) * M j * (P : Matrix n n R) := by simp
    _ = Matrix.diagonal (d j) := hP j

/-- Simultaneous conjugation by a matrix unit `Q : (Matrix n n R)ˣ` preserves and reflects
simultaneous diagonalizability. -/
theorem isSimultaneouslyDiagonalizable_conj_iff (M : ι → Matrix n n R) (Q : (Matrix n n R)ˣ) :
    IsSimultaneouslyDiagonalizable
        (fun j ↦ (↑Q⁻¹ : Matrix n n R) * M j * (Q : Matrix n n R)) ↔
      IsSimultaneouslyDiagonalizable M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj Q⟩
  have h' := h.conj Q⁻¹
  simpa [Matrix.mul_assoc] using h'

/-- Reindexing a simultaneously diagonalizable family along any map `f : κ → ι` preserves
simultaneous diagonalizability. -/
theorem IsSimultaneouslyDiagonalizable.comp {κ : Type*} {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizable M) (f : κ → ι) :
    IsSimultaneouslyDiagonalizable (M ∘ f) := by
  obtain ⟨P, d, hP⟩ := hM
  exact ⟨P, d ∘ f, fun k ↦ hP (f k)⟩

/-- Over any commutative ring `R`, every family of square matrices indexed by a subsingleton type
`n` is simultaneously diagonalizable. -/
theorem isSimultaneouslyDiagonalizable_of_subsingleton [Subsingleton n] (M : ι → Matrix n n R) :
    IsSimultaneouslyDiagonalizable M :=
  isSimultaneouslyDiagonalizable_of_forall_isDiag fun j ↦ Matrix.isDiag_of_subsingleton (M j)

/-- Applying a ring homomorphism `f : R →+* S` entrywise preserves simultaneous diagonalizability.
-/
theorem IsSimultaneouslyDiagonalizable.map {S : Type*} [CommRing S] {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizable M) (f : R →+* S) :
    IsSimultaneouslyDiagonalizable (fun j ↦ (M j).map f) := by
  obtain ⟨P, d, hP⟩ := hM
  let φ : Matrix n n R →+* Matrix n n S := f.mapMatrix
  let P' : (Matrix n n S)ˣ := Units.map φ.toMonoidHom P
  refine ⟨P', fun j i ↦ f (d j i), fun j ↦ ?_⟩
  have hmul : (↑P'⁻¹ : Matrix n n S) * (M j).map f * (P' : Matrix n n S) =
      φ ((↑P⁻¹ : Matrix n n R) * M j * (P : Matrix n n R)) := by
    change φ (↑P⁻¹ : Matrix n n R) * φ (M j) * φ (P : Matrix n n R) = _
    rw [map_mul, map_mul]
  rw [hmul, hP j]
  ext a b
  rcases eq_or_ne a b with rfl | hab <;> simp [φ, *]

end CommRing

section SubmatrixEquiv

variable {ι m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

private lemma isSimultaneouslyDiagonalizable_submatrix_equiv {M : ι → Matrix n n R}
    (hM : IsSimultaneouslyDiagonalizable M) (e : m ≃ n) :
    IsSimultaneouslyDiagonalizable (fun j ↦ (M j).submatrix e e) := by
  obtain ⟨P, d, hP⟩ := hM
  let φ : Matrix n n R ≃+* Matrix m m R := (reindexAlgEquiv R R e.symm).toRingEquiv
  let P' : (Matrix m m R)ˣ := Units.map φ.toMonoidHom P
  refine ⟨P', fun j ↦ d j ∘ e, fun j ↦ ?_⟩
  have hmul : (↑P'⁻¹ : Matrix m m R) * (M j).submatrix e e * (P' : Matrix m m R) =
      φ ((↑P⁻¹ : Matrix n n R) * M j * (P : Matrix n n R)) := by
    change φ (↑P⁻¹ : Matrix n n R) * (M j).submatrix e e * φ (P : Matrix n n R) = _
    rw [map_mul, map_mul]
    rfl
  rw [hmul, hP j]
  ext a b
  simp [φ, reindex_apply, submatrix_apply, diagonal_apply, e.injective.eq_iff]

/-- Simultaneously reindexing rows and columns of a family along an equivalence `e : m ≃ n`
preserves and reflects simultaneous diagonalizability. -/
theorem isSimultaneouslyDiagonalizable_submatrix_equiv_iff (M : ι → Matrix n n R) (e : m ≃ n) :
    IsSimultaneouslyDiagonalizable (fun j ↦ (M j).submatrix e e) ↔
      IsSimultaneouslyDiagonalizable M := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSimultaneouslyDiagonalizable_submatrix_equiv h e⟩
  simpa using isSimultaneouslyDiagonalizable_submatrix_equiv h e.symm

end SubmatrixEquiv

/-! ### Simultaneous eigenbases and Horn–Johnson theorem over fields -/

section Field

private lemma mem_invariant_of_sum_eigenvectors_mem {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {T : Module.End K V} {W : Submodule K V}
    (hW : ∀ w ∈ W, T w ∈ W) (s : Finset K) {v : K → V} :
    (∀ μ ∈ s, v μ ∈ T.eigenspace μ) → (∑ μ ∈ s, v μ) ∈ W → ∀ μ ∈ s, v μ ∈ W := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    intro _ _ μ hμ
    exact absurd hμ (Finset.notMem_empty μ)
  | insert a s has ih =>
    intro hv hsum
    rw [Finset.sum_insert has] at hsum
    have hTw : T (v a + ∑ μ ∈ s, v μ) - a • (v a + ∑ μ ∈ s, v μ) ∈ W :=
      W.sub_mem (hW _ hsum) (W.smul_mem a hsum)
    have hva : T (v a) = a • v a :=
      Module.End.mem_eigenspace_iff.mp (hv a (Finset.mem_insert_self a s))
    have hred : T (v a + ∑ μ ∈ s, v μ) - a • (v a + ∑ μ ∈ s, v μ) =
        ∑ μ ∈ s, (μ - a) • v μ := by
      rw [map_add, map_sum, hva, smul_add, Finset.smul_sum, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hvμ : T (v μ) = μ • v μ :=
        Module.End.mem_eigenspace_iff.mp (hv μ (Finset.mem_insert_of_mem hμ))
      rw [hvμ, sub_smul]
    rw [hred] at hTw
    have hv' : ∀ μ ∈ s, (μ - a) • v μ ∈ T.eigenspace μ := fun μ hμ ↦
      (T.eigenspace μ).smul_mem (μ - a) (hv μ (Finset.mem_insert_of_mem hμ))
    have hmem_s : ∀ μ ∈ s, v μ ∈ W := by
      intro μ hμ
      have hscaled : (μ - a) • v μ ∈ W := ih hv' hTw μ hμ
      have hne : μ - a ≠ 0 := sub_ne_zero.mpr (fun h ↦ has (h ▸ hμ))
      have hinv := W.smul_mem (μ - a)⁻¹ hscaled
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμs
    · have hsum_s : (∑ ν ∈ s, v ν) ∈ W := W.sum_mem hmem_s
      have hdiff := W.sub_mem hsum hsum_s
      rwa [add_sub_cancel_right] at hdiff
    · exact hmem_s μ hμs

private lemma iSup_eigenspace_restrict_eq_top {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {T : Module.End K V} {W : Submodule K V}
    (hW : ∀ w ∈ W, T w ∈ W) (hT : (⨆ μ : K, T.eigenspace μ) = ⊤) :
    (⨆ μ : K, Module.End.eigenspace (T.restrict hW) μ) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro w _
  have hw_mem : (w : V) ∈ ⨆ μ : K, T.eigenspace μ := by
    rw [hT]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp _ _).mp hw_mem
  have hsum : (∑ μ ∈ f.support, (f μ : V)) = (w : V) := by
    simpa [DFinsupp.sumAddHom_apply, DFinsupp.sum] using hf
  have hmem : ∀ μ ∈ f.support, (f μ : V) ∈ W :=
    mem_invariant_of_sum_eigenvectors_mem hW f.support
      (fun μ _ ↦ (f μ).property) (hsum ▸ w.property)
  have hw_eq : w = ∑ μ ∈ f.support.attach, (⟨(f μ.val : V), hmem μ.val μ.property⟩ : W) := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Finset.sum_attach f.support (fun μ ↦ (f μ : V))]
    exact hsum.symm
  rw [hw_eq]
  refine Submodule.sum_mem _ fun μ _ ↦ ?_
  refine Submodule.mem_iSup_of_mem μ.val ?_
  rw [Module.End.mem_eigenspace_iff]
  apply Subtype.ext
  have heig : T (f μ.val : V) = μ.val • (f μ.val : V) :=
    Module.End.mem_eigenspace_iff.mp (f μ.val).property
  simpa using heig

private lemma iSup_iInf_eigenspace_eq_top.{u, v, w} {ι : Type u} {K : Type v} [Field K] :
    ∀ (d : ℕ) {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = d →
      ∀ (T : ι → Module.End K V),
        (∀ j, (⨆ μ : K, (T j).eigenspace μ) = ⊤) →
        (∀ i j, T i * T j = T j * T i) →
        (⨆ (lam : ι → K), ⨅ j : ι, (T j).eigenspace (lam j)) = ⊤ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd T hdiag hcomm
    by_cases hscal : ∀ j : ι, ∃ c : K, T j = c • (1 : Module.End K V)
    · choose lam hlam using hscal
      rw [eq_top_iff]
      intro v _
      refine Submodule.mem_iSup_of_mem lam ?_
      rw [Submodule.mem_iInf]
      intro j
      rw [Module.End.mem_eigenspace_iff, hlam j]
      simp
    · push Not at hscal
      obtain ⟨j₀, hj₀⟩ := hscal
      rw [eq_top_iff, ← hdiag j₀]
      refine iSup_le fun μ ↦ ?_
      let W : Submodule K V := (T j₀).eigenspace μ
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        apply hj₀ μ
        ext v
        have hv : v ∈ W := htop ▸ Submodule.mem_top
        exact Module.End.mem_eigenspace_iff.mp hv
      have hfin_lt : Module.finrank K W < d := by
        rw [← hd]
        exact Submodule.finrank_lt hW_ne_top
      have hinv : ∀ j : ι, ∀ w ∈ W, T j w ∈ W := by
        intro j w hw
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        calc
          T j₀ (T j w) = (T j₀ * T j) w := rfl
          _ = (T j * T j₀) w := by rw [hcomm j₀ j]
          _ = T j (T j₀ w) := rfl
          _ = T j (μ • w) := by rw [hw]
          _ = μ • T j w := map_smul (T j) μ w
      let T' : ι → Module.End K W := fun j ↦ (T j).restrict (hinv j)
      have hdiag' : ∀ j, (⨆ ν : K, (T' j).eigenspace ν) = ⊤ := fun j ↦
        iSup_eigenspace_restrict_eq_top (hinv j) (hdiag j)
      have hcomm' : ∀ i j, T' i * T' j = T' j * T' i := by
        intro i j
        ext w
        change T i (T j (w : V)) = T j (T i (w : V))
        exact congrArg (fun f : Module.End K V ↦ f (w : V)) (hcomm i j)
      have hW_top := ih (Module.finrank K W) hfin_lt rfl T' hdiag' hcomm'
      intro w hw
      have hw' : (⟨w, hw⟩ : W) ∈ ⨆ (lam : ι → K), ⨅ j : ι, (T' j).eigenspace (lam j) := by
        rw [hW_top]
        exact Submodule.mem_top
      have hmap : w ∈ Submodule.map W.subtype
          (⨆ (lam : ι → K), ⨅ j : ι, (T' j).eigenspace (lam j)) :=
        ⟨⟨w, hw⟩, hw', rfl⟩
      rw [Submodule.map_iSup] at hmap
      have hle : (⨆ (lam : ι → K), Submodule.map W.subtype (⨅ j : ι, (T' j).eigenspace (lam j))) ≤
          ⨆ (lam : ι → K), ⨅ j : ι, (T j).eigenspace (lam j) := by
        refine iSup_mono fun lam ↦ ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_iInf] at hx
        rw [Submodule.mem_iInf]
        intro j
        have hxj := Module.End.mem_eigenspace_iff.mp (hx j)
        rw [Module.End.mem_eigenspace_iff]
        exact congrArg Subtype.val hxj
      exact hle hmap

variable {ι n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Over a field `K`, a family `M : ι → Matrix n n K` is simultaneously diagonalizable by
similarity if and only if `n → K` admits a single `K`-basis `b` consisting of simultaneous
eigenvectors for every `M j`. -/
theorem isSimultaneouslyDiagonalizable_iff_exists_basis (M : ι → Matrix n n K) :
    IsSimultaneouslyDiagonalizable M ↔
      ∃ (b : Module.Basis n K (n → K)) (d : ι → n → K),
        ∀ j i, M j *ᵥ b i = d j i • b i := by
  let e₀ : Module.Basis n K (n → K) := Pi.basisFun K n
  constructor
  · rintro ⟨P, d, hP⟩
    have hMP : ∀ j, M j * (P : Matrix n n K) = (P : Matrix n n K) * Matrix.diagonal (d j) := by
      intro j
      calc
        M j * (P : Matrix n n K) =
            (P : Matrix n n K) * ((↑P⁻¹ : Matrix n n K) * M j * (P : Matrix n n K)) := by
          simp [Matrix.mul_assoc]
        _ = (P : Matrix n n K) * Matrix.diagonal (d j) := by rw [hP j]
    let φ : (n → K) ≃ₗ[K] (n → K) :=
      LinearEquiv.ofLinearMap (P : Matrix n n K).mulVecLin (↑P⁻¹ : Matrix n n K).mulVecLin
        (by rw [← mulVecLin_mul, Units.mul_inv, mulVecLin_one])
        (by rw [← mulVecLin_mul, Units.inv_mul, mulVecLin_one])
    refine ⟨e₀.map φ, d, fun j i ↦ ?_⟩
    have hbi : (e₀.map φ) i = (P : Matrix n n K) *ᵥ Pi.single i 1 := by
      simp [φ, e₀]
    have hdiag : Matrix.diagonal (d j) *ᵥ (Pi.single i 1 : n → K) = d j i • Pi.single i 1 := by
      ext r
      rcases eq_or_ne r i with rfl | hri <;> simp [mulVec_diagonal, *]
    rw [hbi, mulVec_mulVec, hMP j, ← mulVec_mulVec, hdiag, mulVec_smul]
  · rintro ⟨b, d, hb⟩
    let Q : Matrix n n K := e₀.toMatrix b
    let Qinv : Matrix n n K := b.toMatrix e₀
    let P : (Matrix n n K)ˣ :=
      ⟨Q, Qinv, e₀.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e₀⟩
    refine ⟨P, d, fun j ↦ ?_⟩
    have hcol : ∀ i : n, Q *ᵥ Pi.single i 1 = b i := by
      intro i
      ext r
      rw [mulVec_single_one]
      simp [Q, e₀, Module.Basis.toMatrix_apply]
    have hMQ : M j * Q = Q * Matrix.diagonal (d j) := by
      ext r i
      have hi := congrFun (hb j i) r
      rw [← hcol i, mulVec_mulVec] at hi
      have h1 : ((M j * Q) *ᵥ Pi.single i 1) r = (M j * Q) r i := by
        rw [mulVec_single_one]
        rfl
      have h2 : (d j i • (Q *ᵥ Pi.single i 1)) r = (Q * Matrix.diagonal (d j)) r i := by
        rw [hcol i]
        simp [Q, e₀, Module.Basis.toMatrix_apply, mul_diagonal, mul_comm]
      exact h1.symm.trans (hi.trans h2)
    calc
      (↑P⁻¹ : Matrix n n K) * M j * (P : Matrix n n K) = Qinv * (M j * Q) := by
        simp [P, Matrix.mul_assoc]
      _ = (Qinv * Q) * Matrix.diagonal (d j) := by rw [hMQ, Matrix.mul_assoc]
      _ = Matrix.diagonal (d j) := by rw [b.toMatrix_mul_toMatrix_flip e₀, one_mul]

/-- **Horn–Johnson Simultaneous Diagonalization Theorem**: over any field `K`, an arbitrary family
`M : ι → Matrix n n K` of square matrices is simultaneously diagonalizable by similarity if and
only if every `M j` is diagonalizable and the matrices `M i` and `M j` commute pairwise. -/
theorem isSimultaneouslyDiagonalizable_iff_forall_isDiagonalizable_and_commute
    (M : ι → Matrix n n K) :
    IsSimultaneouslyDiagonalizable M ↔
      (∀ j, IsDiagonalizable (M j)) ∧ ∀ i j, M i * M j = M j * M i := by
  constructor
  · intro hM
    exact ⟨hM.isDiagonalizable, hM.commute⟩
  · rintro ⟨hdiag, hcomm⟩
    classical
    have hdiag_sup : ∀ j, (⨆ μ : K, Module.End.eigenspace (M j).mulVecLin μ) = ⊤ := fun j ↦
      (isDiagonalizable_iff_iSup_eigenspace_eq_top (M j)).mp (hdiag j)
    have hcomm_lin : ∀ i j,
        (M i).mulVecLin * (M j).mulVecLin = (M j).mulVecLin * (M i).mulVecLin :=
      fun i j ↦ by
        change (M i).mulVecLin ∘ₗ (M j).mulVecLin = (M j).mulVecLin ∘ₗ (M i).mulVecLin
        rw [← mulVecLin_mul, ← mulVecLin_mul, hcomm i j]
    have hsup : (⨆ (lam : ι → K), ⨅ j : ι, Module.End.eigenspace (M j).mulVecLin (lam j)) = ⊤ :=
      iSup_iInf_eigenspace_eq_top (Module.finrank K (n → K)) rfl
        (fun j ↦ (M j).mulVecLin) hdiag_sup hcomm_lin
    rw [isSimultaneouslyDiagonalizable_iff_exists_basis]
    let s : Set (n → K) :=
      ⋃ (lam : ι → K), ((⨅ j : ι, Module.End.eigenspace (M j).mulVecLin (lam j) :
        Submodule K (n → K)) : Set (n → K))
    have hspan_s : Submodule.span K s = ⊤ := by
      rw [Submodule.span_iUnion]
      simp only [Submodule.span_eq]
      exact hsup
    obtain ⟨t, hts, ht_card, ht_span, ht_li⟩ := Submodule.exists_finset_span_eq_linearIndepOn K s
    rw [hspan_s] at ht_card ht_span
    have hcard_n : Fintype.card t = Fintype.card n := by
      rw [Fintype.card_coe, ht_card, finrank_top, Module.finrank_pi]
    let e : n ≃ t := (Fintype.equivOfCardEq hcard_n).symm
    have hli_v : LinearIndependent K (fun i : n ↦ (e i : n → K)) := by
      have hli_coe : LinearIndependent K ((↑) : t → n → K) := by
        simpa [LinearIndepOn] using ht_li
      exact hli_coe.comp e e.injective
    have hspan_v : ⊤ ≤ Submodule.span K (Set.range fun i : n ↦ (e i : n → K)) := by
      have hrange : (Set.range fun i : n ↦ (e i : n → K)) = (t : Set (n → K)) := by
        ext x
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      rw [hrange, ht_span]
    let b : Module.Basis n K (n → K) := Module.Basis.mk hli_v hspan_v
    have hmem : ∀ i : n, ∃ lam : ι → K, ∀ j : ι, M j *ᵥ b i = lam j • b i := by
      intro i
      have hi : (e i : n → K) ∈ s := hts (e i).property
      obtain ⟨lam, hlam⟩ := Set.mem_iUnion.mp hi
      refine ⟨lam, fun j ↦ ?_⟩
      have hmemj : (e i : n → K) ∈ Module.End.eigenspace (M j).mulVecLin (lam j) :=
        (Submodule.mem_iInf _).mp hlam j
      simpa [b, Module.End.mem_eigenspace_iff] using hmemj
    choose Λ hΛ using hmem
    exact ⟨b, fun j i ↦ Λ i j, fun j i ↦ hΛ i j⟩

end Field

/-! ### Concrete witnesses -/

section Witnesses

/-- Positive witness: the commuting pair of non-diagonal `2 × 2` matrices `![![1, 1], ![1, 1]]` and
`![![2, 1], ![1, 2]]` over `ℚ` is simultaneously diagonalizable by similarity. -/
theorem isSimultaneouslyDiagonalizable_commuting_fin_two_rat :
    IsSimultaneouslyDiagonalizable
      (fun j : Fin 2 ↦
        if j = 0 then Matrix.of ![![(1 : ℚ), 1], ![1, 1]]
        else Matrix.of ![![(2 : ℚ), 1], ![1, 2]]) := by
  rw [isSimultaneouslyDiagonalizable_iff_exists_isUnit_det]
  refine ⟨Matrix.of ![![(1 : ℚ), 1], ![1, -1]],
    fun j ↦ if j = 0 then ![(2 : ℚ), 0] else ![(3 : ℚ), 1], ?_, ?_⟩
  · refine IsUnit.mk0 _ ?_
    rw [det_fin_two]
    norm_num
  · intro j
    fin_cases j <;>
    · ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal]
      fin_cases a <;> fin_cases b <;> norm_num

/-- Sharpness witness: a commuting family of complex symmetric nilpotent `2 × 2` matrices need not
be simultaneously diagonalizable when its members fail to be individually diagonalizable. -/
theorem not_isSimultaneouslyDiagonalizable_nilpotent_symm_fin_two_complex :
    let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![2 * Complex.I, 2], ![2, -2 * Complex.I]]
    (∀ j, (M j).IsSymm) ∧ (∀ i j, M i * M j = M j * M i) ∧
      ¬IsSimultaneouslyDiagonalizable M := by
  dsimp only
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ rfl, fun h ↦ ?_⟩
  · exact isSymm_and_sq_eq_zero_nilpotent_symm_fin_two_complex.1
  · exact not_isDiagonalizable_nilpotent_symm_fin_two_complex (h.isDiagonalizable 0)

end Witnesses

end PaperLib.Matrix
