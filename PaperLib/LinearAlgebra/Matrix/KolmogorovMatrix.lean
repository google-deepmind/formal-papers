module

public import PaperLib.LinearAlgebra.Matrix.BlockDiagonal
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Kolmogorov Matrices and Transition Class Decomposition

This module defines conservative transition (**Kolmogorov**) matrices `Matrix.IsKolmogorov`
(Metzler matrices with zero column sums), establishes their spectral properties (both general and
block-irreducible), and develops their directed transition-graph reachability and closed/transient
class decomposition.

## Main declarations

* `Matrix.IsKolmogorov`, `Matrix.isKolmogorov_def`, `Matrix.isKolmogorov_iff`,
  `Matrix.IsKolmogorov.isMetzler`, `Matrix.IsKolmogorov.colSum_eq_zero`,
  `Matrix.IsKolmogorov.diag_eq_neg_sum_offDiag`, `Matrix.IsKolmogorov.submatrix_equiv`,
  `Matrix.IsKolmogorov.vecMul_ones_eq_zero`, `Matrix.IsKolmogorov.zero_mem_spectrum`,
  `Matrix.IsKolmogorov.spectralBound_eq_zero`,
  `Matrix.IsKolmogorov.isWeaklyDominantEigenvalue_zero`,
  `Matrix.IsKolmogorov.isDominantEigenvalue_zero`,
  `Matrix.IsKolmogorov.exists_nonneg_mulVec_eq_zero`.
* `Matrix.IsKolmogorov.isDominantEigenvalue_zero_of_isBlockIrreducible`,
  `Matrix.IsKolmogorov.isSimpleEigenvalue_zero_of_isBlockIrreducible`,
  `Matrix.IsKolmogorov.existsUnique_normalized_perronVec_of_isBlockIrreducible`,
  `Matrix.IsKolmogorov.exists_eq_zero_of_isBlockReducible_of_not_isBlockDiagonal`.
* `Matrix.TransitionReaches`, `Matrix.TransitionSameClass`, `Matrix.transitionClass`,
  `Matrix.IsClosedTransitionClass`, `Matrix.IsClosedState`, `Matrix.IsTransientState`,
  `Matrix.apply_eq_zero_of_isTransientState_of_isClosedState`,
  `Matrix.IsMetzler.isClosedState_iff_forall_reaches`,
  `Matrix.IsMetzler.isBlockIrreducible_submatrix_transitionClass`,
  `Matrix.IsKolmogorov.isKolmogorov_submatrix_closedClass`,
  `Matrix.IsKolmogorov.spectralBound_submatrix_transientClass_lt_zero`.
* Concrete witnesses: `Matrix.exists_isKolmogorov_isBlockIrreducible_fin_two`,
  `Matrix.exists_isKolmogorov_reducible_not_blockDiagonal_fin_three`.

## References

* Amartya Goswami, *Multidimensional population modeling with transition structures*,
  arXiv:2209.12514 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Kolmogorov matrices and spectral properties -/

section KolmogorovBasic

section OrderedRing

variable {ι R : Type*} [Fintype ι] [AddCommGroup R] [PartialOrder R]

/-- A finite square matrix `C : Matrix ι ι R` is a **Kolmogorov matrix** (conservative transition
matrix) if it is Metzler (`C i j ≥ 0` for `i ≠ j`) and every column sum vanishes
(`∑ i, C i j = 0` for all `j`). -/
def IsKolmogorov (C : Matrix ι ι R) : Prop :=
  C.IsMetzler ∧ ∀ j : ι, ∑ i : ι, C i j = 0

/-- Definitional expansion of `Matrix.IsKolmogorov`. -/
theorem isKolmogorov_def (C : Matrix ι ι R) :
    C.IsKolmogorov ↔ C.IsMetzler ∧ ∀ j : ι, ∑ i : ι, C i j = 0 := Iff.rfl

/-- Characterization of `Matrix.IsKolmogorov`. -/
@[simp, grind =]
theorem isKolmogorov_iff {C : Matrix ι ι R} :
    C.IsKolmogorov ↔ C.IsMetzler ∧ ∀ j : ι, ∑ i : ι, C i j = 0 := Iff.rfl

/-- Every Kolmogorov matrix is Metzler. -/
theorem IsKolmogorov.isMetzler {C : Matrix ι ι R} (hC : C.IsKolmogorov) : C.IsMetzler :=
  hC.1

/-- Every column sum of a Kolmogorov matrix is zero. -/
theorem IsKolmogorov.colSum_eq_zero {C : Matrix ι ι R} (hC : C.IsKolmogorov) (j : ι) :
    ∑ i : ι, C i j = 0 :=
  hC.2 j

/-- Each diagonal entry of a Kolmogorov matrix equals the negative sum of the off-diagonal entries
in its column. -/
theorem IsKolmogorov.diag_eq_neg_sum_offDiag [DecidableEq ι] {C : Matrix ι ι R}
    (hC : C.IsKolmogorov) (j : ι) :
    C j j = -∑ i ∈ Finset.univ.erase j, C i j := by
  have hsum := hC.colSum_eq_zero j
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ C i j) (Finset.mem_univ j)] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Simultaneous reindexing along a bijection preserves `Matrix.IsKolmogorov`. -/
theorem IsKolmogorov.submatrix_equiv {κ : Type*} [Fintype κ] {C : Matrix ι ι R}
    (hC : C.IsKolmogorov) (e : κ ≃ ι) : (C.submatrix e e).IsKolmogorov := by
  refine ⟨fun i j hij ↦ hC.1 (e i) (e j) (e.injective.ne hij), fun j ↦ ?_⟩
  simpa using Equiv.sum_comp e (fun i ↦ C i (e j)) |>.trans (hC.2 (e j))

end OrderedRing

section RealKolmogorovNoDecidable

variable {ι : Type*} [Fintype ι]

/-- For any Kolmogorov matrix `C`, the all-ones vector `fun _ ↦ 1` is a left eigenvector for the
eigenvalue `0`: `(fun _ ↦ 1) ᵥ* C = 0`. -/
theorem IsKolmogorov.vecMul_ones_eq_zero {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) :
    (fun _ : ι ↦ (1 : ℝ)) ᵥ* C = 0 := by
  ext j
  simpa [Matrix.vecMul, dotProduct] using hC.colSum_eq_zero j

/-- Every Kolmogorov matrix on a nonempty index set admits a nonzero entrywise nonnegative right
`0`-eigenvector `k ≥ 0`. -/
theorem IsKolmogorov.exists_nonneg_mulVec_eq_zero [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) :
    ∃ k : ι → ℝ, (∀ i, 0 ≤ k i) ∧ k ≠ 0 ∧ C *ᵥ k = 0 := by
  classical
  obtain ⟨_, k, hk0, hkne, hCk⟩ := hC.isMetzler.exists_mulVec_eq_smul_spectralBound
  have hsum_pos : 0 < ∑ i : ι, k i := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hkne
    exact Finset.sum_pos' (fun i _ ↦ hk0 i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hk0 i₀) (Ne.symm hi₀)⟩
  have hcol : ∑ i : ι, (C *ᵥ k) i = 0 := by
    calc ∑ i : ι, (C *ᵥ k) i
        = ∑ i : ι, ∑ j : ι, C i j * k j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, (∑ i : ι, C i j) * k j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hC.colSum_eq_zero j, zero_mul]
  have hrhs : ∑ i : ι, (C *ᵥ k) i = spectralBound C * ∑ i : ι, k i := by
    rw [hCk]; simp [← Finset.mul_sum]
  rw [hcol] at hrhs
  have hsb0 : spectralBound C = 0 := (mul_eq_zero.mp hrhs.symm).resolve_right hsum_pos.ne'
  rw [hsb0, zero_smul] at hCk
  exact ⟨k, hk0, hkne, hCk⟩

/-- **Unique normalized positive Perron vector**: every block-irreducible Kolmogorov matrix admits a
unique entrywise strictly positive right `0`-eigenvector `k > 0` normalized by `∑ i, k i = 1`;
moreover, the entire real kernel `{w | C *ᵥ w = 0}` is spanned by `k`. -/
theorem IsKolmogorov.existsUnique_normalized_perronVec_of_isBlockIrreducible {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (hirr : C.IsBlockIrreducible) :
    ∃! k : ι → ℝ, ((∀ i, 0 < k i) ∧ C *ᵥ k = 0 ∧ ∑ i, k i = 1) ∧
      ∀ w : ι → ℝ, C *ᵥ w = 0 → w = (∑ i, w i) • k := by
  classical
  have _ : Nonempty ι := hirr.nonempty
  obtain ⟨_, _, v, hvpos, hCv, _⟩ :=
    hC.isMetzler.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr
  have hsum_v : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hvpos i) Finset.univ_nonempty
  have hcol : ∑ i : ι, (C *ᵥ v) i = 0 := by
    calc ∑ i : ι, (C *ᵥ v) i
        = ∑ i : ι, ∑ j : ι, C i j * v j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, (∑ i : ι, C i j) * v j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hC.colSum_eq_zero j, zero_mul]
  have hrhs : ∑ i : ι, (C *ᵥ v) i = spectralBound C * ∑ i : ι, v i := by
    rw [hCv]; simp [← Finset.mul_sum]
  rw [hcol] at hrhs
  have hsb0 : spectralBound C = 0 := (mul_eq_zero.mp hrhs.symm).resolve_right hsum_v.ne'
  have hCv0 : C *ᵥ v = 0 := by rwa [hsb0, zero_smul] at hCv
  let k : ι → ℝ := (∑ i, v i)⁻¹ • v
  have hkpos : ∀ i, 0 < k i := fun i ↦ mul_pos (inv_pos.mpr hsum_v) (hvpos i)
  have hCk : C *ᵥ k = 0 := by simp [k, Matrix.mulVec_smul, hCv0]
  have hksum : ∑ i, k i = 1 := by simp [k, ← Finset.mul_sum, inv_mul_cancel₀ hsum_v.ne']
  have hspan : ∀ w : ι → ℝ, C *ᵥ w = 0 → w = (∑ i, w i) • k := fun w hw ↦ by
    have hk_sb : C *ᵥ k = spectralBound C • k := by rw [hsb0, zero_smul, hCk]
    have hw_sb : C *ᵥ w = spectralBound C • w := by rw [hsb0, zero_smul, hw]
    obtain ⟨a, rfl⟩ :=
      hC.isMetzler.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible hirr hkpos hk_sb hw_sb
    have hsum_a : ∑ i, (a • k) i = a := by simp [← Finset.mul_sum, hksum]
    rw [hsum_a]
  refine ⟨k, ⟨⟨hkpos, hCk, hksum⟩, hspan⟩, fun k' ⟨⟨_, hCk', hk'sum⟩, _⟩ ↦ ?_⟩
  rw [hspan k' hCk', hk'sum, one_smul]

/-- **Zero-entry theorem for reducible non-block-diagonal Kolmogorov matrices**: if `C` is a
block-reducible Kolmogorov matrix that is not block-diagonal, then no right `0`-eigenvector of `C`
is entrywise strictly positive; in particular, every nonnegative right `0`-eigenvector `k ≥ 0`
must have `k i = 0` for at least one state `i`. -/
theorem IsKolmogorov.exists_eq_zero_of_isBlockReducible_of_not_isBlockDiagonal
    {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) (hred : C.IsBlockReducible)
    (hnbd : ¬ C.IsBlockDiagonal) {k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (hCk : C *ᵥ k = 0) :
    ∃ i : ι, k i = 0 := by
  by_contra hall
  push Not at hall
  have hkpos : ∀ i, 0 < k i := fun i ↦ lt_of_le_of_ne (hk i) (Ne.symm (hall i))
  have h1pos : ∀ _ : ι, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hCk' : C *ᵥ k = (0 : ℝ) • k := by simp [hCk]
  have h1C : (fun _ : ι ↦ (1 : ℝ)) ᵥ* C = (0 : ℝ) • (fun _ : ι ↦ (1 : ℝ)) := by
    simp [hC.vecMul_ones_eq_zero]
  exact hnbd (hC.isMetzler.isBlockDiagonal_of_pos_eigenvectors hred hkpos h1pos hCk' h1C)

end RealKolmogorovNoDecidable

section RealKolmogorovSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every Kolmogorov matrix on a nonempty index set has `0` in its complex spectrum. -/
theorem IsKolmogorov.zero_mem_spectrum [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) :
    (0 : ℂ) ∈ spectrum ℂ (C.map Complex.ofReal) := by
  have hspecT : spectrum ℂ (Cᵀ.map Complex.ofReal) = spectrum ℂ (C.map Complex.ofReal) := by
    ext z
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map_ofReal,
      Matrix.charpoly_transpose]
  rw [← hspecT, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary ι)), ?_⟩
  ext j
  have hj := congrFun hC.vecMul_ones_eq_zero j
  simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at hj
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, mul_one,
    zero_smul, Pi.zero_apply]
  exact_mod_cast hj

/-- The spectral bound of any Kolmogorov matrix on a nonempty index set is `0`. -/
theorem IsKolmogorov.spectralBound_eq_zero [Nonempty ι] {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) :
    spectralBound C = 0 := by
  obtain ⟨_, k, hk0, hkne, hCk⟩ := hC.isMetzler.exists_mulVec_eq_smul_spectralBound
  have hsum_pos : 0 < ∑ i : ι, k i := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hkne
    exact Finset.sum_pos' (fun i _ ↦ hk0 i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hk0 i₀) (Ne.symm hi₀)⟩
  have hcol : ∑ i : ι, (C *ᵥ k) i = 0 := by
    calc ∑ i : ι, (C *ᵥ k) i
        = ∑ i : ι, ∑ j : ι, C i j * k j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, (∑ i : ι, C i j) * k j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hC.colSum_eq_zero j, zero_mul]
  have hrhs : ∑ i : ι, (C *ᵥ k) i = spectralBound C * ∑ i : ι, k i := by
    rw [hCk]; simp [← Finset.mul_sum]
  rw [hcol] at hrhs
  exact (mul_eq_zero.mp hrhs.symm).resolve_right hsum_pos.ne'

/-- Every Kolmogorov matrix on a nonempty index set has `0` as a weakly dominant eigenvalue
(`0 ∈ σ(C)` and `Re λ ≤ 0` for all `λ ∈ σ(C)`). -/
theorem IsKolmogorov.isWeaklyDominantEigenvalue_zero [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) : IsWeaklyDominantEigenvalue C 0 :=
  isWeaklyDominantEigenvalue_iff_spectralBound_eq.mpr
    ⟨hC.zero_mem_spectrum, hC.spectralBound_eq_zero⟩

/-- **Irreducible Kolmogorov spectral theorem**: a block-irreducible Kolmogorov matrix has `0` as a
strictly dominant eigenvalue (`0 ∈ σ(C)` and `Re λ < 0` for all `λ ∈ σ(C) \ {0}`). -/
theorem IsKolmogorov.isDominantEigenvalue_zero_of_isBlockIrreducible {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (hirr : C.IsBlockIrreducible) :
    IsDominantEigenvalue C 0 := by
  have _ : Nonempty ι := hirr.nonempty
  have hdom := (hC.isMetzler.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr).1
  rwa [hC.spectralBound_eq_zero] at hdom

/-- **Irreducible Kolmogorov simplicity**: `0` is a simple eigenvalue (algebraic multiplicity `1`)
of every block-irreducible Kolmogorov matrix. -/
theorem IsKolmogorov.isSimpleEigenvalue_zero_of_isBlockIrreducible {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (hirr : C.IsBlockIrreducible) :
    IsSimpleEigenvalue C 0 := by
  have _ : Nonempty ι := hirr.nonempty
  have hsimp :=
    (hC.isMetzler.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr).2.1
  rwa [hC.spectralBound_eq_zero, Complex.ofReal_zero] at hsimp


/-- Every Kolmogorov matrix on a nonempty finite index set has `0` as a strictly dominant
eigenvalue (`0 ∈ σ(C)` and `μ.re < 0` for all `μ ∈ σ(C) \ {0}`). -/
theorem IsKolmogorov.isDominantEigenvalue_zero [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) : IsDominantEigenvalue C 0 := by
  have hdom := hC.isMetzler.isDominantEigenvalue_spectralBound
  rwa [hC.spectralBound_eq_zero] at hdom

end RealKolmogorovSpectrum

end KolmogorovBasic

/-! ### 2. Transition classes, closed and transient states -/

section TransitionClasses

section BareReachability

variable {ι : Type*}

/-- State `j` **reaches** state `i` under transitions of `C` if there is a finite path of positive
off-diagonal transition rates `C a_{t+1} a_t > 0` from `j` to `i` (allowing `0` steps when `j = i`).
Notice `C r c` represents the transition rate from column `c` to row `r`. -/
def TransitionReaches (C : Matrix ι ι ℝ) (j i : ι) : Prop :=
  Relation.ReflTransGen (fun b a ↦ a ≠ b ∧ 0 < C a b) j i

/-- Definitional expansion of `Matrix.TransitionReaches`. -/
theorem transitionReaches_def (C : Matrix ι ι ℝ) (j i : ι) :
    TransitionReaches C j i ↔ Relation.ReflTransGen (fun b a ↦ a ≠ b ∧ 0 < C a b) j i := Iff.rfl

/-- Reflexivity of `Matrix.TransitionReaches`. -/
@[refl]
theorem TransitionReaches.refl (C : Matrix ι ι ℝ) (i : ι) : TransitionReaches C i i :=
  Relation.ReflTransGen.refl

/-- Transitivity of `Matrix.TransitionReaches`. -/
theorem TransitionReaches.trans {C : Matrix ι ι ℝ} {i j k : ι}
    (h₁ : TransitionReaches C i j) (h₂ : TransitionReaches C j k) : TransitionReaches C i k :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single positive off-diagonal entry `C i j > 0` (`i ≠ j`) gives `TransitionReaches C j i`. -/
theorem TransitionReaches.single {C : Matrix ι ι ℝ} {i j : ι} (hij : i ≠ j) (hpos : 0 < C i j) :
    TransitionReaches C j i :=
  Relation.ReflTransGen.single ⟨hij, hpos⟩

/-- Two states belong to the **same transition class** (strongly connected component) of `C` if each
reaches the other. -/
def TransitionSameClass (C : Matrix ι ι ℝ) (i j : ι) : Prop :=
  TransitionReaches C i j ∧ TransitionReaches C j i

/-- Definitional expansion of `Matrix.TransitionSameClass`. -/
theorem transitionSameClass_def (C : Matrix ι ι ℝ) (i j : ι) :
    TransitionSameClass C i j ↔ TransitionReaches C i j ∧ TransitionReaches C j i := Iff.rfl

/-- Reflexivity of `Matrix.TransitionSameClass`. -/
theorem TransitionSameClass.refl (C : Matrix ι ι ℝ) (i : ι) : TransitionSameClass C i i :=
  ⟨.refl C i, .refl C i⟩

/-- Symmetry of `Matrix.TransitionSameClass`. -/
theorem TransitionSameClass.symm {C : Matrix ι ι ℝ} {i j : ι} (h : TransitionSameClass C i j) :
    TransitionSameClass C j i := ⟨h.2, h.1⟩

/-- Transitivity of `Matrix.TransitionSameClass`. -/
theorem TransitionSameClass.trans {C : Matrix ι ι ℝ} {i j k : ι}
    (h₁ : TransitionSameClass C i j) (h₂ : TransitionSameClass C j k) :
    TransitionSameClass C i k := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

end BareReachability

section FintypeClasses

variable {ι : Type*} [Fintype ι]

/-- The finite strongly connected component (transition class) of state `i` in `C`. -/
noncomputable def transitionClass (C : Matrix ι ι ℝ) (i : ι) : Finset ι :=
  let _ := Classical.decPred fun j ↦ TransitionSameClass C i j
  Finset.univ.filter fun j ↦ TransitionSameClass C i j

/-- Definitional expansion of `Matrix.transitionClass`. -/
theorem transitionClass_def (C : Matrix ι ι ℝ) (i : ι) :
    transitionClass C i =
      let _ := Classical.decPred fun j ↦ TransitionSameClass C i j
      Finset.univ.filter fun j ↦ TransitionSameClass C i j := rfl

@[simp, grind =]
theorem mem_transitionClass_iff (C : Matrix ι ι ℝ) (i j : ι) :
    j ∈ transitionClass C i ↔ TransitionSameClass C i j := by
  classical
  simp [transitionClass_def]

/-- Every state belongs to its own transition class. -/
theorem self_mem_transitionClass (C : Matrix ι ι ℝ) (i : ι) : i ∈ transitionClass C i := by
  rw [mem_transitionClass_iff]
  exact TransitionSameClass.refl C i

/-- Every transition class `transitionClass C i` is nonempty. -/
theorem transitionClass_nonempty (C : Matrix ι ι ℝ) (i : ι) : (transitionClass C i).Nonempty :=
  ⟨i, self_mem_transitionClass C i⟩

/-- Two states generate equal transition classes iff they lie in the same transition class. -/
theorem transitionClass_eq_iff {C : Matrix ι ι ℝ} {i j : ι} :
    transitionClass C i = transitionClass C j ↔ TransitionSameClass C i j := by
  constructor
  · intro heq
    have hj : j ∈ transitionClass C i := heq ▸ self_mem_transitionClass C j
    exact (mem_transitionClass_iff C i j).mp hj
  · intro hij
    ext x
    simp only [mem_transitionClass_iff]
    exact ⟨fun hix ↦ hij.symm.trans hix, fun hjx ↦ hij.trans hjx⟩

/-- Distinct transition classes are disjoint. -/
theorem disjoint_transitionClass_of_ne {C : Matrix ι ι ℝ} {K₁ K₂ : Finset ι}
    (h₁ : ∃ x, K₁ = transitionClass C x) (h₂ : ∃ y, K₂ = transitionClass C y) (hne : K₁ ≠ K₂) :
    Disjoint K₁ K₂ := by
  rcases h₁ with ⟨x, rfl⟩
  rcases h₂ with ⟨y, rfl⟩
  rw [Finset.disjoint_left]
  intro z hzx hzy
  apply hne
  rw [transitionClass_eq_iff]
  exact ((mem_transitionClass_iff C x z).mp hzx).trans
    ((mem_transitionClass_iff C y z).mp hzy).symm

/-- A subset `K : Finset ι` is a **closed transition class** of `C` if `K = transitionClass C x`
for some `x` and no transition leaves `K` (`C i j = 0` for all `j ∈ K` and `i ∉ K`). -/
def IsClosedTransitionClass (C : Matrix ι ι ℝ) (K : Finset ι) : Prop :=
  (∃ x : ι, K = transitionClass C x) ∧ ∀ i ∉ K, ∀ j ∈ K, C i j = 0

/-- Definitional expansion of `Matrix.IsClosedTransitionClass`. -/
theorem isClosedTransitionClass_def (C : Matrix ι ι ℝ) (K : Finset ι) :
    IsClosedTransitionClass C K ↔
      (∃ x : ι, K = transitionClass C x) ∧ ∀ i ∉ K, ∀ j ∈ K, C i j = 0 := Iff.rfl

/-- Characterization of `Matrix.IsClosedTransitionClass`. -/
@[simp, grind =]
theorem isClosedTransitionClass_iff {C : Matrix ι ι ℝ} {K : Finset ι} :
    IsClosedTransitionClass C K ↔
      (∃ x : ι, K = transitionClass C x) ∧ ∀ i ∉ K, ∀ j ∈ K, C i j = 0 := Iff.rfl

/-- State `j : ι` is a **closed state** of `C` if no transition leaves `transitionClass C j`
(equivalently, whenever `TransitionReaches C j i`, one also has `TransitionReaches C i j`). -/
def IsClosedState (C : Matrix ι ι ℝ) (j : ι) : Prop :=
  ∀ i ∉ transitionClass C j, ∀ k ∈ transitionClass C j, C i k = 0

/-- Definitional expansion of `Matrix.IsClosedState`. -/
theorem isClosedState_def (C : Matrix ι ι ℝ) (j : ι) :
    IsClosedState C j ↔ ∀ i ∉ transitionClass C j, ∀ k ∈ transitionClass C j, C i k = 0 := Iff.rfl

/-- Characterization of `Matrix.IsClosedState`. -/
@[simp, grind =]
theorem isClosedState_iff {C : Matrix ι ι ℝ} {j : ι} :
    IsClosedState C j ↔ ∀ i ∉ transitionClass C j, ∀ k ∈ transitionClass C j, C i k = 0 := Iff.rfl

/-- State `j : ι` is a **transient state** of `C` if it is not a closed state (its transition class
has at least one outgoing transition to another class). -/
def IsTransientState (C : Matrix ι ι ℝ) (j : ι) : Prop :=
  ¬ IsClosedState C j

/-- Definitional expansion of `Matrix.IsTransientState`. -/
theorem isTransientState_def (C : Matrix ι ι ℝ) (j : ι) :
    IsTransientState C j ↔ ¬ IsClosedState C j := Iff.rfl

/-- Characterization of `Matrix.IsTransientState`. -/
@[simp, grind =]
theorem isTransientState_iff {C : Matrix ι ι ℝ} {j : ι} :
    IsTransientState C j ↔ ¬ IsClosedState C j := Iff.rfl

/-- Every state is either closed or transient. -/
theorem isClosedState_or_isTransientState (C : Matrix ι ι ℝ) (j : ι) :
    IsClosedState C j ∨ IsTransientState C j :=
  em _

/-- Characterization of `IsClosedState` for Metzler matrices: `j` is closed iff every state `i`
reachable from `j` can reach `j` back. -/
theorem IsMetzler.isClosedState_iff_forall_reaches {C : Matrix ι ι ℝ} (hC : C.IsMetzler) (j : ι) :
    IsClosedState C j ↔ ∀ i : ι, TransitionReaches C j i → TransitionReaches C i j := by
  constructor
  · intro hclosed i hji
    have hmem : i ∈ transitionClass C j := by
      induction hji with
      | refl => exact self_mem_transitionClass C j
      | @tail b a _ hba ih =>
        by_contra ha
        have hzero := hclosed a ha b ih
        exact hba.2.ne' hzero
    exact ((mem_transitionClass_iff C j i).mp hmem).2
  · intro hret i hi k hk
    have hjk : TransitionSameClass C j k := (mem_transitionClass_iff C j k).mp hk
    have hik : i ≠ k := fun heq ↦ hi (heq ▸ hk)
    by_contra hne
    have hpos : 0 < C i k := lt_of_le_of_ne (hC i k hik) (Ne.symm hne)
    have hji : TransitionReaches C j i := hjk.1.trans (.single hik hpos)
    exact hi ((mem_transitionClass_iff C j i).mpr ⟨hji, hret i hji⟩)

/-- Membership in `IsClosedState` is constant on transition classes. -/
theorem IsClosedState.of_transitionSameClass {C : Matrix ι ι ℝ} {i j : ι}
    (h : IsClosedState C i) (hsame : TransitionSameClass C i j) : IsClosedState C j := by
  have heq := transitionClass_eq_iff.mpr hsame
  simpa [IsClosedState, heq] using h

/-- Membership in `IsTransientState` is constant on transition classes. -/
theorem IsTransientState.of_transitionSameClass {C : Matrix ι ι ℝ} {i j : ι}
    (h : IsTransientState C i) (hsame : TransitionSameClass C i j) : IsTransientState C j :=
  fun hcl ↦ h (hcl.of_transitionSameClass hsame.symm)

/-- Principal submatrix of any Metzler matrix on any transition class `transitionClass C x` is
block-irreducible and Metzler. -/
theorem IsMetzler.isBlockIrreducible_submatrix_transitionClass {C : Matrix ι ι ℝ}
    (hC : C.IsMetzler) (x : ι) :
    (C.submatrix (Subtype.val : ↥(transitionClass C x) → ι)
      (Subtype.val : ↥(transitionClass C x) → ι)).IsBlockIrreducible ∧
    (C.submatrix (Subtype.val : ↥(transitionClass C x) → ι)
      (Subtype.val : ↥(transitionClass C x) → ι)).IsMetzler := by
  set K := transitionClass C x
  let B : Matrix ↥K ↥K ℝ := C.submatrix (Subtype.val : ↥K → ι) (Subtype.val : ↥K → ι)
  have hBmetz : B.IsMetzler := fun a b hab ↦
    hC a.val b.val (fun heq ↦ hab (Subtype.ext heq))
  have _ : Nonempty ↥K := ⟨⟨x, self_mem_transitionClass C x⟩⟩
  refine ⟨⟨inferInstance, fun ⟨s, ⟨u, hu⟩, hs_ne, hcut⟩ ↦ ?_⟩, hBmetz⟩
  have ⟨v, hv⟩ : ∃ v : ↥K, v ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  have huv : TransitionReaches C u.val v.val := by
    have huK := (mem_transitionClass_iff C x u.val).mp u.property
    have hvK := (mem_transitionClass_iff C x v.val).mp v.property
    exact huK.2.trans hvK.1
  have hstay : ∀ z : ι, TransitionReaches C u.val z → TransitionReaches C z v.val →
      ∃ hk : z ∈ K, (⟨z, hk⟩ : ↥K) ∈ s := by
    intro z huz hzv
    induction huz with
    | refl => exact ⟨u.property, hu⟩
    | @tail b a hub hba ih =>
      have hbK : b ∈ K := by
        have hxu := ((mem_transitionClass_iff C x u.val).mp u.property).1
        have hvx := ((mem_transitionClass_iff C x v.val).mp v.property).2
        have hbv : TransitionReaches C b v.val := (TransitionReaches.single hba.1 hba.2).trans hzv
        exact (mem_transitionClass_iff C x b).mpr ⟨hxu.trans hub, hbv.trans hvx⟩
      obtain ⟨_, hbs⟩ := ih ((TransitionReaches.single hba.1 hba.2).trans hzv)
      have haK : a ∈ K := by
        have hxb := ((mem_transitionClass_iff C x b).mp hbK).1
        have hvx := ((mem_transitionClass_iff C x v.val).mp v.property).2
        exact (mem_transitionClass_iff C x a).mpr
          ⟨hxb.trans (TransitionReaches.single hba.1 hba.2), hzv.trans hvx⟩
      refine ⟨haK, ?_⟩
      by_contra has
      have hzero : B ⟨a, haK⟩ ⟨b, hbK⟩ = 0 := hcut ⟨a, haK⟩ has ⟨b, hbK⟩ hbs
      exact hba.2.ne' hzero
  obtain ⟨_, hvs⟩ := hstay v.val huv (.refl C v.val)
  exact hv hvs

/-- On any closed transition class `transitionClass C x` of a Kolmogorov matrix `C`, the principal
submatrix `C[K, K]` is a block-irreducible Kolmogorov matrix. -/
theorem IsKolmogorov.isKolmogorov_submatrix_closedClass {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    {x : ι} (hx : IsClosedState C x) :
    (C.submatrix (Subtype.val : ↥(transitionClass C x) → ι)
      (Subtype.val : ↥(transitionClass C x) → ι)).IsKolmogorov ∧
    (C.submatrix (Subtype.val : ↥(transitionClass C x) → ι)
      (Subtype.val : ↥(transitionClass C x) → ι)).IsBlockIrreducible := by
  classical
  set K := transitionClass C x
  obtain ⟨hirr, hmetz⟩ := hC.isMetzler.isBlockIrreducible_submatrix_transitionClass x
  refine ⟨⟨hmetz, fun j ↦ ?_⟩, hirr⟩
  have hcol := hC.colSum_eq_zero j.val
  rw [← Finset.sum_sdiff (Finset.subset_univ K)] at hcol
  have hcompl : ∑ i ∈ Finset.univ \ K, C i j.val = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hx i (Finset.mem_sdiff.mp hi).2 j.val j.property
  rw [hcompl, zero_add] at hcol
  rw [← Finset.sum_coe_sort K (fun i ↦ C i j.val)] at hcol
  exact hcol

/-- On any transient transition class `transitionClass C x` of a Kolmogorov matrix `C`, the
principal submatrix `T = C[L, L]` is a block-irreducible Metzler matrix whose column sums are all
`≤ 0`, with at least one column sum `< 0`; consequently `spectralBound T < 0` and `IsUnit T`. -/
theorem IsKolmogorov.spectralBound_submatrix_transientClass_lt_zero [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) {x : ι} (hx : IsTransientState C x) :
    let L := transitionClass C x
    let T : Matrix ↥L ↥L ℝ := C.submatrix (Subtype.val : ↥L → ι) (Subtype.val : ↥L → ι)
    spectralBound T < 0 ∧ IsUnit T ∧
      ∀ μ ∈ spectrum ℂ (T.map Complex.ofReal), μ.re < 0 := by
  intro L T
  obtain ⟨hirr, hmetz⟩ := hC.isMetzler.isBlockIrreducible_submatrix_transitionClass x
  change T.IsBlockIrreducible at hirr
  change T.IsMetzler at hmetz
  have _ : Nonempty ↥L := hirr.nonempty
  have hcol_le : ∀ j : ↥L, ∑ i : ↥L, T i j ≤ 0 := fun j ↦ by
    have hcol := hC.colSum_eq_zero j.val
    rw [← Finset.sum_sdiff (Finset.subset_univ L)] at hcol
    have hcompl : 0 ≤ ∑ i ∈ Finset.univ \ L, C i j.val :=
      Finset.sum_nonneg fun i hi ↦ by
        have hij : i ≠ j.val := fun heq ↦ (Finset.mem_sdiff.mp hi).2 (heq ▸ j.property)
        exact hC.isMetzler i j.val hij
    have hsumL : ∑ i : ↥L, T i j = ∑ i ∈ L, C i j.val := Finset.sum_coe_sort L (fun i ↦ C i j.val)
    linarith
  have hcol_lt : ∃ j₀ : ↥L, ∑ i : ↥L, T i j₀ < 0 := by
    rw [IsTransientState, IsClosedState] at hx
    push Not at hx
    rcases hx with ⟨i₀, hi₀, j₀, hj₀, hne⟩
    have hij₀ : i₀ ≠ j₀ := fun heq ↦ hi₀ (heq ▸ hj₀)
    have hpos : 0 < C i₀ j₀ := lt_of_le_of_ne (hC.isMetzler i₀ j₀ hij₀) (Ne.symm hne)
    refine ⟨⟨j₀, hj₀⟩, ?_⟩
    have hcol := hC.colSum_eq_zero j₀
    rw [← Finset.sum_sdiff (Finset.subset_univ L)] at hcol
    have hmem_sdiff : i₀ ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩
    have hcompl_pos : 0 < ∑ i ∈ Finset.univ \ L, C i j₀ :=
      Finset.sum_pos' (fun i hi ↦
        hC.isMetzler i j₀ (fun heq ↦ (Finset.mem_sdiff.mp hi).2 (heq ▸ hj₀)))
        ⟨i₀, hmem_sdiff, hpos⟩
    have hsumL : ∑ i : ↥L, T i ⟨j₀, hj₀⟩ = ∑ i ∈ L, C i j₀ :=
      Finset.sum_coe_sort L (fun i ↦ C i j₀)
    linarith
  obtain ⟨_, _, u, hupos, hTu, _⟩ :=
    hmetz.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr
  have hsum_u : 0 < ∑ i : ↥L, u i := Finset.sum_pos (fun i _ ↦ hupos i) Finset.univ_nonempty
  obtain ⟨j₀, hj₀⟩ := hcol_lt
  have hsum_Tu_lt : ∑ i : ↥L, (T *ᵥ u) i < 0 := by
    have hswap : ∑ i : ↥L, (T *ᵥ u) i = ∑ j : ↥L, (∑ i : ↥L, T i j) * u j := by
      calc ∑ i : ↥L, (T *ᵥ u) i
          = ∑ i : ↥L, ∑ j : ↥L, T i j * u j := by simp [Matrix.mulVec, dotProduct]
        _ = ∑ j : ↥L, (∑ i : ↥L, T i j) * u j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hswap]
    have hnonpos : ∀ j ∈ (Finset.univ : Finset ↥L), (∑ i : ↥L, T i j) * u j ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hcol_le j) (hupos j).le
    have hstrict : (∑ i : ↥L, T i j₀) * u j₀ < 0 := mul_neg_of_neg_of_pos hj₀ (hupos j₀)
    exact Finset.sum_neg' hnonpos ⟨j₀, Finset.mem_univ j₀, hstrict⟩
  have hsb_lt : spectralBound T < 0 := by
    have hrhs : ∑ i : ↥L, (T *ᵥ u) i = spectralBound T * ∑ i : ↥L, u i := by
      rw [hTu]; simp [← Finset.mul_sum]
    rw [hrhs] at hsum_Tu_lt
    by_contra hge
    push Not at hge
    have : 0 ≤ spectralBound T * ∑ i : ↥L, u i := mul_nonneg hge hsum_u.le
    linarith
  have hall_neg : ∀ μ ∈ spectrum ℂ (T.map Complex.ofReal), μ.re < 0 := fun μ hμ ↦
    (re_le_spectralBound hμ).trans_lt hsb_lt
  have hunit : IsUnit T := by
    by_contra hnotu
    have hdet0 : T.det = 0 := by
      by_contra hne
      exact hnotu ((Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hne))
    have hdetC : (T.map Complex.ofReal).det = 0 := by
      have hm : T.map Complex.ofReal = Complex.ofRealHom.mapMatrix T := rfl
      rw [hm, ← RingHom.map_det, hdet0, map_zero]
    have h0mem : (0 : ℂ) ∈ spectrum ℂ (T.map Complex.ofReal) := by
      rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det]
      exact fun hu ↦ hu.ne_zero hdetC
    exact (lt_irrefl (0 : ℝ)) (by simpa using hall_neg 0 h0mem)
  exact ⟨hsb_lt, hunit, hall_neg⟩


/-- No transition goes from a closed state to a transient state in a Kolmogorov matrix. -/
theorem apply_eq_zero_of_isTransientState_of_isClosedState {C : Matrix ι ι ℝ}
    {i j : ι} (hi : IsTransientState C i) (hj : IsClosedState C j) : C i j = 0 := by
  have hi_not : i ∉ transitionClass C j := fun himem ↦
    hi (hj.of_transitionSameClass ((mem_transitionClass_iff C j i).mp himem))
  exact hj i hi_not j (self_mem_transitionClass C j)


end FintypeClasses

end TransitionClasses

/-! ### 3. Concrete intended-domain witnesses -/

section Witnesses

/-- Concrete `2 × 2` block-irreducible Kolmogorov matrix `![![-1, 2], ![1, -2]]` with unique
normalized positive Perron vector `![2/3, 1/3]`. -/
theorem exists_isKolmogorov_isBlockIrreducible_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ, C.IsKolmogorov ∧ C.IsBlockIrreducible ∧
      ∃ k : Fin 2 → ℝ, (∀ i, 0 < k i) ∧ C *ᵥ k = 0 ∧ ∑ i, k i = 1 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => 2
    | 1, 0 => 1
    | 1, 1 => -2
  have hMetz : C.IsMetzler := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [C]
  have hCol : ∀ j : Fin 2, ∑ i : Fin 2, C i j = 0 := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_two, C]
  have hKol : C.IsKolmogorov := ⟨hMetz, hCol⟩
  have hIrr : C.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, ⟨x, hx⟩, hs_ne, hcut⟩ ↦ ?_⟩
    have ⟨y, hy⟩ : ∃ y : Fin 2, y ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    have hzero := hcut y hy x hx
    fin_cases x <;> fin_cases y
    · exact hy hx
    · norm_num [C] at hzero
    · norm_num [C] at hzero
    · exact hy hx
  obtain ⟨k, ⟨⟨hkpos, hCk, hksum⟩, _⟩, _⟩ :=
    hKol.existsUnique_normalized_perronVec_of_isBlockIrreducible hIrr
  exact ⟨C, hKol, hIrr, k, hkpos, hCk, hksum⟩

/-- Concrete `3 × 3` reducible, non-block-diagonal Kolmogorov matrix with two closed components and
one transient component, whose nonnegative `0`-eigenvector vanishes on the transient state. -/
theorem exists_isKolmogorov_reducible_not_blockDiagonal_fin_three :
    ∃ C : Matrix (Fin 3) (Fin 3) ℝ,
      C.IsKolmogorov ∧ C.IsBlockReducible ∧ ¬ C.IsBlockDiagonal ∧
      IsClosedState C 0 ∧ IsClosedState C 1 ∧ IsTransientState C 2 := by
  -- State 0 is absorbing (`C _ 0 = 0`), State 1 is absorbing (`C _ 1 = 0`), State 2 transitions to
  -- both State 0 (rate 1) and State 1 (rate 1), so `C 2 2 = -2`.
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 2 => 1
    | 2, 2 => -2
    | _, _ => 0
  have hMetz : C.IsMetzler := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [C]
  have hCol : ∀ j : Fin 3, ∑ i : Fin 3, C i j = 0 := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_three, C]
    norm_num
  have hKol : C.IsKolmogorov := ⟨hMetz, hCol⟩
  have hRed : C.IsBlockReducible := by
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_, fun i hi j hj ↦ ?_⟩
    · intro huniv
      have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ 1
      simp at h1
    · rw [Finset.mem_singleton] at hj
      subst hj
      fin_cases i
      · simp at hi
      · rfl
      · rfl
  have hNBD : ¬ C.IsBlockDiagonal := by
    rintro ⟨s, ⟨x, hx⟩, hs_ne, h21, h12⟩
    have ⟨y, hy⟩ : ∃ y : Fin 3, y ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    by_cases h2 : (2 : Fin 3) ∈ s
    · -- Since `2 ∈ s`, for `y ∉ s`, `C y 2 = 0` by `h21 y hy 2 h2`.
      have hy0 := h21 y hy 2 h2
      fin_cases y
      · norm_num [C] at hy0
      · norm_num [C] at hy0
      · exact hy h2
    · -- Since `2 ∉ s`, for `x ∈ s`, `C x 2 = 0` by `h12 x hx 2 h2`.
      have hx0 := h12 x hx 2 h2
      fin_cases x
      · norm_num [C] at hx0
      · norm_num [C] at hx0
      · exact h2 hx
  have hreach0 : ∀ z : Fin 3, TransitionReaches C 0 z → z = 0 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · exact absurd rfl hba.1
      · norm_num [C] at hba
      · norm_num [C] at hba
  have hreach1 : ∀ z : Fin 3, TransitionReaches C 1 z → z = 1 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · norm_num [C] at hba
      · exact absurd rfl hba.1
      · norm_num [C] at hba
  have hcl0 : IsClosedState C 0 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h0i
    rw [hreach0 i h0i]
  have hcl1 : IsClosedState C 1 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h1i
    rw [hreach1 i h1i]
  have htr2 : IsTransientState C 2 := by
    rw [IsTransientState, hMetz.isClosedState_iff_forall_reaches]
    push Not
    exact ⟨0, TransitionReaches.single (by decide) (by norm_num [C]),
      fun h02 ↦ absurd (hreach0 2 h02) (by decide)⟩
  exact ⟨C, hKol, hRed, hNBD, hcl0, hcl1, htr2⟩

end Witnesses

end Matrix
