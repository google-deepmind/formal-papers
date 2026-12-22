module

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Discrete-Time Spectral Fixed-Point Classification and Coordinate Jacobians

Building on `Dynamics.complexifiedSpectrum` from `PaperLib.Dynamics.Flow.InvariantSubmanifold`,
this module develops discrete-time spectral classification for linear endomorphisms and fixed
points, coordinate Jacobian bridges, monic real quadratic root criteria, and planar witnesses:

1. **Discrete-time endomorphism spectral classification (`Dynamics.IsDiscreteNonhyperbolic`,
   `Dynamics.IsDiscreteHyperbolic`, `Dynamics.IsDiscreteAttracting`,
   `Dynamics.IsDiscreteRepelling`, `Dynamics.IsDiscreteSaddle`)**: spectral dichotomy by
   modulus relative to the unit circle $\{\|z\| = 1\}$, hyperbolicity negation, mutual exclusivity,
   zero-operator attraction, and the 4-way partition on `[FiniteDimensional ℝ V] [Nontrivial V]`.
2. **Matrix spectrum and similarity bridges**
   (`Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly`,
   `Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec`,
   `Dynamics.complexifiedSpectrum_toLin'_submatrix_equiv`,
   `Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₂₁`,
   `Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₁₂`,
   `Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff`): characteristic-polynomial roots,
   real eigenvectors via `A *ᵥ v = r • v`, reindexing invariance, block-triangular unions, and
   diagonal spectra.
3. **Fixed-point discrete spectral classification and coordinate Jacobian
   (`Dynamics.IsDiscreteNonhyperbolicPt`, `Dynamics.IsDiscreteHyperbolicPt`,
   `Dynamics.IsDiscreteAttractingPt`, `Dynamics.IsDiscreteRepellingPt`,
   `Dynamics.IsDiscreteSaddlePt`, `Dynamics.jacobianMatrix`)**: fixed-point spectral types via
   $\mathrm{d}F_p$, coordinate Jacobian $J_F(x)$ on `Fin n → ℝ`, entrywise and partial-derivative
   formulas, Fréchet identification `Dynamics.jacobianMatrix_eq_of_hasFDerivAt`, and complexified
   spectrum agreement `Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix`.
4. **Monic real quadratic root criterion (`Dynamics.quadratic_root_gt_one_and_abs_lt_one_iff`,
   `Dynamics.exists_roots_quadratic_of_eval_one_neg`)**: real roots and unit-interval bounds for
   $x^2 + Bx + C$ when $1 + B + C < 0$.
5. **Planar fixed-point witnesses (`Dynamics.isDiscreteAttractingPt_halfScale`,
   `Dynamics.isDiscreteRepellingPt_doubleScale`, `Dynamics.isDiscreteSaddlePt_diagTwoHalf`,
   `Dynamics.isDiscreteNonhyperbolicPt_unitScale`)**: concrete `Fin 2 → ℝ` positive and negative
   witnesses inhabiting and separating all four classes, plus a nonlinear saddle witness.

## Main declarations

* `Dynamics.IsDiscreteNonhyperbolic`, `Dynamics.IsDiscreteHyperbolic`,
  `Dynamics.IsDiscreteAttracting`, `Dynamics.IsDiscreteRepelling`, `Dynamics.IsDiscreteSaddle`,
  `Dynamics.isDiscreteHyperbolic_iff_not_isDiscreteNonhyperbolic`,
  `Dynamics.isDiscreteAttracting_zero`,
  `Dynamics.not_isDiscreteAttracting_of_mem_complexifiedSpectrum`,
  `Dynamics.isDiscreteAttracting_or_repelling_or_saddle_or_nonhyperbolic`.
* `Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly`,
  `Dynamics.complexifiedSpectrum_conj_mem_iff`,
  `Dynamics.complexifiedSpectrum_toLin'_conj`,
  `Dynamics.real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec`,
  `Dynamics.complexifiedSpectrum_toLin'_submatrix_equiv`,
  `Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₂₁`,
  `Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₁₂`,
  `Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff`,
  `Dynamics.isDiscreteAttracting_toLin'_fromBlocks_zero₂₁_iff`,
  `Dynamics.isDiscreteAttracting_toLin'_fromBlocks_zero₁₂_iff`,
  `Dynamics.isDiscreteSaddle_toLin'_fromBlocks_zero₂₁_of_attracting_repelling`,
  `Dynamics.twoD_isDiscreteSaddle_of_trace_det_lt`,
  `Dynamics.twoD_isDiscreteNonhyperbolic_of_trace_det_lt`,
  `Dynamics.twoD_isDiscreteRepelling_of_trace_det_lt`.
* `Dynamics.IsDiscreteNonhyperbolicPt`, `Dynamics.IsDiscreteHyperbolicPt`,
  `Dynamics.IsDiscreteAttractingPt`, `Dynamics.IsDiscreteRepellingPt`,
  `Dynamics.IsDiscreteSaddlePt`, `Dynamics.jacobianMatrix`,
  `Dynamics.jacobianMatrix_eq_of_hasFDerivAt`,
  `Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix`.
* `Dynamics.quadratic_root_gt_one_and_abs_lt_one_iff`,
  `Dynamics.quadratic_root_lt_one_and_abs_lt_one_iff_of_gt_one`,
  `Dynamics.exists_roots_quadratic_of_eval_one_neg`.
* `Dynamics.isDiscreteAttractingPt_halfScale`, `Dynamics.isDiscreteRepellingPt_doubleScale`,
  `Dynamics.isDiscreteSaddlePt_diagTwoHalf`, `Dynamics.isDiscreteNonhyperbolicPt_unitScale`,
  `Dynamics.isDiscreteAttracting_attUpperTriMat`, `Dynamics.isDiscreteRepelling_repDiagMat`,
  `Dynamics.isDiscreteSaddle_goldenMeanMat`, `Dynamics.isDiscreteNonhyperbolic_rotQuarterMat`,
  `Dynamics.isDiscreteNonhyperbolic_diagOneHalfMat`, `Dynamics.isDiscreteSaddlePt_nonlinearSaddle`.

## References

* S. K. Shoyimardonov, U. A. Rozikov, *Discrete-Time Dynamical Systems Generated by a Quadratic
  Operator*, arXiv:2409.13450 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open scoped Matrix

/-! ### Section 1: Discrete-time endomorphism spectral classification -/

section LinearEndomorphism

section GeneralModule

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Predicate that a real linear endomorphism $L \colon V \to V$ is discrete-time nonhyperbolic:
its complexified spectrum $\sigma_{\mathbb{C}}(L_{\mathbb{C}})$ meets $\{\|z\| = 1\}$. -/
def IsDiscreteNonhyperbolic (L : V →ₗ[ℝ] V) : Prop := ∃ z ∈ complexifiedSpectrum L, ‖z‖ = 1

/-- Definitional equality for `Dynamics.IsDiscreteNonhyperbolic`. -/
lemma isDiscreteNonhyperbolic_def (L : V →ₗ[ℝ] V) :
    IsDiscreteNonhyperbolic L = (∃ z ∈ complexifiedSpectrum L, ‖z‖ = 1) := rfl

/-- Characterization of `Dynamics.IsDiscreteNonhyperbolic`. -/
@[simp, grind =] lemma isDiscreteNonhyperbolic_iff {L : V →ₗ[ℝ] V} :
    IsDiscreteNonhyperbolic L ↔ ∃ z ∈ complexifiedSpectrum L, ‖z‖ = 1 := Iff.rfl

/-- Predicate that a real linear endomorphism $L \colon V \to V$ is discrete-time hyperbolic:
every element $z \in \sigma_{\mathbb{C}}(L_{\mathbb{C}})$ satisfies $\|z\| \neq 1$. -/
def IsDiscreteHyperbolic (L : V →ₗ[ℝ] V) : Prop := ∀ z ∈ complexifiedSpectrum L, ‖z‖ ≠ 1

/-- Definitional equality for `Dynamics.IsDiscreteHyperbolic`. -/
lemma isDiscreteHyperbolic_def (L : V →ₗ[ℝ] V) :
    IsDiscreteHyperbolic L = (∀ z ∈ complexifiedSpectrum L, ‖z‖ ≠ 1) := rfl

/-- Characterization of `Dynamics.IsDiscreteHyperbolic`. -/
@[simp, grind =] lemma isDiscreteHyperbolic_iff {L : V →ₗ[ℝ] V} :
    IsDiscreteHyperbolic L ↔ ∀ z ∈ complexifiedSpectrum L, ‖z‖ ≠ 1 := Iff.rfl

/-- Predicate that a real linear endomorphism $L \colon V \to V$ is discrete-time attracting:
every $z \in \sigma_{\mathbb{C}}(L_{\mathbb{C}})$ satisfies $\|z\| < 1$. -/
def IsDiscreteAttracting (L : V →ₗ[ℝ] V) : Prop := ∀ z ∈ complexifiedSpectrum L, ‖z‖ < 1

/-- Definitional equality for `Dynamics.IsDiscreteAttracting`. -/
lemma isDiscreteAttracting_def (L : V →ₗ[ℝ] V) :
    IsDiscreteAttracting L = (∀ z ∈ complexifiedSpectrum L, ‖z‖ < 1) := rfl

/-- Characterization of `Dynamics.IsDiscreteAttracting`. -/
@[simp, grind =] lemma isDiscreteAttracting_iff {L : V →ₗ[ℝ] V} :
    IsDiscreteAttracting L ↔ ∀ z ∈ complexifiedSpectrum L, ‖z‖ < 1 := Iff.rfl

/-- Predicate that a real linear endomorphism $L \colon V \to V$ is discrete-time repelling:
every $z \in \sigma_{\mathbb{C}}(L_{\mathbb{C}})$ satisfies $1 < \|z\|$. -/
def IsDiscreteRepelling (L : V →ₗ[ℝ] V) : Prop := ∀ z ∈ complexifiedSpectrum L, 1 < ‖z‖

/-- Definitional equality for `Dynamics.IsDiscreteRepelling`. -/
lemma isDiscreteRepelling_def (L : V →ₗ[ℝ] V) :
    IsDiscreteRepelling L = (∀ z ∈ complexifiedSpectrum L, 1 < ‖z‖) := rfl

/-- Characterization of `Dynamics.IsDiscreteRepelling`. -/
@[simp, grind =] lemma isDiscreteRepelling_iff {L : V →ₗ[ℝ] V} :
    IsDiscreteRepelling L ↔ ∀ z ∈ complexifiedSpectrum L, 1 < ‖z‖ := Iff.rfl

/-- Predicate that a real linear endomorphism $L \colon V \to V$ is a discrete-time saddle:
$L$ is hyperbolic and $\sigma_{\mathbb{C}}(L_{\mathbb{C}})$ meets $\{\|z\| < 1\}$ and
$\{1 < \|w\|\}$. -/
def IsDiscreteSaddle (L : V →ₗ[ℝ] V) : Prop :=
  IsDiscreteHyperbolic L ∧
    (∃ z ∈ complexifiedSpectrum L, ‖z‖ < 1) ∧ (∃ w ∈ complexifiedSpectrum L, 1 < ‖w‖)

/-- Definitional equality for `Dynamics.IsDiscreteSaddle`. -/
lemma isDiscreteSaddle_def (L : V →ₗ[ℝ] V) : IsDiscreteSaddle L = (IsDiscreteHyperbolic L ∧
    (∃ z ∈ complexifiedSpectrum L, ‖z‖ < 1) ∧ (∃ w ∈ complexifiedSpectrum L, 1 < ‖w‖)) := rfl

/-- Characterization of `Dynamics.IsDiscreteSaddle`. -/
@[simp, grind =] lemma isDiscreteSaddle_iff {L : V →ₗ[ℝ] V} : IsDiscreteSaddle L ↔
    IsDiscreteHyperbolic L ∧
      (∃ z ∈ complexifiedSpectrum L, ‖z‖ < 1) ∧ (∃ w ∈ complexifiedSpectrum L, 1 < ‖w‖) := Iff.rfl

/-- Discrete-time hyperbolicity is equivalent to the negation of nonhyperbolicity. -/
theorem isDiscreteHyperbolic_iff_not_isDiscreteNonhyperbolic (L : V →ₗ[ℝ] V) :
    IsDiscreteHyperbolic L ↔ ¬ IsDiscreteNonhyperbolic L := by
  rw [isDiscreteHyperbolic_iff, isDiscreteNonhyperbolic_iff]
  push Not
  rfl

/-- Every discrete-time attracting endomorphism is discrete-time hyperbolic. -/
theorem IsDiscreteAttracting.isDiscreteHyperbolic {L : V →ₗ[ℝ] V} (h : IsDiscreteAttracting L) :
    IsDiscreteHyperbolic L := fun z hz ↦ (h z hz).ne

/-- Every discrete-time repelling endomorphism is discrete-time hyperbolic. -/
theorem IsDiscreteRepelling.isDiscreteHyperbolic {L : V →ₗ[ℝ] V} (h : IsDiscreteRepelling L) :
    IsDiscreteHyperbolic L := fun z hz ↦ (h z hz).ne'

/-- Every discrete-time saddle endomorphism is discrete-time hyperbolic. -/
theorem IsDiscreteSaddle.isDiscreteHyperbolic {L : V →ₗ[ℝ] V} (h : IsDiscreteSaddle L) :
    IsDiscreteHyperbolic L := h.1

/-- Discrete-time hyperbolic endomorphisms are not discrete-time nonhyperbolic. -/
theorem IsDiscreteHyperbolic.not_isDiscreteNonhyperbolic {L : V →ₗ[ℝ] V}
    (h : IsDiscreteHyperbolic L) : ¬ IsDiscreteNonhyperbolic L :=
  (isDiscreteHyperbolic_iff_not_isDiscreteNonhyperbolic L).mp h

/-- Discrete-time attracting endomorphisms are not discrete-time nonhyperbolic. -/
theorem IsDiscreteAttracting.not_isDiscreteNonhyperbolic {L : V →ₗ[ℝ] V}
    (h : IsDiscreteAttracting L) : ¬ IsDiscreteNonhyperbolic L :=
  h.isDiscreteHyperbolic.not_isDiscreteNonhyperbolic

/-- Discrete-time repelling endomorphisms are not discrete-time nonhyperbolic. -/
theorem IsDiscreteRepelling.not_isDiscreteNonhyperbolic {L : V →ₗ[ℝ] V}
    (h : IsDiscreteRepelling L) : ¬ IsDiscreteNonhyperbolic L :=
  h.isDiscreteHyperbolic.not_isDiscreteNonhyperbolic

/-- Discrete-time saddle endomorphisms are not discrete-time nonhyperbolic. -/
theorem IsDiscreteSaddle.not_isDiscreteNonhyperbolic {L : V →ₗ[ℝ] V} (h : IsDiscreteSaddle L) :
    ¬ IsDiscreteNonhyperbolic L := h.isDiscreteHyperbolic.not_isDiscreteNonhyperbolic

/-- Discrete-time saddle endomorphisms are not discrete-time attracting. -/
theorem IsDiscreteSaddle.not_isDiscreteAttracting {L : V →ₗ[ℝ] V}
    (h : IsDiscreteSaddle L) : ¬ IsDiscreteAttracting L := by
  intro ha
  obtain ⟨w, hw, hgt⟩ := h.2.2
  exact hgt.not_gt (ha w hw)

/-- Discrete-time saddle endomorphisms are not discrete-time repelling. -/
theorem IsDiscreteSaddle.not_isDiscreteRepelling {L : V →ₗ[ℝ] V}
    (h : IsDiscreteSaddle L) : ¬ IsDiscreteRepelling L := by
  intro hr
  obtain ⟨z, hz, hlt⟩ := h.2.1
  exact hlt.not_gt (hr z hz)

/-- Whenever $\sigma_{\mathbb{C}}(L_{\mathbb{C}})$ is nonempty, $L$ cannot be simultaneously
discrete-time attracting and repelling. -/
theorem IsDiscreteAttracting.not_isDiscreteRepelling_of_nonempty {L : V →ₗ[ℝ] V}
    (ha : IsDiscreteAttracting L) (hne : (complexifiedSpectrum L).Nonempty) :
    ¬ IsDiscreteRepelling L := by
  intro hr
  obtain ⟨z, hz⟩ := hne
  exact (ha z hz).trans (hr z hz) |>.false

/-- The zero endomorphism $0 \colon V \to V$ is discrete-time attracting. -/
theorem isDiscreteAttracting_zero : IsDiscreteAttracting (0 : V →ₗ[ℝ] V) := by
  intro z hz
  rw [mem_complexifiedSpectrum_iff, LinearMap.baseChange_zero, spectrum.mem_iff] at hz
  have hz0 : z = 0 := by
    by_contra hne
    have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z) :=
      (Ne.isUnit hne).map _
    exact hz (by simpa only [sub_zero] using hu)
  rw [hz0, norm_zero]
  exact zero_lt_one

/-- Any spectral value $\mu \in \sigma_{\mathbb{C}}(L_{\mathbb{C}})$ with $1 \le \|\mu\|$
refutes discrete-time attraction of $L$. -/
theorem not_isDiscreteAttracting_of_mem_complexifiedSpectrum {L : V →ₗ[ℝ] V} {μ : ℂ}
    (hμ : μ ∈ complexifiedSpectrum L) (hnorm : 1 ≤ ‖μ‖) : ¬ IsDiscreteAttracting L :=
  fun ha ↦ (ha μ hμ).not_ge hnorm

end GeneralModule

section FiniteDimensionalPartition

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

/-- On a nontrivial finite-dimensional real vector space $V$, a discrete-time attracting
endomorphism cannot also be discrete-time repelling. -/
theorem IsDiscreteAttracting.not_isDiscreteRepelling {L : V →ₗ[ℝ] V}
    (ha : IsDiscreteAttracting L) : ¬ IsDiscreteRepelling L := by
  have hne : (complexifiedSpectrum L).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty, ne_eq, complexifiedSpectrum_eq_empty_iff]
    exact not_subsingleton V
  exact ha.not_isDiscreteRepelling_of_nonempty hne

/-- **Exhaustive Four-Way Discrete Spectral Partition.** Every real linear endomorphism $L$ on a
nontrivial finite-dimensional real vector space $V$ is either discrete-time attracting,
discrete-time repelling, a discrete-time saddle, or discrete-time nonhyperbolic. -/
theorem isDiscreteAttracting_or_repelling_or_saddle_or_nonhyperbolic
    (L : V →ₗ[ℝ] V) :
    IsDiscreteAttracting L ∨ IsDiscreteRepelling L ∨
      IsDiscreteSaddle L ∨ IsDiscreteNonhyperbolic L := by
  by_cases hnonhyp : IsDiscreteNonhyperbolic L
  · exact Or.inr (Or.inr (Or.inr hnonhyp))
  have hhyp : IsDiscreteHyperbolic L :=
    (isDiscreteHyperbolic_iff_not_isDiscreteNonhyperbolic L).mpr hnonhyp
  have hne : (complexifiedSpectrum L).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty, ne_eq, complexifiedSpectrum_eq_empty_iff]
    exact not_subsingleton V
  by_cases hlt : ∃ z ∈ complexifiedSpectrum L, ‖z‖ < 1
  · by_cases hgt : ∃ w ∈ complexifiedSpectrum L, 1 < ‖w‖
    · exact Or.inr (Or.inr (Or.inl ⟨hhyp, hlt, hgt⟩))
    · refine Or.inl fun u hu ↦ ?_
      have hle : ‖u‖ ≤ 1 := not_lt.mp fun h1 ↦ hgt ⟨u, hu, h1⟩
      exact lt_of_le_of_ne hle (hhyp u hu)
  · by_cases hgt : ∃ w ∈ complexifiedSpectrum L, 1 < ‖w‖
    · refine Or.inr (Or.inl fun u hu ↦ ?_)
      have hge : 1 ≤ ‖u‖ := not_lt.mp fun h1 ↦ hlt ⟨u, hu, h1⟩
      exact lt_of_le_of_ne hge (hhyp u hu).symm
    · obtain ⟨z, hz⟩ := hne
      have hge : 1 ≤ ‖z‖ := not_lt.mp fun h1 ↦ hlt ⟨z, hz, h1⟩
      have hle : ‖z‖ ≤ 1 := not_lt.mp fun h1 ↦ hgt ⟨z, hz, h1⟩
      exact False.elim (hhyp z hz (le_antisymm hle hge))

end FiniteDimensionalPartition

end LinearEndomorphism

/-! ### Section 2: Matrix spectrum and block-triangular / similarity bridges -/

section MatrixSpectrum

/-- For any finite decidable index type $\alpha$ and matrix $A \in M_\alpha(\mathbb{R})$,
$z \in \sigma_{\mathbb{C}}((T_A)_{\mathbb{C}})$ for $T_A = \mathrm{Matrix.toLin'}\ A$ if and
only if $z$ is a complex root of $\chi_A$. -/
theorem mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (z : ℂ) :
    z ∈ complexifiedSpectrum (Matrix.toLin' A) ↔ Polynomial.aeval z A.charpoly = 0 := by
  rw [mem_complexifiedSpectrum_iff_aeval_charpoly, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]

/-- A real number $r \in \mathbb{R}$ lies in $\sigma_{\mathbb{C}}((T_A)_{\mathbb{C}})$ for
$T_A = \mathrm{Matrix.toLin'}\ A$ if and only if there exists a nonzero real eigenvector
$v \in \mathbb{R}^\alpha$ with $A *ᵥ v = r \cdot v$. -/
theorem real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec {α : Type*} [Fintype α]
    [DecidableEq α] (A : Matrix α α ℝ) (r : ℝ) :
    (r : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' A) ↔
      ∃ v : α → ℝ, v ≠ 0 ∧ A *ᵥ v = r • v := by
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
  have haeval : Polynomial.aeval (r : ℂ) A.charpoly = ((A.charpoly.eval r : ℝ) : ℂ) := by
    rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rw [haeval, Complex.ofReal_eq_zero, ← Matrix.charpoly_mulVecLin A, ← Polynomial.IsRoot.def,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv_mem, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv_mem
    exact ⟨v, hv_ne, hv_mem⟩
  · rintro ⟨v, hv_ne, hv_mul⟩
    refine ⟨v, ?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact hv_mul

/-- Index reindexing (including permutation similarity) preserves the complexified spectrum of
`Matrix.toLin' A`. -/
theorem complexifiedSpectrum_toLin'_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (e : β ≃ α) :
    complexifiedSpectrum (Matrix.toLin' (A.submatrix e e)) =
      complexifiedSpectrum (Matrix.toLin' A) := by
  have hchar : (A.submatrix e e).charpoly = A.charpoly := by
    simpa [Matrix.reindex_apply] using Matrix.charpoly_reindex e.symm A
  ext z
  simp only [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]

/-- The complexified spectrum of an upper block-triangular real matrix `Matrix.fromBlocks A B 0 D`
is the union of the complexified spectra of its diagonal blocks `A` and `D`. -/
theorem complexifiedSpectrum_toLin'_fromBlocks_zero₂₁ {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) :
    complexifiedSpectrum (Matrix.toLin' (Matrix.fromBlocks A B 0 D)) =
      complexifiedSpectrum (Matrix.toLin' A) ∪ complexifiedSpectrum (Matrix.toLin' D) := by
  ext z
  simp only [Set.mem_union, mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero]

/-- The complexified spectrum of a lower block-triangular real matrix `Matrix.fromBlocks A 0 C D`
is the union of the complexified spectra of its diagonal blocks `A` and `D`. -/
theorem complexifiedSpectrum_toLin'_fromBlocks_zero₁₂ {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    complexifiedSpectrum (Matrix.toLin' (Matrix.fromBlocks A 0 C D)) =
      complexifiedSpectrum (Matrix.toLin' A) ∪ complexifiedSpectrum (Matrix.toLin' D) := by
  ext z
  simp only [Set.mem_union, mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    Matrix.charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero]

/-- The complexified spectrum of a real diagonal matrix `Matrix.diagonal d` consists precisely of
the complexified diagonal entries `(d i : ℂ)`. -/
theorem mem_complexifiedSpectrum_toLin'_diagonal_iff {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (z : ℂ) :
    z ∈ complexifiedSpectrum (Matrix.toLin' (Matrix.diagonal d)) ↔ ∃ i : α, (d i : ℂ) = z := by
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, Matrix.charpoly_diagonal, map_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Complex conjugation symmetry of the complexified spectrum of a real matrix `A`:
`z ∈ complexifiedSpectrum (Matrix.toLin' A) ↔ star z ∈ complexifiedSpectrum (Matrix.toLin' A)`. -/
theorem complexifiedSpectrum_conj_mem_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (z : ℂ) :
    z ∈ complexifiedSpectrum (Matrix.toLin' A) ↔
      star z ∈ complexifiedSpectrum (Matrix.toLin' A) := by
  simp only [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
  have hconj : Polynomial.aeval (star z) A.charpoly =
      star (Polynomial.aeval z A.charpoly) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    have h := (Polynomial.hom_eval₂ A.charpoly (algebraMap ℝ ℂ) (starRingEnd ℂ) z).symm
    rw [hcomp] at h
    exact h
  rw [hconj, star_eq_zero]

/-- Similarity invariance of `complexifiedSpectrum` for real matrices: conjugating $A$ by an
invertible matrix $Q$ preserves $\sigma_{\mathbb{C}}(\mathrm{toLin'}\ A)$. -/
theorem complexifiedSpectrum_toLin'_conj {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : (α → ℝ) ≃ₗ[ℝ] (β → ℝ))
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (hAB : e.conj (Matrix.toLin' A) = Matrix.toLin' B) :
    complexifiedSpectrum (Matrix.toLin' B) = complexifiedSpectrum (Matrix.toLin' A) := by
  ext z
  simp only [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
  rw [← Matrix.charpoly_mulVecLin B, ← Matrix.toLin'_apply' B, ← hAB, LinearEquiv.charpoly_conj,
    Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]

/-- An upper block-triangular real matrix `Matrix.fromBlocks A B 0 D` is discrete-time attracting
if and only if both diagonal blocks `A` and `D` are discrete-time attracting. -/
theorem isDiscreteAttracting_toLin'_fromBlocks_zero₂₁_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) :
    IsDiscreteAttracting (Matrix.toLin' (Matrix.fromBlocks A B 0 D)) ↔
      IsDiscreteAttracting (Matrix.toLin' A) ∧ IsDiscreteAttracting (Matrix.toLin' D) := by
  simp only [isDiscreteAttracting_iff, complexifiedSpectrum_toLin'_fromBlocks_zero₂₁,
    Set.mem_union]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hA, hD⟩ z hz ↦ hz.elim (hA z) (hD z)⟩

/-- A lower block-triangular real matrix `Matrix.fromBlocks A 0 C D` is discrete-time attracting
if and only if both diagonal blocks `A` and `D` are discrete-time attracting. -/
theorem isDiscreteAttracting_toLin'_fromBlocks_zero₁₂_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    IsDiscreteAttracting (Matrix.toLin' (Matrix.fromBlocks A 0 C D)) ↔
      IsDiscreteAttracting (Matrix.toLin' A) ∧ IsDiscreteAttracting (Matrix.toLin' D) := by
  simp only [isDiscreteAttracting_iff, complexifiedSpectrum_toLin'_fromBlocks_zero₁₂,
    Set.mem_union]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hA, hD⟩ z hz ↦ hz.elim (hA z) (hD z)⟩

/-- An upper block-triangular real matrix `Matrix.fromBlocks A B 0 D` on nonempty block index types
with one attracting block and one repelling block is a discrete-time saddle. -/
theorem isDiscreteSaddle_toLin'_fromBlocks_zero₂₁_of_attracting_repelling {α β : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ)
    (hA : IsDiscreteAttracting (Matrix.toLin' A))
    (hD : IsDiscreteRepelling (Matrix.toLin' D)) :
    IsDiscreteSaddle (Matrix.toLin' (Matrix.fromBlocks A B 0 D)) := by
  have hneA : (complexifiedSpectrum (Matrix.toLin' A)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty, ne_eq, complexifiedSpectrum_eq_empty_iff]
    exact not_subsingleton (α → ℝ)
  have hneD : (complexifiedSpectrum (Matrix.toLin' D)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty, ne_eq, complexifiedSpectrum_eq_empty_iff]
    exact not_subsingleton (β → ℝ)
  obtain ⟨z, hz⟩ := hneA; obtain ⟨w, hw⟩ := hneD
  refine ⟨fun u hu ↦ ?_, ⟨z, ?_, hA z hz⟩, ⟨w, ?_, hD w hw⟩⟩
  · rw [complexifiedSpectrum_toLin'_fromBlocks_zero₂₁, Set.mem_union] at hu
    exact hu.elim (fun h ↦ (hA u h).ne) (fun h ↦ (hD u h).ne')
  · rw [complexifiedSpectrum_toLin'_fromBlocks_zero₂₁]; exact Or.inl hz
  · rw [complexifiedSpectrum_toLin'_fromBlocks_zero₂₁]; exact Or.inr hw

end MatrixSpectrum

/-! ### Section 3: Fixed-point discrete spectral classification and coordinate Jacobian -/

section FixedPointClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate that $p \in E$ is a discrete-time nonhyperbolic fixed point of $F \colon E \to E$:
$F(p) = p$, $F$ is Fréchet differentiable at $p$, and $\mathrm{d}F_p$ is nonhyperbolic. -/
def IsDiscreteNonhyperbolicPt (F : E → E) (p : E) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
    IsDiscreteNonhyperbolic (fderiv ℝ F p).toLinearMap

/-- Definitional equality for `Dynamics.IsDiscreteNonhyperbolicPt`. -/
lemma isDiscreteNonhyperbolicPt_def (F : E → E) (p : E) :
    IsDiscreteNonhyperbolicPt F p = (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteNonhyperbolic (fderiv ℝ F p).toLinearMap) := rfl

/-- Characterization of `Dynamics.IsDiscreteNonhyperbolicPt`. -/
@[simp, grind =] lemma isDiscreteNonhyperbolicPt_iff {F : E → E} {p : E} :
    IsDiscreteNonhyperbolicPt F p ↔ Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteNonhyperbolic (fderiv ℝ F p).toLinearMap := Iff.rfl

/-- Fixed-point projection for `Dynamics.IsDiscreteNonhyperbolicPt`. -/
theorem IsDiscreteNonhyperbolicPt.isFixedPt {F : E → E} {p : E}
    (h : IsDiscreteNonhyperbolicPt F p) : Function.IsFixedPt F p := h.1

/-- Differentiability projection for `Dynamics.IsDiscreteNonhyperbolicPt`. -/
theorem IsDiscreteNonhyperbolicPt.differentiableAt {F : E → E} {p : E}
    (h : IsDiscreteNonhyperbolicPt F p) : DifferentiableAt ℝ F p := h.2.1

/-- Spectral projection for `Dynamics.IsDiscreteNonhyperbolicPt`. -/
theorem IsDiscreteNonhyperbolicPt.isDiscreteNonhyperbolic {F : E → E} {p : E}
    (h : IsDiscreteNonhyperbolicPt F p) :
    IsDiscreteNonhyperbolic (fderiv ℝ F p).toLinearMap := h.2.2

/-- Predicate that $p \in E$ is a discrete-time hyperbolic fixed point of $F \colon E \to E$:
$F(p) = p$, $F$ is Fréchet differentiable at $p$, and $\mathrm{d}F_p$ is hyperbolic. -/
def IsDiscreteHyperbolicPt (F : E → E) (p : E) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
    IsDiscreteHyperbolic (fderiv ℝ F p).toLinearMap

/-- Definitional equality for `Dynamics.IsDiscreteHyperbolicPt`. -/
lemma isDiscreteHyperbolicPt_def (F : E → E) (p : E) :
    IsDiscreteHyperbolicPt F p = (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteHyperbolic (fderiv ℝ F p).toLinearMap) := rfl

/-- Characterization of `Dynamics.IsDiscreteHyperbolicPt`. -/
@[simp, grind =] lemma isDiscreteHyperbolicPt_iff {F : E → E} {p : E} :
    IsDiscreteHyperbolicPt F p ↔ Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteHyperbolic (fderiv ℝ F p).toLinearMap := Iff.rfl

/-- Fixed-point projection for `Dynamics.IsDiscreteHyperbolicPt`. -/
theorem IsDiscreteHyperbolicPt.isFixedPt {F : E → E} {p : E} (h : IsDiscreteHyperbolicPt F p) :
    Function.IsFixedPt F p := h.1

/-- Differentiability projection for `Dynamics.IsDiscreteHyperbolicPt`. -/
theorem IsDiscreteHyperbolicPt.differentiableAt {F : E → E} {p : E}
    (h : IsDiscreteHyperbolicPt F p) : DifferentiableAt ℝ F p := h.2.1

/-- Spectral projection for `Dynamics.IsDiscreteHyperbolicPt`. -/
theorem IsDiscreteHyperbolicPt.isDiscreteHyperbolic {F : E → E} {p : E}
    (h : IsDiscreteHyperbolicPt F p) : IsDiscreteHyperbolic (fderiv ℝ F p).toLinearMap := h.2.2

/-- Predicate that $p \in E$ is a discrete-time attracting fixed point of $F \colon E \to E$:
$F(p) = p$, $F$ is Fréchet differentiable at $p$, and $\mathrm{d}F_p$ is attracting. -/
def IsDiscreteAttractingPt (F : E → E) (p : E) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
    IsDiscreteAttracting (fderiv ℝ F p).toLinearMap

/-- Definitional equality for `Dynamics.IsDiscreteAttractingPt`. -/
lemma isDiscreteAttractingPt_def (F : E → E) (p : E) :
    IsDiscreteAttractingPt F p = (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteAttracting (fderiv ℝ F p).toLinearMap) := rfl

/-- Characterization of `Dynamics.IsDiscreteAttractingPt`. -/
@[simp, grind =] lemma isDiscreteAttractingPt_iff {F : E → E} {p : E} :
    IsDiscreteAttractingPt F p ↔ Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteAttracting (fderiv ℝ F p).toLinearMap := Iff.rfl

/-- Fixed-point projection for `Dynamics.IsDiscreteAttractingPt`. -/
theorem IsDiscreteAttractingPt.isFixedPt {F : E → E} {p : E} (h : IsDiscreteAttractingPt F p) :
    Function.IsFixedPt F p := h.1

/-- Differentiability projection for `Dynamics.IsDiscreteAttractingPt`. -/
theorem IsDiscreteAttractingPt.differentiableAt {F : E → E} {p : E}
    (h : IsDiscreteAttractingPt F p) : DifferentiableAt ℝ F p := h.2.1

/-- Spectral projection for `Dynamics.IsDiscreteAttractingPt`. -/
theorem IsDiscreteAttractingPt.isDiscreteAttracting {F : E → E} {p : E}
    (h : IsDiscreteAttractingPt F p) : IsDiscreteAttracting (fderiv ℝ F p).toLinearMap := h.2.2

/-- Every discrete-time attracting fixed point is discrete-time hyperbolic. -/
theorem IsDiscreteAttractingPt.isDiscreteHyperbolicPt {F : E → E} {p : E}
    (h : IsDiscreteAttractingPt F p) : IsDiscreteHyperbolicPt F p :=
  ⟨h.isFixedPt, h.differentiableAt, h.isDiscreteAttracting.isDiscreteHyperbolic⟩

/-- Predicate that $p \in E$ is a discrete-time repelling fixed point of $F \colon E \to E$:
$F(p) = p$, $F$ is Fréchet differentiable at $p$, and $\mathrm{d}F_p$ is repelling. -/
def IsDiscreteRepellingPt (F : E → E) (p : E) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
    IsDiscreteRepelling (fderiv ℝ F p).toLinearMap

/-- Definitional equality for `Dynamics.IsDiscreteRepellingPt`. -/
lemma isDiscreteRepellingPt_def (F : E → E) (p : E) :
    IsDiscreteRepellingPt F p = (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteRepelling (fderiv ℝ F p).toLinearMap) := rfl

/-- Characterization of `Dynamics.IsDiscreteRepellingPt`. -/
@[simp, grind =] lemma isDiscreteRepellingPt_iff {F : E → E} {p : E} :
    IsDiscreteRepellingPt F p ↔ Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteRepelling (fderiv ℝ F p).toLinearMap := Iff.rfl

/-- Fixed-point projection for `Dynamics.IsDiscreteRepellingPt`. -/
theorem IsDiscreteRepellingPt.isFixedPt {F : E → E} {p : E} (h : IsDiscreteRepellingPt F p) :
    Function.IsFixedPt F p := h.1

/-- Differentiability projection for `Dynamics.IsDiscreteRepellingPt`. -/
theorem IsDiscreteRepellingPt.differentiableAt {F : E → E} {p : E}
    (h : IsDiscreteRepellingPt F p) : DifferentiableAt ℝ F p := h.2.1

/-- Spectral projection for `Dynamics.IsDiscreteRepellingPt`. -/
theorem IsDiscreteRepellingPt.isDiscreteRepelling {F : E → E} {p : E}
    (h : IsDiscreteRepellingPt F p) : IsDiscreteRepelling (fderiv ℝ F p).toLinearMap := h.2.2

/-- Every discrete-time repelling fixed point is discrete-time hyperbolic. -/
theorem IsDiscreteRepellingPt.isDiscreteHyperbolicPt {F : E → E} {p : E}
    (h : IsDiscreteRepellingPt F p) : IsDiscreteHyperbolicPt F p :=
  ⟨h.isFixedPt, h.differentiableAt, h.isDiscreteRepelling.isDiscreteHyperbolic⟩

/-- Predicate that $p \in E$ is a discrete-time saddle fixed point of $F \colon E \to E$:
$F(p) = p$, $F$ is Fréchet differentiable at $p$, and $\mathrm{d}F_p$ is a saddle. -/
def IsDiscreteSaddlePt (F : E → E) (p : E) : Prop :=
  Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧ IsDiscreteSaddle (fderiv ℝ F p).toLinearMap

/-- Definitional equality for `Dynamics.IsDiscreteSaddlePt`. -/
lemma isDiscreteSaddlePt_def (F : E → E) (p : E) :
    IsDiscreteSaddlePt F p = (Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteSaddle (fderiv ℝ F p).toLinearMap) := rfl

/-- Characterization of `Dynamics.IsDiscreteSaddlePt`. -/
@[simp, grind =] lemma isDiscreteSaddlePt_iff {F : E → E} {p : E} :
    IsDiscreteSaddlePt F p ↔ Function.IsFixedPt F p ∧ DifferentiableAt ℝ F p ∧
      IsDiscreteSaddle (fderiv ℝ F p).toLinearMap := Iff.rfl

/-- Fixed-point projection for `Dynamics.IsDiscreteSaddlePt`. -/
theorem IsDiscreteSaddlePt.isFixedPt {F : E → E} {p : E} (h : IsDiscreteSaddlePt F p) :
    Function.IsFixedPt F p := h.1

/-- Differentiability projection for `Dynamics.IsDiscreteSaddlePt`. -/
theorem IsDiscreteSaddlePt.differentiableAt {F : E → E} {p : E} (h : IsDiscreteSaddlePt F p) :
    DifferentiableAt ℝ F p := h.2.1

/-- Spectral projection for `Dynamics.IsDiscreteSaddlePt`. -/
theorem IsDiscreteSaddlePt.isDiscreteSaddle {F : E → E} {p : E} (h : IsDiscreteSaddlePt F p) :
    IsDiscreteSaddle (fderiv ℝ F p).toLinearMap := h.2.2

/-- Every discrete-time saddle fixed point is discrete-time hyperbolic. -/
theorem IsDiscreteSaddlePt.isDiscreteHyperbolicPt {F : E → E} {p : E}
    (h : IsDiscreteSaddlePt F p) : IsDiscreteHyperbolicPt F p :=
  ⟨h.isFixedPt, h.differentiableAt, h.isDiscreteSaddle.isDiscreteHyperbolic⟩

/-- Discrete-time hyperbolic fixed points are not discrete-time nonhyperbolic. -/
theorem IsDiscreteHyperbolicPt.not_isDiscreteNonhyperbolicPt {F : E → E} {p : E}
    (h : IsDiscreteHyperbolicPt F p) : ¬ IsDiscreteNonhyperbolicPt F p :=
  fun hnh ↦ h.isDiscreteHyperbolic.not_isDiscreteNonhyperbolic hnh.isDiscreteNonhyperbolic

/-- Discrete-time attracting fixed points are not discrete-time nonhyperbolic. -/
theorem IsDiscreteAttractingPt.not_isDiscreteNonhyperbolicPt {F : E → E} {p : E}
    (h : IsDiscreteAttractingPt F p) : ¬ IsDiscreteNonhyperbolicPt F p :=
  h.isDiscreteHyperbolicPt.not_isDiscreteNonhyperbolicPt

/-- Discrete-time repelling fixed points are not discrete-time nonhyperbolic. -/
theorem IsDiscreteRepellingPt.not_isDiscreteNonhyperbolicPt {F : E → E} {p : E}
    (h : IsDiscreteRepellingPt F p) : ¬ IsDiscreteNonhyperbolicPt F p :=
  h.isDiscreteHyperbolicPt.not_isDiscreteNonhyperbolicPt

/-- Discrete-time saddle fixed points are not discrete-time nonhyperbolic. -/
theorem IsDiscreteSaddlePt.not_isDiscreteNonhyperbolicPt {F : E → E} {p : E}
    (h : IsDiscreteSaddlePt F p) : ¬ IsDiscreteNonhyperbolicPt F p :=
  h.isDiscreteHyperbolicPt.not_isDiscreteNonhyperbolicPt

/-- Discrete-time saddle fixed points are not discrete-time attracting. -/
theorem IsDiscreteSaddlePt.not_isDiscreteAttractingPt {F : E → E} {p : E}
    (h : IsDiscreteSaddlePt F p) : ¬ IsDiscreteAttractingPt F p :=
  fun ha ↦ h.isDiscreteSaddle.not_isDiscreteAttracting ha.isDiscreteAttracting

/-- Discrete-time saddle fixed points are not discrete-time repelling. -/
theorem IsDiscreteSaddlePt.not_isDiscreteRepellingPt {F : E → E} {p : E}
    (h : IsDiscreteSaddlePt F p) : ¬ IsDiscreteRepellingPt F p :=
  fun hr ↦ h.isDiscreteSaddle.not_isDiscreteRepelling hr.isDiscreteRepelling

/-- At a differentiable fixed point $F(p) = p$, discrete-time hyperbolicity is equivalent to the
negation of discrete-time nonhyperbolicity. -/
theorem isDiscreteHyperbolicPt_iff_not_isDiscreteNonhyperbolicPt {F : E → E} {p : E}
    (hfp : Function.IsFixedPt F p) (hdiff : DifferentiableAt ℝ F p) :
    IsDiscreteHyperbolicPt F p ↔ ¬ IsDiscreteNonhyperbolicPt F p := by
  simp only [isDiscreteHyperbolicPt_iff, isDiscreteNonhyperbolicPt_iff, hfp, hdiff, true_and,
    isDiscreteHyperbolic_iff_not_isDiscreteNonhyperbolic]

/-- On a nontrivial finite-dimensional real normed space $E$, a discrete-time attracting fixed point
is not discrete-time repelling. -/
theorem IsDiscreteAttractingPt.not_isDiscreteRepellingPt [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E → E} {p : E} (h : IsDiscreteAttractingPt F p) : ¬ IsDiscreteRepellingPt F p :=
  fun hr ↦ h.isDiscreteAttracting.not_isDiscreteRepelling hr.isDiscreteRepelling

/-- Every differentiable fixed point on a nontrivial finite-dimensional real normed space is
either discrete-time attracting, repelling, a saddle, or nonhyperbolic. -/
theorem isDiscreteAttractingPt_or_repelling_or_saddle_or_nonhyperbolic [FiniteDimensional ℝ E]
    [Nontrivial E] {F : E → E} {p : E} (hfp : Function.IsFixedPt F p)
    (hdiff : DifferentiableAt ℝ F p) :
    IsDiscreteAttractingPt F p ∨ IsDiscreteRepellingPt F p ∨
      IsDiscreteSaddlePt F p ∨ IsDiscreteNonhyperbolicPt F p := by
  rcases isDiscreteAttracting_or_repelling_or_saddle_or_nonhyperbolic
      (fderiv ℝ F p).toLinearMap with ha | hr | hs | hn
  · exact Or.inl ⟨hfp, hdiff, ha⟩
  · exact Or.inr (Or.inl ⟨hfp, hdiff, hr⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hfp, hdiff, hs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hfp, hdiff, hn⟩))

end FixedPointClassification

section CoordinateJacobian

/-- The coordinate Jacobian matrix of $F \colon (\mathrm{Fin}\ n \to \mathbb{R}) \to
(\mathrm{Fin}\ n \to \mathbb{R})$ at $x$, defined as the matrix representation of $\mathrm{d}F_x$
in `Pi.basisFun ℝ (Fin n)`. -/
noncomputable def jacobianMatrix {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
    (fderiv ℝ F x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

/-- Definitional equality for `Dynamics.jacobianMatrix`. -/
lemma jacobianMatrix_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacobianMatrix F x = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ F x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := rfl

/-- Entrywise evaluation of `Dynamics.jacobianMatrix`: the $(i, j)$ entry equals
$\mathrm{d}F_x(e_j)_i$. -/
@[simp, grind =] lemma jacobianMatrix_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i j : Fin n) :
    jacobianMatrix F x i j = fderiv ℝ F x (Pi.single j 1) i := by
  simp [jacobianMatrix_def, LinearMap.toMatrix_eq_toMatrix']

/-- When $F$ is Fréchet differentiable at $x$, the $(i, j)$ entry of `jacobianMatrix F x` equals
the $j$-th partial derivative of the $i$-th coordinate of $F$ at $x$. -/
theorem jacobianMatrix_apply_eq_deriv {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hdiff : DifferentiableAt ℝ F x) (i j : Fin n) :
    jacobianMatrix F x i j = deriv (fun t : ℝ ↦ F (Function.update x j t) i) (x j) := by
  let g : ℝ → (Fin n → ℝ) := fun t ↦ x + (t - x j) • Pi.single j 1
  have hg_apply : ∀ t : ℝ, g t = Function.update x j t := fun t ↦ by
    ext k; by_cases hk : k = j <;> simp [g, hk]
  have hg_deriv : HasDerivAt g (Pi.single j 1) (x j) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - x j) 1 (x j) := (hasDerivAt_id (x j)).sub_const (x j)
    have hsmul : HasDerivAt (fun t : ℝ ↦ (t - x j) • Pi.single j (1 : ℝ))
        ((1 : ℝ) • Pi.single j (1 : ℝ)) (x j) :=
      hsub.smul_const (Pi.single j (1 : ℝ) : Fin n → ℝ)
    rw [one_smul] at hsmul
    exact hsmul.const_add x
  have hF : HasFDerivAt (fun y ↦ F y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (fderiv ℝ F x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt
  have hx0 : g (x j) = x := by simp [g]
  have hF' : HasFDerivAt (fun y ↦ F y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (fderiv ℝ F x))
      (g (x j)) := by rwa [hx0]
  have hfn : (fun t : ℝ ↦ F (Function.update x j t) i) = (fun y ↦ F y i) ∘ g :=
    funext fun t ↦ congrArg (fun v ↦ F v i) (hg_apply t).symm
  rw [jacobianMatrix_apply, hfn]
  exact (hF'.comp_hasDerivAt (x j) hg_deriv).deriv.symm

/-- If $F$ has Fréchet derivative `Matrix.toLin' J` at $x$, then `jacobianMatrix F x = J`. -/
theorem jacobianMatrix_eq_of_hasFDerivAt {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hF : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap x) :
    jacobianMatrix F x = J := by
  rw [jacobianMatrix_def, hF.fderiv, LinearMap.toMatrix_eq_toMatrix']
  exact Matrix.toMatrix'_mulVecLin J

/-- The linear endomorphism induced by `jacobianMatrix F x` equals `(fderiv ℝ F x).toLinearMap`. -/
theorem toLin'_jacobianMatrix {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix.toLin' (jacobianMatrix F x) = (fderiv ℝ F x).toLinearMap := by
  rw [jacobianMatrix_def, ← Matrix.toLin_eq_toLin', Matrix.toLin_toMatrix]

/-- The complexified spectrum of $\mathrm{d}F_x$ equals the complexified spectrum of
`Matrix.toLin' (jacobianMatrix F x)`. -/
theorem complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    complexifiedSpectrum (fderiv ℝ F x).toLinearMap =
      complexifiedSpectrum (Matrix.toLin' (jacobianMatrix F x)) := by
  rw [toLin'_jacobianMatrix]

end CoordinateJacobian

/-! ### Section 4: Monic real quadratic root criterion -/

section QuadraticRoots

/-- If $x^2 + B x + C$ factors over $\mathbb{R}$ as $(x - r_1)(x - r_2)$ with
$1 + B + C < 0$ and $1 < r_1$, then $r_2 < 1$ and $|r_2| < 1 \iff 0 < 1 - B + C$. -/
theorem quadratic_root_lt_one_and_abs_lt_one_iff_of_gt_one {B C r₁ r₂ : ℝ}
    (hfact : ∀ x : ℝ, x ^ 2 + B * x + C = (x - r₁) * (x - r₂))
    (h1 : 1 + B + C < 0) (hgt : 1 < r₁) :
    r₂ < 1 ∧ (|r₂| < 1 ↔ 0 < 1 - B + C) := by
  have heval1 : 1 + B + C = (1 - r₁) * (1 - r₂) := by simpa using hfact 1
  have hevalm1 : 1 - B + C = (1 + r₁) * (1 + r₂) := by have hm1 := hfact (-1); linarith
  have h1mr₁ : 1 - r₁ < 0 := sub_neg.mpr hgt
  have h1mr₂ : 0 < 1 - r₂ := by
    by_contra hle
    have hprod : 0 ≤ (1 - r₁) * (1 - r₂) := mul_nonneg_of_nonpos_of_nonpos h1mr₁.le (not_lt.mp hle)
    linarith
  have hr₂_lt : r₂ < 1 := sub_pos.mp h1mr₂
  refine ⟨hr₂_lt, ?_⟩
  rw [abs_lt, hevalm1, mul_pos_iff_of_pos_left (by linarith)]
  exact ⟨fun hlt ↦ by linarith [hlt.1], fun hpos2 ↦ ⟨by linarith, hr₂_lt⟩⟩

/-- **Quadratic Root Criterion at $\pm 1$.** If $B, C, r_1, r_2 \in \mathbb{R}$ satisfy
$x^2 + B x + C = (x - r_1)(x - r_2)$ for all $x \in \mathbb{R}$ and $1 + B + C < 0$, then either
$1 < r_1$ and $(|r_2| < 1 \iff 0 < 1 - B + C)$, or $1 < r_2$ and
$(|r_1| < 1 \iff 0 < 1 - B + C)$. -/
theorem quadratic_root_gt_one_and_abs_lt_one_iff {B C r₁ r₂ : ℝ}
    (hfact : ∀ x : ℝ, x ^ 2 + B * x + C = (x - r₁) * (x - r₂)) (h1 : 1 + B + C < 0) :
    (1 < r₁ ∧ (|r₂| < 1 ↔ 0 < 1 - B + C)) ∨
      (1 < r₂ ∧ (|r₁| < 1 ↔ 0 < 1 - B + C)) := by
  have heval1 : (1 - r₁) * (1 - r₂) < 0 := by have h := hfact 1; linarith
  rcases mul_neg_iff.mp heval1 with ⟨_, h1_neg⟩ | ⟨h1_neg, _⟩
  · have hgt2 : 1 < r₂ := sub_neg.mp h1_neg
    exact Or.inr ⟨hgt2, (quadratic_root_lt_one_and_abs_lt_one_iff_of_gt_one
      (fun x ↦ by rw [hfact x, mul_comm]) h1 hgt2).2⟩
  · have hgt1 : 1 < r₁ := sub_neg.mp h1_neg
    exact Or.inl ⟨hgt1, (quadratic_root_lt_one_and_abs_lt_one_iff_of_gt_one hfact h1 hgt1).2⟩

/-- Whenever $1 + B + C < 0$, the real quadratic $x^2 + B x + C$ factors over $\mathbb{R}$ with
a root $r_1 > 1$. -/
theorem exists_roots_quadratic_of_eval_one_neg {B C : ℝ} (h1 : 1 + B + C < 0) :
    ∃ r₁ r₂ : ℝ, (∀ x : ℝ, x ^ 2 + B * x + C = (x - r₁) * (x - r₂)) ∧ 1 < r₁ := by
  have hdisc : 0 < B ^ 2 - 4 * C := by nlinarith [sq_nonneg (B + 2)]
  let d : ℝ := Real.sqrt (B ^ 2 - 4 * C)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_sq : d ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hdisc.le
  refine ⟨(-B + d) / 2, (-B - d) / 2, fun x ↦ ?_, ?_⟩
  · linear_combination (1 / 4 : ℝ) * hd_sq
  · have hd2 : (B + 2) ^ 2 < d ^ 2 := by rw [hd_sq]; linarith
    have hlt_d : B + 2 < d := by
      by_cases hB : B + 2 < 0
      · exact hB.trans hd_pos
      · have hB0 : 0 ≤ B + 2 := not_lt.mp hB
        have hprod : (d - (B + 2)) * (d + (B + 2)) > 0 := by linarith
        linarith [(mul_pos_iff_of_pos_right (by linarith : 0 < d + (B + 2))).mp hprod]
    linarith

/-- Two-dimensional trace-determinant saddle criterion: for $A \in M_2(\mathbb{R})$, if
$1 - \mathrm{tr}(A) + \det(A) < 0$, then $A$ is a discrete-time saddle if and only if
$1 + \mathrm{tr}(A) + \det(A) > 0$. -/
theorem twoD_isDiscreteSaddle_of_trace_det_lt (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : 1 - A.trace + A.det < 0) :
    IsDiscreteSaddle (Matrix.toLin' A) ↔ 0 < 1 + A.trace + A.det := by
  have hchar : A.charpoly =
      Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
    rw [Matrix.det_fin_two]; ring
  obtain ⟨r₁, r₂, hfact, hr1⟩ := exists_roots_quadratic_of_eval_one_neg (B := -A.trace)
    (C := A.det) (by linarith)
  have hr2 := (quadratic_root_lt_one_and_abs_lt_one_iff_of_gt_one hfact (by linarith) hr1)
  have hspec : ∀ z : ℂ, z ∈ complexifiedSpectrum (Matrix.toLin' A) ↔
      z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := fun z ↦ by
    rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]
    have hpoly : (Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det :
        Polynomial ℝ) = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) :=
      Polynomial.funext fun t ↦ by simpa [sub_eq_add_neg, neg_mul] using hfact t
    rw [hpoly, map_mul, mul_eq_zero, map_sub, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_C, Complex.coe_algebraMap, sub_eq_zero, sub_eq_zero]
  have hnorm1 : ‖(r₁ : ℂ)‖ ≠ 1 ∧ 1 < ‖(r₁ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr1.le)]
    exact ⟨hr1.ne', hr1⟩
  constructor
  · rintro ⟨hhyp, ⟨z, hz, hzlt⟩, _⟩
    rcases (hspec z).mp hz with rfl | rfl
    · exfalso; linarith [hnorm1.2]
    · rw [Complex.norm_real, Real.norm_eq_abs] at hzlt
      have hpos := hr2.2.mp hzlt
      linarith
  · intro hpos
    have hr2_abs : |r₂| < 1 := hr2.2.mpr (by linarith)
    have hr2_norm : ‖(r₂ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    refine ⟨fun z hz ↦ ?_, ⟨(r₂ : ℂ), (hspec _).mpr (Or.inr rfl), hr2_norm⟩,
      ⟨(r₁ : ℂ), (hspec _).mpr (Or.inl rfl), hnorm1.2⟩⟩
    rcases (hspec z).mp hz with rfl | rfl
    · exact hnorm1.1
    · exact hr2_norm.ne

private lemma twoD_trace_det_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
  rw [Matrix.det_fin_two]; ring

/-- Two-dimensional trace-determinant nonhyperbolic criterion: for $A \in M_2(\mathbb{R})$, if
$1 - \mathrm{tr}(A) + \det(A) < 0$, then $A$ is discrete-time nonhyperbolic if and only if
$1 + \mathrm{tr}(A) + \det(A) = 0$. -/
theorem twoD_isDiscreteNonhyperbolic_of_trace_det_lt (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : 1 - A.trace + A.det < 0) :
    IsDiscreteNonhyperbolic (Matrix.toLin' A) ↔ 1 + A.trace + A.det = 0 := by
  obtain ⟨r₁, r₂, hfact, hr1⟩ := exists_roots_quadratic_of_eval_one_neg (B := -A.trace)
    (C := A.det) (by linarith)
  have hr2 := quadratic_root_lt_one_and_abs_lt_one_iff_of_gt_one hfact (by linarith) hr1
  have hchar := twoD_trace_det_charpoly_eq A
  have hspec : ∀ z : ℂ, z ∈ complexifiedSpectrum (Matrix.toLin' A) ↔
      z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := fun z ↦ by
    rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]
    have hpoly : (Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det :
        Polynomial ℝ) = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) :=
      Polynomial.funext fun t ↦ by simpa [sub_eq_add_neg, neg_mul] using hfact t
    rw [hpoly, map_mul, mul_eq_zero, map_sub, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_C, Complex.coe_algebraMap, sub_eq_zero, sub_eq_zero]
  have hm1 : 1 + A.trace + A.det = (1 + r₁) * (1 + r₂) := by
    have hf := hfact (-1); linarith
  have hr1_p : 0 < 1 + r₁ := by linarith
  constructor
  · rintro ⟨z, hz, hnorm⟩
    rcases (hspec z).mp hz with rfl | rfl
    · rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr1.le)] at hnorm
      linarith
    · rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
      rcases eq_or_eq_neg_of_abs_eq hnorm with r2_eq | r2_eq
      · linarith [hr2.1]
      · rw [hm1, r2_eq]; ring
  · intro heq0
    have hr2_eq : r₂ = -1 := by
      have hmul : (1 + r₁) * (1 + r₂) = 0 := hm1 ▸ heq0
      linarith [(mul_eq_zero.mp hmul).resolve_left hr1_p.ne']
    refine ⟨((-1 : ℝ) : ℂ), (hspec _).mpr (Or.inr (by rw [hr2_eq])), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num

/-- Two-dimensional trace-determinant repelling criterion: for $A \in M_2(\mathbb{R})$, if
$1 - \mathrm{tr}(A) + \det(A) < 0$, then $A$ is discrete-time repelling if and only if
$1 + \mathrm{tr}(A) + \det(A) < 0$. -/
theorem twoD_isDiscreteRepelling_of_trace_det_lt (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : 1 - A.trace + A.det < 0) :
    IsDiscreteRepelling (Matrix.toLin' A) ↔ 1 + A.trace + A.det < 0 := by
  have hsad := twoD_isDiscreteSaddle_of_trace_det_lt A h1
  have hnh := twoD_isDiscreteNonhyperbolic_of_trace_det_lt A h1
  constructor
  · intro hrep
    have hnot_nh := hrep.not_isDiscreteNonhyperbolic
    have hnot_sad : ¬ IsDiscreteSaddle (Matrix.toLin' A) := fun hs ↦ hs.not_isDiscreteRepelling hrep
    have hne0 : 1 + A.trace + A.det ≠ 0 := fun h ↦ hnot_nh (hnh.mpr h)
    have hnpos : ¬ 0 < 1 + A.trace + A.det := fun h ↦ hnot_sad (hsad.mpr h)
    exact lt_of_le_of_ne (not_lt.mp hnpos) hne0
  · intro hneg
    rcases isDiscreteAttracting_or_repelling_or_saddle_or_nonhyperbolic (Matrix.toLin' A) with
        ha | hr | hs | hn
    · exfalso
      obtain ⟨r₁, _, hfact, hr1⟩ := exists_roots_quadratic_of_eval_one_neg (B := -A.trace)
        (C := A.det) (by linarith)
      have hchar := twoD_trace_det_charpoly_eq A
      have hmem : (r₁ : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' A) := by
        rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]
        have hpoly : (Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det :
            Polynomial ℝ) = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C _) :=
          Polynomial.funext fun t ↦ by simpa [sub_eq_add_neg, neg_mul] using hfact t
        rw [hpoly, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Complex.coe_algebraMap, sub_self, zero_mul]
      have hnorm := ha (r₁ : ℂ) hmem
      rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr1.le)] at hnorm
      linarith
    · exact hr
    · exfalso; linarith [hsad.mp hs]
    · exfalso; linarith [hnh.mp hn]

end QuadraticRoots

/-! ### Section 5: Concrete planar fixed-point witnesses -/

section Witnesses

private lemma isFixedPt_zero_smul (c : ℝ) :
    Function.IsFixedPt (fun x : Fin 2 → ℝ ↦ c • x) 0 := by
  simp [Function.IsFixedPt]

private lemma complexifiedSpectrum_fderiv_smul_zero (c : ℝ) :
    complexifiedSpectrum (fderiv ℝ (fun x : Fin 2 → ℝ ↦ c • x) 0).toLinearMap = {(c : ℂ)} := by
  have hf : HasFDerivAt (fun x : Fin 2 → ℝ ↦ c • x)
      (c • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 :=
    (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).hasFDerivAt.const_smul c
  have hlin : (fderiv ℝ (fun x : Fin 2 → ℝ ↦ c • x) 0).toLinearMap =
      Matrix.toLin' (Matrix.diagonal fun _ : Fin 2 ↦ c) := by
    rw [hf.fderiv]
    ext x i
    simp [Matrix.mulVec_diagonal]
  rw [hlin]
  ext z
  simp only [mem_complexifiedSpectrum_toLin'_diagonal_iff, Set.mem_singleton_iff, exists_const,
    eq_comm]

private lemma norm_half_complex : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]

private lemma norm_one_complex : ‖(1 : ℂ)‖ = 1 := by
  simpa using Complex.norm_natCast 1

/-- On $\mathbb{R}^2$, $x \mapsto \frac{1}{2} x$ has a discrete-time attracting fixed point at
$0$. -/
theorem isDiscreteAttractingPt_halfScale :
    IsDiscreteAttractingPt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) 0 := by
  refine ⟨isFixedPt_zero_smul _, differentiableAt_id.const_smul (1 / 2 : ℝ), ?_⟩
  intro z hz
  rw [complexifiedSpectrum_fderiv_smul_zero, Set.mem_singleton_iff] at hz
  rw [hz, Complex.norm_of_nonneg (by norm_num)]; norm_num

/-- The contraction $x \mapsto \frac{1}{2} x$ on $\mathbb{R}^2$ is not repelling at $0$. -/
theorem not_isDiscreteRepellingPt_halfScale :
    ¬ IsDiscreteRepellingPt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) 0 :=
  isDiscreteAttractingPt_halfScale.not_isDiscreteRepellingPt

/-- The contraction $x \mapsto \frac{1}{2} x$ on $\mathbb{R}^2$ is not a saddle at $0$. -/
theorem not_isDiscreteSaddlePt_halfScale :
    ¬ IsDiscreteSaddlePt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) 0 :=
  fun hs ↦ hs.not_isDiscreteAttractingPt isDiscreteAttractingPt_halfScale

/-- The contraction $x \mapsto \frac{1}{2} x$ on $\mathbb{R}^2$ is not nonhyperbolic at $0$. -/
theorem not_isDiscreteNonhyperbolicPt_halfScale :
    ¬ IsDiscreteNonhyperbolicPt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) 0 :=
  isDiscreteAttractingPt_halfScale.not_isDiscreteNonhyperbolicPt

/-- On $\mathbb{R}^2$, $x \mapsto 2 x$ has a discrete-time repelling fixed point at $0$. -/
theorem isDiscreteRepellingPt_doubleScale :
    IsDiscreteRepellingPt (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) 0 := by
  refine ⟨isFixedPt_zero_smul _, differentiableAt_id.const_smul (2 : ℝ), ?_⟩
  intro z hz
  rw [complexifiedSpectrum_fderiv_smul_zero, Set.mem_singleton_iff] at hz
  rw [hz, Complex.norm_of_nonneg (by norm_num)]; norm_num

/-- The expansion $x \mapsto 2 x$ on $\mathbb{R}^2$ is not attracting at $0$. -/
theorem not_isDiscreteAttractingPt_doubleScale :
    ¬ IsDiscreteAttractingPt (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) 0 :=
  fun ha ↦ ha.not_isDiscreteRepellingPt isDiscreteRepellingPt_doubleScale

/-- The expansion $x \mapsto 2 x$ on $\mathbb{R}^2$ is not a saddle at $0$. -/
theorem not_isDiscreteSaddlePt_doubleScale :
    ¬ IsDiscreteSaddlePt (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) 0 :=
  fun hs ↦ hs.not_isDiscreteRepellingPt isDiscreteRepellingPt_doubleScale

/-- The expansion $x \mapsto 2 x$ on $\mathbb{R}^2$ is not nonhyperbolic at $0$. -/
theorem not_isDiscreteNonhyperbolicPt_doubleScale :
    ¬ IsDiscreteNonhyperbolicPt (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) 0 :=
  isDiscreteRepellingPt_doubleScale.not_isDiscreteNonhyperbolicPt

private noncomputable def diagTwoHalfMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 / 2

private lemma hasFDerivAt_diagTwoHalf :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ fun i ↦ (if i = 0 then (2 : ℝ) else 1 / 2) * x i)
      (Matrix.toLin' diagTwoHalfMat).toContinuousLinearMap 0 := by
  have heq : (fun x : Fin 2 → ℝ ↦ fun i ↦ (if i = 0 then (2 : ℝ) else 1 / 2) * x i) =
      (Matrix.toLin' diagTwoHalfMat).toContinuousLinearMap := by
    ext x i; simp [diagTwoHalfMat, Matrix.mulVec_diagonal]
  rw [heq]
  exact (Matrix.toLin' diagTwoHalfMat).toContinuousLinearMap.hasFDerivAt

private lemma complexifiedSpectrum_diagTwoHalfMat :
    complexifiedSpectrum (Matrix.toLin' diagTwoHalfMat) = {(2 : ℂ), (1 / 2 : ℂ)} := by
  ext z
  simp only [diagTwoHalfMat, mem_complexifiedSpectrum_toLin'_diagonal_iff, Fin.exists_fin_two,
    Fin.isValue, ↓reduceIte, one_ne_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num; tauto

private lemma isDiscreteSaddle_toLin'_diagTwoHalfMat :
    IsDiscreteSaddle (Matrix.toLin' diagTwoHalfMat) := by
  refine ⟨?_, ⟨(1 / 2 : ℂ), ?_, ?_⟩, ⟨(2 : ℂ), ?_, ?_⟩⟩
  · intro z hz
    rw [complexifiedSpectrum_diagTwoHalfMat] at hz
    rcases hz with rfl | rfl
    · rw [Complex.norm_two]; norm_num
    · rw [norm_half_complex]; norm_num
  · rw [complexifiedSpectrum_diagTwoHalfMat]; simp
  · rw [norm_half_complex]; norm_num
  · rw [complexifiedSpectrum_diagTwoHalfMat]; simp
  · rw [Complex.norm_two]; norm_num

/-- On $\mathbb{R}^2$, $(x_0, x_1) \mapsto (2 x_0, \frac{1}{2} x_1)$ has a discrete-time saddle
fixed point at $0$. -/
theorem isDiscreteSaddlePt_diagTwoHalf :
    IsDiscreteSaddlePt
      (fun x : Fin 2 → ℝ ↦ fun i ↦ (if i = 0 then (2 : ℝ) else 1 / 2) * x i) 0 := by
  refine ⟨funext fun i ↦ by simp, hasFDerivAt_diagTwoHalf.differentiableAt, ?_⟩
  rw [hasFDerivAt_diagTwoHalf.fderiv]
  exact isDiscreteSaddle_toLin'_diagTwoHalfMat

/-- The diagonal map $(x_0, x_1) \mapsto (2 x_0, \frac{1}{2} x_1)$ is not attracting at $0$. -/
theorem not_isDiscreteAttractingPt_diagTwoHalf : ¬ IsDiscreteAttractingPt
    (fun x : Fin 2 → ℝ ↦ fun i ↦ (if i = 0 then (2 : ℝ) else 1 / 2) * x i) 0 :=
  fun ha ↦ isDiscreteSaddlePt_diagTwoHalf.not_isDiscreteAttractingPt ha

/-- The diagonal map $(x_0, x_1) \mapsto (2 x_0, \frac{1}{2} x_1)$ is not repelling at $0$. -/
theorem not_isDiscreteRepellingPt_diagTwoHalf : ¬ IsDiscreteRepellingPt
    (fun x : Fin 2 → ℝ ↦ fun i ↦ (if i = 0 then (2 : ℝ) else 1 / 2) * x i) 0 :=
  fun hr ↦ isDiscreteSaddlePt_diagTwoHalf.not_isDiscreteRepellingPt hr

/-- The diagonal map $(x_0, x_1) \mapsto (2 x_0, \frac{1}{2} x_1)$ is not nonhyperbolic at $0$. -/
theorem not_isDiscreteNonhyperbolicPt_diagTwoHalf : ¬ IsDiscreteNonhyperbolicPt
    (fun x : Fin 2 → ℝ ↦ fun i ↦ (if i = 0 then (2 : ℝ) else 1 / 2) * x i) 0 :=
  isDiscreteSaddlePt_diagTwoHalf.not_isDiscreteNonhyperbolicPt

/-- On $\mathbb{R}^2$, $x \mapsto 1 \cdot x$ has a discrete-time nonhyperbolic fixed point at
$0$. -/
theorem isDiscreteNonhyperbolicPt_unitScale :
    IsDiscreteNonhyperbolicPt (fun x : Fin 2 → ℝ ↦ (1 : ℝ) • x) 0 := by
  refine ⟨isFixedPt_zero_smul _, differentiableAt_id.const_smul (1 : ℝ), (1 : ℂ), ?_,
    norm_one_complex⟩
  rw [complexifiedSpectrum_fderiv_smul_zero]; simp

/-- The identity scaling $x \mapsto 1 \cdot x$ on $\mathbb{R}^2$ is not hyperbolic at $0$. -/
theorem not_isDiscreteHyperbolicPt_unitScale :
    ¬ IsDiscreteHyperbolicPt (fun x : Fin 2 → ℝ ↦ (1 : ℝ) • x) 0 :=
  fun hh ↦ hh.not_isDiscreteNonhyperbolicPt isDiscreteNonhyperbolicPt_unitScale

/-- The identity scaling $x \mapsto 1 \cdot x$ on $\mathbb{R}^2$ is not attracting at $0$. -/
theorem not_isDiscreteAttractingPt_unitScale :
    ¬ IsDiscreteAttractingPt (fun x : Fin 2 → ℝ ↦ (1 : ℝ) • x) 0 :=
  fun ha ↦ ha.not_isDiscreteNonhyperbolicPt isDiscreteNonhyperbolicPt_unitScale

/-- The identity scaling $x \mapsto 1 \cdot x$ on $\mathbb{R}^2$ is not repelling at $0$. -/
theorem not_isDiscreteRepellingPt_unitScale :
    ¬ IsDiscreteRepellingPt (fun x : Fin 2 → ℝ ↦ (1 : ℝ) • x) 0 :=
  fun hr ↦ hr.not_isDiscreteNonhyperbolicPt isDiscreteNonhyperbolicPt_unitScale

/-- The identity scaling $x \mapsto 1 \cdot x$ on $\mathbb{R}^2$ is not a saddle at $0$. -/
theorem not_isDiscreteSaddlePt_unitScale :
    ¬ IsDiscreteSaddlePt (fun x : Fin 2 → ℝ ↦ (1 : ℝ) • x) 0 :=
  fun hs ↦ hs.not_isDiscreteNonhyperbolicPt isDiscreteNonhyperbolicPt_unitScale

/-- Nonlinear planar witness: $(x_0, x_1) \mapsto (2 x_0 + x_1^2, \frac{1}{2} x_1)$ has a
discrete-time saddle fixed point at $0$. -/
theorem isDiscreteSaddlePt_nonlinearSaddle :
    IsDiscreteSaddlePt (fun x : Fin 2 → ℝ ↦
      fun i ↦ if i = 0 then 2 * x 0 + x 1 ^ 2 else (1 / 2 : ℝ) * x 1) 0 := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
    if i = 0 then 2 * x 0 + x 1 ^ 2 else (1 / 2 : ℝ) * x 1
  let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then x 1 ^ 2 else 0
  have hQ : HasFDerivAt Q (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)).hasFDerivAt
      (x := (0 : Fin 2 → ℝ))
    have hsq : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
      simpa [pow_two] using h1.fun_mul h1
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_
    fin_cases i
    · simpa [Q] using hsq
    · simpa [Q] using hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)
  have hF_eq : F = fun x ↦ (Matrix.toLin' diagTwoHalfMat).toContinuousLinearMap x + Q x := by
    ext x i
    fin_cases i <;> simp [F, Q, diagTwoHalfMat, Matrix.mulVec_diagonal]
  have hF : HasFDerivAt F (Matrix.toLin' diagTwoHalfMat).toContinuousLinearMap 0 := by
    rw [hF_eq]; simpa using (Matrix.toLin' diagTwoHalfMat).toContinuousLinearMap.hasFDerivAt.add hQ
  refine ⟨funext fun i ↦ by fin_cases i <;> simp, hF.differentiableAt, ?_⟩
  rw [hF.fderiv]
  exact isDiscreteSaddle_toLin'_diagTwoHalfMat

/-- Upper-triangular planar attracting matrix `[[1/2, 1], [0, 1/3]]`. -/
theorem isDiscreteAttracting_attUpperTriMat :
    IsDiscreteAttracting (Matrix.toLin' (Matrix.of ![![(1 / 2 : ℝ), 1], ![0, 1 / 3]])) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1], ![0, 1 / 3]]
  intro z hz
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hz
  have hchar : A.charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) * (Polynomial.X - Polynomial.C (1 / 3 : ℝ)) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [A]
  rw [hchar, map_mul, mul_eq_zero, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C, Complex.coe_algebraMap, sub_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;>
    · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num

/-- Diagonal planar repelling matrix `diag(2, -3)`. -/
theorem isDiscreteRepelling_repDiagMat :
    IsDiscreteRepelling (Matrix.toLin' (Matrix.diagonal ![2, (-3 : ℝ)])) := by
  intro z hz
  rw [mem_complexifiedSpectrum_toLin'_diagonal_iff] at hz
  rcases hz with ⟨i, rfl⟩
  fin_cases i <;>
    · rw [Complex.norm_real, Real.norm_eq_abs]; norm_num

/-- Golden-mean planar saddle matrix `[[1, 1], [1, 0]]`. -/
theorem isDiscreteSaddle_goldenMeanMat :
    IsDiscreteSaddle (Matrix.toLin' (Matrix.of ![![(1 : ℝ), 1], ![1, 0]])) := by
  refine (twoD_isDiscreteSaddle_of_trace_det_lt _ ?_).mpr ?_ <;>
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Quarter-turn rotation matrix `[[0, -1], [1, 0]]`: nonhyperbolic with spectrum `{I, -I}` and no
real eigenvalues. -/
theorem isDiscreteNonhyperbolic_rotQuarterMat :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    IsDiscreteNonhyperbolic (Matrix.toLin' R) ∧
      complexifiedSpectrum (Matrix.toLin' R) = {Complex.I, -Complex.I} ∧
      ∀ r : ℝ, (r : ℂ) ∉ complexifiedSpectrum (Matrix.toLin' R) := by
  intro R
  have hchar : R.charpoly = Polynomial.X ^ 2 + 1 := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [R]; ring
  have hspec : complexifiedSpectrum (Matrix.toLin' R) = {Complex.I, -Complex.I} := by
    ext z
    simp only [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar, map_add, map_pow,
      map_one, Polynomial.aeval_X, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) by
      calc z ^ 2 + 1 = z ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
        _ = (z - Complex.I) * (z + Complex.I) := by ring]
    rw [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  refine ⟨⟨Complex.I, hspec ▸ Set.mem_insert _ _, Complex.norm_I⟩, hspec, fun r hr ↦ ?_⟩
  rw [hspec] at hr
  rcases hr with hr | hr <;> have him := congrArg Complex.im hr <;> simp at him

/-- Diagonal planar nonhyperbolic matrix `diag(1, 1/2)`. -/
theorem isDiscreteNonhyperbolic_diagOneHalfMat :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    IsDiscreteNonhyperbolic (Matrix.toLin' A) ∧
      complexifiedSpectrum (Matrix.toLin' A) = {(1 : ℂ), ((1 / 2 : ℝ) : ℂ)} := by
  intro A
  have hspec : complexifiedSpectrum (Matrix.toLin' A) = {(1 : ℂ), ((1 / 2 : ℝ) : ℂ)} := by
    ext z
    simp only [A, mem_complexifiedSpectrum_toLin'_diagonal_iff, Fin.exists_fin_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num; tauto
  refine ⟨⟨1, hspec ▸ Set.mem_insert _ _, norm_one_complex⟩, hspec⟩

end Witnesses

end Dynamics
