module

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Combinatorics.Matroid.Flat
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# Lorentzian Quadratic Forms, Multivariate Hessians, and Matroid Basis Polynomials
This module develops Lorentzian inertia bounds for quadratic forms and matrices, iterated partial
derivatives, polynomial and scalar Hessians, Euler's homogeneous differential identities, bivariate
ultra-log-concavity equivalence, and matroid basis-generating polynomials.

## Main declarations
- `QuadraticForm.HasLorentzianBound`, `Matrix.HasLorentzianSignature`,
  `Matrix.IsStrictlyLorentzian`.
- `MvPolynomial.iterPDeriv`, `MvPolynomial.hessianMatrix`, `MvPolynomial.scalarHessian`,
  `MvPolynomial.HasLorentzianQuadDerivs`, `MvPolynomial.bivarHomogenize`.
- `Matroid.basisGenPoly`.
- `QuadraticForm.hasLorentzianBound_iff_exists_ker`,
  `QuadraticForm.hasLorentzianBound_iff_exists_submodule`,
  `QuadraticForm.sigPos_eq_one_of_pos_of_nonpos_orthogonal`,
  `Matrix.hasLorentzianSignature_fin2_iff`.
- `MvPolynomial.sum_X_mul_X_mul_pderiv_pderiv_eq`,
  `MvPolynomial.coeff_bivarHomogenize_pair`, `MvPolynomial.mem_support_bivarHomogenize_iff`,
  `MvPolynomial.hasLorentzianQuadDerivs_bivarHomogenize_iff`.
- `Matroid.basisGenPoly_isHomogeneous`, `Matroid.pderiv_basisGenPoly_of_isNonloop`,
  `Matroid.eval₂_zero_basisGenPoly_of_not_isColoop`,
  `Matroid.sigPos_scalarHessian_basisGenPoly_eq_one`,
  `Matroid.hasLorentzianSignature_scalarHessian_basisGenPoly`.

## References

* Hamilton Sawczuk, Edinah Gnang, *Two Proofs of the Hamiltonian Cycle Identity*,
  arXiv:2510.02473 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset QuadraticMap

/-! ### 1. Lorentzian Quadratic Forms and Symmetric Matrices -/

namespace QuadraticForm

/-- A quadratic form $Q$ has Lorentzian signature bound if $\mathrm{sig}_+(Q) \le 1$. -/
def HasLorentzianBound {K V : Type*} [CommRing K] [LinearOrder K] [AddCommGroup V] [Module K V]
    (Q : _root_.QuadraticForm K V) : Prop := sigPos Q ≤ 1

/-- Definitional unfolding of `QuadraticForm.HasLorentzianBound`. -/
lemma hasLorentzianBound_def {K V : Type*} [CommRing K] [LinearOrder K] [AddCommGroup V]
    [Module K V] (Q : _root_.QuadraticForm K V) : Q.HasLorentzianBound = (sigPos Q ≤ 1) := rfl

/-- Characterization of `QuadraticForm.HasLorentzianBound` as $\mathrm{sig}_+(Q) \le 1$. -/
@[simp, grind =]
lemma hasLorentzianBound_iff {K V : Type*} [CommRing K] [LinearOrder K] [AddCommGroup V]
    [Module K V] {Q : _root_.QuadraticForm K V} : Q.HasLorentzianBound ↔ sigPos Q ≤ 1 := Iff.rfl

section Criteria
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- **Codimension-One Negative-Semidefinite Hyperplane Criterion**: on a finite-dimensional vector
space $V$ over a linearly ordered field $K$, $\mathrm{sig}_+(Q) \le 1$ holds iff $Q$ is nonpositive
on the kernel of some linear functional $\varphi : V \to_K K$. -/
theorem hasLorentzianBound_iff_exists_ker {Q : _root_.QuadraticForm K V} :
    Q.HasLorentzianBound ↔ ∃ φ : V →ₗ[K] K, ∀ w ∈ LinearMap.ker φ, Q w ≤ 0 := by
  classical
  rw [hasLorentzianBound_iff]; refine ⟨fun hle ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    have hcard : {i : Fin (Module.finrank K V) | 0 < w i}.ncard ≤ 1 := by
      rwa [← QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
    by_cases hne : {i : Fin (Module.finrank K V) | 0 < w i}.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have honly : ∀ i, 0 < w i → i = i₀ := fun i hi ↦ by
        by_contra hne_i
        have hsub : ({i, i₀} : Set _) ⊆ {j | 0 < w j} := by rintro x (rfl | rfl) <;> assumption
        have h2 := (Set.ncard_pair hne_i).symm.trans_le (Set.ncard_le_ncard hsub); omega
      refine ⟨(LinearMap.proj i₀).comp e.toLinearEquiv.toLinearMap, fun v hv ↦ ?_⟩
      rw [← e.map_app, weightedSumSquares_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; have hv0 : e v i = 0 := hv; simp [hv0]
      · exact smul_nonpos_of_nonpos_of_nonneg (not_lt.mp fun hp ↦ hi (honly i hp))
          (mul_self_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne; refine ⟨0, fun v _ ↦ ?_⟩
      rw [← e.map_app, weightedSumSquares_apply]
      exact Finset.sum_nonpos fun i _ ↦ smul_nonpos_of_nonpos_of_nonneg
        (not_lt.mp fun hp ↦ Set.notMem_empty i (hne ▸ hp)) (mul_self_nonneg _)
  · have hdim := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank K (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    have hsig := QuadraticForm.sigPos_add_finrank_le_of_nonpos hφ; omega

/-- **Codimension-One Negative-Semidefinite Subspace Criterion**: on a finite-dimensional vector
space $V$ over a linearly ordered field $K$, $\mathrm{sig}_+(Q) \le 1$ holds iff there exists a
subspace $W \le V$ with $\dim_K(V) \le \dim_K(W) + 1$ on which $Q$ is nonpositive. -/
theorem hasLorentzianBound_iff_exists_submodule {Q : _root_.QuadraticForm K V} :
    Q.HasLorentzianBound ↔
      ∃ W : Submodule K V, Module.finrank K V ≤ Module.finrank K W + 1 ∧ ∀ w ∈ W, Q w ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨W, hdim, hW⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := hasLorentzianBound_iff_exists_ker.mp h
    have hd := LinearMap.finrank_range_add_finrank_ker φ
    have hr : Module.finrank K (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    exact ⟨LinearMap.ker φ, by omega, hφ⟩
  · rw [hasLorentzianBound_iff]
    have hsig := QuadraticForm.sigPos_add_finrank_le_of_nonpos hW; omega

private lemma one_le_sigPos_of_pos (Q : _root_.QuadraticForm K V) {v₀ : V} (hv₀ : 0 < Q v₀) :
    1 ≤ sigPos Q := by
  have hv0_ne : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  rw [← finrank_span_singleton (K := K) hv0_ne]
  refine le_sigPos_of_posDef Q fun ⟨x, hx⟩ hx0 ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hc : c ≠ 0 := by rintro rfl; exact hx0 (by simp)
  rw [QuadraticMap.restrict_apply, Q.map_smul, smul_eq_mul]
  exact mul_pos (mul_self_pos.mpr hc) hv₀

/-- If $Q(v_0) > 0$ and $Q$ is nonpositive on $(K v_0)^\perp$, then $\mathrm{sig}_+(Q) = 1$. -/
theorem sigPos_eq_one_of_pos_of_nonpos_orthogonal {Q : _root_.QuadraticForm K V} {v₀ : V}
    (hv₀ : 0 < Q v₀)
    (horth : ∀ w ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (K ∙ v₀), Q w ≤ 0) :
    sigPos Q = 1 := by
  have hunit : IsUnit (Q.polarBilin v₀ v₀) := by
    rw [polarBilin_apply_apply, polar_self, two_nsmul]; exact (add_pos hv₀ hv₀).ne'.isUnit
  have hcompl := LinearMap.BilinForm.isCompl_span_singleton_orthogonal_of_isUnit
    Q.polarBilin v₀ hunit
  have hv0_ne : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  have hdim := Submodule.finrank_add_eq_of_isCompl hcompl
  have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos horth
  have hge := one_le_sigPos_of_pos Q hv₀
  rw [finrank_span_singleton hv0_ne] at hdim; omega
end Criteria

/-- Non-vacuity witness for `QuadraticForm.HasLorentzianBound` on a nontrivial carrier. -/
theorem exists_nontrivial_hasLorentzianBound :
    ∃ Q : _root_.QuadraticForm ℚ (Fin 2 → ℚ), Nontrivial (Fin 2 → ℚ) ∧ Q.HasLorentzianBound :=
  ⟨0, inferInstance, hasLorentzianBound_iff.mpr <|
    ((forall_nonpos_iff_sigPos_eq_zero _).mp fun _ ↦ le_rfl).trans_le (Nat.zero_le 1)⟩

/-- Non-tautology witness for `QuadraticForm.HasLorentzianBound` on a nontrivial carrier. -/
theorem exists_nontrivial_not_hasLorentzianBound :
    ∃ Q : _root_.QuadraticForm ℚ (Fin 2 → ℚ), Nontrivial (Fin 2 → ℚ) ∧ ¬ Q.HasLorentzianBound := by
  refine ⟨weightedSumSquares ℚ (fun _ : Fin 2 ↦ (1 : ℚ)), inferInstance, ?_⟩
  rw [hasLorentzianBound_iff, sigPos_weightedSumSquares,
    show ({i : Fin 2 | 0 < (1 : ℚ)} : Set (Fin 2)) = Set.univ by ext; simp,
    Set.ncard_univ, Nat.card_fin]; decide
end QuadraticForm

namespace Matrix
section LorentzianSignature
variable {K I : Type*} [Field K] [LinearOrder K] [Fintype I]
/-- A square matrix $H \in M_I(K)$ has Lorentzian signature bound if $\mathrm{sig}_+(Q_H) \le 1$. -/
def HasLorentzianSignature (H : Matrix I I K) : Prop :=
  have := Classical.decEq I; _root_.sigPos H.toQuadraticForm' ≤ 1

/-- Definitional unfolding of `Matrix.HasLorentzianSignature`. -/
lemma hasLorentzianSignature_def [DecidableEq I] (H : Matrix I I K) :
    H.HasLorentzianSignature = (_root_.sigPos H.toQuadraticForm' ≤ 1) := by
  rw [HasLorentzianSignature, Subsingleton.elim (Classical.decEq I) ‹DecidableEq I›]

/-- Characterization of `Matrix.HasLorentzianSignature` as $\mathrm{sig}_+(Q_H) \le 1$. -/
@[simp, grind =]
lemma hasLorentzianSignature_iff [DecidableEq I] {H : Matrix I I K} :
    H.HasLorentzianSignature ↔ _root_.sigPos H.toQuadraticForm' ≤ 1 := by
  rw [hasLorentzianSignature_def]

/-- A square matrix $H \in M_I(K)$ is strictly Lorentzian if $\mathrm{sig}_+(Q_H) = 1$ and
$\mathrm{sig}_-(Q_H) + 1 = |I|$. -/
def IsStrictlyLorentzian (H : Matrix I I K) : Prop :=
  have := Classical.decEq I
  _root_.sigPos H.toQuadraticForm' = 1 ∧ _root_.sigNeg H.toQuadraticForm' + 1 = Fintype.card I

/-- Definitional unfolding of `Matrix.IsStrictlyLorentzian`. -/
lemma isStrictlyLorentzian_def [DecidableEq I] (H : Matrix I I K) :
    H.IsStrictlyLorentzian = (_root_.sigPos H.toQuadraticForm' = 1 ∧
      _root_.sigNeg H.toQuadraticForm' + 1 = Fintype.card I) := by
  rw [IsStrictlyLorentzian, Subsingleton.elim (Classical.decEq I) ‹DecidableEq I›]

/-- Characterization of `Matrix.IsStrictlyLorentzian` by its positive and negative inertia. -/
@[simp, grind =]
lemma isStrictlyLorentzian_iff [DecidableEq I] {H : Matrix I I K} :
    H.IsStrictlyLorentzian ↔ _root_.sigPos H.toQuadraticForm' = 1 ∧
      _root_.sigNeg H.toQuadraticForm' + 1 = Fintype.card I := by rw [isStrictlyLorentzian_def]

/-- Every strictly Lorentzian matrix has Lorentzian signature bound. -/
theorem IsStrictlyLorentzian.hasLorentzianSignature {H : Matrix I I K}
    (h : H.IsStrictlyLorentzian) : H.HasLorentzianSignature := by
  classical exact hasLorentzianSignature_iff.mpr (isStrictlyLorentzian_iff.mp h).1.le
end LorentzianSignature

section BinaryLorentzian
private lemma toQuadraticForm'_fin2 {R : Type*} [CommRing R] (a b c : R) (x : Fin 2 → R) :
    (Matrix.of ![![a, b], ![b, c]]).toQuadraticForm' x =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, dotProduct, Fin.sum_univ_two,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Binary $2 \times 2$ Lorentzian Determinant Criterion**: for a symmetric $2 \times 2$ matrix
$H = \begin{pmatrix} a & b \\ b & c \end{pmatrix}$ over a linearly ordered field $K$ with $a, c \ge
0$, $\mathrm{sig}_+(Q_H) \le 1$ holds if and only if $a c \le b^2$. -/
theorem hasLorentzianSignature_fin2_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c : K} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (Matrix.of ![![a, b], ![b, c]]).HasLorentzianSignature ↔ a * c ≤ b ^ 2 := by
  rw [hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff]
  refine ⟨fun hsig ↦ ?_, fun hac ↦ ?_⟩
  · rw [QuadraticForm.hasLorentzianBound_iff] at hsig; by_contra hlt
    have hac : b ^ 2 < a * c := not_le.mp hlt
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [mul_zero] at hac; exact absurd hac (not_lt_of_ge (_root_.sq_nonneg b))
    · have ha_pos : 0 < a := pos_of_mul_pos_left (_root_.sq_nonneg b |>.trans_lt hac) hc_pos.le
      have hposDef : ((Matrix.of ![![a, b], ![b, c]]).toQuadraticForm'.restrict ⊤).PosDef := by
        rintro ⟨x, _⟩ hx0; rw [QuadraticMap.restrict_apply, toQuadraticForm'_fin2]
        refine pos_of_mul_pos_right ?_ ha_pos.le
        rw [show a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) =
          (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 by ring]
        by_cases hx1 : x 1 = 0
        · have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx0 <| Subtype.ext <| funext fun i ↦ by
            fin_cases i <;> assumption
          rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
          exact _root_.sq_pos_of_ne_zero (mul_ne_zero ha_pos.ne' hx0_ne)
        · exact add_pos_of_nonneg_of_pos (_root_.sq_nonneg _)
            (mul_pos (sub_pos.mpr hac) (_root_.sq_pos_of_ne_zero hx1))
      have hle := le_sigPos_of_posDef _ hposDef
      rw [finrank_top, Module.finrank_fin_fun] at hle; omega
  · rw [QuadraticForm.hasLorentzianBound_iff_exists_ker]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · refine ⟨LinearMap.proj 1, fun w hw ↦ ?_⟩
      have hw1 : w 1 = 0 := hw; rw [toQuadraticForm'_fin2, hw1]; ring_nf; exact le_rfl
    · refine ⟨a • LinearMap.proj 0 + b • LinearMap.proj 1, fun w hw ↦ ?_⟩
      have hker : a * w 0 + b * w 1 = 0 := by simpa using hw
      rw [toQuadraticForm'_fin2]; refine nonpos_of_mul_nonpos_right ?_ ha_pos
      rw [show a * (a * w 0 ^ 2 + 2 * b * w 0 * w 1 + c * w 1 ^ 2) =
        (a * w 0 + b * w 1) ^ 2 + (a * c - b ^ 2) * w 1 ^ 2 by ring, hker, zero_pow two_ne_zero,
        zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hac) (_root_.sq_nonneg _)

/-- Positive witness: the hyperbolic plane Gram matrix over $\mathbb{Q}$ is strictly Lorentzian. -/
theorem isStrictlyLorentzian_hyperbolic_rat :
    (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).IsStrictlyLorentzian := by
  rw [isStrictlyLorentzian_iff, Fintype.card_fin]
  let P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![1, -1]]
  have hP : IsUnit P.det := by rw [Matrix.det_fin_two_of]; norm_num
  have hd : P * Matrix.of ![![(0 : ℚ), 1], ![1, 0]] * Pᵀ = Matrix.diagonal ![2, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsig : Matrix.signature (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]) = 0 := by
    rw [Matrix.signature_eq_of_congr_diagonal hP hd, Fin.sum_univ_two]; norm_num
  rw [Matrix.signature_def] at hsig
  have hle1 : _root_.sigPos (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).toQuadraticForm' ≤ 1 := by
    rw [← hasLorentzianSignature_iff, hasLorentzianSignature_fin2_iff le_rfl le_rfl]; norm_num
  have hpos : 0 < (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).toQuadraticForm' ![1, 1] := by
    rw [toQuadraticForm'_fin2]; norm_num
  have hne0 : _root_.sigPos (Matrix.of ![![(0 : ℚ), 1], ![1, 0]]).toQuadraticForm' ≠ 0 := fun h0 ↦
    hpos.not_ge ((QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mpr h0 ![1, 1])
  omega

/-- Negative witness: the $2 \times 2$ identity matrix over $\mathbb{Q}$ is not Lorentzian. -/
theorem not_hasLorentzianSignature_one_rat :
    ¬ (Matrix.of ![![(1 : ℚ), 0], ![0, 1]]).HasLorentzianSignature := by
  rw [hasLorentzianSignature_fin2_iff (by norm_num) (by norm_num)]; norm_num

/-- Non-vacuity witness for `Matrix.HasLorentzianSignature`. -/
theorem exists_nontrivial_hasLorentzianSignature :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ H.HasLorentzianSignature :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], inferInstance,
    isStrictlyLorentzian_hyperbolic_rat.hasLorentzianSignature⟩

/-- Non-tautology witness for `Matrix.HasLorentzianSignature`. -/
theorem exists_nontrivial_not_hasLorentzianSignature :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ ¬ H.HasLorentzianSignature :=
  ⟨Matrix.of ![![1, 0], ![0, 1]], inferInstance, not_hasLorentzianSignature_one_rat⟩

/-- Non-vacuity witness for `Matrix.IsStrictlyLorentzian`. -/
theorem exists_nontrivial_isStrictlyLorentzian :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ H.IsStrictlyLorentzian :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], inferInstance, isStrictlyLorentzian_hyperbolic_rat⟩

/-- Non-tautology witness for `Matrix.IsStrictlyLorentzian`. -/
theorem exists_nontrivial_not_isStrictlyLorentzian :
    ∃ H : Matrix (Fin 2) (Fin 2) ℚ, Nontrivial (Fin 2) ∧ ¬ H.IsStrictlyLorentzian :=
  ⟨Matrix.of ![![1, 0], ![0, 1]], inferInstance,
    fun h ↦ not_hasLorentzianSignature_one_rat h.hasLorentzianSignature⟩
end BinaryLorentzian
end Matrix

/-! ### 2. Iterated Partial Derivatives, Hessians, and Euler's Homogeneous Identity -/

namespace MvPolynomial
/-- Submonoid of $R$-linear endomorphisms of $R[x_i : i \in I]$ generated by $\partial_{x_i}$. -/
noncomputable def pderivSubmonoid (I R : Type*) [CommSemiring R] :
    Submonoid (Module.End R (MvPolynomial I R)) :=
  Submonoid.closure (Set.range fun i : I ↦ (pderiv (R := R) i).toLinearMap)

/-- Any two elements of `pderivSubmonoid` commute. -/
lemma pderivSubmonoid_mul_comm {I R : Type*} [CommSemiring R]
    {a b : Module.End R (MvPolynomial I R)}
    (ha : a ∈ pderivSubmonoid I R) (hb : b ∈ pderivSubmonoid I R) : a * b = b * a :=
  Submonoid.closure_induction₂
    (fun _ _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ hi ▸ hj ▸ LinearMap.ext fun f ↦ pderiv_comm i j f)
    (fun _ _ ↦ by rw [one_mul, mul_one]) (fun _ _ ↦ by rw [mul_one, one_mul])
    (fun _ _ _ _ _ _ hxz hyz ↦ by rw [mul_assoc, hyz, ← mul_assoc, hxz, mul_assoc])
    (fun _ _ _ _ _ _ hzx hzy ↦ by rw [← mul_assoc, hzx, mul_assoc, hzy, ← mul_assoc]) ha hb

/-- Commutative monoid instance on `pderivSubmonoid` induced by `pderiv_comm`. -/
noncomputable instance instCommMonoidPderivSubmonoid (I R : Type*) [CommSemiring R] :
    CommMonoid (pderivSubmonoid I R) where
  mul_comm a b := Subtype.ext (pderivSubmonoid_mul_comm a.property b.property)

section IterPDeriv
variable {I R : Type*} [CommSemiring R]
/-- Each coordinate partial derivation $\partial_{x_i}$ belongs to `pderivSubmonoid`. -/
lemma pderiv_mem_pderivSubmonoid (i : I) :
    (pderiv (R := R) i).toLinearMap ∈ pderivSubmonoid I R := Submonoid.subset_closure ⟨i, rfl⟩

/-- The iterated partial derivative $\partial^\alpha : R[x_i : i \in I] \to_R R[x_i : i \in I]$
associated to a finitely supported multi-index $\alpha : I \to_0 \mathbb{N}$. -/
noncomputable def iterPDeriv (α : I →₀ ℕ) : MvPolynomial I R →ₗ[R] MvPolynomial I R :=
  ((α.prod fun i k ↦ (⟨(pderiv i).toLinearMap, pderiv_mem_pderivSubmonoid i⟩ :
    pderivSubmonoid I R) ^ k) : pderivSubmonoid I R).val

/-- Definitional unfolding of `MvPolynomial.iterPDeriv`. -/
lemma iterPDeriv_def (α : I →₀ ℕ) : iterPDeriv (R := R) α =
    ((α.prod fun i k ↦ (⟨(pderiv i).toLinearMap, pderiv_mem_pderivSubmonoid i⟩ :
      pderivSubmonoid I R) ^ k) : pderivSubmonoid I R).val := rfl

/-- The zero multi-index acts as the identity map. -/
@[simp, grind =]
theorem iterPDeriv_zero : iterPDeriv (0 : I →₀ ℕ) = LinearMap.id (R := R) := by
  rw [iterPDeriv_def, Finsupp.prod_zero_index]; rfl

/-- A single-coordinate multi-index acts as the $k$-th power of $\partial_{x_i}$. -/
@[simp, grind =]
theorem iterPDeriv_single (i : I) (k : ℕ) :
    iterPDeriv (Finsupp.single i k) = ((pderiv (R := R) i).toLinearMap) ^ k := by
  rw [iterPDeriv_def]
  have h1 : ((Finsupp.single i k).prod fun j n ↦
      (⟨(pderiv j).toLinearMap, pderiv_mem_pderivSubmonoid j⟩ : pderivSubmonoid I R) ^ n) =
      (⟨(pderiv i).toLinearMap, pderiv_mem_pderivSubmonoid i⟩ : pderivSubmonoid I R) ^ k :=
    Finsupp.prod_single_index (pow_zero _)
  rw [h1, SubmonoidClass.coe_pow]

/-- Iterated partial derivatives compose additively in the multi-index. -/
theorem iterPDeriv_add (α β : I →₀ ℕ) :
    iterPDeriv (α + β) = (iterPDeriv (R := R) α) * (iterPDeriv (R := R) β) := by
  rw [iterPDeriv_def, iterPDeriv_def, iterPDeriv_def,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), Submonoid.coe_mul]

/-- Action of $\partial^\alpha$ on a monomial $a x^m$: each coordinate $i$ multiplies by the
descending factorial $(m_i)_{\alpha_i}$ and shifts the exponent to $m - \alpha$. -/
@[simp, grind =]
theorem iterPDeriv_monomial (α m : I →₀ ℕ) (a : R) :
    iterPDeriv α (monomial m a) =
      monomial (m - α) (a * (α.prod fun i k ↦ ((m i).descFactorial k : R))) := by
  classical
  refine Finsupp.induction α (by simp) fun i k β hi _ ih ↦ ?_
  rw [iterPDeriv_add, mul_apply_eq_comp, ih, iterPDeriv_single]
  have hpow : ∀ (n : ℕ) (m' : I →₀ ℕ) (c : R),
      (((pderiv (R := R) i).toLinearMap) ^ n) (monomial m' c) =
        monomial (m' - Finsupp.single i n) (c * ((m' i).descFactorial n : R)) := by
    intro n; induction n with
    | zero => intro m' c; simp
    | succ n ihn =>
      intro m' c; rw [pow_succ', mul_apply_eq_comp, ihn]
      change pderiv i _ = _; rw [pderiv_monomial]
      have hsub : m' - Finsupp.single i n - Finsupp.single i 1 =
          m' - Finsupp.single i (n + 1) := by
        ext j; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
      rw [hsub, mul_assoc, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_mul,
        mul_comm _ (m' i - n), ← Nat.descFactorial_succ]
  have hdisj : Disjoint (Finsupp.single i k).support β.support :=
    Finset.disjoint_left.mpr fun x hx ↦ by
      rcases eq_or_ne x i with rfl | hxi
      · exact hi
      · exact absurd (Finsupp.single_eq_of_ne hxi (b := k)) (Finsupp.mem_support_iff.mp hx)
  rw [hpow, Finsupp.prod_add_index_of_disjoint hdisj, Finsupp.prod_single_index (by simp),
    show m - β - Finsupp.single i k = m - (Finsupp.single i k + β) by
      ext j; simp only [Finsupp.tsub_apply, add_apply]; omega,
    show (m - β) i = m i by simp [Finsupp.notMem_support_iff.mp hi]]
  congr 1; ring

/-- Iterated partial differentiation $\partial^\alpha$ maps homogeneous polynomials of degree $d$
to homogeneous polynomials of degree $d - |\alpha|$. -/
theorem IsHomogeneous.iterPDeriv {d : ℕ} {f : MvPolynomial I R} (hf : f.IsHomogeneous d)
    (α : I →₀ ℕ) :
    (_root_.MvPolynomial.iterPDeriv α f).IsHomogeneous (d - α.sum fun _ k ↦ k) := by
  classical
  refine Finsupp.induction α (by simpa using hf) fun i k β _ _ ih ↦ ?_
  rw [iterPDeriv_add, mul_apply_eq_comp, iterPDeriv_single,
    show d - (Finsupp.single i k + β).sum (fun _ n ↦ n) = (d - β.sum fun _ n ↦ n) - k by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega]
  have hpow : ∀ (n m : ℕ) (g : MvPolynomial I R), g.IsHomogeneous m →
      (((_root_.MvPolynomial.pderiv (R := R) i).toLinearMap ^ n) g).IsHomogeneous (m - n) := by
    intro n; induction n with
    | zero => intro m g hg; simpa using hg
    | succ n ihn =>
      intro m g hg; rw [pow_succ', mul_apply_eq_comp, Nat.sub_succ]
      exact (ihn m g hg).pderiv (i := i)
  exact hpow k _ _ ih
end IterPDeriv

section HessianAndEuler
/-- The polynomial Hessian matrix $\mathrm{Hess}(f)_{i j} = \partial_{x_i} \partial_{x_j} f$. -/
noncomputable def hessianMatrix {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    Matrix I I (MvPolynomial I R) := fun i j ↦ pderiv i (pderiv j f)

/-- Definitional unfolding of `MvPolynomial.hessianMatrix`. -/
lemma hessianMatrix_def {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    hessianMatrix f = fun i j ↦ pderiv i (pderiv j f) := rfl

/-- Entrywise evaluation of `MvPolynomial.hessianMatrix`. -/
@[simp, grind =]
lemma hessianMatrix_apply {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) (i j : I) :
    hessianMatrix f i j = pderiv i (pderiv j f) := rfl

/-- Symmetry of the polynomial Hessian matrix. -/
theorem hessianMatrix_isSymm {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    (hessianMatrix f).IsSymm := Matrix.IsSymm.ext fun i j ↦ pderiv_comm j i f

/-- The scalar Hessian matrix $\mathrm{hess}_0(f)_{i j} = \mathrm{coeff}_0(\partial_{x_i}
\partial_{x_j} f)$. -/
noncomputable def scalarHessian {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    Matrix I I R := fun i j ↦ constantCoeff (pderiv i (pderiv j f))

/-- Definitional unfolding of `MvPolynomial.scalarHessian`. -/
lemma scalarHessian_def {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    scalarHessian f = fun i j ↦ constantCoeff (pderiv i (pderiv j f)) := rfl

/-- Entrywise evaluation of `MvPolynomial.scalarHessian`. -/
@[simp, grind =]
lemma scalarHessian_apply {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) (i j : I) :
    scalarHessian f i j = constantCoeff (pderiv i (pderiv j f)) := rfl

/-- Symmetry of the scalar Hessian matrix. -/
theorem scalarHessian_isSymm {I R : Type*} [CommSemiring R] (f : MvPolynomial I R) :
    (scalarHessian f).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ congrArg constantCoeff (pderiv_comm j i f)

/-- **Euler's Second Homogeneous Differential Identity**: for a degree-$d$ homogeneous polynomial
$f \in R[x_i : i \in I]$ over a finite index set $I$,
$\sum_{i, j \in I} x_i x_j \partial_{x_i} \partial_{x_j} f = d(d - 1) f$. -/
theorem sum_X_mul_X_mul_pderiv_pderiv_eq {I R : Type*} [CommSemiring R] [Fintype I] {d : ℕ}
    {f : MvPolynomial I R} (hf : f.IsHomogeneous d) :
    ∑ i : I, ∑ j : I, X i * X j * pderiv i (pderiv j f) = (d * (d - 1)) • f := by
  classical
  rcases eq_or_ne d 0 with rfl | hd0
  · have hf0 : ∀ j : I, pderiv j f = 0 := fun j ↦ by
      ext m; change (pderiv j f).coeff m = 0
      rw [coeff_pderiv, hf.coeff_eq_zero (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]
    simp [hf0]
  · have step : ∀ j : I, ∑ i : I, X i * X j * pderiv i (pderiv j f) =
        X j * ((d - 1) • pderiv j f) := fun j ↦ by
      rw [← (hf.pderiv (i := j)).sum_X_mul_pderiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_comm]
    simp_rw [step, mul_smul_comm, ← Finset.smul_sum, hf.sum_X_mul_pderiv, smul_smul,
      mul_comm (d - 1) d]

/-- For a degree-$2$ homogeneous polynomial $f$, the quadratic form of its scalar Hessian satisfies
$Q_{\mathrm{hess}_0(f)}(x) = 2 f(x)$. -/
theorem scalarHessian_toQuadraticForm'_eq_two_mul_eval {I R : Type*} [CommRing R] [Fintype I]
    [DecidableEq I] {f : MvPolynomial I R} (hf : f.IsHomogeneous 2) (x : I → R) :
    (scalarHessian f).toQuadraticForm' x = 2 * eval x f := by
  have heuler := congrArg (eval x) (sum_X_mul_X_mul_pderiv_pderiv_eq hf)
  rw [map_sum] at heuler
  have h0 : ∀ i j : I, pderiv i (pderiv j f) = C (scalarHessian f i j) := fun i j ↦ by
    have hh : (pderiv i (pderiv j f)).IsHomogeneous 0 := (hf.pderiv (i := j)).pderiv (i := i)
    ext m; rw [coeff_C, scalarHessian_apply, constantCoeff_eq]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm
      have hdeg : m.degree ≠ 0 := by
        rw [Finsupp.degree_eq_sum]
        exact (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨k, Finset.mem_univ k, Nat.pos_of_ne_zero hk⟩).ne'
      rw [ite_eq_right hm, hh.coeff_eq_zero hdeg]
  simp only [Nat.add_one_sub_one, mul_one, two_smul, map_add] at heuler
  rw [Matrix.toQuadraticForm'_apply, dotProduct, two_mul, ← heuler]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h0 i j]; simp; ring

/-- A degree-$d$ polynomial $f \in K[x_i : i \in I]$ over a linearly ordered field has Lorentzian
quadratic derivatives if $f$ is homogeneous of degree $d$ with nonnegative coefficients and every
$(d - 2)$-fold partial derivative $\partial^\alpha f$ ($|\alpha| + 2 = d$) has Lorentzian scalar
Hessian. -/
def HasLorentzianQuadDerivs {I K : Type*} [Field K] [LinearOrder K] [Fintype I] (d : ℕ)
    (f : MvPolynomial I K) : Prop :=
  f.IsHomogeneous d ∧ (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
    ∀ α : I →₀ ℕ, (α.sum fun _ k ↦ k) + 2 = d →
      Matrix.HasLorentzianSignature (scalarHessian (iterPDeriv α f))

/-- Definitional unfolding of `MvPolynomial.HasLorentzianQuadDerivs`. -/
lemma hasLorentzianQuadDerivs_def {I K : Type*} [Field K] [LinearOrder K] [Fintype I] (d : ℕ)
    (f : MvPolynomial I K) : f.HasLorentzianQuadDerivs d = (f.IsHomogeneous d ∧
      (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧ ∀ α : I →₀ ℕ, (α.sum fun _ k ↦ k) + 2 = d →
        Matrix.HasLorentzianSignature (scalarHessian (iterPDeriv α f))) := rfl

/-- Characterization of `MvPolynomial.HasLorentzianQuadDerivs` by homogeneity, nonnegativity, and
Lorentzian scalar Hessians of $(d - 2)$-fold partial derivatives. -/
@[simp, grind =]
lemma hasLorentzianQuadDerivs_iff {I K : Type*} [Field K] [LinearOrder K] [Fintype I] {d : ℕ}
    {f : MvPolynomial I K} : f.HasLorentzianQuadDerivs d ↔ f.IsHomogeneous d ∧
      (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧ ∀ α : I →₀ ℕ, (α.sum fun _ k ↦ k) + 2 = d →
        Matrix.HasLorentzianSignature (scalarHessian (iterPDeriv α f)) := Iff.rfl
end HessianAndEuler

/-! ### 3. Brändén–Huh Bivariate Homogenization Equivalence -/

section BivariateHomogenize
/-- The degree-$d$ bivariate homogenization $F_b(x_0, x_1) = \sum_{k = 0}^d b_k x_0^k x_1^{d - k}
\in R[x_0, x_1]$ of a sequence $b : \mathrm{Fin}\, (d + 1) \to R$. -/
noncomputable def bivarHomogenize {R : Type*} [CommSemiring R] (d : ℕ)
    (b : Fin (d + 1) → R) : MvPolynomial (Fin 2) R :=
  ∑ k : Fin (d + 1), C (b k) * X 0 ^ (k : ℕ) * X 1 ^ (d - (k : ℕ))

/-- Definitional unfolding of `MvPolynomial.bivarHomogenize`. -/
lemma bivarHomogenize_def {R : Type*} [CommSemiring R] (d : ℕ) (b : Fin (d + 1) → R) :
    bivarHomogenize d b = ∑ k : Fin (d + 1), C (b k) * X 0 ^ (k : ℕ) * X 1 ^ (d - (k : ℕ)) := rfl

private lemma bivarTerm_eq_monomial {R : Type*} [CommSemiring R] (d : ℕ) (b : Fin (d + 1) → R)
    (k : Fin (d + 1)) :
    C (b k) * (X 0 : MvPolynomial (Fin 2) R) ^ (k : ℕ) * X 1 ^ (d - (k : ℕ)) =
      monomial (Finsupp.single 0 (k : ℕ) + Finsupp.single 1 (d - (k : ℕ))) (b k) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_apply, monomial_mul_monomial, monomial_mul_monomial,
    zero_add, mul_one, mul_one]

/-- The bivariate homogenization $F_b(x_0, x_1)$ is homogeneous of degree $d$. -/
theorem bivarHomogenize_isHomogeneous {R : Type*} [CommSemiring R] (d : ℕ)
    (b : Fin (d + 1) → R) : (bivarHomogenize d b).IsHomogeneous d := by
  rw [bivarHomogenize_def, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun k _ ↦ (mem_homogeneousSubmodule d _).mpr ?_
  rw [bivarTerm_eq_monomial]; refine isHomogeneous_monomial _ ?_
  have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega

/-- Coefficient extraction for `MvPolynomial.bivarHomogenize`: the coefficient of
$x_0^k x_1^{d - k}$ equals $b_k$. -/
theorem coeff_bivarHomogenize_pair {R : Type*} [CommSemiring R] (d : ℕ) (b : Fin (d + 1) → R)
    (k : Fin (d + 1)) :
    (bivarHomogenize d b).coeff
        (Finsupp.single 0 (k : ℕ) + Finsupp.single 1 (d - (k : ℕ))) = b k := by
  rw [bivarHomogenize_def, coeff_sum]
  simp_rw [bivarTerm_eq_monomial, coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hne
    refine ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hne
    have h0 := Finsupp.ext_iff.mp heq 0
    simpa using h0.symm
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

/-- Support characterization for `MvPolynomial.bivarHomogenize`. -/
theorem mem_support_bivarHomogenize_iff {R : Type*} [CommSemiring R] {d : ℕ}
    {b : Fin (d + 1) → R} {m : Fin 2 →₀ ℕ} :
    m ∈ (bivarHomogenize d b).support ↔
      ∃ k : Fin (d + 1), b k ≠ 0 ∧
        m = Finsupp.single 0 (k : ℕ) + Finsupp.single 1 (d - (k : ℕ)) := by
  rw [mem_support_iff]
  refine ⟨fun hm ↦ ?_, ?_⟩
  · rw [bivarHomogenize_def, coeff_sum] at hm
    obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [bivarTerm_eq_monomial, coeff_monomial] at hne
    split_ifs at hne with heq
    · exact ⟨k, hne, heq⟩
    · exact False.elim (hne rfl)
  · rintro ⟨k, hbk, rfl⟩
    rwa [coeff_bivarHomogenize_pair]

private lemma coeff_bivarHomogenize_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {d : ℕ} {b : Fin (d + 1) → R} (hb : ∀ i, 0 ≤ b i) (m : Fin 2 →₀ ℕ) :
    0 ≤ (bivarHomogenize d b).coeff m := by
  rw [bivarHomogenize_def, coeff_sum]; refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [bivarTerm_eq_monomial, coeff_monomial]; split_ifs <;> [exact hb k; exact le_rfl]

private lemma fin2_finsupp_eq_add_single (α : Fin 2 →₀ ℕ) :
    α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) := by ext i; fin_cases i <;> simp

private lemma fin2_finsupp_sum (α : Fin 2 →₀ ℕ) : (α.sum fun _ k ↦ k) = α 0 + α 1 := by
  conv_lhs => rw [fin2_finsupp_eq_add_single α]
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

private lemma fin2_single_disjoint (u v : ℕ) :
    Disjoint (Finsupp.single (0 : Fin 2) u).support (Finsupp.single 1 v).support := by
  rw [Finset.disjoint_left]; intro x hx; fin_cases x <;> [simp; simp at hx]

private lemma scalarHessian_iterPDeriv_bivarHomogenize {R : Type*} [CommRing R] {d : ℕ}
    (b : Fin (d + 1) → R) {k : ℕ} (hk : k + 2 ≤ d) :
    scalarHessian (iterPDeriv (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 (d - 2 - k))
      (bivarHomogenize d b)) =
      Matrix.of ![![((k + 2).factorial * (d - 2 - k).factorial : R) * b ⟨k + 2, by omega⟩,
          ((k + 1).factorial * (d - 1 - k).factorial : R) * b ⟨k + 1, by omega⟩],
        ![((k + 1).factorial * (d - 1 - k).factorial : R) * b ⟨k + 1, by omega⟩,
          (k.factorial * (d - k).factorial : R) * b ⟨k, by omega⟩]] := by
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (d - 2 - k)
  have hiter : ∀ i j : Fin 2,
      scalarHessian (iterPDeriv α (bivarHomogenize d b)) i j =
        constantCoeff (iterPDeriv (Finsupp.single i 1 + Finsupp.single j 1 + α)
          (bivarHomogenize d b)) := fun i j ↦ by
    conv_rhs =>
      rw [iterPDeriv_add, iterPDeriv_add, mul_apply_eq_comp, mul_apply_eq_comp,
        iterPDeriv_single, iterPDeriv_single, pow_one, pow_one]
    rfl
  have heval_β : ∀ (u v : ℕ) (huv : u + v = d),
      constantCoeff (iterPDeriv (Finsupp.single (0 : Fin 2) u + Finsupp.single 1 v)
        (bivarHomogenize d b)) = (u.factorial * v.factorial : R) * b ⟨u, by omega⟩ := by
    intro u v huv
    let β : Fin 2 →₀ ℕ := Finsupp.single 0 u + Finsupp.single 1 v
    rw [bivarHomogenize_def, map_sum, map_sum]
    simp_rw [bivarTerm_eq_monomial, iterPDeriv_monomial, constantCoeff_monomial]
    rw [Finset.sum_eq_single ⟨u, by omega⟩]
    · have hv : d - u = v := by omega
      have hsub0 : Finsupp.single (0 : Fin 2) u + Finsupp.single 1 (d - u) - β = 0 := by
        dsimp [β]; rw [hv, tsub_self]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub0 h]
      let γ : Fin 2 →₀ ℕ := Finsupp.single 0 u + Finsupp.single 1 (d - u)
      dsimp [β]
      rw [Finsupp.prod_add_index_of_disjoint (fin2_single_disjoint u v),
        Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
      simp [hv, Nat.descFactorial_self]; ring
    · intro r _ hne
      rcases lt_or_gt_of_ne (fun h : (r : ℕ) = u ↦ hne (Fin.ext h)) with hlt | hgt
      · let γ : Fin 2 →₀ ℕ := Finsupp.single 0 (r : ℕ) + Finsupp.single 1 (d - (r : ℕ))
        have hprod0 : (β.prod fun i n ↦ ((γ i).descFactorial n : R)) = 0 := by
          dsimp [β, γ]
          rw [Finsupp.prod_add_index_of_disjoint (fin2_single_disjoint u v),
            Finsupp.prod_single_index (by simp)]
          simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        change (if γ - β = 0 then b r * (β.prod fun i n ↦ ((γ i).descFactorial n : R)) else 0) = 0
        rw [hprod0, mul_zero, ite_self]
      · have hnot0 : Finsupp.single (0 : Fin 2) (r : ℕ) + Finsupp.single 1 (d - (r : ℕ)) - β ≠
            0 := fun h0 ↦ by have h0_at := Finsupp.ext_iff.mp h0 0; simp [β] at h0_at; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero]
    rw [hiter 0 0, show Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1 + α =
      Finsupp.single 0 (k + 2) + Finsupp.single 1 (d - 2 - k) by
        ext x; fin_cases x <;> [(simp [α]; omega); simp [α]],
      heval_β (k + 2) (d - 2 - k) (by omega)]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hiter 0 1, show Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + α =
      Finsupp.single 0 (k + 1) + Finsupp.single 1 (d - 1 - k) by
        ext x; fin_cases x <;> (simp [α]; omega), heval_β (k + 1) (d - 1 - k) (by omega)]
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hiter 1 0, show Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 1 + α =
      Finsupp.single 0 (k + 1) + Finsupp.single 1 (d - 1 - k) by
        ext x; fin_cases x <;> (simp [α]; omega), heval_β (k + 1) (d - 1 - k) (by omega)]
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hiter 1 1, show Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 + α =
      Finsupp.single 0 k + Finsupp.single 1 (d - k) by
        ext x; fin_cases x <;> [simp [α]; (simp [α]; omega)], heval_β k (d - k) (by omega)]

private lemma bivar_hessian_det_factor {K : Type*} [CommRing K] {d k : ℕ} (hk : k + 2 ≤ d)
    (b : Fin (d + 1) → K) :
    (((k + 2).factorial * (d - 2 - k).factorial : K) * b ⟨k + 2, by omega⟩) *
        ((k.factorial * (d - k).factorial : K) * b ⟨k, by omega⟩) =
      ((k.factorial : K) * (k + 1).factorial *
          (d - 2 - k).factorial * (d - 1 - k).factorial) *
        (((k + 2 : K) * (d - k : ℕ)) * (b ⟨k, by omega⟩ * b ⟨k + 2, by omega⟩)) ∧
    (((k + 1).factorial * (d - 1 - k).factorial : K) * b ⟨k + 1, by omega⟩) ^ 2 =
      ((k.factorial : K) * (k + 1).factorial *
          (d - 2 - k).factorial * (d - 1 - k).factorial) *
        (((k + 1 : K) * (d - k - 1 : ℕ)) * (b ⟨k + 1, by omega⟩ ^ 2)) := by
  have hfac1 : ((k + 2).factorial : K) = (k + 2 : K) * (k + 1).factorial := by
    rw [Nat.factorial_succ (k + 1)]; push_cast; ring
  have hfac2 : ((k + 1).factorial : K) = (k + 1 : K) * k.factorial := by
    rw [Nat.factorial_succ k]; push_cast; ring
  have hfac3 : ((d - k).factorial : K) = (d - k : ℕ) * ((d - 1 - k).factorial : K) := by
    rw [show d - k = (d - 1 - k) + 1 by omega, Nat.factorial_succ,
      show (d - 1 - k) + 1 = d - k by omega, Nat.cast_mul]
  have hfac4 : ((d - 1 - k).factorial : K) = (d - k - 1 : ℕ) * ((d - 2 - k).factorial : K) := by
    rw [show d - 1 - k = (d - 2 - k) + 1 by omega, Nat.factorial_succ,
      show (d - 2 - k) + 1 = d - k - 1 by omega, Nat.cast_mul]
  refine ⟨by rw [hfac1, hfac3]; ring, ?_⟩
  rw [_root_.sq]; conv_lhs => enter [1, 1, 1]; rw [hfac2]
  conv_lhs => enter [1, 1, 2]; rw [hfac4]
  ring

/-- **Brändén–Huh Bivariate Ultra-Log-Concavity Equivalence**: for a nonnegative sequence
$b : \mathrm{Fin}\, (d + 1) \to K$ over a linearly ordered field $K$, its degree-$d$ bivariate
homogenization $F_b(x_0, x_1)$ has Lorentzian quadratic derivatives if and only if $b$ is
ultra-log-concave of order $d$. -/
theorem hasLorentzianQuadDerivs_bivarHomogenize_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {b : Fin (d + 1) → K} (hb : ∀ i, 0 ≤ b i) :
    (bivarHomogenize d b).HasLorentzianQuadDerivs d ↔ IsUltraLogConcaveFin b := by
  rw [hasLorentzianQuadDerivs_iff, isUltraLogConcaveFin_iff_cleared]
  refine ⟨fun ⟨_, _, hlor⟩ k hk ↦ ?_, fun hulc ↦
    ⟨bivarHomogenize_isHomogeneous d b, coeff_bivarHomogenize_nonneg hb, fun α hα ↦ ?_⟩⟩
  · let α : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (d - 2 - k)
    have hsig := hlor α (by rw [fin2_finsupp_sum]; simp [α]; omega)
    rw [scalarHessian_iterPDeriv_bivarHomogenize b hk,
      Matrix.hasLorentzianSignature_fin2_iff
        (mul_nonneg (by positivity) (hb _)) (mul_nonneg (by positivity) (hb _))] at hsig
    obtain ⟨hlhs, hrhs⟩ := bivar_hessian_det_factor hk b; rw [hlhs, hrhs] at hsig
    have hfp : ∀ n : ℕ, (0 : K) < n.factorial := fun n ↦ by exact_mod_cast Nat.factorial_pos n
    exact le_of_mul_le_mul_left hsig
      (mul_pos (mul_pos (mul_pos (hfp _) (hfp _)) (hfp _)) (hfp _))
  · rw [fin2_finsupp_sum] at hα; let k := α 0; have hk : k + 2 ≤ d := by omega
    have hα_eq : α = Finsupp.single 0 k + Finsupp.single 1 (d - 2 - k) := by
      conv_lhs => rw [fin2_finsupp_eq_add_single α]
      rw [show α 1 = d - 2 - k by omega]
    rw [hα_eq, scalarHessian_iterPDeriv_bivarHomogenize b hk,
      Matrix.hasLorentzianSignature_fin2_iff
        (mul_nonneg (by positivity) (hb _)) (mul_nonneg (by positivity) (hb _))]
    obtain ⟨hlhs, hrhs⟩ := bivar_hessian_det_factor hk b; rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (hulc k hk) (by positivity)

/-- Positive witness for `MvPolynomial.HasLorentzianQuadDerivs` on `Fin 2`. -/
theorem exists_nontrivial_hasLorentzianQuadDerivs :
    ∃ f : MvPolynomial (Fin 2) ℚ, Nontrivial (Fin 2) ∧ f.HasLorentzianQuadDerivs 2 := by
  refine ⟨bivarHomogenize 2 (fun i ↦ (Nat.choose 2 i : ℚ)), inferInstance, ?_⟩
  rw [hasLorentzianQuadDerivs_bivarHomogenize_iff (fun _ ↦ Nat.cast_nonneg _)]
  exact isUltraLogConcaveFin_choose ℚ 2

/-- Negative witness for `MvPolynomial.HasLorentzianQuadDerivs` on `Fin 2`. -/
theorem exists_nontrivial_not_hasLorentzianQuadDerivs :
    ∃ f : MvPolynomial (Fin 2) ℚ, Nontrivial (Fin 2) ∧ ¬ f.HasLorentzianQuadDerivs 2 := by
  refine ⟨bivarHomogenize 2 ![1, 1, 1], inferInstance, ?_⟩
  rw [hasLorentzianQuadDerivs_bivarHomogenize_iff (by intro i; fin_cases i <;> norm_num),
    isUltraLogConcaveFin_iff]
  intro h; have h0 := h 0 (le_refl 2); norm_num [Nat.choose] at h0
end BivariateHomogenize
end MvPolynomial

/-! ### 4. Matroid Basis-Generating Polynomials -/

namespace Matroid
open MvPolynomial Set

/-- The basis-generating polynomial $g_M(x) = \sum_{B \in \mathcal{B}(M)} \prod_{e \in B} x_e \in
R[x_i : i \in I]$ of a matroid $M$ over a commutative semiring $R$. -/
noncomputable def basisGenPoly (R : Type*) [CommSemiring R] {I : Type*} (M : Matroid I) :
    MvPolynomial I R :=
  ∑ᶠ B : {B : Set I // M.IsBase B}, ∏ᶠ e ∈ (B : Set I), MvPolynomial.X e

/-- Definitional unfolding of `Matroid.basisGenPoly`. -/
lemma basisGenPoly_def (R : Type*) [CommSemiring R] {I : Type*} (M : Matroid I) :
    M.basisGenPoly R = ∑ᶠ B : {B : Set I // M.IsBase B}, ∏ᶠ e ∈ (B : Set I), X e := rfl

section BasisGenPoly
variable {I R : Type*} [CommSemiring R]
private lemma finite_set_isBase (M : Matroid I) [M.Finite] : {B : Set I | M.IsBase B}.Finite :=
  M.ground_finite.finite_subsets.subset fun _ hB ↦ IsBase.subset_ground hB

private lemma finite_subtype_isBase (M : Matroid I) [M.Finite] :
    _root_.Finite {B : Set I // M.IsBase B} := (finite_set_isBase M).to_subtype

private lemma prod_X_eq_monomial {s : Finset I} :
    (∏ e ∈ s, (X e : MvPolynomial I R)) =
      monomial (∑ e ∈ s, Finsupp.single e 1) (1 : R) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, X, monomial_mul_monomial, mul_one]

private lemma sum_single_apply_le_one (s : Finset I) (i : I) :
    (∑ e ∈ s, Finsupp.single e (1 : ℕ)) i ≤ 1 := by
  classical
  have hsum : (∑ e ∈ s, Finsupp.single e (1 : ℕ)) i = ∑ e ∈ s, Finsupp.single e (1 : ℕ) i :=
    map_sum (FunLike.evalLinearMap ℕ (I →₀ ℕ) i) _ s
  rw [hsum]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i (fun b _ hbi ↦ Finsupp.single_eq_of_ne hbi.symm)
      (fun h ↦ absurd hi h), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun b hb ↦ Finsupp.single_eq_of_ne fun h : i = b ↦ hi (h ▸ hb)]; omega

/-- For any finite matroid $M$, its basis-generating polynomial $g_M$ is homogeneous of degree
$r(M)$. -/
theorem basisGenPoly_isHomogeneous (M : Matroid I) [M.Finite] :
    (M.basisGenPoly R).IsHomogeneous M.rank := by
  have := finite_subtype_isBase M; let _ := Fintype.ofFinite {B : Set I // M.IsBase B}
  rw [basisGenPoly_def, finsum_eq_sum_of_fintype, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun B _ ↦ (mem_homogeneousSubmodule M.rank _).mpr ?_
  rw [finprod_mem_eq_finite_toFinset_prod _ B.property.finite,
    show M.rank = B.property.finite.toFinset.card by
      rw [← ncard_eq_toFinset_card B.val B.property.finite, B.property.ncard_eq_rank]]
  induction B.property.finite.toFinset using Finset.cons_induction with
  | empty => simp [isHomogeneous_one]
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, add_comm]; exact (isHomogeneous_X R a).mul ih

/-- Every monomial in the support of the basis-generating polynomial of a finite matroid is
squarefree ($m_i \le 1$ for all $i \in I$). -/
theorem coeff_basisGenPoly_le_one (M : Matroid I) [M.Finite] {m : I →₀ ℕ}
    (hm : m ∈ (M.basisGenPoly R).support) (i : I) : m i ≤ 1 := by
  classical
  have := finite_subtype_isBase M; let _ := Fintype.ofFinite {B : Set I // M.IsBase B}
  rw [mem_support_iff, basisGenPoly_def, finsum_eq_sum_of_fintype, coeff_sum] at hm
  obtain ⟨B, _, hB_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [finprod_mem_eq_finite_toFinset_prod _ B.property.finite, prod_X_eq_monomial, coeff_monomial]
      at hB_ne
  split_ifs at hB_ne with heq <;> [exact heq ▸ sum_single_apply_le_one _ i; exact absurd rfl hB_ne]

/-- Evaluating the basis-generating polynomial $g_M$ at the all-ones vector gives the number of
bases of $M$. -/
theorem eval_one_basisGenPoly (M : Matroid I) [M.Finite] :
    eval (1 : I → R) (M.basisGenPoly R) = ({B : Set I | M.IsBase B}.ncard : R) := by
  have hs := finite_set_isBase M; have := hs.to_subtype
  let _ := Fintype.ofFinite {B : Set I // M.IsBase B}
  rw [basisGenPoly_def, finsum_eq_sum_of_fintype, map_sum]
  simp_rw [show ∀ B : {B : Set I // M.IsBase B},
      eval (1 : I → R) (∏ᶠ e ∈ (B : Set I), (X e : MvPolynomial I R)) = 1 from fun B ↦ by
        rw [finprod_mem_eq_finite_toFinset_prod _ B.property.finite, map_prod]; simp,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ncard_eq_toFinset_card _ hs, ← Fintype.card_coe hs.toFinset]
  exact congrArg Nat.cast <| Fintype.card_of_bijective
    (f := fun B : {B : Set I // M.IsBase B} ↦
        (⟨B.val, hs.mem_toFinset.mpr B.property⟩ : hs.toFinset))
    ⟨fun _ _ h ↦ Subtype.ext
        (by simpa using h), fun y ↦ ⟨⟨y.val, hs.mem_toFinset.mp y.property⟩, rfl⟩⟩

private lemma pderiv_finset_prod_X [DecidableEq I] (s : Finset I) (e : I) :
    pderiv e (∏ x ∈ s, (X x : MvPolynomial I R)) =
      if e ∈ s then ∏ x ∈ s.erase e, (X x : MvPolynomial I R) else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, pderiv_mul, ih]
    by_cases hae : a = e
    · subst hae; simp [hat]
    · rw [pderiv_X_of_ne hae, zero_mul, zero_add]
      by_cases het : e ∈ t
      · have hmem : e ∈ Finset.cons a t hat := Finset.mem_cons.mpr (Or.inr het)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd het h,
          ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Finset.cons_eq_insert,
          Finset.erase_insert_of_ne hae,
          Finset.prod_insert (fun h ↦ hat (Finset.mem_of_mem_erase h))]
      · have hmem : e ∉ Finset.cons a t hat := by simp [Ne.symm hae, het]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h het,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmem, mul_zero]

/-- If $e$ is a loop of a finite matroid $M$, $\partial_{x_e} g_M = 0$. -/
theorem pderiv_basisGenPoly_of_isLoop {M : Matroid I} [M.Finite] {e : I} (he : M.IsLoop e) :
    pderiv e (M.basisGenPoly R) = 0 := by
  classical
  have := finite_subtype_isBase M; let _ := Fintype.ofFinite {B : Set I // M.IsBase B}
  rw [basisGenPoly_def, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [finprod_mem_eq_finite_toFinset_prod _ B.property.finite, pderiv_finset_prod_X,
      ite_eq_right_iff]
  exact fun heB ↦ absurd
    (B.property.indep.subset (singleton_subset_iff.mpr (B.property.finite.mem_toFinset.mp heB)))
    (indep_singleton.not.mpr he.not_isNonloop)

/-- **Contraction Formula for Basis-Generating Polynomials**: for every nonloop $e$ of a finite
matroid $M$, $\partial_{x_e} g_M = g_{M / \{e\}}$. -/
theorem pderiv_basisGenPoly_of_isNonloop {M : Matroid I} [M.Finite] {e : I}
    (he : M.IsNonloop e) :
    pderiv e (M.basisGenPoly R) = (M ／ {e}).basisGenPoly R := by
  classical
  have := finite_subtype_isBase M; have := finite_subtype_isBase (M ／ {e})
  let _ := Fintype.ofFinite {B : Set I // M.IsBase B}
  let _ := Fintype.ofFinite {B' : Set I // (M ／ {e}).IsBase B'}
  rw [basisGenPoly_def, basisGenPoly_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    map_sum]
  simp_rw [show ∀ B : {B : Set I // M.IsBase B},
      pderiv e (∏ᶠ x ∈ (B : Set I), (X x : MvPolynomial I R)) =
        if e ∈ B.val then ∏ x ∈ B.property.finite.toFinset.erase e, (X x : MvPolynomial I R) else 0
    from fun B ↦ by
      rw [finprod_mem_eq_finite_toFinset_prod _ B.property.finite, pderiv_finset_prod_X]
      simp only [B.property.finite.mem_toFinset], ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij
    (fun B' ↦ ⟨B'.val ∪ {e}, (he.indep.contract_isBase_iff.mp B'.property).1⟩)
    (fun B' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
    (fun B₁ _ B₂ _ hEq ↦ Subtype.ext <| by
      have hd1 := (he.indep.contract_isBase_iff.mp B₁.property).2
      have hd2 := (he.indep.contract_isBase_iff.mp B₂.property).2
      simpa [hd1.sdiff_eq_left, hd2.sdiff_eq_left] using
        congrArg (fun S : {B : Set I // M.IsBase B} ↦ S.val \ {e}) hEq)
    (fun B hB ↦ ⟨⟨B.val \ {e}, he.indep.contract_isBase_iff.mpr
      ⟨by simpa [sdiff_union_of_subset (singleton_subset_iff.mpr (Finset.mem_filter.mp hB).2)]
          using B.property, disjoint_sdiff_left⟩⟩, Finset.mem_univ _,
      Subtype.ext (sdiff_union_of_subset (singleton_subset_iff.mpr (Finset.mem_filter.mp hB).2))⟩)
    (fun B' _ ↦ ?_)
  rw [finprod_mem_eq_finite_toFinset_prod _ B'.property.finite]; congr 1; ext x
  have he_not : e ∉ B'.val :=
      disjoint_singleton_right.mp (he.indep.contract_isBase_iff.mp B'.property).2
  simp only [Finite.mem_toFinset, Finset.mem_erase, mem_union, mem_singleton_iff]
  exact ⟨fun hx ↦ ⟨fun h ↦ he_not (h ▸ hx), Or.inl hx⟩, fun ⟨hne, hx⟩ ↦ hx.resolve_right hne⟩

private lemma deleteElem_isBase_iff_of_not_isColoop {M : Matroid I} {e : I} (he : ¬ M.IsColoop e)
    {B : Set I} : (M ＼ {e}).IsBase B ↔ M.IsBase B ∧ e ∉ B := by
  rw [delete_isBase_iff]
  refine ⟨fun hB ↦ ?_, fun ⟨hB, heB⟩ ↦ hB.indep.isBasis_of_subset_of_subset_closure
    (subset_sdiff.mpr ⟨hB.subset_ground, disjoint_singleton_right.mpr heB⟩)
    (sdiff_subset.trans hB.closure_eq.symm.subset)⟩
  have heB : e ∉ B := fun h ↦ (hB.subset h).2 rfl
  by_cases heE : e ∈ M.E
  · exact ⟨hB.isBase_of_spanning (isColoop_iff_sdiff_not_spanning.not_left.mp he), heB⟩
  · rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr heE), isBasis_ground_iff] at hB
    exact ⟨hB, heB⟩

/-- **Deletion Formula for Basis-Generating Polynomials**: specializing $x_e = 0$ in $g_M$ when $e$
is not a coloop yields $g_{M \setminus \{e\}}$. -/
theorem eval₂_zero_basisGenPoly_of_not_isColoop {M : Matroid I} [M.Finite] [DecidableEq I]
    {e : I} (he : ¬ M.IsColoop e) :
    eval₂ C (fun i ↦ if i = e then 0 else X i) (M.basisGenPoly R) =
      (M ＼ {e}).basisGenPoly R := by
  classical
  have := finite_subtype_isBase M; have := finite_subtype_isBase (M ＼ {e})
  let _ := Fintype.ofFinite {B : Set I // M.IsBase B}
  let _ := Fintype.ofFinite {B' : Set I // (M ＼ {e}).IsBase B'}
  rw [basisGenPoly_def, basisGenPoly_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    eval₂_sum]
  have hterm : ∀ B : {B : Set I // M.IsBase B},
      eval₂ C (fun i ↦ if i = e then (0 : MvPolynomial I R) else X i)
        (∏ᶠ x ∈ (B : Set I), (X x : MvPolynomial I R)) =
        if e ∉ B.val then ∏ x ∈ B.property.finite.toFinset, (X x : MvPolynomial I R) else 0 :=
            fun B ↦ by
    rw [finprod_mem_eq_finite_toFinset_prod _ B.property.finite, eval₂_prod]
    by_cases heB : e ∈ B.val
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd heB h]
      exact Finset.prod_eq_zero (B.property.finite.mem_toFinset.mpr heB) (by simp)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heB h]
      exact Finset.prod_congr rfl fun x hx ↦ by
        simp [show x ≠ e from fun h ↦ heB (h ▸ B.property.finite.mem_toFinset.mp hx)]
  simp_rw [hterm, ← Finset.sum_filter]; symm
  refine Finset.sum_nbij
    (fun B' ↦ ⟨B'.val, ((deleteElem_isBase_iff_of_not_isColoop he).mp B'.property).1⟩)
    (fun B' _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((deleteElem_isBase_iff_of_not_isColoop he).mp B'.property).2⟩)
    (fun _ _ _ _ hEq ↦ Subtype.ext (by simpa using hEq))
    (fun B hB ↦ ⟨⟨B.val, (deleteElem_isBase_iff_of_not_isColoop he).mpr
      ⟨B.property, (Finset.mem_filter.mp hB).2⟩⟩, Finset.mem_univ _, rfl⟩)
    (fun B' _ ↦ by rw [finprod_mem_eq_finite_toFinset_prod _ B'.property.finite])
end BasisGenPoly

section RankTwoHelpers
private lemma rank2_pair_isBase_iff {J : Type*} {M : Matroid J} [M.Finite] (hr : M.rank = 2)
    {e f : J} (hef : e ≠ f) :
    M.IsBase {e, f} ↔
      M.IsNonloop e ∧ M.IsNonloop f ∧ Flat.ofClosure M {e} ≠ Flat.ofClosure M {f} := by
  refine ⟨fun hB ↦ ?_, fun ⟨he_nl, hf_nl, hne⟩ ↦ ?_⟩
  · have he_nl : M.IsNonloop e :=
      indep_singleton.mp (hB.indep.subset (singleton_subset_iff.mpr (mem_insert e _)))
    have hf_nl : M.IsNonloop f := indep_singleton.mp
      (hB.indep.subset (singleton_subset_iff.mpr (mem_insert_of_mem e (mem_singleton f))))
    have hind : M.Indep (insert f {e}) := by simpa [Set.pair_comm] using hB.indep
    have hnot : f ∉ M.closure {e} :=
      ((he_nl.indep.insert_indep_iff_of_notMem (mem_singleton_iff.not.mpr hef.symm)).mp hind).2
    refine ⟨he_nl, hf_nl, fun hEq ↦ hnot ?_⟩
    have hf_mem : f ∈ Flat.ofClosure M {f} := M.mem_closure_self f hf_nl.mem_ground
    rwa [← hEq] at hf_mem
  · have hnot : f ∉ M.closure {e} := fun hf_mem ↦ hne <| by
      have ha1 : IsAtom (Flat.ofClosure M {e}) := Flat.isAtom_iff.mpr ⟨e, he_nl, rfl⟩
      have ha2 : IsAtom (Flat.ofClosure M {f}) := Flat.isAtom_iff.mpr ⟨f, hf_nl, rfl⟩
      have hle : Flat.ofClosure M {f} ≤ Flat.ofClosure M {e} :=
        Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (singleton_subset_iff.mpr hf_mem))
      exact ((ha1.le_iff.mp hle).resolve_left ha2.1).symm
    have hind : M.Indep {e, f} := by
      rw [Set.pair_comm]
      exact (he_nl.indep.insert_indep_iff_of_notMem (mem_singleton_iff.not.mpr hef.symm)).mpr
        ⟨hf_nl.mem_ground, hnot⟩
    obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
    rwa [eq_of_subset_of_ncard_le hsub (by rw [ncard_pair hef, hB.ncard_eq_rank, hr]) hB.finite]

private lemma two_mul_eval_basisGenPoly_rank2 {J S : Type*} [CommRing S] [Fintype J]
    {M : Matroid J} (hr : M.rank = 2) [Fintype M.Flat] [DecidablePred M.IsNonloop]
    [DecidableEq M.Flat] (x : J → S) :
    2 * eval x (M.basisGenPoly S) =
      (∑ e ∈ Finset.univ.filter M.IsNonloop, x e) ^ 2 -
        ∑ A : M.Flat,
          (∑ e ∈ Finset.univ.filter (fun e ↦ M.IsNonloop e ∧ Flat.ofClosure M {e} = A),
            x e) ^ 2 := by
  classical
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  have := finite_subtype_isBase M; let _ := Fintype.ofFinite {B : Set J // M.IsBase B}
  let N := Finset.univ.filter M.IsNonloop
  let P := (N ×ˢ N).filter fun p ↦ ¬ Flat.ofClosure M {p.1} = Flat.ofClosure M {p.2}
  have hlhs : 2 * eval x (M.basisGenPoly S) = ∑ p ∈ P, x p.1 * x p.2 := by
    rw [basisGenPoly_def, finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum]; symm
    have hmap : ∀ p ∈ P, M.IsBase {p.1, p.2} := fun p hp ↦ by
      obtain ⟨hpN, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpN
      exact (rank2_pair_isBase_iff hr (fun h : p.1 = p.2 ↦ hne (by rw [h]))).mpr
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, hne⟩
    let g : J × J → {B // M.IsBase B} := fun p ↦
      if hp : p ∈ P then ⟨{p.1, p.2}, hmap p hp⟩
      else ⟨M.exists_isBase.choose, M.exists_isBase.choose_spec⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    obtain ⟨a, b, hab, hBeq⟩ := ncard_eq_two.mp (B.property.ncard_eq_rank.trans hr)
    have hB_nl := (rank2_pair_isBase_iff hr hab).mp (hBeq ▸ B.property)
    have hB_nl' := (rank2_pair_isBase_iff hr hab.symm).mp (Set.pair_comm a b ▸ hBeq ▸ B.property)
    have hfib : P.filter (fun p ↦ g p = B) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨huvP, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hgEq : g (u, v) = ⟨{u, v}, hmap (u, v) huvP⟩ := dite_eq_left_of_eq_true (eq_true huvP)
        rw [hgEq, Subtype.ext_iff, hBeq] at hEq
        have hu : u = a ∨ u = b := by simpa using hEq.subset (mem_insert u {v})
        have hv : v = a ∨ v = b := by
          simpa using hEq.subset (mem_insert_of_mem u (mem_singleton v))
        have hne_uv : u ≠ v := fun h ↦ (Finset.mem_filter.mp huvP).2 (by rw [h])
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hp : (u, v) ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_nl.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_nl.2.1⟩⟩, hB_nl.2.2⟩
          exact ⟨hp, (dite_eq_left_of_eq_true (eq_true hp)).trans (Subtype.ext hBeq.symm)⟩
        · have hp : (u, v) ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_nl'.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_nl'.2.1⟩⟩, hB_nl'.2.2⟩
          exact ⟨hp, (dite_eq_left_of_eq_true (eq_true hp)).trans
            (Subtype.ext ((Set.pair_comm u v).trans hBeq.symm))⟩
    have hfinB : B.property.finite.toFinset = {a, b} := by ext u; simp [hBeq]
    rw [hfib, Finset.sum_pair (fun h ↦ hab (Prod.mk.inj h).1),
      finprod_mem_eq_finite_toFinset_prod _ B.property.finite, hfinB, Finset.prod_pair hab,
      map_mul, eval_X, eval_X]; ring
  have hprod_sq : ∀ T : Finset J, (∑ e ∈ T, x e) ^ 2 = ∑ p ∈ T ×ˢ T, x p.1 * x p.2 := fun T ↦ by
    rw [_root_.sq, Finset.sum_mul_sum, Finset.sum_product]
  have hdiag : ∑ p ∈ (N ×ˢ N).filter (fun p ↦ Flat.ofClosure M {p.1} = Flat.ofClosure M {p.2}),
      x p.1 * x p.2 = ∑ A : M.Flat,
        (∑ e ∈ Finset.univ.filter (fun e ↦ M.IsNonloop e ∧ Flat.ofClosure M {e} = A),
          x e) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun p : J × J ↦ Flat.ofClosure M {p.1}) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_; rw [hprod_sq]; congr 1; ext ⟨u, v⟩
    simp only [N, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨⟨hu, hv⟩, huv⟩, hA⟩ ↦ ⟨⟨hu, hA⟩, hv, huv.symm.trans hA⟩,
      fun ⟨⟨hu, huA⟩, hv, hvA⟩ ↦ ⟨⟨⟨hu, hv⟩, huA.trans hvA.symm⟩, huA⟩⟩
  have hpart := Finset.sum_filter_add_sum_filter_not (N ×ˢ N)
    (fun p : J × J ↦ Flat.ofClosure M {p.1} = Flat.ofClosure M {p.2}) (fun p ↦ x p.1 * x p.2)
  rw [hlhs, hprod_sq N, ← hdiag, ← hpart]; dsimp only [P]; ring
end RankTwoHelpers

section RankTwoLorentzian
variable {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]
/-- **Exact Positive Inertia of Rank-$2$ Matroid Basis Polynomials**: for any rank-$2$ matroid $M$
on a finite index type $I$, the scalar Hessian of $g_M \in K[x_i : i \in I]$ has positive index of
inertia equal to $1$. -/
theorem sigPos_scalarHessian_basisGenPoly_eq_one [DecidableEq I] {M : Matroid I}
    (hr : M.rank = 2) :
    _root_.sigPos (scalarHessian (M.basisGenPoly K)).toQuadraticForm' = 1 := by
  classical
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  have _ : _root_.Finite M.Flat :=
    Finite.of_injective (fun F : M.Flat ↦ (F : Set I)) SetLike.coe_injective
  let _ := Fintype.ofFinite M.Flat
  have := finite_subtype_isBase M; let _ := Fintype.ofFinite {C : Set I // M.IsBase C}
  have hhom2 : (M.basisGenPoly K).IsHomogeneous 2 := hr ▸ basisGenPoly_isHomogeneous M
  let φ : (I → K) →ₗ[K] K := ∑ e ∈ Finset.univ.filter M.IsNonloop, LinearMap.proj e
  have hle1 : _root_.sigPos (scalarHessian (M.basisGenPoly K)).toQuadraticForm' ≤ 1 := by
    rw [← QuadraticForm.hasLorentzianBound_iff, QuadraticForm.hasLorentzianBound_iff_exists_ker]
    refine ⟨φ, fun w hw ↦ ?_⟩
    have hsum0 : ∑ e ∈ Finset.univ.filter M.IsNonloop, w e = 0 := by
      simpa [φ, LinearMap.sum_apply] using hw
    rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hhom2 w,
      two_mul_eval_basisGenPoly_rank2 hr w, hsum0, zero_pow two_ne_zero, zero_sub, neg_nonpos]
    exact Finset.sum_nonneg fun _ _ ↦ _root_.sq_nonneg _
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨e₁, e₂, he12, rfl⟩ := ncard_eq_two.mp (hB.ncard_eq_rank.trans hr)
  let v₀ : I → K := Pi.single e₁ 1 + Pi.single e₂ 1
  have hv_nonneg : ∀ e : I, 0 ≤ v₀ e := fun e ↦
    add_nonneg (by by_cases h : e = e₁ <;> simp [h]) (by by_cases h : e = e₂ <;> simp [h])
  have hv0_pos : 0 < (scalarHessian (M.basisGenPoly K)).toQuadraticForm' v₀ := by
    rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hhom2 v₀, basisGenPoly_def,
      finsum_eq_sum_of_fintype, map_sum]
    refine mul_pos two_pos <| Finset.sum_pos'
      (fun C _ ↦ by
        rw [finprod_mem_eq_finite_toFinset_prod _ C.property.finite, map_prod]
        exact Finset.prod_nonneg fun e _ ↦ by simpa using hv_nonneg e)
      ⟨⟨{e₁, e₂}, hB⟩, Finset.mem_univ _, ?_⟩
    have hfinB : ({e₁, e₂} : Set I).Finite := Set.toFinite _
    have htf : hfinB.toFinset = {e₁, e₂} := by ext x; simp
    rw [finprod_mem_eq_finite_toFinset_prod _ hfinB, htf, Finset.prod_pair he12, map_mul,
      eval_X, eval_X]; simp [v₀, he12, Ne.symm he12]
  have hge1 := QuadraticForm.one_le_sigPos_of_pos _ hv0_pos; omega

/-- For any rank-$2$ matroid $M$ on a finite index type $I$, the scalar Hessian of its
basis-generating polynomial $g_M \in K[x_i : i \in I]$ has Lorentzian signature bound. -/
theorem hasLorentzianSignature_scalarHessian_basisGenPoly {M : Matroid I} (hr : M.rank = 2) :
    (scalarHessian (M.basisGenPoly K)).HasLorentzianSignature := by
  classical rw [Matrix.hasLorentzianSignature_iff, sigPos_scalarHessian_basisGenPoly_eq_one hr]
end RankTwoLorentzian
end Matroid
