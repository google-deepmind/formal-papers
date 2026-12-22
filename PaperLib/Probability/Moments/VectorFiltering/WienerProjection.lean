module

public import PaperLib.Probability.Moments.VectorFiltering.CrossMoment

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Mutual Orthogonality, Block Gram–Schmidt Orthogonalization, and Optimal Block Wiener Filtering

This module develops mutual orthogonality of vector-valued `L²` random signals, unconditional
sequential matrix Gram–Schmidt (block-Cholesky) orthogonalization with Moore–Penrose pseudoinverse
gains, bounded linear operator realizations on finite-dimensional spans, the optimal orthogonal
block Wiener filter (`PaperLib.ProbabilityTheory.wienerFilterLp`), the exact Pythagorean
excess-error decomposition (`PaperLib.ProbabilityTheory.norm_sq_sub_sum_applyMatrixLp_eq`), and
asymptotic convergence under positive-definite signal auto-moments.

## Main declarations

All public declarations live in `namespace PaperLib.ProbabilityTheory`:

- `MutuallyOrthogonalVec`: pairwise cross-moment vanishing
  `∀ ⦃i j⦄, i ≠ j → crossMoment μ (w i) (w j) = 0`.
- `gramSchmidtGain`, `orthogonalizeVec`: sequential matrix Gram–Schmidt orthogonalization of a
  finite family of `L²` random vectors.
- `mutuallyOrthogonalVec_orthogonalizeVec`: unconditional mutual orthogonality of
  `orthogonalizeVec μ v M` for arbitrary `v` and slack matrices `M`.
- `exists_continuousLinearMap_orthogonalizeVec`: bounded linear operator realization
  `R_i(v_i) = w_i` when `v` is linearly independent over `ℝ`.
- `wienerGain`, `wienerFilterLp`, `excessErrorFrobeniusSq`: optimal block Wiener gains and excess
  Frobenius risk.
- `norm_sq_sub_sum_applyMatrixLp_eq`: exact excess-error Pythagorean identity
  `‖x - ∑ j, T_j w_j‖_{L²}^2 = ‖x - P_p(x, w)‖_{L²}^2 + J₁(x, w, T)`.
- `norm_sq_sub_wienerFilterLp_eq`, `norm_sq_sub_wienerFilterLp_le`: closed-form optimal Wiener
  error and optimality inequality.
- `continuousAt_pinv_of_isUnit`, `tendsto_norm_sq_sub_sum_applyMatrixLp_of_posDef`: continuity of
  `Matrix.pinv` at invertible matrices and asymptotic convergence of sample-based plug-in filters.

## References

* Anatoli Torokhti, *Interpolation Estimator for Infinite Sets of Random Vectors*,
  arXiv:2111.02141 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace PaperLib.ProbabilityTheory

local instance instNonUnitalCFCMatrixRealWP (n : Type*) [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-! ### Mutual orthogonality and sequential matrix Gram–Schmidt orthogonalization -/

section Orthogonalization

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A family `w : ι → Lp (EuclideanSpace ℝ n) 2 μ` is mutually orthogonal if
`crossMoment μ (w i) (w j) = 0` for all `i ≠ j`. -/
@[expose]
def MutuallyOrthogonalVec {ι n : Type*} [Fintype n]
    (w : ι → Lp (EuclideanSpace ℝ n) 2 μ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → crossMoment μ (w i) (w j) = 0

/-- Definitional characterization of `PaperLib.ProbabilityTheory.MutuallyOrthogonalVec`. -/
theorem mutuallyOrthogonalVec_def {ι n : Type*} [Fintype n]
    (w : ι → Lp (EuclideanSpace ℝ n) 2 μ) :
    MutuallyOrthogonalVec μ w ↔ ∀ ⦃i j : ι⦄, i ≠ j → crossMoment μ (w i) (w j) = 0 := Iff.rfl

/-- Equivalence characterization of `PaperLib.ProbabilityTheory.MutuallyOrthogonalVec`. -/
@[grind =]
theorem mutuallyOrthogonalVec_iff {ι n : Type*} [Fintype n]
    (w : ι → Lp (EuclideanSpace ℝ n) 2 μ) :
    MutuallyOrthogonalVec μ w ↔ ∀ ⦃i j : ι⦄, i ≠ j → crossMoment μ (w i) (w j) = 0 := Iff.rfl

/-- Mutually orthogonal signals remain orthogonal in `L²(μ, ℝ^m)` after applying arbitrary
matrix operators `applyMatrixLp μ A` and `applyMatrixLp μ B`. -/
theorem inner_applyMatrixLp_eq_zero_of_mutuallyOrthogonalVec {ι m n : Type*}
    [Fintype m] [Fintype n] {w : ι → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w) {i j : ι} (hij : i ≠ j)
    (A B : Matrix m n ℝ) :
    ⟪applyMatrixLp μ A (w i), applyMatrixLp μ B (w j)⟫_ℝ = 0 := by
  rw [inner_applyMatrixLp_eq_frobenius_inner, crossMoment_applyMatrixLp_left,
    hw hij.symm, Matrix.mul_zero, inner_zero_right]

/-- Pythagorean identity for a finite sum of matrix operators applied to mutually orthogonal
signals. -/
theorem norm_sq_sum_applyMatrixLp_of_mutuallyOrthogonalVec {ι m n : Type*}
    [Fintype m] [Fintype n] (s : Finset ι)
    {w : ι → Lp (EuclideanSpace ℝ n) 2 μ} (hw : MutuallyOrthogonalVec μ w)
    (T : ι → Matrix m n ℝ) :
    ‖∑ j ∈ s, applyMatrixLp μ (T j) (w j)‖ ^ 2 =
      ∑ j ∈ s, ‖applyMatrixLp μ (T j) (w j)‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
      have horth :
          ⟪applyMatrixLp μ (T a) (w a), ∑ j ∈ s, applyMatrixLp μ (T j) (w j)⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
        exact inner_applyMatrixLp_eq_zero_of_mutuallyOrthogonalVec μ hw haj (T a) (T j)
      rw [horth, mul_zero, add_zero]

private def orthogonalizeAux {n : Type*} [Fintype n] [DecidableEq n]
    (v : ℕ → Lp (EuclideanSpace ℝ n) 2 μ) (M : ℕ → ℕ → Matrix n n ℝ) :
    ℕ → Lp (EuclideanSpace ℝ n) 2 μ :=
  fun k ↦ Nat.strongRecOn (motive := fun _ ↦ Lp (EuclideanSpace ℝ n) 2 μ) k fun i ih ↦
    v i - ∑ l : Fin i,
      let wl := ih l.val l.isLt
      let Sll := crossMoment μ wl wl
      let Kil := crossMoment μ (v i) wl * Sll.pinv + M i l.val * (1 - Sll * Sll.pinv)
      applyMatrixLp μ Kil wl

private lemma orthogonalizeAux_eq {n : Type*} [Fintype n] [DecidableEq n]
    (v : ℕ → Lp (EuclideanSpace ℝ n) 2 μ) (M : ℕ → ℕ → Matrix n n ℝ) (i : ℕ) :
    orthogonalizeAux μ v M i = v i - ∑ l : Fin i,
      let wl := orthogonalizeAux μ v M l.val
      let Sll := crossMoment μ wl wl
      let Kil := crossMoment μ (v i) wl * Sll.pinv + M i l.val * (1 - Sll * Sll.pinv)
      applyMatrixLp μ Kil wl := by
  rw [orthogonalizeAux, Nat.strongRecOn_eq]
  rfl

private lemma orthogonalizeAux_orthog {n : Type*} [Fintype n] [DecidableEq n]
    (v : ℕ → Lp (EuclideanSpace ℝ n) 2 μ) (M : ℕ → ℕ → Matrix n n ℝ) :
    ∀ i j : ℕ, j < i →
      crossMoment μ (orthogonalizeAux μ v M i) (orthogonalizeAux μ v M j) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro j hj
      rw [orthogonalizeAux_eq μ v M i, crossMoment_sub_left, crossMoment_sum_left]
      simp only [crossMoment_applyMatrixLp_left]
      have hterm : ∀ l : Fin i,
          (let wl := orthogonalizeAux μ v M l.val
           let Sll := crossMoment μ wl wl
           let Kil := crossMoment μ (v i) wl * Sll.pinv + M i l.val * (1 - Sll * Sll.pinv)
           Kil * crossMoment μ wl (orthogonalizeAux μ v M j)) =
          if l.val = j then crossMoment μ (v i) (orthogonalizeAux μ v M j) else 0 := by
        intro l
        dsimp only
        split_ifs with hlj
        · subst hlj
          set wj := orthogonalizeAux μ v M l.val
          set Sjj := crossMoment μ wj wj
          have h1 : crossMoment μ (v i) wj * Sjj.pinv * Sjj = crossMoment μ (v i) wj :=
            crossMoment_mul_pinv_mul_self μ (v i) wj
          rw [Matrix.add_mul, h1, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_pinv_mul_self Sjj, sub_self, Matrix.mul_zero, add_zero]
        · rcases lt_trichotomy l.val j with hlt | heq | hgt
          · have h0 :
                crossMoment μ (orthogonalizeAux μ v M l.val) (orthogonalizeAux μ v M j) = 0 := by
              rw [← Matrix.transpose_transpose
                (crossMoment μ (orthogonalizeAux μ v M l.val) (orthogonalizeAux μ v M j)),
                crossMoment_transpose, ih j hj l.val hlt, Matrix.transpose_zero]
            rw [h0, Matrix.mul_zero]
          · exact False.elim (hlj heq)
          · rw [ih l.val l.isLt j hgt, Matrix.mul_zero]
      have hsum : (∑ l : Fin i,
          (let wl := orthogonalizeAux μ v M l.val
           let Sll := crossMoment μ wl wl
           let Kil := crossMoment μ (v i) wl * Sll.pinv + M i l.val * (1 - Sll * Sll.pinv)
           Kil * crossMoment μ wl (orthogonalizeAux μ v M j))) =
          crossMoment μ (v i) (orthogonalizeAux μ v M j) := by
        rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro b _ hb
          have hbval : b.val ≠ j := fun h ↦ hb (Fin.ext h)
          simp [hbval]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ (⟨j, hj⟩ : Fin i)))
      rw [hsum, sub_self]

private def extendSeqLp {n : Type*} [Fintype n] {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) (i : ℕ) :
    Lp (EuclideanSpace ℝ n) 2 μ :=
  if h : i < p then v ⟨i, h⟩ else 0

private def extendSeqMat {n : Type*} {p : ℕ}
    (M : Fin p → Fin p → Matrix n n ℝ) (i j : ℕ) : Matrix n n ℝ :=
  if hi : i < p then (if hj : j < p then M ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0

/-- Sequential matrix Gram–Schmidt orthogonalization of a finite tuple `v : Fin p → L²(μ, ℝ^n)`
with slack matrices `M : Fin p → Fin p → Matrix n n ℝ`. -/
@[expose]
def orthogonalizeVec {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i : Fin p) :
    Lp (EuclideanSpace ℝ n) 2 μ :=
  Nat.strongRecOn (motive := fun _ ↦ Lp (EuclideanSpace ℝ n) 2 μ) i.val fun k ih ↦
    if hk : k < p then
      v ⟨k, hk⟩ - ∑ l : Fin k,
        let wl := ih l.val l.isLt
        let Sll := crossMoment μ wl wl
        let Kil := crossMoment μ (v ⟨k, hk⟩) wl * Sll.pinv +
          M ⟨k, hk⟩ ⟨l.val, lt_trans l.isLt hk⟩ * (1 - Sll * Sll.pinv)
        applyMatrixLp μ Kil wl
    else 0

private lemma dite_lt_self {α : Type*} {k p : ℕ} (hk : k < p)
    (f : k < p → α) (g : ¬ k < p → α) :
    (if h : k < p then f h else g h) = f hk := by
  split_ifs
  rfl

private lemma orthogonalizeVec_eq_aux {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) :
    ∀ k : ℕ, (hk : k < p) →
      orthogonalizeVec μ v M ⟨k, hk⟩ =
        orthogonalizeAux μ (extendSeqLp μ v) (extendSeqMat M) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk
      rw [orthogonalizeVec, Nat.strongRecOn_eq, dite_lt_self hk, orthogonalizeAux_eq]
      have hvk : extendSeqLp μ v k = v ⟨k, hk⟩ := by simp [extendSeqLp, hk]
      rw [hvk]
      refine congrArg (v ⟨k, hk⟩ - ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
      have hl : l.val < p := lt_trans l.isLt hk
      have hM : extendSeqMat M k l.val = M ⟨k, hk⟩ ⟨l.val, hl⟩ := by
        simp [extendSeqMat, hk, hl]
      change applyMatrixLp μ
        (crossMoment μ (v ⟨k, hk⟩) (orthogonalizeVec μ v M ⟨l.val, hl⟩) *
          (crossMoment μ (orthogonalizeVec μ v M ⟨l.val, hl⟩)
            (orthogonalizeVec μ v M ⟨l.val, hl⟩)).pinv +
          M ⟨k, hk⟩ ⟨l.val, hl⟩ * (1 - crossMoment μ (orthogonalizeVec μ v M ⟨l.val, hl⟩)
            (orthogonalizeVec μ v M ⟨l.val, hl⟩) *
            (crossMoment μ (orthogonalizeVec μ v M ⟨l.val, hl⟩)
              (orthogonalizeVec μ v M ⟨l.val, hl⟩)).pinv))
        (orthogonalizeVec μ v M ⟨l.val, hl⟩) = _
      rw [ih l.val l.isLt hl, hM]

/-- Gain matrix `K_{i,l} = E_{v_i w_l} E_{w_l w_l}⁺ + M_{i,l}(I - E_{w_l w_l} E_{w_l w_l}⁺)` used at
step `(i, l)` in `PaperLib.ProbabilityTheory.orthogonalizeVec`. -/
@[expose]
def gramSchmidtGain {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i l : Fin p) : Matrix n n ℝ :=
  let wl := orthogonalizeVec μ v M l
  let Sll := crossMoment μ wl wl
  crossMoment μ (v i) wl * Sll.pinv + M i l * (1 - Sll * Sll.pinv)

/-- Recursive formula for `PaperLib.ProbabilityTheory.orthogonalizeVec`:
`w_i = v_i - ∑_{l < i} applyMatrixLp μ (K_{i,l}) (w_l)`. -/
theorem orthogonalizeVec_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (i : Fin p) :
    orthogonalizeVec μ v M i = v i - ∑ l : Fin i.val,
      let l' : Fin p := ⟨l.val, lt_trans l.isLt i.isLt⟩
      applyMatrixLp μ (gramSchmidtGain μ v M i l') (orthogonalizeVec μ v M l') := by
  rw [orthogonalizeVec_eq_aux μ v M i.val i.isLt, orthogonalizeAux_eq]
  have hvi : extendSeqLp μ v i.val = v i := by simp [extendSeqLp, i.isLt]
  rw [hvi]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : l.val < p := lt_trans l.isLt i.isLt
  have hM : extendSeqMat M i.val l.val = M i ⟨l.val, hl⟩ := by
    simp [extendSeqMat, i.isLt, hl]
  simp only [gramSchmidtGain, orthogonalizeVec_eq_aux μ v M l.val hl, hM]

/-- Base case `i = 0` of `PaperLib.ProbabilityTheory.orthogonalizeVec`: `w_0 = v_0`. -/
theorem orthogonalizeVec_zero {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) (hp : 0 < p) :
    orthogonalizeVec μ v M ⟨0, hp⟩ = v ⟨0, hp⟩ := by
  rw [orthogonalizeVec_eq]
  simp

/-- Unconditional mutual orthogonality of `PaperLib.ProbabilityTheory.orthogonalizeVec μ v M` for
any tuple `v` and any slack matrices `M`, without invertibility or linear independence
hypotheses. -/
theorem mutuallyOrthogonalVec_orthogonalizeVec {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Fin p → Fin p → Matrix n n ℝ) :
    MutuallyOrthogonalVec μ (orthogonalizeVec μ v M) := by
  intro i j hij
  rw [orthogonalizeVec_eq_aux μ v M i.val i.isLt, orthogonalizeVec_eq_aux μ v M j.val j.isLt]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · rw [← Matrix.transpose_transpose
      (crossMoment μ (orthogonalizeAux μ (extendSeqLp μ v) (extendSeqMat M) i.val)
        (orthogonalizeAux μ (extendSeqLp μ v) (extendSeqMat M) j.val)), crossMoment_transpose]
    exact (congrArg Matrix.transpose
      (orthogonalizeAux_orthog μ (extendSeqLp μ v) (extendSeqMat M) j.val i.val hlt)).trans
      Matrix.transpose_zero
  · exact orthogonalizeAux_orthog μ (extendSeqLp μ v) (extendSeqMat M) i.val j.val hgt

/-- Bounded linear operator realization: when `v : Fin p → L²(μ, ℝ^n)` is linearly independent over
`ℝ`, there exist continuous linear operators `R_i : L²(μ, ℝ^n) →L[ℝ] L²(μ, ℝ^n)` satisfying
`R_i (v_i) = orthogonalizeVec μ v M i` for every `i : Fin p`. -/
theorem exists_continuousLinearMap_orthogonalizeVec {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} {v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ} (hv : LinearIndependent ℝ v)
    (M : Fin p → Fin p → Matrix n n ℝ) :
    ∃ R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ),
      ∀ i : Fin p, R i (v i) = orthogonalizeVec μ v M i := by
  classical
  let V : Submodule ℝ (Lp (EuclideanSpace ℝ n) 2 μ) := Submodule.span ℝ (Set.range v)
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b : Module.Basis (Fin p) ℝ V := Module.Basis.span hv
  let proj : Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] V :=
    V.starProjection.codRestrict V (Submodule.starProjection_apply_mem V)
  refine ⟨fun i ↦ (b.constr ℝ fun j ↦
    if j = i then orthogonalizeVec μ v M i else 0).toContinuousLinearMap.comp proj, fun i ↦ ?_⟩
  have hvi : v i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have hb : b i = ⟨v i, hvi⟩ := Module.Basis.span_apply hv i
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  change (b.constr ℝ fun j ↦ if j = i then orthogonalizeVec μ v M i else 0) (proj (v i)) =
    orthogonalizeVec μ v M i
  have hproj : proj (v i) = b i := by
    rw [hb]
    exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hvi)
  rw [hproj, Module.Basis.constr_basis]
  simp

end Orthogonalization

/-! ### Optimal orthogonal block Wiener filter and Pythagorean excess-error identity -/

section WienerFilter

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Optimal block Wiener gain matrix `T_j⋆ = E_{x w_j} E_{w_j w_j}⁺`. -/
@[expose]
def wienerGain {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (w : Lp (EuclideanSpace ℝ n) 2 μ) : Matrix m n ℝ :=
  crossMoment μ x w * (crossMoment μ w w).pinv

/-- Definitional characterization of `PaperLib.ProbabilityTheory.wienerGain`. -/
theorem wienerGain_def {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (w : Lp (EuclideanSpace ℝ n) 2 μ) :
    wienerGain μ x w = crossMoment μ x w * (crossMoment μ w w).pinv := rfl

/-- Optimal orthogonal block Wiener filter
`P_p(x, w) = ∑ j, applyMatrixLp μ (wienerGain μ x (w j)) (w j)`. -/
@[expose]
def wienerFilterLp {m n : Type*} [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    Lp (EuclideanSpace ℝ m) 2 μ :=
  ∑ j : Fin p, applyMatrixLp μ (wienerGain μ x (w j)) (w j)

/-- Definitional characterization of `PaperLib.ProbabilityTheory.wienerFilterLp`. -/
theorem wienerFilterLp_def {m n : Type*} [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    wienerFilterLp μ x w = ∑ j : Fin p, applyMatrixLp μ (wienerGain μ x (w j)) (w j) := rfl

/-- Excess squared Frobenius risk
`J₁(x, w, T) = ∑ j, ‖T_j E_{w_j w_j}^{1/2} - E_{x w_j} (E_{w_j w_j}^{1/2})⁺‖_F^2`. -/
@[expose]
def excessErrorFrobeniusSq {m n : Type*} [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (T : Fin p → Matrix m n ℝ) : ℝ :=
  ∑ j : Fin p,
    ‖T j * CFC.sqrt (crossMoment μ (w j) (w j)) -
      crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2

/-- Definitional characterization of `PaperLib.ProbabilityTheory.excessErrorFrobeniusSq`. -/
theorem excessErrorFrobeniusSq_def {m n : Type*} [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (T : Fin p → Matrix m n ℝ) :
    excessErrorFrobeniusSq μ x w T = ∑ j : Fin p,
      ‖T j * CFC.sqrt (crossMoment μ (w j) (w j)) -
        crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 := rfl

private lemma inner_matrix_sqrt_mul_pinv {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (w : Lp (EuclideanSpace ℝ n) 2 μ) (T : Matrix m n ℝ) :
    ⟪T * CFC.sqrt (crossMoment μ w w),
      crossMoment μ x w * (CFC.sqrt (crossMoment μ w w)).pinv⟫_ℝ =
      ⟪applyMatrixLp μ T w, x⟫_ℝ := by
  classical
  let S := crossMoment μ w w
  let R := CFC.sqrt S
  let C := crossMoment μ x w
  have hS : S.PosSemidef := posSemidef_crossMoment_self μ w
  have hR_sym : R.IsSymm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm
  rw [inner_applyMatrixLp_eq_frobenius_inner, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hR_sym.eq,
    Matrix.trace_mul_comm (R * Tᵀ), Matrix.mul_assoc C R.pinv (R * Tᵀ),
    ← Matrix.mul_assoc R.pinv R Tᵀ, ← Matrix.mul_assoc C (R.pinv * R) Tᵀ,
    ← Matrix.mul_assoc C R.pinv R, crossMoment_mul_pinv_sqrt_mul_sqrt μ x w,
    Matrix.trace_mul_comm]

private lemma norm_sq_sub_sum_applyMatrixLp_expand {m n : Type*}
    [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) {w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w) (T : Fin p → Matrix m n ℝ) :
    ‖x - ∑ j : Fin p, applyMatrixLp μ (T j) (w j)‖ ^ 2 =
      (‖CFC.sqrt (crossMoment μ x x)‖ ^ 2 -
        ∑ j : Fin p,
          ‖crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2) +
      excessErrorFrobeniusSq μ x w T := by
  let u : Fin p → Lp (EuclideanSpace ℝ m) 2 μ := fun j ↦ applyMatrixLp μ (T j) (w j)
  have hpyth : ‖∑ j : Fin p, u j‖ ^ 2 = ∑ j : Fin p, ‖u j‖ ^ 2 :=
    norm_sq_sum_applyMatrixLp_of_mutuallyOrthogonalVec μ Finset.univ hw T
  have hinner : ⟪x, ∑ j : Fin p, u j⟫_ℝ = ∑ j : Fin p, ⟪u j, x⟫_ℝ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
  have hterm : ∀ j : Fin p, ‖u j‖ ^ 2 - 2 * ⟪u j, x⟫_ℝ =
      ‖T j * CFC.sqrt (crossMoment μ (w j) (w j)) -
        crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 -
      ‖crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 := by
    intro j
    rw [norm_sq_applyMatrixLp μ (T j) (w j), ← inner_matrix_sqrt_mul_pinv μ x (w j) (T j),
      norm_sub_sq_real]
    ring
  rw [norm_sub_sq_real, hpyth, hinner, ← norm_sq_eq_frobenius_norm_sq_sqrt μ x]
  calc ‖x‖ ^ 2 - 2 * ∑ j : Fin p, ⟪u j, x⟫_ℝ + ∑ j : Fin p, ‖u j‖ ^ 2
      = ‖x‖ ^ 2 + ∑ j : Fin p, (‖u j‖ ^ 2 - 2 * ⟪u j, x⟫_ℝ) := by
          rw [Finset.mul_sum, Finset.sum_sub_distrib]
          ring
    _ = ‖x‖ ^ 2 + ∑ j : Fin p,
          (‖T j * CFC.sqrt (crossMoment μ (w j) (w j)) -
            crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 -
          ‖crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2) := by
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    _ = (‖x‖ ^ 2 -
          ∑ j : Fin p,
            ‖crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2) +
        excessErrorFrobeniusSq μ x w T := by
          rw [Finset.sum_sub_distrib, excessErrorFrobeniusSq_def]
          ring

/-- Closed-form optimal Wiener error identity: for mutually orthogonal `w`,
`‖x - wienerFilterLp μ x w‖ ^ 2` equals
`‖CFC.sqrt (crossMoment μ x x)‖ ^ 2 -`
`∑ j, ‖crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2`. -/
theorem norm_sq_sub_wienerFilterLp_eq {m n : Type*}
    [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) {w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w) :
    ‖x - wienerFilterLp μ x w‖ ^ 2 =
      ‖CFC.sqrt (crossMoment μ x x)‖ ^ 2 -
        ∑ j : Fin p,
          ‖crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 := by
  rw [wienerFilterLp_def, norm_sq_sub_sum_applyMatrixLp_expand μ x hw]
  have hexcess : excessErrorFrobeniusSq μ x w (fun j ↦ wienerGain μ x (w j)) = 0 := by
    rw [excessErrorFrobeniusSq_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [wienerGain_def, Matrix.mul_assoc,
      ← pinv_cfc_sqrt_eq_pinv_mul_sqrt (posSemidef_crossMoment_self μ (w j)), sub_self, norm_zero,
      sq, zero_mul]
  rw [hexcess, add_zero]

/-- Exact Pythagorean excess-error decomposition for any matrix filter on mutually orthogonal
signals: `‖x - ∑ j, applyMatrixLp μ (T j) (w j)‖ ^ 2` equals
`‖x - wienerFilterLp μ x w‖ ^ 2 + excessErrorFrobeniusSq μ x w T`. -/
theorem norm_sq_sub_sum_applyMatrixLp_eq {m n : Type*}
    [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) {w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w) (T : Fin p → Matrix m n ℝ) :
    ‖x - ∑ j : Fin p, applyMatrixLp μ (T j) (w j)‖ ^ 2 =
      ‖x - wienerFilterLp μ x w‖ ^ 2 + excessErrorFrobeniusSq μ x w T := by
  rw [norm_sq_sub_sum_applyMatrixLp_expand μ x hw T, norm_sq_sub_wienerFilterLp_eq μ x hw]

/-- Optimality of `PaperLib.ProbabilityTheory.wienerFilterLp` among all linear matrix
combinations of mutually orthogonal signals. -/
theorem norm_sq_sub_wienerFilterLp_le {m n : Type*}
    [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) {w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w) (T : Fin p → Matrix m n ℝ) :
    ‖x - wienerFilterLp μ x w‖ ^ 2 ≤ ‖x - ∑ j : Fin p, applyMatrixLp μ (T j) (w j)‖ ^ 2 := by
  rw [norm_sq_sub_sum_applyMatrixLp_eq μ x hw T]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Equality characterization for `PaperLib.ProbabilityTheory.wienerFilterLp` optimality. -/
theorem norm_sq_sub_wienerFilterLp_eq_iff {m n : Type*}
    [Fintype m] [Fintype n] {p : ℕ}
    (x : Lp (EuclideanSpace ℝ m) 2 μ) {w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w) (T : Fin p → Matrix m n ℝ) :
    ‖x - ∑ j : Fin p, applyMatrixLp μ (T j) (w j)‖ ^ 2 = ‖x - wienerFilterLp μ x w‖ ^ 2 ↔
      ∀ j : Fin p, T j * CFC.sqrt (crossMoment μ (w j) (w j)) =
        crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv := by
  rw [norm_sq_sub_sum_applyMatrixLp_eq μ x hw T, add_eq_left, excessErrorFrobeniusSq_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ by rw [h j, sub_self, norm_zero, sq, zero_mul]⟩
  have hj := h j (Finset.mem_univ j)
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hj
  exact hj

end WienerFilter

/-! ### Continuity of pseudoinverses at units and asymptotic filter convergence -/

section Convergence

private lemma tendsto_sum_of {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_mul {α k m n : Type*} [Fintype m] {l : Filter α}
    {A : α → Matrix k m ℝ} {B : α → Matrix m n ℝ} {A₀ : Matrix k m ℝ} {B₀ : Matrix m n ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun a ↦ A a * B a) l (𝓝 (A₀ * B₀)) := by
  have hcont : Continuous (fun p : Matrix k m ℝ × Matrix m n ℝ ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact (hcont.continuousAt (x := (A₀, B₀))).tendsto.comp (hA.prodMk_nhds hB)

/-- Continuity of `Matrix.pinv` at any invertible square real matrix `S : Matrix n n ℝ`. -/
theorem continuousAt_pinv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : IsUnit S) :
    ContinuousAt (Matrix.pinv : Matrix n n ℝ → Matrix n n ℝ) S := by
  have hdet_ne : S.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det S).mp hS).ne_zero
  have hinv_cont : ContinuousAt (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) S := by
    have hinv_eq : (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) = fun M ↦ M.det⁻¹ • M.adjugate := by
      ext M i j; simp [Matrix.inv_def]
    rw [hinv_eq]
    exact ((continuousAt_inv₀ hdet_ne).comp continuous_id.matrix_det.continuousAt).smul
      continuous_id.matrix_adjugate.continuousAt
  have hev : ∀ᶠ M in 𝓝 S, Matrix.pinv M = M⁻¹ := by
    have hopen : IsOpen {M : Matrix n n ℝ | M.det ≠ 0} :=
      isOpen_ne.preimage continuous_id.matrix_det
    filter_upwards [hopen.mem_nhds hdet_ne] with M hM
    exact Matrix.IsUnit.pinv_eq_inv ((Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hM))
  exact hinv_cont.congr_of_eventuallyEq hev

/-- Asymptotic convergence of plug-in interpolation gain matrices when auto-moments are positive
definite. -/
theorem tendsto_wienerGain_of_posDef {Ω α m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype m] [Fintype n] [DecidableEq n] {l : Filter α}
    {x : Lp (EuclideanSpace ℝ m) 2 μ} {w : Lp (EuclideanSpace ℝ n) 2 μ}
    (hw_pos : (crossMoment μ w w).PosDef)
    {xSeq : α → Lp (EuclideanSpace ℝ m) 2 μ} {zSeq : α → Lp (EuclideanSpace ℝ n) 2 μ}
    (hx : Tendsto xSeq l (𝓝 x)) (hz : Tendsto zSeq l (𝓝 w))
    (A : α → Matrix m n ℝ) :
    Tendsto (fun a ↦
      let S := crossMoment μ (zSeq a) (zSeq a)
      crossMoment μ (xSeq a) (zSeq a) * S.pinv + A a * (1 - S * S.pinv)) l
      (𝓝 (wienerGain μ x w)) := by
  have hcross : Tendsto (fun a ↦ crossMoment μ (xSeq a) (zSeq a)) l (𝓝 (crossMoment μ x w)) :=
    ((continuous_crossMoment μ).continuousAt (x := (x, w))).tendsto.comp (hx.prodMk_nhds hz)
  have hgram : Tendsto (fun a ↦ crossMoment μ (zSeq a) (zSeq a)) l (𝓝 (crossMoment μ w w)) :=
    ((continuous_crossMoment μ).continuousAt (x := (w, w))).tendsto.comp (hz.prodMk_nhds hz)
  have hpinv : Tendsto (fun a ↦ (crossMoment μ (zSeq a) (zSeq a)).pinv) l
      (𝓝 (crossMoment μ w w).pinv) :=
    (continuousAt_pinv_of_isUnit hw_pos.isUnit).tendsto.comp hgram
  have hdet_ne : (crossMoment μ w w).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hw_pos.isUnit).ne_zero
  have hev_zero : ∀ᶠ a in l,
      A a * (1 - crossMoment μ (zSeq a) (zSeq a) * (crossMoment μ (zSeq a) (zSeq a)).pinv) = 0 := by
    have hdet_tend : Tendsto (fun a ↦ (crossMoment μ (zSeq a) (zSeq a)).det) l
        (𝓝 (crossMoment μ w w).det) :=
      continuous_id.matrix_det.continuousAt.tendsto.comp hgram
    filter_upwards [hdet_tend (isOpen_ne.mem_nhds hdet_ne)] with a ha
    have hu : IsUnit (crossMoment μ (zSeq a) (zSeq a)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit ha)
    rw [Matrix.IsUnit.pinv_eq_inv hu, Matrix.mul_nonsing_inv _ (Ne.isUnit ha), sub_self,
      Matrix.mul_zero]
  have hprod : Tendsto (fun a ↦
      crossMoment μ (xSeq a) (zSeq a) * (crossMoment μ (zSeq a) (zSeq a)).pinv) l
      (𝓝 (wienerGain μ x w)) :=
    tendsto_matrix_mul hcross hpinv
  refine Tendsto.congr' ?_ hprod
  filter_upwards [hev_zero] with a ha
  simp [ha]

/-- Asymptotic optimality in `L²` norm squared for plug-in matrix filters when each
`crossMoment μ (w j) (w j)` is positive definite. -/
theorem tendsto_norm_sq_sub_sum_applyMatrixLp_of_posDef {Ω α m n : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℕ} {l : Filter α}
    {x : Lp (EuclideanSpace ℝ m) 2 μ} {w : Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hw : MutuallyOrthogonalVec μ w)
    (hw_pos : ∀ j : Fin p, (crossMoment μ (w j) (w j)).PosDef)
    {xSeq : α → Lp (EuclideanSpace ℝ m) 2 μ} {zSeq : α → Fin p → Lp (EuclideanSpace ℝ n) 2 μ}
    (hx : Tendsto xSeq l (𝓝 x)) (hz : ∀ j : Fin p, Tendsto (fun a ↦ zSeq a j) l (𝓝 (w j)))
    (A : α → Fin p → Matrix m n ℝ) :
    Tendsto (fun a ↦
      let T : Fin p → Matrix m n ℝ := fun j ↦
        let S := crossMoment μ (zSeq a j) (zSeq a j)
        crossMoment μ (xSeq a) (zSeq a j) * S.pinv + A a j * (1 - S * S.pinv)
      ‖x - ∑ j : Fin p, applyMatrixLp μ (T j) (w j)‖ ^ 2) l
      (𝓝 (‖x - wienerFilterLp μ x w‖ ^ 2)) := by
  have hJ1 : Tendsto (fun a ↦
      excessErrorFrobeniusSq μ x w (fun j ↦
        let S := crossMoment μ (zSeq a j) (zSeq a j)
        crossMoment μ (xSeq a) (zSeq a j) * S.pinv + A a j * (1 - S * S.pinv))) l (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin p)))]
    refine tendsto_sum_of Finset.univ fun j _ ↦ ?_
    have hgain := tendsto_wienerGain_of_posDef μ (hw_pos j) hx (hz j) (fun a ↦ A a j)
    have hmul : Tendsto (fun a ↦
        (let S := crossMoment μ (zSeq a j) (zSeq a j)
         crossMoment μ (xSeq a) (zSeq a j) * S.pinv + A a j * (1 - S * S.pinv)) *
          CFC.sqrt (crossMoment μ (w j) (w j))) l
        (𝓝 (wienerGain μ x (w j) * CFC.sqrt (crossMoment μ (w j) (w j)))) :=
      tendsto_matrix_mul hgain tendsto_const_nhds
    have hsub : Tendsto (fun a ↦
        ‖(let S := crossMoment μ (zSeq a j) (zSeq a j)
          crossMoment μ (xSeq a) (zSeq a j) * S.pinv + A a j * (1 - S * S.pinv)) *
          CFC.sqrt (crossMoment μ (w j) (w j)) -
          crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2) l
        (𝓝 (‖wienerGain μ x (w j) * CFC.sqrt (crossMoment μ (w j) (w j)) -
          crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2)) :=
      ((hmul.sub (tendsto_const_nhds
        (x := crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv))).norm).pow 2
    have hzero : ‖wienerGain μ x (w j) * CFC.sqrt (crossMoment μ (w j) (w j)) -
        crossMoment μ x (w j) * (CFC.sqrt (crossMoment μ (w j) (w j))).pinv‖ ^ 2 = 0 := by
      rw [wienerGain_def, Matrix.mul_assoc,
        ← pinv_cfc_sqrt_eq_pinv_mul_sqrt (posSemidef_crossMoment_self μ (w j)), sub_self,
        norm_zero, sq, zero_mul]
    rwa [hzero] at hsub
  have heq : Tendsto (fun a ↦
      ‖x - wienerFilterLp μ x w‖ ^ 2 +
      excessErrorFrobeniusSq μ x w (fun j ↦
        let S := crossMoment μ (zSeq a j) (zSeq a j)
        crossMoment μ (xSeq a) (zSeq a j) * S.pinv + A a j * (1 - S * S.pinv))) l
      (𝓝 (‖x - wienerFilterLp μ x w‖ ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hJ1
  refine heq.congr fun a ↦ ?_
  exact (norm_sq_sub_sum_applyMatrixLp_eq μ x hw _).symm

end Convergence

end PaperLib.ProbabilityTheory
