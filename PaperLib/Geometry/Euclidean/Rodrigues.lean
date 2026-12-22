module

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Data.Matrix.DotProduct

/-!
# Rodrigues' Formula, Eigenaxis Extraction, Angle-Vector Chart, and Quaternions on $\mathrm{SO}(3)$

Under standard Lean axioms, this module develops the Lie-algebraic, exponential, spectral-axis,
angle-vector, and quaternionic geometry of three-dimensional rotations, building on
`TauCeti.crossProductMatrix`, `TauCeti.soThreeEquiv`, `Dynamics.skewAxialVec`, and
`Dynamics.exists_eulerZXZ_eq`:

1. **Quadratic and cubic identities for hat matrices**: ring-general identities for
   `TauCeti.crossProductMatrix R x ^ 2`, its vector action, cube, and trace.
2. **Rodrigues' exponential formula**: closed-form trigonometric expansion of
   `NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)` and its inverse/transpose for unit axes
   `n`, proved via `Dynamics.eq_exp_mul_of_deriv_eq_const_mul`, along with its trace formula
   `1 + 2 * Real.cos θ`, fixed-axis characterization, and axis–angle uniqueness.
3. **Trace bounds, eigenangle, and eigenaxis on $\mathrm{SO}(3)$**: trace range `[-1, 3]` and
   identity characterization `R.trace = 3 ↔ R = 1` via `Dynamics.exists_eulerZXZ_eq`,
   `Matrix.eigenangle`, `Matrix.eigenaxis`, Cayley–Hamilton skew-norm identity, axis preservation,
   and global exponential surjectivity onto `Matrix.specialOrthogonalGroup (Fin 3) ℝ` including
   the symmetric half-turn locus `R.trace = -1`.
4. **Angle-vector chart `Matrix.angleVectorRot`**: continuous surjection from the closed ball
   `v ⬝ᵥ v ≤ π ^ 2` onto `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, injective on the open ball
   `v ⬝ᵥ v < π ^ 2`, identifying antipodal boundary points `±(π • n)`.
5. **Unit quaternions to $\mathrm{SO}(3)$**: `Quaternion.imVec` and `Quaternion.toSO3` over any
   commutative ring, conjugation action on pure imaginary quaternions, unit-quaternion
   anti-homomorphism and `SO(3)` membership, and identification with `exp (-θ • n̂)` over `ℝ`.
6. **Positive and negative witnesses**: Rodrigues specialization to `Dynamics.rotMatZ`, eigenaxis
   extraction on `Dynamics.rotMatZ (Real.pi / 2)`, nontrivial cyclic-permutation unit-quaternion
   matrix, and non-orthogonality of `Quaternion.toSO3` on non-unit imaginary quaternions.

## Main declarations

* `Matrix.trace_crossProductMatrix`, `Matrix.crossProductMatrix_sq`,
  `Matrix.crossProductMatrix_sq_mulVec`, `Matrix.crossProductMatrix_cube`,
  `Matrix.trace_crossProductMatrix_sq`.
* `Matrix.exp_smul_crossProductMatrix_of_unit`, `Matrix.exp_neg_smul_crossProductMatrix_of_unit`,
  `Matrix.trace_exp_smul_crossProductMatrix_of_unit`,
  `Matrix.exp_smul_crossProductMatrix_mulVec_of_unit`,
  `Matrix.exp_smul_crossProductMatrix_eq_one_iff`,
  `Matrix.exp_smul_crossProductMatrix_mulVec_eq_self_iff`,
  `Matrix.exp_smul_crossProductMatrix_eq_iff`.
* `Matrix.neg_one_le_trace_of_mem_specialOrthogonalGroup`,
  `Matrix.trace_le_three_of_mem_specialOrthogonalGroup`,
  `Matrix.trace_eq_three_iff_eq_one_of_mem_specialOrthogonalGroup`, `Matrix.eigenangle`,
  `Matrix.cos_eigenangle_of_mem_specialOrthogonalGroup`,
  `Matrix.sin_eigenangle_pos_of_mem_specialOrthogonalGroup`,
  `Matrix.ne_transpose_iff_trace_bounds_of_mem_specialOrthogonalGroup`, `Matrix.eigenaxis`,
  `Matrix.eigenaxis_dotProduct_self_eq_one`, `Matrix.mulVec_eigenaxis_eq`,
  `Matrix.exp_eigenangle_smul_crossProductMatrix_eigenaxis`,
  `Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup`.
* `Matrix.angleVectorRot`, `Matrix.angleVectorRot_zero`, `Matrix.angleVectorRot_eq_exp`,
  `Matrix.angleVectorRot_smul_exp`, `Matrix.angleVectorRot_neg_pi`,
  `Matrix.angleVectorRot_mem_specialOrthogonalGroup`, `Matrix.angleVectorRot_injOn_openBall`,
  `Matrix.continuous_angleVectorRot`, `Matrix.exists_angleVectorRot_eq`.
* `Quaternion.imVec`, `Quaternion.imVec_star`, `Quaternion.normSq_eq_re_sq_add_dotProduct_imVec`,
  `Quaternion.toSO3`, `Quaternion.toSO3_star`, `Quaternion.toSO3_mul_of_normSq_eq_one`,
  `Quaternion.toSO3_mem_specialOrthogonalGroup`, `Quaternion.toSO3_mulVec_eq_imVec_conj`,
  `Quaternion.toSO3_cos_sin_half`.

## References

* Parham Oveissi, Mohammad Mirtaba, Ankit Goel, *Learning-based Attitude Estimation with Noisy
  Measurements and Unknown Gyro Bias*, arXiv:2401.13092 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

open PaperLib

namespace Matrix

/-! ### 1. Hat-matrix polynomial identities -/

section HatAlgebra

variable {R : Type*} [CommRing R]

/-- Every hat matrix `TauCeti.crossProductMatrix R x` has trace zero. -/
@[simp]
theorem trace_crossProductMatrix (x : Fin 3 → R) :
    (TauCeti.crossProductMatrix R x).trace = 0 := by
  simp [Matrix.trace_fin_three, TauCeti.crossProductMatrix_apply]

/-- Quadratic identity for the hat matrix: $\widehat{x}^2 = x x^\top - (x \cdot x) I_3$. -/
theorem crossProductMatrix_sq (x : Fin 3 → R) :
    TauCeti.crossProductMatrix R x ^ 2 = vecMulVec x x - (x ⬝ᵥ x) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      vecMulVec_apply, dotProduct] <;>
    ring

/-- Vector triple-product action of the squared hat matrix:
$\widehat{x}^2 v = (x \cdot v) x - (x \cdot x) v$. -/
theorem crossProductMatrix_sq_mulVec (x v : Fin 3 → R) :
    (TauCeti.crossProductMatrix R x ^ 2) *ᵥ v = (x ⬝ᵥ v) • x - (x ⬝ᵥ x) • v := by
  rw [pow_two, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, cross_cross_eq_smul_sub_smul', dotProduct_comm]

/-- Cubic identity for the hat matrix: $\widehat{x}^3 = -(x \cdot x) \widehat{x}$. -/
theorem crossProductMatrix_cube (x : Fin 3 → R) :
    TauCeti.crossProductMatrix R x ^ 3 = -((x ⬝ᵥ x) • TauCeti.crossProductMatrix R x) := by
  refine Matrix.mulVecLin_inj.mp (LinearMap.ext fun v ↦ ?_)
  have h3 : TauCeti.crossProductMatrix R x ^ 3 =
      TauCeti.crossProductMatrix R x ^ 2 * TauCeti.crossProductMatrix R x :=
    pow_succ _ 2
  rw [h3, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
    crossProductMatrix_sq_mulVec, TauCeti.crossProductMatrix_mulVec, dot_self_cross, zero_smul,
    zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec]

/-- Trace of the squared hat matrix: $\mathrm{tr}(\widehat{x}^2) = -2 (x \cdot x)$. -/
theorem trace_crossProductMatrix_sq (x : Fin 3 → R) :
    (TauCeti.crossProductMatrix R x ^ 2).trace = -2 * (x ⬝ᵥ x) := by
  rw [crossProductMatrix_sq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin]
  have htr : (vecMulVec x x).trace = x ⬝ᵥ x := by
    simp [Matrix.trace, vecMulVec_apply, dotProduct]
  rw [htr, smul_eq_mul]
  norm_num
  ring

end HatAlgebra

/-! ### 2. Rodrigues' exponential formula -/

section RodriguesExp

/-- **Rodrigues' exponential formula**: for any unit vector `n` (`n ⬝ᵥ n = 1`) and angle `θ`,
$\exp(\theta \widehat{n}) = I_3 + (\sin\theta)\widehat{n} + (1 - \cos\theta)\widehat{n}^2$. -/
theorem exp_smul_crossProductMatrix_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) =
      1 + Real.sin θ • TauCeti.crossProductMatrix ℝ n +
        (1 - Real.cos θ) • TauCeti.crossProductMatrix ℝ n ^ 2 := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ n
  let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ 1 + Real.sin t • N + (1 - Real.cos t) • N ^ 2
  have hN3 : N ^ 3 = -N := by
    change TauCeti.crossProductMatrix ℝ n ^ 3 = -TauCeti.crossProductMatrix ℝ n
    rw [crossProductMatrix_cube, hn, one_smul]
  have hF_ode : ∀ t : ℝ, N * F t = Real.cos t • N + Real.sin t • N ^ 2 := fun t ↦ by
    have hpow : N * N ^ 2 = N ^ 3 := (pow_succ' N 2).symm
    calc N * F t
        = N * 1 + Real.sin t • (N * N) + (1 - Real.cos t) • (N * N ^ 2) := by
            simp only [F, Matrix.mul_add, Matrix.mul_smul]
      _ = N + Real.sin t • N ^ 2 + (1 - Real.cos t) • (-N) := by
            rw [Matrix.mul_one, ← pow_two, hpow, hN3]
      _ = Real.cos t • N + Real.sin t • N ^ 2 := by
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
            ring
  have hderiv : ∀ t ∈ Set.univ, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ F s i j) ((N * F t) i j) t := fun t _ i j ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) 0 t :=
      hasDerivAt_const t _
    have h2 : HasDerivAt (fun s ↦ Real.sin s * N i j) (Real.cos t * N i j) t :=
      (Real.hasDerivAt_sin t).mul_const (N i j)
    have h3 : HasDerivAt (fun s ↦ (1 - Real.cos s) * (N ^ 2) i j)
        (Real.sin t * (N ^ 2) i j) t := by
      have hc := ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).mul_const ((N ^ 2) i j)
      simpa using hc
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [hF_ode t]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add]
  have hsol := Dynamics.eq_exp_mul_of_deriv_eq_const_mul isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) hderiv θ (Set.mem_univ θ)
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0, sub_zero, Matrix.mul_one] at hsol
  exact hsol.symm

/-- **Inverse Rodrigues' exponential formula**: for any unit vector `n` (`n ⬝ᵥ n = 1`) and `θ`,
$\exp(-(\theta \widehat{n})) = I_3 - (\sin\theta)\widehat{n} + (1 - \cos\theta)\widehat{n}^2$. -/
theorem exp_neg_smul_crossProductMatrix_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    NormedSpace.exp (-(θ • TauCeti.crossProductMatrix ℝ n)) =
      1 - Real.sin θ • TauCeti.crossProductMatrix ℝ n +
        (1 - Real.cos θ) • TauCeti.crossProductMatrix ℝ n ^ 2 := by
  rw [← neg_smul, exp_smul_crossProductMatrix_of_unit hn (-θ), Real.sin_neg, Real.cos_neg,
    neg_smul, ← sub_eq_add_neg]

/-- Trace of a rotation matrix in exponential form:
$\mathrm{tr}(\exp(\theta \widehat{n})) = 1 + 2 \cos\theta$ when $n \cdot n = 1$. -/
theorem trace_exp_smul_crossProductMatrix_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)).trace = 1 + 2 * Real.cos θ := by
  rw [exp_smul_crossProductMatrix_of_unit hn θ, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, Matrix.trace_smul,
    trace_crossProductMatrix, trace_crossProductMatrix_sq, hn, smul_eq_mul, smul_eq_mul]
  norm_num
  ring

/-- Vector action of Rodrigues' exponential formula for a unit axis `n`:
$\exp(\theta \widehat{n}) v = (\cos\theta) v + (\sin\theta)(n \times v) +
(1 - \cos\theta)(n \cdot v) n$. -/
theorem exp_smul_crossProductMatrix_mulVec_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (θ : ℝ) (v : Fin 3 → ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) *ᵥ v =
      Real.cos θ • v + Real.sin θ • (n ⨯₃ v) + ((1 - Real.cos θ) * (n ⬝ᵥ v)) • n := by
  rw [exp_smul_crossProductMatrix_of_unit hn θ, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec,
    crossProductMatrix_sq_mulVec, hn, one_smul, smul_sub, smul_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A unit rotation axis `n` is fixed by `NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)`.
-/
theorem exp_smul_crossProductMatrix_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) *ᵥ n = n := by
  rw [exp_smul_crossProductMatrix_mulVec_of_unit hn θ n, hn, cross_self]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, mul_one]
  ring

/-- For a unit vector `n`, `NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) = 1` if and only
if `Real.cos θ = 1`. -/
theorem exp_smul_crossProductMatrix_eq_one_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) = 1 ↔ Real.cos θ = 1 := by
  constructor
  · intro h
    have ht := congrArg Matrix.trace h
    rw [trace_exp_smul_crossProductMatrix_of_unit hn θ] at ht
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp [Matrix.trace]
    linarith
  · intro hcos
    have hsin : Real.sin θ = 0 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcos] at hsc
      nlinarith
    rw [exp_smul_crossProductMatrix_of_unit hn θ, hcos, hsin]
    simp

/-- For a unit vector `n` and `Real.cos θ ≠ 1`, the `1`-eigenspace of
`NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)` is spanned by `n`. -/
theorem exp_smul_crossProductMatrix_mulVec_eq_self_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ : Real.cos θ ≠ 1) (v : Fin 3 → ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) *ᵥ v = v ↔ ∃ c : ℝ, v = c • n := by
  constructor
  · intro hv
    refine ⟨n ⬝ᵥ v, ?_⟩
    set w : Fin 3 → ℝ := v - (n ⬝ᵥ v) • n
    have hnw : n ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]
    have hRw : NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) *ᵥ w = w := by
      simp only [w, mulVec_sub, mulVec_smul, hv, exp_smul_crossProductMatrix_self hn]
    have hw_eq :
        Real.cos θ • w + Real.sin θ • (n ⨯₃ w) + ((1 - Real.cos θ) * (n ⬝ᵥ w)) • n = w := by
      rw [← exp_smul_crossProductMatrix_mulVec_of_unit hn θ w, hRw]
    rw [hnw, mul_zero, zero_smul, add_zero] at hw_eq
    have hw_norm : w ⬝ᵥ w = 0 := by
      have hdot := congrArg (fun u => w ⬝ᵥ u) hw_eq
      simp only [dotProduct_add, dotProduct_smul, dot_cross_self, smul_eq_mul, mul_zero,
        add_zero] at hdot
      have h1c : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr hθ.symm
      have hmul : (1 - Real.cos θ) * (w ⬝ᵥ w) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left h1c
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hw_norm)
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, exp_smul_crossProductMatrix_self hn]

/-- Exact characterization of equality between two nontrivial Rodrigues exponentials: for unit axes
`n₁, n₂` and `Real.cos θ₁ ≠ 1`, `exp (θ₁ • n₁^) = exp (θ₂ • n₂^)` holds if and only if either
`(n₂ = n₁ ∧ cos θ₂ = cos θ₁ ∧ sin θ₂ = sin θ₁)` or
`(n₂ = -n₁ ∧ cos θ₂ = cos θ₁ ∧ sin θ₂ = -sin θ₁)`. -/
theorem exp_smul_crossProductMatrix_eq_iff {n₁ n₂ : Fin 3 → ℝ} (hn₁ : n₁ ⬝ᵥ n₁ = 1)
    (hn₂ : n₂ ⬝ᵥ n₂ = 1) {θ₁ θ₂ : ℝ} (hθ₁ : Real.cos θ₁ ≠ 1) :
    NormedSpace.exp (θ₁ • TauCeti.crossProductMatrix ℝ n₁) =
        NormedSpace.exp (θ₂ • TauCeti.crossProductMatrix ℝ n₂) ↔
      (n₂ = n₁ ∧ Real.cos θ₂ = Real.cos θ₁ ∧ Real.sin θ₂ = Real.sin θ₁) ∨
      (n₂ = -n₁ ∧ Real.cos θ₂ = Real.cos θ₁ ∧ Real.sin θ₂ = -Real.sin θ₁) := by
  have hhat_ne : TauCeti.crossProductMatrix ℝ n₁ ≠ 0 := by
    intro h0
    have hn0 : n₁ = 0 := by
      ext i
      fin_cases i
      · simpa [TauCeti.crossProductMatrix_apply] using congrFun₂ h0 2 1
      · simpa [TauCeti.crossProductMatrix_apply] using congrFun₂ h0 0 2
      · simpa [TauCeti.crossProductMatrix_apply] using congrFun₂ h0 1 0
    rw [hn0, zero_dotProduct] at hn₁
    norm_num at hn₁
  constructor
  · intro heq
    have hcos : Real.cos θ₂ = Real.cos θ₁ := by
      have ht := congrArg Matrix.trace heq
      rw [trace_exp_smul_crossProductMatrix_of_unit hn₁,
        trace_exp_smul_crossProductMatrix_of_unit hn₂] at ht
      linarith
    have hfix : NormedSpace.exp (θ₁ • TauCeti.crossProductMatrix ℝ n₁) *ᵥ n₂ = n₂ := by
      rw [heq, exp_smul_crossProductMatrix_self hn₂]
    obtain ⟨c, hc⟩ := (exp_smul_crossProductMatrix_mulVec_eq_self_iff hn₁ hθ₁ n₂).mp hfix
    have hc_sq : c ^ 2 = 1 := by
      have h2 := hn₂
      rw [hc, dotProduct_smul, smul_dotProduct, hn₁, smul_eq_mul, smul_eq_mul, mul_one] at h2
      nlinarith
    rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
    · left
      rw [one_smul] at hc
      rw [hc] at heq
      refine ⟨hc, hcos, ?_⟩
      have hsub : (Real.sin θ₁ - Real.sin θ₂) • TauCeti.crossProductMatrix ℝ n₁ = 0 := by
        let H := TauCeti.crossProductMatrix ℝ n₁
        have hdiff := congrArg (fun M => M - 1 - (1 - Real.cos θ₁) • (H ^ 2)) heq
        simp only [exp_smul_crossProductMatrix_of_unit hn₁, hcos, H] at hdiff
        ext i j
        have hij := congrFun₂ hdiff i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        change (Real.sin θ₁ - Real.sin θ₂) * TauCeti.crossProductMatrix ℝ n₁ i j = 0
        linarith
      rcases smul_eq_zero.mp hsub with hs | hh
      · linarith
      · exact False.elim (hhat_ne hh)
    · right
      rw [neg_one_smul] at hc
      have heq' : NormedSpace.exp (θ₁ • TauCeti.crossProductMatrix ℝ n₁) =
          NormedSpace.exp ((-θ₂) • TauCeti.crossProductMatrix ℝ n₁) := by
        rw [heq, hc, map_neg, smul_neg, neg_smul]
      refine ⟨hc, hcos, ?_⟩
      have hsub : (Real.sin θ₁ - Real.sin (-θ₂)) • TauCeti.crossProductMatrix ℝ n₁ = 0 := by
        let H := TauCeti.crossProductMatrix ℝ n₁
        have hdiff := congrArg (fun M => M - 1 - (1 - Real.cos θ₁) • (H ^ 2)) heq'
        simp only [exp_smul_crossProductMatrix_of_unit hn₁, Real.cos_neg, hcos, H] at hdiff
        ext i j
        have hij := congrFun₂ hdiff i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        change (Real.sin θ₁ - Real.sin (-θ₂)) * TauCeti.crossProductMatrix ℝ n₁ i j = 0
        linarith
      rcases smul_eq_zero.mp hsub with hs | hh
      · rw [Real.sin_neg] at hs
        linarith
      · exact False.elim (hhat_ne hh)
  · rintro (⟨rfl, hcos, hsin⟩ | ⟨rfl, hcos, hsin⟩)
    · rw [exp_smul_crossProductMatrix_of_unit hn₁, exp_smul_crossProductMatrix_of_unit hn₁,
        hcos, hsin]
    · rw [exp_smul_crossProductMatrix_of_unit hn₁, exp_smul_crossProductMatrix_of_unit hn₂,
        map_neg, neg_sq, hcos, hsin, smul_neg, neg_smul, neg_neg]

end RodriguesExp

/-! ### 3. Trace bounds, eigenangle, eigenaxis, and surjectivity on `SO(3)` -/

section EigenangleAndAxis

/-- Trace of a proper $Z$–$X$–$Z$ Euler-angle matrix:
$\mathrm{tr}(R_z(\varphi) R_x(\theta) R_z(\psi)) =
\cos\theta + (1 + \cos\theta)\cos(\varphi + \psi)$. -/
theorem trace_eulerZXZ (φ θ ψ : ℝ) :
    (Dynamics.eulerZXZ φ θ ψ).trace = Real.cos θ + (1 + Real.cos θ) * Real.cos (φ + ψ) := by
  simp only [Matrix.trace_fin_three, Dynamics.eulerZXZ_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Dynamics.rotMatZ_apply, Dynamics.rotMatX_apply, Real.cos_add]
  ring

/-- Every matrix in `SO(3)` has trace at least `-1`. -/
theorem neg_one_le_trace_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : -1 ≤ R.trace := by
  obtain ⟨φ, θ, ψ, _, _, rfl⟩ := Dynamics.exists_eulerZXZ_eq hR
  rw [trace_eulerZXZ]
  nlinarith [Real.neg_one_le_cos θ, Real.neg_one_le_cos (φ + ψ)]

/-- Every matrix in `SO(3)` has trace at most `3`. -/
theorem trace_le_three_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : R.trace ≤ 3 := by
  obtain ⟨φ, θ, ψ, _, _, rfl⟩ := Dynamics.exists_eulerZXZ_eq hR
  rw [trace_eulerZXZ]
  nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, Real.cos_le_one (φ + ψ)]

/-- A matrix `R ∈ SO(3)` has trace `3` if and only if `R = 1`. -/
theorem trace_eq_three_iff_eq_one_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : R.trace = 3 ↔ R = 1 := by
  refine ⟨fun htr ↦ ?_, fun h1 ↦ by simp [h1]⟩
  obtain ⟨φ, θ, ψ, _, _, rfl⟩ := Dynamics.exists_eulerZXZ_eq hR
  rw [trace_eulerZXZ] at htr
  have hcosθ : Real.cos θ = 1 := by
    nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, Real.cos_le_one (φ + ψ)]
  have hcosα : Real.cos (φ + ψ) = 1 := by
    rw [hcosθ] at htr
    linarith
  have hsinθ : Real.sin θ = 0 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hcosθ] at hsc
    exact sq_eq_zero_iff.mp (by linarith)
  have hsinα : Real.sin (φ + ψ) = 0 := by
    have hsc := Real.sin_sq_add_cos_sq (φ + ψ)
    rw [hcosα] at hsc
    exact sq_eq_zero_iff.mp (by linarith)
  have hX : Dynamics.rotMatX θ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcosθ, hsinθ]
  have hZ : Dynamics.rotMatZ (φ + ψ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcosα, hsinα]
  rw [Dynamics.eulerZXZ_def, hX, Matrix.mul_one, ← Dynamics.rotMatZ_add, hZ]

/-- Principal rotation angle $\theta(R) = \arccos((\mathrm{tr}(R) - 1) / 2) \in [0, \pi]$ of a
$3 \times 3$ real matrix `R`. -/
@[expose] noncomputable def eigenangle (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.arccos ((R.trace - 1) / 2)

/-- Definitional unfolding of `Matrix.eigenangle`. -/
theorem eigenangle_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    eigenangle R = Real.arccos ((R.trace - 1) / 2) :=
  rfl

/-- The eigenangle of the identity matrix is `0`. -/
@[simp]
theorem eigenangle_one : eigenangle (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  rw [eigenangle_def, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Every real matrix has nonnegative eigenangle. -/
theorem eigenangle_nonneg (R : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ eigenangle R :=
  Real.arccos_nonneg _

/-- Every real matrix has eigenangle at most `Real.pi`. -/
theorem eigenangle_le_pi (R : Matrix (Fin 3) (Fin 3) ℝ) : eigenangle R ≤ Real.pi :=
  Real.arccos_le_pi _

/-- For `R ∈ SO(3)`, $\cos(\theta(R)) = (\mathrm{tr}(R) - 1) / 2$. -/
theorem cos_eigenangle_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Real.cos (eigenangle R) = (R.trace - 1) / 2 := by
  have hlo := neg_one_le_trace_of_mem_specialOrthogonalGroup hR
  have hhi := trace_le_three_of_mem_specialOrthogonalGroup hR
  exact Real.cos_arccos (by linarith) (by linarith)

private lemma sq_sub_trace_mul_add_adjugate_trace (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ^ 2 - M.trace • M + M.adjugate.trace • 1 = M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Matrix.trace_fin_three, Matrix.adjugate_fin_three,
      Fin.sum_univ_three] <;>
    ring

private lemma sub_transpose_sq_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    (R - Rᵀ) ^ 2 = (1 + R.trace) • (R + Rᵀ - (2 : ℝ) • 1) := by
  let : StarRing ℝ := starRingOfComm
  have hadj : R.adjugate = Rᵀ := (Matrix.specialUnitaryGroup.star_eq_adjugate ⟨R, hR⟩).symm
  have hCH : R ^ 2 - R.trace • R + R.trace • 1 = Rᵀ := by
    have h := sq_sub_trace_mul_add_adjugate_trace R
    simpa only [hadj, Matrix.trace_transpose] using h
  have hCHt : (Rᵀ) ^ 2 - R.trace • Rᵀ + R.trace • 1 = R := by
    have ht := congrArg Matrix.transpose hCH
    simpa only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_transpose, pow_two, Matrix.transpose_mul] using ht
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  have hsq : (R - Rᵀ) ^ 2 = R ^ 2 + (Rᵀ) ^ 2 - (2 : ℝ) • 1 := by
    rw [pow_two, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hRRt, hRtR, ← pow_two, ← pow_two]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hR2 : R ^ 2 = R.trace • R - R.trace • 1 + Rᵀ := by
    calc R ^ 2
        = (R ^ 2 - R.trace • R + R.trace • 1) + R.trace • R - R.trace • 1 := by abel
      _ = R.trace • R - R.trace • 1 + Rᵀ := by rw [hCH]; abel
  have hRt2 : (Rᵀ) ^ 2 = R.trace • Rᵀ - R.trace • 1 + R := by
    calc (Rᵀ) ^ 2
        = ((Rᵀ) ^ 2 - R.trace • Rᵀ + R.trace • 1) + R.trace • Rᵀ - R.trace • 1 := by abel
      _ = R.trace • Rᵀ - R.trace • 1 + R := by rw [hCHt]; abel
  rw [hsq, hR2, hRt2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma dotProduct_skewAxialVec_sub_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Dynamics.skewAxialVec (R - Rᵀ) ⬝ᵥ Dynamics.skewAxialVec (R - Rᵀ) =
      (1 + R.trace) * (3 - R.trace) := by
  have hskew : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have hhat : R - Rᵀ = TauCeti.crossProductMatrix ℝ (Dynamics.skewAxialVec (R - Rᵀ)) :=
    Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hskew
  have htr : ((R - Rᵀ) ^ 2).trace =
      -2 * (Dynamics.skewAxialVec (R - Rᵀ) ⬝ᵥ Dynamics.skewAxialVec (R - Rᵀ)) := by
    rw [hhat, trace_crossProductMatrix_sq, Dynamics.skewAxialVec_crossProductMatrix]
  rw [sub_transpose_sq_of_mem_specialOrthogonalGroup hR, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul] at htr
  norm_num at htr
  linarith

/-- A rotation `R ∈ SO(3)` is non-symmetric (`R ≠ Rᵀ`) iff `-1 < R.trace ∧ R.trace < 3`. -/
theorem ne_transpose_iff_trace_bounds_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    R ≠ Rᵀ ↔ -1 < R.trace ∧ R.trace < 3 := by
  have hskew : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have hhat : R - Rᵀ = TauCeti.crossProductMatrix ℝ (Dynamics.skewAxialVec (R - Rᵀ)) :=
    Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hskew
  have hlo := neg_one_le_trace_of_mem_specialOrthogonalGroup hR
  have hhi := trace_le_three_of_mem_specialOrthogonalGroup hR
  have hnorm := dotProduct_skewAxialVec_sub_transpose hR
  constructor
  · intro hne
    have hne0 : R - Rᵀ ≠ 0 := sub_ne_zero.mpr hne
    have hv0 : Dynamics.skewAxialVec (R - Rᵀ) ≠ 0 := fun hv ↦
      hne0 (by rw [hhat, hv, map_zero])
    have hdot : Dynamics.skewAxialVec (R - Rᵀ) ⬝ᵥ Dynamics.skewAxialVec (R - Rᵀ) ≠ 0 :=
      fun hd ↦ hv0 (dotProduct_self_eq_zero.mp hd)
    rw [hnorm] at hdot
    exact ⟨lt_of_le_of_ne hlo fun h ↦ hdot (by rw [← h]; norm_num),
      lt_of_le_of_ne hhi fun h ↦ hdot (by rw [h]; norm_num)⟩
  · rintro ⟨h1, h3⟩ heq
    have hzero : Dynamics.skewAxialVec (R - Rᵀ) = 0 := by
      rw [← heq, sub_self, Dynamics.skewAxialVec_zero_matrix]
    rw [hzero, zero_dotProduct] at hnorm
    nlinarith

/-- If `-1 < R.trace` and `R.trace < 3`, then `0 < Real.sin (eigenangle R)`. -/
theorem sin_eigenangle_pos_of_trace_bounds {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : -1 < R.trace) (h3 : R.trace < 3) : 0 < Real.sin (eigenangle R) := by
  rw [eigenangle_def, Real.sin_arccos, Real.sqrt_pos]
  nlinarith

/-- For a non-symmetric rotation `R ∈ SO(3)` (`R ≠ Rᵀ`), `0 < Real.sin (eigenangle R)`. -/
theorem sin_eigenangle_pos_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hRt : R ≠ Rᵀ) :
    0 < Real.sin (eigenangle R) := by
  obtain ⟨h1, h3⟩ := (ne_transpose_iff_trace_bounds_of_mem_specialOrthogonalGroup hR).mp hRt
  exact sin_eigenangle_pos_of_trace_bounds h1 h3

/-- Canonical eigenaxis extracted from the skew-symmetric part of `R`:
$n(R) = (2\sin\theta(R))^{-1}(R - R^\top)^\vee$. -/
@[expose] noncomputable def eigenaxis (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (2 * Real.sin (eigenangle R))⁻¹ • Dynamics.skewAxialVec (R - Rᵀ)

/-- Definitional unfolding of `Matrix.eigenaxis`. -/
theorem eigenaxis_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    eigenaxis R = (2 * Real.sin (eigenangle R))⁻¹ • Dynamics.skewAxialVec (R - Rᵀ) :=
  rfl

/-- For `R ∈ SO(3)` with `-1 < R.trace < 3`, `eigenaxis R` is a unit vector. -/
theorem eigenaxis_dotProduct_self_eq_one {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (h1 : -1 < R.trace) (h3 : R.trace < 3) :
    eigenaxis R ⬝ᵥ eigenaxis R = 1 := by
  have hsin_pos : 0 < Real.sin (eigenangle R) := sin_eigenangle_pos_of_trace_bounds h1 h3
  have hsin2 : 4 * Real.sin (eigenangle R) ^ 2 = (1 + R.trace) * (3 - R.trace) := by
    have hcos := cos_eigenangle_of_mem_specialOrthogonalGroup hR
    have hsc := Real.sin_sq_add_cos_sq (eigenangle R)
    rw [hcos] at hsc
    linarith
  rw [eigenaxis_def, dotProduct_smul, smul_dotProduct, dotProduct_skewAxialVec_sub_transpose hR,
    ← hsin2]
  simp only [smul_eq_mul]
  field_simp [hsin_pos.ne']
  norm_num

/-- Every `R ∈ SO(3)` fixes its eigenaxis `eigenaxis R`: `R *ᵥ eigenaxis R = eigenaxis R`. -/
theorem mulVec_eigenaxis_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    R *ᵥ eigenaxis R = eigenaxis R := by
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1
  have hskew : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have hconj : R * (R - Rᵀ) * Rᵀ = R - Rᵀ := by
    calc R * (R - Rᵀ) * Rᵀ
        = R * (R * Rᵀ) - (R * Rᵀ) * Rᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = R - Rᵀ := by rw [hRRt, Matrix.mul_one, Matrix.one_mul]
  rw [eigenaxis_def, Matrix.mulVec_smul]
  congr 1
  calc R *ᵥ Dynamics.skewAxialVec (R - Rᵀ)
      = Dynamics.skewAxialVec (R * (R - Rᵀ) * Rᵀ) :=
          (Dynamics.skewAxialVec_conj_of_mem_specialOrthogonalGroup hR hskew).symm
    _ = Dynamics.skewAxialVec (R - Rᵀ) := by rw [hconj]

/-- **Eigenangle–eigenaxis reconstruction**: for `R ∈ SO(3)` with `-1 < R.trace < 3`,
`NormedSpace.exp (eigenangle R • TauCeti.crossProductMatrix ℝ (eigenaxis R)) = R`. -/
theorem exp_eigenangle_smul_crossProductMatrix_eigenaxis {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (h1 : -1 < R.trace) (h3 : R.trace < 3) :
    NormedSpace.exp (eigenangle R • TauCeti.crossProductMatrix ℝ (eigenaxis R)) = R := by
  have hunit : eigenaxis R ⬝ᵥ eigenaxis R = 1 := eigenaxis_dotProduct_self_eq_one hR h1 h3
  have hsin_pos : 0 < Real.sin (eigenangle R) := sin_eigenangle_pos_of_trace_bounds h1 h3
  have hcos : Real.cos (eigenangle R) = (R.trace - 1) / 2 :=
    cos_eigenangle_of_mem_specialOrthogonalGroup hR
  have hskew : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have hhat : TauCeti.crossProductMatrix ℝ (Dynamics.skewAxialVec (R - Rᵀ)) = R - Rᵀ :=
    (Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hskew).symm
  have hn_hat : TauCeti.crossProductMatrix ℝ (eigenaxis R) =
      (2 * Real.sin (eigenangle R))⁻¹ • (R - Rᵀ) := by
    rw [eigenaxis_def, map_smul, hhat]
  have hsin_term : Real.sin (eigenangle R) • TauCeti.crossProductMatrix ℝ (eigenaxis R) =
      (1 / 2 : ℝ) • (R - Rᵀ) := by
    rw [hn_hat, smul_smul]
    congr 1
    field_simp [hsin_pos.ne']
  have hsq_term : (1 - Real.cos (eigenangle R)) •
      TauCeti.crossProductMatrix ℝ (eigenaxis R) ^ 2 =
      (1 / 2 : ℝ) • (R + Rᵀ) - 1 := by
    have hcoeff : (1 - Real.cos (eigenangle R)) *
        (2 * Real.sin (eigenangle R))⁻¹ * (2 * Real.sin (eigenangle R))⁻¹ *
        (1 + R.trace) = (1 / 2 : ℝ) := by
      have hsin2 : 4 * Real.sin (eigenangle R) ^ 2 = (1 + R.trace) * (3 - R.trace) := by
        have hsc := Real.sin_sq_add_cos_sq (eigenangle R)
        rw [hcos] at hsc
        linarith
      have hne : 1 + R.trace ≠ 0 := by linarith
      have hsne : Real.sin (eigenangle R) ≠ 0 := hsin_pos.ne'
      field_simp [hsne, hne]
      rw [hcos]
      linarith [hsin2]
    rw [hn_hat, pow_two, Matrix.smul_mul, Matrix.mul_smul, ← pow_two,
      sub_transpose_sq_of_mem_specialOrthogonalGroup hR, smul_smul, smul_smul, smul_smul, hcoeff]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [exp_smul_crossProductMatrix_of_unit hunit, hsin_term, hsq_term]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private lemma symmetric_idempotent_trace_zero_eq_zero {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQt : Qᵀ = Q) (hQ2 : Q ^ 2 = Q) (hQtr : Q.trace = 0) : Q = 0 := by
  have hsum : ∑ j : Fin 3, ∑ i : Fin 3, Q i j ^ 2 = 0 := by
    have htr : (Qᵀ * Q).trace = 0 := by rw [hQt, ← pow_two, hQ2, hQtr]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ← sq] using htr
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ∑ i : Fin 3, Q i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (Q i j)).mp hsum
  ext i j
  have h1 : Q i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (Q k j)).mp
      (h0 j (Finset.mem_univ j)) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp h1

private lemma exp_pi_half_turn_of_trace_neg_one {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (htr : R.trace = -1) :
    ∃ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 ∧
      NormedSpace.exp (Real.pi • TauCeti.crossProductMatrix ℝ n) = R := by
  have hRt : R = Rᵀ := by
    by_contra hne
    obtain ⟨h1, _⟩ := (ne_transpose_iff_trace_bounds_of_mem_specialOrthogonalGroup hR).mp hne
    linarith
  have hR2 : R ^ 2 = 1 := by
    let : StarRing ℝ := starRingOfComm
    have hadj : R.adjugate = Rᵀ := (Matrix.specialUnitaryGroup.star_eq_adjugate ⟨R, hR⟩).symm
    have hCH := sq_sub_trace_mul_add_adjugate_trace R
    rw [hadj, Matrix.trace_transpose, htr, ← hRt] at hCH
    calc R ^ 2
        = (R ^ 2 - (-1 : ℝ) • R + (-1 : ℝ) • 1) - R + 1 := by
            simp only [neg_smul, one_smul]; abel
      _ = R - R + 1 := by rw [hCH]
      _ = 1 := by abel
  let P : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (1 + R)
  have hPt : Pᵀ = P := by
    simp only [P, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, ← hRt]
  have h1R : (1 + R) * (1 + R) = (2 : ℝ) • (1 + R) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, ← pow_two, hR2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hP2 : P ^ 2 = P := by
    rw [pow_two]
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, h1R, smul_smul, smul_smul]
    norm_num
  have hPtr : P.trace = 1 := by
    simp only [P, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, htr,
      smul_eq_mul]
    norm_num
  have hdiag_nn : ∀ k : Fin 3, 0 ≤ P k k := fun k ↦ by
    have hk : P k k = (Pᵀ * P) k k := by rw [hPt, ← pow_two, hP2]
    have hsum : (Pᵀ * P) k k = ∑ i : Fin 3, P i k * P i k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hk, hsum]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (P i k)
  have hk_exists : ∃ k : Fin 3, 0 < P k k := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k : Fin 3, P k k = 0 := fun k ↦ le_antisymm (hnone k) (hdiag_nn k)
    have htr0 : P.trace = 0 := by
      rw [Matrix.trace_fin_three, hall 0, hall 1, hall 2]
      norm_num
    linarith
  obtain ⟨k, hk_pos⟩ := hk_exists
  let c : Fin 3 → ℝ := fun i ↦ P i k
  have hc_dot : c ⬝ᵥ c = P k k := by
    have hk : P k k = (Pᵀ * P) k k := by rw [hPt, ← pow_two, hP2]
    rw [hk, Matrix.mul_apply, dotProduct]
    rfl
  have hc_pos : 0 < c ⬝ᵥ c := hc_dot.symm ▸ hk_pos
  let n : Fin 3 → ℝ := (Real.sqrt (c ⬝ᵥ c))⁻¹ • c
  have hn_unit : n ⬝ᵥ n = 1 := by
    simp only [n, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
  have hPc : P *ᵥ c = c := by
    ext i
    have hik : P i k = (P ^ 2) i k := by rw [hP2]
    simpa only [Matrix.mulVec, dotProduct, pow_two, Matrix.mul_apply, c] using hik.symm
  have hPn : P *ᵥ n = n := by
    rw [Matrix.mulVec_smul, hPc]
  let Nn : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec n n
  have hNnt : Nnᵀ = Nn := transpose_vecMulVec n n
  have hPNn : P * Nn = Nn := by
    ext i j
    calc (P * Nn) i j = (P *ᵥ n) i * n j := by
            simp only [Nn, Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct,
              ← mul_assoc, ← Finset.sum_mul]
      _ = Nn i j := by rw [hPn]; rfl
  have hNnP : Nn * P = Nn := by
    have ht := congrArg Matrix.transpose hPNn
    simpa only [Matrix.transpose_mul, hNnt, hPt] using ht
  have hNn2 : Nn ^ 2 = Nn := by
    rw [pow_two]
    ext i j
    calc (Nn * Nn) i j = n i * (n ⬝ᵥ n) * n j := by
            simp only [Nn, Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
      _ = Nn i j := by rw [hn_unit, mul_one]; rfl
  let Q : Matrix (Fin 3) (Fin 3) ℝ := P - Nn
  have hQt : Qᵀ = Q := by rw [Matrix.transpose_sub, hPt, hNnt]
  have hQ2 : Q ^ 2 = Q := by
    rw [pow_two, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, ← pow_two, hP2, hPNn, hNnP,
      ← pow_two, hNn2]
    dsimp only [Q]
    abel
  have hQtr : Q.trace = 0 := by
    have hNntr : Nn.trace = n ⬝ᵥ n := by simp [Nn, Matrix.trace, vecMulVec_apply, dotProduct]
    rw [Matrix.trace_sub, hPtr, hNntr, hn_unit, sub_self]
  have hP_eq : P = Nn := sub_eq_zero.mp (symmetric_idempotent_trace_zero_eq_zero hQt hQ2 hQtr)
  have hR_eq : R = (2 : ℝ) • Nn - 1 := by
    rw [← hP_eq]
    ext i j
    simp only [P, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  refine ⟨n, hn_unit, ?_⟩
  rw [exp_smul_crossProductMatrix_of_unit hn_unit Real.pi, Real.sin_pi, Real.cos_pi, zero_smul,
    add_zero, sub_neg_eq_add, one_add_one_eq_two, crossProductMatrix_sq, hn_unit, one_smul, hR_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- **Global exponential surjectivity onto `SO(3)`**: every `R ∈ SO(3)` equals
`NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n)` for some unit vector `n` (`n ⬝ᵥ n = 1`)
and angle `θ ∈ [0, π]`. -/
theorem exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ (n : Fin 3 → ℝ) (θ : ℝ), n ⬝ᵥ n = 1 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
      NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) = R := by
  by_cases h3 : R.trace = 3
  · have h1 : R = 1 := (trace_eq_three_iff_eq_one_of_mem_specialOrthogonalGroup hR).mp h3
    refine ⟨![1, 0, 0], 0, by simp [dotProduct, Fin.sum_univ_three], le_rfl, Real.pi_pos.le, ?_⟩
    simp [h1]
  · by_cases hm1 : R.trace = -1
    · obtain ⟨n, hn, hexp⟩ := exp_pi_half_turn_of_trace_neg_one hR hm1
      exact ⟨n, Real.pi, hn, Real.pi_pos.le, le_rfl, hexp⟩
    · have h1_lt : -1 < R.trace :=
        lt_of_le_of_ne (neg_one_le_trace_of_mem_specialOrthogonalGroup hR) (Ne.symm hm1)
      have h_lt3 : R.trace < 3 :=
        lt_of_le_of_ne (trace_le_three_of_mem_specialOrthogonalGroup hR) h3
      exact ⟨eigenaxis R, eigenangle R, eigenaxis_dotProduct_self_eq_one hR h1_lt h_lt3,
        eigenangle_nonneg R, eigenangle_le_pi R,
        exp_eigenangle_smul_crossProductMatrix_eigenaxis hR h1_lt h_lt3⟩

end EigenangleAndAxis

/-! ### 4. Angle-vector parameterization on the 3-ball of radius `π` -/

section AngleVectorRot

private lemma unit_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1 := by
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt hpos.le
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  linarith

private lemma cos_lt_one_of_pos_lt_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    Real.cos x < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hxpi.le hx0
  simpa [Real.cos_zero] using h

/-- The angle-vector rotation map `v ↦ R(v / ‖v‖, ‖v‖)` on `Fin 3 → ℝ` (sending `0` to `1`). -/
@[expose] noncomputable def angleVectorRot (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if v = 0 then 1
  else
    1 + Real.sin (Real.sqrt (v ⬝ᵥ v)) •
        TauCeti.crossProductMatrix ℝ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) +
      (1 - Real.cos (Real.sqrt (v ⬝ᵥ v))) •
        (TauCeti.crossProductMatrix ℝ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) *
          TauCeti.crossProductMatrix ℝ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v))

/-- Definitional unfolding of `Matrix.angleVectorRot`. -/
theorem angleVectorRot_def (v : Fin 3 → ℝ) :
    angleVectorRot v =
      if v = 0 then 1
      else
        1 + Real.sin (Real.sqrt (v ⬝ᵥ v)) •
            TauCeti.crossProductMatrix ℝ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) +
          (1 - Real.cos (Real.sqrt (v ⬝ᵥ v))) •
            (TauCeti.crossProductMatrix ℝ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) *
              TauCeti.crossProductMatrix ℝ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v)) :=
  rfl

/-- `angleVectorRot 0 = 1`. -/
@[simp]
theorem angleVectorRot_zero : angleVectorRot 0 = 1 := by
  simp [angleVectorRot]

/-- Identification of `angleVectorRot v` with the Lie exponential
`NormedSpace.exp (TauCeti.crossProductMatrix ℝ v)` for every `v : Fin 3 → ℝ`. -/
theorem angleVectorRot_eq_exp (v : Fin 3 → ℝ) :
    angleVectorRot v = NormedSpace.exp (TauCeti.crossProductMatrix ℝ v) := by
  by_cases hv : v = 0
  · subst hv
    simp [angleVectorRot]
  · have hpos : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
    set r := Real.sqrt (v ⬝ᵥ v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hu : (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1 := unit_of_ne_zero hv
    have hru : r • (r⁻¹ • v) = v := by
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    simp only [angleVectorRot, hv, reduceIte]
    change 1 + Real.sin r • TauCeti.crossProductMatrix ℝ (r⁻¹ • v) +
        (1 - Real.cos r) •
          (TauCeti.crossProductMatrix ℝ (r⁻¹ • v) * TauCeti.crossProductMatrix ℝ (r⁻¹ • v)) = _
    rw [← pow_two, ← exp_smul_crossProductMatrix_of_unit hu r, ← map_smul, hru]

/-- Evaluation of `angleVectorRot` on `t • n`. -/
theorem angleVectorRot_smul_exp (n : Fin 3 → ℝ) (t : ℝ) :
    angleVectorRot (t • n) = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ n) := by
  rw [angleVectorRot_eq_exp, map_smul]

/-- Antipodal points `±(π • n)` on the boundary sphere of radius `π` map to the same rotation
matrix. -/
theorem angleVectorRot_neg_pi {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    angleVectorRot (-(Real.pi • n)) = angleVectorRot (Real.pi • n) := by
  have hn_neg : (-n) ⬝ᵥ (-n) = 1 := by simp [hn]
  rw [← smul_neg, angleVectorRot_smul_exp (-n) Real.pi, angleVectorRot_smul_exp n Real.pi,
    exp_smul_crossProductMatrix_of_unit hn_neg Real.pi,
    exp_smul_crossProductMatrix_of_unit hn Real.pi]
  simp [Real.sin_pi]

/-- Every angle vector `v : Fin 3 → ℝ` maps into `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem angleVectorRot_mem_specialOrthogonalGroup (v : Fin 3 → ℝ) :
    angleVectorRot v ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [angleVectorRot_eq_exp]
  simpa using Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup 1 v

/-- `angleVectorRot` is injective on the open ball `{v | v ⬝ᵥ v < π ^ 2}`. -/
theorem angleVectorRot_injOn_openBall :
    Set.InjOn angleVectorRot {v : Fin 3 → ℝ | v ⬝ᵥ v < Real.pi ^ 2} := by
  intro v₁ hv₁ v₂ hv₂ heq
  set r₁ := Real.sqrt (v₁ ⬝ᵥ v₁)
  set r₂ := Real.sqrt (v₂ ⬝ᵥ v₂)
  have hr₁_nonneg : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nonneg : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_lt : r₁ < Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (Matrix.dotProduct_self_nonneg v₁) hv₁
  have hr₂_lt : r₂ < Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (Matrix.dotProduct_self_nonneg v₂) hv₂
  by_cases hv₁0 : v₁ = 0
  · rw [hv₁0, angleVectorRot_zero] at heq
    by_contra hv₂_ne
    have hv₂0 : v₂ ≠ 0 := fun h => hv₂_ne (hv₁0.trans h.symm)
    have hpos₂ : 0 < v₂ ⬝ᵥ v₂ :=
      lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v₂)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hv₂0))
    have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hpos₂
    have hu₂ : (r₂⁻¹ • v₂) ⬝ᵥ (r₂⁻¹ • v₂) = 1 := unit_of_ne_zero hv₂0
    have heq' : NormedSpace.exp (r₂ • TauCeti.crossProductMatrix ℝ (r₂⁻¹ • v₂)) = 1 := by
      rw [← map_smul, smul_smul, mul_inv_cancel₀ hr₂_pos.ne', one_smul, ← angleVectorRot_eq_exp,
        ← heq]
    have hcos := (exp_smul_crossProductMatrix_eq_one_iff hu₂ r₂).mp heq'
    have hlt1 : Real.cos r₂ < 1 := cos_lt_one_of_pos_lt_pi hr₂_pos hr₂_lt
    linarith
  · by_cases hv₂0 : v₂ = 0
    · rw [hv₂0, angleVectorRot_zero] at heq
      have hpos₁ : 0 < v₁ ⬝ᵥ v₁ :=
        lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v₁)
          (Ne.symm (mt dotProduct_self_eq_zero.mp hv₁0))
      have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hpos₁
      have hu₁ : (r₁⁻¹ • v₁) ⬝ᵥ (r₁⁻¹ • v₁) = 1 := unit_of_ne_zero hv₁0
      have heq' : NormedSpace.exp (r₁ • TauCeti.crossProductMatrix ℝ (r₁⁻¹ • v₁)) = 1 := by
        rw [← map_smul, smul_smul, mul_inv_cancel₀ hr₁_pos.ne', one_smul,
          ← angleVectorRot_eq_exp, heq]
      have hcos := (exp_smul_crossProductMatrix_eq_one_iff hu₁ r₁).mp heq'
      have hlt1 : Real.cos r₁ < 1 := cos_lt_one_of_pos_lt_pi hr₁_pos hr₁_lt
      linarith
    · have hpos₁ : 0 < v₁ ⬝ᵥ v₁ :=
        lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v₁)
          (Ne.symm (mt dotProduct_self_eq_zero.mp hv₁0))
      have hpos₂ : 0 < v₂ ⬝ᵥ v₂ :=
        lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v₂)
          (Ne.symm (mt dotProduct_self_eq_zero.mp hv₂0))
      have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hpos₁
      have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hpos₂
      have hu₁ : (r₁⁻¹ • v₁) ⬝ᵥ (r₁⁻¹ • v₁) = 1 := unit_of_ne_zero hv₁0
      have hu₂ : (r₂⁻¹ • v₂) ⬝ᵥ (r₂⁻¹ • v₂) = 1 := unit_of_ne_zero hv₂0
      have hcos₁_ne : Real.cos r₁ ≠ 1 := (cos_lt_one_of_pos_lt_pi hr₁_pos hr₁_lt).ne
      have heq' :
          NormedSpace.exp (r₁ • TauCeti.crossProductMatrix ℝ (r₁⁻¹ • v₁)) =
            NormedSpace.exp (r₂ • TauCeti.crossProductMatrix ℝ (r₂⁻¹ • v₂)) := by
        rw [← map_smul, ← map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hr₁_pos.ne',
          mul_inv_cancel₀ hr₂_pos.ne', one_smul, one_smul,
          ← angleVectorRot_eq_exp, ← angleVectorRot_eq_exp, heq]
      rcases (exp_smul_crossProductMatrix_eq_iff hu₁ hu₂ hcos₁_ne).mp heq' with
        ⟨hu_eq, hcos, _⟩ | ⟨_, _, hsin⟩
      · have hr_eq : r₂ = r₁ :=
          Real.injOn_cos ⟨hr₂_nonneg, hr₂_lt.le⟩ ⟨hr₁_nonneg, hr₁_lt.le⟩ hcos
        calc v₁ = r₁ • (r₁⁻¹ • v₁) := by
              rw [smul_smul, mul_inv_cancel₀ hr₁_pos.ne', one_smul]
          _ = r₁ • (r₂⁻¹ • v₂) := by rw [hu_eq]
          _ = r₂ • (r₂⁻¹ • v₂) := by rw [hr_eq]
          _ = v₂ := by
              rw [smul_smul, mul_inv_cancel₀ hr₂_pos.ne', one_smul]
      · have hsin₁ : 0 < Real.sin r₁ := Real.sin_pos_of_pos_of_lt_pi hr₁_pos hr₁_lt
        have hsin₂ : 0 < Real.sin r₂ := Real.sin_pos_of_pos_of_lt_pi hr₂_pos hr₂_lt
        linarith

/-- Continuity of `angleVectorRot` everywhere on `Fin 3 → ℝ`, including at the origin. -/
theorem continuous_angleVectorRot : Continuous angleVectorRot := by
  have hform : angleVectorRot = fun v : Fin 3 → ℝ ↦
      1 + Real.sinc (Real.sqrt (v ⬝ᵥ v)) • TauCeti.crossProductMatrix ℝ v +
        ((1 / 2 : ℝ) * Real.sinc (Real.sqrt (v ⬝ᵥ v) / 2) ^ 2) •
          (TauCeti.crossProductMatrix ℝ v * TauCeti.crossProductMatrix ℝ v) := by
    funext v
    by_cases hv : v = 0
    · subst hv; simp [angleVectorRot]
    · set r := Real.sqrt (v ⬝ᵥ v)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr
        (lt_of_le_of_ne (Matrix.dotProduct_self_nonneg v)
          (Ne.symm (mt dotProduct_self_eq_zero.mp hv)))
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hr2_ne : r / 2 ≠ 0 := div_ne_zero hr_ne two_ne_zero
      have h1cos : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
        have h := Real.cos_two_mul' (r / 2)
        rw [show 2 * (r / 2) = r by ring] at h
        linarith [Real.cos_sq_add_sin_sq (r / 2)]
      have hc1 : Real.sin r * r⁻¹ = Real.sinc r := by
        rw [Real.sinc_of_ne_zero hr_ne, div_eq_mul_inv]
      have hc2 : (1 - Real.cos r) * (r⁻¹ * r⁻¹) = (1 / 2 : ℝ) * Real.sinc (r / 2) ^ 2 := by
        rw [Real.sinc_of_ne_zero hr2_ne, h1cos]
        field_simp [hr_ne]
      simp only [angleVectorRot, hv, reduceIte, map_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      change 1 + (Real.sin r * r⁻¹) • TauCeti.crossProductMatrix ℝ v +
          ((1 - Real.cos r) * (r⁻¹ * r⁻¹)) •
            (TauCeti.crossProductMatrix ℝ v * TauCeti.crossProductMatrix ℝ v) =
        1 + Real.sinc r • TauCeti.crossProductMatrix ℝ v +
          ((1 / 2 : ℝ) * Real.sinc (r / 2) ^ 2) •
            (TauCeti.crossProductMatrix ℝ v * TauCeti.crossProductMatrix ℝ v)
      rw [hc1, hc2]
  have hdot_cont : Continuous (fun v : Fin 3 → ℝ ↦ v ⬝ᵥ v) := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  have hhat_cont : Continuous (fun v : Fin 3 → ℝ ↦ TauCeti.crossProductMatrix ℝ v) := by
    change Continuous (fun (v : Fin 3 → ℝ) (i j : Fin 3) ↦ TauCeti.crossProductMatrix ℝ v i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    fin_cases i <;> fin_cases j <;>
      simp only [TauCeti.crossProductMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] <;>
      fun_prop
  have hr_cont : Continuous (fun v : Fin 3 → ℝ ↦ Real.sqrt (v ⬝ᵥ v)) :=
    Real.continuous_sqrt.comp hdot_cont
  have hsinc1 : Continuous (fun v : Fin 3 → ℝ ↦ Real.sinc (Real.sqrt (v ⬝ᵥ v))) :=
    Real.continuous_sinc.comp hr_cont
  have hsinc2 : Continuous (fun v : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * Real.sinc (Real.sqrt (v ⬝ᵥ v) / 2) ^ 2) :=
    continuous_const.mul ((Real.continuous_sinc.comp (hr_cont.div_const 2)).pow 2)
  have hmul_cont : Continuous (fun v : Fin 3 → ℝ ↦
      TauCeti.crossProductMatrix ℝ v * TauCeti.crossProductMatrix ℝ v) := by
    change Continuous (fun (v : Fin 3 → ℝ) (i j : Fin 3) ↦
      (TauCeti.crossProductMatrix ℝ v * TauCeti.crossProductMatrix ℝ v) i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    have hentry : ∀ a b : Fin 3, Continuous (fun v : Fin 3 → ℝ ↦
        TauCeti.crossProductMatrix ℝ v a b) := fun a b ↦
      ((continuous_apply b).comp ((continuous_apply a).comp hhat_cont))
    fun_prop
  rw [hform]
  exact ((continuous_const.add (hsinc1.smul hhat_cont)).add (hsinc2.smul hmul_cont))

/-- Surjectivity of `angleVectorRot` from the closed ball `{v | v ⬝ᵥ v ≤ π ^ 2}` onto
`specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem exists_angleVectorRot_eq (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ Real.pi ^ 2 ∧ angleVectorRot v = (R : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨n, θ, hn, hθ0, hθπ, hexp⟩ :=
    exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup R.property
  refine ⟨θ • n, ?_, ?_⟩
  · simp only [dotProduct_smul, smul_dotProduct, hn, smul_eq_mul, mul_one, ← sq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hθ0, abs_of_pos Real.pi_pos]; exact hθπ)
  · rw [angleVectorRot_smul_exp n θ, hexp]

end AngleVectorRot

/-! ### 5. Concrete matrix Rodrigues and eigenaxis witnesses -/

section MatrixWitnesses

/-- Rodrigues' formula specialized to the `z`-axis `![0, 0, 1]` agrees with
`Dynamics.rotMatZ θ`. -/
theorem rodrigues_e2_eq_rotMatZ (θ : ℝ) :
    1 + Real.sin θ • TauCeti.crossProductMatrix ℝ ![0, 0, 1] +
        (1 - Real.cos θ) • TauCeti.crossProductMatrix ℝ ![0, 0, 1] ^ 2 =
      Dynamics.rotMatZ θ := by
  have he2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [← exp_smul_crossProductMatrix_of_unit he2 θ, ← Dynamics.rotMatZ_eq_exp θ]

/-- Positive eigenaxis witness: `Dynamics.rotMatZ (Real.pi / 2)` is non-symmetric with eigenangle
`Real.pi / 2` and eigenaxis `![0, 0, 1]`. -/
theorem rotMatZ_pi_div_two_eigenangle_eigenaxis :
    Dynamics.rotMatZ (Real.pi / 2) ≠ (Dynamics.rotMatZ (Real.pi / 2))ᵀ ∧
      eigenangle (Dynamics.rotMatZ (Real.pi / 2)) = Real.pi / 2 ∧
      eigenaxis (Dynamics.rotMatZ (Real.pi / 2)) = ![0, 0, 1] := by
  have htr : (Dynamics.rotMatZ (Real.pi / 2)).trace = 1 := by
    simp [Matrix.trace_fin_three, Dynamics.rotMatZ_apply, Real.cos_pi_div_two]
  have hang : eigenangle (Dynamics.rotMatZ (Real.pi / 2)) = Real.pi / 2 := by
    rw [eigenangle_def, htr]
    norm_num
  refine ⟨?_, hang, ?_⟩
  · intro heq
    have h01 := congrFun₂ heq 0 1
    simp [Dynamics.rotMatZ_apply, Real.sin_pi_div_two] at h01
    norm_num at h01
  · rw [eigenaxis_def, hang, Real.sin_pi_div_two, mul_one]
    ext i
    fin_cases i
    · simp [Dynamics.skewAxialVec_def, Dynamics.rotMatZ_apply]
    · simp [Dynamics.skewAxialVec_def, Dynamics.rotMatZ_apply]
    · simp [Dynamics.skewAxialVec_def, Dynamics.rotMatZ_apply, Real.sin_pi_div_two]; norm_num

end MatrixWitnesses

end Matrix

namespace Quaternion

/-! ### 6. Unit quaternion to `SO(3)` representation -/

section QuaternionSO3

/-- The imaginary 3-vector `![q.imI, q.imJ, q.imK]` of a quaternion `q : Quaternion R`. -/
@[expose] def imVec {R : Type*} [Zero R] [One R] [Neg R] (q : Quaternion R) : Fin 3 → R :=
  ![q.imI, q.imJ, q.imK]

/-- Definitional unfolding of `Quaternion.imVec`. -/
theorem imVec_def {R : Type*} [Zero R] [One R] [Neg R] (q : Quaternion R) :
    imVec q = ![q.imI, q.imJ, q.imK] :=
  rfl

/-- Coordinate projection of `Quaternion.imVec`. -/
@[simp, grind =]
theorem imVec_apply {R : Type*} [Zero R] [One R] [Neg R] (q : Quaternion R) (i : Fin 3) :
    imVec q i = ![q.imI, q.imJ, q.imK] i :=
  rfl

variable {R : Type*} [CommRing R]

/-- The imaginary vector of `1 : Quaternion R` is zero. -/
@[simp]
theorem imVec_one : imVec (1 : Quaternion R) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Negating a quaternion negates its imaginary vector. -/
@[simp]
theorem imVec_neg (q : Quaternion R) : imVec (-q) = -imVec q := by
  ext i
  fin_cases i <;> simp

/-- Conjugating a quaternion negates its imaginary vector. -/
@[simp]
theorem imVec_star (q : Quaternion R) : imVec (star q) = -imVec q := by
  ext i
  fin_cases i <;> simp

/-- Norm-square decomposition: `q.normSq = q.re ^ 2 + imVec q ⬝ᵥ imVec q`. -/
theorem normSq_eq_re_sq_add_dotProduct_imVec (q : Quaternion R) :
    q.normSq = q.re ^ 2 + imVec q ⬝ᵥ imVec q := by
  rw [Quaternion.normSq_def', dotProduct, Fin.sum_univ_three]
  simp only [imVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, sq]
  ring

/-- The $3 \times 3$ rotation matrix associated to a quaternion `q : Quaternion R`:
`1 - (2 * q.re) • (imVec q)^ + 2 • (imVec q)^ ^ 2`. On unit quaternions this represents the
conjugation action `v ↦ (star q * pure(v) * q).im`. -/
@[expose] def toSO3 (q : Quaternion R) : Matrix (Fin 3) (Fin 3) R :=
  1 - (2 * q.re) • TauCeti.crossProductMatrix R (imVec q) +
    2 • TauCeti.crossProductMatrix R (imVec q) ^ 2

/-- Definitional unfolding of `Quaternion.toSO3`. -/
theorem toSO3_def (q : Quaternion R) :
    toSO3 q =
      1 - (2 * q.re) • TauCeti.crossProductMatrix R (imVec q) +
        2 • TauCeti.crossProductMatrix R (imVec q) ^ 2 :=
  rfl

/-- Entry `(i, j)` of `Quaternion.toSO3 q`. -/
@[grind =]
theorem toSO3_apply (q : Quaternion R) (i j : Fin 3) :
    toSO3 q i j =
      ((1 - (2 * q.re) • TauCeti.crossProductMatrix R (imVec q) +
        2 • TauCeti.crossProductMatrix R (imVec q) ^ 2 : Matrix (Fin 3) (Fin 3) R) i j) :=
  rfl

/-- `Quaternion.toSO3` sends `1` to the identity matrix `1`. -/
@[simp]
theorem toSO3_one : toSO3 (1 : Quaternion R) = 1 := by
  simp [toSO3_def]

/-- `Quaternion.toSO3` is invariant under negation: `toSO3 (-q) = toSO3 q`. -/
@[simp]
theorem toSO3_neg (q : Quaternion R) : toSO3 (-q) = toSO3 q := by
  simp only [toSO3_def, Quaternion.re_neg, imVec_neg, map_neg, neg_sq, mul_neg, neg_smul,
    smul_neg, neg_neg]

/-- Every scalar quaternion `(r : Quaternion R)` maps to the identity matrix `1`. -/
@[simp]
theorem toSO3_coe (r : R) : toSO3 (r : Quaternion R) = 1 := by
  have him : imVec (r : Quaternion R) = 0 := by
    ext i; fin_cases i <;> simp
  simp [toSO3_def, him]

/-- Conjugating a quaternion transposes its rotation matrix: `toSO3 (star q) = (toSO3 q)ᵀ`. -/
theorem toSO3_star (q : Quaternion R) : toSO3 (star q) = (toSO3 q)ᵀ := by
  rw [toSO3_def, Quaternion.re_star, imVec_star, map_neg, neg_sq, smul_neg, sub_neg_eq_add]
  rw [toSO3_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, ← Nat.cast_smul_eq_nsmul R 2, Matrix.transpose_smul, pow_two,
    Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, neg_mul_neg, ← pow_two, smul_neg,
    sub_neg_eq_add]

private lemma re_star_mul_pure_mul (q : Quaternion R) (v : Fin 3 → R) :
    (star q * (⟨0, v 0, v 1, v 2⟩ : Quaternion R) * q).re = 0 := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

private lemma imVec_star_mul_pure_mul (q : Quaternion R) (v : Fin 3 → R) :
    imVec (star q * (⟨0, v 0, v 1, v 2⟩ : Quaternion R) * q) =
      (q.normSq - 1) • v + toSO3 q *ᵥ v := by
  ext i
  fin_cases i <;>
    simp [imVec_def, toSO3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, pow_two, Quaternion.normSq_def', nsmul_eq_mul] <;>
    ring

/-- On unit quaternions (`q.normSq = 1`), `toSO3 q *ᵥ v` equals the imaginary vector of the
conjugation product `star q * ⟨0, v 0, v 1, v 2⟩ * q`. -/
theorem toSO3_mulVec_eq_imVec_conj {q : Quaternion R} (hq : q.normSq = 1) (v : Fin 3 → R) :
    toSO3 q *ᵥ v = imVec (star q * ⟨0, v 0, v 1, v 2⟩ * q) := by
  rw [imVec_star_mul_pure_mul, hq, sub_self, zero_smul, zero_add]

private lemma pure_imVec_of_re_eq_zero {w : Quaternion R} (hw : w.re = 0) :
    (⟨0, imVec w 0, imVec w 1, imVec w 2⟩ : Quaternion R) = w := by
  ext <;> simp [hw]

/-- Unit-quaternion anti-homomorphism: `toSO3 (p * q) = toSO3 q * toSO3 p` when
`p.normSq = 1` and `q.normSq = 1`. -/
theorem toSO3_mul_of_normSq_eq_one {p q : Quaternion R} (hp : p.normSq = 1) (hq : q.normSq = 1) :
    toSO3 (p * q) = toSO3 q * toSO3 p := by
  have hpq : (p * q).normSq = 1 := by rw [map_mul, hp, hq, mul_one]
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec, toSO3_mulVec_eq_imVec_conj hpq, toSO3_mulVec_eq_imVec_conj hp,
    toSO3_mulVec_eq_imVec_conj hq,
    pure_imVec_of_re_eq_zero (re_star_mul_pure_mul p (Pi.single j 1)), star_mul]
  simp only [mul_assoc]

/-- Every unit quaternion (`q.normSq = 1`) maps into `Matrix.specialOrthogonalGroup (Fin 3) R`. -/
theorem toSO3_mem_specialOrthogonalGroup {q : Quaternion R} (hq : q.normSq = 1) :
    toSO3 q ∈ Matrix.specialOrthogonalGroup (Fin 3) R := by
  have hstar : (star q).normSq = 1 := by rw [Quaternion.normSq_star, hq]
  have horth_right : toSO3 q * (toSO3 q)ᵀ = 1 := by
    rw [← toSO3_star, ← toSO3_mul_of_normSq_eq_one hstar hq, Quaternion.star_mul_self, hq,
      toSO3_coe]
  have horth : toSO3 q ∈ Matrix.orthogonalGroup (Fin 3) R :=
    (Matrix.mem_orthogonalGroup_iff _ _).mpr horth_right
  have hdet_unit : IsUnit (toSO3 q).det := by
    have hdet2 : (toSO3 q).det * (toSO3 q).det = 1 := by
      calc (toSO3 q).det * (toSO3 q).det
          = (toSO3 q).det * (toSO3 q)ᵀ.det := by rw [Matrix.det_transpose]
        _ = (toSO3 q * (toSO3 q)ᵀ).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [horth_right, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨(toSO3 q).det, hdet2⟩
  have hcross : ∀ x y : Fin 3 → R,
      toSO3 q *ᵥ (x ⨯₃ y) = (toSO3 q *ᵥ x) ⨯₃ (toSO3 q *ᵥ y) := by
    intro x y
    let px : Quaternion R := ⟨0, x 0, x 1, x 2⟩
    let py : Quaternion R := ⟨0, y 0, y 1, y 2⟩
    have hpxy : px * py = (-(x ⬝ᵥ y) : R) + ⟨0, (x ⨯₃ y) 0, (x ⨯₃ y) 1, (x ⨯₃ y) 2⟩ := by
      ext <;> simp [px, py, dotProduct, Fin.sum_univ_three] <;> ring
    have him_mul : ∀ a b : Quaternion R, a.re = 0 → b.re = 0 →
        imVec (a * b) = imVec a ⨯₃ imVec b := by
      intro a b ha hb
      ext i
      fin_cases i
      · simp [ha, hb]
      · simp [ha, hb]; ring
      · simp [ha, hb]
    have hconj_mul : (star q * px * q) * (star q * py * q) = star q * (px * py) * q := by
      calc (star q * px * q) * (star q * py * q)
          = star q * px * (q * star q) * py * q := by simp only [mul_assoc]
        _ = star q * (px * py) * q := by
            rw [Quaternion.self_mul_star, hq, Quaternion.coe_one, mul_one]; simp only [mul_assoc]
    have hre1 : (star q * px * q).re = 0 := re_star_mul_pure_mul q x
    have hre2 : (star q * py * q).re = 0 := re_star_mul_pure_mul q y
    have hconj_coe : star q * (-(x ⬝ᵥ y) : R) * q = (-(x ⬝ᵥ y) : R) := by
      rw [(Quaternion.coe_commutes (-(x ⬝ᵥ y)) (star q)).symm, mul_assoc,
        Quaternion.star_mul_self, hq, Quaternion.coe_one, mul_one]
    rw [toSO3_mulVec_eq_imVec_conj hq x, toSO3_mulVec_eq_imVec_conj hq y,
      ← him_mul _ _ hre1 hre2, hconj_mul, hpxy, mul_add, add_mul, hconj_coe]
    have him_coe : ∀ c : R, ∀ w : Quaternion R, imVec ((c : Quaternion R) + w) = imVec w := by
      intro c w; ext i; fin_cases i <;> simp
    rw [him_coe, toSO3_mulVec_eq_imVec_conj hq (x ⨯₃ y)]
  exact (Matrix.mem_specialOrthogonalGroup_iff).mpr
    ⟨horth, Matrix.det_eq_one_of_mulVec_cross hdet_unit hcross⟩

/-- Half-angle rotation identity over `ℝ`: for a unit axis `n` (`n ⬝ᵥ n = 1`) and angle `θ`,
`toSO3 ⟨cos (θ / 2), sin (θ / 2) * n 0, sin (θ / 2) * n 1, sin (θ / 2) * n 2⟩ = exp (-(θ • n̂))`. -/
theorem toSO3_cos_sin_half {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    toSO3 (⟨Real.cos (θ / 2), Real.sin (θ / 2) * n 0,
      Real.sin (θ / 2) * n 1, Real.sin (θ / 2) * n 2⟩ : Quaternion ℝ) =
      NormedSpace.exp (-(θ • TauCeti.crossProductMatrix ℝ n)) := by
  let q : Quaternion ℝ := ⟨Real.cos (θ / 2), Real.sin (θ / 2) * n 0,
    Real.sin (θ / 2) * n 1, Real.sin (θ / 2) * n 2⟩
  have hq_re : q.re = Real.cos (θ / 2) := rfl
  have him : imVec q = Real.sin (θ / 2) • n := by
    ext i; fin_cases i <;> simp [q]
  have hsin : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have hcos : 2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  change toSO3 q = _
  rw [toSO3_def, hq_re, him, map_smul, pow_two, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, ← pow_two, ← pow_two, hsin, ← Nat.cast_smul_eq_nsmul ℝ 2,
    smul_smul, Nat.cast_ofNat, hcos, Matrix.exp_neg_smul_crossProductMatrix_of_unit hn θ]

/-- Surjectivity of `Quaternion.toSO3` from unit quaternions onto `SO(3)`. -/
theorem exists_toSO3_eq_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q : Quaternion ℝ, q.normSq = 1 ∧ toSO3 q = R := by
  obtain ⟨n, θ, hn, _, _, hexp⟩ :=
    Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hR
  have hneg : (-n) ⬝ᵥ (-n) = 1 := by simp [hn]
  refine ⟨⟨Real.cos (θ / 2), Real.sin (θ / 2) * (-n) 0,
    Real.sin (θ / 2) * (-n) 1, Real.sin (θ / 2) * (-n) 2⟩, ?_, ?_⟩
  · rw [normSq_eq_re_sq_add_dotProduct_imVec]
    have him : imVec (⟨Real.cos (θ / 2), Real.sin (θ / 2) * (-n) 0,
        Real.sin (θ / 2) * (-n) 1, Real.sin (θ / 2) * (-n) 2⟩ : Quaternion ℝ) =
        Real.sin (θ / 2) • (-n) := by
      ext i; fin_cases i <;> simp
    rw [him, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hneg, mul_one, ← sq]
    exact Real.cos_sq_add_sin_sq (θ / 2)
  · rw [toSO3_cos_sin_half hneg θ, map_neg, smul_neg, neg_neg, hexp]

end QuaternionSO3

/-! ### 7. Concrete quaternion positive and negative witnesses -/

section QuaternionWitnesses

/-- Positive nontrivial witness: the unit quaternion `(1 + i + j + k) / 2` lies on the unit sphere
and maps to the non-identity cyclic permutation matrix in `SO(3)`. -/
private theorem toSO3_cyclic_perm_witness :
    let q : Quaternion ℝ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
    q.normSq = 1 ∧
      toSO3 q = !![0, 1, 0; 0, 0, 1; 1, 0, 0] ∧
      toSO3 q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      toSO3 q ≠ 1 := by
  intro q
  have hnorm : q.normSq = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [q]
  have hmat : toSO3 q = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q, toSO3_def, TauCeti.crossProductMatrix_apply, pow_two] <;>
      norm_num
  refine ⟨hnorm, hmat, toSO3_mem_specialOrthogonalGroup hnorm, fun h1 ↦ ?_⟩
  have h01 := congrFun₂ (hmat.symm.trans h1) 0 1
  simp at h01

/-- Remark on scalar quaternions: `(2 : Quaternion ℝ)` has zero imaginary part and therefore maps
to `1 ∈ orthogonalGroup (Fin 3) ℝ`. -/
theorem toSO3_two_eq_one : toSO3 (2 : Quaternion ℝ) = 1 :=
  toSO3_coe (2 : ℝ)

/-- Negative witness: the non-unit pure imaginary quaternion `2i = ⟨0, 2, 0, 0⟩` does not map
into `Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem toSO3_two_i_not_mem_orthogonalGroup :
    toSO3 (⟨0, 2, 0, 0⟩ : Quaternion ℝ) ∉ Matrix.orthogonalGroup (Fin 3) ℝ := by
  intro h
  have h1 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp h) 1 1
  simp [toSO3_def, TauCeti.crossProductMatrix_apply, pow_two, Matrix.mul_apply,
    Fin.sum_univ_three] at h1
  norm_num at h1

/-- Negative witness: the non-unit quaternion `1 + i = ⟨1, 1, 0, 0⟩` does not map into
`Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem toSO3_one_add_i_not_mem_orthogonalGroup :
    toSO3 (⟨1, 1, 0, 0⟩ : Quaternion ℝ) ∉ Matrix.orthogonalGroup (Fin 3) ℝ := by
  intro h
  have h1 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp h) 1 1
  simp [toSO3_def, TauCeti.crossProductMatrix_apply, pow_two, Matrix.mul_apply,
    Fin.sum_univ_three] at h1
  norm_num at h1

end QuaternionWitnesses

end Quaternion
