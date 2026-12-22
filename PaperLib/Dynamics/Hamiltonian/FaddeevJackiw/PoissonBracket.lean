module

public import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Defs

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Variational
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Nonsingular Faddeev–Jackiw Brackets and the Closed-Symplectic Jacobi Theorem

Poisson-geometric theory under standard Lean axioms for nonsingular Faddeev–Jackiw symplectic
matrices, inverse skew-symmetry, non-canonical Hamiltonian equations of motion, fundamental
coordinate brackets, the Closed-Symplectic Inverse Jacobi Theorem on `Fin n → ℝ`, genuinely
state-dependent planar Faddeev–Jackiw Poisson structures, and a four-dimensional sharpness
counterexample showing that exterior closure cannot be omitted.

## Main declarations

- **Inverse skew-symmetry, bracket equations of motion & coordinate brackets**:
  `Dynamics.transpose_nonsing_inv_eq_neg`, `Dynamics.transpose_inv_eq_neg`,
  `Dynamics.faddeevJackiwBracketMatrix_transpose`,
  `Dynamics.isSkewSymmetricOperatorField_faddeevJackiwBracketMatrix`,
  `Dynamics.faddeevJackiwMatrix_mulVec_eq_grad_iff`,
  `Dynamics.noncanonicalBracket_coord_left`, `Dynamics.noncanonicalBracket_coord_coord`,
  `Dynamics.noncanonicalHamiltonianVec_apply_eq_sum_bracket`.
- **Closed-Symplectic Inverse Jacobi Theorem**:
  `Dynamics.satisfiesJacobiIdentity_inv_of_closed`,
  `Dynamics.isPoissonOperatorField_inv_of_closed`,
  `Dynamics.satisfiesJacobiIdentity_faddeevJackiwBracketMatrix`,
  `Dynamics.isPoissonOperatorField_faddeevJackiwBracketMatrix`.
- **Non-constant Poisson & exterior-closure sharpness witnesses**:
  `Dynamics.cubicPlanarOneForm`,
  `Dynamics.isPoissonOperatorField_faddeevJackiwBracketMatrix_cubicPlanarOneForm`,
  `Dynamics.faddeevJackiwBracketMatrix_cubicPlanarOneForm_nonconst`,
  `Dynamics.exists_nonconst_faddeevJackiwBracketMatrix_isPoissonOperatorField`,
  `Dynamics.nonClosedSkewMatrix4D`, `Dynamics.isSkewSymmetricOperatorField_nonClosedSkewMatrix4D`,
  `Dynamics.det_nonClosedSkewMatrix4D_ne_zero`, `Dynamics.contDiff_nonClosedSkewMatrix4D_entry`,
  `Dynamics.jacobiator_inv_nonClosedSkewMatrix4D`,
  `Dynamics.not_satisfiesJacobiIdentity_inv_nonClosedSkewMatrix4D`,
  `Dynamics.exists_skew_det_ne_zero_not_satisfiesJacobiIdentity_inv`.

## References

* Jorge Mauricio Paulin Fuentes, Carlos Manuel López Arellano, Jaime Manuel Cabrera, *Singular
  Lagrangians and the Faddeev-Jackiw Formalism in Classical Mechanics*, arXiv:2311.09407 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Dynamics

namespace Dynamics

open scoped ContDiff

/-! ### 1. Inverse skew-symmetry, bracket equations of motion, and coordinate brackets -/

section SkewAndEquationsOfMotion

/-- Over any commutative ring `R`, the nonsingular inverse of a skew-symmetric matrix `A` with
unit determinant is skew-symmetric: `(A⁻¹).transpose = -A⁻¹`. -/
theorem transpose_nonsing_inv_eq_neg {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {A : Matrix m m R} (hA : A.transpose = -A) (hdet : IsUnit A.det) :
    A⁻¹.transpose = -A⁻¹ := by
  have hmul : A * (-A⁻¹.transpose) = 1 := by
    have ht := congrArg Matrix.transpose (Matrix.nonsing_inv_mul A hdet)
    rw [Matrix.transpose_mul, Matrix.transpose_one, hA, Matrix.neg_mul] at ht
    rw [Matrix.mul_neg, ht]
  calc
    A⁻¹.transpose = -(-A⁻¹.transpose) := (neg_neg _).symm
    _ = -(A⁻¹ * (A * (-A⁻¹.transpose))) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
    _ = -A⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Over any field `K`, the nonsingular inverse `A⁻¹` of a skew-symmetric matrix `A` is
unconditionally skew-symmetric (evaluating to `0` when `A.det = 0`). -/
theorem transpose_inv_eq_neg {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {A : Matrix m m K} (hA : A.transpose = -A) :
    A⁻¹.transpose = -A⁻¹ := by
  by_cases hdet : A.det = 0
  · have hnu : ¬IsUnit A.det := by simp [hdet]
    rw [Matrix.nonsing_inv_apply_not_isUnit A hnu, Matrix.transpose_zero, neg_zero]
  · exact transpose_nonsing_inv_eq_neg hA (Ne.isUnit hdet)

section BracketField

variable {n : ℕ}

/-- Pointwise skew-symmetry of `faddeevJackiwBracketMatrix a ξ` for every `a` and `ξ`. -/
theorem faddeevJackiwBracketMatrix_transpose (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    (faddeevJackiwBracketMatrix a ξ).transpose = -faddeevJackiwBracketMatrix a ξ := by
  rw [faddeevJackiwBracketMatrix_def]
  exact transpose_inv_eq_neg (faddeevJackiwMatrix_transpose a ξ)

/-- `faddeevJackiwBracketMatrix a` is unconditionally a skew-symmetric operator field on
`Fin n → ℝ`. -/
theorem isSkewSymmetricOperatorField_faddeevJackiwBracketMatrix (a : (Fin n → ℝ) → Fin n → ℝ) :
    IsSkewSymmetricOperatorField (faddeevJackiwBracketMatrix a) := by
  rw [isSkewSymmetricOperatorField_iff]
  exact faddeevJackiwBracketMatrix_transpose a

/-- When `(faddeevJackiwMatrix a ξ).det ≠ 0`, the Faddeev–Jackiw equation
`(faddeevJackiwMatrix a ξ).mulVec v = grad V ξ` is equivalent to the Hamiltonian velocity equation
`v = noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix a) V ξ`. -/
theorem faddeevJackiwMatrix_mulVec_eq_grad_iff {a : (Fin n → ℝ) → Fin n → ℝ}
    {V : (Fin n → ℝ) → ℝ} {ξ v : Fin n → ℝ} (hdet : (faddeevJackiwMatrix a ξ).det ≠ 0) :
    (faddeevJackiwMatrix a ξ).mulVec v = grad V ξ ↔
      v = noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix a) V ξ := by
  rw [noncanonicalHamiltonianVec_def, faddeevJackiwBracketMatrix_def]
  have hu : IsUnit (faddeevJackiwMatrix a ξ).det := Ne.isUnit hdet
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- The non-canonical bracket of the `i`-th coordinate projection with an observable `V` equals
the `i`-th component of `noncanonicalHamiltonianVec J V`. -/
theorem noncanonicalBracket_coord_left (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    noncanonicalBracket J (fun y ↦ y i) V ξ = noncanonicalHamiltonianVec J V ξ i := by
  rw [noncanonicalBracket_apply, grad_coord, noncanonicalHamiltonianVec_apply]
  simp [dotProduct, Pi.single_apply]

/-- Fundamental coordinate bracket identity: `{y_i, y_j}_J(ξ) = J(ξ)_{ij}`. -/
theorem noncanonicalBracket_coord_coord (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (i j : Fin n) :
    noncanonicalBracket J (fun y ↦ y i) (fun y ↦ y j) ξ = J ξ i j := by
  rw [noncanonicalBracket_coord_left, noncanonicalHamiltonianVec_apply, grad_coord]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Coordinate bracket expansion of the non-canonical Hamiltonian vector field:
$(J(\xi)\,\nabla V(\xi))_i = \sum_j \{y_i, y_j\}_J(\xi)\,\partial_j V(\xi)$. -/
theorem noncanonicalHamiltonianVec_apply_eq_sum_bracket
    (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ)
    (i : Fin n) :
    noncanonicalHamiltonianVec J V ξ i =
      ∑ j : Fin n, noncanonicalBracket J (fun y ↦ y i) (fun y ↦ y j) ξ * partialDeriv j V ξ := by
  rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [noncanonicalBracket_coord_coord, grad_apply]

end BracketField

end SkewAndEquationsOfMotion

/-! ### 2. Closed-Symplectic Inverse Jacobi Theorem -/

section ClosedSymplecticJacobi

variable {n : ℕ}

private lemma differentiableAt_det_of_entries {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} (hM : ∀ j k : Fin n, DifferentiableAt ℝ (fun y ↦ M y j k) ξ) :
    DifferentiableAt ℝ (fun y ↦ (M y).det) ξ := by
  have hfn : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M y (σ i) i := funext fun y ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  refine DifferentiableAt.const_mul ?_ _
  have hprod : ∀ s : Finset (Fin n),
      DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, M y (σ i) i) ξ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiableAt_const 1
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hM (σ a) a).fun_mul ih
  exact hprod Finset.univ

private lemma differentiableAt_matrix_inv_entry {f : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} (hf_det : (f ξ).det ≠ 0)
    (hf_diff : ∀ j k : Fin n, DifferentiableAt ℝ (fun y ↦ f y j k) ξ) (i q : Fin n) :
    DifferentiableAt ℝ (fun y ↦ (f y)⁻¹ i q) ξ := by
  have hfn : (fun y ↦ (f y)⁻¹ i q) = fun y ↦ ((f y).det)⁻¹ * (f y).adjugate i q :=
    funext fun y ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have hadj : DifferentiableAt ℝ (fun y ↦ (f y).adjugate i q) ξ := by
    have hadj_fn : (fun y ↦ (f y).adjugate i q) =
        fun y ↦ ((f y).updateRow q (Pi.single i 1)).det :=
      funext fun y ↦ Matrix.adjugate_apply (f y) i q
    rw [hadj_fn]
    refine differentiableAt_det_of_entries fun j k ↦ ?_
    by_cases hjq : j = q
    · subst hjq
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne hjq]
      exact hf_diff j k
  rw [hfn]
  exact ((differentiableAt_det_of_entries hf_diff).inv hf_det).fun_mul hadj

private lemma partialDeriv_matrix_inv_entry {f : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hf_det : ∀ y : Fin n → ℝ, (f y).det ≠ 0)
    (hf_diff : ∀ (y : Fin n → ℝ) (j k : Fin n), DifferentiableAt ℝ (fun z ↦ f z j k) y)
    (ξ : Fin n → ℝ) (m i q : Fin n) :
    partialDeriv m (fun y ↦ (f y)⁻¹ i q) ξ =
      -∑ p : Fin n, ∑ r : Fin n,
        (f ξ)⁻¹ i p * partialDeriv m (fun y ↦ f y p r) ξ * (f ξ)⁻¹ r q := by
  have hJdiff : ∀ r s : Fin n, DifferentiableAt ℝ (fun y ↦ (f y)⁻¹ r s) ξ :=
    fun r s ↦ differentiableAt_matrix_inv_entry (hf_det ξ) (hf_diff ξ) r s
  have hprod : ∀ p : Fin n,
      (∑ r : Fin n, f ξ p r * partialDeriv m (fun y ↦ (f y)⁻¹ r q) ξ) =
        -∑ r : Fin n, partialDeriv m (fun y ↦ f y p r) ξ * (f ξ)⁻¹ r q := fun p ↦ by
    have hid : (fun y ↦ ∑ r : Fin n, f y p r * (f y)⁻¹ r q) =
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) p q := funext fun y ↦ by
      have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (f y) (Ne.isUnit (hf_det y))) p) q
      simpa only [Matrix.mul_apply] using hm
    have h0 : partialDeriv m (fun y ↦ ∑ r : Fin n, f y p r * (f y)⁻¹ r q) ξ = 0 := by
      rw [hid, partialDeriv_const]
    rw [partialDeriv_finset_sum Finset.univ m fun r _ ↦
      (hf_diff ξ p r).fun_mul (hJdiff r q)] at h0
    have hsplit : (∑ r : Fin n, partialDeriv m (fun y ↦ f y p r * (f y)⁻¹ r q) ξ) =
        (∑ r : Fin n, partialDeriv m (fun y ↦ f y p r) ξ * (f ξ)⁻¹ r q) +
          ∑ r : Fin n, f ξ p r * partialDeriv m (fun y ↦ (f y)⁻¹ r q) ξ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ partialDeriv_mul m (hf_diff ξ p r) (hJdiff r q)
    rw [hsplit] at h0
    linarith
  have hlhs : (∑ p : Fin n, (f ξ)⁻¹ i p *
      ∑ r : Fin n, f ξ p r * partialDeriv m (fun y ↦ (f y)⁻¹ r q) ξ) =
        partialDeriv m (fun y ↦ (f y)⁻¹ i q) ξ := by
    calc
      _ = ∑ p : Fin n, ∑ r : Fin n,
          ((f ξ)⁻¹ i p * f ξ p r) * partialDeriv m (fun y ↦ (f y)⁻¹ r q) ξ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin n, (∑ p : Fin n, (f ξ)⁻¹ i p * f ξ p r) *
          partialDeriv m (fun y ↦ (f y)⁻¹ r q) ξ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i r *
          partialDeriv m (fun y ↦ (f y)⁻¹ r q) ξ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hm :=
            congrFun (congrFun (Matrix.nonsing_inv_mul (f ξ) (Ne.isUnit (hf_det ξ))) i) r
          rw [← hm, Matrix.mul_apply]
      _ = partialDeriv m (fun y ↦ (f y)⁻¹ i q) ξ := by
          simp [Matrix.one_apply]
  rw [← hlhs]
  calc
    (∑ p : Fin n, (f ξ)⁻¹ i p *
        ∑ r : Fin n, f ξ p r * partialDeriv m (fun y ↦ (f y)⁻¹ r q) ξ)
      = ∑ p : Fin n, (f ξ)⁻¹ i p *
          (-∑ r : Fin n, partialDeriv m (fun y ↦ f y p r) ξ * (f ξ)⁻¹ r q) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hprod p]
    _ = -∑ p : Fin n, ∑ r : Fin n,
          (f ξ)⁻¹ i p * partialDeriv m (fun y ↦ f y p r) ξ * (f ξ)⁻¹ r q := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_neg, neg_inj, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma noncanonicalBracket_nested_split {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {ξ : Fin n → ℝ} (hJdiff : ∀ i q : Fin n, DifferentiableAt ℝ (fun y ↦ J y i q) ξ)
    {a₀ b c : (Fin n → ℝ) → ℝ} (hb : ContDiffAt ℝ 2 b ξ) (hc : ContDiffAt ℝ 2 c ξ) :
    noncanonicalBracket J a₀ (noncanonicalBracket J b c) ξ =
      (∑ l : Fin n, ∑ m : Fin n, J ξ l m * partialDeriv l a₀ ξ *
        ∑ i : Fin n, ∑ q : Fin n,
          partialDeriv m (fun y ↦ J y i q) ξ * partialDeriv i b ξ * partialDeriv q c ξ) +
      noncanonicalBracket (fun _ ↦ J ξ) a₀ (noncanonicalBracket (fun _ ↦ J ξ) b c) ξ := by
  have hdiff_diff : ∀ m : Fin n,
      partialDeriv m (fun y ↦ noncanonicalBracket J b c y -
          noncanonicalBracket (fun _ ↦ J ξ) b c y) ξ =
        ∑ i : Fin n, ∑ q : Fin n,
          partialDeriv m (fun y ↦ J y i q) ξ * partialDeriv i b ξ * partialDeriv q c ξ :=
    fun m ↦ by
      have hfn : (fun y ↦ noncanonicalBracket J b c y -
          noncanonicalBracket (fun _ ↦ J ξ) b c y) =
            fun y ↦ ∑ i : Fin n, ∑ q : Fin n,
              (J y i q - J ξ i q) * (partialDeriv i b y * partialDeriv q c y) :=
        funext fun y ↦ by
          simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hterm : ∀ i q : Fin n, DifferentiableAt ℝ
          (fun y ↦ (J y i q - J ξ i q) * (partialDeriv i b y * partialDeriv q c y)) ξ :=
        fun i q ↦ ((hJdiff i q).fun_sub (differentiableAt_const _)).fun_mul
          ((differentiableAt_partialDeriv hb i).fun_mul (differentiableAt_partialDeriv hc q))
      rw [hfn, partialDeriv_finset_sum Finset.univ m fun i _ ↦
        DifferentiableAt.fun_sum fun q _ ↦ hterm i q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialDeriv_finset_sum Finset.univ m fun q _ ↦ hterm i q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [partialDeriv_mul m ((hJdiff i q).fun_sub (differentiableAt_const _))
        ((differentiableAt_partialDeriv hb i).fun_mul (differentiableAt_partialDeriv hc q)),
        sub_self, zero_mul, add_zero,
        partialDeriv_sub m (hJdiff i q) (differentiableAt_const _), partialDeriv_const, sub_zero]
      ring
  have hbr_diff : DifferentiableAt ℝ (noncanonicalBracket (fun _ ↦ J ξ) b c) ξ := by
    have hfn : noncanonicalBracket (fun _ ↦ J ξ) b c =
        fun y ↦ ∑ i : Fin n, ∑ q : Fin n, J ξ i q * (partialDeriv i b y * partialDeriv q c y) :=
      funext fun y ↦ by
        simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      ((differentiableAt_partialDeriv hb i).fun_mul
        (differentiableAt_partialDeriv hc q)).const_mul _
  have hbrJ_diff : DifferentiableAt ℝ (noncanonicalBracket J b c) ξ := by
    have hfn : noncanonicalBracket J b c =
        fun y ↦ ∑ i : Fin n, ∑ q : Fin n, J y i q * (partialDeriv i b y * partialDeriv q c y) :=
      funext fun y ↦ by
        simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun q _ ↦
      (hJdiff i q).fun_mul
        ((differentiableAt_partialDeriv hb i).fun_mul (differentiableAt_partialDeriv hc q))
  have hpd_split : ∀ m : Fin n, partialDeriv m (noncanonicalBracket J b c) ξ =
      (∑ i : Fin n, ∑ q : Fin n,
        partialDeriv m (fun y ↦ J y i q) ξ * partialDeriv i b ξ * partialDeriv q c ξ) +
      partialDeriv m (noncanonicalBracket (fun _ ↦ J ξ) b c) ξ := fun m ↦ by
    have hsub := partialDeriv_sub m hbrJ_diff hbr_diff
    rw [hdiff_diff m] at hsub
    linarith
  simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hpd_split m, mul_add, mul_add]
  refine congrArg (· + _) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma inv_jacobi_first_order_term {f : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hf_skew : IsSkewSymmetricOperatorField f)
    (hf_det : ∀ y : Fin n → ℝ, (f y).det ≠ 0)
    (hf_diff : ∀ (y : Fin n → ℝ) (j k : Fin n), DifferentiableAt ℝ (fun z ↦ f z j k) y)
    (ξ : Fin n → ℝ) (a₀ b c : (Fin n → ℝ) → ℝ) :
    (∑ l : Fin n, ∑ m : Fin n, (f ξ)⁻¹ l m * partialDeriv l a₀ ξ *
        ∑ i : Fin n, ∑ q : Fin n,
          partialDeriv m (fun y ↦ (f y)⁻¹ i q) ξ * partialDeriv i b ξ * partialDeriv q c ξ) =
      -∑ m : Fin n, ∑ p : Fin n, ∑ r : Fin n,
        ((f ξ)⁻¹.mulVec (grad a₀ ξ) m) * ((f ξ)⁻¹.mulVec (grad b ξ) p) *
          ((f ξ)⁻¹.mulVec (grad c ξ) r) * partialDeriv m (fun y ↦ f y p r) ξ := by
  have hJskew : (f ξ)⁻¹.transpose = -(f ξ)⁻¹ := transpose_inv_eq_neg (hf_skew ξ)
  have hcol : ∀ (g : (Fin n → ℝ) → ℝ) (k : Fin n),
      (∑ s : Fin n, (f ξ)⁻¹ s k * partialDeriv s g ξ) = -((f ξ)⁻¹.mulVec (grad g ξ) k) :=
    fun g k ↦ by
      have hanti : ∀ s : Fin n, (f ξ)⁻¹ s k = -(f ξ)⁻¹ k s := fun s ↦ by
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
          congrFun (congrFun hJskew k) s
      simp only [Matrix.mulVec, dotProduct, grad_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hanti s]; ring
  have hrow : ∀ (g : (Fin n → ℝ) → ℝ) (r : Fin n),
      (∑ q : Fin n, (f ξ)⁻¹ r q * partialDeriv q g ξ) = (f ξ)⁻¹.mulVec (grad g ξ) r :=
    fun _ _ ↦ rfl
  have dinner : ∀ m : Fin n,
      (∑ i : Fin n, ∑ q : Fin n,
          partialDeriv m (fun y ↦ (f y)⁻¹ i q) ξ * partialDeriv i b ξ * partialDeriv q c ξ) =
        ∑ p : Fin n, ∑ r : Fin n,
          ((f ξ)⁻¹.mulVec (grad b ξ) p) * ((f ξ)⁻¹.mulVec (grad c ξ) r) *
            partialDeriv m (fun y ↦ f y p r) ξ := fun m ↦ by
    calc
      _ = ∑ i : Fin n, ∑ q : Fin n, ∑ p : Fin n, ∑ r : Fin n,
            -((f ξ)⁻¹ i p * partialDeriv i b ξ * ((f ξ)⁻¹ r q * partialDeriv q c ξ) *
              partialDeriv m (fun y ↦ f y p r) ξ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [partialDeriv_matrix_inv_entry hf_det hf_diff ξ m i q, neg_mul, neg_mul,
            Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ p : Fin n, ∑ i : Fin n, ∑ r : Fin n, ∑ q : Fin n,
            -((f ξ)⁻¹ i p * partialDeriv i b ξ * ((f ξ)⁻¹ r q * partialDeriv q c ξ) *
              partialDeriv m (fun y ↦ f y p r) ξ) := by
          calc
            _ = ∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, _ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ p : Fin n, ∑ i : Fin n, ∑ q : Fin n, ∑ r : Fin n, _ := Finset.sum_comm
            _ = ∑ p : Fin n, ∑ i : Fin n, ∑ r : Fin n, ∑ q : Fin n, _ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin n, ∑ r : Fin n,
            (-((∑ i : Fin n, (f ξ)⁻¹ i p * partialDeriv i b ξ) *
              (∑ q : Fin n, (f ξ)⁻¹ r q * partialDeriv q c ξ) *
              partialDeriv m (fun y ↦ f y p r) ξ)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      _ = ∑ p : Fin n, ∑ r : Fin n,
            ((f ξ)⁻¹.mulVec (grad b ξ) p) * ((f ξ)⁻¹.mulVec (grad c ξ) r) *
              partialDeriv m (fun y ↦ f y p r) ξ := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hcol b p, hrow c r]
          ring
  calc
    _ = ∑ m : Fin n, (∑ l : Fin n, (f ξ)⁻¹ l m * partialDeriv l a₀ ξ) *
          (∑ i : Fin n, ∑ q : Fin n,
            partialDeriv m (fun y ↦ (f y)⁻¹ i q) ξ * partialDeriv i b ξ *
              partialDeriv q c ξ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ m : Fin n, (-((f ξ)⁻¹.mulVec (grad a₀ ξ) m)) *
          ∑ p : Fin n, ∑ r : Fin n,
            ((f ξ)⁻¹.mulVec (grad b ξ) p) * ((f ξ)⁻¹.mulVec (grad c ξ) r) *
              partialDeriv m (fun y ↦ f y p r) ξ :=
        Finset.sum_congr rfl fun m _ ↦ by rw [hcol a₀ m, dinner m]
    _ = -∑ m : Fin n, ∑ p : Fin n, ∑ r : Fin n,
          ((f ξ)⁻¹.mulVec (grad a₀ ξ) m) * ((f ξ)⁻¹.mulVec (grad b ξ) p) *
            ((f ξ)⁻¹.mulVec (grad c ξ) r) * partialDeriv m (fun y ↦ f y p r) ξ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [neg_mul, neg_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Closed-Symplectic Inverse Jacobi Theorem**: if `f` is a pointwise invertible skew-symmetric
matrix field on `Fin n → ℝ` with differentiable entries satisfying the cyclic exterior-closure
identity $\partial_i f_{jk} + \partial_j f_{ki} + \partial_k f_{ij} = 0$, then its pointwise
inverse `ξ ↦ (f ξ)⁻¹` satisfies the Jacobi identity on all `C^2` observables. -/
theorem satisfiesJacobiIdentity_inv_of_closed {f : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hf_skew : IsSkewSymmetricOperatorField f)
    (hf_det : ∀ ξ : Fin n → ℝ, (f ξ).det ≠ 0)
    (hf_diff : ∀ (ξ : Fin n → ℝ) (j k : Fin n), DifferentiableAt ℝ (fun y ↦ f y j k) ξ)
    (hf_closed : ∀ (ξ : Fin n → ℝ) (i j k : Fin n),
      partialDeriv i (fun y ↦ f y j k) ξ +
        partialDeriv j (fun y ↦ f y k i) ξ +
        partialDeriv k (fun y ↦ f y i j) ξ = 0) :
    SatisfiesJacobiIdentity (fun ξ ↦ (f ξ)⁻¹) := by
  rw [satisfiesJacobiIdentity_iff]
  intro g₁ g₂ g₃ hg₁ hg₂ hg₃ ξ
  have hJdiff : ∀ i q : Fin n, DifferentiableAt ℝ (fun y ↦ (f y)⁻¹ i q) ξ :=
    fun i q ↦ differentiableAt_matrix_inv_entry (hf_det ξ) (hf_diff ξ) i q
  have hJskew : (f ξ)⁻¹.transpose = -(f ξ)⁻¹ := transpose_inv_eq_neg (hf_skew ξ)
  have hconstJac : jacobiator (fun _ ↦ (f ξ)⁻¹) g₁ g₂ g₃ ξ = 0 :=
    satisfiesJacobiIdentity_const_of_transpose_eq_neg hJskew g₁ g₂ g₃ hg₁ hg₂ hg₃ ξ
  rw [jacobiator_apply] at hconstJac
  rw [jacobiator_apply,
    noncanonicalBracket_nested_split hJdiff hg₂.contDiffAt hg₃.contDiffAt (a₀ := g₁),
    noncanonicalBracket_nested_split hJdiff hg₃.contDiffAt hg₁.contDiffAt (a₀ := g₂),
    noncanonicalBracket_nested_split hJdiff hg₁.contDiffAt hg₂.contDiffAt (a₀ := g₃),
    inv_jacobi_first_order_term hf_skew hf_det hf_diff ξ g₁ g₂ g₃,
    inv_jacobi_first_order_term hf_skew hf_det hf_diff ξ g₂ g₃ g₁,
    inv_jacobi_first_order_term hf_skew hf_det hf_diff ξ g₃ g₁ g₂]
  let u₁ : Fin n → ℝ := (f ξ)⁻¹.mulVec (grad g₁ ξ)
  let u₂ : Fin n → ℝ := (f ξ)⁻¹.mulVec (grad g₂ ξ)
  let u₃ : Fin n → ℝ := (f ξ)⁻¹.mulVec (grad g₃ ξ)
  have hrot2 : (∑ p : Fin n, ∑ r : Fin n, ∑ m : Fin n,
        u₂ p * u₃ r * u₁ m * partialDeriv p (fun y ↦ f y r m) ξ) =
      ∑ m : Fin n, ∑ p : Fin n, ∑ r : Fin n,
        u₁ m * u₂ p * u₃ r * partialDeriv p (fun y ↦ f y r m) ξ := by
    calc
      _ = ∑ p : Fin n, ∑ m : Fin n, ∑ r : Fin n,
          u₂ p * u₃ r * u₁ m * partialDeriv p (fun y ↦ f y r m) ξ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ m : Fin n, ∑ p : Fin n, ∑ r : Fin n,
          u₂ p * u₃ r * u₁ m * partialDeriv p (fun y ↦ f y r m) ξ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrot3 : (∑ r : Fin n, ∑ m : Fin n, ∑ p : Fin n,
        u₃ r * u₁ m * u₂ p * partialDeriv r (fun y ↦ f y m p) ξ) =
      ∑ m : Fin n, ∑ p : Fin n, ∑ r : Fin n,
        u₁ m * u₂ p * u₃ r * partialDeriv r (fun y ↦ f y m p) ξ := by
    calc
      _ = ∑ m : Fin n, ∑ r : Fin n, ∑ p : Fin n,
          u₃ r * u₁ m * u₂ p * partialDeriv r (fun y ↦ f y m p) ξ := Finset.sum_comm
      _ = ∑ m : Fin n, ∑ p : Fin n, ∑ r : Fin n,
          u₃ r * u₁ m * u₂ p * partialDeriv r (fun y ↦ f y m p) ξ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcyc : (∑ m : Fin n, ∑ p : Fin n, ∑ r : Fin n,
        u₁ m * u₂ p * u₃ r * partialDeriv m (fun y ↦ f y p r) ξ) +
      (∑ p : Fin n, ∑ r : Fin n, ∑ m : Fin n,
        u₂ p * u₃ r * u₁ m * partialDeriv p (fun y ↦ f y r m) ξ) +
      (∑ r : Fin n, ∑ m : Fin n, ∑ p : Fin n,
        u₃ r * u₁ m * u₂ p * partialDeriv r (fun y ↦ f y m p) ξ) = 0 := by
    rw [hrot2, hrot3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hcl := hf_closed ξ m p r
    calc
      u₁ m * u₂ p * u₃ r * partialDeriv m (fun y ↦ f y p r) ξ +
          u₁ m * u₂ p * u₃ r * partialDeriv p (fun y ↦ f y r m) ξ +
          u₁ m * u₂ p * u₃ r * partialDeriv r (fun y ↦ f y m p) ξ
        = u₁ m * u₂ p * u₃ r * (partialDeriv m (fun y ↦ f y p r) ξ +
            partialDeriv p (fun y ↦ f y r m) ξ +
            partialDeriv r (fun y ↦ f y m p) ξ) := by ring
      _ = 0 := by rw [hcl, mul_zero]
  linarith

/-- Under the hypotheses of the Closed-Symplectic Inverse Jacobi Theorem, `ξ ↦ (f ξ)⁻¹` is a
Poisson operator field on `Fin n → ℝ`. -/
theorem isPoissonOperatorField_inv_of_closed {f : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hf_skew : IsSkewSymmetricOperatorField f)
    (hf_det : ∀ ξ : Fin n → ℝ, (f ξ).det ≠ 0)
    (hf_diff : ∀ (ξ : Fin n → ℝ) (j k : Fin n), DifferentiableAt ℝ (fun y ↦ f y j k) ξ)
    (hf_closed : ∀ (ξ : Fin n → ℝ) (i j k : Fin n),
      partialDeriv i (fun y ↦ f y j k) ξ +
        partialDeriv j (fun y ↦ f y k i) ξ +
        partialDeriv k (fun y ↦ f y i j) ξ = 0) :
    IsPoissonOperatorField (fun ξ ↦ (f ξ)⁻¹) := by
  rw [isPoissonOperatorField_iff, isSkewSymmetricOperatorField_iff]
  exact ⟨fun ξ ↦ transpose_inv_eq_neg (hf_skew ξ),
    satisfiesJacobiIdentity_inv_of_closed hf_skew hf_det hf_diff hf_closed⟩

/-- If `a : (Fin n → ℝ) → Fin n → ℝ` is `C^2` and `faddeevJackiwMatrix a` is everywhere
invertible, then `faddeevJackiwBracketMatrix a` satisfies the Jacobi identity on all `C^2`
observables. -/
theorem satisfiesJacobiIdentity_faddeevJackiwBracketMatrix {a : (Fin n → ℝ) → Fin n → ℝ}
    (ha : ContDiff ℝ 2 a) (hdet : ∀ ξ : Fin n → ℝ, (faddeevJackiwMatrix a ξ).det ≠ 0) :
    SatisfiesJacobiIdentity (faddeevJackiwBracketMatrix a) := by
  have heq : faddeevJackiwBracketMatrix a = fun ξ ↦ (faddeevJackiwMatrix a ξ)⁻¹ :=
    funext fun ξ ↦ faddeevJackiwBracketMatrix_def a ξ
  rw [heq]
  have hcomp : ∀ m : Fin n, ContDiff ℝ 2 (fun y ↦ a y m) :=
    fun m ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) m).comp ha
  refine satisfiesJacobiIdentity_inv_of_closed
    (isSkewSymmetricOperatorField_faddeevJackiwMatrix a) hdet (fun ξ j k ↦ ?_) (fun ξ i j k ↦ ?_)
  · have hfn : (fun y ↦ faddeevJackiwMatrix a y j k) =
        fun y ↦ partialDeriv j (fun z ↦ a z k) y - partialDeriv k (fun z ↦ a z j) y :=
      funext fun y ↦ faddeevJackiwMatrix_apply a y j k
    rw [hfn]
    exact (differentiable_partialDeriv (hcomp k) j ξ).fun_sub
      (differentiable_partialDeriv (hcomp j) k ξ)
  · exact faddeevJackiwMatrix_cyclic_partialDeriv_eq_zero (fun m ↦ (hcomp m).contDiffAt) i j k

/-- If `a : (Fin n → ℝ) → Fin n → ℝ` is `C^2` and `faddeevJackiwMatrix a` is everywhere
invertible, then `faddeevJackiwBracketMatrix a` is a Poisson operator field on `Fin n → ℝ`. -/
theorem isPoissonOperatorField_faddeevJackiwBracketMatrix {a : (Fin n → ℝ) → Fin n → ℝ}
    (ha : ContDiff ℝ 2 a) (hdet : ∀ ξ : Fin n → ℝ, (faddeevJackiwMatrix a ξ).det ≠ 0) :
    IsPoissonOperatorField (faddeevJackiwBracketMatrix a) := by
  rw [isPoissonOperatorField_iff]
  exact ⟨isSkewSymmetricOperatorField_faddeevJackiwBracketMatrix a,
    satisfiesJacobiIdentity_faddeevJackiwBracketMatrix ha hdet⟩

end ClosedSymplecticJacobi

/-! ### 3. Non-constant Poisson witness and exterior-closure sharpness counterexample -/

section Witnesses

/-- Non-affine smooth planar canonical one-form $a(\xi) = (0, \xi_0 + \frac{1}{3}\xi_0^3)$. -/
noncomputable def cubicPlanarOneForm (ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, ξ 0 + ξ 0 ^ 3 / 3]

theorem cubicPlanarOneForm_def (ξ : Fin 2 → ℝ) :
    cubicPlanarOneForm ξ = ![0, ξ 0 + ξ 0 ^ 3 / 3] := (rfl)

@[simp, grind =]
theorem cubicPlanarOneForm_zero (ξ : Fin 2 → ℝ) :
    cubicPlanarOneForm ξ 0 = 0 := (rfl)

@[simp, grind =]
theorem cubicPlanarOneForm_one (ξ : Fin 2 → ℝ) :
    cubicPlanarOneForm ξ 1 = ξ 0 + ξ 0 ^ 3 / 3 := (rfl)

private lemma contDiff_cubicPlanarOneForm : ContDiff ℝ 2 cubicPlanarOneForm := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · simp only [Fin.mk_one, cubicPlanarOneForm_one]
    have hp0 : ContDiff ℝ 2 (fun ξ : Fin 2 → ℝ ↦ ξ 0) :=
      contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
    exact hp0.add ((hp0.pow 3).div_const 3)

private lemma faddeevJackiwMatrix_cubicPlanarOneForm (ξ : Fin 2 → ℝ) :
    faddeevJackiwMatrix cubicPlanarOneForm ξ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 + ξ 0 ^ 2
        else if i = 1 ∧ j = 0 then -(1 + ξ 0 ^ 2)
        else 0 := by
  have hp01 : partialDeriv 0 (fun y : Fin 2 → ℝ ↦ y 0 + y 0 ^ 3 / 3) ξ = 1 + ξ 0 ^ 2 := by
    have hfn : (fun y : Fin 2 → ℝ ↦ y 0 + y 0 ^ 3 / 3) =
        fun y ↦ y 0 + (3⁻¹ : ℝ) * (y 0 * (y 0 * y 0)) := funext fun y ↦ by ring
    have hd0 := differentiableAt_apply (𝕜 := ℝ) (0 : Fin 2) ξ
    rw [hfn, partialDeriv_add 0 hd0 ((hd0.fun_mul (hd0.fun_mul hd0)).const_mul _),
      partialDeriv_coord_self, partialDeriv_const_mul,
      partialDeriv_mul 0 hd0 (hd0.fun_mul hd0), partialDeriv_mul 0 hd0 hd0,
      partialDeriv_coord_self]
    ring
  ext i j
  rw [faddeevJackiwMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, cubicPlanarOneForm_one, cubicPlanarOneForm_zero,
      and_self, ↓reduceIte, hp01, partialDeriv_const, sub_zero]
  · simp only [Fin.mk_one, Fin.zero_eta, cubicPlanarOneForm_zero, cubicPlanarOneForm_one,
      partialDeriv_const, hp01, zero_sub]
    simp
  · simp

private lemma det_faddeevJackiwMatrix_cubicPlanarOneForm (ξ : Fin 2 → ℝ) :
    (faddeevJackiwMatrix cubicPlanarOneForm ξ).det = (1 + ξ 0 ^ 2) ^ 2 := by
  rw [faddeevJackiwMatrix_cubicPlanarOneForm, Matrix.det_fin_two]
  simp only [Matrix.of_apply, and_self, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one,
    and_false, false_and, Fin.one_eq_zero_iff]
  ring

/-- The Faddeev–Jackiw bracket matrix field of `cubicPlanarOneForm` is a Poisson operator field on
`Fin 2 → ℝ`. -/
theorem isPoissonOperatorField_faddeevJackiwBracketMatrix_cubicPlanarOneForm :
    IsPoissonOperatorField (faddeevJackiwBracketMatrix cubicPlanarOneForm) :=
  isPoissonOperatorField_faddeevJackiwBracketMatrix contDiff_cubicPlanarOneForm fun ξ ↦ by
    rw [det_faddeevJackiwMatrix_cubicPlanarOneForm]
    positivity

/-- The Faddeev–Jackiw bracket matrix field of `cubicPlanarOneForm` is non-constant across phase
space. -/
theorem faddeevJackiwBracketMatrix_cubicPlanarOneForm_nonconst :
    faddeevJackiwBracketMatrix cubicPlanarOneForm 0 ≠
      faddeevJackiwBracketMatrix cubicPlanarOneForm ![1, 0] := by
  intro heq
  have hmul : ∀ ξ : Fin 2 → ℝ,
      (faddeevJackiwMatrix cubicPlanarOneForm ξ *
        faddeevJackiwBracketMatrix cubicPlanarOneForm ξ) 0 0 = 1 := fun ξ ↦ by
    have hd : (faddeevJackiwMatrix cubicPlanarOneForm ξ).det ≠ 0 := by
      rw [det_faddeevJackiwMatrix_cubicPlanarOneForm]; positivity
    rw [faddeevJackiwBracketMatrix_def, Matrix.mul_nonsing_inv _ (Ne.isUnit hd),
      Matrix.one_apply_eq]
  have h0 := hmul 0
  have h1 := hmul ![1, 0]
  rw [heq] at h0
  rw [faddeevJackiwMatrix_cubicPlanarOneForm, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  simp only [Matrix.of_apply, and_self, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one,
    and_false, false_and, zero_mul, zero_add, Pi.zero_apply, Matrix.cons_val_zero] at h0 h1
  linarith

/-- Non-vacuity witness: there exists a `C^2` canonical one-form on `Fin 2 → ℝ` with everywhere
invertible Faddeev–Jackiw matrix whose bracket matrix field is a genuinely state-dependent
(non-constant) Poisson operator field. -/
theorem exists_nonconst_faddeevJackiwBracketMatrix_isPoissonOperatorField :
    ∃ a : (Fin 2 → ℝ) → Fin 2 → ℝ, ContDiff ℝ 2 a ∧
      (∀ ξ : Fin 2 → ℝ, (faddeevJackiwMatrix a ξ).det ≠ 0) ∧
      IsPoissonOperatorField (faddeevJackiwBracketMatrix a) ∧
      ∃ ξ₁ ξ₂ : Fin 2 → ℝ,
        faddeevJackiwBracketMatrix a ξ₁ ≠ faddeevJackiwBracketMatrix a ξ₂ :=
  ⟨cubicPlanarOneForm, contDiff_cubicPlanarOneForm,
    fun ξ ↦ by rw [det_faddeevJackiwMatrix_cubicPlanarOneForm]; positivity,
    isPoissonOperatorField_faddeevJackiwBracketMatrix_cubicPlanarOneForm,
    0, ![1, 0], faddeevJackiwBracketMatrix_cubicPlanarOneForm_nonconst⟩

/-- Smooth pointwise-invertible skew-symmetric $4 \times 4$ matrix field on `Fin 4 → ℝ` violating
exterior closure (`f ξ 0 1 = 1 + (ξ 2) ^ 2`, `f ξ 2 3 = 1`). -/
def nonClosedSkewMatrix4D (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 + ξ 2 ^ 2
    else if i = 1 ∧ j = 0 then -(1 + ξ 2 ^ 2)
    else if i = 2 ∧ j = 3 then 1
    else if i = 3 ∧ j = 2 then -1
    else 0

theorem nonClosedSkewMatrix4D_def (ξ : Fin 4 → ℝ) :
    nonClosedSkewMatrix4D ξ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then 1 + ξ 2 ^ 2
        else if i = 1 ∧ j = 0 then -(1 + ξ 2 ^ 2)
        else if i = 2 ∧ j = 3 then 1
        else if i = 3 ∧ j = 2 then -1
        else 0 := (rfl)

@[simp, grind =]
theorem nonClosedSkewMatrix4D_apply (ξ : Fin 4 → ℝ) (i j : Fin 4) :
    nonClosedSkewMatrix4D ξ i j =
      if i = 0 ∧ j = 1 then 1 + ξ 2 ^ 2
      else if i = 1 ∧ j = 0 then -(1 + ξ 2 ^ 2)
      else if i = 2 ∧ j = 3 then 1
      else if i = 3 ∧ j = 2 then -1
      else 0 := (rfl)

private noncomputable def nonClosedSkewMatrix4DInv (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -(1 + ξ 2 ^ 2)⁻¹
    else if i = 1 ∧ j = 0 then (1 + ξ 2 ^ 2)⁻¹
    else if i = 2 ∧ j = 3 then -1
    else if i = 3 ∧ j = 2 then 1
    else 0

private lemma nonClosedSkewMatrix4D_mul_inv (ξ : Fin 4 → ℝ) :
    nonClosedSkewMatrix4D ξ * nonClosedSkewMatrix4DInv ξ = 1 := by
  have hpos : 1 + ξ 2 ^ 2 ≠ 0 := by positivity
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    (dsimp [nonClosedSkewMatrix4DInv, Matrix.one_apply]; field_simp [hpos]; simp)

/-- `nonClosedSkewMatrix4D` is a skew-symmetric operator field on `Fin 4 → ℝ`. -/
theorem isSkewSymmetricOperatorField_nonClosedSkewMatrix4D :
    IsSkewSymmetricOperatorField nonClosedSkewMatrix4D := by
  rw [isSkewSymmetricOperatorField_iff]
  intro ξ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonClosedSkewMatrix4D_apply]

/-- `nonClosedSkewMatrix4D ξ` has nonzero determinant at every `ξ : Fin 4 → ℝ`. -/
theorem det_nonClosedSkewMatrix4D_ne_zero (ξ : Fin 4 → ℝ) :
    (nonClosedSkewMatrix4D ξ).det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det (nonClosedSkewMatrix4D_mul_inv ξ)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Every matrix entry of `nonClosedSkewMatrix4D` is smooth (`C^∞`) on `Fin 4 → ℝ`. -/
theorem contDiff_nonClosedSkewMatrix4D_entry (i j : Fin 4) :
    ContDiff ℝ ∞ (fun ξ ↦ nonClosedSkewMatrix4D ξ i j) := by
  have hp2 : ContDiff ℝ ∞ (fun ξ : Fin 4 → ℝ ↦ 1 + ξ 2 ^ 2) :=
    contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).pow 2)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonClosedSkewMatrix4D_apply,
      and_self, ↓reduceIte, Fin.isValue]
  all_goals first | exact hp2 | exact hp2.neg | exact contDiff_const

private lemma inv_nonClosedSkewMatrix4D_eq (ξ : Fin 4 → ℝ) :
    (nonClosedSkewMatrix4D ξ)⁻¹ = nonClosedSkewMatrix4DInv ξ := by
  have hu : IsUnit (nonClosedSkewMatrix4D ξ).det :=
    Ne.isUnit (det_nonClosedSkewMatrix4D_ne_zero ξ)
  calc
    (nonClosedSkewMatrix4D ξ)⁻¹
      = (nonClosedSkewMatrix4D ξ)⁻¹ *
          (nonClosedSkewMatrix4D ξ * nonClosedSkewMatrix4DInv ξ) := by
        rw [nonClosedSkewMatrix4D_mul_inv, Matrix.mul_one]
    _ = ((nonClosedSkewMatrix4D ξ)⁻¹ * nonClosedSkewMatrix4D ξ) *
          nonClosedSkewMatrix4DInv ξ := (Matrix.mul_assoc _ _ _).symm
    _ = nonClosedSkewMatrix4DInv ξ := by
        rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Explicit Jacobiator failure of `(nonClosedSkewMatrix4D ·)⁻¹` on coordinate projections
`(y ↦ y 0)`, `(y ↦ y 1)`, `(y ↦ y 3)` at `![0, 0, 1, 0]`: its value is `1 / 2 ≠ 0`. -/
theorem jacobiator_inv_nonClosedSkewMatrix4D :
    jacobiator (fun ξ ↦ (nonClosedSkewMatrix4D ξ)⁻¹)
      (fun y ↦ y 0) (fun y ↦ y 1) (fun y ↦ y 3) ![0, 0, 1, 0] = 1 / 2 := by
  let J : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun ξ ↦ (nonClosedSkewMatrix4D ξ)⁻¹
  have hJ : ∀ ξ, J ξ = nonClosedSkewMatrix4DInv ξ := inv_nonClosedSkewMatrix4D_eq
  have h13 : noncanonicalBracket J (fun y ↦ y 1) (fun y ↦ y 3) = fun _ ↦ 0 := by
    ext ξ; rw [noncanonicalBracket_coord_coord, hJ]; simp [nonClosedSkewMatrix4DInv]
  have h30 : noncanonicalBracket J (fun y ↦ y 3) (fun y ↦ y 0) = fun _ ↦ 0 := by
    ext ξ; rw [noncanonicalBracket_coord_coord, hJ]; simp [nonClosedSkewMatrix4DInv]
  have h01 : noncanonicalBracket J (fun y ↦ y 0) (fun y ↦ y 1) =
      fun ξ ↦ (-1 : ℝ) / (1 + ξ 2 * ξ 2) := by
    ext ξ
    rw [noncanonicalBracket_coord_coord, hJ]
    simp only [nonClosedSkewMatrix4DInv, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte]
    ring
  have hconst0 : ∀ f : (Fin 4 → ℝ) → ℝ,
      noncanonicalBracket J f (fun _ ↦ (0 : ℝ)) ![0, 0, 1, 0] = 0 := fun f ↦ by
    rw [noncanonicalBracket_apply, grad_const, Matrix.mulVec_zero, dotProduct_zero]
  change jacobiator J (fun y ↦ y 0) (fun y ↦ y 1) (fun y ↦ y 3) ![0, 0, 1, 0] = 1 / 2
  rw [jacobiator_apply, h13, h30, h01, hconst0, hconst0, zero_add, zero_add,
    noncanonicalBracket_coord_left, noncanonicalHamiltonianVec_apply, hJ, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 2) ![0, 0, 1, 0] :=
    differentiableAt_apply (𝕜 := ℝ) (2 : Fin 4) ![0, 0, 1, 0]
  have hden : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ 1 + y 2 * y 2) ![0, 0, 1, 0] :=
    (differentiableAt_const (1 : ℝ)).fun_add (hd2.fun_mul hd2)
  have hden_ne : (1 + (![0, 0, 1, 0] : Fin 4 → ℝ) 2 * (![0, 0, 1, 0] : Fin 4 → ℝ) 2 : ℝ) ≠ 0 :=
    by norm_num
  have hpd_den : partialDeriv 2 (fun y : Fin 4 → ℝ ↦ 1 + y 2 * y 2) ![0, 0, 1, 0] = 2 := by
    rw [partialDeriv_add 2 (differentiableAt_const 1) (hd2.fun_mul hd2), partialDeriv_const,
      partialDeriv_mul 2 hd2 hd2, partialDeriv_coord_self]
    norm_num
  have hpd_quot :
      partialDeriv 2 (fun y : Fin 4 → ℝ ↦ (-1 : ℝ) / (1 + y 2 * y 2)) ![0, 0, 1, 0] = 1 / 2 := by
    rw [partialDeriv_div 2 (differentiableAt_const (-1 : ℝ)) hden hden_ne, partialDeriv_const,
      hpd_den]
    norm_num
  simp only [nonClosedSkewMatrix4DInv, Matrix.of_apply, Fin.isValue, ↓reduceIte, and_self,
    grad_apply, hpd_quot]
  norm_num

/-- Sharpness of exterior closure in the Closed-Symplectic Inverse Jacobi Theorem:
`ξ ↦ (nonClosedSkewMatrix4D ξ)⁻¹` violates `SatisfiesJacobiIdentity`. -/
theorem not_satisfiesJacobiIdentity_inv_nonClosedSkewMatrix4D :
    ¬SatisfiesJacobiIdentity (fun ξ ↦ (nonClosedSkewMatrix4D ξ)⁻¹) := by
  rw [satisfiesJacobiIdentity_iff]
  intro hJac
  have h0 := hJac (fun y ↦ y 0) (fun y ↦ y 1) (fun y ↦ y 3)
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0)
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1)
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3) ![0, 0, 1, 0]
  rw [jacobiator_inv_nonClosedSkewMatrix4D] at h0
  norm_num at h0

/-- Sharpness witness packaging `nonClosedSkewMatrix4D`: there exists a smooth
pointwise-invertible skew-symmetric operator field on `Fin 4 → ℝ` whose pointwise inverse fails
the Jacobi identity because exterior closure fails. -/
theorem exists_skew_det_ne_zero_not_satisfiesJacobiIdentity_inv :
    ∃ f : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      IsSkewSymmetricOperatorField f ∧
      (∀ ξ : Fin 4 → ℝ, (f ξ).det ≠ 0) ∧
      (∀ i j : Fin 4, ContDiff ℝ ∞ (fun ξ ↦ f ξ i j)) ∧
      ¬SatisfiesJacobiIdentity (fun ξ ↦ (f ξ)⁻¹) :=
  ⟨nonClosedSkewMatrix4D, isSkewSymmetricOperatorField_nonClosedSkewMatrix4D,
    det_nonClosedSkewMatrix4D_ne_zero, contDiff_nonClosedSkewMatrix4D_entry,
    not_satisfiesJacobiIdentity_inv_nonClosedSkewMatrix4D⟩

end Witnesses

end Dynamics
