module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Scheduled Relaxation Jacobi Cycles and Amplification Polynomials

General algebraic and spectral theory of Scheduled Relaxation Jacobi (SRJ) cycles for linear
systems `A *ᵥ x = b`, valid under standard Lean axioms:

1. **SRJ steps, cycles, and amplification polynomials**: `Matrix.srjFactorMatrix`,
   `Matrix.srjStep`, `Matrix.srjCycle`, `Matrix.srjIterMatrix`, and
   `Polynomial.srjAmplificationPoly`, together with commutativity of SRJ factors, consistency
   `G_ω(1) = 1`, stiffness slope `G_ω'(1) = ∑ ω_i`, and unrelaxed power reduction `G_{(1,…,1)} =
   X^M`.
2. **Error recurrences and smoother equivalence**: residual update form
   `A.srjStep ω b x = x + ω • (A.diagPart⁻¹ *ᵥ (b - A *ᵥ x))`, exact fixed-point preservation of
   `A⁻¹ *ᵥ b`, multi-cycle error propagation `(A.srjCycle ω b)^[k] x₀ - A⁻¹ *ᵥ b =
   (srjIterMatrix A.jacobiMatrix ω)^k *ᵥ (x₀ - A⁻¹ *ᵥ b)`, and equivalence from `x₀ = 0` with
   non-stationary diagonal-preconditioned Richardson smoothing.
3. **Spectral mapping and global convergence**: exact complex spectral mapping
   `spectrum ℂ (srjIterMatrix B ω) = eval · '' spectrum ℂ B`, necessary and sufficient complex SRJ
   convergence via `spectralRadius ℂ (srjIterMatrix A.jacobiMatrix ω) < 1`, and real SRJ global
   convergence whenever `‖G_ω(z)‖ < 1` on a complex superset of `spectrum ℂ A.jacobiMatrix`.

## Main declarations

- `Matrix.srjFactorMatrix`, `Matrix.srjStep`, `Matrix.srjCycle`, `Matrix.srjIterMatrix`,
  `Matrix.commute_srjFactorMatrix`, `Matrix.aeval_srjAmplificationPoly`.
- `Polynomial.srjAmplificationPoly`, `Polynomial.srjAmplificationPoly_eval_one`,
  `Polynomial.derivative_srjAmplificationPoly_eval_one`,
  `Polynomial.srjAmplificationPoly_replicate_one`.
- `Matrix.srjStep_eq_add_diagPart_inv_mulVec`, `Matrix.srjCycle_iterate_sub_inv_mulVec`,
  `Matrix.srjCycle_ofFn_zero_eq_richardsonSmootherIter`.
- `Matrix.spectrum_srjIterMatrix`, `Matrix.spectralRadius_srjIterMatrix_lt_one_of_forall`,
  `Matrix.forall_tendsto_srjCycle_iterate_iff_spectralRadius_lt_one`,
  `Matrix.forall_tendsto_srjCycle_iterate_of_real_spectrum_subset`.
- `Matrix.srj_fin_two_convergence_witness`, `Polynomial.srj_slope_two_witness`.

## References

* Mohammad Shafaet Islam, Qiqi Wang, *Scheduled Relaxation Jacobi schemes for non-elliptic
  partial differential equations*, arXiv:2112.06854 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial
open scoped Topology

namespace Matrix

/-! ### 1. Scheduled Relaxation Jacobi Steps, Cycles, and Factor Commutativity -/

section SRJFactorDefs

variable {I R : Type*} [DecidableEq I] [CommRing R]

/-- The single-step relaxation matrix `(1 - ω) • 1 + ω • B` associated with iteration matrix `B`
and relaxation parameter `ω`. -/
def srjFactorMatrix (B : Matrix I I R) (ω : R) : Matrix I I R :=
  (1 - ω) • (1 : Matrix I I R) + ω • B

/-- Definitional expansion of `Matrix.srjFactorMatrix`. -/
theorem srjFactorMatrix_def (B : Matrix I I R) (ω : R) :
    srjFactorMatrix B ω = (1 - ω) • (1 : Matrix I I R) + ω • B := by rfl

@[simp, grind =]
theorem srjFactorMatrix_zero (B : Matrix I I R) : srjFactorMatrix B 0 = 1 := by
  simp [srjFactorMatrix_def]

@[simp, grind =]
theorem srjFactorMatrix_one (B : Matrix I I R) : srjFactorMatrix B 1 = B := by
  simp [srjFactorMatrix_def]

end SRJFactorDefs

section SRJDefs

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- One weighted Jacobi relaxation step with weight `ω` for `A *ᵥ x = b`:
`x ↦ ((1 - ω) • 1 + ω • A.jacobiMatrix) *ᵥ x + ω • (A.diagPart⁻¹ *ᵥ b)`. -/
noncomputable def srjStep (A : Matrix I I R) (ω : R) (b x : I → R) : I → R :=
  ((1 - ω) • (1 : Matrix I I R) + ω • A.jacobiMatrix) *ᵥ x + ω • (A.diagPart⁻¹ *ᵥ b)

/-- Definitional expansion of `Matrix.srjStep`. -/
theorem srjStep_def (A : Matrix I I R) (ω : R) (b x : I → R) :
    A.srjStep ω b x =
      ((1 - ω) • (1 : Matrix I I R) + ω • A.jacobiMatrix) *ᵥ x + ω • (A.diagPart⁻¹ *ᵥ b) := by
  rfl

/-- Evaluating `Matrix.srjStep` at weight `ω = 0` leaves `x` unchanged. -/
@[simp, grind =]
theorem srjStep_zero (A : Matrix I I R) (b x : I → R) : A.srjStep 0 b x = x := by
  simp [srjStep_def]

/-- Evaluating `Matrix.srjStep` at weight `ω = 1` gives the unweighted Jacobi step. -/
@[simp, grind =]
theorem srjStep_one (A : Matrix I I R) (b x : I → R) :
    A.srjStep 1 b x = splittingStep A.diagPart (A.diagPart - A) b x := by
  rw [srjStep_def, sub_self, zero_smul, zero_add, one_smul, one_smul,
    splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_def, jacobiMatrix_def]

/-- One full Scheduled Relaxation Jacobi (SRJ) cycle applying the list `ω` of relaxation factors
sequentially to `x`. -/
noncomputable def srjCycle (A : Matrix I I R) (ω : List R) (b x : I → R) : I → R :=
  ω.foldl (fun y w ↦ A.srjStep w b y) x

/-- Definitional expansion of `Matrix.srjCycle`. -/
theorem srjCycle_def (A : Matrix I I R) (ω : List R) (b x : I → R) :
    A.srjCycle ω b x = ω.foldl (fun y w ↦ A.srjStep w b y) x := by rfl

/-- An empty SRJ schedule leaves `x` unchanged. -/
@[simp, grind =]
theorem srjCycle_nil (A : Matrix I I R) (b x : I → R) : A.srjCycle [] b x = x := by rfl

/-- Consing a relaxation factor `w` onto an SRJ cycle applies `srjStep w` first, then `ws`. -/
@[simp, grind =]
theorem srjCycle_cons (A : Matrix I I R) (w : R) (ws : List R) (b x : I → R) :
    A.srjCycle (w :: ws) b x = A.srjCycle ws b (A.srjStep w b x) := by rfl

/-- A single-step SRJ cycle `[w]` coincides with `srjStep w`. -/
@[grind =]
theorem srjCycle_singleton (A : Matrix I I R) (w : R) (b x : I → R) :
    A.srjCycle [w] b x = A.srjStep w b x := by rfl

/-- Any two SRJ factor matrices for the same base matrix `B` commute. -/
theorem commute_srjFactorMatrix (B : Matrix I I R) (ω₁ ω₂ : R) :
    Commute (srjFactorMatrix B ω₁) (srjFactorMatrix B ω₂) := by
  have h (w : R) :
      srjFactorMatrix B w = Polynomial.aeval B (C (1 - w) + C w * X) := by
    simp [srjFactorMatrix_def, Algebra.algebraMap_eq_smul_one, sub_smul]
  rw [h ω₁, h ω₂, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- The cumulative SRJ iteration matrix `∏_{w ∈ ω} ((1 - w) I + w B)`. -/
def srjIterMatrix (B : Matrix I I R) (ω : List R) : Matrix I I R :=
  (ω.map (srjFactorMatrix B)).prod

/-- Definitional expansion of `Matrix.srjIterMatrix`. -/
theorem srjIterMatrix_def (B : Matrix I I R) (ω : List R) :
    srjIterMatrix B ω = (ω.map (srjFactorMatrix B)).prod := by rfl

@[simp, grind =]
theorem srjIterMatrix_nil (B : Matrix I I R) : srjIterMatrix B [] = 1 := by rfl

@[simp, grind =]
theorem srjIterMatrix_cons (B : Matrix I I R) (w : R) (ws : List R) :
    srjIterMatrix B (w :: ws) = srjFactorMatrix B w * srjIterMatrix B ws := by
  simp [srjIterMatrix_def]

@[grind =]
theorem srjIterMatrix_singleton (B : Matrix I I R) (w : R) :
    srjIterMatrix B [w] = srjFactorMatrix B w := by
  simp [srjIterMatrix_def]

private lemma srjIterMatrix_commute_factor (B : Matrix I I R) (ω : List R) (w : R) :
    Commute (srjIterMatrix B ω) (srjFactorMatrix B w) := by
  induction ω with
  | nil => simp
  | cons u us ih =>
    rw [srjIterMatrix_cons]
    exact (commute_srjFactorMatrix B u w).mul_left ih

end SRJDefs

end Matrix

namespace Polynomial

section AmplificationPoly

variable {R : Type*} [CommRing R]

/-- The amplification polynomial $G_M(\lambda) = \prod_{i=1}^M [(1 - \omega_i) + \omega_i \lambda]$
associated with a list `ω` of SRJ relaxation factors. -/
noncomputable def srjAmplificationPoly (ω : List R) : Polynomial R :=
  (ω.map fun w ↦ C (1 - w) + C w * X).prod

/-- Definitional expansion of `Polynomial.srjAmplificationPoly`. -/
theorem srjAmplificationPoly_def (ω : List R) :
    srjAmplificationPoly ω = (ω.map fun w ↦ C (1 - w) + C w * X).prod := by rfl

@[simp, grind =]
theorem srjAmplificationPoly_nil : srjAmplificationPoly ([] : List R) = 1 := by rfl

@[simp, grind =]
theorem srjAmplificationPoly_cons (w : R) (ws : List R) :
    srjAmplificationPoly (w :: ws) = (C (1 - w) + C w * X) * srjAmplificationPoly ws := by
  simp [srjAmplificationPoly_def]

@[simp, grind =]
theorem srjAmplificationPoly_eval (ω : List R) (z : R) :
    (srjAmplificationPoly ω).eval z = (ω.map fun w ↦ (1 - w) + w * z).prod := by
  induction ω with
  | nil => simp
  | cons w ws ih => simp [eval_mul, ih]

/-- Every SRJ amplification polynomial satisfies the normalization $G_M(1) = 1$. -/
@[grind =]
theorem srjAmplificationPoly_eval_one (ω : List R) :
    (srjAmplificationPoly ω).eval 1 = 1 := by
  induction ω with
  | nil => simp
  | cons w ws ih => simp [ih]

/-- The slope of an SRJ amplification polynomial at $\lambda = 1$ equals the sum of the
relaxation factors: $G_M'(1) = \sum_{i=1}^M \omega_i$. -/
@[simp, grind =]
theorem derivative_srjAmplificationPoly_eval_one (ω : List R) :
    (Polynomial.derivative (srjAmplificationPoly ω)).eval 1 = ω.sum := by
  induction ω with
  | nil => simp
  | cons w ws ih =>
    rw [srjAmplificationPoly_cons, derivative_mul, eval_add, eval_mul, eval_mul,
      srjAmplificationPoly_eval_one, ih]
    have hderiv : Polynomial.derivative (C (1 - w) + C w * X) = C w := by simp
    have heval : (C (1 - w) + C w * X).eval 1 = 1 := by simp
    rw [hderiv, heval, eval_C, List.sum_cons]
    ring

/-- Ring homomorphisms map `srjAmplificationPoly ω` to `srjAmplificationPoly (ω.map f)`. -/
theorem srjAmplificationPoly_map {S : Type*} [CommRing S] (f : R →+* S) (ω : List R) :
    (srjAmplificationPoly ω).map f = srjAmplificationPoly (ω.map f) := by
  induction ω with
  | nil => simp
  | cons w ws ih => simp [Polynomial.map_mul, Polynomial.map_add, ih]

/-- Setting all $M$ relaxation factors to $1$ recovers $G_M(\lambda) = \lambda^M$ ($M$ steps of
unrelaxed Jacobi iteration). -/
@[simp, grind =]
theorem srjAmplificationPoly_replicate_one (M : ℕ) :
    srjAmplificationPoly (List.replicate M (1 : R)) = X ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, srjAmplificationPoly_cons, ih, pow_succ']
    simp

/-- Degree upper bound $\deg G_M \le |\omega|$. -/
theorem natDegree_srjAmplificationPoly_le (ω : List R) :
    (srjAmplificationPoly ω).natDegree ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons w ws ih =>
    rw [srjAmplificationPoly_cons, List.length_cons, add_comm ws.length 1]
    refine (natDegree_mul_le).trans (add_le_add ?_ ih)
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le w X).trans natDegree_X_le))

end AmplificationPoly

end Polynomial

namespace Matrix

/-! ### 2. Error Propagation, Spectral Mapping, and Global Convergence -/

section SRJErrorAndSpectrum

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Evaluating the amplification polynomial at matrix `B` produces `Matrix.srjIterMatrix B ω`. -/
theorem aeval_srjAmplificationPoly {R : Type*} [CommRing R] (B : Matrix I I R) (ω : List R) :
    Polynomial.aeval B (srjAmplificationPoly ω) = srjIterMatrix B ω := by
  induction ω with
  | nil => simp
  | cons w ws ih =>
    rw [srjAmplificationPoly_cons, map_mul, ih, srjIterMatrix_cons]
    simp [srjFactorMatrix_def, Algebra.algebraMap_eq_smul_one, sub_smul]

section FieldError

variable {K : Type*} [Field K]

/-- Residual update form of `Matrix.srjStep` when every diagonal entry of `A` is nonzero:
`A.srjStep ω b x = x + ω • (A.diagPart⁻¹ *ᵥ (b - A *ᵥ x))`. -/
theorem srjStep_eq_add_diagPart_inv_mulVec {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0)
    (ω : K) (b x : I → K) :
    A.srjStep ω b x = x + ω • (A.diagPart⁻¹ *ᵥ (b - A *ᵥ x)) := by
  have hsplit := isMatrixSplitting_jacobi hdiag
  have h1B : (1 : Matrix I I K) - A.jacobiMatrix = A.diagPart⁻¹ * A := by
    simpa [splittingIterMatrix_def, jacobiMatrix_def] using one_sub_splittingIterMatrix hsplit
  rw [srjStep_def, add_mulVec, sub_smul, one_smul, sub_mulVec, one_mulVec, smul_mulVec,
    smul_mulVec, mulVec_sub, mulVec_mulVec, ← h1B, sub_mulVec, one_mulVec, smul_sub]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every exact solution `A⁻¹ *ᵥ b` is a fixed point of `A.srjStep ω b`. -/
theorem srjStep_inv_mulVec {A : Matrix I I K} (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0)
    (ω : K) (b : I → K) :
    A.srjStep ω b (A⁻¹ *ᵥ b) = A⁻¹ *ᵥ b := by
  rw [srjStep_eq_add_diagPart_inv_mulVec hdiag, mulVec_mulVec,
    mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec, sub_self, mulVec_zero,
    smul_zero, add_zero]

/-- Every exact solution `A⁻¹ *ᵥ b` is a fixed point of any SRJ cycle `A.srjCycle ω b`. -/
theorem srjCycle_inv_mulVec {A : Matrix I I K} (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0)
    (ω : List K) (b : I → K) :
    A.srjCycle ω b (A⁻¹ *ᵥ b) = A⁻¹ *ᵥ b := by
  induction ω with
  | nil => simp
  | cons w ws ih => rw [srjCycle_cons, srjStep_inv_mulVec hA hdiag, ih]

/-- Single-step error recurrence for `Matrix.srjStep`:
`A.srjStep ω b x - A⁻¹ *ᵥ b = srjFactorMatrix A.jacobiMatrix ω *ᵥ (x - A⁻¹ *ᵥ b)`. -/
theorem srjStep_sub_inv_mulVec {A : Matrix I I K} (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0)
    (ω : K) (b x : I → K) :
    A.srjStep ω b x - A⁻¹ *ᵥ b = srjFactorMatrix A.jacobiMatrix ω *ᵥ (x - A⁻¹ *ᵥ b) := by
  have h1 := srjStep_def A ω b x
  have h2 := (srjStep_inv_mulVec hA hdiag ω b).symm.trans (srjStep_def A ω b (A⁻¹ *ᵥ b))
  calc
    A.srjStep ω b x - A⁻¹ *ᵥ b
      = (((1 - ω) • (1 : Matrix I I K) + ω • A.jacobiMatrix) *ᵥ x + ω • (A.diagPart⁻¹ *ᵥ b)) -
          (((1 - ω) • (1 : Matrix I I K) + ω • A.jacobiMatrix) *ᵥ (A⁻¹ *ᵥ b) +
            ω • (A.diagPart⁻¹ *ᵥ b)) := by
          rw [← h1, ← h2]
    _ = srjFactorMatrix A.jacobiMatrix ω *ᵥ (x - A⁻¹ *ᵥ b) := by
          rw [add_sub_add_right_eq_sub, ← mulVec_sub, srjFactorMatrix_def]

/-- Single-cycle error recurrence for `Matrix.srjCycle`:
`A.srjCycle ω b x - A⁻¹ *ᵥ b = srjIterMatrix A.jacobiMatrix ω *ᵥ (x - A⁻¹ *ᵥ b)`. -/
theorem srjCycle_sub_inv_mulVec {A : Matrix I I K} (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0)
    (ω : List K) (b x : I → K) :
    A.srjCycle ω b x - A⁻¹ *ᵥ b = srjIterMatrix A.jacobiMatrix ω *ᵥ (x - A⁻¹ *ᵥ b) := by
  induction ω generalizing x with
  | nil => simp
  | cons w ws ih =>
    rw [srjCycle_cons, ih (A.srjStep w b x), srjStep_sub_inv_mulVec hA hdiag, mulVec_mulVec,
      srjIterMatrix_cons, (srjIterMatrix_commute_factor A.jacobiMatrix ws w).eq]

/-- **Multi-cycle SRJ error propagation identity**:
`(A.srjCycle ω b)^[k] x₀ - A⁻¹ *ᵥ b = (srjIterMatrix A.jacobiMatrix ω) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b)`. -/
theorem srjCycle_iterate_sub_inv_mulVec {A : Matrix I I K} (hA : IsUnit A)
    (hdiag : ∀ i : I, A i i ≠ 0) (ω : List K) (b x₀ : I → K) (k : ℕ) :
    (A.srjCycle ω b)^[k] x₀ - A⁻¹ *ᵥ b =
      (srjIterMatrix A.jacobiMatrix ω) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec, ← ih,
      srjCycle_sub_inv_mulVec hA hdiag]

/-- Bridge to `Matrix.richardsonSmootherIter`: starting from `x₀ = 0`, one SRJ cycle with
schedule `List.ofFn ω` coincides with `ν` non-stationary Jacobi-preconditioned Richardson steps. -/
theorem srjCycle_ofFn_zero_eq_richardsonSmootherIter {A : Matrix I I K}
    (hdiag : ∀ i : I, A i i ≠ 0) {ν : ℕ} (ω : Fin ν → K) (b : I → K) :
    A.srjCycle (List.ofFn ω) b 0 =
      A.richardsonSmootherIter A.diagPart (fun k ↦ if hk : k < ν then ω ⟨k, hk⟩ else 0) b ν := by
  have haux : ∀ (m : ℕ) (hm : m ≤ ν),
      A.srjCycle (List.ofFn (fun i : Fin m ↦ ω ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) b 0 =
        A.richardsonSmootherIter A.diagPart (fun k ↦ if hk : k < ν then ω ⟨k, hk⟩ else 0) b m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < ν := hm
      have hm' : m ≤ ν := Nat.le_of_succ_le hm
      rw [srjCycle_def, List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← srjCycle_def]
      have hpre : A.srjCycle (List.ofFn (fun i : Fin m ↦
          ω ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩)) b 0 =
          A.richardsonSmootherIter A.diagPart
            (fun k ↦ if hk : k < ν then ω ⟨k, hk⟩ else 0) b m := ih hm'
      change A.srjStep (ω ⟨m, hm_lt⟩) b (A.srjCycle (List.ofFn (fun i : Fin m ↦
          ω ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩)) b 0) = _
      have hdite : (if hk : m < ν then ω ⟨m, hk⟩ else 0) = ω ⟨m, hm_lt⟩ := by simp [hm_lt]
      rw [hpre, richardsonSmootherIter_succ, hdite, srjStep_eq_add_diagPart_inv_mulVec hdiag]
  simpa using haux ν le_rfl

end FieldError

section ComplexAndRealConvergence

open scoped Matrix.Norms.L2Operator

private lemma nonempty_spectrum_complex [Nonempty I] (B : Matrix I I ℂ) :
    (spectrum ℂ B).Nonempty := by
  have hdeg : B.charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree (charpoly_monic _).ne_zero, charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits B.charpoly).exists_eval_eq_zero hdeg
  exact ⟨z, mem_spectrum_iff_isRoot_charpoly.mpr hz⟩

/-- **Exact spectral mapping for SRJ iteration matrices**: on any nonempty finite index set,
`spectrum ℂ (srjIterMatrix B ω) = (fun z ↦ (srjAmplificationPoly ω).eval z) '' spectrum ℂ B`. -/
theorem spectrum_srjIterMatrix [Nonempty I] (B : Matrix I I ℂ) (ω : List ℂ) :
    spectrum ℂ (srjIterMatrix B ω) =
      (fun z ↦ (srjAmplificationPoly ω).eval z) '' spectrum ℂ B := by
  rw [← aeval_srjAmplificationPoly]
  exact spectrum.map_polynomial_aeval_of_nonempty B (srjAmplificationPoly ω)
    (nonempty_spectrum_complex B)

/-- If `‖G_M(z)‖ < 1` at every eigenvalue `z ∈ spectrum ℂ B`, then
`spectralRadius ℂ (srjIterMatrix B ω) < 1`. -/
theorem spectralRadius_srjIterMatrix_lt_one_of_forall (B : Matrix I I ℂ) (ω : List ℂ)
    (hbound : ∀ z ∈ spectrum ℂ B, ‖(srjAmplificationPoly ω).eval z‖ < 1) :
    spectralRadius ℂ (srjIterMatrix B ω) < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · obtain ⟨μ, hμ_mem, hμ_eq⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty
      (nonempty_spectrum_complex (srjIterMatrix B ω))
    rw [spectrum_srjIterMatrix] at hμ_mem
    rcases hμ_mem with ⟨z, hz, rfl⟩
    rw [← hμ_eq]
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr (hbound z hz)

/-- **Complex SRJ global convergence equivalence**: for invertible `A : Matrix I I ℂ` with
nonzero diagonal, `(A.srjCycle ω b)^[k] x₀ → A⁻¹ *ᵥ b` for all `b, x₀` iff
`spectralRadius ℂ (srjIterMatrix A.jacobiMatrix ω) < 1`. -/
theorem forall_tendsto_srjCycle_iterate_iff_spectralRadius_lt_one {A : Matrix I I ℂ}
    (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0) (ω : List ℂ) :
    (∀ b x₀ : I → ℂ,
        Tendsto (fun k : ℕ ↦ (A.srjCycle ω b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ (srjIterMatrix A.jacobiMatrix ω) < 1 := by
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  refine ⟨fun hconv v ↦ ?_, fun hpow b x₀ ↦ ?_⟩
  · have h0 := hconv 0 v
    simp only [mulVec_zero] at h0
    have herr := fun k ↦ srjCycle_iterate_sub_inv_mulVec hA hdiag ω 0 v k
    simp only [mulVec_zero, sub_zero] at herr
    simpa [herr] using h0
  · rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [srjCycle_iterate_sub_inv_mulVec hA hdiag ω b x₀]
    exact hpow (x₀ - A⁻¹ *ᵥ b)

private lemma map_ofReal_inv (M : Matrix I I ℝ) :
    (M.map Complex.ofReal)⁻¹ = M⁻¹.map Complex.ofReal := by
  have hmap_eq : ∀ X : Matrix I I ℝ, X.map Complex.ofReal = Complex.ofRealHom.mapMatrix X :=
    fun _ ↦ rfl
  by_cases hM : IsUnit M
  · have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
    refine Matrix.inv_eq_right_inv ?_
    rw [hmap_eq M, hmap_eq M⁻¹, ← map_mul, mul_nonsing_inv M hdet, map_one]
  · have hnot : ¬ IsUnit M.det := mt M.isUnit_iff_isUnit_det.mpr hM
    have hnotC : ¬ IsUnit (M.map Complex.ofReal).det := by
      rw [hmap_eq M, ← Complex.ofRealHom.map_det M]
      intro hC
      exact hnot (IsUnit.of_map Complex.ofRealHom M.det hC)
    rw [nonsing_inv_apply_not_isUnit _ hnotC, nonsing_inv_apply_not_isUnit _ hnot]
    ext i j; simp

private lemma map_ofReal_jacobiMatrix (A : Matrix I I ℝ) :
    (A.map Complex.ofReal).jacobiMatrix = A.jacobiMatrix.map Complex.ofReal := by
  have hdiag : (A.map Complex.ofReal).diagPart = A.diagPart.map Complex.ofReal := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hmap_eq : ∀ X : Matrix I I ℝ, X.map Complex.ofReal = Complex.ofRealHom.mapMatrix X :=
    fun _ ↦ rfl
  rw [jacobiMatrix_def, jacobiMatrix_def, hdiag, map_ofReal_inv]
  have hsub : A.diagPart.map Complex.ofReal - A.map Complex.ofReal =
      (A.diagPart - A).map Complex.ofReal := by ext i j; simp
  rw [hsub, hmap_eq A.diagPart⁻¹, hmap_eq (A.diagPart - A), ← map_mul, ← hmap_eq]

private lemma srjStep_map_ofReal (A : Matrix I I ℝ) (ω : ℝ) (b x : I → ℝ) (i : I) :
    ((A.map Complex.ofReal).srjStep (ω : ℂ) (Complex.ofReal ∘ b) (Complex.ofReal ∘ x)) i =
      (A.srjStep ω b x i : ℂ) := by
  have hdiag : (A.map Complex.ofReal).diagPart = A.diagPart.map Complex.ofReal := by
    ext j k; by_cases h : j = k <;> simp [h]
  simp only [srjStep_def, map_ofReal_jacobiMatrix, hdiag, map_ofReal_inv,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Function.comp_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma srjCycle_map_ofReal (A : Matrix I I ℝ) (ω : List ℝ) (b x : I → ℝ) :
    (A.map Complex.ofReal).srjCycle (ω.map Complex.ofReal) (Complex.ofReal ∘ b)
        (Complex.ofReal ∘ x) =
      Complex.ofReal ∘ A.srjCycle ω b x := by
  induction ω generalizing x with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, srjCycle_cons, srjCycle_cons]
    have hstep :
        (A.map Complex.ofReal).srjStep (w : ℂ) (Complex.ofReal ∘ b) (Complex.ofReal ∘ x) =
          Complex.ofReal ∘ A.srjStep w b x :=
      funext (srjStep_map_ofReal A w b x)
    rw [hstep, ih]

/-- **Real SRJ convergence from complex spectral inclusion**: if `A : Matrix I I ℝ` is invertible
with nonzero diagonal, `spectrum ℂ (A.jacobiMatrix.map Complex.ofReal) ⊆ E`, and
`‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖ < 1` for all `z ∈ E`, then for every
`b, x₀ : I → ℝ`, the real SRJ cycle iterates converge to `A⁻¹ *ᵥ b`. -/
theorem forall_tendsto_srjCycle_iterate_of_real_spectrum_subset {A : Matrix I I ℝ} (hA : IsUnit A)
    (hdiag : ∀ i : I, A i i ≠ 0) (ω : List ℝ) {E : Set ℂ}
    (hspec : spectrum ℂ (A.jacobiMatrix.map Complex.ofReal) ⊆ E)
    (hbound : ∀ z ∈ E, ‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖ < 1)
    (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.srjCycle ω b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  let AC : Matrix I I ℂ := A.map Complex.ofReal
  have hAC : IsUnit AC := by
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    have hdet : AC.det = (A.det : ℂ) := by
      change (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det
      exact (Complex.ofRealHom.map_det A).symm
    rw [hdet]
    exact Complex.ofRealHom.isUnit_map hA
  have hdiagC : ∀ i : I, AC i i ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hdiag i)
  have hspecC : ∀ z ∈ spectrum ℂ AC.jacobiMatrix,
      ‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖ < 1 := by
    intro z hz
    rw [map_ofReal_jacobiMatrix] at hz
    exact hbound z (hspec hz)
  have hrho : spectralRadius ℂ (srjIterMatrix AC.jacobiMatrix (ω.map Complex.ofReal)) < 1 :=
    spectralRadius_srjIterMatrix_lt_one_of_forall AC.jacobiMatrix (ω.map Complex.ofReal) hspecC
  have hconvC := (forall_tendsto_srjCycle_iterate_iff_spectralRadius_lt_one hAC hdiagC
    (ω.map Complex.ofReal)).mpr hrho (Complex.ofReal ∘ b) (Complex.ofReal ∘ x₀)
  have hiter : ∀ k : ℕ,
      (AC.srjCycle (ω.map Complex.ofReal) (Complex.ofReal ∘ b))^[k] (Complex.ofReal ∘ x₀) =
        Complex.ofReal ∘ ((A.srjCycle ω b)^[k] x₀) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        srjCycle_map_ofReal]
  have hsol : AC⁻¹ *ᵥ (Complex.ofReal ∘ b) = Complex.ofReal ∘ (A⁻¹ *ᵥ b) := by
    ext i
    simp [AC, map_ofReal_inv, mulVec, dotProduct]
  simp_rw [hiter, hsol] at hconvC
  rw [tendsto_pi_nhds] at hconvC ⊢
  intro i
  have hi : Tendsto (fun k : ℕ ↦ (Complex.ofReal (((A.srjCycle ω b)^[k] x₀) i)).re) atTop
      (nhds (Complex.ofReal ((A⁻¹ *ᵥ b) i)).re) :=
    (Complex.continuous_re.tendsto _).comp (hconvC i)
  simpa only [Complex.ofReal_re] using hi

end ComplexAndRealConvergence

end SRJErrorAndSpectrum

/-! ### 3. Concrete Non-Vacuity and Slope Witnesses -/

/-- Concrete `Fin 2` non-vacuity witness: on upper-triangular `A` with diagonal `2` and
superdiagonal `-1`, the 2-step SRJ cycle with weights `[3/2, 1/2]` has spectral radius `< 1`
and converges to `A⁻¹ *ᵥ b` for all `b, x₀`. -/
theorem srj_fin_two_convergence_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then 2 else if i = 0 ∧ j = 1 then -1 else 0
    let ω : List ℝ := [3 / 2, 1 / 2]
    IsUnit A ∧ (∀ i : Fin 2, A i i ≠ 0) ∧
      spectralRadius ℂ
        (srjIterMatrix (A.jacobiMatrix.map Complex.ofReal) (ω.map Complex.ofReal)) < 1 ∧
      ∀ b x₀ : Fin 2 → ℝ,
        Tendsto (fun k : ℕ ↦ (A.srjCycle ω b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then 2 else if i = 0 ∧ j = 1 then -1 else 0
  set ω : List ℝ := [3 / 2, 1 / 2]
  have hdiag : ∀ i : Fin 2, A i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [A]
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 4 := by rw [Matrix.det_fin_two]; norm_num [A]
    rw [hdet]; norm_num
  have hJ : A.jacobiMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0 := by
    have hDinv : A.diagPart⁻¹ = diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, diagPart_def, Matrix.mul_apply]
    rw [jacobiMatrix_def, hDinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, diagPart_def]
  have hspec : spectrum ℂ (A.jacobiMatrix.map Complex.ofReal) ⊆ {0} := by
    intro z hz
    rw [mem_spectrum_iff_isRoot_charpoly] at hz
    have hcp : (A.jacobiMatrix.map Complex.ofReal).charpoly = Polynomial.X ^ 2 := by
      rw [charpoly_of_isUpperTriangular _ (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all)]
      simp [Fin.prod_univ_two, hJ, sq]
    rw [hcp, Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X, sq_eq_zero_iff] at hz
    exact hz
  have hbound : ∀ z ∈ ({0} : Set ℂ),
      ‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖ < 1 := by
    rintro z rfl; simp [ω]; norm_num
  exact ⟨hA, hdiag,
    spectralRadius_srjIterMatrix_lt_one_of_forall _ _ fun z hz ↦ hbound z (hspec hz),
    fun b x₀ ↦
      forall_tendsto_srjCycle_iterate_of_real_spectrum_subset hA hdiag ω hspec hbound b x₀⟩

end Matrix

namespace Polynomial

/-- Concrete slope comparison witness: `[2 / 3]` has slope `2 / 3 < 1` at `λ = 1`, whereas the
two-stage over/under-relaxed schedule `[9 / 5, 3 / 5]` satisfies `G(1) = 1` with slope `12 / 5 > 2`
strictly exceeding two unrelaxed Jacobi steps (`(X ^ 2)'(1) = 2`). -/
theorem srj_slope_two_witness :
    (Polynomial.derivative (srjAmplificationPoly [(2 / 3 : ℝ)])).eval 1 = 2 / 3 ∧
      (Polynomial.derivative (srjAmplificationPoly (List.replicate 2 (1 : ℝ)))).eval 1 = 2 ∧
      2 < (Polynomial.derivative (srjAmplificationPoly [(9 / 5 : ℝ), 3 / 5])).eval 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [derivative_srjAmplificationPoly_eval_one]; norm_num
  · rw [derivative_srjAmplificationPoly_eval_one]; norm_num

end Polynomial

end
