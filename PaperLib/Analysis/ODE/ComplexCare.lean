module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.SymplecticGroup

import PaperLib.Analysis.Matrix.OrderedSchur
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Complex Hamiltonian Matrices, Continuous Algebraic Riccati Equations, and Half-Line BVPs

Complex Hurwitz stability, Sylvester--Lyapunov injectivity, exponential decay and anti-Hurwitz
divergence, complex Hamiltonian matrices, ordered Schur invariant-subspace theory for the CARE,
explicit scalar example and sharpness counterexample, half-line forward--backward BVPs, and
Lyapunov inertia obstructions.

## Main declarations

* `Matrix.IsComplexHurwitz`, `Matrix.eq_zero_of_conjTranspose_mul_add_mul_eq_zero`,
  `Matrix.IsComplexHurwitz.exists_exp_decay`,
  `Matrix.IsComplexHurwitz.eq_zero_of_tendsto_exp_neg_conjTranspose`.
* `Matrix.IsComplexHamiltonian`, `Matrix.IsComplexCareSol`, `Matrix.IsStabilizingComplexCare`,
  `Matrix.careSimilarity`, `Matrix.exists_unitary_schur_complexHamiltonian`,
  `Matrix.isUnit_toBlocks₁₁_and_isStabilizingComplexCare_of_unitary`,
  `Matrix.existsUnique_isStabilizingComplexCare`.
* `Matrix.isStabilizingComplexCare_careWitness1_iff`,
  `Matrix.not_exists_isStabilizingComplexCare_careSharpness`,
  `Matrix.not_isUnit_toBlocks₁₁_careSharpness_of_unitary`.
* `ODE.IsForwardBackwardBVPSol`, `ODE.forall_exists_isForwardBackwardBVPSol_iff_isUnit`,
  `ODE.forall_exists_isForwardBackwardBVPSol_iff_isUnit_care`,
  `ODE.not_forall_exists_isForwardBackwardBVPSol_of_lyapunov_subspace`.

## References

* Piyush Grover, Mandy Huo, *Phase transition in a kinetic mean-field game model of inertial
  self-propelled agents*, arXiv:2407.18400 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial
open scoped ComplexOrder Matrix Topology

namespace Matrix
section ComplexHurwitz
variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
/-- A complex square matrix `M` is **complex Hurwitz** if every root `z` of its characteristic
polynomial satisfies `z.re < 0`. -/
def IsComplexHurwitz (M : Matrix ι ι ℂ) : Prop := ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0

/-- Definitional unfolding of `Matrix.IsComplexHurwitz`. -/
theorem isComplexHurwitz_def (M : Matrix ι ι ℂ) :
    IsComplexHurwitz M = (∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0) := by rfl
/-- Characterization of `Matrix.IsComplexHurwitz` in terms of roots of the characteristic
polynomial. -/
theorem isComplexHurwitz_iff {M : Matrix ι ι ℂ} :
    IsComplexHurwitz M ↔ ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0 := by rfl
private lemma eval_charpoly_eq_zero_iff_exists_mulVec (M : Matrix ι ι ℂ) (z : ℂ) :
    M.charpoly.eval z = 0 ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- **Eigenvector characterization of complex Hurwitz stability.** -/
theorem isComplexHurwitz_iff_forall_mulVec (M : Matrix ι ι ℂ) :
    IsComplexHurwitz M ↔ ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → M *ᵥ v = z • v → z.re < 0 :=
  ⟨fun hM z v hv hmv ↦ hM z ((eval_charpoly_eq_zero_iff_exists_mulVec M z).2 ⟨v, hv, hmv⟩),
   fun heig z hz ↦ let ⟨v, hv, hmv⟩ := (eval_charpoly_eq_zero_iff_exists_mulVec M z).1 hz
     heig z v hv hmv⟩
private lemma charpoly_conjTranspose_eq_map (M : Matrix ι ι ℂ) :
    Mᴴ.charpoly = M.charpoly.map (starRingEnd ℂ) := by
  have hcm : Mᴴ.charmatrix = ((Polynomial.mapRingHom (starRingEnd ℂ)).mapMatrix M.charmatrix)ᵀ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [charmatrix, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    · simp [charmatrix, hij, Polynomial.map_C, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [Matrix.charpoly, hcm, Matrix.det_transpose, ← RingHom.map_det, Matrix.charpoly]; rfl
/-- Conjugate-transpose invariance of complex Hurwitz stability. -/
theorem isComplexHurwitz_conjTranspose_iff (M : Matrix ι ι ℂ) :
    IsComplexHurwitz Mᴴ ↔ IsComplexHurwitz M := by
  have hev : ∀ z, Mᴴ.charpoly.eval z = star (M.charpoly.eval (star z)) := fun z ↦ by
    rw [charpoly_conjTranspose_eq_map]
    simpa using Polynomial.eval_map_apply (p := M.charpoly) (starRingEnd ℂ) (star z)
  exact ⟨fun h z hz ↦ by simpa using h (star z) (by rw [hev, star_star, hz, star_zero]),
    fun h z hz ↦ by simpa using h (star z) (star_eq_zero.1 (by rwa [← hev]))⟩
/-- If `M` is complex Hurwitz, then so is its conjugate transpose `Mᴴ`. -/
theorem IsComplexHurwitz.conjTranspose {M : Matrix ι ι ℂ} (hM : IsComplexHurwitz M) :
    IsComplexHurwitz Mᴴ := (isComplexHurwitz_conjTranspose_iff M).2 hM
/-- A diagonal complex matrix is complex Hurwitz iff every diagonal entry has negative real part. -/
theorem isComplexHurwitz_diagonal_iff (d : ι → ℂ) :
    IsComplexHurwitz (diagonal d) ↔ ∀ i, (d i).re < 0 := by
  simp only [isComplexHurwitz_iff, Matrix.charpoly_diagonal, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]
  exact ⟨fun h i ↦ h (d i) ⟨i, rfl⟩, fun h z ⟨i, hi⟩ ↦ hi ▸ h i⟩
/-- Complex Hurwitz stability is invariant under reindexing by an equivalence. -/
theorem isComplexHurwitz_reindex_iff [Fintype ι₁] [DecidableEq ι₁] (e : ι ≃ ι₁)
    (M : Matrix ι ι ℂ) : IsComplexHurwitz (reindex e e M) ↔ IsComplexHurwitz M := by
  simp only [isComplexHurwitz_iff, Matrix.charpoly_reindex]
/-- Complex Hurwitz stability is invariant under similarity by an invertible matrix. -/
theorem isComplexHurwitz_conj_iff_of_isUnit {M P : Matrix ι ι ℂ} (hP : IsUnit P) :
    IsComplexHurwitz (P * M * P⁻¹) ↔ IsComplexHurwitz M := by
  obtain ⟨u, rfl⟩ := hP
  have hchar : ((u : Matrix ι ι ℂ) * M * (u : Matrix ι ι ℂ)⁻¹).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit), Matrix.one_mul]
  simp only [isComplexHurwitz_iff, hchar]
/-- Similarity by an invertible matrix preserves complex Hurwitz stability. -/
theorem IsComplexHurwitz.conj_of_isUnit {M P : Matrix ι ι ℂ} (hM : IsComplexHurwitz M)
    (hP : IsUnit P) : IsComplexHurwitz (P * M * P⁻¹) :=
  (isComplexHurwitz_conj_iff_of_isUnit hP).2 hM
/-- Block upper-triangular criterion for complex Hurwitz stability. -/
theorem isComplexHurwitz_fromBlocks_zero₂₁_iff [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (D : Matrix ι₂ ι₂ ℂ) :
    IsComplexHurwitz (fromBlocks A B 0 D) ↔ IsComplexHurwitz A ∧ IsComplexHurwitz D := by
  simp only [isComplexHurwitz_iff, Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.eval_mul,
    mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hA, hD⟩ z hz ↦ hz.elim (hA z) (hD z)⟩
/-- Bridge between complex Hurwitz stability and real Hurwitz stability (`Matrix.IsHurwitzStable`).
-/
theorem isComplexHurwitz_map_algebraMap_iff (M : Matrix ι ι ℝ) :
    IsComplexHurwitz (M.map (algebraMap ℝ ℂ)) ↔ M.IsHurwitzStable := by
  simp only [isComplexHurwitz_iff, Matrix.isHurwitzStable_iff, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap]
end ComplexHurwitz

section SylvesterAndDecay
private lemma mul_aeval_eq_aeval_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₂ ℂ}
    {X : Matrix ι₁ ι₂ ℂ} (h : X * B = A * X) (p : ℂ[X]) : X * aeval B p = aeval A p * X := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    have hpow : X * B ^ n = A ^ n * X := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
    simp [Matrix.mul_smul, Matrix.smul_mul, hpow]
/-- **Sylvester--Lyapunov injectivity on complex Hurwitz matrices.** If `M₁` and `M₂` are complex
Hurwitz and `M₁ᴴ * X + X * M₂ = 0`, then `X = 0`. -/
theorem eq_zero_of_conjTranspose_mul_add_mul_eq_zero {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : Matrix ι₁ ι₁ ℂ} {M₂ : Matrix ι₂ ι₂ ℂ} {X : Matrix ι₁ ι₂ ℂ}
    (hM₁ : IsComplexHurwitz M₁) (hM₂ : IsComplexHurwitz M₂)
    (hX : M₁ᴴ * X + X * M₂ = 0) : X = 0 := by
  have haeval : aeval (-M₁ᴴ) M₂.charpoly * X = 0 := by
    rw [← mul_aeval_eq_aeval_mul (by rw [Matrix.neg_mul]; exact eq_neg_of_add_eq_zero_right hX),
      Matrix.aeval_self_charpoly, Matrix.mul_zero]
  have hprod : M₂.charpoly = (M₂.charpoly.roots.map fun z ↦ Polynomial.X - C z).prod := by
    have h := (IsAlgClosed.splits M₂.charpoly).eq_prod_roots
    rwa [M₂.charpoly_monic.leadingCoeff, map_one, one_mul] at h
  have hunit_of_roots : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re < 0) →
      IsUnit (aeval (-M₁ᴴ) (s.map fun z ↦ Polynomial.X - C z).prod) := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      refine IsUnit.mul ?_ (ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))
      simp only [map_sub, aeval_X, aeval_C]
      have hneg_ne : M₁ᴴ.charpoly.eval (-z) ≠ 0 := fun h0 ↦ by
        have hre := hM₁.conjTranspose (-z) h0
        rw [Complex.neg_re] at hre; linarith [hs z (Multiset.mem_cons_self z s)]
      have heq : -M₁ᴴ - (algebraMap ℂ (Matrix ι₁ ι₁ ℂ)) z = Matrix.scalar ι₁ (-z) - M₁ᴴ := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]; ring
        · simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, hij]
      rw [heq, Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.2 (by rwa [← Matrix.eval_charpoly])
  have hunit : IsUnit (aeval (-M₁ᴴ) M₂.charpoly) := by
    rw [hprod]
    exact hunit_of_roots _ fun z hz ↦ hM₂ z ((Polynomial.mem_roots M₂.charpoly_monic.ne_zero).1 hz)
  obtain ⟨u, hu⟩ := hunit; rw [← hu] at haeval
  simpa [← Matrix.mul_assoc] using congrArg (fun Y ↦ (u⁻¹ : (Matrix ι₁ ι₁ ℂ)ˣ).val * Y) haeval
/-- **Complex Lyapunov injectivity.** -/
theorem eq_zero_of_lyapunov_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M X : Matrix ι ι ℂ} (hM : IsComplexHurwitz M) (hX : Mᴴ * X + X * M = 0) : X = 0 :=
  eq_zero_of_conjTranspose_mul_add_mul_eq_zero hM hM hX
private noncomputable def mulVecEuclideanAlgHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  let e := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  { toFun := fun A ↦
      LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.toLinearMap)
    map_one' := by ext v i; simp [e]
    map_mul' := fun A B ↦ by ext v i; simp [e, Matrix.mulVec_mulVec]
    map_zero' := by ext v i; simp [e]
    map_add' := fun A B ↦ by ext v i; simp [e]
    commutes' := fun c ↦ by
      ext v i; simp [e, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal] }
/-- **Uniform exponential decay for complex Hurwitz matrices.** -/
theorem IsComplexHurwitz.exists_exp_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsComplexHurwitz M) : ∃ K > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℂ,
      ‖WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ v)‖ ≤
        K * Real.exp (-α * t) * ‖WithLp.toLp 2 v‖ := by
  let T := mulVecEuclideanAlgHom ι M
  have hchar : aeval T M.charpoly = 0 := by
    rw [show aeval T M.charpoly = mulVecEuclideanAlgHom ι (aeval M M.charpoly) from
      Polynomial.aeval_algHom_apply (mulVecEuclideanAlgHom ι) M M.charpoly,
      Matrix.aeval_self_charpoly, map_zero]
  obtain ⟨K, α, hK, hα, hbound⟩ := T.exists_norm_exp_smul_le_of_aeval_eq_zero' hchar hM
  refine ⟨K, hK, α, hα, fun t ht v ↦ ?_⟩
  have hexp : WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ v) =
      NormedSpace.exp ((t : ℂ) • T) (WithLp.toLp 2 v) := by
    have hmap : mulVecEuclideanAlgHom ι (NormedSpace.exp (t • M)) =
        NormedSpace.exp (mulVecEuclideanAlgHom ι (t • M)) := by
      open scoped Matrix.Norms.Operator in
      exact NormedSpace.map_exp (mulVecEuclideanAlgHom ι)
        (mulVecEuclideanAlgHom ι).toLinearMap.continuous_of_finiteDimensional (t • M)
    have happly : ∀ A : Matrix ι ι ℂ, mulVecEuclideanAlgHom ι A (WithLp.toLp 2 v) =
        WithLp.toLp 2 (A *ᵥ v) := fun A ↦ by ext i; simp [mulVecEuclideanAlgHom]
    rw [← happly, hmap, show t • M = (t : ℂ) • M from by ext i j; simp [Complex.real_smul],
      map_smul]
  rw [hexp]; exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))
/-- Every forward orbit `t ↦ exp (t • M) *ᵥ v` of a complex Hurwitz matrix `M` converges to `0`. -/
theorem IsComplexHurwitz.tendsto_exp_smul_mulVec_atTop_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsComplexHurwitz M) (v : ι → ℂ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • M) *ᵥ v) atTop (𝓝 0) := by
  obtain ⟨K, _, α, hα, hdecay⟩ := hM.exists_exp_decay
  have hlp : Tendsto (fun t : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ v)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖WithLp.toLp 2 v‖)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdecay t ht v) ?_
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖WithLp.toLp 2 v‖
  simpa [Function.comp_def] using
    (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℂ)).continuousAt.tendsto.comp hlp
/-- **Anti-Hurwitz divergence.** -/
theorem IsComplexHurwitz.eq_zero_of_tendsto_exp_neg_conjTranspose {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : IsComplexHurwitz M) {v : ι → ℂ}
    (hv : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • (-Mᴴ)) *ᵥ v) atTop (𝓝 0)) : v = 0 := by
  obtain ⟨K, _, α, hα, hdecay⟩ := hM.conjTranspose.exists_exp_decay
  have hnorm_le : ∀ t : ℝ, 0 ≤ t → ‖WithLp.toLp 2 v‖ ≤
      K * Real.exp (-α * t) * ‖WithLp.toLp 2 (NormedSpace.exp (t • (-Mᴴ)) *ᵥ v)‖ := fun t ht ↦ by
    have hmul : NormedSpace.exp (t • Mᴴ) * NormedSpace.exp (t • (-Mᴴ)) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]), ← smul_add,
        add_neg_cancel, smul_zero, NormedSpace.exp_zero]
    have hv_eq : v = NormedSpace.exp (t • Mᴴ) *ᵥ (NormedSpace.exp (t • (-Mᴴ)) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    conv_lhs => rw [hv_eq]
    exact hdecay t ht _
  have hrhs : Tendsto
      (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖WithLp.toLp 2 (NormedSpace.exp (t • (-Mᴴ)) *ᵥ v)‖)
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t)) atTop (𝓝 0) := by
      have h0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))
      simpa [mul_zero] using h0.const_mul K
    have hv_lp : Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (NormedSpace.exp (t • (-Mᴴ)) *ᵥ v)‖)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).continuousAt.tendsto.comp hv).norm
    simpa [mul_zero] using hexp.mul hv_lp
  exact congrArg WithLp.ofLp (norm_le_zero_iff.1 (ge_of_tendsto hrhs
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hnorm_le t ht)))
end SylvesterAndDecay

section ComplexHamiltonian
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- A complex `2m × 2m` block matrix `H` is **complex Hamiltonian** if `J * H + Hᴴ * J = 0`. -/
def IsComplexHamiltonian (H : Matrix (m ⊕ m) (m ⊕ m) ℂ) : Prop :=
  Matrix.J m ℂ * H + Hᴴ * Matrix.J m ℂ = 0
/-- Definitional unfolding of `Matrix.IsComplexHamiltonian`. -/
theorem isComplexHamiltonian_def (H : Matrix (m ⊕ m) (m ⊕ m) ℂ) :
    IsComplexHamiltonian H = (Matrix.J m ℂ * H + Hᴴ * Matrix.J m ℂ = 0) := by rfl
/-- Characterization of `Matrix.IsComplexHamiltonian` as `J * H + Hᴴ * J = 0`. -/
theorem isComplexHamiltonian_iff {H : Matrix (m ⊕ m) (m ⊕ m) ℂ} :
    IsComplexHamiltonian H ↔ Matrix.J m ℂ * H + Hᴴ * Matrix.J m ℂ = 0 := by rfl
/-- Block characterization of complex Hamiltonian matrices. -/
theorem isComplexHamiltonian_fromBlocks_iff (A B C D : Matrix m m ℂ) :
    IsComplexHamiltonian (fromBlocks A B C D) ↔ D = -Aᴴ ∧ B.IsHermitian ∧ C.IsHermitian := by
  rw [isComplexHamiltonian_iff, fromBlocks_conjTranspose, Matrix.J, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero, fromBlocks_inj]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, zero_add, add_zero]
  exact ⟨fun ⟨hC, hAD, _, hB⟩ ↦
      ⟨neg_add_eq_zero.1 hAD, (add_neg_eq_zero.1 hB).symm, (neg_add_eq_zero.1 hC).symm⟩,
    fun ⟨hD, hB, hC⟩ ↦ ⟨by rw [hC.eq, neg_add_cancel], by rw [hD]; simp,
      by rw [hD, conjTranspose_neg, conjTranspose_conjTranspose, add_neg_cancel],
      by rw [hB.eq, add_neg_cancel]⟩⟩
private lemma charpoly_eq_neg_conjTranspose_charpoly {H : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hH : IsComplexHamiltonian H) : H.charpoly = (-Hᴴ).charpoly := by
  have h1 : Matrix.J m ℂ * H = -(Hᴴ * Matrix.J m ℂ) := eq_neg_of_add_eq_zero_left hH
  have hJinv : (Matrix.J m ℂ)⁻¹ * Matrix.J m ℂ = 1 := by
    rw [Matrix.J_inv, Matrix.neg_mul, Matrix.J_squared, neg_neg]
  have hJmul : Matrix.J m ℂ * (Matrix.J m ℂ)⁻¹ = 1 := by
    rw [Matrix.J_inv, Matrix.mul_neg, Matrix.J_squared, neg_neg]
  have hconj : H = (Matrix.J m ℂ)⁻¹ * (-Hᴴ) * Matrix.J m ℂ := by
    calc H = ((Matrix.J m ℂ)⁻¹ * Matrix.J m ℂ) * H := by rw [hJinv, Matrix.one_mul]
      _ = (Matrix.J m ℂ)⁻¹ * (-Hᴴ) * Matrix.J m ℂ := by
            rw [Matrix.mul_assoc, h1, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc]
  conv_lhs => rw [hconj]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hJmul, Matrix.one_mul]
/-- Conjugate-negation symmetry of the characteristic polynomial of a complex Hamiltonian matrix. -/
theorem IsComplexHamiltonian.eval_charpoly_neg_star {H : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hH : IsComplexHamiltonian H) (z : ℂ) :
    H.charpoly.eval z = star (H.charpoly.eval (-star z)) := by
  have hmat : Matrix.scalar (m ⊕ m) z + Hᴴ =
      ((-1 : ℂ) • (Matrix.scalar (m ⊕ m) (-star z) - H))ᴴ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply, add_comm]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  calc H.charpoly.eval z
      = (-Hᴴ).charpoly.eval z :=
          congrArg (Polynomial.eval z) (charpoly_eq_neg_conjTranspose_charpoly hH)
    _ = (Matrix.scalar (m ⊕ m) z + Hᴴ).det := by rw [Matrix.eval_charpoly, sub_neg_eq_add]
    _ = star (H.charpoly.eval (-star z)) := by
          rw [hmat, Matrix.det_conjTranspose, Matrix.det_smul, Fintype.card_sum,
            Even.neg_one_pow (Even.add_self _), one_mul, ← Matrix.eval_charpoly]
/-- Eigenvalue symmetry for complex Hamiltonian matrices. -/
theorem IsComplexHamiltonian.eval_charpoly_neg_star_iff {H : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hH : IsComplexHamiltonian H) (z : ℂ) :
    H.charpoly.eval (-star z) = 0 ↔ H.charpoly.eval z = 0 := by
  rw [hH.eval_charpoly_neg_star z, star_eq_zero]
/-- The determinant of every complex Hamiltonian matrix is real (`(H.det).im = 0`). -/
theorem IsComplexHamiltonian.det_im_eq_zero {H : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hH : IsComplexHamiltonian H) : H.det.im = 0 := by
  have h0 := hH.eval_charpoly_neg_star 0
  have heval0 : H.charpoly.eval 0 = H.det := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, Fintype.card_sum,
      Even.neg_one_pow (Even.add_self _), one_mul]
  rw [star_zero, neg_zero, heval0] at h0
  have him := congrArg Complex.im h0; simp only [Complex.star_def, Complex.conj_im] at him; linarith
/-- Root-multiset symmetry for complex Hamiltonian matrices under `z ↦ -star z`. -/
theorem IsComplexHamiltonian.roots_map_neg_star {H : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hH : IsComplexHamiltonian H) : H.charpoly.roots.map (fun z ↦ -star z) = H.charpoly.roots := by
  have heven : Even (Fintype.card (m ⊕ m)) := by rw [Fintype.card_sum]; exact Even.add_self _
  have hdeg : Even Hᴴ.charpoly.natDegree := by rwa [Matrix.charpoly_natDegree_eq_dim]
  have hneg : (-Hᴴ).charpoly = Hᴴ.charpoly.comp (-Polynomial.X) := by
    let f : ℂ[X] →+* ℂ[X] := Polynomial.compRingHom (-Polynomial.X)
    have hcm : (-Hᴴ).charmatrix = (-1 : ℂ[X]) • f.mapMatrix Hᴴ.charmatrix := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [f, charmatrix, sub_eq_add_neg, add_comm]
      · simp [f, charmatrix, hij]
    rw [Matrix.charpoly, hcm, Matrix.det_smul, Even.neg_one_pow heven, one_mul, ← RingHom.map_det]
    rfl
  have hprod : ∀ (p : ℂ[X]), p.Monic → p = (p.roots.map fun z ↦ Polynomial.X - C z).prod :=
    fun p hp ↦ by
      have h := (IsAlgClosed.splits p).eq_prod_roots; rwa [hp.leadingCoeff, map_one, one_mul] at h
  have hcomp_roots : (Hᴴ.charpoly.comp (-Polynomial.X)).roots = Hᴴ.charpoly.roots.map Neg.neg := by
    have hs := IsAlgClosed.splits Hᴴ.charpoly
    have hcomp : Hᴴ.charpoly.comp (-Polynomial.X) =
        ((Hᴴ.charpoly.roots.map Neg.neg).map fun z ↦ Polynomial.X - C z).prod := by
      conv_lhs => rw [hprod _ Hᴴ.charpoly_monic]
      let f : ℂ[X] →+* ℂ[X] := Polynomial.compRingHom (-Polynomial.X)
      change f _ = _; rw [map_multiset_prod f, Multiset.map_map]
      have hfac : (Hᴴ.charpoly.roots.map (f ∘ fun z ↦ Polynomial.X - C z)) =
          Hᴴ.charpoly.roots.map (fun z ↦ (-1 : ℂ[X]) * (Polynomial.X - C (-z))) :=
        Multiset.map_congr rfl fun z _ ↦ by
          change (Polynomial.X - C z).comp (-Polynomial.X) = _
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]; ring
      rw [hfac, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        hs.natDegree_eq_card_roots.symm, Even.neg_one_pow hdeg, one_mul, Multiset.map_map]; rfl
    rw [hcomp, Polynomial.roots_multiset_prod_X_sub_C]
  have hstar_roots : (H.charpoly.map (starRingEnd ℂ)).roots = H.charpoly.roots.map star := by
    have hmap : H.charpoly.map (starRingEnd ℂ) =
        ((H.charpoly.roots.map star).map fun z ↦ Polynomial.X - C z).prod := by
      conv_lhs => rw [hprod _ H.charpoly_monic]
      let f : ℂ[X] →+* ℂ[X] := Polynomial.mapRingHom (starRingEnd ℂ)
      change f _ = _; rw [map_multiset_prod f, Multiset.map_map, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ ↦ by
        simp [f, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  have h1 := congrArg Polynomial.roots (charpoly_eq_neg_conjTranspose_charpoly hH)
  rw [hneg, hcomp_roots, charpoly_conjTranspose_eq_map, hstar_roots, Multiset.map_map] at h1
  exact h1.symm
end ComplexHamiltonian

section ComplexCARE
/-- Continuous algebraic Riccati equation `X * A - D * X + X * B * X - C = 0`. -/
def IsComplexCareSol {m : Type*} [Fintype m] (A B C D X : Matrix m m ℂ) : Prop :=
  X * A - D * X + X * B * X - C = 0
/-- Definitional unfolding of `Matrix.IsComplexCareSol`. -/
theorem isComplexCareSol_def {m : Type*} [Fintype m] (A B C D X : Matrix m m ℂ) :
    IsComplexCareSol A B C D X = (X * A - D * X + X * B * X - C = 0) := by rfl
/-- Characterization of `Matrix.IsComplexCareSol` by the Riccati equation. -/
theorem isComplexCareSol_iff {m : Type*} [Fintype m] {A B C D X : Matrix m m ℂ} :
    IsComplexCareSol A B C D X ↔ X * A - D * X + X * B * X - C = 0 := by rfl
/-- Stabilizing Hermitian CARE solution predicate. -/
def IsStabilizingComplexCare {m : Type*} [Fintype m] [DecidableEq m]
    (A B C D X : Matrix m m ℂ) : Prop :=
  X.IsHermitian ∧ IsComplexCareSol A B C D X ∧ IsComplexHurwitz (A + B * X)
/-- Definitional unfolding of `Matrix.IsStabilizingComplexCare`. -/
theorem isStabilizingComplexCare_def {m : Type*} [Fintype m] [DecidableEq m]
    (A B C D X : Matrix m m ℂ) : IsStabilizingComplexCare A B C D X =
      (X.IsHermitian ∧ IsComplexCareSol A B C D X ∧ IsComplexHurwitz (A + B * X)) := by rfl
/-- Characterization of `Matrix.IsStabilizingComplexCare` as a Hermitian Hurwitz-stabilizing
solution. -/
theorem isStabilizingComplexCare_iff {m : Type*} [Fintype m] [DecidableEq m]
    {A B C D X : Matrix m m ℂ} : IsStabilizingComplexCare A B C D X ↔
      X.IsHermitian ∧ IsComplexCareSol A B C D X ∧ IsComplexHurwitz (A + B * X) := by rfl
/-- The lower-triangular block shear similarity matrix `fromBlocks 1 0 X 1`. -/
def careSimilarity {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) :
    Matrix (m ⊕ m) (m ⊕ m) ℂ := fromBlocks 1 0 X 1
/-- Definitional unfolding of `Matrix.careSimilarity`. -/
theorem careSimilarity_def {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) :
    careSimilarity X = fromBlocks 1 0 X 1 := by rfl
@[simp, grind =] theorem careSimilarity_toBlocks₁₁ {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) :
    (careSimilarity X).toBlocks₁₁ = 1 := by rfl
@[simp, grind =] theorem careSimilarity_toBlocks₁₂ {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) :
    (careSimilarity X).toBlocks₁₂ = 0 := by rfl
@[simp, grind =] theorem careSimilarity_toBlocks₂₁ {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) :
    (careSimilarity X).toBlocks₂₁ = X := by rfl
@[simp, grind =] theorem careSimilarity_toBlocks₂₂ {m : Type*} [DecidableEq m] (X : Matrix m m ℂ) :
    (careSimilarity X).toBlocks₂₂ = 1 := by rfl
/-- `careSimilarity X * careSimilarity (-X) = 1`. -/
theorem careSimilarity_mul_neg {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    careSimilarity X * careSimilarity (-X) = 1 := by
  rw [careSimilarity_def, careSimilarity_def, fromBlocks_multiply, ← fromBlocks_one]; simp
/-- `careSimilarity (-X) * careSimilarity X = 1`. -/
theorem careSimilarity_neg_mul {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    careSimilarity (-X) * careSimilarity X = 1 := by simpa using careSimilarity_mul_neg (-X)
/-- Every Riccati shear matrix `careSimilarity X` is invertible. -/
theorem isUnit_careSimilarity {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    IsUnit (careSimilarity X) :=
  isUnit_iff_exists.2 ⟨careSimilarity (-X), careSimilarity_mul_neg X, careSimilarity_neg_mul X⟩
/-- Block upper-triangularization of `fromBlocks A B C D` by `careSimilarity X`. -/
theorem careSimilarity_conj_fromBlocks {m : Type*} [Fintype m] [DecidableEq m]
    {A B C D X : Matrix m m ℂ} (hX : IsComplexCareSol A B C D X) :
    careSimilarity (-X) * fromBlocks A B C D * careSimilarity X =
      fromBlocks (A + B * X) B 0 (D - X * B) := by
  rw [careSimilarity_def, careSimilarity_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.neg_mul,
    add_zero, zero_add]
  congr 1
  · have h0 : X * A - D * X + X * B * X - C = 0 := hX
    rw [Matrix.add_mul, Matrix.neg_mul]
    calc -(X * A) + C + (-(X * B * X) + D * X) = -(X * A - D * X + X * B * X - C) := by abel
      _ = 0 := by rw [h0, neg_zero]
  · abel
/-- Block upper-triangularization of `fromBlocks A B C (-Aᴴ)` by `careSimilarity X`. -/
theorem careSimilarity_conj_hamiltonian {m : Type*} [Fintype m] [DecidableEq m]
    {A B C X : Matrix m m ℂ} (hB : B.IsHermitian) (hXherm : X.IsHermitian)
    (hX : IsComplexCareSol A B C (-Aᴴ) X) :
    careSimilarity (-X) * fromBlocks A B C (-Aᴴ) * careSimilarity X =
      fromBlocks (A + B * X) B 0 (-(A + B * X)ᴴ) := by
  rw [careSimilarity_conj_fromBlocks hX]; congr 1
  rw [conjTranspose_add, conjTranspose_mul, hB.eq, hXherm.eq]; abel

/-- **Ordered Schur block triangularization for complex Hamiltonian matrices.** -/
theorem exists_unitary_schur_complexHamiltonian {m : ℕ}
    {A B C : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian)
    (himag : ∀ ω : ℝ, (fromBlocks A B C (-Aᴴ)).charpoly.eval (Complex.I * ω) ≠ 0) :
    ∃ V ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ, ∃ H₁₁ H₁₂ H₂₂ : Matrix (Fin m) (Fin m) ℂ,
      Vᴴ * fromBlocks A B C (-Aᴴ) * V = fromBlocks H₁₁ H₁₂ 0 H₂₂ ∧
      H₁₁.IsUpperTriangular ∧ IsComplexHurwitz H₁₁ ∧ IsComplexHurwitz (-H₂₂ᴴ) := by
  classical let H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := fromBlocks A B C (-Aᴴ)
  have hH : IsComplexHamiltonian H :=
    (isComplexHamiltonian_fromBlocks_iff A B C (-Aᴴ)).2 ⟨rfl, hB, hC⟩
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let H' := reindex e e H; have hH'_char : H'.charpoly = H.charpoly := Matrix.charpoly_reindex e H
  let m₁ := H'.charpoly.roots.filter (fun z : ℂ ↦ z.re < 0)
  let m₂ := H'.charpoly.roots.filter (fun z : ℂ ↦ ¬ z.re < 0)
  have hm₁_card : m₁.card = m := by
    have htot : H.charpoly.roots.card = m + m := by
      rw [(IsAlgClosed.splits H.charpoly).natDegree_eq_card_roots.symm,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]
    have hne0 : ∀ z ∈ H.charpoly.roots, z.re ≠ 0 := fun z hz hre ↦ himag z.im
      ((by apply Complex.ext <;> simp [hre] : z = Complex.I * (z.im : ℂ)) ▸
        (Polynomial.mem_roots H.charpoly_monic.ne_zero).1 hz)
    have hdisj : H.charpoly.roots.filter (fun z : ℂ ↦ ¬ z.re < 0) =
        H.charpoly.roots.filter (fun z : ℂ ↦ 0 < z.re) := Multiset.filter_congr fun z hz ↦
      ⟨fun h ↦ lt_of_le_of_ne (not_lt.1 h) (Ne.symm (hne0 z hz)), fun h ↦ not_lt.2 (le_of_lt h)⟩
    have hsym : (H.charpoly.roots.filter (fun z : ℂ ↦ 0 < z.re)).card =
        (H.charpoly.roots.filter (fun z : ℂ ↦ z.re < 0)).card := by
      have hmap := congrArg (fun s ↦ (s.filter (fun z : ℂ ↦ z.re < 0)).card) hH.roots_map_neg_star
      rw [Multiset.filter_map, Multiset.card_map] at hmap
      have hfeq : H.charpoly.roots.filter (fun z : ℂ ↦ (-star z).re < 0) =
          H.charpoly.roots.filter (fun z : ℂ ↦ 0 < z.re) := Multiset.filter_congr fun z _ ↦ by
        simp only [Complex.neg_re, Complex.star_def, Complex.conj_re, neg_lt_zero]
      exact (congrArg Multiset.card hfeq).symm.trans hmap
    have hsum := congrArg Multiset.card
      (Multiset.filter_add_not (fun z : ℂ ↦ z.re < 0) H.charpoly.roots)
    rw [Multiset.card_add, hdisj, hsym, htot] at hsum; simp only [m₁, hH'_char]; omega
  let L := m₁.toList ++ m₂.toList
  have hL : (L : Multiset ℂ) = H'.charpoly.roots := by
    simp only [L, ← Multiset.coe_add, Multiset.coe_toList]
    exact Multiset.filter_add_not (fun z : ℂ ↦ z.re < 0) H'.charpoly.roots
  obtain ⟨U, hU, htri, hdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex H' hL
  set T := star U * H' * U; have hlen : L.length = m + m :=
    Matrix.length_eq_of_coe_eq_roots_charpoly (IsAlgClosed.splits H'.charpoly) hL
  have hdiag_lt : ∀ i : Fin m, (T (e (Sum.inl i)) (e (Sum.inl i))).re < 0 := fun i ↦ by
    have hlt : (e (Sum.inl i)).val < m₁.toList.length := by
      simp [e, Multiset.length_toList, hm₁_card]
    rw [hdiag (e (Sum.inl i)), List.getElem_append_left hlt]
    exact (Multiset.mem_filter.1 (Multiset.mem_toList.1 (List.getElem_mem hlt))).2
  have hdiag_gt : ∀ j : Fin m, 0 < (T (e (Sum.inr j)) (e (Sum.inr j))).re := fun j ↦ by
    have hge : m₁.toList.length ≤ (e (Sum.inr j)).val := by
      simp [e, Multiset.length_toList, hm₁_card]
    have hlt_sub : (e (Sum.inr j)).val - m₁.toList.length < m₂.toList.length := by
      have hlen_app : L.length = m₁.toList.length + m₂.toList.length := List.length_append
      have hj : (e (Sum.inr j)).val < m + m := (e (Sum.inr j)).isLt; omega
    have hmem : T (e (Sum.inr j)) (e (Sum.inr j)) ∈ m₂ := by
      rw [hdiag (e (Sum.inr j)), List.getElem_append_right hge]
      exact Multiset.mem_toList.1 (List.getElem_mem hlt_sub)
    have hroot := (Polynomial.mem_roots H.charpoly_monic.ne_zero).1
      (hH'_char ▸ (Multiset.mem_filter.1 hmem).1)
    have hne : (T (e (Sum.inr j)) (e (Sum.inr j))).re ≠ 0 := fun hre ↦ by
      set z := T (e (Sum.inr j)) (e (Sum.inr j))
      exact himag z.im ((by apply Complex.ext <;> simp [hre] : z = Complex.I * (z.im : ℂ)) ▸ hroot)
    exact lt_of_le_of_ne (not_lt.1 (Multiset.mem_filter.1 hmem).2) (Ne.symm hne)
  let V := reindex e.symm e.symm U; let S := reindex e.symm e.symm T
  have hrmul : ∀ (f : Fin (m + m) ≃ Fin m ⊕ Fin m) (A B : Matrix (Fin (m + m)) (Fin (m + m)) ℂ),
      reindex f f A * reindex f f B = reindex f f (A * B) := fun f A B ↦ by
    simp only [reindex_apply]; exact submatrix_mul_equiv A B f.symm f.symm f.symm
  have hV_mem : V ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ := by
    rw [mem_unitaryGroup_iff'] at hU ⊢
    rw [star_eq_conjTranspose, conjTranspose_reindex, ← star_eq_conjTranspose, hrmul, hU,
      reindex_apply, Matrix.submatrix_one_equiv]
  have hVHV : Vᴴ * H * V = S := by
    have hH_eq : reindex e.symm e.symm H' = H := by ext i j; simp [H', reindex_apply]
    calc Vᴴ * H * V
        = reindex e.symm e.symm (star U) * reindex e.symm e.symm H' * reindex e.symm e.symm U := by
            rw [hH_eq]; simp [V, star_eq_conjTranspose]
      _ = S := by rw [hrmul, hrmul]
  have hS₂₁ : S.toBlocks₂₁ = 0 := by
    ext i j; have hlt : e (Sum.inl j) < e (Sum.inr i) := by
      rw [Fin.lt_def]; simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd]; omega
    exact htri (by simpa [S, reindex_apply] using hlt)
  have hS₁₁_tri : S.toBlocks₁₁.IsUpperTriangular := fun i j hji ↦ by
    have hlt : e (Sum.inl j) < e (Sum.inl i) := by
      rw [Fin.lt_def]; simp only [e, finSumFinEquiv_apply_left, Fin.val_castAdd]
      exact Fin.lt_def.1 hji
    exact htri (by simpa [S, reindex_apply] using hlt)
  have hS₂₂_tri : S.toBlocks₂₂.IsUpperTriangular := fun i j hji ↦ by
    have hlt : e (Sum.inr j) < e (Sum.inr i) := by
      rw [Fin.lt_def]; simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd]
      exact Nat.add_lt_add_left (Fin.lt_def.1 hji) m
    exact htri (by simpa [S, reindex_apply] using hlt)
  have hS₁₁_hurw : IsComplexHurwitz S.toBlocks₁₁ := fun z hz ↦ by
    rw [Matrix.charpoly_of_isUpperTriangular S.toBlocks₁₁ hS₁₁_tri, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hz
    rcases hz with ⟨i, _, hi⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi]; exact hdiag_lt i
  have hS₂₂_hurw : IsComplexHurwitz (-S.toBlocks₂₂ᴴ) := by
    have hneg_tri : (-S.toBlocks₂₂).IsUpperTriangular := fun i j hji ↦ by simp [hS₂₂_tri hji]
    have hneg_hurw : IsComplexHurwitz (-S.toBlocks₂₂) := fun z hz ↦ by
      rw [Matrix.charpoly_of_isUpperTriangular (-S.toBlocks₂₂) hneg_tri, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff] at hz
      rcases hz with ⟨i, _, hi⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
        Matrix.neg_apply] at hi
      rw [hi, Complex.neg_re, neg_lt_zero]; exact hdiag_gt i
    simpa [conjTranspose_neg] using hneg_hurw.conjTranspose
  refine ⟨V, hV_mem, S.toBlocks₁₁, S.toBlocks₁₂, S.toBlocks₂₂, ?_, hS₁₁_tri, hS₁₁_hurw, hS₂₂_hurw⟩
  rw [hVHV, ← hS₂₁, S.fromBlocks_toBlocks]

/-- **Unitary invariant-subspace CARE construction.** -/
theorem isUnit_toBlocks₁₁_and_isStabilizingComplexCare_of_unitary {m : Type*}
    [Fintype m] [DecidableEq m] {A B C H₁₁ H₁₂ H₂₂ : Matrix m m ℂ}
    {V : Matrix (m ⊕ m) (m ⊕ m) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hA : IsComplexHurwitz A) (hnegB : (-B).PosSemidef) (hV : V ∈ unitaryGroup (m ⊕ m) ℂ)
    (hVHV : Vᴴ * fromBlocks A B C (-Aᴴ) * V = fromBlocks H₁₁ H₁₂ 0 H₂₂)
    (hH₁₁ : IsComplexHurwitz H₁₁) :
    IsUnit V.toBlocks₁₁ ∧ IsStabilizingComplexCare A B C (-Aᴴ) (V.toBlocks₂₁ * V.toBlocks₁₁⁻¹) := by
  have hHV : fromBlocks A B C (-Aᴴ) * V = V * fromBlocks H₁₁ H₁₂ 0 H₂₂ := by
    have hVmul : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.1 hV)
    calc fromBlocks A B C (-Aᴴ) * V = (V * Vᴴ) * fromBlocks A B C (-Aᴴ) * V := by
          rw [hVmul, Matrix.one_mul]
      _ = V * (Vᴴ * fromBlocks A B C (-Aᴴ) * V) := by simp [Matrix.mul_assoc]
      _ = V * fromBlocks H₁₁ H₁₂ 0 H₂₂ := by rw [hVHV]
  set V₁₁ := V.toBlocks₁₁; set V₁₂ := V.toBlocks₁₂
  set V₂₁ := V.toBlocks₂₁; set V₂₂ := V.toBlocks₂₂
  have hHV_blocks : fromBlocks (A * V₁₁ + B * V₂₁) (A * V₁₂ + B * V₂₂)
      (C * V₁₁ + (-Aᴴ) * V₂₁) (C * V₁₂ + (-Aᴴ) * V₂₂) =
      fromBlocks (V₁₁ * H₁₁) (V₁₁ * H₁₂ + V₁₂ * H₂₂) (V₂₁ * H₁₁) (V₂₁ * H₁₂ + V₂₂ * H₂₂) := by
    have h := hHV; conv_lhs at h => rw [← V.fromBlocks_toBlocks]
    conv_rhs at h => rw [← V.fromBlocks_toBlocks]
    simpa only [fromBlocks_multiply, Matrix.mul_zero, add_zero] using h
  have hblock1 : A * V₁₁ + B * V₂₁ = V₁₁ * H₁₁ := (fromBlocks_inj.1 hHV_blocks).1
  have hblock2 : C * V₁₁ - Aᴴ * V₂₁ = V₂₁ * H₁₁ := by
    simpa [Matrix.neg_mul, sub_eq_add_neg] using (fromBlocks_inj.1 hHV_blocks).2.2.1
  have hlagr : V₁₁ᴴ * V₂₁ = V₂₁ᴴ * V₁₁ := by
    let Z : Matrix m m ℂ := V₁₁ᴴ * V₂₁ - V₂₁ᴴ * V₁₁
    have hlyap : H₁₁ᴴ * Z + Z * H₁₁ = 0 := by
      have h1 : V₁₁ᴴ * (V₂₁ * H₁₁) = V₁₁ᴴ * C * V₁₁ - V₁₁ᴴ * Aᴴ * V₂₁ := by
        rw [← hblock2, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      have h2 : (V₂₁ * H₁₁)ᴴ * V₁₁ = V₁₁ᴴ * C * V₁₁ - V₂₁ᴴ * A * V₁₁ := by
        rw [← hblock2, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hC.eq,
          conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      have h3 : V₂₁ᴴ * (V₁₁ * H₁₁) = V₂₁ᴴ * A * V₁₁ + V₂₁ᴴ * B * V₂₁ := by
        rw [← hblock1, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      have h4 : (V₁₁ * H₁₁)ᴴ * V₂₁ = V₁₁ᴴ * Aᴴ * V₂₁ + V₂₁ᴴ * B * V₂₁ := by
        rw [← hblock1, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hB.eq,
          Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      have hZ1 : H₁₁ᴴ * Z = (V₁₁ * H₁₁)ᴴ * V₂₁ - (V₂₁ * H₁₁)ᴴ * V₁₁ := by
        simp only [Z, Matrix.mul_sub, conjTranspose_mul, Matrix.mul_assoc]
      have hZ2 : Z * H₁₁ = V₁₁ᴴ * (V₂₁ * H₁₁) - V₂₁ᴴ * (V₁₁ * H₁₁) := by
        simp only [Z, Matrix.sub_mul, Matrix.mul_assoc]
      rw [hZ1, hZ2, h1, h2, h3, h4]; abel
    exact sub_eq_zero.1 (eq_zero_of_lyapunov_eq_zero hH₁₁ hlyap)
  have hker_inv : ∀ u : m → ℂ, V₁₁ *ᵥ u = 0 → V₁₁ *ᵥ (H₁₁ *ᵥ u) = 0 := fun u hu ↦ by
    have hBV : B *ᵥ (V₂₁ *ᵥ u) = V₁₁ *ᵥ (H₁₁ *ᵥ u) := by
      have h := congrArg (fun M ↦ M *ᵥ u) hblock1
      rwa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, zero_add] at h
    have hBu_quad : star (V₂₁ *ᵥ u) ⬝ᵥ ((-B) *ᵥ (V₂₁ *ᵥ u)) = 0 := by
      calc star (V₂₁ *ᵥ u) ⬝ᵥ ((-B) *ᵥ (V₂₁ *ᵥ u))
          = -(star (V₂₁ *ᵥ u) ⬝ᵥ (B *ᵥ (V₂₁ *ᵥ u))) := by simp [Matrix.neg_mulVec, dotProduct_neg]
        _ = -(star u ⬝ᵥ ((V₂₁ᴴ * V₁₁) *ᵥ (H₁₁ *ᵥ u))) := by
              rw [hBV, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                ← Matrix.dotProduct_mulVec]
        _ = -(star u ⬝ᵥ ((V₁₁ᴴ * V₂₁) *ᵥ (H₁₁ *ᵥ u))) := by rw [hlagr]
        _ = -(star (V₁₁ *ᵥ u) ⬝ᵥ (V₂₁ *ᵥ (H₁₁ *ᵥ u))) := by
              rw [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hu, star_zero, zero_dotProduct, neg_zero]
    rw [← hBV, show B *ᵥ (V₂₁ *ᵥ u) = 0 from by
      have hneg := (hnegB.dotProduct_mulVec_zero_iff).1 hBu_quad
      rwa [Matrix.neg_mulVec, neg_eq_zero] at hneg]
  have hV₁₁_inj : Function.Injective V₁₁.mulVec := by
    let K : Submodule ℂ (m → ℂ) := LinearMap.ker V₁₁.mulVecLin
    have hK_bot : K = ⊥ := by
      by_contra hK_ne; have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hK_ne
      let fK : Module.End ℂ K := LinearMap.restrict H₁₁.mulVecLin fun u hu ↦ hker_inv u hu
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fK
      obtain ⟨⟨u, huK⟩, hu_eig⟩ := hμ.exists_hasEigenvector
      have hu0 : u ≠ 0 := fun h0 ↦ hu_eig.2 (Subtype.ext h0)
      have hH₁₁u : H₁₁ *ᵥ u = μ • u := congrArg Subtype.val hu_eig.apply_eq_smul
      have hμ_re : μ.re < 0 := (isComplexHurwitz_iff_forall_mulVec H₁₁).1 hH₁₁ μ u hu0 hH₁₁u
      have huV : V₁₁ *ᵥ u = 0 := huK
      have hV₂₁u_ne : V₂₁ *ᵥ u ≠ 0 := fun h0 ↦ by
        have hVu : V *ᵥ Sum.elim u 0 = 0 := by
          rw [← V.fromBlocks_toBlocks, fromBlocks_mulVec]
          change Sum.elim (V₁₁ *ᵥ u + V₁₂ *ᵥ 0) (V₂₁ *ᵥ u + V₂₂ *ᵥ 0) = 0
          rw [huV, h0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]; ext x; cases x <;> rfl
        have hVmul : Vᴴ * V = 1 := by
          simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.1 hV)
        have hsum0 : Sum.elim u (0 : m → ℂ) = 0 := by
          simpa [Matrix.mulVec_mulVec, hVmul] using congrArg (fun w ↦ Vᴴ *ᵥ w) hVu
        exact hu0 (funext fun i ↦ congrFun hsum0 (Sum.inl i))
      have hAu : Aᴴ *ᵥ (V₂₁ *ᵥ u) = (-μ) • (V₂₁ *ᵥ u) := by
        have h := congrArg (fun M ↦ M *ᵥ u) hblock2
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, huV, Matrix.mulVec_zero, zero_sub, hH₁₁u,
          Matrix.mulVec_smul] at h
        rw [neg_smul]; exact neg_injective (by simpa [neg_neg] using h)
      have hneg_re :=
        (isComplexHurwitz_iff_forall_mulVec Aᴴ).1 hA.conjTranspose (-μ) _ hV₂₁u_ne hAu
      rw [Complex.neg_re] at hneg_re; linarith
    intro x y hxy
    have hmem : x - y ∈ K := by change V₁₁ *ᵥ (x - y) = 0; rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [hK_bot, Submodule.mem_bot] at hmem; exact sub_eq_zero.1 hmem
  have hV₁₁_unit : IsUnit V₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact hu_ne (hV₁₁_inj (by simpa using hu0))
  have hV₁₁_det := (Matrix.isUnit_iff_isUnit_det _).1 hV₁₁_unit
  have hmul_inv := Matrix.mul_nonsing_inv V₁₁ hV₁₁_det
  have hinv_mul := Matrix.nonsing_inv_mul V₁₁ hV₁₁_det
  let X := V₂₁ * V₁₁⁻¹
  have hX_herm : X.IsHermitian := by
    rw [Matrix.IsHermitian]
    calc (V₂₁ * V₁₁⁻¹)ᴴ = (V₁₁⁻¹)ᴴ * V₂₁ᴴ * 1 := by rw [conjTranspose_mul, Matrix.mul_one]
      _ = (V₁₁⁻¹)ᴴ * (V₂₁ᴴ * V₁₁) * V₁₁⁻¹ := by rw [← hmul_inv]; simp only [Matrix.mul_assoc]
      _ = (V₁₁⁻¹)ᴴ * (V₁₁ᴴ * V₂₁) * V₁₁⁻¹ := by rw [hlagr]
      _ = (V₁₁ * V₁₁⁻¹)ᴴ * V₂₁ * V₁₁⁻¹ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = V₂₁ * V₁₁⁻¹ := by rw [hmul_inv, conjTranspose_one, Matrix.one_mul]
  have hcl : A + B * X = V₁₁ * H₁₁ * V₁₁⁻¹ := by
    calc A + B * (V₂₁ * V₁₁⁻¹) = (A * V₁₁ + B * V₂₁) * V₁₁⁻¹ := by
          rw [Matrix.add_mul, Matrix.mul_assoc, hmul_inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = V₁₁ * H₁₁ * V₁₁⁻¹ := by rw [hblock1]
  have hcare : IsComplexCareSol A B C (-Aᴴ) X := by
    rw [isComplexCareSol_iff]
    have h2 : C - Aᴴ * X = X * A + X * B * X := by
      calc C - Aᴴ * (V₂₁ * V₁₁⁻¹) = (C * V₁₁ - Aᴴ * V₂₁) * V₁₁⁻¹ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, hmul_inv, Matrix.mul_one, Matrix.mul_assoc]
        _ = V₂₁ * 1 * H₁₁ * V₁₁⁻¹ := by rw [hblock2, Matrix.mul_one]
        _ = (V₂₁ * V₁₁⁻¹) * (V₁₁ * H₁₁ * V₁₁⁻¹) := by rw [← hinv_mul]; simp only [Matrix.mul_assoc]
        _ = X * A + X * B * X := by rw [← hcl, Matrix.mul_add, ← Matrix.mul_assoc]
    calc X * A - (-Aᴴ) * X + X * B * X - C = (X * A + X * B * X) - (C - Aᴴ * X) := by
          rw [Matrix.neg_mul]; abel
      _ = 0 := by rw [h2, sub_self]
  exact ⟨hV₁₁_unit, hX_herm, hcare, hcl ▸ hH₁₁.conj_of_isUnit hV₁₁_unit⟩

/-- **Uniqueness of stabilizing Hermitian CARE solutions.** -/
theorem eq_of_isStabilizingComplexCare {m : Type*} [Fintype m] [DecidableEq m]
    {A B C X₁ X₂ : Matrix m m ℂ} (hB : B.IsHermitian)
    (hX₁ : IsStabilizingComplexCare A B C (-Aᴴ) X₁)
    (hX₂ : IsStabilizingComplexCare A B C (-Aᴴ) X₂) : X₁ = X₂ := by
  have hlyap : (A + B * X₁)ᴴ * (X₁ - X₂) + (X₁ - X₂) * (A + B * X₂) = 0 := by
    have h1 : X₁ * A + Aᴴ * X₁ + X₁ * B * X₁ - C = 0 := by
      simpa [isComplexCareSol_iff, Matrix.neg_mul, sub_neg_eq_add] using hX₁.2.1
    have h2 : X₂ * A + Aᴴ * X₂ + X₂ * B * X₂ - C = 0 := by
      simpa [isComplexCareSol_iff, Matrix.neg_mul, sub_neg_eq_add] using hX₂.2.1
    rw [conjTranspose_add, conjTranspose_mul, hB.eq, hX₁.1.eq]
    calc (Aᴴ + X₁ * B) * (X₁ - X₂) + (X₁ - X₂) * (A + B * X₂)
        = (X₁ * A + Aᴴ * X₁ + X₁ * B * X₁ - C) - (X₂ * A + Aᴴ * X₂ + X₂ * B * X₂ - C) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc]; abel
      _ = 0 := by rw [h1, h2, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_conjTranspose_mul_add_mul_eq_zero hX₁.2.2 hX₂.2.2 hlyap)

/-- **Existence and uniqueness of the stabilizing Hermitian CARE solution.** -/
theorem existsUnique_isStabilizingComplexCare {m : ℕ}
    {A B C : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hA : IsComplexHurwitz A) (hnegB : (-B).PosSemidef)
    (himag : ∀ ω : ℝ, (fromBlocks A B C (-Aᴴ)).charpoly.eval (Complex.I * ω) ≠ 0) :
    ∃! X : Matrix (Fin m) (Fin m) ℂ, IsStabilizingComplexCare A B C (-Aᴴ) X := by
  obtain ⟨V, hV, H₁₁, H₁₂, H₂₂, hVHV, _, hH₁₁, _⟩ :=
    exists_unitary_schur_complexHamiltonian hB hC himag
  obtain ⟨_, hX⟩ :=
    isUnit_toBlocks₁₁_and_isStabilizingComplexCare_of_unitary hB hC hA hnegB hV hVHV hH₁₁
  exact ⟨V.toBlocks₂₁ * V.toBlocks₁₁⁻¹, hX, fun Y hY ↦ eq_of_isStabilizingComplexCare hB hY hX⟩
end ComplexCARE

section Witnesses
/-- Scalar (`Fin 1`) active CARE witness state matrix `A = (-1)`. -/
def careWitness1A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(-1 : ℂ)]]
/-- Scalar (`Fin 1`) active CARE witness quadratic coefficient `B = (-1)`. -/
def careWitness1B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(-1 : ℂ)]]
/-- Scalar (`Fin 1`) active CARE witness constant term `C = (-3)`. -/
def careWitness1C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(-3 : ℂ)]]
/-- Unique stabilizing Hermitian CARE solution `X₊ = (1)` for the `Fin 1` active witness. -/
def careWitness1XPos : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
/-- Unstable Hermitian CARE solution `X₋ = (-3)` for the `Fin 1` active witness. -/
def careWitness1XNeg : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(-3 : ℂ)]]
private lemma isComplexHurwitz_fin1_iff (M : Matrix (Fin 1) (Fin 1) ℂ) :
    IsComplexHurwitz M ↔ (M 0 0).re < 0 := by
  have hdiag : M = diagonal (fun _ : Fin 1 ↦ M 0 0) := by ext i j; fin_cases i; fin_cases j; rfl
  conv_lhs => rw [hdiag]
  rw [isComplexHurwitz_diagonal_iff]
  exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

/-- `X₊ = (1)` is a stabilizing Hermitian CARE solution for `A = (-1), B = (-1), C = (-3)`. -/
theorem isStabilizingComplexCare_careWitness1XPos :
    IsStabilizingComplexCare careWitness1A careWitness1B careWitness1C (-careWitness1Aᴴ)
      careWitness1XPos := by
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp [careWitness1XPos], ?_, ?_⟩
  · rw [isComplexCareSol_iff]; ext i j; fin_cases i; fin_cases j
    simp [careWitness1A, careWitness1B, careWitness1C, careWitness1XPos, Matrix.mul_apply]; norm_num
  · rw [isComplexHurwitz_fin1_iff]; simp [careWitness1A, careWitness1B, careWitness1XPos]

/-- `X₋ = (-3)` is a non-stabilizing Hermitian CARE solution for the `Fin 1` active witness. -/
theorem isComplexCareSol_careWitness1XNeg :
    careWitness1XNeg.IsHermitian ∧
      IsComplexCareSol careWitness1A careWitness1B careWitness1C (-careWitness1Aᴴ)
        careWitness1XNeg ∧
      ¬ IsComplexHurwitz (careWitness1A + careWitness1B * careWitness1XNeg) := by
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp [careWitness1XNeg], ?_, ?_⟩
  · rw [isComplexCareSol_iff]; ext i j; fin_cases i; fin_cases j
    simp [careWitness1A, careWitness1B, careWitness1C, careWitness1XNeg, Matrix.mul_apply]; norm_num
  · rw [isComplexHurwitz_fin1_iff]; simp [careWitness1A, careWitness1B, careWitness1XNeg]

/-- `X₊ = (1)` is the unique stabilizing Hermitian CARE solution for the `Fin 1` active witness. -/
theorem isStabilizingComplexCare_careWitness1_iff (X : Matrix (Fin 1) (Fin 1) ℂ) :
    IsStabilizingComplexCare careWitness1A careWitness1B careWitness1C (-careWitness1Aᴴ) X ↔
      X = careWitness1XPos := by
  have hB : careWitness1B.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [careWitness1B]
  exact ⟨fun hX ↦ eq_of_isStabilizingComplexCare hB hX isStabilizingComplexCare_careWitness1XPos,
    fun h ↦ h ▸ isStabilizingComplexCare_careWitness1XPos⟩

/-- `2 × 2` sharpness counterexample state matrix `A = [[-3, 2], [2, -3]]`. -/
def careSharpnessA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-3 : ℂ), 2], ![2, -3]]
/-- `2 × 2` indefinite Hermitian matrix `B = diag(1, -1)` violating `(-B).PosSemidef`. -/
def careSharpnessB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, -1]]
/-- `2 × 2` Hermitian matrix `C = diag(-8, 8)` for the sharpness counterexample. -/
def careSharpnessC : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-8 : ℂ), 0], ![0, 8]]
/-- `4 × 4` complex Hamiltonian matrix showing `(-B).PosSemidef` cannot be dropped from CARE. -/
def careSharpnessH : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks careSharpnessA careSharpnessB careSharpnessC (-careSharpnessAᴴ)

/-- `careSharpnessH` is complex Hamiltonian. -/
theorem isComplexHamiltonian_careSharpnessH : IsComplexHamiltonian careSharpnessH := by
  rw [careSharpnessH, isComplexHamiltonian_fromBlocks_iff]
  exact ⟨rfl, by ext i j; fin_cases i <;> fin_cases j <;> simp [careSharpnessB],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [careSharpnessC]⟩

/-- `careSharpnessA` is complex Hurwitz (its eigenvalues are `-1` and `-5`). -/
theorem isComplexHurwitz_careSharpnessA : IsComplexHurwitz careSharpnessA := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![1, -1]]
  let Qinv : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • Q
  have hQmul : Q * Qinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQunit : IsUnit Q := isUnit_iff_exists.2 ⟨Qinv, hQmul, mul_eq_one_comm.1 hQmul⟩
  have hdiag : Q * diagonal ![(-1 : ℂ), -5] * Q⁻¹ = careSharpnessA := by
    rw [Matrix.inv_eq_right_inv hQmul]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [Q, Qinv, careSharpnessA] <;> norm_num
  rw [← hdiag]; refine IsComplexHurwitz.conj_of_isUnit ?_ hQunit
  rw [isComplexHurwitz_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- `-careSharpnessB` fails to be positive semidefinite (its `(0, 0)` entry is `-1 < 0`). -/
theorem not_posSemidef_neg_careSharpnessB : ¬ (-careSharpnessB).PosSemidef := fun h ↦ by
  have hre : (0 : ℝ) ≤ ((-careSharpnessB) 0 0).re :=
    (Complex.le_def.1 (h.diag_nonneg : (0 : ℂ) ≤ (-careSharpnessB) 0 0)).1
  simp [careSharpnessB] at hre; norm_num at hre
private def sharpnessV1 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, -1] ![4, 4]
private def sharpnessV2 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, -1] ![2, 2]
private lemma careSharpnessH_mulVec_eval (u₁ u₂ : Fin 2 → ℂ) (μ : ℂ)
    (h1 : careSharpnessA *ᵥ u₁ + careSharpnessB *ᵥ u₂ = μ • u₁)
    (h2 : careSharpnessC *ᵥ u₁ + (-careSharpnessA) *ᵥ u₂ = μ • u₂) :
    careSharpnessH *ᵥ Sum.elim u₁ u₂ = μ • Sum.elim u₁ u₂ := by
  have hAh : careSharpnessAᴴ = careSharpnessA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [careSharpnessA]
  rw [careSharpnessH, hAh, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, h1, h2]; ext x; cases x <;> rfl
private lemma careSharpnessH_mulVec_v1 : careSharpnessH *ᵥ sharpnessV1 = (-1 : ℂ) • sharpnessV1 :=
  careSharpnessH_mulVec_eval _ _ _
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessB] <;> norm_num)
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessC] <;> norm_num)
private lemma careSharpnessH_mulVec_v2 : careSharpnessH *ᵥ sharpnessV2 = (-3 : ℂ) • sharpnessV2 :=
  careSharpnessH_mulVec_eval _ _ _
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessB])
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessC] <;> norm_num)
private lemma careSharpnessH_charpoly_eq :
    careSharpnessH.charpoly = (diagonal (Sum.elim ![(-1 : ℂ), -3] ![3, 1])).charpoly := by
  let v3 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 1] ![4, -4]
  let v4 : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 1] ![2, -2]
  have hv3 : careSharpnessH *ᵥ v3 = (3 : ℂ) • v3 := careSharpnessH_mulVec_eval _ _ _
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessB] <;> norm_num)
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessC] <;> norm_num)
  have hv4 : careSharpnessH *ᵥ v4 = (1 : ℂ) • v4 := careSharpnessH_mulVec_eval _ _ _
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessB] <;> norm_num)
    (by ext i; fin_cases i <;> simp [careSharpnessA, careSharpnessC] <;> norm_num)
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.of fun i j ↦ match j with
    | Sum.inl 0 => sharpnessV1 i | Sum.inl 1 => sharpnessV2 i
    | Sum.inr 0 => v3 i | Sum.inr 1 => v4 i
  let Qinv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    fromBlocks (Matrix.of ![![(-(2⁻¹) : ℂ), 2⁻¹], ![1, -1]])
      (Matrix.of ![![(4⁻¹ : ℂ), 4⁻¹], ![-(4⁻¹), -(4⁻¹)]])
      (Matrix.of ![![(-(2⁻¹) : ℂ), -(2⁻¹)], ![1, 1]])
      (Matrix.of ![![(4⁻¹ : ℂ), -(4⁻¹)], ![-(4⁻¹), 4⁻¹]])
  have hQmul : Qinv * Q = 1 := by
    ext i j; cases i with
    | inl i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;>
          simp [Q, Qinv, sharpnessV1, sharpnessV2, Matrix.mul_apply, Fintype.sum_sum_type,
            Fin.sum_univ_two] <;> norm_num
      | inr j => fin_cases i <;> fin_cases j <;>
          simp [Q, Qinv, v3, v4, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    | inr i => cases j with
      | inl j => fin_cases i <;> fin_cases j <;>
          simp [Q, Qinv, sharpnessV1, sharpnessV2, Matrix.mul_apply, Fintype.sum_sum_type,
            Fin.sum_univ_two]
      | inr j => fin_cases i <;> fin_cases j <;>
          simp [Q, Qinv, v3, v4, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
          norm_num
  have hHQ : careSharpnessH * Q = Q * diagonal (Sum.elim ![(-1 : ℂ), -3] ![3, 1]) := by
    ext i j; rw [Matrix.mul_diagonal]; change (careSharpnessH *ᵥ fun k ↦ Q k j) i = _
    cases j with
    | inl j =>
      fin_cases j
      · simpa [Q, mul_comm] using congrFun careSharpnessH_mulVec_v1 i
      · simpa [Q, mul_comm] using congrFun careSharpnessH_mulVec_v2 i
    | inr j =>
      fin_cases j
      · simpa [Q, mul_comm] using congrFun hv3 i
      · simpa [Q, mul_comm] using congrFun hv4 i
  have hconj : Qinv * careSharpnessH * Q = diagonal (Sum.elim ![(-1 : ℂ), -3] ![3, 1]) := by
    rw [Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc, hQmul, Matrix.one_mul]
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hQmul,
    Matrix.one_mul]

/-- `careSharpnessH` has no purely imaginary eigenvalues (its spectrum is `{-1, -3, 1, 3}`). -/
theorem eval_charpoly_careSharpnessH_imag_ne_zero (ω : ℝ) :
    careSharpnessH.charpoly.eval (Complex.I * ω) ≠ 0 := by
  rw [careSharpnessH_charpoly_eq, Matrix.charpoly_diagonal, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun x _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  intro h; have hre := congrArg Complex.re h
  cases x with | inl i => fin_cases i <;> simp at hre | inr i => fin_cases i <;> simp at hre

/-- **Sharpness counterexample (no stabilizing CARE solution).** -/
theorem not_exists_isStabilizingComplexCare_careSharpness :
    ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
      IsStabilizingComplexCare careSharpnessA careSharpnessB careSharpnessC
        (-careSharpnessAᴴ) X := by
  rintro ⟨X, hXherm, hXcare, hXhurw⟩
  have hB : careSharpnessB.IsHermitian :=
    ((isComplexHamiltonian_fromBlocks_iff _ _ _ _).1 isComplexHamiltonian_careSharpnessH).2.1
  have htri := careSimilarity_conj_hamiltonian hB hXherm hXcare
  have hbot_eq : ∀ (μ : ℂ) (u₁ u₂ : Fin 2 → ℂ),
      μ.re < 0 → careSharpnessH *ᵥ Sum.elim u₁ u₂ = μ • Sum.elim u₁ u₂ → u₂ = X *ᵥ u₁ := by
    intro μ u₁ u₂ hμ hvec; let w := careSimilarity (-X) *ᵥ Sum.elim u₁ u₂
    have hmul : fromBlocks (careSharpnessA + careSharpnessB * X) careSharpnessB 0
        (-(careSharpnessA + careSharpnessB * X)ᴴ) *ᵥ w = μ • w := by
      calc _ = (careSimilarity (-X) * careSharpnessH * careSimilarity X) *ᵥ w := by
              rw [show careSharpnessH = fromBlocks careSharpnessA careSharpnessB careSharpnessC
                (-careSharpnessAᴴ) from rfl, htri]
        _ = careSimilarity (-X) *ᵥ (careSharpnessH *ᵥ Sum.elim u₁ u₂) := by
              dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, careSimilarity_mul_neg,
                Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = μ • w := by rw [hvec, Matrix.mulVec_smul]
    have hw_eq : w = Sum.elim u₁ (u₂ - X *ᵥ u₁) := by
      simp [w, careSimilarity, fromBlocks_mulVec, Matrix.neg_mulVec, sub_eq_add_neg, add_comm]
    rw [hw_eq, fromBlocks_mulVec] at hmul
    have hbot' : (careSharpnessA + careSharpnessB * X)ᴴ *ᵥ (u₂ - X *ᵥ u₁) =
        (-μ) • (u₂ - X *ᵥ u₁) := by
      have hbot : (-(careSharpnessA + careSharpnessB * X)ᴴ) *ᵥ (u₂ - X *ᵥ u₁) =
          μ • (u₂ - X *ᵥ u₁) := by ext i; simpa using congrFun hmul (Sum.inr i)
      rw [Matrix.neg_mulVec] at hbot; rw [neg_smul]
      exact neg_injective (by simpa [neg_neg] using hbot)
    by_contra hne; have hre := (isComplexHurwitz_iff_forall_mulVec _).1 hXhurw.conjTranspose (-μ) _
      (sub_ne_zero.2 hne) hbot'
    rw [Complex.neg_re] at hre; linarith
  have h1 := hbot_eq (-1) ![1, -1] ![4, 4] (by norm_num) careSharpnessH_mulVec_v1
  have h2 := hbot_eq (-3) ![1, -1] ![2, 2] (by norm_num) careSharpnessH_mulVec_v2
  have h42 : (![(4 : ℂ), 4] : Fin 2 → ℂ) 0 = (![(2 : ℂ), 2] : Fin 2 → ℂ) 0 :=
    congrFun (h1.trans h2.symm) 0
  norm_num at h42

/-- **Sharpness counterexample (singularity of `V₁₁` for every unitary Schur basis).** -/
theorem not_isUnit_toBlocks₁₁_careSharpness_of_unitary
    {V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} {H₁₁ H₁₂ H₂₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2 ⊕ Fin 2) ℂ)
    (hVHV : Vᴴ * careSharpnessH * V = fromBlocks H₁₁ H₁₂ 0 H₂₂)
    (hH₁₁ : IsComplexHurwitz H₁₁) : ¬ IsUnit V.toBlocks₁₁ := by
  have hVmul : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.1 hV)
  have hroots_eq : careSharpnessH.charpoly.roots = H₁₁.charpoly.roots + H₂₂.charpoly.roots := by
    have hchar : careSharpnessH.charpoly = H₁₁.charpoly * H₂₂.charpoly := by
      have h1 : (Vᴴ * careSharpnessH * V).charpoly = careSharpnessH.charpoly := by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVmul, Matrix.one_mul]
      rw [← h1, hVHV, Matrix.charpoly_fromBlocks_zero₂₁]
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero H₁₁.charpoly_monic.ne_zero H₂₂.charpoly_monic.ne_zero)]
  have hroots_diag : careSharpnessH.charpoly.roots = {(-1 : ℂ), -3, 3, 1} := by
    rw [careSharpnessH_charpoly_eq, Matrix.charpoly_diagonal]
    have hprod : (∏ i : Fin 2 ⊕ Fin 2, (Polynomial.X - C (Sum.elim ![(-1 : ℂ), -3] ![3, 1] i))) =
        (({(-1 : ℂ), -3, 3, 1} : Multiset ℂ).map fun z ↦ Polynomial.X - C z).prod := by
      rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]; simp [mul_assoc]
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have hH₁₁_card : H₁₁.charpoly.roots.card = 2 := by
    rw [(IsAlgClosed.splits H₁₁.charpoly).natDegree_eq_card_roots.symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hH₂₂_no_neg : ∀ z : ℂ, H₂₂.charpoly.eval z = 0 → 0 < z.re := fun z hz ↦ by
    have hmem2 := (Polynomial.mem_roots H₂₂.charpoly_monic.ne_zero).2 hz
    have hfilt := congrArg (fun s ↦ (s.filter (fun w : ℂ ↦ w.re < 0)).card) hroots_eq
    rw [Multiset.filter_add, Multiset.card_add] at hfilt
    have h1_filt : H₁₁.charpoly.roots.filter (fun w : ℂ ↦ w.re < 0) = H₁₁.charpoly.roots :=
      Multiset.filter_eq_self.2 fun w hw ↦
        hH₁₁ w ((Polynomial.mem_roots H₁₁.charpoly_monic.ne_zero).1 hw)
    have htot_filt : (careSharpnessH.charpoly.roots.filter (fun w : ℂ ↦ w.re < 0)).card = 2 := by
      rw [hroots_diag]; simp
    rw [h1_filt, hH₁₁_card, htot_filt] at hfilt
    have hnot_lt : ¬ z.re < 0 := fun hlt ↦ by
      have hpos : 0 < (H₂₂.charpoly.roots.filter (fun w : ℂ ↦ w.re < 0)).card :=
        Multiset.card_pos.2 fun h0 ↦
          Multiset.notMem_zero z (h0 ▸ Multiset.mem_filter.2 ⟨hmem2, hlt⟩)
      omega
    have hcases : z = -1 ∨ z = -3 ∨ z = 3 ∨ z = 1 := by
      simpa using (hroots_diag ▸ hroots_eq.symm ▸ Multiset.mem_add.2 (Or.inr hmem2) :
        z ∈ ({(-1 : ℂ), -3, 3, 1} : Multiset ℂ))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact absurd (by norm_num) hnot_lt
    · exact absurd (by norm_num) hnot_lt
    · norm_num
    · norm_num
  have hbot_zero : ∀ (v : Fin 2 ⊕ Fin 2 → ℂ) (μ : ℂ),
      μ.re < 0 → careSharpnessH *ᵥ v = μ • v → ∃ c : Fin 2 → ℂ, v = V *ᵥ Sum.elim c 0 := by
    intro v μ hμ hv; let u := Vᴴ *ᵥ v
    have hu : fromBlocks H₁₁ H₁₂ 0 H₂₂ *ᵥ u = μ • u := by
      calc fromBlocks H₁₁ H₁₂ 0 H₂₂ *ᵥ (Vᴴ *ᵥ v)
          = (Vᴴ * careSharpnessH * V) *ᵥ (Vᴴ *ᵥ v) := by rw [hVHV]
        _ = Vᴴ *ᵥ (careSharpnessH *ᵥ v) := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hVmul, Matrix.mul_one,
                ← Matrix.mulVec_mulVec]
        _ = μ • u := by rw [hv, Matrix.mulVec_smul]
    have hu_eq : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by ext x; cases x <;> rfl
    have hbot : H₂₂ *ᵥ (u ∘ Sum.inr) = μ • (u ∘ Sum.inr) := by
      have hu' := hu; rw [hu_eq, fromBlocks_mulVec] at hu'
      ext i; simpa using congrFun hu' (Sum.inr i)
    have hbot0 : u ∘ Sum.inr = 0 := by
      by_contra hne; linarith [hH₂₂_no_neg μ
        ((eval_charpoly_eq_zero_iff_exists_mulVec H₂₂ μ).2 ⟨u ∘ Sum.inr, hne, hbot⟩)]
    refine ⟨u ∘ Sum.inl, ?_⟩
    calc v = V *ᵥ u := by simp only [u, Matrix.mulVec_mulVec, hVmul, Matrix.one_mulVec]
      _ = V *ᵥ Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := congrArg (V *ᵥ ·) hu_eq
      _ = V *ᵥ Sum.elim (u ∘ Sum.inl) 0 := by rw [hbot0]
  obtain ⟨c₁, hc₁⟩ := hbot_zero sharpnessV1 (-1) (by norm_num) careSharpnessH_mulVec_v1
  obtain ⟨c₂, hc₂⟩ := hbot_zero sharpnessV2 (-3) (by norm_num) careSharpnessH_mulVec_v2
  have hdiff : sharpnessV1 - sharpnessV2 = V *ᵥ Sum.elim (c₁ - c₂) 0 := by
    rw [hc₁, hc₂, ← Matrix.mulVec_sub]; congr 1; ext x; cases x <;> simp
  have htop0 : V.toBlocks₁₁ *ᵥ (c₁ - c₂) = 0 := by
    ext i; have h1 := congrFun hdiff (Sum.inl i)
    have h2 : (V *ᵥ Sum.elim (c₁ - c₂) 0) (Sum.inl i) = (V.toBlocks₁₁ *ᵥ (c₁ - c₂)) i := by
      conv_lhs => rw [← V.fromBlocks_toBlocks, fromBlocks_mulVec]; simp
    rw [h2] at h1; fin_cases i <;> exact h1.symm.trans (by simp [sharpnessV1, sharpnessV2])
  have hc_ne : c₁ - c₂ ≠ 0 := fun h0 ↦ by
    rw [h0] at hdiff
    have h20 : (sharpnessV1 - sharpnessV2) (Sum.inr 0) = 0 := by
      rw [hdiff, show Sum.elim (0 : Fin 2 → ℂ) (0 : Fin 2 → ℂ) = 0 from by ext x; cases x <;> rfl,
        Matrix.mulVec_zero]; rfl
    simp [sharpnessV1, sharpnessV2] at h20; norm_num at h20
  exact fun hunit ↦ hc_ne (Matrix.eq_zero_of_mulVec_eq_zero
    (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hunit)) htop0)
end Witnesses
end Matrix

namespace ODE
section ForwardBackwardBVP
/-- Half-line forward--backward boundary value problem solution predicate. -/
def IsForwardBackwardBVPSol {m : Type*} [Fintype m]
    (N : Matrix (m ⊕ m) (m ⊕ m) ℂ) (y₁₀ : m → ℂ) (y₁ y₂ : ℝ → m → ℂ) : Prop :=
  y₁ 0 = y₁₀ ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ Sum.elim (y₁ s) (y₂ s)) (N *ᵥ Sum.elim (y₁ t) (y₂ t)) t) ∧
    Tendsto y₂ atTop (𝓝 0) ∧ Tendsto y₁ atTop (𝓝 0)

/-- Definitional unfolding of `ODE.IsForwardBackwardBVPSol`. -/
theorem isForwardBackwardBVPSol_def {m : Type*} [Fintype m]
    (N : Matrix (m ⊕ m) (m ⊕ m) ℂ) (y₁₀ : m → ℂ) (y₁ y₂ : ℝ → m → ℂ) :
    IsForwardBackwardBVPSol N y₁₀ y₁ y₂ =
      (y₁ 0 = y₁₀ ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun s ↦ Sum.elim (y₁ s) (y₂ s)) (N *ᵥ Sum.elim (y₁ t) (y₂ t)) t) ∧
        Tendsto y₂ atTop (𝓝 0) ∧ Tendsto y₁ atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem isForwardBackwardBVPSol_iff {m : Type*} [Fintype m]
    {N : Matrix (m ⊕ m) (m ⊕ m) ℂ} {y₁₀ : m → ℂ} {y₁ y₂ : ℝ → m → ℂ} :
    IsForwardBackwardBVPSol N y₁₀ y₁ y₂ ↔
      y₁ 0 = y₁₀ ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun s ↦ Sum.elim (y₁ s) (y₂ s)) (N *ᵥ Sum.elim (y₁ t) (y₂ t)) t) ∧
        Tendsto y₂ atTop (𝓝 0) ∧ Tendsto y₁ atTop (𝓝 0) := by rfl
private lemma hasDerivAt_mulVec_complex {m n : Type*} [Fintype n] (M : Matrix m n ℂ)
    {x : ℝ → n → ℂ} {x' : n → ℂ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ M *ᵥ x s) (M *ᵥ x') t := by
  have hx_j := hasDerivAt_pi.1 hx; rw [hasDerivAt_pi]; intro i
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hx_j j).const_mul (M i j)

/-- The matrix exponential trajectory `t ↦ exp (t • N) *ᵥ v` satisfies `Y'(t) = N *ᵥ Y(t)`. -/
theorem hasDerivAt_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℂ) (v : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • N) *ᵥ v)
      (N *ᵥ (NormedSpace.exp (t • N) *ᵥ v)) t := by
  have hmat : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • N))
      (NormedSpace.exp (t • N) * N) t := by
    open scoped Matrix.Norms.Operator in exact hasDerivAt_exp_smul_const N t
  have hcoord := fun i j ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hmat i) j
  have hcomm : NormedSpace.exp (t • N) * N = N * NormedSpace.exp (t • N) := by
    open scoped Matrix.Norms.Operator in
    exact (Commute.exp_left (Commute.smul_left (Commute.refl N) t)).eq
  rw [hasDerivAt_pi]; intro i
  refine (HasDerivAt.fun_sum fun j _ ↦ (hcoord i j).mul_const (v j)).congr_deriv ?_
  rw [hcomm, Matrix.mulVec_mulVec]; rfl

/-- **Uniqueness of solutions to linear matrix ODEs on `[0, ∞)`.** -/
theorem eq_exp_smul_mulVec_of_hasDerivAt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℂ} {Y : ℝ → ι → ℂ} (hY : ∀ t : ℝ, 0 ≤ t → HasDerivAt Y (N *ᵥ Y t) t) :
    ∀ t : ℝ, 0 ≤ t → Y t = NormedSpace.exp (t • N) *ᵥ Y 0 := by
  let g : ℝ → ι → ℂ := fun s ↦ NormedSpace.exp ((-s) • N) *ᵥ Y s
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g 0 t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • N))
        (NormedSpace.exp ((-t) • N) * (-N)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-N)))
          (NormedSpace.exp (t • (-N)) * (-N)) t := by
        open scoped Matrix.Norms.Operator in exact hasDerivAt_exp_smul_const (-N) t
      have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (-N))) =
          fun s : ℝ ↦ NormedSpace.exp ((-s) • N) := by funext s; rw [smul_neg, neg_smul]
      rwa [hfun, smul_neg, ← neg_smul] at h1
    have hexp_ij := fun i j ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hexp i) j
    have hY_j := hasDerivAt_pi.1 (hY t ht); rw [hasDerivAt_pi]; intro i
    refine (HasDerivAt.fun_sum fun j _ ↦ (hexp_ij i j).mul (hY_j j)).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : ι, (NormedSpace.exp ((-t) • N) * (-N)) i j * Y t j) =
        -((NormedSpace.exp ((-t) • N) * N) *ᵥ Y t) i := by simp [Matrix.mulVec, dotProduct]
    have h2 : (∑ j : ι, (NormedSpace.exp ((-t) • N)) i j * (N *ᵥ Y t) j) =
        ((NormedSpace.exp ((-t) • N) * N) *ᵥ Y t) i := by rw [← Matrix.mulVec_mulVec]; rfl
    rw [h1, h2, neg_add_cancel]; rfl
  have hg_const : ∀ t : ℝ, 0 ≤ t → g t = g 0 := fun t ht ↦
    (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hdw : HasDerivWithinAt g 0 (Set.Ici 0) s := (hg_deriv s hs).hasDerivWithinAt
        rw [(hasDerivWithinAt_iff_hasFDerivWithinAt.1 hdw).fderivWithin (uniqueDiffOn_Ici 0 s hs)]
        ext; simp)
      ht (Set.mem_Ici.2 le_rfl)
  intro t ht; have hgt := hg_const t ht
  simp only [g, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hgt
  have hmul : NormedSpace.exp (t • N) * NormedSpace.exp ((-t) • N) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]), ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hres := congrArg (fun v ↦ NormedSpace.exp (t • N) *ᵥ v) hgt
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at hres; exact hres
private lemma tendsto_sumElim_zero {m : Type*} {y₁ y₂ : ℝ → m → ℂ}
    (h₁ : Tendsto y₁ atTop (𝓝 0)) (h₂ : Tendsto y₂ atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ Sum.elim (y₁ t) (y₂ t)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro x
  cases x with | inl i => exact (tendsto_pi_nhds.1 h₁) i | inr i => exact (tendsto_pi_nhds.1 h₂) i
private lemma tendsto_mulVec_zero {m n : Type*} [Fintype n] (M : Matrix m n ℂ)
    {y : ℝ → n → ℂ} (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ M *ᵥ y t) atTop (𝓝 0) := by
  have hcont : ContinuousAt (LinearMap.toContinuousLinearMap M.mulVecLin) 0 :=
    (LinearMap.toContinuousLinearMap M.mulVecLin).continuous.continuousAt
  simpa [Function.comp_def] using hcont.tendsto.comp hy
private lemma stableBlock_bvp_solution_repr {m : Type*} [Fintype m] [DecidableEq m]
    {N : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    {W₁₁ W₁₂ W₂₁ W₂₂ S B_w U_w : Matrix m m ℂ} {W_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hWW : Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ * W_inv = 1)
    (hW_invW : W_inv * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = 1)
    (hconj : W_inv * N * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = Matrix.fromBlocks S B_w 0 U_w)
    (hU : Matrix.IsComplexHurwitz (-U_wᴴ))
    {y₁₀ : m → ℂ} {y₁ y₂ : ℝ → m → ℂ} (hsol : IsForwardBackwardBVPSol N y₁₀ y₁ y₂) :
    ∃ c₁ : m → ℂ, W₁₁ *ᵥ c₁ = y₁₀ ∧ ∀ t : ℝ, 0 ≤ t →
      y₁ t = W₁₁ *ᵥ (NormedSpace.exp (t • S) *ᵥ c₁) ∧
      y₂ t = W₂₁ *ᵥ (NormedSpace.exp (t • S) *ᵥ c₁) := by
  let W := Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂; let T := Matrix.fromBlocks S B_w 0 U_w
  have hN : N = W * T * W_inv := by
    calc N = (W * W_inv) * N * (W * W_inv) := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
      _ = W * (W_inv * N * W) * W_inv := by simp only [Matrix.mul_assoc]
      _ = W * T * W_inv := by rw [hconj]
  have hY_eq := eq_exp_smul_mulVec_of_hasDerivAt_nonneg hsol.2.1
  let v := W_inv *ᵥ Sum.elim (y₁ 0) (y₂ 0)
  let c₁ : m → ℂ := v ∘ Sum.inl; let c₂ : m → ℂ := v ∘ Sum.inr
  have hv_eq : v = Sum.elim c₁ c₂ := by ext x; cases x <;> rfl
  have hW_inv_Y : ∀ t : ℝ, 0 ≤ t →
      W_inv *ᵥ Sum.elim (y₁ t) (y₂ t) = NormedSpace.exp (t • T) *ᵥ Sum.elim c₁ c₂ := fun t ht ↦ by
    have hexp_conj : NormedSpace.exp (t • (W * T * W_inv)) =
        W * NormedSpace.exp (t • T) * W_inv := by
      have hunit : IsUnit W := isUnit_iff_exists.2 ⟨W_inv, hWW, hW_invW⟩
      rw [← Matrix.inv_eq_right_inv hWW, ← Matrix.smul_mul, ← Matrix.mul_smul]
      exact Matrix.exp_conj W (t • T) hunit
    rw [hY_eq t ht, hN, hexp_conj]
    calc W_inv *ᵥ ((W * NormedSpace.exp (t • T) * W_inv) *ᵥ Sum.elim (y₁ 0) (y₂ 0))
        = ((W_inv * W) * NormedSpace.exp (t • T)) *ᵥ v := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, v]
      _ = NormedSpace.exp (t • T) *ᵥ Sum.elim c₁ c₂ := by rw [hW_invW, Matrix.one_mul, hv_eq]
  have hexp_inr : ∀ t : ℝ, 0 ≤ t →
      (NormedSpace.exp (t • T) *ᵥ Sum.elim c₁ c₂) ∘ Sum.inr = NormedSpace.exp (t • U_w) *ᵥ c₂ :=
    fun t ht ↦ by
      let Z := fun s : ℝ ↦ NormedSpace.exp (s • T) *ᵥ Sum.elim c₁ c₂
      let Z₂ : ℝ → m → ℂ := fun s ↦ Z s ∘ Sum.inr
      have hZ₂ : ∀ s : ℝ, 0 ≤ s → HasDerivAt Z₂ (U_w *ᵥ Z₂ s) s := fun s _ ↦ by
        have hZ := hasDerivAt_exp_smul_mulVec T (Sum.elim c₁ c₂) s; rw [hasDerivAt_pi]; intro i
        have hrhs : (T *ᵥ Z s) (Sum.inr i) = (U_w *ᵥ Z₂ s) i := by
          have hsplit : Z s = Sum.elim (Z s ∘ Sum.inl) (Z₂ s) := by ext x; cases x <;> rfl
          conv_lhs => rw [hsplit]; dsimp only [T]; rw [Matrix.fromBlocks_mulVec]; simp
        exact (hasDerivAt_pi.1 hZ (Sum.inr i)).congr_deriv hrhs
      have hZ₂0 : Z₂ 0 = c₂ := by ext i; simp [Z₂, Z]
      simpa [hZ₂0] using eq_exp_smul_mulVec_of_hasDerivAt_nonneg hZ₂ t ht
  have hexp_inl : ∀ t : ℝ, 0 ≤ t →
      NormedSpace.exp (t • T) *ᵥ Sum.elim c₁ 0 = Sum.elim (NormedSpace.exp (t • S) *ᵥ c₁) 0 :=
    fun t ht ↦ by
      let Y : ℝ → m ⊕ m → ℂ := fun s ↦ Sum.elim (NormedSpace.exp (s • S) *ᵥ c₁) 0
      have hY : ∀ s : ℝ, 0 ≤ s → HasDerivAt Y (T *ᵥ Y s) s := fun s _ ↦ by
        have h1 := hasDerivAt_exp_smul_mulVec S c₁ s; rw [hasDerivAt_pi]; intro x
        cases x with
        | inl i => simpa [Y, T, Matrix.fromBlocks_mulVec] using hasDerivAt_pi.1 h1 i
        | inr i => simpa [Y, T, Matrix.fromBlocks_mulVec] using hasDerivAt_const s (0 : ℂ)
      simpa [Y] using (eq_exp_smul_mulVec_of_hasDerivAt_nonneg hY t ht).symm
  have hc₂_zero : c₂ = 0 := by
    have hWY0 := tendsto_mulVec_zero W_inv (tendsto_sumElim_zero hsol.2.2.2 hsol.2.2.1)
    have hbot0 : Tendsto (fun t : ℝ ↦ (W_inv *ᵥ Sum.elim (y₁ t) (y₂ t)) ∘ Sum.inr)
        atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i; exact (tendsto_pi_nhds.1 hWY0) (Sum.inr i)
    have hU0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • U_w) *ᵥ c₂) atTop (𝓝 0) :=
      hbot0.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [hW_inv_Y t ht, hexp_inr t ht])
    have hUeq : -((-U_wᴴ)ᴴ) = U_w := by
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]
    exact hU.eq_zero_of_tendsto_exp_neg_conjTranspose (hUeq.symm ▸ hU0)
  have htraj : ∀ t : ℝ, 0 ≤ t →
      y₁ t = W₁₁ *ᵥ (NormedSpace.exp (t • S) *ᵥ c₁) ∧
      y₂ t = W₂₁ *ᵥ (NormedSpace.exp (t • S) *ᵥ c₁) := fun t ht ↦ by
    have h1 := congrArg (fun w ↦ W *ᵥ w) (hW_inv_Y t ht)
    rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec, hc₂_zero, hexp_inl t ht,
      Matrix.fromBlocks_mulVec] at h1
    exact ⟨funext fun i ↦ by simpa using congrFun h1 (Sum.inl i),
      funext fun i ↦ by simpa using congrFun h1 (Sum.inr i)⟩
  refine ⟨c₁, ?_, htraj⟩; have h0 := (htraj 0 le_rfl).1
  rw [hsol.1, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at h0; exact h0.symm

/-- **Closed-form solution for the Direct Stable-Block BVP.** -/
theorem isForwardBackwardBVPSol_stableBlock_closedForm {m : Type*} [Fintype m] [DecidableEq m]
    {N : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    {W₁₁ W₁₂ W₂₁ W₂₂ S B_w U_w W₁₁_inv : Matrix m m ℂ} {W_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hWW : Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ * W_inv = 1)
    (hW_invW : W_inv * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = 1)
    (hconj : W_inv * N * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = Matrix.fromBlocks S B_w 0 U_w)
    (hS : Matrix.IsComplexHurwitz S) (hW₁₁_mul : W₁₁ * W₁₁_inv = 1) (y₁₀ : m → ℂ) :
    IsForwardBackwardBVPSol N y₁₀
      (fun t ↦ (W₁₁ * NormedSpace.exp (t • S) * W₁₁_inv) *ᵥ y₁₀)
      (fun t ↦ (W₂₁ * NormedSpace.exp (t • S) * W₁₁_inv) *ᵥ y₁₀) := by
  let W := Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂; let T := Matrix.fromBlocks S B_w 0 U_w
  let c₁ : m → ℂ := W₁₁_inv *ᵥ y₁₀
  have hN : N = W * T * W_inv := by
    calc N = (W * W_inv) * N * (W * W_inv) := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
      _ = W * (W_inv * N * W) * W_inv := by simp only [Matrix.mul_assoc]
      _ = W * T * W_inv := by rw [hconj]
  refine ⟨by simp [hW₁₁_mul], fun t _ ↦ ?_, ?_, ?_⟩
  · have hfun : (fun s : ℝ ↦
        Sum.elim ((W₁₁ * NormedSpace.exp (s • S) * W₁₁_inv) *ᵥ y₁₀)
          ((W₂₁ * NormedSpace.exp (s • S) * W₁₁_inv) *ᵥ y₁₀)) =
        fun s : ℝ ↦ W *ᵥ Sum.elim (NormedSpace.exp (s • S) *ᵥ c₁) 0 := by
      funext s; simp [W, c₁, Matrix.fromBlocks_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hfun]; have h1 := hasDerivAt_exp_smul_mulVec S c₁ t
    have h2 : HasDerivAt (fun s : ℝ ↦ Sum.elim (NormedSpace.exp (s • S) *ᵥ c₁) (0 : m → ℂ))
        (Sum.elim (S *ᵥ (NormedSpace.exp (t • S) *ᵥ c₁)) 0) t := by
      rw [hasDerivAt_pi]; intro x
      cases x with | inl i => exact hasDerivAt_pi.1 h1 i | inr i => exact hasDerivAt_const t (0 : ℂ)
    refine (hasDerivAt_mulVec_complex W h2).congr_deriv ?_
    have hWT : W * T = N * W := by
      rw [hN, Matrix.mul_assoc, Matrix.mul_assoc, hW_invW, Matrix.mul_one]
    have hTvec : T *ᵥ Sum.elim (NormedSpace.exp (t • S) *ᵥ c₁) 0 =
        Sum.elim (S *ᵥ (NormedSpace.exp (t • S) *ᵥ c₁)) 0 := by simp [T, Matrix.fromBlocks_mulVec]
    rw [← hTvec, Matrix.mulVec_mulVec, hWT, ← Matrix.mulVec_mulVec, ← congrFun hfun t]
  · simpa [c₁, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
      tendsto_mulVec_zero W₂₁ (hS.tendsto_exp_smul_mulVec_atTop_zero c₁)
  · simpa [c₁, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
      tendsto_mulVec_zero W₁₁ (hS.tendsto_exp_smul_mulVec_atTop_zero c₁)

/-- **Uniqueness on `[0, ∞)` for the Direct Stable-Block BVP.** -/
theorem eq_stableBlock_closedForm_of_isForwardBackwardBVPSol {m : Type*} [Fintype m] [DecidableEq m]
    {N : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    {W₁₁ W₁₂ W₂₁ W₂₂ S B_w U_w W₁₁_inv : Matrix m m ℂ} {W_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hWW : Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ * W_inv = 1)
    (hW_invW : W_inv * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = 1)
    (hconj : W_inv * N * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = Matrix.fromBlocks S B_w 0 U_w)
    (hU : Matrix.IsComplexHurwitz (-U_wᴴ)) (hW₁₁_inv_mul : W₁₁_inv * W₁₁ = 1)
    {y₁₀ : m → ℂ} {y₁' y₂' : ℝ → m → ℂ} (hsol : IsForwardBackwardBVPSol N y₁₀ y₁' y₂') :
    ∀ t : ℝ, 0 ≤ t →
      y₁' t = (W₁₁ * NormedSpace.exp (t • S) * W₁₁_inv) *ᵥ y₁₀ ∧
      y₂' t = (W₂₁ * NormedSpace.exp (t • S) * W₁₁_inv) *ᵥ y₁₀ := by
  obtain ⟨c₁, hc₁, htraj⟩ := stableBlock_bvp_solution_repr hWW hW_invW hconj hU hsol
  have hc₁_eq : c₁ = W₁₁_inv *ᵥ y₁₀ := by
    rw [← hc₁, Matrix.mulVec_mulVec, hW₁₁_inv_mul, Matrix.one_mulVec]
  intro t ht; simpa [hc₁_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc] using htraj t ht

/-- **Direct Stable-Block BVP solvability characterization.** -/
theorem forall_exists_isForwardBackwardBVPSol_iff_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {N : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    {W₁₁ W₁₂ W₂₁ W₂₂ S B_w U_w : Matrix m m ℂ} {W_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hWW : Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ * W_inv = 1)
    (hW_invW : W_inv * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = 1)
    (hconj : W_inv * N * Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ = Matrix.fromBlocks S B_w 0 U_w)
    (hS : Matrix.IsComplexHurwitz S) (hU : Matrix.IsComplexHurwitz (-U_wᴴ)) :
    (∀ y₁₀ : m → ℂ, ∃ y₁ y₂, IsForwardBackwardBVPSol N y₁₀ y₁ y₂) ↔ IsUnit W₁₁ := by
  refine ⟨fun hall ↦ ?_, fun hunit y₁₀ ↦ ⟨_, _, isForwardBackwardBVPSol_stableBlock_closedForm hWW
    hW_invW hconj hS (Matrix.mul_nonsing_inv W₁₁ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)) y₁₀⟩⟩
  have hsurj : Function.Surjective W₁₁.mulVecLin := fun y₁₀ ↦ by
    obtain ⟨y₁, y₂, hsol⟩ := hall y₁₀
    obtain ⟨c₁, hc₁, _⟩ := stableBlock_bvp_solution_repr hWW hW_invW hconj hU hsol; exact ⟨c₁, hc₁⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  exact hv_ne (LinearMap.injective_iff_surjective.2 hsurj (by simpa using hv0))

section SimilarityCareBVP
private lemma similarity_care_setup {m : Type*} [Fintype m] [DecidableEq m]
    {A₁ B₁ C_s Xpos : Matrix m m ℂ} {P P_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hB₁ : B₁.IsHermitian) (hX : Matrix.IsStabilizingComplexCare A₁ B₁ C_s (-A₁ᴴ) Xpos)
    (hPP : P * P_inv = 1) (hP_invP : P_inv * P = 1) :
    let W := Matrix.fromBlocks (P.toBlocks₁₁ + P.toBlocks₁₂ * Xpos) P.toBlocks₁₂
      (P.toBlocks₂₁ + P.toBlocks₂₂ * Xpos) P.toBlocks₂₂
    let W_inv := Matrix.careSimilarity (-Xpos) * P_inv
    let N := P * Matrix.fromBlocks A₁ B₁ C_s (-A₁ᴴ) * P_inv
    W * W_inv = 1 ∧ W_inv * W = 1 ∧
      W_inv * N * W = Matrix.fromBlocks (A₁ + B₁ * Xpos) B₁ 0 (-(A₁ + B₁ * Xpos)ᴴ) := by
  dsimp only; have hmul : P * Matrix.careSimilarity Xpos =
      Matrix.fromBlocks (P.toBlocks₁₁ + P.toBlocks₁₂ * Xpos) P.toBlocks₁₂
        (P.toBlocks₂₁ + P.toBlocks₂₂ * Xpos) P.toBlocks₂₂ := by
    conv_lhs => rw [← P.fromBlocks_toBlocks, Matrix.careSimilarity_def, Matrix.fromBlocks_multiply]
    simp
  rw [← hmul]; refine ⟨?_, ?_, ?_⟩
  · calc (P * Matrix.careSimilarity Xpos) * (Matrix.careSimilarity (-Xpos) * P_inv)
        = P * (Matrix.careSimilarity Xpos * Matrix.careSimilarity (-Xpos)) * P_inv := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.careSimilarity_mul_neg, Matrix.mul_one, hPP]
  · calc (Matrix.careSimilarity (-Xpos) * P_inv) * (P * Matrix.careSimilarity Xpos)
        = Matrix.careSimilarity (-Xpos) * (P_inv * P) * Matrix.careSimilarity Xpos := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP_invP, Matrix.mul_one, Matrix.careSimilarity_neg_mul]
  · calc (Matrix.careSimilarity (-Xpos) * P_inv) *
          (P * Matrix.fromBlocks A₁ B₁ C_s (-A₁ᴴ) * P_inv) * (P * Matrix.careSimilarity Xpos)
        = Matrix.careSimilarity (-Xpos) * (P_inv * P) *
          Matrix.fromBlocks A₁ B₁ C_s (-A₁ᴴ) * (P_inv * P) * Matrix.careSimilarity Xpos := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks (A₁ + B₁ * Xpos) B₁ 0 (-(A₁ + B₁ * Xpos)ᴴ) := by
            rw [hP_invP, Matrix.mul_one, Matrix.mul_one]
            exact Matrix.careSimilarity_conj_hamiltonian hB₁ hX.1 hX.2.1

/-- **Similarity-CARE BVP solvability characterization.** -/
theorem forall_exists_isForwardBackwardBVPSol_iff_isUnit_care {m : Type*}
    [Fintype m] [DecidableEq m]
    {A₁ B₁ C_s Xpos : Matrix m m ℂ} {P P_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hB₁ : B₁.IsHermitian) (hX : Matrix.IsStabilizingComplexCare A₁ B₁ C_s (-A₁ᴴ) Xpos)
    (hPP : P * P_inv = 1) (hP_invP : P_inv * P = 1) :
    (∀ y₁₀ : m → ℂ, ∃ y₁ y₂,
        IsForwardBackwardBVPSol (P * Matrix.fromBlocks A₁ B₁ C_s (-A₁ᴴ) * P_inv) y₁₀ y₁ y₂) ↔
      IsUnit (P.toBlocks₁₁ + P.toBlocks₁₂ * Xpos) := by
  obtain ⟨hWW, hW_invW, hconj⟩ := similarity_care_setup hB₁ hX hPP hP_invP
  have hU : Matrix.IsComplexHurwitz (-(-(A₁ + B₁ * Xpos)ᴴ)ᴴ) := by
    simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using hX.2.2
  exact forall_exists_isForwardBackwardBVPSol_iff_isUnit hWW hW_invW hconj hX.2.2 hU

/-- **Closed-form trajectory for the Similarity-CARE BVP.** -/
theorem isForwardBackwardBVPSol_care_closedForm {m : Type*} [Fintype m] [DecidableEq m]
    {A₁ B₁ C_s Xpos M_inv : Matrix m m ℂ} {P P_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hB₁ : B₁.IsHermitian) (hX : Matrix.IsStabilizingComplexCare A₁ B₁ C_s (-A₁ᴴ) Xpos)
    (hPP : P * P_inv = 1) (hP_invP : P_inv * P = 1)
    (hM : (P.toBlocks₁₁ + P.toBlocks₁₂ * Xpos) * M_inv = 1) (y₁₀ : m → ℂ) :
    IsForwardBackwardBVPSol (P * Matrix.fromBlocks A₁ B₁ C_s (-A₁ᴴ) * P_inv) y₁₀
      (fun t ↦ ((P.toBlocks₁₁ + P.toBlocks₁₂ * Xpos) *
        NormedSpace.exp (t • (A₁ + B₁ * Xpos)) * M_inv) *ᵥ y₁₀)
      (fun t ↦ ((P.toBlocks₂₁ + P.toBlocks₂₂ * Xpos) *
        NormedSpace.exp (t • (A₁ + B₁ * Xpos)) * M_inv) *ᵥ y₁₀) := by
  obtain ⟨hWW, hW_invW, hconj⟩ := similarity_care_setup hB₁ hX hPP hP_invP
  exact isForwardBackwardBVPSol_stableBlock_closedForm hWW hW_invW hconj hX.2.2 hM y₁₀

/-- **Uniqueness on `[0, ∞)` for the Similarity-CARE BVP.** -/
theorem eq_care_closedForm_of_isForwardBackwardBVPSol {m : Type*} [Fintype m] [DecidableEq m]
    {A₁ B₁ C_s Xpos M_inv : Matrix m m ℂ} {P P_inv : Matrix (m ⊕ m) (m ⊕ m) ℂ}
    (hB₁ : B₁.IsHermitian) (hX : Matrix.IsStabilizingComplexCare A₁ B₁ C_s (-A₁ᴴ) Xpos)
    (hPP : P * P_inv = 1) (hP_invP : P_inv * P = 1)
    (hMinv : M_inv * (P.toBlocks₁₁ + P.toBlocks₁₂ * Xpos) = 1) {y₁₀ : m → ℂ} {y₁' y₂' : ℝ → m → ℂ}
    (hsol : IsForwardBackwardBVPSol
      (P * Matrix.fromBlocks A₁ B₁ C_s (-A₁ᴴ) * P_inv) y₁₀ y₁' y₂') :
    ∀ t : ℝ, 0 ≤ t →
      y₁' t = ((P.toBlocks₁₁ + P.toBlocks₁₂ * Xpos) *
        NormedSpace.exp (t • (A₁ + B₁ * Xpos)) * M_inv) *ᵥ y₁₀ ∧
      y₂' t = ((P.toBlocks₂₁ + P.toBlocks₂₂ * Xpos) *
        NormedSpace.exp (t • (A₁ + B₁ * Xpos)) * M_inv) *ᵥ y₁₀ := by
  obtain ⟨hWW, hW_invW, hconj⟩ := similarity_care_setup hB₁ hX hPP hP_invP
  have hU : Matrix.IsComplexHurwitz (-(-(A₁ + B₁ * Xpos)ᴴ)ᴴ) := by
    simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using hX.2.2
  exact eq_stableBlock_closedForm_of_isForwardBackwardBVPSol hWW hW_invW hconj hU hMinv hsol
end SimilarityCareBVP
end ForwardBackwardBVP

section LyapunovInertiaObstruction
/-- **No purely imaginary eigenvalues under strict Hermitian Lyapunov positivity.** -/
theorem eval_charpoly_imag_ne_zero_of_lyapunov_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (_hM : M.IsHermitian) (hPD : (M * N + Nᴴ * M).PosDef) (ω : ℝ) :
    N.charpoly.eval (Complex.I * ω) ≠ 0 := by
  intro hev; rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hev
  obtain ⟨v, hv_ne, hv0⟩ := hev
  have hNv : N *ᵥ v = (Complex.I * ω) • v := by
    have h := hv0; simp only [Matrix.sub_mulVec, Matrix.scalar_apply] at h
    have hdiag : (Matrix.diagonal fun _ : ι ↦ Complex.I * (ω : ℂ)) *ᵥ v = (Complex.I * ω) • v := by
      ext i; simp [Matrix.mulVec_diagonal]
    rw [hdiag] at h; exact (sub_eq_zero.1 h).symm
  have hpos : 0 < (star v ⬝ᵥ (M * N + Nᴴ * M) *ᵥ v).re := by simpa using hPD.re_dotProduct_pos hv_ne
  have hzero : (star v ⬝ᵥ (M * N + Nᴴ * M) *ᵥ v).re = 0 := by
    have h1 : star v ⬝ᵥ (M * N) *ᵥ v = (Complex.I * ω) * (star v ⬝ᵥ M *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : star v ⬝ᵥ (Nᴴ * M) *ᵥ v = (-Complex.I * ω) * (star v ⬝ᵥ M *ᵥ v) := by
      calc star v ⬝ᵥ (Nᴴ * M) *ᵥ v
          = (star v ᵥ* Nᴴ) ⬝ᵥ (M *ᵥ v) := by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = star (N *ᵥ v) ⬝ᵥ (M *ᵥ v) := by rw [← Matrix.star_mulVec]
        _ = (-Complex.I * ω) * (star v ⬝ᵥ M *ᵥ v) := by
              rw [hNv, star_smul, smul_dotProduct, smul_eq_mul]; simp [mul_comm]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2,
      show (Complex.I * ω) * (star v ⬝ᵥ M *ᵥ v) + (-Complex.I * ω) * (star v ⬝ᵥ M *ᵥ v) = 0 by
        ring, Complex.zero_re]
  linarith
private lemma hasDerivAt_re_hermitian_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (v₀ : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (star (NormedSpace.exp (s • N) *ᵥ v₀) ⬝ᵥ
        (M *ᵥ (NormedSpace.exp (s • N) *ᵥ v₀))).re)
      (star (NormedSpace.exp (t • N) *ᵥ v₀) ⬝ᵥ
        ((M * N + Nᴴ * M) *ᵥ (NormedSpace.exp (t • N) *ᵥ v₀))).re t := by
  let Y := fun s : ℝ ↦ NormedSpace.exp (s • N) *ᵥ v₀; have hY := hasDerivAt_exp_smul_mulVec N v₀ t
  have hYi := hasDerivAt_pi.1 hY; have hMYi := hasDerivAt_pi.1 (hasDerivAt_mulVec_complex M hY)
  have hstar_re : ∀ i, HasDerivAt (fun s ↦ (star (Y s i) * (M *ᵥ Y s) i).re)
      ((star ((N *ᵥ Y t) i) * (M *ᵥ Y t) i + star (Y t i) * (M *ᵥ (N *ᵥ Y t)) i).re) t := fun i ↦ by
    have hprod :=
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hYi i)).mul
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hMYi i))).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hYi i)).mul
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hMYi i)))
    rw [show (fun s : ℝ ↦ (star (Y s i) * (M *ᵥ Y s) i).re) =
        fun s : ℝ ↦ (Y s i).re * ((M *ᵥ Y s) i).re + (Y s i).im * ((M *ᵥ Y s) i).im from by
      funext s; simp [Complex.mul_re]]
    refine hprod.congr_deriv ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.add_re,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    change (((N *ᵥ Y t) i).re * ((M *ᵥ Y t) i).re + (Y t i).re * ((M *ᵥ (N *ᵥ Y t)) i).re) +
        (((N *ᵥ Y t) i).im * ((M *ᵥ Y t) i).im + (Y t i).im * ((M *ᵥ (N *ᵥ Y t)) i).im) =
      (((N *ᵥ Y t) i).re * ((M *ᵥ Y t) i).re - -((N *ᵥ Y t) i).im * ((M *ᵥ Y t) i).im) +
        ((Y t i).re * ((M *ᵥ (N *ᵥ Y t)) i).re - -(Y t i).im * ((M *ᵥ (N *ᵥ Y t)) i).im)
    ring
  rw [show (fun s : ℝ ↦ (star (Y s) ⬝ᵥ (M *ᵥ Y s)).re) =
      fun s : ℝ ↦ ∑ i : ι, (star (Y s i) * (M *ᵥ Y s) i).re from by
    funext s; simp [dotProduct, Complex.re_sum]]
  refine (HasDerivAt.fun_sum fun i _ ↦ hstar_re i).congr_deriv ?_
  rw [← Complex.re_sum]; congr 1; rw [Finset.sum_add_distrib]
  have h1 : (∑ i : ι, star ((N *ᵥ Y t) i) * (M *ᵥ Y t) i) = star (Y t) ⬝ᵥ (Nᴴ * M) *ᵥ Y t := by
    calc (∑ i : ι, star ((N *ᵥ Y t) i) * (M *ᵥ Y t) i)
        = (star (Y t) ᵥ* Nᴴ) ⬝ᵥ (M *ᵥ Y t) := by rw [← Matrix.star_mulVec]; rfl
      _ = star (Y t) ⬝ᵥ (Nᴴ * M) *ᵥ Y t := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : (∑ i : ι, star (Y t i) * (M *ᵥ (N *ᵥ Y t)) i) = star (Y t) ⬝ᵥ (M * N) *ᵥ Y t := by
    rw [Matrix.mulVec_mulVec]; rfl
  rw [h1, h2, Matrix.add_mulVec, dotProduct_add, add_comm]

/-- **Negativity of the Hermitian Lyapunov form on decaying trajectories.** -/
theorem re_dotProduct_mulVec_neg_of_lyapunov_posDef_of_tendsto_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℂ}
    (_hM : M.IsHermitian) (hPD : (M * N + Nᴴ * M).PosDef) {v₀ : ι → ℂ} (hv₀ : v₀ ≠ 0)
    (htend : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • N) *ᵥ v₀) atTop (𝓝 0)) :
    (star v₀ ⬝ᵥ (M *ᵥ v₀)).re < 0 := by
  let φ : ℝ → ℝ := fun t ↦
    (star (NormedSpace.exp (t • N) *ᵥ v₀) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • N) *ᵥ v₀))).re
  have hYt_ne : ∀ t : ℝ, NormedSpace.exp (t • N) *ᵥ v₀ ≠ 0 := fun t h0 ↦ by
    have hmul : NormedSpace.exp ((-t) • N) * NormedSpace.exp (t • N) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]), ← add_smul,
        neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have hv := congrArg (fun w ↦ NormedSpace.exp ((-t) • N) *ᵥ w) h0
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at hv; exact hv₀ hv
  have hstrict : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_re_hermitian_form M N v₀ t).deriv]; simpa using hPD.re_dotProduct_pos (hYt_ne t)
  have hφ_tend : Tendsto φ atTop (𝓝 0) := by
    have hMY := tendsto_mulVec_zero M htend
    have hstar : Tendsto (fun t : ℝ ↦ star (NormedSpace.exp (t • N) *ᵥ v₀)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using continuous_star.continuousAt.tendsto.comp htend
    have hsum_zero : ∀ s : Finset ι, Tendsto (fun t : ℝ ↦
        ∑ i ∈ s, (star (NormedSpace.exp (t • N) *ᵥ v₀) i) *
          (M *ᵥ (NormedSpace.exp (t • N) *ᵥ v₀)) i) atTop (𝓝 0) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha0 : Tendsto (fun t : ℝ ↦ (star (NormedSpace.exp (t • N) *ᵥ v₀) a) *
            (M *ᵥ (NormedSpace.exp (t • N) *ᵥ v₀)) a) atTop (𝓝 0) := by
          simpa [mul_zero] using ((tendsto_pi_nhds.1 hstar) a).mul ((tendsto_pi_nhds.1 hMY) a)
        simpa [add_zero] using ha0.add ih
    simpa [φ, Function.comp_def, dotProduct] using
      Complex.reCLM.continuous.continuousAt.tendsto.comp (hsum_zero Finset.univ)
  have hφ1_le : φ 1 ≤ 0 :=
    ge_of_tendsto hφ_tend
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; exact hstrict.monotone ht)
  have hφ0_lt : φ 0 < φ 1 := hstrict (by norm_num)
  have hφ0 : φ 0 = (star v₀ ⬝ᵥ (M *ᵥ v₀)).re := by simp [φ]
  linarith

/-- **Hermitian Lyapunov inertia obstruction for half-line forward--backward BVPs.** -/
theorem not_forall_exists_isForwardBackwardBVPSol_of_lyapunov_subspace {m : ℕ}
    {M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ}
    (hM : M.IsHermitian) (hPD : (M * N + Nᴴ * M).PosDef) (W : Submodule ℂ (Fin m ⊕ Fin m → ℂ))
    (hdim : m < Module.finrank ℂ W) (hW : ∀ w ∈ W, 0 ≤ (star w ⬝ᵥ (M *ᵥ w)).re) :
    (∀ ω : ℝ, N.charpoly.eval (Complex.I * ω) ≠ 0) ∧
      ∃ y₁₀ : Fin m → ℂ, ¬ ∃ y₁ y₂, IsForwardBackwardBVPSol N y₁₀ y₁ y₂ := by
  refine ⟨eval_charpoly_imag_ne_zero_of_lyapunov_posDef hM hPD, ?_⟩
  let S₀ : Submodule ℂ (Fin m ⊕ Fin m → ℂ) :=
    { carrier := {v₀ | Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • N) *ᵥ v₀) atTop (𝓝 0)}
      zero_mem' := by simp [Matrix.mulVec_zero]
      add_mem' := fun {a b} ha hb ↦ by simpa [Matrix.mulVec_add, add_zero] using ha.add hb
      smul_mem' := fun c {a} ha ↦ by simpa [Matrix.mulVec_smul, smul_zero] using ha.const_smul c }
  have hinf : S₀ ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v ⟨hvS, hvW⟩; by_contra hv_ne
    linarith [re_dotProduct_mulVec_neg_of_lyapunov_posDef_of_tendsto_zero hM hPD hv_ne hvS,
      hW v hvW]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S₀ W
  rw [hinf, finrank_bot, add_zero] at hgrass
  have hsup_le : Module.finrank ℂ (S₀ ⊔ W : Submodule ℂ (Fin m ⊕ Fin m → ℂ)) ≤ m + m :=
    (Submodule.finrank_le _).trans_eq (by simp [Fintype.card_sum, Fintype.card_fin])
  have hS₀_lt : Module.finrank ℂ S₀ < m := by omega
  let proj : S₀ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun v ↦ v.val ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hnot_surj : ¬ Function.Surjective proj := fun hsurj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    have htarget : Module.finrank ℂ (Fin m → ℂ) = m := by simp
    omega
  rw [Function.Surjective] at hnot_surj; push Not at hnot_surj; obtain ⟨y₁₀, hy₁₀⟩ := hnot_surj
  refine ⟨y₁₀, fun ⟨y₁, y₂, hsol⟩ ↦ ?_⟩
  have hY_eq := eq_exp_smul_mulVec_of_hasDerivAt_nonneg hsol.2.1
  have hv₀_mem : Sum.elim (y₁ 0) (y₂ 0) ∈ S₀ :=
    (tendsto_sumElim_zero hsol.2.2.2 hsol.2.2.1).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hY_eq t ht)
  exact hy₁₀ ⟨Sum.elim (y₁ 0) (y₂ 0), hv₀_mem⟩ (by ext i; exact congrFun hsol.1 i)
end LyapunovInertiaObstruction
end ODE
