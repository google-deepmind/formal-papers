module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Frobenius Geometry of Density Matrices, Quantum Pinsker Inequality, and Gibbs Mirror Step

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) equipped with
the Frobenius norm and inner product (`Matrix.Norms.Frobenius`), this module establishes:

1. **Frobenius geometry of the density-matrix spectraplex**: nonnegativity of `re Tr(A * B)` for
   positive semidefinite matrices, the unit Frobenius norm bound `‖ρ‖ ≤ 1` for density matrices,
   the pairwise Frobenius distance bound `‖ρ - σ‖ ≤ √2`, and the exact metric diameter `√2` on
   nontrivial index types (`0` on subsingletons).
2. **Frobenius Quantum Pinsker inequality**: for any two density matrices `ρ` and `σ`,
   `((2⁻¹ * ‖ρ - σ‖ ^ 2 : ℝ) : EReal) ≤ relativeEntropy ρ σ`, together with real-valued forms under
   support inclusion (`ker σ ≤ ker ρ`) or positive definiteness (`σ.PosDef`).
3. **Umegaki Bregman three-point identity and Gibbs mirror-step bound**: exact three-point identity
   for finite relative entropy, uniform relative-entropy bound `≤ log (card m)` against the
   maximally mixed state, and the feedback-agnostic one-step energy inequality for normalized
   matrix-exponential (`gibbsDensity`) updates.

## Main declarations

- `Matrix.IsDensityMatrix.eigenvalues_le_one`, `Matrix.IsDensityMatrix.frobenius_norm_sq_le_one`,
  `Matrix.IsDensityMatrix.frobenius_norm_le_one`,
  `Matrix.IsDensityMatrix.frobenius_norm_sub_sq_le_two`,
  `Matrix.IsDensityMatrix.frobenius_norm_sub_le_sqrt_two`,
  `Matrix.diam_setOf_isDensityMatrix`, `Matrix.diam_setOf_isDensityMatrix_of_subsingleton`.
- `Matrix.realRelativeEntropy`,
  `Matrix.IsDensityMatrix.half_frobenius_norm_sub_sq_le_relativeEntropy`,
  `Matrix.IsDensityMatrix.half_frobenius_norm_sub_sq_le_realRelativeEntropy`.
- `Matrix.realRelativeEntropy_three_point`,
  `Matrix.IsDensityMatrix.realRelativeEntropy_inv_card_smul_one_le_log_card`,
  `Matrix.IsDensityMatrix.realRelativeEntropy_gibbsDensity_neg_one_add_le`.
- `Matrix.exists_pure_orthogonal_isDensityMatrix_frobenius_dist_eq_sqrt_two`,
  `Matrix.exists_strict_quantum_pinsker_fin2`.

## References

* Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, Jose Blanchet, *Payoff-based
  learning with matrix multiplicative weights in quantum games*, arXiv:2311.02423 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### Section 1: Frobenius Geometry and Diameter of Density Matrices -/

section FrobeniusGeometry

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

private lemma frobenius_norm_sq_eq_re_trace_conjTranspose_mul {n : Type*} [Fintype n]
    (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  have h := inner_self_eq_norm_sq (𝕜 := 𝕜) A
  rw [frobenius_inner_eq_trace_conjTranspose_mul] at h
  exact h.symm

private lemma IsHermitian.frobenius_norm_sq_eq_re_trace_mul_self {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : ‖A‖ ^ 2 = RCLike.re (A * A).trace := by
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul, hA.eq]

variable [DecidableEq m] in
private lemma IsHermitian.frobenius_norm_sq_eq_sum_eigenvalues_sq {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : ‖A‖ ^ 2 = ∑ i, (hA.eigenvalues i) ^ 2 := by
  have hcfc : A * A = cfc (fun x : ℝ ↦ x ^ 2) A := by
    calc A * A = A ^ 2 := (sq A).symm
      _ = cfc (fun x : ℝ ↦ x ^ 2) A := by
        rw [cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint]
  rw [hA.frobenius_norm_sq_eq_re_trace_mul_self, hcfc]
  have htr := traceSpectralFun_eq_sum_eigenvalues (𝕜 := 𝕜) (fun x : ℝ ↦ x ^ 2)
    ⟨A, hA.isSelfAdjoint⟩
  rw [traceSpectralFun_def] at htr
  dsimp at htr
  have hre := congrArg RCLike.re htr
  simp only [map_sum, RCLike.ofReal_re] at hre
  convert hre using 2

variable [DecidableEq m] in
private lemma IsDensityMatrix.sum_eigenvalues_eq_one {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) : ∑ j, hρ.isHermitian.eigenvalues j = 1 := by
  have htr := traceSpectralFun_eq_sum_eigenvalues (𝕜 := 𝕜) (fun x : ℝ ↦ x)
    ⟨ρ, hρ.isHermitian.isSelfAdjoint⟩
  rw [traceSpectralFun_def] at htr
  dsimp at htr
  have hid : (cfc (fun x : ℝ ↦ x) ρ).trace = ρ.trace :=
    congrArg Matrix.trace (cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint)
  have hre := congrArg RCLike.re (hid.symm.trans htr)
  simp only [map_sum, RCLike.ofReal_re, hρ.re_trace] at hre
  exact hre.symm

private lemma PosSemidef.re_trace_mul_nonneg {A B : Matrix m m 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  have hidA : A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A hA.isHermitian.isSelfAdjoint).symm
  have hidB : B = cfc (fun x : ℝ ↦ x) B := (cfc_id' ℝ B hB.isHermitian.isSelfAdjoint).symm
  rw [hidA, hidB, IsHermitian.re_trace_cfc_mul_cfc hA.isHermitian hB.isHermitian]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _)

variable [DecidableEq m] in
/-- Every eigenvalue of a density matrix lies in `[0, 1]`. -/
theorem IsDensityMatrix.eigenvalues_le_one {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (i : m) :
    hρ.isHermitian.eigenvalues i ≤ 1 := by
  rw [← hρ.sum_eigenvalues_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The squared Frobenius norm of any density matrix is at most `1`. -/
theorem IsDensityMatrix.frobenius_norm_sq_le_one {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ‖ρ‖ ^ 2 ≤ 1 := by
  classical
  rw [hρ.isHermitian.frobenius_norm_sq_eq_sum_eigenvalues_sq]
  calc ∑ i, (hρ.isHermitian.eigenvalues i) ^ 2
      ≤ ∑ i, hρ.isHermitian.eigenvalues i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h0 := hρ.posSemidef.eigenvalues_nonneg i
        have h1 := hρ.eigenvalues_le_one i
        nlinarith
    _ = 1 := hρ.sum_eigenvalues_eq_one

/-- The Frobenius norm of any density matrix is at most `1`. -/
theorem IsDensityMatrix.frobenius_norm_le_one {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ‖ρ‖ ≤ 1 := by
  nlinarith [hρ.frobenius_norm_sq_le_one, norm_nonneg ρ]

/-- The squared Frobenius distance between any two density matrices is at most `2`. -/
theorem IsDensityMatrix.frobenius_norm_sub_sq_le_two {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : ‖ρ - σ‖ ^ 2 ≤ 2 := by
  have hdiff : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hexp : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by noncomm_ring
  have hcomm : RCLike.re (σ * ρ).trace = RCLike.re (ρ * σ).trace := by rw [trace_mul_comm]
  rw [hdiff.frobenius_norm_sq_eq_re_trace_mul_self, hexp, trace_add, trace_sub, trace_sub,
    map_add, map_sub, map_sub, hcomm, ← hρ.isHermitian.frobenius_norm_sq_eq_re_trace_mul_self,
    ← hσ.isHermitian.frobenius_norm_sq_eq_re_trace_mul_self]
  linarith [hρ.frobenius_norm_sq_le_one, hσ.frobenius_norm_sq_le_one,
    hρ.posSemidef.re_trace_mul_nonneg hσ.posSemidef]

/-- The Frobenius distance between any two density matrices is at most `√2`. -/
theorem IsDensityMatrix.frobenius_norm_sub_le_sqrt_two {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : ‖ρ - σ‖ ≤ √2 := by
  rw [← Real.sqrt_sq (norm_nonneg (ρ - σ))]
  exact Real.sqrt_le_sqrt (hρ.frobenius_norm_sub_sq_le_two hσ)

/-- On a subsingleton index type, the set of density matrices has Frobenius diameter `0`. -/
theorem diam_setOf_isDensityMatrix_of_subsingleton [Subsingleton m] :
    Metric.diam {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} = 0 := by
  classical
  apply le_antisymm _ Metric.diam_nonneg
  refine Metric.diam_le_of_forall_dist_le le_rfl fun ρ hρ σ hσ ↦ ?_
  suffices h : ρ = σ by simp [h]
  by_cases hne : Nonempty m
  · obtain ⟨i₀⟩ := hne
    ext i j
    rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
    have htr1 : ρ.trace = ρ i₀ i₀ :=
      Finset.sum_eq_single i₀ (fun k _ hk ↦ absurd (Subsingleton.elim k i₀) hk) (by simp)
    have htr2 : σ.trace = σ i₀ i₀ :=
      Finset.sum_eq_single i₀ (fun k _ hk ↦ absurd (Subsingleton.elim k i₀) hk) (by simp)
    rw [← htr1, ← htr2, hρ.trace, hσ.trace]
  · rw [not_nonempty_iff] at hne
    exact Subsingleton.elim ρ σ

variable [DecidableEq m] in
private lemma single_diag_mul_of_ne {i j : m} (hij : i ≠ j) :
    Matrix.single i i (1 : 𝕜) * Matrix.single j j (1 : 𝕜) = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single]
  refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans rfl
  by_cases hik : i = k
  · subst hik; simp [hij.symm]
  · simp [hik]

variable [DecidableEq m] in
private lemma single_diag_mul_self (i : m) :
    Matrix.single i i (1 : 𝕜) * Matrix.single i i (1 : 𝕜) = Matrix.single i i (1 : 𝕜) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single i]
  · by_cases hia : i = a <;> by_cases hib : i = b <;> simp [hia, hib]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

variable [DecidableEq m] in
private lemma isDensityMatrix_single_diag (i : m) :
    (Matrix.single i i (1 : 𝕜)).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨?_, by simp [Matrix.trace, Matrix.single]⟩
  have hH : (Matrix.single i i (1 : 𝕜))ᴴ = Matrix.single i i (1 : 𝕜) := by
    ext a b; simp [Matrix.single, and_comm]
  have hmul : (Matrix.single i i (1 : 𝕜))ᴴ * Matrix.single i i (1 : 𝕜) =
      Matrix.single i i (1 : 𝕜) := by
    rw [hH, single_diag_mul_self i]
  rw [← hmul]
  exact posSemidef_conjTranspose_mul_self _

/-- On a nontrivial finite index type `m`, the metric diameter of
`{ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix}` in the Frobenius norm equals `√2`. -/
theorem diam_setOf_isDensityMatrix [Nontrivial m] :
    Metric.diam {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} = √2 := by
  classical
  have hbdd : Bornology.IsBounded {ρ : Matrix m m 𝕜 | ρ.IsDensityMatrix} := by
    rw [Metric.isBounded_iff]
    refine ⟨√2, fun ρ hρ σ hσ ↦ ?_⟩
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hρ.frobenius_norm_sub_sq_le_two hσ)
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun ρ hρ σ hσ ↦ ?_
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hρ.frobenius_norm_sub_sq_le_two hσ)
  · obtain ⟨i, j, hij⟩ := exists_pair_ne m
    set ρ : Matrix m m 𝕜 := Matrix.single i i 1
    set σ : Matrix m m 𝕜 := Matrix.single j j 1
    have hρ : ρ.IsDensityMatrix := isDensityMatrix_single_diag i
    have hσ : σ.IsDensityMatrix := isDensityMatrix_single_diag j
    have hdist : dist ρ σ = √2 := by
      rw [dist_eq_norm]
      have hsq : ‖ρ - σ‖ ^ 2 = 2 := by
        have hdiff : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
        rw [hdiff.frobenius_norm_sq_eq_re_trace_mul_self]
        have hmul_ij : ρ * σ = 0 := single_diag_mul_of_ne hij
        have hmul_ji : σ * ρ = 0 := single_diag_mul_of_ne hij.symm
        have hmul_ii : ρ * ρ = ρ := single_diag_mul_self i
        have hmul_jj : σ * σ = σ := single_diag_mul_self j
        have hexp : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by noncomm_ring
        rw [hexp, hmul_ij, hmul_ji, hmul_ii, hmul_jj, sub_zero, sub_zero, trace_add, hρ.trace,
          hσ.trace, map_add, RCLike.one_re]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg (ρ - σ)), hsq]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hbdd hρ hσ

end FrobeniusGeometry

/-! ### Section 2: Quantum Pinsker Inequality in the Frobenius Norm -/

section QuantumPinsker

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The real-valued Umegaki relative entropy expression `re Tr(ρ * (log ρ - log σ))`, which
coincides with `(relativeEntropy ρ σ).toReal` whenever `ker σ ≤ ker ρ` (in particular whenever
`σ.PosDef`). -/
def realRelativeEntropy (ρ σ : Matrix m m 𝕜) : ℝ :=
  RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace

theorem realRelativeEntropy_def (ρ σ : Matrix m m 𝕜) :
    realRelativeEntropy ρ σ = RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by rfl

@[simp, grind =]
theorem realRelativeEntropy_self (ρ : Matrix m m 𝕜) : realRelativeEntropy ρ ρ = 0 := by
  simp [realRelativeEntropy_def]

@[simp, grind =]
theorem realRelativeEntropy_zero_left (σ : Matrix m m 𝕜) : realRelativeEntropy 0 σ = 0 := by
  simp [realRelativeEntropy_def]

theorem relativeEntropy_eq_coe_realRelativeEntropy {ρ σ : Matrix m m 𝕜}
    (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropy ρ σ = (realRelativeEntropy ρ σ : EReal) :=
  relativeEntropy_of_ker_le h

theorem PosDef.relativeEntropy_eq_coe_realRelativeEntropy {σ : Matrix m m 𝕜} (hσ : σ.PosDef)
    (ρ : Matrix m m 𝕜) : relativeEntropy ρ σ = (realRelativeEntropy ρ σ : EReal) :=
  relativeEntropy_of_posDef hσ

private lemma scalar_kl_ge_half_sq {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (himp : p ≠ 0 → q ≠ 0) :
    (p - q) ^ 2 / 2 ≤ p * Real.log p - p * Real.log q - p + q := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp only [zero_mul, sub_zero, zero_sub, even_two.neg_pow]
    nlinarith
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm (himp hp_pos.ne'))
    let φ : ℝ → ℝ := fun x ↦ x * Real.log x - x * Real.log q - x + q - (x - q) ^ 2 / 2
    suffices hφ : 0 ≤ φ p by
      dsimp [φ] at hφ
      linarith
    have hφq : φ q = 0 := by simp [φ]
    let φ' : ℝ → ℝ := fun x ↦ Real.log x - Real.log q - (x - q)
    have hderiv : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt φ (φ' x) x := by
      intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hd1 : HasDerivAt (fun t ↦ t * Real.log t) (Real.log x + 1) x :=
        Real.hasDerivAt_mul_log hx0
      have hd2 : HasDerivAt (fun t ↦ t * Real.log q) (Real.log q) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.log q)
      have hd3 : HasDerivAt (fun t ↦ (t - q) ^ 2 / 2) (x - q) x := by
        convert (((hasDerivAt_id x).sub_const q).pow 2).div_const 2 using 1
        · ext t; simp
        · simp only [id_eq]; ring
      convert (((hd1.sub hd2).sub (hasDerivAt_id x)).add (hasDerivAt_const x q)).sub hd3 using 1
      · ext t; simp [φ]
      · simp [φ']; ring
    have hderiv2 : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt φ' (x⁻¹ - 1) x := by
      intro x hx
      convert ((Real.hasDerivAt_log hx.1.ne').sub (hasDerivAt_const x (Real.log q))).sub
        ((hasDerivAt_id x).sub_const q) using 1
      · ext t; simp [φ']
      · ring
    have hφ'_mono : MonotoneOn φ' (Set.Ioc (0 : ℝ) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
        (fun x hx ↦ (hderiv2 x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv2 x ⟨interior_subset hx |>.1, interior_subset hx |>.2⟩).hasDerivWithinAt)
        fun x hx ↦ ?_
      have hx_mem : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
      have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx_mem.1).mpr hx_mem.2
      linarith
    have hφ'q : φ' q = 0 := by simp [φ']
    rcases le_total q p with hqp | hpq
    · have hmono_φ : MonotoneOn φ (Set.Icc q p) := by
        have hsub : Set.Icc q p ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨lt_of_lt_of_le hq_pos hx.1,
          hx.2.trans hp1⟩
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q p)
          (fun x hx ↦ (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hderiv x (hsub (interior_subset hx))).hasDerivWithinAt)
          fun x hx ↦ ?_
        have hx_icc : x ∈ Set.Icc q p := interior_subset hx
        rw [← hφ'q]
        exact hφ'_mono ⟨hq_pos, hq1⟩ (hsub hx_icc) hx_icc.1
      rw [← hφq]
      exact hmono_φ (Set.left_mem_Icc.mpr hqp) (Set.right_mem_Icc.mpr hqp) hqp
    · have hanti_φ : AntitoneOn φ (Set.Icc p q) := by
        have hsub : Set.Icc p q ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨lt_of_lt_of_le hp_pos hx.1,
          hx.2.trans hq1⟩
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p q)
          (fun x hx ↦ (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hderiv x (hsub (interior_subset hx))).hasDerivWithinAt)
          fun x hx ↦ ?_
        have hx_icc : x ∈ Set.Icc p q := interior_subset hx
        rw [← hφ'q]
        exact hφ'_mono (hsub hx_icc) ⟨hq_pos, hq1⟩ hx_icc.2
      rw [← hφq]
      exact hanti_φ (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

/-- **Frobenius Quantum Pinsker Inequality (real-valued form)**: for any two density matrices `ρ`
and `σ` satisfying `ker σ ≤ ker ρ`, `(1 / 2) * ‖ρ - σ‖ ^ 2 ≤ realRelativeEntropy ρ σ`. -/
theorem IsDensityMatrix.half_frobenius_norm_sub_sq_le_realRelativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    (1 / 2 : ℝ) * ‖ρ - σ‖ ^ 2 ≤ realRelativeEntropy ρ σ := by
  have hD : ρ * (cfc Real.log ρ - cfc Real.log σ) =
      cfc (fun x ↦ x * Real.log x) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
        cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ := by
    rw [mul_sub, hρ.isHermitian.mul_cfc, cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint, mul_one,
      cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]
  have hρtr : 1 = ∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
      ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    rw [← hρ.re_trace]
    simpa only [cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint, mul_one,
      cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian (fun x ↦ x) (fun _ ↦ 1)
  have hσtr : 1 = ∑ i, ∑ j, hσ.isHermitian.eigenvalues j *
      ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    rw [← hσ.re_trace]
    simpa only [cfc_const_one ℝ ρ hρ.isHermitian.isSelfAdjoint, one_mul,
      cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian (fun _ ↦ 1) (fun x ↦ x)
  have hρ2 : RCLike.re (ρ * ρ).trace = ∑ i, ∑ j, (hρ.isHermitian.eigenvalues i) ^ 2 *
      ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hsq : ρ * ρ = cfc (fun x : ℝ ↦ x ^ 2) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ := by
      rw [cfc_const_one ℝ σ hσ.isHermitian.isSelfAdjoint, mul_one,
        cfc_pow_id (R := ℝ) ρ 2 hρ.isHermitian.isSelfAdjoint, sq]
    simpa only [mul_one] using
      (congrArg (fun M : Matrix m m 𝕜 ↦ RCLike.re M.trace) hsq).trans
        (IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian (fun x ↦ x ^ 2)
          (fun _ ↦ 1))
  have hσ2 : RCLike.re (σ * σ).trace = ∑ i, ∑ j, (hσ.isHermitian.eigenvalues j) ^ 2 *
      ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hsq : σ * σ = cfc (fun _ : ℝ ↦ (1 : ℝ)) ρ * cfc (fun x : ℝ ↦ x ^ 2) σ := by
      rw [cfc_const_one ℝ ρ hρ.isHermitian.isSelfAdjoint, one_mul,
        cfc_pow_id (R := ℝ) σ 2 hσ.isHermitian.isSelfAdjoint, sq]
    simpa only [one_mul] using
      (congrArg (fun M : Matrix m m 𝕜 ↦ RCLike.re M.trace) hsq).trans
        (IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian (fun _ ↦ 1)
          (fun x ↦ x ^ 2))
  have hρσ : RCLike.re (ρ * σ).trace = ∑ i, ∑ j,
      (hρ.isHermitian.eigenvalues i * hσ.isHermitian.eigenvalues j) *
        ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hid : ρ * σ = cfc (fun x : ℝ ↦ x) ρ * cfc (fun x : ℝ ↦ x) σ := by
      rw [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint, cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint]
    exact (congrArg (fun M : Matrix m m 𝕜 ↦ RCLike.re M.trace) hid).trans
      (IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian (fun x ↦ x) (fun x ↦ x))
  have hnorm_expand : ‖ρ - σ‖ ^ 2 = ∑ i, ∑ j,
      (hρ.isHermitian.eigenvalues i - hσ.isHermitian.eigenvalues j) ^ 2 *
        ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hdiff : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
    have hexp : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by noncomm_ring
    have hcomm : RCLike.re (σ * ρ).trace = RCLike.re (ρ * σ).trace := by rw [trace_mul_comm]
    rw [hdiff.frobenius_norm_sq_eq_re_trace_mul_self, hexp, trace_add, trace_sub, trace_sub,
      map_add, map_sub, map_sub, hcomm, hρ2, hσ2, hρσ, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrel0 : realRelativeEntropy ρ σ = ∑ i, ∑ j,
      (hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) -
        hρ.isHermitian.eigenvalues i * Real.log (hσ.isHermitian.eigenvalues j)) *
        ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    rw [realRelativeEntropy_def, hD, trace_sub, map_sub,
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian,
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrel_expand : realRelativeEntropy ρ σ = ∑ i, ∑ j,
      (hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) -
        hρ.isHermitian.eigenvalues i * Real.log (hσ.isHermitian.eigenvalues j) -
        hρ.isHermitian.eigenvalues i + hσ.isHermitian.eigenvalues j) *
        ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    calc realRelativeEntropy ρ σ
        = (∑ i, ∑ j,
            (hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) -
              hρ.isHermitian.eigenvalues i * Real.log (hσ.isHermitian.eigenvalues j)) *
              ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2) -
          (∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
            ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2) +
          (∑ i, ∑ j, hσ.isHermitian.eigenvalues j *
            ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2) := by
          rw [← hrel0, ← hρtr, ← hσtr]; ring
      _ = _ := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hnorm_expand, hrel_expand, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : ⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · have himp : hρ.isHermitian.eigenvalues i ≠ 0 → hσ.isHermitian.eigenvalues j ≠ 0 := by
      intro hp hq
      exact hp (hρ.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hσ.isHermitian hker hij hq)
    have hsc := scalar_kl_ge_half_sq (hρ.posSemidef.eigenvalues_nonneg i) (hρ.eigenvalues_le_one i)
      (hσ.posSemidef.eigenvalues_nonneg j) (hσ.eigenvalues_le_one j) himp
    have hw : 0 ≤ ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 :=
      sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hsc hw
    linarith

/-- **Frobenius Quantum Pinsker Inequality**: for any two density matrices `ρ` and `σ`,
`((2⁻¹ * ‖ρ - σ‖ ^ 2 : ℝ) : EReal) ≤ relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.half_frobenius_norm_sub_sq_le_relativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (((2⁻¹ * ‖ρ - σ‖ ^ 2 : ℝ) : EReal)) ≤ relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_eq_coe_realRelativeEntropy hker, EReal.coe_le_coe_iff]
    simpa [one_div] using hρ.half_frobenius_norm_sub_sq_le_realRelativeEntropy hσ hker
  · rw [relativeEntropy_of_not_ker_le hker]
    exact le_top

end QuantumPinsker

/-! ### Section 3: Bregman Three-Point Identity and Gibbs / MMW Mirror Step -/

section BregmanMirrorStep

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Umegaki Bregman three-point identity**: for any matrices `P, X, X' : Matrix m m 𝕜`,
`D(P ‖ X') = D(P ‖ X) + D(X ‖ X') + re Tr((log X' - log X) * (X - P))`. -/
theorem realRelativeEntropy_three_point (P X X' : Matrix m m 𝕜) :
    realRelativeEntropy P X' =
      realRelativeEntropy P X + realRelativeEntropy X X' +
        RCLike.re ((cfc Real.log X' - cfc Real.log X) * (X - P)).trace := by
  simp only [realRelativeEntropy_def]
  have htr : (cfc Real.log X' - cfc Real.log X) * (X - P) =
      (cfc Real.log X' - cfc Real.log X) * X - (cfc Real.log X' - cfc Real.log X) * P :=
    mul_sub _ _ _
  have hc1 : ((cfc Real.log X' - cfc Real.log X) * X).trace =
      (X * (cfc Real.log X' - cfc Real.log X)).trace := trace_mul_comm _ _
  have hc2 : ((cfc Real.log X' - cfc Real.log X) * P).trace =
      (P * (cfc Real.log X' - cfc Real.log X)).trace := trace_mul_comm _ _
  rw [htr, trace_sub, hc1, hc2, map_sub]
  have halg : P * (cfc Real.log P - cfc Real.log X') =
      P * (cfc Real.log P - cfc Real.log X) + P * (cfc Real.log X - cfc Real.log X') := by
    noncomm_ring
  have hneg : P * (cfc Real.log X' - cfc Real.log X) =
      -(P * (cfc Real.log X - cfc Real.log X')) := by noncomm_ring
  have hx : X * (cfc Real.log X - cfc Real.log X') + X * (cfc Real.log X' - cfc Real.log X) = 0 :=
    by noncomm_ring
  have hx0 : RCLike.re (X * (cfc Real.log X - cfc Real.log X')).trace +
      RCLike.re (X * (cfc Real.log X' - cfc Real.log X)).trace = 0 := by
    rw [← map_add, ← trace_add, hx, trace_zero, map_zero]
  rw [halg, hneg, trace_add, trace_neg, map_add, map_neg]
  linarith

/-- The real relative entropy from any density matrix `P` to the maximally mixed state
`(card m)⁻¹ • 1` is at most `log (card m)`. -/
theorem IsDensityMatrix.realRelativeEntropy_inv_card_smul_one_le_log_card {P : Matrix m m 𝕜}
    (hP : P.IsDensityMatrix) :
    realRelativeEntropy P ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)) ≤
      Real.log (Fintype.card m) := by
  have : Nonempty m := hP.nonempty
  have hcard : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpos : ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)).PosDef := posDef_inv_card_smul_one
  have heq := hP.isHermitian.relativeEntropy_smul_one (inv_ne_zero hcard)
  rw [relativeEntropy_of_posDef hpos, EReal.coe_eq_coe_iff, hP.re_trace, mul_one,
    Real.log_inv] at heq
  rw [realRelativeEntropy_def]
  linarith [hP.vonNeumannEntropy_nonneg]

/-- At `H = 0`, `gibbsDensity 0 ε` equals `(card m)⁻¹ • 1` (the maximally mixed state when `m` is
nonempty, and `0` when `m` is empty). -/
@[simp, grind =]
theorem gibbsDensity_zero_left (ε : ℝ) :
    gibbsDensity (0 : Matrix m m 𝕜) ε = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜) := by
  simp [gibbsDensity_def, Matrix.trace_one]

/-- **One-Step Matrix Multiplicative Weights / Gibbs Mirror-Descent Inequality**:
for any density matrix `P`, Hermitian dual state `Y`, Hermitian payoff signal `V`, and step-size
`γ : ℝ`, setting `X = gibbsDensity (-Y) 1` and `X⁺ = gibbsDensity (-(Y + γ • V)) 1`, one has
`D(P ‖ X⁺) ≤ D(P ‖ X) + γ * re Tr(V * (X - P)) + (γ ^ 2 / 2) * ‖V‖ ^ 2`. -/
theorem IsDensityMatrix.realRelativeEntropy_gibbsDensity_neg_one_add_le {P Y V : Matrix m m 𝕜}
    (hP : P.IsDensityMatrix) (hY : Y.IsHermitian) (hV : V.IsHermitian) (γ : ℝ) :
    let X := gibbsDensity (-Y) 1
    let Xnext := gibbsDensity (-(Y + γ • V)) 1
    realRelativeEntropy P Xnext ≤
      realRelativeEntropy P X + γ * RCLike.re (V * (X - P)).trace + (γ ^ 2 / 2) * ‖V‖ ^ 2 := by
  have : Nonempty m := hP.nonempty
  intro X Xnext
  have hYn : (-Y).IsHermitian := hY.neg
  have hYVn : (-(Y + γ • V)).IsHermitian := (hY.add (hV.smul (IsSelfAdjoint.all γ))).neg
  have hX_den : X.IsDensityMatrix := hYn.isDensityMatrix_gibbsDensity 1
  have hXnext_den : Xnext.IsDensityMatrix := hYVn.isDensityMatrix_gibbsDensity 1
  have hX_pos : X.PosDef := hYn.posDef_gibbsDensity 1
  have h3 := realRelativeEntropy_three_point P Xnext X
  have hlogX : cfc Real.log X = Y - Real.log (RCLike.re (NormedSpace.exp Y).trace) • 1 := by
    simpa [X] using hYn.cfc_log_gibbsDensity 1
  have hlogXnext : cfc Real.log Xnext =
      (Y + γ • V) - Real.log (RCLike.re (NormedSpace.exp (Y + γ • V)).trace) • 1 := by
    simpa [Xnext] using hYVn.cfc_log_gibbsDensity 1
  set cX : ℝ := Real.log (RCLike.re (NormedSpace.exp Y).trace)
  set cXn : ℝ := Real.log (RCLike.re (NormedSpace.exp (Y + γ • V)).trace)
  have hdiff_log : cfc Real.log X - cfc Real.log Xnext =
      -(γ • V) + (cXn - cX) • (1 : Matrix m m 𝕜) := by
    rw [hlogX, hlogXnext, sub_smul]
    abel
  have htr_zero : ((cXn - cX) • (1 : Matrix m m 𝕜) * (Xnext - P)).trace = 0 := by
    rw [smul_mul_assoc, one_mul, trace_smul, trace_sub, hXnext_den.trace, hP.trace, sub_self,
      smul_zero]
  have hcross : RCLike.re ((cfc Real.log X - cfc Real.log Xnext) * (Xnext - P)).trace =
      -(γ * RCLike.re (V * (X - P)).trace) - γ * RCLike.re (V * (Xnext - X)).trace := by
    have hsplit : RCLike.re (V * (Xnext - P)).trace =
        RCLike.re (V * (X - P)).trace + RCLike.re (V * (Xnext - X)).trace := by
      have heq : V * (Xnext - P) = V * (X - P) + V * (Xnext - X) := by noncomm_ring
      rw [heq, trace_add, map_add]
    rw [hdiff_log, add_mul, trace_add, htr_zero, add_zero, neg_mul, smul_mul_assoc, trace_neg,
      trace_smul, map_neg, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hsplit]
    ring
  have hpinsker : (1 / 2 : ℝ) * ‖Xnext - X‖ ^ 2 ≤ realRelativeEntropy Xnext X := by
    refine hXnext_den.half_frobenius_norm_sub_sq_le_realRelativeEntropy hX_den ?_
    rw [LinearMap.ker_eq_bot.mpr hX_pos.mulVec_injective]
    exact bot_le
  have hcs : γ * RCLike.re (V * (Xnext - X)).trace ≤
      (1 / 2 : ℝ) * ‖Xnext - X‖ ^ 2 + (γ ^ 2 / 2) * ‖V‖ ^ 2 := by
    have hinner : RCLike.re (V * (Xnext - X)).trace = RCLike.re ⟪V, Xnext - X⟫_𝕜 := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, hV.eq]
    rw [hinner]
    have habs : |RCLike.re ⟪V, Xnext - X⟫_𝕜| ≤ ‖V‖ * ‖Xnext - X‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm V (Xnext - X))
    have hmul : γ * RCLike.re ⟪V, Xnext - X⟫_𝕜 ≤ |γ| * (‖V‖ * ‖Xnext - X‖) := by
      calc γ * RCLike.re ⟪V, Xnext - X⟫_𝕜
          ≤ |γ * RCLike.re ⟪V, Xnext - X⟫_𝕜| := le_abs_self _
        _ = |γ| * |RCLike.re ⟪V, Xnext - X⟫_𝕜| := abs_mul _ _
        _ ≤ |γ| * (‖V‖ * ‖Xnext - X‖) :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg γ)
    have hsq_nonneg : 0 ≤ (‖Xnext - X‖ - |γ| * ‖V‖) ^ 2 := sq_nonneg _
    have hsq_gamma : |γ| ^ 2 = γ ^ 2 := sq_abs γ
    nlinarith
  linarith

end BregmanMirrorStep

/-! ### Section 4: Sharpness and Non-Vacuity Witnesses on `Matrix (Fin 2) (Fin 2) ℂ` -/

section Witnesses

/-- Orthogonal pure qubit density matrices `|0⟩⟨0|` and `|1⟩⟨1|` achieve the maximal Frobenius
distance `√2` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_pure_orthogonal_isDensityMatrix_frobenius_dist_eq_sqrt_two :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ‖ρ‖ = 1 ∧ ‖σ‖ = 1 ∧ ‖ρ - σ‖ = √2 := by
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  set σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_single_diag 0
  have hσ : σ.IsDensityMatrix := isDensityMatrix_single_diag 1
  refine ⟨ρ, σ, hρ, hσ, ?_, ?_, ?_⟩
  · have hsq : ‖ρ‖ ^ 2 = 1 := by
      rw [hρ.isHermitian.frobenius_norm_sq_eq_re_trace_mul_self, single_diag_mul_self 0,
        hρ.re_trace]
    nlinarith [norm_nonneg ρ]
  · have hsq : ‖σ‖ ^ 2 = 1 := by
      rw [hσ.isHermitian.frobenius_norm_sq_eq_re_trace_mul_self, single_diag_mul_self 1,
        hσ.re_trace]
    nlinarith [norm_nonneg σ]
  · have hdiff : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
    have hij : (0 : Fin 2) ≠ 1 := by decide
    have hsq : ‖ρ - σ‖ ^ 2 = 2 := by
      rw [hdiff.frobenius_norm_sq_eq_re_trace_mul_self]
      have hexp : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by noncomm_ring
      rw [hexp, single_diag_mul_of_ne hij, single_diag_mul_of_ne hij.symm,
        single_diag_mul_self 0, single_diag_mul_self 1, sub_zero, sub_zero, trace_add,
        hρ.trace, hσ.trace]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (ρ - σ)), hsq]

/-- Strict non-vacuity witness for Quantum Pinsker on `Matrix (Fin 2) (Fin 2) ℂ`: comparing the
pure state `|0⟩⟨0|` against the maximally mixed state `(1/2) • 1` gives `‖ρ - σ‖^2 = 1/2` and
`0 < (1/2) * ‖ρ - σ‖^2 = 1/4 < log 2 = realRelativeEntropy ρ σ`. -/
theorem exists_strict_quantum_pinsker_fin2 :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
        0 < (1 / 2 : ℝ) * ‖ρ - σ‖ ^ 2 ∧
        (1 / 2 : ℝ) * ‖ρ - σ‖ ^ 2 < realRelativeEntropy ρ σ := by
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  set σ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_single_diag 0
  have hσ : σ.IsDensityMatrix := by
    simpa [σ] using (isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  have hσ_pos : σ.PosDef := by
    simpa [σ] using (posDef_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))
  have hdiff : (ρ - σ).IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  have hsq : ‖ρ - σ‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [hdiff.frobenius_norm_sq_eq_re_trace_mul_self]
    have hexp : (ρ - σ) * (ρ - σ) = ρ * ρ - (2⁻¹ : ℝ) • ρ - (2⁻¹ : ℝ) • ρ +
        (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ρ, σ, Matrix.mul_apply] <;> norm_num
    rw [hexp, single_diag_mul_self 0, trace_add, trace_sub, trace_sub, trace_smul, trace_smul,
      hρ.trace, trace_one, Fintype.card_fin]
    norm_num [Complex.real_smul]
  refine ⟨ρ, σ, hρ, hσ, hσ_pos, ?_, ?_⟩
  · rw [hsq]
    norm_num
  · have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ_pos.mulVec_injective]; exact bot_le
    have hrel : realRelativeEntropy ρ σ = Real.log 2 := by
      have heq := hρ.isHermitian.relativeEntropy_smul_one (c := (2⁻¹ : ℝ)) (by norm_num)
      rw [relativeEntropy_eq_coe_realRelativeEntropy hker, EReal.coe_eq_coe_iff, hρ.re_trace,
        mul_one, Real.log_inv] at heq
      have hS0 : ρ.vonNeumannEntropy = 0 := by
        apply le_antisymm _ hρ.vonNeumannEntropy_nonneg
        have hproj : ρ ^ 2 = ρ := by
          rw [sq]; exact single_diag_mul_self 0
        rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        have hev : hρ.isHermitian.eigenvalues i = 0 ∨ hρ.isHermitian.eigenvalues i = 1 := by
          have hv := hρ.isHermitian.mulVec_eigenvectorBasis i
          have hv2 : (ρ * ρ).mulVec (hρ.isHermitian.eigenvectorBasis i).ofLp =
              (hρ.isHermitian.eigenvalues i ^ 2) •
                (hρ.isHermitian.eigenvectorBasis i).ofLp := by
            rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, sq]
          rw [← sq, hproj, hv] at hv2
          have hne : (hρ.isHermitian.eigenvectorBasis i).ofLp ≠ 0 := by
            intro h0v
            have hn := hρ.isHermitian.eigenvectorBasis.orthonormal.1 i
            have hb0 : hρ.isHermitian.eigenvectorBasis i = 0 :=
              WithLp.ofLp_injective 2 (by simpa using h0v)
            rw [hb0, norm_zero] at hn
            exact zero_ne_one hn
          have hsq_ev : hρ.isHermitian.eigenvalues i ^ 2 = hρ.isHermitian.eigenvalues i :=
            (smul_left_injective ℝ hne hv2).symm
          rcases eq_or_ne (hρ.isHermitian.eigenvalues i) 0 with h | h
          · exact Or.inl h
          · right
            have hfac : hρ.isHermitian.eigenvalues i * (hρ.isHermitian.eigenvalues i - 1) = 0 := by
              linarith
            rcases mul_eq_zero.mp hfac with h0' | h1'
            · exact absurd h0' h
            · linarith
        rcases hev with h | h <;> simp [h]
      linarith
    rw [hsq, hrel]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith [(abs_le.mp h).2]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    linarith

end Witnesses

end Matrix
