module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Chain
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm
import TauCeti.LinearAlgebra.Matrix.MulVec.IntegralRecovery
import TauCeti.LinearAlgebra.Matrix.MulVec.LinearCombination
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution

/-!
# Stein's Discrete-Time Lyapunov Theorem and Spectral Characterizations

This module develops Stein's infinite series inverse and the full equivalence characterizing Schur
stability of real square matrices:

1. **Stein series and linear automorphism**: `Matrix.steinSeries` as the unconditionally convergent
   series $\sum_{k=0}^\infty (A^\top)^k Q A^k$ for Schur-stable `A`, solving and uniquely inverting
   `Matrix.steinLinearMap A` via `Matrix.IsSchurStable.steinLinearEquiv`, and preserving symmetry,
   positive semidefiniteness, Loewner dominance over `Q`, and positive definiteness.
2. **Five-way Stein discrete Lyapunov equivalence**: `Matrix.isSchurStable_tfae` and pairwise
   equivalences linking `Matrix.IsSchurStable`, complex eigenvalues inside the open unit disk
   (and `spectralRadius ℂ (A.map Complex.ofRealHom) < 1` when `[Nonempty n]`), exponential
   Euclidean (`PiLp 2` and dot-product) trajectory decay, unique positive-definite solvability of
   `steinLinearMap A P = Q` for every `Q.PosDef`, and existence of a positive-definite Stein pair.

## Main declarations

- `Matrix.steinSeries`, `Matrix.steinSeries_def`, `Matrix.IsSchurStable.summable_steinSeries`,
  `Matrix.IsSchurStable.hasSum_steinSeries`, `Matrix.IsSchurStable.steinLinearMap_steinSeries`,
  `Matrix.IsSchurStable.eq_steinSeries_of_steinLinearMap_eq`,
  `Matrix.IsSchurStable.steinLinearEquiv`, `Matrix.IsSchurStable.steinLinearEquiv_apply`,
  `Matrix.IsSchurStable.steinLinearEquiv_symm_apply`, `Matrix.IsSchurStable.isSymm_steinSeries`,
  `Matrix.IsSchurStable.posSemidef_steinSeries_sub_self`,
  `Matrix.IsSchurStable.posSemidef_steinSeries`, `Matrix.IsSchurStable.posDef_steinSeries`.
- `Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one`,
  `Matrix.isSchurStable_iff_spectralRadius_lt_one`,
  `Matrix.isSchurStable_iff_exists_mulVec_norm_bound`,
  `Matrix.isSchurStable_iff_exists_mulVec_sqrt_bound`,
  `Matrix.isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap`,
  `Matrix.isSchurStable_iff_exists_posDef_steinLinearMap`, `Matrix.isSchurStable_tfae`.

## References

* Debasish Chatterjee, Peter Hokayem, Federico Ramponi, John Lygeros, *On mean-square
  boundedness of stochastic linear systems with quantized observations*, arXiv:1103.4959 (2011)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### Stein's discrete-time Lyapunov theorem and spectral characterization -/

section SteinLyapunovHelpers

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n]

private lemma norm_toLp_two_eq_sqrt_dotProduct (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
  simpa [dotProduct, sq] using EuclideanSpace.norm_eq (WithLp.toLp 2 x)

private lemma norm_toLp_two_mulVec_le (B : Matrix n n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ ‖B‖ * ‖WithLp.toLp 2 x‖ := by
  have hrep : B * replicateCol Unit x = replicateCol Unit (B *ᵥ x) := by
    ext i u
    simp [mulVec, dotProduct, Matrix.mul_apply]
  rw [← frobenius_norm_replicateCol (ι := Unit) (B *ᵥ x),
    ← frobenius_norm_replicateCol (ι := Unit) x, ← hrep]
  exact frobenius_norm_mul B (replicateCol Unit x)

end SteinLyapunovHelpers

section SteinLyapunov

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Infinite **Stein series** $\sum_{k=0}^\infty (A^\top)^k Q A^k$ associated with `A` and `Q`.
Converges unconditionally and inverts `steinLinearMap A` whenever `A.IsSchurStable`. -/
noncomputable def steinSeries (A Q : Matrix n n ℝ) : Matrix n n ℝ :=
  ∑' k : ℕ, (Aᵀ ^ k) * Q * (A ^ k)

/-- Definitional unfolding of `Matrix.steinSeries A Q`. -/
theorem steinSeries_def (A Q : Matrix n n ℝ) :
    steinSeries A Q = ∑' k : ℕ, (Aᵀ ^ k) * Q * (A ^ k) := rfl

/-- (1) $\Rightarrow$ (2) in Stein's theorem: if `A` is Schur stable, every complex eigenvalue of
`A.map Complex.ofRealHom` lies strictly inside the open unit disk. -/
private lemma forall_mem_spectrum_norm_lt_one_of_isSchurStable {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) :
    ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1 := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hAv⟩ := hμ
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  have hpow : ∀ k : ℕ, (Aℂ ^ k) *ᵥ v = (μ ^ k) • v := pow_mulVec_eq_pow_smul hAv
  obtain ⟨i, hi⟩ : ∃ i : n, v i ≠ 0 := Function.ne_iff.mp hv_ne
  have hAℂ_tendsto : Tendsto (fun k : ℕ ↦ Aℂ ^ k) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ M.map Complex.ofRealHom) :=
      continuous_id.matrix_map Complex.continuous_ofReal
    exact ((hcont.tendsto 0).comp (isSchurStable_iff.mp hA)).congr fun k ↦ by
      simpa [Aℂ] using map_pow Complex.ofRealHom.mapMatrix A k
  have hv_tendsto : Tendsto (fun k : ℕ ↦ ((Aℂ ^ k) *ᵥ v) i) atTop (𝓝 0) := by
    have hcont_eval : Continuous (fun M : Matrix n n ℂ ↦ (M *ᵥ v) i) := by fun_prop
    have hlim := (hcont_eval.tendsto 0).comp hAℂ_tendsto
    rwa [zero_mulVec, Pi.zero_apply] at hlim
  have hμ_tendsto : Tendsto (fun k : ℕ ↦ μ ^ k * v i) atTop (𝓝 0) :=
    hv_tendsto.congr fun k ↦ by simp [hpow k]
  have hμ_pow : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (𝓝 0) := by
    simpa [hi] using hμ_tendsto.mul_const (v i)⁻¹
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hμ_pow

/-- (2) $\Rightarrow$ exponential Frobenius-norm contraction via Gelfand's spectral radius
formula. -/
private lemma exists_frobenius_pow_bound_of_forall_mem_spectrum_norm_lt_one {A : Matrix n n ℝ}
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := by
  by_cases hne : Nonempty n
  · let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
    have hlt : spectralRadius ℂ Aℂ < (1 : NNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt Aℂ (r := 1) fun μ hμ ↦ mod_cast hspec μ hμ
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hgr : gelfandRadius Aℂ < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    have hgr0 : 0 ≤ gelfandRadius Aℂ := gelfandRadius_nonneg Aℂ
    let γ : ℝ := (gelfandRadius Aℂ + 1) / 2
    have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> (dsimp [γ]; linarith)
    have hγ_gt : gelfandRadius Aℂ < γ := by dsimp [γ]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Aℂ hγ_gt
    refine ⟨C, hC, γ, hγ_mem, fun k ↦ ?_⟩
    have hmap : Aℂ ^ k = (A ^ k).map Complex.ofRealHom := by
      simpa [Aℂ] using (map_pow Complex.ofRealHom.mapMatrix A k).symm
    have hnorm : ‖Aℂ ^ k‖ = ‖A ^ k‖ := by
      rw [hmap]
      exact frobenius_norm_map_eq (A ^ k) Complex.ofRealHom Complex.norm_real
    exact hnorm ▸ hpow k
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    have hzero : A ^ k = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

/-- (3) $\Rightarrow$ exponential Frobenius-norm contraction. -/
private lemma exists_frobenius_pow_bound_of_mulVec_norm_bound {A : Matrix n n ℝ} {M γ : ℝ}
    (hM : 0 < M) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ (k : ℕ) (x : n → ℝ),
      ‖WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ ≤ M * γ ^ k * ‖WithLp.toLp 2 x‖) :
    ∃ C > 0, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := by
  let C : ℝ := (Fintype.card n + 1 : ℝ) * M
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  have hentry : ∀ i j : n, ‖(A ^ k) i j‖ ≤ M * γ ^ k := fun i j ↦ by
    let ej : n → ℝ := Pi.single j 1
    have hej_norm : ‖WithLp.toLp 2 ej‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]; simp [ej, Pi.single_apply]
    have hcol : (A ^ k) *ᵥ ej = fun a ↦ (A ^ k) a j := by ext a; simp [ej]
    have hij_le : ‖(A ^ k) i j‖ ≤ ‖WithLp.toLp 2 ((A ^ k) *ᵥ ej)‖ := by
      simpa [hcol] using PiLp.norm_apply_le (WithLp.toLp 2 ((A ^ k) *ᵥ ej)) i
    exact hij_le.trans ((hbound k ej).trans_eq (by rw [hej_norm, mul_one]))
  have hγ_nonneg : 0 ≤ M * γ ^ k := by have := hγ.1; positivity
  have hsq : ‖A ^ k‖ ^ 2 ≤ ((Fintype.card n : ℝ) * (M * γ ^ k)) ^ 2 := by
    have hfn : ‖A ^ k‖ ^ 2 = ∑ i : n, ∑ j : n, ‖(A ^ k) i j‖ ^ 2 := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    rw [hfn]
    calc (∑ i : n, ∑ j : n, ‖(A ^ k) i j‖ ^ 2)
        ≤ ∑ _i : n, ∑ _j : n, (M * γ ^ k) ^ 2 := by gcongr with i _ j _; exact hentry i j
      _ = (Fintype.card n : ℝ) * (Fintype.card n : ℝ) * (M * γ ^ k) ^ 2 := by simp [mul_assoc]
      _ ≤ ((Fintype.card n : ℝ) * (M * γ ^ k)) ^ 2 := by nlinarith [sq_nonneg (M * γ ^ k)]
  calc ‖A ^ k‖
      ≤ (Fintype.card n : ℝ) * (M * γ ^ k) := le_of_sq_le_sq hsq (by positivity)
    _ ≤ ((Fintype.card n : ℝ) + 1) * (M * γ ^ k) := by nlinarith
    _ = C * γ ^ k := by dsimp [C]; ring

private lemma IsSchurStable.exists_frobenius_pow_bound {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k :=
  exists_frobenius_pow_bound_of_forall_mem_spectrum_norm_lt_one
    (forall_mem_spectrum_norm_lt_one_of_isSchurStable hA)

/-- For any Schur-stable matrix `A` and any `Q : Matrix n n ℝ`, the Stein series summands
`(Aᵀ ^ k) * Q * (A ^ k)` are summable. -/
theorem IsSchurStable.summable_steinSeries {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (Q : Matrix n n ℝ) :
    Summable (fun k : ℕ ↦ (Aᵀ ^ k) * Q * (A ^ k)) := by
  obtain ⟨C, hC, γ, hγ, hpow⟩ := hA.exists_frobenius_pow_bound
  have hγ0 : 0 ≤ γ := hγ.1.le
  have hg : Summable (fun k : ℕ ↦ (C ^ 2 * ‖Q‖) * (γ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg γ) (by nlinarith [hγ.1, hγ.2])).mul_left _
  refine Summable.of_norm_bounded hg fun k ↦ ?_
  have hAt : Aᵀ ^ k = (A ^ k)ᵀ := (transpose_pow A k).symm
  calc ‖(Aᵀ ^ k) * Q * (A ^ k)‖
      ≤ ‖(Aᵀ ^ k) * Q‖ * ‖A ^ k‖ := frobenius_norm_mul _ _
    _ ≤ ‖Aᵀ ^ k‖ * ‖Q‖ * ‖A ^ k‖ := by gcongr; exact frobenius_norm_mul _ _
    _ = ‖A ^ k‖ * ‖Q‖ * ‖A ^ k‖ := by rw [hAt, frobenius_norm_transpose]
    _ ≤ (C * γ ^ k) * ‖Q‖ * (C * γ ^ k) := by
        have hCk : 0 ≤ C * γ ^ k := by positivity
        gcongr <;> exact hpow k
    _ = (C ^ 2 * ‖Q‖) * (γ ^ 2) ^ k := by ring

/-- `HasSum` convergence of `(Aᵀ ^ k) * Q * (A ^ k)` to `steinSeries A Q` when
`A.IsSchurStable`. -/
theorem IsSchurStable.hasSum_steinSeries {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (Q : Matrix n n ℝ) :
    HasSum (fun k : ℕ ↦ (Aᵀ ^ k) * Q * (A ^ k)) (steinSeries A Q) :=
  (hA.summable_steinSeries Q).hasSum

private lemma IsSchurStable.tendsto_conj_pow_zero {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (P : Matrix n n ℝ) :
    Tendsto (fun N : ℕ ↦ (Aᵀ ^ N) * P * (A ^ N)) atTop (𝓝 0) := by
  have hAt := hA.transpose
  rw [isSchurStable_iff] at hA hAt
  simpa using (hAt.mul_const P).mul hA

/-- `steinSeries A Q` solves Stein's discrete-time Lyapunov equation `steinLinearMap A P = Q`
whenever `A` is Schur stable. -/
theorem IsSchurStable.steinLinearMap_steinSeries {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (Q : Matrix n n ℝ) :
    steinLinearMap A (steinSeries A Q) = Q := by
  have hpartial := (hA.hasSum_steinSeries Q).tendsto_sum_nat
  have hcont : Continuous (steinLinearMap A) := LinearMap.continuous_of_finiteDimensional _
  have hL :
      Tendsto
        (fun N : ℕ ↦ steinLinearMap A (∑ k ∈ Finset.range N, (Aᵀ ^ k) * Q * (A ^ k)))
        atTop (𝓝 (steinLinearMap A (steinSeries A Q))) :=
    (hcont.tendsto _).comp hpartial
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ((Aᵀ ^ k) * Q * (A ^ k) - (Aᵀ ^ (k + 1)) * Q * (A ^ (k + 1)))) =
        Q - (Aᵀ ^ N) * Q * (A ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      abel
  have htele' : ∀ N : ℕ,
      steinLinearMap A (∑ k ∈ Finset.range N, (Aᵀ ^ k) * Q * (A ^ k)) =
        Q - (Aᵀ ^ N) * Q * (A ^ N) := by
    intro N
    rw [map_sum, ← htele N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [steinLinearMap_apply]
    congr 1
    rw [pow_succ' (Aᵀ) k, pow_succ A k]
    simp only [Matrix.mul_assoc]
  have hrhs : Tendsto (fun N : ℕ ↦ Q - (Aᵀ ^ N) * Q * (A ^ N)) atTop (𝓝 Q) := by
    simpa using tendsto_const_nhds.sub (hA.tendsto_conj_pow_zero Q)
  exact tendsto_nhds_unique (hL.congr htele') hrhs

/-- Uniqueness of Stein solutions under `A.IsSchurStable`: if `steinLinearMap A P = Q`, then
`P = steinSeries A Q`. -/
theorem IsSchurStable.eq_steinSeries_of_steinLinearMap_eq {A P Q : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hPQ : steinLinearMap A P = Q) :
    P = steinSeries A Q := by
  have hpartial := (hA.hasSum_steinSeries Q).tendsto_sum_nat
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (Aᵀ ^ k) * Q * (A ^ k)) = P - (Aᵀ ^ N) * P * (A ^ N) :=
    fun N ↦ by simpa [hPQ] using sum_conj_steinLinearMap A P N
  have hrhs : Tendsto (fun N : ℕ ↦ P - (Aᵀ ^ N) * P * (A ^ N)) atTop (𝓝 P) := by
    simpa using tendsto_const_nhds.sub (hA.tendsto_conj_pow_zero P)
  exact tendsto_nhds_unique hrhs (hpartial.congr htele)

/-- When `A` is Schur stable, `steinLinearMap A` upgrades to an explicit `ℝ`-linear automorphism
of `Matrix n n ℝ` with inverse `steinSeries A`. -/
noncomputable def IsSchurStable.steinLinearEquiv {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ where
  toLinearMap := steinLinearMap A
  invFun := steinSeries A
  left_inv _ := (hA.eq_steinSeries_of_steinLinearMap_eq rfl).symm
  right_inv Q := hA.steinLinearMap_steinSeries Q

/-- Forward application of `IsSchurStable.steinLinearEquiv` agrees with `steinLinearMap A`. -/
@[simp]
theorem IsSchurStable.steinLinearEquiv_apply {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (P : Matrix n n ℝ) :
    hA.steinLinearEquiv P = steinLinearMap A P := rfl

/-- Inverse application of `IsSchurStable.steinLinearEquiv` agrees with `steinSeries A`. -/
@[simp]
theorem IsSchurStable.steinLinearEquiv_symm_apply {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (Q : Matrix n n ℝ) :
    hA.steinLinearEquiv.symm Q = steinSeries A Q := rfl

/-- `steinSeries A Q` preserves symmetry whenever `A` is Schur stable. -/
theorem IsSchurStable.isSymm_steinSeries {A Q : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hQ : Q.IsSymm) :
    (steinSeries A Q).IsSymm := by
  refine isHermitian_iff_isSymm.mp ((hA.hasSum_steinSeries Q).isSelfAdjoint fun k ↦ ?_)
  refine isHermitian_iff_isSymm.mpr ?_
  rw [IsSymm, transpose_mul, transpose_mul, ← transpose_pow, transpose_transpose, hQ.eq,
    Matrix.mul_assoc]

/-- If `A` is Schur stable and `Q` is positive semidefinite, then `steinSeries A Q - Q` is positive
semidefinite (so `steinSeries A Q ≥ Q ≥ 0` in the Loewner order). -/
theorem IsSchurStable.posSemidef_steinSeries_sub_self {A Q : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hQ : Q.PosSemidef) :
    (steinSeries A Q - Q).PosSemidef := by
  have hpartial := (hA.hasSum_steinSeries Q).tendsto_sum_nat
  have hlim :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), (Aᵀ ^ k) * Q * (A ^ k)) - Q)
        atTop (𝓝 (steinSeries A Q - Q)) :=
    (hpartial.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  rw [Finset.sum_range_succ', pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one,
    add_sub_cancel_right]
  refine posSemidef_sum (Finset.range N) fun k _ ↦ ?_
  have hterm : (Aᵀ ^ (k + 1)) * Q * (A ^ (k + 1)) = (A ^ (k + 1))ᴴ * Q * (A ^ (k + 1)) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_pow]
  rw [hterm]
  exact hQ.conjTranspose_mul_mul_same (A ^ (k + 1))

/-- If `A` is Schur stable and `Q` is positive semidefinite, then `steinSeries A Q` is positive
semidefinite. -/
theorem IsSchurStable.posSemidef_steinSeries {A Q : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hQ : Q.PosSemidef) :
    (steinSeries A Q).PosSemidef :=
  add_sub_cancel Q (steinSeries A Q) ▸ hQ.add (hA.posSemidef_steinSeries_sub_self hQ)

/-- If `A` is Schur stable and `Q` is positive definite, then `steinSeries A Q` is positive
definite. -/
theorem IsSchurStable.posDef_steinSeries {A Q : Matrix n n ℝ} (hA : A.IsSchurStable)
    (hQ : Q.PosDef) :
    (steinSeries A Q).PosDef :=
  posDef_of_posDef_of_posSemidef_sub hQ (hA.posSemidef_steinSeries_sub_self hQ.posSemidef)

/-- (5) $\Rightarrow$ (1) in Stein's theorem: existence of positive definite `P, Q` solving
`steinLinearMap A P = Q` implies `A.IsSchurStable`. -/
private lemma isSchurStable_of_exists_posDef_steinLinearMap {A : Matrix n n ℝ}
    (h : ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ steinLinearMap A P = Q) :
    A.IsSchurStable := by
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := h
    have hnorm_sq :
        ∀ x : n → ℝ, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x :=
      fun x ↦ by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
    obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ :=
      TauCeti.exists_uniform_quadratic_bounds
        (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
    obtain ⟨μ, _, hμ_pos, _, hQ_bds⟩ :=
      TauCeti.exists_uniform_quadratic_bounds
        (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
    have hα : ∀ x : n → ℝ, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) := fun x ↦ by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).1
    have hβ : ∀ x : n → ℝ, x ⬝ᵥ (P *ᵥ x) ≤ β * (x ⬝ᵥ x) := fun x ↦ by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).2
    have hμ : ∀ x : n → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := fun x ↦ by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hQ_bds () (WithLp.toLp 2 x)).1
    let r : ℝ := 1 - μ / β
    have hstep : ∀ y : n → ℝ,
        (A *ᵥ y) ⬝ᵥ (P *ᵥ (A *ᵥ y)) ≤ r * (y ⬝ᵥ (P *ᵥ y)) := by
      intro y
      have hdiff := dotProduct_steinLinearMap_mulVec A P y
      rw [hPQ] at hdiff
      have hyQ := hμ y
      have hmul := mul_le_mul_of_nonneg_left (hβ y) (div_nonneg hμ_pos.le hβ_pos.le)
      have hcancel : (μ / β) * (β * (y ⬝ᵥ y)) = μ * (y ⬝ᵥ y) := by
        field_simp [hβ_pos.ne']
      rw [hcancel] at hmul
      dsimp only [r]
      linarith
    have hr_nonneg : 0 ≤ r := by
      let e : n → ℝ := Pi.single i₀ 1
      have h0 : 0 ≤ (A *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ e)) := by
        simpa using hP.posSemidef.dotProduct_mulVec_nonneg (A *ᵥ e)
      have he_pos : 0 < e ⬝ᵥ (P *ᵥ e) := by
        simpa using hP.dotProduct_mulVec_pos
          (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congr_fun h0 i₀))
      exact nonneg_of_mul_nonneg_left (h0.trans (hstep e)) he_pos
    have hr_lt_one : r < 1 := by dsimp only [r]; linarith [div_pos hμ_pos hβ_pos]
    have horbit : ∀ (k : ℕ) (x₀ : n → ℝ),
        ((A ^ k) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((A ^ k) *ᵥ x₀)) ≤
          r ^ k * (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
      intro k x₀
      induction k with
      | zero => simp
      | succ k ih =>
        have hnext : (A ^ (k + 1)) *ᵥ x₀ = A *ᵥ ((A ^ k) *ᵥ x₀) := by
          rw [pow_succ', mulVec_mulVec]
        rw [hnext, pow_succ']
        calc (A *ᵥ ((A ^ k) *ᵥ x₀)) ⬝ᵥ (P *ᵥ (A *ᵥ ((A ^ k) *ᵥ x₀)))
            ≤ r * (((A ^ k) *ᵥ x₀) ⬝ᵥ (P *ᵥ ((A ^ k) *ᵥ x₀))) := hstep _
          _ ≤ r * (r ^ k * (x₀ ⬝ᵥ (P *ᵥ x₀))) := mul_le_mul_of_nonneg_left ih hr_nonneg
          _ = (r * r ^ k) * (x₀ ⬝ᵥ (P *ᵥ x₀)) := (mul_assoc _ _ _).symm
    have hvec_tendsto :
        ∀ x₀ : n → ℝ, Tendsto (fun k : ℕ ↦ (A ^ k) *ᵥ x₀) atTop (𝓝 0) := by
      intro x₀
      let c₀ : ℝ := (β / α) * (x₀ ⬝ᵥ x₀)
      have hdot_le : ∀ k : ℕ,
          ((A ^ k) *ᵥ x₀) ⬝ᵥ ((A ^ k) *ᵥ x₀) ≤ c₀ * r ^ k := fun k ↦ by
        let xk : n → ℝ := (A ^ k) *ᵥ x₀
        have hhigh := (horbit k x₀).trans
          (mul_le_mul_of_nonneg_left (hβ x₀) (pow_nonneg hr_nonneg k))
        have hcomb : α * (xk ⬝ᵥ xk) ≤ r ^ k * (β * (x₀ ⬝ᵥ x₀)) :=
          (hα xk).trans hhigh
        have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hα_pos.le)
        have hleft : α⁻¹ * (α * (xk ⬝ᵥ xk)) = xk ⬝ᵥ xk := by field_simp [hα_pos.ne']
        have hright : α⁻¹ * (r ^ k * (β * (x₀ ⬝ᵥ x₀))) = c₀ * r ^ k := by
          dsimp only [c₀]; field_simp [hα_pos.ne']
        rwa [hleft, hright] at hdiv
      rw [tendsto_pi_nhds]
      intro i
      have hrhs_tendsto : Tendsto (fun k : ℕ ↦ c₀ * r ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).const_mul c₀
      have hsq_tendsto : Tendsto (fun k : ℕ ↦ (((A ^ k) *ᵥ x₀) i) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hrhs_tendsto
        have hi_le : (((A ^ k) *ᵥ x₀) i) ^ 2 ≤
            ((A ^ k) *ᵥ x₀) ⬝ᵥ ((A ^ k) *ᵥ x₀) := by
          simp only [dotProduct, sq]
          exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
        exact hi_le.trans (hdot_le k)
      have hsqrt : Tendsto (fun k : ℕ ↦ √((((A ^ k) *ᵥ x₀) i) ^ 2)) atTop (𝓝 √0) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
      have habs : Tendsto (fun k : ℕ ↦ |((A ^ k) *ᵥ x₀) i|) atTop (𝓝 0) := by
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs _
      simpa [Pi.zero_apply] using
        (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs))
    rw [isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hcol := tendsto_pi_nhds.mp (hvec_tendsto (Pi.single j 1)) i
    simpa using hcol.congr fun k ↦ by simp
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact isSchurStable_of_isEmpty A

/-- **Spectral characterization of Schur stability**: `A` is Schur stable if and only if every
complex eigenvalue of `A.map Complex.ofRealHom` has modulus strictly less than `1`. -/
theorem isSchurStable_iff_forall_mem_spectrum_norm_lt_one {A : Matrix n n ℝ} :
    A.IsSchurStable ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1 := by
  refine ⟨forall_mem_spectrum_norm_lt_one_of_isSchurStable, fun hspec ↦ ?_⟩
  obtain ⟨C, _, γ, hγ, hpow⟩ :=
    exists_frobenius_pow_bound_of_forall_mem_spectrum_norm_lt_one hspec
  rw [isSchurStable_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C

/-- **Complex spectral radius characterization of Schur stability** (for nonempty `n`): `A` is
Schur stable if and only if `spectralRadius ℂ (A.map Complex.ofRealHom) < 1`. -/
theorem isSchurStable_iff_spectralRadius_lt_one [Nonempty n] {A : Matrix n n ℝ} :
    A.IsSchurStable ↔ spectralRadius ℂ (A.map Complex.ofRealHom) < 1 := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine ⟨fun h ↦ ?_, fun h μ hμ ↦ ?_⟩
  · simpa using spectrum.spectralRadius_lt_of_forall_lt (A.map Complex.ofRealHom) (r := 1)
      fun μ hμ ↦ mod_cast h μ hμ
  · by_contra! hle
    exact hμ (spectrum.mem_resolventSet_of_spectralRadius_lt
      (h.trans_le (by rw [eNorm_eq_nnNorm]; exact_mod_cast hle)))

/-- **Euclidean `PiLp 2` norm contraction characterization of Schur stability**: `A` is Schur
stable if and only if there exist `M > 0` and `γ ∈ (0, 1)` such that
`‖WithLp.toLp 2 (A ^ k *ᵥ x)‖ ≤ M * γ ^ k * ‖WithLp.toLp 2 x‖` for all `k` and `x`. -/
theorem isSchurStable_iff_exists_mulVec_norm_bound {A : Matrix n n ℝ} :
    A.IsSchurStable ↔
      ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (k : ℕ) (x : n → ℝ),
          ‖WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ ≤ M * γ ^ k * ‖WithLp.toLp 2 x‖ := by
  refine ⟨fun hA ↦ ?_, fun ⟨M, hM, γ, hγ, hbound⟩ ↦ ?_⟩
  · obtain ⟨C, hC, γ, hγ, hpow⟩ := hA.exists_frobenius_pow_bound
    exact ⟨C, hC, γ, hγ, fun k x ↦
      (norm_toLp_two_mulVec_le (A ^ k) x).trans
        (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _))⟩
  · obtain ⟨C, _, hpow⟩ := exists_frobenius_pow_bound_of_mulVec_norm_bound hM hγ hbound
    rw [isSchurStable_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C

/-- **Dot-product Euclidean contraction characterization of Schur stability**: `A` is Schur
stable iff there exist `M > 0` and `γ ∈ (0, 1)` satisfying
`√(((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x)) ≤ M * γ ^ k * √(x ⬝ᵥ x)`. -/
theorem isSchurStable_iff_exists_mulVec_sqrt_bound {A : Matrix n n ℝ} :
    A.IsSchurStable ↔
      ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (k : ℕ) (x : n → ℝ),
          √(((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x)) ≤ M * γ ^ k * √(x ⬝ᵥ x) := by
  simp_rw [← norm_toLp_two_eq_sqrt_dotProduct]
  exact isSchurStable_iff_exists_mulVec_norm_bound

/-- **Universal positive-definite Stein solvability characterization of Schur stability**: `A` is
Schur stable if and only if for every positive definite `Q : Matrix n n ℝ`, there exists a unique
`P : Matrix n n ℝ` solving `steinLinearMap A P = Q` with `P.PosDef`. -/
theorem isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap {A : Matrix n n ℝ} :
    A.IsSchurStable ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef →
        ∃! P : Matrix n n ℝ, steinLinearMap A P = Q ∧ P.PosDef := by
  refine ⟨fun hA Q hQ ↦ ?_, fun hall ↦ ?_⟩
  · refine ⟨steinSeries A Q,
      ⟨hA.steinLinearMap_steinSeries Q, hA.posDef_steinSeries hQ⟩, ?_⟩
    rintro P ⟨hPQ, -⟩
    exact hA.eq_steinSeries_of_steinLinearMap_eq hPQ
  · obtain ⟨P, ⟨hP1, hP_pos⟩, -⟩ := hall 1 PosDef.one
    exact isSchurStable_of_exists_posDef_steinLinearMap ⟨P, 1, hP_pos, PosDef.one, hP1⟩

/-- **Existential Stein Lyapunov characterization of Schur stability**: `A` is Schur stable if and
only if there exist positive definite `P, Q : Matrix n n ℝ` with `steinLinearMap A P = Q`. -/
theorem isSchurStable_iff_exists_posDef_steinLinearMap {A : Matrix n n ℝ} :
    A.IsSchurStable ↔
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ steinLinearMap A P = Q := by
  refine ⟨fun hA ↦ ⟨steinSeries A 1, 1, hA.posDef_steinSeries PosDef.one, PosDef.one,
    hA.steinLinearMap_steinSeries 1⟩, isSchurStable_of_exists_posDef_steinLinearMap⟩

/-- **Stein's discrete-time Lyapunov theorem (5-way `List.TFAE`)**: for any `A : Matrix n n ℝ`,
the following are equivalent:
1. `A.IsSchurStable`;
2. `∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1`;
3. `∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x : n → ℝ),
     √(((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x)) ≤ M * γ ^ k * √(x ⬝ᵥ x)`;
4. `∀ Q : Matrix n n ℝ, Q.PosDef →
     ∃! P : Matrix n n ℝ, steinLinearMap A P = Q ∧ P.PosDef`;
5. `∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ steinLinearMap A P = Q`. -/
theorem isSchurStable_tfae (A : Matrix n n ℝ) :
    List.TFAE [
      A.IsSchurStable,
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1,
      ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (k : ℕ) (x : n → ℝ),
          √(((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x)) ≤ M * γ ^ k * √(x ⬝ᵥ x),
      ∀ Q : Matrix n n ℝ, Q.PosDef →
        ∃! P : Matrix n n ℝ, steinLinearMap A P = Q ∧ P.PosDef,
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ steinLinearMap A P = Q] := by
  tfae_have 1 ↔ 2 := isSchurStable_iff_forall_mem_spectrum_norm_lt_one
  tfae_have 1 ↔ 3 := isSchurStable_iff_exists_mulVec_sqrt_bound
  tfae_have 1 ↔ 4 := isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap
  tfae_have 1 ↔ 5 := isSchurStable_iff_exists_posDef_steinLinearMap
  tfae_finish

end SteinLyapunov

end Matrix
