module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Norm-to-Spectral-Radius Bridges and Real/Complex Convergence Equivalences

This module establishes finite-dimensional operator-norm, matrix-norm, and vector-norm bridges to
`spectralRadius ℂ` and global convergence of linear stationary and affine fixed-point iterations
extending `PaperLib.NumericalAnalysis.LinearAlgebra.Splitting`:

1. **Concrete operator and Frobenius norm bridges**:
   `Matrix.spectralRadius_lt_one_of_linfty_opNorm_lt_one`,
   `Matrix.linfty_opNorm_map_ofReal`,
   `Matrix.spectralRadius_map_ofReal_lt_one_of_linfty_opNorm_lt_one`,
   `Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_of_linfty_opNorm_lt_one`,
   `Matrix.spectralRadius_lt_one_of_l2_opNorm_lt_one`,
   `Matrix.spectralRadius_lt_one_of_frobenius_norm_lt_one`, plus nilpotent/trace spectral criteria
   `Matrix.spectralRadius_eq_zero_of_pow_eq_zero` and
   `Matrix.pos_spectralRadius_of_trace_ne_zero`.
2. **Real Oldenburger and affine fixed-point equivalences**:
   `Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one_real`,
   `Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one_real`,
   `Matrix.forall_tendsto_affine_iterate_iff_spectralRadius_lt_one`, and
   `Matrix.forall_tendsto_affine_iterate_iff_spectralRadius_lt_one_real`.
3. **General consistent matrix norms and compatible vector norms**:
   `Matrix.spectralRadius_map_ofReal_lt_one_of_submultiplicative_norm`,
   `Matrix.spectralRadius_map_ofReal_lt_one_of_compatible_vector_norm`, and the `2 × 2` diagonally
   weighted `ℓ_∞` witness `Matrix.spectralRadius_weighted_linfty_norm_witness`.

## Main declarations

- `Matrix.spectralRadius_lt_one_of_linfty_opNorm_lt_one`, `Matrix.linfty_opNorm_map_ofReal`,
  `Matrix.spectralRadius_map_ofReal_lt_one_of_linfty_opNorm_lt_one`,
  `Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_of_linfty_opNorm_lt_one`,
  `Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one_real`,
  `Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one_real`,
  `Matrix.forall_tendsto_affine_iterate_iff_spectralRadius_lt_one`,
  `Matrix.forall_tendsto_affine_iterate_iff_spectralRadius_lt_one_real`,
  `Matrix.spectralRadius_lt_one_of_l2_opNorm_lt_one`,
  `Matrix.spectralRadius_lt_one_of_frobenius_norm_lt_one`,
  `Matrix.spectralRadius_eq_zero_of_pow_eq_zero`, `Matrix.pos_spectralRadius_of_trace_ne_zero`.
- `Matrix.spectralRadius_map_ofReal_lt_one_of_submultiplicative_norm`,
  `Matrix.spectralRadius_map_ofReal_lt_one_of_compatible_vector_norm`,
  `Matrix.spectralRadius_weighted_linfty_norm_witness`.

## References

* Yingxi Miao, Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method
  for Micromagnetics Simulations*, arXiv:2606.28113 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial
open scoped NNReal ENNReal Topology ComplexOrder

namespace Matrix

/-! ### 1. Operator-norm bounds, real Oldenburger, and affine convergence bridges -/

section SpectralNormBridges

section DecidableBridges

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma exists_eigenvector_of_mem_spectrum' {T : Matrix I I ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) : ∃ v : I → ℂ, v ≠ 0 ∧ T *ᵥ v = μ • v := by
  have hroot : T.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [eval_charpoly, show scalar I μ - T = -(T - μ • 1) by
    ext i j; by_cases hij : i = j <;> simp [hij], det_neg, mul_eq_zero] at hroot
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

section OperatorNormBridge

open scoped Matrix.Norms.Operator

/-- If `‖T‖ < 1` in the `ℓ_∞` operator norm (`Matrix.Norms.Operator`), then
`spectralRadius ℂ T < 1`. -/
theorem spectralRadius_lt_one_of_linfty_opNorm_lt_one {T : Matrix I I ℂ} (hT : ‖T‖ < 1) :
    spectralRadius ℂ T < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · rw [spectralRadius_eq_of_unital]
    refine (iSup₂_le fun μ hμ ↦ ?_).trans_lt (ENNReal.coe_lt_one_iff.mpr (show ‖T‖₊ < 1 from hT))
    obtain ⟨v, hv_ne, hTv⟩ := exists_eigenvector_of_mem_spectrum' hμ
    have hmul : ‖μ‖ * ‖v‖ ≤ ‖T‖ * ‖v‖ := by
      calc ‖μ‖ * ‖v‖ = ‖μ • v‖ := (norm_smul μ v).symm
        _ = ‖T *ᵥ v‖ := by rw [hTv]
        _ ≤ ‖T‖ * ‖v‖ := linfty_opNorm_mulVec T v
    exact_mod_cast le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hv_ne)

/-- Embedding a real matrix into `ℂ` via `Complex.ofReal` preserves its `ℓ_∞` operator norm. -/
theorem linfty_opNorm_map_ofReal (T : Matrix I I ℝ) : ‖T.map Complex.ofReal‖ = ‖T‖ := by
  simp only [linfty_opNorm_def, Matrix.map_apply, Complex.nnNorm_real]

/-- If `‖T‖ < 1` for a real matrix `T` in `Matrix.Norms.Operator`, then
`spectralRadius ℂ (T.map Complex.ofReal) < 1`. -/
theorem spectralRadius_map_ofReal_lt_one_of_linfty_opNorm_lt_one {T : Matrix I I ℝ} (hT : ‖T‖ < 1) :
    spectralRadius ℂ (T.map Complex.ofReal) < 1 :=
  spectralRadius_lt_one_of_linfty_opNorm_lt_one (by rwa [linfty_opNorm_map_ofReal])

/-- If `‖T‖ < 1` for `T : Matrix I I ℝ` in `Matrix.Norms.Operator`, then `(T ^ k) *ᵥ v → 0`
for every `v : I → ℝ`. -/
theorem forall_tendsto_pow_mulVec_atTop_nhds_zero_of_linfty_opNorm_lt_one {T : Matrix I I ℝ}
    (hT : ‖T‖ < 1) : ∀ v : I → ℝ, Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v) atTop (nhds 0) := by
  intro v; rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
  have hle : ∀ m : ℕ, ‖(T ^ (m + 1)) *ᵥ v‖ ≤ ‖T‖ ^ (m + 1) * ‖v‖ := fun m ↦
    (linfty_opNorm_mulVec _ v).trans (mul_le_mul_of_nonneg_right
      (norm_pow_le' T (Nat.succ_pos m)) (norm_nonneg v))
  have hzero : Tendsto (fun m : ℕ ↦ ‖T‖ ^ (m + 1) * ‖v‖) atTop (nhds 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT)).mul_const ‖v‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ norm_nonneg _) hle

end OperatorNormBridge

private lemma map_ofReal_pow (T : Matrix I I ℝ) (k : ℕ) :
    (T.map Complex.ofReal) ^ k = (T ^ k).map Complex.ofReal :=
  (Complex.ofRealHom.mapMatrix.map_pow T k).symm

omit [DecidableEq I] in
private lemma map_ofReal_mulVec (T : Matrix I I ℝ) (v : I → ℝ) :
    T.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) = fun i ↦ ((T *ᵥ v) i : ℂ) := by
  ext i; simp [mulVec, dotProduct]

/-- **Real Oldenburger matrix-power equivalence**: for `T : Matrix I I ℝ`, `(T ^ k) *ᵥ v → 0`
for all `v : I → ℝ` if and only if `spectralRadius ℂ (T.map Complex.ofReal) < 1`. -/
theorem forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one_real
    (T : Matrix I I ℝ) :
    (∀ v : I → ℝ, Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v) atTop (nhds 0)) ↔
      spectralRadius ℂ (T.map Complex.ofReal) < 1 := by
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  refine ⟨fun hreal w ↦ ?_, fun hcplx v ↦ ?_⟩
  · let wre : I → ℝ := fun i ↦ (w i).re; let wim : I → ℝ := fun i ↦ (w i).im
    have hw : w = (fun i ↦ (wre i : ℂ)) + Complex.I • (fun i ↦ (wim i : ℂ)) := by
      ext i; apply Complex.ext <;> simp [wre, wim]
    have hpow_w : ∀ k : ℕ, (T.map Complex.ofReal ^ k) *ᵥ w =
        (fun i ↦ (((T ^ k) *ᵥ wre) i : ℂ)) + Complex.I • (fun i ↦ (((T ^ k) *ᵥ wim) i : ℂ)) :=
      fun k ↦ by
        rw [hw, mulVec_add, mulVec_smul, map_ofReal_pow, map_ofReal_mulVec, map_ofReal_mulVec]
    simp_rw [hpow_w]
    have hre : Tendsto (fun k : ℕ ↦ fun i : I ↦ (((T ^ k) *ᵥ wre) i : ℂ)) atTop (nhds 0) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_pi_nhds.mp (hreal wre)) i)
    have him : Tendsto (fun k : ℕ ↦ Complex.I • fun i : I ↦ (((T ^ k) *ᵥ wim) i : ℂ))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ fun i : I ↦ (((T ^ k) *ᵥ wim) i : ℂ)) atTop (nhds 0) :=
        tendsto_pi_nhds.mpr fun i ↦ by
          simpa [Function.comp_def] using
            (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_pi_nhds.mp (hreal wim)) i)
      simpa [smul_zero] using h0.const_smul Complex.I
    simpa using hre.add him
  · have hc := hcplx (fun i ↦ (v i : ℂ))
    simp_rw [map_ofReal_pow, map_ofReal_mulVec] at hc
    exact tendsto_pi_nhds.mpr fun i ↦ by
      simpa [Function.comp_def] using
        (Complex.continuous_re.tendsto 0).comp ((tendsto_pi_nhds.mp hc) i)

/-- **Real stationary splitting global convergence equivalence**: for a nonsingular splitting
`(M, N)` of an invertible real matrix `A`, `(splittingStep M N b)^[k] x₀ → A⁻¹ *ᵥ b` for all
`b, x₀` if and only if `spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1`. -/
theorem forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one_real
    {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) :
    (∀ b x₀ : I → ℝ, Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1 := by
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one_real]
  refine ⟨fun hconv v ↦ ?_, fun hpow b x₀ ↦ ?_⟩
  · have h0 := hconv 0 v; simp only [mulVec_zero] at h0
    have herr := fun k ↦ splittingStep_iterate_sub_inv_mulVec hsplit hA 0 v k
    simp only [mulVec_zero, sub_zero] at herr; simpa [herr] using h0
  · rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [splittingStep_iterate_sub_inv_mulVec hsplit hA b x₀]; exact hpow (x₀ - A⁻¹ *ᵥ b)

open scoped Matrix.Norms.L2Operator in
/-- If `‖T‖ < 1` in the `ℓ₂` Euclidean operator norm (`Matrix.Norms.L2Operator`), then
`spectralRadius ℂ T < 1`. -/
theorem spectralRadius_lt_one_of_l2_opNorm_lt_one {T : Matrix I I ℂ} (hT : ‖T‖ < 1) :
    spectralRadius ℂ T < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · rw [spectralRadius_eq_of_unital]
    refine (iSup₂_le fun μ hμ ↦ ?_).trans_lt (ENNReal.coe_lt_one_iff.mpr (show ‖T‖₊ < 1 from hT))
    obtain ⟨v, hv_ne, hTv⟩ := exists_eigenvector_of_mem_spectrum' hμ
    let x : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hv_ne (by
      simpa [x] using congr_arg (EuclideanSpace.equiv I ℂ) hx0)
    have hmul : ‖μ‖ * ‖x‖ ≤ ‖T‖ * ‖x‖ := by
      calc ‖μ‖ * ‖x‖ = ‖μ • x‖ := (norm_smul μ x).symm
        _ = ‖(EuclideanSpace.equiv I ℂ).symm (T *ᵥ x)‖ := by congr 1; ext i; simp [x, hTv]
        _ ≤ ‖T‖ * ‖x‖ := l2_opNorm_mulVec T x
    exact_mod_cast le_of_mul_le_mul_right hmul hx_pos

open scoped Matrix.Norms.Frobenius in
/-- If `‖T‖ < 1` in the Frobenius norm (`Matrix.Norms.Frobenius`), then `spectralRadius ℂ T < 1`. -/
theorem spectralRadius_lt_one_of_frobenius_norm_lt_one {T : Matrix I I ℂ} (hT : ‖T‖ < 1) :
    spectralRadius ℂ T < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · rw [spectralRadius_eq_of_unital]
    refine (iSup₂_le fun μ hμ ↦ ?_).trans_lt (ENNReal.coe_lt_one_iff.mpr (show ‖T‖₊ < 1 from hT))
    obtain ⟨v, hv_ne, hTv⟩ := exists_eigenvector_of_mem_spectrum' hμ
    set S : ℝ := ∑ j : I, ‖v j‖ ^ 2
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hS_pos : 0 < S := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    have hnorm_sq : ‖T‖ ^ 2 = ∑ i : I, ∑ j : I, ‖T i j‖ ^ 2 := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    have hmul_sq : ‖μ‖ ^ 2 * S ≤ ‖T‖ ^ 2 * S := by
      calc ‖μ‖ ^ 2 * S = ∑ i : I, ‖μ‖ ^ 2 * ‖v i‖ ^ 2 := by simp only [S, Finset.mul_sum]
        _ = ∑ i : I, ‖(T *ᵥ v) i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [hTv, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
        _ ≤ ∑ i : I, (∑ j : I, ‖T i j‖ * ‖v j‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ le_of_eq (norm_mul _ _))) 2
        _ ≤ ∑ i : I, (∑ j : I, ‖T i j‖ ^ 2) * S :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = ‖T‖ ^ 2 * S := by rw [← Finset.sum_mul, hnorm_sq]
    exact_mod_cast (sq_le_sq₀ (norm_nonneg μ) (norm_nonneg T)).mp
      (le_of_mul_le_mul_right hmul_sq hS_pos)

/-- Every nilpotent matrix (`T ^ k = 0` for some `0 < k`) has zero spectral radius. -/
theorem spectralRadius_eq_zero_of_pow_eq_zero {T : Matrix I I ℂ} {k : ℕ} (hk : 0 < k)
    (hT : T ^ k = 0) : spectralRadius ℂ T = 0 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) bot_le
    obtain ⟨v, hv_ne, hTv⟩ := exists_eigenvector_of_mem_spectrum' hμ
    have hpow : ∀ m : ℕ, (T ^ m) *ᵥ v = (μ ^ m) • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hTv, smul_smul, pow_succ',
          mul_comm]
    have hzk := hpow k; rw [hT, zero_mulVec] at hzk
    have hμk : μ ^ k = 0 := by
      by_contra hne
      exact hv_ne (by simpa [hne] using congr_arg (fun u ↦ (μ ^ k)⁻¹ • u) hzk.symm)
    have hμ0 : μ = 0 := (pow_eq_zero_iff hk.ne').mp hμk
    simp [hμ0]

end DecidableBridges

/-- Any complex matrix with nonzero trace has strictly positive spectral radius. -/
theorem pos_spectralRadius_of_trace_ne_zero {I : Type*} [Fintype I] {T : Matrix I I ℂ}
    (hT : T.trace ≠ 0) : 0 < spectralRadius ℂ T := by
  classical
  by_contra! hle
  have hzero : spectralRadius ℂ T = 0 := nonpos_iff_eq_zero.mp hle
  have hroots : ∀ μ ∈ T.charpoly.roots, μ = 0 := fun μ hμ ↦ by
    have hmem : μ ∈ spectrum ℂ T :=
      mem_spectrum_iff_isRoot_charpoly.mpr ((Polynomial.mem_roots (charpoly_monic T).ne_zero).mp hμ)
    have hle_rad : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) μ hmem
    rw [hzero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero] at hle_rad
    exact hle_rad
  have htr : T.trace = 0 := by
    rw [Matrix.trace_eq_sum_roots_charpoly]; exact Multiset.sum_eq_zero hroots
  exact hT htr

section AffineBridges

variable {I : Type*} [Fintype I]

private lemma affine_iterate_sub_fixed {R : Type*} [DecidableEq I] [CommRing R] {G : Matrix I I R}
    {f xStar : I → R} (hfix : G *ᵥ xStar + f = xStar) (x₀ : I → R) (k : ℕ) :
    (fun x ↦ G *ᵥ x + f)^[k] x₀ - xStar = (G ^ k) *ᵥ (x₀ - xStar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec, ← ih]
    conv_lhs => rw [← hfix]
    rw [add_sub_add_right_eq_sub, mulVec_sub]

/-- **Complex affine fixed-point global convergence equivalence**: if `G *ᵥ xStar + f = xStar`,
then `(fun x ↦ G *ᵥ x + f)^[k] x₀ → xStar` for all `x₀ : I → ℂ` if and only if
`spectralRadius ℂ G < 1`. -/
theorem forall_tendsto_affine_iterate_iff_spectralRadius_lt_one {G : Matrix I I ℂ}
    {f xStar : I → ℂ} (hfix : G *ᵥ xStar + f = xStar) :
    (∀ x₀ : I → ℂ, Tendsto (fun k : ℕ ↦ (fun x ↦ G *ᵥ x + f)^[k] x₀) atTop (nhds xStar)) ↔
      spectralRadius ℂ G < 1 := by
  classical
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  refine ⟨fun h v ↦ ?_, fun h x₀ ↦ ?_⟩
  · have h0 := h (v + xStar); rw [← tendsto_sub_nhds_zero_iff] at h0
    simpa [affine_iterate_sub_fixed hfix] using h0
  · rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [affine_iterate_sub_fixed hfix x₀]; exact h (x₀ - xStar)

/-- **Real affine fixed-point global convergence equivalence**: if `G *ᵥ xStar + f = xStar`, then
`(fun x ↦ G *ᵥ x + f)^[k] x₀ → xStar` for all `x₀ : I → ℝ` if and only if
`spectralRadius ℂ (G.map Complex.ofReal) < 1`. -/
theorem forall_tendsto_affine_iterate_iff_spectralRadius_lt_one_real {G : Matrix I I ℝ}
    {f xStar : I → ℝ} (hfix : G *ᵥ xStar + f = xStar) :
    (∀ x₀ : I → ℝ, Tendsto (fun k : ℕ ↦ (fun x ↦ G *ᵥ x + f)^[k] x₀) atTop (nhds xStar)) ↔
      spectralRadius ℂ (G.map Complex.ofReal) < 1 := by
  classical
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one_real]
  refine ⟨fun h v ↦ ?_, fun h x₀ ↦ ?_⟩
  · have h0 := h (v + xStar); rw [← tendsto_sub_nhds_zero_iff] at h0
    simpa [affine_iterate_sub_fixed hfix] using h0
  · rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [affine_iterate_sub_fixed hfix x₀]; exact h (x₀ - xStar)

end AffineBridges

end SpectralNormBridges

/-! ### 2. Arbitrary consistent matrix norms and compatible vector norms -/

section ConsistentNormBridges

variable {I : Type*} [Fintype I]

private lemma norm_nonneg_of_homog_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (hf_smul : ∀ (r : ℝ) x, f (r • x) = |r| * f x)
    (hf_add : ∀ x y, f (x + y) ≤ f x + f y) :
    f 0 = 0 ∧ (∀ x, f (-x) = f x) ∧ (∀ x, 0 ≤ f x) := by
  have h0 : f 0 = 0 := by simpa using hf_smul 0 0
  have hn : ∀ x, f (-x) = f x := fun x ↦ by simpa using hf_smul (-1) x
  exact ⟨h0, hn, fun x ↦ by have h := hf_add x (-x); rw [add_neg_cancel, h0, hn] at h; linarith⟩

private lemma exists_pos_mul_pi_norm_le {α : Type*} [Fintype α] (f : (α → ℝ) → ℝ)
    (hf0 : ∀ x, f x = 0 → x = 0) (hf_smul : ∀ (r : ℝ) x, f (r • x) = |r| * f x)
    (hf_add : ∀ x y, f (x + y) ≤ f x + f y) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : α → ℝ, c * ‖x‖ ≤ f x := by
  obtain ⟨hzero, hneg, hnn⟩ := norm_nonneg_of_homog_add f hf_smul hf_add
  rcases isEmpty_or_nonempty α with _ | _
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [show x = 0 from funext fun a ↦ isEmptyElim a, norm_zero, mul_zero, hzero]
  · classical
    have hsum_le : ∀ s : Finset α, ∀ g : α → (α → ℝ), f (∑ a ∈ s, g a) ≤ ∑ a ∈ s, f (g a) :=
      fun s g ↦ Finset.induction_on s (by simp [hzero]) fun a s has ih ↦ by
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact (hf_add _ _).trans (add_le_add le_rfl ih)
    let M : ℝ := ∑ a : α, f (Pi.single a (1 : ℝ))
    have hM : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ hnn _
    have hbound : ∀ z : α → ℝ, f z ≤ M * ‖z‖ := fun z ↦ by
      have hz : z = ∑ a : α, z a • Pi.single a (1 : ℝ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      calc f z = f (∑ a : α, z a • Pi.single a (1 : ℝ)) := by rw [← hz]
        _ ≤ ∑ a : α, f (z a • Pi.single a (1 : ℝ)) := hsum_le Finset.univ _
        _ = ∑ a : α, |z a| * f (Pi.single a (1 : ℝ)) := by simp_rw [hf_smul]
        _ ≤ ∑ a : α, ‖z‖ * f (Pi.single a (1 : ℝ)) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_right (norm_le_pi_norm z a) (hnn _)
        _ = M * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
    have hcont : Continuous f := Metric.continuous_iff.mpr fun x ε hε ↦ by
      refine ⟨ε / (M + 1), div_pos hε (by linarith), fun {y} hy ↦ ?_⟩
      have h1 : f y - f x ≤ f (y - x) :=
        sub_le_iff_le_add'.mpr (by simpa [sub_add_cancel] using hf_add x (y - x))
      have h2 : f x - f y ≤ f (y - x) := sub_le_iff_le_add'.mpr (by
        have h := hf_add y (x - y); rw [add_sub_cancel, ← hneg (x - y), neg_sub] at h; exact h)
      have hdist : ‖y - x‖ < ε / (M + 1) := by simpa [dist_eq_norm] using hy
      calc |f y - f x| ≤ f (y - x) := abs_sub_le_iff.mpr ⟨h1, h2⟩
        _ ≤ M * ‖y - x‖ := hbound (y - x)
        _ ≤ (M + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hne : (Metric.sphere (0 : α → ℝ) 1).Nonempty :=
      ⟨Pi.single (Classical.arbitrary α) (1 : ℝ), by simp [Pi.norm_single]⟩
    obtain ⟨x₀, hx₀, hmin⟩ :=
      (isCompact_sphere (0 : α → ℝ) 1).exists_isMinOn hne hcont.continuousOn
    have hc_pos : 0 < f x₀ := lt_of_le_of_ne (hnn x₀) fun h0 ↦
      (norm_ne_zero_iff.mp (by rw [show ‖x₀‖ = 1 by simpa using hx₀]; exact one_ne_zero))
        (hf0 x₀ h0.symm)
    refine ⟨f x₀, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, hzero]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hm : f x₀ ≤ f (‖x‖⁻¹ • x) := hmin (by simp [norm_smul, inv_mul_cancel₀ hx_pos.ne'])
      rw [hf_smul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hm
      exact (le_mul_inv_iff₀ hx_pos).mp (by simpa [mul_comm] using hm)

/-- **General consistent matrix norm contraction**: for any norm `nrm : Matrix I I ℝ → ℝ`
satisfying submultiplicativity `nrm (A * B) ≤ nrm A * nrm B`, `nrm G < 1` implies
`spectralRadius ℂ (G.map Complex.ofReal) < 1`. -/
theorem spectralRadius_map_ofReal_lt_one_of_submultiplicative_norm
    (nrm : Matrix I I ℝ → ℝ) (hn0 : ∀ A, nrm A = 0 → A = 0)
    (hn_smul : ∀ (r : ℝ) A, nrm (r • A) = |r| * nrm A)
    (hn_add : ∀ A B, nrm (A + B) ≤ nrm A + nrm B)
    (hn_mul : ∀ A B, nrm (A * B) ≤ nrm A * nrm B)
    {G : Matrix I I ℝ} (hG : nrm G < 1) :
    spectralRadius ℂ (G.map Complex.ofReal) < 1 := by
  classical
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one_real]
  obtain ⟨_, _, hnn⟩ := norm_nonneg_of_homog_add nrm hn_smul hn_add
  have hpow : ∀ k : ℕ, nrm (G ^ (k + 1)) ≤ nrm G ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      nth_rw 1 [pow_succ']; rw [pow_succ' (nrm G) (k + 1)]
      exact (hn_mul G _).trans (mul_le_mul_of_nonneg_left ih (hnn G))
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_pi_norm_le
    (fun x : I × I → ℝ ↦ nrm (Matrix.of fun i j ↦ x (i, j)))
    (fun x hx ↦ by have hA := hn0 _ hx; ext p; exact congr_fun (congr_fun hA p.1) p.2)
    (fun r x ↦ hn_smul r _) (fun x y ↦ hn_add _ _)
  have hentry : ∀ (A : Matrix I I ℝ) (i j : I), |A i j| ≤ c⁻¹ * nrm A := fun A i j ↦
    (le_inv_mul_iff₀ hc_pos).mpr ((mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun p : I × I ↦ A p.1 p.2) (i, j)) hc_pos.le).trans (hc_le _))
  intro v; rw [← tendsto_add_atTop_iff_nat 1, tendsto_pi_nhds]; intro i
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ k : ℕ,
      ‖((G ^ (k + 1)) *ᵥ v) i‖ ≤ (c⁻¹ * ∑ j : I, |v j|) * nrm G ^ (k + 1) := fun k ↦
    calc ‖((G ^ (k + 1)) *ᵥ v) i‖
        = |∑ j : I, (G ^ (k + 1)) i j * v j| := rfl
      _ ≤ ∑ j : I, |(G ^ (k + 1)) i j| * |v j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ le_of_eq (abs_mul _ _))
      _ ≤ ∑ j : I, (c⁻¹ * nrm (G ^ (k + 1))) * |v j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hentry _ i j) (abs_nonneg _)
      _ = (c⁻¹ * ∑ j : I, |v j|) * nrm (G ^ (k + 1)) := by rw [← Finset.mul_sum]; ring
      _ ≤ (c⁻¹ * ∑ j : I, |v j|) * nrm G ^ (k + 1) := mul_le_mul_of_nonneg_left (hpow k)
          (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hlim : Tendsto (fun k : ℕ ↦ (c⁻¹ * ∑ j : I, |v j|) * nrm G ^ (k + 1)) atTop (nhds 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hnn G) hG)).const_mul _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) hbound

/-- **Vector-norm-compatible contraction**: for any vector norm `vNorm : (I → ℝ) → ℝ` and
constant `0 ≤ c < 1` with `vNorm (G *ᵥ v) ≤ c * vNorm v` for all `v`,
`spectralRadius ℂ (G.map Complex.ofReal) < 1`. -/
theorem spectralRadius_map_ofReal_lt_one_of_compatible_vector_norm
    (vNorm : (I → ℝ) → ℝ) (hv0 : ∀ x, vNorm x = 0 → x = 0)
    (hv_smul : ∀ (r : ℝ) x, vNorm (r • x) = |r| * vNorm x)
    (hv_add : ∀ x y, vNorm (x + y) ≤ vNorm x + vNorm y)
    {G : Matrix I I ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcompat : ∀ v : I → ℝ, vNorm (G *ᵥ v) ≤ c * vNorm v) :
    spectralRadius ℂ (G.map Complex.ofReal) < 1 := by
  classical
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one_real]
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_mul_pi_norm_le vNorm hv0 hv_smul hv_add
  have hpow : ∀ (v : I → ℝ) (k : ℕ), vNorm ((G ^ k) *ᵥ v) ≤ c ^ k * vNorm v := fun v k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact (hcompat _).trans ((mul_le_mul_of_nonneg_left ih hc0).trans_eq (by ring))
  intro v; rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ k : ℕ, ‖(G ^ k) *ᵥ v‖ ≤ (c₀⁻¹ * vNorm v) * c ^ k := fun k ↦
    ((le_inv_mul_iff₀ hc₀_pos).mpr ((hc₀_le _).trans (hpow v k))).trans_eq (by ring)
  have hlim : Tendsto (fun k : ℕ ↦ (c₀⁻¹ * vNorm v) * c ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul (c₀⁻¹ * vNorm v)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) hbound

end ConsistentNormBridges

/-! ### 3. Weighted `ℓ_∞` consistent-norm witness -/

section Witness

open scoped Matrix.Norms.Operator NNReal

/-- **Weighted `ℓ_∞` consistent-norm witness**: on `G = Matrix.of ![![0, 3 / 2], ![1 / 3, 0]]`,
the unweighted `ℓ_∞` operator norm exceeds `1` (`1 < ‖G‖`), yet the diagonally weighted norm
`nrm A = ‖W⁻¹ * A * W‖` (`W = diag(2, 1)`) satisfies all submultiplicative matrix-norm axioms,
attains `nrm G = 3 / 4 < 1`, and certifies `spectralRadius ℂ (G.map Complex.ofReal) < 1`. -/
theorem spectralRadius_weighted_linfty_norm_witness :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3 / 2], ![1 / 3, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let nrm : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A ↦ ‖W⁻¹ * A * W‖
    1 < ‖G‖ ∧
      (∀ A, nrm A = 0 → A = 0) ∧
      (∀ (r : ℝ) A, nrm (r • A) = |r| * nrm A) ∧
      (∀ A B, nrm (A + B) ≤ nrm A + nrm B) ∧
      (∀ A B, nrm (A * B) ≤ nrm A * nrm B) ∧
      nrm G = 3 / 4 ∧
      spectralRadius ℂ (G.map Complex.ofReal) < 1 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3 / 2], ![1 / 3, 0]]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  let Winv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1]]
  let nrm : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun A ↦ ‖W⁻¹ * A * W‖
  have hWinv_mul : W * Winv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Winv, Matrix.mul_apply, Fin.sum_univ_two]
  have hWinv : W⁻¹ = Winv := Matrix.inv_eq_right_inv hWinv_mul
  have hn0 : ∀ A, nrm A = 0 → A = 0 := fun A hA ↦ by
    have hconj : W⁻¹ * A * W = 0 := norm_eq_zero.mp hA
    calc A = (W * W⁻¹) * A * (W * W⁻¹) := by
          rw [hWinv, hWinv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = W * (W⁻¹ * A * W) * W⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hconj, Matrix.mul_zero, Matrix.zero_mul]
  have hn_smul : ∀ (r : ℝ) A, nrm (r • A) = |r| * nrm A := fun r A ↦ by
    change ‖W⁻¹ * (r • A) * W‖ = |r| * ‖W⁻¹ * A * W‖
    rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs]
  have hn_add : ∀ A B, nrm (A + B) ≤ nrm A + nrm B := fun A B ↦ by
    change ‖W⁻¹ * (A + B) * W‖ ≤ ‖W⁻¹ * A * W‖ + ‖W⁻¹ * B * W‖
    rw [Matrix.mul_add, Matrix.add_mul]
    exact norm_add_le _ _
  have hn_mul : ∀ A B, nrm (A * B) ≤ nrm A * nrm B := fun A B ↦ by
    change ‖W⁻¹ * (A * B) * W‖ ≤ ‖W⁻¹ * A * W‖ * ‖W⁻¹ * B * W‖
    have hconj : W⁻¹ * (A * B) * W = (W⁻¹ * A * W) * (W⁻¹ * B * W) := by
      calc W⁻¹ * (A * B) * W = W⁻¹ * (A * 1 * B) * W := by rw [Matrix.mul_one]
        _ = W⁻¹ * (A * (W * W⁻¹) * B) * W := by rw [hWinv, hWinv_mul]
        _ = (W⁻¹ * A * W) * (W⁻¹ * B * W) := by simp only [Matrix.mul_assoc]
    rw [hconj]
    exact linfty_opNorm_mul _ _
  have hG_norm : 1 < ‖G‖ := by
    have hrow0 : (3 / 2 : ℝ≥0) ≤ Finset.univ.sup (fun i ↦ ∑ j : Fin 2, ‖G i j‖₊) := by
      refine le_trans ?_
        (Finset.le_sup (f := fun i ↦ ∑ j : Fin 2, ‖G i j‖₊) (Finset.mem_univ 0))
      have hsum : (∑ j : Fin 2, ‖G 0 j‖₊) = 3 / 2 := by
        apply NNReal.coe_injective; simp [G, Fin.sum_univ_two]
      exact hsum.symm.le
    rw [linfty_opNorm_def]
    have hcoe : (3 / 2 : ℝ) ≤ ↑(Finset.univ.sup fun i ↦ ∑ j : Fin 2, ‖G i j‖₊) := by
      simpa using NNReal.coe_le_coe.mpr hrow0
    linarith
  have hnG : nrm G = 3 / 4 := by
    let WG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3 / 4], ![2 / 3, 0]]
    have hconjG : W⁻¹ * G * W = WG := by
      rw [hWinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, W, Winv, WG, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    change ‖W⁻¹ * G * W‖ = 3 / 4
    rw [hconjG, linfty_opNorm_def]
    have h0 : (∑ j : Fin 2, ‖WG 0 j‖₊) = 3 / 4 := by
      apply NNReal.coe_injective; simp [WG, Fin.sum_univ_two]
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖WG i j‖₊) = 3 / 4 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        fin_cases i <;> apply NNReal.coe_le_coe.mp <;> simp [WG, Fin.sum_univ_two]; norm_num
      · exact h0.symm.le.trans
          (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖WG i j‖₊) (Finset.mem_univ 0))
    rw [hsup]; norm_num
  refine ⟨hG_norm, hn0, hn_smul, hn_add, hn_mul, hnG, ?_⟩
  exact spectralRadius_map_ofReal_lt_one_of_submultiplicative_norm
    nrm hn0 hn_smul hn_add hn_mul (by rw [hnG]; norm_num)

end Witness

end Matrix
