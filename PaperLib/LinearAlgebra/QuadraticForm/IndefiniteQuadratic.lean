module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Analysis.Matrix.DetHyperbolaProjection

import Mathlib.Analysis.Convex.Combination

/-!
# Spectral Characterization of Indefinite Quadratic Forms

This module provides Hermitian and quadratic-form bridges for
`Matrix.symmPart A = (1 / 2 : ℝ) • (A + Aᵀ)` and establishes the exact spectral convex-hull
characterization of nontrivial isotropic vectors for real quadratic forms:
`(∃ μ ≠ 0, μ ⬝ᵥ (A *ᵥ μ) = 0) ↔ (0 : ℝ) ∈ convexHull ℝ (Set.range hH.eigenvalues)`.

## Main declarations

* `Matrix.symmPart_isHermitian`: the symmetric part `symmPart A` of any real matrix is symmetric.
* `Matrix.dotProduct_mulVec_symmPart`: `x ⬝ᵥ (symmPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x)`.
* `Matrix.exists_ne_zero_dotProduct_mulVec_eq_zero_iff_zero_mem_convexHull_spectrum`: spectral
  convex-hull characterization of isotropic vectors for real quadratic forms.
* `Matrix.eq_zero_of_dotProduct_mulVec_eq_zero_of_zero_notMem_convexHull_spectrum`: uniqueness of
  the trivial solution when `0` lies outside the convex hull of the spectrum of `symmPart A`.

## References

* Felix Hausdorff, *Der Wertvorrat einer Bilinearform*, Mathematische Zeitschrift (1919),
  DOI `10.1007/bf01292610`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press (2012),
  DOI `10.1017/cbo9781139020411`.
* Marcelo J. Moreira, Geert Ridder, Mahrad Sharifvaghefi, *Power Bounds and Efficiency Loss for
  Asymptotically Optimal Tests in IV Regression*, arXiv:2603.21004 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Matrix

section SpectralNullVector

/-- The symmetric part of any real matrix is symmetric (`IsHermitian`). -/
theorem symmPart_isHermitian {ι : Type*} (A : Matrix ι ι ℝ) : (symmPart A).IsHermitian := by
  ext i j
  simp [add_comm]

/-- A real quadratic form depends only on the symmetric part of its matrix:
`x ⬝ᵥ (symmPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x)`. -/
@[simp, grind =]
theorem dotProduct_mulVec_symmPart {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (symmPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  have hsym : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hadd : (1 / 2 : ℝ) • (A *ᵥ x + Aᵀ *ᵥ x) =
      (1 / 2 : ℝ) • (A *ᵥ x) + (1 / 2 : ℝ) • (Aᵀ *ᵥ x) :=
    smul_add _ _ _
  rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, hadd, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsym]
  ring

private lemma dotProduct_ofLp {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫ := by
  simp [PiLp.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_self_orthonormal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    ⟪b i, b i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]

private lemma ofLp_repr {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (x : ι → ℝ) :
    x = ∑ i : ι, ⟪b i, WithLp.toLp 2 x⟫ • (b i).ofLp := by
  ext j
  have hr := congrArg (fun v : EuclideanSpace ℝ ι => v j) (b.sum_repr' (WithLp.toLp 2 x)).symm
  simpa using hr

private lemma dotProduct_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (H *ᵥ x) =
      ∑ i : ι, hH.eigenvalues i * (⟪hH.eigenvectorBasis i, WithLp.toLp 2 x⟫) ^ 2 := by
  let b := hH.eigenvectorBasis
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hx : x = ∑ i : ι, ⟪b i, xE⟫ • (b i).ofLp := ofLp_repr b x
  have hHx : H *ᵥ x = ∑ i : ι, (⟪b i, xE⟫ * hH.eigenvalues i) • (b i).ofLp := by
    calc
      H *ᵥ x = H *ᵥ ∑ i : ι, ⟪b i, xE⟫ • (b i).ofLp := by conv_lhs => rw [hx]
      _ = ∑ i : ι, ⟪b i, xE⟫ • (H *ᵥ (b i).ofLp) := by
            simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
      _ = ∑ i : ι, (⟪b i, xE⟫ * hH.eigenvalues i) • (b i).ofLp := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hH.mulVec_eigenvectorBasis i, smul_smul]
  calc
    x ⬝ᵥ (H *ᵥ x)
        = (∑ i : ι, ⟪b i, xE⟫ • (b i).ofLp) ⬝ᵥ
            ∑ j : ι, (⟪b j, xE⟫ * hH.eigenvalues j) • (b j).ofLp := by
            rw [hHx]
            conv_lhs => rw [hx]
    _ = ∑ i : ι, ∑ j : ι,
          (⟪b i, xE⟫ • (b i).ofLp) ⬝ᵥ ((⟪b j, xE⟫ * hH.eigenvalues j) • (b j).ofLp) := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ => dotProduct_sum _ _ _
    _ = ∑ i : ι, hH.eigenvalues i * ⟪b i, xE⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [dotProduct_ofLp (b i) (b i), inner_self_orthonormal b i]
            ring
          · intro j _ hji
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [dotProduct_ofLp (b i) (b j), b.orthonormal.inner_eq_zero hji.symm]
            ring
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))

private lemma sum_sq_eigenvector_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    ∑ i : ι, (⟪hH.eigenvectorBasis i, WithLp.toLp 2 x⟫) ^ 2 = ∑ i : ι, x i ^ 2 := by
  let b := hH.eigenvectorBasis
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have h1 : ∑ i : ι, ‖⟪b i, xE⟫‖ ^ 2 = ‖xE‖ ^ 2 := b.sum_sq_norm_inner_right xE
  have h2 : ‖xE‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
    simpa [xE, Real.norm_eq_abs, sq_abs] using EuclideanSpace.real_norm_sq_eq xE
  simpa [Real.norm_eq_abs, sq_abs] using h1.trans h2

/-- **Spectral Convex-Hull Characterization of Isotropic Vectors**: for any square real matrix
`A : Matrix ι ι ℝ` with symmetric part `H = symmPart A`, there exists a nonzero vector `μ` with
`μ ⬝ᵥ (A *ᵥ μ) = 0` if and only if `0` belongs to the convex hull of the spectrum (eigenvalue
range) of `H`. -/
theorem exists_ne_zero_dotProduct_mulVec_eq_zero_iff_zero_mem_convexHull_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (∃ μ : ι → ℝ, μ ≠ 0 ∧ μ ⬝ᵥ (A *ᵥ μ) = 0) ↔
      (0 : ℝ) ∈ convexHull ℝ (Set.range (symmPart_isHermitian A).eigenvalues) := by
  classical
  let H := symmPart A
  let hH := symmPart_isHermitian A
  let b := hH.eigenvectorBasis
  constructor
  · rintro ⟨μ, hμ_ne, hμ_eq⟩
    let c : ι → ℝ := fun i => ⟪b i, WithLp.toLp 2 μ⟫
    let S : ℝ := ∑ i : ι, c i ^ 2
    have hS_pos : 0 < S := by
      change 0 < ∑ i : ι, c i ^ 2
      rw [sum_sq_eigenvector_coeff hH μ]
      have hex : ∃ i, μ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hμ_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => sq_nonneg (μ i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    let w : ι → ℝ := fun i => c i ^ 2 / S
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i :=
      fun i _ => div_nonneg (sq_nonneg _) hS_pos.le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    have hw_eval : ∑ i ∈ (Finset.univ : Finset ι), w i • hH.eigenvalues i = 0 := by
      simp only [w, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
      have hquad : ∑ i : ι, c i ^ 2 * hH.eigenvalues i = 0 := by
        have hq := dotProduct_mulVec_eigenvector hH μ
        rw [dotProduct_mulVec_symmPart] at hq
        simpa [c, mul_comm, hq] using hμ_eq
      rw [hquad, zero_div]
    have hmem : Finset.univ.centerMass w hH.eigenvalues ∈
        convexHull ℝ (Set.range hH.eigenvalues) :=
      Finset.centerMass_mem_convexHull Finset.univ hw_nonneg (by rw [hw_sum]; exact zero_lt_one)
        fun i _ => Set.mem_range_self i
    rw [Finset.centerMass, hw_sum, inv_one, one_smul] at hmem
    have hzero : ∑ x : ι, w x • hH.eigenvalues x = 0 := hw_eval
    rwa [hzero] at hmem
  · intro h0
    have hne_range : (Set.range hH.eigenvalues).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, convexHull_empty] at h0
      exact h0
    obtain ⟨_, i₀, _⟩ := hne_range
    have hne_ι : Nonempty ι := ⟨i₀⟩
    obtain ⟨imin, -, himin_spec⟩ :=
      Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
    obtain ⟨imax, -, himax_spec⟩ :=
      Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
    have hbounds : hH.eigenvalues imin ≤ 0 ∧ 0 ≤ hH.eigenvalues imax := by
      have hsub : Set.range hH.eigenvalues ⊆
          Set.Icc (hH.eigenvalues imin) (hH.eigenvalues imax) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨himin_spec i (Finset.mem_univ i), himax_spec i (Finset.mem_univ i)⟩
      have hconv : convexHull ℝ (Set.range hH.eigenvalues) ⊆
          Set.Icc (hH.eigenvalues imin) (hH.eigenvalues imax) :=
        convexHull_min hsub (convex_Icc _ _)
      exact hconv h0
    rcases hbounds with ⟨hmin_le, hmax_ge⟩
    by_cases hgap : hH.eigenvalues imax - hH.eigenvalues imin = 0
    · have hlam0 : hH.eigenvalues imin = 0 := by linarith
      refine ⟨(b imin).ofLp, fun h0 => ?_, ?_⟩
      · have hn : ‖b imin‖ = 1 := b.orthonormal.norm_eq_one imin
        have hz : b imin = 0 := WithLp.ofLp_injective 2 h0
        rw [hz, norm_zero] at hn
        norm_num at hn
      · rw [← dotProduct_mulVec_symmPart A (b imin).ofLp, hH.mulVec_eigenvectorBasis imin,
          hlam0, zero_smul, dotProduct_zero]
    · have hgap_pos : 0 < hH.eigenvalues imax - hH.eigenvalues imin :=
        lt_of_le_of_ne (sub_nonneg.mpr (hmin_le.trans hmax_ge)) (Ne.symm hgap)
      have hne_idx : imin ≠ imax := fun h => hgap (by simp [h])
      let α : ℝ := Real.sqrt (hH.eigenvalues imax / (hH.eigenvalues imax - hH.eigenvalues imin))
      let β : ℝ := Real.sqrt (-hH.eigenvalues imin / (hH.eigenvalues imax - hH.eigenvalues imin))
      have hα_sq : α ^ 2 = hH.eigenvalues imax / (hH.eigenvalues imax - hH.eigenvalues imin) :=
        Real.sq_sqrt (div_nonneg hmax_ge hgap_pos.le)
      have hβ_sq : β ^ 2 = -hH.eigenvalues imin / (hH.eigenvalues imax - hH.eigenvalues imin) :=
        Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hmin_le) hgap_pos.le)
      let vE : EuclideanSpace ℝ ι := α • b imin + β • b imax
      have hv_norm : ‖vE‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, b.orthonormal.norm_eq_one imin,
          b.orthonormal.norm_eq_one imax, inner_smul_left, inner_smul_right,
          b.orthonormal.inner_eq_zero hne_idx]
        simp only [one_pow, mul_one, mul_zero, add_zero]
        rw [hα_sq, hβ_sq, ← add_div, ← sub_eq_add_neg, div_self hgap_pos.ne']
      refine ⟨vE.ofLp, fun h0 => ?_, ?_⟩
      · have hz : vE = 0 := WithLp.ofLp_injective 2 h0
        rw [hz, norm_zero, zero_pow two_ne_zero] at hv_norm
        norm_num at hv_norm
      · rw [← dotProduct_mulVec_symmPart A vE.ofLp]
        have hv_eq : vE.ofLp = α • (b imin).ofLp + β • (b imax).ofLp := rfl
        have hHv_eq : (symmPart A) *ᵥ vE.ofLp =
            (α * hH.eigenvalues imin) • (b imin).ofLp +
              (β * hH.eigenvalues imax) • (b imax).ofLp := by
          rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hH.mulVec_eigenvectorBasis imin, hH.mulVec_eigenvectorBasis imax, smul_smul, smul_smul]
        calc
          vE.ofLp ⬝ᵥ ((symmPart A) *ᵥ vE.ofLp)
              = (α • (b imin).ofLp + β • (b imax).ofLp) ⬝ᵥ
                  ((α * hH.eigenvalues imin) • (b imin).ofLp +
                    (β * hH.eigenvalues imax) • (b imax).ofLp) := by
                  rw [← hv_eq, hHv_eq]
          _ = α ^ 2 * hH.eigenvalues imin + β ^ 2 * hH.eigenvalues imax := by
                simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                  smul_eq_mul, dotProduct_ofLp (b imin) (b imin),
                  dotProduct_ofLp (b imin) (b imax), dotProduct_ofLp (b imax) (b imin),
                  dotProduct_ofLp (b imax) (b imax), inner_self_orthonormal,
                  b.orthonormal.inner_eq_zero hne_idx, b.orthonormal.inner_eq_zero hne_idx.symm]
                ring
          _ = 0 := by
                rw [hα_sq, hβ_sq]
                field_simp [hgap_pos.ne']
                ring

/-- When `0` does not lie in the convex hull of the spectrum of `symmPart A`, the only solution
to `μ ⬝ᵥ (A *ᵥ μ) = 0` is `μ = 0`. -/
theorem eq_zero_of_dotProduct_mulVec_eq_zero_of_zero_notMem_convexHull_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h0 : (0 : ℝ) ∉ convexHull ℝ (Set.range (symmPart_isHermitian A).eigenvalues))
    {μ : ι → ℝ} (hμ : μ ⬝ᵥ (A *ᵥ μ) = 0) : μ = 0 := by
  by_contra hne
  exact h0 ((exists_ne_zero_dotProduct_mulVec_eq_zero_iff_zero_mem_convexHull_spectrum A).1
    ⟨μ, hne, hμ⟩)

end SpectralNullVector

end Matrix
