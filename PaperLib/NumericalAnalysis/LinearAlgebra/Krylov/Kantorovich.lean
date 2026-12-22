module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConditionBound

/-!
# Symmetric Preconditioning Similarity and Perturbed Kantorovich Inequalities

For finite positive-definite matrices over `[RCLike 𝕜]` and `ℝ`, this module develops:

1. **Symmetric preconditioning congruence (`Matrix.precondSymm`)**:
   $B^{-1/2} A B^{-1/2}$, positive definiteness inheritance, similarity with $B^{-1} A$,
   reduction to $I$ when $B = A$, and the spectral-to-$\ell^2$ condition-number bound
   $\kappa_2(B^{-1/2} A B^{-1/2}) \le \kappa_2(B^{-1} A)$.
2. **Kantorovich inequality (`Matrix.PosDef.kantorovich_inner_mul_inv_le`)**:
   for $M > 0$ with spectrum in $[m, L]$ ($0 < m \le L$),
   $\mathrm{Re}\langle x, M x\rangle\,\mathrm{Re}\langle x, M^{-1} x\rangle
   \le \frac{(m + L)^2}{4 m L}\|x\|_2^4$,
   with specialization to $\kappa_2(M)$.
3. **Perturbed two-vector Kantorovich inequality and Notay distortion factors
   (`Matrix.notayGammaSharp`, `Matrix.notayGamma`,
   `Matrix.PosDef.perturbed_kantorovich_inner_mul_inv_le`)**:
   for $M > 0$ on $\mathbb{R}$ and $\|w - z\|_2 \le \varepsilon \|z\|_2$ ($0 \le \varepsilon < 1$,
   $z \ne 0$), positivity $\langle w, z \rangle > 0$, exact rank-2 metric dilation bounding
   $\langle w, M w \rangle \langle z, M^{-1} z \rangle$ via effective condition number
   $\kappa\,\frac{1+\varepsilon}{1-\varepsilon}$, and the contraction ratio bound
   $\sqrt{1 - \langle w, z \rangle^2 / (\langle w, M w \rangle \langle z, M^{-1} z \rangle)}
   \le \frac{\kappa_2(M)\gamma - 1}{\kappa_2(M)\gamma + 1}$.
4. **Sharpness and non-vacuity witnesses (`Matrix.exists_kantorovich_and_perturbed_fin_two`)**.

## Main declarations

- `Matrix.precondSymm`, `Matrix.precondSymm_def`, `Matrix.PosDef.precondSymm`,
  `Matrix.PosDef.inv_mul_eq_conj_precondSymm`, `Matrix.PosDef.precondSymm_self`,
  `Matrix.PosDef.l2CondNumber_precondSymm_self`,
  `Matrix.PosDef.l2CondNumber_precondSymm_le_l2CondNumber_inv_mul`.
- `Matrix.PosDef.kantorovich_inner_mul_inv_le`,
  `Matrix.PosDef.kantorovich_l2CondNumber_mul_inv_le`.
- `Matrix.notayGammaSharp`, `Matrix.notayGammaSharp_def`, `Matrix.notayGamma`,
  `Matrix.notayGamma_def`, `Matrix.one_le_notayGammaSharp`, `Matrix.notayGammaSharp_le_notayGamma`,
  `Matrix.one_le_notayGamma`, `Matrix.PosDef.perturbed_kantorovich_inner_mul_inv_le`,
  `Matrix.PosDef.one_sub_perturbed_kantorovich_le`,
  `Matrix.PosDef.one_sub_perturbed_kantorovich_le_notay`.
- `Matrix.exists_kantorovich_and_perturbed_fin_two`.

## References

* Alexander Rudikov, Vladimir Fanaskov, Ekaterina Muravleva, Yuri M. Laevsky, Ivan Oseledets,
  *Neural operators meet conjugate gradients: The FCG-NO method for efficient PDE solving*,
  arXiv:2402.05598 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder

/-! ### Private Matrix-Vector and Square-Root Helpers -/

section PrivateHelpers

private lemma isUnit_sqrt_of_posDef' {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {B : Matrix I I 𝕜} (hB : B.PosDef) : IsUnit (CFC.sqrt B) := by
  have hdet : (CFC.sqrt B).det ≠ 0 := by
    rw [hB.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hB.posSemidef.det_nonneg]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (RCLike.pos_iff.mp hB.det_pos).1).ne'
  exact (CFC.sqrt B).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma inv_sqrt_isHermitian {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {B : Matrix I I 𝕜} (_hB : B.PosDef) : (CFC.sqrt B)⁻¹.IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.inv

private lemma isUnit_inv_of_isUnit {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜]
    {X : Matrix I I 𝕜} (hX : IsUnit X) : IsUnit X⁻¹ := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  exact ⟨⟨X⁻¹, X, nonsing_inv_mul X hdet, mul_nonsing_inv X hdet⟩, rfl⟩

private lemma toEuclideanLin_mul_apply' {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (X Y : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma inv_toEuclideanLin_apply' {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {M : Matrix I I 𝕜} (hM : IsUnit M) (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by rw [← toEuclideanLin_mul_apply', nonsing_inv_mul M hdet]
            exact WithLp.ofLp_injective 2 (one_mulVec v.ofLp),
         by rw [← toEuclideanLin_mul_apply', mul_nonsing_inv M hdet]
            exact WithLp.ofLp_injective 2 (one_mulVec v.ofLp)⟩

end PrivateHelpers

/-! ### 1. Symmetric Preconditioning Congruence and Similarity -/

section PrecondSymm

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The symmetrically preconditioned matrix $B^{-1/2} A B^{-1/2}$ associated with $A$ and $B$. -/
noncomputable def precondSymm (A B : Matrix I I 𝕜) : Matrix I I 𝕜 :=
  (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹

/-- Definitional expansion of `Matrix.precondSymm`. -/
theorem precondSymm_def (A B : Matrix I I 𝕜) :
    precondSymm A B = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by rfl

/-- If `A` and `B` are positive definite, then `precondSymm A B` is positive definite. -/
theorem PosDef.precondSymm {A B : Matrix I I 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.precondSymm A B).PosDef := by
  have hS_unit : IsUnit (CFC.sqrt B) := isUnit_sqrt_of_posDef' hB
  have hS_inv_unit : IsUnit (CFC.sqrt B)⁻¹ := isUnit_inv_of_isUnit hS_unit
  have hS_inv_herm : (CFC.sqrt B)⁻¹.IsHermitian := inv_sqrt_isHermitian hB
  have hinj : Function.Injective (CFC.sqrt B)⁻¹.mulVec := by
    intro x y hxy
    have hdet := (CFC.sqrt B)⁻¹.isUnit_iff_isUnit_det.mp hS_inv_unit
    have h := congr_arg ((CFC.sqrt B)⁻¹⁻¹ *ᵥ ·) hxy
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] using h
  rw [precondSymm_def]
  nth_rw 1 [← hS_inv_herm.eq]
  exact hA.conjTranspose_mul_mul_same hinj

/-- Similarity identity $B^{-1} A = B^{-1/2} (B^{-1/2} A B^{-1/2}) B^{1/2}$ for $B > 0$. -/
theorem PosDef.inv_mul_eq_conj_precondSymm (A : Matrix I I 𝕜) {B : Matrix I I 𝕜} (hB : B.PosDef) :
    B⁻¹ * A = (CFC.sqrt B)⁻¹ * Matrix.precondSymm A B * CFC.sqrt B := by
  have hS_unit : IsUnit (CFC.sqrt B) := isUnit_sqrt_of_posDef' hB
  have hS_det : IsUnit (CFC.sqrt B).det := (CFC.sqrt B).isUnit_iff_isUnit_det.mp hS_unit
  have hB_eq : B = CFC.sqrt B * CFC.sqrt B :=
    (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg).symm
  have hB_inv : B⁻¹ = (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ := by
    conv_lhs => rw [hB_eq, Matrix.mul_inv_rev]
  rw [hB_inv, precondSymm_def]
  simp only [Matrix.mul_assoc, nonsing_inv_mul (CFC.sqrt B) hS_det, Matrix.mul_one]

/-- Self-preconditioning reduces `precondSymm A A` to the identity matrix `1`. -/
theorem PosDef.precondSymm_self {A : Matrix I I 𝕜} (hA : A.PosDef) :
    Matrix.precondSymm A A = 1 := by
  have hS_unit : IsUnit (CFC.sqrt A) := isUnit_sqrt_of_posDef' hA
  have hS_det : IsUnit (CFC.sqrt A).det := (CFC.sqrt A).isUnit_iff_isUnit_det.mp hS_unit
  rw [precondSymm_def]
  conv_lhs =>
    arg 1; arg 2
    rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  calc (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹
      = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by
        rw [nonsing_inv_mul (CFC.sqrt A) hS_det, mul_nonsing_inv (CFC.sqrt A) hS_det]
    _ = 1 := Matrix.mul_one 1

/-- For `A.PosDef` on a nonempty index type, `precondSymm A A` has `l2CondNumber = 1`. -/
theorem PosDef.l2CondNumber_precondSymm_self [Nonempty I] {A : Matrix I I 𝕜} (hA : A.PosDef) :
    (Matrix.precondSymm A A).l2CondNumber = 1 := by
  rw [PosDef.precondSymm_self hA, l2CondNumber_one]

/-- On a nonempty finite index type, the spectral condition number of $B^{-1/2} A B^{-1/2}$ is at
most the Euclidean condition number of $B^{-1} A$. -/
theorem PosDef.l2CondNumber_precondSymm_le_l2CondNumber_inv_mul [Nonempty I]
    {A B : Matrix I I 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.precondSymm A B).l2CondNumber ≤ (B⁻¹ * A).l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  let M : Matrix I I 𝕜 := Matrix.precondSymm A B
  have hM : M.PosDef := PosDef.precondSymm hA hB
  have hS_unit : IsUnit (CFC.sqrt B) := isUnit_sqrt_of_posDef' hB
  have hBA_unit : IsUnit (B⁻¹ * A) := (isUnit_inv_of_isUnit hB.isUnit).mul hA.isUnit
  have hsim : B⁻¹ * A = (CFC.sqrt B)⁻¹ * M * CFC.sqrt B := hB.inv_mul_eq_conj_precondSymm A
  have heig_le : ∀ (i : I),
      hM.isHermitian.eigenvalues i ≤ ‖B⁻¹ * A‖ ∧
        (hM.isHermitian.eigenvalues i)⁻¹ ≤ ‖(B⁻¹ * A)⁻¹‖ := fun i ↦ by
    let v : EuclideanSpace 𝕜 I := hM.isHermitian.eigenvectorBasis i
    let u : EuclideanSpace 𝕜 I := (CFC.sqrt B)⁻¹.toEuclideanLin v
    have hv_norm : ‖v‖ = 1 := hM.isHermitian.eigenvectorBasis.norm_eq_one i
    have hu_ne : u ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by
        have h := congr_arg (CFC.sqrt B).toEuclideanLin h0
        rw [map_zero] at h
        simpa only [u, (inv_toEuclideanLin_apply' hS_unit v).2] using h
      rw [hv0, norm_zero] at hv_norm
      exact zero_ne_one hv_norm
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hMv : M.toEuclideanLin v = (hM.isHermitian.eigenvalues i : 𝕜) • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), v] using hM.isHermitian.mulVec_eigenvectorBasis i
    have hBAu : (B⁻¹ * A).toEuclideanLin u = (hM.isHermitian.eigenvalues i : 𝕜) • u := by
      rw [hsim, toEuclideanLin_mul_apply', toEuclideanLin_mul_apply']
      change (CFC.sqrt B)⁻¹.toEuclideanLin (M.toEuclideanLin
        ((CFC.sqrt B).toEuclideanLin ((CFC.sqrt B)⁻¹.toEuclideanLin v))) = _
      rw [(inv_toEuclideanLin_apply' hS_unit v).2, hMv, map_smul]
    have hlam_pos : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
    have h1 : hM.isHermitian.eigenvalues i * ‖u‖ ≤ ‖B⁻¹ * A‖ * ‖u‖ := by
      calc hM.isHermitian.eigenvalues i * ‖u‖
          = ‖(hM.isHermitian.eigenvalues i : 𝕜) • u‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hlam_pos]
        _ = ‖(B⁻¹ * A).toEuclideanLin u‖ := by rw [← hBAu]
        _ ≤ ‖B⁻¹ * A‖ * ‖u‖ := (B⁻¹ * A).l2_opNorm_mulVec u
    have hBA_inv_u : (B⁻¹ * A)⁻¹.toEuclideanLin u =
        (((hM.isHermitian.eigenvalues i)⁻¹ : ℝ) : 𝕜) • u := by
      have happly := congr_arg (B⁻¹ * A)⁻¹.toEuclideanLin hBAu
      rw [(inv_toEuclideanLin_apply' hBA_unit u).1, map_smul] at happly
      have hinv := congr_arg ((hM.isHermitian.eigenvalues i : 𝕜)⁻¹ • ·) happly
      rw [smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hlam_pos.ne'),
        one_smul, ← RCLike.ofReal_inv] at hinv
      exact hinv.symm
    have h2 : (hM.isHermitian.eigenvalues i)⁻¹ * ‖u‖ ≤ ‖(B⁻¹ * A)⁻¹‖ * ‖u‖ := by
      calc (hM.isHermitian.eigenvalues i)⁻¹ * ‖u‖
          = ‖(((hM.isHermitian.eigenvalues i)⁻¹ : ℝ) : 𝕜) • u‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hlam_pos)]
        _ = ‖(B⁻¹ * A)⁻¹.toEuclideanLin u‖ := by rw [← hBA_inv_u]
        _ ≤ ‖(B⁻¹ * A)⁻¹‖ * ‖u‖ := (B⁻¹ * A)⁻¹.l2_opNorm_mulVec u
    exact ⟨le_of_mul_le_mul_right h1 hu_pos, le_of_mul_le_mul_right h2 hu_pos⟩
  obtain ⟨i_max, hi_max⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨i_min, hi_min⟩ := hM.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  have hmax_le : hM.isHermitian.maxEigenvalue ≤ ‖B⁻¹ * A‖ :=
    hi_max ▸ (heig_le i_max).1
  have hmin_inv_le : hM.isHermitian.minEigenvalue⁻¹ ≤ ‖(B⁻¹ * A)⁻¹‖ :=
    hi_min ▸ (heig_le i_min).2
  have hmax_nn : 0 ≤ hM.isHermitian.maxEigenvalue :=
    hM.minEigenvalue_pos.le.trans hM.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [hM.l2CondNumber_eq_div_eigenvalues, div_eq_mul_inv, l2CondNumber_def]
  exact mul_le_mul hmax_le hmin_inv_le (inv_nonneg.mpr hM.minEigenvalue_pos.le) (norm_nonneg _)

end PrecondSymm

/-! ### 2. Kantorovich Inequality -/

section Kantorovich

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Kantorovich inequality** on `[m, L]`: if $M > 0$ satisfies $0 < m \le \lambda_{\min}(M)$
and $\lambda_{\max}(M) \le L$, then for every $x \in \ell^2(I, \mathbb{K})$,
$\mathrm{Re}\langle x, M x\rangle\,\mathrm{Re}\langle x, M^{-1} x\rangle
\le \frac{(m + L)^2}{4 m L}\,\|x\|_2^4$. -/
theorem PosDef.kantorovich_inner_mul_inv_le [Nonempty I] {M : Matrix I I 𝕜} (hM : M.PosDef)
    {m L : ℝ} (hm_pos : 0 < m) (hm : m ≤ hM.isHermitian.minEigenvalue)
    (hL : hM.isHermitian.maxEigenvalue ≤ L) (x : EuclideanSpace 𝕜 I) :
    RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜 ≤
      ((m + L) ^ 2 / (4 * m * L)) * ‖x‖ ^ 4 := by
  let b := hM.isHermitian.eigenvectorBasis
  let lam := hM.isHermitian.eigenvalues
  have hM_mul : ∀ i : I, M.toEuclideanLin (b i) = (lam i : 𝕜) • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), b, lam] using
      hM.isHermitian.mulVec_eigenvectorBasis i
  have hMinv_mul : ∀ i : I, M⁻¹.toEuclideanLin (b i) = (((lam i)⁻¹ : ℝ) : 𝕜) • b i := fun i ↦ by
    have hlam_pos : 0 < lam i := hM.eigenvalues_pos i
    have h1 := congr_arg M⁻¹.toEuclideanLin (hM_mul i)
    rw [(inv_toEuclideanLin_apply' hM.isUnit (b i)).1, map_smul] at h1
    have h2 := congr_arg (((lam i : 𝕜)⁻¹) • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hlam_pos.ne'),
      one_smul, ← RCLike.ofReal_inv] at h2
    exact h2.symm
  have hx_norm_sq : ‖x‖ ^ 2 = ∑ i : I, ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
    have hsum := b.sum_inner_mul_inner x x
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hsum
    have hre := congr_arg RCLike.re hsum
    rw [RCLike.ofReal_re, map_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_conj_symm x (b i), RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hxMx : RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 = ∑ i : I, lam i * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
    have hsum := b.sum_inner_mul_inner x (M.toEuclideanLin x)
    have hre := congr_arg RCLike.re hsum
    rw [map_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : ⟪b i, M.toEuclideanLin x⟫_𝕜 = (lam i : 𝕜) * ⟪b i, x⟫_𝕜 := by
      calc ⟪b i, M.toEuclideanLin x⟫_𝕜
          = ⟪M.toEuclideanLin (b i), x⟫_𝕜 := by
            rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
              hM.isHermitian.eq]
        _ = (lam i : 𝕜) * ⟪b i, x⟫_𝕜 := by
            rw [hM_mul i, inner_smul_left, RCLike.conj_ofReal]
    rw [hbi, ← inner_conj_symm x (b i), mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hxMinvx : RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜 =
      ∑ i : I, (lam i)⁻¹ * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
    have hsum := b.sum_inner_mul_inner x (M⁻¹.toEuclideanLin x)
    have hre := congr_arg RCLike.re hsum
    rw [map_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : ⟪b i, M⁻¹.toEuclideanLin x⟫_𝕜 = (((lam i)⁻¹ : ℝ) : 𝕜) * ⟪b i, x⟫_𝕜 := by
      calc ⟪b i, M⁻¹.toEuclideanLin x⟫_𝕜
          = ⟪M⁻¹.toEuclideanLin (b i), x⟫_𝕜 := by
            rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
              hM.inv.isHermitian.eq]
        _ = (((lam i)⁻¹ : ℝ) : 𝕜) * ⟪b i, x⟫_𝕜 := by
            rw [hMinv_mul i, inner_smul_left, RCLike.conj_ofReal]
    rw [hbi, ← inner_conj_symm x (b i), mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hsum_le : RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 +
      m * L * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜 ≤ (m + L) * ‖x‖ ^ 2 := by
    rw [hxMx, hxMinvx, hx_norm_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam_pos : 0 < lam i := hM.eigenvalues_pos i
    have hlo : m ≤ lam i := hm.trans (hM.isHermitian.minEigenvalue_le_eigenvalues i)
    have hhi : lam i ≤ L := (hM.isHermitian.eigenvalues_le_maxEigenvalue i).trans hL
    have hquad : lam i + m * L * (lam i)⁻¹ ≤ m + L := by
      have h0 : 0 ≤ (lam i - m) * (L - lam i) :=
        mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      have hdiv : 0 ≤ (lam i - m) * (L - lam i) / lam i := div_nonneg h0 hlam_pos.le
      have hid : (lam i - m) * (L - lam i) / lam i = (m + L) - (lam i + m * L * (lam i)⁻¹) := by
        field_simp [hlam_pos.ne']
        ring
      linarith [hid ▸ hdiv]
    have hc_nn : 0 ≤ ‖⟪b i, x⟫_𝕜‖ ^ 2 := sq_nonneg _
    calc lam i * ‖⟪b i, x⟫_𝕜‖ ^ 2 + m * L * ((lam i)⁻¹ * ‖⟪b i, x⟫_𝕜‖ ^ 2)
        = (lam i + m * L * (lam i)⁻¹) * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by ring
      _ ≤ (m + L) * ‖⟪b i, x⟫_𝕜‖ ^ 2 := mul_le_mul_of_nonneg_right hquad hc_nn
  have hL_pos : 0 < L :=
    hm_pos.trans_le (hm.trans (hM.isHermitian.minEigenvalue_le_maxEigenvalue.trans hL))
  have hmL_pos : 0 < m * L := mul_pos hm_pos hL_pos
  have ha_nn : 0 ≤ RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 := by
    rw [hxMx]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hM.eigenvalues_pos i).le (sq_nonneg _)
  have hb_nn : 0 ≤ m * L * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜 := by
    rw [hxMinvx]
    exact mul_nonneg hmL_pos.le (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr (hM.eigenvalues_pos i).le) (sq_nonneg _))
  have hamgm : 4 * (RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 *
      (m * L * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜)) ≤
      (RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 +
        m * L * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜) ^ 2 := by
    nlinarith [sq_nonneg (RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 -
      m * L * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜)]
  have hsq : (RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 +
      m * L * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜) ^ 2 ≤ ((m + L) * ‖x‖ ^ 2) ^ 2 :=
    (sq_le_sq₀ (add_nonneg ha_nn hb_nn)
      (mul_nonneg (add_pos hm_pos hL_pos).le (sq_nonneg _))).mpr hsum_le
  have h4ml : 0 < 4 * m * L := by positivity
  have hfinal := hamgm.trans hsq
  calc RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜
      = (4 * (RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 *
          (m * L * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜))) / (4 * m * L) := by
        field_simp [hm_pos.ne', hL_pos.ne']
    _ ≤ ((m + L) * ‖x‖ ^ 2) ^ 2 / (4 * m * L) := div_le_div_of_nonneg_right hfinal h4ml.le
    _ = ((m + L) ^ 2 / (4 * m * L)) * ‖x‖ ^ 4 := by ring

/-- **Kantorovich inequality** in terms of `Matrix.l2CondNumber`: for $M > 0$ on a nonempty finite
index type, $\mathrm{Re}\langle x, M x\rangle\,\mathrm{Re}\langle x, M^{-1} x\rangle \le
\frac{(\kappa_2(M) + 1)^2}{4 \kappa_2(M)}\,\|x\|_2^4$. -/
theorem PosDef.kantorovich_l2CondNumber_mul_inv_le [Nonempty I] {M : Matrix I I 𝕜} (hM : M.PosDef)
    (x : EuclideanSpace 𝕜 I) :
    RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 * RCLike.re ⟪x, M⁻¹.toEuclideanLin x⟫_𝕜 ≤
      ((M.l2CondNumber + 1) ^ 2 / (4 * M.l2CondNumber)) * ‖x‖ ^ 4 := by
  have hmin_pos : 0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos
  have hbound := hM.kantorovich_inner_mul_inv_le hmin_pos le_rfl le_rfl x
  have hcond : M.l2CondNumber = hM.isHermitian.maxEigenvalue / hM.isHermitian.minEigenvalue :=
    hM.l2CondNumber_eq_div_eigenvalues
  have hcoeff : (hM.isHermitian.minEigenvalue + hM.isHermitian.maxEigenvalue) ^ 2 /
      (4 * hM.isHermitian.minEigenvalue * hM.isHermitian.maxEigenvalue) =
      (M.l2CondNumber + 1) ^ 2 / (4 * M.l2CondNumber) := by
    have hmax_pos : 0 < hM.isHermitian.maxEigenvalue :=
      hmin_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue
    rw [hcond]
    field_simp [hmin_pos.ne', hmax_pos.ne']
    ring
  rwa [hcoeff] at hbound

end Kantorovich

/-! ### 3. Notay Distortion Factors and Perturbed Kantorovich Inequality -/

section PerturbedKantorovich

/-- Sharp distortion factor
$\gamma_{\mathrm{sharp}}(\varepsilon) = \frac{1 + \varepsilon}{1 - \varepsilon}$
arising from the optimal rank-2 metric dilation for
$\|\tilde w - \tilde z\|_2 \le \varepsilon\|\tilde z\|_2$. -/
noncomputable def notayGammaSharp (ε : ℝ) : ℝ := (1 + ε) / (1 - ε)

/-- Definitional expansion of `Matrix.notayGammaSharp`. -/
theorem notayGammaSharp_def (ε : ℝ) : notayGammaSharp ε = (1 + ε) / (1 - ε) := by rfl

/-- Notay's (2000) FCG distortion factor
$\gamma(\varepsilon) = \frac{1 + \varepsilon}{1 - \varepsilon}
\cdot \frac{(1 + \varepsilon^2)^2}{1 - \varepsilon^2}$. -/
noncomputable def notayGamma (ε : ℝ) : ℝ :=
  ((1 + ε) / (1 - ε)) * ((1 + ε ^ 2) ^ 2 / (1 - ε ^ 2))

/-- Definitional expansion of `Matrix.notayGamma`. -/
theorem notayGamma_def (ε : ℝ) :
    notayGamma ε = ((1 + ε) / (1 - ε)) * ((1 + ε ^ 2) ^ 2 / (1 - ε ^ 2)) := by rfl

@[simp, grind =] theorem notayGammaSharp_zero : notayGammaSharp 0 = 1 := by
  simp [notayGammaSharp_def]

@[simp, grind =] theorem notayGamma_zero : notayGamma 0 = 1 := by
  simp [notayGamma_def]

/-- For $0 \le \varepsilon < 1$, $1 \le \gamma_{\mathrm{sharp}}(\varepsilon)$. -/
theorem one_le_notayGammaSharp {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : 1 ≤ notayGammaSharp ε := by
  rw [notayGammaSharp_def, one_le_div (sub_pos.mpr h1)]
  linarith

/-- For $0 \le \varepsilon < 1$, $\gamma_{\mathrm{sharp}}(\varepsilon) \le \gamma(\varepsilon)$. -/
theorem notayGammaSharp_le_notayGamma {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    notayGammaSharp ε ≤ notayGamma ε := by
  rw [notayGamma_def, ← notayGammaSharp_def]
  have hgs_nn : 0 ≤ notayGammaSharp ε := (zero_le_one.trans (one_le_notayGammaSharp h0 h1))
  have he2_lt : ε ^ 2 < 1 := by nlinarith
  have hfac : 1 ≤ (1 + ε ^ 2) ^ 2 / (1 - ε ^ 2) := by
    rw [one_le_div (sub_pos.mpr he2_lt)]
    nlinarith [sq_nonneg ε]
  exact le_mul_of_one_le_right hgs_nn hfac

/-- For $0 \le \varepsilon < 1$, $1 \le \gamma(\varepsilon)$. -/
theorem one_le_notayGamma {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : 1 ≤ notayGamma ε :=
  (one_le_notayGammaSharp h0 h1).trans (notayGammaSharp_le_notayGamma h0 h1)

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma sin_angle_le_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w z : E} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hz : z ≠ 0) (hwz : ‖w - z‖ ≤ ε * ‖z‖) :
    0 < ⟪w, z⟫_ℝ ∧ (1 - ε ^ 2) * ‖w‖ ^ 2 * ‖z‖ ^ 2 ≤ ⟪w, z⟫_ℝ ^ 2 ∧ w ≠ 0 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcs : |⟪w - z, z⟫_ℝ| ≤ ‖w - z‖ * ‖z‖ := abs_real_inner_le_norm (w - z) z
  have hinner_ge : (1 - ε) * ‖z‖ ^ 2 ≤ ⟪w, z⟫_ℝ := by
    have h1' : ⟪w, z⟫_ℝ = ⟪z, z⟫_ℝ + ⟪w - z, z⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [h1', real_inner_self_eq_norm_sq]
    have hlo : -(ε * ‖z‖ ^ 2) ≤ ⟪w - z, z⟫_ℝ := by
      have := (abs_le.mp hcs).1
      nlinarith [mul_le_mul_of_nonneg_right hwz hz_pos.le]
    nlinarith
  have hwz_pos : 0 < ⟪w, z⟫_ℝ := lt_of_lt_of_le (by positivity) hinner_ge
  have hw_ne : w ≠ 0 := fun h0' ↦ by simp [h0'] at hwz_pos
  let α : ℝ := ⟪w, z⟫_ℝ / ‖z‖ ^ 2
  let u : E := w - α • z
  have hu_orth : ⟪u, z⟫_ℝ = 0 := by
    simp only [u, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, α, conj_trivial]
    field_simp [hz_pos.ne']
    ring
  have hw_decomp : w = α • z + u := by simp [u]
  have hw_sq : ‖w‖ ^ 2 = α ^ 2 * ‖z‖ ^ 2 + ‖u‖ ^ 2 := by
    conv_lhs => rw [hw_decomp]
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show ⟪α • z, u⟫_ℝ = 0 by rw [inner_smul_left, real_inner_comm, hu_orth, mul_zero]]
    ring
  have hd_sq : ‖w - z‖ ^ 2 = (α - 1) ^ 2 * ‖z‖ ^ 2 + ‖u‖ ^ 2 := by
    have hd : w - z = (α - 1) • z + u := by simp only [u, sub_smul, one_smul]; abel
    rw [hd, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      show ⟪(α - 1) • z, u⟫_ℝ = 0 by rw [inner_smul_left, real_inner_comm, hu_orth, mul_zero]]
    ring
  have hu_le : ‖u‖ ^ 2 ≤ (ε ^ 2 - (α - 1) ^ 2) * ‖z‖ ^ 2 := by
    have hd_le : ‖w - z‖ ^ 2 ≤ (ε * ‖z‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg h0 hz_pos.le) |>.mpr hwz
    linarith [hd_sq, hd_le]
  have he2_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have hcos_sq : (1 - ε ^ 2) * ‖w‖ ^ 2 ≤ α ^ 2 * ‖z‖ ^ 2 := by
    have hcalc : (1 - ε ^ 2) * (α ^ 2 * ‖z‖ ^ 2 + (ε ^ 2 - (α - 1) ^ 2) * ‖z‖ ^ 2) ≤
        α ^ 2 * ‖z‖ ^ 2 := by
      have hid : α ^ 2 - (1 - ε ^ 2) * (α ^ 2 + (ε ^ 2 - (α - 1) ^ 2)) =
          (α - (1 - ε ^ 2)) ^ 2 := by ring
      nlinarith [sq_nonneg (α - (1 - ε ^ 2)), sq_nonneg ‖z‖]
    have hmul : (1 - ε ^ 2) * ‖w‖ ^ 2 ≤
        (1 - ε ^ 2) * (α ^ 2 * ‖z‖ ^ 2 + (ε ^ 2 - (α - 1) ^ 2) * ‖z‖ ^ 2) := by
      rw [hw_sq]
      exact mul_le_mul_of_nonneg_left (by linarith) he2_nn
    exact hmul.trans hcalc
  have hfinal : (1 - ε ^ 2) * ‖w‖ ^ 2 * ‖z‖ ^ 2 ≤ ⟪w, z⟫_ℝ ^ 2 := by
    have hα : ⟪w, z⟫_ℝ = α * ‖z‖ ^ 2 := by
      simp only [α]; field_simp [hz_pos.ne']
    rw [hα, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hcos_sq (sq_nonneg ‖z‖)]
  exact ⟨hwz_pos, hfinal, hw_ne⟩

private lemma quadratic_dilation_bounds {c s a b r_sq : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hr : 0 ≤ r_sq) :
    ((1 - s) / c) * (a ^ 2 + b ^ 2 + r_sq) ≤
      c * a ^ 2 + 2 * s * a * b + ((1 + s ^ 2) / c) * b ^ 2 + r_sq ∧
    c * a ^ 2 + 2 * s * a * b + ((1 + s ^ 2) / c) * b ^ 2 + r_sq ≤
      ((1 + s) / c) * (a ^ 2 + b ^ 2 + r_sq) := by
  have hs_le : s ≤ 1 := by nlinarith [sq_nonneg c]
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs_le
  have hs2 : 0 ≤ 1 + s := by linarith
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hlam_lo : (1 - s) / c ≤ 1 := (div_le_one hc).mpr (by nlinarith [sq_nonneg (c - 1), hcs])
  have hlam_hi : 1 ≤ (1 + s) / c := (one_le_div hc).mpr (by nlinarith)
  have hlo_2d : ((1 - s) / c) * (a ^ 2 + b ^ 2) ≤
      c * a ^ 2 + 2 * s * a * b + ((1 + s ^ 2) / c) * b ^ 2 := by
    rw [← sub_nonneg]
    have hident : (c * a ^ 2 + 2 * s * a * b + ((1 + s ^ 2) / c) * b ^ 2) -
        ((1 - s) / c) * (a ^ 2 + b ^ 2) =
        s * (Real.sqrt (1 - s) * a + Real.sqrt (1 + s) * b) ^ 2 / c := by
      have hsq1 : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt hs1
      have hsq2 : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt hs2
      have hprod : Real.sqrt (1 - s) * Real.sqrt (1 + s) = c := by
        rw [← Real.sqrt_mul hs1, show (1 - s) * (1 + s) = c ^ 2 by linear_combination -hcs,
          Real.sqrt_sq hc.le]
      have hsq_exp : s * (Real.sqrt (1 - s) * a + Real.sqrt (1 + s) * b) ^ 2 =
          s * ((1 - s) * a ^ 2 + 2 * c * a * b + (1 + s) * b ^ 2) := by
        rw [add_sq, mul_pow, mul_pow, hsq1, hsq2,
          show 2 * (Real.sqrt (1 - s) * a) * (Real.sqrt (1 + s) * b) =
            2 * (Real.sqrt (1 - s) * Real.sqrt (1 + s)) * a * b by ring, hprod]
      rw [hsq_exp, ← sub_eq_zero]
      field_simp [hc.ne']
      linear_combination (a ^ 2) * hcs
    rw [hident]
    exact div_nonneg (mul_nonneg hs.le (sq_nonneg _)) hc.le
  have hhi_2d : c * a ^ 2 + 2 * s * a * b + ((1 + s ^ 2) / c) * b ^ 2 ≤
      ((1 + s) / c) * (a ^ 2 + b ^ 2) := by
    rw [← sub_nonneg]
    have hident : ((1 + s) / c) * (a ^ 2 + b ^ 2) -
        (c * a ^ 2 + 2 * s * a * b + ((1 + s ^ 2) / c) * b ^ 2) =
        s * (Real.sqrt (1 + s) * a - Real.sqrt (1 - s) * b) ^ 2 / c := by
      have hsq1 : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt hs1
      have hsq2 : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt hs2
      have hprod : Real.sqrt (1 - s) * Real.sqrt (1 + s) = c := by
        rw [← Real.sqrt_mul hs1, show (1 - s) * (1 + s) = c ^ 2 by linear_combination -hcs,
          Real.sqrt_sq hc.le]
      have hsq_exp : s * (Real.sqrt (1 + s) * a - Real.sqrt (1 - s) * b) ^ 2 =
          s * ((1 + s) * a ^ 2 - 2 * c * a * b + (1 - s) * b ^ 2) := by
        rw [sub_sq, mul_pow, mul_pow, hsq1, hsq2,
          show 2 * (Real.sqrt (1 + s) * a) * (Real.sqrt (1 - s) * b) =
            2 * (Real.sqrt (1 - s) * Real.sqrt (1 + s)) * a * b by ring, hprod]
      rw [hsq_exp, ← sub_eq_zero]
      field_simp [hc.ne']
      linear_combination -(a ^ 2) * hcs
    rw [hident]
    exact div_nonneg (mul_nonneg hs.le (sq_nonneg _)) hc.le
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hlam_lo hr],
    by nlinarith [mul_le_mul_of_nonneg_right hlam_hi hr]⟩

/-- **Perturbed two-vector Kantorovich inequality**: for real $M > 0$ with
$0 < m \le \lambda_{\min}(M)$ and $\lambda_{\max}(M) \le L$, if $\|w - z\|_2 \le \varepsilon\|z\|_2$
with $0 \le \varepsilon < 1$ and $z \ne 0$, then $0 < \langle w, z\rangle$ and
$\langle w, M w\rangle \langle z, M^{-1} z\rangle \le
\frac{(\kappa \gamma_{\mathrm{sharp}}(\varepsilon) + 1)^2}
{4 \kappa \gamma_{\mathrm{sharp}}(\varepsilon)} \langle w, z \rangle^2$ where $\kappa = L / m$. -/
theorem PosDef.perturbed_kantorovich_inner_mul_inv_le [Nonempty I] {M : Matrix I I ℝ}
    (hM : M.PosDef) {m L ε : ℝ} (hm_pos : 0 < m) (hm : m ≤ hM.isHermitian.minEigenvalue)
    (hL : hM.isHermitian.maxEigenvalue ≤ L) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {w z : EuclideanSpace ℝ I} (hz : z ≠ 0) (hwz : ‖w - z‖ ≤ ε * ‖z‖) :
    0 < ⟪w, z⟫_ℝ ∧
      ⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ ≤
        (((L / m) * notayGammaSharp ε + 1) ^ 2 / (4 * ((L / m) * notayGammaSharp ε))) *
          ⟪w, z⟫_ℝ ^ 2 := by
  obtain ⟨hwz_pos, hcos_sq, hw_ne⟩ := sin_angle_le_of_norm_sub_le hε0 hε1 hz hwz
  refine ⟨hwz_pos, ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let zhat : EuclideanSpace ℝ I := ‖z‖⁻¹ • z
  let what : EuclideanSpace ℝ I := ‖w‖⁻¹ • w
  have hzhat_norm : ‖zhat‖ = 1 := by simp [zhat, norm_smul, inv_mul_cancel₀ hz_pos.ne']
  have hwhat_norm : ‖what‖ = 1 := by simp [what, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  let c : ℝ := ⟪zhat, what⟫_ℝ
  let r : EuclideanSpace ℝ I := what - c • zhat
  have hc_pos : 0 < c := by
    have hc_eq : c = ‖w‖⁻¹ * ‖z‖⁻¹ * ⟪w, z⟫_ℝ := by
      simp only [c, zhat, what, inner_smul_left, inner_smul_right, real_inner_comm, conj_trivial]
      ring
    rw [hc_eq]
    exact mul_pos (mul_pos (inv_pos.mpr hw_pos) (inv_pos.mpr hz_pos)) hwz_pos
  have hr_orth : ⟪zhat, r⟫_ℝ = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hzhat_norm,
      one_pow, mul_one, c, sub_self]
  have hwhat_sq : 1 = c ^ 2 + ‖r‖ ^ 2 := by
    have heq : what = c • zhat + r := by simp [r]
    have h := congr_arg (fun x : EuclideanSpace ℝ I ↦ ‖x‖ ^ 2) heq
    rw [hwhat_norm, one_pow, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hzhat_norm, one_pow, mul_one, show ⟪c • zhat, r⟫_ℝ = 0 by
        rw [inner_smul_left, hr_orth, mul_zero]] at h
    linarith
  have hL_pos : 0 < L :=
    hm_pos.trans_le (hm.trans (hM.isHermitian.minEigenvalue_le_maxEigenvalue.trans hL))
  have hκ_ge : 1 ≤ L / m := (one_le_div hm_pos).mpr
    (hm.trans (hM.isHermitian.minEigenvalue_le_maxEigenvalue.trans hL))
  have hscale : ∀ (a_w a_z : ℝ),
      ⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ =
        (‖w‖ ^ 2 * ‖z‖ ^ 2) *
          (⟪what, M.toEuclideanLin what⟫_ℝ * ⟪zhat, M⁻¹.toEuclideanLin zhat⟫_ℝ) ∧
      ⟪w, z⟫_ℝ ^ 2 = (‖w‖ ^ 2 * ‖z‖ ^ 2) * c ^ 2 := fun _ _ ↦ by
    have h1 : ⟪what, M.toEuclideanLin what⟫_ℝ = ‖w‖⁻¹ ^ 2 * ⟪w, M.toEuclideanLin w⟫_ℝ := by
      simp only [what, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    have h2 : ⟪zhat, M⁻¹.toEuclideanLin zhat⟫_ℝ = ‖z‖⁻¹ ^ 2 * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ := by
      simp only [zhat, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    have h3 : c = ‖w‖⁻¹ * ‖z‖⁻¹ * ⟪w, z⟫_ℝ := by
      simp only [c, zhat, what, inner_smul_left, inner_smul_right, real_inner_comm, conj_trivial]
      ring
    refine ⟨?_, ?_⟩
    · rw [h1, h2]; field_simp [hw_pos.ne', hz_pos.ne']
    · rw [h3]; field_simp [hw_pos.ne', hz_pos.ne']
  by_cases hr0 : r = 0
  · have hc1 : c = 1 := by
      rw [hr0, norm_zero, zero_pow two_ne_zero, add_zero] at hwhat_sq
      nlinarith [sq_nonneg (c - 1)]
    have hwhat_eq : what = zhat := by
      have : what - c • zhat = 0 := hr0
      rwa [hc1, one_smul, sub_eq_zero] at this
    have hk := hM.kantorovich_inner_mul_inv_le hm_pos hm hL zhat
    rw [RCLike.re_to_real, RCLike.re_to_real, hzhat_norm, one_pow, mul_one] at hk
    have hκ_mono : (m + L) ^ 2 / (4 * m * L) ≤
        ((L / m) * notayGammaSharp ε + 1) ^ 2 / (4 * ((L / m) * notayGammaSharp ε)) := by
      have hid : (m + L) ^ 2 / (4 * m * L) = ((L / m) + 1) ^ 2 / (4 * (L / m)) := by
        field_simp [hm_pos.ne', hL_pos.ne']; ring
      rw [hid]
      set x₁ := L / m
      set x₂ := (L / m) * notayGammaSharp ε
      have hx₁ : 1 ≤ x₁ := hκ_ge
      have hx₁₂ : x₁ ≤ x₂ := le_mul_of_one_le_right (by positivity) (one_le_notayGammaSharp hε0 hε1)
      have hdiff : (x₂ + 1) ^ 2 / (4 * x₂) - (x₁ + 1) ^ 2 / (4 * x₁) =
          (x₂ - x₁) * (x₁ * x₂ - 1) / (4 * x₁ * x₂) := by
        have hx1p : 0 < x₁ := by positivity
        have hx2p : 0 < x₂ := hx1p.trans_le hx₁₂
        field_simp [hx1p.ne', hx2p.ne']; ring
      rw [← sub_nonneg, hdiff]
      have hx1p : 0 < x₁ := by positivity
      have hx2p : 0 < x₂ := hx1p.trans_le hx₁₂
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx₁₂)
        (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hx₁ (hx₁.trans hx₁₂)))) (by positivity)
    obtain ⟨hs1, hs2⟩ := hscale 0 0
    rw [hs1, hs2, hwhat_eq, hc1, one_pow, mul_one, mul_comm _ (‖w‖ ^ 2 * ‖z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (hk.trans hκ_mono) (by positivity)
  · let s : ℝ := ‖r‖
    have hs_pos : 0 < s := norm_pos_iff.mpr hr0
    have hs_le_eps : s ≤ ε := by
      have hcs_ge : (1 - ε ^ 2) * c ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg ε]
      have hc_ge : 1 - ε ^ 2 ≤ c ^ 2 := by
        have h' : (1 - ε ^ 2) * (‖w‖ ^ 2 * ‖z‖ ^ 2) ≤ c ^ 2 * (‖w‖ ^ 2 * ‖z‖ ^ 2) := by
          have := (hscale 0 0).2
          nlinarith
        exact le_of_mul_le_mul_right h' (mul_pos (sq_pos_of_pos hw_pos) (sq_pos_of_pos hz_pos))
      have hs_sq : s ^ 2 ≤ ε ^ 2 := by linarith [hwhat_sq]
      exact (sq_le_sq₀ hs_pos.le hε0).mp hs_sq
    let e₂ : EuclideanSpace ℝ I := s⁻¹ • r
    have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ hs_pos.ne', s]
    have he₁₂_orth : ⟪zhat, e₂⟫_ℝ = 0 := by
      simp only [e₂, inner_smul_right, hr_orth, mul_zero]
    have hwhat_rep : what = c • zhat + s • e₂ := by
      simp only [e₂, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, r]; abel
    let α₂₂ : ℝ := (1 + s ^ 2) / c - 1
    let S_op : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I :=
      LinearMap.id +
        (c - 1) • ((innerSL ℝ zhat).toLinearMap.smulRight zhat) +
        s • ((innerSL ℝ e₂).toLinearMap.smulRight zhat) +
        s • ((innerSL ℝ zhat).toLinearMap.smulRight e₂) +
        α₂₂ • ((innerSL ℝ e₂).toLinearMap.smulRight e₂)
    have hS_op_apply : ∀ v : EuclideanSpace ℝ I,
        S_op v = v + ((c - 1) * ⟪zhat, v⟫_ℝ) • zhat + (s * ⟪e₂, v⟫_ℝ) • zhat +
          (s * ⟪zhat, v⟫_ℝ) • e₂ + (α₂₂ * ⟪e₂, v⟫_ℝ) • e₂ := fun v ↦ by
      simp [S_op, LinearMap.smulRight_apply, smul_smul]
    have hS_op_zhat : S_op zhat = what := by
      rw [hS_op_apply, real_inner_self_eq_norm_sq, hzhat_norm, one_pow,
        show ⟪e₂, zhat⟫_ℝ = 0 by rw [real_inner_comm, he₁₂_orth],
        mul_zero, zero_smul, add_zero, mul_one, mul_one, hwhat_rep]
      module
    have hS_op_symm : ∀ u v : EuclideanSpace ℝ I, ⟪u, S_op v⟫_ℝ = ⟪S_op u, v⟫_ℝ := fun u v ↦ by
      rw [hS_op_apply, hS_op_apply]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial]
      rw [real_inner_comm zhat u, real_inner_comm e₂ u]
      ring
    let lamLo : ℝ := (1 - s) / c
    let lamHi : ℝ := (1 + s) / c
    have hs_lt : s < 1 := hs_le_eps.trans_lt hε1
    have hlamLo_pos : 0 < lamLo := div_pos (sub_pos.mpr hs_lt) hc_pos
    have hS_op_quad : ∀ v : EuclideanSpace ℝ I,
        lamLo * ‖v‖ ^ 2 ≤ ⟪v, S_op v⟫_ℝ ∧ ⟪v, S_op v⟫_ℝ ≤ lamHi * ‖v‖ ^ 2 := fun v ↦ by
      let a := ⟪zhat, v⟫_ℝ
      let b := ⟪e₂, v⟫_ℝ
      let vp := v - a • zhat - b • e₂
      have hvp1 : ⟪zhat, vp⟫_ℝ = 0 := by
        simp only [vp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hzhat_norm,
          one_pow, mul_one, he₁₂_orth, mul_zero, a, sub_self]
      have hvp2 : ⟪e₂, vp⟫_ℝ = 0 := by
        simp only [vp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₂_norm,
          one_pow, mul_one, show ⟪e₂, zhat⟫_ℝ = 0 by rw [real_inner_comm, he₁₂_orth],
          mul_zero, sub_zero, b, sub_self]
      have hv_sq : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 + ‖vp‖ ^ 2 := by
        have hv_eq : v = a • zhat + b • e₂ + vp := by simp only [vp]; abel
        have h1 : ‖a • zhat + b • e₂ + vp‖ ^ 2 = ‖a • zhat + b • e₂‖ ^ 2 + ‖vp‖ ^ 2 := by
          have hz_orth : ⟪a • zhat, vp⟫_ℝ = 0 := by rw [inner_smul_left, hvp1, mul_zero]
          have he_orth : ⟪b • e₂, vp⟫_ℝ = 0 := by rw [inner_smul_left, hvp2, mul_zero]
          rw [norm_add_sq_real, show ⟪a • zhat + b • e₂, vp⟫_ℝ = 0 by
            rw [inner_add_left, hz_orth, he_orth, add_zero], mul_zero, add_zero]
        have h2 : ‖a • zhat + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
          have hn1 : ‖a • zhat‖ = |a| := by
            rw [norm_smul, hzhat_norm, mul_one, Real.norm_eq_abs]
          have hn2 : ‖b • e₂‖ = |b| := by
            rw [norm_smul, he₂_norm, mul_one, Real.norm_eq_abs]
          have horth12 : ⟪a • zhat, b • e₂⟫_ℝ = 0 := by
            rw [inner_smul_left, inner_smul_right, he₁₂_orth, mul_zero, mul_zero]
          rw [norm_add_sq_real, hn1, hn2, sq_abs, sq_abs, horth12, mul_zero, add_zero]
        conv_lhs => rw [hv_eq, h1, h2]
      have hvS : ⟪v, S_op v⟫_ℝ =
          c * a ^ 2 + 2 * s * a * b + ((1 + s ^ 2) / c) * b ^ 2 + ‖vp‖ ^ 2 := by
        rw [hS_op_apply]
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
        rw [real_inner_comm zhat v, real_inner_comm e₂ v, hv_sq]
        dsimp only [a, b]
        simp only [α₂₂]
        ring
      rw [hv_sq, hvS]
      exact quadratic_dilation_bounds hc_pos hs_pos hwhat_sq.symm (sq_nonneg _)
    let eB := (EuclideanSpace.basisFun I ℝ).toBasis
    let S : Matrix I I ℝ := LinearMap.toMatrix eB eB S_op
    have hS_lin : S.toEuclideanLin = S_op := by
      rw [toEuclideanLin_eq_toLin_orthonormal]
      exact toLin_toMatrix eB eB S_op
    have hS_herm : S.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j
      have hei : ∀ a b : I,
          ⟪EuclideanSpace.single a (1 : ℝ),
            S.toEuclideanLin (EuclideanSpace.single b (1 : ℝ))⟫_ℝ = S a b := fun a b ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [toLpLin_apply, Matrix.mulVec_single, EuclideanSpace.single, star_trivial]
      have hT : Sᵀ i j = ⟪EuclideanSpace.single j (1 : ℝ),
          S.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
        rw [transpose_apply, hei j i]
      rw [hT, ← hei i j, hS_lin, hS_op_symm, real_inner_comm]
    have hS_pd : S.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
      let vx : EuclideanSpace ℝ I := WithLp.toLp 2 x
      have hvx : vx ≠ 0 := fun h0 ↦ hx (congr_arg WithLp.ofLp h0)
      have hdot : star x ⬝ᵥ S *ᵥ x = ⟪vx, S_op vx⟫_ℝ := by
        rw [← hS_lin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rfl
      rw [hdot]
      exact lt_of_lt_of_le (mul_pos hlamLo_pos (sq_pos_of_pos (norm_pos_iff.mpr hvx)))
        (hS_op_quad vx).1
    let R : Matrix I I ℝ := CFC.sqrt S
    have hR_herm : R.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    have hR_unit : IsUnit R := isUnit_sqrt_of_posDef' hS_pd
    have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS_pd.posSemidef.nonneg
    let M' : Matrix I I ℝ := R * M * R
    have hM'_pd : M'.PosDef := by
      have hinj : Function.Injective R.mulVec := by
        intro x y hxy
        have hdet := R.isUnit_iff_isUnit_det.mp hR_unit
        have h := congr_arg (R⁻¹ *ᵥ ·) hxy
        simpa only [mulVec_mulVec, nonsing_inv_mul R hdet, one_mulVec] using h
      rw [show M' = Rᴴ * M * R by rw [hR_herm.eq]]
      exact hM.conjTranspose_mul_mul_same hinj
    have hM'_lo : ∀ x : EuclideanSpace ℝ I, m * lamLo * ‖x‖ ^ 2 ≤ ⟪x, M'.toEuclideanLin x⟫_ℝ :=
      fun x ↦ by
        let y := R.toEuclideanLin x
        have hy_eq : ‖y‖ ^ 2 = ⟪x, S_op x⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, show ⟪y, y⟫_ℝ = ⟪x, (R * R).toEuclideanLin x⟫_ℝ by
            rw [toEuclideanLin_mul_apply', ← LinearMap.adjoint_inner_right,
              ← toEuclideanLin_conjTranspose_eq_adjoint, hR_herm.eq], hR_sq, hS_lin]
        have hMx : ⟪x, M'.toEuclideanLin x⟫_ℝ = ⟪y, M.toEuclideanLin y⟫_ℝ := by
          simp only [M', toEuclideanLin_mul_apply']
          rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hR_herm.eq]
        rw [hMx]
        have h1 : m * ‖y‖ ^ 2 ≤ ⟪y, M.toEuclideanLin y⟫_ℝ := by
          have := hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y
          rw [RCLike.re_to_real] at this
          exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans this
        calc m * lamLo * ‖x‖ ^ 2 = m * (lamLo * ‖x‖ ^ 2) := by ring
          _ ≤ m * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left (hy_eq ▸ (hS_op_quad x).1) hm_pos.le
          _ ≤ ⟪y, M.toEuclideanLin y⟫_ℝ := h1
    have hM'_hi : ∀ x : EuclideanSpace ℝ I, ⟪x, M'.toEuclideanLin x⟫_ℝ ≤ L * lamHi * ‖x‖ ^ 2 :=
      fun x ↦ by
        let y := R.toEuclideanLin x
        have hy_eq : ‖y‖ ^ 2 = ⟪x, S_op x⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, show ⟪y, y⟫_ℝ = ⟪x, (R * R).toEuclideanLin x⟫_ℝ by
            rw [toEuclideanLin_mul_apply', ← LinearMap.adjoint_inner_right,
              ← toEuclideanLin_conjTranspose_eq_adjoint, hR_herm.eq], hR_sq, hS_lin]
        have hMx : ⟪x, M'.toEuclideanLin x⟫_ℝ = ⟪y, M.toEuclideanLin y⟫_ℝ := by
          simp only [M', toEuclideanLin_mul_apply']
          rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hR_herm.eq]
        rw [hMx]
        have h1 : ⟪y, M.toEuclideanLin y⟫_ℝ ≤ L * ‖y‖ ^ 2 := by
          have := hM.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq y
          rw [RCLike.re_to_real] at this
          exact this.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
        calc ⟪y, M.toEuclideanLin y⟫_ℝ ≤ L * ‖y‖ ^ 2 := h1
          _ ≤ L * (lamHi * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hy_eq ▸ (hS_op_quad x).2) hL_pos.le
          _ = L * lamHi * ‖x‖ ^ 2 := by ring
    have hm'_le : m * lamLo ≤ hM'_pd.isHermitian.minEigenvalue :=
      hM'_pd.isHermitian.le_minEigenvalue_of_forall_le_re_inner fun x ↦ by
        rw [RCLike.re_to_real]; exact hM'_lo x
    have hL'_ge : hM'_pd.isHermitian.maxEigenvalue ≤ L * lamHi :=
      hM'_pd.isHermitian.maxEigenvalue_le_of_forall_re_inner_le fun x ↦ by
        rw [RCLike.re_to_real]; exact hM'_hi x
    let y : EuclideanSpace ℝ I := R.toEuclideanLin zhat
    have hk_M' := hM'_pd.kantorovich_inner_mul_inv_le (mul_pos hm_pos hlamLo_pos) hm'_le hL'_ge y
    rw [RCLike.re_to_real, RCLike.re_to_real] at hk_M'
    have hy_M' : ⟪y, M'.toEuclideanLin y⟫_ℝ = ⟪what, M.toEuclideanLin what⟫_ℝ := by
      have hRy : R.toEuclideanLin y = what := by
        rw [show R.toEuclideanLin y = (R * R).toEuclideanLin zhat by
          simp only [y, toEuclideanLin_mul_apply'], hR_sq, hS_lin, hS_op_zhat]
      calc ⟪y, M'.toEuclideanLin y⟫_ℝ
          = ⟪R.toEuclideanLin y, M.toEuclideanLin (R.toEuclideanLin y)⟫_ℝ := by
            simp only [M', toEuclideanLin_mul_apply']
            rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
              hR_herm.eq]
        _ = ⟪what, M.toEuclideanLin what⟫_ℝ := by rw [hRy]
    have hy_M'inv : ⟪y, M'⁻¹.toEuclideanLin y⟫_ℝ = ⟪zhat, M⁻¹.toEuclideanLin zhat⟫_ℝ := by
      have hM'inv : M'⁻¹ = R⁻¹ * M⁻¹ * R⁻¹ := by
        simp only [M', Matrix.mul_inv_rev, Matrix.mul_assoc]
      have hRyinv : R⁻¹.toEuclideanLin y = zhat :=
        (inv_toEuclideanLin_apply' hR_unit zhat).1
      calc ⟪y, M'⁻¹.toEuclideanLin y⟫_ℝ
          = ⟪R⁻¹.toEuclideanLin y, M⁻¹.toEuclideanLin (R⁻¹.toEuclideanLin y)⟫_ℝ := by
            simp only [hM'inv, toEuclideanLin_mul_apply']
            rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
              (inv_sqrt_isHermitian hS_pd).eq]
        _ = ⟪zhat, M⁻¹.toEuclideanLin zhat⟫_ℝ := by rw [hRyinv]
    have hy_norm : ‖y‖ ^ 4 = c ^ 2 := by
      have hy_sq : ‖y‖ ^ 2 = c := by
        rw [← real_inner_self_eq_norm_sq, show ⟪y, y⟫_ℝ = ⟪zhat, (R * R).toEuclideanLin zhat⟫_ℝ by
          simp only [y, toEuclideanLin_mul_apply']
          rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
            hR_herm.eq], hR_sq, hS_lin, hS_op_zhat]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hy_sq]
    rw [hy_M', hy_M'inv, hy_norm] at hk_M'
    have hlamHi_pos : 0 < lamHi := div_pos (by linarith) hc_pos
    let κ_s : ℝ := (L * lamHi) / (m * lamLo)
    have hκ_s_eq : κ_s = (L / m) * notayGammaSharp s := by
      simp only [κ_s, lamHi, lamLo, notayGammaSharp_def]
      field_simp [hm_pos.ne', hL_pos.ne', hc_pos.ne', (sub_pos.mpr hs_lt).ne']
    have hκ_s_le : κ_s ≤ (L / m) * notayGammaSharp ε := by
      rw [hκ_s_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [notayGammaSharp_def]
      exact div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr hε1) (by linarith)
    have hκ_s_ge : 1 ≤ κ_s := by
      rw [hκ_s_eq]
      exact one_le_mul_of_one_le_of_one_le hκ_ge (one_le_notayGammaSharp hs_pos.le hs_lt)
    have hcoeff_mono : (m * lamLo + L * lamHi) ^ 2 / (4 * (m * lamLo) * (L * lamHi)) ≤
        ((L / m) * notayGammaSharp ε + 1) ^ 2 / (4 * ((L / m) * notayGammaSharp ε)) := by
      have hid : (m * lamLo + L * lamHi) ^ 2 / (4 * (m * lamLo) * (L * lamHi)) =
          (κ_s + 1) ^ 2 / (4 * κ_s) := by
        simp only [κ_s]
        field_simp [hm_pos.ne', hL_pos.ne', hlamLo_pos.ne', hlamHi_pos.ne']
        ring
      rw [hid]
      set x₁ := κ_s
      set x₂ := (L / m) * notayGammaSharp ε
      have hdiff : (x₂ + 1) ^ 2 / (4 * x₂) - (x₁ + 1) ^ 2 / (4 * x₁) =
          (x₂ - x₁) * (x₁ * x₂ - 1) / (4 * x₁ * x₂) := by
        have hx1p : 0 < x₁ := by positivity
        have hx2p : 0 < x₂ := hx1p.trans_le hκ_s_le
        field_simp [hx1p.ne', hx2p.ne']; ring
      rw [← sub_nonneg, hdiff]
      have hx1p : 0 < x₁ := by positivity
      have hx2p : 0 < x₂ := hx1p.trans_le hκ_s_le
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hκ_s_le)
        (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hκ_s_ge (hκ_s_ge.trans hκ_s_le))))
        (by positivity)
    obtain ⟨hs1, hs2⟩ := hscale 0 0
    calc ⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ
        = (‖w‖ ^ 2 * ‖z‖ ^ 2) *
            (⟪what, M.toEuclideanLin what⟫_ℝ * ⟪zhat, M⁻¹.toEuclideanLin zhat⟫_ℝ) := hs1
      _ ≤ (‖w‖ ^ 2 * ‖z‖ ^ 2) *
            ((((L / m) * notayGammaSharp ε + 1) ^ 2 /
              (4 * ((L / m) * notayGammaSharp ε))) * c ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hk_M'.trans (mul_le_mul_of_nonneg_right hcoeff_mono (sq_nonneg c))) (by positivity)
      _ = (((L / m) * notayGammaSharp ε + 1) ^ 2 /
            (4 * ((L / m) * notayGammaSharp ε))) * ⟪w, z⟫_ℝ ^ 2 := by rw [hs2]; ring

/-- Square-root contraction form of `PosDef.perturbed_kantorovich_inner_mul_inv_le` using
$\gamma_{\mathrm{sharp}}(\varepsilon) = \frac{1+\varepsilon}{1-\varepsilon}$. -/
theorem PosDef.one_sub_perturbed_kantorovich_le [Nonempty I] {M : Matrix I I ℝ} (hM : M.PosDef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {w z : EuclideanSpace ℝ I} (hz : z ≠ 0)
    (hwz : ‖w - z‖ ≤ ε * ‖z‖) :
    let K := M.l2CondNumber * notayGammaSharp ε
    0 < ⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ ∧
      Real.sqrt (1 - ⟪w, z⟫_ℝ ^ 2 /
          (⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ)) ≤
        (K - 1) / (K + 1) := by
  intro K
  obtain ⟨hwz_pos, hpk⟩ := hM.perturbed_kantorovich_inner_mul_inv_le hM.minEigenvalue_pos le_rfl
    le_rfl hε0 hε1 hz hwz
  have hcond : M.l2CondNumber = hM.isHermitian.maxEigenvalue / hM.isHermitian.minEigenvalue :=
    hM.l2CondNumber_eq_div_eigenvalues
  rw [← hcond] at hpk
  change ⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ ≤
    ((K + 1) ^ 2 / (4 * K)) * ⟪w, z⟫_ℝ ^ 2 at hpk
  have hwz_sq_pos : 0 < ⟪w, z⟫_ℝ ^ 2 := sq_pos_of_pos hwz_pos
  have hK_ge : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le hM.one_le_l2CondNumber (one_le_notayGammaSharp hε0 hε1)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge
  have hden_pos : 0 < ⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ := by
    have h1 : 0 < ⟪w, M.toEuclideanLin w⟫_ℝ := by
      have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hwz_pos
      have := hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner w
      rw [RCLike.re_to_real] at this
      exact lt_of_lt_of_le
        (mul_pos hM.minEigenvalue_pos (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))) this
    have h2 : 0 < ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ := by
      have := hM.inv.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner z
      rw [RCLike.re_to_real] at this
      exact lt_of_lt_of_le
        (mul_pos hM.inv.minEigenvalue_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))) this
    exact mul_pos h1 h2
  refine ⟨hden_pos, ?_⟩
  have hratio_ge : (4 * K) / (K + 1) ^ 2 ≤
      ⟪w, z⟫_ℝ ^ 2 / (⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h := mul_le_mul_of_nonneg_left hpk (by positivity : 0 ≤ 4 * K)
    field_simp [hK_pos.ne'] at h ⊢
    linarith
  have hsub_le : 1 - ⟪w, z⟫_ℝ ^ 2 /
      (⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ) ≤ ((K - 1) / (K + 1)) ^ 2 := by
    have hid : 1 - (4 * K) / (K + 1) ^ 2 = ((K - 1) / (K + 1)) ^ 2 := by
      field_simp [(by positivity : K + 1 ≠ 0)]; ring
    linarith
  calc Real.sqrt (1 - ⟪w, z⟫_ℝ ^ 2 /
          (⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ))
      ≤ Real.sqrt (((K - 1) / (K + 1)) ^ 2) := Real.sqrt_le_sqrt hsub_le
    _ = (K - 1) / (K + 1) := Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hK_ge) (by positivity))

/-- Notay-factor version of `PosDef.one_sub_perturbed_kantorovich_le` with $\gamma(\varepsilon)$. -/
theorem PosDef.one_sub_perturbed_kantorovich_le_notay [Nonempty I] {M : Matrix I I ℝ}
    (hM : M.PosDef) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {w z : EuclideanSpace ℝ I}
    (hz : z ≠ 0) (hwz : ‖w - z‖ ≤ ε * ‖z‖) :
    let K := M.l2CondNumber * notayGamma ε
    0 < ⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ ∧
      Real.sqrt (1 - ⟪w, z⟫_ℝ ^ 2 /
          (⟪w, M.toEuclideanLin w⟫_ℝ * ⟪z, M⁻¹.toEuclideanLin z⟫_ℝ)) ≤
        (K - 1) / (K + 1) := by
  intro K
  obtain ⟨hden, hle⟩ := hM.one_sub_perturbed_kantorovich_le hε0 hε1 hz hwz
  refine ⟨hden, hle.trans ?_⟩
  set K_s := M.l2CondNumber * notayGammaSharp ε
  have hKs_le : K_s ≤ K :=
    mul_le_mul_of_nonneg_left (notayGammaSharp_le_notayGamma hε0 hε1) (l2CondNumber_nonneg M)
  have hKs_pos : 0 < K_s + 1 := by
    have := mul_pos (zero_lt_one.trans_le hM.one_le_l2CondNumber)
      (zero_lt_one.trans_le (one_le_notayGammaSharp hε0 hε1))
    linarith
  have hK_pos : 0 < K + 1 := hKs_pos.trans_le (by linarith)
  rw [← sub_nonneg]
  have hdiff : (K - 1) / (K + 1) - (K_s - 1) / (K_s + 1) =
      2 * (K - K_s) / ((K + 1) * (K_s + 1)) := by
    field_simp [hK_pos.ne', hKs_pos.ne']; ring
  rw [hdiff]
  exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hKs_le)) (mul_pos hK_pos hKs_pos).le

end PerturbedKantorovich

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section FinTwoWitness

/-- Concrete `[Nontrivial]` witness on `Matrix (Fin 2) (Fin 2) ℝ`: for `A = diagonal ![4, 1]`
and `B = diagonal ![2, 1]`, `precondSymm A B = diagonal ![2, 1]` is `PosDef` with condition number
`2`, the Kantorovich bound is attained sharply by `(1, 1)` on `A`, and the perturbed Kantorovich
bound holds strictly for `ε = 1 / 2` with `w = (1, 1/2)` and `z = (1, 0)`. -/
theorem exists_kantorovich_and_perturbed_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    A.PosDef ∧ B.PosDef ∧ ∃ (x w z : EuclideanSpace ℝ (Fin 2)),
      (precondSymm A B).PosDef ∧
      A.l2CondNumber = 4 ∧
      x ≠ 0 ∧
      ⟪x, A.toEuclideanLin x⟫_ℝ * ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ =
        ((A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber)) * ‖x‖ ^ 4 ∧
      z ≠ 0 ∧ ‖w - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ ∧
      Real.sqrt (1 - ⟪w, z⟫_ℝ ^ 2 /
          (⟪w, A.toEuclideanLin w⟫_ℝ * ⟪z, A⁻¹.toEuclideanLin z⟫_ℝ)) ≤
        (A.l2CondNumber * notayGamma (1 / 2) - 1) / (A.l2CondNumber * notayGamma (1 / 2) + 1) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAB : (precondSymm A B).PosDef := hA.precondSymm hB
  have hmin : hA.isHermitian.minEigenvalue = 1 := by
    have h := hA.isHermitian.minEigenvalue_fin_two
    have htr : A.trace = 5 := by simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hdet : A.det = 4 := by simp [A]
    simp only [RCLike.re_to_real, htr, hdet] at h
    have hsq : Real.sqrt (5 ^ 2 - 4 * 4) = 3 := by
      rw [show (5 ^ 2 - 4 * 4 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at h
    linarith
  have hmax : hA.isHermitian.maxEigenvalue = 4 := by
    have h := hA.isHermitian.add_eigenvalues_fin_two
    have htr : A.trace = 5 := by simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
    simp only [RCLike.re_to_real, htr, hmin] at h
    linarith
  have hcond : A.l2CondNumber = 4 := by
    have h1 := hA.l2CondNumber_eq_div_eigenvalues
    rw [hmin, hmax, div_one] at h1
    exact h1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx_ne : x ≠ 0 := fun h0 ↦ by simpa [x] using congr_fun (congr_arg WithLp.ofLp h0) 0
  have hz_ne : z ≠ 0 := fun h0 ↦ by simpa [z] using congr_fun (congr_arg WithLp.ofLp h0) 0
  have hA_inv : A⁻¹ = diagonal ![1 / 4, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Fin.sum_univ_two]
    norm_num
  have hxAx : ⟪x, A.toEuclideanLin x⟫_ℝ = 5 := by
    simp [x, A, PiLp.inner_apply, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hxAinvx : ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ = 5 / 4 := by
    rw [hA_inv]
    simp [x, PiLp.inner_apply, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hk_sharp : ⟪x, A.toEuclideanLin x⟫_ℝ * ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ =
      ((A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber)) * ‖x‖ ^ 4 := by
    rw [hxAx, hxAinvx, hcond, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, hx_norm_sq]
    norm_num
  have hwz_bound : ‖w - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    have hwz_sq : ‖w - z‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, z, Fin.sum_univ_two]
    have hz_sq : ‖z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [z, Fin.sum_univ_two]
    have hwz_eq : ‖w - z‖ = 1 / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hwz_sq, Real.sqrt_sq (by norm_num)]
    have hz_eq : ‖z‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hz_sq, Real.sqrt_one]
    rw [hwz_eq, hz_eq, mul_one]
  have hpert := (hA.one_sub_perturbed_kantorovich_le_notay (by norm_num) (by norm_num) hz_ne
    hwz_bound).2
  exact ⟨hA, hB, x, w, z, hAB, hcond, hx_ne, hk_sharp, hz_ne, hwz_bound, hpert⟩

end FinTwoWitness

end Matrix
