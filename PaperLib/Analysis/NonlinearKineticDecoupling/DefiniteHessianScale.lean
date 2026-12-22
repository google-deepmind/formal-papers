module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidDecouplingProof
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry

import Mathlib.Analysis.Matrix.PosDef

/-!
# Hessian Diagonalization, $C^3$ Taylor Approximation, and Pramanik–Seeger Scale Induction

Provides the spectral-geometry and scale-induction machinery needed to lift Bourgain–Demeter
$\ell^2(L^p)$ decoupling from the standard elliptic paraboloid (`stdParabDecoupling_bound`) to
general definite-Hessian $C^3$ hypersurfaces.

## Main declarations

* Grid assignment, norm, and vanishing helpers:
  `MeasureTheory.exists_parabGridIdx_close`, `MeasureTheory.norm_le_sqrt_mul_of_abs_le`,
  `MeasureTheory.eq_zero_of_support_fourier_eq_empty`.
* Positive-definite Hessian square root and spectral bounds:
  `MeasureTheory.symm_posDef_sqrt_equiv`, `MeasureTheory.iteratedFDerivWithin_two_eq_hessian`,
  `MeasureTheory.hessian_posDef_spectral_bounds`.
* Unit-cube $C^3$ Taylor and Hessian Lipschitz bounds:
  `MeasureTheory.hessian_sub_quad_le`, `MeasureTheory.taylor_two_remainder_unitCube`.
* Normalized quadratic approximation, grid-graph support, witnesses, and Pramanik–Seeger induction:
  `MeasureTheory.HasUnitScaleQuadraticApprox`,
  `MeasureTheory.hasUnitScaleQuadraticApprox_stdParaboloid`,
  `MeasureTheory.not_hasUnitScaleQuadraticApprox_zero`,
  `MeasureTheory.IsGridGraphSupported`, `MeasureTheory.isGridGraphSupported_iff`,
  `MeasureTheory.isGridGraphSupported_zero`,
  `MeasureTheory.pramanikSeeger_unitScale_decoupling`.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Grid Assignment, Norm Bounds, and Empty-Support Vanishing -/

section GridAndNormHelpers

/-- Every point $x \in [-1, 1]^m$ lies within $\ell^\infty$-distance $1 / N$ of some grid center
`parabGridCenter m N τ`. -/
lemma exists_parabGridIdx_close {m N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitFreqCube m) :
    ∃ τ : ParabGridIdx m N, ∀ i : Fin m, |x i - parabGridCenter m N τ i| ≤ (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let τ : ParabGridIdx m N := fun i ↦
    ⟨min (N - 1) ⌊(x i + 1) * (N : ℝ) / 2⌋₊,
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)⟩
  refine ⟨τ, fun i ↦ ?_⟩
  have hxi : |x i| ≤ 1 := mem_unitFreqCube_iff_abs_le.mp hx i
  have hlo : -1 ≤ x i := (abs_le.mp hxi).1
  have hhi : x i ≤ 1 := (abs_le.mp hxi).2
  have ht_nn : 0 ≤ (x i + 1) * (N : ℝ) / 2 := by nlinarith
  rw [parabGridCenter_apply]
  by_cases hfl : ⌊(x i + 1) * (N : ℝ) / 2⌋₊ ≤ N - 1
  · have hval : (τ i : ℕ) = ⌊(x i + 1) * (N : ℝ) / 2⌋₊ := min_eq_right hfl
    have hfl_le : ((τ i : ℕ) : ℝ) ≤ (x i + 1) * (N : ℝ) / 2 := by
      rw [hval]; exact Nat.floor_le ht_nn
    have hlt_fl : (x i + 1) * (N : ℝ) / 2 < ((τ i : ℕ) : ℝ) + 1 := by
      rw [hval]; exact Nat.lt_floor_add_one _
    rw [abs_le, inv_eq_one_div]
    have h1 : (2 * ((τ i : ℕ) : ℝ)) / (N : ℝ) ≤ x i + 1 := by
      rw [div_le_iff₀ hN_pos]; linarith
    have h2 : x i + 1 ≤ (2 * ((τ i : ℕ) : ℝ) + 2) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith
    have hsplit1 : (2 * ((τ i : ℕ) : ℝ) + 1) / (N : ℝ) - 1 / (N : ℝ) =
        (2 * ((τ i : ℕ) : ℝ)) / (N : ℝ) := by ring
    have hsplit2 : (2 * ((τ i : ℕ) : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) =
        (2 * ((τ i : ℕ) : ℝ) + 2) / (N : ℝ) := by ring
    constructor <;> linarith
  · push Not at hfl
    have hN_le : N ≤ ⌊(x i + 1) * (N : ℝ) / 2⌋₊ := by omega
    have hge : (N : ℝ) ≤ (x i + 1) * (N : ℝ) / 2 :=
      le_trans (by exact_mod_cast hN_le) (Nat.floor_le ht_nn)
    have hxeq : x i = 1 := by nlinarith
    have hval : (τ i : ℕ) = N - 1 := min_eq_left (Nat.le_of_lt hfl)
    have hval_r : ((τ i : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [hval, Nat.cast_sub hN, Nat.cast_one]
    rw [hxeq, hval_r]
    have hdiff : 1 - (-1 + (2 * ((N : ℝ) - 1) + 1) / (N : ℝ)) = (N : ℝ)⁻¹ := by
      field_simp [hN_pos.ne']; ring
    rw [hdiff, abs_of_pos (inv_pos.mpr hN_pos)]

/-- Euclidean norm bound from a uniform coordinate bound. -/
lemma norm_le_sqrt_mul_of_abs_le {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ i : Fin m, |v i| ≤ R) : ‖v‖ ≤ Real.sqrt (m : ℝ) * R := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin m, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (m : ℝ) * R ^ 2 := by simp
  nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg (m : ℝ)) hR]

/-- A Schwartz function whose Fourier transform has empty support is identically zero. -/
lemma eq_zero_of_support_fourier_eq_empty {n : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (h : Function.support ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ) = ∅) : g = 0 := by
  have hfg : (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) = 0 := by
    ext ξ
    by_contra hne
    exact Set.eq_empty_iff_forall_notMem.mp h ξ hne
  have hinv :=
    FourierPair.fourierInv_fourier_eq (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g
  rw [hfg, fourierInv_zero] at hinv
  exact hinv.symm

end GridAndNormHelpers

/-! ### Section 2: Symmetric Positive-Definite Square Root and Hessian Spectral Bounds -/

section SymmetricSqrtAndSpectrum

/-- Express `v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)` in the orthonormal eigenbasis of a symmetric matrix `Q`. -/
private lemma quadForm_eq_sum_eigenvalues {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hH : Q.IsHermitian) (v : EuclideanSpace ℝ (Fin m)) :
    dotProduct v.ofLp (Q.mulVec v.ofLp) =
      ∑ i : Fin m, hH.eigenvalues i * (hH.eigenvectorBasis.repr v i) ^ 2 := by
  let e := hH.eigenvectorBasis
  have hv_sum : v = ∑ i : Fin m, (e.repr v i) • e i := (e.sum_repr v).symm
  have hQv : Q.mulVec v.ofLp = ∑ j : Fin m, (e.repr v j * hH.eigenvalues j) • (e j).ofLp := by
    conv_lhs => rw [hv_sum]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis j, mul_smul]
  rw [hQv]
  conv_lhs => arg 1; rw [hv_sum, WithLp.ofLp_sum]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_smul, smul_dotProduct, dotProduct_sum]
  have hinner : ∀ j : Fin m,
      dotProduct (e i).ofLp ((e.repr v j * hH.eigenvalues j) • (e j).ofLp) =
        if j = i then e.repr v i * hH.eigenvalues i else 0 := fun j ↦ by
    rw [dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (e i).ofLp (e j).ofLp = ⟪e i, e j⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hdot, orthonormal_iff_ite.mp e.orthonormal i j]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul]
  ring

/-- Positive-definite square-root continuous linear equivalence $T = Q^{1/2}$ of a symmetric matrix
$Q$ satisfying $\lambda_{\min} \|v\|^2 \le v^\top Q v \le \lambda_{\max} \|v\|^2$. -/
theorem symm_posDef_sqrt_equiv {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) {lam_min lam_max : ℝ} (hmin : 0 < lam_min)
    (hbd : ∀ v : EuclideanSpace ℝ (Fin m),
      lam_min * ‖v‖ ^ 2 ≤ dotProduct v.ofLp (Q.mulVec v.ofLp) ∧
        dotProduct v.ofLp (Q.mulVec v.ofLp) ≤ lam_max * ‖v‖ ^ 2) :
    ∃ T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ v, ‖T v‖ ^ 2 = dotProduct v.ofLp (Q.mulVec v.ofLp)) ∧
      (∀ v, Real.sqrt lam_min * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ Real.sqrt lam_max * ‖v‖) ∧
      (∀ w, (Real.sqrt lam_max)⁻¹ * ‖w‖ ≤ ‖T.symm w‖ ∧
        ‖T.symm w‖ ≤ (Real.sqrt lam_min)⁻¹ * ‖w‖) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_, fun v ↦ ?_, fun w ↦ ?_⟩
    · simp [Subsingleton.elim v 0]
    · simp [Subsingleton.elim v 0]
    · simp [Subsingleton.elim w 0]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  have hH : Q.IsHermitian := hQ
  let e := hH.eigenvectorBasis
  have hμ_bd : ∀ i : Fin m, lam_min ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ lam_max := fun i ↦ by
    have h1 := hbd (e i)
    have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
    have heig : hH.eigenvalues i = dotProduct (e i).ofLp (Q.mulVec (e i).ofLp) := by
      simpa using hH.eigenvalues_eq i
    rw [hnorm, one_pow, mul_one, mul_one, ← heig] at h1
    exact h1
  have hμ_pos : ∀ i : Fin m, 0 < hH.eigenvalues i := fun i ↦ lt_of_lt_of_le hmin (hμ_bd i).1
  have hmax_pos : 0 < lam_max := lt_of_lt_of_le (hμ_pos ⟨0, hm⟩) (hμ_bd ⟨0, hm⟩).2
  let D_lin : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ Real.sqrt (hH.eigenvalues i) * x i
      invFun := fun x ↦ WithLp.toLp 2 fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹ * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring
      left_inv := fun x ↦ by
        ext i
        have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
        simp [← mul_assoc, inv_mul_cancel₀ hne]
      right_inv := fun x ↦ by
        ext i
        have hne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
        simp [← mul_assoc, mul_inv_cancel₀ hne] }
  let D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    D_lin.toContinuousLinearEquiv
  let T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    e.repr.toContinuousLinearEquiv.trans (D.trans e.repr.symm.toContinuousLinearEquiv)
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖T v‖ ^ 2 = dotProduct v.ofLp (Q.mulVec v.ofLp) := fun v ↦ by
    have h1 : ‖T v‖ = ‖D (e.repr v)‖ := e.repr.symm.norm_map _
    rw [h1, EuclideanSpace.norm_sq_eq, quadForm_eq_sum_eigenvalues hH v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖Real.sqrt (hH.eigenvalues i) * e.repr v i‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμ_pos i).le]
  have hT_bd : ∀ v : EuclideanSpace ℝ (Fin m),
      Real.sqrt lam_min * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ Real.sqrt lam_max * ‖v‖ := fun v ↦ by
    have h1 := hbd v
    rw [← hnorm_sq v] at h1
    constructor
    · have hsq : (Real.sqrt lam_min * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmin.le]; exact h1.1
      nlinarith [norm_nonneg (T v), mul_nonneg (Real.sqrt_nonneg lam_min) (norm_nonneg v)]
    · have hsq : ‖T v‖ ^ 2 ≤ (Real.sqrt lam_max * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmax_pos.le]
        exact h1.2
      nlinarith [norm_nonneg (T v), mul_nonneg (Real.sqrt_nonneg lam_max) (norm_nonneg v)]
  refine ⟨T, hnorm_sq, hT_bd, fun w ↦ ?_⟩
  have h1 := hT_bd (T.symm w)
  rw [T.apply_symm_apply] at h1
  have hsq_min_pos : 0 < Real.sqrt lam_min := Real.sqrt_pos.mpr hmin
  have hsq_max_pos : 0 < Real.sqrt lam_max := Real.sqrt_pos.mpr hmax_pos
  constructor
  · rw [inv_mul_le_iff₀ hsq_max_pos]; exact h1.2
  · rw [le_inv_mul_iff₀ hsq_min_pos]; exact h1.1

/-- Evaluation of the second Fréchet derivative on `![v, w]` equals the Hessian bilinear form. -/
lemma iteratedFDerivWithin_two_eq_hessian {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (v w : EuclideanSpace ℝ (Fin m)) :
    iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x ![v, w] =
      dotProduct v.ofLp ((hypersurfaceHessianMatrix φ x).mulVec w.ofLp) := by
  let B := iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x
  have hdecomp : ∀ u : EuclideanSpace ℝ (Fin m),
      u = ∑ i : Fin m, u i • EuclideanSpace.single i (1 : ℝ) := fun u ↦ by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hupd0 : ∀ u : EuclideanSpace ℝ (Fin m),
      Function.update (![0, w] : Fin 2 → EuclideanSpace ℝ (Fin m)) 0 u = ![u, w] := fun u ↦ by
    ext k; fin_cases k <;> simp
  have hupd1 : ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin m)),
      Function.update (![u₁, 0] : Fin 2 → EuclideanSpace ℝ (Fin m)) 1 u₂ = ![u₁, u₂] :=
    fun u₁ u₂ ↦ by ext k; fin_cases k <;> simp
  calc B ![v, w]
      = B (Function.update ![0, w] 0 (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ))) := by
        rw [hupd0, ← hdecomp v]
    _ = ∑ i : Fin m, v i * B ![EuclideanSpace.single i (1 : ℝ), w] := by
        change B.toMultilinearMap _ = _
        rw [B.toMultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [B.toMultilinearMap.map_update_smul, smul_eq_mul, hupd0]
        rfl
    _ = ∑ i : Fin m, v i * ∑ j : Fin m, w j *
          B ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        calc B ![EuclideanSpace.single i (1 : ℝ), w]
            = B (Function.update ![EuclideanSpace.single i (1 : ℝ), 0] 1
                (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ))) := by
              rw [hupd1, ← hdecomp w]
          _ = ∑ j : Fin m, w j *
                B ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
              change B.toMultilinearMap _ = _
              rw [B.toMultilinearMap.map_update_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [B.toMultilinearMap.map_update_smul, smul_eq_mul, hupd1]
              rfl
    _ = dotProduct v.ofLp ((hypersurfaceHessianMatrix φ x).mulVec w.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, hypersurfaceHessianMatrix_apply, B]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quantitative spectral bounds $\lambda_0 \|v\|^2 \le v^\top H(x) v \le M_1 \|v\|^2$ with
$M_1 = \max(1, M)$ and $\lambda_0 = K^{-1} M_1^{-(m - 1)}$ for a positive-semidefinite $C^3$
Hessian with $|\det H(x)| \ge K^{-1}$. -/
theorem hessian_posDef_spectral_bounds {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M K : ℝ}
    (hC3 : HasBoundedC3NormOnUnitCube m φ M)
    (hK : HasNonzeroGaussianCurvatureOnUnitCube m φ K)
    (hpos : ∀ x ∈ unitFreqCube m, (hypersurfaceHessianMatrix φ x).PosSemidef)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ unitFreqCube m) :
    let M₁ : ℝ := max 1 M
    let lam₀ : ℝ := K⁻¹ * (M₁⁻¹) ^ (m - 1)
    0 < lam₀ ∧ lam₀ ≤ 1 ∧ (hypersurfaceHessianMatrix φ x).IsSymm ∧
      ∀ v : EuclideanSpace ℝ (Fin m),
        lam₀ * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((hypersurfaceHessianMatrix φ x).mulVec v.ofLp) ∧
          dotProduct v.ofLp ((hypersurfaceHessianMatrix φ x).mulVec v.ofLp) ≤ M₁ * ‖v‖ ^ 2 := by
  intro M₁ lam₀
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left 1 M
  have hM₁_pos : 0 < M₁ := by linarith
  have hK_ge1 : 1 ≤ K := hK.1
  have hK_pos : 0 < K := by linarith
  have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
  have hlam₀_le1 : lam₀ ≤ 1 := by
    dsimp only [lam₀]
    calc K⁻¹ * (M₁⁻¹) ^ (m - 1) ≤ 1 * 1 ^ (m - 1) :=
          mul_le_mul (inv_le_one_of_one_le₀ hK_ge1)
            (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ hM₁_ge1) _)
            (by positivity) zero_le_one
      _ = 1 := by simp
  have hsymm : (hypersurfaceHessianMatrix φ x).IsSymm :=
    isSymm_hypersurfaceHessianMatrix_of_contDiffOn (hC3.2.1.of_le (by norm_num)) hx
  have hH : (hypersurfaceHessianMatrix φ x).IsHermitian := hsymm
  have hquad_ub : ∀ v : EuclideanSpace ℝ (Fin m),
      dotProduct v.ofLp ((hypersurfaceHessianMatrix φ x).mulVec v.ofLp) ≤ M₁ * ‖v‖ ^ 2 := fun v ↦ by
    rw [← iteratedFDerivWithin_two_eq_hessian v v]
    have hle := (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x).le_opNorm ![v, v]
    have hprod : ∏ i : Fin 2, ‖(![v, v] : Fin 2 → EuclideanSpace ℝ (Fin m)) i‖ = ‖v‖ ^ 2 := by
      simp [Fin.prod_univ_two, sq]
    rw [hprod] at hle
    have hbound : ‖iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) x‖ ≤ M₁ :=
      (hC3.2.2 x hx).2.2.1.trans (le_max_right 1 M)
    exact (le_abs_self _).trans (hle.trans (mul_le_mul_of_nonneg_right hbound (sq_nonneg _)))
  have heig_nn : ∀ i : Fin m, 0 ≤ hH.eigenvalues i := fun i ↦ (hpos x hx).eigenvalues_nonneg i
  have heig_le : ∀ i : Fin m, hH.eigenvalues i ≤ M₁ := fun i ↦ by
    have heq : hH.eigenvalues i = dotProduct (hH.eigenvectorBasis i).ofLp
        ((hypersurfaceHessianMatrix φ x).mulVec (hH.eigenvectorBasis i).ofLp) := by
      simpa using hH.eigenvalues_eq i
    rw [heq]
    have h1 := hquad_ub (hH.eigenvectorBasis i)
    rwa [hH.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one] at h1
  have hdet_eq : |(hypersurfaceHessianMatrix φ x).det| = ∏ i : Fin m, hH.eigenvalues i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ heig_nn i)
  have heig_ge : ∀ k : Fin m, lam₀ ≤ hH.eigenvalues k := fun k ↦ by
    have hdet_ge : K⁻¹ ≤ ∏ i : Fin m, hH.eigenvalues i := by
      rw [← hdet_eq]; exact hK.2 x hx
    have hsplit : ∏ i : Fin m, hH.eigenvalues i =
        hH.eigenvalues k * ∏ i ∈ Finset.univ.erase k, hH.eigenvalues i :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    have herase_le : ∏ i ∈ Finset.univ.erase k, hH.eigenvalues i ≤ M₁ ^ (m - 1) := by
      calc ∏ i ∈ Finset.univ.erase k, hH.eigenvalues i
          ≤ ∏ _i ∈ Finset.univ.erase k, M₁ :=
            Finset.prod_le_prod₀ (fun i _ ↦ heig_nn i) (fun i _ ↦ heig_le i)
        _ = M₁ ^ (Finset.univ.erase k).card := Finset.prod_const M₁
        _ = M₁ ^ (m - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin]
    have hmul : K⁻¹ ≤ hH.eigenvalues k * M₁ ^ (m - 1) :=
      hdet_ge.trans (hsplit ▸ mul_le_mul_of_nonneg_left herase_le (heig_nn k))
    dsimp only [lam₀]
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hM₁_pos _)]
    exact hmul
  refine ⟨hlam₀_pos, hlam₀_le1, hsymm, fun v ↦ ⟨?_, hquad_ub v⟩⟩
  rw [quadForm_eq_sum_eigenvalues hH v]
  have hnorm_eq : ‖v‖ ^ 2 = ∑ i : Fin m, (hH.eigenvectorBasis.repr v i) ^ 2 := by
    have h1 : ‖v‖ = ‖hH.eigenvectorBasis.repr v‖ := (hH.eigenvectorBasis.repr.norm_map v).symm
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_ge i) (sq_nonneg _)

end SymmetricSqrtAndSpectrum

/-! ### Section 3: $C^3$ Taylor Remainder and Hessian Lipschitz Bound on $[-1, 1]^m$ -/

section UnitCubeTaylor

/-- Helper: directional derivative along the segment `AffineMap.lineMap x₀ x` on `[0, 1]`. -/
private lemma hasDerivWithinAt_segment_fderivWithin {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin m) → F}
    (hg : DifferentiableOn ℝ g (unitFreqCube m))
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ unitFreqCube m) (hx : x ∈ unitFreqCube m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ g (AffineMap.lineMap x₀ x s))
      (fderivWithin ℝ g (unitFreqCube m) (AffineMap.lineMap x₀ x t) (x - x₀))
      (Set.Icc (0 : ℝ) 1) t := by
  have hmaps : Set.MapsTo (AffineMap.lineMap x₀ x) (Set.Icc (0 : ℝ) 1) (unitFreqCube m) :=
    (convex_unitFreqCube m).mapsTo_lineMap hx₀ hx
  have hf : HasFDerivWithinAt g (fderivWithin ℝ g (unitFreqCube m) (AffineMap.lineMap x₀ x t))
      (unitFreqCube m) (AffineMap.lineMap x₀ x t) :=
    (hg _ (hmaps ht)).hasFDerivWithinAt
  exact hf.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap hmaps

/-- Lipschitz bound on the quadratic form of the unit-cube Hessian from the $C^3$ bound. -/
theorem hessian_sub_quad_le {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ}
    (hC3 : HasBoundedC3NormOnUnitCube m φ M)
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ unitFreqCube m) (hx : x ∈ unitFreqCube m)
    (v : EuclideanSpace ℝ (Fin m)) :
    |dotProduct v.ofLp
        ((hypersurfaceHessianMatrix φ x - hypersurfaceHessianMatrix φ x₀).mulVec v.ofLp)| ≤
      M * ‖x - x₀‖ * ‖v‖ ^ 2 := by
  have hmaps : Set.MapsTo (AffineMap.lineMap x₀ x) (Set.Icc (0 : ℝ) 1) (unitFreqCube m) :=
    (convex_unitFreqCube m).mapsTo_lineMap hx₀ hx
  let eval : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m)) ℝ ![v, v]
  let h : ℝ → ℝ := fun t ↦
    iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t) ![v, v]
  let h' : ℝ → ℝ := fun t ↦
    iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t) ![x - x₀, v, v]
  have hd2 : DifferentiableOn ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m) :=
    hC3.2.1.differentiableOn_iteratedFDerivWithin (by norm_num) (uniqueDiffOn_unitFreqCube m)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' t) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have h1 := hasDerivWithinAt_segment_fderivWithin hd2 hx₀ hx ht
      have h2 : HasDerivWithinAt h
          (eval (fderivWithin ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m)
            (AffineMap.lineMap x₀ x t) (x - x₀))) (Set.Icc (0 : ℝ) 1) t :=
        eval.hasFDerivAt.comp_hasDerivWithinAt t h1
      have hder_eq : h' t = eval (fderivWithin ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m))
          (unitFreqCube m) (AffineMap.lineMap x₀ x t) (x - x₀)) := by
        change iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t)
            ![x - x₀, v, v] =
          fderivWithin ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m)
            (AffineMap.lineMap x₀ x t) (x - x₀) ![v, v]
        rw [iteratedFDerivWithin_succ_apply_left]
        rfl
      rwa [hder_eq]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h' t‖ ≤ M * ‖x - x₀‖ * ‖v‖ ^ 2 := fun t ht ↦ by
    have hle := (iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t)).le_opNorm
      ![x - x₀, v, v]
    have hprod : ∏ i : Fin 3,
        ‖(![x - x₀, v, v] : Fin 3 → EuclideanSpace ℝ (Fin m)) i‖ = ‖x - x₀‖ * ‖v‖ ^ 2 := by
      simp [Fin.prod_univ_three, sq, mul_assoc]
    rw [hprod] at hle
    rw [mul_assoc]
    exact hle.trans (mul_le_mul_of_nonneg_right (hC3.2.2 _ (hmaps ht)).2.2.2 (by positivity))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [h, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero, norm_one,
    mul_one, Real.norm_eq_abs, iteratedFDerivWithin_two_eq_hessian] at hmvt
  rwa [Matrix.sub_mulVec, dotProduct_sub]

/-- Second-order Taylor remainder bound on $[-1, 1]^m$ from `HasBoundedC3NormOnUnitCube`. -/
theorem taylor_two_remainder_unitCube {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ}
    (hC3 : HasBoundedC3NormOnUnitCube m φ M)
    {x₀ x : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ unitFreqCube m) (hx : x ∈ unitFreqCube m) :
    |φ x - φ x₀ - fderivWithin ℝ φ (unitFreqCube m) x₀ (x - x₀) -
      (1 / 2 : ℝ) * dotProduct (x - x₀).ofLp
        ((hypersurfaceHessianMatrix φ x₀).mulVec (x - x₀).ofLp)| ≤ M * ‖x - x₀‖ ^ 3 := by
  have hmaps : Set.MapsTo (AffineMap.lineMap x₀ x) (Set.Icc (0 : ℝ) 1) (unitFreqCube m) :=
    (convex_unitFreqCube m).mapsTo_lineMap hx₀ hx
  let v := x - x₀
  let g : ℝ → ℝ := fun t ↦ φ (AffineMap.lineMap x₀ x t)
  let g₁ : ℝ → ℝ := fun t ↦ fderivWithin ℝ φ (unitFreqCube m) (AffineMap.lineMap x₀ x t) v
  let g₂ : ℝ → ℝ := fun t ↦
    iteratedFDerivWithin ℝ 2 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t) ![v, v]
  let g₃ : ℝ → ℝ := fun t ↦
    iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t) ![v, v, v]
  have hd0 : DifferentiableOn ℝ φ (unitFreqCube m) :=
    hC3.2.1.differentiableOn (by norm_num)
  have hd1 : DifferentiableOn ℝ (fderivWithin ℝ φ (unitFreqCube m)) (unitFreqCube m) :=
    ((hC3.2.1.fderivWithin (uniqueDiffOn_unitFreqCube m) (m := (2 : ℕ))
      (by norm_num)).differentiableOn (by norm_num))
  have hd2 : DifferentiableOn ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m) :=
    hC3.2.1.differentiableOn_iteratedFDerivWithin (by norm_num) (uniqueDiffOn_unitFreqCube m)
  have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g₁ t) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht ↦ hasDerivWithinAt_segment_fderivWithin hd0 hx₀ hx ht
  have hg1_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g₁ (g₂ t) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have h1 := hasDerivWithinAt_segment_fderivWithin hd1 hx₀ hx ht
      have h2 : HasDerivWithinAt g₁
          (fderivWithin ℝ (fderivWithin ℝ φ (unitFreqCube m)) (unitFreqCube m)
            (AffineMap.lineMap x₀ x t) v v) (Set.Icc (0 : ℝ) 1) t :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivWithinAt t h1
      have hder_eq : g₂ t = fderivWithin ℝ (fderivWithin ℝ φ (unitFreqCube m)) (unitFreqCube m)
          (AffineMap.lineMap x₀ x t) v v :=
        iteratedFDerivWithin_two_apply' φ (uniqueDiffOn_unitFreqCube m) (hmaps ht) v v
      rwa [hder_eq]
  have hg2_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g₂ (g₃ t) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have h1 := hasDerivWithinAt_segment_fderivWithin hd2 hx₀ hx ht
      let eval2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m)) ℝ ![v, v]
      have h2 : HasDerivWithinAt g₂
          (eval2 (fderivWithin ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m)
            (AffineMap.lineMap x₀ x t) v)) (Set.Icc (0 : ℝ) 1) t :=
        eval2.hasFDerivAt.comp_hasDerivWithinAt t h1
      have hder_eq : g₃ t = eval2 (fderivWithin ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m))
          (unitFreqCube m) (AffineMap.lineMap x₀ x t) v) := by
        change iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t) ![v, v, v] =
          fderivWithin ℝ (iteratedFDerivWithin ℝ 2 φ (unitFreqCube m)) (unitFreqCube m)
            (AffineMap.lineMap x₀ x t) v ![v, v]
        rw [iteratedFDerivWithin_succ_apply_left]
        rfl
      rwa [hder_eq]
  have hg3_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g₃ t‖ ≤ M * ‖v‖ ^ 3 := fun t ht ↦ by
    have hle := (iteratedFDerivWithin ℝ 3 φ (unitFreqCube m) (AffineMap.lineMap x₀ x t)).le_opNorm
      ![v, v, v]
    have hprod : ∏ i : Fin 3, ‖(![v, v, v] : Fin 3 → EuclideanSpace ℝ (Fin m)) i‖ = ‖v‖ ^ 3 := by
      simp [Fin.prod_univ_three, pow_succ]
    rw [hprod] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (hC3.2.2 _ (hmaps ht)).2.2.2 (by positivity))
  have hg2_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g₂ t - g₂ 0‖ ≤ M * ‖v‖ ^ 3 := fun t ht ↦ by
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg2_d hg3_bd
      (Set.left_mem_Icc.mpr zero_le_one) ht
    have ht1 : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    exact hmvt.trans (by nlinarith [show 0 ≤ M * ‖v‖ ^ 3 from mul_nonneg hC3.1 (by positivity)])
  let h₁ : ℝ → ℝ := fun t ↦ g₁ t - g₁ 0 - g₂ 0 * t
  have hh1_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h₁ (g₂ t - g₂ 0) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ g₂ 0 * s) (g₂ 0) (Set.Icc (0 : ℝ) 1) t := by
        simpa using (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).const_mul (g₂ 0)
      exact (((hg1_d t ht).sub_const (g₁ 0)).sub hlin).congr (fun _ _ ↦ rfl) rfl
  have hh1_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h₁ t‖ ≤ M * ‖v‖ ^ 3 := fun t ht ↦ by
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hh1_d hg2_sub
      (Set.left_mem_Icc.mpr zero_le_one) ht
    have h0 : h₁ 0 = 0 := by simp [h₁]
    have ht1 : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    rw [h0, sub_zero] at hmvt
    exact hmvt.trans (by nlinarith [show 0 ≤ M * ‖v‖ ^ 3 from mul_nonneg hC3.1 (by positivity)])
  let h₀ : ℝ → ℝ := fun t ↦ g t - g 0 - g₁ 0 * t - (1 / 2 : ℝ) * g₂ 0 * t ^ 2
  have hh0_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h₀ (h₁ t) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ g₁ 0 * s) (g₁ 0) (Set.Icc (0 : ℝ) 1) t := by
        simpa using (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).const_mul (g₁ 0)
      have hsq : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * g₂ 0 * s ^ 2)
          (g₂ 0 * t) (Set.Icc (0 : ℝ) 1) t := by
        have hp : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * g₂ 0 * s ^ 2)
            ((1 / 2 : ℝ) * g₂ 0 * ((2 : ℕ) * t ^ (2 - 1) * 1)) (Set.Icc (0 : ℝ) 1) t :=
          (((hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).pow 2).const_mul
            ((1 / 2 : ℝ) * g₂ 0)).congr (fun _ _ ↦ rfl) rfl
        have hder : (1 / 2 : ℝ) * g₂ 0 * ((2 : ℕ) * t ^ (2 - 1) * 1) = g₂ 0 * t := by
          norm_num; ring
        rwa [hder] at hp
      exact ((((hg_d t ht).sub_const (g 0)).sub hlin).sub hsq).congr (fun _ _ ↦ rfl) rfl
  have hfinal := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hh0_d hh1_bd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0_zero : h₀ 0 = 0 := by simp [h₀]
  rw [h0_zero, sub_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hfinal
  simpa only [h₀, g, g₁, g₂, v, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    mul_one, one_pow, iteratedFDerivWithin_two_eq_hessian] using hfinal

end UnitCubeTaylor

/-! ### Section 4: Pramanik–Seeger Scale Induction -/

section PramanikSeeger

/-- Normalized quadratic approximation property on a domain $\Omega \subseteq [-1, 1]^m$:
around every basepoint $a \in \Omega$, $\varphi$ agrees with a second-order Taylor polynomial whose
symmetric Hessian $Q$ satisfies $\frac{1}{2} \|v\|^2 \le v^\top Q v \le 2 \|v\|^2$, up to error
$\|y - a\|^3$. -/
def HasUnitScaleQuadraticApprox (m : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  Ω ⊆ unitFreqCube m ∧
    ∀ a ∈ Ω, ∃ (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (Q : Matrix (Fin m) (Fin m) ℝ),
      Q.IsSymm ∧
      (∀ v : EuclideanSpace ℝ (Fin m),
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ dotProduct v.ofLp (Q.mulVec v.ofLp) ∧
          dotProduct v.ofLp (Q.mulVec v.ofLp) ≤ 2 * ‖v‖ ^ 2) ∧
      ∀ y ∈ Ω, |φ y - φ a - L (y - a) -
        (1 / 2 : ℝ) * dotProduct (y - a).ofLp (Q.mulVec (y - a).ofLp)| ≤ ‖y - a‖ ^ 3

/-- Positive witness: the standard elliptic paraboloid $\varphi(x) = \frac{1}{2} \|x\|^2$
satisfies `HasUnitScaleQuadraticApprox` on `unitFreqCube m`. -/
theorem hasUnitScaleQuadraticApprox_stdParaboloid (m : ℕ) :
    HasUnitScaleQuadraticApprox m (unitFreqCube m) (hypersurfaceStdParaboloid m) := by
  refine ⟨Set.Subset.rfl, fun a _ ↦ ⟨innerSL ℝ a, (1 : Matrix (Fin m) (Fin m) ℝ),
    Matrix.isSymm_one, fun v ↦ ?_, fun y _ ↦ ?_⟩⟩
  · have hdot : dotProduct v.ofLp ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec v.ofLp) = ‖v‖ ^ 2 := by
      rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
    rw [hdot]
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  · have hdot : dotProduct (y - a).ofLp
        ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec (y - a).ofLp) = ‖y - a‖ ^ 2 := by
      rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
    have hnorm : ‖y‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, y - a⟫ + ‖y - a‖ ^ 2 := by
      have h := norm_add_sq_real a (y - a)
      rwa [add_sub_cancel] at h
    have hzero : hypersurfaceStdParaboloid m y - hypersurfaceStdParaboloid m a -
        innerSL ℝ a (y - a) - (1 / 2 : ℝ) * dotProduct (y - a).ofLp
          ((1 : Matrix (Fin m) (Fin m) ℝ).mulVec (y - a).ofLp) = 0 := by
      rw [hypersurfaceStdParaboloid_apply, hypersurfaceStdParaboloid_apply,
        innerSL_apply_apply, hdot, hnorm]
      ring
    rw [hzero, abs_zero]
    exact pow_nonneg (norm_nonneg _) 3

/-- Negative witness: for $m \ge 1$, the identically zero phase fails
`HasUnitScaleQuadraticApprox` on `unitFreqCube m`. -/
theorem not_hasUnitScaleQuadraticApprox_zero {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasUnitScaleQuadraticApprox m (unitFreqCube m) (fun _ ↦ (0 : ℝ)) := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ unitFreqCube m :=
    interior_subset (zero_mem_interior_unitFreqCube m)
  obtain ⟨L, Q, _, hQ_bd, hQ_tay⟩ := h.2 0 h0
  let v : EuclideanSpace ℝ (Fin m) := (1 / 8 : ℝ) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have hv_norm : ‖v‖ = 1 / 8 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      PiLp.norm_single, norm_one, mul_one]
  have hv_mem : v ∈ unitFreqCube m := by
    rw [mem_unitFreqCube_iff_abs_le]
    intro i
    exact (PiLp.norm_apply_le v i).trans (by rw [hv_norm]; norm_num)
  have hnv_mem : -v ∈ unitFreqCube m := by
    rw [mem_unitFreqCube_iff_abs_le]
    intro i
    rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg]
    exact mem_unitFreqCube_iff_abs_le.mp hv_mem i
  have h1 := hQ_tay v hv_mem
  have h2 := hQ_tay (-v) hnv_mem
  simp only [sub_zero, map_neg, WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, norm_neg, hv_norm] at h1 h2
  have hlow := (hQ_bd v).1
  rw [hv_norm] at hlow
  have habs1 := abs_le.mp h1
  have habs2 := abs_le.mp h2
  linarith

/-- Canonical grid Fourier support condition at scale $N$ and aperture $A$ over $\Omega$ for a
graph phase $\varphi$. -/
def IsGridGraphSupported (m : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (A : ℝ) (N : ℕ)
    (f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : Prop :=
  ∀ τ : ParabGridIdx m N,
    Function.support ((𝓕 (f τ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
      {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
        hypersurfaceHorizProj ξ ∈ Ω ∧
        (∀ i : Fin m, |ξ i.castSucc - parabGridCenter m N τ i| ≤ A / (N : ℝ)) ∧
        |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤ A / (N : ℝ) ^ 2}

/-- Characterization of `IsGridGraphSupported` by Fourier support inclusion in each scale-$N$
grid cap around the graph of $\varphi$ over $\Omega$. -/
@[grind =]
lemma isGridGraphSupported_iff {m N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {A : ℝ}
    {f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)} :
    IsGridGraphSupported m Ω φ A N f ↔
      ∀ τ : ParabGridIdx m N,
        Function.support ((𝓕 (f τ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
          {ξ : EuclideanSpace ℝ (Fin (m + 1)) |
            hypersurfaceHorizProj ξ ∈ Ω ∧
            (∀ i : Fin m, |ξ i.castSucc - parabGridCenter m N τ i| ≤ A / (N : ℝ)) ∧
            |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤ A / (N : ℝ) ^ 2} := Iff.rfl

/-- Positive witness: the identically zero Schwartz family satisfies `IsGridGraphSupported` for
every domain, phase, aperture, and scale. -/
theorem isGridGraphSupported_zero (m : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (A : ℝ) (N : ℕ) :
    IsGridGraphSupported m Ω φ A N (fun _ ↦ 0) := by
  intro τ ξ hξ
  simp only [Function.mem_support, FourierTransform.fourier_zero, zero_apply,
    ne_eq, not_true_eq_false] at hξ

/-- Invertible linear shear-and-scaling equivalence
`(ζ', ζ_last) ↦ (R • T⁻¹ ζ', L (R • T⁻¹ ζ') + R^2 * ζ_last)` used in the quadratic step. -/
private noncomputable def quadStepCLE {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {R : ℝ} (hR : 0 < R) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ζ ↦ WithLp.toLp 2 <| Fin.snoc
        (fun i : Fin m ↦ (R • T.symm (hypersurfaceHorizProj ζ)) i)
        (L (R • T.symm (hypersurfaceHorizProj ζ)) + R ^ 2 * ζ (Fin.last m))
      invFun := fun w ↦ WithLp.toLp 2 <| Fin.snoc
        (fun i : Fin m ↦ (R⁻¹ • T (hypersurfaceHorizProj w)) i)
        ((R ^ 2)⁻¹ * (w (Fin.last m) - L (hypersurfaceHorizProj w)))
      map_add' := fun x y ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last, map_add, smul_add]
          ring
        · simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc, map_add, smul_add]
      map_smul' := fun c x ↦ by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_last,
            map_smul, RingHom.id_apply]
          ring
        · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
            map_smul, RingHom.id_apply]
          ring
      left_inv := fun ζ ↦ by
        have hhor : hypersurfaceHorizProj (WithLp.toLp 2 <| Fin.snoc
            (fun i : Fin m ↦ (R • T.symm (hypersurfaceHorizProj ζ)) i)
            (L (R • T.symm (hypersurfaceHorizProj ζ)) + R ^ 2 * ζ (Fin.last m))) =
            R • T.symm (hypersurfaceHorizProj ζ) := by
          ext i; simp [hypersurfaceHorizProj_apply]
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [Fin.snoc_last, hhor, add_sub_cancel_left]
          field_simp [hR.ne']
        · dsimp only
          rw [Fin.snoc_castSucc, hhor]
          simp only [map_smul, T.apply_symm_apply, smul_smul, inv_mul_cancel₀ hR.ne',
            one_smul, hypersurfaceHorizProj_apply]
      right_inv := fun w ↦ by
        have hhor : hypersurfaceHorizProj (WithLp.toLp 2 <| Fin.snoc
            (fun i : Fin m ↦ (R⁻¹ • T (hypersurfaceHorizProj w)) i)
            ((R ^ 2)⁻¹ * (w (Fin.last m) - L (hypersurfaceHorizProj w)))) =
            R⁻¹ • T (hypersurfaceHorizProj w) := by
          ext i; simp [hypersurfaceHorizProj_apply]
        have hT : R • T.symm (R⁻¹ • T (hypersurfaceHorizProj w)) = hypersurfaceHorizProj w := by
          rw [map_smul, T.symm_apply_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [Fin.snoc_last, hhor, hT]
          field_simp [hR.ne']; ring
        · simp only [Fin.snoc_castSucc, hhor, hT, hypersurfaceHorizProj_apply] }

private lemma quadStepCLE_horiz {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {R : ℝ} (hR : 0 < R)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) :
    hypersurfaceHorizProj (quadStepCLE T L hR ζ) = R • T.symm (hypersurfaceHorizProj ζ) := by
  ext i; simp [quadStepCLE, hypersurfaceHorizProj_apply]

private lemma quadStepCLE_last {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {R : ℝ} (hR : 0 < R)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) :
    quadStepCLE T L hR ζ (Fin.last m) =
      L (R • T.symm (hypersurfaceHorizProj ζ)) + R ^ 2 * ζ (Fin.last m) := by
  simp [quadStepCLE]

/-- Single quadratic step: decouples a family of scale-$N$ pieces localized in one scale-$N_1$ cell
using one call to `stdParabDecoupling_bound` at scale $N_2 = \lceil N / N_1 \rceil_+$. -/
private lemma pramanikSeeger_quad_step {m : ℕ} (hm : 1 ≤ m) {p A : ℝ}
    (hp2 : 2 ≤ p) (hA : 2 ≤ A)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (happrox : HasUnitScaleQuadraticApprox m Ω φ)
    {N N₁ : ℕ} (hN : 1 ≤ N) (hN₁ : 1 ≤ N₁) (hN₁_le : 2 * N₁ ≤ N)
    (hN₁_cube : (N : ℝ) ^ 2 ≤ (N₁ : ℝ) ^ 3)
    {a : ParabGridIdx m N₁} {S_a : Finset (ParabGridIdx m N)}
    (f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hf_supp : IsGridGraphSupported m Ω φ A N f)
    (hSa_close : ∀ τ ∈ S_a, ∀ ξ ∈ Function.support ((𝓕 (f τ) : 𝓢(_, ℂ)) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ),
      ∀ i : Fin m, |ξ i.castSucc - parabGridCenter m N₁ a i| ≤ A / (N₁ : ℝ))
    {N₂ : ℕ} (hN₂_def : N₂ = ⌈(N : ℝ) / (N₁ : ℝ)⌉₊)
    {A_parab D_parab : ℝ}
    (hAparab : max 3 (A + (2 * Real.sqrt (m : ℝ) * A) ^ 3) ≤ A_parab)
    (hD_pos : 0 < D_parab)
    (hparab_dec : StdParabDecoupling m p A_parab N₂ D_parab) :
    let K_fib : ℕ := (2 * ⌈(16 * (m : ℝ) + 2) * A⌉₊ + 1) ^ m
    eLpNorm (∑ τ ∈ S_a, (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (D_parab * (K_fib : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ τ ∈ S_a, eLpNorm (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  intro K_fib
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
  have hA_pos : 0 < A := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN₂_ge_div : (N : ℝ) / (N₁ : ℝ) ≤ (N₂ : ℝ) := by
    rw [hN₂_def]; exact Nat.le_ceil _
  have hN₂_ge2 : (2 : ℝ) ≤ (N₂ : ℝ) := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) / (N₁ : ℝ) := by
      rw [le_div_iff₀ hN₁_pos]; exact_mod_cast hN₁_le
    exact h1.trans hN₂_ge_div
  have hN₂_ge1 : 1 ≤ N₂ := by
    have : (1 : ℝ) ≤ (N₂ : ℝ) := by linarith
    exact_mod_cast this
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂_ge1
  have hN₂_le_two_div : (N₂ : ℝ) ≤ 2 * ((N : ℝ) / (N₁ : ℝ)) := by
    rw [hN₂_def]
    have hceil : (⌈(N : ℝ) / (N₁ : ℝ)⌉₊ : ℝ) < (N : ℝ) / (N₁ : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hge2 : (2 : ℝ) ≤ (N : ℝ) / (N₁ : ℝ) := by
      rw [le_div_iff₀ hN₁_pos]; exact_mod_cast hN₁_le
    linarith
  have hN1N2_ge : (N : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN₂_ge_div hN₁_pos.le
    rwa [mul_div_cancel₀ _ hN₁_pos.ne'] at this
  have hN1_div_N_le : (N₁ : ℝ) / (N : ℝ) ≤ 2 / (N₂ : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hN₂_pos]
    have := mul_le_mul_of_nonneg_left hN₂_le_two_div hN₁_pos.le
    have heq : (N₁ : ℝ) * (2 * ((N : ℝ) / (N₁ : ℝ))) = 2 * (N : ℝ) := by
      field_simp [hN₁_pos.ne']
    linarith
  -- Filter to tiles whose Fourier support is nonempty
  let S_ne : Finset (ParabGridIdx m N) :=
    S_a.filter fun τ ↦ (Function.support ((𝓕 (f τ) : 𝓢(_, ℂ)) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ)).Nonempty
  have hsum_eq : (∑ τ ∈ S_a, (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
      ∑ τ ∈ S_ne, (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    ext x; simp only [Finset.sum_apply]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun τ hτ hnot ↦ ?_
    have hempty : Function.support ((𝓕 (f τ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) = ∅ := by
      simp only [S_ne, Finset.mem_filter, hτ, true_and, Set.not_nonempty_iff_eq_empty] at hnot
      exact hnot
    rw [eq_zero_of_support_fourier_eq_empty (f τ) hempty]; rfl
  by_cases hSne_empty : S_ne = ∅
  · rw [hsum_eq, hSne_empty, Finset.sum_empty, eLpNorm_zero]; exact bot_le
  obtain ⟨τ_star, hτ_star⟩ := Finset.ne_empty_iff_nonempty.mp hSne_empty
  have hτ_star_ne := (Finset.mem_filter.mp hτ_star).2
  have hτ_star_Sa := (Finset.mem_filter.mp hτ_star).1
  obtain ⟨ξ_star, hξ_star⟩ := hτ_star_ne
  let y_a : EuclideanSpace ℝ (Fin m) := hypersurfaceHorizProj ξ_star
  have hy_a_mem : y_a ∈ Ω := (hf_supp τ_star hξ_star).1
  have hy_a_close : ∀ i : Fin m, |y_a i - parabGridCenter m N₁ a i| ≤ A / (N₁ : ℝ) :=
    hSa_close τ_star hτ_star_Sa ξ_star hξ_star
  obtain ⟨L, Q, hQ_symm, hQ_bd, hQ_tay⟩ := happrox.2 y_a hy_a_mem
  obtain ⟨T, hT_sq, hT_bd, hT_inv_bd⟩ :=
    symm_posDef_sqrt_equiv hQ_symm (by norm_num : (0 : ℝ) < 1 / 2) hQ_bd
  have hT_norm_le : ∀ v, ‖T v‖ ≤ 2 * ‖v‖ := fun v ↦
    (hT_bd v).2.trans (mul_le_mul_of_nonneg_right
      (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩) (norm_nonneg v))
  have hTinv_norm_le : ∀ w, ‖T.symm w‖ ≤ 2 * ‖w‖ := fun w ↦
    (hT_inv_bd w).2.trans (mul_le_mul_of_nonneg_right (by
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) zero_lt_two,
        Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num) (norm_nonneg w))
  let R : ℝ := 4 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_sq_ge : ((N₁ : ℝ) ^ 2)⁻¹ * 4 ≤ R ^ 2 := by
    dsimp only [R]
    have h1 : 1 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have h2 : 16 * (m : ℝ) * A ^ 2 ≥ 4 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  let B : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    quadStepCLE T L hR_pos
  let ξ₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ y_a i) (φ y_a))
  have hξ₀_hor : hypersurfaceHorizProj ξ₀ = y_a := by ext i; simp [ξ₀, hypersurfaceHorizProj_apply]
  have hξ₀_last : ξ₀ (Fin.last m) = φ y_a := by simp [ξ₀]
  -- Assign every τ ∈ S_ne to a witness y_τ and standard paraboloid grid cell b_map τ
  have hchoose : ∀ τ : ParabGridIdx m N, ∃ b : ParabGridIdx m N₂,
      τ ∈ S_ne → ∃ y_τ : EuclideanSpace ℝ (Fin m),
        y_τ ∈ Ω ∧ (∀ i : Fin m, |y_τ i - parabGridCenter m N τ i| ≤ A / (N : ℝ)) ∧
        (∀ i : Fin m,
          |(R⁻¹ • T (y_τ - y_a)) i - parabGridCenter m N₂ b i| ≤ (N₂ : ℝ)⁻¹) := fun τ ↦ by
    by_cases hτ : τ ∈ S_ne
    · obtain ⟨ξ_τ, hξ_τ⟩ := (Finset.mem_filter.mp hτ).2
      have hτ_Sa : τ ∈ S_a := (Finset.mem_filter.mp hτ).1
      let y_τ := hypersurfaceHorizProj ξ_τ
      have hy_τ_Ω : y_τ ∈ Ω := (hf_supp τ hξ_τ).1
      have hy_τ_c : ∀ i : Fin m, |y_τ i - parabGridCenter m N τ i| ≤ A / (N : ℝ) :=
        (hf_supp τ hξ_τ).2.1
      have hy_τ_close : ∀ i : Fin m, |y_τ i - y_a i| ≤ 2 * A / (N₁ : ℝ) := fun i ↦ by
        have h1 : |y_τ i - parabGridCenter m N₁ a i| ≤ A / (N₁ : ℝ) := by
          simpa [y_τ, hypersurfaceHorizProj_apply] using hSa_close τ hτ_Sa ξ_τ hξ_τ i
        have h2 := hy_a_close i
        have htri := abs_sub_le (y_τ i) (parabGridCenter m N₁ a i) (y_a i)
        rw [abs_sub_comm (parabGridCenter m N₁ a i) (y_a i)] at htri
        linarith [show 2 * A / (N₁ : ℝ) = A / (N₁ : ℝ) + A / (N₁ : ℝ) by ring]
      have hnorm_y : ‖y_τ - y_a‖ ≤ 2 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ) := by
        have := norm_le_sqrt_mul_of_abs_le (v := y_τ - y_a) (R := 2 * A / (N₁ : ℝ))
          (by positivity) hy_τ_close
        linarith [show Real.sqrt (m : ℝ) * (2 * A / (N₁ : ℝ)) =
          2 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ) by ring]
      have hζ_mem : R⁻¹ • T (y_τ - y_a) ∈ unitFreqCube m := by
        rw [mem_unitFreqCube_iff_abs_le]
        intro i
        have h1 : |(R⁻¹ • T (y_τ - y_a)) i| ≤ ‖R⁻¹ • T (y_τ - y_a)‖ :=
          PiLp.norm_apply_le (R⁻¹ • T (y_τ - y_a)) i
        have h2 : ‖R⁻¹ • T (y_τ - y_a)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
          have hTle := hT_norm_le (y_τ - y_a)
          have hmul : R⁻¹ * ‖T (y_τ - y_a)‖ ≤ R⁻¹ * (2 * (2 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left (hTle.trans (mul_le_mul_of_nonneg_left hnorm_y zero_le_two))
              (inv_pos.mpr hR_pos).le
          have heq : R⁻¹ * (2 * (2 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ))) = 1 := by
            dsimp only [R]
            field_simp [hN₁_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne', hA_pos.ne']
            ring
          linarith
        exact h1.trans h2
      obtain ⟨b, hb⟩ := exists_parabGridIdx_close hN₂_ge1 hζ_mem
      exact ⟨b, fun _ ↦ ⟨y_τ, hy_τ_Ω, hy_τ_c, hb⟩⟩
    · exact ⟨fun _ ↦ ⟨0, hN₂_ge1⟩, fun h ↦ (hτ h).elim⟩
  choose b_map hb_map using hchoose
  -- Define grouped transformed Schwartz functions on ParabGridIdx m N₂
  let g_tile : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun τ ↦ freqAffineSchwartz B ξ₀ (f τ)
  let G : ParabGridIdx m N₂ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun b ↦ ∑ τ ∈ S_ne.filter (fun τ ↦ b_map τ = b), g_tile τ
  have hG_supp : IsParabGridSupported A_parab G := fun b ζ hζ ↦ by
    rw [Function.mem_support, show (𝓕 (G b) : 𝓢(_, ℂ)) ζ =
      ∑ τ ∈ S_ne.filter (fun τ ↦ b_map τ = b), (𝓕 (g_tile τ) : 𝓢(_, ℂ)) ζ by
        dsimp only [G]; rw [FourierTransform.fourier_sum, sum_apply]] at hζ
    obtain ⟨τ, hτ_mem, hτ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hζ
    have hτ_Sne : τ ∈ S_ne := (Finset.mem_filter.mp hτ_mem).1
    have hτ_b : b_map τ = b := (Finset.mem_filter.mp hτ_mem).2
    have hτ_Sa : τ ∈ S_a := (Finset.mem_filter.mp hτ_Sne).1
    have hτ_supp : ζ ∈ Function.support
        ((𝓕 (g_tile τ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := hτ_ne
    rw [mem_support_fourier_freqAffineSchwartz_iff] at hτ_supp
    have hsupp_ξ := hf_supp τ hτ_supp
    let ξ := B ζ + ξ₀
    let y := hypersurfaceHorizProj ξ
    have hy_eq : y = y_a + R • T.symm (hypersurfaceHorizProj ζ) := by
      dsimp only [y, ξ, B]
      rw [map_add, quadStepCLE_horiz, hξ₀_hor, add_comm]
    have hζ_hor_eq : hypersurfaceHorizProj ζ = R⁻¹ • T (y - y_a) := by
      rw [hy_eq, add_sub_cancel_left, map_smul, T.apply_symm_apply, smul_smul,
        inv_mul_cancel₀ hR_pos.ne', one_smul]
    obtain ⟨y_τ, _, hy_τ_c, hy_τ_b⟩ := hb_map τ hτ_Sne
    rw [hτ_b] at hy_τ_b
    rw [mem_parabGridCap_iff]
    constructor
    · intro i
      have hy_diff : ∀ j : Fin m, |y j - y_τ j| ≤ 2 * A / (N : ℝ) := fun j ↦ by
        have h1 : |y j - parabGridCenter m N τ j| ≤ A / (N : ℝ) := by
          simpa [y, ξ, hypersurfaceHorizProj_apply] using hsupp_ξ.2.1 j
        have h2 := hy_τ_c j
        have htri := abs_sub_le (y j) (parabGridCenter m N τ j) (y_τ j)
        rw [abs_sub_comm (parabGridCenter m N τ j) (y_τ j)] at htri
        linarith [show 2 * A / (N : ℝ) = A / (N : ℝ) + A / (N : ℝ) by ring]
      have hnorm_diff : ‖y - y_τ‖ ≤ 2 * Real.sqrt (m : ℝ) * A / (N : ℝ) := by
        have := norm_le_sqrt_mul_of_abs_le (v := y - y_τ) (R := 2 * A / (N : ℝ))
          (by positivity) hy_diff
        linarith [show Real.sqrt (m : ℝ) * (2 * A / (N : ℝ)) =
          2 * Real.sqrt (m : ℝ) * A / (N : ℝ) by ring]
      have hζ_diff : |ζ i.castSucc - (R⁻¹ • T (y_τ - y_a)) i| ≤ 2 / (N₂ : ℝ) := by
        have hsub : hypersurfaceHorizProj ζ - R⁻¹ • T (y_τ - y_a) = R⁻¹ • T (y - y_τ) := by
          rw [hζ_hor_eq, ← smul_sub, ← map_sub]
          congr 2; abel
        have h1 : |ζ i.castSucc - (R⁻¹ • T (y_τ - y_a)) i| ≤
            ‖hypersurfaceHorizProj ζ - R⁻¹ • T (y_τ - y_a)‖ := by
          simpa [hypersurfaceHorizProj_apply] using
            PiLp.norm_apply_le (hypersurfaceHorizProj ζ - R⁻¹ • T (y_τ - y_a)) i
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)] at h1
        have h2 : R⁻¹ * ‖T (y - y_τ)‖ ≤ (N₁ : ℝ) / (N : ℝ) := by
          have hTle := hT_norm_le (y - y_τ)
          have hmul := mul_le_mul_of_nonneg_left
            (hTle.trans (mul_le_mul_of_nonneg_left hnorm_diff zero_le_two))
            (inv_pos.mpr hR_pos).le
          have heq : R⁻¹ * (2 * (2 * Real.sqrt (m : ℝ) * A / (N : ℝ))) = (N₁ : ℝ) / (N : ℝ) := by
            dsimp only [R]
            field_simp [hN₁_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne', hA_pos.ne', hN_pos.ne']
            ring
          linarith
        exact h1.trans (h2.trans hN1_div_N_le)
      have htri := abs_sub_le (ζ i.castSucc) ((R⁻¹ • T (y_τ - y_a)) i) (parabGridCenter m N₂ b i)
      have hb_i := hy_τ_b i
      rw [inv_eq_one_div (N₂ : ℝ)] at hb_i
      have h3 : 3 / (N₂ : ℝ) ≤ A_parab / (N₂ : ℝ) :=
        div_le_div_of_nonneg_right ((le_max_left _ _).trans hAparab) hN₂_pos.le
      linarith [show 3 / (N₂ : ℝ) = 2 / (N₂ : ℝ) + 1 / (N₂ : ℝ) by ring]
    · -- Vertical paraboloid distance
      have hlast : ξ (Fin.last m) = φ y_a + L (y - y_a) + R ^ 2 * ζ (Fin.last m) := by
        dsimp only [ξ, B]
        rw [WithLp.ofLp_add, Pi.add_apply, quadStepCLE_last, hξ₀_last, hy_eq, add_sub_cancel_left]
        ring
      have hquad_eq : (1 / 2 : ℝ) * dotProduct (y - y_a).ofLp (Q.mulVec (y - y_a).ofLp) =
          R ^ 2 * hypersurfaceStdParaboloid m (hypersurfaceHorizProj ζ) := by
        rw [← hT_sq (y - y_a), hypersurfaceStdParaboloid_apply]
        have hTv : T (y - y_a) = R • hypersurfaceHorizProj ζ := by
          rw [hy_eq, add_sub_cancel_left, map_smul, T.apply_symm_apply]
        rw [hTv, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mul_pow]
        ring
      have hy_close : ∀ i : Fin m, |y i - y_a i| ≤ 2 * A / (N₁ : ℝ) := fun i ↦ by
        have h1 : |y i - parabGridCenter m N₁ a i| ≤ A / (N₁ : ℝ) := by
          simpa [y, hypersurfaceHorizProj_apply] using hSa_close τ hτ_Sa ξ hτ_supp i
        have h2 := hy_a_close i
        have htri := abs_sub_le (y i) (parabGridCenter m N₁ a i) (y_a i)
        rw [abs_sub_comm (parabGridCenter m N₁ a i) (y_a i)] at htri
        linarith [show 2 * A / (N₁ : ℝ) = A / (N₁ : ℝ) + A / (N₁ : ℝ) by ring]
      have hnorm_y : ‖y - y_a‖ ≤ 2 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ) := by
        have := norm_le_sqrt_mul_of_abs_le (v := y - y_a) (R := 2 * A / (N₁ : ℝ))
          (by positivity) hy_close
        linarith [show Real.sqrt (m : ℝ) * (2 * A / (N₁ : ℝ)) =
          2 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ) by ring]
      have htay := hQ_tay y hsupp_ξ.1
      have hrem_le : ‖y - y_a‖ ^ 3 ≤ (2 * Real.sqrt (m : ℝ) * A) ^ 3 / (N : ℝ) ^ 2 := by
        calc ‖y - y_a‖ ^ 3
            ≤ (2 * Real.sqrt (m : ℝ) * A / (N₁ : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_y 3
          _ = (2 * Real.sqrt (m : ℝ) * A) ^ 3 / (N₁ : ℝ) ^ 3 := div_pow _ _ _
          _ ≤ (2 * Real.sqrt (m : ℝ) * A) ^ 3 / (N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hN₁_cube
      have hR2_diff : R ^ 2 * |ζ (Fin.last m) -
            hypersurfaceStdParaboloid m (hypersurfaceHorizProj ζ)| ≤
          (A + (2 * Real.sqrt (m : ℝ) * A) ^ 3) / (N : ℝ) ^ 2 := by
        have heq : R ^ 2 * (ζ (Fin.last m) -
              hypersurfaceStdParaboloid m (hypersurfaceHorizProj ζ)) =
            (ξ (Fin.last m) - φ y) +
              (φ y - φ y_a - L (y - y_a) -
                (1 / 2 : ℝ) * dotProduct (y - y_a).ofLp (Q.mulVec (y - y_a).ofLp)) := by
          rw [hlast, hquad_eq]; ring
        rw [← abs_of_pos (sq_pos_of_pos hR_pos), ← abs_mul, heq]
        have htri := abs_add_le (ξ (Fin.last m) - φ y)
          (φ y - φ y_a - L (y - y_a) -
            (1 / 2 : ℝ) * dotProduct (y - y_a).ofLp (Q.mulVec (y - y_a).ofLp))
        have hvert := hsupp_ξ.2.2
        linarith [show (A + (2 * Real.sqrt (m : ℝ) * A) ^ 3) / (N : ℝ) ^ 2 =
          A / (N : ℝ) ^ 2 + (2 * Real.sqrt (m : ℝ) * A) ^ 3 / (N : ℝ) ^ 2 by ring]
      have hdiv_R2 : |ζ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ζ)| ≤
          ((A + (2 * Real.sqrt (m : ℝ) * A) ^ 3) / (N : ℝ) ^ 2) / R ^ 2 := by
        rwa [le_div_iff₀' (sq_pos_of_pos hR_pos)]
      refine hdiv_R2.trans ?_
      have hscale : ((A + (2 * Real.sqrt (m : ℝ) * A) ^ 3) / (N : ℝ) ^ 2) / R ^ 2 ≤
          (A + (2 * Real.sqrt (m : ℝ) * A) ^ 3) / (N₂ : ℝ) ^ 2 := by
        have hnum_nn : 0 ≤ A + (2 * Real.sqrt (m : ℝ) * A) ^ 3 := by positivity
        have h1 : 4 * ((N : ℝ) / (N₁ : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 * R ^ 2 := by
          calc 4 * ((N : ℝ) / (N₁ : ℝ)) ^ 2
              = (N : ℝ) ^ 2 * (((N₁ : ℝ) ^ 2)⁻¹ * 4) := by rw [div_pow, div_eq_mul_inv]; ring
            _ ≤ (N : ℝ) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hR_sq_ge (sq_nonneg (N : ℝ))
        have h2 : (N₂ : ℝ) ^ 2 ≤ 4 * ((N : ℝ) / (N₁ : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ hN₂_pos.le hN₂_le_two_div 2
          rw [mul_pow] at this; norm_num at this; exact this
        rw [div_div]
        exact div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hN₂_pos) (h2.trans h1)
      exact hscale.trans (div_le_div_of_nonneg_right ((le_max_right _ _).trans hAparab)
        (sq_nonneg _))
  -- Fiber cardinality bound
  have hfib_card : ∀ b : ParabGridIdx m N₂,
      (S_ne.filter (fun τ ↦ b_map τ = b)).card ≤ K_fib := fun b ↦ by
    let F_b := S_ne.filter (fun τ ↦ b_map τ = b)
    by_cases hFb : F_b = ∅
    · simp [F_b, hFb]
    obtain ⟨τ₀, hτ₀⟩ := Finset.ne_empty_iff_nonempty.mp hFb
    have hτ₀_Sne : τ₀ ∈ S_ne := (Finset.mem_filter.mp hτ₀).1
    have hτ₀_b : b_map τ₀ = b := (Finset.mem_filter.mp hτ₀).2
    obtain ⟨y₀, _, hy₀_c, hy₀_b⟩ := hb_map τ₀ hτ₀_Sne
    rw [hτ₀_b] at hy₀_b
    let L_int : ℕ := ⌈(16 * (m : ℝ) + 2) * A⌉₊
    let box : Finset (ParabGridIdx m N) := Finset.univ.filter fun τ ↦
      ∀ i : Fin m, |(τ i : ℤ) - (τ₀ i : ℤ)| ≤ (L_int : ℤ)
    have hsub : F_b ⊆ box := fun τ hτ ↦ by
      have hτ_Sne : τ ∈ S_ne := (Finset.mem_filter.mp hτ).1
      have hτ_b : b_map τ = b := (Finset.mem_filter.mp hτ).2
      obtain ⟨y, _, hy_c, hy_b⟩ := hb_map τ hτ_Sne
      rw [hτ_b] at hy_b
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      have hζ_close : ∀ j : Fin m,
          |(R⁻¹ • T (y - y_a)) j - (R⁻¹ • T (y₀ - y_a)) j| ≤ 2 / (N₂ : ℝ) := fun j ↦ by
        have htri := abs_sub_le ((R⁻¹ • T (y - y_a)) j) (parabGridCenter m N₂ b j)
          ((R⁻¹ • T (y₀ - y_a)) j)
        rw [abs_sub_comm (parabGridCenter m N₂ b j)] at htri
        have h1 := hy_b j
        have h2 := hy₀_b j
        rw [inv_eq_one_div (N₂ : ℝ)] at h1 h2
        linarith [show 2 / (N₂ : ℝ) = 1 / (N₂ : ℝ) + 1 / (N₂ : ℝ) by ring]
      have hnorm_ζ : ‖R⁻¹ • T (y - y₀)‖ ≤ 2 * Real.sqrt (m : ℝ) / (N₂ : ℝ) := by
        have hsub_eq : R⁻¹ • T (y - y₀) = R⁻¹ • T (y - y_a) - R⁻¹ • T (y₀ - y_a) := by
          rw [← smul_sub, ← map_sub]; congr 2; abel
        rw [hsub_eq]
        have := norm_le_sqrt_mul_of_abs_le (v := R⁻¹ • T (y - y_a) - R⁻¹ • T (y₀ - y_a))
          (R := 2 / (N₂ : ℝ)) (by positivity) hζ_close
        linarith [show Real.sqrt (m : ℝ) * (2 / (N₂ : ℝ)) =
          2 * Real.sqrt (m : ℝ) / (N₂ : ℝ) by ring]
      have hy_diff : ‖y - y₀‖ ≤ 16 * (m : ℝ) * A / (N : ℝ) := by
        have heq : y - y₀ = R • T.symm (R⁻¹ • T (y - y₀)) := by
          rw [map_smul, T.symm_apply_apply, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        have h1 : R * ‖T.symm (R⁻¹ • T (y - y₀))‖ ≤ R * (2 * (2 * Real.sqrt (m : ℝ) / (N₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            ((hTinv_norm_le _).trans (mul_le_mul_of_nonneg_left hnorm_ζ zero_le_two)) hR_pos.le
        have h2 : R * (2 * (2 * Real.sqrt (m : ℝ) / (N₂ : ℝ))) =
            16 * (m : ℝ) * A / ((N₁ : ℝ) * (N₂ : ℝ)) := by
          dsimp only [R]
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
            Real.mul_self_sqrt hm_pos.le
          field_simp [hN₁_pos.ne', hN₂_pos.ne']
          nlinarith
        exact h1.trans (h2 ▸ div_le_div_of_nonneg_left (by positivity) hN_pos hN1N2_ge)
      have hc_diff : |parabGridCenter m N τ i - parabGridCenter m N τ₀ i| ≤
          (16 * (m : ℝ) + 2) * A / (N : ℝ) := by
        have h1 : |y i - y₀ i| ≤ 16 * (m : ℝ) * A / (N : ℝ) :=
          (PiLp.norm_apply_le (y - y₀) i).trans hy_diff
        have h2 := hy_c i
        have h3 := hy₀_c i
        have ht1 := abs_sub_le (parabGridCenter m N τ i) (y i) (parabGridCenter m N τ₀ i)
        have ht2 := abs_sub_le (y i) (y₀ i) (parabGridCenter m N τ₀ i)
        rw [abs_sub_comm (parabGridCenter m N τ i) (y i)] at ht1
        linarith [show (16 * (m : ℝ) + 2) * A / (N : ℝ) =
          16 * (m : ℝ) * A / (N : ℝ) + A / (N : ℝ) + A / (N : ℝ) by ring]
      have hcenter_sub : |parabGridCenter m N τ i - parabGridCenter m N τ₀ i| =
          2 * |((τ i : ℤ) - (τ₀ i : ℤ) : ℝ)| / (N : ℝ) := by
        rw [parabGridCenter_apply, parabGridCenter_apply]
        have heq : (-1 + (2 * ((τ i : ℕ) : ℝ) + 1) / (N : ℝ)) -
            (-1 + (2 * ((τ₀ i : ℕ) : ℝ) + 1) / (N : ℝ)) =
            2 * (((τ i : ℤ) - (τ₀ i : ℤ) : ℝ)) / (N : ℝ) := by
          push_cast; field_simp [hN_pos.ne']; ring
        rw [heq, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hN_pos]
      rw [hcenter_sub, div_le_div_iff_of_pos_right hN_pos] at hc_diff
      have hreal : |(((τ i : ℤ) - (τ₀ i : ℤ) : ℤ) : ℝ)| ≤ (L_int : ℝ) := by
        push_cast at hc_diff ⊢
        have hceil := Nat.le_ceil ((16 * (m : ℝ) + 2) * A)
        linarith [abs_nonneg (((τ i : ℕ) : ℝ) - ((τ₀ i : ℕ) : ℝ))]
      exact_mod_cast hreal
    have hbox_card : box.card ≤ K_fib := by
      let emb : ParabGridIdx m N ↪ (Fin m → ℤ) :=
        ⟨fun τ i ↦ (τ i : ℤ) - (τ₀ i : ℤ), fun τ₁ τ₂ h ↦ by
          funext i; apply Fin.ext
          have hi := congrFun h i
          dsimp only at hi; omega⟩
      have hmap_sub : box.map emb ⊆
          Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(L_int : ℤ)) (L_int : ℤ) := by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨τ, hτ, rfl⟩
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        exact abs_le.mp ((Finset.mem_filter.mp hτ).2 i)
      calc box.card = (box.map emb).card := (Finset.card_map emb).symm
        _ ≤ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(L_int : ℤ)) (L_int : ℤ)).card :=
            Finset.card_le_card hmap_sub
        _ = K_fib := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1; rw [Int.card_Icc]; omega
    exact (Finset.card_le_card hsub).trans hbox_card
  -- Apply frequency affine invariance + standard paraboloid decoupling + fiber CS
  rw [hsum_eq]
  have hsum_mono : (∑ τ ∈ S_ne, eLpNorm (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∑ τ ∈ S_a, eLpNorm (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (by norm_num)
  refine le_trans ?_ (mul_le_mul_right hsum_mono _)
  rw [← decoupling_iff_freqAffineSchwartz B ξ₀ S_ne f hp0 zero_lt_two]
  have hsum_G : (∑ τ ∈ S_ne, (g_tile τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
      ∑ b : ParabGridIdx m N₂, (G b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    ext x
    simp only [Finset.sum_apply, G, sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to (s := S_ne) (t := Finset.univ)
      (g := b_map) (fun _ _ ↦ Finset.mem_univ _) (fun τ ↦ g_tile τ x)).symm
  rw [hsum_G]
  refine (hparab_dec G hG_supp).trans ?_
  have hG_norm : ∀ b : ParabGridIdx m N₂,
      eLpNorm (G b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (K_fib : ℝ) *
          ∑ τ ∈ S_ne.filter (fun τ ↦ b_map τ = b),
            eLpNorm (g_tile τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun b ↦ by
    have hcoe : (G b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
        ∑ τ ∈ S_ne.filter (fun τ ↦ b_map τ = b),
          (g_tile τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp [G, Finset.sum_apply, sum_apply]
    rw [hcoe]
    have hcs := eLpNorm_finset_sum_le_cs (S_ne.filter (fun τ ↦ b_map τ = b))
      (fun τ ↦ g_tile τ) hp1
    have hsq := ENNReal.rpow_le_rpow hcs zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    exact hsq.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by exact_mod_cast hfib_card b)) _)
  have hsum_G_sq : (∑ b : ParabGridIdx m N₂,
        eLpNorm (G b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((K_fib : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ τ ∈ S_ne, eLpNorm (g_tile τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hG_norm b
    rw [← Finset.mul_sum,
      Finset.sum_fiberwise_of_maps_to (s := S_ne) (t := Finset.univ)
        (g := b_map) (fun _ _ ↦ Finset.mem_univ _)] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)] at h2
  refine (mul_le_mul_right hsum_G_sq _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hD_pos.le]

/-- **Uniform Pramanik–Seeger Scale Induction**: for every dimension $m \ge 1$, $\varepsilon > 0$,
$2 \le p \le 2(m + 2)/m$, and aperture $A \ge 2$, there exists a uniform constant $C_{\mathrm{PS}}$
depending only on $(m, \varepsilon, p, A)$ such that every normalized quadratic-approximable phase
$\varphi$ on $\Omega \subseteq [-1, 1]^m$ satisfies $\ell^2(L^p)$ decoupling at all scales
$N \ge 1$ with constant $C_{\mathrm{PS}} N^\varepsilon$. -/
theorem pramanikSeeger_unitScale_decoupling {m : ℕ} (hm : 1 ≤ m) {ε p A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ)) (hA : 2 ≤ A) :
    ∃ C_PS : ℝ, 0 < C_PS ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin m))) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
        HasUnitScaleQuadraticApprox m Ω φ →
        ∀ (N : ℕ), 1 ≤ N →
          ∀ f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
            IsGridGraphSupported m Ω φ A N f →
              eLpNorm (∑ τ : ParabGridIdx m N, (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                  (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (C_PS * (N : ℝ) ^ ε) *
                  (∑ τ : ParabGridIdx m N,
                    eLpNorm (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                      (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  have hp1 : 1 ≤ p := by linarith
  have hA_pos : 0 < A := by linarith
  let A_parab : ℝ := max 3 (A + (2 * Real.sqrt (m : ℝ) * A) ^ 3)
  have hAparab_ge1 : 1 ≤ A_parab := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨C_parab, hCparab_pos, hparab⟩ :=
    stdParabDecoupling_bound hm (ε := ε / 2) (by linarith) hp2 hp_hi hAparab_ge1
  let K_fib : ℕ := (2 * ⌈(16 * (m : ℝ) + 2) * A⌉₊ + 1) ^ m
  have hKfib_pos : (0 : ℝ) < (K_fib : ℝ) := by dsimp only [K_fib]; positivity
  let C_step : ℝ := (2 : ℝ) ^ (3 * ε / 2) * C_parab * (K_fib : ℝ) ^ (1 / 2 : ℝ)
  have hCstep_pos : 0 < C_step := by dsimp only [C_step]; positivity
  let N_thresh : ℕ := max (max 27 ⌈(4 * A) ^ 3⌉₊) ⌈C_step ^ (6 / ε)⌉₊
  let N₀ : ℕ := max 1 N_thresh
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
  let C_PS : ℝ := (N₀ : ℝ) ^ ((m : ℝ) / 2)
  have hCPS_pos : 0 < C_PS := by dsimp only [C_PS]; positivity
  refine ⟨C_PS, hCPS_pos, fun Ω φ happrox N ↦ ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro hN f hf_supp
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    by_cases hlt : N < N₀
    · -- Base case: trivial Cauchy–Schwarz over N^m tiles
      have hcs := eLpNorm_finset_sum_le_cs (Finset.univ : Finset (ParabGridIdx m N))
        (fun τ ↦ (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
      refine hcs.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have hcard : (Finset.univ : Finset (ParabGridIdx m N)).card = N ^ m := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [hcard, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring]
      have h1 : (N : ℝ) ^ ((m : ℝ) / 2) ≤ C_PS :=
        Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hlt.le) (by positivity)
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ε :=
        Real.one_le_rpow (by exact_mod_cast hN) hε.le
      nlinarith
    · push Not at hlt
      have hN_ge27 : 27 ≤ N :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hlt)
      have hN_geA : ⌈(4 * A) ^ 3⌉₊ ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hlt)
      have hN_geC : ⌈C_step ^ (6 / ε)⌉₊ ≤ N :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlt)
      let N₁ : ℕ := ⌈(N : ℝ) ^ (2 / 3 : ℝ)⌉₊
      have hN1_ge_rpow : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N₁ : ℝ) := Nat.le_ceil _
      have hN1_ge1 : 1 ≤ N₁ := by
        have : (1 : ℝ) ≤ (N₁ : ℝ) :=
          (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)).trans hN1_ge_rpow
        exact_mod_cast this
      have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN1_ge1
      have hN1_le_two : (N₁ : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
        have h1 : (N₁ : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
        linarith
      have hN_cube : (N : ℝ) ^ 2 ≤ (N₁ : ℝ) ^ 3 := by
        have h1 := pow_le_pow_left₀ (by positivity) hN1_ge_rpow 3
        rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hN_pos.le,
          show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h1
        exact h1
      have hAN1_le_N : A * (N₁ : ℝ) ≤ (N : ℝ) := by
        have hN_r : (4 * A) ^ 3 ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hN_geA)
        have hcube_le : (2 * A * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 3,
            ← Real.rpow_mul hN_pos.le, show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num,
            Real.rpow_two]
          have : (2 : ℝ) ^ 3 * A ^ 3 ≤ (4 * A) ^ 3 := by ring_nf; nlinarith [pow_pos hA_pos 3]
          nlinarith [sq_nonneg (N : ℝ)]
        have hle_N : 2 * A * (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) := by
          by_contra hgt; push Not at hgt
          have : (N : ℝ) ^ 3 < (2 * A * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
            pow_lt_pow_left₀ hgt hN_pos.le (by norm_num)
          linarith
        calc A * (N₁ : ℝ) ≤ A * (2 * (N : ℝ) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hN1_le_two hA_pos.le
          _ = 2 * A * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
          _ ≤ (N : ℝ) := hle_N
      have h2N1_le_N : 2 * N₁ ≤ N := by
        have : (2 : ℝ) * (N₁ : ℝ) ≤ (N : ℝ) :=
          (mul_le_mul_of_nonneg_right hA hN1_pos.le).trans hAN1_le_N
        exact_mod_cast this
      have hN1_lt_N : N₁ < N := by omega
      -- Assign every τ : ParabGridIdx m N to a coarse cell a_map τ : ParabGridIdx m N₁
      have hchoose_a : ∀ τ : ParabGridIdx m N, ∃ a : ParabGridIdx m N₁,
          ∀ i : Fin m, |parabGridCenter m N τ i - parabGridCenter m N₁ a i| ≤ (N₁ : ℝ)⁻¹ :=
        fun τ ↦ exists_parabGridIdx_close hN1_ge1
          (mem_unitFreqCube_iff_abs_le.mpr (abs_parabGridCenter_le_one hN τ))
      choose a_map ha_map using hchoose_a
      let F : ParabGridIdx m N₁ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
        fun a ↦ ∑ τ ∈ Finset.univ.filter (fun τ ↦ a_map τ = a), f τ
      have hSa_close : ∀ (a : ParabGridIdx m N₁) (τ : ParabGridIdx m N),
          a_map τ = a → ∀ ξ ∈ Function.support ((𝓕 (f τ) : 𝓢(_, ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ),
          ∀ i : Fin m, |ξ i.castSucc - parabGridCenter m N₁ a i| ≤ A / (N₁ : ℝ) :=
        fun a τ hτa ξ hξ i ↦ by
          have h1 := (hf_supp τ hξ).2.1 i
          have h2 := ha_map τ i
          rw [hτa, inv_eq_one_div] at h2
          have htri := abs_sub_le (ξ i.castSucc) (parabGridCenter m N τ i)
            (parabGridCenter m N₁ a i)
          have hA_div : A / (N : ℝ) ≤ 1 / (N₁ : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hN1_pos, one_mul]; exact hAN1_le_N
          have h2_div : 2 / (N₁ : ℝ) ≤ A / (N₁ : ℝ) :=
            div_le_div_of_nonneg_right hA hN1_pos.le
          linarith [show (1 : ℝ) / (N₁ : ℝ) + 1 / (N₁ : ℝ) = 2 / (N₁ : ℝ) by ring]
      have hF_supp : IsGridGraphSupported m Ω φ A N₁ F := fun a ξ hξ ↦ by
        rw [Function.mem_support, show (𝓕 (F a) : 𝓢(_, ℂ)) ξ =
          ∑ τ ∈ Finset.univ.filter (fun τ ↦ a_map τ = a), (𝓕 (f τ) : 𝓢(_, ℂ)) ξ by
            dsimp only [F]; rw [FourierTransform.fourier_sum, sum_apply]] at hξ
        obtain ⟨τ, hτ_mem, hτ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
        have hτa : a_map τ = a := (Finset.mem_filter.mp hτ_mem).2
        have h1 := hf_supp τ hτ_ne
        refine ⟨h1.1, hSa_close a τ hτa ξ hτ_ne, h1.2.2.trans ?_⟩
        exact div_le_div_of_nonneg_left hA_pos.le (sq_pos_of_pos hN1_pos)
          (pow_le_pow_left₀ hN1_pos.le (by exact_mod_cast hN1_lt_N.le) 2)
      -- Coarse induction at scale N₁ < N
      have hsum_F : (∑ τ : ParabGridIdx m N, (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
          ∑ a : ParabGridIdx m N₁, (F a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
        ext x; simp only [Finset.sum_apply, F, sum_apply]
        exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := a_map) (fun _ _ ↦ Finset.mem_univ _) (fun τ ↦ f τ x)).symm
      rw [hsum_F]
      have hcoarse := ihN N₁ hN1_lt_N hN1_ge1 F hF_supp
      -- Quadratic step on each coarse cell a
      let N₂ : ℕ := ⌈(N : ℝ) / (N₁ : ℝ)⌉₊
      have hN₂_ge1 : 1 ≤ N₂ := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) / (N₁ : ℝ) := by
          rw [le_div_iff₀ hN1_pos, one_mul]; exact_mod_cast hN1_lt_N.le
        exact_mod_cast (h1.trans (Nat.le_ceil _))
      have hN₂_le : (N₂ : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
        have h1 : (N₂ : ℝ) ≤ 2 * ((N : ℝ) / (N₁ : ℝ)) := by
          have hceil : (N₂ : ℝ) < (N : ℝ) / (N₁ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hge2 : (2 : ℝ) ≤ (N : ℝ) / (N₁ : ℝ) := by
            rw [le_div_iff₀ hN1_pos]; exact_mod_cast h2N1_le_N
          linarith
        have h2 : (N : ℝ) / (N₁ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
          rw [div_le_iff₀ hN1_pos]
          calc (N : ℝ) = (N : ℝ) ^ ((1 / 3 : ℝ) + 2 / 3) := by norm_num
            _ = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_add hN_pos _ _
            _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N₁ : ℝ) :=
                mul_le_mul_of_nonneg_left hN1_ge_rpow (by positivity)
        linarith
      let D_parab : ℝ := C_parab * (N₂ : ℝ) ^ (ε / 2)
      have hD_pos : 0 < D_parab := by dsimp only [D_parab]; positivity
      have hquad_a : ∀ a : ParabGridIdx m N₁,
          eLpNorm (F a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
            ENNReal.ofReal ((D_parab * (K_fib : ℝ) ^ (1 / 2 : ℝ)) ^ 2) *
              ∑ τ ∈ Finset.univ.filter (fun τ ↦ a_map τ = a),
                eLpNorm (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun a ↦ by
        have hcoe : (F a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
            ∑ τ ∈ Finset.univ.filter (fun τ ↦ a_map τ = a),
              (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
          ext x; simp [F, Finset.sum_apply, sum_apply]
        rw [hcoe]
        have hq := pramanikSeeger_quad_step hm hp2 hA happrox hN hN1_ge1 h2N1_le_N hN_cube
          (a := a) (S_a := Finset.univ.filter (fun τ ↦ a_map τ = a)) f hf_supp
          (fun τ hτ ↦ hSa_close a τ (Finset.mem_filter.mp hτ).2) rfl le_rfl hD_pos
          (hparab N₂ hN₂_ge1)
        have hsq := ENNReal.rpow_le_rpow hq zero_le_two
        rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
          ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          Real.rpow_two] at hsq
      have hF_sum : (∑ a : ParabGridIdx m N₁,
            eLpNorm (F a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (D_parab * (K_fib : ℝ) ^ (1 / 2 : ℝ)) *
            (∑ τ : ParabGridIdx m N,
              eLpNorm (f τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hquad_a a
        rw [← Finset.mul_sum,
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := a_map) (fun _ _ ↦ Finset.mem_univ _)] at h1
        have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
          ← Real.rpow_two, ← Real.rpow_mul (by positivity),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
      refine hcoarse.trans ((mul_le_mul_right hF_sum _).trans ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      -- Compare constants: C_PS * N₁^ε * (C_parab * N₂^(ε/2) * K_fib^(1/2)) ≤ C_PS * N^ε
      have hN1_pow : (N₁ : ℝ) ^ ε ≤ (2 : ℝ) ^ ε * (N : ℝ) ^ (2 * ε / 3) := by
        calc (N₁ : ℝ) ^ ε ≤ (2 * (N : ℝ) ^ (2 / 3 : ℝ)) ^ ε :=
              Real.rpow_le_rpow hN1_pos.le hN1_le_two hε.le
          _ = (2 : ℝ) ^ ε * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ ε :=
              Real.mul_rpow zero_le_two (by positivity)
          _ = (2 : ℝ) ^ ε * (N : ℝ) ^ (2 * ε / 3) := by
              rw [← Real.rpow_mul hN_pos.le]; ring_nf
      have hN2_pow : (N₂ : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 6) := by
        calc (N₂ : ℝ) ^ (ε / 2) ≤ (2 * (N : ℝ) ^ (1 / 3 : ℝ)) ^ (ε / 2) :=
              Real.rpow_le_rpow (by positivity) hN₂_le (by positivity)
          _ = (2 : ℝ) ^ (ε / 2) * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (ε / 2) :=
              Real.mul_rpow zero_le_two (by positivity)
          _ = (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 6) := by
              rw [← Real.rpow_mul hN_pos.le]; ring_nf
      have hC_small : C_step ≤ (N : ℝ) ^ (ε / 6) := by
        have h1 : C_step ^ (6 / ε) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hN_geC)
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 6 by positivity)
        rwa [← Real.rpow_mul hCstep_pos.le,
          show (6 / ε) * (ε / 6) = 1 by field_simp [hε.ne'], Real.rpow_one] at h2
      have h2_pow : (2 : ℝ) ^ ε * (2 : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (3 * ε / 2) := by
        rw [← Real.rpow_add zero_lt_two]; ring_nf
      have hN_pow : (N : ℝ) ^ (2 * ε / 3) * (N : ℝ) ^ (ε / 6) * (N : ℝ) ^ (ε / 6) =
          (N : ℝ) ^ ε := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      calc C_PS * (N₁ : ℝ) ^ ε * (D_parab * (K_fib : ℝ) ^ (1 / 2 : ℝ))
          ≤ C_PS * ((2 : ℝ) ^ ε * (N : ℝ) ^ (2 * ε / 3)) *
              (C_parab * ((2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 6)) * (K_fib : ℝ) ^ (1 / 2 : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hN1_pow hCPS_pos.le) ?_
              (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN2_pow hCparab_pos.le) (by positivity)
        _ = C_PS * C_step * ((N : ℝ) ^ (2 * ε / 3) * (N : ℝ) ^ (ε / 6)) := by
            dsimp only [C_step]; rw [← h2_pow]; ring
        _ ≤ C_PS * (N : ℝ) ^ (ε / 6) * ((N : ℝ) ^ (2 * ε / 3) * (N : ℝ) ^ (ε / 6)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC_small hCPS_pos.le) (by positivity)
        _ = C_PS * ((N : ℝ) ^ (2 * ε / 3) * (N : ℝ) ^ (ε / 6) * (N : ℝ) ^ (ε / 6)) := by ring
        _ = C_PS * (N : ℝ) ^ ε := by rw [hN_pow]

end PramanikSeeger

end MeasureTheory
