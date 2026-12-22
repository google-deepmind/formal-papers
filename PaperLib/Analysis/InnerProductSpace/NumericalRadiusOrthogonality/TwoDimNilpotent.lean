module

public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Characterizations
public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum

/-!
# Strong Numerical Radius Orthogonality for `2 × 2` Nilpotent Rank-One Matrices

This module characterizes strong numerical radius orthogonality `T ⊥_w^s A` in
`Matrix (Fin 2) (Fin 2) ℂ` when `T = c • rankOne ℂ e₁ e₂` (`c ≠ 0`, `{e₁, e₂}` orthonormal) is a
nonzero nilpotent rank-one matrix and `A = rankOne ℂ u v` (`u ≠ 0`, `v ≠ 0`) is rank one.

## Main declarations

- `Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_eq_zero_rankOne`: dichotomy and kernel
  characterization for `T ⊥_w^s A` when `T = c • rankOne ℂ e₁ e₂` (`c ≠ 0`) and
  `A = rankOne ℂ u v` (`u ≠ 0`, `v ≠ 0`).

## References

* Shaoxing Sun, Jinchuan Hou, Xiaofei Qi, *Orthograph related to mutual (strong) numerical
  radius orthogonality on operator algebra*, arXiv:2610.33422 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace Matrix

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma inner_finTwo_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def]; ring

private lemma inner_self_unit {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]

private lemma rankOne_conjTranspose_mulVec_eq_zero_iff
    {u v x : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    (rankOne ℂ u v)ᴴ *ᵥ x.ofLp = 0 ↔ ⟪u, x⟫_ℂ = 0 := by
  have hcomp : ∀ i : Fin 2, ((rankOne ℂ u v)ᴴ *ᵥ x.ofLp) i = v i * ⟪u, x⟫_ℂ := by
    intro i
    simp only [rankOne_def, mulVec, dotProduct, conjTranspose_apply, vecMulVec_apply,
      Pi.star_apply, Fin.sum_univ_two, inner_finTwo_eq, star_mul', star_star]
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun i ↦ by rw [Pi.zero_apply, hcomp i, h, mul_zero]⟩
  have hex : ∃ i : Fin 2, v i ≠ 0 := by
    by_contra h0; push Not at h0; exact hv (WithLp.ofLp_injective 2 (funext h0))
  obtain ⟨i, hi⟩ := hex
  have hi0 := congrFun h i
  rw [hcomp i, Pi.zero_apply] at hi0
  exact (mul_eq_zero.mp hi0).resolve_left hi

private lemma norm_inner_smul_rankOne_eq_numericalRadius_iff
    {c : ℂ} (hc : c ≠ 0) {e₁ e₂ x : EuclideanSpace ℂ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (hx : ‖x‖ = 1) :
    ‖⟪x, (c • rankOne ℂ e₁ e₂).toEuclideanLin x⟫_ℂ‖ = (c • rankOne ℂ e₁ e₂).numericalRadius ↔
      ‖⟪e₁, x⟫_ℂ‖ = Real.sqrt (1 / 2) ∧ ‖⟪e₂, x⟫_ℂ‖ = Real.sqrt (1 / 2) := by
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) e₂ e₁, he₁₂, map_zero]
  have hw_one : (rankOne ℂ e₁ e₂).numericalRadius = 1 / 2 := by
    rw [← numericalRadius_toEuclideanCLM, toEuclideanCLM_rankOne,
      ContinuousLinearMap.numericalRadius_rankOne, he₁, he₂, he₂₁, norm_zero]
    norm_num
  have hinner : ⟪x, (c • rankOne ℂ e₁ e₂).toEuclideanLin x⟫_ℂ =
      c * (star ⟪e₁, x⟫_ℂ * ⟪e₂, x⟫_ℂ) := by
    have hclm : (rankOne ℂ e₁ e₂).toEuclideanLin x = ⟪e₂, x⟫_ℂ • e₁ := by
      change (toEuclideanCLM (𝕜 := ℂ) (rankOne ℂ e₁ e₂)) x = ⟪e₂, x⟫_ℂ • e₁
      rw [toEuclideanCLM_rankOne, InnerProductSpace.rankOne_apply]
    rw [map_smul, LinearMap.smul_apply, hclm, inner_smul_right, inner_smul_right,
      ← inner_conj_symm e₁ x, ← Complex.star_def, star_star]
    ring
  have hsum : ‖⟪e₁, x⟫_ℂ‖ ^ 2 + ‖⟪e₂, x⟫_ℂ‖ ^ 2 = 1 := by
    have hU_mul :=
      mem_unitaryGroup_iff.mp (unitaryOfOrthonormalFinTwo_mem_unitaryGroup he₁ he₂ he₁₂)
    let U := unitaryOfOrthonormalFinTwo he₁ he₂ he₁₂
    have h00 := congrFun (congrFun hU_mul 0) 0
    have h01 := congrFun (congrFun hU_mul 0) 1
    have h10 := congrFun (congrFun hU_mul 1) 0
    have h11 := congrFun (congrFun hU_mul 1) 1
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
    have hU00 : U 0 0 = e₁ 0 := by simp [U]
    have hU01 : U 0 1 = e₂ 0 := by simp [U]
    have hU10 : U 1 0 = e₁ 1 := by simp [U]
    have hU11 : U 1 1 = e₂ 1 := by simp [U]
    have hcoord : star ⟪e₁, x⟫_ℂ * ⟪e₁, x⟫_ℂ + star ⟪e₂, x⟫_ℂ * ⟪e₂, x⟫_ℂ = 1 := by
      simp only [inner_finTwo_eq, star_add, star_mul', star_star]
      rw [← hU00, ← hU01, ← hU10, ← hU11]
      calc _ = (U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1)) * (star (x 0) * x 0) +
            (U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1)) * (star (x 0) * x 1) +
            (U 1 0 * star (U 0 0) + U 1 1 * star (U 0 1)) * (star (x 1) * x 0) +
            (U 1 0 * star (U 1 0) + U 1 1 * star (U 1 1)) * (star (x 1) * x 1) := by ring
        _ = star (x 0) * x 0 + star (x 1) * x 1 := by rw [h00, h01, h10, h11]; ring
        _ = 1 := by
          have h := inner_self_unit hx; rwa [← inner_finTwo_eq]
    have hnorm_sq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hnorm_sq, hnorm_sq] at hcoord
    exact Complex.ofReal_injective (by simpa using hcoord)
  rw [numericalRadius_smul, hw_one, hinner, norm_mul, norm_mul, norm_star]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hs_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hprod : ‖⟪e₁, x⟫_ℂ‖ * ‖⟪e₂, x⟫_ℂ‖ = 1 / 2 := mul_left_cancel₀ hc_pos.ne' h
    have heq : ‖⟪e₁, x⟫_ℂ‖ = ‖⟪e₂, x⟫_ℂ‖ := by
      nlinarith [sq_nonneg (‖⟪e₁, x⟫_ℂ‖ - ‖⟪e₂, x⟫_ℂ‖)]
    have h1 : ‖⟪e₁, x⟫_ℂ‖ = Real.sqrt (1 / 2) :=
      (sq_eq_sq₀ (norm_nonneg _) hs_pos.le).mp (by rw [hs_sq]; nlinarith)
    exact ⟨h1, heq.symm.trans h1⟩
  · rw [h1, h2, ← sq, hs_sq]

private lemma exists_maximizer_rankOne_inner_eq_zero_iff
    {c : ℂ} (hc : c ≠ 0) {e₁ e₂ u : EuclideanSpace ℂ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0) (hu : u ≠ 0) :
    (∃ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 ∧
      ‖⟪x, (c • rankOne ℂ e₁ e₂).toEuclideanLin x⟫_ℂ‖ = (c • rankOne ℂ e₁ e₂).numericalRadius ∧
      ⟪u, x⟫_ℂ = 0) ↔ ‖⟪u, e₁⟫_ℂ‖ = ‖⟪u, e₂⟫_ℂ‖ := by
  let U := unitaryOfOrthonormalFinTwo he₁ he₂ he₁₂
  have hU_mul : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp (unitaryOfOrthonormalFinTwo_mem_unitaryGroup he₁ he₂ he₁₂)
  have hU_rmul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp (unitaryOfOrthonormalFinTwo_mem_unitaryGroup he₁ he₂ he₁₂)
  have hcoord_inner : ∀ a b : EuclideanSpace ℂ (Fin 2),
      star ⟪e₁, a⟫_ℂ * ⟪e₁, b⟫_ℂ + star ⟪e₂, a⟫_ℂ * ⟪e₂, b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro a b
    have h00 := congrFun (congrFun hU_rmul 0) 0
    have h01 := congrFun (congrFun hU_rmul 0) 1
    have h10 := congrFun (congrFun hU_rmul 1) 0
    have h11 := congrFun (congrFun hU_rmul 1) 1
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
    have hU00 : U 0 0 = e₁ 0 := by simp [U]
    have hU01 : U 0 1 = e₂ 0 := by simp [U]
    have hU10 : U 1 0 = e₁ 1 := by simp [U]
    have hU11 : U 1 1 = e₂ 1 := by simp [U]
    simp only [inner_finTwo_eq, star_add, star_mul', star_star]
    rw [← hU00, ← hU01, ← hU10, ← hU11]
    calc _ = (U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1)) * (star (a 0) * b 0) +
          (U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1)) * (star (a 0) * b 1) +
          (U 1 0 * star (U 0 0) + U 1 1 * star (U 0 1)) * (star (a 1) * b 0) +
          (U 1 0 * star (U 1 0) + U 1 1 * star (U 1 1)) * (star (a 1) * b 1) := by ring
      _ = star (a 0) * b 0 + star (a 1) * b 1 := by rw [h00, h01, h10, h11]; ring
  set u₀ : ℂ := ⟪e₁, u⟫_ℂ
  set u₁ : ℂ := ⟪e₂, u⟫_ℂ
  have hnorm_ue1 : ‖⟪u, e₁⟫_ℂ‖ = ‖u₀‖ := by
    rw [← inner_conj_symm (𝕜 := ℂ) u e₁, ← Complex.star_def, norm_star]
  have hnorm_ue2 : ‖⟪u, e₂⟫_ℂ‖ = ‖u₁‖ := by
    rw [← inner_conj_symm (𝕜 := ℂ) u e₂, ← Complex.star_def, norm_star]
  rw [hnorm_ue1, hnorm_ue2]
  have hs_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, hmax, hux⟩
    rw [norm_inner_smul_rankOne_eq_numericalRadius_iff hc he₁ he₂ he₁₂ hx] at hmax
    have hux' : star u₀ * ⟪e₁, x⟫_ℂ + star u₁ * ⟪e₂, x⟫_ℂ = 0 := by
      have h := hcoord_inner u x; rw [hux] at h; exact h
    have heq_norm : ‖star u₀ * ⟪e₁, x⟫_ℂ‖ = ‖star u₁ * ⟪e₂, x⟫_ℂ‖ := by
      rw [eq_neg_of_add_eq_zero_left hux', norm_neg]
    simp only [norm_mul, norm_star, hmax.1, hmax.2] at heq_norm
    exact mul_right_cancel₀ hs_pos.ne' heq_norm
  · intro hu01
    have hu_sq_c : star u₀ * u₀ + star u₁ * u₁ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [hcoord_inner u u, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      push_cast; rfl
    have hu_sq : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = ‖u‖ ^ 2 := by
      have h := congrArg Complex.re hu_sq_c
      have hn : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, hn] at h; exact h
    have hu1_pos : 0 < ‖u₁‖ := by
      have : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu); nlinarith [norm_nonneg u₁]
    have hu1_ne : ‖u₁‖ ≠ 0 := hu1_pos.ne'
    have hu0_ne : ‖u₀‖ ≠ 0 := hu01 ▸ hu1_ne
    have hu0_c_ne : (‖u₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0_ne
    set s : ℝ := Real.sqrt (1 / 2)
    let z₀ : ℂ := (s : ℂ) * (u₀ / (‖u₀‖ : ℂ))
    let z₁ : ℂ := -((s : ℂ) * (u₁ / (‖u₁‖ : ℂ)))
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (U *ᵥ ![z₀, z₁])
    have hx_coords : ⟪e₁, x⟫_ℂ = z₀ ∧ ⟪e₂, x⟫_ℂ = z₁ := by
      have h00 := congrFun (congrFun hU_mul 0) 0
      have h01 := congrFun (congrFun hU_mul 0) 1
      have h10 := congrFun (congrFun hU_mul 1) 0
      have h11 := congrFun (congrFun hU_mul 1) 1
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
      have hU00 : U 0 0 = e₁ 0 := by simp [U]
      have hU01 : U 0 1 = e₂ 0 := by simp [U]
      have hU10 : U 1 0 = e₁ 1 := by simp [U]
      have hU11 : U 1 1 = e₂ 1 := by simp [U]
      constructor
      · simp only [x, inner_finTwo_eq, mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        rw [← hU00, ← hU10]
        calc _ = (star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0) * z₀ +
              (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) * z₁ := by ring
          _ = z₀ := by rw [h00, h01]; ring
      · simp only [x, inner_finTwo_eq, mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        rw [← hU01, ← hU11]
        calc _ = (star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0) * z₀ +
              (star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1) * z₁ := by ring
          _ = z₁ := by rw [h10, h11]; ring
    have hnorm0 : ‖⟪e₁, x⟫_ℂ‖ = s := by
      have hu0_nonneg : 0 ≤ ‖u₀‖ := norm_nonneg u₀
      rw [hx_coords.1]; dsimp only [z₀]
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg hu0_nonneg, div_self hu0_ne, mul_one]
    have hnorm1 : ‖⟪e₂, x⟫_ℂ‖ = s := by
      rw [hx_coords.2]; dsimp only [z₁]
      rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg hu1_pos.le, div_self hu1_ne, mul_one]
    have hx : ‖x‖ = 1 := norm_eq_one_of_sq (by
      have hc_re : ‖⟪e₁, x⟫_ℂ‖ ^ 2 + ‖⟪e₂, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
        have h := congrArg Complex.re (hcoord_inner x x)
        have hn : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        rw [inner_self_eq_norm_sq_to_K, Complex.add_re, hn, hn] at h
        simpa [← Complex.ofReal_pow] using h
      rw [← hc_re, hnorm0, hnorm1]; linarith)
    refine ⟨x, hx,
      (norm_inner_smul_rankOne_eq_numericalRadius_iff hc he₁ he₂ he₁₂ hx).mpr ⟨hnorm0, hnorm1⟩, ?_⟩
    rw [← hcoord_inner u x, hx_coords.1, hx_coords.2]
    change star u₀ * z₀ + star u₁ * z₁ = 0
    have hstar_self : ∀ w : ℂ, star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    dsimp only [z₀, z₁]
    calc star u₀ * ((s : ℂ) * (u₀ / (‖u₀‖ : ℂ))) + star u₁ * -((s : ℂ) * (u₁ / (‖u₁‖ : ℂ)))
        = (s : ℂ) * ((star u₀ * u₀) / (‖u₀‖ : ℂ) - (star u₁ * u₁) / (‖u₁‖ : ℂ)) := by ring
      _ = (s : ℂ) * (((‖u₀‖ ^ 2 : ℝ) : ℂ) / (‖u₀‖ : ℂ) -
            ((‖u₁‖ ^ 2 : ℝ) : ℂ) / (‖u₁‖ : ℂ)) := by rw [hstar_self u₀, hstar_self u₁]
      _ = 0 := by rw [hu01]; ring

/-- Characterization of strong numerical radius orthogonality `T ⊥_w^s A` in
`Matrix (Fin 2) (Fin 2) ℂ` when `T = c • rankOne ℂ e₁ e₂` (`c ≠ 0`, `{e₁, e₂}` orthonormal) is a
nonzero nilpotent rank-one matrix and `A = rankOne ℂ u v` (`u ≠ 0`, `v ≠ 0`) is rank one. -/
theorem isStrongNumericalRadiusOrthogonal_finTwo_of_sq_eq_zero_rankOne
    {c : ℂ} (hc : c ≠ 0) {e₁ e₂ u v : EuclideanSpace ℂ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (‖⟪u, e₁⟫_ℂ‖ < ‖⟪u, e₂⟫_ℂ‖ →
      IsStrongNumericalRadiusOrthogonal (c • rankOne ℂ e₁ e₂) (rankOne ℂ u v) ∧
        ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 →
          ‖⟪x, (c • rankOne ℂ e₁ e₂).toEuclideanLin x⟫_ℂ‖ =
            (c • rankOne ℂ e₁ e₂).numericalRadius →
          (rankOne ℂ u v)ᴴ *ᵥ x.ofLp ≠ 0) ∧
    (‖⟪u, e₂⟫_ℂ‖ ≤ ‖⟪u, e₁⟫_ℂ‖ →
      (IsStrongNumericalRadiusOrthogonal (c • rankOne ℂ e₁ e₂) (rankOne ℂ u v) ↔
        ∃ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 ∧
          ‖⟪x, (c • rankOne ℂ e₁ e₂).toEuclideanLin x⟫_ℂ‖ =
            (c • rankOne ℂ e₁ e₂).numericalRadius ∧
          (rankOne ℂ u v)ᴴ *ᵥ x.ofLp = 0)) := by
  have hstrong_iff :
      IsStrongNumericalRadiusOrthogonal (c • rankOne ℂ e₁ e₂) (rankOne ℂ u v) ↔
        ‖⟪u, e₁⟫_ℂ‖ ≤ ‖⟪u, e₂⟫_ℂ‖ := by
    rw [isStrongNumericalRadiusOrthogonal_smul_left_iff hc,
      ← isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff,
      toEuclideanCLM_rankOne, toEuclideanCLM_rankOne,
      ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_rankOne_iff_norm_le he₁ he₂ he₁₂]
    have hadj₁ : (InnerProductSpace.rankOne ℂ u v).adjoint e₁ = ⟪u, e₁⟫_ℂ • v := by
      rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]
    have hadj₂ : (InnerProductSpace.rankOne ℂ u v).adjoint e₂ = ⟪u, e₂⟫_ℂ • v := by
      rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]
    rw [hadj₁, hadj₂, norm_smul, norm_smul]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnot_li : ¬ LinearIndependent ℂ ![⟪u, e₁⟫_ℂ • v, ⟪u, e₂⟫_ℂ • v] := by
      rw [Fintype.not_linearIndependent_iff]
      by_cases h0 : ⟪u, e₁⟫_ℂ = 0 ∧ ⟪u, e₂⟫_ℂ = 0
      · refine ⟨![1, 0], by simp [h0.1], 0, by simp⟩
      · refine ⟨![⟪u, e₂⟫_ℂ, -⟪u, e₁⟫_ℂ], ?_, ?_⟩
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
          module
        · by_cases h1 : ⟪u, e₂⟫_ℂ = 0
          · refine ⟨1, ?_⟩
            simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
              neg_eq_zero]
            exact fun h2 ↦ h0 ⟨h2, h1⟩
          · exact ⟨0, by simp [h1]⟩
    refine ⟨fun ⟨_, hle⟩ ↦ (mul_le_mul_iff_left₀ hv_pos).mp hle,
      fun hle ↦ ⟨hnot_li, (mul_le_mul_iff_left₀ hv_pos).mpr hle⟩⟩
  have hex_iff :
      (∃ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 ∧
        ‖⟪x, (c • rankOne ℂ e₁ e₂).toEuclideanLin x⟫_ℂ‖ =
          (c • rankOne ℂ e₁ e₂).numericalRadius ∧
        (rankOne ℂ u v)ᴴ *ᵥ x.ofLp = 0) ↔ ‖⟪u, e₁⟫_ℂ‖ = ‖⟪u, e₂⟫_ℂ‖ := by
    simp only [rankOne_conjTranspose_mulVec_eq_zero_iff hv]
    exact exists_maximizer_rankOne_inner_eq_zero_iff hc he₁ he₂ he₁₂ hu
  refine ⟨fun hlt ↦ ⟨hstrong_iff.mpr hlt.le, fun x hx hmax hker ↦ ?_⟩, fun hge ↦ ?_⟩
  · have heq := hex_iff.mp ⟨x, hx, hmax, hker⟩; linarith
  · rw [hstrong_iff, hex_iff]
    exact ⟨fun hle ↦ le_antisymm hle hge, fun heq ↦ heq.le⟩

end Matrix
