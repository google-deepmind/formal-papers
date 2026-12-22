module

public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Full-Row-Rank Null-Space Projectors, Perturbation Stability, and Vector Taylor Bounds

Matrix-analytic and normed-space tools for null-space / trust-region sequential quadratic
programming and equality-constrained optimization:

1. **Closed-form null-space projector and Loewner Gram bounds**: for a matrix
   $G \in \mathbb{R}^{\kappa \times \iota}$ whose row Gram matrix satisfies
   $\kappa_1 I \preceq G G^\top \preceq \kappa_2 I$ ($\kappa_1, \kappa_2 > 0$, `HasGramBounds`),
   $G^\top$ is injective, the orthogonal kernel projector admits the closed-form representation
   $P(G) = I - G^\top (G G^\top)^{-1} G$, and we establish sharp Euclidean operator-norm bounds
   $\|(G G^\top)^{-1}\|_2 \le \kappa_1^{-1}$, $\|G\|_2 \le \sqrt{\kappa_2}$,
   $\sqrt{\kappa_1} \le \|G\|_2$, $\|P(G)\|_2 \le 1$, and
   $\|G^\top (G G^\top)^{-1} c\|_2 \le \kappa_1^{-1/2} \|c\|_2$.
2. **Lipschitz perturbation of the null-space projector**: whenever $G_0$ and $G_1$ both satisfy
   `HasGramBounds _ κ₁ κ₂`,
   $\|P(G_1) - P(G_0)\|_2 \le (2\sqrt{\kappa_2}/\kappa_1 + 2\kappa_2\sqrt{\kappa_2}/\kappa_1^2)
   \|G_1 - G_0\|_2$.
3. **Vector-valued Lipschitz-Fréchet-derivative Taylor remainders**: Hahn–Banach lifting of the
   scalar descent remainder to arbitrary real normed spaces $E \to F$, with segment,
   Lipschitz-on-set, and convex `LipschitzOnWith` forms.
4. **Concrete `Fin 1 × Fin 2` and `Fin 2 × Fin 2` witnesses**: positive Gram/projector/norm
   attainment witness, projector perturbation witness, rank-deficient failure of the closed-form
   projector identity, and sharp attainment of the vector-valued Taylor remainder.

## Main declarations

- **Gram bounds, closed-form projector, and operator norms**: `Optimization.HasGramBounds`,
  `Optimization.hasGramBounds_def`, `Optimization.hasGramBounds_iff`,
  `Optimization.injective_transpose_mulVec_of_hasGramBounds`,
  `Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul`,
  `Optimization.l2_opNorm_inv_mul_transpose_le`,
  `Optimization.l2_opNorm_le_sqrt_of_hasGramBounds`,
  `Optimization.sqrt_le_l2_opNorm_of_hasGramBounds`,
  `Optimization.l2_opNorm_kerProjector_le_one`,
  `Optimization.norm_transpose_mul_inv_mul_toLp_le`.
- **Perturbation stability**: `Optimization.l2_opNorm_kerProjector_sub_le`.
- **Vector-valued Taylor remainders**: `Optimization.norm_sub_fderiv_le_of_fderiv_bound_segment`,
  `Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment`,
  `Optimization.norm_sub_fderiv_le_of_lipschitzOnWith_fderiv`.
- **Concrete witnesses**: `Optimization.exists_nullSpace_projector_gram_witness_fin1_fin2`,
  `Optimization.exists_kerProjector_perturbation_witness_fin1_fin2`,
  `Optimization.exists_kerProjector_formula_not_injective_counterexample_fin2`,
  `Optimization.exists_vector_taylor_sharp_witness_fin1_fin2`.

## References

* Figen Oztoprak, Richard Byrd, Jorge Nocedal, *Constrained Optimization in the Presence of
  Noise*, arXiv:2110.04355 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Optimization

/-! ### 1. Closed-Form Null-Space Projector and Loewner Gram Bounds -/

section Helpers

private lemma real_norm_sq_eq_dotProduct_null {m : Type*} [Fintype m] (x : EuclideanSpace ℝ m) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma dotProduct_mulVec_mul_transpose_null {m k : Type*} [Fintype m] [Fintype k]
    (G : Matrix m k ℝ) (u : m → ℝ) :
    u ⬝ᵥ ((G * Gᵀ) *ᵥ u) = (Gᵀ *ᵥ u) ⬝ᵥ (Gᵀ *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private lemma dotProduct_self_eq_zero_iff_null {m : Type*} [Fintype m] (u : m → ℝ) :
    u ⬝ᵥ u = 0 ↔ u = 0 := by
  classical
  rw [← real_norm_sq_eq_dotProduct_null (WithLp.toLp 2 u)]
  constructor
  · intro h
    have h0 : (WithLp.toLp 2 u : EuclideanSpace ℝ m) = 0 := by
      simpa using (sq_eq_zero_iff.mp h)
    exact congrArg WithLp.ofLp h0
  · intro h; subst h; simp

private lemma l2_opNorm_transpose_eq {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (G : Matrix m k ℝ) : ‖Gᵀ‖ = ‖G‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose G

end Helpers

section GramBoundsBasic

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Two-sided Loewner spectral bounds `κ₁ I ⪯ G * Gᵀ ⪯ κ₂ I` with `0 < κ₁` and `0 < κ₂`. -/
def HasGramBounds (G : Matrix κ ι ℝ) (κ₁ κ₂ : ℝ) : Prop :=
  0 < κ₁ ∧ 0 < κ₂ ∧
    ∀ u : κ → ℝ, κ₁ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((G * Gᵀ) *ᵥ u) ∧ u ⬝ᵥ ((G * Gᵀ) *ᵥ u) ≤ κ₂ * (u ⬝ᵥ u)

/-- Definitional unfolding of `Optimization.HasGramBounds`. -/
theorem hasGramBounds_def (G : Matrix κ ι ℝ) (κ₁ κ₂ : ℝ) :
    HasGramBounds G κ₁ κ₂ =
      (0 < κ₁ ∧ 0 < κ₂ ∧
        ∀ u : κ → ℝ,
          κ₁ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((G * Gᵀ) *ᵥ u) ∧ u ⬝ᵥ ((G * Gᵀ) *ᵥ u) ≤ κ₂ * (u ⬝ᵥ u)) := rfl

/-- Characterization of `Optimization.HasGramBounds`. -/
@[simp, grind =]
theorem hasGramBounds_iff (G : Matrix κ ι ℝ) (κ₁ κ₂ : ℝ) :
    HasGramBounds G κ₁ κ₂ ↔
      0 < κ₁ ∧ 0 < κ₂ ∧
        ∀ u : κ → ℝ,
          κ₁ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((G * Gᵀ) *ᵥ u) ∧ u ⬝ᵥ ((G * Gᵀ) *ᵥ u) ≤ κ₂ * (u ⬝ᵥ u) := Iff.rfl

/-- Under `Optimization.HasGramBounds G κ₁ κ₂`, the transpose map `Gᵀ.mulVec` is injective. -/
theorem injective_transpose_mulVec_of_hasGramBounds {G : Matrix κ ι ℝ} {κ₁ κ₂ : ℝ}
    (hG : HasGramBounds G κ₁ κ₂) : Function.Injective Gᵀ.mulVec := by
  intro u₁ u₂ heq
  obtain ⟨hκ₁, _, hquad⟩ := (hasGramBounds_iff G κ₁ κ₂).mp hG
  have hdiff : Gᵀ *ᵥ (u₁ - u₂) = 0 := by rw [mulVec_sub, heq, sub_self]
  have hle : κ₁ * ((u₁ - u₂) ⬝ᵥ (u₁ - u₂)) ≤ 0 := by
    have h := (hquad (u₁ - u₂)).1
    rwa [dotProduct_mulVec_mul_transpose_null, hdiff, dotProduct_zero] at h
  have hnonneg : 0 ≤ (u₁ - u₂) ⬝ᵥ (u₁ - u₂) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hdot : (u₁ - u₂) ⬝ᵥ (u₁ - u₂) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hκ₁) hnonneg
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff_null (u₁ - u₂)).mp hdot)

end GramBoundsBasic

section KerProjectorNormBound

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Operator-norm contractivity of `Optimization.kerProjector`**: `‖kerProjector G‖ ≤ 1`. -/
theorem l2_opNorm_kerProjector_le_one (G : Matrix κ ι ℝ) : ‖kerProjector G‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(kerProjector G).toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [toEuclideanLin_kerProjector_apply, one_mul]
  exact (LinearMap.ker G.toEuclideanLin).norm_starProjection_apply_le x

end KerProjectorNormBound

section GramBoundsRowDecidable

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

/-- **Inverse Gram operator-norm bound**: under `HasGramBounds G κ₁ κ₂`,
`‖(G * Gᵀ)⁻¹‖ ≤ κ₁⁻¹`. -/
theorem l2_opNorm_inv_mul_transpose_le {G : Matrix κ ι ℝ} {κ₁ κ₂ : ℝ}
    (hG : HasGramBounds G κ₁ κ₂) : ‖(G * Gᵀ)⁻¹‖ ≤ κ₁⁻¹ := by
  obtain ⟨hκ₁, _, hquad⟩ := (hasGramBounds_iff G κ₁ κ₂).mp hG
  by_cases hκ : Nonempty κ
  · have hpos : (G * Gᵀ).PosDef :=
      posDef_mul_transpose_of_injective (injective_transpose_mulVec_of_hasGramBounds hG)
    rw [hpos.l2_opNorm_inv_eq_inv_minEigenvalue]
    refine inv_anti₀ hκ₁ ?_
    obtain ⟨i, hi⟩ := hpos.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    let v : EuclideanSpace ℝ κ := hpos.isHermitian.eigenvectorBasis i
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      rw [← real_norm_sq_eq_dotProduct_null, hpos.isHermitian.eigenvectorBasis.norm_eq_one i,
        one_pow]
    have hv := (hquad v.ofLp).1
    rwa [hpos.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_dot,
      mul_one, mul_one, hi] at hv
  · rw [not_nonempty_iff] at hκ
    rw [Subsingleton.elim (G * Gᵀ)⁻¹ 0, norm_zero]
    exact inv_nonneg.mpr hκ₁.le

/-- **Sharp right-inverse `ℓ²` norm bound**: under `HasGramBounds G κ₁ κ₂`, for every
`c : EuclideanSpace ℝ κ`,
`‖WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp)‖ ≤ (Real.sqrt κ₁)⁻¹ * ‖c‖`. -/
theorem norm_transpose_mul_inv_mul_toLp_le {G : Matrix κ ι ℝ} {κ₁ κ₂ : ℝ}
    (hG : HasGramBounds G κ₁ κ₂) (c : EuclideanSpace ℝ κ) :
    ‖WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp)‖ ≤ (Real.sqrt κ₁)⁻¹ * ‖c‖ := by
  obtain ⟨hκ₁, _, _⟩ := (hasGramBounds_iff G κ₁ κ₂).mp hG
  have hinj : Function.Injective Gᵀ.mulVec := injective_transpose_mulVec_of_hasGramBounds hG
  have hu : IsUnit (G * Gᵀ) := (posDef_mul_transpose_of_injective hinj).isUnit
  let y : κ → ℝ := (G * Gᵀ)⁻¹ *ᵥ c.ofLp
  have hGy : (G * Gᵀ) *ᵥ y = c.ofLp := by
    dsimp only [y]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv (G * Gᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      one_mulVec]
  have hsq : ‖(WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
      ((Real.sqrt κ₁)⁻¹ * ‖c‖) ^ 2 := by
    rw [real_norm_sq_eq_dotProduct_null]
    change ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp) ⬝ᵥ ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp) ≤ _
    rw [← mulVec_mulVec]
    change (Gᵀ *ᵥ y) ⬝ᵥ (Gᵀ *ᵥ y) ≤ _
    rw [← dotProduct_mulVec_mul_transpose_null, hGy]
    have hcs : y ⬝ᵥ c.ofLp ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ κ)‖ * ‖c‖ := by
      rw [show y ⬝ᵥ c.ofLp = ⟪(WithLp.toLp 2 y : EuclideanSpace ℝ κ), c⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
      exact real_inner_le_norm _ _
    have hy_le : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ κ)‖ ≤ κ₁⁻¹ * ‖c‖ := by
      have h1 : ‖(EuclideanSpace.equiv κ ℝ).symm ((G * Gᵀ)⁻¹ *ᵥ c.ofLp)‖ ≤ ‖(G * Gᵀ)⁻¹‖ * ‖c‖ :=
        Matrix.l2_opNorm_mulVec (G * Gᵀ)⁻¹ c
      exact h1.trans (mul_le_mul_of_nonneg_right (l2_opNorm_inv_mul_transpose_le hG)
        (norm_nonneg c))
    calc y ⬝ᵥ c.ofLp ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ κ)‖ * ‖c‖ := hcs
      _ ≤ (κ₁⁻¹ * ‖c‖) * ‖c‖ := mul_le_mul_of_nonneg_right hy_le (norm_nonneg c)
      _ = ((Real.sqrt κ₁)⁻¹ * ‖c‖) ^ 2 := by rw [mul_pow, inv_pow, Real.sq_sqrt hκ₁.le]; ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))).mp hsq

end GramBoundsRowDecidable

section GramBoundsColDecidable

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- **Primal operator-norm lower bound**: on a nonempty row index type `κ`,
`HasGramBounds G κ₁ κ₂` implies `Real.sqrt κ₁ ≤ ‖G‖`. -/
theorem sqrt_le_l2_opNorm_of_hasGramBounds [Nonempty κ] {G : Matrix κ ι ℝ} {κ₁ κ₂ : ℝ}
    (hG : HasGramBounds G κ₁ κ₂) : Real.sqrt κ₁ ≤ ‖G‖ := by
  classical
  obtain ⟨hκ₁, _, hquad⟩ := (hasGramBounds_iff G κ₁ κ₂).mp hG
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let u : EuclideanSpace ℝ κ := EuclideanSpace.single k₀ (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [← real_norm_sq_eq_dotProduct_null, hu_norm, one_pow]
  have hlow : κ₁ ≤ ‖(WithLp.toLp 2 (Gᵀ *ᵥ u.ofLp) : EuclideanSpace ℝ ι)‖ ^ 2 := by
    have h1 := (hquad u.ofLp).1
    rw [hu_dot, mul_one, dotProduct_mulVec_mul_transpose_null] at h1
    rwa [real_norm_sq_eq_dotProduct_null]
  have hup : ‖(WithLp.toLp 2 (Gᵀ *ᵥ u.ofLp) : EuclideanSpace ℝ ι)‖ ≤ ‖G‖ := by
    simpa only [hu_norm, mul_one, l2_opNorm_transpose_eq] using Matrix.l2_opNorm_mulVec Gᵀ u
  have hsq : (Real.sqrt κ₁) ^ 2 ≤ ‖G‖ ^ 2 :=
    (Real.sq_sqrt hκ₁.le).symm ▸ hlow.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hup)
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp hsq

end GramBoundsColDecidable

section GramBoundsFullDecidable

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- **Closed-form orthogonal kernel projector**: if `Gᵀ.mulVec` is injective, then
`kerProjector G = 1 - Gᵀ * (G * Gᵀ)⁻¹ * G`. -/
theorem kerProjector_eq_one_sub_transpose_mul_inv_mul {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) :
    kerProjector G = 1 - Gᵀ * (G * Gᵀ)⁻¹ * G := by
  let P : Matrix ι ι ℝ := 1 - Gᵀ * (G * Gᵀ)⁻¹ * G
  apply Matrix.toEuclideanLin.injective; ext x : 1
  rw [toEuclideanLin_kerProjector_apply]
  have hGP : G * P = 0 := by
    simp only [P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc G Gᵀ (G * Gᵀ)⁻¹, mul_rightInverse_eq_one hG, Matrix.one_mul, sub_self]
  have hp_mem : P.toEuclideanLin x ∈ LinearMap.ker G.toEuclideanLin := by
    change G.toEuclideanLin (P.toEuclideanLin x) = 0
    apply WithLp.ofLp_injective 2
    change G *ᵥ (P *ᵥ x.ofLp) = 0
    rw [mulVec_mulVec, hGP, zero_mulVec]
  have hp_orth : ∀ w ∈ LinearMap.ker G.toEuclideanLin, ⟪x - P.toEuclideanLin x, w⟫_ℝ = 0 := by
    intro w hw
    have hGw : G *ᵥ w.ofLp = 0 := congrArg WithLp.ofLp hw
    have hsub : x.ofLp - P *ᵥ x.ofLp = Gᵀ *ᵥ (((G * Gᵀ)⁻¹ * G) *ᵥ x.ofLp) := by
      dsimp only [P]
      rw [sub_mulVec, one_mulVec, sub_sub_cancel, Matrix.mul_assoc, mulVec_mulVec]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (x.ofLp - P *ᵥ x.ofLp) ⬝ᵥ w.ofLp = 0
    rw [hsub, mulVec_transpose, ← dotProduct_mulVec, hGw, dotProduct_zero]
  change Submodule.starProjection (LinearMap.ker G.toEuclideanLin) x = P.toEuclideanLin x
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hp_orth

/-- **Primal and transpose operator-norm upper bounds**: under `HasGramBounds G κ₁ κ₂`,
`‖G‖ ≤ Real.sqrt κ₂` and `‖Gᵀ‖ ≤ Real.sqrt κ₂`. -/
theorem l2_opNorm_le_sqrt_of_hasGramBounds {G : Matrix κ ι ℝ} {κ₁ κ₂ : ℝ}
    (hG : HasGramBounds G κ₁ κ₂) : ‖G‖ ≤ Real.sqrt κ₂ ∧ ‖Gᵀ‖ ≤ Real.sqrt κ₂ := by
  obtain ⟨_, hκ₂, hquad⟩ := (hasGramBounds_iff G κ₁ κ₂).mp hG
  have hGt : ‖Gᵀ‖ ≤ Real.sqrt κ₂ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg κ₂) fun u ↦ ?_
    have hsq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Gᵀ) u‖ ^ 2 ≤
        (Real.sqrt κ₂ * ‖u‖) ^ 2 := by
      change ‖Gᵀ.toEuclideanLin u‖ ^ 2 ≤ _
      rw [real_norm_sq_eq_dotProduct_null]
      change (Gᵀ *ᵥ u.ofLp) ⬝ᵥ (Gᵀ *ᵥ u.ofLp) ≤ _
      rw [← dotProduct_mulVec_mul_transpose_null, mul_pow, Real.sq_sqrt hκ₂.le,
        real_norm_sq_eq_dotProduct_null]
      exact (hquad u.ofLp).2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  exact ⟨(l2_opNorm_transpose_eq G).symm.le.trans hGt, hGt⟩

end GramBoundsFullDecidable

/-! ### 2. Lipschitz Perturbation Stability of the Null-Space Projector -/

section ProjectorPerturbation

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- **Lipschitz perturbation bound for `Optimization.kerProjector`**: if both `G₀` and `G₁`
satisfy `HasGramBounds _ κ₁ κ₂`, then
`‖kerProjector G₁ - kerProjector G₀‖ ≤
(2 * Real.sqrt κ₂ / κ₁ + 2 * κ₂ * Real.sqrt κ₂ / κ₁ ^ 2) * ‖G₁ - G₀‖`. -/
theorem l2_opNorm_kerProjector_sub_le {G₀ G₁ : Matrix κ ι ℝ} {κ₁ κ₂ : ℝ}
    (h₀ : HasGramBounds G₀ κ₁ κ₂) (h₁ : HasGramBounds G₁ κ₁ κ₂) :
    ‖kerProjector G₁ - kerProjector G₀‖ ≤
      (2 * Real.sqrt κ₂ / κ₁ + 2 * κ₂ * Real.sqrt κ₂ / κ₁ ^ 2) * ‖G₁ - G₀‖ := by
  classical
  obtain ⟨hκ₁, hκ₂, _⟩ := (hasGramBounds_iff G₀ κ₁ κ₂).mp h₀
  have hinj₀ := injective_transpose_mulVec_of_hasGramBounds h₀
  have hinj₁ := injective_transpose_mulVec_of_hasGramBounds h₁
  have hu₀ : IsUnit (G₀ * G₀ᵀ) := (posDef_mul_transpose_of_injective hinj₀).isUnit
  have hu₁ : IsUnit (G₁ * G₁ᵀ) := (posDef_mul_transpose_of_injective hinj₁).isUnit
  let A₀ : Matrix κ κ ℝ := G₀ * G₀ᵀ
  let A₁ : Matrix κ κ ℝ := G₁ * G₁ᵀ
  have hP₀ := kerProjector_eq_one_sub_transpose_mul_inv_mul hinj₀
  have hP₁ := kerProjector_eq_one_sub_transpose_mul_inv_mul hinj₁
  have hdiff_eq : kerProjector G₁ - kerProjector G₀ =
      -((G₁ - G₀)ᵀ * A₁⁻¹ * G₁ + G₀ᵀ * (A₁⁻¹ * (A₀ - A₁) * A₀⁻¹) * G₁ +
        G₀ᵀ * A₀⁻¹ * (G₁ - G₀)) := by
    rw [hP₀, hP₁, ← inv_sub_inv_eq hu₀ hu₁]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hG₀_le := l2_opNorm_le_sqrt_of_hasGramBounds h₀
  have hG₁_le := l2_opNorm_le_sqrt_of_hasGramBounds h₁
  have hinv₀_le : ‖A₀⁻¹‖ ≤ κ₁⁻¹ := l2_opNorm_inv_mul_transpose_le h₀
  have hinv₁_le : ‖A₁⁻¹‖ ≤ κ₁⁻¹ := l2_opNorm_inv_mul_transpose_le h₁
  have hA_diff : ‖A₀ - A₁‖ ≤ 2 * Real.sqrt κ₂ * ‖G₁ - G₀‖ := by
    have hsplit : A₀ - A₁ = (G₀ - G₁) * G₀ᵀ + G₁ * (G₀ - G₁)ᵀ := by
      simp only [A₀, A₁, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    have ht1 : ‖(G₀ - G₁) * G₀ᵀ‖ ≤ ‖G₁ - G₀‖ * Real.sqrt κ₂ :=
      (Matrix.l2_opNorm_mul _ _).trans (by
        rw [show ‖G₀ - G₁‖ = ‖G₁ - G₀‖ by rw [norm_sub_rev]]
        exact mul_le_mul_of_nonneg_left hG₀_le.2 (norm_nonneg _))
    have ht2 : ‖G₁ * (G₀ - G₁)ᵀ‖ ≤ Real.sqrt κ₂ * ‖G₁ - G₀‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (by
        rw [l2_opNorm_transpose_eq, norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hG₁_le.1 (norm_nonneg _))
    calc ‖(G₀ - G₁) * G₀ᵀ + G₁ * (G₀ - G₁)ᵀ‖
        ≤ ‖(G₀ - G₁) * G₀ᵀ‖ + ‖G₁ * (G₀ - G₁)ᵀ‖ := norm_add_le _ _
      _ ≤ ‖G₁ - G₀‖ * Real.sqrt κ₂ + Real.sqrt κ₂ * ‖G₁ - G₀‖ := add_le_add ht1 ht2
      _ = 2 * Real.sqrt κ₂ * ‖G₁ - G₀‖ := by ring
  have hterm1 : ‖(G₁ - G₀)ᵀ * A₁⁻¹ * G₁‖ ≤ (Real.sqrt κ₂ / κ₁) * ‖G₁ - G₀‖ := by
    calc ‖(G₁ - G₀)ᵀ * A₁⁻¹ * G₁‖
        ≤ ‖(G₁ - G₀)ᵀ * A₁⁻¹‖ * ‖G₁‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(G₁ - G₀)ᵀ‖ * ‖A₁⁻¹‖) * ‖G₁‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖G₁ - G₀‖ * κ₁⁻¹) * Real.sqrt κ₂ := by
          rw [l2_opNorm_transpose_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hinv₁_le (norm_nonneg _))
            hG₁_le.1 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hκ₁.le))
      _ = (Real.sqrt κ₂ / κ₁) * ‖G₁ - G₀‖ := by ring
  have hterm2 : ‖G₀ᵀ * (A₁⁻¹ * (A₀ - A₁) * A₀⁻¹) * G₁‖ ≤
      (2 * κ₂ * Real.sqrt κ₂ / κ₁ ^ 2) * ‖G₁ - G₀‖ := by
    have hmid : ‖A₁⁻¹ * (A₀ - A₁) * A₀⁻¹‖ ≤
        κ₁⁻¹ * (2 * Real.sqrt κ₂ * ‖G₁ - G₀‖) * κ₁⁻¹ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hinv₁_le hA_diff (norm_nonneg _)
          (inv_nonneg.mpr hκ₁.le)))
        hinv₀_le (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hκ₁.le)
          (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (norm_nonneg _))))
    calc ‖G₀ᵀ * (A₁⁻¹ * (A₀ - A₁) * A₀⁻¹) * G₁‖
        ≤ ‖G₀ᵀ‖ * ‖A₁⁻¹ * (A₀ - A₁) * A₀⁻¹‖ * ‖G₁‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ Real.sqrt κ₂ * (κ₁⁻¹ * (2 * Real.sqrt κ₂ * ‖G₁ - G₀‖) * κ₁⁻¹) * Real.sqrt κ₂ :=
          mul_le_mul (mul_le_mul hG₀_le.2 hmid (norm_nonneg _) (Real.sqrt_nonneg _))
            hG₁_le.1 (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * (Real.sqrt κ₂) ^ 2 * Real.sqrt κ₂ / κ₁ ^ 2) * ‖G₁ - G₀‖ := by ring
      _ = (2 * κ₂ * Real.sqrt κ₂ / κ₁ ^ 2) * ‖G₁ - G₀‖ := by rw [Real.sq_sqrt hκ₂.le]
  have hterm3 : ‖G₀ᵀ * A₀⁻¹ * (G₁ - G₀)‖ ≤ (Real.sqrt κ₂ / κ₁) * ‖G₁ - G₀‖ := by
    calc ‖G₀ᵀ * A₀⁻¹ * (G₁ - G₀)‖
        ≤ ‖G₀ᵀ * A₀⁻¹‖ * ‖G₁ - G₀‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖G₀ᵀ‖ * ‖A₀⁻¹‖) * ‖G₁ - G₀‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (Real.sqrt κ₂ * κ₁⁻¹) * ‖G₁ - G₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hG₀_le.2 hinv₀_le (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
      _ = (Real.sqrt κ₂ / κ₁) * ‖G₁ - G₀‖ := by ring
  rw [hdiff_eq, norm_neg]
  calc ‖(G₁ - G₀)ᵀ * A₁⁻¹ * G₁ + G₀ᵀ * (A₁⁻¹ * (A₀ - A₁) * A₀⁻¹) * G₁ +
        G₀ᵀ * A₀⁻¹ * (G₁ - G₀)‖
      ≤ ‖(G₁ - G₀)ᵀ * A₁⁻¹ * G₁‖ + ‖G₀ᵀ * (A₁⁻¹ * (A₀ - A₁) * A₀⁻¹) * G₁‖ +
          ‖G₀ᵀ * A₀⁻¹ * (G₁ - G₀)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (Real.sqrt κ₂ / κ₁) * ‖G₁ - G₀‖ + (2 * κ₂ * Real.sqrt κ₂ / κ₁ ^ 2) * ‖G₁ - G₀‖ +
          (Real.sqrt κ₂ / κ₁) * ‖G₁ - G₀‖ :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (2 * Real.sqrt κ₂ / κ₁ + 2 * κ₂ * Real.sqrt κ₂ / κ₁ ^ 2) * ‖G₁ - G₀‖ := by ring

end ProjectorPerturbation

/-! ### 3. Vector-Valued Lipschitz-Fréchet-Derivative Taylor Remainder -/

section VectorTaylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Vector-valued segment Taylor remainder**: for `c : E → F`, if `c` is Fréchet differentiable
along `x + [0, α] • d` (`α ≥ 0`) and `‖fderiv ℝ c (x + t • d) - fderiv ℝ c x‖ ≤ L * t * ‖d‖`
for all `t ∈ [0, α]`, then
`‖c (x + α • d) - c x - α • fderiv ℝ c x d‖ ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2`. -/
theorem norm_sub_fderiv_le_of_fderiv_bound_segment {c : E → F} {x d : E} {α L : ℝ}
    (hα : 0 ≤ α) (hdiff : ∀ t ∈ Icc 0 α, DifferentiableAt ℝ c (x + t • d))
    (hbound : ∀ t ∈ Icc 0 α, ‖fderiv ℝ c (x + t • d) - fderiv ℝ c x‖ ≤ L * t * ‖d‖) :
    ‖c (x + α • d) - c x - α • fderiv ℝ c x d‖ ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  let v : F := c (x + α • d) - c x - α • fderiv ℝ c x d
  obtain ⟨g, hg_norm, hgv⟩ := exists_dual_vector'' ℝ v
  have hdiff_gc : ∀ t ∈ Icc 0 α, DifferentiableAt ℝ (fun z ↦ g (c z)) (x + t • d) :=
    fun t ht ↦ g.differentiableAt.comp (x + t • d) (hdiff t ht)
  have hderiv_gc : ∀ z : E, DifferentiableAt ℝ c z →
      fderiv ℝ (fun w ↦ g (c w)) z = g.comp (fderiv ℝ c z) :=
    fun z hz ↦ (g.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
  have hx_diff : DifferentiableAt ℝ c x := by simpa using hdiff 0 (left_mem_Icc.mpr hα)
  have hbound_gc : ∀ t ∈ Icc 0 α,
      ‖fderiv ℝ (fun z ↦ g (c z)) (x + t • d) - fderiv ℝ (fun z ↦ g (c z)) x‖ ≤ L * t * ‖d‖ := by
    intro t ht
    rw [hderiv_gc (x + t • d) (hdiff t ht), hderiv_gc x hx_diff, ← ContinuousLinearMap.comp_sub]
    calc ‖g.comp (fderiv ℝ c (x + t • d) - fderiv ℝ c x)‖
        ≤ ‖g‖ * ‖fderiv ℝ c (x + t • d) - fderiv ℝ c x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (L * t * ‖d‖) :=
          mul_le_mul hg_norm (hbound t ht) (norm_nonneg _) zero_le_one
      _ = L * t * ‖d‖ := one_mul _
  have hscalar := abs_sub_fderiv_le_of_fderiv_bound_segment hα hdiff_gc hbound_gc
  have hval : |(fun z ↦ g (c z)) (x + α • d) - (fun z ↦ g (c z)) x -
      α * fderiv ℝ (fun z ↦ g (c z)) x d| = ‖v‖ := by
    rw [hderiv_gc x hx_diff, ContinuousLinearMap.comp_apply, ← smul_eq_mul, ← map_smul,
      ← map_sub, ← map_sub]
    change |g v| = ‖v‖
    rw [hgv]
    simp
  exact hval ▸ hscalar

/-- **Vector-valued Lipschitz-derivative Taylor remainder on a set containing the segment**:
if `x + [0, α] • d ⊆ S` (`α ≥ 0`), `c : E → F` is Fréchet differentiable on `S`, and
`‖fderiv ℝ c y - fderiv ℝ c z‖ ≤ L * ‖y - z‖` for all `y, z ∈ S`, then
`‖c (x + α • d) - c x - α • fderiv ℝ c x d‖ ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2`. -/
theorem norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment {c : E → F} {S : Set E} {x d : E}
    {α L : ℝ} (hα : 0 ≤ α) (hseg : ∀ t ∈ Icc 0 α, x + t • d ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ c z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ c y - fderiv ℝ c z‖ ≤ L * ‖y - z‖) :
    ‖c (x + α • d) - c x - α • fderiv ℝ c x d‖ ≤ (L / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hxS : x ∈ S := by simpa using hseg 0 (left_mem_Icc.mpr hα)
  refine norm_sub_fderiv_le_of_fderiv_bound_segment hα (fun t ht ↦ hdiff _ (hseg t ht))
    fun t ht ↦ ?_
  have hnorm : ‖(x + t • d) - x‖ = t * ‖d‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [hnorm, mul_assoc] using hlip (x + t • d) (hseg t ht) x hxS

private lemma segment_subset_of_convex_null {S : Set E} {x d : E} {α : ℝ}
    (hS : Convex ℝ S) (hα : 0 ≤ α) (hx : x ∈ S) (hxα : x + α • d ∈ S) :
    ∀ t ∈ Icc 0 α, x + t • d ∈ S := fun t ht ↦ by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simpa [le_antisymm ht.2 ht.1] using hx
  · have hmem : (1 - t / α) • x + (t / α) • (x + α • d) ∈ S :=
      hS hx hxα (sub_nonneg.mpr ((div_le_one hα_pos).mpr ht.2))
        (div_nonneg ht.1 hα_pos.le) (sub_add_cancel _ _)
    have heq : (1 - t / α) • x + (t / α) • (x + α • d) = x + t • d := by
      rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hα_pos.ne']; abel
    rwa [heq] at hmem

/-- **Vector-valued convex-set Taylor remainder** for `LipschitzOnWith L (fderiv ℝ c) S`. -/
theorem norm_sub_fderiv_le_of_lipschitzOnWith_fderiv {c : E → F} {S : Set E} {x d : E}
    {α : ℝ} {L : ℝ≥0} (hS : Convex ℝ S) (hα : 0 ≤ α) (hx : x ∈ S) (hxα : x + α • d ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ c z) (hlip : LipschitzOnWith L (fderiv ℝ c) S) :
    ‖c (x + α • d) - c x - α • fderiv ℝ c x d‖ ≤ ((L : ℝ) / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα (segment_subset_of_convex_null hS hα hx hxα)
    hdiff fun y hy z hz ↦ by simpa only [dist_eq_norm] using hlip.dist_le_mul y hy z hz

end VectorTaylor

/-! ### 4. Concrete `Fin 1 × Fin 2` and `Fin 2 × Fin 2` Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive Gram-bounds, closed-form projector, and sharp norm attainment witness on
`Fin 1 × Fin 2`**: for `G = [1, 1]`, `HasGramBounds G 2 2` holds, `kerProjector G` is the
non-diagonal symmetric projector `[[1/2, -1/2], [-1/2, 1/2]] = 1 - Gᵀ * (G * Gᵀ)⁻¹ * G`,
and all four operator-norm bounds are attained with equality (`‖(G * Gᵀ)⁻¹‖ = 2⁻¹`,
`‖G‖ = Real.sqrt 2`, `‖kerProjector G‖ = 1`, and
`‖WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp)‖ = (Real.sqrt 2)⁻¹ * ‖c‖` at `c = (1)`). -/
theorem exists_nullSpace_projector_gram_witness_fin1_fin2 :
    ∃ (G : Matrix (Fin 1) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 1)),
      HasGramBounds G 2 2 ∧
      kerProjector G = (1 / 2 : ℝ) • Matrix.of (fun i j : Fin 2 ↦ if i = j then 1 else -1) ∧
      kerProjector G = 1 - Gᵀ * (G * Gᵀ)⁻¹ * G ∧
      ‖(G * Gᵀ)⁻¹‖ = (2 : ℝ)⁻¹ ∧ ‖G‖ = Real.sqrt 2 ∧ ‖kerProjector G‖ = 1 ∧
      c ≠ 0 ∧ ‖WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp)‖ = (Real.sqrt 2)⁻¹ * ‖c‖ := by
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hGGt : G * Gᵀ = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [G, Matrix.mul_apply]
  have hGram : HasGramBounds G 2 2 := by
    refine (hasGramBounds_iff G 2 2).mpr ⟨by norm_num, by norm_num, fun u ↦ ?_⟩
    have h1 : u ⬝ᵥ u = u 0 ^ 2 := by simp [dotProduct, sq]
    have h2 : u ⬝ᵥ ((G * Gᵀ) *ᵥ u) = 2 * u 0 ^ 2 := by
      rw [hGGt]; simp [dotProduct, mulVec]; ring
    rw [h1, h2]; exact ⟨le_rfl, le_rfl⟩
  have hformula :=
    kerProjector_eq_one_sub_transpose_mul_inv_mul
      (injective_transpose_mulVec_of_hasGramBounds hGram)
  have hinv_GGt : (G * Gᵀ)⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hGGt]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hP_explicit : kerProjector G =
      (1 / 2 : ℝ) • Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1) := by
    rw [hformula, hinv_GGt]
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply] <;> norm_num
  have hnorm_inv : ‖(G * Gᵀ)⁻¹‖ = (2 : ℝ)⁻¹ := by
    refine le_antisymm (l2_opNorm_inv_mul_transpose_le hGram) ?_
    have hmv : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm ((G * Gᵀ)⁻¹ *ᵥ c.ofLp)‖ ≤
        ‖(G * Gᵀ)⁻¹‖ * ‖c‖ := Matrix.l2_opNorm_mulVec (G * Gᵀ)⁻¹ c
    have hc_norm : ‖c‖ = 1 := by simp [c]
    have hlhs : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm ((G * Gᵀ)⁻¹ *ᵥ c.ofLp)‖ = (2 : ℝ)⁻¹ := by
      rw [hinv_GGt]
      have heq : ((EuclideanSpace.equiv (Fin 1) ℝ).symm
          ((Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹) *ᵥ c.ofLp)) = (2 : ℝ)⁻¹ • c := by
        apply WithLp.ofLp_injective 2; ext r; fin_cases r; simp [c]
      rw [heq, norm_smul, hc_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    rwa [hlhs, hc_norm, mul_one] at hmv
  have hnorm_G : ‖G‖ = Real.sqrt 2 :=
    le_antisymm (l2_opNorm_le_sqrt_of_hasGramBounds hGram).1
      (sqrt_le_l2_opNorm_of_hasGramBounds hGram)
  have hnorm_P : ‖kerProjector G‖ = 1 := by
    refine le_antisymm (l2_opNorm_kerProjector_le_one G) ?_
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
      simp [v] at this
    have hv_ker : (kerProjector G).toEuclideanLin v = v := by
      apply WithLp.ofLp_injective 2
      change (kerProjector G) *ᵥ v.ofLp = v.ofLp
      rw [hP_explicit]; ext i; fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    have hmul : ‖(kerProjector G).toEuclideanLin v‖ ≤ ‖kerProjector G‖ * ‖v‖ := by
      simpa only [Matrix.l2_opNorm_def] using
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (kerProjector G)).le_opNorm v
    rw [hv_ker] at hmul
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv_ne)).mp (by simpa only [one_mul] using hmul)
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
    simp [c] at this
  have hc_rhs : ‖WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp)‖ = (Real.sqrt 2)⁻¹ * ‖c‖ := by
    have hc_norm : ‖c‖ = 1 := by simp [c]
    have hvec : (Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp = fun _ ↦ (2 : ℝ)⁻¹ := by
      rw [hinv_GGt]; ext i; fin_cases i <;> simp [G, c, mulVec, dotProduct, Matrix.mul_apply]
    have hsq : ‖(WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ c.ofLp) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ((Real.sqrt 2)⁻¹ * ‖c‖) ^ 2 := by
      rw [real_norm_sq_eq_dotProduct_null, hvec, hc_norm, mul_one, inv_pow,
        Real.sq_sqrt (by norm_num)]
      simp [dotProduct]
    exact (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))).mp hsq
  exact ⟨G, c, hGram, hP_explicit, hformula, hnorm_inv, hnorm_G, hnorm_P, hc_ne, hc_rhs⟩

/-- **Projector perturbation witness on `Fin 1 × Fin 2`**: for `G₀ = [1, 0]` and `G₁ = [0, 1]`,
both satisfy `HasGramBounds _ 1 1`, `kerProjector G₀ = diag(0, 1)`, `kerProjector G₁ = diag(1, 0)`,
and `‖kerProjector G₁ - kerProjector G₀‖ = 1 ≤ 4 * ‖G₁ - G₀‖`. -/
theorem exists_kerProjector_perturbation_witness_fin1_fin2 :
    ∃ G₀ G₁ : Matrix (Fin 1) (Fin 2) ℝ,
      HasGramBounds G₀ 1 1 ∧ HasGramBounds G₁ 1 1 ∧
      kerProjector G₀ = Matrix.diagonal ![(0 : ℝ), 1] ∧
      kerProjector G₁ = Matrix.diagonal ![(1 : ℝ), 0] ∧
      ‖kerProjector G₁ - kerProjector G₀‖ = 1 := by
  let G₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let G₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 0 else 1
  have hGG₀ : G₀ * G₀ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [G₀, Matrix.mul_apply]
  have hGG₁ : G₁ * G₁ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [G₁, Matrix.mul_apply]
  have hB₀ : HasGramBounds G₀ 1 1 :=
    (hasGramBounds_iff G₀ 1 1).mpr ⟨one_pos, one_pos, fun u ↦ by
      rw [hGG₀, one_mulVec, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hB₁ : HasGramBounds G₁ 1 1 :=
    (hasGramBounds_iff G₁ 1 1).mpr ⟨one_pos, one_pos, fun u ↦ by
      rw [hGG₁, one_mulVec, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hP₀ : kerProjector G₀ = Matrix.diagonal ![(0 : ℝ), 1] := by
    rw [kerProjector_eq_one_sub_transpose_mul_inv_mul
        (injective_transpose_mulVec_of_hasGramBounds hB₀), hGG₀, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₀, Matrix.mul_apply, Matrix.diagonal]
  have hP₁ : kerProjector G₁ = Matrix.diagonal ![(1 : ℝ), 0] := by
    rw [kerProjector_eq_one_sub_transpose_mul_inv_mul
        (injective_transpose_mulVec_of_hasGramBounds hB₁), hGG₁, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₁, Matrix.mul_apply, Matrix.diagonal]
  have hdiff_norm : ‖kerProjector G₁ - kerProjector G₀‖ = 1 := by
    have hdiag : kerProjector G₁ - kerProjector G₀ = Matrix.diagonal ![(1 : ℝ), -1] := by
      rw [hP₁, hP₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(1 : ℝ), -1] 0
  exact ⟨G₀, G₁, hB₀, hB₁, hP₀, hP₁, hdiff_norm⟩

/-- **Failure of closed-form projector formula without injectivity of `Gᵀ`**: for the singular
diagonal matrix `G = diag(1, 0) : Matrix (Fin 2) (Fin 2) ℝ`, `Gᵀ.mulVec` is not injective and
`kerProjector G ≠ 1 - Gᵀ * (G * Gᵀ)⁻¹ * G`. -/
theorem exists_kerProjector_formula_not_injective_counterexample_fin2 :
    ∃ G : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ Function.Injective Gᵀ.mulVec ∧ kerProjector G ≠ 1 - Gᵀ * (G * Gᵀ)⁻¹ * G := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  have hnot_inj : ¬ Function.Injective Gᵀ.mulVec := fun hinj ↦ by
    have heq : Gᵀ *ᵥ ![0, 1] = Gᵀ *ᵥ ![0, 0] := by
      ext i; fin_cases i <;> simp [G, Matrix.diagonal_transpose, mulVec_diagonal]
    have := congrFun (hinj heq) 1
    simp at this
  have hGGt : G * Gᵀ = G := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.diagonal]
  have hdet : (G * Gᵀ).det = 0 := by rw [hGGt]; simp [G]
  have hinv_zero : (G * Gᵀ)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet])
  have hP : kerProjector G = Matrix.diagonal ![(0 : ℝ), 1] := by
    apply Matrix.toEuclideanLin.injective; ext x i
    rw [toEuclideanLin_kerProjector_apply]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, x.ofLp 1]
    have hp_mem : p ∈ LinearMap.ker G.toEuclideanLin := by
      change G.toEuclideanLin p = 0
      apply WithLp.ofLp_injective 2; ext r
      fin_cases r <;> simp [G, p, mulVec_diagonal]
    have hp_orth : ∀ w ∈ LinearMap.ker G.toEuclideanLin, ⟪x - p, w⟫_ℝ = 0 := fun w hw ↦ by
      have hw0 : w.ofLp 0 = 0 := by
        simpa [G, mulVec_diagonal] using congrFun (congrArg WithLp.ofLp hw) 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, p, hw0]
    rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hp_orth]
    fin_cases i <;> simp [p, Matrix.toLpLin_apply, mulVec_diagonal]
  have hne : kerProjector G ≠ 1 - Gᵀ * (G * Gᵀ)⁻¹ * G := by
    rw [hinv_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, hP]
    intro heq
    have := congrFun (congrFun heq 0) 0
    simp [Matrix.diagonal] at this
  exact ⟨G, hnot_inj, hne⟩

/-- **Sharp vector-valued Taylor remainder witness on `Fin 1 × Fin 2`**: for
`c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)` given by
`c x = WithLp.toLp 2 ![(1 / 2 : ℝ) * (x.ofLp 0) ^ 2, 0]`, `fderiv ℝ c` is globally `1`-Lipschitz
and `‖c (x + α • d) - c x - α • fderiv ℝ c x d‖ = (1 / 2 : ℝ) * α ^ 2 * ‖d‖ ^ 2` holds
with exact equality at `x = 0`, `d = EuclideanSpace.single 0 1`, for every `α : ℝ`. -/
theorem exists_vector_taylor_sharp_witness_fin1_fin2 :
    ∃ (c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (x d : EuclideanSpace ℝ (Fin 1)),
      (∀ z : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ c z) ∧
      (∀ y z : EuclideanSpace ℝ (Fin 1), ‖fderiv ℝ c y - fderiv ℝ c z‖ ≤ 1 * ‖y - z‖) ∧
      d ≠ 0 ∧ ∀ α : ℝ,
        ‖c (x + α • d) - c x - α • fderiv ℝ c x d‖ = (1 / 2 : ℝ) * α ^ 2 * ‖d‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ ((1 / 2 : ℝ) * (z.ofLp 0) ^ 2) • e₀
  let φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hhas : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt c ((z.ofLp 0 • φ).smulRight e₀) z := fun z ↦ by
    have hcoord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) φ z :=
      φ.hasFDerivAt
    have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w.ofLp 0) ^ 2)
        ((1 / 2 : ℝ) • (z.ofLp 0 • φ + z.ofLp 0 • φ)) z := by
      simpa only [sq] using (hcoord.fun_mul hcoord).const_mul (1 / 2 : ℝ)
    have hquad' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (w.ofLp 0) ^ 2)
        (z.ofLp 0 • φ) z := by
      convert hquad using 1; ext w; simp [smul_eq_mul]; ring
    exact hquad'.smul_const e₀
  have hdiff : ∀ z, DifferentiableAt ℝ c z := fun z ↦ (hhas z).differentiableAt
  have hfderiv : ∀ z, fderiv ℝ c z = (z.ofLp 0 • φ).smulRight e₀ := fun z ↦ (hhas z).fderiv
  have hlip : ∀ y z : EuclideanSpace ℝ (Fin 1), ‖fderiv ℝ c y - fderiv ℝ c z‖ ≤ 1 * ‖y - z‖ := by
    intro y z
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hφ : ∀ u : EuclideanSpace ℝ (Fin 1), |u.ofLp 0| ≤ ‖u‖ := fun u ↦
      PiLp.norm_apply_le u 0
    have hsub : (fderiv ℝ c y - fderiv ℝ c z) w = ((y.ofLp 0 - z.ofLp 0) * w.ofLp 0) • e₀ := by
      rw [hfderiv y, hfderiv z]
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        PiLp.proj_apply, smul_eq_mul, φ]
      rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by simpa using hφ (y - z)) (hφ w) (abs_nonneg _) (norm_nonneg _)
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let d : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
    simp [d] at this
  refine ⟨c, x, d, hdiff, hlip, hd_ne, fun α ↦ ?_⟩
  have hfd0 : fderiv ℝ c x d = 0 := by rw [hfderiv x]; simp [x]
  have hc0 : c x = 0 := by simp [c, x]
  have hd_norm : ‖d‖ = 1 := by simp [d]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [hc0, hfd0, smul_zero, sub_zero, sub_zero, hd_norm, one_pow, mul_one]
  change ‖((1 / 2 : ℝ) * ((x + α • d).ofLp 0) ^ 2) • e₀‖ = (1 / 2 : ℝ) * α ^ 2
  have hval : (x + α • d).ofLp 0 = α := by simp [x, d]
  rw [hval, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]

end Witnesses

end Optimization
