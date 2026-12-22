module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.SlepianComparison

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Squared Chevet's Inequality

Squared Chevet's operator-norm second-moment inequality for `S * G * T` under a standard real
Gaussian matrix `G ~ stdGaussianMatrix m n`.

## Main declarations

* `ProbabilityTheory.integral_opNorm_mul_mul_stdGaussianMatrix_sq_le`:
  Squared Chevet's inequality `𝔼[‖S G T‖₂²] ≤ (‖S‖₂ √tr(Tᵀ T) + √tr(Sᵀ S) ‖T‖₂)²`.
* `ProbabilityTheory.integral_opNorm_mul_mul_stdGaussianMatrix_sq_zero_left`:
  vanishing of `𝔼[‖S G T‖₂²]` when `S` has `0` rows.
* `ProbabilityTheory.integral_opNorm_mul_mul_stdGaussianMatrix_sq_zero_right`:
  vanishing of `𝔼[‖S G T‖₂²]` when `T` has `0` columns.

## References

* Zachary Frangella, Joel A. Tropp, Madeleine Udell, *Randomized Nyström Preconditioning*,
  arXiv:2110.02820 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Squared Chevet's inequality -/

section SquaredChevet

private lemma max_sup'_add_mul_sq_add_sub_ge {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℝ) (γ : ℝ) :
    2 * (max (Finset.univ.sup' Finset.univ_nonempty a) 0) ^ 2 ≤
      (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ a i + b i * γ) 0) ^ 2 +
        (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ a i - b i * γ) 0) ^ 2 := by
  set M := Finset.univ.sup' Finset.univ_nonempty a
  by_cases hM : M ≤ 0
  · rw [max_eq_right hM]; simpa [zero_pow two_ne_zero] using add_nonneg (sq_nonneg _) (sq_nonneg _)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    set u := max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ a i + b i * γ) 0
    set v := max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ a i - b i * γ) 0
    have hu : a i₀ + b i₀ * γ ≤ u :=
      (Finset.le_sup' (fun i ↦ a i + b i * γ) (Finset.mem_univ i₀)).trans (le_max_left _ _)
    have hv : a i₀ - b i₀ * γ ≤ v :=
      (Finset.le_sup' (fun i ↦ a i - b i * γ) (Finset.mem_univ i₀)).trans (le_max_left _ _)
    have hsum : 2 * M ≤ u + v := by dsimp [M]; rw [hi₀]; linarith
    rw [max_eq_left (lt_of_not_ge hM).le]; nlinarith [sq_nonneg (u - v), lt_of_not_ge hM]

private lemma opNorm_toEuclideanLin_le_sum_abs {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  calc ‖A.toEuclideanLin.toContinuousLinearMap v‖ = √(∑ i : Fin p, |(A *ᵥ v.ofLp) i| ^ 2) := by
        change ‖A.toEuclideanLin v‖ = _; rw [EuclideanSpace.norm_eq]; simp [Matrix.toLpLin_apply]
    _ ≤ ∑ i : Fin p, |(A *ᵥ v.ofLp) i| :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le v j) (abs_nonneg _)
    _ = (∑ i : Fin p, ∑ j : Fin q, |A i j|) * ‖v‖ := by simp_rw [← Finset.sum_mul]

private lemma integrable_opNorm_mul_mul_sq_stdGaussianMatrix {r m n s : ℕ}
    (S : Matrix (Fin r) (Fin m) ℝ) (T : Matrix (Fin n) (Fin s) ℝ) :
    Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2) (stdGaussianMatrix m n) := by
  have hcont : Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦
      ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    let φ : Matrix (Fin r) (Fin s) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact (continuous_norm.comp ((LinearMap.continuous_of_finiteDimensional φ).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))).pow 2
  have hmem_sum : MemLp (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ∑ a : Fin m, ∑ b : Fin n, |G a b|)
      2 (stdGaussianMatrix m n) :=
    memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ by
      simpa [stdGaussianMatrix_def] using
        (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin m) (Fin n) ℝ) 1 1 a b 2).norm
  refine (hmem_sum.const_mul (‖S.toEuclideanLin.toContinuousLinearMap‖ *
      ‖T.toEuclideanLin.toContinuousLinearMap‖)).integrable_sq.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  open scoped Matrix.Norms.L2Operator in
  calc ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖
      ≤ (‖S‖ * ‖G‖) * ‖T‖ := (Matrix.l2_opNorm_mul (S * G) T).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul S G) (norm_nonneg T))
    _ = (‖S‖ * ‖T‖) * ‖G‖ := by ring
    _ ≤ (‖S‖ * ‖T‖) * ∑ a : Fin m, ∑ b : Fin n, |G a b| :=
        mul_le_mul_of_nonneg_left (opNorm_toEuclideanLin_le_sum_abs G) (by positivity)

private lemma memLp_norm_toEuclideanLin_pi_gaussianReal {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) :
    MemLp (fun g : Fin q → ℝ ↦ ‖M.toEuclideanLin (WithLp.toLp 2 g)‖) 2
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := by
  have hf_cont : Continuous (fun g : Fin q → ℝ ↦ ‖M.toEuclideanLin (WithLp.toLp 2 g)‖) := by
    change Continuous fun g : Fin q → ℝ ↦
      ‖M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 g)‖; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr ?_
  have hcoord (i : Fin p) : MemLp (fun g : Fin q → ℝ ↦ ∑ j : Fin q, M i j * g j) 2
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) :=
    memLp_finsetSum Finset.univ fun j _ ↦
      ((memLp_id_gaussianReal 2).const_mul (M i j)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j)
  refine (integrable_finsetSum Finset.univ fun i : Fin p ↦ fun _ ↦
      (hcoord i).integrable_sq).congr (ae_of_all _ fun g ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma integral_norm_toEuclideanLin_sq_pi_gaussianReal {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) :
    ∫ g, ‖M.toEuclideanLin (WithLp.toLp 2 g)‖ ^ 2
        ∂(Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) = (Mᵀ * M).trace := by
  set μ : Measure (Fin q → ℝ) := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1
  have hsq (g : Fin q → ℝ) :
      ‖M.toEuclideanLin (WithLp.toLp 2 g)‖ ^ 2 = ∑ i : Fin p, (∑ j : Fin q, M i j * g j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hmem (i : Fin p) : MemLp (fun g : Fin q → ℝ ↦ ∑ j : Fin q, M i j * g j) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦
      ((memLp_id_gaussianReal 2).const_mul (M i j)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j)
  have hrow (i : Fin p) : ∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ = ∑ j : Fin q, M i j ^ 2 := by
    have hj_int (j : Fin q) : Integrable (fun g : Fin q → ℝ ↦ M i j * g j) μ :=
      (((memLp_id_gaussianReal 2).const_mul (M i j)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j)).integrable one_le_two
    have hmean : ∫ g, (∑ j : Fin q, M i j * g j) ∂μ = 0 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hj_int j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j
      have heval : ∫ g : Fin q → ℝ, g j ∂μ = 0 := by
        have h := integral_map (μ := μ) hmp.measurable.aemeasurable
          continuous_id'.aestronglyMeasurable
        rw [hmp.map_eq, integral_id_gaussianReal] at h; exact h.symm
      rw [integral_const_mul, heval, mul_zero]
    have hvar_i : Var[fun g : Fin q → ℝ ↦ ∑ j : Fin q, M i j * g j; μ] =
        ∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ := by
      rw [variance_eq_sub (hmem i)]
      change (∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ) -
        (∫ g, (∑ j : Fin q, M i j * g j) ∂μ) ^ 2 = _
      rw [hmean]; ring
    rw [← hvar_i, show (fun g : Fin q → ℝ ↦ ∑ j : Fin q, M i j * g j) =
        ∑ j : Fin q, fun g : Fin q → ℝ ↦ M i j * g j by funext g; simp,
      variance_sum_pi (X := fun j (t : ℝ) ↦ M i j * t)
        (fun j ↦ (memLp_id_gaussianReal 2).const_mul (M i j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Var[fun t : ℝ ↦ M i j * (id t); gaussianReal 0 1] = M i j ^ 2
    rw [variance_const_mul, variance_id_gaussianReal, NNReal.coe_one, mul_one]
  simp_rw [hsq]; rw [integral_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable_sq]
  calc ∑ i : Fin p, ∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ
      = ∑ i : Fin p, ∑ j : Fin q, M i j ^ 2 := Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = ∑ j : Fin q, ∑ i : Fin p, M i j ^ 2 := Finset.sum_comm
    _ = (Mᵀ * M).trace := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

private lemma inner_mul_mul_toEuclideanLin {r m n s : ℕ} (S : Matrix (Fin r) (Fin m) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (T : Matrix (Fin n) (Fin s) ℝ)
    (u : EuclideanSpace ℝ (Fin r)) (v : EuclideanSpace ℝ (Fin s)) :
    ⟪u, (S * G * T).toEuclideanLin v⟫ =
      ∑ q : Fin m × Fin n, (Sᵀ *ᵥ u.ofLp) q.1 * (T *ᵥ v.ofLp) q.2 * G q.1 q.2 := by
  have hadj : ⟪u, (S * G * T).toEuclideanLin v⟫ =
      ⟪Sᵀ.toEuclideanLin u, G.toEuclideanLin (T.toEuclideanLin v)⟫ := by
    rw [show (S * G * T).toEuclideanLin v = S.toEuclideanLin (G.toEuclideanLin (T.toEuclideanLin v))
        by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      ← Matrix.conjTranspose_eq_transpose_of_trivial S,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hadj, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  change (∑ b : Fin n, G a b * (T *ᵥ v.ofLp) b) * (Sᵀ *ᵥ u.ofLp) a = _
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_transpose_toEuclideanLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have h := Matrix.l2_opNorm_conjTranspose M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h; exact h

private lemma sum_transpose_mulVec_mul_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (hu : ‖u‖ = 1) (g : Fin q → ℝ) :
    ∑ a : Fin q, (Mᵀ *ᵥ u.ofLp) a * g a ≤ ‖M.toEuclideanLin (WithLp.toLp 2 g)‖ := by
  have hadj : ⟪Mᵀ.toEuclideanLin u, WithLp.toLp 2 g⟫ = ⟪u, M.toEuclideanLin (WithLp.toLp 2 g)⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hinner : ∑ a : Fin q, (Mᵀ *ᵥ u.ofLp) a * g a = ⟪u, M.toEuclideanLin (WithLp.toLp 2 g)⟫ := by
    rw [← hadj, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.toLpLin_apply, mul_comm]
  rw [hinner]; exact (real_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])

private lemma exists_symm_finset_isCover_sphere {d : ℕ} (hd : 0 < d) {η : ℝ≥0} (hη0 : 0 < η) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin d)),
      (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) U ∧
      U.Nonempty ∧ ∀ u ∈ U, -u ∈ U := by
  classical
  obtain ⟨U₀, hsub, hcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hη0.ne'
  refine ⟨U₀ ∪ U₀.image (-·), ?_, hcov.mono fun u hu ↦ Finset.mem_coe.mpr
      (Finset.mem_union_left _ hu), ?_, ?_⟩
  · intro u hu; simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hu
    rcases hu with hu | ⟨u', hu', rfl⟩
    · exact hsub hu
    · simpa [Metric.mem_sphere] using hsub hu'
  · obtain ⟨u, hu, _⟩ := hcov.exists_norm_sub_le
      (by simp : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ Metric.sphere 0 1)
    exact ⟨u, Finset.mem_union_left _ hu⟩
  · intro u hu; simp only [Finset.mem_union, Finset.mem_image] at hu ⊢
    rcases hu with hu | ⟨u', hu', rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
    · exact Or.inl (by simpa using hu')

private lemma squaredChevet_var_cov_hypotheses {I : Type*} {m n : ℕ} (sOp : ℝ)
    (xVec : I → Fin m → ℝ) (yVec : I → Fin n → ℝ)
    (hx_le : ∀ p : I, ‖WithLp.toLp 2 (xVec p)‖ ≤ sOp) :
    (∀ p : I, ∑ q : (Fin m × Fin n) ⊕ Unit,
        Sum.elim (fun q ↦ xVec p q.1 * yVec p q.2) (fun _ ↦ sOp * ‖WithLp.toLp 2 (yVec p)‖) q ^ 2 =
      ∑ s : Fin m ⊕ Fin n,
        Sum.elim (fun a ↦ ‖WithLp.toLp 2 (yVec p)‖ * xVec p a) (fun b ↦ sOp * yVec p b) s ^ 2) ∧
      (∀ p₁ p₂ : I, ∑ s : Fin m ⊕ Fin n,
          Sum.elim (fun a ↦ ‖WithLp.toLp 2 (yVec p₁)‖ * xVec p₁ a) (fun b ↦ sOp * yVec p₁ b) s *
          Sum.elim (fun a ↦ ‖WithLp.toLp 2 (yVec p₂)‖ * xVec p₂ a) (fun b ↦ sOp * yVec p₂ b) s ≤
        ∑ q : (Fin m × Fin n) ⊕ Unit,
          Sum.elim (fun q ↦ xVec p₁ q.1 * yVec p₁ q.2) (fun _ ↦ sOp * ‖WithLp.toLp 2 (yVec p₁)‖) q *
          Sum.elim (fun q ↦ xVec p₂ q.1 * yVec p₂ q.2)
            (fun _ ↦ sOp * ‖WithLp.toLp 2 (yVec p₂)‖) q) := by
  have hsq {d : ℕ} (v : Fin d → ℝ) : ∑ i : Fin d, v i ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  refine ⟨fun p ↦ ?_, fun p₁ p₂ ↦ ?_⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, mul_pow]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsq]; ring
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    set ix := ∑ a : Fin m, xVec p₁ a * xVec p₂ a; set iy := ∑ b : Fin n, yVec p₁ b * yVec p₂ b
    set ny₁ := ‖WithLp.toLp 2 (yVec p₁)‖; set ny₂ := ‖WithLp.toLp 2 (yVec p₂)‖
    have hix : ix ≤ ‖WithLp.toLp 2 (xVec p₁)‖ * ‖WithLp.toLp 2 (xVec p₂)‖ := by
      simpa [ix, PiLp.inner_apply, mul_comm] using
        real_inner_le_norm (WithLp.toLp 2 (xVec p₁)) (WithLp.toLp 2 (xVec p₂))
    have hiy : iy ≤ ny₁ * ny₂ := by
      simpa [iy, ny₁, ny₂, PiLp.inner_apply, mul_comm] using
        real_inner_le_norm (WithLp.toLp 2 (yVec p₁)) (WithLp.toLp 2 (yVec p₂))
    have hxsOp : ix ≤ sOp ^ 2 := hix.trans <| by
      rw [sq]
      exact mul_le_mul (hx_le p₁) (hx_le p₂) (norm_nonneg _) ((norm_nonneg _).trans (hx_le p₁))
    have hRHS : ∑ a : Fin m, ∑ b : Fin n, xVec p₁ a * yVec p₁ b * (xVec p₂ a * yVec p₂ b) =
        ix * iy := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hLHS1 : ∑ a : Fin m, ny₁ * xVec p₁ a * (ny₂ * xVec p₂ a) = ny₁ * ny₂ * ix := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hLHS2 : ∑ b : Fin n, sOp * yVec p₁ b * (sOp * yVec p₂ b) = sOp ^ 2 * iy := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hRHS, hLHS1, hLHS2]; nlinarith [mul_nonneg (sub_nonneg.mpr hxsOp) (sub_nonneg.mpr hiy)]

private lemma squaredChevet_symm_lower_bound {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (a : I → ι → ℝ) (b : I → ℝ) :
    ∫ g : ι → ℝ,
        (max (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q : ι, a p q * g q) 0) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ∫ z : ι ⊕ Unit → ℝ,
        (max (Finset.univ.sup' Finset.univ_nonempty
          fun p : I ↦ ∑ q : ι ⊕ Unit, Sum.elim (a p) (fun _ ↦ b p) q * z q) 0) ^ 2
        ∂(Measure.pi fun _ : ι ⊕ Unit ↦ gaussianReal 0 1) := by
  set μG : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set μA : Measure (ι ⊕ Unit → ℝ) := Measure.pi fun _ : ι ⊕ Unit ↦ gaussianReal 0 1
  let A : I → ι ⊕ Unit → ℝ := fun p ↦ Sum.elim (a p) (fun _ ↦ b p)
  have hmp_prod : MeasurePreserving (fun z : ι ⊕ Unit → ℝ ↦
      (fun q ↦ z (Sum.inl q), z (Sum.inr ()))) μA (μG.prod (gaussianReal 0 1)) := by
    have hm := ((MeasurePreserving.id μG).prod
      (measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ())).comp
      (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ Unit ↦ gaussianReal 0 1))
    exact hm.congr (by fun_prop) (ae_of_all _ fun _ ↦ rfl)
  let φ : (ι → ℝ) × ℝ → ℝ := fun p ↦
    (max (Finset.univ.sup' Finset.univ_nonempty
      fun i : I ↦ ∑ q : ι, a i q * p.1 q + b i * p.2) 0) ^ 2
  have hφ_cont : Continuous φ :=
    ((Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).max
      continuous_const).pow 2
  have hsum_eq (z : ι ⊕ Unit → ℝ) (i : I) :
      (∑ q : ι ⊕ Unit, A i q * z q) = ∑ q : ι, a i q * z (Sum.inl q) + b i * z (Sum.inr ()) := by
    rw [Fintype.sum_sum_type]; simp [A]
  have hRHS_eq :
      ∫ z, (max (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, A p q * z q) 0) ^ 2
        ∂μA = ∫ p, φ p ∂(μG.prod (gaussianReal 0 1)) := by
    rw [← hmp_prod.map_eq,
      integral_map hmp_prod.measurable.aemeasurable hφ_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [φ, hsum_eq z])
  have hφ_int : Integrable φ (μG.prod (gaussianReal 0 1)) :=
    (hmp_prod.integrable_comp hφ_cont.aestronglyMeasurable).mp <|
      (integrable_max_sup'_zero_sq_pi_gaussianReal A).congr
        (ae_of_all _ fun z ↦ by simp [Function.comp_apply, φ, hsum_eq z])
  have hmp_neg : MeasurePreserving (Prod.map id (fun t : ℝ ↦ -t))
      (μG.prod (gaussianReal 0 1)) (μG.prod (gaussianReal 0 1)) :=
    (MeasurePreserving.id μG).prod
      ⟨continuous_neg.measurable,
        by simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hneg_eq : ∫ p, φ (p.1, -p.2) ∂(μG.prod (gaussianReal 0 1)) =
      ∫ p, φ p ∂(μG.prod (gaussianReal 0 1)) := by
    have h := integral_map (μ := μG.prod (gaussianReal 0 1))
      hmp_neg.measurable.aemeasurable hφ_cont.aestronglyMeasurable
    rw [hmp_neg.map_eq] at h; exact h.symm
  have hφ_neg_int : Integrable (fun p ↦ φ (p.1, -p.2)) (μG.prod (gaussianReal 0 1)) :=
    (hmp_neg.integrable_comp hφ_cont.aestronglyMeasurable).mpr hφ_int
  let ψ : (ι → ℝ) → ℝ := fun g ↦
    2 * (max (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ q : ι, a i q * g q) 0) ^ 2
  have hLHS_eq : 2 * ∫ g : ι → ℝ,
        (max (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ q : ι, a i q * g q) 0) ^ 2 ∂μG =
      ∫ p : (ι → ℝ) × ℝ, ψ p.1 ∂(μG.prod (gaussianReal 0 1)) := by
    rw [integral_fun_fst, probReal_univ, one_smul]; simp only [ψ, integral_const_mul]
  have hLHS_int : Integrable (fun p : (ι → ℝ) × ℝ ↦ ψ p.1) (μG.prod (gaussianReal 0 1)) :=
    ((integrable_max_sup'_zero_sq_pi_gaussianReal a).comp_fst (ν := gaussianReal 0 1)).const_mul 2
  have hpt (p : (ι → ℝ) × ℝ) : ψ p.1 ≤ φ p + φ (p.1, -p.2) := by
    simpa only [ψ, φ, mul_neg, ← sub_eq_add_neg] using max_sup'_add_mul_sq_add_sub_ge
      (fun i ↦ ∑ q : ι, a i q * p.1 q) b p.2
  have hsum_le : 2 * ∫ g : ι → ℝ,
        (max (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ q : ι, a i q * g q) 0) ^ 2 ∂μG ≤
      2 * ∫ p, φ p ∂(μG.prod (gaussianReal 0 1)) :=
    calc 2 * ∫ g, _ ∂μG = ∫ p, ψ p.1 ∂(μG.prod (gaussianReal 0 1)) := hLHS_eq
      _ ≤ ∫ p, (φ p + φ (p.1, -p.2)) ∂(μG.prod (gaussianReal 0 1)) :=
          integral_mono hLHS_int (hφ_int.add hφ_neg_int) hpt
      _ = 2 * ∫ p, φ p ∂(μG.prod (gaussianReal 0 1)) := by
          rw [integral_add hφ_int hφ_neg_int, hneg_eq]; ring
  change _ ≤ ∫ z, (max (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q, A p q * z q) 0) ^ 2
    ∂μA
  rw [hRHS_eq]; linarith

private lemma squaredChevet_rhs_upper_bound {I : Type*} [Fintype I] [Nonempty I] {r m n s : ℕ}
    (S : Matrix (Fin r) (Fin m) ℝ) (T : Matrix (Fin n) (Fin s) ℝ)
    (uVec : I → EuclideanSpace ℝ (Fin r)) (vVec : I → EuclideanSpace ℝ (Fin s))
    (hu : ∀ p : I, ‖uVec p‖ = 1) (hv : ∀ p : I, ‖vVec p‖ = 1)
    (xVec : I → Fin m → ℝ) (yVec : I → Fin n → ℝ)
    (hx : ∀ p : I, xVec p = Sᵀ *ᵥ (uVec p).ofLp) (hy : ∀ p : I, yVec p = T *ᵥ (vVec p).ofLp) :
    ∫ w : Fin m ⊕ Fin n → ℝ,
        (max (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ k,
          Sum.elim (fun a ↦ ‖WithLp.toLp 2 (yVec p)‖ * xVec p a)
            (fun b ↦ ‖S.toEuclideanLin.toContinuousLinearMap‖ * yVec p b) k * w k) 0) ^ 2
        ∂(Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) ≤
      (‖S.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Tᵀ * T).trace +
        Real.sqrt (Sᵀ * S).trace * ‖T.toEuclideanLin.toContinuousLinearMap‖) ^ 2 := by
  set μS : Measure (Fin m ⊕ Fin n → ℝ) := Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1
  set μg : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  set μh : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let sOp := ‖S.toEuclideanLin.toContinuousLinearMap‖
  let tOp := ‖T.toEuclideanLin.toContinuousLinearMap‖
  let gOf : (Fin m ⊕ Fin n → ℝ) → Fin m → ℝ := fun w a ↦ w (Sum.inl a)
  let hOf : (Fin m ⊕ Fin n → ℝ) → Fin n → ℝ := fun w b ↦ w (Sum.inr b)
  let Ng : (Fin m → ℝ) → ℝ := fun g ↦ ‖S.toEuclideanLin (WithLp.toLp 2 g)‖
  let Nh : (Fin n → ℝ) → ℝ := fun h ↦ ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 h)‖
  let B : I → Fin m ⊕ Fin n → ℝ := fun p ↦
    Sum.elim (fun a ↦ ‖WithLp.toLp 2 (yVec p)‖ * xVec p a) (fun b ↦ sOp * yVec p b)
  have hY_pt (w : Fin m ⊕ Fin n → ℝ) :
      (max (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ k, B p k * w k) 0) ^ 2 ≤
        (tOp * Ng (gOf w) + sOp * Nh (hOf w)) ^ 2 := by
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
    refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
    have hny : ‖WithLp.toLp 2 (yVec p)‖ ≤ tOp := by
      simpa [hv p, hy p, Matrix.toLpLin_apply, tOp] using
        T.toEuclideanLin.toContinuousLinearMap.le_opNorm (vVec p)
    refine add_le_add ?_ ?_
    · calc ∑ a : Fin m, ‖WithLp.toLp 2 (yVec p)‖ * xVec p a * w (Sum.inl a)
          = ‖WithLp.toLp 2 (yVec p)‖ * ∑ a : Fin m, (Sᵀ *ᵥ (uVec p).ofLp) a * gOf w a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hx p]; ring
        _ ≤ ‖WithLp.toLp 2 (yVec p)‖ * Ng (gOf w) :=
            mul_le_mul_of_nonneg_left (sum_transpose_mulVec_mul_le S (uVec p) (hu p) (gOf w))
              (norm_nonneg _)
        _ ≤ tOp * Ng (gOf w) := mul_le_mul_of_nonneg_right hny (norm_nonneg _)
    · calc ∑ b : Fin n, sOp * yVec p b * w (Sum.inr b)
          = sOp * ∑ b : Fin n, (T *ᵥ (vVec p).ofLp) b * hOf w b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hy p]; ring
        _ ≤ sOp * Nh (hOf w) := mul_le_mul_of_nonneg_left
            (by simpa [Nh] using sum_transpose_mulVec_mul_le Tᵀ (vVec p) (hv p) (hOf w))
            (norm_nonneg _)
  have hmp_prod : MeasurePreserving (fun w : Fin m ⊕ Fin n → ℝ ↦ (gOf w, hOf w))
      μS (μg.prod μh) := measurePreserving_sumPiEquivProdPi _
  have hmp_g : MeasurePreserving gOf μS μg := measurePreserving_fst.comp hmp_prod
  have hmp_h : MeasurePreserving hOf μS μh := measurePreserving_snd.comp hmp_prod
  have hNg_comp := (memLp_norm_toEuclideanLin_pi_gaussianReal S).comp_measurePreserving hmp_g
  have hNh_comp := (memLp_norm_toEuclideanLin_pi_gaussianReal Tᵀ).comp_measurePreserving hmp_h
  have hNg_sq_int : Integrable (fun w ↦ tOp ^ 2 * Ng (gOf w) ^ 2) μS :=
    hNg_comp.integrable_sq.const_mul _
  have hNh_sq_int : Integrable (fun w ↦ sOp ^ 2 * Nh (hOf w) ^ 2) μS :=
    hNh_comp.integrable_sq.const_mul _
  have hcross_int : Integrable (fun w ↦ 2 * tOp * sOp * (Ng (gOf w) * Nh (hOf w))) μS :=
    (hNg_comp.integrable_mul hNh_comp).const_mul _
  have hRHS_int : Integrable (fun w ↦ (tOp * Ng (gOf w) + sOp * Nh (hOf w)) ^ 2) μS :=
    ((hNg_sq_int.add hcross_int).add hNh_sq_int).congr
      (ae_of_all _ fun w ↦ by dsimp only [Pi.add_apply]; ring)
  have hNg_sq_eq : ∫ w, Ng (gOf w) ^ 2 ∂μS = (Sᵀ * S).trace := by
    have hcont : Continuous (fun g : Fin m → ℝ ↦ Ng g ^ 2) := by
      change Continuous fun g ↦ ‖S.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 g)‖ ^ 2
      fun_prop
    have hm := integral_map (μ := μS) hmp_g.measurable.aemeasurable hcont.aestronglyMeasurable
    rw [hmp_g.map_eq] at hm; rw [← hm, integral_norm_toEuclideanLin_sq_pi_gaussianReal S]
  have hNh_sq_eq : ∫ w, Nh (hOf w) ^ 2 ∂μS = (Tᵀ * T).trace := by
    have hcont : Continuous (fun h : Fin n → ℝ ↦ Nh h ^ 2) := by
      change Continuous fun h ↦ ‖Tᵀ.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 h)‖ ^ 2
      fun_prop
    have hm := integral_map (μ := μS) hmp_h.measurable.aemeasurable hcont.aestronglyMeasurable
    rw [hmp_h.map_eq] at hm; rw [← hm, integral_norm_toEuclideanLin_sq_pi_gaussianReal Tᵀ,
      Matrix.transpose_transpose, Matrix.trace_mul_comm T Tᵀ]
  have hcross_eq : ∫ w, Ng (gOf w) * Nh (hOf w) ∂μS = (∫ g, Ng g ∂μg) * (∫ h, Nh h ∂μh) := by
    have hcont : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Ng p.1 * Nh p.2) := by
      change Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
        ‖S.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 p.1)‖ *
          ‖Tᵀ.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 p.2)‖; fun_prop
    have hm := integral_map (μ := μS) hmp_prod.measurable.aemeasurable hcont.aestronglyMeasurable
    rw [hmp_prod.map_eq, integral_prod_mul] at hm; exact hm.symm
  have hNg_le := integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace S
  have hNh_le : ∫ h, Nh h ∂μh ≤ Real.sqrt (Tᵀ * T).trace := by
    simpa [Nh, Matrix.transpose_transpose, Matrix.trace_mul_comm T Tᵀ] using
      integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace Tᵀ
  have htr_nn {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ (Mᵀ * M).trace := by
    rw [show (Mᵀ * M).trace = ∑ j : Fin q, ∑ i : Fin p, (M i j) ^ 2 by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsplit : ∫ w, (tOp * Ng (gOf w) + sOp * Nh (hOf w)) ^ 2 ∂μS =
      tOp ^ 2 * (∫ w, Ng (gOf w) ^ 2 ∂μS) + 2 * tOp * sOp * (∫ w, Ng (gOf w) * Nh (hOf w) ∂μS) +
        sOp ^ 2 * (∫ w, Nh (hOf w) ^ 2 ∂μS) := by
    calc ∫ w, (tOp * Ng (gOf w) + sOp * Nh (hOf w)) ^ 2 ∂μS
        = (∫ w, (tOp ^ 2 * Ng (gOf w) ^ 2 + 2 * tOp * sOp * (Ng (gOf w) * Nh (hOf w))) ∂μS) +
            ∫ w, sOp ^ 2 * Nh (hOf w) ^ 2 ∂μS :=
          (integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).trans
            (integral_add (hNg_sq_int.add hcross_int) hNh_sq_int)
      _ = _ := by rw [integral_add hNg_sq_int hcross_int, integral_const_mul, integral_const_mul,
                    integral_const_mul]
  calc ∫ w, (max (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ k, B p k * w k) 0) ^ 2 ∂μS
      ≤ ∫ w, (tOp * Ng (gOf w) + sOp * Nh (hOf w)) ^ 2 ∂μS :=
        integral_mono (integrable_max_sup'_zero_sq_pi_gaussianReal B) hRHS_int hY_pt
    _ = tOp ^ 2 * (Sᵀ * S).trace + 2 * tOp * sOp * ((∫ g, Ng g ∂μg) * (∫ h, Nh h ∂μh)) +
          sOp ^ 2 * (Tᵀ * T).trace := by rw [hsplit, hNg_sq_eq, hNh_sq_eq, hcross_eq]
    _ ≤ tOp ^ 2 * (Sᵀ * S).trace +
          2 * tOp * sOp * (Real.sqrt (Sᵀ * S).trace * Real.sqrt (Tᵀ * T).trace) +
          sOp ^ 2 * (Tᵀ * T).trace := by
        have hmul := mul_le_mul hNg_le hNh_le (integral_nonneg fun _ ↦ norm_nonneg _)
          (Real.sqrt_nonneg _); gcongr
    _ = (sOp * Real.sqrt (Tᵀ * T).trace + Real.sqrt (Sᵀ * S).trace * tOp) ^ 2 := by
        nlinarith [Real.sq_sqrt (htr_nn S), Real.sq_sqrt (htr_nn T)]

private lemma squaredChevet_cover_pointwise {r m n s : ℕ}
    (S : Matrix (Fin r) (Fin m) ℝ) (T : Matrix (Fin n) (Fin s) ℝ)
    {U : Finset (EuclideanSpace ℝ (Fin r))} {V : Finset (EuclideanSpace ℝ (Fin s))}
    {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    (hU_sub : (U : Set (EuclideanSpace ℝ (Fin r))) ⊆ Metric.sphere 0 1)
    (hU_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) U)
    (hV_cov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1) V)
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hU_symm : ∀ u ∈ U, -u ∈ U)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    (1 - 2 * (η : ℝ)) ^ 2 * ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      have : Nonempty ↥(U ×ˢ V) := (hU_ne.product hV_ne).coe_sort
      (max (Finset.univ.sup' Finset.univ_nonempty fun p : ↥(U ×ˢ V) ↦
        ∑ q : Fin m × Fin n, ((Sᵀ *ᵥ p.val.1.ofLp) q.1 * (T *ᵥ p.val.2.ofLp) q.2) * G q.1 q.2) 0) ^
        2 := by
  let I := ↥(U ×ˢ V); have : Nonempty I := (hU_ne.product hV_ne).coe_sort
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
    ∑ q : Fin m × Fin n, ((Sᵀ *ᵥ p.val.1.ofLp) q.1 * (T *ᵥ p.val.2.ofLp) q.2) * G q.1 q.2
  have hle_M (u : EuclideanSpace ℝ (Fin r)) (hu : u ∈ U)
      (v : EuclideanSpace ℝ (Fin s)) (hv : v ∈ V) : ⟪u, (S * G * T).toEuclideanLin v⟫ ≤ M := by
    rw [inner_mul_mul_toEuclideanLin S G T u v]
    exact Finset.le_sup' (f := fun p : I ↦
        ∑ q : Fin m × Fin n, ((Sᵀ *ᵥ p.val.1.ofLp) q.1 * (T *ᵥ p.val.2.ofLp) q.2) * G q.1 q.2)
      (Finset.mem_univ (⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩⟩ : I))
  have hM_abs : ∀ v ∈ (V : Set _), ∀ u ∈ (U : Set _),
      |⟪u, (S * G * T).toEuclideanLin.toContinuousLinearMap v⟫| ≤ M := by
    intro v hv u hu; refine abs_le.mpr ⟨?_, hle_M u hu v hv⟩
    change -M ≤ ⟪u, (S * G * T).toEuclideanLin v⟫
    linarith [inner_neg_left (𝕜 := ℝ) u ((S * G * T).toEuclideanLin v),
      hle_M (-u) (hU_symm u hu) v hv]
  have hM0 : 0 ≤ M := by
    obtain ⟨u, hu⟩ := hU_ne; obtain ⟨v, hv⟩ := hV_ne; exact (abs_nonneg _).trans (hM_abs v hv u hu)
  have hden : 0 < 1 - 2 * (η : ℝ) := by
    have hη' : (η : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hη
    norm_num at hη'
    linarith
  have hlin : (1 - 2 * (η : ℝ)) * ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ≤ M :=
    (le_inv_mul_iff₀ hden).mp (ContinuousLinearMap.opNorm_le_of_isCover_sphere
      (S * G * T).toEuclideanLin.toContinuousLinearMap hη hM0
      (hU_sub.trans Metric.sphere_subset_closedBall) hM_abs hV_cov hU_cov)
  calc (1 - 2 * (η : ℝ)) ^ 2 * ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2
      = ((1 - 2 * (η : ℝ)) * ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖) ^ 2 := by ring
    _ ≤ (max M 0) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hden.le (norm_nonneg _)) (hlin.trans (le_max_left _ _)) 2

private lemma squaredChevet_cover_integral {I : Type*} [Fintype I] [Nonempty I] {r m n s : ℕ}
    (S : Matrix (Fin r) (Fin m) ℝ) (T : Matrix (Fin n) (Fin s) ℝ)
    (uVec : I → EuclideanSpace ℝ (Fin r)) (vVec : I → EuclideanSpace ℝ (Fin s))
    (hu : ∀ p : I, ‖uVec p‖ = 1) (hv : ∀ p : I, ‖vVec p‖ = 1) (η : ℝ≥0)
    (hpt : ∀ G : Matrix (Fin m) (Fin n) ℝ,
      (1 - 2 * (η : ℝ)) ^ 2 * ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
        (max (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ q : Fin m × Fin n, ((Sᵀ *ᵥ (uVec p).ofLp) q.1 * (T *ᵥ (vVec p).ofLp) q.2) *
            G q.1 q.2) 0) ^ 2) :
    (1 - 2 * (η : ℝ)) ^ 2 *
        ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix m n) ≤
      (‖S.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Tᵀ * T).trace +
        Real.sqrt (Sᵀ * S).trace * ‖T.toEuclideanLin.toContinuousLinearMap‖) ^ 2 := by
  let xVec : I → Fin m → ℝ := fun p ↦ Sᵀ *ᵥ (uVec p).ofLp
  let yVec : I → Fin n → ℝ := fun p ↦ T *ᵥ (vVec p).ofLp
  have hmpG := measurePreserving_entry_stdGaussianMatrix m n
  have hcontX : Continuous (fun g : Fin m × Fin n → ℝ ↦
      (max (Finset.univ.sup' Finset.univ_nonempty
        fun p : I ↦ ∑ q : Fin m × Fin n, (xVec p q.1 * yVec p q.2) * g q) 0) ^ 2) :=
    ((Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop).max
      continuous_const).pow 2
  have hsupG_int : Integrable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      (max (Finset.univ.sup' Finset.univ_nonempty
        fun p : I ↦ ∑ q : Fin m × Fin n, (xVec p q.1 * yVec p q.2) * G q.1 q.2) 0) ^ 2)
      (stdGaussianMatrix m n) :=
    (hmpG.integrable_comp hcontX.aestronglyMeasurable).mpr
      (integrable_max_sup'_zero_sq_pi_gaussianReal (fun p (q : Fin m × Fin n) ↦
        xVec p q.1 * yVec p q.2))
  have hstep1 : (1 - 2 * (η : ℝ)) ^ 2 *
        ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix m n) ≤
      ∫ g : Fin m × Fin n → ℝ,
        (max (Finset.univ.sup' Finset.univ_nonempty
          fun p : I ↦ ∑ q : Fin m × Fin n, (xVec p q.1 * yVec p q.2) * g q) 0) ^ 2
        ∂(Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) := by
    rw [← integral_const_mul]
    refine (integral_mono ((integrable_opNorm_mul_mul_sq_stdGaussianMatrix S T).const_mul _)
      hsupG_int hpt).trans_eq ?_
    rw [← hmpG.map_eq, integral_map hmpG.measurable.aemeasurable hcontX.aestronglyMeasurable]
  have hx_le (p : I) : ‖WithLp.toLp 2 (xVec p)‖ ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
    simpa [hu p, xVec, Matrix.toLpLin_apply, opNorm_transpose_toEuclideanLin S] using
      Sᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm (uVec p)
  obtain ⟨hvar, hcov⟩ :=
    squaredChevet_var_cov_hypotheses ‖S.toEuclideanLin.toContinuousLinearMap‖ xVec yVec hx_le
  have h2 := squaredChevet_symm_lower_bound (fun p (q : Fin m × Fin n) ↦ xVec p q.1 * yVec p q.2)
    (fun p ↦ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖WithLp.toLp 2 (yVec p)‖)
  have h3 := integral_max_sup'_zero_sq_le_of_cov_ge_pi_gaussianReal _ _ hvar hcov
  have h4 := squaredChevet_rhs_upper_bound S T uVec vVec hu hv xVec yVec (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact hstep1.trans (h2.trans (h3.trans h4))

/-- **Squared Chevet's inequality.** For all `S : Matrix (Fin r) (Fin m) ℝ` and
`T : Matrix (Fin n) (Fin s) ℝ`, under `G ~ stdGaussianMatrix m n`,
`𝔼[‖S G T‖₂²] ≤ (‖S‖₂ √tr(Tᵀ T) + √tr(Sᵀ S) ‖T‖₂)²`. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_sq_le {r m n s : ℕ}
    (S : Matrix (Fin r) (Fin m) ℝ) (T : Matrix (Fin n) (Fin s) ℝ) :
    ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix m n) ≤
      (‖S.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Tᵀ * T).trace +
        Real.sqrt (Sᵀ * S).trace * ‖T.toEuclideanLin.toContinuousLinearMap‖) ^ 2 := by
  classical
  have hRHS_nonneg : 0 ≤ (‖S.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Tᵀ * T).trace +
      Real.sqrt (Sᵀ * S).trace * ‖T.toEuclideanLin.toContinuousLinearMap‖) ^ 2 := sq_nonneg _
  by_cases hr : r = 0
  · subst hr
    have hz (G : Matrix (Fin m) (Fin n) ℝ) :
        ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
      rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
        ext v i; exact Fin.elim0 i, norm_zero, zero_pow two_ne_zero]
    simp_rw [hz]; rw [integral_zero]; exact hRHS_nonneg
  by_cases hs : s = 0
  · subst hs
    have hz (G : Matrix (Fin m) (Fin n) ℝ) :
        ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
      rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
        ext v i; simp [Subsingleton.elim v 0], norm_zero, zero_pow two_ne_zero]
    simp_rw [hz]; rw [integral_zero]; exact hRHS_nonneg
  set Ival := ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix m n)
  have hLHS_nonneg : 0 ≤ Ival := integral_nonneg fun _ ↦ sq_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ≥0 := ⟨min (1 / 4) (ε / (4 * Ival + 1)), by positivity⟩
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη : η < (1 / 2 : ℝ≥0) := (min_le_left (1 / 4 : ℝ) _).trans_lt (by norm_num)
  obtain ⟨U, hU_sub, hU_cov, hU_ne, hU_symm⟩ :=
    exists_symm_finset_isCover_sphere (Nat.pos_of_ne_zero hr) hη0
  obtain ⟨V, hV_sub, hV_cov, hV_ne, _⟩ :=
    exists_symm_finset_isCover_sphere (Nat.pos_of_ne_zero hs) hη0
  have : Nonempty ↥(U ×ˢ V) := (hU_ne.product hV_ne).coe_sort
  have hnet := squaredChevet_cover_integral S T (fun p : ↥(U ×ˢ V) ↦ p.val.1)
    (fun p : ↥(U ×ˢ V) ↦ p.val.2)
    (fun p ↦ mem_sphere_zero_iff_norm.mp (hU_sub (Finset.mem_product.mp p.property).1))
    (fun p ↦ mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p.property).2)) η
    (squaredChevet_cover_pointwise S T hη hU_sub hU_cov hV_cov hU_ne hV_ne hU_symm)
  have h4η : (1 - (1 - 2 * (η : ℝ)) ^ 2) * Ival ≤ ε := by
    have hpos : 0 < 4 * Ival + 1 := by linarith
    have hη_le : (η : ℝ) ≤ ε / (4 * Ival + 1) := min_le_right _ _
    have hdiff : 1 - (1 - 2 * (η : ℝ)) ^ 2 ≤ 4 * (η : ℝ) := by nlinarith [sq_nonneg (η : ℝ)]
    calc (1 - (1 - 2 * (η : ℝ)) ^ 2) * Ival
        ≤ (4 * (η : ℝ)) * Ival := mul_le_mul_of_nonneg_right hdiff hLHS_nonneg
      _ ≤ (4 * (ε / (4 * Ival + 1))) * Ival := by gcongr
      _ = ε * ((4 * Ival) / (4 * Ival + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  linarith

end SquaredChevet

/-! ### 2. Degenerate dimensions -/

section DegenerateDimensions

/-- The expected squared operator norm of `S * G * T` vanishes when `S` has `0` rows. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_sq_zero_left {m n s : ℕ}
    (S : Matrix (Fin 0) (Fin m) ℝ) (T : Matrix (Fin n) (Fin s) ℝ) :
    ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix m n) = 0 := by
  have hz (G : Matrix (Fin m) (Fin n) ℝ) :
      ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
    rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
      ext v i; exact Fin.elim0 i, norm_zero, zero_pow two_ne_zero]
  simp_rw [hz]; exact integral_zero _ _

/-- The expected squared operator norm of `S * G * T` vanishes when `T` has `0` columns. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_sq_zero_right {r m n : ℕ}
    (S : Matrix (Fin r) (Fin m) ℝ) (T : Matrix (Fin n) (Fin 0) ℝ) :
    ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ∂(stdGaussianMatrix m n) = 0 := by
  have hz (G : Matrix (Fin m) (Fin n) ℝ) :
      ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ^ 2 = 0 := by
    rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
      ext v i; simp [Subsingleton.elim v 0], norm_zero, zero_pow two_ne_zero]
  simp_rw [hz]; exact integral_zero _ _

end DegenerateDimensions

end ProbabilityTheory
