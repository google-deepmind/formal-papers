module

public import PaperLib.Probability.RoughPath.DyadicLift
public import PaperLib.Probability.RoughPath.PVariation.Controlled
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Matrix Step-Two Operators and Homogeneous $p$-Variation Rough Path Distance

This module develops continuous linear matrix operators for step-two rough paths on $\mathbb{R}^d$
under the Frobenius matrix norm, together with the homogeneous $p$-variation rough path distance
`RoughPath.pRoughDist`, its pseudometric properties, quantitative local Lipschitz stability and
filter continuity for anchored trace rough integrals and Lebesgue quadratic integrals, and exact
closed-form evaluations separating step-two Lévy areas and canonical linear rough paths under
standard Lean axioms.

## Main declarations

* `RoughPath.matrixOuterProdCLM`, `RoughPath.matrixTransposeCLM`, `RoughPath.matrixContractionCLM`,
  `RoughPath.matrixContractionCLM_matrixOuterProdCLM`: continuous bilinear outer product,
  Frobenius-isometric transposition, and dual matrix contraction on `Fin d → ℝ` and
  `Matrix (Fin d) (Fin d) ℝ`.
* `RoughPath.pRoughDist`, `RoughPath.pRoughDist_nonneg`, `RoughPath.pRoughDist_self`,
  `RoughPath.pRoughDist_comm`, `RoughPath.pRoughDist_triangle`: homogeneous $p$-variation rough
  path distance on $[a, b]$ and its pseudometric laws for $2 \le p$.
* `RoughPath.norm_sub_sub_le_pRoughDist`, `RoughPath.norm_fst_sub_le_add_pRoughDist`,
  `RoughPath.norm_snd_sub_le_pRoughDist`, `RoughPath.norm_anchoredTraceIntegral_sub_le`,
  `RoughPath.tendsto_anchoredTraceIntegral_of_pRoughDist`,
  `RoughPath.norm_integral_bilinear_self_sub_le`,
  `RoughPath.tendsto_integral_bilinear_self_of_pRoughDist`: pointwise trajectory/area dominance
  and quantitative local Lipschitz stability of anchored trace and Lebesgue quadratic integrals.
* `RoughPath.pVariationSeminorm_smul_id`, `RoughPath.twoParamPVar_quadratic_smul`,
  `RoughPath.pRoughDist_same_fst_add_linear_area`, `RoughPath.pRoughDist_same_fst_pos_of_ne_zero`,
  `RoughPath.pRoughDist_linear_lift_zero`: exact closed-form evaluations on linear paths and strict
  separation of step-two paths sharing an identical first-level trajectory.

## References

* Zhongmin Qian, Xingcheng Xu, *Lévy Area Analysis and Parameter Estimation for fOU Processes
  via Non-Geometric Rough Path Theory*, arXiv:1803.11039 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius NNReal Topology

namespace RoughPath

/-! ### Continuous linear matrix operators under the Frobenius norm -/

section MatrixCLMs

private lemma frobenius_norm_sq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  have hsum0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum0,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma norm_matrixOuterProd_le (d : ℕ) (u v : Fin d → ℝ) :
    ‖matrixOuterProd (Fin d) u v‖ ≤ (d : ℝ) * ‖u‖ * ‖v‖ := by
  have hbound : 0 ≤ (d : ℝ) * ‖u‖ * ‖v‖ := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hbound).mp ?_
  rw [frobenius_norm_sq_eq]
  have hentry : ∀ i j : Fin d, (matrixOuterProd (Fin d) u v i j) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
    fun i j ↦ by
      rw [matrixOuterProd_apply]
      have hu : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
      have hv : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
      have hmul : |u i * v j| ≤ ‖u‖ * ‖v‖ := by
        rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) (norm_nonneg u)
      have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
      simpa only [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
  calc ∑ i : Fin d, ∑ j : Fin d, (matrixOuterProd (Fin d) u v i j) ^ 2
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, (‖u‖ * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = ((d : ℝ) * ‖u‖ * ‖v‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Continuous bilinear outer product $(u, v) \mapsto u v^{\mathsf{T}}$ from
$(\mathrm{Fin}\ d \to \mathbb{R})^2$ into $\mathrm{Matrix}\ (\mathrm{Fin}\ d)\ (\mathrm{Fin}\ d)\
\mathbb{R}$ equipped with the Frobenius norm. -/
noncomputable def matrixOuterProdCLM (d : ℕ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous₂ (matrixOuterProd (Fin d)) (d : ℝ) (by exact norm_matrixOuterProd_le d)

/-- Entrywise evaluation of `RoughPath.matrixOuterProdCLM`. -/
@[simp, grind =]
theorem matrixOuterProdCLM_apply (d : ℕ) (u v : Fin d → ℝ) (i j : Fin d) :
    matrixOuterProdCLM d u v i j = u i * v j := rfl

/-- Underlying bilinear map of `RoughPath.matrixOuterProdCLM`. -/
@[simp]
theorem toLinearMap₁₂_matrixOuterProdCLM (d : ℕ) :
    (matrixOuterProdCLM d).toLinearMap₁₂ = matrixOuterProd (Fin d) := rfl

/-- Quantitative Frobenius-norm bound $\|u \otimes v\|_{\mathrm{F}} \le d \|u\|_\infty \|v\|_\infty$
for `RoughPath.matrixOuterProdCLM`. -/
theorem norm_matrixOuterProdCLM_apply_le (d : ℕ) (u v : Fin d → ℝ) :
    ‖matrixOuterProdCLM d u v‖ ≤ (d : ℝ) * ‖u‖ * ‖v‖ :=
  norm_matrixOuterProd_le d u v

/-- Matrix transposition $M \mapsto M^{\mathsf{T}}$ as a Frobenius-isometric continuous linear
endomorphism of $\mathrm{Matrix}\ (\mathrm{Fin}\ d)\ (\mathrm{Fin}\ d)\ \mathbb{R}$. -/
noncomputable def matrixTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous (matrixTransposeLinearMap (Fin d)) 1 fun M ↦ by
    rw [one_mul]; exact (Matrix.frobenius_norm_transpose M).le

/-- Entrywise evaluation of `RoughPath.matrixTransposeCLM`. -/
@[simp, grind =]
theorem matrixTransposeCLM_apply (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    matrixTransposeCLM d M i j = M j i := rfl

/-- Underlying linear map of `RoughPath.matrixTransposeCLM`. -/
@[simp]
theorem toLinearMap_matrixTransposeCLM (d : ℕ) :
    (matrixTransposeCLM d).toLinearMap = matrixTransposeLinearMap (Fin d) := rfl

/-- Frobenius norm isometry of `RoughPath.matrixTransposeCLM`. -/
theorem norm_matrixTransposeCLM_apply (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖matrixTransposeCLM d M‖ = ‖M‖ :=
  Matrix.frobenius_norm_transpose M

/-- Transpose compatibility $\sigma(u \otimes v) = v \otimes u$ for `matrixOuterProdCLM`. -/
theorem matrixTransposeCLM_matrixOuterProdCLM (d : ℕ) (u v : Fin d → ℝ) :
    matrixTransposeCLM d (matrixOuterProdCLM d u v) = matrixOuterProdCLM d v u := by
  ext i j; simp [mul_comm]

private lemma norm_pi_single_one_le {d : ℕ} (i : Fin d) :
    ‖(Pi.single i 1 : Fin d → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  by_cases hik : k = i <;> simp [hik]

private lemma norm_sum_matrixContraction_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] F)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖∑ i : Fin d, ∑ j : Fin d,
        A i j • Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ)‖ ≤
      (d : ℝ) * ‖Φ‖ * ‖A‖ := by
  have hterm : ∀ i j : Fin d,
      ‖A i j • Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ)‖ ≤
        |A i j| * ‖Φ‖ := fun i j ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ)‖
        ≤ ‖Φ (Pi.single i 1 : Fin d → ℝ)‖ * ‖(Pi.single j 1 : Fin d → ℝ)‖ := (Φ _).le_opNorm _
      _ ≤ (‖Φ‖ * ‖(Pi.single i 1 : Fin d → ℝ)‖) * ‖(Pi.single j 1 : Fin d → ℝ)‖ :=
          mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖Φ‖ * 1) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_pi_single_one_le i) (norm_nonneg Φ))
          (norm_pi_single_one_le j) (norm_nonneg _) (by positivity)
      _ = ‖Φ‖ := by ring
  have hcs : (∑ i : Fin d, ∑ j : Fin d, |A i j|) ≤ (d : ℝ) * ‖A‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (by positivity)).mp ?_
    have hprod : (∑ i : Fin d, ∑ j : Fin d, |A i j|) =
        ∑ ij : Fin d × Fin d, |A ij.1 ij.2| :=
      (Fintype.sum_prod_type (fun ij : Fin d × Fin d ↦ |A ij.1 ij.2|)).symm
    rw [hprod]
    have hsq := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin d × Fin d))) (f := fun ij ↦ |A ij.1 ij.2|)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsq
    calc (∑ ij : Fin d × Fin d, |A ij.1 ij.2|) ^ 2
        ≤ (d * d : ℕ) * ∑ ij : Fin d × Fin d, |A ij.1 ij.2| ^ 2 := hsq
      _ = (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
          rw [Fintype.sum_prod_type]; simp only [Nat.cast_mul, sq_abs]; ring
      _ = ((d : ℝ) * ‖A‖) ^ 2 := by rw [mul_pow, frobenius_norm_sq_eq]
  calc ‖∑ i : Fin d, ∑ j : Fin d,
          A i j • Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ)‖
      ≤ ∑ i : Fin d,
          ‖∑ j : Fin d, A i j • Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          ‖A i j • Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ)‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j| * ‖Φ‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : Fin d, ∑ j : Fin d, |A i j|) * ‖Φ‖ := by simp_rw [← Finset.sum_mul]
    _ ≤ ((d : ℝ) * ‖A‖) * ‖Φ‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg Φ)
    _ = (d : ℝ) * ‖Φ‖ * ‖A‖ := by ring

/-- Continuous linear matrix contraction sending $\Phi : (\mathrm{Fin}\ d \to \mathbb{R}) \to_L
(\mathrm{Fin}\ d \to \mathbb{R}) \to_L F$ to $A \mapsto \sum_{i, j} A_{i, j} \Phi(e_i)(e_j)$. -/
noncomputable def matrixContractionCLM (d : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] F) →L[ℝ] (Matrix (Fin d) (Fin d) ℝ →L[ℝ] F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun Φ A ↦ ∑ i : Fin d, ∑ j : Fin d,
        A i j • Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ))
      (fun Φ Ψ A ↦ by simp [smul_add, Finset.sum_add_distrib])
      (fun c Φ A ↦ by simp [Finset.smul_sum, smul_comm c])
      (fun Φ A B ↦ by simp [add_smul, Finset.sum_add_distrib])
      (fun c Φ A ↦ by simp [mul_smul, Finset.smul_sum]))
    (d : ℝ) (by exact fun Φ A ↦ norm_sum_matrixContraction_le Φ A)

/-- Pointwise evaluation of `RoughPath.matrixContractionCLM`. -/
@[grind =]
theorem matrixContractionCLM_apply (d : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] F) (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixContractionCLM d F Φ A =
      ∑ i : Fin d, ∑ j : Fin d,
        A i j • Φ (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1 : Fin d → ℝ) := rfl

/-- Quantitative Frobenius-norm bound $\|\Lambda_d(\Phi)(A)\| \le d \|\Phi\| \|A\|_{\mathrm{F}}$
for `RoughPath.matrixContractionCLM`. -/
theorem norm_matrixContractionCLM_apply_le (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] F)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖matrixContractionCLM d F Φ A‖ ≤ (d : ℝ) * ‖Φ‖ * ‖A‖ := by
  rw [matrixContractionCLM_apply]
  exact norm_sum_matrixContraction_le Φ A

/-- Exact contraction compatibility $\Lambda_d(\Phi)(u \otimes v) = \Phi(u)(v)$ between
`RoughPath.matrixContractionCLM` and `RoughPath.matrixOuterProdCLM`. -/
@[simp]
theorem matrixContractionCLM_matrixOuterProdCLM (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] F) (u v : Fin d → ℝ) :
    matrixContractionCLM d F Φ (matrixOuterProdCLM d u v) = Φ u v := by
  have hu : u = ∑ i : Fin d, u i • (Pi.single i 1 : Fin d → ℝ) := by
    ext k; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin d, v j • (Pi.single j 1 : Fin d → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul,
    matrixContractionCLM_apply, matrixOuterProdCLM_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

end MatrixCLMs

/-! ### Homogeneous $p$-variation rough path distance -/

section PRoughDist

variable {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]

/-- Homogeneous $p$-variation rough path distance on $[a, b]$:
$\max(\|X^1 - Y^1\|_{p\text{-var};[a, b]}, \|X^2 - Y^2\|_{(p/2)\text{-var};[a, b]})$. -/
noncomputable def pRoughDist (p a b : ℝ) (X Y : (ℝ → V) × (ℝ × ℝ → W)) : ℝ :=
  max (pVariationSeminorm p (X.1 - Y.1) (Set.Icc a b))
    (twoParamPVar (p / 2) (X.2 - Y.2) a b)

/-- Explicit equational unfolding of `RoughPath.pRoughDist`. -/
theorem pRoughDist_def (p a b : ℝ) (X Y : (ℝ → V) × (ℝ × ℝ → W)) :
    pRoughDist p a b X Y =
      max (pVariationSeminorm p (X.1 - Y.1) (Set.Icc a b))
        (twoParamPVar (p / 2) (X.2 - Y.2) a b) := rfl

/-- Nonnegativity of `RoughPath.pRoughDist`. -/
theorem pRoughDist_nonneg (p a b : ℝ) (X Y : (ℝ → V) × (ℝ × ℝ → W)) :
    0 ≤ pRoughDist p a b X Y :=
  le_max_of_le_left (pVariationSeminorm_nonneg p (X.1 - Y.1) (Icc a b))

/-- Self-distance vanishes for $0 < p$: `pRoughDist p a b X X = 0`. -/
theorem pRoughDist_self {p : ℝ} (hp : 0 < p) (a b : ℝ) (X : (ℝ → V) × (ℝ × ℝ → W)) :
    pRoughDist p a b X X = 0 := by
  rw [pRoughDist_def, sub_self, sub_self]
  have h1 : pVariationSeminorm p (0 : ℝ → V) (Icc a b) = 0 :=
    pVariationSeminorm_const hp 0 (Icc a b)
  rw [h1, twoParamPVar_zero (half_pos hp) a b, max_self]

/-- Symmetry of `RoughPath.pRoughDist`. -/
theorem pRoughDist_comm (p a b : ℝ) (X Y : (ℝ → V) × (ℝ × ℝ → W)) :
    pRoughDist p a b X Y = pRoughDist p a b Y X := by
  rw [pRoughDist_def, pRoughDist_def, show Y.1 - X.1 = -(X.1 - Y.1) by abel,
    show Y.2 - X.2 = -(X.2 - Y.2) by abel, pVariationSeminorm_neg, twoParamPVar_neg]

/-- First-level $p$-variation seminorm is bounded by `RoughPath.pRoughDist`. -/
theorem pVariationSeminorm_sub_le_pRoughDist (p a b : ℝ) (X Y : (ℝ → V) × (ℝ × ℝ → W)) :
    pVariationSeminorm p (X.1 - Y.1) (Icc a b) ≤ pRoughDist p a b X Y :=
  le_max_left _ _

/-- Second-level $(p / 2)$-variation seminorm is bounded by `RoughPath.pRoughDist`. -/
theorem twoParamPVar_sub_le_pRoughDist (p a b : ℝ) (X Y : (ℝ → V) × (ℝ × ℝ → W)) :
    twoParamPVar (p / 2) (X.2 - Y.2) a b ≤ pRoughDist p a b X Y :=
  le_max_right _ _

/-- Triangle inequality for `RoughPath.pRoughDist` in the rough regime $2 \le p$ under finite
variation of pairwise differences. -/
theorem pRoughDist_triangle {p a b : ℝ} (hp : 2 ≤ p) {X Y Z : (ℝ → V) × (ℝ × ℝ → W)}
    (hXY₁ : HasFinitePVariationOn p (X.1 - Y.1) (Icc a b))
    (hYZ₁ : HasFinitePVariationOn p (Y.1 - Z.1) (Icc a b))
    (hXY₂ : HasFiniteTwoParamPVar (p / 2) (X.2 - Y.2) a b)
    (hYZ₂ : HasFiniteTwoParamPVar (p / 2) (Y.2 - Z.2) a b) :
    pRoughDist p a b X Z ≤ pRoughDist p a b X Y + pRoughDist p a b Y Z := by
  have hp1 : 1 ≤ p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  refine max_le ?_ ?_
  · rw [show X.1 - Z.1 = (X.1 - Y.1) + (Y.1 - Z.1) by abel]
    exact (pVariationSeminorm_add_le hp1 hXY₁ hYZ₁).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [show X.2 - Z.2 = (X.2 - Y.2) + (Y.2 - Z.2) by abel]
    exact (twoParamPVar_add_le hp2 hXY₂ hYZ₂).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Pointwise anchored increment stability: for $0 < p$ and $t \in [a, b]$,
$\|(X^1_t - Y^1_t) - (X^1_a - Y^1_a)\| \le \mathrm{pRoughDist}\ p\ a\ b\ X\ Y$. -/
theorem norm_sub_sub_le_pRoughDist {p a b t : ℝ} (hp : 0 < p) {X Y : (ℝ → V) × (ℝ × ℝ → W)}
    (hXY₁ : HasFinitePVariationOn p (X.1 - Y.1) (Icc a b)) (ht : t ∈ Icc a b) :
    ‖(X.1 t - Y.1 t) - (X.1 a - Y.1 a)‖ ≤ pRoughDist p a b X Y := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [pRoughDist_def]
  exact ((hXY₁.dist_le_pVariationSeminorm hp ht ha).trans_eq' (by simp [dist_eq_norm])).trans
    (le_max_left _ _)

/-- Pointwise trajectory stability on $[a, b]$ ($0 < p$):
$\|X^1_t - Y^1_t\| \le \|X^1_a - Y^1_a\| + \mathrm{pRoughDist}\ p\ a\ b\ X\ Y$. -/
theorem norm_fst_sub_le_add_pRoughDist {p a b t : ℝ} (hp : 0 < p) {X Y : (ℝ → V) × (ℝ × ℝ → W)}
    (hXY₁ : HasFinitePVariationOn p (X.1 - Y.1) (Icc a b)) (ht : t ∈ Icc a b) :
    ‖X.1 t - Y.1 t‖ ≤ ‖X.1 a - Y.1 a‖ + pRoughDist p a b X Y := by
  calc ‖X.1 t - Y.1 t‖
      = ‖(X.1 a - Y.1 a) + ((X.1 t - Y.1 t) - (X.1 a - Y.1 a))‖ := by congr 1; abel
    _ ≤ ‖X.1 a - Y.1 a‖ + ‖(X.1 t - Y.1 t) - (X.1 a - Y.1 a)‖ := norm_add_le _ _
    _ ≤ ‖X.1 a - Y.1 a‖ + pRoughDist p a b X Y :=
        add_le_add_right (norm_sub_sub_le_pRoughDist hp hXY₁ ht) _

/-- Step-two stability on $[a, b]$ ($0 < p$): for $s \le t$ in $[a, b]$,
$\|X^2(s, t) - Y^2(s, t)\| \le \mathrm{pRoughDist}\ p\ a\ b\ X\ Y$. -/
theorem norm_snd_sub_le_pRoughDist {p a b s t : ℝ} (hp : 0 < p) {X Y : (ℝ → V) × (ℝ × ℝ → W)}
    (hXY₂ : HasFiniteTwoParamPVar (p / 2) (X.2 - Y.2) a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖X.2 (s, t) - Y.2 (s, t)‖ ≤ pRoughDist p a b X Y :=
  (norm_le_twoParamPVar (half_pos hp) hXY₂ hs ht hst).trans (le_max_right _ _)

/-- Step-two endpoint stability at $(a, b)$ ($0 < p$, $a \le b$):
$\|X^2(a, b) - Y^2(a, b)\| \le \mathrm{pRoughDist}\ p\ a\ b\ X\ Y$. -/
theorem norm_snd_endpoints_sub_le_pRoughDist {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b)
    {X Y : (ℝ → V) × (ℝ × ℝ → W)} (hXY₂ : HasFiniteTwoParamPVar (p / 2) (X.2 - Y.2) a b) :
    ‖X.2 (a, b) - Y.2 (a, b)‖ ≤ pRoughDist p a b X Y :=
  norm_snd_sub_le_pRoughDist hp hXY₂ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

end PRoughDist

/-! ### Quantitative stability of anchored trace and Lebesgue quadratic integrals -/

section AnchoredTraceStability

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Quantitative local Lipschitz stability of the anchored trace rough integral
$(X, \mathbb{X}) \mapsto B(X_a)(X_b - X_a) + \mathbb{X}(a, b)$ with respect to
$\|X_a - Y_a\| + \mathrm{pRoughDist}\ p\ a\ b\ X\ Y$. -/
theorem norm_anchoredTraceIntegral_sub_le {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b)
    (B : V →L[ℝ] V →L[ℝ] W) {X Y : (ℝ → V) × (ℝ × ℝ → W)}
    (hXY₁ : HasFinitePVariationOn p (X.1 - Y.1) (Icc a b))
    (hXY₂ : HasFiniteTwoParamPVar (p / 2) (X.2 - Y.2) a b) :
    ‖(B (X.1 a) (X.1 b - X.1 a) + X.2 (a, b)) - (B (Y.1 a) (Y.1 b - Y.1 a) + Y.2 (a, b))‖ ≤
      (‖B‖ * (‖X.1 b - X.1 a‖ + ‖X.1 a‖ + ‖X.1 a - Y.1 a‖) + 1) *
        (‖X.1 a - Y.1 a‖ + pRoughDist p a b X Y) := by
  set δ₀ : ℝ := ‖X.1 a - Y.1 a‖
  set δ₁ : ℝ := pRoughDist p a b X Y
  have hδ₀ : 0 ≤ δ₀ := norm_nonneg _
  have hδ₁ : 0 ≤ δ₁ := pRoughDist_nonneg p a b X Y
  have hdecomp : (B (X.1 a) (X.1 b - X.1 a) + X.2 (a, b)) -
      (B (Y.1 a) (Y.1 b - Y.1 a) + Y.2 (a, b)) =
      B (X.1 a - Y.1 a) (X.1 b - X.1 a) +
        B (Y.1 a) ((X.1 b - Y.1 b) - (X.1 a - Y.1 a)) +
        (X.2 (a, b) - Y.2 (a, b)) := by
    simp only [map_sub, sub_apply]; abel
  have hY_a : ‖Y.1 a‖ ≤ ‖X.1 a‖ + δ₀ := by
    calc ‖Y.1 a‖ = ‖X.1 a - (X.1 a - Y.1 a)‖ := by congr 1; abel
      _ ≤ ‖X.1 a‖ + δ₀ := norm_sub_le _ _
  have h1 : ‖B (X.1 a - Y.1 a) (X.1 b - X.1 a)‖ ≤ ‖B‖ * ‖X.1 b - X.1 a‖ * δ₀ := by
    calc ‖B (X.1 a - Y.1 a) (X.1 b - X.1 a)‖
        ≤ ‖B (X.1 a - Y.1 a)‖ * ‖X.1 b - X.1 a‖ := (B _).le_opNorm _
      _ ≤ (‖B‖ * δ₀) * ‖X.1 b - X.1 a‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * ‖X.1 b - X.1 a‖ * δ₀ := by ring
  have h2 : ‖B (Y.1 a) ((X.1 b - Y.1 b) - (X.1 a - Y.1 a))‖ ≤
      ‖B‖ * (‖X.1 a‖ + δ₀) * δ₁ := by
    calc ‖B (Y.1 a) ((X.1 b - Y.1 b) - (X.1 a - Y.1 a))‖
        ≤ ‖B (Y.1 a)‖ * ‖(X.1 b - Y.1 b) - (X.1 a - Y.1 a)‖ := (B _).le_opNorm _
      _ ≤ (‖B‖ * ‖Y.1 a‖) * δ₁ := mul_le_mul (B.le_opNorm _)
          (norm_sub_sub_le_pRoughDist hp hXY₁ (right_mem_Icc.mpr hab)) (norm_nonneg _)
          (mul_nonneg (norm_nonneg B) (norm_nonneg _))
      _ ≤ (‖B‖ * (‖X.1 a‖ + δ₀)) * δ₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_a (norm_nonneg B)) hδ₁
      _ = ‖B‖ * (‖X.1 a‖ + δ₀) * δ₁ := by ring
  have h3 : ‖X.2 (a, b) - Y.2 (a, b)‖ ≤ δ₁ :=
    norm_snd_endpoints_sub_le_pRoughDist hp hab hXY₂
  have hslack : 0 ≤ ‖B‖ * ‖X.1 b - X.1 a‖ * δ₁ + ‖B‖ * (‖X.1 a‖ + δ₀) * δ₀ :=
    add_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg _)) hδ₁)
      (mul_nonneg (mul_nonneg (norm_nonneg B) (add_nonneg (norm_nonneg _) hδ₀)) hδ₀)
  rw [hdecomp]
  calc ‖B (X.1 a - Y.1 a) (X.1 b - X.1 a) +
        B (Y.1 a) ((X.1 b - Y.1 b) - (X.1 a - Y.1 a)) + (X.2 (a, b) - Y.2 (a, b))‖
      ≤ ‖B (X.1 a - Y.1 a) (X.1 b - X.1 a)‖ +
          ‖B (Y.1 a) ((X.1 b - Y.1 b) - (X.1 a - Y.1 a))‖ + ‖X.2 (a, b) - Y.2 (a, b)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖B‖ * ‖X.1 b - X.1 a‖ * δ₀ + ‖B‖ * (‖X.1 a‖ + δ₀) * δ₁ + δ₁ :=
        add_le_add (add_le_add h1 h2) h3
    _ ≤ (‖B‖ * (‖X.1 b - X.1 a‖ + ‖X.1 a‖ + δ₀) + 1) * (δ₀ + δ₁) := by
        linarith

/-- Filter convergence of the anchored trace rough integral under convergence in
$\|X_{n, a} - X_a\| + \mathrm{pRoughDist}\ p\ a\ b\ X_n\ X$. -/
theorem tendsto_anchoredTraceIntegral_of_pRoughDist {ι : Type*} {l : Filter ι}
    {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b) (B : V →L[ℝ] V →L[ℝ] W)
    {Xseq : ι → (ℝ → V) × (ℝ × ℝ → W)} {X : (ℝ → V) × (ℝ × ℝ → W)}
    (hfin₁ : ∀ᶠ n in l, HasFinitePVariationOn p (X.1 - (Xseq n).1) (Icc a b))
    (hfin₂ : ∀ᶠ n in l, HasFiniteTwoParamPVar (p / 2) (X.2 - (Xseq n).2) a b)
    (htend : Tendsto (fun n ↦ ‖(Xseq n).1 a - X.1 a‖ + pRoughDist p a b (Xseq n) X) l (𝓝 0)) :
    Tendsto (fun n ↦ B ((Xseq n).1 a) ((Xseq n).1 b - (Xseq n).1 a) + (Xseq n).2 (a, b)) l
      (𝓝 (B (X.1 a) (X.1 b - X.1 a) + X.2 (a, b))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n ↦
      (‖B‖ * (‖X.1 b - X.1 a‖ + ‖X.1 a‖ + ‖X.1 a - (Xseq n).1 a‖) + 1) *
        (‖(Xseq n).1 a - X.1 a‖ + pRoughDist p a b (Xseq n) X)) l (𝓝 0) := by
    have hnorm_a : Tendsto (fun n ↦ ‖X.1 a - (Xseq n).1 a‖) l (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_sub_rev]; exact le_add_of_nonneg_right (pRoughDist_nonneg p a b (Xseq n) X)) htend
    simpa using (((tendsto_const_nhds.add hnorm_a).const_mul ‖B‖).add tendsto_const_nhds).mul htend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hfin₁, hfin₂] with n h1 h2
  rw [norm_sub_rev]
  simpa only [norm_sub_rev (X.1 a) ((Xseq n).1 a), pRoughDist_comm p a b X (Xseq n)] using
    norm_anchoredTraceIntegral_sub_le hp hab B h1 h2

end AnchoredTraceStability

section QuadraticIntegralStability

variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quantitative local Lipschitz stability of the Lebesgue quadratic integral
$X \mapsto \int_a^b B(X_s)(X_s)\,\mathrm{d}s$ with respect to
$\|X_a - Y_a\| + \mathrm{pRoughDist}\ p\ a\ b\ X\ Y$. -/
theorem norm_integral_bilinear_self_sub_le {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b)
    (B : V →L[ℝ] V →L[ℝ] F) {X Y : (ℝ → V) × (ℝ × ℝ → W)}
    (hX_cont : ContinuousOn X.1 (Icc a b)) (hY_cont : ContinuousOn Y.1 (Icc a b))
    (hX_var : HasFinitePVariationOn p X.1 (Icc a b))
    (hXY₁ : HasFinitePVariationOn p (X.1 - Y.1) (Icc a b)) :
    ‖(∫ s in a..b, B (X.1 s) (X.1 s)) - ∫ s in a..b, B (Y.1 s) (Y.1 s)‖ ≤
      (b - a) * ‖B‖ *
        (2 * (‖X.1 a‖ + pVariationSeminorm p X.1 (Icc a b)) +
          (‖X.1 a - Y.1 a‖ + pRoughDist p a b X Y)) *
        (‖X.1 a - Y.1 a‖ + pRoughDist p a b X Y) := by
  set M : ℝ := ‖X.1 a‖ + pVariationSeminorm p X.1 (Icc a b)
  set δ : ℝ := ‖X.1 a - Y.1 a‖ + pRoughDist p a b X Y
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _)
  have hδ : 0 ≤ δ := add_nonneg (norm_nonneg _) (pRoughDist_nonneg p a b X Y)
  have hintX : IntervalIntegrable (fun s ↦ B (X.1 s) (X.1 s)) volume a b :=
    (B.isBoundedBilinearMap.continuous.comp_continuousOn
      (hX_cont.prodMk hX_cont)).intervalIntegrable_of_Icc hab
  have hintY : IntervalIntegrable (fun s ↦ B (Y.1 s) (Y.1 s)) volume a b :=
    (B.isBoundedBilinearMap.continuous.comp_continuousOn
      (hY_cont.prodMk hY_cont)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hintX hintY]
  have hpt : ∀ s ∈ uIoc a b,
      ‖B (X.1 s) (X.1 s) - B (Y.1 s) (Y.1 s)‖ ≤ ‖B‖ * (2 * M + δ) * δ := fun s hs ↦ by
    rw [uIoc_of_le hab] at hs
    have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    have hXs : ‖X.1 s‖ ≤ M := by
      have hd := hX_var.dist_le_pVariationSeminorm hp hs_mem (left_mem_Icc.mpr hab)
      rw [dist_eq_norm] at hd
      calc ‖X.1 s‖ = ‖X.1 a + (X.1 s - X.1 a)‖ := by congr 1; abel
        _ ≤ ‖X.1 a‖ + ‖X.1 s - X.1 a‖ := norm_add_le _ _
        _ ≤ M := add_le_add_right hd _
    have hdiff_s : ‖X.1 s - Y.1 s‖ ≤ δ := norm_fst_sub_le_add_pRoughDist hp hXY₁ hs_mem
    have hYs : ‖Y.1 s‖ ≤ M + δ := by
      calc ‖Y.1 s‖ = ‖X.1 s - (X.1 s - Y.1 s)‖ := by congr 1; abel
        _ ≤ ‖X.1 s‖ + ‖X.1 s - Y.1 s‖ := norm_sub_le _ _
        _ ≤ M + δ := add_le_add hXs hdiff_s
    have hbilin : B (X.1 s) (X.1 s) - B (Y.1 s) (Y.1 s) =
        B (X.1 s - Y.1 s) (X.1 s) + B (Y.1 s) (X.1 s - Y.1 s) := by
      simp only [map_sub, sub_apply]; abel
    rw [hbilin]
    have hA : ‖B (X.1 s - Y.1 s) (X.1 s)‖ ≤ ‖B‖ * δ * M := by
      calc ‖B (X.1 s - Y.1 s) (X.1 s)‖
          ≤ (‖B‖ * ‖X.1 s - Y.1 s‖) * ‖X.1 s‖ :=
            ((B _).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
        _ ≤ (‖B‖ * δ) * M := mul_le_mul
            (mul_le_mul_of_nonneg_left hdiff_s (norm_nonneg B)) hXs (norm_nonneg _)
            (mul_nonneg (norm_nonneg B) hδ)
        _ = ‖B‖ * δ * M := by ring
    have hB : ‖B (Y.1 s) (X.1 s - Y.1 s)‖ ≤ ‖B‖ * (M + δ) * δ := by
      calc ‖B (Y.1 s) (X.1 s - Y.1 s)‖
          ≤ (‖B‖ * ‖Y.1 s‖) * ‖X.1 s - Y.1 s‖ :=
            ((B _).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
        _ ≤ (‖B‖ * (M + δ)) * δ := mul_le_mul
            (mul_le_mul_of_nonneg_left hYs (norm_nonneg B)) hdiff_s (norm_nonneg _)
            (mul_nonneg (norm_nonneg B) (add_nonneg hM hδ))
        _ = ‖B‖ * (M + δ) * δ := by ring
    exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring)

/-- Filter convergence of the Lebesgue quadratic integral under convergence in
$\|X_{n, a} - X_a\| + \mathrm{pRoughDist}\ p\ a\ b\ X_n\ X$. -/
theorem tendsto_integral_bilinear_self_of_pRoughDist {ι : Type*} {l : Filter ι}
    {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b) (B : V →L[ℝ] V →L[ℝ] F)
    {Xseq : ι → (ℝ → V) × (ℝ × ℝ → W)} {X : (ℝ → V) × (ℝ × ℝ → W)}
    (hX_cont : ContinuousOn X.1 (Icc a b)) (hX_var : HasFinitePVariationOn p X.1 (Icc a b))
    (hseq_cont : ∀ᶠ n in l, ContinuousOn (Xseq n).1 (Icc a b))
    (hfin₁ : ∀ᶠ n in l, HasFinitePVariationOn p (X.1 - (Xseq n).1) (Icc a b))
    (htend : Tendsto (fun n ↦ ‖(Xseq n).1 a - X.1 a‖ + pRoughDist p a b (Xseq n) X) l (𝓝 0)) :
    Tendsto (fun n ↦ ∫ s in a..b, B ((Xseq n).1 s) ((Xseq n).1 s)) l
      (𝓝 (∫ s in a..b, B (X.1 s) (X.1 s))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M : ℝ := ‖X.1 a‖ + pVariationSeminorm p X.1 (Icc a b)
  have hzero : Tendsto (fun n ↦
      (b - a) * ‖B‖ *
        (2 * M + (‖(Xseq n).1 a - X.1 a‖ + pRoughDist p a b (Xseq n) X)) *
        (‖(Xseq n).1 a - X.1 a‖ + pRoughDist p a b (Xseq n) X)) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds.add htend).const_mul ((b - a) * ‖B‖)).mul htend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hseq_cont, hfin₁] with n hcont h1
  rw [norm_sub_rev]
  simpa only [norm_sub_rev (X.1 a) ((Xseq n).1 a), pRoughDist_comm p a b X (Xseq n)] using
    norm_integral_bilinear_self_sub_le hp hab B hX_cont hcont hX_var h1

end QuadraticIntegralStability

/-! ### Exact linear-path evaluations and step-two area separation benchmarks -/

section PRoughBenchmarks

private lemma sum_rpow_le_rpow_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ} {ρ : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hρ : 1 ≤ ρ) :
    (∑ i ∈ s, f i ^ ρ) ≤ (∑ i ∈ s, f i) ^ ρ := by
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow (by linarith : ρ ≠ 0)]
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have ht : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hstep := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hconv : f a ^ ρ + (∑ i ∈ t, f i) ^ ρ ≤ (f a + ∑ i ∈ t, f i) ^ ρ := by
      have hnn := NNReal.add_rpow_le_rpow_add (Real.toNNReal (f a))
        (Real.toNNReal (∑ i ∈ t, f i)) hρ
      have hcast : ((Real.toNNReal (f a) : ℝ) ^ ρ + (Real.toNNReal (∑ i ∈ t, f i) : ℝ) ^ ρ) ≤
          ((Real.toNNReal (f a) : ℝ) + (Real.toNNReal (∑ i ∈ t, f i) : ℝ)) ^ ρ := by
        exact_mod_cast hnn
      rwa [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ ht] at hcast
    exact (add_le_add_right hstep _).trans hconv

/-- Exact $p$-variation seminorm of a linear path $t \mapsto t \cdot v$ on $[a, b]$
($1 \le p$, $a \le b$). -/
theorem pVariationSeminorm_smul_id {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {p a b : ℝ} (hp : 1 ≤ p) (hab : a ≤ b) (v : V) :
    pVariationSeminorm p (fun t : ℝ ↦ t • v) (Icc a b) = (b - a) * ‖v‖ := by
  let L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hL_eq : (fun t : ℝ ↦ t • v) = L ∘ (id : ℝ → ℝ) := by
    ext t; simp [L]
  have hL_norm : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound L (norm_nonneg v) fun t ↦ by
    simp [L, norm_smul, mul_comm]
  have hid : HasFinitePVariationOn p (id : ℝ → ℝ) (Icc a b) :=
    ((hasFinitePVariationOn_one_iff id (Icc a b)).mpr (BoundedVariationOn.id_Icc a b)).of_le
      zero_lt_one hp
  have hf : HasFinitePVariationOn p (fun t : ℝ ↦ t • v) (Icc a b) := by
    rw [hL_eq]; exact L.hasFinitePVariationOn_comp (zero_le_one.trans hp) hid
  refine le_antisymm ?_ ?_
  · rw [hL_eq]
    calc pVariationSeminorm p (L ∘ (id : ℝ → ℝ)) (Icc a b)
        ≤ ‖L‖ * pVariationSeminorm p (id : ℝ → ℝ) (Icc a b) :=
          L.pVariationSeminorm_comp_le (zero_lt_one.trans_le hp) hid
      _ = ‖L‖ * (b - a) := by rw [pVariationSeminorm_id_Icc hp hab]
      _ ≤ ‖v‖ * (b - a) := mul_le_mul_of_nonneg_right hL_norm (sub_nonneg.mpr hab)
      _ = (b - a) * ‖v‖ := mul_comm _ _
  · have hlow := hf.dist_le_pVariationSeminorm (zero_lt_one.trans_le hp)
      (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
    simpa only [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)] using hlow

/-- Exact two-parameter $q$-variation of the quadratic increment $(s, t) \mapsto \frac{1}{2}(t -
s)^2 w$ on $[a, b]$ for $1 / 2 \le q$ and $a \le b$. -/
theorem twoParamPVar_quadratic_smul {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {q a b : ℝ} (hq : 1 / 2 ≤ q) (hab : a ≤ b) (w : W) :
    twoParamPVar q (fun st : ℝ × ℝ ↦ ((st.2 - st.1) ^ 2 / 2) • w) a b =
      (b - a) ^ 2 / 2 * ‖w‖ := by
  have hq0 : 0 < q := by linarith
  have h2q : 1 ≤ 2 * q := by linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  let R : ℝ × ℝ → W := fun st ↦ ((st.2 - st.1) ^ 2 / 2) • w
  set B : ℝ := (b - a) ^ 2 / 2 * ‖w‖
  have hB : 0 ≤ B := by positivity
  have hchain : ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ Icc a b) →
      ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ q ≤ B ^ q := fun n u hu hus ↦ by
    have hdu : ∀ i ∈ Finset.range n, 0 ≤ u (i + 1) - u i := fun i hi ↦ by
      have hi' : i < n := Finset.mem_range.mp hi
      exact sub_nonneg.mpr (hu (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega))
    have hterm : ∀ i ∈ Finset.range n,
        ‖R (u i, u (i + 1))‖ ^ q = (‖w‖ / 2) ^ q * (u (i + 1) - u i) ^ (2 * q) := fun i hi ↦ by
      have h0 : 0 ≤ u (i + 1) - u i := hdu i hi
      dsimp only [R]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show (u (i + 1) - u i) ^ 2 / 2 * ‖w‖ = (‖w‖ / 2) * (u (i + 1) - u i) ^ 2 by ring,
        Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul h0, Nat.cast_ofNat]
    have hsum_le : ∑ i ∈ Finset.range n, (u (i + 1) - u i) ≤ b - a := by
      rw [Finset.sum_range_sub]
      rcases Nat.eq_zero_or_pos n with rfl | _
      · simp [hba]
      · exact sub_le_sub (hus n le_rfl).2 (hus 0 (Nat.zero_le n)).1
    calc ∑ i ∈ Finset.range n, ‖R (u i, u (i + 1))‖ ^ q
        = ∑ i ∈ Finset.range n, (‖w‖ / 2) ^ q * (u (i + 1) - u i) ^ (2 * q) :=
          Finset.sum_congr rfl hterm
      _ = (‖w‖ / 2) ^ q * ∑ i ∈ Finset.range n, (u (i + 1) - u i) ^ (2 * q) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (‖w‖ / 2) ^ q * (∑ i ∈ Finset.range n, (u (i + 1) - u i)) ^ (2 * q) :=
          mul_le_mul_of_nonneg_left (sum_rpow_le_rpow_sum_nonneg _ hdu h2q) (by positivity)
      _ ≤ (‖w‖ / 2) ^ q * (b - a) ^ (2 * q) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Finset.sum_nonneg hdu) hsum_le (by positivity)) (by positivity)
      _ = B ^ q := by
          dsimp only [B]
          rw [show (b - a) ^ 2 / 2 * ‖w‖ = (‖w‖ / 2) * (b - a) ^ 2 by ring,
            Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hba, Nat.cast_ofNat]
  have hfin : HasFiniteTwoParamPVar q R a b :=
    hasFiniteTwoParamPVar_of_sum_norm_rpow_le hq0 hchain
  refine le_antisymm (twoParamPVar_le_of_sum_norm_rpow_le hq0 hB hchain) ?_
  have hlow := norm_le_twoParamPVar hq0 hfin (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hnorm_ab : ‖R (a, b)‖ = B := by
    dsimp only [R, B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rwa [hnorm_ab] at hlow

/-- **Pure step-two Lévy area separation**: for $2 \le p$ and $a \le b$, shifting the second level
of $(X, \mathbb{X})$ by a linear area increment $(s, t) \mapsto (t - s) \cdot A$ while keeping the
first-level trajectory $X$ unchanged yields exact rough distance $(b - a) \|A\|$. -/
theorem pRoughDist_same_fst_add_linear_area {V W : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {p a b : ℝ} (hp : 2 ≤ p) (hab : a ≤ b)
    (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (A : W) :
    pRoughDist p a b (X, 𝕏 + fun st : ℝ × ℝ ↦ (st.2 - st.1) • A) (X, 𝕏) = (b - a) * ‖A‖ := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  rw [pRoughDist_def]
  simp only [sub_self, add_sub_cancel_left]
  have h1 : pVariationSeminorm p (0 : ℝ → V) (Icc a b) = 0 :=
    pVariationSeminorm_const hp0 0 (Icc a b)
  have h2 : (fun st : ℝ × ℝ ↦ (st.2 - st.1) • A) = chordalIncrement (fun t : ℝ ↦ t • A) := by
    ext st; simp [chordalIncrement_apply, sub_smul]
  rw [h1, h2, twoParamPVar_chordalIncrement, pVariationSeminorm_smul_id hp2 hab A,
    max_eq_right (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg A))]

/-- **Strict area separation**: on any non-degenerate interval $a < b$ in a normed space $W$, two
step-two paths with identical first-level trajectory $X$ and distinct linear area $A \neq 0$ have
zero first-level $p$-variation distance yet strictly positive `RoughPath.pRoughDist` ($2 \le p$). -/
theorem pRoughDist_same_fst_pos_of_ne_zero {V W : Type*} [SeminormedAddCommGroup V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p a b : ℝ} (hp : 2 ≤ p) (hab : a < b)
    (X : ℝ → V) (𝕏 : ℝ × ℝ → W) {A : W} (hA : A ≠ 0) :
    pVariationSeminorm p
        ((X, 𝕏 + fun st : ℝ × ℝ ↦ (st.2 - st.1) • A).1 - (X, 𝕏).1) (Icc a b) = 0 ∧
      0 < pRoughDist p a b (X, 𝕏 + fun st : ℝ × ℝ ↦ (st.2 - st.1) • A) (X, 𝕏) := by
  refine ⟨?_, ?_⟩
  · simp only [sub_self]
    exact pVariationSeminorm_const (by linarith) 0 (Icc a b)
  · rw [pRoughDist_same_fst_add_linear_area hp hab.le]
    exact mul_pos (sub_pos.mpr hab) (norm_pos_iff.mpr hA)

/-- **Exact evaluation on canonical linear rough paths**: for $1 \le p$ and $a \le b$, the
homogeneous $p$-rough distance from $(t \mapsto t \cdot v, (s, t) \mapsto \frac{1}{2}(t - s)^2 w)$
to the zero rough path on $[a, b]$ equals $\max((b - a)\|v\|, \frac{1}{2}(b - a)^2 \|w\|)$. -/
theorem pRoughDist_linear_lift_zero {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {p a b : ℝ} (hp : 1 ≤ p) (hab : a ≤ b)
    (v : V) (w : W) :
    pRoughDist p a b (fun t : ℝ ↦ t • v, fun st : ℝ × ℝ ↦ ((st.2 - st.1) ^ 2 / 2) • w)
      (0, 0) = max ((b - a) * ‖v‖) ((b - a) ^ 2 / 2 * ‖w‖) := by
  rw [pRoughDist_def, sub_zero, sub_zero, pVariationSeminorm_smul_id hp hab v,
    twoParamPVar_quadratic_smul (by linarith) hab w]

end PRoughBenchmarks

end RoughPath
