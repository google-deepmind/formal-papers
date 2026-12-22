module

public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import PaperLib.NumericalAnalysis.Approximation.ModifiedBernstein.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Modified Bernstein Mass and Stiffness Matrices, Integration by Parts, and $L^2$ Projection

Galerkin linear algebra and variational calculus for the homogeneous-Dirichlet modified Bernstein
basis $B_{j, m}(x)$ on $[a, b]$: mass (`modifiedBernsteinGram`) and stiffness
(`modifiedBernsteinStiffness`) matrices, positive definiteness, discrete Poincaré bound,
reaction--diffusion step invertibility, boundary integration by parts, unique $L^2$ projection with
Dirichlet boundary shift, and $m = 0$ unit-interval and sharpness witnesses.

## Main declarations

- Matrices: `PaperLib.NumericalAnalysis.modifiedBernsteinGram` (`_def`, `_apply`, `_self`,
  `_transpose`, `_isHermitian`, `_posSemidef`),
  `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness` (`_def`, `_apply`, `_self`, `_transpose`,
  `_isHermitian`, `_posSemidef`).
- Positivity & Poincaré:
  `PaperLib.NumericalAnalysis.dotProduct_modifiedBernsteinGram_mulVec_self`,
  `PaperLib.NumericalAnalysis.dotProduct_modifiedBernsteinStiffness_mulVec_self`,
  `PaperLib.NumericalAnalysis.posDef_modifiedBernsteinGram`,
  `PaperLib.NumericalAnalysis.posDef_modifiedBernsteinStiffness`,
  `PaperLib.NumericalAnalysis.isUnit_modifiedBernsteinGram`,
  `PaperLib.NumericalAnalysis.isUnit_modifiedBernsteinStiffness`,
  `PaperLib.NumericalAnalysis.dotProduct_modifiedBernsteinGram_mulVec_le_stiffness`,
  `PaperLib.NumericalAnalysis.posDef_smul_stiffness_add_smul_gram`,
  `PaperLib.NumericalAnalysis.posDef_smul_stiffness_add_smul_gram_of_nonneg_pos`,
  `PaperLib.NumericalAnalysis.posDef_smul_stiffness_add_smul_gram_of_gt`,
  `PaperLib.NumericalAnalysis.isUnit_smul_stiffness_add_smul_gram`,
  `PaperLib.NumericalAnalysis.isUnit_smul_stiffness_add_smul_gram_of_nonneg_pos`.
- Integration by parts:
  `PaperLib.NumericalAnalysis.integral_neg_deriv_deriv_mul_eq_sub_boundary`,
  `PaperLib.NumericalAnalysis.integral_neg_deriv_deriv_mul_modifiedBernstein`,
  `PaperLib.NumericalAnalysis.integral_neg_deriv_deriv_shift_sum_modifiedBernstein`.
- $L^2$ projection: `PaperLib.NumericalAnalysis.modifiedBernsteinInitRHS` (`_def`, `_apply`,
  `_self`, `_eq_momentVec`),
  `PaperLib.NumericalAnalysis.modifiedBernstein_galerkinProj_iff_integral`,
  `PaperLib.NumericalAnalysis.existsUnique_modifiedBernstein_galerkinProj`,
  `PaperLib.NumericalAnalysis.l2ApproxError_modifiedBernstein_eq_add`,
  `PaperLib.NumericalAnalysis.integral_sub_modifiedBernstein_mul_eq_zero_of_mem_span`,
  `PaperLib.NumericalAnalysis.integral_sq_modifiedBernstein_galerkinProj_le_of_natDegree_le`.
- Witnesses: `PaperLib.NumericalAnalysis.modifiedBernsteinGram_unit_zero_zero`,
  `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness_unit_zero_zero`,
  `PaperLib.NumericalAnalysis.not_posDef_modifiedBernsteinGram_self`,
  `PaperLib.NumericalAnalysis.not_posDef_modifiedBernsteinStiffness_self`,
  `PaperLib.NumericalAnalysis.smul_stiffness_add_smul_gram_unit_zero_eq_zero`,
  `PaperLib.NumericalAnalysis.not_isUnit_smul_stiffness_add_smul_gram_unit_zero`,
  `PaperLib.NumericalAnalysis.not_posDef_smul_stiffness_add_smul_gram_unit_zero`.

## References

- D. D. Bhatta and M. I. Bhatti, *Numerical solution of KdV equation using modified Bernstein
  polynomials*, Appl. Math. Comput. **174** (2006), 1255--1268,
  doi:10.1016/j.amc.2005.05.049.
- S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Texts in Applied Mathematics, vol. 15, Springer, New York, 2008,
  doi:10.1007/978-0-387-75934-0.
* Hazrat Ali, Nilormy Gupta Trisha, Md. Shafiqul Islam, *Galerkin-Bernstein Approximations of
  the System of Time Dependent Nonlinear Parabolic PDEs*, arXiv:2307.04581 (2023) (source
  licensed under CC0 1.0).
-/

public section

open scoped Matrix

namespace PaperLib.NumericalAnalysis

section Matrices

/-- Modified Bernstein $L^2([a, b])$ mass (Gram) matrix
$C_{i k} = \int_a^b B_{i, m}(x)\,B_{k, m}(x)\,\mathrm{d}x$. -/
noncomputable def modifiedBernsteinGram (a b : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  MeasureTheory.gramMatrix a b (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.modifiedBernsteinGram`. -/
lemma modifiedBernsteinGram_def (a b : ℝ) (m : ℕ) :
    modifiedBernsteinGram a b m =
      MeasureTheory.gramMatrix a b (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) := by
  rfl

/-- Entry formula for `PaperLib.NumericalAnalysis.modifiedBernsteinGram`. -/
@[simp, grind =]
theorem modifiedBernsteinGram_apply (a b : ℝ) (m : ℕ) (i k : Fin (m + 1)) :
    modifiedBernsteinGram a b m i k =
      ∫ x in a..b, modifiedBernstein a b m i x * modifiedBernstein a b m k x :=
  modifiedBernsteinGram_def a b m ▸ MeasureTheory.gramMatrix_apply a b _ i k

/-- Vanishing of `PaperLib.NumericalAnalysis.modifiedBernsteinGram` on `[a, a]`. -/
@[simp, grind =]
theorem modifiedBernsteinGram_self (a : ℝ) (m : ℕ) : modifiedBernsteinGram a a m = 0 :=
  modifiedBernsteinGram_def a a m ▸ MeasureTheory.gramMatrix_self a _

/-- Symmetry `(modifiedBernsteinGram a b m)ᵀ = modifiedBernsteinGram a b m`. -/
@[simp, grind =]
theorem modifiedBernsteinGram_transpose (a b : ℝ) (m : ℕ) :
    (modifiedBernsteinGram a b m)ᵀ = modifiedBernsteinGram a b m :=
  modifiedBernsteinGram_def a b m ▸ MeasureTheory.gramMatrix_transpose a b _

/-- Over $\mathbb{R}$, `PaperLib.NumericalAnalysis.modifiedBernsteinGram` is Hermitian. -/
theorem modifiedBernsteinGram_isHermitian (a b : ℝ) (m : ℕ) :
    (modifiedBernsteinGram a b m).IsHermitian :=
  modifiedBernsteinGram_def a b m ▸ MeasureTheory.gramMatrix_isHermitian a b _

/-- For $a \le b$, `PaperLib.NumericalAnalysis.modifiedBernsteinGram a b m` is positive
semidefinite. -/
theorem modifiedBernsteinGram_posSemidef {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    (modifiedBernsteinGram a b m).PosSemidef := by
  rw [modifiedBernsteinGram_def]
  exact MeasureTheory.gramMatrix_posSemidef hab
    fun j ↦ continuousOn_modifiedBernstein a b m j (Set.Icc a b)

/-- Modified Bernstein $H_0^1([a, b])$ stiffness matrix
$S_{i k} = \int_a^b B'_{i, m}(x)\,B'_{k, m}(x)\,\mathrm{d}x$. -/
noncomputable def modifiedBernsteinStiffness (a b : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  MeasureTheory.gramMatrix a b (fun j : Fin (m + 1) ↦ deriv (modifiedBernstein a b m j))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness`. -/
lemma modifiedBernsteinStiffness_def (a b : ℝ) (m : ℕ) :
    modifiedBernsteinStiffness a b m =
      MeasureTheory.gramMatrix a b (fun j : Fin (m + 1) ↦ deriv (modifiedBernstein a b m j)) := by
  rfl

/-- Entry formula for `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness`. -/
@[simp, grind =]
theorem modifiedBernsteinStiffness_apply (a b : ℝ) (m : ℕ) (i k : Fin (m + 1)) :
    modifiedBernsteinStiffness a b m i k =
      ∫ x in a..b, deriv (modifiedBernstein a b m i) x * deriv (modifiedBernstein a b m k) x :=
  modifiedBernsteinStiffness_def a b m ▸ MeasureTheory.gramMatrix_apply a b _ i k

/-- Vanishing of `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness` on `[a, a]`. -/
@[simp, grind =]
theorem modifiedBernsteinStiffness_self (a : ℝ) (m : ℕ) : modifiedBernsteinStiffness a a m = 0 :=
  modifiedBernsteinStiffness_def a a m ▸ MeasureTheory.gramMatrix_self a _

/-- Symmetry `(modifiedBernsteinStiffness a b m)ᵀ = modifiedBernsteinStiffness a b m`. -/
@[simp, grind =]
theorem modifiedBernsteinStiffness_transpose (a b : ℝ) (m : ℕ) :
    (modifiedBernsteinStiffness a b m)ᵀ = modifiedBernsteinStiffness a b m :=
  modifiedBernsteinStiffness_def a b m ▸ MeasureTheory.gramMatrix_transpose a b _

/-- Over $\mathbb{R}$, `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness` is Hermitian. -/
theorem modifiedBernsteinStiffness_isHermitian (a b : ℝ) (m : ℕ) :
    (modifiedBernsteinStiffness a b m).IsHermitian :=
  modifiedBernsteinStiffness_def a b m ▸ MeasureTheory.gramMatrix_isHermitian a b _

/-- For $a \le b$, `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness a b m` is positive
semidefinite. -/
theorem modifiedBernsteinStiffness_posSemidef {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    (modifiedBernsteinStiffness a b m).PosSemidef := by
  rw [modifiedBernsteinStiffness_def]
  exact MeasureTheory.gramMatrix_posSemidef hab
    fun j ↦ continuousOn_deriv_modifiedBernstein a b m j (Set.Icc a b)

end Matrices

section PositiveDefiniteness

/-- Quadratic form identity for `PaperLib.NumericalAnalysis.modifiedBernsteinGram` when
$a \le b$. -/
theorem dotProduct_modifiedBernsteinGram_mulVec_self {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (v : Fin (m + 1) → ℝ) :
    dotProduct v (modifiedBernsteinGram a b m *ᵥ v) =
      ∫ x in a..b, (∑ j : Fin (m + 1), v j * modifiedBernstein a b m j x) ^ 2 := by
  rw [modifiedBernsteinGram_def, MeasureTheory.dotProduct_gramMatrix_mulVec_self hab
    (fun j ↦ continuousOn_modifiedBernstein a b m j (Set.Icc a b)) v]
  simp_rw [MeasureTheory.l2Approx_def]

/-- Quadratic form identity for `PaperLib.NumericalAnalysis.modifiedBernsteinStiffness` when
$a \le b$. -/
theorem dotProduct_modifiedBernsteinStiffness_mulVec_self {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (v : Fin (m + 1) → ℝ) :
    dotProduct v (modifiedBernsteinStiffness a b m *ᵥ v) =
      ∫ x in a..b, (∑ j : Fin (m + 1), v j * deriv (modifiedBernstein a b m j) x) ^ 2 := by
  rw [modifiedBernsteinStiffness_def, MeasureTheory.dotProduct_gramMatrix_mulVec_self hab
    (fun j ↦ continuousOn_deriv_modifiedBernstein a b m j (Set.Icc a b)) v]
  simp_rw [MeasureTheory.l2Approx_def]

/-- Positive definiteness of `modifiedBernsteinGram a b m` when $a < b$. -/
theorem posDef_modifiedBernsteinGram {a b : ℝ} (hab : a < b) (m : ℕ) :
    (modifiedBernsteinGram a b m).PosDef := by
  rw [modifiedBernsteinGram_def]
  exact (MeasureTheory.posDef_gramMatrix_iff_linearIndependent hab
    fun j ↦ continuousOn_modifiedBernstein a b m j (Set.Icc a b)).mpr
    (linearIndependent_modifiedBernstein_Icc hab m)

/-- Positive definiteness of `modifiedBernsteinStiffness a b m` when $a < b$. -/
theorem posDef_modifiedBernsteinStiffness {a b : ℝ} (hab : a < b) (m : ℕ) :
    (modifiedBernsteinStiffness a b m).PosDef := by
  rw [modifiedBernsteinStiffness_def]
  exact (MeasureTheory.posDef_gramMatrix_iff_linearIndependent hab
    fun j ↦ continuousOn_deriv_modifiedBernstein a b m j (Set.Icc a b)).mpr
    (linearIndependent_deriv_modifiedBernstein_Icc hab m)

/-- Invertibility (`IsUnit`) of `modifiedBernsteinGram a b m` when $a < b$. -/
theorem isUnit_modifiedBernsteinGram {a b : ℝ} (hab : a < b) (m : ℕ) :
    IsUnit (modifiedBernsteinGram a b m) := (posDef_modifiedBernsteinGram hab m).isUnit

/-- Invertibility (`IsUnit`) of `modifiedBernsteinStiffness a b m` when $a < b$. -/
theorem isUnit_modifiedBernsteinStiffness {a b : ℝ} (hab : a < b) (m : ℕ) :
    IsUnit (modifiedBernsteinStiffness a b m) := (posDef_modifiedBernsteinStiffness hab m).isUnit

private lemma sq_integral_le_sub_mul_integral_sq {c d : ℝ} (hcd : c ≤ d) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ s in c..d, f s) ^ 2 ≤ (d - c) * ∫ s in c..d, f s ^ 2 := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  · have hlen : 0 < d - c := sub_pos.mpr hlt
    let t : ℝ := (∫ s in c..d, f s) / (d - c)
    have hnonneg : 0 ≤ ∫ s in c..d, (f s - t) ^ 2 :=
      intervalIntegral.integral_nonneg hcd fun _ _ ↦ sq_nonneg _
    have h1 : IntervalIntegrable (fun s ↦ f s ^ 2) MeasureTheory.volume c d :=
      (hf.pow 2).intervalIntegrable c d
    have h2 : IntervalIntegrable (fun s ↦ (-2 * t) * f s) MeasureTheory.volume c d :=
      (continuous_const.mul hf).intervalIntegrable c d
    have h3 : IntervalIntegrable (fun _ : ℝ ↦ t ^ 2) MeasureTheory.volume c d :=
      continuous_const.intervalIntegrable (μ := MeasureTheory.volume) c d
    have hexpand : (fun s ↦ (f s - t) ^ 2) = fun s ↦ f s ^ 2 + ((-2 * t) * f s + t ^ 2) := by
      ext s; ring
    rw [hexpand, intervalIntegral.integral_add h1 (h2.add h3),
      intervalIntegral.integral_add h2 h3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hcalc : (∫ s in c..d, f s ^ 2) + ((-2 * t) * (∫ s in c..d, f s) + (d - c) * t ^ 2) =
        (∫ s in c..d, f s ^ 2) - (∫ s in c..d, f s) ^ 2 / (d - c) := by
      dsimp [t]; field_simp [hlen.ne']; ring
    rw [hcalc] at hnonneg
    exact (div_le_iff₀ hlen).mp (sub_nonneg.mp hnonneg) |>.trans_eq (mul_comm _ _)

private lemma integral_sq_le_of_sub_interval {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t in c..d, f t ^ 2 ≤ ∫ t in a..b, f t ^ 2 := by
  have h1 := (hf.pow 2).intervalIntegrable (μ := MeasureTheory.volume) a c
  have h2 := (hf.pow 2).intervalIntegrable (μ := MeasureTheory.volume) c d
  have h3 := (hf.pow 2).intervalIntegrable (μ := MeasureTheory.volume) d b
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  dsimp only [Pi.pow_apply] at hadd1 hadd2
  have hn1 : 0 ≤ ∫ t in a..c, f t ^ 2 := intervalIntegral.integral_nonneg hac fun _ _ ↦ sq_nonneg _
  have hn3 : 0 ≤ ∫ t in d..b, f t ^ 2 := intervalIntegral.integral_nonneg hdb fun _ _ ↦ sq_nonneg _
  linarith

/-- Discrete Poincaré inequality: for $a \le b$ and every $v \in \mathbb{R}^{m + 1}$,
$v^{\mathsf{T}} C v \le \frac{(b - a)^2}{4}\, v^{\mathsf{T}} S v$. -/
theorem dotProduct_modifiedBernsteinGram_mulVec_le_stiffness {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (v : Fin (m + 1) → ℝ) :
    dotProduct v (modifiedBernsteinGram a b m *ᵥ v) ≤
      ((b - a) ^ 2 / 4) * dotProduct v (modifiedBernsteinStiffness a b m *ᵥ v) := by
  rw [dotProduct_modifiedBernsteinGram_mulVec_self hab m v,
    dotProduct_modifiedBernsteinStiffness_mulVec_self hab m v]
  let u : ℝ → ℝ := fun x ↦ ∑ j : Fin (m + 1), v j * modifiedBernstein a b m j x
  let u' : ℝ → ℝ := fun x ↦ ∑ j : Fin (m + 1), v j * deriv (modifiedBernstein a b m j) x
  let E : ℝ := ∫ t in a..b, u' t ^ 2
  have hu_cont : Continuous u := continuous_finsetSum Finset.univ fun (j : Fin (m + 1)) _ ↦
    continuous_const.mul (continuous_modifiedBernstein a b m j)
  have hu'_cont : Continuous u' := continuous_finsetSum Finset.univ fun (j : Fin (m + 1)) _ ↦
    continuous_const.mul (continuous_deriv_modifiedBernstein a b m j)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    simpa [u, u'] using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (m + 1))))
      fun j _ ↦ ((deriv_modifiedBernstein_eq_eval_derivative a b m j x).symm ▸
        hasDerivAt_modifiedBernstein a b m j x).const_mul (v j)
  have hleft : ∀ x ∈ Set.Icc a b, u x ^ 2 ≤ (x - a) * E := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
      (fun t _ ↦ hu_deriv t) (hu'_cont.intervalIntegrable a x)
    rw [show u a = 0 by simp [u], sub_zero] at hftc
    have hcs := sq_integral_le_sub_mul_integral_sq hx.1 hu'_cont
    rw [hftc] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (integral_sq_le_of_sub_interval le_rfl hx.2 hu'_cont) (sub_nonneg.mpr hx.1))
  have hright : ∀ x ∈ Set.Icc a b, u x ^ 2 ≤ (b - x) * E := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := b)
      (fun t _ ↦ hu_deriv t) (hu'_cont.intervalIntegrable x b)
    rw [show u b = 0 by simp [u], zero_sub] at hftc
    have hcs := sq_integral_le_sub_mul_integral_sq hx.2 hu'_cont
    rw [hftc, neg_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (integral_sq_le_of_sub_interval hx.1 le_rfl hu'_cont) (sub_nonneg.mpr hx.2))
  let mid : ℝ := (a + b) / 2
  have hmid1 : a ≤ mid := by dsimp [mid]; linarith
  have hmid2 : mid ≤ b := by dsimp [mid]; linarith
  have hI1 : ∫ x in a..mid, u x ^ 2 ≤ ((b - a) ^ 2 / 8) * E := by
    have hle := intervalIntegral.integral_mono_on hmid1 ((hu_cont.pow 2).intervalIntegrable a mid)
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable
        (μ := MeasureTheory.volume) a mid) fun x hx ↦ hleft x ⟨hx.1, hx.2.trans hmid2⟩
    refine hle.trans_eq ?_
    dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun y ↦ y) a, sub_self,
      show ∫ y in (0 : ℝ)..(mid - a), y = (mid - a) ^ 2 / 2 from by simp]
    dsimp [mid]; ring
  have hI2 : ∫ x in mid..b, u x ^ 2 ≤ ((b - a) ^ 2 / 8) * E := by
    have hle := intervalIntegral.integral_mono_on hmid2 ((hu_cont.pow 2).intervalIntegrable mid b)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
        (μ := MeasureTheory.volume) mid b) fun x hx ↦ hright x ⟨hmid1.trans hx.1, hx.2⟩
    refine hle.trans_eq ?_
    dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun y ↦ y) b, sub_self,
      show ∫ y in (0 : ℝ)..(b - mid), y = (b - mid) ^ 2 / 2 from by simp]
    dsimp [mid]; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hu_cont.pow 2).intervalIntegrable (μ := MeasureTheory.volume) a mid)
    ((hu_cont.pow 2).intervalIntegrable (μ := MeasureTheory.volume) mid b)
  dsimp only [Pi.pow_apply] at hsplit
  change ∫ x in a..b, u x ^ 2 ≤ ((b - a) ^ 2 / 4) * E
  linarith

/-- Positive definiteness of $\alpha S + \beta C$ when $a < b$, $\alpha > 0$, and $\beta \ge 0$. -/
theorem posDef_smul_stiffness_add_smul_gram {a b : ℝ} (hab : a < b) (m : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) :
    (α • modifiedBernsteinStiffness a b m + β • modifiedBernsteinGram a b m).PosDef :=
  ((posDef_modifiedBernsteinStiffness hab m).smul hα).add_posSemidef
    ((modifiedBernsteinGram_posSemidef hab.le m).smul hβ)

/-- Positive definiteness of $\alpha S + \beta C$ when $a < b$, $\alpha \ge 0$, and $\beta > 0$. -/
theorem posDef_smul_stiffness_add_smul_gram_of_nonneg_pos {a b : ℝ} (hab : a < b) (m : ℕ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    (α • modifiedBernsteinStiffness a b m + β • modifiedBernsteinGram a b m).PosDef :=
  Matrix.PosDef.posSemidef_add
    ((modifiedBernsteinStiffness_posSemidef hab.le m).smul hα)
    ((posDef_modifiedBernsteinGram hab m).smul hβ)

/-- Sharp positive definiteness of $\alpha S + \beta C$ via the discrete Poincaré inequality
when $a < b$, $\alpha > 0$, and $\beta > -4\alpha / (b - a)^2$. -/
theorem posDef_smul_stiffness_add_smul_gram_of_gt {a b : ℝ} (hab : a < b) (m : ℕ)
    {α β : ℝ} (hα : 0 < α) (hβ : -(4 * α / (b - a) ^ 2) < β) :
    (α • modifiedBernsteinStiffness a b m + β • modifiedBernsteinGram a b m).PosDef := by
  by_cases hβ0 : 0 ≤ β
  · exact posDef_smul_stiffness_add_smul_gram hab m hα hβ0
  · have hβneg : β < 0 := lt_of_not_ge hβ0
    have hba2 : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
    have hcoeff : 0 < α + β * ((b - a) ^ 2 / 4) := by
      have h := mul_lt_mul_of_pos_right hβ hba2
      rw [neg_mul, div_mul_cancel₀ _ hba2.ne'] at h; linarith
    have hherm :
        (α • modifiedBernsteinStiffness a b m + β • modifiedBernsteinGram a b m).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        modifiedBernsteinStiffness_transpose, modifiedBernsteinGram_transpose]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hS : 0 < dotProduct x (modifiedBernsteinStiffness a b m *ᵥ x) := by
      simpa [star_trivial] using (posDef_modifiedBernsteinStiffness hab m).dotProduct_mulVec_pos hx
    have hβC := mul_le_mul_of_nonpos_left
      (dotProduct_modifiedBernsteinGram_mulVec_le_stiffness hab.le m x) hβneg.le
    have hpos : 0 < (α + β * ((b - a) ^ 2 / 4)) *
        dotProduct x (modifiedBernsteinStiffness a b m *ᵥ x) := mul_pos hcoeff hS
    linarith

/-- Invertibility (`IsUnit`) of $\alpha S + \beta C$ when $a < b$, $\alpha > 0$, and
$\beta \ge 0$. -/
theorem isUnit_smul_stiffness_add_smul_gram {a b : ℝ} (hab : a < b) (m : ℕ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) :
    IsUnit (α • modifiedBernsteinStiffness a b m + β • modifiedBernsteinGram a b m) :=
  (posDef_smul_stiffness_add_smul_gram hab m hα hβ).isUnit

/-- Invertibility (`IsUnit`) of $\alpha S + \beta C$ when $a < b$, $\alpha \ge 0$, and
$\beta > 0$. -/
theorem isUnit_smul_stiffness_add_smul_gram_of_nonneg_pos {a b : ℝ} (hab : a < b) (m : ℕ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    IsUnit (α • modifiedBernsteinStiffness a b m + β • modifiedBernsteinGram a b m) :=
  (posDef_smul_stiffness_add_smul_gram_of_nonneg_pos hab m hα hβ).isUnit

end PositiveDefiniteness

section IntegrationByParts

/-- General second-order integration by parts on $[a, b]$ ($a \le b$):
$\int_a^b (-u''(x))\,v(x)\,\mathrm{d}x = \int_a^b u'(x)\,v'(x)\,\mathrm{d}x -
(u'(b)\,v(b) - u'(a)\,v(a))$. -/
theorem integral_neg_deriv_deriv_mul_eq_sub_boundary {a b : ℝ} (hab : a ≤ b)
    {u' u'' v v' : ℝ → ℝ}
    (hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' (u'' x) x)
    (hu'' : ContinuousOn u'' (Set.Icc a b))
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc a b)) :
    ∫ x in a..b, (-u'' x) * v x =
      (∫ x in a..b, u' x * v' x) - (u' b * v b - u' a * v a) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (by simpa [Set.uIcc_of_le hab] using hu') (by simpa [Set.uIcc_of_le hab] using hv)
    (hu''.intervalIntegrable_of_Icc hab) (hv'.intervalIntegrable_of_Icc hab)
  have hneg : (∫ x in a..b, (-u'' x) * v x) = -∫ x in a..b, u'' x * v x := by
    simp_rw [neg_mul, intervalIntegral.integral_neg]
  linarith

/-- Homogeneous boundary integration by parts against `modifiedBernstein a b m i` on $[a, b]$
($a \le b$): the boundary flux vanishes identically. -/
theorem integral_neg_deriv_deriv_mul_modifiedBernstein {a b : ℝ} (hab : a ≤ b)
    (m : ℕ) (i : Fin (m + 1)) {u' u'' : ℝ → ℝ}
    (hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' (u'' x) x)
    (hu'' : ContinuousOn u'' (Set.Icc a b)) :
    ∫ x in a..b, (-u'' x) * modifiedBernstein a b m i x =
      ∫ x in a..b, u' x * deriv (modifiedBernstein a b m i) x := by
  have hv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (modifiedBernstein a b m i) (deriv (modifiedBernstein a b m i) x) x :=
    fun x _ ↦ (deriv_modifiedBernstein_eq_eval_derivative a b m i x).symm ▸
      hasDerivAt_modifiedBernstein a b m i x
  simpa [modifiedBernstein_left, modifiedBernstein_right] using
    integral_neg_deriv_deriv_mul_eq_sub_boundary hab hu' hu'' hv
      (continuousOn_deriv_modifiedBernstein a b m i (Set.Icc a b))

/-- Galerkin stiffness reduction for a boundary-shifted modified Bernstein expansion
$u(x) = \theta_0 + \sum_{j = 0}^m c_j B_{j, m}(x)$ on $[a, b]$ ($a \le b$): testing $-u''$
against $B_{i, m}$ yields $(S c)_i$, independently of $\theta_0$. -/
theorem integral_neg_deriv_deriv_shift_sum_modifiedBernstein {a b : ℝ} (hab : a ≤ b)
    (m : ℕ) (θ₀ : ℝ) (c : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    ∫ x in a..b,
        (-deriv (deriv fun y ↦ θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j y) x) *
          modifiedBernstein a b m i x =
      (modifiedBernsteinStiffness a b m *ᵥ c) i := by
  let u : ℝ → ℝ := fun y ↦ θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j y
  let u' : ℝ → ℝ := fun y ↦ ∑ j : Fin (m + 1), c j * deriv (modifiedBernstein a b m j) y
  let u'' : ℝ → ℝ := fun y ↦
    ∑ j : Fin (m + 1), c j * (modifiedBernsteinPoly a b m j).derivative.derivative.eval y
  have hu_deriv : ∀ y : ℝ, HasDerivAt u (u' y) y := fun y ↦ by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (m + 1))))
      fun j _ ↦ ((deriv_modifiedBernstein_eq_eval_derivative a b m j y).symm ▸
        hasDerivAt_modifiedBernstein a b m j y).const_mul (c j)
    simpa [u, u'] using hsum.const_add θ₀
  have hderiv_eq : deriv u = u' := funext fun y ↦ (hu_deriv y).deriv
  have hu'_deriv_all : ∀ y : ℝ, HasDerivAt (deriv u) (u'' y) y := fun y ↦ by
    rw [hderiv_eq]
    simpa [u', u''] using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (m + 1))))
      fun j _ ↦ (hasDerivAt_deriv_modifiedBernstein a b m j y).const_mul (c j)
  have hu''_cont : ContinuousOn u'' (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun (j : Fin (m + 1)) _ ↦
      continuousOn_const.mul (modifiedBernsteinPoly a b m j).derivative.derivative.continuousOn
  have hibp := integral_neg_deriv_deriv_mul_modifiedBernstein hab m i
    (fun y _ ↦ hu'_deriv_all y) hu''_cont
  rw [show ∫ x in a..b, (-deriv (deriv u) x) * modifiedBernstein a b m i x =
      ∫ x in a..b, (-u'' x) * modifiedBernstein a b m i x from
    intervalIntegral.integral_congr fun x _ ↦ by rw [(hu'_deriv_all x).deriv], hibp, hderiv_eq]
  have hint : ∀ j : Fin (m + 1), IntervalIntegrable
      (fun x ↦ c j * (deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x))
      MeasureTheory.volume a b := fun j ↦
    (continuous_const.mul ((continuous_deriv_modifiedBernstein a b m j).mul
      (continuous_deriv_modifiedBernstein a b m i))).intervalIntegrable a b
  rw [show (fun x ↦ u' x * deriv (modifiedBernstein a b m i) x) = fun x ↦ ∑ j : Fin (m + 1),
        c j * (deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) from by
      ext x; simp only [u', Finset.sum_mul, mul_assoc],
    intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  simp only [Matrix.mulVec, dotProduct, modifiedBernsteinStiffness_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_comm (c j)]
  simp_rw [mul_comm (deriv (modifiedBernstein a b m j) _)]

end IntegrationByParts

section GalerkinProjection

/-- Boundary-shifted $L^2([a, b])$ Galerkin projection right-hand side vector
$b_i = \int_a^b g(x)\,B_{i, m}(x)\,\mathrm{d}x - \int_a^b \theta_0\,B_{i, m}(x)\,\mathrm{d}x$. -/
noncomputable def modifiedBernsteinInitRHS (a b : ℝ) (m : ℕ) (θ₀ : ℝ) (g : ℝ → ℝ)
    (i : Fin (m + 1)) : ℝ :=
  (∫ x in a..b, g x * modifiedBernstein a b m i x) -
    ∫ x in a..b, θ₀ * modifiedBernstein a b m i x

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.modifiedBernsteinInitRHS`. -/
lemma modifiedBernsteinInitRHS_def (a b : ℝ) (m : ℕ) (θ₀ : ℝ) (g : ℝ → ℝ) :
    modifiedBernsteinInitRHS a b m θ₀ g = fun i : Fin (m + 1) ↦
      (∫ x in a..b, g x * modifiedBernstein a b m i x) -
        ∫ x in a..b, θ₀ * modifiedBernstein a b m i x := by
  rfl

/-- Entry formula for `PaperLib.NumericalAnalysis.modifiedBernsteinInitRHS`. -/
@[simp, grind =]
theorem modifiedBernsteinInitRHS_apply (a b : ℝ) (m : ℕ) (θ₀ : ℝ) (g : ℝ → ℝ)
    (i : Fin (m + 1)) :
    modifiedBernsteinInitRHS a b m θ₀ g i =
      (∫ x in a..b, g x * modifiedBernstein a b m i x) -
        ∫ x in a..b, θ₀ * modifiedBernstein a b m i x := by
  rfl

/-- Vanishing of `PaperLib.NumericalAnalysis.modifiedBernsteinInitRHS` on `[a, a]`. -/
@[simp, grind =]
theorem modifiedBernsteinInitRHS_self (a : ℝ) (m : ℕ) (θ₀ : ℝ) (g : ℝ → ℝ) :
    modifiedBernsteinInitRHS a a m θ₀ g = 0 := by ext i; simp [modifiedBernsteinInitRHS_apply]

/-- Identification of `modifiedBernsteinInitRHS a b m θ₀ g i` with the $L^2$ moment vector of
$x \mapsto g(x) - \theta_0$ against `modifiedBernstein a b m` when $a \le b$ and $g$ is continuous
on $[a, b]$. -/
theorem modifiedBernsteinInitRHS_eq_momentVec {a b : ℝ} (hab : a ≤ b) (m : ℕ) (θ₀ : ℝ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) (i : Fin (m + 1)) :
    modifiedBernsteinInitRHS a b m θ₀ g i =
      MeasureTheory.momentVec a b (fun x ↦ g x - θ₀)
        (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) i := by
  have hg_int : IntervalIntegrable (fun x ↦ g x * modifiedBernstein a b m i x)
      MeasureTheory.volume a b :=
    (hg.mul (continuousOn_modifiedBernstein a b m i (Set.Icc a b))).intervalIntegrable_of_Icc hab
  have hc_int : IntervalIntegrable (fun x ↦ θ₀ * modifiedBernstein a b m i x)
      MeasureTheory.volume a b :=
    (continuousOn_const.mul
      (continuousOn_modifiedBernstein a b m i (Set.Icc a b))).intervalIntegrable_of_Icc hab
  rw [modifiedBernsteinInitRHS_apply, MeasureTheory.momentVec_apply,
    ← intervalIntegral.integral_sub hg_int hc_int]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma mulVec_modifiedBernsteinGram_apply (a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    (modifiedBernsteinGram a b m *ᵥ c) i =
      ∫ x in a..b, (∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x) *
        modifiedBernstein a b m i x := by
  have hint : ∀ j : Fin (m + 1), IntervalIntegrable
      (fun x ↦ (c j * modifiedBernstein a b m j x) * modifiedBernstein a b m i x)
      MeasureTheory.volume a b := fun j ↦
    ((continuous_const.mul (continuous_modifiedBernstein a b m j)).mul
      (continuous_modifiedBernstein a b m i)).intervalIntegrable a b
  have heq : (fun x ↦ (∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x) *
        modifiedBernstein a b m i x) =
      fun x ↦ ∑ j : Fin (m + 1),
        (c j * modifiedBernstein a b m j x) * modifiedBernstein a b m i x := by
    ext x; rw [Finset.sum_mul]
  rw [heq, intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  simp only [Matrix.mulVec, dotProduct, modifiedBernsteinGram_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [mul_comm (c j)]; simp_rw [mul_comm (modifiedBernstein a b m i _)]

/-- Equivalence between the shifted Galerkin normal equation
`modifiedBernsteinGram a b m *ᵥ c = modifiedBernsteinInitRHS a b m θ₀ g` and the Galerkin
orthogonality integral identity against all modified Bernstein test functions. -/
theorem modifiedBernstein_galerkinProj_iff_integral (a b : ℝ) (m : ℕ) (θ₀ : ℝ) (g : ℝ → ℝ)
    (c : Fin (m + 1) → ℝ) :
    modifiedBernsteinGram a b m *ᵥ c = modifiedBernsteinInitRHS a b m θ₀ g ↔
      ∀ i : Fin (m + 1),
        ∫ x in a..b, (θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x) *
            modifiedBernstein a b m i x =
          ∫ x in a..b, g x * modifiedBernstein a b m i x := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hint1 : IntervalIntegrable (fun x ↦ θ₀ * modifiedBernstein a b m i x)
      MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_modifiedBernstein a b m i)).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ (∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x) *
        modifiedBernstein a b m i x) MeasureTheory.volume a b :=
    ((continuous_finsetSum Finset.univ fun (j : Fin (m + 1)) _ ↦
        continuous_const.mul (continuous_modifiedBernstein a b m j)).mul
      (continuous_modifiedBernstein a b m i)).intervalIntegrable a b
  have hadd : (∫ x in a..b, θ₀ * modifiedBernstein a b m i x) +
        (∫ x in a..b, (∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x) *
          modifiedBernstein a b m i x) =
      ∫ x in a..b, (θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x) *
        modifiedBernstein a b m i x := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [mulVec_modifiedBernsteinGram_apply, modifiedBernsteinInitRHS_apply, eq_sub_iff_add_eq', hadd]

/-- Unique existence of the $L^2([a, b])$ Galerkin projection coefficient vector with Dirichlet
boundary shift $\theta_0$ for $a < b$ and continuous $g$ on $[a, b]$. -/
theorem existsUnique_modifiedBernstein_galerkinProj {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) (θ₀ : ℝ) (m : ℕ) :
    ∃! c : Fin (m + 1) → ℝ,
      modifiedBernsteinGram a b m *ᵥ c = modifiedBernsteinInitRHS a b m θ₀ g ∧
        MeasureTheory.IsL2LeastSquaresCoeff a b (fun x ↦ g x - θ₀)
          (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) c := by
  let φ : Fin (m + 1) → ℝ → ℝ := fun j ↦ modifiedBernstein a b m j
  have hf : ContinuousOn (fun x ↦ g x - θ₀) (Set.Icc a b) := hg.sub continuousOn_const
  have hφ : ∀ j : Fin (m + 1), ContinuousOn (φ j) (Set.Icc a b) :=
    fun j ↦ continuousOn_modifiedBernstein a b m j (Set.Icc a b)
  have hnormal : ∀ c : Fin (m + 1) → ℝ,
      MeasureTheory.IsL2LeastSquaresCoeff a b (fun x ↦ g x - θ₀) φ c ↔
        modifiedBernsteinGram a b m *ᵥ c = modifiedBernsteinInitRHS a b m θ₀ g := fun c ↦ by
    rw [MeasureTheory.isL2LeastSquaresCoeff_iff_normalEq hab.le hf hφ c,
      ← modifiedBernsteinGram_def,
      show MeasureTheory.momentVec a b (fun x ↦ g x - θ₀) φ =
          modifiedBernsteinInitRHS a b m θ₀ g from
        (funext (modifiedBernsteinInitRHS_eq_momentVec hab.le m θ₀ hg)).symm]
  obtain ⟨c, hc, huniq⟩ := MeasureTheory.existsUnique_isL2LeastSquaresCoeff hab hf hφ
    (linearIndependent_modifiedBernstein_Icc hab m)
  exact ⟨c, ⟨(hnormal c).mp hc, hc⟩, fun c' hc' ↦ huniq c' hc'.2⟩

/-- Pythagorean $L^2([a, b])$ error identity at the shifted Galerkin projection solution. -/
theorem l2ApproxError_modifiedBernstein_eq_add {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (θ₀ : ℝ) (m : ℕ) {c : Fin (m + 1) → ℝ}
    (hc : modifiedBernsteinGram a b m *ᵥ c = modifiedBernsteinInitRHS a b m θ₀ g)
    (d : Fin (m + 1) → ℝ) :
    MeasureTheory.l2ApproxError a b (fun x ↦ g x - θ₀)
        (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) d =
      MeasureTheory.l2ApproxError a b (fun x ↦ g x - θ₀)
        (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) c +
        dotProduct (d - c) (modifiedBernsteinGram a b m *ᵥ (d - c)) := by
  let φ : Fin (m + 1) → ℝ → ℝ := fun j ↦ modifiedBernstein a b m j
  have hf : ContinuousOn (fun x ↦ g x - θ₀) (Set.Icc a b) := hg.sub continuousOn_const
  have hφ : ∀ j : Fin (m + 1), ContinuousOn (φ j) (Set.Icc a b) :=
    fun j ↦ continuousOn_modifiedBernstein a b m j (Set.Icc a b)
  have hnorm : MeasureTheory.gramMatrix a b φ *ᵥ c =
      MeasureTheory.momentVec a b (fun x ↦ g x - θ₀) φ := by
    rw [← modifiedBernsteinGram_def, hc]
    exact funext (modifiedBernsteinInitRHS_eq_momentVec hab m θ₀ hg)
  rw [MeasureTheory.l2ApproxError_eq_add_of_mulVec_eq hab hf hφ hnorm d]
  congr 1
  rw [dotProduct_modifiedBernsteinGram_mulVec_self hab m (d - c)]
  simp_rw [MeasureTheory.l2Approx_def]; dsimp only [φ]

/-- Galerkin orthogonality against every homogeneous Dirichlet polynomial $p$ in the span of
`modifiedBernsteinPoly a b m j` ($0 \le j \le m$). -/
theorem integral_sub_modifiedBernstein_mul_eq_zero_of_mem_span {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) (θ₀ : ℝ) (m : ℕ) {c : Fin (m + 1) → ℝ}
    (hc : modifiedBernsteinGram a b m *ᵥ c = modifiedBernsteinInitRHS a b m θ₀ g)
    {p : Polynomial ℝ}
    (hp : p ∈ Submodule.span ℝ (Set.range (fun j : Fin (m + 1) ↦ modifiedBernsteinPoly a b m j))) :
    ∫ x in a..b,
        (g x - (θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x)) * p.eval x = 0 := by
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  have hp_eval : ∀ x : ℝ, p.eval x = ∑ i : Fin (m + 1), d i * modifiedBernstein a b m i x :=
    fun x ↦ by
      rw [← hd, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Polynomial.eval_smul, smul_eq_mul, modifiedBernstein_def]
  have hgal := (modifiedBernstein_galerkinProj_iff_integral a b m θ₀ g c).mp hc
  let u : ℝ → ℝ := fun x ↦ θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x
  let r : ℝ → ℝ := fun x ↦ g x - u x
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    continuousOn_const.add (continuousOn_finsetSum (f := fun (j : Fin (m + 1)) x ↦
      c j * modifiedBernstein a b m j x) Finset.univ
      fun j _ ↦ continuousOn_const.mul (continuousOn_modifiedBernstein a b m j (Set.Icc a b)))
  have hint : ∀ i : Fin (m + 1),
      IntervalIntegrable (fun x ↦ d i * (r x * modifiedBernstein a b m i x))
        MeasureTheory.volume a b := fun i ↦
    (continuousOn_const.mul ((hg.sub hu_cont).mul
      (continuousOn_modifiedBernstein a b m i (Set.Icc a b)))).intervalIntegrable_of_Icc hab
  change ∫ x in a..b, r x * p.eval x = 0
  rw [show (fun x ↦ r x * p.eval x) =
      fun x ↦ ∑ i : Fin (m + 1), d i * (r x * modifiedBernstein a b m i x) from by
        ext x; rw [hp_eval x, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hg_int : IntervalIntegrable (fun x ↦ g x * modifiedBernstein a b m i x)
      MeasureTheory.volume a b :=
    (hg.mul (continuousOn_modifiedBernstein a b m i (Set.Icc a b))).intervalIntegrable_of_Icc hab
  have hu_int : IntervalIntegrable (fun x ↦ u x * modifiedBernstein a b m i x)
      MeasureTheory.volume a b :=
    (hu_cont.mul
      (continuousOn_modifiedBernstein a b m i (Set.Icc a b))).intervalIntegrable_of_Icc hab
  rw [show (fun x ↦ r x * modifiedBernstein a b m i x) =
      fun x ↦ g x * modifiedBernstein a b m i x - u x * modifiedBernstein a b m i x from by
        ext x; simp only [r]; ring,
    intervalIntegral.integral_sub hg_int hu_int, hgal i, sub_self, mul_zero]

/-- Best $L^2([a, b])$ polynomial approximation over the affine boundary-shifted space
$\{q \in \mathbb{R}[X] : \deg q \le m + 2,\, q(a) = q(b) = \theta_0\}$. -/
theorem integral_sq_modifiedBernstein_galerkinProj_le_of_natDegree_le {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) (θ₀ : ℝ) (m : ℕ) {c : Fin (m + 1) → ℝ}
    (hc : modifiedBernsteinGram a b m *ᵥ c = modifiedBernsteinInitRHS a b m θ₀ g)
    {q : Polynomial ℝ} (hq_deg : q.natDegree ≤ m + 2) (hqa : q.eval a = θ₀)
    (hqb : q.eval b = θ₀) :
    ∫ x in a..b, (g x - (θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x)) ^ 2 ≤
      ∫ x in a..b, (g x - q.eval x) ^ 2 := by
  let p : Polynomial ℝ := q - Polynomial.C θ₀
  have hp_deg : p.natDegree ≤ m + 2 :=
    (Polynomial.natDegree_sub_le q (Polynomial.C θ₀)).trans
      (max_le hq_deg (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((mem_span_modifiedBernsteinPoly_iff hab.ne m p).mpr
      ⟨hp_deg, by simp [p, hqa], by simp [p, hqb]⟩)
  have hq_eval : ∀ x : ℝ,
      q.eval x = θ₀ + ∑ j : Fin (m + 1), d j * modifiedBernstein a b m j x := fun x ↦ by
    rw [show q = Polynomial.C θ₀ + p by simp [p], ← hd, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.eval_smul, smul_eq_mul, modifiedBernstein_def]
  have hpyth := l2ApproxError_modifiedBernstein_eq_add hab.le hg θ₀ m hc d
  have hnonneg : 0 ≤ dotProduct (d - c) (modifiedBernsteinGram a b m *ᵥ (d - c)) := by
    simpa [star_trivial] using
      (modifiedBernsteinGram_posSemidef hab.le m).dotProduct_mulVec_nonneg (d - c)
  have hle : MeasureTheory.l2ApproxError a b (fun x ↦ g x - θ₀)
        (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) c ≤
      MeasureTheory.l2ApproxError a b (fun x ↦ g x - θ₀)
        (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) d := by linarith
  simp only [MeasureTheory.l2ApproxError_def, MeasureTheory.l2Approx_def] at hle
  have hc_pt : ∀ x : ℝ, g x - θ₀ - ∑ i : Fin (m + 1), c i * modifiedBernstein a b m i x =
      g x - (θ₀ + ∑ j : Fin (m + 1), c j * modifiedBernstein a b m j x) := fun _ ↦ by ring
  have hd_pt : ∀ x : ℝ, g x - θ₀ - ∑ i : Fin (m + 1), d i * modifiedBernstein a b m i x =
      g x - q.eval x := fun x ↦ by rw [hq_eval x]; ring
  simp_rw [hc_pt, hd_pt] at hle; exact hle

end GalerkinProjection

section Witnesses

private lemma integral_unit_poly4 (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    ∫ x in (0 : ℝ)..1, (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) =
      c₄ / 5 + c₃ / 4 + c₂ / 3 + c₁ / 2 + c₀ := by
  have hint (k : ℕ) (r : ℝ) :
      IntervalIntegrable (fun x : ℝ ↦ r * x ^ k) MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (continuousOn_pow k)).intervalIntegrable_of_Icc zero_le_one
  have heq : (fun x : ℝ ↦ c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) =
      fun x ↦ c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x ^ 1 + c₀ := by simp only [pow_one]
  rw [heq, intervalIntegral.integral_add ((((hint 4 c₄).add (hint 3 c₃)).add (hint 2 c₂)).add
      (hint 1 c₁)) (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1),
    intervalIntegral.integral_add (((hint 4 c₄).add (hint 3 c₃)).add (hint 2 c₂)) (hint 1 c₁),
    intervalIntegral.integral_add ((hint 4 c₄).add (hint 3 c₃)) (hint 2 c₂),
    intervalIntegral.integral_add (hint 4 c₄) (hint 3 c₃), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow, integral_pow,
    intervalIntegral.integral_const]
  norm_num; ring

/-- Unit-interval $m = 0$ mass matrix witness: `modifiedBernsteinGram 0 1 0 0 0 = 1 / 30`. -/
theorem modifiedBernsteinGram_unit_zero_zero : modifiedBernsteinGram 0 1 0 0 0 = 1 / 30 := by
  rw [modifiedBernsteinGram_apply]
  have heq : (fun x : ℝ ↦ modifiedBernstein 0 1 0 ((0 : Fin 1) : ℕ) x *
        modifiedBernstein 0 1 0 ((0 : Fin 1) : ℕ) x) =
      fun x ↦ 1 * x ^ 4 + (-2) * x ^ 3 + 1 * x ^ 2 + 0 * x + 0 := by
    ext x; simp only [Fin.val_zero, modifiedBernstein_zero_zero_unit]; ring
  rw [heq, integral_unit_poly4]; norm_num

/-- Unit-interval $m = 0$ stiffness matrix witness:
`modifiedBernsteinStiffness 0 1 0 0 0 = 1 / 3`. -/
theorem modifiedBernsteinStiffness_unit_zero_zero :
    modifiedBernsteinStiffness 0 1 0 0 0 = 1 / 3 := by
  rw [modifiedBernsteinStiffness_apply]
  have hderiv : ∀ x : ℝ, deriv (modifiedBernstein 0 1 0 ((0 : Fin 1) : ℕ)) x = 1 - 2 * x := by
    intro x
    have hfn : modifiedBernstein 0 1 0 ((0 : Fin 1) : ℕ) = fun y : ℝ ↦ y * (1 - y) := by
      ext y; simp [modifiedBernstein_zero_zero_unit]
    have hd : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).congr_deriv
        (by dsimp; ring)
    rw [hfn]; exact hd.deriv
  have heq : (fun x : ℝ ↦ deriv (modifiedBernstein 0 1 0 ((0 : Fin 1) : ℕ)) x *
        deriv (modifiedBernstein 0 1 0 ((0 : Fin 1) : ℕ)) x) =
      fun x ↦ 0 * x ^ 4 + 0 * x ^ 3 + 4 * x ^ 2 + (-4) * x + 1 := by
    ext x; rw [hderiv x]; ring
  rw [heq, integral_unit_poly4]; norm_num

/-- Degenerate-interval sharpness witness: `(modifiedBernsteinGram a a m).PosDef` fails for
every $a \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem not_posDef_modifiedBernsteinGram_self (a : ℝ) (m : ℕ) :
    ¬ (modifiedBernsteinGram a a m).PosDef := fun h ↦ by
  have hpos := h.dotProduct_mulVec_pos (fun hv0 ↦ by simpa using congrFun hv0 0
    : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) ≠ 0)
  simp [modifiedBernsteinGram_self] at hpos

/-- Degenerate-interval sharpness witness: `(modifiedBernsteinStiffness a a m).PosDef` fails for
every $a \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem not_posDef_modifiedBernsteinStiffness_self (a : ℝ) (m : ℕ) :
    ¬ (modifiedBernsteinStiffness a a m).PosDef := fun h ↦ by
  have hpos := h.dotProduct_mulVec_pos (fun hv0 ↦ by simpa using congrFun hv0 0
    : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) ≠ 0)
  simp [modifiedBernsteinStiffness_self] at hpos

/-- Parameter-sign sharpness witness on $[0, 1]$ at $m = 0$: at $\alpha = 1, \beta = -10$, the
reaction--diffusion step matrix $\alpha S + \beta C$ vanishes identically. -/
theorem smul_stiffness_add_smul_gram_unit_zero_eq_zero :
    (1 : ℝ) • modifiedBernsteinStiffness 0 1 0 + (-10 : ℝ) • modifiedBernsteinGram 0 1 0 = 0 := by
  ext i j
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  rw [modifiedBernsteinStiffness_unit_zero_zero, modifiedBernsteinGram_unit_zero_zero]; norm_num

/-- Singularity witness on $[0, 1]$ at $m = 0$ for $\alpha = 1, \beta = -10$:
`¬ IsUnit ((1 : ℝ) • modifiedBernsteinStiffness 0 1 0 + (-10 : ℝ) • modifiedBernsteinGram 0 1 0)`.
-/
theorem not_isUnit_smul_stiffness_add_smul_gram_unit_zero :
    ¬ IsUnit ((1 : ℝ) • modifiedBernsteinStiffness 0 1 0 +
      (-10 : ℝ) • modifiedBernsteinGram 0 1 0) := by
  rw [smul_stiffness_add_smul_gram_unit_zero_eq_zero]; exact not_isUnit_zero

/-- Failure of positive definiteness on $[0, 1]$ at $m = 0$ for $\alpha = 1, \beta = -10$. -/
theorem not_posDef_smul_stiffness_add_smul_gram_unit_zero :
    ¬ ((1 : ℝ) • modifiedBernsteinStiffness 0 1 0 +
      (-10 : ℝ) • modifiedBernsteinGram 0 1 0).PosDef :=
  fun h ↦ not_isUnit_smul_stiffness_add_smul_gram_unit_zero h.isUnit

/- Explicit unit-interval $m = 0$ boundary-shifted Galerkin projection witness for $\theta_0 = 1$
and $g(x) = 1 + x^2$, yielding unique coefficient $c_0 = 3 / 2$. -/
example :
    modifiedBernsteinGram 0 1 0 *ᵥ ![3 / 2] =
        modifiedBernsteinInitRHS 0 1 0 1 (fun x ↦ 1 + x ^ 2) ∧
      MeasureTheory.IsL2LeastSquaresCoeff 0 1 (fun x ↦ (1 + x ^ 2) - 1)
        (fun j : Fin 1 ↦ modifiedBernstein 0 1 0 j) ![3 / 2] := by
  have hg_cont : ContinuousOn (fun x : ℝ ↦ 1 + x ^ 2) (Set.Icc 0 1) :=
    (continuous_const.add (continuous_pow 2)).continuousOn
  have hrhs : modifiedBernsteinInitRHS 0 1 0 1 (fun x ↦ 1 + x ^ 2) 0 = 1 / 20 := by
    rw [modifiedBernsteinInitRHS_eq_momentVec zero_le_one 0 1 hg_cont 0,
      MeasureTheory.momentVec_apply, show (fun x : ℝ ↦ ((1 + x ^ 2) - 1) *
          modifiedBernstein 0 1 0 ((0 : Fin 1) : ℕ) x) =
        fun x ↦ (-1) * x ^ 4 + 1 * x ^ 3 + 0 * x ^ 2 + 0 * x + 0 from by
          ext x; simp only [Fin.val_zero, modifiedBernstein_zero_zero_unit]; ring,
      integral_unit_poly4]
    norm_num
  have hnorm : modifiedBernsteinGram 0 1 0 *ᵥ ![3 / 2] =
      modifiedBernsteinInitRHS 0 1 0 1 (fun x ↦ 1 + x ^ 2) := by
    ext i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change modifiedBernsteinGram 0 1 0 0 0 * ![3 / 2] 0 =
      modifiedBernsteinInitRHS 0 1 0 1 (fun x ↦ 1 + x ^ 2) 0
    rw [modifiedBernsteinGram_unit_zero_zero, hrhs]; norm_num
  refine ⟨hnorm, (MeasureTheory.isL2LeastSquaresCoeff_iff_normalEq zero_le_one
    (hg_cont.sub continuousOn_const)
    (fun j ↦ continuousOn_modifiedBernstein 0 1 0 j (Set.Icc 0 1)) ![3 / 2]).mpr ?_⟩
  rw [← modifiedBernsteinGram_def, hnorm]
  exact funext (modifiedBernsteinInitRHS_eq_momentVec zero_le_one 0 1 hg_cont)

end Witnesses

end PaperLib.NumericalAnalysis

