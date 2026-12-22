module

public import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parametric Frequency Differentiation, Monomials, and Chebyshev Quadrant Polynomials

This module establishes parametric differentiation under the bivariate quadrant Laplace integral,
the frequency-Laplacian identity, exact Euler Gamma and factorial monomial Laplace transforms, and
the Cartesian, polar, Chebyshev, harmonic, and Laplace-transform formulas for homogeneous quadrant
polynomials $r^{2 j} \sin(2 j \varphi)$ and $r^{2 j + 2} \sin(2 j \varphi)$.

## Main declarations

- `hasDerivAt_quadrantLaplace_fst`, `deriv_quadrantLaplace_fst`, `hasDerivAt_quadrantLaplace_snd`,
  `deriv_quadrantLaplace_snd`, `iteratedDeriv_quadrantLaplace`, `freqLaplacian_quadrantLaplace`:
  first, higher-order mixed, and Laplacian frequency derivatives of `quadrantLaplace`
- `integrableOn_exp_neg_mul_rpow_Ioi`, `integral_exp_neg_mul_rpow_Ioi`,
  `quadrantLaplace_rpow_mul_rpow`, `quadrantLaplace_pow_mul_pow`, `quadrantLaplace_mul_coord`,
  `quadrantLaplace_sum_sq_mul_coord`, `quadrantLaplace_one_sixth_sum_sq_mul_coord`: real- and
  natural-power monomial quadrant Laplace transforms
- `quadrantHarmonicPoly`, `quadrantBiharmonicPoly`: homogeneous Chebyshev sine harmonic and
  biharmonic polynomials on $\mathbb{R}^2$
- `quadrantHarmonicPoly_eq_im_pow`, `quadrantHarmonicPoly_polar`,
  `quadrantHarmonicPoly_polar_chebyshev`, `quadrantBiharmonicPoly_polar`,
  `laplacian_quadrantHarmonicPoly`, `quadrantLaplace_quadrantHarmonicPoly`,
  `quadrantLaplace_quadrantBiharmonicPoly`: polar Chebyshev representations, harmonicity, and
  closed-form rational quadrant Laplace transforms

## References

* Shehu Maitama, Weidong Zhao, *New Laplace-type integral transform for solving steady
  heat-transfer problem*, arXiv:1905.06157 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

section QuadrantLaplaceFirstFrequencyDeriv

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If $f : \mathbb{R} \times \mathbb{R} \to E$ is quadrant-Laplace integrable at $(x_0, y_0)$,
then $(u, v) \mapsto u^m \cdot f(u, v)$ is quadrant-Laplace integrable at every $(x, y)$ with
$x_0 < x$ and $y_0 \le y$. -/
lemma QuadrantLaplaceIntegrableAt.fst_pow_smul {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ < x) (hy : y₀ ≤ y) (m : ℕ) :
    QuadrantLaplaceIntegrableAt (fun p ↦ p.1 ^ m • f p) x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf ⊢
  set δ := x - x₀
  have hδ : 0 < δ := sub_pos.mpr hx
  set C := (m.factorial : ℝ) / δ ^ m
  have hexp_split : ∀ p : ℝ × ℝ, Real.exp (-(x * p.1 + y * p.2)) =
      Real.exp (-(δ * p.1 + (y - y₀) * p.2)) * Real.exp (-(x₀ * p.1 + y₀ * p.2)) := fun p ↦ by
    rw [← Real.exp_add]; congr 1; simp only [δ]; ring
  have h_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • p.1 ^ m • f p)
      (volume.restrict posQuadrant) := by
    have heq : (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • p.1 ^ m • f p) =
        fun p : ℝ × ℝ ↦ (p.1 ^ m * Real.exp (-(δ * p.1 + (y - y₀) * p.2))) •
          (Real.exp (-(x₀ * p.1 + y₀ * p.2)) • f p) := by
      ext p; rw [smul_smul, smul_smul, hexp_split p]; congr 1; ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
  refine (hf.norm.const_mul C).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_posQuadrant] with p hp
  rcases mem_posQuadrant_iff.mp hp with ⟨hp1, hp2⟩
  have h1 := Real.pow_div_factorial_le_exp (δ * p.1) (by positivity) m
  have hu : p.1 ^ m * Real.exp (-(δ * p.1)) ≤ C := by
    have h2 : (δ ^ m * p.1 ^ m) / (m.factorial : ℝ) * Real.exp (-(δ * p.1)) ≤ 1 := by
      rw [← mul_pow]
      calc (δ * p.1) ^ m / (m.factorial : ℝ) * Real.exp (-(δ * p.1))
          ≤ Real.exp (δ * p.1) * Real.exp (-(δ * p.1)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [C]
    rw [le_div_iff₀ (pow_pos hδ m)]
    have hm_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h3 := mul_le_mul_of_nonneg_right h2 hm_pos.le
    calc p.1 ^ m * Real.exp (-(δ * p.1)) * δ ^ m
        = (δ ^ m * p.1 ^ m / (m.factorial : ℝ) * Real.exp (-(δ * p.1))) *
            (m.factorial : ℝ) := by field_simp [hm_pos.ne']
      _ ≤ 1 * (m.factorial : ℝ) := h3
      _ = (m.factorial : ℝ) := one_mul _
  have hv : Real.exp (-((y - y₀) * p.2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod : p.1 ^ m * Real.exp (-(δ * p.1 + (y - y₀) * p.2)) ≤ C := by
    calc p.1 ^ m * Real.exp (-(δ * p.1 + (y - y₀) * p.2))
        = (p.1 ^ m * Real.exp (-(δ * p.1))) * Real.exp (-((y - y₀) * p.2)) := by
          rw [neg_add, Real.exp_add]; ring
      _ ≤ C * 1 := mul_le_mul hu hv (Real.exp_pos _).le (by positivity)
      _ = C := mul_one C
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hp1 m),
    hexp_split p]
  calc Real.exp (-(δ * p.1 + (y - y₀) * p.2)) * Real.exp (-(x₀ * p.1 + y₀ * p.2)) *
        (p.1 ^ m * ‖f p‖)
      = (p.1 ^ m * Real.exp (-(δ * p.1 + (y - y₀) * p.2))) *
          (Real.exp (-(x₀ * p.1 + y₀ * p.2)) * ‖f p‖) := by ring
    _ ≤ C * (Real.exp (-(x₀ * p.1 + y₀ * p.2)) * ‖f p‖) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)

/-- If $f : \mathbb{R} \times \mathbb{R} \to E$ is quadrant-Laplace integrable at $(x_0, y_0)$,
then $(u, v) \mapsto v^n \cdot f(u, v)$ is quadrant-Laplace integrable at every $(x, y)$ with
$x_0 \le x$ and $y_0 < y$. -/
lemma QuadrantLaplaceIntegrableAt.snd_pow_smul {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ ≤ x) (hy : y₀ < y) (n : ℕ) :
    QuadrantLaplaceIntegrableAt (fun p ↦ p.2 ^ n • f p) x y :=
  (hf.swap.fst_pow_smul hy hx n).swap

/-- Differentiation of `quadrantLaplace` with respect to the first frequency $x > x_0$ for
$y \ge y_0$ on a real normed space $E$:
$\partial_x \mathcal{L}_Q(f)(x, y) = -\mathcal{L}_Q((u, v) \mapsto u \cdot f(u, v))(x, y)$. -/
theorem hasDerivAt_quadrantLaplace_fst {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ < x) (hy : y₀ ≤ y) :
    HasDerivAt (fun x' ↦ quadrantLaplace f x' y)
      (-quadrantLaplace (fun p ↦ p.1 • f p) x y) x := by
  set δ := (x - x₀) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hx)
  let μ := volume.restrict posQuadrant
  let F : ℝ → ℝ × ℝ → E := fun x' p ↦ Real.exp (-(x' * p.1 + y * p.2)) • f p
  let F' : ℝ → ℝ × ℝ → E := fun x' p ↦ -(Real.exp (-(x' * p.1 + y * p.2)) • p.1 • f p)
  let bound : ℝ × ℝ → ℝ := fun p ↦ ‖Real.exp (-((x₀ + δ) * p.1 + y₀ * p.2)) • p.1 • f p‖
  have hF_int : Integrable (F x) μ := (quadrantLaplaceIntegrableAt_iff f x y).mp (hf.mono hx.le hy)
  have hbound_int : Integrable bound μ := by
    have h1 := hf.fst_pow_smul (by linarith : x₀ < x₀ + δ) le_rfl 1
    rw [quadrantLaplaceIntegrableAt_iff] at h1
    simpa [bound, pow_one] using h1.norm
  have hδ_eq : δ = (x - x₀) / 2 := rfl
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (F x') μ := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
    have hx'_ge : x₀ ≤ x' := by
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      linarith [(abs_lt.mp hx').1, hδ_eq]
    exact ((quadrantLaplaceIntegrableAt_iff f x' y).mp (hf.mono hx'_ge hy)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have h1 := (quadrantLaplaceIntegrableAt_iff (fun p ↦ p.1 • f p) x y).mp
      (by simpa only [pow_one] using hf.fst_pow_smul hx hy 1)
    exact h1.aestronglyMeasurable.neg
  have h_bound : ∀ᵐ p ∂μ, ∀ x' ∈ Metric.ball x δ, ‖F' x' p‖ ≤ bound p := by
    filter_upwards [ae_restrict_mem measurableSet_posQuadrant] with p hp x' hx'
    rcases mem_posQuadrant_iff.mp hp with ⟨hp1, hp2⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    have hx'_lo : x₀ + δ ≤ x' := by linarith [(abs_lt.mp hx').1, hδ_eq]
    simp only [F', bound, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle1 : (x₀ + δ) * p.1 ≤ x' * p.1 := mul_le_mul_of_nonneg_right hx'_lo hp1.le
    have hle2 : y₀ * p.2 ≤ y * p.2 := mul_le_mul_of_nonneg_right hy hp2.le
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have h_diff : ∀ᵐ p ∂μ, ∀ x' ∈ Metric.ball x δ, HasDerivAt (F · p) (F' x' p) x' := by
    refine Eventually.of_forall fun p x' _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ -(s * p.1 + y * p.2)) (-p.1) x' := by
      have h1 := ((hasDerivAt_id x').mul_const p.1).add (hasDerivAt_const x' (y * p.2))
      have h2 := (hasDerivAt_const x' (0 : ℝ)).sub h1
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)).congr_deriv ?_
      ring
    have hsmul := hlin.exp.smul_const (f p)
    refine hsmul.congr_deriv ?_
    simp only [F', smul_smul, mul_neg, neg_smul]
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x hδ) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hint_eq : ∫ p, F' x p ∂μ = -quadrantLaplace (fun p ↦ p.1 • f p) x y := by
    simp only [F', μ, integral_neg, quadrantLaplace_apply]
  simpa only [F, μ, quadrantLaplace_apply, hint_eq] using key

/-- First-frequency `deriv` formula for `quadrantLaplace` on a real normed space $E$ when $f$ is
quadrant-Laplace integrable at $(x_0, y_0)$, $x > x_0$, and $y \ge y_0$:
$\partial_x \mathcal{L}_Q(f)(x, y) = -\mathcal{L}_Q((u, v) \mapsto u \cdot f(u, v))(x, y)$. -/
theorem deriv_quadrantLaplace_fst {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ < x) (hy : y₀ ≤ y) :
    deriv (fun x' ↦ quadrantLaplace f x' y) x =
      -quadrantLaplace (fun p ↦ p.1 • f p) x y :=
  (hasDerivAt_quadrantLaplace_fst hf hx hy).deriv

/-- Differentiation of `quadrantLaplace` with respect to the second frequency $y > y_0$ for
$x \ge x_0$ on a real normed space $E$:
$\partial_y \mathcal{L}_Q(f)(x, y) = -\mathcal{L}_Q((u, v) \mapsto v \cdot f(u, v))(x, y)$. -/
theorem hasDerivAt_quadrantLaplace_snd {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ ≤ x) (hy : y₀ < y) :
    HasDerivAt (fun y' ↦ quadrantLaplace f x y')
      (-quadrantLaplace (fun p ↦ p.2 • f p) x y) y := by
  have h1 := hasDerivAt_quadrantLaplace_fst hf.swap hy hx
  simp only [quadrantLaplace_swap] at h1
  have hswap_eq : quadrantLaplace (fun p : ℝ × ℝ ↦ p.1 • f p.swap) y x =
      quadrantLaplace (fun p : ℝ × ℝ ↦ p.2 • f p) x y := by
    simpa [Prod.swap] using (quadrantLaplace_swap (fun p : ℝ × ℝ ↦ p.2 • f p) y x)
  rwa [hswap_eq] at h1

/-- Second-frequency `deriv` formula for `quadrantLaplace` on a real normed space $E$ when $f$ is
quadrant-Laplace integrable at $(x_0, y_0)$, $x \ge x_0$, and $y > y_0$:
$\partial_y \mathcal{L}_Q(f)(x, y) = -\mathcal{L}_Q((u, v) \mapsto v \cdot f(u, v))(x, y)$. -/
theorem deriv_quadrantLaplace_snd {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ ≤ x) (hy : y₀ < y) :
    deriv (fun y' ↦ quadrantLaplace f x y') y =
      -quadrantLaplace (fun p ↦ p.2 • f p) x y :=
  (hasDerivAt_quadrantLaplace_snd hf hx hy).deriv

end QuadrantLaplaceFirstFrequencyDeriv

section QuadrantLaplaceIteratedFrequencyDeriv

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated frequency differentiation of `quadrantLaplace` in the first variable $x > x_0$ for
$y \ge y_0$ on a real normed space $E$:
$\partial_x^a \mathcal{L}_Q(f)(x, y) =
(-1)^a \mathcal{L}_Q((u, v) \mapsto u^a \cdot f(u, v))(x, y)$. -/
lemma iteratedDeriv_quadrantLaplace_fst {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hy : y₀ ≤ y) (a : ℕ) (hx : x₀ < x) :
    iteratedDeriv a (fun x' ↦ quadrantLaplace f x' y) x =
      (-1 : ℝ) ^ a • quadrantLaplace (fun p ↦ p.1 ^ a • f p) x y := by
  induction a generalizing x with
  | zero =>
    simp
  | succ a iha =>
    rw [iteratedDeriv_succ]
    have hev : (fun x' ↦ iteratedDeriv a (fun x'' ↦ quadrantLaplace f x'' y) x') =ᶠ[𝓝 x]
        fun x' ↦ (-1 : ℝ) ^ a • quadrantLaplace (fun p ↦ p.1 ^ a • f p) x' y := by
      filter_upwards [Ioi_mem_nhds hx] with x' hx'
      exact iha hx'
    rw [hev.deriv_eq]
    have hmid1 : x₀ < (x₀ + x) / 2 := by linarith
    have hmid2 : (x₀ + x) / 2 < x := by linarith
    have h_int_a : QuadrantLaplaceIntegrableAt (fun p ↦ p.1 ^ a • f p)
        ((x₀ + x) / 2) y₀ :=
      hf.fst_pow_smul hmid1 le_rfl a
    have hd := (hasDerivAt_quadrantLaplace_fst h_int_a hmid2 hy).const_smul ((-1 : ℝ) ^ a)
    change deriv ((-1 : ℝ) ^ a • fun x' ↦ quadrantLaplace (fun p ↦ p.1 ^ a • f p) x' y) x = _
    rw [hd.deriv, smul_neg, ← neg_smul, pow_succ]
    congr 1
    · ring
    · refine quadrantLaplace_congr (fun p _ ↦ ?_) x y
      rw [pow_succ', mul_smul]

/-- Iterated frequency differentiation of `quadrantLaplace` in the second variable $y > y_0$ for
$x \ge x_0$ on a real normed space $E$:
$\partial_y^b \mathcal{L}_Q(f)(x, y) =
(-1)^b \mathcal{L}_Q((u, v) \mapsto v^b \cdot f(u, v))(x, y)$. -/
lemma iteratedDeriv_quadrantLaplace_snd {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ ≤ x) (b : ℕ) (hy : y₀ < y) :
    iteratedDeriv b (fun y' ↦ quadrantLaplace f x y') y =
      (-1 : ℝ) ^ b • quadrantLaplace (fun p ↦ p.2 ^ b • f p) x y := by
  have h1 := iteratedDeriv_quadrantLaplace_fst hf.swap hx b hy
  simp only [quadrantLaplace_swap] at h1
  have hswap_eq : quadrantLaplace (fun p : ℝ × ℝ ↦ p.1 ^ b • f p.swap) y x =
      quadrantLaplace (fun p : ℝ × ℝ ↦ p.2 ^ b • f p) x y := by
    simpa [Prod.swap] using (quadrantLaplace_swap (fun p : ℝ × ℝ ↦ p.2 ^ b • f p) y x)
  rwa [hswap_eq] at h1

/-- Higher mixed frequency derivatives of `quadrantLaplace` on $(x_0, \infty) \times (y_0, \infty)$:
$\partial_x^a \partial_y^b \mathcal{L}_Q(f)(x, y) =
(-1)^{a + b} \mathcal{L}_Q((u, v) \mapsto u^a v^b f(u, v))(x, y)$. -/
theorem iteratedDeriv_quadrantLaplace {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ < x) (hy : y₀ < y) (a b : ℕ) :
    iteratedDeriv a (fun x' ↦ iteratedDeriv b (fun y' ↦ quadrantLaplace f x' y') y) x =
      (-1 : ℝ) ^ (a + b) • quadrantLaplace (fun p ↦ (p.1 ^ a * p.2 ^ b) • f p) x y := by
  have hev : (fun x' ↦ iteratedDeriv b (fun y' ↦ quadrantLaplace f x' y') y) =ᶠ[𝓝 x]
      fun x' ↦ (-1 : ℝ) ^ b • quadrantLaplace (fun p ↦ p.2 ^ b • f p) x' y := by
    filter_upwards [Ioi_mem_nhds hx] with x' hx'
    exact iteratedDeriv_quadrantLaplace_snd hf (le_of_lt hx') b hy
  have hsmul_fn : (fun x' ↦ (-1 : ℝ) ^ b • quadrantLaplace (fun p ↦ p.2 ^ b • f p) x' y) =
      ((-1 : ℝ) ^ b) • (fun x' ↦ quadrantLaplace (fun p ↦ p.2 ^ b • f p) x' y) := rfl
  rw [hev.iteratedDeriv_eq a, hsmul_fn, iteratedDeriv_const_smul_field]
  have hmid1 : y₀ < (y₀ + y) / 2 := by linarith
  have hmid2 : (y₀ + y) / 2 ≤ y := by linarith
  have h_int_b : QuadrantLaplaceIntegrableAt (fun p ↦ p.2 ^ b • f p) x₀ ((y₀ + y) / 2) :=
    hf.snd_pow_smul le_rfl hmid1 b
  rw [iteratedDeriv_quadrantLaplace_fst h_int_b hmid2 a hx, smul_smul, ← pow_add,
    add_comm b a]
  congr 1
  refine quadrantLaplace_congr (fun p _ ↦ ?_) x y
  exact (mul_smul (p.1 ^ a) (p.2 ^ b) (f p)).symm

/-- Frequency-Laplacian identity on $(x_0, \infty) \times (y_0, \infty)$:
$(\partial_x^2 + \partial_y^2)\mathcal{L}_Q(f)(x, y) =
\mathcal{L}_Q((u, v) \mapsto (u^2 + v^2) f(u, v))(x, y)$. -/
theorem freqLaplacian_quadrantLaplace {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ < x) (hy : y₀ < y) :
    deriv (fun x' ↦ deriv (fun x'' ↦ quadrantLaplace f x'' y) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ quadrantLaplace f x y'') y') y =
      quadrantLaplace (fun p ↦ (p.1 ^ 2 + p.2 ^ 2) • f p) x y := by
  have hxx := iteratedDeriv_quadrantLaplace_fst hf hy.le 2 hx
  have hyy := iteratedDeriv_quadrantLaplace_snd hf hx.le 2 hy
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hxx hyy
  have hd_fst : deriv (fun x' ↦ deriv (fun x'' ↦ quadrantLaplace f x'' y) x') x =
      deriv (deriv fun x' ↦ quadrantLaplace f x' y) x := rfl
  have hd_snd : deriv (fun y' ↦ deriv (fun y'' ↦ quadrantLaplace f x y'') y') y =
      deriv (deriv fun y' ↦ quadrantLaplace f x y') y := rfl
  have hneg2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hd_fst, hd_snd, hxx, hyy, hneg2, one_smul, one_smul]
  have h1 := hf.fst_pow_smul hx hy.le 2
  have h2 := hf.snd_pow_smul hx.le hy 2
  rw [← quadrantLaplace_add h1 h2]
  refine quadrantLaplace_congr (fun p _ ↦ ?_) x y
  simp [add_smul]

end QuadrantLaplaceIteratedFrequencyDeriv

section QuadrantLaplaceMonomial

open MeasureTheory Set

/-- One-dimensional Gamma Laplace integrability on $(0, \infty)$ for $\alpha > -1$ and $x > 0$. -/
lemma integrableOn_exp_neg_mul_rpow_Ioi {α x : ℝ} (hα : -1 < α) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * u ^ α) (Ioi 0) := by
  have ha : 0 < α + 1 := by linarith
  have hg := Real.GammaIntegral_convergent ha
  have hscale : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * (x * u) ^ α) (Ioi 0) := by
    have h_comp := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ Real.exp (-t) * t ^ (α + 1 - 1)) 0 hx).mpr (by simpa [mul_zero] using hg)
    refine h_comp.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [add_sub_cancel_right]
  have hmul : (fun u : ℝ ↦ Real.exp (-(x * u)) * u ^ α) =ᶠ[ae (volume.restrict (Ioi 0))]
      fun u : ℝ ↦ x ^ (-α) * (Real.exp (-(x * u)) * (x * u) ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hx_cancel : x ^ (-α) * x ^ α = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    calc Real.exp (-(x * u)) * u ^ α
        = 1 * (Real.exp (-(x * u)) * u ^ α) := (one_mul _).symm
      _ = (x ^ (-α) * x ^ α) * (Real.exp (-(x * u)) * u ^ α) := by rw [hx_cancel]
      _ = x ^ (-α) * (Real.exp (-(x * u)) * (x ^ α * u ^ α)) := by ring
      _ = x ^ (-α) * (Real.exp (-(x * u)) * (x * u) ^ α) := by
          rw [Real.mul_rpow hx.le (mem_Ioi.mp hu).le]
  exact (hscale.const_mul (x ^ (-α))).congr hmul.symm

/-- One-dimensional Gamma Laplace integral identity on $(0, \infty)$: for $\alpha > -1$ and
$x > 0$, $\int_0^\infty \mathrm{e}^{-x u} u^\alpha\,\mathrm{d}u =
\Gamma(\alpha + 1) / x^{\alpha + 1}$. -/
theorem integral_exp_neg_mul_rpow_Ioi {α x : ℝ} (hα : -1 < α) (hx : 0 < x) :
    (∫ u : ℝ in Ioi 0, Real.exp (-(x * u)) * u ^ α) =
      Real.Gamma (α + 1) / x ^ (α + 1) := by
  have ha : 0 < α + 1 := by linarith
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx
  have hcongr : (∫ u : ℝ in Ioi 0, Real.exp (-(x * u)) * u ^ α) =
      ∫ u : ℝ in Ioi 0, u ^ (α + 1 - 1) * Real.exp (-(x * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [add_sub_cancel_right, mul_comm]
  rw [hcongr, hgamma, one_div, Real.inv_rpow hx.le, inv_mul_eq_div]

/-- Quadrant-Laplace integrability of $(u, v) \mapsto u^\alpha v^\beta$ for $\alpha, \beta > -1$
and $x, y > 0$. -/
lemma quadrantLaplaceIntegrableAt_rpow_mul_rpow {α β x y : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt (fun p : ℝ × ℝ ↦ p.1 ^ α * p.2 ^ β) x y := by
  rw [quadrantLaplaceIntegrableAt_iff, posQuadrant_def, IntegrableOn,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod := (integrableOn_exp_neg_mul_rpow_Ioi hα hx).integrable.mul_prod
    (integrableOn_exp_neg_mul_rpow_Ioi hβ hy).integrable
  refine hprod.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [smul_eq_mul, neg_add, Real.exp_add]
  ring

/-- Exact monomial bivariate quadrant Laplace transform: for $\alpha, \beta > -1$ and $x, y > 0$,
$\mathcal{L}_Q((u, v) \mapsto u^\alpha v^\beta)(x, y) =
\frac{\Gamma(\alpha + 1)\,\Gamma(\beta + 1)}{x^{\alpha + 1}\,y^{\beta + 1}}$. -/
theorem quadrantLaplace_rpow_mul_rpow {α β x y : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (fun p : ℝ × ℝ ↦ p.1 ^ α * p.2 ^ β) x y =
      Real.Gamma (α + 1) * Real.Gamma (β + 1) / (x ^ (α + 1) * y ^ (β + 1)) := by
  rw [quadrantLaplace_apply, posQuadrant_def, Measure.volume_eq_prod]
  have hcongr : (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        Real.exp (-(x * p.1 + y * p.2)) • (p.1 ^ α * p.2 ^ β) ∂volume.prod volume) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        (Real.exp (-(x * p.1)) * p.1 ^ α) * (Real.exp (-(y * p.2)) * p.2 ^ β)
          ∂volume.prod volume := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
    rw [smul_eq_mul, neg_add, Real.exp_add]
    ring
  rw [hcongr, setIntegral_prod_mul (fun u : ℝ ↦ Real.exp (-(x * u)) * u ^ α)
      (fun v : ℝ ↦ Real.exp (-(y * v)) * v ^ β),
    integral_exp_neg_mul_rpow_Ioi hα hx, integral_exp_neg_mul_rpow_Ioi hβ hy, div_mul_div_comm]

/-- Quadrant-Laplace integrability of natural-power monomials $(u, v) \mapsto u^m v^n$ for
$x, y > 0$. -/
lemma quadrantLaplaceIntegrableAt_pow_mul_pow (m n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n) x y := by
  refine (quadrantLaplaceIntegrableAt_rpow_mul_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < m)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < n) hx hy).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_posQuadrant] with p _
  simp [Real.rpow_natCast]

/-- Exact factorial quadrant Laplace transform of natural-power monomials $(u, v) \mapsto u^m v^n$:
for $x, y > 0$, $\mathcal{L}_Q(u^m v^n)(x, y) = \frac{m!\,n!}{x^{m + 1}\,y^{n + 1}}$. -/
theorem quadrantLaplace_pow_mul_pow (m n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n) x y =
      (m.factorial : ℝ) * (n.factorial : ℝ) / (x ^ (m + 1) * y ^ (n + 1)) := by
  have heq : EqOn (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n)
      (fun p : ℝ × ℝ ↦ p.1 ^ (m : ℝ) * p.2 ^ (n : ℝ)) posQuadrant := fun p _ ↦ by
    simp [Real.rpow_natCast]
  rw [quadrantLaplace_congr heq, quadrantLaplace_rpow_mul_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx hy,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_add_one, ← Nat.cast_add_one, Real.rpow_natCast, Real.rpow_natCast]

/-- Quadrant Laplace transform of $(u, v) \mapsto u v$: for $x, y > 0$,
$\mathcal{L}_Q((u, v) \mapsto u v)(x, y) = \frac{1}{x^2 y^2}$. -/
theorem quadrantLaplace_mul_coord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (fun p : ℝ × ℝ ↦ p.1 * p.2) x y = 1 / (x ^ 2 * y ^ 2) := by
  simpa using quadrantLaplace_pow_mul_pow 1 1 hx hy

/-- Quadrant Laplace transform of $(u, v) \mapsto (u^2 + v^2) u v$: for $x, y > 0$,
$\mathcal{L}_Q((u, v) \mapsto (u^2 + v^2) u v)(x, y) = \frac{6}{x^2 y^4} + \frac{6}{x^4 y^2}$. -/
theorem quadrantLaplace_sum_sq_mul_coord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) * p.1 * p.2) x y =
      6 / (x ^ 2 * y ^ 4) + 6 / (x ^ 4 * y ^ 2) := by
  have hdecomp : (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) * p.1 * p.2) =
      (fun p : ℝ × ℝ ↦ p.1 ^ 1 * p.2 ^ 3) + (fun p : ℝ × ℝ ↦ p.1 ^ 3 * p.2 ^ 1) := by
    ext p; dsimp only [Pi.add_apply]; ring
  rw [hdecomp, quadrantLaplace_add (quadrantLaplaceIntegrableAt_pow_mul_pow 1 3 hx hy)
    (quadrantLaplaceIntegrableAt_pow_mul_pow 3 1 hx hy),
    quadrantLaplace_pow_mul_pow 1 3 hx hy, quadrantLaplace_pow_mul_pow 3 1 hx hy]
  norm_num

/-- Normalized biharmonic specialization: for $x, y > 0$,
$\mathcal{L}_Q((u, v) \mapsto \frac{1}{6}(u^2 + v^2) u v)(x, y) =
\frac{1}{x^2 y^4} + \frac{1}{x^4 y^2}$. -/
theorem quadrantLaplace_one_sixth_sum_sq_mul_coord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (fun p : ℝ × ℝ ↦ (1 / 6 : ℝ) * ((p.1 ^ 2 + p.2 ^ 2) * p.1 * p.2)) x y =
      1 / (x ^ 2 * y ^ 4) + 1 / (x ^ 4 * y ^ 2) := by
  change quadrantLaplace ((1 / 6 : ℝ) • fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) * p.1 * p.2) x y = _
  rw [quadrantLaplace_smul, quadrantLaplace_sum_sq_mul_coord hx hy, smul_eq_mul]
  ring

end QuadrantLaplaceMonomial

section QuadrantChebyshevDefsAndPolar

/-- Homogeneous quadrant harmonic polynomial $H_j$ of degree $2 j$ in Cartesian coordinates:
for $j \in \mathbb{N}$ and $p = (u, v) \in \mathbb{R} \times \mathbb{R}$, `quadrantHarmonicPoly`
evaluates $H_j(u, v) = \sum_{k=0}^{j-1} (-1)^k \binom{2 j}{2 k + 1}
u^{2 j - (2 k + 1)} v^{2 k + 1}$. -/
noncomputable def quadrantHarmonicPoly (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range j,
    (-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ) *
      p.1 ^ (2 * j - (2 * k + 1)) * p.2 ^ (2 * k + 1)

/-- Unfolding equality for `quadrantHarmonicPoly`. -/
lemma quadrantHarmonicPoly_def (j : ℕ) :
    quadrantHarmonicPoly j = fun p ↦
      ∑ k ∈ Finset.range j,
        (-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ) *
          p.1 ^ (2 * j - (2 * k + 1)) * p.2 ^ (2 * k + 1) :=
  rfl

/-- Pointwise evaluation of `quadrantHarmonicPoly` as a finite alternating binomial sum. -/
@[simp, grind =]
lemma quadrantHarmonicPoly_apply (j : ℕ) (p : ℝ × ℝ) :
    quadrantHarmonicPoly j p =
      ∑ k ∈ Finset.range j,
        (-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ) *
          p.1 ^ (2 * j - (2 * k + 1)) * p.2 ^ (2 * k + 1) :=
  (rfl)

/-- The index-zero quadrant harmonic polynomial `quadrantHarmonicPoly 0` vanishes identically. -/
lemma quadrantHarmonicPoly_zero (p : ℝ × ℝ) :
    quadrantHarmonicPoly 0 p = 0 := by
  simp [quadrantHarmonicPoly_apply]

/-- The index-one quadrant harmonic polynomial evaluates to $H_1(u, v) = 2 u v$. -/
lemma quadrantHarmonicPoly_one (p : ℝ × ℝ) :
    quadrantHarmonicPoly 1 p = 2 * p.1 * p.2 := by
  simp only [quadrantHarmonicPoly_apply, Finset.sum_range_one]
  norm_num

/-- Homogeneous quadrant biharmonic polynomial $B_j$ of degree $2 j + 2$ in Cartesian coordinates:
for $j \in \mathbb{N}$ and $p = (u, v) \in \mathbb{R} \times \mathbb{R}$, `quadrantBiharmonicPoly`
evaluates $B_j(u, v) = (u^2 + v^2) H_j(u, v)$, where $H_j$ is `quadrantHarmonicPoly`. -/
noncomputable def quadrantBiharmonicPoly (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 ^ 2) * quadrantHarmonicPoly j p

/-- Unfolding equality for `quadrantBiharmonicPoly`. -/
lemma quadrantBiharmonicPoly_def (j : ℕ) :
    quadrantBiharmonicPoly j = fun p ↦ (p.1 ^ 2 + p.2 ^ 2) * quadrantHarmonicPoly j p :=
  rfl

/-- Pointwise evaluation of `quadrantBiharmonicPoly` as $(u^2 + v^2) H_j(u, v)$. -/
@[simp, grind =]
lemma quadrantBiharmonicPoly_apply (j : ℕ) (p : ℝ × ℝ) :
    quadrantBiharmonicPoly j p = (p.1 ^ 2 + p.2 ^ 2) * quadrantHarmonicPoly j p :=
  (rfl)

/-- The index-zero quadrant biharmonic polynomial `quadrantBiharmonicPoly 0` vanishes
identically. -/
lemma quadrantBiharmonicPoly_zero (p : ℝ × ℝ) :
    quadrantBiharmonicPoly 0 p = 0 := by
  simp [quadrantBiharmonicPoly_apply]

/-- The index-one quadrant biharmonic polynomial evaluates to $B_1(u, v) = 2 (u^2 + v^2) u v$. -/
lemma quadrantBiharmonicPoly_one (p : ℝ × ℝ) :
    quadrantBiharmonicPoly 1 p = 2 * ((p.1 ^ 2 + p.2 ^ 2) * p.1 * p.2) := by
  rw [quadrantBiharmonicPoly_apply, quadrantHarmonicPoly_one]
  ring

/-- Complex binomial representation of `quadrantHarmonicPoly`:
$H_j(u, v) = \mathrm{Im}((u + i v)^{2 j})$ for all $j \in \mathbb{N}$ and
$(u, v) \in \mathbb{R} \times \mathbb{R}$. -/
theorem quadrantHarmonicPoly_eq_im_pow (j : ℕ) (p : ℝ × ℝ) :
    quadrantHarmonicPoly j p = (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ (2 * j)).im := by
  rw [add_comm (p.1 : ℂ), add_pow, Complex.im_sum]
  let g : ℕ → ℝ := fun m ↦
    (((p.2 : ℂ) * Complex.I) ^ m * (p.1 : ℂ) ^ (2 * j - m) * ((2 * j).choose m : ℂ)).im
  change quadrantHarmonicPoly j p = ∑ m ∈ Finset.range (2 * j + 1), g m
  have hg_even : ∀ k : ℕ, g (2 * k) = 0 := fun k ↦ by
    have hI : Complex.I ^ (2 * k) = ((-1 : ℝ) ^ k : ℂ) := by
      rw [pow_mul, Complex.I_sq]; push_cast; rfl
    simp only [g, mul_pow, hI]
    norm_cast
  have hg_odd : ∀ k : ℕ, g (2 * k + 1) =
      (-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ) *
        p.1 ^ (2 * j - (2 * k + 1)) * p.2 ^ (2 * k + 1) := fun k ↦ by
    have hI : Complex.I ^ (2 * k + 1) = ((-1 : ℝ) ^ k : ℂ) * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; rfl
    have hval : ((p.2 : ℂ) * Complex.I) ^ (2 * k + 1) * (p.1 : ℂ) ^ (2 * j - (2 * k + 1)) *
        ((2 * j).choose (2 * k + 1) : ℂ) =
        (((-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ) *
          p.1 ^ (2 * j - (2 * k + 1)) * p.2 ^ (2 * k + 1) : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, hI]
      push_cast
      ring
    simp only [g, hval, Complex.mul_I_im, Complex.ofReal_re]
  have hsum : ∀ n : ℕ, ∑ m ∈ Finset.range (2 * n + 1), g m =
      ∑ k ∈ Finset.range n, g (2 * k + 1) := by
    intro n
    induction n with
    | zero =>
      simp [hg_even 0]
    | succ n ihn =>
      have h2 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ihn, Finset.sum_range_succ]
      have hev : g (2 * n + 1 + 1) = g (2 * (n + 1)) := rfl
      rw [hev, hg_even (n + 1), add_zero]
  rw [hsum j, quadrantHarmonicPoly_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (hg_odd k).symm

/-- For every $j \in \mathbb{N}$ and $v \in \mathbb{R}$, `quadrantHarmonicPoly` vanishes along the
vertical axis: $H_j(0, v) = 0$. -/
theorem quadrantHarmonicPoly_zero_left (j : ℕ) (v : ℝ) :
    quadrantHarmonicPoly j (0, v) = 0 := by
  rw [quadrantHarmonicPoly_eq_im_pow]
  dsimp only
  have hI : ((0 : ℝ) + (v : ℂ) * Complex.I) ^ (2 * j) =
      (((-1 : ℝ) ^ j * v ^ (2 * j) : ℝ) : ℂ) := by
    push_cast
    rw [zero_add, mul_pow, pow_mul Complex.I 2 j, Complex.I_sq]
    ring
  rw [hI, Complex.ofReal_im]

/-- For every $j \in \mathbb{N}$ and $u \in \mathbb{R}$, `quadrantHarmonicPoly` vanishes along the
horizontal axis: $H_j(u, 0) = 0$. -/
theorem quadrantHarmonicPoly_zero_right (j : ℕ) (u : ℝ) :
    quadrantHarmonicPoly j (u, 0) = 0 := by
  rw [quadrantHarmonicPoly_eq_im_pow]
  simp [← Complex.ofReal_pow, Complex.ofReal_im]

/-- For every $j \in \mathbb{N}$ and $v \in \mathbb{R}$, `quadrantBiharmonicPoly` vanishes along
the vertical axis: $B_j(0, v) = 0$. -/
lemma quadrantBiharmonicPoly_zero_left (j : ℕ) (v : ℝ) :
    quadrantBiharmonicPoly j (0, v) = 0 := by
  rw [quadrantBiharmonicPoly_apply, quadrantHarmonicPoly_zero_left, mul_zero]

/-- For every $j \in \mathbb{N}$ and $u \in \mathbb{R}$, `quadrantBiharmonicPoly` vanishes along
the horizontal axis: $B_j(u, 0) = 0$. -/
lemma quadrantBiharmonicPoly_zero_right (j : ℕ) (u : ℝ) :
    quadrantBiharmonicPoly j (u, 0) = 0 := by
  rw [quadrantBiharmonicPoly_apply, quadrantHarmonicPoly_zero_right, mul_zero]

/-- Polar coordinate identity for `quadrantHarmonicPoly`: for all $j \in \mathbb{N}$ and
$r, \varphi \in \mathbb{R}$, $H_j(r \cos\varphi, r \sin\varphi) = r^{2 j} \sin(2 j \varphi)$. -/
theorem quadrantHarmonicPoly_polar (j : ℕ) (r φ : ℝ) :
    quadrantHarmonicPoly j (r * Real.cos φ, r * Real.sin φ) =
      r ^ (2 * j) * Real.sin ((2 * (j : ℝ)) * φ) := by
  rw [quadrantHarmonicPoly_eq_im_pow]
  dsimp only
  have h1 : ((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) := by
    push_cast; ring
  have harg : ((2 * j : ℕ) : ℂ) * ((φ : ℂ) * Complex.I) =
      (((2 * (j : ℝ)) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, mul_pow, Complex.cos_add_sin_I, ← Complex.exp_natCast_mul, harg, ← Complex.ofReal_pow,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Chebyshev polynomial representation of `quadrantHarmonicPoly` for $j \ge 1$:
$H_j(r \cos\varphi, r \sin\varphi) = r^{2 j} U_{2 j - 1}(\cos\varphi) \sin\varphi$. -/
theorem quadrantHarmonicPoly_polar_chebyshev {j : ℕ} (hj : 1 ≤ j) (r φ : ℝ) :
    quadrantHarmonicPoly j (r * Real.cos φ, r * Real.sin φ) =
      r ^ (2 * j) * (Polynomial.Chebyshev.U ℝ ((2 * j - 1 : ℕ) : ℤ)).eval (Real.cos φ) *
        Real.sin φ := by
  have hcast : (((2 * j - 1 : ℕ) : ℤ) + 1 : ℝ) = 2 * (j : ℝ) := by
    have hnat : (2 * j - 1) + 1 = 2 * j := by omega
    exact_mod_cast hnat
  rw [quadrantHarmonicPoly_polar, mul_assoc (r ^ (2 * j)), Polynomial.Chebyshev.U_real_cos, hcast]

/-- Polar coordinate identity for `quadrantBiharmonicPoly`: for all $j \in \mathbb{N}$ and
$r, \varphi \in \mathbb{R}$, $B_j(r \cos\varphi, r \sin\varphi) =
r^{2 j + 2} \sin(2 j \varphi)$. -/
theorem quadrantBiharmonicPoly_polar (j : ℕ) (r φ : ℝ) :
    quadrantBiharmonicPoly j (r * Real.cos φ, r * Real.sin φ) =
      r ^ (2 * j + 2) * Real.sin ((2 * (j : ℝ)) * φ) := by
  rw [quadrantBiharmonicPoly_apply, quadrantHarmonicPoly_polar]
  have hr : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  dsimp only
  rw [hr, pow_add]
  ring

end QuadrantChebyshevDefsAndPolar

section QuadrantChebyshevHarmonicLaplace

open MeasureTheory Set Filter
open scoped Topology

/-- Harmonicity of `quadrantHarmonicPoly` on $\mathbb{R} \times \mathbb{R}$: for all
$j \in \mathbb{N}$ and $p = (u, v) \in \mathbb{R} \times \mathbb{R}$,
$(\partial_1^2 + \partial_2^2) H_j(u, v) = 0$. -/
theorem laplacian_quadrantHarmonicPoly (j : ℕ) (p : ℝ × ℝ) :
    deriv (fun u' ↦ deriv (fun u'' ↦ quadrantHarmonicPoly j (u'', p.2)) u') p.1 +
      deriv (fun v' ↦ deriv (fun v'' ↦ quadrantHarmonicPoly j (p.1, v'')) v') p.2 = 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hd_im : ∀ (G G' G'' : ℝ → ℂ) (t : ℝ),
        (∀ s, HasDerivAt G (G' s) s) → (∀ s, HasDerivAt G' (G'' s) s) →
        deriv (fun s ↦ deriv (fun s' ↦ (G s').im) s) t = (G'' t).im := by
      intro G G' G'' t h1 h2
      have him : ∀ (H H' : ℝ → ℂ) (r : ℝ), HasDerivAt H (H' r) r →
          HasDerivAt (fun s' ↦ (H s').im) (H' r).im r := fun H H' r hH ↦ by
        rw [hasDerivAt_iff_tendsto_slope]
        refine (Complex.continuous_im.tendsto _).comp
          (hasDerivAt_iff_tendsto_slope.mp hH) |>.congr' (Eventually.of_forall fun u ↦ ?_)
        rw [Function.comp_apply, slope_def_module, slope_def_module, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im,
          smul_eq_mul]
      have h1_im : ∀ s, HasDerivAt (fun s' ↦ (G s').im) (G' s).im s := fun s ↦ him G G' s (h1 s)
      have h2_im : HasDerivAt (fun s ↦ (G' s).im) (G'' t).im t := him G' G'' t (h2 t)
      have heq : (fun s ↦ deriv (fun s' ↦ (G s').im) s) = fun s ↦ (G' s).im := by
        ext s; exact (h1_im s).deriv
      rw [heq, h2_im.deriv]
    simp_rw [quadrantHarmonicPoly_eq_im_pow]
    have hu1 : ∀ u : ℝ, HasDerivAt
        (fun u' : ℝ ↦ ((u' : ℂ) + (p.2 : ℂ) * Complex.I) ^ (2 * j))
        ((2 * j : ℂ) * ((u : ℂ) + (p.2 : ℂ) * Complex.I) ^ (2 * j - 1)) u := fun u ↦ by
      have hz : HasDerivAt (fun u' : ℝ ↦ (u' : ℂ) + (p.2 : ℂ) * Complex.I) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((p.2 : ℂ) * Complex.I)
      have hp := hz.pow (2 * j)
      refine hp.congr_deriv ?_; push_cast; ring
    have hu2 : ∀ u : ℝ, HasDerivAt
        (fun u' : ℝ ↦ (2 * j : ℂ) * ((u' : ℂ) + (p.2 : ℂ) * Complex.I) ^ (2 * j - 1))
        ((2 * j : ℂ) * ((2 * j - 1 : ℕ) : ℂ) *
          ((u : ℂ) + (p.2 : ℂ) * Complex.I) ^ (2 * j - 2)) u := fun u ↦ by
      have hz : HasDerivAt (fun u' : ℝ ↦ (u' : ℂ) + (p.2 : ℂ) * Complex.I) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((p.2 : ℂ) * Complex.I)
      have hp := (hz.pow (2 * j - 1)).const_mul (2 * j : ℂ)
      refine hp.congr_deriv ?_
      have hsub : 2 * j - 1 - 1 = 2 * j - 2 := by omega
      rw [hsub]; ring
    have hv1 : ∀ v : ℝ, HasDerivAt
        (fun v' : ℝ ↦ ((p.1 : ℂ) + (v' : ℂ) * Complex.I) ^ (2 * j))
        ((2 * j : ℂ) * Complex.I * ((p.1 : ℂ) + (v : ℂ) * Complex.I) ^ (2 * j - 1)) v := fun v ↦ by
      have hz : HasDerivAt (fun v' : ℝ ↦ (p.1 : ℂ) + (v' : ℂ) * Complex.I) Complex.I v := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I).const_add
          (p.1 : ℂ)
      have hp := hz.pow (2 * j)
      refine hp.congr_deriv ?_; push_cast; ring
    have hv2 : ∀ v : ℝ, HasDerivAt
        (fun v' : ℝ ↦ (2 * j : ℂ) * Complex.I *
          ((p.1 : ℂ) + (v' : ℂ) * Complex.I) ^ (2 * j - 1))
        (-((2 * j : ℂ) * ((2 * j - 1 : ℕ) : ℂ) *
          ((p.1 : ℂ) + (v : ℂ) * Complex.I) ^ (2 * j - 2))) v := fun v ↦ by
      have hz : HasDerivAt (fun v' : ℝ ↦ (p.1 : ℂ) + (v' : ℂ) * Complex.I) Complex.I v := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I).const_add
          (p.1 : ℂ)
      have hp := (hz.pow (2 * j - 1)).const_mul ((2 * j : ℂ) * Complex.I)
      refine hp.congr_deriv ?_
      have hsub : 2 * j - 1 - 1 = 2 * j - 2 := by omega
      rw [hsub]
      calc (2 * j : ℂ) * Complex.I *
            (((2 * j - 1 : ℕ) : ℂ) * ((p.1 : ℂ) + (v : ℂ) * Complex.I) ^ (2 * j - 2) *
              Complex.I)
          = (2 * j : ℂ) * ((2 * j - 1 : ℕ) : ℂ) *
              ((p.1 : ℂ) + (v : ℂ) * Complex.I) ^ (2 * j - 2) * (Complex.I ^ 2) := by ring
        _ = -((2 * j : ℂ) * ((2 * j - 1 : ℕ) : ℂ) *
              ((p.1 : ℂ) + (v : ℂ) * Complex.I) ^ (2 * j - 2)) := by
            rw [Complex.I_sq]; ring
    rw [hd_im _ _ _ p.1 hu1 hu2, hd_im _ _ _ p.2 hv1 hv2, Complex.neg_im, add_neg_cancel]

private lemma quadrantHarmonicPoly_term_integrable (j k : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      ((-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ)) •
        (Real.exp (-(x * p.1 + y * p.2)) •
          (p.1 ^ (2 * j - (2 * k + 1)) * p.2 ^ (2 * k + 1)))) posQuadrant := by
  have h := (quadrantLaplaceIntegrableAt_pow_mul_pow
    (2 * j - (2 * k + 1)) (2 * k + 1) hx hy).smul
    ((-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ))
  rw [quadrantLaplaceIntegrableAt_iff] at h
  refine h.congr_fun (fun p _ ↦ ?_) measurableSet_posQuadrant
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma exp_smul_quadrantHarmonicPoly_eq_sum (j : ℕ) (x y : ℝ) (p : ℝ × ℝ) :
    Real.exp (-(x * p.1 + y * p.2)) • quadrantHarmonicPoly j p =
      ∑ k ∈ Finset.range j,
        ((-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ)) •
          (Real.exp (-(x * p.1 + y * p.2)) •
            (p.1 ^ (2 * j - (2 * k + 1)) * p.2 ^ (2 * k + 1))) := by
  simp only [quadrantHarmonicPoly_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- For all $j \in \mathbb{N}$ and $x, y > 0$, `quadrantHarmonicPoly` of index $j$ is
quadrant-Laplace integrable at $(x, y)$. -/
theorem quadrantLaplaceIntegrableAt_quadrantHarmonicPoly (j : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt (quadrantHarmonicPoly j) x y := by
  rw [quadrantLaplaceIntegrableAt_iff]
  simp_rw [exp_smul_quadrantHarmonicPoly_eq_sum]
  exact integrable_finsetSum _ fun k _ ↦ quadrantHarmonicPoly_term_integrable j k hx hy

/-- Finite-sum representation of the quadrant Laplace transform of `quadrantHarmonicPoly`:
for all $j \in \mathbb{N}$ and $x, y > 0$,
$\mathcal{L}_Q(H_j)(x, y) = (2 j)! \sum_{k=0}^{j-1} (-1)^k y^{-(2 k + 2)} x^{-(2 j - 2 k)}$. -/
theorem quadrantLaplace_quadrantHarmonicPoly_sum (j : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (quadrantHarmonicPoly j) x y =
      ((2 * j).factorial : ℝ) *
        ∑ k ∈ Finset.range j, (-1 : ℝ) ^ k / (y ^ (2 * k + 2) * x ^ (2 * j - 2 * k)) := by
  rw [quadrantLaplace_apply]
  simp_rw [exp_smul_quadrantHarmonicPoly_eq_sum]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k < j := Finset.mem_range.mp hk
    have hle : 2 * k + 1 ≤ 2 * j := by omega
    rw [integral_smul, ← quadrantLaplace_apply,
      quadrantLaplace_pow_mul_pow (2 * j - (2 * k + 1)) (2 * k + 1) hx hy, smul_eq_mul]
    have hfact : ((2 * j).choose (2 * k + 1) : ℝ) *
        (((2 * j - (2 * k + 1)).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) =
        ((2 * j).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      have hcast : ((2 * j).choose (2 * k + 1) : ℝ) *
          ((2 * k + 1).factorial : ℝ) * ((2 * j - (2 * k + 1)).factorial : ℝ) =
          ((2 * j).factorial : ℝ) := by exact_mod_cast hnat
      linarith
    have hexp1 : 2 * j - (2 * k + 1) + 1 = 2 * j - 2 * k := by omega
    rw [hexp1]
    calc (-1 : ℝ) ^ k * ((2 * j).choose (2 * k + 1) : ℝ) *
          (((2 * j - (2 * k + 1)).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) /
            (x ^ (2 * j - 2 * k) * y ^ (2 * k + 2)))
        = ((-1 : ℝ) ^ k * (((2 * j).choose (2 * k + 1) : ℝ) *
            (((2 * j - (2 * k + 1)).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)))) /
            (y ^ (2 * k + 2) * x ^ (2 * j - 2 * k)) := by ring
      _ = ((2 * j).factorial : ℝ) *
          ((-1 : ℝ) ^ k / (y ^ (2 * k + 2) * x ^ (2 * j - 2 * k))) := by
          rw [hfact]; ring
  · intro k _
    exact quadrantHarmonicPoly_term_integrable j k hx hy

/-- Closed-form rational quadrant Laplace transform of `quadrantHarmonicPoly` for $x, y > 0$:
$\mathcal{L}_Q(H_j)(x, y) = (2 j)! \, \frac{(1 / x^2)^j - (-1 / y^2)^j}{x^2 + y^2}$. -/
theorem quadrantLaplace_quadrantHarmonicPoly (j : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (quadrantHarmonicPoly j) x y =
      ((2 * j).factorial : ℝ) *
        (((1 / x ^ 2) ^ j - (-1 / y ^ 2) ^ j) / (x ^ 2 + y ^ 2)) := by
  rw [quadrantLaplace_quadrantHarmonicPoly_sum j hx hy]
  congr 1
  have hxy_ne : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  induction j with
  | zero =>
    simp
  | succ j ihj =>
    rw [Finset.sum_range_succ]
    have hpull : ∑ k ∈ Finset.range j,
          (-1 : ℝ) ^ k / (y ^ (2 * k + 2) * x ^ (2 * (j + 1) - 2 * k)) =
        (1 / x ^ 2) * ∑ k ∈ Finset.range j,
          (-1 : ℝ) ^ k / (y ^ (2 * k + 2) * x ^ (2 * j - 2 * k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k < j := Finset.mem_range.mp hk
      have hexp : 2 * (j + 1) - 2 * k = (2 * j - 2 * k) + 2 := by omega
      rw [hexp, pow_add]
      ring
    have hlast_exp : 2 * (j + 1) - 2 * j = 2 := by omega
    rw [hpull, hlast_exp, ihj]
    have hy_pow : y ^ (2 * j + 2) = (y ^ 2) ^ j * y ^ 2 := by
      rw [← pow_mul, pow_add]
    have hneg_pow : (-1 / y ^ 2) ^ j = (-1 : ℝ) ^ j / (y ^ 2) ^ j := div_pow (-1) (y ^ 2) j
    have hyj_ne : (y ^ 2) ^ j ≠ 0 := pow_ne_zero j hy2_ne
    rw [hy_pow, pow_succ (-1 / y ^ 2) j, pow_succ (1 / x ^ 2) j, hneg_pow]
    field_simp [hxy_ne, hx2_ne, hy2_ne, hyj_ne]
    ring

end QuadrantChebyshevHarmonicLaplace

section QuadrantBiharmonicLaplace

open MeasureTheory Set Filter
open scoped Topology

/-- For all $j \in \mathbb{N}$ and $x, y > 0$, `quadrantBiharmonicPoly` of index $j$ is
quadrant-Laplace integrable at $(x, y)$. -/
theorem quadrantLaplaceIntegrableAt_quadrantBiharmonicPoly (j : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt (quadrantBiharmonicPoly j) x y := by
  have hbase := quadrantLaplaceIntegrableAt_quadrantHarmonicPoly j (half_pos hx) (half_pos hy)
  have h1 := hbase.fst_pow_smul (half_lt_self hx) (half_lt_self hy).le 2
  have h2 := hbase.snd_pow_smul (half_lt_self hx).le (half_lt_self hy) 2
  refine (h1.add h2).congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [quadrantBiharmonicPoly_apply, smul_eq_mul, add_mul]

private lemma hasDerivAt_inv_sq_pow (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (1 / s ^ 2) ^ j)
      (-(2 * (j : ℝ)) * t⁻¹ * (1 / t ^ 2) ^ j) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-2 * t⁻¹ ^ 3) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ 2)
        ((2 : ℝ) * t⁻¹ ^ (2 - 1) * -(t ^ 2)⁻¹) t := (hasDerivAt_inv ht).pow 2
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [inv_pow, one_div])).congr_deriv ?_
    rw [show 2 - 1 = 1 from rfl, pow_one, inv_pow]
    ring
  have hp : HasDerivAt (fun s : ℝ ↦ (1 / s ^ 2) ^ j)
      ((j : ℝ) * (1 / t ^ 2) ^ (j - 1) * (-2 * t⁻¹ ^ 3)) t := h1.pow j
  rcases eq_or_ne j 0 with rfl | hj
  · refine hp.congr_deriv ?_; simp
  · refine hp.congr_deriv ?_
    have hj1 : (1 / t ^ 2) ^ j = (1 / t ^ 2) ^ (j - 1) * (1 / t ^ 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj), pow_succ]
    rw [hj1]
    field_simp [ht]

private lemma deriv_deriv_inv_sq_pow_div_add_sq (j : ℕ) (s c d : ℝ) {t : ℝ}
    (ht : 0 < t) (hd : 0 < d) :
    deriv (fun t' ↦ deriv (fun t'' ↦ (s * (1 / t'' ^ 2) ^ j - c) / (t'' ^ 2 + d)) t') t =
      (s * (2 * (j : ℝ)) * (2 * (j : ℝ) + 1) * t⁻¹ ^ 2 * (1 / t ^ 2) ^ j * (t ^ 2 + d) ^ 2 +
        4 * s * (2 * (j : ℝ)) * (1 / t ^ 2) ^ j * (t ^ 2 + d) +
        (6 * t ^ 2 - 2 * d) * (s * (1 / t ^ 2) ^ j - c)) / (t ^ 2 + d) ^ 3 := by
  let A : ℝ → ℝ := fun u ↦ s * (1 / u ^ 2) ^ j - c
  let A' : ℝ → ℝ := fun u ↦ -(s * (2 * (j : ℝ)) * u⁻¹ * (1 / u ^ 2) ^ j)
  let A'' : ℝ → ℝ := fun u ↦ s * (2 * (j : ℝ)) * (2 * (j : ℝ) + 1) * u⁻¹ ^ 2 * (1 / u ^ 2) ^ j
  let D : ℝ → ℝ := fun u ↦ u ^ 2 + d
  let g₁ : ℝ → ℝ := fun u ↦ (A' u * D u - 2 * u * A u) / D u ^ 2
  have hD_pos : ∀ u : ℝ, 0 < D u := fun u ↦ by dsimp [D]; positivity
  have hD_deriv : ∀ u : ℝ, HasDerivAt D (2 * u) u := fun u ↦ by
    have h : HasDerivAt D ((2 : ℝ) * u ^ (2 - 1) + 0) u :=
      (hasDerivAt_pow 2 u).add (hasDerivAt_const u d)
    exact h.congr_deriv (by ring)
  have hA_deriv : ∀ u : ℝ, 0 < u → HasDerivAt A (A' u) u := fun u hu ↦ by
    have h := ((hasDerivAt_inv_sq_pow j hu.ne').const_mul s).sub (hasDerivAt_const u c)
    refine h.congr_deriv ?_; dsimp [A']; ring
  have hA'_deriv : ∀ u : ℝ, 0 < u → HasDerivAt A' (A'' u) u := fun u hu ↦ by
    have hinv : HasDerivAt Inv.inv (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu.ne'
    have hprod := (hinv.mul (hasDerivAt_inv_sq_pow j hu.ne')).const_mul (-(s * (2 * (j : ℝ))))
    have hfn : A' = fun w ↦ -(s * (2 * (j : ℝ))) * (w⁻¹ * (1 / w ^ 2) ^ j) := by
      ext w; dsimp [A']; ring
    rw [hfn]
    refine hprod.congr_deriv ?_
    dsimp [A'']
    field_simp [hu.ne']
    ring
  have h1 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun w ↦ A w / D w) (g₁ u) u := fun u hu ↦ by
    have hq := (hA_deriv u hu).div (hD_deriv u) (hD_pos u).ne'
    refine hq.congr_deriv ?_; dsimp [g₁]; ring
  have hev : (fun t' ↦ deriv (fun t'' ↦ A t'' / D t'') t') =ᶠ[𝓝 t] g₁ := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (h1 u hu).deriv
  change deriv (fun t' ↦ deriv (fun t'' ↦ A t'' / D t'') t') t = _
  rw [hev.deriv_eq]
  have hD2_t : HasDerivAt (fun u ↦ D u ^ 2) (2 * D t * (2 * t)) t := by
    have hp : HasDerivAt (fun u ↦ D u ^ 2) ((2 : ℝ) * D t ^ (2 - 1) * (2 * t)) t :=
      (hD_deriv t).pow 2
    refine hp.congr_deriv ?_; ring
  have hnum : HasDerivAt (fun u ↦ A' u * D u - 2 * u * A u)
      ((A'' t * D t + A' t * (2 * t)) - (2 * A t + 2 * t * A' t)) t := by
    have hm1 : HasDerivAt (fun u ↦ A' u * D u) (A'' t * D t + A' t * (2 * t)) t :=
      (hA'_deriv t ht).mul (hD_deriv t)
    have hid2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t :=
      ((hasDerivAt_id t).const_mul 2).congr_deriv (mul_one 2)
    have hm2 : HasDerivAt (fun u ↦ (2 * u) * A u) (2 * A t + 2 * t * A' t) t :=
      hid2.mul (hA_deriv t ht)
    exact hm1.sub hm2
  have hg₁_deriv : HasDerivAt g₁
      ((((A'' t * D t + A' t * (2 * t)) - (2 * A t + 2 * t * A' t)) * D t ^ 2 -
        (A' t * D t - 2 * t * A t) * (2 * D t * (2 * t))) / (D t ^ 2) ^ 2) t :=
    hnum.div hD2_t (pow_ne_zero 2 (hD_pos t).ne')
  rw [hg₁_deriv.deriv]
  have hD_ne : D t ≠ 0 := (hD_pos t).ne'
  dsimp only [A, A', A'', D] at hD_ne ⊢
  field_simp [hD_ne, ht.ne']
  ring

/-- Closed-form rational quadrant Laplace transform of `quadrantBiharmonicPoly` for $x, y > 0$. -/
theorem quadrantLaplace_quadrantBiharmonicPoly (j : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    quadrantLaplace (quadrantBiharmonicPoly j) x y =
      ((2 * j).factorial : ℝ) * 2 * (2 * (j : ℝ) + 1) /
        (x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2) ^ 2) *
        (((j : ℝ) + 2) * x ^ 2 * y ^ 2 * ((1 / x ^ 2) ^ j - (-1 / y ^ 2) ^ j) +
          (j : ℝ) * (y ^ 4 * (1 / x ^ 2) ^ j - x ^ 4 * (-1 / y ^ 2) ^ j)) := by
  have h_int := quadrantLaplaceIntegrableAt_quadrantHarmonicPoly j (half_pos hx) (half_pos hy)
  have hfreq := freqLaplacian_quadrantLaplace h_int (half_lt_self hx) (half_lt_self hy)
  have hcongr : quadrantLaplace
      (fun p ↦ (p.1 ^ 2 + p.2 ^ 2) • quadrantHarmonicPoly j p) x y =
      quadrantLaplace (quadrantBiharmonicPoly j) x y :=
    quadrantLaplace_congr (fun p _ ↦ by simp [quadrantBiharmonicPoly_apply]) x y
  rw [← hcongr, ← hfreq]
  set F := ((2 * j).factorial : ℝ)
  have hev_x :
      (fun x' ↦ deriv (fun x'' ↦ quadrantLaplace (quadrantHarmonicPoly j) x'' y) x') =ᶠ[𝓝 x]
      fun x' ↦ F * deriv (fun x'' ↦
        (1 * (1 / x'' ^ 2) ^ j - (-1 / y ^ 2) ^ j) / (x'' ^ 2 + y ^ 2)) x' := by
    filter_upwards [Ioi_mem_nhds hx] with x' hx'
    have hev2 : (fun x'' ↦ quadrantLaplace (quadrantHarmonicPoly j) x'' y) =ᶠ[𝓝 x']
        fun x'' ↦ F * ((1 * (1 / x'' ^ 2) ^ j - (-1 / y ^ 2) ^ j) / (x'' ^ 2 + y ^ 2)) := by
      filter_upwards [Ioi_mem_nhds hx'] with x'' hx''
      rw [quadrantLaplace_quadrantHarmonicPoly j hx'' hy, one_mul]
    rw [hev2.deriv_eq, deriv_const_mul_field]
  have hev_y :
      (fun y' ↦ deriv (fun y'' ↦ quadrantLaplace (quadrantHarmonicPoly j) x y'') y') =ᶠ[𝓝 y]
      fun y' ↦ F * deriv (fun y'' ↦
        ((-((-1 : ℝ) ^ j)) * (1 / y'' ^ 2) ^ j - (-(1 / x ^ 2) ^ j)) /
          (y'' ^ 2 + x ^ 2)) y' := by
    filter_upwards [Ioi_mem_nhds hy] with y' hy'
    have hev2 : (fun y'' ↦ quadrantLaplace (quadrantHarmonicPoly j) x y'') =ᶠ[𝓝 y']
        fun y'' ↦ F * (((-((-1 : ℝ) ^ j)) * (1 / y'' ^ 2) ^ j - (-(1 / x ^ 2) ^ j)) /
          (y'' ^ 2 + x ^ 2)) := by
      filter_upwards [Ioi_mem_nhds hy'] with y'' hy''
      rw [quadrantLaplace_quadrantHarmonicPoly j hx hy'']
      have hneg : (-1 / y'' ^ 2) ^ j = (-1 : ℝ) ^ j * (1 / y'' ^ 2) ^ j := by
        rw [← mul_pow]; congr 1; ring
      rw [hneg, add_comm (x ^ 2) (y'' ^ 2)]
      ring
    rw [hev2.deriv_eq, deriv_const_mul_field]
  rw [hev_x.deriv_eq, deriv_const_mul_field, hev_y.deriv_eq, deriv_const_mul_field,
    deriv_deriv_inv_sq_pow_div_add_sq j 1 ((-1 / y ^ 2) ^ j) (y ^ 2) hx (sq_pos_of_pos hy),
    deriv_deriv_inv_sq_pow_div_add_sq j (-((-1 : ℝ) ^ j)) (-(1 / x ^ 2) ^ j) (x ^ 2) hy
      (sq_pos_of_pos hx)]
  have hneg_y : (-1 / y ^ 2) ^ j = (-1 : ℝ) ^ j * (1 / y ^ 2) ^ j := by
    rw [← mul_pow]; congr 1; ring
  have hxy_ne : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hyx_ne : y ^ 2 + x ^ 2 ≠ 0 := by positivity
  rw [hneg_y, add_comm (y ^ 2) (x ^ 2)]
  field_simp [hx.ne', hy.ne', hxy_ne]
  ring

end QuadrantBiharmonicLaplace
