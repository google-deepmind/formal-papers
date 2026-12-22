module

public import TauCeti.Analysis.Complex.Laurent.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Circular Trapezoidal Quadrature and Spectral Annulus Convergence

This module develops the $N$-point circular trapezoidal quadrature rule for normalized contour
integrals $\frac{1}{2\pi i} \oint_{|\xi - c| = R} f(\xi)\,d\xi$ in any complex vector or Banach
space, establishes exact Laurent-monomial aliasing and geometric convergence on concentric annuli
(Trefethen, *Approximation Theory and Approximation Practice*, Theorem 19.3), and proves uniform
exponential convergence of matrix- and Banach-space-valued Cauchy-kernel quadrature on compact
interior subsets.

## Main declarations

* `Complex.circleTrapezoidalNode`, `Complex.circleTrapezoidalWeight`,
  `Complex.circleTrapezoidalQuad`: equispaced quadrature nodes
  $\xi_j = c + R e^{2\pi i j / N}$, weights $w_j = (R / N) e^{2\pi i j / N}$, and the circular
  trapezoidal quadrature functional $Q_N(f) = \sum_{j=0}^{N-1} w_j \cdot f(\xi_j)$, together with
  linearity, boundedness, and continuous-linear-map commutation lemmas.
* `Complex.sum_exp_two_pi_I_mul_div_eq`: discrete root-of-unity orthogonality
  $\sum_{j=0}^{N-1} e^{2\pi i k j / N} = N \cdot \mathbf{1}_{N \mid k}$.
* `Complex.circleTrapezoidalQuad_sub_zpow`, `Complex.circleTrapezoidalQuad_sub_zpow_smul`: exact
  evaluation and aliasing on Laurent monomials $(\xi - c)^k$.
* `Complex.circleTrapezoidalQuad_sub_inv_sub_integral`,
  `Complex.circleTrapezoidalQuad_sub_pow_pred_sub_integral`: nontrivial exactness witness for
  $(\xi - c)^{-1}$ and exact nonzero aliasing witness $R^N$ for $(\xi - c)^{N-1}$.
* `Complex.hasSum_circleTrapezoidalQuad_sub_integral`: exact Laurent aliasing series for
  $Q_N(f) - \frac{1}{2\pi i} \oint_{C(c, R)} f(\xi)\,d\xi$ in a complex Banach space.
* `Complex.norm_circleTrapezoidalQuad_sub_integral_le`,
  `Complex.norm_circleTrapezoidalQuad_sub_integral_le_complex`,
  `Complex.exists_exp_bound_circleTrapezoidalQuad_sub_integral`: quantitative annulus error bound
  $M \bigl(r_2 / ((r_2 / R)^N - 1) + r_1 / ((R / r_1)^N - 1)\bigr)$ and exponential convergence
  $O(e^{-c_0 N})$.
* `Complex.l2_opNorm_le_sqrt_sum_norm_sq`, `Complex.l2_opNorm_le_card_mul_of_entry_le`,
  `Complex.circleTrapezoidalQuad_matrix_apply`, `Complex.circleIntegral_matrix_apply`,
  `Complex.norm_circleTrapezoidalQuad_sub_integral_matrix_le`: entrywise-to-$\ell^2$-operator-norm
  transfer for complex matrix quadrature.
* `Complex.exists_exp_bound_cauchyTrapezoidalQuad_sub_integral`,
  `Complex.exists_exp_bound_cauchyTrapezoidalQuad_sub_apply`: uniform exponential convergence of
  Cauchy-kernel trapezoidal quadrature and Cauchy-integral function evaluation on compact interior
  subsets in any complex Banach space (including `Matrix n n ℂ` with `Matrix.Norms.L2Operator`).

## References

* Daniel Kressner, Yuqi Liu, Jose E. Roman, Meiyue Shao, Nian Shao, *Linear convergence of
  iterative contour integral-based eigensolvers for nonlinear eigenvalue problems*,
  arXiv:2606.13357 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

/-! ### Circular trapezoidal nodes, weights, and quadrature functional -/

/-- The `j`-th equispaced circular trapezoidal quadrature node
$c + R e^{2\pi i j / N}$ on the circle of center `c` and radius `R`. -/
noncomputable def circleTrapezoidalNode (c : ℂ) (R : ℝ) (N : ℕ) (j : Fin N) : ℂ :=
  c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))

/-- Defining formula for `Complex.circleTrapezoidalNode`. -/
theorem circleTrapezoidalNode_def (c : ℂ) (R : ℝ) (N : ℕ) (j : Fin N) :
    circleTrapezoidalNode c R N j =
      c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) := by rfl

/-- Each circular trapezoidal node is the evaluation of `circleMap c R` at angle $2\pi j / N$. -/
theorem circleTrapezoidalNode_eq_circleMap (c : ℂ) (R : ℝ) (N : ℕ) (j : Fin N) :
    circleTrapezoidalNode c R N j = circleMap c R (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
  rw [circleTrapezoidalNode_def, circleMap]; congr 3; push_cast; ring

/-- Centered displacement of the `j`-th circular trapezoidal node from `c`. -/
@[simp, grind =]
theorem circleTrapezoidalNode_sub_center (c : ℂ) (R : ℝ) (N : ℕ) (j : Fin N) :
    circleTrapezoidalNode c R N j - c =
      (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) := by
  rw [circleTrapezoidalNode_def, add_sub_cancel_left]

/-- Distance from each circular trapezoidal node to the center `c` equals `|R|`. -/
theorem norm_circleTrapezoidalNode_sub (c : ℂ) (R : ℝ) (N : ℕ) (j : Fin N) :
    ‖circleTrapezoidalNode c R N j - c‖ = |R| := by
  rw [circleTrapezoidalNode_eq_circleMap, circleMap_sub_center, norm_circleMap_zero]

/-- For `0 ≤ R`, every circular trapezoidal node lies on `Metric.sphere c R`. -/
theorem circleTrapezoidalNode_mem_sphere {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {N : ℕ} (j : Fin N) :
    circleTrapezoidalNode c R N j ∈ Metric.sphere c R := by
  rw [circleTrapezoidalNode_eq_circleMap]; exact circleMap_mem_sphere c hR _

/-- For `R ≠ 0`, every circular trapezoidal node is distinct from the center `c`. -/
theorem circleTrapezoidalNode_ne_center {c : ℂ} {R : ℝ} (hR : R ≠ 0) {N : ℕ} (j : Fin N) :
    circleTrapezoidalNode c R N j ≠ c := by
  rw [circleTrapezoidalNode_eq_circleMap]; exact circleMap_ne_center hR

/-- The `j`-th circular trapezoidal quadrature weight
$(R / N) e^{2\pi i j / N}$ for approximating $\frac{1}{2\pi i} \oint_{C(c, R)} f(\xi)\,d\xi$. -/
noncomputable def circleTrapezoidalWeight (R : ℝ) (N : ℕ) (j : Fin N) : ℂ :=
  ((R : ℂ) / (N : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))

/-- Defining formula for `Complex.circleTrapezoidalWeight`. -/
theorem circleTrapezoidalWeight_def (R : ℝ) (N : ℕ) (j : Fin N) :
    circleTrapezoidalWeight R N j =
      ((R : ℂ) / (N : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) := by rfl

/-- The `j`-th quadrature weight equals `(circleTrapezoidalNode c R N j - c) / N`. -/
theorem circleTrapezoidalWeight_eq_sub_div (c : ℂ) (R : ℝ) (N : ℕ) (j : Fin N) :
    circleTrapezoidalWeight R N j = (circleTrapezoidalNode c R N j - c) / (N : ℂ) := by
  rw [circleTrapezoidalWeight_def, circleTrapezoidalNode_sub_center]; ring

/-- Modulus of the `j`-th circular trapezoidal quadrature weight. -/
theorem norm_circleTrapezoidalWeight (R : ℝ) (N : ℕ) (j : Fin N) :
    ‖circleTrapezoidalWeight R N j‖ = |R| / (N : ℝ) := by
  rw [circleTrapezoidalWeight_eq_sub_div 0, norm_div, norm_circleTrapezoidalNode_sub,
    Complex.norm_natCast]

section AddCommMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℂ E]

/-- The $N$-point circular trapezoidal quadrature rule approximating the normalized contour
integral $\frac{1}{2\pi i} \oint_{C(c, R)} f(\xi)\,d\xi$. -/
noncomputable def circleTrapezoidalQuad (f : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) : E :=
  ∑ j : Fin N, circleTrapezoidalWeight R N j • f (circleTrapezoidalNode c R N j)

/-- Defining finite-sum formula for `Complex.circleTrapezoidalQuad`. -/
theorem circleTrapezoidalQuad_def (f : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad f c R N =
      ∑ j : Fin N, circleTrapezoidalWeight R N j • f (circleTrapezoidalNode c R N j) := by rfl

@[simp, grind =] theorem circleTrapezoidalQuad_zero_nodes (f : ℂ → E) (c : ℂ) (R : ℝ) :
    circleTrapezoidalQuad f c R 0 = 0 := by simp [circleTrapezoidalQuad_def]

@[simp, grind =] theorem circleTrapezoidalQuad_zero (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun _ ↦ (0 : E)) c R N = 0 := by simp [circleTrapezoidalQuad_def]

@[simp] theorem circleTrapezoidalQuad_add (f g : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ f ξ + g ξ) c R N =
      circleTrapezoidalQuad f c R N + circleTrapezoidalQuad g c R N := by
  simp [circleTrapezoidalQuad_def, Finset.sum_add_distrib]

@[simp] theorem circleTrapezoidalQuad_smul (a : ℂ) (f : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ a • f ξ) c R N = a • circleTrapezoidalQuad f c R N := by
  simp only [circleTrapezoidalQuad_def, Finset.smul_sum, smul_comm _ a]

@[simp] theorem circleTrapezoidalQuad_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → E)
    (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ ∑ i ∈ s, f i ξ) c R N =
      ∑ i ∈ s, circleTrapezoidalQuad (f i) c R N := by
  simp only [circleTrapezoidalQuad_def, Finset.smul_sum]; exact Finset.sum_comm

/-- Scalar-valued quadrature factors out of a constant vector `v`. -/
theorem circleTrapezoidalQuad_smul_const (f : ℂ → ℂ) (v : E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ f ξ • v) c R N = circleTrapezoidalQuad f c R N • v := by
  simp [circleTrapezoidalQuad_def, Finset.sum_smul, smul_smul]

/-- Circular trapezoidal quadrature depends only on the values of `f` on `Metric.sphere c R`. -/
theorem circleTrapezoidalQuad_congr {f g : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hfg : Set.EqOn f g (Metric.sphere c R)) (N : ℕ) :
    circleTrapezoidalQuad f c R N = circleTrapezoidalQuad g c R N :=
  Finset.sum_congr rfl fun j _ ↦ by rw [hfg (circleTrapezoidalNode_mem_sphere hR j)]

/-- Circular trapezoidal quadrature commutes with any `ℂ`-linear map. -/
theorem circleTrapezoidalQuad_comp_linearMap {F : Type*} [AddCommMonoid F] [Module ℂ F]
    (L : E →ₗ[ℂ] F) (f : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ L (f ξ)) c R N = L (circleTrapezoidalQuad f c R N) := by
  simp [circleTrapezoidalQuad_def, map_sum, map_smul]

end AddCommMonoid

section AddCommGroup

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

@[simp] theorem circleTrapezoidalQuad_neg (f : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ -f ξ) c R N = -circleTrapezoidalQuad f c R N := by
  simp [circleTrapezoidalQuad_def]

@[simp] theorem circleTrapezoidalQuad_sub (f g : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ f ξ - g ξ) c R N =
      circleTrapezoidalQuad f c R N - circleTrapezoidalQuad g c R N := by
  simp [circleTrapezoidalQuad_def, smul_sub]

end AddCommGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Circular trapezoidal quadrature commutes with any continuous `ℂ`-linear map. -/
theorem circleTrapezoidalQuad_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) (f : ℂ → E) (c : ℂ) (R : ℝ) (N : ℕ) :
    circleTrapezoidalQuad (fun ξ ↦ L (f ξ)) c R N = L (circleTrapezoidalQuad f c R N) :=
  circleTrapezoidalQuad_comp_linearMap L.toLinearMap f c R N

/-- Uniform norm bound for the circular trapezoidal quadrature rule on `Metric.sphere c R`. -/
theorem norm_circleTrapezoidalQuad_le {f : ℂ → E} {c : ℂ} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hf : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) (N : ℕ) :
    ‖circleTrapezoidalQuad f c R N‖ ≤ R * M := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [circleTrapezoidalQuad_zero_nodes, norm_zero]
    exact mul_nonneg hR hM
  rw [circleTrapezoidalQuad_def]
  calc
    ‖∑ j : Fin N, circleTrapezoidalWeight R N j • f (circleTrapezoidalNode c R N j)‖
        ≤ ∑ j : Fin N, ‖circleTrapezoidalWeight R N j • f (circleTrapezoidalNode c R N j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin N, (R / (N : ℝ)) * M := Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, norm_circleTrapezoidalWeight, abs_of_nonneg hR]
      exact mul_le_mul_of_nonneg_left (hf _ (circleTrapezoidalNode_mem_sphere hR j))
        (div_nonneg hR (Nat.cast_nonneg N))
    _ = R * M := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      field_simp [hN']

end NormedSpace

/-! ### Discrete root-of-unity orthogonality and Laurent monomial exactness -/

/-- **Discrete root-of-unity orthogonality**: for `0 < N` and any integer `k`, the sum of
$e^{2\pi i k j / N}$ over `j : Fin N` equals `N` if `N ∣ k` and `0` otherwise. -/
theorem sum_exp_two_pi_I_mul_div_eq {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hterm : ∀ j : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) = ζ ^ (j : ℕ) :=
    fun j ↦ by rw [← exp_natCast_mul]; congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) N]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  split_ifs with hdvd
  · rcases hdvd with ⟨m, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) * m : ℤ) / (N : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1' : (k : ℂ) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (N : ℂ)) =
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ) by ring, hm]; ring
      have hkm : (k : ℂ) = ((N : ℤ) * m : ℤ) := by
        push_cast; rw [← h1', mul_div_cancel₀ _ hN_ne]
      exact hdvd ⟨m, Int.cast_injective hkm⟩
    have hζ_pow : ζ ^ N = 1 := by
      dsimp only [ζ]; rw [← exp_natCast_mul,
        show (N : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hmul := geom_sum_mul ζ N
    rw [hζ_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- **Exactness and aliasing on scalar Laurent monomials**: for `0 < R`, `0 < N`, and `k : ℤ`,
the circular trapezoidal quadrature rule integrates $(\xi - c)^k$ to $R^{k+1}$ when $N \mid k + 1$
and to $0$ otherwise. -/
theorem circleTrapezoidalQuad_sub_zpow (c : ℂ) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (k : ℤ) :
    circleTrapezoidalQuad (fun ξ ↦ (ξ - c) ^ k) c R N =
      if (N : ℤ) ∣ (k + 1) then (R : ℂ) ^ (k + 1) else 0 := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [circleTrapezoidalQuad_def]
  have hterm : ∀ j : Fin N,
      circleTrapezoidalWeight R N j • (circleTrapezoidalNode c R N j - c) ^ k =
        ((R : ℂ) ^ (k + 1) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) := by
    intro j
    rw [smul_eq_mul, circleTrapezoidalWeight_def, circleTrapezoidalNode_sub_center,
      mul_zpow, ← exp_intCast_mul]
    have hRpow : (R : ℂ) * (R : ℂ) ^ k = (R : ℂ) ^ (k + 1) := by
      rw [zpow_add_one₀ hR_ne, mul_comm]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) *
          Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hRpow, ← hexp]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_I_mul_div_eq hN (k + 1)]
  split_ifs
  · exact div_mul_cancel₀ _ hN_ne
  · rw [mul_zero]

/-- **Exactness and aliasing on vector-valued Laurent monomials** $(\xi - c)^k \cdot v$. -/
theorem circleTrapezoidalQuad_sub_zpow_smul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (v : E) (c : ℂ) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    circleTrapezoidalQuad (fun ξ ↦ (ξ - c) ^ k • v) c R N =
      if (N : ℤ) ∣ (k + 1) then (R : ℂ) ^ (k + 1) • v else 0 := by
  rw [circleTrapezoidalQuad_smul_const, circleTrapezoidalQuad_sub_zpow c hR hN k]
  split_ifs <;> simp

/-- Exactness witness: the circular trapezoidal rule integrates $(\xi - c)^{-1}$ with zero error
for every `R > 0` and `N ≥ 1`. -/
theorem circleTrapezoidalQuad_sub_inv_sub_integral (c : ℂ) {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) :
    circleTrapezoidalQuad (fun ξ ↦ (ξ - c)⁻¹) c R N -
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), (z - c)⁻¹) = 0 := by
  have hq : circleTrapezoidalQuad (fun ξ ↦ (ξ - c)⁻¹) c R N = 1 := by
    simpa [zpow_neg_one] using circleTrapezoidalQuad_sub_zpow c hR hN (-1)
  have hi : (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), (z - c)⁻¹) = 1 := by
    rw [circleIntegral.integral_sub_center_inv c hR.ne', inv_mul_cancel₀]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hq, hi, sub_self]

/-- Nonzero aliasing witness: for `R > 0` and `N ≥ 1`, the circular trapezoidal quadrature error on
$(\xi - c)^{N - 1}$ is exactly $R^N \ne 0$. -/
theorem circleTrapezoidalQuad_sub_pow_pred_sub_integral (c : ℂ) {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) :
    circleTrapezoidalQuad (fun ξ ↦ (ξ - c) ^ (N - 1)) c R N -
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), (z - c) ^ (N - 1)) = (R : ℂ) ^ N := by
  have hcast : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := by omega
  have hq : circleTrapezoidalQuad (fun ξ ↦ (ξ - c) ^ (N - 1)) c R N = (R : ℂ) ^ N := by
    simpa [zpow_natCast, hcast] using circleTrapezoidalQuad_sub_zpow c hR hN ((N - 1 : ℕ) : ℤ)
  have hne : ((N - 1 : ℕ) : ℤ) ≠ -1 := by omega
  have hi : (∮ z in C(c, R), (z - c) ^ (N - 1)) = 0 := by
    simpa [zpow_natCast] using circleIntegral.integral_sub_zpow_of_ne hne c c R
  rw [hq, hi, mul_zero, sub_zero]

/-! ### Exact aliasing series and exponential convergence on an annulus -/

section AnnulusConvergence

private lemma circleLaurentCoeff_neg_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (R : ℝ) :
    TauCeti.circleLaurentCoeff f c R (-1) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), f z := by
  rw [TauCeti.circleLaurentCoeff_def]; simp

private lemma geom_tail_ratio_eq {a b : ℝ} {N : ℕ} (ha : 0 < a) (hab : a < b) (hN : 1 ≤ N) :
    ((a / b) ^ N) * (1 - (a / b) ^ N)⁻¹ = ((b / a) ^ N - 1)⁻¹ := by
  have hb : 0 < b := ha.trans hab
  have hq_pos : 0 < (a / b) ^ N := pow_pos (div_pos ha hb) N
  have hq_lt : (a / b) ^ N < 1 :=
    pow_lt_one₀ (div_nonneg ha.le hb.le) ((div_lt_one hb).mpr hab) (by omega)
  have h1 : (1 : ℝ) - (a / b) ^ N ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
  have h2 : (b / a) ^ N - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ ((one_lt_div ha).mpr hab) (by omega)).ne'
  rw [show (b / a) ^ N = ((a / b) ^ N)⁻¹ by rw [← inv_pow, inv_div]]
  field_simp [hq_pos.ne', h1, h2]

private lemma inv_pow_sub_one_le_exp {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    (α ^ N - 1)⁻¹ ≤ (α / (α - 1)) * Real.exp (-Real.log α * (N : ℝ)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hpow_gt : 1 < α ^ N := one_lt_pow₀ hα (by omega)
  have hpow_sub : 0 < α ^ N - 1 := sub_pos.mpr hpow_gt
  have hpow_pos : 0 < α ^ N := zero_lt_one.trans hpow_gt
  have hexp : Real.exp (-Real.log α * (N : ℝ)) = (α ^ N)⁻¹ := by
    rw [show -Real.log α * (N : ℝ) = -((N : ℝ) * Real.log α) by ring, Real.exp_neg,
      Real.exp_natCast_mul, Real.exp_log hα_pos]
  rw [hexp, mul_comm (α / (α - 1)), div_eq_mul_inv, ← mul_assoc, inv_le_iff_one_le_mul₀ hpow_sub]
  have hle : α ≤ α ^ N := le_self_pow₀ hα.le (by omega)
  have hden : 0 < α ^ N * (α - 1) := mul_pos hpow_pos hα_sub
  calc
    (1 : ℝ) = (α ^ N * (α - 1)) / (α ^ N * (α - 1)) := (div_self hden.ne').symm
    _ ≤ (α * (α ^ N - 1)) / (α ^ N * (α - 1)) :=
      div_le_div_of_nonneg_right (by nlinarith) hden.le
    _ = (α ^ N)⁻¹ * α * (α - 1)⁻¹ * (α ^ N - 1) := by field_simp [hpow_pos.ne', hα_sub.ne']

private lemma annulus_geom_bound_le_exp {r₁ R r₂ M : ℝ} {N : ℕ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hRr₂ : R < r₂) (hM : 0 ≤ M) (hN : 1 ≤ N) :
    M * (r₂ / ((r₂ / R) ^ N - 1) + r₁ / ((R / r₁) ^ N - 1)) ≤
      (M + 1) * (r₂ + r₁) *
        (min (r₂ / R) (R / r₁) / (min (r₂ / R) (R / r₁) - 1)) *
        Real.exp (-Real.log (min (r₂ / R) (R / r₁)) * (N : ℝ)) := by
  have hR : 0 < R := hr₁.trans hr₁R
  have hr₂ : 0 < r₂ := hR.trans hRr₂
  let α : ℝ := min (r₂ / R) (R / r₁)
  have hα : 1 < α := lt_min ((one_lt_div hR).mpr hRr₂) ((one_lt_div hr₁).mpr hr₁R)
  have hpow_α : 0 < α ^ N - 1 := sub_pos.mpr (one_lt_pow₀ hα (by omega))
  have hdiv₂ : r₂ / ((r₂ / R) ^ N - 1) ≤ r₂ / (α ^ N - 1) :=
    div_le_div_of_nonneg_left hr₂.le hpow_α (by gcongr; exact min_le_left _ _)
  have hdiv₁ : r₁ / ((R / r₁) ^ N - 1) ≤ r₁ / (α ^ N - 1) :=
    div_le_div_of_nonneg_left hr₁.le hpow_α (by gcongr; exact min_le_right _ _)
  calc
    M * (r₂ / ((r₂ / R) ^ N - 1) + r₁ / ((R / r₁) ^ N - 1))
        ≤ M * (r₂ / (α ^ N - 1) + r₁ / (α ^ N - 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiv₂ hdiv₁) hM
    _ = M * (r₂ + r₁) * (α ^ N - 1)⁻¹ := by rw [← add_div, div_eq_mul_inv]; ring
    _ ≤ (M + 1) * (r₂ + r₁) * (α ^ N - 1)⁻¹ := by gcongr; linarith
    _ ≤ (M + 1) * (r₂ + r₁) * ((α / (α - 1)) * Real.exp (-Real.log α * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (inv_pow_sub_one_le_exp hα hN) (by positivity)
    _ = (M + 1) * (r₂ + r₁) * (α / (α - 1)) * Real.exp (-Real.log α * (N : ℝ)) := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Exact circular trapezoidal aliasing series on an annulus**: if `f : ℂ → E` is continuous on
the closed annulus `Metric.closedBall c r₂ \ Metric.ball c r₁` (`0 < r₁ < R < r₂`) and
complex-differentiable on its open interior, then the quadrature error equals the doubly infinite
sum of aliased Laurent terms at indices $k = \pm (p + 1) N - 1$. -/
theorem hasSum_circleTrapezoidalQuad_sub_integral
    {f : ℂ → E} {c : ℂ} {r₁ R r₂ : ℝ} {N : ℕ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hRr₂ : R < r₂) (hN : 0 < N)
    (hc : ContinuousOn f (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hd : DifferentiableOn ℂ f (Metric.ball c r₂ \ Metric.closedBall c r₁)) :
    HasSum
      (fun p : ℕ ↦
        (R : ℂ) ^ ((p + 1) * N) •
          TauCeti.circleLaurentCoeff f c R (((p + 1) * N : ℕ) - 1 : ℤ) +
        (R : ℂ) ^ (-(((p + 1) * N : ℕ) : ℤ)) •
          TauCeti.circleLaurentCoeff f c R (-(((p + 1) * N : ℕ) : ℤ) - 1))
      (circleTrapezoidalQuad f c R N -
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), f z) := by
  have hR : 0 < R := hr₁.trans hr₁R
  have hopen : IsOpen (Metric.ball c r₂ \ Metric.closedBall c r₁) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hd_at : ∀ z ∈ (Metric.ball c r₂ \ Metric.closedBall c r₁) \ (∅ : Set ℂ),
      DifferentiableAt ℂ f z := fun z hz ↦ (hd z hz.1).differentiableAt (hopen.mem_nhds hz.1)
  let a : ℤ → E := TauCeti.circleLaurentCoeff f c R
  have hnode_hasSum : ∀ j : Fin N,
      HasSum (fun k : ℤ ↦ circleTrapezoidalWeight R N j •
        ((circleTrapezoidalNode c R N j - c) ^ k • a k))
        (circleTrapezoidalWeight R N j • f (circleTrapezoidalNode c R N j)) := by
    intro j
    have hdist : dist (circleTrapezoidalNode c R N j) c = R :=
      Metric.mem_sphere.mp (circleTrapezoidalNode_mem_sphere hR.le j)
    have hmem : circleTrapezoidalNode c R N j ∈ Metric.ball c r₂ \ Metric.closedBall c r₁ :=
      ⟨by simpa [Metric.mem_ball, hdist] using hRr₂,
        by simpa [Metric.mem_closedBall, hdist] using hr₁R⟩
    exact (TauCeti.hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
      hR hr₁R.le hRr₂.le Set.countable_empty hmem.1 (fun _ ↦ by rw [hdist]; exact hr₁R)
      hc hd_at).const_smul _
  have hquad_hasSum : HasSum
      (fun k : ℤ ↦ if (N : ℤ) ∣ (k + 1) then (R : ℂ) ^ (k + 1) • a k else 0)
      (circleTrapezoidalQuad f c R N) := by
    have hsum := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ hnode_hasSum j
    refine hsum.congr_fun fun k ↦ ?_
    simpa only [circleTrapezoidalQuad_def] using
      (circleTrapezoidalQuad_sub_zpow_smul (a k) c hR hN k).symm
  let φ : ℤ → ℤ := fun m ↦ m * (N : ℤ) - 1
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') (by dsimp [φ] at h; linarith)
  have hφ_zero : ∀ k : ℤ, k ∉ Set.range φ →
      (if (N : ℤ) ∣ (k + 1) then (R : ℂ) ^ (k + 1) • a k else 0) = 0 := fun k hk ↦
    ite_eq_right fun ⟨m, hm⟩ ↦ hk ⟨m, by dsimp [φ]; linarith⟩
  have hcomp_hasSum : HasSum
      (fun m : ℤ ↦ (R : ℂ) ^ (m * (N : ℤ)) • a (m * (N : ℤ) - 1))
      (circleTrapezoidalQuad f c R N) := by
    refine ((hφ_inj.hasSum_iff hφ_zero).mpr hquad_hasSum).congr_fun fun m ↦ ?_
    have hk : φ m + 1 = m * (N : ℤ) := by dsimp [φ]; ring
    simp only [Function.comp_apply, hk, dvd_mul_left, ↓reduceIte, φ]
  have hnat_summable : Summable (fun m : ℕ ↦ (R : ℂ) ^ ((m : ℤ) * (N : ℤ)) •
      a ((m : ℤ) * (N : ℤ) - 1)) :=
    hcomp_hasSum.summable.comp_injective Int.ofNat_injective
  have hneg_summable : Summable (fun p : ℕ ↦ (R : ℂ) ^ ((-((p : ℤ) + 1)) * (N : ℤ)) •
      a ((-((p : ℤ) + 1)) * (N : ℤ) - 1)) :=
    hcomp_hasSum.summable.comp_injective fun _ _ h ↦ Int.ofNat.inj (add_right_cancel (neg_inj.mp h))
  have hsplit :
      (∑' m : ℕ, (R : ℂ) ^ ((m : ℤ) * (N : ℤ)) • a ((m : ℤ) * (N : ℤ) - 1)) +
        (∑' p : ℕ, (R : ℂ) ^ ((-((p : ℤ) + 1)) * (N : ℤ)) •
          a ((-((p : ℤ) + 1)) * (N : ℤ) - 1)) =
      circleTrapezoidalQuad f c R N :=
    (hnat_summable.hasSum.of_nat_of_neg_add_one hneg_summable.hasSum).unique hcomp_hasSum
  have hpos_hasSum : HasSum
      (fun p : ℕ ↦ (R : ℂ) ^ ((p + 1) * N) • a (((p + 1) * N : ℕ) - 1 : ℤ))
      ((∑' m : ℕ, (R : ℂ) ^ ((m : ℤ) * (N : ℤ)) • a ((m : ℤ) * (N : ℤ) - 1)) - a (-1)) := by
    have hshift := (hasSum_nat_add_iff' (f := fun m : ℕ ↦
      (R : ℂ) ^ ((m : ℤ) * (N : ℤ)) • a ((m : ℤ) * (N : ℤ) - 1)) 1).mpr hnat_summable.hasSum
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zpow_zero, one_smul,
      zero_sub] at hshift
    refine hshift.congr_fun fun p ↦ ?_
    rw [show (((p + 1 : ℕ) : ℤ) * (N : ℤ)) = (((p + 1) * N : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have hneg_hasSum : HasSum
      (fun p : ℕ ↦ (R : ℂ) ^ (-(((p + 1) * N : ℕ) : ℤ)) •
        a (-(((p + 1) * N : ℕ) : ℤ) - 1))
      (∑' p : ℕ, (R : ℂ) ^ ((-((p : ℤ) + 1)) * (N : ℤ)) •
        a ((-((p : ℤ) + 1)) * (N : ℤ) - 1)) :=
    hneg_summable.hasSum.congr_fun fun p ↦ by
      rw [show (-((p : ℤ) + 1)) * (N : ℤ) = -(((p + 1) * N : ℕ) : ℤ) by push_cast; ring]
  have htarget :
      ((∑' m : ℕ, (R : ℂ) ^ ((m : ℤ) * (N : ℤ)) • a ((m : ℤ) * (N : ℤ) - 1)) - a (-1)) +
        (∑' p : ℕ, (R : ℂ) ^ ((-((p : ℤ) + 1)) * (N : ℤ)) •
          a ((-((p : ℤ) + 1)) * (N : ℤ) - 1)) =
      circleTrapezoidalQuad f c R N -
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), f z := by
    rw [sub_add_eq_add_sub, hsplit, ← circleLaurentCoeff_neg_one_eq]
  simpa only [htarget] using hpos_hasSum.add hneg_hasSum

/-- **Quantitative annulus error bound for circular trapezoidal quadrature** (Trefethen,
Theorem 19.3, Banach-space form): if `f : ℂ → E` is continuous on the closed annulus
`Metric.closedBall c r₂ \ Metric.ball c r₁` (`0 < r₁ < R < r₂`), holomorphic on its interior, and
bounded by `M` on the two boundary circles, then for every `N ≥ 1`,
$$\|Q_N(f) - \tfrac{1}{2\pi i} \oint_{C(c, R)} f(\xi)\,d\xi\| \le
  M \left(\frac{r_2}{(r_2 / R)^N - 1} + \frac{r_1}{(R / r_1)^N - 1}\right).$$ -/
theorem norm_circleTrapezoidalQuad_sub_integral_le
    {f : ℂ → E} {c : ℂ} {r₁ R r₂ M : ℝ} {N : ℕ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hRr₂ : R < r₂) (hN : 1 ≤ N)
    (hc : ContinuousOn f (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hd : DifferentiableOn ℂ f (Metric.ball c r₂ \ Metric.closedBall c r₁))
    (hM₁ : ∀ z ∈ Metric.sphere c r₁, ‖f z‖ ≤ M)
    (hM₂ : ∀ z ∈ Metric.sphere c r₂, ‖f z‖ ≤ M) :
    ‖circleTrapezoidalQuad f c R N -
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), f z‖ ≤
      M * (r₂ / ((r₂ / R) ^ N - 1) + r₁ / ((R / r₁) ^ N - 1)) := by
  have hR : 0 < R := hr₁.trans hr₁R
  have hr₂ : 0 < r₂ := hR.trans hRr₂
  have hopen : IsOpen (Metric.ball c r₂ \ Metric.closedBall c r₁) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hd_at : ∀ z ∈ (Metric.ball c r₂ \ Metric.closedBall c r₁) \ (∅ : Set ℂ),
      DifferentiableAt ℂ f z := fun z hz ↦ (hd z hz.1).differentiableAt (hopen.mem_nhds hz.1)
  have hcoeff_r₂ : ∀ k : ℤ,
      TauCeti.circleLaurentCoeff f c R k = TauCeti.circleLaurentCoeff f c r₂ k := fun k ↦
    (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      hR hRr₂.le Set.countable_empty
      (hc.mono fun z hz ↦ ⟨hz.1, fun h ↦ hz.2 (Metric.ball_subset_ball hr₁R.le h)⟩)
      (fun z hz ↦ hd_at z ⟨⟨hz.1.1, fun h ↦ hz.1.2 (Metric.closedBall_subset_closedBall hr₁R.le h)⟩,
        hz.2⟩) k).symm
  have hcoeff_r₁ : ∀ k : ℤ,
      TauCeti.circleLaurentCoeff f c R k = TauCeti.circleLaurentCoeff f c r₁ k := fun k ↦
    TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      hr₁ hr₁R.le Set.countable_empty
      (hc.mono fun z hz ↦ ⟨Metric.closedBall_subset_closedBall hRr₂.le hz.1, hz.2⟩)
      (fun z hz ↦ hd_at z ⟨⟨Metric.ball_subset_ball hRr₂.le hz.1.1, hz.1.2⟩, hz.2⟩) k
  let q₂ : ℝ := (R / r₂) ^ N
  let q₁ : ℝ := (r₁ / R) ^ N
  have hq₂_nonneg : 0 ≤ q₂ := pow_nonneg (div_nonneg hR.le hr₂.le) N
  have hq₂_lt : q₂ < 1 :=
    pow_lt_one₀ (div_nonneg hR.le hr₂.le) ((div_lt_one hr₂).mpr hRr₂) (by omega)
  have hq₁_nonneg : 0 ≤ q₁ := pow_nonneg (div_nonneg hr₁.le hR.le) N
  have hq₁_lt : q₁ < 1 :=
    pow_lt_one₀ (div_nonneg hr₁.le hR.le) ((div_lt_one hR).mpr hr₁R) (by omega)
  have hbound : ∀ p : ℕ,
      ‖(R : ℂ) ^ ((p + 1) * N) •
          TauCeti.circleLaurentCoeff f c R (((p + 1) * N : ℕ) - 1 : ℤ) +
        (R : ℂ) ^ (-(((p + 1) * N : ℕ) : ℤ)) •
          TauCeti.circleLaurentCoeff f c R (-(((p + 1) * N : ℕ) : ℤ) - 1)‖ ≤
        M * r₂ * q₂ * q₂ ^ p + M * r₁ * q₁ * q₁ ^ p := by
    intro p
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, hcoeff_r₂]
      refine (mul_le_mul_of_nonneg_left (TauCeti.norm_circleLaurentCoeff_le hr₂.le hM₂ _)
        (pow_nonneg hR.le _)).trans_eq ?_
      rw [show -((((p + 1) * N : ℕ) : ℤ) - 1) = (1 : ℤ) - (((p + 1) * N : ℕ) : ℤ) by ring,
        zpow_sub₀ hr₂.ne', zpow_one, zpow_natCast, mul_assoc (M * r₂), ← pow_succ']
      dsimp only [q₂]; rw [← pow_mul, mul_comm N (p + 1), div_pow]; ring
    · rw [norm_smul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hR.le, hcoeff_r₁]
      refine (mul_le_mul_of_nonneg_left (TauCeti.norm_circleLaurentCoeff_le hr₁.le hM₁ _)
        (zpow_nonneg hR.le _)).trans_eq ?_
      rw [show -(-(((p + 1) * N : ℕ) : ℤ) - 1) = ((((p + 1) * N : ℕ) + 1 : ℕ) : ℤ) by
          push_cast; ring,
        zpow_neg, zpow_natCast, zpow_natCast, pow_succ, mul_assoc (M * r₁), ← pow_succ']
      dsimp only [q₁]; rw [← pow_mul, mul_comm N (p + 1), div_pow, div_eq_mul_inv]; ring
  have hmaj_hasSum : HasSum (fun p : ℕ ↦ M * r₂ * q₂ * q₂ ^ p + M * r₁ * q₁ * q₁ ^ p)
      (M * (r₂ / ((r₂ / R) ^ N - 1) + r₁ / ((R / r₁) ^ N - 1))) := by
    have hsum := ((hasSum_geometric_of_lt_one hq₂_nonneg hq₂_lt).mul_left (M * r₂ * q₂)).add
      ((hasSum_geometric_of_lt_one hq₁_nonneg hq₁_lt).mul_left (M * r₁ * q₁))
    have hrhs : M * r₂ * q₂ * (1 - q₂)⁻¹ + M * r₁ * q₁ * (1 - q₁)⁻¹ =
        M * (r₂ / ((r₂ / R) ^ N - 1) + r₁ / ((R / r₁) ^ N - 1)) := by
      rw [mul_assoc (M * r₂), geom_tail_ratio_eq hR hRr₂ hN,
        mul_assoc (M * r₁), geom_tail_ratio_eq hr₁ hr₁R hN]
      simp only [div_eq_mul_inv]; ring
    rwa [hrhs] at hsum
  have halias :=
    hasSum_circleTrapezoidalQuad_sub_integral hr₁ hr₁R hRr₂ (Nat.succ_le_iff.mp hN) hc hd
  have hnorm_sum : Summable (fun p : ℕ ↦
      ‖(R : ℂ) ^ ((p + 1) * N) •
          TauCeti.circleLaurentCoeff f c R (((p + 1) * N : ℕ) - 1 : ℤ) +
        (R : ℂ) ^ (-(((p + 1) * N : ℕ) : ℤ)) •
          TauCeti.circleLaurentCoeff f c R (-(((p + 1) * N : ℕ) : ℤ) - 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hmaj_hasSum.summable
  rw [← halias.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hasSum_le hbound hnorm_sum.hasSum hmaj_hasSum)

/-- Scalar `ℂ`-valued version of `Complex.norm_circleTrapezoidalQuad_sub_integral_le`. -/
theorem norm_circleTrapezoidalQuad_sub_integral_le_complex
    {f : ℂ → ℂ} {c : ℂ} {r₁ R r₂ M : ℝ} {N : ℕ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hRr₂ : R < r₂) (hN : 1 ≤ N)
    (hc : ContinuousOn f (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hd : DifferentiableOn ℂ f (Metric.ball c r₂ \ Metric.closedBall c r₁))
    (hM₁ : ∀ z ∈ Metric.sphere c r₁, ‖f z‖ ≤ M)
    (hM₂ : ∀ z ∈ Metric.sphere c r₂, ‖f z‖ ≤ M) :
    ‖circleTrapezoidalQuad f c R N - (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z)‖ ≤
      M * (r₂ / ((r₂ / R) ^ N - 1) + r₁ / ((R / r₁) ^ N - 1)) := by
  simpa only [smul_eq_mul] using
    norm_circleTrapezoidalQuad_sub_integral_le hr₁ hr₁R hRr₂ hN hc hd hM₁ hM₂

/-- **Exponential convergence of circular trapezoidal quadrature on an annulus**: under the
hypotheses of `Complex.norm_circleTrapezoidalQuad_sub_integral_le`, there exist positive constants
`C > 0` and `c₀ > 0` such that the quadrature error is at most `C * Real.exp (-c₀ * N)` for all
`N ≥ 1`. -/
theorem exists_exp_bound_circleTrapezoidalQuad_sub_integral
    {f : ℂ → E} {c : ℂ} {r₁ R r₂ M : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hRr₂ : R < r₂)
    (hc : ContinuousOn f (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hd : DifferentiableOn ℂ f (Metric.ball c r₂ \ Metric.closedBall c r₁))
    (hM₁ : ∀ z ∈ Metric.sphere c r₁, ‖f z‖ ≤ M)
    (hM₂ : ∀ z ∈ Metric.sphere c r₂, ‖f z‖ ≤ M) :
    ∃ C > 0, ∃ c₀ > 0, ∀ N ≥ 1,
      ‖circleTrapezoidalQuad f c R N -
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), f z‖ ≤
        C * Real.exp (-c₀ * (N : ℝ)) := by
  have hR : 0 < R := hr₁.trans hr₁R
  have hr₂ : 0 < r₂ := hR.trans hRr₂
  have hM_nonneg : 0 ≤ M := by
    have hmem : c + (r₂ : ℂ) ∈ Metric.sphere c r₂ := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr₂.le]
    exact (norm_nonneg _).trans (hM₂ _ hmem)
  let α : ℝ := min (r₂ / R) (R / r₁)
  have hα : 1 < α := lt_min ((one_lt_div hR).mpr hRr₂) ((one_lt_div hr₁).mpr hr₁R)
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hα_pos : 0 < α := zero_lt_one.trans hα
  refine ⟨(M + 1) * (r₂ + r₁) * (α / (α - 1)), by positivity, Real.log α, Real.log_pos hα,
    fun N hN ↦ (norm_circleTrapezoidalQuad_sub_integral_le hr₁ hr₁R hRr₂ hN hc hd hM₁ hM₂).trans
      (annulus_geom_bound_le_exp hr₁ hr₁R hRr₂ hM_nonneg hN)⟩

end AnnulusConvergence

/-! ### Entrywise-to-`L2Operator` matrix lift -/

section MatrixLift

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of a complex matrix is bounded above by its Frobenius norm
$\sqrt{\sum_{i, j} \|A_{i, j}\|^2}$. -/
theorem l2_opNorm_le_sqrt_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖A‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq :
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap) A x‖ ^ 2 ≤
        (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap) A x).ofLp i = ∑ j : n, A i j * x.ofLp j := rfl
    rw [hi]
    calc
      ‖∑ j : n, A i j * x.ofLp j‖ ^ 2
          ≤ (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
        have h1 : ‖∑ j : n, A i j * x.ofLp j‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by
          simpa only [norm_mul] using
            norm_sum_le (Finset.univ : Finset n) (fun j ↦ A i j * x.ofLp j)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- If every entry of a square complex matrix `A : Matrix n n ℂ` has norm at most `B` (`0 ≤ B`),
then its `ℓ²` operator norm is at most `Fintype.card n * B`. -/
theorem l2_opNorm_le_card_mul_of_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A‖ ≤ (Fintype.card n : ℝ) * B := by
  refine (l2_opNorm_le_sqrt_sum_norm_sq A).trans ?_
  calc
    Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2)
        ≤ Real.sqrt (∑ _i : n, ∑ _j : n, B ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2)
    _ = Real.sqrt (((Fintype.card n : ℝ) * B) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1; ring
    _ = (Fintype.card n : ℝ) * B :=
      Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hB)

/-- Entrywise evaluation of circular trapezoidal quadrature on a matrix-valued function. -/
theorem circleTrapezoidalQuad_matrix_apply {m n : Type*} (f : ℂ → Matrix m n ℂ)
    (c : ℂ) (R : ℝ) (N : ℕ) (i : m) (j : n) :
    circleTrapezoidalQuad f c R N i j =
      circleTrapezoidalQuad (fun ξ ↦ f ξ i j) c R N := by
  let L : Matrix m n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (circleTrapezoidalQuad_comp_linearMap L f c R N).symm

/-- Entrywise evaluation of a circle integral of a matrix-valued function (equipped with the
`ℓ²` operator norm). -/
theorem circleIntegral_matrix_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {f : ℂ → Matrix m n ℂ} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) (i : m) (j : n) :
    (∮ z in C(c, R), f z) i j = ∮ z in C(c, R), f z i j := by
  let L₀ : Matrix m n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : Matrix m n ℂ →L[ℂ] ℂ :=
    L₀.mkContinuous 1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm A i j
  change L (∮ z in C(c, R), f z) = ∮ z in C(c, R), L (f z)
  rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

/-- **Entrywise-to-`L2Operator` quadrature error transfer**: for a circle-integrable
matrix-valued function `f : ℂ → Matrix n n ℂ`, a uniform entrywise quadrature error bound `B`
yields an `ℓ²`-operator-norm quadrature error bound of `Fintype.card n * B`. -/
theorem norm_circleTrapezoidalQuad_sub_integral_matrix_le {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℂ → Matrix n n ℂ} {c : ℂ} {R B : ℝ} {N : ℕ}
    (hf : CircleIntegrable f c R) (hB : 0 ≤ B)
    (h : ∀ i j, ‖circleTrapezoidalQuad (fun ξ ↦ f ξ i j) c R N -
        (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z i j)‖ ≤ B) :
    ‖circleTrapezoidalQuad f c R N -
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), f z‖ ≤
      (Fintype.card n : ℝ) * B := by
  refine l2_opNorm_le_card_mul_of_entry_le hB fun i j ↦ ?_
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    circleTrapezoidalQuad_matrix_apply, circleIntegral_matrix_apply hf] using h i j

end MatrixLift

/-! ### Uniform Cauchy-kernel quadrature convergence on compact interior subsets -/

section CauchyKernelQuadrature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Uniform exponential convergence of Cauchy-kernel circular trapezoidal quadrature**: if
`G : ℂ → E` is continuous on the closed annulus `Metric.closedBall c r₂ \ Metric.ball c r₁`
(`0 < r₁ < R < r₂`) and holomorphic on its interior, and `K ⊆ Metric.ball c r₁` is compact, then
there exist constants `C > 0`, `c₀ > 0` independent of `N` and `ρ ∈ K` such that the circular
trapezoidal error for $\xi \mapsto (\xi - \rho)^{-1} G(\xi)$ on `C(c, R)` is at most
`C * Real.exp (-c₀ * N)` for all `N ≥ 1` and `ρ ∈ K`. -/
theorem exists_exp_bound_cauchyTrapezoidalQuad_sub_integral
    {G : ℂ → E} {c : ℂ} {r₁ R r₂ : ℝ} {K : Set ℂ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hRr₂ : R < r₂)
    (hGc : ContinuousOn G (Metric.closedBall c r₂ \ Metric.ball c r₁))
    (hGd : DifferentiableOn ℂ G (Metric.ball c r₂ \ Metric.closedBall c r₁))
    (hK : IsCompact K) (hKsub : K ⊆ Metric.ball c r₁) :
    ∃ C > 0, ∃ c₀ > 0, ∀ N ≥ 1, ∀ ρ ∈ K,
      ‖circleTrapezoidalQuad (fun ξ ↦ (ξ - ρ)⁻¹ • G ξ) c R N -
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ξ in C(c, R), (ξ - ρ)⁻¹ • G ξ‖ ≤
        C * Real.exp (-c₀ * (N : ℝ)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ hρ ↦ hρ.elim⟩
  have hR : 0 < R := hr₁.trans hr₁R
  have hr₂ : 0 < r₂ := hR.trans hRr₂
  obtain ⟨ρ₀, hρ₀K, hρ₀_max⟩ :=
    hK.exists_isMaxOn hKne (continuous_id.dist continuous_const).continuousOn
  let R₀ : ℝ := dist ρ₀ c
  have hgap : 0 < r₁ - R₀ := sub_pos.mpr (Metric.mem_ball.mp (hKsub hρ₀K))
  let A : Set ℂ := Metric.closedBall c r₂ \ Metric.ball c r₁
  obtain ⟨M_G, hMG⟩ :=
    ((isCompact_closedBall c r₂).diff Metric.isOpen_ball).exists_bound_of_continuousOn hGc
  let M : ℝ := (r₁ - R₀)⁻¹ * max M_G 0
  have hM_nonneg : 0 ≤ M := mul_nonneg (inv_nonneg.mpr hgap.le) (le_max_right _ _)
  let α : ℝ := min (r₂ / R) (R / r₁)
  have hα : 1 < α := lt_min ((one_lt_div hR).mpr hRr₂) ((one_lt_div hr₁).mpr hr₁R)
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hα_pos : 0 < α := zero_lt_one.trans hα
  refine ⟨(M + 1) * (r₂ + r₁) * (α / (α - 1)), by positivity, Real.log α, Real.log_pos hα,
    fun N hN ρ hρ ↦ ?_⟩
  have hρ_le : dist ρ c ≤ R₀ := hρ₀_max hρ
  have hsub_ge : ∀ z ∈ A, r₁ - R₀ ≤ ‖z - ρ‖ := fun z hz ↦ by
    have hz_ge : r₁ ≤ ‖z - c‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz.2
    have hρ_norm : ‖ρ - c‖ ≤ R₀ := by simpa [dist_eq_norm] using hρ_le
    have htri : ‖z - c‖ ≤ ‖z - ρ‖ + ‖ρ - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - ρ) (ρ - c)
    linarith
  have hsub_ne : ∀ z ∈ A, z - ρ ≠ 0 := fun z hz ↦ norm_pos_iff.mp (hgap.trans_le (hsub_ge z hz))
  have hfc : ContinuousOn (fun ξ ↦ (ξ - ρ)⁻¹ • G ξ) A :=
    ((continuousOn_id.sub continuousOn_const).inv₀ hsub_ne).smul hGc
  have hfd : DifferentiableOn ℂ (fun ξ ↦ (ξ - ρ)⁻¹ • G ξ)
      (Metric.ball c r₂ \ Metric.closedBall c r₁) := by
    have hsub_open : Metric.ball c r₂ \ Metric.closedBall c r₁ ⊆ A := fun z hz ↦
      ⟨Metric.ball_subset_closedBall hz.1, fun h ↦ hz.2 (Metric.ball_subset_closedBall h)⟩
    exact ((differentiableOn_id.sub (differentiableOn_const ρ)).inv
      fun z hz ↦ hsub_ne z (hsub_open hz)).smul hGd
  have hf_bound : ∀ z ∈ A, ‖(z - ρ)⁻¹ • G z‖ ≤ M := fun z hz ↦ by
    rw [norm_smul, norm_inv]
    exact mul_le_mul (inv_anti₀ hgap (hsub_ge z hz)) ((hMG z hz).trans (le_max_left _ _))
      (norm_nonneg _) (inv_nonneg.mpr hgap.le)
  have hM₁ : ∀ z ∈ Metric.sphere c r₁, ‖(z - ρ)⁻¹ • G z‖ ≤ M := fun z hz ↦
    hf_bound z ⟨Metric.closedBall_subset_closedBall (hr₁R.trans hRr₂).le
      (Metric.sphere_subset_closedBall hz), by simp [Metric.mem_ball, Metric.mem_sphere.mp hz]⟩
  have hM₂ : ∀ z ∈ Metric.sphere c r₂, ‖(z - ρ)⁻¹ • G z‖ ≤ M := fun z hz ↦
    hf_bound z ⟨Metric.sphere_subset_closedBall hz,
      by simp [Metric.mem_ball, Metric.mem_sphere.mp hz, (hr₁R.trans hRr₂).le]⟩
  exact (norm_circleTrapezoidalQuad_sub_integral_le hr₁ hr₁R hRr₂ hN hfc hfd hM₁ hM₂).trans
    (annulus_geom_bound_le_exp hr₁ hr₁R hRr₂ hM_nonneg hN)

/-- **Uniform exponential convergence of Cauchy-integral trapezoidal evaluation**: if `H : ℂ → E`
is continuous on `Metric.closedBall c R₂` (`0 < R < R₂`) and holomorphic on `Metric.ball c R₂`,
and `K ⊆ Metric.ball c R` is compact, then there exist `C > 0` and `c₀ > 0` independent of `N` and
`ρ ∈ K` such that the circular trapezoidal approximation to Cauchy's integral formula converges
uniformly at rate `C * Real.exp (-c₀ * N)` for all `N ≥ 1` and `ρ ∈ K`. -/
theorem exists_exp_bound_cauchyTrapezoidalQuad_sub_apply
    {H : ℂ → E} {c : ℂ} {R R₂ : ℝ} {K : Set ℂ}
    (hR : 0 < R) (hRR₂ : R < R₂)
    (hHc : ContinuousOn H (Metric.closedBall c R₂))
    (hHd : DifferentiableOn ℂ H (Metric.ball c R₂))
    (hK : IsCompact K) (hKsub : K ⊆ Metric.ball c R) :
    ∃ C > 0, ∃ c₀ > 0, ∀ N ≥ 1, ∀ ρ ∈ K,
      ‖(∑ j : Fin N,
          (circleTrapezoidalWeight R N j / (circleTrapezoidalNode c R N j - ρ)) •
            H (circleTrapezoidalNode c R N j)) - H ρ‖ ≤
        C * Real.exp (-c₀ * (N : ℝ)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ hρ ↦ hρ.elim⟩
  obtain ⟨ρ₀, hρ₀K, hρ₀_max⟩ :=
    hK.exists_isMaxOn hKne (continuous_id.dist continuous_const).continuousOn
  let R₀ : ℝ := dist ρ₀ c
  have hR₀_nonneg : 0 ≤ R₀ := dist_nonneg
  have hR₀_lt : R₀ < R := Metric.mem_ball.mp (hKsub hρ₀K)
  let r₁ : ℝ := (R₀ + R) / 2
  have hKsub₁ : K ⊆ Metric.ball c r₁ := fun ρ hρ ↦
    Metric.mem_ball.mpr ((hρ₀_max hρ).trans_lt (by dsimp [r₁]; linarith))
  obtain ⟨C, hC, c₀, hc₀, hbound⟩ := exists_exp_bound_cauchyTrapezoidalQuad_sub_integral
    (by dsimp [r₁]; linarith) (by dsimp [r₁]; linarith) hRR₂
    (hHc.mono Set.sdiff_subset) (hHd.mono Set.sdiff_subset) hK hKsub₁
  refine ⟨C, hC, c₀, hc₀, fun N hN ρ hρ ↦ ?_⟩
  have hquad_eq :
      (∑ j : Fin N,
          (circleTrapezoidalWeight R N j / (circleTrapezoidalNode c R N j - ρ)) •
            H (circleTrapezoidalNode c R N j)) =
        circleTrapezoidalQuad (fun ξ ↦ (ξ - ρ)⁻¹ • H ξ) c R N :=
    Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_smul]
  have hcauchy :
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ξ in C(c, R), (ξ - ρ)⁻¹ • H ξ = H ρ :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty (hKsub hρ)
      (hHc.mono (Metric.closedBall_subset_closedBall hRR₂.le))
      fun z hz ↦ (hHd z (Metric.ball_subset_ball hRR₂.le hz.1)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hRR₂.le hz.1))
  rw [hquad_eq, ← hcauchy]; exact hbound N hN ρ hρ

end CauchyKernelQuadrature

end Complex
