module

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.NumericalAnalysis.Approximation.PolyellipseDecay.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Stretched-Exponential Singular-Value Decay for Analytic Integral Operators

This module converts multivariate Chebyshev approximation on tensor-product Bernstein polyellipses
(`PaperLib.NumericalAnalysis.Approximation.PolyellipseDecay.Basic`) into stretched-exponential
singular-value decay for Hilbert–Schmidt integral operators:

1. `Real.antitone_le_exp_neg_rpow_of_pow_bound`: converts cube-power bounds
   $\sigma((n + 1)^d) \le C_0 \rho^{-n}$ for an antitone sequence into stretched-exponential
   decay $\sigma(j) \le C_1 \exp(-c_1 (j + 1)^{1/d})$ with $c_1 = (\log \rho) / 3$.
2. `MeasureTheory.singularValue_pow_le_of_polyellipse`: constructs a finite-rank orthogonal
   projection kernel $K_n(y, x') = \sum_r e_r(y)(T^* e_r)(x')$ onto the span of $(n+1)^d$
   tensor-product Chebyshev polynomials (avoiding measurability assumptions on off-domain Chebyshev
   coefficients), bounding $\sigma_{(n+1)^d}(T) \le (((\rho+1)/(\rho-1))^d - 1) C_k \rho^{-n}$.
3. `MeasureTheory.singularValue_le_exp_neg_rpow_of_polyellipse`: combines both results to yield
   $\sigma_j(T) \le C_1 \exp(-c_1 (j + 1)^{1/d})$ with explicit constants $C_1, c_1 > 0$.

## Main declarations

* `Real.antitone_le_exp_neg_rpow_of_pow_bound`
* `MeasureTheory.singularValue_pow_le_of_polyellipse`
* `MeasureTheory.singularValue_le_exp_neg_rpow_of_polyellipse`

## References

* Jiale Linghu, Yangshuai Wang, *Residual-Christoffel Sampling for Random Feature Collocation of
  Linear PDEs*, arXiv:2607.13382 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped Polynomial ENNReal NNReal InnerProductSpace

/-! ### Cube-power to stretched-exponential sequence conversion -/

namespace Real

/-- **Cube-power to stretched-exponential conversion**: if $d \ge 1$, $\rho > 1$, and an antitone
sequence $\sigma : \mathbb{N} \to \mathbb{R}$ satisfies $\sigma((n + 1)^d) \le C_0 \rho^{-n}$ for
all $n \in \mathbb{N}$, then with $C_1 = \max\{0, \sigma(0), C_0\}\,\rho \ge \sigma(0)$ and
$c_1 = (\log \rho) / 3 > 0$, every $j \in \mathbb{N}$ satisfies
$\sigma(j) \le C_1 \exp(-c_1 (j + 1)^{1/d})$. -/
theorem antitone_le_exp_neg_rpow_of_pow_bound {d : ℕ} (hd : 1 ≤ d) {ρ C₀ : ℝ}
    (hρ : 1 < ρ) {σ : ℕ → ℝ} (hσ : Antitone σ)
    (hbound : ∀ n : ℕ, σ ((n + 1) ^ d) ≤ C₀ * ρ ^ (-(n : ℤ))) :
    let C₁ : ℝ := max 0 (max (σ 0) C₀) * ρ
    let c₁ : ℝ := Real.log ρ / 3
    0 ≤ C₁ ∧ σ 0 ≤ C₁ ∧ 0 < c₁ ∧
      ∀ j : ℕ, σ j ≤ C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
  intro C₁ c₁
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  have hc₁ : 0 < c₁ := div_pos hlog (by norm_num)
  have hM_nn : 0 ≤ max 0 (max (σ 0) C₀) := le_max_left _ _
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hM_nn hρ0.le
  have hσ0_le_M : σ 0 ≤ max 0 (max (σ 0) C₀) := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀_le_M : C₀ ≤ max 0 (max (σ 0) C₀) := (le_max_right _ _).trans (le_max_right _ _)
  have hM_le_C₁ : max 0 (max (σ 0) C₀) ≤ C₁ := by
    calc max 0 (max (σ 0) C₀) = max 0 (max (σ 0) C₀) * 1 := (mul_one _).symm
      _ ≤ max 0 (max (σ 0) C₀) * ρ := mul_le_mul_of_nonneg_left hρ.le hM_nn
  refine ⟨hC₁_nn, hσ0_le_M.trans hM_le_C₁, hc₁, fun j ↦ ?_⟩
  have hρ_inv_exp : ρ⁻¹ = Real.exp (-Real.log ρ) := by rw [Real.exp_neg, Real.exp_log hρ0]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_inv_nn : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hd_pos.le
  by_cases hj0 : j = 0
  · subst hj0
    have hexp_ge : ρ⁻¹ ≤ Real.exp (-c₁ * ((0 + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
      simp only [zero_add, Nat.cast_one, Real.one_rpow, mul_one, hρ_inv_exp]
      exact Real.exp_le_exp.mpr (by dsimp only [c₁]; linarith)
    calc σ 0 ≤ max 0 (max (σ 0) C₀) := hσ0_le_M
      _ = C₁ * ρ⁻¹ := by dsimp only [C₁]; rw [mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one]
      _ ≤ C₁ * Real.exp (-c₁ * ((0 + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hexp_ge hC₁_nn
  · by_cases hj2 : j < 2 ^ d
    · have h1_le : (0 + 1) ^ d ≤ j := by simp only [zero_add, one_pow]; omega
      have hσj : σ j ≤ C₀ := by
        calc σ j ≤ σ ((0 + 1) ^ d) := hσ h1_le
          _ ≤ C₀ * ρ ^ (-(0 : ℤ)) := hbound 0
          _ = C₀ := by simp
      have hj_le_pow : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast (by omega : j + 1 ≤ 2 ^ d)
      have hrpow_le : ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) ≤ 2 := by
        calc ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)
            ≤ ((2 : ℝ) ^ d) ^ ((d : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hj_le_pow hd_inv_nn
          _ = 2 := Real.pow_rpow_inv_natCast (by norm_num) (by omega)
      have hexp_ge : ρ⁻¹ ≤ Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
        rw [hρ_inv_exp]
        exact Real.exp_le_exp.mpr (by dsimp only [c₁]; nlinarith)
      calc σ j ≤ max 0 (max (σ 0) C₀) := hσj.trans hC₀_le_M
        _ = C₁ * ρ⁻¹ := by dsimp only [C₁]; rw [mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one]
        _ ≤ C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hexp_ge hC₁_nn
    · have h2_le_j : 2 ^ d ≤ j := le_of_not_gt hj2
      let S : Finset ℕ := (Finset.range (j + 1)).filter fun m ↦ (m + 1) ^ d ≤ j
      have h1_mem : 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simpa using h2_le_j⟩
        have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
        omega
      let n : ℕ := S.max' ⟨1, h1_mem⟩
      have hn_mem := Finset.mem_filter.mp (S.max'_mem ⟨1, h1_mem⟩)
      have hn_pos : 1 ≤ n := Finset.le_max' S 1 h1_mem
      have hn_le : (n + 1) ^ d ≤ j := hn_mem.2
      have hj_lt : j < (n + 2) ^ d := by
        by_contra! hle
        have hle_j : n + 1 ≤ j := by
          have : n + 1 ≤ (n + 2) ^ d :=
            (Nat.le_succ (n + 1)).trans (Nat.le_self_pow (by omega) (n + 2))
          exact this.trans hle
        have hmem_succ : n + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_j), hle⟩
        have hle_max := Finset.le_max' S (n + 1) hmem_succ
        omega
      have hj_le_pow : ((j + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℝ) ^ d) := by
        exact_mod_cast (by omega : j + 1 ≤ (n + 2) ^ d)
      have hrpow_le : ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) ≤ (n : ℝ) + 2 := by
        calc ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)
            ≤ ((n + 2 : ℝ) ^ d) ^ ((d : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) hj_le_pow hd_inv_nn
          _ = (n : ℝ) + 2 := Real.pow_rpow_inv_natCast (by positivity) (by omega)
      have hn3 : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
        linarith
      have hexp_ge : ρ ^ (-(n : ℤ)) ≤ Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
        have hpow_exp : ρ ^ (-(n : ℤ)) = Real.exp (-(n : ℝ) * Real.log ρ) := by
          rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, ← Real.exp_neg]
          congr 1
          ring
        rw [hpow_exp]
        exact Real.exp_le_exp.mpr (by dsimp only [c₁]; nlinarith)
      have hpow_z_nn : 0 ≤ ρ ^ (-(n : ℤ)) := zpow_nonneg hρ0.le _
      calc σ j ≤ σ ((n + 1) ^ d) := hσ hn_le
        _ ≤ C₀ * ρ ^ (-(n : ℤ)) := hbound n
        _ ≤ C₁ * ρ ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right (hC₀_le_M.trans hM_le_C₁) hpow_z_nn
        _ ≤ C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hexp_ge hC₁_nn

end Real

/-! ### Singular-value decay for analytic Hilbert–Schmidt integral operators -/

namespace MeasureTheory

section SingularValueDecay

private lemma orthonormal_subtype_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] :
    let m := Module.finrank ℝ V
    let bV := stdOrthonormalBasis ℝ V
    let e : Fin m → E := fun j ↦ (bV j : E)
    Orthonormal ℝ e ∧ ∀ v : E, V.starProjection v = ∑ j : Fin m, ⟪e j, v⟫_ℝ • e j := by
  intro m bV e
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪bV i, bV j⟫_ℝ = if i = j then 1 else 0
    exact orthonormal_iff_ite.mp bV.orthonormal i j
  refine ⟨he_orth, fun v ↦ ?_⟩
  let s : E := ∑ j : Fin m, ⟪e j, v⟫_ℝ • e j
  have hs_mem : s ∈ V := Submodule.sum_mem V fun j _ ↦ Submodule.smul_mem V _ (bV j).property
  refine V.eq_starProjection_of_mem_of_inner_eq_zero hs_mem fun w hw ↦ ?_
  have hw_repr : (⟨w, hw⟩ : V) = ∑ i : Fin m, ⟪bV i, ⟨w, hw⟩⟫_ℝ • bV i :=
    (bV.sum_repr' ⟨w, hw⟩).symm
  have hw_eq : w = ∑ i : Fin m, ⟪e i, w⟫_ℝ • e i := by
    have hval := congrArg Subtype.val hw_repr
    simpa [e] using hval
  rw [hw_eq, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_right]
  have hzero : ⟪v - s, e i⟫_ℝ = 0 := by
    rw [inner_sub_left, sum_inner]
    simp only [real_inner_smul_left]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [orthonormal_iff_ite.mp he_orth j i, ite_eq_right hji, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), orthonormal_iff_ite.mp he_orth i i,
      ite_eq_left rfl, mul_one, real_inner_comm]
    exact sub_self _
  rw [hzero, mul_zero]

private lemma ae_slice_eq_of_ae_prod {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {f g : α × α → ℝ} (h : f =ᵐ[μ.prod μ] g) :
    ∀ᵐ x' ∂μ, ∀ᵐ y ∂μ, f (y, x') = g (y, x') := by
  have hmp := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  exact Measure.ae_ae_of_ae_prod (hmp.ae_eq_comp h)

private lemma coeFn_finset_sum_prodMul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m : ℕ} (e w : Fin m → Lp ℝ 2 μ) :
    (⇑(∑ j : Fin m, Lp.prodMul (e j) (w j)) : α × α → ℝ) =ᵐ[μ.prod μ]
      fun p ↦ ∑ j : Fin m, e j p.1 * w j p.2 := by
  have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin m)) (fun j ↦ Lp.prodMul (e j) (w j))
  have hterm : ∀ j : Fin m, ∀ᵐ p ∂(μ.prod μ), Lp.prodMul (e j) (w j) p = e j p.1 * w j p.2 :=
    fun j ↦ Lp.coeFn_prodMul (e j) (w j)
  rw [← Filter.eventually_all] at hterm
  filter_upwards [hsum, hterm] with p hp hpt
  rw [hp, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hpt j

private lemma hilbertSchmidtIntegralCLM_prodMul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] (e w u : Lp ℝ 2 μ) :
    hilbertSchmidtIntegralCLM (Lp.prodMul e w) u = ⟪w, u⟫_ℝ • e := by
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_prodMul e w),
    Lp.coeFn_smul ⟪w, u⟫_ℝ e] with y hy_prod hy_smul
  rw [hy_smul, Pi.smul_apply, smul_eq_mul]
  have hint : ∫ x', (Lp.prodMul e w) (y, x') * u x' ∂μ = ∫ x', e y * (w x' * u x') ∂μ :=
    integral_congr_ae (hy_prod.mono fun x' hx' ↦ by dsimp only; rw [hx']; ring)
  rw [hint, integral_const_mul, mul_comm (e y)]
  congr 1
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x' ↦ by
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_Lp_sub_le_of_prob_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : Lp ℝ 2 μ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ y ∂μ, |f y - g y| ≤ C) :
    ‖f - g‖ ≤ C := by
  have hsub := Lp.coeFn_sub f g
  have hnorm : ∀ᵐ y ∂μ, ‖(f - g) y‖ ≤ C := by
    filter_upwards [hsub, hbound] with y hsy hby
    rw [hsy, Pi.sub_apply, Real.norm_eq_abs]
    exact hby
  have he := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (f - g)) hnorm
  rw [measure_univ, ENNReal.one_rpow, one_mul] at he
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)

private lemma lintegral_enorm_sq_Lp_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ = ‖f‖ₑ ^ 2 := by
  have h : ‖f‖ₑ = eLpNorm f 2 μ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable _)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]

private lemma slice_projection_enorm_sq_le {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ_ae : ∀ᵐ y ∂μ, y ∈ Ω)
    {ρ C_k : ℝ} (hρ : 1 < ρ) (n : ℕ) (φ : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_eq : ∀ α x, φ α x = MvPolynomial.eval (Complex.boxToCubeReal a b (fun i ↦ x i))
      (Polynomial.Chebyshev.mvChebyshev ℝ α))
    (q : (Fin d → ℕ) → Lp ℝ 2 μ)
    (hq_all : ∀ᵐ y ∂μ, ∀ α : Polynomial.Chebyshev.mvCubeIndices d n, q α.val y = φ α.val y)
    (V : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ V]
    (hq_mem : ∀ α : Polynomial.Chebyshev.mvCubeIndices d n, q α.val ∈ V)
    {m : ℕ} (e : Fin m → Lp ℝ 2 μ)
    (hP_eq : ∀ v : Lp ℝ 2 μ, V.starProjection v = ∑ j : Fin m, ⟪e j, v⟫_ℝ • e j)
    (K Kn : Lp ℝ 2 (μ.prod μ)) (w : Fin m → Lp ℝ 2 μ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {x' : EuclideanSpace ℝ (Fin d)} (hx'Ω : x' ∈ Ω)
    (hmem_x' : MemLp (fun y ↦ K (y, x')) 2 μ)
    (hw_x' : ∀ j : Fin m, w j x' = ∫ y, K (y, x') * e j y ∂μ)
    (hk_x' : ∀ᵐ y ∂μ, K (y, x') = k y x')
    (hKn_x' : ∀ᵐ y ∂μ, Kn (y, x') = ∑ j : Fin m, e j y * w j x')
    (hK_sub : ∀ᵐ y ∂μ, (K - Kn) (y, x') = K (y, x') - Kn (y, x'))
    (F : (Fin d → ℂ) → ℂ) (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ))
    (hF_ext : ∀ y ∈ Ω, F (Complex.ofRealVec y) = (k y x' : ℂ))
    (hF_bound : ∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ C_k) :
    ∫⁻ y, ‖(K - Kn) (y, x')‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (((((ρ + 1) / (ρ - 1)) ^ d - 1) * C_k) * ρ ^ (-(n : ℤ))) ^ 2 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have hA_ge : 1 ≤ ((ρ + 1) / (ρ - 1)) ^ d :=
    one_le_pow₀ ((one_lt_div hρ1).mpr (by linarith)).le
  have hCk_nn : 0 ≤ C_k := (norm_nonneg _).trans
    (hF_bound (Complex.ofRealVec x') (Complex.ofRealVec_mem_bernsteinPolyellipse hab hρ (hΩ hx'Ω)))
  let C₀ : ℝ := (((ρ + 1) / (ρ - 1)) ^ d - 1) * C_k
  have hbound_nn : 0 ≤ C₀ * ρ ^ (-(n : ℤ)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hA_ge) hCk_nn) (zpow_nonneg hρ0.le _)
  let k_col : Lp ℝ 2 μ := hmem_x'.toLp (fun y ↦ K (y, x'))
  have hk_col_ae : k_col =ᵐ[μ] fun y ↦ K (y, x') := hmem_x'.coeFn_toLp
  have hinner_w : ∀ j : Fin m, ⟪e j, k_col⟫_ℝ = w j x' := fun j ↦ by
    rw [hw_x' j, L2.inner_def]
    refine integral_congr_ae (hk_col_ae.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, RCLike.inner_apply, conj_trivial]
  have hP_col : V.starProjection k_col = ∑ j : Fin m, w j x' • e j := by
    rw [hP_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hinner_w j]
  have hP_col_ae : (⇑(V.starProjection k_col) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun y ↦ ∑ j : Fin m, e j y * w j x' := by
    rw [hP_col]
    have hsum_coe := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin m)) (fun j ↦ w j x' • e j)
    have hsmul_coe : ∀ j : Fin m, ∀ᵐ y ∂μ, (w j x' • e j) y = e j y * w j x' := fun j ↦
      (Lp.coeFn_smul (w j x') (e j)).mono fun y hy ↦ by
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [← Filter.eventually_all] at hsmul_coe
    filter_upwards [hsum_coe, hsmul_coe] with y hy_s hy_j
    rw [hy_s, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hy_j j
  let cα : (Fin d → ℕ) → ℝ := fun α ↦
    (Polynomial.Chebyshev.mvBernsteinChebyshevCoeff (fun w ↦ F (Complex.cubeToBox a b w)) α).re
  let v : Lp ℝ 2 μ := ∑ α : Polynomial.Chebyshev.mvCubeIndices d n, cα α.val • q α.val
  have hv_mem : v ∈ V := Submodule.sum_mem V fun α _ ↦ Submodule.smul_mem V _ (hq_mem α)
  have hv_ae : (⇑v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun y ↦ ∑ α ∈ Polynomial.Chebyshev.mvCubeIndices d n, cα α * φ α y := by
    have hsum_coe := Lp.coeFn_finsetSum
      (Finset.univ : Finset (Polynomial.Chebyshev.mvCubeIndices d n)) (fun α ↦ cα α.val • q α.val)
    have hsmul_coe : ∀ α : Polynomial.Chebyshev.mvCubeIndices d n,
        ∀ᵐ y ∂μ, (cα α.val • q α.val) y = cα α.val * q α.val y := fun α ↦
      (Lp.coeFn_smul (cα α.val) (q α.val)).mono fun y hy ↦ by
        rw [hy, Pi.smul_apply, smul_eq_mul]
    rw [← Filter.eventually_all] at hsmul_coe
    filter_upwards [hsum_coe, hsmul_coe, hq_all] with y hy_s hy_j hy_q
    rw [hy_s, Finset.sum_apply, ← Finset.sum_coe_sort (Polynomial.Chebyshev.mvCubeIndices d n)]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hy_j α, hy_q α]
  have hdist_v : ‖k_col - v‖ ≤ C₀ * ρ ^ (-(n : ℤ)) := by
    refine norm_Lp_sub_le_of_prob_ae_bound hbound_nn ?_
    filter_upwards [hμ_ae, hk_col_ae, hk_x', hv_ae] with y hyΩ hy_col hy_k hy_v
    rw [hy_col, hy_k, hy_v]
    have hbox := Polynomial.Chebyshev.abs_sub_mvBernsteinChebyshevPartialSum_re_box_le
      hab hρ hF_diff hF_bound (hΩ hyΩ) n
    have hF_re : (F (fun i ↦ (y i : ℂ))).re = k y x' := by
      have hext := hF_ext y hyΩ
      change F (fun i ↦ (y i : ℂ)) = (k y x' : ℂ) at hext
      rw [hext, Complex.ofReal_re]
    have hsum_eq :
        ∑ α ∈ Polynomial.Chebyshev.mvCubeIndices d n, cα α * φ α y =
          ∑ α ∈ Polynomial.Chebyshev.mvCubeIndices d n,
            cα α * MvPolynomial.eval (Complex.boxToCubeReal a b (fun i ↦ y i))
              (Polynomial.Chebyshev.mvChebyshev ℝ α) :=
      Finset.sum_congr rfl fun α _ ↦ by rw [hφ_eq α y]
    rw [hsum_eq, ← hF_re]
    exact hbox
  have hdist_P : ‖k_col - V.starProjection k_col‖ ≤ C₀ * ρ ^ (-(n : ℤ)) := by
    have horth : ⟪k_col - V.starProjection k_col, V.starProjection k_col - v⟫_ℝ = 0 :=
      V.starProjection_inner_eq_zero k_col _
        (V.sub_mem (V.starProjection_apply_mem k_col) hv_mem)
    have hadd : k_col - v = (k_col - V.starProjection k_col) + (V.starProjection k_col - v) := by
      abel
    have hsq : ‖k_col - v‖ ^ 2 =
        ‖k_col - V.starProjection k_col‖ ^ 2 + ‖V.starProjection k_col - v‖ ^ 2 := by
      rw [hadd]
      simp only [sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    have hmin : ‖k_col - V.starProjection k_col‖ ≤ ‖k_col - v‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by linarith [sq_nonneg ‖V.starProjection k_col - v‖])
    exact hmin.trans hdist_v
  have heq_lint :
      ∫⁻ y, ‖(K - Kn) (y, x')‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖(k_col - V.starProjection k_col) y‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hK_sub, Lp.coeFn_sub k_col (V.starProjection k_col),
      hk_col_ae, hP_col_ae, hKn_x'] with y hsubK hsubP hcol hP hKn_y
    rw [hsubK, hsubP, Pi.sub_apply, hcol, hP, hKn_y]
  rw [heq_lint, lintegral_enorm_sq_Lp_eq]
  have hofReal : ‖k_col - V.starProjection k_col‖ₑ ≤ ENNReal.ofReal (C₀ * ρ ^ (-(n : ℤ))) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hdist_P
  exact pow_le_pow_left hofReal 2

/-- **Cube-power singular-value decay for analytic Hilbert–Schmidt integral operators**:
under a bounded holomorphic extension on `Complex.bernsteinPolyellipse a b ρ` ($\rho > 1$) in the
first spatial argument uniformly over $x' \in \Omega$, the $(n + 1)^d$-th approximation number of
`hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))` satisfies
$\sigma_{(n+1)^d}(T) \le (((\rho + 1)/(\rho - 1))^d - 1) C_k \rho^{-n}$. -/
theorem singularValue_pow_le_of_polyellipse {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) {ρ C_k : ℝ} (hρ : 1 < ρ) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (k x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ C_k))
    (n : ℕ) :
    ((hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))).singularValue ((n + 1) ^ d) : ℝ) ≤
      (((ρ + 1) / (ρ - 1)) ^ d - 1) * C_k * ρ ^ (-(n : ℤ)) := by
  classical
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have hA_ge : 1 ≤ ((ρ + 1) / (ρ - 1)) ^ d :=
    one_le_pow₀ ((one_lt_div hρ1).mpr (by linarith)).le
  let C₀ : ℝ := (((ρ + 1) / (ρ - 1)) ^ d - 1) * C_k
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (sub_nonneg.mpr hA_ge) hCk.le
  have hbound_nn : 0 ≤ C₀ * ρ ^ (-(n : ℤ)) := mul_nonneg hC₀_nn (zpow_nonneg hρ0.le _)
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ Ω := ae_iff.mpr hμΩ
  let φ : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun α x ↦
    MvPolynomial.eval (Complex.boxToCubeReal a b (fun i ↦ x i))
      (Polynomial.Chebyshev.mvChebyshev ℝ α)
  have hφ_cont : ∀ α, Continuous (φ α) := fun α ↦ by
    have heq : φ α = fun x ↦ ∏ i : Fin d,
        (Polynomial.Chebyshev.T ℝ (α i)).eval (Complex.boxToCubeReal a b (fun j ↦ x j) i) := by
      ext x
      exact Polynomial.Chebyshev.eval_mvChebyshev (α := α) _
    rw [heq]
    refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
    refine (Polynomial.Chebyshev.T ℝ (α i)).continuous.comp ?_
    exact (continuous_apply i).comp ((Complex.continuous_boxToCubeReal a b).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j))
  have hφ_mem : ∀ α, MemLp (φ α) 2 μ := fun α ↦ by
    refine MemLp.of_bound (p := 2) (hφ_cont α).aestronglyMeasurable 1 (hμ_ae.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    refine Polynomial.Chebyshev.abs_eval_mvChebyshev_le_one α fun i ↦ abs_le.mpr ?_
    exact Complex.boxToCubeReal_mem_Icc hab (hΩ hx) i
  let q : (Fin d → ℕ) → Lp ℝ 2 μ := fun α ↦ (hφ_mem α).toLp (φ α)
  let V : Submodule ℝ (Lp ℝ 2 μ) :=
    Submodule.span ℝ (Set.range fun α : Polynomial.Chebyshev.mvCubeIndices d n ↦ q α.val)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hV_rank : Module.rank ℝ V ≤ ((n + 1) ^ d : ℕ) := by
    refine (rank_span_le _).trans (Cardinal.mk_range_le.trans ?_)
    rw [Cardinal.mk_coe_finset, Polynomial.Chebyshev.card_mvCubeIndices]
  let m : ℕ := Module.finrank ℝ V
  let bV : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
  let e : Fin m → Lp ℝ 2 μ := fun j ↦ (bV j : Lp ℝ 2 μ)
  have hP_eq : ∀ v : Lp ℝ 2 μ, V.starProjection v = ∑ j : Fin m, ⟪e j, v⟫_ℝ • e j :=
    (orthonormal_subtype_basis V).2
  let K : Lp ℝ 2 (μ.prod μ) := hk.toLp (Function.uncurry k)
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K
  let w : Fin m → Lp ℝ 2 μ := fun j ↦ T.adjoint (e j)
  let Kn : Lp ℝ 2 (μ.prod μ) := ∑ j : Fin m, Lp.prodMul (e j) (w j)
  let Tn : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM Kn
  have hTn_eq : Tn = V.starProjection ∘L T := by
    ext u : 1
    dsimp only [Tn, Kn]
    rw [ContinuousLinearMap.comp_apply, map_sum, sum_apply, hP_eq (T u)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hilbertSchmidtIntegralCLM_prodMul,
      show ⟪w j, u⟫_ℝ = ⟪e j, T u⟫_ℝ from
        ContinuousLinearMap.adjoint_inner_left T u (e j)]
  have hTn_rank : Tn.rank ≤ ((n + 1) ^ d : ℕ) := by
    rw [hTn_eq]
    have hrange : LinearMap.range ((V.starProjection ∘L T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
        Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) ≤ V := by
      refine (LinearMap.range_comp_le_range _ _).trans ?_
      rw [Submodule.range_starProjection]
    exact (Submodule.rank_mono hrange).trans hV_rank
  have hsing_le : (T.singularValue ((n + 1) ^ d) : ℝ) ≤ ‖K - Kn‖ := by
    have h1 : (T.singularValue ((n + 1) ^ d) : ℝ) ≤ ‖T - Tn‖ := by
      exact_mod_cast T.singularValue_le_nnnorm_sub hTn_rank
    have h2 : ‖T - Tn‖ ≤ ‖K - Kn‖ := by
      rw [show T - Tn = hilbertSchmidtIntegralCLM (K - Kn) from (map_sub _ K Kn).symm]
      exact norm_hilbertSchmidtIntegralCLM_apply_le (K - Kn)
    exact h1.trans h2
  refine hsing_le.trans ?_
  have hw_ae : ∀ᵐ x' ∂μ, ∀ j : Fin m, w j x' = ∫ y, K (y, x') * e j y ∂μ := by
    rw [Filter.eventually_all]
    intro j
    have hwa : w j = hilbertSchmidtIntegralCLM (adjointKernelL2 K) (e j) := by
      change T.adjoint (e j) = _
      rw [adjoint_hilbertSchmidtIntegralCLM K]
    have hcoe := coeFn_hilbertSchmidtIntegralCLM (adjointKernelL2 K) (e j)
    have hadj := Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2 K)
    filter_upwards [hcoe, hadj] with x' hx' hkx'
    rw [← hwa] at hx'
    rw [hx']
    refine integral_congr_ae (hkx'.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, Prod.swap_prod_mk, starRingEnd_apply, star_trivial]
  have hK_k : ∀ᵐ x' ∂μ, ∀ᵐ y ∂μ, K (y, x') = k y x' :=
    ae_slice_eq_of_ae_prod hk.coeFn_toLp
  have hKn_sum : ∀ᵐ x' ∂μ, ∀ᵐ y ∂μ, Kn (y, x') = ∑ j : Fin m, e j y * w j x' :=
    ae_slice_eq_of_ae_prod (coeFn_finset_sum_prodMul e w)
  have hK_sub : ∀ᵐ x' ∂μ, ∀ᵐ y ∂μ, (K - Kn) (y, x') = K (y, x') - Kn (y, x') :=
    ae_slice_eq_of_ae_prod (Lp.coeFn_sub K Kn)
  have hq_ae : ∀ α : Polynomial.Chebyshev.mvCubeIndices d n, ∀ᵐ y ∂μ, q α.val y = φ α.val y :=
    fun α ↦ (hφ_mem α.val).coeFn_toLp
  have hq_all : ∀ᵐ y ∂μ, ∀ α : Polynomial.Chebyshev.mvCubeIndices d n, q α.val y = φ α.val y := by
    rw [Filter.eventually_all]
    exact hq_ae
  have hq_mem : ∀ α : Polynomial.Chebyshev.mvCubeIndices d n, q α.val ∈ V :=
    fun α ↦ Submodule.subset_span ⟨α, rfl⟩
  have hslice_enorm : ∀ᵐ x' ∂μ,
      ∫⁻ y, ‖(K - Kn) (y, x')‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C₀ * ρ ^ (-(n : ℤ))) ^ 2 := by
    filter_upwards [hμ_ae, ae_memLp_kernel_snd K, hw_ae, hK_k, hKn_sum, hK_sub]
      with x' hx'Ω hmem_x' hw_x' hk_x' hKn_x' hK_sub_x'
    obtain ⟨F, hF_diff, hF_ext, hF_bound⟩ := hanalytic x' hx'Ω
    exact slice_projection_enorm_sq_le a b hab Ω hΩ μ hμ_ae hρ n φ (fun _ _ ↦ rfl) q hq_all
      V hq_mem e hP_eq K Kn w k hx'Ω hmem_x' hw_x' hk_x' hKn_x' hK_sub_x' F hF_diff hF_ext hF_bound
  have hK_sq : ‖K - Kn‖ₑ ^ 2 ≤ ENNReal.ofReal (C₀ * ρ ^ (-(n : ℤ))) ^ 2 := by
    have hmeas_sq : AEMeasurable (fun p ↦ ‖(K - Kn) p‖ₑ ^ 2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable (K - Kn)).eNorm.pow_const 2
    rw [← lintegral_enorm_sq_Lp_eq (K - Kn), lintegral_prod_symm _ hmeas_sq]
    calc ∫⁻ x', ∫⁻ y, ‖(K - Kn) (y, x')‖ₑ ^ 2 ∂μ ∂μ
        ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (C₀ * ρ ^ (-(n : ℤ))) ^ 2 ∂μ :=
          lintegral_mono_ae hslice_enorm
      _ = ENNReal.ofReal (C₀ * ρ ^ (-(n : ℤ))) ^ 2 := by simp
  have hK_le : ‖K - Kn‖ₑ ≤ ENNReal.ofReal (C₀ * ρ ^ (-(n : ℤ))) :=
    (ENNReal.pow_le_pow_left_iff two_ne_zero).mp hK_sq
  rw [← ofReal_norm] at hK_le
  exact (ENNReal.ofReal_le_ofReal_iff hbound_nn).mp hK_le

/-- **Stretched-exponential singular-value decay for analytic Hilbert–Schmidt integral operators**:
under the hypotheses of `singularValue_pow_le_of_polyellipse` with $d \ge 1$, setting
$C_1 = ((\rho + 1)/(\rho - 1))^d C_k \rho > 0$ and $c_1 = (\log \rho) / 3 > 0$, every
approximation number $\sigma_j(T)$ ($j \in \mathbb{N}$) satisfies
$\sigma_j(T) \le C_1 \exp(-c_1 (j + 1)^{1/d})$. -/
theorem singularValue_le_exp_neg_rpow_of_polyellipse {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (hab : ∀ i, a i < b i) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) {ρ C_k : ℝ} (hρ : 1 < ρ) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (k x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ C_k)) :
    let C₁ : ℝ := ((ρ + 1) / (ρ - 1)) ^ d * C_k * ρ
    let c₁ : ℝ := Real.log ρ / 3
    0 < C₁ ∧ 0 < c₁ ∧
      ∀ j : ℕ, ((hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))).singularValue j : ℝ) ≤
        C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
  intro C₁ c₁
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have hA_gt : 1 < (ρ + 1) / (ρ - 1) := (one_lt_div hρ1).mpr (by linarith)
  have hAd_ge : 1 ≤ ((ρ + 1) / (ρ - 1)) ^ d := one_le_pow₀ hA_gt.le
  let K : Lp ℝ 2 (μ.prod μ) := hk.toLp (Function.uncurry k)
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K
  let σ : ℕ → ℝ := fun j ↦ (T.singularValue j : ℝ)
  have hσ_anti : Antitone σ := fun i j hij ↦ NNReal.coe_le_coe.mpr (T.antitone_singularValue hij)
  have hpow := singularValue_pow_le_of_polyellipse a b hab Ω hΩ μ hμΩ hk hρ hCk hanalytic
  have hσ0_le_Ck : σ 0 ≤ C_k := by
    have h0 : σ 0 = ‖T‖ := by simp [σ]
    have hK_le : ‖K‖ ≤ C_k := by
      have hμ_ae : ∀ᵐ x ∂μ, x ∈ Ω := ae_iff.mpr hμΩ
      have hprod_ae : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ω ∧ p.2 ∈ Ω :=
        (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hμ_ae).and
          (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hμ_ae)
      have hK_ae : ∀ᵐ p ∂(μ.prod μ), ‖K p‖ ≤ C_k := by
        filter_upwards [hk.coeFn_toLp, hprod_ae] with p hpK ⟨hp1, hp2⟩
        obtain ⟨F, _, hF_ext, hF_bound⟩ := hanalytic p.2 hp2
        have hF_p := hF_ext p.1 hp1
        have hbound_p := hF_bound (Complex.ofRealVec p.1)
          (Complex.ofRealVec_mem_bernsteinPolyellipse hab hρ (hΩ hp1))
        rw [hpK, Function.uncurry_apply_pair, Real.norm_eq_abs]
        have hre : (F (Complex.ofRealVec p.1)).re = k p.1 p.2 := by rw [hF_p, Complex.ofReal_re]
        rw [← hre]
        exact (Complex.abs_re_le_norm _).trans hbound_p
      have he := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable K) hK_ae
      rw [measure_univ, ENNReal.one_rpow, one_mul] at he
      rw [Lp.norm_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hCk.le)
    exact h0 ▸ (norm_hilbertSchmidtIntegralCLM_apply_le K).trans hK_le
  have hres := Real.antitone_le_exp_neg_rpow_of_pow_bound hd hρ hσ_anti hpow
  let C₀ : ℝ := (((ρ + 1) / (ρ - 1)) ^ d - 1) * C_k
  have hC₀_le : C₀ ≤ ((ρ + 1) / (ρ - 1)) ^ d * C_k := by
    dsimp only [C₀]
    nlinarith [hCk]
  have hσ0_le_Ad : σ 0 ≤ ((ρ + 1) / (ρ - 1)) ^ d * C_k :=
    hσ0_le_Ck.trans (le_mul_of_one_le_left hCk.le hAd_ge)
  have hM_le : max 0 (max (σ 0) C₀) * ρ ≤ C₁ := by
    refine mul_le_mul_of_nonneg_right (max_le ?_ (max_le hσ0_le_Ad hC₀_le)) hρ0.le
    exact mul_nonneg (zero_le_one.trans hAd_ge) hCk.le
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos (zero_lt_one.trans_le hAd_ge) hCk) hρ0
  refine ⟨hC₁_pos, hres.2.2.1, fun j ↦ ?_⟩
  exact (hres.2.2.2 j).trans (mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le)

end SingularValueDecay

end MeasureTheory
