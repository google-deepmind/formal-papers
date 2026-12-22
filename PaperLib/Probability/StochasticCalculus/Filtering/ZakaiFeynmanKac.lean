module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Filtering.ZakaiEquation
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimMomentEstimate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import PaperLib.Probability.StochasticCalculus.DelaySDE.PicardExistence
import PaperLib.Probability.StochasticCalculus.MultiIto

/-!
# Zakai SPDE Well-Posedness and Stochastic Feynman–Kac Representation

Well-posedness, joint measurability, pathwise stochastic Feynman–Kac representation, uniqueness,
and $L^q$ moment estimates for weak solutions of the linear parabolic Zakai SPDE with zero-order
potential on an arbitrary finite horizon $[0, T_{\max}] \times \mathbb{R}^d$, together with
unit-horizon reductions and Picard existence of the auxiliary adjoint Itô diffusion.

## Main definitions
* `PaperLib.ProbabilityTheory.IsRegularZakaiData`: uniformly elliptic $C^3_b(\mathbb{R}^d)$
  signal drift and diffusion matrix, globally Lipschitz dispersion $\sigma$, bounded measurable
  initial profile $u_0$, and bounded Lipschitz observation function $h$.
* `PaperLib.ProbabilityTheory.IsZakaiSPDESolutionOn`,
  `PaperLib.ProbabilityTheory.IsMeasurableZakaiSPDESolutionOn`: weak and jointly measurable weak
  solutions of the perturbed Zakai SPDE $\mathrm{d}u_t = (\mathcal{L}^* u_t + V u_t)\,\mathrm{d}t
  + h u_t\,\mathrm{d}Y_t$ on $[0, T_{\max}] \times \mathbb{R}^d$.
* `PaperLib.ProbabilityTheory.IsMeasurableZakaiSPDESolution`: jointly measurable weak solution of
  the unit-horizon Zakai SPDE on $[0, 1] \times \mathbb{R}^d$.

## Main results
* `PaperLib.ProbabilityTheory.IsRegularZakaiData.continuous_h`,
  `PaperLib.ProbabilityTheory.IsRegularZakaiData.continuous_zakaiAdjointPotential`,
  `PaperLib.ProbabilityTheory.IsRegularZakaiData.zakaiAdjointPotential_bdd`,
  `PaperLib.ProbabilityTheory.IsRegularZakaiData.zakaiAdjointDrift_lipschitz`,
  `PaperLib.ProbabilityTheory.IsRegularZakaiData.adjoint_sde_lipschitz`,
  `PaperLib.ProbabilityTheory.IsRegularZakaiData.zakaiAdjointDrift_bdd`,
  `PaperLib.ProbabilityTheory.IsRegularZakaiData.sigma_bdd`,
  `PaperLib.ProbabilityTheory.IsRegularZakaiData.exists_adjoint_isMultiItoSDESolution`,
  `PaperLib.ProbabilityTheory.isRegularZakaiData_zero_drift_const_disp`: adjoint coefficient
  regularity, Lipschitz and uniform bounds, Picard existence of the adjoint Itô diffusion on
  canonical Wiener space, and isotropic witness under standard Lean axioms.
* `PaperLib.ProbabilityTheory.kunita_pardoux_benth_zakai_wellposed`: unified published
  megatheorem establishing global existence and pathwise stochastic Feynman–Kac identification of
  all jointly measurable weak solutions of the perturbed Zakai SPDE on
  $[0, T_{\max}] \times \mathbb{R}^d$.
* `PaperLib.ProbabilityTheory.kunita_pardoux_zakai_exists`,
  `PaperLib.ProbabilityTheory.benth_kunita_zakai_feynman_kac`: unit-horizon existence and
  Benth–Kunita stochastic Feynman–Kac representation proved as corollaries of
  `kunita_pardoux_benth_zakai_wellposed` (using Picard existence of the adjoint diffusion).
* `PaperLib.ProbabilityTheory.IsMeasurableZakaiSPDESolution.ae_eq_of_isRegularZakaiData`,
  `PaperLib.ProbabilityTheory.IsMeasurableZakaiSPDESolution.memLp_of_isRegularZakaiData`,
  `PaperLib.ProbabilityTheory.exists_zakaiFeynmanKac_solution`: pointwise a.s. uniqueness,
  quantitative $L^q(P_1)$ moment bounds, and combined existence-representation corollaries.
* `PaperLib.ProbabilityTheory.isMeasurableZakaiSPDESolution_const_zero_signal`,
  `PaperLib.ProbabilityTheory.isMeasurableZakaiSPDESolutionOn_zero_horizon`,
  `PaperLib.ProbabilityTheory.exists_not_zakai_feynman_kac_at_zero`,
  `PaperLib.ProbabilityTheory.exists_not_zakai_feynman_kac_beyond_horizon`: unconditional
  zero-signal and zero-horizon base cases and horizon-endpoint sharpness counterexamples at
  $T = 0$ and $T > T_{\max}$ under standard Lean axioms.

## References
* E. Pardoux, *Stochastic partial differential equations and filtering of diffusion processes*,
  *Stochastics* 3 (1979), 127–167, Theorems 3.1–3.2 and §4, DOI `10.1080/17442507908833142`.
* H. Kunita, *Stochastic partial differential equations connected with nonlinear filtering*, in
  *Nonlinear Filtering and Stochastic Control*, *Lecture Notes in Math.* 972, Springer, 1982,
  pp. 100–169, Theorems 2.1–2.2 and eq. (1.4), DOI `10.1007/BFb0064860`.
* H. Kunita, *Cauchy problem for stochastic partial differential equations arising in nonlinear
  filtering theory*, *Systems Control Lett.* 1 (1981), 37–41, Theorem 1,
  DOI `10.1016/S0167-6911(81)80010-2`.
* F. E. Benth, T. Deck, J. Potthoff, and G. Våge, *Explicit strong solutions of SPDE's with
  applications to non-linear filtering*, *Acta Appl. Math.* 51 (1998), 215–242, Theorem 2.2 and
  eq. (2.9), DOI `10.1023/A:1005801725093`.
* A. Bain and D. Crisan, *Fundamentals of Stochastic Filtering*, Springer, 2009, Ch. 7,
  DOI `10.1007/978-0-387-76896-0`.
* Alberto Lanconelli, Ramiro Scorolli, *A small time approximation for the solution to the Zakai
  Equation*, arXiv:2105.12416 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

namespace PaperLib.ProbabilityTheory
local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Private Euclidean Calculus and Product-Wiener Helpers -/
private lemma vec_eq_sum_single {d : ℕ} (v : Euc(d)) :
    v = ∑ k : Fin d, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

private lemma norm_sq_eq_sum_ofLp_sq {d : ℕ} (v : Euc(d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]

private lemma abs_ofLp_le_norm {d : ℕ} (v : Euc(d)) (k : Fin d) : |v.ofLp k| ≤ ‖v‖ := by
  have hsq : (v.ofLp k) ^ 2 ≤ ‖v‖ ^ 2 := norm_sq_eq_sum_ofLp_sq v ▸
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (v.ofLp i)) (Finset.mem_univ k)
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg v))

private lemma contDiff_eucCoordPartial {d : ℕ} {m n : WithTop ℕ∞} (k : Fin d)
    {φ : Euc(d) → ℝ} (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (eucCoordPartial k φ) := by
  rw [eucCoordPartial_def]; exact
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      (hφ.fderiv_right hmn)

private lemma eucCoordPartial_const {d : ℕ} (k : Fin d) (c : ℝ) :
    eucCoordPartial k (fun _ : Euc(d) ↦ c) = 0 := by ext; simp [eucCoordPartial_apply]

private lemma norm_fderiv_le_of_eucCoordPartial_le {d : ℕ} {g : Euc(d) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpart : ∀ x : Euc(d), ∀ k : Fin d, |eucCoordPartial k g x| ≤ M) (x : Euc(d)) :
    ‖fderiv ℝ g x‖ ≤ (d : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  conv_lhs => rw [vec_eq_sum_single v]
  rw [map_sum, Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (k : Fin d) :
      |fderiv ℝ g x (v.ofLp k • EuclideanSpace.single k (1 : ℝ))| ≤ M * ‖v‖ := by
    rw [map_smul, smul_eq_mul, abs_mul, ← eucCoordPartial_apply, mul_comm]
    exact mul_le_mul (hpart x k) (abs_ofLp_le_norm v k) (abs_nonneg _) hM
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private lemma abs_sub_le_of_eucCoordPartial_le {d : ℕ} {g : Euc(d) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hdiff : Differentiable ℝ g) (hpart : ∀ x : Euc(d), ∀ k : Fin d, |eucCoordPartial k g x| ≤ M)
    (x₁ x₂ : Euc(d)) : |g x₁ - g x₂| ≤ (d : ℝ) * M * ‖x₁ - x₂‖ := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (s := Set.univ) (fun x _ ↦ hdiff x)
    (fun x _ ↦ norm_fderiv_le_of_eucCoordPartial_le hM hpart x)
    convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)

private lemma isFilteredIndepPreBrownian_multiWienerCoord {κ : Type*} [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ)
      (multiWienerCoord (κ := κ)) (multiWienerMeasure κ) := by
  refine isFilteredIndepPreBrownian_iff.mpr
    ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
      adapted_multiWienerCoord, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  have hcomap : MeasurableSpace.comap
      (fun (ω : MultiWienerSpace κ) (k : κ) ↦ multiWienerCoord k t ω - multiWienerCoord k s ω)
      inferInstance = ⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance := by
    change MeasurableSpace.comap _ MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; simp_rw [MeasurableSpace.comap_comp]; rfl
  rw [hcomap]; exact indep_iSup_comap_sub_multiWienerFiltration hst

private lemma ae_ae_parametricWienerIntegral_zero {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {P₁ : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P₁) (T : ℝ≥0) :
    ∀ᵐ ω ∂P₁, ∀ᵐ ω₀ ∂P₀,
      hY.parametricWienerIntegral P₀ T (fun _ ↦ (0 : Lp ℝ 2 (timeMeasure T))) ω₀ ω = 0 := by
  have := hY.isGaussianProcess.isProbabilityMeasure
  let fz : Ω₀ → Lp ℝ 2 (timeMeasure T) := fun _ ↦ 0
  let W : Ω₀ × Ω → ℝ := Function.uncurry (hY.parametricWienerIntegral P₀ T fz)
  have hW_meas : AEStronglyMeasurable W (P₀.prod P₁) :=
    aestronglyMeasurable_parametricWienerIntegral hY (memLp_const 0)
  have hslice : ∀ᵐ ω₀ ∂P₀, ∫⁻ ω, ‖W (ω₀, ω)‖ₑ ∂P₁ = 0 := by
    filter_upwards [parametricWienerIntegral_const_ae_eq hY T 0] with ω₀ hω₀
    have hz : (fun ω ↦ W (ω₀, ω)) =ᵐ[P₁] 0 := by
      filter_upwards [hω₀, Lp.coeFn_zero ℝ 2 P₁] with ω h1 h2
      dsimp only [W, Function.uncurry, fz] at h1 ⊢; rw [h1, map_zero, h2, Pi.zero_apply]
    exact (lintegral_congr_ae (g := fun _ ↦ (0 : ℝ≥0∞)) (hz.mono fun _ h ↦ by
      dsimp only at h ⊢; rw [h, Pi.zero_apply, eNorm_zero])).trans lintegral_zero
  have hlint : ∫⁻ p, ‖W p‖ₑ ∂(P₀.prod P₁) = 0 := by
    rw [lintegral_prod _ hW_meas.eNorm, lintegral_congr_ae hslice, lintegral_zero]
  have hW_zero : ∀ᵐ p ∂(P₀.prod P₁), W p = 0 :=
    ((lintegral_eq_zero_iff' hW_meas.eNorm).mp hlint).mono fun _ hp ↦ eNorm_eq_zero.mp hp
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P₁) (ν := P₀)).quasiMeasurePreserving.ae hW_zero)

/-! ### 2. Regular Uniformly Elliptic Zakai Coefficient Data -/

/-- **Regular uniformly elliptic Zakai SPDE coefficient data** on $\mathbb{R}^d$: uniform
ellipticity $\mu_1 \|\xi\|^2 \le \xi^{\mathsf{T}} (\sigma(x)\sigma(x)^{\mathsf{T}}) \xi \le
\mu_2 \|\xi\|^2$ ($0 < \mu_1 \le \mu_2$), $C^3_b(\mathbb{R}^d)$ regularity of $b_i$ and
$(\sigma \sigma^{\mathsf{T}})_{i,j}$ with uniformly bounded derivatives through order $3$, global
Lipschitz continuity of $\sigma$, bounded measurability of $u_0$, and bounded Lipschitz regularity
of $h$ (Pardoux 1979; Kunita 1982; Bain and Crisan 2009). -/
def IsRegularZakaiData {d : ℕ} (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ h : Euc(d) → ℝ) : Prop :=
  (∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ ≤ μ₂ ∧ ∀ x ξ : Euc(d),
      μ₁ * ‖ξ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j * ξ.ofLp i * ξ.ofLp j ∧
        ∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j * ξ.ofLp i * ξ.ofLp j ≤ μ₂ * ‖ξ‖ ^ 2) ∧
  (∀ i, ContDiff ℝ 3 (fun x ↦ (b x).ofLp i)) ∧
  (∀ i j, ContDiff ℝ 3 (fun x ↦ (σ x * (σ x)ᵀ) i j)) ∧
  (∃ C_coeff : ℝ, 0 ≤ C_coeff ∧ (∀ x i, |(b x).ofLp i| ≤ C_coeff) ∧
    (∀ x i k, |eucCoordPartial k (fun y ↦ (b y).ofLp i) x| ≤ C_coeff) ∧
    (∀ x i k l, |eucCoordPartial l (eucCoordPartial k (fun y ↦ (b y).ofLp i)) x| ≤ C_coeff) ∧
    (∀ x i k l m, |eucCoordPartial m (eucCoordPartial l (eucCoordPartial k
        (fun y ↦ (b y).ofLp i))) x| ≤ C_coeff) ∧
    (∀ x i j, |(σ x * (σ x)ᵀ) i j| ≤ C_coeff) ∧
    (∀ x i j k, |eucCoordPartial k (fun y ↦ (σ y * (σ y)ᵀ) i j) x| ≤ C_coeff) ∧
    (∀ x i j k l,
      |eucCoordPartial l (eucCoordPartial k (fun y ↦ (σ y * (σ y)ᵀ) i j)) x| ≤ C_coeff) ∧
    (∀ x i j k l m, |eucCoordPartial m (eucCoordPartial l (eucCoordPartial k
        (fun y ↦ (σ y * (σ y)ᵀ) i j))) x| ≤ C_coeff)) ∧
  (∃ L_σ : ℝ, 0 ≤ L_σ ∧ ∀ x₁ x₂ i k, |σ x₁ i k - σ x₂ i k| ≤ L_σ * ‖x₁ - x₂‖) ∧
  Measurable u₀ ∧ (∃ U₀ : ℝ, 0 ≤ U₀ ∧ ∀ x, |u₀ x| ≤ U₀) ∧ (∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ x, |h x| ≤ H₀) ∧
  (∃ L_h : ℝ, 0 ≤ L_h ∧ ∀ x₁ x₂, |h x₁ - h x₂| ≤ L_h * ‖x₁ - x₂‖)
section RegularZakaiDataAPI
variable {d : ℕ} {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ} {u₀ h : Euc(d) → ℝ}
/-- Definitional unfolding of `IsRegularZakaiData`. -/
theorem isRegularZakaiData_def (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ h : Euc(d) → ℝ) : IsRegularZakaiData b σ u₀ h =
      ((∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ ≤ μ₂ ∧ ∀ x ξ : Euc(d),
          μ₁ * ‖ξ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j * ξ.ofLp i * ξ.ofLp j ∧
            ∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j * ξ.ofLp i * ξ.ofLp j ≤ μ₂ * ‖ξ‖ ^ 2) ∧
      (∀ i, ContDiff ℝ 3 (fun x ↦ (b x).ofLp i)) ∧
      (∀ i j, ContDiff ℝ 3 (fun x ↦ (σ x * (σ x)ᵀ) i j)) ∧
      (∃ C_coeff : ℝ, 0 ≤ C_coeff ∧ (∀ x i, |(b x).ofLp i| ≤ C_coeff) ∧
        (∀ x i k, |eucCoordPartial k (fun y ↦ (b y).ofLp i) x| ≤ C_coeff) ∧
        (∀ x i k l, |eucCoordPartial l (eucCoordPartial k (fun y ↦ (b y).ofLp i)) x| ≤ C_coeff) ∧
        (∀ x i k l m, |eucCoordPartial m (eucCoordPartial l (eucCoordPartial k
            (fun y ↦ (b y).ofLp i))) x| ≤ C_coeff) ∧
        (∀ x i j, |(σ x * (σ x)ᵀ) i j| ≤ C_coeff) ∧
        (∀ x i j k, |eucCoordPartial k (fun y ↦ (σ y * (σ y)ᵀ) i j) x| ≤ C_coeff) ∧
        (∀ x i j k l, |eucCoordPartial l (eucCoordPartial k
            (fun y ↦ (σ y * (σ y)ᵀ) i j)) x| ≤ C_coeff) ∧
        (∀ x i j k l m, |eucCoordPartial m (eucCoordPartial l (eucCoordPartial k
            (fun y ↦ (σ y * (σ y)ᵀ) i j))) x| ≤ C_coeff)) ∧
      (∃ L_σ : ℝ, 0 ≤ L_σ ∧ ∀ x₁ x₂ i k, |σ x₁ i k - σ x₂ i k| ≤ L_σ * ‖x₁ - x₂‖) ∧
      Measurable u₀ ∧ (∃ U₀ : ℝ, 0 ≤ U₀ ∧ ∀ x, |u₀ x| ≤ U₀) ∧
      (∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ x, |h x| ≤ H₀) ∧
      (∃ L_h : ℝ, 0 ≤ L_h ∧ ∀ x₁ x₂, |h x₁ - h x₂| ≤ L_h * ‖x₁ - x₂‖)) := by rfl

/-- Unfolding equivalence for `IsRegularZakaiData`. -/
@[grind =] theorem isRegularZakaiData_iff : IsRegularZakaiData b σ u₀ h ↔
    (∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ ≤ μ₂ ∧ ∀ x ξ : Euc(d),
        μ₁ * ‖ξ‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j * ξ.ofLp i * ξ.ofLp j ∧
          ∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j * ξ.ofLp i * ξ.ofLp j ≤ μ₂ * ‖ξ‖ ^ 2) ∧
    (∀ i, ContDiff ℝ 3 (fun x ↦ (b x).ofLp i)) ∧
    (∀ i j, ContDiff ℝ 3 (fun x ↦ (σ x * (σ x)ᵀ) i j)) ∧
    (∃ C_coeff : ℝ, 0 ≤ C_coeff ∧ (∀ x i, |(b x).ofLp i| ≤ C_coeff) ∧
      (∀ x i k, |eucCoordPartial k (fun y ↦ (b y).ofLp i) x| ≤ C_coeff) ∧
      (∀ x i k l, |eucCoordPartial l (eucCoordPartial k (fun y ↦ (b y).ofLp i)) x| ≤ C_coeff) ∧
      (∀ x i k l m, |eucCoordPartial m (eucCoordPartial l (eucCoordPartial k
          (fun y ↦ (b y).ofLp i))) x| ≤ C_coeff) ∧
      (∀ x i j, |(σ x * (σ x)ᵀ) i j| ≤ C_coeff) ∧
      (∀ x i j k, |eucCoordPartial k (fun y ↦ (σ y * (σ y)ᵀ) i j) x| ≤ C_coeff) ∧
      (∀ x i j k l, |eucCoordPartial l (eucCoordPartial k
          (fun y ↦ (σ y * (σ y)ᵀ) i j)) x| ≤ C_coeff) ∧
      (∀ x i j k l m, |eucCoordPartial m (eucCoordPartial l (eucCoordPartial k
          (fun y ↦ (σ y * (σ y)ᵀ) i j))) x| ≤ C_coeff)) ∧
    (∃ L_σ : ℝ, 0 ≤ L_σ ∧ ∀ x₁ x₂ i k, |σ x₁ i k - σ x₂ i k| ≤ L_σ * ‖x₁ - x₂‖) ∧
    Measurable u₀ ∧ (∃ U₀ : ℝ, 0 ≤ U₀ ∧ ∀ x, |u₀ x| ≤ U₀) ∧ (∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ x, |h x| ≤ H₀) ∧
    (∃ L_h : ℝ, 0 ≤ L_h ∧ ∀ x₁ x₂, |h x₁ - h x₂| ≤ L_h * ‖x₁ - x₂‖) := by rfl

private lemma zakaiAdjointPotential_eq_eucCoordPartial
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ) : zakaiAdjointPotential b σ =
      fun x ↦ (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          eucCoordPartial i (eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j)) x) -
        ∑ i : Fin d, eucCoordPartial i (fun y ↦ (b y).ofLp i) x := by
  ext x; simp [zakaiAdjointPotential_apply, eucCoordPartial_def]

/-- Under `IsRegularZakaiData`, the observation function `h` is continuous. -/
theorem IsRegularZakaiData.continuous_h (hdata : IsRegularZakaiData b σ u₀ h) : Continuous h := by
  obtain ⟨L_h, hL_nn, hlip⟩ := hdata.2.2.2.2.2.2.2.2
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_h) fun x₁ x₂ ↦ by
    rw [Real.coe_toNNReal L_h hL_nn, Real.dist_eq, dist_eq_norm]; exact hlip x₁ x₂).continuous

/-- Continuity of `zakaiAdjointPotential b σ` under `IsRegularZakaiData`. -/
theorem IsRegularZakaiData.continuous_zakaiAdjointPotential
    (hdata : IsRegularZakaiData b σ u₀ h) : Continuous (zakaiAdjointPotential b σ) := by
  rw [zakaiAdjointPotential_eq_eucCoordPartial]
  refine (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ (contDiff_eucCoordPartial i
      (contDiff_eucCoordPartial j (hdata.2.2.1 i j) (m := 2) (by norm_num))
      (m := 1) (by norm_num)).continuous)).sub (continuous_finsetSum Finset.univ fun i _ ↦
    (contDiff_eucCoordPartial i (hdata.2.1 i) (m := 2) (by norm_num)).continuous)

/-- Uniform boundedness of `zakaiAdjointPotential b σ` on `ℝ^d` under `IsRegularZakaiData`. -/
theorem IsRegularZakaiData.zakaiAdjointPotential_bdd (hdata : IsRegularZakaiData b σ u₀ h) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : Euc(d), |zakaiAdjointPotential b σ x| ≤ C₀ := by
  obtain ⟨C_coeff, hC_nn, _, hb1, _, _, _, _, ha2, _⟩ := hdata.2.2.2.1
  refine ⟨((1 / 2 : ℝ) * (d : ℝ) ^ 2 + (d : ℝ)) * C_coeff, by positivity, fun x ↦ ?_⟩
  rw [congrFun (zakaiAdjointPotential_eq_eucCoordPartial b σ) x]
  have h1 : |∑ i : Fin d, ∑ j : Fin d,
      eucCoordPartial i (eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j)) x| ≤
      (d : ℝ) ^ 2 * C_coeff :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ha2 x i j j i)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have h2 : |∑ i : Fin d, eucCoordPartial i (fun y ↦ (b y).ofLp i) x| ≤ (d : ℝ) * C_coeff :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hb1 x i i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hsub := abs_sub ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      eucCoordPartial i (eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j)) x)
    (∑ i : Fin d, eucCoordPartial i (fun y ↦ (b y).ofLp i) x)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsub; linarith

/-- Global Lipschitz continuity of `zakaiAdjointDrift b σ` under `IsRegularZakaiData`. -/
theorem IsRegularZakaiData.zakaiAdjointDrift_lipschitz (hdata : IsRegularZakaiData b σ u₀ h) :
    ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ x₁ x₂ : Euc(d),
      ‖zakaiAdjointDrift b σ x₁ - zakaiAdjointDrift b σ x₂‖ ≤ L_f * ‖x₁ - x₂‖ := by
  obtain ⟨C_coeff, hC_nn, _, hb1, _, _, _, _, ha2, _⟩ := hdata.2.2.2.1
  let Lc : ℝ := ((d : ℝ) + 1) * (d : ℝ) * C_coeff
  refine ⟨(d : ℝ) * Lc, by positivity, fun x₁ x₂ ↦ ?_⟩
  have hcoord (i : Fin d) :
      |(zakaiAdjointDrift b σ x₁ - zakaiAdjointDrift b σ x₂).ofLp i| ≤ Lc * ‖x₁ - x₂‖ := by
    simp only [PiLp.sub_apply, zakaiAdjointDrift_ofLp, ← eucCoordPartial_apply]
    rw [show ((∑ j : Fin d, eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₁) - (b x₁).ofLp i) -
        ((∑ j : Fin d, eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₂) - (b x₂).ofLp i) =
        (∑ j : Fin d, (eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₁ -
          eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₂)) - ((b x₁).ofLp i - (b x₂).ofLp i) by
      rw [Finset.sum_sub_distrib]; ring]
    have ha_lip (j : Fin d) := abs_sub_le_of_eucCoordPartial_le hC_nn
      ((contDiff_eucCoordPartial j (hdata.2.2.1 i j) (m := 2) (by norm_num)).differentiable
        (by norm_num)) (fun x k ↦ ha2 x i j j k) x₁ x₂
    have hb_lip := abs_sub_le_of_eucCoordPartial_le hC_nn
      ((hdata.2.1 i).differentiable (by norm_num)) (fun x k ↦ hb1 x i k) x₁ x₂
    have hsum_lip : |∑ j : Fin d, (eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₁ -
        eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₂)| ≤
        (d : ℝ) * ((d : ℝ) * C_coeff * ‖x₁ - x₂‖) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ ha_lip j).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    linarith [abs_sub (∑ j : Fin d, (eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₁ -
      eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x₂)) ((b x₁).ofLp i - (b x₂).ofLp i),
      show (d : ℝ) * ((d : ℝ) * C_coeff * ‖x₁ - x₂‖) + (d : ℝ) * C_coeff * ‖x₁ - x₂‖ =
        Lc * ‖x₁ - x₂‖ by dsimp only [Lc]; ring]
  have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self d
  have hsq : ‖zakaiAdjointDrift b σ x₁ - zakaiAdjointDrift b σ x₂‖ ^ 2 ≤
      ((d : ℝ) * Lc * ‖x₁ - x₂‖) ^ 2 := by
    rw [norm_sq_eq_sum_ofLp_sq]
    refine (Finset.sum_le_sum (g := fun _ ↦ (Lc * ‖x₁ - x₂‖) ^ 2) fun i _ ↦ ?_).trans ?_
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ((d : ℝ) * Lc * ‖x₁ - x₂‖) ^ 2 = (d : ℝ) ^ 2 * (Lc * ‖x₁ - x₂‖) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
  exact (abs_of_nonneg (norm_nonneg _)).symm.trans_le
    ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

/-- Combined global Lipschitz bound on `(zakaiAdjointDrift b σ, σ)` under `IsRegularZakaiData`. -/
theorem IsRegularZakaiData.adjoint_sde_lipschitz (hdata : IsRegularZakaiData b σ u₀ h) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Euc(d),
      ‖zakaiAdjointDrift b σ x - zakaiAdjointDrift b σ y‖ ≤ L * ‖x - y‖ ∧
        ∀ i k : Fin d, |σ x i k - σ y i k| ≤ L * ‖x - y‖ := by
  obtain ⟨L_f, hLf_nn, hLf⟩ := hdata.zakaiAdjointDrift_lipschitz
  obtain ⟨L_σ, _, hLσ⟩ := hdata.2.2.2.2.1
  refine ⟨max L_f L_σ, le_max_of_le_left hLf_nn, fun x y ↦ ⟨(hLf x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), fun i k ↦ (hLσ x y i k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩

/-- Uniform Euclidean norm bound on `zakaiAdjointDrift b σ` under `IsRegularZakaiData`. -/
theorem IsRegularZakaiData.zakaiAdjointDrift_bdd (hdata : IsRegularZakaiData b σ u₀ h) :
    ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ x : Euc(d), ‖zakaiAdjointDrift b σ x‖ ≤ M_f := by
  obtain ⟨C_coeff, hC_nn, hb0, _, _, _, _, ha1, _, _⟩ := hdata.2.2.2.1
  let Mc : ℝ := ((d : ℝ) + 1) * C_coeff
  refine ⟨(d : ℝ) * Mc, by positivity, fun x ↦ ?_⟩
  have hcoord (i : Fin d) : |(zakaiAdjointDrift b σ x).ofLp i| ≤ Mc := by
    simp only [zakaiAdjointDrift_ofLp, ← eucCoordPartial_apply]
    have hsum : |∑ j : Fin d, eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x| ≤
        (d : ℝ) * C_coeff :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ ha1 x i j j).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    linarith [abs_sub (∑ j : Fin d, eucCoordPartial j (fun y ↦ (σ y * (σ y)ᵀ) i j) x)
      ((b x).ofLp i), hb0 x i, show (d : ℝ) * C_coeff + C_coeff = Mc by dsimp only [Mc]; ring]
  have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self d
  have hsq : ‖zakaiAdjointDrift b σ x‖ ^ 2 ≤ ((d : ℝ) * Mc) ^ 2 := by
    rw [norm_sq_eq_sum_ofLp_sq]
    refine (Finset.sum_le_sum (g := fun _ ↦ Mc ^ 2) fun i _ ↦ ?_).trans ?_
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (d : ℝ) * Mc ^ 2 ≤ (d : ℝ) ^ 2 * Mc ^ 2 :=
            mul_le_mul_of_nonneg_right hd_le (sq_nonneg Mc)
        _ = ((d : ℝ) * Mc) ^ 2 := by ring
  exact (abs_of_nonneg (norm_nonneg _)).symm.trans_le
    ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

/-- Uniform Frobenius bound on `σ` under `IsRegularZakaiData`. -/
theorem IsRegularZakaiData.sigma_bdd (hdata : IsRegularZakaiData b σ u₀ h) :
    ∃ M_σ : ℝ, 0 ≤ M_σ ∧ ∀ x : Euc(d),
      ∑ i : Fin d, ∑ k : Fin d, (σ x i k) ^ 2 ≤ M_σ ^ 2 := by
  obtain ⟨C_coeff, hC_nn, _, _, _, _, ha0, _, _, _⟩ := hdata.2.2.2.1
  refine ⟨Real.sqrt ((d : ℝ) * C_coeff), Real.sqrt_nonneg _, fun x ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have hrow (i : Fin d) : ∑ k : Fin d, (σ x i k) ^ 2 ≤ C_coeff := by
    have hmul : (σ x * (σ x)ᵀ) i i = ∑ k : Fin d, (σ x i k) ^ 2 := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact hmul ▸ (le_abs_self _).trans (ha0 x i i)
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- **Global strong Picard existence for the auxiliary adjoint Itô SDE** on canonical
$d$-dimensional Wiener space `MultiWienerSpace (Fin d)` under `IsRegularZakaiData` (proved under
standard Lean axioms via multi-Brownian Picard iteration). -/
theorem IsRegularZakaiData.exists_adjoint_isMultiItoSDESolution
    (hdata : IsRegularZakaiData b σ u₀ h) :
    ∃ ξ : Euc(d) → ℝ≥0 → MultiWienerSpace (Fin d) → Euc(d),
      ∀ x : Euc(d), IsMultiItoSDESolution (multiWienerFiltration (Fin d))
        (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d))
        (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
        (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x) := by
  let P := multiWienerMeasure (Fin d)
  let ℱ := multiWienerFiltration (Fin d)
  let B := multiWienerCoord (κ := Fin d)
  let hB : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWienerCoord
  have hcB (k : Fin d) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨L_f, hLf_nn, hLf⟩ := hdata.zakaiAdjointDrift_lipschitz
  obtain ⟨L_σ, hLσ_nn, hLσ⟩ := hdata.2.2.2.2.1
  obtain ⟨M_f, hMf_nn, hMf⟩ := hdata.zakaiAdjointDrift_bdd
  obtain ⟨M_σ, hMσ_nn, hMσ⟩ := hdata.sigma_bdd
  let L : ℝ := max L_f ((d : ℝ) * L_σ)
  let M : ℝ := max M_f M_σ
  have hL_nn : 0 ≤ L := le_max_of_le_left hLf_nn
  have hM_nn : 0 ≤ M := le_max_of_le_left hMf_nn
  let bD : Euc(d) → Euc(d) → Euc(d) := fun x _ ↦ zakaiAdjointDrift b σ x
  let σD : Euc(d) → Euc(d) → Fin d → Euc(d) := fun x _ k ↦ WithLp.toLp 2 (fun i ↦ σ x i k)
  have hcoeff : IsMultiLipschitzBoundDelaySDECoeff L M bD σD := by
    refine isMultiLipschitzBoundDelaySDECoeff_iff.mpr
      ⟨hL_nn, hM_nn, fun x y x' y' ↦ ?_, fun x y x' y' ↦ ?_, fun x _ ↦ ?_, fun x y ↦ ?_⟩
    · exact (hLf x x').trans (mul_le_mul (le_max_left _ _)
        (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hL_nn)
    · have hsum_le : ∑ k : Fin d, ‖σD x y k - σD x' y' k‖ ^ 2 ≤ ((d : ℝ) * L_σ * ‖x - x'‖) ^ 2 := by
        have hcol (k : Fin d) : ‖σD x y k - σD x' y' k‖ ^ 2 ≤ (d : ℝ) * (L_σ * ‖x - x'‖) ^ 2 := by
          rw [norm_sq_eq_sum_ofLp_sq]
          exact (Finset.sum_le_sum (g := fun _ ↦ (L_σ * ‖x - x'‖) ^ 2) fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hLσ x x' i k) 2).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        exact (Finset.sum_le_sum fun k _ ↦ hcol k).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      exact hsum_le.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right (norm_nonneg _))
          (norm_nonneg _) hL_nn) 2)
    · exact (hMf x).trans (le_max_left _ _)
    · have hfro : ∑ k : Fin d, ‖σD x y k‖ ^ 2 = ∑ i : Fin d, ∑ k : Fin d, (σ x i k) ^ 2 := by
        simp_rw [norm_sq_eq_sum_ofLp_sq]; exact Finset.sum_comm
      exact (hfro ▸ hMσ x).trans (pow_le_pow_left₀ hMσ_nn (le_max_right _ _) 2)
  have hcont_f : Continuous (zakaiAdjointDrift b σ) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_f) fun x₁ x₂ ↦ by
      rw [Real.coe_toNNReal L_f hLf_nn, dist_eq_norm, dist_eq_norm]; exact hLf x₁ x₂).continuous
  have hcont_σ (i k : Fin d) : Continuous (fun y : Euc(d) ↦ σ y i k) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_σ) fun x₁ x₂ ↦ by
      rw [Real.coe_toNNReal L_σ hLσ_nn, Real.dist_eq, dist_eq_norm]; exact hLσ x₁ x₂ i k).continuous
  have hσ_abs (y : Euc(d)) (i k : Fin d) : |σ y i k| ≤ M := by
    have hsq : (σ y i k) ^ 2 ≤ M ^ 2 :=
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
        ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)).trans (hMσ y))).trans (pow_le_pow_left₀ hMσ_nn (le_max_right _ _) 2)
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hM_nn)
  have hbi_bdd {H : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ} (hH : IsStronglyPredictable ℱ H)
      (hbd : ∀ s ω, |H s ω| ≤ M) : BrownianIntegrable ℱ P H := by
    refine ⟨hH, fun T ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    exact MemLp.of_bound (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable M
      (.of_forall fun p ↦ by simpa only [Function.uncurry, Real.norm_eq_abs] using hbd p.1 p.2)
  have hex (x : Euc(d)) : ∃ X : ℝ≥0 → MultiWienerSpace (Fin d) → Euc(d),
      IsMultiItoSDESolution ℱ B P (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
        (zakaiAdjointDrift b σ) σ (fun _ ↦ x) X := by
    obtain ⟨X, hX_pred, hX_sol⟩ := exists_isMultiBrownianDelaySDESolution_of_lipschitzBound
      hB hcB (τ := 0) (τf := fun _ ↦ (0 : ℝ)) measurable_const (fun _ ↦ le_rfl)
      (fun _ ↦ ContinuousMap.const _ x) stronglyMeasurable_const hcoeff
    refine ⟨X, IsMultiItoSDESolution.of_coord fun i ↦ ?_⟩
    have hproj_cont : Continuous (fun v : Euc(d) ↦ v.ofLp i) :=
      PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
    have hXi_pred : IsStronglyPredictable ℱ (fun t ω ↦ (X t ω).ofLp i) :=
      hproj_cont.comp_stronglyMeasurable hX_pred
    have hb_pred : IsStronglyPredictable ℱ (fun t ω ↦ (zakaiAdjointDrift b σ (X t ω)).ofLp i) :=
      (hproj_cont.comp hcont_f).comp_stronglyMeasurable hX_pred
    have hb_bi : BrownianIntegrable ℱ P (fun t ω ↦ (zakaiAdjointDrift b σ (X t ω)).ofLp i) :=
      hbi_bdd hb_pred fun s ω ↦ (abs_ofLp_le_norm _ i).trans ((hMf _).trans (le_max_left _ _))
    have hσ_pred (k : Fin d) : IsStronglyPredictable ℱ (fun t ω ↦ σ (X t ω) i k) :=
      (hcont_σ i k).comp_stronglyMeasurable hX_pred
    have hσ_bi (k : Fin d) : BrownianIntegrable ℱ P (fun t ω ↦ σ (X t ω) i k) :=
      hbi_bdd (hσ_pred k) fun s ω ↦ hσ_abs (X s ω) i k
    have hXL_pred : IsStronglyPredictable ℱ (predictableLeftSample X) :=
      isStronglyPredictable_predictableLeftSample fun t ↦ hX_pred.stronglyAdapted t
    have hσL_bi (k : Fin d) :
        BrownianIntegrable ℱ P (fun t ω ↦ σ (predictableLeftSample X t ω) i k) :=
      hbi_bdd ((hcont_σ i k).comp_stronglyMeasurable hXL_pred) fun s ω ↦
        hσ_abs (predictableLeftSample X s ω) i k
    have hito_eq (k : Fin d) :
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω ↦ σ (predictableLeftSample X s ω) i k) ≡ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun s ω ↦ σ (X s ω) i k) := by
      refine (hB.coord_isFilteredPreBrownianReal k).itoIntegral_congr_indist (hcB k) (hσL_bi k)
        (hσ_pred k) fun T ↦ ?_
      exact (Measure.quasiMeasurePreserving_snd.ae hX_sol.ae_continuous).mono fun p hp ↦ by
        dsimp only [Function.uncurry]; rw [predictableLeftSample_eq_of_continuous hp p.1]
    have hdecomp (t : ℝ≥0) : (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦ x.ofLp i +
        (∫ s in Set.Ioc 0 t, (zakaiAdjointDrift b σ (X s ω)).ofLp i ∂nnvolume) +
        ∑ k : Fin d, (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
          (fun s ω' ↦ σ (X s ω') i k) t ω := by
      filter_upwards [hX_sol.ae_eq_decomp i,
        (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hσL_bi).ae_eq_eval t,
        ae_all_iff.mpr fun k : Fin d ↦ (hito_eq k).ae_eq_eval t] with ω hdec hloc hcongr
      have hIic : ∫ s in Set.Iic t, (zakaiAdjointDrift b σ (X s ω)).ofLp i ∂nnvolume =
          ∫ s in Set.Ioc 0 t, (zakaiAdjointDrift b σ (X s ω)).ofLp i ∂nnvolume := by
        rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
      have hsum : indepMultiIto hB (fun k s ω' ↦ σ (predictableLeftSample X s ω') i k) t ω =
          ∑ k : Fin d, (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
            (fun s ω' ↦ σ (X s ω') i k) t ω := by
        rw [indepMultiIto_apply]; exact Finset.sum_congr rfl fun k _ ↦ hcongr k
      have h1 := hdec t
      dsimp only [bD, σD, ContinuousMap.const_apply] at h1
      rw [hloc, hsum, hIic] at h1
      linarith
    have hmem_X (t : ℝ≥0) : MemLp (fun ω ↦ (X t ω).ofLp i) 2 P := by
      have hdrift_lp :
          MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, (zakaiAdjointDrift b σ (X s ω)).ofLp i ∂nnvolume)
            2 P := by
        have hmeas : AEStronglyMeasurable
            (fun ω ↦ ∫ s in Set.Ioc 0 t, (zakaiAdjointDrift b σ (X s ω)).ofLp i ∂nnvolume) P :=
          (hb_pred.mono ℱ.predictable_le_prod).integral_prod_left'.aestronglyMeasurable
        refine MemLp.of_bound hmeas ((t : ℝ) * M) (.of_forall fun ω ↦ ?_)
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        calc ‖∫ s in Set.Ioc 0 t, (zakaiAdjointDrift b σ (X s ω)).ofLp i ∂nnvolume‖
            ≤ ∫ s in Set.Ioc 0 t, ‖(zakaiAdjointDrift b σ (X s ω)).ofLp i‖ ∂nnvolume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Set.Ioc 0 t, M ∂nnvolume := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const M) (.of_forall fun s ↦ ?_)
              dsimp only; rw [Real.norm_eq_abs]
              exact (abs_ofLp_le_norm _ i).trans ((hMf _).trans (le_max_left _ _))
          _ = (t : ℝ) * M := by
              rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
                nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
      have hito_eq_fn : (fun ω ↦ ∑ k : Fin d,
          (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
            (fun s ω' ↦ σ (X s ω') i k) t ω) =
          indepMultiIto hB (fun k s ω' ↦ σ (X s ω') i k) t := by
        ext ω; exact (indepMultiIto_apply hB _ t ω).symm
      have hito_lp : MemLp (fun ω ↦ ∑ k : Fin d,
          (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral
            (fun s ω' ↦ σ (X s ω') i k) t ω) 2 P :=
        hito_eq_fn ▸ hB.memLp_indepMultiIto hcB hσ_bi t
      exact (((memLp_const (x.ofLp i)).add hdrift_lp).add hito_lp).ae_eq (hdecomp t).symm
    exact isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _, hXi_pred,
      hX_sol.ae_continuous.mono fun _ hc ↦ hproj_cont.comp hc, hmem_X, hb_bi, hσ_bi, hdecomp⟩
  exact ⟨fun x ↦ (hex x).choose, fun x ↦ (hex x).choose_spec⟩

/-- Positive non-degenerate witness for `IsRegularZakaiData`: zero drift `b = 0` and constant
nonzero scalar dispersion `σ x = σ₀ • 1` (`σ₀ ≠ 0`) with bounded measurable `u₀` and bounded
Lipschitz `h` satisfy `IsRegularZakaiData` in every dimension `d : ℕ`. -/
theorem isRegularZakaiData_zero_drift_const_disp {d : ℕ} {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {u₀ h : Euc(d) → ℝ} (hu₀_meas : Measurable u₀) (hu₀_bdd : ∃ U₀ : ℝ, 0 ≤ U₀ ∧ ∀ x, |u₀ x| ≤ U₀)
    (hh_bdd : ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ x, |h x| ≤ H₀)
    (hh_lip : ∃ L_h : ℝ, 0 ≤ L_h ∧ ∀ x₁ x₂, |h x₁ - h x₂| ≤ L_h * ‖x₁ - x₂‖) :
    IsRegularZakaiData (0 : Euc(d) → Euc(d))
      (fun _ ↦ σ₀ • (1 : Matrix (Fin d) (Fin d) ℝ)) u₀ h := by
  have ha_eq : (σ₀ • (1 : Matrix (Fin d) (Fin d) ℝ)) * (σ₀ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ =
      (σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.transpose_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Matrix.transpose_one, mul_one, smul_smul, ← sq]
  have hquad (ξ : Euc(d)) : ∑ i : Fin d, ∑ j : Fin d,
      ((σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * ξ.ofLp i * ξ.ofLp j =
        σ₀ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_sq_eq_sum_ofLp_sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne' hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [Matrix.one_apply_eq, sq]; ring
  have hp0 (k : Fin d) : eucCoordPartial k (0 : Euc(d) → ℝ) = 0 := eucCoordPartial_const k 0
  refine ⟨⟨σ₀ ^ 2, σ₀ ^ 2, sq_pos_of_ne_zero hσ₀, le_rfl, fun _ ξ ↦ ?_⟩,
    fun _ ↦ contDiff_const, fun _ _ ↦ by simp only [ha_eq]; exact contDiff_const,
    ⟨σ₀ ^ 2, sq_nonneg σ₀, fun _ _ ↦ by simp [sq_nonneg σ₀], fun _ _ _ ↦ by simp [sq_nonneg σ₀],
      fun _ _ _ _ ↦ by simp [eucCoordPartial_const, sq_nonneg σ₀],
      fun _ _ _ _ _ ↦ by simp [eucCoordPartial_const, hp0, sq_nonneg σ₀],
      fun _ i j ↦ by simp only [ha_eq]; by_cases hij : i = j <;> simp [hij, sq_nonneg σ₀],
      fun _ _ _ _ ↦ by simp [sq_nonneg σ₀],
      fun _ _ _ _ _ ↦ by simp [eucCoordPartial_const, sq_nonneg σ₀],
      fun _ _ _ _ _ _ ↦ by simp [eucCoordPartial_const, hp0, sq_nonneg σ₀]⟩,
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩, hu₀_meas, hu₀_bdd, hh_bdd, hh_lip⟩
  simp only [ha_eq, hquad]; exact ⟨le_rfl, le_rfl⟩
end RegularZakaiDataAPI
/-! ### 3. Jointly Measurable Weak Zakai SPDE Solutions -/
/-- **Jointly measurable weak solution of the Zakai SPDE** on $[0, 1] \times \mathbb{R}^d$:
combines `IsZakaiSPDESolution` with $(\mathrm{Leb} \otimes P_1)$-a.e. strong measurability of each
slice $u(t, \cdot, \cdot)$ ($t \in [0, 1]$) and joint $(\lambda_{(0, 1]} \otimes \mathrm{Leb}
\otimes P_1)$-a.e. strong measurability on $(0, 1] \times \mathbb{R}^d \times \Omega$. -/
def IsMeasurableZakaiSPDESolution {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ) (u₀ h : Euc(d) → ℝ)
    (u : ℝ≥0 → Euc(d) → Ω → ℝ) : Prop :=
  IsZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u ∧
    (∀ t ≤ (1 : ℝ≥0), AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁)) ∧
    AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
      ((nnvolume.restrict (Set.Ioc 0 1)).prod (volume.prod P₁))
section MeasurableZakaiProjections
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱY : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
  {P₁ : Measure Ω} {hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁}
  {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ}
  {u₀ h : Euc(d) → ℝ} {u : ℝ≥0 → Euc(d) → Ω → ℝ}
/-- Definitional unfolding of `IsMeasurableZakaiSPDESolution`. -/
theorem isMeasurableZakaiSPDESolution_def (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ)
    (P₁ : Measure Ω) (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ h : Euc(d) → ℝ) (u : ℝ≥0 → Euc(d) → Ω → ℝ) :
    IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u =
      (IsZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u ∧
        (∀ t ≤ (1 : ℝ≥0), AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁)) ∧
        AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
          ((nnvolume.restrict (Set.Ioc 0 1)).prod (volume.prod P₁))) := by rfl

/-- Unfolding equivalence for `IsMeasurableZakaiSPDESolution`. -/
@[grind =] theorem isMeasurableZakaiSPDESolution_iff :
    IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u ↔
      IsZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u ∧
        (∀ t ≤ (1 : ℝ≥0), AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁)) ∧
        AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
          ((nnvolume.restrict (Set.Ioc 0 1)).prod (volume.prod P₁)) := by rfl

/-- Underlying `IsZakaiSPDESolution` of an `IsMeasurableZakaiSPDESolution`. -/
theorem IsMeasurableZakaiSPDESolution.isZakaiSPDESolution
    (hu : IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u) :
    IsZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u := hu.1

/-- Fixed-time $(\mathrm{Leb} \otimes P_1)$ measurability of `IsMeasurableZakaiSPDESolution`. -/
theorem IsMeasurableZakaiSPDESolution.aestronglyMeasurable_slice
    (hu : IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u) {t : ℝ≥0} (ht : t ≤ (1 : ℝ≥0)) :
    AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁) := hu.2.1 t ht

/-- Joint space-time-sample measurability on $(0, 1] \times \mathbb{R}^d \times \Omega$. -/
theorem IsMeasurableZakaiSPDESolution.aestronglyMeasurable_joint
    (hu : IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
      ((nnvolume.restrict (Set.Ioc 0 1)).prod (volume.prod P₁)) := hu.2.2
end MeasurableZakaiProjections

/-- **Weak test-function solution of the perturbed Zakai SPDE** on $[0, T_{\max}] \times
\mathbb{R}^d$ with zero-order potential $V$:
$\mathrm{d}u_t = (\mathcal{L}^* u_t + V u_t)\,\mathrm{d}t + h u_t\,\mathrm{d}Y_t$. -/
def IsZakaiSPDESolutionOn {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Tmax : ℝ≥0) (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ) (V u₀ h : Euc(d) → ℝ)
    (u : ℝ≥0 → Euc(d) → Ω → ℝ) : Prop :=
  (∀ t ≤ Tmax, ∀ x, StronglyMeasurable[ℱY t] (u t x) ∧ MemLp (u t x) 2 P₁) ∧
  (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≤ Tmax, ∀ x, ∫ ω, (u t x ω) ^ 2 ∂P₁ ≤ C_u * (1 + ‖x‖ ^ 2)) ∧
  (∀ t ∈ Set.Ioc (0 : ℝ≥0) Tmax, ∀ x₀,
    Filter.Tendsto (fun x ↦ eLpNorm (u t x - u t x₀) 2 P₁) (nhds x₀) (nhds 0)) ∧
  (∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    BrownianIntegrable ℱY P₁ (fun s ω ↦ if s ≤ Tmax then ∫ x, h x * u s x ω * φ x else 0) ∧
    ∀ t ≤ Tmax, (fun ω ↦ ∫ x, u t x ω * φ x) =ᵐ[P₁] fun ω ↦ (∫ x, u₀ x * φ x) +
      (∫ s in Set.Ioc 0 t,
        (∫ x, u s x ω * (zakaiSignalGenerator b σ φ x + V x * φ x)) ∂nnvolume) +
      hY₁.itoIntegral (fun s ω ↦ if s ≤ Tmax then ∫ x, h x * u s x ω * φ x else 0) t ω)

/-- **Jointly measurable weak solution of the perturbed Zakai SPDE** on
$[0, T_{\max}] \times \mathbb{R}^d$. -/
def IsMeasurableZakaiSPDESolutionOn {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Tmax : ℝ≥0) (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ) (V u₀ h : Euc(d) → ℝ)
    (u : ℝ≥0 → Euc(d) → Ω → ℝ) : Prop :=
  IsZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u ∧
    (∀ t ≤ Tmax, AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁)) ∧
    AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
      ((nnvolume.restrict (Set.Ioc 0 Tmax)).prod (volume.prod P₁))

section MeasurableZakaiOnProjections
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {Tmax : ℝ≥0} {ℱY : Filtration ℝ≥0 mΩ}
  {Y : ℝ≥0 → Ω → ℝ} {P₁ : Measure Ω} {hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁}
  {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ}
  {V u₀ h : Euc(d) → ℝ} {u : ℝ≥0 → Euc(d) → Ω → ℝ}
/-- Definitional unfolding of `IsZakaiSPDESolutionOn`. -/
theorem isZakaiSPDESolutionOn_def (Tmax : ℝ≥0) (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ)
    (P₁ : Measure Ω) (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ)
    (V u₀ h : Euc(d) → ℝ) (u : ℝ≥0 → Euc(d) → Ω → ℝ) :
    IsZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u =
      ((∀ t ≤ Tmax, ∀ x, StronglyMeasurable[ℱY t] (u t x) ∧ MemLp (u t x) 2 P₁) ∧
      (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≤ Tmax, ∀ x, ∫ ω, (u t x ω) ^ 2 ∂P₁ ≤ C_u * (1 + ‖x‖ ^ 2)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) Tmax, ∀ x₀,
        Filter.Tendsto (fun x ↦ eLpNorm (u t x - u t x₀) 2 P₁) (nhds x₀) (nhds 0)) ∧
      (∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        BrownianIntegrable ℱY P₁ (fun s ω ↦ if s ≤ Tmax then ∫ x, h x * u s x ω * φ x else 0) ∧
        ∀ t ≤ Tmax, (fun ω ↦ ∫ x, u t x ω * φ x) =ᵐ[P₁] fun ω ↦ (∫ x, u₀ x * φ x) +
          (∫ s in Set.Ioc 0 t,
            (∫ x, u s x ω * (zakaiSignalGenerator b σ φ x + V x * φ x)) ∂nnvolume) +
          hY₁.itoIntegral
            (fun s ω ↦ if s ≤ Tmax then ∫ x, h x * u s x ω * φ x else 0) t ω)) := by rfl

/-- Unfolding equivalence for `IsZakaiSPDESolutionOn`. -/
@[grind =] theorem isZakaiSPDESolutionOn_iff :
    IsZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u ↔
      (∀ t ≤ Tmax, ∀ x, StronglyMeasurable[ℱY t] (u t x) ∧ MemLp (u t x) 2 P₁) ∧
      (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≤ Tmax, ∀ x, ∫ ω, (u t x ω) ^ 2 ∂P₁ ≤ C_u * (1 + ‖x‖ ^ 2)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) Tmax, ∀ x₀,
        Filter.Tendsto (fun x ↦ eLpNorm (u t x - u t x₀) 2 P₁) (nhds x₀) (nhds 0)) ∧
      (∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        BrownianIntegrable ℱY P₁ (fun s ω ↦ if s ≤ Tmax then ∫ x, h x * u s x ω * φ x else 0) ∧
        ∀ t ≤ Tmax, (fun ω ↦ ∫ x, u t x ω * φ x) =ᵐ[P₁] fun ω ↦ (∫ x, u₀ x * φ x) +
          (∫ s in Set.Ioc 0 t,
            (∫ x, u s x ω * (zakaiSignalGenerator b σ φ x + V x * φ x)) ∂nnvolume) +
          hY₁.itoIntegral
            (fun s ω ↦ if s ≤ Tmax then ∫ x, h x * u s x ω * φ x else 0) t ω) := by rfl

/-- Definitional unfolding of `IsMeasurableZakaiSPDESolutionOn`. -/
theorem isMeasurableZakaiSPDESolutionOn_def (Tmax : ℝ≥0) (ℱY : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ)
    (V u₀ h : Euc(d) → ℝ) (u : ℝ≥0 → Euc(d) → Ω → ℝ) :
    IsMeasurableZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u =
      (IsZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u ∧
        (∀ t ≤ Tmax, AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁)) ∧
        AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
          ((nnvolume.restrict (Set.Ioc 0 Tmax)).prod (volume.prod P₁))) := by rfl

/-- Unfolding equivalence for `IsMeasurableZakaiSPDESolutionOn`. -/
@[grind =] theorem isMeasurableZakaiSPDESolutionOn_iff :
    IsMeasurableZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u ↔
      IsZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u ∧
        (∀ t ≤ Tmax, AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁)) ∧
        AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
          ((nnvolume.restrict (Set.Ioc 0 Tmax)).prod (volume.prod P₁)) := by rfl

/-- Underlying `IsZakaiSPDESolutionOn` of an `IsMeasurableZakaiSPDESolutionOn`. -/
theorem IsMeasurableZakaiSPDESolutionOn.isZakaiSPDESolutionOn
    (hu : IsMeasurableZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u) :
    IsZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u := hu.1

/-- Fixed-time $(\mathrm{Leb} \otimes P_1)$ measurability of `IsMeasurableZakaiSPDESolutionOn`. -/
theorem IsMeasurableZakaiSPDESolutionOn.aestronglyMeasurable_slice
    (hu : IsMeasurableZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u) {t : ℝ≥0}
    (ht : t ≤ Tmax) : AEStronglyMeasurable (Function.uncurry (u t)) (volume.prod P₁) := hu.2.1 t ht

/-- Joint space-time-sample measurability on $(0, T_{\max}] \times \mathbb{R}^d \times \Omega$. -/
theorem IsMeasurableZakaiSPDESolutionOn.aestronglyMeasurable_joint
    (hu : IsMeasurableZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Euc(d) × Ω ↦ u p.1 p.2.1 p.2.2)
      ((nnvolume.restrict (Set.Ioc 0 Tmax)).prod (volume.prod P₁)) := hu.2.2

/-- At horizon `Tmax = 1` and zero potential `V = 0`, `IsMeasurableZakaiSPDESolutionOn` coincides
equivalently with `IsMeasurableZakaiSPDESolution`. -/
theorem isMeasurableZakaiSPDESolutionOn_one_zero_iff :
    IsMeasurableZakaiSPDESolutionOn 1 ℱY Y P₁ hY₁ b σ 0 u₀ h u ↔
      IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u := by
  simp only [isMeasurableZakaiSPDESolutionOn_iff, isMeasurableZakaiSPDESolution_iff,
    isZakaiSPDESolutionOn_iff, isZakaiSPDESolution_iff, Pi.zero_apply, zero_mul, add_zero]
end MeasurableZakaiOnProjections

/-! ### 4. Unified Kunita–Pardoux–Benth Well-Posedness Megatheorem and Corollaries -/
/-- **Kunita–Pardoux–Benth Well-Posedness and Stochastic Feynman–Kac Theorem for Linear Parabolic
Zakai SPDEs** (E. Pardoux, *Stochastic partial differential equations and filtering of diffusion
processes*, *Stochastics* 3 (1979), 127–167, Theorems 3.1–3.2 and §4,
DOI `10.1080/17442507908833142`; H. Kunita, *Stochastic partial differential equations connected
with nonlinear filtering*, in *Nonlinear Filtering and Stochastic Control*, *Lecture Notes in
Math.* 972, Springer, 1982, pp. 100–169, Theorems 2.1–2.2 and eq. (1.4),
DOI `10.1007/BFb0064860`; H. Kunita, *Cauchy problem for stochastic partial differential equations
arising in nonlinear filtering theory*, *Systems Control Lett.* 1 (1981), 37–41, Theorem 1,
DOI `10.1016/S0167-6911(81)80010-2`; F. E. Benth, T. Deck, J. Potthoff, and G. Våge, *Explicit
strong solutions of SPDE's with applications to non-linear filtering*, *Acta Appl. Math.* 51 (1998),
215–242, Theorem 2.2 and eq. (2.9), DOI `10.1023/A:1005801725093`; A. Bain and D. Crisan,
*Fundamentals of Stochastic Filtering*, Springer, 2009, Ch. 7,
DOI `10.1007/978-0-387-76896-0`): on any finite horizon $[0, T_{\max}]$
($T_{\max} \in \mathbb{R}_{\ge 0}$), for regular uniformly elliptic Zakai data
$(b, \sigma, u_0, h)$, bounded globally Lipschitz zero-order potential $V$, and any auxiliary
adjoint Itô diffusion family $\xi = (\xi^x)_{x \in \mathbb{R}^d}$ driven by
$(\mathrm{zakaiAdjointDrift}\ b\ \sigma, \sigma)$, there exists a jointly measurable weak solution
$u$ of the perturbed Zakai SPDE on $[0, T_{\max}] \times \mathbb{R}^d$, and every jointly
measurable weak solution $v$ agrees $P_1$-almost surely at every
$(T, x) \in (0, T_{\max}] \times \mathbb{R}^d$ with `zakaiFeynmanKac` with effective potential
`zakaiAdjointPotential b σ + V`. -/
megatheorem kunita_pardoux_benth_zakai_wellposed
    {d : ℕ} {Ω₀ Ω : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {B₀ : Fin d → ℝ≥0 → Ω₀ → ℝ} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
    (hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ B₀ k t ω₀))
    {ℱY : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ} {P₁ : Measure Ω}
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω))
    (Tmax : ℝ≥0)
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ} {V u₀ h : Euc(d) → ℝ}
    (hdata : IsRegularZakaiData b σ u₀ h)
    (hV_bdd : ∃ V₀ : ℝ, 0 ≤ V₀ ∧ ∀ x, |V x| ≤ V₀)
    (hV_lip : ∃ L_V : ℝ, 0 ≤ L_V ∧ ∀ x₁ x₂, |V x₁ - V x₂| ≤ L_V * ‖x₁ - x₂‖)
    {ξ : Euc(d) → ℝ≥0 → Ω₀ → Euc(d)}
    (hξ : ∀ x : Euc(d), IsMultiItoSDESolution ℱ₀ B₀ P₀
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (zakaiAdjointDrift b σ) σ (fun _ ↦ x)
      (ξ x)) :
    ∃ u : ℝ≥0 → Euc(d) → Ω → ℝ,
      IsMeasurableZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h u ∧
        ∀ v : ℝ≥0 → Euc(d) → Ω → ℝ,
          IsMeasurableZakaiSPDESolutionOn Tmax ℱY Y P₁ hY₁ b σ V u₀ h v →
          ∀ T ∈ Set.Ioc (0 : ℝ≥0) Tmax, ∀ x : Euc(d),
            v T x =ᵐ[P₁]
              zakaiFeynmanKac P₀ hY₁.toIsPreBrownianReal
                (zakaiAdjointPotential b σ + V) u₀ h ξ T x

/-- **Kunita–Pardoux Zakai SPDE Existence Theorem** (E. Pardoux, *Stochastic partial differential
equations and filtering of diffusion processes*, *Stochastics* 3 (1979), 127–167; H. Kunita,
*Stochastic partial differential equations connected with nonlinear filtering*, in *Nonlinear
Filtering and Stochastic Control*, *Lecture Notes in Math.* 972, Springer, 1982, pp. 100–169;
H. Kunita, *Cauchy problem for stochastic partial differential equations arising in nonlinear
filtering theory*, *Systems Control Lett.* 1 (1981), 37–41; A. Bain and D. Crisan, *Fundamentals
of Stochastic Filtering*, Springer, 2009): deduced from `kunita_pardoux_benth_zakai_wellposed` at
$T_{\max} = 1$, $V = 0$ by constructing the auxiliary adjoint Itô diffusion on canonical Wiener
space via Picard iteration (`IsRegularZakaiData.exists_adjoint_isMultiItoSDESolution`). -/
@[megatheorem_corollary] theorem kunita_pardoux_zakai_exists {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω)) {b : Euc(d) → Euc(d)}
    {σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ} {u₀ h : Euc(d) → ℝ}
    (hdata : IsRegularZakaiData b σ u₀ h) :
    ∃ u : ℝ≥0 → Euc(d) → Ω → ℝ, IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u := by
  obtain ⟨ξ, hξ⟩ := hdata.exists_adjoint_isMultiItoSDESolution
  obtain ⟨u, hu, _⟩ := kunita_pardoux_benth_zakai_wellposed
    isFilteredIndepPreBrownian_multiWienerCoord
    (fun k ↦ .of_forall (continuous_multiWienerCoord k)) hY₁ hY_cont 1 (V := 0) hdata
    ⟨0, le_rfl, fun _ ↦ by simp⟩ ⟨0, le_rfl, fun _ _ ↦ by simp⟩ hξ
  exact ⟨u, isMeasurableZakaiSPDESolutionOn_one_zero_iff.mp hu⟩

/-- **Benth–Kunita Stochastic Feynman–Kac Representation of the Zakai SPDE** (H. Kunita,
*Stochastic partial differential equations connected with nonlinear filtering*, in *Nonlinear
Filtering and Stochastic Control*, *Lecture Notes in Math.* 972, Springer, 1982, pp. 100–169,
eq. (1.4); F. E. Benth, T. Deck, J. Potthoff, and G. Våge, *Explicit strong solutions of SPDE's
with applications to non-linear filtering*, *Acta Appl. Math.* 51 (1998), 215–242, eq. (2.9);
E. Pardoux, *Stochastics* 3 (1979), 127–167): deduced from `kunita_pardoux_benth_zakai_wellposed`
at $T_{\max} = 1$, $V = 0$. -/
@[megatheorem_corollary] theorem benth_kunita_zakai_feynman_kac
    {d : ℕ} {Ω₀ Ω : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {B₀ : Fin d → ℝ≥0 → Ω₀ → ℝ} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
    (hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ B₀ k t ω₀))
    {ℱY : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ} {P₁ : Measure Ω}
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω))
    {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ} {u₀ h : Euc(d) → ℝ}
    (hdata : IsRegularZakaiData b σ u₀ h) {u : ℝ≥0 → Euc(d) → Ω → ℝ}
    (hu : IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u) {ξ : Euc(d) → ℝ≥0 → Ω₀ → Euc(d)}
    (hξ : ∀ x : Euc(d), IsMultiItoSDESolution ℱ₀ B₀ P₀
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x))
    {T : ℝ≥0} (hT : T ∈ Set.Ioc (0 : ℝ≥0) 1) (x : Euc(d)) :
    u T x =ᵐ[P₁]
      zakaiFeynmanKac P₀ hY₁.toIsPreBrownianReal (zakaiAdjointPotential b σ) u₀ h ξ T x := by
  obtain ⟨_, _, hrep⟩ := kunita_pardoux_benth_zakai_wellposed hB₀ hB₀_cont hY₁ hY_cont 1 (V := 0)
    hdata ⟨0, le_rfl, fun _ ↦ by simp⟩ ⟨0, le_rfl, fun _ _ ↦ by simp⟩ hξ
  simpa only [add_zero] using hrep u (isMeasurableZakaiSPDESolutionOn_one_zero_iff.mpr hu) T hT x
section MegatheoremCorollaries
variable {d : ℕ} {Ω₀ Ω : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {ℱ₀ : Filtration ℝ≥0 mΩ₀} {B₀ : Fin d → ℝ≥0 → Ω₀ → ℝ} {P₀ : Measure Ω₀}
  [IsProbabilityMeasure P₀] {ℱY : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ} {P₁ : Measure Ω}
  {hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁}
  {b : Euc(d) → Euc(d)} {σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ} {u₀ h : Euc(d) → ℝ}
/-- **Pointwise-in-$(T, x)$ $P_1$-a.s. uniqueness of jointly measurable weak Zakai solutions** on
$(0, 1] \times \mathbb{R}^d$ under `IsRegularZakaiData`. -/
@[megatheorem_corollary] theorem IsMeasurableZakaiSPDESolution.ae_eq_of_isRegularZakaiData
    (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
    (hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ B₀ k t ω₀))
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω)) (hdata : IsRegularZakaiData b σ u₀ h)
    {u₁ u₂ : ℝ≥0 → Euc(d) → Ω → ℝ} (hu₁ : IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u₁)
    (hu₂ : IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u₂)
    {ξ : Euc(d) → ℝ≥0 → Ω₀ → Euc(d)} (hξ : ∀ x : Euc(d), IsMultiItoSDESolution ℱ₀ B₀ P₀
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x))
    {T : ℝ≥0} (hT : T ∈ Set.Ioc (0 : ℝ≥0) 1) (x : Euc(d)) : u₁ T x =ᵐ[P₁] u₂ T x :=
  (benth_kunita_zakai_feynman_kac hB₀ hB₀_cont hY₁ hY_cont hdata hu₁ hξ hT x).trans
    (benth_kunita_zakai_feynman_kac hB₀ hB₀_cont hY₁ hY_cont hdata hu₂ hξ hT x).symm

/-- **$L^q(P_1)$ integrability and quantitative norm bound for weak Zakai SPDE solutions**
($1 \le q < \infty$, $T \in (0, 1]$) via `benth_kunita_zakai_feynman_kac`. -/
@[megatheorem_corollary] theorem IsMeasurableZakaiSPDESolution.memLp_of_isRegularZakaiData
    (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
    (hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ B₀ k t ω₀))
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω)) (hdata : IsRegularZakaiData b σ u₀ h)
    {u : ℝ≥0 → Euc(d) → Ω → ℝ} (hu : IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u)
    {ξ : Euc(d) → ℝ≥0 → Ω₀ → Euc(d)} (hξ : ∀ x : Euc(d), IsMultiItoSDESolution ℱ₀ B₀ P₀
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x))
    {U₀ C₀ H₀ q : ℝ} (hq : 1 ≤ q) (hU₀ : 0 ≤ U₀) (hu₀_bdd : ∀ y, |u₀ y| ≤ U₀)
    (hc_bdd : ∀ y, |zakaiAdjointPotential b σ y| ≤ C₀) (hH₀ : 0 ≤ H₀) (hh_bdd : ∀ y, |h y| ≤ H₀)
    {T : ℝ≥0} (hT : T ∈ Set.Ioc (0 : ℝ≥0) 1) (x : Euc(d)) :
    MemLp (u T x) (ENNReal.ofReal q) P₁ ∧ (eLpNorm (u T x) (ENNReal.ofReal q) P₁).toReal ≤
      U₀ * Real.exp ((T : ℝ) * (C₀ + (q - 1) * H₀ ^ 2 / 2)) := by
  have heq := benth_kunita_zakai_feynman_kac hB₀ hB₀_cont hY₁ hY_cont hdata hu hξ hT x
  obtain ⟨hmem, hle⟩ := eLpNorm_toReal_zakaiFeynmanKac_le P₀ hY₁.toIsPreBrownianReal T x hq
    hdata.2.2.2.2.2.1 hU₀ hu₀_bdd hdata.continuous_zakaiAdjointPotential hc_bdd hdata.continuous_h
    hH₀ hh_bdd (fun t ↦ ((hξ x).memLp t).aestronglyMeasurable) (hξ x).ae_continuous
  exact ⟨hmem.ae_eq heq.symm, (congrArg ENNReal.toReal (eLpNorm_congr_ae heq)).trans_le hle⟩

/-- **Combined existence and stochastic Feynman–Kac representation** on
$[0, 1] \times \mathbb{R}^d$. -/
@[megatheorem_corollary] theorem exists_zakaiFeynmanKac_solution
    (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
    (hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ B₀ k t ω₀))
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω)) (hdata : IsRegularZakaiData b σ u₀ h)
    {ξ : Euc(d) → ℝ≥0 → Ω₀ → Euc(d)} (hξ : ∀ x : Euc(d), IsMultiItoSDESolution ℱ₀ B₀ P₀
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (zakaiAdjointDrift b σ) σ (fun _ ↦ x)
      (ξ x)) :
    ∃ u : ℝ≥0 → Euc(d) → Ω → ℝ, IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u ∧
      ∀ T ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ x : Euc(d), u T x =ᵐ[P₁]
        zakaiFeynmanKac P₀ hY₁.toIsPreBrownianReal (zakaiAdjointPotential b σ) u₀ h ξ T x := by
  obtain ⟨u, hu⟩ := kunita_pardoux_zakai_exists ℱY Y P₁ hY₁ hY_cont hdata
  exact ⟨u, hu, fun T hT x ↦
    benth_kunita_zakai_feynman_kac hB₀ hB₀_cont hY₁ hY_cont hdata hu hξ hT x⟩
end MegatheoremCorollaries

/-! ### 5. Unconditional Zero-Signal Base Case and Positive-Time Sharpness Counterexample -/

/-- **Unconditional zero-signal base case** (proved under standard Lean axioms alone): for bounded
continuous $u_0 \colon \mathbb{R}^d \to \mathbb{R}$ and $b = 0$, $\sigma = 0$, $h = 0$, the
stationary profile $u(t, x, \omega) = u_0(x)$ solves `IsMeasurableZakaiSPDESolution` and agrees
$P_1$-a.s. with `zakaiFeynmanKac` along $\xi^x_t(\omega_0) = x$. -/
theorem isMeasurableZakaiSPDESolution_const_zero_signal
    {d : ℕ} {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] {mΩ : MeasurableSpace Ω}
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ)
    (P₁ : Measure Ω) (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω)) {u₀ : Euc(d) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_bdd : ∃ U₀ : ℝ, 0 ≤ U₀ ∧ ∀ x, |u₀ x| ≤ U₀) :
    IsMeasurableZakaiSPDESolution ℱY Y P₁ hY₁ 0 0 u₀ 0 (fun _ x _ ↦ u₀ x) ∧
      ∀ (T : ℝ≥0) (x : Euc(d)), (fun _ : Ω ↦ u₀ x) =ᵐ[P₁]
        zakaiFeynmanKac P₀ hY₁.toIsPreBrownianReal 0 u₀ 0 (fun y _ _ ↦ y) T x := by
  have := hY₁.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨U₀, _, hU₀⟩ := hu₀_bdd
  refine ⟨⟨isZakaiSPDESolution_iff.mpr
      ⟨fun _ _ x ↦ ⟨stronglyMeasurable_const, memLp_const (u₀ x)⟩,
        ⟨U₀ ^ 2, sq_nonneg U₀, fun _ _ x ↦ ?_⟩, fun _ _ x₀ ↦ ?_, fun φ _ _ ↦ ?_⟩,
    fun _ _ ↦ (hu₀_cont.measurable.comp measurable_fst).aestronglyMeasurable,
    (hu₀_cont.measurable.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable⟩,
    fun T x ↦ ?_⟩
  · simp only [integral_const, probReal_univ, one_smul]
    exact (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU₀ x) 2 : (u₀ x) ^ 2 ≤ U₀ ^ 2
      ).trans (le_mul_of_one_le_right (sq_nonneg U₀) (by linarith [sq_nonneg ‖x‖]))
  · have hnorm (x : Euc(d)) :
        eLpNorm ((fun _ : Ω ↦ u₀ x) - (fun _ : Ω ↦ u₀ x₀)) 2 P₁ = ‖u₀ x - u₀ x₀‖ₑ := by
      change eLpNorm (fun _ : Ω ↦ u₀ x - u₀ x₀) 2 P₁ = _
      rw [eLpNorm_const (c := u₀ x - u₀ x₀) (by norm_num) (NeZero.ne P₁), measure_univ,
        ENNReal.one_rpow, mul_one]
    simp_rw [hnorm]
    have htend : Tendsto (fun x ↦ ‖u₀ x - u₀ x₀‖ₑ) (𝓝 x₀) (𝓝 ‖u₀ x₀ - u₀ x₀‖ₑ) :=
      (continuous_eNorm.comp (hu₀_cont.sub continuous_const)).tendsto x₀
    simpa only [sub_self, eNorm_zero] using htend
  · rw [show (fun (s : ℝ≥0) (_ω : Ω) ↦ if s ≤ 1 then ∫ x, (0 : Euc(d) → ℝ) x * u₀ x * φ x else 0) =
        (0 : ℝ≥0 → Ω → ℝ) by ext; simp]
    refine ⟨(TauCeti.brownianIntegrable_const_iff (ξ := 0)).mpr ⟨stronglyMeasurable_zero,
      MemLp.zero⟩, fun t _ ↦ ?_⟩
    filter_upwards [(hY₁.itoIntegral_zero_indist hY_cont).ae_eq_eval t] with ω hω
    simp [zakaiSignalGenerator_apply, hω]
  · filter_upwards [ae_ae_parametricWienerIntegral_zero P₀ hY₁.toIsPreBrownianReal T] with ω hω
    rw [zakaiFeynmanKac_apply]
    have hcongr : (fun ω₀ : Ω₀ ↦ u₀ x * Real.exp (∫ _s in (0 : ℝ)..(T : ℝ), (0 : Euc(d) → ℝ) x) *
        Real.exp (hY₁.toIsPreBrownianReal.parametricWienerIntegral P₀ T
          (fun _ ↦ toLpTimeMeasure T (fun _ ↦ (0 : Euc(d) → ℝ) x)) ω₀ ω -
          ‖toLpTimeMeasure T (fun _ ↦ (0 : Euc(d) → ℝ) x)‖ ^ 2 / 2)) =ᵐ[P₀] fun _ ↦ u₀ x := by
      have h0 : (fun _ : ℝ≥0 ↦ (0 : Euc(d) → ℝ) x) = 0 := rfl
      simp_rw [h0, toLpTimeMeasure_zero]; exact hω.mono fun _ hω₀ ↦ by simp [hω₀]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- **Sharpness counterexample at $T = 0$** (`0 ∉ Set.Ioc 0 1`, proved under standard Lean axioms
alone): on $d = 1$ and `MultiWienerSpace (Fin 1)` with regular Zakai data $b = 0$, $\sigma = 1$,
$u_0 = 0$, $h = 0$, there exist $\xi$ and $u$ satisfying every hypothesis of
`benth_kunita_zakai_feynman_kac` except $T \in (0, 1]$, while $u(0, 0)$ fails to agree a.s. with
`zakaiFeynmanKac` at $(0, 0)$. -/
theorem exists_not_zakai_feynman_kac_at_zero :
    let P := multiWienerMeasure (Fin 1); let ℱ := multiWienerFiltration (Fin 1)
    let B := multiWienerCoord (κ := Fin 1)
    let hY₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0
    let b : Euc(1) → Euc(1) := 0; let σ : Euc(1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ∃ (hB₀ : IsFilteredIndepPreBrownian ℱ B P)
      (ξ : Euc(1) → ℝ≥0 → MultiWienerSpace (Fin 1) → Euc(1))
      (u : ℝ≥0 → Euc(1) → MultiWienerSpace (Fin 1) → ℝ),
      (∀ k : Fin 1, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ B k t ω₀)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ B 0 t ω)) ∧ IsRegularZakaiData b σ 0 0 ∧
      IsMeasurableZakaiSPDESolution ℱ (B 0) P hY₁ b σ 0 0 u ∧
      (∀ x : Euc(1), IsMultiItoSDESolution ℱ B P (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k)
        (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x)) ∧
      ¬ (u 0 0 =ᵐ[P]
        zakaiFeynmanKac P hY₁.toIsPreBrownianReal (zakaiAdjointPotential b σ) 0 0 ξ 0 0) := by
  classical
  intro P ℱ B hY₁ b σ
  let hB₀ : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWienerCoord
  let ξ (x : Euc(1)) (t : ℝ≥0) (ω₀ : MultiWienerSpace (Fin 1)) : Euc(1) :=
    x + WithLp.toLp 2 (fun i : Fin 1 ↦ B i t ω₀)
  let u (t : ℝ≥0) (x : Euc(1)) (_ : MultiWienerSpace (Fin 1)) : ℝ :=
    if t = 0 ∧ x = 0 then 1 else 0
  have hB_cont (k : Fin 1) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  refine ⟨hB₀, ξ, u, hB_cont, hB_cont 0, ?_, ?_, ?_, ?_⟩
  · simpa only [one_smul] using isRegularZakaiData_zero_drift_const_disp (d := 1) (σ₀ := 1)
      (u₀ := 0) (h := 0) one_ne_zero measurable_const ⟨0, le_rfl, fun _ ↦ by simp⟩
      ⟨0, le_rfl, fun _ ↦ by simp⟩ ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  · refine ⟨isZakaiSPDESolution_iff.mpr ⟨fun _ _ _ ↦ ⟨stronglyMeasurable_const, memLp_const _⟩,
      ⟨1, zero_le_one, fun t _ x ↦ ?_⟩, fun t ht _ ↦ ?_, fun φ _ _ ↦ ?_⟩, fun t _ ↦ ?_, ?_⟩
    · dsimp only [u]; simp only [integral_const, probReal_univ, one_smul]
      exact (by split_ifs <;> norm_num : (if t = 0 ∧ x = 0 then (1 : ℝ) else 0) ^ 2 ≤ 1).trans
        (by linarith [sq_nonneg ‖x‖])
    · have hu_t (x : Euc(1)) : u t x = 0 := by ext ω; simp [u, ht.1.ne']
      simp_rw [hu_t, sub_zero, eLpNorm_zero]; exact tendsto_const_nhds
    · rw [show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
          if s ≤ 1 then ∫ x, (0 : Euc(1) → ℝ) x * u s x ω * φ x else 0) =
          (0 : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ) by ext; simp]
      refine ⟨(TauCeti.brownianIntegrable_const_iff (ξ := 0)).mpr
        ⟨stronglyMeasurable_zero, MemLp.zero⟩, fun t _ ↦ ?_⟩
      have hut_int (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) (ψ : Euc(1) → ℝ) :
          ∫ x, u s x ω * ψ x = 0 := by
        refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (by simp)
        filter_upwards [compl_mem_ae_iff.mpr
          (measure_singleton 0 : (volume : Measure Euc(1)) {0} = 0)] with x hx
        simp [u, Set.mem_compl_singleton_iff.mp hx]
      filter_upwards [(hY₁.itoIntegral_zero_indist (hB_cont 0)).ae_eq_eval t] with ω hω
      simp [hut_int, hω]
    · have hmeas_set : MeasurableSet ({x : Euc(1) | t = 0 ∧ x = 0} ×ˢ
          (Set.univ : Set (MultiWienerSpace (Fin 1)))) := by
        by_cases ht0 : t = 0
        · simp only [ht0, true_and]; exact (measurableSet_singleton 0).prod MeasurableSet.univ
        · simp [ht0]
      rw [show Function.uncurry (u t) =
          Set.indicator ({x : Euc(1) | t = 0 ∧ x = 0} ×ˢ Set.univ) (fun _ ↦ (1 : ℝ)) by
        ext ⟨x, _⟩; by_cases h : t = 0 ∧ x = 0 <;> simp [u, h]]
      exact (stronglyMeasurable_const.indicator hmeas_set).aestronglyMeasurable
    · rw [show (fun p : ℝ≥0 × Euc(1) × MultiWienerSpace (Fin 1) ↦ u p.1 p.2.1 p.2.2) =
          Set.indicator ({(0 : ℝ≥0)} ×ˢ ({(0 : Euc(1))} ×ˢ Set.univ)) (fun _ ↦ (1 : ℝ)) by
        ext ⟨t, x, _⟩; by_cases h : t = 0 ∧ x = 0 <;> simp [u, h]]
      exact (stronglyMeasurable_const.indicator ((measurableSet_singleton 0).prod
        ((measurableSet_singleton 0).prod MeasurableSet.univ))).aestronglyMeasurable
  · intro x; rw [show zakaiAdjointDrift b σ = 0 by ext y i; simp [b, σ]]
    refine IsMultiItoSDESolution.of_coord fun i ↦ ?_
    rcases Subsingleton.elim i 0 with rfl
    have hbi (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
      (TauCeti.brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const r⟩
    have hW_pred : IsStronglyPredictable ℱ (B 0) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (adapted_multiWienerCoord (0 : Fin 1) t).stronglyMeasurable)
        (continuous_multiWienerCoord 0)
    have hW_lp (t : ℝ≥0) : MemLp (B 0 t) 2 P := by
      simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
        memLp_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : (0 : ℝ≥0) ≤ t) 2
    refine isMultiItoProcess_iff.mpr
      ⟨stronglyMeasurable_const, memLp_const _, stronglyMeasurable_const.add hW_pred,
        .of_forall fun ω ↦ continuous_const.add (continuous_multiWienerCoord 0 ω),
        fun t ↦ (memLp_const _).add (hW_lp t), hbi 0,
        fun k ↦ by rcases Subsingleton.elim k 0 with rfl; exact hbi 1, fun t ↦ ?_⟩
    have hhc : hB₀.coord_isFilteredPreBrownianReal 0 = hY₁ := Subsingleton.elim _ _
    filter_upwards [(hY₁.itoIntegral_one_indist (hB_cont 0)).ae_eq_eval t] with ω h1
    have h1' : (hB₀.coord_isFilteredPreBrownianReal 0).itoIntegral 1 t ω = B 0 t ω := hhc ▸ h1
    simp only [ξ, Pi.zero_apply, PiLp.zero_apply, PiLp.add_apply, integral_zero, add_zero,
      Fin.sum_univ_one, σ, Matrix.one_apply_eq]
    exact congrArg (x.ofLp 0 + ·) h1'.symm
  · intro hae
    rw [show u 0 0 = fun _ ↦ (1 : ℝ) by ext; simp [u],
      show zakaiFeynmanKac P hY₁.toIsPreBrownianReal (zakaiAdjointPotential b σ) 0 0 ξ 0 0 =
        fun _ ↦ (0 : ℝ) by
        ext ω; exact zakaiFeynmanKac_zero_init P hY₁.toIsPreBrownianReal _ 0 ξ 0 0 ω] at hae
    have h10 := integral_congr_ae (μ := P) hae
    simp only [integral_const, probReal_univ, smul_zero, one_smul] at h10; norm_num at h10

private lemma integral_eucCoordPartial_line_eq_zero {d : ℕ} (k : Fin d) {φ : Euc(d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) (z : Euc(d)) :
    ∫ r : ℝ, eucCoordPartial k (eucCoordPartial k φ)
      (z + r • EuclideanSpace.single k (1 : ℝ)) = 0 := by
  let v : Euc(d) := EuclideanSpace.single k (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  let g : ℝ → ℝ := fun r ↦ eucCoordPartial k φ (z + r • v)
  have hderiv_g (r : ℝ) : HasDerivAt g (eucCoordPartial k (eucCoordPartial k φ) (z + r • v)) r := by
    have hdiff : DifferentiableAt ℝ (eucCoordPartial k φ) (z + r • v) :=
      ((contDiff_eucCoordPartial k hφ (m := 1) (by norm_num)).differentiable
        (by norm_num)).differentiableAt
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v r := by
      have hsm := (hasDerivAt_id' r).smul_const v
      rw [one_smul] at hsm; exact hsm.const_add z
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt r hline
    rw [eucCoordPartial_apply]; exact hcomp
  have h1 : HasCompactSupport (eucCoordPartial k φ) := by
    rw [eucCoordPartial_def]
    exact (hsupp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ _).map_zero
  obtain ⟨R, hR⟩ := h1.isCompact.isBounded.subset_closedBall (0 : Euc(d))
  have hg_zero_of_gt {r : ℝ} (hr : ‖z‖ + R < |r|) : g r = 0 := by
    by_contra hne
    have hmem : z + r • v ∈ Metric.closedBall (0 : Euc(d)) R :=
      hR (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have htri : |r| - ‖z‖ ≤ ‖z + r • v‖ := by
      have h1' : ‖r • v‖ ≤ ‖z + r • v‖ + ‖z‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (z + r • v) z
      rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at h1'; linarith
    linarith
  have h2 : HasCompactSupport (eucCoordPartial k (eucCoordPartial k φ)) := by
    rw [eucCoordPartial_def]
    exact (h1.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ _).map_zero
  obtain ⟨R₂, hR₂⟩ := h2.isCompact.isBounded.subset_closedBall (0 : Euc(d))
  have hg'_supp :
      HasCompactSupport (fun r ↦ eucCoordPartial k (eucCoordPartial k φ) (z + r • v)) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(‖z‖ + R₂)) (b := ‖z‖ + R₂)) fun r hr ↦ by
      have hmem : z + r • v ∈ Metric.closedBall (0 : Euc(d)) R₂ :=
        hR₂ (subset_tsupport _ (Function.mem_support.mpr hr))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have htri : |r| - ‖z‖ ≤ ‖z + r • v‖ := by
        have h1' : ‖r • v‖ ≤ ‖z + r • v‖ + ‖z‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (z + r • v) z
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at h1'; linarith
      exact abs_le.mp (by linarith)
  have hg'_int : Integrable (fun r ↦ eucCoordPartial k (eucCoordPartial k φ) (z + r • v)) volume :=
    ((contDiff_eucCoordPartial k (contDiff_eucCoordPartial k hφ (m := 1) (by norm_num)) (m := 0)
      (by norm_num)).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      ).integrable_of_hasCompactSupport hg'_supp
  have hbot : Tendsto g atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atBot.mpr ⟨-(max (‖z‖ + R) 0 + 1), fun r hr ↦
      (hg_zero_of_gt (lt_of_lt_of_le (by linarith [le_max_left (‖z‖ + R) 0])
        (neg_le_abs r))).symm⟩)
  have htop : Tendsto g atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max (‖z‖ + R) 0 + 1, fun r hr ↦
      (hg_zero_of_gt (lt_of_lt_of_le (by linarith [le_max_left (‖z‖ + R) 0])
        (le_abs_self r))).symm⟩)
  simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hderiv_g hg'_int hbot htop

private lemma integral_zakaiSignalGenerator_one_eq_zero {φ : Euc(2) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ x : Euc(2), zakaiSignalGenerator (0 : Euc(2) → Euc(2)) (fun _ ↦ 1) φ x = 0 := by
  let e : ℝ × ℝ ≃ᵐ Euc(2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have he_x (r s : ℝ) : e (r, s) = e (0, s) + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [e, EuclideanSpace.single, MeasurableEquiv.finTwoArrow]
  have he_y (r s : ℝ) : e (r, s) = e (r, 0) + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [e, EuclideanSpace.single, MeasurableEquiv.finTwoArrow]
  have hint_coord (k : Fin 2) :
      Integrable (fun p : ℝ × ℝ ↦ eucCoordPartial k (eucCoordPartial k φ) (e p)) volume := by
    have h1 : HasCompactSupport (eucCoordPartial k φ) := by
      rw [eucCoordPartial_def]
      exact (hsupp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ _).map_zero
    have h2 : HasCompactSupport (eucCoordPartial k (eucCoordPartial k φ)) := by
      rw [eucCoordPartial_def]
      exact (h1.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ _).map_zero
    have hint : Integrable (eucCoordPartial k (eucCoordPartial k φ)) volume :=
      (contDiff_eucCoordPartial k (contDiff_eucCoordPartial k hφ (m := 1) (by norm_num)) (m := 0)
        (by norm_num)).continuous.integrable_of_hasCompactSupport h2
    exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hint
  have hint0 : ∫ p : ℝ × ℝ, eucCoordPartial 0 (eucCoordPartial 0 φ) (e p) = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod_symm _ (hint_coord 0)]
    have hslice (s : ℝ) : ∫ r : ℝ, eucCoordPartial 0 (eucCoordPartial 0 φ) (e (r, s)) = 0 := by
      have heq : (fun r : ℝ ↦ eucCoordPartial 0 (eucCoordPartial 0 φ) (e (r, s))) =
          fun r ↦ eucCoordPartial 0 (eucCoordPartial 0 φ)
            (e (0, s) + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
        ext r; rw [he_x]
      rw [heq]; exact integral_eucCoordPartial_line_eq_zero 0 hφ hsupp (e (0, s))
    simp_rw [hslice, integral_zero]
  have hint1 : ∫ p : ℝ × ℝ, eucCoordPartial 1 (eucCoordPartial 1 φ) (e p) = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod _ (hint_coord 1)]
    have hslice (r : ℝ) : ∫ s : ℝ, eucCoordPartial 1 (eucCoordPartial 1 φ) (e (r, s)) = 0 := by
      have heq : (fun s : ℝ ↦ eucCoordPartial 1 (eucCoordPartial 1 φ) (e (r, s))) =
          fun s ↦ eucCoordPartial 1 (eucCoordPartial 1 φ)
            (e (r, 0) + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        ext s; rw [he_y]
      rw [heq]; exact integral_eucCoordPartial_line_eq_zero 1 hφ hsupp (e (r, 0))
    simp_rw [hslice, integral_zero]
  rw [← he_mp.integral_comp']
  have hsimp : (fun p : ℝ × ℝ ↦ zakaiSignalGenerator (0 : Euc(2) → Euc(2)) (fun _ ↦ 1) φ (e p)) =
      fun p ↦ (1 / 2 : ℝ) * (eucCoordPartial 0 (eucCoordPartial 0 φ) (e p) +
        eucCoordPartial 1 (eucCoordPartial 1 φ) (e p)) := by
    ext p
    simp [zakaiSignalGenerator_apply, eucCoordPartial_def, Fin.sum_univ_two]
  rw [hsimp, integral_const_mul, integral_add (hint_coord 0) (hint_coord 1), hint0, hint1,
    add_zero, mul_zero]

/-- **Unconditional non-degenerate positive joint-hypothesis witness** (proved under standard Lean
axioms alone): on $d = 2$ and `MultiWienerSpace (Fin 2)` with uniformly elliptic regular Zakai data
$b = 0$, $\sigma = I_2$, $u_0 \equiv 1$, $h = 0$, the 2D Brownian flow
$\xi^x_t(\omega_0) = x + B_t(\omega_0)$ and nonzero constant field $u \equiv 1$ simultaneously
satisfy every hypothesis of `benth_kunita_zakai_feynman_kac` at $T = 1 \in (0, 1]$ and $x = 0$,
and directly satisfy the Feynman–Kac identity `u 1 0 =ᵐ[P] zakaiFeynmanKac ... 1 0`. -/
private theorem exists_benth_kunita_zakai_feynman_kac_witness :
    let P := multiWienerMeasure (Fin 2); let ℱ := multiWienerFiltration (Fin 2)
    let B := multiWienerCoord (κ := Fin 2)
    let hY₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) 0
    let b : Euc(2) → Euc(2) := 0; let σ : Euc(2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let u₀ : Euc(2) → ℝ := fun _ ↦ 1
    ∃ (hB₀ : IsFilteredIndepPreBrownian ℱ B P)
      (ξ : Euc(2) → ℝ≥0 → MultiWienerSpace (Fin 2) → Euc(2))
      (u : ℝ≥0 → Euc(2) → MultiWienerSpace (Fin 2) → ℝ)
      (T : ℝ≥0),
      (∀ k : Fin 2, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ B k t ω₀)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ B 0 t ω)) ∧ IsRegularZakaiData b σ u₀ 0 ∧
      IsMeasurableZakaiSPDESolution ℱ (B 0) P hY₁ b σ u₀ 0 u ∧
      (∀ x : Euc(2), IsMultiItoSDESolution ℱ B P (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k)
        (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x)) ∧
      T ∈ Set.Ioc (0 : ℝ≥0) 1 ∧
      u T 0 =ᵐ[P]
        zakaiFeynmanKac P hY₁.toIsPreBrownianReal (zakaiAdjointPotential b σ) u₀ 0 ξ T 0 ∧
      u T 0 ≠ 0 := by
  intro P ℱ B hY₁ b σ u₀
  let hB₀ : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWienerCoord
  let ξ (x : Euc(2)) (t : ℝ≥0) (ω₀ : MultiWienerSpace (Fin 2)) : Euc(2) :=
    x + WithLp.toLp 2 (fun i : Fin 2 ↦ B i t ω₀)
  let u (_ : ℝ≥0) (_ : Euc(2)) (_ : MultiWienerSpace (Fin 2)) : ℝ := 1
  have hB_cont (k : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  refine ⟨hB₀, ξ, u, 1, hB_cont, hB_cont 0, ?_, ?_, ?_, ⟨zero_lt_one, le_rfl⟩, ?_, ?_⟩
  · simpa only [one_smul] using isRegularZakaiData_zero_drift_const_disp (d := 2) (σ₀ := 1)
      (u₀ := u₀) (h := 0) one_ne_zero measurable_const ⟨1, zero_le_one, fun _ ↦ by simp [u₀]⟩
      ⟨0, le_rfl, fun _ ↦ by simp⟩ ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  · refine ⟨isZakaiSPDESolution_iff.mpr ⟨fun _ _ _ ↦ ⟨stronglyMeasurable_const, memLp_const _⟩,
      ⟨1, zero_le_one, fun _ _ x ↦ by
        simp only [u, one_pow, integral_const, probReal_univ, one_smul]
        linarith [sq_nonneg ‖x‖]⟩,
      fun _ _ _ ↦ by simp only [u, sub_self, eLpNorm_zero]; exact tendsto_const_nhds,
      fun φ hφ hsupp ↦ ?_⟩, fun _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable,
      stronglyMeasurable_const.aestronglyMeasurable⟩
    rw [show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
        if s ≤ 1 then ∫ x, (0 : Euc(2) → ℝ) x * u s x ω * φ x else 0) =
        (0 : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) by ext; simp]
    refine ⟨(TauCeti.brownianIntegrable_const_iff (ξ := 0)).mpr
      ⟨stronglyMeasurable_zero, MemLp.zero⟩, fun t _ ↦ ?_⟩
    filter_upwards [(hY₁.itoIntegral_zero_indist (hB_cont 0)).ae_eq_eval t] with ω hω
    have hgen : ∫ x : Euc(2), zakaiSignalGenerator b σ φ x = 0 :=
      integral_zakaiSignalGenerator_one_eq_zero hφ hsupp
    simp only [u, u₀, one_mul, hgen, integral_zero, add_zero, hω, Pi.zero_apply]
  · intro x; rw [show zakaiAdjointDrift b σ = 0 by ext y i; simp [b, σ]]
    refine IsMultiItoSDESolution.of_coord fun i ↦ ?_
    have hbi (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
      (TauCeti.brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const r⟩
    have hW_pred : IsStronglyPredictable ℱ (B i) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (adapted_multiWienerCoord i t).stronglyMeasurable)
        (continuous_multiWienerCoord i)
    have hW_lp (t : ℝ≥0) : MemLp (B i t) 2 P := by
      simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
        memLp_sub_multiWienerCoord (κ := Fin 2) i (zero_le : (0 : ℝ≥0) ≤ t) 2
    refine isMultiItoProcess_iff.mpr
      ⟨stronglyMeasurable_const, memLp_const _, stronglyMeasurable_const.add hW_pred,
        .of_forall fun ω ↦ continuous_const.add (continuous_multiWienerCoord i ω),
        fun t ↦ (memLp_const _).add (hW_lp t), hbi 0,
        fun k ↦ hbi ((1 : Matrix (Fin 2) (Fin 2) ℝ) i k), fun t ↦ ?_⟩
    fin_cases i
    · filter_upwards [((hB₀.coord_isFilteredPreBrownianReal 0).itoIntegral_one_indist
          (hB_cont 0)).ae_eq_eval t,
        ((hB₀.coord_isFilteredPreBrownianReal 1).itoIntegral_zero_indist
          (hB_cont 1)).ae_eq_eval t] with ω h1 h0
      simp only [ξ, Pi.zero_apply, PiLp.zero_apply, PiLp.add_apply, integral_zero, add_zero,
        Fin.sum_univ_two, σ, Fin.isValue]
      change x.ofLp 0 + B 0 t ω = x.ofLp 0 +
        ((hB₀.coord_isFilteredPreBrownianReal 0).itoIntegral 1 t ω +
          (hB₀.coord_isFilteredPreBrownianReal 1).itoIntegral 0 t ω)
      rw [h1, h0, Pi.zero_apply, Pi.zero_apply, add_zero]
    · filter_upwards [((hB₀.coord_isFilteredPreBrownianReal 0).itoIntegral_zero_indist
          (hB_cont 0)).ae_eq_eval t,
        ((hB₀.coord_isFilteredPreBrownianReal 1).itoIntegral_one_indist
          (hB_cont 1)).ae_eq_eval t] with ω h0 h1
      simp only [ξ, Pi.zero_apply, PiLp.zero_apply, PiLp.add_apply, integral_zero, add_zero,
        Fin.sum_univ_two, σ, Fin.isValue]
      change x.ofLp 1 + B 1 t ω = x.ofLp 1 +
        ((hB₀.coord_isFilteredPreBrownianReal 0).itoIntegral 0 t ω +
          (hB₀.coord_isFilteredPreBrownianReal 1).itoIntegral 1 t ω)
      rw [h0, h1, Pi.zero_apply, Pi.zero_apply, zero_add]
  · have hpot : zakaiAdjointPotential b σ = 0 := by ext y; simp [b, σ]
    rw [hpot]
    filter_upwards [ae_ae_parametricWienerIntegral_zero P hY₁.toIsPreBrownianReal 1] with ω hω
    rw [zakaiFeynmanKac_apply]
    have h0 : ∀ ω₀' : MultiWienerSpace (Fin 2),
        (fun s : ℝ≥0 ↦ (0 : Euc(2) → ℝ) (ξ 0 (1 - s) ω₀')) = 0 := fun _ ↦ rfl
    have hcongr : (fun ω₀ : MultiWienerSpace (Fin 2) ↦
        u₀ (ξ 0 1 ω₀) * Real.exp (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ), (0 : Euc(2) → ℝ)
          (ξ 0 s.toNNReal ω₀)) *
        Real.exp (hY₁.toIsPreBrownianReal.parametricWienerIntegral P 1
          (fun ω₀' ↦ toLpTimeMeasure 1 (fun s ↦ (0 : Euc(2) → ℝ) (ξ 0 (1 - s) ω₀'))) ω₀ ω -
          ‖toLpTimeMeasure 1 (fun s ↦ (0 : Euc(2) → ℝ) (ξ 0 (1 - s) ω₀))‖ ^ 2 / 2)) =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
      simp_rw [h0, toLpTimeMeasure_zero]; exact hω.mono fun _ hω₀ ↦ by simp [u₀, hω₀]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  · intro h0
    have := congrFun h0 (Classical.arbitrary _)
    norm_num [u] at this

/-- **Unconditional zero-horizon base case** (`Tmax = 0`, proved under standard Lean axioms alone):
for arbitrary coefficients `(b, σ, V, h)` and bounded measurable `u₀`, the stationary profile
`u(t, x, ω) = u₀(x)` satisfies `IsMeasurableZakaiSPDESolutionOn 0` and verifies the full conclusion
of `kunita_pardoux_benth_zakai_wellposed` at `Tmax = 0`. -/
theorem isMeasurableZakaiSPDESolutionOn_zero_horizon
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY Y P₁)
    (hY_cont : ∀ᵐ ω ∂P₁, Continuous (fun t ↦ Y t ω))
    (b : Euc(d) → Euc(d)) (σ : Euc(d) → Matrix (Fin d) (Fin d) ℝ) (V h : Euc(d) → ℝ)
    {u₀ : Euc(d) → ℝ} (hu₀_meas : Measurable u₀)
    (hu₀_bdd : ∃ U₀ : ℝ, 0 ≤ U₀ ∧ ∀ x, |u₀ x| ≤ U₀) :
    IsMeasurableZakaiSPDESolutionOn 0 ℱY Y P₁ hY₁ b σ V u₀ h (fun _ x _ ↦ u₀ x) := by
  have := hY₁.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨U₀, _, hU₀⟩ := hu₀_bdd
  refine ⟨isZakaiSPDESolutionOn_iff.mpr
      ⟨fun _ _ x ↦ ⟨stronglyMeasurable_const, memLp_const (u₀ x)⟩,
        ⟨U₀ ^ 2, sq_nonneg U₀, fun _ _ x ↦ ?_⟩,
        fun _ ht ↦ absurd ht (by simp), fun φ _ _ ↦ ?_⟩,
    fun _ _ ↦ (hu₀_meas.comp measurable_fst).aestronglyMeasurable,
    (hu₀_meas.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable⟩
  · simp only [integral_const, probReal_univ, one_smul]
    exact (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU₀ x) 2 : (u₀ x) ^ 2 ≤ U₀ ^ 2
      ).trans (le_mul_of_one_le_right (sq_nonneg U₀) (by linarith [sq_nonneg ‖x‖]))
  · let cφ : ℝ := ∫ x, h x * u₀ x * φ x
    let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ (0 : ℝ≥0) then cφ else 0
    have hH_eq : Function.uncurry H =
        Set.indicator ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω)) (fun _ ↦ cφ) := by
      ext ⟨s, _⟩; simp [H, Set.indicator]
    have hH_pred : IsStronglyPredictable ℱY H := by
      change StronglyMeasurable[ℱY.predictable] (Function.uncurry H)
      rw [hH_eq]
      exact stronglyMeasurable_const.indicator
        (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ)
    have hH_zero (T : ℝ≥0) : Function.uncurry H =ᵐ[(timeMeasure T).prod P₁] 0 := by
      have hfst : ∀ᵐ s ∂timeMeasure T, s ≠ 0 := by
        rw [timeMeasure_def]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.1.ne'
      exact (Measure.quasiMeasurePreserving_fst.ae hfst).mono fun p hp ↦ by
        simp [Function.uncurry, H, hp]
    have hH_bi : BrownianIntegrable ℱY P₁ H := by
      refine ⟨hH_pred, fun T ↦ ?_⟩
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
      exact MemLp.zero.ae_eq (hH_zero T).symm
    refine ⟨hH_bi, fun t ht ↦ ?_⟩
    rcases nonpos_iff_eq_zero.mp ht with rfl
    have h0_pred : IsStronglyPredictable ℱY (0 : ℝ≥0 → Ω → ℝ) := stronglyMeasurable_const
    have hcongr := (hY₁.itoIntegral_congr_indist hY_cont hH_bi h0_pred hH_zero).trans
      (hY₁.itoIntegral_zero_indist hY_cont)
    filter_upwards [hcongr.ae_eq_eval 0] with ω hω
    have hH_eq' : (fun s (_ : Ω) ↦ if s ≤ (0 : ℝ≥0) then ∫ x, h x * u₀ x * φ x else 0) = H := rfl
    rw [hH_eq', hω]; simp

/-- **Sharpness counterexample beyond the horizon** (`2 ∉ Set.Ioc 0 1`, proved under standard Lean
axioms alone): on $d = 1$ and `MultiWienerSpace (Fin 1)` with `Tmax = 1`, `V = 0`, and regular
Zakai data `b = 0`, `σ = 1`, `u₀ = 0`, `h = 0`, the post-horizon perturbation
`u(t, x, ω) = 1_{t > 1}` satisfies every hypothesis of `kunita_pardoux_benth_zakai_wellposed` on
`[0, 1]`, yet fails to agree a.s. with `zakaiFeynmanKac` at `(T, x) = (2, 0)`. -/
theorem exists_not_zakai_feynman_kac_beyond_horizon :
    let P := multiWienerMeasure (Fin 1); let ℱ := multiWienerFiltration (Fin 1)
    let B := multiWienerCoord (κ := Fin 1)
    let hY₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0
    let b : Euc(1) → Euc(1) := 0; let σ : Euc(1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ∃ (hB₀ : IsFilteredIndepPreBrownian ℱ B P)
      (ξ : Euc(1) → ℝ≥0 → MultiWienerSpace (Fin 1) → Euc(1))
      (u : ℝ≥0 → Euc(1) → MultiWienerSpace (Fin 1) → ℝ),
      (∀ k : Fin 1, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ B k t ω₀)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ B 0 t ω)) ∧ IsRegularZakaiData b σ 0 0 ∧
      IsMeasurableZakaiSPDESolutionOn 1 ℱ (B 0) P hY₁ b σ 0 0 0 u ∧
      (∀ x : Euc(1), IsMultiItoSDESolution ℱ B P (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k)
        (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x)) ∧
      ¬ (u 2 0 =ᵐ[P] zakaiFeynmanKac P hY₁.toIsPreBrownianReal
        (zakaiAdjointPotential b σ + 0) 0 0 ξ 2 0) := by
  classical
  intro P ℱ B hY₁ b σ
  obtain ⟨hB₀, ξ, _, hB_cont, hY_cont, hreg, _, hξ, _⟩ := exists_not_zakai_feynman_kac_at_zero
  let u (t : ℝ≥0) (_ : Euc(1)) (_ : MultiWienerSpace (Fin 1)) : ℝ := if (1 : ℝ≥0) < t then 1 else 0
  have hu_le (t : ℝ≥0) (ht : t ≤ (1 : ℝ≥0)) : u t = 0 := by
    ext x ω; simp [u, not_lt.mpr ht]
  refine ⟨hB₀, ξ, u, hB_cont, hY_cont, hreg, ?_, hξ, ?_⟩
  · refine isMeasurableZakaiSPDESolutionOn_one_zero_iff.mpr
      ⟨isZakaiSPDESolution_iff.mpr ⟨fun t ht _ ↦ ?_, ⟨0, le_rfl, fun t ht x ↦ ?_⟩,
        fun t ht _ ↦ ?_, fun φ _ _ ↦ ?_⟩, fun t ht ↦ ?_, ?_⟩
    · simp only [hu_le t ht]; exact ⟨stronglyMeasurable_const, memLp_const 0⟩
    · simp only [hu_le t ht, Pi.zero_apply, zero_pow two_ne_zero, integral_zero, zero_mul, le_rfl]
    · simp only [hu_le t ht.2, Pi.zero_apply, sub_self, eLpNorm_zero]; exact tendsto_const_nhds
    · rw [show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
            if s ≤ 1 then ∫ x, (0 : Euc(1) → ℝ) x * u s x ω * φ x else 0) =
            (0 : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ) by ext; simp]
      refine ⟨(TauCeti.brownianIntegrable_const_iff (ξ := 0)).mpr
        ⟨stronglyMeasurable_zero, MemLp.zero⟩, fun t ht ↦ ?_⟩
      filter_upwards [(hY₁.itoIntegral_zero_indist hY_cont).ae_eq_eval t] with ω hω
      have hts : ∫ s in Set.Ioc 0 t,
          (∫ x, u s x ω * zakaiSignalGenerator b σ φ x) ∂nnvolume = 0 := by
        refine (setIntegral_congr_ae (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioc
          (.of_forall fun s hs ↦ ?_)).trans (integral_zero ℝ≥0 ℝ)
        simp [hu_le s (hs.2.trans ht)]
      rw [hts, hω]; simp [hu_le t ht]
    · simp only [hu_le t ht]; exact stronglyMeasurable_const.aestronglyMeasurable
    · rw [show (fun p : ℝ≥0 × Euc(1) × MultiWienerSpace (Fin 1) ↦ u p.1 p.2.1 p.2.2) =
          Set.indicator (Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set (Euc(1) × MultiWienerSpace (Fin 1))))
            (fun _ ↦ (1 : ℝ)) by
        ext ⟨t, _, _⟩; by_cases h : (1 : ℝ≥0) < t <;> simp [u, h]]
      exact (stronglyMeasurable_const.indicator
        (measurableSet_Ioi.prod MeasurableSet.univ)).aestronglyMeasurable
  · intro hae
    rw [show u 2 0 = fun _ ↦ (1 : ℝ) by ext; simp [u],
      show zakaiFeynmanKac P hY₁.toIsPreBrownianReal
          (zakaiAdjointPotential b σ + 0) 0 0 ξ 2 0 = fun _ ↦ (0 : ℝ) by
        ext ω; exact zakaiFeynmanKac_zero_init P hY₁.toIsPreBrownianReal _ 0 ξ 2 0 ω] at hae
    have h10 := integral_congr_ae (μ := P) hae
    simp only [integral_const, probReal_univ, smul_zero, one_smul] at h10; norm_num at h10

/-- **Unconditional non-degenerate positive joint-hypothesis witness** for
`kunita_pardoux_benth_zakai_wellposed` (proved under standard Lean axioms alone): on $d = 2$ and
`MultiWienerSpace (Fin 2)` with horizon `Tmax = 2`, nonzero potential `V ≡ 1`, regular data
`b = 0`, `σ = I_2`, `u₀ ≡ 1`, `h = 0`, the 2D Brownian flow `ξ^x_t = x + B_t` and exponential field
`u(t, x, ω) = exp(t)` satisfy every hypothesis of `kunita_pardoux_benth_zakai_wellposed` and
directly satisfy the Feynman–Kac identity at `(T, x) = (2, 0)` with `u 2 0 ≠ 0`. -/
private theorem exists_kunita_pardoux_benth_zakai_wellposed_witness :
    let P := multiWienerMeasure (Fin 2); let ℱ := multiWienerFiltration (Fin 2)
    let B := multiWienerCoord (κ := Fin 2)
    let hY₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) 0
    let b : Euc(2) → Euc(2) := 0; let σ : Euc(2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let V : Euc(2) → ℝ := fun _ ↦ 1; let u₀ : Euc(2) → ℝ := fun _ ↦ 1
    ∃ (hB₀ : IsFilteredIndepPreBrownian ℱ B P)
      (ξ : Euc(2) → ℝ≥0 → MultiWienerSpace (Fin 2) → Euc(2))
      (u : ℝ≥0 → Euc(2) → MultiWienerSpace (Fin 2) → ℝ),
      (∀ k : Fin 2, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ B k t ω₀)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ B 0 t ω)) ∧ IsRegularZakaiData b σ u₀ 0 ∧
      (∃ V₀ : ℝ, 0 ≤ V₀ ∧ ∀ x, |V x| ≤ V₀) ∧
      (∃ L_V : ℝ, 0 ≤ L_V ∧ ∀ x₁ x₂, |V x₁ - V x₂| ≤ L_V * ‖x₁ - x₂‖) ∧
      IsMeasurableZakaiSPDESolutionOn 2 ℱ (B 0) P hY₁ b σ V u₀ 0 u ∧
      (∀ x : Euc(2), IsMultiItoSDESolution ℱ B P (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k)
        (zakaiAdjointDrift b σ) σ (fun _ ↦ x) (ξ x)) ∧
      u 2 0 =ᵐ[P] zakaiFeynmanKac P hY₁.toIsPreBrownianReal
        (zakaiAdjointPotential b σ + V) u₀ 0 ξ 2 0 ∧ u 2 0 ≠ 0 := by
  intro P ℱ B hY₁ b σ V u₀
  obtain ⟨hB₀, ξ, _, _, hB_cont, hY_cont, hreg, _, hξ, _, _, _⟩ :=
    exists_benth_kunita_zakai_feynman_kac_witness
  let u (t : ℝ≥0) (_ : Euc(2)) (_ : MultiWienerSpace (Fin 2)) : ℝ := Real.exp (t : ℝ)
  refine ⟨hB₀, ξ, u, hB_cont, hY_cont, hreg, ⟨1, zero_le_one, fun _ ↦ by simp [V]⟩,
    ⟨0, le_rfl, fun _ _ ↦ by simp [V]⟩, ?_, hξ, ?_, ?_⟩
  · refine ⟨isZakaiSPDESolutionOn_iff.mpr
        ⟨fun _ _ _ ↦ ⟨stronglyMeasurable_const, memLp_const _⟩,
          ⟨Real.exp 4, (Real.exp_pos _).le, fun t ht x ↦ ?_⟩,
          fun _ _ _ ↦ by simp only [u, sub_self, eLpNorm_zero]; exact tendsto_const_nhds,
          fun φ hφ hsupp ↦ ?_⟩,
      fun _ _ ↦ stronglyMeasurable_const.aestronglyMeasurable,
      ((Real.continuous_exp.comp NNReal.continuous_coe).measurable.comp
        measurable_fst).aestronglyMeasurable⟩
    · simp only [u, integral_const, probReal_univ, one_smul]
      have hsq : Real.exp (t : ℝ) ^ 2 ≤ Real.exp 4 := by
        rw [← Real.exp_natCast_mul]
        have ht' : (t : ℝ) ≤ 2 := by exact_mod_cast ht
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      exact hsq.trans (le_mul_of_one_le_right (Real.exp_pos 4).le (by linarith [sq_nonneg ‖x‖]))
    · rw [show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
            if s ≤ (2 : ℝ≥0) then ∫ x, (0 : Euc(2) → ℝ) x * u s x ω * φ x else 0) =
            (0 : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) by ext; simp]
      refine ⟨(TauCeti.brownianIntegrable_const_iff (ξ := 0)).mpr
        ⟨stronglyMeasurable_zero, MemLp.zero⟩, fun t _ ↦ ?_⟩
      filter_upwards [(hY₁.itoIntegral_zero_indist hY_cont).ae_eq_eval t] with ω hω
      have hgen_int : Integrable (zakaiSignalGenerator b σ φ) volume := by
        have hsum : zakaiSignalGenerator b σ φ = fun x ↦ (1 / 2 : ℝ) *
            (eucCoordPartial 0 (eucCoordPartial 0 φ) x +
              eucCoordPartial 1 (eucCoordPartial 1 φ) x) := by
          ext x; simp [b, σ, zakaiSignalGenerator_apply, eucCoordPartial_def, Fin.sum_univ_two]
        rw [hsum]
        have hk (k : Fin 2) : Integrable (eucCoordPartial k (eucCoordPartial k φ)) volume := by
          have h1 : HasCompactSupport (eucCoordPartial k φ) := by
            rw [eucCoordPartial_def]
            exact (hsupp.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ _).map_zero
          have h2 : HasCompactSupport (eucCoordPartial k (eucCoordPartial k φ)) := by
            rw [eucCoordPartial_def]
            exact (h1.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ _).map_zero
          exact (contDiff_eucCoordPartial k (contDiff_eucCoordPartial k hφ (m := 1) (by norm_num))
            (m := 0) (by norm_num)).continuous.integrable_of_hasCompactSupport h2
        exact ((hk 0).add (hk 1)).const_mul _
      have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hsupp
      have hspatial (s : ℝ≥0) : ∫ x : Euc(2),
          u s x ω * (zakaiSignalGenerator b σ φ x + V x * φ x) =
          Real.exp (s : ℝ) * ∫ x : Euc(2), φ x := by
        dsimp only [u, V, b, σ] at hgen_int ⊢
        simp only [one_mul, integral_const_mul, integral_add hgen_int hφ_int,
          integral_zakaiSignalGenerator_one_eq_zero hφ hsupp, zero_add]
      have htime : ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) ∂nnvolume = Real.exp (t : ℝ) - 1 := by
        have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ Set.mem_Ici.mpr hx.1.le
        have hmap : (nnvolume.restrict (Set.Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
            volume.restrict (Set.Ioc (0 : ℝ) t) := by
          rw [nnvolume_def, ← Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero,
            NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
            Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_right.mpr hsub]
        rw [← integral_map NNReal.continuous_coe.measurable.aemeasurable
          (by rw [hmap]; exact Real.continuous_exp.aestronglyMeasurable), hmap,
          ← intervalIntegral.integral_of_le t.coe_nonneg, integral_exp, Real.exp_zero]
      simp_rw [hspatial]
      rw [integral_mul_const, htime]
      simp only [u, u₀, one_mul, integral_const_mul, hω, Pi.zero_apply, add_zero]
      ring
  · have hpot : zakaiAdjointPotential b σ + V = fun _ ↦ (1 : ℝ) := by ext y; simp [b, σ, V]
    rw [hpot]
    filter_upwards [ae_ae_parametricWienerIntegral_zero P hY₁.toIsPreBrownianReal 2] with ω hω
    rw [zakaiFeynmanKac_apply]
    have h0 : ∀ ω₀' : MultiWienerSpace (Fin 2),
        (fun s : ℝ≥0 ↦ (0 : Euc(2) → ℝ) (ξ 0 (2 - s) ω₀')) = 0 := fun _ ↦ rfl
    have hcongr : (fun ω₀ : MultiWienerSpace (Fin 2) ↦
        u₀ (ξ 0 2 ω₀) * Real.exp (∫ _s in (0 : ℝ)..((2 : ℝ≥0) : ℝ), (1 : ℝ)) *
        Real.exp (hY₁.toIsPreBrownianReal.parametricWienerIntegral P 2
          (fun ω₀' ↦ toLpTimeMeasure 2 (fun s ↦ (0 : Euc(2) → ℝ) (ξ 0 (2 - s) ω₀'))) ω₀ ω -
          ‖toLpTimeMeasure 2 (fun s ↦ (0 : Euc(2) → ℝ) (ξ 0 (2 - s) ω₀))‖ ^ 2 / 2)) =ᵐ[P]
        fun _ ↦ Real.exp (2 : ℝ) := by
      simp_rw [h0, toLpTimeMeasure_zero]; exact hω.mono fun _ hω₀ ↦ by simp [u₀, hω₀]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    simp [u]
  · intro h0
    have := congrFun h0 (Classical.arbitrary _)
    simp [u] at this

end PaperLib.ProbabilityTheory
