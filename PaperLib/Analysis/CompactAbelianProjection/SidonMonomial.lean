module

public import PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection
public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

/-!
# Sidon Spectra, Rudin–Shapiro Obstructions, and Fejér–Zadoff–Chu Monomial Bounds

This module establishes the fourth-moment, Sidon, Rudin–Shapiro, and unconditional monomial-basis
estimates for finite trigonometric polynomial subspaces $C_\Lambda(G) \subseteq C(G, \mathbb{C})$ on
compact commutative topological groups $G$:

1. **$\Lambda(2)$-Set & $N$-Representation Bounds, $L^1$–$L^2$–$L^4$ Interpolation, and Rudin's
   $\Theta(\sqrt{|\Lambda|})$ Sidon Bounds**: $\Lambda(2)$ lower bounds on
   $\int_G \|D_\Lambda\|\,d\mu_G$ and $\lambda_{\mathbb{C}}(C_\Lambda(G))$; polynomial
   $L^1$–$L^2$–$L^4$ interpolation $(\int g^2)^3 \le (\int g)^2 (\int g^4)$; exact fourth-moment
   fiberwise identity and $N$-representation $L^4$ bound; identity
   $\int_G \|D_\Lambda\|^4\,d\mu_G = E_{\mathrm{m}}[\Lambda]$; exact Sidon fourth moment
   $2|\Lambda|^2 - |\Lambda|$; sharp lower bound $\sqrt{|\Lambda|^2 / (2|\Lambda| - 1)}$ (for
   $\Lambda \neq \emptyset$) and unconditional $\sqrt{|\Lambda|/2}$ bound; and non-vacuity
   witnesses on `Circle`.
2. **Analytic Sidon Sets & the Rudin–Shapiro Obstruction**: `PontryaginDual.IsAnalyticSidon`,
   explicit $\sqrt{|\Lambda_0|}$ bound on arbitrary finite character sets, and the Rudin–Shapiro
   proof that `Set.univ : Set (PontryaginDual Circle)` is not an analytic Sidon set.
3. **Finite Sidon Constant, `UnconditionalSchauderBasis` Monomial Constant, and the
   Fejér–Zadoff–Chu $\sqrt{d/2}$ Bound**: canonical `UnconditionalSchauderBasis` structure
   `PontryaginDual.trigPolyUnconditionalBasis Λ` on `trigPolySubmodule Λ`, operator-norm finite
   Sidon constant `PontryaginDual.sidonConstant Γ`, exact `iSup` and multiplier-duality formulas
   `sidonConstant Γ = ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖`,
   and the sharp universal Fejér–Zadoff–Chu bounds $\sqrt{d}/\sqrt{2} \le \mathrm{Sid}(\Gamma_d)
   \le \sqrt{d}$ on `Circle`.

## Main declarations

- `PontryaginDual.sqrt_card_div_le_integral_norm_dirichletKernel_of_lambdaTwo`,
  `PontryaginDual.ofReal_sqrt_card_div_le_projectionConstant_of_lambdaTwo`: $\Lambda(2)$-set lower
  bounds on $\int_G \|D_\Lambda\|\,d\mu_G$ and $\lambda_{\mathbb{C}}(C_\Lambda(G))$.
- `PontryaginDual.integral_sq_pow_three_le_integral_sq_mul_integral_pow_four`: polynomial
  $L^1$–$L^2$–$L^4$ interpolation on $(G, \mu_G)$.
- `PontryaginDual.integral_norm_pow_four_sum_smul_toContinuousMap`,
  `PontryaginDual.integral_norm_pow_four_le_of_card_mul_fiber_le`,
  `PontryaginDual.ofReal_sqrt_card_div_sqrt_le_projectionConstant_of_card_mul_fiber_le`: exact
  fourth-moment fiberwise formula and $N$-representation $L^4$ and projection-constant bounds.
- `PontryaginDual.integral_norm_pow_four_dirichletKernel_eq_mulEnergy`,
  `PontryaginDual.integral_norm_pow_four_dirichletKernel_of_isMulSidon`,
  `PontryaginDual.ofReal_sqrt_div_two_mul_sub_one_le_projectionConstant_of_isMulSidon`,
  `PontryaginDual.ofReal_sqrt_card_div_two_le_projectionConstant_of_isMulSidon`,
  `PontryaginDual.circle_isMulSidon_witness`, `PontryaginDual.circle_not_isMulSidon_witness`:
  multiplicative-energy and Sidon fourth-moment identities, sharp and unconditional Rudin bounds,
  and positive/negative witnesses on `Circle`.
- `PontryaginDual.IsAnalyticSidon`, `PontryaginDual.isAnalyticSidon_coe_finset`,
  `PontryaginDual.not_isAnalyticSidon_univ_circle`: analytic Sidon sets, finite-set bound, and
  Rudin–Shapiro obstruction on $\widehat{\mathbb{T}}$.
- `PontryaginDual.trigPolyUnconditionalBasis`, `PontryaginDual.fourierCoeffL1CLM`,
  `PontryaginDual.sidonConstant`, `PontryaginDual.sidonConstant_eq_iSup`,
  `PontryaginDual.sidonConstant_eq_norm_multiplier`,
  `PontryaginDual.sidonConstant_eq_iSup_unimodular_multiplier`: unconditional monomial basis,
  finite Sidon constant, and exact multiplier duality.
- `PontryaginDual.analyticCircleSpectrum`,
  `PontryaginDual.sqrt_div_sqrt_two_le_sidonConstant_analyticCircleSpectrum`,
  `PontryaginDual.sidonConstant_analyticCircleSpectrum_bounds`: Fejér–Zadoff–Chu bounds on `Circle`.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise Combinatorics.Additive lp

namespace PontryaginDual

open PaperLib.PontryaginDual

private lemma star_coe_circle (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) :=
  (Circle.coe_inv_eq_conj z).symm

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ s.card * ∑ i ∈ s, a i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * (s.card * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
    have hinner : ∀ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        s.card * a i ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, a j ^ 2 := fun i _ ↦ by
      have hsub : ∀ j ∈ s, (a i - a j) ^ 2 = a i ^ 2 - 2 * a i * a j + a j ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * a i * ∑ j ∈ s, a j = 2 * (∑ i ∈ s, a i) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hmid]; ring
  linarith

/-! ### 1. $\Lambda(2)$-Sets, $L^1$–$L^2$–$L^4$ Interpolation, and Sidon Fourth-Moment Bounds -/

section SidonBounds

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **$\Lambda(2)$-set Dirichlet lower bound**: if the $L^2(\mu_G)$-norm on $C_\Lambda(G)$ is
dominated by $C > 0$ times the $L^1(\mu_G)$-norm, then
$\sqrt{|\Lambda|} / C \le \int_G \|D_\Lambda(x)\|\,d\mu_G(x)$. -/
theorem sqrt_card_div_le_integral_norm_dirichletKernel_of_lambdaTwo
    {Λ : Finset (PontryaginDual G)} {C : ℝ} (hC : 0 < C)
    (hΛ2 : ∀ c : PontryaginDual G → ℂ,
      √(∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 2 ∂TauCeti.haarProb G) ≤
        C * ∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ∂TauCeti.haarProb G) :
    √(Λ.card : ℝ) / C ≤ ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G := by
  have h1 := hΛ2 (fun _ ↦ 1)
  simp only [one_smul] at h1
  rw [← dirichletKernel_def, integral_norm_sq_dirichletKernel] at h1
  rwa [div_le_iff₀' hC]

/-- **$\Lambda(2)$-set projection-constant lower bound**: under a $\Lambda(2)$ constant $C > 0$ on
$\Lambda$, $\sqrt{|\Lambda|} / C \le \lambda_{\mathbb{C}}(C_\Lambda(G))$. -/
theorem ofReal_sqrt_card_div_le_projectionConstant_of_lambdaTwo
    {Λ : Finset (PontryaginDual G)} {C : ℝ} (hC : 0 < C)
    (hΛ2 : ∀ c : PontryaginDual G → ℂ,
      √(∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 2 ∂TauCeti.haarProb G) ≤
        C * ∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ∂TauCeti.haarProb G) :
    ENNReal.ofReal (√(Λ.card : ℝ) / C) ≤
      NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) := by
  rw [projectionConstant_trigPolySubmodule]
  exact ENNReal.ofReal_le_ofReal
    (sqrt_card_div_le_integral_norm_dirichletKernel_of_lambdaTwo hC hΛ2)

/-- **Polynomial $L^1$–$L^2$–$L^4$ interpolation**: for every nonnegative continuous function
$g \in C(G, \mathbb{R})$,
$(\int_G g^2\,d\mu_G)^3 \le (\int_G g\,d\mu_G)^2 (\int_G g^4\,d\mu_G)$. -/
theorem integral_sq_pow_three_le_integral_sq_mul_integral_pow_four
    (g : C(G, ℝ)) (hg : ∀ x : G, 0 ≤ g x) :
    (∫ x : G, g x ^ 2 ∂TauCeti.haarProb G) ^ 3 ≤
      (∫ x : G, g x ∂TauCeti.haarProb G) ^ 2 * ∫ x : G, g x ^ 4 ∂TauCeti.haarProb G := by
  set μ := TauCeti.haarProb G
  set I₁ : ℝ := ∫ x : G, g x ∂μ
  set I₂ : ℝ := ∫ x : G, g x ^ 2 ∂μ
  set I₄ : ℝ := ∫ x : G, g x ^ 4 ∂μ
  have hi₁ : Integrable (fun x : G ↦ g x) μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun x : G ↦ g x ^ 2) μ :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₄ : Integrable (fun x : G ↦ g x ^ 4) μ :=
    (g.continuous.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg hg
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun x ↦ sq_nonneg (g x)
  rcases eq_or_lt_of_le hI₁_nn with hI₁_zero | hI₁_pos
  · have hle : I₂ ≤ ‖g‖ * I₁ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ sq_nonneg (g x))
        (hi₁.const_mul ‖g‖) (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [sq]
      exact mul_le_mul_of_nonneg_right ((le_abs_self (g x)).trans (g.norm_coe_le_norm x)) (hg x)
    have hI₂_zero : I₂ = 0 := le_antisymm (hle.trans (by rw [← hI₁_zero, mul_zero])) hI₂_nn
    rw [hI₂_zero, ← hI₁_zero]; norm_num
  · set s : ℝ := I₂ / I₁
    have hs_nn : 0 ≤ s := div_nonneg hI₂_nn hI₁_pos.le
    have hpt : ∀ x : G, 0 ≤ g x ^ 4 - 3 * s ^ 2 * g x ^ 2 + 2 * s ^ 3 * g x := fun x ↦ by
      have hfac : g x ^ 4 - 3 * s ^ 2 * g x ^ 2 + 2 * s ^ 3 * g x =
          g x * (g x + 2 * s) * (g x - s) ^ 2 := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (hg x) (by linarith [hg x])) (sq_nonneg _)
    have hint_nn : 0 ≤ ∫ x : G, (g x ^ 4 - 3 * s ^ 2 * g x ^ 2 + 2 * s ^ 3 * g x) ∂μ :=
      integral_nonneg hpt
    have hint_eq : ∫ x : G, (g x ^ 4 - 3 * s ^ 2 * g x ^ 2 + 2 * s ^ 3 * g x) ∂μ =
        I₄ - 3 * s ^ 2 * I₂ + 2 * s ^ 3 * I₁ := by
      have hsub_int : Integrable (fun x : G ↦ g x ^ 4 - (3 * s ^ 2) * g x ^ 2) μ :=
        hi₄.sub (hi₂.const_mul (3 * s ^ 2))
      have hfun : (fun x : G ↦ g x ^ 4 - 3 * s ^ 2 * g x ^ 2 + 2 * s ^ 3 * g x) =
          fun x ↦ (g x ^ 4 - (3 * s ^ 2) * g x ^ 2) + (2 * s ^ 3) * g x := by ext x; ring
      rw [hfun, integral_add hsub_int (hi₁.const_mul (2 * s ^ 3)),
        integral_sub hi₄ (hi₂.const_mul (3 * s ^ 2)), integral_const_mul, integral_const_mul]
    rw [hint_eq] at hint_nn
    have hmul : 0 ≤ (I₄ - 3 * s ^ 2 * I₂ + 2 * s ^ 3 * I₁) * I₁ ^ 2 :=
      mul_nonneg hint_nn (sq_nonneg I₁)
    have halg : (I₄ - 3 * s ^ 2 * I₂ + 2 * s ^ 3 * I₁) * I₁ ^ 2 = I₁ ^ 2 * I₄ - I₂ ^ 3 := by
      have hne : I₁ ≠ 0 := hI₁_pos.ne'
      dsimp only [s]; field_simp [hne]; ring
    linarith

/-- **Exact fourth-moment fiberwise identity**: for every finite $\Lambda \subseteq \widehat{G}$ and
$c : \widehat{G} \to \mathbb{C}$, $\int_G \|\sum_{\gamma \in \Lambda} c_\gamma \gamma\|^4\,d\mu_G =
\sum_{\chi \in \Lambda \cdot \Lambda} \|\sum_{p_1 p_2 = \chi} c_{p_1} c_{p_2}\|^2$. -/
theorem integral_norm_pow_four_sum_smul_toContinuousMap [DecidableEq (PontryaginDual G)]
    (Λ : Finset (PontryaginDual G)) (c : PontryaginDual G → ℂ) :
    ∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 4 ∂TauCeti.haarProb G =
      ∑ χ ∈ Λ * Λ,
        ‖∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ), c p.1 * c p.2‖ ^ 2 := by
  set d : PontryaginDual G → ℂ :=
    fun χ ↦ ∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ), c p.1 * c p.2
  have hsq : ∀ x : G,
      ((∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x) ^ 2 =
        (∑ χ ∈ Λ * Λ, d χ • toContinuousMap χ : C(G, ℂ)) x := fun x ↦ by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      toContinuousMap_apply, smul_eq_mul]
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm : ∀ p ∈ Λ ×ˢ Λ, c p.1 * (p.1 x : ℂ) * (c p.2 * (p.2 x : ℂ)) =
        (c p.1 * c p.2) * ((p.1 * p.2) x : ℂ) := fun p _ ↦ by
      rw [mul_apply, Circle.coe_mul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ Finset.mul_mem_mul (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hχ : ∀ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ),
        (c p.1 * c p.2) * ((p.1 * p.2) x : ℂ) = (c p.1 * c p.2) * (χ x : ℂ) :=
      fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hχ, ← Finset.sum_mul]
  have hnorm4 : ∀ x : G,
      ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 4 =
        ‖(∑ χ ∈ Λ * Λ, d χ • toContinuousMap χ : C(G, ℂ)) x‖ ^ 2 := fun x ↦ by
    calc ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 4
        = (‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 2) ^ 2 := by ring
      _ = ‖((∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x) ^ 2‖ ^ 2 := by rw [norm_pow]
      _ = ‖(∑ χ ∈ Λ * Λ, d χ • toContinuousMap χ : C(G, ℂ)) x‖ ^ 2 := by rw [hsq x]
  simp_rw [hnorm4]
  exact integral_norm_sq_sum_smul_toContinuousMap (Λ * Λ) d

/-- **$N$-representation $L^4$ upper bound**: if every product $\chi \in \widehat{G}$ has at most
$N$ ordered representations $(p_1, p_2) \in \Lambda \times \Lambda$ with $p_1 p_2 = \chi$, then
$\int_G \|\sum_{\gamma \in \Lambda} c_\gamma \gamma(x)\|^4\,d\mu_G(x) \le
N (\sum_{\gamma \in \Lambda} \|c_\gamma\|^2)^2$. -/
theorem integral_norm_pow_four_le_of_card_mul_fiber_le [DecidableEq (PontryaginDual G)]
    {Λ : Finset (PontryaginDual G)} {N : ℕ}
    (hN : ∀ χ : PontryaginDual G, ((Λ ×ˢ Λ).filter fun p ↦ p.1 * p.2 = χ).card ≤ N)
    (c : PontryaginDual G → ℂ) :
    ∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 4 ∂TauCeti.haarProb G ≤
      N * (∑ γ ∈ Λ, ‖c γ‖ ^ 2) ^ 2 := by
  rw [integral_norm_pow_four_sum_smul_toContinuousMap]
  have hfiber : ∀ χ ∈ Λ * Λ,
      ‖∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ), c p.1 * c p.2‖ ^ 2 ≤
        N * ∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ), ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 :=
    fun χ _ ↦ by
      set F := (Λ ×ˢ Λ).filter fun p ↦ p.1 * p.2 = χ
      have htri : ‖∑ p ∈ F, c p.1 * c p.2‖ ≤ ∑ p ∈ F, ‖c p.1 * c p.2‖ := norm_sum_le F _
      calc ‖∑ p ∈ F, c p.1 * c p.2‖ ^ 2
          ≤ (∑ p ∈ F, ‖c p.1 * c p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ F.card * ∑ p ∈ F, ‖c p.1 * c p.2‖ ^ 2 := sq_sum_le_card_mul_sum_sq F _
        _ ≤ N * ∑ p ∈ F, ‖c p.1 * c p.2‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN χ))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = N * ∑ p ∈ F, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [norm_mul, mul_pow]
  calc ∑ χ ∈ Λ * Λ, ‖∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ), c p.1 * c p.2‖ ^ 2
      ≤ ∑ χ ∈ Λ * Λ, N * ∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ),
          ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := Finset.sum_le_sum hfiber
    _ = N * ∑ χ ∈ Λ * Λ, ∑ p ∈ (Λ ×ˢ Λ).filter (fun p ↦ p.1 * p.2 = χ),
          ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = N * ∑ p ∈ Λ ×ˢ Λ, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by
        rw [Finset.sum_fiberwise_of_maps_to
          (fun p hp ↦ Finset.mul_mem_mul (Finset.mem_product.mp hp).1
            (Finset.mem_product.mp hp).2)]
    _ = N * (∑ γ ∈ Λ, ‖c γ‖ ^ 2) ^ 2 := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]

/-- **$N$-representation $\Lambda(2)$-inequality**: if every $\chi \in \widehat{G}$ has at most
$N$ representations in $\Lambda \times \Lambda$, then $\Lambda$ satisfies the $\Lambda(2)$
estimate with factor $\sqrt{N}$. -/
theorem lambdaTwo_of_card_mul_fiber_le [DecidableEq (PontryaginDual G)]
    {Λ : Finset (PontryaginDual G)} {N : ℕ}
    (hN : ∀ χ : PontryaginDual G, ((Λ ×ˢ Λ).filter fun p ↦ p.1 * p.2 = χ).card ≤ N)
    (c : PontryaginDual G → ℂ) :
    √(∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ^ 2 ∂TauCeti.haarProb G) ≤
      √(N : ℝ) * ∫ x : G, ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ)) x‖ ∂TauCeti.haarProb G := by
  set P : C(G, ℂ) := ∑ γ ∈ Λ, c γ • toContinuousMap γ
  let g : C(G, ℝ) := ⟨fun x ↦ ‖P x‖, P.continuous.norm⟩
  have hinterp := integral_sq_pow_three_le_integral_sq_mul_integral_pow_four g
    (fun x ↦ show 0 ≤ ‖P x‖ from norm_nonneg _)
  change (∫ x : G, ‖P x‖ ^ 2 ∂TauCeti.haarProb G) ^ 3 ≤
    (∫ x : G, ‖P x‖ ∂TauCeti.haarProb G) ^ 2 * ∫ x : G, ‖P x‖ ^ 4 ∂TauCeti.haarProb G at hinterp
  set S₂ : ℝ := ∑ γ ∈ Λ, ‖c γ‖ ^ 2
  set I₁ : ℝ := ∫ x : G, ‖P x‖ ∂TauCeti.haarProb G
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun x ↦ norm_nonneg _
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [integral_norm_sq_sum_smul_toContinuousMap Λ c] at hinterp ⊢
  have h4 := integral_norm_pow_four_le_of_card_mul_fiber_le hN c
  have hcomb : S₂ ^ 3 ≤ (N * I₁ ^ 2) * S₂ ^ 2 := by
    calc S₂ ^ 3 ≤ I₁ ^ 2 * ∫ x : G, ‖P x‖ ^ 4 ∂TauCeti.haarProb G := hinterp
      _ ≤ I₁ ^ 2 * (N * S₂ ^ 2) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = (N * I₁ ^ 2) * S₂ ^ 2 := by ring
  have hle : S₂ ≤ N * I₁ ^ 2 := by
    rcases eq_or_lt_of_le hS₂_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hsq_pos : 0 < S₂ ^ 2 := sq_pos_of_pos hpos
      nlinarith
  calc √S₂ ≤ √((N : ℝ) * I₁ ^ 2) := Real.sqrt_le_sqrt hle
    _ = √(N : ℝ) * √(I₁ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
    _ = √(N : ℝ) * I₁ := by rw [Real.sqrt_sq hI₁_nn]

/-- **$N$-representation projection-constant lower bound**: if every $\chi \in \widehat{G}$ has at
most $N \ge 1$ representations in $\Lambda \times \Lambda$, then
$\sqrt{|\Lambda|} / \sqrt{N} \le \lambda_{\mathbb{C}}(C_\Lambda(G))$. -/
theorem ofReal_sqrt_card_div_sqrt_le_projectionConstant_of_card_mul_fiber_le
    [DecidableEq (PontryaginDual G)] {Λ : Finset (PontryaginDual G)} {N : ℕ} (hN_pos : 1 ≤ N)
    (hN : ∀ χ : PontryaginDual G, ((Λ ×ˢ Λ).filter fun p ↦ p.1 * p.2 = χ).card ≤ N) :
    ENNReal.ofReal (√(Λ.card : ℝ) / √(N : ℝ)) ≤
      NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) :=
  ofReal_sqrt_card_div_le_projectionConstant_of_lambdaTwo
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN_pos)))
    (lambdaTwo_of_card_mul_fiber_le hN)

/-- **Dirichlet fourth-moment multiplicative-energy identity**: for every finite
$\Lambda \subseteq \widehat{G}$, $\int_G \|D_\Lambda\|^4\,d\mu_G = E_{\mathrm{m}}[\Lambda]$. -/
theorem integral_norm_pow_four_dirichletKernel_eq_mulEnergy [DecidableEq (PontryaginDual G)]
    (Λ : Finset (PontryaginDual G)) :
    ∫ x : G, ‖dirichletKernel Λ x‖ ^ 4 ∂TauCeti.haarProb G = (Eₘ[Λ] : ℝ) := by
  have h1 := integral_norm_pow_four_sum_smul_toContinuousMap Λ (fun _ ↦ 1)
  simp only [one_smul, mul_one, Finset.sum_const, nsmul_eq_mul] at h1
  rw [← dirichletKernel_def] at h1
  rw [h1, Finset.mulEnergy_eq_sum_sq' Λ Λ, Nat.cast_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Complex.norm_natCast, Nat.cast_pow]

/-- **Exact Sidon fourth-moment identity**: for every finite multiplicative Sidon set
$\Lambda \subseteq \widehat{G}$,
$\int_G \|D_\Lambda(x)\|^4\,d\mu_G(x) = 2|\Lambda|^2 - |\Lambda|$. -/
theorem integral_norm_pow_four_dirichletKernel_of_isMulSidon
    {Λ : Finset (PontryaginDual G)} (hΛ : Set.IsMulSidon (Λ : Set (PontryaginDual G))) :
    ∫ x : G, ‖dirichletKernel Λ x‖ ^ 4 ∂TauCeti.haarProb G =
      2 * (Λ.card : ℝ) ^ 2 - Λ.card := by
  classical
  rw [integral_norm_pow_four_dirichletKernel_eq_mulEnergy]
  have henergy : Eₘ[Λ] + Λ.card = 2 * Λ.card ^ 2 :=
    Finset.mulEnergy_add_card_eq_two_mul_card_sq_iff_isMulSidon.mpr hΛ
  have hcast : (Eₘ[Λ] : ℝ) + (Λ.card : ℝ) = 2 * (Λ.card : ℝ) ^ 2 := by exact_mod_cast henergy
  linarith

/-- **Sharp Rudin Sidon lower bound**: for every nonempty finite multiplicative Sidon set
$\Lambda \subseteq \widehat{G}$,
$\sqrt{|\Lambda|^2 / (2|\Lambda| - 1)} \le \int_G \|D_\Lambda(x)\|\,d\mu_G(x)$. -/
theorem sqrt_div_two_mul_sub_one_le_integral_norm_dirichletKernel_of_isMulSidon
    {Λ : Finset (PontryaginDual G)} (hΛ_ne : Λ.Nonempty)
    (hΛ : Set.IsMulSidon (Λ : Set (PontryaginDual G))) :
    √((Λ.card : ℝ) ^ 2 / (2 * (Λ.card : ℝ) - 1)) ≤
      ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G := by
  let g : C(G, ℝ) := ⟨fun x ↦ ‖dirichletKernel Λ x‖, (dirichletKernel Λ).continuous.norm⟩
  have hinterp := integral_sq_pow_three_le_integral_sq_mul_integral_pow_four g
    (fun x ↦ show 0 ≤ ‖dirichletKernel Λ x‖ from norm_nonneg _)
  change (∫ x : G, ‖dirichletKernel Λ x‖ ^ 2 ∂TauCeti.haarProb G) ^ 3 ≤
    (∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G) ^ 2 *
      ∫ x : G, ‖dirichletKernel Λ x‖ ^ 4 ∂TauCeti.haarProb G at hinterp
  rw [integral_norm_sq_dirichletKernel, integral_norm_pow_four_dirichletKernel_of_isMulSidon hΛ]
    at hinterp
  have hn1_raw : (1 : ℝ) ≤ (Λ.card : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hΛ_ne.card_ne_zero)
  set n : ℝ := (Λ.card : ℝ)
  set I₁ : ℝ := ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G
  have hn1 : 1 ≤ n := hn1_raw
  have hn_pos : 0 < n := by linarith
  have hden_pos : 0 < 2 * n - 1 := by linarith
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsq : n ^ 2 / (2 * n - 1) ≤ I₁ ^ 2 := by
    rw [div_le_iff₀ hden_pos]
    have hmul : n * n ^ 2 ≤ n * (I₁ ^ 2 * (2 * n - 1)) := by
      calc n * n ^ 2 = n ^ 3 := by ring
        _ ≤ I₁ ^ 2 * (2 * n ^ 2 - n) := hinterp
        _ = n * (I₁ ^ 2 * (2 * n - 1)) := by ring
    exact le_of_mul_le_mul_left hmul hn_pos
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hI₁_nn)

/-- **Sharp Rudin Sidon projection-constant bounds**: for every nonempty finite multiplicative
Sidon set $\Lambda \subseteq \widehat{G}$, $\sqrt{|\Lambda|^2 / (2|\Lambda| - 1)} \le
\lambda_{\mathbb{C}}(C_\Lambda(G)) \le \sqrt{|\Lambda|}$. -/
theorem ofReal_sqrt_div_two_mul_sub_one_le_projectionConstant_of_isMulSidon
    {Λ : Finset (PontryaginDual G)} (hΛ_ne : Λ.Nonempty)
    (hΛ : Set.IsMulSidon (Λ : Set (PontryaginDual G))) :
    ENNReal.ofReal √((Λ.card : ℝ) ^ 2 / (2 * (Λ.card : ℝ) - 1)) ≤
        NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) ∧
      NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) ≤
        ENNReal.ofReal √(Λ.card : ℝ) := by
  refine ⟨?_, projectionConstant_trigPolySubmodule_le_sqrt_card Λ⟩
  rw [projectionConstant_trigPolySubmodule]
  exact ENNReal.ofReal_le_ofReal
    (sqrt_div_two_mul_sub_one_le_integral_norm_dirichletKernel_of_isMulSidon hΛ_ne hΛ)

/-- **Unconditional Rudin Sidon projection-constant bounds**: for every finite multiplicative
Sidon set $\Lambda \subseteq \widehat{G}$ (including $\Lambda = \emptyset$),
$\sqrt{|\Lambda| / 2} \le \lambda_{\mathbb{C}}(C_\Lambda(G)) \le \sqrt{|\Lambda|}$. -/
theorem ofReal_sqrt_card_div_two_le_projectionConstant_of_isMulSidon
    {Λ : Finset (PontryaginDual G)} (hΛ : Set.IsMulSidon (Λ : Set (PontryaginDual G))) :
    ENNReal.ofReal √((Λ.card : ℝ) / 2) ≤
        NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) ∧
      NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) ≤
        ENNReal.ofReal √(Λ.card : ℝ) := by
  refine ⟨?_, projectionConstant_trigPolySubmodule_le_sqrt_card Λ⟩
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ_ne
  · simp
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
      (ofReal_sqrt_div_two_mul_sub_one_le_projectionConstant_of_isMulSidon hΛ_ne hΛ).1
    have hn1_raw : (1 : ℝ) ≤ (Λ.card : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hΛ_ne.card_ne_zero)
    set n : ℝ := (Λ.card : ℝ)
    have hn1 : 1 ≤ n := hn1_raw
    rw [div_le_div_iff₀ zero_lt_two (by linarith)]
    nlinarith

/-- Positive `[Nontrivial]` Sidon witness on `Circle`: the two-element character set
`({0, 1} : Finset ℤ).map ⟨zpowHom, zpowHom_injective⟩` has cardinality `2`, is a multiplicative
Sidon set, and satisfies $\lambda_{\mathbb{C}}(C_\Lambda(\mathbb{T})) \ge \sqrt{4/3}$. -/
theorem circle_isMulSidon_witness :
    let Λ : Finset (PontryaginDual Circle) :=
      ({0, 1} : Finset ℤ).map ⟨zpowHom, zpowHom_injective⟩
    Λ.card = 2 ∧ Set.IsMulSidon (Λ : Set (PontryaginDual Circle)) ∧
      ENNReal.ofReal √((4 : ℝ) / 3) ≤
        NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) := by
  intro Λ
  have hcard : Λ.card = 2 := by simp [Λ]
  have hset : (Λ : Set (PontryaginDual Circle)) = {zpowHom 0, zpowHom 1} := by
    ext χ; simp [Λ]
  have hsid : Set.IsMulSidon (Λ : Set (PontryaginDual Circle)) := by
    rw [hset, Set.isMulSidon_pair_iff]
    intro hsq
    rw [← zpowHom_add, ← zpowHom_add] at hsq
    have := zpowHom_injective hsq
    omega
  refine ⟨hcard, hsid, ?_⟩
  have h0_mem : zpowHom 0 ∈ Λ := Finset.mem_map.mpr ⟨0, by simp, rfl⟩
  have hbound := (ofReal_sqrt_div_two_mul_sub_one_le_projectionConstant_of_isMulSidon
    ⟨zpowHom 0, h0_mem⟩ hsid).1
  rw [hcard] at hbound
  convert hbound using 2; norm_num

/-- Negative Sidon witness on `Circle`: `({0, 1, 2, 3} : Finset ℤ).map ⟨zpowHom, _⟩` is not a
multiplicative Sidon set since $z^0 \cdot z^3 = z^1 \cdot z^2$. -/
theorem circle_not_isMulSidon_witness :
    let Λ : Finset (PontryaginDual Circle) :=
      ({0, 1, 2, 3} : Finset ℤ).map ⟨zpowHom, zpowHom_injective⟩
    ¬ Set.IsMulSidon (Λ : Set (PontryaginDual Circle)) := by
  intro Λ hsid
  have h0 : zpowHom 0 ∈ (Λ : Set (PontryaginDual Circle)) :=
    Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨0, by decide, rfl⟩)
  have h1 : zpowHom 1 ∈ (Λ : Set (PontryaginDual Circle)) :=
    Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨1, by decide, rfl⟩)
  have h2 : zpowHom 2 ∈ (Λ : Set (PontryaginDual Circle)) :=
    Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨2, by decide, rfl⟩)
  have h3 : zpowHom 3 ∈ (Λ : Set (PontryaginDual Circle)) :=
    Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨3, by decide, rfl⟩)
  have hprod : zpowHom 0 * zpowHom 3 = zpowHom 1 * zpowHom 2 := by
    rw [← zpowHom_add, ← zpowHom_add]; norm_num
  rcases hsid h0 h3 h1 h2 hprod with ⟨h, _⟩ | ⟨h, _⟩ <;>
    exact absurd (zpowHom_injective h) (by omega)

end SidonBounds

/-! ### 2. Analytic Sidon Sets and the Rudin–Shapiro Obstruction -/

section AnalyticSidon

/-- **Analytic Sidon set**: a subset $E \subseteq \widehat{G}$ for which the $\ell^1$-norm of the
coefficients of every $E$-spectral trigonometric polynomial is uniformly dominated by $C \ge 0$
times its uniform norm on $G$. -/
def IsAnalyticSidon {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    (E : Set (PontryaginDual G)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (PontryaginDual G)), (Λ : Set (PontryaginDual G)) ⊆ E →
    ∀ c : PontryaginDual G → ℂ,
      ∑ γ ∈ Λ, ‖c γ‖ ≤ C * ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ))‖

/-- Definitional unfolding of `PontryaginDual.IsAnalyticSidon`. -/
theorem isAnalyticSidon_def {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    (E : Set (PontryaginDual G)) :
    IsAnalyticSidon E =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (PontryaginDual G)), (Λ : Set (PontryaginDual G)) ⊆ E →
        ∀ c : PontryaginDual G → ℂ,
          ∑ γ ∈ Λ, ‖c γ‖ ≤ C * ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ))‖) := by
  rw [IsAnalyticSidon]

/-- Equivalence characterization of `PontryaginDual.IsAnalyticSidon`. -/
@[grind =]
theorem isAnalyticSidon_iff {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    {E : Set (PontryaginDual G)} :
    IsAnalyticSidon E ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (PontryaginDual G)), (Λ : Set (PontryaginDual G)) ⊆ E →
        ∀ c : PontryaginDual G → ℂ,
          ∑ γ ∈ Λ, ‖c γ‖ ≤ C * ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ))‖ :=
  Iff.rfl

/-- Every subset of an analytic Sidon set is an analytic Sidon set. -/
theorem IsAnalyticSidon.mono {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
    {E₁ E₂ : Set (PontryaginDual G)} (h : E₁ ⊆ E₂) (hE₂ : IsAnalyticSidon E₂) :
    IsAnalyticSidon E₁ := by
  rcases hE₂ with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun Λ hΛ c ↦ hbound Λ (hΛ.trans h) c⟩

@[simp]
theorem isAnalyticSidon_empty {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] :
    IsAnalyticSidon (∅ : Set (PontryaginDual G)) := by
  refine ⟨0, le_rfl, fun Λ hΛ c ↦ ?_⟩
  have hempty : Λ = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hΛ)
  simp [hempty]

/-- Quantitative Parseval–Cauchy–Schwarz $\ell^1$-coefficient bound on any finite spectrum
$\Lambda$: $\sum_{\gamma \in \Lambda} \|c_\gamma\| \le
\sqrt{|\Lambda|} \|\sum_{\gamma \in \Lambda} c_\gamma \gamma\|_\infty$. -/
theorem sum_norm_le_sqrt_card_mul_norm_sum_smul {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Λ : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) :
    ∑ γ ∈ Λ, ‖c γ‖ ≤ √(Λ.card : ℝ) * ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(G, ℂ))‖ := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  set P : C(G, ℂ) := ∑ γ ∈ Λ, c γ • toContinuousMap γ
  have hsq : (∑ γ ∈ Λ, ‖c γ‖) ^ 2 ≤ (√(Λ.card : ℝ) * ‖P‖) ^ 2 := by
    calc (∑ γ ∈ Λ, ‖c γ‖) ^ 2
        ≤ Λ.card * ∑ γ ∈ Λ, ‖c γ‖ ^ 2 := sq_sum_le_card_mul_sum_sq Λ (fun γ ↦ ‖c γ‖)
      _ = Λ.card * ∫ x : G, ‖P x‖ ^ 2 ∂TauCeti.haarProb G := by
          rw [integral_norm_sq_sum_smul_toContinuousMap Λ c]
      _ ≤ Λ.card * ∫ _ : G, ‖P‖ ^ 2 ∂TauCeti.haarProb G := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _)
            (Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm x) 2)
      _ = Λ.card * ‖P‖ ^ 2 := by rw [integral_const]; simp
      _ = (√(Λ.card : ℝ) * ‖P‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Every finite character set $\Lambda_0 \subseteq \widehat{G}$ is an analytic Sidon set with
explicit constant $\sqrt{|\Lambda_0|}$. -/
theorem isAnalyticSidon_coe_finset {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (Λ₀ : Finset (PontryaginDual G)) :
    IsAnalyticSidon (Λ₀ : Set (PontryaginDual G)) := by
  refine ⟨√(Λ₀.card : ℝ), Real.sqrt_nonneg _, fun Λ hΛ c ↦ ?_⟩
  refine (sum_norm_le_sqrt_card_mul_norm_sum_smul Λ c).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_card (Finset.coe_subset.mp hΛ))))
    (norm_nonneg _)

/-- Rudin–Shapiro sign-pair recursion on $\mathbb{N}$. -/
private def rudinShapiroCoeffs : ℕ → (ℕ → ℂ) × (ℕ → ℂ)
  | 0 => (fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 0 then 1 else 0)
  | m + 1 =>
    (fun k ↦ if k < 2 ^ m then (rudinShapiroCoeffs m).1 k
      else if k < 2 ^ (m + 1) then (rudinShapiroCoeffs m).2 (k - 2 ^ m) else 0,
     fun k ↦ if k < 2 ^ m then (rudinShapiroCoeffs m).1 k
      else if k < 2 ^ (m + 1) then -(rudinShapiroCoeffs m).2 (k - 2 ^ m) else 0)

private lemma norm_rudinShapiroCoeffs (m : ℕ) :
    ∀ k < 2 ^ m, ‖(rudinShapiroCoeffs m).1 k‖ = 1 ∧ ‖(rudinShapiroCoeffs m).2 k‖ = 1 := by
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [rudinShapiroCoeffs]
  | succ m ih =>
    intro k hk
    by_cases hlt : k < 2 ^ m
    · simp only [rudinShapiroCoeffs, hlt, ↓reduceIte]
      exact ⟨(ih k hlt).1, (ih k hlt).1⟩
    · have hsub : k - 2 ^ m < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      simp only [rudinShapiroCoeffs, hlt, ↓reduceIte, hk, norm_neg]
      exact ⟨(ih (k - 2 ^ m) hsub).2, (ih (k - 2 ^ m) hsub).2⟩

private lemma parallelogram_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
    ← star_mul_self_eq_norm_sq, ← star_mul_self_eq_norm_sq,
    ← star_mul_self_eq_norm_sq, ← star_mul_self_eq_norm_sq, star_add, star_sub]
  ring

private lemma rudinShapiro_eval_parallelogram (m : ℕ) (z : Circle) :
    ‖∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs m).1 k * (z : ℂ) ^ k‖ ^ 2 +
      ‖∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs m).2 k * (z : ℂ) ^ k‖ ^ 2 =
        (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero =>
    simp [rudinShapiroCoeffs]
    norm_num
  | succ m ih =>
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    set P_m : ℂ := ∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs m).1 k * (z : ℂ) ^ k
    set Q_m : ℂ := ∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs m).2 k * (z : ℂ) ^ k
    have hp1 : ∑ k ∈ Finset.range (2 ^ (m + 1)), (rudinShapiroCoeffs (m + 1)).1 k * (z : ℂ) ^ k =
        P_m + (z : ℂ) ^ (2 ^ m) * Q_m := by
      rw [h2, Finset.sum_range_add]
      have hleft : ∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs (m + 1)).1 k * (z : ℂ) ^ k =
          P_m := Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp [rudinShapiroCoeffs, hk]
      have hright : ∑ j ∈ Finset.range (2 ^ m),
          (rudinShapiroCoeffs (m + 1)).1 (2 ^ m + j) * (z : ℂ) ^ (2 ^ m + j) =
            (z : ℂ) ^ (2 ^ m) * Q_m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hnot : ¬ (2 ^ m + j < 2 ^ m) := by omega
        have hlt2 : 2 ^ m + j < 2 ^ (m + 1) := by omega
        change (if 2 ^ m + j < 2 ^ m then (rudinShapiroCoeffs m).1 (2 ^ m + j)
          else if 2 ^ m + j < 2 ^ (m + 1) then (rudinShapiroCoeffs m).2 (2 ^ m + j - 2 ^ m)
          else 0) * (z : ℂ) ^ (2 ^ m + j) = _
        split_ifs
        rw [Nat.add_sub_cancel_left, pow_add]; ring
      rw [hleft, hright]
    have hq1 : ∑ k ∈ Finset.range (2 ^ (m + 1)), (rudinShapiroCoeffs (m + 1)).2 k * (z : ℂ) ^ k =
        P_m - (z : ℂ) ^ (2 ^ m) * Q_m := by
      rw [h2, Finset.sum_range_add]
      have hleft : ∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs (m + 1)).2 k * (z : ℂ) ^ k =
          P_m := Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp [rudinShapiroCoeffs, hk]
      have hright : ∑ j ∈ Finset.range (2 ^ m),
          (rudinShapiroCoeffs (m + 1)).2 (2 ^ m + j) * (z : ℂ) ^ (2 ^ m + j) =
            -((z : ℂ) ^ (2 ^ m) * Q_m) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hnot : ¬ (2 ^ m + j < 2 ^ m) := by omega
        have hlt2 : 2 ^ m + j < 2 ^ (m + 1) := by omega
        change (if 2 ^ m + j < 2 ^ m then (rudinShapiroCoeffs m).1 (2 ^ m + j)
          else if 2 ^ m + j < 2 ^ (m + 1) then -(rudinShapiroCoeffs m).2 (2 ^ m + j - 2 ^ m)
          else 0) * (z : ℂ) ^ (2 ^ m + j) = _
        split_ifs
        rw [Nat.add_sub_cancel_left, pow_add]; ring
      rw [hleft, hright, sub_eq_add_neg]
    rw [hp1, hq1, parallelogram_complex, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, ih]
    ring

/-- **Rudin–Shapiro obstruction**: the full Pontryagin dual `Set.univ : Set (PontryaginDual Circle)`
is not an analytic Sidon set. -/
theorem not_isAnalyticSidon_univ_circle :
    ¬ IsAnalyticSidon (Set.univ : Set (PontryaginDual Circle)) := by
  rintro ⟨C, hC_nn, hC⟩
  let m : ℕ := Nat.ceil (2 * C ^ 2) + 1
  let φ : ℕ → PontryaginDual Circle := fun k ↦ zpowHom (k : ℤ)
  have hφ_inj : Function.Injective φ := zpowHom_injective.comp Nat.cast_injective
  let Λ : Finset (PontryaginDual Circle) := (Finset.range (2 ^ m)).map ⟨φ, hφ_inj⟩
  let c : PontryaginDual Circle → ℂ := Function.extend φ (rudinShapiroCoeffs m).1 0
  have hc_apply : ∀ k : ℕ, c (φ k) = (rudinShapiroCoeffs m).1 k :=
    hφ_inj.extend_apply (rudinShapiroCoeffs m).1 0
  have hl1 : ∑ γ ∈ Λ, ‖c γ‖ = (2 : ℝ) ^ m := by
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hnorm1 : ∀ k ∈ Finset.range (2 ^ m), ‖c (φ k)‖ = 1 := fun k hk ↦ by
      rw [hc_apply k]
      exact (norm_rudinShapiroCoeffs m k (Finset.mem_range.mp hk)).1
    rw [Finset.sum_congr rfl hnorm1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  have hsup : ‖(∑ γ ∈ Λ, c γ • toContinuousMap γ : C(Circle, ℂ))‖ ≤ √((2 : ℝ) ^ (m + 1)) := by
    rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
    intro z
    have heval : (∑ γ ∈ Λ, c γ • toContinuousMap γ : C(Circle, ℂ)) z =
        ∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs m).1 k * (z : ℂ) ^ k := by
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, hc_apply k, toContinuousMap_apply, smul_eq_mul]
      dsimp only [φ]
      rw [zpowHom_apply, zpow_natCast, Circle.coe_pow]
    rw [heval]
    have hpar := rudinShapiro_eval_parallelogram m z
    have hsq_le : ‖∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs m).1 k * (z : ℂ) ^ k‖ ^ 2 ≤
        (2 : ℝ) ^ (m + 1) := by
      linarith [sq_nonneg ‖∑ k ∈ Finset.range (2 ^ m), (rudinShapiroCoeffs m).2 k * (z : ℂ) ^ k‖]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hineq : (2 : ℝ) ^ m ≤ C * √((2 : ℝ) ^ (m + 1)) := by
    rw [← hl1]
    exact (hC Λ (Set.subset_univ _) c).trans (mul_le_mul_of_nonneg_left hsup hC_nn)
  have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (C * √((2 : ℝ) ^ (m + 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hineq 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have h2m_le : (2 : ℝ) ^ m ≤ 2 * C ^ 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hrew : C ^ 2 * (2 : ℝ) ^ (m + 1) = (2 * C ^ 2) * (2 : ℝ) ^ m := by ring
    rw [sq, hrew] at hsq
    exact le_of_mul_le_mul_right hsq hpos
  have hm_gt : 2 * C ^ 2 < (m : ℝ) := by
    have hceil : 2 * C ^ 2 ≤ (Nat.ceil (2 * C ^ 2) : ℝ) := Nat.le_ceil _
    dsimp only [m]; push_cast; linarith
  have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
  linarith

end AnalyticSidon

/-! ### 3. Finite Sidon Constant, `UnconditionalSchauderBasis`, and Fejér–Zadoff–Chu Bounds -/

section SidonMonomial

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Canonical `UnconditionalSchauderBasis` on `trigPolySubmodule Λ` consisting of the continuous
characters `(γ : Λ)` and restricted Fourier-coefficient functionals. -/
def trigPolyUnconditionalBasis (Λ : Finset (PontryaginDual G)) :
    UnconditionalSchauderBasis Λ ℂ (trigPolySubmodule Λ) where
  basis γ := ⟨toContinuousMap γ.val, toContinuousMap_mem_trigPolySubmodule γ.property⟩
  coord γ := (pontryaginFourierCoeffCLM γ.val).comp (trigPolySubmodule Λ).subtypeL
  ortho γ₁ γ₂ := by
    classical
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      pontryaginFourierCoeffCLM_apply, fourierCoeff_toContinuousMap, Pi.single_apply,
      Subtype.ext_iff]
  expansion p := by
    have hsum : (∑ γ : Λ,
        ((pontryaginFourierCoeffCLM γ.val).comp (trigPolySubmodule Λ).subtypeL) p •
          (⟨toContinuousMap γ.val, toContinuousMap_mem_trigPolySubmodule γ.property⟩ :
            trigPolySubmodule Λ)) = p := by
      apply Subtype.ext
      change (trigPolySubmodule Λ).subtype (∑ γ : Λ, _) = (p : C(G, ℂ))
      rw [map_sum]
      simp only [Submodule.subtype_apply, SetLike.val_smul, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, pontryaginFourierCoeffCLM_apply]
      change ∑ γ ∈ Λ.attach, fourierCoeff (p : C(G, ℂ)) γ.val • toContinuousMap γ.val =
          (p : C(G, ℂ))
      rw [Finset.sum_attach Λ fun γ ↦ fourierCoeff (p : C(G, ℂ)) γ • toContinuousMap γ]
      exact (eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property).symm
    have hhas := hasSum_fintype (L := .unconditional _) (fun γ : Λ ↦
      ((pontryaginFourierCoeffCLM γ.val).comp (trigPolySubmodule Λ).subtypeL) p •
        (⟨toContinuousMap γ.val, toContinuousMap_mem_trigPolySubmodule γ.property⟩ :
          trigPolySubmodule Λ))
    rwa [hsum] at hhas

theorem trigPolyUnconditionalBasis_def (Λ : Finset (PontryaginDual G)) (γ : Λ) :
    (trigPolyUnconditionalBasis Λ γ : C(G, ℂ)) = toContinuousMap γ.val := by
  rw [trigPolyUnconditionalBasis]

@[simp, grind =]
theorem coe_trigPolyUnconditionalBasis_apply (Λ : Finset (PontryaginDual G)) (γ : Λ) :
    (trigPolyUnconditionalBasis Λ γ : C(G, ℂ)) = toContinuousMap γ.val :=
  trigPolyUnconditionalBasis_def Λ γ

@[simp, grind =]
theorem trigPolyUnconditionalBasis_coord_apply (Λ : Finset (PontryaginDual G)) (γ : Λ)
    (p : trigPolySubmodule Λ) :
    (trigPolyUnconditionalBasis Λ).coord γ p = fourierCoeff (p : C(G, ℂ)) γ.val := by
  rw [trigPolyUnconditionalBasis]; simp [pontryaginFourierCoeffCLM_apply]

@[simp]
theorem coe_trigPolyUnconditionalBasis_multiplier_apply (Λ : Finset (PontryaginDual G))
    (a : ℓ^∞(Λ, ℂ)) (p : trigPolySubmodule Λ) :
    (((trigPolyUnconditionalBasis Λ).unconditional_toProjectionFamily.multiplier a p :
      trigPolySubmodule Λ) : C(G, ℂ)) =
      ∑ γ : Λ, (a γ * fourierCoeff (p : C(G, ℂ)) γ.val) • toContinuousMap γ.val := by
  have hexp : (trigPolyUnconditionalBasis Λ).unconditional_toProjectionFamily.multiplier a p =
      ∑ γ : Λ, a γ • (trigPolyUnconditionalBasis Λ).coord γ p • trigPolyUnconditionalBasis Λ γ := by
    rw [TauCeti.ProjectionFamily.Unconditional.multiplier_apply,
      tsum_fintype (L := .unconditional _)]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [GeneralSchauderBasis.toProjectionFamily_component_apply]
  change (trigPolySubmodule Λ).subtype
    ((trigPolyUnconditionalBasis Λ).unconditional_toProjectionFamily.multiplier a p) = _
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Submodule.subtype_apply, SetLike.val_smul, SetLike.val_smul,
    trigPolyUnconditionalBasis_coord_apply, coe_trigPolyUnconditionalBasis_apply, smul_smul]

private lemma norm_toLp_one_eq_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 1 v‖ = ∑ i : ι, ‖v i‖ := by
  rw [PiLp.norm_eq_sum (p := 1) (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]

/-- Continuous linear map sending $p \in C_\Gamma(G)$ to its $\ell^1(\Gamma)$-indexed Fourier
coefficient vector. -/
def fourierCoeffL1CLM (Γ : Finset (PontryaginDual G)) :
    trigPolySubmodule Γ →L[ℂ] PiLp 1 (fun _ : Γ ↦ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 1 (fun γ : Γ ↦ pontryaginFourierCoeffCLM γ.val (p : C(G, ℂ)))
      map_add' := fun p q ↦ by
        ext γ
        exact (pontryaginFourierCoeffCLM γ.val).map_add (p : C(G, ℂ)) (q : C(G, ℂ))
      map_smul' := fun c p ↦ by
        ext γ
        exact (pontryaginFourierCoeffCLM γ.val).map_smul c (p : C(G, ℂ)) }
    (Γ.card : ℝ) fun p ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_toLp_one_eq_sum,
        pontryaginFourierCoeffCLM_apply]
      change ∑ γ ∈ Γ.attach, ‖fourierCoeff (p : C(G, ℂ)) γ.val‖ ≤ Γ.card * ‖p‖
      rw [Finset.sum_attach Γ fun γ ↦ ‖fourierCoeff (p : C(G, ℂ)) γ‖]
      calc ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖
          ≤ ∑ _ ∈ Γ, ‖(p : C(G, ℂ))‖ :=
            Finset.sum_le_sum fun γ _ ↦ norm_fourierCoeff_continuousMap_le (p : C(G, ℂ)) γ
        _ = Γ.card * ‖p‖ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

theorem fourierCoeffL1CLM_def (Γ : Finset (PontryaginDual G)) (p : trigPolySubmodule Γ) :
    fourierCoeffL1CLM Γ p = WithLp.toLp 1 (fun γ : Γ ↦ fourierCoeff (p : C(G, ℂ)) γ.val) := by
  rw [fourierCoeffL1CLM]; ext γ; simp [pontryaginFourierCoeffCLM_apply]

@[simp, grind =]
theorem norm_fourierCoeffL1CLM_apply (Γ : Finset (PontryaginDual G)) (p : trigPolySubmodule Γ) :
    ‖fourierCoeffL1CLM Γ p‖ = ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ := by
  rw [fourierCoeffL1CLM_def, norm_toLp_one_eq_sum]
  exact Finset.sum_attach Γ fun γ ↦ ‖fourierCoeff (p : C(G, ℂ)) γ‖

/-- **Finite Sidon constant** $\mathrm{Sid}(\Gamma)$, defined as the operator norm of
`fourierCoeffL1CLM Γ : trigPolySubmodule Γ →L[ℂ] PiLp 1 (fun _ : Γ ↦ ℂ)`. -/
def sidonConstant (Γ : Finset (PontryaginDual G)) : ℝ :=
  ‖fourierCoeffL1CLM Γ‖

theorem sidonConstant_def (Γ : Finset (PontryaginDual G)) :
    sidonConstant Γ = ‖fourierCoeffL1CLM Γ‖ := by
  rw [sidonConstant]

/-- The finite Sidon constant `sidonConstant Γ` is nonnegative. -/
theorem sidonConstant_nonneg (Γ : Finset (PontryaginDual G)) : 0 ≤ sidonConstant Γ := by
  rw [sidonConstant_def]; exact ContinuousLinearMap.opNorm_nonneg _

@[simp]
theorem sidonConstant_empty : sidonConstant (∅ : Finset (PontryaginDual G)) = 0 := by
  refine le_antisymm ?_ (sidonConstant_nonneg _)
  rw [sidonConstant_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_refl (0 : ℝ)) fun p ↦ ?_
  rw [norm_fourierCoeffL1CLM_apply, Finset.sum_empty, zero_mul]

/-- The $\ell^1$-norm of Fourier coefficients of `p ∈ trigPolySubmodule Γ` is at most
`sidonConstant Γ * ‖p‖`. -/
theorem sum_norm_fourierCoeff_le_sidonConstant_mul_norm {Γ : Finset (PontryaginDual G)}
    (p : trigPolySubmodule Γ) :
    ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ ≤ sidonConstant Γ * ‖p‖ := by
  rw [← norm_fourierCoeffL1CLM_apply, sidonConstant_def]
  exact (fourierCoeffL1CLM Γ).le_opNorm p

/-- Upper-bound characterization of `sidonConstant Γ` for any `C ≥ 0`. -/
theorem sidonConstant_le_iff {Γ : Finset (PontryaginDual G)} {C : ℝ} (hC : 0 ≤ C) :
    sidonConstant Γ ≤ C ↔
      ∀ p : trigPolySubmodule Γ, ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ ≤ C * ‖p‖ := by
  simp_rw [sidonConstant_def, ← norm_fourierCoeffL1CLM_apply]
  exact ⟨fun h p ↦ ((fourierCoeffL1CLM Γ).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg p)),
    fun h ↦ (fourierCoeffL1CLM Γ).opNorm_le_bound hC h⟩

/-- Equivalence of `sidonConstant Γ` with the supremum
$\sup_{p \in C_\Gamma(G)} (\sum_{\gamma \in \Gamma} \|\widehat{p}(\gamma)\|) / \|p\|$. -/
theorem sidonConstant_eq_iSup (Γ : Finset (PontryaginDual G)) :
    sidonConstant Γ =
      ⨆ p : trigPolySubmodule Γ, (∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖) / ‖p‖ := by
  have hbound : ∀ p : trigPolySubmodule Γ,
      (∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖) / ‖p‖ ≤ sidonConstant Γ := fun p ↦ by
    rcases eq_or_lt_of_le (norm_nonneg p) with h0 | hpos
    · rw [← h0, div_zero]; exact sidonConstant_nonneg Γ
    · exact (div_le_iff₀ hpos).mpr (sum_norm_fourierCoeff_le_sidonConstant_mul_norm p)
  have hbdd : BddAbove (Set.range fun p : trigPolySubmodule Γ ↦
      (∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖) / ‖p‖) :=
    ⟨sidonConstant Γ, by rintro _ ⟨p, rfl⟩; exact hbound p⟩
  refine le_antisymm ?_ (ciSup_le hbound)
  have h0_le : 0 ≤ ⨆ p : trigPolySubmodule Γ,
      (∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖) / ‖p‖ :=
    le_ciSup_of_le hbdd (0 : trigPolySubmodule Γ) (by rw [norm_zero, div_zero])
  rw [sidonConstant_le_iff h0_le]
  intro p
  rcases eq_or_ne p 0 with rfl | hp
  · rw [Submodule.coe_zero, norm_zero, mul_zero]
    simp only [FunLike.coe_zero, fourierCoeff_zero, norm_zero, Finset.sum_const_zero, le_rfl]
  · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    exact (div_le_iff₀ hpos).mp (le_ciSup hbdd p)

/-- Monotonicity of `sidonConstant` under spectrum inclusion `Γ₁ ⊆ Γ₂`. -/
theorem sidonConstant_mono {Γ₁ Γ₂ : Finset (PontryaginDual G)} (h : Γ₁ ⊆ Γ₂) :
    sidonConstant Γ₁ ≤ sidonConstant Γ₂ := by
  rw [sidonConstant_le_iff (sidonConstant_nonneg Γ₂)]
  intro p
  let q : trigPolySubmodule Γ₂ := ⟨(p : C(G, ℂ)), trigPolySubmodule_mono h p.property⟩
  calc ∑ γ ∈ Γ₁, ‖fourierCoeff (p : C(G, ℂ)) γ‖
      ≤ ∑ γ ∈ Γ₂, ‖fourierCoeff (q : C(G, ℂ)) γ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ norm_nonneg _
    _ ≤ sidonConstant Γ₂ * ‖q‖ := sum_norm_fourierCoeff_le_sidonConstant_mul_norm q
    _ = sidonConstant Γ₂ * ‖p‖ := rfl

/-- Universal Parseval–Cauchy–Schwarz upper bound `sidonConstant Γ ≤ √(#Γ)`. -/
theorem sidonConstant_le_sqrt_card (Γ : Finset (PontryaginDual G)) :
    sidonConstant Γ ≤ √(Γ.card : ℝ) := by
  rw [sidonConstant_le_iff (Real.sqrt_nonneg _)]
  intro p
  have hexp := eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property
  have hbound := sum_norm_le_sqrt_card_mul_norm_sum_smul Γ (fourierCoeff (p : C(G, ℂ)))
  rwa [← hexp] at hbound

private lemma exists_unimodular_multiplier_norm_ge {Γ : Finset (PontryaginDual G)}
    (p : trigPolySubmodule Γ) :
    ∃ a : ℓ^∞(Γ, ℂ), (∀ γ : Γ, ‖a γ‖ = 1) ∧
      ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ ≤
        ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a‖ * ‖p‖ := by
  let ε : Γ → ℂ := fun γ ↦
    if fourierCoeff (p : C(G, ℂ)) γ.val = 0 then 1
    else star (fourierCoeff (p : C(G, ℂ)) γ.val) / ((‖fourierCoeff (p : C(G, ℂ)) γ.val‖ : ℝ) : ℂ)
  have hε_norm : ∀ γ : Γ, ‖ε γ‖ = 1 := fun γ ↦ by
    dsimp only [ε]; split_ifs with h0
    · exact norm_one
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_pos_iff.mpr h0).ne'
  have hε_mul : ∀ γ : Γ, ε γ * fourierCoeff (p : C(G, ℂ)) γ.val =
      ((‖fourierCoeff (p : C(G, ℂ)) γ.val‖ : ℝ) : ℂ) := fun γ ↦ by
    dsimp only [ε]; split_ifs with h0
    · rw [h0, mul_zero, norm_zero, Complex.ofReal_zero]
    · have hne : ((‖fourierCoeff (p : C(G, ℂ)) γ.val‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      rw [div_mul_eq_mul_div, star_mul_self_eq_norm_sq, sq, Complex.ofReal_mul,
        mul_div_cancel_right₀ _ hne]
  let a : ℓ^∞(Γ, ℂ) := ⟨ε, memℓp_infty ⟨1, by rintro _ ⟨γ, rfl⟩; exact (hε_norm γ).le⟩⟩
  refine ⟨a, hε_norm, ?_⟩
  set q := (trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a p
  have hq1 : (q : C(G, ℂ)) 1 = ((∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ : ℝ) : ℂ) := by
    rw [coe_trigPolyUnconditionalBasis_multiplier_apply, FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ γ ∈ (Finset.univ : Finset Γ),
        (((a γ * fourierCoeff (p : C(G, ℂ)) γ.val) • toContinuousMap γ.val : C(G, ℂ)) 1) =
          ((‖fourierCoeff (p : C(G, ℂ)) γ.val‖ : ℝ) : ℂ) := fun γ _ ↦ by
      rw [smul_apply, toContinuousMap_apply, OneHomClass.map_one, Circle.coe_one,
        smul_eq_mul, mul_one]
      exact hε_mul γ
    rw [Finset.sum_congr rfl hterm]
    change ∑ γ ∈ Γ.attach, ((‖fourierCoeff (p : C(G, ℂ)) γ.val‖ : ℝ) : ℂ) = _
    rw [Finset.sum_attach Γ fun γ ↦ ((‖fourierCoeff (p : C(G, ℂ)) γ‖ : ℝ) : ℂ),
      Complex.ofReal_sum]
  calc ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖
      = ‖(q : C(G, ℂ)) 1‖ := by
        rw [hq1, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ ≤ ‖q‖ := (q : C(G, ℂ)).norm_coe_le_norm 1
    _ ≤ ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a‖ * ‖p‖ :=
        ((trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a).le_opNorm p

/-- **Exact Sidon–monomial multiplier duality**: for every finite character set
$\Gamma \subseteq \widehat{G}$, the finite Sidon constant equals the operator norm of the
unconditional coordinate multiplier map on `trigPolyUnconditionalBasis Γ`. -/
theorem sidonConstant_eq_norm_multiplier (Γ : Finset (PontryaginDual G)) :
    sidonConstant Γ =
      ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖ := by
  refine le_antisymm ?_ ?_
  · rw [sidonConstant_le_iff (ContinuousLinearMap.opNorm_nonneg _)]
    intro p
    obtain ⟨a, ha_uni, ha_ge⟩ := exists_unimodular_multiplier_norm_ge p
    have ha_norm : ‖a‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun γ ↦ (ha_uni γ).le
    calc ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖
        ≤ ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a‖ * ‖p‖ :=
          ha_ge
      _ ≤ (‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖ * ‖a‖) *
            ‖p‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ a) (norm_nonneg p)
      _ ≤ (‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖ * 1) *
            ‖p‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha_norm (ContinuousLinearMap.opNorm_nonneg _))
            (norm_nonneg p)
      _ = ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖ * ‖p‖ := by
          rw [mul_one]
  · refine ContinuousLinearMap.opNorm_le_bound _ (sidonConstant_nonneg Γ) fun a ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (sidonConstant_nonneg Γ) (norm_nonneg a)) fun p ↦ ?_
    change ‖(((trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a p :
      trigPolySubmodule Γ) : C(G, ℂ))‖ ≤ _
    rw [coe_trigPolyUnconditionalBasis_multiplier_apply]
    calc ‖∑ γ : Γ, (a γ * fourierCoeff (p : C(G, ℂ)) γ.val) • toContinuousMap γ.val‖
        ≤ ∑ γ : Γ, ‖(a γ * fourierCoeff (p : C(G, ℂ)) γ.val) • toContinuousMap γ.val‖ :=
          norm_sum_le _ _
      _ ≤ ∑ γ : Γ, ‖a‖ * ‖fourierCoeff (p : C(G, ℂ)) γ.val‖ := by
          refine Finset.sum_le_sum fun γ _ ↦ ?_
          rw [norm_smul, norm_mul, norm_toContinuousMap_eq_one, mul_one]
          exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a γ)
            (norm_nonneg _)
      _ = ‖a‖ * ∑ γ ∈ Γ, ‖fourierCoeff (p : C(G, ℂ)) γ‖ := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_attach Γ fun γ ↦ ‖fourierCoeff (p : C(G, ℂ)) γ‖
      _ ≤ ‖a‖ * (sidonConstant Γ * ‖p‖) :=
          mul_le_mul_of_nonneg_left (sum_norm_fourierCoeff_le_sidonConstant_mul_norm p)
            (norm_nonneg a)
      _ = sidonConstant Γ * ‖a‖ * ‖p‖ := by ring

/-- When $\Gamma \neq \emptyset$, `sidonConstant Γ` also equals the supremum of coordinate
multiplier operator norms restricted to unimodular phase sequences (`∀ γ, ‖a γ‖ = 1`). -/
theorem sidonConstant_eq_iSup_unimodular_multiplier {Γ : Finset (PontryaginDual G)}
    (hΓ : Γ.Nonempty) :
    sidonConstant Γ =
      ⨆ a : {a : ℓ^∞(Γ, ℂ) // ∀ γ : Γ, ‖a γ‖ = 1},
        ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a.val‖ := by
  have : Nonempty Γ := hΓ.to_subtype
  have h1_uni : ∀ γ : Γ, ‖(1 : ℓ^∞(Γ, ℂ)) γ‖ = 1 := fun γ ↦ by
    rw [FunLike.coe_one, Pi.one_apply, norm_one]
  have : Nonempty {a : ℓ^∞(Γ, ℂ) // ∀ γ : Γ, ‖a γ‖ = 1} := ⟨⟨1, h1_uni⟩⟩
  have hbound : ∀ a : {a : ℓ^∞(Γ, ℂ) // ∀ γ : Γ, ‖a γ‖ = 1},
      ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a.val‖ ≤
        sidonConstant Γ := fun a ↦ by
    have ha1 : ‖a.val‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun γ ↦ (a.property γ).le
    rw [sidonConstant_eq_norm_multiplier]
    calc ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a.val‖
        ≤ ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖ *
            ‖a.val‖ :=
          ContinuousLinearMap.le_opNorm _ a.val
      _ ≤ ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖ * 1 :=
          mul_le_mul_of_nonneg_left ha1 (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier‖ :=
          mul_one _
  have hbdd : BddAbove (Set.range fun a : {a : ℓ^∞(Γ, ℂ) // ∀ γ : Γ, ‖a γ‖ = 1} ↦
      ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a.val‖) :=
    ⟨sidonConstant Γ, by rintro _ ⟨a, rfl⟩; exact hbound a⟩
  refine le_antisymm ?_ (ciSup_le hbound)
  have h0_le : 0 ≤ ⨆ a : {a : ℓ^∞(Γ, ℂ) // ∀ γ : Γ, ‖a γ‖ = 1},
      ‖(trigPolyUnconditionalBasis Γ).unconditional_toProjectionFamily.multiplier a.val‖ :=
    le_ciSup_of_le hbdd ⟨1, h1_uni⟩ (ContinuousLinearMap.opNorm_nonneg _)
  rw [sidonConstant_le_iff h0_le]
  intro p
  obtain ⟨a, ha_uni, ha_ge⟩ := exists_unimodular_multiplier_norm_ge p
  exact ha_ge.trans (mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨a, ha_uni⟩) (norm_nonneg p))

end SidonMonomial

/-! ### 4. Sharp Fejér–Zadoff–Chu $\sqrt{d/2}$ Bound on `Circle` -/

section FejerZadoffChu

/-- Analytic monomial spectrum $\Gamma_d = \{z \mapsto z^k : 1 \le k \le d\}$ on `Circle`. -/
def analyticCircleSpectrum (d : ℕ) : Finset (PontryaginDual Circle) :=
  (Finset.Icc (1 : ℤ) (d : ℤ)).map ⟨zpowHom, zpowHom_injective⟩

theorem analyticCircleSpectrum_def (d : ℕ) :
    analyticCircleSpectrum d = (Finset.Icc (1 : ℤ) (d : ℤ)).map ⟨zpowHom, zpowHom_injective⟩ := by
  rw [analyticCircleSpectrum]

@[simp, grind =]
theorem mem_analyticCircleSpectrum_iff {d : ℕ} {χ : PontryaginDual Circle} :
    χ ∈ analyticCircleSpectrum d ↔ ∃ k ∈ Finset.Icc (1 : ℤ) (d : ℤ), zpowHom k = χ := by
  rw [analyticCircleSpectrum_def, Finset.mem_map]
  simp only [Function.Embedding.coeFn_mk]

@[simp]
theorem card_analyticCircleSpectrum (d : ℕ) : (analyticCircleSpectrum d).card = d := by
  rw [analyticCircleSpectrum_def, Finset.card_map, Int.card_Icc]
  omega

/-- Monotonicity of `analyticCircleSpectrum` in the degree cutoff `d`. -/
theorem analyticCircleSpectrum_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    analyticCircleSpectrum d₁ ⊆ analyticCircleSpectrum d₂ := by
  rw [analyticCircleSpectrum_def, analyticCircleSpectrum_def]
  exact Finset.map_subset_map.mpr (Finset.Icc_subset_Icc_right (Nat.cast_le.mpr h))

/-- Cauchy–Schwarz upper bound `sidonConstant (analyticCircleSpectrum d) ≤ √d` on `Circle`. -/
theorem sidonConstant_analyticCircleSpectrum_le (d : ℕ) :
    sidonConstant (analyticCircleSpectrum d) ≤ √(d : ℝ) := by
  simpa [card_analyticCircleSpectrum] using sidonConstant_le_sqrt_card (analyticCircleSpectrum d)

private lemma geom_sum_mul_sub_one (w : ℂ) (m : ℕ) :
    (∑ s ∈ Finset.range m, w ^ s) * (w - 1) = w ^ m - 1 := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma sum_zeta_zpow_eq {m : ℕ} (hm : 1 ≤ m) (k : ℤ) (hk : -(m : ℤ) < k ∧ k < (m : ℤ)) :
    ∑ s ∈ Finset.range m, ((Circle.exp (2 * Real.pi / m) ^ k : Circle) : ℂ) ^ s =
      if k = 0 then (m : ℂ) else 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  split_ifs with hk0
  · subst hk0; simp
  · set w : ℂ := ((Circle.exp (2 * Real.pi / m) ^ k : Circle) : ℂ)
    have hwm : w ^ m = 1 := by
      have hc : (Circle.exp (2 * Real.pi / m) ^ k) ^ m = 1 := by
        rw [← Circle.exp_intCast_mul, ← Circle.exp_natCast_mul, Circle.exp_eq_one]
        exact ⟨k, by field_simp [hm_ne]⟩
      simpa [w, Circle.coe_pow] using congrArg Subtype.val hc
    have hw_ne : w ≠ 1 := by
      intro hw1
      have hc1 : Circle.exp (2 * Real.pi / m) ^ k = 1 := Circle.ext hw1
      rw [← Circle.exp_intCast_mul, Circle.exp_eq_one] at hc1
      obtain ⟨r, hr⟩ := hc1
      have hkr : (k : ℝ) = (r : ℝ) * m := by
        have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        have hr' : (k : ℝ) / m * (2 * Real.pi) = (r : ℝ) * (2 * Real.pi) :=
          calc (k : ℝ) / m * (2 * Real.pi)
              = (k : ℝ) * (2 * Real.pi / m) := by ring
            _ = (r : ℝ) * (2 * Real.pi) := hr
        have hdiv := mul_right_cancel₀ hpi hr'
        exact (div_eq_iff hm_ne).mp hdiv
      have hkint : k = r * (m : ℤ) := by exact_mod_cast hkr
      have hr0 : r = 0 := by nlinarith [hk.1, hk.2]
      exact hk0 (by rw [hkint, hr0, zero_mul])
    have hprod : (∑ s ∈ Finset.range m, w ^ s) * (w - 1) = 0 := by
      rw [geom_sum_mul_sub_one, hwm, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hw_ne)

private def zadoffChuPhase (m : ℕ) (s : ℤ) : Circle :=
  Circle.exp (Real.pi * (s : ℝ) * ((s : ℝ) + m) / m)

private lemma zadoffChuPhase_zero (m : ℕ) : zadoffChuPhase m 0 = 1 := by
  simp [zadoffChuPhase]

private lemma zadoffChuPhase_add_mul_period {m : ℕ} (hm : 1 ≤ m) (s q : ℤ) :
    zadoffChuPhase m (s + q * (m : ℤ)) = zadoffChuPhase m s := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)).ne'
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self q
  rw [zadoffChuPhase, zadoffChuPhase, Circle.exp_eq_exp]
  refine ⟨q * s + r * (m : ℤ), ?_⟩
  have hrR : (q : ℝ) * ((q : ℝ) + 1) = 2 * (r : ℝ) := by
    exact_mod_cast (by linarith : q * (q + 1) = 2 * r)
  have hpoly : ((s + q * (m : ℤ) : ℤ) : ℝ) * (((s + q * (m : ℤ) : ℤ) : ℝ) + m) =
      (s : ℝ) * ((s : ℝ) + m) + (m : ℝ) * (2 * ((q * s + r * (m : ℤ) : ℤ) : ℝ)) := by
    push_cast; linear_combination (m : ℝ) ^ 2 * hrR
  calc Real.pi * ((s + q * (m : ℤ) : ℤ) : ℝ) * (((s + q * (m : ℤ) : ℤ) : ℝ) + m) / m
      = Real.pi * (((s + q * (m : ℤ) : ℤ) : ℝ) * (((s + q * (m : ℤ) : ℤ) : ℝ) + m)) / m := by ring
    _ = Real.pi * ((s : ℝ) * ((s : ℝ) + m) +
          (m : ℝ) * (2 * ((q * s + r * (m : ℤ) : ℤ) : ℝ))) / m := by rw [hpoly]
    _ = Real.pi * (s : ℝ) * ((s : ℝ) + m) / m +
          ((q * s + r * (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by field_simp [hm_ne]

private lemma zadoffChuPhase_shift {m : ℕ} (hm : 1 ≤ m) (t h : ℤ) :
    zadoffChuPhase m (t + h) * (zadoffChuPhase m t)⁻¹ =
      zadoffChuPhase m h * Circle.exp (2 * Real.pi / m) ^ (t * h) := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)).ne'
  rw [zadoffChuPhase, zadoffChuPhase, zadoffChuPhase, ← Circle.exp_neg, ← Circle.exp_add,
    ← Circle.exp_intCast_mul, ← Circle.exp_add]
  congr 1
  push_cast; field_simp [hm_ne]; ring

private lemma norm_zadoffChuDFT {m : ℕ} (hm : 1 ≤ m) (j : ℤ) :
    ‖∑ s ∈ Finset.range m,
        (zadoffChuPhase m s : ℂ) *
          ((Circle.exp (2 * Real.pi / m) ^ (-j) : Circle) : ℂ) ^ s‖ = √(m : ℝ) := by
  set ζ : Circle := Circle.exp (2 * Real.pi / m)
  set G : ℂ := ∑ s ∈ Finset.range m, (zadoffChuPhase m s : ℂ) * ((ζ ^ (-j) : Circle) : ℂ) ^ s
  have hζm : ζ ^ (m : ℤ) = 1 := by
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)).ne'
    rw [← Circle.exp_intCast_mul, Circle.exp_eq_one]
    exact ⟨1, by push_cast; field_simp [hm_ne]⟩
  have hsqC : ((‖G‖ ^ 2 : ℝ) : ℂ) = (m : ℂ) := by
    rw [← star_mul_self_eq_norm_sq, star_sum, Finset.sum_mul]
    have hrow : ∀ t ∈ Finset.range m,
        star ((zadoffChuPhase m t : ℂ) * ((ζ ^ (-j) : Circle) : ℂ) ^ t) * G =
          ∑ h ∈ Finset.range m,
            (zadoffChuPhase m h : ℂ) * ((ζ ^ (-j * h) : Circle) : ℂ) *
              ((ζ ^ (h : ℤ) : Circle) : ℂ) ^ t := fun t _ ↦ by
      rw [Finset.mul_sum]
      let f : ℤ → ℂ := fun u ↦
        ((zadoffChuPhase m u * (zadoffChuPhase m t)⁻¹ : Circle) : ℂ) *
          ((ζ ^ (-j * (u - t)) : Circle) : ℂ)
      have hf_per : ∀ u q : ℤ, f (u + q * (m : ℤ)) = f u := fun u q ↦ by
        have hz_eq : ζ ^ (-j * (u + q * (m : ℤ) - t)) = ζ ^ (-j * (u - t)) := by
          have hexp : -j * (u + q * (m : ℤ) - t) = -j * (u - t) + (m : ℤ) * (-j * q) := by ring
          rw [hexp, zpow_add, zpow_mul ζ (m : ℤ), hζm, one_zpow, mul_one]
        dsimp only [f]
        rw [zadoffChuPhase_add_mul_period hm u q, hz_eq]
      have hterm_u : ∀ u ∈ Finset.range m,
          star ((zadoffChuPhase m t : ℂ) * ((ζ ^ (-j) : Circle) : ℂ) ^ t) *
            ((zadoffChuPhase m u : ℂ) * ((ζ ^ (-j) : Circle) : ℂ) ^ u) = f u := fun u _ ↦ by
        dsimp only [f]
        rw [← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul, ← Circle.coe_mul,
          star_coe_circle, ← Circle.coe_mul, ← Circle.coe_mul]
        apply congrArg (Subtype.val : Circle → ℂ)
        rw [mul_inv_rev, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_mul]
        have hcomm : (ζ ^ (-j * -(t : ℤ)) * (zadoffChuPhase m t)⁻¹) *
            (zadoffChuPhase m u * ζ ^ (-j * (u : ℤ))) =
          (zadoffChuPhase m u * (zadoffChuPhase m t)⁻¹) *
            (ζ ^ (-j * -(t : ℤ)) * ζ ^ (-j * (u : ℤ))) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
        have hexp : -j * -(t : ℤ) + -j * (u : ℤ) = -j * ((u : ℤ) - (t : ℤ)) := by ring
        rw [hcomm, ← zpow_add, hexp]
      rw [Finset.sum_congr rfl hterm_u]
      have hmZ : (0 : ℤ) < (m : ℤ) := by omega
      have hbij : ∑ u ∈ Finset.range m, f u = ∑ h ∈ Finset.range m, f ((t : ℤ) + (h : ℤ)) := by
        refine Finset.sum_nbij' (fun u : ℕ ↦ (((u : ℤ) - (t : ℤ)) % (m : ℤ)).toNat)
          (fun h : ℕ ↦ (((t : ℤ) + (h : ℤ)) % (m : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
        · intro u _
          rw [Finset.mem_range]
          have h0 := Int.emod_nonneg ((u : ℤ) - (t : ℤ)) hmZ.ne'
          have hlt := Int.emod_lt_of_pos ((u : ℤ) - (t : ℤ)) hmZ
          omega
        · intro h _
          rw [Finset.mem_range]
          have h0 := Int.emod_nonneg ((t : ℤ) + (h : ℤ)) hmZ.ne'
          have hlt := Int.emod_lt_of_pos ((t : ℤ) + (h : ℤ)) hmZ
          omega
        · intro u hu
          rw [Finset.mem_range] at hu
          have h0 := Int.emod_nonneg ((u : ℤ) - (t : ℤ)) hmZ.ne'
          have hcast : ((((u : ℤ) - (t : ℤ)) % (m : ℤ)).toNat : ℤ) =
              ((u : ℤ) - (t : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg h0
          have hmod : ((t : ℤ) + (((u : ℤ) - (t : ℤ)) % (m : ℤ))) % (m : ℤ) = (u : ℤ) := by
            rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
              Int.emod_eq_of_lt (Nat.cast_nonneg u) (by omega)]
          rw [hcast, hmod, Int.toNat_natCast]
        · intro h hh
          rw [Finset.mem_range] at hh
          have h0 := Int.emod_nonneg ((t : ℤ) + (h : ℤ)) hmZ.ne'
          have hcast : ((((t : ℤ) + (h : ℤ)) % (m : ℤ)).toNat : ℤ) =
              ((t : ℤ) + (h : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg h0
          have hmod : ((((t : ℤ) + (h : ℤ)) % (m : ℤ)) - (t : ℤ)) % (m : ℤ) = (h : ℤ) := by
            rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left,
              Int.emod_eq_of_lt (Nat.cast_nonneg h) (by omega)]
          rw [hcast, hmod, Int.toNat_natCast]
        · intro u _
          have h0 := Int.emod_nonneg ((u : ℤ) - (t : ℤ)) hmZ.ne'
          have hcast : ((((u : ℤ) - (t : ℤ)) % (m : ℤ)).toNat : ℤ) =
              ((u : ℤ) - (t : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg h0
          rw [hcast]
          have hdiv := Int.emod_add_mul_ediv ((u : ℤ) - (t : ℤ)) (m : ℤ)
          have heq : (t : ℤ) + ((u : ℤ) - (t : ℤ)) % (m : ℤ) =
              (u : ℤ) + (-(((u : ℤ) - (t : ℤ)) / (m : ℤ))) * (m : ℤ) := by linarith
          rw [heq, hf_per]
      rw [hbij]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only [f]
      have hshift : zadoffChuPhase m ((t : ℤ) + (h : ℤ)) * (zadoffChuPhase m t)⁻¹ =
          zadoffChuPhase m h * ζ ^ ((t : ℤ) * (h : ℤ)) := zadoffChuPhase_shift hm t h
      rw [hshift, add_sub_cancel_left, Circle.coe_mul, ← Circle.coe_pow,
        ← zpow_natCast, ← zpow_mul, mul_comm (t : ℤ) (h : ℤ)]
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    have hcol : ∀ h ∈ Finset.range m,
        ∑ t ∈ Finset.range m,
          (zadoffChuPhase m h : ℂ) * ((ζ ^ (-j * (h : ℤ)) : Circle) : ℂ) *
            ((ζ ^ (h : ℤ) : Circle) : ℂ) ^ t =
          if h = 0 then (m : ℂ) else 0 := fun h hh ↦ by
      rw [← Finset.mul_sum]
      have hk : -(m : ℤ) < (h : ℤ) ∧ (h : ℤ) < (m : ℤ) := by
        rw [Finset.mem_range] at hh; omega
      rw [sum_zeta_zpow_eq hm (h : ℤ) hk]
      simp only [Nat.cast_eq_zero]
      split_ifs with hh0
      · subst hh0; simp [zadoffChuPhase_zero]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Finset.range m) 0]
    simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hm]
  have hsq : ‖G‖ ^ 2 = (m : ℝ) := Complex.ofReal_injective (by simpa using hsqC)
  exact (Real.sqrt_sq (norm_nonneg G)).symm.trans (congrArg Real.sqrt hsq)

private def fejerWeight (m : ℕ) (k : ℤ) : ℝ :=
  1 - |(k : ℝ)| / (m : ℝ)

private lemma fejerWeight_nonneg {m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ)) : 0 ≤ fejerWeight m k := by
  rw [Finset.mem_Icc] at hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have habs : |(k : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast (by omega : -(m : ℤ) ≤ k),
    by exact_mod_cast (by omega : k ≤ (m : ℤ))⟩
  rw [fejerWeight, sub_nonneg, div_le_one hm_pos]
  exact habs

private lemma fejer_kernel_identity {m : ℕ} (hm : 1 ≤ m) (w : Circle) :
    ∑ k ∈ Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ),
        ((fejerWeight m k : ℝ) : ℂ) * ((w ^ k : Circle) : ℂ) =
      (((1 / (m : ℝ)) * ‖∑ r ∈ Finset.range m, (w : ℂ) ^ r‖ ^ 2 : ℝ) : ℂ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine mul_left_cancel₀ hmC ?_
  have hrhs : (m : ℂ) * (((1 / (m : ℝ)) * ‖∑ r ∈ Finset.range m, (w : ℂ) ^ r‖ ^ 2 : ℝ) : ℂ) =
      ((‖∑ r ∈ Finset.range m, (w : ℂ) ^ r‖ ^ 2 : ℝ) : ℂ) := by
    have hrR : (m : ℝ) * ((1 / (m : ℝ)) * ‖∑ r ∈ Finset.range m, (w : ℂ) ^ r‖ ^ 2) =
        ‖∑ r ∈ Finset.range m, (w : ℂ) ^ r‖ ^ 2 := by field_simp [hm_pos.ne']
    exact_mod_cast hrR
  rw [hrhs, ← star_mul_self_eq_norm_sq, star_sum, Finset.sum_mul, Finset.mul_sum]
  have hpair : ∑ t ∈ Finset.range m,
      star ((w : ℂ) ^ t) * ∑ r ∈ Finset.range m, (w : ℂ) ^ r =
        ∑ p ∈ Finset.range m ×ˢ Finset.range m, ((w ^ ((p.1 : ℤ) - (p.2 : ℤ)) : Circle) : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Circle.coe_pow, ← Circle.coe_pow, star_coe_circle, ← Circle.coe_mul,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg]
  rw [hpair]
  let I : Finset ℤ := Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ)
  have hmaps : ∀ p ∈ Finset.range m ×ˢ Finset.range m, (p.1 : ℤ) - (p.2 : ℤ) ∈ I := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hconst : ∀ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k),
      ((w ^ ((p.1 : ℤ) - (p.2 : ℤ)) : Circle) : ℂ) = ((w ^ k : Circle) : ℂ) :=
    fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range m ×ˢ Finset.range m).filter
      (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)).card = m - k.natAbs := by
    rw [← Finset.card_range (m - k.natAbs)]
    rw [Finset.mem_Icc] at hk
    rcases le_or_gt 0 k with hk0 | hk0
    · refine Finset.card_bij' (fun p _ ↦ p.2) (fun t _ ↦ (t + k.natAbs, t)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp; ext <;> omega
      · intro _ _; rfl
    · refine Finset.card_bij' (fun p _ ↦ p.1) (fun r _ ↦ (r, r + k.natAbs)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr ⊢; omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp; ext <;> omega
      · intro _ _; rfl
  rw [hcard]
  have hle_m : k.natAbs ≤ m := by rw [Finset.mem_Icc] at hk; omega
  have hw_eq : (m : ℝ) * fejerWeight m k = ((m - k.natAbs : ℕ) : ℝ) := by
    rw [fejerWeight, Nat.cast_sub hle_m]
    have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg (by exact_mod_cast hk0)]
        have hZ : ((k.natAbs : ℤ) : ℝ) = (k : ℝ) :=
          congrArg Int.cast (by omega : (k.natAbs : ℤ) = k)
        simpa only [Int.cast_natCast] using hZ
      · rw [abs_of_neg (by exact_mod_cast hk0)]
        have hZ : ((k.natAbs : ℤ) : ℝ) = ((-k : ℤ) : ℝ) :=
          congrArg Int.cast (by omega : (k.natAbs : ℤ) = -k)
        simpa only [Int.cast_natCast, Int.cast_neg] using hZ
    rw [habs]; field_simp [hm_pos.ne']
  have hwC : (m : ℂ) * ((fejerWeight m k : ℝ) : ℂ) = ((m - k.natAbs : ℕ) : ℂ) := by
    exact_mod_cast hw_eq
  rw [← mul_assoc, hwC]

private lemma sqrt_le_sidonConstant_odd {m : ℕ} (hm : 1 ≤ m) :
    √(m : ℝ) ≤ sidonConstant (analyticCircleSpectrum (2 * m - 1)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  set ζ : Circle := Circle.exp (2 * Real.pi / m)
  let G : ℤ → ℂ := fun j ↦
    ∑ s ∈ Finset.range m, (zadoffChuPhase m s : ℂ) * ((ζ ^ (-j) : Circle) : ℂ) ^ s
  let J : Finset ℤ := Finset.Icc (1 : ℤ) ((2 * m - 1 : ℕ) : ℤ)
  let I : Finset ℤ := Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ)
  let P : C(Circle, ℂ) :=
    ∑ j ∈ J, (((fejerWeight m (j - m) : ℝ) : ℂ) * G j) • toContinuousMap (zpowHom j)
  have hP_mem : P ∈ trigPolySubmodule (analyticCircleSpectrum (2 * m - 1)) := by
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    exact toContinuousMap_mem_trigPolySubmodule
      (mem_analyticCircleSpectrum_iff.mpr ⟨j, hj, rfl⟩)
  have hsum_fejer : ∑ k ∈ I, fejerWeight m k = (m : ℝ) := by
    have h1 := fejer_kernel_identity hm 1
    simp only [one_zpow, Circle.coe_one, mul_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Complex.norm_natCast] at h1
    rw [← Complex.ofReal_sum] at h1
    have hR := Complex.ofReal_injective h1
    rw [hR]; field_simp [hm_pos.ne']
  have hl1 : ∑ γ ∈ analyticCircleSpectrum (2 * m - 1), ‖fourierCoeff P γ‖ =
      (m : ℝ) * √(m : ℝ) := by
    rw [analyticCircleSpectrum_def, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hcoeff : ∀ j ∈ J, fourierCoeff P (zpowHom j) =
        ((fejerWeight m (j - m) : ℝ) : ℂ) * G j := fun j hj ↦ by
      classical
      let c : PontryaginDual Circle → ℂ :=
        Function.extend zpowHom (fun k : ℤ ↦ ((fejerWeight m (k - m) : ℝ) : ℂ) * G k) 0
      have hc : ∀ k : ℤ, c (zpowHom k) = ((fejerWeight m (k - m) : ℝ) : ℂ) * G k :=
        zpowHom_injective.extend_apply _ 0
      let ΓJ : Finset (PontryaginDual Circle) := J.map ⟨zpowHom, zpowHom_injective⟩
      have hP_eq : P = ∑ γ ∈ ΓJ, c γ • toContinuousMap γ := by
        rw [Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
      have hj_mem : zpowHom j ∈ ΓJ := Finset.mem_map.mpr ⟨j, hj, rfl⟩
      rw [hP_eq, fourierCoeff_sum_smul_toContinuousMap]
      simp only [hj_mem, ↓reduceIte, hc j]
    have hnorm_term : ∀ j ∈ J,
        ‖fourierCoeff P (zpowHom j)‖ = fejerWeight m (j - m) * √(m : ℝ) :=
      fun j hj ↦ by
        rw [hcoeff j hj, norm_mul, norm_zadoffChuDFT hm j, Complex.norm_real]
        have hkI : j - m ∈ I := by
          simp only [J, I, Finset.mem_Icc] at hj ⊢; omega
        rw [Real.norm_of_nonneg (fejerWeight_nonneg hm hkI)]
    rw [Finset.sum_congr rfl hnorm_term, ← Finset.sum_mul]
    have hreindex : ∑ j ∈ J, fejerWeight m (j - m) = ∑ k ∈ I, fejerWeight m k := by
      refine Finset.sum_nbij' (fun j ↦ j - m) (fun k ↦ k + m) ?_ ?_
        (fun _ _ ↦ sub_add_cancel _ _) (fun _ _ ↦ add_sub_cancel_right _ _) (fun _ _ ↦ rfl)
      · intro j hj; simp only [J, I, Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; simp only [J, I, Finset.mem_Icc] at hk ⊢; omega
    rw [hreindex, hsum_fejer]
  have hsup : ‖P‖ ≤ (m : ℝ) := by
    rw [ContinuousMap.norm_le _ hm_pos.le]
    intro z
    let K : Circle → ℝ := fun w ↦ (1 / (m : ℝ)) * ‖∑ r ∈ Finset.range m, (w : ℂ) ^ r‖ ^ 2
    have hK_nn : ∀ w : Circle, 0 ≤ K w := fun _ ↦ by positivity
    have hPz : P z = ∑ s ∈ Finset.range m,
        (zadoffChuPhase m s : ℂ) * (((ζ ^ (-(s : ℤ)) * z) ^ (m : ℤ) : Circle) : ℂ) *
          ((K (ζ ^ (-(s : ℤ)) * z) : ℝ) : ℂ) := by
      simp only [P, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        toContinuousMap_apply, zpowHom_apply, smul_eq_mul, G, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hshift_sum : ∑ j ∈ J,
          ((fejerWeight m (j - m) : ℝ) : ℂ) *
            ((zadoffChuPhase m s : ℂ) * ((ζ ^ (-j) : Circle) : ℂ) ^ s) * ((z ^ j : Circle) : ℂ) =
          ∑ k ∈ I,
            (zadoffChuPhase m s : ℂ) * (((ζ ^ (-(s : ℤ)) * z) ^ (m : ℤ) : Circle) : ℂ) *
              (((fejerWeight m k : ℝ) : ℂ) * (((ζ ^ (-(s : ℤ)) * z) ^ k : Circle) : ℂ)) := by
        refine Finset.sum_nbij' (fun j ↦ j - m) (fun k ↦ k + m) ?_ ?_
          (fun _ _ ↦ sub_add_cancel _ _) (fun _ _ ↦ add_sub_cancel_right _ _) ?_
        · intro j hj; simp only [J, I, Finset.mem_Icc] at hj ⊢; omega
        · intro k hk; simp only [J, I, Finset.mem_Icc] at hk ⊢; omega
        · intro j _
          have hzpow : ((ζ ^ (-j) : Circle) : ℂ) ^ s * ((z ^ j : Circle) : ℂ) =
              (((ζ ^ (-(s : ℤ)) * z) ^ (m : ℤ) : Circle) : ℂ) *
                (((ζ ^ (-(s : ℤ)) * z) ^ (j - m) : Circle) : ℂ) := by
            rw [← Circle.coe_pow, ← zpow_natCast, ← Circle.coe_mul, ← Circle.coe_mul, ← zpow_add,
              add_sub_cancel, mul_zpow, ← zpow_mul, ← zpow_mul]
            have hexp : -j * (s : ℤ) = -(s : ℤ) * j := by ring
            rw [hexp]
          calc ((fejerWeight m (j - m) : ℝ) : ℂ) *
                ((zadoffChuPhase m s : ℂ) * ((ζ ^ (-j) : Circle) : ℂ) ^ s) *
                ((z ^ j : Circle) : ℂ)
              = ((fejerWeight m (j - m) : ℝ) : ℂ) * (zadoffChuPhase m s : ℂ) *
                  (((ζ ^ (-j) : Circle) : ℂ) ^ s * ((z ^ j : Circle) : ℂ)) := by ring
            _ = (zadoffChuPhase m s : ℂ) * (((ζ ^ (-(s : ℤ)) * z) ^ (m : ℤ) : Circle) : ℂ) *
                  (((fejerWeight m (j - m) : ℝ) : ℂ) *
                    (((ζ ^ (-(s : ℤ)) * z) ^ (j - m) : Circle) : ℂ)) := by rw [hzpow]; ring
      rw [hshift_sum, ← Finset.mul_sum, fejer_kernel_identity hm (ζ ^ (-(s : ℤ)) * z)]
    have hsumK_C : ((∑ s ∈ Finset.range m, K (ζ ^ (-(s : ℤ)) * z) : ℝ) : ℂ) = (m : ℂ) := by
      rw [Complex.ofReal_sum]
      have hexpK : ∀ s ∈ Finset.range m, ((K (ζ ^ (-(s : ℤ)) * z) : ℝ) : ℂ) =
          ∑ k ∈ I, ((fejerWeight m k : ℝ) : ℂ) * ((z ^ k : Circle) : ℂ) *
            ((ζ ^ (-k) : Circle) : ℂ) ^ s := fun s _ ↦ by
        rw [← fejer_kernel_identity hm (ζ ^ (-(s : ℤ)) * z)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_zpow, Circle.coe_mul, ← Circle.coe_pow, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        have hexp : -(s : ℤ) * k = -k * (s : ℤ) := by ring
        rw [hexp]; ring
      rw [Finset.sum_congr rfl hexpK, Finset.sum_comm]
      have hterm_k : ∀ k ∈ I,
          ∑ s ∈ Finset.range m, ((fejerWeight m k : ℝ) : ℂ) * ((z ^ k : Circle) : ℂ) *
            ((ζ ^ (-k) : Circle) : ℂ) ^ s =
          if k = 0 then (m : ℂ) else 0 := fun k hk ↦ by
        rw [← Finset.mul_sum]
        have hk_bd : -(m : ℤ) < -k ∧ -k < (m : ℤ) := by
          simp only [I, Finset.mem_Icc] at hk; omega
        rw [sum_zeta_zpow_eq hm (-k) hk_bd]
        simp only [neg_eq_zero]
        split_ifs with hk0
        · subst hk0; simp [fejerWeight]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm_k, Finset.sum_ite_eq' I 0]
      have h0I : (0 : ℤ) ∈ I := by simp only [I, Finset.mem_Icc]; omega
      simp [h0I]
    have hsumK : ∑ s ∈ Finset.range m, K (ζ ^ (-(s : ℤ)) * z) = (m : ℝ) :=
      Complex.ofReal_injective (by simpa using hsumK_C)
    rw [hPz]
    calc ‖∑ s ∈ Finset.range m,
          (zadoffChuPhase m s : ℂ) * (((ζ ^ (-(s : ℤ)) * z) ^ (m : ℤ) : Circle) : ℂ) *
            ((K (ζ ^ (-(s : ℤ)) * z) : ℝ) : ℂ)‖
        ≤ ∑ s ∈ Finset.range m,
          ‖(zadoffChuPhase m s : ℂ) * (((ζ ^ (-(s : ℤ)) * z) ^ (m : ℤ) : Circle) : ℂ) *
            ((K (ζ ^ (-(s : ℤ)) * z) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ s ∈ Finset.range m, K (ζ ^ (-(s : ℤ)) * z) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (hK_nn _)]
      _ = (m : ℝ) := hsumK
  have hsid := sum_norm_fourierCoeff_le_sidonConstant_mul_norm ⟨P, hP_mem⟩
  change ∑ γ ∈ analyticCircleSpectrum (2 * m - 1), ‖fourierCoeff P γ‖ ≤
    sidonConstant (analyticCircleSpectrum (2 * m - 1)) * ‖P‖ at hsid
  rw [hl1] at hsid
  have hmul : (m : ℝ) * √(m : ℝ) ≤ (m : ℝ) * sidonConstant (analyticCircleSpectrum (2 * m - 1)) :=
    calc (m : ℝ) * √(m : ℝ)
        ≤ sidonConstant (analyticCircleSpectrum (2 * m - 1)) * ‖P‖ := hsid
      _ ≤ sidonConstant (analyticCircleSpectrum (2 * m - 1)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hsup (sidonConstant_nonneg _)
      _ = (m : ℝ) * sidonConstant (analyticCircleSpectrum (2 * m - 1)) := mul_comm _ _
  exact le_of_mul_le_mul_left hmul hm_pos

/-- **Fejér–Zadoff–Chu Sidon lower bound on `Circle`**: for every integer $d \ge 1$,
$\sqrt{d} / \sqrt{2} \le \mathrm{Sid}(\Gamma_d)$. -/
theorem sqrt_div_sqrt_two_le_sidonConstant_analyticCircleSpectrum {d : ℕ} (hd : 1 ≤ d) :
    √(d : ℝ) / √2 ≤ sidonConstant (analyticCircleSpectrum d) := by
  rw [← Real.sqrt_div (Nat.cast_nonneg d)]
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have hmono : sidonConstant (analyticCircleSpectrum (2 * k - 1)) ≤
        sidonConstant (analyticCircleSpectrum (k + k)) :=
      sidonConstant_mono (analyticCircleSpectrum_mono (by omega))
    refine le_trans ?_ ((sqrt_le_sidonConstant_odd hk).trans hmono)
    exact Real.sqrt_le_sqrt (by push_cast; linarith)
  · have hk1 : 1 ≤ k + 1 := by omega
    have heq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hodd := sqrt_le_sidonConstant_odd hk1
    rw [heq] at hodd
    refine le_trans ?_ hodd
    exact Real.sqrt_le_sqrt (by push_cast; linarith)

/-- **Two-sided Fejér–Zadoff–Chu Sidon and monomial-basis bounds on `Circle`**: for $d \ge 1$,
$\sqrt{d} / \sqrt{2} \le \mathrm{Sid}(\Gamma_d) = \|\mathrm{multiplier}\| \le \sqrt{d}$. -/
theorem sidonConstant_analyticCircleSpectrum_bounds {d : ℕ} (hd : 1 ≤ d) :
    √(d : ℝ) / √2 ≤ sidonConstant (analyticCircleSpectrum d) ∧
      sidonConstant (analyticCircleSpectrum d) =
        ‖(trigPolyUnconditionalBasis
          (analyticCircleSpectrum d)).unconditional_toProjectionFamily.multiplier‖ ∧
      sidonConstant (analyticCircleSpectrum d) ≤ √(d : ℝ) :=
  ⟨sqrt_div_sqrt_two_le_sidonConstant_analyticCircleSpectrum hd,
    sidonConstant_eq_norm_multiplier _,
    sidonConstant_analyticCircleSpectrum_le d⟩

end FejerZadoffChu

end PontryaginDual

end

end
