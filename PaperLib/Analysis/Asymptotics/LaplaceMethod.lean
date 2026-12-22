module

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Exponential Tail Localization, Watson's Lemma, and Laplace's Method

This module develops large-parameter asymptotic expansions and leading-order asymptotics for
vector- and scalar-valued Laplace-type integrals:
1. Fractional power asymptotic scales at $0^+$ and $+\infty$, together with vector-valued
   exponential tail localization showing that integrals over regions where
   $\phi(x) \ge \phi_0 + \eta$ ($\eta > 0$) decay faster than every negative power
   $\lambda^{-\gamma}$ after factoring out $\mathrm{e}^{-\lambda \phi_0}$.
2. Vector-valued Watson's lemma at finite order, to all orders, along integer powers, and on
   bounded intervals $[0, T]$ without global growth hypotheses, bridging
   `PaperLib.Analysis.Asymptotics.PoincareScale` and
   `TauCeti.MeasureTheory.Integral.RpowLaplace`.
3. Laplace's method at a nondegenerate boundary minimum ($\phi'_+(a) > 0$) for Banach-space-valued
   amplitudes and scalar asymptotic equivalence $\sim$.
4. Laplace's method at a nondegenerate interior minimum under a second-order Peano Taylor
   expansion (and for $C^2$ phases with $\phi'(x_0) = 0 < \phi''(x_0)$), together with scalar
   asymptotic equivalence and concrete benchmark integrals.

## Main declarations

- `Asymptotics.isAsymptoticScale_rpow_add_mul_nhdsGT_zero`,
  `Asymptotics.isAsymptoticScale_rpow_add_mul_sub_one_nhdsGT_zero`,
  `Asymptotics.isAsymptoticScale_rpow_neg_add_mul_atTop`,
  `Asymptotics.integrableOn_exp_neg_mul_smul_of_le`,
  `Asymptotics.norm_setIntegral_exp_neg_mul_smul_le`,
  `Asymptotics.norm_setIntegral_exp_neg_mul_smul_le_sub`,
  `Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg`: fractional power scales and
  vector-valued exponential tail localization.
- `Asymptotics.hasPoincareExpansion_laplace_Ioi`,
  `Asymptotics.hasAllOrdersPoincareExpansion_laplace_Ioi`,
  `Asymptotics.hasPoincareExpansion_laplace_Ioi_pow`,
  `Asymptotics.hasAllOrdersPoincareExpansion_laplace_Ioi_pow`,
  `Asymptotics.hasPoincareExpansion_laplace_interval`,
  `Asymptotics.hasAllOrdersPoincareExpansion_laplace_interval`: Watson's lemma on $(0, \infty)$
  and $[0, T]$.
- `Asymptotics.tendsto_laplace_boundary_min`,
  `Asymptotics.isEquivalent_laplace_boundary_min`,
  `Asymptotics.isEquivalent_intervalIntegral_exp_neg_mul`: Laplace's method at a nondegenerate
  boundary minimum.
- `Asymptotics.tendsto_laplace_interior_min`,
  `Asymptotics.isEquivalent_laplace_interior_min`,
  `Asymptotics.tendsto_laplace_interior_min_of_contDiffAt`,
  `Asymptotics.isEquivalent_laplace_interior_min_of_contDiffAt`,
  `Asymptotics.isEquivalent_intervalIntegral_exp_neg_mul_sub_one_sq`: Laplace's method at a
  nondegenerate interior minimum and concrete Gaussian interval check.

## References

* Luis A. Cedeño-Pérez, Alexis E. López-Velázquez, *Invariant Measures in Hamiltonian Systems:
  The Analytical Foundations of Statistical Physics*, arXiv:2604.25066 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### 1. Fractional Power Scales and Vector-Valued Exponential Tail Localization -/

section ExponentialTailLocalization

/-- Fractional real powers $\varphi_k(t) = t^{\alpha + \beta k}$ ($\beta > 0$) form an asymptotic
scale along $\mathcal{N}_{>0}(0)$ on $\mathbb{R}$. -/
theorem isAsymptoticScale_rpow_add_mul_nhdsGT_zero (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsAsymptoticScale (𝓝[>] (0 : ℝ)) (fun k (t : ℝ) ↦ t ^ (α + β * (k : ℝ))) := by
  rw [isAsymptoticScale_iff]
  intro k
  refine isLittleO_of_tendsto'
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) h0 ↦
      absurd h0 (Real.rpow_pos_of_pos ht _).ne') ?_
  have hlim : Tendsto (fun t : ℝ ↦ t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hβ.ne'] using
      (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  dsimp only
  rw [← Real.rpow_sub ht, Nat.cast_add, Nat.cast_one]
  congr 1; ring

/-- Shifted fractional powers $\varphi_k(t) = t^{\alpha + \beta k - 1}$ ($\beta > 0$) form an
asymptotic scale along $\mathcal{N}_{>0}(0)$ on $\mathbb{R}$. -/
theorem isAsymptoticScale_rpow_add_mul_sub_one_nhdsGT_zero (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsAsymptoticScale (𝓝[>] (0 : ℝ)) (fun k (t : ℝ) ↦ t ^ (α + β * (k : ℝ) - 1)) := by
  refine (isAsymptoticScale_rpow_add_mul_nhdsGT_zero (α - 1) hβ).congr fun k ↦
    Eventually.of_forall fun t ↦ ?_
  dsimp only; congr 1; ring

/-- Negative fractional powers $\psi_k(x) = x^{-(\alpha + \beta k)}$ ($\beta > 0$) form an
asymptotic scale along `atTop` on $\mathbb{R}$. -/
theorem isAsymptoticScale_rpow_neg_add_mul_atTop (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsAsymptoticScale (atTop : Filter ℝ) (fun k (x : ℝ) ↦ x ^ (-(α + β * (k : ℝ)))) := by
  rw [isAsymptoticScale_iff]
  intro k
  refine isLittleO_of_tendsto'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx h0 ↦
      absurd h0 (Real.rpow_pos_of_pos hx _).ne') ?_
  refine (tendsto_rpow_neg_atTop hβ).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  rw [← Real.rpow_sub hx, Nat.cast_add, Nat.cast_one]
  congr 1; ring

/-- Monotonicity of exponential Bochner integrability on a measurable set $S$ where the phase
$\phi$ is bounded below by $\phi_0 + \eta$: integrability at $\sigma_0$ implies integrability at
every $\lambda \ge \sigma_0$. -/
theorem integrableOn_exp_neg_mul_smul_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : MeasurableSet S) {ϕ : ℝ → ℝ} (hϕ : AEMeasurable ϕ (volume.restrict S))
    {g : ℝ → E} {ϕ₀ η σ₀ lam : ℝ} (hbound : ∀ x ∈ S, ϕ₀ + η ≤ ϕ x)
    (hint : IntegrableOn (fun x ↦ Real.exp (-σ₀ * ϕ x) • g x) S volume) (hlam : σ₀ ≤ lam) :
    IntegrableOn (fun x ↦ Real.exp (-lam * ϕ x) • g x) S volume := by
  have hident : ∀ x, Real.exp (-lam * ϕ x) • g x =
      Real.exp (-(lam - σ₀) * ϕ x) • (Real.exp (-σ₀ * ϕ x) • g x) := fun x ↦ by
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (-lam * ϕ x) • g x) (volume.restrict S) := by
    simp_rw [hident]
    exact (Real.continuous_exp.measurable.comp_aemeasurable
      (hϕ.const_mul (-(lam - σ₀)))).aestronglyMeasurable.smul hint.aestronglyMeasurable
  refine Integrable.mono' (hint.norm.const_mul (Real.exp (-(lam - σ₀) * (ϕ₀ + η)))) hmeas ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [hident x, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hbound x hx)
      (neg_nonpos.mpr (sub_nonneg.mpr hlam)))) (norm_nonneg _)

/-- Norm bound for exponentially damped vector-valued integrals on $S$ when
$\phi(x) \ge \phi_0 + \eta$ for $x \in S$ and $\lambda \ge \sigma_0$. -/
theorem norm_setIntegral_exp_neg_mul_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : MeasurableSet S) {ϕ : ℝ → ℝ} (hϕ : AEMeasurable ϕ (volume.restrict S))
    {g : ℝ → E} {ϕ₀ η σ₀ lam : ℝ} (hbound : ∀ x ∈ S, ϕ₀ + η ≤ ϕ x)
    (hint : IntegrableOn (fun x ↦ Real.exp (-σ₀ * ϕ x) • g x) S volume) (hlam : σ₀ ≤ lam) :
    ‖∫ x in S, Real.exp (-lam * ϕ x) • g x‖ ≤
      Real.exp (-(lam - σ₀) * (ϕ₀ + η)) * ∫ x in S, ‖Real.exp (-σ₀ * ϕ x) • g x‖ := by
  have hint_lam := integrableOn_exp_neg_mul_smul_of_le hS hϕ hbound hint hlam
  calc ‖∫ x in S, Real.exp (-lam * ϕ x) • g x‖
      ≤ ∫ x in S, ‖Real.exp (-lam * ϕ x) • g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, Real.exp (-(lam - σ₀) * (ϕ₀ + η)) * ‖Real.exp (-σ₀ * ϕ x) • g x‖ := by
        refine integral_mono_ae hint_lam.norm
          (hint.norm.const_mul (Real.exp (-(lam - σ₀) * (ϕ₀ + η)))) ?_
        filter_upwards [ae_restrict_mem hS] with x hx
        have hident : Real.exp (-lam * ϕ x) • g x =
            Real.exp (-(lam - σ₀) * ϕ x) • (Real.exp (-σ₀ * ϕ x) • g x) := by
          rw [smul_smul, ← Real.exp_add]; congr 2; ring
        rw [hident, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hbound x hx)
            (neg_nonpos.mpr (sub_nonneg.mpr hlam)))) (norm_nonneg _)
    _ = Real.exp (-(lam - σ₀) * (ϕ₀ + η)) * ∫ x in S, ‖Real.exp (-σ₀ * ϕ x) • g x‖ :=
        integral_const_mul _ _

/-- Equivalent shifted-baseline form of `norm_setIntegral_exp_neg_mul_smul_le` factoring out
$\mathrm{e}^{-\lambda \phi_0 - (\lambda - \sigma_0) \eta}$ against the $\phi_0$-centered reference
norm integral. -/
theorem norm_setIntegral_exp_neg_mul_smul_le_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set ℝ} (hS : MeasurableSet S) {ϕ : ℝ → ℝ}
    (hϕ : AEMeasurable ϕ (volume.restrict S)) {g : ℝ → E} {ϕ₀ η σ₀ lam : ℝ}
    (hbound : ∀ x ∈ S, ϕ₀ + η ≤ ϕ x)
    (hint : IntegrableOn (fun x ↦ Real.exp (-σ₀ * ϕ x) • g x) S volume) (hlam : σ₀ ≤ lam) :
    ‖∫ x in S, Real.exp (-lam * ϕ x) • g x‖ ≤
      Real.exp (-lam * ϕ₀ - (lam - σ₀) * η) *
        ∫ x in S, ‖Real.exp (-σ₀ * (ϕ x - ϕ₀)) • g x‖ := by
  refine (norm_setIntegral_exp_neg_mul_smul_le hS hϕ hbound hint hlam).trans_eq ?_
  have hshift : ∀ x, ‖Real.exp (-σ₀ * (ϕ x - ϕ₀)) • g x‖ =
      Real.exp (σ₀ * ϕ₀) * ‖Real.exp (-σ₀ * ϕ x) • g x‖ := fun x ↦ by
    have hexp : Real.exp (-σ₀ * (ϕ x - ϕ₀)) = Real.exp (σ₀ * ϕ₀) * Real.exp (-σ₀ * ϕ x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [hshift, integral_const_mul, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Vector-valued exponential tail localization: if $\phi(x) \ge \phi_0 + \eta$ on $S$ with
$\eta > 0$, then
$\mathrm{e}^{\lambda \phi_0} \int_S \mathrm{e}^{-\lambda \phi(x)} g(x)\,\mathrm{d}x
= o(\lambda^{-\gamma})$ as $\lambda \to +\infty$ for every $\gamma \in \mathbb{R}$. -/
theorem isLittleO_exp_mul_smul_setIntegral_rpow_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set ℝ} (hS : MeasurableSet S) {ϕ : ℝ → ℝ}
    (hϕ : AEMeasurable ϕ (volume.restrict S)) {g : ℝ → E} {ϕ₀ η σ₀ : ℝ} (hη : 0 < η)
    (hbound : ∀ x ∈ S, ϕ₀ + η ≤ ϕ x)
    (hint : IntegrableOn (fun x ↦ Real.exp (-σ₀ * ϕ x) • g x) S volume) (γ : ℝ) :
    (fun lam : ℝ ↦ Real.exp (lam * ϕ₀) • ∫ x in S, Real.exp (-lam * ϕ x) • g x) =o[atTop]
      (fun lam ↦ lam ^ (-γ)) := by
  let I₀ : ℝ := ∫ x in S, ‖Real.exp (-σ₀ * ϕ x) • g x‖
  have hbig : (fun lam : ℝ ↦ Real.exp (lam * ϕ₀) • ∫ x in S, Real.exp (-lam * ϕ x) • g x) =O[atTop]
      (fun lam ↦ Real.exp (-η * lam)) := by
    rw [isBigO_iff]
    refine ⟨Real.exp (σ₀ * (ϕ₀ + η)) * I₀, (eventually_ge_atTop σ₀).mono fun lam hlam ↦ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (lam * ϕ₀) * ‖∫ x in S, Real.exp (-lam * ϕ x) • g x‖
        ≤ Real.exp (lam * ϕ₀) * (Real.exp (-(lam - σ₀) * (ϕ₀ + η)) * I₀) := by
          gcongr
          exact norm_setIntegral_exp_neg_mul_smul_le hS hϕ hbound hint hlam
      _ = Real.exp (σ₀ * (ϕ₀ + η)) * I₀ * Real.exp (-η * lam) := by
          have hexp : Real.exp (lam * ϕ₀) * Real.exp (-(lam - σ₀) * (ϕ₀ + η)) =
              Real.exp (σ₀ * (ϕ₀ + η)) * Real.exp (-η * lam) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (lam * ϕ₀) * (Real.exp (-(lam - σ₀) * (ϕ₀ + η)) * I₀)
              = (Real.exp (lam * ϕ₀) * Real.exp (-(lam - σ₀) * (ϕ₀ + η))) * I₀ := by ring
            _ = (Real.exp (σ₀ * (ϕ₀ + η)) * Real.exp (-η * lam)) * I₀ := by rw [hexp]
            _ = Real.exp (σ₀ * (ϕ₀ + η)) * I₀ * Real.exp (-η * lam) := by ring
  have hexp_o : (fun lam : ℝ ↦ Real.exp (-η * lam)) =o[atTop] (fun lam ↦ lam ^ (-γ)) := by
    have hcomp := (isLittleO_rpow_exp_atTop γ).comp_tendsto (tendsto_id.const_mul_atTop hη)
    refine isLittleO_of_tendsto'
      ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam h0 ↦
        absurd h0 (Real.rpow_pos_of_pos hlam _).ne') ?_
    have hlim := hcomp.tendsto_div_nhds_zero.const_mul (η ^ (-γ))
    rw [mul_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.mul_rpow hη.le hlam.le, Real.rpow_neg hη.le, Real.rpow_neg hlam.le, neg_mul,
      Real.exp_neg]
    field_simp [(Real.rpow_pos_of_pos hη γ).ne', (Real.rpow_pos_of_pos hlam γ).ne',
      (Real.exp_pos (η * lam)).ne']
  exact hbig.trans_isLittleO hexp_o

end ExponentialTailLocalization

/-! ### 2. Watson's Lemma for Half-Line and Finite-Interval Laplace Integrals -/

section WatsonsLemma

private lemma integrableOn_and_integral_exp_smul_rpow_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) (v : E) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) • (t ^ (a - 1) • v)) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • (t ^ (a - 1) • v)) =
        lam ^ (-a) • (Real.Gamma a • v) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-lam * t) • (t ^ (a - 1) • v)) =
      fun t : ℝ ↦ (t ^ (a - 1) * Real.exp (-(lam * t))) • v := by
    ext t; rw [smul_smul, neg_mul, mul_comm]
  rw [hfun]
  refine ⟨(TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hlam).smul_const v, ?_⟩
  rw [integral_smul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hlam,
    one_div, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, mul_smul]

/-- **Watson's Lemma (finite-order vector-valued form on $(0, \infty)$).** If
$t \mapsto \mathrm{e}^{-\sigma_0 t} f(t)$ is Bochner integrable on $(0, \infty)$ into a real Banach
space $E$ and $f$ admits an order-$N$ Poincaré expansion along $t^{\alpha + \beta k - 1}$
($\alpha > 0, \beta > 0$) as $t \to 0^+$, then
$\lambda \mapsto \int_0^{\infty} \mathrm{e}^{-\lambda t} f(t)\,\mathrm{d}t$ admits an order-$N$
Poincaré expansion along $\lambda^{-(\alpha + \beta k)}$ as $\lambda \to +\infty$ with coefficients
$\Gamma(\alpha + \beta k) \cdot c_k$. -/
theorem hasPoincareExpansion_laplace_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α β σ₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) {f : ℝ → E} {c : ℕ → E} {N : ℕ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-σ₀ * t) • f t) (Ioi 0) volume)
    (hf : HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ (α + β * (k : ℝ) - 1)) f c N) :
    HasPoincareExpansion atTop (fun k (lam : ℝ) ↦ lam ^ (-(α + β * (k : ℝ))))
      (fun lam ↦ ∫ t in Ioi 0, Real.exp (-lam * t) • f t)
      (fun k ↦ Real.Gamma (α + β * (k : ℝ)) • c k) N := by
  rw [hasPoincareExpansion_iff] at hf ⊢
  let a : ℕ → ℝ := fun k ↦ α + β * (k : ℝ)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
  let R : ℝ → E := fun t ↦ f t - ∑ k ∈ Finset.range N, t ^ (a k - 1) • c k
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hf
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC_ev
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  have hR_bound : ∀ t ∈ Ioc 0 δ, ‖R t‖ ≤ C' * t ^ (a N - 1) := fun t ht ↦ by
    have h1 : ‖R t‖ ≤ C * ‖t ^ (a N - 1)‖ := hδ_sub ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _))
  let σ₁ : ℝ := max σ₀ 1
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_int : ∀ {lam : ℝ}, σ₁ ≤ lam →
      IntegrableOn (fun t ↦ Real.exp (-lam * t) • R t) (Ioi 0) volume ∧
        (∫ t in Ioi 0, Real.exp (-lam * t) • f t) -
            ∑ k ∈ Finset.range N, lam ^ (-a k) • (Real.Gamma (a k) • c k) =
          ∫ t in Ioi 0, Real.exp (-lam * t) • R t := by
    intro lam hlam
    have hlam_pos : 0 < lam := hσ₁_pos.trans_le hlam
    have hf_lam : IntegrableOn (fun t ↦ Real.exp (-lam * t) • f t) (Ioi 0) volume :=
      integrableOn_exp_neg_mul_smul_of_le measurableSet_Ioi measurable_id.aemeasurable
        (ϕ₀ := -1) (η := 1) (fun t (ht : 0 < t) ↦ by dsimp only [id_eq]; linarith)
        hint ((le_max_left _ _).trans hlam)
    have hsum_int : IntegrableOn
        (fun t ↦ ∑ k ∈ Finset.range N, Real.exp (-lam * t) • (t ^ (a k - 1) • c k))
        (Ioi 0) volume :=
      integrable_finsetSum _ fun k _ ↦
        (integrableOn_and_integral_exp_smul_rpow_Ioi (ha_pos k) hlam_pos (c k)).1
    have hsub_eq : (fun t ↦ Real.exp (-lam * t) • R t) =
        fun t ↦ Real.exp (-lam * t) • f t -
          ∑ k ∈ Finset.range N, Real.exp (-lam * t) • (t ^ (a k - 1) • c k) := by
      ext t; dsimp only [R]; rw [smul_sub, Finset.smul_sum]
    rw [hsub_eq]
    refine ⟨hf_lam.sub hsum_int, ?_⟩
    rw [integral_sub hf_lam hsum_int, integral_finsetSum _ fun k _ ↦
      (integrableOn_and_integral_exp_smul_rpow_Ioi (ha_pos k) hlam_pos (c k)).1]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦
      (integrableOn_and_integral_exp_smul_rpow_Ioi (ha_pos k) hlam_pos (c k)).2.symm)
  have hhead : (fun lam : ℝ ↦ ∫ t in Ioc 0 δ, Real.exp (-lam * t) • R t) =O[atTop]
      (fun lam ↦ lam ^ (-a N)) := by
    rw [isBigO_iff]
    refine ⟨C' * Real.Gamma (a N), (eventually_ge_atTop σ₁).mono fun lam hlam ↦ ?_⟩
    have hlam_pos : 0 < lam := hσ₁_pos.trans_le hlam
    have hint_maj : IntegrableOn (fun t : ℝ ↦ C' * (t ^ (a N - 1) * Real.exp (-(lam * t))))
        (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (ha_pos N) hlam_pos).const_mul C'
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hlam_pos _).le]
    calc ‖∫ t in Ioc 0 δ, Real.exp (-lam * t) • R t‖
        ≤ ∫ t in Ioc 0 δ, ‖Real.exp (-lam * t) • R t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 δ, C' * (t ^ (a N - 1) * Real.exp (-(lam * t))) := by
          refine integral_mono_ae ((hR_int hlam).1.mono_set Ioc_subset_Ioi_self).norm
            (hint_maj.mono_set Ioc_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, mul_comm (Real.exp _)]
          exact (mul_le_mul_of_nonneg_right (hR_bound t ht) (Real.exp_pos _).le).trans_eq (by ring)
      _ ≤ ∫ t in Ioi 0, C' * (t ^ (a N - 1) * Real.exp (-(lam * t))) := by
          refine setIntegral_mono_set hint_maj ?_ Ioc_subset_Ioi_self.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t); positivity
      _ = C' * Real.Gamma (a N) * lam ^ (-a N) := by
          rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (ha_pos N) hlam_pos,
            one_div, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
          ring
  have htail : (fun lam : ℝ ↦ ∫ t in Ioi δ, Real.exp (-lam * t) • R t) =O[atTop]
      (fun lam ↦ lam ^ (-a N)) := by
    have hR_Ioiδ : IntegrableOn (fun t ↦ Real.exp (-σ₁ * t) • R t) (Ioi δ) volume :=
      (hR_int le_rfl).1.mono_set (Ioi_subset_Ioi hδ_pos.le)
    have ho := isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Ioi
      measurable_id.aemeasurable hδ_pos (ϕ₀ := 0) (fun t (ht : δ < t) ↦ by simp [ht.le])
      (by simpa using hR_Ioiδ) (a N)
    exact (ho.congr_left fun lam ↦ by simp).isBigO
  refine (hhead.add htail).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop σ₁] with lam hlam
  have hsplit : ∫ t in Ioi 0, Real.exp (-lam * t) • R t =
      (∫ t in Ioc 0 δ, Real.exp (-lam * t) • R t) +
        ∫ t in Ioi δ, Real.exp (-lam * t) • R t := by
    rw [← Ioc_union_Ioi_eq_Ioi hδ_pos.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hR_int hlam).1.mono_set Ioc_subset_Ioi_self)
      ((hR_int hlam).1.mono_set (Ioi_subset_Ioi hδ_pos.le))]
  exact ((hR_int hlam).2.trans hsplit).symm

/-- **Watson's Lemma (all-orders vector-valued form on $(0, \infty)$).** -/
theorem hasAllOrdersPoincareExpansion_laplace_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α β σ₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → E} {c : ℕ → E}
    (hint : IntegrableOn (fun t ↦ Real.exp (-σ₀ * t) • f t) (Ioi 0) volume)
    (hf : HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k t ↦ t ^ (α + β * (k : ℝ) - 1)) f c) :
    HasAllOrdersPoincareExpansion atTop (fun k (lam : ℝ) ↦ lam ^ (-(α + β * (k : ℝ))))
      (fun lam ↦ ∫ t in Ioi 0, Real.exp (-lam * t) • f t)
      (fun k ↦ Real.Gamma (α + β * (k : ℝ)) • c k) := by
  rw [hasAllOrdersPoincareExpansion_iff] at hf ⊢
  exact fun N ↦ hasPoincareExpansion_laplace_Ioi hα hβ hint (hf N)

/-- **Watson's Lemma (finite-order integer-power specialization $\alpha = \beta = 1$).** -/
theorem hasPoincareExpansion_laplace_Ioi_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ₀ : ℝ} {f : ℝ → E} {c : ℕ → E} {N : ℕ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-σ₀ * t) • f t) (Ioi 0) volume)
    (hf : HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ k) f c N) :
    HasPoincareExpansion atTop (fun k (lam : ℝ) ↦ (lam ^ (k + 1))⁻¹)
      (fun lam ↦ ∫ t in Ioi 0, Real.exp (-lam * t) • f t)
      (fun k ↦ (k.factorial : ℝ) • c k) N := by
  have hf' : HasPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k t ↦ t ^ ((1 : ℝ) + 1 * (k : ℝ) - 1)) f c N := by
    rw [hasPoincareExpansion_iff] at hf ⊢
    refine hf.congr' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with t (_ : 0 < t)
      refine congrArg (f t - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [show (1 : ℝ) + 1 * (k : ℝ) - 1 = (k : ℝ) by ring, Real.rpow_natCast]
    · filter_upwards [eventually_mem_nhdsWithin] with t (_ : 0 < t)
      rw [show (1 : ℝ) + 1 * (N : ℝ) - 1 = (N : ℝ) by ring, Real.rpow_natCast]
  have hw := hasPoincareExpansion_laplace_Ioi zero_lt_one zero_lt_one hint hf'
  rw [hasPoincareExpansion_iff] at hw ⊢
  refine hw.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hexp1 : -((1 : ℝ) + 1 * (k : ℝ)) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp1, Real.rpow_neg hlam.le, Real.rpow_natCast,
      show (1 : ℝ) + 1 * (k : ℝ) = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hexp1 : -((1 : ℝ) + 1 * (N : ℝ)) = -((N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp1, Real.rpow_neg hlam.le, Real.rpow_natCast]

/-- **Watson's Lemma (all-orders integer-power specialization $\alpha = \beta = 1$).** -/
theorem hasAllOrdersPoincareExpansion_laplace_Ioi_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ₀ : ℝ} {f : ℝ → E} {c : ℕ → E}
    (hint : IntegrableOn (fun t ↦ Real.exp (-σ₀ * t) • f t) (Ioi 0) volume)
    (hf : HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k t ↦ t ^ k) f c) :
    HasAllOrdersPoincareExpansion atTop (fun k (lam : ℝ) ↦ (lam ^ (k + 1))⁻¹)
      (fun lam ↦ ∫ t in Ioi 0, Real.exp (-lam * t) • f t)
      (fun k ↦ (k.factorial : ℝ) • c k) := by
  rw [hasAllOrdersPoincareExpansion_iff] at hf ⊢
  exact fun N ↦ hasPoincareExpansion_laplace_Ioi_pow hint (hf N)

/-- **Watson's Lemma on a finite interval $[0, T]$ (finite-order vector-valued form).** Requires
only local Bochner integrability on $(0, T]$ ($T > 0$) with zero global growth assumptions. -/
theorem hasPoincareExpansion_laplace_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    {f : ℝ → E} {c : ℕ → E} {N : ℕ} (hint : IntegrableOn f (Ioc 0 T) volume)
    (hf : HasPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k t ↦ t ^ (α + β * (k : ℝ) - 1)) f c N) :
    HasPoincareExpansion atTop (fun k (lam : ℝ) ↦ lam ^ (-(α + β * (k : ℝ))))
      (fun lam ↦ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) • f t)
      (fun k ↦ Real.Gamma (α + β * (k : ℝ)) • c k) N := by
  let f_ext : ℝ → E := (Ioc 0 T).indicator f
  have hf_eq : f =ᶠ[𝓝[>] (0 : ℝ)] f_ext :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT hT) fun t ht ↦ (indicator_of_mem ht f).symm
  have hint_ext : IntegrableOn (fun t ↦ Real.exp (-(0 : ℝ) * t) • f_ext t) (Ioi 0) volume := by
    have h1 : (fun t : ℝ ↦ Real.exp (-(0 : ℝ) * t) • f_ext t) = (Ioc 0 T).indicator f := by
      ext t; simp [f_ext]
    rw [h1]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr hint).integrableOn
  refine (hasPoincareExpansion_laplace_Ioi hα hβ hint_ext (hf.congr_left hf_eq)).congr_left
    (Eventually.of_forall fun lam ↦ ?_)
  dsimp only [f_ext]
  rw [intervalIntegral.integral_of_le hT.le]
  have hind : (fun t : ℝ ↦ Real.exp (-lam * t) • (Ioc 0 T).indicator f t) =
      (Ioc 0 T).indicator (fun t ↦ Real.exp (-lam * t) • f t) := by
    ext t; by_cases ht : t ∈ Ioc 0 T <;> simp [ht]
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- **Watson's Lemma on a finite interval $[0, T]$ (all-orders vector-valued form).** -/
theorem hasAllOrdersPoincareExpansion_laplace_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    {f : ℝ → E} {c : ℕ → E} (hint : IntegrableOn f (Ioc 0 T) volume)
    (hf : HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k t ↦ t ^ (α + β * (k : ℝ) - 1)) f c) :
    HasAllOrdersPoincareExpansion atTop (fun k (lam : ℝ) ↦ lam ^ (-(α + β * (k : ℝ))))
      (fun lam ↦ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) • f t)
      (fun k ↦ Real.Gamma (α + β * (k : ℝ)) • c k) := by
  rw [hasAllOrdersPoincareExpansion_iff] at hf ⊢
  exact fun N ↦ hasPoincareExpansion_laplace_interval hα hβ hT hint (hf N)

end WatsonsLemma

/-! ### 3. Laplace's Method at a Nondegenerate Boundary Minimum -/

section LaplaceHelpers

private lemma intervalIntegrable_mono_Icc {E : Type*} [NormedAddCommGroup E]
    {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable f volume u v := by
  refine hf.mono_set ?_
  rw [uIcc_of_le huv, uIcc_of_le (hau.trans (huv.trans hvb))]
  exact Icc_subset_Icc hau hvb

private lemma intervalIntegrable_exp_neg_mul_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : ℝ} (huv : u ≤ v) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc u v))
    {g : ℝ → E} (hg : IntervalIntegrable g volume u v) (lam : ℝ) :
    IntervalIntegrable (fun x ↦ Real.exp (-lam * ψ x) • g x) volume u v := by
  refine hg.continuousOn_smul ?_
  rw [uIcc_of_le huv]
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ)

private lemma intervalIntegral_exp_subinterval_le {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc a b)) (lam : ℝ) :
    (∫ x in u..v, Real.exp (-lam * ψ x)) ≤ ∫ x in a..b, Real.exp (-lam * ψ x) := by
  have hab : a ≤ b := hau.trans (huv.trans hvb)
  have hint : IntegrableOn (fun x ↦ Real.exp (-lam * ψ x)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hψ)).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Eventually.of_forall (Ioc_subset_Ioc hau hvb))

private lemma norm_intervalIntegral_exp_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v θ : ℝ} (huv : u ≤ v) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc u v))
    {h : ℝ → E} (hh_int : IntervalIntegrable h volume u v) (hh_le : ∀ x ∈ Ioc u v, ‖h x‖ ≤ θ)
    (lam : ℝ) :
    ‖∫ x in u..v, Real.exp (-lam * ψ x) • h x‖ ≤
      θ * ∫ x in u..v, Real.exp (-lam * ψ x) := by
  have hψ_exp : ContinuousOn (fun x ↦ Real.exp (-lam * ψ x)) (Icc u v) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ)
  have hint_lhs := (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
    (intervalIntegrable_exp_neg_mul_smul huv hψ hh_int lam)
  have hint_rhs := ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
    (hψ_exp.intervalIntegrable_of_Icc (μ := volume) huv)).const_mul θ
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_lhs.norm hint_rhs ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hh_le x hx) (Real.exp_pos _).le

private lemma tendsto_rpow_smul_intervalIntegral_exp_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : ℝ} (huv : u < v) {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc u v))
    (hψ_pos : ∀ x ∈ Icc u v, 0 < ψ x) {g : ℝ → E} (hg : IntervalIntegrable g volume u v)
    (γ : ℝ) :
    Tendsto (fun lam : ℝ ↦ lam ^ γ • ∫ x in u..v, Real.exp (-lam * ψ x) • g x) atTop (𝓝 0) := by
  obtain ⟨x_min, hx_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) hψ_cont
  have hη : 0 < ψ x_min := hψ_pos x_min hx_mem
  have hg_Ioc : IntegrableOn (fun x ↦ Real.exp (-(0 : ℝ) * ψ x) • g x) (Ioc u v) volume := by
    simpa using (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp hg
  have hψ_meas : AEMeasurable ψ (volume.restrict (Ioc u v)) :=
    (hψ_cont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have ho := isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Ioc hψ_meas hη
    (ϕ₀ := 0) (fun x hx ↦ by simpa using hx_min (Ioc_subset_Icc_self hx)) hg_Ioc γ
  have ho' : (fun lam : ℝ ↦ ∫ x in Ioc u v, Real.exp (-lam * ψ x) • g x) =o[atTop]
      (fun lam ↦ lam ^ (-γ)) :=
    ho.congr_left fun lam ↦ by rw [mul_zero, Real.exp_zero, one_smul]
  refine ho'.tendsto_inv_smul_nhds_zero.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only
  rw [Real.rpow_neg hlam.le, inv_inv, intervalIntegral.integral_of_le huv.le]

end LaplaceHelpers

section LaplaceBoundary

private lemma intervalIntegral_exp_neg_mul_sub {a δ q : ℝ} (hq : q ≠ 0) :
    (∫ x in a..(a + δ), Real.exp (-q * (x - a))) = (1 - Real.exp (-q * δ)) / q := by
  let F : ℝ → ℝ := fun x ↦ -q⁻¹ * Real.exp (-q * (x - a))
  have hderiv : ∀ x ∈ uIcc a (a + δ), HasDerivAt F (Real.exp (-q * (x - a))) x := fun x _ ↦ by
    have hd := (((hasDerivAt_id x).sub_const a).const_mul (-q)).exp.const_mul (-q⁻¹)
    exact hd.congr_deriv (by dsimp only [id_eq]; field_simp [hq])
  have hint : IntervalIntegrable (fun x ↦ Real.exp (-q * (x - a))) volume a (a + δ) :=
    Continuous.intervalIntegrable (by fun_prop) a (a + δ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [show a + δ - a = δ by ring, sub_self, mul_zero, Real.exp_zero]
  field_simp [hq]
  ring

private lemma tendsto_mul_intervalIntegral_exp_boundary_one {a b ϕ' : ℝ} (hab : a < b)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc a b)) (hψ_pos : ∀ x ∈ Ioc a b, 0 < ψ x)
    (hψ_deriv : HasDerivWithinAt ψ ϕ' (Ici a) a) (hϕ' : 0 < ϕ') (hψa : ψ a = 0) :
    Tendsto (fun lam : ℝ ↦ lam * ∫ x in a..b, Real.exp (-lam * ψ x)) atTop (𝓝 (ϕ')⁻¹) := by
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases le_or_gt u 0 with hu0 | hu0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hpos_int : 0 ≤ ∫ x in a..b, Real.exp (-lam * ψ x) :=
        intervalIntegral.integral_nonneg hab.le fun _ _ ↦ (Real.exp_pos _).le
      exact hu0.trans_lt (lt_of_le_of_ne (mul_nonneg hlam.le hpos_int) fun h0 ↦ by
        have hint0 := (mul_eq_zero.mp h0.symm).resolve_left hlam.ne'
        have hcont : ContinuousOn (fun x ↦ Real.exp (-lam * ψ x)) (Icc a b) :=
          Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_cont)
        obtain ⟨x, _, hx0⟩ : ∃ x ∈ Icc a b, Real.exp (-lam * ψ x) = 0 := by
          by_contra! hne
          have hpos_on : ∀ x ∈ Ioo a b, 0 < Real.exp (-lam * ψ x) := fun x _ ↦ Real.exp_pos _
          linarith [intervalIntegral.integral_pos hab hcont
            (fun x _ ↦ (Real.exp_pos _).le) ⟨a, left_mem_Icc.mpr hab.le, Real.exp_pos _⟩]
        exact (Real.exp_pos _).ne' hx0)
    · have hr_pos : 0 < u⁻¹ - ϕ' := sub_pos.mpr ((lt_inv_comm₀ hu0 hϕ').mp hu)
      let r : ℝ := (u⁻¹ - ϕ') / 2
      have hr : 0 < r := half_pos hr_pos
      have hlt_inv : u < (ϕ' + r)⁻¹ := by
        rw [lt_inv_comm₀ hu0 (by linarith)]
        dsimp [r]; linarith
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
        Metric.mem_nhdsWithin_iff.mp ((hasDerivWithinAt_iff_isLittleO.mp hψ_deriv).def hr)
      let δ : ℝ := min ((b - a) / 2) (δ₁ / 2)
      have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδ₁)
      have haδ_le : a + δ ≤ b := by have := min_le_left ((b - a) / 2) (δ₁ / 2); linarith
      have hψ_upper : ∀ x ∈ Icc a (a + δ), ψ x ≤ (ϕ' + r) * (x - a) := fun x hx ↦ by
        have hx_nn : 0 ≤ x - a := sub_nonneg.mpr hx.1
        have hx_dist : dist x a < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg hx_nn]
          have : δ ≤ δ₁ / 2 := min_le_right _ _; linarith [hx.2]
        have hn : ‖ψ x - ψ a - (x - a) • ϕ'‖ ≤ r * ‖x - a‖ := hδ₁_sub ⟨hx_dist, hx.1⟩
        rw [hψa, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg hx_nn, abs_le] at hn
        linarith [hn.2]
      have hlim : Tendsto (fun lam : ℝ ↦ (1 - Real.exp (-(lam * (ϕ' + r)) * δ)) / (ϕ' + r))
          atTop (𝓝 ((ϕ' + r)⁻¹)) := by
        have hexp0 : Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * (ϕ' + r)) * δ)) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          refine (tendsto_neg_atTop_atBot.comp
            (tendsto_id.const_mul_atTop (mul_pos (by linarith : 0 < ϕ' + r) hδ))).congr fun lam ↦ ?_
          dsimp only [Function.comp_apply, id_eq]; ring
        simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div_const (ϕ' + r)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (lt_mem_nhds hlt_inv)]
        with lam hlam hlow
      refine hlow.trans_le ?_
      have hmono : (∫ x in a..(a + δ), Real.exp (-(lam * (ϕ' + r)) * (x - a))) ≤
          ∫ x in a..(a + δ), Real.exp (-lam * ψ x) :=
        intervalIntegral.integral_mono_on (by linarith)
          (Continuous.intervalIntegrable (by fun_prop) a (a + δ))
          ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (hψ_cont.mono (Icc_subset_Icc_right haδ_le)))).intervalIntegrable_of_Icc (by linarith))
          fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hψ_upper x hx])
      calc (1 - Real.exp (-(lam * (ϕ' + r)) * δ)) / (ϕ' + r)
          = lam * ∫ x in a..(a + δ), Real.exp (-(lam * (ϕ' + r)) * (x - a)) := by
            rw [intervalIntegral_exp_neg_mul_sub (mul_pos hlam (by linarith)).ne']
            field_simp [hlam.ne', (show (0 : ℝ) < ϕ' + r by linarith).ne']
        _ ≤ lam * ∫ x in a..(a + δ), Real.exp (-lam * ψ x) :=
            mul_le_mul_of_nonneg_left hmono hlam.le
        _ ≤ lam * ∫ x in a..b, Real.exp (-lam * ψ x) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral_exp_subinterval_le le_rfl (by linarith) haδ_le hψ_cont lam) hlam.le
  · have hu_pos : 0 < u := (inv_pos.mpr hϕ').trans hu
    let r : ℝ := min (ϕ' / 2) ((ϕ' - u⁻¹) / 2)
    have hr : 0 < r :=
      lt_min (half_pos hϕ') (half_pos (sub_pos.mpr ((inv_lt_comm₀ hϕ' hu_pos).mp hu)))
    have hϕ'r_pos : 0 < ϕ' - r := by have : r ≤ ϕ' / 2 := min_le_left _ _; linarith
    have hinv_lt : (ϕ' - r)⁻¹ < u := by
      rw [inv_lt_comm₀ hϕ'r_pos hu_pos]
      have : r ≤ (ϕ' - u⁻¹) / 2 := min_le_right _ _; linarith
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hasDerivWithinAt_iff_isLittleO.mp hψ_deriv).def hr)
    let δ : ℝ := min ((b - a) / 2) (δ₁ / 2)
    have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδ₁)
    have haδ_lt_b : a + δ < b := by have := min_le_left ((b - a) / 2) (δ₁ / 2); linarith
    have hψ_lower : ∀ x ∈ Icc a (a + δ), (ϕ' - r) * (x - a) ≤ ψ x := fun x hx ↦ by
      have hx_nn : 0 ≤ x - a := sub_nonneg.mpr hx.1
      have hx_dist : dist x a < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg hx_nn]
        have : δ ≤ δ₁ / 2 := min_le_right _ _; linarith [hx.2]
      have hn : ‖ψ x - ψ a - (x - a) • ϕ'‖ ≤ r * ‖x - a‖ := hδ₁_sub ⟨hx_dist, hx.1⟩
      rw [hψa, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg hx_nn, abs_le] at hn
      linarith [hn.1]
    have htail_lim : Tendsto (fun lam : ℝ ↦ lam * ∫ x in (a + δ)..b, Real.exp (-lam * ψ x))
        atTop (𝓝 0) := by
      have h := tendsto_rpow_smul_intervalIntegral_exp_zero haδ_lt_b
        (hψ_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun x hx ↦ hψ_pos x ⟨by linarith [hx.1], hx.2⟩)
        (intervalIntegrable_const (c := (1 : ℝ))) (1 : ℝ)
      refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam _ ↦ ?_)
      simp [Real.rpow_one]
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      htail_lim.eventually (gt_mem_nhds (sub_pos.mpr hinv_lt))] with lam hlam htail
    have hint_ab : IntervalIntegrable (fun x ↦ Real.exp (-lam * ψ x)) volume a b :=
      (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := -lam)).mul hψ_cont)).intervalIntegrable_of_Icc hab.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc le_rfl (by linarith) haδ_lt_b.le hint_ab)
      (intervalIntegrable_mono_Icc (by linarith) haδ_lt_b.le le_rfl hint_ab), mul_add]
    have hmono : (∫ x in a..(a + δ), Real.exp (-lam * ψ x)) ≤
        ∫ x in a..(a + δ), Real.exp (-(lam * (ϕ' - r)) * (x - a)) :=
      intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_mono_Icc le_rfl (by linarith) haδ_lt_b.le hint_ab)
        (Continuous.intervalIntegrable (by fun_prop) a (a + δ))
        fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hψ_lower x hx])
    have hhead_le : lam * (∫ x in a..(a + δ), Real.exp (-lam * ψ x)) ≤ (ϕ' - r)⁻¹ := by
      calc lam * (∫ x in a..(a + δ), Real.exp (-lam * ψ x))
          ≤ lam * ∫ x in a..(a + δ), Real.exp (-(lam * (ϕ' - r)) * (x - a)) :=
            mul_le_mul_of_nonneg_left hmono hlam.le
        _ = (1 - Real.exp (-(lam * (ϕ' - r)) * δ)) / (ϕ' - r) := by
            rw [intervalIntegral_exp_neg_mul_sub (mul_pos hlam hϕ'r_pos).ne']
            field_simp [hlam.ne', hϕ'r_pos.ne']
        _ ≤ 1 / (ϕ' - r) := by gcongr; linarith [Real.exp_pos (-(lam * (ϕ' - r)) * δ)]
        _ = (ϕ' - r)⁻¹ := one_div _
    linarith

/-- **Laplace's Method at a Nondegenerate Boundary Minimum (Banach-space-valued form).** Let
$a < b$, let $\phi$ be continuous on $[a, b]$ with $\phi(a) < \phi(x)$ on $(a, b]$ and right
derivative $\phi'_+(a) = \phi' > 0$, and let $g : \mathbb{R} \to E$ be Bochner integrable on
$[a, b]$ into a real Banach space $E$ with $\lim_{x \to a^+} g(x) = g_0$. Then
$\lambda \mathrm{e}^{\lambda \phi(a)} \int_a^b \mathrm{e}^{-\lambda \phi(x)} g(x)\,\mathrm{d}x \to
(\phi')^{-1} g_0$ as $\lambda \to +\infty$. -/
theorem tendsto_laplace_boundary_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b ϕ' : ℝ} (hab : a < b) {ϕ : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_min : ∀ x ∈ Ioc a b, ϕ a < ϕ x)
    (hϕ_deriv : HasDerivWithinAt ϕ ϕ' (Ici a) a) (hϕ' : 0 < ϕ')
    {g : ℝ → E} {g₀ : E} (hg_int : IntervalIntegrable g volume a b)
    (hg_lim : Tendsto g (𝓝[>] a) (𝓝 g₀)) :
    Tendsto (fun lam : ℝ ↦ (lam * Real.exp (lam * ϕ a)) •
      ∫ x in a..b, Real.exp (-lam * ϕ x) • g x) atTop (𝓝 ((ϕ')⁻¹ • g₀)) := by
  let ψ : ℝ → ℝ := fun x ↦ ϕ x - ϕ a
  have hψ_cont : ContinuousOn ψ (Icc a b) := hϕ_cont.sub continuousOn_const
  have hψ_scalar : Tendsto (fun lam : ℝ ↦ lam * ∫ x in a..b, Real.exp (-lam * ψ x))
      atTop (𝓝 (ϕ')⁻¹) :=
    tendsto_mul_intervalIntegral_exp_boundary_one hab hψ_cont
      (fun x hx ↦ sub_pos.mpr (hϕ_min x hx)) (hϕ_deriv.sub_const (ϕ a)) hϕ' (sub_self _)
  have hrem_zero : Tendsto (fun lam : ℝ ↦ lam •
      ∫ x in a..b, Real.exp (-lam * ψ x) • (g x - g₀)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let θ : ℝ := (ε / 2) / ((ϕ')⁻¹ + 1)
    have hθ : 0 < θ := div_pos (half_pos hε) (by positivity)
    obtain ⟨δ₂, hδ₂_gt, hδ₂_sub⟩ :=
      mem_nhdsGT_iff_exists_Ioc_subset.mp (Metric.tendsto_nhds.mp hg_lim θ hθ)
    let δ : ℝ := min ((b - a) / 2) ((δ₂ - a) / 2)
    have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hab)) (half_pos (sub_pos.mpr hδ₂_gt))
    have haδ_lt_b : a + δ < b := by have := min_le_left ((b - a) / 2) ((δ₂ - a) / 2); linarith
    have hg_rem : IntervalIntegrable (fun x ↦ g x - g₀) volume a b :=
      hg_int.sub intervalIntegrable_const
    have htail := tendsto_rpow_smul_intervalIntegral_exp_zero haδ_lt_b
      (hψ_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx ↦ sub_pos.mpr (hϕ_min x ⟨by linarith [hx.1], hx.2⟩))
      (intervalIntegrable_mono_Icc (by linarith) haδ_lt_b.le le_rfl hg_rem) (1 : ℝ)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hψ_scalar.eventually (gt_mem_nhds (lt_add_one (ϕ')⁻¹)),
      (Metric.tendsto_nhds.mp htail (ε / 2) (half_pos hε))] with lam hlam hscal htail_lt
    rw [dist_zero_right]
    have hint_full := intervalIntegrable_exp_neg_mul_smul hab.le hψ_cont hg_rem lam
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc le_rfl (by linarith) haδ_lt_b.le hint_full)
      (intervalIntegrable_mono_Icc (by linarith) haδ_lt_b.le le_rfl hint_full), smul_add]
    have htail_norm : ‖lam • ∫ x in (a + δ)..b, Real.exp (-lam * ψ x) • (g x - g₀)‖ < ε / 2 := by
      simpa [dist_zero_right, Real.rpow_one] using htail_lt
    have hhead_norm : ‖lam • ∫ x in a..(a + δ), Real.exp (-lam * ψ x) • (g x - g₀)‖ < ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      have hbnd := norm_intervalIntegral_exp_smul_le (by linarith)
        (hψ_cont.mono (Icc_subset_Icc_right haδ_lt_b.le))
        (intervalIntegrable_mono_Icc le_rfl (by linarith) haδ_lt_b.le hg_rem)
        (fun x hx ↦ by
          rw [← dist_eq_norm]
          have hd : dist (g x) g₀ < θ := hδ₂_sub ⟨hx.1, by
            have : δ ≤ (δ₂ - a) / 2 := min_le_right _ _; linarith [hx.2, hδ₂_gt]⟩
          exact hd.le) lam
      calc lam * ‖∫ x in a..(a + δ), Real.exp (-lam * ψ x) • (g x - g₀)‖
          ≤ lam * (θ * ∫ x in a..(a + δ), Real.exp (-lam * ψ x)) :=
            mul_le_mul_of_nonneg_left hbnd hlam.le
        _ = θ * (lam * ∫ x in a..(a + δ), Real.exp (-lam * ψ x)) := by ring
        _ ≤ θ * (lam * ∫ x in a..b, Real.exp (-lam * ψ x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (intervalIntegral_exp_subinterval_le le_rfl (by linarith) haδ_lt_b.le hψ_cont lam)
              hlam.le) hθ.le
        _ < θ * ((ϕ')⁻¹ + 1) := mul_lt_mul_of_pos_left hscal hθ
        _ = ε / 2 := by dsimp [θ]; field_simp [(show (0 : ℝ) < (ϕ')⁻¹ + 1 by positivity).ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hsum := (hψ_scalar.smul_const g₀).add hrem_zero
  rw [add_zero] at hsum
  refine hsum.congr fun lam ↦ ?_
  have hconst_int := intervalIntegrable_exp_neg_mul_smul hab.le hψ_cont
    (intervalIntegrable_const (c := g₀)) lam
  have hrem_int := intervalIntegrable_exp_neg_mul_smul hab.le hψ_cont
    (hg_int.sub (intervalIntegrable_const (c := g₀))) lam
  calc (lam * ∫ x in a..b, Real.exp (-lam * ψ x)) • g₀ +
        lam • ∫ x in a..b, Real.exp (-lam * ψ x) • (g x - g₀)
      = lam • ((∫ x in a..b, Real.exp (-lam * ψ x) • g₀) +
          ∫ x in a..b, Real.exp (-lam * ψ x) • (g x - g₀)) := by
        rw [mul_smul, ← intervalIntegral.integral_smul_const, smul_add]
    _ = lam • ∫ x in a..b,
          (Real.exp (-lam * ψ x) • g₀ + Real.exp (-lam * ψ x) • (g x - g₀)) := by
        rw [intervalIntegral.integral_add hconst_int hrem_int]
    _ = (lam * Real.exp (lam * ϕ a)) • ∫ x in a..b, Real.exp (-lam * ϕ x) • g x := by
        rw [mul_smul, ← intervalIntegral.integral_smul (Real.exp (lam * ϕ a))]
        congr 1
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← smul_add, add_sub_cancel, smul_smul, ← Real.exp_add]
        congr 2; dsimp [ψ]; ring

/-- **Laplace's Method at a Nondegenerate Boundary Minimum (scalar asymptotic equivalence).** When
$g : \mathbb{R} \to \mathbb{R}$ is integrable on $[a, b]$, right-continuous at $a$,
and $g(a) \ne 0$,
$\int_a^b \mathrm{e}^{-\lambda \phi(x)} g(x)\,\mathrm{d}x \sim
\frac{g(a)}{\phi'} \mathrm{e}^{-\lambda \phi(a)} \lambda^{-1}$ as $\lambda \to +\infty$. -/
theorem isEquivalent_laplace_boundary_min {a b ϕ' : ℝ} (hab : a < b) {ϕ g : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_min : ∀ x ∈ Ioc a b, ϕ a < ϕ x)
    (hϕ_deriv : HasDerivWithinAt ϕ ϕ' (Ici a) a) (hϕ' : 0 < ϕ')
    (hg_int : IntervalIntegrable g volume a b) (hg_cont : ContinuousWithinAt g (Ici a) a)
    (hga : g a ≠ 0) :
    (fun lam : ℝ ↦ ∫ x in a..b, Real.exp (-lam * ϕ x) * g x) ~[atTop]
      (fun lam ↦ (g a / ϕ') * Real.exp (-lam * ϕ a) * lam⁻¹) := by
  have hg_lim : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
    hg_cont.tendsto.mono_left (nhdsWithin_mono a Ioi_subset_Ici_self)
  have hlim := tendsto_laplace_boundary_min hab hϕ_cont hϕ_min hϕ_deriv hϕ' hg_int hg_lim
  simp only [smul_eq_mul] at hlim
  have hne : ∀ᶠ lam : ℝ in atTop, (g a / ϕ') * Real.exp (-lam * ϕ a) * lam⁻¹ ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦
      mul_ne_zero (mul_ne_zero (div_ne_zero hga hϕ'.ne') (Real.exp_pos _).ne')
        (inv_ne_zero hlam.ne')
  rw [isEquivalent_iff_tendsto_one hne]
  have hdiv := hlim.div_const ((ϕ')⁻¹ * g a)
  rw [div_self (mul_ne_zero (inv_ne_zero hϕ'.ne') hga)] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [show -lam * ϕ a = -(lam * ϕ a) by ring, Real.exp_neg]
  field_simp [hga, hϕ'.ne', hlam.ne', (Real.exp_pos (lam * ϕ a)).ne']

/-- Concrete non-vacuity check for boundary Laplace's method:
$\int_0^1 \mathrm{e}^{-\lambda x}\,\mathrm{d}x \sim \lambda^{-1}$ as $\lambda \to +\infty$. -/
theorem isEquivalent_intervalIntegral_exp_neg_mul :
    (fun lam : ℝ ↦ ∫ x in (0 : ℝ)..1, Real.exp (-lam * x)) ~[atTop] (fun lam ↦ lam⁻¹) := by
  have h := isEquivalent_laplace_boundary_min zero_lt_one continuousOn_id
    (fun x hx ↦ hx.1) ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt) zero_lt_one
    (g := fun _ ↦ 1) intervalIntegrable_const continuousWithinAt_const one_ne_zero
  exact (h.congr_left (Eventually.of_forall fun lam ↦ by simp)).congr_right
    (Eventually.of_forall fun lam ↦ by simp)

end LaplaceBoundary

/-! ### 4. Laplace's Method at a Nondegenerate Interior Minimum -/

section LaplaceInterior

private lemma sqrt_mul_intervalIntegral_gaussian {x₀ δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    (∀ {lam : ℝ}, 0 < lam →
      Real.sqrt lam * (∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * c * (x - x₀) ^ 2)) ≤
        Real.sqrt (Real.pi / c)) ∧
      Tendsto (fun lam : ℝ ↦
        Real.sqrt lam * ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * c * (x - x₀) ^ 2))
        atTop (𝓝 (Real.sqrt (Real.pi / c))) := by
  have hident : ∀ {lam : ℝ}, 0 < lam →
      Real.sqrt lam * (∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * c * (x - x₀) ^ 2)) =
        ∫ y in (-(Real.sqrt lam * δ))..(Real.sqrt lam * δ), Real.exp (-c * y ^ 2) := by
    intro lam hlam
    have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hfun : ∀ x : ℝ, Real.exp (-lam * c * (x - x₀) ^ 2) =
        Real.exp (-c * (Real.sqrt lam * (x - x₀)) ^ 2) := fun x ↦ by
      congr 1; rw [mul_pow, Real.sq_sqrt hlam.le]; ring
    simp_rw [hfun]
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun u ↦ Real.exp (-c * (Real.sqrt lam * u) ^ 2)) x₀ (a := x₀ - δ) (b := x₀ + δ)
    rw [hsub, show x₀ - δ - x₀ = -δ by ring, show x₀ + δ - x₀ = δ by ring,
      intervalIntegral.integral_comp_mul_left (fun y ↦ Real.exp (-c * y ^ 2)) hs.ne',
      smul_eq_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  refine ⟨fun {lam} hlam ↦ ?_, ?_⟩
  · rw [hident hlam]
    have hsδ : 0 < Real.sqrt lam * δ := mul_pos (Real.sqrt_pos.mpr hlam) hδ
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussian c]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hc)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  · have htop : Tendsto (fun lam : ℝ ↦ Real.sqrt lam * δ) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦
        (Real.sqrt_eq_rpow x).symm).atTop_mul_const hδ
    have hlim := intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq hc)
      (tendsto_neg_atTop_atBot.comp htop) htop
    rw [integral_gaussian c] at hlim
    exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ (hident hlam).symm)

private lemma tendsto_sqrt_mul_intervalIntegral_exp_interior_one {a b x₀ h : ℝ}
    (ha : a < x₀) (hb : x₀ < b) {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc a b))
    (hψ_pos : ∀ x ∈ Icc a b, x ≠ x₀ → 0 < ψ x) (hh : 0 < h)
    (hψ_taylor : (fun x ↦ ψ x - (h / 2) * (x - x₀) ^ 2) =o[𝓝 x₀] (fun x ↦ (x - x₀) ^ 2)) :
    Tendsto (fun lam : ℝ ↦ Real.sqrt lam * ∫ x in a..b, Real.exp (-lam * ψ x))
      atTop (𝓝 (Real.sqrt (2 * Real.pi / h))) := by
  have hab : a < b := ha.trans hb
  have hpi_eq : Real.sqrt (Real.pi / (h / 2)) = Real.sqrt (2 * Real.pi / h) := by
    congr 1; field_simp [hh.ne']
  have hgauss_cont : ContinuousAt (fun q : ℝ ↦ Real.sqrt (Real.pi / q)) (h / 2) :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.div continuousAt_id (half_pos hh).ne')
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases le_or_gt u 0 with hu0 | hu0
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hcont : ContinuousOn (fun x ↦ Real.exp (-lam * ψ x)) (Icc a b) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_cont)
      have hint_pos : 0 < ∫ x in a..b, Real.exp (-lam * ψ x) :=
        intervalIntegral.integral_pos hab hcont (fun _ _ ↦ (Real.exp_pos _).le)
          ⟨a, left_mem_Icc.mpr hab.le, Real.exp_pos _⟩
      exact hu0.trans_lt (mul_pos (Real.sqrt_pos.mpr hlam) hint_pos)
    · obtain ⟨r₀, hr₀, hr₀_bnd⟩ := Metric.continuousAt_iff.mp hgauss_cont
        ((Real.sqrt (2 * Real.pi / h) - u) / 2) (half_pos (sub_pos.mpr hu))
      let r : ℝ := min (h / 4) (r₀ / 2)
      have hr : 0 < r := lt_min (by positivity) (half_pos hr₀)
      have hlt_plus : u < Real.sqrt (Real.pi / (h / 2 + r)) := by
        have hd := hr₀_bnd (x := h / 2 + r) (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
          exact (min_le_right _ _).trans_lt (half_lt_self hr₀))
        rw [Real.dist_eq, hpi_eq] at hd
        linarith [(abs_lt.mp hd).1]
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (hψ_taylor.def hr)
      let δ : ℝ := min (min ((x₀ - a) / 2) ((b - x₀) / 2)) (δ₁ / 2)
      have hδ : 0 < δ := lt_min (lt_min (half_pos (sub_pos.mpr ha)) (half_pos (sub_pos.mpr hb)))
        (half_pos hδ₁)
      have ha_le : a ≤ x₀ - δ := by
        have : δ ≤ (x₀ - a) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
      have hb_le : x₀ + δ ≤ b := by
        have : δ ≤ (b - x₀) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
      have hψ_upper : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ψ x ≤ (h / 2 + r) * (x - x₀) ^ 2 := fun x hx ↦ by
        have hx_ball : x ∈ Metric.ball x₀ δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : δ ≤ δ₁ / 2 := min_le_right _ _; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hn : ‖ψ x - (h / 2) * (x - x₀) ^ 2‖ ≤ r * ‖(x - x₀) ^ 2‖ := hδ₁_sub hx_ball
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_le] at hn
        linarith [hn.2]
      have hg_plus := (sqrt_mul_intervalIntegral_gaussian (x₀ := x₀) hδ (c := h / 2 + r)
        (by linarith)).2
      filter_upwards [eventually_gt_atTop (0 : ℝ), hg_plus.eventually (lt_mem_nhds hlt_plus)]
        with lam hlam hlow
      refine hlow.trans_le ?_
      have hmono : (∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * (h / 2 + r) * (x - x₀) ^ 2)) ≤
          ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x) :=
        intervalIntegral.integral_mono_on (by linarith)
          (Continuous.intervalIntegrable (by fun_prop) (x₀ - δ) (x₀ + δ))
          ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (hψ_cont.mono (Icc_subset_Icc ha_le hb_le)))).intervalIntegrable_of_Icc (by linarith))
          fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hψ_upper x hx])
      calc Real.sqrt lam * ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * (h / 2 + r) * (x - x₀) ^ 2)
          ≤ Real.sqrt lam * ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x) :=
            mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt lam * ∫ x in a..b, Real.exp (-lam * ψ x) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral_exp_subinterval_le ha_le (by linarith) hb_le hψ_cont lam)
              (Real.sqrt_nonneg _)
  · obtain ⟨r₀, hr₀, hr₀_bnd⟩ := Metric.continuousAt_iff.mp hgauss_cont
      ((u - Real.sqrt (2 * Real.pi / h)) / 2) (half_pos (sub_pos.mpr hu))
    let r : ℝ := min (h / 4) (r₀ / 2)
    have hr : 0 < r := lt_min (by positivity) (half_pos hr₀)
    have hc_minus : 0 < h / 2 - r := by have : r ≤ h / 4 := min_le_left _ _; linarith
    have hminus_lt : Real.sqrt (Real.pi / (h / 2 - r)) < u := by
      have hd := hr₀_bnd (x := h / 2 - r) (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
        exact (min_le_right _ _).trans_lt (half_lt_self hr₀))
      rw [Real.dist_eq, hpi_eq] at hd
      linarith [(abs_lt.mp hd).2]
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (hψ_taylor.def hr)
    let δ : ℝ := min (min ((x₀ - a) / 2) ((b - x₀) / 2)) (δ₁ / 2)
    have hδ : 0 < δ := lt_min (lt_min (half_pos (sub_pos.mpr ha)) (half_pos (sub_pos.mpr hb)))
      (half_pos hδ₁)
    have ha_lt : a < x₀ - δ := by
      have : δ ≤ (x₀ - a) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hb_lt : x₀ + δ < b := by
      have : δ ≤ (b - x₀) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hψ_lower : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), (h / 2 - r) * (x - x₀) ^ 2 ≤ ψ x := fun x hx ↦ by
      have hx_ball : x ∈ Metric.ball x₀ δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : δ ≤ δ₁ / 2 := min_le_right _ _; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hn : ‖ψ x - (h / 2) * (x - x₀) ^ 2‖ ≤ r * ‖(x - x₀) ^ 2‖ := hδ₁_sub hx_ball
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_le] at hn
      linarith [hn.1]
    have hleft_lim : Tendsto (fun lam : ℝ ↦ Real.sqrt lam *
        ∫ x in a..(x₀ - δ), Real.exp (-lam * ψ x)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_smul_intervalIntegral_exp_zero ha_lt
        (hψ_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
        (fun x hx ↦ hψ_pos x ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2]))
        (intervalIntegrable_const (c := (1 : ℝ))) (1 / 2 : ℝ)
      exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam _ ↦ by
        simp [Real.sqrt_eq_rpow])
    have hright_lim : Tendsto (fun lam : ℝ ↦ Real.sqrt lam *
        ∫ x in (x₀ + δ)..b, Real.exp (-lam * ψ x)) atTop (𝓝 0) := by
      have h2 := tendsto_rpow_smul_intervalIntegral_exp_zero hb_lt
        (hψ_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
        (fun x hx ↦ hψ_pos x ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1]))
        (intervalIntegrable_const (c := (1 : ℝ))) (1 / 2 : ℝ)
      exact h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam _ ↦ by
        simp [Real.sqrt_eq_rpow])
    let gap : ℝ := (u - Real.sqrt (Real.pi / (h / 2 - r))) / 2
    have hgap : 0 < gap := half_pos (sub_pos.mpr hminus_lt)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hleft_lim.eventually (gt_mem_nhds hgap),
      hright_lim.eventually (gt_mem_nhds hgap)] with lam hlam hleft hright
    have hint_ab : IntervalIntegrable (fun x ↦ Real.exp (-lam * ψ x)) volume a b :=
      (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := -lam)).mul hψ_cont)).intervalIntegrable_of_Icc hab.le
    have hint_1 := intervalIntegrable_mono_Icc le_rfl ha_lt.le (by linarith) hint_ab
    have hint_2 := intervalIntegrable_mono_Icc ha_lt.le (by linarith) hb_lt.le hint_ab
    have hint_3 := intervalIntegrable_mono_Icc (by linarith) hb_lt.le le_rfl hint_ab
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3,
      ← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2, mul_add, mul_add]
    have hmono : (∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x)) ≤
        ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * (h / 2 - r) * (x - x₀) ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) hint_2
        (Continuous.intervalIntegrable (by fun_prop) (x₀ - δ) (x₀ + δ))
        fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hψ_lower x hx])
    have hmid_le : Real.sqrt lam * (∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x)) ≤
        Real.sqrt (Real.pi / (h / 2 - r)) :=
      (mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)).trans
        ((sqrt_mul_intervalIntegral_gaussian (x₀ := x₀) hδ hc_minus).1 hlam)
    dsimp [gap] at hleft hright
    linarith

private lemma peano_quadratic_of_contDiffAt_two {ϕ : ℝ → ℝ} {x₀ : ℝ}
    (hϕ_c2 : ContDiffAt ℝ 2 ϕ x₀) (hϕ_d1 : deriv ϕ x₀ = 0) :
    (fun x ↦ ϕ x - ϕ x₀ - (iteratedDeriv 2 ϕ x₀ / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      (fun x ↦ (x - x₀) ^ 2) := by
  obtain ⟨u, hu_nhds, hu_on⟩ := hϕ_c2.contDiffOn (m := (2 : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let B : Set ℝ := Metric.ball x₀ r
  have hx₀B : x₀ ∈ B := Metric.mem_ball_self hr_pos
  have htaylor := taylor_isLittleO (convex_ball x₀ r) hx₀B (hu_on.mono hr_sub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds hx₀B)] at htaylor
  refine htaylor.congr_left fun x ↦ ?_
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx₀B,
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx₀B,
    iteratedDeriv_one, hϕ_d1]
  simp only [Nat.factorial, smul_eq_mul]
  ring

/-- **Laplace's Method at a Nondegenerate Interior Minimum (vector-valued Peano-Taylor form).**
Let $a < x_0 < b$, let $\phi$ be continuous on $[a, b]$ with strict global minimum at $x_0$ and
second-order Peano expansion
$\phi(x) - \phi(x_0) - \frac{h}{2}(x - x_0)^2 = o((x - x_0)^2)$ ($h > 0$) at $x_0$, and let
$g : \mathbb{R} \to E$ be Bochner integrable on $[a, b]$ into a real Banach space $E$ and
continuous at $x_0$. Then
$\sqrt{\lambda}\,\mathrm{e}^{\lambda \phi(x_0)}
\int_a^b \mathrm{e}^{-\lambda \phi(x)} g(x)\,\mathrm{d}x \to
\sqrt{2\pi / h}\,g(x_0)$ as $\lambda \to +\infty$. -/
theorem tendsto_laplace_interior_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b x₀ h : ℝ} (ha : a < x₀) (hb : x₀ < b) {ϕ : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Icc a b)) (hϕ_min : ∀ x ∈ Icc a b, x ≠ x₀ → ϕ x₀ < ϕ x)
    (hh : 0 < h)
    (hϕ_taylor : (fun x ↦ ϕ x - ϕ x₀ - (h / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      (fun x ↦ (x - x₀) ^ 2))
    {g : ℝ → E} (hg_int : IntervalIntegrable g volume a b) (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun lam : ℝ ↦ (Real.sqrt lam * Real.exp (lam * ϕ x₀)) •
      ∫ x in a..b, Real.exp (-lam * ϕ x) • g x) atTop
      (𝓝 (Real.sqrt (2 * Real.pi / h) • g x₀)) := by
  have hab : a < b := ha.trans hb
  let ψ : ℝ → ℝ := fun x ↦ ϕ x - ϕ x₀
  have hψ_cont : ContinuousOn ψ (Icc a b) := hϕ_cont.sub continuousOn_const
  have hψ_scalar : Tendsto (fun lam : ℝ ↦ Real.sqrt lam * ∫ x in a..b, Real.exp (-lam * ψ x))
      atTop (𝓝 (Real.sqrt (2 * Real.pi / h))) :=
    tendsto_sqrt_mul_intervalIntegral_exp_interior_one ha hb hψ_cont
      (fun x hx hne ↦ sub_pos.mpr (hϕ_min x hx hne)) hh hϕ_taylor
  have hrem_zero : Tendsto (fun lam : ℝ ↦ Real.sqrt lam •
      ∫ x in a..b, Real.exp (-lam * ψ x) • (g x - g x₀)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := Real.sqrt (2 * Real.pi / h)
    have hC_pos : 0 < C + 1 := by dsimp [C]; positivity
    let θ : ℝ := (ε / 3) / (C + 1)
    have hθ : 0 < θ := div_pos (by positivity) hC_pos
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.continuousAt_iff.mp hg_cont θ hθ
    let δ : ℝ := min (min ((x₀ - a) / 2) ((b - x₀) / 2)) (δ₂ / 2)
    have hδ : 0 < δ := lt_min (lt_min (half_pos (sub_pos.mpr ha)) (half_pos (sub_pos.mpr hb)))
      (half_pos hδ₂)
    have ha_lt : a < x₀ - δ := by
      have : δ ≤ (x₀ - a) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hb_lt : x₀ + δ < b := by
      have : δ ≤ (b - x₀) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hg_rem : IntervalIntegrable (fun x ↦ g x - g x₀) volume a b :=
      hg_int.sub intervalIntegrable_const
    have hleft := tendsto_rpow_smul_intervalIntegral_exp_zero ha_lt
      (hψ_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun x hx ↦ sub_pos.mpr (hϕ_min x ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2])))
      (intervalIntegrable_mono_Icc le_rfl ha_lt.le (by linarith) hg_rem) (1 / 2 : ℝ)
    have hright := tendsto_rpow_smul_intervalIntegral_exp_zero hb_lt
      (hψ_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx ↦ sub_pos.mpr (hϕ_min x ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1])))
      (intervalIntegrable_mono_Icc (by linarith) hb_lt.le le_rfl hg_rem) (1 / 2 : ℝ)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hψ_scalar.eventually (gt_mem_nhds (lt_add_one C)),
      Metric.tendsto_nhds.mp hleft (ε / 3) (by positivity),
      Metric.tendsto_nhds.mp hright (ε / 3) (by positivity)] with lam hlam hscal hleft_lt hright_lt
    rw [dist_zero_right]
    have hint_full := intervalIntegrable_exp_neg_mul_smul hab.le hψ_cont hg_rem lam
    have hint_1 := intervalIntegrable_mono_Icc le_rfl ha_lt.le (by linarith) hint_full
    have hint_2 := intervalIntegrable_mono_Icc ha_lt.le (by linarith) hb_lt.le hint_full
    have hint_3 := intervalIntegrable_mono_Icc (by linarith) hb_lt.le le_rfl hint_full
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3,
      ← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2, smul_add, smul_add]
    have hleft_n : ‖Real.sqrt lam • ∫ x in a..(x₀ - δ), Real.exp (-lam * ψ x) • (g x - g x₀)‖ <
        ε / 3 := by simpa [dist_zero_right, Real.sqrt_eq_rpow] using hleft_lt
    have hright_n : ‖Real.sqrt lam • ∫ x in (x₀ + δ)..b, Real.exp (-lam * ψ x) • (g x - g x₀)‖ <
        ε / 3 := by simpa [dist_zero_right, Real.sqrt_eq_rpow] using hright_lt
    have hmid_n : ‖Real.sqrt lam •
        ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x) • (g x - g x₀)‖ < ε / 3 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hbnd := norm_intervalIntegral_exp_smul_le (by linarith)
        (hψ_cont.mono (Icc_subset_Icc ha_lt.le hb_lt.le))
        (intervalIntegrable_mono_Icc ha_lt.le (by linarith) hb_lt.le hg_rem)
        (fun x hx ↦ dist_eq_norm (g x) (g x₀) ▸ (hδ₂_sub (by
          rw [Real.dist_eq, abs_lt]
          have : δ ≤ δ₂ / 2 := min_le_right _ _
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le) lam
      calc Real.sqrt lam * ‖∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x) • (g x - g x₀)‖
          ≤ Real.sqrt lam * (θ * ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x)) :=
            mul_le_mul_of_nonneg_left hbnd (Real.sqrt_nonneg _)
        _ = θ * (Real.sqrt lam * ∫ x in (x₀ - δ)..(x₀ + δ), Real.exp (-lam * ψ x)) := by ring
        _ ≤ θ * (Real.sqrt lam * ∫ x in a..b, Real.exp (-lam * ψ x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (intervalIntegral_exp_subinterval_le ha_lt.le (by linarith) hb_lt.le hψ_cont lam)
              (Real.sqrt_nonneg _)) hθ.le
        _ < θ * (C + 1) := mul_lt_mul_of_pos_left hscal hθ
        _ = ε / 3 := by dsimp [θ]; field_simp [hC_pos.ne']
    exact norm_add₃_le.trans_lt (by linarith)
  have hsum := (hψ_scalar.smul_const (g x₀)).add hrem_zero
  rw [add_zero] at hsum
  refine hsum.congr fun lam ↦ ?_
  have hconst_int := intervalIntegrable_exp_neg_mul_smul hab.le hψ_cont
    (intervalIntegrable_const (c := g x₀)) lam
  have hrem_int := intervalIntegrable_exp_neg_mul_smul hab.le hψ_cont
    (hg_int.sub (intervalIntegrable_const (c := g x₀))) lam
  calc (Real.sqrt lam * ∫ x in a..b, Real.exp (-lam * ψ x)) • g x₀ +
        Real.sqrt lam • ∫ x in a..b, Real.exp (-lam * ψ x) • (g x - g x₀)
      = Real.sqrt lam • ((∫ x in a..b, Real.exp (-lam * ψ x) • g x₀) +
          ∫ x in a..b, Real.exp (-lam * ψ x) • (g x - g x₀)) := by
        rw [mul_smul, ← intervalIntegral.integral_smul_const, smul_add]
    _ = Real.sqrt lam • ∫ x in a..b,
          (Real.exp (-lam * ψ x) • g x₀ + Real.exp (-lam * ψ x) • (g x - g x₀)) := by
        rw [intervalIntegral.integral_add hconst_int hrem_int]
    _ = (Real.sqrt lam * Real.exp (lam * ϕ x₀)) • ∫ x in a..b, Real.exp (-lam * ϕ x) • g x := by
        rw [mul_smul, ← intervalIntegral.integral_smul (Real.exp (lam * ϕ x₀))]
        congr 1
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← smul_add, add_sub_cancel, smul_smul, ← Real.exp_add]
        congr 2; dsimp [ψ]; ring

/-- **Laplace's Method at a Nondegenerate Interior Minimum (scalar asymptotic equivalence under
Peano Taylor hypothesis).** -/
theorem isEquivalent_laplace_interior_min {a b x₀ h : ℝ} (ha : a < x₀) (hb : x₀ < b)
    {ϕ g : ℝ → ℝ} (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hϕ_min : ∀ x ∈ Icc a b, x ≠ x₀ → ϕ x₀ < ϕ x) (hh : 0 < h)
    (hϕ_taylor : (fun x ↦ ϕ x - ϕ x₀ - (h / 2) * (x - x₀) ^ 2) =o[𝓝 x₀]
      (fun x ↦ (x - x₀) ^ 2))
    (hg_int : IntervalIntegrable g volume a b) (hg_cont : ContinuousAt g x₀)
    (hgx₀ : g x₀ ≠ 0) :
    (fun lam : ℝ ↦ ∫ x in a..b, Real.exp (-lam * ϕ x) * g x) ~[atTop]
      (fun lam ↦ g x₀ * Real.sqrt (2 * Real.pi / (lam * h)) * Real.exp (-lam * ϕ x₀)) := by
  have hlim := tendsto_laplace_interior_min ha hb hϕ_cont hϕ_min hh hϕ_taylor hg_int hg_cont
  simp only [smul_eq_mul] at hlim
  have hsqrt_const_pos : 0 < Real.sqrt (2 * Real.pi / h) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two Real.pi_pos) hh)
  have hne : ∀ᶠ lam : ℝ in atTop,
      g x₀ * Real.sqrt (2 * Real.pi / (lam * h)) * Real.exp (-lam * ϕ x₀) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦
      mul_ne_zero
        (mul_ne_zero hgx₀
          (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two Real.pi_pos) (mul_pos hlam hh))).ne')
        (Real.exp_pos _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have hdiv := hlim.div_const (Real.sqrt (2 * Real.pi / h) * g x₀)
  rw [div_self (mul_ne_zero hsqrt_const_pos.ne' hgx₀)] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only [Pi.div_apply]
  have hsqrt_div : Real.sqrt (2 * Real.pi / (lam * h)) =
      Real.sqrt (2 * Real.pi / h) / Real.sqrt lam := by
    rw [show 2 * Real.pi / (lam * h) = (2 * Real.pi / h) / lam by ring,
      Real.sqrt_div (div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hh.le)]
  rw [hsqrt_div, show -lam * ϕ x₀ = -(lam * ϕ x₀) by ring, Real.exp_neg]
  field_simp [hgx₀, hsqrt_const_pos.ne', (Real.sqrt_pos.mpr hlam).ne',
    (Real.exp_pos (lam * ϕ x₀)).ne']

/-- **Laplace's Method at a Nondegenerate Interior Minimum ($C^2$ Banach-space-valued form).** When
$\phi$ is $C^2$ at $x_0 \in (a, b)$ with $\phi'(x_0) = 0$ and $\phi''(x_0) > 0$,
$\sqrt{\lambda}\,\mathrm{e}^{\lambda \phi(x_0)}
\int_a^b \mathrm{e}^{-\lambda \phi(x)} g(x)\,\mathrm{d}x \to
\sqrt{2\pi / \phi''(x_0)}\,g(x_0)$ as $\lambda \to +\infty$. -/
theorem tendsto_laplace_interior_min_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b x₀ : ℝ} (ha : a < x₀) (hb : x₀ < b)
    {ϕ : ℝ → ℝ} (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hϕ_min : ∀ x ∈ Icc a b, x ≠ x₀ → ϕ x₀ < ϕ x) (hϕ_c2 : ContDiffAt ℝ 2 ϕ x₀)
    (hϕ_d1 : deriv ϕ x₀ = 0) (hϕ_d2 : 0 < iteratedDeriv 2 ϕ x₀)
    {g : ℝ → E} (hg_int : IntervalIntegrable g volume a b) (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun lam : ℝ ↦ (Real.sqrt lam * Real.exp (lam * ϕ x₀)) •
      ∫ x in a..b, Real.exp (-lam * ϕ x) • g x) atTop
      (𝓝 (Real.sqrt (2 * Real.pi / iteratedDeriv 2 ϕ x₀) • g x₀)) :=
  tendsto_laplace_interior_min ha hb hϕ_cont hϕ_min hϕ_d2
    (peano_quadratic_of_contDiffAt_two hϕ_c2 hϕ_d1) hg_int hg_cont

/-- **Laplace's Method at a Nondegenerate Interior Minimum ($C^2$ scalar asymptotic equivalence).**
When $\phi$ is $C^2$ at $x_0 \in (a, b)$ with $\phi'(x_0) = 0$, $\phi''(x_0) > 0$, and
$g(x_0) \ne 0$,
$\int_a^b \mathrm{e}^{-\lambda \phi(x)} g(x)\,\mathrm{d}x \sim
g(x_0)\sqrt{\frac{2\pi}{\lambda \phi''(x_0)}}\,\mathrm{e}^{-\lambda \phi(x_0)}$ as
$\lambda \to +\infty$. -/
theorem isEquivalent_laplace_interior_min_of_contDiffAt {a b x₀ : ℝ} (ha : a < x₀)
    (hb : x₀ < b) {ϕ g : ℝ → ℝ} (hϕ_cont : ContinuousOn ϕ (Icc a b))
    (hϕ_min : ∀ x ∈ Icc a b, x ≠ x₀ → ϕ x₀ < ϕ x) (hϕ_c2 : ContDiffAt ℝ 2 ϕ x₀)
    (hϕ_d1 : deriv ϕ x₀ = 0) (hϕ_d2 : 0 < iteratedDeriv 2 ϕ x₀)
    (hg_int : IntervalIntegrable g volume a b) (hg_cont : ContinuousAt g x₀)
    (hgx₀ : g x₀ ≠ 0) :
    (fun lam : ℝ ↦ ∫ x in a..b, Real.exp (-lam * ϕ x) * g x) ~[atTop]
      (fun lam ↦ g x₀ * Real.sqrt (2 * Real.pi / (lam * iteratedDeriv 2 ϕ x₀)) *
        Real.exp (-lam * ϕ x₀)) :=
  isEquivalent_laplace_interior_min ha hb hϕ_cont hϕ_min hϕ_d2
    (peano_quadratic_of_contDiffAt_two hϕ_c2 hϕ_d1) hg_int hg_cont hgx₀

/-- Concrete Gaussian benchmark for interior Laplace's method:
$\int_0^2 \mathrm{e}^{-\lambda (x - 1)^2}\,\mathrm{d}x \sim \sqrt{\pi / \lambda}$ as
$\lambda \to +\infty$. -/
theorem isEquivalent_intervalIntegral_exp_neg_mul_sub_one_sq :
    (fun lam : ℝ ↦ ∫ x in (0 : ℝ)..2, Real.exp (-lam * (x - 1) ^ 2)) ~[atTop]
      (fun lam ↦ Real.sqrt (Real.pi / lam)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x - 1) ^ 2) (Icc 0 2) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hmin : ∀ x ∈ Icc (0 : ℝ) 2, x ≠ 1 → (1 - 1 : ℝ) ^ 2 < (x - 1) ^ 2 := fun x _ hx ↦ by
    simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  have htaylor : (fun x : ℝ ↦ (x - 1) ^ 2 - (1 - 1) ^ 2 - (2 / 2 : ℝ) * (x - 1) ^ 2) =o[𝓝 1]
      (fun x ↦ (x - 1) ^ 2) := by
    convert isLittleO_zero (fun x : ℝ ↦ (x - 1) ^ 2) (𝓝 1) with x
    ring
  have h := isEquivalent_laplace_interior_min (a := 0) (b := 2) (x₀ := 1) (h := 2)
    (ϕ := fun x : ℝ ↦ (x - 1) ^ 2) (g := fun _ ↦ 1) zero_lt_one one_lt_two hcont
    hmin zero_lt_two htaylor intervalIntegrable_const continuousAt_const one_ne_zero
  refine (h.congr_left (Eventually.of_forall fun lam ↦ by simp)).congr_right
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only
  have hexp0 : Real.exp (-lam * (1 - 1 : ℝ) ^ 2) = 1 := by norm_num
  rw [hexp0, mul_one, one_mul]
  congr 1
  field_simp [hlam.ne']

end LaplaceInterior

end Asymptotics
