module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.BillingsleyConvergence
import PaperLib.Probability.CentralLimitTheorem.GaussianChaos.Contraction
import PaperLib.Probability.CentralLimitTheorem.GaussianChaos.HermitePolyCLT
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.StochasticProcess.FractionalBrownian
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Arcones Multivariate Gaussian Chaos Central Limit Theorem

For a centered stationary sequence of $\mathbb{R}^d$-valued Gaussian random vectors
`X : ℕ → Ω → Fin d → ℝ` under a probability measure `P` and a measurable functional
`f : (Fin d → ℝ) → ℝ` with `f ∘ X 0 ∈ L²(P)` orthogonal to the first Wiener chaos
(`∀ i : Fin d, ∫ ω, f (X 0 ω) * X 0 ω i ∂P = 0`), Arcones (1994), generalizing Breuer and Major
(1983), proved that entrywise square-summable Gaussian cross-covariances imply absolute summability
of `cov[f ∘ X (k + 1), f ∘ X 0; P]`, nonnegativity of the long-run variance series, and weak
convergence of the `N⁻¹/²`-normalized centered partial sums to a centered Gaussian law.

This module proves `ProbabilityTheory.arcones_gaussian_vector_clt` directly under standard Lean
axioms by combining isotropic spectral reduction, multivariate Hermite chaos truncation in
`L²(γ_r)`, finite Hermite polynomial central limit theorems via cumulant diagrams and graph
peeling, and the `L²` Billingsley converging-together theorem. It also derives the scalar and
almost-surely even specializations, first-chaos orthogonality of even functionals, the
lag-uncorrelated base case, and sharpness counterexamples for both first-chaos orthogonality and
quadratic summability.

## Main declarations

* `ProbabilityTheory.integral_comp_mul_coord_eq_zero_of_ae_even`: first-chaos orthogonality of an
  almost-surely even `L²` functional of a centered Gaussian vector under standard Lean axioms.
* `ProbabilityTheory.arcones_gaussian_vector_clt`: Arcones (1994) multivariate central limit
  theorem under standard Lean axioms.
* `ProbabilityTheory.arcones_gaussian_scalar_clt`: scalar (`d = 1`) Breuer–Major–Arcones central
  limit theorem.
* `ProbabilityTheory.arcones_gaussian_even_vector_clt`: central limit theorem for almost-surely
  even `L²` functionals.
* `ProbabilityTheory.arcones_gaussian_vector_clt_of_cov_zero`: lag-uncorrelated stationary Gaussian
  vector base case under standard Lean axioms.
* `ProbabilityTheory.exists_gaussian_seq_sq_summable_not_clt_without_orth`: fractional Gaussian
  noise (`H = 5 / 8`) sharpness counterexample without first-chaos orthogonality.
* `ProbabilityTheory.not_arcones_clt_const_gaussian_hermiteTwo`: second-Hermite sharpness
  counterexample without quadratic covariance summability.

## References

* Tim Gutjahr, Sina Hale, Karsten Keller, Philipp Blum, Steffen Winter, *Quantification of
  fracture roughness by change probabilities and Hurst exponents*, arXiv:2111.08661 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private Gaussian Vector Helpers -/

private lemma strongDual_apply_pi_eq_sum {d : ℕ} (L : StrongDual ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    L x = ∑ i : Fin d, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma integral_strongDual_comp_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : Ω → Fin d → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i : Fin d, ∫ ω, Z ω i ∂P = 0) (L : StrongDual ℝ (Fin d → ℝ)) :
    ∫ ω, L (Z ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hexp : (fun ω ↦ L (Z ω)) = fun ω ↦ ∑ i : Fin d, L (Pi.single i 1) * Z ω i :=
    funext fun ω ↦ strongDual_apply_pi_eq_sum L (Z ω)
  rw [hexp, integral_finsetSum _ fun i _ ↦ ((hZ.eval i).integrable).const_mul _]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean i, mul_zero]

private lemma identDistrib_neg_of_hasGaussianLaw_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {Z : Ω → Fin d → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i : Fin d, ∫ ω, Z ω i ∂P = 0) : IdentDistrib (fun ω ↦ -Z ω) Z P P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ_neg : HasGaussianLaw (fun ω ↦ -Z ω) P := hZ.fun_neg
  refine ⟨hZ_neg.aemeasurable, hZ.aemeasurable, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  have hmean_neg : ∀ i : Fin d, ∫ ω, (-Z ω) i ∂P = 0 := fun i ↦ by
    change ∫ ω, -(Z ω i) ∂P = 0; rw [integral_neg, hmean i, neg_zero]
  have hfun : (fun ω ↦ L (-Z ω)) = -(fun ω ↦ L (Z ω)) := funext fun ω ↦ L.map_neg (Z ω)
  rw [hZ_neg.charFunDual_map_eq_fun L, hZ.charFunDual_map_eq_fun L,
    integral_strongDual_comp_eq_zero hZ_neg hmean_neg L,
    integral_strongDual_comp_eq_zero hZ hmean L, hfun, variance_neg]

private lemma hasGaussianLaw_vec_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin d) ω ↦ X p.1 ω p.2) P) (n : ℕ) :
    HasGaussianLaw (X n) P := by
  classical
  let I : Finset (ℕ × Fin d) := ({n} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin d))
  let L : (I → ℝ) →L[ℝ] (Fin d → ℝ) :=
    { toFun u i := u ⟨(n, i), by simp [I]⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact (hgp.hasGaussianLaw I).map_fun L

private lemma variance_strongDual_eq_sum_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : Ω → Fin d → ℝ} (hZ : HasGaussianLaw Z P) (L : StrongDual ℝ (Fin d → ℝ)) :
    Var[fun ω ↦ L (Z ω); P] = ∑ i : Fin d, ∑ j : Fin d,
      L (Pi.single i 1) * L (Pi.single j 1) * cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rw [← covariance_self (X := fun ω ↦ L (Z ω))
    (L.continuous.measurable.comp_aemeasurable hZ.aemeasurable)]
  have hexp : (fun ω ↦ L (Z ω)) = ∑ i : Fin d, fun ω ↦ L (Pi.single i 1) * Z ω i := by
    ext ω; rw [Finset.sum_apply, strongDual_apply_pi_eq_sum]
  have hmem : ∀ i : Fin d, MemLp (fun ω ↦ L (Pi.single i 1) * Z ω i) 2 P :=
    fun i ↦ ((hZ.eval i).memLp_two).const_mul _
  rw [hexp, covariance_sum_sum hmem hmem]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

private lemma identDistrib_vec_of_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin d) ω ↦ X p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin d), ∫ ω, X n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin d), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; P] =
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P]) (n : ℕ) : IdentDistrib (X n) (X 0) P P := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hXn := hasGaussianLaw_vec_of_isGaussianProcess hgp n
  have hX0 := hasGaussianLaw_vec_of_isGaussianProcess hgp 0
  refine ⟨hXn.aemeasurable, hX0.aemeasurable, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  rw [hXn.charFunDual_map_eq_fun L, hX0.charFunDual_map_eq_fun L,
    integral_strongDual_comp_eq_zero hXn (hmean n) L,
    integral_strongDual_comp_eq_zero hX0 (hmean 0) L,
    variance_strongDual_eq_sum_cov hXn L, variance_strongDual_eq_sum_cov hX0 L]
  have hsum_eq :
      (∑ i : Fin d, ∑ j : Fin d,
        L (Pi.single i 1) * L (Pi.single j 1) * cov[fun ω ↦ X n ω i, fun ω ↦ X n ω j; P]) =
      ∑ i : Fin d, ∑ j : Fin d,
        L (Pi.single i 1) * L (Pi.single j 1) * cov[fun ω ↦ X 0 ω i, fun ω ↦ X 0 ω j; P] :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have h0 := hstat 0 n i j; rw [Nat.add_zero] at h0; rw [h0]
  rw [hsum_eq]

/-! ### First-Chaos Orthogonality of Even Functionals -/

/-- **First-chaos orthogonality of almost-surely even functionals**: if `Z : Ω → Fin d → ℝ` is a
centered Gaussian vector under `P`, `f : (Fin d → ℝ) → ℝ` is measurable with `f ∘ Z ∈ L²(P)`, and
`f (-Z ω) = f (Z ω)` holds `P`-almost surely, then `∫ ω, f (Z ω) * Z ω i ∂P = 0` for all `i`. -/
theorem integral_comp_mul_coord_eq_zero_of_ae_even
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {Z : Ω → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∀ i : Fin d, ∫ ω, Z ω i ∂P = 0)
    (hf_meas : Measurable f) (hf_mem : MemLp (fun ω ↦ f (Z ω)) 2 P)
    (heven : ∀ᵐ ω ∂P, f (-Z ω) = f (Z ω)) (i : Fin d) : ∫ ω, f (Z ω) * Z ω i ∂P = 0 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hid_prod : IdentDistrib (fun ω ↦ f (-Z ω) * (-Z ω) i) (fun ω ↦ f (Z ω) * Z ω i) P P :=
    (identDistrib_neg_of_hasGaussianLaw_mean_zero hZ hmean).comp
      (hf_meas.mul (measurable_pi_apply i))
  have hint : Integrable (fun ω ↦ f (Z ω) * Z ω i) P :=
    hf_mem.integrable_mul (hZ.eval i).memLp_two
  have heq_int : ∫ ω, f (-Z ω) * (-Z ω) i ∂P = ∫ ω, f (Z ω) * Z ω i ∂P := hid_prod.integral_eq
  have hsum_zero : (∫ ω, f (Z ω) * Z ω i ∂P) + (∫ ω, f (-Z ω) * (-Z ω) i ∂P) = 0 := by
    rw [← integral_add hint (hid_prod.integrable_iff.mpr hint)]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero Ω ℝ)
    filter_upwards [heven] with ω hω
    change f (Z ω) * Z ω i + f (-Z ω) * (-Z ω i) = 0; rw [hω]; ring
  linarith

/-! ### Arcones Multivariate Gaussian Chaos CLT and Corollaries -/

private lemma tendstoInDistribution_gaussianReal_of_tendsto_var
    {v : ℕ → ℝ≥0} {v₀ : ℝ≥0} (hv : Tendsto v atTop (𝓝 v₀)) :
    MeasureTheory.TendstoInDistribution (fun _ : ℕ ↦ (id : ℝ → ℝ)) atTop (id : ℝ → ℝ)
      (fun M ↦ gaussianReal 0 (v M)) (gaussianReal 0 v₀) := by
  refine ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, ?_⟩
  simp only [Measure.map_id]
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun
    (μ := fun M ↦ (gaussianReal 0 (v M)).toProbabilityMeasure)
    (μ₀ := (gaussianReal 0 v₀).toProbabilityMeasure)]
  intro t
  simp only [Measure.coe_toProbabilityMeasure, charFun_gaussianReal,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hcont : Continuous (fun x : ℝ≥0 ↦ Complex.exp (-((x : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    fun_prop
  simpa only [Function.comp_def] using hcont.continuousAt.tendsto.comp hv

private lemma tendstoInDistribution_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {Z : ℝ → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : ∀ N : ℕ, AEMeasurable (X N) P) (hae : ∀ N : ℕ, X N =ᵐ[P] Y N)
    (hY : MeasureTheory.TendstoInDistribution Y atTop Z (fun _ ↦ P) μ) :
    MeasureTheory.TendstoInDistribution X atTop Z (fun _ ↦ P) μ := by
  refine ⟨hX, hY.aemeasurable_limit, ?_⟩
  have heq : (fun N ↦ (P.map (X N)).toProbabilityMeasure) =
      fun N ↦ (P.map (Y N)).toProbabilityMeasure := by
    funext N
    exact (Measure.toProbabilityMeasure_inj _ _).mpr (Measure.map_congr (hae N))
  rw [heq]
  exact hY.tendsto

private lemma norm_toLp_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    ‖hh.toLp h‖ = Real.sqrt (∫ x, (h x) ^ 2 ∂μ) := by
  have hsq : ‖hh.toLp h‖ ^ 2 = ∫ x, (h x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Arcones Central Limit Theorem for Stationary Gaussian Vector Sequences** (M. A. Arcones,
"Limit theorems for nonlinear functionals of a stationary Gaussian sequence of vectors",
*The Annals of Probability* 22(4) (1994), 2242–2274, Theorem 4; generalizing P. Breuer and
P. Major, *Journal of Multivariate Analysis* 13(3) (1983), 425–441, Theorem 1): let
`X : ℕ → Ω → Fin d → ℝ` be a centered stationary Gaussian sequence of vectors on `(Ω, P)` with
entrywise square-summable cross-covariances, and let `f : (Fin d → ℝ) → ℝ` be measurable with
`f ∘ X 0 ∈ L²(P)` and orthogonal to every first-chaos coordinate `X 0 · i`. Then the lag
covariances of `f ∘ X n` are absolutely summable, the long-run variance series `σ²` is nonnegative,
and the `N⁻¹/²`-normalized centered partial sums converge in distribution to
`gaussianReal 0 σ².toNNReal`. -/
theorem arcones_gaussian_vector_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : ℕ → Ω → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin d) ω ↦ X p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin d), ∫ ω, X n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin d),
      cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; P] =
        cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P])
    (hf_meas : Measurable f)
    (hf_mem : MemLp (fun ω ↦ f (X 0 ω)) 2 P)
    (horth : ∀ i : Fin d, ∫ ω, f (X 0 ω) * X 0 ω i ∂P = 0)
    (hsum : ∀ i j : Fin d,
      Summable (fun k : ℕ ↦ (cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P]) ^ 2)) :
    Summable (fun k : ℕ ↦
      |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]|) ∧
    0 ≤ Var[fun ω ↦ f (X 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P] ∧
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        ((N : ℝ))⁻¹.sqrt *
          ∑ n ∈ Finset.range N, (f (X n ω) - ∫ ω', f (X 0 ω') ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0
        ((Var[fun ω ↦ f (X 0 ω); P] +
          2 * ∑' k : ℕ,
            cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]).toNNReal)) := by
  classical
  -- Step 1: Reduce `(X, f)` to an isotropic sequence `(Y, g)` with `Y 0 ~ γ_r`.
  obtain ⟨r, Y, g, hY_gp, hY_mean, hY_stat, hY0_law, hg_meas, hg_mem, hg_orth, hY_sum, hg_ae⟩ :=
    PaperLib.ProbabilityTheory.exists_isotropic_reduction
      hgp hmean hstat hf_meas hf_mem horth hsum
  set γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  let μg : ℝ := ∫ ω, g (Y 0 ω) ∂P
  let g₀ : (Fin r → ℝ) → ℝ := fun x ↦ g x - μg
  have hg_ae' : ∀ n : ℕ, (fun ω ↦ g (Y n ω)) =ᵐ[P] fun ω ↦ f (X n ω) := hg_ae
  have hY_law : ∀ n : ℕ, P.map (Y n) = γr := fun n ↦
    ((identDistrib_vec_of_stationary hY_gp hY_mean hY_stat n).map_eq).trans hY0_law
  have hY_aemeas : ∀ n : ℕ, AEMeasurable (Y n) P := fun n ↦
    (hasGaussianLaw_vec_of_isGaussianProcess hY_gp n).aemeasurable
  have hμ_eq : ∫ ω, f (X 0 ω) ∂P = μg := integral_congr_ae (hg_ae' 0).symm
  have hg₀_meas : Measurable g₀ := hg_meas.sub measurable_const
  have hg_mem_γr : MemLp g 2 γr := by
    rw [← hY0_law]
    exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable (hY_aemeas 0)).mpr hg_mem
  have hg₀_mem_γr : MemLp g₀ 2 γr := hg_mem_γr.sub (memLp_const μg)
  have hg₀_mean_γr : ∫ x, g₀ x ∂γr = 0 := by
    rw [← hY0_law, integral_map (hY_aemeas 0) hg₀_meas.aestronglyMeasurable]
    change ∫ ω, (g (Y 0 ω) - μg) ∂P = 0
    rw [integral_sub (hg_mem.integrable one_le_two) (integrable_const μg), integral_const]
    simp [μg]
  have hg₀_orth_γr : ∀ a : Fin r, ∫ x, g₀ x * x a ∂γr = 0 := fun a ↦ by
    rw [← hY0_law, integral_map (f := fun x : Fin r → ℝ ↦ g₀ x * x a) (hY_aemeas 0)
      (hg₀_meas.mul (measurable_pi_apply a)).aestronglyMeasurable]
    have hsplit : (fun ω ↦ g₀ (Y 0 ω) * Y 0 ω a) =
        fun ω ↦ g (Y 0 ω) * Y 0 ω a - μg * Y 0 ω a := by
      ext ω; dsimp only [g₀]; ring
    have ha_g := (hasGaussianLaw_vec_of_isGaussianProcess hY_gp 0).eval a
    have hmul_int : Integrable (fun ω ↦ g (Y 0 ω) * Y 0 ω a) P :=
      hg_mem.integrable_mul ha_g.memLp_two
    rw [hsplit, integral_sub hmul_int (ha_g.integrable.const_mul μg),
      integral_const_mul, hg_orth a, hY_mean 0 a]
    ring
  have hgY_mem : ∀ n : ℕ, MemLp (fun ω ↦ g (Y n ω)) 2 P := fun n ↦
    (memLp_map_measure_iff hg_meas.aestronglyMeasurable (hY_aemeas n)).mp
      (hY_law n ▸ hg_mem_γr)
  have hg₀Y_mem : ∀ n : ℕ, MemLp (fun ω ↦ g₀ (Y n ω)) 2 P := fun n ↦
    (memLp_map_measure_iff hg₀_meas.aestronglyMeasurable (hY_aemeas n)).mp
      (hY_law n ▸ hg₀_mem_γr)
  have hfX_mem : ∀ n : ℕ, MemLp (fun ω ↦ f (X n ω)) 2 P := fun n ↦
    (hgY_mem n).ae_eq (hg_ae' n)
  have hgY_mean : ∀ n : ℕ, ∫ ω, g (Y n ω) ∂P = μg := fun n ↦ by
    rw [← integral_map (hY_aemeas n) hg_meas.aestronglyMeasurable, hY_law n, ← hY0_law,
      integral_map (hY_aemeas 0) hg_meas.aestronglyMeasurable]
  have hg₀Y_mean : ∀ n : ℕ, ∫ ω, g₀ (Y n ω) ∂P = 0 := fun n ↦ by
    rw [← integral_map (hY_aemeas n) hg₀_meas.aestronglyMeasurable, hY_law n, hg₀_mean_γr]
  have hfX_mean : ∀ n : ℕ, ∫ ω, f (X n ω) ∂P = μg := fun n ↦
    (integral_congr_ae (hg_ae' n).symm).trans (hgY_mean n)
  -- Identify covariances and variances of `g₀ ∘ Y` with those of `f ∘ X`.
  have hcov_pair : ∀ m n : ℕ,
      cov[fun ω ↦ g₀ (Y m ω), fun ω ↦ g₀ (Y n ω); P] =
        cov[fun ω ↦ f (X m ω), fun ω ↦ f (X n ω); P] := fun m n ↦ by
    rw [covariance_eq_sub (hg₀Y_mem m) (hg₀Y_mem n), covariance_eq_sub (hfX_mem m) (hfX_mem n),
      hg₀Y_mean m, hg₀Y_mean n, hfX_mean m, hfX_mean n, mul_zero, sub_zero]
    simp only [Pi.mul_apply]
    have hmul_eq : ∫ ω, g₀ (Y m ω) * g₀ (Y n ω) ∂P =
        (∫ ω, g (Y m ω) * g (Y n ω) ∂P) - μg * μg := by
      have hexp : (fun ω ↦ g₀ (Y m ω) * g₀ (Y n ω)) =
          fun ω ↦ ((g (Y m ω) * g (Y n ω) - μg * g (Y n ω)) -
            μg * g (Y m ω)) + μg * μg := by
        ext ω; dsimp only [g₀]; ring
      have h1 : Integrable (fun ω ↦ g (Y m ω) * g (Y n ω)) P :=
        (hgY_mem m).integrable_mul (hgY_mem n)
      have h2 : Integrable (fun ω ↦ μg * g (Y n ω)) P :=
        ((hgY_mem n).integrable one_le_two).const_mul μg
      have h3 : Integrable (fun ω ↦ μg * g (Y m ω)) P :=
        ((hgY_mem m).integrable one_le_two).const_mul μg
      have h12 : Integrable (fun ω ↦ g (Y m ω) * g (Y n ω) - μg * g (Y n ω)) P := h1.sub h2
      have h123 : Integrable (fun ω ↦
          (g (Y m ω) * g (Y n ω) - μg * g (Y n ω)) - μg * g (Y m ω)) P := h12.sub h3
      rw [hexp, integral_add h123 (integrable_const _), integral_sub h12 h3,
        integral_sub h1 h2, integral_const_mul, integral_const_mul,
        hgY_mean n, hgY_mean m, integral_const]
      simp [smul_eq_mul]
    rw [hmul_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg_ae' m, hg_ae' n] with ω hm hn
    rw [hm, hn]
  have hcov_eq : ∀ k : ℕ,
      cov[fun ω ↦ g₀ (Y (k + 1) ω), fun ω ↦ g₀ (Y 0 ω); P] =
        cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P] :=
    fun k ↦ hcov_pair (k + 1) 0
  have hvar_eq : Var[fun ω ↦ g₀ (Y 0 ω); P] = Var[fun ω ↦ f (X 0 ω); P] := by
    rw [← covariance_self (X := fun ω ↦ g₀ (Y 0 ω))
          (hg₀_meas.comp_aemeasurable (hY_aemeas 0)),
      ← covariance_self (X := fun ω ↦ f (X 0 ω))
          (hf_meas.comp_aemeasurable
            (hasGaussianLaw_vec_of_isGaussianProcess hgp 0).aemeasurable),
      hcov_pair 0 0]
  -- Step 2: Apply Cesàro variance convergence and uniform `L²` contraction to `g₀`.
  have hces_g₀ := PaperLib.ProbabilityTheory.summable_abs_cov_and_tendsto_variance_normalized_sum
    hY_gp hY_mean hY_stat hY0_law hY_sum hg₀_meas hg₀_mem_γr hg₀_mean_γr hg₀_orth_γr
  dsimp only at hces_g₀
  rcases hces_g₀ with ⟨habs_g₀, _, htend_var_g₀, hσ2_g₀_nonneg⟩
  have habs_f : Summable (fun k : ℕ ↦
      |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]|) := by
    simpa only [hcov_eq] using habs_g₀
  have hσ2_eq :
      Var[fun ω ↦ g₀ (Y 0 ω); P] +
        2 * ∑' k : ℕ, cov[fun ω ↦ g₀ (Y (k + 1) ω), fun ω ↦ g₀ (Y 0 ω); P] =
      Var[fun ω ↦ f (X 0 ω); P] +
        2 * ∑' k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P] := by
    simp only [hvar_eq, hcov_eq]
  refine ⟨habs_f, hσ2_eq ▸ hσ2_g₀_nonneg, ?_⟩
  -- Step 3: Expand `g₀` in the multivariate Gaussian Hermite basis of `L²(γ_r)`.
  let b := TauCeti.gaussianHermitePiBasis ℝ (Fin r)
  let u : Lp ℝ 2 γr := hg₀_mem_γr.toLp g₀
  let c : (Fin r → ℕ) → ℝ := fun α ↦ b.repr u α
  let Ψ : (Fin r → ℕ) → (Fin r → ℝ) → ℝ := fun α x ↦
    ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
      Real.sqrt ((α i).factorial : ℝ)
  have hΨ_ae : ∀ α : Fin r → ℕ, (⇑(b α) : (Fin r → ℝ) → ℝ) =ᵐ[γr] Ψ α := fun α ↦ by
    simpa [b, Ψ] using TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin r) α
  have hΨ_zero : Ψ 0 = fun _ ↦ (1 : ℝ) := by
    ext x
    simp [Ψ]
  have hΨ_single : ∀ a : Fin r, Ψ (Pi.single a 1) = fun x ↦ x a := fun a ↦ by
    ext x
    dsimp only [Ψ]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hrest : ∏ i ∈ Finset.univ.erase a,
        Polynomial.aeval (x i) (Polynomial.hermite ((Pi.single a (1 : ℕ) : Fin r → ℕ) i)) /
          Real.sqrt ((((Pi.single a (1 : ℕ) : Fin r → ℕ) i).factorial) : ℝ) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
        simp
    rw [hrest, mul_one, Pi.single_eq_same]
    simp
  -- Vanishing of Hermite coefficients of total degree `< 2`.
  have hc_lt_two : ∀ α : Fin r → ℕ, ∑ i : Fin r, α i < 2 → c α = 0 := fun α hα ↦ by
    have hrepr : c α = ∫ x : Fin r → ℝ, Ψ α x * g₀ x ∂γr := by
      have h1 := TauCeti.gaussianHermitePiBasis_repr_apply (𝕜 := ℝ) u α
      dsimp only [c, b]
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hg₀_mem_γr.coeFn_toLp] with x hx
      rw [hx]
      simp [Ψ]
    rw [hrepr]
    have hcases : ∑ i : Fin r, α i = 0 ∨ ∑ i : Fin r, α i = 1 := by omega
    rcases hcases with h0 | h1
    · have hα0 : α = 0 := by
        ext i
        exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      rw [hα0, hΨ_zero]
      simpa using hg₀_mean_γr
    · have hex : ∃ j : Fin r, α j ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin r, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨j, hj⟩ := hex
      have hα_eq : α = Pi.single j 1 := by
        have hsum_er : α j + ∑ i ∈ Finset.univ.erase j, α i = 1 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), h1]
        have hj1 : α j = 1 := by omega
        have hrest0 : ∑ i ∈ Finset.univ.erase j, α i = 0 := by omega
        ext i
        by_cases hij : i = j
        · subst hij; rw [Pi.single_eq_same, hj1]
        · rw [Pi.single_eq_of_ne hij]
          exact (Finset.sum_eq_zero_iff.mp hrest0) i
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      rw [hα_eq, hΨ_single j]
      simpa [mul_comm] using hg₀_orth_γr j
  -- Cubic finite truncations `F M` of rank `≥ 2`.
  let G : ℕ → Finset (Fin r → ℕ) :=
    fun M ↦ Fintype.piFinset fun _ : Fin r ↦ Finset.range (M + 1)
  let F : ℕ → Finset (Fin r → ℕ) :=
    fun M ↦ (G M).filter fun α ↦ 2 ≤ ∑ i : Fin r, α i
  have hF_ge2 : ∀ (M : ℕ) (α : Fin r → ℕ), α ∈ F M → 2 ≤ ∑ i : Fin r, α i :=
    fun M α hα ↦ (Finset.mem_filter.mp hα).2
  have hG_tendsto : Tendsto G atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup fun α ↦ Finset.univ.sup α, ?_⟩
    intro M hM α hα
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
    exact Nat.lt_succ_of_le <|
      (Finset.le_sup (f := α) (Finset.mem_univ i)).trans
        ((Finset.le_sup (f := fun β : Fin r → ℕ ↦ Finset.univ.sup β) hα).trans hM)
  have hsum_F_eq_G : ∀ M : ℕ,
      ∑ α ∈ F M, c α • b α = ∑ α ∈ G M, c α • b α := fun M ↦ by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun α hαG hαF ↦ ?_
    have hlt : ∑ i : Fin r, α i < 2 := by
      have hnot : ¬ (2 ≤ ∑ i : Fin r, α i) := fun h2 ↦
        hαF (Finset.mem_filter.mpr ⟨hαG, h2⟩)
      omega
    rw [hc_lt_two α hlt, zero_smul]
  have htend_Lp : Tendsto (fun M : ℕ ↦ ∑ α ∈ F M, c α • b α) atTop (𝓝 u) := by
    have h1 : Tendsto (fun M : ℕ ↦ ∑ α ∈ G M, c α • b α) atTop (𝓝 u) :=
      (b.hasSum_repr u).comp hG_tendsto
    exact h1.congr fun M ↦ (hsum_F_eq_G M).symm
  -- Pointwise finite Hermite polynomial approximations `gM M`.
  let gM : ℕ → (Fin r → ℝ) → ℝ := fun M x ↦ ∑ α ∈ F M, c α * Ψ α x
  have hΨ_meas : ∀ α : Fin r → ℕ, Measurable (Ψ α) := fun α ↦
    Finset.measurable_prod Finset.univ fun i _ ↦
      ((Polynomial.continuous_aeval (Polynomial.hermite (α i)) :
        Continuous (fun t : ℝ ↦
          Polynomial.aeval t (Polynomial.hermite (α i)))).measurable.comp
          (measurable_pi_apply i)).div_const _
  have hgM_meas : ∀ M : ℕ, Measurable (gM M) := fun M ↦
    Finset.measurable_sum (F M) fun α _ ↦ measurable_const.mul (hΨ_meas α)
  have hsum_ae : ∀ s : Finset (Fin r → ℕ),
      (⇑(∑ α ∈ s, c α • b α : Lp ℝ 2 γr) : (Fin r → ℝ) → ℝ) =ᵐ[γr]
        fun x ↦ ∑ α ∈ s, c α * Ψ α x := fun s ↦ by
    refine Finset.induction_on s ?_ ?_
    · filter_upwards [Lp.coeFn_zero ℝ 2 γr] with x hx
      rw [Finset.sum_empty, Finset.sum_empty, hx]
      rfl
    · intro α s hαs ih
      rw [Finset.sum_insert hαs]
      filter_upwards [Lp.coeFn_add (c α • b α) (∑ β ∈ s, c β • b β),
        Lp.coeFn_smul (c α) (b α), hΨ_ae α, ih] with x hadd hsmul hα_eq hs_eq
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hα_eq, hs_eq,
        Finset.sum_insert hαs]
  have hgM_ae : ∀ M : ℕ,
      (⇑(∑ α ∈ F M, c α • b α : Lp ℝ 2 γr) : (Fin r → ℝ) → ℝ) =ᵐ[γr]
        gM M := fun M ↦ hsum_ae (F M)
  have hgM_mem_γr : ∀ M : ℕ, MemLp (gM M) 2 γr := fun M ↦
    (Lp.memLp (∑ α ∈ F M, c α • b α : Lp ℝ 2 γr)).ae_eq (hgM_ae M)
  have hgM_mean_γr : ∀ M : ℕ, ∫ x, gM M x ∂γr = 0 := fun M ↦ by
    have hinner0 : inner ℝ (b 0) (∑ α ∈ F M, c α • b α) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [inner_smul_right]
      have hne : (0 : Fin r → ℕ) ≠ α := fun h ↦ by
        have h2 := hF_ge2 M α hα
        rw [← h] at h2
        simp at h2
      rw [b.orthonormal.2 hne, mul_zero]
    rw [← hinner0, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΨ_ae 0, hgM_ae M] with x h0 hM
    rw [h0, hΨ_zero, hM, RCLike.inner_apply, conj_trivial, mul_one]
  have hgM_orth_γr : ∀ (M : ℕ) (a : Fin r), ∫ x, gM M x * x a ∂γr = 0 := fun M a ↦ by
    have hinnera : inner ℝ (b (Pi.single a 1)) (∑ α ∈ F M, c α • b α) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [inner_smul_right]
      have hne : (Pi.single a 1 : Fin r → ℕ) ≠ α := fun h ↦ by
        have h2 := hF_ge2 M α hα
        rw [← h] at h2
        simp at h2
      rw [b.orthonormal.2 hne, mul_zero]
    rw [← hinnera, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΨ_ae (Pi.single a 1), hgM_ae M] with x ha hM
    rw [ha, hΨ_single a, hM, RCLike.inner_apply, conj_trivial]
  -- `L²(γ_r)` truncation error vanishes as `M → ∞`.
  have hL2_err : ∀ M : ℕ,
      ∫ x, (gM M x - g₀ x) ^ 2 ∂γr =
        ‖(∑ α ∈ F M, c α • b α) - u‖ ^ 2 := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (∑ α ∈ F M, c α • b α) u, hgM_ae M,
      hg₀_mem_γr.coeFn_toLp] with x hsub hM hg0
    rw [hsub, Pi.sub_apply, hM, hg0, RCLike.inner_apply, conj_trivial, sq]
  have htend_L2_err :
      Tendsto (fun M : ℕ ↦ ∫ x, (gM M x - g₀ x) ^ 2 ∂γr) atTop (𝓝 0) := by
    simp_rw [hL2_err]
    have hsub : Tendsto (fun M : ℕ ↦ (∑ α ∈ F M, c α • b α) - u)
        atTop (𝓝 (u - u)) := htend_Lp.sub tendsto_const_nhds
    have hnorm : Tendsto (fun M : ℕ ↦ ‖(∑ α ∈ F M, c α • b α) - u‖ ^ 2) atTop
        (𝓝 (‖u - u‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto).comp hsub
    simpa [sub_self] using hnorm
  -- Step 4: Uniform-in-`N` `L²` error bound and variance convergence `σ²(gM M) → σ²(g₀)`.
  let C_Y : ℝ := 1 + 2 * ∑' k : ℕ, ∑ i : Fin r, ∑ j : Fin r,
    (cov[fun ω ↦ Y (k + 1) ω i, fun ω ↦ Y 0 ω j; P]) ^ 2
  have hdiff_bound : ∀ (M N : ℕ), 1 ≤ N →
      ∫ ω, (((N : ℝ))⁻¹.sqrt *
          ∑ n ∈ Finset.range N, (gM M (Y n ω) - g₀ (Y n ω))) ^ 2 ∂P ≤
        C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr := fun M N hN ↦ by
    have hdiff_meas : Measurable (fun x ↦ gM M x - g₀ x) := (hgM_meas M).sub hg₀_meas
    have hdiff_mem : MemLp (fun x ↦ gM M x - g₀ x) 2 γr := (hgM_mem_γr M).sub hg₀_mem_γr
    have hdiff_mean : ∫ x, (gM M x - g₀ x) ∂γr = 0 := by
      rw [integral_sub ((hgM_mem_γr M).integrable one_le_two)
          (hg₀_mem_γr.integrable one_le_two),
        hgM_mean_γr M, hg₀_mean_γr, sub_zero]
    have hdiff_orth : ∀ a : Fin r, ∫ x, (gM M x - g₀ x) * x a ∂γr = 0 := fun a ↦ by
      have hcoord_mem : MemLp (fun x : Fin r → ℝ ↦ x a) 2 γr := by
        rw [← hY0_law]
        exact (memLp_map_measure_iff (measurable_pi_apply a).aestronglyMeasurable
          (hY_aemeas 0)).mpr ((hasGaussianLaw_vec_of_isGaussianProcess hY_gp 0).eval a).memLp_two
      have hsplit : (fun x : Fin r → ℝ ↦ (gM M x - g₀ x) * x a) =
          fun x ↦ gM M x * x a - g₀ x * x a := by ext x; ring
      have hm_int : Integrable (fun x : Fin r → ℝ ↦ gM M x * x a) γr :=
        (hgM_mem_γr M).integrable_mul hcoord_mem
      have h0_int : Integrable (fun x : Fin r → ℝ ↦ g₀ x * x a) γr :=
        hg₀_mem_γr.integrable_mul hcoord_mem
      rw [hsplit, integral_sub hm_int h0_int, hgM_orth_γr M a, hg₀_orth_γr a, sub_zero]
    exact (PaperLib.ProbabilityTheory.summable_abs_cov_and_tendsto_variance_normalized_sum
      hY_gp hY_mean hY_stat hY0_law hY_sum
      hdiff_meas hdiff_mem hdiff_mean hdiff_orth).2.1 N hN
  let σ2 : ((Fin r → ℝ) → ℝ) → ℝ := fun h ↦
    Var[fun ω ↦ h (Y 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ h (Y (k + 1) ω), fun ω ↦ h (Y 0 ω); P]
  have hces_gM : ∀ M : ℕ,
      Tendsto (fun N : ℕ ↦
          ∫ ω, (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, gM M (Y n ω)) ^ 2 ∂P)
        atTop (𝓝 (σ2 (gM M))) ∧
      0 ≤ σ2 (gM M) := fun M ↦ by
    have h := PaperLib.ProbabilityTheory.summable_abs_cov_and_tendsto_variance_normalized_sum
      hY_gp hY_mean hY_stat hY0_law hY_sum
      (hgM_meas M) (hgM_mem_γr M) (hgM_mean_γr M) (hgM_orth_γr M)
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hS_mem : ∀ (h : (Fin r → ℝ) → ℝ), Measurable h → MemLp h 2 γr → ∀ N : ℕ,
      MemLp (fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, h (Y n ω)) 2 P := by
    intro h hh_meas hh_mem N
    have hsum_mem : ∀ s : Finset ℕ, MemLp (fun ω ↦ ∑ n ∈ s, h (Y n ω)) 2 P := fun s ↦ by
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s has ih
        have ha_mem : MemLp (fun ω ↦ h (Y a ω)) 2 P :=
          (memLp_map_measure_iff hh_meas.aestronglyMeasurable (hY_aemeas a)).mp
            (hY_law a ▸ hh_mem)
        simp_rw [Finset.sum_insert has]
        exact ha_mem.add ih
    exact (hsum_mem (Finset.range N)).const_mul _
  have hsqrt_σ2_diff : ∀ M : ℕ,
      |Real.sqrt (σ2 (gM M)) - Real.sqrt (σ2 g₀)| ≤
        Real.sqrt (C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr) := fun M ↦ by
    let S1 : ℕ → Ω → ℝ := fun N ω ↦
      ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, gM M (Y n ω)
    let S2 : ℕ → Ω → ℝ := fun N ω ↦
      ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, g₀ (Y n ω)
    have hN_le : ∀ N : ℕ, 1 ≤ N →
        |Real.sqrt (∫ ω, (S1 N ω) ^ 2 ∂P) - Real.sqrt (∫ ω, (S2 N ω) ^ 2 ∂P)| ≤
          Real.sqrt (C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr) := fun N hN ↦ by
      have hm1 : MemLp (S1 N) 2 P := hS_mem (gM M) (hgM_meas M) (hgM_mem_γr M) N
      have hm2 : MemLp (S2 N) 2 P := hS_mem g₀ hg₀_meas hg₀_mem_γr N
      have hdiff_fn : ∀ ω : Ω, (S1 N - S2 N) ω =
          ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (gM M (Y n ω) - g₀ (Y n ω)) := fun ω ↦ by
        simp only [S1, S2, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
      have hsub_lp : hm1.toLp (S1 N) - hm2.toLp (S2 N) =
          (hm1.sub hm2).toLp (S1 N - S2 N) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (hm1.toLp (S1 N)) (hm2.toLp (S2 N)),
          hm1.coeFn_toLp, hm2.coeFn_toLp, (hm1.sub hm2).coeFn_toLp] with ω h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]
        rfl
      calc |Real.sqrt (∫ ω, (S1 N ω) ^ 2 ∂P) - Real.sqrt (∫ ω, (S2 N ω) ^ 2 ∂P)|
          = |‖hm1.toLp (S1 N)‖ - ‖hm2.toLp (S2 N)‖| := by
              rw [norm_toLp_eq_sqrt_integral_sq hm1, norm_toLp_eq_sqrt_integral_sq hm2]
        _ ≤ ‖hm1.toLp (S1 N) - hm2.toLp (S2 N)‖ := abs_norm_sub_norm_le _ _
        _ = Real.sqrt (∫ ω,
              (((N : ℝ))⁻¹.sqrt *
                ∑ n ∈ Finset.range N, (gM M (Y n ω) - g₀ (Y n ω))) ^ 2 ∂P) := by
              rw [hsub_lp, norm_toLp_eq_sqrt_integral_sq (hm1.sub hm2)]
              congr 1
              refine integral_congr_ae (.of_forall fun ω ↦ ?_)
              dsimp only
              rw [hdiff_fn ω]
        _ ≤ Real.sqrt (C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr) :=
              Real.sqrt_le_sqrt (hdiff_bound M N hN)
    have htend_abs : Tendsto (fun N : ℕ ↦
        |Real.sqrt (∫ ω, (S1 N ω) ^ 2 ∂P) - Real.sqrt (∫ ω, (S2 N ω) ^ 2 ∂P)|)
        atTop (𝓝 |Real.sqrt (σ2 (gM M)) - Real.sqrt (σ2 g₀)|) :=
      ((Real.continuous_sqrt.continuousAt.tendsto.comp (hces_gM M).1).sub
        (Real.continuous_sqrt.continuousAt.tendsto.comp htend_var_g₀)).abs
    exact le_of_tendsto htend_abs (eventually_atTop.mpr ⟨1, hN_le⟩)
  have htend_σ2 : Tendsto (fun M : ℕ ↦ σ2 (gM M)) atTop (𝓝 (σ2 g₀)) := by
    have htend_rhs : Tendsto (fun M : ℕ ↦
        Real.sqrt (C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr)) atTop (𝓝 0) := by
      have hmul :
          Tendsto (fun M : ℕ ↦ C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr) atTop (𝓝 0) := by
        simpa using htend_L2_err.const_mul C_Y
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hmul
    have htend_sqrt : Tendsto (fun M : ℕ ↦ Real.sqrt (σ2 (gM M))) atTop
        (𝓝 (Real.sqrt (σ2 g₀))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ by
        rw [Real.norm_eq_abs]; exact hsqrt_σ2_diff M) htend_rhs
    have hsq := (continuous_pow 2).continuousAt.tendsto.comp htend_sqrt
    rw [Real.sq_sqrt hσ2_g₀_nonneg] at hsq
    refine hsq.congr' (Eventually.of_forall fun M ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.sq_sqrt (hces_gM M).2]
  -- Step 5: Combine finite Hermite polynomial CLTs with `L²` Billingsley converging-together.
  have hclt_gM : ∀ M : ℕ,
      MeasureTheory.TendstoInDistribution
        (fun N : ℕ ↦ fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, gM M (Y n ω))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (σ2 (gM M)).toNNReal) := fun M ↦
    (PaperLib.ProbabilityTheory.tendstoInDistribution_hermite_poly_clt
      hY_gp hY_mean hY_stat hY0_law hY_sum (F M) (hF_ge2 M) c).2.2
  have hclt_gauss :
      MeasureTheory.TendstoInDistribution
        (fun _ : ℕ ↦ (id : ℝ → ℝ)) atTop (id : ℝ → ℝ)
        (fun M ↦ gaussianReal 0 (σ2 (gM M)).toNNReal) (gaussianReal 0 (σ2 g₀).toNNReal) :=
    tendstoInDistribution_gaussianReal_of_tendsto_var
      (continuous_real_toNNReal.continuousAt.tendsto.comp htend_σ2)
  have hclt_g₀ :
      MeasureTheory.TendstoInDistribution
        (fun N : ℕ ↦ fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, g₀ (Y n ω))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (σ2 g₀).toNNReal) := by
    have hdist_sq : ∀ (M N : ℕ),
        (fun ω ↦ dist (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, gM M (Y n ω))
          (((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, g₀ (Y n ω)) ^ 2) =
        fun ω ↦ (((N : ℝ))⁻¹.sqrt *
          ∑ n ∈ Finset.range N, (gM M (Y n ω) - g₀ (Y n ω))) ^ 2 := fun M N ↦ by
      ext ω
      rw [Real.dist_eq, sq_abs, ← mul_sub, ← Finset.sum_sub_distrib]
    refine MeasureTheory.tendstoInDistribution_of_double_limit_l2
      (ι := ℕ) (κ := ℕ) (l := atTop) (lₘ := atTop)
      (X := fun (M N : ℕ) (ω : Ω) ↦
        ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, gM M (Y n ω))
      (fun N ↦ (hS_mem g₀ hg₀_meas hg₀_mem_γr N).aemeasurable)
      hclt_gM hclt_gauss ?_ ?_
    · refine Eventually.of_forall fun M ↦ Eventually.of_forall fun N ↦ ?_
      rw [hdist_sq M N]
      exact (hS_mem (fun x ↦ gM M x - g₀ x) ((hgM_meas M).sub hg₀_meas)
        ((hgM_mem_γr M).sub hg₀_mem_γr) N).integrable_sq
    · intro δ hδ
      have hmul :
          Tendsto (fun M : ℕ ↦ C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr) atTop (𝓝 0) := by
        simpa using htend_L2_err.const_mul C_Y
      have hev_M : ∀ᶠ M in atTop, C_Y * ∫ x, (gM M x - g₀ x) ^ 2 ∂γr ≤ δ :=
        (hmul.eventually (gt_mem_nhds hδ)).mono fun _ h ↦ h.le
      filter_upwards [hev_M] with M hM_le
      refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
      rw [hdist_sq M N]
      exact (hdiff_bound M N hN).trans hM_le
  -- Step 6: Transfer a.e. from `g₀ ∘ Y` back to `f ∘ X - ∫ f ∘ X 0`.
  rw [← hσ2_eq]
  refine tendstoInDistribution_congr_ae (fun N ↦ ?_) (fun N ↦ ?_) hclt_g₀
  · exact (aemeasurable_const.mul (Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦
      (hf_meas.comp_aemeasurable
        (hasGaussianLaw_vec_of_isGaussianProcess hgp n).aemeasurable).sub aemeasurable_const))
  · have hae_all : ∀ᵐ ω ∂P, ∀ n ∈ Finset.range N, g (Y n ω) = f (X n ω) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun n _ ↦ hg_ae n
    filter_upwards [hae_all] with ω hω
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp only [g₀]
    rw [hω n hn, hμ_eq]

/-- **Scalar Breuer–Major–Arcones Central Limit Theorem**: for a centered stationary real-valued
Gaussian sequence `Y : ℕ → Ω → ℝ` with square-summable autocovariances and measurable `g : ℝ → ℝ`
with `g ∘ Y 0 ∈ L²(P)` and `∫ ω, g (Y 0 ω) * Y 0 ω ∂P = 0`, the lag covariances of `g ∘ Y n` are
absolutely summable, the asymptotic variance `σ²` is nonnegative, and the normalized centered
partial sums converge in distribution to `gaussianReal 0 σ².toNNReal`. -/
theorem arcones_gaussian_scalar_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {g : ℝ → ℝ} (hgp : IsGaussianProcess Y P)
    (hmean : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0)
    (hstat : ∀ k n : ℕ, cov[Y (n + k), Y n; P] = cov[Y k, Y 0; P])
    (hg_meas : Measurable g) (hg_mem : MemLp (fun ω ↦ g (Y 0 ω)) 2 P)
    (horth : ∫ ω, g (Y 0 ω) * Y 0 ω ∂P = 0)
    (hsum : Summable (fun k : ℕ ↦ (cov[Y k, Y 0; P]) ^ 2)) :
    Summable (fun k : ℕ ↦ |cov[fun ω ↦ g (Y (k + 1) ω), fun ω ↦ g (Y 0 ω); P]|) ∧
    0 ≤ Var[fun ω ↦ g (Y 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ g (Y (k + 1) ω), fun ω ↦ g (Y 0 ω); P] ∧
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (g (Y n ω) - ∫ ω', g (Y 0 ω') ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 ((Var[fun ω ↦ g (Y 0 ω); P] +
        2 * ∑' k : ℕ, cov[fun ω ↦ g (Y (k + 1) ω), fun ω ↦ g (Y 0 ω); P]).toNNReal)) :=
  arcones_gaussian_vector_clt (d := 1) (X := fun n ω _ ↦ Y n ω) (f := fun x ↦ g (x 0))
    (hgp.comp_right Prod.fst) (fun n _ ↦ hmean n) (fun k n _ _ ↦ hstat k n)
    (hg_meas.comp (measurable_pi_apply 0)) hg_mem (fun _ ↦ horth) (fun _ _ ↦ hsum)

/-- **Central limit theorem for almost-surely even functionals of stationary Gaussian vectors**: if
`X : ℕ → Ω → Fin d → ℝ` is a centered stationary Gaussian vector sequence with entrywise
square-summable cross-covariances and `f : (Fin d → ℝ) → ℝ` is measurable with `f ∘ X 0 ∈ L²(P)`
and `f (-X 0 ω) = f (X 0 ω)` `P`-almost surely, then all three conclusions of
`ProbabilityTheory.arcones_gaussian_vector_clt` hold. -/
theorem arcones_gaussian_even_vector_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : ℕ → Ω → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin d) ω ↦ X p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin d), ∫ ω, X n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin d), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; P] =
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P])
    (hf_meas : Measurable f) (hf_mem : MemLp (fun ω ↦ f (X 0 ω)) 2 P)
    (heven : ∀ᵐ ω ∂P, f (-X 0 ω) = f (X 0 ω))
    (hsum : ∀ i j : Fin d,
      Summable (fun k : ℕ ↦ (cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P]) ^ 2)) :
    Summable (fun k : ℕ ↦ |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]|) ∧
    0 ≤ Var[fun ω ↦ f (X 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P] ∧
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (f (X n ω) - ∫ ω', f (X 0 ω') ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 ((Var[fun ω ↦ f (X 0 ω); P] +
        2 * ∑' k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]).toNNReal)) :=
  arcones_gaussian_vector_clt hgp hmean hstat hf_meas hf_mem
    (integral_comp_mul_coord_eq_zero_of_ae_even
      (hasGaussianLaw_vec_of_isGaussianProcess hgp 0) (hmean 0) hf_meas hf_mem heven) hsum

/-! ### Uncorrelated Base Case Under Standard Lean Axioms -/

private lemma iIndepFun_of_stationary_cov_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin d) ω ↦ X p.1 ω p.2) P)
    (hstat : ∀ (k n : ℕ) (i j : Fin d), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; P] =
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P])
    (hcov_zero : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin d,
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P] = 0) : iIndepFun X P := by
  have hgp_sig : IsGaussianProcess (fun (p : Σ _ : ℕ, Fin d) ω ↦ X p.1 ω p.2) P :=
    hgp.comp_right fun (p : Σ _ : ℕ, Fin d) ↦ (p.1, p.2)
  refine hgp_sig.iIndepFun_of_covariance_eq_zero (fun n i ↦ hgp.aemeasurable (n, i))
    fun n₁ n₂ hne i j ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [covariance_comm, show n₂ = n₁ + (n₂ - n₁) from (Nat.add_sub_of_le hlt.le).symm,
      hstat (n₂ - n₁) n₁ j i]
    exact hcov_zero (n₂ - n₁) (Nat.sub_pos_of_lt hlt) j i
  · rw [show n₁ = n₂ + (n₁ - n₂) from (Nat.add_sub_of_le hgt.le).symm, hstat (n₁ - n₂) n₂ i j]
    exact hcov_zero (n₁ - n₂) (Nat.sub_pos_of_lt hgt) i j

/-- **Uncorrelated stationary Gaussian vector base case**: if `X : ℕ → Ω → Fin d → ℝ` is a
centered stationary Gaussian sequence whose cross-covariances vanish at all positive lags `k ≥ 1`,
then all three conclusions of `ProbabilityTheory.arcones_gaussian_vector_clt` hold unconditionally
under standard Lean axioms for every measurable `f : (Fin d → ℝ) → ℝ` with `f ∘ X 0 ∈ L²(P)`
(even without first-chaos orthogonality). -/
theorem arcones_gaussian_vector_clt_of_cov_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : ℕ → Ω → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hgp : IsGaussianProcess (fun (p : ℕ × Fin d) ω ↦ X p.1 ω p.2) P)
    (hmean : ∀ (n : ℕ) (i : Fin d), ∫ ω, X n ω i ∂P = 0)
    (hstat : ∀ (k n : ℕ) (i j : Fin d), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; P] =
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P])
    (hf_meas : Measurable f) (hf_mem : MemLp (fun ω ↦ f (X 0 ω)) 2 P)
    (hcov_zero : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin d,
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P] = 0) :
    Summable (fun k : ℕ ↦ |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]|) ∧
    0 ≤ Var[fun ω ↦ f (X 0 ω); P] +
      2 * ∑' k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P] ∧
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (f (X n ω) - ∫ ω', f (X 0 ω') ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 ((Var[fun ω ↦ f (X 0 ω); P] +
        2 * ∑' k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]).toNNReal)) := by
  have hindep_f : iIndepFun (fun n ω ↦ f (X n ω)) P :=
    (iIndepFun_of_stationary_cov_zero hgp hstat hcov_zero).comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hident_f : ∀ n : ℕ, IdentDistrib (fun ω ↦ f (X n ω)) (fun ω ↦ f (X 0 ω)) P P :=
    fun n ↦ (identDistrib_vec_of_stationary hgp hmean hstat n).comp hf_meas
  have hmem_f : ∀ n : ℕ, MemLp (fun ω ↦ f (X n ω)) 2 P :=
    fun n ↦ (hident_f n).memLp_iff.mpr hf_mem
  have hcov_f : ∀ k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P] = 0 :=
    fun k ↦ (hindep_f.indepFun (Nat.succ_ne_zero k)).covariance_eq_zero (hmem_f (k + 1)) hf_mem
  have htsum : (∑' k : ℕ, cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]) = 0 := by
    simp [hcov_f]
  refine ⟨by simp [hcov_f], by rw [htsum, mul_zero, add_zero]; exact variance_nonneg _ _, ?_⟩
  rw [htsum, mul_zero, add_zero]
  set μf : ℝ := ∫ ω', f (X 0 ω') ∂P
  set v : ℝ := Var[fun ω ↦ f (X 0 ω); P]
  have hv_nonneg : 0 ≤ v := variance_nonneg _ _
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hv_eq0 : Var[fun ω ↦ f (X 0 ω); P] = 0 := hv0.symm
    rw [← hv0, Real.toNNReal_zero]
    have hae_zero : ∀ n : ℕ, (fun ω ↦ f (X n ω) - μf) =ᵐ[P] 0 := fun n ↦ by
      have hvar_n : Var[fun ω ↦ f (X n ω); P] = 0 := by rw [(hident_f n).variance_eq, hv_eq0]
      rw [variance_eq_integral (hmem_f n).aemeasurable, (hident_f n).integral_eq] at hvar_n
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun ω ↦ sq_nonneg (f (X n ω) - μf))
        ((hmem_f n).sub (memLp_const μf)).integrable_sq).mp hvar_n
      filter_upwards [hae_sq] with ω hω using sq_eq_zero_iff.mp hω
    have hS_ae : ∀ N : ℕ,
        (fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (f (X n ω) - μf)) =ᵐ[P]
          fun _ ↦ (0 : ℝ) := fun N ↦ by
      filter_upwards [ae_all_iff.mpr fun n : Finset.range N ↦ hae_zero n.val] with ω hω
      rw [Finset.sum_eq_zero fun n hn ↦ hω ⟨n, hn⟩, mul_zero]
    exact (MeasureTheory.tendstoInDistribution_of_identDistrib 0
      (fun _ ↦ IdentDistrib.refl aemeasurable_const)
      ⟨aemeasurable_const, measurable_id.aemeasurable, by simp⟩).congr
      (fun N ↦ (hS_ae N).symm) EventuallyEq.rfl
  · have hsqrt_ne : v.sqrt ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    let W : ℕ → Ω → ℝ := fun n ω ↦ (f (X n ω) - μf) / v.sqrt
    have hW0_mean : ∫ ω, W 0 ω ∂P = 0 := by
      dsimp only [W]; simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_sub (hf_mem.integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self, zero_mul]
    have hW0_sq : ∫ ω, W 0 ω ^ 2 ∂P = 1 := by
      have hrew : (fun ω ↦ W 0 ω ^ 2) = fun ω ↦ (f (X 0 ω) - μf) ^ 2 / v := funext fun ω ↦ by
        dsimp only [W]; rw [div_pow, Real.sq_sqrt hv_pos.le]
      rw [hrew, integral_div, ← variance_eq_integral hf_mem.aemeasurable, div_self hv_pos.ne']
    let c : ℕ → ℕ → ℝ := fun N _ ↦ ((N : ℝ))⁻¹.sqrt * v.sqrt
    have hc_sq : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, c N j ^ 2)
        atTop (𝓝 ((v.toNNReal : ℝ))) := by
      rw [Real.coe_toNNReal v hv_pos.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp only [c, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hN_pos.le), Real.sq_sqrt hv_pos.le,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hN_pos.ne', one_mul]
    have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j < N, |c N j| ≤ ε := fun ε hε ↦ by
      have htend0 : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹.sqrt * v.sqrt) atTop (𝓝 0) := by
        simpa [zero_mul] using ((Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const v.sqrt)
      filter_upwards [(tendsto_order.mp htend0).2 ε hε] with N hN _ _
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; exact hN.le
    have hclt := tendstoInDistribution_sum_mul_of_identDistrib hW0_mean hW0_sq
      (hindep_f.comp (fun _ y ↦ (y - μf) / v.sqrt) (fun _ ↦ by fun_prop))
      (fun j ↦ (hident_f j).comp (u := fun y : ℝ ↦ (y - μf) / v.sqrt) (by fun_prop))
      hc_sq hc_max ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hsum_eq : (fun N : ℕ ↦ fun ω : Ω ↦ ∑ j ∈ Finset.range N, c N j * W j ω) =
        fun (N : ℕ) (ω : Ω) ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (f (X n ω) - μf) := by
      ext N ω; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [c, W]; field_simp [hsqrt_ne]
    rwa [hsum_eq] at hclt

/-! ### Sharpness of First-Chaos Orthogonality via Fractional Gaussian Noise (`H = 5 / 8`) -/

private lemma second_diff_rpow_five_fourths_exists {k : ℕ} (hk : 2 ≤ k) :
    ∃ s : ℝ, (k : ℝ) - 1 < s ∧ s < (k : ℝ) + 1 ∧
      ((k : ℝ) + 1) ^ (5 / 4 : ℝ) + ((k : ℝ) - 1) ^ (5 / 4 : ℝ) -
        2 * (k : ℝ) ^ (5 / 4 : ℝ) = (5 / 16 : ℝ) * s ^ (-3 / 4 : ℝ) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ (5 / 4 : ℝ)
  let φ' : ℝ → ℝ := fun x ↦ (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ)
  let φ'' : ℝ → ℝ := fun x ↦ (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ)
  let g : ℝ → ℝ := fun x ↦ φ (x + 1) - φ x
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hφ_deriv : ∀ x : ℝ, 0 < x → HasDerivAt φ (φ' x) x := fun x hx ↦ by
    simpa [φ, φ', show (5 / 4 : ℝ) - 1 = 1 / 4 by ring] using
      Real.hasDerivAt_rpow_const (x := x) (p := 5 / 4) (Or.inl hx.ne')
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (φ' (x + 1) - φ' x) x := fun x hx ↦ by
    have hid1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hd := hid1.rpow_const (p := 5 / 4) (Or.inl (by linarith))
    refine (hd.congr_deriv ?_).sub (hφ_deriv x hx)
    dsimp only [φ']; rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by ring]; ring
  obtain ⟨t, ⟨ht_lo, ht_hi⟩, ht_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ φ' (x + 1) - φ' x)
    (show (k : ℝ) - 1 < k by linarith)
    (fun x hx ↦ (hg_deriv x (hk1_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg_deriv x (hk1_pos.trans hx.1))
  have ht_pos : 0 < t := hk1_pos.trans ht_lo
  have hφ'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt φ' (φ'' x) x := fun x hx ↦ by
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := 1 / 4) (Or.inl hx.ne')).const_mul (5 / 4)
    refine hd.congr_deriv ?_
    dsimp only [φ'']; rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by ring]; ring
  obtain ⟨s, ⟨hs_lo, hs_hi⟩, hs_eq⟩ := exists_hasDerivAt_eq_slope φ' φ''
    (show t < t + 1 by linarith)
    (fun x hx ↦ (hφ'_deriv x (ht_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hφ'_deriv x (ht_pos.trans hx.1))
  refine ⟨s, ht_lo.trans hs_lo, hs_hi.trans (by linarith), ?_⟩
  rw [show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, div_one] at ht_eq
  rw [show t + 1 - t = 1 by ring, div_one] at hs_eq
  calc ((k : ℝ) + 1) ^ (5 / 4 : ℝ) + ((k : ℝ) - 1) ^ (5 / 4 : ℝ) - 2 * (k : ℝ) ^ (5 / 4 : ℝ)
      = g (k : ℝ) - g ((k : ℝ) - 1) := by
          dsimp only [g, φ]; rw [show (k : ℝ) - 1 + 1 = (k : ℝ) by ring]; ring
    _ = (5 / 16 : ℝ) * s ^ (-3 / 4 : ℝ) := ht_eq.symm.trans hs_eq.symm

private lemma fbm_increment_cov_five_eighths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion (5 / 8) B P) (m n : ℕ) :
    cov[fun ω ↦ B ((m : ℝ≥0) + 1) ω - B (m : ℝ≥0) ω,
        fun ω ↦ B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω; P] =
      (1 / 2 : ℝ) * (|(m : ℝ) - (n : ℝ) + 1| ^ (5 / 4 : ℝ) +
        |(m : ℝ) - (n : ℝ) - 1| ^ (5 / 4 : ℝ) - 2 * |(m : ℝ) - (n : ℝ)| ^ (5 / 4 : ℝ)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hmem : ∀ t : ℝ≥0, MemLp (B t) 2 P :=
    fun t ↦ (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [covariance_fun_sub_fun_sub (hmem _) (hmem _) (hmem _) (hmem _),
    hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
  simp only [fbmCov_apply, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    show (2 : ℝ) * (5 / 8) = 5 / 4 by ring]
  have h_nn : |(n : ℝ) - (m : ℝ)| = |(m : ℝ) - (n : ℝ)| := abs_sub_comm _ _
  have h_nm1 : |(n : ℝ) + 1 - ((m : ℝ) + 1)| = |(m : ℝ) - (n : ℝ)| := by
    rw [show (n : ℝ) + 1 - ((m : ℝ) + 1) = (n : ℝ) - (m : ℝ) by ring, h_nn]
  have h_n1m : |(n : ℝ) + 1 - (m : ℝ)| = |(m : ℝ) - (n : ℝ) - 1| := by
    rw [← abs_neg, show -((n : ℝ) + 1 - (m : ℝ)) = (m : ℝ) - (n : ℝ) - 1 by ring]
  have h_nm1' : |(n : ℝ) - ((m : ℝ) + 1)| = |(m : ℝ) - (n : ℝ) + 1| := by
    rw [← abs_neg, show -((n : ℝ) - ((m : ℝ) + 1)) = (m : ℝ) - (n : ℝ) + 1 by ring]
  rw [h_nm1, h_nm1', h_n1m, h_nn]; ring

private lemma fbm_five_eighths_cov_ge_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion (5 / 8) B P) {k : ℕ} (hk : 2 ≤ k) :
    ∃ s : ℝ, (k : ℝ) - 1 < s ∧ s < (k : ℝ) + 1 ∧
      cov[fun ω ↦ B ((k : ℝ≥0) + 1) ω - B (k : ℝ≥0) ω,
          fun ω ↦ B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω; P] =
        (5 / 32 : ℝ) * s ^ (-3 / 4 : ℝ) := by
  obtain ⟨s, hs1, hs2, hs_eq⟩ := second_diff_rpow_five_fourths_exists hk
  refine ⟨s, hs1, hs2, ?_⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [fbm_increment_cov_five_eighths hB k 0]
  simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)), hs_eq]; ring

private lemma fbm_five_eighths_sq_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion (5 / 8) B P) :
    Summable (fun k : ℕ ↦ (cov[fun ω ↦ B ((k : ℝ≥0) + 1) ω - B (k : ℝ≥0) ω,
      fun ω ↦ B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω; P]) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  have hdom : Summable (fun m : ℕ ↦ (5 / 32 : ℝ) ^ 2 * ((m : ℝ) + 1) ^ (-3 / 2 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hdom
  obtain ⟨s, hs_lo, _, hs_eq⟩ := fbm_five_eighths_cov_ge_two hB (k := m + 2) (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_lt_s : (m : ℝ) + 1 < s := by push_cast at hs_lo; linarith
  have hrpow_le : s ^ (-3 / 4 : ℝ) ≤ ((m : ℝ) + 1) ^ (-3 / 4 : ℝ) := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring, Real.rpow_neg (hm1_pos.trans hm1_lt_s).le,
      Real.rpow_neg hm1_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm1_pos _)
      (Real.rpow_le_rpow hm1_pos.le hm1_lt_s.le (by norm_num))
  rw [hs_eq, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc (s ^ (-3 / 4 : ℝ)) ^ 2 ≤ (((m : ℝ) + 1) ^ (-3 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (hm1_pos.trans hm1_lt_s).le _) hrpow_le 2
    _ = ((m : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm1_pos.le]; norm_num

private lemma fbm_five_eighths_not_abs_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion (5 / 8) B P) :
    ¬ Summable (fun k : ℕ ↦
      |cov[fun ω ↦ B (((k + 1 : ℕ) : ℝ≥0) + 1) ω - B ((k + 1 : ℕ) : ℝ≥0) ω,
           fun ω ↦ B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω; P]|) := by
  rw [← summable_nat_add_iff 1]; intro h_summable
  have hminor_not : ¬ Summable (fun m : ℕ ↦ (5 / 32 : ℝ) * ((m : ℝ) + 3) ^ (-3 / 4 : ℝ)) := by
    intro hm_sum
    have hp : Summable (fun m : ℕ ↦ ((m : ℝ) + 3) ^ (-3 / 4 : ℝ)) :=
      (hm_sum.mul_left (32 / 5 : ℝ)).congr fun _ ↦ by ring
    linarith [Real.summable_nat_rpow.mp ((summable_nat_add_iff 3).mp
      (by simpa [Nat.cast_add] using hp))]
  refine hminor_not (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) h_summable)
  obtain ⟨s, hs_lo, hs_hi, hs_eq⟩ := fbm_five_eighths_cov_ge_two hB (k := m + 1 + 1) (by omega)
  have hs_pos : 0 < s := by
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    push_cast at hs_lo; linarith
  have hs_lt : s < (m : ℝ) + 3 := by push_cast at hs_hi; linarith
  have hrpow_ge : ((m : ℝ) + 3) ^ (-3 / 4 : ℝ) ≤ s ^ (-3 / 4 : ℝ) := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring, Real.rpow_neg (by positivity),
      Real.rpow_neg hs_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hs_pos _)
      (Real.rpow_le_rpow hs_pos.le hs_lt.le (by norm_num))
  have hcov_pos : 0 ≤ cov[fun ω ↦ B (((m + 1 + 1 : ℕ) : ℝ≥0) + 1) ω - B ((m + 1 + 1 : ℕ) : ℝ≥0) ω,
      fun ω ↦ B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω; P] := by
    rw [hs_eq]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hs_pos.le _)
  rw [abs_of_nonneg hcov_pos, hs_eq]; exact mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)

private lemma fbm_five_eighths_not_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (5 / 8) B P) (v : ℝ≥0) :
    ¬ MeasureTheory.TendstoInDistribution
        (fun N : ℕ ↦ fun ω ↦ ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N,
          ((B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω) -
            ∫ ω', (B (((0 : ℕ) : ℝ≥0) + 1) ω' - B ((0 : ℕ) : ℝ≥0) ω') ∂P))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  intro hdist
  let Y : ℕ → Ω → ℝ := fun n ω ↦ B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω
  let S : ℕ → Ω → ℝ := fun N ω ↦
    ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (Y n ω - ∫ ω', Y 0 ω' ∂P)
  have hmean0 : ∫ ω', Y 0 ω' ∂P = 0 := by
    dsimp only [Y]; rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_self]
  have hcf_lim :
      Tendsto (fun N : ℕ ↦ charFun (P.map (S N)) 1) atTop (𝓝 (Complex.exp (-(v : ℂ) / 2))) := by
    have hc := hdist.tendsto_charFun 1; rw [Measure.map_id, charFun_gaussianReal] at hc
    rwa [show ((1 : ℝ) : ℂ) * (0 : ℝ) * Complex.I - (v : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2 =
      -(v : ℂ) / 2 by push_cast; ring] at hc
  have hS_cf : ∀ N : ℕ, 1 ≤ N →
      charFun (P.map (S N)) 1 = Complex.exp (-(((N : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) / 2) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have htele : S N = fun ω ↦ ((N : ℝ))⁻¹.sqrt * (B (N : ℝ≥0) ω - B 0 ω) := by
      ext ω; dsimp only [S]; rw [hmean0]; simp only [sub_zero, Y]; congr 1
      simp_rw [show ∀ n : ℕ, B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω =
        B ((n + 1 : ℕ) : ℝ≥0) ω - B (n : ℝ≥0) ω from fun _ ↦ by push_cast; rfl]
      simpa only [Nat.cast_zero] using Finset.sum_range_sub (fun n : ℕ ↦ B (n : ℝ≥0) ω) N
    have hlaw_S : HasLaw (S N) (gaussianReal 0 (((N : ℝ) ^ (1 / 4 : ℝ)).toNNReal)) P := by
      rw [htele]
      have hmul := gaussianReal_const_mul (hB.hasLaw_sub (by norm_num) 0 (N : ℝ≥0))
        ((N : ℝ))⁻¹.sqrt
      simp only [mul_zero] at hmul; convert hmul using 2; ext1
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_zero, sub_zero,
        abs_of_nonneg hN_pos.le, Real.sq_sqrt (inv_nonneg.mpr hN_pos.le),
        Real.coe_toNNReal _ (Real.rpow_nonneg hN_pos.le _),
        show (2 : ℝ) * (5 / 8) = 5 / 4 by ring]
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]; congr 1; ring
    rw [hlaw_S.map_eq, charFun_gaussianReal]; congr 1
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hN_pos.le _)]; push_cast; ring
  have hcf_zero : Tendsto (fun N : ℕ ↦ charFun (P.map (S N)) 1) atTop (𝓝 (0 : ℂ)) := by
    have hneg : Tendsto (fun N : ℕ ↦ -((N : ℝ) ^ (1 / 4 : ℝ)) / 2) atTop atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp
        (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num))
    have hcomplex : Tendsto (fun N : ℕ ↦ ((Real.exp (-((N : ℝ) ^ (1 / 4 : ℝ)) / 2) : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) := by
      have hc := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hneg)
      rwa [Complex.ofReal_zero] at hc
    refine hcomplex.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hS_cf N hN, Complex.ofReal_exp]; push_cast; rfl
  exact Complex.exp_ne_zero _ (tendsto_nhds_unique hcf_zero hcf_lim).symm

private lemma fbm_five_eighths_witness_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion (5 / 8) B P) :
    let X : ℕ → Ω → Fin 1 → ℝ := fun n ω _ ↦ B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    IsGaussianProcess (fun (p : ℕ × Fin 1) ω ↦ X p.1 ω p.2) P ∧
      (∀ (n : ℕ) (i : Fin 1), ∫ ω, X n ω i ∂P = 0) ∧
      (∀ (k n : ℕ) (i j : Fin 1), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; P] =
        cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P]) ∧
      Measurable f ∧ MemLp (fun ω ↦ f (X 0 ω)) 2 P ∧
      (∀ i j : Fin 1, Summable (fun k : ℕ ↦ (cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P]) ^ 2)) ∧
      ∫ ω, f (X 0 ω) * X 0 ω 0 ∂P ≠ 0 ∧
      ¬ Summable (fun k : ℕ ↦ |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]|) ∧
      ∀ v : ℝ≥0, ¬ MeasureTheory.TendstoInDistribution
        (fun N : ℕ ↦ fun ω ↦
          ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (f (X n ω) - ∫ ω', f (X 0 ω') ∂P))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  dsimp only
  have hgp : IsGaussianProcess
      (fun (p : ℕ × Fin 1) ω ↦ B ((p.1 : ℝ≥0) + 1) ω - B (p.1 : ℝ≥0) ω) P := by
    classical
    refine hB.isGaussianProcess.of_isGaussianProcess fun p ↦ ?_
    let I : Finset ℝ≥0 := {(p.1 : ℝ≥0), (p.1 : ℝ≥0) + 1}
    exact ⟨I, { toFun u := u ⟨(p.1 : ℝ≥0) + 1, by simp [I]⟩ - u ⟨(p.1 : ℝ≥0), by simp [I]⟩
                map_add' _ _ := by simp; ring
                map_smul' _ _ := by simp; ring }, fun _ ↦ rfl⟩
  have hmean : ∀ (n : ℕ) (_ : Fin 1), ∫ ω, (B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω) ∂P = 0 :=
    fun n _ ↦ by
      rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
        hB.integral_eval, hB.integral_eval, sub_self]
  have hstat : ∀ (k n : ℕ) (_ _ : Fin 1),
      cov[fun ω ↦ B (((n + k : ℕ) : ℝ≥0) + 1) ω - B ((n + k : ℕ) : ℝ≥0) ω,
          fun ω ↦ B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω; P] =
        cov[fun ω ↦ B ((k : ℝ≥0) + 1) ω - B (k : ℝ≥0) ω,
            fun ω ↦ B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω; P] := fun k n _ _ ↦ by
    rw [fbm_increment_cov_five_eighths hB (n + k) n, fbm_increment_cov_five_eighths hB k 0]
    push_cast; ring_nf
  have hf_mem : MemLp (fun ω ↦ B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_fun_sub (s := ((0 : ℕ) : ℝ≥0) + 1)
      (t := ((0 : ℕ) : ℝ≥0))).memLp_two
  have hnot_orth : ∫ ω, (B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω) *
      (B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω) ∂P ≠ 0 := by
    have hsq : (fun ω ↦ (B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω) *
        (B (((0 : ℕ) : ℝ≥0) + 1) ω - B ((0 : ℕ) : ℝ≥0) ω)) =
        fun ω ↦ (B 1 ω - B 0 ω) ^ 2 := funext fun _ ↦ by simp [sq]
    rw [hsq, hB.integral_sub_sq (by norm_num) 0 1]; norm_num
  exact ⟨hgp, hmean, hstat, measurable_pi_apply 0, hf_mem,
    fun _ _ ↦ fbm_five_eighths_sq_summable hB, hnot_orth,
    fbm_five_eighths_not_abs_summable hB, fbm_five_eighths_not_tendstoInDistribution hB⟩

/-- **Sharpness of first-chaos orthogonality**: on the canonical path space `ℝ≥0 → ℝ`, the
increments of a fractional Brownian motion at Hurst exponent `H = 5 / 8` and the linear functional
`f x = x 0` satisfy `IsGaussianProcess`, zero means, stationarity, measurability, `L²`
integrability, and quadratic covariance summability, while failing first-chaos orthogonality
(`∫ ω, f (X 0 ω) * X 0 ω 0 ∂P ≠ 0`), failing absolute summability of the lag covariances, and
failing to converge in distribution to `gaussianReal 0 v` for every `v : ℝ≥0`. -/
theorem exists_gaussian_seq_sq_summable_not_clt_without_orth :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (X : ℕ → (ℝ≥0 → ℝ) → Fin 1 → ℝ) (f : (Fin 1 → ℝ) → ℝ),
      IsGaussianProcess (fun (p : ℕ × Fin 1) ω ↦ X p.1 ω p.2) P ∧
      (∀ (n : ℕ) (i : Fin 1), ∫ ω, X n ω i ∂P = 0) ∧
      (∀ (k n : ℕ) (i j : Fin 1), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; P] =
        cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P]) ∧
      Measurable f ∧ MemLp (fun ω ↦ f (X 0 ω)) 2 P ∧
      (∀ i j : Fin 1, Summable (fun k : ℕ ↦ (cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; P]) ^ 2)) ∧
      ∫ ω, f (X 0 ω) * X 0 ω 0 ∂P ≠ 0 ∧
      ¬ Summable (fun k : ℕ ↦ |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); P]|) ∧
      ∀ v : ℝ≥0, ¬ MeasureTheory.TendstoInDistribution
        (fun N : ℕ ↦ fun ω ↦
          ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (f (X n ω) - ∫ ω', f (X 0 ω') ∂P))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
  obtain ⟨P, hP, B, hB, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 5 / 8) (by norm_num) (by norm_num)
  exact ⟨P, hP, fun n ω _ ↦ B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω, fun x ↦ x 0,
    fbm_five_eighths_witness_props hB⟩

/-! ### Sharpness of Quadratic Covariance Summability on Second Wiener Chaos -/

private lemma hermiteTwo_memLp_and_cov_two :
    let γ : Measure ℝ := gaussianReal 0 1
    MemLp (fun ω : ℝ ↦ ω ^ 2 - 1) 2 γ ∧ ∫ ω : ℝ, (ω ^ 2 - 1) ∂γ = 0 ∧
      cov[fun ω : ℝ ↦ ω ^ 2 - 1, fun ω : ℝ ↦ ω ^ 2 - 1; γ] = 2 := by
  dsimp only; let γ : Measure ℝ := gaussianReal 0 1
  have hint4 : Integrable (fun ω : ℝ ↦ ω ^ 4) γ := by
    simpa [Real.norm_eq_abs, show ∀ ω : ℝ, |ω| ^ 4 = ω ^ 4 from fun ω ↦ by
      calc |ω| ^ 4 = (|ω| ^ 2) ^ 2 := by ring
        _ = ω ^ 4 := by rw [sq_abs]; ring] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  have hint2 : Integrable (fun ω : ℝ ↦ ω ^ 2) γ := (memLp_id_gaussianReal 2).integrable_sq
  have hf_mem : MemLp (fun ω : ℝ ↦ ω ^ 2 - 1) 2 γ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (hint4.congr (.of_forall fun _ ↦ by ring))).sub (memLp_const 1)
  have h2_val : ∫ ω, ω ^ 2 ∂γ = 1 := by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have h4_val : ∫ ω, ω ^ 4 ∂γ = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hmean_f : ∫ ω, (ω ^ 2 - 1) ∂γ = 0 := by
    rw [integral_sub hint2 (integrable_const 1), h2_val]; simp
  refine ⟨hf_mem, hmean_f, ?_⟩; rw [covariance_eq_sub hf_mem hf_mem]
  change ∫ ω, (ω ^ 2 - 1) * (ω ^ 2 - 1) ∂γ - (∫ ω, (ω ^ 2 - 1) ∂γ) * (∫ ω, (ω ^ 2 - 1) ∂γ) = 2
  rw [hmean_f, mul_zero, sub_zero]
  have hsub_int : Integrable (fun ω : ℝ ↦ ω ^ 4 - 2 * ω ^ 2) γ := hint4.sub (hint2.const_mul 2)
  simp_rw [show ∀ ω : ℝ, (ω ^ 2 - 1) * (ω ^ 2 - 1) = (ω ^ 4 - 2 * ω ^ 2) + 1 from fun _ ↦ by ring]
  rw [integral_add (f := fun ω : ℝ ↦ ω ^ 4 - 2 * ω ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
      hsub_int (integrable_const 1),
    integral_sub (f := fun ω : ℝ ↦ ω ^ 4) (g := fun ω : ℝ ↦ 2 * ω ^ 2) hint4 (hint2.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, h4_val, h2_val]; norm_num

private lemma hermiteTwo_not_tendstoInDistribution (v : ℝ≥0) :
    let γ : Measure ℝ := gaussianReal 0 1
    ¬ MeasureTheory.TendstoInDistribution
        (fun N : ℕ ↦ fun ω : ℝ ↦
          ((N : ℝ))⁻¹.sqrt * ∑ _ ∈ Finset.range N, ((ω ^ 2 - 1) - ∫ ω', (ω' ^ 2 - 1) ∂γ))
        atTop (id : ℝ → ℝ) (fun _ ↦ γ) (gaussianReal 0 v) := by
  intro γ hdist
  have hmean_f : ∫ ω', (ω' ^ 2 - 1) ∂γ = 0 := hermiteTwo_memLp_and_cov_two.2.1
  let ψ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ ↦ (1 + y ^ 2)⁻¹,
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).add (continuous_pow 2)).inv₀
        fun y ↦ ne_of_gt (by positivity : 0 < 1 + y ^ 2)⟩ 1 fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg y] : 1 ≤ 1 + y ^ 2),
          show 0 ≤ (1 + x ^ 2)⁻¹ by positivity],
        by linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg x] : 1 ≤ 1 + x ^ 2),
          show 0 ≤ (1 + y ^ 2)⁻¹ by positivity]⟩
  let S : ℕ → ℝ → ℝ := fun N ω ↦
    ((N : ℝ))⁻¹.sqrt * ∑ _ ∈ Finset.range N, ((ω ^ 2 - 1) - ∫ ω', (ω' ^ 2 - 1) ∂γ)
  have hlim_ψ : Tendsto (fun N : ℕ ↦ ∫ ω, ψ (S N ω) ∂γ) atTop (𝓝 (∫ y, ψ y ∂gaussianReal 0 v)) :=
    (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hdist.forall_aemeasurable hdist.aemeasurable_limit).mp hdist ψ
  have hae_ne : ∀ᵐ ω ∂γ, ω ^ 2 - 1 ≠ 0 := by
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [ae_iff.mpr (by simp : γ {ω : ℝ | ¬ ω ≠ 1} = 0),
      ae_iff.mpr (by simp : γ {ω : ℝ | ¬ ω ≠ -1} = 0)] with ω hω1 hω2 hsq0
    rcases mul_eq_zero.mp (show (ω - 1) * (ω + 1) = 0 by linarith) with h | h
    · exact hω1 (sub_eq_zero.mp h)
    · exact hω2 (eq_neg_of_add_eq_zero_left h)
  have hlim_zero : Tendsto (fun N : ℕ ↦ ∫ ω, ψ (S N ω) ∂γ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (fun N ↦ (ψ.continuous.measurable.comp_aemeasurable
        (hdist.forall_aemeasurable N)).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ .of_forall fun ω ↦ by
        change ‖(1 + S N ω ^ 2)⁻¹‖ ≤ 1; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (S N ω)]))
      (by
        filter_upwards [hae_ne] with ω hω
        change Tendsto (fun N : ℕ ↦ (1 + S N ω ^ 2)⁻¹) atTop (𝓝 0)
        have hS_sq : ∀ᶠ N : ℕ in atTop, S N ω ^ 2 = (N : ℝ) * (ω ^ 2 - 1) ^ 2 := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          dsimp only [S]
          simp only [hmean_f, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hN_pos.le)]; field_simp [hN_pos.ne']
        exact (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
          (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero hω)))).congr'
          (by filter_upwards [hS_sq] with N hN; dsimp only [Function.comp_def]; rw [hN]))
    rwa [integral_zero] at hdom
  have hsupp : Function.support (ψ : ℝ → ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ ne_of_gt (by change 0 < (1 + y ^ 2)⁻¹; positivity)
  have hpos_lim : 0 < ∫ y, ψ y ∂gaussianReal 0 v := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (.of_forall fun y ↦ show 0 ≤ ψ y by change 0 ≤ (1 + y ^ 2)⁻¹; positivity) (ψ.integrable _),
      hsupp, measure_univ]; exact zero_lt_one
  linarith [tendsto_nhds_unique hlim_zero hlim_ψ]

/-- **Sharpness of quadratic covariance summability**: on `(ℝ, gaussianReal 0 1)`, the constant
sequence `X n ω = ![ω]` and the second-Hermite polynomial `f x = (x 0) ^ 2 - 1` satisfy
`IsGaussianProcess`, zero means, stationarity, measurability, `L²` integrability, and first-chaos
orthogonality, whereas `¬ Summable (fun k ↦ cov[X k · 0, X 0 · 0; gaussianReal 0 1] ^ 2)`,
`¬ Summable (fun k ↦ |cov[f ∘ X (k + 1), f ∘ X 0; gaussianReal 0 1]|)`, and the normalized
centered partial sums fail to converge in distribution to `gaussianReal 0 v` for every `v`. -/
theorem not_arcones_clt_const_gaussian_hermiteTwo :
    let X : ℕ → ℝ → Fin 1 → ℝ := fun _ ω ↦ ![ω]
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 - 1
    IsGaussianProcess (fun (p : ℕ × Fin 1) ω ↦ X p.1 ω p.2) (gaussianReal 0 1) ∧
    (∀ (n : ℕ) (i : Fin 1), ∫ ω, X n ω i ∂gaussianReal 0 1 = 0) ∧
    (∀ (k n : ℕ) (i j : Fin 1), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; gaussianReal 0 1] =
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; gaussianReal 0 1]) ∧
    Measurable f ∧ MemLp (fun ω ↦ f (X 0 ω)) 2 (gaussianReal 0 1) ∧
    (∀ i : Fin 1, ∫ ω, f (X 0 ω) * X 0 ω i ∂gaussianReal 0 1 = 0) ∧
    ¬ Summable (fun k : ℕ ↦ (cov[fun ω ↦ X k ω 0, fun ω ↦ X 0 ω 0; gaussianReal 0 1]) ^ 2) ∧
    ¬ Summable (fun k : ℕ ↦
      |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); gaussianReal 0 1]|) ∧
    ∀ v : ℝ≥0, ¬ MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N, (f (X n ω) - ∫ ω', f (X 0 ω') ∂gaussianReal 0 1))
      atTop (id : ℝ → ℝ) (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 v) := by
  dsimp only; let γ : Measure ℝ := gaussianReal 0 1
  let X : ℕ → ℝ → Fin 1 → ℝ := fun _ ω ↦ ![ω]
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 - 1
  have hX_apply : ∀ (n : ℕ) (ω : ℝ) (i : Fin 1), X n ω i = ω := fun _ _ i ↦ by
    rw [Fin.eq_zero i]; rfl
  have hgp : IsGaussianProcess (fun (p : ℕ × Fin 1) ω ↦ X p.1 ω p.2) γ := ⟨fun I ↦ by
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    rw [show (fun ω : ℝ ↦ I.restrict (fun p ↦ X p.1 ω p.2)) = L ∘ id by
      ext ω p; exact hX_apply p.val.1 ω p.val.2]
    exact (IsGaussian.hasGaussianLaw_id (μ := γ)).map L⟩
  have hmean : ∀ (n : ℕ) (i : Fin 1), ∫ ω, X n ω i ∂γ = 0 := fun _ _ ↦ by
    simp_rw [hX_apply]; exact integral_id_gaussianReal
  have hstat : ∀ (k n : ℕ) (i j : Fin 1), cov[fun ω ↦ X (n + k) ω i, fun ω ↦ X n ω j; γ] =
      cov[fun ω ↦ X k ω i, fun ω ↦ X 0 ω j; γ] := fun _ _ _ _ ↦ by simp_rw [hX_apply]
  have hf_meas : Measurable f := by fun_prop
  obtain ⟨hf_mem, _, hcov_f⟩ := hermiteTwo_memLp_and_cov_two
  have horth : ∀ i : Fin 1, ∫ ω, f (X 0 ω) * X 0 ω i ∂γ = 0 :=
    integral_comp_mul_coord_eq_zero_of_ae_even (hasGaussianLaw_vec_of_isGaussianProcess hgp 0)
      (hmean 0) hf_meas hf_mem (.of_forall fun _ ↦ by simp [f])
  have hnot_sum_X : ¬ Summable (fun k : ℕ ↦ (cov[fun ω ↦ X k ω 0, fun ω ↦ X 0 ω 0; γ]) ^ 2) := by
    simp_rw [show ∀ k : ℕ, (cov[fun ω ↦ X k ω 0, fun ω ↦ X 0 ω 0; γ]) ^ 2 = 1 from fun _ ↦ by
      simp_rw [hX_apply]; rw [covariance_self (X := fun ω : ℝ ↦ ω) measurable_id.aemeasurable,
        variance_fun_id_gaussianReal]; norm_num]
    exact fun hs ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
  have hnot_sum_f :
      ¬ Summable (fun k : ℕ ↦ |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); γ]|) := by
    simp_rw [show ∀ k : ℕ, |cov[fun ω ↦ f (X (k + 1) ω), fun ω ↦ f (X 0 ω); γ]| = 2 from fun _ ↦ by
      change |cov[fun ω : ℝ ↦ ω ^ 2 - 1, fun ω : ℝ ↦ ω ^ 2 - 1; γ]| = 2; rw [hcov_f]; norm_num]
    exact fun hs ↦ two_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
  exact ⟨hgp, hmean, hstat, hf_meas, hf_mem, horth, hnot_sum_X, hnot_sum_f,
    hermiteTwo_not_tendstoInDistribution⟩

end ProbabilityTheory
