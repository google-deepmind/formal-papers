module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import PaperLib.Analysis.Sobolev.Hardy.Radial
import PaperLib.Analysis.Sobolev.HardySharpness.Scaling
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multidimensional Second-Order Rellich Inequality, Fourier Characterization of `H²`, and
# Second-Order Sobolev Embedding

This module develops general-dimension `H²(E)` theory on any finite-dimensional real inner
product space `E` equipped with Lebesgue measure `volume`:

1. **Weak Laplacian & `L²` Hessian-Laplacian bound**:
   `TauCeti.Wkp.weakLaplacianCLM` as a continuous linear operator on `Wkp mu Omega p 2`,
   together with the Plancherel/Frobenius bound `‖D² u‖_{L²(E)} ≤ ‖Δ u‖_{L²(E)}` for
   `u : 𝓢(E, ℝ)` and `‖Wkp.iteratedGradient 1 w‖ ≤ ‖Wkp.weakLaplacianCLM w‖` for
   `w : Wkp (volume : Measure E) ⊤ 2 2`.
2. **Fourier characterization of `Wkp (volume : Measure E) ⊤ 2 2`**:
   identification of `𝓕 (toComplexLp (Wkp.weakLaplacianCLM w))` with
   `-4π² ‖ξ‖² 𝓕 (toComplexLp (Wkp.value 2 w))`, weighted `L²` membership of
   `(1 + ‖ξ‖²) 𝓕 (toComplexLp (Wkp.value 2 w))`, and the converse bijection with uniform `H²`
   norm bound.
3. **Davies–Hinz multidimensional second-order Rellich inequality (`5 ≤ finrank ℝ E`)**:
   regularized radial weight `TauCeti.regInvSqWeight`, integration-by-parts proof on test
   functions with `ε > 0`, passage to `ε → 0⁺` via Fatou's lemma, and density extension to
   `w : Wkp (volume : Measure E) ⊤ 2 2` yielding
   `∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤ (16 / (n² (n - 4)²)) ∫ x, (weakLaplacianCLM w x) ^ 2`.
4. **Second-order whole-space Sobolev embedding (`5 ≤ finrank ℝ E`)**:
   iterated Gagliardo–Nirenberg–Sobolev embedding `W^{2,2}(E) ↪ L^{2n/(n-4)}(E)` bounded by the
   weak Laplacian.
5. **Non-vacuity and sharpness witnesses**:
   active 5D Gaussian witness on `EuclideanSpace ℝ (Fin 5)` and 4D singular bump divergence
   witness on `EuclideanSpace ℝ (Fin 4)` demonstrating sharpness of `5 ≤ finrank ℝ E`.

## Main declarations

* `TauCeti.Wkp.weakLaplacianCLM`, `TauCeti.Wkp.weakLaplacianCLM_def`,
  `TauCeti.Wkp.weakLaplacianCLM_ofTestFunctionₗ_ae_eq`, `TauCeti.Wkp.norm_weakLaplacianCLM_le`
* `TauCeti.toComplexLp`, `TauCeti.toComplexLp_def`, `TauCeti.toComplexLp_zero`,
  `TauCeti.toComplexLp_add`, `TauCeti.toComplexLp_smul`, `TauCeti.norm_toComplexLp`
* `TauCeti.eLpNorm_iteratedFDeriv_two_le_laplacian`,
  `TauCeti.Wkp.norm_iteratedGradient_one_le_weakLaplacianCLM`
* `TauCeti.Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq`,
  `TauCeti.Wkp.memLp_one_add_norm_sq_smul_fourier_toComplexLp`,
  `TauCeti.Wkp.exists_unique_of_memLp_one_add_norm_sq_smul_fourier`
* `TauCeti.regInvSqWeight`, `TauCeti.regInvSqWeight_def`, `TauCeti.regInvSqWeight_apply`,
  `TauCeti.integral_regInvSqWeight_sq_mul_testFunction_le`,
  `TauCeti.Wkp.integrable_value_sq_div_norm_pow_four`,
  `TauCeti.Wkp.integral_value_sq_div_norm_pow_four_le`,
  `TauCeti.Wkp.exists_const_integral_value_sq_div_norm_pow_four_le`
* `TauCeti.Wkp.memLp_sobolevTwo_of_five_le`,
  `TauCeti.Wkp.exists_const_eLpNorm_le_enorm_weakLaplacianCLM`
* `TauCeti.exists_wkp_fin_five_gaussian_witness`,
  `TauCeti.exists_testFunction_fin_four_lintegral_div_norm_pow_four_eq_top`

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform Gradient InnerProductSpace
  Laplacian LineDeriv NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### Weak Laplacian and complex `L²` embedding -/

section WeakLaplacian

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The weak Laplacian `w ↦ tr (D² w)` on `Wkp mu Omega p 2` as a bounded linear operator into
`Lp ℝ p (mu.restrict Omega)`. -/
@[expose] def Wkp.weakLaplacianCLM :
    Wkp mu Omega p 2 →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  ((traceCLM ℝ E).compLpL p (mu.restrict Omega)).comp (Wkp.iteratedGradientL 1)

/-- Definitional unfolding of `TauCeti.Wkp.weakLaplacianCLM`. -/
theorem Wkp.weakLaplacianCLM_def :
    Wkp.weakLaplacianCLM (E := E) (mu := mu) (Omega := Omega) (p := p) =
      ((traceCLM ℝ E).compLpL p (mu.restrict Omega)).comp (Wkp.iteratedGradientL 1) := rfl

/-- Almost everywhere on `Omega`, `Wkp.weakLaplacianCLM w` equals `tr (iteratedGradient 1 w)`. -/
theorem Wkp.weakLaplacianCLM_ae_eq_trace_iteratedGradient (w : Wkp mu Omega p 2) :
    (Wkp.weakLaplacianCLM w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 w x) := by
  rw [Wkp.weakLaplacianCLM_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [(traceCLM ℝ E).coeFn_compLpL (Wkp.iteratedGradient 1 w)] with x hx
  rw [hx, traceCLM_apply]

/-- On an embedded test function `φ`, `Wkp.weakLaplacianCLM` agrees almost everywhere with `Δ φ`.
-/
theorem Wkp.weakLaplacianCLM_ofTestFunctionₗ_ae_eq (φ : 𝓓(Omega, ℝ)) :
    (Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := mu) (p := p) 2 φ) : E → ℝ)
      =ᵐ[mu.restrict Omega] Δ (φ : E → ℝ) :=
  (Wkp.weakLaplacianCLM_ae_eq_trace_iteratedGradient
    (Wkp.ofTestFunctionₗ (mu := mu) (p := p) 2 φ)).trans
    (Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq (mu := mu) (Omega := Omega) (p := p) φ)

/-- Operator bound for `Wkp.weakLaplacianCLM`:
`‖Wkp.weakLaplacianCLM w‖ ≤ finrank ℝ E * ‖Wkp.iteratedGradient 1 w‖`. -/
theorem Wkp.norm_weakLaplacianCLM_le (w : Wkp mu Omega p 2) :
    ‖Wkp.weakLaplacianCLM w‖ ≤ (finrank ℝ E : ℝ) * ‖Wkp.iteratedGradient 1 w‖ := by
  have htrace_norm : ‖traceCLM ℝ E‖ ≤ (finrank ℝ E : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun T ↦ ?_
    rw [traceCLM_apply]
    let b := stdOrthonormalBasis ℝ E
    rw [LinearMap.trace_eq_sum_inner (T : E →ₗ[ℝ] E) b]
    calc ‖∑ i, ⟪b i, T (b i)⟫_ℝ‖ ≤ ∑ i, ‖⟪b i, T (b i)⟫_ℝ‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (finrank ℝ E), ‖T‖ := Finset.sum_le_sum fun i _ ↦
          (norm_inner_le_norm _ _).trans (by
            have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
            calc ‖b i‖ * ‖T (b i)‖ ≤ ‖b i‖ * (‖T‖ * ‖b i‖) :=
                  mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
              _ = ‖T‖ := by rw [hbi]; ring)
      _ = (finrank ℝ E : ℝ) * ‖T‖ := by simp
  rw [Wkp.weakLaplacianCLM_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  exact (((traceCLM ℝ E).compLpL p (mu.restrict Omega)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.norm_compLpL_le (p := p)
      (μ := mu.restrict Omega) (traceCLM ℝ E)).trans htrace_norm) (norm_nonneg _))

end WeakLaplacian

section ComplexLpBridge

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma volume_restrict_top_eq :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_eq_volume_of_restrict_top {F : Type*} {f g : E → F}
    (h : f =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] g) : f =ᵐ[volume] g := by
  have heq : ae (volume : Measure E) =
      ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rwa [Filter.EventuallyEq, heq]

/-- Complexify a real `L²(⊤)` element to `Lp ℂ 2 (volume : Measure E)`. -/
@[expose] def toComplexLp (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    Lp ℂ 2 (volume : Measure E) :=
  Complex.ofRealCLM.compLp
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (by rw [Opens.coe_top, Measure.restrict_univ]) f)

/-- Definitional unfolding of `TauCeti.toComplexLp`. -/
theorem toComplexLp_def (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    toComplexLp f = Complex.ofRealCLM.compLp (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (by rw [Opens.coe_top, Measure.restrict_univ]) f) := rfl

/-- Pointwise a.e. representation of `TauCeti.toComplexLp f`. -/
theorem coeFn_toComplexLp (f : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) :
    (toComplexLp f : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) := by
  rw [toComplexLp_def]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp _] with x hx
  rw [hx, Complex.ofRealCLM_apply, coeFn_castLpₗᵢ]

private def toComplexLpCLM :
    Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).comp
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      volume_restrict_top_eq).toLinearIsometry.toContinuousLinearMap

/-- `TauCeti.toComplexLp` is continuous. -/
theorem continuous_toComplexLp : Continuous (toComplexLp (E := E)) :=
  (toComplexLpCLM (E := E)).continuous

/-- `TauCeti.toComplexLp` maps `0` to `0`. -/
@[simp, grind =]
theorem toComplexLp_zero :
    toComplexLp (0 : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) = 0 :=
  map_zero (toComplexLpCLM (E := E))

/-- `TauCeti.toComplexLp` preserves addition. -/
@[simp, grind =]
theorem toComplexLp_add (f g : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) :
    toComplexLp (f + g) = toComplexLp f + toComplexLp g :=
  map_add (toComplexLpCLM (E := E)) f g

/-- `TauCeti.toComplexLp` preserves real scalar multiplication. -/
@[simp, grind =]
theorem toComplexLp_smul (c : ℝ) (f : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) :
    toComplexLp (c • f) = (c : ℂ) • toComplexLp f := by
  refine Lp.ext ?_
  have hae := ae_eq_volume_of_restrict_top (Lp.coeFn_smul c f)
  filter_upwards [coeFn_toComplexLp (c • f), Lp.coeFn_smul (c : ℂ) (toComplexLp f),
    coeFn_toComplexLp f, hae] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]; rw [Pi.smul_apply, smul_eq_mul] at h4
  rw [h4, smul_eq_mul, Complex.ofReal_mul]

/-- `TauCeti.toComplexLp` is an isometry. -/
@[simp]
theorem norm_toComplexLp (f : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) :
    ‖toComplexLp f‖ = ‖f‖ := by
  have h1 : ‖toComplexLp f‖ = ‖castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq f‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_toComplexLp f] with x hx
    rw [hx, Complex.norm_real, coeFn_castLpₗᵢ]
  rw [h1, (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq).norm_map]

end ComplexLpBridge

/-! ### General-dimension `L²` Hessian-Laplacian bound -/

section HessianLaplacianBound

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma enorm_weakLaplacianCLM_ofTestFunctionₗ (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ₑ =
      eLpNorm (Δ (φ : E → ℝ)) 2 volume := by
  have hnorm :
      ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ₑ =
        ‖castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq
          (Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ))‖ₑ := by
    simp only [← ofReal_norm, (castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq).norm_map]
  rw [hnorm, Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_eq_volume_of_restrict_top (Wkp.weakLaplacianCLM_ofTestFunctionₗ_ae_eq
    (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) φ)] with x hx
  rw [coeFn_castLpₗᵢ, hx]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma norm_bilin_le_sqrt_sum_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖H‖ ≤ √(∑ i, ∑ j, (H (b i) (b j)) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
      fun w ↦ ?_
  have hv : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hw : w = ∑ j, ⟪b j, w⟫_ℝ • b j := (b.sum_repr' w).symm
  have hHvw : H v w = ∑ p : ι × ι, (⟪b p.1, v⟫_ℝ * ⟪b p.2, w⟫_ℝ) * H (b p.1) (b p.2) := by
    have h1 : H v = ∑ i, ⟪b i, v⟫_ℝ • H (b i) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ H.map_smul _ _
    have h2 : H v w = ∑ i, ∑ j, (⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ) * H (b i) (b j) := by
      rw [h1, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
      conv_lhs => rw [hw]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(H (b i)).map_smul, smul_eq_mul]; ring
    exact h2.trans (Fintype.sum_prod_type
      (fun p : ι × ι ↦ (⟪b p.1, v⟫_ℝ * ⟪b p.2, w⟫_ℝ) * H (b p.1) (b p.2))).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p ↦ ⟪b p.1, v⟫_ℝ * ⟪b p.2, w⟫_ℝ) (fun p ↦ H (b p.1) (b p.2))
  have hcoeff : (∑ p : ι × ι, (⟪b p.1, v⟫_ℝ * ⟪b p.2, w⟫_ℝ) ^ 2) = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : ι, ∑ j : ι, (⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ) ^ 2
        = ∑ i : ι, ⟪b i, v⟫_ℝ ^ 2 * ∑ j : ι, ⟪b j, w⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ mul_pow _ _ 2
      _ = (∑ i : ι, ⟪b i, v⟫_ℝ ^ 2) * (∑ j : ι, ⟪b j, w⟫_ℝ ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by rw [b.sum_sq_inner_right, b.sum_sq_inner_right]
  have hfrob : (∑ p : ι × ι, (H (b p.1) (b p.2)) ^ 2) = ∑ i, ∑ j, (H (b i) (b j)) ^ 2 :=
    Fintype.sum_prod_type (fun p : ι × ι ↦ (H (b p.1) (b p.2)) ^ 2)
  rw [hHvw]; rw [hcoeff, hfrob] at hcs
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_iteratedFDeriv_two_sq_le_sum_lineDerivOp (u : 𝓢(E, ℝ)) (x : E) :
    ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ ^ 2 ≤
      ∑ i, ∑ j, ‖∂_{stdOrthonormalBasis ℝ E i} (∂_{stdOrthonormalBasis ℝ E j} u) x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have hnorm : ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ = ‖fderiv ℝ (fderiv ℝ (u : E → ℝ)) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have hsq : ‖fderiv ℝ (fderiv ℝ (u : E → ℝ)) x‖ ^ 2 ≤
      ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ (u : E → ℝ)) x (b i) (b j)) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg (fderiv ℝ (fderiv ℝ (u : E → ℝ)) x))
      (norm_bilin_le_sqrt_sum_sq b (fderiv ℝ (fderiv ℝ (u : E → ℝ)) x)) 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [hnorm]
  refine hsq.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  have hd : DifferentiableAt ℝ (fderiv ℝ (u : E → ℝ)) x :=
    ((u.smooth ⊤).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have hfun : ⇑(∂_{b j} u : 𝓢(E, ℝ)) = fun y ↦ fderiv ℝ (u : E → ℝ) y (b j) :=
    funext fun y ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv (b j) u y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun,
    fderiv_clm_apply hd (differentiableAt_const (b j))]
  dsimp only [b]
  simp [Real.norm_eq_abs, sq_abs]

/-- **General-dimension `L²` Hessian-Laplacian bound for Schwartz functions**:
`‖D² u‖_{L²(E)} ≤ ‖Δ u‖_{L²(E)}` for every `u : 𝓢(E, ℝ)`. -/
theorem eLpNorm_iteratedFDeriv_two_le_laplacian (u : 𝓢(E, ℝ)) :
    eLpNorm (iteratedFDeriv ℝ 2 (u : E → ℝ)) 2 volume ≤ eLpNorm (Δ (u : E → ℝ)) 2 volume := by
  let b := stdOrthonormalBasis ℝ E
  let uℂ : 𝓢(E, ℂ) := u.postcompCLM Complex.ofRealCLM
  have hint_ij (i j : Fin (finrank ℝ E)) :
      Integrable (fun x ↦ ‖∂_{b i} (∂_{b j} u) x‖ ^ 2) volume :=
    ((∂_{b i} (∂_{b j} u)).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  have hint_sum : Integrable (fun x ↦ ∑ i : Fin (finrank ℝ E),
      ∑ j : Fin (finrank ℝ E), ‖∂_{b i} (∂_{b j} u) x‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have hint_d2 : Integrable (fun x ↦ ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ ^ 2) volume :=
    hint_sum.mono'
      (((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).norm.pow 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_iteratedFDeriv_two_sq_le_sum_lineDerivOp u x)
  have hint_lap : Integrable (fun x ↦ ‖Δ (u : E → ℝ) x‖ ^ 2) volume :=
    (((Δ u).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero :
      Integrable (fun x ↦ ‖(Δ u : 𝓢(E, ℝ)) x‖ ^ 2) volume).congr
      (.of_forall fun x ↦ by dsimp only; rw [SchwartzMap.laplacian_apply u x])
  have hsum_eq :
      (∑ i, ∑ j, ∫ x, ‖∂_{b i} (∂_{b j} u) x‖ ^ 2) = ∫ x, ‖Δ (u : E → ℝ) x‖ ^ 2 := by
    have hpl := SchwartzMap.sum_sum_norm_toLp_lineDerivOp_lineDerivOp_sq b uℂ
    have hL : ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} uℂ)).toLp 2‖ ^ 2 =
        ∑ i, ∑ j, ∫ x, ‖∂_{b i} (∂_{b j} u) x‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [(∂_{b i} (∂_{b j} uℂ)).coeFn_toLp (p := 2) two_ne_zero volume] with x hx
        have h1 : ∂_{b i} (∂_{b j} uℂ) = (∂_{b i} (∂_{b j} u)).postcompCLM Complex.ofRealCLM := by
          simp [uℂ]
        rw [hx, h1, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    have hR : ‖(Δ uℂ).toLp 2‖ ^ 2 = ∫ x, ‖Δ (u : E → ℝ) x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(Δ uℂ).coeFn_toLp (p := 2) two_ne_zero volume] with x hx
      have hlap : Δ uℂ = (Δ u).postcompCLM Complex.ofRealCLM := by simp [uℂ]
      rw [hx, hlap, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
        SchwartzMap.laplacian_apply u x]
    linarith
  have hint_le : ∫ x, ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ ^ 2 ≤ ∫ x, ‖Δ (u : E → ℝ) x‖ ^ 2 := by
    calc ∫ x, ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ ^ 2
        ≤ ∫ x, ∑ i, ∑ j, ‖∂_{b i} (∂_{b j} u) x‖ ^ 2 :=
          integral_mono hint_d2 hint_sum (norm_iteratedFDeriv_two_sq_le_sum_lineDerivOp u)
      _ = ∑ i, ∑ j, ∫ x, ‖∂_{b i} (∂_{b j} u) x‖ ^ 2 := by
          rw [integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
          exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j
      _ = ∫ x, ‖Δ (u : E → ℝ) x‖ ^ 2 := hsum_eq
  have hmem_d2 : MemLp (iteratedFDeriv ℝ 2 (u : E → ℝ)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      ((u.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable).2 hint_d2
  have hmem_lap : MemLp (Δ (u : E → ℝ)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      ((u.smooth 2).continuous_laplacian).aestronglyMeasurable).2 hint_lap
  rw [← ENNReal.ofReal_toReal hmem_d2.eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal hmem_lap.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 ?_)
  have hsq1 : (eLpNorm (iteratedFDeriv ℝ 2 (u : E → ℝ)) 2 volume).toReal ^ 2 =
      ∫ x, ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ ^ 2 := by
    rw [← Lp.norm_toLp (iteratedFDeriv ℝ 2 (u : E → ℝ)) hmem_d2, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem_d2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hsq2 : (eLpNorm (Δ (u : E → ℝ)) 2 volume).toReal ^ 2 =
      ∫ x, ‖Δ (u : E → ℝ) x‖ ^ 2 := by
    rw [← Lp.norm_toLp (Δ (u : E → ℝ)) hmem_lap, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem_lap.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hsq1, hsq2]; exact hint_le

/-- **General-dimension `L²` Hessian-Laplacian bound on `W^{2,2}(E)`**:
`‖Wkp.iteratedGradient 1 w‖ ≤ ‖Wkp.weakLaplacianCLM w‖` for every `w : Wkp volume ⊤ 2 2`. -/
theorem Wkp.norm_iteratedGradient_one_le_weakLaplacianCLM
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    ‖Wkp.iteratedGradient 1 w‖ ≤ ‖Wkp.weakLaplacianCLM w‖ := by
  have hcl : IsClosed {v : Wkp (volume : Measure E) ⊤ 2 2 |
      ‖Wkp.iteratedGradient 1 v‖ ≤ ‖Wkp.weakLaplacianCLM v‖} := by
    have h0 : IsClosed {v : Wkp (volume : Measure E) ⊤ 2 2 |
        ‖Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 1 v‖ ≤
          ‖Wkp.weakLaplacianCLM v‖} :=
      isClosed_le (Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 1).continuous.norm
        (Wkp.weakLaplacianCLM (E := E) (mu := volume) (Omega := ⊤) (p := 2)).continuous.norm
    have heq_set : {v : Wkp (volume : Measure E) ⊤ 2 2 |
          ‖Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 1 v‖ ≤
            ‖Wkp.weakLaplacianCLM v‖} =
        {v : Wkp (volume : Measure E) ⊤ 2 2 |
          ‖Wkp.iteratedGradient 1 v‖ ≤ ‖Wkp.weakLaplacianCLM v‖} := by
      congr 1; ext v; rw [Wkp.iteratedGradientL_apply]
    exact heq_set ▸ h0
  refine (Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
    |>.induction_on w hcl fun φ ↦ ?_
  let u : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hu : (u : E → ℝ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hL : ‖Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ₑ =
      eLpNorm (iteratedFDeriv ℝ 2 (u : E → ℝ)) 2 volume := by
    rw [Wkp.enorm_iteratedGradient_ofTestFunctionₗ 1 φ, hu]
  have hR : ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ₑ =
      eLpNorm (Δ (u : E → ℝ)) 2 volume := by
    rw [enorm_weakLaplacianCLM_ofTestFunctionₗ φ, hu]
  have hle := eLpNorm_iteratedFDeriv_two_le_laplacian u
  rw [← hL, ← hR] at hle
  simpa only [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hle

end HessianLaplacianBound

/-! ### Fourier characterization on `Wkp (volume : Measure E) ⊤ 2 2` -/

section FourierCharacterization

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma toTemperedDistribution_toComplexLp_weakLaplacianCLM
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    ((toComplexLp (Wkp.weakLaplacianCLM w) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      Δ ((toComplexLp (Wkp.value 2 w) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
  have hclm : ∀ f : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)),
      (toComplexLpCLM (E := E)) f = toComplexLp f := fun _ ↦ rfl
  let L₁ : Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] 𝓢'(E, ℂ) :=
    ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).restrictScalars ℝ).comp
      ((toComplexLpCLM (E := E)).comp (Wkp.weakLaplacianCLM (mu := volume) (Omega := ⊤) (p := 2)))
  let L₂ : Wkp (volume : Measure E) ⊤ 2 2 →L[ℝ] 𝓢'(E, ℂ) :=
    ((LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)).restrictScalars ℝ).comp
      (((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).restrictScalars ℝ).comp
        ((toComplexLpCLM (E := E)).comp (Wkp.valueL 2)))
  have hdense := Wkp.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
    ENNReal.ofNat_ne_top 2
  have heq : L₁ w = L₂ w := hdense.induction_on w (isClosed_eq L₁.continuous L₂.continuous)
    fun φ ↦ by
      let s : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
      have hs : (s : E → ℝ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
      let sℂ : 𝓢(E, ℂ) := s.postcompCLM Complex.ofRealCLM
      have hval : toComplexLp (Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) =
          sℂ.toLp 2 := by
        refine Lp.ext ?_
        have hv0 := Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ
        have hv1 := ae_eq_volume_of_restrict_top (testFunctionLp_apply_ae (mu := volume)
          (Omega := (⊤ : Opens E)) 2 φ)
        filter_upwards [coeFn_toComplexLp _, sℂ.coeFn_toLp (p := 2) two_ne_zero volume, hv1] with
          x hx1 hx2 hxv
        rw [hx1, hx2, hv0, hxv]; simp [sℂ, hs]
      have hlap :
          toComplexLp (Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) =
            (Δ sℂ).toLp 2 := by
        refine Lp.ext ?_
        have hwae := ae_eq_volume_of_restrict_top (Wkp.weakLaplacianCLM_ofTestFunctionₗ_ae_eq
          (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) φ)
        filter_upwards [coeFn_toComplexLp _, (Δ sℂ).coeFn_toLp (p := 2) two_ne_zero volume,
          hwae] with x hx1 hx2 hxw
        rw [hx1, hx2, hxw]
        have hpost : Δ sℂ = (Δ s).postcompCLM Complex.ofRealCLM := by simp [sℂ]
        rw [hpost, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
          SchwartzMap.laplacian_apply s x, hs]
      dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply]
      change Lp.toTemperedDistribution ((toComplexLpCLM (E := E)) (Wkp.weakLaplacianCLM
          (Wkp.ofTestFunctionₗ 2 φ))) =
        LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ) (Lp.toTemperedDistribution ((toComplexLpCLM (E := E))
          ((Wkp.valueL 2) (Wkp.ofTestFunctionₗ 2 φ))))
      rw [hclm, hclm, Wkp.valueL_apply, hlap, hval, TemperedDistribution.laplacianCLM_apply,
        Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
        TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]
  dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply] at heq
  simp only [ContinuousLinearMap.coe_restrictScalars', hclm,
    TemperedDistribution.laplacianCLM_apply] at heq
  rw [Wkp.valueL_apply] at heq
  exact heq

/-- **Fourier characterization of the weak Laplacian on `W^{2,2}(E)`**:
`𝓕 (toComplexLp (Wkp.weakLaplacianCLM w))` agrees almost everywhere with
`ξ ↦ (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) • (𝓕 (toComplexLp (Wkp.value 2 w)) : E → ℂ) ξ`. -/
theorem Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    (𝓕 (toComplexLp (Wkp.weakLaplacianCLM w)) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ ↦ (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) •
        ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ := by
  have hdist := congrArg (𝓕 ·) (toTemperedDistribution_toComplexLp_weakLaplacianCLM w)
  have hLHS : 𝓕 ((toComplexLp (Wkp.weakLaplacianCLM w) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
      ((𝓕 (toComplexLp (Wkp.weakLaplacianCLM w)) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) :=
    Lp.fourier_toTemperedDistribution_eq _
  have hRHS : 𝓕 (Δ ((toComplexLp (Wkp.value 2 w) : Lp ℂ 2 volume) : 𝓢'(E, ℂ))) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : E ↦ Complex.ofReal (-(4 * π ^ 2 * ‖ξ‖ ^ 2)))
        ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
    have hreal_smul (c : ℝ) (T : 𝓢'(E, ℂ)) : c • T = Complex.ofReal c • T := by
      ext φ; simp [Complex.real_smul]
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM, hreal_smul,
      FourierTransform.fourier_smul, TemperedDistribution.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq]
    ext ψ
    have hg1 : (fun x : E ↦ Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth := by fun_prop
    have hg2 : (fun x : E ↦ Complex.ofReal (-(4 * π ^ 2 * ‖x‖ ^ 2))).HasTemperateGrowth := by
      fun_prop
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    rw [← map_smul]
    congr 1; ext ξ
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg1,
      SchwartzMap.smulLeftCLM_apply_apply hg2, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1; ring
  rw [hLHS, hRHS] at hdist
  set g : E → ℂ := fun ξ ↦
    (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ) •
      ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ
  have hg_loc : LocallyIntegrable g volume := by
    intro x
    refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
    have hsub : IntegrableOn ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ)
        (closedBall x 1) volume :=
      ((Lp.memLp _).locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall x 1)
    have hcont : Continuous (fun ξ : E ↦ (-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ)) := by fun_prop
    refine (hsub.norm.const_mul (4 * π ^ 2 * (‖x‖ + 1) ^ 2)).mono'
      (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    have hξ_le : ‖ξ‖ ≤ ‖x‖ + 1 := by
      calc ‖ξ‖ ≤ ‖ξ - x‖ + ‖x‖ := norm_le_norm_sub_add ξ x
        _ ≤ 1 + ‖x‖ := add_le_add (mem_closedBall_iff_norm.1 hξ) le_rfl
        _ = ‖x‖ + 1 := add_comm _ _
    have hnorm_c : ‖(-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℂ)‖ = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
      simp only [norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_norm]
    rw [norm_smul, hnorm_c]
    exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg_loc fun φ ↦ ?_
  have hg_temp : (fun ξ : E ↦ Complex.ofReal (-(4 * π ^ 2 * ‖ξ‖ ^ 2))).HasTemperateGrowth := by
    fun_prop
  rw [hdist, Lp.smulLeftCLM_toTemperedDistribution_apply hg_temp]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [g]; push_cast; rfl

/-- **Weighted `L²` Fourier regularity of `W^{2,2}(E)`**: for every `w : Wkp volume ⊤ 2 2`,
`ξ ↦ (1 + ‖ξ‖²) 𝓕 (toComplexLp (Wkp.value 2 w)) ξ` lies in `L²(volume)`. -/
theorem Wkp.memLp_one_add_norm_sq_smul_fourier_toComplexLp
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) •
      ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ) 2 volume := by
  have hcomb :
      MemLp (fun ξ ↦ ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ -
        ((4 * π ^ 2 : ℝ)⁻¹ : ℂ) •
          ((𝓕 (toComplexLp (Wkp.weakLaplacianCLM w)) : Lp ℂ 2 volume) : E → ℂ) ξ)
        2 volume :=
    ((Lp.memLp (𝓕 (toComplexLp (Wkp.value 2 w)))).sub
      ((Lp.memLp (𝓕 (toComplexLp (Wkp.weakLaplacianCLM w)))).const_smul
        ((4 * π ^ 2 : ℝ)⁻¹ : ℂ))).ae_eq (.of_forall fun _ ↦ rfl)
  refine hcomb.ae_eq ?_
  filter_upwards [Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq w] with ξ hξ
  rw [hξ, smul_smul]
  calc ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ -
        (((4 * π ^ 2 : ℝ)⁻¹ : ℂ) * -(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℂ)) •
          ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ
      = ((1 : ℂ) - ((4 * π ^ 2 : ℝ)⁻¹ : ℂ) * -(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℂ)) •
          ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ := by
        rw [sub_smul, one_smul]
    _ = ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) •
          ((𝓕 (toComplexLp (Wkp.value 2 w)) : Lp ℂ 2 volume) : E → ℂ) ξ := by
        congr 1; have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        push_cast; field_simp [hpi]; ring

private lemma sq_norm_iteratedGradient_zero_lowerOrder_le
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖ ^ 2 ≤
      ‖Wkp.value 2 w‖ * ‖Wkp.weakLaplacianCLM w‖ := by
  have hcl : IsClosed {v : Wkp (volume : Measure E) ⊤ 2 2 |
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ ^ 2 ≤
        ‖Wkp.value 2 v‖ * ‖Wkp.weakLaplacianCLM v‖} := by
    have h0 : IsClosed {v : Wkp (volume : Measure E) ⊤ 2 2 |
        ‖Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 0 (Wkp.lowerOrderL 1 v)‖ ^ 2 ≤
          ‖Wkp.valueL 2 v‖ * ‖Wkp.weakLaplacianCLM v‖} :=
      isClosed_le
        (((Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 0).continuous.comp
          (Wkp.lowerOrderL 1).continuous).norm.pow 2)
        ((Wkp.valueL 2).continuous.norm.mul
          (Wkp.weakLaplacianCLM (E := E) (mu := volume) (Omega := ⊤) (p := 2)).continuous.norm)
    have heq_set : {v : Wkp (volume : Measure E) ⊤ 2 2 |
          ‖Wkp.iteratedGradientL (mu := volume) (Omega := ⊤) (p := 2) 0 (Wkp.lowerOrderL 1 v)‖ ^ 2 ≤
            ‖Wkp.valueL 2 v‖ * ‖Wkp.weakLaplacianCLM v‖} =
        {v : Wkp (volume : Measure E) ⊤ 2 2 |
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ ^ 2 ≤
            ‖Wkp.value 2 v‖ * ‖Wkp.weakLaplacianCLM v‖} := by
      congr 1; ext v; rw [Wkp.iteratedGradientL_apply, Wkp.lowerOrderL_apply, Wkp.valueL_apply]
    exact heq_set ▸ h0
  refine (Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
    |>.induction_on w hcl fun φ ↦ ?_
  let s : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hs : (s : E → ℝ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  let b := stdOrthonormalBasis ℝ E
  have hgrad_norm :
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ))‖ ^ 2 =
        ∫ x, ‖∇ (s : E → ℝ) x‖ ^ 2 := by
    rw [Wkp.lowerOrder_ofTestFunctionₗ 1 φ, Wkp.iteratedGradient_ofTestFunctionₗ 0 φ,
      iteratedGradientTestFunctionLp_zero]
    have hnorm : ‖gradientTestFunctionLp (mu := volume) (Omega := (⊤ : Opens E)) 2 φ‖ ^ 2 =
        ‖castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq
          (gradientTestFunctionLp (mu := volume) (Omega := (⊤ : Opens E)) 2 φ)‖ ^ 2 := by
      rw [(castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq).norm_map]
    rw [hnorm, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_volume_of_restrict_top
      (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) 2 φ)] with x hx
    rw [coeFn_castLpₗᵢ, hx, hs]
  have hgrad_sum : ∫ x, ‖∇ (s : E → ℝ) x‖ ^ 2 = ∑ i, ∫ x, ‖∂_{b i} s x‖ ^ 2 := by
    have hint (i : Fin (finrank ℝ E)) : Integrable (fun x ↦ ‖∂_{b i} s x‖ ^ 2) volume :=
      ((∂_{b i} s).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← b.sum_sq_inner_right (∇ (s : E → ℝ) x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_gradient_right, conj_trivial, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        Real.norm_eq_abs, sq_abs]
  have hibp := SchwartzMap.integral_inner_laplacian_right_self_eq_neg_sum (μ := volume) b s
  have hcs : -∫ x, ⟪s x, Δ s x⟫_ℝ ≤ ‖s.toLp 2 volume‖ * ‖(Δ s).toLp 2 volume‖ := by
    have hip : ∫ x, ⟪s x, Δ s x⟫_ℝ = ⟪s.toLp 2 volume, (Δ s).toLp 2 volume⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [s.coeFn_toLp (p := 2) two_ne_zero volume,
        (Δ s).coeFn_toLp (p := 2) two_ne_zero volume] with x hx1 hx2
      rw [hx1, hx2, real_inner_comm]
    rw [hip]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hval_norm :
      ‖s.toLp 2 volume‖ = ‖Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ := by
    rw [← toReal_eNorm, ← toReal_eNorm, Lp.eNorm_def, Wkp.enorm_value_ofTestFunctionₗ 2 φ, ← hs]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (s.coeFn_toLp (p := 2) two_ne_zero volume))
  have hlap_norm :
      ‖(Δ s).toLp 2 volume‖ =
        ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ := by
    rw [← toReal_eNorm, ← toReal_eNorm, enorm_weakLaplacianCLM_ofTestFunctionₗ φ, Lp.eNorm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      (((Δ s).coeFn_toLp (p := 2) two_ne_zero volume).mono
        fun x hx ↦ by rw [hx, SchwartzMap.laplacian_apply s x, hs]))
  calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ))‖ ^ 2
      = ∑ i, ∫ x, ‖∂_{b i} s x‖ ^ 2 := hgrad_norm.trans hgrad_sum
    _ = -∫ x, ⟪s x, Δ s x⟫_ℝ := by rw [hibp, neg_neg]
    _ ≤ ‖s.toLp 2 volume‖ * ‖(Δ s).toLp 2 volume‖ := hcs
    _ = ‖Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ *
          ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)‖ := by
        rw [hval_norm, hlap_norm]

/-- **Weighted Fourier sufficiency and uniform `H²` norm bound on `W^{2,2}(E)`**:
there exists a universal constant `C > 0` (independent of `E` and `f`) such that every real
`L²(E)` function `f` satisfying `((1 + ‖ξ‖²) : ℂ) • 𝓕 (Complex.ofRealCLM.compLp f) ∈ L²`
is represented by a unique `w : Wkp (volume : Measure E) ⊤ 2 2` (complementary to
`Wkp.memLp_one_add_norm_sq_smul_fourier_toComplexLp`), and `‖w‖ ≤ C * ‖hf.toLp _‖`. -/
theorem Wkp.exists_unique_of_memLp_one_add_norm_sq_smul_fourier :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Lp ℝ 2 (volume : Measure E))
        (hf : MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) •
          ((𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 volume) : E → ℂ) ξ) 2 volume),
        (∃! w : Wkp (volume : Measure E) ⊤ 2 2,
          castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
            (by rw [Opens.coe_top, Measure.restrict_univ]) (Wkp.value 2 w) = f) ∧
        ∀ w : Wkp (volume : Measure E) ⊤ 2 2,
          castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
            (by rw [Opens.coe_top, Measure.restrict_univ]) (Wkp.value 2 w) = f →
          ‖w‖ ≤ C * ‖hf.toLp _‖ := by
  refine ⟨1 + 4 * π ^ 2, by positivity, fun f hf ↦ ?_⟩
  set F : Lp ℂ 2 (volume : Measure E) := hf.toLp _
  have hmem_sob :
      TemperedDistribution.MemSobolev ((2 : ℕ) : ℝ) 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
    rw [Nat.cast_ofNat, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
    refine ⟨F, ?_⟩
    ext ψ
    have hpow : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
        fun x : E ↦ Complex.ofReal (1 + ‖x‖ ^ 2) := by ext x; norm_num
    rw [Lp.fourier_toTemperedDistribution_eq, hpow,
      Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop), Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  obtain ⟨w₀, hw₀⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top 2 f).1 hmem_sob
  have hw₀_eq :
      castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq (Wkp.value 2 w₀) = f :=
    Lp.ext (hw₀.mono fun x hx ↦ by rw [coeFn_castLpₗᵢ, hx])
  refine ⟨⟨w₀, hw₀_eq, fun w' hw' ↦ Wkp.ext 2 ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    volume_restrict_top_eq).injective (hw'.trans hw₀_eq.symm))⟩, fun w hw ↦ ?_⟩
  have htoC : toComplexLp (Wkp.value 2 w) = Complex.ofRealCLM.compLp f := by
    rw [toComplexLp_def, hw]
  have hnorm_val : ‖Wkp.value 2 w‖ ≤ ‖F‖ := by
    rw [← norm_toComplexLp, ← Lp.norm_fourier_eq, htoC]
    refine Lp.norm_le_norm_of_ae_le (hf.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simpa [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg ‖ξ‖) : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)
      (norm_nonneg ((𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 volume) ξ))
  have hnorm_lap : ‖Wkp.weakLaplacianCLM w‖ ≤ 4 * π ^ 2 * ‖F‖ := by
    rw [← norm_toComplexLp, ← Lp.norm_fourier_eq, ← show ‖(4 * π ^ 2 : ℝ) • F‖ =
      4 * π ^ 2 * ‖F‖ by rw [norm_smul, Real.norm_of_nonneg (by positivity)]]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq w,
      Lp.coeFn_smul (4 * π ^ 2 : ℝ) F, hf.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, htoC, h2, Pi.smul_apply, h3, Complex.real_smul, norm_mul, norm_smul, norm_smul]
    simp only [norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_norm,
      abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
    nlinarith [sq_nonneg π, norm_nonneg ((𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 volume) ξ)]
  have hnorm_d2 : ‖Wkp.iteratedGradient 1 w‖ ≤ 4 * π ^ 2 * ‖F‖ :=
    (Wkp.norm_iteratedGradient_one_le_weakLaplacianCLM w).trans hnorm_lap
  have hnorm_grad_sq : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖ ^ 2 ≤ 4 * π ^ 2 * ‖F‖ ^ 2 :=
    (sq_norm_iteratedGradient_zero_lowerOrder_le w).trans
      ((mul_le_mul hnorm_val hnorm_lap (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  have hsq_w : ‖w‖ ^ 2 ≤ ((1 + 4 * π ^ 2) * ‖F‖) ^ 2 := by
    have hsplit1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w
    have hsplit0 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (Wkp.lowerOrder 1 w)
    rw [show Wkp.lowerOrder 0 (Wkp.lowerOrder 1 w) = Wkp.value 2 w by
      rw [← Wkp.value_zero (Wkp.lowerOrder 0 (Wkp.lowerOrder 1 w)), ← Wkp.value_succ,
        ← Wkp.value_succ]] at hsplit0
    have h1 : ‖Wkp.value 2 w‖ ^ 2 ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_val 2
    have h2 : ‖Wkp.iteratedGradient 1 w‖ ^ 2 ≤ (4 * π ^ 2 * ‖F‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_d2 2
    nlinarith [sq_nonneg π, sq_nonneg ‖F‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_w

end FourierCharacterization

/-! ### Davies–Hinz multidimensional second-order Rellich inequality (`5 ≤ finrank ℝ E`) -/

section DaviesHinzRellich

section WeightDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Regularized inverse-square radial weight `x ↦ (‖x‖ ^ 2 + ε ^ 2)⁻¹`. -/
@[expose] def regInvSqWeight (ε : ℝ) (x : E) : ℝ :=
  (‖x‖ ^ 2 + ε ^ 2)⁻¹

/-- Definitional unfolding of `TauCeti.regInvSqWeight`. -/
theorem regInvSqWeight_def (ε : ℝ) :
    regInvSqWeight (E := E) ε = fun x ↦ (‖x‖ ^ 2 + ε ^ 2)⁻¹ := rfl

/-- Pointwise evaluation formula for `TauCeti.regInvSqWeight`. -/
@[simp, grind =]
theorem regInvSqWeight_apply (ε : ℝ) (x : E) :
    regInvSqWeight ε x = (‖x‖ ^ 2 + ε ^ 2)⁻¹ := rfl

/-- `TauCeti.regInvSqWeight` is pointwise nonnegative. -/
theorem regInvSqWeight_nonneg (ε : ℝ) (x : E) : 0 ≤ regInvSqWeight ε x := by
  rw [regInvSqWeight_apply]; positivity

private lemma regInvSqWeight_eq_regRadialWeight {ε : ℝ} (x : E) :
    regInvSqWeight ε x = regRadialWeight (0 : E) 2 ε x := by
  rw [regInvSqWeight_apply, regRadialWeight_apply, sub_zero,
    show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

end WeightDefs

section SmoothDaviesHinz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `ε ≠ 0`, `TauCeti.regInvSqWeight ε` is smooth on `E`. -/
theorem contDiff_regInvSqWeight {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (regInvSqWeight (E := E) ε) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    ((contDiffAt_id.norm_sq ℝ).add contDiffAt_const).inv (by positivity)

variable [FiniteDimensional ℝ E]

private lemma gradient_regInvSqWeight {ε : ℝ} (hε : ε ≠ 0) :
    ∇ (regInvSqWeight (E := E) ε) = fun x ↦ (-2 : ℝ) • regRadialField (0 : E) 4 ε x := by
  ext x
  have h1 := hasFDerivAt_regRadialWeight (0 : E) 2 hε x
  rw [gradient, show (regInvSqWeight (E := E) ε) = regRadialWeight (0 : E) 2 ε from
    funext regInvSqWeight_eq_regRadialWeight, h1.fderiv, map_smul]
  have hdual : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (x - 0)) = x := by
    apply (InnerProductSpace.toDual ℝ E).injective; ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual, regRadialField_apply, regRadialWeight_apply, sub_zero, smul_smul]
  congr 1; rw [show (-2 : ℝ) / 2 - 1 = (-4 : ℝ) / 2 by norm_num]

private lemma laplacian_regInvSqWeight {ε : ℝ} (hε : ε ≠ 0) (x : E) :
    Δ (regInvSqWeight (E := E) ε) x =
      -2 * (((finrank ℝ E : ℝ) - 4) * (regInvSqWeight ε x) ^ 2 +
        4 * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (-3 : ℝ)) := by
  rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
    iteratedGradientChain_zero, gradient_regInvSqWeight hε]
  change LinearMap.trace ℝ E
    (fderiv ℝ ((-2 : ℝ) • regRadialField (0 : E) 4 ε) x : E →ₗ[ℝ] E) = _
  rw [fderiv_const_smul (((contDiff_regRadialField hε).differentiable (by simp)) x) (-2 : ℝ),
    show LinearMap.trace ℝ E (((-2 : ℝ) • fderiv ℝ (regRadialField (0 : E) 4 ε) x : E →L[ℝ] E) :
      E →ₗ[ℝ] E) =
      -2 * LinearMap.trace ℝ E (fderiv ℝ (regRadialField (0 : E) 4 ε) x : E →ₗ[ℝ] E) by
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul],
    trace_fderiv_regRadialField (0 : E) 4 hε x, regRadialWeight_apply, sub_zero]
  have hs : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  rw [regInvSqWeight_apply, show (-4 : ℝ) / 2 = -(2 : ℕ) by norm_num, Real.rpow_neg hs.le,
    Real.rpow_natCast, inv_pow, show (-(2 : ℕ) : ℝ) - 1 = -3 by norm_num]

variable [MeasurableSpace E]

omit [MeasurableSpace E] in
private lemma hasCompactSupport_gradient_testFunction (φ : 𝓓((⊤ : Opens E), ℝ)) :
    HasCompactSupport (∇ (φ : E → ℝ)) :=
  .of_support_subset_isCompact (φ.hasCompactSupport.fderiv ℝ) fun x hx ↦ by
    by_contra hnx
    have h0 : fderiv ℝ (φ : E → ℝ) x = 0 := (notMem_tsupport_iff_eventuallyEq.1 hnx).eq_of_nhds
    exact hx (by simp [gradient, h0])

variable [BorelSpace E]

private lemma reg_green_identity_testFunction {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    2 * ((finrank ℝ E : ℝ) - 4) * (∫ x, (φ : E → ℝ) x ^ 2 * regInvSqWeight ε x ^ 2) +
        2 * (∫ x, regInvSqWeight ε x * ‖∇ (φ : E → ℝ) x‖ ^ 2) ≤
      -2 * ∫ x, (φ : E → ℝ) x * regInvSqWeight ε x * Δ (φ : E → ℝ) x := by
  let w : E → ℝ := regInvSqWeight ε
  let u : E → ℝ := (φ : E → ℝ)
  have hw_cont : Continuous w := (contDiff_regInvSqWeight hε.ne').continuous
  have hw_c2 : ContDiff ℝ 2 w := (contDiff_regInvSqWeight hε.ne').of_le (by simp)
  have hu_c2 : ContDiff ℝ 2 u := φ.contDiff.of_le (by simp)
  have hgrad_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_c2.continuous_fderiv (by norm_num))
  have hu2_supp : HasCompactSupport (fun x ↦ u x ^ 2) :=
    φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  let φ₂ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ u x ^ 2, φ.contDiff.pow 2, hu2_supp, fun _ _ ↦ trivial⟩
  have hφ₂_coe : (φ₂ : E → ℝ) = fun y ↦ u y ^ 2 := rfl
  have hgreen := hw_c2.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := volume) φ₂
  have hleib_u2 (x : E) : Δ (φ₂ : E → ℝ) x = 2 * u x * Δ u x + 2 * ‖∇ u x‖ ^ 2 := by
    have h1 := (hu_c2.contDiffAt (x := x)).laplacian_fun_mul (hu_c2.contDiffAt (x := x))
    rw [hφ₂_coe, show (fun y ↦ u y ^ 2) = fun y ↦ u y * u y from funext fun y ↦ sq (u y), h1,
      real_inner_self_eq_norm_sq]; ring
  have hint_uwlap : Integrable (fun x ↦ u x * w x * Δ u x) volume :=
    ((φ.continuous.mul hw_cont).mul hu_c2.continuous_laplacian).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right.mul_right
  have hint_wgrad : Integrable (fun x ↦ w x * ‖∇ u x‖ ^ 2) volume :=
    (hw_cont.mul (hgrad_cont.norm.pow 2)).integrable_of_hasCompactSupport
      (((hasCompactSupport_gradient_testFunction φ).norm.comp_left (zero_pow two_ne_zero)).mul_left)
  have hint_u2lapw : Integrable (fun x ↦ u x ^ 2 * Δ w x) volume :=
    ((φ.continuous.pow 2).mul hw_c2.continuous_laplacian).integrable_of_hasCompactSupport
      hu2_supp.mul_right
  have hint_u2w2 : Integrable (fun x ↦ u x ^ 2 * w x ^ 2) volume :=
    ((φ.continuous.pow 2).mul (hw_cont.pow 2)).integrable_of_hasCompactSupport hu2_supp.mul_right
  have hgreen_eq :
      -(∫ x, u x ^ 2 * Δ w x) + 2 * (∫ x, w x * ‖∇ u x‖ ^ 2) = -2 * ∫ x, u x * w x * Δ u x := by
    have hL : ∫ x, Δ (φ₂ : E → ℝ) x • w x =
        2 * (∫ x, u x * w x * Δ u x) + 2 * (∫ x, w x * ‖∇ u x‖ ^ 2) := by
      have heq : (fun x ↦ Δ (φ₂ : E → ℝ) x • w x) =
          fun x ↦ 2 * (u x * w x * Δ u x) + 2 * (w x * ‖∇ u x‖ ^ 2) := by
        ext x; rw [smul_eq_mul, hleib_u2 x]; ring
      rw [heq, integral_add (hint_uwlap.const_mul 2) (hint_wgrad.const_mul 2),
        integral_const_mul, integral_const_mul]
    have hR : ∫ x, (φ₂ : E → ℝ) x • Δ w x = ∫ x, u x ^ 2 * Δ w x :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hφ₂_coe, smul_eq_mul])
    rw [hL, hR] at hgreen; linear_combination hgreen
  have hneg_lapw_ge :
      2 * ((finrank ℝ E : ℝ) - 4) * (∫ x, u x ^ 2 * w x ^ 2) ≤ -(∫ x, u x ^ 2 * Δ w x) := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (hint_u2w2.const_mul _) hint_u2lapw.neg fun x ↦ ?_
    dsimp only; rw [laplacian_regInvSqWeight hε.ne' x]
    linarith [show 0 ≤ u x ^ 2 * (8 * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ (-3 : ℝ)) by positivity]
  linarith

private lemma reg_weighted_hardy_testFunction (hn : 5 ≤ finrank ℝ E) {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (((finrank ℝ E : ℝ) - 4) ^ 2 / 4) * ∫ x, (φ : E → ℝ) x ^ 2 * regInvSqWeight ε x ^ 2 ≤
      ∫ x, regInvSqWeight ε x * ‖∇ (φ : E → ℝ) x‖ ^ 2 := by
  have hn5 : (5 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  let w : E → ℝ := regInvSqWeight ε
  let u : E → ℝ := (φ : E → ℝ)
  have hw_cont : Continuous w := (contDiff_regInvSqWeight hε.ne').continuous
  have hu_c2 : ContDiff ℝ 2 u := φ.contDiff.of_le (by simp)
  have hgrad_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_c2.continuous_fderiv (by norm_num))
  have hu2_supp : HasCompactSupport (fun x ↦ u x ^ 2) :=
    φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  have hint_wgrad : Integrable (fun x ↦ w x * ‖∇ u x‖ ^ 2) volume :=
    (hw_cont.mul (hgrad_cont.norm.pow 2)).integrable_of_hasCompactSupport
      (((hasCompactSupport_gradient_testFunction φ).norm.comp_left (zero_pow two_ne_zero)).mul_left)
  have hint_u2w2 : Integrable (fun x ↦ u x ^ 2 * w x ^ 2) volume :=
    ((φ.continuous.pow 2).mul (hw_cont.pow 2)).integrable_of_hasCompactSupport hu2_supp.mul_right
  let V : E → E := regRadialField (0 : E) 4 ε
  have hV_c1 : ContDiff ℝ 1 V := (contDiff_regRadialField hε.ne').of_le (by simp)
  let W : E → E := fun x ↦ (u x ^ 2) • V x
  have hW_c1 : ContDiff ℝ 1 W := ((hu_c2.of_le (by simp)).pow 2).smul hV_c1
  have hdiv_zero := integral_trace_fderiv_eq_zero (mu := volume) hW_c1 hu2_supp.smul_right
  have hleib_W (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
        u x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) +
          2 * u x * ⟪∇ u x, V x⟫_ℝ := by
    have hdu2 : HasFDerivAt (fun y ↦ u y ^ 2) ((2 * u x) • fderiv ℝ u x) x := by
      refine ((hu_c2.differentiable (by norm_num) x).hasFDerivAt.pow 2).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    rw [show W = fun y ↦ (u y ^ 2) • V y from rfl,
      trace_fderiv_smul hdu2.differentiableAt (hV_c1.differentiable one_ne_zero x), hdu2.fderiv]
    simp only [smul_apply, smul_eq_mul, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  have htrV_cont : Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) := by
    simpa [Function.comp_def] using
      (traceCLM ℝ E).continuous.comp (hV_c1.continuous_fderiv one_ne_zero)
  have hint_W1 : Integrable (fun x ↦ u x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E))
      volume :=
    ((φ.continuous.pow 2).mul htrV_cont).integrable_of_hasCompactSupport hu2_supp.mul_right
  have hint_W2 : Integrable (fun x ↦ 2 * u x * ⟪∇ u x, V x⟫_ℝ) volume :=
    ((continuous_const.mul φ.continuous).mul
      (hgrad_cont.inner hV_c1.continuous)).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
        by_contra hnx
        have hu0 : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnx
        exact hx (by dsimp; rw [hu0]; ring))
  simp_rw [hleib_W] at hdiv_zero
  rw [integral_add hint_W1 hint_W2] at hdiv_zero
  have hV_eq (x : E) : V x = w x ^ 2 • x := by
    have hs : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
    dsimp only [V, w]
    rw [regRadialField_apply, regRadialWeight_apply, sub_zero, regInvSqWeight_apply,
      show (-4 : ℝ) / 2 = -(2 : ℕ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast, inv_pow]
  have hip_le :
      ∫ x, 2 * u x * ⟪∇ u x, V x⟫_ℝ ≤ -((finrank ℝ E : ℝ) - 4) * ∫ x, u x ^ 2 * w x ^ 2 := by
    have h1 : ((finrank ℝ E : ℝ) - 4) * ∫ x, u x ^ 2 * w x ^ 2 ≤
        ∫ x, u x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) := by
      rw [← integral_const_mul]
      refine integral_mono (hint_u2w2.const_mul _) hint_W1 fun x ↦ ?_
      have hs : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
      dsimp only [V, w]
      rw [trace_fderiv_regRadialField (0 : E) 4 hε.ne' x, regRadialWeight_apply, sub_zero,
        show (-4 : ℝ) / 2 = -(2 : ℕ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast,
        regInvSqWeight_apply, inv_pow]
      linarith [show 0 ≤ u x ^ 2 * (4 * ε ^ 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((-4 : ℝ) / 2 - 1)) by
        positivity]
    linarith
  set lam : ℝ := ((finrank ℝ E : ℝ) - 4) / 2
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hint_u2w3x2 : Integrable (fun x ↦ u x ^ 2 * w x ^ 3 * ‖x‖ ^ 2) volume :=
    (((φ.continuous.pow 2).mul (hw_cont.pow 3)).mul
      (continuous_norm.pow 2)).integrable_of_hasCompactSupport (hu2_supp.mul_right.mul_right)
  have hexpand :
      (fun x ↦ w x * ‖∇ u x + (lam * u x * w x) • x‖ ^ 2) =
        fun x ↦ w x * ‖∇ u x‖ ^ 2 + lam * (2 * u x * ⟪∇ u x, V x⟫_ℝ) +
          lam ^ 2 * (u x ^ 2 * w x ^ 3 * ‖x‖ ^ 2) := by
    ext x; rw [norm_add_sq_real, hV_eq x, inner_smul_right, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h0le : 0 ≤ ∫ x, w x * ‖∇ u x + (lam * u x * w x) • x‖ ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (regInvSqWeight_nonneg ε x) (sq_nonneg _)
  rw [hexpand, integral_add
      (f := fun x ↦ w x * ‖∇ u x‖ ^ 2 + lam * (2 * u x * ⟪∇ u x, V x⟫_ℝ))
      (g := fun x ↦ lam ^ 2 * (u x ^ 2 * w x ^ 3 * ‖x‖ ^ 2))
      (hint_wgrad.add (hint_W2.const_mul lam)) (hint_u2w3x2.const_mul (lam ^ 2)),
    integral_add (f := fun x ↦ w x * ‖∇ u x‖ ^ 2) (g := fun x ↦ lam * (2 * u x * ⟪∇ u x, V x⟫_ℝ))
      hint_wgrad (hint_W2.const_mul lam),
    integral_const_mul, integral_const_mul] at h0le
  have hle_x2 : ∫ x, u x ^ 2 * w x ^ 3 * ‖x‖ ^ 2 ≤ ∫ x, u x ^ 2 * w x ^ 2 :=
    integral_mono hint_u2w3x2 hint_u2w2 fun x ↦ by
      have hwx : w x * ‖x‖ ^ 2 ≤ 1 := by
        dsimp only [w]; rw [regInvSqWeight_apply, inv_mul_le_one₀ (by positivity)]
        linarith [sq_nonneg ε]
      calc u x ^ 2 * w x ^ 3 * ‖x‖ ^ 2 = (u x ^ 2 * w x ^ 2) * (w x * ‖x‖ ^ 2) := by ring
        _ ≤ (u x ^ 2 * w x ^ 2) * 1 := mul_le_mul_of_nonneg_left hwx (by positivity)
        _ = u x ^ 2 * w x ^ 2 := mul_one _
  have h1 := mul_le_mul_of_nonneg_left hip_le hlam0
  have h2 := mul_le_mul_of_nonneg_left hle_x2 (sq_nonneg lam)
  have hid : lam * (-((finrank ℝ E : ℝ) - 4) * ∫ x, φ x ^ 2 * regInvSqWeight ε x ^ 2) +
      lam ^ 2 * ∫ x, φ x ^ 2 * regInvSqWeight ε x ^ 2 =
      -(((finrank ℝ E : ℝ) - 4) ^ 2 / 4 * ∫ x, φ x ^ 2 * regInvSqWeight ε x ^ 2) := by
    dsimp [lam]; ring
  dsimp only [u, w] at h0le h1 h2
  linarith

/-- **Regularized Davies–Hinz second-order Rellich inequality on test functions**: for `5 ≤ dim E`,
`0 < ε`, and any `φ : 𝓓((⊤ : Opens E), ℝ)`,
`∫ x, (φ x) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤ (16 / (n ^ 2 * (n - 4) ^ 2)) * ∫ x, (Δ φ x) ^ 2`. -/
theorem integral_regInvSqWeight_sq_mul_testFunction_le (hn : 5 ≤ finrank ℝ E) {ε : ℝ}
    (hε : 0 < ε) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤
      (16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)) *
        ∫ x, (Δ (φ : E → ℝ) x) ^ 2 := by
  have hn5 : (5 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn4 : 0 < n - 4 := by linarith
  have hn0 : 0 < n := by linarith
  let w : E → ℝ := regInvSqWeight ε
  let u : E → ℝ := (φ : E → ℝ)
  have hw_cont : Continuous w := (contDiff_regInvSqWeight hε.ne').continuous
  have hlap_cont : Continuous (Δ u) := (φ.contDiff.of_le (by simp)).continuous_laplacian
  let I : ℝ := ∫ x, u x ^ 2 * w x ^ 2
  let J : ℝ := ∫ x, (Δ u x) ^ 2
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ by positivity
  have hgr : 2 * (n - 4) * I + 2 * (∫ x, w x * ‖∇ u x‖ ^ 2) ≤ -2 * ∫ x, u x * w x * Δ u x :=
    reg_green_identity_testFunction hε φ
  have hha : ((n - 4) ^ 2 / 4) * I ≤ ∫ x, w x * ‖∇ u x‖ ^ 2 :=
    reg_weighted_hardy_testFunction hn hε φ
  have hcomb : (n * (n - 4) / 2) * I ≤ -2 * ∫ x, u x * w x * Δ u x := by
    have hid : n * (n - 4) / 2 = 2 * (n - 4) + 2 * ((n - 4) ^ 2 / 4) := by ring
    rw [hid, add_mul]; linarith [mul_le_mul_of_nonneg_left hha zero_le_two]
  have hmem_uw : MemLp (fun x ↦ u x * w x) 2 volume :=
    (φ.continuous.mul hw_cont).memLp_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have hmem_lap : MemLp (Δ u) 2 volume :=
    hlap_cont.memLp_of_hasCompactSupport φ.hasCompactSupport.laplacian
  have hcs : -∫ x, u x * w x * Δ u x ≤ ‖hmem_uw.toLp _‖ * ‖hmem_lap.toLp _‖ := by
    have hip : ∫ x, u x * w x * Δ u x = ⟪hmem_uw.toLp _, hmem_lap.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (by
        filter_upwards [hmem_uw.coeFn_toLp, hmem_lap.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, real_inner_comm]; simp [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hip]; exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hnorm_uw : ‖hmem_uw.toLp _‖ ^ 2 = I := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem_uw.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]; ring)
  have hnorm_lap : ‖hmem_lap.toLp _‖ ^ 2 = J := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem_lap.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
  have hsq : ((n * (n - 4) / 4) * I) ^ 2 ≤ I * J := by
    have hsq_step : (n * (n - 4) / 4) * I ≤ ‖hmem_uw.toLp _‖ * ‖hmem_lap.toLp _‖ := by linarith
    calc ((n * (n - 4) / 4) * I) ^ 2 ≤ (‖hmem_uw.toLp _‖ * ‖hmem_lap.toLp _‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) hI0) hsq_step 2
      _ = I * J := by rw [mul_pow, hnorm_uw, hnorm_lap]
  have heq_int : (∫ x, (φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) = I :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only [u, w, regInvSqWeight_apply]; rw [div_eq_mul_inv, inv_pow])
  rw [heq_int]
  rcases eq_or_lt_of_le hI0 with hI_zero | hI_pos
  · rw [← hI_zero]; positivity
  · have hmul : (n ^ 2 * (n - 4) ^ 2 / 16) * I ≤ J := le_of_mul_le_mul_right (by
      calc (n ^ 2 * (n - 4) ^ 2 / 16) * I * I = ((n * (n - 4) / 4) * I) ^ 2 := by ring
        _ ≤ I * J := hsq
        _ = J * I := mul_comm I J) hI_pos
    calc I = (16 / (n ^ 2 * (n - 4) ^ 2)) * ((n ^ 2 * (n - 4) ^ 2 / 16) * I) := by
          field_simp [hn0.ne', hn4.ne']
      _ ≤ (16 / (n ^ 2 * (n - 4) ^ 2)) * J := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- **Davies–Hinz second-order Rellich inequality on test functions**: for `5 ≤ finrank ℝ E`
and `φ : 𝓓((⊤ : Opens E), ℝ)`, passing `ε → 0⁺` via Fatou gives
`∫ x, (φ x) ^ 2 / ‖x‖ ^ 4 ≤ (16 / (n ^ 2 * (n - 4) ^ 2)) * ∫ x, (Δ φ x) ^ 2`. -/
theorem integral_testFunction_sq_div_norm_pow_four_le (hn : 5 ≤ finrank ℝ E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ (φ : E → ℝ) x ^ 2 / ‖x‖ ^ 4) volume ∧
      ∫ x, (φ : E → ℝ) x ^ 2 / ‖x‖ ^ 4 ≤
        (16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)) *
          ∫ x, (Δ (φ : E → ℝ) x) ^ 2 := by
  have hnpos : 0 < finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hnull : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  let εseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hεpos (k : ℕ) : 0 < εseq k := by dsimp [εseq]; positivity
  have hεlim : Tendsto εseq atTop (𝓝 0) := by
    simpa [εseq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F : ℕ → E → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + εseq k ^ 2) ^ 2)
  let G : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((φ : E → ℝ) x ^ 2 / ‖x‖ ^ 4)
  have hcont (k : ℕ) : Continuous (fun x ↦ (φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + εseq k ^ 2) ^ 2) :=
    (φ.continuous.pow 2).div (((continuous_norm.pow 2).add continuous_const).pow 2)
      fun x ↦ by have := hεpos k; positivity
  have hlim_ae : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun k ↦ F k x) atTop (𝓝 (G x)) := by
    filter_upwards [hnull] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have ht : Tendsto (fun k ↦ (φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + εseq k ^ 2) ^ 2) atTop
        (𝓝 ((φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + 0 ^ 2) ^ 2)) :=
      (tendsto_const_nhds (x := (φ : E → ℝ) x ^ 2)).div
        (((tendsto_const_nhds (x := ‖x‖ ^ 2)).add (hεlim.pow 2)).pow 2) (by positivity)
    rw [show (φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + 0 ^ 2) ^ 2 = (φ : E → ℝ) x ^ 2 / ‖x‖ ^ 4 by
      ring_nf] at ht
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hF_bound (k : ℕ) :
      ∫⁻ x, F k x ≤ ENNReal.ofReal ((16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)) *
        ∫ x, (Δ (φ : E → ℝ) x) ^ 2) := by
    have hint_k : Integrable (fun x ↦ (φ : E → ℝ) x ^ 2 / (‖x‖ ^ 2 + εseq k ^ 2) ^ 2) volume :=
      (hcont k).integrable_of_hasCompactSupport
        (.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
          by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (integral_regInvSqWeight_sq_mul_testFunction_le hn (hεpos k) φ)
  have hfatou :
      ∫⁻ x, G x ≤ ENNReal.ofReal ((16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)) *
        ∫ x, (Δ (φ : E → ℝ) x) ^ 2) :=
    calc ∫⁻ x, G x = ∫⁻ x, atTop.liminf (fun k ↦ F k x) :=
          lintegral_congr_ae (hlim_ae.mono fun x hx ↦ hx.liminf_eq.symm)
      _ ≤ atTop.liminf (fun k ↦ ∫⁻ x, F k x) :=
          lintegral_liminf_le' fun k ↦ (ENNReal.continuous_ofReal.comp (hcont k)).aemeasurable
      _ ≤ _ := (liminf_le_liminf (.of_forall hF_bound)).trans_eq (Filter.liminf_const _)
  have hint_g : Integrable (fun x ↦ (φ : E → ℝ) x ^ 2 / ‖x‖ ^ 4) volume := by
    refine ⟨((φ.continuous.pow 2).aestronglyMeasurable.mul
      ((continuous_norm.pow 4).measurable.inv.aestronglyMeasurable)).congr
      (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm), ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ x, ‖(φ : E → ℝ) x ^ 2 / ‖x‖ ^ 4‖ₑ) = ∫⁻ x, G x from
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (by positivity)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hint_g, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ by positivity)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _))).1 hfatou

end SmoothDaviesHinz

section WkpDaviesHinz

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma exists_testFunction_seq_tendsto_ae_and_laplacian
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens E), ℝ),
      (∀ᵐ x ∂(volume : Measure E),
        Tendsto (fun i ↦ (ψ i : E → ℝ) x) atTop (𝓝 (Wkp.value 2 w x))) ∧
      Tendsto (fun i ↦ ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := (volume : Measure E))
        (p := 2) 2 (ψ i))‖ₑ) atTop (𝓝 ‖Wkp.weakLaplacianCLM w‖ₑ) := by
  have hdense := Wkp.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
    ENNReal.ofNat_ne_top 2
  obtain ⟨useq, huseq_mem, huseq_lim⟩ := mem_closure_iff_seq_limit.1 (hdense w)
  choose φ hφ using huseq_mem
  have hφ_lim : Tendsto (fun k ↦ Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 2) 2
      (φ k)) atTop (𝓝 w) := huseq_lim.congr fun k ↦ (hφ k).symm
  have hval_lim :
      Tendsto (fun k ↦ castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq
        (Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 2) 2 (φ k)))) atTop
        (𝓝 (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq (Wkp.value 2 w))) := by
    have ht := (((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq).continuous.comp
      (Wkp.valueL 2).continuous).tendsto w).comp hφ_lim
    rw [Function.comp_apply, Wkp.valueL_apply] at ht
    exact (ht.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [Wkp.valueL_apply])
  obtain ⟨ns, hns, hae_val⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  refine ⟨fun i ↦ φ (ns i), ?_, ?_⟩
  · have htest (i : ℕ) :
        (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq
          (Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (p := 2) 2
            (φ (ns i)))) : E → ℝ) =ᵐ[volume] (φ (ns i) : E → ℝ) := by
      have hv0 := Wkp.value_ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) 2
        (φ (ns i))
      filter_upwards [ae_eq_volume_of_restrict_top (testFunctionLp_apply_ae
        (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 (φ (ns i)))] with x hx
      rw [coeFn_castLpₗᵢ, hv0, hx]
    filter_upwards [hae_val, ae_all_iff.2 htest] with x hx htx
    rw [coeFn_castLpₗᵢ] at hx; exact hx.congr fun i ↦ htx i
  · exact (((continuous_eNorm.comp (Wkp.weakLaplacianCLM (E := E) (mu := (volume : Measure E))
      (Omega := ⊤) (p := 2)).continuous).tendsto w).comp (hφ_lim.comp hns.tendsto_atTop))

private lemma norm_weakLaplacianCLM_sq_eq (w : Wkp (volume : Measure E) ⊤ 2 2) :
    ‖Wkp.weakLaplacianCLM w‖ ^ 2 = ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
  have h1 : ‖Wkp.weakLaplacianCLM w‖ = ‖castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      volume_restrict_top_eq (Wkp.weakLaplacianCLM w)‖ :=
    ((castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq).norm_map _).symm
  rw [h1, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only
    rw [coeFn_castLpₗᵢ volume_restrict_top_eq (Wkp.weakLaplacianCLM w) x, Real.norm_eq_abs,
      sq_abs])

private lemma lintegral_value_sq_div_norm_pow_four_le (hn : 5 ≤ finrank ℝ E)
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    ∫⁻ x, ENNReal.ofReal ((Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4) ≤ ENNReal.ofReal
      ((16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)) *
        ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2) := by
  obtain ⟨ψ, hae_ψ, hlap_enorm⟩ := exists_testFunction_seq_tendsto_ae_and_laplacian w
  have hlap_lim : Tendsto (fun i ↦ ∫ x, (Δ (ψ i : E → ℝ) x) ^ 2) atTop
      (𝓝 (∫ x, (Wkp.weakLaplacianCLM w x) ^ 2)) := by
    have hnorm_lim : Tendsto (fun i ↦
        ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (ψ i))‖ ^ 2)
        atTop (𝓝 (‖Wkp.weakLaplacianCLM w‖ ^ 2)) := by
      have h1 := ((ENNReal.continuousAt_toReal eNorm_ne_top).tendsto.comp hlap_enorm).pow 2
      exact (h1.congr fun i ↦ by simp only [Function.comp_def, toReal_eNorm]).trans_eq
        (by simp only [toReal_eNorm])
    rw [norm_weakLaplacianCLM_sq_eq w] at hnorm_lim
    refine hnorm_lim.congr fun i ↦ ?_
    rw [norm_weakLaplacianCLM_sq_eq]
    exact integral_congr_ae ((ae_eq_volume_of_restrict_top
      (Wkp.weakLaplacianCLM_ofTestFunctionₗ_ae_eq (mu := (volume : Measure E)) (Omega := ⊤)
        (p := 2) (ψ i))).mono fun x hx ↦ by dsimp only; rw [hx])
  let F : ℕ → E → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal ((ψ i : E → ℝ) x ^ 2 / ‖x‖ ^ 4)
  let G : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4)
  have hF_meas (i : ℕ) : AEMeasurable (F i) volume :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
      ((((ψ i).continuous.pow 2).aestronglyMeasurable.mul
        ((continuous_norm.pow 4).measurable.inv.aestronglyMeasurable)).congr
        (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm))).aemeasurable
  have hlim_G : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun i ↦ F i x) atTop (𝓝 (G x)) :=
    hae_ψ.mono fun _ hx ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx.pow 2).div_const _)
  have hbound (i : ℕ) : ∫⁻ x, F i x ≤ ENNReal.ofReal
      ((16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)) *
        ∫ x, (Δ (ψ i : E → ℝ) x) ^ 2) := by
    have htest := integral_testFunction_sq_div_norm_pow_four_le hn (ψ i)
    rw [← ofReal_integral_eq_lintegral_ofReal htest.1 (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal htest.2
  have hrhs_lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hlap_lim.const_mul (16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)))
  calc ∫⁻ x, G x = ∫⁻ x, atTop.liminf (fun i ↦ F i x) :=
        lintegral_congr_ae (hlim_G.mono fun x hx ↦ hx.liminf_eq.symm)
    _ ≤ atTop.liminf (fun i ↦ ∫⁻ x, F i x) := lintegral_liminf_le' hF_meas
    _ ≤ _ := (liminf_le_liminf (.of_forall hbound)).trans_eq hrhs_lim.liminf_eq

/-- **Integrability of the Rellich weighted square on `W^{2,2}(E)` (`5 ≤ finrank ℝ E`)**:
for every `w : Wkp (volume : Measure E) ⊤ 2 2`, `x ↦ (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4` is
integrable on `E`. -/
theorem Wkp.integrable_value_sq_div_norm_pow_four (hn : 5 ≤ finrank ℝ E)
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    Integrable (fun x ↦ (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4) (volume : Measure E) := by
  have hmeas_val : AEStronglyMeasurable (Wkp.value 2 w : E → ℝ) volume :=
    (Lp.aestronglyMeasurable
      (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top_eq (Wkp.value 2 w))).congr
      (.of_forall fun x ↦ coeFn_castLpₗᵢ volume_restrict_top_eq _ x)
  refine ⟨((hmeas_val.pow 2).mul
    ((continuous_norm.pow 4).measurable.inv.aestronglyMeasurable)).congr
    (.of_forall fun x ↦ (div_eq_mul_inv _ _).symm), ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ x, ‖(Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4‖ₑ) =
      ∫⁻ x, ENNReal.ofReal ((Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4) from
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (by positivity)]
  exact lt_of_le_of_lt (lintegral_value_sq_div_norm_pow_four_le hn w) ENNReal.ofReal_lt_top

/-- **Davies–Hinz multidimensional second-order Rellich inequality on `W^{2,2}(E)`**:
for `5 ≤ finrank ℝ E` and every `w : Wkp (volume : Measure E) ⊤ 2 2`,
`∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤ (16 / (n² (n - 4)²)) * ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2`.
-/
theorem Wkp.integral_value_sq_div_norm_pow_four_le (hn : 5 ≤ finrank ℝ E)
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤
      (16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2)) *
        ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
  have hle := lintegral_value_sq_div_norm_pow_four_le hn w
  rw [← ofReal_integral_eq_lintegral_ofReal (Wkp.integrable_value_sq_div_norm_pow_four hn w)
    (.of_forall fun _ ↦ by positivity)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _))).1 hle

/-- **Existential-constant Davies–Hinz Rellich inequality on `W^{2,2}(E)`**:
for `5 ≤ finrank ℝ E`, there exists `Cstar > 0` depending only on `finrank ℝ E` such that every
`w : Wkp (volume : Measure E) ⊤ 2 2` satisfies
`∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤ Cstar * ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2`. -/
theorem Wkp.exists_const_integral_value_sq_div_norm_pow_four_le (hn : 5 ≤ finrank ℝ E) :
    ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ w : Wkp (volume : Measure E) ⊤ 2 2,
      ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤ Cstar * ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
  have hn5 : (5 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  refine ⟨16 / ((finrank ℝ E : ℝ) ^ 2 * ((finrank ℝ E : ℝ) - 4) ^ 2), ?_,
    fun w ↦ Wkp.integral_value_sq_div_norm_pow_four_le hn w⟩
  have h1 : (0 : ℝ) < (finrank ℝ E : ℝ) := by linarith
  have h2 : (0 : ℝ) < (finrank ℝ E : ℝ) - 4 := by linarith
  positivity

end WkpDaviesHinz

end DaviesHinzRellich

/-! ### Second-order whole-space Sobolev embedding (`5 ≤ finrank ℝ E`) -/

section SecondOrderSobolevEmbedding

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma exists_const_eLpNorm_testFunction_sobolevTwo_le_laplacian (hn : 5 ≤ finrank ℝ E) :
    ∃ Cstar : ℝ, 0 < Cstar ∧
      ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        eLpNorm (φ : E → ℝ)
            (ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 4)))
            ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≤
          ENNReal.ofReal Cstar * eLpNorm (Δ (φ : E → ℝ)) 2 volume := by
  set n : ℕ := finrank ℝ E
  have hn_pos : 0 < finrank ℝ E := by omega
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith
  let p₁ : ℝ≥0 := 2
  let p₂ : ℝ≥0 := ⟨2 * (n : ℝ) / ((n : ℝ) - 2), by positivity⟩
  let p₃ : ℝ≥0 := ⟨2 * (n : ℝ) / ((n : ℝ) - 4), by positivity⟩
  have hp₂ : 1 ≤ p₂ := by
    change (1 : ℝ) ≤ 2 * (n : ℝ) / ((n : ℝ) - 2); rw [one_le_div hn2]; linarith
  have hexp₁ : (p₂ : ℝ)⁻¹ = (p₁ : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
    change (2 * (n : ℝ) / ((n : ℝ) - 2))⁻¹ = (2 : ℝ)⁻¹ - (n : ℝ)⁻¹; field_simp
  have hexp₂ : (p₃ : ℝ)⁻¹ = (p₂ : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
    change (2 * (n : ℝ) / ((n : ℝ) - 4))⁻¹ = (2 * (n : ℝ) / ((n : ℝ) - 2))⁻¹ - (n : ℝ)⁻¹
    field_simp; ring
  let C₁ : ℝ≥0 := SNormLESNormFDerivOfEqConst (E →L[ℝ] ℝ) (volume : Measure E) p₁
  let C₂ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p₂
  refine ⟨max ((C₂ * C₁ : ℝ≥0) : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun φ ↦ ?_⟩
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E)
    ((φ.contDiff.fderiv_right (m := 1) (by simp)).of_le (by simp))
    (φ.hasCompactSupport.fderiv ℝ) (by norm_num [p₁] : 1 ≤ p₁) hn_pos hexp₁
  have h2 := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport hp₂ hn_pos hexp₂
  have hd2_norm : eLpNorm (fderiv ℝ (fderiv ℝ (φ : E → ℝ))) 2 volume =
      eLpNorm (iteratedFDeriv ℝ 2 (φ : E → ℝ)) 2 volume :=
    eLpNorm_congr_norm_ae
      (((φ.contDiff.fderiv_right (m := 1) (by simp)).continuous_fderiv
        one_ne_zero).aestronglyMeasurable)
      ((φ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv])
  let u : 𝓢(E, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hu : (u : E → ℝ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hlap := eLpNorm_iteratedFDeriv_two_le_laplacian u
  rw [hu] at hlap
  have hC_le : (C₂ : ℝ≥0∞) * (C₁ : ℝ≥0∞) ≤ ENNReal.ofReal (max ((C₂ * C₁ : ℝ≥0) : ℝ) 1) := by
    rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  rw [volume_restrict_top_eq, ENNReal.ofReal_eq_coe_nnreal (div_nonneg (by positivity) hn4.le)]
  calc eLpNorm (φ : E → ℝ) p₃ volume ≤ (C₂ : ℝ≥0∞) * eLpNorm (fderiv ℝ (φ : E → ℝ)) p₂ volume := h2
    _ ≤ (C₂ : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * eLpNorm (fderiv ℝ (fderiv ℝ (φ : E → ℝ))) 2 volume) := by
        gcongr; simpa [C₁, p₁] using h1
    _ = ((C₂ : ℝ≥0∞) * (C₁ : ℝ≥0∞)) * eLpNorm (iteratedFDeriv ℝ 2 (φ : E → ℝ)) 2 volume := by
        rw [hd2_norm, mul_assoc]
    _ ≤ ENNReal.ofReal (max ((C₂ * C₁ : ℝ≥0) : ℝ) 1) * eLpNorm (Δ (φ : E → ℝ)) 2 volume :=
        mul_le_mul hC_le hlap bot_le bot_le

/-- **Second-order whole-space Sobolev inequality on `W^{2,2}(E)` (`5 ≤ finrank ℝ E`)**:
there exists `Cstar > 0` depending only on `E` such that every `w : Wkp (volume : Measure E) ⊤ 2 2`
satisfies `‖Wkp.value 2 w‖_{L^{2n/(n-4)}} ≤ ENNReal.ofReal Cstar * ‖Wkp.weakLaplacianCLM w‖ₑ`. -/
theorem Wkp.exists_const_eLpNorm_le_enorm_weakLaplacianCLM (hn : 5 ≤ finrank ℝ E) :
    ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ w : Wkp (volume : Measure E) ⊤ 2 2,
      eLpNorm (Wkp.value 2 w)
          (ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 4)))
          ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≤
        ENNReal.ofReal Cstar * ‖Wkp.weakLaplacianCLM w‖ₑ := by
  obtain ⟨Cstar, hCpos, hCtest⟩ := exists_const_eLpNorm_testFunction_sobolevTwo_le_laplacian hn
  refine ⟨Cstar, hCpos, fun w ↦ ?_⟩
  set q : ℝ≥0∞ := ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 4))
  obtain ⟨ψ, hae_ψ, hlap_enorm⟩ := exists_testFunction_seq_tendsto_ae_and_laplacian w
  have hae_restr : ∀ᵐ x ∂((volume : Measure E).restrict ((⊤ : Opens E) : Set E)),
      Tendsto (fun i ↦ (ψ i : E → ℝ) x) atTop (𝓝 (Wkp.value 2 w x)) := by
    have heq : ae (volume : Measure E) =
        ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rwa [← heq]
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q)
    (fun i ↦ (ψ i).continuous.aestronglyMeasurable) (Wkp.value 2 w)
    (Lp.aestronglyMeasurable _) hae_restr
  have hbound (i : ℕ) :
      eLpNorm (ψ i : E → ℝ) q ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≤
        ENNReal.ofReal Cstar *
          ‖Wkp.weakLaplacianCLM (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (ψ i))‖ₑ := by
    rw [enorm_weakLaplacianCLM_ofTestFunctionₗ (ψ i)]; exact hCtest (ψ i)
  have hlim_rhs := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Cstar)
    hlap_enorm (Or.inr ENNReal.ofReal_ne_top)
  exact hfatou.trans ((liminf_le_liminf (.of_forall hbound)).trans_eq hlim_rhs.liminf_eq)

/-- **Second-order whole-space Sobolev embedding on `W^{2,2}(E)` (`5 ≤ finrank ℝ E`)**:
every `w : Wkp (volume : Measure E) ⊤ 2 2` belongs to `L^{2n/(n-4)}(⊤)`. -/
theorem Wkp.memLp_sobolevTwo_of_five_le (hn : 5 ≤ finrank ℝ E)
    (w : Wkp (volume : Measure E) ⊤ 2 2) :
    MemLp (Wkp.value 2 w)
      (ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 4)))
      ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
  obtain ⟨Cstar, _, hbound⟩ := Wkp.exists_const_eLpNorm_le_enorm_weakLaplacianCLM (E := E) hn
  have hq : ENNReal.ofReal (2 * (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - 4)) ≠ 0 := by
    have hn5 : (5 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    exact ENNReal.ofReal_ne_zero_iff.2 (div_pos (by linarith) (by linarith))
  exact (memLp_iff_eLpNorm_of_ne_zero hq).2
    ((hbound w).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top))

end SecondOrderSobolevEmbedding

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma exists_wkp_of_schwartz {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (u : 𝓢(E, ℝ)) :
    ∃ w : Wkp (volume : Measure E) ⊤ 2 2, (Wkp.value 2 w : E → ℝ) =ᵐ[volume] u := by
  let uℂ : 𝓢(E, ℂ) := u.postcompCLM Complex.ofRealCLM
  have heq : Complex.ofRealCLM.compLp (u.toLp 2 volume) = uℂ.toLp 2 volume := Lp.ext (by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (u.toLp 2 volume),
      u.coeFn_toLp (p := 2) two_ne_zero volume,
      uℂ.coeFn_toLp (p := 2) two_ne_zero volume] with x h1 h2 h3
    rw [h1, Complex.ofRealCLM_apply, h2, h3]; rfl)
  have hmem_sob : TemperedDistribution.MemSobolev ((2 : ℕ) : ℝ) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (u.toLp 2 volume))) := by
    rw [heq, Lp.toTemperedDistribution_toLp_eq]; exact uℂ.memSobolev
  obtain ⟨w, hw⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top 2 (u.toLp 2 volume)).1 hmem_sob
  exact ⟨w, hw.trans (u.coeFn_toLp (p := 2) two_ne_zero volume)⟩

private lemma integral_gaussian_div_norm_pow_four_pos
    {w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 5))) ⊤ 2 2}
    (hwae : (Wkp.value 2 w : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
      fun x ↦ Real.exp (-‖x‖ ^ 2))
    (hint : Integrable (fun x ↦ (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4) volume) :
    0 < ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 := by
  let x₁ : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single (0 : Fin 5) 1
  let B : Set (EuclideanSpace ℝ (Fin 5)) := ball x₁ (1 / 2)
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨x₁, mem_ball_self (by norm_num)⟩).ne'
      measure_ball_lt_top.ne
  let c : ℝ := (Real.exp (-(3 / 2 : ℝ) ^ 2)) ^ 2 / (3 / 2 : ℝ) ^ 4
  have hlow : B.indicator (fun _ ↦ c) ≤ᵐ[volume] fun x ↦ (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 := by
    filter_upwards [hwae] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB, hx]
      have hx1_norm : ‖x₁‖ = 1 := by
        have hsq : ‖x₁‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [x₁]
        exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg x₁])
      have hx_le : ‖x‖ ≤ 3 / 2 := calc
        ‖x‖ ≤ ‖x - x₁‖ + ‖x₁‖ := norm_le_norm_sub_add x x₁
        _ ≤ 1 / 2 + 1 := add_le_add (mem_ball.1 hxB).le hx1_norm.le
        _ = 3 / 2 := by norm_num
      have hx_pos : 0 < ‖x‖ := by
        have hsub : ‖x₁‖ ≤ ‖x₁ - x‖ + ‖x‖ := norm_le_norm_sub_add x₁ x
        rw [norm_sub_rev] at hsub; linarith [mem_ball_iff_norm.1 hxB]
      have hsq : ‖x‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      exact div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (Real.exp_le_exp.2 (by linarith)) 2)
        (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hx_le 4)
    · rw [indicator_of_notMem hxB]; positivity
  have hint_ind : Integrable (B.indicator fun _ : EuclideanSpace ℝ (Fin 5) ↦ c) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hle_int : c * volume.real B ≤ ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 := by
    calc c * volume.real B = ∫ x in B, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ x, B.indicator (fun _ ↦ c) x := (integral_indicator measurableSet_ball).symm
      _ ≤ ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 := integral_mono_ae hint_ind hint hlow
  exact (mul_pos (by positivity) hB_pos).trans_le hle_int

/-- **Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 5)`**:
the 5D Gaussian `x ↦ exp (-‖x‖²)` defines an element `w : Wkp volume ⊤ 2 2` with strictly
positive weighted Rellich integral, weak-Laplacian energy, and `L^{10}` Sobolev norm satisfying
both the Davies–Hinz Rellich inequality and the second-order Sobolev embedding. -/
theorem exists_wkp_fin_five_gaussian_witness :
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 5))) ⊤ 2 2,
      ((Wkp.value 2 w : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp (-‖x‖ ^ 2)) ∧
      0 < (∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4) ∧
      0 < (∫ x, (Wkp.weakLaplacianCLM w x) ^ 2) ∧
      MemLp (Wkp.value 2 w) (ENNReal.ofReal 10)
        ((volume : Measure (EuclideanSpace ℝ (Fin 5))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 5))) : Set (EuclideanSpace ℝ (Fin 5)))) ∧
      (∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4) ≤
        (16 / 25 : ℝ) * ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 5), ℝ) :=
    SchwartzMap.postcompCLM Complex.reCLM
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 5)) (b := 1) (by simp))
  obtain ⟨w, hwae0⟩ := exists_wkp_of_schwartz g
  have hwae : (Wkp.value 2 w : EuclideanSpace ℝ (Fin 5) → ℝ) =ᵐ[volume]
      fun x ↦ Real.exp (-‖x‖ ^ 2) := by
    refine hwae0.trans (.of_forall fun x ↦ ?_)
    rw [show g x = (Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2)).re by
      dsimp only [g]; rw [SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
        SchwartzMap.gaussian_apply]]
    rw [show -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hn5 : 5 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by simp
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5 := by simp
  have hint := Wkp.integrable_value_sq_div_norm_pow_four hn5 w
  have hpos_rellich := integral_gaussian_div_norm_pow_four_pos hwae hint
  have hrellich : ∫ x, (Wkp.value 2 w x) ^ 2 / ‖x‖ ^ 4 ≤
      (16 / 25 : ℝ) * ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
    have h := Wkp.integral_value_sq_div_norm_pow_four_le hn5 w
    rw [hdim] at h; norm_num at h; exact h
  have hpos_lap : 0 < ∫ x, (Wkp.weakLaplacianCLM w x) ^ 2 := by
    by_contra hle0; push Not at hle0
    linarith [mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 16 / 25) hle0]
  have hmem10 : MemLp (Wkp.value 2 w) (ENNReal.ofReal 10)
      ((volume : Measure (EuclideanSpace ℝ (Fin 5))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 5))) : Set (EuclideanSpace ℝ (Fin 5)))) := by
    rw [show (10 : ℝ) = 2 * (finrank ℝ (EuclideanSpace ℝ (Fin 5)) : ℝ) /
      ((finrank ℝ (EuclideanSpace ℝ (Fin 5)) : ℝ) - 4) by rw [hdim]; norm_num]
    exact Wkp.memLp_sobolevTwo_of_five_le hn5 w
  exact ⟨w, hwae, hpos_rellich, hpos_lap, hmem10, hrellich⟩

/-- **Negative dimension-sharpness witness on `EuclideanSpace ℝ (Fin 4)`**:
there exists a smooth compactly supported test function `φ` with `φ(0) = 1` whose Rellich
weighted integral `∫⁻ x, ENNReal.ofReal ((φ x) ^ 2 / ‖x‖ ^ 4)` diverges to `⊤`, showing that
`5 ≤ finrank ℝ E` is sharp for the `‖x‖⁻⁴` Rellich inequality. -/
theorem exists_testFunction_fin_four_lintegral_div_norm_pow_four_eq_top :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 4))), ℝ),
      (φ : EuclideanSpace ℝ (Fin 4) → ℝ) 0 = 1 ∧
      ∫⁻ x, ENNReal.ofReal (((φ : EuclideanSpace ℝ (Fin 4) → ℝ) x) ^ 2 / ‖x‖ ^ 4) = ⊤ := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 4))), ℝ) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ _ ↦ trivial⟩
  refine ⟨φ, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), ?_⟩
  have hdiv := setLIntegral_enorm_div_norm_sub_pow_finrank_eq_top
    (E := EuclideanSpace ℝ (Fin 4)) (mu := volume) (Omega := ⊤) (by simp) (x₀ := 0)
    (mem_univ 0) φ (by
      change (χ : EuclideanSpace ℝ (Fin 4) → ℝ) 0 ≠ 0
      rw [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]; exact one_ne_zero)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  rw [hdim, Opens.coe_top, Measure.restrict_univ] at hdiv
  refine top_unique (hdiv.symm.trans_le (lintegral_mono fun x ↦ ?_))
  have h01 : 0 ≤ (φ : EuclideanSpace ℝ (Fin 4) → ℝ) x ∧
      (φ : EuclideanSpace ℝ (Fin 4) → ℝ) x ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
  rw [sub_zero, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_div, div_pow, abs_norm, abs_of_nonneg h01.1]
  have hsq : ((φ : EuclideanSpace ℝ (Fin 4) → ℝ) x) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((φ : EuclideanSpace ℝ (Fin 4) → ℝ) x)])
    (by positivity)

end Witnesses

end TauCeti
