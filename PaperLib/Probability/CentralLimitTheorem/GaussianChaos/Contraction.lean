module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
import TauCeti.RingTheory.Polynomial.Hermite.Rotation

/-!
# Gaussian Hermite Covariance Contraction and Isotropic Spectral Reduction

This module establishes the core `L²` contraction and spectral reduction tools used in the proof
of Arcones's multivariate Gaussian chaos central limit theorem (Arcones 1994, Lemma 1):

* Bivariate Hermite correlation `𝔼[H_m(X) H_n(Y)] = δ_{m,n} n! ρ^n` for centered standard
  jointly Gaussian pairs `(X, Y)` with covariance `ρ`.
* Orthogonal invariance of the standard product Gaussian measure `γ_r = N(0, 1)^{\otimes r}`.
* Arcones's rank-`≥ 2` Gaussian covariance contraction inequality via singular value decomposition
  and the multivariate Gaussian Hermite Hilbert basis.
* Isotropic spectral reduction of a (possibly degenerate) centered stationary Gaussian vector
  sequence to a standard product Gaussian sequence of reduced dimension `r`.

## Main declarations

* `PaperLib.ProbabilityTheory.integral_hermite_mul_hermite_of_hasGaussianLaw_std`: bivariate
  Hermite correlation identity for standard jointly Gaussian pairs.
* `PaperLib.ProbabilityTheory.measurePreserving_mulVec_unitary`: orthogonal invariance of the
  standard product Gaussian measure on `Fin r → ℝ`.
* `PaperLib.ProbabilityTheory.abs_integral_mul_le_sum_sq_cov_mul_l2`: Arcones's rank-`≥ 2`
  covariance contraction inequality (Arcones 1994, Lemma 1).
* `PaperLib.ProbabilityTheory.exists_isotropic_reduction`: spectral reduction of a centered
  stationary Gaussian vector sequence to an isotropic one.

## References

* M. A. Arcones, "Limit theorems for nonlinear functionals of a stationary Gaussian sequence of
  vectors", *The Annals of Probability* 22(4) (1994), 2242–2274, Lemma 1.
  DOI: `10.1214/aop/1176988503`.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139084659`.
-/

public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Private Gaussian Measure & Dual Helpers -/

private lemma strongDual_apply_pi_eq_sum {r : ℕ} (L : StrongDual ℝ (Fin r → ℝ)) (x : Fin r → ℝ) :
    L x = ∑ i : Fin r, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma strongDual_apply_prod_eq {L : StrongDual ℝ (ℝ × ℝ)} (p : ℝ × ℝ) :
    L p = L (1, 0) * p.1 + L (0, 1) * p.2 := by
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hp, map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma integral_sq_eq_variance_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) :
    ∫ ω, (X ω) ^ 2 ∂P = Var[X; P] := by
  rw [variance_eq_sub hX, h0]
  simp [sq]

private lemma integral_mul_eq_cov_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, X ω * Y ω ∂P = cov[X, Y; P] := by
  rw [covariance_eq_sub hX hY, hX0, hY0, mul_zero, sub_zero]
  rfl

private lemma cov_sq_le_one_of_var_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hXv : Var[X; P] = 1) (hYv : Var[Y; P] = 1) :
    (cov[X, Y; P]) ^ 2 ≤ 1 := by
  set ρ := cov[X, Y; P]
  have h1 : Integrable (fun ω ↦ (X ω) ^ 2) P := hX.integrable_sq
  have h2 : Integrable (fun ω ↦ (Y ω) ^ 2) P := hY.integrable_sq
  have h3 : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have hnonneg : 0 ≤ ∫ ω, (X ω - ρ * Y ω) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hexp : (fun ω ↦ (X ω - ρ * Y ω) ^ 2) =
      fun ω ↦ ((X ω) ^ 2 + -(2 * ρ) * (X ω * Y ω)) + ρ ^ 2 * (Y ω) ^ 2 :=
    funext fun ω ↦ by ring
  have h13 : Integrable (fun ω ↦ (X ω) ^ 2 + -(2 * ρ) * (X ω * Y ω)) P :=
    h1.add (h3.const_mul _)
  rw [hexp, integral_add h13 (h2.const_mul _),
    integral_add h1 (h3.const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_eq_variance_of_mean_zero hX hX0,
    integral_sq_eq_variance_of_mean_zero hY hY0,
    integral_mul_eq_cov_of_mean_zero hX hY hX0 hY0, hXv, hYv] at hnonneg
  nlinarith

private lemma charFunDual_pi_gaussianReal {r : ℕ} (L : StrongDual ℝ (Fin r → ℝ)) :
    charFunDual (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) L =
      Complex.exp (-(1 / 2 : ℂ) * ∑ i : Fin r, ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2) := by
  rw [charFunDual_apply]
  have hexp : (fun x : Fin r → ℝ ↦ Complex.exp ((L x : ℝ) * Complex.I)) =
      fun x ↦ ∏ i : Fin r, Complex.exp (((L (Pi.single i 1) * x i : ℝ) : ℂ) * Complex.I) := by
    ext x
    rw [strongDual_apply_pi_eq_sum L x, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hexp, integral_fintype_prod_eq_prod
    (f := fun (i : Fin r) (t : ℝ) ↦ Complex.exp (((L (Pi.single i 1) * t : ℝ) : ℂ) * Complex.I))]
  have hfactor : ∀ i : Fin r,
      (∫ t : ℝ, Complex.exp (((L (Pi.single i 1) * t : ℝ) : ℂ) * Complex.I)
          ∂(gaussianReal 0 1 : Measure ℝ)) =
        Complex.exp (-(1 / 2 : ℂ) * ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2) := by
    intro i
    have hc := charFun_gaussianReal (μ := 0) (v := 1) (L (Pi.single i 1))
    rw [charFun_apply_real] at hc
    convert hc using 1
    · congr 1; ext t; push_cast; ring
    · simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul]
      congr 1; ring
  simp_rw [hfactor]
  rw [← Complex.exp_sum, ← Finset.mul_sum]

private lemma pi_gaussianReal_eval_mean {r : ℕ} (i : Fin r) :
    ∫ x : Fin r → ℝ, x i ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0 := by
  have hid : IdentDistrib (fun x : Fin r → ℝ ↦ x i) id
      (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) (gaussianReal 0 1) :=
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) i).map_eq,
        Measure.map_id]⟩
  rw [hid.integral_eq]
  exact integral_id_gaussianReal

private lemma pi_gaussianReal_eval_cov {r : ℕ} (i j : Fin r) :
    cov[fun x : Fin r → ℝ ↦ x i, fun x : Fin r → ℝ ↦ x j;
      Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)] = if i = j then 1 else 0 := by
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, covariance_self (measurable_pi_apply i).aemeasurable]
    have hmp : MeasurePreserving (fun x : Fin r → ℝ ↦ x i) γr (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) i
    have hid : IdentDistrib (fun x : Fin r → ℝ ↦ x i) id γr (gaussianReal 0 1) :=
      ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
        rw [hmp.map_eq, Measure.map_id]⟩
    rw [hid.variance_eq, variance_id_gaussianReal]
    simp
  · rw [ite_eq_right hij]
    have hind : iIndepFun (fun (k : Fin r) (x : Fin r → ℝ) ↦ x k) γr :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hmem : ∀ k : Fin r, MemLp (fun x : Fin r → ℝ ↦ x k) 2 γr := fun k ↦
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) k)
    exact (hind.indepFun hij).covariance_eq_zero (hmem i) (hmem j)

private lemma covariance_comp_eq_of_identDistrib {Ω Ω' α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {U : Ω → α} {V : Ω' → α} (hid : IdentDistrib U V P Q)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfV : MemLp (f ∘ V) 2 Q) (hgV : MemLp (g ∘ V) 2 Q) :
    cov[fun ω ↦ f (U ω), fun ω ↦ g (U ω); P] = cov[fun ω' ↦ f (V ω'), fun ω' ↦ g (V ω'); Q] := by
  have hidf : IdentDistrib (fun ω ↦ f (U ω)) (fun ω' ↦ f (V ω')) P Q := hid.comp hf
  have hidg : IdentDistrib (fun ω ↦ g (U ω)) (fun ω' ↦ g (V ω')) P Q := hid.comp hg
  have hidfg : IdentDistrib (fun ω ↦ f (U ω) * g (U ω)) (fun ω' ↦ f (V ω') * g (V ω')) P Q :=
    hid.comp (hf.mul hg)
  have hfV' : MemLp (fun ω' ↦ f (V ω')) 2 Q := hfV
  have hgV' : MemLp (fun ω' ↦ g (V ω')) 2 Q := hgV
  rw [covariance_eq_sub (hidf.memLp_iff.mpr hfV') (hidg.memLp_iff.mpr hgV'),
    covariance_eq_sub hfV' hgV']
  change (∫ ω, f (U ω) * g (U ω) ∂P) - (∫ ω, f (U ω) ∂P) * (∫ ω, g (U ω) ∂P) =
    (∫ ω', f (V ω') * g (V ω') ∂Q) - (∫ ω', f (V ω') ∂Q) * (∫ ω', g (V ω') ∂Q)
  rw [hidfg.integral_eq, hidf.integral_eq, hidg.integral_eq]

private lemma map_eq_pi_gaussianReal_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ℕ} {Z : Ω → Fin r → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i : Fin r, ∫ ω, Z ω i ∂P = 0)
    (hcov : ∀ i j : Fin r, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = if i = j then 1 else 0) :
    P.map Z = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [hZ.charFunDual_map_eq_fun L, charFunDual_pi_gaussianReal L]
  have hLmean : ∫ ω, L (Z ω) ∂P = 0 := by
    have hexp : (fun ω ↦ L (Z ω)) = fun ω ↦ ∑ i : Fin r, L (Pi.single i 1) * Z ω i :=
      funext fun ω ↦ strongDual_apply_pi_eq_sum L (Z ω)
    rw [hexp, integral_finsetSum _ fun i _ ↦ ((hZ.eval i).integrable).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean i, mul_zero]
  have hLvar : Var[fun ω ↦ L (Z ω); P] = ∑ i : Fin r, (L (Pi.single i 1)) ^ 2 := by
    rw [← covariance_self (X := fun ω ↦ L (Z ω))
      (L.continuous.measurable.comp_aemeasurable hZ.aemeasurable)]
    have hexp : (fun ω ↦ L (Z ω)) = ∑ i : Fin r, fun ω ↦ L (Pi.single i 1) * Z ω i := by
      ext ω; rw [Finset.sum_apply, strongDual_apply_pi_eq_sum]
    have hmem : ∀ i : Fin r, MemLp (fun ω ↦ L (Pi.single i 1) * Z ω i) 2 P :=
      fun i ↦ ((hZ.eval i).memLp_two).const_mul _
    rw [hexp, covariance_sum_sum hmem hmem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ j : Fin r, L (Pi.single i 1) * L (Pi.single j 1) * (if i = j then 1 else 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, hcov i j, mul_assoc]
    · simp [sq]
  rw [hLmean, hLvar]
  congr 1
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_sum, Complex.ofReal_pow]
  ring

/-! ### Bivariate Hermite Correlation and Orthogonal Invariance -/

/-- **Bivariate standard Gaussian Hermite correlation**: for a centered jointly Gaussian pair
`(X, Y)` with unit variances and covariance `ρ = cov[X, Y; P]`, the probabilists' Hermite
polynomials satisfy `𝔼[H_m(X) H_n(Y)] = δ_{m,n} n! ρ^n`. -/
theorem integral_hermite_mul_hermite_of_hasGaussianLaw_std
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0)
    (hXv : Var[X; P] = 1) (hYv : Var[Y; P] = 1) (m n : ℕ) :
    ∫ ω, Polynomial.aeval (X ω) (Polynomial.hermite m) *
      Polynomial.aeval (Y ω) (Polynomial.hermite n) ∂P =
      if m = n then (n.factorial : ℝ) * (cov[X, Y; P]) ^ n else 0 := by
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hX : HasGaussianLaw X P := hXY.fst
  have hY : HasGaussianLaw Y P := hXY.snd
  set ρ : ℝ := cov[X, Y; P]
  have hρ_sq : ρ ^ 2 ≤ 1 := cov_sq_le_one_of_var_one hX.memLp_two hY.memLp_two hX0 hY0 hXv hYv
  set s : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hcs : ρ ^ 2 + s ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hρ_sq)]; ring
  let γ : Measure ℝ := gaussianReal 0 1
  let μ : Measure (ℝ × ℝ) := γ.prod γ
  let T : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hT_law : HasGaussianLaw T μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun T
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = μ.map T := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [hXY.charFunDual_map_eq_fun L, hT_law.charFunDual_map_eq_fun L]
    set a := L (1, 0)
    set b := L (0, 1)
    have hLP_eq : (fun ω ↦ L (X ω, Y ω)) = fun ω ↦ a * X ω + b * Y ω :=
      funext fun ω ↦ strongDual_apply_prod_eq (L := L) (X ω, Y ω)
    have hLP_mean : ∫ ω, L (X ω, Y ω) ∂P = 0 := by
      rw [hLP_eq, integral_add (hX.integrable.const_mul a) (hY.integrable.const_mul b),
        integral_const_mul, integral_const_mul, hX0, hY0]; ring
    have hLP_var : Var[fun ω ↦ L (X ω, Y ω); P] = a ^ 2 + 2 * a * b * ρ + b ^ 2 := by
      rw [hLP_eq, variance_fun_add (hX.memLp_two.const_mul a) (hY.memLp_two.const_mul b),
        variance_const_mul, variance_const_mul, covariance_const_mul_left,
        covariance_const_mul_right, hXv, hYv]
      ring
    have hLT_eq : (fun p : ℝ × ℝ ↦ L (T p)) = fun p ↦ (a + b * ρ) * p.1 + (b * s) * p.2 := by
      ext p
      rw [strongDual_apply_prod_eq (L := L) (T p)]
      change a * p.1 + b * (ρ * p.1 + s * p.2) = _
      ring
    have hμ1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ :=
      (IsGaussian.hasGaussianLaw_id (μ := μ)).fst.memLp_two
    have hμ2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ :=
      (IsGaussian.hasGaussianLaw_id (μ := μ)).snd.memLp_two
    have hμ1_int : ∫ p : ℝ × ℝ, p.1 ∂μ = 0 := by
      rw [integral_prod _ (hμ1.integrable one_le_two)]; simp [γ, integral_id_gaussianReal]
    have hμ2_int : ∫ p : ℝ × ℝ, p.2 ∂μ = 0 := by
      rw [integral_prod _ (hμ2.integrable one_le_two)]; simp [γ, integral_id_gaussianReal]
    have hμ_cov : cov[Prod.fst, Prod.snd; μ] = 0 := by
      rw [covariance_eq_sub hμ1 hμ2, hμ1_int, hμ2_int, mul_zero, sub_zero]
      change ∫ p : ℝ × ℝ, p.1 * p.2 ∂(γ.prod γ) = 0
      rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
        integral_id_gaussianReal, zero_mul]
    have hμ1_var : Var[Prod.fst; μ] = 1 := by
      have hid : IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) id μ γ :=
        ⟨measurable_fst.aemeasurable, measurable_id.aemeasurable, by
          rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]⟩
      rw [hid.variance_eq, variance_id_gaussianReal]; simp
    have hμ2_var : Var[Prod.snd; μ] = 1 := by
      have hid : IdentDistrib (Prod.snd : ℝ × ℝ → ℝ) id μ γ :=
        ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable, by
          rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]⟩
      rw [hid.variance_eq, variance_id_gaussianReal]; simp
    have hLT_mean : ∫ p, L (T p) ∂μ = 0 := by
      rw [hLT_eq, integral_add ((hμ1.integrable one_le_two).const_mul _)
        ((hμ2.integrable one_le_two).const_mul _),
        integral_const_mul, integral_const_mul, hμ1_int, hμ2_int]; ring
    have hLT_var : Var[fun p ↦ L (T p); μ] = a ^ 2 + 2 * a * b * ρ + b ^ 2 := by
      rw [hLT_eq, variance_fun_add (hμ1.const_mul _) (hμ2.const_mul _),
        variance_const_mul, variance_const_mul, covariance_const_mul_left,
        covariance_const_mul_right, hμ_cov, hμ1_var, hμ2_var]
      linear_combination b ^ 2 * hcs
    rw [hLP_mean, hLT_mean, hLP_var, hLT_var]
  have hid : IdentDistrib (fun ω ↦ (X ω, Y ω)) T P μ :=
    ⟨hXY.aemeasurable, T.continuous.measurable.aemeasurable, hmap⟩
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    Polynomial.aeval p.1 (Polynomial.hermite m) * Polynomial.aeval p.2 (Polynomial.hermite n)
  have hΦ_meas : Measurable Φ :=
    ((Polynomial.hermite m).continuous_aeval.measurable.comp measurable_fst).mul
      ((Polynomial.hermite n).continuous_aeval.measurable.comp measurable_snd)
  have heq : (∫ ω, Polynomial.aeval (X ω) (Polynomial.hermite m) *
      Polynomial.aeval (Y ω) (Polynomial.hermite n) ∂P) =
      ∫ p : ℝ × ℝ, Polynomial.aeval p.1 (Polynomial.hermite m) *
        Polynomial.aeval (ρ * p.1 + s * p.2) (Polynomial.hermite n) ∂μ :=
    (hid.comp hΦ_meas).integral_eq
  rw [heq]
  have hexp : ∀ p : ℝ × ℝ,
      Polynomial.aeval p.1 (Polynomial.hermite m) *
        Polynomial.aeval (ρ * p.1 + s * p.2) (Polynomial.hermite n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ρ ^ (n - k) * s ^ k *
          (Polynomial.aeval p.1 (Polynomial.hermite m) *
            Polynomial.aeval p.1 (Polynomial.hermite (n - k))) *
          Polynomial.aeval p.2 (Polynomial.hermite k) := by
    intro p
    rw [Polynomial.hermite_aeval_mul_add_mul hcs p.1 p.2 n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  have hint_one : ∀ q : ℤ[X], Integrable (fun u : ℝ ↦ Polynomial.aeval u q) γ := by
    intro q
    change Integrable (fun u : ℝ ↦ Polynomial.aeval u q) (gaussianReal 0 1)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    have h := TauCeti.integrable_aeval_mul_gaussian q
    refine (h.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (Eventually.of_forall fun u ↦ ?_)
    simp only [toReal_gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, neg_div]
    ring
  have hint_term : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun p : ℝ × ℝ ↦
        (n.choose k : ℝ) * ρ ^ (n - k) * s ^ k *
          (Polynomial.aeval p.1 (Polynomial.hermite m) *
            Polynomial.aeval p.1 (Polynomial.hermite (n - k))) *
          Polynomial.aeval p.2 (Polynomial.hermite k)) μ := by
    intro k _
    have h1 : Integrable (fun u : ℝ ↦ Polynomial.aeval u (Polynomial.hermite m) *
        Polynomial.aeval u (Polynomial.hermite (n - k))) γ := by
      simpa [map_mul] using hint_one (Polynomial.hermite m * Polynomial.hermite (n - k))
    have h2 : Integrable (fun v : ℝ ↦ Polynomial.aeval v (Polynomial.hermite k)) γ :=
      hint_one (Polynomial.hermite k)
    simpa [mul_assoc] using (h1.mul_prod h2).const_mul ((n.choose k : ℝ) * ρ ^ (n - k) * s ^ k)
  rw [integral_finsetSum _ hint_term]
  have hterm_val : ∀ k ∈ Finset.range (n + 1),
      (∫ p : ℝ × ℝ,
        (n.choose k : ℝ) * ρ ^ (n - k) * s ^ k *
          (Polynomial.aeval p.1 (Polynomial.hermite m) *
            Polynomial.aeval p.1 (Polynomial.hermite (n - k))) *
          Polynomial.aeval p.2 (Polynomial.hermite k) ∂μ) =
        if k = 0 then (if m = n then (n.factorial : ℝ) * ρ ^ n else 0) else 0 := by
    intro k _
    have hrw : (fun p : ℝ × ℝ ↦
        (n.choose k : ℝ) * ρ ^ (n - k) * s ^ k *
          (Polynomial.aeval p.1 (Polynomial.hermite m) *
            Polynomial.aeval p.1 (Polynomial.hermite (n - k))) *
          Polynomial.aeval p.2 (Polynomial.hermite k)) =
        fun p ↦ ((n.choose k : ℝ) * ρ ^ (n - k) * s ^ k) *
          ((Polynomial.aeval p.1 (Polynomial.hermite m) *
            Polynomial.aeval p.1 (Polynomial.hermite (n - k))) *
          Polynomial.aeval p.2 (Polynomial.hermite k)) := by
      ext p; ring
    rw [hrw, integral_const_mul]
    dsimp only [μ]
    rw [integral_prod_mul
      (f := fun u : ℝ ↦ Polynomial.aeval u (Polynomial.hermite m) *
        Polynomial.aeval u (Polynomial.hermite (n - k)))
      (g := fun v : ℝ ↦ Polynomial.aeval v (Polynomial.hermite k))]
    have hv : (∫ v : ℝ, Polynomial.aeval v (Polynomial.hermite k) ∂γ) =
        if 0 = k then 1 else 0 := by
      have h0k := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 k
      simp only [Polynomial.hermite_zero, map_one, one_mul] at h0k
      rw [h0k]
      by_cases hk : 0 = k
      · subst hk; simp
      · simp [hk]
    rw [hv]
    by_cases hk : k = 0
    · subst hk
      simp only [ite_true, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one,
        one_mul]
      rw [TauCeti.integral_hermite_mul_hermite_gaussianReal m n]
      split_ifs <;> ring
    · have hk' : ¬ (0 = k) := Ne.symm hk
      simp [hk, hk']
  rw [Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq']
  simp

/-- **Orthogonal invariance of the standard product Gaussian measure**: every real orthogonal
matrix `O : Matrix.unitaryGroup (Fin r) ℝ` preserves
`Measure.pi (fun _ : Fin r ↦ gaussianReal 0 1)`. -/
theorem measurePreserving_mulVec_unitary {r : ℕ} (O : Matrix.unitaryGroup (Fin r) ℝ) :
    MeasurePreserving (fun x : Fin r → ℝ ↦ O.val.mulVec x)
      (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
      (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  let Oclm : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := (Matrix.toLin' O.val).toContinuousLinearMap
  have hOeq : (fun x : Fin r → ℝ ↦ O.val.mulVec x) = Oclm := rfl
  refine ⟨Oclm.continuous.measurable, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  rw [hOeq, charFunDual_map Oclm, charFunDual_pi_gaussianReal (L.comp Oclm),
    charFunDual_pi_gaussianReal L]
  congr 2
  have hsum : ∑ i : Fin r, (L (O.val.mulVec (Pi.single i 1))) ^ 2 =
      ∑ j : Fin r, (L (Pi.single j 1)) ^ 2 := by
    let a : Fin r → ℝ := fun j ↦ L (Pi.single j 1)
    have hcoeff : ∀ i : Fin r, L (O.val.mulVec (Pi.single i 1)) = (O.valᵀ.mulVec a) i := by
      intro i
      rw [strongDual_apply_pi_eq_sum L]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, a]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp_rw [hcoeff]
    have hOO : O.val * O.valᵀ = 1 := by
      have hmem := O.property.2
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
    have hdot : dotProduct (O.valᵀ.mulVec a) (O.valᵀ.mulVec a) = dotProduct a a := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hOO,
        Matrix.one_mulVec]
    simpa only [dotProduct, sq] using hdot
  exact_mod_cast hsum

/-! ### Arcones Rank-`≥ 2` Covariance Contraction Inequality -/

private lemma hermitePi_fun_eq_one_of_zero {r : ℕ} (x : Fin r → ℝ) :
    (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite 0) /
      Real.sqrt ((0 : ℕ).factorial : ℝ)) = 1 := by
  simp

private lemma hermitePi_fun_eq_coord_of_sum_one {r : ℕ} {α : Fin r → ℕ}
    (hα : ∑ i : Fin r, α i = 1) :
    ∃ i₀ : Fin r, ∀ x : Fin r → ℝ,
      (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
        Real.sqrt ((α i).factorial : ℝ)) = x i₀ := by
  have hex : ∃ i₀ : Fin r, α i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hα
  obtain ⟨i₀, hi₀⟩ := hex
  have h1 : α i₀ = 1 := by
    have hle : α i₀ ≤ 1 := by
      rw [← hα]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  have hrest : ∀ i : Fin r, i ≠ i₀ → α i = 0 := by
    intro i hi
    have hle : α i + α i₀ ≤ ∑ j : Fin r, α j := by
      have hsub : ({i, i₀} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub fun _ _ _ ↦ Nat.zero_le _
      rwa [Finset.sum_pair hi] at hsum_le
    omega
  refine ⟨i₀, fun x ↦ ?_⟩
  rw [Finset.prod_eq_single i₀]
  · simp [h1]
  · intro i _ hi
    simp [hrest i hi]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma hermitePi_repr_eq_zero_of_sum_le_one {r : ℕ}
    {h : (Fin r → ℝ) → ℝ}
    (hh_mem : MemLp h 2 (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)))
    (hh_mean : ∫ x, h x ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0)
    (hh_orth : ∀ i : Fin r,
      ∫ x, h x * x i ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0)
    {α : Fin r → ℕ} (hα : ∑ i : Fin r, α i ≤ 1) :
    (TauCeti.gaussianHermitePiBasis ℝ (Fin r)).repr (hh_mem.toLp h) α = 0 := by
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  rw [TauCeti.gaussianHermitePiBasis_repr_apply]
  have hcongr : ∫ x, (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
      Real.sqrt ((α i).factorial : ℝ)) * (hh_mem.toLp h) x ∂γr =
      ∫ x, (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
        Real.sqrt ((α i).factorial : ℝ)) * h x ∂γr := by
    refine integral_congr_ae ?_
    filter_upwards [hh_mem.coeFn_toLp] with x hx
    rw [hx]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [hcongr]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with h0 | h1
  · have hα0 : ∀ i, α i = 0 := fun i ↦ Nat.eq_zero_of_le_zero <| by
      rw [← h0]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp_rw [hα0, hermitePi_fun_eq_one_of_zero, one_mul]
    exact hh_mean
  · obtain ⟨i₀, hi₀⟩ := hermitePi_fun_eq_coord_of_sum_one h1
    have hmul : (fun x : Fin r → ℝ ↦
        (∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
          Real.sqrt ((α i).factorial : ℝ)) * h x) = fun x ↦ h x * x i₀ := by
      ext x; rw [hi₀ x, mul_comm]
    rw [hmul]
    exact hh_orth i₀

private lemma integral_prod_hermite_eq_of_diag_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} {U V : Ω → Fin r → ℝ}
    (hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU_law : P.map U = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    (hV_law : P.map V = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    {σ : Fin r → ℝ}
    (hdiag : ∀ i j : Fin r,
      cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P] = if i = j then σ i else 0)
    (α β : Fin r → ℕ) :
    ∫ ω, (∏ i : Fin r, Polynomial.aeval (U ω i) (Polynomial.hermite (α i)) /
        Real.sqrt ((α i).factorial : ℝ)) *
      (∏ i : Fin r, Polynomial.aeval (V ω i) (Polynomial.hermite (β i)) /
        Real.sqrt ((β i).factorial : ℝ)) ∂P =
      if α = β then ∏ i : Fin r, (σ i) ^ (α i) else 0 := by
  have : IsProbabilityMeasure P := hUV.isProbabilityMeasure
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  have hmem_eval : ∀ k : Fin r, MemLp (fun x : Fin r → ℝ ↦ x k) 2 γr := fun k ↦
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) k)
  have hU_mean : ∀ i : Fin r, ∫ ω, U ω i ∂P = 0 := fun i ↦ by
    have hid : IdentDistrib (fun ω ↦ U ω i) (fun x : Fin r → ℝ ↦ x i) P γr :=
      ⟨(measurable_pi_apply i).comp_aemeasurable hUV.fst.aemeasurable,
        (measurable_pi_apply i).aemeasurable, by
        change P.map ((fun x : Fin r → ℝ ↦ x i) ∘ U) = γr.map (fun x : Fin r → ℝ ↦ x i)
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          hUV.fst.aemeasurable, hU_law]⟩
    rw [hid.integral_eq, pi_gaussianReal_eval_mean i]
  have hV_mean : ∀ i : Fin r, ∫ ω, V ω i ∂P = 0 := fun i ↦ by
    have hid : IdentDistrib (fun ω ↦ V ω i) (fun x : Fin r → ℝ ↦ x i) P γr :=
      ⟨(measurable_pi_apply i).comp_aemeasurable hUV.snd.aemeasurable,
        (measurable_pi_apply i).aemeasurable, by
        change P.map ((fun x : Fin r → ℝ ↦ x i) ∘ V) = γr.map (fun x : Fin r → ℝ ↦ x i)
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          hUV.snd.aemeasurable, hV_law]⟩
    rw [hid.integral_eq, pi_gaussianReal_eval_mean i]
  have hU_cov : ∀ i j : Fin r,
      cov[fun ω ↦ U ω i, fun ω ↦ U ω j; P] = if i = j then 1 else 0 := fun i j ↦ by
    have hid : IdentDistrib U id P γr :=
      ⟨hUV.fst.aemeasurable, measurable_id.aemeasurable, by rw [hU_law, Measure.map_id]⟩
    have hcov_eq := covariance_comp_eq_of_identDistrib hid
      (measurable_pi_apply i) (measurable_pi_apply j) (hmem_eval i) (hmem_eval j)
    exact hcov_eq.trans (pi_gaussianReal_eval_cov i j)
  have hV_cov : ∀ i j : Fin r,
      cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P] = if i = j then 1 else 0 := fun i j ↦ by
    have hid : IdentDistrib V id P γr :=
      ⟨hUV.snd.aemeasurable, measurable_id.aemeasurable, by rw [hV_law, Measure.map_id]⟩
    have hcov_eq := covariance_comp_eq_of_identDistrib hid
      (measurable_pi_apply i) (measurable_pi_apply j) (hmem_eval i) (hmem_eval j)
    exact hcov_eq.trans (pi_gaussianReal_eval_cov i j)
  -- Independence of the coordinate pairs `(U · i, V · i)` across `i : Fin r`.
  let W : Fin r → Bool → Ω → ℝ := fun i b ω ↦ if b then U ω i else V ω i
  have hgpW : IsGaussianProcess (fun (p : (i : Fin r) × Bool) ω ↦ W p.1 p.2 ω) P := by
    refine ⟨fun I ↦ ?_⟩
    let L : (Fin r → ℝ) × (Fin r → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun uv p := if p.val.2 then uv.1 p.val.1 else uv.2 p.val.1
        map_add' uv₁ uv₂ := by
          ext p; dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; cases p.val.2 <;> rfl
        map_smul' c uv := by
          ext p; dsimp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          cases p.val.2 <;> rfl
        cont := continuous_pi fun p ↦ by
          cases p.val.2
          · exact (continuous_apply p.val.1).comp continuous_snd
          · exact (continuous_apply p.val.1).comp continuous_fst }
    exact hUV.map_fun L
  have hindW : iIndepFun (fun (i : Fin r) ω (b : Bool) ↦ W i b ω) P := by
    refine hgpW.iIndepFun_of_covariance_eq_zero (fun i b ↦ ?_) fun i j hij b₁ b₂ ↦ ?_
    · cases b
      · exact (measurable_pi_apply i).comp_aemeasurable hUV.snd.aemeasurable
      · exact (measurable_pi_apply i).comp_aemeasurable hUV.fst.aemeasurable
    · cases b₁ <;> cases b₂
      · simp [W, hV_cov i j, hij]
      · simp only [W, Bool.false_eq_true, ↓reduceIte]
        rw [covariance_comm]; simp [hdiag j i, Ne.symm hij]
      · simp [W, hdiag i j, hij]
      · simp [W, hU_cov i j, hij]
  let g : Fin r → (Bool → ℝ) → ℝ := fun i z ↦
    (Polynomial.aeval (z true) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
    (Polynomial.aeval (z false) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ))
  have hg_meas : ∀ i : Fin r, Measurable (g i) := fun i ↦
    (((Polynomial.hermite (α i)).continuous_aeval.measurable.comp
        (measurable_pi_apply true : Measurable fun z : Bool → ℝ ↦ z true)).div_const _).mul
    (((Polynomial.hermite (β i)).continuous_aeval.measurable.comp
        (measurable_pi_apply false : Measurable fun z : Bool → ℝ ↦ z false)).div_const _)
  have hW_meas : ∀ i : Fin r, AEMeasurable (fun ω (b : Bool) ↦ W i b ω) P := fun i ↦
    AEMeasurable.of_eval fun b ↦ by
      cases b
      · exact (measurable_pi_apply i).comp_aemeasurable hUV.snd.aemeasurable
      · exact (measurable_pi_apply i).comp_aemeasurable hUV.fst.aemeasurable
  have hprod_eq : (fun ω ↦
      (∏ i : Fin r, Polynomial.aeval (U ω i) (Polynomial.hermite (α i)) /
        Real.sqrt ((α i).factorial : ℝ)) *
      (∏ i : Fin r, Polynomial.aeval (V ω i) (Polynomial.hermite (β i)) /
        Real.sqrt ((β i).factorial : ℝ))) =
      fun ω ↦ ∏ i : Fin r, g i (fun b ↦ W i b ω) := by
    ext ω; rw [← Finset.prod_mul_distrib]; rfl
  rw [hprod_eq, hindW.integral_fun_prod_comp hW_meas fun i ↦ (hg_meas i).aestronglyMeasurable]
  have hfac : ∀ i : Fin r,
      ∫ ω, g i (fun b ↦ W i b ω) ∂P = if α i = β i then (σ i) ^ (α i) else 0 := by
    intro i
    have hpair : HasGaussianLaw (fun ω ↦ (U ω i, V ω i)) P := by
      let L : (Fin r → ℝ) × (Fin r → ℝ) →L[ℝ] ℝ × ℝ :=
        { toFun uv := (uv.1 i, uv.2 i)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      exact hUV.map_fun L
    have hUv : Var[fun ω ↦ U ω i; P] = 1 := by
      rw [← covariance_self (X := fun ω ↦ U ω i)
        ((measurable_pi_apply i).comp_aemeasurable hUV.fst.aemeasurable),
        hU_cov i i, ite_eq_left rfl]
    have hVv : Var[fun ω ↦ V ω i; P] = 1 := by
      rw [← covariance_self (X := fun ω ↦ V ω i)
        ((measurable_pi_apply i).comp_aemeasurable hUV.snd.aemeasurable),
        hV_cov i i, ite_eq_left rfl]
    have hstep := integral_hermite_mul_hermite_of_hasGaussianLaw_std hpair
      (hU_mean i) (hV_mean i) hUv hVv (α i) (β i)
    rw [hdiag i i, ite_eq_left rfl] at hstep
    have hrw : (fun ω ↦ g i (fun b ↦ W i b ω)) =
        fun ω ↦ (Real.sqrt ((α i).factorial : ℝ) * Real.sqrt ((β i).factorial : ℝ))⁻¹ *
          (Polynomial.aeval (U ω i) (Polynomial.hermite (α i)) *
            Polynomial.aeval (V ω i) (Polynomial.hermite (β i))) := by
      ext ω; simp only [g, W, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hrw, integral_const_mul, hstep]
    by_cases hab : α i = β i
    · rw [ite_eq_left hab, ite_eq_left hab, hab]
      have hpos : (0 : ℝ) < ((β i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (β i)
      rw [Real.mul_self_sqrt hpos.le, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    · rw [ite_eq_right hab, ite_eq_right hab, mul_zero]
  simp_rw [hfac]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · rw [ite_eq_right hαβ]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, α i₀ ≠ β i₀ := by
      by_contra hall; push Not at hall; exact hαβ (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- **Arcones's rank-`≥ 2` Gaussian covariance contraction inequality** (Arcones 1994, Lemma 1):
for a centered jointly Gaussian pair `(U, V)` in `ℝ^r × ℝ^r` with standard product Gaussian
marginals `γ_r`, and measurable `h₁, h₂ ∈ L²(γ_r)` with zero mean and orthogonal to every
coordinate function,
`|𝔼[h₁(U) h₂(V)]| ≤ (∑_{i,j} Cov(U_i, V_j)²) ‖h₁‖_{L²(γ_r)} ‖h₂‖_{L²(γ_r)}`. -/
theorem abs_integral_mul_le_sum_sq_cov_mul_l2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ}
    {U V : Ω → Fin r → ℝ}
    (hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU_law : P.map U = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    (hV_law : P.map V = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))
    {h₁ h₂ : (Fin r → ℝ) → ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂)
    (hh₁_mem : MemLp h₁ 2 (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)))
    (hh₂_mem : MemLp h₂ 2 (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)))
    (hh₁_mean : ∫ x, h₁ x ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0)
    (hh₂_mean : ∫ x, h₂ x ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0)
    (hh₁_orth : ∀ i : Fin r,
      ∫ x, h₁ x * x i ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0)
    (hh₂_orth : ∀ i : Fin r,
      ∫ x, h₂ x * x i ∂(Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) = 0) :
    |∫ ω, h₁ (U ω) * h₂ (V ω) ∂P| ≤
      (∑ i : Fin r, ∑ j : Fin r,
        (cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P]) ^ 2) *
      (eLpNorm h₁ 2 (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))).toReal *
      (eLpNorm h₂ 2 (Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ))).toReal := by
  have : IsProbabilityMeasure P := hUV.isProbabilityMeasure
  let γr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hh₁_zero : ∀ x : Fin 0 → ℝ, h₁ x = 0 := by
      intro x
      have hx : h₁ = fun _ ↦ h₁ x := funext fun y ↦ congrArg h₁ (Subsingleton.elim y x)
      rw [hx] at hh₁_mean
      simpa using hh₁_mean
    simp [hh₁_zero]
  have hfin_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  -- SVD of the cross-covariance matrix `R i j = cov[U · i, V · j; P]`.
  let R : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ cov[fun ω ↦ U ω i, fun ω ↦ V ω j; P]
  obtain ⟨O₁, O₂, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary R
  set σ : Fin r → ℝ := fun i ↦ (Matrix.toEuclideanLin R).singularValues i
  have hσ_nonneg : ∀ i : Fin r, 0 ≤ σ i := fun i ↦ LinearMap.singularValues_nonneg _ i
  have hO₁_left : O₁.valᵀ * O₁.val = 1 := by
    have h := O₁.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hO₁_right : O₁.val * O₁.valᵀ = 1 := by
    have h := O₁.property.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hO₂_left : O₂.valᵀ * O₂.val = 1 := by
    have h := O₂.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hO₂_right : O₂.val * O₂.valᵀ = 1 := by
    have h := O₂.property.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  -- Rotate `U` and `V` to decouple coordinate pairs.
  let U' : Ω → Fin r → ℝ := fun ω ↦ O₁.valᵀ.mulVec (U ω)
  let V' : Ω → Fin r → ℝ := fun ω ↦ O₂.val.mulVec (V ω)
  let O₁t : Matrix.unitaryGroup (Fin r) ℝ := ⟨O₁.valᵀ, by
    constructor <;> simp [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hO₁_left, hO₁_right]⟩
  let O₂t : Matrix.unitaryGroup (Fin r) ℝ := ⟨O₂.valᵀ, by
    constructor <;> simp [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hO₂_left, hO₂_right]⟩
  have hU'V' : HasGaussianLaw (fun ω ↦ (U' ω, V' ω)) P := by
    let L : (Fin r → ℝ) × (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin r → ℝ) :=
      ((Matrix.toLin' O₁.valᵀ).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((Matrix.toLin' O₂.val).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _))
    exact hUV.map_fun L
  have hU'_law : P.map U' = γr := by
    have hmp := measurePreserving_mulVec_unitary O₁t
    have hcomp : U' = (fun x : Fin r → ℝ ↦ O₁t.val.mulVec x) ∘ U := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable
      hUV.fst.aemeasurable, hU_law, hmp.map_eq]
  have hV'_law : P.map V' = γr := by
    have hmp := measurePreserving_mulVec_unitary O₂
    have hcomp : V' = (fun x : Fin r → ℝ ↦ O₂.val.mulVec x) ∘ V := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable
      hUV.snd.aemeasurable, hV_law, hmp.map_eq]
  have hdiag : ∀ i j : Fin r,
      cov[fun ω ↦ U' ω i, fun ω ↦ V' ω j; P] = if i = j then σ i else 0 := by
    intro i j
    have hU'i : (fun ω ↦ U' ω i) = ∑ a : Fin r, fun ω ↦ O₁.val a i * U ω a := by
      ext ω; simp [U', Matrix.mulVec, dotProduct, Finset.sum_apply]
    have hV'j : (fun ω ↦ V' ω j) = ∑ b : Fin r, fun ω ↦ O₂.val j b * V ω b := by
      ext ω; simp [V', Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [hU'i, hV'j, covariance_sum_sum
      (fun a ↦ ((hUV.fst.eval a).memLp_two).const_mul _)
      (fun b ↦ ((hUV.snd.eval b).memLp_two).const_mul _)]
    have hmat : (O₁.valᵀ * R * O₂.valᵀ) i j = if i = j then σ i else 0 := by
      have hmul : O₁.valᵀ * R * O₂.valᵀ = Matrix.diagonal σ := by
        rw [hSVD]
        calc O₁.valᵀ * (O₁.val * Matrix.diagonal σ * O₂.val) * O₂.valᵀ
            = (O₁.valᵀ * O₁.val) * Matrix.diagonal σ * (O₂.val * O₂.valᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal σ := by rw [hO₁_left, hO₂_right, Matrix.one_mul, Matrix.mul_one]
      rw [hmul, Matrix.diagonal_apply]
    rw [← hmat, Matrix.mul_apply]
    conv_rhs =>
      arg 2; ext b
      rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, Matrix.transpose_apply,
      Matrix.transpose_apply]
    change O₁.val a i * (O₂.val j b * R a b) = O₁.val a i * R a b * O₂.val j b
    ring
  have hσ_le_one : ∀ i : Fin r, σ i ≤ 1 := by
    intro i
    have hU'i_law : P.map (fun ω ↦ U' ω i) = gaussianReal 0 1 := by
      change P.map ((fun x : Fin r → ℝ ↦ x i) ∘ U') = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
        hU'V'.fst.aemeasurable, hU'_law, (measurePreserving_eval _ i).map_eq]
    have hV'i_law : P.map (fun ω ↦ V' ω i) = gaussianReal 0 1 := by
      change P.map ((fun x : Fin r → ℝ ↦ x i) ∘ V') = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
        hU'V'.snd.aemeasurable, hV'_law, (measurePreserving_eval _ i).map_eq]
    have hidU : IdentDistrib (fun ω ↦ U' ω i) id P (gaussianReal 0 1) :=
      ⟨(measurable_pi_apply i).comp_aemeasurable hU'V'.fst.aemeasurable,
        measurable_id.aemeasurable, by rw [hU'i_law, Measure.map_id]⟩
    have hidV : IdentDistrib (fun ω ↦ V' ω i) id P (gaussianReal 0 1) :=
      ⟨(measurable_pi_apply i).comp_aemeasurable hU'V'.snd.aemeasurable,
        measurable_id.aemeasurable, by rw [hV'i_law, Measure.map_id]⟩
    have hsq := cov_sq_le_one_of_var_one (hU'V'.fst.eval i).memLp_two (hU'V'.snd.eval i).memLp_two
      (by rw [hidU.integral_eq]; exact integral_id_gaussianReal)
      (by rw [hidV.integral_eq]; exact integral_id_gaussianReal)
      (by rw [hidU.variance_eq, variance_id_gaussianReal]; simp)
      (by rw [hidV.variance_eq, variance_id_gaussianReal]; simp)
    rw [hdiag i i, ite_eq_left rfl] at hsq
    nlinarith [hσ_nonneg i]
  have hsum_σ_sq : ∑ i : Fin r, (σ i) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, (R i j) ^ 2 := by
    have hRR : R * Rᵀ = O₁.val * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * O₁.valᵀ := by
      rw [hSVD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc O₁.val * Matrix.diagonal σ * O₂.val * (O₂.valᵀ * (Matrix.diagonal σ * O₁.valᵀ))
          = O₁.val * Matrix.diagonal σ * (O₂.val * O₂.valᵀ) * Matrix.diagonal σ * O₁.valᵀ := by
            simp only [Matrix.mul_assoc]
        _ = O₁.val * (Matrix.diagonal σ * Matrix.diagonal σ) * O₁.valᵀ := by
            rw [hO₂_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = O₁.val * Matrix.diagonal (fun i ↦ (σ i) ^ 2) * O₁.valᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsq_eq : (fun i : Fin r ↦ σ i * σ i) = fun i ↦ (σ i) ^ 2 :=
              funext fun i ↦ (sq (σ i)).symm
            rw [hsq_eq]
    have htr : (R * Rᵀ).trace = (Matrix.diagonal (fun i ↦ (σ i) ^ 2)).trace := by
      rw [hRR, Matrix.trace_mul_cycle, hO₁_left, Matrix.one_mul]
    rw [Matrix.trace_diagonal] at htr
    rw [← htr, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply, sq]
  set ρ : ℝ := Finset.univ.sup' hfin_ne σ
  have hσ_le_ρ : ∀ i : Fin r, σ i ≤ ρ := fun i ↦ Finset.le_sup' σ (Finset.mem_univ i)
  have hρ_nonneg : 0 ≤ ρ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hfin_ne σ
    change 0 ≤ Finset.univ.sup' hfin_ne σ
    rw [hi₀]; exact hσ_nonneg i₀
  have hρ_le_one : ρ ≤ 1 := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hfin_ne σ
    change Finset.univ.sup' hfin_ne σ ≤ 1
    rw [hi₀]; exact hσ_le_one i₀
  have hρ_sq_le : ρ ^ 2 ≤ ∑ i : Fin r, ∑ j : Fin r, (R i j) ^ 2 := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hfin_ne σ
    rw [← hsum_σ_sq]
    change (Finset.univ.sup' hfin_ne σ) ^ 2 ≤ ∑ i : Fin r, (σ i) ^ 2
    rw [hi₀]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (σ i)) (Finset.mem_univ i₀)
  -- Rotated functionals `h₁'`, `h₂'` preserve `L²` norm, mean 0, and first-chaos orthogonality.
  let h₁' : (Fin r → ℝ) → ℝ := fun x ↦ h₁ (O₁.val.mulVec x)
  let h₂' : (Fin r → ℝ) → ℝ := fun x ↦ h₂ (O₂.valᵀ.mulVec x)
  have hmp₁ := measurePreserving_mulVec_unitary O₁
  have hmp₂ := measurePreserving_mulVec_unitary O₂t
  have hid₁ : IdentDistrib (fun x : Fin r → ℝ ↦ O₁.val.mulVec x) id γr γr :=
    ⟨hmp₁.measurable.aemeasurable, measurable_id.aemeasurable, by rw [hmp₁.map_eq, Measure.map_id]⟩
  have hid₂ : IdentDistrib (fun x : Fin r → ℝ ↦ O₂.valᵀ.mulVec x) id γr γr :=
    ⟨hmp₂.measurable.aemeasurable, measurable_id.aemeasurable, by rw [hmp₂.map_eq, Measure.map_id]⟩
  have hh₁'_meas : Measurable h₁' := hh₁_meas.comp hmp₁.measurable
  have hh₂'_meas : Measurable h₂' := hh₂_meas.comp hmp₂.measurable
  have hh₁'_mem : MemLp h₁' 2 γr := hh₁_mem.comp_measurePreserving hmp₁
  have hh₂'_mem : MemLp h₂' 2 γr := hh₂_mem.comp_measurePreserving hmp₂
  have hh₁'_norm : eLpNorm h₁' 2 γr = eLpNorm h₁ 2 γr :=
    eLpNorm_comp_measurePreserving hh₁_meas.aestronglyMeasurable hmp₁
  have hh₂'_norm : eLpNorm h₂' 2 γr = eLpNorm h₂ 2 γr :=
    eLpNorm_comp_measurePreserving hh₂_meas.aestronglyMeasurable hmp₂
  have hh₁'_mean : ∫ x, h₁' x ∂γr = 0 := by
    change ∫ x, (h₁ ∘ fun y ↦ O₁.val.mulVec y) x ∂γr = 0
    rw [(hid₁.comp hh₁_meas).integral_eq]; exact hh₁_mean
  have hh₂'_mean : ∫ x, h₂' x ∂γr = 0 := by
    change ∫ x, (h₂ ∘ fun y ↦ O₂.valᵀ.mulVec y) x ∂γr = 0
    rw [(hid₂.comp hh₂_meas).integral_eq]; exact hh₂_mean
  have hh₁'_orth : ∀ i : Fin r, ∫ x, h₁' x * x i ∂γr = 0 := by
    intro i
    have hcomp : (fun x : Fin r → ℝ ↦ h₁' x * x i) =
        (fun y ↦ h₁ y * (O₁.valᵀ.mulVec y) i) ∘ fun x ↦ O₁.val.mulVec x := by
      ext x; simp only [Function.comp_apply, h₁']
      rw [Matrix.mulVec_mulVec, hO₁_left, Matrix.one_mulVec]
    have hg_meas : Measurable (fun y : Fin r → ℝ ↦ h₁ y * (O₁.valᵀ.mulVec y) i) :=
      hh₁_meas.mul ((measurable_pi_apply i).comp (measurePreserving_mulVec_unitary O₁t).measurable)
    rw [hcomp, (hid₁.comp hg_meas).integral_eq]
    have hexp : (fun y : Fin r → ℝ ↦ h₁ y * (O₁.valᵀ.mulVec y) i) =
        fun y ↦ ∑ j : Fin r, O₁.val j i * (h₁ y * y j) := by
      ext y; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j : Fin r, Integrable (fun y : Fin r → ℝ ↦ O₁.val j i * (h₁ y * y j)) γr :=
      fun j ↦ (hh₁_mem.integrable_mul
        ((IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two.comp_measurePreserving
          (measurePreserving_eval _ j))).const_mul _
    dsimp only [Function.comp_apply, id_eq]
    rw [hexp, integral_finsetSum _ fun j _ ↦ hint j]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hh₁_orth j, mul_zero]
  have hh₂'_orth : ∀ i : Fin r, ∫ x, h₂' x * x i ∂γr = 0 := by
    intro i
    have hcomp : (fun x : Fin r → ℝ ↦ h₂' x * x i) =
        (fun y ↦ h₂ y * (O₂.val.mulVec y) i) ∘ fun x ↦ O₂.valᵀ.mulVec x := by
      ext x; simp only [Function.comp_apply, h₂']
      rw [Matrix.mulVec_mulVec, hO₂_right, Matrix.one_mulVec]
    have hg_meas : Measurable (fun y : Fin r → ℝ ↦ h₂ y * (O₂.val.mulVec y) i) :=
      hh₂_meas.mul ((measurable_pi_apply i).comp (measurePreserving_mulVec_unitary O₂).measurable)
    rw [hcomp, (hid₂.comp hg_meas).integral_eq]
    have hexp : (fun y : Fin r → ℝ ↦ h₂ y * (O₂.val.mulVec y) i) =
        fun y ↦ ∑ j : Fin r, O₂.val i j * (h₂ y * y j) := by
      ext y; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j : Fin r, Integrable (fun y : Fin r → ℝ ↦ O₂.val i j * (h₂ y * y j)) γr :=
      fun j ↦ (hh₂_mem.integrable_mul
        ((IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two.comp_measurePreserving
          (measurePreserving_eval _ j))).const_mul _
    dsimp only [Function.comp_apply, id_eq]
    rw [hexp, integral_finsetSum _ fun j _ ↦ hint j]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hh₂_orth j, mul_zero]
  have hint_eq : ∫ ω, h₁ (U ω) * h₂ (V ω) ∂P = ∫ ω, h₁' (U' ω) * h₂' (V' ω) ∂P := by
    congr 1; ext ω
    simp only [h₁', h₂', U', V', Matrix.mulVec_mulVec, hO₁_right, hO₂_left, Matrix.one_mulVec]
  rw [hint_eq]
  -- Expand `h₁'`, `h₂'` in the multivariate Gaussian Hermite Hilbert basis.
  let b := TauCeti.gaussianHermitePiBasis ℝ (Fin r)
  let f₁ : Lp ℝ 2 γr := hh₁'_mem.toLp h₁'
  let f₂ : Lp ℝ 2 γr := hh₂'_mem.toLp h₂'
  let c₁ : (Fin r → ℕ) → ℝ := fun α ↦ b.repr f₁ α
  let c₂ : (Fin r → ℕ) → ℝ := fun α ↦ b.repr f₂ α
  let Ψ : (Fin r → ℕ) → (Fin r → ℝ) → ℝ := fun α x ↦
    ∏ i : Fin r, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
      Real.sqrt ((α i).factorial : ℝ)
  have hΨ_meas : ∀ α, Measurable (Ψ α) := fun α ↦
    Finset.measurable_prod _ fun i _ ↦
      ((Polynomial.hermite (α i)).continuous_aeval.measurable.comp
        (measurable_pi_apply i : Measurable fun x : Fin r → ℝ ↦ x i)).div_const _
  have hΨ_ae : ∀ α, (b α : (Fin r → ℝ) → ℝ) =ᵐ[γr] Ψ α := fun α ↦ by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin r) α
  let S₁ : Finset (Fin r → ℕ) → (Fin r → ℝ) → ℝ := fun F x ↦ ∑ α ∈ F, c₁ α * Ψ α x
  let S₂ : Finset (Fin r → ℕ) → (Fin r → ℝ) → ℝ := fun F x ↦ ∑ α ∈ F, c₂ α * Ψ α x
  have hS₁_meas : ∀ F, Measurable (S₁ F) := fun F ↦
    Finset.measurable_sum F fun α _ ↦ measurable_const.mul (hΨ_meas α)
  have hS₂_meas : ∀ F, Measurable (S₂ F) := fun F ↦
    Finset.measurable_sum F fun α _ ↦ measurable_const.mul (hΨ_meas α)
  have hS_ae : ∀ (c : (Fin r → ℕ) → ℝ) (F : Finset (Fin r → ℕ)),
      (fun x ↦ ∑ α ∈ F, c α * Ψ α x) =ᵐ[γr]
        ((∑ α ∈ F, c α • b α : Lp ℝ 2 γr) : (Fin r → ℝ) → ℝ) := by
    intro c F
    induction F using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 γr] with x hx
      rw [Finset.sum_empty, Finset.sum_empty, hx]; rfl
    | @insert a s ha ih =>
      have hterm : (fun x ↦ c a * Ψ a x) =ᵐ[γr]
          ((c a • b a : Lp ℝ 2 γr) : (Fin r → ℝ) → ℝ) := by
        filter_upwards [Lp.coeFn_smul (c a) (b a), hΨ_ae a] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • b a) (∑ α ∈ s, c α • b α), hterm, ih]
        with x hadd h1 h2
      rw [Finset.sum_insert ha, hadd, Pi.add_apply, ← h1, ← h2]
  have hS₁_ae : ∀ F : Finset (Fin r → ℕ),
      S₁ F =ᵐ[γr] ((∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr) : (Fin r → ℝ) → ℝ) := hS_ae c₁
  have hS₂_ae : ∀ F : Finset (Fin r → ℕ),
      S₂ F =ᵐ[γr] ((∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) : (Fin r → ℝ) → ℝ) := hS_ae c₂
  -- Helper: pushing `L²(γr)` functions through `U'` and `V'` preserves `MemLp` and `L²` norm.
  have hcompU'_mem : ∀ {φ : (Fin r → ℝ) → ℝ}, Measurable φ → MemLp φ 2 γr →
      MemLp (fun ω ↦ φ (U' ω)) 2 P ∧
        ∫ ω, (φ (U' ω)) ^ 2 ∂P = ∫ x, (φ x) ^ 2 ∂γr := by
    intro φ hφm hφ
    have hid : IdentDistrib (fun ω ↦ φ (U' ω)) φ P γr :=
      ⟨hφm.comp_aemeasurable hU'V'.fst.aemeasurable, hφm.aemeasurable, by
        change P.map (φ ∘ U') = γr.map φ
        rw [← AEMeasurable.map_map_of_aemeasurable hφm.aemeasurable hU'V'.fst.aemeasurable,
          hU'_law]⟩
    exact ⟨hid.memLp_iff.mpr hφ, (hid.comp (measurable_id.pow_const 2)).integral_eq⟩
  have hcompV'_mem : ∀ {φ : (Fin r → ℝ) → ℝ}, Measurable φ → MemLp φ 2 γr →
      MemLp (fun ω ↦ φ (V' ω)) 2 P ∧
        ∫ ω, (φ (V' ω)) ^ 2 ∂P = ∫ x, (φ x) ^ 2 ∂γr := by
    intro φ hφm hφ
    have hid : IdentDistrib (fun ω ↦ φ (V' ω)) φ P γr :=
      ⟨hφm.comp_aemeasurable hU'V'.snd.aemeasurable, hφm.aemeasurable, by
        change P.map (φ ∘ V') = γr.map φ
        rw [← AEMeasurable.map_map_of_aemeasurable hφm.aemeasurable hU'V'.snd.aemeasurable,
          hV'_law]⟩
    exact ⟨hid.memLp_iff.mpr hφ, (hid.comp (measurable_id.pow_const 2)).integral_eq⟩
  have hS₁_mem : ∀ F, MemLp (S₁ F) 2 γr := fun F ↦
    (Lp.memLp (∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr)).ae_eq (hS₁_ae F).symm
  have hS₂_mem : ∀ F, MemLp (S₂ F) 2 γr := fun F ↦
    (Lp.memLp (∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr)).ae_eq (hS₂_ae F).symm
  -- Convergence of `∫ S₁ F (U' ω) * S₂ F (V' ω) ∂P → ∫ h₁' (U' ω) * h₂' (V' ω) ∂P`.
  have htend1 : Tendsto (fun F : Finset (Fin r → ℕ) ↦
      ‖(∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr) - f₁‖) atTop (𝓝 0) := by
    have h' : Tendsto (fun F : Finset (Fin r → ℕ) ↦ ∑ α ∈ F, c₁ α • b α) atTop (𝓝 f₁) :=
      b.hasSum_repr f₁
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp h'
  have htend2 : Tendsto (fun F : Finset (Fin r → ℕ) ↦
      ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) - f₂‖) atTop (𝓝 0) := by
    have h' : Tendsto (fun F : Finset (Fin r → ℕ) ↦ ∑ α ∈ F, c₂ α • b α) atTop (𝓝 f₂) :=
      b.hasSum_repr f₂
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp h'
  have hL2_eq : ∀ {φ : (Fin r → ℝ) → ℝ} (hφ : MemLp φ 2 γr),
      (∫ x, (φ x) ^ 2 ∂γr) = ‖hφ.toLp φ‖ ^ 2 := by
    intro φ hφ
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hint_tendsto : Tendsto (fun F : Finset (Fin r → ℕ) ↦
      |∫ ω, S₁ F (U' ω) * S₂ F (V' ω) ∂P|) atTop
      (𝓝 |∫ ω, h₁' (U' ω) * h₂' (V' ω) ∂P|) := by
    refine Continuous.tendsto continuous_abs _ |>.comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbound : ∀ F : Finset (Fin r → ℕ),
        |(∫ ω, S₁ F (U' ω) * S₂ F (V' ω) ∂P) - (∫ ω, h₁' (U' ω) * h₂' (V' ω) ∂P)| ≤
          ‖(∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr) - f₁‖ * ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr)‖ +
          ‖f₁‖ * ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) - f₂‖ := by
      intro F
      have h1U := hcompU'_mem (hS₁_meas F) (hS₁_mem F)
      have h2V := hcompV'_mem (hS₂_meas F) (hS₂_mem F)
      have hh1U := hcompU'_mem hh₁'_meas hh₁'_mem
      have hh2V := hcompV'_mem hh₂'_meas hh₂'_mem
      have hsub1_mem : MemLp (fun x ↦ S₁ F x - h₁' x) 2 γr := (hS₁_mem F).sub hh₁'_mem
      have hsub2_mem : MemLp (fun x ↦ S₂ F x - h₂' x) 2 γr := (hS₂_mem F).sub hh₂'_mem
      have hdiff1 := hcompU'_mem (φ := fun x ↦ S₁ F x - h₁' x)
        ((hS₁_meas F).sub hh₁'_meas) hsub1_mem
      have hdiff2 := hcompV'_mem (φ := fun x ↦ S₂ F x - h₂' x)
        ((hS₂_meas F).sub hh₂'_meas) hsub2_mem
      have hsplit : (∫ ω, S₁ F (U' ω) * S₂ F (V' ω) ∂P) - (∫ ω, h₁' (U' ω) * h₂' (V' ω) ∂P) =
          (∫ ω, (S₁ F (U' ω) - h₁' (U' ω)) * S₂ F (V' ω) ∂P) +
          (∫ ω, h₁' (U' ω) * (S₂ F (V' ω) - h₂' (V' ω)) ∂P) := by
        have hi1 : Integrable (fun ω ↦ S₁ F (U' ω) * S₂ F (V' ω)) P := h1U.1.integrable_mul h2V.1
        have hi2 : Integrable (fun ω ↦ h₁' (U' ω) * h₂' (V' ω)) P := hh1U.1.integrable_mul hh2V.1
        have hi3 : Integrable (fun ω ↦ (S₁ F (U' ω) - h₁' (U' ω)) * S₂ F (V' ω)) P :=
          hdiff1.1.integrable_mul h2V.1
        have hi4 : Integrable (fun ω ↦ h₁' (U' ω) * (S₂ F (V' ω) - h₂' (V' ω))) P :=
          hh1U.1.integrable_mul hdiff2.1
        rw [← integral_sub hi1 hi2, ← integral_add hi3 hi4]
        congr 1; ext ω; ring
      rw [hsplit]
      have hcs : ∀ {A B : Ω → ℝ}, MemLp A 2 P → MemLp B 2 P →
          |∫ ω, A ω * B ω ∂P| ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂P) := by
        intro A B hA hB
        have hinner := abs_real_inner_le_norm (hA.toLp A) (hB.toLp B)
        have hL : ⟪hA.toLp A, hB.toLp B⟫ = ∫ ω, A ω * B ω ∂P := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with ω hω1 hω2
          rw [hω1, hω2, RCLike.inner_apply, conj_trivial, mul_comm]
        have hNA : ‖hA.toLp A‖ = Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hA.coeFn_toLp] with ω hω
          rw [hω, RCLike.inner_apply, conj_trivial, sq]
        have hNB : ‖hB.toLp B‖ = Real.sqrt (∫ ω, (B ω) ^ 2 ∂P) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hB.coeFn_toLp] with ω hω
          rw [hω, RCLike.inner_apply, conj_trivial, sq]
        rwa [hL, hNA, hNB] at hinner
      have hsub1_lp : hsub1_mem.toLp (fun x ↦ S₁ F x - h₁' x) =
          (∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr) - f₁ := by
        apply Lp.ext
        filter_upwards [hsub1_mem.coeFn_toLp,
          Lp.coeFn_sub (∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr) f₁, hS₁_ae F, hh₁'_mem.coeFn_toLp]
          with x h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, ← h3, h4]
      have hsub2_lp : hsub2_mem.toLp (fun x ↦ S₂ F x - h₂' x) =
          (∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) - f₂ := by
        apply Lp.ext
        filter_upwards [hsub2_mem.coeFn_toLp,
          Lp.coeFn_sub (∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) f₂, hS₂_ae F, hh₂'_mem.coeFn_toLp]
          with x h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, ← h3, h4]
      have hS2_lp : (hS₂_mem F).toLp (S₂ F) = (∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) := by
        apply Lp.ext
        filter_upwards [(hS₂_mem F).coeFn_toLp, hS₂_ae F] with x h1 h2
        rw [h1, h2]
      calc |(∫ ω, (S₁ F (U' ω) - h₁' (U' ω)) * S₂ F (V' ω) ∂P) +
            (∫ ω, h₁' (U' ω) * (S₂ F (V' ω) - h₂' (V' ω)) ∂P)|
          ≤ |∫ ω, (S₁ F (U' ω) - h₁' (U' ω)) * S₂ F (V' ω) ∂P| +
            |∫ ω, h₁' (U' ω) * (S₂ F (V' ω) - h₂' (V' ω)) ∂P| := abs_add_le _ _
        _ ≤ Real.sqrt (∫ ω, (S₁ F (U' ω) - h₁' (U' ω)) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (S₂ F (V' ω)) ^ 2 ∂P) +
            Real.sqrt (∫ ω, (h₁' (U' ω)) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (S₂ F (V' ω) - h₂' (V' ω)) ^ 2 ∂P) :=
            add_le_add (hcs hdiff1.1 h2V.1) (hcs hh1U.1 hdiff2.1)
        _ = ‖(∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr) - f₁‖ * ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr)‖ +
            ‖f₁‖ * ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) - f₂‖ := by
            rw [hdiff1.2, h2V.2, hh1U.2, hdiff2.2,
              hL2_eq hsub1_mem, hL2_eq (hS₂_mem F),
              hL2_eq hh₁'_mem, hL2_eq hsub2_mem,
              hsub1_lp, hsub2_lp, hS2_lp,
              Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
              Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hzero : Tendsto (fun F : Finset (Fin r → ℕ) ↦
        ‖(∑ α ∈ F, c₁ α • b α : Lp ℝ 2 γr) - f₁‖ * ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr)‖ +
        ‖f₁‖ * ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr) - f₂‖) atTop (𝓝 0) := by
      have hnorm2 : Tendsto (fun F : Finset (Fin r → ℕ) ↦
          ‖(∑ α ∈ F, c₂ α • b α : Lp ℝ 2 γr)‖) atTop (𝓝 ‖f₂‖) :=
        (continuous_norm.tendsto f₂).comp (b.hasSum_repr f₂)
      simpa using (htend1.mul hnorm2).add (tendsto_const_nhds.mul htend2)
    obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
    refine ⟨F₀, fun F hF ↦ ?_⟩
    rw [Real.dist_eq]
    have hlt := hF₀ F hF
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (hbound F).trans_lt hlt
  -- Uniform upper bound on each finite partial sum `|∫ S₁ F (U') * S₂ F (V')|`.
  have hpart_le : ∀ F : Finset (Fin r → ℕ),
      |∫ ω, S₁ F (U' ω) * S₂ F (V' ω) ∂P| ≤ ρ ^ 2 * ‖f₁‖ * ‖f₂‖ := by
    intro F
    have hΨU_mem : ∀ α, MemLp (fun ω ↦ Ψ α (U' ω)) 2 P := fun α ↦
      (hcompU'_mem (hΨ_meas α) ((Lp.memLp (b α)).ae_eq (hΨ_ae α))).1
    have hΨV_mem : ∀ β, MemLp (fun ω ↦ Ψ β (V' ω)) 2 P := fun β ↦
      (hcompV'_mem (hΨ_meas β) ((Lp.memLp (b β)).ae_eq (hΨ_ae β))).1
    have hexp_int : ∫ ω, S₁ F (U' ω) * S₂ F (V' ω) ∂P =
        ∑ α ∈ F, c₁ α * c₂ α * ∏ i : Fin r, (σ i) ^ (α i) := by
      have hfun : (fun ω ↦ S₁ F (U' ω) * S₂ F (V' ω)) =
          fun ω ↦ ∑ α ∈ F, ∑ β ∈ F, (c₁ α * c₂ β) * (Ψ α (U' ω) * Ψ β (V' ω)) := by
        ext ω
        dsimp only [S₁, S₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ by ring
      have hint_pair : ∀ α β,
          Integrable (fun ω ↦ (c₁ α * c₂ β) * (Ψ α (U' ω) * Ψ β (V' ω))) P := fun α β ↦
        ((hΨU_mem α).integrable_mul (hΨV_mem β)).const_mul _
      rw [hfun, integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint_pair α β]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [integral_finsetSum _ fun β _ ↦ hint_pair α β]
      have hterm : ∀ β ∈ F,
          ∫ ω, (c₁ α * c₂ β) * (Ψ α (U' ω) * Ψ β (V' ω)) ∂P =
            if α = β then c₁ α * c₂ α * ∏ i : Fin r, (σ i) ^ (α i) else 0 := by
        intro β _
        rw [integral_const_mul,
          integral_prod_hermite_eq_of_diag_cov hU'V' hU'_law hV'_law hdiag α β]
        split_ifs with h
        · subst h; rfl
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq F α]
      simp [hα]
    rw [hexp_int]
    have hterm_le : ∀ α ∈ F,
        |c₁ α * c₂ α * ∏ i : Fin r, (σ i) ^ (α i)| ≤ ρ ^ 2 * (|c₁ α| * |c₂ α|) := by
      intro α _
      by_cases hα : ∑ i : Fin r, α i ≤ 1
      · have hc0 : c₁ α = 0 :=
          hermitePi_repr_eq_zero_of_sum_le_one hh₁'_mem hh₁'_mean hh₁'_orth hα
        simp [hc0]
      · have hα2 : 2 ≤ ∑ i : Fin r, α i := by omega
        have hprod_nonneg : 0 ≤ ∏ i : Fin r, (σ i) ^ (α i) :=
          Finset.prod_nonneg fun i _ ↦ pow_nonneg (hσ_nonneg i) _
        have hprod_mono : ∀ s : Finset (Fin r),
            ∏ i ∈ s, (σ i) ^ (α i) ≤ ∏ i ∈ s, ρ ^ (α i) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (pow_le_pow_left₀ (hσ_nonneg a) (hσ_le_ρ a) _) ih
              (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hσ_nonneg i) _) (pow_nonneg hρ_nonneg _)
        have hprod_le : ∏ i : Fin r, (σ i) ^ (α i) ≤ ρ ^ 2 := calc
          ∏ i : Fin r, (σ i) ^ (α i)
              ≤ ∏ i : Fin r, ρ ^ (α i) := hprod_mono Finset.univ
          _ = ρ ^ (∑ i : Fin r, α i) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_nonneg hρ_le_one hα2
        rw [abs_mul, abs_mul, abs_of_nonneg hprod_nonneg]
        nlinarith [mul_nonneg (abs_nonneg (c₁ α)) (abs_nonneg (c₂ α))]
    have hcs_sum : ∑ α ∈ F, |c₁ α| * |c₂ α| ≤ ‖f₁‖ * ‖f₂‖ := by
      have h1 : ∑ α ∈ F, (c₁ α) ^ 2 ≤ ‖f₁‖ ^ 2 := by
        have hparseval := b.tsum_norm_inner_sq f₁
        have hsum_able := b.summable_norm_inner_sq f₁
        calc ∑ α ∈ F, (c₁ α) ^ 2
            = ∑ α ∈ F, ‖⟪b α, f₁⟫‖ ^ 2 := Finset.sum_congr rfl fun α _ ↦ by
                simp [c₁, b.repr_apply_apply, Real.norm_eq_abs]
          _ ≤ ∑' α, ‖⟪b α, f₁⟫‖ ^ 2 := hsum_able.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
          _ = ‖f₁‖ ^ 2 := hparseval
      have h2 : ∑ α ∈ F, (c₂ α) ^ 2 ≤ ‖f₂‖ ^ 2 := by
        have hparseval := b.tsum_norm_inner_sq f₂
        have hsum_able := b.summable_norm_inner_sq f₂
        calc ∑ α ∈ F, (c₂ α) ^ 2
            = ∑ α ∈ F, ‖⟪b α, f₂⟫‖ ^ 2 := Finset.sum_congr rfl fun α _ ↦ by
                simp [c₂, b.repr_apply_apply, Real.norm_eq_abs]
          _ ≤ ∑' α, ‖⟪b α, f₂⟫‖ ^ 2 := hsum_able.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
          _ = ‖f₂‖ ^ 2 := hparseval
      calc ∑ α ∈ F, |c₁ α| * |c₂ α|
          ≤ Real.sqrt (∑ α ∈ F, |c₁ α| ^ 2) * Real.sqrt (∑ α ∈ F, |c₂ α| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt F (fun α ↦ |c₁ α|) (fun α ↦ |c₂ α|)
        _ = Real.sqrt (∑ α ∈ F, (c₁ α) ^ 2) * Real.sqrt (∑ α ∈ F, (c₂ α) ^ 2) := by
            simp_rw [sq_abs]
        _ ≤ Real.sqrt (‖f₁‖ ^ 2) * Real.sqrt (‖f₂‖ ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = ‖f₁‖ * ‖f₂‖ := by
            rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc |∑ α ∈ F, c₁ α * c₂ α * ∏ i : Fin r, (σ i) ^ (α i)|
        ≤ ∑ α ∈ F, |c₁ α * c₂ α * ∏ i : Fin r, (σ i) ^ (α i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ F, ρ ^ 2 * (|c₁ α| * |c₂ α|) := Finset.sum_le_sum hterm_le
      _ = ρ ^ 2 * ∑ α ∈ F, |c₁ α| * |c₂ α| := by rw [Finset.mul_sum]
      _ ≤ ρ ^ 2 * (‖f₁‖ * ‖f₂‖) := mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg _)
      _ = ρ ^ 2 * ‖f₁‖ * ‖f₂‖ := by ring
  have hlim_le : |∫ ω, h₁' (U' ω) * h₂' (V' ω) ∂P| ≤ ρ ^ 2 * ‖f₁‖ * ‖f₂‖ :=
    le_of_tendsto hint_tendsto (Eventually.of_forall hpart_le)
  have hf₁_norm : ‖f₁‖ = (eLpNorm h₁ 2 γr).toReal := by
    rw [Lp.norm_toLp, hh₁'_norm]
  have hf₂_norm : ‖f₂‖ = (eLpNorm h₂ 2 γr).toReal := by
    rw [Lp.norm_toLp, hh₂'_norm]
  rw [hf₁_norm, hf₂_norm] at hlim_le
  calc |∫ ω, h₁' (U' ω) * h₂' (V' ω) ∂P|
      ≤ ρ ^ 2 * (eLpNorm h₁ 2 γr).toReal * (eLpNorm h₂ 2 γr).toReal := hlim_le
    _ ≤ (∑ i : Fin r, ∑ j : Fin r, (R i j) ^ 2) *
          (eLpNorm h₁ 2 γr).toReal * (eLpNorm h₂ 2 γr).toReal := by
        have hnn : 0 ≤ (eLpNorm h₁ 2 γr).toReal * (eLpNorm h₂ 2 γr).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        nlinarith [hρ_sq_le]

/-! ### Isotropic Spectral Reduction -/

private lemma summable_sq_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Summable (fun k ↦ (f i k) ^ 2)) :
    Summable (fun k ↦ (∑ i ∈ s, f i k) ^ 2) := by
  have hbound : ∀ k : ℕ, (∑ i ∈ s, f i k) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i k) ^ 2 := by
    intro k
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) (fun i ↦ |f i k|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have h1 : |∑ i ∈ s, f i k| ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, (f i k) ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans hcs
    have h2 : (∑ i ∈ s, f i k) ^ 2 = |∑ i ∈ s, f i k| ^ 2 := (sq_abs _).symm
    rw [h2]
    calc |∑ i ∈ s, f i k| ^ 2
        ≤ (Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, (f i k) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (Real.sqrt (s.card : ℝ)) ^ 2 * (Real.sqrt (∑ i ∈ s, (f i k) ^ 2)) ^ 2 := mul_pow _ _ _
      _ = (s.card : ℝ) * ∑ i ∈ s, (f i k) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound ?_
  exact (summable_sum fun i hi ↦ hf i hi).mul_left (s.card : ℝ)

/-- **Isotropic spectral reduction for stationary Gaussian vector sequences**: given a centered
stationary Gaussian sequence `X : ℕ → Ω → Fin d → ℝ` with entrywise square-summable
cross-covariances and measurable `f` with `f ∘ X 0 ∈ L²(P)` orthogonal to all coordinates of
`X 0`, there exist a reduced dimension `r`, a centered stationary Gaussian sequence
`Y : ℕ → Ω → Fin r → ℝ` with standard product Gaussian marginal `Y 0 ~ γ_r` and square-summable
cross-covariances, and a measurable `g : (Fin r → ℝ) → ℝ` with `g ∘ Y 0 ∈ L²(P)`, orthogonal to
all coordinates of `Y 0`, and `g (Y n ω) = f (X n ω)` almost surely for every `n`. -/
theorem exists_isotropic_reduction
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
    ∃ (r : ℕ) (Y : ℕ → Ω → Fin r → ℝ) (g : (Fin r → ℝ) → ℝ),
      IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P ∧
      (∀ (n : ℕ) (a : Fin r), ∫ ω, Y n ω a ∂P = 0) ∧
      (∀ (k n : ℕ) (a b : Fin r),
        cov[fun ω ↦ Y (n + k) ω a, fun ω ↦ Y n ω b; P] =
          cov[fun ω ↦ Y k ω a, fun ω ↦ Y 0 ω b; P]) ∧
      (P.map (Y 0) = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ)) ∧
      Measurable g ∧
      MemLp (fun ω ↦ g (Y 0 ω)) 2 P ∧
      (∀ a : Fin r, ∫ ω, g (Y 0 ω) * Y 0 ω a ∂P = 0) ∧
      (∀ a b : Fin r,
        Summable (fun k : ℕ ↦ (cov[fun ω ↦ Y k ω a, fun ω ↦ Y 0 ω b; P]) ^ 2)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P, g (Y n ω) = f (X n ω)) := by
  classical
  -- Zero-lag covariance matrix `SMat` is symmetric positive semidefinite.
  let SMat : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ cov[fun ω ↦ X 0 ω i, fun ω ↦ X 0 ω j; P]
  have hSMat : SMat.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, SMat, Matrix.of_apply]
    exact covariance_comm _ _
  let v := hSMat.eigenvectorBasis
  let lam : Fin d → ℝ := hSMat.eigenvalues
  have hX_mem : ∀ (n : ℕ) (i : Fin d), MemLp (fun ω ↦ X n ω i) 2 P := fun n i ↦
    (hgp.hasGaussianLaw_eval (n, i)).memLp_two
  have hX_int : ∀ (n : ℕ) (i : Fin d), Integrable (fun ω ↦ X n ω i) P := fun n i ↦
    (hgp.hasGaussianLaw_eval (n, i)).integrable
  have hcov_proj : ∀ (n : ℕ) (k₁ k₂ : Fin d),
      cov[fun ω ↦ ∑ i : Fin d, (v k₁).ofLp i * X n ω i,
          fun ω ↦ ∑ j : Fin d, (v k₂).ofLp j * X n ω j; P] =
        if k₁ = k₂ then lam k₂ else 0 := by
    intro n k₁ k₂
    have h1 : (fun ω ↦ ∑ i : Fin d, (v k₁).ofLp i * X n ω i) =
        ∑ i : Fin d, fun ω ↦ (v k₁).ofLp i * X n ω i := by ext ω; simp
    have h2 : (fun ω ↦ ∑ j : Fin d, (v k₂).ofLp j * X n ω j) =
        ∑ j : Fin d, fun ω ↦ (v k₂).ofLp j * X n ω j := by ext ω; simp
    rw [h1, h2, covariance_sum_sum (fun i ↦ (hX_mem n i).const_mul _)
      (fun j ↦ (hX_mem n j).const_mul _)]
    have hstat0 : ∀ i j : Fin d,
        cov[fun ω ↦ X n ω i, fun ω ↦ X n ω j; P] = SMat i j := fun i j ↦ by
      have h0 := hstat 0 n i j; rw [Nat.add_zero] at h0; exact h0
    have hstep : (∑ i : Fin d, ∑ j : Fin d,
        cov[fun ω ↦ (v k₁).ofLp i * X n ω i, fun ω ↦ (v k₂).ofLp j * X n ω j; P]) =
        dotProduct (v k₁).ofLp (SMat.mulVec (v k₂).ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, hstat0 i j]; ring
    rw [hstep, hSMat.mulVec_eigenvectorBasis k₂]
    have hinner : dotProduct (v k₁).ofLp (lam k₂ • (v k₂).ofLp) =
        lam k₂ * ⟪v k₁, v k₂⟫ := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hinner, orthonormal_iff_ite.mp v.orthonormal]
    split_ifs <;> ring
  have hlam_nonneg : ∀ k : Fin d, 0 ≤ lam k := by
    intro k
    have h := hcov_proj 0 k k
    rw [ite_eq_left rfl, covariance_self
      (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (hX_mem 0 i).aestronglyMeasurable.aemeasurable.const_mul _)] at h
    rw [← h]
    exact variance_nonneg _ _
  -- Retain strictly positive eigenvalues.
  let S : Finset (Fin d) := Finset.univ.filter fun k ↦ 0 < lam k
  let r : ℕ := S.card
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hlam_pos : ∀ a : Fin r, 0 < lam (e a).val := fun a ↦ (Finset.mem_filter.mp (e a).property).2
  let Y : ℕ → Ω → Fin r → ℝ := fun n ω a ↦
    (Real.sqrt (lam (e a).val))⁻¹ * ∑ i : Fin d, (v (e a).val).ofLp i * X n ω i
  let A : (Fin r → ℝ) → (Fin d → ℝ) := fun y i ↦
    ∑ a : Fin r, Real.sqrt (lam (e a).val) * (v (e a).val).ofLp i * y a
  let g : (Fin r → ℝ) → ℝ := f ∘ A
  have hA_meas : Measurable A :=
    measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (measurable_pi_apply a)
  -- 1. `Y` is a Gaussian process.
  have hgpY : IsGaussianProcess (fun (p : ℕ × Fin r) ω ↦ Y p.1 ω p.2) P := by
    refine ⟨fun I ↦ ?_⟩
    let J : Finset (ℕ × Fin d) := (I.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin d))
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun u q := (Real.sqrt (lam (e q.val.2).val))⁻¹ *
          ∑ i : Fin d, (v (e q.val.2).val).ofLp i *
            u ⟨(q.val.1, i), Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩, Finset.mem_univ i⟩⟩
        map_add' u₁ u₂ := by
          ext q; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' c u := by
          ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsum_c : (∑ i : Fin d, (v (e q.val.2).val).ofLp i *
              (c * u ⟨(q.val.1, i), Finset.mem_product.mpr
                ⟨Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩, Finset.mem_univ i⟩⟩)) =
              c * ∑ i : Fin d, (v (e q.val.2).val).ofLp i *
                u ⟨(q.val.1, i), Finset.mem_product.mpr
                  ⟨Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩, Finset.mem_univ i⟩⟩ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_c]; ring }
    exact (hgp.hasGaussianLaw J).map_fun L
  -- 2. Zero mean.
  have hmeanY : ∀ (n : ℕ) (a : Fin r), ∫ ω, Y n ω a ∂P = 0 := by
    intro n a
    simp only [Y, integral_const_mul]
    rw [integral_finsetSum _ fun i _ ↦ (hX_int n i).const_mul _]
    have h0 : ∑ i : Fin d, ∫ ω, (v (e a).val).ofLp i * X n ω i ∂P = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean n i, mul_zero]
    rw [h0, mul_zero]
  -- 3. Covariance formula for `Y`.
  have hcovY : ∀ (m n : ℕ) (a b : Fin r),
      cov[fun ω ↦ Y m ω a, fun ω ↦ Y n ω b; P] =
        (Real.sqrt (lam (e a).val))⁻¹ * (Real.sqrt (lam (e b).val))⁻¹ *
          ∑ i : Fin d, ∑ j : Fin d,
            (v (e a).val).ofLp i * (v (e b).val).ofLp j *
              cov[fun ω ↦ X m ω i, fun ω ↦ X n ω j; P] := by
    intro m n a b
    simp only [Y]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have h1 : (fun ω ↦ ∑ i : Fin d, (v (e a).val).ofLp i * X m ω i) =
        ∑ i : Fin d, fun ω ↦ (v (e a).val).ofLp i * X m ω i := by ext ω; simp
    have h2 : (fun ω ↦ ∑ j : Fin d, (v (e b).val).ofLp j * X n ω j) =
        ∑ j : Fin d, fun ω ↦ (v (e b).val).ofLp j * X n ω j := by ext ω; simp
    rw [h1, h2, covariance_sum_sum (fun i ↦ (hX_mem m i).const_mul _)
      (fun j ↦ (hX_mem n j).const_mul _)]
    have hinner : (∑ i : Fin d, ∑ j : Fin d,
        cov[fun ω ↦ (v (e a).val).ofLp i * X m ω i, fun ω ↦ (v (e b).val).ofLp j * X n ω j; P]) =
        ∑ i : Fin d, ∑ j : Fin d, (v (e a).val).ofLp i * (v (e b).val).ofLp j *
          cov[fun ω ↦ X m ω i, fun ω ↦ X n ω j; P] :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right]; ring
    rw [hinner]; ring
  -- 4. Stationarity of `Y`.
  have hstatY : ∀ (k n : ℕ) (a b : Fin r),
      cov[fun ω ↦ Y (n + k) ω a, fun ω ↦ Y n ω b; P] =
        cov[fun ω ↦ Y k ω a, fun ω ↦ Y 0 ω b; P] := by
    intro k n a b
    rw [hcovY (n + k) n a b, hcovY k 0 a b]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hstat k n i j]
  -- 5. Standard product Gaussian marginal `Y 0 ~ γ_r`.
  have hY0_gauss : HasGaussianLaw (Y 0) P := by
    let I : Finset (ℕ × Fin r) := ({0} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin r))
    let L : (I → ℝ) →L[ℝ] (Fin r → ℝ) :=
      { toFun u a := u ⟨(0, a), by simp [I]⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    exact (hgpY.hasGaussianLaw I).map_fun L
  have hY0_cov : ∀ a b : Fin r,
      cov[fun ω ↦ Y 0 ω a, fun ω ↦ Y 0 ω b; P] = if a = b then 1 else 0 := by
    intro a b
    simp only [Y]
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov_proj 0 (e a).val (e b).val]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hp : 0 < lam (e a).val := hlam_pos a
      field_simp [Real.sqrt_ne_zero'.mpr hp]
      exact (Real.sq_sqrt hp.le).symm
    · have hne : (e a).val ≠ (e b).val := fun h ↦ hab (e.injective (Subtype.ext h))
      rw [ite_eq_right hne, ite_eq_right hab, mul_zero, mul_zero]
  have hY0_law : P.map (Y 0) = Measure.pi fun _ : Fin r ↦ (gaussianReal 0 1 : Measure ℝ) :=
    map_eq_pi_gaussianReal_of_hasGaussianLaw hY0_gauss (hmeanY 0) hY0_cov
  -- 6. Almost-sure reconstruction `A (Y n ω) = X n ω`.
  have hA_ae : ∀ n : ℕ, ∀ᵐ ω ∂P, A (Y n ω) = X n ω := by
    intro n
    have hzero_proj : ∀ k : Fin d, k ∉ S →
        ∀ᵐ ω ∂P, ∑ i : Fin d, (v k).ofLp i * X n ω i = 0 := by
      intro k hk
      have hlk : lam k = 0 := le_antisymm (not_lt.mp fun hlt ↦ hk (Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, hlt⟩)) (hlam_nonneg k)
      have hvar0 : Var[fun ω ↦ ∑ i : Fin d, (v k).ofLp i * X n ω i; P] = 0 := by
        rw [← covariance_self (Finset.aemeasurable_fun_sum _ fun i _ ↦
          (hX_mem n i).aestronglyMeasurable.aemeasurable.const_mul _),
          hcov_proj n k k, ite_eq_left rfl, hlk]
      have hmean0 : ∫ ω, (∑ i : Fin d, (v k).ofLp i * X n ω i) ∂P = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ (hX_int n i).const_mul _]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean n i, mul_zero]
      have hmem : MemLp (fun ω ↦ ∑ i : Fin d, (v k).ofLp i * X n ω i) 2 P :=
        memLp_finsetSum _ fun i _ ↦ (hX_mem n i).const_mul _
      have hsq0 : ∫ ω, (∑ i : Fin d, (v k).ofLp i * X n ω i) ^ 2 ∂P = 0 := by
        rw [integral_sq_eq_variance_of_mean_zero hmem hmean0, hvar0]
      have hae_sq0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hmem.integrable_sq).mp hsq0
      filter_upwards [hae_sq0] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hall_zero : ∀ᵐ ω ∂P, ∀ k : Fin d, k ∉ S → ∑ i : Fin d, (v k).ofLp i * X n ω i = 0 := by
      rw [ae_all_iff]
      intro k
      by_cases hk : k ∈ S
      · exact Eventually.of_forall fun _ h ↦ absurd hk h
      · filter_upwards [hzero_proj k hk] with ω hω _
        exact hω
    filter_upwards [hall_zero] with ω hω
    ext i
    -- Expand `X n ω` in the orthonormal eigenbasis `v`.
    let xVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (X n ω)
    have hrepr := v.sum_repr' xVec
    have hcoord : X n ω i =
        ∑ k : Fin d, (∑ j : Fin d, (v k).ofLp j * X n ω j) * (v k).ofLp i := by
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i) hrepr
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        xVec] at hi
      rw [← hi]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcoord]
    have hsplit : ∑ k : Fin d, (∑ j : Fin d, (v k).ofLp j * X n ω j) * (v k).ofLp i =
        ∑ k ∈ S, (∑ j : Fin d, (v k).ofLp j * X n ω j) * (v k).ofLp i := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro k _ hk; rw [hω k hk, zero_mul]
    rw [hsplit]
    -- Reindex `S` via `e : Fin r ≃ S`.
    change ∑ a : Fin r, Real.sqrt (lam (e a).val) * (v (e a).val).ofLp i *
        ((Real.sqrt (lam (e a).val))⁻¹ * ∑ j : Fin d, (v (e a).val).ofLp j * X n ω j) = _
    have hsimp : ∀ a : Fin r,
        Real.sqrt (lam (e a).val) * (v (e a).val).ofLp i *
          ((Real.sqrt (lam (e a).val))⁻¹ * ∑ j : Fin d, (v (e a).val).ofLp j * X n ω j) =
        (∑ j : Fin d, (v (e a).val).ofLp j * X n ω j) * (v (e a).val).ofLp i := by
      intro a
      have hne : Real.sqrt (lam (e a).val) ≠ 0 := Real.sqrt_ne_zero'.mpr (hlam_pos a)
      field_simp [hne]
    simp_rw [hsimp]
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e fun s : S ↦ (∑ j : Fin d, (v s.val).ofLp j * X n ω j) * (v s.val).ofLp i
  have hg_ae : ∀ n : ℕ, ∀ᵐ ω ∂P, g (Y n ω) = f (X n ω) := fun n ↦ by
    filter_upwards [hA_ae n] with ω hω
    change f (A (Y n ω)) = f (X n ω); rw [hω]
  -- 7. `MemLp`, first-chaos orthogonality, and square-summable covariances for `(Y, g)`.
  have hg_mem : MemLp (fun ω ↦ g (Y 0 ω)) 2 P :=
    hf_mem.ae_eq ((hg_ae 0).mono fun _ h ↦ h.symm)
  have hg_orth : ∀ a : Fin r, ∫ ω, g (Y 0 ω) * Y 0 ω a ∂P = 0 := by
    intro a
    have hcongr : ∫ ω, g (Y 0 ω) * Y 0 ω a ∂P = ∫ ω, f (X 0 ω) * Y 0 ω a ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae 0] with ω hω; rw [hω]
    rw [hcongr]
    have hexp : (fun ω ↦ f (X 0 ω) * Y 0 ω a) =
        fun ω ↦ (Real.sqrt (lam (e a).val))⁻¹ *
          ∑ i : Fin d, (v (e a).val).ofLp i * (f (X 0 ω) * X 0 ω i) := by
      ext ω
      simp only [Y]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_term : ∀ i : Fin d,
        Integrable (fun ω ↦ (v (e a).val).ofLp i * (f (X 0 ω) * X 0 ω i)) P := fun i ↦
      (hf_mem.integrable_mul (hX_mem 0 i)).const_mul _
    rw [hexp, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_term i]
    have h0 : ∑ i : Fin d, ∫ ω, (v (e a).val).ofLp i * (f (X 0 ω) * X 0 ω i) ∂P = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, horth i, mul_zero]
    rw [h0, mul_zero]
  have hsumY : ∀ a b : Fin r,
      Summable (fun k : ℕ ↦ (cov[fun ω ↦ Y k ω a, fun ω ↦ Y 0 ω b; P]) ^ 2) := by
    intro a b
    have heq : (fun k : ℕ ↦ (cov[fun ω ↦ Y k ω a, fun ω ↦ Y 0 ω b; P]) ^ 2) =
        fun k ↦ ((Real.sqrt (lam (e a).val))⁻¹ * (Real.sqrt (lam (e b).val))⁻¹) ^ 2 *
          (∑ p : Fin d × Fin d,
            (v (e a).val).ofLp p.1 * (v (e b).val).ofLp p.2 *
              cov[fun ω ↦ X k ω p.1, fun ω ↦ X 0 ω p.2; P]) ^ 2 := by
      ext k
      rw [hcovY k 0 a b, mul_pow, ← Fintype.sum_prod_type']
    rw [heq]
    refine (summable_sq_finset_sum Finset.univ fun p _ ↦ ?_).mul_left _
    have hterm : (fun k : ℕ ↦
        ((v (e a).val).ofLp p.1 * (v (e b).val).ofLp p.2 *
          cov[fun ω ↦ X k ω p.1, fun ω ↦ X 0 ω p.2; P]) ^ 2) =
        fun k ↦ ((v (e a).val).ofLp p.1 * (v (e b).val).ofLp p.2) ^ 2 *
          (cov[fun ω ↦ X k ω p.1, fun ω ↦ X 0 ω p.2; P]) ^ 2 := by
      ext k; ring
    rw [hterm]
    exact (hsum p.1 p.2).mul_left _
  exact ⟨r, Y, g, hgpY, hmeanY, hstatY, hY0_law, hf_meas.comp hA_meas, hg_mem, hg_orth,
    hsumY, hg_ae⟩

end PaperLib.ProbabilityTheory
