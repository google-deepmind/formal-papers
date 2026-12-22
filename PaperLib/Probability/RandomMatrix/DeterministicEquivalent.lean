module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Deterministic Equivalent Fixed-Point System and Complex Gaussian Concentration

Foundational random matrix theory tools for deterministic equivalents of sample covariance
resolvents with general user correlation matrices (Wagner--Couillet--Debbah--Slock 2012,
Proposition 1; Hoydis--ten Brink--Debbah 2013, Theorem 1 Part 1 and Lemma 4; Bai--Silverstein
1998, Lemma 2.7), proved entirely under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.detEquivResolventInv`, `detEquivResolvent`, `detEquivFixedPointMap`,
  `detEquivFixedPoint`, `existsUnique_detEquivFixedPoint`: deterministic-equivalent resolvent,
  positivity, Loewner monotonicity, Yates strict scalability, and unique nonnegative fixed point.
* `ProbabilityTheory.opNorm_resolvent_sub_resolvent_le`,
  `norm_normalized_trace_mul_resolvent_sub_le`: resolvent perturbation bounds.
* `ProbabilityTheory.integral_re_quadForm_properComplexGaussianMeasure`,
  `integral_re_quadForm_sub_trace_pow_four_le`,
  `integral_norm_quadForm_sub_trace_pow_four_le_properComplexGaussian`,
  `ae_tendsto_complex_quadForm_sub_trace_properComplexGaussian`,
  `ae_tendsto_quadForm_sub_trace_properComplexGaussian`: quadratic-form moments and trace lemma.
* `ProbabilityTheory.ae_tendsto_sup_diagSum_properComplexGaussian`,
  `ae_tendsto_opNorm_diagonal_diagSum_properComplexGaussian`: uniform diagonal sum concentration.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Matrix Order, Continuity, and Sum Helpers -/

private lemma ofReal_smul_eq_real_smul {M : ℕ} (c : ℝ) (A : Matrix (Fin M) (Fin M) ℂ) :
    (c : ℂ) • A = c • A := by ext i j; simp [Complex.real_smul]

private lemma posSemidef_ofReal_smul {M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  rw [ofReal_smul_eq_real_smul]; exact hA.smul hc

private lemma posDef_ofReal_smul_one {M : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
  rw [ofReal_smul_eq_real_smul]; exact Matrix.PosDef.one.smul hc

private lemma posSemidef_add_posDef {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [add_comm]; exact hB.add_posSemidef hA

private lemma posSemidef_sum {ι : Type*} {M : ℕ} (s : Finset ι) {A : ι → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]; exact (hA a (by simp)).add (ih fun i hi ↦ hA i (by simp [hi]))

private lemma cfc_sqrt_conjTranspose {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  simpa using (Matrix.le_iff.mp (CFC.sqrt_nonneg (a := A))).isHermitian.eq

private lemma star_dotProduct_mulVec_self {M : ℕ} (x : Fin M → ℂ)
    (A : Matrix (Fin M) (Fin M) ℂ) : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (Aᴴ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum,
    Matrix.conjTranspose_apply, Pi.star_apply, star_star]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma re_trace_mul_nonneg_of_posSemidef {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  have hsq : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa [cfc_sqrt_conjTranspose B, Matrix.mul_assoc] using
      hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hsq.diag_nonneg (i := i))).1

private lemma re_trace_mul_le_of_le {M : ℕ} {R A B : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) (hAB : A ≤ B) : (R * A).trace.re ≤ (R * B).trace.re := by
  have h0 := re_trace_mul_nonneg_of_posSemidef hR (Matrix.le_iff.mp hAB)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h0; linarith

private lemma posSemidef_le_opNorm_add_one_smul {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) : A ≤ (((‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ + 1 : ℝ) : ℂ) •
      (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  set L : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ + 1
  have hHerm : ((L : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A).IsHermitian :=
    (posDef_ofReal_smul_one (by positivity : 0 < L)).isHermitian.sub hA.isHermitian
  refine ⟨hHerm, fun x ↦ ?_⟩
  set v : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (A *ᵥ x) = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ := by
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : star x ⬝ᵥ (((L : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ x) =
      ((L * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, v,
      PiLp.norm_sq_eq_of_L2, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1; simp only [dotProduct, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]
  have him : 0 = (star x ⬝ᵥ (((L : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A) *ᵥ x)).im := by
    have hself := star_dotProduct_mulVec_self x ((L : ℂ) • 1 - A)
    rw [hHerm.eq] at hself; have := congrArg Complex.im hself
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have hre : 0 ≤ (star x ⬝ᵥ (((L : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A) *ᵥ x)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, Complex.sub_re, Complex.ofReal_re]
    have hcs : (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖ ^ 2 :=
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans_eq
          (by ring))
    nlinarith [sq_nonneg ‖v‖]
  exact Complex.nonneg_iff.mpr ⟨hre, him⟩

private lemma memLp_of_integrable_norm_pow_priv {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {p : ℕ} (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable f μ) (hint : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ) :
    MemLp f (p : ℝ≥0∞) μ :=
  (integrable_norm_rpow_iff hf_meas (by exact_mod_cast (by omega : p ≠ 0))
    (ENNReal.natCast_ne_top p)).mp (by simpa using hint)

private lemma integrable_finset_sum_priv {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s h ih =>
    simp_rw [Finset.sum_insert h]; exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma integral_finset_sum_priv {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s h ih =>
    simp_rw [Finset.sum_insert h]
    rw [integral_add (hf a (by simp)) (integrable_finset_sum_priv s fun i hi ↦ hf i (by simp [hi])),
      ih fun i hi ↦ hf i (by simp [hi])]

private lemma lintegral_finset_sum_priv {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s h ih =>
    simp_rw [Finset.sum_insert h]
    rw [lintegral_add_left' (hf a (by simp)), ih fun i hi ↦ hf i (by simp [hi])]

private lemma memLp_finset_sum_priv {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s h ih =>
    simp_rw [Finset.sum_insert h]; exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma continuousAt_finset_sum_priv {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {x : X}
    {f : ι → X → E} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert a s h ih =>
    simp_rw [Finset.sum_insert h]; exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {k n : ℕ} (hkn : k ≤ n) (hf : MemLp f (n : ℝ≥0∞) P) :
    Integrable (fun ω ↦ f ω ^ k) P := by
  cases k with
  | zero => simp
  | succ m =>
    have hmem : MemLp f ((m + 1 : ℕ) : ℝ≥0∞) P := hf.mono_exponent (by exact_mod_cast hkn)
    exact (hmem.integrable_norm_pow (by omega)).mono' (hmem.aestronglyMeasurable.pow (m + 1))
      (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

private lemma inv_ofReal_smul_one {M : ℕ} {c : ℝ} (hc : 0 < c) :
    (((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ =
      ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.ofReal_inv,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_smul]

/-! ### 2. Deterministic Equivalent Resolvent and Fixed-Point System -/

/-- The inverse deterministic-equivalent resolvent `M⁻¹ ∑_i (1 + e_i)⁻¹ R_i + S + σ² I`. -/
def detEquivResolventInv {M K : ℕ} (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) (e : Fin K → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, (((1 / (1 + e i) : ℝ) : ℂ) • R i)) +
    S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Unfolding lemma for `detEquivResolventInv`. -/
theorem detEquivResolventInv_def {M K : ℕ} (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) (e : Fin K → ℝ) :
    detEquivResolventInv R S σSq e =
      (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, (((1 / (1 + e i) : ℝ) : ℂ) • R i)) +
        S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by rw [detEquivResolventInv]

/-- The deterministic-equivalent resolvent matrix `(detEquivResolventInv R S σSq e)⁻¹`. -/
def detEquivResolvent {M K : ℕ} (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) (e : Fin K → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (detEquivResolventInv R S σSq e)⁻¹

/-- Unfolding lemma for `detEquivResolvent`. -/
theorem detEquivResolvent_def {M K : ℕ} (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) (e : Fin K → ℝ) :
    detEquivResolvent R S σSq e = (detEquivResolventInv R S σSq e)⁻¹ := by rw [detEquivResolvent]

/-- The deterministic-equivalent fixed-point map `e ↦ (i ↦ M⁻¹ Re tr(R_i T(e)))`. -/
def detEquivFixedPointMap {M K : ℕ} (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) (e : Fin K → ℝ) (i : Fin K) : ℝ :=
  (1 / (M : ℝ)) * (R i * detEquivResolvent R S σSq e).trace.re

/-- Unfolding lemma for `detEquivFixedPointMap`. -/
theorem detEquivFixedPointMap_def {M K : ℕ} (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) (e : Fin K → ℝ) (i : Fin K) :
    detEquivFixedPointMap R S σSq e i =
      (1 / (M : ℝ)) * (R i * detEquivResolvent R S σSq e).trace.re := by rw [detEquivFixedPointMap]

/-- `detEquivResolventInv R S σSq e` is positive definite for `R_i ≥ 0, S ≥ 0, σSq > 0, e ≥ 0`. -/
theorem detEquivResolventInv_posDef {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq) (he : ∀ i, 0 ≤ e i) :
    (detEquivResolventInv R S σSq e).PosDef := by
  rw [detEquivResolventInv_def]
  exact posSemidef_add_posDef ((posSemidef_ofReal_smul (by positivity)
    (posSemidef_sum Finset.univ fun i _ ↦
      posSemidef_ofReal_smul (by have := he i; positivity) (hR i))).add hS)
    (posDef_ofReal_smul_one hσ)

/-- `detEquivResolvent R S σSq e` is positive definite for `R_i ≥ 0, S ≥ 0, σSq > 0, e ≥ 0`. -/
theorem detEquivResolvent_posDef {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq) (he : ∀ i, 0 ≤ e i) :
    (detEquivResolvent R S σSq e).PosDef := (detEquivResolventInv_posDef hR hS hσ he).inv

/-- Upper Loewner bound `detEquivResolvent R S σSq e ≤ σSq⁻¹ • 1`. -/
theorem detEquivResolvent_le_inv_smul_one {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq) (he : ∀ i, 0 ≤ e i) :
    detEquivResolvent R S σSq e ≤ ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have hle : ((σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ≤ detEquivResolventInv R S σSq e := by
    rw [Matrix.le_iff, detEquivResolventInv_def, add_sub_cancel_right]
    exact (posSemidef_ofReal_smul (by positivity) (posSemidef_sum Finset.univ fun i _ ↦
      posSemidef_ofReal_smul (by have := he i; positivity) (hR i))).add hS
  rw [detEquivResolvent_def, ← inv_ofReal_smul_one hσ]
  exact (posDef_ofReal_smul_one (M := M) hσ).inv_le_inv hle

/-- Loewner monotonicity of `detEquivResolvent` in the nonnegative parameter vector `e`. -/
theorem detEquivResolvent_mono {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e e' : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    (he : ∀ i, 0 ≤ e i) (hle : ∀ i, e i ≤ e' i) :
    detEquivResolvent R S σSq e ≤ detEquivResolvent R S σSq e' := by
  have hinv_le : detEquivResolventInv R S σSq e' ≤ detEquivResolventInv R S σSq e := by
    rw [Matrix.le_iff, detEquivResolventInv_def, detEquivResolventInv_def,
      show ∀ a b c : Matrix (Fin M) (Fin M) ℂ, (a + S + c) - (b + S + c) = a - b from
        fun _ _ _ ↦ by abel, ← smul_sub, ← Finset.sum_sub_distrib,
      show (∑ i : Fin K, ((((1 / (1 + e i) : ℝ) : ℂ) • R i) -
          (((1 / (1 + e' i) : ℝ) : ℂ) • R i))) =
        ∑ i : Fin K, (((1 / (1 + e i) - 1 / (1 + e' i) : ℝ) : ℂ) • R i) from
        Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, Complex.ofReal_sub]]
    exact posSemidef_ofReal_smul (by positivity) (posSemidef_sum Finset.univ fun i _ ↦
      posSemidef_ofReal_smul (sub_nonneg.mpr
        (one_div_le_one_div_of_le (by linarith [he i]) (by linarith [hle i]))) (hR i))
  exact (detEquivResolventInv_posDef hR hS hσ fun i ↦ (he i).trans (hle i)).inv_le_inv hinv_le

/-- Nonnegativity of `detEquivFixedPointMap`. -/
theorem detEquivFixedPointMap_nonneg {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    (he : ∀ i, 0 ≤ e i) (i : Fin K) : 0 ≤ detEquivFixedPointMap R S σSq e i := by
  rw [detEquivFixedPointMap_def]
  exact mul_nonneg (by positivity)
    (re_trace_mul_nonneg_of_posSemidef (hR i) (detEquivResolvent_posDef hR hS hσ he).posSemidef)

/-- Uniform upper bound on `detEquivFixedPointMap`. -/
theorem detEquivFixedPointMap_le {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    (he : ∀ i, 0 ≤ e i) (i : Fin K) :
    detEquivFixedPointMap R S σSq e i ≤ (1 / ((M : ℝ) * σSq)) * (R i).trace.re := by
  rw [detEquivFixedPointMap_def]
  have hle := re_trace_mul_le_of_le (hR i) (detEquivResolvent_le_inv_smul_one hR hS hσ he)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hle
  calc (1 / (M : ℝ)) * (R i * detEquivResolvent R S σSq e).trace.re
      ≤ (1 / (M : ℝ)) * (σSq⁻¹ * (R i).trace.re) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 / ((M : ℝ) * σSq)) * (R i).trace.re := by ring

/-- Coordinatewise monotonicity of `detEquivFixedPointMap` on `[0, ∞)^K`. -/
theorem detEquivFixedPointMap_mono {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e e' : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    (he : ∀ i, 0 ≤ e i) (hle : ∀ i, e i ≤ e' i) (i : Fin K) :
    detEquivFixedPointMap R S σSq e i ≤ detEquivFixedPointMap R S σSq e' i := by
  rw [detEquivFixedPointMap_def, detEquivFixedPointMap_def]
  exact mul_le_mul_of_nonneg_left
    (re_trace_mul_le_of_le (hR i) (detEquivResolvent_mono hR hS hσ he hle)) (by positivity)

/-- Yates strict scalability of `detEquivFixedPointMap`: for `1 < α`, scaling `e ≥ 0` by `α`
satisfies `F(α e)_i ≤ α F(e)_i`, with strict inequality whenever `0 < F(e)_i`. -/
theorem detEquivFixedPointMap_strict_scalable {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq α : ℝ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    (he : ∀ i, 0 ≤ e i) (hα : 1 < α) (i : Fin K) :
    detEquivFixedPointMap R S σSq (α • e) i ≤ α * detEquivFixedPointMap R S σSq e i ∧
      (0 < detEquivFixedPointMap R S σSq e i →
        detEquivFixedPointMap R S σSq (α • e) i < α * detEquivFixedPointMap R S σSq e i) := by
  have hα_pos : 0 < α := by linarith
  set X := detEquivResolventInv R S σSq e; set Y := detEquivResolventInv R S σSq (α • e)
  set A : Matrix (Fin M) (Fin M) ℂ := ((α⁻¹ : ℝ) : ℂ) • X
  have hX_pd : X.PosDef := detEquivResolventInv_posDef hR hS hσ he
  have hA_pd : A.PosDef := by
    rw [show A = α⁻¹ • X from ofReal_smul_eq_real_smul _ _]; exact hX_pd.smul (inv_pos.mpr hα_pos)
  set δ : ℝ := (1 - α⁻¹) * σSq
  have hδ_pos : 0 < δ := mul_pos (by rw [sub_pos, inv_lt_one_iff₀]; right; exact hα) hσ
  have hAY : A + ((δ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) ≤ Y := by
    rw [Matrix.le_iff, show Y - (A + ((δ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
        (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j : Fin K,
          (((1 / (1 + α * e j) - α⁻¹ * (1 / (1 + e j)) : ℝ) : ℂ) • R j)) +
        (((1 - α⁻¹ : ℝ) : ℂ) • S) by
      ext r c
      simp only [Y, A, X, detEquivResolventInv_def, δ, Pi.smul_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_inv,
        Finset.mul_sum]
      have hterm :
          (∑ j : Fin K, 1 / (M : ℂ) * (1 / ((1 + α * e j : ℝ) : ℂ) * R j r c)) -
          (α : ℂ)⁻¹ * (∑ j : Fin K, 1 / (M : ℂ) * (1 / ((1 + e j : ℝ) : ℂ) * R j r c)) =
          ∑ j : Fin K, 1 / (M : ℂ) *
            ((1 / ((1 + α * e j : ℝ) : ℂ) - (α : ℂ)⁻¹ * (1 / ((1 + e j : ℝ) : ℂ))) * R j r c) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linear_combination hterm]
    refine (posSemidef_ofReal_smul (by positivity) (posSemidef_sum Finset.univ fun j _ ↦ ?_)).add
      (posSemidef_ofReal_smul (by rw [sub_nonneg, inv_le_one_iff₀]; right; exact hα.le) hS)
    have h1 := one_div_le_one_div_of_le (by nlinarith [he j] : 0 < 1 + α * e j)
      (by nlinarith [he j] : 1 + α * e j ≤ α * (1 + e j))
    have h2 : 1 / (α * (1 + e j)) = α⁻¹ * (1 / (1 + e j)) := by field_simp
    exact posSemidef_ofReal_smul (by linarith) (hR j)
  set L : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ + 1
  have hL_pos : 0 < L := by positivity
  set c : ℝ := 1 + δ / L
  have hc_gt : 1 < c := by linarith [div_pos hδ_pos hL_pos]
  have hcA_le_Y : ((c : ℝ) : ℂ) • A ≤ Y := by
    refine le_trans ?_ hAY
    rw [Matrix.le_iff, show (A + ((δ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) -
        ((c : ℝ) : ℂ) • A =
        ((δ / L : ℝ) : ℂ) • (((L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - A) by
      ext r c'
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div]
      have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'; field_simp; ring]
    exact posSemidef_ofReal_smul (div_pos hδ_pos hL_pos).le
      (Matrix.le_iff.mp (posSemidef_le_opNorm_add_one_smul hA_pd.posSemidef))
  have hcA_pd : (((c : ℝ) : ℂ) • A).PosDef := by
    rw [ofReal_smul_eq_real_smul]; exact hA_pd.smul (by linarith)
  have hYinv_le : Y⁻¹ ≤ ((c⁻¹ * α : ℝ) : ℂ) • X⁻¹ := by
    refine (hcA_pd.inv_le_inv hcA_le_Y).trans_eq ?_
    rw [show ((c : ℝ) : ℂ) • A = ((c * α⁻¹ : ℝ) : ℂ) • X by
      simp only [A, smul_smul, Complex.ofReal_mul]]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hX_pd.det_pos.ne'.isUnit,
      smul_smul, ← Complex.ofReal_mul, show c * α⁻¹ * (c⁻¹ * α) = 1 by field_simp,
      Complex.ofReal_one, one_smul]
  have htr_le := re_trace_mul_le_of_le (hR i) hYinv_le
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at htr_le
  have hscaled : detEquivFixedPointMap R S σSq (α • e) i ≤
      c⁻¹ * (α * detEquivFixedPointMap R S σSq e i) := by
    rw [detEquivFixedPointMap_def, detEquivFixedPointMap_def, detEquivResolvent_def,
      detEquivResolvent_def]
    linarith [mul_le_mul_of_nonneg_left htr_le (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
  have hcinv_lt : c⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hc_gt)
  exact ⟨by nlinarith [mul_nonneg hα_pos.le (detEquivFixedPointMap_nonneg hR hS hσ he i)],
    fun hpos ↦ by nlinarith [mul_pos hα_pos hpos]⟩

/-- Existence and uniqueness of the nonnegative fixed point of `detEquivFixedPointMap`
(Wagner--Couillet--Debbah--Slock 2012, Proposition 1; Hoydis--ten Brink--Debbah 2013,
Theorem 1 Part 1). -/
theorem existsUnique_detEquivFixedPoint {M K : ℕ} (hM : 1 ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq) :
    ∃! e : Fin K → ℝ, (∀ i, 0 ≤ e i) ∧ ∀ i, e i = detEquivFixedPointMap R S σSq e i := by
  let iter : ℕ → Fin K → ℝ := Nat.rec 0 (fun _ e ↦ detEquivFixedPointMap R S σSq e)
  have hiter_nn : ∀ t i, 0 ≤ iter t i := fun t ↦ by
    induction t with
    | zero => intro i; simp [iter]
    | succ t ih => exact detEquivFixedPointMap_nonneg hR hS hσ ih
  have hiter_mono : ∀ t i, iter t i ≤ iter (t + 1) i := fun t ↦ by
    induction t with
    | zero => intro i; simpa [iter] using hiter_nn 1 i
    | succ t ih => exact detEquivFixedPointMap_mono hR hS hσ (hiter_nn t) ih
  have hiter_bdd : ∀ t i, iter t i ≤ (1 / ((M : ℝ) * σSq)) * (R i).trace.re := fun t i ↦ by
    cases t with
    | zero =>
      have htr : 0 ≤ (R i).trace.re := by
        simpa using re_trace_mul_nonneg_of_posSemidef (hR i) Matrix.PosSemidef.one
      simpa [iter] using mul_nonneg (by positivity : 0 ≤ 1 / ((M : ℝ) * σSq)) htr
    | succ t => exact detEquivFixedPointMap_le hR hS hσ (hiter_nn t) i
  let eStar : Fin K → ℝ := fun i ↦ ⨆ t : ℕ, iter t i
  have heStar_nn : ∀ i, 0 ≤ eStar i := fun i ↦
    (hiter_nn 0 i).trans (le_ciSup ⟨_, by rintro _ ⟨t, rfl⟩; exact hiter_bdd t i⟩ 0)
  have htend : Tendsto iter atTop (nhds eStar) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t ↦ hiter_mono t i)
      ⟨_, by rintro _ ⟨t, rfl⟩; exact hiter_bdd t i⟩
  have hF_cont : ContinuousAt (detEquivFixedPointMap R S σSq) eStar := by
    have hinv_cont : ContinuousAt (detEquivResolventInv R S σSq) eStar := by
      rw [show detEquivResolventInv R S σSq = fun e ↦
          (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ j : Fin K, (((1 / (1 + e j) : ℝ) : ℂ) • R j)) +
            S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) from
        funext fun e ↦ detEquivResolventInv_def R S σSq e]
      have hsum : ContinuousAt (fun e : Fin K → ℝ ↦
          ∑ j : Fin K, (((1 / (1 + e j) : ℝ) : ℂ) • R j)) eStar :=
        continuousAt_finset_sum_priv Finset.univ fun j _ ↦
          (Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.div (continuousAt_const.add (continuous_apply j).continuousAt)
              (by dsimp; linarith [heStar_nn j]))).smul continuousAt_const
      exact (((continuousAt_const (y := ((1 / (M : ℝ) : ℝ) : ℂ))).smul hsum).add
        continuousAt_const).add continuousAt_const
    have hres_cont : ContinuousAt (detEquivResolvent R S σSq) eStar :=
      (continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (detEquivResolventInv_posDef hR hS hσ heStar_nn).det_pos.ne')).comp
        hinv_cont
    exact continuousAt_pi.mpr fun i ↦ continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp
        ((continuous_id.matrix_trace.continuousAt).comp (continuousAt_const.mul hres_cont)))
  have heStar_fp : ∀ i, eStar i = detEquivFixedPointMap R S σSq eStar i := fun i ↦
    congrFun (tendsto_nhds_unique (htend.comp (tendsto_add_atTop_nat 1))
      (hF_cont.tendsto.comp htend)) i
  refine ⟨eStar, ⟨heStar_nn, heStar_fp⟩, fun e ⟨he_nn, he_fp⟩ ↦ ?_⟩
  have hle_both : ∀ e₁ e₂ : Fin K → ℝ,
      (∀ i, 0 ≤ e₁ i) → (∀ i, e₁ i = detEquivFixedPointMap R S σSq e₁ i) →
      (∀ i, 0 ≤ e₂ i) → (∀ i, e₂ i = detEquivFixedPointMap R S σSq e₂ i) →
      ∀ i, e₁ i ≤ e₂ i := fun e₁ e₂ he₁ hfp₁ he₂ hfp₂ ↦ by
    by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    set L₂ : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (detEquivResolventInv R S σSq e₂)‖ + 1
    have hL₂_pos : 0 < L₂ := by positivity
    have hT₂_lb : ((L₂⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) ≤
        detEquivResolvent R S σSq e₂ := by
      have hX₂ := detEquivResolventInv_posDef hR hS hσ he₂
      rw [detEquivResolvent_def, ← inv_ofReal_smul_one hL₂_pos]
      exact hX₂.inv_le_inv (posSemidef_le_opNorm_add_one_smul hX₂.posSemidef)
    have hzero_imp : ∀ j : Fin K, e₂ j = 0 → e₁ j = 0 := fun j hj ↦ by
      have hlb := re_trace_mul_le_of_le (hR j) hT₂_lb
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul] at hlb
      have htr_nn : 0 ≤ (R j).trace.re := by
        simpa using re_trace_mul_nonneg_of_posSemidef (hR j) Matrix.PosSemidef.one
      have hF₂ : (1 / (M : ℝ)) * (R j * detEquivResolvent R S σSq e₂).trace.re = 0 := by
        simpa [detEquivFixedPointMap_def, hj] using (hfp₂ j).symm
      have htr_eq : (R j).trace.re = 0 := by
        have hc : 0 < (1 / (M : ℝ)) * L₂⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ 1 / (M : ℝ))]
      have hle1 := detEquivFixedPointMap_le hR hS hσ he₁ j
      rw [htr_eq, mul_zero, ← hfp₁ j] at hle1; exact le_antisymm hle1 (he₁ j)
    let ratio : Fin K → ℝ := fun j ↦ if e₂ j = 0 then 1 else e₁ j / e₂ j
    obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ ratio ⟨i₀, Finset.mem_univ i₀⟩
    set α : ℝ := ratio jMax
    have hi₀_pos : 0 < e₂ i₀ :=
      lt_of_le_of_ne (he₂ i₀) fun h0 ↦ by have := hzero_imp i₀ h0.symm; linarith
    have hα_gt : 1 < α := (by simp only [ratio, hi₀_pos.ne', ↓reduceIte]; rwa [one_lt_div hi₀_pos] :
      1 < ratio i₀).trans_le (hjMax i₀ (Finset.mem_univ i₀))
    have hjMax_pos : 0 < e₂ jMax := lt_of_le_of_ne (he₂ jMax) fun h0 ↦ by
      have : α = 1 := by simp [α, ratio, h0.symm]
      linarith
    have hle_α : ∀ j, e₁ j ≤ (α • e₂) j := fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hj : e₂ j = 0
      · rw [hj, hzero_imp j hj, mul_zero]
      · exact (div_le_iff₀ (lt_of_le_of_ne (he₂ j) (Ne.symm hj))).mp
          (by simpa [ratio, hj] using hjMax j (Finset.mem_univ j))
    have heq_jMax : e₁ jMax = α * e₂ jMax := by
      rw [show α = e₁ jMax / e₂ jMax by simp [α, ratio, hjMax_pos.ne'],
        div_mul_cancel₀ _ hjMax_pos.ne']
    have hmono := detEquivFixedPointMap_mono hR hS hσ he₁ hle_α jMax
    have hscale := (detEquivFixedPointMap_strict_scalable hR hS hσ he₂ hα_gt jMax).2
      (by rwa [← hfp₂ jMax])
    rw [← hfp₁ jMax] at hmono; rw [← hfp₂ jMax] at hscale; linarith
  exact funext fun i ↦ le_antisymm (hle_both e eStar he_nn he_fp heStar_nn heStar_fp i)
    (hle_both eStar e heStar_nn heStar_fp he_nn he_fp i)

/-- The unique nonnegative fixed point of `detEquivFixedPointMap R S σSq` (defined by classical
choice when `1 ≤ M`, `R_i ≥ 0`, `S ≥ 0`, `σSq > 0`, and `0` otherwise). -/
def detEquivFixedPoint {M K : ℕ} (R : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ) : Fin K → ℝ := by
  classical
  exact if h : 1 ≤ M ∧ (∀ i, (R i).PosSemidef) ∧ S.PosSemidef ∧ 0 < σSq then
    Classical.choose (existsUnique_detEquivFixedPoint h.1 h.2.1 h.2.2.1 h.2.2.2).exists
  else 0

/-- Nonnegativity of `detEquivFixedPoint`. -/
theorem detEquivFixedPoint_nonneg {M K : ℕ} (hM : 1 ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq) (i : Fin K) :
    0 ≤ detEquivFixedPoint R S σSq i := by
  have h : 1 ≤ M ∧ (∀ j, (R j).PosSemidef) ∧ S.PosSemidef ∧ 0 < σSq := ⟨hM, hR, hS, hσ⟩
  simp only [detEquivFixedPoint, h, implies_true, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_detEquivFixedPoint hM hR hS hσ).exists).1 i

/-- Fixed-point equation for `detEquivFixedPoint`. -/
theorem detEquivFixedPoint_eq {M K : ℕ} (hM : 1 ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq) (i : Fin K) :
    detEquivFixedPoint R S σSq i =
      detEquivFixedPointMap R S σSq (detEquivFixedPoint R S σSq) i := by
  have h : 1 ≤ M ∧ (∀ j, (R j).PosSemidef) ∧ S.PosSemidef ∧ 0 < σSq := ⟨hM, hR, hS, hσ⟩
  simp only [detEquivFixedPoint, h, implies_true, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_detEquivFixedPoint hM hR hS hσ).exists).2 i

/-- Uniqueness characterization of `detEquivFixedPoint`. -/
theorem detEquivFixedPoint_unique {M K : ℕ} (hM : 1 ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    {e : Fin K → ℝ} (he_nonneg : ∀ i, 0 ≤ e i)
    (he_fp : ∀ i, e i = detEquivFixedPointMap R S σSq e i) :
    e = detEquivFixedPoint R S σSq :=
  (existsUnique_detEquivFixedPoint hM hR hS hσ).unique ⟨he_nonneg, he_fp⟩
    ⟨detEquivFixedPoint_nonneg hM hR hS hσ, detEquivFixedPoint_eq hM hR hS hσ⟩

/-- Simplification of `detEquivResolventInv` at zero covariance matrices. -/
@[simp] theorem detEquivResolventInv_zero {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (e : Fin K → ℝ) : detEquivResolventInv (0 : Fin K → Matrix (Fin M) (Fin M) ℂ) S σSq e =
      S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by simp [detEquivResolventInv_def]

/-- Simplification of `detEquivResolvent` at zero covariance matrices. -/
@[simp] theorem detEquivResolvent_zero {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (e : Fin K → ℝ) : detEquivResolvent (0 : Fin K → Matrix (Fin M) (Fin M) ℂ) S σSq e =
      (S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ := by simp [detEquivResolvent_def]

/-- Simplification of `detEquivFixedPointMap` at zero covariance matrices. -/
@[simp] theorem detEquivFixedPointMap_zero {M K : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (σSq : ℝ)
    (e : Fin K → ℝ) (i : Fin K) :
    detEquivFixedPointMap (0 : Fin K → Matrix (Fin M) (Fin M) ℂ) S σSq e i = 0 := by
  simp [detEquivFixedPointMap_def]

/-- Simplification of `detEquivFixedPoint` at zero covariance matrices. -/
@[simp] theorem detEquivFixedPoint_zero {M K : ℕ} (hM : 1 ≤ M) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    detEquivFixedPoint (0 : Fin K → Matrix (Fin M) (Fin M) ℂ) S σSq = 0 :=
  (detEquivFixedPoint_unique (e := 0) hM (fun _ ↦ Matrix.PosSemidef.zero) hS hσ
    (fun _ ↦ le_rfl) (fun _ ↦ by simp [detEquivFixedPointMap_def])).symm

/-! ### 3. Deterministic Resolvent Perturbation Lemma -/

private lemma opNorm_inv_add_smul_one_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹‖ ≤
      σSq⁻¹ := by
  set X : Matrix (Fin M) (Fin M) ℂ := A + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hX_pd : X.PosDef := posSemidef_add_posDef hA (posDef_ofReal_smul_one hσ)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun w ↦ ?_
  set v : EuclideanSpace ℂ (Fin M) := Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹ w
  have hXv : Matrix.toEuclideanCLM (𝕜 := ℂ) A v + (σSq : ℂ) • v = w := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) X v = w := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) X * Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹) w = w
      rw [← map_mul, Matrix.mul_nonsing_inv _ hX_pd.det_pos.ne'.isUnit, map_one]; rfl
    simpa only [X, map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self] using h1
  have hAv_nn : 0 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re := by
    rw [show ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]
    exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v.ofLp)).1
  have hinner : (⟪v, w⟫_ℂ).re = (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re + σSq * ‖v‖ ^ 2 := by
    rw [← hXv, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]; simp [sq]
  have hsq : σSq * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
    linarith [(Complex.re_le_norm _).trans (norm_inner_le_norm v w)]
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact mul_nonneg (inv_nonneg.mpr hσ.le) (norm_nonneg w)
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    exact (le_inv_mul_iff₀ hσ).mpr (by nlinarith)

/-- Operator-norm resolvent perturbation bound for PSD matrices shifted by `σ² I` (`σ² > 0`). -/
theorem opNorm_resolvent_sub_resolvent_le {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((A + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ -
          (B + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹)‖ ≤
      (σSq⁻¹) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by
  set X : Matrix (Fin M) (Fin M) ℂ := A + (σSq : ℂ) • 1
  set Y : Matrix (Fin M) (Fin M) ℂ := B + (σSq : ℂ) • 1
  have hX_pd : X.PosDef := posSemidef_add_posDef hA (posDef_ofReal_smul_one hσ)
  have hY_pd : Y.PosDef := posSemidef_add_posDef hB (posDef_ofReal_smul_one hσ)
  rw [show X⁻¹ - Y⁻¹ = X⁻¹ * (B - A) * Y⁻¹ by
    rw [show B - A = Y - X by simp only [X, Y]; abel, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hY_pd.det_pos.ne'.isUnit, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hX_pd.det_pos.ne'.isUnit, Matrix.one_mul], map_mul, map_mul]
  have hBA : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B - A)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by
    rw [show B - A = -(A - B) by abel, map_neg, norm_neg]
  have hX_le := opNorm_inv_add_smul_one_le hA hσ; have hY_le := opNorm_inv_add_smul_one_le hB hσ
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℂ) (B - A) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) Y⁻¹‖
      ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B - A)‖) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y⁻¹‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (σSq⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖) * σSq⁻¹ := by rw [hBA]; gcongr
    _ = (σSq⁻¹) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by ring

/-- Normalized trace perturbation bound for positive semidefinite resolvents shifted by `σ² I`. -/
theorem norm_normalized_trace_mul_resolvent_sub_le {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℂ)
    {A B : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    ‖((1 / (M : ℝ) : ℝ) : ℂ) *
        (Q * ((A + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ -
          (B + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹)).trace‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * (σSq⁻¹) ^ 2 *
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by
  by_cases hM : M = 0
  · subst hM; simp only [Nat.cast_zero, div_zero, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    set D : Matrix (Fin M) (Fin M) ℂ := (A + (σSq : ℂ) • 1)⁻¹ - (B + (σSq : ℂ) • 1)⁻¹
    have htr : ‖(Q * D).trace‖ ≤ (M : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * D)‖ := by
      open scoped Matrix.Norms.L2Operator in
      have h := Matrix.norm_trace_le_card_mul_l2_opNorm (Q * D)
      rwa [Fintype.card_fin, ← Matrix.l2_opNorm_toEuclideanCLM] at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (1 / (M : ℝ)) * ‖(Q * D).trace‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * D)‖ := by
          have := mul_le_mul_of_nonneg_left htr (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
          rwa [show (1 / (M : ℝ)) * ((M : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * D)‖) =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q * D)‖ by field_simp] at this
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D‖ := by
          rw [map_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ *
            ((σSq⁻¹) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖) :=
          mul_le_mul_of_nonneg_left (opNorm_resolvent_sub_resolvent_le hA hB hσ) (norm_nonneg _)
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * (σSq⁻¹) ^ 2 *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by ring

/-! ### 4. Moment Induction Helpers and Borel--Cantelli Criterion -/

private lemma integral_expMeasure_sub_one_pow (k : ℕ) :
    ∫ x : ℝ, (x - 1) ^ k ∂expMeasure 1 =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (Nat.factorial j : ℝ) * (-1 : ℝ) ^ (k - j)) := by
  have hexp : ∀ x : ℝ, (x - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * x ^ j := fun x ↦ by
    rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_priv _ fun j _ ↦ (integrable_pow_expMeasure zero_lt_one j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, integral_pow_expMeasure zero_lt_one, one_pow, div_one]; ring

private lemma exp_centered_moments :
    (∫ x : ℝ, (x - 1) ∂expMeasure 1 = 0) ∧ (∫ x : ℝ, (x - 1) ^ 2 ∂expMeasure 1 = 1) ∧
    (∫ x : ℝ, (x - 1) ^ 3 ∂expMeasure 1 = 2) ∧ (∫ x : ℝ, (x - 1) ^ 4 ∂expMeasure 1 = 9) ∧
    (∫ x : ℝ, (x - 1) ^ 6 ∂expMeasure 1 = 265) := by
  have h1 := integral_expMeasure_sub_one_pow 1; have h2 := integral_expMeasure_sub_one_pow 2
  have h3 := integral_expMeasure_sub_one_pow 3; have h4 := integral_expMeasure_sub_one_pow 4
  have h6 := integral_expMeasure_sub_one_pow 6
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose] at h1 h2 h3 h4 h6
  exact ⟨h1, h2, h3, h4, h6⟩

private lemma integrable_abs_sub_one_pow_expMeasure (p : ℕ) :
    Integrable (fun x : ℝ ↦ |x - 1| ^ p) (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint2p : Integrable (fun x : ℝ ↦ (x - 1) ^ (2 * p)) (expMeasure 1) := by
    rw [show (fun x : ℝ ↦ (x - 1) ^ (2 * p)) = fun x ↦ ∑ j ∈ Finset.range (2 * p + 1),
        (((2 * p).choose j : ℝ) * (-1 : ℝ) ^ (2 * p - j)) * x ^ j from funext fun x ↦ by
      rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact integrable_finset_sum_priv _ fun j _ ↦
      (integrable_pow_expMeasure zero_lt_one j).const_mul _
  refine (hint2p.add (integrable_const 1)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]; dsimp only [Pi.add_apply]
  have hnn : 0 ≤ (x - 1) ^ (2 * p) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
  by_cases hx : |x - 1| ≤ 1
  · linarith [pow_le_pow_left₀ (abs_nonneg _) hx p, one_pow (M := ℝ) p]
  · push Not at hx
    have h1 := pow_le_pow_right₀ hx.le (by omega : p ≤ 2 * p)
    have h2 : |x - 1| ^ (2 * p) = (x - 1) ^ (2 * p) := by rw [pow_mul, sq_abs, ← pow_mul]
    linarith

private lemma moments_sum_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {w : ι → ℝ} (s : Finset ι)
    (hInd : ∀ t : Finset ι, ∀ a ∈ s, a ∉ t → t ⊆ s → IndepFun (fun ω ↦ ∑ i ∈ t, Y i ω) (Y a) P)
    (hMem : ∀ i ∈ s, MemLp (Y i) 6 P) (hMean : ∀ i ∈ s, ∫ ω, Y i ω ∂P = 0)
    (hVar : ∀ i ∈ s, ∫ ω, Y i ω ^ 2 ∂P = w i ^ 2)
    (hM3 : ∀ i ∈ s, |∫ ω, Y i ω ^ 3 ∂P| ≤ 2 * |w i| ^ 3)
    (hM4 : ∀ i ∈ s, ∫ ω, Y i ω ^ 4 ∂P ≤ 9 * w i ^ 4)
    (hM6 : ∀ i ∈ s, ∫ ω, Y i ω ^ 6 ∂P ≤ 265 * w i ^ 6) :
    (∫ ω, (∑ i ∈ s, Y i ω) ∂P = 0) ∧ (∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂P = ∑ i ∈ s, w i ^ 2) ∧
    (|∫ ω, (∑ i ∈ s, Y i ω) ^ 3 ∂P| ≤ 2 * ∑ i ∈ s, |w i| ^ 3) ∧
    (∫ ω, (∑ i ∈ s, Y i ω) ^ 4 ∂P ≤ 9 * (∑ i ∈ s, w i ^ 2) ^ 2) ∧
    (∫ ω, (∑ i ∈ s, Y i ω) ^ 6 ∂P ≤ 265 * (∑ i ∈ s, w i ^ 2) ^ 3) := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have hsub : s ⊆ insert a s := Finset.subset_insert a s
    obtain ⟨hS1, hS2, hS3, hS4, hS6⟩ := ih
      (fun t b hb hbt ht ↦ hInd t b (hsub hb) hbt (ht.trans hsub))
      (fun i hi ↦ hMem i (hsub hi)) (fun i hi ↦ hMean i (hsub hi)) (fun i hi ↦ hVar i (hsub hi))
      (fun i hi ↦ hM3 i (hsub hi)) (fun i hi ↦ hM4 i (hsub hi)) (fun i hi ↦ hM6 i (hsub hi))
    set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω
    have hS_mem6 : MemLp S 6 P := memLp_finset_sum_priv s fun i hi ↦ hMem i (hsub hi)
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hYa_mem6 : MemLp (Y a) 6 P := hMem a ha_mem
    have hYa1 := hMean a ha_mem; have hYa2 := hVar a ha_mem
    have hind : IndepFun S (Y a) P := hInd s a ha_mem has hsub
    simp_rw [show ∀ ω, ∑ i ∈ insert a s, Y i ω = S ω + Y a ω from fun ω ↦ by
      rw [Finset.sum_insert has, add_comm]]
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hpow_ind : ∀ j k : ℕ, IndepFun (fun ω ↦ S ω ^ j) (fun ω ↦ Y a ω ^ k) P := fun j k ↦
      hind.comp (measurable_id.pow_const j) (measurable_id.pow_const k)
    have hint_bin : ∀ n : ℕ, n ≤ 6 → ∫ ω, (S ω + Y a ω) ^ n ∂P =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((∫ ω, S ω ^ k ∂P) * (∫ ω, Y a ω ^ (n - k) ∂P)) := fun n hn ↦ by
      rw [show (fun ω ↦ (S ω + Y a ω) ^ n) = fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (S ω ^ k * Y a ω ^ (n - k)) from funext fun ω ↦ by
            rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
        integral_finset_sum_priv (f := fun k ω ↦ (n.choose k : ℝ) * (S ω ^ k * Y a ω ^ (n - k)))
          _ fun k hk ↦ ((hpow_ind k (n - k)).integrable_mul
            (integrable_pow_of_memLp (n := 6) (by have := Finset.mem_range.mp hk; omega) hS_mem6)
            (integrable_pow_of_memLp (n := 6) (by omega) hYa_mem6)).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, (hpow_ind k (n - k)).integral_fun_mul_eq_mul_integral
          (hS_mem6.aestronglyMeasurable.pow k) (hYa_mem6.aestronglyMeasurable.pow (n - k))]
    have hE1 : ∫ ω, (S ω + Y a ω) ∂P = 0 := by
      have h := hint_bin 1 (by omega)
      norm_num [Finset.sum_range_succ, Nat.choose] at h; rw [hS1, hYa1] at h; linarith
    have hE2 : ∫ ω, (S ω + Y a ω) ^ 2 ∂P = w a ^ 2 + ∑ i ∈ s, w i ^ 2 := by
      have h := hint_bin 2 (by omega)
      norm_num [Finset.sum_range_succ, Nat.choose] at h; rw [hS1, hS2, hYa1, hYa2] at h; linarith
    have hE3 : |∫ ω, (S ω + Y a ω) ^ 3 ∂P| ≤ 2 * (|w a| ^ 3 + ∑ i ∈ s, |w i| ^ 3) := by
      have h := hint_bin 3 (by omega)
      norm_num [Finset.sum_range_succ, Nat.choose] at h; rw [hS1, hYa1] at h
      rw [show ∫ ω, (S ω + Y a ω) ^ 3 ∂P = (∫ ω, Y a ω ^ 3 ∂P) + ∫ ω, S ω ^ 3 ∂P by linarith]
      linarith [abs_add_le (∫ ω, Y a ω ^ 3 ∂P) (∫ ω, S ω ^ 3 ∂P), hM3 a ha_mem]
    set V : ℝ := ∑ i ∈ s, w i ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hE4 : ∫ ω, (S ω + Y a ω) ^ 4 ∂P ≤ 9 * (w a ^ 2 + V) ^ 2 := by
      have h := hint_bin 4 (by omega)
      norm_num [Finset.sum_range_succ, Nat.choose] at h; rw [hS1, hS2, hYa1, hYa2] at h
      nlinarith [h, hS4, hM4 a ha_mem, sq_nonneg (w a)]
    have hE6 : ∫ ω, (S ω + Y a ω) ^ 6 ∂P ≤ 265 * (w a ^ 2 + V) ^ 3 := by
      have h := hint_bin 6 (by omega)
      norm_num [Finset.sum_range_succ, Nat.choose] at h; rw [hS1, hS2, hYa1, hYa2] at h
      have hsum4 : ∑ i ∈ s, w i ^ 4 ≤ V ^ 2 := by
        simpa [V, ← pow_mul] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun i ↦ w i ^ 2) fun i _ ↦ sq_nonneg _
      have hcross : (∫ ω, S ω ^ 3 ∂P) * (∫ ω, Y a ω ^ 3 ∂P) ≤
          2 * V ^ 2 * w a ^ 2 + 2 * V * w a ^ 4 := by
        have h1 : (∫ ω, S ω ^ 3 ∂P) * (∫ ω, Y a ω ^ 3 ∂P) ≤
            |∫ ω, S ω ^ 3 ∂P| * |∫ ω, Y a ω ^ 3 ∂P| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : |∫ ω, S ω ^ 3 ∂P| * |∫ ω, Y a ω ^ 3 ∂P| ≤
            4 * (∑ i ∈ s, |w i| ^ 3) * |w a| ^ 3 := by
          linarith [mul_le_mul hS3 (hM3 a ha_mem) (abs_nonneg _)
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) 3))]
        have h3 : 2 * (∑ i ∈ s, |w i| ^ 3) * |w a| ^ 3 ≤
            (∑ i ∈ s, w i ^ 4) * w a ^ 2 + V * w a ^ 4 := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
          have hexp : w i ^ 4 * w a ^ 2 + w i ^ 2 * w a ^ 4 - 2 * |w i| ^ 3 * |w a| ^ 3 =
              (|w i| * |w a|) ^ 2 * (|w i| - |w a|) ^ 2 := by
            rw [← h4 (w i), ← h4 (w a), ← sq_abs (w i), ← sq_abs (w a)]; ring
          nlinarith [sq_nonneg (|w i| * |w a| * (|w i| - |w a|))]
        nlinarith [hsum4, sq_nonneg (w a)]
      nlinarith [h, hS4, hS6, hM4 a ha_mem, hM6 a ha_mem, hcross, sq_nonneg (w a),
        pow_nonneg hV_nn 2, mul_nonneg hV_nn (sq_nonneg (w a))]
    exact ⟨hE1, hE2, hE3, hE4, hE6⟩

private lemma ae_tendsto_zero_of_lintegral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {a : ℕ → ℝ} {C : ℝ} {p : ℕ}
    (_hp : 1 ≤ p) (hC : 0 ≤ C) (ha_nonneg : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hf_meas : ∀ n, AEMeasurable (f n) P)
    (hbound : ∀ n, ∫⁻ ω, ENNReal.ofReal (|f n ω| ^ p) ∂P ≤ ENNReal.ofReal (C * a n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (nhds 0) := by
  have hε : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |f n ω| < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    set ε : ℝ := ((k : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    have hεp_pos : 0 < ε ^ p := pow_pos hε_pos p
    let E : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |f n ω|}
    have hE_le : ∀ n, P (E n) ≤ ENNReal.ofReal ((C / ε ^ p) * a n) := fun n ↦ by
      have hmarkov : ENNReal.ofReal (ε ^ p) *
          P {ω | ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (|f n ω| ^ p)} ≤
          ∫⁻ ω, ENNReal.ofReal (|f n ω| ^ p) ∂P := by
        simpa [Real.norm_eq_abs] using
          mul_meas_ge_le_lintegral₀ ((hf_meas n).norm.pow_const p |>.ennreal_ofReal)
            (ENNReal.ofReal (ε ^ p))
      have hsub : E n ⊆ {ω | ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (|f n ω| ^ p)} :=
        fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε_pos.le hω p)
      have h1 : ENNReal.ofReal (ε ^ p) * P (E n) ≤ ENNReal.ofReal (C * a n) :=
        (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans (hbound n))
      have h2 : P (E n) ≤ ENNReal.ofReal (C * a n) / ENNReal.ofReal (ε ^ p) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hεp_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
      refine h2.trans_eq ?_; rw [← ENNReal.ofReal_div_of_pos hεp_pos]; congr 1; ring
    have hsum_ne_top : (∑' n, P (E n)) ≠ ∞ := by
      have hfin : (∑' n, ENNReal.ofReal ((C / ε ^ p) * a n)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by have := ha_nonneg n; positivity)
          (ha_sum.mul_left (C / ε ^ p))]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin ((CompleteLattice.summable (f := fun n ↦ P (E n))).tsum_le_tsum
        hE_le CompleteLattice.summable)
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero hsum_ne_top)
    simp only [Set.mem_ofPred_eq, Filter.not_eventually, not_lt] at hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, E,
      Set.mem_ofPred_eq]
    intro N; obtain ⟨b, hb, hfb⟩ := Filter.frequently_atTop.mp hω N; exact ⟨b, hb, hfb⟩
  filter_upwards [ae_all_iff.mpr hε] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε_pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]; exact (hN n hn).trans (by simpa [one_div] using hk)

/-! ### 5. Complex Gaussian Quadratic-Form Trace Lemma -/

private lemma memLp_quadForm_properComplexGaussianMeasure {M : ℕ}
    (R A : Matrix (Fin M) (Fin M) ℂ) :
    MemLp (fun h : Fin M → ℂ ↦ star h ⬝ᵥ (A *ᵥ h) - (A * R).trace) 4
      (properComplexGaussianMeasure 0 R) := by
  have : ENNReal.HolderTriple (8 : ℝ≥0∞) 8 4 := ⟨by
    rw [← two_mul, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hmem : ∀ i j : Fin M, MemLp (fun h : Fin M → ℂ ↦ star (h i) * A i j * h j) 4
      (properComplexGaussianMeasure 0 R) := fun i j ↦ by
    rw [show (fun h : Fin M → ℂ ↦ star (h i) * A i j * h j) =
      fun h ↦ A i j * (star (h i) * h j) from funext fun h ↦ by ring]
    exact (((memLp_apply_properComplexGaussianMeasure 0 R i 8 (by simp)).star).fun_mul
      (memLp_apply_properComplexGaussianMeasure 0 R j 8 (by simp))).const_mul (A i j)
  have hsum : MemLp (fun h : Fin M → ℂ ↦ star h ⬝ᵥ (A *ᵥ h)) 4
      (properComplexGaussianMeasure 0 R) := by
    rw [show (fun h : Fin M → ℂ ↦ star h ⬝ᵥ (A *ᵥ h)) =
      fun h ↦ ∑ i : Fin M, ∑ j : Fin M, star (h i) * A i j * h j from funext fun h ↦ by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [Pi.star_apply]; ring]
    exact memLp_finset_sum_priv Finset.univ fun i _ ↦
      memLp_finset_sum_priv Finset.univ fun j _ ↦ hmem i j
  exact hsum.sub (memLp_const _)

/-- Exact expectation of `(star h ⬝ᵥ (A *ᵥ h)).re` under `properComplexGaussianMeasure 0 R`. -/
theorem integral_re_quadForm_properComplexGaussianMeasure {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ h : Fin M → ℂ, (star h ⬝ᵥ (A *ᵥ h)).re ∂properComplexGaussianMeasure 0 R =
      (A * R).trace.re := by
  have hint : ∀ i j : Fin M, Integrable (fun h : Fin M → ℂ ↦ A i j * (h j * star (h i)))
      (properComplexGaussianMeasure 0 R) := fun i j ↦ by
    simpa using (integrable_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin M → ℂ) R j i).const_mul (A i j)
  have hrew : (fun h : Fin M → ℂ ↦ star h ⬝ᵥ (A *ᵥ h)) =
      fun h ↦ ∑ i : Fin M, ∑ j : Fin M, A i j * (h j * star (h i)) := funext fun h ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Pi.star_apply]; ring
  have hint_all : Integrable (fun h : Fin M → ℂ ↦ star h ⬝ᵥ (A *ᵥ h))
      (properComplexGaussianMeasure 0 R) := by
    rw [hrew]
    exact integrable_finset_sum_priv _ fun i _ ↦ integrable_finset_sum_priv _ fun j _ ↦ hint i j
  have hcomplex : ∫ h : Fin M → ℂ, star h ⬝ᵥ (A *ᵥ h) ∂properComplexGaussianMeasure 0 R =
      (A * R).trace := by
    rw [hrew, integral_finset_sum_priv _ fun i _ ↦ integrable_finset_sum_priv _ fun j _ ↦ hint i j]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_priv _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hcov := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) hR j i
    simp only [Pi.zero_apply, sub_zero] at hcov; rw [hcov]
  rw [← hcomplex]; exact Complex.reCLM.integral_comp_comm hint_all

/-- Exact expectation of `(star z ⬝ᵥ (A *ᵥ z)).re` under `properComplexGaussianMeasure 0 1`. -/
theorem integral_re_quadForm_isotropic_properComplexGaussianMeasure {M : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ z : Fin M → ℂ, (star z ⬝ᵥ (A *ᵥ z)).re ∂properComplexGaussianMeasure 0 1 = A.trace.re := by
  simpa using integral_re_quadForm_properComplexGaussianMeasure Matrix.PosSemidef.one A

private lemma memLp_norm_sq_sub_one_isotropic {M : ℕ} (j : Fin M) (p : ℕ) (hp : 1 ≤ p) :
    MemLp (fun w : Fin M → ℂ ↦ ‖w j‖ ^ 2 - 1) (p : ℝ≥0∞)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := by
  have hmap := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin M → ℂ)
    (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) j
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul,
    Measure.map_id'] at hmap
  refine memLp_of_integrable_norm_pow_priv hp
    ((by fun_prop : Continuous fun w : Fin M → ℂ ↦ ‖w j‖ ^ 2 - 1).aestronglyMeasurable) ?_
  simp only [Real.norm_eq_abs]
  change Integrable ((fun x : ℝ ↦ |x - 1| ^ p) ∘ (fun w : Fin M → ℂ ↦ ‖w j‖ ^ 2)) _
  rw [← integrable_map_measure (by fun_prop)
    (by fun_prop : Measurable fun w : Fin M → ℂ ↦ ‖w j‖ ^ 2).aemeasurable, hmap]
  exact integrable_abs_sub_one_pow_expMeasure p

private lemma integral_norm_sq_sub_one_pow_isotropic {M : ℕ} (j : Fin M) (k : ℕ) :
    ∫ w : Fin M → ℂ, (‖w j‖ ^ 2 - 1) ^ k ∂properComplexGaussianMeasure 0 1 =
      ∫ x : ℝ, (x - 1) ^ k ∂expMeasure 1 := by
  have hmap := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin M → ℂ)
    (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) j
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul,
    Measure.map_id'] at hmap
  rw [← hmap, integral_map (by fun_prop : Measurable fun w : Fin M → ℂ ↦ ‖w j‖ ^ 2).aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ (x - 1) ^ k).aestronglyMeasurable]

/-- Fourth-moment concentration bound for Hermitian quadratic forms of an isotropic proper complex
Gaussian vector `z ~ CN(0, I_M)` (Bai--Silverstein 1998, Lemma 2.7; Hoydis--ten Brink--Debbah
2013, Lemma 4). -/
theorem integral_re_quadForm_sub_trace_pow_four_le_isotropic {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    ∫ z : Fin M → ℂ, ((star z ⬝ᵥ (A *ᵥ z)).re - A.trace.re) ^ 4
        ∂properComplexGaussianMeasure 0 1 ≤
      9 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 4 := by
  set μ : Measure (Fin M → ℂ) := properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  let U : Matrix (Fin M) (Fin M) ℂ := (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  let lam : Fin M → ℝ := hA.eigenvalues
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hA_eq : A = U * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have htr_eq : A.trace.re = ∑ j : Fin M, lam j := by
    rw [hA_eq, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum]; simp
  have hmap_U : μ.map (fun z : Fin M → ℂ ↦ Uᴴ *ᵥ z) = μ := by
    simpa [μ, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, hU_mul] using
      map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ)
        (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) Uᴴ 0
  have hquad_eq : ∀ z : Fin M → ℂ,
      (star z ⬝ᵥ (A *ᵥ z)).re - A.trace.re =
        ∑ j : Fin M, lam j * (‖(Uᴴ *ᵥ z) j‖ ^ 2 - 1) := fun z ↦ by
    have h1 : star z ⬝ᵥ (A *ᵥ z) =
        ∑ j : Fin M, (lam j : ℂ) * ((‖(Uᴴ *ᵥ z) j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hA_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, show star z ᵥ* U = star (Uᴴ *ᵥ z) by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (lam j : ℂ), ← mul_assoc, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_pow, mul_comm]
    rw [h1, htr_eq, Complex.re_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Complex.re_ofReal_mul, Complex.ofReal_re]; ring
  have hchange : ∫ z : Fin M → ℂ, ((star z ⬝ᵥ (A *ᵥ z)).re - A.trace.re) ^ 4 ∂μ =
        ∫ w : Fin M → ℂ, (∑ j : Fin M, lam j * (‖w j‖ ^ 2 - 1)) ^ 4 ∂μ := by
    simp_rw [hquad_eq]; conv_rhs => rw [← hmap_U]
    rw [integral_map (continuous_const.matrix_mulVec continuous_id :
        Continuous fun z : Fin M → ℂ ↦ Uᴴ *ᵥ z).measurable.aemeasurable
      (by fun_prop : Continuous fun w : Fin M → ℂ ↦
        (∑ j : Fin M, lam j * (‖w j‖ ^ 2 - 1)) ^ 4).aestronglyMeasurable]
  rw [hchange]
  let Y : Fin M → (Fin M → ℂ) → ℝ := fun j w ↦ lam j * (‖w j‖ ^ 2 - 1)
  have hInd : ∀ t : Finset (Fin M), ∀ a ∈ (Finset.univ : Finset (Fin M)), a ∉ t → t ⊆ Finset.univ →
      IndepFun (fun w ↦ ∑ i ∈ t, Y i w) (Y a) μ := fun t a _ hat _ ↦ by
    let Pt : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ if i ∈ t then 1 else 0)
    let Pa : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ if i = a then 1 else 0)
    have hPtPa : Pt * Paᴴ = 0 := by
      ext i j; by_cases hij : i = j <;> by_cases hia : i = a <;> simp_all [Pt, Pa]
    have hS : (complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
      (posSemidef_complexGaussianRealCovariance_iff 1).2 Matrix.PosSemidef.one
    have hlaw : HasLaw (complexToRealEuclidean (Fin M))
        (multivariateGaussian 0 (complexGaussianRealCovariance 1)) μ :=
      ⟨(complexToRealEuclidean (Fin M)).continuous.measurable.aemeasurable, by
        simp [μ]⟩
    have hcross : Pt.realify * complexGaussianRealCovariance 1 * Pa.realifyᵀ = 0 := by
      rw [complexGaussianRealCovariance_def, Matrix.realify_one, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, ← Matrix.realify_conjTranspose, ← Matrix.realify_mul, hPtPa,
        Matrix.realify_zero, smul_zero]
    have hind_mat : IndepFun (fun g : Fin M → ℂ ↦ Pt *ᵥ g) (fun g ↦ Pa *ᵥ g) μ := by
      simpa [Function.comp_def, ← complexToRealEuclidean_mulVec] using
        ((indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hlaw
          Pt.realify Pa.realify).2 hcross).comp
          (complexToRealEuclidean (Fin M)).symm.continuous.measurable
          (complexToRealEuclidean (Fin M)).symm.continuous.measurable
    let f₁ : (Fin M → ℂ) → ℝ := fun v ↦ ∑ i ∈ t, lam i * (‖v i‖ ^ 2 - 1)
    let f₂ : (Fin M → ℂ) → ℝ := fun v ↦ lam a * (‖v a‖ ^ 2 - 1)
    have hcomp := hind_mat.comp (φ := f₁) (ψ := f₂)
      (by fun_prop : Continuous f₁).measurable (by fun_prop : Continuous f₂).measurable
    have hf₁ : f₁ ∘ (fun w ↦ Pt *ᵥ w) = fun w ↦ ∑ i ∈ t, Y i w := funext fun w ↦ by
      simp only [Function.comp_apply, f₁, Y, Pt, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    have hf₂ : f₂ ∘ (fun w ↦ Pa *ᵥ w) = Y a := funext fun w ↦ by
      simp [f₂, Y, Pa, Matrix.mulVec_diagonal]
    rwa [hf₁, hf₂] at hcomp
  have hYk : ∀ (j : Fin M) (k : ℕ),
      ∫ w, Y j w ^ k ∂μ = lam j ^ k * ∫ x : ℝ, (x - 1) ^ k ∂expMeasure 1 := fun j k ↦ by
    rw [show (fun w ↦ Y j w ^ k) = fun w ↦ lam j ^ k * (‖w j‖ ^ 2 - 1) ^ k from
      funext fun w ↦ mul_pow _ _ k, integral_const_mul, integral_norm_sq_sub_one_pow_isotropic j k]
  obtain ⟨hE1, hE2, hE3, hE4, hE6⟩ := exp_centered_moments
  have hMom := moments_sum_indep (Y := Y) (w := lam) Finset.univ hInd
    (fun j _ ↦ (memLp_norm_sq_sub_one_isotropic j 6 (by omega)).const_mul (lam j))
    (fun j _ ↦ by simpa [pow_one, hE1] using hYk j 1)
    (fun j _ ↦ by simpa [hE2] using hYk j 2)
    (fun j _ ↦ by
      rw [hYk j 3, hE3, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)
    (fun j _ ↦ by rw [hYk j 4, hE4]; linarith) (fun j _ ↦ by rw [hYk j 6, hE6]; linarith)
  have hlam_le : ∀ j : Fin M, |lam j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := fun j ↦ by
    let v : EuclideanSpace ℂ (Fin M) := hA.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
    have hAv : Matrix.toEuclideanCLM (𝕜 := ℂ) A v = (lam j : ℂ) • v := by
      ext k; simpa [v, lam, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct,
        Complex.real_smul] using congrFun (hA.mulVec_eigenvectorBasis j) k
    rw [show |lam j| = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ by
      rw [hAv, norm_smul, hv_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]]
    simpa [hv_norm] using ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) v
  have hsum_lam : ∑ j : Fin M, lam j ^ 2 ≤ (M : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ (by
      rw [← sq_abs (lam j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hlam_le j) 2 :
        lam j ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2)).trans_eq (by simp)
  calc ∫ w : Fin M → ℂ, (∑ j : Fin M, lam j * (‖w j‖ ^ 2 - 1)) ^ 4 ∂μ
      ≤ 9 * (∑ j : Fin M, lam j ^ 2) ^ 2 := hMom.2.2.2.1
    _ ≤ 9 * ((M : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lam 2) (by norm_num)
    _ = 9 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 4 := by ring

/-- Fourth-moment concentration bound for `((hᴴ A h).re - (A R).trace.re)⁴` under `CN(0, R)`. -/
theorem integral_re_quadForm_sub_trace_pow_four_le {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ h : Fin M → ℂ, ((star h ⬝ᵥ (A *ᵥ h)).re - (A * R).trace.re) ^ 4
        ∂properComplexGaussianMeasure 0 R ≤
      9 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 *
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 4 := by
  let AH : Matrix (Fin M) (Fin M) ℂ := ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)
  have hAH_herm : AH.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [AH, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
  have hAH_quad : ∀ h : Fin M → ℂ, (star h ⬝ᵥ (A *ᵥ h)).re = (star h ⬝ᵥ (AH *ᵥ h)).re := fun h ↦ by
    have hre : (star h ⬝ᵥ (Aᴴ *ᵥ h)).re = (star h ⬝ᵥ (A *ᵥ h)).re := by
      rw [← star_dotProduct_mulVec_self h A, Complex.star_def, Complex.conj_re]
    simp only [AH, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, hre]; ring
  have hAH_tr : (AH * R).trace.re = (A * R).trace.re := by
    have hre : (Aᴴ * R).trace.re = (A * R).trace.re := by
      rw [show (Aᴴ * R).trace = star (A * R).trace by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hR.isHermitian.eq,
          Matrix.trace_mul_comm], Complex.star_def, Complex.conj_re]
    simp only [AH, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, hre]; ring
  have hAH_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) AH‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
    simp only [AH, map_smul, map_add, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hadj : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
      rw [← Matrix.adjoint_toEuclideanCLM, LinearIsometryEquiv.norm_map]
    linarith [norm_add_le (Matrix.toEuclideanCLM (𝕜 := ℂ) A) (Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ)]
  set S : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt R
  have hS_herm : Sᴴ = S := cfc_sqrt_conjTranspose R
  have hS_sq : S * S = R := CFC.sqrt_mul_sqrt_self R (Matrix.PosSemidef.nonneg hR)
  have hmap : (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map (fun z ↦ S *ᵥ z) =
      properComplexGaussianMeasure 0 R := by
    simpa [Matrix.mul_one, hS_herm, hS_sq] using map_affine_properComplexGaussianMeasure
      (0 : Fin M → ℂ) (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) S 0
  set B : Matrix (Fin M) (Fin M) ℂ := S * AH * S
  have hB_herm : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt R hAH_herm
  have hB_tr : B.trace.re = (A * R).trace.re := by rw [← hAH_tr, hR.trace_sqrt_mul_mul_sqrt AH]
  have hB_quad : ∀ z : Fin M → ℂ,
      (star (S *ᵥ z) ⬝ᵥ (A *ᵥ (S *ᵥ z))).re = (star z ⬝ᵥ (B *ᵥ z)).re := fun z ↦ by
    rw [hAH_quad]; congr 1
    rw [Matrix.star_mulVec, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hchange : ∫ h : Fin M → ℂ, ((star h ⬝ᵥ (A *ᵥ h)).re - (A * R).trace.re) ^ 4
          ∂properComplexGaussianMeasure 0 R =
        ∫ z : Fin M → ℂ, ((star z ⬝ᵥ (B *ᵥ z)).re - B.trace.re) ^ 4
          ∂properComplexGaussianMeasure 0 1 := by
    have hcont : Continuous (fun h : Fin M → ℂ ↦
        ((star h ⬝ᵥ (A *ᵥ h)).re - (A * R).trace.re) ^ 4) :=
      ((Complex.continuous_re.comp ((continuous_star.comp continuous_id).dotProduct
        (continuous_const.matrix_mulVec continuous_id))).sub continuous_const).pow 4
    rw [← hmap, integral_map (continuous_const.matrix_mulVec continuous_id :
        Continuous fun z : Fin M → ℂ ↦ S *ᵥ z).measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 1; funext z; rw [hB_quad, hB_tr]
  have hS_norm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ := by
    have hcs := CStarRing.norm_star_mul_self (x := Matrix.toEuclideanCLM (𝕜 := ℂ) S)
    rw [show star (Matrix.toEuclideanCLM (𝕜 := ℂ) S) * Matrix.toEuclideanCLM (𝕜 := ℂ) S =
      Matrix.toEuclideanCLM (𝕜 := ℂ) R by
        rw [← map_star, ← map_mul]; simp [Matrix.star_eq_conjTranspose, hS_herm, hS_sq]] at hcs
    nlinarith
  have hB_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S * Matrix.toEuclideanCLM (𝕜 := ℂ) AH *
            Matrix.toEuclideanCLM (𝕜 := ℂ) S‖ := by simp only [B, map_mul]
      _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) S‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) AH‖) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) AH‖ := by
          rw [← hS_norm_sq]; ring
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ :=
          mul_le_mul_of_nonneg_left hAH_norm (norm_nonneg _)
  rw [hchange]
  calc ∫ z : Fin M → ℂ, ((star z ⬝ᵥ (B *ᵥ z)).re - B.trace.re) ^ 4
        ∂properComplexGaussianMeasure 0 1
      ≤ 9 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ^ 4 :=
        integral_re_quadForm_sub_trace_pow_four_le_isotropic hB_herm
    _ ≤ 9 * (M : ℝ) ^ 2 *
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖) ^ 4 := by gcongr
    _ = 9 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 4 := by ring

/-- Fourth-moment concentration bound for `‖hᴴ A h - tr(A R)‖⁴` under
`properComplexGaussianMeasure 0 R`, for any `R ≥ 0` and any matrix `A`. -/
theorem integral_norm_quadForm_sub_trace_pow_four_le_properComplexGaussian {M : ℕ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ h : Fin M → ℂ, ‖star h ⬝ᵥ (A *ᵥ h) - (A * R).trace‖ ^ 4
        ∂properComplexGaussianMeasure 0 R ≤
      36 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 *
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 4 := by
  let fR : (Fin M → ℂ) → ℝ := fun h ↦ ((star h ⬝ᵥ (A *ᵥ h)).re - (A * R).trace.re) ^ 4
  let fI : (Fin M → ℂ) → ℝ := fun h ↦
    ((star h ⬝ᵥ (((-Complex.I) • A) *ᵥ h)).re - (((-Complex.I) • A) * R).trace.re) ^ 4
  have hpoint : ∀ h : Fin M → ℂ,
      ‖star h ⬝ᵥ (A *ᵥ h) - (A * R).trace‖ ^ 4 ≤ 2 * fR h + 2 * fI h := fun h ↦ by
    set z : ℂ := star h ⬝ᵥ (A *ᵥ h) - (A * R).trace
    have hz_re : z.re = (star h ⬝ᵥ (A *ᵥ h)).re - (A * R).trace.re := Complex.sub_re _ _
    have hz_im : z.im =
        (star h ⬝ᵥ (((-Complex.I) • A) *ᵥ h)).re - (((-Complex.I) • A) * R).trace.re := by
      simp only [z, Complex.sub_im, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.smul_mul, Matrix.trace_smul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
    have hnorm4 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm4]; dsimp only [fR, fI]; rw [← hz_re, ← hz_im]
    nlinarith [sq_nonneg (z.re ^ 2 - z.im ^ 2)]
  have hint_pow : ∀ B : Matrix (Fin M) (Fin M) ℂ,
      Integrable (fun h : Fin M → ℂ ↦ ((star h ⬝ᵥ (B *ᵥ h)).re - (B * R).trace.re) ^ 4)
        (properComplexGaussianMeasure 0 R) := fun B ↦ by
    have hmem := (memLp_quadForm_properComplexGaussianMeasure R B).mono
      (Complex.continuous_re.comp_aestronglyMeasurable
        (memLp_quadForm_properComplexGaussianMeasure R B).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun h ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
    simpa [Complex.sub_re] using integrable_pow_of_memLp (k := 4) (n := 4) le_rfl hmem
  have h1 := integral_re_quadForm_sub_trace_pow_four_le hR A
  have h2 := integral_re_quadForm_sub_trace_pow_four_le hR ((-Complex.I) • A)
  rw [map_smul, norm_smul, norm_neg, Complex.norm_I, one_mul] at h2
  calc ∫ h : Fin M → ℂ, ‖star h ⬝ᵥ (A *ᵥ h) - (A * R).trace‖ ^ 4
        ∂properComplexGaussianMeasure 0 R
      ≤ ∫ h : Fin M → ℂ, (2 * fR h + 2 * fI h) ∂properComplexGaussianMeasure 0 R :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (((hint_pow A).const_mul 2).add ((hint_pow ((-Complex.I) • A)).const_mul 2))
          (Filter.Eventually.of_forall hpoint)
    _ = 2 * ∫ h, fR h ∂properComplexGaussianMeasure 0 R +
          2 * ∫ h, fI h ∂properComplexGaussianMeasure 0 R := by
        rw [integral_add ((hint_pow A).const_mul 2) ((hint_pow ((-Complex.I) • A)).const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 36 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 4 := by linarith

private lemma measurable_quadForm_sub_trace_norm {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) :
    Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
      ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star p.1 ⬝ᵥ (p.2 *ᵥ p.1)) -
        ((1 / (M : ℝ) : ℝ) : ℂ) * (p.2 * R).trace‖ := by
  have hfst i : Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hsnd i j : Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ p.2 i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hdot : Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦
      star p.1 ⬝ᵥ (p.2 *ᵥ p.1) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (Complex.continuous_conj.measurable.comp (hfst i)).mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ (hsnd i j).mul (hfst j))
  have htr : Measurable fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ ↦ (p.2 * R).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ (hsnd i j).mul measurable_const
  exact ((hdot.const_mul _).sub (htr.const_mul _)).norm

private lemma lintegral_quadForm_sub_trace_pow_four_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 1 ≤ M) {C_R C_A : ℝ}
    {R : Matrix (Fin M) (Fin M) ℂ} (hR_psd : R.PosSemidef)
    (hR_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ≤ C_R)
    {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hA_meas : Measurable A)
    (hA_norm : ∀ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ≤ C_A)
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P)
    (hIndep : IndepFun h A P) :
    ∫⁻ ω, ENNReal.ofReal
        (|‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
          ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖| ^ 4) ∂P ≤
      ENNReal.ofReal (36 * C_R ^ 4 * C_A ^ 4 * ((M : ℝ) ^ 2)⁻¹) := by
  let g : (Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖((1 / (M : ℝ) : ℝ) : ℂ) * (star p.1 ⬝ᵥ (p.2 *ᵥ p.1)) -
      ((1 / (M : ℝ) : ℝ) : ℂ) * (p.2 * R).trace‖ ^ 4)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_quadForm_sub_trace_norm R).pow_const 4)
  have hpair_law : P.map (fun ω ↦ (h ω, A ω)) =
      (properComplexGaussianMeasure 0 R).prod (P.map A) := by
    rw [← hLaw.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hLaw.aemeasurable hA_meas.aemeasurable).mp hIndep
  have hrew : ∫⁻ ω, ENNReal.ofReal (|‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
        ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖| ^ 4) ∂P =
      ∫⁻ p, g p ∂((properComplexGaussianMeasure 0 R).prod (P.map A)) := by
    simp_rw [show ∀ ω, ENNReal.ofReal (|‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
        ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖| ^ 4) = g (h ω, A ω) from
      fun ω ↦ by simp only [g, abs_of_nonneg (norm_nonneg _)]]
    rw [← hpair_law,
      lintegral_map' hg_meas.aemeasurable (hLaw.aemeasurable.prodMk hA_meas.aemeasurable)]
  rw [hrew, lintegral_prod_symm _ hg_meas.aemeasurable,
    lintegral_map' hg_meas.lintegral_prod_left'.aemeasurable hA_meas.aemeasurable]
  have hM_pos' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hinner : ∀ ω, ∫⁻ v, g (v, A ω) ∂properComplexGaussianMeasure 0 R ≤
      ENNReal.ofReal (36 * C_R ^ 4 * C_A ^ 4 * ((M : ℝ) ^ 2)⁻¹) := fun ω ↦ by
    have hscale v : g (v, A ω) = ENNReal.ofReal ((1 / (M : ℝ)) ^ 4 *
        ‖star v ⬝ᵥ (A ω *ᵥ v) - (A ω * R).trace‖ ^ 4) := by
      simp only [g]; congr 1
      rw [← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (M : ℝ)), mul_pow]
    have hint := (memLp_quadForm_properComplexGaussianMeasure R (A ω)).integrable_norm_pow
      (by norm_num)
    simp_rw [hscale]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Filter.Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := integral_norm_quadForm_sub_trace_pow_four_le_properComplexGaussian hR_psd (A ω)
    have hR4 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 ≤ C_R ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hR_norm 4
    have hA4 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ^ 4 ≤ C_A ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hA_norm ω) 4
    calc (1 / (M : ℝ)) ^ 4 *
          ∫ v, ‖star v ⬝ᵥ (A ω *ᵥ v) - (A ω * R).trace‖ ^ 4 ∂properComplexGaussianMeasure 0 R
        ≤ (1 / (M : ℝ)) ^ 4 * (36 * (M : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ^ 4 *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ω)‖ ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ (1 / (M : ℝ)) ^ 4 * (36 * (M : ℝ) ^ 2 * C_R ^ 4 * C_A ^ 4) := by gcongr
      _ = 36 * C_R ^ 4 * C_A ^ 4 * ((M : ℝ) ^ 2)⁻¹ := by field_simp
  exact (lintegral_mono hinner).trans_eq (by simp)

private lemma aemeasurable_quadForm_sub_trace_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) {h : Ω → Fin M → ℂ}
    {A : Ω → Matrix (Fin M) (Fin M) ℂ} (hh : AEMeasurable h P) (hA : Measurable A) :
    AEMeasurable (fun ω ↦ ‖((1 / (M : ℝ) : ℝ) : ℂ) * (star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) -
      ((1 / (M : ℝ) : ℝ) : ℂ) * (A ω * R).trace‖) P := by
  have hh_i : ∀ i : Fin M, AEMeasurable (fun ω ↦ h ω i) P :=
    fun i ↦ (measurable_pi_apply i).comp_aemeasurable hh
  have hA_ij : ∀ i j : Fin M, AEMeasurable (fun ω ↦ A ω i j) P :=
    fun i j ↦ ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).aemeasurable
  have hdot : AEMeasurable (fun ω ↦ star (h ω) ⬝ᵥ (A ω *ᵥ h ω)) P := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Complex.continuous_conj.measurable.comp_aemeasurable (hh_i i)).mul
        (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hA_ij i j).mul (hh_i j))
  have htr : AEMeasurable (fun ω ↦ (A ω * R).trace) P := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hA_ij i j).mul aemeasurable_const
  exact ((hdot.const_mul _).sub (htr.const_mul _)).norm

/-- Almost-sure complex-valued trace lemma for quadratic forms of independent correlated proper
complex Gaussian vectors (Bai--Silverstein 1998, Lemma 2.7; Hoydis--ten Brink--Debbah 2013,
Lemma 4). -/
theorem ae_tendsto_complex_quadForm_sub_trace_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n) (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {C_R C_A : ℝ} (R : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_psd : ∀ n, (R n).PosSemidef) (hR_norm : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n)‖ ≤ C_R)
    (A : ∀ n, Ω → Matrix (Fin (M n)) (Fin (M n)) ℂ) (hA_meas : ∀ n, Measurable (A n))
    (hA_norm : ∀ n ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A n ω)‖ ≤ C_A)
    (h : ∀ n, Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n, HasLaw (h n) (properComplexGaussianMeasure 0 (R n)) P)
    (hIndep : ∀ n, IndepFun (h n) (A n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ((1 / (M n : ℝ) : ℝ) : ℂ) * (star (h n ω) ⬝ᵥ (A n ω *ᵥ h n ω)) -
        ((1 / (M n : ℝ) : ℝ) : ℂ) * (A n ω * R n).trace) atTop (nhds 0) := by
  have hCR_nonneg : 0 ≤ C_R := (norm_nonneg _).trans (hR_norm 0)
  have hΩ_ne : Nonempty Ω := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have h1 := measure_univ (μ := P); rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hΩ_ne
  have hCA_nonneg : 0 ≤ C_A := (norm_nonneg _).trans (hA_norm 0 ω₀)
  have hf_ae := ae_tendsto_zero_of_lintegral_pow_le
    (f := fun n ω ↦ ‖((1 / (M n : ℝ) : ℝ) : ℂ) * (star (h n ω) ⬝ᵥ (A n ω *ᵥ h n ω)) -
      ((1 / (M n : ℝ) : ℝ) : ℂ) * (A n ω * R n).trace‖)
    (p := 4) (C := 36 * C_R ^ 4 * C_A ^ 4) (a := fun n ↦ ((M n : ℝ) ^ 2)⁻¹)
    (by omega) (by positivity) (fun n ↦ by positivity) hM_sum
    (fun n ↦ aemeasurable_quadForm_sub_trace_norm (R n) (hLaw n).aemeasurable (hA_meas n))
    (fun n ↦ lintegral_quadForm_sub_trace_pow_four_le (hM_pos n) (hR_psd n) (hR_norm n)
      (hA_meas n) (hA_norm n) (hLaw n) (hIndep n))
  filter_upwards [hf_ae] with ω hω; exact tendsto_zero_iff_norm_tendsto_zero.mpr hω

/-- Almost-sure real-part trace lemma for quadratic forms of independent correlated proper
complex Gaussian vectors (Bai--Silverstein 1998, Lemma 2.7; Hoydis--ten Brink--Debbah 2013,
Lemma 4). -/
theorem ae_tendsto_quadForm_sub_trace_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n) (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {C_R C_A : ℝ} (R : ∀ n, Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (hR_psd : ∀ n, (R n).PosSemidef) (hR_norm : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n)‖ ≤ C_R)
    (A : ∀ n, Ω → Matrix (Fin (M n)) (Fin (M n)) ℂ) (hA_meas : ∀ n, Measurable (A n))
    (hA_norm : ∀ n ω, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A n ω)‖ ≤ C_A)
    (h : ∀ n, Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n, HasLaw (h n) (properComplexGaussianMeasure 0 (R n)) P)
    (hIndep : ∀ n, IndepFun (h n) (A n) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (1 / (M n : ℝ)) * (star (h n ω) ⬝ᵥ (A n ω *ᵥ h n ω)).re -
        (1 / (M n : ℝ)) * (A n ω * R n).trace.re) atTop (nhds 0) := by
  filter_upwards [ae_tendsto_complex_quadForm_sub_trace_properComplexGaussian M hM_pos hM_sum R
    hR_psd hR_norm A hA_meas hA_norm h hLaw hIndep] with ω hω
  simpa [Function.comp_def, Complex.re_ofReal_mul] using (Complex.continuous_re.tendsto 0).comp hω

/-! ### 6. Uniform Almost-Sure Concentration of Weighted Diagonal Sums -/

private lemma memLp_centered_norm_sq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef)
    {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P)
    (c : ℝ) (a : Fin M) (p : ℕ) (hp : 1 ≤ p) :
    MemLp (fun ω ↦ c * (‖h ω a‖ ^ 2 - (R a a).re)) (p : ℝ≥0∞) P := by
  have hlaw_sq := hLaw.norm_sq_sub_eval_properComplexGaussianMeasure hR a
  simp only [Pi.zero_apply, sub_zero] at hlaw_sq
  refine memLp_of_integrable_norm_pow_priv hp
    (((hlaw_sq.aemeasurable.sub aemeasurable_const).const_mul c).aestronglyMeasurable) ?_
  simp only [Real.norm_eq_abs]
  change Integrable ((fun y : ℝ ↦ |c * (y - (R a a).re)| ^ p) ∘ (fun ω ↦ ‖h ω a‖ ^ 2)) P
  rw [← integrable_map_measure (by fun_prop) hlaw_sq.aemeasurable, hlaw_sq.map_eq,
    integrable_map_measure (by fun_prop) (by fun_prop),
    show ((fun y : ℝ ↦ |c * (y - (R a a).re)| ^ p) ∘ fun x : ℝ ↦ (R a a).re * x) =
      fun x ↦ |c * (R a a).re| ^ p * |x - 1| ^ p from funext fun x ↦ by
        dsimp only [Function.comp_def]
        rw [show c * ((R a a).re * x - (R a a).re) = (c * (R a a).re) * (x - 1) by ring,
          abs_mul, mul_pow]]
  exact (integrable_abs_sub_one_pow_expMeasure p).const_mul _

private lemma integral_centered_norm_sq_pow_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) {h : Ω → Fin M → ℂ} (hLaw : HasLaw h (properComplexGaussianMeasure 0 R) P)
    (c : ℝ) (a : Fin M) (k : ℕ) :
    ∫ ω, (c * (‖h ω a‖ ^ 2 - (R a a).re)) ^ k ∂P =
      (c * (R a a).re) ^ k * ∫ x : ℝ, (x - 1) ^ k ∂expMeasure 1 := by
  have hlaw_sq := hLaw.norm_sq_sub_eval_properComplexGaussianMeasure hR a
  simp only [Pi.zero_apply, sub_zero] at hlaw_sq
  have h1 : ∫ y : ℝ, (c * (y - (R a a).re)) ^ k ∂(P.map fun ω ↦ ‖h ω a‖ ^ 2) =
      ∫ ω, (c * (‖h ω a‖ ^ 2 - (R a a).re)) ^ k ∂P :=
    integral_map hlaw_sq.aemeasurable (by fun_prop : Continuous fun y : ℝ ↦
      (c * (y - (R a a).re)) ^ k).aestronglyMeasurable
  rw [← h1, hlaw_sq.map_eq, integral_map (by fun_prop) (by fun_prop),
    show (fun x : ℝ ↦ (c * ((R a a).re * x - (R a a).re)) ^ k) =
      fun x ↦ (c * (R a a).re) ^ k * (x - 1) ^ k from funext fun x ↦ by
        rw [show c * ((R a a).re * x - (R a a).re) = (c * (R a a).re) * (x - 1) by ring, mul_pow],
    integral_const_mul]

/-- Uniform almost-sure concentration of weighted diagonal empirical averages
`max_a |(1 / M_n) ∑_i c_{n,i} (‖h_{n,i,a}‖² - Re(R_{n,i,a,a}))| → 0` via sixth-moment bounds
and Borel--Cantelli. -/
theorem ae_tendsto_sup_diagSum_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n) (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {C_ratio C_c C_R : ℝ} (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    (c : ∀ n, Fin (K n) → ℝ) (hc : ∀ n i, |c n i| ≤ C_c)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ) (hR_psd : ∀ n i, (R n i).PosSemidef)
    (hR_norm : ∀ n i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ ≤ C_R)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P)
    (hIndep : ∀ n, iIndepFun (fun i ω ↦ h n i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖fun a : Fin (M n) ↦
        (1 / (M n : ℝ)) * ∑ i : Fin (K n), c n i * (‖h n i ω a‖ ^ 2 - (R n i a a).re)‖)
      atTop (nhds 0) := by
  have hCr : 0 ≤ C_ratio := (by positivity : (0 : ℝ) ≤ (K 0 : ℝ) / (M 0 : ℝ)).trans (hRatio 0)
  set B : ℝ := max C_c 0 * max C_R 0; have hB_nn : 0 ≤ B := by positivity
  let f : ℕ → Ω → ℝ := fun n ω ↦ ‖fun a : Fin (M n) ↦
    (1 / (M n : ℝ)) * ∑ i : Fin (K n), c n i * (‖h n i ω a‖ ^ 2 - (R n i a a).re)‖
  have hcoord_meas : ∀ n (a : Fin (M n)), AEMeasurable
      (fun ω ↦ (1 / (M n : ℝ)) * ∑ i : Fin (K n), c n i * (‖h n i ω a‖ ^ 2 - (R n i a a).re)) P :=
    fun n a ↦ (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((((continuous_apply a).measurable.comp_aemeasurable (hLaw n i).aemeasurable).norm.pow_const
        2 |>.sub aemeasurable_const).const_mul (c n i))).const_mul _
  refine ae_tendsto_zero_of_lintegral_pow_le (f := f) (p := 6) (C := 265 * C_ratio ^ 3 * B ^ 6)
    (a := fun n ↦ ((M n : ℝ) ^ 2)⁻¹) (by omega) (by positivity) (fun n ↦ by positivity)
    hM_sum (fun n ↦ (AEMeasurable.of_eval (fun a ↦ hcoord_meas n a)).norm) fun n ↦ ?_
  have hM_pos' : (0 : ℝ) < M n := by exact_mod_cast (by have := hM_pos n; omega : 0 < M n)
  let S : Fin (M n) → Ω → ℝ := fun a ω ↦
    (1 / (M n : ℝ)) * ∑ i : Fin (K n), c n i * (‖h n i ω a‖ ^ 2 - (R n i a a).re)
  have hS6_nn : ∀ a ω, 0 ≤ S a ω ^ 6 := fun a ω ↦ by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) 3
  have hpoint : ∀ ω, |f n ω| ^ 6 ≤ ∑ a : Fin (M n), S a ω ^ 6 := fun ω ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ (fun a : Fin (M n) ↦ |S a ω|)
      ⟨⟨0, hM_pos n⟩, Finset.mem_univ _⟩
    have hle_a₀ : f n ω ≤ |S a₀ ω| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun a ↦ by
      simpa [Real.norm_eq_abs, S] using ha₀ a (Finset.mem_univ a)
    calc f n ω ^ 6 ≤ |S a₀ ω| ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hle_a₀ 6
      _ = S a₀ ω ^ 6 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
      _ ≤ ∑ a : Fin (M n), S a ω ^ 6 :=
          Finset.single_le_sum (fun a _ ↦ hS6_nn a ω) (Finset.mem_univ a₀)
  have hcoord_bound : ∀ a : Fin (M n), ∫⁻ ω, ENNReal.ofReal (S a ω ^ 6) ∂P ≤
      ENNReal.ofReal (265 * (K n : ℝ) ^ 3 * B ^ 6 / (M n : ℝ) ^ 6) := fun a ↦ by
    let Y : Fin (K n) → Ω → ℝ := fun i ω ↦ c n i * (‖h n i ω a‖ ^ 2 - (R n i a a).re)
    let w : Fin (K n) → ℝ := fun i ↦ c n i * (R n i a a).re
    have hY_indep : iIndepFun Y P := (hIndep n).comp
      (fun i (v : Fin (M n) → ℂ) ↦ c n i * (‖v a‖ ^ 2 - (R n i a a).re)) (fun i ↦ by fun_prop)
    have hY_mem : ∀ i : Fin (K n), MemLp (Y i) 6 P := fun i ↦
      memLp_centered_norm_sq_of_hasLaw (hR_psd n i) (hLaw n i) (c n i) a 6 (by omega)
    have hYk := fun i k ↦
      integral_centered_norm_sq_pow_of_hasLaw (hR_psd n i) (hLaw n i) (c n i) a k
    obtain ⟨hE1, hE2, hE3, hE4, hE6⟩ := exp_centered_moments
    have h6 := (moments_sum_indep (Y := Y) (w := w) Finset.univ
      (fun t b _ hbt _ ↦ PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem hY_indep
        (fun i ↦ (hY_mem i).aemeasurable) hbt)
      (fun i _ ↦ hY_mem i) (fun i _ ↦ by simpa [Y, pow_one, hE1] using hYk i 1)
      (fun i _ ↦ by simpa [Y, w, hE2] using hYk i 2)
      (fun i _ ↦ by
        rw [hYk i 3, hE3, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)
      (fun i _ ↦ by rw [hYk i 4, hE4]; linarith)
      (fun i _ ↦ by rw [hYk i 6, hE6]; linarith)).2.2.2.2
    have hsum_w : ∑ i : Fin (K n), w i ^ 2 ≤ (K n : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ (by
        have hRaa : |(R n i a a).re| ≤ max C_R 0 := by
          open scoped Matrix.Norms.L2Operator in
          calc |(R n i a a).re| ≤ ‖R n i a a‖ := Complex.abs_re_le_norm _
            _ ≤ ‖R n i‖ := Matrix.norm_apply_le_l2_opNorm (R n i) a a
            _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ := (Matrix.l2_opNorm_toEuclideanCLM _).symm
            _ ≤ max C_R 0 := (hR_norm n i).trans (le_max_left _ _)
        have hwi : |w i| ≤ B := by
          rw [show |w i| = |c n i| * |(R n i a a).re| from abs_mul _ _]
          exact mul_le_mul ((hc n i).trans (le_max_left _ _)) hRaa (abs_nonneg _) (le_max_right _ _)
        rw [← sq_abs (w i)]; exact pow_le_pow_left₀ (abs_nonneg _) hwi 2 :
          w i ^ 2 ≤ B ^ 2)).trans_eq (by simp)
    have hS_int : Integrable (fun ω ↦ (∑ i : Fin (K n), Y i ω) ^ 6) P :=
      integrable_pow_of_memLp le_rfl (memLp_finset_sum_priv Finset.univ fun i _ ↦ hY_mem i)
    simp_rw [show ∀ ω, S a ω ^ 6 = (1 / (M n : ℝ)) ^ 6 * (∑ i : Fin (K n), Y i ω) ^ 6 from
      fun ω ↦ mul_pow _ _ 6]
    rw [← ofReal_integral_eq_lintegral_ofReal (hS_int.const_mul _) (Eventually.of_forall fun ω ↦
        mul_nonneg (by positivity) (by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; positivity)),
      integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 / (M n : ℝ)) ^ 6 * ∫ ω, (∑ i : Fin (K n), Y i ω) ^ 6 ∂P
        ≤ (1 / (M n : ℝ)) ^ 6 * (265 * (∑ i : Fin (K n), w i ^ 2) ^ 3) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ (1 / (M n : ℝ)) ^ 6 * (265 * ((K n : ℝ) * B ^ 2) ^ 3) := by gcongr
      _ = 265 * (K n : ℝ) ^ 3 * B ^ 6 / (M n : ℝ) ^ 6 := by ring
  calc ∫⁻ ω, ENNReal.ofReal (|f n ω| ^ 6) ∂P
      ≤ ∫⁻ ω, ∑ a : Fin (M n), ENNReal.ofReal (S a ω ^ 6) ∂P := lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hS6_nn a ω]
          exact ENNReal.ofReal_le_ofReal (hpoint ω)
    _ = ∑ a : Fin (M n), ∫⁻ ω, ENNReal.ofReal (S a ω ^ 6) ∂P :=
        lintegral_finset_sum_priv Finset.univ fun a _ ↦
          ((hcoord_meas n a).pow_const 6).ennreal_ofReal
    _ ≤ ∑ _a : Fin (M n), ENNReal.ofReal (265 * (K n : ℝ) ^ 3 * B ^ 6 / (M n : ℝ) ^ 6) :=
        Finset.sum_le_sum fun a _ ↦ hcoord_bound a
    _ = ENNReal.ofReal ((M n : ℝ) * (265 * (K n : ℝ) ^ 3 * B ^ 6 / (M n : ℝ) ^ 6)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (265 * C_ratio ^ 3 * B ^ 6 * ((M n : ℝ) ^ 2)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show (M n : ℝ) * (265 * (K n : ℝ) ^ 3 * B ^ 6 / (M n : ℝ) ^ 6) =
          265 * ((K n : ℝ) / (M n : ℝ)) ^ 3 * B ^ 6 * ((M n : ℝ) ^ 2)⁻¹ by field_simp]
        gcongr; exact hRatio n

/-- Operator-norm form of `ae_tendsto_sup_diagSum_properComplexGaussian`. -/
theorem ae_tendsto_opNorm_diagonal_diagSum_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M K : ℕ → ℕ) (hM_pos : ∀ n, 1 ≤ M n) (hM_sum : Summable (fun n ↦ ((M n : ℝ) ^ 2)⁻¹))
    {C_ratio C_c C_R : ℝ} (hRatio : ∀ n, (K n : ℝ) / (M n : ℝ) ≤ C_ratio)
    (c : ∀ n, Fin (K n) → ℝ) (hc : ∀ n i, |c n i| ≤ C_c)
    (R : ∀ n, Fin (K n) → Matrix (Fin (M n)) (Fin (M n)) ℂ) (hR_psd : ∀ n i, (R n i).PosSemidef)
    (hR_norm : ∀ n i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R n i)‖ ≤ C_R)
    (h : ∀ n, Fin (K n) → Ω → Fin (M n) → ℂ)
    (hLaw : ∀ n i, HasLaw (h n i) (properComplexGaussianMeasure 0 (R n i)) P)
    (hIndep : ∀ n, iIndepFun (fun i ω ↦ h n i ω) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun a : Fin (M n) ↦
        (((1 / (M n : ℝ)) * ∑ i : Fin (K n), c n i * (‖h n i ω a‖ ^ 2 - (R n i a a).re) : ℝ) :
          ℂ))‖) atTop (nhds 0) := by
  filter_upwards [ae_tendsto_sup_diagSum_properComplexGaussian M K hM_pos hM_sum hRatio c hc R
    hR_psd hR_norm h hLaw hIndep] with ω hω
  refine hω.congr fun n ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  simp only [Pi.norm_def, Complex.nnNorm_real]

end ProbabilityTheory
