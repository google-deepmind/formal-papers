module

public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Skellam.Basic
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# Univariate Laurent and Signed Probability Generating Functions

This module develops univariate real and complex Laurent probability generating functions for
integer-valued random variables $X : \Omega \to \mathbb{Z}$, extending `TauCeti.Probability.pgf`
from $\mathbb{N}$-valued counts to two-sided integer counts and signed distributions such as
`TauCeti.Probability.skellamMeasure`.

## Main declarations

- `ProbabilityTheory.laurentPGF`, `ProbabilityTheory.laurentPGF_def`,
  `ProbabilityTheory.laurentPGF_apply`, `ProbabilityTheory.laurentPGF_natCast`,
  `ProbabilityTheory.laurentPGF_neg`, `ProbabilityTheory.laurentPGF_exp_eq_mgf`:
  univariate real Laurent PGF $u \mapsto \int_\Omega u^{X(\omega)} \, dP(\omega)$, its bridge to
  `TauCeti.Probability.pgf` on $\mathbb{N}$-valued variables and to `ProbabilityTheory.mgf` at
  $u = e^t$, and its basic measure-theoretic API.
- `ProbabilityTheory.hasSum_laurentPGF`, `ProbabilityTheory.laurentPGF_eq_tsum`,
  `ProbabilityTheory.hasSum_laurentPGF_of_abs_eq_one`,
  `ProbabilityTheory.laurentPGF_neg_one_eq_tsum`:
  two-sided Laurent series expansion $\sum_{k \in \mathbb{Z}} P(X = k)\, u^k$ under
  integrability and automatically on the unit circle $|u| = 1$.
- `ProbabilityTheory.IndepFun.laurentPGF_add`, `ProbabilityTheory.iIndepFun.laurentPGF_sum`,
  `ProbabilityTheory.iIndepFun.laurentPGF_sum_smul`,
  `MeasureTheory.Measure.laurentPGF_conv`:
  multiplicativity over independent sums, integer-weighted linear combinations, and convolutions
  when $u \ne 0$ and factor integrands are integrable.
- `ProbabilityTheory.hasDerivAt_laurentPGF`, `ProbabilityTheory.analyticAt_laurentPGF`,
  `ProbabilityTheory.hasDerivAt_laurentPGF_one`, `ProbabilityTheory.deriv_laurentPGF_one`:
  analyticity and termwise differentiation wrt $u > 0$ via `ProbabilityTheory.analyticAt_mgf`
  composed with $t = \log u$.
- `ProbabilityTheory.complexLaurentPGF`,
  `ProbabilityTheory.measure_eq_of_complexLaurentPGF_sphere_eq`,
  `ProbabilityTheory.identDistrib_of_complexLaurentPGF_sphere_eq`,
  `ProbabilityTheory.measure_eq_of_laurentPGF_eventuallyEq`,
  `ProbabilityTheory.identDistrib_of_laurentPGF_eventuallyEq`:
  Fourier unit-circle uniqueness (without moment assumptions) and positive real uniqueness near
  $u = 1$ (via `TauCeti.Measure.ext_of_mgf`).
- `ProbabilityTheory.integrable_zpow_skellamMeasure`,
  `ProbabilityTheory.laurentPGF_skellamMeasure`,
  `ProbabilityTheory.hasLaw_skellamMeasure_of_laurentPGF_eqOn_Ioo`,
  `ProbabilityTheory.IndepFun.hasLaw_add_skellamMeasure_of_laurentPGF`,
  `ProbabilityTheory.skellamMeasure_conv_eq_of_laurentPGF`:
  exact Laurent PGF formula for `TauCeti.Probability.skellamMeasure` at every $u \ne 0$ and
  Skellam convolution stability via Laurent PGF uniqueness.
- Positive witnesses (`ProbabilityTheory.laurentPGF_skellamMeasure_two_three_two`,
  `ProbabilityTheory.laurentPGF_skellamMeasure_two_three_neg_two`) and heavy-tailed negative
  witness (`ProbabilityTheory.bilateralHeavyTailPMF`,
  `ProbabilityTheory.not_integrable_zpow_two_bilateralHeavyTailPMF`).

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PrivateHelpers

private lemma measurableEmbedding_intCast :
    MeasurableEmbedding (Int.cast : ℤ → ℝ) :=
  Measurable.of_discrete.measurableEmbedding Int.cast_injective

private lemma zpow_sum₀ {ι : Type*} (s : Finset ι) {u : ℝ} (hu : u ≠ 0) (f : ι → ℤ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hu, ih]

private lemma exp_mul_intCast (t : ℝ) (k : ℤ) : Real.exp (t * (k : ℝ)) = Real.exp t ^ k := by
  rw [Real.exp_mul, Real.rpow_intCast]

private lemma cexp_intCast_mul_I (θ : ℝ) (k : ℤ) :
    Complex.exp (((k : ℝ) * θ : ℂ) * Complex.I) =
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
  rw [← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

end PrivateHelpers

section UnivariateBasic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The univariate Laurent probability generating function of an integer-valued random variable
$X : \Omega \to \mathbb{Z}$ with respect to a measure $P$, defined as
$u \mapsto \int_\Omega u^{X(\omega)} \, dP(\omega)$.

On non-integrable parameters or at $u = 0$ with negative exponent, the underlying Bochner integral
and `zpow` take Mathlib's totalized defaults; results requiring genuine expectations explicitly
carry `Integrable` and `u ≠ 0` (or `0 < u`) guards. -/
def laurentPGF (X : Ω → ℤ) (P : Measure Ω) (u : ℝ) : ℝ :=
  ∫ ω, u ^ (X ω) ∂P

/-- Function-level unfolding formula for `ProbabilityTheory.laurentPGF`. -/
lemma laurentPGF_def (X : Ω → ℤ) (P : Measure Ω) :
    laurentPGF X P = fun u ↦ ∫ ω, u ^ (X ω) ∂P := (rfl)

/-- Pointwise integral formula for `ProbabilityTheory.laurentPGF` (left untagged for `simp` so
`laurentPGF` remains in simp-normal form for `@[simp]` evaluation lemmas). -/
@[grind =]
lemma laurentPGF_apply (X : Ω → ℤ) (P : Measure Ω) (u : ℝ) :
    laurentPGF X P u = ∫ ω, u ^ (X ω) ∂P := rfl

/-- Almost-everywhere equal integer-valued random variables have identical Laurent PGFs. -/
theorem laurentPGF_congr {X Y : Ω → ℤ} (hXY : X =ᵐ[P] Y) :
    laurentPGF X P = laurentPGF Y P := by
  funext u
  exact integral_congr_ae (hXY.fun_comp fun k : ℤ ↦ u ^ k)

/-- Identically distributed integer-valued random variables have identical Laurent PGFs. -/
theorem laurentPGF_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {X : Ω → ℤ} {Y : Ω' → ℤ} (hXY : IdentDistrib X Y P Q) :
    laurentPGF X P = laurentPGF Y Q := by
  funext u
  rw [laurentPGF_apply, laurentPGF_apply]
  exact (hXY.comp (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))).integral_eq

/-- The Laurent PGF of the zero measure vanishes everywhere. -/
@[simp, grind =]
theorem laurentPGF_zero_measure (X : Ω → ℤ) (u : ℝ) :
    laurentPGF X (0 : Measure Ω) u = 0 := by
  simp [laurentPGF_apply]

/-- Evaluating a Laurent PGF at $u = 1$ yields the real total mass `P.real Set.univ`. -/
@[simp, grind =]
theorem laurentPGF_one (X : Ω → ℤ) (P : Measure Ω) :
    laurentPGF X P 1 = P.real Set.univ := by
  simp [laurentPGF_apply]

/-- The Laurent PGF of a constant integer random variable `k` is `P.real Set.univ * u ^ k`. -/
@[simp]
theorem laurentPGF_const (k : ℤ) (P : Measure Ω) (u : ℝ) :
    laurentPGF (fun _ : Ω ↦ k) P u = P.real Set.univ * u ^ k := by
  simp [laurentPGF_apply]

/-- The Laurent PGF under a Dirac point mass evaluates directly to `u ^ X ω`. -/
@[simp, grind =]
theorem laurentPGF_dirac [MeasurableSingletonClass Ω] (X : Ω → ℤ) (ω : Ω) (u : ℝ) :
    laurentPGF X (Measure.dirac ω) u = u ^ (X ω) := by
  rw [laurentPGF_apply, integral_dirac]

/-- The Laurent PGF of an a.e.-measurable variable equals that of the identity on its pushforward
law. -/
theorem laurentPGF_map {X : Ω → ℤ} (hX : AEMeasurable X P) (u : ℝ) :
    laurentPGF id (P.map X) u = laurentPGF X P u := by
  rw [laurentPGF_apply, laurentPGF_apply,
    integral_map hX Measurable.of_discrete.aestronglyMeasurable]
  simp only [id_eq]

/-- Random variables with a prescribed integer law `ν` share the Laurent PGF of `ν`. -/
theorem HasLaw.laurentPGF_eq {X : Ω → ℤ} {ν : Measure ℤ} (hX : HasLaw X ν P) (u : ℝ) :
    laurentPGF X P u = laurentPGF id ν u := by
  rw [← hX.map_eq, laurentPGF_map hX.aemeasurable]

/-- For an $\mathbb{N}$-valued random variable cast into $\mathbb{Z}$, `laurentPGF` agrees with
`TauCeti.Probability.pgf` at every real parameter `u`. -/
theorem laurentPGF_natCast (X : Ω → ℕ) (P : Measure Ω) (u : ℝ) :
    laurentPGF (fun ω ↦ (X ω : ℤ)) P u = TauCeti.Probability.pgf X P u := by
  simp only [laurentPGF_apply, TauCeti.Probability.pgf_def, zpow_natCast]

/-- Negating an integer-valued random variable inverts the parameter `u` in its Laurent PGF. -/
theorem laurentPGF_neg (X : Ω → ℤ) (P : Measure Ω) (u : ℝ) :
    laurentPGF (-X) P u = laurentPGF X P u⁻¹ := by
  simp only [laurentPGF_apply, Pi.neg_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [zpow_neg, inv_zpow]

/-- Scaling an integer-valued random variable by `c : ℤ` raises the parameter `u` to the `c`-th
integer power. -/
theorem laurentPGF_const_mul (X : Ω → ℤ) (P : Measure Ω) (c : ℤ) (u : ℝ) :
    laurentPGF (fun ω ↦ c * X ω) P u = laurentPGF X P (u ^ c) := by
  simp only [laurentPGF_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [zpow_mul]

/-- Evaluating `laurentPGF` at `Real.exp t` recovers the moment-generating function of the real
cast `ω ↦ (X ω : ℝ)` at `t`. -/
theorem laurentPGF_exp_eq_mgf (X : Ω → ℤ) (P : Measure Ω) (t : ℝ) :
    laurentPGF X P (Real.exp t) = mgf (fun ω ↦ (X ω : ℝ)) P t := by
  simp only [laurentPGF_apply, mgf]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (exp_mul_intCast t (X ω)).symm

/-- The moment-generating function of the real pushforward of a measure on $\mathbb{Z}$ equals its
Laurent PGF at `Real.exp t`. -/
theorem mgf_id_map_intCast (ν : Measure ℤ) (t : ℝ) :
    mgf id (ν.map (Int.cast : ℤ → ℝ)) t = laurentPGF id ν (Real.exp t) := by
  rw [laurentPGF_exp_eq_mgf, mgf_id_map .of_discrete]
  rfl

end UnivariateBasic

section UnivariateSeries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On the real unit sphere $|u| = 1$, `ω ↦ u ^ (X ω)` is integrable under any finite measure. -/
theorem integrable_zpow_of_abs_eq_one [IsFiniteMeasure P] {X : Ω → ℤ} (hX : AEMeasurable X P)
    {u : ℝ} (hu : |u| = 1) :
    Integrable (fun ω ↦ u ^ (X ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k)).comp_aemeasurable hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  simp [Real.norm_eq_abs, hu]

/-- When $X \ge 0$ almost surely and $|u| \le 1$, `ω ↦ u ^ (X ω)` is integrable under any finite
measure. -/
theorem integrable_zpow_of_abs_le_one_of_nonneg [IsFiniteMeasure P] {X : Ω → ℤ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) {u : ℝ} (hu : |u| ≤ 1) :
    Integrable (fun ω ↦ u ^ (X ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k)).comp_aemeasurable hX).aestronglyMeasurable
    ?_
  filter_upwards [hX0] with ω hω
  rcases Int.eq_ofNat_of_zero_le hω with ⟨n, hn⟩
  rw [hn, zpow_natCast, Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg u) hu

/-- When $X \le 0$ almost surely and $1 \le |u|$, `ω ↦ u ^ (X ω)` is integrable under any finite
measure. -/
theorem integrable_zpow_of_one_le_abs_of_nonpos [IsFiniteMeasure P] {X : Ω → ℤ}
    (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, X ω ≤ 0) {u : ℝ} (hu : 1 ≤ |u|) :
    Integrable (fun ω ↦ u ^ (X ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k)).comp_aemeasurable hX).aestronglyMeasurable
    ?_
  filter_upwards [hX0] with ω hω
  rcases Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hω) with ⟨n, hn⟩
  have hXk : X ω = -(n : ℤ) := by omega
  rw [hXk, zpow_neg, zpow_natCast, Real.norm_eq_abs, abs_inv, abs_pow, ← inv_pow]
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hu)

/-- Under `AEMeasurable X P` and `Integrable (fun ω ↦ u ^ (X ω)) P`, the Laurent series
`∑' k : ℤ, P.real (X ⁻¹' {k}) * u ^ k` has sum `laurentPGF X P u`. -/
theorem hasSum_laurentPGF {X : Ω → ℤ} (hX : AEMeasurable X P) {u : ℝ}
    (hint : Integrable (fun ω ↦ u ^ (X ω)) P) :
    HasSum (fun k : ℤ ↦ P.real (X ⁻¹' {k}) * u ^ k) (laurentPGF X P u) := by
  have hint_map : Integrable (fun k : ℤ ↦ u ^ k) (P.map X) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hX).mpr hint
  have hsum_norm : Summable (fun k : ℤ ↦ (P.map X).real {k} * ‖u ^ k‖) :=
    summable_measureReal_mul_norm_of_integrable hint_map
  have hsum : Summable (fun k : ℤ ↦ (P.map X).real {k} * u ^ k) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using hsum_norm
  have hhas : HasSum (fun k : ℤ ↦ (P.map X).real {k} * u ^ k) (laurentPGF X P u) := by
    rw [← laurentPGF_map hX, laurentPGF_apply]
    simp only [id_eq]
    rw [integral_countable hint_map]
    simpa only [smul_eq_mul] using hsum.hasSum
  refine hhas.congr_fun fun k ↦ ?_
  simp only [Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k)]

/-- Under `AEMeasurable X P` and `Integrable (fun ω ↦ u ^ (X ω)) P`, `laurentPGF X P u` equals the
two-sided `tsum` `∑' k : ℤ, P.real (X ⁻¹' {k}) * u ^ k`. -/
theorem laurentPGF_eq_tsum {X : Ω → ℤ} (hX : AEMeasurable X P) {u : ℝ}
    (hint : Integrable (fun ω ↦ u ^ (X ω)) P) :
    laurentPGF X P u = ∑' k : ℤ, P.real (X ⁻¹' {k}) * u ^ k :=
  (hasSum_laurentPGF hX hint).tsum_eq.symm

/-- On the unit sphere $|u| = 1$ under a finite measure, the Laurent series
`∑' k : ℤ, P.real (X ⁻¹' {k}) * u ^ k` converges unconditionally to `laurentPGF X P u`. -/
theorem hasSum_laurentPGF_of_abs_eq_one [IsFiniteMeasure P] {X : Ω → ℤ} (hX : AEMeasurable X P)
    {u : ℝ} (hu : |u| = 1) :
    HasSum (fun k : ℤ ↦ P.real (X ⁻¹' {k}) * u ^ k) (laurentPGF X P u) :=
  hasSum_laurentPGF hX (integrable_zpow_of_abs_eq_one hX hu)

/-- On the unit sphere $|u| = 1$ under a finite measure, `laurentPGF X P u` equals
`∑' k : ℤ, P.real (X ⁻¹' {k}) * u ^ k`. -/
theorem laurentPGF_eq_tsum_of_abs_eq_one [IsFiniteMeasure P] {X : Ω → ℤ} (hX : AEMeasurable X P)
    {u : ℝ} (hu : |u| = 1) :
    laurentPGF X P u = ∑' k : ℤ, P.real (X ⁻¹' {k}) * u ^ k :=
  (hasSum_laurentPGF_of_abs_eq_one hX hu).tsum_eq.symm

/-- Evaluating `laurentPGF X P` at `u = -1` gives the alternating probability series
`∑' k : ℤ, P.real (X ⁻¹' {k}) * (-1) ^ k`. -/
theorem laurentPGF_neg_one_eq_tsum [IsFiniteMeasure P] {X : Ω → ℤ} (hX : AEMeasurable X P) :
    laurentPGF X P (-1) = ∑' k : ℤ, P.real (X ⁻¹' {k}) * (-1 : ℝ) ^ k :=
  laurentPGF_eq_tsum_of_abs_eq_one hX (by norm_num)

/-- For $|u| = 1$ under a finite measure, `|laurentPGF X P u| ≤ P.real Set.univ`. -/
theorem abs_laurentPGF_le_of_abs_eq_one [IsFiniteMeasure P] (X : Ω → ℤ) {u : ℝ} (hu : |u| = 1) :
    |laurentPGF X P u| ≤ P.real Set.univ := by
  rw [laurentPGF_apply, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := (1 : ℝ)) (f := fun ω ↦ u ^ (X ω))
    (ae_of_all P fun ω ↦ by simp [Real.norm_eq_abs, hu])
  simpa only [one_mul] using h

end UnivariateSeries

section UnivariateIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For independent `X, Y : Ω → ℤ` and `u ≠ 0` with integrable factor powers, `ω ↦ u ^ ((X + Y) ω)`
is integrable. -/
theorem IndepFun.integrable_zpow_add {X Y : Ω → ℤ} (hXY : IndepFun X Y P) {u : ℝ} (hu : u ≠ 0)
    (hXu : Integrable (fun ω ↦ u ^ (X ω)) P) (hYu : Integrable (fun ω ↦ u ^ (Y ω)) P) :
    Integrable (fun ω ↦ u ^ ((X + Y) ω)) P := by
  have hindep : IndepFun (fun ω ↦ u ^ (X ω)) (fun ω ↦ u ^ (Y ω)) P :=
    hXY.comp (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))
      (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))
  have heq : (fun ω ↦ u ^ ((X + Y) ω)) = fun ω ↦ u ^ (X ω) * u ^ (Y ω) := by
    ext ω
    exact zpow_add₀ hu (X ω) (Y ω)
  rw [heq]
  exact IndepFun.integrable_mul hindep hXu hYu

/-- Multiplicativity of `laurentPGF` over sums of two independent integer-valued random variables
for `u ≠ 0` and integrable factor powers. -/
theorem IndepFun.laurentPGF_add {X Y : Ω → ℤ} (hXY : IndepFun X Y P) {u : ℝ} (hu : u ≠ 0)
    (hXu : Integrable (fun ω ↦ u ^ (X ω)) P) (hYu : Integrable (fun ω ↦ u ^ (Y ω)) P) :
    laurentPGF (X + Y) P u = laurentPGF X P u * laurentPGF Y P u := by
  have hindep : IndepFun (fun ω ↦ u ^ (X ω)) (fun ω ↦ u ^ (Y ω)) P :=
    hXY.comp (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))
      (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))
  simp_rw [laurentPGF_apply, Pi.add_apply, zpow_add₀ hu]
  exact IndepFun.integral_mul_eq_mul_integral hindep hXu.aestronglyMeasurable
    hYu.aestronglyMeasurable

/-- Multiplicativity of `laurentPGF` over finite sums of mutually independent integer-valued random
variables for `u ≠ 0` and integrable factor powers. -/
theorem iIndepFun.laurentPGF_sum {ι : Type*} {X : ι → Ω → ℤ} (h_indep : iIndepFun X P)
    (s : Finset ι) {u : ℝ} (hu : u ≠ 0)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ u ^ (X i ω)) P) :
    laurentPGF (∑ i ∈ s, X i) P u = ∏ i ∈ s, laurentPGF (X i) P u := by
  classical
  let Y : s → Ω → ℝ := fun i ω ↦ u ^ (X i ω)
  have hY_indep : iIndepFun Y P := by
    have hXs : iIndepFun (fun i : s ↦ X i) P := iIndepFun.precomp Subtype.val_injective h_indep
    simpa only [Y, Function.comp_def] using
      hXs.comp (fun (_ : s) (k : ℤ) ↦ u ^ k) fun _ ↦ Measurable.of_discrete
  have hY_meas : ∀ i, AEStronglyMeasurable (Y i) P :=
    fun i ↦ (h_int i i.property).aestronglyMeasurable
  calc
    laurentPGF (∑ i ∈ s, X i) P u = ∫ ω, ∏ i : s, Y i ω ∂P := by
      rw [laurentPGF_apply]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [Y, Finset.sum_apply, Finset.prod_coe_sort s fun i ↦ u ^ (X i ω)]
      exact zpow_sum₀ s hu (fun i ↦ X i ω)
    _ = ∏ i : s, ∫ ω, Y i ω ∂P :=
      iIndepFun.integral_fun_prod_eq_prod_integral hY_indep hY_meas
    _ = ∏ i ∈ s, laurentPGF (X i) P u := by
      simpa only [Y, laurentPGF_apply] using
        (Finset.prod_coe_sort s fun i ↦ laurentPGF (X i) P u)

/-- Multiplicativity of `laurentPGF` over integer-weighted linear combinations of mutually
independent integer-valued random variables for `u ≠ 0` and integrable factor powers. -/
theorem iIndepFun.laurentPGF_sum_smul {ι : Type*} {X : ι → Ω → ℤ} (h_indep : iIndepFun X P)
    (s : Finset ι) (c : ι → ℤ) {u : ℝ} (hu : u ≠ 0)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ u ^ (c i * X i ω)) P) :
    laurentPGF (fun ω ↦ ∑ i ∈ s, c i * X i ω) P u =
      ∏ i ∈ s, laurentPGF (X i) P (u ^ c i) := by
  have h_indep_c : iIndepFun (fun i ω ↦ c i * X i ω) P := by
    simpa only [Function.comp_def] using
      h_indep.comp (fun i (k : ℤ) ↦ c i * k) fun _ ↦ Measurable.of_discrete
  have hsum : laurentPGF (∑ i ∈ s, fun ω ↦ c i * X i ω) P u =
      ∏ i ∈ s, laurentPGF (fun ω ↦ c i * X i ω) P u :=
    h_indep_c.laurentPGF_sum s hu h_int
  have h_eq : (fun ω ↦ ∑ i ∈ s, c i * X i ω) = ∑ i ∈ s, fun ω ↦ c i * X i ω := by
    ext ω
    simp only [Finset.sum_apply]
  rw [h_eq, hsum]
  exact Finset.prod_congr rfl fun i _ ↦ laurentPGF_const_mul (X i) P (c i) u

end UnivariateIndependence

end ProbabilityTheory

namespace MeasureTheory.Measure

open ProbabilityTheory in
/-- Convolution of measures on $\mathbb{Z}$ sends `laurentPGF` to multiplication for `u ≠ 0`
whenever both factor integrands are integrable. -/
theorem laurentPGF_conv (μ ν : Measure ℤ) {u : ℝ} (hu : u ≠ 0)
    (hμ : Integrable (fun k : ℤ ↦ u ^ k) μ) (hν : Integrable (fun k : ℤ ↦ u ^ k) ν) :
    laurentPGF id (μ ∗ ν) u = laurentPGF id μ u * laurentPGF id ν u := by
  have hconv : Integrable (fun k : ℤ ↦ u ^ k) (μ ∗ ν) := by
    rw [conv, integrable_map_measure .of_discrete .of_discrete]
    convert hμ.mul_prod hν using 1
    ext z
    exact zpow_add₀ hu z.1 z.2
  rw [laurentPGF_apply]
  simp only [id_eq]
  rw [integral_conv hconv]
  simp_rw [zpow_add₀ hu, integral_const_mul]
  rw [integral_mul_const, ← laurentPGF_apply, ← laurentPGF_apply]
  rfl

end MeasureTheory.Measure

namespace ProbabilityTheory

section UnivariateDifferentiation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For `0 < u`, membership of `Real.log u` in `interior (integrableExpSet (fun ω ↦ (X ω : ℝ)) P)`
is equivalent to local integrability of `ω ↦ v ^ (X ω)` on a neighborhood of `u`. -/
theorem mem_interior_integrableExpSet_log_iff (X : Ω → ℤ) (P : Measure Ω) {u : ℝ} (hu : 0 < u) :
    Real.log u ∈ interior (integrableExpSet (fun ω ↦ (X ω : ℝ)) P) ↔
      ∀ᶠ v in 𝓝 u, Integrable (fun ω ↦ v ^ (X ω)) P := by
  have heq : ∀ v : ℝ, 0 < v →
      (Integrable (fun ω ↦ v ^ (X ω)) P ↔
        Real.log v ∈ integrableExpSet (fun ω ↦ (X ω : ℝ)) P) := by
    intro v hv
    simp only [integrableExpSet, Set.mem_ofPred_eq]
    have hfun : (fun ω ↦ Real.exp (Real.log v * (X ω : ℝ))) = fun ω ↦ v ^ (X ω) := by
      ext ω
      rw [exp_mul_intCast, Real.exp_log hv]
    rw [hfun]
  constructor
  · intro hlog
    rw [mem_interior_iff_mem_nhds] at hlog
    have h1 : ∀ᶠ v in 𝓝 u, 0 < v := isOpen_Ioi.mem_nhds hu
    have h2 : ∀ᶠ v in 𝓝 u, Real.log v ∈ integrableExpSet (fun ω ↦ (X ω : ℝ)) P :=
      (Real.continuousAt_log hu.ne').eventually hlog
    filter_upwards [h1, h2] with v hv1 hv2
    exact (heq v hv1).mpr hv2
  · intro h
    rw [mem_interior_iff_mem_nhds]
    have hexp : Tendsto Real.exp (𝓝 (Real.log u)) (𝓝 u) := by
      simpa only [Real.exp_log hu] using Real.continuous_exp.tendsto (Real.log u)
    filter_upwards [hexp.eventually h] with t ht
    simpa only [integrableExpSet, Set.mem_ofPred_eq, exp_mul_intCast] using ht

/-- Differentiability of `laurentPGF X P` at `u > 0` when `Real.log u` lies in the interior of
the exponential integrability interval of `ω ↦ (X ω : ℝ)`. -/
theorem hasDerivAt_laurentPGF_of_mem_interior (X : Ω → ℤ) (P : Measure Ω) {u : ℝ} (hu : 0 < u)
    (hlog : Real.log u ∈ interior (integrableExpSet (fun ω ↦ (X ω : ℝ)) P)) :
    HasDerivAt (laurentPGF X P) (∫ ω, (X ω : ℝ) * u ^ (X ω - 1) ∂P) u := by
  have hmgf : HasDerivAt (mgf (fun ω ↦ (X ω : ℝ)) P)
      (∫ ω, (X ω : ℝ) * Real.exp (Real.log u * (X ω : ℝ)) ∂P) (Real.log u) :=
    hasDerivAt_mgf hlog
  have hcomp : HasDerivAt (fun v : ℝ ↦ mgf (fun ω ↦ (X ω : ℝ)) P (Real.log v))
      ((∫ ω, (X ω : ℝ) * Real.exp (Real.log u * (X ω : ℝ)) ∂P) * u⁻¹) u :=
    hmgf.comp u (Real.hasDerivAt_log hu.ne')
  have hevent : (fun v : ℝ ↦ mgf (fun ω ↦ (X ω : ℝ)) P (Real.log v)) =ᶠ[𝓝 u] laurentPGF X P := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    rw [← laurentPGF_exp_eq_mgf, Real.exp_log hv]
  have hderiv := (EventuallyEq.hasDerivAt_iff hevent).mp hcomp
  refine hderiv.congr_deriv ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [exp_mul_intCast, Real.exp_log hu, mul_assoc, ← zpow_neg_one, ← zpow_add₀ hu.ne',
    ← sub_eq_add_neg]

/-- Differentiability of `laurentPGF X P` at `u > 0` when `ω ↦ v ^ (X ω)` is integrable on a
neighborhood of `u`. -/
theorem hasDerivAt_laurentPGF (X : Ω → ℤ) (P : Measure Ω) {u : ℝ} (hu : 0 < u)
    (hint : ∀ᶠ v in 𝓝 u, Integrable (fun ω ↦ v ^ (X ω)) P) :
    HasDerivAt (laurentPGF X P) (∫ ω, (X ω : ℝ) * u ^ (X ω - 1) ∂P) u :=
  hasDerivAt_laurentPGF_of_mem_interior X P hu
    ((mem_interior_integrableExpSet_log_iff X P hu).mpr hint)

/-- Differentiability of `laurentPGF X P` on an open interval `Ioo a b ⊆ (0, ∞)` where
`ω ↦ v ^ (X ω)` is integrable. -/
theorem hasDerivAt_laurentPGF_of_mem_Ioo (X : Ω → ℤ) (P : Measure Ω) {a b u : ℝ} (ha : 0 < a)
    (hu : u ∈ Ioo a b) (hint : ∀ v ∈ Ioo a b, Integrable (fun ω ↦ v ^ (X ω)) P) :
    HasDerivAt (laurentPGF X P) (∫ ω, (X ω : ℝ) * u ^ (X ω - 1) ∂P) u :=
  hasDerivAt_laurentPGF X P (ha.trans hu.1)
    (Eventually.mono (isOpen_Ioo.mem_nhds hu) hint)

/-- Real analyticity of `laurentPGF X P` at `u > 0` when `ω ↦ v ^ (X ω)` is integrable on a
neighborhood of `u`. -/
theorem analyticAt_laurentPGF (X : Ω → ℤ) (P : Measure Ω) {u : ℝ} (hu : 0 < u)
    (hint : ∀ᶠ v in 𝓝 u, Integrable (fun ω ↦ v ^ (X ω)) P) :
    AnalyticAt ℝ (laurentPGF X P) u := by
  have hlog : Real.log u ∈ interior (integrableExpSet (fun ω ↦ (X ω : ℝ)) P) :=
    (mem_interior_integrableExpSet_log_iff X P hu).mpr hint
  have hmgf : AnalyticAt ℝ (mgf (fun ω ↦ (X ω : ℝ)) P) (Real.log u) := analyticAt_mgf hlog
  have hlog_ana : AnalyticAt ℝ Real.log u := (Real.contDiffAt_log.mpr hu.ne').analyticAt
  have hevent : (fun v : ℝ ↦ mgf (fun ω ↦ (X ω : ℝ)) P (Real.log v)) =ᶠ[𝓝 u] laurentPGF X P := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    rw [← laurentPGF_exp_eq_mgf, Real.exp_log hv]
  exact (hmgf.comp hlog_ana).congr hevent

/-- Derivative of `laurentPGF X P` at `u = 1` when `ω ↦ v ^ (X ω)` is integrable near `1`. -/
theorem hasDerivAt_laurentPGF_one (X : Ω → ℤ) (P : Measure Ω)
    (hint : ∀ᶠ v in 𝓝 (1 : ℝ), Integrable (fun ω ↦ v ^ (X ω)) P) :
    HasDerivAt (laurentPGF X P) (∫ ω, (X ω : ℝ) ∂P) 1 := by
  simpa using hasDerivAt_laurentPGF X P one_pos hint

/-- Evaluating `deriv (laurentPGF X P) 1` gives the expectation `∫ ω, (X ω : ℝ) ∂P` when
`ω ↦ v ^ (X ω)` is integrable near `1`. -/
theorem deriv_laurentPGF_one (X : Ω → ℤ) (P : Measure Ω)
    (hint : ∀ᶠ v in 𝓝 (1 : ℝ), Integrable (fun ω ↦ v ^ (X ω)) P) :
    deriv (laurentPGF X P) 1 = ∫ ω, (X ω : ℝ) ∂P :=
  (hasDerivAt_laurentPGF_one X P hint).deriv

end UnivariateDifferentiation

section ComplexAndUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The complex univariate Laurent probability generating function of `X : Ω → ℤ` with respect to
a measure `P`, defined as `z ↦ ∫ ω, z ^ (X ω) ∂P`. -/
def complexLaurentPGF (X : Ω → ℤ) (P : Measure Ω) (z : ℂ) : ℂ :=
  ∫ ω, z ^ (X ω) ∂P

/-- Function-level unfolding formula for `ProbabilityTheory.complexLaurentPGF`. -/
lemma complexLaurentPGF_def (X : Ω → ℤ) (P : Measure Ω) :
    complexLaurentPGF X P = fun z ↦ ∫ ω, z ^ (X ω) ∂P := (rfl)

/-- Pointwise integral formula for `ProbabilityTheory.complexLaurentPGF` (left untagged for
`simp`). -/
@[grind =]
lemma complexLaurentPGF_apply (X : Ω → ℤ) (P : Measure Ω) (z : ℂ) :
    complexLaurentPGF X P z = ∫ ω, z ^ (X ω) ∂P := rfl

/-- The complex Laurent PGF of the zero measure vanishes everywhere. -/
@[simp, grind =]
theorem complexLaurentPGF_zero_measure (X : Ω → ℤ) (z : ℂ) :
    complexLaurentPGF X (0 : Measure Ω) z = 0 := by
  simp [complexLaurentPGF_apply]

/-- Evaluating a complex Laurent PGF at `z = 1` gives the real total mass `P.real Set.univ`. -/
@[simp, grind =]
theorem complexLaurentPGF_one (X : Ω → ℤ) (P : Measure Ω) :
    complexLaurentPGF X P 1 = P.real Set.univ := by
  simp [complexLaurentPGF_apply]

/-- The complex Laurent PGF of a constant integer variable `k` is `P.real Set.univ * z ^ k`. -/
@[simp]
theorem complexLaurentPGF_const (k : ℤ) (P : Measure Ω) (z : ℂ) :
    complexLaurentPGF (fun _ : Ω ↦ k) P z = (P.real Set.univ : ℂ) * z ^ k := by
  simp [complexLaurentPGF_apply]

/-- The complex Laurent PGF under a Dirac point mass evaluates directly to `z ^ X ω`. -/
@[simp, grind =]
theorem complexLaurentPGF_dirac [MeasurableSingletonClass Ω] (X : Ω → ℤ) (ω : Ω) (z : ℂ) :
    complexLaurentPGF X (Measure.dirac ω) z = z ^ (X ω) := by
  rw [complexLaurentPGF_apply, integral_dirac]

/-- On real parameters `u : ℝ`, `complexLaurentPGF` agrees with the complex cast of `laurentPGF`.
-/
theorem complexLaurentPGF_ofReal (X : Ω → ℤ) (P : Measure Ω) (u : ℝ) :
    complexLaurentPGF X P u = (laurentPGF X P u : ℂ) := by
  rw [complexLaurentPGF_apply, laurentPGF_apply]
  simp_rw [← Complex.ofReal_zpow]
  exact integral_ofReal

/-- The complex Laurent PGF of an a.e.-measurable variable equals that of the identity on its
pushforward law. -/
theorem complexLaurentPGF_map {X : Ω → ℤ} (hX : AEMeasurable X P) (z : ℂ) :
    complexLaurentPGF id (P.map X) z = complexLaurentPGF X P z := by
  rw [complexLaurentPGF_apply, complexLaurentPGF_apply,
    integral_map hX Measurable.of_discrete.aestronglyMeasurable]
  simp only [id_eq]

/-- On the complex unit circle `‖z‖ = 1`, `ω ↦ z ^ (X ω)` is integrable under any finite
measure. -/
theorem integrable_zpow_complex_of_norm_eq_one [IsFiniteMeasure P] {X : Ω → ℤ}
    (hX : AEMeasurable X P) {z : ℂ} (hz : ‖z‖ = 1) :
    Integrable (fun ω ↦ z ^ (X ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete (f := fun k : ℤ ↦ z ^ k)).comp_aemeasurable hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  simp [norm_zpow, hz]

/-- On the complex unit circle `‖z‖ = 1` under a finite measure, the Laurent series
`∑' k : ℤ, (P.real (X ⁻¹' {k}) : ℂ) * z ^ k` converges to `complexLaurentPGF X P z`. -/
theorem hasSum_complexLaurentPGF_of_norm_eq_one [IsFiniteMeasure P] {X : Ω → ℤ}
    (hX : AEMeasurable X P) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun k : ℤ ↦ (P.real (X ⁻¹' {k}) : ℂ) * z ^ k) (complexLaurentPGF X P z) := by
  have hint_map : Integrable (fun k : ℤ ↦ z ^ k) (P.map X) :=
    integrable_zpow_complex_of_norm_eq_one aemeasurable_id hz
  have hsum_norm : Summable (fun k : ℤ ↦ (P.map X).real {k} * ‖z ^ k‖) :=
    summable_measureReal_mul_norm_of_integrable hint_map
  have hsum : Summable (fun k : ℤ ↦ ((P.map X).real {k} : ℂ) * z ^ k) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg] using hsum_norm
  have hhas : HasSum (fun k : ℤ ↦ ((P.map X).real {k} : ℂ) * z ^ k) (complexLaurentPGF X P z) := by
    rw [← complexLaurentPGF_map hX, complexLaurentPGF_apply]
    simp only [id_eq]
    rw [integral_countable hint_map]
    simpa only [Complex.real_smul] using hsum.hasSum
  refine hhas.congr_fun fun k ↦ ?_
  simp only [Measure.real, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k)]

/-- Evaluating `complexLaurentPGF` on the unit circle at `Complex.exp (θ * Complex.I)` recovers the
characteristic function of the real pushforward `P.map (fun ω ↦ (X ω : ℝ))` at `θ`. -/
theorem complexLaurentPGF_exp_mul_I {X : Ω → ℤ} (hX : AEMeasurable X P) (θ : ℝ) :
    complexLaurentPGF X P (Complex.exp ((θ : ℂ) * Complex.I)) =
      charFun (P.map (fun ω ↦ (X ω : ℝ))) θ := by
  rw [complexLaurentPGF_apply, charFun_apply_real,
    integral_map (φ := fun ω ↦ (X ω : ℝ))
      (f := fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I))
      (Measurable.of_discrete.aemeasurable.comp_aemeasurable hX) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← cexp_intCast_mul_I]
  congr 1
  push_cast
  ring

/-- A finite measure on $\mathbb{Z}$ is uniquely determined by its complex Laurent PGF on the unit
circle `‖z‖ = 1` (requiring no moment assumptions). -/
theorem measure_eq_of_complexLaurentPGF_sphere_eq {μ ν : Measure ℤ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, ‖z‖ = 1 → complexLaurentPGF id μ z = complexLaurentPGF id ν z) :
    μ = ν := by
  refine measurableEmbedding_intCast.map_injective ?_
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  have hmap : ∀ ρ : Measure ℤ,
      charFun (ρ.map (Int.cast : ℤ → ℝ)) θ =
        complexLaurentPGF id ρ (Complex.exp ((θ : ℂ) * Complex.I)) := fun ρ ↦ by
    simpa only [id_eq] using (complexLaurentPGF_exp_mul_I aemeasurable_id θ).symm
  rw [hmap μ, hmap ν]
  exact h _ (Complex.norm_exp_ofReal_mul_I θ)

/-- Two a.e.-measurable integer-valued random variables on finite measure spaces are identically
distributed if their complex Laurent PGFs coincide on the unit circle `‖z‖ = 1`. -/
theorem identDistrib_of_complexLaurentPGF_sphere_eq {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → ℤ} {Y : Ω' → ℤ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h : ∀ z : ℂ, ‖z‖ = 1 → complexLaurentPGF X P z = complexLaurentPGF Y Q z) :
    IdentDistrib X Y P Q := by
  have := P.isFiniteMeasure_map X
  have := Q.isFiniteMeasure_map Y
  refine ⟨hX, hY, measure_eq_of_complexLaurentPGF_sphere_eq fun z hz ↦ ?_⟩
  rw [complexLaurentPGF_map hX, complexLaurentPGF_map hY]
  exact h z hz

/-- A measure on $\mathbb{Z}$ whose real Laurent PGF is locally integrable near `1` is
uniquely determined among finite measures by the germ of `laurentPGF id ·` at `1`. -/
theorem measure_eq_of_laurentPGF_eventuallyEq {μ ν : Measure ℤ}
    [IsFiniteMeasure ν] (hμ : ∀ᶠ u in 𝓝 (1 : ℝ), Integrable (fun k : ℤ ↦ u ^ k) μ)
    (heq : laurentPGF id μ =ᶠ[𝓝 (1 : ℝ)] laurentPGF id ν) :
    μ = ν := by
  refine measurableEmbedding_intCast.map_injective ?_
  have hlog : (0 : ℝ) ∈ interior (integrableExpSet id (μ.map (Int.cast : ℤ → ℝ))) := by
    rw [← Real.log_one]
    have hlog_id : Real.log 1 ∈ interior (integrableExpSet (Int.cast : ℤ → ℝ) μ) :=
      (mem_interior_integrableExpSet_log_iff id μ one_pos).mpr hμ
    have heq_set : integrableExpSet id (μ.map (Int.cast : ℤ → ℝ)) =
        integrableExpSet (Int.cast : ℤ → ℝ) μ := by
      ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
      exact integrable_map_measure (by fun_prop) Measurable.of_discrete.aemeasurable
    rwa [heq_set]
  have hmgf : mgf id (μ.map (Int.cast : ℤ → ℝ)) =ᶠ[𝓝 (0 : ℝ)]
      mgf id (ν.map (Int.cast : ℤ → ℝ)) := by
    have hexp : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa only [Real.exp_zero] using Real.continuous_exp.tendsto 0
    filter_upwards [hexp.eventually heq] with t ht
    rw [mgf_id_map_intCast, mgf_id_map_intCast]
    exact ht
  exact TauCeti.Measure.ext_of_mgf hlog hmgf

/-- A measure on $\mathbb{Z}$ whose real Laurent PGF is integrable on an open interval
`Ioo a b` containing `1` (`a < 1 < b`) is uniquely determined among finite measures by its
values on `Ioo a b`. -/
theorem measure_eq_of_laurentPGF_eqOn_Ioo {μ ν : Measure ℤ}
    [IsFiniteMeasure ν] {a b : ℝ} (ha1 : a < 1) (h1b : 1 < b)
    (hμ : ∀ u ∈ Ioo a b, Integrable (fun k : ℤ ↦ u ^ k) μ)
    (heq : EqOn (laurentPGF id μ) (laurentPGF id ν) (Ioo a b)) :
    μ = ν :=
  measure_eq_of_laurentPGF_eventuallyEq (Eventually.mono (Ioo_mem_nhds ha1 h1b) hμ)
    (eventuallyEq_of_mem (Ioo_mem_nhds ha1 h1b) heq)

/-- Two a.e.-measurable integer-valued random variables (with `Q` finite) are identically
distributed if `u ↦ u ^ X` is locally integrable near `1` under `P` and their real Laurent PGFs
agree near `1`. -/
theorem identDistrib_of_laurentPGF_eventuallyEq {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsFiniteMeasure Q] {X : Ω → ℤ} {Y : Ω' → ℤ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hX_int : ∀ᶠ u in 𝓝 (1 : ℝ), Integrable (fun ω ↦ u ^ (X ω)) P)
    (heq : laurentPGF X P =ᶠ[𝓝 (1 : ℝ)] laurentPGF Y Q) :
    IdentDistrib X Y P Q := by
  have := Q.isFiniteMeasure_map Y
  refine ⟨hX, hY, measure_eq_of_laurentPGF_eventuallyEq ?_ ?_⟩
  · filter_upwards [hX_int] with u hu
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hX).mpr hu
  · filter_upwards [heq] with u hu
    rw [laurentPGF_map hX, laurentPGF_map hY]
    exact hu

/-- Two a.e.-measurable integer-valued random variables (with `Q` finite) are identically
distributed if `u ↦ u ^ X` is integrable on an open interval `Ioo a b` (`a < 1 < b`) under `P`
and their real Laurent PGFs agree on `Ioo a b`. -/
theorem identDistrib_of_laurentPGF_eqOn_Ioo {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsFiniteMeasure Q] {X : Ω → ℤ} {Y : Ω' → ℤ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q) {a b : ℝ} (ha1 : a < 1) (h1b : 1 < b)
    (hX_int : ∀ u ∈ Ioo a b, Integrable (fun ω ↦ u ^ (X ω)) P)
    (heq : EqOn (laurentPGF X P) (laurentPGF Y Q) (Ioo a b)) :
    IdentDistrib X Y P Q :=
  identDistrib_of_laurentPGF_eventuallyEq hX hY
    (Eventually.mono (Ioo_mem_nhds ha1 h1b) hX_int)
    (eventuallyEq_of_mem (Ioo_mem_nhds ha1 h1b) heq)

end ComplexAndUniqueness

section SkellamAndPoisson

/-- Every real power `n ↦ t ^ n` is integrable under `poissonMeasure r` (including `t ≤ 0`). -/
theorem integrable_pow_poissonMeasure_real (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ ↦ t ^ n) (poissonMeasure r) := by
  by_cases ht : t = 0
  · subst ht
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun n ↦ ?_)
    cases n <;> simp
  · have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hmap := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r (Real.log |t|)
    have hnat : Integrable (fun n : ℕ ↦ Real.exp (Real.log |t| * (n : ℝ))) (poissonMeasure r) :=
      (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (Real.log |t| * x))
        (by fun_prop) Measurable.of_discrete.aemeasurable).mp hmap
    refine hnat.mono' Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, mul_comm, Real.exp_natCast_mul, Real.exp_log ht_pos]

/-- The Laurent PGF of `Nat.cast : ℕ → ℤ` under `poissonMeasure r` is `Real.exp (r * (t - 1))`. -/
theorem laurentPGF_natCast_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    laurentPGF (Nat.cast : ℕ → ℤ) (poissonMeasure r) t = Real.exp ((r : ℝ) * (t - 1)) := by
  rw [laurentPGF_natCast]
  simpa [TauCeti.Probability.pgf_def] using TauCeti.Probability.pgf_poissonMeasure r t

/-- For every nonzero `u : ℝ`, `k ↦ u ^ k` is integrable under
`TauCeti.Probability.skellamMeasure r₁ r₂`. -/
theorem integrable_zpow_skellamMeasure (r₁ r₂ : ℝ≥0) {u : ℝ} (hu : u ≠ 0) :
    Integrable (fun k : ℤ ↦ u ^ k) (TauCeti.Probability.skellamMeasure r₁ r₂) := by
  rw [TauCeti.Probability.skellamMeasure_def,
    integrable_map_measure Measurable.of_discrete.aestronglyMeasurable .of_discrete]
  have hprod : Integrable (fun z : ℕ × ℕ ↦ u ^ z.1 * (u⁻¹) ^ z.2)
      ((poissonMeasure r₁).prod (poissonMeasure r₂)) :=
    (integrable_pow_poissonMeasure_real r₁ u).mul_prod (integrable_pow_poissonMeasure_real r₂ u⁻¹)
  refine hprod.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [sub_eq_add_neg, zpow_add₀ hu, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]

/-- Exact Laurent PGF of `TauCeti.Probability.skellamMeasure r₁ r₂` at every nonzero `u : ℝ`
(both positive and negative). -/
@[simp, grind =]
theorem laurentPGF_skellamMeasure (r₁ r₂ : ℝ≥0) {u : ℝ} (hu : u ≠ 0) :
    laurentPGF id (TauCeti.Probability.skellamMeasure r₁ r₂) u =
      Real.exp ((r₁ : ℝ) * (u - 1) + (r₂ : ℝ) * (u⁻¹ - 1)) := by
  rw [laurentPGF_apply]
  simp only [id_eq]
  rw [TauCeti.Probability.skellamMeasure_def,
    integral_map .of_discrete Measurable.of_discrete.aestronglyMeasurable]
  have hfun : (fun z : ℕ × ℕ ↦ u ^ ((z.1 : ℤ) - (z.2 : ℤ))) =
      fun z : ℕ × ℕ ↦ u ^ z.1 * (u⁻¹) ^ z.2 := by
    ext z
    rw [sub_eq_add_neg, zpow_add₀ hu, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
  rw [hfun, integral_prod_mul (fun n : ℕ ↦ u ^ n) (fun m : ℕ ↦ (u⁻¹) ^ m)]
  have hpgf₁ : (∫ x : ℕ, u ^ x ∂poissonMeasure r₁) = Real.exp ((r₁ : ℝ) * (u - 1)) := by
    simpa [TauCeti.Probability.pgf_def] using TauCeti.Probability.pgf_poissonMeasure r₁ u
  have hpgf₂ : (∫ y : ℕ, (u⁻¹) ^ y ∂poissonMeasure r₂) = Real.exp ((r₂ : ℝ) * (u⁻¹ - 1)) := by
    simpa [TauCeti.Probability.pgf_def] using TauCeti.Probability.pgf_poissonMeasure r₂ u⁻¹
  rw [hpgf₁, hpgf₂, ← Real.exp_add]

/-- A finite-measure integer random variable whose Laurent PGF agrees with that of
`skellamMeasure r₁ r₂` on an open interval `Ioo a b` (`0 < a < 1 < b`) has law
`skellamMeasure r₁ r₂`. -/
theorem hasLaw_skellamMeasure_of_laurentPGF_eqOn_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℤ} (hX : AEMeasurable X P)
    (r₁ r₂ : ℝ≥0) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (h1b : 1 < b)
    (heq : EqOn (laurentPGF X P) (laurentPGF id (TauCeti.Probability.skellamMeasure r₁ r₂))
      (Ioo a b)) :
    HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P := by
  have hident : IdentDistrib X id P (TauCeti.Probability.skellamMeasure r₁ r₂) :=
    (identDistrib_of_laurentPGF_eqOn_Ioo (a := a) (b := b)
      aemeasurable_id hX ha1 h1b
      (fun u hu ↦ integrable_zpow_skellamMeasure r₁ r₂ (ha.trans hu.1).ne')
      heq.symm).symm
  exact ⟨hX, by simpa using hident.map_eq⟩

/-- Independent Skellam random variables add by summing their respective Poisson rates, proved via
`IndepFun.laurentPGF_add` and Laurent PGF uniqueness. -/
theorem IndepFun.hasLaw_add_skellamMeasure_of_laurentPGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℤ} {r₁ r₂ s₁ s₂ : ℝ≥0} (hXY : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.skellamMeasure r₁ r₂) P)
    (hY : HasLaw Y (TauCeti.Probability.skellamMeasure s₁ s₂) P) :
    HasLaw (X + Y) (TauCeti.Probability.skellamMeasure (r₁ + s₁) (r₂ + s₂)) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine hasLaw_skellamMeasure_of_laurentPGF_eqOn_Ioo (hX.aemeasurable.add hY.aemeasurable)
    (r₁ + s₁) (r₂ + s₂) (a := 1 / 2) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    fun u hu ↦ ?_
  have hu_ne : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
  have hXint : Integrable (fun ω ↦ u ^ (X ω)) P :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hX.aemeasurable).mp
      (hX.map_eq ▸ integrable_zpow_skellamMeasure r₁ r₂ hu_ne)
  have hYint : Integrable (fun ω ↦ u ^ (Y ω)) P :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hY.aemeasurable).mp
      (hY.map_eq ▸ integrable_zpow_skellamMeasure s₁ s₂ hu_ne)
  rw [hXY.laurentPGF_add hu_ne hXint hYint, hX.laurentPGF_eq, hY.laurentPGF_eq,
    laurentPGF_skellamMeasure r₁ r₂ hu_ne, laurentPGF_skellamMeasure s₁ s₂ hu_ne,
    laurentPGF_skellamMeasure (r₁ + s₁) (r₂ + s₂) hu_ne, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Convolution of two Skellam laws adds both rate parameters, proved via
`Measure.laurentPGF_conv` and Laurent PGF uniqueness. -/
theorem skellamMeasure_conv_eq_of_laurentPGF (r₁ r₂ s₁ s₂ : ℝ≥0) :
    TauCeti.Probability.skellamMeasure r₁ r₂ ∗ TauCeti.Probability.skellamMeasure s₁ s₂ =
      TauCeti.Probability.skellamMeasure (r₁ + s₁) (r₂ + s₂) := by
  refine measure_eq_of_laurentPGF_eqOn_Ioo (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hu_ne : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    rw [Measure.conv, integrable_map_measure .of_discrete .of_discrete]
    have hprod := (integrable_zpow_skellamMeasure r₁ r₂ hu_ne).mul_prod
      (integrable_zpow_skellamMeasure s₁ s₂ hu_ne)
    refine hprod.congr (Eventually.of_forall fun z ↦ ?_)
    exact (zpow_add₀ hu_ne z.1 z.2).symm
  · have hu_ne : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    rw [Measure.laurentPGF_conv _ _ hu_ne (integrable_zpow_skellamMeasure r₁ r₂ hu_ne)
      (integrable_zpow_skellamMeasure s₁ s₂ hu_ne),
      laurentPGF_skellamMeasure r₁ r₂ hu_ne, laurentPGF_skellamMeasure s₁ s₂ hu_ne,
      laurentPGF_skellamMeasure (r₁ + s₁) (r₂ + s₂) hu_ne, ← Real.exp_add]
    congr 1
    push_cast
    ring

end SkellamAndPoisson

section Witnesses

/-- Positive witness: `laurentPGF id (skellamMeasure 2 3) 2 = Real.exp (1 / 2)`. -/
theorem laurentPGF_skellamMeasure_two_three_two :
    laurentPGF id (TauCeti.Probability.skellamMeasure 2 3) 2 = Real.exp (1 / 2) := by
  rw [laurentPGF_skellamMeasure 2 3 (by norm_num)]
  norm_num

/-- Positive negative-parameter witness: `laurentPGF id (skellamMeasure 2 3) (-2) =
Real.exp (-21 / 2)`. -/
theorem laurentPGF_skellamMeasure_two_three_neg_two :
    laurentPGF id (TauCeti.Probability.skellamMeasure 2 3) (-2) = Real.exp (-21 / 2) := by
  rw [laurentPGF_skellamMeasure 2 3 (by norm_num)]
  norm_num

private lemma hasSum_telescope_nat :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))) 1 := by
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)) =
      1 - 1 / (N + 1 : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  simp_rw [htel]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma hasSum_bilateral_heavy_tail :
    HasSum (fun k : ℤ ↦ (2 / 3 : ℝ) / ((k.natAbs + 1 : ℝ) * (k.natAbs + 2 : ℝ))) 1 := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun k ↦ Int.casesOn k Sum.inl Sum.inr
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun k ↦ by cases k <;> rfl }
  rw [← e.hasSum_iff]
  have hL : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))) (2 / 3 : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm] using hasSum_telescope_nat.mul_left (2 / 3 : ℝ)
  have hR_tail : HasSum (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ)))
      (1 / 2 : ℝ) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_telescope_nat
    norm_num at hshift
    simpa [Nat.cast_add, Nat.cast_one] using hshift
  have hR : HasSum
      (fun m : ℕ ↦ (2 / 3 : ℝ) / (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ)))
      (1 / 3 : ℝ) := by
    convert hR_tail.mul_left (2 / 3 : ℝ) using 1
    · ext m; ring
    · norm_num
  have hsum : HasSum (Sum.elim (fun n : ℕ ↦ (2 / 3 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ)))
      (fun m : ℕ ↦ (2 / 3 : ℝ) / (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ))))
      (2 / 3 + 1 / 3) := hL.sum hR
  norm_num at hsum
  refine hsum.congr_fun fun x ↦ ?_
  dsimp only [Function.comp_apply, e]
  cases x with
  | inl n => simp [Equiv.coe_fn_mk]
  | inr m =>
    simp only [Equiv.coe_fn_mk, Sum.elim_inr, Int.natAbs_negSucc]
    push_cast
    ring

/-- Bilateral heavy-tailed probability mass function on $\mathbb{Z}$ with weights
$p(k) = \frac{2}{3(|k| + 1)(|k| + 2)}$, which charges every integer while failing exponential
integrability at every $u \notin \{-1, 1\}$. -/
def bilateralHeavyTailPMF : PMF ℤ :=
  ⟨fun k : ℤ ↦ ENNReal.ofReal ((2 / 3 : ℝ) / ((k.natAbs + 1 : ℝ) * (k.natAbs + 2 : ℝ))), by
    let u : ℤ → ℝ≥0 := fun k ↦
      ⟨(2 / 3 : ℝ) / ((k.natAbs + 1 : ℝ) * (k.natAbs + 2 : ℝ)), by positivity⟩
    have h_eq : (fun k : ℤ ↦ ENNReal.ofReal
        ((2 / 3 : ℝ) / ((k.natAbs + 1 : ℝ) * (k.natAbs + 2 : ℝ)))) =
        fun k : ℤ ↦ (u k : ℝ≥0∞) :=
      funext fun _ ↦ ENNReal.ofReal_eq_coe_nnreal (by positivity)
    rw [h_eq]
    exact ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hasSum_bilateral_heavy_tail)⟩

private lemma bilateralHeavyTailPMF_toMeasure_real_singleton (k : ℤ) :
    bilateralHeavyTailPMF.toMeasure.real {k} =
      (2 / 3 : ℝ) / ((k.natAbs + 1 : ℝ) * (k.natAbs + 2 : ℝ)) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
  dsimp [bilateralHeavyTailPMF]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Negative witness: `k ↦ 2 ^ k` fails integrability under `bilateralHeavyTailPMF.toMeasure`. -/
theorem not_integrable_zpow_two_bilateralHeavyTailPMF :
    ¬ Integrable (fun k : ℤ ↦ (2 : ℝ) ^ k) bilateralHeavyTailPMF.toMeasure := by
  intro hint
  have hsum : Summable (fun k : ℤ ↦ bilateralHeavyTailPMF.toMeasure.real {k} * ‖(2 : ℝ) ^ k‖) :=
    summable_measureReal_mul_norm_of_integrable hint
  have hcomp : Summable (fun n : ℕ ↦
      bilateralHeavyTailPMF.toMeasure.real {(n : ℤ)} * ‖(2 : ℝ) ^ (n : ℤ)‖) :=
    hsum.comp_injective Int.ofNat_injective
  have hlt : ∀ n : ℕ, (1 / 9 : ℝ) ≤
      bilateralHeavyTailPMF.toMeasure.real {(n : ℤ)} * ‖(2 : ℝ) ^ (n : ℤ)‖ := by
    intro n
    rw [bilateralHeavyTailPMF_toMeasure_real_singleton, Real.norm_eq_abs,
      abs_of_pos (zpow_pos two_pos _), zpow_natCast, Int.natAbs_natCast]
    have hpow : ((n + 1 : ℝ) * (n + 2 : ℝ)) ≤ 6 * (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        cases n with
        | zero => norm_num
        | succ m =>
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hstep : ((m + 1 : ℕ) + 2 : ℝ) * ((m + 1 : ℕ) + 3 : ℝ) ≤
              2 * (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ)) := by
            push_cast
            nlinarith
          calc ((↑(m + 2) + 1 : ℝ) * (↑(m + 2) + 2 : ℝ))
              = ((m + 1 : ℕ) + 2 : ℝ) * ((m + 1 : ℕ) + 3 : ℝ) := by push_cast; ring
            _ ≤ 2 * (((m + 1 : ℕ) + 1 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ)) := hstep
            _ ≤ 2 * (6 * (2 : ℝ) ^ (m + 1)) := by linarith
            _ = 6 * (2 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring
    have hden : (0 : ℝ) < (n + 1 : ℝ) * (n + 2 : ℝ) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  have hzero : Tendsto (fun n : ℕ ↦
      bilateralHeavyTailPMF.toMeasure.real {(n : ℤ)} * ‖(2 : ℝ) ^ (n : ℤ)‖) atTop (𝓝 0) :=
    hcomp.tendsto_atTop_zero
  have hlim : (1 / 9 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Eventually.of_forall hlt)
  norm_num at hlim

/-- Negative witness on the left tail: `k ↦ (2⁻¹) ^ k` also fails integrability under
`bilateralHeavyTailPMF.toMeasure`. -/
theorem not_integrable_zpow_half_bilateralHeavyTailPMF :
    ¬ Integrable (fun k : ℤ ↦ (2⁻¹ : ℝ) ^ k) bilateralHeavyTailPMF.toMeasure := by
  intro hint
  have hneg : Integrable (fun k : ℤ ↦ (2 : ℝ) ^ k) bilateralHeavyTailPMF.toMeasure := by
    have hsymm : bilateralHeavyTailPMF.toMeasure.map Neg.neg = bilateralHeavyTailPMF.toMeasure := by
      refine Measure.ext_of_singleton fun k ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
      have hpre : (Neg.neg ⁻¹' ({k} : Set ℤ)) = {-k} := by ext x; simp
      rw [hpre, PMF.toMeasure_apply_singleton _ (-k) (measurableSet_singleton (-k))]
      have hpmf : ∀ m : ℤ, bilateralHeavyTailPMF m =
          ENNReal.ofReal ((2 / 3 : ℝ) / ((m.natAbs + 1 : ℝ) * (m.natAbs + 2 : ℝ))) := fun _ ↦ rfl
      rw [hpmf (-k), hpmf k, Int.natAbs_neg]
    have hmp : MeasurePreserving Neg.neg bilateralHeavyTailPMF.toMeasure
        bilateralHeavyTailPMF.toMeasure := ⟨Measurable.of_discrete, hsymm⟩
    have hneg_emb : MeasurableEmbedding (Neg.neg : ℤ → ℤ) :=
      Measurable.of_discrete.measurableEmbedding neg_injective
    have hint_neg : Integrable (fun k : ℤ ↦ (2⁻¹ : ℝ) ^ (-k))
        bilateralHeavyTailPMF.toMeasure :=
      (hmp.integrable_comp_emb hneg_emb).mpr hint
    refine hint_neg.congr (Eventually.of_forall fun k ↦ ?_)
    simp [zpow_neg]
  exact not_integrable_zpow_two_bilateralHeavyTailPMF hneg

/-- Existential negative witness: there exists a `PMF ℤ` whose Laurent integrand at `u = 2` is
not integrable. -/
theorem exists_pmf_not_integrable_zpow_two :
    ∃ p : PMF ℤ, ¬ Integrable (fun k : ℤ ↦ (2 : ℝ) ^ k) p.toMeasure :=
  ⟨bilateralHeavyTailPMF, not_integrable_zpow_two_bilateralHeavyTailPMF⟩

/-- Existential probability-measure negative witness on $\mathbb{Z}$ whose Laurent integrand at
`u = 2` is not integrable. -/
theorem exists_isProbabilityMeasure_not_integrable_zpow_two :
    ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ ¬ Integrable (fun k : ℤ ↦ (2 : ℝ) ^ k) μ :=
  ⟨bilateralHeavyTailPMF.toMeasure, inferInstance, not_integrable_zpow_two_bilateralHeavyTailPMF⟩

end Witnesses

end ProbabilityTheory
