module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multidimensional Sobolev Lusin–Lipschitz Exhaustion and Bouleau–Hirsch Absolute Continuity

This module establishes the finite-dimensional analytic engine behind the Bouleau–Hirsch
criterion for existence of densities of Sobolev mappings (`1 ≤ p < ∞`), under standard Lean axioms:

1. **Dyadic Riesz-potential and `C¹` maximal-function oscillation bounds**: for any `C¹` map
   `φ : E → F` on a finite-dimensional real normed space `E` with an additive Haar measure `μ`,
   $$\|\varphi(x) - \varphi(y)\|_e \le C_n \|x - y\|_e
     \bigl(M_\mu(D\varphi)(x) + M_\mu(D\varphi)(y)\bigr),$$
   with explicit dimensional constant `sobolevMaximalOscConst n = 3 ^ (n + 1)` independent of `μ`.
2. **Whole-space `W^{1,p}` oscillation bound (`1 ≤ p < ∞`)**: passing to a smooth compactly
   supported approximating sequence via `TauCeti.W1p.denseRange_ofTestFunctionₗ_top` and
   Borel–Cantelli (using weak-type `(1,1)` at `p = 1` and strong-type `(p,p)` for `1 < p < ∞`)
   yields a full-measure measurable set `G` on which the same pointwise maximal-function
   oscillation bound holds for `W1p.value u` and `W1p.gradient u`.
3. **Lusin–Lipschitz exhaustion**: sublevel sets of the maximal function partition `G` into an
   increasing measurable exhaustion `(S L)` on each of which `W1p.value u` extends via
   `LipschitzOnWith.extend_real` to a globally Lipschitz function `v L` whose classical derivative
   exists almost everywhere (by Rademacher's theorem) and matches `W1p.gradient u` a.e. on `S L`
   (by locality of weak gradients on coincidence sets, `TauCeti.W1p.gradient_ae_eq_on_eq`).
4. **Finite-dimensional Bouleau–Hirsch absolute continuity**: applying the area formula with
   multiplicity (`TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard`) on each
   exhaustion piece proves that for `u : Fin n → W1p volume ⊤ p` (`1 ≤ p < ∞`) and any
   `μ ≪ volume`, the pushforward of `μ` restricted to the non-degenerate Jacobian locus
   `{x | det (∇ u_i(x))_j ≠ 0}` is absolutely continuous with respect to Lebesgue measure.
5. **Local `W^{1,p}` and Gaussian Bouleau–Hirsch corollaries**: smooth compact cutoffs
   (`TauCeti.W1p.localizeL`) extend the criterion to locally `W^{1,p}` maps on `Fin n → ℝ`
   pushed forward under any `μ ≪ volume`, in particular the standard product Gaussian measure.
6. **Positive and sharpness witnesses**: the nonlinear quadratic shear
   `(x₀, x₁) ↦ (x₀, x₁ + x₀²)` on `Fin 2 → ℝ` satisfies the local `W^{1,2}` criterion with
   Jacobian determinant identically `1` and has an absolutely continuous Gaussian pushforward,
   whereas the constant zero map satisfies all local `W^{1,2}` hypotheses with vanishing Jacobian
   determinant and fails absolute continuity.

## Main declarations

* `Sobolev.sobolevMaximalOscConst`, `Sobolev.sobolevMaximalOscConst_pos`: explicit dimensional
  oscillation constant `3 ^ (n + 1)`.
* `Sobolev.setLIntegral_ball_enorm_mul_rpow_le_maximalFunction`: dyadic annular bound for the
  local Riesz potential by the centred Hardy–Littlewood maximal function.
* `Sobolev.enorm_sub_le_maximalFunction_fderiv_of_contDiff`,
  `Sobolev.enorm_sub_le_maximalFunction_gradient_of_contDiff`: pointwise maximal-function
  oscillation inequality for `C¹` functions.
* `Sobolev.W1p.exists_fullMeasure_oscillation_bound`: full-measure pointwise maximal-function
  oscillation inequality for `W1p μ ⊤ p` (`1 ≤ p < ∞`).
* `Sobolev.W1p.exists_lipschitz_exhaustion`, `Sobolev.W1p.exists_lipschitz_exhaustion_pi`:
  monotone measurable Lusin–Lipschitz exhaustions for scalar and vector-valued `W^{1,p}` maps
  matching values on `S L` and classical/weak gradients almost everywhere on `S L`.
* `Sobolev.absolutelyContinuous_map_restrict_of_w1p`,
  `Sobolev.absolutelyContinuous_map_of_w1p_ae_det_ne_zero`: whole-space finite-dimensional
  Bouleau–Hirsch absolute continuity theorems.
* `Sobolev.absolutelyContinuous_map_restrict_of_locally_w1p`,
  `Sobolev.absolutelyContinuous_map_of_locally_w1p_ae_det_ne_zero`,
  `Sobolev.absolutelyContinuous_map_gaussianPi_of_locally_w1p`: local `W^{1,p}` and standard
  Gaussian Bouleau–Hirsch absolute continuity theorems.
* `Sobolev.quadShear2`, `Sobolev.absolutelyContinuous_map_gaussianPi_quadShear2`,
  `Sobolev.not_absolutelyContinuous_map_gaussianPi_zero`: positive nonlinear diffeomorphism
  witness and degenerate-Jacobian sharpness witness on `Fin 2 → ℝ`.

## References

* Laurent Loosveldt, Yassine Nachit, Ivan Nourdin, Ciprian Tudor, *Absolute continuity of
  finite-dimensional distributions of Hermite processes via Malliavin calculus*,
  arXiv:2509.21169 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Sobolev

/-! ### 1. Dyadic Riesz-Potential and `C¹` Maximal-Function Oscillation Bounds -/

section C1Oscillation

/-- Dimensional constant `3 ^ (n + 1)` governing the pointwise maximal-function oscillation
estimate in dimension `n`. -/
def sobolevMaximalOscConst (n : ℕ) : ℝ≥0 :=
  (3 : ℝ≥0) ^ (n + 1)

/-- The dimensional oscillation constant `sobolevMaximalOscConst n` is strictly positive. -/
theorem sobolevMaximalOscConst_pos (n : ℕ) : 0 < sobolevMaximalOscConst n := by
  unfold sobolevMaximalOscConst
  positivity

/-- The geometric series `∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k` equals `2`. -/
private lemma tsum_inv_two_pow_ennreal : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by
  rw [ENNReal.tsum_geometric]
  have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hsub2 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.ofReal_one, h2inv, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [hsub2, inv_inv]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dyadic annular Riesz-potential estimate.** In positive dimension `n = finrank ℝ E ≥ 1`, the
local Riesz potential `∫_{B(x, R)} ‖f y‖ₑ ‖x - y‖ₑ ^ (1 - n) dμ` is bounded by
`2 ^ n * μ(B(0, 1)) * R * M_μ f(x)`. -/
theorem setLIntegral_ball_enorm_mul_rpow_le_maximalFunction [Nontrivial E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (x : E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ball x R, ‖f y‖ₑ * ‖x - y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ ≤
      (2 : ℝ≥0∞) ^ finrank ℝ E * μ (ball (0 : E) 1) * ENNReal.ofReal R *
        maximalFunction μ f x := by
  classical
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  have hn1 : (1 : ℝ) - (n : ℝ) ≤ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    linarith
  let rad : ℕ → ℝ := fun k ↦ R / (2 : ℝ) ^ k
  have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ by positivity
  let A : ℕ → Set E := fun k ↦ ball x (rad k) \ ball x (rad (k + 1))
  have hsing : μ {x} = 0 := by
    rw [← Metric.closedBall_zero, Measure.addHaar_closedBall μ x le_rfl, zero_pow hn.ne',
      ENNReal.ofReal_zero, zero_mul]
  have hsub : ball x R \ {x} ⊆ ⋃ k : ℕ, A k := by
    intro y ⟨hyB, hyx⟩
    have hdpos : 0 < dist y x := dist_pos.2 hyx
    have hdlt : dist y x < R := mem_ball.1 hyB
    have hex : ∃ k : ℕ, rad (k + 1) ≤ dist y x := by
      have htend : Tendsto (fun k : ℕ ↦ rad (k + 1)) atTop (𝓝 0) := by
        have hhalf : Tendsto (fun k : ℕ ↦ R * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹)) atTop (𝓝 0) := by
          have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          simpa using tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds)
        refine hhalf.congr fun k ↦ ?_
        simp only [rad, pow_succ, div_eq_mul_inv, mul_inv, inv_pow]
      exact (htend.eventually (Iic_mem_nhds hdpos)).exists
    let k := Nat.find hex
    have hk_le : rad (k + 1) ≤ dist y x := Nat.find_spec hex
    have hk_lt : dist y x < rad k := by
      cases hk : k with
      | zero => simpa [rad] using hdlt
      | succ m =>
        have hnot : ¬ rad (m + 1) ≤ dist y x := Nat.find_min hex (by omega)
        exact lt_of_not_ge hnot
    exact mem_iUnion.2 ⟨k, mem_ball.2 hk_lt, fun h ↦ not_lt_of_ge hk_le (mem_ball.1 h)⟩
  have hterm : ∀ k : ℕ,
      ∫⁻ y in A k, ‖f y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ ≤
        ((2 : ℝ≥0∞) ^ (n - 1) * μ (ball (0 : E) 1) * ENNReal.ofReal R *
          maximalFunction μ f x) * (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hker : ∀ y ∈ A k, ‖x - y‖ₑ ^ (1 - (n : ℝ)) ≤
        ENNReal.ofReal (rad (k + 1) ^ (1 - (n : ℝ))) := by
      intro y hy
      have hd : rad (k + 1) ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < rad (k + 1) := by simpa [mem_ball] using hy.2
        rw [dist_comm, dist_eq_norm] at hnot
        exact le_of_not_gt hnot
      have hpos_xy : 0 < ‖x - y‖ := (hrad_pos (k + 1)).trans_le hd
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_xy]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hrad_pos (k + 1)) hd hn1)
    have hcalc_real : rad (k + 1) ^ (1 - (n : ℝ)) * rad k ^ n =
        (2 : ℝ) ^ (n - 1) * R * (2⁻¹ : ℝ) ^ k := by
      have hrad_succ : rad (k + 1) = (2 : ℝ)⁻¹ * rad k := by
        simp only [rad, pow_succ]
        ring
      rw [hrad_succ, Real.mul_rpow (by positivity) (hrad_pos k).le,
        mul_assoc, ← Real.rpow_natCast (rad k) n, ← Real.rpow_add (hrad_pos k),
        sub_add_cancel, Real.rpow_one, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_sub]
      have hcast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hcast, Real.rpow_natCast]
      simp only [rad, div_eq_mul_inv, inv_pow]
      ring
    calc
      ∫⁻ y in A k, ‖f y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ
          ≤ ∫⁻ y in A k, ‖f y‖ₑ * ENNReal.ofReal (rad (k + 1) ^ (1 - (n : ℝ))) ∂μ :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun y hy ↦
              mul_le_mul_right (hker y hy) _
      _ ≤ ∫⁻ y in ball x (rad k),
            ‖f y‖ₑ * ENNReal.ofReal (rad (k + 1) ^ (1 - (n : ℝ))) ∂μ :=
            lintegral_mono_set sdiff_subset
      _ = ENNReal.ofReal (rad (k + 1) ^ (1 - (n : ℝ))) *
            ∫⁻ y in ball x (rad k), ‖f y‖ₑ ∂μ := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
      _ ≤ ENNReal.ofReal (rad (k + 1) ^ (1 - (n : ℝ))) *
            (μ (ball x (rad k)) * maximalFunction μ f x) := by
            gcongr
            exact setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
      _ = ENNReal.ofReal (rad (k + 1) ^ (1 - (n : ℝ)) * rad k ^ n) *
            μ (ball (0 : E) 1) * maximalFunction μ f x := by
            rw [Measure.addHaar_ball_of_pos μ x (hrad_pos k),
              ENNReal.ofReal_mul (Real.rpow_nonneg (hrad_pos (k + 1)).le _)]
            ring
      _ = ((2 : ℝ≥0∞) ^ (n - 1) * μ (ball (0 : E) 1) * ENNReal.ofReal R *
            maximalFunction μ f x) * (2⁻¹ : ℝ≥0∞) ^ k := by
            rw [hcalc_real, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
              ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
            ring
  have hpow2 : (2 : ℝ≥0∞) ^ (n - 1) * 2 = (2 : ℝ≥0∞) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hdiff_ae : (ball x R \ {x} : Set E) =ᵐ[μ] ball x R :=
    sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right hsing)
  calc
    ∫⁻ y in ball x R, ‖f y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ
        = ∫⁻ y in ball x R \ {x}, ‖f y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
          setLIntegral_congr hdiff_ae.symm
    _ ≤ ∫⁻ y in ⋃ k : ℕ, A k, ‖f y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
          lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ‖f y‖ₑ * ‖x - y‖ₑ ^ (1 - (n : ℝ)) ∂μ :=
          lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (n - 1) * μ (ball (0 : E) 1) * ENNReal.ofReal R *
          maximalFunction μ f x) * (2⁻¹ : ℝ≥0∞) ^ k :=
          tsum_le_tsum hterm
    _ = ((2 : ℝ≥0∞) ^ (n - 1) * μ (ball (0 : E) 1) * ENNReal.ofReal R *
          maximalFunction μ f x) * 2 := by
          rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_ennreal]
    _ = (2 : ℝ≥0∞) ^ n * μ (ball (0 : E) 1) * ENNReal.ofReal R * maximalFunction μ f x := by
          rw [← hpow2]
          ring

/-- Helper bounding the deviation of a `C¹` function at a point `w ∈ ball x (2 * r)` from its
average over `ball x (2 * r)` when `ball x (2 * r) ⊆ ball w R`. -/
private lemma enorm_sub_setAverage_ball_le_maximalFunction [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → F} (hφ : ContDiff ℝ 1 φ) {x w : E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hR3 : R ≤ 3 * r)
    (hw : w ∈ ball x (2 * r)) (hsub : ball x (2 * r) ⊆ ball w R) :
    ‖φ w - ⨍ z in ball x (2 * r), φ z ∂μ‖ₑ ≤
      (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ENNReal.ofReal r *
        maximalFunction μ (fderiv ℝ φ) w := by
  set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  have h2r : 0 < 2 * r := by positivity
  have hω0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωtop : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hB0 : μ (ball x (2 * r)) ≠ 0 := (measure_ball_pos μ x h2r).ne'
  have hstar := enorm_sub_setAverage_le_of_starConvex (μ := μ) isOpen_ball hφ.contDiffOn
    ((convex_ball x (2 * r)).starConvex hw) (hsub.trans ball_subset_closedBall) Subset.rfl hB0
  have hpot :
      ∫⁻ z in ball x (2 * r), ‖fderiv ℝ φ z‖ₑ * ‖w - z‖ₑ ^ (1 - (n : ℝ)) ∂μ ≤
        (2 : ℝ≥0∞) ^ n * μ (ball (0 : E) 1) * ENNReal.ofReal R *
          maximalFunction μ (fderiv ℝ φ) w :=
    (lintegral_mono_set hsub).trans
      (setLIntegral_ball_enorm_mul_rpow_le_maximalFunction μ (fderiv ℝ φ) w hR)
  have hconst_real : R ^ n / (n : ℝ) / (2 * r) ^ n * ((2 : ℝ) ^ n * R) ≤
      (3 : ℝ) ^ (n + 1) * r := by
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    have hmul : R ^ n / (n : ℝ) / (2 * r) ^ n * ((2 : ℝ) ^ n * R) =
        R ^ (n + 1) / ((n : ℝ) * r ^ n) := by
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hrn : r ^ n ≠ 0 := by positivity
      have hnr : (n : ℝ) ≠ 0 := by positivity
      rw [mul_pow, pow_succ]
      field_simp
    rw [hmul, div_le_iff₀ (by positivity)]
    calc
      R ^ (n + 1) ≤ (3 * r) ^ (n + 1) := pow_le_pow_left₀ hR.le hR3 (n + 1)
      _ = (3 : ℝ) ^ (n + 1) * r * (1 * r ^ n) := by rw [mul_pow, pow_succ]; ring
      _ ≤ (3 : ℝ) ^ (n + 1) * r * ((n : ℝ) * r ^ n) := by
            gcongr
  have hfactor :
      ENNReal.ofReal (R ^ n / (n : ℝ)) / μ (ball x (2 * r)) *
        ((2 : ℝ≥0∞) ^ n * μ (ball (0 : E) 1) * ENNReal.ofReal R) ≤
        (sobolevMaximalOscConst n : ℝ≥0∞) * ENNReal.ofReal r := by
    rw [Measure.addHaar_ball_of_pos μ x h2r, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (pow_pos h2r n)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    have hcancel :
        (ENNReal.ofReal ((2 * r) ^ n))⁻¹ * (μ (ball (0 : E) 1))⁻¹ *
          ENNReal.ofReal (R ^ n / (n : ℝ)) *
          ((2 : ℝ≥0∞) ^ n * μ (ball (0 : E) 1) * ENNReal.ofReal R) =
          ENNReal.ofReal (R ^ n / (n : ℝ) / (2 * r) ^ n * ((2 : ℝ) ^ n * R)) := by
      have h2pow : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [h2pow]
      calc
        (ENNReal.ofReal ((2 * r) ^ n))⁻¹ * (μ (ball (0 : E) 1))⁻¹ *
            ENNReal.ofReal (R ^ n / (n : ℝ)) *
            (ENNReal.ofReal ((2 : ℝ) ^ n) * μ (ball (0 : E) 1) * ENNReal.ofReal R)
            = ((μ (ball (0 : E) 1))⁻¹ * μ (ball (0 : E) 1)) *
                (ENNReal.ofReal (R ^ n / (n : ℝ)) * (ENNReal.ofReal ((2 * r) ^ n))⁻¹ *
                  (ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal R)) := by ring
        _ = ENNReal.ofReal (R ^ n / (n : ℝ)) / ENNReal.ofReal ((2 * r) ^ n) *
              (ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal R) := by
              rw [ENNReal.inv_mul_cancel hω0 hωtop, one_mul, ENNReal.div_eq_inv_mul, mul_comm
                (ENNReal.ofReal (R ^ n / (n : ℝ)))]
        _ = ENNReal.ofReal (R ^ n / (n : ℝ) / (2 * r) ^ n * ((2 : ℝ) ^ n * R)) := by
              rw [← ENNReal.ofReal_div_of_pos (pow_pos h2r n),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [hcancel]
    refine (ENNReal.ofReal_le_ofReal hconst_real).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, sobolevMaximalOscConst]
    norm_cast
  calc
    ‖φ w - ⨍ z in ball x (2 * r), φ z ∂μ‖ₑ
        ≤ ENNReal.ofReal (R ^ n / (n : ℝ)) / μ (ball x (2 * r)) *
            ((2 : ℝ≥0∞) ^ n * μ (ball (0 : E) 1) * ENNReal.ofReal R *
              maximalFunction μ (fderiv ℝ φ) w) :=
          hstar.trans (mul_le_mul_right hpot _)
    _ = ENNReal.ofReal (R ^ n / (n : ℝ)) / μ (ball x (2 * r)) *
          ((2 : ℝ≥0∞) ^ n * μ (ball (0 : E) 1) * ENNReal.ofReal R) *
          maximalFunction μ (fderiv ℝ φ) w := by ring
    _ ≤ (sobolevMaximalOscConst n : ℝ≥0∞) * ENNReal.ofReal r *
          maximalFunction μ (fderiv ℝ φ) w :=
          mul_le_mul_left hfactor _

/-- **Pointwise maximal-function oscillation bound for `C¹` maps.** For every `C¹` map
`φ : E → F` into a Banach space and every additive Haar measure `μ` on `E`,
`‖φ x - φ y‖ₑ ≤ sobolevMaximalOscConst (finrank ℝ E) * ‖x - y‖ₑ * (M(Dφ) x + M(Dφ) y)`. -/
theorem enorm_sub_le_maximalFunction_fderiv_of_contDiff
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → F} (hφ : ContDiff ℝ 1 φ) (x y : E) :
    ‖φ x - φ y‖ₑ ≤ (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
      (maximalFunction μ (fderiv ℝ φ) x + maximalFunction μ (fderiv ℝ φ) y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  have : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
  set r := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hxB : x ∈ ball x (2 * r) := mem_ball_self (by positivity)
  have hyB : y ∈ ball x (2 * r) := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    linarith
  have hsub_y : ball x (2 * r) ⊆ ball y (3 * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    have hxy_d : dist x y = r := dist_eq_norm x y
    linarith [dist_triangle z x y]
  have hx_est := enorm_sub_setAverage_ball_le_maximalFunction (μ := μ) hφ hr (by positivity)
    (by linarith) hxB Subset.rfl
  have hy_est := enorm_sub_setAverage_ball_le_maximalFunction (μ := μ) hφ hr (by positivity)
    le_rfl hyB hsub_y
  have htri : ‖φ x - φ y‖ₑ ≤
      ‖φ x - ⨍ z in ball x (2 * r), φ z ∂μ‖ₑ + ‖φ y - ⨍ z in ball x (2 * r), φ z ∂μ‖ₑ := by
    have hEq : φ x - φ y =
        (φ x - ⨍ z in ball x (2 * r), φ z ∂μ) - (φ y - ⨍ z in ball x (2 * r), φ z ∂μ) := by
      abel
    rw [hEq]
    exact eNorm_sub_le
  calc
    ‖φ x - φ y‖ₑ
        ≤ (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ENNReal.ofReal r *
            maximalFunction μ (fderiv ℝ φ) x +
          (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ENNReal.ofReal r *
            maximalFunction μ (fderiv ℝ φ) y := htri.trans (add_le_add hx_est hy_est)
    _ = (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
          (maximalFunction μ (fderiv ℝ φ) x + maximalFunction μ (fderiv ℝ φ) y) := by
          rw [← mul_add, ofReal_norm]

end C1Oscillation

section C1OscillationInner

/-- **Pointwise maximal-function oscillation bound for `C¹` scalar functions** on an inner product
space, expressed directly in terms of the gradient `∇ φ`. -/
theorem enorm_sub_le_maximalFunction_gradient_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : E) :
    ‖φ x - φ y‖ₑ ≤ (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
      (maximalFunction μ (∇ φ) x + maximalFunction μ (∇ φ) y) := by
  have hM : ∀ z : E, maximalFunction μ (fderiv ℝ φ) z = maximalFunction μ (∇ φ) z := fun z ↦
    maximalFunction_congr_ae (.of_forall fun w ↦ by
      rw [← ofReal_norm, ← ofReal_norm, norm_gradient_eq_norm_fderiv])
  simpa only [hM] using enorm_sub_le_maximalFunction_fderiv_of_contDiff μ hφ x y

end C1OscillationInner

/-! ### 2. Pointwise Maximal-Function Oscillation Bound for `W^{1,p}(E)` (`1 ≤ p < ∞`) -/

section BorelCantelli

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Borel–Cantelli criterion for almost everywhere convergence to `0` in `ℝ≥0∞`. -/
private lemma ae_tendsto_zero_of_tsum_measure_lt_top {f : ℕ → E → ℝ≥0∞}
    (hsum : (∑' k : ℕ, μ {x | (2⁻¹ : ℝ≥0∞) ^ k < f k x}) ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
  have hlim := measure_limsup_atTop_eq_zero hsum
  rw [measure_eq_zero_iff_ae_notMem] at hlim
  have hhalf : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) := by
    refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
    rw [ENNReal.inv_lt_one]
    norm_num
  filter_upwards [hlim] with x hx
  have hev : ∀ᶠ k in atTop, f k x ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    have hnot : ¬ ∃ᶠ k in atTop, x ∈ {z | (2⁻¹ : ℝ≥0∞) ^ k < f k z} := by
      simpa [limsup_eq_iInf_iSup_of_nat, mem_iInter, mem_iUnion] using hx
    rw [Filter.not_frequently] at hnot
    exact hnot.mono fun k hk ↦ le_of_not_gt hk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
    (Eventually.of_forall fun _ ↦ zero_le) hev

/-- If `eLpNorm (f k) p μ ≤ C * (4⁻¹) ^ k` with `1 ≤ p < ∞` and `C ≠ ∞`, then `‖f k x‖ₑ → 0`
almost everywhere. -/
private lemma ae_tendsto_enorm_zero_of_eLpNorm_le {G : Type*} [TopologicalSpace G]
    [ContinuousENorm G] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {f : ℕ → E → G} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hle : ∀ k : ℕ, eLpNorm (f k) p μ ≤ C * (4⁻¹ : ℝ≥0∞) ^ k) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ ‖f k x‖ₑ) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).2 hp1
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans_le hpr
  refine ae_tendsto_zero_of_tsum_measure_lt_top (f := fun k x ↦ ‖f k x‖ₑ) ?_
  have hterm : ∀ k : ℕ,
      μ {x | (2⁻¹ : ℝ≥0∞) ^ k < ‖f k x‖ₑ} ≤ C ^ p.toReal * (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hε0 : ((2⁻¹ : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero k (by simp)
    have hεtop : ((2⁻¹ : ℝ≥0∞) ^ k) ≠ ∞ := ENNReal.pow_ne_top (by simp)
    have hmono : μ {x | (2⁻¹ : ℝ≥0∞) ^ k < ‖f k x‖ₑ} ≤
        μ {x | (2⁻¹ : ℝ≥0∞) ^ k ≤ ‖f k x‖ₑ} :=
      measure_mono fun _ hx ↦ le_of_lt (show (2⁻¹ : ℝ≥0∞) ^ k < ‖f k _‖ₑ from hx)
    have hmarkov := meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 hp hε0 (fun h ↦ absurd h hεtop)
      (f := f k)
    have hpow24 : (((2⁻¹ : ℝ≥0∞) ^ k)⁻¹) * (4⁻¹ : ℝ≥0∞) ^ k = (2⁻¹ : ℝ≥0∞) ^ k := by
      have hdiv : ((2⁻¹ : ℝ≥0∞) ^ k)⁻¹ = (2 : ℝ≥0∞) ^ k := by
        rw [← ENNReal.inv_pow, inv_inv]
      rw [hdiv, ← mul_pow]
      congr 1
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
        (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero
        ENNReal.ofNat_ne_top, one_mul]
    have hhalf_pow : ((2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
      ENNReal.rpow_le_self_of_le_one (pow_le_one₀ zero_le (by
        rw [ENNReal.inv_le_one]; exact one_le_two)) hpr
    calc
      μ {x | (2⁻¹ : ℝ≥0∞) ^ k < ‖f k x‖ₑ}
          ≤ (((2⁻¹ : ℝ≥0∞) ^ k)⁻¹) ^ p.toReal * eLpNorm (f k) p μ ^ p.toReal :=
            hmono.trans hmarkov
      _ ≤ (((2⁻¹ : ℝ≥0∞) ^ k)⁻¹) ^ p.toReal * (C * (4⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal := by
            gcongr
            exact hle k
      _ = C ^ p.toReal * ((((2⁻¹ : ℝ≥0∞) ^ k)⁻¹) * (4⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
            ring
      _ = C ^ p.toReal * ((2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal := by rw [hpow24]
      _ ≤ C ^ p.toReal * (2⁻¹ : ℝ≥0∞) ^ k := mul_le_mul_right hhalf_pow _
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_ennreal]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le hC) ENNReal.ofNat_ne_top

end BorelCantelli

section W1pOscillation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Approximating `u ∈ W^{1,p}(E, μ)` (`1 ≤ p < ∞`) by test functions `φ_k` at geometric rate
`4^{-k}` yields almost everywhere convergence `φ_k → W1p.value u` and
`M_μ(∇ φ_k - W1p.gradient u) → 0`. -/
private lemma exists_testFunction_seq_ae_tendsto_value_and_maximal_gradient (hp : p ≠ ∞)
    (u : W1p μ ⊤ p) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), ℝ),
      (∀ k, AEMeasurable (fun z ↦ ‖∇ (φ k : E → ℝ) z - W1p.gradient u z‖ₑ) μ) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ (φ k : E → ℝ) x) atTop (𝓝 (W1p.value u x))) ∧
      (∀ᵐ x ∂μ,
        Tendsto (fun k ↦ maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) x)
          atTop (𝓝 0)) := by
  have hμtop : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hex_seq : ∀ k : ℕ, ∃ φ : 𝓓((⊤ : Opens E), ℝ),
      ‖W1p.ofTestFunctionₗ μ ⊤ p φ - u‖ < (4⁻¹ : ℝ) ^ k := fun k ↦ by
    have hmem := W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := p) hp u
    rw [Metric.mem_closure_range_iff] at hmem
    obtain ⟨φ, hφ⟩ := hmem ((4⁻¹ : ℝ) ^ k) (by positivity)
    exact ⟨φ, by simpa [dist_eq_norm, norm_sub_rev] using hφ⟩
  choose φ hφ using hex_seq
  have h4pow : ∀ k : ℕ, ENNReal.ofReal ((4⁻¹ : ℝ) ^ k) = (4⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hval_eLp : ∀ k : ℕ,
      eLpNorm (fun x ↦ (φ k : E → ℝ) x - W1p.value u x) p μ ≤ 1 * (4⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hvsub : W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u) =
        W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k)) - W1p.value u :=
      map_sub _ _ _
    have hsub_μ :
        ⇑(W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k)) - W1p.value u) =ᵐ[μ]
          ⇑(W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k))) - ⇑(W1p.value u) :=
      (Lp.coeFn_sub (W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k))) (W1p.value u)).filter_mono
        (le_of_eq (congrArg ae hμtop.symm))
    have hcongr : (fun x ↦ (φ k : E → ℝ) x - W1p.value u x) =ᵐ[μ]
        (W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u) : E → ℝ) := by
      rw [hvsub]
      filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := p) (φ k), hsub_μ]
        with x h1 h2
      rw [h2, Pi.sub_apply, h1]
    have h1 : eLpNorm (W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u)) p μ =
        ENNReal.ofReal ‖W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u)‖ := by
      rw [congrArg (fun ν ↦ eLpNorm (W1p.value (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u)) p ν)
        hμtop.symm, ← MeasureTheory.Lp.eNorm_def, ofReal_norm]
    rw [eLpNorm_congr_ae hcongr, h1, one_mul, ← h4pow k]
    exact ENNReal.ofReal_le_ofReal ((W1p.norm_value_le _).trans (hφ k).le)
  have hgrad_eLp : ∀ k : ℕ,
      eLpNorm (fun x ↦ ∇ (φ k : E → ℝ) x - W1p.gradient u x) p μ ≤ (4⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have hgsub : W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u) =
        W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k)) - W1p.gradient u :=
      map_sub _ _ _
    have hsub_μ :
        ⇑(W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k)) - W1p.gradient u) =ᵐ[μ]
          ⇑(W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k))) - ⇑(W1p.gradient u) :=
      (Lp.coeFn_sub (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k))) (W1p.gradient u)).filter_mono
        (le_of_eq (congrArg ae hμtop.symm))
    have hcongr : (fun x ↦ ∇ (φ k : E → ℝ) x - W1p.gradient u x) =ᵐ[μ]
        (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u) : E → E) := by
      rw [hgsub]
      filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := μ) (p := p) (φ k), hsub_μ]
        with x h1 h2
      rw [h2, Pi.sub_apply, h1]
    have h1 : eLpNorm (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u)) p μ =
        ENNReal.ofReal ‖W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u)‖ := by
      rw [congrArg (fun ν ↦ eLpNorm (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p (φ k) - u)) p ν)
        hμtop.symm, ← MeasureTheory.Lp.eNorm_def, ofReal_norm]
    rw [eLpNorm_congr_ae hcongr, h1, ← h4pow k]
    exact ENNReal.ofReal_le_ofReal ((W1p.norm_gradient_le _).trans (hφ k).le)
  have hval_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ (φ k : E → ℝ) x) atTop (𝓝 (W1p.value u x)) := by
    filter_upwards [ae_tendsto_enorm_zero_of_eLpNorm_le hp ENNReal.one_ne_top hval_eLp] with x hx
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [eDist_eq_eNorm_sub] using hx
  have hgu_meas : AEStronglyMeasurable (W1p.gradient u) μ :=
    (Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure (le_of_eq hμtop.symm)
  have hdiff_sm : ∀ k : ℕ,
      AEStronglyMeasurable (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) μ := fun k ↦
    (ContDiff.continuous_gradient (φ k).contDiff (by simp)).aestronglyMeasurable.sub hgu_meas
  have hMdiff_ae : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) x)
        atTop (𝓝 0) := by
    rcases (Fact.out : (1 : ℝ≥0∞) ≤ p).eq_or_lt with hp1 | hp1
    · subst hp1
      refine ae_tendsto_zero_of_tsum_measure_lt_top ?_
      have hterm : ∀ k : ℕ,
          μ {x | (2⁻¹ : ℝ≥0∞) ^ k <
            maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) x} ≤
          (4 : ℝ≥0∞) ^ finrank ℝ E * (2⁻¹ : ℝ≥0∞) ^ k := by
        intro k
        have hint : ∫⁻ z, ‖∇ (φ k : E → ℝ) z - W1p.gradient u z‖ₑ ∂μ ≤ (4⁻¹ : ℝ≥0∞) ^ k := by
          rw [← eLpNorm_one_eq_lintegral_eNorm (hdiff_sm k)]
          exact hgrad_eLp k
        calc
          μ {x | (2⁻¹ : ℝ≥0∞) ^ k <
              maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) x}
              ≤ (4 : ℝ≥0∞) ^ finrank ℝ E *
                  (∫⁻ z, ‖∇ (φ k : E → ℝ) z - W1p.gradient u z‖ₑ ∂μ) / (2⁻¹ : ℝ≥0∞) ^ k :=
                measure_lt_maximalFunction_le μ _
          _ ≤ (4 : ℝ≥0∞) ^ finrank ℝ E * (4⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ : ℝ≥0∞) ^ k := by gcongr
          _ = (4 : ℝ≥0∞) ^ finrank ℝ E * (2⁻¹ : ℝ≥0∞) ^ k := by
                have hdiv : ((2⁻¹ : ℝ≥0∞) ^ k)⁻¹ = (2 : ℝ≥0∞) ^ k := by
                  rw [← ENNReal.inv_pow, inv_inv]
                rw [ENNReal.div_eq_inv_mul, hdiv, mul_left_comm, ← mul_pow]
                congr 2
                rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
                  (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero
                  ENNReal.ofNat_ne_top, one_mul]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
      rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_ennreal]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofNat_ne_top
    · set C : ℝ≥0∞ := maximalFunctionConst (finrank ℝ E) p.toReal ^ (1 / p.toReal)
      have hC : C ≠ ∞ := by finiteness
      have hMeLp : ∀ k : ℕ,
          eLpNorm (maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z)) p μ ≤
            C * (4⁻¹ : ℝ≥0∞) ^ k := fun k ↦
        (eLpNorm_maximalFunction_le μ (hdiff_sm k).eNorm hp1 hp).trans
          (mul_le_mul_right (hgrad_eLp k) C)
      simpa only [eNorm_eq_self] using ae_tendsto_enorm_zero_of_eLpNorm_le hp hC hMeLp
  exact ⟨φ, fun k ↦ (hdiff_sm k).eNorm, hval_ae, hMdiff_ae⟩

/-- **Pointwise maximal-function oscillation bound for `W^{1,p}(E)` (`1 ≤ p < ∞`).** Every
`u ∈ W^{1,p}(E, μ)` admits a measurable full-measure set `G` on which `M_μ(∇u) < ∞` and
`‖u x - u y‖ₑ ≤ sobolevMaximalOscConst (finrank ℝ E) * ‖x - y‖ₑ * (M_μ(∇u) x + M_μ(∇u) y)`. -/
theorem W1p.exists_fullMeasure_oscillation_bound (hp : p ≠ ∞) (u : W1p μ ⊤ p) :
    ∃ G : Set E, MeasurableSet G ∧ μ Gᶜ = 0 ∧
      (∀ x ∈ G, maximalFunction μ (W1p.gradient u) x < ∞) ∧
      ∀ x ∈ G, ∀ y ∈ G,
        ‖W1p.value u x - W1p.value u y‖ₑ ≤
          (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
            (maximalFunction μ (W1p.gradient u) x + maximalFunction μ (W1p.gradient u) y) := by
  have hμtop : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨φ, hdiff_meas, hval_ae, hMdiff_ae⟩ :=
    exists_testFunction_seq_ae_tendsto_value_and_maximal_gradient (μ := μ) hp u
  have hMfin_ae : ∀ᵐ x ∂μ, maximalFunction μ (W1p.gradient u) x < ∞ :=
    ae_maximalFunction_lt_top_of_eLpNorm_ne_top μ (W1p.gradient u)
      (by
        have hEq : eLpNorm (W1p.gradient u) p μ =
            eLpNorm (W1p.gradient u) p (μ.restrict ((⊤ : Opens E) : Set E)) :=
          congrArg (fun ν ↦ eLpNorm (W1p.gradient u) p ν) hμtop.symm
        rw [hEq]
        exact Lp.eLpNorm_ne_top (W1p.gradient u)) Fact.out
  let H : Set E := {x |
    Tendsto (fun k ↦ (φ k : E → ℝ) x) atTop (𝓝 (W1p.value u x)) ∧
    Tendsto (fun k ↦ maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) x)
      atTop (𝓝 0) ∧
    maximalFunction μ (W1p.gradient u) x < ∞}
  have hH_ae : ∀ᵐ x ∂μ, x ∈ H := by
    filter_upwards [hval_ae, hMdiff_ae, hMfin_ae] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let G : Set E := (toMeasurable μ Hᶜ)ᶜ
  have hG_meas : MeasurableSet G := (measurableSet_toMeasurable μ Hᶜ).compl
  have hG_compl : μ Gᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 hH_ae
  have hGH : G ⊆ H := fun x hx ↦ by
    by_contra hxH
    exact hx (subset_toMeasurable μ Hᶜ hxH)
  refine ⟨G, hG_meas, hG_compl, fun x hx ↦ (hGH hx).2.2, fun x hx y hy ↦ ?_⟩
  have hxH := hGH hx
  have hyH := hGH hy
  have hlhs : Tendsto (fun k ↦ ‖(φ k : E → ℝ) x - (φ k : E → ℝ) y‖ₑ) atTop
      (𝓝 ‖W1p.value u x - W1p.value u y‖ₑ) :=
    continuous_eNorm.continuousAt.tendsto.comp (hxH.1.sub hyH.1)
  have hrhs : Tendsto (fun k ↦
      (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
        ((maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) x +
            maximalFunction μ (W1p.gradient u) x) +
          (maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) y +
            maximalFunction μ (W1p.gradient u) y)))
      atTop
      (𝓝 ((sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
        (maximalFunction μ (W1p.gradient u) x + maximalFunction μ (W1p.gradient u) y))) := by
    have hsum : Tendsto (fun k ↦
        (maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) x +
            maximalFunction μ (W1p.gradient u) x) +
          (maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) y +
            maximalFunction μ (W1p.gradient u) y))
        atTop (𝓝 ((0 + maximalFunction μ (W1p.gradient u) x) +
          (0 + maximalFunction μ (W1p.gradient u) y))) :=
      (hxH.2.1.add tendsto_const_nhds).add (hyH.2.1.add tendsto_const_nhds)
    rw [zero_add, zero_add] at hsum
    have hcf : (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top
    exact ENNReal.Tendsto.const_mul hsum (Or.inr hcf)
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
  have hck := enorm_sub_le_maximalFunction_gradient_of_contDiff μ
    ((φ k).contDiff.of_le (by simp)) x y
  have hsubadd : ∀ w : E,
      maximalFunction μ (∇ (φ k : E → ℝ)) w ≤
        maximalFunction μ (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) w +
          maximalFunction μ (W1p.gradient u) w := fun w ↦ by
    have hdecomp : ∇ (φ k : E → ℝ) =
        (fun z ↦ ∇ (φ k : E → ℝ) z - W1p.gradient u z) + (W1p.gradient u : E → E) := by
      ext z; simp
    have hle := maximalFunction_add_le (g := (W1p.gradient u : E → E)) (hdiff_meas k) w
    rwa [← hdecomp] at hle
  exact hck.trans (mul_le_mul_right (add_le_add (hsubadd x) (hsubadd y)) _)

end W1pOscillation

/-! ### 3. Lusin–Lipschitz Exhaustion for `W^{1,p}` Functions and Tuples -/

section Exhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Scalar Lusin–Lipschitz exhaustion for `W^{1,p}(E)` (`1 ≤ p < ∞`).** Every
`u ∈ W^{1,p}(E, μ)` is exhausted up to a null set by an increasing measurable family `(S L)`
together with globally Lipschitz functions `v L` agreeing with `W1p.value u` on `S L` and having
classical gradient equal to `W1p.gradient u` almost everywhere on `S L`. -/
theorem W1p.exists_lipschitz_exhaustion (hp : p ≠ ∞) (u : W1p μ ⊤ p) :
    ∃ (S : ℕ → Set E) (v : ℕ → E → ℝ) (K : ℕ → ℝ≥0),
      Monotone S ∧ (∀ L, MeasurableSet (S L)) ∧ μ (⋃ L, S L)ᶜ = 0 ∧
      (∀ L, LipschitzWith (K L) (v L)) ∧
      (∀ L, ∀ x ∈ S L, v L x = W1p.value u x) ∧
      (∀ L, ∀ᵐ x ∂μ, x ∈ S L → DifferentiableAt ℝ (v L) x ∧ ∇ (v L) x = W1p.gradient u x) := by
  obtain ⟨G, hG_meas, hG_compl, hG_fin, hG_osc⟩ :=
    W1p.exists_fullMeasure_oscillation_bound (μ := μ) hp u
  let S : ℕ → Set E := fun L ↦ G ∩ {x | maximalFunction μ (W1p.gradient u) x ≤ (L : ℝ≥0∞)}
  have hS_mono : Monotone S := fun L₁ L₂ hL x hx ↦
    ⟨hx.1, le_trans (show maximalFunction μ (W1p.gradient u) x ≤ (L₁ : ℝ≥0∞) from hx.2)
      (Nat.cast_le.2 hL)⟩
  have hS_meas : ∀ L, MeasurableSet (S L) := fun L ↦
    hG_meas.inter (measurableSet_le (measurable_maximalFunction μ _) measurable_const)
  have hS_union : (⋃ L, S L) = G := by
    ext x
    simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨_, hxG, _⟩ ↦ hxG, fun hxG ↦ ?_⟩
    obtain ⟨L, hL⟩ := exists_nat_ge (maximalFunction μ (W1p.gradient u) x).toReal
    refine ⟨L, hxG, ?_⟩
    rw [← ENNReal.ofReal_toReal (hG_fin x hxG).ne]
    exact (ENNReal.ofReal_le_ofReal hL).trans_eq (ENNReal.ofReal_natCast L)
  let K : ℕ → ℝ≥0 := fun L ↦ 2 * sobolevMaximalOscConst (finrank ℝ E) * (L : ℝ≥0)
  have hLipOn : ∀ L, LipschitzOnWith (K L) (W1p.value u) (S L) := by
    intro L x hx y hy
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
    calc
      ‖W1p.value u x - W1p.value u y‖ₑ
          ≤ (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
              (maximalFunction μ (W1p.gradient u) x + maximalFunction μ (W1p.gradient u) y) :=
            hG_osc x hx.1 y hy.1
      _ ≤ (sobolevMaximalOscConst (finrank ℝ E) : ℝ≥0∞) * ‖x - y‖ₑ *
            ((L : ℝ≥0∞) + (L : ℝ≥0∞)) := mul_le_mul_right (add_le_add hx.2 hy.2) _
      _ = (K L : ℝ≥0∞) * ‖x - y‖ₑ := by
            simp only [K, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast]
            ring
  choose v hvLip hvEq using fun L ↦ (hLipOn L).extend_real
  have hgrad_ae : ∀ L, ∀ᵐ x ∂μ, x ∈ S L →
      DifferentiableAt ℝ (v L) x ∧ ∇ (v L) x = W1p.gradient u x := by
    intro L
    have hball_ae : ∀ R : ℕ, ∀ᵐ x ∂μ.restrict (ball (0 : E) ((R : ℝ) + 1)),
        x ∈ S L → ∇ (v L) x = W1p.gradient u x := by
      intro R
      let B : Opens E := ⟨ball (0 : E) ((R : ℝ) + 1), isOpen_ball⟩
      have hB_fin : IsFiniteMeasure (μ.restrict (B : Set E)) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact measure_ball_lt_top⟩
      have hv_memLp : MemLp (v L) p (μ.restrict (B : Set E)) :=
        (hvLip L).continuous.continuousOn.memLp_restrict_of_subset_isCompact
          (isCompact_closedBall (0 : E) ((R : ℝ) + 1)) B.isOpen.measurableSet
          ball_subset_closedBall p
      have hdf_memLp : MemLp (fderiv ℝ (v L)) p (μ.restrict (B : Set E)) :=
        MemLp.of_bound (measurable_fderiv ℝ (v L)).aestronglyMeasurable (K L : ℝ)
          (Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ (hvLip L))
      have hweak : HasWeakFDerivOn μ B (v L) (fderiv ℝ (v L)) :=
        ((hvLip L).locallyLipschitz.locallyLipschitzOn).hasWeakFDerivOn_fderiv
      obtain ⟨w, hwv, hwg⟩ :=
        W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv_memLp hdf_memLp hweak
      let uB : W1p μ B p := W1p.restrictL (le_top : B ≤ ⊤) u
      filter_upwards [W1p.gradient_ae_eq_on_eq hp w uB, hwv, hwg,
        W1p.value_restrictL_ae (le_top : B ≤ ⊤) u,
        W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) u] with x heq h1 h2 h3 h4 hxS
      have hvaleq : W1p.value w x = W1p.value uB x := by
        rw [h1, h3]
        exact (hvEq L hxS).symm
      have hg := heq hvaleq
      rw [h2, h4] at hg
      exact hg
    have hgrad_all : ∀ᵐ x ∂μ, x ∈ S L → ∇ (v L) x = W1p.gradient u x := by
      have hunion : (⋃ R : ℕ, ball (0 : E) ((R : ℝ) + 1)) = univ := iUnion_ball_nat_succ 0
      have hres : ∀ᵐ x ∂μ.restrict (⋃ R : ℕ, ball (0 : E) ((R : ℝ) + 1)),
          x ∈ S L → ∇ (v L) x = W1p.gradient u x :=
        (ae_restrict_iUnion_iff (fun R : ℕ ↦ ball (0 : E) ((R : ℝ) + 1)) _).2 hball_ae
      have hμeq : μ.restrict (⋃ R : ℕ, ball (0 : E) ((R : ℝ) + 1)) = μ := by
        rw [hunion, Measure.restrict_univ]
      exact hres.filter_mono (le_of_eq (congrArg ae hμeq.symm))
    filter_upwards [(hvLip L).ae_differentiableAt (μ := μ), hgrad_all] with x hd hg hxS
    exact ⟨hd, hg hxS⟩
  refine ⟨S, v, K, hS_mono, hS_meas, by rw [hS_union]; exact hG_compl,
    hvLip, fun L x hx ↦ (hvEq L hx).symm, hgrad_ae⟩

/-- **Vector-valued Lusin–Lipschitz exhaustion for finite tuples in `W^{1,p}(E)` (`1 ≤ p < ∞`).**
Given `u : Fin m → W1p μ ⊤ p`, produces an increasing measurable full-measure exhaustion `(S L)`
and globally Lipschitz maps `v L : E → EuclideanSpace ℝ (Fin m)` agreeing with `W1p.value (u i)`
on `S L` and differentiable a.e. on `S L` with Fréchet derivative coordinates matching
`⟪W1p.gradient (u i) x, ·⟫_ℝ`. -/
theorem W1p.exists_lipschitz_exhaustion_pi {m : ℕ} (hp : p ≠ ∞) (u : Fin m → W1p μ ⊤ p) :
    ∃ (S : ℕ → Set E) (v : ℕ → E → EuclideanSpace ℝ (Fin m)) (K : ℕ → ℝ≥0),
      Monotone S ∧ (∀ L, MeasurableSet (S L)) ∧ μ (⋃ L, S L)ᶜ = 0 ∧
      (∀ L, LipschitzWith (K L) (v L)) ∧
      (∀ L, ∀ x ∈ S L, ∀ i, v L x i = W1p.value (u i) x) ∧
      (∀ L, ∀ᵐ x ∂μ, x ∈ S L → DifferentiableAt ℝ (v L) x ∧
        ∀ (w : E) (i : Fin m), fderiv ℝ (v L) x w i = ⟪W1p.gradient (u i) x, w⟫_ℝ) := by
  choose Sᵢ vᵢ Kᵢ hS_mono hS_meas hS_compl hv_lip hv_eq hv_grad using
    fun i : Fin m ↦ W1p.exists_lipschitz_exhaustion (μ := μ) hp (u i)
  let S : ℕ → Set E := fun L ↦ ⋂ i : Fin m, Sᵢ i L
  let v : ℕ → E → EuclideanSpace ℝ (Fin m) := fun L x ↦ WithLp.toLp 2 fun i ↦ vᵢ i L x
  let K : ℕ → ℝ≥0 := fun L ↦ ∑ i : Fin m, Kᵢ i L
  have hS_mon : Monotone S := fun L₁ L₂ hL x hx ↦
    mem_iInter.2 fun i ↦ hS_mono i hL (mem_iInter.1 hx i)
  have hS_m : ∀ L, MeasurableSet (S L) := fun L ↦
    MeasurableSet.iInter fun i ↦ hS_meas i L
  have hS_c : μ (⋃ L, S L)ᶜ = 0 := by
    have hsub : (⋃ L, S L)ᶜ ⊆ ⋃ i : Fin m, (⋃ L, Sᵢ i L)ᶜ := by
      intro x hx
      by_contra hnot
      simp only [mem_iUnion, mem_compl_iff, not_exists] at hnot
      have hex : ∀ i : Fin m, ∃ L, x ∈ Sᵢ i L := fun i ↦ by
        by_contra hni
        exact hnot i (by simpa [mem_iUnion] using hni)
      choose L₀ hL₀ using hex
      let L : ℕ := Finset.univ.sup L₀
      refine hx (mem_iUnion.2 ⟨L, mem_iInter.2 fun i ↦ ?_⟩)
      exact hS_mono i (Finset.le_sup (f := L₀) (Finset.mem_univ i)) (hL₀ i)
    exact measure_mono_null hsub (measure_iUnion_null hS_compl)
  have hv_L : ∀ L, LipschitzWith (K L) (v L) := by
    intro L
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, show v L x - v L y = WithLp.toLp 2 (fun i ↦ vᵢ i L x - vᵢ i L y) from rfl]
    have hnorm_le_sum : ‖WithLp.toLp 2 (fun i ↦ vᵢ i L x - vᵢ i L y)‖ ≤
        ∑ i : Fin m, ‖vᵢ i L x - vᵢ i L y‖ := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin m, ‖vᵢ i L x - vᵢ i L y‖ ^ 2 ≤
          (∑ i : Fin m, ‖vᵢ i L x - vᵢ i L y‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)] at hsqrt
    calc
      ‖WithLp.toLp 2 (fun i ↦ vᵢ i L x - vᵢ i L y)‖
          ≤ ∑ i : Fin m, ‖vᵢ i L x - vᵢ i L y‖ := hnorm_le_sum
      _ ≤ ∑ i : Fin m, (Kᵢ i L : ℝ) * dist x y := Finset.sum_le_sum fun i _ ↦ by
            simpa [dist_eq_norm] using (hv_lip i L).dist_le_mul x y
      _ = (K L : ℝ) * dist x y := by
            rw [← Finset.sum_mul]
            simp [K]
  have hv_e : ∀ L, ∀ x ∈ S L, ∀ i, v L x i = W1p.value (u i) x := fun L x hx i ↦
    hv_eq i L x (mem_iInter.1 hx i)
  have hv_d : ∀ L, ∀ᵐ x ∂μ, x ∈ S L → DifferentiableAt ℝ (v L) x ∧
      ∀ (w : E) (i : Fin m), fderiv ℝ (v L) x w i = ⟪W1p.gradient (u i) x, w⟫_ℝ := by
    intro L
    have hall : ∀ᵐ x ∂μ, ∀ i : Fin m, x ∈ Sᵢ i L →
        DifferentiableAt ℝ (vᵢ i L) x ∧ ∇ (vᵢ i L) x = W1p.gradient (u i) x :=
      ae_all_iff.2 fun i ↦ hv_grad i L
    filter_upwards [hall] with x hx hxS
    have hcomp : ∀ i : Fin m,
        HasFDerivAt (vᵢ i L) (innerSL ℝ (W1p.gradient (u i) x)) x := fun i ↦ by
      obtain ⟨hd, hg⟩ := hx i (mem_iInter.1 hxS i)
      have hgrad := hd.hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, hg] at hgrad
      exact hgrad
    let e := (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv
    have hpi : HasFDerivAt (fun z i ↦ vᵢ i L z)
        (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (W1p.gradient (u i) x)) x :=
      hasFDerivAt_pi.2 fun i ↦ hcomp i
    have hv_has : HasFDerivAt (v L)
        (e.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (W1p.gradient (u i) x))) x :=
      e.hasFDerivAt.comp x hpi
    refine ⟨hv_has.differentiableAt, fun w i ↦ ?_⟩
    rw [hv_has.fderiv]
    simp [e, innerSL_apply_apply]
  exact ⟨S, v, K, hS_mon, hS_m, hS_c, hv_L, hv_e, hv_d⟩

end Exhaustion

/-! ### 4. Finite-Dimensional Bouleau–Hirsch Absolute Continuity Theorem -/

section BouleauHirschW1p

/-- The determinant of an endomorphism `T` of `EuclideanSpace ℝ (Fin n)` with coordinate action
`(T w) i = ⟪g i, w⟫_ℝ` equals `det (Matrix.of fun i j ↦ g i j)`. -/
private lemma det_eq_matrix_det_of_inner {n : ℕ}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {g : Fin n → EuclideanSpace ℝ (Fin n)}
    (hT : ∀ (w : EuclideanSpace ℝ (Fin n)) (i : Fin n), T w i = ⟪g i, w⟫_ℝ) :
    T.det = (Matrix.of fun i j ↦ g i j).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b T.toLinearMap = Matrix.of fun i j ↦ g i j := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (T (EuclideanSpace.basisFun (Fin n) ℝ j)) i = g i j
    rw [hT, real_inner_comm]
    exact EuclideanSpace.basisFun_inner (Fin n) ℝ (g i) j
  change LinearMap.det T.toLinearMap = _
  rw [← LinearMap.det_toMatrix b, hmat]

/-- **Finite-dimensional Bouleau–Hirsch absolute continuity theorem for `W^{1,p}` maps.**
For `1 ≤ p < ∞`, `u : Fin n → W1p volume ⊤ p` on `EuclideanSpace ℝ (Fin n)`, and any measure
`μ ≪ volume`, the pushforward of `μ` restricted to the regular locus where the weak Jacobian
determinant is nonzero is absolutely continuous with respect to Lebesgue measure on
`Fin n → ℝ`. -/
theorem absolutelyContinuous_map_restrict_of_w1p {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (u : Fin n → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ≪ volume) :
    ((μ.restrict {x | (Matrix.of fun i j ↦ (W1p.gradient (u i) x) j).det ≠ 0}).map
      fun x i ↦ W1p.value (u i) x) ≪ volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → (Fin n → ℝ) := fun x i ↦ W1p.value (u i) x
  let Reg : Set E := {x | (Matrix.of fun i j ↦ (W1p.gradient (u i) x) j).det ≠ 0}
  have hF_meas : Measurable F :=
    measurable_pi_iff.2 fun i ↦ (Lp.stronglyMeasurable (W1p.value (u i))).measurable
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  let N : Set (Fin n → ℝ) := toMeasurable volume s
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume s
  have hN_zero : volume N = 0 := by rw [measure_toMeasurable]; exact hs
  suffices hN_push : ((μ.restrict Reg).map F) N = 0 from
    measure_mono_null (subset_toMeasurable volume s) hN_push
  rw [Measure.map_apply hF_meas hN_meas, Measure.restrict_apply (hF_meas hN_meas)]
  refine hμ ?_
  obtain ⟨S, v, K, -, hS_meas, hS_compl, hv_lip, hv_eq, hv_deriv⟩ :=
    W1p.exists_lipschitz_exhaustion_pi (μ := (volume : Measure E)) hp u
  have hcover : F ⁻¹' N ∩ Reg ⊆ (⋃ L, S L)ᶜ ∪ ⋃ L, (S L ∩ F ⁻¹' N ∩ Reg) := by
    intro x hx
    by_cases hU : x ∈ ⋃ L, S L
    · obtain ⟨L, hL⟩ := mem_iUnion.1 hU
      exact Or.inr (mem_iUnion.2 ⟨L, ⟨hL, hx.1⟩, hx.2⟩)
    · exact Or.inl hU
  refine measure_mono_null hcover (measure_union_null hS_compl (measure_iUnion_null fun L ↦ ?_))
  let N' : Set E := (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' N
  have hN'_meas : MeasurableSet N' :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable hN_meas
  have hN'_zero : (volume : Measure E) N' = 0 := by
    rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hN_meas.nullMeasurableSet]
    exact hN_zero
  let G_L : Set E := {x | DifferentiableAt ℝ (v L) x ∧ (fderiv ℝ (v L) x).det ≠ 0}
  have hG_L_meas : MeasurableSet G_L := by
    have hEq : G_L =
        {x | DifferentiableAt ℝ (v L) x ∧ (fderiv ℝ (v L) x).toLinearMap.normDet ≠ 0} := by
      ext x
      simp only [G_L, mem_ofPred_eq, LinearMap.normDet_eq_abs_det, abs_ne_zero]
    rw [hEq]
    exact measurableSet_setOf_differentiableAt_normDet_ne_zero (v L)
  let A_L : Set E := S L ∩ G_L ∩ v L ⁻¹' N'
  have hA_L_meas : MeasurableSet A_L :=
    ((hS_meas L).inter hG_L_meas).inter ((hv_lip L).continuous.measurable hN'_meas)
  have hA_L_zero : (volume : Measure E) A_L = 0 := by
    have harea := map_withDensity_abs_det_fderiv_eq_withDensity_encard (f := v L) (s := A_L)
      hA_L_meas.nullMeasurableSet (fun _ hx ↦ hx.1.2.2)
    have hvalN' := congrArg (fun m : Measure E ↦ m N') harea
    have hsubN' : A_L ⊆ v L ⁻¹' N' := fun _ hx ↦ hx.2
    rw [Measure.map_apply (hv_lip L).continuous.measurable hN'_meas,
      withDensity_apply _ ((hv_lip L).continuous.measurable hN'_meas),
      withDensity_apply _ hN'_meas, setLIntegral_measure_zero N' _ hN'_zero,
      Measure.restrict_restrict ((hv_lip L).continuous.measurable hN'_meas),
      inter_eq_right.2 hsubN'] at hvalN'
    have hJmeas : Measurable fun x : E ↦ ENNReal.ofReal |(fderiv ℝ (v L) x).det| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (measurable_det_fderiv ℝ (v L)))
    have hae0 : ∀ᵐ x ∂(volume : Measure E),
        x ∈ A_L → ENNReal.ofReal |(fderiv ℝ (v L) x).det| = 0 :=
      (ae_restrict_iff' hA_L_meas).1 ((lintegral_eq_zero_iff hJmeas).1 hvalN')
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae0] with x hx hxA
    have hpos : 0 < ENNReal.ofReal |(fderiv ℝ (v L) x).det| :=
      ENNReal.ofReal_pos.2 (abs_pos.2 hxA.1.2.2)
    exact hpos.ne' (hx hxA)
  have hsub_ae : ∀ᵐ x ∂(volume : Measure E), x ∈ S L ∩ F ⁻¹' N ∩ Reg → x ∈ A_L := by
    filter_upwards [hv_deriv L] with x hxd ⟨⟨hxS, hxN⟩, hxReg⟩
    obtain ⟨hdiff, hfderiv⟩ := hxd hxS
    have hdet : (fderiv ℝ (v L) x).det = (Matrix.of fun i j ↦ (W1p.gradient (u i) x) j).det :=
      det_eq_matrix_det_of_inner hfderiv
    have hvN' : v L x ∈ N' := by
      have hof : WithLp.ofLp (v L x) = F x := funext fun i ↦ hv_eq L x hxS i
      simpa only [N', mem_preimage, hof] using hxN
    exact ⟨⟨hxS, hdiff, hdet.symm ▸ hxReg⟩, hvN'⟩
  have hdiff_zero : (volume : Measure E) ((S L ∩ F ⁻¹' N ∩ Reg) \ A_L) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hsub_ae] with x hx ⟨h1, h2⟩
    exact h2 (hx h1)
  exact measure_mono_null (fun x hx ↦ by
    by_cases hxA : x ∈ A_L
    · exact Or.inl hxA
    · exact Or.inr ⟨hx, hxA⟩) (measure_union_null hA_L_zero hdiff_zero)

/-- If the weak Jacobian determinant of `u : Fin n → W1p volume ⊤ p` (`1 ≤ p < ∞`) is nonzero
`μ`-almost everywhere (`μ ≪ volume`), then the pushforward of `μ` by `W1p.value ∘ u` is
absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_of_w1p_ae_det_ne_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (u : Fin n → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ≪ volume)
    (hdet : ∀ᵐ x ∂μ, (Matrix.of fun i j ↦ (W1p.gradient (u i) x) j).det ≠ 0) :
    (μ.map fun x i ↦ W1p.value (u i) x) ≪ volume := by
  have hrest :
      μ.restrict {x | (Matrix.of fun i j ↦ (W1p.gradient (u i) x) j).det ≠ 0} = μ :=
    Measure.restrict_eq_self_of_ae_mem hdet
  simpa only [hrest] using absolutelyContinuous_map_restrict_of_w1p hp u hμ

end BouleauHirschW1p

/-! ### 5. Local `W^{1,p}` and Standard Gaussian Bouleau–Hirsch Theorems -/

section LocalBouleauHirsch

/-- Localize a tuple of locally `W^{1,p}` functions from `B(0, R + 2)` to a whole-space tuple
`u_R : Fin n → W1p volume ⊤ p` whose values and weak gradients agree almost everywhere with `f`
and `g` on `B(0, R + 1)`. -/
private lemma exists_w1p_top_agree_on_ball_of_locally_w1p
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : Fin n → (Fin n → ℝ) → (Fin n → ℝ)}
    (hloc : ∀ (R : ℕ) (i : Fin n),
      let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 ((R : ℝ) + 1), isOpen_ball⟩
      let e := WithLp.equiv 2 (Fin n → ℝ)
      HasWeakFDerivOn volume B (fun x ↦ f (e x) i)
        (fun x ↦ innerSL ℝ (e.symm (g i (e x)))) ∧
      MemLp (fun x ↦ f (e x) i) p (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
      MemLp (fun x ↦ e.symm (g i (e x))) p
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))))
    (R : ℕ) :
    ∃ u_R : Fin n → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p,
      ∀ i : Fin n, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ((R : ℝ) + 1) →
          W1p.value (u_R i) x = f (WithLp.equiv 2 (Fin n → ℝ) x) i ∧
          W1p.gradient (u_R i) x =
            (WithLp.equiv 2 (Fin n → ℝ)).symm (g i (WithLp.equiv 2 (Fin n → ℝ) x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := WithLp.equiv 2 (Fin n → ℝ)
  let U : Opens E := ⟨ball (0 : E) (((R + 1 : ℕ) : ℝ) + 1), isOpen_ball⟩
  have hKsub : closedBall (0 : E) ((R : ℝ) + 1) ⊆ U := by
    refine closedBall_subset_ball ?_
    push_cast
    linarith
  obtain ⟨χ, M, hχ, -, hχ1, -, hχsupp, hM0, hχM, hgradχM⟩ :=
    (isCompact_closedBall (0 : E) ((R : ℝ) + 1)).exists_contDiff_cutoff_with_bounds U.isOpen hKsub
  have hex_loc : ∀ i : Fin n, ∃ u_loc : W1p (volume : Measure E) U p,
      W1p.value u_loc =ᵐ[volume.restrict (U : Set E)] (fun x ↦ f (e x) i) ∧
      W1p.gradient u_loc =ᵐ[volume.restrict (U : Set E)] (fun x ↦ e.symm (g i (e x))) := by
    intro i
    obtain ⟨hw, hmf, hmg⟩ := hloc (R + 1) i
    have hmD : MemLp (fun x ↦ innerSL ℝ (e.symm (g i (e x)))) p
        (volume.restrict (U : Set E)) := by
      refine hmg.of_le ((innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable
        hmg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      simp [e]
    obtain ⟨ul, hulv, hulg⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmf hmD hw
    refine ⟨ul, hulv, ?_⟩
    filter_upwards [hulg] with x hx
    rw [hx]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  choose u_loc hu_loc_v hu_loc_g using hex_loc
  let u_R : Fin n → W1p (volume : Measure E) ⊤ p := fun i ↦
    W1p.localizeL (le_top : U ≤ ⊤) χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)
      (fun _ hx ↦ hχsupp hx.2) (u_loc i)
  refine ⟨u_R, fun i ↦ ?_⟩
  have hvol_top : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hv_loc : W1p.value (u_R i) =ᵐ[(volume : Measure E)]
      (U : Set E).indicator (fun x ↦ χ x • W1p.value (u_loc i) x) :=
    (W1p.value_localizeL_ae (μ := (volume : Measure E)) (p := p)
      (le_top : U ≤ ⊤) hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)
      (fun _ hx ↦ hχsupp hx.2) (u_loc i)).filter_mono (le_of_eq (congrArg ae hvol_top.symm))
  have hg_loc : W1p.gradient (u_R i) =ᵐ[(volume : Measure E)]
      (U : Set E).indicator (fun x ↦ χ x • W1p.gradient (u_loc i) x +
        W1p.value (u_loc i) x • ∇ χ x) :=
    (W1p.gradient_localizeL_ae (μ := (volume : Measure E)) (p := p)
      (le_top : U ≤ ⊤) hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x)
      (fun _ hx ↦ hχsupp hx.2) (u_loc i)).filter_mono (le_of_eq (congrArg ae hvol_top.symm))
  have hulv := (ae_restrict_iff' U.isOpen.measurableSet).1 (hu_loc_v i)
  have hulg := (ae_restrict_iff' U.isOpen.measurableSet).1 (hu_loc_g i)
  filter_upwards [hv_loc, hg_loc, hulv, hulg] with x h1 h2 h3 h4 hxB
  have hxU : x ∈ (U : Set E) := hKsub (ball_subset_closedBall hxB)
  have hx_nhds : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    mem_interior_iff_mem_nhds.1 (hχ1 (ball_subset_closedBall hxB))
  have hχx : χ x = 1 := hx_nhds.eq_of_nhds
  have hgradx : ∇ χ x = 0 := by
    rw [hx_nhds.gradient_eq]
    exact gradient_fun_const _ _
  refine ⟨?_, ?_⟩
  · rw [h1, indicator_of_mem hxU, hχx, one_smul, h3 hxU]
  · rw [h2, indicator_of_mem hxU, hχx, one_smul, hgradx, smul_zero, add_zero, h4 hxU]

/-- **Local `W^{1,p}` Bouleau–Hirsch absolute continuity theorem.** Suppose `f : (Fin n → ℝ) →
(Fin n → ℝ)` has local weak derivatives `g : Fin n → (Fin n → ℝ) → (Fin n → ℝ)` in `W^{1,p}`
(`1 ≤ p < ∞`) on every ball `B(0, R + 1) ⊂ EuclideanSpace ℝ (Fin n)`. Then for every measure
`μ ≪ volume` on `Fin n → ℝ`, the pushforward of `μ` restricted to the non-degenerate Jacobian
locus `{x | det (g i x j) ≠ 0}` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_restrict_of_locally_w1p
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : Fin n → (Fin n → ℝ) → (Fin n → ℝ)}
    (hloc : ∀ (R : ℕ) (i : Fin n),
      let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 ((R : ℝ) + 1), isOpen_ball⟩
      let e := WithLp.equiv 2 (Fin n → ℝ)
      HasWeakFDerivOn volume B (fun x ↦ f (e x) i)
        (fun x ↦ innerSL ℝ (e.symm (g i (e x)))) ∧
      MemLp (fun x ↦ f (e x) i) p (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
      MemLp (fun x ↦ e.symm (g i (e x))) p
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : Measure (Fin n → ℝ)} (hμ : μ ≪ volume) :
    ((μ.restrict {x | (Matrix.of fun i j ↦ g i x j).det ≠ 0}).map f) ≪ volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := WithLp.equiv 2 (Fin n → ℝ)
  let Reg : Set (Fin n → ℝ) := {x | (Matrix.of fun i j ↦ g i x j).det ≠ 0}
  have hf_ae_E : AEMeasurable (fun x : E ↦ f (e x)) volume := by
    rw [aemeasurable_pi_iff]
    intro i
    have hunion : (⋃ R : ℕ, ball (0 : E) ((R : ℝ) + 1)) = univ := iUnion_ball_nat_succ 0
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hunion, aemeasurable_iUnion_iff]
    exact fun R ↦ (hloc R i).2.1.aestronglyMeasurable.aemeasurable
  have hf_ae_vol : AEMeasurable f volume := by
    have hcomp := hf_ae_E.comp_quasiMeasurePreserving
      (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving
    simpa only [Function.comp_def, e, WithLp.equiv_apply, WithLp.equiv_symm_apply,
      WithLp.ofLp_toLp] using hcomp
  let f' : (Fin n → ℝ) → (Fin n → ℝ) := hf_ae_vol.mk f
  have hf'_meas : Measurable f' := hf_ae_vol.measurable_mk
  have hff'_vol : f =ᵐ[volume] f' := hf_ae_vol.ae_eq_mk
  have hff'_μ : f =ᵐ[μ.restrict Reg] f' :=
    Measure.restrict_le_self.absolutelyContinuous.ae_eq (hμ.ae_eq hff'_vol)
  rw [Measure.map_congr hff'_μ]
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  let N : Set (Fin n → ℝ) := toMeasurable volume s
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume s
  have hN_zero : volume N = 0 := by rw [measure_toMeasurable]; exact hs
  suffices hN_push : ((μ.restrict Reg).map f') N = 0 from
    measure_mono_null (subset_toMeasurable volume s) hN_push
  rw [Measure.map_apply hf'_meas hN_meas, Measure.restrict_apply (hf'_meas hN_meas)]
  refine hμ ?_
  have hvol_eq : volume (f' ⁻¹' N ∩ Reg) = volume (f ⁻¹' N ∩ Reg) := by
    refine measure_congr ?_
    filter_upwards [hff'_vol] with x hx
    rw [mem_inter_iff, mem_inter_iff, mem_preimage, mem_preimage, hx]
  rw [hvol_eq]
  have hme_eq : (volume : Measure (Fin n → ℝ)) (f ⁻¹' N ∩ Reg) =
      (volume : Measure E) (e ⁻¹' (f ⁻¹' N ∩ Reg)) := by
    let eMeas : E ≃ᵐ (Fin n → ℝ) :=
      (Homeomorph.mk e (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).toMeasurableEquiv
    have hmap : (volume : Measure E).map eMeas = volume :=
      (PiLp.volume_preserving_ofLp (Fin n)).map_eq
    rw [← hmap, MeasurableEquiv.map_apply]
    rfl
  rw [hme_eq]
  have hunion : e ⁻¹' (f ⁻¹' N ∩ Reg) =
      ⋃ R : ℕ, ball (0 : E) ((R : ℝ) + 1) ∩ e ⁻¹' (f ⁻¹' N ∩ Reg) := by
    rw [← iUnion_inter, iUnion_ball_nat_succ (0 : E), univ_inter]
  rw [hunion]
  refine measure_iUnion_null fun R ↦ ?_
  obtain ⟨u_R, hagree⟩ := exists_w1p_top_agree_on_ball_of_locally_w1p hloc R
  let F_R : E → (Fin n → ℝ) := fun x i ↦ W1p.value (u_R i) x
  let Reg_R : Set E := {x | (Matrix.of fun i j ↦ (W1p.gradient (u_R i) x) j).det ≠ 0}
  have hF_R_meas : Measurable F_R :=
    measurable_pi_iff.2 fun i ↦ (Lp.stronglyMeasurable (W1p.value (u_R i))).measurable
  have hReg_R_zero : (volume : Measure E) (F_R ⁻¹' N ∩ Reg_R) = 0 := by
    have hac := absolutelyContinuous_map_restrict_of_w1p hp u_R Measure.AbsolutelyContinuous.rfl
    have h0 := hac hN_zero
    rwa [Measure.map_apply hF_R_meas hN_meas, Measure.restrict_apply (hF_R_meas hN_meas)] at h0
  have hae_sub : ∀ᵐ x ∂(volume : Measure E),
      x ∈ ball (0 : E) ((R : ℝ) + 1) ∩ e ⁻¹' (f ⁻¹' N ∩ Reg) → x ∈ F_R ⁻¹' N ∩ Reg_R := by
    filter_upwards [ae_all_iff.2 hagree] with x hx ⟨hxB, hxN, hxReg⟩
    have hFeq : F_R x = f (e x) := funext fun i ↦ (hx i hxB).1
    have hGeq : (Matrix.of fun i j ↦ (W1p.gradient (u_R i) x) j) =
        Matrix.of fun i j ↦ g i (e x) j := by
      ext i j
      simp only [Matrix.of_apply, (hx i hxB).2]
      rfl
    refine ⟨?_, ?_⟩
    · simpa only [mem_preimage, hFeq] using hxN
    · change (Matrix.of fun i j ↦ (W1p.gradient (u_R i) x) j).det ≠ 0
      rw [hGeq]
      exact hxReg
  have hdiff_zero : (volume : Measure E)
      ((ball (0 : E) ((R : ℝ) + 1) ∩ e ⁻¹' (f ⁻¹' N ∩ Reg)) \ (F_R ⁻¹' N ∩ Reg_R)) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_sub] with x hx ⟨h1, h2⟩
    exact h2 (hx h1)
  exact measure_mono_null (fun x hx ↦ by
    by_cases hxR : x ∈ F_R ⁻¹' N ∩ Reg_R
    · exact Or.inl hxR
    · exact Or.inr ⟨hx, hxR⟩) (measure_union_null hReg_R_zero hdiff_zero)

/-- If `f` satisfies the local `W^{1,p}` hypotheses (`1 ≤ p < ∞`) with weak Jacobian determinant
nonzero `μ`-almost everywhere (`μ ≪ volume`), then `μ.map f ≪ volume`. -/
theorem absolutelyContinuous_map_of_locally_w1p_ae_det_ne_zero
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : Fin n → (Fin n → ℝ) → (Fin n → ℝ)}
    (hloc : ∀ (R : ℕ) (i : Fin n),
      let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 ((R : ℝ) + 1), isOpen_ball⟩
      let e := WithLp.equiv 2 (Fin n → ℝ)
      HasWeakFDerivOn volume B (fun x ↦ f (e x) i)
        (fun x ↦ innerSL ℝ (e.symm (g i (e x)))) ∧
      MemLp (fun x ↦ f (e x) i) p (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
      MemLp (fun x ↦ e.symm (g i (e x))) p
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : Measure (Fin n → ℝ)} (hμ : μ ≪ volume)
    (hdet : ∀ᵐ x ∂μ, (Matrix.of fun i j ↦ g i x j).det ≠ 0) :
    μ.map f ≪ volume := by
  have hrest : μ.restrict {x | (Matrix.of fun i j ↦ g i x j).det ≠ 0} = μ :=
    Measure.restrict_eq_self_of_ae_mem hdet
  simpa only [hrest] using absolutelyContinuous_map_restrict_of_locally_w1p hp hloc hμ

/-- **Standard Gaussian Bouleau–Hirsch theorem on `Fin n → ℝ`.** If `f` is locally in `W^{1,p}`
(`1 ≤ p < ∞`) with weak Jacobian determinant nonzero almost everywhere under the standard product
Gaussian measure `γ^n`, then `γ^n.map f ≪ volume`. -/
theorem absolutelyContinuous_map_gaussianPi_of_locally_w1p
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : Fin n → (Fin n → ℝ) → (Fin n → ℝ)}
    (hloc : ∀ (R : ℕ) (i : Fin n),
      let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 ((R : ℝ) + 1), isOpen_ball⟩
      let e := WithLp.equiv 2 (Fin n → ℝ)
      HasWeakFDerivOn volume B (fun x ↦ f (e x) i)
        (fun x ↦ innerSL ℝ (e.symm (g i (e x)))) ∧
      MemLp (fun x ↦ f (e x) i) p (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) ∧
      MemLp (fun x ↦ e.symm (g i (e x))) p
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))))
    (hdet : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1),
      (Matrix.of fun i j ↦ g i x j).det ≠ 0) :
    (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map f ≪ volume := by
  have hγ : Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) ≪ volume :=
    Measure.AbsolutelyContinuous.pi fun _ ↦ gaussianReal_absolutelyContinuous 0 one_ne_zero
  exact absolutelyContinuous_map_of_locally_w1p_ae_det_ne_zero hp hloc hγ hdet

end LocalBouleauHirsch

/-! ### 6. Positive Nonlinear Witness and Degenerate-Jacobian Sharpness Witness -/

section Witnesses

/-- Nonlinear quadratic shear diffeomorphism `(x₀, x₁) ↦ (x₀, x₁ + x₀²)` on `Fin 2 → ℝ`, with
Jacobian determinant identically equal to `1`. -/
def quadShear2 (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x 0 else x 1 + (x 0) ^ 2

/-- **Positive witness**: the pushforward of the standard 2D Gaussian measure under the nonlinear
quadratic shear `quadShear2` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_map_gaussianPi_quadShear2 :
    (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)).map quadShear2 ≪ volume := by
  let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i x j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 2 * x 0 else 1)
  refine absolutelyContinuous_map_gaussianPi_of_locally_w1p (p := 2) ENNReal.ofNat_ne_top
    (g := g) ?_ ?_
  · intro R i
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 ((R : ℝ) + 1), isOpen_ball⟩
    let e := WithLp.equiv 2 (Fin 2 → ℝ)
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadShear2 (e y) i)
          (innerSL ℝ (e.symm (g i (e x)))) x := by
      intro x
      fin_cases i
      · change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadShear2 (e y) 0)
          (innerSL ℝ (e.symm (g 0 (e x)))) x
        have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadShear2 (e y) 0) =
            fun y ↦ innerSL ℝ (e.symm (g 0 (e x))) y := by
          ext y
          simp [quadShear2, g, e, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct]
        rw [h0]
        exact (innerSL ℝ (e.symm (g 0 (e x)))).hasFDerivAt
      · change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadShear2 (e y) 1)
          (innerSL ℝ (e.symm (g 1 (e x)))) x
        have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p0 y) ^ 2)
            ((2 * p0 x) • p0) x := by
          have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y * p0 y)
              (p0 x • p0 + p0 x • p0) x := p0.hasFDerivAt.mul p0.hasFDerivAt
          have hLmul : p0 x • p0 + p0 x • p0 = (2 * p0 x) • p0 := by
            ext y; simp; ring
          simpa only [sq, hLmul] using hmul
        have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p1 y + (p0 y) ^ 2)
            (p1 + (2 * p0 x) • p0) x := p1.hasFDerivAt.add hsq
        have hL : p1 + (2 * p0 x) • p0 = innerSL ℝ (e.symm (g 1 (e x))) := by
          ext y
          simp [p0, p1, g, e, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, Fin.sum_univ_two]
          ring
        rw [hL] at hsum
        simpa [quadShear2, e, p0, p1] using hsum
    have hcont_f : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadShear2 (e y) i) := by
      fin_cases i
      · exact p0.continuous
      · exact p1.continuous.add (p0.continuous.pow 2)
    have hcont_g : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ e.symm (g i (e y))) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
      fin_cases i <;> fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const.mul p0.continuous
      · exact continuous_const
    have hc1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadShear2 (e y) i) := by
      fin_cases i
      · exact p0.contDiff
      · exact p1.contDiff.add (p0.contDiff.pow 2)
    have hweak : HasWeakFDerivOn volume B (fun y ↦ quadShear2 (e y) i)
        (fun y ↦ innerSL ℝ (e.symm (g i (e y)))) := by
      have hw := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := B) hc1.contDiffOn
      refine hw.congr_ae_deriv (.of_forall fun x ↦ ?_)
      dsimp only
      have hgr : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ quadShear2 (e y) i) x =
          e.symm (g i (e x)) :=
        (hasGradientAt_iff_hasFDerivAt.2 (hgrad_eq x)).gradient
      rw [hgr]
    refine ⟨hweak,
      hcont_f.continuousOn.memLp_restrict_of_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((R : ℝ) + 1))
        B.isOpen.measurableSet ball_subset_closedBall 2,
      hcont_g.continuousOn.memLp_restrict_of_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((R : ℝ) + 1))
        B.isOpen.measurableSet ball_subset_closedBall 2⟩
  · refine Eventually.of_forall fun x ↦ ?_
    rw [Matrix.det_fin_two]
    simp [g]

/-- **Sharpness witness**: the constant zero map on `Fin 2 → ℝ` (whose weak Jacobian determinant
vanishes identically) fails absolute continuity of its standard 2D Gaussian pushforward with
respect to Lebesgue measure. -/
theorem not_absolutelyContinuous_map_gaussianPi_zero :
    ¬ ((Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)).map
        (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) ≪ volume) := by
  intro hac
  have hzero : volume ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) = 0 := by
    have hsing : (volume : Measure (EuclideanSpace ℝ (Fin 2))) {0} = 0 := by
      have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      rw [← Metric.closedBall_zero, Measure.addHaar_closedBall _ 0 le_rfl, hdim,
        zero_pow (by norm_num), ENNReal.ofReal_zero, zero_mul]
    have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' {(0 : Fin 2 → ℝ)} = {0} := by
      ext x
      simp [WithLp.ofLp_eq_zero]
    rw [← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet, hpre, hsing]
  have h1 : ((Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)).map
      (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ))) {(0 : Fin 2 → ℝ)} = 1 := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton 0)]
    simp [measure_univ]
  have h0 := hac hzero
  rw [h1] at h0
  exact one_ne_zero h0

end Witnesses

end Sobolev
