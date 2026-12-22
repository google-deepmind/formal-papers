module

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Probability.LargeDeviations.MarkovSanov

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Markovian Sanov Large Deviation Principle and Variational Duality

This module establishes the full Donsker–Varadhan / Markovian Sanov large deviation principle
(`HasLDP`) and Fenchel–Legendre variational duality for finite-state irreducible Markov chains
on top of `PaperLib.Probability.LargeDeviations.MarkovSanov`:

1. **Tilted log-Perron root and exponential moment asymptotics**: `tiltedLogPerronRoot` (`log` of
   the Perron root of `tiltedMatrix P f`), invariance under coboundary shifts
   `f (i, j) + g j - g i`, vanishing at `f = 0` for irreducible stochastic `P`, and exact
   logarithmic moment generating limit `tendsto_mul_log_integral_exp_pairSum` for any initial
   distribution `ν`.
2. **Fenchel–Legendre variational duality and zero locus**: `markovSanovRateMatrix_eq_iSup`
   identifying `markovSanovRateMatrix P hP θ` with
   `sup_f (∑ i j, θ {(i, j)} f (i, j) - tiltedLogPerronRoot P f)` across all pair probability
   measures `θ`, and `markovSanovRateMatrix_eq_zero_iff` characterizing the unique zero at
   `stationaryPairMeasure P hIrr`.
3. **Pair-chain ergodic theorem and full Markovian Sanov LDP**:
   `ae_tendsto_empiricalPairMeasure_markovChainLaw` (almost-sure convergence of
   `empiricalPairMeasure ω n` to `stationaryPairMeasure P hIrr` from any initial distribution via
   the lifted transition-pair unichain on `α × α`) and `hasLDP_empiricalPairMeasure_markovChainLaw`
   (`HasLDP` at speed `(n + 1)⁻¹` with good rate function `markovSanovRateMatrix P hP`).

## Main declarations

* `ProbabilityTheory.tiltedLogPerronRoot`, `ProbabilityTheory.tiltedLogPerronRoot_def`,
  `ProbabilityTheory.tiltedLogPerronRoot_zero_of_isStochasticMatrix`,
  `ProbabilityTheory.tiltedLogPerronRoot_add_coboundary`,
  `ProbabilityTheory.tendsto_mul_log_integral_exp_pairSum`
* `ProbabilityTheory.stationaryPairMeasure`, `ProbabilityTheory.stationaryPairMeasure_def`,
  `ProbabilityTheory.markovSanovRateMatrix_eq_iSup`,
  `ProbabilityTheory.markovSanovRateMatrix_eq_zero_iff`
* `ProbabilityTheory.ae_tendsto_empiricalPairMeasure_markovChainLaw`,
  `ProbabilityTheory.hasLDP_empiricalPairMeasure_markovChainLaw`

## References

* Haricharan Balasundaram, V. Arvind Rameshwar, *The Asymptotics of Language Model Alignment
  with Memory*, arXiv:2610.01828 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory InformationTheory Set Topology
open TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Tilted log-Perron root and exponential moment asymptotics -/

section TiltedLogPerron

variable {α : Type*}

/-- The logarithmic Perron eigenvalue `log (perronRoot (tiltedMatrix P f))` associated with
transition matrix `P` and pair potential `f : α × α → ℝ`. -/
noncomputable def tiltedLogPerronRoot [Fintype α] (P : Matrix α α ℝ) (f : α × α → ℝ) : ℝ :=
  Real.log (perronRoot (tiltedMatrix P f))

/-- Definitional expansion of `tiltedLogPerronRoot`. -/
theorem tiltedLogPerronRoot_def [Fintype α] (P : Matrix α α ℝ) (f : α × α → ℝ) :
    tiltedLogPerronRoot P f = Real.log (perronRoot (tiltedMatrix P f)) := rfl

/-- For an irreducible stochastic matrix `P`, `tiltedLogPerronRoot P 0 = 0`. -/
theorem tiltedLogPerronRoot_zero_of_isStochasticMatrix [Fintype α] [Nonempty α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    tiltedLogPerronRoot P 0 = 0 := by
  have htilted : tiltedMatrix P 0 = P := by ext i j; simp
  have hmul : P *ᵥ (fun _ : α ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : α ↦ (1 : ℝ)) := by
    ext i; simp [Matrix.mulVec, dotProduct, hP.row_sum i]
  have hr : perronRoot P = 1 :=
    perronRoot_eq_of_isIrreducible_mulVec hIrr zero_le_one (fun _ ↦ zero_lt_one) hmul
  rw [tiltedLogPerronRoot_def, htilted, hr, Real.log_one]

/-- Adding a discrete coboundary `(i, j) ↦ g j - g i` to a pair potential leaves
`tiltedLogPerronRoot P` invariant whenever `P` is irreducible. -/
theorem tiltedLogPerronRoot_add_coboundary [Fintype α] [Nonempty α]
    {P : Matrix α α ℝ} (hIrr : P.IsIrreducible) (f : α × α → ℝ) (g : α → ℝ) :
    tiltedLogPerronRoot P (fun p ↦ f p + g p.2 - g p.1) = tiltedLogPerronRoot P f := by
  classical
  let G := tiltedMatrix P f
  let G' := tiltedMatrix P (fun p ↦ f p + g p.2 - g p.1)
  have hG : G.IsIrreducible := isIrreducible_tiltedMatrix hIrr f
  have hG' : G'.IsIrreducible := isIrreducible_tiltedMatrix hIrr _
  obtain ⟨r, hr_pos, hr_eq, v, _, hv_pos, _, hGv, _, _⟩ :=
    hG.exists_normalized_perron_eigenvectors
  let w : α → ℝ := fun i ↦ Real.exp (-g i) * v i
  have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (Real.exp_pos _) (hv_pos i)
  have hG'w : G' *ᵥ w = r • w := by
    ext i
    simp only [G', w, Matrix.mulVec, dotProduct, tiltedMatrix_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ j : α,
        P i j * Real.exp (f (i, j) + g j - g i) * (Real.exp (-g j) * v j) =
          Real.exp (-g i) * (P i j * Real.exp (f (i, j)) * v j) := fun j ↦ by
      rw [show f (i, j) + g j - g i = (-g i) + (f (i, j) + g j) by ring,
        Real.exp_add, Real.exp_add]
      have hcancel : Real.exp (g j) * Real.exp (-g j) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc P i j * (Real.exp (-g i) * (Real.exp (f (i, j)) * Real.exp (g j))) *
            (Real.exp (-g j) * v j)
          = Real.exp (-g i) * (P i j * Real.exp (f (i, j)) * v j) *
              (Real.exp (g j) * Real.exp (-g j)) := by ring
        _ = Real.exp (-g i) * (P i j * Real.exp (f (i, j)) * v j) := by rw [hcancel, mul_one]
    simp_rw [hterm, ← Finset.mul_sum]
    have hi := congrFun hGv i
    simp only [G, Matrix.mulVec, dotProduct, tiltedMatrix_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]; ring
  have hr' : perronRoot G' = r :=
    perronRoot_eq_of_isIrreducible_mulVec hG' hr_pos.le hw_pos hG'w
  rw [tiltedLogPerronRoot_def, tiltedLogPerronRoot_def, hr', ← hr_eq]

private lemma pow_mulVec_of_mulVec_eq_smul [Fintype α] [DecidableEq α]
    (G : Matrix α α ℝ) (r : ℝ) (v : α → ℝ) (hGv : G *ᵥ v = r • v) (m : ℕ) :
    (G ^ m) *ᵥ v = (r ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hGv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

/-- **Asymptotic logarithmic moment generating function for Markov pair sums.** For any
irreducible stochastic matrix `P` and any initial probability distribution `ν`,
`(n + 1)⁻¹ * log ∫⁻ ω, exp (∑ k : Fin (n + 1), f (ω k, ω (k + 1))) dℙ_{ν, P}` converges to
`tiltedLogPerronRoot P f` as `n → ∞`. -/
theorem tendsto_mul_log_integral_exp_pairSum [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {ν : α → ℝ} (hν : IsProbDist ν) (f : α × α → ℝ) :
    Tendsto (fun n : ℕ ↦
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1))))
          ∂markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)))
      atTop (𝓝 ((tiltedLogPerronRoot P f : ℝ) : EReal)) := by
  classical
  let G := tiltedMatrix P f
  have hG_nn : ∀ i j, 0 ≤ G i j := tiltedMatrix_nonneg hP.nonneg f
  have hG : G.IsIrreducible := isIrreducible_tiltedMatrix hIrr f
  obtain ⟨r, hr_pos, hr_eq, v, _, hv_pos, _, hGv, _, _⟩ :=
    hG.exists_normalized_perron_eigenvectors
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hv_pos j
  have hvmax_pos : 0 < vmax := by
    obtain ⟨j₀⟩ := ‹Nonempty α›
    exact lt_of_lt_of_le (hv_pos j₀) (Finset.le_sup' v (Finset.mem_univ j₀))
  have hv_le : ∀ j : α, vmin ≤ v j ∧ v j ≤ vmax := fun j ↦
    ⟨Finset.inf'_le v (Finset.mem_univ j), Finset.le_sup' v (Finset.mem_univ j)⟩
  let Z : ℕ → ℝ := fun n ↦ ∑ i : α, ν i * ∑ j : α, (G ^ (n + 1)) i j
  have hZ_bounds : ∀ n : ℕ,
      (vmin / vmax) * r ^ (n + 1) ≤ Z n ∧ Z n ≤ (vmax / vmin) * r ^ (n + 1) := by
    intro n
    have hpow_eig := pow_mulVec_of_mulVec_eq_smul G r v hGv (n + 1)
    have hrow : ∀ i : α,
        (vmin / vmax) * r ^ (n + 1) ≤ ∑ j : α, (G ^ (n + 1)) i j ∧
          ∑ j : α, (G ^ (n + 1)) i j ≤ (vmax / vmin) * r ^ (n + 1) := by
      intro i
      have hpow_nn : ∀ j, 0 ≤ (G ^ (n + 1)) i j := fun j ↦ pow_apply_nonneg hG_nn (n + 1) i j
      have hi_eig : ∑ j : α, (G ^ (n + 1)) i j * v j = r ^ (n + 1) * v i := by
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hpow_eig i
      have hlow_sum : (∑ j : α, (G ^ (n + 1)) i j) * vmin ≤ r ^ (n + 1) * v i := by
        rw [Finset.sum_mul, ← hi_eig]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv_le j).1 (hpow_nn j)
      have hup_sum : r ^ (n + 1) * v i ≤ (∑ j : α, (G ^ (n + 1)) i j) * vmax := by
        rw [Finset.sum_mul, ← hi_eig]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv_le j).2 (hpow_nn j)
      have hrpow_nn : 0 ≤ r ^ (n + 1) := pow_nonneg hr_pos.le (n + 1)
      constructor
      · rw [div_mul_eq_mul_div, div_le_iff₀ hvmax_pos, mul_comm vmin]
        exact (mul_le_mul_of_nonneg_left (hv_le i).1 hrpow_nn).trans hup_sum
      · rw [div_mul_eq_mul_div, le_div_iff₀ hvmin_pos]
        calc (∑ j : α, (G ^ (n + 1)) i j) * vmin
            ≤ r ^ (n + 1) * v i := hlow_sum
          _ ≤ r ^ (n + 1) * vmax := mul_le_mul_of_nonneg_left (hv_le i).2 hrpow_nn
          _ = vmax * r ^ (n + 1) := mul_comm _ _
    constructor
    · calc (vmin / vmax) * r ^ (n + 1)
          = ∑ i : α, ν i * ((vmin / vmax) * r ^ (n + 1)) := by
              rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
        _ ≤ Z n := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hrow i).1 (hν.nonneg i)
    · calc Z n
          ≤ ∑ i : α, ν i * ((vmax / vmin) * r ^ (n + 1)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i).2 (hν.nonneg i)
        _ = (vmax / vmin) * r ^ (n + 1) := by
              rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
  have hZ_eq : ∀ n : ℕ,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1))))
        ∂markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)) =
        ENNReal.ofReal (Z n) := by
    intro n
    rw [integral_exp_pairSum_markovChainLaw]
    have hker : (Matrix.of fun a b ↦ (markovKernelOfMatrix P hP a).real {b}) = P := by
      ext a b; simp
    simp_rw [hker, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply]
    have hZ_nn : ∀ i : α, 0 ≤ ν i * ∑ j : α, (G ^ (n + 1)) i j := fun i ↦
      mul_nonneg (hν.nonneg i) (Finset.sum_nonneg fun j _ ↦ pow_apply_nonneg hG_nn (n + 1) i j)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hZ_nn i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (hν.nonneg i),
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ pow_apply_nonneg hG_nn (n + 1) i j)]
  have hZ_pos : ∀ n : ℕ, 0 < Z n := fun n ↦
    lt_of_lt_of_le (mul_pos (div_pos hvmin_pos hvmax_pos) (pow_pos hr_pos (n + 1)))
      (hZ_bounds n).1
  have hreal_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (Z n))
      atTop (𝓝 (Real.log r)) := by
    have hlow_lim : Tendsto (fun n : ℕ ↦
        Real.log r + ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (vmin / vmax)) atTop (𝓝 (Real.log r)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (vmin / vmax))
          atTop (𝓝 (0 * Real.log (vmin / vmax))) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const _
      simpa using tendsto_const_nhds.add h0
    have hup_lim : Tendsto (fun n : ℕ ↦
        Real.log r + ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (vmax / vmin)) atTop (𝓝 (Real.log r)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (vmax / vmin))
          atTop (𝓝 (0 * Real.log (vmax / vmin))) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const _
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun n ↦ ?_) (fun n ↦ ?_)
    · have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log ((vmin / vmax) * r ^ (n + 1)) ≤ Real.log (Z n) :=
        Real.log_le_log (mul_pos (div_pos hvmin_pos hvmax_pos) (pow_pos hr_pos (n + 1)))
          (hZ_bounds n).1
      rw [Real.log_mul (div_pos hvmin_pos hvmax_pos).ne' (pow_pos hr_pos (n + 1)).ne',
        Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
      have hcancel : ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * Real.log r) = Real.log r := by
        field_simp [hn_pos.ne']
      linarith
    · have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log (Z n) ≤ Real.log ((vmax / vmin) * r ^ (n + 1)) :=
        Real.log_le_log (hZ_pos n) (hZ_bounds n).2
      rw [Real.log_mul (div_pos hvmax_pos hvmin_pos).ne' (pow_pos hr_pos (n + 1)).ne',
        Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
      have hcancel : ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * Real.log r) = Real.log r := by
        field_simp [hn_pos.ne']
      linarith
  have her : (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1))))
        ∂markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP))) =
      fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ * Real.log (Z n) : ℝ) : EReal) := by
    ext n; rw [hZ_eq n, ENNReal.log_ofReal_of_pos (hZ_pos n), ← EReal.coe_mul]
  rw [her, tiltedLogPerronRoot_def, ← hr_eq]
  exact EReal.tendsto_coe.2 hreal_lim

end TiltedLogPerron

/-! ### 2. Fenchel–Legendre variational duality and unique zero of `markovSanovRateMatrix` -/

section VariationalDuality

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
  [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]

/-- The stationary pair probability measure `π ⊗ P` on `α × α` associated with an irreducible
stochastic matrix `P`. -/
noncomputable def stationaryPairMeasure (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) : ProbabilityMeasure (α × α) :=
  ⟨markovPairMeasure (hIrr.isUnichain hP).stationary P,
    isProbabilityMeasure_markovPairMeasure (hIrr.isUnichain hP).isProbDist_stationary hP⟩

/-- Definitional expansion of `stationaryPairMeasure`. -/
theorem stationaryPairMeasure_def (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) :
    stationaryPairMeasure P hP hIrr =
      ⟨markovPairMeasure (hIrr.isUnichain hP).stationary P,
        isProbabilityMeasure_markovPairMeasure (hIrr.isUnichain hP).isProbDist_stationary hP⟩ := rfl

/-- Real singleton evaluation of `stationaryPairMeasure`. -/
@[simp, grind =]
theorem stationaryPairMeasure_real_singleton (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (i j : α) :
    (stationaryPairMeasure P hP hIrr {(i, j)} : ℝ) =
      (hIrr.isUnichain hP).stationary i * P i j := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, stationaryPairMeasure_def, Measure.real]
  change (markovPairMeasure (hIrr.isUnichain hP).stationary P {(i, j)}).toReal = _
  rw [markovPairMeasure_singleton, ENNReal.toReal_ofReal
    (mul_nonneg ((hIrr.isUnichain hP).isProbDist_stationary.nonneg i) (hP.nonneg i j))]

omit [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [BorelSpace α] in
private lemma tiltedLogPerronRoot_le_of_shifted_upper
    {P : Matrix α α ℝ} (hIrr : P.IsIrreducible) {f : α × α → ℝ} {p : Matrix α α ℝ}
    (hp : IsStochasticMatrix p) {c : ℝ} (_hc : 0 ≤ c)
    (hbound : ∀ i j, tiltedMatrix P f i j ≤ p i j + c) :
    tiltedLogPerronRoot P f ≤ Real.log (1 + (Fintype.card α : ℝ) * c) := by
  classical
  have hG_irr : (tiltedMatrix P f).IsIrreducible := isIrreducible_tiltedMatrix hIrr f
  have hr_pos : 0 < perronRoot (tiltedMatrix P f) := perronRoot_pos_of_isIrreducible hG_irr
  have hnorm : linftyOpNorm (tiltedMatrix P f) ≤ 1 + (Fintype.card α : ℝ) * c := by
    rw [linftyOpNorm_eq_linftyVecNorm_rowSum (tiltedMatrix_nonneg hIrr.nonneg f),
      linftyVecNorm_eq_sup'_of_nonempty]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hsum_nn : 0 ≤ ∑ j : α, tiltedMatrix P f i j :=
      Finset.sum_nonneg fun j _ ↦ tiltedMatrix_nonneg hIrr.nonneg f i j
    rw [abs_of_nonneg hsum_nn]
    calc ∑ j : α, tiltedMatrix P f i j
        ≤ ∑ j : α, (p i j + c) := Finset.sum_le_sum fun j _ ↦ hbound i j
      _ = (∑ j : α, p i j) + ∑ _j : α, c := Finset.sum_add_distrib
      _ = 1 + (Fintype.card α : ℝ) * c := by
          rw [hp.row_sum i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact Real.log_le_log hr_pos ((perronRoot_le_linftyOpNorm _).trans hnorm)

private lemma iSup_ofReal_eq_top_of_unbounded {ι : Type*} (φ : ι → ℝ)
    (h : ∀ M : ℝ, ∃ i : ι, M ≤ φ i) :
    (⨆ i : ι, ENNReal.ofReal (φ i)) = ∞ := by
  rw [eq_top_iff, le_iSup_iff]
  intro b hb
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi⟩ := h (b.toReal + 1)
  have hle : b < ENNReal.ofReal (φ i) := by
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg (by linarith)) |>.mpr
      (by linarith)
  exact absurd (hle.trans_le (hb i)) (lt_irrefl b)

omit [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [BorelSpace α] in
private lemma variational_pairDot_sub_le {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {μ : α → ℝ} (hμ : IsProbDist μ) {p : Matrix α α ℝ}
    (hp : IsStochasticMatrix p) (hstat : IsStationaryMeasure p μ)
    (hsupp : ∀ i j, P i j = 0 → μ i * p i j = 0) (f : α × α → ℝ) :
    (∑ i : α, ∑ j : α, (μ i * p i j) * f (i, j)) - tiltedLogPerronRoot P f ≤
      ∑ i : α, ∑ j : α, μ i * p i j * Real.log (p i j / P i j) := by
  classical
  let G := tiltedMatrix P f
  have hG : G.IsIrreducible := isIrreducible_tiltedMatrix hIrr f
  obtain ⟨r, hr_pos, hr_eq, v, _, hv_pos, _, hGv, _, _⟩ :=
    hG.exists_normalized_perron_eigenvectors
  let q : Matrix α α ℝ := fun i j ↦ G i j * v j / (r * v i)
  have hq : IsStochasticMatrix q := by
    refine ⟨fun i j ↦ div_nonneg (mul_nonneg (tiltedMatrix_nonneg hP.nonneg f i j)
      (hv_pos j).le) (mul_pos hr_pos (hv_pos i)).le, fun i ↦ ?_⟩
    simp_rw [q, ← Finset.sum_div]
    have hi : ∑ j : α, G i j * v j = r * v i := by
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hGv i
    rw [hi, div_self (mul_pos hr_pos (hv_pos i)).ne']
  have hkl_nn : 0 ≤ ∑ i : α, ∑ j : α, μ i * p i j * Real.log (p i j / q i j) := by
    have hterm : ∀ i j : α,
        μ i * q i j * klFun (p i j / q i j) =
          μ i * p i j * Real.log (p i j / q i j) - μ i * p i j + μ i * q i j := by
      intro i j
      by_cases hμ0 : μ i = 0
      · simp [hμ0]
      by_cases hp0 : p i j = 0
      · simp [hp0, klFun_zero]
      have hP_pos : 0 < P i j :=
        lt_of_le_of_ne (hP.nonneg i j) fun h ↦ mul_ne_zero hμ0 hp0 (hsupp i j h.symm)
      have hG_pos : 0 < G i j := mul_pos hP_pos (Real.exp_pos _)
      have hq_pos : 0 < q i j := div_pos (mul_pos hG_pos (hv_pos j)) (mul_pos hr_pos (hv_pos i))
      rw [klFun_apply]
      field_simp [hq_pos.ne']
      ring
    have hsum_ge : 0 ≤ ∑ i : α, ∑ j : α, μ i * q i j * klFun (p i j / q i j) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hμ.nonneg i) (hq.nonneg i j))
          (klFun_nonneg (div_nonneg (hp.nonneg i j) (hq.nonneg i j)))
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_ge
    have hsp : ∑ i : α, ∑ j : α, μ i * p i j = 1 := by
      simp_rw [← Finset.mul_sum, hp.row_sum, mul_one, hμ.sum_eq_one]
    have hsq : ∑ i : α, ∑ j : α, μ i * q i j = 1 := by
      simp_rw [← Finset.mul_sum, hq.row_sum, mul_one, hμ.sum_eq_one]
    linarith
  have hdecomp : ∀ i j : α,
      μ i * p i j * Real.log (p i j / q i j) =
        μ i * p i j * Real.log (p i j / P i j) - μ i * p i j * f (i, j) +
          μ i * p i j * Real.log r + μ i * p i j * Real.log (v i) -
          μ i * p i j * Real.log (v j) := by
    intro i j
    by_cases h0 : μ i * p i j = 0
    · simp [h0]
    · have hp_pos : 0 < p i j := lt_of_le_of_ne (hp.nonneg i j) (fun h ↦ h0 (by simp [← h]))
      have hP_pos : 0 < P i j :=
        lt_of_le_of_ne (hP.nonneg i j) (fun h ↦ h0 (hsupp i j h.symm))
      have hG_pos : 0 < G i j := mul_pos hP_pos (Real.exp_pos _)
      have hq_pos : 0 < q i j := div_pos (mul_pos hG_pos (hv_pos j)) (mul_pos hr_pos (hv_pos i))
      have hlog : Real.log (p i j / q i j) =
          Real.log (p i j / P i j) - f (i, j) + Real.log r +
            Real.log (v i) - Real.log (v j) := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hp_pos.ne' hP_pos.ne']
        dsimp only [q]
        rw [Real.log_div (mul_pos hG_pos (hv_pos j)).ne' (mul_pos hr_pos (hv_pos i)).ne',
          Real.log_mul hG_pos.ne' (hv_pos j).ne', Real.log_mul hr_pos.ne' (hv_pos i).ne']
        have hlogG : Real.log (G i j) = Real.log (P i j) + f (i, j) := by
          dsimp only [G]
          rw [tiltedMatrix_apply, Real.log_mul hP_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        rw [hlogG]
        ring
      rw [hlog]
      ring
  simp_rw [hdecomp, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hkl_nn
  have hsub_sum :
      (∑ x : α, ∑ y : α,
        (μ x * p x y * Real.log (p x y / P x y) - μ x * p x y * f (x, y))) =
        (∑ x : α, ∑ y : α, μ x * p x y * Real.log (p x y / P x y)) -
          ∑ x : α, ∑ y : α, μ x * p x y * f (x, y) := by
    simp_rw [Finset.sum_sub_distrib]
  have hvr : ∑ i : α, ∑ j : α, μ i * p i j * Real.log r = tiltedLogPerronRoot P f := by
    rw [tiltedLogPerronRoot_def, ← hr_eq]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hp.row_sum, mul_one, hμ.sum_eq_one, one_mul]
  have hvi : ∑ i : α, ∑ j : α, μ i * p i j * Real.log (v i) =
      ∑ i : α, μ i * Real.log (v i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hp.row_sum i, mul_one]
  have hvj : ∑ i : α, ∑ j : α, μ i * p i j * Real.log (v j) =
      ∑ j : α, μ j * Real.log (v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    have hj := congrFun hstat j
    simp only [Matrix.vecMul, dotProduct] at hj
    rw [hj]
  rw [hsub_sum, hvr, hvi, hvj] at hkl_nn
  linarith

/-- **Fenchel–Legendre variational formula for the Markovian Sanov rate functional.** For any
irreducible stochastic matrix `P` and any pair probability measure `θ` on `α × α`,
`markovSanovRateMatrix P hP θ` equals
`⨆ f, ENNReal.ofReal (∑ i j, θ {(i, j)} * f (i, j) - tiltedLogPerronRoot P f)`. -/
theorem markovSanovRateMatrix_eq_iSup (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (θ : ProbabilityMeasure (α × α)) :
    markovSanovRateMatrix P hP θ =
      ⨆ f : α × α → ℝ, ENNReal.ofReal
        (∑ i : α, ∑ j : α, (θ : Measure (α × α)).real {(i, j)} * f (i, j) -
          tiltedLogPerronRoot P f) := by
  classical
  let pairDot : (α × α → ℝ) → ℝ := fun f ↦
    ∑ i : α, ∑ j : α, (θ : Measure (α × α)).real {(i, j)} * f (i, j)
  by_cases hinv : IsShiftInvariantPair θ
  · obtain ⟨μ, p, hμ, hp, hstat, hmul⟩ := exists_stationary_of_isShiftInvariantPair P hP hinv
    rw [markovSanovRateMatrix_eq_markovKLDiv P hP hinv hμ hp hmul]
    by_cases hsupp : ∀ i j, P i j = 0 → μ i * p i j = 0
    · rw [markovKLDiv_eq_ofReal_sum hμ hp hP hsupp]
      set J : ℝ := ∑ i : α, ∑ j : α, μ i * p i j * Real.log (p i j / P i j)
      refine le_antisymm ?_ (iSup_le fun f ↦ ENNReal.ofReal_le_ofReal ?_)
      · by_cases htop :
            (⨆ f : α × α → ℝ, ENNReal.ofReal (pairDot f - tiltedLogPerronRoot P f)) = ∞
        · exact htop ▸ le_top
        · rw [← ENNReal.ofReal_toReal htop]
          refine ENNReal.ofReal_le_ofReal ?_
          let S : ℝ :=
            (⨆ f : α × α → ℝ, ENNReal.ofReal (pairDot f - tiltedLogPerronRoot P f)).toReal
          let fseq : ℕ → α × α → ℝ := fun M ab ↦
            if 0 < P ab.1 ab.2 ∧ 0 < p ab.1 ab.2 then Real.log (p ab.1 ab.2 / P ab.1 ab.2)
            else -((M : ℝ))
          have hdot_eq : ∀ M : ℕ, pairDot (fseq M) = J := fun M ↦ by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hmul i j]
            by_cases h0 : μ i * p i j = 0
            · simp [h0]
            · have hp_pos : 0 < p i j := lt_of_le_of_ne (hp.nonneg i j) (fun h ↦ h0 (by simp [← h]))
              have hP_pos : 0 < P i j :=
                lt_of_le_of_ne (hP.nonneg i j) (fun h ↦ h0 (hsupp i j h.symm))
              simp [fseq, hP_pos, hp_pos]
          have hlog_le : ∀ M : ℕ,
              tiltedLogPerronRoot P (fseq M) ≤
                Real.log (1 + (Fintype.card α : ℝ) * Real.exp (-((M : ℝ)))) := by
            intro M
            refine tiltedLogPerronRoot_le_of_shifted_upper hIrr hp (Real.exp_pos _).le
              fun i j ↦ ?_
            rw [tiltedMatrix_apply]
            by_cases hij : 0 < P i j ∧ 0 < p i j
            · simp only [fseq, hij, and_self, ↓reduceIte]
              rw [Real.exp_log (div_pos hij.2 hij.1), mul_div_cancel₀ _ hij.1.ne']
              exact le_add_of_nonneg_right (Real.exp_pos _).le
            · simp only [fseq, hij, ↓reduceIte]
              rcases (hP.nonneg i j).eq_or_lt with hP0 | hPpos
              · rw [← hP0, zero_mul]
                exact add_nonneg (hp.nonneg i j) (Real.exp_pos _).le
              · have hp0 : p i j = 0 :=
                  le_antisymm (not_lt.mp fun h ↦ hij ⟨hPpos, h⟩) (hp.nonneg i j)
                have hP_le : P i j ≤ 1 := by
                  simpa [hP.row_sum i] using Finset.single_le_sum
                    (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)
                rw [hp0, zero_add]
                exact mul_le_of_le_one_left (Real.exp_pos _).le hP_le
          have hseq_le : ∀ M : ℕ,
              J - Real.log (1 + (Fintype.card α : ℝ) * Real.exp (-((M : ℝ)))) ≤ S := by
            intro M
            have hmem : ENNReal.ofReal (pairDot (fseq M) - tiltedLogPerronRoot P (fseq M)) ≤
                ⨆ f : α × α → ℝ, ENNReal.ofReal (pairDot f - tiltedLogPerronRoot P f) :=
              le_iSup (fun f : α × α → ℝ ↦ ENNReal.ofReal (pairDot f - tiltedLogPerronRoot P f))
                (fseq M)
            have hto : pairDot (fseq M) - tiltedLogPerronRoot P (fseq M) ≤ S :=
              ENNReal.ofReal_le_iff_le_toReal htop |>.mp hmem
            linarith [hdot_eq M, hlog_le M]
          have hlim : Tendsto
              (fun M : ℕ ↦ J - Real.log (1 + (Fintype.card α : ℝ) * Real.exp (-((M : ℝ)))))
              atTop (𝓝 (J - Real.log (1 + (Fintype.card α : ℝ) * 0))) := by
            refine tendsto_const_nhds.sub (Real.continuousAt_log (by norm_num) |>.tendsto.comp ?_)
            exact tendsto_const_nhds.add (tendsto_const_nhds.mul
              (Real.tendsto_exp_atBot.comp
                (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
          simpa using le_of_tendsto hlim (Eventually.of_forall hseq_le)
      · have hdot_eq : pairDot f = ∑ i : α, ∑ j : α, (μ i * p i j) * f (i, j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hmul i j]
        change pairDot f - tiltedLogPerronRoot P f ≤ _
        rw [hdot_eq]
        exact variational_pairDot_sub_le hP hIrr hμ hp hstat hsupp f
    · push Not at hsupp
      obtain ⟨i₀, j₀, hP0, hpos⟩ := hsupp
      have hpos_lt : 0 < μ i₀ * p i₀ j₀ :=
        lt_of_le_of_ne (mul_nonneg (hμ.nonneg i₀) (hp.nonneg i₀ j₀)) (Ne.symm hpos)
      rw [markovKLDiv_eq_top_of_pos_of_nonpos hP0.le (hμ.nonneg i₀) hpos_lt]
      symm
      refine iSup_ofReal_eq_top_of_unbounded _ fun M ↦ ?_
      let f : α × α → ℝ :=
        fun ab ↦ if ab.1 = i₀ ∧ ab.2 = j₀ then (max M 0) / (μ i₀ * p i₀ j₀) else 0
      refine ⟨f, ?_⟩
      have htilted : tiltedMatrix P f = P := by
        ext i j
        rw [tiltedMatrix_apply]
        by_cases hij : i = i₀ ∧ j = j₀
        · rcases hij with ⟨rfl, rfl⟩; simp [hP0]
        · simp [f, hij]
      have hlog0 : tiltedLogPerronRoot P f = 0 := by
        have h0 := tiltedLogPerronRoot_zero_of_isStochasticMatrix hP hIrr
        have htil0 : tiltedMatrix P 0 = P := by ext a b; simp
        rw [tiltedLogPerronRoot_def, htilted, ← htil0]; exact h0
      have hdot : pairDot f = max M 0 := by
        simp only [pairDot, f]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
          (fun hj ↦ absurd (Finset.mem_univ j₀) hj)]
        simp [hmul i₀ j₀, mul_div_cancel₀ _ hpos_lt.ne']
      change _ ≤ pairDot f - tiltedLogPerronRoot P f
      rw [hdot, hlog0, sub_zero]
      exact le_max_left M 0
  · have hnot : markovSanovRateMatrix P hP θ = ∞ :=
      markovSanovRate_of_not_isShiftInvariantPair _ hinv
    rw [hnot]
    symm
    rw [isShiftInvariantPair_iff, not_forall] at hinv
    obtain ⟨j₀, hj₀⟩ := hinv
    set Δ : ℝ := (∑ i : α, (θ : Measure (α × α)).real {(i, j₀)}) -
      ∑ k : α, (θ : Measure (α × α)).real {(j₀, k)}
    have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hj₀
    refine iSup_ofReal_eq_top_of_unbounded _ fun M ↦ ?_
    let c : ℝ := M / Δ
    let g : α → ℝ := fun x ↦ if x = j₀ then c else 0
    let f : α × α → ℝ := fun p ↦ (0 : α × α → ℝ) p + g p.2 - g p.1
    refine ⟨f, ?_⟩
    have hlog0 : tiltedLogPerronRoot P f = 0 :=
      (tiltedLogPerronRoot_add_coboundary hIrr 0 g).trans
        (tiltedLogPerronRoot_zero_of_isStochasticMatrix hP hIrr)
    have hdot : pairDot f = M := by
      have h1 : ∀ i j : α, (θ : Measure (α × α)).real {(i, j)} * f (i, j) =
          (θ : Measure (α × α)).real {(i, j)} * g j -
            (θ : Measure (α × α)).real {(i, j)} * g i := fun i j ↦ by
        simp only [f, Pi.zero_apply, zero_add]; ring
      simp_rw [pairDot, h1, Finset.sum_sub_distrib]
      have hsnd : (∑ i : α, ∑ j : α, (θ : Measure (α × α)).real {(i, j)} * g j) =
          (∑ i : α, (θ : Measure (α × α)).real {(i, j₀)}) * c := by
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ by simp [g, hj])
          (fun hj ↦ absurd (Finset.mem_univ j₀) hj)]
        simp [g, ← Finset.sum_mul]
      have hfst : (∑ i : α, ∑ j : α, (θ : Measure (α × α)).real {(i, j)} * g i) =
          (∑ k : α, (θ : Measure (α × α)).real {(j₀, k)}) * c := by
        rw [Finset.sum_eq_single j₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [g, hi])
          (fun hi ↦ absurd (Finset.mem_univ j₀) hi)]
        simp [g, ← Finset.sum_mul]
      rw [hsnd, hfst, ← sub_mul, mul_comm]
      exact div_mul_cancel₀ M hΔ
    change _ ≤ pairDot f - tiltedLogPerronRoot P f
    rw [hdot, hlog0, sub_zero]

/-- **Unique zero characterization for `markovSanovRateMatrix`**: for an irreducible stochastic
matrix `P`, `markovSanovRateMatrix P hP θ = 0` if and only if `θ = stationaryPairMeasure P hP hIrr`.
-/
theorem markovSanovRateMatrix_eq_zero_iff (P : Matrix α α ℝ) (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (θ : ProbabilityMeasure (α × α)) :
    markovSanovRateMatrix P hP θ = 0 ↔ θ = stationaryPairMeasure P hP hIrr := by
  let π := (hIrr.isUnichain hP).stationary
  have hπ : IsProbDist π := (hIrr.isUnichain hP).isProbDist_stationary
  have hπ_stat : IsStationaryMeasure P π := (hIrr.isUnichain hP).isStationaryMeasure_stationary
  constructor
  · intro h0
    have hinv : IsShiftInvariantPair θ := by
      by_contra hnot
      rw [markovSanovRateMatrix_def, markovSanovRate_of_not_isShiftInvariantPair _ hnot] at h0
      exact ENNReal.top_ne_zero h0
    obtain ⟨μ, p, hμ, hp, hstat, hmul⟩ := exists_stationary_of_isShiftInvariantPair P hP hinv
    rw [markovSanovRateMatrix_eq_markovKLDiv P hP hinv hμ hp hmul,
      markovKLDiv_eq_zero_iff hμ hp hP] at h0
    have hstat_P : IsStationaryMeasure P μ := by
      rw [isStationaryMeasure_iff]; ext j; simp only [Matrix.vecMul, dotProduct]
      have h1 : ∑ i : α, μ i * P i j = ∑ i : α, μ i * p i j :=
        Finset.sum_congr rfl fun i _ ↦ (h0 i j).symm
      have h2 := congrFun hstat j
      simp only [Matrix.vecMul, dotProduct] at h2
      exact h1.trans h2
    have hμ_eq : μ = π := (hIrr.isUnichain hP).eq_stationary hμ hstat_P
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_iff_singleton.mpr
    rintro ⟨i, j⟩
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (θ : Measure (α × α)).real {(i, j)} =
      (stationaryPairMeasure P hP hIrr : Measure (α × α)).real {(i, j)}
    rw [hmul i j, h0 i j, hμ_eq, ProbabilityMeasure.measureReal_eq_coe_coeFn,
      stationaryPairMeasure_real_singleton]
  · rintro rfl
    have hinv : IsShiftInvariantPair (stationaryPairMeasure P hP hIrr) := fun j ↦ by
      simp_rw [ProbabilityMeasure.measureReal_eq_coe_coeFn, stationaryPairMeasure_real_singleton]
      have hj := congrFun hπ_stat j
      simp only [Matrix.vecMul, dotProduct] at hj
      rw [hj, ← Finset.mul_sum, hP.row_sum j, mul_one]
    rw [markovSanovRateMatrix_eq_markovKLDiv P hP hinv hπ hP (fun i j ↦ by simp [π])]
    exact markovKLDiv_self π P

end VariationalDuality

/-! ### 3. Pair-chain ergodic theorem and full Markovian Sanov LDP -/

section PairErgodicAndLDP

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
  [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]

private noncomputable def pairChainMatrix (P : Matrix α α ℝ) : Matrix (α × α) (α × α) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.1 then P q.1 q.2 else 0

omit [Nonempty α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [BorelSpace α] in
private lemma isStochasticMatrix_pairChainMatrix {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (pairChainMatrix P) := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · by_cases h : p.2 = q.1 <;> simp [pairChainMatrix, h, hP.nonneg]
  · simp only [pairChainMatrix, Matrix.of_apply, Fintype.sum_prod_type]
    have houter : ∀ a : α, (∑ b : α, if p.2 = a then P a b else 0) =
        if p.2 = a then 1 else 0 := fun a ↦ by
      by_cases ha : p.2 = a
      · simp [ha, hP.row_sum a]
      · simp [ha]
    simp_rw [houter]
    simp

omit [Nonempty α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α] in
private lemma pairChainMatrix_pow_succ_apply (P : Matrix α α ℝ) (m : ℕ) (a b c d : α) :
    (pairChainMatrix P ^ (m + 1)) (a, b) (c, d) = (P ^ m) b c * P c d := by
  induction m generalizing a b c d with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Matrix.one_apply, pairChainMatrix, Matrix.of_apply]
    by_cases hbc : b = c <;> simp [hbc]
  | succ m ih =>
    rw [pow_succ (pairChainMatrix P) (m + 1), Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [ih, pairChainMatrix, Matrix.of_apply]
    have hinner : ∀ u : α,
        (∑ v : α, (P ^ m) b u * P u v * (if v = c then P c d else 0)) =
          ((P ^ m) b u * P u c) * P c d := fun u ↦ by
      rw [Finset.sum_eq_single c (fun v _ hv ↦ by simp [hv])
        (fun hc ↦ absurd (Finset.mem_univ c) hc)]
      simp only [↓reduceIte]
    simp_rw [hinner, ← Finset.sum_mul, ← Matrix.mul_apply, ← pow_succ]

omit [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α] in
private lemma isUnichain_pairChainMatrix {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) : (pairChainMatrix P).IsUnichain := by
  have hK := isStochasticMatrix_pairChainMatrix hP
  refine (isUnichain_iff_exists_forall_pow_pos hK).mpr ?_
  obtain ⟨c₀⟩ := ‹Nonempty α›
  have hsum_pos : 0 < ∑ d : α, P c₀ d := by
    rw [hP.row_sum c₀]
    exact zero_lt_one
  obtain ⟨d₀, _, hd₀⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun d _ ↦ hP.nonneg c₀ d).mp hsum_pos
  refine ⟨(c₀, d₀), fun ⟨a, b⟩ ↦ ?_⟩
  obtain ⟨m, _, hm⟩ := hIrr.hasAccess b c₀
  refine ⟨m + 1, ?_⟩
  rw [pairChainMatrix_pow_succ_apply]
  exact mul_pos hm hd₀

omit [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α] in
private lemma stationary_pairChainMatrix {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (p : α × α) :
    (isUnichain_pairChainMatrix hP hIrr).stationary p =
      (hIrr.isUnichain hP).stationary p.1 * P p.1 p.2 := by
  let π := (hIrr.isUnichain hP).stationary
  let μp : α × α → ℝ := fun q ↦ π q.1 * P q.1 q.2
  have hμp_prob : IsProbDist μp := by
    refine ⟨fun q ↦ mul_nonneg ((hIrr.isUnichain hP).isProbDist_stationary.nonneg q.1)
      (hP.nonneg q.1 q.2), ?_⟩
    simp only [μp, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hP.row_sum, mul_one]
    exact (hIrr.isUnichain hP).isProbDist_stationary.sum_eq_one
  have hμp_stat : IsStationaryMeasure (pairChainMatrix P) μp := by
    rw [isStationaryMeasure_iff]
    ext ⟨c, d⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, μp, pairChainMatrix,
      Matrix.of_apply]
    have hinner : ∀ a : α,
        (∑ b : α, π a * P a b * (if b = c then P c d else 0)) = (π a * P a c) * P c d :=
      fun a ↦ by
        rw [Finset.sum_eq_single c (fun b _ hb ↦ by simp [hb])
          (fun hc ↦ absurd (Finset.mem_univ c) hc)]
        simp only [↓reduceIte, mul_assoc]
    simp_rw [hinner, ← Finset.sum_mul]
    have hstat := congrFun (hIrr.isUnichain hP).isStationaryMeasure_stationary c
    simp only [Matrix.vecMul, dotProduct] at hstat
    rw [hstat]
  exact congrFun ((isUnichain_pairChainMatrix hP hIrr).eq_stationary hμp_prob hμp_stat).symm p

omit [Nonempty α] in
private lemma hasLaw_pairShift_markovChainLaw {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    {ν : α → ℝ} (hν : IsProbDist ν) :
    let νpair : α × α → ℝ := fun p ↦ ν p.1 * P p.1 p.2
    have hνpair : IsProbDist νpair :=
      ⟨fun p ↦ mul_nonneg (hν.nonneg p.1) (hP.nonneg p.1 p.2), by
        simp_rw [νpair, Fintype.sum_prod_type, ← Finset.mul_sum, hP.row_sum, mul_one,
          hν.sum_eq_one]⟩
    HasLaw (fun (ω : ℕ → α) (n : ℕ) ↦ (ω n, ω (n + 1)))
      (markovChainLaw hνpair.toPMF.toMeasure
        (markovKernelOfMatrix (pairChainMatrix P) (isStochasticMatrix_pairChainMatrix hP)))
      (markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)) := by
  intro νpair hνpair
  let X : ℕ → (ℕ → α) → α × α := fun n ω ↦ (ω n, ω (n + 1))
  have hmeas : ∀ n : ℕ,
      AEMeasurable (X n) (markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)) :=
    fun n ↦ ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))).aemeasurable
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (ν := hνpair.toPMF.toMeasure)
    (κ := markovKernelOfMatrix (pairChainMatrix P) (isStochasticMatrix_pairChainMatrix hP))
    hmeas]
  intro n w
  rw [prefixLaw_singleton_eq_measure (hX := fun i ↦ hmeas i.val)]
  by_cases hcoh : ∀ i : Fin n, (w i.castSucc).2 = (w i.succ).1
  · let y : Fin (n + 2) → α := Fin.cons (w 0).1 (fun i : Fin (n + 1) ↦ (w i).2)
    have hset : {ω : ℕ → α | ∀ i : Fin (n + 1), X i ω = w i} =
        {ω : ℕ → α | ∀ j : Fin (n + 2), ω j.val = y j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X]
      constructor
      · intro h j
        induction j using Fin.cases with
        | zero => exact congrArg Prod.fst (h 0)
        | succ k => exact congrArg Prod.snd (h k)
      · intro h i
        induction i using Fin.cases with
        | zero =>
          ext
          · exact h 0
          · exact h ⟨1, by omega⟩
        | succ k =>
          ext
          · exact (h k.castSucc.succ).trans (hcoh k)
          · exact h k.succ.succ
    rw [hset]
    have hpref := Measure.markovChainLaw_prefixLaw_singleton hν.toPMF.toMeasure
      (markovKernelOfMatrix P hP) (n + 1) y
    have hcoord : ∀ i : Fin (n + 2), AEMeasurable (fun x : ℕ → α ↦ x i.val)
        (markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)) :=
      fun i ↦ (measurable_pi_apply i.val).aemeasurable
    rw [prefixLaw_singleton_eq_measure (hX := hcoord)] at hpref
    rw [hpref, Fin.prod_univ_succ]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, markovKernelOfMatrix_apply_singleton]
    have hy0 : y 0 = (w 0).1 := rfl
    have hy1 : y (0 : Fin (n + 1)).succ = (w 0).2 := rfl
    have hyk : ∀ k : Fin n, y k.succ.castSucc = (w k.succ).1 ∧ y k.succ.succ = (w k.succ).2 :=
      fun k ↦ ⟨(by simpa [y] using hcoh k), rfl⟩
    have hfirst : ENNReal.ofReal (ν (y 0)) * ENNReal.ofReal (P (y (0 : Fin (n + 1)).castSucc)
        (y (0 : Fin (n + 1)).succ)) = ENNReal.ofReal (νpair (w 0)) := by
      have hy0' : y (0 : Fin (n + 1)).castSucc = (w 0).1 := rfl
      rw [hy0, hy0', hy1, ← ENNReal.ofReal_mul (hν.nonneg (w 0).1)]
    have hrest : (∏ k : Fin n,
        ENNReal.ofReal (P (y k.succ.castSucc) (y k.succ.succ))) =
        ∏ k : Fin n, ENNReal.ofReal (pairChainMatrix P (w k.castSucc) (w k.succ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [(hyk k).1, (hyk k).2]
      simp [pairChainMatrix, hcoh k]
    rw [← mul_assoc, hfirst, hrest]
  · push Not at hcoh
    obtain ⟨k₀, hk₀⟩ := hcoh
    have hempty : {ω : ℕ → α | ∀ i : Fin (n + 1), X i ω = w i} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, X]
      intro h
      exact hk₀ ((congrArg Prod.snd (h k₀.castSucc)).symm.trans (congrArg Prod.fst (h k₀.succ)))
    rw [hempty, measure_empty]
    symm
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_)
    simp [markovKernelOfMatrix_apply_singleton, pairChainMatrix, hk₀]

/-- **Almost-sure convergence of empirical pair measures for irreducible finite Markov chains.**
Started from any initial probability distribution `ν`, `empiricalPairMeasure ω n` converges
almost surely to `stationaryPairMeasure P hP hIrr` as `n → ∞`. -/
theorem ae_tendsto_empiricalPairMeasure_markovChainLaw
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {ν : α → ℝ} (hν : IsProbDist ν) :
    ∀ᵐ ω ∂markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP),
      Tendsto (fun n : ℕ ↦ empiricalPairMeasure ω n) atTop
        (𝓝 (stationaryPairMeasure P hP hIrr)) := by
  let K := pairChainMatrix P
  have hK : IsStochasticMatrix K := isStochasticMatrix_pairChainMatrix hP
  have hK_uni : K.IsUnichain := isUnichain_pairChainMatrix hP hIrr
  let κK := markovKernelOfMatrix K hK
  have hκK : κK.IsUnichain :=
    (isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hK).mp hK_uni
  let νpair : α × α → ℝ := fun p ↦ ν p.1 * P p.1 p.2
  have hνpair : IsProbDist νpair :=
    ⟨fun p ↦ mul_nonneg (hν.nonneg p.1) (hP.nonneg p.1 p.2), by
      simp_rw [νpair, Fintype.sum_prod_type, ← Finset.mul_sum, hP.row_sum, mul_one,
        hν.sum_eq_one]⟩
  have hlaw := hasLaw_pairShift_markovChainLaw hP hν
  have hae_coord : ∀ ij : α × α,
      ∀ᵐ ω ∂markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP),
        Tendsto (fun n : ℕ ↦
          (visitCount (fun k ↦ (ω (k + 1), ω (k + 2))) ij n : ℝ) / n)
          atTop (𝓝 ((stationaryPairMeasure P hP hIrr : Measure (α × α)).real {ij})) := by
    intro ⟨i, j⟩
    have hae_K := hκK.ae_tendsto_visitCount_div_markovChainLaw hνpair.toPMF.toMeasure (i, j)
    have hstat_eq : hκK.stationary.real {(i, j)} =
        (stationaryPairMeasure P hP hIrr : Measure (α × α)).real {(i, j)} := by
      have h1 := hK_uni.stationary_eq_toKernel_stationary (i, j)
      have h2 := stationary_pairChainMatrix hP hIrr (i, j)
      have h3 : (stationaryPairMeasure P hP hIrr : Measure (α × α)).real {(i, j)} =
          (hIrr.isUnichain hP).stationary i * P i j := by simp
      exact h1.symm.trans (h2.trans h3.symm)
    have hae_K' : ∀ᵐ ω : ℕ → α × α ∂markovChainLaw hνpair.toPMF.toMeasure κK,
        Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) (i, j) n : ℝ) / n) atTop
          (𝓝 ((stationaryPairMeasure P hP hIrr : Measure (α × α)).real {(i, j)})) :=
      hstat_eq ▸ hae_K
    have hmeas_vc : ∀ n : ℕ, Measurable (fun η : ℕ → α × α ↦
        visitCount (fun k ↦ η (k + 1)) (i, j) n) := fun n ↦
      measurable_visitCount_comp (β := ℕ → α × α) (P := fun η k ↦ η (k + 1))
        (i, j) n (measurableSet_singleton (i, j)) fun k _ ↦ measurable_pi_apply (k + 1)
    have hmeas_pred : MeasurableSet {η : ℕ → α × α |
        Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ η (k + 1)) (i, j) n : ℝ) / n)
          atTop (𝓝 ((stationaryPairMeasure P hP hIrr : Measure (α × α)).real {(i, j)}))} :=
      measurableSet_tendsto _ fun n ↦
        ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (hmeas_vc n)).div_const _
    have hmap : ∀ᵐ η ∂((markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun (ω : ℕ → α) (n : ℕ) ↦ (ω n, ω (n + 1)))),
        Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ η (k + 1)) (i, j) n : ℝ) / n)
          atTop (𝓝 ((stationaryPairMeasure P hP hIrr : Measure (α × α)).real {(i, j)})) :=
      hlaw.map_eq ▸ hae_K'
    exact (ae_map_iff hlaw.aemeasurable hmeas_pred).mp hmap
  rw [← ae_all_iff] at hae_coord
  filter_upwards [hae_coord] with ω hω
  refine tendsto_probabilityMeasure_of_forall_singleton fun ⟨i, j⟩ ↦ ?_
  have hsplit : ∀ n : ℕ,
      (empiricalPairMeasure ω n : Measure (α × α)).real {(i, j)} =
        ((n + 1 : ℕ) : ℝ)⁻¹ * (if ω 0 = i ∧ ω 1 = j then (1 : ℝ) else 0) +
          ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            ((visitCount (fun k ↦ (ω (k + 1), ω (k + 2))) (i, j) n : ℝ) / n) := by
    intro n
    rw [ProbabilityMeasure.measureReal_eq_coe_coeFn, empiricalPairMeasure_real_singleton]
    have hfin : (∑ k : Fin (n + 1), if ω k.val = i ∧ ω (k.val + 1) = j then (1 : ℝ) else 0) =
        (if ω 0 = i ∧ ω 1 = j then (1 : ℝ) else 0) +
          ∑ k : Fin n, if ω (k.val + 1) = i ∧ ω (k.val + 2) = j then (1 : ℝ) else 0 := by
      rw [Fin.sum_univ_succ]; simp
    have hvc : (∑ k : Fin n, if ω (k.val + 1) = i ∧ ω (k.val + 2) = j then (1 : ℝ) else 0) =
        (visitCount (fun k ↦ (ω (k + 1), ω (k + 2))) (i, j) n : ℝ) := by
      rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter, Nat.cast_sum,
        Finset.sum_range]; simp
    rw [hfin, hvc, mul_add]
    congr 1
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      field_simp [hn_pos.ne']
  simp_rw [hsplit]
  have h1 : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * (if ω 0 = i ∧ ω 1 = j then (1 : ℝ) else 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const
      (if ω 0 = i ∧ ω 1 = j then (1 : ℝ) else 0)
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ 1 - ((n + 1 : ℕ) : ℝ)⁻¹ := by
      ext n
      have hp : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hp]; push_cast; ring
    rw [heq]
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    simpa using hsub
  simpa using h1.add (h2.mul (hω (i, j)))

omit [Nonempty α] [DecidableEq α] in
private lemma empiricalPairMeasure_dot_eq {ω : ℕ → α} {n : ℕ} (f : α × α → ℝ) :
    ((n + 1 : ℕ) : ℝ) *
      (∑ i : α, ∑ j : α, (empiricalPairMeasure ω n : Measure (α × α)).real {(i, j)} * f (i, j)) =
      ∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1)) := by
  classical
  simp_rw [ProbabilityMeasure.measureReal_eq_coe_coeFn,
    @empiricalPairMeasure_real_singleton α _ _ (Classical.decEq α)]
  have hn_pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ((n + 1 : ℕ) : ℝ) *
        (∑ i : α, ∑ j : α,
          (((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ k : Fin (n + 1), if ω k.val = i ∧ ω (k.val + 1) = j then (1 : ℝ) else 0) * f (i, j))
      = ∑ i : α, ∑ j : α,
          ∑ k : Fin (n + 1), if ω k.val = i ∧ ω (k.val + 1) = j then f (i, j) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_pos, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp [zero_mul, one_mul]
    _ = ∑ i : α, ∑ k : Fin (n + 1),
          ∑ j : α, if ω k.val = i ∧ ω (k.val + 1) = j then f (i, j) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin (n + 1), ∑ i : α,
          ∑ j : α, if ω k.val = i ∧ ω (k.val + 1) = j then f (i, j) else 0 := Finset.sum_comm
    _ = ∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single (ω k.val)
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h.1.symm hi)
            (fun hi ↦ absurd (Finset.mem_univ (ω k.val)) hi),
            Finset.sum_eq_single (ω (k.val + 1))
            (fun j _ hj ↦ ite_eq_right fun h ↦ absurd h.2.symm hj)
            (fun hj ↦ absurd (Finset.mem_univ (ω (k.val + 1))) hj)]
          simp

private lemma ereal_add_coe_le_iff {L : EReal} {a b : ℝ} :
    L + (a : EReal) ≤ (b : EReal) ↔ L ≤ ((b - a : ℝ) : EReal) := by
  induction L using EReal.rec with
  | bot => simp
  | top => simp only [EReal.top_add_coe, top_le_iff, EReal.coe_ne_top]
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact le_sub_iff_add_le.symm

private lemma limsup_open_upper_bound {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {ν : α → ℝ} (hν : IsProbDist ν)
    {U : Set (ProbabilityMeasure (α × α))} (hU : IsOpen U)
    {f : α × α → ℝ} {c : ℝ}
    (hc : ∀ θ ∈ U, c ≤ (∑ i : α, ∑ j : α, (θ : Measure (α × α)).real {(i, j)} * f (i, j)) -
      tiltedLogPerronRoot P f) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (((markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun ω ↦ empiricalPairMeasure ω n)) U)) atTop ≤ ((-c : ℝ) : EReal) := by
  let μchain := markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)
  let Λ := tiltedLogPerronRoot P f
  have hmarkov : ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * (c + Λ))) *
        ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) U) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val +
            1)))) ∂μchain := by
    intro n
    rw [Measure.map_apply (measurable_empiricalPairMeasure n) hU.measurableSet]
    set E := (fun ω : ℕ → α ↦ empiricalPairMeasure ω n) ⁻¹' U
    have hE_meas : MeasurableSet E := hU.measurableSet.preimage (measurable_empiricalPairMeasure n)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * (c + Λ))) * μchain E
        = ∫⁻ _ω in E, ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * (c + Λ))) ∂μchain := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in E,
            ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1)))) ∂μchain := by
            refine setLIntegral_mono' hE_meas fun ω hω ↦
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hθ := hc (empiricalPairMeasure ω n) hω
            have hdot : c + Λ ≤
                ∑ i : α, ∑ j : α,
                  (empiricalPairMeasure ω n : Measure (α × α)).real {(i, j)} * f (i, j) := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left hdot hn_pos.le
            have hdot_eq := empiricalPairMeasure_dot_eq (ω := ω) (n := n) f
            exact hmul.trans_eq hdot_eq
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1)))) ∂μchain :=
            setLIntegral_le_lintegral _ _
  have hstep : ∀ n : ℕ,
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) U) + ((c + Λ : ℝ) : EReal) ≤
        ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val +
              1))))
            ∂μchain) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have he_nn : (0 : EReal) ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)
    have hlog_le := mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmarkov n)) he_nn
    rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top he_nn (EReal.coe_ne_top _)]
      at hlog_le
    have hlog_exp : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * (c + Λ)))) =
        ((c + Λ : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
      congr 1; field_simp [hn_pos.ne']
    rw [hlog_exp, add_comm] at hlog_le
    exact hlog_le
  set L := limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) U)) atTop
  have hadd_le : L + ((c + Λ : ℝ) : EReal) ≤ ((Λ : ℝ) : EReal) := calc
    L + ((c + Λ : ℝ) : EReal)
        = L + liminf (fun _ : ℕ ↦ ((c + Λ : ℝ) : EReal)) atTop := by simp
    _ ≤ limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) U) +
          ((c + Λ : ℝ) : EReal)) atTop := EReal.le_limsup_add
    _ ≤ limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (∫⁻ ω, ENNReal.ofReal
            (Real.exp (∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1)))) ∂μchain)) atTop :=
          limsup_le_limsup (Eventually.of_forall hstep)
    _ = ((Λ : ℝ) : EReal) := (tendsto_mul_log_integral_exp_pairSum hP hIrr hν f).limsup_eq
  simpa [sub_add_cancel_right] using ereal_add_coe_le_iff.mp hadd_le

private lemma hasLDP_upper_bound {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {ν : α → ℝ} (hν : IsProbDist ν)
    (F : Set (ProbabilityMeasure (α × α))) (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (((markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun ω ↦ empiricalPairMeasure ω n)) F)) atTop ≤
      -((⨅ θ ∈ F, markovSanovRateMatrix P hP θ : ℝ≥0∞) : EReal) := by
  classical
  let μchain := markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · have hle0 : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) F)) atTop ≤ 0 := by
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      have hlog : ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) F) ≤ 0 := by
        simpa using ENNReal.log_monotone (prob_le_one :
          (μchain.map (fun ω ↦ empiricalPairMeasure ω n)) F ≤ 1)
      exact mul_nonpos_of_nonneg_of_nonpos
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))) hlog
    exact hle0.trans (EReal.coe_nonneg.mpr hz0)
  · set c : ℝ := -z
    have hc_pos : 0 < c := neg_pos.mpr hzn
    have hc_lt : ENNReal.ofReal c < ⨅ θ ∈ F, markovSanovRateMatrix P hP θ := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le]
      have hneg_lt :
          ((-c : ℝ) : EReal) > -((⨅ θ ∈ F, markovSanovRateMatrix P hP θ : ℝ≥0∞) : EReal) := by
        simpa [c] using hz
      rw [EReal.coe_neg] at hneg_lt
      exact EReal.neg_lt_neg_iff.mp hneg_lt
    have hex_f : ∀ θ : F, ∃ f : α × α → ℝ,
        c < (∑ i : α, ∑ j : α, (θ.val : Measure (α × α)).real {(i, j)} * f (i, j)) -
          tiltedLogPerronRoot P f := fun θ ↦ by
      have hlt : ENNReal.ofReal c < markovSanovRateMatrix P hP θ.val :=
        lt_of_lt_of_le hc_lt (biInf_le _ θ.property)
      rw [markovSanovRateMatrix_eq_iSup P hP hIrr θ.val, lt_iSup_iff] at hlt
      obtain ⟨f, hf⟩ := hlt
      refine ⟨f, ?_⟩
      by_contra hle; push Not at hle
      exact absurd (lt_of_lt_of_le hf (ENNReal.ofReal_le_ofReal hle)) (lt_irrefl _)
    let U : F → Set (ProbabilityMeasure (α × α)) := fun θ ↦
      {τ | c < (∑ i : α, ∑ j : α,
          (τ : Measure (α × α)).real {(i, j)} * (hex_f θ).choose (i, j)) -
        tiltedLogPerronRoot P (hex_f θ).choose}
    have hU_open : ∀ θ : F, IsOpen (U θ) := fun θ ↦
      isOpen_lt continuous_const
        ((continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            (continuous_measureReal_singleton (i, j)).mul continuous_const).sub continuous_const)
    have hcover : F ⊆ ⋃ θ : F, U θ := fun θ hθ ↦
      Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, (hex_f ⟨θ, hθ⟩).choose_spec⟩
    obtain ⟨s, hFs⟩ := hF.isCompact.elim_finite_subcover U hU_open hcover
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have hF_empty : F = ∅ := by simpa using hFs
      rw [hF_empty]
      have hbot : (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) ∅)) =
          fun _ ↦ (⊥ : EReal) := funext fun n ↦ by
        simp only [measure_empty, ENNReal.log_zero]
        exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (by positivity)))
      rw [hbot, limsup_const_bot]; exact bot_le
    · have hmeas_le : ∀ n : ℕ, (μchain.map (fun ω ↦ empiricalPairMeasure ω n)) F ≤
          ∑ θ ∈ s, (μchain.map (fun ω ↦ empiricalPairMeasure ω n)) (U θ) := fun n ↦
        (measure_mono hFs).trans (measure_biUnion_finset_le s U)
      let ε : ℕ → ℝ≥0 := fun n ↦
        ⟨((n + 1 : ℕ) : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg (n + 1))⟩
      have hε_lim : Tendsto ε atTop (𝓝 0) := NNReal.tendsto_coe.mp <| by
        change Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ))
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hsup_eq := limsup_mul_log_finset_sum_of_nonempty hε_lim hs_ne
        (fun θ n ↦ (μchain.map (fun ω ↦ empiricalPairMeasure ω n)) (U θ))
      have hle_sup : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) F)) atTop ≤
          s.sup (fun θ ↦ limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) (U θ))) atTop) := by
        change limsup (fun n : ℕ ↦ ((ε n : ℝ) : EReal) *
            ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) F)) atTop ≤
          s.sup (fun θ ↦ limsup (fun n : ℕ ↦ ((ε n : ℝ) : EReal) *
            ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) (U θ))) atTop)
        rw [← hsup_eq]
        exact limsup_le_limsup (Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_le n))
            (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))))
      refine hle_sup.trans (Finset.sup_le fun θ _ ↦ ?_)
      simpa [c] using limsup_open_upper_bound hP hIrr hν (hU_open θ)
        (fun τ (hτ : c < _) ↦ le_of_lt hτ)

omit [Nonempty α] in
private lemma hasLDP_lower_bound {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {ν : α → ℝ} (hν : IsProbDist ν)
    (G : Set (ProbabilityMeasure (α × α))) (hG : IsOpen G) :
    -((⨅ θ ∈ G, markovSanovRateMatrix P hP θ : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (((markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
          (fun ω ↦ empiricalPairMeasure ω n)) G)) atTop := by
  classical
  have : Nonempty α := by by_contra h; rw [not_nonempty_iff] at h; simpa using hν.sum_eq_one
  let μchain := markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]
  intro θ hθ
  by_cases htop : markovSanovRateMatrix P hP θ = ∞
  · simp [htop]
  have hinv : IsShiftInvariantPair θ := by
    by_contra hnot
    rw [markovSanovRateMatrix_def, markovSanovRate_of_not_isShiftInvariantPair _ hnot] at htop
    exact htop rfl
  obtain ⟨μ₀, p₀, hμ₀, hp₀, hstat₀, hmul₀⟩ := exists_stationary_of_isShiftInvariantPair P hP hinv
  have hsupp₀ : ∀ i j, P i j = 0 → μ₀ i * p₀ i j = 0 := fun i j hP0 ↦ by
    by_contra hnz
    have hpos : 0 < μ₀ i * p₀ i j :=
      lt_of_le_of_ne (mul_nonneg (hμ₀.nonneg i) (hp₀.nonneg i j)) (Ne.symm hnz)
    have hinf := markovKLDiv_eq_top_of_pos_of_nonpos hP0.le (hμ₀.nonneg i) hpos
    rw [markovSanovRateMatrix_eq_markovKLDiv P hP hinv hμ₀ hp₀ hmul₀] at htop
    exact htop hinf
  let π := (hIrr.isUnichain hP).stationary
  have hπ : IsProbDist π := (hIrr.isUnichain hP).isProbDist_stationary
  have hπ_stat : IsStationaryMeasure P π := (hIrr.isUnichain hP).isStationaryMeasure_stationary
  have hπ_pos : ∀ i : α, 0 < π i := fun i ↦ by
    rw [(hIrr.isUnichain hP).stationary_pos_iff_mem_uniqueClosedClass i,
      hIrr.uniqueClosedClass_eq_univ]
    trivial
  let μ_t : ℝ → α → ℝ := fun t i ↦ (1 - t) * μ₀ i + t * π i
  have hμt_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : α, 0 < μ_t t i := fun t ht i ↦ by
    have h1 : 0 ≤ (1 - t) * μ₀ i := mul_nonneg (sub_nonneg.mpr ht.2.le) (hμ₀.nonneg i)
    have h2 : 0 < t * π i := mul_pos ht.1 (hπ_pos i)
    linarith
  let P_t : ℝ → Matrix α α ℝ := fun t i j ↦
    ((1 - t) * (μ₀ i * p₀ i j) + t * (π i * P i j)) / μ_t t i
  have hPt_stoch : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsStochasticMatrix (P_t t) := fun t ht ↦ by
    refine ⟨fun i j ↦ div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le)
      (mul_nonneg (hμ₀.nonneg i) (hp₀.nonneg i j)))
      (mul_nonneg ht.1.le (mul_nonneg (hπ.nonneg i) (hP.nonneg i j))))
      (hμt_pos t ht i).le, fun i ↦ ?_⟩
    simp_rw [P_t, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp₀.row_sum i, hP.row_sum i, mul_one]
    exact div_self (hμt_pos t ht i).ne'
  have hμt_prob : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsProbDist (μ_t t) := fun t ht ↦
    ⟨fun i ↦ (hμt_pos t ht i).le, by
      simp_rw [μ_t, Finset.sum_add_distrib, ← Finset.mul_sum, hμ₀.sum_eq_one, hπ.sum_eq_one]; ring⟩
  let θ_t : ℝ → ProbabilityMeasure (α × α) := fun t ↦
    if ht : t ∈ Set.Ioo (0 : ℝ) 1 then
      ⟨markovPairMeasure (μ_t t) (P_t t),
        isProbabilityMeasure_markovPairMeasure (hμt_prob t ht) (hPt_stoch t ht)⟩
    else θ
  have hθt_real : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j : α,
      (θ_t t : Measure (α × α)).real {(i, j)} =
        (1 - t) * (μ₀ i * p₀ i j) + t * (π i * P i j) := fun t ht i j ↦ by
    simp only [θ_t, ht, ↓reduceDIte, Measure.real]
    change ((markovPairMeasure (μ_t t) (P_t t) : Measure (α × α)) {(i, j)}).toReal = _
    rw [markovPairMeasure_singleton, ENNReal.toReal_ofReal
      (mul_nonneg (hμt_pos t ht i).le ((hPt_stoch t ht).nonneg i j))]
    exact mul_div_cancel₀ _ (hμt_pos t ht i).ne'
  have hθt_tendsto : Tendsto θ_t (𝓝[>] (0 : ℝ)) (𝓝 θ) := by
    refine tendsto_probabilityMeasure_of_forall_singleton fun ⟨i, j⟩ ↦ ?_
    have hev : (fun t : ℝ ↦ (θ_t t : Measure (α × α)).real {(i, j)}) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ (1 - t) * (μ₀ i * p₀ i j) + t * (π i * P i j) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hθt_real t ht i j
    refine Tendsto.congr' hev.symm ?_
    have hcont : Continuous fun t : ℝ ↦ (1 - t) * (μ₀ i * p₀ i j) + t * (π i * P i j) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    simpa [hmul₀ i j] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), θ_t t ∈ G := hθt_tendsto (hG.mem_nhds hθ)
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, htG, ht_ioo⟩ := (hev1.and hev2).exists
  have hθt_inv : IsShiftInvariantPair (θ_t t) := fun j ↦ by
    simp_rw [hθt_real t ht_ioo, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := congrFun hstat₀ j; have h2 := congrFun hπ_stat j
    simp only [Matrix.vecMul, dotProduct] at h1 h2
    rw [h1, h2, hp₀.row_sum j, hP.row_sum j, mul_one, mul_one]
  have hPt_stat : IsStationaryMeasure (P_t t) (μ_t t) := by
    rw [isStationaryMeasure_iff]; ext j
    simp only [Matrix.vecMul, dotProduct]
    have hmul_t : ∀ i : α, μ_t t i * P_t t i j =
        (1 - t) * (μ₀ i * p₀ i j) + t * (π i * P i j) := fun i ↦
      mul_div_cancel₀ _ (hμt_pos t ht_ioo i).ne'
    simp_rw [hmul_t, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := congrFun hstat₀ j; have h2 := congrFun hπ_stat j
    simp only [Matrix.vecMul, dotProduct] at h1 h2
    rw [h1, h2]
  have hPt_pos_iff : ∀ i j : α, 0 < P_t t i j ↔ 0 < P i j := fun i j ↦ by
    constructor
    · intro hpos
      by_contra hle
      have hP0 : P i j = 0 := le_antisymm (not_lt.mp hle) (hP.nonneg i j)
      have h0 : P_t t i j = 0 := by simp [P_t, hP0, hsupp₀ i j hP0]
      linarith
    · intro hpos
      refine div_pos ?_ (hμt_pos t ht_ioo i)
      have h1 : 0 ≤ (1 - t) * (μ₀ i * p₀ i j) :=
        mul_nonneg (sub_nonneg.mpr ht_ioo.2.le) (mul_nonneg (hμ₀.nonneg i) (hp₀.nonneg i j))
      have h2 : 0 < t * (π i * P i j) := mul_pos ht_ioo.1 (mul_pos (hπ_pos i) hpos)
      linarith
  have hPt_pow_pos : ∀ k : ℕ, ∀ i j : α, 0 < (P_t t ^ k) i j ↔ 0 < (P ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_pos_iff_of_nonneg (fun m _ ↦
          mul_nonneg (pow_apply_nonneg (hPt_stoch t ht_ioo).nonneg k i m)
            ((hPt_stoch t ht_ioo).nonneg m j)),
        Finset.sum_pos_iff_of_nonneg (fun m _ ↦
          mul_nonneg (pow_apply_nonneg hP.nonneg k i m) (hP.nonneg m j))]
      refine exists_congr fun m ↦ and_congr Iff.rfl ?_
      have ha1 := pow_apply_nonneg (hPt_stoch t ht_ioo).nonneg k i m
      have hb1 := (hPt_stoch t ht_ioo).nonneg m j
      have ha2 := pow_apply_nonneg hP.nonneg k i m; have hb2 := hP.nonneg m j
      exact ⟨fun hmul ↦ mul_pos
          ((ih i m).mp (lt_of_le_of_ne ha1 (fun h0 ↦ by simp [← h0] at hmul)))
          ((hPt_pos_iff m j).mp (lt_of_le_of_ne hb1 (fun h0 ↦ by simp [← h0] at hmul))),
        fun hmul ↦ mul_pos
          ((ih i m).mpr (lt_of_le_of_ne ha2 (fun h0 ↦ by simp [← h0] at hmul)))
          ((hPt_pos_iff m j).mpr (lt_of_le_of_ne hb2 (fun h0 ↦ by simp [← h0] at hmul)))⟩
  have hPt_irr : (P_t t).IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos (hPt_stoch t ht_ioo).nonneg).mpr fun i j ↦
      let ⟨k, hk, hPk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg).mp hIrr i j
      ⟨k, hk, (hPt_pow_pos k i j).mpr hPk⟩
  have hθt_mul : ∀ i j : α,
      (θ_t t : Measure (α × α)).real {(i, j)} = μ_t t i * P_t t i j := fun i j ↦ by
    rw [hθt_real t ht_ioo i j, mul_div_cancel₀ _ (hμt_pos t ht_ioo i).ne']
  have hsupp_t : ∀ i j : α, P i j = 0 → μ_t t i * P_t t i j = 0 := fun i j hP0 ↦ by
    rw [mul_div_cancel₀ _ (hμt_pos t ht_ioo i).ne', hP0, hsupp₀ i j hP0]; ring
  set J_t : ℝ := ∑ i : α, ∑ j : α, μ_t t i * P_t t i j * Real.log (P_t t i j / P i j)
  have hrate_t_eq : markovSanovRateMatrix P hP (θ_t t) = ENNReal.ofReal J_t := by
    rw [markovSanovRateMatrix_eq_markovKLDiv P hP hθt_inv (hμt_prob t ht_ioo)
      (hPt_stoch t ht_ioo) hθt_mul,
      markovKLDiv_eq_ofReal_sum (hμt_prob t ht_ioo) (hPt_stoch t ht_ioo) hP hsupp_t]
  have hrate_t_le : markovSanovRateMatrix P hP (θ_t t) ≤ markovSanovRateMatrix P hP θ := by
    have hconv := convex_markovSanovRate (markovKernelOfMatrix P hP)
      (a := 1 - t) (b := t) (sub_nonneg.mpr ht_ioo.2.le) ht_ioo.1.le (by ring)
      (θ := θ_t t) (θ₁ := θ) (θ₂ := stationaryPairMeasure P hP hIrr) (fun i j ↦ by
        rw [hθt_real t ht_ioo i j, hmul₀ i j, ProbabilityMeasure.measureReal_eq_coe_coeFn,
          stationaryPairMeasure_real_singleton])
    have hstat_zero : markovSanovRate (markovKernelOfMatrix P hP)
        (stationaryPairMeasure P hP hIrr) = 0 :=
      (markovSanovRateMatrix_eq_zero_iff P hP hIrr (stationaryPairMeasure P hP hIrr)).mpr rfl
    rw [hstat_zero, mul_zero, add_zero] at hconv
    exact hconv.trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by linarith [ht_ioo.1])))
  have hJt_le : J_t ≤ (markovSanovRateMatrix P hP θ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal htop).mp (hrate_t_eq ▸ hrate_t_le)
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hz_lt : (z : EReal) < -(markovSanovRateMatrix P hP θ : EReal) := hz
  set ε : ℝ := -(markovSanovRateMatrix P hP θ).toReal - z
  have hε_pos : 0 < ε := by
    have hcoe : (markovSanovRateMatrix P hP θ : EReal) =
        ((markovSanovRateMatrix P hP θ).toReal : EReal) := (EReal.coe_ennreal_toReal htop).symm
    rw [hcoe, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hz_lt; linarith
  let f : α × α → ℝ := fun p ↦ if 0 < P p.1 p.2 then Real.log (P_t t p.1 p.2 / P p.1 p.2) else 0
  let U : Set (ProbabilityMeasure (α × α)) := G ∩ {τ : ProbabilityMeasure (α × α) |
    (∑ i : α, ∑ j : α, (τ : Measure (α × α)).real {(i, j)} * f (i, j)) < J_t + ε / 2}
  have hU_open : IsOpen U := hG.inter (isOpen_lt
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_measureReal_singleton (i, j)).mul continuous_const) continuous_const)
  have hθt_dot : (∑ i : α, ∑ j : α,
      (θ_t t : Measure (α × α)).real {(i, j)} * f (i, j)) = J_t := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hθt_mul i j]
    by_cases hP0 : 0 < P i j
    · simp [f, hP0]
    · have hPeq : P i j = 0 := le_antisymm (not_lt.mp hP0) (hP.nonneg i j)
      simp [f, hP0, hsupp_t i j hPeq]
  have hθt_U : θ_t t ∈ U := ⟨htG, by simp only [Set.mem_ofPred_eq, hθt_dot]; linarith⟩
  let μtilde := markovChainLaw hν.toPMF.toMeasure
    (markovKernelOfMatrix (P_t t) (hPt_stoch t ht_ioo))
  have hmeas_lower : ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * (J_t + ε / 2))) *
        ((μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U) ≤
        ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) G) := by
    intro n
    refine le_trans ?_ (measure_mono (Set.inter_subset_left : U ⊆ G))
    rw [Measure.map_apply (measurable_empiricalPairMeasure n) hU_open.measurableSet,
      Measure.map_apply (measurable_empiricalPairMeasure n) hU_open.measurableSet]
    let proj : (ℕ → α) → (Fin (n + 2) → α) := fun ω j ↦ ω j.val
    have hproj_meas : Measurable proj := by fun_prop
    let S : Finset (Fin (n + 2) → α) :=
      Finset.univ.filter (fun y ↦ seqEmpiricalPairMeasure y ∈ U)
    have hpre_eq : (fun ω : ℕ → α ↦ empiricalPairMeasure ω n) ⁻¹' U =
        proj ⁻¹' (S : Set (Fin (n + 2) → α)) := by
      ext ω; simp [S, proj, empiricalPairMeasure_eq_seqEmpiricalPairMeasure]
    rw [hpre_eq, ← Measure.map_apply hproj_meas S.measurableSet,
      ← Measure.map_apply hproj_meas S.measurableSet]
    have hsum_meas : ∀ (M : Measure (Fin (n + 2) → α)),
        M (S : Set (Fin (n + 2) → α)) = ∑ y ∈ S, M {y} := fun M ↦ by simp
    rw [hsum_meas, hsum_meas, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [markovChainLaw_prefix_singleton_eq_ofReal ν hν P hP (n + 1) y,
      markovChainLaw_prefix_singleton_eq_ofReal ν hν (P_t t) (hPt_stoch t ht_ioo) (n + 1) y]
    have hP_factor : ∀ a b : α, P_t t a b * Real.exp (-f (a, b)) = P a b := fun a b ↦ by
      by_cases hPpos : 0 < P a b
      · have hPtpos : 0 < P_t t a b := (hPt_pos_iff a b).mpr hPpos
        simp only [f, hPpos, ↓reduceIte, Real.exp_neg, Real.exp_log (div_pos hPtpos hPpos)]
        field_simp [hPtpos.ne']
      · have hPeq : P a b = 0 := le_antisymm (not_lt.mp hPpos) (hP.nonneg a b)
        have hPteq : P_t t a b = 0 :=
          le_antisymm (not_lt.mp fun h ↦ hPpos ((hPt_pos_iff a b).mp h))
            ((hPt_stoch t ht_ioo).nonneg a b)
        simp [hPeq, hPteq]
    have hprod_eq : (∏ k : Fin (n + 1), P (y k.castSucc) (y k.succ)) =
        Real.exp (-∑ k : Fin (n + 1), f (y k.castSucc, y k.succ)) *
          (∏ k : Fin (n + 1), P_t t (y k.castSucc) (y k.succ)) := by
      rw [← Finset.prod_congr rfl fun k _ ↦ hP_factor (y k.castSucc) (y k.succ),
        Finset.prod_mul_distrib, mul_comm (∏ k : Fin (n + 1), _),
        ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hprod_eq]
    have hyU : seqEmpiricalPairMeasure y ∈ U := (Finset.mem_filter.mp hy).2
    have hy_dot : (∑ i : α, ∑ j : α,
        (seqEmpiricalPairMeasure y : Measure (α × α)).real {(i, j)} * f (i, j)) < J_t + ε / 2 :=
      hyU.2
    have hsum_f_lt : ∑ k : Fin (n + 1), f (y k.castSucc, y k.succ) <
        ((n + 1 : ℕ) : ℝ) * (J_t + ε / 2) := by
      obtain ⟨ω, hω⟩ : ∃ ω : ℕ → α, ∀ j : Fin (n + 2), ω j.val = y j :=
        ⟨fun m ↦ if hm : m < n + 2 then y ⟨m, hm⟩ else y 0, fun j ↦ by simp⟩
      have hemp : seqEmpiricalPairMeasure y = empiricalPairMeasure ω n := by
        rw [empiricalPairMeasure_eq_seqEmpiricalPairMeasure]; congr 1; ext j; exact (hω j).symm
      have hdot_y := empiricalPairMeasure_dot_eq (ω := ω) (n := n) f
      have hsum_k : ∑ k : Fin (n + 1), f (ω k.val, ω (k.val + 1)) =
          ∑ k : Fin (n + 1), f (y k.castSucc, y k.succ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← hω k.castSucc, ← hω k.succ]; rfl
      rw [← hemp, hsum_k] at hdot_y
      rw [← hdot_y]
      exact mul_lt_mul_of_pos_left hy_dot (by positivity)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_nn : 0 ≤ ν (y 0) * ∏ k : Fin (n + 1), P_t t (y k.castSucc) (y k.succ) :=
      mul_nonneg (hν.nonneg _) (Finset.prod_nonneg fun k _ ↦ (hPt_stoch t ht_ioo).nonneg _ _)
    have hexp_le : Real.exp (-((n + 1 : ℕ) : ℝ) * (J_t + ε / 2)) ≤
        Real.exp (-∑ k : Fin (n + 1), f (y k.castSucc, y k.succ)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((n + 1 : ℕ) : ℝ) * (J_t + ε / 2)) *
          (ν (y 0) * ∏ k : Fin (n + 1), P_t t (y k.castSucc) (y k.succ))
        ≤ Real.exp (-∑ k : Fin (n + 1), f (y k.castSucc, y k.succ)) *
            (ν (y 0) * ∏ k : Fin (n + 1), P_t t (y k.castSucc) (y k.succ)) :=
          mul_le_mul_of_nonneg_right hexp_le hprod_nn
      _ = ν (y 0) * (Real.exp (-∑ k : Fin (n + 1), f (y k.castSucc, y k.succ)) *
            ∏ k : Fin (n + 1), P_t t (y k.castSucc) (y k.succ)) := by ring
  have htilde_one : Tendsto (fun n : ℕ ↦ (μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U)
      atTop (𝓝 1) := by
    have hae := ae_tendsto_empiricalPairMeasure_markovChainLaw (hPt_stoch t ht_ioo) hPt_irr hν
    have hθ_eq : stationaryPairMeasure (P_t t) (hPt_stoch t ht_ioo) hPt_irr = θ_t t := by
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_iff_singleton.mpr
      rintro ⟨i, j⟩
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      change (stationaryPairMeasure (P_t t) (hPt_stoch t ht_ioo) hPt_irr :
          Measure (α × α)).real {(i, j)} = (θ_t t : Measure (α × α)).real {(i, j)}
      rw [ProbabilityMeasure.measureReal_eq_coe_coeFn, stationaryPairMeasure_real_singleton,
        hθt_mul i j]
      have hstat_eq : (hPt_irr.isUnichain (hPt_stoch t ht_ioo)).stationary = μ_t t :=
        ((hPt_irr.isUnichain (hPt_stoch t ht_ioo)).eq_stationary (hμt_prob t ht_ioo) hPt_stat).symm
      rw [hstat_eq]
    rw [hθ_eq] at hae
    have hliminf_one : 1 ≤ liminf
        (fun n : ℕ ↦ (μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U) atTop := by
      have hmeas_ind : ∀ n : ℕ, Measurable
          (fun ω : ℕ → α ↦ Set.indicator U (fun _ ↦ (1 : ℝ≥0∞)) (empiricalPairMeasure ω n)) :=
        fun n ↦ (measurable_const.indicator hU_open.measurableSet).comp
          (measurable_empiricalPairMeasure n)
      have hfatou := lintegral_liminf_le (μ := μtilde) (u := atTop) hmeas_ind
      have hae_lim : ∀ᵐ ω ∂μtilde,
          liminf (fun n : ℕ ↦ Set.indicator U (fun _ : ProbabilityMeasure (α × α) ↦ (1 : ℝ≥0∞))
            (empiricalPairMeasure ω n)) atTop = 1 := by
        filter_upwards [hae] with ω hω
        have hev : (fun n : ℕ ↦ Set.indicator U (fun _ : ProbabilityMeasure (α × α) ↦ (1 : ℝ≥0∞))
            (empiricalPairMeasure ω n)) =ᶠ[atTop] fun _ : ℕ ↦ (1 : ℝ≥0∞) := by
          filter_upwards [hω (hU_open.mem_nhds hθt_U)] with n hn
          exact Set.indicator_of_mem (s := U) hn _
        exact (liminf_congr hev).trans (liminf_const (1 : ℝ≥0∞))
      rw [lintegral_congr_ae hae_lim, lintegral_one, measure_univ] at hfatou
      refine hfatou.trans_eq ?_; congr 1; ext n
      rw [Measure.map_apply (measurable_empiricalPairMeasure n) hU_open.measurableSet,
        ← lintegral_indicator_one
          (hU_open.measurableSet.preimage (measurable_empiricalPairMeasure n))]
      rfl
    exact tendsto_of_le_liminf_of_limsup_le hliminf_one
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ prob_le_one))
  have hlow_step : ∀ n : ℕ,
      ((-(J_t + ε / 2) : ℝ) : EReal) +
        ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U) ≤
        ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) G) := fun n ↦ by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have he_nn : (0 : EReal) ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)
    have h1 := mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_lower n)) he_nn
    rw [ENNReal.log_mul_add,
      EReal.left_distrib_of_nonneg_of_ne_top he_nn (EReal.coe_ne_top _)] at h1
    have hlog_exp : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * (J_t + ε / 2)))) =
        ((-(J_t + ε / 2) : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul]
      congr 1; field_simp [hn_pos.ne']
    rwa [hlog_exp] at h1
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ((-(J_t + ε / 2) : ℝ) : EReal) +
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U))
      atTop (𝓝 ((-(J_t + ε / 2) : ℝ) : EReal)) := by
    have hleft_const : Tendsto
        (fun n : ℕ ↦ ((-(J_t + ε / 2) + -(((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal))
        atTop (𝓝 ((-(J_t + ε / 2) : ℝ) : EReal)) := by
      have hreal : Tendsto (fun n : ℕ ↦ -(J_t + ε / 2) + -(((n + 1 : ℕ) : ℝ)⁻¹))
          atTop (𝓝 (-(J_t + ε / 2) + -0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).neg
      rw [neg_zero, add_zero] at hreal; exact EReal.tendsto_coe.2 hreal
    have hpos1 : ENNReal.ofReal (Real.exp (-1)) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hev_lhs : ∀ᶠ n : ℕ in atTop,
        (((-(J_t + ε / 2) + -(((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal)) ≤
          ((-(J_t + ε / 2) : ℝ) : EReal) +
            ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log ((μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U) ∧
          ((-(J_t + ε / 2) : ℝ) : EReal) +
            ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log ((μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U) ≤
            ((-(J_t + ε / 2) : ℝ) : EReal) := by
      filter_upwards [htilde_one (Ioi_mem_nhds hpos1)] with n hn1
      have hgt1 : ((-1 : ℝ) : EReal) ≤
          ENNReal.log ((μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U) :=
        (by rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] :
          ((-1 : ℝ) : EReal) = ENNReal.log (ENNReal.ofReal (Real.exp (-1)))).trans_le
          (ENNReal.log_monotone hn1.le)
      have hprob : ENNReal.log ((μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U) ≤ 0 := by
        simpa using ENNReal.log_monotone
          (prob_le_one : (μtilde.map (fun ω ↦ empiricalPairMeasure ω n)) U ≤ 1)
      have he_nn : (0 : EReal) ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hgt1 he_nn
      rw [← EReal.coe_mul, mul_neg_one] at hmul; rw [EReal.coe_add]
      exact ⟨add_le_add_right hmul _,
        add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he_nn hprob)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft_const tendsto_const_nhds
      (hev_lhs.mono fun _ h ↦ h.1) (hev_lhs.mono fun _ h ↦ h.2)
  have hle_liminf : ((-(J_t + ε / 2) : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((μchain.map (fun ω ↦ empiricalPairMeasure ω n)) G)) atTop :=
    hlim_lhs.liminf_eq ▸ liminf_le_liminf (Eventually.of_forall hlow_step)
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hle_liminf

/-- **Markovian Sanov Large Deviation Principle.** For any irreducible stochastic matrix `P` on a
finite discrete Borel space `α` and initial distribution `ν`, `empiricalPairMeasure ω n` under
`markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)` satisfies a full LDP at speed
`(n + 1)⁻¹` with good rate function `markovSanovRateMatrix P hP`. -/
theorem hasLDP_empiricalPairMeasure_markovChainLaw {P : Matrix α α ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {ν : α → ℝ} (hν : IsProbDist ν) :
    HasLDP atTop (fun n : ℕ ↦ ⟨((n + 1 : ℕ) : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩)
      (fun n : ℕ ↦ (markovChainLaw hν.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun ω ↦ empiricalPairMeasure ω n)) (markovSanovRateMatrix P hP) :=
  ⟨(isGoodRateFunction_markovSanovRate (markovKernelOfMatrix P hP)).lowerSemicontinuous,
    hasLDP_lower_bound hP hIrr hν, hasLDP_upper_bound hP hIrr hν⟩

end PairErgodicAndLDP
end ProbabilityTheory
