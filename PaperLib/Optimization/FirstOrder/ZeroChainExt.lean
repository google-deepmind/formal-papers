module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import PaperLib.Optimization.FirstOrder.ZeroChain
public import PaperLib.Optimization.FirstOrder.ZeroChain.ChainFunction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Probabilistic Zero-Chains, Soft Radial Compression, and SFO Lower-Bound Rollouts
Reusable infrastructure for stochastic first-order oracle (SFO) lower-bound constructions via
probabilistic zero-chains and soft radial compression (Carmon–Duchi–Hinder–Sidford;
Arjevani–Carmon–Duchi–Foster–Sridharan–Woodworth):

1. **Coordinate progress, coordinate truncation, soft radial compression, probabilistic
   zero-chains, and randomized first-order algorithms**:
   `Optimization.coordProg` (factored onto `Optimization.progressIndex`),
   `Optimization.coordTrunc`, `Optimization.radialCompression`,
   `Optimization.IsProbabilisticZeroChain` (with measurable progress/validity event extraction
   `Optimization.IsProbabilisticZeroChain.exists_measurable_progress_event` and implication
   `Optimization.IsProbabilisticZeroChain.isFirstOrderProbZeroChain`), and
   `Optimization.RandFirstOrderAlg` with its 0-indexed (`algQueryZero`), finite-horizon
   (`algQueryFin`), and 1-indexed (`algQuery`) oracle query rollouts and joint measurability.
2. **First and second Fréchet derivative bounds for soft radial compression**:
   on any real inner product space $H$ and radius $R > 0$, `radialCompression R` maps into the open
   ball of radius $R$, is $C^2$ (`ContDiff ℝ 2`), and satisfies $\|D\rho_R(x)\| \le 1$ and
   $\|D^2\rho_R(x)\| \le 3 / R$.
3. **Simulated-oracle zero-chain coupling and Bernoulli progress tail bound**:
   step-indexed simulated rollouts `Optimization.algSimQueryFin`, cumulative active progress coin
   counts `Optimization.activeCoinCount`, exact trajectory agreement prior to coordinate discovery
   (`Optimization.algQueryFin_eq_simulated_zeroChain`), and the Chernoff tail bound
   `Optimization.measureReal_indicator_sum_ge_le` for sums of independent $[0, 1]$ indicator coins.
4. **Non-vacuity and sharpness witnesses**:
   a fair-coin gated oracle on `EuclideanSpace ℝ (Fin 2)` satisfying
   `IsProbabilisticZeroChain (1 / 2) fairCoin g` (and failing `IsProbabilisticZeroChain θ` for all
   $\theta < 1 / 2$), contrasted with an unmasked gradient oracle revealing all $T = 2$ coordinates
   in a single query.

## Main declarations
- `Optimization.coordProg`, `Optimization.coordProg_eq_progressIndex`, `Optimization.coordProg_def`,
  `Optimization.coordProg_le`, `Optimization.coordProg_zero_vec`, `Optimization.coordProg_le_iff`,
  `Optimization.abs_le_of_coordProg_le`, `Optimization.lt_coordProg_of_lt_abs`,
  `Optimization.coordProg_anti`, `Optimization.exists_abs_le_of_coordProg_lt`,
  `Optimization.coordTrunc`, `Optimization.coordTrunc_def`, `Optimization.coordTrunc_apply`,
  `Optimization.coordTrunc_zero`, `Optimization.coordTrunc_of_ge`,
  `Optimization.coordTrunc_eq_self_of_coordProg_zero_le`, `Optimization.coordTrunc_coordTrunc`,
  `Optimization.continuous_coordTrunc`, `Optimization.measurable_coordTrunc`,
  `Optimization.norm_coordTrunc_le`, `Optimization.coordProg_coordTrunc_le`,
  `Optimization.coordProg_coordTrunc_eq_of_le`.
- `Optimization.radialCompression`, `Optimization.radialCompression_def`,
  `Optimization.radialCompression_zero`, `Optimization.norm_radialCompression_lt`,
  `Optimization.norm_radialCompression_le`, `Optimization.radialCompressionFDeriv`,
  `Optimization.radialCompressionFDeriv_def`, `Optimization.radialCompressionFDeriv_apply`,
  `Optimization.hasFDerivAt_radialCompression`, `Optimization.fderiv_radialCompression`,
  `Optimization.contDiff_radialCompression`, `Optimization.norm_radialCompressionFDeriv_le_one`,
  `Optimization.norm_fderiv_radialCompression_le_one`, `Optimization.radialCompressionFDeriv2`,
  `Optimization.radialCompressionFDeriv2_def`, `Optimization.radialCompressionFDeriv2_apply`,
  `Optimization.hasFDerivAt_radialCompressionFDeriv`,
  `Optimization.hasFDerivAt_fderiv_radialCompression`,
  `Optimization.norm_radialCompressionFDeriv2_le`,
  `Optimization.norm_fderiv_fderiv_radialCompression_le`.
- `Optimization.IsProbabilisticZeroChain`, `Optimization.isProbabilisticZeroChain_def`,
  `Optimization.isProbabilisticZeroChain_iff`,
  `Optimization.IsProbabilisticZeroChain.exists_measurable_progress_event`,
  `Optimization.IsProbabilisticZeroChain.isFirstOrderProbZeroChain`,
  `Optimization.RandFirstOrderAlg`, `Optimization.algQueryZero`, `Optimization.algQueryZero_eq`,
  `Optimization.algQueryZero_zero`, `Optimization.algQueryZero_succ`, `Optimization.algQueryFin`,
  `Optimization.algQueryFin_eq`, `Optimization.algQueryFin_zero`,
  `Optimization.algQueryFin_eq_algQueryZero`, `Optimization.algQuery`, `Optimization.algQuery_def`,
  `Optimization.algQuery_zero`, `Optimization.algQuery_one`, `Optimization.algQuery_succ`,
  `Optimization.algQuery_of_pos`, `Optimization.measurable_algQueryZero_comp`,
  `Optimization.measurable_algQueryZero`, `Optimization.measurable_algQueryFin_comp`,
  `Optimization.measurable_algQueryFin`, `Optimization.measurable_algQuery`.
- `Optimization.algSimQueryFin`, `Optimization.algSimQueryFin_eq`,
  `Optimization.algSimQueryFin_zero`, `Optimization.measurable_algSimQueryFin_comp`,
  `Optimization.algQueryFin_eq_algSimQueryFin_of_eq`, `Optimization.algSimQueryFin_congr`,
  `Optimization.activeCoinCount`, `Optimization.activeCoinCount_def`,
  `Optimization.activeCoinCount_zero`, `Optimization.activeCoinCount_succ_fin`,
  `Optimization.activeCoinCount_mono`, `Optimization.activeCoinCount_horizon_eq`,
  `Optimization.algQueryFin_eq_simulated_zeroChain`,
  `Optimization.measureReal_indicator_sum_ge_le`,
  `Optimization.exists_nonZeroChain_instant_progress`.

## References

* Yanpeng Liang, Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0,
  L_1)$-Smooth Nonconvex Optimization*, arXiv:2610.21692 (2026) (source licensed under CC BY
  4.0). -/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Optimization

/-! ### 1. Coordinate progress and coordinate truncation -/

section CoordProgTrunc

/-- Coordinate progress $\mathrm{prog}_\alpha(y) = \max(\{0\} \cup \{i \in \{1, \dots, T\} :
|y_i| > \alpha\})$ of `y : EuclideanSpace ℝ (Fin T)`, factored onto
`Optimization.progressIndex`. -/
@[expose] noncomputable def coordProg {T : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin T)) : ℕ :=
  progressIndex α y

/-- Definitional identification `coordProg α y = progressIndex α y`. -/
theorem coordProg_eq_progressIndex {T : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin T)) :
    coordProg α y = progressIndex α y :=
  rfl

/-- Explicit unfolding formula for `coordProg`. -/
theorem coordProg_def {T : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin T)) :
    coordProg α y =
      Finset.sup (Finset.univ.filter fun i : Fin T ↦ α < |y i|) (fun i ↦ i.val + 1) :=
  rfl

/-- Coordinate progress on `EuclideanSpace ℝ (Fin T)` never exceeds `T`. -/
theorem coordProg_le {T : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin T)) :
    coordProg α y ≤ T :=
  progressIndex_le_dim α y

/-- For `0 ≤ α`, the zero vector has coordinate progress `0`. -/
@[simp, grind =]
theorem coordProg_zero_vec {T : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    coordProg α (0 : EuclideanSpace ℝ (Fin T)) = 0 :=
  progressIndex_zero_vec hα

/-- Characterization of `coordProg α y ≤ s`: every coordinate at 0-based index `i.val ≥ s` has
magnitude at most `α`. -/
theorem coordProg_le_iff {T : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin T)} {s : ℕ} :
    coordProg α y ≤ s ↔ ∀ i : Fin T, s ≤ i.val → |y i| ≤ α :=
  progressIndex_le_iff

/-- If `coordProg α y ≤ s`, every coordinate `i` with `s ≤ i.val` satisfies `|y i| ≤ α`. -/
theorem abs_le_of_coordProg_le {T : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin T)} {s : ℕ}
    (h : coordProg α y ≤ s) {i : Fin T} (hi : s ≤ i.val) :
    |y i| ≤ α :=
  abs_le_of_progressIndex_le i (h.trans hi)

/-- Any coordinate `i` with `α < |y i|` forces `i.val < coordProg α y`. -/
theorem lt_coordProg_of_lt_abs {T : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (h : α < |y i|) :
    i.val < coordProg α y :=
  le_progressIndex_of_abs_lt h

/-- Coordinate progress is antitone in the threshold `α`. -/
theorem coordProg_anti {T : ℕ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (y : EuclideanSpace ℝ (Fin T)) :
    coordProg α₂ y ≤ coordProg α₁ y :=
  progressIndex_antitone y hα

/-- When `1 ≤ T` and `coordProg α y < T`, there exists `i : Fin T` (specifically `⟨T - 1, _⟩`) with
`|y i| ≤ α`. -/
theorem exists_abs_le_of_coordProg_lt {T : ℕ} {α : ℝ} {y : EuclideanSpace ℝ (Fin T)}
    (hT : 1 ≤ T) (h : coordProg α y < T) :
    ∃ i : Fin T, |y i| ≤ α :=
  ⟨⟨T - 1, by omega⟩, coordProg_le_iff.mp (by omega : coordProg α y ≤ T - 1)
    ⟨T - 1, by omega⟩ le_rfl⟩

/-- Coordinate prefix truncation $\Pi_s(y) = [y_1, \dots, y_s, 0, \dots, 0]^\top$ on
`EuclideanSpace ℝ (Fin T)`, preserving coordinates `i.val < s` and zeroing `s ≤ i.val`. -/
@[expose] noncomputable def coordTrunc {T : ℕ} (s : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun i : Fin T ↦ if i.val < s then y i else 0)

/-- Explicit unfolding formula for `coordTrunc`. -/
theorem coordTrunc_def {T : ℕ} (s : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    coordTrunc s y = WithLp.toLp 2 (fun i : Fin T ↦ if i.val < s then y i else 0) :=
  rfl

@[simp, grind =]
theorem coordTrunc_apply {T : ℕ} (s : ℕ) (y : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    coordTrunc s y i = if i.val < s then y i else 0 :=
  rfl

@[simp, grind =]
theorem coordTrunc_zero {T : ℕ} (y : EuclideanSpace ℝ (Fin T)) :
    coordTrunc 0 y = 0 := by
  ext i; simp

/-- When `T ≤ s`, `coordTrunc s` acts as the identity on `EuclideanSpace ℝ (Fin T)`. -/
theorem coordTrunc_of_ge {T s : ℕ} (hs : T ≤ s) (y : EuclideanSpace ℝ (Fin T)) :
    coordTrunc s y = y := by
  ext i; simp [i.isLt.trans_le hs]

/-- If `coordProg 0 y ≤ s`, all coordinates at indices `≥ s` vanish, so `coordTrunc s y = y`. -/
theorem coordTrunc_eq_self_of_coordProg_zero_le {T s : ℕ} {y : EuclideanSpace ℝ (Fin T)}
    (h : coordProg 0 y ≤ s) :
    coordTrunc s y = y := by
  ext i; simp only [coordTrunc_apply]
  split_ifs with his
  · rfl
  · exact (abs_nonpos_iff.mp (abs_le_of_coordProg_le h (not_lt.mp his))).symm

@[simp, grind =]
theorem coordTrunc_coordTrunc {T : ℕ} (s t : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    coordTrunc s (coordTrunc t y) = coordTrunc (min s t) y := by
  ext i; simp only [coordTrunc_apply, lt_min_iff]
  by_cases hs : i.val < s <;> by_cases ht : i.val < t <;> simp [hs, ht]

/-- Coordinate truncation `coordTrunc s` is continuous on `EuclideanSpace ℝ (Fin T)`. -/
theorem continuous_coordTrunc {T : ℕ} (s : ℕ) :
    Continuous (coordTrunc s : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)) := by
  unfold coordTrunc
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  split_ifs
  · exact PiLp.continuous_apply 2 _ i
  · exact continuous_const

/-- Coordinate truncation `coordTrunc s` is Borel measurable on `EuclideanSpace ℝ (Fin T)`. -/
theorem measurable_coordTrunc {T : ℕ} (s : ℕ) :
    Measurable (coordTrunc s : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)) :=
  (continuous_coordTrunc s).measurable

/-- Coordinate truncation is nonexpansive in the Euclidean norm: `‖coordTrunc s y‖ ≤ ‖y‖`. -/
theorem norm_coordTrunc_le {T : ℕ} (s : ℕ) (y : EuclideanSpace ℝ (Fin T)) :
    ‖coordTrunc s y‖ ≤ ‖y‖ :=
  PiLp.norm_mono fun i ↦ by simp only [coordTrunc_apply]; split_ifs <;> simp

/-- For `0 ≤ α`, `coordProg α (coordTrunc s y) ≤ min s (coordProg α y)`. -/
theorem coordProg_coordTrunc_le {T : ℕ} {α : ℝ} (hα : 0 ≤ α) (s : ℕ)
    (y : EuclideanSpace ℝ (Fin T)) :
    coordProg α (coordTrunc s y) ≤ min s (coordProg α y) := by
  rw [le_min_iff, coordProg_le_iff, coordProg_le_iff]
  refine ⟨fun i hi ↦ by simp [not_lt.mpr hi, hα], fun i hi ↦ ?_⟩
  simp only [coordTrunc_apply]
  split_ifs
  · exact abs_le_of_coordProg_le le_rfl hi
  · simpa using hα

/-- For `0 ≤ α`, if `coordProg α y ≤ s`, then `coordProg α (coordTrunc s y) = coordProg α y`. -/
theorem coordProg_coordTrunc_eq_of_le {T : ℕ} {α : ℝ} (hα : 0 ≤ α) {s : ℕ}
    {y : EuclideanSpace ℝ (Fin T)} (hy : coordProg α y ≤ s) :
    coordProg α (coordTrunc s y) = coordProg α y := by
  refine le_antisymm ((coordProg_coordTrunc_le hα s y).trans (min_le_right s _)) ?_
  rw [coordProg_le_iff]
  intro i hi
  by_cases his : i.val < s
  · simpa [coordTrunc_apply, his] using
      abs_le_of_coordProg_le (le_refl (coordProg α (coordTrunc s y))) hi
  · exact abs_le_of_coordProg_le hy (not_lt.mp his)

end CoordProgTrunc

/-! ### 2. Soft radial compression and first/second Fréchet derivative bounds -/

section RadialScaleScalar

private noncomputable def radialScale (R t : ℝ) : ℝ :=
  (Real.sqrt (1 + t / R ^ 2))⁻¹

private lemma radialScale_pos (R : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < radialScale R t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private lemma radialScale_le_one (R : ℝ) {t : ℝ} (ht : 0 ≤ t) : radialScale R t ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + t / R ^ 2) := Real.sqrt_le_sqrt (by linarith [div_nonneg ht (sq_nonneg R)])

private lemma radialScale_sq_mul (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    radialScale R t ^ 2 * (1 + t / R ^ 2) = 1 := by
  have hpos : 0 < 1 + t / R ^ 2 := by positivity
  rw [radialScale, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma hasDerivAt_radialScale {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    HasDerivAt (radialScale R) (-(radialScale R t ^ 3 / (2 * R ^ 2))) t := by
  have hu_pos : 0 < 1 + t / R ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + t / R ^ 2) := Real.sqrt_pos.mpr hu_pos
  have hu : HasDerivAt (fun s : ℝ ↦ 1 + s / R ^ 2) (1 / R ^ 2) t := by
    simpa using ((hasDerivAt_id t).div_const (R ^ 2)).const_add 1
  have hderiv_eq : -((Real.sqrt (1 + t / R ^ 2)) ^ 2)⁻¹ *
      ((1 / (2 * Real.sqrt (1 + t / R ^ 2))) * (1 / R ^ 2)) =
      -(radialScale R t ^ 3 / (2 * R ^ 2)) := by
    dsimp [radialScale]; field_simp [hR.ne', hsqrt_pos.ne']
  rw [← hderiv_eq]
  exact (hasDerivAt_inv hsqrt_pos.ne').comp t ((Real.hasDerivAt_sqrt hu_pos.ne').comp t hu)

end RadialScaleScalar

section RadialCompression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Soft radial compression $\rho_R(x) = (1 + \|x\|^2 / R^2)^{-1/2} x$ mapping a real inner
product space `H` smoothly into the open ball of radius `R`. -/
@[expose] noncomputable def radialCompression (R : ℝ) (x : H) : H :=
  (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹ • x

/-- Explicit unfolding formula for `radialCompression`. -/
theorem radialCompression_def (R : ℝ) (x : H) :
    radialCompression R x = (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹ • x :=
  rfl

@[simp, grind =]
theorem radialCompression_zero (R : ℝ) :
    radialCompression R (0 : H) = 0 := by
  simp [radialCompression_def]

private lemma norm_smul_sq (c : ℝ) (v : H) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- For `0 < R`, `radialCompression R x` lies strictly inside the open ball of radius `R`:
`‖radialCompression R x‖ < R`. -/
theorem norm_radialCompression_lt {R : ℝ} (hR : 0 < R) (x : H) :
    ‖radialCompression R x‖ < R := by
  have hpos := radialScale_pos R (sq_nonneg ‖x‖)
  have hsq : ‖radialCompression R x‖ ^ 2 < R ^ 2 := by
    change ‖radialScale R (‖x‖ ^ 2) • x‖ ^ 2 < R ^ 2
    rw [norm_smul_sq]
    have hid := radialScale_sq_mul R (sq_nonneg ‖x‖)
    have hprod : R ^ 2 * radialScale R (‖x‖ ^ 2) ^ 2 +
        radialScale R (‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 = R ^ 2 := by
      have h1 : R ^ 2 * (radialScale R (‖x‖ ^ 2) ^ 2 * (1 + ‖x‖ ^ 2 / R ^ 2)) = R ^ 2 := by
        rw [hid, mul_one]
      field_simp [hR.ne'] at h1 ⊢; linarith
    have hpos_term : 0 < R ^ 2 * radialScale R (‖x‖ ^ 2) ^ 2 :=
      mul_pos (sq_pos_of_pos hR) (sq_pos_of_pos hpos)
    linarith
  nlinarith [norm_nonneg (radialCompression R x)]

/-- For `0 < R`, `‖radialCompression R x‖ ≤ R`. -/
theorem norm_radialCompression_le {R : ℝ} (hR : 0 < R) (x : H) :
    ‖radialCompression R x‖ ≤ R :=
  (norm_radialCompression_lt hR x).le

/-- First Fréchet derivative operator of `radialCompression R` at `x : H`:
$D\rho_R(x)[h] = \alpha h - (\alpha^3 / R^2 \langle x, h \rangle) x$ with
$\alpha = (1 + \|x\|^2 / R^2)^{-1/2}$. -/
@[expose] noncomputable def radialCompressionFDeriv (R : ℝ) (x : H) : H →L[ℝ] H :=
  let α : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹
  α • ContinuousLinearMap.id ℝ H - ((α ^ 3 / R ^ 2) • innerSL ℝ x).smulRight x

/-- Explicit unfolding formula for `radialCompressionFDeriv`. -/
theorem radialCompressionFDeriv_def (R : ℝ) (x : H) :
    radialCompressionFDeriv R x =
      let α : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹
      α • ContinuousLinearMap.id ℝ H - ((α ^ 3 / R ^ 2) • innerSL ℝ x).smulRight x :=
  rfl

@[simp, grind =]
theorem radialCompressionFDeriv_apply (R : ℝ) (x h : H) :
    radialCompressionFDeriv R x h =
      (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹ • h -
        ((Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹ ^ 3 / R ^ 2 * ⟪x, h⟫) • x :=
  rfl

private lemma hasFDerivAt_radialScale_norm_sq {R : ℝ} (hR : 0 < R) (x : H) :
    HasFDerivAt (fun y : H ↦ radialScale R (‖y‖ ^ 2))
      ((-(radialScale R (‖x‖ ^ 2) ^ 3 / R ^ 2)) • innerSL ℝ x) x := by
  have hcomp : HasFDerivAt ((radialScale R) ∘ fun y : H ↦ ‖y‖ ^ 2)
      ((-(radialScale R (‖x‖ ^ 2) ^ 3 / (2 * R ^ 2))) • (2 • innerSL ℝ x)) x :=
    (hasDerivAt_radialScale hR (sq_nonneg ‖x‖)).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hclm : (-(radialScale R (‖x‖ ^ 2) ^ 3 / (2 * R ^ 2))) • (2 • innerSL ℝ x) =
      (-(radialScale R (‖x‖ ^ 2) ^ 3 / R ^ 2)) • innerSL ℝ x := by
    ext h
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp [hR.ne']
  exact hclm ▸ hcomp

/-- First Fréchet derivative of `radialCompression R` at any `x : H` (`0 < R`). -/
theorem hasFDerivAt_radialCompression {R : ℝ} (hR : 0 < R) (x : H) :
    HasFDerivAt (radialCompression R) (radialCompressionFDeriv R x) x := by
  have hsmul := (hasFDerivAt_radialScale_norm_sq hR x).smul (hasFDerivAt_id x)
  have hclm : radialScale R (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ H +
      ((-(radialScale R (‖x‖ ^ 2) ^ 3 / R ^ 2)) • innerSL ℝ x).smulRight x =
      radialCompressionFDeriv R x := by
    ext h
    change radialScale R (‖x‖ ^ 2) • h + (-(radialScale R (‖x‖ ^ 2) ^ 3 / R ^ 2) * ⟪x, h⟫) • x =
      radialScale R (‖x‖ ^ 2) • h - (radialScale R (‖x‖ ^ 2) ^ 3 / R ^ 2 * ⟪x, h⟫) • x
    rw [neg_mul, neg_smul, sub_eq_add_neg]
  exact hclm ▸ hsmul

/-- Explicit formula for `fderiv ℝ (radialCompression R) x` (`0 < R`). -/
theorem fderiv_radialCompression {R : ℝ} (hR : 0 < R) (x : H) :
    fderiv ℝ (radialCompression R) x = radialCompressionFDeriv R x :=
  (hasFDerivAt_radialCompression hR x).fderiv

/-- For `0 < R`, `radialCompression R : H → H` is twice continuously Fréchet differentiable
(`ContDiff ℝ 2`). -/
theorem contDiff_radialCompression {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 2 (radialCompression (H := H) R) := by
  have hu_cd : ContDiff ℝ 2 (fun x : H ↦ 1 + ‖x‖ ^ 2 / R ^ 2) := by
    have hdiv : (fun x : H ↦ 1 + ‖x‖ ^ 2 / R ^ 2) = fun x : H ↦ 1 + (R ^ 2)⁻¹ * ‖x‖ ^ 2 := by
      ext x; field_simp [hR.ne']
    rw [hdiv]; exact contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hscale_cd : ContDiff ℝ 2 (fun x : H ↦ (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      let hpos : 0 < 1 + ‖x‖ ^ 2 / R ^ 2 := by positivity
      (hu_cd.contDiffAt.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
  exact hscale_cd.smul contDiff_id

/-- Operator norm bound `‖radialCompressionFDeriv R x‖ ≤ 1` for `0 < R`. -/
theorem norm_radialCompressionFDeriv_le_one {R : ℝ} (hR : 0 < R) (x : H) :
    ‖radialCompressionFDeriv R x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [one_mul]
  set α : ℝ := radialScale R (‖x‖ ^ 2)
  set c : ℝ := α ^ 3 / R ^ 2 * ⟪x, h⟫
  have hα_pos : 0 < α := radialScale_pos R (sq_nonneg ‖x‖)
  have hα_le : α ≤ 1 := radialScale_le_one R (sq_nonneg ‖x‖)
  have hid : α ^ 2 * ‖x‖ ^ 2 / R ^ 2 = 1 - α ^ 2 := by
    have h1 : α ^ 2 * (1 + ‖x‖ ^ 2 / R ^ 2) = 1 := radialScale_sq_mul R (sq_nonneg ‖x‖)
    ring_nf at h1 ⊢; linarith
  have happly : radialCompressionFDeriv R x h = α • h - c • x := rfl
  have hsq : ‖radialCompressionFDeriv R x h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [happly, norm_sub_sq_real, norm_smul_sq, norm_smul_sq,
      inner_smul_left, inner_smul_right, real_inner_comm x h]
    simp only [RCLike.conj_to_real]
    have hcalc : α ^ 2 * ‖h‖ ^ 2 - 2 * (α * (c * ⟪x, h⟫)) + c ^ 2 * ‖x‖ ^ 2 =
        α ^ 2 * ‖h‖ ^ 2 - α ^ 4 / R ^ 2 * (2 - α ^ 2 * ‖x‖ ^ 2 / R ^ 2) * ⟪x, h⟫ ^ 2 := by
      dsimp [c]; field_simp [hR.ne']; ring
    rw [hcalc, hid]
    have h2_nn : 0 ≤ 2 - (1 - α ^ 2) := by nlinarith
    have hnonneg : 0 ≤ α ^ 4 / R ^ 2 * (2 - (1 - α ^ 2)) * ⟪x, h⟫ ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (by positivity) (sq_nonneg R)) h2_nn) (sq_nonneg _)
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖h‖]
  nlinarith [norm_nonneg (radialCompressionFDeriv R x h), norm_nonneg h]

/-- For `0 < R`, `‖fderiv ℝ (radialCompression R) x‖ ≤ 1`. -/
theorem norm_fderiv_radialCompression_le_one {R : ℝ} (hR : 0 < R) (x : H) :
    ‖fderiv ℝ (radialCompression R) x‖ ≤ 1 := by
  rw [fderiv_radialCompression hR x]
  exact norm_radialCompressionFDeriv_le_one hR x

/-- Second Fréchet derivative operator of `radialCompression R` at `x : H`:
$D^2\rho_R(x)[k, h] = -(\alpha^3 / R^2)(\langle x, k\rangle h + \langle k, h\rangle x +
\langle x, h\rangle k) + (3\alpha^5 / R^4 \langle x, k\rangle \langle x, h\rangle) x$. -/
@[expose] noncomputable def radialCompressionFDeriv2 (R : ℝ) (x : H) : H →L[ℝ] H →L[ℝ] H :=
  let α : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  (-(α ^ 3 / R ^ 2)) •
      ((L x).smulRight (ContinuousLinearMap.id ℝ H) +
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H).flip x).comp L +
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (L x)) +
    (3 * α ^ 5 / R ^ 4) • (L x).smulRight ((L x).smulRight x)

/-- Explicit unfolding formula for `radialCompressionFDeriv2`. -/
theorem radialCompressionFDeriv2_def (R : ℝ) (x : H) :
    radialCompressionFDeriv2 R x =
      let α : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹
      let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
      (-(α ^ 3 / R ^ 2)) •
          ((L x).smulRight (ContinuousLinearMap.id ℝ H) +
            ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H).flip x).comp L +
            ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (L x)) +
        (3 * α ^ 5 / R ^ 4) • (L x).smulRight ((L x).smulRight x) :=
  rfl

@[simp, grind =]
theorem radialCompressionFDeriv2_apply (R : ℝ) (x k h : H) :
    radialCompressionFDeriv2 R x k h =
      -((Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹ ^ 3 / R ^ 2) •
          (⟪x, k⟫ • h + ⟪k, h⟫ • x + ⟪x, h⟫ • k) +
        (3 * (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹ ^ 5 / R ^ 4 * ⟪x, k⟫ * ⟪x, h⟫) • x := by
  set α : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2 / R ^ 2))⁻¹
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have h1 : ((-(α ^ 3 / R ^ 2)) •
      ((L x).smulRight (ContinuousLinearMap.id ℝ H) +
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H).flip x).comp L +
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (L x))) k h =
      (-(α ^ 3 / R ^ 2)) • (⟪x, k⟫ • h + ⟪k, h⟫ • x + ⟪x, h⟫ • k) := rfl
  have h2 : ((3 * α ^ 5 / R ^ 4) • (L x).smulRight ((L x).smulRight x)) k h =
      (3 * α ^ 5 / R ^ 4 * ⟪x, k⟫ * ⟪x, h⟫) • x := by
    change (3 * α ^ 5 / R ^ 4) • ⟪x, k⟫ • ⟪x, h⟫ • x = _
    rw [smul_smul, smul_smul, mul_assoc]
  unfold radialCompressionFDeriv2
  dsimp only
  rw [add_apply, add_apply, h1, h2, neg_smul]

/-- Fréchet derivative of `radialCompressionFDeriv R` at any `x : H` (`0 < R`). -/
theorem hasFDerivAt_radialCompressionFDeriv {R : ℝ} (hR : 0 < R) (x : H) :
    HasFDerivAt (radialCompressionFDeriv R) (radialCompressionFDeriv2 R x) x := by
  have hα := hasFDerivAt_radialScale_norm_sq hR x
  have hterm1 := hα.smul_const (ContinuousLinearMap.id ℝ H)
  let β : H → ℝ := fun y ↦ (1 / R ^ 2) * radialScale R (‖y‖ ^ 2) ^ 3
  have hβ : HasFDerivAt β ((-(3 * radialScale R (‖x‖ ^ 2) ^ 5 / R ^ 4)) • innerSL ℝ x) x := by
    have hpow := ((hasDerivAt_pow 3 (radialScale R (‖x‖ ^ 2))).comp_hasFDerivAt x hα).const_smul
      (1 / R ^ 2)
    have hclm : (1 / R ^ 2) • ((3 * radialScale R (‖x‖ ^ 2) ^ 2) •
        ((-(radialScale R (‖x‖ ^ 2) ^ 3 / R ^ 2)) • innerSL ℝ x)) =
        (-(3 * radialScale R (‖x‖ ^ 2) ^ 5 / R ^ 4)) • innerSL ℝ x := by
      ext k
      change 1 / R ^ 2 * ((3 * radialScale R (‖x‖ ^ 2) ^ 2) *
          (-(radialScale R (‖x‖ ^ 2) ^ 3 / R ^ 2) * ⟪x, k⟫)) =
        -(3 * radialScale R (‖x‖ ^ 2) ^ 5 / R ^ 4) * ⟪x, k⟫
      field_simp [hR.ne']
    exact hclm ▸ hpow
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let B : H →L[ℝ] H →L[ℝ] H →L[ℝ] H := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H).comp L
  have hB_diag : HasFDerivAt (fun y : H ↦ B y y)
      (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H).flip x).comp L +
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (L x)) x := by
    have hb := (B.isBoundedBilinearMap.hasFDerivAt (x, x)).comp x
      (f := fun y : H ↦ (y, y)) ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x))
    have hclm : (B.isBoundedBilinearMap.deriv (x, x)).comp
        ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)) =
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H).flip x).comp L +
          ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (L x) := by
      ext k h; exact add_comm (⟪x, h⟫ • k) (⟪k, h⟫ • x)
    exact hclm ▸ hb
  have hfn : radialCompressionFDeriv R =
      (fun y : H ↦ radialScale R (‖y‖ ^ 2) • ContinuousLinearMap.id ℝ H) -
        fun y : H ↦ β y • B y y := by
    ext y h
    change radialScale R (‖y‖ ^ 2) • h - (radialScale R (‖y‖ ^ 2) ^ 3 / R ^ 2 * ⟪y, h⟫) • y =
      radialScale R (‖y‖ ^ 2) • h - (1 / R ^ 2 * radialScale R (‖y‖ ^ 2) ^ 3) • ⟪y, h⟫ • y
    rw [smul_smul]; congr 2; ring
  rw [hfn]
  have hsub := hterm1.sub (hβ.smul hB_diag)
  refine (?_ : _ = radialCompressionFDeriv2 R x) ▸ hsub
  ext k h; rw [radialCompressionFDeriv2_apply]
  set α : ℝ := radialScale R (‖x‖ ^ 2)
  change (-(α ^ 3 / R ^ 2) * ⟪x, k⟫) • h -
      ((1 / R ^ 2 * α ^ 3) • (⟪k, h⟫ • x + ⟪x, h⟫ • k) +
        (-(3 * α ^ 5 / R ^ 4) * ⟪x, k⟫) • ⟪x, h⟫ • x) =
    -(α ^ 3 / R ^ 2) • (⟪x, k⟫ • h + ⟪k, h⟫ • x + ⟪x, h⟫ • k) +
      (3 * α ^ 5 / R ^ 4 * ⟪x, k⟫ * ⟪x, h⟫) • x
  have hc2 : 1 / R ^ 2 * α ^ 3 = α ^ 3 / R ^ 2 := by ring
  rw [hc2]
  simp only [smul_add, smul_smul, neg_mul, neg_smul, mul_assoc]
  abel

/-- Second Fréchet derivative of `radialCompression R` at `x : H` (`0 < R`). -/
theorem hasFDerivAt_fderiv_radialCompression {R : ℝ} (hR : 0 < R) (x : H) :
    HasFDerivAt (fderiv ℝ (radialCompression R)) (radialCompressionFDeriv2 R x) x := by
  have heq : fderiv ℝ (radialCompression (H := H) R) = radialCompressionFDeriv R := by
    ext y h; rw [fderiv_radialCompression hR y]
  rw [heq]
  exact hasFDerivAt_radialCompressionFDeriv hR x

private lemma abs_inner_sub_mul_le {w k h : H} (hw : ‖w‖ ≤ 1) :
    |⟪k, h⟫ - ⟪w, k⟫ * ⟪w, h⟫| ≤ ‖k‖ * ‖h‖ := by
  let B : H → H → ℝ := fun u v ↦ ⟪u, v⟫ - ⟪w, u⟫ * ⟪w, v⟫
  have hB_nn : ∀ u : H, 0 ≤ B u u := fun u ↦ by
    dsimp [B]
    have hsq1 : ⟪w, u⟫ ^ 2 ≤ (‖w‖ * ‖u‖) ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_mul] using abs_real_inner_le_norm w u)
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖u‖]
  have hB_le : ∀ u : H, B u u ≤ ‖u‖ ^ 2 := fun u ↦ by
    dsimp [B]; rw [real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ⟪w, u⟫]
  have hquad : ∀ t : ℝ, 0 ≤ B k k + 2 * t * B k h + t ^ 2 * B h h := fun t ↦ by
    have h0 := hB_nn (k + t • h)
    have hexp : B (k + t • h) (k + t • h) = B k k + 2 * t * B k h + t ^ 2 * B h h := by
      dsimp [B]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm h k]
      simp only [RCLike.conj_to_real]; ring
    linarith
  have hcs_B : B k h ^ 2 ≤ B k k * B h h := by
    rcases eq_or_lt_of_le (hB_nn h) with hh0 | hh_pos
    · have hzero : B k h = 0 := by
        by_contra hne
        have ht := hquad (-(B k k + 1) / (2 * B k h))
        rw [← hh0] at ht
        have hs : 2 * (-(B k k + 1) / (2 * B k h)) * B k h = -(B k k + 1) := by field_simp [hne]
        linarith
      simp [hzero, ← hh0]
    · have hmul := mul_nonneg hh_pos.le (hquad (-B k h / B h h))
      have hs : B h h * (B k k + 2 * (-B k h / B h h) * B k h + (-B k h / B h h) ^ 2 * B h h) =
          B k k * B h h - B k h ^ 2 := by field_simp [hh_pos.ne']; ring
      linarith
  have hsq : |B k h| ^ 2 ≤ (‖k‖ * ‖h‖) ^ 2 := by
    rw [sq_abs]
    exact hcs_B.trans (by nlinarith [hB_le k, hB_le h, hB_nn k, hB_nn h, sq_nonneg ‖k‖])
  change |B k h| ≤ ‖k‖ * ‖h‖
  nlinarith [abs_nonneg (B k h), mul_nonneg (norm_nonneg k) (norm_nonneg h)]

/-- Operator norm bound `‖radialCompressionFDeriv2 R x‖ ≤ 3 / R` for `0 < R`. -/
theorem norm_radialCompressionFDeriv2_le {R : ℝ} (hR : 0 < R) (x : H) :
    ‖radialCompressionFDeriv2 R x‖ ≤ 3 / R := by
  have h3R : 0 ≤ 3 / R := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h3R fun k ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h3R (norm_nonneg k)) fun h ↦ ?_
  set α : ℝ := radialScale R (‖x‖ ^ 2)
  set w : H := (α / R) • x
  have hα_pos : 0 < α := radialScale_pos R (sq_nonneg ‖x‖)
  have hα_le : α ≤ 1 := radialScale_le_one R (sq_nonneg ‖x‖)
  have hw_sq : ‖w‖ ^ 2 = 1 - α ^ 2 := by
    have h1 : α ^ 2 * (1 + ‖x‖ ^ 2 / R ^ 2) = 1 := radialScale_sq_mul R (sq_nonneg ‖x‖)
    rw [norm_smul_sq]; field_simp [hR.ne'] at h1 ⊢; linarith
  have hw_le : ‖w‖ ≤ 1 := by
    have hle1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg α]
    nlinarith [norm_nonneg w]
  have hproj : ∀ v : H, ‖v - ⟪w, v⟫ • w‖ ≤ ‖v‖ := fun v ↦ by
    have hsq : ‖v - ⟪w, v⟫ • w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul_sq, inner_smul_right, real_inner_comm v w]
      have hge : 0 ≤ ⟪w, v⟫ ^ 2 * (2 - ‖w‖ ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg α])
      nlinarith
    nlinarith [norm_nonneg (v - ⟪w, v⟫ • w), norm_nonneg v]
  have hdecomp : R • radialCompressionFDeriv2 R x k h =
      (-(α ^ 2)) • (⟪w, k⟫ • (h - ⟪w, h⟫ • w) + ⟪w, h⟫ • (k - ⟪w, k⟫ • w) +
        (⟪k, h⟫ - ⟪w, k⟫ * ⟪w, h⟫) • w) := by
    rw [radialCompressionFDeriv2_apply]
    change R • (-(α ^ 3 / R ^ 2) • (⟪x, k⟫ • h + ⟪k, h⟫ • x + ⟪x, h⟫ • k) +
      (3 * α ^ 5 / R ^ 4 * ⟪x, k⟫ * ⟪x, h⟫) • x) = _
    have hwk : ⟪w, k⟫ = α / R * ⟪x, k⟫ := by simp [w, inner_smul_left]
    have hwh : ⟪w, h⟫ = α / R * ⟪x, h⟫ := by simp [w, inner_smul_left]
    rw [hwk, hwh]
    simp only [w, smul_add, smul_sub, smul_smul]
    have hRne : R ≠ 0 := hR.ne'
    have hcoeff1 : R * (-(α ^ 3 / R ^ 2) * ⟪x, k⟫) = -(α ^ 2) * (α / R * ⟪x, k⟫) := by
      field_simp [hRne]
    have hcoeff2 : R * (-(α ^ 3 / R ^ 2) * ⟪x, h⟫) = -(α ^ 2) * (α / R * ⟪x, h⟫) := by
      field_simp [hRne]
    have hcoeff3 : R * (-(α ^ 3 / R ^ 2) * ⟪k, h⟫) +
        R * (3 * α ^ 5 / R ^ 4 * ⟪x, k⟫ * ⟪x, h⟫) =
        -(α ^ 2) * ((⟪k, h⟫ - α / R * ⟪x, k⟫ * (α / R * ⟪x, h⟫)) * (α / R)) -
        -(α ^ 2) * (α / R * ⟪x, k⟫ * (α / R * ⟪x, h⟫ * (α / R))) -
        -(α ^ 2) * (α / R * ⟪x, h⟫ * (α / R * ⟪x, k⟫ * (α / R))) := by
      field_simp [hRne]; ring
    calc (R * (-(α ^ 3 / R ^ 2) * ⟪x, k⟫)) • h + (R * (-(α ^ 3 / R ^ 2) * ⟪k, h⟫)) • x +
          (R * (-(α ^ 3 / R ^ 2) * ⟪x, h⟫)) • k +
          (R * (3 * α ^ 5 / R ^ 4 * ⟪x, k⟫ * ⟪x, h⟫)) • x
        = (R * (-(α ^ 3 / R ^ 2) * ⟪x, k⟫)) • h + (R * (-(α ^ 3 / R ^ 2) * ⟪x, h⟫)) • k +
            (R * (-(α ^ 3 / R ^ 2) * ⟪k, h⟫) +
              R * (3 * α ^ 5 / R ^ 4 * ⟪x, k⟫ * ⟪x, h⟫)) • x := by
          rw [add_smul]; module
      _ = _ := by
          rw [hcoeff1, hcoeff2, hcoeff3, sub_smul, sub_smul]; module
  have hterm1 : ‖⟪w, k⟫ • (h - ⟪w, h⟫ • w)‖ ≤ ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((abs_real_inner_le_norm w k).trans
      (mul_le_of_le_one_left (norm_nonneg k) hw_le)) (hproj h) (norm_nonneg _) (norm_nonneg k)
  have hterm2 : ‖⟪w, h⟫ • (k - ⟪w, k⟫ • w)‖ ≤ ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm ‖k‖ ‖h‖]
    exact mul_le_mul ((abs_real_inner_le_norm w h).trans
      (mul_le_of_le_one_left (norm_nonneg h) hw_le)) (hproj k) (norm_nonneg _) (norm_nonneg h)
  have hterm3 : ‖(⟪k, h⟫ - ⟪w, k⟫ * ⟪w, h⟫) • w‖ ≤ ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw_le).trans (abs_inner_sub_mul_le hw_le)
  have hR_norm : R * ‖radialCompressionFDeriv2 R x k h‖ ≤ 3 * (‖k‖ * ‖h‖) := by
    set V := ⟪w, k⟫ • (h - ⟪w, h⟫ • w) + ⟪w, h⟫ • (k - ⟪w, k⟫ • w) +
      (⟪k, h⟫ - ⟪w, k⟫ * ⟪w, h⟫) • w
    have hV : ‖V‖ ≤ 3 * (‖k‖ * ‖h‖) := by
      have htri1 := norm_add_le (⟪w, k⟫ • (h - ⟪w, h⟫ • w) + ⟪w, h⟫ • (k - ⟪w, k⟫ • w))
        ((⟪k, h⟫ - ⟪w, k⟫ * ⟪w, h⟫) • w)
      have htri2 := norm_add_le (⟪w, k⟫ • (h - ⟪w, h⟫ • w)) (⟪w, h⟫ • (k - ⟪w, k⟫ • w))
      linarith
    calc R * ‖radialCompressionFDeriv2 R x k h‖
        = ‖R • radialCompressionFDeriv2 R x k h‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      _ = α ^ 2 * ‖V‖ := by
          rw [hdecomp, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg α)]
      _ ≤ 1 * ‖V‖ := by gcongr; nlinarith
      _ ≤ 3 * (‖k‖ * ‖h‖) := by linarith
  rw [show 3 / R * ‖k‖ * ‖h‖ = (3 * (‖k‖ * ‖h‖)) / R by ring, le_div_iff₀ hR, mul_comm]
  exact hR_norm

/-- For `0 < R`, `‖fderiv ℝ (fderiv ℝ (radialCompression R)) x‖ ≤ 3 / R`. -/
theorem norm_fderiv_fderiv_radialCompression_le {R : ℝ} (hR : 0 < R) (x : H) :
    ‖fderiv ℝ (fderiv ℝ (radialCompression R)) x‖ ≤ 3 / R := by
  rw [(hasFDerivAt_fderiv_radialCompression hR x).fderiv]
  exact norm_radialCompressionFDeriv2_le hR x

end RadialCompression

/-! ### 3. Probabilistic zero-chains and measurable progress event extraction -/

section ProbabilisticZeroChain

/-- A stochastic gradient map `g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)` on a
measurable space `(Z, D)` is a probability-`θ` zero-chain (`0 ≤ θ ≤ 1`) if `g` is jointly
measurable, the zero-progress set is `D`-null-measurable with real measure at least `1 - θ`, and
the complement of the one-step progress set has `D`-measure `0`. -/
@[expose] def IsProbabilisticZeroChain {T : ℕ} {Z : Type*} [MeasurableSpace Z] (θ : ℝ)
    (D : Measure Z) (g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)) : Prop :=
  let noStepSet := {z : Z | ∀ y : EuclideanSpace ℝ (Fin T),
    coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧ g y z = g (coordTrunc (coordProg (1 / 4) y) y) z}
  let oneStepSet := {z : Z | ∀ y : EuclideanSpace ℝ (Fin T),
    coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
      g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z}
  0 ≤ θ ∧ θ ≤ 1 ∧ Measurable (Function.uncurry g) ∧
    NullMeasurableSet noStepSet D ∧ 1 - θ ≤ D.real noStepSet ∧ D oneStepSetᶜ = 0

/-- Explicit unfolding formula for `IsProbabilisticZeroChain`. -/
theorem isProbabilisticZeroChain_def {T : ℕ} {Z : Type*} [MeasurableSpace Z] (θ : ℝ)
    (D : Measure Z) (g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)) :
    IsProbabilisticZeroChain θ D g =
      (let noStepSet := {z : Z | ∀ y : EuclideanSpace ℝ (Fin T),
        coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧
          g y z = g (coordTrunc (coordProg (1 / 4) y) y) z}
      let oneStepSet := {z : Z | ∀ y : EuclideanSpace ℝ (Fin T),
        coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
          g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z}
      0 ≤ θ ∧ θ ≤ 1 ∧ Measurable (Function.uncurry g) ∧
        NullMeasurableSet noStepSet D ∧ 1 - θ ≤ D.real noStepSet ∧ D oneStepSetᶜ = 0) :=
  rfl

@[grind =]
theorem isProbabilisticZeroChain_iff {T : ℕ} {Z : Type*} [MeasurableSpace Z] {θ : ℝ}
    {D : Measure Z} {g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)} :
    IsProbabilisticZeroChain θ D g ↔
      0 ≤ θ ∧ θ ≤ 1 ∧ Measurable (Function.uncurry g) ∧
        NullMeasurableSet {z : Z | ∀ y, coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧
          g y z = g (coordTrunc (coordProg (1 / 4) y) y) z} D ∧
        1 - θ ≤ D.real {z : Z | ∀ y, coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧
          g y z = g (coordTrunc (coordProg (1 / 4) y) y) z} ∧
        D {z : Z | ∀ y, coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
          g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z}ᶜ = 0 :=
  Iff.rfl

namespace IsProbabilisticZeroChain

private lemma noStep_trunc_eq {T : ℕ} {Z : Type*}
    {g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)} {z : Z}
    (hz : ∀ y : EuclideanSpace ℝ (Fin T),
      coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧
        g y z = g (coordTrunc (coordProg (1 / 4) y) y) z)
    (k : ℕ) {y : EuclideanSpace ℝ (Fin T)} (hy : coordProg (1 / 4) y ≤ k) :
    coordProg 0 (g y z) ≤ k ∧ g y z = coordTrunc k (g (coordTrunc k y) z) := by
  have hprog : coordProg 0 (g y z) ≤ k := (hz y).1.trans hy
  have hprog_yk : coordProg (1 / 4) (coordTrunc k y) = coordProg (1 / 4) y :=
    coordProg_coordTrunc_eq_of_le (by norm_num) hy
  have hgy_eq : g y z = g (coordTrunc k y) z := by
    calc g y z = g (coordTrunc (coordProg (1 / 4) y) y) z := (hz y).2
      _ = g (coordTrunc (coordProg (1 / 4) (coordTrunc k y)) (coordTrunc k y)) z := by
        rw [coordTrunc_coordTrunc, hprog_yk, min_eq_left hy]
      _ = g (coordTrunc k y) z := (hz (coordTrunc k y)).2.symm
  exact ⟨hprog, by rw [← hgy_eq, coordTrunc_eq_self_of_coordProg_zero_le hprog]⟩

private lemma oneStep_trunc_eq {T : ℕ} {Z : Type*}
    {g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)} {z : Z}
    (hz : ∀ y : EuclideanSpace ℝ (Fin T),
      coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
        g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z)
    (k : ℕ) {y : EuclideanSpace ℝ (Fin T)} (hy : coordProg (1 / 4) y ≤ k) :
    coordProg 0 (g y z) ≤ k + 1 ∧
      g y z = coordTrunc (min T (k + 1)) (g (coordTrunc (min T (k + 1)) y) z) := by
  have hprog1 : coordProg 0 (g y z) ≤ k + 1 := by have h0 := (hz y).1; omega
  refine ⟨hprog1, ?_⟩
  set m : ℕ := min T (k + 1)
  have hprog_m : coordProg 0 (g y z) ≤ m := le_min (coordProg_le 0 (g y z)) hprog1
  have hy_m : coordProg (1 / 4) y ≤ m :=
    le_min (coordProg_le (1 / 4) y) (hy.trans (Nat.le_succ k))
  rcases lt_or_eq_of_le (coordProg_le (1 / 4) y) with hltT | heqT
  · have h1m : 1 + coordProg (1 / 4) y ≤ m := le_min (by omega) (by omega)
    have hprog_ym : coordProg (1 / 4) (coordTrunc m y) = coordProg (1 / 4) y :=
      coordProg_coordTrunc_eq_of_le (by norm_num) hy_m
    have hgy_eq : g y z = g (coordTrunc m y) z := by
      calc g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z := (hz y).2
        _ = g (coordTrunc (1 + coordProg (1 / 4) (coordTrunc m y)) (coordTrunc m y)) z := by
          rw [coordTrunc_coordTrunc, hprog_ym, min_eq_left h1m]
        _ = g (coordTrunc m y) z := (hz (coordTrunc m y)).2.symm
    rw [← hgy_eq, coordTrunc_eq_self_of_coordProg_zero_le hprog_m]
  · have hmT : m = T := min_eq_left (by omega : T ≤ k + 1)
    rw [hmT, coordTrunc_of_ge le_rfl, coordTrunc_of_ge le_rfl]

/-- **Measurable progress and validity event extraction for probabilistic zero-chains.**
Given `hg : IsProbabilisticZeroChain θ D g` on a probability space `(Z, D)`, there exist
measurable events `stepEvent, validEvent : Set Z` such that `D.real stepEvent ≤ θ`,
`D validEventᶜ = 0`, `D.real validEvent = 1`, every `z ∈ validEvent \ stepEvent` belongs to the
zero-step set and preserves prefix truncation at any `k ≥ coordProg (1 / 4) y`, and every
`z ∈ validEvent` belongs to the one-step set and satisfies prefix truncation at `min T (k + 1)`. -/
theorem exists_measurable_progress_event {T : ℕ} {Z : Type*} [MeasurableSpace Z] {θ : ℝ}
    {D : Measure Z} [IsProbabilityMeasure D]
    {g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)}
    (hg : IsProbabilisticZeroChain θ D g) :
    ∃ stepEvent validEvent : Set Z,
      MeasurableSet stepEvent ∧ D.real stepEvent ≤ θ ∧
      MeasurableSet validEvent ∧ D validEventᶜ = 0 ∧ D.real validEvent = 1 ∧
      (∀ z ∈ validEvent \ stepEvent,
        (∀ y, coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧
          g y z = g (coordTrunc (coordProg (1 / 4) y) y) z) ∧
        (∀ k y, coordProg (1 / 4) y ≤ k →
          coordProg 0 (g y z) ≤ k ∧ g y z = coordTrunc k (g (coordTrunc k y) z))) ∧
      (∀ z ∈ validEvent,
        (∀ y, coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
          g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z) ∧
        (∀ k y, coordProg (1 / 4) y ≤ k →
          coordProg 0 (g y z) ≤ k + 1 ∧
            g y z = coordTrunc (min T (k + 1)) (g (coordTrunc (min T (k + 1)) y) z))) := by
  rcases hg with ⟨_, _, _, hnull_no, hprob_no, hzero_one⟩
  let noStepSet := {z : Z | ∀ y : EuclideanSpace ℝ (Fin T),
    coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧ g y z = g (coordTrunc (coordProg (1 / 4) y) y) z}
  let oneStepSet := {z : Z | ∀ y : EuclideanSpace ℝ (Fin T),
    coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
      g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z}
  let stepEvent : Set Z := toMeasurable D noStepSetᶜ
  let validEvent : Set Z := (toMeasurable D oneStepSetᶜ)ᶜ
  have hc0 : D validEventᶜ = 0 := by
    dsimp [validEvent]; rw [compl_compl, measure_toMeasurable, hzero_one]
  refine ⟨stepEvent, validEvent, measurableSet_toMeasurable D noStepSetᶜ, ?_,
    (measurableSet_toMeasurable D oneStepSetᶜ).compl, hc0, ?_, ?_, ?_⟩
  · have hmeas_eq : D.real stepEvent = D.real noStepSetᶜ := by
      simp [stepEvent, Measure.real, measure_toMeasurable]
    have hsum : D.real noStepSet + D.real noStepSetᶜ = 1 := by
      have hunion : D (noStepSet ∪ noStepSetᶜ) = D noStepSet + D noStepSetᶜ :=
        measure_union₀ hnull_no.compl disjoint_compl_right.aedisjoint
      rw [union_compl_self, measure_univ] at hunion
      have h1 := congrArg ENNReal.toReal hunion
      rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top D _) (measure_ne_top D _)] at h1
      exact h1.symm
    linarith
  · have hm_valid : MeasurableSet validEvent := (measurableSet_toMeasurable D oneStepSetᶜ).compl
    have huniv : D validEvent + D validEventᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hm_valid.compl, union_compl_self, measure_univ]
    rw [hc0, add_zero] at huniv; simp [Measure.real, huniv]
  · intro z hz
    have hz_no : z ∈ noStepSet := fun y ↦
      by_contra fun hnot ↦ hz.2 (subset_toMeasurable D noStepSetᶜ fun hall ↦ hnot (hall y))
    exact ⟨hz_no, fun k y hy ↦ noStep_trunc_eq hz_no k hy⟩
  · intro z hz
    have hz_one : z ∈ oneStepSet := fun y ↦
      by_contra fun hnot ↦ hz (subset_toMeasurable D oneStepSetᶜ fun hall ↦ hnot (hall y))
    exact ⟨hz_one, fun k y hy ↦ oneStep_trunc_eq hz_one k hy⟩

/-- Every `IsProbabilisticZeroChain θ D g` on a probability space `(Z, D)` is in particular a
first-order probability-`θ` zero-chain `IsFirstOrderProbZeroChain θ D g`. -/
theorem isFirstOrderProbZeroChain {T : ℕ} {Z : Type*} [MeasurableSpace Z] {θ : ℝ}
    {D : Measure Z} [IsProbabilityMeasure D]
    {g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T)}
    (hg : IsProbabilisticZeroChain θ D g) :
    IsFirstOrderProbZeroChain θ D g := by
  rw [isFirstOrderProbZeroChain_iff_real]
  obtain ⟨stepEvent, validEvent, _, hstep_le, _, hvalid_compl, _, hno, hone⟩ :=
    hg.exists_measurable_progress_event
  intro x
  refine ⟨?_, measure_mono_null (t := validEventᶜ) (fun z hz hv ↦ ?_) hvalid_compl⟩
  · have hsub : {z : Z | zeroChainProg 0 (g x z) = zeroChainProg (1 / 4) x + 1} ⊆
        stepEvent ∪ validEventᶜ := fun z hz ↦ by
      by_cases hv : z ∈ validEvent
      · left; by_contra hs
        have hle := ((hno z ⟨hv, hs⟩).1 x).1
        change progressIndex 0 (g x z) = progressIndex (1 / 4) x + 1 at hz
        change progressIndex 0 (g x z) ≤ progressIndex (1 / 4) x at hle; omega
      · exact Or.inr hv
    have hmu : D {z : Z | zeroChainProg 0 (g x z) = zeroChainProg (1 / 4) x + 1} ≤ D stepEvent := by
      calc D {z : Z | zeroChainProg 0 (g x z) = zeroChainProg (1 / 4) x + 1}
          ≤ D (stepEvent ∪ validEventᶜ) := measure_mono hsub
        _ ≤ D stepEvent + D validEventᶜ := measure_union_le _ _
        _ = D stepEvent := by rw [hvalid_compl, add_zero]
    exact (ENNReal.toReal_mono (measure_ne_top D _) hmu).trans hstep_le
  · have hle := ((hone z hv).1 x).1
    change progressIndex (1 / 4) x + 1 < progressIndex 0 (g x z) at hz
    change progressIndex 0 (g x z) ≤ 1 + progressIndex (1 / 4) x at hle; omega

end IsProbabilisticZeroChain

end ProbabilisticZeroChain

/-! ### 4. Randomized first-order algorithms and oracle rollouts -/

section RandFirstOrderAlg

universe u v

/-- A randomized first-order optimization algorithm on a measurable space `H`: consists of an
internal random seed space `Seed` with probability measure `seedMeasure` and measurable query maps
`step n : Seed → (Fin n → H) → H` producing the next query from the seed and the first `n` oracle
responses. -/
structure RandFirstOrderAlg (H : Type u) [MeasurableSpace H] : Type (max u (v + 1)) where
  /-- Internal random seed carrier. -/
  Seed : Type v
  /-- Measurable space instance on `Seed`. -/
  [measurableSeed : MeasurableSpace Seed]
  /-- Probability distribution of the algorithm's internal random seed. -/
  seedMeasure : Measure Seed
  /-- `seedMeasure` is a probability measure. -/
  [isProbSeed : IsProbabilityMeasure seedMeasure]
  /-- Query selection rule at 0-based step `n`, taking the seed and the first `n` oracle
  responses. -/
  step : ∀ n : ℕ, Seed → (Fin n → H) → H
  /-- Joint measurability of each query rule `step n`. -/
  measurable_step : ∀ n : ℕ, Measurable (fun p : Seed × (Fin n → H) ↦ step n p.1 p.2)

attribute [instance] RandFirstOrderAlg.measurableSeed RandFirstOrderAlg.isProbSeed

/-- 0-indexed query rollout of `alg` interacting with `oracle` on seed `r` and noise `ξ : ℕ → Z`. -/
@[expose] def algQueryZero {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) (n : ℕ) : H :=
  alg.step n r (fun i : Fin n ↦ oracle (algQueryZero alg oracle r ξ i.val) (ξ i.val))
termination_by n

/-- General recurrence for `algQueryZero` at any step `n : ℕ`. -/
theorem algQueryZero_eq {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) (n : ℕ) :
    algQueryZero alg oracle r ξ n =
      alg.step n r (fun i : Fin n ↦ oracle (algQueryZero alg oracle r ξ i.val) (ξ i.val)) := by
  rw [algQueryZero]

@[simp, grind =]
theorem algQueryZero_zero {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) :
    algQueryZero alg oracle r ξ 0 = alg.step 0 r Fin.elim0 := by
  rw [algQueryZero_eq]; congr 1; exact Subsingleton.elim _ _

@[simp, grind =]
theorem algQueryZero_succ {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) (n : ℕ) :
    algQueryZero alg oracle r ξ (n + 1) =
      alg.step (n + 1) r
        (fun i : Fin (n + 1) ↦ oracle (algQueryZero alg oracle r ξ i.val) (ξ i.val)) :=
  algQueryZero_eq alg oracle r ξ (n + 1)

/-- Finite-horizon `N`-query rollout of `alg` interacting with `oracle` on `ξ : Fin N → Z`. -/
@[expose] def algQueryFin {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : Fin N → Z)
    (t : Fin N) : H :=
  alg.step t.val r (fun i : Fin t.val ↦
    oracle (algQueryFin alg oracle r ξ ⟨i.val, i.isLt.trans t.isLt⟩)
      (ξ ⟨i.val, i.isLt.trans t.isLt⟩))
termination_by t.val

/-- General recurrence for `algQueryFin` at step `t : Fin N`. -/
theorem algQueryFin_eq {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : Fin N → Z)
    (t : Fin N) :
    algQueryFin alg oracle r ξ t =
      alg.step t.val r (fun i : Fin t.val ↦
        oracle (algQueryFin alg oracle r ξ ⟨i.val, i.isLt.trans t.isLt⟩)
          (ξ ⟨i.val, i.isLt.trans t.isLt⟩)) := by
  rw [algQueryFin]

@[simp, grind =]
theorem algQueryFin_zero {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : Fin N → Z)
    (hN : 0 < N) :
    algQueryFin alg oracle r ξ ⟨0, hN⟩ = alg.step 0 r Fin.elim0 := by
  rw [algQueryFin_eq]; congr 1; exact Subsingleton.elim _ _

/-- Bridge between finite-horizon `algQueryFin` and 0-indexed `algQueryZero` on restricted draws. -/
theorem algQueryFin_eq_algQueryZero {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) (t : Fin N) :
    algQueryFin alg oracle r (fun i : Fin N ↦ ξ i.val) t = algQueryZero alg oracle r ξ t.val := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [algQueryFin_eq, algQueryZero_eq]
    congr 1; ext i
    exact congrArg (oracle · (ξ i.val)) (ih i.val i.isLt (i.isLt.trans hk))

/-- 1-indexed query rollout $x^{(t)}$ (`t ≥ 1`) of `alg`, defined as
`algQueryZero alg oracle r ξ (t - 1)` so $x^{(1)} = \mathsf{A}^{(1)}(r)$ and
$x^{(t)} = \mathsf{A}^{(t)}(r, g^{(1)}, \dots, g^{(t-1)})$ for all `1 ≤ t`. -/
@[expose] def algQuery {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) (t : ℕ) : H :=
  algQueryZero alg oracle r ξ (t - 1)

/-- Explicit unfolding formula for `algQuery`. -/
theorem algQuery_def {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) (t : ℕ) :
    algQuery alg oracle r ξ t = algQueryZero alg oracle r ξ (t - 1) :=
  rfl

@[simp, grind =]
theorem algQuery_zero {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) :
    algQuery alg oracle r ξ 0 = alg.step 0 r Fin.elim0 := by
  simp [algQuery_def]

@[simp, grind =]
theorem algQuery_one {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) :
    algQuery alg oracle r ξ 1 = alg.step 0 r Fin.elim0 := by
  simp [algQuery_def]

/-- Shift identity `algQuery alg oracle r ξ (n + 1) = algQueryZero alg oracle r ξ n`. -/
theorem algQuery_succ {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) (n : ℕ) :
    algQuery alg oracle r ξ (n + 1) = algQueryZero alg oracle r ξ n := by
  simp [algQuery_def]

/-- Protocol recurrence for 1-indexed queries (`1 ≤ t`): `algQuery alg oracle r ξ t` applies
`alg.step (t - 1)` to `r` and the first `t - 1` oracle responses. -/
theorem algQuery_of_pos {H : Type*} [MeasurableSpace H] {Z : Type*}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (r : alg.Seed) (ξ : ℕ → Z) {t : ℕ}
    (ht : 1 ≤ t) :
    algQuery alg oracle r ξ t =
      alg.step (t - 1) r
        (fun i : Fin (t - 1) ↦ oracle (algQuery alg oracle r ξ (i.val + 1)) (ξ i.val)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [algQuery_succ, Nat.add_sub_cancel, algQueryZero_eq]
  rfl

/-- Parametric measurability of `algQueryZero` when `oracle`, `r`, and `ξ` depend measurably on
`ω : Ω`. -/
theorem measurable_algQueryZero_comp {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Z] (alg : RandFirstOrderAlg H) {oracle : Ω → H → Z → H}
    (horacle : Measurable (fun q : Ω × H × Z ↦ oracle q.1 q.2.1 q.2.2))
    {r : Ω → alg.Seed} (hr : Measurable r) {ξ : Ω → ℕ → Z} (hξ : Measurable ξ) (n : ℕ) :
    Measurable (fun ω : Ω ↦ algQueryZero alg (oracle ω) (r ω) (ξ ω) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfn : (fun ω : Ω ↦ algQueryZero alg (oracle ω) (r ω) (ξ ω) n) = fun ω : Ω ↦
        alg.step n (r ω) (fun i : Fin n ↦
          oracle ω (algQueryZero alg (oracle ω) (r ω) (ξ ω) i.val) (ξ ω i.val)) := by
      ext ω; exact algQueryZero_eq alg (oracle ω) (r ω) (ξ ω) n
    rw [hfn]
    refine (alg.measurable_step n).comp (hr.prodMk (measurable_pi_iff.mpr fun i ↦ ?_))
    exact horacle.comp (measurable_id.prodMk
      ((ih i.val i.isLt).prodMk ((measurable_pi_apply i.val).comp hξ)))

/-- Joint measurability of `algQueryZero` in `(r, ξ) : alg.Seed × (ℕ → Z)`. -/
theorem measurable_algQueryZero {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
    (alg : RandFirstOrderAlg H) {oracle : H → Z → H}
    (horacle : Measurable (Function.uncurry oracle)) (n : ℕ) :
    Measurable (fun p : alg.Seed × (ℕ → Z) ↦ algQueryZero alg oracle p.1 p.2 n) :=
  measurable_algQueryZero_comp alg (horacle.comp measurable_snd) measurable_fst measurable_snd n

end RandFirstOrderAlg

/-! ### 5. Simulated-oracle zero-chain coupling and coin-sum tail bound -/

section ZeroChainCouplingAndTail

/-- Step-indexed simulated finite-horizon rollout of `alg`, where step `s : Fin N` uses
`simOracle s : H → Z → H`. -/
@[expose] def algSimQueryFin {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (simOracle : Fin N → H → Z → H) (r : alg.Seed) (ξ : Fin N → Z)
    (t : Fin N) : H :=
  alg.step t.val r (fun i : Fin t.val ↦
    simOracle ⟨i.val, i.isLt.trans t.isLt⟩
      (algSimQueryFin alg simOracle r ξ ⟨i.val, i.isLt.trans t.isLt⟩)
      (ξ ⟨i.val, i.isLt.trans t.isLt⟩))
termination_by t.val

/-- General recurrence for `algSimQueryFin` at step `t : Fin N`. -/
theorem algSimQueryFin_eq {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (simOracle : Fin N → H → Z → H) (r : alg.Seed) (ξ : Fin N → Z)
    (t : Fin N) :
    algSimQueryFin alg simOracle r ξ t =
      alg.step t.val r (fun i : Fin t.val ↦
        simOracle ⟨i.val, i.isLt.trans t.isLt⟩
          (algSimQueryFin alg simOracle r ξ ⟨i.val, i.isLt.trans t.isLt⟩)
          (ξ ⟨i.val, i.isLt.trans t.isLt⟩)) := by
  rw [algSimQueryFin]

@[simp, grind =]
theorem algSimQueryFin_zero {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (simOracle : Fin N → H → Z → H) (r : alg.Seed) (ξ : Fin N → Z)
    (hN : 0 < N) :
    algSimQueryFin alg simOracle r ξ ⟨0, hN⟩ = alg.step 0 r Fin.elim0 := by
  rw [algSimQueryFin_eq]; congr 1; exact Subsingleton.elim _ _

/-- Parametric measurability of `algSimQueryFin` at step `t : Fin N`. -/
theorem measurable_algSimQueryFin_comp {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Z] {N : ℕ} (alg : RandFirstOrderAlg H)
    {simOracle : Ω → Fin N → H → Z → H}
    (hsim : ∀ s : Fin N, Measurable (fun q : Ω × H × Z ↦ simOracle q.1 s q.2.1 q.2.2))
    {r : Ω → alg.Seed} (hr : Measurable r) {ξ : Ω → Fin N → Z} (hξ : Measurable ξ) (t : Fin N) :
    Measurable (fun ω : Ω ↦ algSimQueryFin alg (simOracle ω) (r ω) (ξ ω) t) := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hfk : (fun ω : Ω ↦ algSimQueryFin alg (simOracle ω) (r ω) (ξ ω) ⟨k, hk⟩) = fun ω : Ω ↦
        alg.step k (r ω) (fun i : Fin k ↦
          simOracle ω ⟨i.val, i.isLt.trans hk⟩
            (algSimQueryFin alg (simOracle ω) (r ω) (ξ ω) ⟨i.val, i.isLt.trans hk⟩)
            (ξ ω ⟨i.val, i.isLt.trans hk⟩)) := by
      ext ω; exact algSimQueryFin_eq alg (simOracle ω) (r ω) (ξ ω) ⟨k, hk⟩
    rw [hfk]
    refine (alg.measurable_step k).comp (hr.prodMk (measurable_pi_iff.mpr fun i ↦ ?_))
    exact (hsim ⟨i.val, i.isLt.trans hk⟩).comp (measurable_id.prodMk
      ((ih i.val i.isLt (i.isLt.trans hk)).prodMk
        ((measurable_pi_apply ⟨i.val, i.isLt.trans hk⟩).comp hξ)))

/-- Trajectory agreement between `algQueryFin` and `algSimQueryFin` when `oracle` agrees with
`simOracle s` along every simulated query preceding `t`. -/
theorem algQueryFin_eq_algSimQueryFin_of_eq {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (oracle : H → Z → H) (simOracle : Fin N → H → Z → H)
    (r : alg.Seed) (ξ : Fin N → Z) (t : Fin N)
    (heq : ∀ s : Fin N, s.val < t.val →
      oracle (algSimQueryFin alg simOracle r ξ s) (ξ s) =
        simOracle s (algSimQueryFin alg simOracle r ξ s) (ξ s)) :
    algQueryFin alg oracle r ξ t = algSimQueryFin alg simOracle r ξ t := by
  suffices ∀ (m : ℕ) (hm : m < N), m ≤ t.val →
      algQueryFin alg oracle r ξ ⟨m, hm⟩ = algSimQueryFin alg simOracle r ξ ⟨m, hm⟩ from
    this t.val t.isLt le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hmt
    rw [algQueryFin_eq, algSimQueryFin_eq]
    congr 1; ext i
    have hi_lt_N : i.val < N := i.isLt.trans hm
    rw [ih i.val i.isLt hi_lt_N (i.isLt.le.trans hmt)]
    exact heq ⟨i.val, hi_lt_N⟩ (i.isLt.trans_le hmt)

/-- Congruence of `algSimQueryFin` at `t` when two simulated oracle families agree on all
preceding steps `s.val < t.val`. -/
theorem algSimQueryFin_congr {H : Type*} [MeasurableSpace H] {Z : Type*} {N : ℕ}
    (alg : RandFirstOrderAlg H) (sim₁ sim₂ : Fin N → H → Z → H) (r : alg.Seed) (ξ : Fin N → Z)
    (t : Fin N)
    (hcongr : ∀ s : Fin N, s.val < t.val → ∀ x : H, sim₁ s x (ξ s) = sim₂ s x (ξ s)) :
    algSimQueryFin alg sim₁ r ξ t = algSimQueryFin alg sim₂ r ξ t := by
  suffices ∀ (m : ℕ) (hm : m < N), m ≤ t.val →
      algSimQueryFin alg sim₁ r ξ ⟨m, hm⟩ = algSimQueryFin alg sim₂ r ξ ⟨m, hm⟩ from
    this t.val t.isLt le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hmt
    rw [algSimQueryFin_eq, algSimQueryFin_eq]
    congr 1; ext i
    have hi_lt_N : i.val < N := i.isLt.trans hm
    rw [ih i.val i.isLt hi_lt_N (i.isLt.le.trans hmt)]
    exact hcongr ⟨i.val, hi_lt_N⟩ (i.isLt.trans_le hmt) _

/-- Parametric measurability of `algQueryFin` as a map `Ω → (Fin N → H)`. -/
theorem measurable_algQueryFin_comp {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Z] {N : ℕ} (alg : RandFirstOrderAlg H) {oracle : Ω → H → Z → H}
    (horacle : Measurable (fun q : Ω × H × Z ↦ oracle q.1 q.2.1 q.2.2))
    {r : Ω → alg.Seed} (hr : Measurable r) {ξ : Ω → Fin N → Z} (hξ : Measurable ξ) :
    Measurable (fun ω : Ω ↦ algQueryFin alg (oracle ω) (r ω) (ξ ω)) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  have heq : (fun ω : Ω ↦ algQueryFin alg (oracle ω) (r ω) (ξ ω) t) =
      fun ω : Ω ↦ algSimQueryFin alg (fun _ ↦ oracle ω) (r ω) (ξ ω) t :=
    funext fun ω ↦ algQueryFin_eq_algSimQueryFin_of_eq alg (oracle ω) _ (r ω) (ξ ω) t
      fun _ _ ↦ rfl
  rw [heq]
  exact measurable_algSimQueryFin_comp alg (fun _ ↦ horacle) hr hξ t

/-- Joint measurability of `algQueryFin` in `(r, ξ) : alg.Seed × (Fin N → Z)`. -/
theorem measurable_algQueryFin {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z] {N : ℕ}
    (alg : RandFirstOrderAlg H) {oracle : H → Z → H}
    (horacle : Measurable (Function.uncurry oracle)) :
    Measurable (fun p : alg.Seed × (Fin N → Z) ↦ algQueryFin alg oracle p.1 p.2) :=
  measurable_algQueryFin_comp alg (horacle.comp measurable_snd) measurable_fst measurable_snd

/-- Joint measurability of the 1-indexed query `algQuery` in `(r, ξ) : alg.Seed × (ℕ → Z)`. -/
theorem measurable_algQuery {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
    (alg : RandFirstOrderAlg H) {oracle : H → Z → H}
    (horacle : Measurable (Function.uncurry oracle)) (t : ℕ) :
    Measurable (fun p : alg.Seed × (ℕ → Z) ↦ algQuery alg oracle p.1 p.2 t) :=
  measurable_algQueryZero alg horacle (t - 1)

/-- Cumulative number of active progress draws in `{0, ..., m - 1}` among `ξ : Fin N → Z` for an
event `B : Set Z`. -/
@[expose] noncomputable def activeCoinCount {Z : Type*} {N : ℕ} (B : Set Z) (ξ : Fin N → Z)
    (m : ℕ) : ℕ :=
  have := Classical.decPred (· ∈ B)
  ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val < m), if ξ s ∈ B then 1 else 0

/-- Explicit unfolding formula for `activeCoinCount`. -/
theorem activeCoinCount_def {Z : Type*} {N : ℕ} (B : Set Z) (ξ : Fin N → Z) (m : ℕ) :
    activeCoinCount B ξ m =
      have := Classical.decPred (· ∈ B)
      ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val < m), if ξ s ∈ B then 1 else 0 :=
  rfl

@[simp, grind =]
theorem activeCoinCount_zero {Z : Type*} {N : ℕ} (B : Set Z) (ξ : Fin N → Z) :
    activeCoinCount B ξ 0 = 0 := by
  classical simp [activeCoinCount_def]

/-- One-step increment of `activeCoinCount` at `s : Fin N`. -/
theorem activeCoinCount_succ_fin {Z : Type*} {N : ℕ} (B : Set Z) (ξ : Fin N → Z) (s : Fin N) :
    activeCoinCount B ξ (s.val + 1) =
      activeCoinCount B ξ s.val +
        (have := Classical.dec (ξ s ∈ B); if ξ s ∈ B then 1 else 0) := by
  classical
  have hfilter : Finset.univ.filter (fun j : Fin N ↦ j.val < s.val + 1) =
      insert s (Finset.univ.filter fun j : Fin N ↦ j.val < s.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hj ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).imp Fin.ext id,
      fun h ↦ h.elim (fun hjs ↦ by subst hjs; omega) (by omega)⟩
  have hnot_mem : s ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < s.val) := by simp
  simp only [activeCoinCount_def]
  convert Finset.sum_insert hnot_mem using 1
  · congr 1
  · omega

/-- Monotonicity of `activeCoinCount B ξ` in the step index. -/
theorem activeCoinCount_mono {Z : Type*} {N : ℕ} (B : Set Z) (ξ : Fin N → Z) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    activeCoinCount B ξ m₁ ≤ activeCoinCount B ξ m₂ := by
  classical
  simp only [activeCoinCount_def]
  refine Finset.sum_le_sum_of_subset fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact hs.trans_le hm

/-- At the full horizon `N`, `activeCoinCount B ξ N` sums the indicators over all `s : Fin N`. -/
theorem activeCoinCount_horizon_eq {Z : Type*} {N : ℕ} (B : Set Z) (ξ : Fin N → Z) :
    activeCoinCount B ξ N =
      have := Classical.decPred (· ∈ B)
      ∑ s : Fin N, if ξ s ∈ B then 1 else 0 := by
  classical
  simp only [activeCoinCount_def]
  have huniv : Finset.univ.filter (fun s : Fin N ↦ s.val < N) = Finset.univ := by ext s; simp
  rw [huniv]

/-- **Simulated-oracle zero-chain trajectory coupling.**
If every draw `ξ s` (`s.val < t.val`) lies in `validEvent` and every simulated query prior to `t`
has coordinate progress `≤ activeCoinCount stepEvent ξ s.val`, then the true rollout `algQueryFin`
coincides with the prefix-truncated simulated rollout `algSimQueryFin` at `t`. -/
theorem algQueryFin_eq_simulated_zeroChain {H Z : Type*} [MeasurableSpace H] {T N : ℕ}
    (alg : RandFirstOrderAlg H) (encode : H → EuclideanSpace ℝ (Fin T))
    (decode : H → EuclideanSpace ℝ (Fin T) → H)
    (g : EuclideanSpace ℝ (Fin T) → Z → EuclideanSpace ℝ (Fin T))
    (stepEvent validEvent : Set Z)
    (hnoStep : ∀ z ∈ validEvent \ stepEvent, ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin T)),
      coordProg (1 / 4) y ≤ k →
        coordProg 0 (g y z) ≤ k ∧ g y z = coordTrunc k (g (coordTrunc k y) z))
    (honeStep : ∀ z ∈ validEvent, ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin T)),
      coordProg (1 / 4) y ≤ k →
        coordProg 0 (g y z) ≤ k + 1 ∧
          g y z = coordTrunc (min T (k + 1)) (g (coordTrunc (min T (k + 1)) y) z))
    (r : alg.Seed) (ξ : Fin N → Z) (t : Fin N)
    (hvalid : ∀ s : Fin N, s.val < t.val → ξ s ∈ validEvent)
    (hprog : ∀ s : Fin N, s.val < t.val →
      coordProg (1 / 4)
        (encode (algSimQueryFin alg
          (fun j x z ↦
            let m := min T (activeCoinCount stepEvent ξ (j.val + 1))
            decode x (coordTrunc m (g (coordTrunc m (encode x)) z))) r ξ s)) ≤
          activeCoinCount stepEvent ξ s.val) :
    algQueryFin alg (fun x z ↦ decode x (g (encode x) z)) r ξ t =
      algSimQueryFin alg
        (fun j x z ↦
          let m := min T (activeCoinCount stepEvent ξ (j.val + 1))
          decode x (coordTrunc m (g (coordTrunc m (encode x)) z))) r ξ t := by
  classical
  refine algQueryFin_eq_algSimQueryFin_of_eq alg _ _ r ξ t fun s hs ↦ ?_
  set xSim := algSimQueryFin alg
    (fun j x z ↦
      let m := min T (activeCoinCount stepEvent ξ (j.val + 1))
      decode x (coordTrunc m (g (coordTrunc m (encode x)) z))) r ξ s
  have hvs : ξ s ∈ validEvent := hvalid s hs
  have hps : coordProg (1 / 4) (encode xSim) ≤ activeCoinCount stepEvent ξ s.val := hprog s hs
  have hinc := activeCoinCount_succ_fin stepEvent ξ s
  by_cases hstep : ξ s ∈ stepEvent
  · have hcnt :
        activeCoinCount stepEvent ξ (s.val + 1) = activeCoinCount stepEvent ξ s.val + 1 := by
      simpa [hstep] using hinc
    have h1 := (honeStep (ξ s) hvs (activeCoinCount stepEvent ξ s.val) (encode xSim) hps).2
    dsimp only; rw [hcnt, ← h1]
  · have hcnt : activeCoinCount stepEvent ξ (s.val + 1) = activeCoinCount stepEvent ξ s.val := by
      simpa [hstep] using hinc
    have hps_min : coordProg (1 / 4) (encode xSim) ≤ min T (activeCoinCount stepEvent ξ s.val) :=
      le_min (coordProg_le _ _) hps
    have h0 := (hnoStep (ξ s) ⟨hvs, hstep⟩
      (min T (activeCoinCount stepEvent ξ s.val)) (encode xSim) hps_min).2
    dsimp only; rw [hcnt, ← h0]

/-- **Exponential-moment tail bound for independent `[0, 1]` indicator coins.**
For any probability measure `D` on `Z`, measurable set `B : Set Z` with `D.real B ≤ q`
(`0 < q ≤ 1`), confidence parameter `δ ∈ (0, 1)`, target count `T : ℕ`, and horizon `N : ℕ`
satisfying `(N : ℝ) ≤ ((T : ℝ) - Real.log (2 / δ)) / (2 * q)`,
`(Measure.pi fun _ : Fin N ↦ D).real {ξ : Fin N → Z | T ≤ ∑ s : Fin N, if ξ s ∈ B then 1 else 0}
  ≤ δ / 2`. -/
theorem measureReal_indicator_sum_ge_le {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {B : Set Z} (hB : MeasurableSet B) {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q ≤ 1) (hDB : D.real B ≤ q) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {T N : ℕ}
    (hN : (N : ℝ) ≤ ((T : ℝ) - Real.log (2 / δ)) / (2 * q)) :
    have := Classical.decPred (· ∈ B)
    (Measure.pi fun _ : Fin N ↦ D).real
      {ξ : Fin N → Z | T ≤ ∑ s : Fin N, if ξ s ∈ B then 1 else 0} ≤ δ / 2 := by
  classical
  have h2q_le2 : 2 * q ≤ 2 := by linarith
  have h2_lt_2δ : 2 < 2 / δ := (lt_div_iff₀ hδ₀).mpr (by nlinarith)
  let μ : Measure (Fin N → Z) := Measure.pi fun _ : Fin N ↦ D
  let E : Set (Fin N → Z) := {ξ : Fin N → Z | T ≤ ∑ s : Fin N, if ξ s ∈ B then 1 else 0}
  have hE_meas : MeasurableSet E := by
    have hsum_meas :
        Measurable (fun ξ : Fin N → Z ↦ ∑ s : Fin N, if ξ s ∈ B then (1 : ℕ) else 0) :=
      Finset.measurable_sum Finset.univ fun s _ ↦
        Measurable.ite (hB.preimage (measurable_pi_apply s)) measurable_const measurable_const
    exact measurableSet_Ici.preimage hsum_meas
  let f : Z → ℝ := fun z ↦ Real.exp (if z ∈ B then (1 : ℝ) else 0)
  have hf_eq : f = fun z ↦ 1 + (Real.exp 1 - 1) * B.indicator (1 : Z → ℝ) z := by
    ext z; by_cases hz : z ∈ B <;> simp [f, hz]
  have hind_int : Integrable (B.indicator (1 : Z → ℝ)) D :=
    (integrable_const (1 : ℝ)).indicator hB
  have hf_int : Integrable f D := by
    rw [hf_eq]; exact (integrable_const 1).add (hind_int.const_mul (Real.exp 1 - 1))
  have hf_mgf : ∫ z, f z ∂D ≤ Real.exp (2 * q) := by
    have hint_eq : ∫ z, f z ∂D = 1 + (Real.exp 1 - 1) * D.real B := by
      rw [hf_eq, integral_add (integrable_const 1) (hind_int.const_mul (Real.exp 1 - 1)),
        integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
        integral_indicator_one hB]
    have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp1_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hDB_nn : 0 ≤ D.real B := measureReal_nonneg
    calc ∫ z, f z ∂D = 1 + (Real.exp 1 - 1) * D.real B := hint_eq
      _ ≤ 1 + 2 * q := by nlinarith
      _ ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q), h2q_le2]
  let G : (Fin N → Z) → ℝ := fun ξ ↦ ∏ s : Fin N, f (ξ s)
  have hG_int : Integrable G μ := Integrable.fintype_prod (fun _ ↦ hf_int)
  have hG_int_le : ∫ ξ, G ξ ∂μ ≤ Real.exp (2 * q * (N : ℝ)) := by
    have hprod : ∫ ξ, G ξ ∂μ = (∫ z, f z ∂D) ^ N := by
      simpa [G, μ] using integral_fintype_prod_eq_pow (ι := Fin N) f (μ := D)
    rw [hprod]
    calc (∫ z, f z ∂D) ^ N ≤ (Real.exp (2 * q)) ^ N :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hf_mgf N
      _ = Real.exp (2 * q * (N : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hind_le_G : E.indicator (fun _ : Fin N → Z ↦ Real.exp (T : ℝ)) ≤ G := fun ξ ↦ by
    by_cases hξ : ξ ∈ E
    · rw [Set.indicator_of_mem hξ]
      have hG_exp : G ξ = Real.exp (∑ s : Fin N, if ξ s ∈ B then (1 : ℝ) else 0) := by
        dsimp [G, f]; rw [← Real.exp_sum]
      rw [hG_exp]
      refine Real.exp_le_exp.mpr ?_
      have hnat : (T : ℝ) ≤ ((∑ s : Fin N, if ξ s ∈ B then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        exact_mod_cast hξ
      simpa [Nat.cast_sum] using hnat
    · rw [Set.indicator_of_notMem hξ]
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hmarkov : Real.exp (T : ℝ) * μ.real E ≤ Real.exp (2 * q * (N : ℝ)) := by
    have hle := integral_mono ((integrable_const (Real.exp (T : ℝ))).indicator hE_meas)
      hG_int hind_le_G
    rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm] at hle
    exact hle.trans hG_int_le
  have h2qN : 2 * q * (N : ℝ) ≤ (T : ℝ) - Real.log (2 / δ) :=
    (le_div_iff₀' (by positivity : 0 < 2 * q)).mp hN
  have hexp_bound : Real.exp (2 * q * (N : ℝ)) ≤ Real.exp (T : ℝ) * (δ / 2) := by
    have h2δ_pos : 0 < 2 / δ := by linarith [h2_lt_2δ]
    calc Real.exp (2 * q * (N : ℝ))
        ≤ Real.exp ((T : ℝ) - Real.log (2 / δ)) := Real.exp_le_exp.mpr h2qN
      _ = Real.exp (T : ℝ) / Real.exp (Real.log (2 / δ)) := Real.exp_sub _ _
      _ = Real.exp (T : ℝ) / (2 / δ) := by rw [Real.exp_log h2δ_pos]
      _ = Real.exp (T : ℝ) * (δ / 2) := by field_simp [hδ₀.ne']
  exact le_of_mul_le_mul_left (hmarkov.trans hexp_bound) (Real.exp_pos (T : ℝ))

end ZeroChainCouplingAndTail

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Nontrivial fair-coin probabilistic zero-chain witness on `EuclideanSpace ℝ (Fin 2)`.**
There exist a probability measure `fairCoin` on `Bool` and a gated stochastic gradient oracle
`g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2)` satisfying
`IsProbabilisticZeroChain (1 / 2) fairCoin g`, failing `IsProbabilisticZeroChain θ fairCoin g` for
every `θ < 1 / 2`, with `g 0 false = 0`, `coordProg 0 (g 0 true) = 1`, and
`coordProg 0 (g (WithLp.toLp 2 ![1, 0]) true) = 2`. -/
private theorem exists_probabilisticZeroChain_witness :
    ∃ (fairCoin : Measure Bool) (_ : IsProbabilityMeasure fairCoin)
      (g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilisticZeroChain (1 / 2) fairCoin g ∧
      (∀ θ : ℝ, θ < 1 / 2 → ¬ IsProbabilisticZeroChain θ fairCoin g) ∧
      g 0 false = 0 ∧
      coordProg 0 (g 0 true) = 1 ∧
      coordProg 0 (g (WithLp.toLp 2 ![1, 0]) true) = 2 := by
  let fairCoin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have hprob : IsProbabilityMeasure fairCoin := by
    refine ⟨?_⟩
    simp only [fairCoin, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let gate : ℝ → ℝ := fun t ↦ max 0 (|t| - 1 / 4)
  let g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun y z ↦
    match z with
    | false => WithLp.toLp 2 ![gate (y 0), 0]
    | true => WithLp.toLp 2 ![1, gate (y 0)]
  have hgate_zero : ∀ {t : ℝ}, |t| ≤ 1 / 4 → gate t = 0 := fun ht ↦ max_eq_left (by linarith)
  have hgate0 : gate 0 = 0 := hgate_zero (by norm_num)
  have hgate_cont : Continuous gate :=
    continuous_const.max ((continuous_abs.comp continuous_id).sub continuous_const)
  have hg_meas : Measurable (Function.uncurry g) := by
    have h0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ gate (p.1 0)) :=
      hgate_cont.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
    have htrue_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
        (WithLp.toLp 2 ![1, gate (p.1 0)] : EuclideanSpace ℝ (Fin 2))) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_const, h0_cont])).measurable
    have hfalse_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
        (WithLp.toLp 2 ![gate (p.1 0), 0] : EuclideanSpace ℝ (Fin 2))) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i; exacts [h0_cont, continuous_const])).measurable
    have huncurry : Function.uncurry g = fun p ↦
        if p.2 = true then WithLp.toLp 2 ![1, gate (p.1 0)]
        else WithLp.toLp 2 ![gate (p.1 0), 0] := by ext ⟨y, z⟩ i; cases z <;> rfl
    rw [huncurry]
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd) htrue_m hfalse_m
  let noStepSet := {z : Bool | ∀ y : EuclideanSpace ℝ (Fin 2),
    coordProg 0 (g y z) ≤ coordProg (1 / 4) y ∧ g y z = g (coordTrunc (coordProg (1 / 4) y) y) z}
  let oneStepSet := {z : Bool | ∀ y : EuclideanSpace ℝ (Fin 2),
    coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
      g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z}
  have hfalse_no : false ∈ noStepSet := fun y ↦ by
    refine ⟨coordProg_le_iff.mpr fun i hi ↦ ?_, ?_⟩
    · fin_cases i
      · have hp0 : coordProg (1 / 4) y ≤ 0 := by omega
        have hy0 : |y 0| ≤ 1 / 4 := abs_le_of_coordProg_le hp0 (i := 0) (by simp)
        change |gate (y 0)| ≤ 0; simp [hgate_zero hy0]
      · simp [g]
    · ext i; fin_cases i
      · rcases Nat.eq_zero_or_pos (coordProg (1 / 4) y) with h0 | hpos
        · have hy0 : |y 0| ≤ 1 / 4 := abs_le_of_coordProg_le h0.le (i := 0) (by simp)
          change gate (y 0) = gate (coordTrunc (coordProg (1 / 4) y) y 0)
          rw [h0, coordTrunc_zero, hgate_zero hy0]; simpa using hgate0.symm
        · change gate (y 0) = gate (coordTrunc (coordProg (1 / 4) y) y 0)
          rw [coordTrunc_apply]; split_ifs with hlt
          · rfl
          · exact absurd hpos hlt
      · simp [g]
  have hprog_true0 : coordProg 0 (g 0 true) = 1 := by
    refine le_antisymm (coordProg_le_iff.mpr fun i hi ↦ ?_) ?_
    · fin_cases i
      · simp at hi
      · change |gate ((0 : EuclideanSpace ℝ (Fin 2)) 0)| ≤ 0; simp [hgate0]
    · have hgt0 : (0 : ℝ) < |g 0 true 0| := by change (0 : ℝ) < |(1 : ℝ)|; norm_num
      exact lt_coordProg_of_lt_abs (i := 0) hgt0
  have hno_eq : noStepSet = {false} := by
    ext z; cases z
    · simp [hfalse_no]
    · simp only [Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
      intro htrue; have h0 := (htrue 0).1
      rw [hprog_true0, coordProg_zero_vec (by norm_num)] at h0; omega
  have hone_eq : oneStepSet = Set.univ := by
    ext z; simp only [Set.mem_univ, iff_true]; intro y; cases z
    · refine ⟨(hfalse_no y).1.trans (Nat.le_add_left _ 1), ?_⟩
      ext i; fin_cases i <;> simp [g, coordTrunc_apply]
    · refine ⟨coordProg_le_iff.mpr fun i hi ↦ ?_, ?_⟩
      · fin_cases i
        · simp at hi
        · have hp0 : coordProg (1 / 4) y = 0 := by omega
          have hy0 : |y 0| ≤ 1 / 4 := abs_le_of_coordProg_le hp0.le (i := 0) (by simp)
          change |gate (y 0)| ≤ 0; simp [hgate_zero hy0]
      · ext i; fin_cases i <;> simp [g, coordTrunc_apply]
  have hfair_false : fairCoin.real {false} = 1 / 2 := by
    have hm : fairCoin {false} = (2 : ℝ≥0∞)⁻¹ := by
      simp [fairCoin, Measure.dirac_apply' _ (measurableSet_singleton false)]
    simp [Measure.real, hm]
  have hzc : IsProbabilisticZeroChain (1 / 2) fairCoin g := by
    rw [isProbabilisticZeroChain_iff]
    refine ⟨by norm_num, by norm_num, hg_meas, ?_, ?_, ?_⟩
    · change NullMeasurableSet noStepSet fairCoin
      rw [hno_eq]; exact (measurableSet_singleton false).nullMeasurableSet
    · change 1 - 1 / 2 ≤ fairCoin.real noStepSet; rw [hno_eq, hfair_false]; norm_num
    · change fairCoin oneStepSetᶜ = 0; rw [hone_eq, Set.compl_univ, measure_empty]
  refine ⟨fairCoin, hprob, g, hzc, ?_, ?_, hprog_true0, ?_⟩
  · intro θ hθ hzc_θ
    have hle : 1 - θ ≤ fairCoin.real noStepSet := hzc_θ.2.2.2.2.1
    rw [hno_eq, hfair_false] at hle; linarith
  · ext i; fin_cases i
    · change gate ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0; simpa using hgate0
    · simp [g]
  · refine le_antisymm (coordProg_le 0 _) ?_
    have hgt : (0 : ℝ) < |g (WithLp.toLp 2 ![1, 0]) true 1| := by
      change (0 : ℝ) < |gate (1 : ℝ)|; simp [gate]; norm_num
    have hlt := lt_coordProg_of_lt_abs (i := 1) hgt; omega

/-- **Instant-progress witness for an unmasked non-zero-chain oracle on `Fin 2`.**
For the unmasked oracle `g y _ = WithLp.toLp 2 ![1, 1]` on `EuclideanSpace ℝ (Fin 2)`, `g` fails
`IsProbabilisticZeroChain θ D g` for every probability measure `D` on `Bool` and `θ : ℝ`, while a
1-step algorithm starting at `0` reaches `coordProg (1 / 4) (algQuery alg g r ξ 2) = 2`. -/
theorem exists_nonZeroChain_instant_progress :
    ∃ (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2)),
      (∀ (D : Measure Bool) [IsProbabilityMeasure D] (θ : ℝ),
        ¬ IsProbabilisticZeroChain θ D g) ∧
      (∀ (r : alg.Seed) (ξ : ℕ → Bool),
        algQuery alg g r ξ 1 = 0 ∧ coordProg (1 / 4) (algQuery alg g r ξ 2) = 2) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ v
  let alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin 2)) :=
    { Seed := PUnit
      seedMeasure := Measure.dirac PUnit.unit
      step := fun n _ hist ↦ match n with
        | 0 => 0
        | m + 1 => hist (0 : Fin (m + 1))
      measurable_step := fun n ↦ by
        cases n with
        | zero => exact measurable_const
        | succ m => exact (measurable_pi_apply (0 : Fin (m + 1))).comp measurable_snd }
  have hprog0_v : coordProg 0 v = 2 := by
    refine le_antisymm (coordProg_le 0 v) ?_
    have hgt0 : (0 : ℝ) < |v 1| := by change (0 : ℝ) < |(1 : ℝ)|; norm_num
    have hlt := lt_coordProg_of_lt_abs (i := 1) hgt0; omega
  have hprog14_v : coordProg (1 / 4) v = 2 := by
    refine le_antisymm (coordProg_le (1 / 4) v) ?_
    have hgt14 : (1 / 4 : ℝ) < |v 1| := by change (1 / 4 : ℝ) < |(1 : ℝ)|; norm_num
    have hlt := lt_coordProg_of_lt_abs (i := 1) hgt14; omega
  refine ⟨alg, g, ?_, ?_⟩
  · intro D _ θ hzc
    have hcompl0 := hzc.2.2.2.2.2
    have hempty :
        {z : Bool | ∀ y : EuclideanSpace ℝ (Fin 2),
          coordProg 0 (g y z) ≤ 1 + coordProg (1 / 4) y ∧
            g y z = g (coordTrunc (1 + coordProg (1 / 4) y) y) z} = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
      have h0 := (hz 0).1
      rw [show g 0 z = v from rfl, hprog0_v, coordProg_zero_vec (by norm_num)] at h0; omega
    rw [hempty, Set.compl_empty, measure_univ] at hcompl0
    exact one_ne_zero hcompl0
  · intro r ξ
    refine ⟨by simp [alg], ?_⟩
    have hq2 : algQuery alg g r ξ (1 + 1) = v := by rw [algQuery_succ, algQueryZero_succ]
    exact hq2 ▸ hprog14_v

end Witnesses

end Optimization
