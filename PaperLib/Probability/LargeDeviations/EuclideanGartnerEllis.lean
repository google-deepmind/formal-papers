module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Compact
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Constructions.PiLp
import TauCeti.Analysis.Normed.Lp.MeasurableSpace

/-!
# Fenchel–Legendre Rate Functions and the Gärtner–Ellis Upper Bound

This module develops the extended-nonnegative Fenchel–Legendre transform `fenchelLegendre Ψ` of a
cumulant-limit functional `Ψ : EuclideanSpace ℝ ι → ℝ` on finite-dimensional Euclidean space,
proves its lower semicontinuity, convexity, nonnegativity and zero-at-origin properties, strict
positivity away from the origin under a local quadratic upper bound, linear coercivity, and good
rate function property (`TauCeti.Probability.IsGoodRateFunction`), and establishes the
Gärtner–Ellis large deviation upper bound on compact sets, closed sets (via exponential tightness,
quadratic ball-tail decay, or finite-everywhere CGF bounds), and continuous pushforwards via
`contractedRate`, under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.fenchelLegendre`, `ProbabilityTheory.fenchelLegendre_def`,
  `ProbabilityTheory.fenchelLegendre_apply`,
  `ProbabilityTheory.ofReal_inner_sub_le_fenchelLegendre`,
  `ProbabilityTheory.fenchelLegendre_le_iff`,
  `ProbabilityTheory.fenchelLegendre_ge_of_nonpos_zero`,
  `ProbabilityTheory.fenchelLegendre_anti`.
- `ProbabilityTheory.lowerSemicontinuous_fenchelLegendre`,
  `ProbabilityTheory.fenchelLegendre_combo_le`,
  `ProbabilityTheory.convexOn_fenchelLegendre`,
  `ProbabilityTheory.fenchelLegendre_zero_of_nonneg`,
  `ProbabilityTheory.fenchelLegendre_pos_of_ne_zero`,
  `ProbabilityTheory.fenchelLegendre_eq_zero_iff`,
  `ProbabilityTheory.exists_linear_le_fenchelLegendre`,
  `ProbabilityTheory.isGoodRateFunction_fenchelLegendre`.
- `ProbabilityTheory.measure_inner_ge_le_exp_sub_cgf`,
  `ProbabilityTheory.limsup_measureReal_inner_ge_le_of_limsup_cgf_le`,
  `ProbabilityTheory.limsup_measureReal_isCompact_le_of_limsup_cgf_le`,
  `ProbabilityTheory.limsup_measureReal_isClosed_le_of_isExponentiallyTight`,
  `ProbabilityTheory.isExponentiallyTight_of_limsup_cgf_le`,
  `ProbabilityTheory.limsup_measureReal_isClosed_le_of_limsup_cgf_le`,
  `ProbabilityTheory.isExponentiallyTight_of_limsup_compl_closedBall_le_quad`,
  `ProbabilityTheory.limsup_measureReal_isClosed_le_of_limsup_compl_closedBall_le_quad`,
  `ProbabilityTheory.limsup_map_isClosed_le_contractedRate_of_isExponentiallyTight`.
- `ProbabilityTheory.fenchelLegendre_quadratic`,
  `ProbabilityTheory.isGoodRateFunction_fenchelLegendre_quadratic`,
  `ProbabilityTheory.limsup_scaledGaussian_finOne_isClosed_le`,
  `ProbabilityTheory.fenchelLegendre_zero_ne_zero_of_neg`,
  `ProbabilityTheory.fenchelLegendre_norm_eq_zero_of_norm_le_one`,
  `ProbabilityTheory.not_pos_fenchelLegendre_norm_at_single_one`.

## References

* Wouter Jongeneel, Daniel Kuhn, Mengmeng Li, *A Large Deviations Perspective on Policy Gradient
  Algorithms*, arXiv:2311.07411 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Fenchel–Legendre Transform on Finite-Dimensional Euclidean Space -/

section FenchelLegendre

variable {ι : Type*} [Fintype ι]

/-- Extended-nonnegative Fenchel–Legendre transform of `Ψ : EuclideanSpace ℝ ι → ℝ`:
`I(x) = ⨆ lam, ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam)`. -/
def fenchelLegendre (Ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ⨆ lam : EuclideanSpace ℝ ι, ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam)

/-- Function-level definitional expansion of `fenchelLegendre`. -/
theorem fenchelLegendre_def (Ψ : EuclideanSpace ℝ ι → ℝ) :
    fenchelLegendre Ψ =
      fun x : EuclideanSpace ℝ ι ↦
        ⨆ lam : EuclideanSpace ℝ ι, ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam) := by
  rfl

@[simp, grind =]
theorem fenchelLegendre_apply (Ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    fenchelLegendre Ψ x =
      ⨆ lam : EuclideanSpace ℝ ι, ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam) := by
  rfl

/-- Fenchel–Young pointwise lower bound
`ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam) ≤ fenchelLegendre Ψ x`. -/
theorem ofReal_inner_sub_le_fenchelLegendre (Ψ : EuclideanSpace ℝ ι → ℝ)
    (lam x : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam) ≤ fenchelLegendre Ψ x := by
  rw [fenchelLegendre_apply]
  exact le_iSup (fun η : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (⟪η, x⟫_ℝ - Ψ η)) lam

/-- Upper-bound characterization of `fenchelLegendre Ψ x`. -/
theorem fenchelLegendre_le_iff {Ψ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {a : ℝ≥0∞} :
    fenchelLegendre Ψ x ≤ a ↔
      ∀ lam : EuclideanSpace ℝ ι, ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam) ≤ a := by
  rw [fenchelLegendre_apply, iSup_le_iff]

/-- Evaluating the supremum at `lam = 0` bounds `fenchelLegendre Ψ x` below by
`ENNReal.ofReal (-Ψ 0)`. -/
theorem fenchelLegendre_ge_of_nonpos_zero (Ψ : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (-Ψ 0) ≤ fenchelLegendre Ψ x := by
  simpa using ofReal_inner_sub_le_fenchelLegendre Ψ 0 x

/-- Antitonicity of `fenchelLegendre` with respect to pointwise dominance in `Ψ`. -/
theorem fenchelLegendre_anti {Ψ₁ Ψ₂ : EuclideanSpace ℝ ι → ℝ}
    (hΨ : ∀ lam : EuclideanSpace ℝ ι, Ψ₁ lam ≤ Ψ₂ lam) (x : EuclideanSpace ℝ ι) :
    fenchelLegendre Ψ₂ x ≤ fenchelLegendre Ψ₁ x := by
  rw [fenchelLegendre_le_iff]
  intro lam
  exact (ENNReal.ofReal_le_ofReal (by linarith [hΨ lam])).trans
    (ofReal_inner_sub_le_fenchelLegendre Ψ₁ lam x)

/-- Lower semicontinuity of `fenchelLegendre Ψ` as a pointwise supremum of continuous maps. -/
theorem lowerSemicontinuous_fenchelLegendre (Ψ : EuclideanSpace ℝ ι → ℝ) :
    LowerSemicontinuous (fenchelLegendre Ψ) := by
  rw [fenchelLegendre_def]
  refine lowerSemicontinuous_iSup fun lam ↦ Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp
    ((continuous_const.inner continuous_id).sub continuous_const)

/-- Convex combination inequality for `fenchelLegendre Ψ` in `ℝ≥0∞` whenever `a + b = 1`
in `ℝ≥0`. -/
theorem fenchelLegendre_combo_le (Ψ : EuclideanSpace ℝ ι → ℝ)
    {x y : EuclideanSpace ℝ ι} {a b : ℝ≥0} (hab : a + b = 1) :
    fenchelLegendre Ψ ((a : ℝ) • x + (b : ℝ) • y) ≤
      (a : ℝ≥0∞) * fenchelLegendre Ψ x + (b : ℝ≥0∞) * fenchelLegendre Ψ y := by
  rw [fenchelLegendre_le_iff]
  intro lam
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsplit : ⟪lam, (a : ℝ) • x + (b : ℝ) • y⟫_ℝ - Ψ lam =
      (a : ℝ) * (⟪lam, x⟫_ℝ - Ψ lam) + (b : ℝ) * (⟪lam, y⟫_ℝ - Ψ lam) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination Ψ lam * habR
  calc ENNReal.ofReal (⟪lam, (a : ℝ) • x + (b : ℝ) • y⟫_ℝ - Ψ lam)
    _ ≤ ENNReal.ofReal ((a : ℝ) * (⟪lam, x⟫_ℝ - Ψ lam)) +
          ENNReal.ofReal ((b : ℝ) * (⟪lam, y⟫_ℝ - Ψ lam)) := hsplit ▸ ENNReal.ofReal_add_le
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (⟪lam, x⟫_ℝ - Ψ lam) +
          (b : ℝ≥0∞) * ENNReal.ofReal (⟪lam, y⟫_ℝ - Ψ lam) := by
        rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ (a : ℝ≥0∞) * fenchelLegendre Ψ x + (b : ℝ≥0∞) * fenchelLegendre Ψ y := by
        gcongr <;> exact ofReal_inner_sub_le_fenchelLegendre Ψ lam _

/-- `fenchelLegendre Ψ` is convex on `EuclideanSpace ℝ ι` over `ℝ≥0`. -/
theorem convexOn_fenchelLegendre (Ψ : EuclideanSpace ℝ ι → ℝ) :
    ConvexOn ℝ≥0 univ (fenchelLegendre Ψ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact fenchelLegendre_combo_le Ψ hab⟩

/-- If `0 ≤ Ψ lam` for every `lam`, then `fenchelLegendre Ψ 0 = 0`. -/
theorem fenchelLegendre_zero_of_nonneg {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hΨ : ∀ lam : EuclideanSpace ℝ ι, 0 ≤ Ψ lam) :
    fenchelLegendre Ψ 0 = 0 := by
  refine le_antisymm ?_ bot_le
  rw [fenchelLegendre_le_iff]
  intro lam
  rw [inner_zero_right, zero_sub, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  linarith [hΨ lam]

/-- If `Ψ` admits a local quadratic upper bound `Ψ lam ≤ C * ‖lam‖ ^ 2` on `‖lam‖ ≤ r` with
`C > 0` and `r > 0`, then `0 < fenchelLegendre Ψ x` for every `x ≠ 0`. -/
theorem fenchelLegendre_pos_of_ne_zero {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hquad : ∃ C > 0, ∃ r > 0, ∀ lam : EuclideanSpace ℝ ι, ‖lam‖ ≤ r → Ψ lam ≤ C * ‖lam‖ ^ 2)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < fenchelLegendre Ψ x := by
  obtain ⟨C, hC, r, hr, hbound⟩ := hquad
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t : ℝ := min (r / ‖x‖) (1 / (2 * C))
  have ht_pos : 0 < t := lt_min (div_pos hr hnx) (by positivity)
  have ht_le_r : t * ‖x‖ ≤ r := by
    calc t * ‖x‖ ≤ (r / ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hnx.le
      _ = r := div_mul_cancel₀ r hnx.ne'
  have ht_le_C : C * t ≤ 1 / 2 := by
    have hle : t ≤ 1 / (2 * C) := min_le_right _ _
    calc C * t ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hle hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  let lam : EuclideanSpace ℝ ι := t • x
  have hnorm_lam : ‖lam‖ = t * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hΨ_lam : Ψ lam ≤ C * (t * ‖x‖) ^ 2 := by
    simpa [hnorm_lam] using hbound lam (hnorm_lam.le.trans ht_le_r)
  have hinner : ⟪lam, x⟫_ℝ = t * ‖x‖ ^ 2 := by
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  have hdiff_pos : 0 < ⟪lam, x⟫_ℝ - Ψ lam := by
    have hnx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
    have h1 : (1 / 2 : ℝ) * t * ‖x‖ ^ 2 ≤ t * ‖x‖ ^ 2 - C * (t * ‖x‖) ^ 2 := by
      have hmul : C * t * (t * ‖x‖ ^ 2) ≤ (1 / 2 : ℝ) * (t * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ht_le_C (by positivity)
      nlinarith
    have h2 : 0 < (1 / 2 : ℝ) * t * ‖x‖ ^ 2 := by positivity
    linarith
  exact (ENNReal.ofReal_pos.mpr hdiff_pos).trans_le (ofReal_inner_sub_le_fenchelLegendre Ψ lam x)

/-- Under global nonnegativity `0 ≤ Ψ` and a local quadratic upper bound near `0`, the origin is
the unique zero of `fenchelLegendre Ψ`. -/
theorem fenchelLegendre_eq_zero_iff {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hΨ : ∀ lam : EuclideanSpace ℝ ι, 0 ≤ Ψ lam)
    (hquad : ∃ C > 0, ∃ r > 0, ∀ lam : EuclideanSpace ℝ ι, ‖lam‖ ≤ r → Ψ lam ≤ C * ‖lam‖ ^ 2)
    {x : EuclideanSpace ℝ ι} :
    fenchelLegendre Ψ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (fenchelLegendre_pos_of_ne_zero hquad hx).ne' h,
    fun h ↦ h ▸ fenchelLegendre_zero_of_nonneg hΨ⟩

private lemma norm_le_sum_abs_coords_fintype (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : ι ↦ |x i|) fun _ _ ↦ abs_nonneg _

/-- **Linear coercivity of `fenchelLegendre Ψ` for finite everywhere `Ψ`.** Every real-valued
functional `Ψ : EuclideanSpace ℝ ι → ℝ` on a finite-dimensional Euclidean space satisfies a global
linear lower bound `ENNReal.ofReal (a * ‖x‖ - b) ≤ fenchelLegendre Ψ x` with `a > 0` and
`b ≥ 0`. -/
theorem exists_linear_le_fenchelLegendre (Ψ : EuclideanSpace ℝ ι → ℝ) :
    ∃ a > 0, ∃ b ≥ 0, ∀ x : EuclideanSpace ℝ ι,
      ENNReal.ofReal (a * ‖x‖ - b) ≤ fenchelLegendre Ψ x := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨1, zero_lt_one, 0, le_rfl, fun x ↦ ?_⟩
    have hx0 : ‖x‖ = 0 := by simp [EuclideanSpace.norm_eq]
    simp [hx0]
  · let f : ι → ℝ := fun i ↦
      |Ψ (EuclideanSpace.single i (1 : ℝ))| + |Ψ (-EuclideanSpace.single i (1 : ℝ))|
    have hf_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ f i := fun i _ ↦ by
      dsimp only [f]; positivity
    let b : ℝ := ∑ i : ι, f i
    have hb : 0 ≤ b := Finset.sum_nonneg hf_nn
    let a : ℝ := ((Fintype.card ι : ℝ) + 1)⁻¹
    have ha : 0 < a := inv_pos.mpr (by positivity)
    refine ⟨a, ha, b, hb, fun x ↦ ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j : ι ↦ |x j|)
      Finset.univ_nonempty
    have hnorm_le : ‖x‖ ≤ ((Fintype.card ι : ℝ) + 1) * |x i| :=
      (norm_le_sum_abs_coords_fintype x).trans <|
        (Finset.sum_le_sum fun j _ ↦ hi j (Finset.mem_univ j)).trans <| by
          simp; nlinarith [abs_nonneg (x i)]
    have ha_le : a * ‖x‖ ≤ |x i| := by
      dsimp only [a]
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card ι : ℝ) + 1)]
      linarith
    have hbd_pos : Ψ (EuclideanSpace.single i (1 : ℝ)) ≤ b :=
      (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (Finset.single_le_sum hf_nn (Finset.mem_univ i)))
    have hbd_neg : Ψ (-EuclideanSpace.single i (1 : ℝ)) ≤ b :=
      (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (Finset.single_le_sum hf_nn (Finset.mem_univ i)))
    rcases le_total 0 (x i) with hxi | hxi
    · refine (ENNReal.ofReal_le_ofReal ?_).trans
        (ofReal_inner_sub_le_fenchelLegendre Ψ (EuclideanSpace.single i (1 : ℝ)) x)
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      rw [abs_of_nonneg hxi] at ha_le
      change a * ‖x‖ - b ≤ x i - Ψ (EuclideanSpace.single i (1 : ℝ))
      linarith
    · refine (ENNReal.ofReal_le_ofReal ?_).trans
        (ofReal_inner_sub_le_fenchelLegendre Ψ (-EuclideanSpace.single i (1 : ℝ)) x)
      rw [inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      rw [abs_of_nonpos hxi] at ha_le
      change a * ‖x‖ - b ≤ -x i - Ψ (-EuclideanSpace.single i (1 : ℝ))
      linarith

/-- **Goodness of `fenchelLegendre Ψ` for finite everywhere `Ψ`.** Because `Ψ` is finite at all
signed coordinate basis vectors `± e_i`, `fenchelLegendre Ψ` has compact sublevel sets on
`EuclideanSpace ℝ ι` and is a good rate function (`IsGoodRateFunction`). -/
theorem isGoodRateFunction_fenchelLegendre (Ψ : EuclideanSpace ℝ ι → ℝ) :
    IsGoodRateFunction (fenchelLegendre Ψ) := by
  obtain ⟨a, ha, b, _, hcoerc⟩ := exists_linear_le_fenchelLegendre Ψ
  refine ⟨lowerSemicontinuous_fenchelLegendre Ψ, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα
  let R : ℝ := ((α : ℝ) + b) / a
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).of_isClosed_subset
    ((lowerSemicontinuous_fenchelLegendre Ψ).isClosed_preimage _) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ ha]
  have hle : ENNReal.ofReal (a * ‖x‖ - b) ≤ ENNReal.ofReal (α : ℝ) := by
    simpa [ENNReal.ofReal_coe_nnreal] using (hcoerc x).trans hx
  linarith [(le_total (a * ‖x‖ - b) 0).elim (·.trans α.coe_nonneg)
    fun _ ↦ (ENNReal.ofReal_le_ofReal_iff α.coe_nonneg).mp hle]

end FenchelLegendre

/-! ### Gärtner–Ellis Compact-Set, Closed-Set, and Contracted Upper Bounds -/

section GartnerEllisUpperBound

variable {ι : Type*} [Fintype ι]

private lemma tendsto_inv_add_one_nnreal_ge :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)

private lemma eventually_pos_inv_add_one_nnreal_ge :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
  Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)

private lemma ereal_inv_nonneg_ge (n : ℕ) :
    (0 : EReal) ≤ (((n + 1 : ℝ≥0))⁻¹ : EReal) := by
  change (0 : EReal) ≤ ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal)
  exact EReal.coe_nonneg.mpr (by positivity)

/-- Non-asymptotic exponential Markov / Chernoff upper bound on a closed half-space
`{x | c ≤ ⟪lam, x⟫_ℝ}` at scale `n + 1`. -/
theorem measure_inner_ge_le_exp_sub_cgf {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {n : ℕ} {lam : EuclideanSpace ℝ ι}
    (hint : Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) μ) (c : ℝ) :
    μ {x | c ≤ ⟪lam, x⟫_ℝ} ≤
      ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c) +
        Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂μ))) := by
  let A : Set (EuclideanSpace ℝ ι) := {x | c ≤ ⟪lam, x⟫_ℝ}
  have hA : MeasurableSet A := (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos_int : 0 < ∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂μ := integral_exp_pos hint
  have hmarkov : ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * c)) * μ A ≤
      ENNReal.ofReal (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂μ) :=
    calc ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * c)) * μ A
      _ = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (((n : ℝ) + 1) * c)) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) ∂μ :=
          setLIntegral_mono' hA fun x hx ↦ by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            rw [inner_smul_left, conj_trivial]
            exact mul_le_mul_of_nonneg_left hx hn.le
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) ∂μ :=
          setLIntegral_le_lintegral A _
      _ = ENNReal.ofReal (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le)).symm
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (exp_pos (((n : ℝ) + 1) * c))).ne'
    ENNReal.ofReal_ne_top]
  refine hmarkov.trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
  have halg : ((n : ℝ) + 1) * c +
      (-((n + 1 : ℝ) * c) + Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂μ)) =
      Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂μ) := by ring
  rw [halg, Real.exp_log hpos_int]

private lemma ereal_mul_log_inner_ge_le {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {n : ℕ} {lam : EuclideanSpace ℝ ι}
    (hint : Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) μ) (c : ℝ) :
    (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ {x | c ≤ ⟪lam, x⟫_ℝ}) ≤
      ((-c + ((n + 1 : ℝ))⁻¹ *
        Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂μ) : ℝ) : EReal) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := ENNReal.log_monotone (measure_inner_ge_le_exp_sub_cgf hint c)
  rw [ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp] at hlog
  refine (mul_le_mul_of_nonneg_left hlog (ereal_inv_nonneg_ge n)).trans_eq ?_
  have hcast : (((n + 1 : ℝ≥0))⁻¹ : EReal) = ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
    change ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) = _
    simp
  rw [hcast, ← EReal.coe_mul]
  congr 1; field_simp [hn.ne']

/-- Helper extracting eventual upper bounds from a real `limsup` inequality. -/
private lemma eventually_cgf_lt_of_limsup_le
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam)
    (lam : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)) <
        Ψ lam + ε :=
  eventually_lt_of_limsup_lt ((hcgf lam).trans_lt (by linarith)) (hbdd lam)

/-- Asymptotic half-space logarithmic upper bound under the Gärtner–Ellis cumulant `limsup`
condition. -/
theorem limsup_measureReal_inner_ge_le_of_limsup_cgf_le
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ (n : ℕ) (lam : EuclideanSpace ℝ ι),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n))
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam)
    (lam : EuclideanSpace ℝ ι) (c : ℝ) :
    limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n {x | c ≤ ⟪lam, x⟫_ℝ}))
      atTop ≤ ((-(c - Ψ lam) : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  have hzc : -(c - Ψ lam) < z := EReal.coe_lt_coe_iff.mp hz
  let ε : ℝ := z - -(c - Ψ lam)
  have hε : 0 < ε := by dsimp only [ε]; linarith
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_cgf_lt_of_limsup_le hbdd hcgf lam hε] with n hn
  refine (ereal_mul_log_inner_ge_le (hint n lam) c).trans ?_
  exact EReal.coe_le_coe_iff.mpr (by dsimp only [ε] at hn; linarith)

/-- **Gärtner–Ellis Compact-Set Upper Bound.** Given probability measures `μ n` on
`EuclideanSpace ℝ ι` whose scaled logarithmic moment generating functions are bounded above and
have `limsup` at most `Ψ lam` for every `lam`, every compact set `K` satisfies the large deviation
upper bound with rate `fenchelLegendre Ψ`. -/
theorem limsup_measureReal_isCompact_le_of_limsup_cgf_le
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ (n : ℕ) (lam : EuclideanSpace ℝ ι),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n))
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n K)) atTop ≤
      -(↑(sInf (fenchelLegendre Ψ '' K)) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzneg
  · exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (ereal_inv_nonneg_ge n)
        (ENNReal.log_le_zero_iff.mpr (prob_le_one (μ := μ n))))).trans (EReal.coe_nonneg.mpr hz0)
  · let α : ℝ := -z
    have hα_pos : 0 < α := neg_pos.mpr hzneg
    have hα_lt : ENNReal.ofReal α < sInf (fenchelLegendre Ψ '' K) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hα_pos.le]
      exact EReal.neg_lt_neg_iff.mp (by simpa [α, EReal.coe_neg] using hz)
    have hex (x : EuclideanSpace ℝ ι) (hx : x ∈ K) :
        ∃ lam : EuclideanSpace ℝ ι, α < ⟪lam, x⟫_ℝ - Ψ lam := by
      have hlt_x : ENNReal.ofReal α < fenchelLegendre Ψ x :=
        hα_lt.trans_le (sInf_le (mem_image_of_mem _ hx))
      rw [fenchelLegendre_apply, lt_iSup_iff] at hlt_x
      obtain ⟨lam, hlt⟩ := hlt_x
      exact ⟨lam, by_contra fun hle ↦ hlt.not_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hle))⟩
    classical
    choose lam hlam_gt using hex
    let U (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
      if hx : x ∈ K then {y | α < ⟪lam x hx, y⟫_ℝ - Ψ (lam x hx)} else ∅
    have hU_open (x : EuclideanSpace ℝ ι) : IsOpen (U x) := by
      dsimp only [U]
      split_ifs
      · exact isOpen_lt continuous_const ((continuous_const.inner continuous_id).sub
          continuous_const)
      · exact isOpen_empty
    obtain ⟨t, htK, ht_fin, ht_cover⟩ := hK.elim_finite_subcover_image (fun x _ ↦ hU_open x)
      fun x hx ↦ mem_biUnion hx
        (by simp only [U, dite_eq_left hx, mem_ofPred_eq]; exact hlam_gt x hx)
    have hbi := limsup_mul_log_measure_biUnion_finset tendsto_inv_add_one_nnreal_ge
      eventually_pos_inv_add_one_nnreal_ge μ ht_fin.toFinset U
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (by simpa using ht_cover)))
        (ereal_inv_nonneg_ge n))).trans
      (hbi.le.trans (Finset.sup_le fun x hx ↦ ?_))
    have hxK : x ∈ K := htK (ht_fin.mem_toFinset.mp hx)
    have hsub : U x ⊆ {y | α + Ψ (lam x hxK) ≤ ⟪lam x hxK, y⟫_ℝ} := fun y hy ↦ by
      simp only [U, dite_eq_left hxK, mem_ofPred_eq] at hy
      change α + Ψ (lam x hxK) ≤ ⟪lam x hxK, y⟫_ℝ
      linarith
    have hsimp : ((-(α + Ψ (lam x hxK) - Ψ (lam x hxK)) : ℝ) : EReal) = (z : EReal) := by
      rw [add_sub_cancel_right]
      simp [α]
    exact (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (ereal_inv_nonneg_ge n))).trans
      (hsimp ▸ limsup_measureReal_inner_ge_le_of_limsup_cgf_le hint hbdd hcgf (lam x hxK) _)

/-- **Gärtner–Ellis Closed-Set Upper Bound under Exponential Tightness.** Combining the
compact-set Gärtner–Ellis upper bound with `IsExponentiallyTight` upgrades the upper bound to
every closed set `F`. -/
theorem limsup_measureReal_isClosed_le_of_isExponentiallyTight
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ (n : ℕ) (lam : EuclideanSpace ℝ ι),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n))
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam)
    (ht : IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ)
    {F : Set (EuclideanSpace ℝ ι)} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n F)) atTop ≤
      -(↑(sInf (fenchelLegendre Ψ '' F)) : EReal) := by
  have hM : ∀ M : ℝ≥0,
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n F)) atTop ≤
        max (-(↑(sInf (fenchelLegendre Ψ '' F)) : EReal)) (-((M : ℝ) : EReal)) := fun M ↦ by
    obtain ⟨K, hK, hKc⟩ := (isExponentiallyTight_def _ _ _).mp ht M
    have hsub : F ⊆ (F ∩ K) ∪ Kᶜ := fun x hx ↦
      (em (x ∈ K)).imp (fun hxK ↦ ⟨hx, hxK⟩) id
    have hinf : sInf (fenchelLegendre Ψ '' F) ≤ sInf (fenchelLegendre Ψ '' (F ∩ K)) :=
      sInf_le_sInf (image_mono inter_subset_left)
    refine ((limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (ereal_inv_nonneg_ge n))).trans_eq
      (limsup_mul_log_measure_union tendsto_inv_add_one_nnreal_ge μ _ _)).trans ?_
    exact (max_le_max
      (limsup_measureReal_isCompact_le_of_limsup_cgf_le hint hbdd hcgf (hK.inter_left hF))
      hKc.le).trans
      (max_le_max (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf))
        le_rfl)
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · have hnonneg : -(↑(sInf (fenchelLegendre Ψ '' F)) : EReal) ≤ 0 := by
      simp [EReal.coe_ennreal_nonneg]
    exact (hM 0).trans ((max_le hnonneg (by simp)).trans (EReal.coe_nonneg.mpr hz0))
  · let M : ℝ≥0 := ⟨-z, by linarith⟩
    have hMz : -((M : ℝ) : EReal) ≤ (z : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; change -(-z) ≤ z; linarith
    exact (hM M).trans (max_le hz.le hMz)

/-- **Exponential tightness from a finite-everywhere CGF `limsup` bound.** Evaluating the
asymptotic half-space bound along all `2 * card ι` signed coordinate basis vectors `± e_i` shows
that `μ` is automatically exponentially tight on `EuclideanSpace ℝ ι`. -/
theorem isExponentiallyTight_of_limsup_cgf_le
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ (n : ℕ) (lam : EuclideanSpace ℝ ι),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n))
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ := by
  classical
  rw [isExponentiallyTight_def]
  intro M
  let f : ι → ℝ := fun i ↦
    |Ψ (EuclideanSpace.single i (1 : ℝ))| + |Ψ (-EuclideanSpace.single i (1 : ℝ))|
  have hf_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ f i := fun i _ ↦ by
    dsimp only [f]; positivity
  let C : ℝ := ∑ i : ι, f i
  have hC_nn : 0 ≤ C := Finset.sum_nonneg hf_nn
  let L : ℝ := (M : ℝ) + 1 + C
  let R : ℝ := (Fintype.card ι : ℝ) * L
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
  let A : ι ⊕ ι → Set (EuclideanSpace ℝ ι)
    | Sum.inl i => {y | L ≤ ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ}
    | Sum.inr i => {y | L ≤ ⟪-EuclideanSpace.single i (1 : ℝ), y⟫_ℝ}
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)ᶜ ⊆
      ⋃ s ∈ (Finset.univ : Finset (ι ⊕ ι)), A s := fun y hy ↦ by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    obtain ⟨i, hi⟩ : ∃ i : ι, L < |y i| := by
      by_contra hall; push Not at hall
      exact hy.not_ge ((norm_le_sum_abs_coords_fintype y).trans
        ((Finset.sum_le_sum fun i _ ↦ hall i).trans_eq (by simp [R])))
    rcases le_total 0 (y i) with hyi | hyi
    · refine mem_biUnion (Finset.mem_univ (Sum.inl i)) ?_
      simp only [A, mem_ofPred_eq, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      rw [abs_of_nonneg hyi] at hi
      exact hi.le
    · refine mem_biUnion (Finset.mem_univ (Sum.inr i)) ?_
      simp only [A, mem_ofPred_eq, inner_neg_left, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul]
      rw [abs_of_nonpos hyi] at hi
      exact hi.le
  have hbi := limsup_mul_log_measure_biUnion_finset tendsto_inv_add_one_nnreal_ge
    eventually_pos_inv_add_one_nnreal_ge μ Finset.univ A
  refine lt_of_le_of_lt ((limsup_le_limsup (Eventually.of_forall fun n ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (ereal_inv_nonneg_ge n))).trans (hbi.le.trans ?_))
    (by
      rw [← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (by linarith) :
        ((-((M : ℝ) + 1) : ℝ) : EReal) < -((M : ℝ) : EReal))
  refine Finset.sup_le fun s _ ↦ ?_
  cases s with
  | inl i =>
    have hbd : Ψ (EuclideanSpace.single i (1 : ℝ)) ≤ C :=
      (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (Finset.single_le_sum hf_nn (Finset.mem_univ i)))
    refine (limsup_measureReal_inner_ge_le_of_limsup_cgf_le hint hbdd hcgf
      (EuclideanSpace.single i (1 : ℝ)) L).trans ?_
    exact EReal.coe_le_coe_iff.mpr (by dsimp only [L]; linarith)
  | inr i =>
    have hbd : Ψ (-EuclideanSpace.single i (1 : ℝ)) ≤ C :=
      (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (Finset.single_le_sum hf_nn (Finset.mem_univ i)))
    refine (limsup_measureReal_inner_ge_le_of_limsup_cgf_le hint hbdd hcgf
      (-EuclideanSpace.single i (1 : ℝ)) L).trans ?_
    exact EReal.coe_le_coe_iff.mpr (by dsimp only [L]; linarith)

/-- **Full Closed-Set Gärtner–Ellis Upper Bound for Finite-Everywhere `Ψ`.** When
`Ψ : EuclideanSpace ℝ ι → ℝ` is finite everywhere, exponential tightness follows automatically
from `isExponentiallyTight_of_limsup_cgf_le`, yielding the closed-set LDP upper bound with no
separate tightness assumption. -/
theorem limsup_measureReal_isClosed_le_of_limsup_cgf_le
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ (n : ℕ) (lam : EuclideanSpace ℝ ι),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n))
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam)
    {F : Set (EuclideanSpace ℝ ι)} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n F)) atTop ≤
      -(↑(sInf (fenchelLegendre Ψ '' F)) : EReal) :=
  limsup_measureReal_isClosed_le_of_isExponentiallyTight hint hbdd hcgf
    (isExponentiallyTight_of_limsup_cgf_le hint hbdd hcgf) hF

/-- **Quadratic ball-tail criterion for exponential tightness.** If outside
`Metric.closedBall 0 R` the scaled logarithmic measure has `limsup` at most
`-ENNReal.ofReal (c * R ^ 2)` for some `c > 0` and all `R > 0`, then `μ` is exponentially tight
at speed `((n + 1 : ℝ≥0))⁻¹`. -/
theorem isExponentiallyTight_of_limsup_compl_closedBall_le_quad
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} {c : ℝ} (hc : 0 < c)
    (htail : ∀ R : ℝ, 0 < R →
      limsup (fun n : ℕ ↦
        (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n (Metric.closedBall 0 R)ᶜ)) atTop ≤
          -(↑(ENNReal.ofReal (c * R ^ 2)) : EReal)) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ := by
  rw [isExponentiallyTight_def]
  intro M
  let R : ℝ := Real.sqrt (((M : ℝ) + 1) / c)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (by positivity) hc)
  have hcR2 : c * R ^ 2 = (M : ℝ) + 1 := by
    dsimp only [R]
    rw [Real.sq_sqrt (div_nonneg (by positivity) hc.le), mul_div_cancel₀ _ hc.ne']
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
  refine (htail R hR_pos).trans_lt ?_
  rw [hcR2, EReal.coe_ennreal_ofReal, max_eq_left (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1),
    ← EReal.coe_neg, ← EReal.coe_neg]
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- **Gärtner–Ellis Closed-Set Upper Bound under Quadratic Ball-Tail Decay.** Specializes
`limsup_measureReal_isClosed_le_of_isExponentiallyTight` when exponential tightness is supplied by
a Gaussian-scale complement bound `-c * R ^ 2` outside closed balls of radius `R`. -/
theorem limsup_measureReal_isClosed_le_of_limsup_compl_closedBall_le_quad
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ (n : ℕ) (lam : EuclideanSpace ℝ ι),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n))
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam)
    {c : ℝ} (hc : 0 < c)
    (htail : ∀ R : ℝ, 0 < R →
      limsup (fun n : ℕ ↦
        (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n (Metric.closedBall 0 R)ᶜ)) atTop ≤
          -(↑(ENNReal.ofReal (c * R ^ 2)) : EReal))
    {F : Set (EuclideanSpace ℝ ι)} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n F)) atTop ≤
      -(↑(sInf (fenchelLegendre Ψ '' F)) : EReal) :=
  limsup_measureReal_isClosed_le_of_isExponentiallyTight hint hbdd hcgf
    (isExponentiallyTight_of_limsup_compl_closedBall_le_quad hc htail) hF

/-- **Contracted Gärtner–Ellis Closed-Set Upper Bound for Continuous Pushforwards.** For any
continuous map `f : EuclideanSpace ℝ ι → Y` into a Hausdorff Borel space `Y`, the pushforward
measures `(μ n).map f` satisfy the closed-set LDP upper bound with the good contracted rate
function `contractedRate f (fenchelLegendre Ψ)`, which is itself a `IsGoodRateFunction` via
`(isGoodRateFunction_fenchelLegendre Ψ).contractedRate hf`. -/
theorem limsup_map_isClosed_le_contractedRate_of_isExponentiallyTight
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ℕ → Measure (EuclideanSpace ℝ ι)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ψ : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ (n : ℕ) (lam : EuclideanSpace ℝ ι),
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n))
    (hbdd : ∀ lam : EuclideanSpace ℝ ι, IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))))
    (hcgf : ∀ lam : EuclideanSpace ℝ ι,
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam)
    (ht : IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ)
    {f : EuclideanSpace ℝ ι → Y} (hf : Continuous f) :
    IsGoodRateFunction (contractedRate f (fenchelLegendre Ψ)) ∧
      ∀ F : Set Y, IsClosed F →
        limsup (fun n : ℕ ↦
          (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((μ n).map f) F)) atTop ≤
            -(↑(sInf (contractedRate f (fenchelLegendre Ψ) '' F)) : EReal) := by
  refine ⟨(isGoodRateFunction_fenchelLegendre Ψ).contractedRate hf, fun F hF ↦ ?_⟩
  have hmeas : ∀ n : ℕ, ((μ n).map f) F = μ n (f ⁻¹' F) :=
    fun n ↦ Measure.map_apply hf.measurable hF.measurableSet
  simp_rw [hmeas, sInf_image, iInf_contractedRate, ← sInf_image]
  exact limsup_measureReal_isClosed_le_of_isExponentiallyTight hint hbdd hcgf ht (hF.preimage hf)

end GartnerEllisUpperBound

/-! ### Non-Vacuity & Hypothesis-Sharpness Witnesses -/

section Witnesses

variable {ι : Type*} [Fintype ι]

/-- **Quadratic Gaussian Witness.** For `σ ≠ 0` and `Ψ(lam) = (σ ^ 2 / 2) * ‖lam‖ ^ 2`, the
Fenchel–Legendre transform equals `ENNReal.ofReal (‖x‖ ^ 2 / (2 * σ ^ 2))` everywhere on
`EuclideanSpace ℝ ι`. -/
theorem fenchelLegendre_quadratic {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    fenchelLegendre (fun lam : EuclideanSpace ℝ ι ↦ (σ ^ 2 / 2) * ‖lam‖ ^ 2) x =
      ENNReal.ofReal (‖x‖ ^ 2 / (2 * σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  refine le_antisymm (fenchelLegendre_le_iff.mpr fun lam ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · have hcs : ⟪lam, x⟫_ℝ ≤ ‖lam‖ * ‖x‖ := real_inner_le_norm lam x
    have hrew : ‖lam‖ * ‖x‖ - (σ ^ 2 / 2) * ‖lam‖ ^ 2 =
        ‖x‖ ^ 2 / (2 * σ ^ 2) - (σ ^ 2 * ‖lam‖ - ‖x‖) ^ 2 / (2 * σ ^ 2) := by
      field_simp [hσ2.ne']; ring
    linarith [div_nonneg (sq_nonneg (σ ^ 2 * ‖lam‖ - ‖x‖)) (by positivity : 0 ≤ 2 * σ ^ 2)]
  · refine (le_of_eq ?_).trans (ofReal_inner_sub_le_fenchelLegendre _ ((σ ^ 2)⁻¹ • x) x)
    congr 1
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hσ2.le)]
    field_simp [hσ2.ne']; ring

/-- The quadratic Gaussian rate function `x ↦ ENNReal.ofReal (‖x‖ ^ 2 / (2 * σ ^ 2))` (`σ ≠ 0`) is
a good rate function on `EuclideanSpace ℝ ι`. -/
theorem isGoodRateFunction_fenchelLegendre_quadratic {σ : ℝ} (hσ : σ ≠ 0) :
    IsGoodRateFunction
      (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (‖x‖ ^ 2 / (2 * σ ^ 2))) :=
  funext (fenchelLegendre_quadratic (ι := ι) hσ) ▸ isGoodRateFunction_fenchelLegendre _

/-- **End-to-End Gärtner–Ellis Witness on Centered Shrinking Gaussians.** Pushing
`gaussianReal 0 (n + 1)⁻¹` forward to `EuclideanSpace ℝ (Fin 1)` satisfies all hypotheses of
`limsup_measureReal_isClosed_le_of_isExponentiallyTight` and yields the exact Gaussian rate
`ENNReal.ofReal (‖x‖ ^ 2 / 2)` on every closed set `F`. -/
theorem limsup_scaledGaussian_finOne_isClosed_le
    {F : Set (EuclideanSpace ℝ (Fin 1))} (hF : IsClosed F) :
    let μ : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) := fun n ↦
      (gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹).map (EuclideanSpace.single (0 : Fin 1))
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) μ ∧
      limsup (fun n : ℕ ↦ (((n + 1 : ℝ≥0))⁻¹ : EReal) * ENNReal.log (μ n F)) atTop ≤
        -(↑(sInf ((fun x : EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (‖x‖ ^ 2 / 2)) '' F)) : EReal) := by
  intro μ
  let hm : Measurable (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    PiLp.measurable_single (0 : Fin 1)
  have : ∀ n, IsProbabilityMeasure (μ n) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let Ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun lam ↦ (1 / 2 : ℝ) * ‖lam‖ ^ 2
  have hinner (n : ℕ) (lam : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
      ⟪((n + 1 : ℝ)) • lam, EuclideanSpace.single (0 : Fin 1) u⟫_ℝ =
        (((n : ℝ) + 1) * lam.ofLp 0) * u := by
    rw [inner_smul_left, conj_trivial, EuclideanSpace.inner_single_right, conj_trivial]; ring
  have hint (n : ℕ) (lam : EuclideanSpace ℝ (Fin 1)) :
      Integrable (fun x ↦ Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ) (μ n) := by
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    have h : Integrable (fun u : ℝ ↦ Real.exp ((((n : ℝ) + 1) * lam.ofLp 0) * u))
        (gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹) := by
      simpa [integrableExpSet] using Set.eq_univ_iff_forall.mp
        (integrableExpSet_id_gaussianReal (μ := 0) (v := ((n + 1 : ℝ≥0))⁻¹))
        (((n : ℝ) + 1) * lam.ofLp 0)
    exact h.congr (ae_of_all _ fun u ↦ by simp [hinner n lam u])
  have hcgf_eq (n : ℕ) (lam : EuclideanSpace ℝ (Fin 1)) :
      ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)) = Ψ lam := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [integral_map hm.aemeasurable (by fun_prop),
      show (∫ u, Real.exp ⟪((n + 1 : ℝ)) • lam, EuclideanSpace.single (0 : Fin 1) u⟫_ℝ
          ∂gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹) =
        mgf id (gaussianReal 0 ((n + 1 : ℝ≥0))⁻¹) (((n : ℝ) + 1) * lam.ofLp 0) by
        simp only [mgf, id_eq, hinner n lam],
      mgf_id_gaussianReal, Real.log_exp]
    dsimp only [Ψ]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    field_simp [hn.ne']; ring
  have hbdd (lam : EuclideanSpace ℝ (Fin 1)) : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n))) := by
    simp_rw [hcgf_eq]; exact isBoundedUnder_const
  have hcgf (lam : EuclideanSpace ℝ (Fin 1)) :
      limsup (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * Real.log (∫ x, Real.exp ⟪((n + 1 : ℝ)) • lam, x⟫_ℝ ∂(μ n)))
        atTop ≤ Ψ lam := by
    simp_rw [hcgf_eq, limsup_const]; exact le_rfl
  have ht := isExponentiallyTight_of_limsup_cgf_le hint hbdd hcgf
  have hrate : fenchelLegendre Ψ =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (‖x‖ ^ 2 / 2) := by
    ext x; simpa [Ψ] using fenchelLegendre_quadratic (σ := 1) one_ne_zero x
  exact ⟨ht, hrate ▸ limsup_measureReal_isClosed_le_of_isExponentiallyTight hint hbdd hcgf ht hF⟩

/-- **Sharpness of `0 ≤ Ψ` in `fenchelLegendre_zero_of_nonneg`.** Whenever `Ψ 0 < 0`, the origin
value `fenchelLegendre Ψ 0` is strictly positive and therefore nonzero. -/
theorem fenchelLegendre_zero_ne_zero_of_neg {Ψ : EuclideanSpace ℝ ι → ℝ} (h0 : Ψ 0 < 0) :
    fenchelLegendre Ψ 0 ≠ 0 :=
  ((ENNReal.ofReal_pos.mpr (neg_pos.mpr h0)).trans_le
    (fenchelLegendre_ge_of_nonpos_zero Ψ 0)).ne'

/-- **Sharpness of the local quadratic upper bound in `fenchelLegendre_pos_of_ne_zero`.** For the
nonnegative sublinear functional `Ψ(lam) = ‖lam‖` on `EuclideanSpace ℝ ι` (which satisfies
`∀ lam, 0 ≤ Ψ lam` and `Ψ 0 = 0`, hence `fenchelLegendre Ψ 0 = 0`, but fails the local quadratic
bound near `0`), `fenchelLegendre Ψ` also vanishes on the entire unit ball `‖x‖ ≤ 1`. -/
theorem fenchelLegendre_norm_eq_zero_of_norm_le_one {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ 1) :
    fenchelLegendre (fun lam : EuclideanSpace ℝ ι ↦ ‖lam‖) x = 0 := by
  refine le_antisymm ?_ bot_le
  rw [fenchelLegendre_le_iff]
  intro lam
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, sub_nonpos]
  calc ⟪lam, x⟫_ℝ ≤ ‖lam‖ * ‖x‖ := real_inner_le_norm lam x
    _ ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg lam)
    _ = ‖lam‖ := mul_one _

/-- Explicit nonzero point `x = EuclideanSpace.single 0 1` in `EuclideanSpace ℝ (Fin 1)` where
`Ψ(lam) = ‖lam‖` satisfies `0 ≤ Ψ` and `Ψ 0 = 0` yet fails `0 < fenchelLegendre Ψ x`. -/
theorem not_pos_fenchelLegendre_norm_at_single_one :
    ¬ 0 < fenchelLegendre (fun lam : EuclideanSpace ℝ (Fin 1) ↦ ‖lam‖)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ≤ 1 := by
    rw [PiLp.norm_single, norm_one]
  rw [fenchelLegendre_norm_eq_zero_of_norm_le_one hnorm]
  exact lt_irrefl 0

end Witnesses

end ProbabilityTheory
