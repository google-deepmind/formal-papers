module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.UnivalentFunctions.LebedevGrunsky
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.StarlikeRadius.ExponentialSubclasses
import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Higher Logarithmic Coefficients, Odd Koebe Function, and Successive Differences

This module develops explicit higher-order formulas, Koebe and odd-Koebe evaluations, and
successive-difference benchmarks for the logarithmic coefficients $\gamma_n(f)$ (`Complex.logCoeff`)
on the normalized analytic class $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`) and the normalized
univalent (*schlicht*) class $\mathcal{S}$ (`Complex.IsSchlicht`) on `Metric.ball (0 : ℂ) 1`:

1. **Third and fourth logarithmic coefficients, single-coefficient bound, and Koebe evaluations**:
   closed-form formulas for `logCoeff f 3` and `logCoeff f 4` in terms of the initial Taylor
   coefficients $a_2, a_3, a_4, a_5$, the sharp first logarithmic coefficient bound
   `‖logCoeff f 1‖ ≤ 1` for $f \in \mathcal{S}$, and exact formulas $\gamma_n(k) = 1 / n$ and
   $\gamma_n(k_\theta) = e^{i n \theta} / n$ ($n \ge 1$) for the Koebe function and its rotations.
2. **Odd Koebe function and odd square-root lift identification**: the odd Koebe function
   `Complex.oddKoebeFun` ($z \mapsto z / (1 - z^2)$) with its univalence, identification with
   `Complex.oddSqrtLift koebeFun` on `Metric.ball (0 : ℂ) 1`, and parity-split logarithmic
   coefficients $\gamma_{2k}(k_{\mathrm{odd}}) = 1 / (2k)$ ($k \ge 1$) and
   $\gamma_{2k+1}(k_{\mathrm{odd}}) = 0$.
3. **Obradović–Tuneski successive logarithmic coefficient difference conjecture**: the canonical
   open conjecture `Complex.LogCoeffDiffConjecture` asserting
   $|\gamma_n(f)| - |\gamma_{n-1}(f)| \le 1 / \sqrt{2n - 1}$ for all $f \in \mathcal{S}$ and
   $n \ge 3$ (Obradović and Tuneski, 2023), its conditional telescoping upper bound for
   $|\gamma_n(f)| - |\gamma_2(f)|$, unconditional verification for the Koebe function ($n \ge 3$)
   and at $n = 4$ for the odd Koebe function, and refutation on the ambient class $\mathcal{A}$
   without univalence via $z \mapsto z + 2 z^4$.

## Main declarations

- `Complex.IsNormalizedAnalytic.logCoeff_three_eq_iteratedDeriv`,
  `Complex.IsNormalizedAnalytic.logCoeff_four`,
  `Complex.IsSchlicht.norm_logCoeff_one_le_one`, `Complex.logCoeff_koebeFun`,
  `Complex.logCoeff_rotatedKoebeFun`
- `Complex.oddKoebeFun`, `Complex.oddKoebeFun_def`, `Complex.oddKoebeFun_apply`,
  `Complex.oddKoebeFun_neg`, `Complex.oddKoebeFun_sq_eq_koebeFun`,
  `Complex.eqOn_oddSqrtLift_koebeFun`, `Complex.isSchlicht_oddKoebeFun`,
  `Complex.logCoeff_oddKoebeFun_two_mul`, `Complex.logCoeff_oddKoebeFun_two_mul_add_one`
- `Complex.LogCoeffDiffConjecture`, `Complex.logCoeffDiffConjecture_def`,
  `Complex.logCoeffDiffConjecture_iff`,
  `Complex.norm_logCoeff_sub_two_le_of_logCoeffDiffConjecture`,
  `Complex.norm_logCoeff_koebeFun_sub_le`,
  `Complex.norm_logCoeff_oddKoebeFun_four_sub_three`,
  `Complex.not_forall_isNormalizedAnalytic_logCoeff_three_sub_two_le`

## References

* Milutin Obradovic, Nikola Tuneski, *On the difference of initial logarithmic coefficients for
  the class of univalent functions*, arXiv:2311.16178 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Higher-order logarithmic coefficient formulas and Koebe evaluations -/

section HigherLogCoeffFormulas

/-- **Third logarithmic coefficient formula.** For every `f ∈ Complex.IsNormalizedAnalytic`,
`logCoeff f 3 = (a₄ - a₂ * a₃ + (1 / 3) * a₂ ^ 3) / 2`, where `aₖ = f⁽ᵏ⁾(0) / k!`. -/
theorem IsNormalizedAnalytic.logCoeff_three_eq_iteratedDeriv
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 3 =
      ((iteratedDeriv 4 f 0 / 24) -
        (iteratedDeriv 2 f 0 / 2) * (iteratedDeriv 3 f 0 / 6) +
        (1 / 3 : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 3) / 2 := by
  rw [hf.logCoeff_three, taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def]
  norm_num [Nat.factorial]
  ring

/-- **Fourth logarithmic coefficient formula.** For every `f ∈ Complex.IsNormalizedAnalytic`,
`logCoeff f 4 = (a₅ - a₂ * a₄ - (1 / 2) * a₃ ^ 2 + a₂ ^ 2 * a₃ - (1 / 4) * a₂ ^ 4) / 2`, where
`aₖ = f⁽ᵏ⁾(0) / k!`. -/
theorem IsNormalizedAnalytic.logCoeff_four {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 4 =
      ((iteratedDeriv 5 f 0 / 120) -
        (iteratedDeriv 2 f 0 / 2) * (iteratedDeriv 4 f 0 / 24) -
        (1 / 2 : ℂ) * (iteratedDeriv 3 f 0 / 6) ^ 2 +
        (iteratedDeriv 2 f 0 / 2) ^ 2 * (iteratedDeriv 3 f 0 / 6) -
        (1 / 4 : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 4) / 2 := by
  rw [PaperLib.Complex.IsNormalizedAnalytic.logCoeff_four_eq_taylorCoeffZero hf,
    taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def]
  norm_num [Nat.factorial]
  ring

/-- **Sharp first logarithmic coefficient bound.** Every `f ∈ Complex.IsSchlicht` satisfies
`‖logCoeff f 1‖ ≤ 1` as an immediate consequence of Bieberbach's bound `|a₂| ≤ 2`. -/
theorem IsSchlicht.norm_logCoeff_one_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 1‖ ≤ 1 := by
  rw [hf.isNormalizedAnalytic.logCoeff_one, norm_div, Complex.norm_ofNat]
  linarith [norm_iteratedDeriv_two_zero_div_two_le_two hf]

private lemma iteratedDeriv_mul_one_sub_inv (c : ℂ) :
    ∀ (m : ℕ) {z : ℂ}, 1 - c * z ≠ 0 →
      iteratedDeriv m (fun w ↦ c * (1 - c * w)⁻¹) z =
        (m.factorial : ℂ) * c ^ (m + 1) * ((1 - c * z) ^ (m + 1))⁻¹
  | 0, _, _ => by simp
  | m + 1, z, hz => by
      have hopen : IsOpen {w : ℂ | 1 - c * w ≠ 0} :=
        isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
      have hev : iteratedDeriv m (fun w ↦ c * (1 - c * w)⁻¹) =ᶠ[𝓝 z]
          fun w ↦ (m.factorial : ℂ) * c ^ (m + 1) * ((1 - c * w) ^ (m + 1))⁻¹ := by
        filter_upwards [hopen.mem_nhds hz] with w hw using iteratedDeriv_mul_one_sub_inv c m hw
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
        simpa using ((hasDerivAt_id' z).const_mul c).const_sub 1
      have hd : HasDerivAt
          (fun w : ℂ ↦ (m.factorial : ℂ) * c ^ (m + 1) * ((1 - c * w) ^ (m + 1))⁻¹)
          (((m + 1).factorial : ℂ) * c ^ (m + 2) * ((1 - c * z) ^ (m + 2))⁻¹) z :=
        (((hlin.pow (m + 1)).inv (pow_ne_zero (m + 1) hz)).const_mul
          ((m.factorial : ℂ) * c ^ (m + 1))).congr_deriv (by
          simp only [Nat.factorial_succ, Nat.cast_mul, Pi.pow_apply, Nat.add_sub_cancel]
          field_simp [hz]
          simp only [pow_succ, pow_zero]
          ring)
      rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]

/-- **Logarithmic coefficients of rotated Koebe functions.** For every `θ : ℝ` and `n ≥ 1`,
`logCoeff (rotatedKoebeFun θ) n = exp (n * θ * I) / n`. -/
theorem logCoeff_rotatedKoebeFun (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    logCoeff (rotatedKoebeFun θ) n = Complex.exp ((n : ℂ) * θ * I) / (n : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set c : ℂ := Complex.exp (θ * I)
  have hsch := isSchlicht_rotatedKoebeFun θ
  have hdslope : ∀ z : ℂ, dslope (rotatedKoebeFun θ) 0 z = ((1 - c * z) ^ 2)⁻¹ := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hsch.isNormalizedAnalytic.dslope_zero]
      simp
    · rw [hsch.isNormalizedAnalytic.dslope_eq_div hz0, rotatedKoebeFun_apply]
      dsimp [c]
      field_simp [hz0]
  have h0_ball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), dslope (rotatedKoebeFun θ) 0 z ∈ Complex.slitPlane :=
    (hsch.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      h0_ball).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds
        (hsch.isNormalizedAnalytic.dslope_zero ▸ Complex.one_mem_slitPlane))
  have hderiv_ev :
      deriv (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope (rotatedKoebeFun θ) 0 z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ c * (1 - c * z)⁻¹ := by
    filter_upwards [h0_ball, hslit_ev] with z hz hqs
    have hcz : 1 - c * z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (by
        dsimp [c]
        simpa [Complex.norm_exp_ofReal_mul_I] using mem_ball_zero_iff.mp hz)).ne_zero
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub 1
    have hq_d : HasDerivAt (dslope (rotatedKoebeFun θ) 0)
        (2 * c * ((1 - c * z) ^ 3)⁻¹) z := by
      rw [funext hdslope]
      exact ((hlin.pow 2).inv (pow_ne_zero 2 hcz)).congr_deriv (by
        simp only [Pi.pow_apply]
        field_simp [hcz]
        ring)
    refine ((((Complex.hasDerivAt_log hqs).comp z hq_d).const_mul (1 / 2 : ℂ)).congr_deriv ?_).deriv
    rw [hdslope]
    field_simp [hcz]
  rw [logCoeff_def, iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m,
    iteratedDeriv_mul_one_sub_inv c m (by simp)]
  have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : c ^ (m + 1) = Complex.exp (((m + 1 : ℕ) : ℂ) * θ * I) := by
    dsimp [c]
    rw [← exp_natCast_mul]
    congr 1
    ring
  simp only [mul_zero, sub_zero, one_pow, inv_one, mul_one, hexp, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hm_fac, hm1]

/-- **Logarithmic coefficients of the Koebe function.** For every `n ≥ 1`,
`logCoeff koebeFun n = 1 / n`. -/
theorem logCoeff_koebeFun {n : ℕ} (hn : 1 ≤ n) :
    logCoeff koebeFun n = 1 / (n : ℂ) := by
  have heq : koebeFun = rotatedKoebeFun 0 := funext fun z ↦ (rotatedKoebeFun_zero z).symm
  rw [heq, logCoeff_rotatedKoebeFun 0 hn]
  simp

end HigherLogCoeffFormulas

/-! ### Odd Koebe function and identification with `oddSqrtLift koebeFun` -/

section OddKoebe

/-- The odd Koebe function $k_{\mathrm{odd}}(z) = z / (1 - z^2)$ on `ℂ`. -/
noncomputable def oddKoebeFun (z : ℂ) : ℂ := z / (1 - z ^ 2)

/-- Definitional formula for `Complex.oddKoebeFun` as a function `ℂ → ℂ`. -/
theorem oddKoebeFun_def : oddKoebeFun = fun z : ℂ ↦ z / (1 - z ^ 2) := by rfl

/-- Pointwise evaluation formula `oddKoebeFun z = z / (1 - z ^ 2)`. -/
@[simp, grind =]
theorem oddKoebeFun_apply (z : ℂ) : oddKoebeFun z = z / (1 - z ^ 2) := by rfl

/-- `Complex.oddKoebeFun` is an odd function on all of `ℂ`. -/
theorem oddKoebeFun_neg (z : ℂ) : oddKoebeFun (-z) = -oddKoebeFun z := by
  simp [neg_div]

/-- Global squaring relation `(oddKoebeFun z) ^ 2 = koebeFun (z ^ 2)` for all `z : ℂ`. -/
theorem oddKoebeFun_sq_eq_koebeFun (z : ℂ) : oddKoebeFun z ^ 2 = koebeFun (z ^ 2) := by
  simp [div_pow]

private lemma hasDerivAt_oddKoebeFun {z : ℂ} (hz : 1 - z ^ 2 ≠ 0) :
    HasDerivAt oddKoebeFun ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) z := by
  rw [oddKoebeFun_def]
  have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z ^ (2 - 1))) z :=
    (hasDerivAt_pow 2 z).const_sub 1
  exact ((hasDerivAt_id' z).div hd_den hz).congr_deriv (by push_cast; field_simp [hz]; ring)

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero)).ne_zero

/-- On `Metric.ball (0 : ℂ) 1`, the canonical odd square-root lift `oddSqrtLift koebeFun` agrees
with `oddKoebeFun`. -/
theorem eqOn_oddSqrtLift_koebeFun :
    Set.EqOn (oddSqrtLift koebeFun) oddKoebeFun (Metric.ball 0 1) := by
  refine (isSchlicht_koebeFun.oddSqrtLift_eq_of_sq
    (fun z hz ↦ (hasDerivAt_oddKoebeFun
      (one_sub_sq_ne_zero_of_mem_ball hz)).differentiableAt.differentiableWithinAt)
    ?_ fun z _ ↦ oddKoebeFun_sq_eq_koebeFun z).symm
  simpa using (hasDerivAt_oddKoebeFun (by norm_num : (1 : ℂ) - 0 ^ 2 ≠ 0)).deriv

/-- The odd Koebe function $z \mapsto z / (1 - z^2)$ belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_oddKoebeFun : IsSchlicht oddKoebeFun :=
  isSchlicht_koebeFun.isSchlicht_oddSqrtLift.congr eqOn_oddSqrtLift_koebeFun

private lemma logCoeff_oddKoebeFun_succ (m : ℕ) :
    logCoeff oddKoebeFun (m + 1) =
      (1 + (-1 : ℂ) ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℂ)) := by
  have hsch := isSchlicht_oddKoebeFun
  have hdslope : ∀ z : ℂ, dslope oddKoebeFun 0 z = (1 - z ^ 2)⁻¹ := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hsch.isNormalizedAnalytic.dslope_zero]
      simp
    · rw [hsch.isNormalizedAnalytic.dslope_eq_div hz0, oddKoebeFun_apply]
      field_simp [hz0]
  have h0_ball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), dslope oddKoebeFun 0 z ∈ Complex.slitPlane :=
    (hsch.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      h0_ball).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds
        (hsch.isNormalizedAnalytic.dslope_zero ▸ Complex.one_mem_slitPlane))
  let f₁ : ℂ → ℂ := fun z ↦ (1 : ℂ) * (1 - (1 : ℂ) * z)⁻¹
  let f₂ : ℂ → ℂ := fun z ↦ (-1 : ℂ) * (1 - (-1 : ℂ) * z)⁻¹
  have hderiv_ev :
      deriv (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope oddKoebeFun 0 z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (1 / 2 : ℂ) * (f₁ z + f₂ z) := by
    filter_upwards [h0_ball, hslit_ev] with z hz hqs
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz1 : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz_lt).ne_zero
    have hz2 : 1 + z ≠ 0 := by
      rw [show (1 : ℂ) + z = 1 - (-z) by ring]
      exact (isUnit_one_sub_of_norm_lt_one (by simpa using hz_lt)).ne_zero
    have hzsq : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
    have hq_d : HasDerivAt (dslope oddKoebeFun 0) (2 * z * ((1 - z ^ 2) ^ 2)⁻¹) z := by
      rw [funext hdslope]
      exact (((hasDerivAt_pow 2 z).const_sub 1).inv hzsq).congr_deriv
        (by push_cast; field_simp [hzsq])
    refine ((((Complex.hasDerivAt_log hqs).comp z hq_d).const_mul (1 / 2 : ℂ)).congr_deriv ?_).deriv
    rw [hdslope]
    dsimp only [f₁, f₂]
    simp only [one_mul, neg_one_mul, sub_neg_eq_add]
    field_simp [hz1, hz2, hzsq]
    ring
  have han1 : ContDiffAt ℂ m f₁ 0 :=
    ((differentiableOn_const (1 : ℂ)).mul
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const (1 : ℂ)).mul differentiableOn_id) |>.inv
        fun _ hw ↦ hw) |>.analyticAt
      ((isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds
        (by simp))).contDiffAt.of_le le_top
  have han2 : ContDiffAt ℂ m f₂ 0 :=
    ((differentiableOn_const (-1 : ℂ)).mul
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const (-1 : ℂ)).mul differentiableOn_id) |>.inv
        fun _ hw ↦ hw) |>.analyticAt
      ((isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds
        (by simp))).contDiffAt.of_le le_top
  rw [logCoeff_def, iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m,
    iteratedDeriv_const_mul (1 / 2 : ℂ) (han1.add han2),
    show (fun x ↦ f₁ x + f₂ x) = f₁ + f₂ from rfl, iteratedDeriv_add han1 han2,
    iteratedDeriv_mul_one_sub_inv 1 m (by simp),
    iteratedDeriv_mul_one_sub_inv (-1) m (by simp)]
  have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mul_zero, sub_zero, one_pow, inv_one, mul_one, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hm_fac, hm1]

/-- **Even logarithmic coefficients of the odd Koebe function.** For every `k ≥ 1`,
`logCoeff oddKoebeFun (2 * k) = 1 / (2 * k)`. -/
theorem logCoeff_oddKoebeFun_two_mul {k : ℕ} (hk : 1 ≤ k) :
    logCoeff oddKoebeFun (2 * k) = 1 / (2 * (k : ℂ)) := by
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  rw [h2k, logCoeff_oddKoebeFun_succ, ← h2k]
  have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hpow]
  push_cast
  field_simp [hk0]
  ring

/-- **Odd logarithmic coefficients of the odd Koebe function.** Every odd logarithmic coefficient
`logCoeff oddKoebeFun (2 * k + 1)` vanishes. -/
theorem logCoeff_oddKoebeFun_two_mul_add_one (k : ℕ) :
    logCoeff oddKoebeFun (2 * k + 1) = 0 := by
  rw [logCoeff_oddKoebeFun_succ]
  have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [hpow]
  simp

end OddKoebe

/-! ### Obradović–Tuneski successive logarithmic coefficient difference conjecture -/

section LogCoeffDiffConjecture

/-- **Obradović–Tuneski successive logarithmic coefficient difference conjecture.** Asserts that
every normalized schlicht function $f \in \mathcal{S}$ (`Complex.IsSchlicht`) satisfies
$|\gamma_n(f)| - |\gamma_{n-1}(f)| \le 1 / \sqrt{2n - 1}$ for all $n \ge 3$.

Reference: Milutin Obradović and Nikola Tuneski, *On the difference of initial logarithmic
coefficients for the class of univalent functions* (2023). -/
def LogCoeffDiffConjecture : Prop :=
  ∀ ⦃f : ℂ → ℂ⦄, IsSchlicht f → ∀ ⦃n : ℕ⦄, 3 ≤ n →
    ‖logCoeff f n‖ - ‖logCoeff f (n - 1)‖ ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1)

/-- Definitional formula for `Complex.LogCoeffDiffConjecture`. -/
theorem logCoeffDiffConjecture_def :
    LogCoeffDiffConjecture =
      ∀ ⦃f : ℂ → ℂ⦄, IsSchlicht f → ∀ ⦃n : ℕ⦄, 3 ≤ n →
        ‖logCoeff f n‖ - ‖logCoeff f (n - 1)‖ ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1) := by
  rfl

/-- Definitional characterization of `Complex.LogCoeffDiffConjecture`. -/
@[simp, grind =]
theorem logCoeffDiffConjecture_iff :
    LogCoeffDiffConjecture ↔
      ∀ ⦃f : ℂ → ℂ⦄, IsSchlicht f → ∀ ⦃n : ℕ⦄, 3 ≤ n →
        ‖logCoeff f n‖ - ‖logCoeff f (n - 1)‖ ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1) :=
  Iff.rfl

/-- **Telescoping corollary of `Complex.LogCoeffDiffConjecture`.** Assuming
`LogCoeffDiffConjecture`, every `f ∈ Complex.IsSchlicht` and `n ≥ 2` satisfy
`‖logCoeff f n‖ - ‖logCoeff f 2‖ ≤ ∑ k ∈ Finset.Icc 3 n, 1 / Real.sqrt (2 * k - 1)`. -/
theorem norm_logCoeff_sub_two_le_of_logCoeffDiffConjecture
    (hConj : LogCoeffDiffConjecture) {f : ℂ → ℂ} (hf : IsSchlicht f) {n : ℕ} (hn : 2 ≤ n) :
    ‖logCoeff f n‖ - ‖logCoeff f 2‖ ≤
      ∑ k ∈ Finset.Icc 3 n, 1 / Real.sqrt (2 * (k : ℝ) - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep := hConj hf (n := 2 + d + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      rw [show 2 + (d + 1) = 2 + d + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 3 ≤ 2 + d + 1)]
      linarith [ih (by omega)]

/-- **Koebe benchmark for the Obradović–Tuneski difference bound.** For the Koebe function and
every `n ≥ 3`, `‖logCoeff koebeFun n‖ - ‖logCoeff koebeFun (n - 1)‖ ≤ 1 / Real.sqrt (2 * n - 1)`. -/
theorem norm_logCoeff_koebeFun_sub_le {n : ℕ} (hn : 3 ≤ n) :
    ‖logCoeff koebeFun n‖ - ‖logCoeff koebeFun (n - 1)‖ ≤
      1 / Real.sqrt (2 * (n : ℝ) - 1) := by
  rw [logCoeff_koebeFun (by omega), logCoeff_koebeFun (by omega)]
  simp only [norm_div, norm_one, Complex.norm_natCast]
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_cast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hdec : (1 : ℝ) / (n : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hn1_pos hle_cast
  have hrhs_nonneg : (0 : ℝ) ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1) := by positivity
  linarith

/-- **Odd-Koebe benchmark at `n = 4`.** For `oddKoebeFun`,
`‖logCoeff oddKoebeFun 4‖ - ‖logCoeff oddKoebeFun 3‖ = 1 / 4 < 1 / Real.sqrt 7`, exhibiting a
strictly positive successive difference within `Complex.IsSchlicht`. -/
theorem norm_logCoeff_oddKoebeFun_four_sub_three :
    ‖logCoeff oddKoebeFun 4‖ - ‖logCoeff oddKoebeFun 3‖ = 1 / 4 ∧
      (1 / 4 : ℝ) < 1 / Real.sqrt 7 := by
  constructor
  · have h4 : logCoeff oddKoebeFun (2 * 2) = 1 / (2 * ((2 : ℕ) : ℂ)) :=
      logCoeff_oddKoebeFun_two_mul (by norm_num)
    have h3 : logCoeff oddKoebeFun (2 * 1 + 1) = 0 := logCoeff_oddKoebeFun_two_mul_add_one 1
    norm_num at h4 h3
    rw [h4, h3]
    norm_num
  · have hsqrt_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_lt : Real.sqrt 7 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt

/-- **Failure of the successive logarithmic difference bound on $\mathcal{A}$ without univalence.**
The polynomial $f(z) = z + 2 z^4 \in \mathcal{A}$ satisfies
`‖logCoeff f 3‖ - ‖logCoeff f 2‖ = 1 > 1 / Real.sqrt 5`, showing that `IsSchlicht` cannot be
weakened to `IsNormalizedAnalytic`. -/
theorem not_forall_isNormalizedAnalytic_logCoeff_three_sub_two_le :
    ¬ ∀ f : ℂ → ℂ, IsNormalizedAnalytic f →
      ‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤ 1 / Real.sqrt 5 := by
  intro hall
  let f : ℂ → ℂ := fun z ↦ z + 2 * z ^ 4
  have hd1 : ∀ z : ℂ, HasDerivAt f (1 + 8 * z ^ 3) z := fun z ↦
    ((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 4 z).const_mul 2)).congr_deriv
      (by push_cast; ring)
  have hf1_eq : deriv f = fun z : ℂ ↦ 1 + 8 * z ^ 3 := funext fun z ↦ (hd1 z).deriv
  have hd2 : ∀ z : ℂ, HasDerivAt (deriv f) (24 * z ^ 2) z := fun z ↦ by
    rw [hf1_eq]
    exact ((hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_pow 3 z).const_mul 8)).congr_deriv
      (by push_cast; ring)
  have hf2_eq : deriv (deriv f) = fun z : ℂ ↦ 24 * z ^ 2 := funext fun z ↦ (hd2 z).deriv
  have hd3 : ∀ z : ℂ, HasDerivAt (deriv (deriv f)) (48 * z) z := fun z ↦ by
    rw [hf2_eq]
    exact ((hasDerivAt_pow 2 z).const_mul 24).congr_deriv (by push_cast; ring)
  have hf3_eq : deriv (deriv (deriv f)) = fun z : ℂ ↦ 48 * z := funext fun z ↦ (hd3 z).deriv
  have hd4 : HasDerivAt (deriv (deriv (deriv f))) 48 0 := by
    rw [hf3_eq]
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (48 : ℂ)
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z _ ↦ (hd1 z).differentiableAt.differentiableWithinAt, by simp [f],
        by rw [hf1_eq]; norm_num⟩
  have hid2 : iteratedDeriv 2 f 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf2_eq]
    norm_num
  have hid3 : iteratedDeriv 3 f 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hf3_eq]
    norm_num
  have hid4 : iteratedDeriv 4 f 0 = 48 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd4.deriv]
  have hle := hall f hf_norm
  rw [hf_norm.logCoeff_three_eq_iteratedDeriv, hf_norm.logCoeff_two, hid2, hid3, hid4] at hle
  norm_num at hle
  have hgt : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hlt : (Real.sqrt 5)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one (zero_lt_one.trans hgt)).mpr hgt
  linarith

end LogCoeffDiffConjecture

end Complex
