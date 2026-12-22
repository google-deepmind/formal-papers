module

public import TauCeti.Dynamics.Flow.OfLipschitz
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor

/-!
# One-Step Numerical Flows, Runge–Kutta Tableaus, and Strong Stability Preservation
Banach-space convergence, implicit stage solvability, classical order conditions, and strong
stability preservation for one-step time integrators and Runge–Kutta schemes.

## Main declarations
- `oneStepIncrement`, `localTruncationDefect`, `HasLipschitzIncrement`, `gronwallEnvelope`,
  `PaperLib.NumericalAnalysis.pow_one_add_mul_le_exp`,
  `PaperLib.NumericalAnalysis.mul_geom_sum_le_gronwallEnvelope`,
  `norm_iterate_sub_le_geom_sum`, `norm_iterate_sub_le_gronwallEnvelope`,
  `norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope`.
- `ButcherTableau`, `ButcherTableau.IsNodeConsistent`, `ButcherTableau.IsExplicit`,
  `ButcherTableau.IsDiagonallyImplicit`, `ButcherTableau.rowSumNorm`, `ButcherTableau.weightNorm`,
  `ButcherTableau.stageMap`, `ButcherTableau.stageOut`, `ButcherTableau.IsStageSolution`,
  `ButcherTableau.contractingWith_stageMap`, `ButcherTableau.stages`,
  `ButcherTableau.rkIncrement`, `ButcherTableau.rkStep`.
- `ButcherTableau.IsOrderOne`, `ButcherTableau.IsOrderTwo`, `ButcherTableau.IsOrderThree`,
  `forwardEulerTableau`, `implicitMidpointTableau`, `backwardEulerTableau`, `shuOsherRK3Tableau`,
  `norm_implicitMidpoint_local_error_le_of_stage_eq`,
  `norm_implicitMidpoint_stages_local_error_le`.
- `forwardEulerStep`, `shuOsherStages`, `gottlieb_shu_osher_ssp`, `shuOsherRK3Alpha`,
  `shuOsherRK3Beta`, `shuOsherRK3_strong_stability`, `shuOsherRK3Tableau_isStageSolution`,
  `shuOsherStages_three_eq_stageOut`.

## References

* Samala Rathan, Biswarup Biswas, *Arc length based WENO scheme for Hamilton-Jacobi Equations*,
  arXiv:1909.13263 (2019) (source licensed under CC BY 4.0).
-/

public section

/-! ### One-Step Numerical Flows and Ladyzhenskaya–Discrete Grönwall -/
section OneStepAlgebraic
variable {E : Type*} [AddCommGroup E]
/-- The local truncation defect `d_h(y) = Φ_h(y) - φ_h(y)` of `Φ` relative to `φ`. -/
@[expose] def localTruncationDefect (Φ φ : ℝ → E → E) (h : ℝ) (y : E) : E := Φ h y - φ h y

/-- Definitional unfolding of `localTruncationDefect`. -/
lemma localTruncationDefect_def (Φ φ : ℝ → E → E) :
    localTruncationDefect Φ φ = fun h y ↦ Φ h y - φ h y := rfl

/-- Evaluation formula for `localTruncationDefect`. -/
@[simp, grind =] lemma localTruncationDefect_apply (Φ φ : ℝ → E → E) (h : ℝ) (y : E) :
    localTruncationDefect Φ φ h y = Φ h y - φ h y := rfl
section Module
variable [Module ℝ E]
/-- Increment map `Ψ_h(y) = h⁻¹ • (Φ h y - y)` for `h ≠ 0`, and `0` at `h = 0`. -/
@[expose] noncomputable def oneStepIncrement (Φ : ℝ → E → E) (h : ℝ) (y : E) : E :=
  if h = 0 then 0 else h⁻¹ • (Φ h y - y)

/-- Definitional unfolding of `oneStepIncrement`. -/
lemma oneStepIncrement_def (Φ : ℝ → E → E) (h : ℝ) (y : E) :
    oneStepIncrement Φ h y = if h = 0 then 0 else h⁻¹ • (Φ h y - y) := rfl

/-- Totalized value of `oneStepIncrement` at step size `h = 0`. -/
@[simp, grind =] lemma oneStepIncrement_zero (Φ : ℝ → E → E) (y : E) :
    oneStepIncrement Φ 0 y = 0 := by simp [oneStepIncrement]

/-- Evaluation of `oneStepIncrement` at nonzero step size `h ≠ 0`. -/
@[simp, grind =] lemma oneStepIncrement_of_ne_zero (Φ : ℝ → E → E) {h : ℝ} (hh : h ≠ 0) (y : E) :
    oneStepIncrement Φ h y = h⁻¹ • (Φ h y - y) := by simp [oneStepIncrement, hh]

/-- For `h ≠ 0`, a one-step map reconstructs via `Φ h y = y + h • oneStepIncrement Φ h y`. -/
theorem eq_add_smul_oneStepIncrement (Φ : ℝ → E → E) {h : ℝ} (hh : h ≠ 0) (y : E) :
    Φ h y = y + h • oneStepIncrement Φ h y := by
  rw [oneStepIncrement_of_ne_zero Φ hh y, smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel]
end Module
end OneStepAlgebraic
section GronwallEnvelope
/-- The Grönwall amplification envelope `ψ_Λ(t)`, equal to `t` at `Λ = 0` and
`(exp (Λ * t) - 1) / Λ` for `Λ ≠ 0`. -/
@[expose] noncomputable def gronwallEnvelope (Λ t : ℝ) : ℝ :=
  if Λ = 0 then t else (Real.exp (Λ * t) - 1) / Λ

/-- Definitional unfolding of `gronwallEnvelope`. -/
lemma gronwallEnvelope_def (Λ t : ℝ) :
    gronwallEnvelope Λ t = if Λ = 0 then t else (Real.exp (Λ * t) - 1) / Λ := rfl

/-- At `Λ = 0`, the Grönwall amplification envelope reduces to `ψ_0(t) = t`. -/
@[simp, grind =] lemma gronwallEnvelope_zero_left (t : ℝ) :
    gronwallEnvelope 0 t = t := by simp [gronwallEnvelope]

/-- For `Λ ≠ 0`, `gronwallEnvelope Λ t = (exp (Λ * t) - 1) / Λ`. -/
@[simp, grind =] lemma gronwallEnvelope_of_ne_zero {Λ : ℝ} (hΛ : Λ ≠ 0) (t : ℝ) :
    gronwallEnvelope Λ t = (Real.exp (Λ * t) - 1) / Λ := by simp [gronwallEnvelope, hΛ]

/-- At time `t = 0`, the Grönwall amplification envelope vanishes for every `Λ`. -/
@[simp, grind =] lemma gronwallEnvelope_zero_right (Λ : ℝ) : gronwallEnvelope Λ 0 = 0 := by
  by_cases hΛ : Λ = 0 <;> simp [gronwallEnvelope, hΛ]

/-- For `0 ≤ Λ` and any `t : ℝ`, convexity of the exponential gives `t ≤ gronwallEnvelope Λ t`. -/
theorem le_gronwallEnvelope {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) : t ≤ gronwallEnvelope Λ t := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', le_div_iff₀ hΛ_pos]
    linarith [Real.add_one_le_exp (Λ * t), mul_comm t Λ]

/-- For `0 ≤ Λ` and `0 ≤ t`, `0 ≤ gronwallEnvelope Λ t`. -/
theorem gronwallEnvelope_nonneg {Λ t : ℝ} (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) :
    0 ≤ gronwallEnvelope Λ t := ht.trans (le_gronwallEnvelope hΛ t)

namespace PaperLib.NumericalAnalysis

/-- Convexity exponential bound `(1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h))` for `0 ≤ h`,
`0 ≤ Λ`. -/
theorem pow_one_add_mul_le_exp {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := by
  calc
    (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
    _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- Finite geometric-sum envelope bound `h * ∑ j < n, (1 + h * Λ) ^ j ≤ gronwallEnvelope Λ (n * h)`
for `0 ≤ h`, `0 ≤ Λ`. -/
theorem mul_geom_sum_le_gronwallEnvelope {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · have hhΛ_pos : 0 < h * Λ := mul_pos hh_pos hΛ_pos
      rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow := pow_one_add_mul_le_exp hh hΛ n
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]; exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

end PaperLib.NumericalAnalysis
end GronwallEnvelope
section OneStepNormed
variable {E : Type*} [NormedAddCommGroup E]
/-- Ladyzhenskaya–discrete Grönwall global error bound (finite geometric-sum form). -/
theorem norm_iterate_sub_le_geom_sum {Φ φ : ℝ → E → E} {y : ℝ → E} {h Λ C_loc : ℝ}
    {p n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (hstab : ∀ u v : E, ‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (href : ∀ m < n, y (((m : ℝ) + 1) * h) = φ h (y (m * h)))
    (hloc : ∀ m < n, ‖localTruncationDefect Φ φ h (y (m * h))‖ ≤ C_loc * h ^ (p + 1)) :
    ‖(Φ h)^[n] y₀ - y (n * h)‖ ≤ (1 + h * Λ) ^ n * ‖y₀ - y 0‖ +
      C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_ih := ih (fun k hk ↦ href k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hloc k (Nat.lt_succ_of_lt hk))
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, href m (Nat.lt_succ_self m)]
    have hsplit : Φ h ((Φ h)^[m] y₀) - φ h (y (m * h)) =
        (Φ h ((Φ h)^[m] y₀) - Φ h (y (m * h))) + localTruncationDefect Φ φ h (y (m * h)) := by
      simp [localTruncationDefect_apply]
    calc
      ‖Φ h ((Φ h)^[m] y₀) - φ h (y (m * h))‖
          ≤ ‖Φ h ((Φ h)^[m] y₀) - Φ h (y (m * h))‖ +
              ‖localTruncationDefect Φ φ h (y (m * h))‖ := hsplit ▸ norm_add_le _ _
      _ ≤ (1 + h * Λ) * ‖(Φ h)^[m] y₀ - y (m * h)‖ + C_loc * h ^ (p + 1) :=
        add_le_add (hstab _ _) (hloc m (Nat.lt_succ_self m))
      _ ≤ (1 + h * Λ) * ((1 + h * Λ) ^ m * ‖y₀ - y 0‖ +
            C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) + C_loc * h ^ (p + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
      _ = (1 + h * Λ) ^ (m + 1) * ‖y₀ - y 0‖ +
            C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
        rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring

/-- Ladyzhenskaya–discrete Grönwall global error bound (exponential `gronwallEnvelope` form). -/
theorem norm_iterate_sub_le_gronwallEnvelope {Φ φ : ℝ → E → E} {y : ℝ → E} {h Λ C_loc : ℝ}
    {p n : ℕ} (y₀ : E) (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hstab : ∀ u v : E, ‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (href : ∀ m < n, y (((m : ℝ) + 1) * h) = φ h (y (m * h)))
    (hloc : ∀ m < n, ‖localTruncationDefect Φ φ h (y (m * h))‖ ≤ C_loc * h ^ (p + 1)) :
    ‖(Φ h)^[n] y₀ - y (n * h)‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) := by
  have hgeom := norm_iterate_sub_le_geom_sum y₀ hh hΛ hstab href hloc
  have hpow := PaperLib.NumericalAnalysis.pow_one_add_mul_le_exp hh hΛ n
  calc
    ‖(Φ h)^[n] y₀ - y (n * h)‖
        ≤ (1 + h * Λ) ^ n * ‖y₀ - y 0‖ +
            C_loc * h ^ p * (h * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) :=
          hgeom.trans_eq (by rw [pow_succ]; ring)
    _ ≤ Real.exp (Λ * (n * h)) * ‖y₀ - y 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          (PaperLib.NumericalAnalysis.mul_geom_sum_le_gronwallEnvelope hh hΛ n)
          (mul_nonneg hC (pow_nonneg hh p)))
section NormedSpace
variable [NormedSpace ℝ E]
/-- A step family `Φ : ℝ → E → E` has Lipschitz increment constant `Λ` on `(0, h₀]`. -/
@[expose] def HasLipschitzIncrement (Φ : ℝ → E → E) (h₀ Λ : ℝ) : Prop :=
  ∀ h ∈ Set.Ioc 0 h₀, ∀ u v : E, ‖oneStepIncrement Φ h u - oneStepIncrement Φ h v‖ ≤ Λ * ‖u - v‖

/-- Definitional equality unfolding `HasLipschitzIncrement`. -/
lemma hasLipschitzIncrement_def (Φ : ℝ → E → E) (h₀ Λ : ℝ) :
    HasLipschitzIncrement Φ h₀ Λ =
      (∀ h ∈ Set.Ioc 0 h₀, ∀ u v : E,
        ‖oneStepIncrement Φ h u - oneStepIncrement Φ h v‖ ≤ Λ * ‖u - v‖) := rfl

/-- Characterization of `HasLipschitzIncrement` via uniform Lipschitz increment bounds on
`(0, h₀]`. -/
@[simp, grind =] lemma hasLipschitzIncrement_iff {Φ : ℝ → E → E} {h₀ Λ : ℝ} :
    HasLipschitzIncrement Φ h₀ Λ ↔
      ∀ h ∈ Set.Ioc 0 h₀, ∀ u v : E,
        ‖oneStepIncrement Φ h u - oneStepIncrement Φ h v‖ ≤ Λ * ‖u - v‖ := Iff.rfl

/-- If `Φ` has Lipschitz increment constant `Λ` on `(0, h₀]`, then `Φ h` is `(1 + h * Λ)`-Lipschitz
for every `h ∈ (0, h₀]`. -/
theorem HasLipschitzIncrement.norm_sub_le {Φ : ℝ → E → E} {h₀ Λ : ℝ}
    (hΦ : HasLipschitzIncrement Φ h₀ Λ) {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀) (u v : E) :
    ‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖ := by
  rw [eq_add_smul_oneStepIncrement Φ hh.1.ne' u, eq_add_smul_oneStepIncrement Φ hh.1.ne' v]
  have hsplit : u + h • oneStepIncrement Φ h u - (v + h • oneStepIncrement Φ h v) =
      (u - v) + h • (oneStepIncrement Φ h u - oneStepIncrement Φ h v) := by rw [smul_sub]; abel
  have hnorm := hsplit ▸ norm_add_le (u - v) (h • (oneStepIncrement Φ h u - oneStepIncrement Φ h v))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1] at hnorm
  linarith [mul_le_mul_of_nonneg_left (hΦ h hh u v) hh.1.le]

/-- Specialization of the Ladyzhenskaya–discrete Grönwall theorem to `TauCeti.flowOfLipschitz`. -/
theorem norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope [CompleteSpace E]
    {v : E → E} {K : NNReal} (hv : LipschitzWith K v)
    {Φ : ℝ → E → E} {h₀ Λ C_loc T h : ℝ} {p n : ℕ} (y₀ x₀ : E)
    (hΦ : HasLipschitzIncrement Φ h₀ Λ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T - τ),
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz v hv) τ
        (TauCeti.flowOfLipschitz v hv t x₀)‖ ≤ C_loc * τ ^ (p + 1))
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T) :
    ‖(Φ h)^[n] y₀ - TauCeti.flowOfLipschitz v hv (n * h) x₀‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) := by
  let φ : ℝ → E → E := fun τ z ↦ TauCeti.flowOfLipschitz v hv τ z
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz v hv t x₀
  have hy0 : y 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz v hv) x₀
  change ‖(Φ h)^[n] y₀ - y (n * h)‖ ≤
    Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h)
  rw [← hy0]
  refine norm_iterate_sub_le_gronwallEnvelope (φ := φ) (y := y) (p := p) (n := n)
    y₀ hh.1.le hΛ hC (hΦ.norm_sub_le hh) (fun m _ ↦ ?_) (fun m hm ↦ ?_)
  · dsimp only [y, φ]; rw [show ((m : ℝ) + 1) * h = h + m * h by ring, Flow.map_add]
  · refine hloc h hh (m * h) ⟨mul_nonneg (Nat.cast_nonneg m) hh.1.le, ?_⟩
    have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hm
    linarith [mul_le_mul_of_nonneg_right hm1 hh.1.le]

/-- Positive witness: `Φ h y = y + h • y` has Lipschitz increment constant `1` on `(0, 1]`. -/
theorem hasLipschitzIncrement_eulerLinear :
    HasLipschitzIncrement (fun h (y : E) ↦ y + h • y) 1 1 := fun _ hh _ _ ↦ by
  rw [oneStepIncrement_of_ne_zero _ hh.1.ne', oneStepIncrement_of_ne_zero _ hh.1.ne']
  simp [smul_smul, inv_mul_cancel₀ hh.1.ne']

/-- Negative witness: on `[Nontrivial E]`, `Φ h y = y + h • y` violates `Λ = 0` on `(0, 1]`. -/
theorem not_hasLipschitzIncrement_eulerLinear_zero [Nontrivial E] :
    ¬ HasLipschitzIncrement (fun h (y : E) ↦ y + h • y) 1 0 := fun hlip ↦ by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hbound := hlip 1 ⟨zero_lt_one, le_rfl⟩ u 0
  simp only [oneStepIncrement_of_ne_zero _ one_ne_zero, inv_one, one_smul, add_sub_cancel_left,
    smul_zero, add_zero, sub_zero, zero_mul, norm_le_zero_iff] at hbound
  exact hu hbound

/-- Existential separation witness for `HasLipschitzIncrement` on nontrivial normed spaces. -/
theorem exists_hasLipschitzIncrement_and_not [Nontrivial E] :
    (∃ Φ : ℝ → E → E, HasLipschitzIncrement Φ 1 1) ∧
      (∃ Φ : ℝ → E → E, ¬ HasLipschitzIncrement Φ 1 0) :=
  ⟨⟨_, hasLipschitzIncrement_eulerLinear⟩, ⟨_, not_hasLipschitzIncrement_eulerLinear_zero⟩⟩
end NormedSpace
end OneStepNormed

/-! ### Runge–Kutta Butcher Tableaus and Banach Contraction Stage Solvability -/
/-- An `s`-stage Runge–Kutta Butcher tableau `(A, b, c)` with pure data fields `matrix`, `weights`,
and `nodes`. -/
@[ext]
structure ButcherTableau (s : ℕ) where
  /-- The `s × s` Runge–Kutta coefficient matrix `A = (a_{ij})`. -/
  matrix : Matrix (Fin s) (Fin s) ℝ
  /-- The `s`-component quadrature weight vector `b = (b_i)`. -/
  weights : Fin s → ℝ
  /-- The `s`-component stage abscissa (node) vector `c = (c_i)`. -/
  nodes : Fin s → ℝ

namespace ButcherTableau
section StructureAndNorms
variable {s : ℕ}
/-- A Butcher tableau `T` is node-consistent if `c_i = ∑_j a_{ij}` for every stage `i : Fin s`. -/
@[expose] def IsNodeConsistent (T : ButcherTableau s) : Prop :=
  ∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix i j

/-- Definitional equality unfolding `IsNodeConsistent`. -/
lemma isNodeConsistent_def (T : ButcherTableau s) :
    T.IsNodeConsistent = ∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix i j := rfl

/-- Characterization of `IsNodeConsistent` via stage row sums $c_i = \sum_j a_{ij}$. -/
@[simp, grind =] lemma isNodeConsistent_iff {T : ButcherTableau s} :
    T.IsNodeConsistent ↔ ∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix i j := Iff.rfl

/-- A Butcher tableau `T` is explicit if `a_{ij} = 0` whenever `i ≤ j`. -/
@[expose] def IsExplicit (T : ButcherTableau s) : Prop := ∀ i j : Fin s, i ≤ j → T.matrix i j = 0

/-- Definitional equality unfolding `IsExplicit`. -/
lemma isExplicit_def (T : ButcherTableau s) :
    T.IsExplicit = ∀ i j : Fin s, i ≤ j → T.matrix i j = 0 := rfl

/-- Characterization of `IsExplicit` as strict lower-triangularity of `T.matrix`. -/
@[simp, grind =] lemma isExplicit_iff {T : ButcherTableau s} :
    T.IsExplicit ↔ ∀ i j : Fin s, i ≤ j → T.matrix i j = 0 := Iff.rfl

/-- A Butcher tableau `T` is diagonally implicit if `a_{ij} = 0` whenever `i < j`. -/
@[expose] def IsDiagonallyImplicit (T : ButcherTableau s) : Prop :=
  ∀ i j : Fin s, i < j → T.matrix i j = 0

/-- Definitional equality unfolding `IsDiagonallyImplicit`. -/
lemma isDiagonallyImplicit_def (T : ButcherTableau s) :
    T.IsDiagonallyImplicit = ∀ i j : Fin s, i < j → T.matrix i j = 0 := rfl

/-- Characterization of `IsDiagonallyImplicit` as lower-triangularity of `T.matrix`. -/
@[simp, grind =] lemma isDiagonallyImplicit_iff {T : ButcherTableau s} :
    T.IsDiagonallyImplicit ↔ ∀ i j : Fin s, i < j → T.matrix i j = 0 := Iff.rfl

/-- Every explicit Butcher tableau is diagonally implicit. -/
theorem IsExplicit.isDiagonallyImplicit {T : ButcherTableau s} (h : T.IsExplicit) :
    T.IsDiagonallyImplicit := fun i j hij ↦ h i j hij.le

/-- The `ℓ^∞` row-sum matrix norm `‖A‖_∞ = max_i ∑_j |a_{ij}|` (`0` when `s = 0`). -/
@[expose] noncomputable def rowSumNorm (T : ButcherTableau s) : ℝ :=
  ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix i j‖₊)

/-- Definitional unfolding of `rowSumNorm`. -/
lemma rowSumNorm_def (T : ButcherTableau s) :
    T.rowSumNorm = ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix i j‖₊) := rfl

/-- The row-sum matrix norm of a Butcher tableau is non-negative. -/
theorem rowSumNorm_nonneg (T : ButcherTableau s) : 0 ≤ T.rowSumNorm := NNReal.coe_nonneg _

/-- Every row's absolute entry sum is bounded above by `T.rowSumNorm`. -/
theorem sum_abs_matrix_le_rowSumNorm (T : ButcherTableau s) (i : Fin s) :
    (∑ j : Fin s, |T.matrix i j|) ≤ T.rowSumNorm := by
  have hsup : ((∑ j : Fin s, ‖T.matrix i j‖₊ : NNReal) : ℝ) ≤ T.rowSumNorm :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.matrix k j‖₊) (Finset.mem_univ i))
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup

/-- The `ℓ^1` quadrature weight norm `‖b‖_1 = ∑_i |b_i|` of a Butcher tableau. -/
@[expose] noncomputable def weightNorm (T : ButcherTableau s) : ℝ := ∑ i : Fin s, |T.weights i|

/-- Definitional unfolding of `weightNorm`. -/
lemma weightNorm_def (T : ButcherTableau s) : T.weightNorm = ∑ i : Fin s, |T.weights i| := rfl

/-- The `ℓ^1` weight norm of a Butcher tableau is non-negative. -/
theorem weightNorm_nonneg (T : ButcherTableau s) : 0 ≤ T.weightNorm :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (T.weights i)
end StructureAndNorms
section StageEquations
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- The Runge–Kutta stage fixed-point map `G_{T,f,h,y₀} : (Fin s → E) → (Fin s → E)`. -/
@[expose] def stageMap (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E)
    (i : Fin s) : E :=
  y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j)

/-- Definitional unfolding of `stageMap`. -/
lemma stageMap_def (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.stageMap f h y₀ Y = fun i ↦ y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j) := rfl

/-- Componentwise evaluation of `stageMap` at stage index `i : Fin s`. -/
@[simp, grind =] lemma stageMap_apply (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) (i : Fin s) :
    T.stageMap f h y₀ Y i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j) := rfl

/-- The Runge–Kutta stage readout map `Φ^{out}_{T,f,h}(y₀, Y) = y₀ + h • ∑_i b_i • f(Y_i)`. -/
@[expose] def stageOut (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) : E :=
  y₀ + h • ∑ i : Fin s, T.weights i • f (Y i)

/-- Definitional unfolding of `stageOut`. -/
lemma stageOut_def (T : ButcherTableau s) (f : E → E) (h : ℝ) :
    T.stageOut f h = fun y₀ Y ↦ y₀ + h • ∑ i : Fin s, T.weights i • f (Y i) := rfl

/-- Evaluation formula for `stageOut`. -/
@[simp, grind =] lemma stageOut_apply (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.stageOut f h y₀ Y = y₀ + h • ∑ i : Fin s, T.weights i • f (Y i) := rfl

/-- A tuple `Y : Fin s → E` is a Runge–Kutta stage solution at `(h, y₀)` if
`T.stageMap f h y₀ Y = Y`. -/
@[expose] def IsStageSolution (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : Prop :=
  T.stageMap f h y₀ Y = Y

/-- Definitional equality unfolding `IsStageSolution`. -/
lemma isStageSolution_def (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.IsStageSolution f h y₀ Y = (T.stageMap f h y₀ Y = Y) := rfl

/-- Characterization of `IsStageSolution` as a fixed point of `stageMap`. -/
@[simp, grind =] lemma isStageSolution_iff {T : ButcherTableau s} {f : E → E} {h : ℝ} {y₀ : E}
    {Y : Fin s → E} : T.IsStageSolution f h y₀ Y ↔ T.stageMap f h y₀ Y = Y := Iff.rfl

/-- Componentwise characterization of a Runge–Kutta stage solution. -/
theorem isStageSolution_iff_forall {T : ButcherTableau s} {f : E → E} {h : ℝ} {y₀ : E}
    {Y : Fin s → E} :
    T.IsStageSolution f h y₀ Y ↔
      ∀ i : Fin s, y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j) = Y i := funext_iff
end StageEquations
section ContractionSolvability
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma norm_stageMap_sub_le (T : ButcherTableau s) {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) (Y Z : Fin s → E) (i : Fin s) :
    ‖T.stageMap f h y₀ Y i - T.stageMap f h y₀ Z i‖ ≤ θ * ‖Y - Z‖ := by
  have hdiff : T.stageMap f h y₀ Y i - T.stageMap f h y₀ Z i =
      h • ∑ j : Fin s, T.matrix i j • (f (Y j) - f (Z j)) := by
    rw [stageMap_apply, stageMap_apply, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ j : Fin s, T.matrix i j • (f (Y j) - f (Z j))‖
        ≤ |h| * ∑ j : Fin s, ‖T.matrix i j • (f (Y j) - f (Z j))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ j : Fin s, |T.matrix i j| * ‖f (Y j) - f (Z j)‖ := by simp [norm_smul]
    _ ≤ |h| * ∑ j : Fin s, |T.matrix i j| * (L * ‖Y - Z‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        ((hf (Y j) (Z j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL))
        (abs_nonneg _)) (abs_nonneg h)
    _ = |h| * (∑ j : Fin s, |T.matrix i j|) * L * ‖Y - Z‖ := by rw [← Finset.sum_mul]; ring
    _ ≤ |h| * T.rowSumNorm * L * ‖Y - Z‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) (abs_nonneg h)) hL)
      (norm_nonneg _)
    _ ≤ θ * ‖Y - Z‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Under `L`-Lipschitz continuity of `f` (`0 ≤ L`), `θ ∈ [0, 1)`, and `|h| * T.rowSumNorm * L ≤ θ`,
`T.stageMap f h y₀` is a `θ`-contraction on `Fin s → E` equipped with the supremum norm. -/
theorem contractingWith_stageMap (T : ButcherTableau s) {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    ContractingWith ⟨θ, hθ.1⟩ (T.stageMap f h y₀) := by
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun Y Z ↦ ?_⟩
  change dist (T.stageMap f h y₀ Y) (T.stageMap f h y₀ Z) ≤ θ * dist Y Z
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hθ.1 (norm_nonneg _))).2 fun i ↦
    T.norm_stageMap_sub_le hf hL hh y₀ Y Z i
section Complete
variable [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {L θ h : ℝ}
  (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
/-- The unique Runge–Kutta stage tuple solving `T.stageMap f h y₀ Y = Y` on a Banach space `E`
under `|h| * T.rowSumNorm * L ≤ θ < 1`. -/
@[expose] noncomputable def stages (y₀ : E) : Fin s → E :=
  (T.contractingWith_stageMap hf hL hθ hh y₀).fixedPoint (T.stageMap f h y₀)

/-- Definitional unfolding of `ButcherTableau.stages`. -/
lemma stages_def (y₀ : E) :
    T.stages hf hL hθ hh y₀ =
      (T.contractingWith_stageMap hf hL hθ hh y₀).fixedPoint (T.stageMap f h y₀) := rfl

/-- The contraction fixed point `T.stages` solves the Runge–Kutta stage equation. -/
theorem isStageSolution_stages (y₀ : E) : T.IsStageSolution f h y₀ (T.stages hf hL hθ hh y₀) :=
  (T.contractingWith_stageMap hf hL hθ hh y₀).fixedPoint_isFixedPt

/-- Fixed-point identity `T.stageMap f h y₀ (T.stages ... y₀) = T.stages ... y₀`. -/
@[simp, grind =] lemma stageMap_stages (y₀ : E) :
    T.stageMap f h y₀ (T.stages hf hL hθ hh y₀) = T.stages hf hL hθ hh y₀ :=
  T.isStageSolution_stages hf hL hθ hh y₀

/-- Componentwise fixed-point equation satisfied by `T.stages`. -/
theorem stages_apply_eq (y₀ : E) (i : Fin s) :
    T.stages hf hL hθ hh y₀ i =
      y₀ + h • ∑ j : Fin s, T.matrix i j • f (T.stages hf hL hθ hh y₀ j) := by
  simpa [stageMap_apply] using (congrFun (T.stageMap_stages hf hL hθ hh y₀) i).symm

/-- Uniqueness of Runge–Kutta stage solutions under the contraction step-size bound. -/
theorem eq_stages_of_isStageSolution {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) :
    Y = T.stages hf hL hθ hh y₀ := (T.contractingWith_stageMap hf hL hθ hh y₀).fixedPoint_unique hY

include hf hL hθ hh in
/-- Existence and uniqueness (`∃!`) of Runge–Kutta stage solutions under the contraction bound. -/
theorem existsUnique_isStageSolution (y₀ : E) : ∃! Y : Fin s → E, T.IsStageSolution f h y₀ Y :=
  ⟨_, T.isStageSolution_stages hf hL hθ hh y₀, fun _ ↦ T.eq_stages_of_isStageSolution hf hL hθ hh⟩

/-- Lipschitz stability of Runge–Kutta stage solutions:
`‖Y(h, u) - Y(h, v)‖_∞ ≤ (1 - θ)⁻¹ * ‖u - v‖`. -/
theorem norm_stages_sub_le (u v : E) :
    ‖T.stages hf hL hθ hh u - T.stages hf hL hθ hh v‖ ≤ (1 - θ)⁻¹ * ‖u - v‖ := by
  let Y := T.stages hf hL hθ hh u
  let Z := T.stages hf hL hθ hh v
  have hcomp : ∀ i : Fin s, ‖Y i - Z i‖ ≤ ‖u - v‖ + θ * ‖Y - Z‖ := fun i ↦ by
    have hYi : Y i = T.stageMap f h u Y i := (congrFun (T.stageMap_stages hf hL hθ hh u) i).symm
    have hZi : Z i = T.stageMap f h v Z i := (congrFun (T.stageMap_stages hf hL hθ hh v) i).symm
    have hsplit : T.stageMap f h u Y i - T.stageMap f h v Z i =
        (u - v) + (T.stageMap f h v Y i - T.stageMap f h v Z i) := by simp [stageMap_apply]; abel
    rw [hYi, hZi, hsplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (T.norm_stageMap_sub_le hf hL hh v Y Z i))
  have hsup : ‖Y - Z‖ ≤ ‖u - v‖ + θ * ‖Y - Z‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hθ.1 (norm_nonneg _)))).2
      hcomp
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hθ.2)]; linarith

/-- The Runge–Kutta increment map `Ψ_h^{RK}(w) = ∑_i b_i • f(Y_i(h, w))`. -/
@[expose] noncomputable def rkIncrement (y₀ : E) : E :=
  ∑ i : Fin s, T.weights i • f (T.stages hf hL hθ hh y₀ i)

/-- Definitional unfolding of `ButcherTableau.rkIncrement`. -/
lemma rkIncrement_def :
    T.rkIncrement hf hL hθ hh =
      fun y₀ ↦ ∑ i : Fin s, T.weights i • f (T.stages hf hL hθ hh y₀ i) := rfl

/-- Evaluation formula for `ButcherTableau.rkIncrement`. -/
@[simp, grind =] lemma rkIncrement_apply (y₀ : E) :
    T.rkIncrement hf hL hθ hh y₀ = ∑ i : Fin s, T.weights i • f (T.stages hf hL hθ hh y₀ i) := rfl

/-- The Runge–Kutta one-step map `Φ_h^{RK}(w) = Φ^{out}_{T,f,h}(w, Y(h, w))`. -/
@[expose] noncomputable def rkStep (y₀ : E) : E := T.stageOut f h y₀ (T.stages hf hL hθ hh y₀)

/-- Definitional unfolding of `ButcherTableau.rkStep`. -/
lemma rkStep_def :
    T.rkStep hf hL hθ hh = fun y₀ ↦ T.stageOut f h y₀ (T.stages hf hL hθ hh y₀) := rfl

/-- Evaluation formula for `ButcherTableau.rkStep`. -/
@[simp, grind =] lemma rkStep_apply (y₀ : E) :
    T.rkStep hf hL hθ hh y₀ =
      y₀ + h • ∑ i : Fin s, T.weights i • f (T.stages hf hL hθ hh y₀ i) := rfl

/-- Decomposition `T.rkStep ... y₀ = y₀ + h • T.rkIncrement ... y₀`. -/
theorem rkStep_eq_add_smul_rkIncrement (y₀ : E) :
    T.rkStep hf hL hθ hh y₀ = y₀ + h • T.rkIncrement hf hL hθ hh y₀ := rfl

/-- Lipschitz bound `‖Ψ_h^{RK}(u) - Ψ_h^{RK}(v)‖ ≤ (T.weightNorm * L / (1 - θ)) * ‖u - v‖`. -/
theorem norm_rkIncrement_sub_le (u v : E) :
    ‖T.rkIncrement hf hL hθ hh u - T.rkIncrement hf hL hθ hh v‖ ≤
      T.weightNorm * L / (1 - θ) * ‖u - v‖ := by
  let Y := T.stages hf hL hθ hh u
  let Z := T.stages hf hL hθ hh v
  have hdiff : T.rkIncrement hf hL hθ hh u - T.rkIncrement hf hL hθ hh v =
      ∑ i : Fin s, T.weights i • (f (Y i) - f (Z i)) := by
    rw [rkIncrement_apply, rkIncrement_apply, ← Finset.sum_sub_distrib]; simp_rw [← smul_sub]; rfl
  rw [hdiff]
  calc
    ‖∑ i : Fin s, T.weights i • (f (Y i) - f (Z i))‖
        ≤ ∑ i : Fin s, ‖T.weights i • (f (Y i) - f (Z i))‖ := norm_sum_le _ _
    _ = ∑ i : Fin s, |T.weights i| * ‖f (Y i) - f (Z i)‖ := by simp [norm_smul]
    _ ≤ ∑ i : Fin s, |T.weights i| * (L * ‖Y - Z‖) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left
        ((hf (Y i) (Z i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) i) hL))
        (abs_nonneg _)
    _ = T.weightNorm * L * ‖Y - Z‖ := by rw [← Finset.sum_mul, weightNorm_def]; ring
    _ ≤ T.weightNorm * L * ((1 - θ)⁻¹ * ‖u - v‖) :=
      mul_le_mul_of_nonneg_left (T.norm_stages_sub_le hf hL hθ hh u v)
        (mul_nonneg T.weightNorm_nonneg hL)
    _ = T.weightNorm * L / (1 - θ) * ‖u - v‖ := by ring

/-- Step Lipschitz bound
`‖Φ_h^{RK}(u) - Φ_h^{RK}(v)‖ ≤ (1 + |h| * (T.weightNorm * L / (1 - θ))) * ‖u - v‖`. -/
theorem norm_rkStep_sub_le (u v : E) :
    ‖T.rkStep hf hL hθ hh u - T.rkStep hf hL hθ hh v‖ ≤
      (1 + |h| * (T.weightNorm * L / (1 - θ))) * ‖u - v‖ := by
  have hsplit : T.rkStep hf hL hθ hh u - T.rkStep hf hL hθ hh v =
      (u - v) + h • (T.rkIncrement hf hL hθ hh u - T.rkIncrement hf hL hθ hh v) := by
    rw [rkStep_eq_add_smul_rkIncrement, rkStep_eq_add_smul_rkIncrement, smul_sub]; abel
  have hnorm := hsplit ▸ norm_add_le (u - v)
    (h • (T.rkIncrement hf hL hθ hh u - T.rkIncrement hf hL hθ hh v))
  rw [norm_smul, Real.norm_eq_abs] at hnorm
  linarith [mul_le_mul_of_nonneg_left (T.norm_rkIncrement_sub_le hf hL hθ hh u v) (abs_nonneg h)]
end Complete
end ContractionSolvability
section OrderConditions
variable {s : ℕ}
/-- A Butcher tableau satisfies the classical order-1 condition if `∑_i b_i = 1`. -/
@[expose] def IsOrderOne (T : ButcherTableau s) : Prop := (∑ i : Fin s, T.weights i) = 1

/-- Definitional equality unfolding `IsOrderOne`. -/
lemma isOrderOne_def (T : ButcherTableau s) : T.IsOrderOne = ((∑ i : Fin s, T.weights i) = 1) := rfl

/-- Characterization of `IsOrderOne` as $\sum_i b_i = 1$. -/
@[simp, grind =] lemma isOrderOne_iff {T : ButcherTableau s} :
    T.IsOrderOne ↔ (∑ i : Fin s, T.weights i) = 1 := Iff.rfl

/-- A Butcher tableau satisfies the classical order-2 conditions if `IsOrderOne` and
`∑_i b_i c_i = 1 / 2`. -/
@[expose] def IsOrderTwo (T : ButcherTableau s) : Prop :=
  T.IsOrderOne ∧ (∑ i : Fin s, T.weights i * T.nodes i) = 1 / 2

/-- Definitional equality unfolding `IsOrderTwo`. -/
lemma isOrderTwo_def (T : ButcherTableau s) :
    T.IsOrderTwo = (T.IsOrderOne ∧ (∑ i : Fin s, T.weights i * T.nodes i) = 1 / 2) := rfl

/-- Characterization of `IsOrderTwo` via order-1 consistency and $\sum_i b_i c_i = 1/2$. -/
@[simp, grind =] lemma isOrderTwo_iff {T : ButcherTableau s} :
    T.IsOrderTwo ↔ T.IsOrderOne ∧ (∑ i : Fin s, T.weights i * T.nodes i) = 1 / 2 := Iff.rfl

/-- Order-2 Butcher conditions imply the order-1 condition. -/
theorem IsOrderTwo.isOrderOne {T : ButcherTableau s} (h : T.IsOrderTwo) : T.IsOrderOne := h.1

/-- A Butcher tableau satisfies the classical order-3 conditions if `IsOrderTwo`,
`∑_i b_i c_i^2 = 1 / 3`, and `∑_i ∑_j b_i a_{ij} c_j = 1 / 6`. -/
@[expose] def IsOrderThree (T : ButcherTableau s) : Prop :=
  T.IsOrderTwo ∧ (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) = 1 / 6

/-- Definitional equality unfolding `IsOrderThree`. -/
lemma isOrderThree_def (T : ButcherTableau s) :
    T.IsOrderThree = (T.IsOrderTwo ∧ (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) = 1 / 6) := rfl

/-- Characterization of `IsOrderThree` via order-2 consistency and the two cubic tree
conditions. -/
@[simp, grind =] lemma isOrderThree_iff {T : ButcherTableau s} :
    T.IsOrderThree ↔ T.IsOrderTwo ∧ (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) = 1 / 6 := Iff.rfl

/-- Order-3 Butcher conditions imply the order-2 conditions. -/
theorem IsOrderThree.isOrderTwo {T : ButcherTableau s} (h : T.IsOrderThree) : T.IsOrderTwo := h.1

/-- Order-3 Butcher conditions imply the order-1 condition. -/
theorem IsOrderThree.isOrderOne {T : ButcherTableau s} (h : T.IsOrderThree) : T.IsOrderOne := h.1.1
end OrderConditions
end ButcherTableau

/-! ### Canonical Butcher Tableaus and Implicit Midpoint Consistency -/
section CanonicalTableaus
/-- The 1-stage explicit Forward Euler Butcher tableau (`A = (0)`, `b = (1)`, `c = (0)`). -/
@[expose] def forwardEulerTableau : ButcherTableau 1 :=
  ⟨Matrix.of fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩

/-- Definitional unfolding of `forwardEulerTableau`. -/
lemma forwardEulerTableau_def :
    forwardEulerTableau = ⟨Matrix.of fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩ := rfl

/-- Matrix entry formula for `forwardEulerTableau`. -/
@[simp, grind =] lemma forwardEulerTableau_matrix_apply (i j : Fin 1) :
    forwardEulerTableau.matrix i j = 0 := rfl

/-- Weight entry formula for `forwardEulerTableau`. -/
@[simp, grind =] lemma forwardEulerTableau_weights_apply (i : Fin 1) :
    forwardEulerTableau.weights i = 1 := rfl

/-- Node entry formula for `forwardEulerTableau`. -/
@[simp, grind =] lemma forwardEulerTableau_nodes_apply (i : Fin 1) :
    forwardEulerTableau.nodes i = 0 := rfl

/-- The row-sum norm of `forwardEulerTableau` is `0`. -/
@[simp, grind =] lemma forwardEulerTableau_rowSumNorm : forwardEulerTableau.rowSumNorm = 0 := by
  simp [ButcherTableau.rowSumNorm_def]

/-- The weight $\ell^1$-norm of `forwardEulerTableau` is `1`. -/
@[simp, grind =] lemma forwardEulerTableau_weightNorm : forwardEulerTableau.weightNorm = 1 := by
  simp [ButcherTableau.weightNorm_def]

/-- Forward Euler is node-consistent. -/
theorem forwardEulerTableau_isNodeConsistent : forwardEulerTableau.IsNodeConsistent := by simp

/-- Forward Euler is explicit. -/
theorem forwardEulerTableau_isExplicit : forwardEulerTableau.IsExplicit := by simp

/-- Forward Euler satisfies the order-1 Butcher condition. -/
theorem forwardEulerTableau_isOrderOne : forwardEulerTableau.IsOrderOne := by simp

/-- Forward Euler violates the order-2 Butcher conditions. -/
theorem not_forwardEulerTableau_isOrderTwo : ¬ forwardEulerTableau.IsOrderTwo := by
  norm_num [ButcherTableau.isOrderTwo_iff]

/-- The 1-stage Implicit Midpoint (Gauss–Legendre) Butcher tableau (`A = (1/2)`, `b = (1)`,
`c = (1/2)`). -/
@[expose] noncomputable def implicitMidpointTableau : ButcherTableau 1 :=
  ⟨Matrix.of fun _ _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1 / 2⟩

/-- Definitional unfolding of `implicitMidpointTableau`. -/
lemma implicitMidpointTableau_def :
    implicitMidpointTableau = ⟨Matrix.of fun _ _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1 / 2⟩ := rfl

/-- Matrix entry formula for `implicitMidpointTableau`. -/
@[simp, grind =] lemma implicitMidpointTableau_matrix_apply (i j : Fin 1) :
    implicitMidpointTableau.matrix i j = 1 / 2 := rfl

/-- Weight entry formula for `implicitMidpointTableau`. -/
@[simp, grind =] lemma implicitMidpointTableau_weights_apply (i : Fin 1) :
    implicitMidpointTableau.weights i = 1 := rfl

/-- Node entry formula for `implicitMidpointTableau`. -/
@[simp, grind =] lemma implicitMidpointTableau_nodes_apply (i : Fin 1) :
    implicitMidpointTableau.nodes i = 1 / 2 := rfl

/-- The row-sum norm of `implicitMidpointTableau` is `1 / 2`. -/
@[simp, grind =] lemma implicitMidpointTableau_rowSumNorm :
    implicitMidpointTableau.rowSumNorm = 1 / 2 := by
  rw [ButcherTableau.rowSumNorm_def, Finset.sup_univ_eq_ciSup, ciSup_unique]; norm_num

/-- The weight $\ell^1$-norm of `implicitMidpointTableau` is `1`. -/
@[simp, grind =] lemma implicitMidpointTableau_weightNorm :
    implicitMidpointTableau.weightNorm = 1 := by simp [ButcherTableau.weightNorm_def]

/-- The Implicit Midpoint tableau is node-consistent. -/
theorem implicitMidpointTableau_isNodeConsistent : implicitMidpointTableau.IsNodeConsistent := by
  simp

/-- The Implicit Midpoint tableau is diagonally implicit. -/
theorem implicitMidpointTableau_isDiagonallyImplicit :
    implicitMidpointTableau.IsDiagonallyImplicit := fun i j hij ↦ by
  rw [Subsingleton.elim i j] at hij; exact (lt_irrefl j hij).elim

/-- The Implicit Midpoint tableau is not explicit. -/
theorem not_implicitMidpointTableau_isExplicit : ¬ implicitMidpointTableau.IsExplicit := fun h ↦ by
  have h00 := h 0 0 le_rfl; norm_num at h00

/-- The Implicit Midpoint tableau satisfies the order-2 Butcher conditions. -/
theorem implicitMidpointTableau_isOrderTwo : implicitMidpointTableau.IsOrderTwo := by simp

/-- The Implicit Midpoint tableau violates the order-3 Butcher conditions. -/
theorem not_implicitMidpointTableau_isOrderThree : ¬ implicitMidpointTableau.IsOrderThree := by
  norm_num [ButcherTableau.isOrderThree_iff]

/-- The 1-stage Backward Euler Butcher tableau (`A = (1)`, `b = (1)`, `c = (1)`). -/
@[expose] def backwardEulerTableau : ButcherTableau 1 :=
  ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩

/-- Definitional unfolding of `backwardEulerTableau`. -/
lemma backwardEulerTableau_def :
    backwardEulerTableau = ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩ := rfl

/-- Matrix entry formula for `backwardEulerTableau`. -/
@[simp, grind =] lemma backwardEulerTableau_matrix_apply (i j : Fin 1) :
    backwardEulerTableau.matrix i j = 1 := rfl

/-- Weight entry formula for `backwardEulerTableau`. -/
@[simp, grind =] lemma backwardEulerTableau_weights_apply (i : Fin 1) :
    backwardEulerTableau.weights i = 1 := rfl

/-- Node entry formula for `backwardEulerTableau`. -/
@[simp, grind =] lemma backwardEulerTableau_nodes_apply (i : Fin 1) :
    backwardEulerTableau.nodes i = 1 := rfl

/-- The row-sum norm of `backwardEulerTableau` is `1`. -/
@[simp, grind =] lemma backwardEulerTableau_rowSumNorm : backwardEulerTableau.rowSumNorm = 1 := by
  rw [ButcherTableau.rowSumNorm_def, Finset.sup_univ_eq_ciSup, ciSup_unique]; norm_num

/-- The weight $\ell^1$-norm of `backwardEulerTableau` is `1`. -/
@[simp, grind =] lemma backwardEulerTableau_weightNorm : backwardEulerTableau.weightNorm = 1 := by
  simp [ButcherTableau.weightNorm_def]

/-- Backward Euler is node-consistent. -/
theorem backwardEulerTableau_isNodeConsistent : backwardEulerTableau.IsNodeConsistent := by simp

/-- Backward Euler is diagonally implicit. -/
theorem backwardEulerTableau_isDiagonallyImplicit :
    backwardEulerTableau.IsDiagonallyImplicit := fun i j hij ↦ by
  rw [Subsingleton.elim i j] at hij; exact (lt_irrefl j hij).elim

/-- Backward Euler is not explicit. -/
theorem not_backwardEulerTableau_isExplicit : ¬ backwardEulerTableau.IsExplicit := fun h ↦ by
  have h00 := h 0 0 le_rfl; norm_num at h00

/-- Backward Euler satisfies the order-1 Butcher condition. -/
theorem backwardEulerTableau_isOrderOne : backwardEulerTableau.IsOrderOne := by simp

/-- Backward Euler violates the order-2 Butcher conditions. -/
theorem not_backwardEulerTableau_isOrderTwo : ¬ backwardEulerTableau.IsOrderTwo := by
  norm_num [ButcherTableau.isOrderTwo_iff]

/-- The explicit 3-stage, 3rd-order Strong Stability Preserving (Gottlieb–Shu–Osher) Butcher
tableau with `c = (0, 1, 1/2)` and `b = (1/6, 1/6, 2/3)`. -/
@[expose] noncomputable def shuOsherRK3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with | 1, 0 => 1 | 2, 0 => 1 / 4 | 2, 1 => 1 / 4 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 1 / 6 | _ => 2 / 3
  nodes := fun i ↦ match i.val with | 0 => 0 | 1 => 1 | _ => 1 / 2

/-- Definitional unfolding of `shuOsherRK3Tableau`. -/
lemma shuOsherRK3Tableau_def : shuOsherRK3Tableau = ⟨Matrix.of fun i j ↦
    match i.val, j.val with | 1, 0 => 1 | 2, 0 => 1 / 4 | 2, 1 => 1 / 4 | _, _ => 0,
    fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 1 / 6 | _ => 2 / 3,
    fun i ↦ match i.val with | 0 => 0 | 1 => 1 | _ => 1 / 2⟩ := rfl

/-- Upper-triangular entries `i ≤ j` of `shuOsherRK3Tableau.matrix` vanish. -/
@[simp, grind =] lemma shuOsherRK3Tableau_matrix_of_le {i j : Fin 3} (hij : i ≤ j) :
    shuOsherRK3Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [shuOsherRK3Tableau]

/-- Subdiagonal matrix entry `a_{10} = 1` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_matrix_one_zero : shuOsherRK3Tableau.matrix 1 0 = 1 := rfl

/-- Subdiagonal matrix entry `a_{20} = 1 / 4` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_matrix_two_zero :
    shuOsherRK3Tableau.matrix 2 0 = 1 / 4 := rfl

/-- Subdiagonal matrix entry `a_{21} = 1 / 4` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_matrix_two_one :
    shuOsherRK3Tableau.matrix 2 1 = 1 / 4 := rfl

/-- First quadrature weight `b_0 = 1 / 6` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_weights_zero : shuOsherRK3Tableau.weights 0 = 1 / 6 := rfl

/-- Second quadrature weight `b_1 = 1 / 6` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_weights_one : shuOsherRK3Tableau.weights 1 = 1 / 6 := rfl

/-- Third quadrature weight `b_2 = 2 / 3` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_weights_two : shuOsherRK3Tableau.weights 2 = 2 / 3 := rfl

/-- First stage node `c_0 = 0` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_nodes_zero : shuOsherRK3Tableau.nodes 0 = 0 := rfl

/-- Second stage node `c_1 = 1` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_nodes_one : shuOsherRK3Tableau.nodes 1 = 1 := rfl

/-- Third stage node `c_2 = 1 / 2` of `shuOsherRK3Tableau`. -/
@[simp, grind =] lemma shuOsherRK3Tableau_nodes_two : shuOsherRK3Tableau.nodes 2 = 1 / 2 := rfl

/-- The 3-stage Shu–Osher Butcher tableau is node-consistent. -/
theorem shuOsherRK3Tableau_isNodeConsistent : shuOsherRK3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num [shuOsherRK3Tableau]

/-- The 3-stage Shu–Osher Butcher tableau is explicit. -/
theorem shuOsherRK3Tableau_isExplicit : shuOsherRK3Tableau.IsExplicit :=
  fun _ _ hij ↦ shuOsherRK3Tableau_matrix_of_le hij

/-- The 3-stage Shu–Osher Butcher tableau satisfies all four order-3 Butcher conditions. -/
theorem shuOsherRK3Tableau_isOrderThree : shuOsherRK3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three]; norm_num [shuOsherRK3Tableau]
end CanonicalTableaus
section ImplicitMidpointConsistency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma norm_le_of_hasDerivWithinAt_le {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma hasDerivWithinAt_iteratedDerivWithin_of_lt {y : ℝ → E} {h : ℝ} {k : ℕ}
    (hh : 0 < h) (hk : (k : WithTop ℕ∞) < 3) (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc 0 h))
      (iteratedDerivWithin (k + 1) y (Set.Icc 0 h) t) (Set.Icc 0 h) t := by
  rw [iteratedDerivWithin_succ]
  exact (hy.differentiableOn_iteratedDerivWithin hk (uniqueDiffOn_Icc hh) t ht).hasDerivWithinAt

private lemma hasDerivWithinAt_iterated_sub {y : ℝ → E} {h u : ℝ} {k : ℕ} (hh : 0 < h)
    (hk : (k : WithTop ℕ∞) < 3) (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hu : u ∈ Set.Icc 0 (h / 2)) :
    HasDerivWithinAt (fun s ↦ iteratedDerivWithin k y (Set.Icc 0 h) (h - s))
      ((-1 : ℝ) • iteratedDerivWithin (k + 1) y (Set.Icc 0 h) (h - u)) (Set.Icc 0 (h / 2)) u :=
  have hm : Set.MapsTo (fun s : ℝ ↦ h - s) (Set.Icc 0 (h / 2)) (Set.Icc 0 h) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  (hasDerivWithinAt_iteratedDerivWithin_of_lt hh hk hy (hm hu)).scomp u
    (by simpa using (hasDerivWithinAt_id u (Set.Icc 0 (h / 2))).const_sub h) hm

private lemma hasDerivWithinAt_iterated_half {y : ℝ → E} {h u : ℝ} {k : ℕ} (hh : 0 < h)
    (hk : (k : WithTop ℕ∞) < 3) (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hu : u ∈ Set.Icc 0 (h / 2)) :
    HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc 0 h))
      (iteratedDerivWithin (k + 1) y (Set.Icc 0 h) u) (Set.Icc 0 (h / 2)) u :=
  have hsub : Set.Icc 0 (h / 2) ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right (by linarith)
  (hasDerivWithinAt_iteratedDerivWithin_of_lt hh hk hy (hsub hu)).mono hsub

private lemma norm_midpoint_quad_remainder_le {y : ℝ → E} {h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖y 0 + (h / 2) • iteratedDerivWithin 1 y (Set.Icc 0 h) (h / 2) - y (h / 2)‖ ≤
      M₂ / 8 * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h); let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  let G : ℝ → E := fun s ↦ y s - s • y1 s - y 0
  have hres := norm_le_of_hasDerivWithinAt_le (G := G) (G' := fun s ↦ -(s • y2 s))
    (B := fun s ↦ M₂ * s ^ 2 / 2) (B' := fun s ↦ M₂ * s) (b := h / 2) (by positivity)
    (by simp [G]) (by simp)
    (fun s hs ↦ by
      have h0 : HasDerivWithinAt y (y1 s) (Set.Icc 0 (h / 2)) s := by
        simpa [y1] using hasDerivWithinAt_iterated_half (k := 0) hh (by norm_num) hy hs
      have h1 := hasDerivWithinAt_iterated_half (k := 1) hh (by norm_num) hy hs
      exact ((h0.sub ((hasDerivWithinAt_id s _).smul h1)).sub_const (y 0)).congr_deriv
        (by dsimp only [y1, y2, id]; module))
    (fun s ↦ (((hasDerivAt_pow 2 s).const_mul M₂).div_const 2).congr_deriv (by ring))
    (fun s hs ↦ by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, mul_comm M₂ s]
      exact mul_le_mul_of_nonneg_left (hM₂ s ⟨hs.1, by linarith [hs.2]⟩) hs.1)
  have heq : y 0 + (h / 2) • y1 (h / 2) - y (h / 2) = -G (h / 2) := by simp [G]; abel
  rw [heq, norm_neg]; exact hres.trans_eq (by ring)

private lemma norm_midpoint_cubic_remainder_le {y : ℝ → E} {h M₃ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 y (Set.Icc 0 h) t‖ ≤ M₃) :
    ‖y 0 + h • iteratedDerivWithin 1 y (Set.Icc 0 h) (h / 2) - y h‖ ≤
      M₃ / 24 * h ^ 3 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h); let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  let y3 := iteratedDerivWithin 3 y (Set.Icc 0 h)
  let Ppos : ℝ → E := fun u ↦ y (h - u) + u • y1 (h - u) + (u ^ 2 / 2) • y2 (h - u)
  let Pneg : ℝ → E := fun u ↦ y u - u • y1 u + (u ^ 2 / 2) • y2 u
  let G : ℝ → E := fun u ↦ Ppos u - Pneg u - (y h - y 0)
  have hres := norm_le_of_hasDerivWithinAt_le (G := G)
    (G' := fun u ↦ -((u ^ 2 / 2) • y3 (h - u)) - (u ^ 2 / 2) • y3 u)
    (B := fun u ↦ M₃ * u ^ 3 / 3) (B' := fun u ↦ M₃ * u ^ 2) (b := h / 2) (by positivity)
    (by simp [G, Ppos, Pneg]) (by simp)
    (fun u hu ↦ by
      have hquad : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 2) u (Set.Icc 0 (h / 2)) u :=
        (((hasDerivAt_pow 2 u).div_const 2).hasDerivWithinAt).congr_deriv (by ring)
      have hy0p : HasDerivWithinAt (fun s ↦ y (h - s)) ((-1 : ℝ) • y1 (h - u))
          (Set.Icc 0 (h / 2)) u := by
        simpa [y1] using hasDerivWithinAt_iterated_sub (k := 0) hh (by norm_num) hy hu
      have hy1p := hasDerivWithinAt_iterated_sub (k := 1) hh (by norm_num) hy hu
      have hy2p := hasDerivWithinAt_iterated_sub (k := 2) hh (by norm_num) hy hu
      have hPpos : HasDerivWithinAt Ppos (-((u ^ 2 / 2) • y3 (h - u))) (Set.Icc 0 (h / 2)) u :=
        ((hy0p.add ((hasDerivWithinAt_id u _).smul hy1p)).add (hquad.smul hy2p)).congr_deriv
          (by dsimp only [y1, y2, y3, id]; module)
      have hy0n : HasDerivWithinAt y (y1 u) (Set.Icc 0 (h / 2)) u := by
        simpa [y1] using hasDerivWithinAt_iterated_half (k := 0) hh (by norm_num) hy hu
      have hy1n := hasDerivWithinAt_iterated_half (k := 1) hh (by norm_num) hy hu
      have hy2n := hasDerivWithinAt_iterated_half (k := 2) hh (by norm_num) hy hu
      have hPneg : HasDerivWithinAt Pneg ((u ^ 2 / 2) • y3 u) (Set.Icc 0 (h / 2)) u :=
        ((hy0n.sub ((hasDerivWithinAt_id u _).smul hy1n)).add (hquad.smul hy2n)).congr_deriv
          (by dsimp only [y1, y2, y3, id]; module)
      exact (hPpos.sub hPneg).sub_const (y h - y 0))
    (fun u ↦ (((hasDerivAt_pow 3 u).const_mul M₃).div_const 3).congr_deriv (by ring))
    (fun u hu ↦ by
      have hu2 : 0 ≤ u ^ 2 / 2 := by positivity
      calc
        ‖-((u ^ 2 / 2) • y3 (h - u)) - (u ^ 2 / 2) • y3 u‖
            ≤ (u ^ 2 / 2) * ‖y3 (h - u)‖ + (u ^ 2 / 2) * ‖y3 u‖ := by
              refine (norm_sub_le _ _).trans_eq ?_
              rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu2]
        _ ≤ (u ^ 2 / 2) * M₃ + (u ^ 2 / 2) * M₃ := add_le_add
          (mul_le_mul_of_nonneg_left (hM₃ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) hu2)
          (mul_le_mul_of_nonneg_left (hM₃ _ ⟨hu.1, by linarith [hu.2]⟩) hu2)
        _ = M₃ * u ^ 2 := by ring)
  have hhalf : h - h / 2 = h / 2 := by ring
  have heq : y 0 + h • y1 (h / 2) - y h = G (h / 2) := by simp only [G, Ppos, Pneg, hhalf]; module
  rw [heq]; exact hres.trans_eq (by ring)

/-- Third-order local truncation bound for any stage `Y₁ : E` solving `Y₁ = y 0 + (h / 2) • f Y₁`
along a `C^3` solution `y` of `y' = f ∘ y` on `[0, h]` (`0 < h`, `(h / 2) * L ≤ θ < 1`):
`‖(y 0 + h • f Y₁) - y h‖ ≤ (L * M₂ / (8 * (1 - θ)) + M₃ / 24) * h ^ 3`. -/
theorem norm_implicitMidpoint_local_error_le_of_stage_eq {f : E → E} {y : ℝ → E}
    {L θ h M₂ M₃ : ℝ} {Y₁ : E} (hh : 0 < h) (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hθ_le : h / 2 * L ≤ θ) (hθ_lt : θ < 1)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 y (Set.Icc 0 h) t‖ ≤ M₃)
    (hY₁ : Y₁ = y 0 + (h / 2) • f Y₁) :
    ‖(y 0 + h • f Y₁) - y h‖ ≤ (L * M₂ / (8 * (1 - θ)) + M₃ / 24) * h ^ 3 := by
  have hmid_mem : h / 2 ∈ Set.Icc 0 h := ⟨by linarith, by linarith⟩
  have hy1_mid : iteratedDerivWithin 1 y (Set.Icc 0 h) (h / 2) = f (y (h / 2)) := by
    rw [iteratedDerivWithin_one]
    exact (hy_ode (h / 2) hmid_mem).derivWithin (uniqueDiffOn_Icc hh (h / 2) hmid_mem)
  have hquad : ‖y 0 + (h / 2) • f (y (h / 2)) - y (h / 2)‖ ≤ M₂ / 8 * h ^ 2 := by
    simpa [hy1_mid] using norm_midpoint_quad_remainder_le hh hy hM₂
  have hcubic : ‖y 0 + h • f (y (h / 2)) - y h‖ ≤ M₃ / 24 * h ^ 3 := by
    simpa [hy1_mid] using norm_midpoint_cubic_remainder_le hh hy hM₃
  have hstage_split : Y₁ - y (h / 2) =
      (h / 2) • (f Y₁ - f (y (h / 2))) + (y 0 + (h / 2) • f (y (h / 2)) - y (h / 2)) := by
    nth_rw 1 [hY₁]; rw [smul_sub]; abel
  have hstage_self : ‖Y₁ - y (h / 2)‖ ≤ θ * ‖Y₁ - y (h / 2)‖ + M₂ / 8 * h ^ 2 := by
    have hnorm := (hstage_split ▸ norm_add_le ((h / 2) • (f Y₁ - f (y (h / 2))))
      (y 0 + (h / 2) • f (y (h / 2)) - y (h / 2)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
    linarith [mul_le_mul_of_nonneg_left (hf Y₁ (y (h / 2))) (show 0 ≤ h / 2 by positivity),
      mul_le_mul_of_nonneg_right hθ_le (norm_nonneg (Y₁ - y (h / 2)))]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hstage_err : ‖Y₁ - y (h / 2)‖ ≤ M₂ / (8 * (1 - θ)) * h ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have herr_split : (y 0 + h • f Y₁) - y h =
      h • (f Y₁ - f (y (h / 2))) + (y 0 + h • f (y (h / 2)) - y h) := by rw [smul_sub]; abel
  have hnorm2 := herr_split ▸ norm_add_le (h • (f Y₁ - f (y (h / 2))))
    (y 0 + h • f (y (h / 2)) - y h)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hnorm2
  have hfl := mul_le_mul_of_nonneg_left
    ((hf Y₁ (y (h / 2))).trans (mul_le_mul_of_nonneg_left hstage_err hL)) hh.le
  have hcomb : h * (L * (M₂ / (8 * (1 - θ)) * h ^ 2)) + M₃ / 24 * h ^ 3 =
      (L * M₂ / (8 * (1 - θ)) + M₃ / 24) * h ^ 3 := by ring
  linarith
section Complete
variable [CompleteSpace E]
/-- The unique contraction stage `Y₁` of `implicitMidpointTableau` at `(h, y₀)` satisfies
`Y₁ = y₀ + (h / 2) • f Y₁`. -/
theorem implicitMidpointTableau_stages_zero_eq {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * implicitMidpointTableau.rowSumNorm * L ≤ θ) (y₀ : E) :
    implicitMidpointTableau.stages hf hL hθ hh y₀ 0 =
      y₀ + (h / 2) • f (implicitMidpointTableau.stages hf hL hθ hh y₀ 0) := by
  simpa [smul_smul, div_eq_mul_inv] using implicitMidpointTableau.stages_apply_eq hf hL hθ hh y₀ 0

/-- For any `C^3` Banach-space solution `y` of `y' = f ∘ y` on `[0, h]` (`0 < h`) with
`h / 2 * L ≤ θ < 1`, the unique Implicit Midpoint contraction stage `Y₁` at `(h, y 0)` satisfies
`Y₁ = y 0 + (h / 2) • f Y₁` and
`‖(y 0 + h • f Y₁) - y h‖ ≤ (L * M₂ / (8 * (1 - θ)) + M₃ / 24) * h ^ 3`. -/
theorem norm_implicitMidpoint_stages_local_error_le {f : E → E} {y : ℝ → E}
    {L θ h M₂ M₃ : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hθ_le : h / 2 * L ≤ θ) (hθ_lt : θ < 1)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 y (Set.Icc 0 h) t‖ ≤ M₃) :
    let hθ : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans (by positivity) hθ_le, hθ_lt⟩
    let hh_contr : |h| * implicitMidpointTableau.rowSumNorm * L ≤ θ := by
      rw [abs_of_pos hh, implicitMidpointTableau_rowSumNorm]; linarith
    let Y₁ := implicitMidpointTableau.stages hf hL hθ hh_contr (y 0) 0
    Y₁ = y 0 + (h / 2) • f Y₁ ∧
      ‖(y 0 + h • f Y₁) - y h‖ ≤ (L * M₂ / (8 * (1 - θ)) + M₃ / 24) * h ^ 3 := by
  intro hθ hh_contr Y₁
  have hY₁ := implicitMidpointTableau_stages_zero_eq hf hL hθ hh_contr (y 0)
  exact ⟨hY₁,
    norm_implicitMidpoint_local_error_le_of_stage_eq hh hL hf hθ_le hθ_lt hy hy_ode hM₂ hM₃ hY₁⟩
end Complete
end ImplicitMidpointConsistency

/-! ### Gottlieb–Shu–Osher Strong Stability Preserving Runge–Kutta -/
section ForwardEulerStep
variable {V : Type*} [AddCommMonoid V] [Module ℝ V]
/-- The forward-Euler step `E_τ(u) = u + τ • L(u)` associated with `L : V → V` and step `τ : ℝ`. -/
@[expose] def forwardEulerStep (L : V → V) (τ : ℝ) (u : V) : V := u + τ • L u

/-- Definitional unfolding of `forwardEulerStep`. -/
lemma forwardEulerStep_def (L : V → V) : forwardEulerStep L = fun τ u ↦ u + τ • L u := rfl

/-- Evaluation formula for `forwardEulerStep`. -/
@[simp, grind =] lemma forwardEulerStep_apply (L : V → V) (τ : ℝ) (u : V) :
    forwardEulerStep L τ u = u + τ • L u := rfl
end ForwardEulerStep

section StrongStabilityPreserving
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Shu–Osher stage sequence advancing `u^{(0)} = u₀` recursively via
`u^{(i+1)} = ∑_{k=0}^i (α_{i+1, k} • u^{(k)} + (Δt * β_{i+1, k}) • L(u^{(k)}))`. -/
@[expose] def shuOsherStages (α β : ℕ → ℕ → ℝ) (L : V → V) (Δt : ℝ) (u₀ : V) : ℕ → V
  | 0 => u₀
  | i + 1 => ∑ k : Fin (i + 1),
      (α (i + 1) k • shuOsherStages α β L Δt u₀ k +
        (Δt * β (i + 1) k) • L (shuOsherStages α β L Δt u₀ k))

/-- Base stage `i = 0` of `shuOsherStages` equals the initial state `u₀`. -/
@[simp, grind =] lemma shuOsherStages_zero (α β : ℕ → ℕ → ℝ) (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages α β L Δt u₀ 0 = u₀ := by rw [shuOsherStages]

/-- Recursive step `i + 1` of `shuOsherStages`. -/
@[simp, grind =] lemma shuOsherStages_succ (α β : ℕ → ℕ → ℝ) (L : V → V) (Δt : ℝ) (u₀ : V) (i : ℕ) :
    shuOsherStages α β L Δt u₀ (i + 1) = ∑ k : Fin (i + 1),
      (α (i + 1) k • shuOsherStages α β L Δt u₀ k +
        (Δt * β (i + 1) k) • L (shuOsherStages α β L Δt u₀ k)) := by rw [shuOsherStages]

/-- **Gottlieb–Shu–Osher Strong Stability Preserving Runge–Kutta Theorem**: if `J : V → ℝ` is
convex on `V` and forward Euler `E_τ(u) = u + τ • L u` satisfies `J (E_τ u) ≤ J u` for all
`τ ∈ [0, τ_FE]`, then any `s`-stage Shu–Osher recursion with non-negative convex weights `α_{ik}`,
non-negative `β_{ik}`, and pairwise CFL condition `Δt * β_{ik} ≤ τ_FE * α_{ik}` (`0 ≤ Δt`)
satisfies `J (u^{(i)}) ≤ J u₀` for every `0 ≤ i ≤ s`. -/
theorem gottlieb_shu_osher_ssp {J : V → ℝ} {L : V → V} {α β : ℕ → ℕ → ℝ}
    {τ_FE Δt : ℝ} {s : ℕ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt) (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    ∀ i ≤ s, J (shuOsherStages α β L Δt u₀ i) ≤ J u₀ := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let τ : Fin (m + 1) → ℝ := fun k ↦
        if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k
      have hterm : ∀ k : Fin (m + 1),
          α (m + 1) k • shuOsherStages α β L Δt u₀ k +
              (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k) =
            α (m + 1) k • forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k) := fun k ↦ by
        by_cases hα0 : α (m + 1) k = 0
        · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
            (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
            (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))
          simp [τ, hα0, hΔβ0]
        · simp only [τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hα0]
      let v : Fin (m + 1) → V := fun k ↦ forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k)
      have hstage_eq : shuOsherStages α β L Δt u₀ (m + 1) = ∑ k : Fin (m + 1), α (m + 1) k • v k :=
        (shuOsherStages_succ α β L Δt u₀ m).trans (Finset.sum_congr rfl fun k _ ↦ hterm k)
      have hjensen : J (∑ k : Fin (m + 1), α (m + 1) k • v k) ≤
          ∑ k : Fin (m + 1), α (m + 1) k • J (v k) :=
        hJ.map_sum_le (fun k _ ↦ hα_nonneg (m + 1) hm1 hi k)
          (hα_sum (m + 1) hm1 hi) (fun _ _ ↦ Set.mem_univ _)
      have hsum_le : (∑ k : Fin (m + 1), α (m + 1) k • J (v k)) ≤
          ∑ k : Fin (m + 1), α (m + 1) k • J u₀ := Finset.sum_le_sum fun k _ ↦ by
        simp only [smul_eq_mul]
        rcases (hα_nonneg (m + 1) hm1 hi k).eq_or_lt with hα0 | hα_pos
        · simp [← hα0]
        · have hτ_mem : τ k ∈ Set.Icc 0 τ_FE := by
            simp only [τ, hα_pos.ne', ↓reduceIte, Set.mem_Icc]
            exact ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
              (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩
          exact mul_le_mul_of_nonneg_left ((hFE (τ k) hτ_mem _).trans
            (ih k k.isLt ((Nat.le_of_lt_succ k.isLt).trans (Nat.le_of_succ_le hi)))) hα_pos.le
      rw [hstage_eq]; refine hjensen.trans (hsum_le.trans_eq ?_)
      simp_rw [smul_eq_mul, ← Finset.sum_mul, hα_sum (m + 1) hm1 hi, one_mul]

/-- Final-stage strong stability corollary `J (u^{(s)}) ≤ J u₀` of `gottlieb_shu_osher_ssp`. -/
theorem gottlieb_shu_osher_ssp_final {J : V → ℝ} {L : V → V} {α β : ℕ → ℕ → ℝ}
    {τ_FE Δt : ℝ} {s : ℕ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt) (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    J (shuOsherStages α β L Δt u₀ s) ≤ J u₀ :=
  gottlieb_shu_osher_ssp u₀ hJ hFE hα_nonneg hα_sum hβ_nonneg hΔt hcfl s le_rfl

/-- Convex-combination coefficients `α_{ik}` of the optimal 3-stage, 3rd-order Shu–Osher scheme. -/
@[expose] noncomputable def shuOsherRK3Alpha : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 0 => 3 / 4 | 2, 1 => 1 / 4 | 3, 0 => 1 / 3 | 3, 2 => 2 / 3 | _, _ => 0

/-- Forward-Euler coefficients `β_{ik}` of the optimal 3-stage, 3rd-order Shu–Osher scheme. -/
@[expose] noncomputable def shuOsherRK3Beta : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 1 => 1 / 4 | 3, 2 => 2 / 3 | _, _ => 0

private lemma shuOsherRK3_coeff_props (i k : ℕ) :
    0 ≤ shuOsherRK3Alpha i k ∧ 0 ≤ shuOsherRK3Beta i k ∧
      shuOsherRK3Beta i k ≤ shuOsherRK3Alpha i k := by
  match i, k with
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => norm_num [shuOsherRK3Alpha, shuOsherRK3Beta]
  | 0, _ | 1, _ + 1 | 2, _ + 2 | 3, _ + 3 | _ + 4, _ => simp [shuOsherRK3Alpha, shuOsherRK3Beta]

private lemma shuOsherRK3Alpha_sum_eq_one {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (∑ k : Fin i, shuOsherRK3Alpha i k) = 1 := by
  interval_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, shuOsherRK3Alpha] <;> norm_num

/-- **Optimal 3-Stage Order-3 Shu–Osher Strong Stability**: under `0 ≤ Δt` and `Δt ≤ τ_FE`, all
stages `0 ≤ i ≤ 3` (and in particular `i = 3`) preserve any convex functional `J : V → ℝ`
stabilized by forward Euler on `[0, τ_FE]`. -/
theorem shuOsherRK3_strong_stability {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    (∀ i ≤ 3, J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) ≤ J u₀) ∧
      J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3) ≤ J u₀ := by
  have hall : ∀ i ≤ 3, J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) ≤ J u₀ :=
    gottlieb_shu_osher_ssp u₀ hJ hFE
      (fun i _ _ k ↦ (shuOsherRK3_coeff_props i k).1)
      (fun _ hi1 hi3 ↦ shuOsherRK3Alpha_sum_eq_one hi1 hi3)
      (fun i _ _ k ↦ (shuOsherRK3_coeff_props i k).2.1) hΔt_nonneg
      (fun i _ _ k ↦ (mul_le_mul_of_nonneg_right hΔt_le (shuOsherRK3_coeff_props i k).2.1).trans
        (mul_le_mul_of_nonneg_left (shuOsherRK3_coeff_props i k).2.2 (hΔt_nonneg.trans hΔt_le)))
  exact ⟨hall, hall 3 le_rfl⟩

private lemma shuOsherRK3_stage_one (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 = u₀ + Δt • L u₀ := by
  rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one]; simp [shuOsherRK3Alpha, shuOsherRK3Beta]

private lemma shuOsherRK3_stage_two (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 =
      u₀ + (Δt / 4) • L u₀ + (Δt / 4) •
        L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) := by
  rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    shuOsherStages_zero]
  nth_rw 1 [shuOsherRK3_stage_one]
  simp only [shuOsherRK3Alpha, shuOsherRK3Beta, mul_zero, zero_smul, add_zero]; module

/-- For every `L : V → V`, `Δt : ℝ`, and `u₀ : V`, the first three Shu–Osher stages
`(u^{(0)}, u^{(1)}, u^{(2)})` solve the stage equation of `shuOsherRK3Tableau`. -/
theorem shuOsherRK3Tableau_isStageSolution (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherRK3Tableau.IsStageSolution L Δt u₀
      (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) := by
  rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_three]
  fin_cases i
  · simp [shuOsherRK3Tableau]
  · simp [shuOsherRK3Tableau, shuOsherRK3Alpha, shuOsherRK3Beta]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), shuOsherRK3Tableau_matrix_two_zero,
      shuOsherRK3Tableau_matrix_two_one, zero_smul, add_zero, shuOsherStages_zero,
      shuOsherRK3_stage_two]
    module

/-- For every `L : V → V`, `Δt : ℝ`, and `u₀ : V`, the 3-stage Shu–Osher output `u^{(3)}` equals
the Butcher stage readout of `shuOsherRK3Tableau`. -/
theorem shuOsherStages_three_eq_stageOut (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 =
      shuOsherRK3Tableau.stageOut L Δt u₀
        (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) := by
  rw [shuOsherStages_succ (i := 2), Fin.sum_univ_three, ButcherTableau.stageOut_apply,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two, shuOsherRK3Alpha,
    shuOsherRK3Beta, mul_zero, zero_smul, add_zero, shuOsherStages_zero, shuOsherRK3_stage_two]
  module
end StrongStabilityPreserving
