module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.GradientFlow.Slope

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Growth Functions, Taylor-Like Model Functions, and Metric Stationarity

This module develops the Drusvyatskiy--Ioffe--Lewis theory of growth functions, Taylor-like model
functions, Ekeland perturbation bounds, and subsequence convergence to metric-stationary points on
complete metric spaces, together with smooth Fréchet-differentiable specializations on real normed
and Banach spaces.

- **Growth functions and proper growth functions (`TauCeti.IsGrowthFunction`,
  `TauCeti.IsProperGrowthFunction`)**: one-sided $C^1$ growth bounds $\zeta \colon \mathbb{R} \to
  \mathbb{R}$ vanishing to first order at $0$ ($\zeta(0) = 0$, $\zeta'_+(0) = 0$) with strictly
  positive derivative on $(0, \infty)$, monotonicity, right-continuity, superlinear ratio decay
  $\zeta(t) / t \to 0^+$, properness ($\zeta'(t) \to 0$ and $\zeta(t) / \zeta'(t) \to 0$ as
  $t \to 0^+$), and canonical power models $t \mapsto c t^2$ and $t \mapsto c t^p$ ($c > 0$,
  $p > 1$).
- **Limiting metric slope and metric stationarity (`TauCeti.limitingSlope`,
  `TauCeti.IsMetricStationary`)**: lower semicontinuous regularization of
  `TauCeti.descendingSlope` along graph-convergent nets (`𝓝 x ⊓ comap φ (𝓝 (φ x))`), dominance by
  the local descending slope, sequential upper bounds, vanishing at local minima, and exact
  identification with `‖fderiv ℝ f x‖ₑ` for $C^1$ real-valued functions on real normed spaces.
- **Ekeland perturbation theorem for Taylor-like model functions
  (`TauCeti.descendingSlope_eq_zero_of_taylorModel_min`, `TauCeti.ekeland_taylorModel`,
  `TauCeti.ekeland_taylorModel_ereal`)**: exact stationarity when a model minimizer coincides with
  the expansion center, and quantitative point-proximity, value-proximity, and descending-slope
  estimates when $x^+ \neq x$, for both real-valued and extended-real model functions.
- **Subsequence convergence to metric-stationary points
  (`TauCeti.isMetricStationary_of_taylorModel_seq`,
  `TauCeti.isMetricStationary_of_taylorModel_seq_ereal`,
  `TauCeti.isMetricStationary_of_taylorModel_seq_continuous`,
  `TauCeti.fderiv_eq_zero_of_taylorModel_seq`)**: convergence of cluster points of model-based
  minimization iterates with vanishing step sizes to metric-stationary points on complete metric
  spaces and to Fréchet critical points on real Banach spaces.
- **Non-vacuity and sharpness witnesses
  (`TauCeti.exists_nontrivial_taylorModel_seq_euclidean_fin_two`,
  `TauCeti.not_descendingSlope_zero_without_deriv_zero_growth`)**: an explicit non-degenerate
  quadratic model sequence on `EuclideanSpace ℝ (Fin 2)` with $u_{k+1} \neq u_k$ at every step,
  and a counterexample on $\mathbb{R}$ showing necessity of $\zeta'_+(0) = 0$.

## Main declarations

- `TauCeti.IsGrowthFunction`, `TauCeti.IsProperGrowthFunction`: growth and proper growth functions.
- `TauCeti.isGrowthFunction_mul_sq`, `TauCeti.isGrowthFunction_mul_rpow`,
  `TauCeti.isProperGrowthFunction_mul_sq`, `TauCeti.isProperGrowthFunction_mul_rpow`: quadratic and
  power growth models.
- `TauCeti.limitingSlope`, `TauCeti.IsMetricStationary`,
  `TauCeti.limitingSlope_coe_eq_enorm_fderiv`,
  `TauCeti.isMetricStationary_coe_iff_fderiv_eq_zero`: limiting metric slope and metric
  stationarity.
- `TauCeti.descendingSlope_eq_zero_of_taylorModel_min`, `TauCeti.fderiv_eq_zero_of_taylorModel_min`,
  `TauCeti.ekeland_taylorModel`, `TauCeti.descendingSlope_eq_zero_of_taylorModel_min_ereal`,
  `TauCeti.ekeland_taylorModel_ereal`: Ekeland perturbation theorem for Taylor-like models.
- `TauCeti.isMetricStationary_of_taylorModel_seq`,
  `TauCeti.isMetricStationary_of_taylorModel_seq_ereal`,
  `TauCeti.isMetricStationary_of_taylorModel_seq_continuous`,
  `TauCeti.isMetricStationary_of_taylorModel_seq_continuous_ereal`,
  `TauCeti.fderiv_eq_zero_of_taylorModel_seq`: subsequence convergence to metric-stationary and
  critical points.
- `TauCeti.exists_nontrivial_taylorModel_seq_euclidean_fin_two`,
  `TauCeti.not_descendingSlope_zero_without_deriv_zero_growth`: non-vacuity and sharpness
  witnesses.

## References

* Flavia Esposito, Laura Selicato, Caterina Sportelli, *Theoretical aspects in penalty
  hyperparameters optimization*, arXiv:2301.13542 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Growth functions and proper growth functions -/

section GrowthFunction

/-- A real function `ζ : ℝ → ℝ` is a *growth function* if `ζ 0 = 0`, it has right derivative `0`
at `0` on `Set.Ici 0`, and on `Set.Ioi 0` it is differentiable with strictly positive derivative. -/
def IsGrowthFunction (ζ : ℝ → ℝ) : Prop :=
  ζ 0 = 0 ∧ HasDerivWithinAt ζ 0 (Ici 0) 0 ∧
    ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ζ t ∧ 0 < deriv ζ t

/-- Definitional equality expanding `TauCeti.IsGrowthFunction ζ`. -/
theorem isGrowthFunction_def (ζ : ℝ → ℝ) :
    IsGrowthFunction ζ = (ζ 0 = 0 ∧ HasDerivWithinAt ζ 0 (Ici 0) 0 ∧
      ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ζ t ∧ 0 < deriv ζ t) := rfl

/-- Simp characterization of `TauCeti.IsGrowthFunction ζ`. -/
@[simp, grind =] theorem isGrowthFunction_iff {ζ : ℝ → ℝ} :
    IsGrowthFunction ζ ↔ ζ 0 = 0 ∧ HasDerivWithinAt ζ 0 (Ici 0) 0 ∧
      ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ζ t ∧ 0 < deriv ζ t := Iff.rfl

/-- Every growth function vanishes at `0`. -/
theorem IsGrowthFunction.map_zero {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) : ζ 0 = 0 := hζ.1

/-- Every growth function has right derivative `0` at `0` within `Set.Ici 0`. -/
theorem IsGrowthFunction.hasDerivWithinAt_zero {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) :
    HasDerivWithinAt ζ 0 (Ici 0) 0 := hζ.2.1

/-- Every growth function is differentiable at every strictly positive real `t`. -/
theorem IsGrowthFunction.differentiableAt_of_pos {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) {t : ℝ}
    (ht : 0 < t) : DifferentiableAt ℝ ζ t := (hζ.2.2 t ht).1

/-- Every growth function has strictly positive derivative at every `t > 0`. -/
theorem IsGrowthFunction.deriv_pos {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) {t : ℝ} (ht : 0 < t) :
    0 < deriv ζ t := (hζ.2.2 t ht).2

/-- The right derivative of a growth function within `Set.Ici 0` vanishes at `0`. -/
theorem IsGrowthFunction.derivWithin_Ici_zero {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) :
    derivWithin ζ (Ici 0) 0 = 0 :=
  hζ.hasDerivWithinAt_zero.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Every growth function has derivative `derivWithin ζ (Set.Ici 0) t` within `Set.Ici 0` at every
`t ≥ 0`. -/
theorem IsGrowthFunction.hasDerivWithinAt_Ici {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt ζ (derivWithin ζ (Ici 0) t) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hζ.derivWithin_Ici_zero]; exact hζ.hasDerivWithinAt_zero
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]
    exact (hζ.differentiableAt_of_pos hpos).hasDerivAt.hasDerivWithinAt

/-- The derivative of a growth function within `Set.Ici 0` is nonnegative at every `t ≥ 0`. -/
theorem IsGrowthFunction.derivWithin_Ici_nonneg {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ derivWithin ζ (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hζ.derivWithin_Ici_zero]
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]; exact (hζ.deriv_pos hpos).le

/-- Every growth function is continuous on `Set.Ici 0`. -/
theorem IsGrowthFunction.continuousOn_Ici {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) :
    ContinuousOn ζ (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · exact hζ.hasDerivWithinAt_zero.continuousWithinAt
  · exact (hζ.differentiableAt_of_pos hpos).continuousAt.continuousWithinAt

/-- Every growth function is strictly increasing on `Set.Ici 0`. -/
theorem IsGrowthFunction.strictMonoOn_Ici {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) :
    StrictMonoOn ζ (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hζ.continuousOn_Ici fun _ ht ↦
    hζ.deriv_pos (by rw [interior_Ici] at ht; exact ht)

/-- Every growth function is strictly positive on `(0, ∞)`. -/
theorem IsGrowthFunction.pos_of_pos {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) {t : ℝ} (ht : 0 < t) :
    0 < ζ t := by
  simpa only [hζ.map_zero] using hζ.strictMonoOn_Ici self_mem_Ici ht.le ht

/-- Every growth function is nonnegative on `[0, ∞)`. -/
theorem IsGrowthFunction.nonneg_of_nonneg {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ ζ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hζ.map_zero]
  · exact (hζ.pos_of_pos hpos).le

/-- Every growth function tends to `0` along `𝓝[≥] 0`. -/
theorem IsGrowthFunction.tendsto_Ici_zero {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) :
    Tendsto ζ (𝓝[≥] 0) (𝓝 0) := by
  simpa only [hζ.map_zero] using hζ.hasDerivWithinAt_zero.continuousWithinAt.tendsto

/-- Every growth function tends to `0` along `𝓝[>] 0`. -/
theorem IsGrowthFunction.tendsto_zero_right {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) :
    Tendsto ζ (𝓝[>] 0) (𝓝 0) :=
  hζ.tendsto_Ici_zero.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- For every growth function `ζ`, the ratio `ζ t / t` tends to `0` as `t → 0⁺`. -/
theorem IsGrowthFunction.tendsto_div_id_zero_right {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) :
    Tendsto (fun t ↦ ζ t / t) (𝓝[>] 0) (𝓝 0) := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hζ.hasDerivWithinAt_zero
  have hsub : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
  rw [hsub] at hslope
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
  simp [slope_def_field, hζ.map_zero]

/-- Constructor for `TauCeti.IsGrowthFunction` from a globally differentiable function vanishing to
first order at `0` with strictly positive derivative on `(0, ∞)`. -/
theorem IsGrowthFunction.of_differentiable {ζ : ℝ → ℝ} (hdiff : Differentiable ℝ ζ)
    (h0 : ζ 0 = 0) (hd0 : deriv ζ 0 = 0) (hpos : ∀ t > 0, 0 < deriv ζ t) :
    IsGrowthFunction ζ := by
  refine ⟨h0, ?_, fun t ht ↦ ⟨hdiff t, hpos t ht⟩⟩
  have hd : HasDerivAt ζ (deriv ζ 0) 0 := (hdiff 0).hasDerivAt
  rw [hd0] at hd
  exact hd.hasDerivWithinAt

/-- For any `c > 0`, the quadratic map `t ↦ c * t ^ 2` is a growth function. -/
theorem isGrowthFunction_mul_sq {c : ℝ} (hc : 0 < c) :
    IsGrowthFunction (fun t : ℝ ↦ c * t ^ 2) := by
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * (2 * t)) t := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      (hasDerivAt_pow 2 t).const_mul c
  refine IsGrowthFunction.of_differentiable (fun t ↦ (hderiv t).differentiableAt) (by ring)
    (by rw [(hderiv 0).deriv]; ring) fun t ht ↦ ?_
  rw [(hderiv t).deriv]
  positivity

/-- For any `c > 0` and `p > 1`, the power map `t ↦ c * t ^ p` is a growth function. -/
theorem isGrowthFunction_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 1 < p) :
    IsGrowthFunction (fun t : ℝ ↦ c * t ^ p) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h0 : c * (0 : ℝ) ^ p = 0 := by rw [Real.zero_rpow hp0, mul_zero]
  have hhd0 : HasDerivWithinAt (fun t : ℝ ↦ c * t ^ p) 0 (Ici 0) 0 := by
    have hsub : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
    rw [hasDerivWithinAt_iff_tendsto_slope, hsub]
    have hcont : Continuous (fun t : ℝ ↦ c * t ^ (p - 1)) :=
      continuous_const.mul (Real.continuous_rpow_const hp1.le)
    have hlim : Tendsto (fun t : ℝ ↦ c * t ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ ↦ c * t ^ (p - 1)) (𝓝[>] 0) (𝓝 (c * (0 : ℝ) ^ (p - 1))) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [Real.zero_rpow hp1.ne', mul_zero] using ht0
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    rw [slope_def_field, h0, sub_zero, sub_zero, mul_div_assoc, Real.rpow_sub ht, Real.rpow_one]
  refine ⟨h0, hhd0, fun t (ht : 0 < t) ↦ ?_⟩
  have hdt : HasDerivAt (fun s : ℝ ↦ c * s ^ p) (c * (p * t ^ (p - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul c
  refine ⟨hdt.differentiableAt, ?_⟩
  rw [hdt.deriv]
  exact mul_pos hc (mul_pos (by linarith) (Real.rpow_pos_of_pos ht _))

/-- A growth function `ζ : ℝ → ℝ` is *proper* if both `deriv ζ t → 0` and `ζ t / deriv ζ t → 0` as
`t → 0⁺`. -/
def IsProperGrowthFunction (ζ : ℝ → ℝ) : Prop :=
  IsGrowthFunction ζ ∧ Tendsto (deriv ζ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t ↦ ζ t / deriv ζ t) (𝓝[>] 0) (𝓝 0)

/-- Definitional equality expanding `TauCeti.IsProperGrowthFunction ζ`. -/
theorem isProperGrowthFunction_def (ζ : ℝ → ℝ) :
    IsProperGrowthFunction ζ = (IsGrowthFunction ζ ∧ Tendsto (deriv ζ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t ↦ ζ t / deriv ζ t) (𝓝[>] 0) (𝓝 0)) := rfl

/-- Simp characterization of `TauCeti.IsProperGrowthFunction ζ`. -/
@[simp, grind =] theorem isProperGrowthFunction_iff {ζ : ℝ → ℝ} :
    IsProperGrowthFunction ζ ↔ IsGrowthFunction ζ ∧ Tendsto (deriv ζ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t ↦ ζ t / deriv ζ t) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Every proper growth function is a growth function. -/
theorem IsProperGrowthFunction.toIsGrowthFunction {ζ : ℝ → ℝ} (hζ : IsProperGrowthFunction ζ) :
    IsGrowthFunction ζ := hζ.1

/-- For a proper growth function `ζ`, `deriv ζ t → 0` as `t → 0⁺`. -/
theorem IsProperGrowthFunction.tendsto_deriv_zero_right {ζ : ℝ → ℝ}
    (hζ : IsProperGrowthFunction ζ) : Tendsto (deriv ζ) (𝓝[>] 0) (𝓝 0) := hζ.2.1

/-- For a proper growth function `ζ`, `ζ t / deriv ζ t → 0` as `t → 0⁺`. -/
theorem IsProperGrowthFunction.tendsto_div_deriv_zero_right {ζ : ℝ → ℝ}
    (hζ : IsProperGrowthFunction ζ) : Tendsto (fun t ↦ ζ t / deriv ζ t) (𝓝[>] 0) (𝓝 0) := hζ.2.2

/-- For a proper growth function `ζ`, `derivWithin ζ (Set.Ici 0)` tends to `0` along `𝓝[≥] 0`. -/
theorem IsProperGrowthFunction.tendsto_derivWithin_Ici_zero {ζ : ℝ → ℝ}
    (hζ : IsProperGrowthFunction ζ) : Tendsto (derivWithin ζ (Ici 0)) (𝓝[≥] 0) (𝓝 0) := by
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext t; simp [le_iff_eq_or_lt, eq_comm]
  rw [hIci, nhdsWithin_insert, tendsto_sup]
  refine ⟨?_, ?_⟩
  · simpa only [← hIci, hζ.toIsGrowthFunction.derivWithin_Ici_zero] using
      (tendsto_pure_nhds (derivWithin ζ (Ici 0)) 0)
  · rw [← hIci]
    refine hζ.tendsto_deriv_zero_right.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    exact (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).symm

/-- For any `c > 0`, the quadratic map `t ↦ c * t ^ 2` is a proper growth function. -/
theorem isProperGrowthFunction_mul_sq {c : ℝ} (hc : 0 < c) :
    IsProperGrowthFunction (fun t : ℝ ↦ c * t ^ 2) := by
  have hderiv (t : ℝ) : deriv (fun s : ℝ ↦ c * s ^ 2) t = c * (2 * t) := by
    have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (c * (2 * t)) t := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        (hasDerivAt_pow 2 t).const_mul c
    exact hd.deriv
  refine ⟨isGrowthFunction_mul_sq hc, ?_, ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ c * (2 * t)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ c * (2 * t)) := by fun_prop
      simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr fun t ↦ (hderiv t).symm
  · have hlim : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t / 2) := by fun_prop
      simpa only [zero_div] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    dsimp only
    rw [hderiv t]
    have hc0 : c ≠ 0 := hc.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp

/-- For any `c > 0` and `p > 1`, the power map `t ↦ c * t ^ p` is a proper growth function. -/
theorem isProperGrowthFunction_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 1 < p) :
    IsProperGrowthFunction (fun t : ℝ ↦ c * t ^ p) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hderiv {t : ℝ} (ht : 0 < t) :
      deriv (fun s : ℝ ↦ c * s ^ p) t = c * (p * t ^ (p - 1)) :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul c).deriv
  refine ⟨isGrowthFunction_mul_rpow hc hp, ?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ c * (p * t ^ (p - 1))) :=
      continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const hp1.le))
    have hlim : Tendsto (fun t : ℝ ↦ c * (p * t ^ (p - 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hp1.ne', mul_zero] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hderiv ht).symm)
  · have hlim : Tendsto (fun t : ℝ ↦ t / p) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t / p) := by fun_prop
      simpa only [zero_div] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    dsimp only
    rw [hderiv ht, Real.rpow_sub ht, Real.rpow_one]
    have hc0 : c ≠ 0 := hc.ne'
    have ht0 : t ≠ 0 := ht.ne'
    have hrpow : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
    field_simp

end GrowthFunction

/-! ### Limiting metric slope and metric stationarity -/

section LimitingSlope

section EMetricSpace

variable {X : Type*} [EMetricSpace X] {φ : X → EReal} {x : X}

/-- The *limiting metric slope* (or *relaxed slope*) of `φ : X → EReal` at `x`: the lower limit of
`TauCeti.descendingSlope φ` along `y → x` with `φ y → φ x`. -/
def limitingSlope (φ : X → EReal) (x : X) : ℝ≥0∞ :=
  liminf (descendingSlope φ) (𝓝 x ⊓ comap φ (𝓝 (φ x)))

/-- Definitional formula for `TauCeti.limitingSlope`. -/
theorem limitingSlope_def (φ : X → EReal) (x : X) :
    limitingSlope φ x = liminf (descendingSlope φ) (𝓝 x ⊓ comap φ (𝓝 (φ x))) := rfl

/-- The limiting metric slope at `x` is at most the local descending slope at `x`. -/
theorem limitingSlope_le_descendingSlope : limitingSlope φ x ≤ descendingSlope φ x := by
  have hle : pure x ≤ 𝓝 x ⊓ comap φ (𝓝 (φ x)) :=
    le_inf (pure_le_nhds x) (tendsto_pure_nhds φ x).le_comap
  simpa only [limitingSlope_def, liminf_pure] using
    liminf_le_liminf_of_le (u := descendingSlope φ) hle

/-- If `u` tends to `x` and `φ ∘ u` tends to `φ x` along a filter `l`, then `limitingSlope φ x` is
at most the `liminf` of `descendingSlope φ ∘ u` along `l`. -/
theorem limitingSlope_le_of_tendsto {α : Type*} {l : Filter α} {u : α → X}
    (hu : Tendsto u l (𝓝 x)) (hφu : Tendsto (φ ∘ u) l (𝓝 (φ x))) :
    limitingSlope φ x ≤ liminf (fun n ↦ descendingSlope φ (u n)) l := by
  have hmap : map u l ≤ 𝓝 x ⊓ comap φ (𝓝 (φ x)) :=
    le_inf hu (by rw [← map_le_iff_le_comap, map_map]; exact hφu)
  rw [limitingSlope_def]
  exact (liminf_le_liminf_of_le hmap).trans_eq (liminf_comp (descendingSlope φ) u l)

/-- If along a nontrivial filter `l` we have `u → x`, `φ ∘ u → φ x`, and
`descendingSlope φ ∘ u → 0`, then `limitingSlope φ x = 0`. -/
theorem limitingSlope_eq_zero_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {u : α → X}
    (hu : Tendsto u l (𝓝 x)) (hφu : Tendsto (φ ∘ u) l (𝓝 (φ x)))
    (hslope : Tendsto (fun n ↦ descendingSlope φ (u n)) l (𝓝 0)) :
    limitingSlope φ x = 0 :=
  nonpos_iff_eq_zero.mp <| (limitingSlope_le_of_tendsto hu hφu).trans_eq hslope.liminf_eq

/-- The limiting metric slope vanishes at every local minimum. -/
theorem _root_.IsLocalMin.limitingSlope_eq_zero (h : IsLocalMin φ x) :
    limitingSlope φ x = 0 :=
  nonpos_iff_eq_zero.mp (limitingSlope_le_descendingSlope.trans_eq h.descendingSlope_eq_zero)

/-- The limiting metric slope of a constant energy vanishes everywhere. -/
@[simp] theorem limitingSlope_const (c : EReal) (x : X) : limitingSlope (fun _ ↦ c) x = 0 :=
  isLocalMin_const.limitingSlope_eq_zero

/-- A point `x` is *metric-stationary* for `φ : X → EReal` if its limiting metric slope vanishes:
`TauCeti.limitingSlope φ x = 0`. -/
def IsMetricStationary (φ : X → EReal) (x : X) : Prop := limitingSlope φ x = 0

/-- Definitional equality expanding `TauCeti.IsMetricStationary φ x`. -/
theorem isMetricStationary_def (φ : X → EReal) (x : X) :
    IsMetricStationary φ x = (limitingSlope φ x = 0) := rfl

/-- Simp characterization of `TauCeti.IsMetricStationary φ x`. -/
@[simp, grind =] theorem isMetricStationary_iff :
    IsMetricStationary φ x ↔ limitingSlope φ x = 0 := Iff.rfl

/-- Vanishing of the local descending slope at `x` implies metric stationarity at `x`. -/
theorem isMetricStationary_of_descendingSlope_eq_zero (h : descendingSlope φ x = 0) :
    IsMetricStationary φ x :=
  nonpos_iff_eq_zero.mp (limitingSlope_le_descendingSlope.trans_eq h)

/-- Every local minimum is metric-stationary. -/
theorem _root_.IsLocalMin.isMetricStationary (h : IsLocalMin φ x) : IsMetricStationary φ x :=
  h.limitingSlope_eq_zero

end EMetricSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- On a real normed space, if `f : E → ℝ` is Fréchet differentiable on a neighborhood of `x` with
`fderiv ℝ f` continuous at `x`, then the limiting metric slope of `f` at `x` equals
`‖fderiv ℝ f x‖ₑ`. -/
theorem limitingSlope_coe_eq_enorm_fderiv (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hc : ContinuousAt (fderiv ℝ f) x) :
    limitingSlope (fun y ↦ (f y : EReal)) x = ‖fderiv ℝ f x‖ₑ := by
  refine le_antisymm ?_ ?_
  · exact limitingSlope_le_descendingSlope.trans_eq hd.self_of_nhds.hasFDerivAt.descendingSlope_eq
  · have hlim : Tendsto (descendingSlope (fun y ↦ (f y : EReal))) (𝓝 x) (𝓝 ‖fderiv ℝ f x‖ₑ) := by
      refine (continuous_eNorm.continuousAt.comp hc).tendsto.congr' ?_
      filter_upwards [hd] with y hy
      exact hy.hasFDerivAt.descendingSlope_eq.symm
    rw [← hlim.liminf_eq, limitingSlope_def]
    exact liminf_le_liminf_of_le inf_le_left

/-- On a real normed space, for a function `f : E → ℝ` that is Fréchet differentiable near `x` with
`fderiv ℝ f` continuous at `x`, metric stationarity at `x` is equivalent to `fderiv ℝ f x = 0`. -/
theorem isMetricStationary_coe_iff_fderiv_eq_zero (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hc : ContinuousAt (fderiv ℝ f) x) :
    IsMetricStationary (fun y ↦ (f y : EReal)) x ↔ fderiv ℝ f x = 0 := by
  rw [isMetricStationary_iff, limitingSlope_coe_eq_enorm_fderiv hd hc, eNorm_eq_zero]

end NormedSpace

end LimitingSlope

/-! ### Ekeland perturbation theorem for Taylor-like model functions -/

section TaylorModelPerturbation

private lemma descendingSlope_le_add_derivWithin_Ici {X : Type*} [MetricSpace X] {f : X → ℝ}
    {ζ : ℝ → ℝ} (hζ : IsGrowthFunction ζ) {x x_hat : X} {c : ℝ} (hc : 0 ≤ c)
    (hstrict : ∀ z, z ≠ x_hat →
      f x_hat + ζ (dist x_hat x) ≤ f z + ζ (dist z x) + c * dist z x_hat) :
    descendingSlope (fun y ↦ (f y : EReal)) x_hat ≤
      ENNReal.ofReal (c + derivWithin ζ (Ici 0) (dist x_hat x)) := by
  set r : ℝ := dist x_hat x
  set g : ℝ := derivWithin ζ (Ici 0) r
  have hr : 0 ≤ r := dist_nonneg
  have hg_nonneg : 0 ≤ g := hζ.derivWithin_Ici_nonneg hr
  have hderiv : HasDerivWithinAt ζ g (Ici 0) r := hζ.hasDerivWithinAt_Ici hr
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      descendingSlope (fun y ↦ (f y : EReal)) x_hat ≤ ENNReal.ofReal (c + g + δ) := by
    have ho : ∀ᶠ t in 𝓝[Ici 0] r, |ζ t - ζ r - g * (t - r)| ≤ δ * |t - r| := by
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm _ g] using hderiv.isLittleO.bound hδ
    have hcont : Tendsto (fun z : X ↦ dist z x) (𝓝 x_hat) (𝓝[Ici 0] r) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.dist continuous_const).tendsto x_hat)
        (Eventually.of_forall fun _ ↦ dist_nonneg)
    refine descendingSlope_le_of_eventually_le ?_
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually ho), self_mem_nhdsWithin] with z hz hzne
    have hζ_diff : ζ (dist z x) - ζ r ≤ (g + δ) * dist x_hat z := by
      have h1 : ζ (dist z x) - ζ r - g * (dist z x - r) ≤ δ * |dist z x - r| :=
        (le_abs_self _).trans hz
      have h2 : g * (dist z x - r) ≤ g * |dist z x - r| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hg_nonneg
      have h3 : |dist z x - r| ≤ dist x_hat z := by
        rw [dist_comm x_hat z]; exact abs_dist_sub_le z x_hat x
      calc ζ (dist z x) - ζ r ≤ g * |dist z x - r| + δ * |dist z x - r| := by linarith
        _ = (g + δ) * |dist z x - r| := by ring
        _ ≤ (g + δ) * dist x_hat z := mul_le_mul_of_nonneg_left h3 (by linarith)
    have hf_diff : f x_hat - f z ≤ (c + g + δ) * dist x_hat z := by
      have hsz := hstrict z hzne
      rw [dist_comm z x_hat] at hsz
      linarith
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ c + g + δ)]
    exact ENNReal.ofReal_le_ofReal hf_diff
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (c + g + δ)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (c + g))) := by
    have hadd : Tendsto (fun δ : ℝ ↦ c + g + δ) (𝓝[>] 0) (𝓝 (c + g)) := by
      have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using tendsto_const_nhds.add hid
    exact (ENNReal.continuous_ofReal.tendsto (c + g)).comp hadd
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)

private lemma real_model_of_ereal_bounds {X : Type*} [MetricSpace X] {f : X → ℝ} {fx : X → EReal}
    {ζ : ℝ → ℝ} {x : X}
    (happrox : ∀ y, ((f y - ζ (dist y x) : ℝ) : EReal) ≤ fx y ∧
      fx y ≤ ((f y + ζ (dist y x) : ℝ) : EReal)) :
    (∀ y, ((fx y).toReal : EReal) = fx y) ∧
      ∀ y, |(fx y).toReal - f y| ≤ ζ (dist y x) := by
  have hcoe (y : X) : ((fx y).toReal : EReal) = fx y := by
    refine EReal.coe_toReal ?_ ?_
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (happrox y).2
    · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (happrox y).1
  refine ⟨hcoe, fun y ↦ ?_⟩
  have hlo : f y - ζ (dist y x) ≤ (fx y).toReal :=
    EReal.coe_le_coe_iff.mp ((happrox y).1.trans_eq (hcoe y).symm)
  have hhi : (fx y).toReal ≤ f y + ζ (dist y x) :=
    EReal.coe_le_coe_iff.mp ((hcoe y).trans_le (happrox y).2)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Exact-coincidence stationarity for Taylor-like model functions.** On any metric space `X`, if
`fx : X → ℝ` approximates `f : X → ℝ` around `x` with growth error `ζ (dist y x)` for a growth
function `ζ`, and `x` globally minimizes `fx`, then the descending slope of `f` at `x` vanishes. -/
theorem descendingSlope_eq_zero_of_taylorModel_min {X : Type*} [MetricSpace X] {f fx : X → ℝ}
    {ζ : ℝ → ℝ} {x : X} (hζ : IsGrowthFunction ζ)
    (happrox : ∀ y, |fx y - f y| ≤ ζ (dist y x)) (hmin : IsMinOn fx univ x) :
    descendingSlope (fun y ↦ (f y : EReal)) x = 0 := by
  have hfx_eq : fx x = f x := by
    have h0 := happrox x
    rw [dist_self, hζ.map_zero] at h0
    linarith [abs_nonpos_iff.mp h0]
  have hdiff (y : X) : f x - f y ≤ ζ (dist x y) := by
    have h1 : fx x ≤ fx y := hmin (mem_univ y)
    have h2 : fx y - f y ≤ ζ (dist y x) := (le_abs_self _).trans (happrox y)
    rw [dist_comm] at h2
    linarith
  have hbound (ε : ℝ) (hε : 0 < ε) :
      descendingSlope (fun y ↦ (f y : EReal)) x ≤ ENNReal.ofReal ε := by
    have hdist : Tendsto (fun y : X ↦ dist x y) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun y hy ↦ dist_pos.mpr (Ne.symm hy))
      have hc : Continuous (fun y : X ↦ dist x y) := continuous_const.dist continuous_id
      simpa only [dist_self] using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    have hsmall := (hζ.tendsto_div_id_zero_right.comp hdist).eventually (gt_mem_nhds hε)
    refine descendingSlope_le_of_eventually_le ?_
    filter_upwards [hsmall, self_mem_nhdsWithin] with y hy hne
    have hpos : 0 < dist x y := dist_pos.mpr (Ne.symm hne)
    have hζ_le : ζ (dist x y) ≤ ε * dist x y := (div_le_iff₀ hpos).mp hy.le
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul hε.le]
    exact ENNReal.ofReal_le_ofReal ((hdiff y).trans hζ_le)
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound))

/-- Under the hypotheses of `TauCeti.descendingSlope_eq_zero_of_taylorModel_min`, `x` is
metric-stationary for `f`. -/
theorem isMetricStationary_of_taylorModel_min {X : Type*} [MetricSpace X] {f fx : X → ℝ}
    {ζ : ℝ → ℝ} {x : X} (hζ : IsGrowthFunction ζ)
    (happrox : ∀ y, |fx y - f y| ≤ ζ (dist y x)) (hmin : IsMinOn fx univ x) :
    IsMetricStationary (fun y ↦ (f y : EReal)) x :=
  isMetricStationary_of_descendingSlope_eq_zero
    (descendingSlope_eq_zero_of_taylorModel_min hζ happrox hmin)

/-- **Smooth exact-coincidence stationarity.** On a real normed space `E`, if `f : E → ℝ` is
Fréchet differentiable at `x`, `fx : E → ℝ` approximates `f` around `x` with growth error
`ζ (dist y x)` for a growth function `ζ`, and `x` globally minimizes `fx`, then `fderiv ℝ f x = 0`.
-/
theorem fderiv_eq_zero_of_taylorModel_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f fx : E → ℝ} {ζ : ℝ → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hζ : IsGrowthFunction ζ)
    (happrox : ∀ y, |fx y - f y| ≤ ζ (dist y x)) (hmin : IsMinOn fx univ x) :
    fderiv ℝ f x = 0 := by
  have hslope := descendingSlope_eq_zero_of_taylorModel_min hζ happrox hmin
  rw [hf.hasFDerivAt.descendingSlope_eq, eNorm_eq_zero] at hslope
  exact hslope

/-- **Ekeland perturbation theorem for Taylor-like model functions.** On a complete metric space
`X`, let `f : X → ℝ` be lower semicontinuous, let `ζ` be a growth function, and let `fx : X → ℝ`
satisfy `|fx y - f y| ≤ ζ (dist y x)` for all `y`. If `x_plus ≠ x` globally minimizes `fx`, then
there exists `x_hat : X` satisfying simultaneous point-proximity, value-proximity, and
descending-slope bounds relative to `dist x_plus x`. -/
theorem ekeland_taylorModel {X : Type*} [MetricSpace X] [CompleteSpace X] {f fx : X → ℝ}
    {ζ : ℝ → ℝ} {x x_plus : X} (hf : LowerSemicontinuous f) (hζ : IsGrowthFunction ζ)
    (happrox : ∀ y, |fx y - f y| ≤ ζ (dist y x)) (hmin : IsMinOn fx univ x_plus)
    (hne : x_plus ≠ x) :
    ∃ x_hat : X,
      dist x_plus x_hat ≤ 2 * (ζ (dist x_plus x) / deriv ζ (dist x_plus x)) ∧
      f x_hat + ζ (dist x_hat x) ≤ f x_plus + ζ (dist x_plus x) ∧
      f x_hat ≤ f x_plus + ζ (dist x_plus x) ∧
      descendingSlope (fun y ↦ (f y : EReal)) x_hat ≤
        ENNReal.ofReal (deriv ζ (dist x_plus x) + derivWithin ζ (Ici 0) (dist x_hat x)) := by
  set d : ℝ := dist x_plus x
  have hd : 0 < d := dist_pos.mpr hne
  have hζd : 0 < ζ d := hζ.pos_of_pos hd
  have hζ'd : 0 < deriv ζ d := hζ.deriv_pos hd
  set φ : X → ℝ := fun y ↦ f y + ζ (dist y x)
  have hζ_cont : Continuous (fun y : X ↦ ζ (dist y x)) :=
    hζ.continuousOn_Ici.comp_continuous (continuous_id.dist continuous_const) fun _ ↦ dist_nonneg
  have hφ_lsc : LowerSemicontinuous φ := hf.add hζ_cont.lowerSemicontinuous
  have hφ_ge (y : X) : fx x_plus ≤ φ y := by
    have h1 : fx x_plus ≤ fx y := hmin (mem_univ y)
    have h2 : fx y - f y ≤ ζ (dist y x) := (le_abs_self _).trans (happrox y)
    dsimp only [φ]
    linarith
  have hφ_bdd : BddBelow (range φ) := ⟨fx x_plus, forall_mem_range.mpr hφ_ge⟩
  have _ : Nonempty X := ⟨x_plus⟩
  have hinf_ge : fx x_plus ≤ ⨅ y, φ y := le_ciInf hφ_ge
  have hε_pos : 0 < 2 * ζ d := by linarith
  have hlam_pos : 0 < 2 * (ζ d / deriv ζ d) := mul_pos two_pos (div_pos hζd hζ'd)
  have hratio : (2 * ζ d) / (2 * (ζ d / deriv ζ d)) = deriv ζ d := by
    have h1 : ζ d ≠ 0 := hζd.ne'
    have h2 : deriv ζ d ≠ 0 := hζ'd.ne'
    field_simp
  have happrox_min : φ x_plus ≤ (⨅ y, φ y) + 2 * ζ d := by
    have hsub : f x_plus - fx x_plus ≤ ζ d := by
      have h := happrox x_plus
      rw [abs_sub_comm] at h
      exact (le_abs_self _).trans h
    dsimp only [φ]
    linarith
  obtain ⟨x_hat, hle, hdist, hstrict⟩ :=
    ekeland_two_param hφ_lsc hφ_bdd hε_pos hlam_pos happrox_min
  rw [hratio] at hle hstrict
  have hval_sum : f x_hat + ζ (dist x_hat x) ≤ f x_plus + ζ d := by
    have hnn : 0 ≤ deriv ζ d * dist x_hat x_plus := mul_nonneg hζ'd.le dist_nonneg
    dsimp only [φ] at hle
    linarith
  have hval : f x_hat ≤ f x_plus + ζ d := by
    linarith [hζ.nonneg_of_nonneg (dist_nonneg (x := x_hat) (y := x))]
  have hslope := descendingSlope_le_add_derivWithin_Ici hζ hζ'd.le fun z hz ↦ (hstrict z hz).le
  exact ⟨x_hat, by rwa [dist_comm], hval_sum, hval, hslope⟩

/-- **Exact-coincidence stationarity for extended-real Taylor-like model functions.** If
`fx : X → EReal` satisfies the two-sided growth bound
`((f y - ζ (dist y x) : ℝ) : EReal) ≤ fx y ≤ ((f y + ζ (dist y x) : ℝ) : EReal)` for all `y` and
`x` globally minimizes `fx`, then the descending slope of `f` at `x` vanishes. -/
theorem descendingSlope_eq_zero_of_taylorModel_min_ereal {X : Type*} [MetricSpace X] {f : X → ℝ}
    {fx : X → EReal} {ζ : ℝ → ℝ} {x : X} (hζ : IsGrowthFunction ζ)
    (happrox : ∀ y, ((f y - ζ (dist y x) : ℝ) : EReal) ≤ fx y ∧
      fx y ≤ ((f y + ζ (dist y x) : ℝ) : EReal))
    (hmin : IsMinOn fx univ x) :
    descendingSlope (fun y ↦ (f y : EReal)) x = 0 := by
  obtain ⟨hcoe, habs⟩ := real_model_of_ereal_bounds happrox
  have hmin' : IsMinOn (fun y ↦ (fx y).toReal) univ x := fun y hy ↦
    EReal.coe_le_coe_iff.mp (by rw [hcoe x, hcoe y]; exact hmin hy)
  exact descendingSlope_eq_zero_of_taylorModel_min hζ habs hmin'

/-- **Ekeland perturbation theorem for extended-real Taylor-like model functions.** Reduces to
`TauCeti.ekeland_taylorModel` since the two-sided growth bound forces `fx` to be finite everywhere.
-/
theorem ekeland_taylorModel_ereal {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → ℝ}
    {fx : X → EReal} {ζ : ℝ → ℝ} {x x_plus : X} (hf : LowerSemicontinuous f)
    (hζ : IsGrowthFunction ζ)
    (happrox : ∀ y, ((f y - ζ (dist y x) : ℝ) : EReal) ≤ fx y ∧
      fx y ≤ ((f y + ζ (dist y x) : ℝ) : EReal))
    (hmin : IsMinOn fx univ x_plus) (hne : x_plus ≠ x) :
    ∃ x_hat : X,
      dist x_plus x_hat ≤ 2 * (ζ (dist x_plus x) / deriv ζ (dist x_plus x)) ∧
      f x_hat + ζ (dist x_hat x) ≤ f x_plus + ζ (dist x_plus x) ∧
      f x_hat ≤ f x_plus + ζ (dist x_plus x) ∧
      descendingSlope (fun y ↦ (f y : EReal)) x_hat ≤
        ENNReal.ofReal (deriv ζ (dist x_plus x) + derivWithin ζ (Ici 0) (dist x_hat x)) := by
  obtain ⟨hcoe, habs⟩ := real_model_of_ereal_bounds happrox
  have hmin' : IsMinOn (fun y ↦ (fx y).toReal) univ x_plus := fun y hy ↦
    EReal.coe_le_coe_iff.mp (by rw [hcoe x_plus, hcoe y]; exact hmin hy)
  exact ekeland_taylorModel hf hζ habs hmin' hne

end TaylorModelPerturbation

/-! ### Subsequence convergence to metric-stationary points -/

section SubsequenceConvergence

/-- **Subsequence convergence to metric-stationary points.** Let `f : X → ℝ` be lower
semicontinuous on a complete metric space `X`, let `ζ` be a proper growth function, and let
`u : ℕ → X` be generated by global minimization of Taylor-like models `model k` centered at `u k`
with vanishing step sizes `dist (u (k + 1)) (u k) → 0`. Then every cluster point `x_star` along a
subsequence `u ∘ σ` on which `f (u (σ j)) → f x_star` is metric-stationary for `f`. -/
theorem isMetricStationary_of_taylorModel_seq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf : LowerSemicontinuous f) {ζ : ℝ → ℝ} (hζ : IsProperGrowthFunction ζ)
    {u : ℕ → X} {model : ℕ → X → ℝ} (hmin : ∀ k, IsMinOn (model k) univ (u (k + 1)))
    (hstep : Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0))
    (happrox : ∀ k y, |model k y - f y| ≤ ζ (dist y (u k)))
    {x_star : X} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim_x : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 x_star))
    (hlim_f : Tendsto (fun j ↦ f (u (σ j))) atTop (𝓝 (f x_star))) :
    IsMetricStationary (fun y ↦ (f y : EReal)) x_star := by
  set d : ℕ → ℝ := fun k ↦ dist (u (k + 1)) (u k)
  let stepErr : ℕ → ℝ := fun k ↦ if d k = 0 then 0 else 2 * (ζ (d k) / deriv ζ (d k))
  have hζg : IsGrowthFunction ζ := hζ.toIsGrowthFunction
  have hstep_exists (k : ℕ) : ∃ x_hat : X,
      dist (u (k + 1)) x_hat ≤ stepErr k ∧
      f x_hat ≤ f (u k) + 2 * ζ (d k) ∧
      descendingSlope (fun y ↦ (f y : EReal)) x_hat ≤
        ENNReal.ofReal (derivWithin ζ (Ici 0) (d k) +
          derivWithin ζ (Ici 0) (dist x_hat (u k))) := by
    by_cases heq : u (k + 1) = u k
    · refine ⟨u k, ?_, ?_, ?_⟩
      · simp [stepErr, d, heq]
      · simp [d, heq, hζg.map_zero]
      · have hmin_k : IsMinOn (model k) univ (u k) := heq ▸ hmin k
        rw [descendingSlope_eq_zero_of_taylorModel_min hζg (happrox k) hmin_k]
        exact bot_le
    · obtain ⟨x_hat, hdist, -, hval, hslope⟩ :=
        ekeland_taylorModel hf hζg (happrox k) (hmin k) heq
      have hmodel_center : model k (u k) = f (u k) := by
        have h0 := happrox k (u k)
        rw [dist_self, hζg.map_zero] at h0
        linarith [abs_nonpos_iff.mp h0]
      have hf_next : f (u (k + 1)) ≤ f (u k) + ζ (d k) := by
        have h1 : f (u (k + 1)) - model k (u (k + 1)) ≤ ζ (d k) := by
          have h := happrox k (u (k + 1))
          rw [abs_sub_comm] at h
          exact (le_abs_self _).trans h
        have h2 : model k (u (k + 1)) ≤ model k (u k) := hmin k (mem_univ (u k))
        linarith
      have hpos : 0 < d k := dist_pos.mpr heq
      have hstepErr : stepErr k = 2 * (ζ (d k) / deriv ζ (d k)) := by simp [stepErr, hpos.ne']
      rw [← hstepErr] at hdist
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hpos)] at hslope
      exact ⟨x_hat, hdist, by linarith, hslope⟩
  choose x_hat hx_dist hx_val hx_slope using hstep_exists
  have hd_nhds : Tendsto d atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstep
      (Eventually.of_forall fun _ ↦ dist_nonneg)
  have hdist_next_zero : Tendsto (fun k ↦ dist (u (k + 1)) (x_hat k)) atTop (𝓝 0) := by
    have hupper : Tendsto stepErr atTop (𝓝 0) := by
      let g : ℝ → ℝ := fun t ↦ if t = 0 then 0 else 2 * (ζ t / deriv ζ t)
      have hg_Ici : Tendsto g (𝓝[≥] 0) (𝓝 0) := by
        have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext t; simp [le_iff_eq_or_lt, eq_comm]
        rw [hIci, nhdsWithin_insert, tendsto_sup]
        refine ⟨by simpa only [g, ↓reduceIte] using tendsto_pure_nhds g 0, ?_⟩
        have hg_pos : Tendsto (fun t ↦ 2 * (ζ t / deriv ζ t)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using hζ.tendsto_div_deriv_zero_right.const_mul 2
        refine hg_pos.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
        simp [g, ht.ne']
      exact hg_Ici.comp hd_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ dist_nonneg) hx_dist
  have hdist_cur_zero : Tendsto (fun k ↦ dist (x_hat k) (u k)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ dist (u (k + 1)) (x_hat k) + d k) atTop (𝓝 0) := by
      simpa only [add_zero] using hdist_next_zero.add hstep
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ dist_nonneg) fun k ↦ ?_
    rw [dist_comm (u (k + 1)) (x_hat k)]
    exact dist_triangle (x_hat k) (u (k + 1)) (u k)
  have hdist_cur_nhds : Tendsto (fun k ↦ dist (x_hat k) (u k)) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist_cur_zero
      (Eventually.of_forall fun _ ↦ dist_nonneg)
  have hslope_zero :
      Tendsto (fun k ↦ descendingSlope (fun y ↦ (f y : EReal)) (x_hat k)) atTop (𝓝 0) := by
    have hd1 : Tendsto (fun k ↦ derivWithin ζ (Ici 0) (d k)) atTop (𝓝 0) :=
      hζ.tendsto_derivWithin_Ici_zero.comp hd_nhds
    have hd2 : Tendsto (fun k ↦ derivWithin ζ (Ici 0) (dist (x_hat k) (u k))) atTop (𝓝 0) :=
      hζ.tendsto_derivWithin_Ici_zero.comp hdist_cur_nhds
    have hsum : Tendsto
        (fun k ↦ derivWithin ζ (Ici 0) (d k) + derivWithin ζ (Ici 0) (dist (x_hat k) (u k)))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hd1.add hd2
    have hupper : Tendsto
        (fun k ↦ ENNReal.ofReal
          (derivWithin ζ (Ici 0) (d k) + derivWithin ζ (Ici 0) (dist (x_hat k) (u k))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ bot_le) hx_slope
  set v : ℕ → X := fun j ↦ x_hat (σ j)
  have hv_x : Tendsto v atTop (𝓝 x_star) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun j ↦ dist (v j) (u (σ j))) atTop (𝓝 0) :=
      hdist_cur_zero.comp hσ.tendsto_atTop
    have h2 : Tendsto (fun j ↦ dist (u (σ j)) x_star) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hlim_x
    have hupper : Tendsto (fun j ↦ dist (v j) (u (σ j)) + dist (u (σ j)) x_star) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ dist_nonneg) fun j ↦ dist_triangle (v j) (u (σ j)) x_star
  have hv_f : Tendsto (fun j ↦ f (v j)) atTop (𝓝 (f x_star)) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ hv_x.eventually (hf x_star a ha), fun b hb ↦ ?_⟩
    have hupper : Tendsto (fun j ↦ f (u (σ j)) + 2 * ζ (d (σ j))) atTop (𝓝 (f x_star)) := by
      have hζ1 : Tendsto (fun j ↦ ζ (d (σ j))) atTop (𝓝 0) :=
        (hζg.tendsto_Ici_zero.comp hd_nhds).comp hσ.tendsto_atTop
      have hζ_lim : Tendsto (fun j ↦ 2 * ζ (d (σ j))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hζ1.const_mul 2
      simpa only [add_zero] using hlim_f.add hζ_lim
    filter_upwards [hupper.eventually (gt_mem_nhds hb)] with j hj
    exact (hx_val (σ j)).trans_lt hj
  have hv_ereal : Tendsto ((fun y ↦ (f y : EReal)) ∘ v) atTop (𝓝 (f x_star : EReal)) :=
    (continuous_coe_real_ereal.tendsto (f x_star)).comp hv_f
  exact limitingSlope_eq_zero_of_tendsto hv_x hv_ereal (hslope_zero.comp hσ.tendsto_atTop)

/-- Extended-real model version of `TauCeti.isMetricStationary_of_taylorModel_seq`. -/
theorem isMetricStationary_of_taylorModel_seq_ereal {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf : LowerSemicontinuous f) {ζ : ℝ → ℝ} (hζ : IsProperGrowthFunction ζ)
    {u : ℕ → X} {model : ℕ → X → EReal} (hmin : ∀ k, IsMinOn (model k) univ (u (k + 1)))
    (hstep : Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0))
    (happrox : ∀ k y, ((f y - ζ (dist y (u k)) : ℝ) : EReal) ≤ model k y ∧
      model k y ≤ ((f y + ζ (dist y (u k)) : ℝ) : EReal))
    {x_star : X} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim_x : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 x_star))
    (hlim_f : Tendsto (fun j ↦ f (u (σ j))) atTop (𝓝 (f x_star))) :
    IsMetricStationary (fun y ↦ (f y : EReal)) x_star := by
  have hreal (k : ℕ) := real_model_of_ereal_bounds (happrox k)
  have hmin' (k : ℕ) : IsMinOn (fun y ↦ (model k y).toReal) univ (u (k + 1)) := fun y hy ↦
    EReal.coe_le_coe_iff.mp (by rw [(hreal k).1 (u (k + 1)), (hreal k).1 y]; exact hmin k hy)
  exact isMetricStationary_of_taylorModel_seq hf hζ hmin' hstep (fun k ↦ (hreal k).2)
    hσ hlim_x hlim_f

/-- When `f : X → ℝ` is continuous on a complete metric space `X`, convergence of `u (σ j) → x_star`
automatically supplies `f (u (σ j)) → f x_star`, so every cluster point of the Taylor-like model
sequence is metric-stationary for `f`. -/
theorem isMetricStationary_of_taylorModel_seq_continuous {X : Type*} [MetricSpace X]
    [CompleteSpace X] {f : X → ℝ} (hf : Continuous f) {ζ : ℝ → ℝ} (hζ : IsProperGrowthFunction ζ)
    {u : ℕ → X} {model : ℕ → X → ℝ} (hmin : ∀ k, IsMinOn (model k) univ (u (k + 1)))
    (hstep : Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0))
    (happrox : ∀ k y, |model k y - f y| ≤ ζ (dist y (u k)))
    {x_star : X} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim_x : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 x_star)) :
    IsMetricStationary (fun y ↦ (f y : EReal)) x_star :=
  isMetricStationary_of_taylorModel_seq hf.lowerSemicontinuous hζ hmin hstep happrox hσ hlim_x
    ((hf.tendsto x_star).comp hlim_x)

/-- Extended-real model version of `TauCeti.isMetricStationary_of_taylorModel_seq_continuous`. -/
theorem isMetricStationary_of_taylorModel_seq_continuous_ereal {X : Type*} [MetricSpace X]
    [CompleteSpace X] {f : X → ℝ} (hf : Continuous f) {ζ : ℝ → ℝ} (hζ : IsProperGrowthFunction ζ)
    {u : ℕ → X} {model : ℕ → X → EReal} (hmin : ∀ k, IsMinOn (model k) univ (u (k + 1)))
    (hstep : Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0))
    (happrox : ∀ k y, ((f y - ζ (dist y (u k)) : ℝ) : EReal) ≤ model k y ∧
      model k y ≤ ((f y + ζ (dist y (u k)) : ℝ) : EReal))
    {x_star : X} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim_x : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 x_star)) :
    IsMetricStationary (fun y ↦ (f y : EReal)) x_star :=
  isMetricStationary_of_taylorModel_seq_ereal hf.lowerSemicontinuous hζ hmin hstep happrox hσ
    hlim_x ((hf.tendsto x_star).comp hlim_x)

/-- **Smooth Banach specialization of subsequence convergence.** On a real Banach space `E`, if
`f : E → ℝ` is lower semicontinuous everywhere and `C¹` near a cluster point `x_star` of a
Taylor-like model sequence with vanishing step sizes, then `fderiv ℝ f x_star = 0`. -/
theorem fderiv_eq_zero_of_taylorModel_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : LowerSemicontinuous f) {ζ : ℝ → ℝ}
    (hζ : IsProperGrowthFunction ζ) {u : ℕ → E} {model : ℕ → E → ℝ}
    (hmin : ∀ k, IsMinOn (model k) univ (u (k + 1)))
    (hstep : Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0))
    (happrox : ∀ k y, |model k y - f y| ≤ ζ (dist y (u k)))
    {x_star : E} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim_x : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 x_star))
    (hd : ∀ᶠ y in 𝓝 x_star, DifferentiableAt ℝ f y) (hc : ContinuousAt (fderiv ℝ f) x_star) :
    fderiv ℝ f x_star = 0 := by
  have hlim_f : Tendsto (fun j ↦ f (u (σ j))) atTop (𝓝 (f x_star)) :=
    (hd.self_of_nhds.continuousAt.tendsto).comp hlim_x
  have hstat := isMetricStationary_of_taylorModel_seq hf hζ hmin hstep happrox hσ hlim_x hlim_f
  exact (isMetricStationary_coe_iff_fderiv_eq_zero hd hc).mp hstat

end SubsequenceConvergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive non-degenerate Taylor-model sequence witness on `EuclideanSpace ℝ (Fin 2)`.** For
`f(y) = ‖y‖ ^ 2`, `ζ(t) = t ^ 2`, and the damped quadratic models
`model k y = ‖u k‖ ^ 2 + 2 * ⟪u k, y - u k⟫ + 2 * ‖y - u k‖ ^ 2` along `u k = (2⁻¹ ^ k) • e₀`,
every step satisfies `u (k + 1) ≠ u k`, `IsMinOn (model k) univ (u (k + 1))`, and
`|model k y - f y| = ζ (dist y (u k))`, while `u k → 0` and `fderiv ℝ f 0 = 0`. -/
theorem exists_nontrivial_taylorModel_seq_euclidean_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ζ : ℝ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2))
      (model : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      Continuous f ∧ IsProperGrowthFunction ζ ∧
      (∀ k, u (k + 1) ≠ u k) ∧
      (∀ k, IsMinOn (model k) univ (u (k + 1))) ∧
      (∀ k y, |model k y - f y| ≤ ζ (dist y (u k))) ∧
      Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 0) ∧
      IsMetricStationary (fun y ↦ (f y : EReal)) 0 ∧
      fderiv ℝ f 0 = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
  let ζ : ℝ → ℝ := fun t ↦ 1 * t ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((2 : ℝ)⁻¹ ^ k) • e₀
  let model : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k y ↦
    ‖u k‖ ^ 2 + 2 * inner ℝ (u k) (y - u k) + 2 * ‖y - u k‖ ^ 2
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have hval := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    norm_num [e₀] at hval
  have hu_step (k : ℕ) : u (k + 1) = (2 : ℝ)⁻¹ • u k := by
    simp only [u, pow_succ', mul_smul]
  have hu_ne (k : ℕ) : u (k + 1) ≠ u k := by
    intro heq
    have hsub : ((2 : ℝ)⁻¹ ^ (k + 1) - (2 : ℝ)⁻¹ ^ k) • e₀ = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hsub with hcoef | h0
    · have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      rw [pow_succ] at hcoef
      linarith
    · exact he₀ h0
  have hmin (k : ℕ) : IsMinOn (model k) univ (u (k + 1)) := by
    intro y _
    have hsq (w : EuclideanSpace ℝ (Fin 2)) :
        model k w = 2 * ‖w - (2 : ℝ)⁻¹ • u k‖ ^ 2 + (2 : ℝ)⁻¹ * ‖u k‖ ^ 2 := by
      have hdecomp : w - (2 : ℝ)⁻¹ • u k = (w - u k) + (2 : ℝ)⁻¹ • u k := by
        have hhalf : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
        calc w - (2 : ℝ)⁻¹ • u k
            = (w - u k) + ((1 : ℝ) • u k - (2 : ℝ)⁻¹ • u k) := by
              rw [one_smul]; abel
          _ = (w - u k) + (2 : ℝ)⁻¹ • u k := by rw [← sub_smul, hhalf]
      rw [hdecomp, norm_add_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), mul_pow]
      dsimp only [model]
      rw [real_inner_comm (u k) (w - u k)]
      ring
    change model k (u (k + 1)) ≤ model k y
    rw [hsq y, hsq (u (k + 1)), hu_step k, sub_self, norm_zero]
    have hnonneg : 0 ≤ ‖y - (2 : ℝ)⁻¹ • u k‖ ^ 2 := sq_nonneg _
    linarith
  have happrox (k : ℕ) (y : EuclideanSpace ℝ (Fin 2)) : |model k y - f y| ≤ ζ (dist y (u k)) := by
    have hpyth : ‖y‖ ^ 2 = ‖u k‖ ^ 2 + 2 * inner ℝ (u k) (y - u k) + ‖y - u k‖ ^ 2 := by
      have hy : y = u k + (y - u k) := (add_sub_cancel (u k) y).symm
      conv_lhs => rw [hy]
      exact norm_add_sq_real (u k) (y - u k)
    have hdiff : model k y - f y = ‖y - u k‖ ^ 2 := by
      dsimp only [model, f]
      linarith
    rw [hdiff, abs_of_nonneg (sq_nonneg _), dist_eq_norm]
    simp [ζ]
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_smul] using hpow.smul_const e₀
  have hstep : Tendsto (fun k ↦ dist (u (k + 1)) (u k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 0) :=
      hu_lim.comp (tendsto_add_atTop_nat 1)
    simpa only [dist_self] using h1.dist hu_lim
  have hf_cont : Continuous f := by fun_prop
  have hζ_prop : IsProperGrowthFunction ζ := isProperGrowthFunction_mul_sq one_pos
  have hstat : IsMetricStationary (fun y ↦ (f y : EReal)) 0 :=
    isMetricStationary_of_taylorModel_seq_continuous hf_cont hζ_prop hmin hstep happrox
      strictMono_id hu_lim
  have hdf : fderiv ℝ f 0 = 0 := by
    have hfd (y : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ f y = (2 : ℕ) • innerSL ℝ y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv
    have hc : ContinuousAt (fderiv ℝ f) 0 := by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℕ) • innerSL ℝ y) :=
        continuous_const.smul (innerSL ℝ).continuous
      have heq : fderiv ℝ f = fun y ↦ (2 : ℕ) • innerSL ℝ y := funext hfd
      rw [heq]
      exact hcont.continuousAt
    exact fderiv_eq_zero_of_taylorModel_seq hf_cont.lowerSemicontinuous hζ_prop hmin hstep happrox
      strictMono_id hu_lim
      (Eventually.of_forall fun y ↦ (hasStrictFDerivAt_norm_sq y).differentiableAt) hc
  exact ⟨f, ζ, u, model, hf_cont, hζ_prop, hu_ne, hmin, happrox, hstep, hu_lim, hstat, hdf⟩

/-- **Sharpness witness for the right-derivative condition `ζ'_+(0) = 0`.** On `ℝ`, the linear
modulus `ζ(t) = t` satisfies `ζ 0 = 0` and `deriv ζ t = 1 > 0` for all `t > 0` yet fails
`HasDerivWithinAt ζ 0 (Set.Ici 0) 0`. For `f(x) = x` and `fx(y) = y + |y|`, `0` globally minimizes
`fx` and `|fx y - f y| ≤ ζ (dist y 0)` for all `y`, yet the descending and limiting slopes of `f`
at `0` both equal `1 ≠ 0`. -/
theorem not_descendingSlope_zero_without_deriv_zero_growth :
    ∃ (f fx ζ : ℝ → ℝ),
      ζ 0 = 0 ∧ (∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ζ t ∧ 0 < deriv ζ t) ∧
      ¬ HasDerivWithinAt ζ 0 (Ici 0) 0 ∧
      (∀ y, |fx y - f y| ≤ ζ (dist y 0)) ∧
      IsMinOn fx univ 0 ∧
      descendingSlope (fun y ↦ (f y : EReal)) 0 = 1 ∧
      descendingSlope (fun y ↦ (f y : EReal)) 0 ≠ 0 ∧
      ¬ IsMetricStationary (fun y ↦ (f y : EReal)) 0 := by
  refine ⟨id, fun y ↦ y + |y|, id, rfl, fun t _ ↦ ⟨differentiableAt_id, by simp⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h0
    have h1 : HasDerivWithinAt (id : ℝ → ℝ) 1 (Ici 0) 0 := (hasDerivAt_id 0).hasDerivWithinAt
    have heq : (0 : ℝ) = 1 :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) h0 h1
    norm_num at heq
  · intro y
    simp
  · intro y _
    change (0 : ℝ) + |0| ≤ y + |y|
    simp only [abs_zero, add_zero]
    linarith [neg_le_abs y]
  · rw [(hasDerivAt_id (0 : ℝ)).descendingSlope_eq]
    simp
  · rw [(hasDerivAt_id (0 : ℝ)).descendingSlope_eq]
    simp
  · rw [isMetricStationary_coe_iff_fderiv_eq_zero
      (Eventually.of_forall fun _ ↦ differentiableAt_id)
      (by
        have hEq : fderiv ℝ (id : ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
          ext x; simp
        rw [hEq]; exact continuousAt_const)]
    intro h0
    have hv := DFunLike.congr_fun h0 (1 : ℝ)
    simp at hv

end Witnesses

end TauCeti
