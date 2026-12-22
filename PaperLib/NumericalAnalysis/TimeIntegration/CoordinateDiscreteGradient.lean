module

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinate Increment Discrete Gradients and Energy-Preserving Step Relations

Coordinate increment splicing and Itoh–Abe discrete gradients on `Fin m → ℝ` (factored onto
`NumericalAnalysis.coordHybrid` and `NumericalAnalysis.coordDiscreteGradient`), unconditional
discrete gradient telescoping identities, interval-integral representations and local Lipschitz
estimates on closed sup-norm balls, abstract adjoint and time-symmetric one-step relations and
maps, forward/adjoint/symmetric coordinate increment discrete gradient (CIDG) step relations with
exact energy conservation, and concrete nonlinear positive and non-skew negative witnesses.

## Source correspondence

Formalizes Itoh–Abe coordinate increment discrete gradient calculus and relational/map adjoint
and symmetric composition theory for non-canonical Hamiltonian systems (Itoh–Abe 1988;
Hairer–Lubich–Wanner, Geometric Numerical Integration; paired with
`PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic` and
`PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient`). Local Banach contraction
solvability on closed sup-norm balls is developed in
`PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradientSolver`.

## References

* Yexin Li, Ping Jiang, Haochen Li, *A novel directly energy-preserving method for charged
  particle dynamics*, arXiv:2403.17322 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

open PaperLib

namespace NumericalAnalysis

/-! ### Coordinate Increment Splicing and Itoh–Abe Discrete Gradient -/

section CoordIncSplicing

variable {m : ℕ}

/-- Coordinate increment prefix splicing: entries strictly before `i` come from `z'`, and
entries at or after `i` come from `z`, backed by `coordHybrid`. -/
@[expose] def coordIncPrefix (z' z : Fin m → ℝ) (i : Fin m) : Fin m → ℝ :=
  coordHybrid z z' i.val

lemma coordIncPrefix_def (z' z : Fin m → ℝ) (i : Fin m) :
    coordIncPrefix z' z i = fun j ↦ if j < i then z' j else z j := rfl

@[simp, grind =] lemma coordIncPrefix_apply (z' z : Fin m → ℝ) (i j : Fin m) :
    coordIncPrefix z' z i j = if j < i then z' j else z j := rfl

lemma coordIncPrefix_apply_of_lt (z' z : Fin m → ℝ) {i j : Fin m} (h : j < i) :
    coordIncPrefix z' z i j = z' j := by simp [h]

lemma coordIncPrefix_apply_of_le (z' z : Fin m → ℝ) {i j : Fin m} (h : i ≤ j) :
    coordIncPrefix z' z i j = z j := by simp [not_lt.mpr h]

@[simp, grind =] lemma coordIncPrefix_self (z : Fin m → ℝ) (i : Fin m) :
    coordIncPrefix z z i = z := by ext j; simp

/-- Successor coordinate increment prefix splicing: entries at or before `i` come from `z'`,
and entries strictly after `i` come from `z`, backed by `coordHybrid`. -/
@[expose] def coordIncPrefixSucc (z' z : Fin m → ℝ) (i : Fin m) : Fin m → ℝ :=
  coordHybrid z z' (i.val + 1)

lemma coordIncPrefixSucc_def (z' z : Fin m → ℝ) (i : Fin m) :
    coordIncPrefixSucc z' z i = fun j ↦ if j ≤ i then z' j else z j := by
  ext j; simp only [coordIncPrefixSucc, coordHybrid, Nat.lt_succ_iff, Fin.le_def]

@[simp, grind =] lemma coordIncPrefixSucc_apply (z' z : Fin m → ℝ) (i j : Fin m) :
    coordIncPrefixSucc z' z i j = if j ≤ i then z' j else z j := by
  rw [coordIncPrefixSucc_def]

lemma coordIncPrefixSucc_apply_of_le (z' z : Fin m → ℝ) {i j : Fin m} (h : j ≤ i) :
    coordIncPrefixSucc z' z i j = z' j := by simp [h]

lemma coordIncPrefixSucc_apply_of_lt (z' z : Fin m → ℝ) {i j : Fin m} (h : i < j) :
    coordIncPrefixSucc z' z i j = z j := by simp [not_le.mpr h]

@[simp, grind =] lemma coordIncPrefixSucc_self (z : Fin m → ℝ) (i : Fin m) :
    coordIncPrefixSucc z z i = z := by ext j; simp

/-- `coordIncPrefixSucc` updates `coordIncPrefix` at coordinate `i` to `z' i`. -/
theorem coordIncPrefixSucc_eq_update (z' z : Fin m → ℝ) (i : Fin m) :
    coordIncPrefixSucc z' z i = Function.update (coordIncPrefix z' z i) i (z' i) := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [lt_iff_le_and_ne, hji]

/-- When `z' i = z i`, `coordIncPrefixSucc` coincides with `coordIncPrefix`. -/
theorem coordIncPrefixSucc_eq_prefix_of_eq {z' z : Fin m → ℝ} {i : Fin m} (h : z' i = z i) :
    coordIncPrefixSucc z' z i = coordIncPrefix z' z i := by
  ext j; by_cases hji : j = i
  · subst hji; simp [h]
  · simp [lt_iff_le_and_ne, hji]

/-- Affine segment interpolating the `i`-th coordinate of `coordIncPrefix z' z i` from `z i`
at `t = 0` to `z' i` at `t = 1`. -/
@[expose] def coordIncSegment (z' z : Fin m → ℝ) (i : Fin m) (t : ℝ) : Fin m → ℝ :=
  Function.update (coordIncPrefix z' z i) i ((1 - t) * z i + t * z' i)

lemma coordIncSegment_def (z' z : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    coordIncSegment z' z i t =
      Function.update (coordIncPrefix z' z i) i ((1 - t) * z i + t * z' i) := rfl

@[simp, grind =] lemma coordIncSegment_apply (z' z : Fin m → ℝ) (i : Fin m) (t : ℝ) (j : Fin m) :
    coordIncSegment z' z i t j =
      if j = i then (1 - t) * z i + t * z' i else coordIncPrefix z' z i j := by
  simp [coordIncSegment_def, Function.update_apply]

@[simp, grind =] lemma coordIncSegment_zero (z' z : Fin m → ℝ) (i : Fin m) :
    coordIncSegment z' z i 0 = coordIncPrefix z' z i := by
  ext j; by_cases hji : j = i <;> simp [hji]

@[simp, grind =] lemma coordIncSegment_one (z' z : Fin m → ℝ) (i : Fin m) :
    coordIncSegment z' z i 1 = coordIncPrefixSucc z' z i := by
  rw [coordIncPrefixSucc_eq_update]; ext j; by_cases hji : j = i <;> simp [hji]

@[simp, grind =] lemma coordIncSegment_self (z : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    coordIncSegment z z i t = z := by
  ext j; by_cases hji : j = i
  · subst hji; simp; ring
  · simp [hji]

/-- Coordinate increment segment written in ray form from `coordIncPrefix z' z i` along
`Pi.single i 1`. -/
theorem coordIncSegment_eq_add_smul (z' z : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    coordIncSegment z' z i t =
      coordIncPrefix z' z i + (t * (z' i - z i)) • Pi.single i (1 : ℝ) := by
  ext j; by_cases hji : j = i
  · subst hji; simp; ring
  · simp [hji]

/-- Supremum-norm comparison between two coordinate increment segments for `t ∈ [0, 1]`. -/
theorem norm_coordIncSegment_sub_le (z₁' z₁ z₂' z₂ : Fin m → ℝ) (i : Fin m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖coordIncSegment z₁' z₁ i t - coordIncSegment z₂' z₂ i t‖ ≤
      max ‖z₁' - z₂'‖ ‖z₁ - z₂‖ := by
  let M : ℝ := max ‖z₁' - z₂'‖ ‖z₁ - z₂‖
  have hM : 0 ≤ M := le_max_of_le_right (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hM).2 fun j ↦ ?_
  have hz : |z₁ j - z₂ j| ≤ M :=
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm (z₁ - z₂) j).trans (le_max_right _ _)
  have hz' : |z₁' j - z₂' j| ≤ M :=
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm (z₁' - z₂') j).trans (le_max_left _ _)
  rw [Pi.sub_apply, coordIncSegment_apply, coordIncSegment_apply, Real.norm_eq_abs]
  split_ifs with hji
  · subst hji
    have hsplit : ((1 - t) * z₁ j + t * z₁' j) - ((1 - t) * z₂ j + t * z₂' j) =
        (1 - t) * (z₁ j - z₂ j) + t * (z₁' j - z₂' j) := by ring
    rw [hsplit]
    calc |(1 - t) * (z₁ j - z₂ j) + t * (z₁' j - z₂' j)|
        ≤ |(1 - t) * (z₁ j - z₂ j)| + |t * (z₁' j - z₂' j)| := abs_add_le _ _
      _ = (1 - t) * |z₁ j - z₂ j| + t * |z₁' j - z₂' j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * M + t * M := add_le_add
        (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hz' ht.1)
      _ = M := by ring
  · rw [coordIncPrefix_apply, coordIncPrefix_apply]
    split_ifs <;> assumption

/-- Distance from any point of `coordIncSegment z' z i t` (`t ∈ [0, 1]`) to `c` is bounded by
`max (dist z' c) (dist z c)` in the supremum norm on `Fin m → ℝ`. -/
theorem dist_coordIncSegment_le (z' z c : Fin m → ℝ) (i : Fin m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (coordIncSegment z' z i t) c ≤ max (dist z' c) (dist z c) := by
  simpa only [dist_eq_norm, coordIncSegment_self] using norm_coordIncSegment_sub_le z' z c c i ht

/-- The coordinate increment segment between points of `Metric.closedBall c r` stays in
`Metric.closedBall c r` for all `t ∈ [0, 1]`. -/
theorem coordIncSegment_mem_closedBall {z' z c : Fin m → ℝ} {r : ℝ}
    (hz' : z' ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r)
    (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    coordIncSegment z' z i t ∈ Metric.closedBall c r :=
  (dist_coordIncSegment_le z' z c i ht).trans (max_le hz' hz)

/-- The coordinate increment prefix `coordIncPrefix z' z i` stays in `Metric.closedBall c r`
whenever `z', z ∈ Metric.closedBall c r`. -/
theorem coordIncPrefix_mem_closedBall {z' z c : Fin m → ℝ} {r : ℝ}
    (hz' : z' ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r) (i : Fin m) :
    coordIncPrefix z' z i ∈ Metric.closedBall c r := by
  simpa only [coordIncSegment_zero] using
    coordIncSegment_mem_closedBall hz' hz i ⟨le_rfl, zero_le_one⟩

/-- The successor prefix `coordIncPrefixSucc z' z i` stays in `Metric.closedBall c r`
whenever `z', z ∈ Metric.closedBall c r`. -/
theorem coordIncPrefixSucc_mem_closedBall {z' z c : Fin m → ℝ} {r : ℝ}
    (hz' : z' ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r) (i : Fin m) :
    coordIncPrefixSucc z' z i ∈ Metric.closedBall c r := by
  simpa only [coordIncSegment_one] using
    coordIncSegment_mem_closedBall hz' hz i ⟨zero_le_one, le_rfl⟩

/-- The Itoh–Abe coordinate increment discrete gradient of `H : (Fin m → ℝ) → ℝ` at `(z', z)`,
factored onto `NumericalAnalysis.coordDiscreteGradient`. -/
@[expose] noncomputable def coordIncDiscreteGrad (H : (Fin m → ℝ) → ℝ) (z' z : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  coordDiscreteGradient H z z' i

lemma coordIncDiscreteGrad_def (H : (Fin m → ℝ) → ℝ) (z' z : Fin m → ℝ) :
    coordIncDiscreteGrad H z' z = fun i ↦
      if z' i = z i then Dynamics.partialDeriv i H (coordIncPrefix z' z i)
      else (H (coordIncPrefixSucc z' z i) - H (coordIncPrefix z' z i)) / (z' i - z i) := by
  classical
  ext i
  by_cases h : z' i = z i
  · simp [coordIncDiscreteGrad, coordIncPrefix, h]
  · simp [coordIncDiscreteGrad, coordIncPrefix, coordIncPrefixSucc, h]

lemma coordIncDiscreteGrad_apply (H : (Fin m → ℝ) → ℝ) (z' z : Fin m → ℝ) (i : Fin m) :
    coordIncDiscreteGrad H z' z i =
      if z' i = z i then Dynamics.partialDeriv i H (coordIncPrefix z' z i)
      else (H (coordIncPrefixSucc z' z i) - H (coordIncPrefix z' z i)) / (z' i - z i) := by
  rw [coordIncDiscreteGrad_def]

@[simp, grind =] lemma coordIncDiscreteGrad_apply_of_eq (H : (Fin m → ℝ) → ℝ)
    {z' z : Fin m → ℝ} {i : Fin m} (h : z' i = z i) :
    coordIncDiscreteGrad H z' z i = Dynamics.partialDeriv i H (coordIncPrefix z' z i) :=
  coordDiscreteGradient_apply_of_eq H h

@[simp, grind =] lemma coordIncDiscreteGrad_apply_of_ne (H : (Fin m → ℝ) → ℝ)
    {z' z : Fin m → ℝ} {i : Fin m} (h : z' i ≠ z i) :
    coordIncDiscreteGrad H z' z i =
      (H (coordIncPrefixSucc z' z i) - H (coordIncPrefix z' z i)) / (z' i - z i) :=
  coordDiscreteGradient_apply_of_ne H h

@[simp, grind =] theorem coordIncDiscreteGrad_self (H : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) :
    coordIncDiscreteGrad H z z = Dynamics.grad H z :=
  coordDiscreteGradient_self H z

/-- Local congruence for `coordIncDiscreteGrad` when `H₁` and `H₂` agree on a neighborhood of
`coordIncPrefix z' z i` and at `coordIncPrefixSucc z' z i`. -/
theorem coordIncDiscreteGrad_congr {H₁ H₂ : (Fin m → ℝ) → ℝ} {z' z : Fin m → ℝ} {i : Fin m}
    (hpre : H₁ =ᶠ[𝓝 (coordIncPrefix z' z i)] H₂)
    (hsucc : H₁ (coordIncPrefixSucc z' z i) = H₂ (coordIncPrefixSucc z' z i)) :
    coordIncDiscreteGrad H₁ z' z i = coordIncDiscreteGrad H₂ z' z i :=
  coordDiscreteGradient_congr hpre hsucc

/-- Every coordinate increment discrete gradient of a constant function vanishes. -/
@[simp] theorem coordIncDiscreteGrad_const (c : ℝ) (z' z : Fin m → ℝ) :
    coordIncDiscreteGrad (fun _ ↦ c) z' z = 0 :=
  coordDiscreteGradient_const c z z'

/-- Additivity of `coordIncDiscreteGrad` when both summands are differentiable at
`coordIncPrefix z' z i`. -/
theorem coordIncDiscreteGrad_add {H₁ H₂ : (Fin m → ℝ) → ℝ} {z' z : Fin m → ℝ} {i : Fin m}
    (h₁ : DifferentiableAt ℝ H₁ (coordIncPrefix z' z i))
    (h₂ : DifferentiableAt ℝ H₂ (coordIncPrefix z' z i)) :
    coordIncDiscreteGrad (fun y ↦ H₁ y + H₂ y) z' z i =
      coordIncDiscreteGrad H₁ z' z i + coordIncDiscreteGrad H₂ z' z i :=
  coordDiscreteGradient_add h₁ h₂

/-- Subtraction rule for `coordIncDiscreteGrad` when both functions are differentiable at
`coordIncPrefix z' z i`. -/
theorem coordIncDiscreteGrad_sub {H₁ H₂ : (Fin m → ℝ) → ℝ} {z' z : Fin m → ℝ} {i : Fin m}
    (h₁ : DifferentiableAt ℝ H₁ (coordIncPrefix z' z i))
    (h₂ : DifferentiableAt ℝ H₂ (coordIncPrefix z' z i)) :
    coordIncDiscreteGrad (fun y ↦ H₁ y - H₂ y) z' z i =
      coordIncDiscreteGrad H₁ z' z i - coordIncDiscreteGrad H₂ z' z i :=
  coordDiscreteGradient_sub h₁ h₂

/-- Negation commutes unconditionally with `coordIncDiscreteGrad`. -/
theorem coordIncDiscreteGrad_neg (H : (Fin m → ℝ) → ℝ) (z' z : Fin m → ℝ) :
    coordIncDiscreteGrad (fun y ↦ -H y) z' z = -coordIncDiscreteGrad H z' z :=
  coordDiscreteGradient_neg H z z'

/-- Scalar multiplication commutes unconditionally with `coordIncDiscreteGrad` over `ℝ`. -/
theorem coordIncDiscreteGrad_const_smul (c : ℝ) (H : (Fin m → ℝ) → ℝ) (z' z : Fin m → ℝ) :
    coordIncDiscreteGrad (fun y ↦ c * H y) z' z = c • coordIncDiscreteGrad H z' z :=
  coordDiscreteGradient_const_smul c H z z'

/-- Adding a constant to `H` unconditionally leaves `coordIncDiscreteGrad` unchanged. -/
theorem coordIncDiscreteGrad_add_const (H : (Fin m → ℝ) → ℝ) (c : ℝ) (z' z : Fin m → ℝ) :
    coordIncDiscreteGrad (fun y ↦ H y + c) z' z = coordIncDiscreteGrad H z' z :=
  coordDiscreteGradient_add_const H c z z'

/-- Diagonal perturbation limit when `z' i ≠ z i`: the perturbed difference quotient converges in
`𝓝 0` to `coordIncDiscreteGrad H z' z i` assuming continuity of `H` at `coordIncPrefixSucc`. -/
theorem tendsto_coordIncDiscreteGrad_pert_of_ne {H : (Fin m → ℝ) → ℝ} {z' z : Fin m → ℝ}
    {i : Fin m} (hne : z' i ≠ z i) (hH : ContinuousAt H (coordIncPrefixSucc z' z i)) :
    Tendsto (fun ε : ℝ ↦
      (H (Function.update (coordIncPrefix z' z i) i (z' i + ε)) - H (coordIncPrefix z' z i)) /
        (z' i + ε - z i)) (𝓝 0) (𝓝 (coordIncDiscreteGrad H z' z i)) := by
  rw [coordIncDiscreteGrad_apply_of_ne _ hne]
  have hupd_cont : Continuous (fun ε : ℝ ↦ Function.update (coordIncPrefix z' z i) i (z' i + ε)) :=
    continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; fun_prop
      · simp [hji, continuous_const]
  have hupd0 : Function.update (coordIncPrefix z' z i) i (z' i + 0) =
      coordIncPrefixSucc z' z i := by rw [add_zero, coordIncPrefixSucc_eq_update]
  have hH0 : ContinuousAt H
      ((fun ε : ℝ ↦ Function.update (coordIncPrefix z' z i) i (z' i + ε)) 0) := by
    simpa only [hupd0] using hH
  have hH_tend : Tendsto (fun ε : ℝ ↦ H (Function.update (coordIncPrefix z' z i) i (z' i + ε)))
      (𝓝 0) (𝓝 (H (coordIncPrefixSucc z' z i))) := by
    have hc : Tendsto (H ∘ fun ε : ℝ ↦ Function.update (coordIncPrefix z' z i) i (z' i + ε))
        (𝓝 0) (𝓝 (H (Function.update (coordIncPrefix z' z i) i (z' i + 0)))) :=
      ContinuousAt.comp (g := H)
        (f := fun ε : ℝ ↦ Function.update (coordIncPrefix z' z i) i (z' i + ε))
        hH0 hupd_cont.continuousAt
    simpa only [Function.comp_def, hupd0] using hc
  have hden_tend : Tendsto (fun ε : ℝ ↦ z' i + ε - z i) (𝓝 0) (𝓝 (z' i - z i)) := by
    simpa using ((tendsto_const_nhds.add tendsto_id).sub tendsto_const_nhds :
      Tendsto (fun ε : ℝ ↦ z' i + ε - z i) (𝓝 0) (𝓝 (z' i + 0 - z i)))
  exact (hH_tend.sub tendsto_const_nhds).div hden_tend (sub_ne_zero.mpr hne)

/-- Diagonal perturbation limit when `z' i = z i`: the perturbed difference quotient converges in
`𝓝[≠] 0` to `coordIncDiscreteGrad H z' z i` assuming differentiability at `coordIncPrefix`. -/
theorem tendsto_coordIncDiscreteGrad_pert_of_eq {H : (Fin m → ℝ) → ℝ} {z' z : Fin m → ℝ}
    {i : Fin m} (heq : z' i = z i) (hH : DifferentiableAt ℝ H (coordIncPrefix z' z i)) :
    Tendsto (fun ε : ℝ ↦
      (H (Function.update (coordIncPrefix z' z i) i (z' i + ε)) - H (coordIncPrefix z' z i)) /
        (z' i + ε - z i)) (𝓝[≠] 0) (𝓝 (coordIncDiscreteGrad H z' z i)) := by
  rw [coordIncDiscreteGrad_apply_of_eq _ heq]
  have hray : ∀ ε : ℝ, Function.update (coordIncPrefix z' z i) i (z' i + ε) =
      coordIncPrefix z' z i + ε • Pi.single i (1 : ℝ) := fun ε ↦ by
    ext j; by_cases hji : j = i
    · subst hji; simp [heq]
    · simp [hji]
  have hline : HasDerivAt (fun t : ℝ ↦ coordIncPrefix z' z i + t • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add
      (coordIncPrefix z' z i)
  have hH0 : HasFDerivAt H (fderiv ℝ H (coordIncPrefix z' z i))
      ((fun t : ℝ ↦ coordIncPrefix z' z i + t • Pi.single i (1 : ℝ)) 0) := by
    simpa using hH.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ H (coordIncPrefix z' z i + t • Pi.single i (1 : ℝ)))
      (Dynamics.partialDeriv i H (coordIncPrefix z' z i)) 0 := by
    simpa [Function.comp_def, Dynamics.partialDeriv_apply] using hH0.comp_hasDerivAt 0 hline
  have hfun : (fun ε : ℝ ↦
      (H (Function.update (coordIncPrefix z' z i) i (z' i + ε)) - H (coordIncPrefix z' z i)) /
        (z' i + ε - z i)) =
      (fun ε : ℝ ↦ ε⁻¹ • (H (coordIncPrefix z' z i + (0 + ε) • Pi.single i (1 : ℝ)) -
        H (coordIncPrefix z' z i + (0 : ℝ) • Pi.single i (1 : ℝ)))) := funext fun ε ↦ by
    rw [zero_add, zero_smul, add_zero, hray ε, heq, add_sub_cancel_left, smul_eq_mul,
      inv_mul_eq_div]
  rw [hfun]
  exact hcomp.tendsto_slope_zero

/-- Unified diagonal perturbation limit in `𝓝[≠] 0` for `coordIncDiscreteGrad`. -/
theorem tendsto_coordIncDiscreteGrad_pert {H : (Fin m → ℝ) → ℝ} {z' z : Fin m → ℝ} {i : Fin m}
    (hEq : z' i = z i → DifferentiableAt ℝ H (coordIncPrefix z' z i))
    (hNe : z' i ≠ z i → ContinuousAt H (coordIncPrefixSucc z' z i)) :
    Tendsto (fun ε : ℝ ↦
      (H (Function.update (coordIncPrefix z' z i) i (z' i + ε)) - H (coordIncPrefix z' z i)) /
        (z' i + ε - z i)) (𝓝[≠] 0) (𝓝 (coordIncDiscreteGrad H z' z i)) := by
  by_cases hzi : z' i = z i
  · exact tendsto_coordIncDiscreteGrad_pert_of_eq hzi (hEq hzi)
  · exact (tendsto_coordIncDiscreteGrad_pert_of_ne hzi (hNe hzi)).mono_left nhdsWithin_le_nhds

/-- Unconditional discrete gradient telescoping identity:
`dotProduct (coordIncDiscreteGrad H z' z) (z' - z) = H z' - H z`. -/
theorem dotProduct_coordIncDiscreteGrad_sub (H : (Fin m → ℝ) → ℝ) (z' z : Fin m → ℝ) :
    dotProduct (coordIncDiscreteGrad H z' z) (z' - z) = H z' - H z :=
  dotProduct_coordDiscreteGradient_sub H z z'

/-- Swapped-endpoint discrete gradient telescoping identity:
`dotProduct (coordIncDiscreteGrad H z z') (z' - z) = H z' - H z`. -/
theorem dotProduct_coordIncDiscreteGrad_sub_swap (H : (Fin m → ℝ) → ℝ) (z' z : Fin m → ℝ) :
    dotProduct (coordIncDiscreteGrad H z z') (z' - z) = H z' - H z :=
  dotProduct_coordDiscreteGradient_sub_swap H z z'

/-- Integral representation of `coordIncDiscreteGrad` on `Metric.closedBall c r` when `H` is
differentiable on an open neighborhood `Ω ⊇ closedBall c r` and `Dynamics.partialDeriv i H` is
continuous on `closedBall c r`. -/
theorem coordIncDiscreteGrad_eq_intervalIntegral {H : (Fin m → ℝ) → ℝ}
    {Ω : Set (Fin m → ℝ)} {c z' z : Fin m → ℝ} {r : ℝ} {i : Fin m}
    (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω) (hH : DifferentiableOn ℝ H Ω)
    (hcont : ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
    (hz' : z' ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r) :
    coordIncDiscreteGrad H z' z i =
      ∫ t in (0 : ℝ)..1, Dynamics.partialDeriv i H (coordIncSegment z' z i t) := by
  by_cases hzi : z' i = z i
  · have hconst : ∀ t : ℝ, coordIncSegment z' z i t = coordIncPrefix z' z i := fun t ↦ by
      ext j; by_cases hji : j = i
      · subst hji; simp [hzi]; ring
      · simp [hji]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, sub_zero, one_smul,
      coordIncDiscreteGrad_apply_of_eq H hzi]
  · let γ : ℝ → Fin m → ℝ := coordIncSegment z' z i
    have hγ_cont : Continuous γ := continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [γ, coordIncSegment_apply, ↓reduceIte]; fun_prop
      · simp [γ, hji, continuous_const]
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall c r :=
      fun t ht ↦ coordIncSegment_mem_closedBall hz' hz i ht
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ H (γ s))
        ((z' i - z i) * Dynamics.partialDeriv i H (γ t)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hHt := hH.differentiableAt (hΩ.mem_nhds (hsub (hγ_mem t ht)))
      have hγt : HasDerivAt γ ((z' i - z i) • Pi.single i (1 : ℝ)) t := by
        rw [show γ = fun s ↦ coordIncPrefix z' z i + (s * (z' i - z i)) • Pi.single i (1 : ℝ)
          from funext fun s ↦ coordIncSegment_eq_add_smul z' z i s]
        simpa using (((hasDerivAt_id t).mul_const (z' i - z i)).smul_const
          (Pi.single i (1 : ℝ))).const_add (coordIncPrefix z' z i)
      simpa [Function.comp_def, Dynamics.partialDeriv_apply, smul_eq_mul] using
        hHt.hasFDerivAt.comp_hasDerivAt t hγt
    have hint : IntervalIntegrable (fun t ↦ (z' i - z i) * Dynamics.partialDeriv i H (γ t))
        MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul (hcont.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem t ht)).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [coordIncDiscreteGrad_apply_of_ne H hzi, ← coordIncSegment_one z' z i,
      ← coordIncSegment_zero z' z i]
    exact ((eq_div_iff_mul_eq (sub_ne_zero.mpr hzi)).mpr (by rw [mul_comm]; exact hftc)).symm

/-- Uniform norm bound for `coordIncDiscreteGrad` on `Metric.closedBall c r` when `Dynamics.grad H`
is bounded by `M_G` on `Metric.closedBall c r`. -/
theorem norm_coordIncDiscreteGrad_le {H : (Fin m → ℝ) → ℝ}
    {Ω : Set (Fin m → ℝ)} {c z' z : Fin m → ℝ} {r M_G : ℝ}
    (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω) (hH : DifferentiableOn ℝ H Ω)
    (hcont : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
    (hMG : ∀ x ∈ Metric.closedBall c r, ‖Dynamics.grad H x‖ ≤ M_G)
    (hz' : z' ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r) :
    ‖coordIncDiscreteGrad H z' z‖ ≤ M_G := by
  have hMG_nonneg : 0 ≤ M_G := (norm_nonneg (Dynamics.grad H z)).trans (hMG z hz)
  refine (pi_norm_le_iff_of_nonneg hMG_nonneg).2 fun i ↦ ?_
  rw [coordIncDiscreteGrad_eq_intervalIntegral hΩ hsub hH (hcont i) hz' hz]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_G) fun t ht ↦ ?_).trans_eq
    (by norm_num)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hmem := coordIncSegment_mem_closedBall hz' hz i (Set.Ioc_subset_Icc_self ht)
  exact (show ‖Dynamics.partialDeriv i H (coordIncSegment z' z i t)‖ ≤
    ‖Dynamics.grad H (coordIncSegment z' z i t)‖ from by
      simpa only [Dynamics.grad_apply] using
        norm_le_pi_norm (Dynamics.grad H (coordIncSegment z' z i t)) i).trans (hMG _ hmem)

/-- Lipschitz estimate for `coordIncDiscreteGrad` on `Metric.closedBall c r` when `Dynamics.grad H`
is `L_G`-Lipschitz on `Metric.closedBall c r`. -/
theorem norm_coordIncDiscreteGrad_sub_le {H : (Fin m → ℝ) → ℝ}
    {Ω : Set (Fin m → ℝ)} {c z₁' z₁ z₂' z₂ : Fin m → ℝ} {r L_G : ℝ}
    (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω) (hH : DifferentiableOn ℝ H Ω)
    (hcont : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
    (hLG : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      ‖Dynamics.grad H x - Dynamics.grad H y‖ ≤ L_G * ‖x - y‖)
    (hz₁' : z₁' ∈ Metric.closedBall c r) (hz₁ : z₁ ∈ Metric.closedBall c r)
    (hz₂' : z₂' ∈ Metric.closedBall c r) (hz₂ : z₂ ∈ Metric.closedBall c r) :
    ‖coordIncDiscreteGrad H z₁' z₁ - coordIncDiscreteGrad H z₂' z₂‖ ≤
      L_G * max ‖z₁' - z₂'‖ ‖z₁ - z₂‖ := by
  by_cases hzero : max ‖z₁' - z₂'‖ ‖z₁ - z₂‖ = 0
  · have h1 : z₁' = z₂' := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm ((le_max_left _ _).trans_eq hzero) (norm_nonneg _)))
    have h2 : z₁ = z₂ := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm ((le_max_right _ _).trans_eq hzero) (norm_nonneg _)))
    subst h1 h2; simp
  · have hmax_pos : 0 < max ‖z₁' - z₂'‖ ‖z₁ - z₂‖ :=
      lt_of_le_of_ne (le_max_of_le_right (norm_nonneg _)) (Ne.symm hzero)
    have hLG_nonneg : 0 ≤ L_G := by
      rcases lt_max_iff.mp hmax_pos with hpos | hpos
      · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hLG z₁' hz₁' z₂' hz₂')) hpos
      · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hLG z₁ hz₁ z₂ hz₂)) hpos
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hLG_nonneg hmax_pos.le)).2 fun i ↦ ?_
    rw [Pi.sub_apply, coordIncDiscreteGrad_eq_intervalIntegral hΩ hsub hH (hcont i) hz₁' hz₁,
      coordIncDiscreteGrad_eq_intervalIntegral hΩ hsub hH (hcont i) hz₂' hz₂]
    have hcont_seg : ∀ (u' u : Fin m → ℝ), u' ∈ Metric.closedBall c r → u ∈ Metric.closedBall c r →
        IntervalIntegrable (fun t ↦ Dynamics.partialDeriv i H (coordIncSegment u' u i t))
          MeasureTheory.volume 0 1 := fun u' u hu' hu ↦ by
      have hseg_cont : Continuous (fun t ↦ coordIncSegment u' u i t) := continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [coordIncSegment_apply, ↓reduceIte]; fun_prop
        · simp [hji, continuous_const]
      exact ((hcont i).comp hseg_cont.continuousOn fun t ht ↦
        coordIncSegment_mem_closedBall hu' hu i ht).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub (hcont_seg z₁' z₁ hz₁' hz₁) (hcont_seg z₂' z₂ hz₂' hz₂)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L_G * max ‖z₁' - z₂'‖ ‖z₁ - z₂‖) fun t ht ↦ ?_).trans_eq (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' := Set.Ioc_subset_Icc_self ht
    have hm1 := coordIncSegment_mem_closedBall hz₁' hz₁ i ht'
    have hm2 := coordIncSegment_mem_closedBall hz₂' hz₂ i ht'
    exact (show ‖Dynamics.partialDeriv i H (coordIncSegment z₁' z₁ i t) -
        Dynamics.partialDeriv i H (coordIncSegment z₂' z₂ i t)‖ ≤
        ‖Dynamics.grad H (coordIncSegment z₁' z₁ i t) -
          Dynamics.grad H (coordIncSegment z₂' z₂ i t)‖ from by
      simpa only [Pi.sub_apply, Dynamics.grad_apply] using
        norm_le_pi_norm (Dynamics.grad H (coordIncSegment z₁' z₁ i t) -
          Dynamics.grad H (coordIncSegment z₂' z₂ i t)) i).trans
      ((hLG _ hm1 _ hm2).trans (mul_le_mul_of_nonneg_left
        (norm_coordIncSegment_sub_le z₁' z₁ z₂' z₂ i ht') hLG_nonneg))

end CoordIncSplicing

/-! ### Abstract One-Step Relations, Adjoints, and Time-Symmetry -/

section AbstractOneStep

variable {α : Type*}

/-- One-step relation `R₂` is the time-reversal adjoint of `R₁`: `R₂ h z z' ↔ R₁ (-h) z' z`. -/
@[expose] def IsAdjointStepRel (R₁ R₂ : ℝ → α → α → Prop) : Prop :=
  ∀ h z z', R₂ h z z' ↔ R₁ (-h) z' z

lemma isAdjointStepRel_def (R₁ R₂ : ℝ → α → α → Prop) :
    IsAdjointStepRel R₁ R₂ = ∀ h z z', R₂ h z z' ↔ R₁ (-h) z' z := rfl

@[grind =] lemma isAdjointStepRel_iff {R₁ R₂ : ℝ → α → α → Prop} :
    IsAdjointStepRel R₁ R₂ ↔ ∀ h z z', R₂ h z z' ↔ R₁ (-h) z' z := Iff.rfl

/-- Symmetry of the relational adjoint pairing: if `R₂` is the adjoint of `R₁`, then `R₁` is
the adjoint of `R₂`. -/
theorem IsAdjointStepRel.symm {R₁ R₂ : ℝ → α → α → Prop} (h : IsAdjointStepRel R₁ R₂) :
    IsAdjointStepRel R₂ R₁ := fun s z z' ↦ by simpa only [neg_neg] using (h (-s) z' z).symm

/-- A one-step relation `R` is time-symmetric if `R h z z' ↔ R (-h) z' z`. -/
@[expose] def IsTimeSymmetricStepRel (R : ℝ → α → α → Prop) : Prop :=
  ∀ h z z', R h z z' ↔ R (-h) z' z

lemma isTimeSymmetricStepRel_def (R : ℝ → α → α → Prop) :
    IsTimeSymmetricStepRel R = ∀ h z z', R h z z' ↔ R (-h) z' z := rfl

@[grind =] lemma isTimeSymmetricStepRel_iff {R : ℝ → α → α → Prop} :
    IsTimeSymmetricStepRel R ↔ ∀ h z z', R h z z' ↔ R (-h) z' z := Iff.rfl

/-- A one-step relation is time-symmetric iff it is its own relational adjoint. -/
theorem isTimeSymmetricStepRel_iff_isAdjointStepRel_self {R : ℝ → α → α → Prop} :
    IsTimeSymmetricStepRel R ↔ IsAdjointStepRel R R := Iff.rfl

/-- Symmetric half-step relational composition of any adjoint pair `(R₁, R₂)` is
time-symmetric. -/
theorem isTimeSymmetricStepRel_comp_adjoint {R₁ R₂ : ℝ → α → α → Prop}
    (hadj : IsAdjointStepRel R₁ R₂) :
    IsTimeSymmetricStepRel (fun h z z' ↦ ∃ w, R₂ (h / 2) z w ∧ R₁ (h / 2) w z') :=
  fun h z z' ↦ by
  have hneg : (-h) / 2 = -(h / 2) := neg_div 2 h
  constructor
  · rintro ⟨w, hw1, hw2⟩
    exact ⟨w, by rw [hneg]; exact (hadj.symm (h / 2) w z').mp hw2,
      by rw [hneg]; exact (hadj (h / 2) z w).mp hw1⟩
  · rintro ⟨w, hw1, hw2⟩
    rw [hneg] at hw1 hw2
    exact ⟨w, (hadj (h / 2) z w).mpr hw2, (hadj.symm (h / 2) w z').mpr hw1⟩

/-- One-step map `Φ₂` is the adjoint of `Φ₁` if `Φ₂ (-h) (Φ₁ h z) = z` and
`Φ₁ (-h) (Φ₂ h z) = z` for all `h` and `z`. -/
@[expose] def IsAdjointStepMap (Φ₁ Φ₂ : ℝ → α → α) : Prop :=
  ∀ h z, Φ₂ (-h) (Φ₁ h z) = z ∧ Φ₁ (-h) (Φ₂ h z) = z

lemma isAdjointStepMap_def (Φ₁ Φ₂ : ℝ → α → α) :
    IsAdjointStepMap Φ₁ Φ₂ = ∀ h z, Φ₂ (-h) (Φ₁ h z) = z ∧ Φ₁ (-h) (Φ₂ h z) = z := rfl

@[grind =] lemma isAdjointStepMap_iff {Φ₁ Φ₂ : ℝ → α → α} :
    IsAdjointStepMap Φ₁ Φ₂ ↔ ∀ h z, Φ₂ (-h) (Φ₁ h z) = z ∧ Φ₁ (-h) (Φ₂ h z) = z := Iff.rfl

/-- Symmetry of `IsAdjointStepMap`. -/
theorem IsAdjointStepMap.symm {Φ₁ Φ₂ : ℝ → α → α} (h : IsAdjointStepMap Φ₁ Φ₂) :
    IsAdjointStepMap Φ₂ Φ₁ := fun s z ↦ ⟨(h s z).2, (h s z).1⟩

/-- Equivalence between map-level and graph-relational adjointness. -/
theorem isAdjointStepMap_iff_rel {Φ₁ Φ₂ : ℝ → α → α} :
    IsAdjointStepMap Φ₁ Φ₂ ↔
      IsAdjointStepRel (fun h z z' ↦ Φ₁ h z = z') (fun h z z' ↦ Φ₂ h z = z') := by
  constructor
  · intro h s z z'
    exact ⟨fun h2 ↦ h2 ▸ (h s z).2, fun h1 ↦ h1 ▸ by simpa only [neg_neg] using (h (-s) z').1⟩
  · intro h s z
    exact ⟨(h (-s) (Φ₁ s z) z).2 (by simp), (h s z (Φ₂ s z)).1 rfl⟩

/-- A one-step map `Φ` is time-symmetric if `Φ (-h) (Φ h z) = z` for all `h` and `z`. -/
@[expose] def IsTimeSymmetricStepMap (Φ : ℝ → α → α) : Prop := ∀ h z, Φ (-h) (Φ h z) = z

lemma isTimeSymmetricStepMap_def (Φ : ℝ → α → α) :
    IsTimeSymmetricStepMap Φ = ∀ h z, Φ (-h) (Φ h z) = z := rfl

@[grind =] lemma isTimeSymmetricStepMap_iff {Φ : ℝ → α → α} :
    IsTimeSymmetricStepMap Φ ↔ ∀ h z, Φ (-h) (Φ h z) = z := Iff.rfl

/-- A one-step map is time-symmetric iff it is its own adjoint. -/
theorem isTimeSymmetricStepMap_iff_isAdjointStepMap_self {Φ : ℝ → α → α} :
    IsTimeSymmetricStepMap Φ ↔ IsAdjointStepMap Φ Φ :=
  ⟨fun h s z ↦ ⟨h s z, h s z⟩, fun h s z ↦ (h s z).1⟩

/-- Symmetric half-step composition `h, z ↦ Φ₁ (h / 2) (Φ₂ (h / 2) z)` of an adjoint pair of
maps is time-symmetric. -/
theorem isTimeSymmetricStepMap_comp_adjoint {Φ₁ Φ₂ : ℝ → α → α}
    (hadj : IsAdjointStepMap Φ₁ Φ₂) :
    IsTimeSymmetricStepMap (fun h z ↦ Φ₁ (h / 2) (Φ₂ (h / 2) z)) := fun h z ↦ by
  change Φ₁ ((-h) / 2) (Φ₂ ((-h) / 2) (Φ₁ (h / 2) (Φ₂ (h / 2) z))) = z
  rw [neg_div 2 h, (hadj (h / 2) (Φ₂ (h / 2) z)).1, (hadj (h / 2) z).2]

end AbstractOneStep

/-! ### CIDG Step Relations and Exact Energy Conservation -/

section CoordIncStepRelations

variable {m : ℕ} (K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (H : (Fin m → ℝ) → ℝ)

/-- Forward coordinate increment discrete gradient step (CIDG-I):
`z' - z = h • (K ((1/2) • (z' + z))).mulVec (coordIncDiscreteGrad H z' z)`. -/
@[expose] def IsCoordIncStepForward (h : ℝ) (z z' : Fin m → ℝ) : Prop :=
  z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z' z)

lemma isCoordIncStepForward_def (h : ℝ) (z z' : Fin m → ℝ) :
    IsCoordIncStepForward K H h z z' =
      (z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z' z)) := rfl

@[simp, grind =] lemma isCoordIncStepForward_iff {h : ℝ} {z z' : Fin m → ℝ} :
    IsCoordIncStepForward K H h z z' ↔
      z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z' z) := Iff.rfl

/-- Adjoint coordinate increment discrete gradient step (CIDG-II):
`z' - z = h • (K ((1/2) • (z' + z))).mulVec (coordIncDiscreteGrad H z z')`. -/
@[expose] def IsCoordIncStepAdjoint (h : ℝ) (z z' : Fin m → ℝ) : Prop :=
  z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z z')

lemma isCoordIncStepAdjoint_def (h : ℝ) (z z' : Fin m → ℝ) :
    IsCoordIncStepAdjoint K H h z z' =
      (z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z z')) := rfl

@[simp, grind =] lemma isCoordIncStepAdjoint_iff {h : ℝ} {z z' : Fin m → ℝ} :
    IsCoordIncStepAdjoint K H h z z' ↔
      z' - z = h • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (coordIncDiscreteGrad H z z') := Iff.rfl

/-- Symmetric coordinate increment discrete gradient composition step (CIDG-C):
half-step `IsCoordIncStepAdjoint` followed by half-step `IsCoordIncStepForward`. -/
@[expose] def IsCoordIncStepSymm (h : ℝ) (z z' : Fin m → ℝ) : Prop :=
  ∃ w, IsCoordIncStepAdjoint K H (h / 2) z w ∧ IsCoordIncStepForward K H (h / 2) w z'

lemma isCoordIncStepSymm_def (h : ℝ) (z z' : Fin m → ℝ) :
    IsCoordIncStepSymm K H h z z' =
      ∃ w, IsCoordIncStepAdjoint K H (h / 2) z w ∧ IsCoordIncStepForward K H (h / 2) w z' := rfl

@[grind =] lemma isCoordIncStepSymm_iff {h : ℝ} {z z' : Fin m → ℝ} :
    IsCoordIncStepSymm K H h z z' ↔
      ∃ w, IsCoordIncStepAdjoint K H (h / 2) z w ∧ IsCoordIncStepForward K H (h / 2) w z' :=
  Iff.rfl

/-- `IsCoordIncStepAdjoint` is the exact time-reversal adjoint of `IsCoordIncStepForward`. -/
theorem isCoordIncStepAdjoint_iff_forward_neg (h : ℝ) (z z' : Fin m → ℝ) :
    IsCoordIncStepAdjoint K H h z z' ↔ IsCoordIncStepForward K H (-h) z' z := by
  simp only [isCoordIncStepAdjoint_iff, isCoordIncStepForward_iff, neg_smul, add_comm z z']
  exact ⟨fun heq ↦ by rw [← neg_sub z' z, heq], fun heq ↦ by rw [← neg_sub z z', heq, neg_neg]⟩

/-- Bundled relational adjointness of `IsCoordIncStepForward` and `IsCoordIncStepAdjoint`. -/
theorem isAdjointStepRel_coordIncStep :
    IsAdjointStepRel (IsCoordIncStepForward K H) (IsCoordIncStepAdjoint K H) :=
  isCoordIncStepAdjoint_iff_forward_neg K H

/-- Exact time-symmetry of the composite CIDG-C step relation `IsCoordIncStepSymm`. -/
theorem isCoordIncStepSymm_symm (h : ℝ) (z z' : Fin m → ℝ) :
    IsCoordIncStepSymm K H h z z' ↔ IsCoordIncStepSymm K H (-h) z' z :=
  isTimeSymmetricStepRel_comp_adjoint (isAdjointStepRel_coordIncStep K H) h z z'

/-- Bundled time-symmetry of `IsCoordIncStepSymm`. -/
theorem isTimeSymmetricStepRel_coordIncStepSymm :
    IsTimeSymmetricStepRel (IsCoordIncStepSymm K H) :=
  isCoordIncStepSymm_symm K H

lemma isCoordIncStepForward_zero_iff {z z' : Fin m → ℝ} :
    IsCoordIncStepForward K H 0 z z' ↔ z' = z := by simp [sub_eq_zero]

lemma isCoordIncStepAdjoint_zero_iff {z z' : Fin m → ℝ} :
    IsCoordIncStepAdjoint K H 0 z z' ↔ z' = z := by simp [sub_eq_zero]

lemma isCoordIncStepSymm_zero_iff {z z' : Fin m → ℝ} :
    IsCoordIncStepSymm K H 0 z z' ↔ z' = z := by
  rw [isCoordIncStepSymm_iff]; simp [sub_eq_zero]

variable {K H}

/-- Exact single-step Hamiltonian energy conservation for `IsCoordIncStepForward` under any
skew-symmetric operator field `K` (without requiring differentiability of `H`). -/
theorem IsCoordIncStepForward.energy_eq {h : ℝ} {z z' : Fin m → ℝ}
    (hstep : IsCoordIncStepForward K H h z z') (hK : Dynamics.IsSkewSymmetricOperatorField K) :
    H z' = H z := by
  have hdiff : H z' - H z = 0 := by
    rw [← dotProduct_coordIncDiscreteGrad_sub H z' z, hstep, dotProduct_smul, smul_eq_mul,
      Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg
        ((Dynamics.isSkewSymmetricOperatorField_iff K).mp hK _), mul_zero]
  exact sub_eq_zero.mp hdiff

/-- Exact single-step Hamiltonian energy conservation for `IsCoordIncStepAdjoint`. -/
theorem IsCoordIncStepAdjoint.energy_eq {h : ℝ} {z z' : Fin m → ℝ}
    (hstep : IsCoordIncStepAdjoint K H h z z') (hK : Dynamics.IsSkewSymmetricOperatorField K) :
    H z' = H z :=
  (((isCoordIncStepAdjoint_iff_forward_neg K H h z z').mp hstep).energy_eq hK).symm

/-- Exact single-step Hamiltonian energy conservation for `IsCoordIncStepSymm`. -/
theorem IsCoordIncStepSymm.energy_eq {h : ℝ} {z z' : Fin m → ℝ}
    (hstep : IsCoordIncStepSymm K H h z z') (hK : Dynamics.IsSkewSymmetricOperatorField K) :
    H z' = H z := by
  rcases hstep with ⟨_, hw1, hw2⟩; exact (hw2.energy_eq hK).trans (hw1.energy_eq hK)

private lemma eq_initial_of_forall_rel {α : Type*} {R : α → α → Prop} {E : α → ℝ}
    (hpres : ∀ x y, R x y → E y = E x) {traj : ℕ → α}
    (htraj : ∀ n, R (traj n) (traj (n + 1))) (n : ℕ) : E (traj n) = E (traj 0) := by
  induction n with
  | zero => rfl
  | succ k ih => exact (hpres _ _ (htraj k)).trans ih

/-- Multi-step energy conservation along any trajectory satisfying `IsCoordIncStepForward`. -/
theorem eq_of_forall_isCoordIncStepForward {h : ℝ} {traj : ℕ → Fin m → ℝ}
    (hK : Dynamics.IsSkewSymmetricOperatorField K)
    (htraj : ∀ n, IsCoordIncStepForward K H h (traj n) (traj (n + 1))) (n : ℕ) :
    H (traj n) = H (traj 0) :=
  eq_initial_of_forall_rel (fun _ _ hs ↦ hs.energy_eq hK) htraj n

/-- Multi-step energy conservation along any trajectory satisfying `IsCoordIncStepAdjoint`. -/
theorem eq_of_forall_isCoordIncStepAdjoint {h : ℝ} {traj : ℕ → Fin m → ℝ}
    (hK : Dynamics.IsSkewSymmetricOperatorField K)
    (htraj : ∀ n, IsCoordIncStepAdjoint K H h (traj n) (traj (n + 1))) (n : ℕ) :
    H (traj n) = H (traj 0) :=
  eq_initial_of_forall_rel (fun _ _ hs ↦ hs.energy_eq hK) htraj n

/-- Multi-step energy conservation along any trajectory satisfying `IsCoordIncStepSymm`. -/
theorem eq_of_forall_isCoordIncStepSymm {h : ℝ} {traj : ℕ → Fin m → ℝ}
    (hK : Dynamics.IsSkewSymmetricOperatorField K)
    (htraj : ∀ n, IsCoordIncStepSymm K H h (traj n) (traj (n + 1))) (n : ℕ) :
    H (traj n) = H (traj 0) :=
  eq_initial_of_forall_rel (fun _ _ hs ↦ hs.energy_eq hK) htraj n

end CoordIncStepRelations

/-! ### Concrete Nonlinear Positive and Non-Skew Negative Witnesses -/

section Witnesses

private noncomputable def cubicQuarticEnergy (w : Fin 2 → ℝ) : ℝ :=
  w 0 ^ 2 * w 1 + w 1 ^ 4 / 4

private lemma partialDeriv_zero_cubicQuarticEnergy (w : Fin 2 → ℝ) :
    Dynamics.partialDeriv 0 cubicQuarticEnergy w = 2 * w 0 * w 1 := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 w).differentiableAt
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 w).differentiableAt
  have hfn : cubicQuarticEnergy =
      fun y : Fin 2 → ℝ ↦ (y 0 * y 0) * y 1 + (1 / 4 : ℝ) * ((y 1 * y 1) * (y 1 * y 1)) :=
    funext fun y ↦ by simp only [cubicQuarticEnergy]; ring
  rw [hfn, Dynamics.partialDeriv_add 0 ((h0.fun_mul h0).fun_mul h1)
      (((h1.fun_mul h1).fun_mul (h1.fun_mul h1)).const_mul (1 / 4 : ℝ)),
    Dynamics.partialDeriv_mul 0 (h0.fun_mul h0) h1, Dynamics.partialDeriv_mul 0 h0 h0,
    Dynamics.partialDeriv_const_mul 0 (1 / 4 : ℝ),
    Dynamics.partialDeriv_mul 0 (h1.fun_mul h1) (h1.fun_mul h1), Dynamics.partialDeriv_mul 0 h1 h1,
    Dynamics.partialDeriv_coord_self 0 w,
    Dynamics.partialDeriv_coord_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1) w]
  ring

/-- Positive non-vacuity witness: on the nonlinear non-separable 2D Hamiltonian
`H(x, y) = x^2 * y + y^4 / 4` paired with `Dynamics.stdSymplecticMatrix2D`, there exists an
explicit nontrivial step (`h ≠ 0`, `z' ≠ z`) satisfying `IsCoordIncStepForward` and exact
energy conservation `H z' = H z`. -/
theorem exists_isCoordIncStepForward_stdSymplectic2D_nontrivial :
    ∃ (H : (Fin 2 → ℝ) → ℝ) (h : ℝ) (z z' : Fin 2 → ℝ),
      H = (fun w ↦ w 0 ^ 2 * w 1 + w 1 ^ 4 / 4) ∧
      h ≠ 0 ∧ z' ≠ z ∧
      IsCoordIncStepForward (fun _ ↦ Dynamics.stdSymplecticMatrix2D) H h z z' ∧
      H z' = H z := by
  let z : Fin 2 → ℝ := ![5 / 2, 3]
  let z' : Fin 2 → ℝ := ![5 / 2, -4]
  let h : ℝ := -7 / 15
  refine ⟨cubicQuarticEnergy, h, z, z', rfl, by norm_num [h], fun heq ↦ ?_, ?_, ?_⟩
  · have h1 := congrFun heq 1; norm_num [z, z'] at h1
  · have hg0 : coordIncDiscreteGrad cubicQuarticEnergy z' z 0 = 15 := by
      have hp0 : coordIncPrefix z' z 0 = z := by
        ext j; fin_cases j <;> simp [coordIncPrefix_apply, z, z']
      rw [coordIncDiscreteGrad_apply_of_eq _ (by simp [z, z']), hp0,
        partialDeriv_zero_cubicQuarticEnergy]
      norm_num [z]
    have hg1 : coordIncDiscreteGrad cubicQuarticEnergy z' z 1 = 0 := by
      have hp : coordIncPrefix z' z 1 = z := by
        ext j; fin_cases j <;> simp [coordIncPrefix_apply, z, z']
      have hs : coordIncPrefixSucc z' z 1 = z' := by
        ext j; fin_cases j <;> simp [coordIncPrefixSucc_apply, z, z']
      rw [coordIncDiscreteGrad_apply_of_ne _ (by norm_num [z, z']), hp, hs]
      norm_num [cubicQuarticEnergy, z, z']
    rw [isCoordIncStepForward_iff]
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Dynamics.stdSymplecticMatrix2D_apply, hg1, z, z']
    · simp [Matrix.mulVec, dotProduct, Dynamics.stdSymplecticMatrix2D_apply, hg0, z, z', h]
      norm_num
  · norm_num [cubicQuarticEnergy, z, z']

/-- Negative sharpness witness: replacing the skew-symmetric matrix field with the non-skew
identity matrix `1` violates energy conservation for `IsCoordIncStepForward` even on the smooth
nonlinear Hamiltonian `H(x, y) = x^2 * y + y^4 / 4`. -/
theorem exists_isCoordIncStepForward_not_energy_preserving_of_nonSkew :
    ∃ (K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (H : (Fin 2 → ℝ) → ℝ)
      (h : ℝ) (z z' : Fin 2 → ℝ),
      ¬ Dynamics.IsSkewSymmetricOperatorField K ∧
      IsCoordIncStepForward K H h z z' ∧ H z' ≠ H z := by
  let K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let z : Fin 2 → ℝ := ![0, 1]
  let z' : Fin 2 → ℝ := ![0, 2]
  let h : ℝ := 4 / 15
  refine ⟨K, cubicQuarticEnergy, h, z, z', ?_, ?_, ?_⟩
  · intro hskew
    have h00 := congrFun (congrFun ((Dynamics.isSkewSymmetricOperatorField_iff K).mp hskew 0) 0) 0
    norm_num [K] at h00
  · have hg0 : coordIncDiscreteGrad cubicQuarticEnergy z' z 0 = 0 := by
      have hp0 : coordIncPrefix z' z 0 = z := by
        ext j; fin_cases j <;> simp [coordIncPrefix_apply, z, z']
      rw [coordIncDiscreteGrad_apply_of_eq _ (by simp [z, z']), hp0,
        partialDeriv_zero_cubicQuarticEnergy]
      norm_num [z]
    have hg1 : coordIncDiscreteGrad cubicQuarticEnergy z' z 1 = 15 / 4 := by
      have hp : coordIncPrefix z' z 1 = z := by
        ext j; fin_cases j <;> simp [coordIncPrefix_apply, z, z']
      have hs : coordIncPrefixSucc z' z 1 = z' := by
        ext j; fin_cases j <;> simp [coordIncPrefixSucc_apply, z, z']
      rw [coordIncDiscreteGrad_apply_of_ne _ (by norm_num [z, z']), hp, hs]
      norm_num [cubicQuarticEnergy, z, z']
    rw [isCoordIncStepForward_iff]
    ext i; fin_cases i
    · simp only [Fin.reduceFinMk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, K, Matrix.one_mulVec]
      rw [hg0]; norm_num [z, z']
    · simp only [Fin.reduceFinMk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, K, Matrix.one_mulVec]
      rw [hg1]; norm_num [z, z', h]
  · norm_num [cubicQuarticEnergy, z, z']

end Witnesses

end NumericalAnalysis
