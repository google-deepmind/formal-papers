module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# The Open Unit Ball, Holomorphic Logarithms, and the Radial Derivative

Foundational API for holomorphic function spaces on the open Euclidean unit ball
$\mathbb{B}_n = \{z \in \mathbb{C}^n : \|z\| < 1\}$:
1. Unit ball carrier `Complex.unitBall n` in `EuclideanSpace ℂ (Fin n)` with openness, convexity,
   connectedness, and simple connectedness.
2. Holomorphic logarithm branches on simply connected open domains in complex normed spaces
   (`Complex.exists_differentiableOn_eqOn_exp_comp_of_isSimplyConnected`) and canonical
   `Complex.unitBallLog` and real-exponent powers `Complex.unitBallRpow` on `Complex.unitBall n`.
3. Radial derivative operator $R f(z) = Df(z)(z) = \sum_{j=1}^n z_j \partial_j f(z)$
   (`Complex.radialDeriv`), exponential-slice bridge $(R^m f)(z) = (d/du)^m|_{u=0} f(e^u z)$,
   iterated Leibniz rule, and diagonal action on monomials and multivariate Taylor coefficients.

## Main declarations

* `Complex.unitBall`, `Complex.unitBall_def`, `Complex.mem_unitBall_iff`,
  `Complex.isOpen_unitBall`, `Complex.convex_unitBall`, `Complex.zero_mem_unitBall`,
  `Complex.nonempty_unitBall`, `Complex.isConnected_unitBall`,
  `Complex.isSimplyConnected_unitBall`: open Euclidean unit ball in `EuclideanSpace ℂ (Fin n)`.
* `Complex.exists_differentiableOn_eqOn_exp_comp_of_isSimplyConnected`,
  `Complex.existsUnique_differentiableOn_eqOn_exp_comp_unitBall`,
  `Complex.unitBallLog`, `Complex.unitBallLog_def`, `Complex.differentiableOn_unitBallLog`,
  `Complex.exp_unitBallLog`, `Complex.unitBallLog_zero`, `Complex.eqOn_unitBallLog_of_exp_eqOn`,
  `Complex.unitBallRpow`, `Complex.unitBallRpow_def`, `Complex.differentiableOn_unitBallRpow`,
  `Complex.norm_unitBallRpow_eq`, `Complex.unitBallRpow_zero`, `Complex.unitBallRpow_natCast`,
  `Complex.unitBallRpow_neg_one`, `Complex.unitBallRpow_add`, `Complex.unitBallRpow_sub`:
  holomorphic logarithms and canonical real-exponent powers on `Complex.unitBall n`.
* `Complex.radialDeriv`, `Complex.radialDeriv_def`, `Complex.radialDeriv_apply`,
  `Complex.radialDeriv_eq_sum_partialDeriv`, `Complex.radialDeriv_eq_sum_directionalDeriv`,
  `Complex.radialDeriv_zero_fun`, `Complex.radialDeriv_const`, `Complex.radialDeriv_at_zero`,
  `Complex.iterate_radialDeriv_at_zero`, `Complex.radialDeriv_add`, `Complex.radialDeriv_sub`,
  `Complex.radialDeriv_neg`, `Complex.radialDeriv_const_smul`, `Complex.radialDeriv_const_mul`,
  `Complex.radialDeriv_mul`, `Complex.radialDeriv_congr`, `Complex.iterate_radialDeriv_congr`,
  `Complex.differentiableOn_radialDeriv`, `Complex.differentiableOn_iterate_radialDeriv`,
  `Complex.iterate_radialDeriv_add`, `Complex.iterate_radialDeriv_sub`,
  `Complex.iterate_radialDeriv_const_smul`, `Complex.iterate_radialDeriv_const_mul`,
  `Complex.iterate_radialDeriv_const`, `Complex.hasDerivAt_comp_exp_smul`,
  `Complex.iteratedDeriv_comp_exp_smul`, `Complex.iteratedDeriv_comp_exp_smul_zero`,
  `Complex.iterate_radialDeriv_mul`, `Complex.radialDeriv_monomial`,
  `Complex.iterate_radialDeriv_monomial`, `Complex.holomorphicTaylorCoeff_iterate_radialDeriv`:
  radial derivative operator, exponential-slice bridge, Leibniz rule, and Taylor multiplier law.
* `Complex.radialDeriv_fin2_monomial_witness`, `Complex.unitBallLog_two_add_coord0_witness`:
  concrete non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu, *Roots and Logarithms of Multipliers*,
  arXiv:2405.14401 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### The Open Euclidean Unit Ball -/

section UnitBall

/-- The open Euclidean unit ball `𝔹_n = {z ∈ ℂ^n | ‖z‖ < 1}` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def unitBall (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) := Metric.ball 0 1

/-- Definitional unfolding of `Complex.unitBall`. -/
theorem unitBall_def (n : ℕ) :
    unitBall n = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by rw [unitBall]

/-- Membership characterization of `Complex.unitBall`. -/
@[simp, grind =]
theorem mem_unitBall_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} : z ∈ unitBall n ↔ ‖z‖ < 1 := by
  rw [unitBall, Metric.mem_ball, dist_zero_right]

/-- The open Euclidean unit ball `unitBall n` is open. -/
theorem isOpen_unitBall (n : ℕ) : IsOpen (unitBall n) := Metric.isOpen_ball

/-- The open Euclidean unit ball `unitBall n` is convex over `ℝ`. -/
theorem convex_unitBall (n : ℕ) : Convex ℝ (unitBall n) := convex_ball 0 1

/-- The origin `0` lies in `unitBall n`. -/
theorem zero_mem_unitBall (n : ℕ) : (0 : EuclideanSpace ℂ (Fin n)) ∈ unitBall n := by simp

/-- The open Euclidean unit ball `unitBall n` is nonempty. -/
theorem nonempty_unitBall (n : ℕ) : (unitBall n).Nonempty := ⟨0, zero_mem_unitBall n⟩

/-- The open Euclidean unit ball `unitBall n` is connected. -/
theorem isConnected_unitBall (n : ℕ) : IsConnected (unitBall n) :=
  (convex_unitBall n).isConnected (nonempty_unitBall n)

/-- The open Euclidean unit ball `unitBall n` is simply connected. -/
theorem isSimplyConnected_unitBall (n : ℕ) : IsSimplyConnected (unitBall n) := by
  have : ContractibleSpace (unitBall n) := Metric.contractibleSpace_ball one_pos
  exact SimplyConnectedSpace.ofContractible _

end UnitBall

/-! ### Holomorphic Logarithms and Fractional Powers -/

section HolomorphicLog

private noncomputable def localLogBranch (a v : ℂ) : ℂ := a + Complex.log (v / Complex.exp a)

private theorem differentiableAt_localLogBranch {a v : ℂ}
    (h : v / Complex.exp a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (localLogBranch a) v :=
  ((differentiableAt_id.div_const _).clog h).const_add _

private theorem localLogBranch_exp {a w : ℂ} (h₁ : -Real.pi < (w - a).im)
    (h₂ : (w - a).im ≤ Real.pi) : localLogBranch a (Complex.exp w) = w := by
  rw [localLogBranch, ← Complex.exp_sub, Complex.log_exp h₁ h₂]; ring

/-- **Holomorphic logarithm on a simply connected domain in a complex normed space.** If `U` is a
simply connected open subset of a complex normed space `E` and `f : E → ℂ` is holomorphic and
nowhere zero on `U`, then there exists a holomorphic function `g : E → ℂ` on `U` with
`Complex.exp (g z) = f z` for all `z ∈ U`. -/
theorem exists_differentiableOn_eqOn_exp_comp_of_isSimplyConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) (hf_ne : ∀ z ∈ U, f z ≠ 0) :
    ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, Complex.exp (g z) = f z := by
  have hU₀ : (0 : ℂ) ∉ f '' U := by rintro ⟨z, hz, hz0⟩; exact hf_ne z hz hz0
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hf.continuousOn hU₀
  refine ⟨L, fun z₀ hz₀ ↦ ?_, fun z hz ↦ hLeq hz⟩
  have hLat : ContinuousAt L z₀ := hLc.continuousAt (hUo.mem_nhds hz₀)
  have hstrip : ∀ᶠ z in nhds z₀, |(L z - L z₀).im| < Real.pi := by
    have hcont : ContinuousAt (fun z ↦ |(L z - L z₀).im|) z₀ :=
      (continuous_abs.comp Complex.continuous_im).continuousAt.comp (hLat.sub continuousAt_const)
    exact hcont (Iio_mem_nhds (by simp [Real.pi_pos]))
  have hev : L =ᶠ[nhds z₀] localLogBranch (L z₀) ∘ f := by
    filter_upwards [hstrip, hUo.mem_nhds hz₀] with z hz hzU
    simp only [Function.comp_apply, (hLeq hzU).symm]
    exact (localLogBranch_exp (by linarith [(abs_lt.mp hz).1]) (abs_lt.mp hz).2.le).symm
  have hslit : f z₀ / Complex.exp (L z₀) ∈ Complex.slitPlane := by
    rw [← hLeq hz₀, Function.comp_apply, div_self (Complex.exp_ne_zero _)]
    exact Complex.one_mem_slitPlane
  exact (((differentiableAt_localLogBranch hslit).comp z₀
    ((hf z₀ hz₀).differentiableAt (hUo.mem_nhds hz₀))).congr_of_eventuallyEq hev)
    |>.differentiableWithinAt

end HolomorphicLog

section UnitBallLog

variable {n : ℕ}

/-- **Existence and uniqueness of the normalized holomorphic logarithm on `unitBall n`.** For any
nowhere-vanishing holomorphic function `f` on `unitBall n`, there is a holomorphic `g` on
`unitBall n` with `exp (g z) = f z` for all `z ∈ unitBall n` and `g 0 = Complex.log (f 0)`, and
any two such functions agree on `unitBall n`. -/
theorem existsUnique_differentiableOn_eqOn_exp_comp_unitBall
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0) :
    ∃ g : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ g (unitBall n) ∧
      (∀ z ∈ unitBall n, Complex.exp (g z) = f z) ∧
      g 0 = Complex.log (f 0) ∧
      ∀ g' : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ g' (unitBall n) →
        (∀ z ∈ unitBall n, Complex.exp (g' z) = f z) →
        g' 0 = Complex.log (f 0) →
        Set.EqOn g' g (unitBall n) := by
  obtain ⟨g₀, hg₀_diff, hg₀_exp⟩ :=
    exists_differentiableOn_eqOn_exp_comp_of_isSimplyConnected
      (isSimplyConnected_unitBall n) (isOpen_unitBall n) hf hf_ne
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ g₀ z + (Complex.log (f 0) - g₀ 0)
  have hg_diff : DifferentiableOn ℂ g (unitBall n) := hg₀_diff.add_const _
  have hg_exp : ∀ z ∈ unitBall n, Complex.exp (g z) = f z := by
    intro z hz
    have h0 : Complex.exp (Complex.log (f 0)) = Complex.exp (g₀ 0) := by
      rw [Complex.exp_log (hf_ne 0 (zero_mem_unitBall n)), hg₀_exp 0 (zero_mem_unitBall n)]
    simp only [g, Complex.exp_add, Complex.exp_sub, h0, div_self (Complex.exp_ne_zero _), mul_one]
    exact hg₀_exp z hz
  refine ⟨g, hg_diff, hg_exp, by simp [g], fun g' hg'_diff hg'_exp hg'0 ↦
    Complex.isCoveringMap_exp.eqOn_of_comp_eqOn (isConnected_unitBall n).isPreconnected
      hg'_diff.continuousOn hg_diff.continuousOn
      (fun z hz ↦ Subtype.ext ((hg'_exp z hz).trans (hg_exp z hz).symm))
      (zero_mem_unitBall n) (by simp [g, hg'0])⟩

/-- The canonically normalized holomorphic logarithm of a nowhere-vanishing holomorphic function
`f` on `unitBall n`, satisfying `exp (unitBallLog f z) = f z` on `unitBall n` and
`unitBallLog f 0 = Complex.log (f 0)`. Defaults to `0` if the hypotheses fail. -/
noncomputable def unitBallLog (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    EuclideanSpace ℂ (Fin n) → ℂ := by
  classical exact if h : DifferentiableOn ℂ f (unitBall n) ∧ ∀ z ∈ unitBall n, f z ≠ 0 then
    (existsUnique_differentiableOn_eqOn_exp_comp_unitBall h.1 h.2).choose else 0

/-- Definitional unfolding of `Complex.unitBallLog`. -/
theorem unitBallLog_def (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    unitBallLog f = by
      classical exact if h : DifferentiableOn ℂ f (unitBall n) ∧ ∀ z ∈ unitBall n, f z ≠ 0 then
        (existsUnique_differentiableOn_eqOn_exp_comp_unitBall h.1 h.2).choose else 0 := by
  rw [unitBallLog]

private lemma unitBallLog_spec {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0) :
    DifferentiableOn ℂ (unitBallLog f) (unitBall n) ∧
      (∀ z ∈ unitBall n, Complex.exp (unitBallLog f z) = f z) ∧
      unitBallLog f 0 = Complex.log (f 0) := by
  classical
  rw [unitBallLog, dite_eq_left_of_eq_true (eq_true ⟨hf, hf_ne⟩)]
  have hs := (existsUnique_differentiableOn_eqOn_exp_comp_unitBall hf hf_ne).choose_spec
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- `unitBallLog f` is complex differentiable on `unitBall n` whenever `f` is complex
differentiable and nowhere zero on `unitBall n`. -/
theorem differentiableOn_unitBallLog {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0) :
    DifferentiableOn ℂ (unitBallLog f) (unitBall n) := (unitBallLog_spec hf hf_ne).1

/-- `Complex.exp (unitBallLog f z) = f z` for every `z ∈ unitBall n` when `f` is holomorphic and
nowhere zero on `unitBall n`. -/
theorem exp_unitBallLog {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    Complex.exp (unitBallLog f z) = f z := (unitBallLog_spec hf hf_ne).2.1 z hz

/-- Normalization at the origin: `unitBallLog f 0 = Complex.log (f 0)`. -/
theorem unitBallLog_zero {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0) :
    unitBallLog f 0 = Complex.log (f 0) := (unitBallLog_spec hf hf_ne).2.2

/-- Any continuous logarithm `g` of `f` on `unitBall n` satisfying `g 0 = Complex.log (f 0)` agrees
with `unitBallLog f` on `unitBall n`. -/
theorem eqOn_unitBallLog_of_exp_eqOn {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0)
    (hg : ContinuousOn g (unitBall n)) (hg_exp : ∀ z ∈ unitBall n, Complex.exp (g z) = f z)
    (hg0 : g 0 = Complex.log (f 0)) :
    Set.EqOn g (unitBallLog f) (unitBall n) :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn (isConnected_unitBall n).isPreconnected hg
    (differentiableOn_unitBallLog hf hf_ne).continuousOn
    (fun z hz ↦ Subtype.ext ((hg_exp z hz).trans (exp_unitBallLog hf hf_ne hz).symm))
    (zero_mem_unitBall n) (hg0.trans (unitBallLog_zero hf hf_ne).symm)

/-- The canonical real-exponent holomorphic power `f^t(z) = exp (t * unitBallLog f z)` on
`unitBall n`. -/
noncomputable def unitBallRpow (f : EuclideanSpace ℂ (Fin n) → ℂ) (t : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ := Complex.exp ((t : ℂ) * unitBallLog f z)

/-- Definitional unfolding of `Complex.unitBallRpow`. -/
theorem unitBallRpow_def (f : EuclideanSpace ℂ (Fin n) → ℂ) (t : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    unitBallRpow f t z = Complex.exp ((t : ℂ) * unitBallLog f z) := by rw [unitBallRpow]

/-- `unitBallRpow f t` is holomorphic on `unitBall n` when `f` is holomorphic and nowhere zero on
`unitBall n`. -/
theorem differentiableOn_unitBallRpow {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0) (t : ℝ) :
    DifferentiableOn ℂ (unitBallRpow f t) (unitBall n) :=
  fun z hz ↦ ((differentiableOn_unitBallLog hf hf_ne z hz).const_mul (t : ℂ)).cexp

/-- Modulus identity: `‖unitBallRpow f t z‖ = ‖f z‖ ^ t` for `z ∈ unitBall n`. -/
theorem norm_unitBallRpow_eq {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0) (t : ℝ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖unitBallRpow f t z‖ = ‖f z‖ ^ t := by
  rw [unitBallRpow_def, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, show ‖f z‖ = Real.exp (unitBallLog f z).re by
      rw [← exp_unitBallLog hf hf_ne hz, Complex.norm_exp],
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

/-- Zeroth power: `unitBallRpow f 0 z = 1`. -/
@[simp, grind =]
theorem unitBallRpow_zero (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    unitBallRpow f 0 z = 1 := by simp [unitBallRpow_def]

/-- Natural-number power compatibility: `unitBallRpow f (k : ℝ) z = f z ^ k` on `unitBall n`. -/
theorem unitBallRpow_natCast {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0) (k : ℕ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    unitBallRpow f (k : ℝ) z = f z ^ k := by
  rw [unitBallRpow_def, Complex.ofReal_natCast, exp_natCast_mul, exp_unitBallLog hf hf_ne hz]

/-- Reciprocal compatibility: `unitBallRpow f (-1) z = (f z)⁻¹` on `unitBall n`. -/
theorem unitBallRpow_neg_one {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (hf_ne : ∀ z ∈ unitBall n, f z ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    unitBallRpow f (-1) z = (f z)⁻¹ := by
  simp only [unitBallRpow_def, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
    Complex.exp_neg, exp_unitBallLog hf hf_ne hz]

/-- Additive exponent law for `unitBallRpow`. -/
theorem unitBallRpow_add (f : EuclideanSpace ℂ (Fin n) → ℂ) (s t : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    unitBallRpow f (s + t) z = unitBallRpow f s z * unitBallRpow f t z := by
  simp only [unitBallRpow_def, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Subtractive exponent law for `unitBallRpow`. -/
theorem unitBallRpow_sub (f : EuclideanSpace ℂ (Fin n) → ℂ) (s t : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    unitBallRpow f (s - t) z = unitBallRpow f s z / unitBallRpow f t z := by
  simp only [unitBallRpow_def, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

end UnitBallLog

/-! ### The Radial Derivative Operator -/

section RadialDeriv

variable {n : ℕ}

/-- The radial derivative operator `R f (z) = Df(z)(z) = ∑ j, z_j ∂_j f(z)` on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def radialDeriv (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ := fderiv ℂ f z z

/-- Definitional unfolding of `Complex.radialDeriv` as a function. -/
theorem radialDeriv_def (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    radialDeriv f = fun z ↦ fderiv ℂ f z z := by funext z; rw [radialDeriv]

/-- Evaluation formula for `Complex.radialDeriv`. -/
@[simp, grind =]
theorem radialDeriv_apply (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv f z = fderiv ℂ f z z := by rw [radialDeriv]

private lemma euclideanSpace_eq_sum_single (z : EuclideanSpace ℂ (Fin n)) :
    z = ∑ j : Fin n, z j • EuclideanSpace.single j (1 : ℂ) := by
  ext i; simp [EuclideanSpace.single, Pi.single_apply]

/-- Coordinate expansion of the radial derivative:
`radialDeriv f z = ∑ j : Fin n, z j * fderiv ℂ f z (EuclideanSpace.single j 1)`. -/
theorem radialDeriv_eq_sum_partialDeriv (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv f z = ∑ j : Fin n, z j * fderiv ℂ f z (EuclideanSpace.single j 1) := by
  rw [radialDeriv_apply]
  nth_rw 2 [euclideanSpace_eq_sum_single z]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

/-- Coordinate expansion of `radialDeriv f z` in terms of one-variable coordinate directional
derivatives when `f` is complex differentiable at `z`. -/
theorem radialDeriv_eq_sum_directionalDeriv {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hf : DifferentiableAt ℂ f z) :
    radialDeriv f z =
      ∑ j : Fin n, z j * deriv (fun w : ℂ ↦ f (z + w • EuclideanSpace.single j 1)) 0 := by
  rw [radialDeriv_eq_sum_partialDeriv]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (z j * ·) ?_
  have h1 : HasDerivAt (fun w : ℂ ↦ w • EuclideanSpace.single j (1 : ℂ))
      (EuclideanSpace.single j (1 : ℂ)) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_id' (0 : ℂ)).smul_const (EuclideanSpace.single j (1 : ℂ))
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • EuclideanSpace.single j 1) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 (h1.const_add z)).deriv.symm

/-- The radial derivative of the zero function is `0`. -/
theorem radialDeriv_zero_fun (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv (0 : EuclideanSpace ℂ (Fin n) → ℂ) z = 0 := by simp [radialDeriv_apply]

/-- The radial derivative of a constant function is `0`. -/
theorem radialDeriv_const (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv (fun _ ↦ c) z = 0 := by simp [radialDeriv_apply]

/-- The radial derivative of any function vanishes at the origin `0`. -/
theorem radialDeriv_at_zero (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    radialDeriv f 0 = 0 := by simp [radialDeriv_apply]

/-- Every positive iterate of `radialDeriv` vanishes at the origin `0`. -/
theorem iterate_radialDeriv_at_zero (f : EuclideanSpace ℂ (Fin n) → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (radialDeriv^[m] f) 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply']
  exact radialDeriv_at_zero _

/-- Additivity of `radialDeriv` at a point of complex differentiability. -/
theorem radialDeriv_add {f h : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) :
    radialDeriv (fun x ↦ f x + h x) z = radialDeriv f z + radialDeriv h z := by
  simp [radialDeriv_apply, fderiv_fun_add hf hh]

/-- Subtractivity of `radialDeriv` at a point of complex differentiability. -/
theorem radialDeriv_sub {f h : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) :
    radialDeriv (fun x ↦ f x - h x) z = radialDeriv f z - radialDeriv h z := by
  simp [radialDeriv_apply, fderiv_fun_sub hf hh]

/-- Negation commutes with `radialDeriv`. -/
theorem radialDeriv_neg (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv (fun x ↦ -f x) z = -radialDeriv f z := by
  simp [radialDeriv_apply, fderiv_fun_neg]

/-- Scalar multiplication commutes with `radialDeriv`. -/
theorem radialDeriv_const_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv (fun x ↦ c • f x) z = c • radialDeriv f z := by
  change fderiv ℂ (c • f) z z = c • fderiv ℂ f z z
  rw [fderiv_const_smul_field c]; rfl

/-- Constant multiplication commutes with `radialDeriv`. -/
theorem radialDeriv_const_mul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv (fun x ↦ c * f x) z = c * radialDeriv f z := by
  simpa only [smul_eq_mul] using radialDeriv_const_smul c f z

/-- Product rule for `radialDeriv` at a point of complex differentiability. -/
theorem radialDeriv_mul {f h : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) :
    radialDeriv (fun x ↦ f x * h x) z = radialDeriv f z * h z + f z * radialDeriv h z := by
  rw [radialDeriv_apply, (hf.hasFDerivAt.fun_mul hh.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, radialDeriv_apply]; ring

/-- Local congruence for `radialDeriv` on an open set `U`. -/
theorem radialDeriv_congr {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hfg : Set.EqOn f g U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) : radialDeriv f z = radialDeriv g z := by
  simp [radialDeriv_apply, (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hfg).fderiv_eq]

/-- Local congruence for iterated radial derivatives `radialDeriv^[m]` on an open set `U`. -/
theorem iterate_radialDeriv_congr {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hfg : Set.EqOn f g U) (m : ℕ) :
    Set.EqOn (radialDeriv^[m] f) (radialDeriv^[m] g) U := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact radialDeriv_congr hU ih hz

/-- The radial derivative preserves holomorphicity on open subsets of `EuclideanSpace ℂ (Fin n)`. -/
theorem differentiableOn_radialDeriv {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (radialDeriv f) U := by
  rw [radialDeriv_def]
  exact ((hf.analyticOnNhd_of_finiteDimensional hU).fderiv.differentiableOn).clm_apply
    differentiableOn_id

/-- Every iterate `radialDeriv^[m]` preserves holomorphicity on open subsets of
`EuclideanSpace ℂ (Fin n)`. -/
theorem differentiableOn_iterate_radialDeriv {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f U) (m : ℕ) :
    DifferentiableOn ℂ (radialDeriv^[m] f) U := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ']; exact differentiableOn_radialDeriv hU ih

/-- Additivity of iterated radial derivatives on an open set `U`. -/
theorem iterate_radialDeriv_add {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f U)
    (hh : DifferentiableOn ℂ h U) (m : ℕ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    (radialDeriv^[m] (fun x ↦ f x + h x)) z = (radialDeriv^[m] f) z + (radialDeriv^[m] h) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      radialDeriv_congr hU (fun _ hx ↦ ih hx) hz]
    exact radialDeriv_add
      ((differentiableOn_iterate_radialDeriv hU hf m z hz).differentiableAt (hU.mem_nhds hz))
      ((differentiableOn_iterate_radialDeriv hU hh m z hz).differentiableAt (hU.mem_nhds hz))

/-- Subtractivity of iterated radial derivatives on an open set `U`. -/
theorem iterate_radialDeriv_sub {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {f h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f U)
    (hh : DifferentiableOn ℂ h U) (m : ℕ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    (radialDeriv^[m] (fun x ↦ f x - h x)) z = (radialDeriv^[m] f) z - (radialDeriv^[m] h) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      radialDeriv_congr hU (fun _ hx ↦ ih hx) hz]
    exact radialDeriv_sub
      ((differentiableOn_iterate_radialDeriv hU hf m z hz).differentiableAt (hU.mem_nhds hz))
      ((differentiableOn_iterate_radialDeriv hU hh m z hz).differentiableAt (hU.mem_nhds hz))

/-- Scalar multiplication commutes with iterated radial derivatives. -/
theorem iterate_radialDeriv_const_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (radialDeriv^[m] (fun x ↦ c • f x)) z = c • (radialDeriv^[m] f) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show radialDeriv^[m] (fun x ↦ c • f x) = fun x ↦ c • (radialDeriv^[m] f) x from funext ih,
      radialDeriv_const_smul]

/-- Constant multiplication commutes with iterated radial derivatives. -/
theorem iterate_radialDeriv_const_mul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (radialDeriv^[m] (fun x ↦ c * f x)) z = c * (radialDeriv^[m] f) z := by
  simpa only [smul_eq_mul] using iterate_radialDeriv_const_smul c f m z

private lemma iterate_radialDeriv_zero_fun (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (radialDeriv^[m] (0 : EuclideanSpace ℂ (Fin n) → ℂ)) z = 0 := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      show radialDeriv^[m] (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 from funext ih,
      radialDeriv_zero_fun]

/-- Every positive iterate of `radialDeriv` annihilates constant functions. -/
theorem iterate_radialDeriv_const (c : ℂ) {m : ℕ} (hm : 1 ≤ m) (z : EuclideanSpace ℂ (Fin n)) :
    (radialDeriv^[m] (fun _ ↦ c)) z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply,
    show radialDeriv (fun _ : EuclideanSpace ℂ (Fin n) ↦ c) = 0 from funext (radialDeriv_const c)]
  exact iterate_radialDeriv_zero_fun k z

end RadialDeriv

/-! ### Exponential-Slice Bridge and Iterated Leibniz Rule -/

section ExponentialSlice

variable {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}

/-- **First-order exponential-slice bridge.** For `f` holomorphic on an open set `U` and
`Complex.exp w • z ∈ U`, the derivative of `u ↦ f (Complex.exp u • z)` at `w` equals
`radialDeriv f (Complex.exp w • z)`. -/
theorem hasDerivAt_comp_exp_smul (hU : IsOpen U) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : EuclideanSpace ℂ (Fin n)} {w : ℂ}
    (hw : Complex.exp w • z ∈ U) :
    HasDerivAt (fun u : ℂ ↦ f (Complex.exp u • z)) (radialDeriv f (Complex.exp w • z)) w := by
  have hf_at : HasFDerivAt f (fderiv ℂ f (Complex.exp w • z)) (Complex.exp w • z) :=
    ((hf _ hw).differentiableAt (hU.mem_nhds hw)).hasFDerivAt
  rw [radialDeriv_apply]
  exact hf_at.comp_hasDerivAt w ((Complex.hasDerivAt_exp w).smul_const z)

/-- **Higher-order exponential-slice bridge.** For `f` holomorphic on an open set `U`, `m : ℕ`,
and `Complex.exp w • z ∈ U`, the `m`-th complex derivative of `u ↦ f (Complex.exp u • z)` at `w`
equals `(radialDeriv^[m] f) (Complex.exp w • z)`. -/
theorem iteratedDeriv_comp_exp_smul (hU : IsOpen U) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : EuclideanSpace ℂ (Fin n)} (m : ℕ) {w : ℂ}
    (hw : Complex.exp w • z ∈ U) :
    iteratedDeriv m (fun u : ℂ ↦ f (Complex.exp u • z)) w =
      (radialDeriv^[m] f) (Complex.exp w • z) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hVopen : IsOpen {u : ℂ | Complex.exp u • z ∈ U} :=
      hU.preimage (Complex.continuous_exp.smul continuous_const)
    have hev : deriv (fun u : ℂ ↦ f (Complex.exp u • z)) =ᶠ[nhds w]
        fun u : ℂ ↦ radialDeriv f (Complex.exp u • z) := by
      filter_upwards [hVopen.mem_nhds hw] with u hu
      exact (hasDerivAt_comp_exp_smul hU hf hu).deriv
    rw [hev.iteratedDeriv_eq m]
    exact ih (differentiableOn_radialDeriv hU hf)

/-- **Exponential-slice bridge at the origin.** For `f` holomorphic on an open set `U` and `z ∈ U`,
`(radialDeriv^[m] f) z = iteratedDeriv m (fun u ↦ f (Complex.exp u • z)) 0`. -/
theorem iteratedDeriv_comp_exp_smul_zero (hU : IsOpen U) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) (m : ℕ) :
    iteratedDeriv m (fun u : ℂ ↦ f (Complex.exp u • z)) 0 = (radialDeriv^[m] f) z := by
  have hw : Complex.exp (0 : ℂ) • z ∈ U := by simpa using hz
  simpa using iteratedDeriv_comp_exp_smul hU hf m hw

/-- **Iterated Leibniz rule for `radialDeriv`.** For `f, h` holomorphic on an open set `U` and
`z ∈ U`,
`(radialDeriv^[m] (f * h)) z = ∑ ν ∈ Finset.range (m + 1), m.choose ν * R^ν f z * R^(m-ν) h z`. -/
theorem iterate_radialDeriv_mul (hU : IsOpen U) {f h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f U) (hh : DifferentiableOn ℂ h U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) (m : ℕ) :
    (radialDeriv^[m] (fun x ↦ f x * h x)) z =
      ∑ ν ∈ Finset.range (m + 1),
        (m.choose ν : ℂ) * (radialDeriv^[ν] f z) * (radialDeriv^[m - ν] h z) := by
  have hcd : ∀ {k : EuclideanSpace ℂ (Fin n) → ℂ}, DifferentiableOn ℂ k U →
      ContDiffAt ℂ m (fun u : ℂ ↦ k (Complex.exp u • z)) 0 := fun hk ↦
    ((DifferentiableOn.analyticAt (s := {u : ℂ | Complex.exp u • z ∈ U})
      (fun _ hu ↦ (hasDerivAt_comp_exp_smul hU hk hu).differentiableAt.differentiableWithinAt)
      ((hU.preimage (Complex.continuous_exp.smul continuous_const)).mem_nhds
        (by simpa using hz))).contDiffAt).of_le le_top
  rw [← iteratedDeriv_comp_exp_smul_zero hU (hf.fun_mul hh) hz m,
    iteratedDeriv_fun_mul (hcd hf) (hcd hh)]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [iteratedDeriv_comp_exp_smul_zero hU hf hz ν,
      iteratedDeriv_comp_exp_smul_zero hU hh hz (m - ν)]

end ExponentialSlice

/-! ### Action on Monomials and Multivariate Taylor Coefficients -/

section MonomialsAndTaylor

variable {n : ℕ}

private lemma differentiable_finset_prod (s : Finset (Fin n)) (α : Fin n → ℕ) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j ∈ s, z j ^ α j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hfun : (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ i ∈ insert j s, z i ^ α i) =
        fun z ↦ z j ^ α j * ∏ i ∈ s, z i ^ α i := funext fun z ↦ Finset.prod_insert hj
    rw [hfun]
    exact (((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable).pow (α j)).fun_mul ih

private lemma iteratedDeriv_exp_const_mul (c : ℂ) (m : ℕ) (w : ℂ) :
    iteratedDeriv m (fun u : ℂ ↦ Complex.exp (c * u)) w = c ^ m * Complex.exp (c * w) := by
  induction m generalizing w with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun u : ℂ ↦ Complex.exp (c * u)) =
        fun u : ℂ ↦ c * Complex.exp (c * u) := by
      funext u
      have h1 : HasDerivAt (fun t : ℂ ↦ c * t) c u := by simpa using (hasDerivAt_id' u).const_mul c
      have h2 : HasDerivAt (fun t : ℂ ↦ Complex.exp (c * t)) (Complex.exp (c * u) * c) u :=
        (Complex.hasDerivAt_exp (c * u)).comp u h1
      rw [h2.deriv, mul_comm]
    rw [hderiv, iteratedDeriv_const_mul_field, ih, pow_succ', mul_assoc]

/-- **Iterated radial derivative of a monomial.** Each monomial `z ↦ ∏ j, z j ^ α j` is an
eigenfunction of `radialDeriv^[m]` with eigenvalue `(∑ j, α j) ^ m`. -/
theorem iterate_radialDeriv_monomial (α : Fin n → ℕ) (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (radialDeriv^[m] (fun w : EuclideanSpace ℂ (Fin n) ↦ ∏ j, w j ^ α j)) z =
      ((∑ j, α j : ℕ) : ℂ) ^ m * ∏ j, z j ^ α j := by
  rw [← iteratedDeriv_comp_exp_smul_zero isOpen_univ
    (differentiable_finset_prod Finset.univ α).differentiableOn (mem_univ z) m]
  have hslice : (fun u : ℂ ↦ ∏ j : Fin n, (Complex.exp u • z) j ^ α j) =
      fun u : ℂ ↦ Complex.exp (((∑ j : Fin n, α j : ℕ) : ℂ) * u) * ∏ j : Fin n, z j ^ α j := by
    funext u
    have hprod : (∏ j : Fin n, (Complex.exp u • z) j ^ α j) =
        (∏ j : Fin n, Complex.exp u ^ α j) * ∏ j : Fin n, z j ^ α j := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [hprod, Finset.prod_pow_eq_pow_sum, ← exp_natCast_mul]
  rw [hslice, iteratedDeriv_mul_const_field, iteratedDeriv_exp_const_mul]
  simp

/-- **Radial derivative of a monomial.** `radialDeriv (fun w ↦ ∏ j, w j ^ α j) z =
(∑ j, α j) * ∏ j, z j ^ α j`. -/
theorem radialDeriv_monomial (α : Fin n → ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    radialDeriv (fun w : EuclideanSpace ℂ (Fin n) ↦ ∏ j, w j ^ α j) z =
      ((∑ j, α j : ℕ) : ℂ) * ∏ j, z j ^ α j := by
  simpa using iterate_radialDeriv_monomial α 1 z

private lemma symm_mem_unitBall_iff {z : Fin n → ℂ} :
    (EuclideanSpace.equiv (Fin n) ℂ).symm z ∈ unitBall n ↔ ∑ j : Fin n, ‖z j‖ ^ 2 < 1 := by
  rw [mem_unitBall_iff]
  have hsq : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm z‖ ^ 2 = ∑ j : Fin n, ‖z j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [← hsq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm z)],
    fun h ↦ by nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm z)]⟩

private lemma closedPolydisc_subset_euclideanUnitBall (n : ℕ) :
    (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) (2 * (4 * ((n : ℝ) + 1))⁻¹)) ⊆
      {z : Fin n → ℂ | ∑ j : Fin n, ‖z j‖ ^ 2 < 1} := by
  intro w hw
  set ρ : ℝ := (4 * ((n : ℝ) + 1))⁻¹
  have hle : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (n : ℝ) * (2 * ρ) ^ 2 := by
    calc ∑ j : Fin n, ‖w j‖ ^ 2
        ≤ ∑ _j : Fin n, (2 * ρ) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (by simpa using hw j trivial) 2
      _ = (n : ℝ) * (2 * ρ) ^ 2 := by simp
  have hden : (0 : ℝ) < (4 * ((n : ℝ) + 1)) ^ 2 := by positivity
  refine hle.trans_lt ?_
  dsimp [ρ]
  rw [mul_pow, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_one hden]
  nlinarith

private lemma hasSum_radialDeriv_on_polydisc
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hc_bound : ∀ β : Fin n → ℕ,
      ‖holomorphicTaylorCoeff (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 β‖ ≤
        M * ∏ j : Fin n, (2 * (4 * ((n : ℝ) + 1))⁻¹)⁻¹ ^ β j)
    {z : Fin n → ℂ}
    (hz : z ∈ univ.pi fun _ : Fin n ↦ ball (0 : ℂ) ((4 * ((n : ℝ) + 1))⁻¹ / 2)) :
    HasSum
      (fun β : Fin n → ℕ ↦ (∏ j, z j ^ β j) •
        (((∑ j, β j : ℕ) : ℂ) *
          holomorphicTaylorCoeff (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 β))
      ((radialDeriv f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) z) := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let U : Set (Fin n → ℂ) := {w : Fin n → ℂ | ∑ j : Fin n, ‖w j‖ ^ 2 < 1}
  let g : (Fin n → ℂ) → ℂ := f ∘ e.symm
  let ρ : ℝ := (4 * ((n : ℝ) + 1))⁻¹
  have hρ_pos : 0 < ρ := by positivity
  have hg : DifferentiableOn ℂ g U :=
    hf.comp e.symm.differentiable.differentiableOn (fun _ hw ↦ symm_mem_unitBall_iff.mpr hw)
  let c : (Fin n → ℕ) → ℂ := holomorphicTaylorCoeff g 0
  let u : (Fin n → ℕ) → ℝ := fun β ↦ M * ∏ j : Fin n, (3 / 4 : ℝ) ^ β j
  have hu : Summable u :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin n ↦ (3 / 4 : ℝ))
      fun _ ↦ by norm_num).summable.mul_left M
  let φ : (Fin n → ℕ) → ℂ → ℂ := fun β t ↦ t ^ (∑ j, β j) * ((∏ j, z j ^ β j) * c β)
  let φ' : (Fin n → ℕ) → ℂ → ℂ :=
    fun β t ↦ ((∑ j, β j : ℕ) : ℂ) * t ^ (∑ j, β j - 1) * ((∏ j, z j ^ β j) * c β)
  have hφ'_bound : ∀ β t, t ∈ ball (0 : ℂ) (3 / 2) → ‖φ' β t‖ ≤ u β := by
    intro β t ht
    set d : ℕ := ∑ j, β j
    have hd_two : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    have hpow_t : ‖t‖ ^ (d - 1) ≤ (3 / 2 : ℝ) ^ d :=
      (pow_le_pow_left₀ (norm_nonneg t) (mem_ball_zero_iff.mp ht).le (d - 1)).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1))
    have hprod_z : ‖∏ j : Fin n, z j ^ β j‖ ≤ ∏ j : Fin n, (ρ / 2) ^ β j := by
      calc ‖∏ j : Fin n, z j ^ β j‖ = ∏ j : Fin n, ‖z j‖ ^ β j := by simp [norm_prod, norm_pow]
        _ ≤ ∏ j : Fin n, (ρ / 2) ^ β j := by
            gcongr with j; exact (mem_ball_zero_iff.mp (hz j trivial)).le
    have hprod_mul : (∏ j : Fin n, (ρ / 2) ^ β j) * (∏ j : Fin n, (2 * ρ)⁻¹ ^ β j) =
        (1 / 4 : ℝ) ^ d := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← mul_pow]; congr 1; field_simp [hρ_pos.ne']; norm_num
    have hstep : (d : ℝ) * (3 / 2 : ℝ) ^ d * (1 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ d :=
      calc (d : ℝ) * (3 / 2 : ℝ) ^ d * (1 / 4 : ℝ) ^ d
          ≤ (2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d * (1 / 4 : ℝ) ^ d := by gcongr
        _ = (2 * (3 / 2) * (1 / 4) : ℝ) ^ d := by simp only [mul_pow]
        _ = (3 / 4 : ℝ) ^ d := by norm_num
    calc ‖φ' β t‖ = (d : ℝ) * ‖t‖ ^ (d - 1) * (‖∏ j : Fin n, z j ^ β j‖ * ‖c β‖) := by
          simp only [φ', d, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ (d : ℝ) * (3 / 2 : ℝ) ^ d *
            ((∏ j : Fin n, (ρ / 2) ^ β j) * (M * ∏ j : Fin n, (2 * ρ)⁻¹ ^ β j)) := by
          gcongr; exact hc_bound β
      _ = M * ((d : ℝ) * (3 / 2 : ℝ) ^ d * (1 / 4 : ℝ) ^ d) := by rw [← hprod_mul]; ring
      _ ≤ M * (3 / 4 : ℝ) ^ d := mul_le_mul_of_nonneg_left hstep hM_nonneg
      _ = u β := by rw [← Finset.prod_pow_eq_pow_sum]
  have htz_mem : ∀ t ∈ ball (0 : ℂ) (3 / 2), t • z ∈ U := fun t ht ↦
    closedPolydisc_subset_euclideanUnitBall n fun j _ ↦ by
      rw [mem_closedBall_zero_iff, Pi.smul_apply, smul_eq_mul, norm_mul]
      have ht_lt : ‖t‖ < 3 / 2 := mem_ball_zero_iff.mp ht
      have hz_lt : ‖z j‖ < ρ / 2 := mem_ball_zero_iff.mp (hz j trivial)
      nlinarith [norm_nonneg t, norm_nonneg (z j)]
  have htsum_eq : ∀ t ∈ ball (0 : ℂ) (3 / 2), (∑' β : Fin n → ℕ, φ β t) = g (t • z) := fun t ht ↦
    ((hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_euclideanUnitBall n)
      (isCompleteReinhardt_euclideanUnitBall n) hg (htz_mem t ht)).congr_fun fun β ↦ by
      simp only [φ, smul_eq_mul, Pi.smul_apply]
      rw [show (∏ j : Fin n, (t * z j) ^ β j) = t ^ (∑ j, β j) * ∏ j : Fin n, z j ^ β j by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ mul_pow t (z j) (β j), mul_assoc]).tsum_eq
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) (3 / 2) := by rw [mem_ball_zero_iff, norm_one]; norm_num
  have hzU : z ∈ U := by simpa only [one_smul] using htz_mem 1 h1_mem
  have hφ_sum1 : Summable fun β : Fin n → ℕ ↦ φ β 1 :=
    ((hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt (isOpen_euclideanUnitBall n)
      (isCompleteReinhardt_euclideanUnitBall n) hg hzU).congr_fun fun β ↦ by simp [φ, c]).summable
  have hderiv_tsum : HasDerivAt (fun t : ℂ ↦ ∑' β : Fin n → ℕ, φ β t)
      (∑' β : Fin n → ℕ, φ' β 1) 1 :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (0 : ℂ) (3 / 2)).isPreconnected
      (fun β t _ ↦ (hasDerivAt_pow (∑ j, β j) t).mul_const _) hφ'_bound h1_mem hφ_sum1 h1_mem
  have hderiv_g : HasDerivAt (fun t : ℂ ↦ g (t • z)) (radialDeriv f (e.symm z)) 1 := by
    rw [show (fun t : ℂ ↦ g (t • z)) = fun t : ℂ ↦ f (t • e.symm z) from
      funext fun t ↦ by simp [g, map_smul]]
    have hzB : e.symm z ∈ unitBall n := symm_mem_unitBall_iff.mpr hzU
    have hf_at : HasFDerivAt f (fderiv ℂ f (e.symm z)) ((1 : ℂ) • e.symm z) := by
      simpa only [one_smul] using
        ((hf _ hzB).differentiableAt ((isOpen_unitBall n).mem_nhds hzB)).hasFDerivAt
    rw [radialDeriv_apply]
    exact hf_at.comp_hasDerivAt 1 (by simpa using (hasDerivAt_id' (1 : ℂ)).smul_const (e.symm z))
  have hval_eq : (∑' β : Fin n → ℕ, φ' β 1) = radialDeriv f (e.symm z) :=
    (hderiv_tsum.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h1_mem) htsum_eq).symm).unique hderiv_g
  refine (hval_eq ▸ (hu.of_norm_bounded fun β ↦ hφ'_bound β 1 h1_mem).hasSum).congr_fun fun β ↦ ?_
  simp only [φ', one_pow, mul_one, smul_eq_mul, c]; ring

private lemma holomorphicTaylorCoeff_radialDeriv_one
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n)) (α : Fin n → ℕ) :
    holomorphicTaylorCoeff (radialDeriv f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 α =
      ((∑ j, α j : ℕ) : ℂ) *
        holomorphicTaylorCoeff (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 α := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let U : Set (Fin n → ℂ) := {z : Fin n → ℂ | ∑ j : Fin n, ‖z j‖ ^ 2 < 1}
  let g : (Fin n → ℂ) → ℂ := f ∘ e.symm
  have hg : DifferentiableOn ℂ g U :=
    hf.comp e.symm.differentiable.differentiableOn (fun _ hz ↦ symm_mem_unitBall_iff.mpr hz)
  have hRf_diff : DifferentiableOn ℂ (radialDeriv f ∘ e.symm) U :=
    (differentiableOn_radialDeriv (isOpen_unitBall n) hf).comp
      e.symm.differentiable.differentiableOn (fun _ hz ↦ symm_mem_unitBall_iff.mpr hz)
  let ρ : ℝ := (4 * ((n : ℝ) + 1))⁻¹
  have hρ_pos : 0 < ρ := by positivity
  have hP_sub := closedPolydisc_subset_euclideanUnitBall n
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi fun _ : Fin n ↦ isCompact_sphere (0 : ℂ) (2 * ρ))
    |>.exists_bound_of_continuousOn
      (hg.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hP_sub))
  have hc_bound := norm_holomorphicTaylorCoeff_le (c := 0) (isOpen_euclideanUnitBall n) hg
    (R := fun _ ↦ 2 * ρ) (fun _ ↦ by positivity) hP_sub
    (fun ζ hζ ↦ (hM₀ ζ hζ).trans (le_max_left M₀ 0))
  let V : Set (Fin n → ℂ) := univ.pi fun _ : Fin n ↦ ball (0 : ℂ) (ρ / 2)
  have hV_sub : V ⊆ U :=
    (pi_mono fun _ _ ↦ ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))).trans hP_sub
  have huniq := existsUnique_hasSum_monomial_of_isCompleteReinhardt
    ⟨0, fun _ _ ↦ by simp [half_pos hρ_pos]⟩ (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball)
    (isCompleteReinhardt_iff.mpr fun _ _ hz hw j _ ↦
      mem_ball_zero_iff.mpr ((hw j).trans_lt (mem_ball_zero_iff.mp (hz j trivial))))
    (hRf_diff.mono hV_sub)
  exact congr_fun (huniq.unique
    (fun _ hz ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      (isOpen_euclideanUnitBall n) (isCompleteReinhardt_euclideanUnitBall n) hRf_diff (hV_sub hz))
    (fun _ hz ↦ hasSum_radialDeriv_on_polydisc hf (le_max_right M₀ 0) hc_bound hz)) α

/-- **Taylor-coefficient multiplier formula for iterated radial derivatives.** For `f` holomorphic
on `unitBall n`, applying `radialDeriv^[m]` multiplies the `α`-th origin Taylor coefficient by
`(∑ j, α j) ^ m`. -/
theorem holomorphicTaylorCoeff_iterate_radialDeriv
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (m : ℕ) (α : Fin n → ℕ) :
    holomorphicTaylorCoeff (radialDeriv^[m] f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 α =
      ((∑ j, α j : ℕ) : ℂ) ^ m *
        holomorphicTaylorCoeff (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 α := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      holomorphicTaylorCoeff_radialDeriv_one
        (differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hf m) α,
      ih, pow_succ', mul_assoc]

end MonomialsAndTaylor

/-! ### Non-Vacuity Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)`: the radial derivative of `z ↦ z 0 ^ 2 * z 1`
equals `3 * (z 0 ^ 2 * z 1)`. -/
theorem radialDeriv_fin2_monomial_witness (z : EuclideanSpace ℂ (Fin 2)) :
    radialDeriv (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0 ^ 2 * w 1) z =
      3 * (z 0 ^ 2 * z 1) := by
  have h := radialDeriv_monomial ![2, 1] z
  rw [show (fun w : EuclideanSpace ℂ (Fin 2) ↦ ∏ j : Fin 2, w j ^ (![2, 1] j)) =
      fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0 ^ 2 * w 1 from
    funext fun w ↦ by simp [Fin.prod_univ_two]] at h
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using h

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)`: `z ↦ 2 + z 0` is holomorphic and nowhere zero
on `unitBall 2`, so `unitBallLog (fun z ↦ 2 + z 0)` is holomorphic on `unitBall 2`, exponentiates
to `2 + z 0`, and evaluates to `Complex.log 2` at `0`. -/
theorem unitBallLog_two_add_coord0_witness :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 2 + z 0
    DifferentiableOn ℂ (unitBallLog f) (unitBall 2) ∧
      (∀ z ∈ unitBall 2, Complex.exp (unitBallLog f z) = 2 + z 0) ∧
      unitBallLog f 0 = Complex.log 2 := by
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ 2 + z 0
  have hf : DifferentiableOn ℂ f (unitBall 2) :=
    ((differentiable_const (2 : ℂ)).fun_add
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable).differentiableOn
  have hf_ne : ∀ z ∈ unitBall 2, f z ≠ 0 := by
    intro z hz h0
    have hlt1 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z (0 : Fin 2)).trans_lt (mem_unitBall_iff.mp hz)
    have hz0 : z 0 = -2 := by linear_combination h0
    rw [hz0, norm_neg, Complex.norm_ofNat] at hlt1; linarith
  exact ⟨differentiableOn_unitBallLog hf hf_ne, fun _ hz ↦ exp_unitBallLog hf hf_ne hz,
    by simpa [f] using unitBallLog_zero hf hf_ne⟩

end Witnesses

end Complex
