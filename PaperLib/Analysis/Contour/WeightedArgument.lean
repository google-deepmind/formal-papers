module

public import PaperLib.Analysis.Contour.HigherOrderPole
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Cycle.HungerbuhlerWasem

import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Contour.Argument.CyclePV
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Generalized Weighted Argument Principle and Analytic Bürmann–Lagrange Inversion

Banach-space-valued and principal-value forms of the generalized weighted argument principle across
null-homologous contour `1`-cycles, closed piecewise-`C¹` curves, circles, rectangles, and
Hungerbühler–Wasem on-contour immersions, together with the analytic Bürmann–Lagrange contour
integral, residue, and punctured iterated-derivative limit formulas for holomorphic local inverses.

Because `logDeriv f` has at worst simple poles of residue `meromorphicOrderAt f s`, multiplying by
a holomorphic weight `g` preserves at-most-simple poles and scales each residue by `g s`
(`residue_logDeriv_smul_eq_meromorphicOrderAt_smul`,
`residue_mul_logDeriv_eq_meromorphicOrderAt_mul`). Integrating over null-homologous cycles and
lifting from scalar functionals via Hahn–Banach (`SeparatingDual`) evaluates
`Cycle.integral (fun z ↦ logDeriv f z • g z) C` in any complex Banach space `E`, while
`hungerbuhlerWasem_residueTheorem_of_simple_poles` extends the scalar formula to Cauchy principal
values along piecewise-`C¹` immersions passing directly through zeros and poles of `f`. Applying
the weighted circle formula to `z ↦ f z - w` for an injective holomorphic map `f` on an open set
`U` expresses `g (Function.invFunOn f U w)` as a circle integral, and pulling the Cauchy kernel of
`deriv (g ∘ Function.invFunOn f U)` back along `f` yields the classical Bürmann–Lagrange formulas,
witnessed by the tree-exponential coefficients `n ^ (n - 1)` of `z ↦ z * Complex.exp (-z)` on the
open unit disk and the dipole moment separation on `C(0, 1)`.

## Main declarations

- `TauCeti.Contour.Cycle.weightedArgumentPrinciple_nullHomologous`,
  `TauCeti.Contour.Cycle.weightedArgumentPrinciple_mul_nullHomologous`,
  `TauCeti.Contour.Cycle.argumentPrinciple_nullHomologous`,
  `TauCeti.Contour.Cycle.weightedArgumentPrinciple_nullHomologous_of_analyticOnNhd`: Banach-valued,
  scalar, unweighted, and holomorphic zero-counting weighted argument principles on `1`-cycles.
- `TauCeti.Contour.Cycle.hasCauchyPV_mul_logDeriv_nullHomologous`,
  `TauCeti.Contour.hasCauchyPV_mul_logDeriv_nullHomologous`: Hungerbühler–Wasem principal-value
  weighted argument principles on cycles and curves passing through zeros and poles.
- `TauCeti.Contour.weightedArgumentPrinciple_nullHomologous`,
  `TauCeti.Contour.weightedArgumentPrinciple_mul_nullHomologous`,
  `TauCeti.Contour.weightedArgumentPrinciple_nullHomologous_of_analyticOnNhd`: single-curve
  specializations.
- `TauCeti.Contour.weightedArgumentPrinciple_circle`,
  `TauCeti.Contour.weightedArgumentPrinciple_mul_circle`,
  `TauCeti.Contour.weightedArgumentPrinciple_circle_of_analyticOnNhd`: circle specializations.
- `TauCeti.Contour.weightedArgumentPrinciple_rectBoundary`,
  `TauCeti.Contour.weightedArgumentPrinciple_mul_rectBoundary`: counterclockwise rectangle boundary
  specializations.
- `TauCeti.Contour.circleIntegral_deriv_div_sub_smul_eq_two_pi_I_smul_invFunOn`,
  `TauCeti.Contour.circleIntegral_deriv_div_sub_smul_eq_invFunOn`,
  `TauCeti.Contour.circleIntegral_id_mul_deriv_div_sub_eq_invFunOn`: contour integral formulas for
  `g (Function.invFunOn f U w)` and `Function.invFunOn f U w`.
- `TauCeti.Contour.iteratedDeriv_comp_invFunOn_eq_residue`,
  `TauCeti.Contour.tendsto_iteratedDeriv_burmannLagrange_nhdsNE`,
  `TauCeti.Contour.iteratedDeriv_invFunOn_eq_residue`,
  `TauCeti.Contour.tendsto_iteratedDeriv_invFunOn_nhdsNE`: analytic Bürmann–Lagrange residue and
  punctured iterated-derivative limit formulas for `g ∘ Function.invFunOn f U` and
  `Function.invFunOn f U`.
- `TauCeti.Contour.injOn_mul_exp_neg_ball`,
  `TauCeti.Contour.iteratedDeriv_invFunOn_mul_exp_neg_zero`,
  `TauCeti.Contour.taylorCoeff_invFunOn_mul_exp_neg_zero`,
  `TauCeti.Contour.circleIntegral_dipole_logDeriv_smul`,
  `TauCeti.Contour.circleIntegral_dipole_logDeriv_const_eq_zero`,
  `TauCeti.Contour.circleIntegral_dipole_logDeriv_id`,
  `TauCeti.Contour.circleIntegral_dipole_logDeriv_id_ne_zero`: tree-exponential Bürmann–Lagrange
  and dipole moment separation witnesses.
-/

public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped Interval Real

namespace TauCeti.Contour

/-! ### Generalized Weighted Argument Principle on Null-Homologous Cycles -/

namespace Cycle

section WeightedCycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Scalar weighted argument principle on a null-homologous `1`-cycle.** For `f : ℂ → ℂ`
analytic and nonvanishing on `U \ S` and meromorphic of integer order `ord s` at each `s ∈ S ∩ U`,
and a holomorphic scalar weight `g : ℂ → ℂ` on `U`, any cycle `C` in `U` that is null-homologous
in `U` and avoids `S` integrates `g * logDeriv f` to
`2 * π * I * ∑ s ∈ S, windingNumber s C * ord s * g s`. -/
theorem weightedArgumentPrinciple_mul_nullHomologous {f g : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}
    {ord : ℂ → ℤ} (hU : IsOpen U) (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) {C : Cycle} (hCU : IsIn C U)
    (hCoff : ∀ s ∈ S, s ∉ trace C) (hnull : IsNullHomologous C U) :
    integral (fun z ↦ g z * logDeriv f z) C
      = 2 * (Real.pi : ℂ) * Complex.I *
          ∑ s ∈ S, windingNumber s C * (ord s : ℂ) * g s := by
  have hdiff : DifferentiableOn ℂ (fun z ↦ g z * logDeriv f z) (U \ (↑S : Set ℂ)) :=
    fun z hz ↦ (hg z hz.1 |>.mono Set.sdiff_subset).mul
      (((hoff z hz.1 hz.2).1.logDeriv
        (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
  rw [classicalResidueTheorem_nullHomologous hU hdiff hCU hCoff hnull]
  simp only [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  by_cases hsU : s ∈ U
  · rw [residue_mul_logDeriv_eq_meromorphicOrderAt_mul (hmero s hs hsU) (hord s hs hsU)
      (hg.analyticAt (hU.mem_nhds hsU))]
    ring
  · rw [isNullHomologous_iff.mp hnull s hsU]
    ring

/-- **Banach-valued weighted argument principle on a null-homologous `1`-cycle.** Let `U` be open,
`S` finite, `f : ℂ → ℂ` analytic and nonvanishing on `U \ S` and meromorphic of integer order
`ord s` at each `s ∈ S ∩ U`, and `g : ℂ → E` holomorphic on `U` into a complex Banach space `E`.
For any `1`-cycle `C` in `U`, null-homologous in `U`, and avoiding `S`,
`Cycle.integral (fun z ↦ logDeriv f z • g z) C =
∑ s ∈ S, (2 * π * I * Cycle.windingNumber s C * ord s) • g s`. -/
theorem weightedArgumentPrinciple_nullHomologous {f : ℂ → ℂ} {g : ℂ → E} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) {C : Cycle} (hCU : IsIn C U)
    (hCoff : ∀ s ∈ S, s ∉ trace C) (hnull : IsNullHomologous C U) :
    integral (fun z ↦ logDeriv f z • g z) C
      = ∑ s ∈ S, (2 * (Real.pi : ℂ) * Complex.I * windingNumber s C * (ord s : ℂ)) • g s := by
  have hlog_cont : ContinuousOn (logDeriv f) (trace C) := by
    intro z hz
    have hzU : z ∈ U := isIn_iff.mp hCU hz
    have hzS : z ∉ S := fun hs ↦ hCoff z hs hz
    exact ((hoff z hzU hzS).1.logDeriv
      (hoff z hzU hzS).2).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z ↦ logDeriv f z • g z) (trace C) :=
    hlog_cont.smul (hg.continuousOn.mono (isIn_iff.mp hCU))
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_
  rw [← integral_comp_comm (fun _ ↦ intervalIntegrable_of_mem_support hcont), map_sum]
  have hfun : (fun z ↦ ℓ (logDeriv f z • g z)) = fun z ↦ (ℓ ∘ g) z * logDeriv f z := by
    ext z
    simp [map_smul, smul_eq_mul, mul_comm]
  rw [hfun, weightedArgumentPrinciple_mul_nullHomologous hU hoff hmero hord
    (ℓ.differentiable.comp_differentiableOn hg) hCU hCoff hnull, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [map_smul, smul_eq_mul]
  ring

/-- **Unweighted `1`-cycle argument principle.** Specializing
`weightedArgumentPrinciple_mul_nullHomologous` to `g = 1` gives
`Cycle.integral (logDeriv f) C = 2 * π * I * ∑ s ∈ S, Cycle.windingNumber s C * ord s`. -/
theorem argumentPrinciple_nullHomologous {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {ord : ℂ → ℤ}
    (hU : IsOpen U) (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    {C : Cycle} (hCU : IsIn C U) (hCoff : ∀ s ∈ S, s ∉ trace C) (hnull : IsNullHomologous C U) :
    integral (logDeriv f) C
      = 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber s C * (ord s : ℂ) := by
  simpa using weightedArgumentPrinciple_mul_nullHomologous (g := fun _ ↦ 1) hU hoff hmero hord
    (differentiableOn_const 1) hCU hCoff hnull

/-- **Holomorphic zero-counting weighted argument principle on a `1`-cycle.** If `f : ℂ → ℂ` is
analytic on an open set `U` with all zeros in `U` contained in `S`, `g : ℂ → E` is holomorphic on
`U`, and `C` is a null-homologous `1`-cycle in `U` on whose trace `f` never vanishes, then
`Cycle.integral (fun z ↦ logDeriv f z • g z) C =
∑ s ∈ S, (2 * π * I * Cycle.windingNumber s C * analyticOrderNatAt f s) • g s`. -/
theorem weightedArgumentPrinciple_nullHomologous_of_analyticOnNhd
    {f : ℂ → ℂ} {g : ℂ → E} {S : Finset ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hzeros : ∀ z ∈ U, f z = 0 → z ∈ S)
    (hg : DifferentiableOn ℂ g U) {C : Cycle} (hCU : IsIn C U)
    (hCoff : ∀ z ∈ trace C, f z ≠ 0) (hnull : IsNullHomologous C U) :
    integral (fun z ↦ logDeriv f z • g z) C
      = ∑ s ∈ S, (2 * (Real.pi : ℂ) * Complex.I * windingNumber s C *
          (analyticOrderNatAt f s : ℂ)) • g s := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (f · = 0) S) fun s hs hs' ↦ ?_]
  · refine weightedArgumentPrinciple_nullHomologous (S := S.filter (f · = 0))
      (ord := fun s ↦ (analyticOrderNatAt f s : ℤ)) hU
      (fun z hzU hzS ↦ ⟨hf z hzU, fun h ↦ hzS (Finset.mem_filter.mpr ⟨hzeros z hzU h, h⟩)⟩)
      (fun s _ hsU ↦ (hf s hsU).meromorphicAt) (fun s _ hsU ↦ ?_) hg hCU
      (fun s hs hz ↦ hCoff s hz (Finset.mem_filter.mp hs).2) hnull
    rw [(hf s hsU).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_zeros_subset hU hsU hzeros)]
    simp
  · have h0 : analyticOrderNatAt f s = 0 := by
      by_contra h
      exact hs' (Finset.mem_filter.mpr ⟨hs, apply_eq_zero_of_analyticOrderNatAt_ne_zero h⟩)
    simp [h0]

/-- **Principal-value weighted argument principle on a `1`-cycle passing through zeros and poles.**
If `C` is a null-homologous `1`-cycle in `U` whose supported curves are piecewise-`C¹` immersions
based off `S`, and `g : ℂ → ℂ` is holomorphic on `U`, then the Cauchy principal value of
`g * logDeriv f` over `C` exists and equals
`2 * π * I * ∑ s ∈ S, Cycle.windingNumber s C * ord s * g s`. -/
theorem hasCauchyPV_mul_logDeriv_nullHomologous {f g : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}
    {ord : ℂ → ℤ} {C : Cycle} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) (hCU : IsIn C U)
    (h_imm : ∀ γ ∈ FreeAddCommGroup.support C, IsPwC1ImmersionOn (⇑γ) γ.a γ.b)
    (hbase : ∀ γ ∈ FreeAddCommGroup.support C, γ γ.a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous C U) :
    HasCauchyPV C (fun z ↦ g z * logDeriv f z)
      (2 * (Real.pi : ℂ) * Complex.I *
        ∑ s ∈ S, windingNumber s C * (ord s : ℂ) * g s) := by
  have hdiff : DifferentiableOn ℂ (fun z ↦ g z * logDeriv f z) (U \ (↑S : Set ℂ)) :=
    fun z hz ↦ (hg z hz.1 |>.mono Set.sdiff_subset).mul
      (((hoff z hz.1 hz.2).1.logDeriv
        (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
  have hmeroG : ∀ s ∈ S, s ∈ U → MeromorphicAt (fun z ↦ g z * logDeriv f z) s :=
    fun s hs hsU ↦ (hg.analyticAt (hU.mem_nhds hsU)).meromorphicAt.mul
      ((hmero s hs hsU).deriv.div (hmero s hs hsU))
  have hsimple : ∀ s ∈ S, s ∈ U →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ g z * logDeriv f z) s := by
    intro s hs hsU
    have hg_an : AnalyticAt ℂ g s := hg.analyticAt (hU.mem_nhds hsU)
    have hL_mero : MeromorphicAt (logDeriv f) s := (hmero s hs hsU).deriv.div (hmero s hs hsU)
    have hL_ord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) s := by
      simpa using neg_one_le_meromorphicOrderAt_logDeriv (hmero s hs hsU)
    rw [show (fun z ↦ g z * logDeriv f z) = g * logDeriv f from rfl,
      meromorphicOrderAt_mul hg_an.meromorphicAt hL_mero]
    exact le_add_of_nonneg_of_le hg_an.meromorphicOrderAt_nonneg hL_ord
  have hsum : ∑ s ∈ S, windingNumber s C * residue (fun z ↦ g z * logDeriv f z) s
      = ∑ s ∈ S, windingNumber s C * (ord s : ℂ) * g s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    by_cases hsU : s ∈ U
    · rw [residue_mul_logDeriv_eq_meromorphicOrderAt_mul (hmero s hs hsU) (hord s hs hsU)
        (hg.analyticAt (hU.mem_nhds hsU))]
      ring
    · rw [isNullHomologous_iff.mp hnull s hsU]
      ring
  rw [← hsum]
  exact hungerbuhlerWasem_residueTheorem_of_simple_poles hU S hdiff
    (fun s hs hsC ↦ hmeroG s hs (isIn_iff.mp hCU hsC)) hCU h_imm hbase hnull
    (fun s hs hsC ↦ hsimple s hs (isIn_iff.mp hCU hsC))

end WeightedCycle

end Cycle

/-! ### Curve, Circle, Rectangle, and On-Contour Principal-Value Specializations -/

section WeightedCurveCircleRectangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Banach-valued weighted argument principle for a single null-homologous curve.** -/
theorem weightedArgumentPrinciple_nullHomologous {f : ℂ → ℂ} {g : ℂ → E} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ)) (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • (logDeriv f (γ t) • g (γ t))
      = ∑ s ∈ S, (2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b s * (ord s : ℂ)) • g s := by
  have hγ_ac := hγ.absolutelyContinuousOnInterval
  let C : Cycle := FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of γ hγ_ac hclosed)
  have hCU : Cycle.IsIn C U := (Cycle.isIn_of_raw_iff γ hγ_ac hclosed U).mpr hγU
  have hCoff : ∀ s ∈ S, s ∉ Cycle.trace C := by
    intro s hs hmem
    rw [Cycle.trace_of_raw] at hmem
    rcases hmem with ⟨t, ht, rfl⟩
    exact hγoff t ht hs
  have hCnull : Cycle.IsNullHomologous C U :=
    (Cycle.isNullHomologous_of_raw_iff γ hγ_ac hclosed U).mpr hnull
  have h := Cycle.weightedArgumentPrinciple_nullHomologous hU hoff hmero hord hg hCU hCoff hCnull
  rw [Cycle.integral_of_raw] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Cycle.windingNumber_of_raw]

/-- **Scalar weighted argument principle for a single null-homologous curve.** -/
theorem weightedArgumentPrinciple_mul_nullHomologous {f g : ℂ → ℂ} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ)) (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • (g (γ t) * logDeriv f (γ t))
      = 2 * (Real.pi : ℂ) * Complex.I *
          ∑ s ∈ S, windingNumber γ a b s * (ord s : ℂ) * g s := by
  have h := weightedArgumentPrinciple_nullHomologous (E := ℂ) hU hoff hmero hord hg hγ hγU hclosed
    hγoff hnull
  have hint : (∫ t in a..b, deriv γ t • (g (γ t) * logDeriv f (γ t))) =
      ∫ t in a..b, deriv γ t • (logDeriv f (γ t) • g (γ t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [smul_eq_mul, mul_comm (g (γ t))]
  rw [hint, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [smul_eq_mul]
  ring

/-- **Holomorphic zero-counting weighted argument principle for a single null-homologous curve.** -/
theorem weightedArgumentPrinciple_nullHomologous_of_analyticOnNhd
    {f : ℂ → ℂ} {g : ℂ → E} {S : Finset ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hzeros : ∀ z ∈ U, f z = 0 → z ∈ S)
    (hg : DifferentiableOn ℂ g U) {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, f (γ t) ≠ 0) (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • (logDeriv f (γ t) • g (γ t))
      = ∑ s ∈ S, (2 * (Real.pi : ℂ) * Complex.I * windingNumber γ a b s *
          (analyticOrderNatAt f s : ℂ)) • g s := by
  have hγ_ac := hγ.absolutelyContinuousOnInterval
  let C : Cycle := FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of γ hγ_ac hclosed)
  have hCU : Cycle.IsIn C U := (Cycle.isIn_of_raw_iff γ hγ_ac hclosed U).mpr hγU
  have hCoff : ∀ z ∈ Cycle.trace C, f z ≠ 0 := by
    intro z hz
    rw [Cycle.trace_of_raw] at hz
    rcases hz with ⟨t, ht, rfl⟩
    exact hγoff t ht
  have hCnull : Cycle.IsNullHomologous C U :=
    (Cycle.isNullHomologous_of_raw_iff γ hγ_ac hclosed U).mpr hnull
  have h := Cycle.weightedArgumentPrinciple_nullHomologous_of_analyticOnNhd
    hU hf hzeros hg hCU hCoff hCnull
  rw [Cycle.integral_of_raw] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Cycle.windingNumber_of_raw]

/-- **Banach-valued weighted argument principle on a circle.** If `0 < R`, `closedBall c R ⊆ U`,
and `(S : Set ℂ) ⊆ ball c R`, then
`∮ z in C(c, R), logDeriv f z • g z = ∑ s ∈ S, (2 * π * I * ord s) • g s`. -/
theorem weightedArgumentPrinciple_circle {f : ℂ → ℂ} {g : ℂ → E} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hcU : closedBall c R ⊆ U) (hS : (S : Set ℂ) ⊆ ball c R)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) :
    ∮ z in C(c, R), logDeriv f z • g z
      = ∑ s ∈ S, (2 * (Real.pi : ℂ) * Complex.I * (ord s : ℂ)) • g s := by
  have hCU : Cycle.IsIn (circleCycle c R) U := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hR]
    exact sphere_subset_closedBall.trans hcU
  have hCoff : ∀ s ∈ S, s ∉ Cycle.trace (circleCycle c R) := by
    intro s hs hmem
    rw [Cycle.trace_circleCycle, abs_of_pos hR, mem_sphere] at hmem
    exact (mem_ball.mp (hS hs)).ne hmem
  have hCnull : Cycle.IsNullHomologous (circleCycle c R) U := by
    rw [Cycle.isNullHomologous_iff]
    intro w hwU
    have hw_not_cb : w ∉ closedBall c R := fun hw ↦ hwU (hcU hw)
    rw [mem_closedBall, not_le] at hw_not_cb
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le hw_not_cb
  rw [← Cycle.integral_circleCycle,
    Cycle.weightedArgumentPrinciple_nullHomologous hU hoff hmero hord hg hCU hCoff hCnull]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (mem_ball.mp (hS hs)), mul_one]

/-- **Scalar weighted argument principle on a circle (`*` form).** -/
theorem weightedArgumentPrinciple_mul_circle {f g : ℂ → ℂ} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hcU : closedBall c R ⊆ U) (hS : (S : Set ℂ) ⊆ ball c R)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) :
    ∮ z in C(c, R), g z * logDeriv f z
      = 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, (ord s : ℂ) * g s := by
  have h := weightedArgumentPrinciple_circle (E := ℂ) hR hU hcU hS hoff hmero hord hg
  have hcongr : (∮ z in C(c, R), g z * logDeriv f z) = ∮ z in C(c, R), logDeriv f z • g z := by
    refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [hcongr, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [smul_eq_mul]
  ring

/-- **Holomorphic zero-counting weighted argument principle on a circle.** If `0 < R`,
`closedBall c R ⊆ U`, `f` is analytic on `U` with all zeros in `U` contained in `S` and
nonvanishing on `sphere c R`, and `g : ℂ → E` is holomorphic on `U`, then
`∮ z in C(c, R), logDeriv f z • g z =
∑ s ∈ S with s ∈ ball c R, (2 * π * I * analyticOrderNatAt f s) • g s`. -/
theorem weightedArgumentPrinciple_circle_of_analyticOnNhd
    {f : ℂ → ℂ} {g : ℂ → E} {S : Finset ℂ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    [DecidablePred (· ∈ ball c R)]
    (hR : 0 < R) (hU : IsOpen U) (hcU : closedBall c R ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (hzeros : ∀ z ∈ U, f z = 0 → z ∈ S)
    (hsphere : ∀ z ∈ sphere c R, f z ≠ 0) (hg : DifferentiableOn ℂ g U) :
    ∮ z in C(c, R), logDeriv f z • g z
      = ∑ s ∈ S with s ∈ ball c R,
          (2 * (Real.pi : ℂ) * Complex.I * (analyticOrderNatAt f s : ℂ)) • g s := by
  have hCU : Cycle.IsIn (circleCycle c R) U := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hR]
    exact sphere_subset_closedBall.trans hcU
  have hCoff : ∀ z ∈ Cycle.trace (circleCycle c R), f z ≠ 0 := by
    rw [Cycle.trace_circleCycle, abs_of_pos hR]
    exact hsphere
  have hCnull : Cycle.IsNullHomologous (circleCycle c R) U := by
    rw [Cycle.isNullHomologous_iff]
    intro w hwU
    have hw_not_cb : w ∉ closedBall c R := fun hw ↦ hwU (hcU hw)
    rw [mem_closedBall, not_le] at hw_not_cb
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le hw_not_cb
  rw [← Cycle.integral_circleCycle,
    Cycle.weightedArgumentPrinciple_nullHomologous_of_analyticOnNhd hU hf hzeros hg
      hCU hCoff hCnull,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hsB : s ∈ ball c R
  · rw [ite_eq_left hsB, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (mem_ball.mp hsB),
      mul_one]
  · rw [ite_eq_right hsB]
    rcases lt_trichotomy (dist s c) R with hlt | heq | hgt
    · exact absurd (mem_ball.mpr hlt) hsB
    · have hs_sph : s ∈ sphere c R := mem_sphere.mpr heq
      have h0 : analyticOrderNatAt f s = 0 := by
        rw [analyticOrderNatAt,
          (hf s (hcU (sphere_subset_closedBall hs_sph))).analyticOrderAt_eq_zero.mpr
            (hsphere s hs_sph),
          ENat.toNat_zero]
      simp [h0]
    · rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le hgt]
      simp

/-- **Banach-valued weighted argument principle along a counterclockwise rectangle boundary.** -/
theorem weightedArgumentPrinciple_rectBoundary {f : ℂ → ℂ} {g : ℂ → E} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} {z₁ z₂ : ℂ} [DecidablePred (· ∈ Rectangle z₁ z₂)]
    (hre : z₁.re ≤ z₂.re) (him : z₁.im ≤ z₂.im) (hU : IsOpen U)
    (hRU : Rectangle z₁ z₂ ⊆ U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U)
    (hS : ∀ s ∈ S, s ∉ frontier (Rectangle z₁ z₂)) :
    ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₁ z₂) t •
        (logDeriv f (rectBoundary z₁ z₂ t) • g (rectBoundary z₁ z₂ t)) =
      ∑ s ∈ S with s ∈ Rectangle z₁ z₂,
        (2 * (Real.pi : ℂ) * Complex.I * (ord s : ℂ)) • g s := by
  rw [weightedArgumentPrinciple_nullHomologous hU hoff hmero hord hg
    (isPiecewiseC1On_rectBoundary z₁ z₂)
    (fun t _ ↦ hRU (rectBoundary_mem_rectangle t)) (by simp)
    (fun _ _ hs ↦ hS _ hs (rectBoundary_mem_frontier _))
    (isNullHomologous_rectBoundary hRU), Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  by_cases hsR : s ∈ Rectangle z₁ z₂
  · rw [ite_eq_left hsR, windingNumber_rectBoundary_eq_one
      (mem_Ioo_reProdIm_of_mem_rectangle hre him hsR (hS s hs)), mul_one]
  · rw [ite_eq_right hsR, windingNumber_rectBoundary_eq_zero hsR, mul_zero, zero_mul, zero_smul]

/-- **Scalar weighted argument principle along a counterclockwise rectangle boundary (`*` form).**
-/
theorem weightedArgumentPrinciple_mul_rectBoundary {f g : ℂ → ℂ} {S : Finset ℂ}
    {U : Set ℂ} {ord : ℂ → ℤ} {z₁ z₂ : ℂ} [DecidablePred (· ∈ Rectangle z₁ z₂)]
    (hre : z₁.re ≤ z₂.re) (him : z₁.im ≤ z₂.im) (hU : IsOpen U)
    (hRU : Rectangle z₁ z₂ ⊆ U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U)
    (hS : ∀ s ∈ S, s ∉ frontier (Rectangle z₁ z₂)) :
    ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₁ z₂) t •
        (g (rectBoundary z₁ z₂ t) * logDeriv f (rectBoundary z₁ z₂ t)) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ s ∈ S with s ∈ Rectangle z₁ z₂, (ord s : ℂ) * g s := by
  have h := weightedArgumentPrinciple_rectBoundary (E := ℂ) hre him hU hRU hoff hmero hord hg hS
  have hcongr :
      (∫ t in (0 : ℝ)..4, deriv (rectBoundary z₁ z₂) t •
          (g (rectBoundary z₁ z₂ t) * logDeriv f (rectBoundary z₁ z₂ t))) =
        ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₁ z₂) t •
          (logDeriv f (rectBoundary z₁ z₂ t) • g (rectBoundary z₁ z₂ t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp [smul_eq_mul, mul_comm (g (rectBoundary z₁ z₂ t))]
  rw [hcongr, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [smul_eq_mul]
  ring

/-- **Principal-value weighted argument principle for a curve passing through zeros and poles.**
Let `γ` be a closed piecewise-`C¹` immersion on `[a, b]` in an open set `U`, null-homologous in
`U`, with basepoint `γ a ∉ S` (allowing `γ` to pass through points of `S` at interior parameters),
and let `g : ℂ → ℂ` be holomorphic on `U`. Then the Cauchy principal value of `g * logDeriv f`
along `γ` exists and equals `2 * π * I * ∑ s ∈ S, windingNumber γ a b s * ord s * g s`. -/
theorem hasCauchyPV_mul_logDeriv_nullHomologous {f g : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}
    {ord : ℂ → ℤ} (hU : IsOpen U)
    (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    (hg : DifferentiableOn ℂ g U) {γ : ℝ → ℂ} {a b : ℝ} (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hnull : IsNullHomologous γ a b U) :
    HasCauchyPV γ a b (fun z ↦ g z * logDeriv f z)
      (2 * (Real.pi : ℂ) * Complex.I *
        ∑ s ∈ S, windingNumber γ a b s * (ord s : ℂ) * g s) := by
  classical
  set T : Finset ℂ := S.filter (· ∈ U) with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hmemT : ∀ {z : ℂ}, z ∈ T ↔ z ∈ S ∧ z ∈ U := by
    intro z; rw [hT, Finset.mem_filter]
  have hUT : U \ (↑T : Set ℂ) = U \ (↑S : Set ℂ) := by
    ext z
    exact ⟨fun hz ↦ ⟨hz.1, fun hzS ↦ hz.2 (hmemT.mpr ⟨hzS, hz.1⟩)⟩,
      fun hz ↦ ⟨hz.1, fun hzT ↦ hz.2 (hTS hzT)⟩⟩
  have hdiff : DifferentiableOn ℂ (fun z ↦ g z * logDeriv f z) (U \ (↑T : Set ℂ)) := by
    rw [hUT]
    exact fun z hz ↦ (hg z hz.1 |>.mono Set.sdiff_subset).mul
      (((hoff z hz.1 hz.2).1.logDeriv
        (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt)
  have hmeroT : ∀ s ∈ T, MeromorphicAt f s := fun s hs ↦ hmero s (hTS hs) (hmemT.mp hs).2
  have hmeroG : ∀ s ∈ T, MeromorphicAt (fun z ↦ g z * logDeriv f z) s := fun s hs ↦
    (hg.analyticAt (hU.mem_nhds (hmemT.mp hs).2)).meromorphicAt.mul
      ((hmeroT s hs).deriv.div (hmeroT s hs))
  have hsimple : ∀ s ∈ T,
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ g z * logDeriv f z) s := by
    intro s hs
    have hg_an : AnalyticAt ℂ g s := hg.analyticAt (hU.mem_nhds (hmemT.mp hs).2)
    have hL_mero : MeromorphicAt (logDeriv f) s := (hmeroT s hs).deriv.div (hmeroT s hs)
    have hL_ord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) s := by
      simpa using neg_one_le_meromorphicOrderAt_logDeriv (hmeroT s hs)
    rw [show (fun z ↦ g z * logDeriv f z) = g * logDeriv f from rfl,
      meromorphicOrderAt_mul hg_an.meromorphicAt hL_mero]
    exact le_add_of_nonneg_of_le hg_an.meromorphicOrderAt_nonneg hL_ord
  have hterm : ∀ s ∈ T, windingNumber γ a b s * residue (fun z ↦ g z * logDeriv f z) s =
      windingNumber γ a b s * (ord s : ℂ) * g s := by
    intro s hs
    rw [residue_mul_logDeriv_eq_meromorphicOrderAt_mul (hmeroT s hs)
      (hord s (hTS hs) (hmemT.mp hs).2) (hg.analyticAt (hU.mem_nhds (hmemT.mp hs).2))]
    ring
  have hsum : ∑ s ∈ T, windingNumber γ a b s * residue (fun z ↦ g z * logDeriv f z) s
      = ∑ s ∈ S, windingNumber γ a b s * (ord s : ℂ) * g s := by
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_subset hTS fun s hsS hsT ↦ ?_
    have hsU : s ∉ U := fun hsU ↦ hsT (hmemT.mpr ⟨hsS, hsU⟩)
    rw [isNullHomologous_iff.mp hnull s hsU]
    ring
  rw [← hsum]
  exact hungerbuhlerWasem_residueTheorem_of_simple_poles hU T γ a b hγ_imm hclosed
    (fun h ↦ hγa (hTS h)) hγU hdiff (fun s hs _ ↦ hmeroG s hs) hnull (fun s hs _ ↦ hsimple s hs)

end WeightedCurveCircleRectangle

/-! ### Analytic Bürmann–Lagrange Contour Integral and Local Inverse Formulas -/

section BurmannLagrange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Unnormalized Bürmann–Lagrange circle integral formula for `g (Function.invFunOn f U w)`.**
If `f : ℂ → ℂ` is holomorphic and injective on an open set `U`, `g : ℂ → E` into a complex Banach
space `E` is holomorphic on `U`, `0 < r`, and `closedBall z₀ r ⊆ U`, then for every
`w ∈ f '' ball z₀ r`,
`∮ z in C(z₀, r), (deriv f z / (f z - w)) • g z = (2 * π * I) • g (Function.invFunOn f U w)`. -/
theorem circleIntegral_deriv_div_sub_smul_eq_two_pi_I_smul_invFunOn
    {f : ℂ → ℂ} {g : ℂ → E} {U : Set ℂ} {z₀ w : ℂ} {r : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hg : DifferentiableOn ℂ g U) (hr : 0 < r) (hball : closedBall z₀ r ⊆ U)
    (hw : w ∈ f '' ball z₀ r) :
    (∮ z in C(z₀, r), (deriv f z / (f z - w)) • g z) =
      (2 * (Real.pi : ℂ) * Complex.I) • g (Function.invFunOn f U w) := by
  rcases hw with ⟨ζ, hζ_ball, rfl⟩
  have hζU : ζ ∈ U := hball (ball_subset_closedBall hζ_ball)
  have hinv : Function.invFunOn f U (f ζ) = ζ := hinj.leftInvOn_invFunOn hζU
  rw [hinv]
  set h : ℂ → ℂ := fun z ↦ f z - f ζ
  have hh_an : ∀ z ∈ U, AnalyticAt ℂ h z :=
    fun z hz ↦ (hf.analyticAt (hU.mem_nhds hz)).sub analyticAt_const
  have hoff : ∀ z ∈ U, z ∉ ({ζ} : Finset ℂ) → AnalyticAt ℂ h z ∧ h z ≠ 0 := by
    intro z hz hzS
    have hzne : z ≠ ζ := by simpa using hzS
    exact ⟨hh_an z hz, sub_ne_zero.mpr fun heq ↦ hzne (hinj hz hζU heq)⟩
  have hmero : ∀ s ∈ ({ζ} : Finset ℂ), s ∈ U → MeromorphicAt h s :=
    fun s _ hsU ↦ (hh_an s hsU).meromorphicAt
  have hord : ∀ s ∈ ({ζ} : Finset ℂ), s ∈ U → meromorphicOrderAt h s = (1 : WithTop ℤ) := by
    intro s hs _
    rw [Finset.mem_singleton.mp hs]
    have hfζ_an : AnalyticAt ℂ f ζ := hf.analyticAt (hU.mem_nhds hζU)
    have hf'ζ : deriv f ζ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf hU hinj hζU
    rw [(hh_an ζ hζU).meromorphicOrderAt_eq,
      hfζ_an.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hf'ζ]
    simp
  have hS_ball : (({ζ} : Finset ℂ) : Set ℂ) ⊆ ball z₀ r := by
    simpa using hζ_ball
  have hwap := weightedArgumentPrinciple_circle (ord := fun _ ↦ 1) hr hU hball hS_ball
    hoff hmero hord hg
  have hcongr : (∮ z in C(z₀, r), (deriv f z / (f z - f ζ)) • g z) =
      ∮ z in C(z₀, r), logDeriv h z • g z := by
    refine circleIntegral.integral_congr hr.le fun z _ ↦ ?_
    simp [h, logDeriv_apply, deriv_sub_const]
  rw [hcongr, hwap, Finset.sum_singleton]
  simp

/-- **Normalized Bürmann–Lagrange circle integral formula for `g (Function.invFunOn f U w)`.**
Under the hypotheses of `circleIntegral_deriv_div_sub_smul_eq_two_pi_I_smul_invFunOn`,
`(2 * π * I)⁻¹ • ∮ z in C(z₀, r), (deriv f z / (f z - w)) • g z = g (Function.invFunOn f U w)`. -/
theorem circleIntegral_deriv_div_sub_smul_eq_invFunOn
    {f : ℂ → ℂ} {g : ℂ → E} {U : Set ℂ} {z₀ w : ℂ} {r : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hg : DifferentiableOn ℂ g U) (hr : 0 < r) (hball : closedBall z₀ r ⊆ U)
    (hw : w ∈ f '' ball z₀ r) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ z in C(z₀, r), (deriv f z / (f z - w)) • g z) =
      g (Function.invFunOn f U w) := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [circleIntegral_deriv_div_sub_smul_eq_two_pi_I_smul_invFunOn hU hf hinj hg hr hball hw,
    inv_smul_smul₀ h2pi]

/-- **Contour integral formula for the holomorphic inverse `Function.invFunOn f U w`.**
Specializing `circleIntegral_deriv_div_sub_smul_eq_invFunOn` to `g = id` gives
`(2 * π * I)⁻¹ * ∮ z in C(z₀, r), z * deriv f z / (f z - w) = Function.invFunOn f U w`. -/
theorem circleIntegral_id_mul_deriv_div_sub_eq_invFunOn
    {f : ℂ → ℂ} {U : Set ℂ} {z₀ w : ℂ} {r : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hr : 0 < r) (hball : closedBall z₀ r ⊆ U) (hw : w ∈ f '' ball z₀ r) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(z₀, r), z * deriv f z / (f z - w)) =
      Function.invFunOn f U w := by
  have h := circleIntegral_deriv_div_sub_smul_eq_invFunOn (E := ℂ) (g := id)
    hU hf hinj differentiableOn_id hr hball hw
  have hcongr : (∮ z in C(z₀, r), z * deriv f z / (f z - w)) =
      ∮ z in C(z₀, r), (deriv f z / (f z - w)) • (id z) := by
    refine circleIntegral.integral_congr hr.le fun z _ ↦ ?_
    simp only [id_eq, smul_eq_mul]
    ring
  rw [hcongr]
  simpa only [smul_eq_mul, id_eq] using h

/-- **Analytic Bürmann–Lagrange residue formula for `(g ∘ Function.invFunOn f U)^{(n)}(f z₀)`.**
Let `f : ℂ → ℂ` be holomorphic and injective on an open set `U`, `z₀ ∈ U`, `g : ℂ → ℂ` analytic
at `z₀`, and `1 ≤ n`. Then
`iteratedDeriv n (g ∘ Function.invFunOn f U) (f z₀) =
((n - 1).factorial : ℂ) * residue (fun z ↦ deriv g z / (f z - f z₀) ^ n) z₀`. -/
theorem iteratedDeriv_comp_invFunOn_eq_residue {f g : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hz₀ : z₀ ∈ U) (hg : AnalyticAt ℂ g z₀) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (g ∘ Function.invFunOn f U) (f z₀) =
      ((n - 1).factorial : ℂ) * residue (fun z ↦ deriv g z / (f z - f z₀) ^ n) z₀ := by
  set ψ := Function.invFunOn f U
  have hΩ : IsOpen (f '' U) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hinj
  have hψ_an : AnalyticAt ℂ ψ (f z₀) :=
    (hf.invFunOn hU hinj).analyticAt (hΩ.mem_nhds (mem_image_of_mem f hz₀))
  have hψ0 : ψ (f z₀) = z₀ := hinj.leftInvOn_invFunOn hz₀
  have hgψ_an : AnalyticAt ℂ (g ∘ ψ) (f z₀) := hg.comp_of_eq hψ_an hψ0
  have hf_an : AnalyticAt ℂ f z₀ := hf.analyticAt (hU.mem_nhds hz₀)
  have hf'_ne : deriv f z₀ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf hU hinj hz₀
  set K : ℂ → ℂ := fun w ↦ deriv (g ∘ ψ) w / (w - f z₀) ^ ((n - 1) + 1)
  have hhn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hK_res : residue K (f z₀) =
      iteratedDeriv n (g ∘ ψ) (f z₀) / ((n - 1).factorial : ℂ) := by
    rw [residue_div_sub_pow_of_analyticAt hgψ_an.deriv (n - 1), ← iteratedDeriv_succ', hhn]
  have hcov : residue (fun z ↦ K (f z) * deriv f z) z₀ = residue K (f z₀) :=
    residue_comp_mul_deriv hf_an hf'_ne
  have hleft : (g ∘ ψ) ∘ f =ᶠ[𝓝 z₀] g := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    simp [ψ, Function.comp_apply, hinj.leftInvOn_invFunOn hz]
  have hgψ_ev : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ (g ∘ ψ) (f z) :=
    hf_an.continuousAt.tendsto.eventually hgψ_an.eventually_analyticAt
  have hpull : (fun z ↦ K (f z) * deriv f z) =ᶠ[𝓝[≠] z₀]
      fun z ↦ deriv g z / (f z - f z₀) ^ n := by
    have hnhds : ∀ᶠ z in 𝓝 z₀, K (f z) * deriv f z = deriv g z / (f z - f z₀) ^ n := by
      filter_upwards [hU.mem_nhds hz₀, hleft.deriv, hgψ_ev] with z hz hdz hgψz
      have hfz_diff : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
      have hchain : deriv ((g ∘ ψ) ∘ f) z = deriv (g ∘ ψ) (f z) * deriv f z :=
        deriv_comp z hgψz.differentiableAt hfz_diff
      rw [hdz] at hchain
      simp only [K, hhn, div_mul_eq_mul_div, ← hchain]
    exact hnhds.filter_mono nhdsWithin_le_nhds
  have hfact : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← residue_congr_nhdsNE hpull, hcov, hK_res, mul_div_cancel₀ _ hfact]

/-- **Analytic Bürmann–Lagrange punctured iterated-derivative limit formula.**
Under the hypotheses of `iteratedDeriv_comp_invFunOn_eq_residue`, the `(n - 1)`-st complex
derivative of `z ↦ deriv g z * ((z - z₀) / (f z - f z₀)) ^ n` converges along `𝓝[≠] z₀` to
`iteratedDeriv n (g ∘ Function.invFunOn f U) (f z₀)`. -/
theorem tendsto_iteratedDeriv_burmannLagrange_nhdsNE {f g : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hz₀ : z₀ ∈ U) (hg : AnalyticAt ℂ g z₀) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun z ↦ deriv g z * ((z - z₀) / (f z - f z₀)) ^ n))
      (𝓝[≠] z₀) (𝓝 (iteratedDeriv n (g ∘ Function.invFunOn f U) (f z₀))) := by
  have hf_an : AnalyticAt ℂ f z₀ := hf.analyticAt (hU.mem_nhds hz₀)
  have hf'_ne : deriv f z₀ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf hU hinj hz₀
  have hsub_an : AnalyticAt ℂ (fun z ↦ f z - f z₀) z₀ := hf_an.sub analyticAt_const
  have hsub_ord : meromorphicOrderAt (fun z ↦ f z - f z₀) z₀ = 1 := by
    rw [hsub_an.meromorphicOrderAt_eq,
      hf_an.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hf'_ne]
    simp
  have hpow_an : AnalyticAt ℂ (fun z ↦ (f z - f z₀) ^ n) z₀ := hsub_an.pow n
  have hpow_ord : meromorphicOrderAt (fun z ↦ (f z - f z₀) ^ n) z₀ = (n : WithTop ℤ) := by
    rw [show (fun z ↦ (f z - f z₀) ^ n) = (fun z ↦ f z - f z₀) ^ n from rfl,
      meromorphicOrderAt_pow hsub_an.meromorphicAt, hsub_ord]
    simp
  have hquot_mero : MeromorphicAt (fun z ↦ deriv g z / (f z - f z₀) ^ n) z₀ :=
    hg.deriv.meromorphicAt.div hpow_an.meromorphicAt
  have hquot_ord : (-(n : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ deriv g z / (f z - f z₀) ^ n) z₀ := by
    rw [fun_meromorphicOrderAt_div hg.deriv.meromorphicAt hpow_an.meromorphicAt, hpow_ord]
    rcases eq_or_ne (meromorphicOrderAt (deriv g) z₀) ⊤ with htop | htop
    · rw [htop]
      exact le_top
    · have hnn := hg.deriv.meromorphicOrderAt_nonneg
      lift meromorphicOrderAt (deriv g) z₀ to ℤ using htop with k
      have hk0 : 0 ≤ k := by exact_mod_cast hnn
      have hle : (-(n : ℤ) : ℤ) ≤ k - (n : ℤ) := by omega
      exact_mod_cast hle
  have hlim := tendsto_iteratedDeriv_pow_sub_mul_nhdsNE hn hquot_mero hquot_ord
  rw [← iteratedDeriv_comp_invFunOn_eq_residue hU hf hinj hz₀ hg hn] at hlim
  have hfun : (fun z ↦ (z - z₀) ^ n * (deriv g z / (f z - f z₀) ^ n)) =
      fun z ↦ deriv g z * ((z - z₀) / (f z - f z₀)) ^ n := by
    ext z
    rw [div_pow]
    ring
  rwa [hfun] at hlim

/-- **Lagrange inversion residue formula for `(Function.invFunOn f U)^{(n)}(f z₀)`.**
Specializing `iteratedDeriv_comp_invFunOn_eq_residue` to `g = id` gives
`iteratedDeriv n (Function.invFunOn f U) (f z₀) =
((n - 1).factorial : ℂ) * residue (fun z ↦ 1 / (f z - f z₀) ^ n) z₀`. -/
theorem iteratedDeriv_invFunOn_eq_residue {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hz₀ : z₀ ∈ U) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (Function.invFunOn f U) (f z₀) =
      ((n - 1).factorial : ℂ) * residue (fun z ↦ 1 / (f z - f z₀) ^ n) z₀ := by
  simpa [Function.id_comp, deriv_id''] using
    iteratedDeriv_comp_invFunOn_eq_residue hU hf hinj hz₀ analyticAt_id hn

/-- **Lagrange inversion punctured iterated-derivative limit formula.**
Specializing `tendsto_iteratedDeriv_burmannLagrange_nhdsNE` to `g = id` gives convergence of
`iteratedDeriv (n - 1) (fun z ↦ ((z - z₀) / (f z - f z₀)) ^ n)` along `𝓝[≠] z₀` to
`iteratedDeriv n (Function.invFunOn f U) (f z₀)`. -/
theorem tendsto_iteratedDeriv_invFunOn_nhdsNE {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hz₀ : z₀ ∈ U) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun z ↦ ((z - z₀) / (f z - f z₀)) ^ n))
      (𝓝[≠] z₀) (𝓝 (iteratedDeriv n (Function.invFunOn f U) (f z₀))) := by
  simpa [Function.id_comp, deriv_id'', one_mul] using
    tendsto_iteratedDeriv_burmannLagrange_nhdsNE hU hf hinj hz₀ analyticAt_id hn

end BurmannLagrange

/-! ### Tree-Exponential Bürmann–Lagrange and Dipole Moment Separation Witnesses -/

section Witnesses

private lemma norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  set φ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * w)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (w * Complex.exp ((t : ℂ) * w)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
    simpa [φ, mul_comm] using h1.cexp
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw
    exact mul_le_of_le_one_right (norm_nonneg w) (Real.exp_le_one_iff.mpr hre)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [φ] using hmvt

/-- **Injectivity of the tree-exponential map `z ↦ z * Complex.exp (-z)` on the open unit disk
`ball 0 1`.** -/
theorem injOn_mul_exp_neg_ball :
    InjOn (fun z : ℂ ↦ z * Complex.exp (-z)) (ball 0 1) := by
  have step : ∀ {z₁ z₂ : ℂ}, z₁ ∈ ball (0 : ℂ) 1 → z₂ ∈ ball (0 : ℂ) 1 →
      z₁.re ≤ z₂.re → z₁ * Complex.exp (-z₁) = z₂ * Complex.exp (-z₂) → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂ hre heq
    by_contra hne
    set w : ℂ := z₁ - z₂
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_re : w.re ≤ 0 := by simp [w, hre]
    have hrel : z₂ * (Complex.exp w - 1) = w := by
      have h1 : z₁ * Complex.exp (-z₁) * Complex.exp z₁ =
          z₂ * Complex.exp (-z₂) * Complex.exp z₁ := congrArg (· * Complex.exp z₁) heq
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
        mul_assoc, ← Complex.exp_add, show -z₂ + z₁ = w by ring] at h1
      calc
        z₂ * (Complex.exp w - 1) = z₂ * Complex.exp w - z₂ := by ring
        _ = z₁ - z₂ := by rw [← h1]
        _ = w := rfl
    have hz₂_lt : ‖z₂‖ < 1 := by simpa using hz₂
    have hle : ‖w‖ ≤ ‖z₂‖ * ‖w‖ := by
      calc
        ‖w‖ = ‖z₂ * (Complex.exp w - 1)‖ := by rw [hrel]
        _ = ‖z₂‖ * ‖Complex.exp w - 1‖ := norm_mul _ _
        _ ≤ ‖z₂‖ * ‖w‖ := mul_le_mul_of_nonneg_left
            (norm_exp_sub_one_le_of_re_nonpos hw_re) (norm_nonneg z₂)
    have hlt : ‖z₂‖ * ‖w‖ < 1 * ‖w‖ := mul_lt_mul_of_pos_right hz₂_lt hw_pos
    linarith
  intro z₁ hz₁ z₂ hz₂ heq
  rcases le_total z₁.re z₂.re with hre | hre
  · exact step hz₁ hz₂ hre heq
  · exact (step hz₂ hz₁ hre heq.symm).symm

/-- **Tree-exponential Bürmann–Lagrange derivative witness.** For `f(z) = z * Complex.exp (-z)`
on the open unit disk `ball 0 1`, its holomorphic inverse `Function.invFunOn f (ball 0 1)`
satisfies `(f⁻¹)^{(n)}(0) = n ^ (n - 1)` for every `1 ≤ n`. -/
theorem iteratedDeriv_invFunOn_mul_exp_neg_zero {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (Function.invFunOn (fun z : ℂ ↦ z * Complex.exp (-z)) (ball 0 1)) 0 =
      (n : ℂ) ^ (n - 1) := by
  set f : ℂ → ℂ := fun z ↦ z * Complex.exp (-z)
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := by fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hlim1 := tendsto_iteratedDeriv_invFunOn_nhdsNE isOpen_ball hf_diff injOn_mul_exp_neg_ball
    (mem_ball_self zero_lt_one) hn
  rw [hf0] at hlim1
  -- On `ℂ \ {0}`, `((z - 0) / (f z - f 0)) ^ n = Complex.exp (n * z)`.
  have heq_open : Set.EqOn (fun z : ℂ ↦ ((z - 0) / (f z - 0)) ^ n)
      (fun z : ℂ ↦ Complex.exp ((n : ℂ) * z)) ({0}ᶜ) := by
    intro z hz
    have hzne : z ≠ 0 := mem_compl_singleton_iff.mp hz
    have hquot : (z - 0) / (f z - 0) = Complex.exp z := by
      simp only [f, sub_zero, Complex.exp_neg]
      rw [div_eq_iff (mul_ne_zero hzne (inv_ne_zero (Complex.exp_ne_zero z)))]
      field_simp [Complex.exp_ne_zero z]
    change ((z - 0) / (f z - 0)) ^ n = Complex.exp ((n : ℂ) * z)
    rw [hquot, ← exp_natCast_mul]
  have hderiv_eq : iteratedDeriv (n - 1) (fun w : ℂ ↦ ((w - 0) / (f w - 0)) ^ n) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z : ℂ ↦ (n : ℂ) ^ (n - 1) * Complex.exp ((n : ℂ) * z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [heq_open.iteratedDeriv_of_isOpen isOpen_compl_singleton (n - 1) hz,
      iteratedDeriv_cexp_const_mul]
  have hlim2 : Tendsto (fun z : ℂ ↦ (n : ℂ) ^ (n - 1) * Complex.exp ((n : ℂ) * z))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((n : ℂ) ^ (n - 1))) := by
    have hcont : Continuous (fun z : ℂ ↦ (n : ℂ) ^ (n - 1) * Complex.exp ((n : ℂ) * z)) := by
      fun_prop
    exact (by simpa using hcont.tendsto (0 : ℂ) :
      Tendsto (fun z : ℂ ↦ (n : ℂ) ^ (n - 1) * Complex.exp ((n : ℂ) * z))
        (𝓝 (0 : ℂ)) (𝓝 ((n : ℂ) ^ (n - 1)))).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim1 (hlim2.congr' hderiv_eq.symm)

/-- **Tree-exponential Taylor coefficient witness.** For `1 ≤ n`, the `n`-th Taylor coefficient of
the local inverse of `z ↦ z * Complex.exp (-z)` at `0` equals `(n : ℂ) ^ (n - 1) / n.factorial`. -/
theorem taylorCoeff_invFunOn_mul_exp_neg_zero {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (Function.invFunOn (fun z : ℂ ↦ z * Complex.exp (-z)) (ball 0 1)) 0 /
        (n.factorial : ℂ) =
      (n : ℂ) ^ (n - 1) / (n.factorial : ℂ) := by
  rw [iteratedDeriv_invFunOn_mul_exp_neg_zero hn]

/-- **Dipole weighted argument witness on the unit circle.** For distinct points
`a, b ∈ ball (0 : ℂ) 1`, the rational dipole `R(z) = (z - a) / (z - b)`, and any entire Banach
weight `g : ℂ → E`,
`(2 * π * I)⁻¹ • ∮ z in C(0, 1), logDeriv R z • g z = g a - g b`. -/
theorem circleIntegral_dipole_logDeriv_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : a ≠ b)
    {g : ℂ → E} (hg : Differentiable ℂ g) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ z in C(0, 1), logDeriv (fun w ↦ (w - a) / (w - b)) z • g z) =
      g a - g b := by
  classical
  set R : ℂ → ℂ := fun w ↦ (w - a) / (w - b)
  set S : Finset ℂ := {a, b}
  let ord : ℂ → ℤ := fun s ↦ if s = a then 1 else -1
  have hS : (S : Set ℂ) ⊆ ball (0 : ℂ) 1 := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact ha
    · rw [Finset.mem_singleton.mp hs']
      exact hb
  have hoff : ∀ z ∈ (univ : Set ℂ), z ∉ S → AnalyticAt ℂ R z ∧ R z ≠ 0 := by
    intro z _ hzS
    have hza : z ≠ a := fun h ↦ hzS (by simp [S, h])
    have hzb : z ≠ b := fun h ↦ hzS (by simp [S, h])
    refine ⟨(analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr hzb), div_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb)⟩
  have hmero : ∀ s ∈ S, s ∈ (univ : Set ℂ) → MeromorphicAt R s := fun s _ _ ↦
    (analyticAt_id.sub analyticAt_const).meromorphicAt.div
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hord : ∀ s ∈ S, s ∈ (univ : Set ℂ) → meromorphicOrderAt R s = (ord s : WithTop ℤ) := by
    intro s hs _
    rw [show R = (fun w ↦ w - a) / (fun w ↦ w - b) from rfl,
      meromorphicOrderAt_div (analyticAt_id.sub analyticAt_const).meromorphicAt
        (analyticAt_id.sub analyticAt_const).meromorphicAt]
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · have han_b : AnalyticAt ℂ (fun w ↦ w - b) s := analyticAt_id.sub analyticAt_const
      have h0 : analyticOrderAt (fun w ↦ w - b) s = 0 :=
        han_b.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hab)
      rw [meromorphicOrderAt_id_sub_const, han_b.meromorphicOrderAt_eq, h0]
      simp [ord]
    · rw [Finset.mem_singleton.mp hs']
      have han_a : AnalyticAt ℂ (fun w ↦ w - a) b := analyticAt_id.sub analyticAt_const
      have h0 : analyticOrderAt (fun w ↦ w - a) b = 0 :=
        han_a.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hab.symm)
      rw [han_a.meromorphicOrderAt_eq, h0, meromorphicOrderAt_id_sub_const]
      simp [ord, hab.symm]
  have hwap := weightedArgumentPrinciple_circle zero_lt_one isOpen_univ (subset_univ _)
    hS hoff hmero hord hg.differentiableOn
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [hwap, Finset.sum_pair hab, smul_add]
  simp only [ord, ite_true, ite_eq_right hab.symm, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
    neg_smul, smul_neg, inv_smul_smul₀ h2pi, sub_eq_add_neg]

/-- **Unweighted zero-plus-pole cancellation for the dipole `R(z) = (z - a) / (z - b)`.** For any
constant vector `v : E`, the weighted circle integral of `logDeriv R` vanishes (`v - v = 0`). -/
theorem circleIntegral_dipole_logDeriv_const_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : a ≠ b) (v : E) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ z in C(0, 1), logDeriv (fun w ↦ (w - a) / (w - b)) z • v) = 0 := by
  simpa using circleIntegral_dipole_logDeriv_smul ha hb hab (differentiable_const v)

/-- **Linear moment dipole evaluation.** Weighting `logDeriv ((z - a) / (z - b))` by `g(z) = z`
around the unit circle recovers the nonzero separation `a - b`. -/
theorem circleIntegral_dipole_logDeriv_id
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : a ≠ b) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, 1), z * logDeriv (fun w ↦ (w - a) / (w - b)) z) =
      a - b := by
  have h := circleIntegral_dipole_logDeriv_smul (E := ℂ) (g := fun z ↦ z)
    ha hb hab differentiable_fun_id
  have hcongr : (∮ z in C(0, 1), z * logDeriv (fun w ↦ (w - a) / (w - b)) z) =
      ∮ z in C(0, 1), logDeriv (fun w ↦ (w - a) / (w - b)) z • z := by
    refine circleIntegral.integral_congr zero_le_one fun z _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [hcongr]
  simpa only [smul_eq_mul] using h

/-- Non-vanishing of the linear moment dipole integral for distinct `a, b ∈ ball 0 1`, separating
weighted moment extraction from unweighted zero-pole cancellation. -/
theorem circleIntegral_dipole_logDeriv_id_ne_zero
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : a ≠ b) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, 1), z * logDeriv (fun w ↦ (w - a) / (w - b)) z) ≠ 0 := by
  rw [circleIntegral_dipole_logDeriv_id ha hb hab]
  exact sub_ne_zero.mpr hab

end Witnesses

end TauCeti.Contour
