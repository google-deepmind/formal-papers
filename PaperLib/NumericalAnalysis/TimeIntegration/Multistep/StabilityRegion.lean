module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Linear Multistep Stability Regions, Adams–Moulton Schemes, and Leap-Frog

Complex absolute stability regions $\mathcal{S}(\mathcal{M})$ and boundary-locus membership for
linear multistep methods, concrete higher-order step-indexed implicit Adams–Moulton methods
(`adamsMoulton2`–`adamsMoulton4`, $k = 2, 3, 4$, orders $3, 4, 5$) and explicit $2$-step
Leap-Frog ($\mathrm{LF}$), generating-polynomial evaluation identities for
$\mathrm{AB}2$–$\mathrm{AB}4$, the $1$-step order-$2$ trapezoidal rule (`am2`),
`adamsMoulton2`–`adamsMoulton4`, and $\mathrm{LF}$, exact consistency orders, error constants,
zero-stability, and stability-region characterizations.

## Main declarations

- `LinearMultistep.adamsMoulton2`, `LinearMultistep.adamsMoulton3`,
  `LinearMultistep.adamsMoulton4`, `LinearMultistep.leapFrog`: step-indexed implicit
  Adams–Moulton schemes ($k = 2, 3, 4$, orders $3, 4, 5$) and explicit Leap-Frog ($\mathrm{LF}$).
- `LinearMultistep.aeval_rhoPoly_ab2`, `LinearMultistep.aeval_rhoPoly_ab3`,
  `LinearMultistep.aeval_rhoPoly_ab4`, `LinearMultistep.aeval_rhoPoly_am2`,
  `LinearMultistep.aeval_rhoPoly_adamsMoulton2`, `LinearMultistep.aeval_rhoPoly_adamsMoulton3`,
  `LinearMultistep.aeval_rhoPoly_adamsMoulton4`, `LinearMultistep.aeval_rhoPoly_leapFrog`,
  `LinearMultistep.aeval_sigmaPoly_ab2`, `LinearMultistep.aeval_sigmaPoly_ab3`,
  `LinearMultistep.aeval_sigmaPoly_ab4`, `LinearMultistep.aeval_sigmaPoly_am2`,
  `LinearMultistep.aeval_sigmaPoly_adamsMoulton2`,
  `LinearMultistep.aeval_sigmaPoly_adamsMoulton3`,
  `LinearMultistep.aeval_sigmaPoly_adamsMoulton4`, `LinearMultistep.aeval_sigmaPoly_leapFrog`,
  `LinearMultistep.sigmaPoly_eval_one_ab2`, `LinearMultistep.sigmaPoly_eval_one_ab3`,
  `LinearMultistep.sigmaPoly_eval_one_ab4`, `LinearMultistep.sigmaPoly_eval_one_am2`,
  `LinearMultistep.sigmaPoly_eval_one_adamsMoulton2`,
  `LinearMultistep.sigmaPoly_eval_one_adamsMoulton3`,
  `LinearMultistep.sigmaPoly_eval_one_adamsMoulton4`,
  `LinearMultistep.sigmaPoly_eval_one_leapFrog`: complex generating-polynomial formulas.
- `LinearMultistep.isConsistentOfOrder_adamsMoulton2`,
  `LinearMultistep.errorConstant_four_adamsMoulton2`,
  `LinearMultistep.isConsistentOfOrder_adamsMoulton3`,
  `LinearMultistep.errorConstant_five_adamsMoulton3`,
  `LinearMultistep.isConsistentOfOrder_adamsMoulton4`,
  `LinearMultistep.errorConstant_six_adamsMoulton4`,
  `LinearMultistep.isConsistentOfOrder_leapFrog`, `LinearMultistep.errorConstant_three_leapFrog`,
  `LinearMultistep.isZeroStable_adamsMoulton2`, `LinearMultistep.isZeroStable_adamsMoulton3`,
  `LinearMultistep.isZeroStable_adamsMoulton4`, `LinearMultistep.isZeroStable_leapFrog`:
  consistency orders, leading error constants, and zero-stability.
- `LinearMultistep.absStabilityRegion`, `LinearMultistep.absStabilityRegion_def`,
  `LinearMultistep.mem_absStabilityRegion_iff`,
  `LinearMultistep.isMultistepAStable_iff_leftHalfPlane_subset_absStabilityRegion`,
  `LinearMultistep.mem_absStabilityRegion_am2_iff`, `LinearMultistep.absStabilityRegion_leapFrog`,
  `LinearMultistep.not_isMultistepAStable_leapFrog`,
  `LinearMultistep.not_mem_absStabilityRegion_of_eval_eq_zero_norm_ge_one`,
  `LinearMultistep.mem_frontier_absStabilityRegion_of_mem_closure`: absolute stability regions,
  characterizations of the $1$-step trapezoidal rule (`am2`) and $\mathrm{LF}$, and boundary
  locus.

## References

* Bing-Ze Lu, Richard Tsai, *Artifacts of numerical integration in learning dynamical systems*,
  arXiv:2507.14491 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace LinearMultistep

section ConcreteSchemes

/-- Implicit $2$-step Adams–Moulton method of order $3$ ($\beta = (-\frac{1}{12}, \frac{8}{12},
\frac{5}{12})$). -/
@[expose] noncomputable def adamsMoulton2 : LinearMultistep 2 :=
  adamsMethod 2 ![-1 / 12, 8 / 12, 5 / 12]

/-- Definitional unfolding of `adamsMoulton2`. -/
lemma adamsMoulton2_def : adamsMoulton2 = adamsMethod 2 ![-1 / 12, 8 / 12, 5 / 12] := rfl

/-- Implicit $3$-step Adams–Moulton method of order $4$ ($\beta = (\frac{1}{24}, -\frac{5}{24},
\frac{19}{24}, \frac{9}{24})$). -/
@[expose] noncomputable def adamsMoulton3 : LinearMultistep 3 :=
  adamsMethod 3 ![1 / 24, -5 / 24, 19 / 24, 9 / 24]

/-- Definitional unfolding of `adamsMoulton3`. -/
lemma adamsMoulton3_def : adamsMoulton3 = adamsMethod 3 ![1 / 24, -5 / 24, 19 / 24, 9 / 24] := rfl

/-- Implicit $4$-step Adams–Moulton method of order $5$ ($\beta = (-\frac{19}{720},
\frac{106}{720}, -\frac{264}{720}, \frac{646}{720}, \frac{251}{720})$). -/
@[expose] noncomputable def adamsMoulton4 : LinearMultistep 4 :=
  adamsMethod 4 ![-19 / 720, 106 / 720, -264 / 720, 646 / 720, 251 / 720]

/-- Definitional unfolding of `adamsMoulton4`. -/
lemma adamsMoulton4_def :
    adamsMoulton4 = adamsMethod 4 ![-19 / 720, 106 / 720, -264 / 720, 646 / 720, 251 / 720] :=
  rfl

/-- Explicit $2$-step Leap-Frog (midpoint) method ($\mathrm{LF}$) of order $2$. -/
@[expose] def leapFrog : LinearMultistep 2 := ⟨![-1, 0, 1], ![0, 2, 0]⟩

/-- Definitional unfolding of `leapFrog`. -/
lemma leapFrog_def : leapFrog = ⟨![-1, 0, 1], ![0, 2, 0]⟩ := rfl

/-- `adamsMoulton2` is normalized ($\alpha_2 = 1$). -/
lemma isNormalized_adamsMoulton2 : adamsMoulton2.IsNormalized := by
  rw [adamsMoulton2_def]; exact isNormalized_adamsMethod 2 _

/-- `adamsMoulton3` is normalized ($\alpha_3 = 1$). -/
lemma isNormalized_adamsMoulton3 : adamsMoulton3.IsNormalized := by
  rw [adamsMoulton3_def]; exact isNormalized_adamsMethod 3 _

/-- `adamsMoulton4` is normalized ($\alpha_4 = 1$). -/
lemma isNormalized_adamsMoulton4 : adamsMoulton4.IsNormalized := by
  rw [adamsMoulton4_def]; exact isNormalized_adamsMethod 4 _

/-- $\mathrm{LF}$ is normalized ($\alpha_2 = 1$). -/
lemma isNormalized_leapFrog : leapFrog.IsNormalized := by
  rw [isNormalized_iff, leapFrog_def]; rfl

/-- `adamsMoulton2` is implicit ($\beta_2 = 5/12 \ne 0$). -/
lemma not_isExplicit_adamsMoulton2 : ¬ adamsMoulton2.IsExplicit := by
  rw [isExplicit_iff, adamsMoulton2_def, adamsMethod_beta]
  simp

/-- `adamsMoulton3` is implicit ($\beta_3 = 9/24 \ne 0$). -/
lemma not_isExplicit_adamsMoulton3 : ¬ adamsMoulton3.IsExplicit := by
  rw [isExplicit_iff, adamsMoulton3_def, adamsMethod_beta]
  simp

/-- `adamsMoulton4` is implicit ($\beta_4 = 251/720 \ne 0$). -/
lemma not_isExplicit_adamsMoulton4 : ¬ adamsMoulton4.IsExplicit := by
  rw [isExplicit_iff, adamsMoulton4_def, adamsMethod_beta]
  simp

/-- $\mathrm{LF}$ is explicit ($\beta_2 = 0$). -/
lemma isExplicit_leapFrog : leapFrog.IsExplicit := by
  rw [isExplicit_iff, leapFrog_def]; rfl

private lemma aeval_rhoPoly_sum {k : ℕ} (M : LinearMultistep k) (ζ : ℂ) :
    aeval ζ M.rhoPoly = ∑ j : Fin (k + 1), (M.alpha j : ℂ) * ζ ^ (j : ℕ) := by
  simp [rhoPoly_def, Complex.real_smul, Algebra.algebraMap_eq_smul_one]

private lemma aeval_sigmaPoly_sum {k : ℕ} (M : LinearMultistep k) (ζ : ℂ) :
    aeval ζ M.sigmaPoly = ∑ j : Fin (k + 1), (M.beta j : ℂ) * ζ ^ (j : ℕ) := by
  simp [sigmaPoly_def, Complex.real_smul, Algebra.algebraMap_eq_smul_one]

private lemma sigmaPoly_eval_one_of_aeval {k : ℕ} (M : LinearMultistep k) {c : ℝ}
    (h : aeval (1 : ℂ) M.sigmaPoly = (c : ℂ)) : M.sigmaPoly.eval 1 = c :=
  Complex.ofReal_injective <| by simpa [aeval_def, eval_map] using h

@[simp, grind =] lemma aeval_rhoPoly_ab2 (ζ : ℂ) :
    aeval ζ ab2.rhoPoly = ζ * (ζ - 1) := by
  rw [ab2_def, rhoPoly_adamsBashforth (by decide)]; simp; ring

@[simp, grind =] lemma aeval_rhoPoly_ab3 (ζ : ℂ) :
    aeval ζ ab3.rhoPoly = ζ ^ 2 * (ζ - 1) := by
  rw [ab3_def, rhoPoly_adamsBashforth (by decide)]; simp; ring

@[simp, grind =] lemma aeval_rhoPoly_ab4 (ζ : ℂ) :
    aeval ζ ab4.rhoPoly = ζ ^ 3 * (ζ - 1) := by
  rw [ab4_def, rhoPoly_adamsBashforth (by decide)]; simp; ring

@[simp, grind =] lemma aeval_rhoPoly_am2 (ζ : ℂ) :
    aeval ζ am2.rhoPoly = ζ - 1 := by
  rw [am2_def, rhoPoly_adamsMethod (by decide)]; simp

@[simp, grind =] lemma aeval_rhoPoly_adamsMoulton2 (ζ : ℂ) :
    aeval ζ adamsMoulton2.rhoPoly = ζ * (ζ - 1) := by
  rw [adamsMoulton2_def, rhoPoly_adamsMethod (by decide)]; simp; ring

@[simp, grind =] lemma aeval_rhoPoly_adamsMoulton3 (ζ : ℂ) :
    aeval ζ adamsMoulton3.rhoPoly = ζ ^ 2 * (ζ - 1) := by
  rw [adamsMoulton3_def, rhoPoly_adamsMethod (by decide)]; simp; ring

@[simp, grind =] lemma aeval_rhoPoly_adamsMoulton4 (ζ : ℂ) :
    aeval ζ adamsMoulton4.rhoPoly = ζ ^ 3 * (ζ - 1) := by
  rw [adamsMoulton4_def, rhoPoly_adamsMethod (by decide)]; simp; ring

@[simp, grind =] lemma aeval_rhoPoly_leapFrog (ζ : ℂ) :
    aeval ζ leapFrog.rhoPoly = (ζ - 1) * (ζ + 1) := by
  rw [leapFrog_def, aeval_rhoPoly_sum]; simp [Fin.sum_univ_three]; ring

@[simp, grind =] lemma aeval_sigmaPoly_ab2 (ζ : ℂ) :
    aeval ζ ab2.sigmaPoly = (3 / 2 : ℂ) * ζ - 1 / 2 := by
  rw [ab2_def, aeval_sigmaPoly_sum, Fin.sum_univ_castSucc, Fin.sum_univ_two]
  simp [adamsBashforth_beta, adamsBashforthBeta_def]
  ring

@[simp, grind =] lemma aeval_sigmaPoly_ab3 (ζ : ℂ) :
    aeval ζ ab3.sigmaPoly = (23 / 12 : ℂ) * ζ ^ 2 - (4 / 3 : ℂ) * ζ + 5 / 12 := by
  rw [ab3_def, aeval_sigmaPoly_sum, Fin.sum_univ_castSucc, Fin.sum_univ_three]
  simp [adamsBashforth_beta, adamsBashforthBeta_def]
  ring

@[simp, grind =] lemma aeval_sigmaPoly_ab4 (ζ : ℂ) :
    aeval ζ ab4.sigmaPoly =
      (55 / 24 : ℂ) * ζ ^ 3 - (59 / 24 : ℂ) * ζ ^ 2 + (37 / 24 : ℂ) * ζ - 3 / 8 := by
  rw [ab4_def, aeval_sigmaPoly_sum, Fin.sum_univ_castSucc, Fin.sum_univ_four]
  simp [adamsBashforth_beta, adamsBashforthBeta_def]
  ring

@[simp, grind =] lemma aeval_sigmaPoly_am2 (ζ : ℂ) :
    aeval ζ am2.sigmaPoly = (1 / 2 : ℂ) * ζ + 1 / 2 := by
  rw [am2_def, aeval_sigmaPoly_sum]
  simp [Fin.sum_univ_two]
  ring

@[simp, grind =] lemma aeval_sigmaPoly_adamsMoulton2 (ζ : ℂ) :
    aeval ζ adamsMoulton2.sigmaPoly = (5 / 12 : ℂ) * ζ ^ 2 + (2 / 3 : ℂ) * ζ - 1 / 12 := by
  rw [adamsMoulton2_def, aeval_sigmaPoly_sum]
  simp [Fin.sum_univ_three]
  ring

@[simp, grind =] lemma aeval_sigmaPoly_adamsMoulton3 (ζ : ℂ) :
    aeval ζ adamsMoulton3.sigmaPoly =
      (3 / 8 : ℂ) * ζ ^ 3 + (19 / 24 : ℂ) * ζ ^ 2 - (5 / 24 : ℂ) * ζ + 1 / 24 := by
  rw [adamsMoulton3_def, aeval_sigmaPoly_sum]
  simp [Fin.sum_univ_four]
  ring

@[simp, grind =] lemma aeval_sigmaPoly_adamsMoulton4 (ζ : ℂ) :
    aeval ζ adamsMoulton4.sigmaPoly =
      (251 / 720 : ℂ) * ζ ^ 4 + (323 / 360 : ℂ) * ζ ^ 3 - (11 / 30 : ℂ) * ζ ^ 2 +
        (53 / 360 : ℂ) * ζ - 19 / 720 := by
  rw [adamsMoulton4_def, aeval_sigmaPoly_sum]
  simp [Fin.sum_univ_five]
  ring

@[simp, grind =] lemma aeval_sigmaPoly_leapFrog (ζ : ℂ) :
    aeval ζ leapFrog.sigmaPoly = 2 * ζ := by
  rw [leapFrog_def, aeval_sigmaPoly_sum]; simp [Fin.sum_univ_three]

@[simp, grind =] lemma sigmaPoly_eval_one_ab2 : ab2.sigmaPoly.eval 1 = 1 :=
  sigmaPoly_eval_one_of_aeval _ (by simp; norm_num)

@[simp, grind =] lemma sigmaPoly_eval_one_ab3 : ab3.sigmaPoly.eval 1 = 1 :=
  sigmaPoly_eval_one_of_aeval _ (by simp; norm_num)

@[simp, grind =] lemma sigmaPoly_eval_one_ab4 : ab4.sigmaPoly.eval 1 = 1 :=
  sigmaPoly_eval_one_of_aeval _ (by simp; norm_num)

@[simp, grind =] lemma sigmaPoly_eval_one_am2 : am2.sigmaPoly.eval 1 = 1 :=
  sigmaPoly_eval_one_of_aeval _ (by simp; norm_num)

@[simp, grind =] lemma sigmaPoly_eval_one_adamsMoulton2 : adamsMoulton2.sigmaPoly.eval 1 = 1 :=
  sigmaPoly_eval_one_of_aeval _ (by simp; norm_num)

@[simp, grind =] lemma sigmaPoly_eval_one_adamsMoulton3 : adamsMoulton3.sigmaPoly.eval 1 = 1 :=
  sigmaPoly_eval_one_of_aeval _ (by simp; norm_num)

@[simp, grind =] lemma sigmaPoly_eval_one_adamsMoulton4 : adamsMoulton4.sigmaPoly.eval 1 = 1 :=
  sigmaPoly_eval_one_of_aeval _ (by simp; norm_num)

@[simp, grind =] lemma sigmaPoly_eval_one_leapFrog : leapFrog.sigmaPoly.eval 1 = 2 :=
  sigmaPoly_eval_one_of_aeval _ (by simp)

/-- $2$-step Adams–Moulton (`adamsMoulton2`) is consistent of order $3$. -/
theorem isConsistentOfOrder_adamsMoulton2 : adamsMoulton2.IsConsistentOfOrder 3 :=
  fun q hq ↦ by
    interval_cases q <;>
      simp [adamsMoulton2_def, adamsAlpha_def, Fin.sum_univ_three, Nat.factorial] <;>
      norm_num

/-- `adamsMoulton2` has fourth error constant $C_4 = -\frac{1}{24}$. -/
theorem errorConstant_four_adamsMoulton2 : adamsMoulton2.errorConstant 4 = -1 / 24 := by
  simp [adamsMoulton2_def, adamsAlpha_def, Fin.sum_univ_three, Nat.factorial]; norm_num

/-- $3$-step Adams–Moulton (`adamsMoulton3`) is consistent of order $4$. -/
theorem isConsistentOfOrder_adamsMoulton3 : adamsMoulton3.IsConsistentOfOrder 4 :=
  fun q hq ↦ by
    interval_cases q <;>
      simp [adamsMoulton3_def, adamsAlpha_def, Fin.sum_univ_four, Nat.factorial] <;>
      norm_num

/-- `adamsMoulton3` has fifth error constant $C_5 = -\frac{19}{720}$. -/
theorem errorConstant_five_adamsMoulton3 : adamsMoulton3.errorConstant 5 = -19 / 720 := by
  simp [adamsMoulton3_def, adamsAlpha_def, Fin.sum_univ_four, Nat.factorial]; norm_num

/-- $4$-step Adams–Moulton (`adamsMoulton4`) is consistent of order $5$. -/
theorem isConsistentOfOrder_adamsMoulton4 : adamsMoulton4.IsConsistentOfOrder 5 :=
  fun q hq ↦ by
    interval_cases q <;>
      simp [adamsMoulton4_def, adamsAlpha_def, Fin.sum_univ_five, Nat.factorial] <;>
      norm_num

/-- `adamsMoulton4` has sixth error constant $C_6 = -\frac{3}{160}$. -/
theorem errorConstant_six_adamsMoulton4 : adamsMoulton4.errorConstant 6 = -3 / 160 := by
  simp [adamsMoulton4_def, adamsAlpha_def, Fin.sum_univ_five, Nat.factorial]; norm_num

/-- $\mathrm{LF}$ is consistent of order $2$. -/
theorem isConsistentOfOrder_leapFrog : leapFrog.IsConsistentOfOrder 2 :=
  fun q hq ↦ by
    (interval_cases q <;> simp [leapFrog_def, Fin.sum_univ_three, Nat.factorial]); norm_num

/-- $\mathrm{LF}$ has third error constant $C_3(\mathrm{LF}) = \frac{1}{3}$. -/
theorem errorConstant_three_leapFrog : leapFrog.errorConstant 3 = 1 / 3 := by
  simp [leapFrog_def, Fin.sum_univ_three, Nat.factorial]; norm_num

/-- `adamsMoulton2` is zero-stable. -/
theorem isZeroStable_adamsMoulton2 : adamsMoulton2.IsZeroStable := by
  rw [adamsMoulton2_def]; exact isZeroStable_adamsMethod (by decide) _

/-- `adamsMoulton3` is zero-stable. -/
theorem isZeroStable_adamsMoulton3 : adamsMoulton3.IsZeroStable := by
  rw [adamsMoulton3_def]; exact isZeroStable_adamsMethod (by decide) _

/-- `adamsMoulton4` is zero-stable. -/
theorem isZeroStable_adamsMoulton4 : adamsMoulton4.IsZeroStable := by
  rw [adamsMoulton4_def]; exact isZeroStable_adamsMethod (by decide) _

/-- $\mathrm{LF}$ is zero-stable ($\rho(\zeta) = (\zeta - 1)(\zeta + 1)$). -/
theorem isZeroStable_leapFrog : leapFrog.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_leapFrog,
    satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  rw [aeval_rhoPoly_leapFrog] at hζ
  have hderiv : aeval ζ leapFrog.rhoPoly.derivative = 2 * ζ := by
    conv_lhs => simp [rhoPoly_def, leapFrog_def, Fin.sum_univ_three]
    ring
  rcases mul_eq_zero.mp hζ with h1 | hneg1
  · rcases sub_eq_zero.mp h1 with rfl
    exact ⟨by simp, fun _ h0 ↦ by rw [hderiv] at h0; norm_num at h0⟩
  · rcases add_eq_zero_iff_eq_neg.mp hneg1 with rfl
    exact ⟨by simp, fun _ h0 ↦ by rw [hderiv] at h0; norm_num at h0⟩

end ConcreteSchemes

section AbsoluteStabilityRegions

variable {k : ℕ}

/-- Absolute stability region $\mathcal{S}(\mathcal{M}) \subseteq \mathbb{C}$ of a $k$-step
linear multistep method: those $q \in \mathbb{C}$ with $\alpha_k - q \beta_k \ne 0$ for which all
roots of $\pi_{\mathcal{M}}(\zeta; q) = \rho(\zeta) - q \sigma(\zeta)$ lie in $\{|\zeta| < 1\}$. -/
def absStabilityRegion (M : LinearMultistep k) : Set ℂ :=
  {q : ℂ | ((M.alpha (Fin.last k) : ℂ) - q * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
    ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1}

/-- Definitional unfolding of `absStabilityRegion`. -/
lemma absStabilityRegion_def (M : LinearMultistep k) :
    M.absStabilityRegion =
      {q : ℂ | ((M.alpha (Fin.last k) : ℂ) - q * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
        ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1} := by
  with_unfolding_all rfl

/-- Membership characterization for `absStabilityRegion`. -/
lemma mem_absStabilityRegion_iff {M : LinearMultistep k} {q : ℂ} :
    q ∈ M.absStabilityRegion ↔
      ((M.alpha (Fin.last k) : ℂ) - q * (M.beta (Fin.last k) : ℂ)) ≠ 0 ∧
        ∀ ζ : ℂ, (M.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < 1 := by
  with_unfolding_all exact Iff.rfl

/-- Multistep $A$-stability holds if and only if the open left half-plane
$\{\mathrm{Re}\, q < 0\}$ is contained in `M.absStabilityRegion`. -/
theorem isMultistepAStable_iff_leftHalfPlane_subset_absStabilityRegion (M : LinearMultistep k) :
    M.IsMultistepAStable ↔ ∀ q : ℂ, q.re < 0 → q ∈ M.absStabilityRegion := by
  rw [isMultistepAStable_iff]; rfl

/-- The absolute stability region of the Implicit Trapezoidal rule (`am2`) is precisely the open
left half-plane $\{\mathrm{Re}\, q < 0\}$. -/
theorem mem_absStabilityRegion_am2_iff {q : ℂ} :
    q ∈ am2.absStabilityRegion ↔ q.re < 0 := by
  rw [mem_absStabilityRegion_iff]
  have hcoef :
      (am2.alpha (Fin.last 1) : ℂ) - q * (am2.beta (Fin.last 1) : ℂ) = 1 - q / 2 := by
    rw [am2_def, adamsMethod_alpha, adamsAlpha_last, adamsMethod_beta]
    simp; ring
  have hsq : ‖1 - q / 2‖ ^ 2 - ‖1 + q / 2‖ ^ 2 = -2 * q.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    ring
  rw [hcoef]
  constructor
  · rintro ⟨hne, hroot⟩
    let ζ : ℂ := (1 + q / 2) / (1 - q / 2)
    have hζ_root : (am2.stabilityPoly q).eval ζ = 0 := by
      rw [eval_stabilityPoly, aeval_rhoPoly_am2, aeval_sigmaPoly_am2]
      have hne2 : 2 - q ≠ 0 := fun h0 ↦ hne (by linear_combination h0 / 2)
      dsimp [ζ]; field_simp [hne, hne2]; ring
    have hζ_lt : ‖ζ‖ < 1 := hroot ζ hζ_root
    have hnum_lt : ‖1 + q / 2‖ < ‖1 - q / 2‖ := by
      simpa [ζ, norm_div, div_lt_one (norm_pos_iff.mpr hne)] using hζ_lt
    have hsq_lt : ‖1 + q / 2‖ ^ 2 < ‖1 - q / 2‖ ^ 2 := by
      nlinarith [norm_nonneg (1 + q / 2), norm_nonneg (1 - q / 2)]
    linarith
  · intro hq
    have hne : 1 - q / 2 ≠ 0 := fun h0 ↦ by
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.zero_re] at hre
      linarith
    refine ⟨hne, fun ζ hζ ↦ ?_⟩
    rw [eval_stabilityPoly, aeval_rhoPoly_am2, aeval_sigmaPoly_am2] at hζ
    have hmul : (1 - q / 2) * ζ = 1 + q / 2 := by linear_combination hζ
    have hnorm_sq : ‖1 - q / 2‖ ^ 2 * ‖ζ‖ ^ 2 = ‖1 + q / 2‖ ^ 2 := by
      have hn := congr_arg (fun w : ℂ ↦ ‖w‖ ^ 2) hmul
      simpa [norm_mul, mul_pow] using hn
    have hpos : 0 < ‖1 - q / 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hsq_lt : ‖ζ‖ ^ 2 < 1 := by nlinarith
    nlinarith [norm_nonneg ζ]

/-- The Leap-Frog method has empty absolute stability region:
$\mathcal{S}(\mathrm{LF}) = \emptyset$. -/
theorem absStabilityRegion_leapFrog : leapFrog.absStabilityRegion = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false, mem_absStabilityRegion_iff, not_and, not_forall,
    not_lt]
  intro _
  have hdeg : 0 < (leapFrog.stabilityPoly q).degree := by
    by_contra! hle
    have hC : leapFrog.stabilityPoly q = C ((leapFrog.stabilityPoly q).coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero hle
    have h01 : (leapFrog.stabilityPoly q).eval 1 = (leapFrog.stabilityPoly q).eval 0 := by
      conv_lhs => rw [hC]
      conv_rhs => rw [hC]
      simp
    have hm1 : (leapFrog.stabilityPoly q).eval (-1) = (leapFrog.stabilityPoly q).eval 0 := by
      conv_lhs => rw [hC]
      conv_rhs => rw [hC]
      simp
    simp only [eval_stabilityPoly, aeval_rhoPoly_leapFrog, aeval_sigmaPoly_leapFrog] at h01 hm1
    have hbad : (0 : ℂ) = -2 := by linear_combination h01 + hm1
    norm_num at hbad
  obtain ⟨ζ, hζ⟩ := Complex.exists_root hdeg
  have hζ_eval : ζ ^ 2 - 2 * q * ζ - 1 = 0 := by
    have h0 : (leapFrog.stabilityPoly q).eval ζ = 0 := by simpa [Polynomial.IsRoot] using hζ
    rw [eval_stabilityPoly, aeval_rhoPoly_leapFrog, aeval_sigmaPoly_leapFrog] at h0
    linear_combination h0
  by_cases h1 : 1 ≤ ‖ζ‖
  · refine ⟨ζ, ?_, h1⟩
    rw [eval_stabilityPoly, aeval_rhoPoly_leapFrog, aeval_sigmaPoly_leapFrog]
    linear_combination hζ_eval
  · have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ_eval
    refine ⟨-ζ⁻¹, ?_, ?_⟩
    · rw [eval_stabilityPoly, aeval_rhoPoly_leapFrog, aeval_sigmaPoly_leapFrog]
      have hdiv : (-ζ⁻¹ - 1) * (-ζ⁻¹ + 1) - q * (2 * -ζ⁻¹) =
          -(ζ ^ 2)⁻¹ * (ζ ^ 2 - 2 * q * ζ - 1) := by
        field_simp [hζ0]; ring
      rw [hdiv, hζ_eval, mul_zero]
    · rw [norm_neg, norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hζ0)).mpr (not_le.mp h1).le

/-- $\mathrm{LF}$ fails multistep $A$-stability. -/
theorem not_isMultistepAStable_leapFrog : ¬ leapFrog.IsMultistepAStable := by
  rw [isMultistepAStable_iff_leftHalfPlane_subset_absStabilityRegion]
  intro h
  have hmem := h (-1) (by simp)
  rw [absStabilityRegion_leapFrog] at hmem
  exact hmem

/-- If $\pi_{\mathcal{M}}(\zeta; q) = 0$ for some $\zeta$ with $|\zeta| \ge 1$, then $q$ lies
outside the absolute stability region $\mathcal{S}(\mathcal{M})$. -/
theorem not_mem_absStabilityRegion_of_eval_eq_zero_norm_ge_one (M : LinearMultistep k)
    {q ζ : ℂ} (hζ : (M.stabilityPoly q).eval ζ = 0) (hnorm : 1 ≤ ‖ζ‖) :
    q ∉ M.absStabilityRegion := fun hmem ↦
  not_lt_of_ge hnorm ((mem_absStabilityRegion_iff.mp hmem).2 ζ hζ)

/-- Boundary locus criterion: if $q \in \overline{\mathcal{S}(\mathcal{M})}$ and
$\pi_{\mathcal{M}}(\zeta; q) = 0$ for some $\zeta$ with $|\zeta| \ge 1$, then $q$ lies on the
topological frontier $\partial \mathcal{S}(\mathcal{M})$. -/
theorem mem_frontier_absStabilityRegion_of_mem_closure (M : LinearMultistep k)
    {q ζ : ℂ} (hq : q ∈ closure M.absStabilityRegion) (hζ : (M.stabilityPoly q).eval ζ = 0)
    (hnorm : 1 ≤ ‖ζ‖) : q ∈ frontier M.absStabilityRegion :=
  ⟨hq, fun hint ↦ M.not_mem_absStabilityRegion_of_eval_eq_zero_norm_ge_one hζ hnorm
    (interior_subset hint)⟩

end AbsoluteStabilityRegions

end LinearMultistep
