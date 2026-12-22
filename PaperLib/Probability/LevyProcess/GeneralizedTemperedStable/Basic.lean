module

public import PaperLib.Probability.LevyProcess.TemperedStable

/-!
# Generalized Tempered Stable Parameters, Lévy Measures, Activity, and Variation

This module defines the seven-parameter Generalized Tempered Stable (GTS) parameter space
`ProbabilityTheory.GTSParameters` (`(μ, β₊, β₋, α₊, α₋, λ₊, λ₋)`), the exponential tempering
function `ProbabilityTheory.gtsTemperingFun`, the untempered and tempered GTS Lévy densities and
measures (`ProbabilityTheory.gtsStableLevyMeasure`, `ProbabilityTheory.gtsLevyMeasure`,
`ProbabilityTheory.gtsPosLevyMeasure`, `ProbabilityTheory.gtsNegLevyMeasure`), and establishes:

1. **Measure decompositions**: tempering `withDensity` identity and decomposition into positive- and
   reflected negative-jump subordinator Lévy measures (`gtsLevyMeasure_eq_add`).
2. **Infinite activity & boundary sharpness**: divergence of `gtsLevyMeasure p Set.univ` under
   `p.IsFiniteVar` and `0 < p.αPos + p.αNeg`, contrasted with vanishing mass at `α₊ = α₋ = 0`.
3. **Finite variation & boundary sharpness**: finiteness of small-jump first moments on `[-1, 1]`
   and `IsFiniteVariationLevyMeasure (gtsLevyMeasure p)`, contrasted with infinite variation at
   `β₊ = 1`.

## Main declarations

- `ProbabilityTheory.GTSParameters`, `ProbabilityTheory.GTSParameters.IsAdmissible`,
  `ProbabilityTheory.GTSParameters.IsFiniteVar`, `ProbabilityTheory.GTSParameters.IsInterior`,
  `ProbabilityTheory.GTSParameters.swapNeg`: seven-parameter GTS record and parameter regimes.
- `ProbabilityTheory.gtsTemperingFun`, `ProbabilityTheory.gtsStableLevyDensity`,
  `ProbabilityTheory.gtsLevyDensity`, `ProbabilityTheory.gtsStableLevyMeasure`,
  `ProbabilityTheory.gtsLevyMeasure`, `ProbabilityTheory.gtsPosLevyMeasure`,
  `ProbabilityTheory.gtsNegLevyMeasure`,
  `ProbabilityTheory.gtsLevyMeasure_eq_withDensity_tempering`,
  `ProbabilityTheory.gtsLevyMeasure_eq_add`: GTS tempering and Lévy measure decompositions.
- `ProbabilityTheory.gtsLevyMeasure_univ_eq_top`,
  `ProbabilityTheory.gtsLevyMeasure_univ_eq_zero_of_alpha_zero`,
  `ProbabilityTheory.lintegral_Icc_abs_gtsLevyMeasure_lt_top`,
  `ProbabilityTheory.integrableOn_abs_gtsLevyMeasure_Icc`,
  `ProbabilityTheory.isFiniteVariationLevyMeasure_gtsLevyMeasure`,
  `ProbabilityTheory.not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le`: jump activity,
  bounded variation, and boundary sharpness theorems.

## References

* A. H. Nzokem, *Comparing Bitcoin and Ethereum tail behavior via Q-Q analysis of cryptocurrency
  returns*, arXiv:2507.01983 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (isSubordinatorLevyMeasure_withDensity
    not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top)

/-! ### 1. Seven-parameter GTS record and Lévy measures -/

section ParametersAndMeasures

/-- Seven-parameter Generalized Tempered Stable (GTS) parameter record
`(μ, β₊, β₋, α₊, α₋, λ₊, λ₋)`. -/
@[ext]
structure GTSParameters where
  /-- Linear drift parameter `μ`. -/
  μ : ℝ
  /-- Positive-jump stability index `β₊`. -/
  βPos : ℝ
  /-- Negative-jump stability index `β₋`. -/
  βNeg : ℝ
  /-- Positive-jump intensity scale `α₊`. -/
  αPos : ℝ
  /-- Negative-jump intensity scale `α₋`. -/
  αNeg : ℝ
  /-- Positive-jump exponential tempering rate `λ₊`. -/
  lamPos : ℝ
  /-- Negative-jump exponential tempering rate `λ₋`. -/
  lamNeg : ℝ

/-- Admissible GTS parameter regime `0 ≤ β₊, β₋ ≤ 1`, `0 ≤ α₊, α₋`, and `0 ≤ λ₊, λ₋`. -/
def GTSParameters.IsAdmissible (p : GTSParameters) : Prop :=
  0 ≤ p.βPos ∧ p.βPos ≤ 1 ∧ 0 ≤ p.βNeg ∧ p.βNeg ≤ 1 ∧
    0 ≤ p.αPos ∧ 0 ≤ p.αNeg ∧ 0 ≤ p.lamPos ∧ 0 ≤ p.lamNeg

/-- Unfolding of `GTSParameters.IsAdmissible`. -/
@[simp, grind =]
theorem GTSParameters.isAdmissible_iff (p : GTSParameters) :
    p.IsAdmissible ↔
      0 ≤ p.βPos ∧ p.βPos ≤ 1 ∧ 0 ≤ p.βNeg ∧ p.βNeg ≤ 1 ∧
        0 ≤ p.αPos ∧ 0 ≤ p.αNeg ∧ 0 ≤ p.lamPos ∧ 0 ≤ p.lamNeg := Iff.rfl

/-- Finite-variation GTS parameter regime `0 ≤ β₊, β₋ < 1`, `0 ≤ α₊, α₋`, and `0 ≤ λ₊, λ₋`. -/
def GTSParameters.IsFiniteVar (p : GTSParameters) : Prop :=
  0 ≤ p.βPos ∧ p.βPos < 1 ∧ 0 ≤ p.βNeg ∧ p.βNeg < 1 ∧
    0 ≤ p.αPos ∧ 0 ≤ p.αNeg ∧ 0 ≤ p.lamPos ∧ 0 ≤ p.lamNeg

/-- Unfolding of `GTSParameters.IsFiniteVar`. -/
@[simp, grind =]
theorem GTSParameters.isFiniteVar_iff (p : GTSParameters) :
    p.IsFiniteVar ↔
      0 ≤ p.βPos ∧ p.βPos < 1 ∧ 0 ≤ p.βNeg ∧ p.βNeg < 1 ∧
        0 ≤ p.αPos ∧ 0 ≤ p.αNeg ∧ 0 ≤ p.lamPos ∧ 0 ≤ p.lamNeg := Iff.rfl

/-- Strictly interior GTS parameter regime `0 < β₊, β₋ < 1`, `0 < α₊, α₋`, and `0 < λ₊, λ₋`. -/
def GTSParameters.IsInterior (p : GTSParameters) : Prop :=
  0 < p.βPos ∧ p.βPos < 1 ∧ 0 < p.βNeg ∧ p.βNeg < 1 ∧
    0 < p.αPos ∧ 0 < p.αNeg ∧ 0 < p.lamPos ∧ 0 < p.lamNeg

/-- Unfolding of `GTSParameters.IsInterior`. -/
@[simp, grind =]
theorem GTSParameters.isInterior_iff (p : GTSParameters) :
    p.IsInterior ↔
      0 < p.βPos ∧ p.βPos < 1 ∧ 0 < p.βNeg ∧ p.βNeg < 1 ∧
        0 < p.αPos ∧ 0 < p.αNeg ∧ 0 < p.lamPos ∧ 0 < p.lamNeg := Iff.rfl

/-- Strictly interior GTS parameters belong to the finite-variation regime. -/
theorem GTSParameters.IsInterior.isFiniteVar {p : GTSParameters} (hp : p.IsInterior) :
    p.IsFiniteVar :=
  ⟨hp.1.le, hp.2.1, hp.2.2.1.le, hp.2.2.2.1, hp.2.2.2.2.1.le, hp.2.2.2.2.2.1.le,
    hp.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.le⟩

/-- Finite-variation GTS parameters are admissible. -/
theorem GTSParameters.IsFiniteVar.isAdmissible {p : GTSParameters} (hp : p.IsFiniteVar) :
    p.IsAdmissible :=
  ⟨hp.1, hp.2.1.le, hp.2.2.1, hp.2.2.2.1.le, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

/-- Negating a GTS random variable negates `μ` and exchanges positive and negative jump
parameters. -/
def GTSParameters.swapNeg (p : GTSParameters) : GTSParameters :=
  ⟨-p.μ, p.βNeg, p.βPos, p.αNeg, p.αPos, p.lamNeg, p.lamPos⟩

/-- Definitional unfolding of `GTSParameters.swapNeg`. -/
theorem GTSParameters.swapNeg_def (p : GTSParameters) :
    p.swapNeg = ⟨-p.μ, p.βNeg, p.βPos, p.αNeg, p.αPos, p.lamNeg, p.lamPos⟩ := rfl

/-- `GTSParameters.swapNeg` is an involution. -/
@[simp, grind =]
theorem GTSParameters.swapNeg_swapNeg (p : GTSParameters) : p.swapNeg.swapNeg = p := by
  ext <;> simp [GTSParameters.swapNeg_def]

/-- `GTSParameters.swapNeg` preserves the strictly interior regime. -/
theorem GTSParameters.IsInterior.swapNeg {p : GTSParameters} (hp : p.IsInterior) :
    p.swapNeg.IsInterior :=
  ⟨hp.2.2.1, hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.2.2, hp.2.2.2.2.2.2.1⟩

/-- Asymmetric exponential tempering function `exp (-λ₊ x)` on `(0, ∞)` and `exp (-λ₋ |x|)` on
`(-∞, 0)` (zero at `0`). -/
def gtsTemperingFun (lamPos lamNeg x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-lamPos * x) else if x < 0 then Real.exp (-lamNeg * |x|) else 0

/-- Definitional unfolding of `gtsTemperingFun`. -/
theorem gtsTemperingFun_def (lamPos lamNeg x : ℝ) :
    gtsTemperingFun lamPos lamNeg x =
      if 0 < x then Real.exp (-lamPos * x) else if x < 0 then Real.exp (-lamNeg * |x|) else 0 :=
  rfl

/-- Evaluation of `gtsTemperingFun` on positive arguments. -/
@[simp, grind =]
theorem gtsTemperingFun_of_pos (lamPos lamNeg : ℝ) {x : ℝ} (hx : 0 < x) :
    gtsTemperingFun lamPos lamNeg x = Real.exp (-lamPos * x) := ite_eq_left hx

/-- Evaluation of `gtsTemperingFun` on negative arguments. -/
@[simp, grind =]
theorem gtsTemperingFun_of_neg (lamPos lamNeg : ℝ) {x : ℝ} (hx : x < 0) :
    gtsTemperingFun lamPos lamNeg x = Real.exp (-lamNeg * |x|) := by
  rw [gtsTemperingFun_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]

/-- Evaluation of `gtsTemperingFun` at `0`. -/
@[simp, grind =]
theorem gtsTemperingFun_zero (lamPos lamNeg : ℝ) : gtsTemperingFun lamPos lamNeg 0 = 0 := by
  simp [gtsTemperingFun_def]

/-- Nonnegativity of `gtsTemperingFun`. -/
theorem gtsTemperingFun_nonneg (lamPos lamNeg x : ℝ) : 0 ≤ gtsTemperingFun lamPos lamNeg x := by
  rw [gtsTemperingFun_def]; split_ifs <;> positivity

/-- Measurability of `gtsTemperingFun`. -/
@[fun_prop]
theorem measurable_gtsTemperingFun (lamPos lamNeg : ℝ) :
    Measurable (gtsTemperingFun lamPos lamNeg) :=
  Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

/-- Untempered asymmetric stable Lévy density `α₊ / x^(1 + β₊)` on `(0, ∞)` and
`α₋ / |x|^(1 + β₋)` on `(-∞, 0)`. -/
def gtsStableLevyDensity (p : GTSParameters) (x : ℝ) : ℝ :=
  if 0 < x then p.αPos / x ^ (1 + p.βPos)
  else if x < 0 then p.αNeg / |x| ^ (1 + p.βNeg)
  else 0

/-- Definitional unfolding of `gtsStableLevyDensity`. -/
theorem gtsStableLevyDensity_def (p : GTSParameters) (x : ℝ) :
    gtsStableLevyDensity p x =
      if 0 < x then p.αPos / x ^ (1 + p.βPos)
      else if x < 0 then p.αNeg / |x| ^ (1 + p.βNeg)
      else 0 := rfl

/-- Evaluation of `gtsStableLevyDensity` on positive arguments. -/
@[simp, grind =]
theorem gtsStableLevyDensity_of_pos (p : GTSParameters) {x : ℝ} (hx : 0 < x) :
    gtsStableLevyDensity p x = p.αPos / x ^ (1 + p.βPos) := ite_eq_left hx

/-- Evaluation of `gtsStableLevyDensity` on negative arguments. -/
@[simp, grind =]
theorem gtsStableLevyDensity_of_neg (p : GTSParameters) {x : ℝ} (hx : x < 0) :
    gtsStableLevyDensity p x = p.αNeg / |x| ^ (1 + p.βNeg) := by
  rw [gtsStableLevyDensity_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]

/-- Evaluation of `gtsStableLevyDensity` at `0`. -/
@[simp, grind =]
theorem gtsStableLevyDensity_zero (p : GTSParameters) : gtsStableLevyDensity p 0 = 0 := by
  simp [gtsStableLevyDensity_def]

/-- Nonnegativity of `gtsStableLevyDensity` when `α₊, α₋ ≥ 0`. -/
theorem gtsStableLevyDensity_nonneg {p : GTSParameters} (hPos : 0 ≤ p.αPos) (hNeg : 0 ≤ p.αNeg)
    (x : ℝ) : 0 ≤ gtsStableLevyDensity p x := by
  rw [gtsStableLevyDensity_def]; split_ifs with h1 h2
  · exact div_nonneg hPos (Real.rpow_nonneg h1.le _)
  · exact div_nonneg hNeg (Real.rpow_nonneg (abs_nonneg x) _)
  · exact le_rfl

/-- Measurability of `gtsStableLevyDensity`. -/
@[fun_prop]
theorem measurable_gtsStableLevyDensity (p : GTSParameters) :
    Measurable (gtsStableLevyDensity p) :=
  Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

/-- Generalized Tempered Stable (GTS) Lévy density on `ℝ`. -/
def gtsLevyDensity (p : GTSParameters) (x : ℝ) : ℝ :=
  gtsTemperingFun p.lamPos p.lamNeg x * gtsStableLevyDensity p x

/-- Definitional unfolding of `gtsLevyDensity`. -/
theorem gtsLevyDensity_def (p : GTSParameters) (x : ℝ) :
    gtsLevyDensity p x = gtsTemperingFun p.lamPos p.lamNeg x * gtsStableLevyDensity p x := rfl

/-- Evaluation of `gtsLevyDensity` on positive arguments. -/
@[simp, grind =]
theorem gtsLevyDensity_of_pos (p : GTSParameters) {x : ℝ} (hx : 0 < x) :
    gtsLevyDensity p x = p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos) := by
  rw [gtsLevyDensity_def, gtsTemperingFun_of_pos _ _ hx, gtsStableLevyDensity_of_pos p hx]; ring

/-- Evaluation of `gtsLevyDensity` on negative arguments. -/
@[simp, grind =]
theorem gtsLevyDensity_of_neg (p : GTSParameters) {x : ℝ} (hx : x < 0) :
    gtsLevyDensity p x = p.αNeg * Real.exp (-p.lamNeg * |x|) / |x| ^ (1 + p.βNeg) := by
  rw [gtsLevyDensity_def, gtsTemperingFun_of_neg _ _ hx, gtsStableLevyDensity_of_neg p hx]; ring

/-- Evaluation of `gtsLevyDensity` at `0`. -/
@[simp, grind =]
theorem gtsLevyDensity_zero (p : GTSParameters) : gtsLevyDensity p 0 = 0 := by
  simp [gtsLevyDensity_def]

/-- Nonnegativity of `gtsLevyDensity` when `α₊, α₋ ≥ 0`. -/
theorem gtsLevyDensity_nonneg {p : GTSParameters} (hPos : 0 ≤ p.αPos) (hNeg : 0 ≤ p.αNeg)
    (x : ℝ) : 0 ≤ gtsLevyDensity p x :=
  mul_nonneg (gtsTemperingFun_nonneg p.lamPos p.lamNeg x) (gtsStableLevyDensity_nonneg hPos hNeg x)

/-- Measurability of `gtsLevyDensity`. -/
@[fun_prop]
theorem measurable_gtsLevyDensity (p : GTSParameters) : Measurable (gtsLevyDensity p) :=
  (measurable_gtsTemperingFun p.lamPos p.lamNeg).mul (measurable_gtsStableLevyDensity p)

/-- Untempered asymmetric stable Lévy measure on `ℝ`. -/
def gtsStableLevyMeasure (p : GTSParameters) : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ gtsStableLevyDensity p)

/-- Definitional unfolding of `gtsStableLevyMeasure`. -/
theorem gtsStableLevyMeasure_def (p : GTSParameters) :
    gtsStableLevyMeasure p = volume.withDensity (ENNReal.ofReal ∘ gtsStableLevyDensity p) := rfl

/-- Sigma-finiteness of `gtsStableLevyMeasure p`. -/
instance instSigmaFiniteGtsStableLevyMeasure (p : GTSParameters) :
    SigmaFinite (gtsStableLevyMeasure p) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Generalized Tempered Stable (GTS) Lévy measure on `ℝ`. -/
def gtsLevyMeasure (p : GTSParameters) : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ gtsLevyDensity p)

/-- Definitional unfolding of `gtsLevyMeasure`. -/
theorem gtsLevyMeasure_def (p : GTSParameters) :
    gtsLevyMeasure p = volume.withDensity (ENNReal.ofReal ∘ gtsLevyDensity p) := rfl

/-- Sigma-finiteness of `gtsLevyMeasure p`. -/
instance instSigmaFiniteGtsLevyMeasure (p : GTSParameters) : SigmaFinite (gtsLevyMeasure p) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Positive-jump subordinator Lévy measure `α₊ exp (-λ₊ x) / x^(1 + β₊) dx` on `(0, ∞)`. -/
def gtsPosLevyMeasure (p : GTSParameters) : Measure ℝ :=
  volume.withDensity fun x ↦
    ENNReal.ofReal (if 0 < x then p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos) else 0)

/-- Definitional unfolding of `gtsPosLevyMeasure`. -/
theorem gtsPosLevyMeasure_def (p : GTSParameters) :
    gtsPosLevyMeasure p = volume.withDensity fun x ↦
      ENNReal.ofReal (if 0 < x then p.αPos * Real.exp (-p.lamPos * x) / x ^ (1 + p.βPos) else 0) :=
  rfl

/-- Sigma-finiteness of `gtsPosLevyMeasure p`. -/
instance instSigmaFiniteGtsPosLevyMeasure (p : GTSParameters) :
    SigmaFinite (gtsPosLevyMeasure p) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Negative-jump subordinator Lévy measure `α₋ exp (-λ₋ x) / x^(1 + β₋) dx` on `(0, ∞)`. -/
def gtsNegLevyMeasure (p : GTSParameters) : Measure ℝ :=
  volume.withDensity fun x ↦
    ENNReal.ofReal (if 0 < x then p.αNeg * Real.exp (-p.lamNeg * x) / x ^ (1 + p.βNeg) else 0)

/-- Definitional unfolding of `gtsNegLevyMeasure`. -/
theorem gtsNegLevyMeasure_def (p : GTSParameters) :
    gtsNegLevyMeasure p = volume.withDensity fun x ↦
      ENNReal.ofReal (if 0 < x then p.αNeg * Real.exp (-p.lamNeg * x) / x ^ (1 + p.βNeg) else 0) :=
  rfl

/-- Sigma-finiteness of `gtsNegLevyMeasure p`. -/
instance instSigmaFiniteGtsNegLevyMeasure (p : GTSParameters) :
    SigmaFinite (gtsNegLevyMeasure p) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Swapping signs maps `gtsPosLevyMeasure p.swapNeg` to `gtsNegLevyMeasure p`. -/
@[simp]
theorem gtsPosLevyMeasure_swapNeg (p : GTSParameters) :
    gtsPosLevyMeasure p.swapNeg = gtsNegLevyMeasure p := rfl

/-- Swapping signs maps `gtsNegLevyMeasure p.swapNeg` to `gtsPosLevyMeasure p`. -/
@[simp]
theorem gtsNegLevyMeasure_swapNeg (p : GTSParameters) :
    gtsNegLevyMeasure p.swapNeg = gtsPosLevyMeasure p := rfl

private def gtsOneSidedDensity (α β lam x : ℝ) : ℝ :=
  if 0 < x then α * Real.exp (-lam * x) / x ^ (1 + β) else 0

private def gtsOneSidedMeasure (α β lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gtsOneSidedDensity α β lam x)

private lemma gtsOneSidedDensity_nonneg {α : ℝ} (hα : 0 ≤ α) (β lam x : ℝ) :
    0 ≤ gtsOneSidedDensity α β lam x := by
  rw [gtsOneSidedDensity]; split_ifs <;> positivity

@[fun_prop]
private lemma measurable_gtsOneSidedDensity (α β lam : ℝ) :
    Measurable (gtsOneSidedDensity α β lam) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Exponential tempering relates `gtsLevyMeasure p` and `gtsStableLevyMeasure p` via
`withDensity`. -/
theorem gtsLevyMeasure_eq_withDensity_tempering (p : GTSParameters) :
    gtsLevyMeasure p =
      (gtsStableLevyMeasure p).withDensity fun x ↦
        ENNReal.ofReal (gtsTemperingFun p.lamPos p.lamNeg x) := by
  have hmul := (withDensity_mul volume
    (measurable_gtsStableLevyDensity p).ennreal_ofReal
    (measurable_gtsTemperingFun p.lamPos p.lamNeg).ennreal_ofReal).symm
  change (gtsStableLevyMeasure p).withDensity _ =
    volume.withDensity (fun x ↦ ENNReal.ofReal (gtsStableLevyDensity p x) *
      ENNReal.ofReal (gtsTemperingFun p.lamPos p.lamNeg x)) at hmul
  rw [hmul, gtsLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_apply, gtsLevyDensity_def]
  rw [mul_comm, ENNReal.ofReal_mul' (gtsTemperingFun_nonneg p.lamPos p.lamNeg x)]

private lemma withDensity_map_neg_gts {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map Neg.neg = volume.withDensity fun x ↦ f (-x) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  nth_rw 1 [← Measure.map_neg_eq_self (μ := volume)]
  rw [lintegral_map (hf.indicator (measurable_neg hs)) measurable_neg]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- Decomposition of `gtsLevyMeasure p` into positive-jump and reflected negative-jump subordinator
Lévy measures. -/
theorem gtsLevyMeasure_eq_add (p : GTSParameters) :
    gtsLevyMeasure p = gtsPosLevyMeasure p + (gtsNegLevyMeasure p).map Neg.neg := by
  have hpos : gtsPosLevyMeasure p = gtsOneSidedMeasure p.αPos p.βPos p.lamPos := rfl
  have hneg : gtsNegLevyMeasure p = gtsOneSidedMeasure p.αNeg p.βNeg p.lamNeg := rfl
  rw [gtsLevyMeasure_def, hpos, hneg, gtsOneSidedMeasure, gtsOneSidedMeasure,
    withDensity_map_neg_gts
      (measurable_gtsOneSidedDensity p.αNeg p.βNeg p.lamNeg).ennreal_ofReal,
    ← withDensity_add_left
      (measurable_gtsOneSidedDensity p.αPos p.βPos p.lamPos).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_apply, Pi.add_apply, gtsOneSidedDensity]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gtsLevyDensity_of_neg p hx, ite_eq_right (not_lt.mpr hx.le),
      ite_eq_left (neg_pos.mpr hx), ENNReal.ofReal_zero, zero_add, abs_of_neg hx]
  · simp
  · rw [gtsLevyDensity_of_pos p hx, ite_eq_left hx, ite_eq_right (by linarith),
      ENNReal.ofReal_zero, add_zero]

end ParametersAndMeasures

/-! ### 2. Jump activity, finite variation, and boundary sharpness -/

section ActivityAndVariation

private lemma lintegral_Ioo_rpow_neg_one_eq_top :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) = ⊤ := by
  by_contra hne
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    exact (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)).trans_lt (lt_top_iff_ne_top.mpr hne)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hint
  linarith

private lemma lintegral_Ioo_gtsOneSided_eq_top {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hlam : 0 ≤ lam) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (gtsOneSidedDensity α β lam x) = ⊤ := by
  have hc_pos : 0 < α * Real.exp (-lam) := mul_pos hα (Real.exp_pos _)
  have hle : ENNReal.ofReal (α * Real.exp (-lam)) *
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (gtsOneSidedDensity α β lam x) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono_ae (measurable_gtsOneSidedDensity α β lam).ennreal_ofReal.aemeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [gtsOneSidedDensity, ite_eq_left hx.1, ← ENNReal.ofReal_mul hc_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-lam) ≤ Real.exp (-lam * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have hrpow : x ^ (1 + β) ≤ x :=
      (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le
        (by linarith : (1 : ℝ) ≤ 1 + β)).trans_eq (Real.rpow_one x)
    calc (α * Real.exp (-lam)) * x ^ (-1 : ℝ) = (α * Real.exp (-lam)) / x := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ (α * Real.exp (-lam)) / x ^ (1 + β) :=
          div_le_div_of_nonneg_left hc_pos.le (Real.rpow_pos_of_pos hx.1 _) hrpow
      _ ≤ (α * Real.exp (-lam * x)) / x ^ (1 + β) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hα.le)
            (Real.rpow_nonneg hx.1.le _)
  rw [lintegral_Ioo_rpow_neg_one_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
  exact top_unique hle

private lemma lintegral_Ioo_x_mul_gtsOneSided_eq_top {α β lam : ℝ} (hα : 0 < α) (hβ1 : 1 ≤ β)
    (hlam : 0 < lam) :
    ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal x * ENNReal.ofReal (gtsOneSidedDensity α β lam x) = ⊤ := by
  have hc_pos : 0 < α * Real.exp (-lam) := mul_pos hα (Real.exp_pos _)
  have hle : ENNReal.ofReal (α * Real.exp (-lam)) *
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal x * ENNReal.ofReal (gtsOneSidedDensity α β lam x) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono_ae
      (ENNReal.measurable_ofReal.mul
        (measurable_gtsOneSidedDensity α β lam).ennreal_ofReal).aemeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [gtsOneSidedDensity, ite_eq_left hx.1, ← ENNReal.ofReal_mul hc_pos.le,
      ← ENNReal.ofReal_mul hx.1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-lam) ≤ Real.exp (-lam * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have hrpow : x ^ (1 + β) ≤ x ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith : (2 : ℝ) ≤ 1 + β)
    calc (α * Real.exp (-lam)) * x ^ (-1 : ℝ)
        = x * ((α * Real.exp (-lam)) / x ^ (2 : ℝ)) := by
          rw [Real.rpow_neg_one, Real.rpow_two]; field_simp [hx.1.ne']
      _ ≤ x * ((α * Real.exp (-lam)) / x ^ (1 + β)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hc_pos.le (Real.rpow_pos_of_pos hx.1 _) hrpow) hx.1.le
      _ ≤ x * (α * Real.exp (-lam * x) / x ^ (1 + β)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hα.le)
              (Real.rpow_nonneg hx.1.le _)) hx.1.le
  rw [lintegral_Ioo_rpow_neg_one_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
  exact top_unique hle

/-- **Infinite activity**: whenever `p.IsFiniteVar` and `0 < p.αPos + p.αNeg`, `gtsLevyMeasure p`
has infinite total mass. -/
theorem gtsLevyMeasure_univ_eq_top {p : GTSParameters} (hp : p.IsFiniteVar)
    (hα : 0 < p.αPos + p.αNeg) : gtsLevyMeasure p Set.univ = ⊤ := by
  have hmono : ∀ (α β lam : ℝ), 0 < α → 0 ≤ β → 0 ≤ lam →
      gtsOneSidedMeasure α β lam Set.univ = ⊤ := by
    intro α β lam hα' hβ' hlam'
    rw [gtsOneSidedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact top_unique ((lintegral_Ioo_gtsOneSided_eq_top hα' hβ' hlam').symm.trans_le
      (setLIntegral_le_lintegral _ _))
  have hpos : gtsPosLevyMeasure p = gtsOneSidedMeasure p.αPos p.βPos p.lamPos := rfl
  have hneg : gtsNegLevyMeasure p = gtsOneSidedMeasure p.αNeg p.βNeg p.lamNeg := rfl
  rw [gtsLevyMeasure_eq_add, add_apply, Measure.map_apply measurable_neg MeasurableSet.univ,
    preimage_univ, hpos, hneg]
  rcases lt_or_ge 0 p.αPos with hPos | hPos
  · rw [hmono p.αPos p.βPos p.lamPos hPos hp.1 hp.2.2.2.2.2.2.1, top_add]
  · have hNeg : 0 < p.αNeg := by linarith
    rw [hmono p.αNeg p.βNeg p.lamNeg hNeg hp.2.2.1 hp.2.2.2.2.2.2.2, add_top]

/-- **Zero-activity sharpness**: when `p.αPos = 0` and `p.αNeg = 0`, `gtsLevyMeasure p` vanishes
identically. -/
theorem gtsLevyMeasure_univ_eq_zero_of_alpha_zero {p : GTSParameters}
    (hα : p.αPos = 0 ∧ p.αNeg = 0) : gtsLevyMeasure p Set.univ = 0 := by
  have hzero : gtsLevyMeasure p = 0 := by
    rw [gtsLevyMeasure_def]
    refine (withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)).trans withDensity_zero
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> simp [*, hα.1, hα.2]
  simp [hzero]

private lemma lintegral_Icc_abs_gtsOneSided_lt_top {α β lam : ℝ} (hα : 0 ≤ α)
    (hβ1 : β < 1) (hlam : 0 ≤ lam) :
    ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal |x| ∂gtsOneSidedMeasure α β lam < ⊤ := by
  have hIic : gtsOneSidedMeasure α β lam (Iic 0) = 0 := by
    rw [gtsOneSidedMeasure, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ≥0∞)) fun x hx ↦ by
        simp [gtsOneSidedDensity, not_lt.mpr hx], lintegral_zero]
  have hsplit : Icc (-1 : ℝ) 1 = (Icc (-1 : ℝ) 1 ∩ Iic 0) ∪ Ioc (0 : ℝ) 1 := by
    ext x; simp only [mem_Icc, mem_union, mem_inter_iff, mem_Iic, mem_Ioc]
    rcases le_or_gt x 0 with hx | hx
    · exact ⟨fun h ↦ Or.inl ⟨h, hx⟩, fun h ↦ h.elim And.left fun h2 ↦ ⟨by linarith [h2.1], h2.2⟩⟩
    · exact ⟨fun h ↦ Or.inr ⟨hx, h.2⟩,
        fun h ↦ h.elim (fun h1 ↦ ⟨h1.1.1, h1.2.trans zero_le_one⟩)
          fun h2 ↦ ⟨by linarith [h2.1], h2.2⟩⟩
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans_lt ?_
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right hIic),
    lintegral_zero_measure, zero_add,
    setLIntegral_congr_fun measurableSet_Ioc (g := ENNReal.ofReal) fun x hx ↦ by
      rw [abs_of_pos hx.1],
    gtsOneSidedMeasure, setLIntegral_withDensity_eq_setLIntegral_mul volume
      (measurable_gtsOneSidedDensity α β lam).ennreal_ofReal ENNReal.measurable_ofReal
      measurableSet_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ α * x ^ (-β)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul α
  refine (setLIntegral_mono' (g := fun x : ℝ ↦ ENNReal.ofReal (α * x ^ (-β)))
      measurableSet_Ioc fun x hx ↦ ?_).trans_lt ?_
  · simp only [Pi.mul_apply, gtsOneSidedDensity, ite_eq_left hx.1]
    rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hα (Real.exp_nonneg _))
      (Real.rpow_nonneg hx.1.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hxpow : x / x ^ (1 + β) = x ^ (-β) := by
      rw [Real.rpow_add hx.1 1 β, Real.rpow_one, div_mul_cancel_left₀ hx.1.ne',
        Real.rpow_neg hx.1.le]
    calc (α * Real.exp (-lam * x) / x ^ (1 + β)) * x
        ≤ (α * 1 / x ^ (1 + β)) * x :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hα)
              (Real.rpow_nonneg hx.1.le _)) hx.1.le
      _ = α * x ^ (-β) := by
          rw [mul_one, div_mul_eq_mul_div, mul_div_assoc, hxpow]
  · exact (setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      (Real.eNorm_eq_ofReal (mul_nonneg hα (Real.rpow_nonneg hx.1.le (-β)))).symm).trans_lt
      hint.hasFiniteIntegral

/-- Small-jump first-moment finiteness on `[-1, 1]` under `p.IsFiniteVar`. -/
theorem lintegral_Icc_abs_gtsLevyMeasure_lt_top {p : GTSParameters} (hp : p.IsFiniteVar) :
    ∫⁻ x in Icc (-1 : ℝ) 1, ENNReal.ofReal |x| ∂gtsLevyMeasure p < ⊤ := by
  have hpos : gtsPosLevyMeasure p = gtsOneSidedMeasure p.αPos p.βPos p.lamPos := rfl
  have hneg : gtsNegLevyMeasure p = gtsOneSidedMeasure p.αNeg p.βNeg p.lamNeg := rfl
  rw [gtsLevyMeasure_eq_add, Measure.restrict_add, lintegral_add_measure, ENNReal.add_lt_top,
    hpos, hneg]
  refine ⟨lintegral_Icc_abs_gtsOneSided_lt_top hp.2.2.2.2.1 hp.2.1 hp.2.2.2.2.2.2.1, ?_⟩
  have hm_abs : Measurable (fun x : ℝ ↦ ENNReal.ofReal |x|) :=
    ENNReal.measurable_ofReal.comp continuous_abs.measurable
  rw [setLIntegral_map measurableSet_Icc hm_abs measurable_neg,
    show Neg.neg ⁻¹' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 by ext x; simp [and_comm]]
  simp_rw [abs_neg]
  exact lintegral_Icc_abs_gtsOneSided_lt_top hp.2.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2.2.2

/-- Bochner integrability of `x ↦ |x|` on `[-1, 1]` against `gtsLevyMeasure p` under
`p.IsFiniteVar`. -/
theorem integrableOn_abs_gtsLevyMeasure_Icc {p : GTSParameters} (hp : p.IsFiniteVar) :
    IntegrableOn (fun x : ℝ ↦ |x|) (Icc (-1) 1) (gtsLevyMeasure p) := by
  refine ⟨continuous_abs.measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact (setLIntegral_congr_fun measurableSet_Icc fun x _ ↦
    Real.eNorm_eq_ofReal (abs_nonneg x)).trans_lt (lintegral_Icc_abs_gtsLevyMeasure_lt_top hp)

private lemma isSubordinatorLevyMeasure_gtsOneSided {α β lam : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 ≤ lam) (hdeg : α = 0 ∨ 0 < lam ∨ 0 < β) :
    IsSubordinatorLevyMeasure (gtsOneSidedMeasure α β lam) := by
  rw [gtsOneSidedMeasure]
  refine isSubordinatorLevyMeasure_withDensity (measurable_gtsOneSidedDensity α β lam)
    (gtsOneSidedDensity_nonneg hα β lam) (fun _ hx ↦ ite_eq_right (not_lt.mpr hx)) ?_ ?_
  · have hpow : IntegrableOn (fun x : ℝ ↦ α * x ^ (-β)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul α
    refine hpow.mono'
      (((by fun_prop : Measurable fun x : ℝ ↦ x).mul
        (measurable_gtsOneSidedDensity α β lam)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [gtsOneSidedDensity, ite_eq_left hx.1,
      Real.norm_of_nonneg (mul_nonneg hx.1.le (div_nonneg (mul_nonneg hα (Real.exp_nonneg _))
        (Real.rpow_nonneg hx.1.le _)))]
    have hexp : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hxpow : x / x ^ (1 + β) = x ^ (-β) := by
      rw [Real.rpow_add hx.1 1 β, Real.rpow_one, div_mul_cancel_left₀ hx.1.ne',
        Real.rpow_neg hx.1.le]
    calc x * (α * Real.exp (-lam * x) / x ^ (1 + β))
        ≤ x * (α * 1 / x ^ (1 + β)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hα)
              (Real.rpow_nonneg hx.1.le _)) hx.1.le
      _ = α * x ^ (-β) := by
          rw [mul_one, mul_div_assoc', mul_comm x α, ← mul_div_assoc', hxpow]
  · rcases hdeg with rfl | hlam_pos | hβ_pos
    · exact integrableOn_zero.congr_fun
        (fun x hx ↦ by simp [gtsOneSidedDensity, zero_lt_one.trans_le hx]) measurableSet_Ici
    · have hexp : IntegrableOn (fun x : ℝ ↦ α * Real.exp (-lam * x)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_exp_mul_Ioi (by linarith) 1)).const_mul α
      refine hexp.mono' (measurable_gtsOneSidedDensity α β lam).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : (1 : ℝ) ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [gtsOneSidedDensity, ite_eq_left hx0,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hα (Real.exp_nonneg _))
          (Real.rpow_nonneg hx0.le _))]
      exact div_le_self (mul_nonneg hα (Real.exp_nonneg _)) (Real.one_le_rpow hx (by linarith))
    · have hpow : IntegrableOn (fun x : ℝ ↦ α * x ^ (-(1 + β))) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith))).const_mul α
      refine hpow.mono' (measurable_gtsOneSidedDensity α β lam).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : (1 : ℝ) ≤ x)
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [gtsOneSidedDensity, ite_eq_left hx0,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hα (Real.exp_nonneg _))
          (Real.rpow_nonneg hx0.le _)),
        div_eq_mul_inv, ← Real.rpow_neg hx0.le, mul_comm α _]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hα (Real.exp_le_one_iff.mpr (by nlinarith)))
        (Real.rpow_nonneg hx0.le _)

/-- `gtsPosLevyMeasure p` is a subordinator Lévy measure under `p.IsFiniteVar` and tail
integrability. -/
theorem isSubordinatorLevyMeasure_gtsPosLevyMeasure {p : GTSParameters} (hp : p.IsFiniteVar)
    (hPos : p.αPos = 0 ∨ 0 < p.lamPos ∨ 0 < p.βPos) :
    IsSubordinatorLevyMeasure (gtsPosLevyMeasure p) :=
  isSubordinatorLevyMeasure_gtsOneSided hp.2.2.2.2.1 hp.1 hp.2.1 hp.2.2.2.2.2.2.1 hPos

/-- `gtsNegLevyMeasure p` is a subordinator Lévy measure under `p.IsFiniteVar` and tail
integrability. -/
theorem isSubordinatorLevyMeasure_gtsNegLevyMeasure {p : GTSParameters} (hp : p.IsFiniteVar)
    (hNeg : p.αNeg = 0 ∨ 0 < p.lamNeg ∨ 0 < p.βNeg) :
    IsSubordinatorLevyMeasure (gtsNegLevyMeasure p) :=
  isSubordinatorLevyMeasure_gtsOneSided hp.2.2.2.2.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2.2.2 hNeg

/-- **Finite-variation classification for GTS**: under `p.IsFiniteVar` and the tail
integrability conditions `(p.αPos = 0 ∨ 0 < p.lamPos ∨ 0 < p.βPos)` and
`(p.αNeg = 0 ∨ 0 < p.lamNeg ∨ 0 < p.βNeg)`, `gtsLevyMeasure p` is a finite-variation Lévy
measure. -/
theorem isFiniteVariationLevyMeasure_gtsLevyMeasure {p : GTSParameters} (hp : p.IsFiniteVar)
    (hPos : p.αPos = 0 ∨ 0 < p.lamPos ∨ 0 < p.βPos)
    (hNeg : p.αNeg = 0 ∨ 0 < p.lamNeg ∨ 0 < p.βNeg) :
    IsFiniteVariationLevyMeasure (gtsLevyMeasure p) := by
  rw [gtsLevyMeasure_eq_add]
  exact isFiniteVariationLevyMeasure_add
    (isSubordinatorLevyMeasure_iff_finiteVariation.mp
      (isSubordinatorLevyMeasure_gtsPosLevyMeasure hp hPos)).2
    (isFiniteVariationLevyMeasure_map_neg
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp
        (isSubordinatorLevyMeasure_gtsNegLevyMeasure hp hNeg)).2)

/-- **Infinite-variation boundary sharpness**: when `1 ≤ p.βPos` with `0 < p.αPos` and
`0 < p.lamPos`, `gtsLevyMeasure p` fails finite variation. -/
theorem not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le {p : GTSParameters}
    (hβPos : 1 ≤ p.βPos) (hαPos : 0 < p.αPos) (hlamPos : 0 < p.lamPos) :
    ¬ IsFiniteVariationLevyMeasure (gtsLevyMeasure p) := by
  rw [gtsLevyMeasure_eq_add]
  intro hfv
  have hpos_fv : IsFiniteVariationLevyMeasure (gtsPosLevyMeasure p) :=
    ⟨⟨(add_eq_zero.mp (by simpa [FunLike.coe_add] using hfv.1.1)).1,
      (ENNReal.add_lt_top.mp (by simpa [lintegral_add_measure] using hfv.1.2)).1⟩,
      (ENNReal.add_lt_top.mp (by simpa [lintegral_add_measure] using hfv.2)).1⟩
  refine not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top ?_ hpos_fv
  have hpos : gtsPosLevyMeasure p = gtsOneSidedMeasure p.αPos p.βPos p.lamPos := rfl
  rw [hpos, gtsOneSidedMeasure, setLIntegral_withDensity_eq_setLIntegral_mul volume
    (measurable_gtsOneSidedDensity p.αPos p.βPos p.lamPos).ennreal_ofReal ENNReal.measurable_ofReal
    measurableSet_Ioo]
  have hswap : ∫⁻ x in Ioo (0 : ℝ) 1,
        ((fun x ↦ ENNReal.ofReal (gtsOneSidedDensity p.αPos p.βPos p.lamPos x)) *
          ENNReal.ofReal) x =
      ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal x * ENNReal.ofReal (gtsOneSidedDensity p.αPos p.βPos p.lamPos x) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by dsimp; exact mul_comm _ _
  rw [hswap]
  exact lintegral_Ioo_x_mul_gtsOneSided_eq_top hαPos hβPos hlamPos

end ActivityAndVariation

end ProbabilityTheory
