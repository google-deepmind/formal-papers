module

public import PaperLib.Probability.StochasticGeometry.MarkedThinning

import PaperLib.Probability.PointProcess.SpecificEntropy
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Poisson Difference Calculus and `L²`-Poincaré Inequality

Discrete add-one difference calculus on measure configuration spaces `Measure X`, the signed Bochner
Slivnyak–Mecke formula and Mecke–Kabanov integration-by-parts duality for compensated Poisson
stochastic integrals, and the Last–Penrose `L²`-Poincaré variance inequality without topological or
non-atomicity assumptions on the intensity measure.

## Main declarations

* `MeasureTheory.addOneDiff`, `MeasureTheory.addTwoDiff`: first- and second-order add-one
  difference operators on `Measure X → ℝ`, product rule, symmetry, measurability, and linear /
  shot-noise evaluations.
* `MeasureTheory.poissonKabanovInt`, `TauCeti.Probability.IsPoissonRandomMeasure.integral_mecke`,
  `integral_poissonKabanovInt_eq_zero`, `integral_mul_poissonKabanovInt`: signed Bochner
  Slivnyak–Mecke formula and Mecke–Kabanov integration-by-parts duality.
* `TauCeti.Probability.IsPoissonRandomMeasure.evariance_le_lintegral_addOneDiff_sq`,
  `variance_le_integral_addOneDiff_sq`, `variance_integral_eq_integral_addOneDiff_sq`,
  `variance_shotNoise_eq_integral_addOneDiff_sq`, `exists_strict_poincare_quadratic_real`:
  Poisson `L²`-Poincaré inequality, first-chaos equality, and quadratic strictness witness.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Add-One and Second-Order Difference Operators on Configuration Space -/

section AddOneDifference

variable {X Y : Type*} [MeasurableSpace X]

/-- The **first-order add-one difference operator** `D_x F(μ) := F(μ + δ_x) - F(μ)`. -/
def addOneDiff (F : Measure X → ℝ) (x : X) (μ : Measure X) : ℝ := F (μ + Measure.dirac x) - F μ

/-- Definitional expansion of `addOneDiff` as a function of `(x, μ)`. -/
lemma addOneDiff_def (F : Measure X → ℝ) :
    addOneDiff F = fun x μ ↦ F (μ + Measure.dirac x) - F μ := (rfl)

/-- Pointwise evaluation of the first-order add-one difference operator `addOneDiff`. -/
@[simp, grind =] theorem addOneDiff_apply (F : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff F x μ = F (μ + Measure.dirac x) - F μ := (rfl)

/-- Constant functionals have zero first-order add-one difference. -/
theorem addOneDiff_const (c : ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun _ ↦ c) x μ = 0 := sub_self c

/-- The zero functional has zero first-order add-one difference. -/
theorem addOneDiff_zero (x : X) (μ : Measure X) :
    addOneDiff (0 : Measure X → ℝ) x μ = 0 := sub_self 0

/-- Additivity of `addOneDiff` in the functional `F`. -/
theorem addOneDiff_add (F G : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ F ν + G ν) x μ = addOneDiff F x μ + addOneDiff G x μ := by
  simp only [addOneDiff_apply]; ring

/-- Negation covariance of `addOneDiff`. -/
theorem addOneDiff_neg (F : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ -F ν) x μ = -addOneDiff F x μ := by simp only [addOneDiff_apply]; ring

/-- Subtraction linearity of `addOneDiff`. -/
theorem addOneDiff_sub (F G : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ F ν - G ν) x μ = addOneDiff F x μ - addOneDiff G x μ := by
  simp only [addOneDiff_apply]; ring

/-- Scalar homogeneity of `addOneDiff`. -/
theorem addOneDiff_smul (c : ℝ) (F : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff (c • F) x μ = c • addOneDiff F x μ := by
  simp only [addOneDiff_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Constant-multiplication homogeneity of `addOneDiff`. -/
theorem addOneDiff_const_mul (c : ℝ) (F : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ c * F ν) x μ = c * addOneDiff F x μ := by simp only [addOneDiff_apply]; ring

/-- **Discrete product rule** for `addOneDiff`:
`D_x (F * G)(μ) = D_x F(μ) * G(μ) + F(μ) * D_x G(μ) + D_x F(μ) * D_x G(μ)`. -/
theorem addOneDiff_mul (F G : Measure X → ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ F ν * G ν) x μ =
      addOneDiff F x μ * G μ + F μ * addOneDiff G x μ + addOneDiff F x μ * addOneDiff G x μ := by
  simp only [addOneDiff_apply]; ring

/-- Joint Giry measurability of `(x, μ) ↦ addOneDiff F x μ` for measurable `F : Measure X → ℝ`. -/
@[fun_prop] theorem _root_.Measurable.addOneDiff {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable fun p : X × Measure X ↦ addOneDiff F p.1 p.2 :=
  (hF.comp Measure.measurable_add_dirac).sub (hF.comp measurable_snd)

/-- The **second-order add-one difference operator** `D²_{x, y} F(μ) := D_y (D_x F)(μ)`. -/
def addTwoDiff (F : Measure X → ℝ) (x y : X) (μ : Measure X) : ℝ := addOneDiff (addOneDiff F x) y μ

/-- Definitional expansion of `addTwoDiff` via iterated `addOneDiff`. -/
lemma addTwoDiff_def (F : Measure X → ℝ) :
    addTwoDiff F = fun x y μ ↦ addOneDiff (addOneDiff F x) y μ := (rfl)

/-- Pointwise evaluation of the second-order add-one difference operator `addTwoDiff`. -/
@[simp, grind =] theorem addTwoDiff_apply (F : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff F x y μ = addOneDiff (addOneDiff F x) y μ := (rfl)

/-- Four-term inclusion-exclusion expansion of `addTwoDiff`. -/
theorem addTwoDiff_eq (F : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff F x y μ = F (μ + Measure.dirac x + Measure.dirac y) - F (μ + Measure.dirac x) -
      F (μ + Measure.dirac y) + F μ := by
  simp only [addTwoDiff_apply, addOneDiff_apply, add_right_comm μ (Measure.dirac y)]; ring

/-- Symmetry of `addTwoDiff` in the inserted locations `x, y`. -/
theorem addTwoDiff_comm (F : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff F x y μ = addTwoDiff F y x μ := by
  rw [addTwoDiff_eq, addTwoDiff_eq, add_right_comm μ (Measure.dirac x) (Measure.dirac y)]; ring

/-- Constant functionals have zero second-order add-one difference. -/
theorem addTwoDiff_const (c : ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff (fun _ ↦ c) x y μ = 0 := by simp [addTwoDiff_apply]

/-- The zero functional has zero second-order add-one difference. -/
theorem addTwoDiff_zero (x y : X) (μ : Measure X) :
    addTwoDiff (0 : Measure X → ℝ) x y μ = 0 := by simp [addTwoDiff_apply]

/-- Additivity of `addTwoDiff` in the functional `F`. -/
theorem addTwoDiff_add (F G : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff (fun ν ↦ F ν + G ν) x y μ = addTwoDiff F x y μ + addTwoDiff G x y μ := by
  simp only [addTwoDiff_eq]; ring

/-- Negation covariance of `addTwoDiff`. -/
theorem addTwoDiff_neg (F : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff (fun ν ↦ -F ν) x y μ = -addTwoDiff F x y μ := by simp only [addTwoDiff_eq]; ring

/-- Subtraction linearity of `addTwoDiff`. -/
theorem addTwoDiff_sub (F G : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff (fun ν ↦ F ν - G ν) x y μ = addTwoDiff F x y μ - addTwoDiff G x y μ := by
  simp only [addTwoDiff_eq]; ring

/-- Scalar homogeneity of `addTwoDiff`. -/
theorem addTwoDiff_smul (c : ℝ) (F : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff (c • F) x y μ = c • addTwoDiff F x y μ := by
  simp only [addTwoDiff_eq, Pi.smul_apply, smul_eq_mul]; ring

/-- Constant-multiplication homogeneity of `addTwoDiff`. -/
theorem addTwoDiff_const_mul (c : ℝ) (F : Measure X → ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff (fun ν ↦ c * F ν) x y μ = c * addTwoDiff F x y μ := by
  simp only [addTwoDiff_eq]; ring

/-- Joint Giry measurability of `(x, y, μ) ↦ addTwoDiff F x y μ` for measurable `F`. -/
@[fun_prop] theorem _root_.Measurable.addTwoDiff {F : Measure X → ℝ} (hF : Measurable F) :
    Measurable fun q : X × X × Measure X ↦ addTwoDiff F q.1 q.2.1 q.2.2 := by
  simp_rw [addTwoDiff_eq]
  have hm₁ : Measurable fun q : X × X × Measure X ↦ q.1 := measurable_fst
  have hm₂ : Measurable fun q : X × X × Measure X ↦ q.2.1 := measurable_fst.comp measurable_snd
  have hx := (measurable_snd.comp measurable_snd).add (Measure.measurable_dirac.comp hm₁)
  have hy := (measurable_snd.comp measurable_snd).add (Measure.measurable_dirac.comp hm₂)
  exact (((hF.comp (hx.add (Measure.measurable_dirac.comp hm₂))).sub (hF.comp hx)).sub
    (hF.comp hy)).add (hF.comp (measurable_snd.comp measurable_snd))

/-- On any configuration `μ` where a measurable `g : X → ℝ` is integrable, `addOneDiff` of
`ν ↦ ∫ z, g z ∂ν` at `x` equals `g x` (without singleton-measurability assumptions on `X`). -/
theorem addOneDiff_integral {g : X → ℝ} (hg : Measurable g) (x : X) {μ : Measure X}
    (hμ : Integrable g μ) : addOneDiff (fun ν ↦ ∫ z, g z ∂ν) x μ = g x := by
  rw [addOneDiff_apply, integral_add_measure hμ (integrable_dirac' hg.stronglyMeasurable
    eNorm_lt_top), integral_dirac' g x hg.stronglyMeasurable, add_sub_cancel_left]

/-- On any configuration `μ` where a measurable `g : X → ℝ` is integrable, `addTwoDiff` of
`ν ↦ ∫ z, g z ∂ν` vanishes identically. -/
theorem addTwoDiff_integral {g : X → ℝ} (hg : Measurable g) (x y : X) {μ : Measure X}
    (hμ : Integrable g μ) : addTwoDiff (fun ν ↦ ∫ z, g z ∂ν) x y μ = 0 := by
  rw [addTwoDiff_apply, addOneDiff_apply,
    addOneDiff_integral hg x (hμ.add_measure (integrable_dirac' hg.stronglyMeasurable
      eNorm_lt_top)),
    addOneDiff_integral hg x hμ, sub_self]

/-- Evaluation of `addOneDiff` on canonical `ProbabilityTheory.shotNoise id h` at location `y`. -/
theorem addOneDiff_shotNoise {h : X → Y → ℝ} {y : Y} (hh : Measurable fun z ↦ h z y)
    (x : X) {μ : Measure X} (hμ : Integrable (fun z ↦ h z y) μ) :
    addOneDiff (fun ν ↦ shotNoise id h ν y) x μ = h x y := by
  simpa only [shotNoise_def, id_eq] using addOneDiff_integral hh x hμ

/-- Evaluation of `addTwoDiff` on canonical `ProbabilityTheory.shotNoise id h`. -/
theorem addTwoDiff_shotNoise {h : X → Y → ℝ} {y : Y} (hh : Measurable fun z ↦ h z y)
    (x₁ x₂ : X) {μ : Measure X} (hμ : Integrable (fun z ↦ h z y) μ) :
    addTwoDiff (fun ν ↦ shotNoise id h ν y) x₁ x₂ μ = 0 := by
  simpa only [shotNoise_def, id_eq] using addTwoDiff_integral hh x₁ x₂ hμ

/-- The compensated **Kabanov–Skorokhod Poisson divergence**
`δ(u)(μ) := ∫ x, u (x, μ) ∂μ - ∫ x, u (x, μ + δ_x) ∂Λ` relative to intensity `Λ`. -/
def poissonKabanovInt (Λ : Measure X) (u : X × Measure X → ℝ) (μ : Measure X) : ℝ :=
  (∫ x, u (x, μ) ∂μ) - ∫ x, u (x, μ + Measure.dirac x) ∂Λ

/-- Definitional expansion of `poissonKabanovInt`. -/
lemma poissonKabanovInt_def (Λ : Measure X) (u : X × Measure X → ℝ) :
    poissonKabanovInt Λ u = fun μ ↦ (∫ x, u (x, μ) ∂μ) - ∫ x, u (x, μ + Measure.dirac x) ∂Λ :=
  (rfl)

/-- Pointwise evaluation of the compensated Kabanov–Skorokhod divergence `poissonKabanovInt`. -/
@[simp, grind =] theorem poissonKabanovInt_apply (Λ : Measure X) (u : X × Measure X → ℝ)
    (μ : Measure X) :
    poissonKabanovInt Λ u μ = (∫ x, u (x, μ) ∂μ) - ∫ x, u (x, μ + Measure.dirac x) ∂Λ := (rfl)

/-- The compensated Kabanov–Skorokhod divergence of the zero integrand vanishes. -/
theorem poissonKabanovInt_zero (Λ : Measure X) (μ : Measure X) :
    poissonKabanovInt Λ 0 μ = 0 := by simp [poissonKabanovInt_apply]

end AddOneDifference
end MeasureTheory

namespace TauCeti.Probability

/-! ### Signed Bochner Mecke Identity and Mecke–Kabanov Integration by Parts -/

section KabanovMecke

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma aemeasurable_lintegral_mecke_lhs [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun ω ↦ ∫⁻ x, u (x, N ω) ∂N ω) P := by
  let B := disjointed (spanningSets Λ)
  have hB : ∀ n, MeasurableSet (B n) := MeasurableSet.disjointed (measurableSet_spanningSets Λ)
  let Ψ : Measure X → ℝ≥0∞ := fun ν ↦ ∑' n, {p : Unit × Measure X | p.2 (B n) < ∞}.indicator
    (fun p ↦ ∫⁻ x in B n, u (x, p.2) ∂p.2) ((), ν)
  have hΨ : Measurable Ψ := Measurable.tsum fun n ↦
    (Measure.measurable_indicator_lt_top_setLIntegral_param (α := Unit) (hB n)
      (hu.comp measurable_snd)).comp ((measurable_const (a := ())).prodMk measurable_id)
  have hae : ∀ᵐ ω ∂P, ∀ n, N ω (B n) < ∞ := ae_all_iff.mpr fun n ↦ hp.ae_lt_top (hB n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))
  refine (hΨ.comp hp.measurable).aemeasurable.congr (hae.mono fun ω hω ↦ ?_)
  dsimp only [Ψ, Function.comp_apply]
  have hind (n : ℕ) : {p : Unit × Measure X | p.2 (B n) < ∞}.indicator
      (fun p ↦ ∫⁻ x in B n, u (x, p.2) ∂p.2) ((), N ω) = ∫⁻ x in B n, u (x, N ω) ∂N ω :=
    indicator_of_mem (hω n) _
  simp_rw [hind]
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _) hB,
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

/-- **Signed Bochner Slivnyak–Mecke identity.** For a Poisson random measure `N` with sigma-finite
intensity `Λ` and jointly measurable `u : X × Measure X → ℝ` with `(x, ω) ↦ u (x, N ω + δ_x)`
integrable on `Λ.prod P`, `u (·, N ω)` is a.s. `N ω`-integrable, `ω ↦ ∫ x, u (x, N ω) ∂N ω` is
`P`-integrable, and its expectation equals `∫ x, ∫ ω, u (x, N ω + δ_x) ∂P ∂Λ`. -/
theorem IsPoissonRandomMeasure.integral_mecke [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ} (hu : Measurable u)
    (hint : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    (∀ᵐ ω ∂P, Integrable (fun x ↦ u (x, N ω)) (N ω)) ∧
      Integrable (fun ω ↦ ∫ x, u (x, N ω) ∂N ω) P ∧
      ∫ ω, ∫ x, u (x, N ω) ∂N ω ∂P = ∫ x, ∫ ω, u (x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  have hpart {v : X × Measure X → ℝ} (hv : Measurable v) (hv0 : ∀ q, 0 ≤ v q)
      (hvi : Integrable (fun p : X × Ω ↦ v (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
      (∀ᵐ ω ∂P, Integrable (fun x ↦ v (x, N ω)) (N ω)) ∧
        Integrable (fun ω ↦ ∫ x, v (x, N ω) ∂N ω) P ∧
        ∫ ω, ∫ x, v (x, N ω) ∂N ω ∂P = ∫ x, ∫ ω, v (x, N ω + Measure.dirac x) ∂P ∂Λ := by
    have hmecke := hp.lintegral_mecke hv.ennreal_ofReal
    have hen (q : X × Measure X) : ENNReal.ofReal (v q) = ‖v q‖ₑ := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hv0 q)]
    have hprod_eq : (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (v (x, N ω + Measure.dirac x)) ∂P ∂Λ) =
        ∫⁻ p, ENNReal.ofReal (v (p.1, N p.2 + Measure.dirac p.1)) ∂(Λ.prod P) :=
      (lintegral_prod _ (hv.ennreal_ofReal.comp (measurable_fst.prodMk
        ((hp.measurable.comp measurable_snd).add
          (Measure.measurable_dirac.comp measurable_fst)))).aemeasurable).symm
    have hlhs_lt : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (v (x, N ω)) ∂N ω ∂P < ∞ :=
      hmecke.trans_lt (hprod_eq ▸ by simpa only [hasFiniteIntegral_def, hen] using hvi.2)
    have hL_aem := aemeasurable_lintegral_mecke_lhs hp hv.ennreal_ofReal
    have hL_fin := ae_lt_top' hL_aem hlhs_lt.ne
    have h_toReal : (fun ω ↦ ∫ x, v (x, N ω) ∂N ω) =ᵐ[P]
        fun ω ↦ (∫⁻ x, ENNReal.ofReal (v (x, N ω)) ∂N ω).toReal :=
      ae_of_all _ fun ω ↦ integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hv0 _)
        (hv.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    refine ⟨hL_fin.mono fun ω hω ↦
      ⟨(hv.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      by simpa only [hasFiniteIntegral_def, hen] using hω⟩,
      (integrable_toReal_of_lintegral_ne_top hL_aem hlhs_lt.ne).congr h_toReal.symm, ?_⟩
    rw [integral_congr_ae h_toReal, integral_toReal hL_aem hL_fin, hmecke, hprod_eq,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hv0 _) hvi.1, integral_prod _ hvi]
  let uPos : X × Measure X → ℝ := fun q ↦ max (u q) 0
  let uNeg : X × Measure X → ℝ := fun q ↦ max (-u q) 0
  have hiP : Integrable (fun p : X × Ω ↦ uPos (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    hint.pos_part
  have hiN : Integrable (fun p : X × Ω ↦ uNeg (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    hint.neg_part
  obtain ⟨haeP, hintP, heqP⟩ :=
    hpart (v := uPos) (hu.max measurable_const) (fun _ ↦ le_max_right _ _) hiP
  obtain ⟨haeN, hintN, heqN⟩ :=
    hpart (v := uNeg) ((measurable_neg.comp hu).max measurable_const) (fun _ ↦ le_max_right _ _) hiN
  have hdecomp (q : X × Measure X) : uPos q - uNeg q = u q := max_zero_sub_max_neg_zero_eq_self _
  have hae_sub : (fun ω ↦ ∫ x, u (x, N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ (∫ x, uPos (x, N ω) ∂N ω) - ∫ x, uNeg (x, N ω) ∂N ω :=
    haeP.mp (haeN.mono fun ω h2 h1 ↦ by
      dsimp only; rw [← integral_sub h1 h2]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ (hdecomp _).symm))
  refine ⟨haeP.mp (haeN.mono fun ω h2 h1 ↦ (h1.sub h2).congr (ae_of_all _ fun _ ↦ hdecomp _)),
    (hintP.sub hintN).congr hae_sub.symm, ?_⟩
  rw [integral_congr_ae hae_sub, integral_sub hintP hintN, heqP, heqN,
    ← integral_prod _ hiP, ← integral_prod _ hiN, ← integral_sub hiP hiN, ← integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ hdecomp _)

/-- Under `(Λ.prod P)`-integrability of `(x, ω) ↦ u (x, N ω + δ_x)`, the compensated
Kabanov–Skorokhod integral `ω ↦ poissonKabanovInt Λ u (N ω)` is `P`-integrable. -/
theorem IsPoissonRandomMeasure.integrable_poissonKabanovInt [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ} (hu : Measurable u)
    (hint : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    Integrable (fun ω ↦ poissonKabanovInt Λ u (N ω)) P := by
  let := hp.isProbabilityMeasure; exact (hp.integral_mecke hu hint).2.1.sub hint.integral_prod_right

/-- The compensated Kabanov–Skorokhod integral `poissonKabanovInt Λ u (N ω)` has zero mean. -/
theorem IsPoissonRandomMeasure.integral_poissonKabanovInt_eq_zero [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {u : X × Measure X → ℝ} (hu : Measurable u)
    (hint : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    ∫ ω, poissonKabanovInt Λ u (N ω) ∂P = 0 := by
  let := hp.isProbabilityMeasure; have hm := hp.integral_mecke hu hint
  simp_rw [poissonKabanovInt_apply]
  rw [integral_sub hm.2.1 hint.integral_prod_right, hm.2.2,
    ← integral_prod _ hint, integral_prod_symm _ hint, sub_self]

/-- **Mecke–Kabanov integration-by-parts duality.** Under product integrability of `u`,
`F(N + δ_x) * u(x, N + δ_x)`, and `F(N) * u(x, N + δ_x)` on `Λ.prod P`:
`∫ ω, F (N ω) * poissonKabanovInt Λ u (N ω) ∂P =
  ∫ x, ∫ ω, addOneDiff F x (N ω) * u (x, N ω + δ_x) ∂P ∂Λ`. -/
theorem IsPoissonRandomMeasure.integral_mul_poissonKabanovInt [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    {u : X × Measure X → ℝ} (hu : Measurable u)
    (hu_int : Integrable (fun p : X × Ω ↦ u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hFu_add : Integrable (fun p : X × Ω ↦
      F (N p.2 + Measure.dirac p.1) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P))
    (hFu : Integrable (fun p : X × Ω ↦
      F (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P)) :
    Integrable (fun ω ↦ F (N ω) * poissonKabanovInt Λ u (N ω)) P ∧
      ∫ ω, F (N ω) * poissonKabanovInt Λ u (N ω) ∂P =
        ∫ x, ∫ ω, addOneDiff F x (N ω) * u (x, N ω + Measure.dirac x) ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  have hm_Fu := hp.integral_mecke (u := fun q ↦ F q.2 * u q) ((hF.comp measurable_snd).mul hu)
    hFu_add
  obtain ⟨hae_u, _, _⟩ := hp.integral_mecke hu hu_int
  have hae_term1 : (fun ω ↦ F (N ω) * ∫ x, u (x, N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ ∫ x, F (N ω) * u (x, N ω) ∂N ω :=
    hae_u.mono fun ω _ ↦ (integral_const_mul (F (N ω)) _).symm
  have hae_term2 : (fun ω ↦ F (N ω) * ∫ x, u (x, N ω + Measure.dirac x) ∂Λ) =ᵐ[P]
      fun ω ↦ ∫ x, F (N ω) * u (x, N ω + Measure.dirac x) ∂Λ :=
    ae_of_all _ fun ω ↦ (integral_const_mul (F (N ω)) _).symm
  have hint_term1 := hm_Fu.2.1.congr hae_term1.symm
  have hint_term2 := hFu.integral_prod_right.congr hae_term2.symm
  have hprod_eq (ω : Ω) : F (N ω) * poissonKabanovInt Λ u (N ω) =
      F (N ω) * (∫ x, u (x, N ω) ∂N ω) - F (N ω) * ∫ x, u (x, N ω + Measure.dirac x) ∂Λ := by
    simp only [poissonKabanovInt_apply]; ring
  refine ⟨(hint_term1.sub hint_term2).congr (ae_of_all _ fun ω ↦ (hprod_eq ω).symm), ?_⟩
  have hdiff_int : Integrable (fun p : X × Ω ↦
      addOneDiff F p.1 (N p.2) * u (p.1, N p.2 + Measure.dirac p.1)) (Λ.prod P) :=
    (hFu_add.sub hFu).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, addOneDiff_apply]; ring)
  rw [integral_congr_ae (ae_of_all _ hprod_eq), integral_sub hint_term1 hint_term2,
    integral_congr_ae hae_term1, hm_Fu.2.2, integral_congr_ae hae_term2,
    ← integral_prod_symm _ hFu, ← integral_prod _ hFu_add, ← integral_sub hFu_add hFu,
    ← integral_prod _ hdiff_int]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [addOneDiff_apply]; ring)

end KabanovMecke

/-! ### Last–Penrose `L²`-Poincaré Inequality and Chaos Witnesses -/

section Poincare

private lemma ofReal_sq_eq_enorm_sq (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := by
  rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg a)]

private lemma memLp_two_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} {C : ℝ} (hg : Measurable g) (hgb : ∀ ω, |g ω| ≤ C) :
    MemLp g 2 μ :=
  MemLp.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb ω)

private lemma evariance_eq_of_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : Ω → Ω'} (hT : MeasurePreserving T μ ν) {g : Ω' → ℝ} {C : ℝ} (hg : Measurable g)
    (hgb : ∀ y, |g y| ≤ C) : evariance (fun ω ↦ g (T ω)) μ = evariance g ν := by
  change evariance (g ∘ T) μ = evariance g ν
  rw [← (memLp_two_of_abs_le (hg.comp hT.measurable) fun _ ↦ hgb _).ofReal_variance_eq,
    ← (memLp_two_of_abs_le hg hgb).ofReal_variance_eq]
  exact congrArg ENNReal.ofReal (hT.variance_fun_comp hg.aemeasurable)

private lemma measurable_enorm_addOneDiff_sq {X : Type*} [MeasurableSpace X]
    {F : Measure X → ℝ} (hF : Measurable F) (x : X) :
    Measurable fun ν : Measure X ↦ ‖addOneDiff F x ν‖ₑ ^ 2 :=
  (((Measurable.addOneDiff hF).comp (measurable_const.prodMk measurable_id)).eNorm).pow_const 2

private lemma evariance_le_lintegral_enorm_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {C : ℝ}
    (hg : Measurable g) (hgb : ∀ ω, |g ω| ≤ C) (c : ℝ) :
    evariance g μ ≤ ∫⁻ ω, ‖g ω - c‖ₑ ^ 2 ∂μ := by
  have hg_mem := memLp_two_of_abs_le (μ := μ) hg hgb
  rw [← hg_mem.ofReal_variance_eq, ← variance_sub_const hg.aestronglyMeasurable c]
  refine (ENNReal.ofReal_le_ofReal
    (variance_le_expectation_sq (hg.sub measurable_const).aestronglyMeasurable)).trans_eq ?_
  change ENNReal.ofReal (∫ ω, (g ω - c) ^ 2 ∂μ) = _
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ (g ω - c) ^ 2)
    (hg_mem.sub (memLp_const c)).integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun _ ↦ ofReal_sq_eq_enorm_sq _

private lemma lintegral_enorm_sub_sq_finitePoissonLaw_le {X : Type*} [MeasurableSpace X]
    (s : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q]
    {F : Measure X → ℝ} (hF : Measurable F) {C : ℝ} (hFB : ∀ ν, |F ν| ≤ C) (η : Measure X) :
    ∫⁻ ν, ‖F (η + ν) - F η‖ₑ ^ 2 ∂finitePoissonLaw s Q ≤
      ENNReal.ofReal (Real.exp (-(s : ℝ)) * (s : ℝ)) * (∫⁻ x, ‖addOneDiff F x η‖ₑ ^ 2 ∂Q) +
        ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2) := by
  rw [lintegral_finitePoissonLaw s Q (g := fun ν ↦ ‖F (η + ν) - F η‖ₑ ^ 2)
    ((((hF.comp (measurable_const.add measurable_id)).sub measurable_const).eNorm).pow_const 2)]
  let a : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ z : ℕ → X,
    ‖F (η + ∑ j ∈ Finset.range k, Measure.dirac (z j)) - F η‖ₑ ^ 2
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  change ∫⁻ k, a k ∂poissonMeasure s ≤ _
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = ∫⁻ x, ‖addOneDiff F x η‖ₑ ^ 2 ∂Q := by
    dsimp only [a]; simp_rw [Finset.range_one, Finset.sum_singleton]
    simpa only [addOneDiff_apply, Function.comp_def, Function.eval, id_eq] using
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).lintegral_comp
        ((((Measurable.addOneDiff hF).comp (measurable_id.prodMk measurable_const)).eNorm).pow_const
          2)
  have ha_ge2 (k : ℕ) : a k ≤ ENNReal.ofReal (4 * C ^ 2) := by
    refine (lintegral_mono fun z ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    have habs : |F (η + ∑ j ∈ Finset.range k, Measure.dirac (z j)) - F η| ≤ 2 * C := by
      linarith [abs_sub (F (η + ∑ j ∈ Finset.range k, Measure.dirac (z j))) (F η),
        hFB (η + ∑ j ∈ Finset.range k, Measure.dirac (z j)), hFB η]
    rw [← ofReal_sq_eq_enorm_sq, ← sq_abs]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring))
  have hsplit : ∫⁻ k, a k ∂poissonMeasure s =
      a 1 * poissonMeasure s {1} + ∫⁻ k in Ici 2, a k ∂poissonMeasure s := by
    rw [← lintegral_singleton, ← lintegral_union measurableSet_Ici (by simp),
      ← lintegral_indicator ((measurableSet_singleton 1).union measurableSet_Ici)]
    exact lintegral_congr fun k ↦ by rcases k with _ | _ | k <;> simp [ha0]
  rw [hsplit, ha1, poissonMeasure_singleton, mul_comm]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  refine add_le_add le_rfl ?_
  calc ∫⁻ k in Ici 2, a k ∂poissonMeasure s
      ≤ ∫⁻ _ in Ici 2, ENNReal.ofReal (4 * C ^ 2) ∂poissonMeasure s :=
        setLIntegral_mono Measurable.of_discrete fun k _ ↦ ha_ge2 k
    _ = ENNReal.ofReal (4 * C ^ 2) * ENNReal.ofReal ((poissonMeasure s).real (Ici 2)) := by
        rw [setLIntegral_const, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (4 * C ^ 2) * ENNReal.ofReal ((s : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal (poissonMeasure_real_Ici_two_le s)) bot_le
    _ = ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma evariance_poissonLaw_step {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [IsFiniteMeasure Λ] [NeZero Λ]
    {F : Measure X → ℝ} (hF : Measurable F) {C : ℝ} (hFB : ∀ ν, |F ν| ≤ C) {n : ℕ} (hn : 0 < n) :
    evariance F Λ.poissonLaw ≤
      (∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂Λ.poissonLaw ∂Λ) +
        ENNReal.ofReal (2 * C ^ 2 * ((Λ univ).toNNReal : ℝ) ^ 2 / n) := by
  let r : ℝ≥0 := (Λ univ).toNNReal
  let Q : Measure X := (Λ univ)⁻¹ • Λ
  have hΛ_eq : (r : ℝ≥0∞) • Q = Λ := by
    dsimp only [r, Q]; rw [ENNReal.coe_toNNReal (measure_ne_top Λ univ), smul_smul,
      ENNReal.mul_inv_cancel (NeZero.ne (Λ univ)) (measure_ne_top Λ univ), one_smul]
  let s : ℝ≥0 := r / n
  let μ : Fin n → Measure (Measure X) := fun _ ↦ finitePoissonLaw s Q
  let P_n : Measure (Fin n → Measure X) := Measure.pi μ
  let S_n : (Fin n → Measure X) → Measure X := fun m ↦ ∑ i, m i
  have hS_meas : Measurable S_n := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hns : (n : ℝ≥0∞) * (s : ℝ≥0∞) = (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    exact congrArg ENNReal.ofNNReal (mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hn.ne'))
  have hmp_Sn : MeasurePreserving S_n P_n Λ.poissonLaw := by
    have hsum_int : (∑ _i ∈ (Finset.univ : Finset (Fin n)), (s : ℝ≥0∞) • Q) = Λ := by
      ext A _; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_apply, smul_eq_mul, nsmul_eq_mul, ← mul_assoc]
      rw [hns, ← smul_eq_mul, ← smul_apply, hΛ_eq]
    have hp : IsPoissonRandomMeasure P_n S_n Λ := hsum_int ▸
      isPoissonRandomMeasure_finsetSum (s := Finset.univ) (fun i _ ↦
        (isPoissonRandomMeasure_finitePoissonLaw s Q).of_identDistrib (measurable_pi_apply i)
          ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, by
            simpa only [Measure.map_id] using (measurePreserving_eval μ i).map_eq.symm⟩)
        ((iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).precomp Subtype.val_injective)
    exact ⟨hS_meas, hp.map_eq_poissonLaw⟩
  have hF_mem : MemLp (fun m ↦ F (S_n m)) 2 P_n :=
    memLp_two_of_abs_le (hF.comp hS_meas) (fun _ ↦ hFB _)
  have hSn_upd (i : Fin n) (m : Fin n → Measure X) (ν : Measure X) :
      S_n (Function.update m i ν) = (∑ j ∈ Finset.univ.erase i, m j) + ν := by
    dsimp only [S_n]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
    exact congrArg (· + ν) (Finset.sum_congr rfl fun j hj ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hj) ν m)
  let H : Measure X → ℝ≥0∞ := fun η ↦ ∫⁻ x, ‖addOneDiff F x η‖ₑ ^ 2 ∂Q
  have hH_meas : Measurable H := Measurable.lintegral_prod_right'
    (((Measurable.addOneDiff hF).comp measurable_swap).eNorm.pow_const 2)
  have hH_exp : ∫⁻ ν, H ν ∂Λ.poissonLaw =
      (r : ℝ≥0∞)⁻¹ * ∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂Λ.poissonLaw ∂Λ := by
    rw [lintegral_lintegral_swap
      (((Measurable.addOneDiff hF).comp measurable_swap).eNorm.pow_const 2).aemeasurable]
    dsimp only [Q, r]
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top Λ univ)]
  have hexp_bound (i : Fin n) :
      ENNReal.ofReal (Real.exp (-(s : ℝ))) * (∫⁻ m, H (∑ j ∈ Finset.univ.erase i, m j) ∂P_n) ≤
        ∫⁻ ν, H ν ∂Λ.poissonLaw := by
    have h_pt (m : Fin n → Measure X) :
        ENNReal.ofReal (Real.exp (-(s : ℝ))) * H (∑ j ∈ Finset.univ.erase i, m j) ≤
          ∫⁻ ν, H (S_n (Function.update m i ν)) ∂μ i := by
      let η := ∑ j ∈ Finset.univ.erase i, m j
      simp_rw [hSn_upd i m]; dsimp only [μ]
      rw [lintegral_finitePoissonLaw s Q (g := fun ν ↦ H (η + ν))
        (hH_meas.comp (measurable_const.add measurable_id))]
      let b : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ z : ℕ → X,
        H (η + ∑ j ∈ Finset.range k, Measure.dirac (z j)) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
      calc ENNReal.ofReal (Real.exp (-(s : ℝ))) * H η
          = b 0 * poissonMeasure s {0} := by simp [b, poissonMeasure_singleton, mul_comm]
        _ = ∫⁻ k in {0}, b k ∂poissonMeasure s := (lintegral_singleton b 0).symm
        _ ≤ ∫⁻ k, b k ∂poissonMeasure s := setLIntegral_le_lintegral {0} b
    calc ENNReal.ofReal (Real.exp (-(s : ℝ))) * (∫⁻ m, H (∑ j ∈ Finset.univ.erase i, m j) ∂P_n)
        = ∫⁻ m, ENNReal.ofReal (Real.exp (-(s : ℝ))) * H (∑ j ∈ Finset.univ.erase i, m j) ∂P_n :=
          (lintegral_const_mul _ (hH_meas.comp
            (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))).symm
      _ ≤ ∫⁻ m, ∫⁻ ν, H (S_n (Function.update m i ν)) ∂μ i ∂P_n := lintegral_mono h_pt
      _ = ∫⁻ m, H (S_n m) ∂P_n := TauCeti.lintegral_pi_update μ (hH_meas.comp hS_meas) i
      _ = ∫⁻ ν, H ν ∂Λ.poissonLaw := hmp_Sn.lintegral_comp hH_meas
  rw [← evariance_eq_of_measurePreserving hmp_Sn hF hFB]
  refine (efronStein μ (hF.comp hS_meas) hF_mem).trans ?_
  have hterm (i : Fin n) :
      (∫⁻ m, evariance (fun ν ↦ F (S_n (Function.update m i ν))) (μ i) ∂P_n) ≤
        (s : ℝ≥0∞) * (∫⁻ ν, H ν ∂Λ.poissonLaw) + ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2) := by
    have hm_erase : Measurable fun m : Fin n → Measure X ↦ H (∑ j ∈ Finset.univ.erase i, m j) :=
      hH_meas.comp (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    calc ∫⁻ m, evariance (fun ν ↦ F (S_n (Function.update m i ν))) (μ i) ∂P_n
        ≤ ∫⁻ m, (ENNReal.ofReal (Real.exp (-(s : ℝ)) * (s : ℝ)) *
              H (∑ j ∈ Finset.univ.erase i, m j) +
            ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2)) ∂P_n := lintegral_mono fun m ↦ by
          simp_rw [hSn_upd i m]
          exact (evariance_le_lintegral_enorm_sub_sq
            (hF.comp (measurable_const.add measurable_id)) (fun _ ↦ hFB _) _).trans
            (lintegral_enorm_sub_sq_finitePoissonLaw_le s Q hF hFB _)
      _ = (s : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(s : ℝ))) *
            (∫⁻ m, H (∑ j ∈ Finset.univ.erase i, m j) ∂P_n)) +
          ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm_erase,
            lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (Real.exp_nonneg _),
            ENNReal.ofReal_coe_nnreal]; ac_rfl
      _ ≤ (s : ℝ≥0∞) * (∫⁻ ν, H ν ∂Λ.poissonLaw) + ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hexp_bound i) bot_le) le_rfl
  calc ∑ i : Fin n, ∫⁻ m, evariance (fun ν ↦ F (S_n (Function.update m i ν))) (μ i) ∂P_n
      ≤ ∑ _i : Fin n, ((s : ℝ≥0∞) * (∫⁻ ν, H ν ∂Λ.poissonLaw) +
          ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ≥0∞) * ((s : ℝ≥0∞) * (∫⁻ ν, H ν ∂Λ.poissonLaw)) +
        (n : ℝ≥0∞) * ENNReal.ofReal (2 * C ^ 2 * (s : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    _ = (∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂Λ.poissonLaw ∂Λ) +
        ENNReal.ofReal (2 * C ^ 2 * (r : ℝ) ^ 2 / n) := by
        have hr0 : (r : ℝ≥0∞) ≠ 0 := by
          dsimp only [r]; rw [ENNReal.coe_toNNReal (measure_ne_top Λ univ)]; exact NeZero.ne _
        rw [← mul_assoc, hns, hH_exp, ← mul_assoc,
          ENNReal.mul_inv_cancel hr0 ENNReal.coe_ne_top, one_mul]
        congr 1; rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; dsimp only [s]; push_cast
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp

private theorem evariance_poissonLaw_le_of_bdd_finite {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [IsFiniteMeasure Λ]
    {F : Measure X → ℝ} (hF : Measurable F) {C : ℝ} (hFB : ∀ ν, |F ν| ≤ C) :
    evariance F Λ.poissonLaw ≤ ∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂Λ.poissonLaw ∂Λ := by
  by_cases hΛ0 : Λ = 0
  · subst hΛ0
    rw [Measure.poissonLaw_zero, evariance, integral_dirac' F 0 hF.stronglyMeasurable,
      lintegral_dirac' (0 : Measure X) (f := fun ν ↦ ‖F ν - F 0‖ₑ ^ 2)
        (((hF.sub measurable_const).eNorm).pow_const 2)]; simp
  · let : NeZero Λ := ⟨hΛ0⟩
    let r : ℝ≥0 := (Λ univ).toNNReal
    let RHS := ∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂Λ.poissonLaw ∂Λ
    by_cases hRHS : RHS = ∞
    · change evariance F Λ.poissonLaw ≤ RHS; rw [hRHS]; exact le_top
    · have hF_law_mem := memLp_two_of_abs_le (μ := Λ.poissonLaw) hF hFB
      have hreal (n : ℕ) :
          Var[F; Λ.poissonLaw] ≤ RHS.toReal + 2 * C ^ 2 * (r : ℝ) ^ 2 / (n + 1 : ℕ) := by
        have h1 : evariance F Λ.poissonLaw ≤
            RHS + ENNReal.ofReal (2 * C ^ 2 * (r : ℝ) ^ 2 / (n + 1 : ℕ)) :=
          evariance_poissonLaw_step Λ hF hFB (Nat.succ_pos n)
        have hpos : 0 ≤ 2 * C ^ 2 * (r : ℝ) ^ 2 / (n + 1 : ℕ) := by positivity
        rw [← hF_law_mem.ofReal_variance_eq, ← ENNReal.ofReal_toReal hRHS,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hpos] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hpos)).mp h1
      change evariance F Λ.poissonLaw ≤ RHS
      rw [← hF_law_mem.ofReal_variance_eq, ← ENNReal.ofReal_toReal hRHS]
      exact ENNReal.ofReal_le_ofReal (ge_of_tendsto' (by
        simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := RHS.toReal)).add
          ((tendsto_const_div_atTop_nhds_zero_nat (2 * C ^ 2 * (r : ℝ) ^ 2)).comp
            (tendsto_add_atTop_nat 1))) hreal)

private def restrictFiltration {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    Filtration ℕ (inferInstance : MeasurableSpace (Measure X)) where
  seq n := MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict (spanningSets Λ n)) inferInstance
  mono' i j hij := by
    have hcomp : (fun μ : Measure X ↦ μ.restrict (spanningSets Λ i)) =
        (fun μ ↦ μ.restrict (spanningSets Λ i)) ∘ (fun μ ↦ μ.restrict (spanningSets Λ j)) :=
      funext fun _ ↦ (Measure.restrict_restrict_of_subset (monotone_spanningSets Λ hij)).symm
    change MeasurableSpace.comap (fun μ : Measure X ↦ μ.restrict (spanningSets Λ i))
      inferInstance ≤ _
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measure.measurable_restrict (measurableSet_spanningSets Λ i)).comap_le
  le' n := (Measure.measurable_restrict (measurableSet_spanningSets Λ n)).comap_le

private lemma iSup_restrictFiltration_eq {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    (⨆ n, restrictFiltration Λ n) = (inferInstance : MeasurableSpace (Measure X)) := by
  refine le_antisymm (iSup_le (restrictFiltration Λ).le) ?_
  change (⨆ s, ⨆ (_ : MeasurableSet s),
    MeasurableSpace.comap (fun μ : Measure X ↦ μ s) inferInstance) ≤ _
  refine iSup₂_le fun s hs ↦ Measurable.comap_le ?_
  refine ENNReal.measurable_of_tendsto
    (fun n ↦ (Measure.measurable_coe hs).comp
      (Measurable.of_comap_le (le_iSup (fun k ↦ restrictFiltration Λ k) n)))
    (tendsto_pi_nhds.mpr fun μ ↦ ?_)
  simp_rw [Function.comp_apply, Measure.restrict_apply hs]
  have hu : (⋃ n, s ∩ spanningSets Λ n) = s := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  simpa only [Function.comp_def, hu] using tendsto_measure_iUnion_atTop
    (μ := μ) (s := fun n ↦ s ∩ spanningSets Λ n)
    (fun _ _ hij ↦ inter_subset_inter_right s (monotone_spanningSets Λ hij))

private theorem evariance_poissonLaw_le_of_bdd {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : Measurable F) {C : ℝ} (hFB : ∀ ν, |F ν| ≤ C) :
    evariance F Λ.poissonLaw ≤ ∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂Λ.poissonLaw ∂Λ := by
  let P := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hF_mem : MemLp F 2 P := memLp_two_of_abs_le hF hFB
  let B := spanningSets Λ
  have hBM (n : ℕ) : MeasurableSet (B n) := measurableSet_spanningSets Λ n
  let g_bar (n : ℕ) (μ₁ : Measure X) : ℝ := ∫ μ₂, F (μ₁ + μ₂.restrict (B n)ᶜ) ∂P
  let G (n : ℕ) (μ : Measure X) : ℝ := g_bar n (μ.restrict (B n))
  have hg_bar_meas (n : ℕ) : Measurable (g_bar n) :=
    (hF.comp (measurable_fst.add ((Measure.measurable_restrict (hBM n).compl).comp
      measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hG_meas (n : ℕ) : Measurable (G n) :=
    (hg_bar_meas n).comp (Measure.measurable_restrict (hBM n))
  have hg_bar_bdd (n : ℕ) (μ₁ : Measure X) : |g_bar n μ₁| ≤ C := by
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (C := C)
      (f := fun μ₂ ↦ F (μ₁ + μ₂.restrict (B n)ᶜ)) (μ := P)
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hFB _)
  have hG_mem (n : ℕ) : MemLp (G n) 2 P := memLp_two_of_abs_le (hG_meas n) (fun _ ↦ hg_bar_bdd n _)
  have hce (n : ℕ) : P[F | restrictFiltration Λ n] =ᵐ[P] G n := by
    let r₁ : Measure X → Measure X := fun μ ↦ μ.restrict (B n)
    let r₂ : Measure X → Measure X := fun μ ↦ μ.restrict (B n)ᶜ
    have hind : Indep (MeasurableSpace.comap r₂ inferInstance) (restrictFiltration Λ n) P :=
      hp.indepFun_restrict (hBM n).compl (hBM n) disjoint_compl_left
    have hsum : (fun μ ↦ F (r₁ μ + r₂ μ)) = F :=
      funext fun _ ↦ congrArg F (Measure.restrict_add_restrict_compl (hBM n))
    have hc := condExp_comp_prodMk_ae_eq_integral_of_indep
      ((restrictFiltration Λ).le n) (comap_measurable r₁)
      (Measure.measurable_restrict (hBM n).compl) hind
      (f := fun p : Measure X × Measure X ↦ F (p.1 + p.2))
      (hF.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
      (hsum.symm ▸ hF_mem.integrable one_le_two)
    dsimp only at hc; rw [hsum] at hc
    filter_upwards [hc] with μ hμ
    rw [hμ, integral_map (Measure.measurable_restrict (hBM n).compl).aemeasurable
      (f := fun y ↦ F (r₁ μ + y))
      (hF.comp (measurable_const.add measurable_id)).aestronglyMeasurable]
  have hevar_G (n : ℕ) :
      evariance (G n) P ≤ ∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂P ∂Λ := by
    let Λ₁ : Measure X := Λ.restrict (B n)
    let : IsFiniteMeasure Λ₁ :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top Λ n⟩
    have hm₁ := Measure.measurable_restrict (X := X) (hBM n)
    have hm₂ := Measure.measurable_restrict (X := X) (hBM n).compl
    have hmp₁ : MeasurePreserving (fun μ : Measure X ↦ μ.restrict (B n)) P Λ₁.poissonLaw :=
      ⟨hm₁, (hp.restrict (hBM n)).map_eq_poissonLaw⟩
    have hmp_add : MeasurePreserving (fun p : Measure X × Measure X ↦ p.1 + p.2.restrict (B n)ᶜ)
        (Λ₁.poissonLaw.prod P) P := by
      have hprod : P.map (fun μ : Measure X ↦ (μ.restrict (B n), μ.restrict (B n)ᶜ)) =
          Λ₁.poissonLaw.prod (P.map fun μ ↦ μ.restrict (B n)ᶜ) := by
        have hind := hp.indepFun_restrict (hBM n) (hBM n).compl disjoint_compl_right
        rw [hind.map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable, hmp₁.map_eq]
      have hm_sum : Measurable fun p : Measure X × Measure X ↦ p.1 + p.2 :=
        measurable_fst.add measurable_snd
      refine MeasurePreserving.comp ⟨hm_sum, ?_⟩ ((MeasurePreserving.id _).prod ⟨hm₂, rfl⟩)
      rw [← hprod, Measure.map_map hm_sum (hm₁.prodMk hm₂)]
      have hid : ((fun p : Measure X × Measure X ↦ p.1 + p.2) ∘
          fun μ : Measure X ↦ (μ.restrict (B n), μ.restrict (B n)ᶜ)) = id :=
        funext fun _ ↦ Measure.restrict_add_restrict_compl (hBM n)
      rw [hid, Measure.map_id]
    have hint_prod : Integrable (fun p : Measure X × Measure X ↦ F (p.1 + p.2.restrict (B n)ᶜ))
        (Λ₁.poissonLaw.prod P) :=
      (integrable_const C).mono' (hF.comp hmp_add.measurable).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hFB _)
    have hm_swap : Measurable fun p : Measure X × X ↦
        ∫⁻ μ₁, ‖addOneDiff F p.2 (μ₁ + p.1.restrict (B n)ᶜ)‖ₑ ^ 2 ∂Λ₁.poissonLaw :=
      Measurable.lintegral_prod_right' ((((Measurable.addOneDiff hF).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.add
          (hm₂.comp (measurable_fst.comp measurable_fst))))).eNorm).pow_const 2)
    rw [evariance_eq_of_measurePreserving hmp₁ (hg_bar_meas n) (hg_bar_bdd n)]
    calc evariance (g_bar n) Λ₁.poissonLaw
        ≤ ∫⁻ μ₂, evariance (fun μ₁ ↦ F (μ₁ + μ₂.restrict (B n)ᶜ)) Λ₁.poissonLaw ∂P := by
          simpa only [measure_univ, one_mul] using hint_prod.evariance_integral_prod_le
      _ ≤ ∫⁻ μ₂, ∫⁻ x, ∫⁻ μ₁, ‖addOneDiff F x (μ₁ + μ₂.restrict (B n)ᶜ)‖ₑ ^ 2
            ∂Λ₁.poissonLaw ∂Λ₁ ∂P := by
          refine lintegral_mono fun μ₂ ↦ ?_
          have hsh := evariance_poissonLaw_le_of_bdd_finite Λ₁
            (F := fun ν ↦ F (ν + μ₂.restrict (B n)ᶜ))
            (hF.comp (measurable_id.add measurable_const))
            (fun μ₁ ↦ hFB (μ₁ + μ₂.restrict (B n)ᶜ))
          have hd (x : X) (μ₁ : Measure X) :
              addOneDiff (fun ν ↦ F (ν + μ₂.restrict (B n)ᶜ)) x μ₁ =
                addOneDiff F x (μ₁ + μ₂.restrict (B n)ᶜ) := by
            simp only [addOneDiff_apply, add_right_comm μ₁ (Measure.dirac x)]
          simpa only [hd] using hsh
      _ = ∫⁻ x, ∫⁻ μ₂, ∫⁻ μ₁, ‖addOneDiff F x (μ₁ + μ₂.restrict (B n)ᶜ)‖ₑ ^ 2
            ∂Λ₁.poissonLaw ∂P ∂Λ₁ := lintegral_lintegral_swap hm_swap.aemeasurable
      _ = ∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂P ∂Λ₁ := lintegral_congr fun x ↦ by
          have hm_x := measurable_enorm_addOneDiff_sq hF x
          rw [← lintegral_prod_symm (f := fun p : Measure X × Measure X ↦
            ‖addOneDiff F x (p.1 + p.2.restrict (B n)ᶜ)‖ₑ ^ 2)
            (hm_x.comp hmp_add.measurable).aemeasurable]
          exact hmp_add.lintegral_comp hm_x
      _ ≤ ∫⁻ x, ∫⁻ ν, ‖addOneDiff F x ν‖ₑ ^ 2 ∂P ∂Λ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  have hl2 : Tendsto (fun n ↦ eLpNorm (G n - F) 2 P) atTop (𝓝 0) := by
    have h1 := hF_mem.tendsto_eLpNorm_condExp (ℱ := restrictFiltration Λ) ENNReal.ofNat_ne_top
    rw [iSup_restrictFiltration_eq Λ, condExp_of_stronglyMeasurable le_rfl hF.stronglyMeasurable
      (hF_mem.integrable one_le_two)] at h1
    exact h1.congr' (Eventually.of_forall fun n ↦ eLpNorm_congr_ae ((hce n).sub .rfl))
  have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hF_mem hG_mem hl2
  rw [← hF_mem.ofReal_variance_eq]
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hvar) fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [(hG_mem n).ofReal_variance_eq]; exact hevar_G n

private lemma abs_clamp_sub_le (C u v : ℝ) :
    |max (-C) (min C u) - max (-C) (min C v)| ≤ |u - v| := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

/-- **Extended Poisson `L²`-Poincaré inequality.** For any Poisson random measure `N` with
sigma-finite intensity `Λ` and any measurable `F : Measure X → ℝ` with `F ∘ N ∈ L²(P)`,
`eVar[fun ω ↦ F (N ω); P] ≤ ∫⁻ x, ∫⁻ ω, ‖addOneDiff F x (N ω)‖ₑ ^ 2 ∂P ∂Λ`. -/
theorem IsPoissonRandomMeasure.evariance_le_lintegral_addOneDiff_sq
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : MemLp (fun ω ↦ F (N ω)) 2 P) :
    evariance (fun ω ↦ F (N ω)) P ≤ ∫⁻ x, ∫⁻ ω, ‖addOneDiff F x (N ω)‖ₑ ^ 2 ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  let F_K (K : ℕ) (ν : Measure X) : ℝ := max (-(K : ℝ)) (min (K : ℝ) (F ν))
  have hFK_meas (K : ℕ) : Measurable (F_K K) := measurable_const.max (measurable_const.min hF)
  have hFK_bdd (K : ℕ) (ν : Measure X) : |F_K K ν| ≤ K := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] using
      TauCeti.abs_max_min_le (K : ℝ) (F ν)
  have hFK_mem (K : ℕ) : MemLp (fun ω ↦ F_K K (N ω)) 2 P :=
    memLp_two_of_abs_le ((hFK_meas K).comp hp.measurable) (fun _ ↦ hFK_bdd K _)
  have hmp_N : MeasurePreserving N P Λ.poissonLaw := ⟨hp.measurable, hp.map_eq_poissonLaw⟩
  have hK_bound (K : ℕ) :
      evariance (fun ω ↦ F_K K (N ω)) P ≤ ∫⁻ x, ∫⁻ ω, ‖addOneDiff F x (N ω)‖ₑ ^ 2 ∂P ∂Λ := by
    rw [evariance_eq_of_measurePreserving hmp_N (hFK_meas K) (hFK_bdd K)]
    refine (evariance_poissonLaw_le_of_bdd Λ (hFK_meas K) (hFK_bdd K)).trans
      (lintegral_mono fun x ↦ ?_)
    rw [← hmp_N.lintegral_comp (measurable_enorm_addOneDiff_sq (hFK_meas K) x)]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ofReal_sq_eq_enorm_sq, ← ofReal_sq_eq_enorm_sq, ← sq_abs, ← sq_abs (addOneDiff F x _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le K _ _) 2)
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun K ↦ F_K K (N ω)) atTop (𝓝 (F (N ω))) :=
    ae_of_all _ fun ω ↦ by
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt |F (N ω)|
      refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
      have hle : |F (N ω)| ≤ K := hK₀.le.trans (Nat.cast_le.mpr hK)
      dsimp only [F_K]
      rw [min_eq_right ((le_abs_self _).trans hle),
        max_eq_right (by linarith [neg_abs_le (F (N ω))])]
  have hl2 : Tendsto (fun K ↦ eLpNorm ((fun ω ↦ F_K K (N ω)) - fun ω ↦ F (N ω)) 2 P)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) ENNReal.ofNat_ne_top
      (Eventually.of_forall fun K ↦ ((hFK_meas K).comp hp.measurable).aestronglyMeasurable)
      hL (Eventually.of_forall fun K ↦ ae_of_all _ fun ω ↦ by
        simp only [Real.eNorm_eq_ofReal_abs, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal
          (by linarith [abs_sub (F_K K (N ω)) (F (N ω)),
            TauCeti.abs_max_min_le_abs (Nat.cast_nonneg (α := ℝ) K) (F (N ω))]))
      hae_lim
  have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hL hFK_mem hl2
  rw [← hL.ofReal_variance_eq]
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hvar) fun K ↦ ?_
  dsimp only [Function.comp_apply]; rw [(hFK_mem K).ofReal_variance_eq]; exact hK_bound K

/-- **Real Bochner Poisson `L²`-Poincaré inequality.** If `F ∘ N ∈ L²(P)` and
`(x, ω) ↦ addOneDiff F x (N ω) ^ 2` is integrable on `Λ.prod P`, then
`Var[fun ω ↦ F (N ω); P] ≤ ∫ x, ∫ ω, addOneDiff F x (N ω) ^ 2 ∂P ∂Λ`. -/
theorem IsPoissonRandomMeasure.variance_le_integral_addOneDiff_sq
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : MemLp (fun ω ↦ F (N ω)) 2 P)
    (hint : Integrable (fun p : X × Ω ↦ addOneDiff F p.1 (N p.2) ^ 2) (Λ.prod P)) :
    Var[fun ω ↦ F (N ω); P] ≤ ∫ x, ∫ ω, addOneDiff F x (N ω) ^ 2 ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  have hev := hp.evariance_le_lintegral_addOneDiff_sq hF hL
  have hrhs_eq : (∫⁻ x, ∫⁻ ω, ‖addOneDiff F x (N ω)‖ₑ ^ 2 ∂P ∂Λ) =
      ENNReal.ofReal (∫ x, ∫ ω, addOneDiff F x (N ω) ^ 2 ∂P ∂Λ) := by
    have hm := (((Measurable.addOneDiff hF).comp
      (measurable_fst.prodMk (hp.measurable.comp measurable_snd))).eNorm).pow_const 2
    rw [← lintegral_prod (f := fun p : X × Ω ↦ ‖addOneDiff F p.1 (N p.2)‖ₑ ^ 2) hm.aemeasurable,
      ← integral_prod _ hint, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ (ofReal_sq_eq_enorm_sq _).symm
  rw [← hL.ofReal_variance_eq, hrhs_eq] at hev
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp hev

/-- **First-chaos equality in the Poisson `L²`-Poincaré inequality.** For measurable
`g ∈ L¹(Λ) ∩ L²(Λ)`, `F μ = ∫ x, g x ∂μ` achieves exact equality in the Poincaré variance bound. -/
theorem IsPoissonRandomMeasure.variance_integral_eq_integral_addOneDiff_sq
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g)
    (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ) :
    Var[fun ω ↦ ∫ x, g x ∂N ω; P] =
      ∫ x, ∫ ω, addOneDiff (fun ν ↦ ∫ z, g z ∂ν) x (N ω) ^ 2 ∂P ∂Λ := by
  let := hp.isProbabilityMeasure
  rw [hp.variance_integral hg hgi hg2.integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hae : (fun ω ↦ addOneDiff (fun ν ↦ ∫ z, g z ∂ν) x (N ω) ^ 2) =ᵐ[P] fun _ ↦ g x ^ 2 :=
    (hp.ae_integrable hg hgi).mono fun ω hω ↦ congrArg (· ^ 2) (addOneDiff_integral hg x hω)
  dsimp only
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **First-chaos equality for `ProbabilityTheory.shotNoise`.** For measurable
`x ↦ h x y` in `L¹(Λ) ∩ L²(Λ)`, `shotNoise N h · y` achieves equality in the Poincaré bound. -/
theorem IsPoissonRandomMeasure.variance_shotNoise_eq_integral_addOneDiff_sq
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {h : X → Y → ℝ} {y : Y}
    (hh : Measurable fun x ↦ h x y) (hhi : Integrable (fun x ↦ h x y) Λ)
    (hh2 : MemLp (fun x ↦ h x y) 2 Λ) :
    Var[fun ω ↦ shotNoise N h ω y; P] =
      ∫ x, ∫ ω, addOneDiff (fun ν ↦ shotNoise id h ν y) x (N ω) ^ 2 ∂P ∂Λ := by
  simpa only [shotNoise_def, id_eq] using hp.variance_integral_eq_integral_addOneDiff_sq hh hhi hh2

end Poincare

/-! ### Quadratic Strict-Inequality Witness on `ℝ` -/

section Witnesses

private lemma poissonMeasure_one_moments :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure 1) ∧
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure 1) ∧
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 4) (poissonMeasure 1) ∧
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure 1) = 1 ∧
    (∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure 1) = 2 ∧
    (∫ n : ℕ, (n : ℝ) ^ 4 ∂poissonMeasure 1) = 15 := by
  have hi (k : ℕ) : Integrable (fun n : ℕ ↦ (n.descFactorial k : ℝ)) (poissonMeasure 1) := by
    simpa only [mixedPoissonMeasure_dirac] using
      (integrable_descFactorial_mixedPoissonMeasure_iff (ρ := Measure.dirac 1) k).2
        (integrable_dirac (by simp))
  have hm (k : ℕ) : (∫ n : ℕ, (n.descFactorial k : ℝ) ∂poissonMeasure 1) = 1 := by
    simpa only [mixedPoissonMeasure_dirac, integral_dirac, NNReal.coe_one, one_pow] using
      integral_descFactorial_mixedPoissonMeasure (Measure.dirac 1) k
  have hsq : (fun n : ℕ ↦ (n : ℝ) ^ 2) = fun n ↦ (n.descFactorial 2 : ℝ) + n.descFactorial 1 :=
    funext fun | 0 | 1 => by simp | _ + 2 => by simp [Nat.descFactorial_succ]; ring
  have hp4 : (fun n : ℕ ↦ (n : ℝ) ^ 4) = fun n ↦ ((n.descFactorial 4 : ℝ) +
      6 * (n.descFactorial 3 : ℝ)) + 7 * (n.descFactorial 2 : ℝ) + (n.descFactorial 1 : ℝ) :=
    funext fun
      | 0 | 1 => by simp
      | 2 | 3 => by simp [Nat.descFactorial_succ]; norm_num
      | _ + 4 => by simp [Nat.descFactorial_succ]; ring
  have h43 : Integrable (fun n : ℕ ↦ (n.descFactorial 4 : ℝ) + 6 * (n.descFactorial 3 : ℝ))
      (poissonMeasure 1) := (hi 4).add ((hi 3).const_mul 6)
  have h432 : Integrable (fun n : ℕ ↦ ((n.descFactorial 4 : ℝ) + 6 * (n.descFactorial 3 : ℝ)) +
      7 * (n.descFactorial 2 : ℝ)) (poissonMeasure 1) := h43.add ((hi 2).const_mul 7)
  refine ⟨by simpa only [Nat.descFactorial_one] using hi 1, hsq ▸ (hi 2).add (hi 1),
    hp4 ▸ h432.add (hi 1), by simpa only [Nat.descFactorial_one] using hm 1, ?_, ?_⟩
  · rw [hsq, integral_add (hi 2) (hi 1), hm 2, hm 1]; norm_num
  · rw [hp4, integral_add h432 (hi 1), integral_add h43 ((hi 2).const_mul 7),
      integral_add (hi 4) ((hi 3).const_mul 6), integral_const_mul, integral_const_mul,
      hm 4, hm 3, hm 2, hm 1]; norm_num

/-- **Strictness witness for the Poisson `L²`-Poincaré inequality on `ℝ`.** Under
`P = (volume : Measure ℝ).poissonLaw`, `F μ = (μ.real (Set.Icc 0 1)) ^ 2` satisfies
`Var[F; P] = 11 < 13 = ∫ x, ∫ μ, addOneDiff F x μ ^ 2 ∂P ∂volume`. -/
theorem exists_strict_poincare_quadratic_real :
    let Λ : Measure ℝ := volume
    let P : Measure (Measure ℝ) := Λ.poissonLaw
    let A : Set ℝ := Icc (0 : ℝ) 1
    let F : Measure ℝ → ℝ := fun μ ↦ μ.real A ^ 2
    IsPoissonRandomMeasure P id Λ ∧ Measurable F ∧ MemLp F 2 P ∧
      Integrable (fun p : ℝ × Measure ℝ ↦ addOneDiff F p.1 p.2 ^ 2) (Λ.prod P) ∧
      Var[F; P] = 11 ∧ (∫ x, ∫ μ, addOneDiff F x μ ^ 2 ∂P ∂Λ) = 13 ∧
      Var[F; P] < ∫ x, ∫ μ, addOneDiff F x μ ^ 2 ∂P ∂Λ := by
  intro Λ P A F
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let := hp.isProbabilityMeasure
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hΛA : Λ A = 1 := by simp [Λ, A, Real.volume_Icc]
  have hΛA_fin : Λ A < ∞ := hΛA ▸ ENNReal.one_lt_top
  have hF_meas : Measurable F := ((Measure.measurable_coe hA_meas).ennreal_toReal).pow_const 2
  let Z : Measure ℝ → ℕ := fun μ ↦ ⌊(μ A).toNNReal⌋₊
  have hZ_meas : Measurable Z :=
    Nat.measurable_floor.comp ((Measure.measurable_coe hA_meas).ennreal_toNNReal)
  have hZ_law : HasLaw Z (poissonMeasure 1) P := by
    simpa only [id_eq, hΛA, ENNReal.toNNReal_one] using hp.hasLaw_natFloor hA_meas hΛA_fin
  have hae_Z : ∀ᵐ μ ∂P, μ A < ∞ ∧ μ.real A = (Z μ : ℝ) :=
    (hp.ae_exists_eq_natCast hA_meas hΛA_fin).mono fun _ ⟨_, hk⟩ ↦
      ⟨by rw [id_eq] at hk; simp [hk], by rw [id_eq] at hk; dsimp only [Z, Measure.real]; simp [hk]⟩
  obtain ⟨hi1, hi2, hi4, hm1, hm2, hm4⟩ := poissonMeasure_one_moments
  have hZ_int {g : ℕ → ℝ} (hg : Integrable g (poissonMeasure 1)) : Integrable (fun μ ↦ g (Z μ)) P :=
    MeasurePreserving.integrable_comp_of_integrable ⟨hZ_meas, hZ_law.map_eq⟩ hg
  have hZ_mean (g : ℕ → ℝ) : ∫ μ, g (Z μ) ∂P = ∫ n, g n ∂poissonMeasure 1 :=
    hZ_law.integral_comp Measurable.of_discrete.aestronglyMeasurable
  have hF_ae : F =ᵐ[P] fun μ ↦ (Z μ : ℝ) ^ 2 := hae_Z.mono fun _ hμ ↦ congrArg (· ^ 2) hμ.2
  have hF_mem : MemLp F 2 P := (memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable).mpr
    ((hZ_int (g := fun n ↦ (n : ℝ) ^ 4) hi4).congr
      (hF_ae.mono fun _ hμ ↦ by dsimp only; rw [hμ]; ring))
  have hVar_F : Var[F; P] = 11 := by
    rw [variance_eq_sub hF_mem]; change (∫ μ, F μ ^ 2 ∂P) - (∫ μ, F μ ∂P) ^ 2 = 11
    rw [(integral_congr_ae (hF_ae.mono fun _ hμ ↦ by rw [hμ]; ring)).trans
      ((hZ_mean (fun n ↦ (n : ℝ) ^ 4)).trans hm4),
      (integral_congr_ae hF_ae).trans ((hZ_mean _).trans hm2)]; norm_num
  have hdiff_ae (x : ℝ) : (fun μ ↦ addOneDiff F x μ ^ 2) =ᵐ[P]
      fun μ ↦ A.indicator (1 : ℝ → ℝ) x * (2 * (Z μ : ℝ) + 1) ^ 2 := by
    filter_upwards [hae_Z] with μ ⟨hfin, hreal⟩
    change ((μ + Measure.dirac x).real A ^ 2 - μ.real A ^ 2) ^ 2 = _
    have hdir : (Measure.dirac x).real A = A.indicator (1 : ℝ → ℝ) x := by
      rw [measureReal_def, Measure.dirac_apply' x hA_meas]; by_cases hx : x ∈ A <;> simp [hx]
    rw [measureReal_add_apply hfin.ne (measure_ne_top (Measure.dirac x) A), hreal, hdir]
    by_cases hx : x ∈ A
    · simp [hx]; ring
    · simp [hx]
  have hexp_n : (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ 2) =
      fun n : ℕ ↦ (4 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) + 1 := funext fun _ ↦ by ring
  have h42_int : Integrable (fun n : ℕ ↦ 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) (poissonMeasure 1) :=
    (hi2.const_mul 4).add (hi1.const_mul 4)
  have h2Z1_int : Integrable (fun μ ↦ (2 * (Z μ : ℝ) + 1) ^ 2) P :=
    hZ_int (g := fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ 2) (hexp_n ▸ h42_int.add (integrable_const 1))
  have h2Z1_mean : ∫ μ, (2 * (Z μ : ℝ) + 1) ^ 2 ∂P = 13 := by
    rw [hZ_mean (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ 2), hexp_n,
      integral_add h42_int (integrable_const 1), integral_add (hi2.const_mul 4) (hi1.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hm2, hm1]
    norm_num
  have hprod_ae : (fun p : ℝ × Measure ℝ ↦ addOneDiff F p.1 p.2 ^ 2) =ᵐ[Λ.prod P]
      fun p : ℝ × Measure ℝ ↦ A.indicator (1 : ℝ → ℝ) p.1 * (2 * (Z p.2 : ℝ) + 1) ^ 2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((Measurable.addOneDiff hF_meas).pow_const 2)
      (((measurable_const.indicator hA_meas).comp measurable_fst).mul
        ((((measurable_const.mul (Measurable.of_discrete.comp hZ_meas)).add
          measurable_const).pow_const 2).comp measurable_snd)))).mpr (ae_of_all _ hdiff_ae)
  have hRHS : (∫ x, ∫ μ, addOneDiff F x μ ^ 2 ∂P ∂Λ) = 13 := by
    have hinner (x : ℝ) : ∫ μ, addOneDiff F x μ ^ 2 ∂P = 13 * A.indicator (1 : ℝ → ℝ) x := by
      rw [integral_congr_ae (hdiff_ae x), integral_const_mul, h2Z1_mean, mul_comm]
    simp_rw [hinner]
    rw [integral_const_mul, integral_indicator_one hA_meas, Measure.real, hΛA]; norm_num
  exact ⟨hp, hF_meas, hF_mem, (((integrableOn_const (hs := hΛA_fin.ne)
    (hC := by simp)).integrable_indicator hA_meas).mul_prod h2Z1_int).congr hprod_ae.symm,
    hVar_F, hRHS, by rw [hVar_F, hRHS]; norm_num⟩

end Witnesses

end TauCeti.Probability
