module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.CramerRate
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Pi

/-!
# Multivariate Cramér Rate Function and Large Deviation Theorem on Euclidean Space

Multivariate exponential-integrability domain (`mvIntegrableExpSet`), cumulant-generating function
(`mvCgf`), Esscher tilt (`mvTilt`), empirical mean (`mvSampleMean`), canonical 1D Euclidean
isometry (`euclideanFinOneEquiv`), multivariate Legendre–Fenchel Cramér rate (`mvCramerRate`),
its convexity, lower semicontinuity, coercivity, goodness, zero-locus characterization, tilting
shift identity, 1D bridge to `cramerRate`, explicit exponential and Gaussian closed forms,
unconditional weak LDP, exponential tightness, full multivariate Cramér LDP
(`hasLDP_mvEmpiricalMean`), and non-vacuity/sharpness witnesses.

## Main declarations

- `ProbabilityTheory.mvIntegrableExpSet`, `mvCgf`, `mvTilt`, `mvSampleMean`,
  `euclideanFinOneEquiv`.
- `ProbabilityTheory.mvCramerRate`, `lowerSemicontinuous_mvCramerRate`, `mvCramerRate_combo_le`,
  `convexOn_mvCramerRate`, `inner_integral_le_mvCgf`, `mvCramerRate_integral_eq_zero`,
  `integrable_id_of_zero_mem_interior_mvIntegrableExpSet`, `exists_linear_le_mvCramerRate`,
  `isGoodRateFunction_mvCramerRate`, `mvCramerRate_pos_of_ne_integral`, `mvCramerRate_eq_zero_iff`,
  `mvCramerRate_mvTilt_ereal`.
- `ProbabilityTheory.mvCramerRate_map_euclideanFinOneEquiv`, `mvCramerRate_fin_one_eq_cramerRate`,
  `cramerRate_id_expMeasure`, `mvCramerRate_map_euclideanFinOneEquiv_gaussianReal`.
- `ProbabilityTheory.prob_mvEmpiricalMean_inner_ge_le`, `limsup_mvEmpiricalMean_isCompact_le`,
  `isExponentiallyTight_mvEmpiricalMean`, `le_liminf_mvEmpiricalMean_isOpen`,
  `hasWeakLDP_mvEmpiricalMean`, `hasLDP_mvEmpiricalMean`.
- `ProbabilityTheory.hasLDP_mvEmpiricalMean_gaussianReal`,
  `not_zero_mem_interior_mvIntegrableExpSet_cauchyMeasure`,
  `not_isGoodRateFunction_mvCramerRate_cauchyMeasure`,
  `exists_isGoodRateFunction_and_not_isGoodRateFunction_mvCramerRate`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Multivariate MGF/CGF domain, exponential tilt, sample mean, and 1D isometry -/

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {θ : E}

/-- Exponential-integrability domain `{θ | Integrable (fun x ↦ exp ⟪θ, x⟫_ℝ) μ}`. -/
@[expose] def mvIntegrableExpSet (μ : Measure E) : Set E :=
  {θ | Integrable (fun x ↦ Real.exp ⟪θ, x⟫_ℝ) μ}

/-- Definitional expansion of `mvIntegrableExpSet`. -/
theorem mvIntegrableExpSet_def (μ : Measure E) :
    mvIntegrableExpSet μ = {θ | Integrable (fun x ↦ Real.exp ⟪θ, x⟫_ℝ) μ} := rfl

/-- Membership characterization of `mvIntegrableExpSet`. -/
@[simp, grind =] theorem mem_mvIntegrableExpSet_iff :
    θ ∈ mvIntegrableExpSet μ ↔ Integrable (fun x ↦ Real.exp ⟪θ, x⟫_ℝ) μ := Iff.rfl

/-- Zero belongs to `mvIntegrableExpSet μ` for every finite measure `μ`. -/
theorem zero_mem_mvIntegrableExpSet (μ : Measure E)
    [IsFiniteMeasure μ] : (0 : E) ∈ mvIntegrableExpSet μ := by
  simp [mvIntegrableExpSet_def]

/-- `mvIntegrableExpSet μ` is convex over `ℝ`. -/
theorem convex_mvIntegrableExpSet (μ : Measure E) :
    Convex ℝ (mvIntegrableExpSet μ) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [mem_mvIntegrableExpSet_iff] at hθ₁ hθ₂ ⊢
  have hbound : ∀ x : E,
      ‖Real.exp ⟪a • θ₁ + b • θ₂, x⟫_ℝ‖ ≤
        Real.exp ⟪θ₁, x⟫_ℝ + Real.exp ⟪θ₂, x⟫_ℝ := fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]
    have hmax : a * ⟪θ₁, x⟫_ℝ + b * ⟪θ₂, x⟫_ℝ ≤ max ⟪θ₁, x⟫_ℝ ⟪θ₂, x⟫_ℝ := by
      rcases le_total ⟪θ₁, x⟫_ℝ ⟪θ₂, x⟫_ℝ with h | h
      · calc a * ⟪θ₁, x⟫_ℝ + b * ⟪θ₂, x⟫_ℝ
            ≤ a * ⟪θ₂, x⟫_ℝ + b * ⟪θ₂, x⟫_ℝ := by gcongr
          _ = (a + b) * ⟪θ₂, x⟫_ℝ := by ring
          _ = ⟪θ₂, x⟫_ℝ := by rw [hab, one_mul]
          _ = max ⟪θ₁, x⟫_ℝ ⟪θ₂, x⟫_ℝ := (max_eq_right h).symm
      · calc a * ⟪θ₁, x⟫_ℝ + b * ⟪θ₂, x⟫_ℝ
            ≤ a * ⟪θ₁, x⟫_ℝ + b * ⟪θ₁, x⟫_ℝ := by gcongr
          _ = (a + b) * ⟪θ₁, x⟫_ℝ := by ring
          _ = ⟪θ₁, x⟫_ℝ := by rw [hab, one_mul]
          _ = max ⟪θ₁, x⟫_ℝ ⟪θ₂, x⟫_ℝ := (max_eq_left h).symm
    rcases le_max_iff.mp hmax with h1 | h2
    · exact (Real.exp_le_exp.mpr h1).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr h2).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have haes : AEStronglyMeasurable (fun x : E ↦ Real.exp ⟪a • θ₁ + b • θ₂, x⟫_ℝ) μ := by
    have hm1 : AEMeasurable (fun x : E ↦ ⟪θ₁, x⟫_ℝ) μ := by
      refine (Real.measurable_log.comp_aemeasurable hθ₁.1.aemeasurable).congr
        (.of_forall fun x ↦ ?_)
      exact Real.log_exp _
    have hm2 : AEMeasurable (fun x : E ↦ ⟪θ₂, x⟫_ℝ) μ := by
      refine (Real.measurable_log.comp_aemeasurable hθ₂.1.aemeasurable).congr
        (.of_forall fun x ↦ ?_)
      exact Real.log_exp _
    refine (Real.measurable_exp.comp_aemeasurable
      ((hm1.const_mul a).add (hm2.const_mul b))).aestronglyMeasurable.congr
      (.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, Pi.add_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
  exact (hθ₁.add hθ₂).mono' haes (.of_forall hbound)

/-- Multivariate cumulant-generating function `Λ_μ(θ) = log ∫ exp ⟪θ, x⟫_ℝ dμ`. -/
@[expose] def mvCgf (μ : Measure E) (θ : E) : ℝ :=
  Real.log (∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ)

/-- Definitional expansion of `mvCgf`. -/
theorem mvCgf_def (μ : Measure E) (θ : E) :
    mvCgf μ θ = Real.log (∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ) := rfl

/-- For a probability measure `μ`, `mvCgf μ 0 = 0`. -/
@[simp, grind =] theorem mvCgf_zero (μ : Measure E)
    [IsProbabilityMeasure μ] : mvCgf μ 0 = 0 := by simp [mvCgf_def]

/-- Exponentiating `mvCgf μ θ` recovers `∫ x, exp ⟪θ, x⟫_ℝ ∂μ` on `mvIntegrableExpSet μ`. -/
theorem exp_mvCgf [NeZero μ] (hθ : θ ∈ mvIntegrableExpSet μ) :
    Real.exp (mvCgf μ θ) = ∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ := exp_log (integral_exp_pos hθ)

/-- Ray bridge for `mvIntegrableExpSet`. -/
theorem smul_mem_mvIntegrableExpSet_iff (θ : E) (t : ℝ) :
    t • θ ∈ mvIntegrableExpSet μ ↔ t ∈ integrableExpSet (fun x ↦ ⟪θ, x⟫_ℝ) μ := by
  simp [mvIntegrableExpSet_def, integrableExpSet, inner_smul_left]

/-- Ray bridge for `mvCgf`: along `t • θ`, `mvCgf` equals univariate `cgf` of `x ↦ ⟪θ, x⟫_ℝ`. -/
theorem mvCgf_smul (μ : Measure E) (θ : E) (t : ℝ) :
    mvCgf μ (t • θ) = cgf (fun x ↦ ⟪θ, x⟫_ℝ) μ t := by
  simp [mvCgf_def, cgf, mgf, inner_smul_left]

end InnerProductDefs

section Defs

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {θ η : EuclideanSpace ℝ (Fin d)}

/-- Exponentially tilted measure (`Esscher transform`) `μ.tilted (fun x ↦ ⟪θ, x⟫_ℝ)`. -/
@[expose] def mvTilt (μ : Measure (EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) := μ.tilted (fun x ↦ ⟪θ, x⟫_ℝ)

/-- Definitional expansion of `mvTilt`. -/
theorem mvTilt_def (μ : Measure (EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d)) :
    mvTilt μ θ = μ.tilted (fun x ↦ ⟪θ, x⟫_ℝ) := rfl

/-- Tilting a probability measure by `0` leaves it unchanged. -/
@[simp, grind =] theorem mvTilt_zero (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : mvTilt μ 0 = μ := by simp [mvTilt_def]

/-- For nonzero `μ` and `θ ∈ mvIntegrableExpSet μ`, `mvTilt μ θ` is a probability measure. -/
theorem isProbabilityMeasure_mvTilt [NeZero μ] (hθ : θ ∈ mvIntegrableExpSet μ) :
    IsProbabilityMeasure (mvTilt μ θ) := isProbabilityMeasure_tilted hθ

/-- Membership in `mvIntegrableExpSet (mvTilt μ θ)` shifts by `θ`. -/
theorem mem_mvIntegrableExpSet_mvTilt_iff (hθ : θ ∈ mvIntegrableExpSet μ) :
    η ∈ mvIntegrableExpSet (mvTilt μ θ) ↔ θ + η ∈ mvIntegrableExpSet μ := by
  rw [mem_mvIntegrableExpSet_iff, mvTilt_def, integrable_tilted_iff hθ, mem_mvIntegrableExpSet_iff]
  exact integrable_congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, ← exp_add, inner_add_left])

/-- Set equality for `mvIntegrableExpSet (mvTilt μ θ)`. -/
theorem mvIntegrableExpSet_mvTilt (hθ : θ ∈ mvIntegrableExpSet μ) :
    mvIntegrableExpSet (mvTilt μ θ) = (fun η ↦ θ + η) ⁻¹' mvIntegrableExpSet μ :=
  Set.ext fun _ ↦ mem_mvIntegrableExpSet_mvTilt_iff hθ

/-- CGF of the exponentially tilted measure:
`mvCgf (mvTilt μ θ) η = mvCgf μ (θ + η) - mvCgf μ θ`. -/
theorem mvCgf_mvTilt [NeZero μ] (hθ : θ ∈ mvIntegrableExpSet μ)
    (hθη : θ + η ∈ mvIntegrableExpSet μ) :
    mvCgf (mvTilt μ θ) η = mvCgf μ (θ + η) - mvCgf μ θ := by
  rw [mvCgf_def, mvTilt_def, integral_exp_tilted]
  have hsum : (fun x ↦ Real.exp (((fun y ↦ ⟪θ, y⟫_ℝ) + fun y ↦ ⟪η, y⟫_ℝ) x)) =
      fun x ↦ Real.exp ⟪θ + η, x⟫_ℝ := by ext x; simp [Pi.add_apply, inner_add_left]
  rw [hsum, log_div (integral_exp_pos hθη).ne' (integral_exp_pos hθ).ne']; rfl

/-- Empirical sample mean of `n + 1` points in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def mvSampleMean (n : ℕ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ((n + 1 : ℝ))⁻¹ • ∑ i, x i

/-- Definitional expansion of `mvSampleMean`. -/
theorem mvSampleMean_def (n : ℕ) (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    mvSampleMean n x = ((n + 1 : ℝ))⁻¹ • ∑ i, x i := rfl

/-- Continuity of `mvSampleMean n`. -/
theorem continuous_mvSampleMean (n : ℕ) : Continuous (mvSampleMean (d := d) n) := by
  unfold mvSampleMean; fun_prop

/-- Measurability of `mvSampleMean n`. -/
theorem measurable_mvSampleMean (n : ℕ) : Measurable (mvSampleMean (d := d) n) :=
  (continuous_mvSampleMean n).measurable

/-- Inner product of `θ` with `mvSampleMean n x`. -/
@[simp, grind =] theorem inner_mvSampleMean (n : ℕ) (θ : EuclideanSpace ℝ (Fin d))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ⟪θ, mvSampleMean n x⟫_ℝ = ((n + 1 : ℝ))⁻¹ * ∑ i, ⟪θ, x i⟫_ℝ := by
  rw [mvSampleMean_def, inner_smul_right, inner_sum]

/-- Canonical linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def euclideanFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- Definitional expansion of `euclideanFinOneEquiv`. -/
theorem euclideanFinOneEquiv_def :
    euclideanFinOneEquiv = (OrthonormalBasis.singleton (Fin 1) ℝ).repr := rfl

/-- Forward coordinate evaluation of `euclideanFinOneEquiv`. -/
@[simp, grind =] theorem euclideanFinOneEquiv_apply (t : ℝ) (i : Fin 1) :
    euclideanFinOneEquiv t i = t := OrthonormalBasis.singleton_repr t i

/-- Every element of `EuclideanSpace ℝ (Fin 1)` equals `euclideanFinOneEquiv (x 0)`. -/
@[simp] theorem euclideanFinOneEquiv_apply_zero_eq (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv (x 0) = x := by
  ext i; rw [Fin.eq_zero i, euclideanFinOneEquiv_apply]

/-- Inverse evaluation of `euclideanFinOneEquiv`. -/
@[simp, grind =] theorem euclideanFinOneEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv.symm x = x 0 := by
  conv_lhs => rw [← euclideanFinOneEquiv_apply_zero_eq x]
  exact euclideanFinOneEquiv.symm_apply_apply (x 0)

/-- `euclideanFinOneEquiv t` equals `EuclideanSpace.single 0 t`. -/
theorem euclideanFinOneEquiv_eq_single (t : ℝ) :
    euclideanFinOneEquiv t = EuclideanSpace.single 0 t := by
  ext i; rw [Fin.eq_zero i, euclideanFinOneEquiv_apply, PiLp.single_apply]; simp

end Defs

/-! ### Multivariate Cramér rate function and its structural properties -/

section RateFunction

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {θ x y : EuclideanSpace ℝ (Fin d)}

/-- Multivariate Cramér rate function
$I_\mu(x) = \sup_{\theta \in \mathcal{D}_\mu} (\langle \theta, x \rangle - \Lambda_\mu(\theta))$. -/
@[expose] def mvCramerRate (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  sSup ((fun θ ↦ ENNReal.ofReal (⟪θ, x⟫_ℝ - mvCgf μ θ)) '' mvIntegrableExpSet μ)

/-- Definitional expansion of `mvCramerRate`. -/
theorem mvCramerRate_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    mvCramerRate μ x =
      sSup ((fun θ ↦ ENNReal.ofReal (⟪θ, x⟫_ℝ - mvCgf μ θ)) '' mvIntegrableExpSet μ) := rfl

/-- Pointwise Legendre lower bound `ENNReal.ofReal (⟪θ, x⟫_ℝ - mvCgf μ θ) ≤ mvCramerRate μ x`. -/
theorem le_mvCramerRate_of_mem (hθ : θ ∈ mvIntegrableExpSet μ) (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (⟪θ, x⟫_ℝ - mvCgf μ θ) ≤ mvCramerRate μ x := le_sSup ⟨θ, hθ, rfl⟩

/-- Univariate Cramér rate along `y ↦ ⟪v, y⟫_ℝ` is bounded above by `mvCramerRate μ x`. -/
theorem cramerRate_inner_le_mvCramerRate (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v x : EuclideanSpace ℝ (Fin d)) :
    cramerRate (fun y ↦ ⟪v, y⟫_ℝ) μ ⟪v, x⟫_ℝ ≤ mvCramerRate μ x := by
  rw [cramerRate_def]; refine sSup_le ?_; rintro _ ⟨t, ht, rfl⟩
  simpa only [inner_smul_left, conj_trivial, mvCgf_smul] using
    le_mvCramerRate_of_mem ((smul_mem_mvIntegrableExpSet_iff v t).mpr ht) x

/-- `mvCramerRate μ` is lower semicontinuous. -/
theorem lowerSemicontinuous_mvCramerRate (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    LowerSemicontinuous (mvCramerRate μ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
  have h_eq : (mvCramerRate μ ⁻¹' Iic α) = ⋂ θ ∈ mvIntegrableExpSet μ,
      (fun x ↦ ENNReal.ofReal (⟪θ, x⟫_ℝ - mvCgf μ θ)) ⁻¹' Iic α := by
    ext x; simp [mvCramerRate_def, sSup_le_iff]
  rw [h_eq]; refine isClosed_biInter fun θ _ ↦ isClosed_Iic.preimage ?_
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- Convexity inequality for `mvCramerRate μ` in `ℝ≥0∞` for `a + b = 1` in `ℝ≥0`. -/
theorem mvCramerRate_combo_le (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {a b : ℝ≥0} (hab : a + b = 1) :
    mvCramerRate μ ((a : ℝ) • x + (b : ℝ) • y) ≤
      (a : ℝ≥0∞) * mvCramerRate μ x + (b : ℝ≥0∞) * mvCramerRate μ y := by
  rw [mvCramerRate_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hsplit : ⟪θ, (a : ℝ) • x + (b : ℝ) • y⟫_ℝ - mvCgf μ θ =
      (a : ℝ) * (⟪θ, x⟫_ℝ - mvCgf μ θ) + (b : ℝ) * (⟪θ, y⟫_ℝ - mvCgf μ θ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination mvCgf μ θ * habR
  calc ENNReal.ofReal (⟪θ, (a : ℝ) • x + (b : ℝ) • y⟫_ℝ - mvCgf μ θ)
    _ ≤ ENNReal.ofReal ((a : ℝ) * (⟪θ, x⟫_ℝ - mvCgf μ θ)) +
          ENNReal.ofReal ((b : ℝ) * (⟪θ, y⟫_ℝ - mvCgf μ θ)) := hsplit ▸ ENNReal.ofReal_add_le
    _ = (a : ℝ≥0∞) * ENNReal.ofReal (⟪θ, x⟫_ℝ - mvCgf μ θ) +
          (b : ℝ≥0∞) * ENNReal.ofReal (⟪θ, y⟫_ℝ - mvCgf μ θ) := by
        rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by gcongr <;> exact le_mvCramerRate_of_mem hθ _

/-- `mvCramerRate μ` is convex on `EuclideanSpace ℝ (Fin d)` (`ConvexOn ℝ≥0 univ`). -/
theorem convexOn_mvCramerRate (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ConvexOn ℝ≥0 univ (mvCramerRate μ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    exact mvCramerRate_combo_le μ hab⟩

private lemma integral_inner_eq
    (hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (θ : EuclideanSpace ℝ (Fin d)) : ∫ x, ⟪θ, x⟫_ℝ ∂μ = ⟪θ, ∫ x, x ∂μ⟫_ℝ :=
  (innerSL ℝ θ).integral_comp_comm hint

/-- Multivariate Jensen inequality: `⟪θ, ∫ x, x ∂μ⟫_ℝ ≤ mvCgf μ θ` on `mvIntegrableExpSet μ`. -/
theorem inner_integral_le_mvCgf [IsProbabilityMeasure μ]
    (hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    (hθ : θ ∈ mvIntegrableExpSet μ) : ⟪θ, ∫ x, x ∂μ⟫_ℝ ≤ mvCgf μ θ := by
  have hθ_int : Integrable (fun x ↦ ⟪θ, x⟫_ℝ) μ := (innerSL ℝ θ).integrable_comp hint
  have h1 : (1 : ℝ) ∈ integrableExpSet (fun x ↦ ⟪θ, x⟫_ℝ) μ := by
    rwa [← smul_mem_mvIntegrableExpSet_iff, one_smul]
  have hj := mul_integral_le_cgf hθ_int h1
  rwa [one_mul, integral_inner_eq hint θ, ← mvCgf_smul, one_smul] at hj

/-- At the expectation `∫ x, x ∂μ`, `mvCramerRate μ` vanishes. -/
@[simp, grind =] theorem mvCramerRate_integral_eq_zero [IsProbabilityMeasure μ]
    (hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ) :
    mvCramerRate μ (∫ x, x ∂μ) = 0 := by
  rw [mvCramerRate_def]; refine le_antisymm (sSup_le ?_) bot_le; rintro _ ⟨θ, hθ, rfl⟩
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]; linarith [inner_integral_le_mvCgf hint hθ]

private lemma zero_mem_interior_integrableExpSet_inner
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) (v : EuclideanSpace ℝ (Fin d)) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun x ↦ ⟪v, x⟫_ℝ) μ) := by
  rw [mem_interior_iff_mem_nhds] at h0 ⊢
  rw [← show (fun t : ℝ ↦ t • v) ⁻¹' mvIntegrableExpSet μ = _ from
    Set.ext fun _ ↦ smul_mem_mvIntegrableExpSet_iff v _]
  exact (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds (by simpa using h0)

/-- If `0 ∈ interior (mvIntegrableExpSet μ)`, then `id` is `μ`-integrable. -/
theorem integrable_id_of_zero_mem_interior_mvIntegrableExpSet
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ := by
  have hcoord (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) μ :=
    (integrable_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_inner h0 (EuclideanSpace.single i 1))).congr
      (ae_of_all _ fun x ↦ by simp [EuclideanSpace.inner_single_left])
  rw [show (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) by ext x j; simp [Pi.single_apply]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).smul_const _

private lemma norm_le_sum_abs_coords (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : Fin d ↦ |x i|) fun _ _ ↦ abs_nonneg _

private lemma exists_coord_basis_mem_and_bound (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ i : Fin d, δ • EuclideanSpace.single i (1 : ℝ) ∈ mvIntegrableExpSet μ ∧
        (-δ) • EuclideanSpace.single i (1 : ℝ) ∈ mvIntegrableExpSet μ) ∧
      (∀ i : Fin d, mvCgf μ (δ • EuclideanSpace.single i (1 : ℝ)) ≤ C ∧
        mvCgf μ ((-δ) • EuclideanSpace.single i (1 : ℝ)) ≤ C) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let δ : ℝ := r / 2; have hδ : 0 < δ := half_pos hr
  have hmem (s : ℝ) (hs : |s| < r) (i : Fin d) :
      s • EuclideanSpace.single i (1 : ℝ) ∈ mvIntegrableExpSet μ := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
      norm_one, mul_one]; exact hs
  let f : Fin d → ℝ := fun i ↦ |mvCgf μ (δ • EuclideanSpace.single i (1 : ℝ))| +
    |mvCgf μ ((-δ) • EuclideanSpace.single i (1 : ℝ))|
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ f i := fun _ _ ↦ by dsimp [f]; positivity
  refine ⟨δ, hδ, ∑ i, f i, Finset.sum_nonneg hf_nn,
    fun i ↦ ⟨hmem δ (by rw [abs_of_pos hδ]; exact half_lt_self hr) i,
      hmem (-δ) (by rw [abs_neg, abs_of_pos hδ]; exact half_lt_self hr) i⟩,
    fun i ↦ ⟨(le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (Finset.single_le_sum hf_nn (Finset.mem_univ i))),
      (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (Finset.single_le_sum hf_nn (Finset.mem_univ i)))⟩⟩

/-- Linear coercivity of `mvCramerRate` when `0 ∈ interior (mvIntegrableExpSet μ)`. -/
theorem exists_linear_le_mvCramerRate (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) :
    ∃ a > 0, ∃ b ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (a * ‖x‖ - b) ≤ mvCramerRate μ x := by
  obtain ⟨δ, hδ, b, hb, hmem, hbd⟩ := exists_coord_basis_mem_and_bound h0
  refine ⟨δ / ((d : ℝ) + 1), by positivity, b, hb, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show ‖x‖ = 0 by simp [EuclideanSpace.norm_eq], mul_zero, zero_sub,
      ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hb)]; exact bot_le
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |x j|)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    have hnorm_le : ‖x‖ ≤ ((d : ℝ) + 1) * |x i| :=
      (norm_le_sum_abs_coords x).trans <| (Finset.sum_le_sum fun j _ ↦ hi j (Finset.mem_univ j)
        ).trans <| by simp; nlinarith [abs_nonneg (x i)]
    have ha_le : δ / ((d : ℝ) + 1) * ‖x‖ ≤ δ * |x i| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
      nlinarith [hδ, hnorm_le]
    rcases le_total 0 (x i) with hxi | hxi
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_mvCramerRate_of_mem (hmem i).1 x)
      rw [inner_smul_left, conj_trivial, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [abs_of_nonneg hxi] at ha_le; linarith [(hbd i).1]
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_mvCramerRate_of_mem (hmem i).2 x)
      rw [inner_smul_left, conj_trivial, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [abs_of_nonpos hxi] at ha_le; linarith [(hbd i).2]

/-- When `0 ∈ interior (mvIntegrableExpSet μ)`, `mvCramerRate μ` is a good rate function. -/
theorem isGoodRateFunction_mvCramerRate (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) :
    IsGoodRateFunction (mvCramerRate μ) := by
  obtain ⟨a, ha, b, _, hcoerc⟩ := exists_linear_le_mvCramerRate h0
  refine ⟨lowerSemicontinuous_mvCramerRate μ, fun α hα ↦ ?_⟩
  lift α to ℝ≥0 using hα
  let R : ℝ := ((α : ℝ) + b) / a
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
    ((lowerSemicontinuous_mvCramerRate μ).isClosed_preimage _) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ ha]
  have hle : ENNReal.ofReal (a * ‖x‖ - b) ≤ ENNReal.ofReal (α : ℝ) := by
    simpa [ENNReal.ofReal_coe_nnreal] using (hcoerc x).trans hx
  linarith [(le_total (a * ‖x‖ - b) 0).elim (·.trans α.coe_nonneg)
    fun _ ↦ (ENNReal.ofReal_le_ofReal_iff α.coe_nonneg).mp hle]

/-- Strict positivity of `mvCramerRate μ x` away from the mean `∫ y, y ∂μ`. -/
theorem mvCramerRate_pos_of_ne_integral [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) (hx : x ≠ ∫ y, y ∂μ) : 0 < mvCramerRate μ x := by
  let v := x - ∫ y, y ∂μ
  have hne : ⟪v, x⟫_ℝ ≠ ∫ y, ⟪v, y⟫_ℝ ∂μ := by
    rw [integral_inner_eq (integrable_id_of_zero_mem_interior_mvIntegrableExpSet h0) v]; intro heq
    exact sub_ne_zero.mpr hx
      (inner_self_eq_zero (𝕜 := ℝ).mp (by rw [inner_sub_right, sub_eq_zero]; exact heq))
  exact (cramerRate_pos_of_ne_integral (zero_mem_interior_integrableExpSet_inner h0 v) hne).trans_le
    (cramerRate_inner_le_mvCramerRate μ v x)

/-- Under `0 ∈ interior (mvIntegrableExpSet μ)`, `mvCramerRate μ x = 0 ↔ x = ∫ y, y ∂μ`. -/
theorem mvCramerRate_eq_zero_iff [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) : mvCramerRate μ x = 0 ↔ x = ∫ y, y ∂μ :=
  ⟨fun h ↦ by_contra fun hx ↦ (mvCramerRate_pos_of_ne_integral h0 hx).ne' h,
    fun h ↦ h ▸ mvCramerRate_integral_eq_zero
      (integrable_id_of_zero_mem_interior_mvIntegrableExpSet h0)⟩

private lemma mvCramerRate_ereal_eq_sSup [IsProbabilityMeasure μ] (x : EuclideanSpace ℝ (Fin d)) :
    (mvCramerRate μ x : EReal) =
      sSup ((fun η ↦ ((⟪η, x⟫_ℝ - mvCgf μ η : ℝ) : EReal)) '' mvIntegrableExpSet μ) := by
  let g : EuclideanSpace ℝ (Fin d) → EReal := fun η ↦ ((⟪η, x⟫_ℝ - mvCgf μ η : ℝ) : EReal)
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_) (sSup_le ?_)
  · have h0S : (0 : EReal) ≤ sSup (g '' mvIntegrableExpSet μ) :=
      le_sSup ⟨0, zero_mem_mvIntegrableExpSet μ, by simp [g]⟩
    have hz_pos : 0 < z := EReal.coe_pos.mp (h0S.trans_lt hz)
    have hle : mvCramerRate μ x ≤ ENNReal.ofReal z := sSup_le fun _ ⟨η, hη, h⟩ ↦ h ▸
      ENNReal.ofReal_le_ofReal (EReal.coe_lt_coe_iff.mp
        ((le_sSup (mem_image_of_mem g hη)).trans_lt hz)).le
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle).trans_eq
      (by rw [EReal.coe_ennreal_ofReal, max_eq_left hz_pos.le])
  · rintro _ ⟨η, hη, rfl⟩
    refine (EReal.coe_le_coe_iff.mpr (le_max_left _ 0)).trans ?_
    rw [← EReal.coe_ennreal_ofReal]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_mvCramerRate_of_mem hη x)

/-- Exponential tilting shift identity in `EReal`:
`(mvCramerRate (mvTilt μ θ) x : EReal) = (mvCramerRate μ x : EReal) - (⟪θ, x⟫_ℝ - mvCgf μ θ)`. -/
theorem mvCramerRate_mvTilt_ereal [IsProbabilityMeasure μ] (hθ : θ ∈ mvIntegrableExpSet μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mvCramerRate (mvTilt μ θ) x : EReal) =
      (mvCramerRate μ x : EReal) - ((⟪θ, x⟫_ℝ - mvCgf μ θ : ℝ) : EReal) := by
  have : IsProbabilityMeasure (mvTilt μ θ) := isProbabilityMeasure_mvTilt hθ
  let c : ℝ := ⟪θ, x⟫_ℝ - mvCgf μ θ
  let gτ : EuclideanSpace ℝ (Fin d) → EReal :=
    fun ζ ↦ ((⟪ζ, x⟫_ℝ - mvCgf (mvTilt μ θ) ζ : ℝ) : EReal)
  have hshift (ζ : EuclideanSpace ℝ (Fin d)) (hζ : ζ ∈ mvIntegrableExpSet (mvTilt μ θ)) :
      ⟪ζ, x⟫_ℝ - mvCgf (mvTilt μ θ) ζ = (⟪θ + ζ, x⟫_ℝ - mvCgf μ (θ + ζ)) - c := by
    rw [mvCgf_mvTilt hθ ((mem_mvIntegrableExpSet_mvTilt_iff hθ).mp hζ), inner_add_left]
    dsimp only [c]; ring
  rw [mvCramerRate_ereal_eq_sSup, mvCramerRate_ereal_eq_sSup]
  refine le_antisymm (sSup_le ?_) (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_)
  · rintro _ ⟨ζ, hζ, rfl⟩; dsimp only; rw [hshift ζ hζ, EReal.coe_sub]
    exact EReal.sub_le_sub (le_sSup ⟨θ + ζ, (mem_mvIntegrableExpSet_mvTilt_iff hθ).mp hζ, rfl⟩)
      le_rfl
  · have hS_le : sSup ((fun η ↦ ((⟪η, x⟫_ℝ - mvCgf μ η : ℝ) : EReal)) ''
        mvIntegrableExpSet μ) ≤ ((z + c : ℝ) : EReal) := sSup_le fun _ ⟨η, hη, h⟩ ↦ h ▸ by
      have hζ : η - θ ∈ mvIntegrableExpSet (mvTilt μ θ) := by
        rw [mem_mvIntegrableExpSet_mvTilt_iff hθ, add_sub_cancel]; exact hη
      have hlt : gτ (η - θ) < (z : EReal) := (le_sSup (mem_image_of_mem gτ hζ)).trans_lt hz
      dsimp only [gτ] at hlt; rw [hshift (η - θ) hζ, add_sub_cancel] at hlt
      exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hlt])
    exact (EReal.sub_le_sub hS_le le_rfl).trans_eq (by rw [← EReal.coe_sub]; simp [c])

end RateFunction

/-! ### One-dimensional bridge, exponential distribution, and Gaussian closed form -/

section BridgeAndExamples

/-- Pushforward along `euclideanFinOneEquiv` preserves `integrableExpSet`. -/
theorem mem_mvIntegrableExpSet_map_euclideanFinOneEquiv_iff (μ : Measure ℝ) (t : ℝ) :
    euclideanFinOneEquiv t ∈ mvIntegrableExpSet (μ.map euclideanFinOneEquiv) ↔
      t ∈ integrableExpSet id μ := by
  rw [mem_mvIntegrableExpSet_iff,
    integrable_map_measure (by fun_prop) euclideanFinOneEquiv.continuous.measurable.aemeasurable]
  simp only [integrableExpSet, mem_ofPred_eq, id_eq, Function.comp_def,
    euclideanFinOneEquiv.inner_map_map, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `mvCgf` of `μ.map euclideanFinOneEquiv` agrees with univariate `cgf id μ`. -/
theorem mvCgf_map_euclideanFinOneEquiv (μ : Measure ℝ) (t : ℝ) :
    mvCgf (μ.map euclideanFinOneEquiv) (euclideanFinOneEquiv t) = cgf id μ t := by
  rw [mvCgf_def, cgf, mgf,
    integral_map euclideanFinOneEquiv.continuous.measurable.aemeasurable (by fun_prop)]
  simp only [id_eq, euclideanFinOneEquiv.inner_map_map, RCLike.inner_apply, conj_trivial, mul_comm]

/-- 1D bridge (`ℝ` to `EuclideanSpace ℝ (Fin 1)`): `mvCramerRate` equals univariate `cramerRate`. -/
theorem mvCramerRate_map_euclideanFinOneEquiv (μ : Measure ℝ) (x : ℝ) :
    mvCramerRate (μ.map euclideanFinOneEquiv) (euclideanFinOneEquiv x) = cramerRate id μ x := by
  have hterm (t : ℝ) : ⟪euclideanFinOneEquiv t, euclideanFinOneEquiv x⟫_ℝ -
      mvCgf (μ.map euclideanFinOneEquiv) (euclideanFinOneEquiv t) = t * x - cgf id μ t := by
    rw [mvCgf_map_euclideanFinOneEquiv, euclideanFinOneEquiv.inner_map_map]; simp [mul_comm]
  rw [mvCramerRate_def, cramerRate_def]; congr 1; ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [← euclideanFinOneEquiv_apply_zero_eq θ] at hθ ⊢
    exact ⟨θ 0, (mem_mvIntegrableExpSet_map_euclideanFinOneEquiv_iff μ (θ 0)).mp hθ, by
      dsimp only; rw [hterm]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨euclideanFinOneEquiv t,
      (mem_mvIntegrableExpSet_map_euclideanFinOneEquiv_iff μ t).mpr ht, by dsimp only; rw [hterm]⟩

/-- 1D bridge (`EuclideanSpace ℝ (Fin 1)` to `ℝ`): `mvCramerRate ν x = cramerRate (· 0) ν (x 0)`. -/
theorem mvCramerRate_fin_one_eq_cramerRate (ν : Measure (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) :
    mvCramerRate ν x = cramerRate (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ν (x 0) := by
  have hmap : (ν.map euclideanFinOneEquiv.symm).map euclideanFinOneEquiv = ν := by
    rw [Measure.map_map euclideanFinOneEquiv.continuous.measurable
      euclideanFinOneEquiv.symm.continuous.measurable]; simp
  conv_lhs => rw [← hmap, ← euclideanFinOneEquiv_apply_zero_eq x]
  rw [mvCramerRate_map_euclideanFinOneEquiv,
    cramerRate_id_map euclideanFinOneEquiv.symm.continuous.measurable.aemeasurable]; rfl

/-- For `x > 0`, the Cramér rate of `expMeasure r` (`r > 0`) is `r * x - 1 - log (r * x)`. -/
theorem cramerRate_id_expMeasure_of_pos {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    cramerRate id (expMeasure r) x = ENNReal.ofReal (r * x - 1 - Real.log (r * x)) := by
  rw [cramerRate_def, TauCeti.Probability.integrableExpSet_id_expMeasure hr]
  have hopt : r - x⁻¹ ∈ Iio r := by simp [inv_pos.mpr hx]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨r - x⁻¹, hopt, ?_⟩)
  · rintro _ ⟨t, ht, rfl⟩; dsimp only
    have hrt : 0 < r - t := sub_pos.mpr ht
    rw [TauCeti.Probability.cgf_id_expMeasure hr ht]; refine ENNReal.ofReal_le_ofReal ?_
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hrt hx)
    rw [log_mul hrt.ne' hx.ne'] at hlog
    rw [log_div hr.ne' hrt.ne', log_mul hr.ne' hx.ne']; nlinarith
  · dsimp only; rw [TauCeti.Probability.cgf_id_expMeasure hr hopt]
    congr 1; rw [show r - (r - x⁻¹) = x⁻¹ by ring, div_inv_eq_mul]; field_simp [hx.ne']

/-- For `x ≤ 0`, the Cramér rate of `expMeasure r` (`r > 0`) is `∞`. -/
theorem cramerRate_id_expMeasure_of_nonpos {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : x ≤ 0) :
    cramerRate id (expMeasure r) x = ∞ := by
  rw [cramerRate_def, TauCeti.Probability.integrableExpSet_id_expMeasure hr]
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_); lift b to ℝ≥0 using hb.ne_top
  let t : ℝ := r * (1 - exp ((b : ℝ) + 1))
  have ht_neg : t < 0 := mul_neg_of_pos_of_neg hr (sub_neg.mpr (one_lt_exp_iff.mpr (by positivity)))
  have ht_mem : t ∈ Iio r := ht_neg.trans hr
  have hcgf : cgf id (expMeasure r) t = -((b : ℝ) + 1) := by
    rw [TauCeti.Probability.cgf_id_expMeasure hr ht_mem, show r - t = r * exp ((b : ℝ) + 1) by
      dsimp only [t]; ring, div_mul_cancel_left₀ hr.ne', log_inv, log_exp]
  refine lt_sSup_iff.mpr ⟨_, mem_image_of_mem _ ht_mem, ?_⟩
  rw [hcgf, ← ENNReal.ofReal_coe_nnreal]
  have htx : 0 ≤ t * x := mul_nonneg_of_nonpos_of_nonpos ht_neg.le hx
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [b.coe_nonneg])).mpr (by linarith)

/-- Complete closed form of the Cramér rate function of `expMeasure r` (`r > 0`). -/
@[simp] theorem cramerRate_id_expMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cramerRate id (expMeasure r) x =
      if 0 < x then ENNReal.ofReal (r * x - 1 - Real.log (r * x)) else ∞ := by
  split_ifs with hx
  · exact cramerRate_id_expMeasure_of_pos hr hx
  · exact cramerRate_id_expMeasure_of_nonpos hr (not_lt.mp hx)

/-- Closed form of `mvCramerRate` for `gaussianReal m v` (`v ≠ 0`) mapped to `Fin 1`. -/
@[simp] theorem mvCramerRate_map_euclideanFinOneEquiv_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin 1)) :
    mvCramerRate ((gaussianReal m v).map euclideanFinOneEquiv) x =
      ENNReal.ofReal ((x 0 - m) ^ 2 / (2 * (v : ℝ))) := by
  conv_lhs => rw [← euclideanFinOneEquiv_apply_zero_eq x]
  rw [mvCramerRate_map_euclideanFinOneEquiv, cramerRate_id_gaussianReal m hv]

end BridgeAndExamples

/-! ### Multivariate Chernoff bound, compact upper bound, and exponential tightness -/

section UpperBoundAndTightness

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}

private lemma tendsto_inv_add_one_nnreal :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)

private lemma eventually_pos_inv_add_one_nnreal :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
  Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity)

private lemma ereal_inv_nonneg (n : ℕ) : (0 : EReal) ≤ ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) :=
  EReal.coe_nonneg.mpr (by positivity)

/-- Non-asymptotic multivariate Chernoff bound for empirical means on half-spaces. -/
theorem prob_mvEmpiricalMean_inner_ge_le [IsProbabilityMeasure μ]
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ mvIntegrableExpSet μ) (n : ℕ) (c : ℝ) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n)) {y | c ≤ ⟪θ, y⟫_ℝ} ≤
      ENNReal.ofReal (exp (-(((n : ℝ) + 1) * (c - mvCgf μ θ)))) := by
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | c ≤ ⟪θ, y⟫_ℝ} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  rw [Measure.map_apply (measurable_mvSampleMean n) hmeas]
  let Q := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let A := mvSampleMean n ⁻¹' {y | c ≤ ⟪θ, y⟫_ℝ}
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmarkov : ENNReal.ofReal (exp (((n : ℝ) + 1) * c)) * Q A ≤
      ENNReal.ofReal (exp (((n : ℝ) + 1) * mvCgf μ θ)) :=
    calc _ = ∫⁻ _ in A, ENNReal.ofReal (exp (((n : ℝ) + 1) * c)) ∂Q := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in A, ∏ i : Fin (n + 1), ENNReal.ofReal (exp ⟪θ, y i⟫_ℝ) ∂Q :=
          setLIntegral_mono' (measurable_mvSampleMean n hmeas) fun y hy ↦ by
            rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum]
            refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
            have hy' : c ≤ ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ⟪θ, y i⟫_ℝ := by
              simpa [A, inner_mvSampleMean] using hy
            rw [inv_mul_eq_div, le_div_iff₀' hn] at hy'; linarith
      _ ≤ ∫⁻ y, ∏ i : Fin (n + 1), ENNReal.ofReal (exp ⟪θ, y i⟫_ℝ) ∂Q :=
          setLIntegral_le_lintegral A _
      _ = ENNReal.ofReal (exp (((n : ℝ) + 1) * mvCgf μ θ)) := by
          have hmeas_f : ∀ _i : Fin (n + 1),
              AEMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (exp ⟪θ, u⟫_ℝ)) μ :=
            fun _ ↦ (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
              (by fun_prop : Continuous fun u ↦ ⟪θ, u⟫_ℝ))).measurable.aemeasurable
          dsimp only [Q]
          rw [TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin (n + 1) ↦ μ) hmeas_f,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ofReal_integral_eq_lintegral_ofReal hθ (ae_of_all _ fun _ ↦ (exp_pos _).le),
            ← exp_mvCgf hθ, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul]
          push_cast; rfl
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top]
  refine hmarkov.trans_eq ?_; rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

private lemma ereal_mul_log_prob_inner_ge_le [IsProbabilityMeasure μ]
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ mvIntegrableExpSet μ) (n : ℕ) (c : ℝ) :
    ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) *
      ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n))
        {y | c ≤ ⟪θ, y⟫_ℝ}) ≤ -((c - mvCgf μ θ : ℝ) : EReal) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := ENNReal.log_monotone (prob_mvEmpiricalMean_inner_ge_le hθ n c)
  rw [ENNReal.log_ofReal_of_pos (exp_pos _), log_exp] at hlog
  refine (mul_le_mul_of_nonneg_left hlog (ereal_inv_nonneg n)).trans_eq ?_
  simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, ← EReal.coe_mul, ← EReal.coe_neg]
  congr 1; field_simp [hn.ne']

/-- Unconditional compact-set upper bound for multivariate empirical means. -/
theorem limsup_mvEmpiricalMean_isCompact_le (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) *
      ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n)) K)) atTop ≤
      -(↑(sInf (mvCramerRate μ '' K)) : EReal) := by
  let ν n := (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n)
  have hprob (n : ℕ) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mvSampleMean n).aemeasurable).mpr
      inferInstance
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzneg
  · exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (ereal_inv_nonneg n)
        (ENNReal.log_le_zero_iff.mpr (prob_le_one (μ := ν n))))).trans (EReal.coe_nonneg.mpr hz0)
  · let α : ℝ := -z; have hα_pos : 0 < α := neg_pos.mpr hzneg
    have hα_lt : ENNReal.ofReal α < sInf (mvCramerRate μ '' K) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hα_pos.le]
      exact EReal.neg_lt_neg_iff.mp (by simpa [α, EReal.coe_neg] using hz)
    have hex (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) :
        ∃ θ ∈ mvIntegrableExpSet μ, α < ⟪θ, x⟫_ℝ - mvCgf μ θ := by
      obtain ⟨_, ⟨θ, hθ, rfl⟩, hlt⟩ :=
        lt_sSup_iff.mp (mvCramerRate_def μ x ▸ hα_lt.trans_le (sInf_le (mem_image_of_mem _ hx)))
      exact ⟨θ, hθ, by_contra fun hle ↦ hlt.not_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hle))⟩
    classical
    choose θ hθ_mem hθ_gt using hex
    let U x : Set (EuclideanSpace ℝ (Fin d)) :=
      if hx : x ∈ K then {y | α < ⟪θ x hx, y⟫_ℝ - mvCgf μ (θ x hx)} else ∅
    have hU_open (x : EuclideanSpace ℝ (Fin d)) : IsOpen (U x) := by
      dsimp only [U]; split_ifs; exacts [isOpen_lt continuous_const (by fun_prop), isOpen_empty]
    obtain ⟨t, htK, ht_fin, ht_cover⟩ := hK.elim_finite_subcover_image (fun x _ ↦ hU_open x)
      fun x hx ↦ mem_biUnion hx (by simp only [U, dite_eq_left hx, mem_ofPred_eq]; exact hθ_gt x hx)
    have hbi := limsup_mul_log_measure_biUnion_finset tendsto_inv_add_one_nnreal
      eventually_pos_inv_add_one_nnreal ν ht_fin.toFinset U
    simp only [NNReal.coe_inv] at hbi
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (by simpa using ht_cover))) (ereal_inv_nonneg n))).trans
      (hbi.le.trans (Finset.sup_le fun x hx ↦ limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ ?_)))
    have hxK : x ∈ K := htK (ht_fin.mem_toFinset.mp hx)
    have hsub : U x ⊆ {y | α + mvCgf μ (θ x hxK) ≤ ⟪θ x hxK, y⟫_ℝ} := fun y hy ↦ by
      simp only [U, dite_eq_left hxK, mem_ofPred_eq] at hy
      change α + mvCgf μ (θ x hxK) ≤ ⟪θ x hxK, y⟫_ℝ; linarith
    have hsimp : -((α + mvCgf μ (θ x hxK) - mvCgf μ (θ x hxK) : ℝ) : EReal) = (z : EReal) := by
      rw [add_sub_cancel_right, ← EReal.coe_neg]; simp [α]
    exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (ereal_inv_nonneg n)).trans (hsimp ▸ ereal_mul_log_prob_inner_ge_le (hθ_mem x hxK) n _)

/-- Exponential tightness of multivariate empirical means when
`0 ∈ interior (mvIntegrableExpSet μ)`. -/
theorem isExponentiallyTight_mvEmpiricalMean [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n)) := by
  rw [isExponentiallyTight_def]
  let ν n := (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n)
  obtain ⟨δ, hδ, C, _, hmem, hbd⟩ := exists_coord_basis_mem_and_bound h0
  intro M; let L : ℝ := ((M : ℝ) + 1 + C) / δ; let R : ℝ := (d : ℝ) * L
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
  let A : Fin d ⊕ Fin d → Set (EuclideanSpace ℝ (Fin d))
    | Sum.inl i => {y | δ * L ≤ ⟪δ • EuclideanSpace.single i (1 : ℝ), y⟫_ℝ}
    | Sum.inr i => {y | δ * L ≤ ⟪(-δ) • EuclideanSpace.single i (1 : ℝ), y⟫_ℝ}
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)), A s := fun y hy ↦ by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    obtain ⟨i, hi⟩ : ∃ i : Fin d, L < |y i| := by
      by_contra hall; push Not at hall
      exact hy.not_ge ((norm_le_sum_abs_coords y).trans
        ((Finset.sum_le_sum fun i _ ↦ hall i).trans_eq (by simp [R])))
    rcases le_total 0 (y i) with hyi | hyi
    · refine mem_biUnion (Finset.mem_univ (Sum.inl i)) ?_
      simp only [A, mem_ofPred_eq, inner_smul_left, conj_trivial, EuclideanSpace.inner_single_left,
        map_one, one_mul]; rw [abs_of_nonneg hyi] at hi; exact mul_le_mul_of_nonneg_left hi.le hδ.le
    · refine mem_biUnion (Finset.mem_univ (Sum.inr i)) ?_
      simp only [A, mem_ofPred_eq, inner_smul_left, conj_trivial, EuclideanSpace.inner_single_left,
        map_one, one_mul]; rw [abs_of_nonpos hyi] at hi; nlinarith
  have hbi := limsup_mul_log_measure_biUnion_finset tendsto_inv_add_one_nnreal
    eventually_pos_inv_add_one_nnreal ν Finset.univ A
  refine lt_of_le_of_lt ((limsup_le_limsup (Eventually.of_forall fun n ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
      (by exact_mod_cast NNReal.coe_nonneg ((n + 1 : ℝ≥0)⁻¹)))).trans (hbi.le.trans ?_)) (by
    rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith) :
      ((-((M : ℝ) + 1) : ℝ) : EReal) < -((M : ℝ) : EReal))
  have hδL : δ * L = (M : ℝ) + 1 + C := mul_div_cancel₀ _ hδ.ne'
  refine Finset.sup_le fun s _ ↦
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  rw [NNReal.coe_inv]
  cases s with
  | inl i =>
    refine (ereal_mul_log_prob_inner_ge_le (hmem i).1 n (δ * L)).trans ?_
    rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith [(hbd i).1])
  | inr i =>
    refine (ereal_mul_log_prob_inner_ge_le (hmem i).2 n (δ * L)).trans ?_
    rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith [(hbd i).2])

end UpperBoundAndTightness

/-! ### Open-set lower bound via Gaussian-penalty truncated tilting -/

section LowerBound

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}

private lemma norm_exp_inner_le_of_mem_closedBall {M : ℝ} (θ y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M) :
    ‖Real.exp ⟪θ, y⟫_ℝ‖ ≤ exp (‖θ‖ * max M 0) := by
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  exact (le_abs_self _).trans <| (abs_real_inner_le_norm θ y).trans <|
    mul_le_mul_of_nonneg_left (hy.trans (le_max_left M 0)) (norm_nonneg θ)

private lemma integrableOn_exp_inner_closedBall [IsFiniteMeasure μ] (M : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp ⟪θ, y⟫_ℝ)
      (Metric.closedBall 0 M) μ :=
  (integrableOn_const (C := exp (‖θ‖ * max M 0)) (hs := by finiteness)).mono' (by fun_prop)
    ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun y hy ↦
      norm_exp_inner_le_of_mem_closedBall θ y hy)

private lemma setIntegral_exp_closedBall_pos [IsFiniteMeasure μ] {M : ℝ}
    (hq : 0 < μ (Metric.closedBall 0 M)) (θ : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ y in Metric.closedBall 0 M, Real.exp ⟪θ, y⟫_ℝ ∂μ := by
  have : NeZero (μ.restrict (Metric.closedBall 0 M)) := ⟨fun h0 ↦ by
    have h1 := congrArg (· (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M)) h0
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_self,
      FunLike.coe_zero, Pi.zero_apply] at h1; exact hq.ne' h1⟩
  exact integral_exp_pos (integrableOn_exp_inner_closedBall M θ)

private lemma continuous_setIntegral_exp_inner_closedBall [IsFiniteMeasure μ] (M : ℝ) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
      ∫ y in Metric.closedBall 0 M, Real.exp ⟪θ, y⟫_ℝ ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦
    continuousAt_of_dominated (μ := μ.restrict (Metric.closedBall 0 M))
      (bound := fun _ ↦ exp ((‖θ₀‖ + 1) * max M 0)) (Eventually.of_forall fun _ ↦ by fun_prop) ?_
      (integrable_const _) (ae_of_all _ fun _ ↦ by fun_prop)
  filter_upwards [Metric.ball_mem_nhds θ₀ zero_lt_one] with θ hθ
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
  have hθn : ‖θ‖ ≤ ‖θ₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    have := norm_add_le (θ - θ₀) θ₀; rw [sub_add_cancel] at this; linarith
  exact (norm_exp_inner_le_of_mem_closedBall θ y hy).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθn (le_max_right M 0)))

private lemma cond_closedBall_isProb [IsFiniteMeasure μ] {M : ℝ}
    (hq : 0 < μ (Metric.closedBall 0 M)) :
    IsProbabilityMeasure ((μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M)) :=
  ⟨by simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hq.ne' (measure_ne_top _ _)⟩

private lemma cond_closedBall_supp [IsFiniteMeasure μ] {M : ℝ}
    (hq : 0 < μ (Metric.closedBall 0 M)) :
    ((μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M))
      (Metric.closedBall 0 M) = 1 := by
  change (μ (Metric.closedBall 0 M))⁻¹ * (μ.restrict (Metric.closedBall 0 M)) _ = 1
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_self]
  exact ENNReal.inv_mul_cancel hq.ne' (measure_ne_top _ _)

private lemma log_setIntegral_closedBall_eq [IsFiniteMeasure μ] {M : ℝ}
    (hq : 0 < μ (Metric.closedBall 0 M)) (θ : EuclideanSpace ℝ (Fin d)) :
    log (∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ) =
      log (μ (Metric.closedBall 0 M)).toReal +
        mvCgf ((μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M)) θ := by
  have hq_r : 0 < (μ (Metric.closedBall 0 M)).toReal :=
    ENNReal.toReal_pos hq.ne' (measure_ne_top _ _)
  rw [mvCgf_def, show ∫ y, exp ⟪θ, y⟫_ℝ ∂((μ (Metric.closedBall 0 M))⁻¹ •
        μ.restrict (Metric.closedBall 0 M)) = (μ (Metric.closedBall 0 M)).toReal⁻¹ *
        ∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ by
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul],
    log_mul (inv_pos.mpr hq_r).ne' (setIntegral_exp_closedBall_pos hq θ).ne', log_inv]; ring

private lemma mvIntegrableExpSet_of_closedBall_support {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] {M : ℝ} (hsupp : ν (Metric.closedBall 0 M) = 1) :
    mvIntegrableExpSet ν = univ :=
  eq_univ_of_forall fun θ ↦ (integrable_const (exp (‖θ‖ * max M 0))).mono' (by fun_prop)
    ((ae_iff.mpr ((prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mpr hsupp)).mono
      fun y hy ↦ norm_exp_inner_le_of_mem_closedBall θ y hy)

private lemma mv_chebyshev_ball_lower {τ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure τ] {M : ℝ}
    (hae : ∀ᵐ u ∂τ, u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hmean : ∫ u, u ∂τ = y₀) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ENNReal.ofReal (1 - (d : ℝ) * M ^ 2 / (((n : ℝ) + 1) * (ρ / ((d : ℝ) + 1)) ^ 2)) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ τ)
        {y : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ‖mvSampleMean n y - y₀‖ < ρ} := by
  let Q := Measure.pi (fun _ : Fin (n + 1) ↦ τ)
  let B : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) := {y | ‖mvSampleMean n y - y₀‖ < ρ}
  have hB : MeasurableSet B :=
    (isOpen_lt (((continuous_mvSampleMean n).sub continuous_const).norm)
      continuous_const).measurableSet
  let η : ℝ := ρ / ((d : ℝ) + 1); have hη : 0 < η := div_pos hρ (by positivity)
  have hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) τ :=
    (integrable_const M).mono' measurable_id.aestronglyMeasurable
      (hae.mono fun u hu ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
  have hsub : Bᶜ ⊆ ⋃ j : Fin d, {y : Fin (n + 1) → EuclideanSpace ℝ (Fin d) |
      η ≤ |(∑ i : Fin (n + 1), y i j) / (Fintype.card (Fin (n + 1)) : ℝ) - ∫ u, u j ∂τ|} := by
    intro y hy; rw [mem_compl_iff, mem_ofPred_eq, not_lt] at hy
    obtain ⟨j, hj⟩ : ∃ j : Fin d, η ≤ |(mvSampleMean n y - y₀) j| := by
      by_contra hall; push Not at hall
      have hsum : ∑ j : Fin d, |(mvSampleMean n y - y₀) j| ≤ (d : ℝ) * η :=
        (Finset.sum_le_sum fun j _ ↦ (hall j).le).trans_eq (by simp)
      have hlt : (d : ℝ) * η < ρ := by
        dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      exact hy.not_gt ((norm_le_sum_abs_coords _).trans_lt (hsum.trans_lt hlt))
    have hmj : ∫ u, u j ∂τ = y₀ j := by
      simpa [EuclideanSpace.inner_single_left, hmean] using
        integral_inner_eq hint (EuclideanSpace.single j (1 : ℝ))
    have hsumj : (∑ i : Fin (n + 1), y i) j = ∑ i : Fin (n + 1), y i j := by
      have h := inner_sum (𝕜 := ℝ) Finset.univ (fun i ↦ y i) (EuclideanSpace.single j (1 : ℝ))
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h; exact h
    refine mem_iUnion.mpr ⟨j, ?_⟩; rw [mem_ofPred_eq, hmj]; convert hj using 2
    simp only [PiLp.sub_apply, mvSampleMean_def, PiLp.smul_apply, smul_eq_mul,
      Fintype.card_fin, div_eq_inv_mul, Nat.cast_add, Nat.cast_one, hsumj]
  have hcompl : Q Bᶜ ≤ ENNReal.ofReal ((d : ℝ) * M ^ 2 / (((n : ℝ) + 1) * η ^ 2)) := by
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le Q _).trans ?_)
    have hterm (j : Fin d) : Q {y | η ≤ |(∑ i : Fin (n + 1), y i j) /
        (Fintype.card (Fin (n + 1)) : ℝ) - ∫ u, u j ∂τ|} ≤
        ENNReal.ofReal (M ^ 2 / (((n : ℝ) + 1) * η ^ 2)) := by
      have hae_j : ∀ᵐ u ∂τ, u j ∈ Icc (-M) M := hae.mono fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        exact abs_le.mp ((PiLp.norm_apply_le u j).trans hu)
      have hmj : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable
      have hvar : Var[fun u : EuclideanSpace ℝ (Fin d) ↦ u j; τ] ≤ M ^ 2 :=
        (variance_le_sq_of_bounded hae_j hmj.aemeasurable).trans_eq (by ring)
      refine (TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin (n + 1))
        (memLp_of_bounded hae_j hmj.aestronglyMeasurable 2) hη).trans
        (ENNReal.ofReal_le_ofReal ?_)
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; gcongr
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_div_assoc']
  rw [ENNReal.ofReal_sub 1 (by positivity), tsub_le_iff_right, ENNReal.ofReal_one,
    ← measure_univ (μ := Q), ← measure_add_measure_compl hB]
  exact add_le_add le_rfl hcompl

private lemma tilted_ball_lower_bound [IsProbabilityMeasure μ] {M : ℝ}
    (hq_pos : 0 < μ (Metric.closedBall 0 M)) {θ y₀ : EuclideanSpace ℝ (Fin d)}
    (hmean : ∫ u, u ∂(mvTilt ((μ (Metric.closedBall 0 M))⁻¹ •
      μ.restrict (Metric.closedBall 0 M)) θ) = y₀) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ENNReal.ofReal (exp (-(((n : ℝ) + 1) *
      (⟪θ, y₀⟫_ℝ - log (∫ u in Metric.closedBall 0 M, exp ⟪θ, u⟫_ℝ ∂μ) + ‖θ‖ * ρ))) *
      (1 - (d : ℝ) * M ^ 2 / (((n : ℝ) + 1) * (ρ / ((d : ℝ) + 1)) ^ 2))) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        {y : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ‖mvSampleMean n y - y₀‖ < ρ} := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M; let q := μ K
  have hq_top : q ≠ ∞ := measure_ne_top μ K
  have hq_r : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
  let ν := q⁻¹ • μ.restrict K; have : IsProbabilityMeasure ν := cond_closedBall_isProb hq_pos
  have hν_supp : ν K = 1 := cond_closedBall_supp hq_pos
  have hθ_mem : θ ∈ mvIntegrableExpSet ν := by
    rw [mvIntegrableExpSet_of_closedBall_support hν_supp]; trivial
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ⟪θ, u⟫_ℝ
  let τ := mvTilt ν θ; have : IsProbabilityMeasure τ := isProbabilityMeasure_mvTilt hθ_mem
  have hν_wd : ν = τ.withDensity (fun u ↦ ENNReal.ofReal (exp (-(⟪θ, u⟫_ℝ - mvCgf ν θ)))) := by
    ext A hA
    rw [show ν A = (τ.tilted (-f)) A by dsimp only [τ]; rw [mvTilt_def, tilted_neg_same hθ_mem],
      tilted_apply' _ _ hA, withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun u _ ↦ ?_
    have hint_neg : ∫ v, exp ((-f) v) ∂τ = (∫ v, exp ⟪θ, v⟫_ℝ ∂ν)⁻¹ := by
      dsimp only [τ]; rw [mvTilt_def, integral_exp_tilted]; simp [f, add_neg_cancel]
    rw [hint_neg, div_inv_eq_mul, ← exp_mvCgf hθ_mem, ← exp_add]; congr 2; dsimp [f]; ring
  have hpi_wd : Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
      (Measure.pi (fun _ : Fin (n + 1) ↦ τ)).withDensity
        (fun y ↦ ∏ i : Fin (n + 1), ENNReal.ofReal (exp (-(⟪θ, y i⟫_ℝ - mvCgf ν θ)))) := by
    have : SigmaFinite (τ.withDensity
        (fun u ↦ ENNReal.ofReal (exp (-(⟪θ, u⟫_ℝ - mvCgf ν θ))))) := by
      rw [← hν_wd]; infer_instance
    conv_lhs => rw [hν_wd]
    exact TauCeti.pi_withDensity (fun _ : Fin (n + 1) ↦ τ) (fun _ ↦ by fun_prop)
  let B : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) := {y | ‖mvSampleMean n y - y₀‖ < ρ}
  have hB : MeasurableSet B :=
    (isOpen_lt (((continuous_mvSampleMean n).sub continuous_const).norm)
      continuous_const).measurableSet
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hae_τ : ∀ᵐ u ∂τ, u ∈ K := (tilted_absolutelyContinuous ν _).ae_le
    (ae_iff.mpr ((prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mpr hν_supp))
  have hν_B : ENNReal.ofReal (exp (-(((n : ℝ) + 1) * (⟪θ, y₀⟫_ℝ - mvCgf ν θ + ‖θ‖ * ρ))) *
        (1 - (d : ℝ) * M ^ 2 / (((n : ℝ) + 1) * (ρ / ((d : ℝ) + 1)) ^ 2))) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ ν) B :=
    calc _ ≤ ENNReal.ofReal (exp (-(((n : ℝ) + 1) * (⟪θ, y₀⟫_ℝ - mvCgf ν θ + ‖θ‖ * ρ)))) *
            Measure.pi (fun _ : Fin (n + 1) ↦ τ) B := by
          rw [ENNReal.ofReal_mul (exp_pos _).le]
          exact mul_le_mul_right (mv_chebyshev_ball_lower hae_τ hmean hρ n) _
      _ ≤ ∫⁻ y in B, ∏ i : Fin (n + 1), ENNReal.ofReal (exp (-(⟪θ, y i⟫_ℝ - mvCgf ν θ)))
            ∂Measure.pi (fun _ : Fin (n + 1) ↦ τ) := by
          rw [← setLIntegral_const]; refine setLIntegral_mono' hB fun y hy ↦ ?_
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum]
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          have hs : (∑ i : Fin (n + 1), -(⟪θ, y i⟫_ℝ - mvCgf ν θ)) =
              -(((n : ℝ) + 1) * (⟪θ, mvSampleMean n y⟫_ℝ - mvCgf ν θ)) := by
            rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, inner_mvSampleMean]; push_cast; field_simp [hn.ne']
          rw [hs, neg_le_neg_iff]; refine mul_le_mul_of_nonneg_left ?_ hn.le
          have hcs : ⟪θ, mvSampleMean n y⟫_ℝ - ⟪θ, y₀⟫_ℝ ≤ ‖θ‖ * ρ := by
            rw [← inner_sub_right]
            exact (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <|
              mul_le_mul_of_nonneg_left hy.le (norm_nonneg θ)
          linarith
      _ = Measure.pi (fun _ : Fin (n + 1) ↦ ν) B := by rw [hpi_wd, withDensity_apply _ hB]
  have hpi_le : q ^ (n + 1) * Measure.pi (fun _ : Fin (n + 1) ↦ ν) B ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ μ) B := by
    have hsm : Measure.pi (fun _ : Fin (n + 1) ↦ μ.restrict K) =
        q ^ (n + 1) • Measure.pi (fun _ : Fin (n + 1) ↦ ν) := Measure.pi_eq fun s _ ↦ by
      simp only [smul_apply, Measure.pi_pi, smul_eq_mul]
      simp_rw [show ∀ A : Set (EuclideanSpace ℝ (Fin d)), (μ.restrict K) A = q * ν A from fun A ↦ by
        change (μ.restrict K) A = q * (q⁻¹ * (μ.restrict K) A)
        rw [← mul_assoc, ENNReal.mul_inv_cancel hq_pos.ne' hq_top, one_mul]]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (show q ^ (n + 1) * Measure.pi (fun _ : Fin (n + 1) ↦ ν) B =
      Measure.pi (fun _ : Fin (n + 1) ↦ μ.restrict K) B by rw [hsm]; rfl).trans_le
      ((Measure.restrict_pi_pi (fun _ : Fin (n + 1) ↦ μ) (fun _ ↦ K)) ▸ Measure.restrict_le_self B)
  have hq_pow : q ^ (n + 1) = ENNReal.ofReal (exp (((n : ℝ) + 1) * log q.toReal)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hq_top]
    rw [← ENNReal.ofReal_pow hq_r.le]; conv_lhs => rw [← Real.exp_log hq_r]
    rw [← exp_natCast_mul]; push_cast; rfl
  refine le_trans ?_ ((mul_le_mul_right hν_B (q ^ (n + 1))).trans hpi_le)
  rw [hq_pow, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc, ← exp_add, log_setIntegral_closedBall_eq hq_pos]
  exact le_of_eq (congrArg (· * _) (congrArg exp (by ring)))

private lemma tilted_mean_of_gaussian_max [IsProbabilityMeasure μ] {M σ : ℝ}
    (hq : 0 < μ (Metric.closedBall 0 M)) {x θ_star : EuclideanSpace ℝ (Fin d)}
    (hmax : ∀ θ : EuclideanSpace ℝ (Fin d),
      ⟪θ, x⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ) - (σ ^ 2 / 2) * ‖θ‖ ^ 2 ≤
      ⟪θ_star, x⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ_star, y⟫_ℝ ∂μ) -
        (σ ^ 2 / 2) * ‖θ_star‖ ^ 2) :
    ∫ y, y ∂(mvTilt ((μ (Metric.closedBall 0 M))⁻¹ •
      μ.restrict (Metric.closedBall 0 M)) θ_star) = x - (σ ^ 2) • θ_star := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M
  let ν := (μ K)⁻¹ • μ.restrict K; have : IsProbabilityMeasure ν := cond_closedBall_isProb hq
  have hdom_ν : mvIntegrableExpSet ν = univ :=
    mvIntegrableExpSet_of_closedBall_support (cond_closedBall_supp hq)
  let τ := mvTilt ν θ_star
  have : IsProbabilityMeasure τ := isProbabilityMeasure_mvTilt (by simp [hdom_ν])
  have hdom_τ : mvIntegrableExpSet τ = univ := mvIntegrableExpSet_of_closedBall_support <|
    (prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mp
      ((tilted_absolutelyContinuous ν _)
        ((prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mpr
          (cond_closedBall_supp hq)))
  have hτ_int := integrable_id_of_zero_mem_interior_mvIntegrableExpSet (μ := τ) (by simp [hdom_τ])
  have hinner_eq (v : EuclideanSpace ℝ (Fin d)) :
      ⟪v, ∫ y, y ∂τ⟫_ℝ = ⟪v, x - (σ ^ 2) • θ_star⟫_ℝ := by
    let ψ : ℝ → ℝ := fun t ↦ ⟪θ_star + t • v, x⟫_ℝ -
      log (∫ y in K, exp ⟪θ_star + t • v, y⟫_ℝ ∂μ) - (σ ^ 2 / 2) * ‖θ_star + t • v‖ ^ 2
    have hmax0 : IsLocalMax ψ 0 :=
      Eventually.of_forall fun t ↦ by simpa [ψ] using hmax (θ_star + t • v)
    have h0_v := zero_mem_interior_integrableExpSet_inner (μ := τ) (by simp [hdom_τ]) v
    have hderiv_cgf : HasDerivAt (cgf (fun y ↦ ⟪v, y⟫_ℝ) τ) ⟪v, ∫ y, y ∂τ⟫_ℝ 0 := by
      have hd := (analyticAt_cgf h0_v).differentiableAt.hasDerivAt
      rwa [deriv_cgf_zero h0_v, probReal_univ, div_one, integral_inner_eq hτ_int v] at hd
    have hψ_eq : ψ = fun t ↦ (⟪θ_star, x⟫_ℝ + t * ⟪v, x⟫_ℝ) -
        (log (μ K).toReal + mvCgf ν θ_star + cgf (fun y ↦ ⟪v, y⟫_ℝ) τ t) -
        (σ ^ 2 / 2) * (‖θ_star‖ ^ 2 + 2 * t * ⟪θ_star, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) := by
      ext t; dsimp only [ψ]
      rw [inner_add_left, inner_smul_left, conj_trivial, log_setIntegral_closedBall_eq hq,
        show mvCgf ν (θ_star + t • v) = mvCgf ν θ_star + mvCgf τ (t • v) by
          rw [mvCgf_mvTilt (by simp [hdom_ν]) (by simp [hdom_ν])]; ring,
        mvCgf_smul, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
    have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪θ_star, x⟫_ℝ + t * ⟪v, x⟫_ℝ) ⟪v, x⟫_ℝ 0 := by
      simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪v, x⟫_ℝ).const_add ⟪θ_star, x⟫_ℝ
    have hd2 : HasDerivAt (fun t : ℝ ↦ log (μ K).toReal + mvCgf ν θ_star +
        cgf (fun y ↦ ⟪v, y⟫_ℝ) τ t) ⟪v, ∫ y, y ∂τ⟫_ℝ 0 :=
      hderiv_cgf.const_add (log (μ K).toReal + mvCgf ν θ_star)
    have hd3 : HasDerivAt (fun t : ℝ ↦ (σ ^ 2 / 2) *
        (‖θ_star‖ ^ 2 + 2 * t * ⟪θ_star, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2)) (σ ^ 2 * ⟪θ_star, v⟫_ℝ) 0 := by
      have hq1 : HasDerivAt (fun t : ℝ ↦ ‖θ_star‖ ^ 2 + 2 * t * ⟪θ_star, v⟫_ℝ)
          (2 * ⟪θ_star, v⟫_ℝ) 0 := by
        simpa [mul_one] using
          (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ⟪θ_star, v⟫_ℝ).const_add (‖θ_star‖ ^ 2)
      have hq2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ‖v‖ ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)
      convert ((hq1.add hq2).const_mul (σ ^ 2 / 2)) using 1; ring
    have h0_eq := hmax0.hasDerivAt_eq_zero
      (show HasDerivAt ψ (⟪v, x⟫_ℝ - ⟪v, ∫ y, y ∂τ⟫_ℝ - σ ^ 2 * ⟪θ_star, v⟫_ℝ) 0 by
        rw [hψ_eq]; exact (hd1.sub hd2).sub hd3)
    rw [real_inner_comm v θ_star] at h0_eq; rw [inner_sub_right, inner_smul_right]; linarith
  exact sub_eq_zero.mp
    (inner_self_eq_zero (𝕜 := ℝ).mp (by rw [inner_sub_right, hinner_eq, sub_self]))

private lemma exists_truncation_gaussian_max [IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ≥0}
    (hr₀ : ∀ θ ∈ mvIntegrableExpSet μ, ⟪θ, x⟫_ℝ - mvCgf μ θ ≤ (r₀ : ℝ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (M σ : ℝ) (θ_star : EuclideanSpace ℝ (Fin d)), 0 < μ (Metric.closedBall 0 M) ∧
      (∀ θ : EuclideanSpace ℝ (Fin d),
        ⟪θ, x⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ) - (σ ^ 2 / 2) * ‖θ‖ ^ 2 ≤
        ⟪θ_star, x⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ_star, y⟫_ℝ ∂μ) -
          (σ ^ 2 / 2) * ‖θ_star‖ ^ 2) ∧
      ⟪θ_star, x⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ_star, y⟫_ℝ ∂μ) -
        (σ ^ 2 / 2) * ‖θ_star‖ ^ 2 < (r₀ : ℝ) + ε ∧ σ ^ 2 * ‖θ_star‖ < δ / 2 := by
  obtain ⟨M₀, hq₀⟩ : ∃ M₀ : ℕ, 0 < μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (M₀ : ℝ)) :=
    lt_iSup_iff.mp (by
      have hu : (⋃ k : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ)) = univ := by
        ext y; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
        exact exists_nat_ge ‖y‖
      have hmono : Monotone fun k : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ) :=
        fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
      rw [← hmono.measure_iUnion, hu, measure_univ]; exact zero_lt_one)
  let u : ℝ := (r₀ : ℝ) + ε; have hu_pos : 0 < u := by positivity
  let σ : ℝ := δ / (4 * (u + 1)); have hσ : 0 < σ := div_pos hδ (by positivity)
  let K (k : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((M₀ + k : ℕ) : ℝ)
  have hK_mono : Monotone K := fun _ _ h ↦
    Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_left h M₀)
  have hq_pos (k : ℕ) : 0 < μ (K k) :=
    hq₀.trans_le (measure_mono (by simpa [K] using hK_mono (Nat.zero_le k)))
  have hq_r (k : ℕ) : 0 < (μ (K k)).toReal := ENNReal.toReal_pos (hq_pos k).ne' (measure_ne_top _ _)
  let F (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ y in K k, exp ⟪θ, y⟫_ℝ ∂μ
  have hF_pos (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : 0 < F k θ :=
    setIntegral_exp_closedBall_pos (hq_pos k) θ
  have hF_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (θ : EuclideanSpace ℝ (Fin d)) : F k₁ θ ≤ F k₂ θ :=
    setIntegral_mono_set (integrableOn_exp_inner_closedBall _ θ)
      (ae_of_all _ fun _ ↦ (exp_pos _).le) (Eventually.of_forall (hK_mono hk))
  let f (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ := log (F k θ)
  have hf_cont (k : ℕ) : Continuous (f k) :=
    (continuous_setIntegral_exp_inner_closedBall _).log fun θ ↦ (hF_pos k θ).ne'
  have hf_lower (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
      log (μ (K 0)).toReal - (M₀ : ℝ) * ‖θ‖ ≤ f k θ := by
    have hF0 : (μ (K 0)).toReal * exp (-((M₀ : ℝ) * ‖θ‖)) ≤ F 0 θ := by
      rw [show (μ (K 0)).toReal * exp (-((M₀ : ℝ) * ‖θ‖)) =
          ∫ _ in K 0, exp (-((M₀ : ℝ) * ‖θ‖)) ∂μ by
        rw [setIntegral_const, smul_eq_mul, Measure.real]]
      exact setIntegral_mono_on (integrableOn_const (by finiteness))
        (integrableOn_exp_inner_closedBall _ θ) Metric.isClosed_closedBall.measurableSet
        fun y hy ↦ exp_le_exp.mpr (by
          have hy' : ‖y‖ ≤ (M₀ : ℝ) := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
          nlinarith [neg_abs_le ⟪θ, y⟫_ℝ, abs_real_inner_le_norm θ y, norm_nonneg θ, norm_nonneg y])
    have hl := log_le_log (mul_pos (hq_r 0) (exp_pos _)) (hF0.trans (hF_mono (Nat.zero_le k) θ))
    rw [log_mul (hq_r 0).ne' (exp_pos _).ne', log_exp] at hl; linarith
  let Φ (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪θ, x⟫_ℝ - f k θ - (σ ^ 2 / 2) * ‖θ‖ ^ 2
  have hΦ_cont (k : ℕ) : Continuous (Φ k) :=
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).sub (hf_cont k)).sub
      (continuous_const.mul (continuous_norm.pow 2))
  have hq_le1 (k : ℕ) : (μ (K k)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
  have hΦ0 (k : ℕ) : 0 ≤ Φ k 0 := by
    dsimp only [Φ, f, F]; rw [inner_zero_left, norm_zero]
    have : ∫ _ in K k, exp 0 ∂μ = (μ (K k)).toReal := by simp [Measure.real]
    simp only [inner_zero_left, this]; linarith [log_nonpos (hq_r k).le (hq_le1 k)]
  let A : ℝ := ‖x‖ + (M₀ : ℝ); let B : ℝ := -log (μ (K 0)).toReal
  have hB : 0 ≤ B := neg_nonneg.mpr (log_nonpos (hq_r 0).le (hq_le1 0))
  let Rσ : ℝ := max 1 ((2 / σ ^ 2) * (A + B + 1))
  have hΦ_neg (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (hθ : Rσ < ‖θ‖) : Φ k θ < 0 := by
    have hθ1 : 1 < ‖θ‖ := (le_max_left _ _).trans_lt hθ
    have hquad : A + B + 1 < (σ ^ 2 / 2) * ‖θ‖ := by
      have hmul := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hθ)
        (by positivity : 0 < σ ^ 2 / 2)
      rwa [show σ ^ 2 / 2 * (2 / σ ^ 2 * (A + B + 1)) = A + B + 1 by field_simp [hσ.ne']] at hmul
    have hinner : ⟪θ, x⟫_ℝ ≤ ‖θ‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm θ x)
    have hsq : A * ‖θ‖ + B < (σ ^ 2 / 2) * ‖θ‖ ^ 2 := by
      nlinarith [mul_lt_mul_of_pos_right hquad (zero_lt_one.trans hθ1)]
    dsimp only [Φ, A, B] at hsq ⊢; linarith [hf_lower k θ]
  let C (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {θ | u ≤ ⟪θ, x⟫_ℝ - f k θ}
  have hC_disj : Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rσ) (⋂ k : ℕ, C k) := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro θ ⟨_, hθ⟩; rw [mem_iInter] at hθ
    have hmct : (⨆ k : ℕ, ENNReal.ofReal (F k θ)) = ∫⁻ y, ENNReal.ofReal (exp ⟪θ, y⟫_ℝ) ∂μ := by
      let g (k : ℕ) := (K k).indicator
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (exp ⟪θ, z⟫_ℝ))
      simp_rw [show ∀ k, ENNReal.ofReal (F k θ) = ∫⁻ y, g k y ∂μ from fun k ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_inner_closedBall _ θ)
          (ae_of_all _ fun _ ↦ (exp_pos _).le)]
        exact (lintegral_indicator Metric.isClosed_closedBall.measurableSet _).symm]
      rw [← lintegral_iSup (fun _ ↦ (by fun_prop : Measurable _).indicator
            Metric.isClosed_closedBall.measurableSet)
          (fun _ _ h y ↦ indicator_le_indicator_of_subset (hK_mono h) (fun _ ↦ bot_le) y)]
      refine lintegral_congr fun y ↦ le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ y) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
      exact le_iSup_of_le N (by rw [indicator_of_mem (show y ∈ K N by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hN.trans (by exact_mod_cast Nat.le_add_left N M₀))])
    have hlt : ENNReal.ofReal (exp (⟪θ, x⟫_ℝ - u)) < ∫⁻ y, ENNReal.ofReal (exp ⟪θ, y⟫_ℝ) ∂μ := by
      by_cases hi : θ ∈ mvIntegrableExpSet μ
      · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (exp_pos _).le),
          ← exp_mvCgf hi]
        exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mpr
          (exp_lt_exp.mpr (by linarith [hr₀ θ hi]))
      · rw [show ∫⁻ y, ENNReal.ofReal (exp ⟪θ, y⟫_ℝ) ∂μ = ∞ from by_contra fun hne ↦ hi <|
          (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
            (ae_of_all _ fun _ ↦ (exp_pos _).le)).mp hne]; exact ENNReal.ofReal_lt_top
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp (hmct ▸ hlt)
    have hl := log_lt_log (exp_pos _) ((ENNReal.ofReal_lt_ofReal_iff (hF_pos k θ)).mp hk)
    rw [log_exp] at hl; have hCk : u ≤ ⟪θ, x⟫_ℝ - f k θ := hθ k; dsimp only [f] at hCk; linarith
  obtain ⟨u_fin, hu_disj⟩ := (isCompact_closedBall 0 Rσ).elim_finite_subfamily_closed C
    (fun k ↦ isClosed_le continuous_const
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).sub (hf_cont k))) hC_disj
  let k : ℕ := u_fin.sup id
  have hg_lt (θ : EuclideanSpace ℝ (Fin d))
      (hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rσ) : ⟪θ, x⟫_ℝ - f k θ < u :=
    lt_of_not_ge fun hge ↦ hu_disj.le_bot ⟨hθ, mem_biInter fun m hm ↦ by
      have hm' := log_le_log (hF_pos m θ) (hF_mono (Finset.le_sup (f := id) hm) θ)
      change u ≤ ⟪θ, x⟫_ℝ - log (F m θ)
      have hge' : u ≤ ⟪θ, x⟫_ℝ - log (F (u_fin.sup id) θ) := hge; linarith⟩
  obtain ⟨θ_star, hθ_ball, hmax_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Rσ).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (zero_le_one.trans (le_max_left _ _))⟩ (hΦ_cont k).continuousOn
  have hθ_global (θ : EuclideanSpace ℝ (Fin d)) : Φ k θ ≤ Φ k θ_star := by
    by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rσ
    · exact hmax_ball hθ
    · exact (hΦ_neg k θ
        (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ))).le.trans
        ((hΦ0 k).trans (hmax_ball (Metric.mem_closedBall_self
          (zero_le_one.trans (le_max_left _ _)))))
  refine ⟨((M₀ + k : ℕ) : ℝ), σ, θ_star, hq_pos k, hθ_global, ?_, ?_⟩
  · linarith [hg_lt θ_star hθ_ball, show 0 ≤ (σ ^ 2 / 2) * ‖θ_star‖ ^ 2 by positivity]
  · have hquad_lt : (σ ^ 2 / 2) * ‖θ_star‖ ^ 2 < u := by
      have h0le : 0 ≤ Φ k θ_star := (hΦ0 k).trans (hθ_global 0)
      dsimp only [Φ] at h0le; linarith [hg_lt θ_star hθ_ball]
    have h2 : 2 * σ ^ 2 * u < (δ / 2) ^ 2 := by
      dsimp only [σ]
      rw [show 2 * (δ / (4 * (u + 1))) ^ 2 * u = (2 * u * δ ^ 2) / (16 * (u + 1) ^ 2) by
        field_simp [show (u + 1) ≠ 0 by positivity]; ring, div_lt_iff₀ (by positivity)]
      have : u < (u + 1) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hδ]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      calc (σ ^ 2 * ‖θ_star‖) ^ 2 = 2 * σ ^ 2 * ((σ ^ 2 / 2) * ‖θ_star‖ ^ 2) := by ring
        _ < 2 * σ ^ 2 * u := mul_lt_mul_of_pos_left hquad_lt (by positivity)
        _ < (δ / 2) ^ 2 := h2)

private lemma mv_ball_liminf_ge [IsProbabilityMeasure μ] (x : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 < δ) :
    -(mvCramerRate μ x : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log (Measure.pi (fun _ : Fin (n + 1) ↦ μ)
          {y : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ‖mvSampleMean n y - x‖ < δ})) atTop := by
  by_cases hI_top : mvCramerRate μ x = ∞
  · rw [hI_top, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
  lift mvCramerRate μ x to ℝ≥0 using hI_top with r₀ hr₀
  have hr₀_bd (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ mvIntegrableExpSet μ) :
      ⟪θ, x⟫_ℝ - mvCgf μ θ ≤ (r₀ : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff r₀.coe_nonneg).mp
      (ENNReal.ofReal_coe_nnreal ▸ hr₀ ▸ le_sSup ⟨θ, hθ, rfl⟩)
  change -(((r₀ : ℝ) : EReal)) ≤ _; rw [← EReal.coe_neg]
  refine le_of_forall_lt fun w hw ↦ ?_
  obtain ⟨ε, hε, hwε⟩ : ∃ ε > 0, w < (-(((r₀ : ℝ) + 2 * ε) : ℝ) : EReal) := by
    cases w with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
    | top => exact (not_top_lt hw).elim
    | coe w_r =>
      have hw' := EReal.coe_lt_coe_iff.mp hw
      exact ⟨(-(r₀ : ℝ) - w_r) / 3, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨M, σ, θ_star, hq_pos, hmax, hΦ_lt, hnorm_lt⟩ :=
    exists_truncation_gaussian_max hr₀_bd hδ hε
  let y₀ := x - (σ ^ 2) • θ_star; have hmean := tilted_mean_of_gaussian_max hq_pos hmax
  let ρ : ℝ := min (δ / 2) (ε / (‖θ_star‖ + 1))
  have hρ : 0 < ρ := lt_min (half_pos hδ) (div_pos hε (by positivity))
  have hθ_ρ : ‖θ_star‖ * ρ ≤ ε :=
    (mul_le_mul (by linarith) (min_le_right _ _) hρ.le (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hball_sub (n : ℕ) :
      {y : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ‖mvSampleMean n y - y₀‖ < ρ} ⊆
        {y | ‖mvSampleMean n y - x‖ < δ} := fun y hy ↦ by
    have htri := norm_add_le (mvSampleMean n y - y₀) (y₀ - x)
    rw [show (mvSampleMean n y - y₀) + (y₀ - x) = mvSampleMean n y - x by abel] at htri
    have hyx : ‖y₀ - x‖ = σ ^ 2 * ‖θ_star‖ := by
      dsimp only [y₀]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg σ)]
    have hy' : ‖mvSampleMean n y - y₀‖ < ρ := hy
    change ‖mvSampleMean n y - x‖ < δ; linarith [min_le_left (δ / 2) (ε / (‖θ_star‖ + 1))]
  have hexp_le : ⟪θ_star, y₀⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ_star, y⟫_ℝ ∂μ) +
      ‖θ_star‖ * ρ ≤ (r₀ : ℝ) + 2 * ε := by
    have hident : ⟪θ_star, y₀⟫_ℝ = ⟪θ_star, x⟫_ℝ - σ ^ 2 * ‖θ_star‖ ^ 2 := by
      dsimp only [y₀]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [show 0 ≤ (σ ^ 2 / 2) * ‖θ_star‖ ^ 2 by positivity]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (d : ℝ) * M ^ 2 / (ρ / ((d : ℝ) + 1)) ^ 2)
  let g_seq (n : ℕ) : EReal :=
    ((-((r₀ : ℝ) + 2 * ε) + (((n : ℝ) + 1)⁻¹ * log (1 / 2)) : ℝ) : EReal)
  have hg_lim : Tendsto g_seq atTop (𝓝 ((-(((r₀ : ℝ) + 2 * ε) : ℝ) : EReal))) :=
    (continuous_coe_real_ereal.tendsto _).comp (by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
          (log (1 / 2))).const_add _)
  refine hwε.trans_le (hg_lim.liminf_eq ▸ liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : 0 < (ρ / ((d : ℝ) + 1)) ^ 2 := sq_pos_of_pos (div_pos hρ (by positivity))
  have hhalf : (1 : ℝ) / 2 ≤ 1 - (d : ℝ) * M ^ 2 / (((n : ℝ) + 1) * (ρ / ((d : ℝ) + 1)) ^ 2) := by
    have h1 := (div_lt_iff₀ hden).mp
      (hN₀.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
    have h2 : (d : ℝ) * M ^ 2 / (((n : ℝ) + 1) * (ρ / ((d : ℝ) + 1)) ^ 2) < 1 / 2 :=
      (div_lt_div_iff₀ (mul_pos hn_pos hden) zero_lt_two).mpr (by linarith)
    linarith
  have hmeas_ge : ENNReal.ofReal (exp (-(((n : ℝ) + 1) * ((r₀ : ℝ) + 2 * ε))) * (1 / 2)) ≤
      Measure.pi (fun _ : Fin (n + 1) ↦ μ) {y | ‖mvSampleMean n y - x‖ < δ} := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((tilted_ball_lower_bound (μ := μ) hq_pos hmean hρ n).trans (measure_mono (hball_sub n)))
    refine mul_le_mul (exp_le_exp.mpr ?_) hhalf (by norm_num) (exp_pos _).le
    rw [neg_le_neg_iff]; exact mul_le_mul_of_nonneg_left hexp_le hn_pos.le
  have hlog_ge := ENNReal.log_monotone hmeas_ge
  rw [ENNReal.log_ofReal_of_pos (mul_pos (exp_pos _) (by norm_num)),
    log_mul (exp_pos _).ne' (by norm_num), log_exp] at hlog_ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_ge (ereal_inv_nonneg n))
  simp only [g_seq, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, ← EReal.coe_mul]
  exact EReal.coe_le_coe_iff.mpr (by field_simp [hn_pos.ne']; linarith)

/-- Unconditional open-set lower bound for multivariate empirical means. -/
theorem le_liminf_mvEmpiricalMean_isOpen (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) :
    -(↑(sInf (mvCramerRate μ '' G)) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n)) G)) atTop := by
  rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
  refine le_iInf fun x ↦ ?_
  rw [EReal.coe_ennreal_iInf]; refine le_iInf fun hxG ↦ EReal.neg_le.mp ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG x hxG
  refine (mv_ball_liminf_ge x hδ).trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
  refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) (ereal_inv_nonneg n)
  rw [Measure.map_apply (measurable_mvSampleMean n) hG.measurableSet]
  exact measure_mono fun y hy ↦ hball (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

/-- Unconditional multivariate weak Cramér LDP for every probability measure `μ`. -/
theorem hasWeakLDP_mvEmpiricalMean (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    HasWeakLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n))
      (mvCramerRate μ) where
  lowerSemicontinuous := lowerSemicontinuous_mvCramerRate μ
  lower_bound _ hG := le_liminf_mvEmpiricalMean_isOpen μ hG
  upper_bound _ hK := limsup_mvEmpiricalMean_isCompact_le μ hK

/-- Multivariate Cramér's Large Deviation Theorem under `0 ∈ interior (mvIntegrableExpSet μ)`. -/
theorem hasLDP_mvEmpiricalMean [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n))
      (mvCramerRate μ) :=
  (hasWeakLDP_mvEmpiricalMean μ).hasLDP_of_isExponentiallyTight tendsto_inv_add_one_nnreal
    (isExponentiallyTight_mvEmpiricalMean h0)

end LowerBound

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: standard Gaussian mapped to `EuclideanSpace ℝ (Fin 1)` satisfies `HasLDP`. -/
theorem hasLDP_mvEmpiricalMean_gaussianReal :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (gaussianReal 0 1).map euclideanFinOneEquiv
    IsProbabilityMeasure μ ∧ 0 ∈ interior (mvIntegrableExpSet μ) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (mvSampleMean n))
        (mvCramerRate μ) := by
  intro μ
  have hprob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    euclideanFinOneEquiv.continuous.measurable.aemeasurable).mpr inferInstance
  have hdom : mvIntegrableExpSet μ = univ := eq_univ_of_forall fun θ ↦ by
    rw [← euclideanFinOneEquiv_apply_zero_eq θ, mem_mvIntegrableExpSet_map_euclideanFinOneEquiv_iff]
    simp [integrableExpSet_id_gaussianReal]
  have h0 : 0 ∈ interior (mvIntegrableExpSet μ) := by simp [hdom]
  exact ⟨hprob, h0, hasLDP_mvEmpiricalMean h0⟩

/-- Negative sharpness witness: Cauchy measure mapped to `Fin 1` fails
`0 ∈ interior (mvIntegrableExpSet _)`. -/
theorem not_zero_mem_interior_mvIntegrableExpSet_cauchyMeasure :
    (0 : EuclideanSpace ℝ (Fin 1)) ∉
      interior (mvIntegrableExpSet ((cauchyMeasure 0 1).map euclideanFinOneEquiv)) := by
  have hdom : mvIntegrableExpSet ((cauchyMeasure 0 1).map euclideanFinOneEquiv) = {0} := by
    ext θ; conv_lhs => rw [← euclideanFinOneEquiv_apply_zero_eq θ]
    rw [mem_mvIntegrableExpSet_map_euclideanFinOneEquiv_iff,
      TauCeti.Probability.integrableExpSet_id_cauchyMeasure 0 one_ne_zero,
      mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun h0 ↦ by rw [← euclideanFinOneEquiv_apply_zero_eq θ, h0, map_zero],
      fun h0 ↦ by simp [h0]⟩
  rw [hdom]; intro h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : euclideanFinOneEquiv (r / 2) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))) :=
    hball (by rw [Metric.mem_ball, dist_zero_right, euclideanFinOneEquiv.norm_map,
      Real.norm_of_nonneg (half_pos hr).le]; exact half_lt_self hr)
  have h0' : r / 2 = 0 := by
    simpa using congrArg euclideanFinOneEquiv.symm (mem_singleton_iff.mp hmem)
  linarith

/-- Negative good-rate witness: Cauchy measure mapped to `Fin 1` has identically zero
`mvCramerRate`, which is not a good rate function. -/
theorem not_isGoodRateFunction_mvCramerRate_cauchyMeasure :
    ¬ IsGoodRateFunction (mvCramerRate ((cauchyMeasure 0 1).map euclideanFinOneEquiv)) := by
  intro hgood
  have huniv : {x : EuclideanSpace ℝ (Fin 1) |
      mvCramerRate ((cauchyMeasure 0 1).map euclideanFinOneEquiv) x ≤ 0} = univ := by
    ext x; simp only [mem_ofPred_eq, mem_univ, iff_true, nonpos_iff_eq_zero]
    rw [← euclideanFinOneEquiv_apply_zero_eq x, mvCramerRate_map_euclideanFinOneEquiv,
      cramerRate_id_cauchyMeasure_eq_zero 0 one_ne_zero]
  have hcomp := (huniv ▸ hgood.isCompact_sublevel 0 (by simp)).image
    euclideanFinOneEquiv.symm.continuous
  exact noncompact_univ ℝ (hcomp.of_isClosed_subset isClosed_univ
    fun t _ ↦ ⟨euclideanFinOneEquiv t, trivial, by simp⟩)

/-- Positive and negative separation witnesses for `IsGoodRateFunction` on `Fin 1`. -/
theorem exists_isGoodRateFunction_and_not_isGoodRateFunction_mvCramerRate :
    (∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
        IsProbabilityMeasure μ ∧ IsGoodRateFunction (mvCramerRate μ)) ∧
      (∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
        IsProbabilityMeasure μ ∧ ¬ IsGoodRateFunction (mvCramerRate μ)) := by
  obtain ⟨hprob_g, h0_g, _⟩ := hasLDP_mvEmpiricalMean_gaussianReal
  exact ⟨⟨(gaussianReal 0 1).map euclideanFinOneEquiv, hprob_g,
      isGoodRateFunction_mvCramerRate h0_g⟩,
    ⟨(cauchyMeasure 0 1).map euclideanFinOneEquiv,
      (Measure.isProbabilityMeasure_map_iff
        euclideanFinOneEquiv.continuous.measurable.aemeasurable).mpr inferInstance,
      not_isGoodRateFunction_mvCramerRate_cauchyMeasure⟩⟩

end Witnesses

end ProbabilityTheory
