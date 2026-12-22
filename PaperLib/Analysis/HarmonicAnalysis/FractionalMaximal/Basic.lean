module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import TauCeti.MeasureTheory.Integral.Average

/-!
# Fractional Maximal Operators: Definitions, Measurability, and Riesz Domination

This module defines centered and uncentered fractional maximal operators
(`MeasureTheory.fractionalMaximalFunction` and `MeasureTheory.uncenteredFractionalMaximalFunction`)
on pseudometric measure spaces, develops their algebraic calculus (order-`0` specialization,
monotonicity, `μ`-a.e. congruence, homogeneity, and subadditivity), proves rational-radius
reduction, lower semicontinuity, measurability, and doubling comparability, and establishes
pointwise domination by `TauCeti.rieszPotential`.

## Main declarations

* `MeasureTheory.fractionalMaximalFunction`, `MeasureTheory.uncenteredFractionalMaximalFunction`:
  centered and uncentered fractional maximal operators of order `α : ℝ`, with `_def`,
  `MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction`,
  `MeasureTheory.mul_setLAverage_le_uncenteredFractionalMaximalFunction`,
  `MeasureTheory.fractionalMaximalFunction_le`,
  `MeasureTheory.uncenteredFractionalMaximalFunction_le`,
  `MeasureTheory.lt_fractionalMaximalFunction_iff`,
  `MeasureTheory.lt_uncenteredFractionalMaximalFunction_iff`, `@[simp]` `_zero_order`, `_zero`,
  `_enorm`, `_const_smul`, `_mono_ae`, `_congr_ae`, and `_add_le`.
* `MeasureTheory.fractionalMaximalFunction_le_uncenteredFractionalMaximalFunction`,
  `MeasureTheory.fractionalMaximalFunction_eq_iSup_rat`,
  `MeasureTheory.lowerSemicontinuous_uncenteredFractionalMaximalFunction`,
  `MeasureTheory.measurable_uncenteredFractionalMaximalFunction`,
  `MeasureTheory.measurable_fractionalMaximalFunction_of_sFinite`,
  `MeasureTheory.IsDoublingMeasureWith.uncenteredFractionalMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.measurable_fractionalMaximalFunction`: rational-radius
  reduction, lower semicontinuity, measurability, and `2 ^ (-α) * D ^ 3` doubling comparability.
* `MeasureTheory.fractionalMaximalFunction_le_rieszPotential`,
  `MeasureTheory.uncenteredFractionalMaximalFunction_le_two_rpow_mul_fractionalMaximalFunction`,
  `MeasureTheory.uncenteredFractionalMaximalFunction_le_rieszPotential`: centered–uncentered
  comparability and pointwise domination by `TauCeti.rieszPotential` on additive Haar spaces.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Centered and Uncentered Fractional Maximal Operators (`def:ha-fractional-maximal`) -/

section Definitions

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']
  {μ : Measure X} {α : ℝ} {f : X → F} {g : X → F'} {x c : X} {r : ℝ} {a t : ℝ≥0∞}

/-- The *centered fractional maximal function* of order `α : ℝ` of `f : X → F` with respect to `μ`:
`M_{μ, α} f(x) = ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ`. -/
noncomputable def fractionalMaximalFunction (μ : Measure X) (α : ℝ) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ

/-- The *uncentered fractional maximal function* of order `α : ℝ` of `f : X → F` with respect to
`μ`: the supremum of `ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ` over all open balls
`ball c r` (`0 < r`) containing `x`. -/
noncomputable def uncenteredFractionalMaximalFunction (μ : Measure X) (α : ℝ) (f : X → F)
    (x : X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ) (_ : 0 < r) (_ : x ∈ ball c r),
    ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ

theorem fractionalMaximalFunction_def (μ : Measure X) (α : ℝ) (f : X → F) (x : X) :
    fractionalMaximalFunction μ α f x = ⨆ r > 0, ENNReal.ofReal (r ^ α) *
      ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := rfl

theorem uncenteredFractionalMaximalFunction_def (μ : Measure X) (α : ℝ) (f : X → F) (x : X) :
    uncenteredFractionalMaximalFunction μ α f x =
      ⨆ (c : X) (r : ℝ) (_ : 0 < r) (_ : x ∈ ball c r),
        ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ := rfl

/-- Every positive-radius ball average around `x` weighted by `r ^ α` is at most
`fractionalMaximalFunction μ α f x`. -/
theorem mul_setLAverage_le_fractionalMaximalFunction (μ : Measure X) (α : ℝ) (f : X → F) (x : X)
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ fractionalMaximalFunction μ α f x :=
  le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) ↦
    ENNReal.ofReal (s ^ α) * ⨍⁻ y in ball x s, ‖f y‖ₑ ∂μ) r hr

/-- Every ball average over `ball c r` containing `x` weighted by `r ^ α` is at most
`uncenteredFractionalMaximalFunction μ α f x`. -/
theorem mul_setLAverage_le_uncenteredFractionalMaximalFunction (μ : Measure X) (α : ℝ) (f : X → F)
    (hx : x ∈ ball c r) :
    ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ ≤
      uncenteredFractionalMaximalFunction μ α f x :=
  le_iSup₂_of_le c r (le_iSup₂_of_le (pos_of_mem_ball hx) hx le_rfl)

/-- Elimination bound for `fractionalMaximalFunction`. -/
theorem fractionalMaximalFunction_le
    (h : ∀ r : ℝ, 0 < r → ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ a) :
    fractionalMaximalFunction μ α f x ≤ a := iSup₂_le h

/-- Elimination bound for `uncenteredFractionalMaximalFunction`. -/
theorem uncenteredFractionalMaximalFunction_le
    (h : ∀ (c : X) (r : ℝ), 0 < r → x ∈ ball c r →
      ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ ≤ a) :
    uncenteredFractionalMaximalFunction μ α f x ≤ a := iSup₂_le fun c r ↦ iSup₂_le (h c r)

/-- Superlevel characterization for `fractionalMaximalFunction`. -/
theorem lt_fractionalMaximalFunction_iff : t < fractionalMaximalFunction μ α f x ↔
    ∃ r : ℝ, 0 < r ∧ t < ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
  simp only [fractionalMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- Superlevel characterization for `uncenteredFractionalMaximalFunction`. -/
theorem lt_uncenteredFractionalMaximalFunction_iff :
    t < uncenteredFractionalMaximalFunction μ α f x ↔ ∃ (c : X) (r : ℝ), 0 < r ∧ x ∈ ball c r ∧
      t < ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ := by
  simp only [uncenteredFractionalMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- At order `α = 0`, `fractionalMaximalFunction` coincides with `TauCeti.maximalFunction`. -/
@[simp, grind =] theorem fractionalMaximalFunction_zero_order (μ : Measure X) (f : X → F) :
    fractionalMaximalFunction μ 0 f = TauCeti.maximalFunction μ f := by
  ext x; rw [fractionalMaximalFunction_def, TauCeti.maximalFunction_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by simp

/-- At order `α = 0`, `uncenteredFractionalMaximalFunction` coincides with
`TauCeti.uncenteredMaximalFunction`. -/
@[simp, grind =]
theorem uncenteredFractionalMaximalFunction_zero_order (μ : Measure X) (f : X → F) :
    uncenteredFractionalMaximalFunction μ 0 f = TauCeti.uncenteredMaximalFunction μ f := by
  ext x
  exact le_antisymm
    (uncenteredFractionalMaximalFunction_le fun _ _ _ hx ↦ by
      simpa using TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hx)
    (TauCeti.uncenteredMaximalFunction_le fun _ _ hx ↦ by
      simpa using mul_setLAverage_le_uncenteredFractionalMaximalFunction μ 0 f hx)

/-- Pointwise monotonicity of `fractionalMaximalFunction` under `μ`-a.e. norm bounds. -/
theorem fractionalMaximalFunction_mono_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    fractionalMaximalFunction μ α f x ≤ fractionalMaximalFunction μ α g x :=
  fractionalMaximalFunction_le fun _ hr ↦
    (mul_le_mul_right (setLAverage_mono_ae _ h) _).trans
      (mul_setLAverage_le_fractionalMaximalFunction μ α g x hr)

/-- Pointwise monotonicity of `uncenteredFractionalMaximalFunction` under `μ`-a.e. norm bounds. -/
theorem uncenteredFractionalMaximalFunction_mono_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    uncenteredFractionalMaximalFunction μ α f x ≤ uncenteredFractionalMaximalFunction μ α g x :=
  uncenteredFractionalMaximalFunction_le fun _ _ _ hx ↦
    (mul_le_mul_right (setLAverage_mono_ae _ h) _).trans
      (mul_setLAverage_le_uncenteredFractionalMaximalFunction μ α g hx)

/-- `μ`-almost everywhere extended-norm congruence of `fractionalMaximalFunction`. -/
theorem fractionalMaximalFunction_congr_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    fractionalMaximalFunction μ α f x = fractionalMaximalFunction μ α g x :=
  le_antisymm (fractionalMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.le))
    (fractionalMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.ge))

/-- `μ`-almost everywhere extended-norm congruence of `uncenteredFractionalMaximalFunction`. -/
theorem uncenteredFractionalMaximalFunction_congr_ae (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    uncenteredFractionalMaximalFunction μ α f x = uncenteredFractionalMaximalFunction μ α g x :=
  le_antisymm (uncenteredFractionalMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.le))
    (uncenteredFractionalMaximalFunction_mono_ae (h.mono fun _ hy ↦ hy.ge))

@[simp] theorem fractionalMaximalFunction_enorm (μ : Measure X) (α : ℝ) (f : X → F) :
    fractionalMaximalFunction μ α (fun y ↦ ‖f y‖ₑ) = fractionalMaximalFunction μ α f :=
  funext fun _ ↦ fractionalMaximalFunction_congr_ae (.of_forall fun _ ↦ by simp)

@[simp] theorem uncenteredFractionalMaximalFunction_enorm (μ : Measure X) (α : ℝ) (f : X → F) :
    uncenteredFractionalMaximalFunction μ α (fun y ↦ ‖f y‖ₑ) =
      uncenteredFractionalMaximalFunction μ α f :=
  funext fun _ ↦ uncenteredFractionalMaximalFunction_congr_ae (.of_forall fun _ ↦ by simp)

@[simp, grind =]
theorem fractionalMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (μ : Measure X) (α : ℝ) (k : 𝕜) (f : X → F) (x : X) :
    fractionalMaximalFunction μ α (k • f) x = ‖k‖ₑ * fractionalMaximalFunction μ α f x := by
  rw [fractionalMaximalFunction_def, fractionalMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

@[simp, grind =]
theorem uncenteredFractionalMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (μ : Measure X) (α : ℝ) (k : 𝕜) (f : X → F) (x : X) :
    uncenteredFractionalMaximalFunction μ α (k • f) x =
      ‖k‖ₑ * uncenteredFractionalMaximalFunction μ α f x := by
  rw [uncenteredFractionalMaximalFunction_def, uncenteredFractionalMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
    rw [laverage_eq', laverage_eq', lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

section Subadditive

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G] {f₁ f₂ : X → G}

@[simp, grind =] theorem fractionalMaximalFunction_zero (μ : Measure X) (α : ℝ) (x : X) :
    fractionalMaximalFunction μ α (0 : X → G) x = 0 :=
  le_antisymm (fractionalMaximalFunction_le fun _ _ ↦ by simp) zero_le

@[simp, grind =] theorem uncenteredFractionalMaximalFunction_zero (μ : Measure X) (α : ℝ) (x : X) :
    uncenteredFractionalMaximalFunction μ α (0 : X → G) x = 0 :=
  le_antisymm (uncenteredFractionalMaximalFunction_le fun _ _ _ _ ↦ by simp) zero_le

omit [PseudoMetricSpace X] in
private lemma mul_setLAverage_add_le (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) (s : Set X) :
    ENNReal.ofReal (r ^ α) * ⨍⁻ y in s, ‖(f₁ + f₂) y‖ₑ ∂μ ≤
      ENNReal.ofReal (r ^ α) * ⨍⁻ y in s, ‖f₁ y‖ₑ ∂μ +
        ENNReal.ofReal (r ^ α) * ⨍⁻ y in s, ‖f₂ y‖ₑ ∂μ := by
  refine (mul_le_mul_right (setLAverage_mono_ae _
    (.of_forall fun y ↦ eNorm_add_le (f₁ y) (f₂ y))) _).trans_eq ?_
  rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, lintegral_add_left' hf₁.restrict,
    ENNReal.add_div, mul_add]

/-- Subadditivity of `fractionalMaximalFunction`. -/
theorem fractionalMaximalFunction_add_le (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ) (x : X) :
    fractionalMaximalFunction μ α (f₁ + f₂) x ≤
      fractionalMaximalFunction μ α f₁ x + fractionalMaximalFunction μ α f₂ x :=
  fractionalMaximalFunction_le fun _ hr ↦ (mul_setLAverage_add_le hf₁ _).trans
    (add_le_add (mul_setLAverage_le_fractionalMaximalFunction μ α f₁ x hr)
      (mul_setLAverage_le_fractionalMaximalFunction μ α f₂ x hr))

/-- Subadditivity of `uncenteredFractionalMaximalFunction`. -/
theorem uncenteredFractionalMaximalFunction_add_le (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) μ)
    (x : X) :
    uncenteredFractionalMaximalFunction μ α (f₁ + f₂) x ≤
      uncenteredFractionalMaximalFunction μ α f₁ x +
        uncenteredFractionalMaximalFunction μ α f₂ x :=
  uncenteredFractionalMaximalFunction_le fun _ _ _ hx ↦ (mul_setLAverage_add_le hf₁ _).trans
    (add_le_add (mul_setLAverage_le_uncenteredFractionalMaximalFunction μ α f₁ hx)
      (mul_setLAverage_le_uncenteredFractionalMaximalFunction μ α f₂ hx))

end Subadditive

end Definitions

/-! ### 2. Measurability, Doubling Comparability, and Riesz Domination
(`prop:ha-fractional-maximal-riesz`) -/

section MeasurabilityAndComparability

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- The centered fractional maximal operator is pointwise bounded above by the uncentered fractional
maximal operator. -/
theorem fractionalMaximalFunction_le_uncenteredFractionalMaximalFunction (μ : Measure X) (α : ℝ)
    (f : X → F) (x : X) :
    fractionalMaximalFunction μ α f x ≤ uncenteredFractionalMaximalFunction μ α f x :=
  fractionalMaximalFunction_le fun _ hr ↦
    mul_setLAverage_le_uncenteredFractionalMaximalFunction μ α f (mem_ball_self hr)

/-- Rational-radius reduction of `fractionalMaximalFunction`: on any pseudometric measure space,
the supremum over all `r > 0` equals the supremum over positive rationals `q : ℚ` (`0 < q`). -/
theorem fractionalMaximalFunction_eq_iSup_rat (μ : Measure X) (α : ℝ) (f : X → F) (x : X) :
    fractionalMaximalFunction μ α f x =
      ⨆ (q : ℚ) (_ : 0 < q),
        ENNReal.ofReal ((q : ℝ) ^ α) * ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ := by
  let S : ℝ≥0∞ :=
    ⨆ (q : ℚ) (_ : 0 < q), ENNReal.ofReal ((q : ℝ) ^ α) * ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_)
    (iSup₂_le fun q hq ↦ mul_setLAverage_le_fractionalMaximalFunction μ α f x (Rat.cast_pos.mpr hq))
  obtain ⟨r, hr, hSr⟩ := lt_fractionalMaximalFunction_iff.mp hlt
  rw [setLAverage_eq, ← mul_div_assoc] at hSr
  have hμr_top : μ (ball x r) ≠ ∞ := fun htop ↦ by simp [htop] at hSr
  have hrα_ne0 : ENNReal.ofReal (r ^ α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr α)).ne'
  have hdiv : S * μ (ball x r) / ENNReal.ofReal (r ^ α) < ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
    rw [ENNReal.div_lt_iff (.inl hrα_ne0) (.inl ENNReal.ofReal_ne_top),
      mul_comm _ (ENNReal.ofReal (r ^ α))]
    exact ENNReal.mul_lt_of_lt_div hSr
  obtain ⟨u, hu_lo, hu_hi⟩ := exists_between hdiv
  let I := {q : ℚ // 0 < q ∧ (q : ℝ) < r}
  have hball : ball x r = ⋃ q : I, ball x (q.val : ℝ) := by
    ext y; simp only [mem_ball, mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨q, hq⟩ ↦ hq.trans q.property.2⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt hr hy)
    exact ⟨⟨q, Rat.cast_pos.mp ((le_max_left 0 _).trans_lt hq_lo), hq_hi⟩,
      (le_max_right 0 _).trans_lt hq_lo⟩
  have hdir : Directed (· ⊆ ·) (fun q : I ↦ ball x (q.val : ℝ)) := fun q₁ q₂ ↦
    ⟨⟨max q₁.val q₂.val, lt_max_of_lt_left q₁.property.1,
        (by rw [Rat.cast_max]; exact max_lt q₁.property.2 q₂.property.2)⟩,
      ball_subset_ball (by exact_mod_cast le_max_left q₁.val q₂.val),
      ball_subset_ball (by exact_mod_cast le_max_right q₁.val q₂.val)⟩
  obtain ⟨q₀, hq₀_int⟩ := lt_iSup_iff.mp <|
    hu_hi.trans_eq (by rw [hball, setLIntegral_iUnion_of_directed _ hdir])
  have hmul_u : S * μ (ball x r) < ENNReal.ofReal (r ^ α) * u := by
    simpa [mul_comm u] using
      (ENNReal.div_lt_iff (.inl hrα_ne0) (.inl ENNReal.ofReal_ne_top)).mp hu_lo
  have hcont : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s ^ α) * u) (𝓝 r)
      (𝓝 (ENNReal.ofReal (r ^ α) * u)) :=
    ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp
      (ContinuousAt.tendsto (Real.continuousAt_rpow_const r α (.inl hr.ne')))) (.inl hrα_ne0)
  obtain ⟨δ, hδr, hδ_prop⟩ := (nhdsLT_basis r).eventually_iff.mp <|
    (hcont.mono_left nhdsWithin_le_nhds).eventually ((isOpen_lt' _).mem_nhds hmul_u)
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt hδr q₀.property.2)
  have hq_pos : 0 < q :=
    Rat.cast_pos.mp ((Rat.cast_pos.mpr q₀.property.1).trans ((le_max_right δ _).trans_lt hq_lo))
  have hsub_q : ball x (q : ℝ) ⊆ ball x r := ball_subset_ball hq_hi.le
  have hμq_top : μ (ball x (q : ℝ)) ≠ ∞ := ne_top_of_le_ne_top hμr_top (measure_mono hsub_q)
  have hmul_q : S * μ (ball x (q : ℝ)) <
      ENNReal.ofReal ((q : ℝ) ^ α) * ∫⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ := calc
    S * μ (ball x (q : ℝ)) ≤ S * μ (ball x r) := mul_le_mul_right (measure_mono hsub_q) S
    _ < ENNReal.ofReal ((q : ℝ) ^ α) * u := hδ_prop ⟨(le_max_left δ _).trans_lt hq_lo, hq_hi⟩
    _ ≤ ENNReal.ofReal ((q : ℝ) ^ α) * ∫⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ :=
        mul_le_mul_right (hq₀_int.le.trans
          (lintegral_mono_set (ball_subset_ball ((le_max_right δ _).trans_lt hq_lo).le))) _
  have hμq_zero : μ (ball x (q : ℝ)) ≠ 0 := fun h0 ↦ by
    rw [setLIntegral_measure_zero _ _ h0, mul_zero] at hmul_q; exact not_lt_zero hmul_q
  have hlt_avg : S < ENNReal.ofReal ((q : ℝ) ^ α) * ⨍⁻ y in ball x (q : ℝ), ‖f y‖ₑ ∂μ := by
    rw [setLAverage_eq, ← mul_div_assoc]
    exact (ENNReal.lt_div_iff_mul_lt (.inl hμq_zero) (.inl hμq_top)).mpr hmul_q
  exact hlt_avg.not_ge (le_iSup₂ (f := fun (r : ℚ) (_ : 0 < r) ↦
    ENNReal.ofReal ((r : ℝ) ^ α) * ⨍⁻ y in ball x (r : ℝ), ‖f y‖ₑ ∂μ) q hq_pos)

/-- The uncentered fractional maximal operator is lower semicontinuous on any pseudometric space. -/
theorem lowerSemicontinuous_uncenteredFractionalMaximalFunction (μ : Measure X) (α : ℝ)
    (f : X → F) :
    LowerSemicontinuous (uncenteredFractionalMaximalFunction μ α f) := fun _ _ ht ↦ by
  obtain ⟨_, _, _, hx, hlt⟩ := lt_uncenteredFractionalMaximalFunction_iff.mp ht
  filter_upwards [isOpen_ball.mem_nhds hx] with _ hz
  exact hlt.trans_le (mul_setLAverage_le_uncenteredFractionalMaximalFunction μ α f hz)

/-- Borel measurability of `uncenteredFractionalMaximalFunction` on opens-measurable spaces. -/
@[fun_prop]
theorem measurable_uncenteredFractionalMaximalFunction [OpensMeasurableSpace X] (μ : Measure X)
    (α : ℝ) (f : X → F) :
    Measurable (uncenteredFractionalMaximalFunction μ α f) :=
  (lowerSemicontinuous_uncenteredFractionalMaximalFunction μ α f).measurable

private lemma measurable_setLIntegral_ball [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} [SFinite μ] {g : X → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    Measurable fun x ↦ ∫⁻ y in ball x r, g y ∂μ := by
  let U : Set (X × X) := {p : X × X | dist p.2 p.1 < r}
  have hK : Measurable (U.indicator fun p : X × X ↦ g p.2) :=
    (hg.comp measurable_snd).indicator
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have heq : (fun x ↦ ∫⁻ y in ball x r, g y ∂μ) =
      fun x ↦ ∫⁻ y, (U.indicator fun p : X × X ↦ g p.2) (x, y) ∂μ := by
    ext x; rw [← lintegral_indicator measurableSet_ball]
    exact lintegral_congr fun y ↦ by by_cases hy : dist y x < r <;> simp [U, mem_ball, hy]
  exact heq ▸ hK.lintegral_prod_right'

/-- Measurability of `fractionalMaximalFunction` on a second-countable opens-measurable pseudometric
space equipped with an `s`-finite measure `μ`. -/
@[fun_prop] theorem measurable_fractionalMaximalFunction_of_sFinite [SecondCountableTopology X]
    [OpensMeasurableSpace X] {μ : Measure X} [SFinite μ] (α : ℝ) {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (fractionalMaximalFunction μ α f) := by
  let g : X → ℝ≥0∞ := hf.mk (fun y ↦ ‖f y‖ₑ)
  have hcongr : fractionalMaximalFunction μ α f = fun x ↦
      ⨆ (q : ℚ) (_ : 0 < q), ENNReal.ofReal ((q : ℝ) ^ α) * ⨍⁻ y in ball x (q : ℝ), g y ∂μ := by
    ext x
    have hfg : fractionalMaximalFunction μ α f x = fractionalMaximalFunction μ α g x :=
      fractionalMaximalFunction_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by simp [g, hy])
    rw [hfg]
    simpa only [eNorm_eq_self] using fractionalMaximalFunction_eq_iSup_rat μ α g x
  rw [hcongr]
  refine Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ Measurable.const_mul ?_ _
  have havg : (fun x ↦ ⨍⁻ y in ball x (q : ℝ), g y ∂μ) =
      fun x ↦ (∫⁻ y in ball x (q : ℝ), g y ∂μ) / (∫⁻ _ in ball x (q : ℝ), (1 : ℝ≥0∞) ∂μ) := by
    ext x; simp [setLAverage_eq]
  rw [havg]
  exact (measurable_setLIntegral_ball hf.measurable_mk (q : ℝ)).div
    (measurable_setLIntegral_ball measurable_const (q : ℝ))

/-- Pointwise centered–uncentered comparability on globally doubling metric measure spaces: if
`IsDoublingMeasureWith D μ`, then
`uncenteredFractionalMaximalFunction μ α f x ≤ 2 ^ (-α) * D ^ 3 * fractionalMaximalFunction μ α f x`
for every `x : X` and `α : ℝ`. -/
theorem IsDoublingMeasureWith.uncenteredFractionalMaximalFunction_le {D : ℝ≥0} {μ : Measure X}
    (h : IsDoublingMeasureWith D μ) (α : ℝ) (f : X → F) (x : X) :
    uncenteredFractionalMaximalFunction μ α f x ≤
      ENNReal.ofReal (2 ^ (-α)) * (D : ℝ≥0∞) ^ 3 * fractionalMaximalFunction μ α f x := by
  refine MeasureTheory.uncenteredFractionalMaximalFunction_le fun c r hr hx ↦ ?_
  rcases eq_or_ne (μ (ball c r)) 0 with h0 | h0
  · simp [setLAverage_eq, setLIntegral_measure_zero _ _ h0]
  rcases eq_or_ne (μ (ball c r)) ∞ with htop | htop; · simp [setLAverage_eq, htop]
  have hsub₁ : ball c r ⊆ ball x (2 * r) := fun z hz ↦ by
    rw [mem_ball] at hx hz ⊢; linarith [dist_triangle z c x, dist_comm x c]
  have hsub₂ : ball x (2 * r) ⊆ closedBall c (4 * r) := fun w hw ↦ by
    rw [mem_ball] at hx hw; rw [mem_closedBall]; linarith [dist_triangle w x c]
  have hvol : μ (ball x (2 * r)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball c r) :=
    (measure_mono hsub₂).trans (h.measure_closedBall_four_mul_le_ball c hr)
  have h2r_top : μ (ball x (2 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) htop) hvol
  have hrα : ENNReal.ofReal (r ^ α) = ENNReal.ofReal (2 ^ (-α)) * ENNReal.ofReal ((2 * r) ^ α) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le, ← mul_assoc,
      ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  calc ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ
    _ ≤ ENNReal.ofReal (r ^ α) *
          (μ (ball x (2 * r)) / μ (ball c r) * ⨍⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ) :=
        mul_le_mul_right (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub₁ h2r_top) _
    _ = ENNReal.ofReal (2 ^ (-α)) * (μ (ball x (2 * r)) / μ (ball c r)) *
          (ENNReal.ofReal ((2 * r) ^ α) * ⨍⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ) := by rw [hrα]; ring
    _ ≤ ENNReal.ofReal (2 ^ (-α)) * (D : ℝ≥0∞) ^ 3 * fractionalMaximalFunction μ α f x := by
        exact mul_le_mul (mul_le_mul_right (ENNReal.div_le_of_le_mul hvol) _)
          (mul_setLAverage_le_fractionalMaximalFunction μ α f x (by positivity)) zero_le zero_le

/-- Measurability of `fractionalMaximalFunction` on a separable opens-measurable pseudometric space
with `IsDoublingMeasureWith D μ`, whenever `y ↦ ‖f y‖ₑ` is `μ`-almost everywhere measurable. -/
theorem IsDoublingMeasureWith.measurable_fractionalMaximalFunction
    [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X] {D : ℝ≥0} {μ : Measure X}
    (h : IsDoublingMeasureWith D μ) (α : ℝ)
    {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (fractionalMaximalFunction μ α f) := by
  by_cases hfin : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ μ (ball x₀ r₀) ≠ ∞
  · obtain ⟨x₀, r₀, hr₀, hball_fin⟩ := hfin
    have hρ : 0 < r₀ / 2 := half_pos hr₀
    have hcb_fin : μ (closedBall x₀ (r₀ / 2)) ≠ ∞ :=
      ne_top_of_le_ne_top hball_fin (measure_mono (closedBall_subset_ball (half_lt_self hr₀)))
    have : SigmaFinite μ := ⟨⟨⟨fun k : ℕ ↦ closedBall x₀ ((2 : ℝ) ^ k * (r₀ / 2)),
      fun _ ↦ mem_univ _,
      fun k ↦ (h.measure_closedBall_two_pow_mul_le k x₀ hρ).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hcb_fin.lt_top),
      iUnion_eq_univ_iff.mpr fun x ↦ by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist x x₀ / (r₀ / 2)) one_lt_two
        exact ⟨k, mem_closedBall.mpr ((div_lt_iff₀ hρ).mp hk).le⟩⟩⟩⟩
    exact measurable_fractionalMaximalFunction_of_sFinite α hf
  · push Not at hfin
    have hzero : fractionalMaximalFunction μ α f = 0 := by
      ext x; refine le_antisymm (fractionalMaximalFunction_le fun r hr ↦ ?_) zero_le
      simp [setLAverage_eq, hfin x r hr]
    exact hzero ▸ measurable_const

end MeasurabilityAndComparability

section RieszDomination

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ENorm F]

/-- Pointwise domination `M_{μ, α} f x ≤ (μ (ball 0 1))⁻¹ * I_α f x` (`α ≤ finrank ℝ E`). -/
theorem fractionalMaximalFunction_le_rieszPotential (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hαn : α ≤ finrank ℝ E) (f : E → F) (x : E) :
    fractionalMaximalFunction μ α f x ≤
      (μ (ball (0 : E) 1))⁻¹ * TauCeti.rieszPotential μ α f x := by
  refine fractionalMaximalFunction_le fun r hr ↦ ?_
  have hrn_pos : 0 < r ^ finrank ℝ E := pow_pos hr _
  have hrn_ne0 : ENNReal.ofReal (r ^ finrank ℝ E) ≠ 0 := (ENNReal.ofReal_pos.mpr hrn_pos).ne'
  have hscalar : ENNReal.ofReal (r ^ α) / (ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball (0 : E) 1)) =
      (μ (ball (0 : E) 1))⁻¹ * ENNReal.ofReal (r ^ (α - finrank ℝ E)) := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl hrn_ne0) (.inl ENNReal.ofReal_ne_top),
      mul_comm (ENNReal.ofReal (r ^ finrank ℝ E))⁻¹, mul_assoc,
      ← ENNReal.ofReal_inv_of_pos hrn_pos, ← ENNReal.ofReal_mul (by positivity),
      Real.rpow_sub hr, Real.rpow_natCast, div_eq_inv_mul]
  have hker : ∀ y ∈ ball x r,
      ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ‖f y‖ₑ ≤
        ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ := fun y hy ↦ by
    have hyr : ‖x - y‖ ≤ r := by rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy; exact hy.le
    refine mul_le_mul_left ?_ _
    rcases lt_or_eq_of_le hαn with hlt | heq
    · rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
      · simp [← ofReal_norm, ← h0, ENNReal.zero_rpow_of_neg (sub_neg.mpr hlt)]
      · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hpos hyr (sub_nonpos.mpr hlt.le))
    · simp [heq]
  calc ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ
    _ = (ENNReal.ofReal (r ^ α) / (ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball (0 : E) 1))) *
          ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
        rw [setLAverage_eq, Measure.addHaar_ball_of_pos μ x hr,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm, mul_assoc]
    _ = (μ (ball (0 : E) 1))⁻¹ *
          ∫⁻ y in ball x r, ENNReal.ofReal (r ^ (α - finrank ℝ E)) * ‖f y‖ₑ ∂μ := by
        rw [hscalar, mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (μ (ball (0 : E) 1))⁻¹ * TauCeti.rieszPotential μ α f x := by
        rw [TauCeti.rieszPotential_def]
        exact mul_le_mul_right
          ((setLIntegral_mono' measurableSet_ball hker).trans (setLIntegral_le_lintegral _ _)) _

/-- Pointwise centered–uncentered comparability on finite-dimensional real normed spaces with
additive Haar measure: `uncenteredFractionalMaximalFunction μ α f x ≤ 2 ^ (n - α) * M_{μ, α} f x`.
-/
theorem uncenteredFractionalMaximalFunction_le_two_rpow_mul_fractionalMaximalFunction
    (μ : Measure E) [μ.IsAddHaarMeasure] (α : ℝ) (f : E → F) (x : E) :
    uncenteredFractionalMaximalFunction μ α f x ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α)) * fractionalMaximalFunction μ α f x := by
  refine uncenteredFractionalMaximalFunction_le fun c r hr hx ↦ ?_
  have hsub : ball c r ⊆ ball x (2 * r) := fun z hz ↦ by
    rw [mem_ball] at hx hz ⊢; linarith [dist_triangle z c x, dist_comm x c]
  have hvol : μ (ball x (2 * r)) = 2 ^ finrank ℝ E * μ (ball c r) := by
    rw [Measure.addHaar_ball_of_pos μ x (by positivity), Measure.addHaar_ball_of_pos μ c hr,
      mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, mul_assoc]
  have hfactor : ENNReal.ofReal (r ^ α) * (2 ^ finrank ℝ E : ℝ≥0∞) =
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α)) * ENNReal.ofReal ((2 * r) ^ α) := by
    rw [show (2 ^ finrank ℝ E : ℝ≥0∞) = ENNReal.ofReal (2 ^ (finrank ℝ E : ℝ)) by
      rw [Real.rpow_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow zero_le_two hr.le, ← mul_assoc, ← Real.rpow_add two_pos, sub_add_cancel,
      mul_comm]
  calc ENNReal.ofReal (r ^ α) * ⨍⁻ y in ball c r, ‖f y‖ₑ ∂μ
    _ ≤ ENNReal.ofReal (r ^ α) *
          (μ (ball x (2 * r)) / μ (ball c r) * ⨍⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ) :=
        mul_le_mul_right
          (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub measure_ball_lt_top.ne) _
    _ = ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α)) *
          (ENNReal.ofReal ((2 * r) ^ α) * ⨍⁻ y in ball x (2 * r), ‖f y‖ₑ ∂μ) := by
        rw [hvol, ENNReal.mul_div_cancel_right (measure_ball_pos μ c hr).ne'
          measure_ball_lt_top.ne, ← mul_assoc, hfactor, mul_assoc]
    _ ≤ ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α)) * fractionalMaximalFunction μ α f x :=
        mul_le_mul_right (mul_setLAverage_le_fractionalMaximalFunction μ α f x (by positivity)) _

/-- Pointwise domination `M_{μ, α}^u f x ≤ 2 ^ (n - α) * (μ (ball 0 1))⁻¹ * I_α f x`. -/
theorem uncenteredFractionalMaximalFunction_le_rieszPotential (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hαn : α ≤ finrank ℝ E) (f : E → F) (x : E) :
    uncenteredFractionalMaximalFunction μ α f x ≤
      ENNReal.ofReal (2 ^ ((finrank ℝ E : ℝ) - α)) * (μ (ball (0 : E) 1))⁻¹ *
        TauCeti.rieszPotential μ α f x :=
  (uncenteredFractionalMaximalFunction_le_two_rpow_mul_fractionalMaximalFunction
    μ α f x).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_right (fractionalMaximalFunction_le_rieszPotential μ hαn f x) _

end RieszDomination

end MeasureTheory
