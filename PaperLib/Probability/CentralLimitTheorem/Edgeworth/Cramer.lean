module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Cramér's Characteristic-Function Condition

This module defines Cramér's characteristic-function condition
`ProbabilityTheory.HasCramerCondition μ` for real probability measures
(`∀ δ > 0, ∃ ρ < 1, ∀ t, δ ≤ |t| → ‖charFun μ t‖ ≤ ρ`), proves conjugate-symmetry, compactness,
and limsup characterizations, establishes invariance under nondegenerate affine transformations and
standardization, proves via the Riemann–Lebesgue lemma that every absolutely continuous probability
measure on `ℝ` (including `volume.withDensity f`, uniform laws, and nondegenerate Gaussians)
satisfies Cramér's condition, and constructs discrete counterexamples (`Measure.dirac` and
`TauCeti.Probability.rademacherMeasure`).

## Main declarations

* `ProbabilityTheory.HasCramerCondition`, `ProbabilityTheory.hasCramerCondition_def`,
  `ProbabilityTheory.hasCramerCondition_iff`: Cramér's condition and half-line symmetry.
* `ProbabilityTheory.hasCramerCondition_of_eventually_lt_one`,
  `ProbabilityTheory.hasCramerCondition_of_limsup_lt_one`,
  `ProbabilityTheory.hasCramerCondition_iff_forall_lt_one_and_eventually`: compactness and limsup
  criteria.
* `ProbabilityTheory.hasCramerCondition_map_affine`,
  `ProbabilityTheory.hasCramerCondition_map_affine_iff`,
  `ProbabilityTheory.hasCramerCondition_map_sub_div_iff`: nondegenerate affine invariance and
  standardization equivalence.
* `ProbabilityTheory.hasCramerCondition_of_absolutelyContinuous`,
  `ProbabilityTheory.hasCramerCondition_of_withDensity`,
  `ProbabilityTheory.hasCramerCondition_withDensity`,
  `ProbabilityTheory.hasCramerCondition_uniformMeasure`,
  `ProbabilityTheory.hasCramerCondition_uniformMeasure_zero_one`,
  `ProbabilityTheory.hasCramerCondition_gaussianReal`: absolute-continuity and density sufficiency
  criteria and standard continuous distribution witnesses.
* `ProbabilityTheory.not_hasCramerCondition_dirac`,
  `ProbabilityTheory.not_hasCramerCondition_rademacherMeasure`: discrete failures.

## References

* Zoe Shapcott, *Approximating the distribution of the $L_q$-norm of a random point in a
  $d$-dimensional cube*, arXiv:2312.05932 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Cramér's Condition, Criteria, and Affine Invariance -/

/-- **Cramér's characteristic-function condition**: for every `δ > 0`, there exists `ρ < 1` such
that `‖charFun μ t‖ ≤ ρ` for all `|t| ≥ δ`. -/
@[pp_nodot]
def HasCramerCondition (μ : Measure ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, ρ < 1 ∧ ∀ t : ℝ, δ ≤ |t| → ‖charFun μ t‖ ≤ ρ

/-- Unfolding equation for `ProbabilityTheory.HasCramerCondition`. -/
theorem hasCramerCondition_def (μ : Measure ℝ) :
    HasCramerCondition μ ↔
      ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, ρ < 1 ∧ ∀ t : ℝ, δ ≤ |t| → ‖charFun μ t‖ ≤ ρ := Iff.rfl

/-- By conjugate symmetry, Cramér's condition holds iff it holds on the positive half-line `δ ≤ t`.
-/
theorem hasCramerCondition_iff (μ : Measure ℝ) :
    HasCramerCondition μ ↔
      ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, ρ < 1 ∧ ∀ t : ℝ, δ ≤ t → ‖charFun μ t‖ ≤ ρ := by
  refine ⟨fun h δ hδ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · obtain ⟨ρ, hρ, hbd⟩ := h δ hδ
    exact ⟨ρ, hρ, fun t ht ↦ hbd t (ht.trans (le_abs_self t))⟩
  · obtain ⟨ρ, hρ, hbd⟩ := h δ hδ
    refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · exact hbd t (by rwa [abs_of_nonneg ht0] at ht)
    · rw [← neg_neg t, charFun_neg, RCLike.norm_conj]
      exact hbd (-t) (by rwa [abs_of_nonpos ht0] at ht)

/-- Compactness criterion for Cramér's condition: `‖charFun μ t‖ < 1` for `t ≠ 0` together with an
eventual bound `‖charFun μ t‖ ≤ ρ₀ < 1` for `|t| ≥ R` implies `HasCramerCondition μ`. -/
theorem hasCramerCondition_of_eventually_lt_one {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlt : ∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1)
    (hinf : ∃ R ρ₀ : ℝ, ρ₀ < 1 ∧ ∀ t : ℝ, R ≤ |t| → ‖charFun μ t‖ ≤ ρ₀) :
    HasCramerCondition μ := by
  intro δ hδ
  obtain ⟨R, ρ₀, hρ₀, hR⟩ := hinf
  rcases le_or_gt R δ with hRδ | hδR
  · exact ⟨ρ₀, hρ₀, fun t ht ↦ hR t (hRδ.trans ht)⟩
  · let K : Set ℝ := Set.Icc (-R) (-δ) ∪ Set.Icc δ R
    have hK_cpct : IsCompact K := isCompact_Icc.union isCompact_Icc
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hK_cpct.exists_isMaxOn ⟨δ, Or.inr ⟨le_rfl, hδR.le⟩⟩
      (continuous_charFun (μ := μ)).norm.continuousOn
    have ht₀_ne : t₀ ≠ 0 := by rcases ht₀_mem with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    refine ⟨max ρ₀ ‖charFun μ t₀‖, max_lt hρ₀ (hlt t₀ ht₀_ne), fun t ht ↦ ?_⟩
    rcases le_or_gt R |t| with hbig | hsmall
    · exact (hR t hbig).trans (le_max_left _ _)
    · have ht_mem : t ∈ K := by
        rcases le_total 0 t with ht0 | ht0
        · exact Or.inr ⟨by rwa [abs_of_nonneg ht0] at ht,
            by rw [abs_of_nonneg ht0] at hsmall; exact hsmall.le⟩
        · exact Or.inl ⟨by rw [abs_of_nonpos ht0] at hsmall; linarith,
            by rw [abs_of_nonpos ht0] at ht; linarith⟩
      exact (ht₀_max ht_mem).trans (le_max_right _ _)

/-- Limsup criterion for Cramér's condition: `‖charFun μ t‖ < 1` for `t ≠ 0` and
`Filter.limsup (fun t ↦ ‖charFun μ t‖) (cocompact ℝ) < 1` imply `HasCramerCondition μ`. -/
theorem hasCramerCondition_of_limsup_lt_one {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlt : ∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1)
    (hlim : Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) (Filter.cocompact ℝ) < 1) :
    HasCramerCondition μ := by
  have hlim' : Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) (Filter.atBot ⊔ Filter.atTop) < 1 := by
    rwa [← cocompact_eq_atBot_atTop]
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (Filter.atBot ⊔ Filter.atTop)
      (fun t : ℝ ↦ ‖charFun μ t‖) :=
    ⟨μ.real Set.univ, Filter.eventually_map.mpr (Filter.Eventually.of_forall norm_charFun_le)⟩
  let ρ₀ : ℝ := (Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) (Filter.cocompact ℝ) + 1) / 2
  have hρ₀ : ρ₀ < 1 := by
    dsimp only [ρ₀]
    linarith
  have hlim_lt : Filter.limsup (fun t : ℝ ↦ ‖charFun μ t‖) (Filter.atBot ⊔ Filter.atTop) < ρ₀ := by
    rw [← cocompact_eq_atBot_atTop]
    dsimp only [ρ₀]
    linarith
  have hev := Filter.eventually_lt_of_limsup_lt hlim_lt hbdd
  rw [Filter.eventually_sup, Filter.eventually_atBot, Filter.eventually_atTop] at hev
  rcases hev with ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩
  refine hasCramerCondition_of_eventually_lt_one hlt ⟨max (-R₁) R₂ + 1, ρ₀, hρ₀, fun t ht ↦ ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · exact (hR₂ t (by linarith [abs_of_nonneg ht0, le_max_right (-R₁) R₂])).le
  · exact (hR₁ t (by linarith [abs_of_nonpos ht0, le_max_left (-R₁) R₂])).le

/-- Equivalence characterizing `HasCramerCondition` for finite measures on `ℝ`. -/
theorem hasCramerCondition_iff_forall_lt_one_and_eventually {μ : Measure ℝ} [IsFiniteMeasure μ] :
    HasCramerCondition μ ↔
      (∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1) ∧
        ∃ R ρ₀ : ℝ, ρ₀ < 1 ∧ ∀ t : ℝ, R ≤ |t| → ‖charFun μ t‖ ≤ ρ₀ := by
  refine ⟨fun h ↦ ⟨fun t ht ↦ ?_, ?_⟩, fun ⟨hlt, hinf⟩ ↦
    hasCramerCondition_of_eventually_lt_one hlt hinf⟩
  · obtain ⟨ρ, hρ, hbd⟩ := h |t| (abs_pos.mpr ht); exact (hbd t le_rfl).trans_lt hρ
  · obtain ⟨ρ₀, hρ₀, hbd⟩ := h 1 zero_lt_one; exact ⟨1, ρ₀, hρ₀, hbd⟩

/-- Cramér's condition is preserved under nondegenerate affine maps `x ↦ a * x + b` (`a ≠ 0`). -/
theorem hasCramerCondition_map_affine {μ : Measure ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hμ : HasCramerCondition μ) :
    HasCramerCondition (μ.map fun x : ℝ ↦ a * x + b) := by
  intro δ hδ
  obtain ⟨ρ, hρ, hbd⟩ := hμ (|a| * δ) (mul_pos (abs_pos.mpr ha) hδ)
  refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
  have hmap : μ.map (fun x : ℝ ↦ a * x + b) =
      (μ.map (fun x : ℝ ↦ a * x)).map (fun y : ℝ ↦ y + b) :=
    (Measure.map_map (measurable_add_const b) (measurable_const_mul a)).symm
  rw [hmap, charFun_map_add_const, charFun_map_mul, norm_mul, Real.inner_apply,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hbd (a * t) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg a))

/-- Affine equivalence for Cramér's condition (`a ≠ 0`). -/
theorem hasCramerCondition_map_affine_iff {μ : Measure ℝ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasCramerCondition (μ.map fun x : ℝ ↦ a * x + b) ↔ HasCramerCondition μ := by
  refine ⟨fun h ↦ ?_, hasCramerCondition_map_affine ha b⟩
  have hid : μ.map ((fun y : ℝ ↦ a⁻¹ * y + (-a⁻¹ * b)) ∘ (fun x : ℝ ↦ a * x + b)) = μ := by
    have hfun : (fun y : ℝ ↦ a⁻¹ * y + (-a⁻¹ * b)) ∘ (fun x : ℝ ↦ a * x + b) = id := by
      ext x; simp only [Function.comp_apply, id_eq]; field_simp [ha]; ring
    rw [hfun, Measure.map_id]
  rw [← hid, ← Measure.map_map (measurable_const_mul a⁻¹ |>.add_const _)
    (measurable_const_mul a |>.add_const _)]
  exact hasCramerCondition_map_affine (inv_ne_zero ha) (-a⁻¹ * b) h

/-- Affine equivalence for Cramér's condition under standardization `(X - m) / σ` (`σ ≠ 0`). -/
theorem hasCramerCondition_map_sub_div_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (m : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasCramerCondition (P.map fun ω ↦ (X ω - m) / σ) ↔ HasCramerCondition (P.map X) := by
  have hfn : (fun ω ↦ (X ω - m) / σ) = (fun x : ℝ ↦ σ⁻¹ * x + (-m / σ)) ∘ X := by
    ext ω; simp only [Function.comp_apply]; ring
  rw [hfn,
    ← AEMeasurable.map_map_of_aemeasurable ((measurable_const_mul σ⁻¹).add_const _).aemeasurable
      hX]
  exact hasCramerCondition_map_affine_iff (inv_ne_zero hσ) (-m / σ)

/-! ### Absolute Continuity and Concrete Continuous/Discrete Examples -/

/-- Every probability measure on `ℝ` absolutely continuous with respect to Lebesgue measure
satisfies Cramér's condition. -/
theorem hasCramerCondition_of_absolutelyContinuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) :
    HasCramerCondition μ := by
  let g : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hg_int : Integrable g volume := by
    simpa [g] using (integrable_toReal_rnDeriv_mul_iff hμ).mpr (integrable_const (1 : ℝ))
  have hg_one : ∫ x : ℝ, g x = 1 := by
    simpa [g, probReal_univ] using Measure.integral_toReal_rnDeriv hμ
  have hcf_eq : ∀ t : ℝ,
      charFun μ t = ∫ x : ℝ, (g x : ℂ) * Complex.exp ((t * x : ℝ) * Complex.I) := by
    intro t
    rw [charFun_apply_real, ← integral_rnDeriv_smul hμ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul]
    congr 2; push_cast; ring
  have hrl : Tendsto (fun t : ℝ ↦ ‖charFun μ t‖) (Filter.cocompact ℝ) (𝓝 0) := by
    have hfourier := Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ ↦ (g x : ℂ))
    let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹)
      (neg_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne'))
    have hcomp := (hfourier.comp e.map_cocompact.le).norm
    simp only [Function.comp_def, norm_zero] at hcomp
    refine hcomp.congr fun t ↦ ?_
    rw [hcf_eq t]; congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm,
      show (e t : ℝ) = -(2 * Real.pi)⁻¹ * t from rfl]
    congr 2; push_cast; field_simp [Real.pi_ne_zero]
  have hev_half : ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → ‖charFun μ t‖ ≤ 1 / 2 := by
    rw [cocompact_eq_atBot_atTop] at hrl
    have hev := hrl.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_sup, Filter.eventually_atBot, Filter.eventually_atTop] at hev
    rcases hev with ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩
    refine ⟨max (-R₁) R₂ + 1, fun t ht ↦ ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · exact (hR₂ t (by linarith [abs_of_nonneg ht0, le_max_right (-R₁) R₂])).le
    · exact (hR₁ t (by linarith [abs_of_nonpos ht0, le_max_left (-R₁) R₂])).le
  have hlt : ∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1 := by
    intro t ht
    by_contra! hge
    have hnorm1 : ‖charFun μ t‖ = 1 := le_antisymm (norm_charFun_le_one t) hge
    set c : ℂ := charFun μ t
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm1]; exact one_ne_zero)
    have hcinv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hnorm1, inv_one]
    let h : ℝ → ℝ := fun x ↦ 1 - (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)).re
    have hunit : ∀ x : ℝ, ‖c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)‖ = 1 := fun x ↦ by
      rw [norm_mul, hcinv_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hh_nn : ∀ x : ℝ, 0 ≤ h x := fun x ↦ by
      linarith [Complex.re_le_norm (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)), hunit x]
    have hh_le : ∀ x : ℝ, h x ≤ 2 := fun x ↦ by
      have hab := (Complex.abs_re_le_norm (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I))).trans_eq
        (hunit x)
      dsimp only [h]; linarith [(abs_le.mp hab).1]
    have hg_cf_int : Integrable (fun x : ℝ ↦ (g x : ℂ) * Complex.exp ((t * x : ℝ) * Complex.I))
        volume := by
      refine hg_int.mono'
        ((Complex.continuous_ofReal.measurable.comp hg_meas).mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (hg_nn x)]
    have hre_int : Integrable (fun x : ℝ ↦
        g x * (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)).re) volume := by
      refine hg_int.mono' (hg_meas.mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn x)]
      exact mul_le_of_le_one_right (hg_nn x) ((Complex.abs_re_le_norm _).trans_eq (hunit x))
    have hre_val : ∫ x : ℝ, g x * (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)).re = 1 := by
      have h1 : (∫ x : ℝ, (g x : ℂ) * (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I))) = 1 := by
        rw [show (fun x : ℝ ↦ (g x : ℂ) * (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I))) =
            fun x : ℝ ↦ c⁻¹ * ((g x : ℂ) * Complex.exp ((t * x : ℝ) * Complex.I)) by ext x; ring,
          integral_const_mul, ← hcf_eq t]
        change c⁻¹ * c = 1
        exact inv_mul_cancel₀ hc_ne
      have h2 := congrArg Complex.re h1
      rw [Complex.one_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        ((hg_cf_int.const_mul c⁻¹).congr (ae_of_all _ fun x ↦ by ring))] at h2
      convert h2 using 2 with x
      simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    have hhg_int : Integrable (fun x : ℝ ↦ h x * g x) volume := by
      refine (hg_int.const_mul 2).mono'
        (((continuous_const.sub (by fun_prop)).measurable.mul hg_meas).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hh_nn x) (hg_nn x))]
      exact mul_le_mul_of_nonneg_right (hh_le x) (hg_nn x)
    have hae_hg : ∀ᵐ x ∂volume, h x * g x = 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hh_nn x) (hg_nn x))
        hhg_int).mp ?_
      rw [show (fun x : ℝ ↦ h x * g x) =
          fun x : ℝ ↦ g x - g x * (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)).re by
            ext x; dsimp only [h]; ring,
        integral_sub hg_int hre_int, hg_one, hre_val, sub_self]
    let S : Set ℝ := {x : ℝ | Complex.exp ((t * x : ℝ) * Complex.I) = c}
    have hS_zero : volume S = 0 := by
      by_cases hS : S.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hS
        have hsub : S ⊆ Set.range (fun k : ℤ ↦ x₀ + (k : ℝ) * (2 * Real.pi / t)) := by
          intro x hx
          have hexp1 : Complex.exp (((t * (x - x₀) : ℝ) : ℂ) * Complex.I) = 1 := by
            have hdiv : Complex.exp ((t * x : ℝ) * Complex.I) /
                Complex.exp ((t * x₀ : ℝ) * Complex.I) = 1 := by
              rw [show Complex.exp ((t * x : ℝ) * Complex.I) = c from hx,
                show Complex.exp ((t * x₀ : ℝ) * Complex.I) = c from hx₀, div_self hc_ne]
            rwa [← Complex.exp_sub, show ((t * x : ℝ) : ℂ) * Complex.I -
                ((t * x₀ : ℝ) : ℂ) * Complex.I =
                ((t * (x - x₀) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hdiv
          rw [Complex.exp_eq_one_iff] at hexp1
          obtain ⟨k, hk⟩ := hexp1
          have htx : t * (x - x₀) = (k : ℝ) * (2 * Real.pi) := by
            have h1 := congrArg Complex.im hk
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
              Complex.I_re, mul_one, zero_mul, add_zero, Complex.intCast_im,
              Complex.intCast_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at h1
            linarith
          refine ⟨k, ?_⟩
          have : x - x₀ = (k : ℝ) * (2 * Real.pi / t) := by field_simp [ht]; linarith
          linarith
        exact measure_mono_null hsub ((Set.countable_range _).measure_zero (μ := volume))
      · rw [Set.not_nonempty_iff_eq_empty.mp hS, measure_empty]
    have hae_notS : ∀ᵐ x ∂volume, x ∉ S :=
      ae_iff.mpr (by simpa only [not_not, S, Set.mem_ofPred_eq] using hS_zero)
    have hae_g0 : ∀ᵐ x ∂volume, g x = 0 := by
      filter_upwards [hae_hg, hae_notS] with x hxh hxS
      by_cases hh0 : h x = 0
      · exfalso; apply hxS
        have hre1 : (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)).re = 1 := by
          dsimp only [h] at hh0; linarith
        have him0 : (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)).im = 0 := by
          have hns : Complex.normSq (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)) = 1 := by
            rw [← Complex.sq_norm, hunit x, one_pow]
          rw [Complex.normSq_apply, hre1, one_mul] at hns
          nlinarith [sq_nonneg (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)).im]
        have heq1 : c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I) = 1 := Complex.ext hre1 him0
        calc Complex.exp ((t * x : ℝ) * Complex.I)
            = c * (c⁻¹ * Complex.exp ((t * x : ℝ) * Complex.I)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
          _ = c := by rw [heq1, mul_one]
      · exact (mul_eq_zero.mp hxh).resolve_left hh0
    linarith [hg_one, integral_eq_zero_of_ae hae_g0]
  obtain ⟨R, hR⟩ := hev_half
  exact hasCramerCondition_of_eventually_lt_one hlt ⟨R, 1 / 2, by norm_num, hR⟩

/-- Any probability measure presented as `volume.withDensity f` satisfies Cramér's condition. -/
theorem hasCramerCondition_of_withDensity {f : ℝ → ℝ≥0∞} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity f) :
    HasCramerCondition μ :=
  hasCramerCondition_of_absolutelyContinuous (hμ ▸ withDensity_absolutelyContinuous volume f)

/-- Every `volume.withDensity f` that is a probability measure satisfies Cramér's condition. -/
theorem hasCramerCondition_withDensity (f : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (volume.withDensity f)] :
    HasCramerCondition (volume.withDensity f) :=
  hasCramerCondition_of_withDensity rfl

/-- Any nondegenerate uniform law `TauCeti.Probability.uniformMeasure a b` (`a < b`) satisfies
Cramér's condition. -/
theorem hasCramerCondition_uniformMeasure {a b : ℝ} (hab : a < b) :
    HasCramerCondition (TauCeti.Probability.uniformMeasure a b) := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  exact hasCramerCondition_of_withDensity TauCeti.Probability.uniformMeasure_eq_withDensity

/-- The standard uniform law `TauCeti.Probability.uniformMeasure 0 1` satisfies Cramér's condition.
-/
theorem hasCramerCondition_uniformMeasure_zero_one :
    HasCramerCondition (TauCeti.Probability.uniformMeasure 0 1) :=
  hasCramerCondition_uniformMeasure zero_lt_one

/-- Every nondegenerate real Gaussian law `gaussianReal m v` (`v ≠ 0`) satisfies Cramér's
condition. -/
theorem hasCramerCondition_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasCramerCondition (gaussianReal m v) :=
  hasCramerCondition_of_withDensity (gaussianReal_of_var_ne_zero m hv)

/-- Every Dirac mass on `ℝ` fails Cramér's condition. -/
theorem not_hasCramerCondition_dirac (a : ℝ) : ¬ HasCramerCondition (Measure.dirac a) := by
  intro h
  obtain ⟨ρ, hρ, hbd⟩ := h 1 zero_lt_one
  have h1 := hbd 1 (by norm_num : (1 : ℝ) ≤ |1|)
  rw [charFun_dirac, Real.inner_apply, mul_one, Complex.norm_exp_ofReal_mul_I] at h1
  linarith

/-- The Rademacher law fails Cramér's condition because `charFun rademacherMeasure (2 * π) = 1`.
-/
theorem not_hasCramerCondition_rademacherMeasure :
    ¬ HasCramerCondition TauCeti.Probability.rademacherMeasure := by
  intro h
  obtain ⟨ρ, hρ, hbd⟩ := h 1 zero_lt_one
  have hpi := hbd (2 * Real.pi) (by rw [abs_of_pos Real.two_pi_pos]; linarith [Real.pi_gt_three])
  rw [TauCeti.Probability.charFun_rademacherMeasure, Real.cos_two_pi, Complex.ofReal_one,
    norm_one] at hpi
  linarith

end ProbabilityTheory
