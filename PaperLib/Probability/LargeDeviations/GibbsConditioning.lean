module

public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import PaperLib.Probability.LargeDeviations.SanovPolish
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Tilted

/-!
# Csiszár–Gibbs Pythagorean Identities, Sanov–Cramér Contraction, and Gibbs Conditioning

Variational geometry of relative entropy ($I$-projections), exact mean-contraction identities
relating `sanovRate` to `mvCramerRate` and `cramerRate`, and the Gibbs conditioning principle on
Polish Borel spaces.

## Main declarations

- **Good-rate minimizers & $I$-projections**: `exists_isMinOn_of_isGoodRateFunction`,
  `lt_iInf_sdiff_of_isGoodRateFunction`, `eq_of_klDiv_eq_iInf_of_convex`,
  `eq_of_sanovRate_eq_iInf_of_convex`, `exists_isMinOn_sanovRate_of_isClosed`,
  `existsUnique_sanovRate_eq_iInf_of_isClosed_convex`.
- **Pythagorean identities (general / `mvTilt` / 1D tilt)**: `klDiv_eq_klDiv_tilted_add_ereal`,
  `ofReal_integral_sub_log_le_klDiv`, `klDiv_tilted_eq_ofReal`, `klDiv_tilted_ne_top`,
  `klDiv_tilted_add_klDiv_le`, `klDiv_eq_klDiv_tilted_add_klDiv`, `klDiv_tilted_le_of_integral_le`,
  `eq_tilted_of_klDiv_le`, `klDiv_eq_klDiv_mvTilt_add_ereal`, `klDiv_mvTilt_eq_ofReal`,
  `klDiv_mvTilt_eq_mvCramerRate`, `klDiv_mvTilt_add_klDiv_le`, `klDiv_eq_klDiv_mvTilt_add_klDiv`,
  `eq_mvTilt_of_klDiv_le`, `klDiv_eq_klDiv_tilted_mul_add_ereal`, `klDiv_tilted_mul_eq_ofReal`,
  `klDiv_tilted_mul_eq_cramerRate`, `klDiv_tilted_mul_add_klDiv_le`,
  `klDiv_eq_klDiv_tilted_mul_add_klDiv`, `eq_tilted_mul_of_klDiv_le`.
- **Sanov-to-Cramér contraction**: `mvCramerRate_integral_le_klDiv`,
  `cramerRate_id_integral_le_klDiv`, `iInf_mvCramerRate_le_iInf_sanovRate`,
  `iInf_cramerRate_le_iInf_sanovRate`, `iInf_sanovRate_eq_mvCramerRate_of_mvTilt`,
  `iInf_sanovRate_eq_cramerRate_of_tilted_mul`, `exists_probMeasure_integral_mem_ball_klDiv_lt`,
  `iInf_sanovRate_eq_iInf_mvCramerRate_of_isOpen`,
  `iInf_sanovRate_eq_iInf_mvCramerRate_of_interior_eq`,
  `iInf_sanovRate_eq_iInf_cramerRate_of_isOpen`, `iInf_sanovRate_eq_iInf_cramerRate_of_interior_eq`.
- **Gibbs conditioning**: `eventually_measure_pos_of_hasLDP`, `limsup_log_div_le_of_hasLDP`,
  `limsup_log_cond_le_of_hasLDP`, `limsup_log_div_le_neg_sub_of_hasLDP`,
  `exists_pos_limsup_log_div_compl_le_of_hasLDP`, `tendsto_div_compl_zero_of_hasLDP`,
  `tendsto_div_one_of_hasLDP`, `limsup_log_cond_empiricalMeasure_le_polish`,
  `gibbsConditioning_set_polish`, `gibbsConditioning_unique_polish`,
  `gibbsConditioning_convex_polish`, `gibbsConditioning_set_polish_of_iIndepFun`,
  `gibbsConditioning_unique_polish_of_iIndepFun`.
- **Witnesses**: `klDiv_gaussianReal_std_eq`, `eq_gaussianReal_of_klDiv_le_mean`,
  `eq_gaussianReal_of_klDiv_le_halfSpace`, `expMeasure_tilted_eq`, `klDiv_expMeasure_eq`,
  `eq_expMeasure_of_klDiv_le_mean`, `eq_expMeasure_of_klDiv_le_halfSpace`,
  `exists_two_minimizers_sanovRate_nonconvex`.
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Real Set Function
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace TauCeti.Probability

/-! ### 1. Good-rate minimizers and uniqueness of $I$-projections -/

section GoodRateMinimizers

variable {X : Type*} [TopologicalSpace X]

/-- **Existence of a minimizer for a good rate function.** If `I : X → ℝ≥0∞` is a good rate
function, `Γ : Set X` is closed, and `Γ` contains a point of finite rate, then `I` attains its
finite infimum on `Γ`. -/
theorem exists_isMinOn_of_isGoodRateFunction {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    {Γ : Set X} (hΓ : IsClosed Γ) {x₀ : X} (hx₀ : x₀ ∈ Γ) (hx₀_fin : I x₀ ≠ ∞) :
    ∃ xstar ∈ Γ, I xstar = ⨅ x ∈ Γ, I x ∧ I xstar ≠ ∞ := by
  let m : ℝ≥0∞ := ⨅ x ∈ Γ, I x; have hm_le : m ≤ I x₀ := biInf_le I hx₀
  let K : Set X := Γ ∩ {x | I x ≤ I x₀}
  have hx₀K : x₀ ∈ K := ⟨hx₀, show I x₀ ≤ I x₀ from le_rfl⟩
  let C : {r : ℝ≥0∞ // m < r} → Set X := fun r ↦ Γ ∩ {x | I x ≤ r.val}
  have hdisj : ¬ Disjoint K (⋂ r : {r : ℝ≥0∞ // m < r}, C r) := by
    intro hdisj
    obtain ⟨s, hs⟩ :=
      ((hI.isCompact_sublevel (I x₀) hx₀_fin).inter_left hΓ).elim_finite_subfamily_closed
        C (fun r ↦ hΓ.inter (hI.lowerSemicontinuous.isClosed_preimage r.val)) hdisj
    by_cases hse : s.Nonempty
    · let rmin : ℝ≥0∞ := s.inf' hse (fun r ↦ r.val)
      have hm_lt : m < rmin := (Finset.lt_inf'_iff hse).2 fun r _ ↦ r.property
      rcases hm_le.eq_or_lt with hEq | hlt
      · exact Set.disjoint_left.1 hs hx₀K
          (mem_biInter fun r _ ↦ ⟨hx₀, show I x₀ ≤ r.val from hEq ▸ r.property.le⟩)
      · obtain ⟨x, hx⟩ := iInf_lt_iff.1 (lt_min hm_lt hlt : (⨅ x ∈ Γ, I x) < min rmin (I x₀))
        obtain ⟨hxΓ, hxr⟩ := iInf_lt_iff.1 hx
        exact Set.disjoint_left.1 hs ⟨hxΓ, hxr.le.trans (min_le_right _ _)⟩
          (mem_biInter fun r hr ↦
            ⟨hxΓ, hxr.le.trans ((min_le_left _ _).trans (Finset.inf'_le (fun r ↦ r.val) hr))⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hse] at hs
      exact Set.disjoint_left.1 hs hx₀K (by simp)
  obtain ⟨xstar, hxK, hxI⟩ := Set.not_disjoint_iff.1 hdisj
  exact ⟨xstar, hxK.1, le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ (mem_iInter.1 hxI ⟨r, hr⟩).2) (biInf_le I hxK.1),
    ne_top_of_le_ne_top hx₀_fin hxK.2⟩

/-- **Strict rate gap outside a neighborhood of the minimizers.** -/
theorem lt_iInf_sdiff_of_isGoodRateFunction {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    {Γ U : Set X} (hU : IsOpen U) (hm_fin : (⨅ x ∈ closure Γ, I x) ≠ ∞)
    (hsub : {x ∈ closure Γ | I x = ⨅ y ∈ closure Γ, I y} ⊆ U) :
    (⨅ x ∈ closure Γ, I x) < ⨅ x ∈ closure Γ \ U, I x := by
  refine lt_of_le_of_ne (biInf_mono fun _ h ↦ h.1) fun hEq ↦ ?_
  obtain ⟨x₀, hx⟩ := iInf_lt_iff.1 (hEq ▸ hm_fin.lt_top : (⨅ x ∈ closure Γ \ U, I x) < ∞)
  obtain ⟨hx₀, hx₀_lt⟩ := iInf_lt_iff.1 hx
  obtain ⟨xstar, hxstar, hmin, _⟩ :=
    exists_isMinOn_of_isGoodRateFunction hI (isClosed_closure.sdiff hU) hx₀ hx₀_lt.ne
  exact hxstar.2 (hsub ⟨hxstar.1, hmin.trans hEq.symm⟩)

end GoodRateMinimizers

section KLUniqueness

variable {α : Type*} [MeasurableSpace α]

/-- **Uniqueness of the KL minimizer on a convex set of finite measures.** -/
theorem eq_of_klDiv_eq_iInf_of_convex {μ : Measure α} [IsFiniteMeasure μ]
    {Γ : Set (Measure α)} (hconv : Convex ℝ≥0 Γ) {ν₁ ν₂ : Measure α}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (hν₁ : ν₁ ∈ Γ) (hν₂ : ν₂ ∈ Γ)
    (h1 : klDiv ν₁ μ = ⨅ ν ∈ Γ, klDiv ν μ) (h2 : klDiv ν₂ μ = ⨅ ν ∈ Γ, klDiv ν μ)
    (hfin : (⨅ ν ∈ Γ, klDiv ν μ) ≠ ∞) : ν₁ = ν₂ := by
  by_contra hne
  let a : ℝ≥0 := (2 : ℝ≥0)⁻¹; have ha : 0 < a := inv_pos.2 zero_lt_two
  have hab : a + a = 1 := NNReal.eq (by push_cast [a]; norm_num)
  have hmid : a • ν₁ + a • ν₂ ∈ Γ := hconv hν₁ hν₂ a.coe_nonneg a.coe_nonneg hab
  have hlt :=
    TauCeti.klDiv_smul_add_smul_lt (ρ := μ) ha ha hab (h1.symm ▸ hfin) (h2.symm ▸ hfin) hne
  have hsum : (a : ℝ≥0∞) * klDiv ν₁ μ + (a : ℝ≥0∞) * klDiv ν₂ μ = ⨅ ν ∈ Γ, klDiv ν μ := by
    rw [h1, h2, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  exact (biInf_le (fun ν ↦ klDiv ν μ) hmid).not_gt (hsum ▸ hlt)

/-- **Uniqueness of the `sanovRate` minimizer on a convex set of probability measures.** -/
theorem eq_of_sanovRate_eq_iInf_of_convex {μ : ProbabilityMeasure α}
    {Γ : Set (ProbabilityMeasure α)} (hconv : Convex ℝ≥0 (ProbabilityMeasure.toMeasure '' Γ))
    {ν₁ ν₂ : ProbabilityMeasure α} (hν₁ : ν₁ ∈ Γ) (hν₂ : ν₂ ∈ Γ)
    (h1 : sanovRate μ ν₁ = ⨅ ν ∈ Γ, sanovRate μ ν)
    (h2 : sanovRate μ ν₂ = ⨅ ν ∈ Γ, sanovRate μ ν)
    (hfin : (⨅ ν ∈ Γ, sanovRate μ ν) ≠ ∞) : ν₁ = ν₂ := by
  have hinf_eq : (⨅ ν ∈ ProbabilityMeasure.toMeasure '' Γ, klDiv ν (μ : Measure α)) =
      ⨅ ν ∈ Γ, sanovRate μ ν := by
    rw [iInf_image]; exact iInf_congr fun ν ↦ iInf_congr fun _ ↦ (sanovRate_def μ ν).symm
  exact ProbabilityMeasure.toMeasure_injective <|
    eq_of_klDiv_eq_iInf_of_convex (μ := (μ : Measure α)) hconv (mem_image_of_mem _ hν₁)
      (mem_image_of_mem _ hν₂) (by rw [hinf_eq, ← sanovRate_def]; exact h1)
      (by rw [hinf_eq, ← sanovRate_def]; exact h2) (hinf_eq.symm ▸ hfin)

end KLUniqueness

section SanovIProjection

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Existence of an $I$-projection on a Polish Borel space.** -/
theorem exists_isMinOn_sanovRate_of_isClosed (μ : ProbabilityMeasure E)
    {Γ : Set (ProbabilityMeasure E)} (hΓ : IsClosed Γ) {ν₀ : ProbabilityMeasure E}
    (hν₀ : ν₀ ∈ Γ) (hfin : sanovRate μ ν₀ ≠ ∞) :
    ∃ νstar ∈ Γ, sanovRate μ νstar = ⨅ ν ∈ Γ, sanovRate μ ν ∧ sanovRate μ νstar ≠ ∞ :=
  exists_isMinOn_of_isGoodRateFunction (isGoodRateFunction_sanovRate_polish μ) hΓ hν₀ hfin

/-- **Existence and uniqueness of the $I$-projection on a closed convex set.** -/
theorem existsUnique_sanovRate_eq_iInf_of_isClosed_convex (μ : ProbabilityMeasure E)
    {Γ : Set (ProbabilityMeasure E)} (hΓ : IsClosed Γ)
    (hconv : Convex ℝ≥0 (ProbabilityMeasure.toMeasure '' Γ))
    {ν₀ : ProbabilityMeasure E} (hν₀ : ν₀ ∈ Γ) (hfin : sanovRate μ ν₀ ≠ ∞) :
    ∃! νstar, νstar ∈ Γ ∧ sanovRate μ νstar = ⨅ ν ∈ Γ, sanovRate μ ν := by
  obtain ⟨νstar, hmem, hmin, hstar_fin⟩ := exists_isMinOn_sanovRate_of_isClosed μ hΓ hν₀ hfin
  exact ⟨νstar, ⟨hmem, hmin⟩, fun ν ⟨hν, hνmin⟩ ↦
    eq_of_sanovRate_eq_iInf_of_convex hconv hν hmem hνmin hmin (hmin ▸ hstar_fin)⟩

end SanovIProjection

/-! ### 2. Csiszár–Gibbs Pythagorean identities for exponential tilts -/

section GeneralTiltPythagorean

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}

/-- **Csiszár–Gibbs change-of-reference identity for exponential tilts (`EReal` form).** Both sides
equal `⊤` simultaneously when `klDiv ν μ = ∞`. -/
theorem klDiv_eq_klDiv_tilted_add_ereal [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hfν : Integrable f ν) :
    (klDiv ν μ : EReal) = (klDiv ν (μ.tilted f) : EReal) +
      ((∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ) : ℝ) : EReal) := by
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hfμ
  by_cases hνμ : ν ≪ μ
  swap
  · have hνt : ¬ (ν ≪ μ.tilted f) := fun h ↦ hνμ (h.trans (tilted_absolutelyContinuous μ f))
    rw [klDiv_of_not_ac hνμ, klDiv_of_not_ac hνt, EReal.coe_ennreal_top, EReal.top_add_coe]
  have hνt : ν ≪ μ.tilted f := hνμ.trans (absolutelyContinuous_tilted hfμ)
  have hiff : Integrable (llr ν (μ.tilted f)) ν ↔ Integrable (llr ν μ) ν :=
    ⟨fun ht ↦ (integrable_add_iff_integrable_right' (hfν.neg.add (integrable_const _))).1
        ((integrable_congr (llr_tilted_right hνμ hfμ)).1 ht),
      fun h ↦ integrable_llr_tilted_right hνμ hfν h hfμ⟩
  by_cases hint : Integrable (llr ν μ) ν
  swap
  · rw [klDiv_of_not_integrable hint, klDiv_of_not_integrable (mt hiff.1 hint),
      EReal.coe_ennreal_top, EReal.top_add_coe]
  have hint' := hiff.2 hint
  have hP := integral_llr_add_sub_measure_univ_nonneg hνμ hint
  have hT := integral_llr_add_sub_measure_univ_nonneg hνt hint'
  simp only [probReal_univ, add_sub_cancel_right] at hP hT
  rw [klDiv_of_ac_of_integrable hνμ hint, klDiv_of_ac_of_integrable hνt hint']
  simp only [probReal_univ, add_sub_cancel_right]
  rw [EReal.coe_ennreal_ofReal, max_eq_left hP, EReal.coe_ennreal_ofReal, max_eq_left hT,
    ← EReal.coe_add, integral_llr_tilted_right hνμ hfν hfμ hint]
  congr 1; ring

private lemma klDiv_tilted_coe_ereal [IsProbabilityMeasure μ]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f)) :
    (klDiv (μ.tilted f) μ : EReal) =
      ((∫ x, f x ∂(μ.tilted f) - log (∫ x, exp (f x) ∂μ) : ℝ) : EReal) := by
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hfμ
  have h := klDiv_eq_klDiv_tilted_add_ereal (μ := μ) (ν := μ.tilted f) hfμ hft
  rwa [klDiv_self, EReal.coe_ennreal_zero, zero_add] at h

/-- **Donsker–Varadhan variational lower bound** deduced from `klDiv_eq_klDiv_tilted_add_ereal`. -/
theorem ofReal_integral_sub_log_le_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hfν : Integrable f ν) :
    ENNReal.ofReal (∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ)) ≤ klDiv ν μ := by
  rcases le_total (∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ)) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h]; exact zero_le
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left h,
      klDiv_eq_klDiv_tilted_add_ereal hfμ hfν]
    exact (zero_add _).symm.trans_le (add_le_add (EReal.coe_ennreal_nonneg _) le_rfl)

/-- **Exact relative entropy of an exponential tilt.** -/
theorem klDiv_tilted_eq_ofReal [IsProbabilityMeasure μ]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f)) :
    klDiv (μ.tilted f) μ =
      ENNReal.ofReal (∫ x, f x ∂(μ.tilted f) - log (∫ x, exp (f x) ∂μ)) := by
  have h := klDiv_tilted_coe_ereal hfμ hft
  exact EReal.coe_ennreal_injective <| by
    rw [h, EReal.coe_ennreal_ofReal,
      max_eq_left (EReal.coe_nonneg.1 (h ▸ EReal.coe_ennreal_nonneg _))]

/-- The relative entropy of `μ.tilted f` to `μ` is finite whenever `f` is `(μ.tilted f)`-integrable.
-/
theorem klDiv_tilted_ne_top [IsProbabilityMeasure μ]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f)) :
    klDiv (μ.tilted f) μ ≠ ∞ :=
  (klDiv_tilted_eq_ofReal hfμ hft).symm ▸ ENNReal.ofReal_ne_top

/-- **Half-space Csiszár–Gibbs Pythagorean inequality.** -/
theorem klDiv_tilted_add_klDiv_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f))
    (hfν : Integrable f ν) (hle : ∫ x, f x ∂(μ.tilted f) ≤ ∫ x, f x ∂ν) :
    klDiv ν (μ.tilted f) + klDiv (μ.tilted f) μ ≤ klDiv ν μ := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add,
    klDiv_eq_klDiv_tilted_add_ereal hfμ hfν, klDiv_tilted_coe_ereal hfμ hft]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.2 (sub_le_sub_right hle _))

/-- **Hyperplane Csiszár–Gibbs Pythagorean identity.** -/
theorem klDiv_eq_klDiv_tilted_add_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f))
    (hfν : Integrable f ν) (heq : ∫ x, f x ∂ν = ∫ x, f x ∂(μ.tilted f)) :
    klDiv ν μ = klDiv ν (μ.tilted f) + klDiv (μ.tilted f) μ :=
  EReal.coe_ennreal_injective <| by
    rw [EReal.coe_ennreal_add, klDiv_eq_klDiv_tilted_add_ereal hfμ hfν, heq,
      klDiv_tilted_coe_ereal hfμ hft]

/-- **Minimality of the exponential tilt on a linear half-space.** -/
theorem klDiv_tilted_le_of_integral_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f))
    (hfν : Integrable f ν) (hle : ∫ x, f x ∂(μ.tilted f) ≤ ∫ x, f x ∂ν) :
    klDiv (μ.tilted f) μ ≤ klDiv ν μ :=
  (le_add_left le_rfl).trans (klDiv_tilted_add_klDiv_le hfμ hft hfν hle)

/-- **Uniqueness of the exponential tilt as $I$-projection on a linear half-space.** -/
theorem eq_tilted_of_klDiv_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfμ : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f))
    (hfν : Integrable f ν) (hle : ∫ x, f x ∂(μ.tilted f) ≤ ∫ x, f x ∂ν)
    (hkl : klDiv ν μ ≤ klDiv (μ.tilted f) μ) : ν = μ.tilted f := by
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hfμ
  exact (klDiv_eq_zero_iff (μ := ν) (ν := μ.tilted f)).1 <| nonpos_iff_eq_zero.1 <|
    ENNReal.le_of_add_le_add_right (klDiv_tilted_ne_top hfμ hft)
      (((klDiv_tilted_add_klDiv_le hfμ hft hfν hle).trans hkl).trans_eq (zero_add _).symm)

end GeneralTiltPythagorean

/-! ### 3. Multivariate and univariate exponential tilts -/

section MultivariateAndUnivariateTilts

private lemma integrable_inner_of_id {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (θ : EuclideanSpace ℝ (Fin d)) (hν : Integrable id ν) :
    Integrable (fun y ↦ ⟪θ, y⟫_ℝ) ν := (innerSL ℝ θ).integrable_comp hν

private lemma integral_inner_of_id {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (θ : EuclideanSpace ℝ (Fin d)) (hν : Integrable id ν) :
    ∫ y, ⟪θ, y⟫_ℝ ∂ν = ⟪θ, ∫ y, y ∂ν⟫_ℝ := (innerSL ℝ θ).integral_comp_comm hν

section Multivariate

variable {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)}

/-- **Pythagorean change-of-reference identity for `mvTilt` (`EReal` form).** -/
theorem klDiv_eq_klDiv_mvTilt_add_ereal [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : θ ∈ mvIntegrableExpSet μ) (hν : Integrable id ν) :
    (klDiv ν μ : EReal) = (klDiv ν (mvTilt μ θ) : EReal) +
      ((⟪θ, ∫ y, y ∂ν⟫_ℝ - mvCgf μ θ : ℝ) : EReal) := by
  rw [mvTilt_def, mvCgf_def, ← integral_inner_of_id θ hν]
  exact klDiv_eq_klDiv_tilted_add_ereal hθ (integrable_inner_of_id θ hν)

/-- **Unconditional pointwise Sanov-to-Cramér inequality (multivariate).** -/
theorem mvCramerRate_integral_le_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : Integrable id ν) : mvCramerRate μ (∫ y, y ∂ν) ≤ klDiv ν μ := by
  rw [mvCramerRate_def]; refine sSup_le ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
  rw [mvCgf_def, ← integral_inner_of_id θ hν]
  exact ofReal_integral_sub_log_le_klDiv hθ (integrable_inner_of_id θ hν)

/-- **Exact relative entropy of `mvTilt μ θ` against `μ`.** -/
theorem klDiv_mvTilt_eq_ofReal [IsProbabilityMeasure μ] (hθ : θ ∈ mvIntegrableExpSet μ)
    (hint : Integrable id (mvTilt μ θ)) :
    klDiv (mvTilt μ θ) μ = ENNReal.ofReal (⟪θ, ∫ y, y ∂(mvTilt μ θ)⟫_ℝ - mvCgf μ θ) := by
  rw [← integral_inner_of_id θ hint, mvTilt_def, mvCgf_def]
  exact klDiv_tilted_eq_ofReal hθ (integrable_inner_of_id θ (by rwa [← mvTilt_def]))

/-- **Relative entropy of `mvTilt μ θ` equals `mvCramerRate` at its mean.** -/
theorem klDiv_mvTilt_eq_mvCramerRate [IsProbabilityMeasure μ] (hθ : θ ∈ mvIntegrableExpSet μ)
    (hint : Integrable id (mvTilt μ θ)) :
    klDiv (mvTilt μ θ) μ = mvCramerRate μ (∫ y, y ∂(mvTilt μ θ)) := by
  have : IsProbabilityMeasure (mvTilt μ θ) := isProbabilityMeasure_mvTilt hθ
  exact le_antisymm ((klDiv_mvTilt_eq_ofReal hθ hint).trans_le (le_mvCramerRate_of_mem hθ _))
    (mvCramerRate_integral_le_klDiv hint)

/-- **Half-space Pythagorean inequality for `mvTilt`.** -/
theorem klDiv_mvTilt_add_klDiv_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : θ ∈ mvIntegrableExpSet μ) (hint : Integrable id (mvTilt μ θ)) (hν : Integrable id ν)
    (hle : ⟪θ, ∫ y, y ∂(mvTilt μ θ)⟫_ℝ ≤ ⟪θ, ∫ y, y ∂ν⟫_ℝ) :
    klDiv ν (mvTilt μ θ) + klDiv (mvTilt μ θ) μ ≤ klDiv ν μ := by
  rw [mvTilt_def]
  exact klDiv_tilted_add_klDiv_le hθ (integrable_inner_of_id θ (by rwa [← mvTilt_def]))
    (integrable_inner_of_id θ hν) (by
      rw [← mvTilt_def, integral_inner_of_id θ hint, integral_inner_of_id θ hν]; exact hle)

/-- **Hyperplane Pythagorean identity for `mvTilt`.** -/
theorem klDiv_eq_klDiv_mvTilt_add_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : θ ∈ mvIntegrableExpSet μ) (hint : Integrable id (mvTilt μ θ)) (hν : Integrable id ν)
    (heq : ⟪θ, ∫ y, y ∂ν⟫_ℝ = ⟪θ, ∫ y, y ∂(mvTilt μ θ)⟫_ℝ) :
    klDiv ν μ = klDiv ν (mvTilt μ θ) + klDiv (mvTilt μ θ) μ := by
  rw [mvTilt_def]
  exact klDiv_eq_klDiv_tilted_add_klDiv hθ (integrable_inner_of_id θ (by rwa [← mvTilt_def]))
    (integrable_inner_of_id θ hν) (by
      rw [← mvTilt_def, integral_inner_of_id θ hν, integral_inner_of_id θ hint]; exact heq)

/-- **Uniqueness of `mvTilt μ θ` as $I$-projection on the half-space.** -/
theorem eq_mvTilt_of_klDiv_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : θ ∈ mvIntegrableExpSet μ) (hint : Integrable id (mvTilt μ θ)) (hν : Integrable id ν)
    (hle : ⟪θ, ∫ y, y ∂(mvTilt μ θ)⟫_ℝ ≤ ⟪θ, ∫ y, y ∂ν⟫_ℝ)
    (hkl : klDiv ν μ ≤ klDiv (mvTilt μ θ) μ) : ν = mvTilt μ θ := by
  rw [mvTilt_def] at hkl ⊢
  exact eq_tilted_of_klDiv_le hθ (integrable_inner_of_id θ (by rwa [← mvTilt_def]))
    (integrable_inner_of_id θ hν) (by
      rw [← mvTilt_def, integral_inner_of_id θ hint, integral_inner_of_id θ hν]; exact hle) hkl

end Multivariate

section Univariate

variable {μ ν : Measure ℝ} {t : ℝ}

private lemma exp_mul_integrable (ht : t ∈ integrableExpSet id μ) :
    Integrable (fun y ↦ exp (t * y)) μ := by simpa [integrableExpSet] using ht

/-- **Pythagorean change-of-reference identity for 1D exponential tilt `μ.tilted (t * ·)`.** -/
theorem klDiv_eq_klDiv_tilted_mul_add_ereal [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : t ∈ integrableExpSet id μ) (hν : Integrable id ν) :
    (klDiv ν μ : EReal) = (klDiv ν (μ.tilted (t * ·)) : EReal) +
      ((t * ∫ y, y ∂ν - cgf id μ t : ℝ) : EReal) := by
  have h := klDiv_eq_klDiv_tilted_add_ereal (μ := μ) (ν := ν) (f := (t * ·))
    (exp_mul_integrable ht) (hν.const_mul t)
  rwa [integral_const_mul] at h

/-- **Unconditional pointwise Sanov-to-Cramér inequality (univariate).** -/
theorem cramerRate_id_integral_le_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : Integrable id ν) : cramerRate id μ (∫ y, y ∂ν) ≤ klDiv ν μ := by
  rw [cramerRate_def]; refine sSup_le ?_; rintro _ ⟨t, ht, rfl⟩; dsimp only
  have h := ofReal_integral_sub_log_le_klDiv (μ := μ) (ν := ν) (f := (t * ·))
    (exp_mul_integrable ht) (hν.const_mul t)
  rwa [integral_const_mul] at h

/-- **Exact relative entropy of 1D tilt `μ.tilted (t * ·)` against `μ`.** -/
theorem klDiv_tilted_mul_eq_ofReal [IsProbabilityMeasure μ] (ht : t ∈ integrableExpSet id μ)
    (hint : Integrable id (μ.tilted (t * ·))) :
    klDiv (μ.tilted (t * ·)) μ = ENNReal.ofReal (t * ∫ y, y ∂(μ.tilted (t * ·)) - cgf id μ t) := by
  have h := klDiv_tilted_eq_ofReal (μ := μ) (f := (t * ·)) (exp_mul_integrable ht)
    (hint.const_mul t)
  rwa [integral_const_mul] at h

/-- **Relative entropy of `μ.tilted (t * ·)` equals `cramerRate id μ` at its mean.** -/
theorem klDiv_tilted_mul_eq_cramerRate [IsProbabilityMeasure μ] (ht : t ∈ integrableExpSet id μ)
    (hint : Integrable id (μ.tilted (t * ·))) :
    klDiv (μ.tilted (t * ·)) μ = cramerRate id μ (∫ y, y ∂(μ.tilted (t * ·))) := by
  have : IsProbabilityMeasure (μ.tilted (t * ·)) :=
    isProbabilityMeasure_tilted (exp_mul_integrable ht)
  exact le_antisymm ((klDiv_tilted_mul_eq_ofReal ht hint).trans_le (le_cramerRate_of_mem ht _))
    (cramerRate_id_integral_le_klDiv hint)

/-- **Half-space Pythagorean inequality for 1D exponential tilt `μ.tilted (t * ·)`.** -/
theorem klDiv_tilted_mul_add_klDiv_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : t ∈ integrableExpSet id μ) (hint : Integrable id (μ.tilted (t * ·)))
    (hν : Integrable id ν) (hle : t * ∫ y, y ∂(μ.tilted (t * ·)) ≤ t * ∫ y, y ∂ν) :
    klDiv ν (μ.tilted (t * ·)) + klDiv (μ.tilted (t * ·)) μ ≤ klDiv ν μ :=
  klDiv_tilted_add_klDiv_le (f := (t * ·)) (exp_mul_integrable ht) (hint.const_mul t)
    (hν.const_mul t) (by rw [integral_const_mul, integral_const_mul]; exact hle)

/-- **Hyperplane Pythagorean identity for 1D exponential tilt `μ.tilted (t * ·)`.** -/
theorem klDiv_eq_klDiv_tilted_mul_add_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : t ∈ integrableExpSet id μ) (hint : Integrable id (μ.tilted (t * ·)))
    (hν : Integrable id ν) (heq : t * ∫ y, y ∂ν = t * ∫ y, y ∂(μ.tilted (t * ·))) :
    klDiv ν μ = klDiv ν (μ.tilted (t * ·)) + klDiv (μ.tilted (t * ·)) μ :=
  klDiv_eq_klDiv_tilted_add_klDiv (f := (t * ·)) (exp_mul_integrable ht) (hint.const_mul t)
    (hν.const_mul t) (by rw [integral_const_mul, integral_const_mul]; exact heq)

/-- **Uniqueness of 1D exponential tilt `μ.tilted (t * ·)` as $I$-projection.** -/
theorem eq_tilted_mul_of_klDiv_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ht : t ∈ integrableExpSet id μ) (hint : Integrable id (μ.tilted (t * ·)))
    (hν : Integrable id ν) (hle : t * ∫ y, y ∂(μ.tilted (t * ·)) ≤ t * ∫ y, y ∂ν)
    (hkl : klDiv ν μ ≤ klDiv (μ.tilted (t * ·)) μ) : ν = μ.tilted (t * ·) :=
  eq_tilted_of_klDiv_le (f := (t * ·)) (exp_mul_integrable ht) (hint.const_mul t) (hν.const_mul t)
    (by rw [integral_const_mul, integral_const_mul]; exact hle) hkl

end Univariate

end MultivariateAndUnivariateTilts

/-! ### 4. Sanov-to-Cramér mean contraction identities -/

section Contraction

variable {d : ℕ}

/-- **Set-level Sanov-to-Cramér lower bound (multivariate).** -/
theorem iInf_mvCramerRate_le_iInf_sanovRate (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    (⨅ x ∈ A, mvCramerRate (μ : Measure _) x) ≤
      ⨅ (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
        (_ : Integrable id (ν : Measure (EuclideanSpace ℝ (Fin d))))
        (_ : (∫ y, y ∂(ν : Measure _)) ∈ A), sanovRate μ ν :=
  le_iInf fun ν ↦ le_iInf fun hν ↦ le_iInf fun hmem ↦
    (biInf_le _ hmem).trans ((mvCramerRate_integral_le_klDiv hν).trans_eq (sanovRate_def μ ν).symm)

/-- **Set-level Sanov-to-Cramér lower bound (univariate).** -/
theorem iInf_cramerRate_le_iInf_sanovRate (μ : ProbabilityMeasure ℝ) (A : Set ℝ) :
    (⨅ x ∈ A, cramerRate id (μ : Measure ℝ) x) ≤
      ⨅ (ν : ProbabilityMeasure ℝ) (_ : Integrable id (ν : Measure ℝ))
        (_ : (∫ y, y ∂(ν : Measure ℝ)) ∈ A), sanovRate μ ν :=
  le_iInf fun ν ↦ le_iInf fun hν ↦ le_iInf fun hmem ↦
    (biInf_le _ hmem).trans ((cramerRate_id_integral_le_klDiv hν).trans_eq (sanovRate_def μ ν).symm)

/-- **Exact singleton attainment at the mean of a multivariate exponential tilt.** -/
theorem iInf_sanovRate_eq_mvCramerRate_of_mvTilt
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ mvIntegrableExpSet (μ : Measure _))
    (hint : Integrable id (mvTilt (μ : Measure _) θ)) :
    (⨅ (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (_ : Integrable id (ν : Measure (EuclideanSpace ℝ (Fin d))))
      (_ : ∫ y, y ∂(ν : Measure _) = ∫ y, y ∂(mvTilt (μ : Measure _) θ)), sanovRate μ ν) =
      mvCramerRate (μ : Measure _) (∫ y, y ∂(mvTilt (μ : Measure _) θ)) := by
  have : IsProbabilityMeasure (mvTilt (μ : Measure _) θ) := isProbabilityMeasure_mvTilt hθ
  let τ := (mvTilt (μ : Measure _) θ).toProbabilityMeasure
  refine le_antisymm ?_ (le_iInf fun _ ↦ le_iInf fun hν ↦ le_iInf fun hm ↦ by
    rw [← hm, sanovRate_def]; exact mvCramerRate_integral_le_klDiv hν)
  have h1 : Integrable id (τ : Measure (EuclideanSpace ℝ (Fin d))) := by simpa [τ] using hint
  have h2 : ∫ y, y ∂(τ : Measure _) = ∫ y, y ∂(mvTilt (μ : Measure _) θ) := by simp [τ]
  refine (iInf_le_of_le τ ((iInf_le _ h1).trans (iInf_le _ h2))).trans_eq ?_
  simp only [sanovRate_def, τ, Measure.coe_toProbabilityMeasure]
  exact klDiv_mvTilt_eq_mvCramerRate hθ hint

/-- **Exact singleton attainment at the mean of a univariate exponential tilt.** -/
theorem iInf_sanovRate_eq_cramerRate_of_tilted_mul (μ : ProbabilityMeasure ℝ) {t : ℝ}
    (ht : t ∈ integrableExpSet id (μ : Measure ℝ))
    (hint : Integrable id ((μ : Measure ℝ).tilted (t * ·))) :
    (⨅ (ν : ProbabilityMeasure ℝ) (_ : Integrable id (ν : Measure ℝ))
      (_ : ∫ y, y ∂(ν : Measure ℝ) = ∫ y, y ∂((μ : Measure ℝ).tilted (t * ·))), sanovRate μ ν) =
      cramerRate id (μ : Measure ℝ) (∫ y, y ∂((μ : Measure ℝ).tilted (t * ·))) := by
  have : IsProbabilityMeasure ((μ : Measure ℝ).tilted (t * ·)) :=
    isProbabilityMeasure_tilted (by simpa [integrableExpSet] using ht)
  let τ := ((μ : Measure ℝ).tilted (t * ·)).toProbabilityMeasure
  refine le_antisymm ?_ (le_iInf fun _ ↦ le_iInf fun hν ↦ le_iInf fun hm ↦ by
    rw [← hm, sanovRate_def]; exact cramerRate_id_integral_le_klDiv hν)
  have h1 : Integrable id (τ : Measure ℝ) := by simpa [τ] using hint
  have h2 : ∫ y, y ∂(τ : Measure ℝ) = ∫ y, y ∂((μ : Measure ℝ).tilted (t * ·)) := by simp [τ]
  refine (iInf_le_of_le τ ((iInf_le _ h1).trans (iInf_le _ h2))).trans_eq ?_
  simp only [sanovRate_def, τ, Measure.coe_toProbabilityMeasure]
  exact klDiv_tilted_mul_eq_cramerRate ht hint

/-! #### Truncated exponential tilts for unconditional mean contraction -/

private lemma norm_exp_inner_le_closedBall {M : ℝ} (θ y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M) :
    ‖exp ⟪θ, y⟫_ℝ‖ ≤ exp (‖θ‖ * max M 0) := by
  rw [Real.norm_of_nonneg (exp_pos _).le]
  have hyM : ‖y‖ ≤ max M 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy : ‖y‖ ≤ M).trans (le_max_left M 0)
  exact exp_le_exp.2 <| (le_abs_self _).trans <| (abs_real_inner_le_norm θ y).trans <|
    mul_le_mul_of_nonneg_left hyM (norm_nonneg θ)

private lemma integrableOn_exp_closedBall (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (M : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ exp ⟪θ, y⟫_ℝ) (Metric.closedBall 0 M) μ :=
  (integrableOn_const (hs := measure_ne_top μ _)).mono' (by fun_prop)
    ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun y hy ↦
      norm_exp_inner_le_closedBall θ y hy)

private lemma setIntegral_exp_closedBall_pos {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] {M : ℝ} (hq : 0 < μ (Metric.closedBall 0 M))
    (θ : EuclideanSpace ℝ (Fin d)) : 0 < ∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ := by
  have : NeZero (μ.restrict (Metric.closedBall 0 M)) := ⟨fun h0 ↦ by
    have h1 := congrArg (· (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M)) h0
    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_self,
      FunLike.coe_zero, Pi.zero_apply] at h1; exact hq.ne' h1⟩
  exact integral_exp_pos (integrableOn_exp_closedBall μ M θ)

private lemma continuous_setIntegral_exp_closedBall (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (M : ℝ) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
      ∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦
    continuousAt_of_dominated (μ := μ.restrict (Metric.closedBall 0 M))
      (bound := fun _ ↦ exp ((‖θ₀‖ + 1) * max M 0)) (Eventually.of_forall fun _ ↦ by fun_prop) ?_
      (integrable_const _) (ae_of_all _ fun _ ↦ by fun_prop)
  filter_upwards [Metric.ball_mem_nhds θ₀ zero_lt_one] with θ hθ
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
  have hθn : ‖θ‖ ≤ ‖θ₀‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    have := norm_add_le (θ - θ₀) θ₀; rw [sub_add_cancel] at this; linarith
  exact (norm_exp_inner_le_closedBall θ y hy).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθn (le_max_right M 0)))

private lemma cond_closedBall_isProb {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {M : ℝ} (hq : 0 < μ (Metric.closedBall 0 M)) :
    IsProbabilityMeasure ((μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M)) :=
  ⟨by simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hq.ne' (measure_ne_top _ _)⟩

private lemma cond_closedBall_supp {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {M : ℝ} (hq : 0 < μ (Metric.closedBall 0 M)) :
    ((μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M))
      (Metric.closedBall 0 M) = 1 := by
  change (μ (Metric.closedBall 0 M))⁻¹ * (μ.restrict (Metric.closedBall 0 M)) _ = 1
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_self]
  exact ENNReal.inv_mul_cancel hq.ne' (measure_ne_top _ _)

private lemma mvIntegrableExpSet_of_supp {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] {M : ℝ} (hsupp : ν (Metric.closedBall 0 M) = 1) :
    mvIntegrableExpSet ν = univ :=
  eq_univ_of_forall fun θ ↦ (integrable_const (exp (‖θ‖ * max M 0))).mono' (by fun_prop)
    ((ae_iff.mpr ((prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mpr hsupp)).mono
      fun y hy ↦ norm_exp_inner_le_closedBall θ y hy)

private lemma mvTilt_cond_closedBall_props {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] {M : ℝ} (hq : 0 < μ (Metric.closedBall 0 M))
    (θ : EuclideanSpace ℝ (Fin d)) :
    let ν := (μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M)
    let τ := mvTilt ν θ
    IsProbabilityMeasure τ ∧ mvIntegrableExpSet τ = univ ∧ Integrable id τ := by
  intro ν τ
  have : IsProbabilityMeasure ν := cond_closedBall_isProb hq
  have hdom_ν : mvIntegrableExpSet ν = univ := mvIntegrableExpSet_of_supp (cond_closedBall_supp hq)
  have hprob : IsProbabilityMeasure τ := isProbabilityMeasure_mvTilt (by simp [hdom_ν])
  have hdom_τ : mvIntegrableExpSet τ = univ := mvIntegrableExpSet_of_supp <|
    (prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mp
      ((tilted_absolutelyContinuous ν _)
        ((prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mpr
          (cond_closedBall_supp hq)))
  exact ⟨hprob, hdom_τ,
    integrable_id_of_zero_mem_interior_mvIntegrableExpSet (μ := τ) (by simp [hdom_τ])⟩

private lemma log_setIntegral_closedBall_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] {M : ℝ} (hq : 0 < μ (Metric.closedBall 0 M))
    (θ : EuclideanSpace ℝ (Fin d)) :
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

private lemma truncated_tilted_mean_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {M σ : ℝ} (hq : 0 < μ (Metric.closedBall 0 M))
    {x θ_star : EuclideanSpace ℝ (Fin d)}
    (hmax : ∀ θ : EuclideanSpace ℝ (Fin d),
      ⟪θ, x⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ) - (σ ^ 2 / 2) * ‖θ‖ ^ 2 ≤
      ⟪θ_star, x⟫_ℝ - log (∫ y in Metric.closedBall 0 M, exp ⟪θ_star, y⟫_ℝ ∂μ) -
        (σ ^ 2 / 2) * ‖θ_star‖ ^ 2) :
    ∫ y, y ∂(mvTilt ((μ (Metric.closedBall 0 M))⁻¹ •
      μ.restrict (Metric.closedBall 0 M)) θ_star) = x - (σ ^ 2) • θ_star := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M
  let ν := (μ K)⁻¹ • μ.restrict K; have : IsProbabilityMeasure ν := cond_closedBall_isProb hq
  have hdom_ν : mvIntegrableExpSet ν = univ := mvIntegrableExpSet_of_supp (cond_closedBall_supp hq)
  let τ := mvTilt ν θ_star
  obtain ⟨_, hdom_τ, hτ_int⟩ := mvTilt_cond_closedBall_props hq θ_star
  have hinner_eq (v : EuclideanSpace ℝ (Fin d)) :
      ⟪v, ∫ y, y ∂τ⟫_ℝ = ⟪v, x - (σ ^ 2) • θ_star⟫_ℝ := by
    let ψ : ℝ → ℝ := fun t ↦ ⟪θ_star + t • v, x⟫_ℝ -
      log (∫ y in K, exp ⟪θ_star + t • v, y⟫_ℝ ∂μ) - (σ ^ 2 / 2) * ‖θ_star + t • v‖ ^ 2
    have h0_v : (0 : ℝ) ∈ interior (integrableExpSet (fun y ↦ ⟪v, y⟫_ℝ) τ) := by
      have : integrableExpSet (fun y ↦ ⟪v, y⟫_ℝ) τ = univ :=
        eq_univ_of_forall fun t ↦
          (smul_mem_mvIntegrableExpSet_iff v t).mp (mem_mvIntegrableExpSet_iff.mp
            (hdom_τ.symm ▸ mem_univ (t • v)))
      simp [this]
    have hderiv_cgf : HasDerivAt (cgf (fun y ↦ ⟪v, y⟫_ℝ) τ) ⟪v, ∫ y, y ∂τ⟫_ℝ 0 := by
      have hd := (analyticAt_cgf h0_v).differentiableAt.hasDerivAt
      rwa [deriv_cgf_zero h0_v, probReal_univ, div_one, integral_inner_of_id v hτ_int] at hd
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
    have hd3 : HasDerivAt (fun t : ℝ ↦ (σ ^ 2 / 2) *
        (‖θ_star‖ ^ 2 + 2 * t * ⟪θ_star, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2)) (σ ^ 2 * ⟪θ_star, v⟫_ℝ) 0 := by
      have hq1 : HasDerivAt (fun t : ℝ ↦ ‖θ_star‖ ^ 2 + 2 * t * ⟪θ_star, v⟫_ℝ)
          (2 * ⟪θ_star, v⟫_ℝ) 0 := by
        simpa [mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
          ⟪θ_star, v⟫_ℝ).const_add (‖θ_star‖ ^ 2)
      convert ((hq1.add (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2))).const_mul
        (σ ^ 2 / 2)) using 1; ring
    have hmax0 : IsLocalMax ψ 0 :=
      Eventually.of_forall fun t ↦ by simpa [ψ] using hmax (θ_star + t • v)
    have h0_eq := hmax0.hasDerivAt_eq_zero
      (show HasDerivAt ψ (⟪v, x⟫_ℝ - ⟪v, ∫ y, y ∂τ⟫_ℝ - σ ^ 2 * ⟪θ_star, v⟫_ℝ) 0 by
        rw [hψ_eq]; exact (hd1.sub (hderiv_cgf.const_add _)).sub hd3)
    rw [real_inner_comm v θ_star] at h0_eq; rw [inner_sub_right, inner_smul_right]; linarith
  exact sub_eq_zero.mp
    (inner_self_eq_zero (𝕜 := ℝ).mp (by rw [inner_sub_right, hinner_eq, sub_self]))

private lemma exists_truncated_gaussian_max {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {x : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ≥0}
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
    setIntegral_mono_set (integrableOn_exp_closedBall μ _ θ)
      (ae_of_all _ fun _ ↦ (exp_pos _).le) (Eventually.of_forall (hK_mono hk))
  let f (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ := log (F k θ)
  have hf_cont (k : ℕ) : Continuous (f k) :=
    (continuous_setIntegral_exp_closedBall μ _).log fun θ ↦ (hF_pos k θ).ne'
  have hf_lower (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
      log (μ (K 0)).toReal - (M₀ : ℝ) * ‖θ‖ ≤ f k θ := by
    have hF0 : (μ (K 0)).toReal * exp (-((M₀ : ℝ) * ‖θ‖)) ≤ F 0 θ := by
      rw [show (μ (K 0)).toReal * exp (-((M₀ : ℝ) * ‖θ‖)) =
          ∫ _ in K 0, exp (-((M₀ : ℝ) * ‖θ‖)) ∂μ by
            rw [setIntegral_const, smul_eq_mul, Measure.real]]
      exact setIntegral_mono_on (integrableOn_const (by finiteness))
        (integrableOn_exp_closedBall μ _ θ) Metric.isClosed_closedBall.measurableSet fun y hy ↦
          exp_le_exp.mpr (by
            have hy' : ‖y‖ ≤ (M₀ : ℝ) := by
              simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
            nlinarith [neg_abs_le ⟪θ, y⟫_ℝ, abs_real_inner_le_norm θ y,
              norm_nonneg θ, norm_nonneg y])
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
      simp_rw [show ∀ k, ENNReal.ofReal (F k θ) = ∫⁻ y, (K k).indicator
          (fun z ↦ ENNReal.ofReal (exp ⟪θ, z⟫_ℝ)) y ∂μ from fun k ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_closedBall μ _ θ)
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
      have hge' : u ≤ ⟪θ, x⟫_ℝ - log (F (u_fin.sup id) θ) := hge
      change u ≤ ⟪θ, x⟫_ℝ - log (F m θ); linarith⟩
  have h0ball : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 Rσ :=
    Metric.mem_closedBall_self (zero_le_one.trans (le_max_left _ _))
  obtain ⟨θ_star, hθ_ball, hmax_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Rσ).exists_isMaxOn ⟨0, h0ball⟩
      (hΦ_cont k).continuousOn
  have hθ_global (θ : EuclideanSpace ℝ (Fin d)) : Φ k θ ≤ Φ k θ_star := by
    by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rσ
    · exact hmax_ball hθ
    · exact (hΦ_neg k θ (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hθ))).le
        |>.trans ((hΦ0 k).trans (hmax_ball h0ball))
  refine ⟨((M₀ + k : ℕ) : ℝ), σ, θ_star, hq_pos k, hθ_global,
    by linarith [hg_lt θ_star hθ_ball, show 0 ≤ (σ ^ 2 / 2) * ‖θ_star‖ ^ 2 by positivity], ?_⟩
  have hquad_lt : (σ ^ 2 / 2) * ‖θ_star‖ ^ 2 < u := by
    have h0le : 0 ≤ Φ k θ_star := (hΦ0 k).trans (hθ_global 0)
    dsimp only [Φ] at h0le; linarith [hg_lt θ_star hθ_ball]
  have h2 : 2 * σ ^ 2 * u < (δ / 2) ^ 2 := by
    dsimp only [σ]
    rw [show 2 * (δ / (4 * (u + 1))) ^ 2 * u = (2 * u * δ ^ 2) / (16 * (u + 1) ^ 2) by
      field_simp [show (u + 1) ≠ 0 by positivity]; ring, div_lt_iff₀ (by positivity)]
    nlinarith [show u < (u + 1) ^ 2 by nlinarith, sq_pos_of_pos hδ]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    calc (σ ^ 2 * ‖θ_star‖) ^ 2 = 2 * σ ^ 2 * ((σ ^ 2 / 2) * ‖θ_star‖ ^ 2) := by ring
      _ < 2 * σ ^ 2 * u := mul_lt_mul_of_pos_left hquad_lt (by positivity)
      _ < (δ / 2) ^ 2 := h2)

private lemma klDiv_mvTilt_cond_closedBall_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {M : ℝ} (hq : 0 < μ (Metric.closedBall 0 M))
    (θ : EuclideanSpace ℝ (Fin d)) :
    klDiv (mvTilt ((μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M)) θ) μ =
      ENNReal.ofReal (⟪θ, ∫ y, y ∂(mvTilt ((μ (Metric.closedBall 0 M))⁻¹ •
          μ.restrict (Metric.closedBall 0 M)) θ)⟫_ℝ -
        log (∫ y in Metric.closedBall 0 M, exp ⟪θ, y⟫_ℝ ∂μ)) := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M; let q := μ K
  have hq_top : q ≠ ∞ := measure_ne_top μ K
  have hq_r : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq_top
  let ν := q⁻¹ • μ.restrict K; have : IsProbabilityMeasure ν := cond_closedBall_isProb hq
  let τ := mvTilt ν θ
  obtain ⟨_, _, hτ_int_id⟩ := mvTilt_cond_closedBall_props hq θ
  let Z : ℝ := ∫ y in K, exp ⟪θ, y⟫_ℝ ∂μ
  have hZ : 0 < Z := setIntegral_exp_closedBall_pos hq θ
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := K.indicator fun y ↦ ENNReal.ofReal (exp ⟪θ, y⟫_ℝ / Z)
  have hg_meas : Measurable g :=
    (by fun_prop : Measurable _).indicator Metric.isClosed_closedBall.measurableSet
  have hτ_eq : τ = μ.withDensity g := by
    ext A hA; dsimp only [τ]; rw [mvTilt_def, tilted_apply' _ _ hA, withDensity_apply _ hA]
    have hZM : ∫ y, exp ⟪θ, y⟫_ℝ ∂ν = q.toReal⁻¹ * Z := by
      dsimp only [ν, Z]; rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have hlin : ∫⁻ y in A, ENNReal.ofReal (exp ⟪θ, y⟫_ℝ / ∫ z, exp ⟪θ, z⟫_ℝ ∂ν) ∂ν =
        q⁻¹ * ∫⁻ y in A ∩ K, ENNReal.ofReal (exp ⟪θ, y⟫_ℝ / (q.toReal⁻¹ * Z)) ∂μ := by
      dsimp only [ν]; rw [hZM, setLIntegral_smul_measure, smul_eq_mul, Measure.restrict_restrict hA]
    have hg_int : ∫⁻ y in A, g y ∂μ = ∫⁻ y in A ∩ K, ENNReal.ofReal (exp ⟪θ, y⟫_ℝ / Z) ∂μ := by
      dsimp only [g]; rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,
        Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet, Set.inter_comm]
    rw [hlin, ← lintegral_const_mul _ (by fun_prop), hg_int]
    refine setLIntegral_congr_fun (hA.inter Metric.isClosed_closedBall.measurableSet) fun y _ ↦ ?_
    rw [show q⁻¹ = ENNReal.ofReal q.toReal⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos hq_r, ENNReal.ofReal_toReal hq_top],
      ← ENNReal.ofReal_mul (inv_pos.2 hq_r).le]; congr 1; field_simp [hq_r.ne', hZ.ne']
  have hac : τ ≪ μ := hτ_eq ▸ withDensity_absolutelyContinuous μ g
  have hτ_supp : ∀ᵐ y ∂τ, y ∈ K := by
    change τ Kᶜ = 0
    exact (tilted_absolutelyContinuous ν _)
      ((prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).2
        (cond_closedBall_supp hq))
  have hllr_ae : llr τ μ =ᵐ[τ] fun y ↦ ⟪θ, y⟫_ℝ - log Z := by
    filter_upwards [hac.ae_le (hτ_eq ▸ Measure.rnDeriv_withDensity μ hg_meas), hτ_supp] with
      y hy hyK
    change log (τ.rnDeriv μ y).toReal = ⟪θ, y⟫_ℝ - log Z
    rw [hy]; dsimp only [g]
    rw [indicator_of_mem hyK, ENNReal.toReal_ofReal (div_pos (exp_pos _) hZ).le,
      log_div (exp_pos _).ne' hZ.ne', log_exp]
  have hint_llr : Integrable (llr τ μ) τ :=
    (integrable_congr hllr_ae).2 ((integrable_inner_of_id θ hτ_int_id).sub (integrable_const _))
  rw [klDiv_of_ac_of_integrable hac hint_llr]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr_ae, integral_sub (integrable_inner_of_id θ hτ_int_id)
    (integrable_const _), integral_inner_of_id θ hτ_int_id, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- **Unconditional truncated-tilt approximation lemma.** -/
theorem exists_probMeasure_integral_mem_ball_klDiv_lt
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {x : EuclideanSpace ℝ (Fin d)} (hx : mvCramerRate μ x ≠ ∞) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      Integrable id (ν : Measure (EuclideanSpace ℝ (Fin d))) ∧
        ‖∫ y, y ∂(ν : Measure _) - x‖ < δ ∧
        klDiv (ν : Measure _) μ < mvCramerRate μ x + ENNReal.ofReal ε := by
  lift mvCramerRate μ x to ℝ≥0 using hx with r₀ hr₀
  have hr₀_bd (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ mvIntegrableExpSet μ) :
      ⟪θ, x⟫_ℝ - mvCgf μ θ ≤ (r₀ : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff r₀.coe_nonneg).mp
      (ENNReal.ofReal_coe_nnreal ▸ hr₀ ▸ le_sSup ⟨θ, hθ, rfl⟩)
  obtain ⟨M, σ, θ_star, hq_pos, hmax, hΦ_lt, hnorm_lt⟩ :=
    exists_truncated_gaussian_max hr₀_bd hδ hε
  let τ := mvTilt ((μ (Metric.closedBall 0 M))⁻¹ • μ.restrict (Metric.closedBall 0 M)) θ_star
  obtain ⟨_, _, hτ_int⟩ := mvTilt_cond_closedBall_props hq_pos θ_star
  have hmean : ∫ y, y ∂τ = x - (σ ^ 2) • θ_star := truncated_tilted_mean_eq hq_pos hmax
  refine ⟨τ.toProbabilityMeasure, by simpa using hτ_int, ?_, ?_⟩
  · simp only [Measure.coe_toProbabilityMeasure, hmean, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (sq_nonneg σ)]
    exact hnorm_lt.trans (half_lt_self hδ)
  · simp only [Measure.coe_toProbabilityMeasure]
    rw [klDiv_mvTilt_cond_closedBall_eq hq_pos θ_star, hmean]
    have hinner : ⟪θ_star, x - (σ ^ 2) • θ_star⟫_ℝ = ⟪θ_star, x⟫_ℝ - σ ^ 2 * ‖θ_star‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [← ENNReal.ofReal_coe_nnreal (p := r₀), ← ENNReal.ofReal_add r₀.coe_nonneg hε.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by
      rw [hinner]; linarith [show 0 ≤ (σ ^ 2 / 2) * ‖θ_star‖ ^ 2 by positivity])

/-- **Exact Sanov-to-Cramér mean contraction on open sets (multivariate).** -/
theorem iInf_sanovRate_eq_iInf_mvCramerRate_of_isOpen
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) :
    (⨅ (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (_ : Integrable id (ν : Measure (EuclideanSpace ℝ (Fin d))))
      (_ : (∫ y, y ∂(ν : Measure _)) ∈ U), sanovRate μ ν) =
      ⨅ x ∈ U, mvCramerRate (μ : Measure _) x := by
  refine le_antisymm ?_ (iInf_mvCramerRate_le_iInf_sanovRate μ U)
  refine le_iInf fun x ↦ le_iInf fun hxU ↦ ?_
  by_cases hx_top : mvCramerRate (μ : Measure _) x = ∞
  · rw [hx_top]; exact le_top
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨ε, hε, hle_r⟩ :
      ∃ ε : ℝ, 0 < ε ∧ mvCramerRate (μ : Measure _) x + ENNReal.ofReal ε ≤ r := by
    cases r with
    | top => exact ⟨1, zero_lt_one, le_top⟩
    | coe r_nn =>
      lift mvCramerRate (μ : Measure _) x to ℝ≥0 using hx_top with m hm
      have hlt : (m : ℝ) < (r_nn : ℝ) := by exact_mod_cast (ENNReal.coe_lt_coe.1 hr)
      refine ⟨(r_nn : ℝ) - (m : ℝ), sub_pos.2 hlt, ?_⟩
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add m.coe_nonneg (sub_nonneg.2 hlt.le),
        add_sub_cancel, ENNReal.ofReal_coe_nnreal]
  obtain ⟨ν, hν_int, hdist, hkl_lt⟩ :=
    exists_probMeasure_integral_mem_ball_klDiv_lt (μ : Measure (EuclideanSpace ℝ (Fin d)))
      (x := x) hx_top hδ hε
  exact (iInf_le_of_le ν (iInf_le_of_le hν_int
    (iInf_le_of_le (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)) le_rfl))).trans <|
    (sanovRate_def μ ν).le.trans (hkl_lt.le.trans hle_r)

/-- **Exact Sanov-to-Cramér mean contraction on regular sets (multivariate).** -/
theorem iInf_sanovRate_eq_iInf_mvCramerRate_of_interior_eq
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hreg : (⨅ x ∈ interior A, mvCramerRate (μ : Measure _) x) =
      ⨅ x ∈ A, mvCramerRate (μ : Measure _) x) :
    (⨅ (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (_ : Integrable id (ν : Measure (EuclideanSpace ℝ (Fin d))))
      (_ : (∫ y, y ∂(ν : Measure _)) ∈ A), sanovRate μ ν) =
      ⨅ x ∈ A, mvCramerRate (μ : Measure _) x := by
  refine le_antisymm ?_ (iInf_mvCramerRate_le_iInf_sanovRate μ A)
  rw [← hreg, ← iInf_sanovRate_eq_iInf_mvCramerRate_of_isOpen μ isOpen_interior]
  exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hmem ↦ ⟨interior_subset hmem, le_rfl⟩

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    klDiv (ν.map e) (μ.map e) = klDiv ν μ := by
  refine le_antisymm (klDiv_map_le ν μ e.measurable) ?_
  have h := klDiv_map_le (ν.map e) (μ.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h

/-- **Exact Sanov-to-Cramér mean contraction on open sets (univariate `ℝ`).** -/
theorem iInf_sanovRate_eq_iInf_cramerRate_of_isOpen (μ : ProbabilityMeasure ℝ) {U : Set ℝ}
    (hU : IsOpen U) :
    (⨅ (ν : ProbabilityMeasure ℝ) (_ : Integrable id (ν : Measure ℝ))
      (_ : (∫ y, y ∂(ν : Measure ℝ)) ∈ U), sanovRate μ ν) =
      ⨅ x ∈ U, cramerRate id (μ : Measure ℝ) x := by
  let e := euclideanFinOneEquiv; let e_meas := e.toHomeomorph.toMeasurableEquiv
  have : IsProbabilityMeasure ((μ : Measure ℝ).map e) :=
    ⟨by rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let μ₁ := ((μ : Measure ℝ).map e).toProbabilityMeasure
  have hrhs : (⨅ x ∈ e '' U, mvCramerRate (μ₁ : Measure _) x) =
      ⨅ x ∈ U, cramerRate id (μ : Measure ℝ) x := by
    simp only [iInf_image, μ₁, Measure.coe_toProbabilityMeasure]
    exact iInf_congr fun x ↦ iInf_congr fun _ ↦ mvCramerRate_map_euclideanFinOneEquiv _ x
  refine le_antisymm ?_ (iInf_cramerRate_le_iInf_sanovRate μ U)
  have hU' : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  rw [← hrhs, ← iInf_sanovRate_eq_iInf_mvCramerRate_of_isOpen μ₁ hU']
  refine le_iInf fun ν₁ ↦ le_iInf fun hν₁_int ↦ le_iInf fun hν₁_mem ↦ ?_
  have : IsProbabilityMeasure ((ν₁ : Measure _).map e.symm) :=
    ⟨by rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  let ν := ((ν₁ : Measure _).map e.symm).toProbabilityMeasure
  have hν_int : Integrable id (ν : Measure ℝ) := by
    simp only [ν, Measure.coe_toProbabilityMeasure]
    rw [integrable_map_measure (by fun_prop) e.symm.continuous.measurable.aemeasurable]
    exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hν₁_int
  have hν_mem : (∫ y, y ∂(ν : Measure ℝ)) ∈ U := by
    have hmean : ∫ y, y ∂(ν : Measure ℝ) = e.symm (∫ y, y ∂(ν₁ : Measure _)) := by
      simp only [ν, Measure.coe_toProbabilityMeasure]
      rw [integral_map e.symm.continuous.measurable.aemeasurable (by fun_prop)]
      exact e.symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hν₁_int
    obtain ⟨u, huU, hEq⟩ := hν₁_mem; rwa [hmean, ← hEq, e.symm_apply_apply]
  have hkl : sanovRate μ ν = sanovRate μ₁ ν₁ := by
    rw [sanovRate_def, sanovRate_def]; simp only [ν, μ₁, Measure.coe_toProbabilityMeasure]
    have hmap : ((ν₁ : Measure _).map e.symm).map e_meas = (ν₁ : Measure _) := by
      rw [Measure.map_map e_meas.measurable e.symm.continuous.measurable]
      change (ν₁ : Measure _).map (e ∘ e.symm) = (ν₁ : Measure _); simp
    rw [← klDiv_map_measurableEquiv e_meas ((ν₁ : Measure _).map e.symm) (μ : Measure ℝ), hmap]; rfl
  exact iInf_le_of_le ν (iInf_le_of_le hν_int (iInf_le_of_le hν_mem hkl.le))

/-- **Exact Sanov-to-Cramér mean contraction on regular sets (univariate `ℝ`).** -/
theorem iInf_sanovRate_eq_iInf_cramerRate_of_interior_eq (μ : ProbabilityMeasure ℝ) {A : Set ℝ}
    (hreg : (⨅ x ∈ interior A, cramerRate id (μ : Measure ℝ) x) =
      ⨅ x ∈ A, cramerRate id (μ : Measure ℝ) x) :
    (⨅ (ν : ProbabilityMeasure ℝ) (_ : Integrable id (ν : Measure ℝ))
      (_ : (∫ y, y ∂(ν : Measure ℝ)) ∈ A), sanovRate μ ν) =
      ⨅ x ∈ A, cramerRate id (μ : Measure ℝ) x := by
  refine le_antisymm ?_ (iInf_cramerRate_le_iInf_sanovRate μ A)
  rw [← hreg, ← iInf_sanovRate_eq_iInf_cramerRate_of_isOpen μ isOpen_interior]
  exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hmem ↦ ⟨interior_subset hmem, le_rfl⟩

end Contraction

/-! ### 5. Abstract Gibbs Conditioning Principle -/

section AbstractGibbs

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]

private lemma coe_ennreal_eq_coe_toReal {a : ℝ≥0∞} (ha : a ≠ ∞) :
    (a : EReal) = (a.toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal ha]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private lemma mul_ereal_log_div_eq {e : ℝ≥0} (he : 0 < e) {a b : ℝ≥0∞}
    (hb0 : b ≠ 0) (hbtop : b ≠ ∞) :
    ((e : ℝ) : EReal) * ENNReal.log (a / b) =
      ((e : ℝ) : EReal) * ENNReal.log a - ((e : ℝ) : EReal) * ENNReal.log b := by
  rw [div_eq_mul_inv, ENNReal.log_mul_add, ENNReal.log_inv,
    ENNReal.log_pos_real' (ENNReal.toReal_pos hb0 hbtop)]
  have hepos : (0 : EReal) < ((e : ℝ) : EReal) := EReal.coe_pos.2 (NNReal.coe_pos.2 he)
  rcases ENNReal.trichotomy a with rfl | rfl | ha
  · rw [ENNReal.log_zero, EReal.bot_add, EReal.mul_bot_of_pos hepos, sub_eq_add_neg, EReal.bot_add]
  · rw [ENNReal.log_top, ← EReal.coe_neg, EReal.top_add_coe, EReal.mul_top_of_pos hepos,
      ← EReal.coe_mul, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
  · rw [ENNReal.log_pos_real' ha]; norm_cast; ring

private lemma limsup_sub_le_limsup_sub_liminf {l : Filter ι} {u v : ι → EReal}
    (hv_bot : liminf v l ≠ ⊥) (hv_top : liminf v l ≠ ⊤) :
    limsup (fun i ↦ u i - v i) l ≤ limsup u l - liminf v l := by
  have h1 : limsup (fun i ↦ -v i) l = -liminf v l := by
    have h := congrArg Neg.neg (EReal.liminf_neg (f := l) (v := fun i ↦ -v i))
    have hnn : -(fun i ↦ -v i) = v := funext fun i ↦ neg_neg (v i)
    rw [hnn, neg_neg] at h; exact h.symm
  have hadd := EReal.limsup_add_le (f := l) (u := u) (v := fun i ↦ -v i)
    (Or.inr (h1 ▸ mt (by simp) hv_bot)) (Or.inr (h1 ▸ mt (by simp) hv_top))
  have heq : (fun i ↦ u i - v i) = u + fun i ↦ -v i := funext fun i ↦ sub_eq_add_neg (u i) (v i)
  rw [heq, sub_eq_add_neg]; exact h1 ▸ hadd

/-- If `P` satisfies an LDP with speed `ε` (`ε > 0` eventually) and `⨅ x ∈ interior Γ, I x ≠ ∞`,
then `P i Γ > 0` eventually along `l`. -/
theorem eventually_measure_pos_of_hasLDP {l : Filter ι} {ε : ι → ℝ≥0} {P : ι → Measure X}
    {I : X → ℝ≥0∞} (hLDP : HasLDP l ε P I) (hε : ∀ᶠ i in l, 0 < ε i)
    {Γ : Set X} (hfin : (⨅ x ∈ interior Γ, I x) ≠ ∞) : ∀ᶠ i in l, 0 < P i Γ := by
  have hbd : ∀ᶠ i in l, ((-((⨅ x ∈ interior Γ, I x).toReal + 1) : ℝ) : EReal) <
      ((ε i : ℝ) : EReal) * ENNReal.log (P i (interior Γ)) :=
    Filter.eventually_lt_of_lt_liminf <| lt_of_lt_of_le
      (by rw [coe_ennreal_eq_coe_toReal hfin, ← EReal.coe_neg]
          exact EReal.coe_lt_coe_iff.2 (by linarith))
      (hLDP.lower_bound (interior Γ) isOpen_interior)
  filter_upwards [hε, hbd] with i hi hlt
  refine lt_of_lt_of_le ?_ (measure_mono (interior_subset (s := Γ)))
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hi))] at hlt
  exact not_lt_bot hlt

/-- **Quantitative conditioned LDP upper bound (ratio form).** -/
theorem limsup_log_div_le_of_hasLDP {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {P : ι → Measure X}
    [∀ i, IsProbabilityMeasure (P i)] {I : X → ℝ≥0∞} (hLDP : HasLDP l ε P I)
    (hε : ∀ᶠ i in l, 0 < ε i) {Γ F : Set X} (hF : IsClosed F)
    (hfin : (⨅ x ∈ interior Γ, I x) ≠ ∞) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P i (F ∩ Γ) / P i Γ)) l ≤
      -((⨅ x ∈ F ∩ closure Γ, I x : ℝ≥0∞) : EReal) +
        ((⨅ x ∈ interior Γ, I x : ℝ≥0∞) : EReal) := by
  let u (i : ι) : EReal := ((ε i : ℝ) : EReal) * ENNReal.log (P i (F ∩ Γ))
  let v (i : ι) : EReal := ((ε i : ℝ) : EReal) * ENNReal.log (P i Γ)
  have heq : (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P i (F ∩ Γ) / P i Γ)) =ᶠ[l]
      fun i ↦ u i - v i := by
    filter_upwards [hε, eventually_measure_pos_of_hasLDP hLDP hε hfin] with i hi hpi
    exact mul_ereal_log_div_eq hi hpi.ne' (measure_ne_top (P i) Γ)
  rw [limsup_congr heq]
  have hv_le0 : liminf v l ≤ 0 := (liminf_le_liminf (Eventually.of_forall fun i ↦
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).coe_nonneg)
      (ENNReal.log_le_zero_iff.2 prob_le_one))).trans_eq (liminf_const 0)
  have hlb_v : -((⨅ x ∈ interior Γ, I x : ℝ≥0∞) : EReal) ≤ liminf v l :=
    (hLDP.lower_bound (interior Γ) isOpen_interior).trans <| liminf_le_liminf <|
      Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono interior_subset)) (EReal.coe_nonneg.2 (ε i).coe_nonneg)
  have hv_bot : liminf v l ≠ ⊥ := ne_bot_of_le_ne_bot
    (by rw [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]; exact hfin) hlb_v
  have hub_u : limsup u l ≤ -((⨅ x ∈ F ∩ closure Γ, I x : ℝ≥0∞) : EReal) :=
    (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono (inter_subset_inter_right F subset_closure)))
      (EReal.coe_nonneg.2 (ε i).coe_nonneg))).trans
      (hLDP.upper_bound (F ∩ closure Γ) (hF.inter isClosed_closure))
  exact (limsup_sub_le_limsup_sub_liminf hv_bot
    (ne_top_of_le_ne_top EReal.zero_ne_top hv_le0)).trans
    ((EReal.sub_le_sub hub_u hlb_v).trans_eq (by rw [sub_eq_add_neg, neg_neg]))

/-- **Quantitative conditioned LDP upper bound (`cond` form).** -/
theorem limsup_log_cond_le_of_hasLDP [BorelSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {P : ι → Measure X} [∀ i, IsProbabilityMeasure (P i)] {I : X → ℝ≥0∞} (hLDP : HasLDP l ε P I)
    (hε : ∀ᶠ i in l, 0 < ε i) {Γ F : Set X} (hF : IsClosed F)
    (hfin : (⨅ x ∈ interior Γ, I x) ≠ ∞) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log ((P i)[F | Γ])) l ≤
      -((⨅ x ∈ F ∩ closure Γ, I x : ℝ≥0∞) : EReal) +
        ((⨅ x ∈ interior Γ, I x : ℝ≥0∞) : EReal) := by
  simp_rw [ProbabilityTheory.cond_apply' hF.measurableSet, Set.inter_comm Γ F,
    ← ENNReal.div_eq_inv_mul]
  exact limsup_log_div_le_of_hasLDP hLDP hε hF hfin

/-- **Difference-rate conditioned LDP upper bound.** -/
theorem limsup_log_div_le_neg_sub_of_hasLDP {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {P : ι → Measure X} [∀ i, IsProbabilityMeasure (P i)] {I : X → ℝ≥0∞} (hLDP : HasLDP l ε P I)
    (hε : ∀ᶠ i in l, 0 < ε i) {Γ F : Set X} (hF : IsClosed F)
    (hreg : (⨅ x ∈ interior Γ, I x) = ⨅ x ∈ closure Γ, I x)
    (hfin : (⨅ x ∈ closure Γ, I x) ≠ ∞) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P i (F ∩ Γ) / P i Γ)) l ≤
      -((((⨅ x ∈ F ∩ closure Γ, I x) - (⨅ x ∈ closure Γ, I x) : ℝ≥0∞)) : EReal) := by
  refine (limsup_log_div_le_of_hasLDP hLDP hε hF (hreg.symm ▸ hfin)).trans_eq ?_
  rw [hreg]; set α : ℝ≥0∞ := ⨅ x ∈ closure Γ, I x; set β : ℝ≥0∞ := ⨅ x ∈ F ∩ closure Γ, I x
  by_cases hβ : β = ∞
  · rw [hβ, ENNReal.top_sub hfin, EReal.coe_ennreal_top, EReal.neg_top, EReal.bot_add]
  · rw [coe_ennreal_eq_coe_toReal hfin, coe_ennreal_eq_coe_toReal hβ,
      coe_ennreal_eq_coe_toReal (ne_top_of_le_ne_top hβ tsub_le_self),
      ENNReal.toReal_sub_of_le (biInf_mono fun _ h ↦ h.2) hβ]
    norm_cast; ring

/-- **Exponential decay away from the minimizing locus (abstract LDP).** -/
theorem exists_pos_limsup_log_div_compl_le_of_hasLDP {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {P : ι → Measure X} [∀ i, IsProbabilityMeasure (P i)] {I : X → ℝ≥0∞} (hLDP : HasLDP l ε P I)
    (hI : IsGoodRateFunction I) (hε : ∀ᶠ i in l, 0 < ε i) {Γ U : Set X} (hU : IsOpen U)
    (hreg : (⨅ x ∈ interior Γ, I x) = ⨅ x ∈ closure Γ, I x)
    (hfin : (⨅ x ∈ closure Γ, I x) ≠ ∞)
    (hsub : {x ∈ closure Γ | I x = ⨅ y ∈ closure Γ, I y} ⊆ U) :
    ∃ c : ℝ, 0 < c ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (P i (Uᶜ ∩ Γ) / P i Γ)) l ≤
        ((-c : ℝ) : EReal) := by
  have hgap := lt_iInf_sdiff_of_isGoodRateFunction hI hU hfin hsub
  rw [Set.sdiff_eq, Set.inter_comm] at hgap
  let m : ℝ≥0∞ := ⨅ x ∈ closure Γ, I x; let β : ℝ≥0∞ := ⨅ x ∈ Uᶜ ∩ closure Γ, I x
  obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c ≤ β - m := by
    by_cases htop : β - m = ∞
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨(β - m).toReal, ENNReal.toReal_pos (tsub_pos_of_lt hgap).ne' htop,
        by rw [ENNReal.ofReal_toReal htop]⟩
  refine ⟨c, hc_pos, (limsup_log_div_le_neg_sub_of_hasLDP hLDP hε hU.isClosed_compl hreg hfin).trans
    ?_⟩
  rw [EReal.coe_neg, EReal.neg_le_neg_iff, ← max_eq_left hc_pos.le, ← EReal.coe_ennreal_ofReal]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hc_le

/-- **Conditioned probability outside `U` tends to `0`.** -/
theorem tendsto_div_compl_zero_of_hasLDP {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {P : ι → Measure X} [∀ i, IsProbabilityMeasure (P i)] {I : X → ℝ≥0∞} (hLDP : HasLDP l ε P I)
    (hI : IsGoodRateFunction I) (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_zero : Tendsto ε l (𝓝 0))
    {Γ U : Set X} (hU : IsOpen U) (hreg : (⨅ x ∈ interior Γ, I x) = ⨅ x ∈ closure Γ, I x)
    (hfin : (⨅ x ∈ closure Γ, I x) ≠ ∞)
    (hsub : {x ∈ closure Γ | I x = ⨅ y ∈ closure Γ, I y} ⊆ U) :
    Tendsto (fun i ↦ P i (Uᶜ ∩ Γ) / P i Γ) l (𝓝 0) := by
  obtain ⟨c, hc_pos, hsup⟩ :=
    exists_pos_limsup_log_div_compl_le_of_hasLDP hLDP hI hε_pos hU hreg hfin hsub
  have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (P i (Uᶜ ∩ Γ) / P i Γ) <
      ((-(c / 2) : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt (hsup.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
  rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  have hδ_r : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  let B : ℝ := max 1 (-log (min δ 1).toReal + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let η : ℝ := (c / 2) / (2 * B); have hη_pos : 0 < η := by positivity
  have hη_bd : -(c / 2) / η < log (min δ 1).toReal := by
    rw [show -(c / 2) / η = -(2 * B) by dsimp only [η]; field_simp [hc_pos.ne']]
    linarith [le_max_right (1 : ℝ) (-log (min δ 1).toReal + 1)]
  filter_upwards [hε_pos, hev, (NNReal.tendsto_coe.2 hε_zero).eventually (Iio_mem_nhds hη_pos)]
    with i hi hlog hεi
  refine le_trans ?_ (min_le_left δ 1)
  have hi_r : 0 < (ε i : ℝ) := NNReal.coe_pos.2 hi
  have h1 : ENNReal.log (P i (Uᶜ ∩ Γ) / P i Γ) < ((-(c / 2) / (ε i : ℝ) : ℝ) : EReal) := by
    cases hL : ENNReal.log (P i (Uᶜ ∩ Γ) / P i Γ) with
    | bot => exact EReal.bot_lt_coe _
    | top =>
      rw [hL, EReal.mul_top_of_pos (EReal.coe_pos.2 hi_r)] at hlog; exact (not_top_lt hlog).elim
    | coe r =>
      rw [hL, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlog
      rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hi_r, mul_comm]; exact hlog
  have hdiv : -(c / 2) / (ε i : ℝ) ≤ -(c / 2) / η := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hi_r hεi.le
  exact (ENNReal.log_lt_log_iff.1 <| by
    rw [ENNReal.log_pos_real' hδ_r]
    exact h1.trans (EReal.coe_lt_coe_iff.2 (hdiv.trans_lt hη_bd))).le

/-- **Conditioned probability inside `U` tends to `1`.** -/
theorem tendsto_div_one_of_hasLDP [BorelSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {P : ι → Measure X} [∀ i, IsProbabilityMeasure (P i)] {I : X → ℝ≥0∞} (hLDP : HasLDP l ε P I)
    (hI : IsGoodRateFunction I) (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_zero : Tendsto ε l (𝓝 0))
    {Γ U : Set X} (hU : IsOpen U) (hreg : (⨅ x ∈ interior Γ, I x) = ⨅ x ∈ closure Γ, I x)
    (hfin : (⨅ x ∈ closure Γ, I x) ≠ ∞)
    (hsub : {x ∈ closure Γ | I x = ⨅ y ∈ closure Γ, I y} ⊆ U) :
    Tendsto (fun i ↦ P i (U ∩ Γ) / P i Γ) l (𝓝 1) := by
  have hzero := tendsto_div_compl_zero_of_hasLDP hLDP hI hε_pos hε_zero hU hreg hfin hsub
  have heq : (fun i ↦ P i (U ∩ Γ) / P i Γ) =ᶠ[l] fun i ↦ 1 - P i (Uᶜ ∩ Γ) / P i Γ := by
    filter_upwards [eventually_measure_pos_of_hasLDP hLDP hε_pos (hreg.symm ▸ hfin)] with i hi
    have hsplit : P i (U ∩ Γ) + P i (Uᶜ ∩ Γ) = P i Γ := by
      have h := measure_inter_add_sdiff (μ := P i) Γ hU.measurableSet
      rwa [Set.inter_comm Γ U, Set.sdiff_eq, Set.inter_comm Γ Uᶜ] at h
    have hadd : P i (U ∩ Γ) / P i Γ + P i (Uᶜ ∩ Γ) / P i Γ = 1 := by
      rw [← ENNReal.add_div, hsplit, ENNReal.div_self hi.ne' (measure_ne_top _ _)]
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans_eq
        (ENNReal.div_self hi.ne' (measure_ne_top _ _)))) hadd
  have hsub1 : Tendsto (fun i ↦ (1 : ℝ≥0∞) - P i (Uᶜ ∩ Γ) / P i Γ) l (𝓝 ((1 : ℝ≥0∞) - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hzero (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hsub1; exact hsub1.congr' heq.symm

end AbstractGibbs

private lemma speed_pos_all : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
  Eventually.of_forall fun _ ↦ inv_pos.2 (by positivity)

private lemma speed_tendsto_zero' : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma isProb_map_empirical {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure E)
    (n : ℕ) : IsProbabilityMeasure ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
      empiricalMeasureOfFintype) :=
  ⟨by rw [Measure.map_apply measurable_empiricalMeasureOfFintype MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

section PolishGibbs

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Quantitative conditioned Sanov upper bound on Polish Borel spaces.** -/
theorem limsup_log_cond_empiricalMeasure_le_polish (μ : ProbabilityMeasure E)
    {Γ F : Set (ProbabilityMeasure E)} (hF : IsClosed F)
    (hfin : (⨅ ν ∈ interior Γ, sanovRate μ ν) ≠ ∞) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
        empiricalMeasureOfFintype)[F | Γ])) atTop ≤
      -((⨅ ν ∈ F ∩ closure Γ, sanovRate μ ν : ℝ≥0∞) : EReal) +
        ((⨅ ν ∈ interior Γ, sanovRate μ ν : ℝ≥0∞) : EReal) := by
  have := isProb_map_empirical μ
  exact limsup_log_cond_le_of_hasLDP (hasLDP_empiricalMeasure_polish μ) speed_pos_all hF hfin

/-- **Gibbs conditioning principle (set of $I$-projections, Polish Borel spaces).** -/
theorem gibbsConditioning_set_polish (μ : ProbabilityMeasure E)
    {Γ U : Set (ProbabilityMeasure E)} (hU : IsOpen U)
    (hreg : (⨅ ν ∈ interior Γ, sanovRate μ ν) = ⨅ ν ∈ closure Γ, sanovRate μ ν)
    (hfin : (⨅ ν ∈ closure Γ, sanovRate μ ν) ≠ ∞)
    (hsub : {ν ∈ closure Γ | sanovRate μ ν = ⨅ η ∈ closure Γ, sanovRate μ η} ⊆ U) :
    (∃ c : ℝ, 0 < c ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          empiricalMeasureOfFintype)[Uᶜ | Γ])) atTop ≤ ((-c : ℝ) : EReal)) ∧
    Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
      empiricalMeasureOfFintype)[Uᶜ | Γ]) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
      empiricalMeasureOfFintype)[U | Γ]) atTop (𝓝 1) := by
  have := isProb_map_empirical μ
  have hLDP := hasLDP_empiricalMeasure_polish μ; have hI := isGoodRateFunction_sanovRate_polish μ
  simp_rw [ProbabilityTheory.cond_apply' hU.isClosed_compl.measurableSet,
    ProbabilityTheory.cond_apply' hU.measurableSet, Set.inter_comm Γ Uᶜ, Set.inter_comm Γ U,
    ← ENNReal.div_eq_inv_mul]
  exact ⟨exists_pos_limsup_log_div_compl_le_of_hasLDP hLDP hI speed_pos_all hU hreg hfin hsub,
    tendsto_div_compl_zero_of_hasLDP hLDP hI speed_pos_all speed_tendsto_zero' hU hreg hfin hsub,
    tendsto_div_one_of_hasLDP hLDP hI speed_pos_all speed_tendsto_zero' hU hreg hfin hsub⟩

/-- **Classical Gibbs conditioning principle (unique $I$-projection, Polish Borel spaces).** -/
theorem gibbsConditioning_unique_polish (μ : ProbabilityMeasure E)
    {Γ U : Set (ProbabilityMeasure E)} {νstar : ProbabilityMeasure E}
    (hU : IsOpen U) (hνU : νstar ∈ U)
    (hmin : sanovRate μ νstar = ⨅ ν ∈ closure Γ, sanovRate μ ν)
    (huniq : ∀ ν ∈ closure Γ, sanovRate μ ν = sanovRate μ νstar → ν = νstar)
    (hreg : (⨅ ν ∈ interior Γ, sanovRate μ ν) = sanovRate μ νstar)
    (hfin : sanovRate μ νstar ≠ ∞) :
    (∃ c : ℝ, 0 < c ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          empiricalMeasureOfFintype)[Uᶜ | Γ])) atTop ≤ ((-c : ℝ) : EReal)) ∧
    Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
      empiricalMeasureOfFintype)[Uᶜ | Γ]) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
      empiricalMeasureOfFintype)[U | Γ]) atTop (𝓝 1) :=
  gibbsConditioning_set_polish μ hU (hreg.trans hmin) (hmin ▸ hfin)
    fun ν ⟨hνcl, hνeq⟩ ↦ (huniq ν hνcl (hνeq.trans hmin.symm)) ▸ hνU

/-- **Gibbs conditioning principle for sets with convex closure.** -/
theorem gibbsConditioning_convex_polish (μ : ProbabilityMeasure E) {Γ : Set (ProbabilityMeasure E)}
    (hconv : Convex ℝ≥0 (ProbabilityMeasure.toMeasure '' closure Γ))
    (hreg : (⨅ ν ∈ interior Γ, sanovRate μ ν) = ⨅ ν ∈ closure Γ, sanovRate μ ν)
    (hfin : (⨅ ν ∈ closure Γ, sanovRate μ ν) ≠ ∞) :
    ∃! νstar, νstar ∈ closure Γ ∧ sanovRate μ νstar = ⨅ ν ∈ closure Γ, sanovRate μ ν ∧
      ∀ U : Set (ProbabilityMeasure E), IsOpen U → νstar ∈ U →
        (∃ c : ℝ, 0 < c ∧
          limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
              empiricalMeasureOfFintype)[Uᶜ | Γ])) atTop ≤ ((-c : ℝ) : EReal)) ∧
        Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          empiricalMeasureOfFintype)[Uᶜ | Γ]) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map
          empiricalMeasureOfFintype)[U | Γ]) atTop (𝓝 1) := by
  obtain ⟨ν₀, h⟩ := iInf_lt_iff.1 hfin.lt_top; obtain ⟨hν₀, hν₀_lt⟩ := iInf_lt_iff.1 h
  obtain ⟨νstar, ⟨hmem, hmin⟩, huniq⟩ :=
    existsUnique_sanovRate_eq_iInf_of_isClosed_convex μ isClosed_closure hconv hν₀ hν₀_lt.ne
  exact ⟨νstar, ⟨hmem, hmin, fun U hU hνU ↦ gibbsConditioning_unique_polish μ hU hνU hmin
    (fun ν hνcl hνeq ↦ huniq ν ⟨hνcl, hνeq.trans hmin⟩) (hreg.trans hmin.symm) (hmin.symm ▸ hfin)⟩,
    fun ν ⟨hνcl, hνmin, _⟩ ↦ huniq ν ⟨hνcl, hνmin⟩⟩

/-- **Gibbs conditioning principle for i.i.d. random variables (set of $I$-projections).** -/
theorem gibbsConditioning_set_polish_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E} {μ : ProbabilityMeasure E}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure E) P)
    {Γ U : Set (ProbabilityMeasure E)} (hU : IsOpen U)
    (hreg : (⨅ ν ∈ interior Γ, sanovRate μ ν) = ⨅ ν ∈ closure Γ, sanovRate μ ν)
    (hfin : (⨅ ν ∈ closure Γ, sanovRate μ ν) ≠ ∞)
    (hsub : {ν ∈ closure Γ | sanovRate μ ν = ⨅ η ∈ closure Γ, sanovRate μ η} ⊆ U) :
    (∃ c : ℝ, 0 < c ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))[Uᶜ | Γ])) atTop ≤
          ((-c : ℝ) : EReal)) ∧
    Tendsto (fun n : ℕ ↦ (P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))[Uᶜ | Γ])
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))[U | Γ])
      atTop (𝓝 1) := by
  have hmap (n : ℕ) : P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure E)).map empiricalMeasureOfFintype := by
    have h_eq : (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n) =
        empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ X i ω := funext fun ω ↦
      ProbabilityMeasure.toMeasure_injective <| by
        rw [empiricalMeasure_toMeasure, Function.comp_apply, empiricalMeasureOfFintype_toMeasure,
          Fintype.card_fin]
        exact (Fin.sum_univ_eq_sum_range
          (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω)) (n + 1)).symm
    have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
    rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
      measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable, hpi.map_eq]
  simp_rw [hmap]; exact gibbsConditioning_set_polish μ hU hreg hfin hsub

/-- **Gibbs conditioning principle for i.i.d. random variables (unique $I$-projection).** -/
theorem gibbsConditioning_unique_polish_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → E} {μ : ProbabilityMeasure E}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure E) P)
    {Γ U : Set (ProbabilityMeasure E)} {νstar : ProbabilityMeasure E}
    (hU : IsOpen U) (hνU : νstar ∈ U)
    (hmin : sanovRate μ νstar = ⨅ ν ∈ closure Γ, sanovRate μ ν)
    (huniq : ∀ ν ∈ closure Γ, sanovRate μ ν = sanovRate μ νstar → ν = νstar)
    (hreg : (⨅ ν ∈ interior Γ, sanovRate μ ν) = sanovRate μ νstar)
    (hfin : sanovRate μ νstar ≠ ∞) :
    (∃ c : ℝ, 0 < c ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))[Uᶜ | Γ])) atTop ≤
          ((-c : ℝ) : EReal)) ∧
    Tendsto (fun n : ℕ ↦ (P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))[Uᶜ | Γ])
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (P.map (fun ω ↦ empiricalMeasure (fun k ↦ X k ω) n))[U | Γ])
      atTop (𝓝 1) :=
  gibbsConditioning_set_polish_of_iIndepFun hind hX hU (hreg.trans hmin) (hmin ▸ hfin)
    fun ν ⟨hνcl, hνeq⟩ ↦ (huniq ν hνcl (hνeq.trans hmin.symm)) ▸ hνU

end PolishGibbs

/-! ### 6. Concrete Witnesses (Non-Vacuity & Sharpness) -/

section Witnesses

private lemma integrable_id_gaussianReal' (m : ℝ) (v : ℝ≥0) : Integrable id (gaussianReal m v) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma gaussianReal_std_tilted (a : ℝ) :
    (gaussianReal 0 1).tilted (a * ·) = gaussianReal a 1 := by
  simp [gaussianReal_tilted_mul]

private lemma mem_integrableExpSet_expMeasure_one {b : ℝ} (hb : 0 < b) :
    1 - b⁻¹ ∈ integrableExpSet id (expMeasure 1) := by
  rw [integrableExpSet_id_expMeasure zero_lt_one]; exact sub_lt_self 1 (inv_pos.2 hb)

private lemma integrable_id_expMeasure' {r : ℝ} (hr : 0 < r) : Integrable id (expMeasure r) := by
  simpa [Function.id_def] using integrable_pow_expMeasure hr 1

/-- **Gaussian KL witness.** Tilting `gaussianReal 0 1` by `a` yields `gaussianReal a 1`, with
relative entropy `a ^ 2 / 2 = cramerRate id (gaussianReal 0 1) a`. -/
theorem klDiv_gaussianReal_std_eq (a : ℝ) :
    klDiv (gaussianReal a 1) (gaussianReal 0 1) = ENNReal.ofReal (a ^ 2 / 2) ∧
      klDiv (gaussianReal a 1) (gaussianReal 0 1) = cramerRate id (gaussianReal 0 1) a := by
  have ht := gaussianReal_std_tilted a
  have h := klDiv_tilted_mul_eq_cramerRate (μ := gaussianReal 0 1)
    (by simp [integrableExpSet_id_gaussianReal]) (ht ▸ integrable_id_gaussianReal' a 1)
  rw [ht, integral_id_gaussianReal] at h
  exact ⟨h.trans (by simp [cramerRate_id_gaussianReal 0 one_ne_zero a]), h⟩

/-- **Gaussian uniqueness witness (fixed mean).** -/
theorem eq_gaussianReal_of_klDiv_le_mean (a : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (hmean : ∫ y, y ∂ν = a)
    (hkl : klDiv ν (gaussianReal 0 1) ≤ ENNReal.ofReal (a ^ 2 / 2)) : ν = gaussianReal a 1 := by
  have ht := gaussianReal_std_tilted a; rw [← ht]
  exact eq_tilted_mul_of_klDiv_le (by simp [integrableExpSet_id_gaussianReal])
    (ht ▸ integrable_id_gaussianReal' a 1) hν (by rw [ht, integral_id_gaussianReal, hmean])
    (by rw [ht, (klDiv_gaussianReal_std_eq a).1]; exact hkl)

/-- **Gaussian uniqueness witness (half-space).** -/
theorem eq_gaussianReal_of_klDiv_le_halfSpace {a : ℝ} (ha : 0 ≤ a) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) (hmean : a ≤ ∫ y, y ∂ν)
    (hkl : klDiv ν (gaussianReal 0 1) ≤ ENNReal.ofReal (a ^ 2 / 2)) : ν = gaussianReal a 1 := by
  have ht := gaussianReal_std_tilted a; rw [← ht]
  exact eq_tilted_mul_of_klDiv_le (by simp [integrableExpSet_id_gaussianReal])
    (ht ▸ integrable_id_gaussianReal' a 1) hν
    (by rw [ht, integral_id_gaussianReal]; exact mul_le_mul_of_nonneg_left hmean ha)
    (by rw [ht, (klDiv_gaussianReal_std_eq a).1]; exact hkl)

/-- **Exponential tilt witness.** For `b > 0`, tilting `expMeasure 1` by `1 - b⁻¹` yields
`expMeasure b⁻¹`. -/
theorem expMeasure_tilted_eq {b : ℝ} (hb : 0 < b) :
    (expMeasure 1).tilted ((1 - b⁻¹) * ·) = expMeasure b⁻¹ := by
  simpa [expMeasure, sub_sub_cancel] using
    gammaMeasure_tilted_mul (a := 1) (r := 1) (t := 1 - b⁻¹) zero_lt_one zero_lt_one
      (sub_lt_self 1 (inv_pos.2 hb))

/-- **Exponential KL witness.** For `b > 0`, `expMeasure b⁻¹` has mean `b` and exact relative
entropy `b - 1 - log b = cramerRate id (expMeasure 1) b` against `expMeasure 1`. -/
theorem klDiv_expMeasure_eq {b : ℝ} (hb : 0 < b) :
    klDiv (expMeasure b⁻¹) (expMeasure 1) = ENNReal.ofReal (b - 1 - log b) ∧
      klDiv (expMeasure b⁻¹) (expMeasure 1) = cramerRate id (expMeasure 1) b := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have ht := expMeasure_tilted_eq hb
  have h := klDiv_tilted_mul_eq_cramerRate (μ := expMeasure 1)
    (mem_integrableExpSet_expMeasure_one hb) (ht ▸ integrable_id_expMeasure' (inv_pos.2 hb))
  rw [ht, integral_id_expMeasure (inv_pos.2 hb), inv_inv] at h
  exact ⟨h.trans (by simpa using cramerRate_id_expMeasure_of_pos zero_lt_one hb), h⟩

/-- **Exponential uniqueness witness (fixed mean).** -/
theorem eq_expMeasure_of_klDiv_le_mean {b : ℝ} (hb : 0 < b) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) (hmean : ∫ y, y ∂ν = b)
    (hkl : klDiv ν (expMeasure 1) ≤ ENNReal.ofReal (b - 1 - log b)) : ν = expMeasure b⁻¹ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have ht := expMeasure_tilted_eq hb; rw [← ht]
  exact eq_tilted_mul_of_klDiv_le (mem_integrableExpSet_expMeasure_one hb)
    (ht ▸ integrable_id_expMeasure' (inv_pos.2 hb)) hν
    (by rw [ht, integral_id_expMeasure (inv_pos.2 hb), inv_inv, hmean])
    (by rw [ht, (klDiv_expMeasure_eq hb).1]; exact hkl)

/-- **Exponential uniqueness witness (half-space).** -/
theorem eq_expMeasure_of_klDiv_le_halfSpace {b : ℝ} (hb : 1 ≤ b) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) (hmean : b ≤ ∫ y, y ∂ν)
    (hkl : klDiv ν (expMeasure 1) ≤ ENNReal.ofReal (b - 1 - log b)) : ν = expMeasure b⁻¹ := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have ht := expMeasure_tilted_eq hb_pos; rw [← ht]
  exact eq_tilted_mul_of_klDiv_le (mem_integrableExpSet_expMeasure_one hb_pos)
    (ht ▸ integrable_id_expMeasure' (inv_pos.2 hb_pos)) hν
    (by rw [ht, integral_id_expMeasure (inv_pos.2 hb_pos), inv_inv]
        exact mul_le_mul_of_nonneg_left hmean (sub_nonneg.2 (inv_le_one_of_one_le₀ hb)))
    (by rw [ht, (klDiv_expMeasure_eq hb_pos).1]; exact hkl)

/-- **Sharpness / separation witness for convexity in $I$-projection uniqueness.** On the closed
non-convex two-point set `Γ := {N(-1, 1), N(1, 1)}`, both elements are distinct minimizers of
`sanovRate (N(0, 1))` with finite common value `ENNReal.ofReal (1 / 2)`. -/
theorem exists_two_minimizers_sanovRate_nonconvex :
    let μ : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    let ν₁ : ProbabilityMeasure ℝ := (gaussianReal (-1) 1).toProbabilityMeasure
    let ν₂ : ProbabilityMeasure ℝ := (gaussianReal 1 1).toProbabilityMeasure
    let Γ : Set (ProbabilityMeasure ℝ) := {ν₁, ν₂}
    IsClosed Γ ∧ ν₁ ∈ Γ ∧ ν₂ ∈ Γ ∧ ν₁ ≠ ν₂ ∧
      sanovRate μ ν₁ = ⨅ ν ∈ Γ, sanovRate μ ν ∧
      sanovRate μ ν₂ = ⨅ ν ∈ Γ, sanovRate μ ν ∧
      (⨅ ν ∈ Γ, sanovRate μ ν) ≠ ∞ := by
  intro μ ν₁ ν₂ Γ
  have h1 : sanovRate μ ν₁ = ENNReal.ofReal (1 / 2) := by
    rw [sanovRate_def]; simpa [μ, ν₁] using (klDiv_gaussianReal_std_eq (-1)).1
  have h2 : sanovRate μ ν₂ = ENNReal.ofReal (1 / 2) := by
    rw [sanovRate_def]; simpa [μ, ν₂] using (klDiv_gaussianReal_std_eq 1).1
  have hinf : (⨅ ν ∈ Γ, sanovRate μ ν) = ENNReal.ofReal (1 / 2) :=
    le_antisymm ((biInf_le _ (Or.inl rfl)).trans_eq h1)
      (le_iInf fun _ ↦ le_iInf fun hν ↦ by rcases hν with rfl | rfl; exacts [h1.ge, h2.ge])
  have hne : ν₁ ≠ ν₂ := fun heq ↦ by
    have hm := congrArg (fun ρ : ProbabilityMeasure ℝ ↦ ∫ y, y ∂(ρ : Measure ℝ)) heq
    simp [ν₁, ν₂, integral_id_gaussianReal] at hm; norm_num at hm
  exact ⟨(Set.toFinite Γ).isClosed, Or.inl rfl, Or.inr rfl, hne,
    h1.trans hinf.symm, h2.trans hinf.symm, hinf.symm ▸ ENNReal.ofReal_ne_top⟩

end Witnesses

end TauCeti.Probability
