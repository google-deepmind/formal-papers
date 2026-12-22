module

public import PaperLib.Dynamics.Flow.SpecialSemiflow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normalized Suspension Measures, Semigroup Ergodicity, and Unconditional Measure Preservation

This module develops normalized suspension measures, Tonelli–Abramov roof integration, semigroup
ergodicity predicates, and unconditional measure preservation for positive-roof special semiflows:

1. **Normalized suspension measures, vertical strips, and Fubini roof integration**:
   - `MeasureTheory.suspensionMeasure`: normalized suspension measure
     $\mu^f = (\int f\,\mathrm{d}\mu)^{-1} (\mu \times \mathrm{Leb})|_{\Lambda_f}$ with Tonelli mass
     `MeasureTheory.prod_volume_specialPhaseSpace`, probability normalization
     `MeasureTheory.isProbabilityMeasure_suspensionMeasure`, vertical-strip formulas
     `MeasureTheory.suspensionMeasure_real_prod_Ico` and
     `MeasureTheory.suspensionMeasure_real_prod_Icc`, and Fubini roof-integral reduction
     `MeasureTheory.integral_suspensionMeasure`.

2. **Semigroup ergodicity predicates and unconditional measure preservation**:
   - `Dynamics.IsAlmostInvariantSemigroupSet` and `Dynamics.IsErgodicSemigroupAction`: almost
     invariance and ergodicity for additive semigroup actions.
   - `Dynamics.image_val_preimage_specialSemiflowRestrict`: ambient-image pullback identity for
     `Dynamics.specialSemiflowRestrict` on `Dynamics.SpecialPhaseSubtype`.
   - Unconditional measure preservation (`Dynamics.measurePreserving_specialSemiflow_restrict`,
     `Dynamics.measurePreserving_specialSemiflow_suspensionMeasure`,
     `Dynamics.measurePreserving_specialSemiflowRestrict`) requiring zero $\sigma$-finiteness
     assumption on $\mu$ via Tonelli's theorem on $\mathbb{R}$.

## Main declarations

- `MeasureTheory.measurableSet_specialPhaseSpace`, `MeasureTheory.suspensionMeasure`,
  `MeasureTheory.prod_volume_specialPhaseSpace`,
  `MeasureTheory.isProbabilityMeasure_suspensionMeasure`,
  `MeasureTheory.suspensionMeasure_real_prod_Ico`,
  `MeasureTheory.suspensionMeasure_real_prod_Icc`, `MeasureTheory.integral_suspensionMeasure`
- `Dynamics.IsAlmostInvariantSemigroupSet`, `Dynamics.IsErgodicSemigroupAction`,
  `Dynamics.image_val_preimage_specialSemiflowRestrict`
- `Dynamics.measurePreserving_specialSemiflow_restrict`,
  `Dynamics.measurePreserving_specialSemiflow_suspensionMeasure`,
  `Dynamics.measurePreserving_specialSemiflowRestrict`

## References

* Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero
  integrals*, arXiv:2411.13486 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Normalized Suspension Measure, Vertical Strips, and Fubini Roof Integration -/

namespace MeasureTheory

open Set

section SuspensionMeasure

variable {X : Type*} [MeasurableSpace X]

/-- When `f : X → ℝ` is measurable, `Dynamics.specialPhaseSpace f` is measurable in `X × ℝ`. -/
@[measurability]
theorem measurableSet_specialPhaseSpace {f : X → ℝ} (hf : Measurable f) :
    MeasurableSet (Dynamics.specialPhaseSpace f) := by
  have h_eq : Dynamics.specialPhaseSpace f = {p : X × ℝ | 0 ≤ p.2} ∩ {p : X × ℝ | p.2 < f p.1} := by
    ext p
    simp [Dynamics.mem_specialPhaseSpace_iff]
  rw [h_eq]
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hf.comp measurable_fst))

/-- The normalized suspension measure `μ^f` on `X × ℝ` associated to a base measure `μ` and roof
function `f : X → ℝ`, defined as `(∫ x, f x ∂μ)⁻¹ • (μ.prod volume).restrict (specialPhaseSpace f)`
when `f` is `μ`-integrable with `0 < ∫ x, f x ∂μ`, and `0` otherwise. -/
noncomputable def suspensionMeasure (μ : Measure X) (f : X → ℝ) : Measure (X × ℝ) :=
  @ite _ (Integrable f μ ∧ 0 < ∫ x, f x ∂μ) (Classical.propDecidable _)
    (ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ • (μ.prod volume).restrict (Dynamics.specialPhaseSpace f))
    0

/-- Definitional characterization of `MeasureTheory.suspensionMeasure`. -/
theorem suspensionMeasure_def (μ : Measure X) (f : X → ℝ) :
    suspensionMeasure μ f =
      @ite _ (Integrable f μ ∧ 0 < ∫ x, f x ∂μ) (Classical.propDecidable _)
        (ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ • (μ.prod volume).restrict (Dynamics.specialPhaseSpace f))
        0 :=
  rfl

/-- When `f` is `μ`-integrable and `0 < ∫ x, f x ∂μ`, `suspensionMeasure μ f` equals
`ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ • (μ.prod volume).restrict (Dynamics.specialPhaseSpace f)`. -/
theorem suspensionMeasure_of_integrable_pos (μ : Measure X) {f : X → ℝ}
    (hf_int : Integrable f μ) (h_pos : 0 < ∫ x, f x ∂μ) :
    suspensionMeasure μ f =
      ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ •
        (μ.prod volume).restrict (Dynamics.specialPhaseSpace f) := by
  classical
  rw [suspensionMeasure_def]
  exact ite_eq_left ⟨hf_int, h_pos⟩

/-- When `f` is not `μ`-integrable, `suspensionMeasure μ f = 0`. -/
theorem suspensionMeasure_of_not_integrable (μ : Measure X) {f : X → ℝ}
    (hf : ¬ Integrable f μ) :
    suspensionMeasure μ f = 0 := by
  classical
  rw [suspensionMeasure_def]
  exact ite_eq_right fun h ↦ hf h.1

/-- When `∫ x, f x ∂μ ≤ 0`, `suspensionMeasure μ f = 0`. -/
theorem suspensionMeasure_of_integral_nonpos (μ : Measure X) {f : X → ℝ}
    (h_le : ∫ x, f x ∂μ ≤ 0) :
    suspensionMeasure μ f = 0 := by
  classical
  rw [suspensionMeasure_def]
  exact ite_eq_right fun h ↦ not_lt_of_ge h_le h.2

/-- Evaluating `MeasureTheory.suspensionMeasure` on any subset `s ⊆ X × ℝ` when `f` is
measurable. -/
theorem suspensionMeasure_apply (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (s : Set (X × ℝ)) :
    suspensionMeasure μ f s =
      ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ * (μ.prod volume) (s ∩ Dynamics.specialPhaseSpace f) := by
  by_cases hf_int : Integrable f μ
  · by_cases h_pos : 0 < ∫ x, f x ∂μ
    · rw [suspensionMeasure_of_integrable_pos μ hf_int h_pos]
      simp [Measure.restrict_apply' (measurableSet_specialPhaseSpace hf)]
    · have h_le : ∫ x, f x ∂μ ≤ 0 := not_lt.mp h_pos
      rw [suspensionMeasure_of_integral_nonpos μ h_le,
        ENNReal.ofReal_eq_zero.mpr (inv_nonpos.mpr h_le), zero_mul, FunLike.coe_zero,
        Pi.zero_apply]
  · rw [suspensionMeasure_of_not_integrable μ hf_int, integral_undef hf_int, inv_zero,
      ENNReal.ofReal_zero, zero_mul, FunLike.coe_zero, Pi.zero_apply]

/-- Tonelli identity for the product volume of `Dynamics.specialPhaseSpace`: for any measure `μ`
(with no `SigmaFinite` hypothesis on `μ`) and measurable `f : X → ℝ`,
`(μ.prod volume) (Dynamics.specialPhaseSpace f) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ`. -/
theorem prod_volume_specialPhaseSpace (μ : Measure X) {f : X → ℝ} (hf : Measurable f) :
    (μ.prod volume) (Dynamics.specialPhaseSpace f) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [Measure.prod_apply (measurableSet_specialPhaseSpace hf)]
  refine lintegral_congr fun x ↦ by simp

private lemma prod_volume_specialPhaseSpace_lt_top (μ : Measure X) {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) :
    (μ.prod volume) (Dynamics.specialPhaseSpace f) < ⊤ := by
  rw [prod_volume_specialPhaseSpace μ hf]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hf_int.2
  exact (ENNReal.ofReal_le_ofReal (le_abs_self (f x))).trans_eq (ofReal_norm (f x))

/-- Evaluating `(suspensionMeasure μ f).real s` when `f` is measurable and `μ`-integrable with
`0 < ∫ x, f x ∂μ`. -/
theorem suspensionMeasure_real_apply (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable f μ) (h_pos : 0 < ∫ x, f x ∂μ) (s : Set (X × ℝ)) :
    (suspensionMeasure μ f).real s =
      (μ.prod volume).real (s ∩ Dynamics.specialPhaseSpace f) / ∫ x, f x ∂μ := by
  have hfin : (μ.prod volume) (s ∩ Dynamics.specialPhaseSpace f) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (prod_volume_specialPhaseSpace_lt_top μ hf hf_int)).ne
  have hdiv : 0 ≤ (μ.prod volume).real (s ∩ Dynamics.specialPhaseSpace f) / ∫ x, f x ∂μ :=
    div_nonneg measureReal_nonneg h_pos.le
  rw [Measure.real, suspensionMeasure_apply μ hf s, ← ENNReal.ofReal_toReal hfin, ← Measure.real,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h_pos.le), inv_mul_eq_div, ENNReal.toReal_ofReal hdiv]

/-- When `f : X → ℝ` is measurable, nonnegative, and `μ`-integrable with `0 < ∫ x, f x ∂μ`,
`suspensionMeasure μ f` is a probability measure on `X × ℝ`. -/
theorem isProbabilityMeasure_suspensionMeasure (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable f μ) (h_pos : 0 < ∫ x, f x ∂μ) (hf_nonneg : ∀ x, 0 ≤ f x) :
    IsProbabilityMeasure (suspensionMeasure μ f) := by
  constructor
  rw [suspensionMeasure_apply μ hf univ, univ_inter, prod_volume_specialPhaseSpace μ hf,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h_pos.le), inv_mul_cancel₀ h_pos.ne', ENNReal.ofReal_one]

private lemma prod_Ico_subset_specialPhaseSpace {Y : Type*} {f : Y → ℝ} {B : Set Y} {c : ℝ}
    (hB : ∀ x ∈ B, c ≤ f x) :
    B ×ˢ Ico 0 c ⊆ Dynamics.specialPhaseSpace f :=
  fun _ ⟨hx, hs₀, hsc⟩ ↦ ⟨hs₀, hsc.trans_le (hB _ hx)⟩

/-- Normalized suspension measure of a half-open vertical strip `B ×ˢ Ico 0 c` when `μ B ≠ ⊤`,
`0 ≤ c`, and `c ≤ f x` on `B`. -/
theorem suspensionMeasure_real_prod_Ico (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable f μ) (h_pos : 0 < ∫ x, f x ∂μ) {B : Set X} (hB_fin : μ B ≠ ⊤)
    {c : ℝ} (hc : 0 ≤ c) (hB : ∀ x ∈ B, c ≤ f x) :
    (suspensionMeasure μ f).real (B ×ˢ Ico 0 c) = (μ.real B * c) / ∫ x, f x ∂μ := by
  rw [suspensionMeasure_real_apply μ hf hf_int h_pos,
    inter_eq_self_of_subset_left (prod_Ico_subset_specialPhaseSpace hB),
    Measure.real, Measure.prod_prod, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_toReal hB_fin, ← Measure.real, ← ENNReal.ofReal_mul measureReal_nonneg,
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg hc)]

/-- Normalized suspension measure of a closed vertical strip `B ×ˢ Icc 0 c` when `μ B ≠ ⊤`,
`0 ≤ c`, and `c ≤ f x` on `B`. -/
theorem suspensionMeasure_real_prod_Icc (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable f μ) (h_pos : 0 < ∫ x, f x ∂μ) {B : Set X} (hB_fin : μ B ≠ ⊤)
    {c : ℝ} (hc : 0 ≤ c) (hB : ∀ x ∈ B, c ≤ f x) :
    (suspensionMeasure μ f).real (B ×ˢ Icc 0 c) = (μ.real B * c) / ∫ x, f x ∂μ := by
  have h_prod : (μ.prod volume) ((B ×ˢ Icc 0 c) ∩ Dynamics.specialPhaseSpace f) =
      μ B * ENNReal.ofReal c := by
    apply le_antisymm
    · refine (measure_mono inter_subset_left).trans ?_
      rw [Measure.prod_prod, Real.volume_Icc, sub_zero]
    · refine (measure_mono (subset_inter (prod_mono Subset.rfl Ico_subset_Icc_self)
        (prod_Ico_subset_specialPhaseSpace hB))).trans' ?_
      rw [Measure.prod_prod, Real.volume_Ico, sub_zero]
  rw [suspensionMeasure_real_apply μ hf hf_int h_pos, Measure.real, h_prod,
    ← ENNReal.ofReal_toReal hB_fin, ← Measure.real, ← ENNReal.ofReal_mul measureReal_nonneg,
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg hc)]

/-- **Tonelli–Abramov Fubini roof integral**: over a `SigmaFinite` base measure `μ`, for any
measurable nonnegative integrable roof `f : X → ℝ` with `0 < ∫ x, f x ∂μ` and any real-valued
observable `ψ : X × ℝ → ℝ` integrable on `Dynamics.specialPhaseSpace f` under `μ.prod volume`,
`∫ p, ψ p ∂suspensionMeasure μ f = (∫ x, (∫ s in 0..f x, ψ (x, s)) ∂μ) / ∫ x, f x ∂μ`. -/
theorem integral_suspensionMeasure (μ : Measure X) [SigmaFinite μ] {f : X → ℝ}
    (hf : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (h_pos : 0 < ∫ x, f x ∂μ) {ψ : X × ℝ → ℝ}
    (hψ : IntegrableOn ψ (Dynamics.specialPhaseSpace f) (μ.prod volume)) :
    ∫ p, ψ p ∂suspensionMeasure μ f =
      (∫ x, (∫ s in (0 : ℝ)..f x, ψ (x, s)) ∂μ) / ∫ x, f x ∂μ := by
  have hS : MeasurableSet (Dynamics.specialPhaseSpace f) := measurableSet_specialPhaseSpace hf
  have hint : Integrable ((Dynamics.specialPhaseSpace f).indicator ψ) (μ.prod volume) :=
    (integrable_indicator_iff hS).mpr hψ
  rw [suspensionMeasure_of_integrable_pos μ hf_int h_pos, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr h_pos.le), smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [← integral_indicator hS, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h_ind : (fun s ↦ (Dynamics.specialPhaseSpace f).indicator ψ (x, s)) =
      (Ico 0 (f x)).indicator (fun s ↦ ψ (x, s)) := by
    ext s
    by_cases hs : s ∈ Ico 0 (f x)
    · have hp : (x, s) ∈ Dynamics.specialPhaseSpace f :=
        (Dynamics.mem_specialPhaseSpace_iff f (x, s)).mpr hs
      simp [hp, hs]
    · have hp : (x, s) ∉ Dynamics.specialPhaseSpace f :=
        mt (Dynamics.mem_specialPhaseSpace_iff f (x, s)).mp hs
      simp [hp, hs]
  rw [h_ind, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hf_nonneg x)]

end SuspensionMeasure

end MeasureTheory

/-! ### Semigroup Ergodicity and Unconditional Measure Preservation -/

namespace Dynamics

open MeasureTheory Set Filter
open scoped symmDiff ENNReal

section SemigroupErgodicity

/-- A subset `A ⊆ Ω` is almost invariant under a family of maps `Θ : S → Ω → Ω` with respect to a
measure `ν` if `ν (Θ s ⁻¹' A ∆ A) = 0` for all `s : S`. -/
def IsAlmostInvariantSemigroupSet (S : Type*) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Θ : S → Ω → Ω) (A : Set Ω) : Prop :=
  ∀ s : S, ν ((Θ s ⁻¹' A) ∆ A) = 0

/-- Definitional characterization of `Dynamics.IsAlmostInvariantSemigroupSet`. -/
theorem isAlmostInvariantSemigroupSet_def (S : Type*) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Θ : S → Ω → Ω) (A : Set Ω) :
    IsAlmostInvariantSemigroupSet S ν Θ A = (∀ s : S, ν ((Θ s ⁻¹' A) ∆ A) = 0) :=
  rfl

/-- Characterization of `Dynamics.IsAlmostInvariantSemigroupSet`. -/
@[simp, grind =]
theorem isAlmostInvariantSemigroupSet_iff {S Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Θ : S → Ω → Ω} {A : Set Ω} :
    IsAlmostInvariantSemigroupSet S ν Θ A ↔ ∀ s : S, ν ((Θ s ⁻¹' A) ∆ A) = 0 :=
  Iff.rfl

/-- An action `Θ : S → Ω → Ω` is an ergodic semigroup action with respect to `ν` if every
measurable almost-invariant set `A` satisfies `ν A = 0 ∨ ν Aᶜ = 0`. -/
def IsErgodicSemigroupAction (S : Type*) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Θ : S → Ω → Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → IsAlmostInvariantSemigroupSet S ν Θ A → ν A = 0 ∨ ν Aᶜ = 0

/-- Definitional characterization of `Dynamics.IsErgodicSemigroupAction`. -/
theorem isErgodicSemigroupAction_def (S : Type*) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Θ : S → Ω → Ω) :
    IsErgodicSemigroupAction S ν Θ =
      (∀ A : Set Ω, MeasurableSet A → IsAlmostInvariantSemigroupSet S ν Θ A →
        ν A = 0 ∨ ν Aᶜ = 0) :=
  rfl

/-- Characterization of `Dynamics.IsErgodicSemigroupAction`. -/
@[simp, grind =]
theorem isErgodicSemigroupAction_iff {S Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Θ : S → Ω → Ω} :
    IsErgodicSemigroupAction S ν Θ ↔
      ∀ A : Set Ω, MeasurableSet A → IsAlmostInvariantSemigroupSet S ν Θ A →
        ν A = 0 ∨ ν Aᶜ = 0 :=
  Iff.rfl

end SemigroupErgodicity

section UnconditionalMeasurePreserving

/-- Ambient-image characterization of preimages under `Dynamics.specialSemiflowRestrict`:
for any subset `s ⊆ SpecialPhaseSubtype f`, the `Subtype.val`-image of its preimage equals
`specialPhaseSpace f ∩ specialSemiflow T f t ⁻¹' (Subtype.val '' s)`. -/
lemma image_val_preimage_specialSemiflowRestrict {X : Type*} (T : X → X) {f : X → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t)
    (s : Set (SpecialPhaseSubtype f)) :
    Subtype.val '' (specialSemiflowRestrict T hε hf_lo ht ⁻¹' s) =
      specialPhaseSpace f ∩ specialSemiflow T f t ⁻¹' (Subtype.val '' s) := by
  ext p
  refine ⟨fun ⟨q, hq, h_eq⟩ ↦ h_eq ▸ ⟨q.property, _, hq, rfl⟩,
    fun ⟨hp, q, hq, h_eq⟩ ↦ ⟨⟨p, hp⟩, ?_, rfl⟩⟩
  have h_q : specialSemiflowRestrict T hε hf_lo ht ⟨p, hp⟩ = q := Subtype.ext h_eq.symm
  rwa [mem_preimage, h_q]

private lemma preimage_mk_specialSemiflow_eq_union {X : Type*} {T : X → X} {f : X → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht₀ : 0 ≤ t) (htε : t ≤ ε)
    (E : Set (X × ℝ)) (x : X) :
    Prod.mk x ⁻¹' (specialPhaseSpace f ∩ specialSemiflow T f t ⁻¹' E) =
      ((fun s : ℝ ↦ s + t) ⁻¹' (Prod.mk x ⁻¹' E) ∩ Ico 0 (f x - t)) ∪
        ((fun s : ℝ ↦ s + t - f x) ⁻¹' (Prod.mk (T x) ⁻¹' E) ∩ Ico (f x - t) (f x)) := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf_lo y)
  ext s
  simp only [mem_preimage, mem_inter_iff, mem_specialPhaseSpace_iff, mem_union, mem_Ico]
  by_cases hs_lt : s < f x - t
  · have h_not_ge : ¬ f x - t ≤ s := not_le.mpr hs_lt
    simp only [h_not_ge, false_and, and_false, or_false]
    have h_lt : s + t < birkhoffSum T f 1 x := by
      rw [birkhoffSum_one_apply]
      linarith
    have h_phi : 0 ≤ s → specialSemiflow T f t (x, s) = (x, s + t) := fun hs₀ ↦ by
      have h_le : birkhoffSum T f 0 x ≤ s + t := by
        rw [birkhoffSum_zero_apply]
        linarith
      rw [specialSemiflow_eq_of_birkhoffSum_bounds T hf₀ h_le h_lt, birkhoffSum_zero_apply,
        sub_zero, Function.iterate_zero, id_eq]
    refine ⟨fun ⟨⟨hs₀, _⟩, hE⟩ ↦ ⟨by rwa [← h_phi hs₀], hs₀, hs_lt⟩,
      fun ⟨hE, hs₀, _⟩ ↦ ⟨⟨hs₀, by linarith⟩, by rwa [h_phi hs₀]⟩⟩
  · have hs_ge : f x - t ≤ s := le_of_not_gt hs_lt
    simp only [hs_lt, and_false, false_or, hs_ge, true_and]
    have hs₀_of_ge : 0 ≤ s := by linarith [hf_lo x]
    have h_le : birkhoffSum T f 1 x ≤ s + t := by
      rw [birkhoffSum_one_apply]
      linarith
    have h_phi : s < f x → specialSemiflow T f t (x, s) = (T x, s + t - f x) := fun hs_fx ↦ by
      have h_lt : s + t < birkhoffSum T f 2 x := by
        rw [birkhoffSum_succ_apply, birkhoffSum_one_apply, Function.iterate_one]
        linarith [hf_lo (T x)]
      rw [specialSemiflow_eq_of_birkhoffSum_bounds T hf₀ h_le h_lt, birkhoffSum_one_apply,
        Function.iterate_one]
    refine ⟨fun ⟨⟨_, hs_fx⟩, hE⟩ ↦ ⟨by rwa [← h_phi hs_fx], hs_fx⟩,
      fun ⟨hE, hs_fx⟩ ↦ ⟨⟨hs₀_of_ge, hs_fx⟩, by rwa [h_phi hs_fx]⟩⟩

variable {X : Type*} [MeasurableSpace X]

private lemma measurePreserving_specialSemiflow_restrict_of_le {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht₀ : 0 ≤ t) (htε : t ≤ ε) :
    MeasurePreserving (specialSemiflow T f t)
      ((μ.prod volume).restrict (specialPhaseSpace f))
      ((μ.prod volume).restrict (specialPhaseSpace f)) := by
  have h_meas_sf : MeasurableSet (specialPhaseSpace f) := measurableSet_specialPhaseSpace hf
  have h_meas_phi : Measurable (specialSemiflow T f t) :=
    measurable_specialSemiflow hT.measurable hf hε hf_lo t
  refine ⟨h_meas_phi, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply h_meas_phi hE, Measure.restrict_apply (h_meas_phi hE),
    Measure.restrict_apply hE, inter_comm _ (specialPhaseSpace f),
    inter_comm E (specialPhaseSpace f)]
  set E' := specialPhaseSpace f ∩ E
  have hE' : MeasurableSet E' := h_meas_sf.inter hE
  have h_pre_eq : specialPhaseSpace f ∩ specialSemiflow T f t ⁻¹' E =
      specialPhaseSpace f ∩ specialSemiflow T f t ⁻¹' E' := by
    ext p
    simp only [mem_inter_iff, mem_preimage, E']
    exact ⟨fun ⟨hp, hpE⟩ ↦ ⟨hp, specialSemiflow_mem_specialPhaseSpace T hε hf_lo ht₀ hp, hpE⟩,
      fun ⟨hp, _, hpE⟩ ↦ ⟨hp, hpE⟩⟩
  rw [h_pre_eq, Measure.prod_apply (h_meas_sf.inter (h_meas_phi hE')), Measure.prod_apply hE']
  let g₁ : X → ℝ≥0∞ := fun x ↦
    volume ((fun s : ℝ ↦ s + t) ⁻¹' (Prod.mk x ⁻¹' E') ∩ Ico 0 (f x - t))
  let g₂ : X → ℝ≥0∞ := fun x ↦ volume (Prod.mk x ⁻¹' E' ∩ Ico 0 t)
  have h_fiber : ∀ x : X,
      volume (Prod.mk x ⁻¹' (specialPhaseSpace f ∩ specialSemiflow T f t ⁻¹' E')) =
        g₁ x + g₂ (T x) := by
    intro x
    rw [preimage_mk_specialSemiflow_eq_union hε hf_lo ht₀ htε E' x]
    have h_disj : Disjoint
        ((fun s : ℝ ↦ s + t) ⁻¹' (Prod.mk x ⁻¹' E') ∩ Ico 0 (f x - t))
        ((fun s : ℝ ↦ s + t - f x) ⁻¹' (Prod.mk (T x) ⁻¹' E') ∩ Ico (f x - t) (f x)) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.mpr fun s hs₁ hs₂ ↦ not_le.mpr hs₁.2 hs₂.1)
    have h_m2 : MeasurableSet
        ((fun s : ℝ ↦ s + t - f x) ⁻¹' (Prod.mk (T x) ⁻¹' E') ∩ Ico (f x - t) (f x)) :=
      (((measurable_id.add_const t).sub_const (f x))
        (measurable_prodMk_left hE')).inter measurableSet_Ico
    rw [measure_union h_disj h_m2]
    congr 1
    have h_shift : (fun s : ℝ ↦ s + (t - f x)) ⁻¹' (Prod.mk (T x) ⁻¹' E' ∩ Ico 0 t) =
        (fun s : ℝ ↦ s + t - f x) ⁻¹' (Prod.mk (T x) ⁻¹' E') ∩ Ico (f x - t) (f x) := by
      ext s
      simp only [mem_preimage, mem_inter_iff, mem_Ico]
      exact and_congr (by ring_nf) ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← h_shift, measure_preimage_add_right]
  have hg₁_meas : Measurable g₁ := by
    have h_set : MeasurableSet
        {p : X × ℝ | (p.1, p.2 + t) ∈ E' ∧ p.2 ∈ Ico (0 : ℝ) (f p.1 - t)} :=
      ((measurable_fst.prodMk (measurable_snd.add measurable_const)) hE').inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd ((hf.comp measurable_fst).sub measurable_const)))
    exact measurable_measure_prodMk_left h_set
  have hg₂_meas : Measurable g₂ := by
    have h_set : MeasurableSet (E' ∩ univ ×ˢ Ico (0 : ℝ) t) :=
      hE'.inter (MeasurableSet.univ.prod measurableSet_Ico)
    simpa [g₂, preimage_inter] using measurable_measure_prodMk_left h_set
  simp_rw [h_fiber]
  rw [lintegral_add_left hg₁_meas, hT.lintegral_comp hg₂_meas, ← lintegral_add_left hg₁_meas]
  refine lintegral_congr fun x ↦ ?_
  have h_g1_eq : g₁ x = volume (Prod.mk x ⁻¹' E' ∩ Ico t (f x)) := by
    have h_shift : (fun s : ℝ ↦ s + t) ⁻¹' (Prod.mk x ⁻¹' E' ∩ Ico t (f x)) =
        (fun s : ℝ ↦ s + t) ⁻¹' (Prod.mk x ⁻¹' E') ∩ Ico 0 (f x - t) := by
      ext s
      simp only [mem_preimage, mem_inter_iff, mem_Ico]
      exact and_congr Iff.rfl ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    dsimp only [g₁]
    rw [← h_shift, measure_preimage_add_right]
  rw [h_g1_eq, add_comm]
  have h_disj : Disjoint (Prod.mk x ⁻¹' E' ∩ Ico 0 t) (Prod.mk x ⁻¹' E' ∩ Ico t (f x)) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun s hs₁ hs₂ ↦ not_le.mpr hs₁.2 hs₂.1)
  have h_union : (Prod.mk x ⁻¹' E' ∩ Ico 0 t) ∪ (Prod.mk x ⁻¹' E' ∩ Ico t (f x)) =
      Prod.mk x ⁻¹' E' := by
    ext s
    simp only [mem_union, mem_inter_iff, mem_Ico, mem_preimage, E']
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun ⟨⟨hs₀, hs_fx⟩, hsE⟩ ↦ ?_⟩
    by_cases hst : s < t
    · exact Or.inl ⟨⟨⟨hs₀, hs_fx⟩, hsE⟩, hs₀, hst⟩
    · exact Or.inr ⟨⟨⟨hs₀, hs_fx⟩, hsE⟩, le_of_not_gt hst, hs_fx⟩
  rw [← measure_union h_disj ((measurable_prodMk_left hE').inter measurableSet_Ico), h_union]

/-- **Unconditional measure preservation** of `Dynamics.specialSemiflow` on
`(μ.prod volume).restrict (specialPhaseSpace f)` for every `0 ≤ t`, requiring zero `SigmaFinite`
hypothesis on `μ` (using `SigmaFinite (volume : Measure ℝ)` and Tonelli's theorem). -/
theorem measurePreserving_specialSemiflow_restrict {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (specialSemiflow T f t)
      ((μ.prod volume).restrict (specialPhaseSpace f))
      ((μ.prod volume).restrict (specialPhaseSpace f)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (t / ε)
  have hk_pos : 0 < k := by
    rcases k.eq_zero_or_pos with rfl | hpos
    · exfalso
      linarith [div_nonneg ht hε.le, hk]
    · exact hpos
  let δ : ℝ := t / k
  have hδ₀ : 0 ≤ δ := div_nonneg ht (Nat.cast_nonneg k)
  have hδ_le : δ ≤ ε := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    rw [div_le_iff₀ hk', mul_comm]
    exact ((div_lt_iff₀ hε).mp hk).le
  have h_iter : MeasurePreserving (specialSemiflow T f δ)^[k]
      ((μ.prod volume).restrict (specialPhaseSpace f))
      ((μ.prod volume).restrict (specialPhaseSpace f)) :=
    (measurePreserving_specialSemiflow_restrict_of_le hT hf hε hf_lo hδ₀ hδ_le).iterate k
  have h_meas_phi : Measurable (specialSemiflow T f t) :=
    measurable_specialSemiflow hT.measurable hf hε hf_lo t
  have h_ae_eq : (specialSemiflow T f δ)^[k] =ᵐ[(μ.prod volume).restrict (specialPhaseSpace f)]
      specialSemiflow T f t := by
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_specialPhaseSpace hf)]
    refine Eventually.of_forall fun p hp ↦ ?_
    rw [specialSemiflow_iterate_mul T hε hf_lo hp hδ₀ k]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [mul_div_cancel₀ t hk_ne]
  exact h_iter.congr h_meas_phi h_ae_eq

/-- Unconditional measure preservation of `Dynamics.specialSemiflow` with respect to
`MeasureTheory.suspensionMeasure μ f` for every `0 ≤ t` (including degenerate zero-measure
cases). -/
theorem measurePreserving_specialSemiflow_suspensionMeasure {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (specialSemiflow T f t) (suspensionMeasure μ f) (suspensionMeasure μ f) := by
  have h_m : Measurable (specialSemiflow T f t) :=
    measurable_specialSemiflow hT.measurable hf hε hf_lo t
  by_cases hf_int : Integrable f μ
  · by_cases h_pos : 0 < ∫ x, f x ∂μ
    · rw [suspensionMeasure_of_integrable_pos μ hf_int h_pos]
      exact (measurePreserving_specialSemiflow_restrict hT hf hε hf_lo ht).smul_measure _
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos)]
      exact ⟨h_m, Measure.map_zero _⟩
  · rw [suspensionMeasure_of_not_integrable μ hf_int]
    exact ⟨h_m, Measure.map_zero _⟩

/-- Unconditional measure preservation of `Dynamics.specialSemiflowRestrict` on
`Dynamics.SpecialPhaseSubtype` equipped with the subtype pullback measure
`(μ.prod volume).comap Subtype.val`. -/
theorem measurePreserving_specialSemiflowRestrict {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (specialSemiflowRestrict T hε hf_lo ht)
      ((μ.prod volume).comap Subtype.val)
      ((μ.prod volume).comap Subtype.val) := by
  have h_sf : MeasurableSet (specialPhaseSpace f) := measurableSet_specialPhaseSpace hf
  have h_emb : MeasurableEmbedding (Subtype.val : SpecialPhaseSubtype f → X × ℝ) :=
    MeasurableEmbedding.subtypeVal h_sf
  have h_m : Measurable (specialSemiflowRestrict T hε hf_lo ht) :=
    measurable_specialSemiflowRestrict hT.measurable hf hε hf_lo ht
  have h_mp_rest := measurePreserving_specialSemiflow_restrict hT hf hε hf_lo ht
  refine ⟨h_m, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply h_m hs, h_emb.comap_apply, h_emb.comap_apply]
  have h_pre_eq := image_val_preimage_specialSemiflowRestrict T hε hf_lo ht s
  have hs_img : MeasurableSet (Subtype.val '' s) := h_emb.measurableSet_image.mpr hs
  have h_sub : Subtype.val '' s ⊆ specialPhaseSpace f := Subtype.coe_image_subset _ s
  have h_map : (Measure.map (specialSemiflow T f t)
      ((μ.prod volume).restrict (specialPhaseSpace f))) (Subtype.val '' s) =
      ((μ.prod volume).restrict (specialPhaseSpace f)) (Subtype.val '' s) := by
    rw [h_mp_rest.map_eq]
  rw [Measure.map_apply (measurable_specialSemiflow hT.measurable hf hε hf_lo t) hs_img,
    Measure.restrict_apply (measurable_specialSemiflow hT.measurable hf hε hf_lo t hs_img),
    Measure.restrict_apply hs_img, inter_comm _ (specialPhaseSpace f),
    inter_eq_self_of_subset_left h_sub] at h_map
  rwa [h_pre_eq]

end UnconditionalMeasurePreserving

end Dynamics
