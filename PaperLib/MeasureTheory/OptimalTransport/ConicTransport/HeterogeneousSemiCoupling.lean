module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Heterogeneous Semi-Couplings, Weighted Hellinger Affinity, and Weak Compactness

Develops the general measure-theoretic infrastructure for unbalanced transport between distinct
spaces `X` and `Y`:

1. **Heterogeneous semi-couplings (`MeasureTheory.IsHeteroSemiCoupling`)**:
   pairs `(γ₀, γ₁)` of measures on `X × Y` with `γ₀.map Prod.fst = μ` and `γ₁.map Prod.snd = ν`,
   including finite-measure preservation, scaling, addition, swap symmetry, and sharp nonemptiness
   characterization (`MeasureTheory.exists_isHeteroSemiCoupling_iff`).
2. **Weighted Hellinger affinity (`MeasureTheory.hellingerPairing`)**:
   dominating-measure-invariant geometric-mean Radon–Nikodym pairing, AM-GM variational upper
   bound, and weak upper semicontinuity on compact metric spaces for continuous nonnegative
   weights (`MeasureTheory.upperSemicontinuous_hellingerPairing`).
3. **Weak compactness (`MeasureTheory.isCompact_isHeteroSemiCoupling`)**:
   compactness of the heterogeneous semi-coupling set in the product weak topology of
   `FiniteMeasure (X × Y) × FiniteMeasure (X × Y)` on compact Hausdorff Borel spaces.

## Main declarations

- `MeasureTheory.IsHeteroSemiCoupling`, `MeasureTheory.isHeteroSemiCoupling_iff`,
  `MeasureTheory.exists_isHeteroSemiCoupling`, `MeasureTheory.exists_isHeteroSemiCoupling_iff`.
- `MeasureTheory.hellingerPairing`, `MeasureTheory.hellingerPairing_comm`,
  `MeasureTheory.hellingerPairing_eq_of_ac`, `MeasureTheory.hellingerPairing_const_one_le_sqrt`,
  `MeasureTheory.hellingerPairing_const_one_eq_sqrt_iff`,
  `MeasureTheory.upperSemicontinuous_hellingerPairing`.
- `MeasureTheory.isCompact_isHeteroSemiCoupling`.

## References

* Mary Chriselda Antony Oliver, Emmanuel Hartman, Tom Needham, *Conic Formulations of Transport
  Metrics for Unbalanced Measure Networks and Hypernetworks*, arXiv:2508.10888 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Heterogeneous Semi-Couplings -/

section SemiCoupling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `IsHeteroSemiCoupling γ₀ γ₁ μ ν` states that `(γ₀, γ₁)` is a semi-coupling between `μ` on
`X` and `ν` on `Y`: `γ₀` has first marginal `μ` and `γ₁` has second marginal `ν`. -/
@[expose]
def IsHeteroSemiCoupling (γ₀ γ₁ : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  γ₀.map Prod.fst = μ ∧ γ₁.map Prod.snd = ν

/-- Definitional unfolding of `MeasureTheory.IsHeteroSemiCoupling`. -/
theorem isHeteroSemiCoupling_def (γ₀ γ₁ : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) :
    IsHeteroSemiCoupling γ₀ γ₁ μ ν ↔ γ₀.map Prod.fst = μ ∧ γ₁.map Prod.snd = ν :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsHeteroSemiCoupling` by its left and right marginals. -/
@[simp, grind =]
theorem isHeteroSemiCoupling_iff {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} :
    IsHeteroSemiCoupling γ₀ γ₁ μ ν ↔ γ₀.map Prod.fst = μ ∧ γ₁.map Prod.snd = ν :=
  Iff.rfl

/-- First-marginal projection of a heterogeneous semi-coupling. -/
protected theorem IsHeteroSemiCoupling.fst_eq {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) : γ₀.map Prod.fst = μ :=
  h.1

/-- Second-marginal projection of a heterogeneous semi-coupling. -/
protected theorem IsHeteroSemiCoupling.snd_eq {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) : γ₁.map Prod.snd = ν :=
  h.2

/-- Total mass equality `γ₀ univ = μ univ`. -/
theorem IsHeteroSemiCoupling.measure_univ_left {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) : γ₀ univ = μ univ := by
  rw [← h.1, Measure.map_apply measurable_fst .univ, preimage_univ]

/-- Total mass equality `γ₁ univ = ν univ`. -/
theorem IsHeteroSemiCoupling.measure_univ_right {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) : γ₁ univ = ν univ := by
  rw [← h.2, Measure.map_apply measurable_snd .univ, preimage_univ]

/-- Real total mass equality `γ₀.real univ = μ.real univ`. -/
theorem IsHeteroSemiCoupling.real_univ_left {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) : γ₀.real univ = μ.real univ := by
  simp only [Measure.real, h.measure_univ_left]

/-- Real total mass equality `γ₁.real univ = ν.real univ`. -/
theorem IsHeteroSemiCoupling.real_univ_right {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) : γ₁.real univ = ν.real univ := by
  simp only [Measure.real, h.measure_univ_right]

/-- Finiteness of `γ₀` when `μ` is finite. -/
protected theorem IsHeteroSemiCoupling.isFiniteMeasure_fst {γ₀ γ₁ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) [IsFiniteMeasure μ] :
    IsFiniteMeasure γ₀ :=
  ⟨h.measure_univ_left ▸ measure_lt_top μ univ⟩

/-- Finiteness of `γ₁` when `ν` is finite. -/
protected theorem IsHeteroSemiCoupling.isFiniteMeasure_snd {γ₀ γ₁ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) [IsFiniteMeasure ν] :
    IsFiniteMeasure γ₁ :=
  ⟨h.measure_univ_right ▸ measure_lt_top ν univ⟩

/-- The zero semi-coupling between zero measures. -/
theorem isHeteroSemiCoupling_zero :
    IsHeteroSemiCoupling (0 : Measure (X × Y)) 0 (0 : Measure X) (0 : Measure Y) := by
  simp

/-- Sum of two heterogeneous semi-couplings. -/
protected theorem IsHeteroSemiCoupling.add {γ₀ γ₁ η₀ η₁ : Measure (X × Y)}
    {μ μ' : Measure X} {ν ν' : Measure Y}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ μ ν) (hη : IsHeteroSemiCoupling η₀ η₁ μ' ν') :
    IsHeteroSemiCoupling (γ₀ + η₀) (γ₁ + η₁) (μ + μ') (ν + ν') :=
  ⟨by rw [Measure.map_add _ _ measurable_fst, hγ.1, hη.1],
   by rw [Measure.map_add _ _ measurable_snd, hγ.2, hη.2]⟩

/-- Scalar multiple of a heterogeneous semi-coupling. -/
protected theorem IsHeteroSemiCoupling.smul (c : ℝ≥0∞) {γ₀ γ₁ : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) :
    IsHeteroSemiCoupling (c • γ₀) (c • γ₁) (c • μ) (c • ν) :=
  ⟨by ext s hs; simp [Measure.map_apply measurable_fst hs, ← h.1],
   by ext s hs; simp [Measure.map_apply measurable_snd hs, ← h.2]⟩

/-- Swapping factors sends a heterogeneous semi-coupling `(γ₀, γ₁)` from `μ` to `ν` to a
heterogeneous semi-coupling `(γ₁.map Prod.swap, γ₀.map Prod.swap)` from `ν` to `μ`. -/
protected theorem IsHeteroSemiCoupling.swap {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X}
    {ν : Measure Y} (h : IsHeteroSemiCoupling γ₀ γ₁ μ ν) :
    IsHeteroSemiCoupling (γ₁.map Prod.swap) (γ₀.map Prod.swap) ν μ :=
  ⟨by rw [Measure.map_map measurable_fst measurable_swap]; exact h.2,
   by rw [Measure.map_map measurable_snd measurable_swap]; exact h.1⟩

/-- Existence of a heterogeneous semi-coupling on nonempty spaces when `ν` is finite. -/
theorem exists_isHeteroSemiCoupling [Nonempty X] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν] :
    ∃ γ₀ γ₁ : Measure (X × Y), IsHeteroSemiCoupling γ₀ γ₁ μ ν := by
  inhabit X; inhabit Y
  exact ⟨μ.prod (Measure.dirac default), (Measure.dirac default).prod ν, by simp, by simp⟩

/-- Exact characterization of when `IsHeteroSemiCoupling γ₀ γ₁ μ ν` is inhabited for finite
measures `μ` and `ν`. -/
theorem exists_isHeteroSemiCoupling_iff (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∃ γ₀ γ₁ : Measure (X × Y), IsHeteroSemiCoupling γ₀ γ₁ μ ν) ↔
      (μ = 0 ∨ Nonempty Y) ∧ (ν = 0 ∨ Nonempty X) := by
  constructor
  · rintro ⟨γ₀, γ₁, h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · rcases isEmpty_or_nonempty Y with hY | hY
      · left
        have hE : IsEmpty (X × Y) := ⟨fun p ↦ hY.false p.2⟩
        rw [← h₁, Measure.eq_zero_of_isEmpty γ₀, Measure.map_zero]
      · exact Or.inr hY
    · rcases isEmpty_or_nonempty X with hX | hX
      · left
        have hE : IsEmpty (X × Y) := ⟨fun p ↦ hX.false p.1⟩
        rw [← h₂, Measure.eq_zero_of_isEmpty γ₁, Measure.map_zero]
      · exact Or.inr hX
  · rintro ⟨hμ, hν⟩
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Measure (X × Y), γ₀.map Prod.fst = μ := by
      rcases hμ with rfl | ⟨⟨y₀⟩⟩
      · exact ⟨0, by simp⟩
      · exact ⟨μ.prod (Measure.dirac y₀), by simp⟩
    obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁ : Measure (X × Y), γ₁.map Prod.snd = ν := by
      rcases hν with rfl | ⟨⟨x₀⟩⟩
      · exact ⟨0, by simp⟩
      · exact ⟨(Measure.dirac x₀).prod ν, by simp⟩
    exact ⟨γ₀, γ₁, hγ₀, hγ₁⟩

end SemiCoupling

/-! ### 2. Weighted Hellinger and Product Hellinger Pairings -/

section HellingerPairing

/-- Dominating-measure-invariant weighted Hellinger affinity on `Z`:
`∫ z, Φ z * √(dμ/d(μ+ν)) * √(dν/d(μ+ν)) ∂(μ + ν)`. -/
@[expose]
def hellingerPairing {Z : Type*} [MeasurableSpace Z]
    (Φ : Z → ℝ) (μ ν : Measure Z) : ℝ :=
  ∫ z, Φ z * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
    Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ∂(μ + ν)

/-- Definitional unfolding of `MeasureTheory.hellingerPairing`. -/
theorem hellingerPairing_def {Z : Type*} [MeasurableSpace Z]
    (Φ : Z → ℝ) (μ ν : Measure Z) :
    hellingerPairing Φ μ ν =
      ∫ z, Φ z * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ∂(μ + ν) :=
  rfl

/-- `hellingerPairing` is nonnegative whenever `Φ ≥ 0`. -/
theorem hellingerPairing_nonneg {Z : Type*} [MeasurableSpace Z]
    {Φ : Z → ℝ} (hΦ_nn : ∀ z, 0 ≤ Φ z) (μ ν : Measure Z) :
    0 ≤ hellingerPairing Φ μ ν :=
  integral_nonneg fun z ↦
    mul_nonneg (mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- `hellingerPairing` is monotone in `Φ`. -/
theorem hellingerPairing_mono {Z : Type*} [MeasurableSpace Z]
    {Φ Ψ : Z → ℝ} (hΦΨ : ∀ z, Φ z ≤ Ψ z) {μ ν : Measure Z}
    (h1 : Integrable (fun z ↦ Φ z * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) (μ + ν))
    (h2 : Integrable (fun z ↦ Ψ z * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) (μ + ν)) :
    hellingerPairing Φ μ ν ≤ hellingerPairing Ψ μ ν :=
  integral_mono h1 h2 fun z ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hΦΨ z) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private lemma lintegral_sqrt_rnDeriv_mul_eq_of_ac {Z : Type*} [MeasurableSpace Z]
    {μ ν γ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hμγ : μ ≪ γ) (hνγ : ν ≪ γ) {K : Z → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ z, K z * ENNReal.ofReal (Real.sqrt (μ.rnDeriv γ z).toReal *
        Real.sqrt (ν.rnDeriv γ z).toReal) ∂γ =
      ∫⁻ z, K z * ENNReal.ofReal (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ∂(μ + ν) := by
  set σ : Measure Z := μ + ν
  have hσγ : σ ≪ γ := hμγ.add_left hνγ
  have hμσ : μ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hνσ : ν ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hae :
      (fun z ↦ K z * ENNReal.ofReal (Real.sqrt (μ.rnDeriv γ z).toReal *
        Real.sqrt (ν.rnDeriv γ z).toReal)) =ᵐ[γ]
      fun z ↦ σ.rnDeriv γ z * (K z * ENNReal.ofReal (Real.sqrt (μ.rnDeriv σ z).toReal *
        Real.sqrt (ν.rnDeriv σ z).toReal)) := by
    have h0 := Measure.rnDeriv_mul_rnDeriv (κ := γ) hμσ
    have h1 := Measure.rnDeriv_mul_rnDeriv (κ := γ) hνσ
    filter_upwards [h0, h1, Measure.rnDeriv_lt_top σ γ] with z hz0 hz1 hσlt
    have hz0' : μ.rnDeriv σ z * σ.rnDeriv γ z = μ.rnDeriv γ z := hz0
    have hz1' : ν.rnDeriv σ z * σ.rnDeriv γ z = ν.rnDeriv γ z := hz1
    have hreal0 : (μ.rnDeriv γ z).toReal = (μ.rnDeriv σ z).toReal * (σ.rnDeriv γ z).toReal := by
      rw [← hz0', ENNReal.toReal_mul]
    have hreal1 : (ν.rnDeriv γ z).toReal = (ν.rnDeriv σ z).toReal * (σ.rnDeriv γ z).toReal := by
      rw [← hz1', ENNReal.toReal_mul]
    have hsqrt_prod :
        Real.sqrt (μ.rnDeriv γ z).toReal * Real.sqrt (ν.rnDeriv γ z).toReal =
          (Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) *
            (σ.rnDeriv γ z).toReal := by
      rw [hreal0, hreal1, Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
      calc (Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (σ.rnDeriv γ z).toReal) *
            (Real.sqrt (ν.rnDeriv σ z).toReal * Real.sqrt (σ.rnDeriv γ z).toReal)
          = (Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) *
              (Real.sqrt (σ.rnDeriv γ z).toReal * Real.sqrt (σ.rnDeriv γ z).toReal) := by ring
        _ = (Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) *
              (σ.rnDeriv γ z).toReal := by
            rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hnn : 0 ≤ Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hsqrt_prod, ENNReal.ofReal_mul hnn, ENNReal.ofReal_toReal hσlt.ne]
    ring
  have hmeasF :
      Measurable fun z ↦
        K z * ENNReal.ofReal
          (Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) := by
    refine hK.mul (((Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt.mul ?_).ennreal_ofReal)
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt
  rw [lintegral_congr_ae hae, MeasureTheory.lintegral_rnDeriv_mul hσγ hmeasF.aemeasurable]

/-- Dominating-measure invariance of `hellingerPairing` for nonnegative measurable weights `Φ`. -/
theorem hellingerPairing_eq_of_ac {Z : Type*} [MeasurableSpace Z]
    {Φ : Z → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ z, 0 ≤ Φ z)
    {μ ν γ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure γ]
    (hμγ : μ ≪ γ) (hνγ : ν ≪ γ) :
    hellingerPairing Φ μ ν =
      ∫ z, Φ z * Real.sqrt (μ.rnDeriv γ z).toReal *
        Real.sqrt (ν.rnDeriv γ z).toReal ∂γ := by
  have hm_σ : Measurable fun z ↦ Φ z * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal :=
    (hΦ_meas.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt).mul
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt
  have hm_γ : Measurable fun z ↦ Φ z * Real.sqrt (μ.rnDeriv γ z).toReal *
      Real.sqrt (ν.rnDeriv γ z).toReal :=
    (hΦ_meas.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt).mul
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt
  have hnn_σ : 0 ≤ᵐ[μ + ν] fun z ↦ Φ z * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal :=
    Eventually.of_forall fun z ↦
      mul_nonneg (mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hnn_γ : 0 ≤ᵐ[γ] fun z ↦ Φ z * Real.sqrt (μ.rnDeriv γ z).toReal *
      Real.sqrt (ν.rnDeriv γ z).toReal :=
    Eventually.of_forall fun z ↦
      mul_nonneg (mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [hellingerPairing_def,
    integral_eq_lintegral_of_nonneg_ae hnn_σ hm_σ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn_γ hm_γ.aestronglyMeasurable]
  have hK : Measurable fun z ↦ ENNReal.ofReal (Φ z) := hΦ_meas.ennreal_ofReal
  have hlin := lintegral_sqrt_rnDeriv_mul_eq_of_ac hμγ hνγ hK
  have hrew : ∀ (τ : Measure Z),
      (∫⁻ z, ENNReal.ofReal (Φ z * Real.sqrt (μ.rnDeriv τ z).toReal *
        Real.sqrt (ν.rnDeriv τ z).toReal) ∂τ) =
      ∫⁻ z, ENNReal.ofReal (Φ z) * ENNReal.ofReal (Real.sqrt (μ.rnDeriv τ z).toReal *
        Real.sqrt (ν.rnDeriv τ z).toReal) ∂τ := fun τ ↦ by
    refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mul_assoc, ENNReal.ofReal_mul (hΦ_nn z)]
  rw [hrew (μ + ν), hrew γ, hlin]

/-- Integrability of `Φ z * √(dμ/dγ) * √(dν/dγ)` whenever `Φ` is bounded and measurable. -/
theorem integrable_hellinger_integrand {Z : Type*} [MeasurableSpace Z]
    {Φ : Z → ℝ} (hΦ_meas : Measurable Φ) {M : ℝ} (hΦ_bdd : ∀ z, |Φ z| ≤ M)
    (μ ν γ : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun z ↦ Φ z * Real.sqrt (μ.rnDeriv γ z).toReal *
      Real.sqrt (ν.rnDeriv γ z).toReal) γ := by
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · exact (integrable_zero Z ℝ γ).congr
      (Eventually.of_forall fun z ↦ False.elim (hZ.false z))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ_bdd z₀)
  have hm : Measurable fun z ↦ Φ z * Real.sqrt (μ.rnDeriv γ z).toReal *
      Real.sqrt (ν.rnDeriv γ z).toReal :=
    (hΦ_meas.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt).mul
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt
  have ha : Integrable (fun z ↦ (M + 1) * (μ.rnDeriv γ z).toReal) γ :=
    Measure.integrable_toReal_rnDeriv.const_mul (M + 1)
  have hb : Integrable (fun z ↦ (M + 1) * (ν.rnDeriv γ z).toReal) γ :=
    Measure.integrable_toReal_rnDeriv.const_mul (M + 1)
  refine ((ha.add hb).div_const 2).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  set a := (μ.rnDeriv γ z).toReal; set b := (ν.rnDeriv γ z).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg; have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : |Φ z| * Real.sqrt a * Real.sqrt b ≤ (M + 1) * (Real.sqrt a * Real.sqrt b) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [hΦ_bdd z])
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h2 : 2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
    have hsqa := Real.sq_sqrt ha0; have hsqb := Real.sq_sqrt hb0
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  dsimp only [Pi.add_apply]
  nlinarith

/-- AM-GM variational upper bound on `hellingerPairing`: whenever `0 ≤ Φ`, `0 ≤ f`, `0 ≤ g`,
`Φ z ^ 2 ≤ f z * g z`, and `f ∈ L¹(μ)`, `g ∈ L¹(ν)`,
`hellingerPairing Φ μ ν ≤ (1 / 2) * ∫ f dμ + (1 / 2) * ∫ g dν`. -/
theorem hellingerPairing_le_half_add {Z : Type*} [MeasurableSpace Z]
    {Φ f g : Z → ℝ} (hΦ_nn : ∀ z, 0 ≤ Φ z) (hf_nn : ∀ z, 0 ≤ f z) (hg_nn : ∀ z, 0 ≤ g z)
    (hprod : ∀ z, Φ z ^ 2 ≤ f z * g z)
    {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf_int : Integrable f μ) (hg_int : Integrable g ν) :
    hellingerPairing Φ μ ν ≤
      (1 / 2 : ℝ) * (∫ z, f z ∂μ) + (1 / 2 : ℝ) * (∫ z, g z ∂ν) := by
  set σ : Measure Z := μ + ν
  have hμσ : μ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hνσ : ν ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hf_σ : Integrable (fun z ↦ (μ.rnDeriv σ z).toReal * f z) σ := by
    simpa [smul_eq_mul] using (integrable_rnDeriv_smul_iff (f := f) hμσ).2 hf_int
  have hg_σ : Integrable (fun z ↦ (ν.rnDeriv σ z).toReal * g z) σ := by
    simpa [smul_eq_mul] using (integrable_rnDeriv_smul_iff (f := g) hνσ).2 hg_int
  have h_rhs : (1 / 2 : ℝ) * (∫ z, f z ∂μ) + (1 / 2 : ℝ) * (∫ z, g z ∂ν) =
      ∫ z, (1 / 2 : ℝ) * ((μ.rnDeriv σ z).toReal * f z) +
        (1 / 2 : ℝ) * ((ν.rnDeriv σ z).toReal * g z) ∂σ := by
    have h1 : ∫ z, (μ.rnDeriv σ z).toReal * f z ∂σ = ∫ z, f z ∂μ := by
      simpa [smul_eq_mul] using integral_rnDeriv_smul (f := f) hμσ
    have h2 : ∫ z, (ν.rnDeriv σ z).toReal * g z ∂σ = ∫ z, g z ∂ν := by
      simpa [smul_eq_mul] using integral_rnDeriv_smul (f := g) hνσ
    rw [← h1, ← h2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf_σ.const_mul _) (hg_σ.const_mul _)]
  rw [h_rhs]
  by_cases hint : Integrable (fun z ↦ Φ z * Real.sqrt (μ.rnDeriv σ z).toReal *
      Real.sqrt (ν.rnDeriv σ z).toReal) σ
  · refine integral_mono hint ((hf_σ.const_mul _).add (hg_σ.const_mul _)) fun z ↦ ?_
    set r := (μ.rnDeriv σ z).toReal; set s := (ν.rnDeriv σ z).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg; have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
    have hΦ_le : Φ z ≤ Real.sqrt (f z) * Real.sqrt (g z) := by
      calc Φ z = Real.sqrt (Φ z ^ 2) := (Real.sqrt_sq (hΦ_nn z)).symm
        _ ≤ Real.sqrt (f z * g z) := Real.sqrt_le_sqrt (hprod z)
        _ = Real.sqrt (f z) * Real.sqrt (g z) := Real.sqrt_mul (hf_nn z) (g z)
    have hmul : Φ z * Real.sqrt r * Real.sqrt s ≤
        (Real.sqrt (f z) * Real.sqrt r) * (Real.sqrt (g z) * Real.sqrt s) := by
      have h1 : Φ z * (Real.sqrt r * Real.sqrt s) ≤
          (Real.sqrt (f z) * Real.sqrt (g z)) * (Real.sqrt r * Real.sqrt s) :=
        mul_le_mul_of_nonneg_right hΦ_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      linarith [show (Real.sqrt (f z) * Real.sqrt (g z)) * (Real.sqrt r * Real.sqrt s) =
        (Real.sqrt (f z) * Real.sqrt r) * (Real.sqrt (g z) * Real.sqrt s) by ring]
    have hamgm : 2 * ((Real.sqrt (f z) * Real.sqrt r) * (Real.sqrt (g z) * Real.sqrt s)) ≤
        r * f z + s * g z := by
      have hsq1 : (Real.sqrt (f z) * Real.sqrt r) ^ 2 = r * f z := by
        rw [mul_pow, Real.sq_sqrt (hf_nn z), Real.sq_sqrt hr0]; ring
      have hsq2 : (Real.sqrt (g z) * Real.sqrt s) ^ 2 = s * g z := by
        rw [mul_pow, Real.sq_sqrt (hg_nn z), Real.sq_sqrt hs0]; ring
      nlinarith [sq_nonneg (Real.sqrt (f z) * Real.sqrt r - Real.sqrt (g z) * Real.sqrt s)]
    dsimp only [Pi.add_apply]
    linarith
  · rw [hellingerPairing_def, integral_undef hint]
    exact integral_nonneg fun z ↦
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg (hf_nn z)))
        (mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg (hg_nn z)))

/-- Symmetry of `MeasureTheory.hellingerPairing` in its two measure arguments. -/
theorem hellingerPairing_comm {Z : Type*} [MeasurableSpace Z]
    (Φ : Z → ℝ) (μ ν : Measure Z) :
    hellingerPairing Φ μ ν = hellingerPairing Φ ν μ := by
  simp only [hellingerPairing_def, add_comm μ ν]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma smul_eq_withDensity_rnDeriv {Z : Type*} [MeasurableSpace Z]
    {μ σ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (hμσ : μ ≪ σ) (c : ℝ≥0∞) :
    c • μ = σ.withDensity (fun z ↦ c * μ.rnDeriv σ z) := by
  ext s hs
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs,
    lintegral_const_mul c (Measure.measurable_rnDeriv μ σ),
    ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq μ σ hμσ]

private lemma integral_sq_sub_sqrt_rnDeriv {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun z ↦
      (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2) (μ + ν) ∧
    ∫ z, (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2 ∂(μ + ν) =
      t ^ 2 * μ.real univ -
        2 * t * hellingerPairing (fun _ ↦ (1 : ℝ)) μ ν + ν.real univ := by
  have hμσ : μ ≪ μ + ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hνσ : ν ≪ μ + ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hr₀ : Integrable (fun z ↦ (μ.rnDeriv (μ + ν) z).toReal) (μ + ν) :=
    Measure.integrable_toReal_rnDeriv
  have hr₁ : Integrable (fun z ↦ (ν.rnDeriv (μ + ν) z).toReal) (μ + ν) :=
    Measure.integrable_toReal_rnDeriv
  have hprod : Integrable (fun z ↦
      Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) (μ + ν) := by
    simpa [one_mul] using integrable_hellinger_integrand (Φ := fun _ ↦ (1 : ℝ))
      measurable_const (M := 1) (fun _ ↦ by norm_num) μ ν (μ + ν)
  have hpt : ∀ z,
      (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
          Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2 =
        (t ^ 2 * (μ.rnDeriv (μ + ν) z).toReal -
          2 * t * (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
            Real.sqrt (ν.rnDeriv (μ + ν) z).toReal)) +
          (ν.rnDeriv (μ + ν) z).toReal := fun z ↦ by
    have h0 := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (μ.rnDeriv (μ + ν) z).toReal)
    have h1 := Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (ν.rnDeriv (μ + ν) z).toReal)
    nlinarith [sub_sq (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal)
      (Real.sqrt (ν.rnDeriv (μ + ν) z).toReal),
      mul_pow t (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal) 2]
  have hint1 : Integrable (fun z ↦ t ^ 2 * (μ.rnDeriv (μ + ν) z).toReal -
      2 * t * (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal)) (μ + ν) :=
    (hr₀.const_mul (t ^ 2)).sub (hprod.const_mul (2 * t))
  refine ⟨(hint1.add hr₁).congr (Eventually.of_forall fun z ↦ (hpt z).symm), ?_⟩
  simp_rw [hpt]
  rw [integral_add hint1 hr₁, integral_sub (hr₀.const_mul _) (hprod.const_mul _),
    integral_const_mul, integral_const_mul,
    Measure.integral_toReal_rnDeriv hμσ, Measure.integral_toReal_rnDeriv hνσ]
  simp [hellingerPairing_def]

/-- **Cauchy–Schwarz bound for unweighted Hellinger affinity**:
`hellingerPairing 1 μ ν ≤ √(μ(Z) * ν(Z))` for finite measures `μ` and `ν`. -/
theorem hellingerPairing_const_one_le_sqrt {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerPairing (fun _ ↦ (1 : ℝ)) μ ν ≤ Real.sqrt (μ.real univ * ν.real univ) := by
  set A := μ.real univ; set B := ν.real univ
  set H := hellingerPairing (fun _ ↦ (1 : ℝ)) μ ν
  have hA : 0 ≤ A := measureReal_nonneg
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * H + B := fun t ↦ by
    rw [← (integral_sq_sub_sqrt_rnDeriv μ ν t).2]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hH0 : H = 0 := by
      by_contra hH
      have hneg := hquad ((B + 1) / (2 * H))
      rw [← hA0, mul_zero, zero_sub] at hneg
      have hid : -(2 * ((B + 1) / (2 * H)) * H) + B = -1 := by field_simp [hH]; ring
      linarith
    rw [← hA0, hH0, zero_mul, Real.sqrt_zero]
  · have hq := hquad (H / A)
    have hne : A ≠ 0 := hApos.ne'
    have hid : (H / A) ^ 2 * A - 2 * (H / A) * H + B = (A * B - H ^ 2) / A := by
      field_simp [hne]; ring
    rw [hid, le_div_iff₀ hApos, zero_mul] at hq
    calc H ≤ Real.sqrt (H ^ 2) := (le_abs_self H).trans_eq (Real.sqrt_sq_eq_abs H).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt (by linarith)

/-- **Equality in the Hellinger Cauchy–Schwarz inequality**:
`hellingerPairing 1 μ ν = √(μ(Z) * ν(Z))` if and only if `μ` and `ν` are collinear in the form
`ν(Z) • μ = μ(Z) • ν`. -/
theorem hellingerPairing_const_one_eq_sqrt_iff {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerPairing (fun _ ↦ (1 : ℝ)) μ ν = Real.sqrt (μ.real univ * ν.real univ) ↔
      ν univ • μ = μ univ • ν := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · have hle := hellingerPairing_const_one_le_sqrt (0 : Measure Z) ν
    have hge := hellingerPairing_nonneg (fun _ ↦ zero_le_one) (0 : Measure Z) ν
    simp only [measureReal_zero_apply, zero_mul, Real.sqrt_zero] at hle
    simp [le_antisymm hle hge]
  rcases eq_or_ne ν 0 with rfl | hν0
  · have hle := hellingerPairing_const_one_le_sqrt μ (0 : Measure Z)
    have hge := hellingerPairing_nonneg (fun _ ↦ zero_le_one) μ (0 : Measure Z)
    simp only [measureReal_zero_apply, mul_zero, Real.sqrt_zero] at hle
    simp [le_antisymm hle hge]
  have hμσ : μ ≪ μ + ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hνσ : ν ≪ μ + ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hA : 0 < μ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ0) (measure_ne_top μ _)
  have hB : 0 < ν.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hν0) (measure_ne_top ν _)
  set t := Real.sqrt (ν.real univ / μ.real univ)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hB hA)
  have ht2 : t ^ 2 = ν.real univ / μ.real univ := Real.sq_sqrt (div_pos hB hA).le
  have htAB : t * Real.sqrt (μ.real univ * ν.real univ) = ν.real univ := by
    calc t * Real.sqrt (μ.real univ * ν.real univ)
        = Real.sqrt ((ν.real univ / μ.real univ) * (μ.real univ * ν.real univ)) :=
          (Real.sqrt_mul (div_pos hB hA).le _).symm
      _ = Real.sqrt (ν.real univ ^ 2) := by congr 1; field_simp [hA.ne']
      _ = ν.real univ := Real.sqrt_sq hB.le
  obtain ⟨hint_sq, hval_sq⟩ := integral_sq_sub_sqrt_rnDeriv μ ν t
  have hval' : ∫ z, (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2 ∂(μ + ν) =
      2 * t * (Real.sqrt (μ.real univ * ν.real univ) -
        hellingerPairing (fun _ ↦ (1 : ℝ)) μ ν) := by
    rw [hval_sq, ht2, div_mul_cancel₀ _ hA.ne']
    linarith
  have hH_iff_int : hellingerPairing (fun _ ↦ (1 : ℝ)) μ ν =
        Real.sqrt (μ.real univ * ν.real univ) ↔
      ∫ z, (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2 ∂(μ + ν) = 0 := by
    rw [hval', mul_eq_zero, mul_eq_zero]
    constructor <;> intro h
    · exact Or.inr (sub_eq_zero.2 h.symm)
    · rcases h with (h | h) | h
      · norm_num at h
      · exact absurd h ht.ne'
      · exact (sub_eq_zero.1 h).symm
  rw [hH_iff_int, integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq]
  constructor
  · intro hae
    have hae_enn : (fun z ↦ ν univ * μ.rnDeriv (μ + ν) z) =ᵐ[μ + ν]
        (fun z ↦ μ univ * ν.rnDeriv (μ + ν) z) := by
      filter_upwards [hae, Measure.rnDeriv_lt_top μ (μ + ν),
        Measure.rnDeriv_lt_top ν (μ + ν)] with z hz hμlt hνlt
      have hz0 : t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal =
          Real.sqrt (ν.rnDeriv (μ + ν) z).toReal :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 hz)
      have hz_sq : (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal) ^ 2 =
          Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ^ 2 := by rw [hz0]
      rw [mul_pow, ht2, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg] at hz_sq
      have hreal : ν.real univ * (μ.rnDeriv (μ + ν) z).toReal =
          μ.real univ * (ν.rnDeriv (μ + ν) z).toReal := by
        have hmul := congrArg (· * μ.real univ) hz_sq
        have hdiv : ν.real univ / μ.real univ * (μ.rnDeriv (μ + ν) z).toReal * μ.real univ =
            ν.real univ * (μ.rnDeriv (μ + ν) z).toReal := by field_simp [hA.ne']
        linarith
      have hof := congrArg ENNReal.ofReal hreal
      dsimp only [Measure.real] at hof hA hB
      rwa [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_mul hA.le,
        ENNReal.ofReal_toReal (measure_ne_top ν _), ENNReal.ofReal_toReal hμlt.ne,
        ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal hνlt.ne] at hof
    rw [smul_eq_withDensity_rnDeriv hμσ (ν univ), smul_eq_withDensity_rnDeriv hνσ (μ univ)]
    exact withDensity_congr_ae hae_enn
  · intro hsmul
    have hwd : (μ + ν).withDensity (fun z ↦ ν univ * μ.rnDeriv (μ + ν) z) =
        (μ + ν).withDensity (fun z ↦ μ univ * ν.rnDeriv (μ + ν) z) := by
      rwa [← smul_eq_withDensity_rnDeriv hμσ (ν univ),
        ← smul_eq_withDensity_rnDeriv hνσ (μ univ)]
    have hrn1 := Measure.rnDeriv_withDensity (μ + ν)
      (measurable_const.mul (Measure.measurable_rnDeriv μ (μ + ν)) :
        Measurable fun z ↦ ν univ * μ.rnDeriv (μ + ν) z)
    have hrn2 := Measure.rnDeriv_withDensity (μ + ν)
      (measurable_const.mul (Measure.measurable_rnDeriv ν (μ + ν)) :
        Measurable fun z ↦ μ univ * ν.rnDeriv (μ + ν) z)
    filter_upwards [hrn1, hwd ▸ hrn2] with z hz1 hz2
    have henn : ν univ * μ.rnDeriv (μ + ν) z = μ univ * ν.rnDeriv (μ + ν) z := hz1.symm.trans hz2
    have hreal : ν.real univ * (μ.rnDeriv (μ + ν) z).toReal =
        μ.real univ * (ν.rnDeriv (μ + ν) z).toReal := by
      simpa [ENNReal.toReal_mul, Measure.real] using congrArg ENNReal.toReal henn
    have hsq_eq : (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal) ^ 2 =
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ^ 2 := by
      rw [mul_pow, ht2, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg, div_mul_eq_mul_div, hreal,
        mul_div_cancel_left₀ _ hA.ne']
    have heq_sqrt : t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal =
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal :=
      (sq_eq_sq₀ (mul_nonneg ht.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1 hsq_eq
    change (t * Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2 = 0
    rw [heq_sqrt, sub_self, zero_pow two_ne_zero]

private lemma mk_hellinger_test_fn {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (Φ r_ext s_ext : Z →ᵇ ℝ) {r s : Z → ℝ} {F : Set Z} {M η : ℝ}
    (hΦ_nn : ∀ z, 0 ≤ Φ z) (hΦM : ∀ z, Φ z ≤ M) (hM1 : 1 ≤ M) (hη : 0 < η) (hη1 : η ≤ 1)
    (hr_Icc : ∀ z, r z ∈ Icc (0 : ℝ) 1) (hs_Icc : ∀ z, s z ∈ Icc (0 : ℝ) 1)
    (hr_ext_Icc : ∀ z, r_ext z ∈ Icc (0 : ℝ) 1) (hs_ext_Icc : ∀ z, s_ext z ∈ Icc (0 : ℝ) 1)
    (hr_eq : ∀ z ∈ F, r_ext z = r z) (hs_eq : ∀ z ∈ F, s_ext z = s z)
    {μ σ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (hμσ : μ ≪ σ) (hr_ae : (fun z ↦ (μ.rnDeriv σ z).toReal) =ᵐ[σ] r) :
    ∃ f : Z →ᵇ ℝ,
      (∀ z, f z = (Φ z + η) * Real.sqrt ((s_ext z + η) / (r_ext z + η))) ∧
      (∀ z, 0 < f z) ∧
      (∀ z, f z ≤ (M + 1) * Real.sqrt (2 / η)) ∧
      Integrable (fun z ↦ f z * r z) σ ∧
      (∫ z, f z ∂μ = ∫ z, f z * r z ∂σ) ∧
      (∀ z ∈ F, f z * r z ≤ (Φ z + η) * Real.sqrt ((r z + η) * (s z + η))) := by
  let f : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun z ↦
    (Φ z + η) * Real.sqrt ((s_ext z + η) / (r_ext z + η)),
    (Φ.continuous.add continuous_const).mul
      (((s_ext.continuous.add continuous_const).div (r_ext.continuous.add continuous_const)
        fun z ↦ (by linarith [(hr_ext_Icc z).1] : (0 : ℝ) < r_ext z + η).ne').sqrt)⟩
  have hf_pos : ∀ z, 0 < f z := fun z ↦
    mul_pos (by linarith [hΦ_nn z])
      (Real.sqrt_pos.2 (div_pos (by linarith [(hs_ext_Icc z).1]) (by linarith [(hr_ext_Icc z).1])))
  have hf_le : ∀ z, f z ≤ (M + 1) * Real.sqrt (2 / η) := fun z ↦ by
    dsimp [f]
    refine mul_le_mul (by linarith [hΦM z]) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (by positivity)
    exact div_le_div₀ zero_le_two (by linarith [(hs_ext_Icc z).2]) hη
      (by linarith [(hr_ext_Icc z).1])
  have hf_int : Integrable (fun z ↦ (μ.rnDeriv σ z).toReal * f z) σ := by
    simpa [smul_eq_mul] using
      (integrable_rnDeriv_smul_iff (f := f) hμσ).2 (BoundedContinuousFunction.integrable μ f)
  have hf_σ : Integrable (fun z ↦ f z * r z) σ :=
    hf_int.congr (by filter_upwards [hr_ae] with z hz; rw [hz, mul_comm])
  have hint_eq : ∫ z, f z ∂μ = ∫ z, f z * r z ∂σ := by
    have h1 : ∫ z, (μ.rnDeriv σ z).toReal * f z ∂σ = ∫ z, f z ∂μ := by
      simpa [smul_eq_mul] using integral_rnDeriv_smul (f := f) hμσ
    rw [← h1]
    exact integral_congr_ae (by filter_upwards [hr_ae] with z hz; rw [hz, mul_comm])
  refine ⟨f, fun _ ↦ rfl, hf_pos, hf_le, hf_σ, hint_eq, fun z hzF ↦ ?_⟩
  have hrp : 0 < r z + η := by linarith [(hr_Icc z).1]
  have hsp : 0 < s z + η := by linarith [(hs_Icc z).1]
  calc f z * r z ≤ f z * (r z + η) := mul_le_mul_of_nonneg_left (by linarith) (hf_pos z).le
    _ = (Φ z + η) * Real.sqrt ((r z + η) * (s z + η)) := by
      dsimp [f]
      rw [hr_eq z hzF, hs_eq z hzF, Real.sqrt_div hsp.le, mul_assoc]
      congr 1
      calc (Real.sqrt (s z + η) / Real.sqrt (r z + η)) * (r z + η)
          = (Real.sqrt (s z + η) / Real.sqrt (r z + η)) *
              (Real.sqrt (r z + η) * Real.sqrt (r z + η)) := by rw [Real.mul_self_sqrt hrp.le]
        _ = Real.sqrt (s z + η) * Real.sqrt (r z + η) := by
            rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 hrp).ne']
        _ = Real.sqrt ((r z + η) * (s z + η)) := by rw [mul_comm, Real.sqrt_mul hrp.le]

private lemma exists_boundedContinuous_hellingerPairing_lt {Z : Type*} [PseudoMetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Φ : Z →ᵇ ℝ) (hΦ_nn : ∀ z, 0 ≤ Φ z) (μ ν : FiniteMeasure Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ f g : Z →ᵇ ℝ, (∀ z, 0 < f z) ∧ (∀ z, 0 < g z) ∧ (∀ z, Φ z ^ 2 ≤ f z * g z) ∧
      (1 / 2 : ℝ) * (∫ z, f z ∂(μ : Measure Z)) +
        (1 / 2 : ℝ) * (∫ z, g z ∂(ν : Measure Z)) <
        hellingerPairing Φ (μ : Measure Z) (ν : Measure Z) + ε := by
  set σ : Measure Z := (μ : Measure Z) + (ν : Measure Z)
  rcases eq_or_ne (σ univ) 0 with hσ0 | hσne
  · refine ⟨BoundedContinuousFunction.const Z (‖Φ‖ + 1),
      BoundedContinuousFunction.const Z (‖Φ‖ + 1),
      fun _ ↦ by rw [BoundedContinuousFunction.const_apply]; linarith [norm_nonneg Φ],
      fun _ ↦ by rw [BoundedContinuousFunction.const_apply]; linarith [norm_nonneg Φ],
      fun z ↦ ?_, ?_⟩
    · have hle : Φ z ≤ ‖Φ‖ + 1 :=
        (le_abs_self (Φ z)).trans ((BoundedContinuousFunction.norm_coe_le_norm Φ z).trans
          (by linarith))
      rw [BoundedContinuousFunction.const_apply]; nlinarith [hΦ_nn z]
    · have hμ0 : (μ : Measure Z) = 0 := Measure.measure_univ_eq_zero.1
        (nonpos_iff_eq_zero.1 (((Measure.le_add_right le_rfl) univ).trans_eq hσ0))
      have hν0 : (ν : Measure Z) = 0 := Measure.measure_univ_eq_zero.1
        (nonpos_iff_eq_zero.1 (((Measure.le_add_left le_rfl) univ).trans_eq hσ0))
      simpa [hμ0, hν0, hellingerPairing] using hε
  · have hTpos : 0 < σ.real univ := ENNReal.toReal_pos hσne (measure_ne_top σ univ)
    set T := σ.real univ; set M := ‖Φ‖ + 1
    have hM1 : 1 ≤ M := by linarith [norm_nonneg Φ]
    have hΦM : ∀ z, Φ z ≤ M := fun z ↦
      (le_abs_self (Φ z)).trans ((BoundedContinuousFunction.norm_coe_le_norm Φ z).trans
        (by linarith))
    set c : ℝ := min 1 (ε / (4 * T * (M + 2)))
    have hcpos : 0 < c := lt_min zero_lt_one (by positivity)
    have hc1 : c ≤ 1 := min_le_left _ _
    set η : ℝ := c ^ 2 / 3
    have hηpos : 0 < η := by positivity
    have hη_le_c : η ≤ c := by dsimp [η]; nlinarith
    have hη1 : η ≤ 1 := hη_le_c.trans hc1
    have hsqrt3η : Real.sqrt (3 * η) = c := by
      rw [show 3 * η = c ^ 2 by dsimp [η]; ring, Real.sqrt_sq hcpos.le]
    have hterm1 : ((M + 1) * Real.sqrt (3 * η) + η) * T < ε / 2 := by
      calc ((M + 1) * Real.sqrt (3 * η) + η) * T
          ≤ ((M + 1) * c + c) * T := by rw [hsqrt3η]; gcongr
        _ = (M + 2) * T * c := by ring
        _ ≤ (M + 2) * T * (ε / (4 * T * (M + 2))) := by gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp [hTpos.ne', (by positivity : M + 2 ≠ 0)]
        _ < ε / 2 := by linarith
    set K_bound : ℝ := (M + 1) * Real.sqrt (2 / η)
    have hKpos : 0 < K_bound := by positivity
    set δ : ℝ := ε / (4 * K_bound)
    have hδpos : 0 < δ := by positivity
    let r : Z → ℝ := fun z ↦ min (((μ : Measure Z).rnDeriv σ z).toReal) 1
    let s : Z → ℝ := fun z ↦ min (((ν : Measure Z).rnDeriv σ z).toReal) 1
    have hr_meas : Measurable r :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
    have hs_meas : Measurable s :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
    have hr_mem : ∀ z, r z ∈ Icc (0 : ℝ) 1 := fun z ↦
      ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
    have hs_mem : ∀ z, s z ∈ Icc (0 : ℝ) 1 := fun z ↦
      ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
    have : σ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure σ
    obtain ⟨F, _, hF_closed, hσF, hcont⟩ :=
      (hr_meas.prodMk hs_meas).exists_isClosed_measure_sdiff_lt_continuousOn
        MeasurableSet.univ (measure_ne_top σ univ) (ENNReal.ofReal_pos.2 hδpos).ne'
    have : CompactSpace F := isCompact_iff_compactSpace.1 hF_closed.isCompact
    obtain ⟨r_ext, hr_ext_Icc, hr_ext_eq⟩ :=
      BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
        (BoundedContinuousFunction.mkOfCompact ⟨F.domRestrict r,
          continuousOn_iff_continuous_domRestrict.1 (continuous_fst.comp_continuousOn hcont)⟩)
        (fun x ↦ hr_mem x.val) zero_le_one hF_closed.isClosedEmbedding_subtypeVal
    obtain ⟨s_ext, hs_ext_Icc, hs_ext_eq⟩ :=
      BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
        (BoundedContinuousFunction.mkOfCompact ⟨F.domRestrict s,
          continuousOn_iff_continuous_domRestrict.1 (continuous_snd.comp_continuousOn hcont)⟩)
        (fun x ↦ hs_mem x.val) zero_le_one hF_closed.isClosedEmbedding_subtypeVal
    have hμσ : (μ : Measure Z) ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
    have hνσ : (ν : Measure Z) ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
    have hr_ae : (fun z ↦ ((μ : Measure Z).rnDeriv σ z).toReal) =ᵐ[σ] r := by
      filter_upwards
        [Measure.rnDeriv_le_one_of_le (Measure.le_add_right le_rfl : (μ : Measure Z) ≤ σ)]
        with z hz
      exact (min_eq_left (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hz))).symm
    have hs_ae : (fun z ↦ ((ν : Measure Z).rnDeriv σ z).toReal) =ᵐ[σ] s := by
      filter_upwards
        [Measure.rnDeriv_le_one_of_le (Measure.le_add_left le_rfl : (ν : Measure Z) ≤ σ)]
        with z hz
      exact (min_eq_left (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hz))).symm
    obtain ⟨f, hf_eq, hf_pos, hf_le_K, hf_σ, h1_int, hfr_F⟩ :=
      mk_hellinger_test_fn Φ r_ext s_ext hΦ_nn hΦM hM1 hηpos hη1 hr_mem hs_mem hr_ext_Icc hs_ext_Icc
        (fun z hz ↦ congr($hr_ext_eq ⟨z, hz⟩)) (fun z hz ↦ congr($hs_ext_eq ⟨z, hz⟩)) hμσ hr_ae
    obtain ⟨g, hg_eq, hg_pos, hg_le_K, hg_σ, h2_int, hgs_F⟩ :=
      mk_hellinger_test_fn Φ s_ext r_ext hΦ_nn hΦM hM1 hηpos hη1 hs_mem hr_mem hs_ext_Icc hr_ext_Icc
        (fun z hz ↦ congr($hs_ext_eq ⟨z, hz⟩)) (fun z hz ↦ congr($hr_ext_eq ⟨z, hz⟩)) hνσ hs_ae
    have hprod_le : ∀ z, Φ z ^ 2 ≤ f z * g z := fun z ↦ by
      have hrp : 0 < r_ext z + η := by linarith [(hr_ext_Icc z).1]
      have hsp : 0 < s_ext z + η := by linarith [(hs_ext_Icc z).1]
      have hsqrt_prod : Real.sqrt ((s_ext z + η) / (r_ext z + η)) *
          Real.sqrt ((r_ext z + η) / (s_ext z + η)) = 1 := by
        rw [← Real.sqrt_mul (div_pos hsp hrp).le, div_mul_div_comm,
          mul_comm (s_ext z + η) (r_ext z + η), div_self (mul_pos hrp hsp).ne', Real.sqrt_one]
      have hfg_eq : f z * g z = (Φ z + η) ^ 2 := by
        rw [hf_eq, hg_eq]
        calc (Φ z + η) * Real.sqrt ((s_ext z + η) / (r_ext z + η)) *
              ((Φ z + η) * Real.sqrt ((r_ext z + η) / (s_ext z + η)))
            = (Φ z + η) ^ 2 * (Real.sqrt ((s_ext z + η) / (r_ext z + η)) *
                Real.sqrt ((r_ext z + η) / (s_ext z + η))) := by ring
          _ = (Φ z + η) ^ 2 := by rw [hsqrt_prod, mul_one]
      rw [hfg_eq]; nlinarith [hΦ_nn z]
    refine ⟨f, g, hf_pos, hg_pos, hprod_le, ?_⟩
    have h_lhs_eq : (1 / 2 : ℝ) * (∫ z, f z ∂(μ : Measure Z)) +
        (1 / 2 : ℝ) * (∫ z, g z ∂(ν : Measure Z)) =
        ∫ z, (1 / 2 : ℝ) * (f z * r z + g z * s z) ∂σ := by
      rw [h1_int, h2_int, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hf_σ.const_mul _) (hg_σ.const_mul _)]
      simp_rw [mul_add]
    have h_hell_eq : hellingerPairing Φ (μ : Measure Z) (ν : Measure Z) =
        ∫ z, Φ z * Real.sqrt (r z * s z) ∂σ := by
      rw [hellingerPairing_def]
      refine integral_congr_ae ?_
      filter_upwards [hr_ae, hs_ae] with z hrz hsz
      change Φ z * Real.sqrt (((μ : Measure Z).rnDeriv σ z).toReal) *
        Real.sqrt (((ν : Measure Z).rnDeriv σ z).toReal) = Φ z * Real.sqrt (r z * s z)
      rw [hrz, hsz, Real.sqrt_mul (hr_mem z).1 (s z), mul_assoc]
    have hpt_all : ∀ z, (1 / 2 : ℝ) * (f z * r z + g z * s z) ≤
        Φ z * Real.sqrt (r z * s z) + ((M + 1) * Real.sqrt (3 * η) + η) +
          Fᶜ.indicator (fun _ ↦ K_bound) z := fun z ↦ by
      by_cases hzF : z ∈ F
      · rw [indicator_of_notMem (notMem_compl_iff.2 hzF), add_zero]
        have hfr := hfr_F z hzF
        have hgs : g z * s z ≤ (Φ z + η) * Real.sqrt ((r z + η) * (s z + η)) := by
          simpa [mul_comm (s z + η) (r z + η)] using hgs_F z hzF
        have hsq_le : Real.sqrt ((r z + η) * (s z + η)) ≤
            Real.sqrt (r z * s z) + Real.sqrt (3 * η) := by
          have hprod : (r z + η) * (s z + η) ≤ r z * s z + 3 * η := by
            nlinarith [(hr_mem z).2, (hs_mem z).2]
          refine (Real.sqrt_le_sqrt hprod).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
          rw [add_sq]
          nlinarith [mul_nonneg (Real.sqrt_nonneg (r z * s z)) (Real.sqrt_nonneg (3 * η)),
            Real.sq_sqrt (mul_nonneg (hr_mem z).1 (hs_mem z).1),
            Real.sq_sqrt (by positivity : 0 ≤ 3 * η)]
        have hrs_le1 : Real.sqrt (r z * s z) ≤ 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (hr_mem z).2 (hs_mem z).1).trans
            (by simpa using (hs_mem z).2))
        have hbound : (Φ z + η) * Real.sqrt ((r z + η) * (s z + η)) ≤
            Φ z * Real.sqrt (r z * s z) + ((M + 1) * Real.sqrt (3 * η) + η) := by
          calc (Φ z + η) * Real.sqrt ((r z + η) * (s z + η))
              ≤ (Φ z + η) * (Real.sqrt (r z * s z) + Real.sqrt (3 * η)) :=
                mul_le_mul_of_nonneg_left hsq_le (by linarith [hΦ_nn z])
            _ = Φ z * Real.sqrt (r z * s z) + (Φ z + η) * Real.sqrt (3 * η) +
                  η * Real.sqrt (r z * s z) := by ring
            _ ≤ Φ z * Real.sqrt (r z * s z) + (M + 1) * Real.sqrt (3 * η) + η * 1 := by
                have : Φ z + η ≤ M + 1 := by linarith [hΦM z]
                gcongr
            _ = Φ z * Real.sqrt (r z * s z) + ((M + 1) * Real.sqrt (3 * η) + η) := by ring
        linarith
      · rw [indicator_of_mem (mem_compl hzF)]
        have h1 : f z * r z ≤ K_bound :=
          (mul_le_mul (hf_le_K z) (hr_mem z).2 (hr_mem z).1 hKpos.le).trans_eq (mul_one _)
        have h2 : g z * s z ≤ K_bound :=
          (mul_le_mul (hg_le_K z) (hs_mem z).2 (hs_mem z).1 hKpos.le).trans_eq (mul_one _)
        have hG0 : 0 ≤ Φ z * Real.sqrt (r z * s z) := mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg _)
        have hC0 : 0 ≤ (M + 1) * Real.sqrt (3 * η) + η := by positivity
        linarith
    have hint_lhs : Integrable (fun z ↦ (1 / 2 : ℝ) * (f z * r z + g z * s z)) σ :=
      (hf_σ.add hg_σ).const_mul _
    have hint_G : Integrable (fun z ↦ Φ z * Real.sqrt (r z * s z)) σ := by
      refine (integrable_const M).mono'
        (Φ.continuous.measurable.mul (hr_meas.mul hs_meas).sqrt).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg _))]
      have hrs1 : Real.sqrt (r z * s z) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (hr_mem z).2 (hs_mem z).1).trans
          (by simpa using (hs_mem z).2))
      exact (mul_le_mul (hΦM z) hrs1 (Real.sqrt_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hint_ind : Integrable (Fᶜ.indicator (fun _ : Z ↦ K_bound)) σ :=
      (integrable_const K_bound).indicator hF_closed.isOpen_compl.measurableSet
    have hint_rhs : Integrable (fun z ↦ (Φ z * Real.sqrt (r z * s z) +
        ((M + 1) * Real.sqrt (3 * η) + η)) + Fᶜ.indicator (fun _ ↦ K_bound) z) σ :=
      (hint_G.add (integrable_const _)).add hint_ind
    have hint_mono : ∫ z, (1 / 2 : ℝ) * (f z * r z + g z * s z) ∂σ ≤
        (∫ z, Φ z * Real.sqrt (r z * s z) ∂σ) +
          ((M + 1) * Real.sqrt (3 * η) + η) * σ.real univ + (σ Fᶜ).toReal * K_bound := by
      calc ∫ z, (1 / 2 : ℝ) * (f z * r z + g z * s z) ∂σ
          ≤ ∫ z, (Φ z * Real.sqrt (r z * s z) + ((M + 1) * Real.sqrt (3 * η) + η)) +
              Fᶜ.indicator (fun _ ↦ K_bound) z ∂σ :=
            integral_mono hint_lhs hint_rhs (fun z ↦ by simpa [add_assoc] using hpt_all z)
        _ = (∫ z, Φ z * Real.sqrt (r z * s z) + ((M + 1) * Real.sqrt (3 * η) + η) ∂σ) +
              ∫ z, Fᶜ.indicator (fun _ ↦ K_bound) z ∂σ :=
            integral_add (hint_G.add (integrable_const _)) hint_ind
        _ = ((∫ z, Φ z * Real.sqrt (r z * s z) ∂σ) +
              ∫ _ : Z, ((M + 1) * Real.sqrt (3 * η) + η) ∂σ) +
              ∫ z, Fᶜ.indicator (fun _ ↦ K_bound) z ∂σ := by
            rw [integral_add hint_G (integrable_const _)]
        _ = (∫ z, Φ z * Real.sqrt (r z * s z) ∂σ) +
              ((M + 1) * Real.sqrt (3 * η) + η) * σ.real univ + (σ Fᶜ).toReal * K_bound := by
            rw [integral_const, smul_eq_mul,
              integral_indicator hF_closed.isOpen_compl.measurableSet, setIntegral_const,
              smul_eq_mul]
            simp only [Measure.real]; ring
    have hσF' : σ Fᶜ < ENNReal.ofReal δ := by rwa [show Fᶜ = univ \ F by ext; simp]
    have hterm2 : (σ Fᶜ).toReal * K_bound < ε / 2 := by
      calc (σ Fᶜ).toReal * K_bound < δ * K_bound :=
            mul_lt_mul_of_pos_right (ENNReal.toReal_lt_of_lt_ofReal hσF') hKpos
        _ = ε / 4 := by dsimp [δ]; field_simp [hKpos.ne']
        _ < ε / 2 := by linarith
    rw [h_lhs_eq, h_hell_eq]
    dsimp [T] at hterm1
    linarith

/-- **Weak upper semicontinuity of weighted Hellinger affinity** on compact metric Borel spaces
for continuous nonnegative weight `Φ : C(Z, ℝ)`. -/
theorem upperSemicontinuous_hellingerPairing {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (Φ : C(Z, ℝ)) (hΦ_nn : ∀ z, 0 ≤ Φ z) :
    UpperSemicontinuous (fun p : FiniteMeasure Z × FiniteMeasure Z ↦
      hellingerPairing Φ (p.1 : Measure Z) (p.2 : Measure Z)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [isOpen_iff_mem_nhds]
  rintro ⟨μ, ν⟩ hlt
  let Φb : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact Φ
  obtain ⟨f, g, hf_pos, hg_pos, hprod, hint_lt⟩ :=
    exists_boundedContinuous_hellingerPairing_lt Φb hΦ_nn μ ν (sub_pos.2 hlt)
  let U : Set (FiniteMeasure Z × FiniteMeasure Z) :=
    {p | (1 / 2 : ℝ) * (∫ z, f z ∂(p.1 : Measure Z)) +
      (1 / 2 : ℝ) * (∫ z, g z ∂(p.2 : Measure Z)) < c}
  have hcont_f : Continuous fun μ' : FiniteMeasure Z ↦ ∫ z, f z ∂(μ' : Measure Z) :=
    continuous_iff_continuousAt.2 fun _ ↦
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) f
  have hcont_g : Continuous fun ν' : FiniteMeasure Z ↦ ∫ z, g z ∂(ν' : Measure Z) :=
    continuous_iff_continuousAt.2 fun _ ↦
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) g
  have hU_open : IsOpen U := isOpen_lt
    ((continuous_const.mul (hcont_f.comp continuous_fst)).add
      (continuous_const.mul (hcont_g.comp continuous_snd))) continuous_const
  refine mem_of_superset (hU_open.mem_nhds (by
      have : hellingerPairing Φb (μ : Measure Z) (ν : Measure Z) =
          hellingerPairing Φ (μ : Measure Z) (ν : Measure Z) := rfl
      dsimp [U]; linarith)) ?_
  rintro ⟨μ', ν'⟩ hpU
  exact (hellingerPairing_le_half_add hΦ_nn (fun z ↦ (hf_pos z).le) (fun z ↦ (hg_pos z).le)
    (fun z ↦ by simpa [Φb] using hprod z)
    (BoundedContinuousFunction.integrable (μ' : Measure Z) f)
    (BoundedContinuousFunction.integrable (ν' : Measure Z) g)).trans_lt hpU

end HellingerPairing

/-! ### 3. Weak Compactness of Heterogeneous Semi-Couplings -/

section WeakCompactness

/-- **Weak compactness of heterogeneous semi-couplings**: on compact Hausdorff Borel spaces
`X` and `Y` with outer approximation by closed sets and second countable topology on either factor
(satisfied automatically by all compact metric spaces), the set of heterogeneous semi-couplings
`(γ₀, γ₁)` of finite measures `(μ, ν)` is compact in the product weak topology on
`FiniteMeasure (X × Y) × FiniteMeasure (X × Y)`. -/
theorem isCompact_isHeteroSemiCoupling {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [HasOuterApproxClosed X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [HasOuterApproxClosed Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopologyEither X Y]
    (μ : FiniteMeasure X) (ν : FiniteMeasure Y) :
    IsCompact {p : FiniteMeasure (X × Y) × FiniteMeasure (X × Y) |
      IsHeteroSemiCoupling (p.1 : Measure (X × Y)) (p.2 : Measure (X × Y))
        (μ : Measure X) (ν : Measure Y)} := by
  let C : ℝ≥0 := max μ.mass ν.mass
  have hK : IsCompact {γ : FiniteMeasure (X × Y) | γ.mass ≤ C} :=
    _root_.isCompact_setOfPred_finiteMeasure_le_of_compactSpace (X × Y) C
  let S₀ : Set (FiniteMeasure (X × Y)) := {γ | γ.map Prod.fst = μ}
  let S₁ : Set (FiniteMeasure (X × Y)) := {γ | γ.map Prod.snd = ν}
  have hS₀_sub : S₀ ⊆ {γ : FiniteMeasure (X × Y) | γ.mass ≤ C} := fun γ hγ ↦ by
    have h2 : (γ.map Prod.fst).toMeasure univ = μ.toMeasure univ := congrArg (·.toMeasure univ) hγ
    rw [FiniteMeasure.toMeasure_map,
      Measure.map_apply continuous_fst.measurable .univ, preimage_univ] at h2
    exact (congrArg ENNReal.toNNReal h2 : γ.mass = μ.mass).trans_le (le_max_left _ _)
  have hS₁_sub : S₁ ⊆ {γ : FiniteMeasure (X × Y) | γ.mass ≤ C} := fun γ hγ ↦ by
    have h2 : (γ.map Prod.snd).toMeasure univ = ν.toMeasure univ := congrArg (·.toMeasure univ) hγ
    rw [FiniteMeasure.toMeasure_map,
      Measure.map_apply continuous_snd.measurable .univ, preimage_univ] at h2
    exact (congrArg ENNReal.toNNReal h2 : γ.mass = ν.mass).trans_le (le_max_right _ _)
  have hS₀_compact : IsCompact S₀ := hK.of_isClosed_subset
    (isClosed_eq (FiniteMeasure.continuous_map continuous_fst) continuous_const) hS₀_sub
  have hS₁_compact : IsCompact S₁ := hK.of_isClosed_subset
    (isClosed_eq (FiniteMeasure.continuous_map continuous_snd) continuous_const) hS₁_sub
  have hset : {p : FiniteMeasure (X × Y) × FiniteMeasure (X × Y) |
      IsHeteroSemiCoupling (p.1 : Measure (X × Y)) (p.2 : Measure (X × Y))
        (μ : Measure X) (ν : Measure Y)} = S₀ ×ˢ S₁ := by
    ext ⟨γ₀, γ₁⟩
    simp only [Set.mem_ofPred_eq, isHeteroSemiCoupling_iff, Set.mem_prod, S₀, S₁,
      ← FiniteMeasure.toMeasure_injective.eq_iff, FiniteMeasure.toMeasure_map]
  exact hset ▸ hS₀_compact.prod hS₁_compact

end WeakCompactness

end MeasureTheory
