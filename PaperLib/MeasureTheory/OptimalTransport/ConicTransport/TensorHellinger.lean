module

public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.HeterogeneousSemiCoupling
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Tensor Product Hellinger Affinity and Weak Continuity of Product Measures

Develops the tensor-product Hellinger pairing (`MeasureTheory.prodHellingerPairing`) needed for
biquadratic conic optimal transport losses (such as Conic Gromov–Wasserstein and Conic
Co-Optimal Transport):

1. **Product Radon–Nikodym factorization and dominating-measure invariance**:
   for finite measures `μ₀, μ₁ ≪ α` on `A` and `ν₀, ν₁ ≪ β` on `B`,
   `MeasureTheory.prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁` equals both
   `MeasureTheory.hellingerPairing Φ (μ₀.prod ν₀) (μ₁.prod ν₁)` and the integral against
   `α.prod β`.
2. **Rank-one multiplicativity and finite-sum linearity**:
   `prodHellingerPairing_mul`, `prodHellingerPairing_le_mul_sqrt`, and
   `prodHellingerPairing_finset_sum`.
3. **Joint continuity of `FiniteMeasure.prod` and weak upper semicontinuity**:
   on compact metric Borel spaces, `(μ, ν) ↦ μ.prod ν` is jointly continuous in the weak
   topology (`MeasureTheory.FiniteMeasure.continuous_prod`), yielding weak upper semicontinuity
   of `MeasureTheory.prodHellingerPairing` for continuous nonnegative weights
   (`MeasureTheory.upperSemicontinuous_prodHellingerPairing`).

## Main declarations

- `MeasureTheory.prodHellingerPairing`, `MeasureTheory.prodHellingerPairing_def`,
  `MeasureTheory.prodHellingerPairing_comm`,
  `MeasureTheory.prodHellingerPairing_eq_hellingerPairing_prod`,
  `MeasureTheory.prodHellingerPairing_eq_of_ac`.
- `MeasureTheory.prodHellingerPairing_mul`, `MeasureTheory.prodHellingerPairing_const_one`,
  `MeasureTheory.prodHellingerPairing_le_mul_sqrt`,
  `MeasureTheory.prodHellingerPairing_finset_sum`.
- `MeasureTheory.FiniteMeasure.continuous_prod`,
  `MeasureTheory.upperSemicontinuous_prodHellingerPairing`.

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

/-! ### 1. Product Radon–Nikodym Factorization and `prodHellingerPairing` -/

section ProductHellinger

/-- Weighted tensor-product Hellinger affinity on `A × B`:
`∫ p, Φ p * √(dμ₀/d(μ₀+μ₁) p.1 * dν₀/d(ν₀+ν₁) p.2) * √(dμ₁/d(μ₀+μ₁) p.1 * dν₁/d(ν₀+ν₁) p.2)`
integrated against `(μ₀ + μ₁).prod (ν₀ + ν₁)`. -/
@[expose]
def prodHellingerPairing {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (Φ : A × B → ℝ) (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B) : ℝ :=
  ∫ p : A × B,
    Φ p *
      (Real.sqrt (μ₀.rnDeriv (μ₀ + μ₁) p.1).toReal *
        Real.sqrt (ν₀.rnDeriv (ν₀ + ν₁) p.2).toReal) *
      (Real.sqrt (μ₁.rnDeriv (μ₀ + μ₁) p.1).toReal *
        Real.sqrt (ν₁.rnDeriv (ν₀ + ν₁) p.2).toReal) ∂((μ₀ + μ₁).prod (ν₀ + ν₁))

/-- Definitional unfolding of `MeasureTheory.prodHellingerPairing`. -/
theorem prodHellingerPairing_def {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (Φ : A × B → ℝ) (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B) :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ =
      ∫ p : A × B,
        Φ p *
          (Real.sqrt (μ₀.rnDeriv (μ₀ + μ₁) p.1).toReal *
            Real.sqrt (ν₀.rnDeriv (ν₀ + ν₁) p.2).toReal) *
          (Real.sqrt (μ₁.rnDeriv (μ₀ + μ₁) p.1).toReal *
            Real.sqrt (ν₁.rnDeriv (ν₀ + ν₁) p.2).toReal) ∂((μ₀ + μ₁).prod (ν₀ + ν₁)) :=
  rfl

/-- `prodHellingerPairing` is nonnegative whenever `Φ ≥ 0`. -/
theorem prodHellingerPairing_nonneg {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ_nn : ∀ p, 0 ≤ Φ p) (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B) :
    0 ≤ prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ :=
  integral_nonneg fun p ↦
    mul_nonneg
      (mul_nonneg (hΦ_nn p) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma rnDeriv_prod_ae_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ σA : Measure A} {ν σB : Measure B}
    [IsFiniteMeasure μ] [IsFiniteMeasure σA] [IsFiniteMeasure ν] [IsFiniteMeasure σB]
    (hμ : μ ≪ σA) (hν : ν ≪ σB) :
    (μ.prod ν).rnDeriv (σA.prod σB) =ᵐ[σA.prod σB]
      fun p ↦ μ.rnDeriv σA p.1 * ν.rnDeriv σB p.2 := by
  let f : A × B → ℝ≥0∞ := fun p ↦ μ.rnDeriv σA p.1 * ν.rnDeriv σB p.2
  have hf_meas : Measurable f :=
    ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
  have hwith : μ.prod ν = (σA.prod σB).withDensity f := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.prod_prod, withDensity_apply _ (hs.prod ht),
      setLIntegral_prod f hf_meas.aemeasurable]
    have hinner : ∀ a, ∫⁻ b in t, f (a, b) ∂σB = μ.rnDeriv σA a * ν t := fun a ↦ by
      dsimp only [f]
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        Measure.setLIntegral_rnDeriv hν]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (Measure.measurable_rnDeriv _ _),
      Measure.setLIntegral_rnDeriv hμ]
  rw [hwith]
  exact Measure.rnDeriv_withDensity (σA.prod σB) hf_meas

/-- `prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁` equals `hellingerPairing Φ (μ₀.prod ν₀) (μ₁.prod ν₁)`. -/
theorem prodHellingerPairing_eq_hellingerPairing_prod
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ =
      hellingerPairing Φ (μ₀.prod ν₀) (μ₁.prod ν₁) := by
  set σA := μ₀ + μ₁
  set σB := ν₀ + ν₁
  have hμ₀ : μ₀ ≪ σA := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hμ₁ : μ₁ ≪ σA := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hν₀ : ν₀ ≪ σB := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hν₁ : ν₁ ≪ σB := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hp₀ : μ₀.prod ν₀ ≪ σA.prod σB := hμ₀.prod hν₀
  have hp₁ : μ₁.prod ν₁ ≪ σA.prod σB := hμ₁.prod hν₁
  rw [hellingerPairing_eq_of_ac hΦ_meas hΦ_nn hp₀ hp₁, prodHellingerPairing_def]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_prod_ae_eq hμ₀ hν₀, rnDeriv_prod_ae_eq hμ₁ hν₁] with p h0 h1
  have h0' : (μ₀.prod ν₀).rnDeriv (σA.prod σB) p = μ₀.rnDeriv σA p.1 * ν₀.rnDeriv σB p.2 := h0
  have h1' : (μ₁.prod ν₁).rnDeriv (σA.prod σB) p = μ₁.rnDeriv σA p.1 * ν₁.rnDeriv σB p.2 := h1
  rw [h0', h1', ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]

/-- **Dominating-measure invariance of `prodHellingerPairing`**: whenever `μ₀, μ₁ ≪ α` and
`ν₀, ν₁ ≪ β` are finite measures and `Φ ≥ 0` is measurable, `prodHellingerPairing` can be
computed against `α.prod β`. -/
theorem prodHellingerPairing_eq_of_ac
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {μ₀ μ₁ α : Measure A} {ν₀ ν₁ β : Measure B}
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure α]
    [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] [IsFiniteMeasure β]
    (hμ₀ : μ₀ ≪ α) (hμ₁ : μ₁ ≪ α) (hν₀ : ν₀ ≪ β) (hν₁ : ν₁ ≪ β) :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ =
      ∫ p : A × B,
        Φ p *
          (Real.sqrt (μ₀.rnDeriv α p.1).toReal * Real.sqrt (ν₀.rnDeriv β p.2).toReal) *
          (Real.sqrt (μ₁.rnDeriv α p.1).toReal *
            Real.sqrt (ν₁.rnDeriv β p.2).toReal) ∂(α.prod β) := by
  rw [prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas hΦ_nn,
    hellingerPairing_eq_of_ac hΦ_meas hΦ_nn (hμ₀.prod hν₀) (hμ₁.prod hν₁)]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_prod_ae_eq hμ₀ hν₀, rnDeriv_prod_ae_eq hμ₁ hν₁] with p h0 h1
  have h0' : (μ₀.prod ν₀).rnDeriv (α.prod β) p = μ₀.rnDeriv α p.1 * ν₀.rnDeriv β p.2 := h0
  have h1' : (μ₁.prod ν₁).rnDeriv (α.prod β) p = μ₁.rnDeriv α p.1 * ν₁.rnDeriv β p.2 := h1
  rw [h0', h1', ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]

/-- Integrability of the `prodHellingerPairing` integrand whenever `Φ` is bounded and measurable. -/
theorem integrable_prodHellinger_integrand
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ_meas : Measurable Φ) {M : ℝ} (hΦ_bdd : ∀ p, |Φ p| ≤ M)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    Integrable (fun p : A × B ↦
      Φ p *
        (Real.sqrt (μ₀.rnDeriv (μ₀ + μ₁) p.1).toReal *
          Real.sqrt (ν₀.rnDeriv (ν₀ + ν₁) p.2).toReal) *
        (Real.sqrt (μ₁.rnDeriv (μ₀ + μ₁) p.1).toReal *
          Real.sqrt (ν₁.rnDeriv (ν₀ + ν₁) p.2).toReal)) ((μ₀ + μ₁).prod (ν₀ + ν₁)) := by
  set σA := μ₀ + μ₁
  set σB := ν₀ + ν₁
  have hμ₀ : μ₀ ≪ σA := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hμ₁ : μ₁ ≪ σA := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hν₀ : ν₀ ≪ σB := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hν₁ : ν₁ ≪ σB := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hint := integrable_hellinger_integrand hΦ_meas hΦ_bdd
    (μ₀.prod ν₀) (μ₁.prod ν₁) (σA.prod σB)
  refine hint.congr ?_
  filter_upwards [rnDeriv_prod_ae_eq hμ₀ hν₀, rnDeriv_prod_ae_eq hμ₁ hν₁] with p h0 h1
  have h0' : (μ₀.prod ν₀).rnDeriv (σA.prod σB) p = μ₀.rnDeriv σA p.1 * ν₀.rnDeriv σB p.2 := h0
  have h1' : (μ₁.prod ν₁).rnDeriv (σA.prod σB) p = μ₁.rnDeriv σA p.1 * ν₁.rnDeriv σB p.2 := h1
  rw [h0', h1', ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]

/-- Monotonicity of `prodHellingerPairing` in `Φ` for nonnegative bounded measurable weights. -/
theorem prodHellingerPairing_mono {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ Ψ : A × B → ℝ} (hΦ_meas : Measurable Φ) (hΨ_meas : Measurable Ψ)
    {M : ℝ} (hΦ_bdd : ∀ p, |Φ p| ≤ M) (hΨ_bdd : ∀ p, |Ψ p| ≤ M)
    (hΦΨ : ∀ p, Φ p ≤ Ψ p)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ ≤ prodHellingerPairing Ψ μ₀ μ₁ ν₀ ν₁ := by
  refine integral_mono
    (integrable_prodHellinger_integrand hΦ_meas hΦ_bdd μ₀ μ₁ ν₀ ν₁)
    (integrable_prodHellinger_integrand hΨ_meas hΨ_bdd μ₀ μ₁ ν₀ ν₁) fun p ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hΦΨ p) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Rank-one factorization: `prodHellingerPairing (fun p ↦ u p.1 * v p.2) μ₀ μ₁ ν₀ ν₁` equals
`hellingerPairing u μ₀ μ₁ * hellingerPairing v ν₀ ν₁`. -/
theorem prodHellingerPairing_mul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (u : A → ℝ) (v : B → ℝ)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing (fun p ↦ u p.1 * v p.2) μ₀ μ₁ ν₀ ν₁ =
      hellingerPairing u μ₀ μ₁ * hellingerPairing v ν₀ ν₁ := by
  rw [prodHellingerPairing_def, hellingerPairing_def, hellingerPairing_def, ← integral_prod_mul]
  congr 1 with ⟨a, b⟩
  ring

/-- Symmetry of `MeasureTheory.prodHellingerPairing` under simultaneous swap of `(μ₀, μ₁)` and
`(ν₀, ν₁)`. -/
theorem prodHellingerPairing_comm {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (Φ : A × B → ℝ) (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B) :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ = prodHellingerPairing Φ μ₁ μ₀ ν₁ ν₀ := by
  simp only [prodHellingerPairing_def, add_comm μ₀ μ₁, add_comm ν₀ ν₁]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Unweighted product Hellinger affinity factors as the product of the marginal Hellinger
affinities. -/
theorem prodHellingerPairing_const_one {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing (fun _ ↦ (1 : ℝ)) μ₀ μ₁ ν₀ ν₁ =
      hellingerPairing (fun _ ↦ 1) μ₀ μ₁ * hellingerPairing (fun _ ↦ 1) ν₀ ν₁ := by
  simpa using prodHellingerPairing_mul (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) μ₀ μ₁ ν₀ ν₁

/-- Rank-one domination upper bound: if `0 ≤ Φ (a, b) ≤ u a * v b` for bounded measurable `u, v`,
then `prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ ≤ hellingerPairing u μ₀ μ₁ * hellingerPairing v ν₀ ν₁`. -/
theorem prodHellingerPairing_le_mul_sqrt
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} {u : A → ℝ} {v : B → ℝ}
    (hΦ_meas : Measurable Φ) (hu_meas : Measurable u) (hv_meas : Measurable v)
    {Mu Mv : ℝ} (hu_bdd : ∀ a, |u a| ≤ Mu) (hv_bdd : ∀ b, |v b| ≤ Mv)
    (hΦ_nn : ∀ p, 0 ≤ Φ p) (hΦ_le : ∀ a b, Φ (a, b) ≤ u a * v b)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ ≤
      hellingerPairing u μ₀ μ₁ * hellingerPairing v ν₀ ν₁ := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · have hE : IsEmpty (A × B) := ⟨fun p ↦ hA.false p.1⟩
    simp [prodHellingerPairing_def, hellingerPairing_def, integral_of_isEmpty]
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have hE : IsEmpty (A × B) := ⟨fun p ↦ hB.false p.2⟩
    simp [prodHellingerPairing_def, hellingerPairing_def, integral_of_isEmpty]
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans (hu_bdd a₀)
  have hMv : 0 ≤ Mv := (abs_nonneg _).trans (hv_bdd b₀)
  have huv_bdd : ∀ p : A × B, |u p.1 * v p.2| ≤ Mu * Mv := fun ⟨a, b⟩ ↦ by
    rw [abs_mul]
    exact mul_le_mul (hu_bdd a) (hv_bdd b) (abs_nonneg _) hMu
  have hΦ_bdd : ∀ p : A × B, |Φ p| ≤ Mu * Mv := fun ⟨a, b⟩ ↦ by
    rw [abs_of_nonneg (hΦ_nn (a, b))]
    exact (hΦ_le a b).trans ((le_abs_self _).trans (huv_bdd (a, b)))
  have hmono := prodHellingerPairing_mono hΦ_meas
    ((hu_meas.comp measurable_fst).mul (hv_meas.comp measurable_snd))
    hΦ_bdd huv_bdd (fun ⟨a, b⟩ ↦ hΦ_le a b) μ₀ μ₁ ν₀ ν₁
  exact hmono.trans_eq (prodHellingerPairing_mul u v μ₀ μ₁ ν₀ ν₁)

/-- Finite additivity of `prodHellingerPairing` in the weight function. -/
theorem prodHellingerPairing_finset_sum
    {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (s : Finset ι) (Φ : ι → A × B → ℝ)
    (hΦ_meas : ∀ i ∈ s, Measurable (Φ i))
    (hΦ_bdd : ∀ i ∈ s, ∃ M, ∀ p, |Φ i p| ≤ M)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing (fun p ↦ ∑ i ∈ s, Φ i p) μ₀ μ₁ ν₀ ν₁ =
      ∑ i ∈ s, prodHellingerPairing (Φ i) μ₀ μ₁ ν₀ ν₁ := by
  simp only [prodHellingerPairing_def, Finset.sum_mul]
  refine integral_finsetSum s fun i hi ↦ ?_
  obtain ⟨M, hM⟩ := hΦ_bdd i hi
  exact integrable_prodHellinger_integrand (hΦ_meas i hi) hM μ₀ μ₁ ν₀ ν₁

end ProductHellinger

/-! ### 2. Weak Continuity of `FiniteMeasure.prod` and Weak USC of `prodHellingerPairing` -/

section WeakUSC

/-- **Joint weak continuity of binary product of finite measures** on compact metric Borel
spaces. -/
theorem FiniteMeasure.continuous_prod
    {A B : Type*} [PseudoMetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [PseudoMetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] :
    Continuous (fun p : FiniteMeasure A × FiniteMeasure B ↦ p.1.prod p.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨μ, ν⟩ ↦ ?_
  rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases isEmpty_or_nonempty A with hA | _
  · have hE : IsEmpty (A × B) := ⟨fun p ↦ hA.false p.1⟩
    simp [integral_of_isEmpty, hε]
  rcases isEmpty_or_nonempty B with hB | _
  · have hE : IsEmpty (A × B) := ⟨fun p ↦ hB.false p.2⟩
    simp [integral_of_isEmpty, hε]
  have hcont_g0 : Continuous fun a : A ↦ ∫ b, f (a, b) ∂(ν : Measure B) :=
    continuous_of_dominated
      (fun a ↦ (f.continuous.comp (Continuous.prodMk_right a)).measurable.aestronglyMeasurable)
      (fun a ↦ Eventually.of_forall fun b ↦ BoundedContinuousFunction.norm_coe_le_norm f (a, b))
      (integrable_const ‖f‖)
      (Eventually.of_forall fun b ↦ f.continuous.comp (Continuous.prodMk_left b))
  let g₀ : A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hcont_g0⟩
  set δ : ℝ := ε / (6 * ((μ : Measure A).real univ + 1) * ((ν : Measure B).real univ + 1))
  have hδpos : 0 < δ := by
    have h1 : 0 < (μ : Measure A).real univ + 1 := by positivity
    have h2 : 0 < (ν : Measure B).real univ + 1 := by positivity
    positivity
  obtain ⟨r, hrpos, hr⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) δ hδpos
  have hcov : (univ : Set A) ⊆ ⋃ a : A, Metric.ball a r := fun a _ ↦
    mem_iUnion.2 ⟨a, Metric.mem_ball_self hrpos⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a : A ↦ Metric.ball a r) (fun a ↦ Metric.isOpen_ball) hcov
  let U : Set (FiniteMeasure A) :=
    {μ' | (μ' : Measure A).real univ < (μ : Measure A).real univ + 1 ∧
      |∫ a, g₀ a ∂(μ' : Measure A) - ∫ a, g₀ a ∂(μ : Measure A)| < ε / 3}
  let V : Set (FiniteMeasure B) :=
    {ν' | (ν' : Measure B).real univ < (ν : Measure B).real univ + 1 ∧
      ∀ a ∈ s, |∫ b, f (a, b) ∂(ν' : Measure B) - ∫ b, f (a, b) ∂(ν : Measure B)| < δ}
  have hcont_massA : Continuous fun μ' : FiniteMeasure A ↦ (μ' : Measure A).real univ := by
    simpa [Measure.real, integral_const, smul_eq_mul, mul_one] using
      continuous_iff_continuousAt.2 fun μ' ↦
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id)
          (BoundedContinuousFunction.const A (1 : ℝ))
  have hcont_massB : Continuous fun ν' : FiniteMeasure B ↦ (ν' : Measure B).real univ := by
    simpa [Measure.real, integral_const, smul_eq_mul, mul_one] using
      continuous_iff_continuousAt.2 fun ν' ↦
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id)
          (BoundedContinuousFunction.const B (1 : ℝ))
  have hcont_g0_int : Continuous fun μ' : FiniteMeasure A ↦ ∫ a, g₀ a ∂(μ' : Measure A) :=
    continuous_iff_continuousAt.2 fun μ' ↦
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) g₀
  have hU_open : IsOpen U :=
    (isOpen_lt hcont_massA continuous_const).inter
      (isOpen_lt (hcont_g0_int.sub continuous_const).abs continuous_const)
  have hV_open : IsOpen V := by
    simp only [V, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt hcont_massB continuous_const).inter ?_
    refine isOpen_biInter_finset fun a _ ↦ ?_
    let fa : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun b ↦ f (a, b), f.continuous.comp (Continuous.prodMk_right a)⟩
    have hcont_fa : Continuous fun ν' : FiniteMeasure B ↦ ∫ b, f (a, b) ∂(ν' : Measure B) :=
      continuous_iff_continuousAt.2 fun ν' ↦
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) fa
    exact isOpen_lt (hcont_fa.sub continuous_const).abs continuous_const
  have hU_mem : μ ∈ U := ⟨by linarith, by simpa using div_pos hε three_pos⟩
  have hV_mem : ν ∈ V := ⟨by linarith, fun a _ ↦ by simpa using hδpos⟩
  refine eventually_of_mem ((hU_open.prod hV_open).mem_nhds ⟨hU_mem, hV_mem⟩) ?_
  rintro ⟨μ', ν'⟩ ⟨⟨hμ'mass, hμ'int⟩, ⟨hν'mass, hν'int⟩⟩
  rw [Real.dist_eq]
  have hint_prod' :
      ∫ z, f z ∂((μ'.prod ν' : FiniteMeasure (A × B)) : Measure (A × B)) =
        ∫ a, (∫ b, f (a, b) ∂(ν' : Measure B)) ∂(μ' : Measure A) := by
    rw [FiniteMeasure.toMeasure_prod,
      integral_prod f (BoundedContinuousFunction.integrable _ f)]
  have hint_prod :
      ∫ z, f z ∂((μ.prod ν : FiniteMeasure (A × B)) : Measure (A × B)) =
        ∫ a, g₀ a ∂(μ : Measure A) := by
    rw [FiniteMeasure.toMeasure_prod,
      integral_prod f (BoundedContinuousFunction.integrable _ f)]
    rfl
  have hinner_diff : ∀ a : A,
      |(∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a| ≤
        δ * ((ν' : Measure B).real univ + 1 + (ν : Measure B).real univ) := fun a ↦ by
    have ha_cov : a ∈ ⋃ x ∈ s, Metric.ball x r := hs (mem_univ a)
    rcases mem_iUnion₂.1 ha_cov with ⟨aᵢ, haᵢs, ha_ball⟩
    have hclose : ∀ b : B, |f (a, b) - f (aᵢ, b)| ≤ δ := fun b ↦ by
      rw [← Real.dist_eq]
      have hdist : dist (a, b) (aᵢ, b) < r := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.1 ha_ball, by simpa using hrpos⟩
      exact (hr hdist).le
    have h1 : |∫ b, f (a, b) - f (aᵢ, b) ∂(ν' : Measure B)| ≤
        δ * (ν' : Measure B).real univ := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ b, f (a, b) - f (aᵢ, b) ∂(ν' : Measure B)‖
          ≤ ∫ b, ‖f (a, b) - f (aᵢ, b)‖ ∂(ν' : Measure B) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : B, δ ∂(ν' : Measure B) := by
            refine integral_mono
              ((BoundedContinuousFunction.integrable _
                (BoundedContinuousFunction.mkOfCompact ⟨_,
                  (f.continuous.comp (Continuous.prodMk_right a)).sub
                    (f.continuous.comp (Continuous.prodMk_right aᵢ))⟩)).norm)
              (integrable_const δ) (fun b ↦ ?_)
            rw [Real.norm_eq_abs]
            exact hclose b
        _ = δ * (ν' : Measure B).real univ := by
            rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    have h2 : |∫ b, f (aᵢ, b) - f (a, b) ∂(ν : Measure B)| ≤
        δ * (ν : Measure B).real univ := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ b, f (aᵢ, b) - f (a, b) ∂(ν : Measure B)‖
          ≤ ∫ b, ‖f (aᵢ, b) - f (a, b)‖ ∂(ν : Measure B) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : B, δ ∂(ν : Measure B) := by
            refine integral_mono
              ((BoundedContinuousFunction.integrable _
                (BoundedContinuousFunction.mkOfCompact ⟨_,
                  (f.continuous.comp (Continuous.prodMk_right aᵢ)).sub
                    (f.continuous.comp (Continuous.prodMk_right a))⟩)).norm)
              (integrable_const δ) (fun b ↦ ?_)
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact hclose b
        _ = δ * (ν : Measure B).real univ := by
            rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    have h3 : |∫ b, f (aᵢ, b) ∂(ν' : Measure B) - ∫ b, f (aᵢ, b) ∂(ν : Measure B)| ≤ δ :=
      (hν'int aᵢ haᵢs).le
    have hfa_int' : Integrable (fun b ↦ f (a, b)) (ν' : Measure B) :=
      BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun b ↦ f (a, b), f.continuous.comp (Continuous.prodMk_right a)⟩)
    have hfai_int' : Integrable (fun b ↦ f (aᵢ, b)) (ν' : Measure B) :=
      BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun b ↦ f (aᵢ, b), f.continuous.comp (Continuous.prodMk_right aᵢ)⟩)
    have hfa_int : Integrable (fun b ↦ f (a, b)) (ν : Measure B) :=
      BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun b ↦ f (a, b), f.continuous.comp (Continuous.prodMk_right a)⟩)
    have hfai_int : Integrable (fun b ↦ f (aᵢ, b)) (ν : Measure B) :=
      BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun b ↦ f (aᵢ, b), f.continuous.comp (Continuous.prodMk_right aᵢ)⟩)
    have hsplit :
        (∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a =
          (∫ b, f (a, b) - f (aᵢ, b) ∂(ν' : Measure B)) +
            ((∫ b, f (aᵢ, b) ∂(ν' : Measure B)) - ∫ b, f (aᵢ, b) ∂(ν : Measure B)) +
            (∫ b, f (aᵢ, b) - f (a, b) ∂(ν : Measure B)) := by
      change (∫ b, f (a, b) ∂(ν' : Measure B)) - (∫ b, f (a, b) ∂(ν : Measure B)) = _
      rw [integral_sub hfa_int' hfai_int', integral_sub hfai_int hfa_int]
      ring
    rw [hsplit]
    calc |(∫ b, f (a, b) - f (aᵢ, b) ∂(ν' : Measure B)) +
            ((∫ b, f (aᵢ, b) ∂(ν' : Measure B)) - ∫ b, f (aᵢ, b) ∂(ν : Measure B)) +
            (∫ b, f (aᵢ, b) - f (a, b) ∂(ν : Measure B))|
        ≤ |(∫ b, f (a, b) - f (aᵢ, b) ∂(ν' : Measure B)) +
            ((∫ b, f (aᵢ, b) ∂(ν' : Measure B)) - ∫ b, f (aᵢ, b) ∂(ν : Measure B))| +
            |∫ b, f (aᵢ, b) - f (a, b) ∂(ν : Measure B)| := abs_add_le _ _
      _ ≤ (|∫ b, f (a, b) - f (aᵢ, b) ∂(ν' : Measure B)| +
            |∫ b, f (aᵢ, b) ∂(ν' : Measure B) - ∫ b, f (aᵢ, b) ∂(ν : Measure B)|) +
            |∫ b, f (aᵢ, b) - f (a, b) ∂(ν : Measure B)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (δ * (ν' : Measure B).real univ + δ) + δ * (ν : Measure B).real univ := by gcongr
      _ = δ * ((ν' : Measure B).real univ + 1 + (ν : Measure B).real univ) := by ring
  have hint_g0' : Integrable (fun a ↦ ∫ b, f (a, b) ∂(ν' : Measure B)) (μ' : Measure A) :=
    (BoundedContinuousFunction.integrable _ f).integral_prod_left
  have hint_g0_μ' : Integrable g₀ (μ' : Measure A) :=
    BoundedContinuousFunction.integrable _ g₀
  have houter :
      |∫ a, (∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a ∂(μ' : Measure A)| ≤
        δ * ((ν' : Measure B).real univ + 1 + (ν : Measure B).real univ) *
          (μ' : Measure A).real univ := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ a, (∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a ∂(μ' : Measure A)‖
        ≤ ∫ a, ‖(∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a‖ ∂(μ' : Measure A) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : A, δ * ((ν' : Measure B).real univ + 1 + (ν : Measure B).real univ)
            ∂(μ' : Measure A) := by
          refine integral_mono (hint_g0'.sub hint_g0_μ').norm (integrable_const _) fun a ↦ ?_
          rw [Real.norm_eq_abs]
          exact hinner_diff a
      _ = δ * ((ν' : Measure B).real univ + 1 + (ν : Measure B).real univ) *
            (μ' : Measure A).real univ := by
          rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
  have hbound1 :
      δ * ((ν' : Measure B).real univ + 1 + (ν : Measure B).real univ) *
        (μ' : Measure A).real univ ≤ ε / 2 := by
    have hnu : (ν' : Measure B).real univ + 1 + (ν : Measure B).real univ ≤
        2 * ((ν : Measure B).real univ + 1) := by linarith
    have hmu : (μ' : Measure A).real univ ≤ (μ : Measure A).real univ + 1 := hμ'mass.le
    calc δ * ((ν' : Measure B).real univ + 1 + (ν : Measure B).real univ) *
          (μ' : Measure A).real univ
        ≤ δ * (2 * ((ν : Measure B).real univ + 1)) * ((μ : Measure A).real univ + 1) := by
          gcongr
      _ = ε / 3 := by
          dsimp [δ]
          have h1 : ((μ : Measure A).real univ + 1) ≠ 0 := by positivity
          have h2 : ((ν : Measure B).real univ + 1) ≠ 0 := by positivity
          field_simp [h1, h2]
          ring
      _ ≤ ε / 2 := by linarith
  have hsplit_top :
      (∫ a, (∫ b, f (a, b) ∂(ν' : Measure B)) ∂(μ' : Measure A)) -
          ∫ a, g₀ a ∂(μ : Measure A) =
        (∫ a, (∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a ∂(μ' : Measure A)) +
          ((∫ a, g₀ a ∂(μ' : Measure A)) - ∫ a, g₀ a ∂(μ : Measure A)) := by
    rw [integral_sub hint_g0' hint_g0_μ']
    ring
  rw [hint_prod', hint_prod, hsplit_top]
  calc |(∫ a, (∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a ∂(μ' : Measure A)) +
          ((∫ a, g₀ a ∂(μ' : Measure A)) - ∫ a, g₀ a ∂(μ : Measure A))|
      ≤ |∫ a, (∫ b, f (a, b) ∂(ν' : Measure B)) - g₀ a ∂(μ' : Measure A)| +
          |∫ a, g₀ a ∂(μ' : Measure A) - ∫ a, g₀ a ∂(μ : Measure A)| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 3 := by gcongr; exact houter.trans hbound1
    _ < ε := by linarith

/-- **Weak upper semicontinuity of weighted product Hellinger affinity** on compact metric
Borel spaces for continuous nonnegative weight `Φ : C(A × B, ℝ)`. -/
theorem upperSemicontinuous_prodHellingerPairing
    {A B : Type*} [PseudoMetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [PseudoMetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (Φ : C(A × B, ℝ)) (hΦ_nn : ∀ p, 0 ≤ Φ p) :
    UpperSemicontinuous (fun q : (FiniteMeasure A × FiniteMeasure A) ×
        (FiniteMeasure B × FiniteMeasure B) ↦
      prodHellingerPairing Φ (q.1.1 : Measure A) (q.1.2 : Measure A)
        (q.2.1 : Measure B) (q.2.2 : Measure B)) := by
  let mapProd :
      (FiniteMeasure A × FiniteMeasure A) × (FiniteMeasure B × FiniteMeasure B) →
        FiniteMeasure (A × B) × FiniteMeasure (A × B) :=
    fun q ↦ (q.1.1.prod q.2.1, q.1.2.prod q.2.2)
  have hcont_map : Continuous mapProd :=
    (FiniteMeasure.continuous_prod.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (FiniteMeasure.continuous_prod.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have husc : UpperSemicontinuous
      (fun p : FiniteMeasure (A × B) × FiniteMeasure (A × B) ↦
        hellingerPairing Φ (p.1 : Measure (A × B)) (p.2 : Measure (A × B))) :=
    upperSemicontinuous_hellingerPairing Φ hΦ_nn
  have heq :
      (fun q : (FiniteMeasure A × FiniteMeasure A) × (FiniteMeasure B × FiniteMeasure B) ↦
        prodHellingerPairing Φ (q.1.1 : Measure A) (q.1.2 : Measure A)
          (q.2.1 : Measure B) (q.2.2 : Measure B)) =
      (fun p : FiniteMeasure (A × B) × FiniteMeasure (A × B) ↦
        hellingerPairing Φ (p.1 : Measure (A × B)) (p.2 : Measure (A × B))) ∘ mapProd := by
    ext ⟨⟨μ₀, μ₁⟩, ⟨ν₀, ν₁⟩⟩
    exact prodHellingerPairing_eq_hellingerPairing_prod
      Φ.continuous.measurable hΦ_nn _ _ _ _
  rw [heq, upperSemicontinuous_iff_isOpen_preimage]
  intro c
  exact (upperSemicontinuous_iff_isOpen_preimage.1 husc c).preimage hcont_map

end WeakUSC

end MeasureTheory
