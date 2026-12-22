module

public import PaperLib.MeasureTheory.Measure.RadonDecomposition
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Locally Compact Signed and Complex Riesz–Markov–Kakutani Representation

Establishes the density of compactly supported continuous functions `C_c(X, ℝ)` in `C₀(X, ℝ)`
and proves the signed and complex Riesz–Markov–Kakutani representation theorems on every locally
compact Hausdorff Borel space `X`:

1. **Density of `C_c(X, ℝ)` in `C₀(X, ℝ)`**: the canonical linear inclusion
   `ZeroAtInftyContinuousMap.ofCompactlySupported : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ)` preserves
   supremum norms and has dense range on locally compact Hausdorff spaces.
2. **Locally compact signed Riesz–Markov–Kakutani**: every `φ : StrongDual ℝ C₀(X, ℝ)` is
   uniquely represented by a finite signed Borel measure `μ : SignedMeasure X` whose Jordan parts
   are regular, via `SignedMeasure.toC0DualCLM μ = φ`, with `‖φ‖ = μ.radonNorm` and a linear
   isometry equivalence `VectorMeasure.regularSubmodule X ℝ ≃ₗᵢ[ℝ] StrongDual ℝ C₀(X, ℝ)`.
3. **Locally compact complex Riesz–Markov–Kakutani**: defines the real-tested pairing
   `ComplexMeasure.toC0DualCLM : ComplexMeasure X →ₗ[ℝ] (C₀(X, ℝ) →L[ℝ] ℂ)` and the
   complex-tested pairing `ComplexMeasure.toC0ComplexDualCLM : ComplexMeasure X →ₗ[ℂ]
   StrongDual ℂ C₀(X, ℂ)`, proves unique representation by complex Borel measures of regular
   variation in both settings, and establishes the linear isometry equivalence
   `VectorMeasure.regularSubmodule X ℂ ≃ₗᵢ[ℂ] StrongDual ℂ C₀(X, ℂ)`.
4. **Concrete witnesses on `ℝ`**: Dirac representations and distinctness, non-surjectivity of
   `C_c(ℝ, ℝ) ↪ C₀(ℝ, ℝ)`, and strict norm contraction on `C₀(ℝ, ℝ) →L[ℝ] ℂ`.

## Main declarations

- `ZeroAtInftyContinuousMap.ofCompactlySupported`,
  `ZeroAtInftyContinuousMap.ofCompactlySupported_apply`,
  `ZeroAtInftyContinuousMap.norm_ofCompactlySupported_le`,
  `ZeroAtInftyContinuousMap.norm_ofCompactlySupported_eq`,
  `ZeroAtInftyContinuousMap.exists_compactlySupported_norm_sub_lt`,
  `ZeroAtInftyContinuousMap.denseRange_ofCompactlySupported`.
- `MeasureTheory.SignedMeasure.variation_regular_iff_jordanParts_regular`,
  `MeasureTheory.SignedMeasure.existsUnique_regular_toC0DualCLM_eq`,
  `MeasureTheory.SignedMeasure.exists_regular_toC0DualCLM_eq_and_norm`,
  `MeasureTheory.SignedMeasure.radonNorm_eq_norm_of_toC0DualCLM_eq`,
  `MeasureTheory.SignedMeasure.nonneg_iff_toC0DualCLM_nonneg`,
  `MeasureTheory.signedRieszC0Equiv`.
- `MeasureTheory.ComplexMeasure.toC0DualCLM`,
  `MeasureTheory.ComplexMeasure.toC0DualCLM_apply`,
  `MeasureTheory.ComplexMeasure.re_toC0DualCLM_apply`,
  `MeasureTheory.ComplexMeasure.im_toC0DualCLM_apply`,
  `MeasureTheory.ComplexMeasure.variation_regular_iff_re_im_regular`,
  `MeasureTheory.ComplexMeasure.variation_regular_iff_jordanParts_regular`,
  `MeasureTheory.ComplexMeasure.toC0DualCLM_injective`,
  `MeasureTheory.ComplexMeasure.existsUnique_regular_toC0DualCLM_eq`,
  `MeasureTheory.ComplexMeasure.toC0ComplexDualCLM`,
  `MeasureTheory.ComplexMeasure.norm_toC0ComplexDualCLM`,
  `MeasureTheory.ComplexMeasure.existsUnique_regular_toC0ComplexDualCLM_eq`,
  `MeasureTheory.complexRieszC0Equiv`.
- `MeasureTheory.exists_regular_signed_dirac_c0_witness`,
  `MeasureTheory.exists_regular_complex_dirac_c0_witness`,
  `ZeroAtInftyContinuousMap.not_surjective_ofCompactlySupported_real`,
  `MeasureTheory.norm_toC0DualCLM_lt_variation_dirac_sum_real`.

## References

* José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, *On the
  Uniqueness of the Norton-Sullivan Quasiconformal extension*, arXiv:2409.19805 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported ZeroAtInfty

/-! ### 1. Embedding and density of `C_c(X, ℝ)` in `C₀(X, ℝ)` -/

namespace ZeroAtInftyContinuousMap

section Inclusion

variable {X : Type*} [TopologicalSpace X]

/-- Canonical `ℝ`-linear embedding `C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ)`. -/
def ofCompactlySupported : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ) where
  toFun f := ⟨f.toContinuousMap, f.hasCompactSupport.is_zero_at_infty⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.ofCompactlySupported`. -/
theorem ofCompactlySupported_def (f : C_c(X, ℝ)) :
    ofCompactlySupported f = ⟨f.toContinuousMap, f.hasCompactSupport.is_zero_at_infty⟩ :=
  rfl

/-- Pointwise evaluation of `ofCompactlySupported f` agrees with `f`. -/
@[simp, grind =]
theorem ofCompactlySupported_apply (f : C_c(X, ℝ)) (x : X) :
    ofCompactlySupported f x = f x :=
  rfl

/-- The inclusion `ofCompactlySupported : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ)` is injective. -/
theorem ofCompactlySupported_injective :
    Function.Injective (ofCompactlySupported (X := X)) :=
  fun _ _ h ↦ CompactlySupportedContinuousMap.ext fun x ↦ DFunLike.congr_fun h x

/-- The `C₀(X, ℝ)` supremum norm of `ofCompactlySupported f` equals
`‖f.toBoundedContinuousFunction‖`. -/
theorem norm_ofCompactlySupported_eq (f : C_c(X, ℝ)) :
    ‖ofCompactlySupported f‖ = ‖f.toBoundedContinuousFunction‖ := by
  rw [← norm_toBCF_eq_norm]
  rfl

/-- A uniform pointwise bound `|f x| ≤ C` (`0 ≤ C`) bounds `‖ofCompactlySupported f‖ ≤ C`. -/
theorem norm_ofCompactlySupported_le {f : C_c(X, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) : ‖ofCompactlySupported f‖ ≤ C := by
  rw [← norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  exact fun x ↦ by simpa [Real.norm_eq_abs] using hf x

/-- Pointwise absolute value of `f : C_c(X, ℝ)` is bounded by `‖ofCompactlySupported f‖`. -/
theorem abs_apply_le_norm_ofCompactlySupported (f : C_c(X, ℝ)) (x : X) :
    |f x| ≤ ‖ofCompactlySupported f‖ := by
  simpa [Real.norm_eq_abs] using (ofCompactlySupported f).toBCF.norm_coe_le_norm x

/-- Order monotonicity of the supremum norm on nonnegative functions in `C_c(X, ℝ)`. -/
theorem norm_ofCompactlySupported_le_of_nonneg_le {g f : C_c(X, ℝ)} (hg : 0 ≤ g) (hgf : g ≤ f) :
    ‖ofCompactlySupported g‖ ≤ ‖ofCompactlySupported f‖ := by
  refine norm_ofCompactlySupported_le (norm_nonneg (ofCompactlySupported f)) fun x ↦ ?_
  rw [abs_of_nonneg (hg x)]
  exact (hgf x).trans ((le_abs_self (f x)).trans (abs_apply_le_norm_ofCompactlySupported f x))

end Inclusion

section Density

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- **Uniform approximation by compactly supported functions**: on a locally compact Hausdorff
space `X`, every `f : C₀(X, ℝ)` can be uniformly approximated within any `ε > 0` by
`ofCompactlySupported g` for some `g : C_c(X, ℝ)`. -/
theorem exists_compactlySupported_norm_sub_lt (f : C₀(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(X, ℝ), ‖f - ofCompactlySupported g‖ < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨L, hL, hLball⟩ :=
    mem_cocompact.mp (zero_at_infty f (Metric.ball_mem_nhds 0 hε2))
  obtain ⟨χ, hχL, hχc, -, hχ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hL isOpen_univ (subset_univ L)
  have hχ_supp : HasCompactSupport χ := hasCompactSupport_def.mpr hχc
  let g : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ χ x * f x, χ.continuous.mul (map_continuous f)⟩, hχ_supp.mul_right⟩
  refine ⟨g, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [← norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hε2.le]
  intro x
  have hsub : (f - ofCompactlySupported g) x = (1 - χ x) * f x := by
    change f x - χ x * f x = (1 - χ x) * f x
    ring
  rw [toBCF_apply, hsub, Real.norm_eq_abs, abs_mul]
  by_cases hxL : x ∈ L
  · have h1 : χ x = 1 := hχL hxL
    simp [h1, hε2.le]
  · have hfx : |f x| < ε / 2 := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hLball hxL
    have h1χ : |1 - χ x| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hχ01 x).2)]
      exact sub_le_self 1 (hχ01 x).1
    calc |1 - χ x| * |f x| ≤ 1 * (ε / 2) :=
          mul_le_mul h1χ hfx.le (abs_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _

/-- On any locally compact Hausdorff space `X`, the embedding
`ofCompactlySupported : C_c(X, ℝ) →ₗ[ℝ] C₀(X, ℝ)` has dense range. -/
theorem denseRange_ofCompactlySupported :
    DenseRange (ofCompactlySupported (X := X)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨g, hg⟩ := exists_compactlySupported_norm_sub_lt f hε
  exact ⟨g, by simpa [dist_eq_norm] using hg⟩

end Density

end ZeroAtInftyContinuousMap

/-! ### 2. Locally compact signed Riesz–Markov–Kakutani representation -/

namespace MeasureTheory

open ZeroAtInftyContinuousMap

namespace SignedMeasure

section Regularity

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- A signed Borel measure on a Hausdorff Borel space has regular variation if and only if both
parts of its Jordan decomposition are regular. -/
theorem variation_regular_iff_jordanParts_regular (μ : SignedMeasure X) :
    μ.variation.Regular ↔
      μ.toJordanDecomposition.posPart.Regular ∧ μ.toJordanDecomposition.negPart.Regular := by
  have hv : μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart = μ.variation :=
    totalVariation_eq_variation μ
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨hp, hn⟩ ↦ ?_⟩
  · exact (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_right le_rfl)).regular
  · exact (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_left le_rfl)).regular
  · rw [← hv]
    have : μ.toJordanDecomposition.posPart.InnerRegular := inferInstance
    have : μ.toJordanDecomposition.negPart.InnerRegular := inferInstance
    infer_instance

end Regularity

section OrderBounded

variable {X : Type*} [TopologicalSpace X]

private def restrictToCompactlySupported (φ : StrongDual ℝ C₀(X, ℝ)) : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
  φ.toLinearMap.comp ofCompactlySupported

private lemma orderBounded_restrictToCompactlySupported (φ : StrongDual ℝ C₀(X, ℝ))
    (f : C_c(X, ℝ)) : BddAbove (restrictToCompactlySupported φ '' Icc 0 f) := by
  refine ⟨‖φ‖ * ‖ofCompactlySupported f‖, ?_⟩
  rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  calc restrictToCompactlySupported φ g
      = φ (ofCompactlySupported g) := rfl
    _ ≤ |φ (ofCompactlySupported g)| := le_abs_self _
    _ ≤ ‖φ‖ * ‖ofCompactlySupported g‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * ‖ofCompactlySupported f‖ :=
        mul_le_mul_of_nonneg_left (norm_ofCompactlySupported_le_of_nonneg_le hg0 hgf)
          (norm_nonneg φ)

end OrderBounded

section LocallyCompactRMK

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma rieszMeasure_univ_le_of_bound (P : C_c(X, ℝ) →ₚ[ℝ] ℝ) {C : ℝ}
    (hP : ∀ f : C_c(X, ℝ), 0 ≤ f → (∀ x, f x ≤ 1) → P f ≤ C) :
    RealRMK.rieszMeasure P univ ≤ ENNReal.ofReal C := by
  have : (RealRMK.rieszMeasure P).Regular := RealRMK.regular_rieszMeasure P
  rw [isOpen_univ.measure_eq_iSup_isCompact (RealRMK.rieszMeasure P)]
  refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
  obtain ⟨χ, hχK, hχc, -, hχ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let f : C_c(X, ℝ) := ⟨χ, hasCompactSupport_def.mpr hχc⟩
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ (hχ01 x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x ↦ (hχ01 x).2
  have hfK : ∀ x ∈ K, f x = 1 := fun x hx ↦ hχK hx
  calc RealRMK.rieszMeasure P K
      ≤ ENNReal.ofReal (P f) := RealRMK.rieszMeasure_le_of_eq_one P hf0 hK hfK
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hP f hf0 hf1)

/-- Existence of a representing signed Borel measure with regular Jordan parts and norm equality
for every continuous linear functional `φ : StrongDual ℝ C₀(X, ℝ)`. -/
theorem exists_regular_toC0DualCLM_eq_and_norm (φ : StrongDual ℝ C₀(X, ℝ)) :
    ∃ μ : SignedMeasure X,
      μ.toJordanDecomposition.posPart.Regular ∧
      μ.toJordanDecomposition.negPart.Regular ∧
      μ.toC0DualCLM = φ ∧
      ‖φ‖ = μ.radonNorm := by
  let Λ := restrictToCompactlySupported φ
  have hΛ : ∀ f : C_c(X, ℝ), BddAbove (Λ '' Icc 0 f) :=
    orderBounded_restrictToCompactlySupported φ
  let P := TauCeti.RealRMK.posPart Λ hΛ
  let N := TauCeti.RealRMK.negPart Λ hΛ
  let μ₁ := RealRMK.rieszMeasure P
  let μ₂ := RealRMK.rieszMeasure N
  have hμ₁_univ : μ₁ univ ≤ ENNReal.ofReal ‖φ‖ := by
    refine rieszMeasure_univ_le_of_bound P fun f hf0 hf1 ↦ ?_
    refine TauCeti.RealRMK.posPart_apply_le hΛ hf0 fun g hg0 hgf ↦ ?_
    have hg_norm : ‖ofCompactlySupported g‖ ≤ 1 :=
      norm_ofCompactlySupported_le zero_le_one fun x ↦ by
        rw [abs_of_nonneg (hg0 x)]
        exact (hgf x).trans (hf1 x)
    calc Λ g ≤ |φ (ofCompactlySupported g)| := le_abs_self _
      _ ≤ ‖φ‖ * ‖ofCompactlySupported g‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  have hμ₂_univ : μ₂ univ ≤ ENNReal.ofReal ‖φ‖ := by
    refine rieszMeasure_univ_le_of_bound N fun f hf0 hf1 ↦ ?_
    refine TauCeti.RealRMK.negPart_apply_le hΛ hf0 fun g hg0 hgf ↦ ?_
    have hg_norm : ‖ofCompactlySupported g‖ ≤ 1 :=
      norm_ofCompactlySupported_le zero_le_one fun x ↦ by
        rw [abs_of_nonneg (hg0 x)]
        exact (hgf x).trans (hf1 x)
    calc -Λ g ≤ |φ (ofCompactlySupported g)| := neg_le_abs _
      _ ≤ ‖φ‖ * ‖ofCompactlySupported g‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  have : IsFiniteMeasure μ₁ := ⟨lt_of_le_of_lt hμ₁_univ ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨lt_of_le_of_lt hμ₂_univ ENNReal.ofReal_lt_top⟩
  let μ : SignedMeasure X := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  have hμ_var_reg : μ.variation.Regular := by
    have : (μ₁.toSignedMeasure).variation.Regular := by
      rw [Measure.variation_toSignedMeasure]; exact RealRMK.regular_rieszMeasure P
    have : (μ₂.toSignedMeasure).variation.Regular := by
      rw [Measure.variation_toSignedMeasure]; exact RealRMK.regular_rieszMeasure N
    exact VectorMeasure.regular_variation_sub
  obtain ⟨hp_reg, hn_reg⟩ := (variation_regular_iff_jordanParts_regular μ).mp hμ_var_reg
  have hμ_eq : μ.toC0DualCLM = φ := by
    have hdense_sub : Set.range (ofCompactlySupported (X := X)) ⊆
        {f : C₀(X, ℝ) | μ.toC0DualCLM f = φ f} := by
      rintro _ ⟨g, rfl⟩
      change μ.toC0DualCLM (ofCompactlySupported g) = φ (ofCompactlySupported g)
      rw [toC0DualCLM_eq_integral_mul]
      change ∫ᵛ x, (g x : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ;
          μ₁.toSignedMeasure - μ₂.toSignedMeasure] = Λ g
      rw [VectorMeasure.integral_mul_toSignedMeasure_sub g.integrable g.integrable]
      exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart hΛ g
    have hclosed :=
      (isClosed_eq μ.toC0DualCLM.continuous φ.continuous).closure_subset_iff.mpr hdense_sub
    rw [denseRange_ofCompactlySupported.closure_range] at hclosed
    exact ContinuousLinearMap.ext fun f ↦ hclosed (mem_univ f)
  have hnorm : ‖φ‖ = μ.radonNorm := by
    rw [← hμ_eq]
    exact norm_toC0DualCLM μ
  exact ⟨μ, hp_reg, hn_reg, hμ_eq, hnorm⟩

/-- **Locally Compact Signed Riesz–Markov–Kakutani Representation Theorem**: on any locally compact
Hausdorff Borel space `X`, every continuous linear functional `φ : StrongDual ℝ C₀(X, ℝ)` is
represented by a unique signed Borel measure `μ : SignedMeasure X` with regular Jordan parts
(`μ.toJordanDecomposition.posPart.Regular` and `μ.toJordanDecomposition.negPart.Regular`). -/
theorem existsUnique_regular_toC0DualCLM_eq (φ : StrongDual ℝ C₀(X, ℝ)) :
    ∃! μ : SignedMeasure X,
      μ.toJordanDecomposition.posPart.Regular ∧
      μ.toJordanDecomposition.negPart.Regular ∧
      μ.toC0DualCLM = φ := by
  obtain ⟨μ, hp, hn, hμ, _⟩ := exists_regular_toC0DualCLM_eq_and_norm φ
  refine ⟨μ, ⟨hp, hn, hμ⟩, fun ν ⟨hpν, hnν, hν⟩ ↦ ?_⟩
  exact toC0DualCLM_injective (hν.trans hμ.symm)

/-- If a signed measure `μ` has compact-inner-regular Jordan parts on finite-measure sets and
represents `φ : StrongDual ℝ C₀(X, ℝ)`, then `μ.radonNorm = ‖φ‖`. -/
theorem radonNorm_eq_norm_of_toC0DualCLM_eq {μ : SignedMeasure X} {φ : StrongDual ℝ C₀(X, ℝ)}
    [μ.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toJordanDecomposition.negPart.InnerRegularCompactLTTop]
    (h : μ.toC0DualCLM = φ) : μ.radonNorm = ‖φ‖ := by
  rw [← h, norm_toC0DualCLM]

/-- A signed Borel measure with compact-inner-regular Jordan parts is nonnegative if and only if
its dual pairing on `C₀(X, ℝ)` is nonnegative on nonnegative functions. -/
theorem nonneg_iff_toC0DualCLM_nonneg (μ : SignedMeasure X)
    [μ.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toJordanDecomposition.negPart.InnerRegularCompactLTTop] :
    0 ≤ μ ↔ ∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ μ.toC0DualCLM f := by
  refine ⟨fun hμ f hf ↦ ?_, fun hpos ↦ ?_⟩
  · have hneg : μ.toJordanDecomposition.negPart = 0 := by
      have h0 : μ.toJordanDecomposition.posPart.toSignedMeasure -
          μ.toJordanDecomposition.negPart.toSignedMeasure = μ := by
        simpa [JordanDecomposition.toSignedMeasure] using μ.toSignedMeasure_toJordanDecomposition
      obtain ⟨S, hS, hSpos, hSneg⟩ := μ.toJordanDecomposition.mutuallySingular
      ext s hs
      have hμs := VectorMeasure.le_iff.mp hμ (s ∩ S) (hs.inter hS)
      rw [← h0, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable (hs.inter hS),
        Measure.toSignedMeasure_apply_measurable (hs.inter hS)] at hμs
      have hp0 : μ.toJordanDecomposition.posPart (s ∩ S) = 0 :=
        measure_mono_null inter_subset_right hSpos
      have hn0 : μ.toJordanDecomposition.negPart.real (s ∩ S) = 0 := by
        have hle0 : μ.toJordanDecomposition.negPart.real (s ∩ S) ≤ 0 := by
          simpa [measureReal_def, hp0] using hμs
        exact le_antisymm hle0 measureReal_nonneg
      have hnS : μ.toJordanDecomposition.negPart.real s =
          μ.toJordanDecomposition.negPart.real (s ∩ S) := by
        have hsplit : s = (s ∩ S) ∪ (s ∩ Sᶜ) := (inter_union_compl s S).symm
        conv_lhs => rw [hsplit]
        rw [measureReal_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
          (hs.inter hS.compl), measureReal_def (s := s ∩ Sᶜ),
          measure_mono_null inter_subset_right hSneg, ENNReal.toReal_zero, add_zero]
      simp only [FunLike.coe_zero, Pi.zero_apply]
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _), hnS, hn0]
    rw [toC0DualCLM_apply, hneg, integral_zero_measure, sub_zero]
    exact integral_nonneg hf
  · let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
      PositiveLinearMap.mk₀ (restrictToCompactlySupported μ.toC0DualCLM) fun g hg ↦
        hpos (ofCompactlySupported g) fun x ↦ hg x
    let ρ := RealRMK.rieszMeasure Λ
    have hρ_univ : ρ univ ≤ ENNReal.ofReal ‖μ.toC0DualCLM‖ := by
      refine rieszMeasure_univ_le_of_bound Λ fun f hf0 hf1 ↦ ?_
      have hf_norm : ‖ofCompactlySupported f‖ ≤ 1 :=
        norm_ofCompactlySupported_le zero_le_one fun x ↦ by
          rw [abs_of_nonneg (hf0 x)]
          exact hf1 x
      calc Λ f = μ.toC0DualCLM (ofCompactlySupported f) := rfl
        _ ≤ |μ.toC0DualCLM (ofCompactlySupported f)| := le_abs_self _
        _ ≤ ‖μ.toC0DualCLM‖ * ‖ofCompactlySupported f‖ := μ.toC0DualCLM.le_opNorm _
        _ ≤ ‖μ.toC0DualCLM‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
        _ = ‖μ.toC0DualCLM‖ := mul_one _
    have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ_univ ENNReal.ofReal_lt_top⟩
    have : ρ.Regular := RealRMK.regular_rieszMeasure Λ
    have hρ_reg : (ρ.toSignedMeasure).variation.Regular := by
      rwa [Measure.variation_toSignedMeasure]
    have hjp := (variation_regular_iff_jordanParts_regular ρ.toSignedMeasure).mp hρ_reg
    have := hjp.1
    have := hjp.2
    have hρ_eq : ρ.toSignedMeasure.toC0DualCLM = μ.toC0DualCLM := by
      have hdense_sub : Set.range (ofCompactlySupported (X := X)) ⊆
          {f : C₀(X, ℝ) | ρ.toSignedMeasure.toC0DualCLM f = μ.toC0DualCLM f} := by
        rintro _ ⟨g, rfl⟩
        change ρ.toSignedMeasure.toC0DualCLM (ofCompactlySupported g) =
          μ.toC0DualCLM (ofCompactlySupported g)
        rw [toC0DualCLM_eq_integral_mul, VectorMeasure.integral_mul_toSignedMeasure]
        exact RealRMK.integral_rieszMeasure Λ g
      have hclosed := (isClosed_eq ρ.toSignedMeasure.toC0DualCLM.continuous
        μ.toC0DualCLM.continuous).closure_subset_iff.mpr hdense_sub
      rw [denseRange_ofCompactlySupported.closure_range] at hclosed
      exact ContinuousLinearMap.ext fun f ↦ hclosed (mem_univ f)
    have hμ_eq : μ = ρ.toSignedMeasure := toC0DualCLM_injective hρ_eq.symm
    rw [hμ_eq]
    exact Measure.zero_le_toSignedMeasure ρ

end LocallyCompactRMK

end SignedMeasure

/-! ### 3. Locally compact complex Riesz–Markov–Kakutani representation -/

namespace ComplexMeasure

section Pairings

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Real-tested continuous linear pairing `ComplexMeasure X →ₗ[ℝ] (C₀(X, ℝ) →L[ℝ] ℂ)` sending `μ`
to `f ↦ ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]`. -/
def toC0DualCLM : ComplexMeasure X →ₗ[ℝ] (C₀(X, ℝ) →L[ℝ] ℂ) where
  toFun μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
        map_add' := fun f g ↦ by
          have hf : μ.Integrable (fun x ↦ (f x : ℂ)) :=
            (Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
              (ae_of_all _ fun x ↦ by simpa using f.toBCF.norm_coe_le_norm x)).ofReal
          have hg : μ.Integrable (fun x ↦ (g x : ℂ)) :=
            (Integrable.of_bound (map_continuous g).aestronglyMeasurable ‖g‖
              (ae_of_all _ fun x ↦ by simpa using g.toBCF.norm_coe_le_norm x)).ofReal
          simp only [FunLike.coe_add, Pi.add_apply, Complex.ofReal_add]
          exact VectorMeasure.integral_add hf hg
        map_smul' := fun c f ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
            RingHom.id_apply, VectorMeasure.integral_const_mul]
          rfl }
      (μ.variation.real univ) fun f ↦ by
        refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
          (ae_of_all _ fun x ↦ ?_)).trans ?_
        · simpa [Complex.norm_real] using f.toBCF.norm_coe_le_norm x
        · rw [mul_comm _ ‖f‖]
          gcongr
          exact mul_le_of_le_one_right (norm_nonneg f) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  map_add' μ ν := by
    ext f
    have hμ : μ.Integrable (fun x ↦ (f x : ℂ)) :=
      (Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun x ↦ by simpa using f.toBCF.norm_coe_le_norm x)).ofReal
    have hν : ν.Integrable (fun x ↦ (f x : ℂ)) :=
      (Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun x ↦ by simpa using f.toBCF.norm_coe_le_norm x)).ofReal
    exact VectorMeasure.integral_add_vectorMeasure hμ hν
  map_smul' c μ := by
    ext f
    change ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; (c : ℂ) • μ] =
      (c : ℂ) * ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    exact VectorMeasure.integral_smul_vectorMeasure_mul μ (c : ℂ) _

/-- Definitional unfolding of `ComplexMeasure.toC0DualCLM`. -/
theorem toC0DualCLM_def (μ : ComplexMeasure X) (f : C₀(X, ℝ)) :
    μ.toC0DualCLM f = ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  rfl

/-- Evaluation of `ComplexMeasure.toC0DualCLM`. -/
@[simp, grind =]
theorem toC0DualCLM_apply (μ : ComplexMeasure X) (f : C₀(X, ℝ)) :
    μ.toC0DualCLM f = ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  rfl

/-- Operator norm upper bound `‖μ.toC0DualCLM‖ ≤ μ.variation.real univ`. -/
theorem norm_toC0DualCLM_le (μ : ComplexMeasure X) :
    ‖μ.toC0DualCLM‖ ≤ μ.variation.real univ := by
  refine LinearMap.mkContinuous_norm_le _ measureReal_nonneg fun f ↦ ?_
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun x ↦ ?_)).trans ?_
  · simpa [Complex.norm_real] using f.toBCF.norm_coe_le_norm x
  · rw [mul_comm _ ‖f‖]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg f) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)

/-- The real part of `μ.toC0DualCLM f` equals `(ComplexMeasure.re μ).toC0DualCLM f`. -/
theorem re_toC0DualCLM_apply (μ : ComplexMeasure X) (f : C₀(X, ℝ)) :
    (μ.toC0DualCLM f).re = (ComplexMeasure.re μ).toC0DualCLM f := by
  have hf_int : μ.Integrable (⇑f) :=
    Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ by simpa using f.toBCF.norm_coe_le_norm x)
  have hre := VectorMeasure.re_integral_ofReal (μ := μ) (𝕜 := ℂ) (f := ⇑f) hf_int
  rw [VectorMeasure.scalarMeasureRealPart_eq_re, ← SignedMeasure.toC0DualCLM_eq_integral_mul] at hre
  simpa only [toC0DualCLM_apply, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal] using hre

/-- The imaginary part of `μ.toC0DualCLM f` equals `(ComplexMeasure.im μ).toC0DualCLM f`. -/
theorem im_toC0DualCLM_apply (μ : ComplexMeasure X) (f : C₀(X, ℝ)) :
    (μ.toC0DualCLM f).im = (ComplexMeasure.im μ).toC0DualCLM f := by
  have hf_int : μ.Integrable (⇑f) :=
    Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x ↦ by simpa using f.toBCF.norm_coe_le_norm x)
  have him := VectorMeasure.im_integral_ofReal (μ := μ) (𝕜 := ℂ) (f := ⇑f) hf_int
  rw [VectorMeasure.scalarMeasureImagPart_eq_im, ← SignedMeasure.toC0DualCLM_eq_integral_mul] at him
  simpa only [toC0DualCLM_apply, RCLike.im_to_complex, RCLike.ofReal_eq_complex_ofReal] using him

/-- Action of `(σ₁.toComplexMeasure σ₂).toC0DualCLM` in terms of `σ₁` and `σ₂`. -/
theorem toC0DualCLM_toComplexMeasure (σ₁ σ₂ : SignedMeasure X) (f : C₀(X, ℝ)) :
    (σ₁.toComplexMeasure σ₂).toC0DualCLM f =
      (σ₁.toC0DualCLM f : ℂ) + Complex.I * (σ₂.toC0DualCLM f : ℂ) := by
  apply Complex.ext
  · rw [re_toC0DualCLM_apply, SignedMeasure.re_toComplexMeasure]; simp
  · rw [im_toC0DualCLM_apply, SignedMeasure.im_toComplexMeasure]; simp

/-- Complex-tested continuous linear dual pairing `ComplexMeasure X →ₗ[ℂ] StrongDual ℂ C₀(X, ℂ)`
sending `μ` to `f ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]`. -/
def toC0ComplexDualCLM : ComplexMeasure X →ₗ[ℂ] StrongDual ℂ C₀(X, ℂ) where
  toFun μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
        map_add' := fun f g ↦ by
          have hf : μ.Integrable (fun x ↦ f x) :=
            Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
              (ae_of_all _ fun x ↦ f.toBCF.norm_coe_le_norm x)
          have hg : μ.Integrable (fun x ↦ g x) :=
            Integrable.of_bound (map_continuous g).aestronglyMeasurable ‖g‖
              (ae_of_all _ fun x ↦ g.toBCF.norm_coe_le_norm x)
          exact VectorMeasure.integral_add hf hg
        map_smul' := fun c f ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            VectorMeasure.integral_const_mul] }
      (μ.variation.real univ) fun f ↦ by
        refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
          (ae_of_all _ fun x ↦ f.toBCF.norm_coe_le_norm x)).trans ?_
        rw [mul_comm _ ‖f‖]
        gcongr
        exact mul_le_of_le_one_right (norm_nonneg f) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  map_add' μ ν := by
    ext f
    have hμ : μ.Integrable (fun x ↦ f x) :=
      Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun x ↦ f.toBCF.norm_coe_le_norm x)
    have hν : ν.Integrable (fun x ↦ f x) :=
      Integrable.of_bound (map_continuous f).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun x ↦ f.toBCF.norm_coe_le_norm x)
    exact VectorMeasure.integral_add_vectorMeasure hμ hν
  map_smul' c μ := by
    ext f
    exact VectorMeasure.integral_smul_vectorMeasure_mul μ c f

/-- Definitional unfolding of `ComplexMeasure.toC0ComplexDualCLM`. -/
theorem toC0ComplexDualCLM_def (μ : ComplexMeasure X) (f : C₀(X, ℂ)) :
    μ.toC0ComplexDualCLM f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  rfl

/-- Evaluation of `ComplexMeasure.toC0ComplexDualCLM`. -/
@[simp, grind =]
theorem toC0ComplexDualCLM_apply (μ : ComplexMeasure X) (f : C₀(X, ℂ)) :
    μ.toC0ComplexDualCLM f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  rfl

/-- Operator norm upper bound `‖μ.toC0ComplexDualCLM‖ ≤ μ.variation.real univ`. -/
theorem norm_toC0ComplexDualCLM_le (μ : ComplexMeasure X) :
    ‖μ.toC0ComplexDualCLM‖ ≤ μ.variation.real univ := by
  refine LinearMap.mkContinuous_norm_le _ measureReal_nonneg fun f ↦ ?_
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun x ↦ f.toBCF.norm_coe_le_norm x)).trans ?_
  rw [mul_comm _ ‖f‖]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg f) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)

end Pairings

section Regularity

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- A complex Borel measure on a Hausdorff Borel space has regular variation if and only if the
variations of its real and imaginary parts are regular. -/
theorem variation_regular_iff_re_im_regular (μ : ComplexMeasure X) :
    μ.variation.Regular ↔
      (ComplexMeasure.re μ).variation.Regular ∧ (ComplexMeasure.im μ).variation.Regular := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · have hle : (ComplexMeasure.re μ).variation ≤ μ.variation := by
      simpa only [VectorMeasure.scalarMeasureRealPart_eq_re] using
        VectorMeasure.variation_scalarMeasureRealPart_le (μ := μ)
    exact (Measure.absolutelyContinuous_of_le hle).regular
  · have hle : (ComplexMeasure.im μ).variation ≤ μ.variation := by
      simpa only [VectorMeasure.scalarMeasureImagPart_eq_im] using
        VectorMeasure.variation_scalarMeasureImagPart_le (μ := μ)
    exact (Measure.absolutelyContinuous_of_le hle).regular
  · rw [← VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart (μ := μ),
      VectorMeasure.scalarMeasureRealPart_eq_re, VectorMeasure.scalarMeasureImagPart_eq_im]
    have : (VectorMeasure.scalarMeasureOfReal (ComplexMeasure.re μ) :
        ComplexMeasure X).variation.Regular := by
      rwa [VectorMeasure.variation_scalarMeasureOfReal]
    have : (VectorMeasure.scalarMeasureOfReal (ComplexMeasure.im μ) :
        ComplexMeasure X).variation.Regular := by
      rwa [VectorMeasure.variation_scalarMeasureOfReal]
    exact VectorMeasure.regular_variation_add

/-- A complex Borel measure on a Hausdorff Borel space has regular variation if and only if all
four Jordan parts of its real and imaginary parts are regular. -/
theorem variation_regular_iff_jordanParts_regular (μ : ComplexMeasure X) :
    μ.variation.Regular ↔
      (ComplexMeasure.re μ).toJordanDecomposition.posPart.Regular ∧
      (ComplexMeasure.re μ).toJordanDecomposition.negPart.Regular ∧
      (ComplexMeasure.im μ).toJordanDecomposition.posPart.Regular ∧
      (ComplexMeasure.im μ).toJordanDecomposition.negPart.Regular := by
  rw [variation_regular_iff_re_im_regular,
    SignedMeasure.variation_regular_iff_jordanParts_regular,
    SignedMeasure.variation_regular_iff_jordanParts_regular, and_assoc]

end Regularity

section LocallyCompactRMK

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Injectivity of `ComplexMeasure.toC0DualCLM` on complex measures of regular variation. -/
theorem toC0DualCLM_injective {μ ν : ComplexMeasure X}
    [μ.variation.Regular] [ν.variation.Regular]
    (h : μ.toC0DualCLM = ν.toC0DualCLM) : μ = ν := by
  refine VectorMeasure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hf := DFunLike.congr_fun h (ZeroAtInftyContinuousMap.ofCompactlySupported f)
  rw [toC0DualCLM_apply, toC0DualCLM_apply] at hf
  exact hf

/-- **Locally Compact Complex Riesz–Markov–Kakutani Representation (real-tested)**: every
continuous `ℝ`-linear map `φ : C₀(X, ℝ) →L[ℝ] ℂ` is represented by a unique complex Borel measure
`μ : ComplexMeasure X` with regular variation such that `μ.toC0DualCLM = φ`. -/
theorem existsUnique_regular_toC0DualCLM_eq (φ : C₀(X, ℝ) →L[ℝ] ℂ) :
    ∃! μ : ComplexMeasure X, μ.variation.Regular ∧ μ.toC0DualCLM = φ := by
  let φre : StrongDual ℝ C₀(X, ℝ) := Complex.reCLM.comp φ
  let φim : StrongDual ℝ C₀(X, ℝ) := Complex.imCLM.comp φ
  obtain ⟨σ₁, hσ₁p, hσ₁n, hσ₁_eq, _⟩ :=
    SignedMeasure.exists_regular_toC0DualCLM_eq_and_norm φre
  obtain ⟨σ₂, hσ₂p, hσ₂n, hσ₂_eq, _⟩ :=
    SignedMeasure.exists_regular_toC0DualCLM_eq_and_norm φim
  let μ : ComplexMeasure X := σ₁.toComplexMeasure σ₂
  have hμ_reg : μ.variation.Regular :=
    (variation_regular_iff_jordanParts_regular μ).mpr (by
      simpa only [μ, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure] using
        ⟨hσ₁p, hσ₁n, hσ₂p, hσ₂n⟩)
  have hμ_eq : μ.toC0DualCLM = φ := by
    ext f
    apply Complex.ext
    · have hre := DFunLike.congr_fun hσ₁_eq f
      dsimp only [φre] at hre
      simpa only [μ, re_toC0DualCLM_apply, SignedMeasure.re_toComplexMeasure,
        ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using hre
    · have him := DFunLike.congr_fun hσ₂_eq f
      dsimp only [φim] at him
      simpa only [μ, im_toC0DualCLM_apply, SignedMeasure.im_toComplexMeasure,
        ContinuousLinearMap.comp_apply, Complex.imCLM_apply] using him
  refine ⟨μ, ⟨hμ_reg, hμ_eq⟩, fun ν ⟨hν_reg, hν_eq⟩ ↦ ?_⟩
  have : μ.variation.Regular := hμ_reg
  have : ν.variation.Regular := hν_reg
  exact toC0DualCLM_injective (hν_eq.trans hμ_eq.symm)

/-- Total variation norm bound on the real part of a regular complex measure representing `φ`. -/
theorem radonNorm_re_le_norm_of_toC0DualCLM_eq {μ : ComplexMeasure X} {φ : C₀(X, ℝ) →L[ℝ] ℂ}
    [μ.variation.Regular] (h : μ.toC0DualCLM = φ) :
    (ComplexMeasure.re μ).radonNorm ≤ ‖φ‖ := by
  have hjp := (variation_regular_iff_jordanParts_regular μ).mp inferInstance
  have := hjp.1
  have := hjp.2.1
  rw [← SignedMeasure.norm_toC0DualCLM (ComplexMeasure.re μ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
  rw [← re_toC0DualCLM_apply μ f, h]
  exact (Complex.abs_re_le_norm (φ f)).trans (φ.le_opNorm f)

/-- Total variation norm bound on the imaginary part of a regular complex measure representing
`φ`. -/
theorem radonNorm_im_le_norm_of_toC0DualCLM_eq {μ : ComplexMeasure X} {φ : C₀(X, ℝ) →L[ℝ] ℂ}
    [μ.variation.Regular] (h : μ.toC0DualCLM = φ) :
    (ComplexMeasure.im μ).radonNorm ≤ ‖φ‖ := by
  have hjp := (variation_regular_iff_jordanParts_regular μ).mp inferInstance
  have := hjp.2.2.1
  have := hjp.2.2.2
  rw [← SignedMeasure.norm_toC0DualCLM (ComplexMeasure.im μ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
  rw [← im_toC0DualCLM_apply μ f, h]
  exact (Complex.abs_im_le_norm (φ f)).trans (φ.le_opNorm f)

/-- Total variation mass upper bound `μ.variation.real univ ≤ 2 * ‖φ‖` for a regular complex
measure representing `φ : C₀(X, ℝ) →L[ℝ] ℂ`. -/
theorem variation_real_univ_le_two_mul_norm_of_toC0DualCLM_eq {μ : ComplexMeasure X}
    {φ : C₀(X, ℝ) →L[ℝ] ℂ} [μ.variation.Regular] (h : μ.toC0DualCLM = φ) :
    μ.variation.real univ ≤ 2 * ‖φ‖ := by
  have hle : μ.variation ≤ (ComplexMeasure.re μ).variation + (ComplexMeasure.im μ).variation := by
    conv_lhs =>
      rw [← VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart (μ := μ),
        VectorMeasure.scalarMeasureRealPart_eq_re, VectorMeasure.scalarMeasureImagPart_eq_im]
    refine VectorMeasure.variation_add_le.trans (add_le_add ?_ ?_)
    · rw [VectorMeasure.variation_scalarMeasureOfReal]
    · rw [VectorMeasure.variation_smul]
      simp [VectorMeasure.variation_scalarMeasureOfReal]
  have hreal : μ.variation.real univ ≤
      (ComplexMeasure.re μ).radonNorm + (ComplexMeasure.im μ).radonNorm := by
    rw [measureReal_def, SignedMeasure.radonNorm_def, SignedMeasure.radonNorm_def,
      SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
      measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (hle univ)
  linarith [radonNorm_re_le_norm_of_toC0DualCLM_eq h,
    radonNorm_im_le_norm_of_toC0DualCLM_eq h]

/-- Injectivity of `ComplexMeasure.toC0ComplexDualCLM` on complex measures of regular variation. -/
theorem toC0ComplexDualCLM_injective {μ ν : ComplexMeasure X}
    [μ.variation.Regular] [ν.variation.Regular]
    (h : μ.toC0ComplexDualCLM = ν.toC0ComplexDualCLM) : μ = ν := by
  refine VectorMeasure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fc : C₀(X, ℂ) :=
    ⟨⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
        f.hasCompactSupport.is_zero_at_infty⟩
  have hfc := DFunLike.congr_fun h fc
  rw [toC0ComplexDualCLM_apply, toC0ComplexDualCLM_apply] at hfc
  exact hfc

private def clipUnitComplex (w : ℂ) : ℂ := ((max 1 ‖w‖)⁻¹ : ℝ) • w

private lemma continuous_clipUnitComplex : Continuous clipUnitComplex :=
  ((continuous_const.max continuous_norm).inv₀ fun _ ↦ by positivity).smul continuous_id

private lemma norm_clipUnitComplex_le_one (w : ℂ) : ‖clipUnitComplex w‖ ≤ 1 := by
  rw [clipUnitComplex, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))]
  by_cases hw : ‖w‖ ≤ 1
  · rw [max_eq_left hw, inv_one, one_mul]; exact hw
  · push Not at hw
    rw [max_eq_right hw.le, inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one hw))]

private lemma norm_clipUnitComplex_sub_le {w z : ℂ} (hz : ‖z‖ = 1) :
    ‖clipUnitComplex w - z‖ ≤ 2 * ‖w - z‖ := by
  have h1 : ‖clipUnitComplex w - w‖ ≤ ‖w - z‖ := by
    by_cases hw : ‖w‖ ≤ 1
    · simp [clipUnitComplex, max_eq_left hw]
    · push Not at hw
      have hsub : clipUnitComplex w - w = (‖w‖⁻¹ - 1 : ℝ) • w := by
        simp [clipUnitComplex, max_eq_right hw.le, sub_smul]
      rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hw.le))]
      have hpos : 0 < ‖w‖ := lt_trans zero_lt_one hw
      have hmul : -(‖w‖⁻¹ - 1) * ‖w‖ = ‖w‖ - 1 := by field_simp [hpos.ne']; ring
      rw [hmul, ← hz]
      exact (abs_le.mp (abs_norm_sub_norm_le w z)).2
  calc ‖clipUnitComplex w - z‖ = ‖(clipUnitComplex w - w) + (w - z)‖ := by ring_nf
    _ ≤ ‖clipUnitComplex w - w‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ ‖w - z‖ + ‖w - z‖ := add_le_add h1 le_rfl
    _ = 2 * ‖w - z‖ := by ring

private lemma exists_c0_norm_le_one_integral_sub_lt (ρ : Measure X) [IsFiniteMeasure ρ]
    [ρ.Regular] {u : X → ℂ} (hu : AEStronglyMeasurable u ρ)
    (hu1 : ∀ᵐ x ∂ρ, ‖u x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C₀(X, ℂ), (∀ x, ‖f x‖ ≤ 1) ∧ ∫ x, ‖f x - star (u x)‖ ∂ρ < ε := by
  have hu_int : Integrable (fun x ↦ star (u x)) ρ :=
    Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu) 1
      (hu1.mono fun x hx ↦ by simp [hx])
  have hmem : MemLp (fun x ↦ star (u x)) 1 ρ := memLp_one_iff_integrable.mpr hu_int
  let P : (X → ℂ) → Prop := fun g ↦ ∃ f : C_c(X, ℂ), (f : X → ℂ) = g
  have h0P : ∀ (c : ℂ) ⦃s : Set X⦄, MeasurableSet s → ρ s < ∞ →
      ∀ {δ : ℝ≥0∞}, δ ≠ 0 →
        ∃ g : X → ℂ, eLpNorm (g - s.indicator fun _ ↦ c) 1 ρ ≤ δ ∧ P g := by
    intro c s hs _ δ hδ
    obtain ⟨η, η_pos, hη⟩ := exists_eLpNorm_indicator_le (μ := ρ) ENNReal.one_ne_top c hδ
    have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr η_pos).ne'
    obtain ⟨K, hKs, hKc, hKρ⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top ρ s) hη2.ne'
    obtain ⟨V, hsV, hVo, -, hVρ⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top ρ s) hη2.ne'
    obtain ⟨χ, hχK, hχc, hχV, hχ01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hKc hVo (hKs.trans hsV)
    have hχ_supp : HasCompactSupport χ := hasCompactSupport_def.mpr hχc
    let f : C_c(X, ℂ) :=
      ⟨⟨fun x ↦ (χ x : ℂ) * c, (Complex.continuous_ofReal.comp χ.continuous).mul continuous_const⟩,
        (hχ_supp.comp_left Complex.ofReal_zero).mul_right⟩
    refine ⟨f, ?_, ⟨f, rfl⟩⟩
    have hbound : ∀ x, ‖(f x : ℂ) - s.indicator (fun _ ↦ c) x‖ ≤
        ‖(V \ K).indicator (fun _ ↦ c) x‖ := by
      intro x
      by_cases hxK : x ∈ K
      · have hsx : x ∈ s := hKs hxK
        have h1 : χ x = 1 := hχK hxK
        simp [f, h1, hsx]
      · by_cases hxV : x ∈ V
        · rw [indicator_of_mem (show x ∈ V \ K from ⟨hxV, hxK⟩)]
          by_cases hxs : x ∈ s
          · rw [indicator_of_mem hxs]
            change ‖(χ x : ℂ) * c - c‖ ≤ ‖c‖
            rw [show (χ x : ℂ) * c - c = ((χ x - 1 : ℝ) : ℂ) * c by push_cast; ring,
              norm_mul, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (hχ01 x).2)]
            exact mul_le_of_le_one_left (norm_nonneg c) (by linarith [(hχ01 x).1])
          · rw [indicator_of_notMem hxs, sub_zero]
            change ‖(χ x : ℂ) * c‖ ≤ ‖c‖
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 x).1]
            exact mul_le_of_le_one_left (norm_nonneg c) (hχ01 x).2
        · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxV (hχV hm)
          have hns : x ∉ s := fun h ↦ hxV (hsV h)
          simp [f, hχ0, hns]
    have hmeas : ρ (V \ K) ≤ η := by
      have hsub : V \ K ⊆ (V \ s) ∪ (s \ K) := fun x hx ↦
        (em (x ∈ s)).elim (fun hxs ↦ Or.inr ⟨hxs, hx.2⟩) (fun hns ↦ Or.inl ⟨hx.1, hns⟩)
      calc ρ (V \ K) ≤ ρ ((V \ s) ∪ (s \ K)) := measure_mono hsub
        _ ≤ ρ (V \ s) + ρ (s \ K) := measure_union_le _ _
        _ ≤ (η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2 := add_le_add hVρ.le hKρ.le
        _ = η := ENNReal.add_halves _
    have hfin_VK : eLpNorm ((V \ K).indicator fun _ ↦ c) 1 ρ ≤ δ :=
      hη (V \ K) hmeas ((hVo.measurableSet.diff hKc.measurableSet).nullMeasurableSet)
    have hmeas_diff : AEStronglyMeasurable (fun x ↦ (f x : ℂ) - s.indicator (fun _ ↦ c) x) ρ :=
      f.continuous.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hs)
    exact (eLpNorm_mono hmeas_diff hbound).trans hfin_VK
  have h1P : ∀ f g, P f → P g → P (f + g) := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, rfl⟩
  have hε2 : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g₀, hg₀_norm, f₀, rfl⟩ := hmem.induction_dense ENNReal.one_ne_top P h0P h1P hε2
  have hf₀_int : ∫ x, ‖f₀ x - star (u x)‖ ∂ρ < ε / 2 := by
    have hf₀_sub : Integrable (fun x ↦ (f₀ x : ℂ) - star (u x)) ρ :=
      (f₀.continuous.integrable_of_hasCompactSupport f₀.hasCompactSupport).sub hu_int
    rw [eLpNorm_sub_comm] at hg₀_norm
    change eLpNorm (fun x ↦ (f₀ x : ℂ) - star (u x)) 1 ρ ≤ ENNReal.ofReal (ε / 4) at hg₀_norm
    rw [eLpNorm_one_eq_lintegral_eNorm hf₀_sub.aestronglyMeasurable] at hg₀_norm
    have hreal : ∫ x, ‖(f₀ x : ℂ) - star (u x)‖ ∂ρ =
        (∫⁻ x, ‖(f₀ x : ℂ) - star (u x)‖ₑ ∂ρ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hf₀_sub.norm.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun x ↦ ofReal_norm _
    have hle : ∫ x, ‖(f₀ x : ℂ) - star (u x)‖ ∂ρ ≤ ε / 4 := by
      rw [hreal]
      simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_norm
    linarith
  have hclip_supp : HasCompactSupport (fun x ↦ clipUnitComplex (f₀ x)) :=
    f₀.hasCompactSupport.comp_left (g := clipUnitComplex) (by simp [clipUnitComplex])
  let f : C₀(X, ℂ) :=
    ⟨⟨fun x ↦ clipUnitComplex (f₀ x), continuous_clipUnitComplex.comp f₀.continuous⟩,
      hclip_supp.is_zero_at_infty⟩
  refine ⟨f, fun x ↦ norm_clipUnitComplex_le_one (f₀ x), ?_⟩
  have hf_int : Integrable (fun x ↦ (f x : ℂ) - star (u x)) ρ :=
    (f.continuous.integrable_of_hasCompactSupport hclip_supp).sub hu_int
  have hf₀_int2 : Integrable (fun x ↦ (f₀ x : ℂ) - star (u x)) ρ :=
    (f₀.continuous.integrable_of_hasCompactSupport f₀.hasCompactSupport).sub hu_int
  calc ∫ x, ‖f x - star (u x)‖ ∂ρ
      ≤ ∫ x, 2 * ‖f₀ x - star (u x)‖ ∂ρ :=
        integral_mono_ae hf_int.norm (hf₀_int2.norm.const_mul 2)
          (hu1.mono fun x hx ↦ norm_clipUnitComplex_sub_le (by simpa using hx))
    _ = 2 * ∫ x, ‖f₀ x - star (u x)‖ ∂ρ := integral_const_mul _ _
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- **Complex Riesz dual norm isometry**: when `μ : ComplexMeasure X` has regular variation,
`‖μ.toC0ComplexDualCLM‖ = μ.variation.real univ`. -/
theorem norm_toC0ComplexDualCLM (μ : ComplexMeasure X) [μ.variation.Regular] :
    ‖μ.toC0ComplexDualCLM‖ = μ.variation.real univ := by
  refine le_antisymm (norm_toC0ComplexDualCLM_le μ) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set ρ : Measure X := μ.variation
  set u : X → ℂ := VectorMeasure.scalarRNDeriv μ ρ
  have hu_ae : ∀ᵐ x ∂ρ, ‖u x‖ = 1 := VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ
  have hu_int : Integrable u ρ := VectorMeasure.integrable_scalarRNDeriv μ ρ
  have hdens : ρ.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ ρ Measure.AbsolutelyContinuous.rfl
  obtain ⟨f, hf1, hfε⟩ := exists_c0_norm_le_one_integral_sub_lt ρ
    hu_int.aestronglyMeasurable hu_ae hε
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    exact hf1
  have hμf : μ.toC0ComplexDualCLM f = ∫ x, f x * u x ∂ρ := by
    rw [toC0ComplexDualCLM_apply, ← hdens]
    exact VectorMeasure.integral_mul_withDensityᵥ hu_int
  have h1 : ∫ x, star (u x) * u x ∂ρ = (ρ.real univ : ℂ) := by
    have h_eq : (fun x ↦ star (u x) * u x) =ᵐ[ρ] fun _ ↦ (1 : ℂ) :=
      hu_ae.mono fun x hx ↦ by dsimp only; rw [Complex.star_def, Complex.conj_mul', hx]; norm_num
    rw [integral_congr_ae h_eq, integral_const, Complex.real_smul, mul_one]
  have hint_fu : Integrable (fun x ↦ f x * u x) ρ :=
    hu_int.bdd_mul (map_continuous f).aestronglyMeasurable (ae_of_all _ hf1)
  have hint_star : Integrable (fun x ↦ star (u x)) ρ :=
    Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu_int.aestronglyMeasurable) 1
      (hu_ae.mono fun x hx ↦ by simp [hx])
  have hint_uu : Integrable (fun x ↦ star (u x) * u x) ρ :=
    Integrable.of_bound ((continuous_star.comp_aestronglyMeasurable hu_int.aestronglyMeasurable).mul
      hu_int.aestronglyMeasurable) 1 (hu_ae.mono fun x hx ↦ by simp [hx])
  have hint_f : Integrable (fun x ↦ f x) ρ :=
    Integrable.of_bound (map_continuous f).aestronglyMeasurable 1 (ae_of_all _ hf1)
  have hdiff : ‖μ.toC0ComplexDualCLM f - (ρ.real univ : ℂ)‖ < ε := by
    rw [hμf, ← h1, ← integral_sub hint_fu hint_uu]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    refine (integral_mono_ae (hint_fu.sub hint_uu).norm (hint_f.sub hint_star).norm
      (hu_ae.mono fun x hx ↦ ?_)).trans_lt hfε
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, norm_mul, hx, mul_one]
  have htri : ρ.real univ - ‖μ.toC0ComplexDualCLM f‖ ≤
      ‖μ.toC0ComplexDualCLM f - (ρ.real univ : ℂ)‖ := by
    have := norm_sub_norm_le (ρ.real univ : ℂ) (μ.toC0ComplexDualCLM f)
    rwa [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_sub_rev] at this
  have hle_op : ‖μ.toC0ComplexDualCLM f‖ ≤ ‖μ.toC0ComplexDualCLM‖ :=
    (μ.toC0ComplexDualCLM.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf_norm)
  linarith

/-- **Locally Compact Complex Riesz–Markov–Kakutani Representation (complex-tested)**: every
continuous `ℂ`-linear functional `Φ : StrongDual ℂ C₀(X, ℂ)` is represented by a unique complex
Borel measure `μ : ComplexMeasure X` with regular variation such that
`μ.toC0ComplexDualCLM = Φ`. -/
theorem existsUnique_regular_toC0ComplexDualCLM_eq (Φ : StrongDual ℂ C₀(X, ℂ)) :
    ∃! μ : ComplexMeasure X, μ.variation.Regular ∧ μ.toC0ComplexDualCLM = Φ := by
  let emb : C₀(X, ℝ) →L[ℝ] C₀(X, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          ⟨⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp (map_continuous f)⟩,
            (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp
              (zero_at_infty f)⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
      1 fun f ↦ by
        rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
          BoundedContinuousFunction.norm_le (norm_nonneg f)]
        exact fun x ↦ by simpa [Complex.norm_real] using f.toBCF.norm_coe_le_norm x
  let φ : C₀(X, ℝ) →L[ℝ] ℂ := Φ.restrictScalars ℝ |>.comp emb
  obtain ⟨μ, ⟨hμ_reg, hμ_eq⟩, huniq⟩ := existsUnique_regular_toC0DualCLM_eq φ
  have hμ_complex : μ.toC0ComplexDualCLM = Φ := by
    ext f
    let u : C₀(X, ℝ) :=
      ⟨⟨fun x ↦ (f x).re, Complex.continuous_re.comp (map_continuous f)⟩,
        (Complex.continuous_re.tendsto' 0 0 Complex.zero_re).comp (zero_at_infty f)⟩
    let v : C₀(X, ℝ) :=
      ⟨⟨fun x ↦ (f x).im, Complex.continuous_im.comp (map_continuous f)⟩,
        (Complex.continuous_im.tendsto' 0 0 Complex.zero_im).comp (zero_at_infty f)⟩
    have hf_split : f = emb u + Complex.I • emb v := by
      ext x
      change f x = (u x : ℂ) + Complex.I * (v x : ℂ)
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im (f x)).symm
    have h_emb (g : C₀(X, ℝ)) : μ.toC0ComplexDualCLM (emb g) = Φ (emb g) := by
      have hfg := DFunLike.congr_fun hμ_eq g
      rw [toC0DualCLM_apply] at hfg
      rw [toC0ComplexDualCLM_apply]
      exact hfg
    rw [hf_split, map_add, map_smul, map_add, map_smul, h_emb u, h_emb v]
  refine ⟨μ, ⟨hμ_reg, hμ_complex⟩, fun ν ⟨hν_reg, hν_eq⟩ ↦ ?_⟩
  have : μ.variation.Regular := hμ_reg
  have : ν.variation.Regular := hν_reg
  exact toC0ComplexDualCLM_injective (hν_eq.trans hμ_complex.symm)

end LocallyCompactRMK

end ComplexMeasure

/-! ### 4. Isometric equivalences on `VectorMeasure.regularSubmodule` -/

section IsometricEquiv

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Locally compact signed Riesz–Markov–Kakutani isometric equivalence**: identifies the Banach
space `VectorMeasure.regularSubmodule X ℝ` of regular signed Borel measures under total variation
with `StrongDual ℝ C₀(X, ℝ)`. -/
def signedRieszC0Equiv : VectorMeasure.regularSubmodule X ℝ ≃ₗᵢ[ℝ] StrongDual ℝ C₀(X, ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun μ ↦ SignedMeasure.toC0DualCLM (μ : SignedMeasure X)
      map_add' := fun μ ν ↦ by simp
      map_smul' := fun c μ ↦ by simp
      norm_map' := fun μ ↦ by
        change ‖SignedMeasure.toC0DualCLM (μ : SignedMeasure X)‖ = ‖μ‖
        obtain ⟨hp, hn⟩ :=
          (SignedMeasure.variation_regular_iff_jordanParts_regular (μ : SignedMeasure X)).mp
            (VectorMeasure.mem_regularSubmodule.mp μ.property)
        have := hp
        have := hn
        rw [SignedMeasure.norm_toC0DualCLM, SignedMeasure.radonNorm_def,
          SignedMeasure.totalVariation_eq_variation, VectorMeasure.regularSubmodule.norm_def] }
    fun φ ↦ by
      obtain ⟨μ, hp, hn, hμ, _⟩ := SignedMeasure.exists_regular_toC0DualCLM_eq_and_norm φ
      have hreg : μ.variation.Regular :=
        (SignedMeasure.variation_regular_iff_jordanParts_regular μ).mpr ⟨hp, hn⟩
      exact ⟨⟨μ, VectorMeasure.mem_regularSubmodule.mpr hreg⟩, hμ⟩

/-- Pointwise evaluation of `signedRieszC0Equiv`. -/
@[simp]
theorem signedRieszC0Equiv_apply (μ : VectorMeasure.regularSubmodule X ℝ) (f : C₀(X, ℝ)) :
    signedRieszC0Equiv μ f = SignedMeasure.toC0DualCLM (μ : SignedMeasure X) f :=
  rfl

/-- Characterization of the inverse `signedRieszC0Equiv.symm`. -/
theorem signedRieszC0Equiv_symm_eq_iff (φ : StrongDual ℝ C₀(X, ℝ))
    (μ : VectorMeasure.regularSubmodule X ℝ) :
    signedRieszC0Equiv.symm φ = μ ↔ SignedMeasure.toC0DualCLM (μ : SignedMeasure X) = φ := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- **Locally compact complex Riesz–Markov–Kakutani isometric equivalence**: identifies the Banach
space `VectorMeasure.regularSubmodule X ℂ` of regular complex Borel measures under total variation
with `StrongDual ℂ C₀(X, ℂ)`. -/
def complexRieszC0Equiv : VectorMeasure.regularSubmodule X ℂ ≃ₗᵢ[ℂ] StrongDual ℂ C₀(X, ℂ) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun μ ↦ ComplexMeasure.toC0ComplexDualCLM (μ : ComplexMeasure X)
      map_add' := fun μ ν ↦ by simp
      map_smul' := fun c μ ↦ by simp
      norm_map' := fun μ ↦ by
        change ‖ComplexMeasure.toC0ComplexDualCLM (μ : ComplexMeasure X)‖ = ‖μ‖
        rw [ComplexMeasure.norm_toC0ComplexDualCLM, VectorMeasure.regularSubmodule.norm_def] }
    fun Φ ↦ by
      obtain ⟨μ, ⟨hreg, hμ⟩, _⟩ := ComplexMeasure.existsUnique_regular_toC0ComplexDualCLM_eq Φ
      exact ⟨⟨μ, VectorMeasure.mem_regularSubmodule.mpr hreg⟩, hμ⟩

/-- Pointwise evaluation of `complexRieszC0Equiv`. -/
@[simp]
theorem complexRieszC0Equiv_apply (μ : VectorMeasure.regularSubmodule X ℂ) (f : C₀(X, ℂ)) :
    complexRieszC0Equiv μ f = ComplexMeasure.toC0ComplexDualCLM (μ : ComplexMeasure X) f :=
  rfl

/-- Characterization of the inverse `complexRieszC0Equiv.symm`. -/
theorem complexRieszC0Equiv_symm_eq_iff (Φ : StrongDual ℂ C₀(X, ℂ))
    (μ : VectorMeasure.regularSubmodule X ℂ) :
    complexRieszC0Equiv.symm Φ = μ ↔
      ComplexMeasure.toC0ComplexDualCLM (μ : ComplexMeasure X) = Φ := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end IsometricEquiv

/-! ### 5. Concrete positive and negative witnesses on `ℝ` -/

section Witnesses

/-- **Signed Dirac witness on `ℝ`**: `δ₀` and `δ₁` have regular Jordan parts, represent point
evaluation on `C₀(ℝ, ℝ)` with `radonNorm = 1`, and are distinct in both `SignedMeasure ℝ` and
`StrongDual ℝ C₀(ℝ, ℝ)`. -/
theorem exists_regular_signed_dirac_c0_witness :
    let δ₀ : SignedMeasure ℝ := (Measure.dirac (0 : ℝ)).toSignedMeasure
    let δ₁ : SignedMeasure ℝ := (Measure.dirac (1 : ℝ)).toSignedMeasure
    δ₀.toJordanDecomposition.posPart.Regular ∧
    δ₀.toJordanDecomposition.negPart.Regular ∧
    δ₀.radonNorm = 1 ∧
    ‖δ₀.toC0DualCLM‖ = 1 ∧
    (∀ f : C₀(ℝ, ℝ), δ₀.toC0DualCLM f = f 0) ∧
    δ₀ ≠ δ₁ ∧
    δ₀.toC0DualCLM ≠ δ₁.toC0DualCLM := by
  intro δ₀ δ₁
  have hjd (x : ℝ) : (Measure.dirac x).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac x, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  have heval (x : ℝ) (f : C₀(ℝ, ℝ)) :
      (Measure.dirac x).toSignedMeasure.toC0DualCLM f = f x := by
    rw [SignedMeasure.toC0DualCLM_apply, hjd x]
    simp [integral_dirac]
  have hpos : δ₀.toJordanDecomposition.posPart.Regular := by
    rw [hjd 0]; infer_instance
  have hneg : δ₀.toJordanDecomposition.negPart.Regular := by
    rw [hjd 0]; infer_instance
  have hrad : δ₀.radonNorm = 1 := by
    rw [SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, hjd 0]
    simp [measureReal_def]
  have hnorm : ‖δ₀.toC0DualCLM‖ = 1 := by
    have := hpos
    have := hneg
    rw [SignedMeasure.norm_toC0DualCLM, hrad]
  have hdual_ne : δ₀.toC0DualCLM ≠ δ₁.toC0DualCLM := by
    intro heq
    obtain ⟨χ, hχ0, hχc, hχV, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := (0 : ℝ))) isOpen_compl_singleton
      (by simp : ({(0 : ℝ)} : Set ℝ) ⊆ {(1 : ℝ)}ᶜ)
    let f : C₀(ℝ, ℝ) :=
      ZeroAtInftyContinuousMap.ofCompactlySupported ⟨χ, hasCompactSupport_def.mpr hχc⟩
    have hf0 : f 0 = 1 := hχ0 (mem_singleton 0)
    have hf1 : f 1 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hχV hm (mem_singleton 1)
    have h01 := DFunLike.congr_fun heq f
    rw [heval 0 f, heval 1 f, hf0, hf1] at h01
    exact one_ne_zero h01
  have hmeas_ne : δ₀ ≠ δ₁ := fun h ↦ hdual_ne (congrArg SignedMeasure.toC0DualCLM h)
  exact ⟨hpos, hneg, hrad, hnorm, heval 0, hmeas_ne, hdual_ne⟩

/-- **Complex Dirac witness on `ℝ`**: `VectorMeasure.dirac 0 1` and `VectorMeasure.dirac 1 1` have
regular variation, represent point evaluation on `C₀(ℝ, ℝ)` and `C₀(ℝ, ℂ)`, and are distinct. -/
theorem exists_regular_complex_dirac_c0_witness :
    let δ₀ : ComplexMeasure ℝ := VectorMeasure.dirac (0 : ℝ) (1 : ℂ)
    let δ₁ : ComplexMeasure ℝ := VectorMeasure.dirac (1 : ℝ) (1 : ℂ)
    δ₀.variation.Regular ∧
    (∀ f : C₀(ℝ, ℝ), δ₀.toC0DualCLM f = (f 0 : ℂ)) ∧
    (∀ f : C₀(ℝ, ℂ), δ₀.toC0ComplexDualCLM f = f 0) ∧
    ‖δ₀.toC0ComplexDualCLM‖ = 1 ∧
    δ₀ ≠ δ₁ ∧
    δ₀.toC0DualCLM ≠ δ₁.toC0DualCLM := by
  intro δ₀ δ₁
  have hreg : δ₀.variation.Regular := by
    rw [VectorMeasure.variation_dirac, eNorm_one, one_smul]
    infer_instance
  have heval_re (x : ℝ) (f : C₀(ℝ, ℝ)) :
      ComplexMeasure.toC0DualCLM (VectorMeasure.dirac x (1 : ℂ)) f = (f x : ℂ) := by
    rw [ComplexMeasure.toC0DualCLM_apply]
    change ∫ᵛ y, (Complex.ofReal ∘ ⇑f) y
      ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac x (1 : ℂ)] = (f x : ℂ)
    rw [VectorMeasure.integral_dirac'
        (Complex.continuous_ofReal.comp (map_continuous f)).stronglyMeasurable]
    simp
  have heval_c (f : C₀(ℝ, ℂ)) : δ₀.toC0ComplexDualCLM f = f 0 := by
    rw [ComplexMeasure.toC0ComplexDualCLM_apply,
      VectorMeasure.integral_dirac' (map_continuous f).stronglyMeasurable]
    simp
  have hnorm : ‖δ₀.toC0ComplexDualCLM‖ = 1 := by
    have := hreg
    rw [ComplexMeasure.norm_toC0ComplexDualCLM, measureReal_def, VectorMeasure.variation_dirac]
    simp
  have hdual_ne : δ₀.toC0DualCLM ≠ δ₁.toC0DualCLM := by
    intro heq
    obtain ⟨χ, hχ0, hχc, hχV, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := (0 : ℝ))) isOpen_compl_singleton
      (by simp : ({(0 : ℝ)} : Set ℝ) ⊆ {(1 : ℝ)}ᶜ)
    let f : C₀(ℝ, ℝ) :=
      ZeroAtInftyContinuousMap.ofCompactlySupported ⟨χ, hasCompactSupport_def.mpr hχc⟩
    have hf0 : f 0 = 1 := hχ0 (mem_singleton 0)
    have hf1 : f 1 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hχV hm (mem_singleton 1)
    have h01 := DFunLike.congr_fun heq f
    rw [heval_re 0 f, heval_re 1 f, hf0, hf1] at h01
    norm_num at h01
  have hmeas_ne : δ₀ ≠ δ₁ := fun h ↦ hdual_ne (congrArg ComplexMeasure.toC0DualCLM h)
  exact ⟨hreg, heval_re 0, heval_c, hnorm, hmeas_ne, hdual_ne⟩

/-- **Strict contraction witness for real-tested complex functionals**: on `ℝ`,
`μ := δ₀ + i • δ₁` has regular variation with total variation `|μ|(ℝ) = 2`, whereas
`‖μ.toC0DualCLM‖ ≤ √2 < 2`, contrasting with the complex-tested isometry
`‖μ.toC0ComplexDualCLM‖ = 2`. -/
theorem norm_toC0DualCLM_lt_variation_dirac_sum_real :
    let μ : ComplexMeasure ℝ :=
      VectorMeasure.dirac (0 : ℝ) (1 : ℂ) + VectorMeasure.dirac (1 : ℝ) Complex.I
    μ.variation.Regular ∧
    μ.variation.real univ = 2 ∧
    ‖μ.toC0DualCLM‖ < μ.variation.real univ := by
  intro μ
  have hI_enorm : ‖Complex.I‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  have hreg₀ : (VectorMeasure.dirac (0 : ℝ) (1 : ℂ)).variation.Regular := by
    rw [VectorMeasure.variation_dirac, eNorm_one, one_smul]; infer_instance
  have hreg₁ : (VectorMeasure.dirac (1 : ℝ) Complex.I).variation.Regular := by
    rw [VectorMeasure.variation_dirac, hI_enorm, one_smul]; infer_instance
  have hreg : μ.variation.Regular := VectorMeasure.regular_variation_add
  have hvar_le : μ.variation univ ≤ 2 := by
    calc μ.variation univ
        ≤ (VectorMeasure.dirac (0 : ℝ) (1 : ℂ)).variation univ +
            (VectorMeasure.dirac (1 : ℝ) Complex.I).variation univ :=
          VectorMeasure.variation_add_le univ
      _ = 2 := by
          rw [VectorMeasure.variation_dirac, VectorMeasure.variation_dirac, eNorm_one, hI_enorm]
          simp only [one_smul, measure_univ]
          exact one_add_one_eq_two
  have hvar_ge : (2 : ℝ≥0∞) ≤ μ.variation univ := by
    let P : Finset (Set ℝ) := {{0}, {1}}
    have hP1 : ∀ t ∈ P, t ⊆ univ := fun _ _ ↦ subset_univ _
    have hP2 : (P : Set (Set ℝ)).PairwiseDisjoint id := by
      intro a ha b hb hab
      simp only [P, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact disjoint_singleton.mpr zero_ne_one
      · exact disjoint_singleton.mpr one_ne_zero
      · exact absurd rfl hab
    have h01 : ({0} : Set ℝ) ≠ {1} := by
      intro h
      have := congrArg (fun s : Set ℝ ↦ (0 : ℝ) ∈ s) h
      simp at this
    calc (2 : ℝ≥0∞) = ‖μ {0}‖ₑ + ‖μ {1}‖ₑ := by
          have hμ0 : μ {0} = 1 := by
            simp [μ, VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem]
          have hμ1 : μ {1} = Complex.I := by
            simp [μ, VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem]
          rw [hμ0, hμ1, eNorm_one, hI_enorm, one_add_one_eq_two]
      _ = ∑ p ∈ P, ‖μ p‖ₑ := by rw [Finset.sum_pair h01]
      _ ≤ μ.variation univ := VectorMeasure.le_variation μ MeasurableSet.univ hP1 hP2
  have hvar2 : μ.variation.real univ = 2 := by
    have hveq : μ.variation univ = 2 := le_antisymm hvar_le hvar_ge
    simp [measureReal_def, hveq]
  have hnorm_le : ‖μ.toC0DualCLM‖ ≤ √2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun f ↦ ?_
    have hf_eval : μ.toC0DualCLM f = (f 0 : ℂ) + Complex.I * (f 1 : ℂ) := by
      dsimp only [μ]
      rw [map_add, _root_.add_apply, ComplexMeasure.toC0DualCLM_apply,
        ComplexMeasure.toC0DualCLM_apply]
      change ∫ᵛ x, (Complex.ofReal ∘ ⇑f) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac 0 1] +
        ∫ᵛ x, (Complex.ofReal ∘ ⇑f) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac 1 Complex.I] = _
      rw [VectorMeasure.integral_dirac'
          (Complex.continuous_ofReal.comp (map_continuous f)).stronglyMeasurable,
        VectorMeasure.integral_dirac'
          (Complex.continuous_ofReal.comp (map_continuous f)).stronglyMeasurable]
      simp [mul_comm]
    have hnorm_sq : ‖μ.toC0DualCLM f‖ ^ 2 ≤ (√2 * ‖f‖) ^ 2 := by
      have h0 : |f 0| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm 0
      have h1 : |f 1| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm 1
      have h0sq : (f 0) ^ 2 ≤ ‖f‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg f)] using h0)
      have h1sq : (f 1) ^ 2 ≤ ‖f‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg f)] using h1)
      rw [hf_eval, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    exact (le_abs_self _).trans ((sq_le_sq.mp hnorm_sq).trans_eq (by
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg f))]))
  have hsqrt_lt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hreg, hvar2, hvar2 ▸ hnorm_le.trans_lt hsqrt_lt⟩

end Witnesses

end MeasureTheory

namespace ZeroAtInftyContinuousMap

/-- **Strict inclusion witness on `ℝ`**: `x ↦ (1 + x ^ 2)⁻¹` lies in `C₀(ℝ, ℝ)` yet is not in
the range of `ZeroAtInftyContinuousMap.ofCompactlySupported`, even though its range is dense. -/
theorem not_surjective_ofCompactlySupported_real :
    ¬ Function.Surjective (ZeroAtInftyContinuousMap.ofCompactlySupported (X := ℝ)) := by
  intro hsurj
  have htend : Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := max 1 ε⁻¹
    refine mem_cocompact.mpr ⟨Icc (-M) M, isCompact_Icc, fun x hx ↦ ?_⟩
    have hMx : M < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
    have h1x : 1 ≤ |x| := (le_max_left 1 ε⁻¹).trans hMx.le
    have hinv_lt : ε⁻¹ < 1 + x ^ 2 := by
      calc ε⁻¹ ≤ M := le_max_right 1 ε⁻¹
        _ < |x| := hMx
        _ = 1 * |x| := (one_mul _).symm
        _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right h1x (abs_nonneg x)
        _ = x ^ 2 := by rw [← sq, sq_abs]
        _ < 1 + x ^ 2 := lt_add_of_pos_left _ zero_lt_one
    dsimp only [Set.mem_ofPred_eq]
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_lt_of_inv_lt₀ hε hinv_lt
  let f : C₀(ℝ, ℝ) := ⟨⟨fun x ↦ (1 + x ^ 2)⁻¹, Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity⟩,
    htend⟩
  obtain ⟨g, hg⟩ := hsurj f
  have hsupp_eq : Function.support (g : ℝ → ℝ) = univ := eq_univ_iff_forall.mpr fun x ↦ by
    have hx := DFunLike.congr_fun hg x
    rw [ZeroAtInftyContinuousMap.ofCompactlySupported_apply] at hx
    change g x = (1 + x ^ 2)⁻¹ at hx
    rw [Function.mem_support, hx]
    positivity
  have hcpt : IsCompact (univ : Set ℝ) := by
    simpa only [HasCompactSupport, tsupport, hsupp_eq, closure_univ] using g.hasCompactSupport
  obtain ⟨B, hB⟩ := hcpt.bddAbove
  linarith [hB (mem_univ (B + 1))]

end ZeroAtInftyContinuousMap

end
