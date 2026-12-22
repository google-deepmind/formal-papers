module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede

/-!
# Exponential Riesz Bases, Frames, and Uniform Separation on $\mathbb{R}^d$

Foundational $L^2(\Omega)$ theory of positive-sign exponential systems
$\{e^{2\pi i \langle \xi, x \rangle}\}_{\xi \in \Lambda}$ on finite-measure subsets
$\Omega \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

1. **Positive-sign exponential characters and $L^2(\Omega)$ classes**: `expBasisFun`
   ($e_\xi^+(x) = e^{2\pi i \langle \xi, x \rangle}$) and `expBasisLp` as elements of
   `Lp ℂ 2 (volume.restrict Ω)`, built on `MeasureTheory.expChar` and `MeasureTheory.expCharLp`.
2. **Invariance of exponential Riesz sequences, frames, and Riesz bases**: invariance under
   null-set modifications (`Ω₁ =ᵐ[volume] Ω₂`), unit-modulus phase rescaling, nonzero scalar
   rescaling, spatial translations `a +ᵥ Ω`, and isotropic dilations `c • Ω` (`c ≠ 0`).
3. **Canonical unit-cube Fourier bases**: `Orthonormal`, `HilbertBasis`, and `(1, 1)`-`IsRieszBasis`
   for `centeredCube d` and `unitCubeIco d` indexed by `Fin d → ℤ` via `zLatticeVec`.
4. **Uniform separation necessity**: every exponential Riesz sequence on a finite-measure set
   $\Omega \subseteq \mathbb{R}^d$ has uniformly separated frequencies, ruling out convergent
   frequency sequences.
5. **Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**: separates a `(1, 1)`-Riesz basis on
   `centeredCube 2` from an injective convergent sequence that fails to be a Riesz sequence for any
   bounds.

## Main declarations

* `MeasureTheory.expBasisFun`, `MeasureTheory.expBasisFun_def`, `MeasureTheory.expBasisFun_eq_exp`,
  `MeasureTheory.norm_expBasisFun`, `MeasureTheory.expBasisFun_zero_left`,
  `MeasureTheory.expBasisFun_zero_right`, `MeasureTheory.expBasisFun_add_left`,
  `MeasureTheory.expBasisFun_add_right`, `MeasureTheory.star_expBasisFun`,
  `MeasureTheory.expBasisFun_smul_left`, `MeasureTheory.expBasisFun_smul_right`,
  `MeasureTheory.continuous_expBasisFun`, `MeasureTheory.measurable_expBasisFun`,
  `MeasureTheory.expBasisLp`, `MeasureTheory.expBasisLp_def`, `MeasureTheory.coeFn_expBasisLp`,
  `MeasureTheory.norm_expBasisLp_sq`, `MeasureTheory.inner_expBasisLp_eq_integral`
* `MeasureTheory.isRieszSequence_smul_unit_iff`, `MeasureTheory.isHilbertFrame_smul_unit_iff`,
  `MeasureTheory.isRieszBasis_smul_unit_iff`, `MeasureTheory.isRieszSequence_const_smul_iff`,
  `MeasureTheory.isHilbertFrame_const_smul_iff`, `MeasureTheory.isRieszBasis_const_smul_iff`,
  `MeasureTheory.isRieszSequence_expBasisLp_congr_ae_iff`,
  `MeasureTheory.isHilbertFrame_expBasisLp_congr_ae_iff`,
  `MeasureTheory.isRieszBasis_expBasisLp_congr_ae_iff`,
  `MeasureTheory.isRieszSequence_expBasisLp_vadd_iff`,
  `MeasureTheory.isHilbertFrame_expBasisLp_vadd_iff`,
  `MeasureTheory.isRieszBasis_expBasisLp_vadd_iff`,
  `MeasureTheory.volume_smul_ne_top`,
  `MeasureTheory.isRieszSequence_expBasisLp_smul_iff`,
  `MeasureTheory.isHilbertFrame_expBasisLp_smul_iff`,
  `MeasureTheory.isRieszBasis_expBasisLp_smul_iff`
* `MeasureTheory.orthonormal_expBasisLp_centeredCube`,
  `MeasureTheory.centeredCubeExpHilbertBasis`,
  `MeasureTheory.centeredCubeExpHilbertBasis_apply`,
  `MeasureTheory.isRieszBasis_expBasisLp_centeredCube`,
  `MeasureTheory.orthonormal_expBasisLp_unitCubeIco`,
  `MeasureTheory.unitCubeIcoExpHilbertBasis`,
  `MeasureTheory.unitCubeIcoExpHilbertBasis_apply`,
  `MeasureTheory.isRieszBasis_expBasisLp_unitCubeIco`
* `MeasureTheory.exists_pos_le_dist_of_isRieszSequence_expBasisLp`,
  `MeasureTheory.not_isRieszSequence_expBasisLp_of_tendsto`,
  `MeasureTheory.not_isRieszBasis_expBasisLp_of_tendsto`
* `MeasureTheory.exists_isRieszBasis_and_not_isRieszSequence_expBasisLp_finTwo`
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace Pointwise ComplexConjugate

namespace MeasureTheory

/-! ### 1. Positive-sign exponential characters and $L^2(\Omega)$ classes -/

section ExpBasisFun

variable {d : ℕ}

/-- The positive-sign exponential character `x ↦ exp (2πi ⟪ξ, x⟫)` on
`EuclideanSpace ℝ (Fin d)`, defined as `expChar (-ξ) x`. -/
@[expose] def expBasisFun (ξ x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  expChar (-ξ) x

section Pair

variable (ξ x : EuclideanSpace ℝ (Fin d))

lemma expBasisFun_def : expBasisFun ξ x = expChar (-ξ) x := rfl

/-- Explicit exponential formula `expBasisFun ξ x = exp (2πi ⟪ξ, x⟫)`. -/
lemma expBasisFun_eq_exp :
    expBasisFun ξ x = Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
  rw [expBasisFun_def, expChar_def]; congr 1
  simp only [inner_neg_left, Complex.ofReal_neg]; ring

@[simp] lemma norm_expBasisFun : ‖expBasisFun ξ x‖ = 1 := norm_expChar (-ξ) x

@[simp] lemma expBasisFun_ne_zero : expBasisFun ξ x ≠ 0 := expChar_ne_zero (-ξ) x

@[simp] lemma expBasisFun_zero_left : expBasisFun 0 x = 1 := by
  rw [expBasisFun_def, neg_zero, expChar_zero_left]

@[simp] lemma expBasisFun_zero_right : expBasisFun ξ 0 = 1 := expChar_zero_right (-ξ)

lemma expBasisFun_comm : expBasisFun ξ x = expBasisFun x ξ := by
  rw [expBasisFun_eq_exp, expBasisFun_eq_exp, real_inner_comm]

@[simp] lemma star_expBasisFun : star (expBasisFun ξ x) = expBasisFun (-ξ) x := by
  rw [expBasisFun_def, expBasisFun_def, star_expChar]

lemma expBasisFun_neg_left : expBasisFun (-ξ) x = star (expBasisFun ξ x) :=
  (star_expBasisFun ξ x).symm

lemma expBasisFun_neg_right : expBasisFun ξ (-x) = star (expBasisFun ξ x) := by
  rw [expBasisFun_comm, expBasisFun_neg_left, expBasisFun_comm]

end Pair

lemma expBasisFun_add_left (ξ₁ ξ₂ x : EuclideanSpace ℝ (Fin d)) :
    expBasisFun (ξ₁ + ξ₂) x = expBasisFun ξ₁ x * expBasisFun ξ₂ x := by
  rw [expBasisFun_def, neg_add, expChar_add_left, ← expBasisFun_def, ← expBasisFun_def]

lemma expBasisFun_add_right (ξ x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    expBasisFun ξ (x₁ + x₂) = expBasisFun ξ x₁ * expBasisFun ξ x₂ :=
  expChar_add_right (-ξ) x₁ x₂

lemma expBasisFun_sub_left (ξ₁ ξ₂ x : EuclideanSpace ℝ (Fin d)) :
    expBasisFun (ξ₁ - ξ₂) x = expBasisFun ξ₁ x * star (expBasisFun ξ₂ x) := by
  rw [star_expBasisFun, ← expBasisFun_add_left, sub_eq_add_neg]

lemma star_mul_expBasisFun (ξ₁ ξ₂ x : EuclideanSpace ℝ (Fin d)) :
    star (expBasisFun ξ₁ x) * expBasisFun ξ₂ x = expBasisFun (ξ₂ - ξ₁) x := by
  rw [star_expBasisFun, ← expBasisFun_add_left, neg_add_eq_sub]

/-- Moving a real scalar from frequency to position inside `expBasisFun`. -/
lemma expBasisFun_smul_left (c : ℝ) (ξ x : EuclideanSpace ℝ (Fin d)) :
    expBasisFun (c • ξ) x = expBasisFun ξ (c • x) := by
  rw [expBasisFun_eq_exp, expBasisFun_eq_exp, real_inner_smul_left, real_inner_smul_right]

/-- Moving a real scalar from position to frequency inside `expBasisFun`. -/
lemma expBasisFun_smul_right (c : ℝ) (ξ x : EuclideanSpace ℝ (Fin d)) :
    expBasisFun ξ (c • x) = expBasisFun (c • ξ) x :=
  (expBasisFun_smul_left c ξ x).symm

lemma expBasisFun_inv_smul_smul {c : ℝ} (hc : c ≠ 0) (ξ x : EuclideanSpace ℝ (Fin d)) :
    expBasisFun (c⁻¹ • ξ) (c • x) = expBasisFun ξ x := by
  rw [expBasisFun_smul_right, smul_smul, mul_inv_cancel₀ hc, one_smul]

@[fun_prop] lemma continuous_expBasisFun (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous (expBasisFun ξ) := continuous_expChar (-ξ)

@[fun_prop] lemma measurable_expBasisFun (ξ : EuclideanSpace ℝ (Fin d)) :
    Measurable (expBasisFun ξ) := (continuous_expBasisFun ξ).measurable

end ExpBasisFun

section ExpBasisLp

variable {d : ℕ}

/-- The `L^2(Ω)` equivalence class of the positive-sign exponential character `expBasisFun ξ`
on a finite-measure subset `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
def expBasisLp (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 (volume.restrict Ω) :=
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  expCharLp (volume.restrict Ω) (-ξ)

lemma expBasisLp_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    expBasisLp Ω hΩ ξ =
      have : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
      expCharLp (volume.restrict Ω) (-ξ) := by rfl

/-- When `IsFiniteMeasure (volume.restrict Ω)` is already in context, `expBasisLp Ω hΩ ξ`
equals `expCharLp (volume.restrict Ω) (-ξ)`. -/
lemma expBasisLp_eq_expCharLp (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] (ξ : EuclideanSpace ℝ (Fin d)) :
    expBasisLp Ω hΩ ξ = expCharLp (volume.restrict Ω) (-ξ) := by rfl

/-- Almost-everywhere representative of `expBasisLp Ω hΩ ξ` on `Ω`. -/
lemma coeFn_expBasisLp (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (expBasisLp Ω hΩ ξ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      expBasisFun ξ := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  rw [expBasisLp_eq_expCharLp]
  exact expCharLp_ae_eq (volume.restrict Ω) (-ξ)

/-- The squared `L^2(Ω)` norm of any exponential `expBasisLp Ω hΩ ξ` equals `(volume Ω).toReal`. -/
lemma norm_expBasisLp_sq (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖expBasisLp Ω hΩ ξ‖ ^ 2 = (volume Ω).toReal := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  rw [expBasisLp_eq_expCharLp]
  simpa [Measure.real, Measure.restrict_apply_univ] using
    norm_expCharLp_sq (volume.restrict Ω) (-ξ)

/-- The `L^2(Ω)` inner product of two exponential classes equals the integral of
`expBasisFun (ξ₂ - ξ₁)` over `Ω`. -/
lemma inner_expBasisLp_eq_integral (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : volume Ω ≠ ⊤)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪expBasisLp Ω hΩ ξ₁, expBasisLp Ω hΩ ξ₂⟫_ℂ = ∫ x in Ω, expBasisFun (ξ₂ - ξ₁) x := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  rw [expBasisLp_eq_expCharLp, expBasisLp_eq_expCharLp, inner_expCharLp, fourierMeasure_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [expBasisFun_def, neg_sub, neg_sub_neg]

end ExpBasisLp

/-! ### 2. Phase rescaling, scalar rescaling, and geometric invariances -/

section PhaseAndScalarRescaling

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma span_range_smul_eq_of_ne_zero {v : ι → H} {u : ι → 𝕜} (hu : ∀ i, u i ≠ 0) :
    Submodule.span 𝕜 (Set.range fun i ↦ u i • v i) = Submodule.span 𝕜 (Set.range v) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ (u i) (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hmem : (u i)⁻¹ • (u i • v i) ∈ Submodule.span 𝕜 (Set.range fun j ↦ u j • v j) :=
      Submodule.smul_mem _ (u i)⁻¹ (Submodule.subset_span ⟨i, rfl⟩)
    simpa [smul_smul, inv_mul_cancel₀ (hu i)] using hmem

/-- Multiplying each vector of a family by a unit-modulus scalar `u i` preserves `(A, B)`-Riesz
sequences with the exact same bounds `A, B`. -/
theorem isRieszSequence_smul_unit_iff {v : ι → H} {u : ι → 𝕜} (hu : ∀ i, ‖u i‖ = 1) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence 𝕜 (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsRieszSequence 𝕜 v A B := by
  have hfwd : ∀ (w : ι → H) (z : ι → 𝕜), (∀ i, ‖z i‖ = 1) →
      InnerProductSpace.IsRieszSequence 𝕜 w A B →
      InnerProductSpace.IsRieszSequence 𝕜 (fun i ↦ z i • w i) A B := by
    intro w z hz hw
    obtain ⟨hA, hAB, hfin⟩ := InnerProductSpace.isRieszSequence_iff_finset.mp hw
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s c ↦ ?_⟩
    have hsum_vec : ∑ i ∈ s, c i • (z i • w i) = ∑ i ∈ s, (c i * z i) • w i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    have hsum_norm : ∑ i ∈ s, ‖c i * z i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, hz i, mul_one]
    have h := hfin s (fun i ↦ c i * z i)
    rwa [← hsum_vec, hsum_norm] at h
  refine ⟨fun h ↦ ?_, hfwd v u hu⟩
  have hinv : ∀ i, ‖(u i)⁻¹‖ = 1 := fun i ↦ by rw [norm_inv, hu i, inv_one]
  have hne : ∀ i, u i ≠ 0 := fun i h0 ↦ by
    have := hu i; rw [h0, norm_zero] at this; norm_num at this
  simpa [smul_smul, inv_mul_cancel₀ (hne _)] using hfwd (fun i ↦ u i • v i) (fun i ↦ (u i)⁻¹) hinv h

/-- Multiplying each vector of a family by a unit-modulus scalar `u i` preserves `(A, B)`-Hilbert
frames with the exact same bounds `A, B`. -/
theorem isHilbertFrame_smul_unit_iff {v : ι → H} {u : ι → 𝕜} (hu : ∀ i, ‖u i‖ = 1) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsHilbertFrame 𝕜 v A B := by
  simp only [InnerProductSpace.isHilbertFrame_iff]
  have hnorm : ∀ (x : H) (i : ι), ‖⟪u i • v i, x⟫_𝕜‖ ^ 2 = ‖⟪v i, x⟫_𝕜‖ ^ 2 := fun x i ↦ by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]
  simp_rw [hnorm]

/-- Multiplying each vector of a family by a unit-modulus scalar `u i` preserves `(A, B)`-Riesz
bases with the exact same bounds `A, B`. -/
theorem isRieszBasis_smul_unit_iff {v : ι → H} {u : ι → 𝕜} (hu : ∀ i, ‖u i‖ = 1) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis 𝕜 (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsRieszBasis 𝕜 v A B := by
  have hne : ∀ i, u i ≠ 0 := fun i h0 ↦ by
    have := hu i; rw [h0, norm_zero] at this; norm_num at this
  rw [InnerProductSpace.isRieszBasis_iff, InnerProductSpace.isRieszBasis_iff,
    isRieszSequence_smul_unit_iff hu A B, span_range_smul_eq_of_ne_zero hne]

/-- Scaling every vector in a family by a nonzero constant `r : 𝕜` scales the Riesz sequence
bounds by `‖r‖ ^ 2`. -/
theorem isRieszSequence_const_smul_iff {v : ι → H} {r : 𝕜} (hr : r ≠ 0) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence 𝕜 (fun i ↦ r • v i) (‖r‖ ^ 2 * A) (‖r‖ ^ 2 * B) ↔
      InnerProductSpace.IsRieszSequence 𝕜 v A B := by
  have hr2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  simp only [InnerProductSpace.isRieszSequence_iff_finset]
  have hvec : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • (r • v i)‖ ^ 2 = ‖r‖ ^ 2 * ‖∑ i ∈ s, c i • v i‖ ^ 2 := fun s c ↦ by
    rw [show ∑ i ∈ s, c i • (r • v i) = r • ∑ i ∈ s, c i • v i by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm (c i) r (v i),
      norm_smul, mul_pow]
  simp_rw [hvec, mul_assoc, mul_pos_iff_of_pos_left hr2, mul_le_mul_iff_right₀ hr2]

/-- Scaling every vector in a family by a nonzero constant `r : 𝕜` scales the Hilbert frame
bounds by `‖r‖ ^ 2`. -/
theorem isHilbertFrame_const_smul_iff {v : ι → H} {r : 𝕜} (hr : r ≠ 0) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame 𝕜 (fun i ↦ r • v i) (‖r‖ ^ 2 * A) (‖r‖ ^ 2 * B) ↔
      InnerProductSpace.IsHilbertFrame 𝕜 v A B := by
  have hr2 : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  simp only [InnerProductSpace.isHilbertFrame_iff, mul_pos_iff_of_pos_left hr2,
    mul_le_mul_iff_right₀ hr2]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hterm : (fun i ↦ ‖⟪r • v i, x⟫_𝕜‖ ^ 2) = fun i ↦ ‖r‖ ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
    ext i; rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
  rw [hterm, summable_mul_left_iff hr2.ne', tsum_mul_left, mul_assoc, mul_assoc,
    mul_le_mul_iff_right₀ hr2, mul_le_mul_iff_right₀ hr2]

/-- Scaling every vector in a family by a nonzero constant `r : 𝕜` scales the Riesz basis
bounds by `‖r‖ ^ 2`. -/
theorem isRieszBasis_const_smul_iff {v : ι → H} {r : 𝕜} (hr : r ≠ 0) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis 𝕜 (fun i ↦ r • v i) (‖r‖ ^ 2 * A) (‖r‖ ^ 2 * B) ↔
      InnerProductSpace.IsRieszBasis 𝕜 v A B := by
  rw [InnerProductSpace.isRieszBasis_iff, InnerProductSpace.isRieszBasis_iff,
    isRieszSequence_const_smul_iff hr A B, span_range_smul_eq_of_ne_zero (fun _ ↦ hr)]

end PhaseAndScalarRescaling

section GeometricInvariance

variable {d : ℕ} {ι : Type*}

private def lpCompMeasurePreservingEquiv {α β : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hfg : f ∘ g = id) (hgf : g ∘ f = id) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := Lp.compMeasurePreserving f hf
  invFun := Lp.compMeasurePreserving g hg
  map_add' := map_add (Lp.compMeasurePreserving f hf)
  map_smul' := (Lp.compMeasurePreservingₗ ℂ f hf).map_smul'
  left_inv h := (Lp.compMeasurePreserving_comp_apply h hf hg).symm.trans (by simp [hfg])
  right_inv h := (Lp.compMeasurePreserving_comp_apply h hg hf).symm.trans (by simp [hgf])
  norm_map' h := Lp.norm_compMeasurePreserving h hf

private lemma lpCompMeasurePreservingEquiv_apply {α β : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hfg : f ∘ g = id) (hgf : g ∘ f = id) (h : Lp ℂ 2 ν) :
    lpCompMeasurePreservingEquiv hf hg hfg hgf h = Lp.compMeasurePreserving f hf h := rfl

@[irreducible] private def lpCongrMeasure {α : Type*} {_ : MeasurableSpace α} {μ ν : Measure α}
    (h : μ = ν) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  lpCompMeasurePreservingEquiv ⟨measurable_id, Measure.map_id.trans h.symm⟩
    ⟨measurable_id, Measure.map_id.trans h⟩ rfl rfl

private lemma isRieszSequence_lp_equiv_iff {α : Type*} {_ : MeasurableSpace α}
    {μ ν : Measure α} (e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (v : ι → Lp ℂ 2 μ) (w : ι → Lp ℂ 2 ν) (hw : ∀ i, e (v i) = w i) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence ℂ w A B ↔
      InnerProductSpace.IsRieszSequence ℂ v A B := by
  have h : w = fun i ↦ e (v i) := funext fun i ↦ (hw i).symm
  subst h
  exact InnerProductSpace.isRieszSequence_map_linearIsometryEquiv_iff (v := v) e

private lemma isHilbertFrame_lp_equiv_iff {α : Type*} {_ : MeasurableSpace α}
    {μ ν : Measure α} (e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (v : ι → Lp ℂ 2 μ) (w : ι → Lp ℂ 2 ν) (hw : ∀ i, e (v i) = w i) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ w A B ↔
      InnerProductSpace.IsHilbertFrame ℂ v A B := by
  have h : w = fun i ↦ e (v i) := funext fun i ↦ (hw i).symm
  subst h
  exact InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff (v := v) e

private lemma isRieszBasis_lp_equiv_iff {α : Type*} {_ : MeasurableSpace α}
    {μ ν : Measure α} (e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (v : ι → Lp ℂ 2 μ) (w : ι → Lp ℂ 2 ν) (hw : ∀ i, e (v i) = w i) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ w A B ↔
      InnerProductSpace.IsRieszBasis ℂ v A B := by
  have h : w = fun i ↦ e (v i) := funext fun i ↦ (hw i).symm
  subst h
  exact InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff (v := v) e

private lemma coeFn_lpCongrMeasure {α : Type*} {_ : MeasurableSpace α} {μ ν : Measure α}
    (h : μ = ν) (f : Lp ℂ 2 μ) :
    (lpCongrMeasure h f : α → ℂ) =ᵐ[ν] (f : α → ℂ) := by
  rw [lpCongrMeasure, lpCompMeasurePreservingEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving f ⟨measurable_id, Measure.map_id.trans h.symm⟩

private lemma lpCongrMeasure_expBasisLp {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₁ : volume Ω₁ ≠ ⊤) (hΩ₂ : volume Ω₂ ≠ ⊤) (hae : Ω₁ =ᵐ[volume] Ω₂)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    lpCongrMeasure (Measure.restrict_congr_set hae) (expBasisLp Ω₁ hΩ₁ ξ) =
      expBasisLp Ω₂ hΩ₂ ξ := by
  refine Lp.ext ((coeFn_lpCongrMeasure (Measure.restrict_congr_set hae) _).trans ?_)
  have h1 : (expBasisLp Ω₁ hΩ₁ ξ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω₂]
      expBasisFun ξ := Measure.restrict_congr_set hae ▸ coeFn_expBasisLp Ω₁ hΩ₁ ξ
  exact h1.trans (coeFn_expBasisLp Ω₂ hΩ₂ ξ).symm

/-- A.e.-equal subsets of `EuclideanSpace ℝ (Fin d)` admit the same exponential Riesz sequences
with the same bounds. -/
theorem isRieszSequence_expBasisLp_congr_ae_iff {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₁ : volume Ω₁ ≠ ⊤) (hΩ₂ : volume Ω₂ ≠ ⊤) (hae : Ω₁ =ᵐ[volume] Ω₂)
    (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp Ω₁ hΩ₁ (ξ i)) A B ↔
      InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp Ω₂ hΩ₂ (ξ i)) A B :=
  (isRieszSequence_lp_equiv_iff (lpCongrMeasure (Measure.restrict_congr_set hae))
    (fun i ↦ expBasisLp Ω₁ hΩ₁ (ξ i)) (fun i ↦ expBasisLp Ω₂ hΩ₂ (ξ i))
    (fun i ↦ lpCongrMeasure_expBasisLp hΩ₁ hΩ₂ hae (ξ i)) A B).symm

/-- A.e.-equal subsets of `EuclideanSpace ℝ (Fin d)` admit the same exponential Hilbert frames
with the same bounds. -/
theorem isHilbertFrame_expBasisLp_congr_ae_iff {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₁ : volume Ω₁ ≠ ⊤) (hΩ₂ : volume Ω₂ ≠ ⊤) (hae : Ω₁ =ᵐ[volume] Ω₂)
    (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ expBasisLp Ω₁ hΩ₁ (ξ i)) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ expBasisLp Ω₂ hΩ₂ (ξ i)) A B :=
  (isHilbertFrame_lp_equiv_iff (lpCongrMeasure (Measure.restrict_congr_set hae))
    (fun i ↦ expBasisLp Ω₁ hΩ₁ (ξ i)) (fun i ↦ expBasisLp Ω₂ hΩ₂ (ξ i))
    (fun i ↦ lpCongrMeasure_expBasisLp hΩ₁ hΩ₂ hae (ξ i)) A B).symm

/-- A.e.-equal subsets of `EuclideanSpace ℝ (Fin d)` admit the same exponential Riesz bases
with the same bounds. -/
theorem isRieszBasis_expBasisLp_congr_ae_iff {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ₁ : volume Ω₁ ≠ ⊤) (hΩ₂ : volume Ω₂ ≠ ⊤) (hae : Ω₁ =ᵐ[volume] Ω₂)
    (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ (fun i ↦ expBasisLp Ω₁ hΩ₁ (ξ i)) A B ↔
      InnerProductSpace.IsRieszBasis ℂ (fun i ↦ expBasisLp Ω₂ hΩ₂ (ξ i)) A B :=
  (isRieszBasis_lp_equiv_iff (lpCongrMeasure (Measure.restrict_congr_set hae))
    (fun i ↦ expBasisLp Ω₁ hΩ₁ (ξ i)) (fun i ↦ expBasisLp Ω₂ hΩ₂ (ξ i))
    (fun i ↦ lpCongrMeasure_expBasisLp hΩ₁ hΩ₂ hae (ξ i)) A B).symm

private lemma measurePreserving_vadd_restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (a + ·) (volume.restrict Ω) (volume.restrict (a +ᵥ Ω)) :=
  (measurePreserving_add_left volume a).restrict_image_emb (measurableEmbedding_addLeft a) Ω

@[irreducible] private def lpVaddEquiv (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume.restrict (a +ᵥ Ω)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  lpCompMeasurePreservingEquiv (measurePreserving_vadd_restrict Ω a)
    (by simpa [vadd_vadd] using measurePreserving_vadd_restrict (a +ᵥ Ω) (-a))
    (funext fun x ↦ add_neg_cancel_left a x) (funext fun x ↦ neg_add_cancel_left a x)

private lemma lpVaddEquiv_expBasisLp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (a ξ : EuclideanSpace ℝ (Fin d)) :
    lpVaddEquiv Ω a (expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) ξ) =
      expBasisFun ξ a • expBasisLp Ω hΩ ξ := by
  rw [lpVaddEquiv, lpCompMeasurePreservingEquiv_apply]
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreserving
    (expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) ξ) (measurePreserving_vadd_restrict Ω a)
  have h2 := (measurePreserving_vadd_restrict Ω a).quasiMeasurePreserving.ae_eq_comp
    (coeFn_expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) ξ)
  have h3 := Lp.coeFn_smul (expBasisFun ξ a) (expBasisLp Ω hΩ ξ)
  have h4 := coeFn_expBasisLp Ω hΩ ξ
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx3]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx2 ⊢
  rw [hx2, hx4, expBasisFun_add_right]

/-- Translation invariance of exponential Riesz sequences: translating `Ω` by `a` preserves
`(A, B)`-Riesz sequences with the exact same bounds. -/
theorem isRieszSequence_expBasisLp_vadd_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (a : EuclideanSpace ℝ (Fin d))
    (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence ℂ
        (fun i ↦ expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) (ξ i)) A B ↔
      InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B :=
  (isRieszSequence_lp_equiv_iff (lpVaddEquiv Ω a)
    (fun i ↦ expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) (ξ i))
    (fun i ↦ expBasisFun (ξ i) a • expBasisLp Ω hΩ (ξ i))
    (fun i ↦ lpVaddEquiv_expBasisLp hΩ a (ξ i)) A B).symm.trans
    (isRieszSequence_smul_unit_iff (fun i ↦ norm_expBasisFun (ξ i) a) A B)

/-- Translation invariance of exponential Hilbert frames: translating `Ω` by `a` preserves
`(A, B)`-Hilbert frames with the exact same bounds. -/
theorem isHilbertFrame_expBasisLp_vadd_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (a : EuclideanSpace ℝ (Fin d))
    (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) (ξ i)) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B :=
  (isHilbertFrame_lp_equiv_iff (lpVaddEquiv Ω a)
    (fun i ↦ expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) (ξ i))
    (fun i ↦ expBasisFun (ξ i) a • expBasisLp Ω hΩ (ξ i))
    (fun i ↦ lpVaddEquiv_expBasisLp hΩ a (ξ i)) A B).symm.trans
    (isHilbertFrame_smul_unit_iff (fun i ↦ norm_expBasisFun (ξ i) a) A B)

/-- Translation invariance of exponential Riesz bases: translating `Ω` by `a` preserves
`(A, B)`-Riesz bases with the exact same bounds. -/
theorem isRieszBasis_expBasisLp_vadd_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) (a : EuclideanSpace ℝ (Fin d))
    (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ
        (fun i ↦ expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) (ξ i)) A B ↔
      InnerProductSpace.IsRieszBasis ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B :=
  (isRieszBasis_lp_equiv_iff (lpVaddEquiv Ω a)
    (fun i ↦ expBasisLp (a +ᵥ Ω) (by rwa [measure_vadd]) (ξ i))
    (fun i ↦ expBasisFun (ξ i) a • expBasisLp Ω hΩ (ξ i))
    (fun i ↦ lpVaddEquiv_expBasisLp hΩ a (ξ i)) A B).symm.trans
    (isRieszBasis_smul_unit_iff (fun i ↦ norm_expBasisFun (ξ i) a) A B)

/-- Isotropic dilation of a finite-measure set in `EuclideanSpace ℝ (Fin d)` has finite volume. -/
theorem volume_smul_ne_top {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤) (c : ℝ) :
    volume (c • Ω) ≠ ⊤ := by
  rw [Measure.addHaar_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ

private lemma eLpNorm_smul_measure_two {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {a : ℝ} (ha : 0 < a) (f : α → ℂ) :
    eLpNorm f 2 (ENNReal.ofReal a • μ) = ENNReal.ofReal (√a) * eLpNorm f 2 μ := by
  have hc0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hc0 f 2 μ]
  congr 1
  have h2 : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by simp
  rw [h2, ENNReal.ofReal_rpow_of_pos ha, Real.sqrt_eq_rpow]

private lemma memLp_smul_measure_iff {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {a : ℝ} (ha : 0 < a) {f : α → ℂ} :
    MemLp f 2 (ENNReal.ofReal a • μ) ↔ MemLp f 2 μ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.smul_measure ENNReal.ofReal_ne_top⟩
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)] at hf ⊢
  rw [eLpNorm_smul_measure_two ha f] at hf
  have hrt0 : ENNReal.ofReal (√a) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ha)).ne'
  by_contra htop
  rw [not_lt_top_iff.mp htop, ENNReal.mul_top hrt0] at hf
  exact lt_irrefl ⊤ hf

private def lpSmulMeasureEquiv {α : Type*} {_ : MeasurableSpace α} (μ : Measure α)
    {a : ℝ} (ha : 0 < a) :
    Lp ℂ 2 (ENNReal.ofReal a • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  have hc0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hrt : 0 < √a := Real.sqrt_pos.mpr ha
  have hrtC : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt.ne'
  let toFun : Lp ℂ 2 (ENNReal.ofReal a • μ) → Lp ℂ 2 μ :=
    fun f ↦ (√a : ℂ) • ((memLp_smul_measure_iff ha).mp (Lp.memLp f)).toLp f
  let invFun : Lp ℂ 2 μ → Lp ℂ 2 (ENNReal.ofReal a • μ) :=
    fun g ↦ ((√a : ℂ)⁻¹) • ((memLp_smul_measure_iff ha).mpr (Lp.memLp g)).toLp g
  have hto_ae : ∀ f : Lp ℂ 2 (ENNReal.ofReal a • μ),
      (toFun f : α → ℂ) =ᵐ[μ] fun x ↦ (√a : ℂ) * f x := fun f ↦ by
    filter_upwards [Lp.coeFn_smul (√a : ℂ)
        (((memLp_smul_measure_iff ha).mp (Lp.memLp f)).toLp f),
      MemLp.coeFn_toLp ((memLp_smul_measure_iff ha).mp (Lp.memLp f))] with x h1 h2
    dsimp only [toFun]; rw [h1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h2]
  have hinv_ae : ∀ g : Lp ℂ 2 μ,
      (invFun g : α → ℂ) =ᵐ[μ] fun x ↦ (√a : ℂ)⁻¹ * g x := fun g ↦ by
    have h1 := Lp.coeFn_smul ((√a : ℂ)⁻¹)
      (((memLp_smul_measure_iff ha).mpr (Lp.memLp g)).toLp g)
    have h2 := MemLp.coeFn_toLp ((memLp_smul_measure_iff ha).mpr (Lp.memLp g))
    rw [Measure.ae_ennreal_smul_measure_eq hc0] at h1 h2
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [invFun]; rw [hx1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hx2]
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun f₁ f₂ ↦ Lp.ext <| by
        have hadd := Lp.coeFn_add f₁ f₂
        rw [Measure.ae_ennreal_smul_measure_eq hc0] at hadd
        filter_upwards [hto_ae (f₁ + f₂), Lp.coeFn_add (toFun f₁) (toFun f₂),
          hto_ae f₁, hto_ae f₂, hadd] with x hx hta h1 h2 ha'
        simp only [Pi.add_apply] at hta ha' ⊢
        rw [hx, hta, h1, h2, ha', mul_add]
      map_smul' := fun r f ↦ Lp.ext <| by
        have hsm := Lp.coeFn_smul r f
        rw [Measure.ae_ennreal_smul_measure_eq hc0] at hsm
        filter_upwards [hto_ae (r • f), Lp.coeFn_smul r (toFun f), hto_ae f, hsm]
          with x hx hts h1 hs
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hts hs ⊢
        rw [hx, hts, h1, hs]; ring
      left_inv := fun f ↦ Lp.ext <| by
        rw [Measure.ae_ennreal_smul_measure_eq hc0]
        filter_upwards [hinv_ae (toFun f), hto_ae f] with x hx1 hx2
        rw [hx1, hx2, ← mul_assoc, inv_mul_cancel₀ hrtC, one_mul]
      right_inv := fun g ↦ Lp.ext <| by
        filter_upwards [hto_ae (invFun g), hinv_ae g] with x hx1 hx2
        rw [hx1, hx2, ← mul_assoc, mul_inv_cancel₀ hrtC, one_mul]
      norm_map' := fun f ↦ by
        change ‖(√a : ℂ) • ((memLp_smul_measure_iff ha).mp (Lp.memLp f)).toLp f‖ = ‖f‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hrt.le,
          Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (MemLp.coeFn_toLp ((memLp_smul_measure_iff ha).mp (Lp.memLp f))),
          eLpNorm_smul_measure_two ha f, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrt.le] }

private lemma lpSmulMeasureEquiv_apply {α : Type*} {_ : MeasurableSpace α} (μ : Measure α)
    {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (ENNReal.ofReal a • μ)) :
    lpSmulMeasureEquiv μ ha f =
      (√a : ℂ) • ((memLp_smul_measure_iff ha).mp (Lp.memLp f)).toLp f := rfl

private lemma measurePreserving_smul_restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {c : ℝ} (hc : c ≠ 0) :
    MeasurePreserving (c • ·) (ENNReal.ofReal (|c| ^ d) • volume.restrict Ω)
      (volume.restrict (c • Ω)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hpos : 0 < |c| ^ d := pow_pos (abs_pos.mpr hc) d
  have hmp : MeasurePreserving (c • ·) (ENNReal.ofReal (|c| ^ d) • volume)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨measurable_const_smul c, ?_⟩
    rw [Measure.map_smul _ (measurable_const_smul c).aemeasurable, Measure.map_addHaar_smul _ hc,
      smul_smul, hfin, abs_inv, abs_pow, ← ENNReal.ofReal_mul hpos.le,
      mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
  have hemb : MeasurableEmbedding (c • · : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hc).unit).measurableEmbedding
  have hres := hmp.restrict_image_emb hemb Ω
  rwa [Measure.restrict_smul] at hres

@[irreducible] private def lpSmulEquiv (Ω : Set (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : c ≠ 0) :
    Lp ℂ 2 (volume.restrict (c • Ω)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) := by
  have hpos : 0 < |c| ^ d := pow_pos (abs_pos.mpr hc) d
  have hinv_meas :
      MeasurePreserving (c⁻¹ • ·) (volume.restrict (c • Ω))
        (ENNReal.ofReal (|c| ^ d) • volume.restrict Ω) := by
    have h0 := measurePreserving_smul_restrict (c • Ω) (inv_ne_zero hc)
    rw [show c⁻¹ • (c • Ω) = Ω by simp [smul_smul, inv_mul_cancel₀ hc]] at h0
    refine ⟨h0.measurable, ?_⟩
    have hmap := congrArg (ENNReal.ofReal (|c| ^ d) • ·) h0.map_eq
    rw [← Measure.map_smul _ (measurable_const_smul c⁻¹).aemeasurable, smul_smul,
      ← ENNReal.ofReal_mul hpos.le, abs_inv, inv_pow, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one, one_smul] at hmap
    exact hmap
  exact (lpCompMeasurePreservingEquiv (measurePreserving_smul_restrict Ω hc) hinv_meas
    (funext fun x ↦ by simp [smul_smul, mul_inv_cancel₀ hc])
    (funext fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hc])).trans
    (lpSmulMeasureEquiv (volume.restrict Ω) hpos)

private lemma lpSmulEquiv_expBasisLp {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    {c : ℝ} (hc : c ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    lpSmulEquiv Ω hc (expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ)) =
      (√(|c| ^ d) : ℂ) • expBasisLp Ω hΩ ξ := by
  have hpos : 0 < |c| ^ d := pow_pos (abs_pos.mpr hc) d
  have hc0 : ENNReal.ofReal (|c| ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  set g : Lp ℂ 2 (ENNReal.ofReal (|c| ^ d) • volume.restrict Ω) :=
    Lp.compMeasurePreserving (c • ·) (measurePreserving_smul_restrict Ω hc)
      (expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ))
  have hg_ae : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] expBasisFun ξ := by
    have h1 := Lp.coeFn_compMeasurePreserving
      (expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ))
      (measurePreserving_smul_restrict Ω hc)
    have h2 := (measurePreserving_smul_restrict Ω hc).quasiMeasurePreserving.ae_eq_comp
      (coeFn_expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ))
    rw [Measure.ae_ennreal_smul_measure_eq hc0] at h1 h2
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]; exact expBasisFun_inv_smul_smul hc ξ x
  rw [lpSmulEquiv, LinearIsometryEquiv.trans_apply, lpCompMeasurePreservingEquiv_apply,
    lpSmulMeasureEquiv_apply]
  refine Lp.ext ?_
  have hsm1 := Lp.coeFn_smul (√(|c| ^ d) : ℂ)
    (((memLp_smul_measure_iff hpos).mp (Lp.memLp g)).toLp g)
  have hto := MemLp.coeFn_toLp ((memLp_smul_measure_iff hpos).mp (Lp.memLp g))
  have hsm2 := Lp.coeFn_smul (√(|c| ^ d) : ℂ) (expBasisLp Ω hΩ ξ)
  have h4 := coeFn_expBasisLp Ω hΩ ξ
  filter_upwards [hsm1, hto, hg_ae, hsm2, h4] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx4]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hx2, hx3, hx5]

private lemma norm_sqrt_abs_pow_sq (c : ℝ) (d : ℕ) :
    ‖(√(|c| ^ d) : ℂ)‖ ^ 2 = |c| ^ d := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

private lemma ofReal_sqrt_abs_pow_ne_zero {c : ℝ} (hc : c ≠ 0) (d : ℕ) :
    (√(|c| ^ d) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos (abs_pos.mpr hc) d)).ne'

/-- Isotropic dilation invariance of exponential Riesz sequences: rescaling `Ω` by `c ≠ 0` and
frequencies by `c⁻¹` scales the Riesz bounds by `|c| ^ d`. -/
theorem isRieszSequence_expBasisLp_smul_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {c : ℝ} (hc : c ≠ 0) (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszSequence ℂ
        (fun i ↦ expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ i))
        (|c| ^ d * A) (|c| ^ d * B) ↔
      InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B := by
  have h := isRieszSequence_const_smul_iff (v := fun i ↦ expBasisLp Ω hΩ (ξ i))
    (ofReal_sqrt_abs_pow_ne_zero hc d) A B
  rw [norm_sqrt_abs_pow_sq] at h
  exact (isRieszSequence_lp_equiv_iff (lpSmulEquiv Ω hc)
    (fun i ↦ expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ i))
    (fun i ↦ (√(|c| ^ d) : ℂ) • expBasisLp Ω hΩ (ξ i))
    (fun i ↦ lpSmulEquiv_expBasisLp hΩ hc (ξ i)) (|c| ^ d * A) (|c| ^ d * B)).symm.trans h

/-- Isotropic dilation invariance of exponential Hilbert frames: rescaling `Ω` by `c ≠ 0` and
frequencies by `c⁻¹` scales the frame bounds by `|c| ^ d`. -/
theorem isHilbertFrame_expBasisLp_smul_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {c : ℝ} (hc : c ≠ 0) (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ i))
        (|c| ^ d * A) (|c| ^ d * B) ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B := by
  have h := isHilbertFrame_const_smul_iff (v := fun i ↦ expBasisLp Ω hΩ (ξ i))
    (ofReal_sqrt_abs_pow_ne_zero hc d) A B
  rw [norm_sqrt_abs_pow_sq] at h
  exact (isHilbertFrame_lp_equiv_iff (lpSmulEquiv Ω hc)
    (fun i ↦ expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ i))
    (fun i ↦ (√(|c| ^ d) : ℂ) • expBasisLp Ω hΩ (ξ i))
    (fun i ↦ lpSmulEquiv_expBasisLp hΩ hc (ξ i)) (|c| ^ d * A) (|c| ^ d * B)).symm.trans h

/-- Isotropic dilation invariance of exponential Riesz bases: rescaling `Ω` by `c ≠ 0` and
frequencies by `c⁻¹` scales the Riesz basis bounds by `|c| ^ d`. -/
theorem isRieszBasis_expBasisLp_smul_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {c : ℝ} (hc : c ≠ 0) (ξ : ι → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ
        (fun i ↦ expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ i))
        (|c| ^ d * A) (|c| ^ d * B) ↔
      InnerProductSpace.IsRieszBasis ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B := by
  have h := isRieszBasis_const_smul_iff (v := fun i ↦ expBasisLp Ω hΩ (ξ i))
    (ofReal_sqrt_abs_pow_ne_zero hc d) A B
  rw [norm_sqrt_abs_pow_sq] at h
  exact (isRieszBasis_lp_equiv_iff (lpSmulEquiv Ω hc)
    (fun i ↦ expBasisLp (c • Ω) (volume_smul_ne_top hΩ c) (c⁻¹ • ξ i))
    (fun i ↦ (√(|c| ^ d) : ℂ) • expBasisLp Ω hΩ (ξ i))
    (fun i ↦ lpSmulEquiv_expBasisLp hΩ hc (ξ i)) (|c| ^ d * A) (|c| ^ d * B)).symm.trans h

end GeometricInvariance

/-! ### 3. Canonical unit-cube Fourier orthonormal and Riesz bases -/

section UnitCubeBases

private def negZLatticeEquiv (d : ℕ) : (Fin d → ℤ) ≃ Set.range (zLatticeVec (d := d)) :=
  (Equiv.neg (Fin d → ℤ)).trans (Equiv.ofInjective _ (zLatticeVec_injective d))

private lemma negZLatticeEquiv_apply (d : ℕ) (n : Fin d → ℤ) :
    (negZLatticeEquiv d n : EuclideanSpace ℝ (Fin d)) = -zLatticeVec n := by
  simp [negZLatticeEquiv]

private lemma orthonormal_and_dense_of_spectralPair_zLattice {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    (hspec : IsSpectralPair (volume.restrict Ω) (Set.range (zLatticeVec (d := d)))) :
    Orthonormal ℂ (fun n : Fin d → ℤ ↦ expBasisLp Ω hΩ (zLatticeVec n)) ∧
      (Submodule.span ℂ
        (Set.range fun n : Fin d → ℤ ↦ expBasisLp Ω hΩ (zLatticeVec n))).topologicalClosure =
        ⊤ := by
  have : IsProbabilityMeasure (volume.restrict Ω) := hspec.isProbabilityMeasure
  have hfun : (fun n : Fin d → ℤ ↦ expBasisLp Ω hΩ (zLatticeVec n)) =
      (fun l : Set.range (zLatticeVec (d := d)) ↦ expCharLp (volume.restrict Ω) l.val) ∘
        negZLatticeEquiv d := by
    ext n; simp [expBasisLp_eq_expCharLp, negZLatticeEquiv_apply]
  rw [hfun]
  refine ⟨hspec.orthonormal.comp (negZLatticeEquiv d) (negZLatticeEquiv d).injective, ?_⟩
  rw [(negZLatticeEquiv d).surjective.range_comp]
  exact hspec.dense_span

/-- The positive-sign integer-frequency exponentials form an orthonormal family in
`L^2(centeredCube d)`. -/
theorem orthonormal_expBasisLp_centeredCube (d : ℕ) :
    Orthonormal ℂ (fun n : Fin d → ℤ ↦ expBasisLp (centeredCube d) (by simp) (zLatticeVec n)) :=
  (orthonormal_and_dense_of_spectralPair_zLattice (by simp)
    (isSpectralPair_restrict_centeredCube d)).1

/-- Canonical Fourier orthonormal basis (`HilbertBasis`) of `L^2(centeredCube d)` given by
`n ↦ expBasisLp (centeredCube d) _ (zLatticeVec n)`. -/
def centeredCubeExpHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume.restrict (centeredCube d))) :=
  let h := orthonormal_and_dense_of_spectralPair_zLattice (by simp)
    (isSpectralPair_restrict_centeredCube d)
  HilbertBasis.mk h.1 h.2.ge

/-- Evaluation of `centeredCubeExpHilbertBasis d` at an integer multi-index `n`. -/
@[simp] theorem centeredCubeExpHilbertBasis_apply (d : ℕ) (n : Fin d → ℤ) :
    centeredCubeExpHilbertBasis d n =
      expBasisLp (centeredCube d) (by simp) (zLatticeVec n) := by
  rw [centeredCubeExpHilbertBasis]
  exact congrFun (HilbertBasis.coe_mk _ _) n

/-- The integer-frequency exponentials form a `(1, 1)`-Riesz basis of `L^2(centeredCube d)`. -/
theorem isRieszBasis_expBasisLp_centeredCube (d : ℕ) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun n : Fin d → ℤ ↦ expBasisLp (centeredCube d) (by simp) (zLatticeVec n)) 1 1 := by
  have hfun : (centeredCubeExpHilbertBasis d :
      (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (centeredCube d))) =
      fun n ↦ expBasisLp (centeredCube d) (by simp) (zLatticeVec n) :=
    funext (centeredCubeExpHilbertBasis_apply d)
  exact hfun ▸ (centeredCubeExpHilbertBasis d).isRieszBasis

/-- The positive-sign integer-frequency exponentials form an orthonormal family in
`L^2(unitCubeIco d)`. -/
theorem orthonormal_expBasisLp_unitCubeIco (d : ℕ) :
    Orthonormal ℂ (fun n : Fin d → ℤ ↦ expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n)) :=
  (orthonormal_and_dense_of_spectralPair_zLattice (by simp)
    (isSpectralPair_restrict_unitCubeIco d)).1

/-- Canonical Fourier orthonormal basis (`HilbertBasis`) of `L^2(unitCubeIco d)` given by
`n ↦ expBasisLp (unitCubeIco d) _ (zLatticeVec n)`. -/
def unitCubeIcoExpHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume.restrict (unitCubeIco d))) :=
  let h := orthonormal_and_dense_of_spectralPair_zLattice (by simp)
    (isSpectralPair_restrict_unitCubeIco d)
  HilbertBasis.mk h.1 h.2.ge

/-- Evaluation of `unitCubeIcoExpHilbertBasis d` at an integer multi-index `n`. -/
@[simp] theorem unitCubeIcoExpHilbertBasis_apply (d : ℕ) (n : Fin d → ℤ) :
    unitCubeIcoExpHilbertBasis d n =
      expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n) := by
  rw [unitCubeIcoExpHilbertBasis]
  exact congrFun (HilbertBasis.coe_mk _ _) n

/-- The integer-frequency exponentials form a `(1, 1)`-Riesz basis of `L^2(unitCubeIco d)`. -/
theorem isRieszBasis_expBasisLp_unitCubeIco (d : ℕ) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun n : Fin d → ℤ ↦ expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n)) 1 1 := by
  have hfun : (unitCubeIcoExpHilbertBasis d :
      (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (unitCubeIco d))) =
      fun n ↦ expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n) :=
    funext (unitCubeIcoExpHilbertBasis_apply d)
  exact hfun ▸ (unitCubeIcoExpHilbertBasis d).isRieszBasis

end UnitCubeBases

/-! ### 4. Uniform separation necessity -/

section UniformSeparation

variable {d : ℕ}

/-- **Uniform separation necessity**: if `{expBasisLp Ω hΩ (ξ i)}` is an `(A, B)`-Riesz sequence
on a finite-measure subset `Ω ⊆ EuclideanSpace ℝ (Fin d)`, then the frequencies `ξ` are uniformly
separated: there exists `δ > 0` such that `δ ≤ ‖ξ i - ξ j‖` for all `i ≠ j`. -/
theorem exists_pos_le_dist_of_isRieszSequence_expBasisLp {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    {ξ : ι → EuclideanSpace ℝ (Fin d)} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expBasisLp Ω hΩ (ξ i)) A B) :
    ∃ δ > 0, ∀ i j, i ≠ j → δ ≤ ‖ξ i - ξ j‖ := by
  classical
  have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (continuous_fourierMeasure (volume.restrict Ω)).continuousAt A hA
  refine ⟨δ, hδ, fun i j hij ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hclose : dist (fourierMeasure (volume.restrict Ω) (ξ i - ξ j))
      (fourierMeasure (volume.restrict Ω) 0) < A :=
    hball (by simpa [dist_zero_right] using hlt)
  have hlow : 2 * A ≤ ‖expBasisLp Ω hΩ (ξ i) - expBasisLp Ω hΩ (ξ j)‖ ^ 2 := by
    let c : ι → ℂ := fun k ↦ if k = i then 1 else -1
    have hbound := hr.le_norm_sum_sq ({i, j} : Finset ι) c
    have hsum_c : ∑ k ∈ ({i, j} : Finset ι), ‖c k‖ ^ 2 = 2 := by
      rw [Finset.sum_pair hij]; simp [c, Ne.symm hij]; norm_num
    have hsum_v : ∑ k ∈ ({i, j} : Finset ι), c k • expBasisLp Ω hΩ (ξ k) =
        expBasisLp Ω hΩ (ξ i) - expBasisLp Ω hΩ (ξ j) := by
      rw [Finset.sum_pair hij]; simp [c, Ne.symm hij, sub_eq_add_neg]
    rw [hsum_c, hsum_v] at hbound; linarith
  have hnorm_sub : ‖expBasisLp Ω hΩ (ξ i) - expBasisLp Ω hΩ (ξ j)‖ ^ 2 =
      2 * (volume.restrict Ω).real Set.univ -
        2 * (fourierMeasure (volume.restrict Ω) (ξ i - ξ j)).re := by
    rw [@norm_sub_sq ℂ, expBasisLp_eq_expCharLp, expBasisLp_eq_expCharLp, norm_expCharLp_sq,
      norm_expCharLp_sq, inner_expCharLp, neg_sub_neg]
    simp only [RCLike.re_to_complex]; ring
  have hdiff_re : (volume.restrict Ω).real Set.univ -
      (fourierMeasure (volume.restrict Ω) (ξ i - ξ j)).re < A := by
    rw [dist_eq_norm, norm_sub_rev] at hclose
    calc (volume.restrict Ω).real Set.univ -
          (fourierMeasure (volume.restrict Ω) (ξ i - ξ j)).re
        = (fourierMeasure (volume.restrict Ω) 0 -
            fourierMeasure (volume.restrict Ω) (ξ i - ξ j)).re := by
          rw [fourierMeasure_zero, Complex.sub_re, Complex.ofReal_re]
      _ ≤ ‖fourierMeasure (volume.restrict Ω) 0 -
            fourierMeasure (volume.restrict Ω) (ξ i - ξ j)‖ := Complex.re_le_norm _
      _ < A := hclose
  linarith

/-- A convergent sequence of frequencies cannot generate an exponential Riesz sequence on any
finite-measure subset `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem not_isRieszSequence_expBasisLp_of_tendsto {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {ξ : ℕ → EuclideanSpace ℝ (Fin d)} {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (ht : Tendsto ξ atTop (𝓝 ξ₀)) (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszSequence ℂ (fun n ↦ expBasisLp Ω hΩ (ξ n)) A B := by
  intro hr
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_dist_of_isRieszSequence_expBasisLp hΩ hr
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hδ
  have hclose := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hclose
  have hge := hsep N (N + 1) (Nat.ne_of_lt (Nat.lt_succ_self N))
  linarith

/-- A convergent sequence of frequencies cannot generate an exponential Riesz basis on any
finite-measure subset `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem not_isRieszBasis_expBasisLp_of_tendsto {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {ξ : ℕ → EuclideanSpace ℝ (Fin d)} {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (ht : Tendsto ξ atTop (𝓝 ξ₀)) (A B : ℝ) :
    ¬ InnerProductSpace.IsRieszBasis ℂ (fun n ↦ expBasisLp Ω hΩ (ξ n)) A B :=
  fun hb ↦ not_isRieszSequence_expBasisLp_of_tendsto hΩ ht A B
    (InnerProductSpace.isRieszBasis_iff.mp hb).1

end UniformSeparation

/-! ### 5. Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: on `centeredCube 2`,
the integer lattice yields a `(1, 1)`-Riesz basis of exponentials, whereas the injective
convergent sequence `n ↦ (n + 1)⁻¹ • e₀` fails to be an `(A, B)`-Riesz sequence for any
bounds `A, B : ℝ`. -/
theorem exists_isRieszBasis_and_not_isRieszSequence_expBasisLp_finTwo :
    (∃ ξ : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2),
      InnerProductSpace.IsRieszBasis ℂ
        (fun n ↦ expBasisLp (centeredCube 2) (by simp) (ξ n)) 1 1) ∧
    (∃ η : ℕ → EuclideanSpace ℝ (Fin 2),
      Function.Injective η ∧
      ∀ A B : ℝ, ¬ InnerProductSpace.IsRieszSequence ℂ
        (fun n ↦ expBasisLp (centeredCube 2) (by simp) (η n)) A B) := by
  refine ⟨⟨zLatticeVec, isRieszBasis_expBasisLp_centeredCube 2⟩,
    ⟨fun n ↦ ((n + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_, ?_⟩⟩
  · intro m n hmn
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hmn
    simpa [EuclideanSpace.single] using h0
  · intro A B
    have ht0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div]
    have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        atTop (𝓝 0) := by
      simpa using ht0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    exact not_isRieszSequence_expBasisLp_of_tendsto (by simp) ht A B

end Witnesses

end MeasureTheory
