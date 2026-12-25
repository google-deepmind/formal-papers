module

public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Distributions.FisherSnedecor.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Gaussian Linear-Model Projections, Sufficiency, and Linear-Quadratic Tails

Reusable finite-sample distribution theory and exponential tail inequalities for orthogonal
projections of standard isotropic Gaussian vectors $U \sim \mathcal{N}(0, I_E)$ and normal linear
models $Y = \mu + \sigma U$ on finite-dimensional real inner product spaces.

## Main declarations

- `PaperLib.Statistics.LinearModel.starProjection_sup`,
  `Submodule.starProjection_eq_add_inf_orthogonal`,
  `Submodule.norm_starProjection_le_of_le`, `Submodule.starProjection_sup_span_singleton`,
  `Submodule.starProjection_orthogonal_sup_span_singleton`,
  `Submodule.norm_sq_starProjection_orthogonal_sup_span_singleton`,
  `Submodule.norm_starProjection_orthogonal_sup_le`: orthogonal direct-sum projection additivity
  and unconditional rank-one subspace projection updates.
- `PaperLib.Statistics.LinearModel.fisherSnedecor_starProjection_ratio`,
  `ProbabilityTheory.HasLaw.fisherSnedecor_starProjection_linearModel`: Fisher--Snedecor
  $F_{d_1, d_2}$ variance-ratio laws for nested subspaces $V_1 \le V_2$.
- `ProbabilityTheory.sphereDirection_smul_of_pos_left`,
  `ProbabilityTheory.starProjection_add_norm_smul_sphereDirection`,
  `ProbabilityTheory.HasLaw.sphereDirection_orthogonalProjectionOnto_linearModel`,
  `ProbabilityTheory.HasLaw.indepFun_starProjection_norm_sphereDirection_linearModel`,
  `ProbabilityTheory.HasLaw.measureReal_linearModel_eq_integral_uniformSphereMeasure`,
  `ProbabilityTheory.HasLaw.le_measureReal_linearModel_of_uniformSphereMeasure`: Basu-type polar
  factorization of $Y = \mu + \sigma U$ into sufficient statistic $(P_V Y, \|P_{V^\perp} Y\|)$
  and independent uniform spherical residual direction.
- `ProbabilityTheory.mgf_inner_toEuclideanLin_add_inner_stdGaussian`,
  `ProbabilityTheory.HasLaw.measureReal_quad_proj_diff_add_inner_le_le_stdGaussian`,
  `ProbabilityTheory.HasLaw.measureReal_quad_proj_diff_add_inner_lt_le_stdGaussian`: exact
  eigenbasis moment-generating function of joint linear-quadratic Gaussian forms and sharp
  Loewner-determinant Chernoff tail bounds for subspace projection differences.
- `ProbabilityTheory.gaussianProjection_fin_six_witness`: concrete `EuclideanSpace ℝ (Fin 6)`
  non-vacuity witness exercising the F-law and linear-quadratic Chernoff bound.

## References

* Min-ge Xie, Peng Wang, *Repro Samples Method for Finite- and Large-Sample Inferences*,
  arXiv:2206.06421 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace MatrixOrder ENNReal

/-! ### Part 1: Orthogonal Direct-Sum Projections and Rank-One Subspace Updates -/

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Congruence helper rewriting `U.starProjection` across submodule equality without unfolding
`HasOrthogonalProjection` instances. -/
private theorem starProjection_congr {U W : Submodule ℝ E} (h : U = W) :
    U.starProjection = W.starProjection := by
  subst h
  rfl

/-- For orthogonal subspaces `U ⟂ W`, the orthogonal projector onto `U ⊔ W` is the sum of the
individual orthogonal projectors. -/
theorem _root_.PaperLib.Statistics.LinearModel.starProjection_sup {U W : Submodule ℝ E}
  (hUW : U ⟂ W) :
    (U ⊔ W).starProjection = U.starProjection + W.starProjection := by
  ext x
  simp only [FunLike.coe_add, Pi.add_apply]
  refine eq_starProjection_of_mem_orthogonal
    (add_mem (mem_sup_left (starProjection_apply_mem U x))
      (mem_sup_right (starProjection_apply_mem W x))) ?_
  rw [← inf_orthogonal, mem_inf]
  refine ⟨?_, ?_⟩
  · have h1 : x - U.starProjection x ∈ Uᗮ := sub_starProjection_mem_orthogonal x
    have h2 : W.starProjection x ∈ Uᗮ := hUW.symm (starProjection_apply_mem W x)
    simpa only [sub_add_eq_sub_sub] using sub_mem h1 h2
  · have h1 : x - W.starProjection x ∈ Wᗮ := sub_starProjection_mem_orthogonal x
    have h2 : U.starProjection x ∈ Wᗮ := hUW (starProjection_apply_mem U x)
    have hsub : x - (U.starProjection x + W.starProjection x) =
        (x - W.starProjection x) - U.starProjection x := by abel
    rw [hsub]
    exact sub_mem h1 h2

/-- When `V₁ ≤ V₂`, `V₂` decomposes orthogonally as `V₁ ⊔ (V₂ ⊓ V₁ᗮ)` and its projector splits
as `V₁.starProjection + (V₂ ⊓ V₁ᗮ).starProjection`. -/
theorem starProjection_eq_add_inf_orthogonal {V₁ V₂ : Submodule ℝ E} (hV : V₁ ≤ V₂) :
    V₂.starProjection = V₁.starProjection + (V₂ ⊓ V₁ᗮ).starProjection := by
  have hsup : V₁ ⊔ (V₂ ⊓ V₁ᗮ) = V₂ := by
    refine le_antisymm (sup_le hV inf_le_left) fun x hx ↦ ?_
    have hmem1 : V₁.starProjection x ∈ V₁ := starProjection_apply_mem V₁ x
    have hmem2 : V₁ᗮ.starProjection x ∈ V₂ ⊓ V₁ᗮ := by
      refine ⟨?_, starProjection_apply_mem V₁ᗮ x⟩
      rw [starProjection_orthogonal_val]
      exact sub_mem hx (hV hmem1)
    rw [← V₁.starProjection_add_starProjection_orthogonal x]
    exact add_mem (mem_sup_left hmem1) (mem_sup_right hmem2)
  have hortho : V₁ ⟂ (V₂ ⊓ V₁ᗮ) :=
    fun u hu w hw ↦ real_inner_comm w u ▸ (mem_orthogonal V₁ w).mp hw.2 u hu
  exact
    (starProjection_congr hsup).symm.trans (PaperLib.Statistics.LinearModel.starProjection_sup
    hortho)

/-- Monotonicity of orthogonal projection norms along nested subspaces `V₁ ≤ V₂`. -/
theorem norm_starProjection_le_of_le {V₁ V₂ : Submodule ℝ E} (hV : V₁ ≤ V₂) (x : E) :
    ‖V₁.starProjection x‖ ≤ ‖V₂.starProjection x‖ := by
  have hortho : ⟪V₁.starProjection x, (V₂ ⊓ V₁ᗮ).starProjection x⟫ = 0 :=
    (mem_orthogonal V₁ _).mp (starProjection_apply_mem (V₂ ⊓ V₁ᗮ) x).2 _
      (starProjection_apply_mem V₁ x)
  have hsq : ‖V₁.starProjection x‖ ^ 2 ≤ ‖V₂.starProjection x‖ ^ 2 := by
    rw [starProjection_eq_add_inf_orthogonal hV, add_apply, norm_add_sq_real, hortho]
    nlinarith [sq_nonneg ‖(V₂ ⊓ V₁ᗮ).starProjection x‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- Unconditional rank-one orthogonal projection update: adjoining any vector `u : E` to `V`
adds the rank-at-most-one projector onto `ℝ ∙ Vᗮ.starProjection u` (which vanishes when `u ∈ V`). -/
theorem starProjection_sup_span_singleton (V : Submodule ℝ E) (u : E) :
    (V ⊔ ℝ ∙ u).starProjection = V.starProjection + (ℝ ∙ Vᗮ.starProjection u).starProjection := by
  set w : E := Vᗮ.starProjection u
  have hsup : V ⊔ ℝ ∙ u = V ⊔ ℝ ∙ w := by
    have hu : u = V.starProjection u + w :=
      (V.starProjection_add_starProjection_orthogonal u).symm
    apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      rw [hu]
      exact add_mem (mem_sup_left (starProjection_apply_mem V u))
        (mem_sup_right (mem_span_singleton_self w))
    · refine sup_le le_sup_left (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
      have hw : w = u - V.starProjection u := starProjection_orthogonal_val u
      rw [hw]
      exact sub_mem (mem_sup_right (mem_span_singleton_self u))
        (mem_sup_left (starProjection_apply_mem V u))
  have hortho : V ⟂ (ℝ ∙ w) := by
    intro v hv z hz
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
    rw [real_inner_smul_left, real_inner_comm,
      (mem_orthogonal V w).mp (starProjection_apply_mem Vᗮ u) v hv, mul_zero]
  exact
    (starProjection_congr hsup).trans (PaperLib.Statistics.LinearModel.starProjection_sup hortho)

/-- Unconditional rank-one residual projection update: the orthogonal projector onto
`(V ⊔ ℝ ∙ u)ᗮ` subtracts `(ℝ ∙ Vᗮ.starProjection u).starProjection` from `Vᗮ.starProjection`. -/
theorem starProjection_orthogonal_sup_span_singleton (V : Submodule ℝ E) (u : E) :
    (V ⊔ ℝ ∙ u)ᗮ.starProjection = Vᗮ.starProjection - (ℝ ∙ Vᗮ.starProjection u).starProjection := by
  rw [starProjection_orthogonal, starProjection_sup_span_singleton, starProjection_orthogonal]
  abel

/-- Pythagorean residual norm-squared update when adjoining `u` to `V`. -/
theorem norm_sq_starProjection_orthogonal_sup_span_singleton (V : Submodule ℝ E) (u x : E) :
    ‖(V ⊔ ℝ ∙ u)ᗮ.starProjection x‖ ^ 2 =
      ‖Vᗮ.starProjection x‖ ^ 2 - ‖(ℝ ∙ Vᗮ.starProjection u).starProjection x‖ ^ 2 := by
  have hsum : Vᗮ.starProjection x =
      (V ⊔ ℝ ∙ u)ᗮ.starProjection x + (ℝ ∙ Vᗮ.starProjection u).starProjection x := by
    rw [starProjection_orthogonal_sup_span_singleton, sub_apply, sub_add_cancel]
  have hortho : ⟪(V ⊔ ℝ ∙ u)ᗮ.starProjection x,
      (ℝ ∙ Vᗮ.starProjection u).starProjection x⟫ = 0 := by
    have hle' : ℝ ∙ Vᗮ.starProjection u ≤ V ⊔ ℝ ∙ u := by
      rw [Submodule.span_singleton_le_iff_mem, starProjection_orthogonal_val]
      exact sub_mem (mem_sup_right (mem_span_singleton_self u))
        (mem_sup_left (starProjection_apply_mem V u))
    have hmem : (V ⊔ ℝ ∙ u)ᗮ.starProjection x ∈ (ℝ ∙ Vᗮ.starProjection u)ᗮ :=
      orthogonal_le hle' (starProjection_apply_mem (V ⊔ ℝ ∙ u)ᗮ x)
    rw [real_inner_comm]
    exact (mem_orthogonal _ _).mp hmem _ (starProjection_apply_mem _ x)
  have hpyth : ‖Vᗮ.starProjection x‖ ^ 2 =
      ‖(V ⊔ ℝ ∙ u)ᗮ.starProjection x‖ ^ 2 + ‖(ℝ ∙ Vᗮ.starProjection u).starProjection x‖ ^ 2 := by
    rw [hsum, norm_add_sq_real, hortho]
    ring
  linarith

/-- Projecting onto `(V ⊔ ℝ ∙ u)ᗮ` never exceeds projecting onto `(ℝ ∙ u)ᗮ` in norm. -/
theorem norm_starProjection_orthogonal_sup_le (V : Submodule ℝ E) (u x : E) :
    ‖(V ⊔ ℝ ∙ u)ᗮ.starProjection x‖ ≤ ‖(ℝ ∙ u)ᗮ.starProjection x‖ :=
  norm_starProjection_le_of_le (orthogonal_le le_sup_right) x

end Submodule

/-! ### Part 2: Nested Subspace Projection Fisher--Snedecor Laws -/

namespace ProbabilityTheory

section NestedFLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}

/-- For a standard Gaussian vector `U` and subspaces `V₁, V₂` with positive dimensions
`finrank (V₂ ⊓ V₁ᗮ) > 0` and `finrank V₂ᗮ > 0`, the mean-square projection ratio onto `V₂ ⊓ V₁ᗮ`
and `V₂ᗮ` follows the Fisher--Snedecor law
`fisherSnedecorMeasure (finrank (V₂ ⊓ V₁ᗮ)) (finrank V₂ᗮ)`. -/
theorem _root_.PaperLib.Statistics.LinearModel.fisherSnedecor_starProjection_ratio
    (hU : HasLaw U (stdGaussian E) P) {V₁ V₂ : Submodule ℝ E}
    (hd₁ : 0 < Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) (hd₂ : 0 < Module.finrank ℝ ↥(V₂ᗮ)) :
    HasLaw
      (fun ω ↦ (‖(V₂ ⊓ V₁ᗮ).starProjection (U ω)‖ ^ 2 / Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) /
        (‖V₂ᗮ.starProjection (U ω)‖ ^ 2 / Module.finrank ℝ ↥(V₂ᗮ)))
      (fisherSnedecorMeasure (Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) (Module.finrank ℝ ↥(V₂ᗮ))) P := by
  let K : Bool → Submodule ℝ E := fun b ↦ if b then V₂ ⊓ V₁ᗮ else V₂ᗮ
  have hortho12 : (V₂ ⊓ V₁ᗮ) ⟂ V₂ᗮ :=
    fun u hu w hw ↦ real_inner_comm w u ▸ (Submodule.mem_orthogonal V₂ w).mp hw u hu.1
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hortho12.symm
    · exact hortho12
    · exact absurd rfl hij
  have hindep : IndepFun
      (fun ω ↦ ‖(V₂ ⊓ V₁ᗮ).orthogonalProjectionOnto (U ω)‖ ^ 2)
      (fun ω ↦ ‖V₂ᗮ.orthogonalProjectionOnto (U ω)‖ ^ 2) P := by
    simpa [K] using
      (hU.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian K hK).indepFun
        (by decide : true ≠ false)
  have hlaw1 := hU.norm_sq_orthogonalProjectionOnto_stdGaussian (V₂ ⊓ V₁ᗮ)
  have hlaw2 := hU.norm_sq_orthogonalProjectionOnto_stdGaussian V₂ᗮ
  have hF := hasLaw_fisherSnedecor_of_chiSquared
    (Nat.cast_pos.mpr hd₁) (Nat.cast_pos.mpr hd₂) hindep hlaw1 hlaw2
  simpa only [Submodule.starProjection_apply, Submodule.norm_coe] using hF

/-- Scale and null-hypothesis location invariance of the nested projection F-ratio in the linear
model `Y = μ + σ • U` when `μ ∈ V₁`, `V₁ ≤ V₂`, and `σ ≠ 0`. -/
theorem HasLaw.fisherSnedecor_starProjection_linearModel
    (hU : HasLaw U (stdGaussian E) P) {V₁ V₂ : Submodule ℝ E} (hV : V₁ ≤ V₂)
    {μ : E} (hμ : μ ∈ V₁) {σ : ℝ} (hσ : σ ≠ 0)
    (hd₁ : 0 < Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) (hd₂ : 0 < Module.finrank ℝ ↥(V₂ᗮ)) :
    HasLaw
      (fun ω ↦
        (‖(V₂ ⊓ V₁ᗮ).starProjection (μ + σ • U ω)‖ ^ 2 / Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) /
          (‖V₂ᗮ.starProjection (μ + σ • U ω)‖ ^ 2 / Module.finrank ℝ ↥(V₂ᗮ)))
      (fisherSnedecorMeasure (Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) (Module.finrank ℝ ↥(V₂ᗮ))) P := by
  have hμ₁ : (V₂ ⊓ V₁ᗮ).starProjection μ = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro z hz
    exact real_inner_comm μ z ▸ (Submodule.mem_orthogonal V₁ z).mp hz.2 μ hμ
  have hμ₂ : V₂ᗮ.starProjection μ = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (hV hμ)
  have heq : (fun ω ↦
        (‖(V₂ ⊓ V₁ᗮ).starProjection (μ + σ • U ω)‖ ^ 2 / (Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ) : ℝ)) /
          (‖V₂ᗮ.starProjection (μ + σ • U ω)‖ ^ 2 / (Module.finrank ℝ ↥(V₂ᗮ) : ℝ))) =
      fun ω ↦
        (‖(V₂ ⊓ V₁ᗮ).starProjection (U ω)‖ ^ 2 / (Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ) : ℝ)) /
          (‖V₂ᗮ.starProjection (U ω)‖ ^ 2 / (Module.finrank ℝ ↥(V₂ᗮ) : ℝ)) := by
    funext ω
    rw [map_add, map_smul, hμ₁, zero_add, map_add, map_smul, hμ₂, zero_add,
      norm_smul, norm_smul, Real.norm_eq_abs]
    have h1 : (|σ| * ‖(V₂ ⊓ V₁ᗮ).starProjection (U ω)‖) ^ 2 =
        σ ^ 2 * ‖(V₂ ⊓ V₁ᗮ).starProjection (U ω)‖ ^ 2 := by rw [mul_pow, sq_abs]
    have h2 : (|σ| * ‖V₂ᗮ.starProjection (U ω)‖) ^ 2 =
        σ ^ 2 * ‖V₂ᗮ.starProjection (U ω)‖ ^ 2 := by rw [mul_pow, sq_abs]
    rw [h1, h2, mul_div_assoc (σ ^ 2) _ (Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ) : ℝ),
      mul_div_assoc (σ ^ 2) _ (Module.finrank ℝ ↥V₂ᗮ : ℝ),
      mul_div_mul_left _ _ (pow_ne_zero 2 hσ)]
  rw [heq]
  exact (PaperLib.Statistics.LinearModel.fisherSnedecor_starProjection_ratio hU) hd₁ hd₂

end NestedFLaw

/-! ### Part 3: Linear-Model Sufficiency, Ancillarity, and Spherical Conditioning -/

section SufficiencyAncillarity

/-- Positive scalar multiplication leaves `sphereDirection` invariant everywhere, including at the
origin where both sides evaluate to the base point `e`. -/
@[simp, grind =]
theorem sphereDirection_smul_of_pos_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : sphere (0 : F) 1) {σ : ℝ} (hσ : 0 < σ) (x : F) :
    sphereDirection e (σ • x) = sphereDirection e x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < σ * ‖x‖ := mul_pos hσ (norm_pos_iff.mpr hx)
    have hdecomp : σ • x = (σ * ‖x‖) • (sphereDirection e x : F) := by
      rw [← smul_smul, norm_smul_sphereDirection]
    rw [hdecomp, sphereDirection_smul_of_pos e hpos]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unconditional polar-orthogonal decomposition of any vector `y : E` into its subspace
projection `V.starProjection y` plus its residual norm times its residual spherical direction. -/
theorem starProjection_add_norm_smul_sphereDirection (V : Submodule ℝ E)
    (e : sphere (0 : Vᗮ) 1) (y : E) :
    y = V.starProjection y +
      ‖Vᗮ.starProjection y‖ • ((sphereDirection e (Vᗮ.orthogonalProjectionOnto y) : Vᗮ) : E) := by
  have hrad : (‖Vᗮ.orthogonalProjectionOnto y‖ •
      (sphereDirection e (Vᗮ.orthogonalProjectionOnto y) : Vᗮ) : Vᗮ) =
      Vᗮ.orthogonalProjectionOnto y :=
    norm_smul_sphereDirection e (Vᗮ.orthogonalProjectionOnto y)
  have hcoe : ‖Vᗮ.starProjection y‖ •
      ((sphereDirection e (Vᗮ.orthogonalProjectionOnto y) : Vᗮ) : E) =
      Vᗮ.starProjection y := by
    calc
      ‖Vᗮ.starProjection y‖ • ((sphereDirection e (Vᗮ.orthogonalProjectionOnto y) : Vᗮ) : E)
          = ((‖Vᗮ.orthogonalProjectionOnto y‖ •
              (sphereDirection e (Vᗮ.orthogonalProjectionOnto y) : Vᗮ) : Vᗮ) : E) := by
            simp only [Submodule.starProjection_apply, Submodule.norm_coe, Submodule.coe_smul]
      _ = Vᗮ.starProjection y := by rw [hrad, Submodule.starProjection_apply]
  rw [hcoe, Submodule.starProjection_add_starProjection_orthogonal]

section MeasurableLinearModel

variable [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}

/-- Joint product law of the linear-model sufficient statistic
`(V.starProjection (Y ω), ‖Vᗮ.starProjection (Y ω)‖)` and the ancillary residual direction
`sphereDirection e (Vᗮ.orthogonalProjectionOnto (Y ω))` for `Y ω = μ + σ • U ω`. -/
private theorem HasLaw.prod_starProjection_norm_sphereDirection_linearModel
    (hU : HasLaw U (stdGaussian E) P) (V : Submodule ℝ E) (e : sphere (0 : Vᗮ) 1)
    {μ : E} (hμ : μ ∈ V) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw
      (fun ω ↦
        ((V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖),
          sphereDirection e (Vᗮ.orthogonalProjectionOnto (μ + σ • U ω))))
      ((P.map (fun ω ↦ (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖))).prod
        (uniformSphereMeasure Vᗮ)) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let _ : Nontrivial Vᗮ := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  let K : Bool → Submodule ℝ E := fun b ↦ if b then V else Vᗮ
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact V.isOrtho_orthogonal_right.symm
    · exact V.isOrtho_orthogonal_right
    · exact absurd rfl hij
  have hindep12 : IndepFun
      (fun ω ↦ V.orthogonalProjectionOnto (U ω))
      (fun ω ↦ Vᗮ.orthogonalProjectionOnto (U ω)) P := by
    simpa [K] using
      (hU.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).indepFun
        (by decide : true ≠ false)
  have hpair : HasLaw
      (fun ω ↦ (V.orthogonalProjectionOnto (U ω), Vᗮ.orthogonalProjectionOnto (U ω)))
      ((stdGaussian V).prod (stdGaussian Vᗮ)) P :=
    hindep12.hasLaw_prod (hU.orthogonalProjectionOnto_stdGaussian V)
      (hU.orthogonalProjectionOnto_stdGaussian Vᗮ)
  set φ₁ : V → E := fun z₁ ↦ μ + σ • (z₁ : E)
  set φ₂ : Vᗮ → ℝ × sphere (0 : Vᗮ) 1 := fun z₂ ↦ (σ * ‖z₂‖, sphereDirection e z₂)
  set ν₁ : Measure E := (stdGaussian V).map φ₁
  set ν₂ : Measure ℝ := (chiMeasure (Module.finrank ℝ Vᗮ) 1).map (σ * ·)
  let _ : IsProbabilityMeasure (chiMeasure (Module.finrank ℝ Vᗮ) 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hpolar : (stdGaussian Vᗮ).map φ₂ = ν₂.prod (uniformSphereMeasure Vᗮ) := by
    have hswap : (stdGaussian Vᗮ).map (fun z : Vᗮ ↦ (‖z‖, sphereDirection e z)) =
        (chiMeasure (Module.finrank ℝ Vᗮ) 1).prod (uniformSphereMeasure Vᗮ) := by
      have h0 := congrArg (Measure.map Prod.swap) (stdGaussian_map_sphereDirection_prod_norm e)
      rwa [Measure.map_map measurable_swap
        ((measurable_sphereDirection e).prodMk measurable_norm), Measure.prod_swap] at h0
    have hcomp : φ₂ = Prod.map (σ * ·) id ∘ (fun z : Vᗮ ↦ (‖z‖, sphereDirection e z)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hswap,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  set Ψ : V × Vᗮ → (E × ℝ) × sphere (0 : Vᗮ) 1 :=
    fun p ↦ ((φ₁ p.1, σ * ‖p.2‖), sphereDirection e p.2)
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hΨ_map : ((stdGaussian V).prod (stdGaussian Vᗮ)).map Ψ =
      (ν₁.prod ν₂).prod (uniformSphereMeasure Vᗮ) := by
    have hcomp : Ψ = MeasurableEquiv.prodAssoc.symm ∘ Prod.map φ₁ φ₂ := rfl
    have hassoc : (ν₁.prod (ν₂.prod (uniformSphereMeasure Vᗮ))).map
        MeasurableEquiv.prodAssoc.symm = (ν₁.prod ν₂).prod (uniformSphereMeasure Vᗮ) := by
      rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
      simp
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hpolar, hassoc]
  have hμV : V.starProjection μ = μ := Submodule.starProjection_eq_self_iff.mpr hμ
  have hμVperp : Vᗮ.orthogonalProjectionOnto μ = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hμ
  have hWD_eq : (fun ω ↦
        ((V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖),
          sphereDirection e (Vᗮ.orthogonalProjectionOnto (μ + σ • U ω)))) =
      Ψ ∘ (fun ω ↦ (V.orthogonalProjectionOnto (U ω), Vᗮ.orthogonalProjectionOnto (U ω))) := by
    funext ω
    simp only [Function.comp_apply, Ψ, φ₁]
    have h1 : V.starProjection (μ + σ • U ω) =
        μ + σ • (V.orthogonalProjectionOnto (U ω) : E) := by
      rw [map_add, map_smul, hμV, Submodule.starProjection_apply]
    have h2 : Vᗮ.orthogonalProjectionOnto (μ + σ • U ω) =
        σ • Vᗮ.orthogonalProjectionOnto (U ω) := by
      rw [map_add, map_smul, hμVperp, zero_add]
    have h3 : ‖Vᗮ.starProjection (μ + σ • U ω)‖ =
        σ * ‖Vᗮ.orthogonalProjectionOnto (U ω)‖ := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe, h2, norm_smul,
        Real.norm_of_nonneg hσ.le]
    rw [h1, h3, h2, sphereDirection_smul_of_pos_left e hσ]
  have hjoint : HasLaw
      (fun ω ↦
        ((V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖),
          sphereDirection e (Vᗮ.orthogonalProjectionOnto (μ + σ • U ω))))
      ((ν₁.prod ν₂).prod (uniformSphereMeasure Vᗮ)) P := by
    rw [hWD_eq]
    exact (HasLaw.mk hΨ_meas.aemeasurable hΨ_map).comp hpair
  have hW_map : P.map (fun ω ↦ (V.starProjection (μ + σ • U ω),
      ‖Vᗮ.starProjection (μ + σ • U ω)‖)) = ν₁.prod ν₂ := by
    have hfst := (MeasureTheory.measurePreserving_fst
      (μ := ν₁.prod ν₂) (ν := uniformSphereMeasure Vᗮ)).hasLaw.fun_comp hjoint
    exact hfst.map_eq
  rwa [hW_map]

/-- In the normal linear model `Y = μ + σ • U` with `μ ∈ V` and `0 < σ`, the normalized residual
direction `sphereDirection e (Vᗮ.orthogonalProjectionOnto (Y ω))` is pivotal with exact law
`uniformSphereMeasure Vᗮ`. -/
theorem HasLaw.sphereDirection_orthogonalProjectionOnto_linearModel
    (hU : HasLaw U (stdGaussian E) P) (V : Submodule ℝ E) (e : sphere (0 : Vᗮ) 1)
    {μ : E} (hμ : μ ∈ V) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun ω ↦ sphereDirection e (Vᗮ.orthogonalProjectionOnto (μ + σ • U ω)))
      (uniformSphereMeasure Vᗮ) P := by
  have hμVperp : Vᗮ.orthogonalProjectionOnto μ = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hμ
  have heq : (fun ω ↦ sphereDirection e (Vᗮ.orthogonalProjectionOnto (μ + σ • U ω))) =
      fun ω ↦ sphereDirection e (Vᗮ.orthogonalProjectionOnto (U ω)) := by
    funext ω
    rw [map_add, map_smul, hμVperp, zero_add, sphereDirection_smul_of_pos_left e hσ]
  rw [heq]
  exact (hU.orthogonalProjectionOnto_stdGaussian Vᗮ).sphereDirection_stdGaussian e

/-- Basu-type independence in the normal linear model `Y = μ + σ • U` (`μ ∈ V`, `0 < σ`):
the sufficient statistic `(V.starProjection (Y ω), ‖Vᗮ.starProjection (Y ω)‖)` and the ancillary
residual direction `sphereDirection e (Vᗮ.orthogonalProjectionOnto (Y ω))` are independent. -/
theorem HasLaw.indepFun_starProjection_norm_sphereDirection_linearModel
    (hU : HasLaw U (stdGaussian E) P) (V : Submodule ℝ E) (e : sphere (0 : Vᗮ) 1)
    {μ : E} (hμ : μ ∈ V) {σ : ℝ} (hσ : 0 < σ) :
    IndepFun
      (fun ω ↦ (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖))
      (fun ω ↦ sphereDirection e (Vᗮ.orthogonalProjectionOnto (μ + σ • U ω))) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let _ : Nontrivial Vᗮ := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have hjoint := hU.prod_starProjection_norm_sphereDirection_linearModel V e hμ hσ
  have hW : HasLaw
      (fun ω ↦ (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖))
      (P.map (fun ω ↦ (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖))) P :=
    ⟨by fun_prop, rfl⟩
  have hD := hU.sphereDirection_orthogonalProjectionOnto_linearModel V e hμ hσ
  exact (indepFun_iff_hasLaw_prodMk_prod hW hD).2 hjoint

/-- Spherical conditioning identity in the normal linear model `Y = μ + σ • U`: the probability
that `f (Y ω)` lies in a sufficient-statistic-indexed region `B (W ω)` equals the expectation over
`W` of the conditional uniform-sphere probability along `Vᗮ`. -/
theorem HasLaw.measureReal_linearModel_eq_integral_uniformSphereMeasure
    {α : Type*} (hU : HasLaw U (stdGaussian E) P) (V : Submodule ℝ E) (e : sphere (0 : Vᗮ) 1)
    {μ : E} (hμ : μ ∈ V) {σ : ℝ} (hσ : 0 < σ)
    (f : E → α) (B : E × ℝ → Set α)
    (hS : MeasurableSet
      {p : (E × ℝ) × sphere (0 : Vᗮ) 1 | f (p.1.1 + p.1.2 • ((p.2 : Vᗮ) : E)) ∈ B p.1}) :
    P.real {ω | f (μ + σ • U ω) ∈
        B (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖)} =
      ∫ w, (uniformSphereMeasure Vᗮ).real {d | f (w.1 + w.2 • ((d : Vᗮ) : E)) ∈ B w}
        ∂(P.map (fun ω ↦ (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖))) := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let _ : Nontrivial Vᗮ := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  set W : Ω → E × ℝ :=
    fun ω ↦ (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖)
  set D : Ω → sphere (0 : Vᗮ) 1 :=
    fun ω ↦ sphereDirection e (Vᗮ.orthogonalProjectionOnto (μ + σ • U ω))
  set S : Set ((E × ℝ) × sphere (0 : Vᗮ) 1) :=
    {p | f (p.1.1 + p.1.2 • ((p.2 : Vᗮ) : E)) ∈ B p.1}
  have hjoint : HasLaw (fun ω ↦ (W ω, D ω)) ((P.map W).prod (uniformSphereMeasure Vᗮ)) P :=
    hU.prod_starProjection_norm_sphereDirection_linearModel V e hμ hσ
  have hevent : {ω | f (μ + σ • U ω) ∈ B (W ω)} = (fun ω ↦ (W ω, D ω)) ⁻¹' S := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, S, W, D]
    rw [← starProjection_add_norm_smul_sphereDirection V e (μ + σ • U ω)]
  have hmeas_WD : AEMeasurable (fun ω ↦ (W ω, D ω)) P := hjoint.aemeasurable
  rw [hevent, measureReal_def, ← Measure.map_apply_of_aemeasurable hmeas_WD hS, hjoint.map_eq,
    Measure.prod_apply hS]
  have hmeas_sec : AEMeasurable (fun w : E × ℝ ↦ (uniformSphereMeasure Vᗮ) (Prod.mk w ⁻¹' S))
      (P.map W) :=
    (measurable_measure_prodMk_left hS).aemeasurable
  have hfin : ∀ᵐ w ∂(P.map W), (uniformSphereMeasure Vᗮ) (Prod.mk w ⁻¹' S) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _
  rw [← integral_toReal hmeas_sec hfin]
  rfl

/-- Uniform conditional coverage transfer in the normal linear model `Y = μ + σ • U`: if every
sufficient-statistic fiber `(w.1, w.2)` has `uniformSphereMeasure Vᗮ` mass at least `α₀`, then
the unconditional `P.real` coverage probability is at least `α₀`. -/
theorem HasLaw.le_measureReal_linearModel_of_uniformSphereMeasure
    {α : Type*} (hU : HasLaw U (stdGaussian E) P) (V : Submodule ℝ E) (e : sphere (0 : Vᗮ) 1)
    {μ : E} (hμ : μ ∈ V) {σ : ℝ} (hσ : 0 < σ)
    (f : E → α) (B : E × ℝ → Set α)
    (hS : MeasurableSet
      {p : (E × ℝ) × sphere (0 : Vᗮ) 1 | f (p.1.1 + p.1.2 • ((p.2 : Vᗮ) : E)) ∈ B p.1})
    {α₀ : ℝ}
    (hcov : ∀ w : E × ℝ,
      α₀ ≤ (uniformSphereMeasure Vᗮ).real {d | f (w.1 + w.2 • ((d : Vᗮ) : E)) ∈ B w}) :
    α₀ ≤ P.real {ω | f (μ + σ • U ω) ∈
        B (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖)} := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let _ : Nontrivial Vᗮ := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  set W : Ω → E × ℝ :=
    fun ω ↦ (V.starProjection (μ + σ • U ω), ‖Vᗮ.starProjection (μ + σ • U ω)‖)
  rw [hU.measureReal_linearModel_eq_integral_uniformSphereMeasure V e hμ hσ f B hS]
  have hint : Integrable
      (fun w : E × ℝ ↦ (uniformSphereMeasure Vᗮ).real {d | f (w.1 + w.2 • ((d : Vᗮ) : E)) ∈ B w})
      (P.map W) := by
    refine Integrable.of_mem_Icc 0 1 ?_
      (Filter.Eventually.of_forall fun w ↦ ⟨measureReal_nonneg,
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩)
    exact (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS)).aemeasurable
  calc
    α₀ = ∫ _, α₀ ∂(P.map W) := by simp
    _ ≤ ∫ w, (uniformSphereMeasure Vᗮ).real {d | f (w.1 + w.2 • ((d : Vᗮ) : E)) ∈ B w}
          ∂(P.map W) :=
      integral_mono (integrable_const α₀) hint hcov

end MeasurableLinearModel

end SufficiencyAncillarity

/-! ### Part 4: Joint Linear-Quadratic Gaussian MGF and Subspace Projection-Difference Tail -/

section LinearQuadraticChernoff

/-- One-dimensional standard Gaussian moment-generating function of a general quadratic-linear
polynomial `a * x ^ 2 + β * x` for `2 * t * a < 1`. -/
private theorem mgf_mul_sq_add_mul_gaussianReal {a β t : ℝ} (ht : 2 * t * a < 1) :
    mgf (fun x : ℝ ↦ a * x ^ 2 + β * x) (gaussianReal 0 1) t =
      (1 - 2 * t * a) ^ (-1 / 2 : ℝ) * exp (t ^ 2 * β ^ 2 / (2 * (1 - 2 * t * a))) := by
  set q : ℝ := 1 - 2 * t * a
  have hq : 0 < q := by dsimp [q]; linarith
  have hcomplete (x : ℝ) :
      -(x - 0) ^ 2 / 2 + t * (a * x ^ 2 + β * x) =
        -(q / 2) * (x - t * β / q) ^ 2 + t ^ 2 * β ^ 2 / (2 * q) := by
    dsimp [q]
    field_simp [hq.ne']
    ring
  rw [mgf, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul]
  simp_rw [mul_assoc, ← exp_add, hcomplete, exp_add]
  rw [integral_const_mul, integral_mul_const]
  have hshift : (∫ x : ℝ, exp (-(q / 2) * (x - t * β / q) ^ 2)) = sqrt (π / (q / 2)) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self
        (fun x : ℝ ↦ exp (-(q / 2) * x ^ 2)) (-(t * β / q))).trans (integral_gaussian _)
  rw [hshift]
  have hfactor : (1 / sqrt (2 * π)) * sqrt (π / (q / 2)) = q ^ (-1 / 2 : ℝ) := by
    have hdiv : π / (q / 2) = (2 * π) / q := by field_simp
    have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [hdiv, sqrt_div (mul_nonneg (by positivity) pi_pos.le),
      hneg, Real.rpow_neg hq.le, ← sqrt_eq_rpow]
    have hp : sqrt (2 * π) ≠ 0 := ne_of_gt (sqrt_pos.2 (by positivity))
    field_simp
  simpa only [one_div, mul_assoc] using
    congrArg (fun c ↦ c * exp (t ^ 2 * β ^ 2 / (2 * q))) hfactor

/-- Exact moment-generating function of the joint quadratic-linear observable
`x ↦ ⟪x, M.toEuclideanLin x⟫ + ⟪x, w⟫` of a standard Gaussian vector on `EuclideanSpace ℝ ι`,
diagonalized in the orthonormal eigenbasis of a real symmetric matrix `M`. -/
theorem mgf_inner_toEuclideanLin_add_inner_stdGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (w : EuclideanSpace ℝ ι) {t : ℝ}
    (ht : ∀ j, 2 * t * hM.eigenvalues j < 1) :
    mgf (fun x ↦ ⟪x, M.toEuclideanLin x⟫ + ⟪x, w⟫) (stdGaussian (EuclideanSpace ℝ ι)) t =
      (∏ j, (1 - 2 * t * hM.eigenvalues j) ^ (-1 / 2 : ℝ)) *
        exp ((t ^ 2 / 2) *
          ∑ j, ⟪hM.eigenvectorBasis j, w⟫ ^ 2 / (1 - 2 * t * hM.eigenvalues j)) := by
  let b := hM.eigenvectorBasis
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    mgf_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), Function.comp_def]
  have hform (c : ι → ℝ) :
      ⟪∑ j, c j • b j, M.toEuclideanLin (∑ j, c j • b j)⟫ + ⟪∑ j, c j • b j, w⟫ =
        ∑ j, (hM.eigenvalues j * c j ^ 2 + ⟪b j, w⟫ * c j) := by
    have hq := hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] at hq
    rw [hq, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  simp_rw [hform]
  rw [TauCeti.mgf_sum_pi fun j (u : ℝ) ↦ hM.eigenvalues j * u ^ 2 + ⟪b j, w⟫ * u]
  calc
    (∏ j, mgf (fun u : ℝ ↦ hM.eigenvalues j * u ^ 2 + ⟪b j, w⟫ * u) (gaussianReal 0 1) t)
        = ∏ j, ((1 - 2 * t * hM.eigenvalues j) ^ (-1 / 2 : ℝ) *
            exp (t ^ 2 * ⟪b j, w⟫ ^ 2 / (2 * (1 - 2 * t * hM.eigenvalues j)))) :=
      Finset.prod_congr rfl fun j _ ↦ mgf_mul_sq_add_mul_gaussianReal (ht j)
    _ = (∏ j, (1 - 2 * t * hM.eigenvalues j) ^ (-1 / 2 : ℝ)) *
          exp ((t ^ 2 / 2) * ∑ j, ⟪b j, w⟫ ^ 2 / (1 - 2 * t * hM.eigenvalues j)) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : 1 - 2 * t * hM.eigenvalues j ≠ 0 := by linarith [ht j]
      field_simp [hne]

/-- Inner product of `x` with its orthogonal projection `W.starProjection x` equals
`‖W.starProjection x‖ ^ 2`. -/
private theorem inner_starProjection_right_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) (x : E) :
    ⟪x, W.starProjection x⟫ = ‖W.starProjection x‖ ^ 2 := by
  have h := W.re_inner_starProjection_eq_normSq x
  simp only [RCLike.re_to_real, Submodule.starProjection_apply] at h
  rw [real_inner_comm, ← Submodule.starProjection_apply] at h
  rw [Submodule.starProjection_apply, Submodule.norm_coe, ← Submodule.starProjection_apply]
  exact h

/-- Determinant of `1 - r • W.starProjection` on `EuclideanSpace ℝ ι` equals
`(1 - r) ^ finrank W`. -/
private theorem det_one_sub_smul_starProjection
    {ι : Type*} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)) (r : ℝ) :
    ((1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) - r • W.starProjection).det =
      (1 - r) ^ Module.finrank ℝ W := by
  classical
  let bW := Module.finBasis ℝ W
  let bWp := Module.finBasis ℝ Wᗮ
  let e : (W × Wᗮ) ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
  let b : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ
      (EuclideanSpace ℝ ι) := (bW.prod bWp).map e
  set L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    ((1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) - r • W.starProjection).toLinearMap
  have hL_apply (z : EuclideanSpace ℝ ι) : L z = z - r • W.starProjection z := rfl
  have hL_inl (i : Fin (Module.finrank ℝ W)) :
      L (b (Sum.inl i)) = (1 - r) • b (Sum.inl i) := by
    have hmem : b (Sum.inl i) ∈ W := by
      rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
        Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
        ZeroMemClass.coe_zero, add_zero]
      exact (bW i).property
    have hproj : W.starProjection (b (Sum.inl i)) = b (Sum.inl i) :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hL_apply, hproj, sub_smul, one_smul]
  have hL_inr (j : Fin (Module.finrank ℝ Wᗮ)) :
      L (b (Sum.inr j)) = b (Sum.inr j) := by
    have hmem : b (Sum.inr j) ∈ Wᗮ := by
      rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
        Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd,
        ZeroMemClass.coe_zero, zero_add]
      exact (bWp j).property
    have hproj : W.starProjection (b (Sum.inr j)) = 0 :=
      (W.starProjection_apply_eq_zero_iff).mpr hmem
    rw [hL_apply, hproj, smul_zero, sub_zero]
  have hmat : LinearMap.toMatrix b b L =
      Matrix.diagonal (Sum.elim (fun _ ↦ 1 - r) (fun _ ↦ (1 : ℝ))) := by
    ext k m
    cases m with
    | inl i =>
      rw [LinearMap.toMatrix_apply, hL_inl i, map_smul, b.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Matrix.diagonal_apply]
      by_cases hkm : k = Sum.inl i
      · subst hkm; simp
      · simp [hkm]
    | inr j =>
      rw [LinearMap.toMatrix_apply, hL_inr j, b.repr_self, Matrix.diagonal_apply]
      by_cases hkm : k = Sum.inr j
      · subst hkm; simp
      · simp [hkm]
  have hdet_eq : ((1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) - r • W.starProjection).det =
      LinearMap.det L := rfl
  rw [hdet_eq, ← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  simp

/-- Symmetric matrix representation of a self-adjoint operator on `EuclideanSpace ℝ ι`. -/
private theorem isHermitian_toEuclideanCLM_symm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hT : IsSelfAdjoint T) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm T).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star]
  exact congrArg _ hT.star_eq

/-- Positive-semidefinite matrix characterization from nonnegative Euclidean inner products. -/
private theorem posSemidef_toEuclideanCLM_symm_of_inner_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hT : IsSelfAdjoint T)
    (hpos : ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪x, T x⟫) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm T).PosSemidef := by
  set A : Matrix ι ι ℝ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm T
  have hA : A.IsHermitian := isHermitian_toEuclideanCLM_symm hT
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro j
  have heig := hA.toEuclideanLin_eigenvectorBasis j
  simp only [RCLike.ofReal_real_eq_id, id_eq] at heig
  have hTA : ∀ x, A.toEuclideanLin x = T x := fun x ↦ by
    rw [← Matrix.toEuclideanCLM_apply, StarAlgEquiv.apply_symm_apply]
  have hnorm : ⟪hA.eigenvectorBasis j, hA.eigenvectorBasis j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.norm_eq_one j, one_pow]
  have h0 : 0 ≤ ⟪hA.eigenvectorBasis j, A.toEuclideanLin (hA.eigenvectorBasis j)⟫ := by
    rw [hTA]
    exact hpos _
  rw [heig, real_inner_smul_right, hnorm, mul_one] at h0
  exact h0

/-- **Joint Gaussian Linear-Quadratic Subspace Projection-Difference Chernoff Bound (`≤ 0`)**:
for `U ~ N(0, I)` on `EuclideanSpace ℝ ι`, subspaces `R ≤ K` and `R ≤ K₀`, `v ∈ Kᗮ`, `0 < σ`,
`0 < r < 1`, and `c : ℝ`, the nonpositive lower tail of
`‖v‖² + 2 σ ⟪U, v⟫ - σ² (‖K.starProjection U‖² - ‖K₀.starProjection U‖²) + c ≤ 0` is bounded by
`(1 - r) ^ (-finrank (K ⊓ Rᗮ) / 2) * exp (-(r / (2 σ²)) * ((1 - r) ‖v‖² + c))`. -/
theorem HasLaw.measureReal_quad_proj_diff_add_inner_le_le_stdGaussian
    {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P)
    {R K K₀ : Submodule ℝ (EuclideanSpace ℝ ι)} (hRK : R ≤ K) (hRK₀ : R ≤ K₀)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ Kᗮ)
    {σ r : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r) (hr₁ : r < 1) (c : ℝ) :
    P.real {ω | ‖v‖ ^ 2 + 2 * σ * ⟪U ω, v⟫ -
        σ ^ 2 * (‖K.starProjection (U ω)‖ ^ 2 - ‖K₀.starProjection (U ω)‖ ^ 2) + c ≤ 0} ≤
      (1 - r) ^ (-(Module.finrank ℝ ↥(K ⊓ Rᗮ) : ℝ) / 2) *
        exp (-(r / (2 * σ ^ 2)) * ((1 - r) * ‖v‖ ^ 2 + c)) := by
  classical
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  set T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := K.starProjection - K₀.starProjection
  have hT_sa : IsSelfAdjoint T :=
    (isSelfAdjoint_starProjection K).sub (isSelfAdjoint_starProjection K₀)
  set M : Matrix ι ι ℝ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm T
  have hM : M.IsHermitian := isHermitian_toEuclideanCLM_symm hT_sa
  have hMT : ∀ x, M.toEuclideanLin x = T x := fun x ↦ by
    rw [← Matrix.toEuclideanCLM_apply, StarAlgEquiv.apply_symm_apply]
  have hquad (x : EuclideanSpace ℝ ι) :
      ⟪x, M.toEuclideanLin x⟫ = ‖K.starProjection x‖ ^ 2 - ‖K₀.starProjection x‖ ^ 2 := by
    rw [hMT, sub_apply, inner_sub_right,
      inner_starProjection_right_eq_norm_sq, inner_starProjection_right_eq_norm_sq]
  let b := hM.eigenvectorBasis
  let lam := hM.eigenvalues
  have hlam_le_one (j : ι) : lam j ≤ 1 := by
    have heig := hM.toEuclideanLin_eigenvectorBasis j
    simp only [RCLike.ofReal_real_eq_id, id_eq] at heig
    have hb_norm : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    have hbj : ⟪b j, M.toEuclideanLin (b j)⟫ = lam j := by
      rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hb_norm]
      ring
    rw [← hbj, hquad]
    have hle : ‖K.starProjection (b j)‖ ≤ ‖b j‖ := K.norm_starProjection_apply_le (b j)
    rw [hb_norm] at hle
    nlinarith [norm_nonneg (K.starProjection (b j)), sq_nonneg ‖K₀.starProjection (b j)‖]
  have h1_sub_pos (j : ι) : 0 < 1 - r * lam j := by
    have : r * lam j ≤ r * 1 := mul_le_mul_of_nonneg_left (hlam_le_one j) hr₀.le
    linarith
  set w : EuclideanSpace ℝ ι := -(2 / σ) • v
  set Z : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, M.toEuclideanLin x⟫ + ⟪x, w⟫
  have hZ_meas : Measurable Z := by fun_prop
  set ε : ℝ := (‖v‖ ^ 2 + c) / σ ^ 2
  have hsub : {ω | ‖v‖ ^ 2 + 2 * σ * ⟪U ω, v⟫ -
        σ ^ 2 * (‖K.starProjection (U ω)‖ ^ 2 - ‖K₀.starProjection (U ω)‖ ^ 2) + c ≤ 0} ⊆
      {ω | ε ≤ Z (U ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq, Z, w, ε] at hω ⊢
    rw [hquad, real_inner_smul_right, div_le_iff₀ (pow_pos hσ 2)]
    have hmul : (-(2 / σ) * ⟪U ω, v⟫) * σ ^ 2 = -(2 * σ * ⟪U ω, v⟫) := by
      field_simp [hσ.ne']
    nlinarith
  have ht_dom : ∀ j, 2 * (r / 2) * lam j < 1 := fun j ↦ by linarith [h1_sub_pos j]
  set S : ℝ := ∑ j, ⟪b j, v⟫ ^ 2 / (1 - r * lam j)
  have hmgf_eq : mgf (fun ω ↦ Z (U ω)) P (r / 2) =
      (∏ j, (1 - r * lam j) ^ (-1 / 2 : ℝ)) * exp ((r ^ 2 / (2 * σ ^ 2)) * S) := by
    have hmap : mgf (fun ω ↦ Z (U ω)) P (r / 2) =
        mgf Z (stdGaussian (EuclideanSpace ℝ ι)) (r / 2) := by
      change mgf (Z ∘ U) P (r / 2) = _
      rw [← mgf_map hU.aemeasurable (by fun_prop), hU.map_eq]
    rw [hmap, mgf_inner_toEuclideanLin_add_inner_stdGaussian hM w ht_dom]
    have h2 : ∀ j, 2 * (r / 2) * lam j = r * lam j := fun j ↦ by ring
    change (∏ j, (1 - 2 * (r / 2) * lam j) ^ (-1 / 2 : ℝ)) *
        exp (((r / 2) ^ 2 / 2) * ∑ j, ⟪b j, w⟫ ^ 2 / (1 - 2 * (r / 2) * lam j)) = _
    simp_rw [h2]
    congr 2
    have hw_inner (j : ι) : ⟪b j, w⟫ ^ 2 = (4 / σ ^ 2) * ⟪b j, v⟫ ^ 2 := by
      simp only [w, real_inner_smul_right]
      ring
    simp_rw [hw_inner, mul_div_assoc]
    rw [← Finset.mul_sum]
    have hexp : (r / 2) ^ 2 / 2 * (4 / σ ^ 2) = r ^ 2 / (2 * σ ^ 2) := by
      field_simp [hσ.ne']
      ring
    rw [← mul_assoc, hexp]
  have hint : Integrable (fun ω ↦ exp ((r / 2) * Z (U ω))) P := by
    have hpos : 0 < mgf (fun ω ↦ Z (U ω)) P (r / 2) := by
      rw [hmgf_eq]
      exact mul_pos (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (h1_sub_pos j) _) (exp_pos _)
    exact mgf_pos_iff.mp hpos
  have hchernoff : P.real {ω | ε ≤ Z (U ω)} ≤
      exp (-(r / 2) * ε) * mgf (fun ω ↦ Z (U ω)) P (r / 2) :=
    measure_ge_le_exp_mul_mgf ε (by positivity) hint
  -- Step 1: Bound `S = ∑ j, ⟪b j, v⟫ ^ 2 / (1 - r * lam j) ≤ ‖v‖ ^ 2` using `v ∈ Kᗮ`.
  have hS_le : S ≤ ‖v‖ ^ 2 := by
    set y : EuclideanSpace ℝ ι := ∑ j, (⟪b j, v⟫ / (1 - r * lam j)) • b j
    have hvy : ⟪v, y⟫ = S := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.conj_to_real]
      ring
    have hyBy : ⟪y, y⟫ - r * ⟪y, M.toEuclideanLin y⟫ = S := by
      have hy2 : ⟪y, y⟫ = ∑ j, (⟪b j, v⟫ / (1 - r * lam j)) ^ 2 := by
        rw [b.orthonormal.inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.conj_to_real]
        ring
      have hyMy := hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis
        (fun j ↦ ⟪b j, v⟫ / (1 - r * lam j))
      simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] at hyMy
      change ⟪y, y⟫ - r * ⟪y, M.toEuclideanLin y⟫ = S
      rw [hy2, hyMy, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne := (h1_sub_pos j).ne'
      field_simp [hne]
      ring
    have hyAy : ⟪y, y⟫ - r * ‖K.starProjection y‖ ^ 2 ≤ S := by
      rw [hquad] at hyBy
      nlinarith [hr₀, sq_nonneg ‖K₀.starProjection y‖]
    have hPv : K.starProjection v = 0 := (K.starProjection_apply_eq_zero_iff).mpr hv
    have hAnonneg : 0 ≤ ‖y - v‖ ^ 2 - r * ‖K.starProjection (y - v)‖ ^ 2 := by
      have hproj_le : ‖K.starProjection (y - v)‖ ^ 2 ≤ ‖y - v‖ ^ 2 := by
        have h := K.norm_starProjection_apply_le (y - v)
        nlinarith [norm_nonneg (K.starProjection (y - v)), norm_nonneg (y - v)]
      nlinarith [sq_nonneg ‖y - v‖]
    have hexpand : ‖y - v‖ ^ 2 - r * ‖K.starProjection (y - v)‖ ^ 2 =
        (⟪y, y⟫ - r * ‖K.starProjection y‖ ^ 2) - 2 * S + ‖v‖ ^ 2 := by
      rw [map_sub, hPv, sub_zero, norm_sub_sq_real, real_inner_self_eq_norm_sq y,
        real_inner_comm v y] at *
      linarith
    linarith
  -- Step 2: Bound `∏ j, (1 - r * lam j) ^ (-1 / 2) ≤ (1 - r) ^ (-finrank (K ⊓ Rᗮ) / 2)`.
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := K ⊓ Rᗮ
  have hprod_le : (∏ j, (1 - r * lam j) ^ (-1 / 2 : ℝ)) ≤
      (1 - r) ^ (-(Module.finrank ℝ W : ℝ) / 2) := by
    set L_W : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := 1 - r • W.starProjection
    set L_M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := 1 - r • T
    set A_W : Matrix ι ι ℝ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm L_W
    set A_M : Matrix ι ι ℝ := 1 - r • M
    have hA_M_eq : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm L_M = A_M := by
      simp [L_M, A_M, M]
    have h1_sa : IsSelfAdjoint (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      IsSelfAdjoint.one _
    have hr_sa : IsSelfAdjoint r := rfl
    have hLW_sa : IsSelfAdjoint L_W :=
      h1_sa.sub (hr_sa.smul (isSelfAdjoint_starProjection W))
    have hAW_psd : A_W.PosSemidef := by
      refine posSemidef_toEuclideanCLM_symm_of_inner_nonneg hLW_sa fun x ↦ ?_
      have hLW_x : L_W x = x - r • W.starProjection x := rfl
      rw [hLW_x, inner_sub_right, real_inner_smul_right,
        inner_starProjection_right_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hproj_le : ‖W.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h := W.norm_starProjection_apply_le x
        nlinarith [norm_nonneg (W.starProjection x), norm_nonneg x]
      nlinarith [sq_nonneg ‖x‖]
    have hdiff_sa : IsSelfAdjoint (L_M - L_W) :=
      (h1_sa.sub (hr_sa.smul hT_sa)).sub hLW_sa
    have hAW_le_AM : A_W ≤ A_M := by
      rw [Matrix.le_iff, ← hA_M_eq, ← map_sub]
      refine posSemidef_toEuclideanCLM_symm_of_inner_nonneg hdiff_sa fun x ↦ ?_
      have hT_split : T = W.starProjection - (K₀ ⊓ Rᗮ).starProjection := by
        dsimp [T, W]
        rw [Submodule.starProjection_eq_add_inf_orthogonal hRK,
          Submodule.starProjection_eq_add_inf_orthogonal hRK₀]
        abel
      have hdiff_eq : L_M - L_W = r • (K₀ ⊓ Rᗮ).starProjection := by
        dsimp [L_M, L_W]
        rw [hT_split, smul_sub]
        abel
      rw [hdiff_eq, smul_apply, real_inner_smul_right, inner_starProjection_right_eq_norm_sq]
      exact mul_nonneg hr₀.le (sq_nonneg _)
    have hdet_le : A_W.det ≤ A_M.det := hAW_psd.det_le_det hAW_le_AM
    have hdet_AW : A_W.det = (1 - r) ^ Module.finrank ℝ W := by
      rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ) A_W, StarAlgEquiv.apply_symm_apply]
      exact det_one_sub_smul_starProjection W r
    have hdet_AM : A_M.det = ∏ j, (1 - r * lam j) := by
      simpa [A_M, lam] using hM.det_one_sub_smul r
    rw [hdet_AW, hdet_AM] at hdet_le
    have h1r_pos : 0 < 1 - r := by linarith
    have hpow_pos : 0 < (1 - r) ^ Module.finrank ℝ W := pow_pos h1r_pos _
    rw [Real.finsetProd_rpow Finset.univ (fun j ↦ 1 - r * lam j) (fun j _ ↦ (h1_sub_pos j).le)]
    calc
      (∏ j, (1 - r * lam j)) ^ (-1 / 2 : ℝ)
          ≤ ((1 - r) ^ Module.finrank ℝ W) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hpow_pos hdet_le (by norm_num)
      _ = (1 - r) ^ (-(Module.finrank ℝ W : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1r_pos.le]
        congr 1
        ring
  -- Step 3: Combine Chernoff with the spectral product and quadratic bounds.
  refine (measureReal_mono hsub).trans (hchernoff.trans ?_)
  rw [hmgf_eq, mul_comm (exp _), mul_assoc]
  have hexp_le : exp ((r ^ 2 / (2 * σ ^ 2)) * S) * exp (-(r / 2) * ε) ≤
      exp (-(r / (2 * σ ^ 2)) * ((1 - r) * ‖v‖ ^ 2 + c)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hcoef_pos : 0 ≤ r ^ 2 / (2 * σ ^ 2) := by positivity
    have hmul_le : (r ^ 2 / (2 * σ ^ 2)) * S ≤ (r ^ 2 / (2 * σ ^ 2)) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hS_le hcoef_pos
    have hident : (r ^ 2 / (2 * σ ^ 2)) * ‖v‖ ^ 2 + -(r / 2) * ε =
        -(r / (2 * σ ^ 2)) * ((1 - r) * ‖v‖ ^ 2 + c) := by
      dsimp [ε]
      field_simp [hσ.ne']
      ring
    linarith
  exact mul_le_mul hprod_le hexp_le (by positivity) (by positivity)

/-- **Joint Gaussian Linear-Quadratic Subspace Projection-Difference Chernoff Bound (`< 0`)**:
strict-inequality companion to
`HasLaw.measureReal_quad_proj_diff_add_inner_le_le_stdGaussian`. -/
theorem HasLaw.measureReal_quad_proj_diff_add_inner_lt_le_stdGaussian
    {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P)
    {R K K₀ : Submodule ℝ (EuclideanSpace ℝ ι)} (hRK : R ≤ K) (hRK₀ : R ≤ K₀)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ Kᗮ)
    {σ r : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r) (hr₁ : r < 1) (c : ℝ) :
    P.real {ω | ‖v‖ ^ 2 + 2 * σ * ⟪U ω, v⟫ -
        σ ^ 2 * (‖K.starProjection (U ω)‖ ^ 2 - ‖K₀.starProjection (U ω)‖ ^ 2) + c < 0} ≤
      (1 - r) ^ (-(Module.finrank ℝ ↥(K ⊓ Rᗮ) : ℝ) / 2) *
        exp (-(r / (2 * σ ^ 2)) * ((1 - r) * ‖v‖ ^ 2 + c)) := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hsub : {ω | ‖v‖ ^ 2 + 2 * σ * ⟪U ω, v⟫ -
        σ ^ 2 * (‖K.starProjection (U ω)‖ ^ 2 - ‖K₀.starProjection (U ω)‖ ^ 2) + c < 0} ⊆
      {ω | ‖v‖ ^ 2 + 2 * σ * ⟪U ω, v⟫ -
        σ ^ 2 * (‖K.starProjection (U ω)‖ ^ 2 - ‖K₀.starProjection (U ω)‖ ^ 2) + c ≤ 0} := by
    intro _ h
    simp only [mem_ofPred_eq] at h ⊢
    exact h.le
  exact (measureReal_mono hsub).trans
    (hU.measureReal_quad_proj_diff_add_inner_le_le_stdGaussian hRK hRK₀ hv hσ hr₀ hr₁ c)

end LinearQuadraticChernoff

/-! ### Part 5: Concrete Non-Vacuity Witness -/

section Examples

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 6)` exercising the nested subspace
F-law (`F_{1, 4}`) and the linear-quadratic projection-difference Chernoff bound. -/
theorem gaussianProjection_fin_six_witness :
    let E₆ := EuclideanSpace ℝ (Fin 6)
    let P₆ := stdGaussian E₆
    let e₀ : E₆ := EuclideanSpace.single 0 1
    let e₁ : E₆ := EuclideanSpace.single 1 1
    let V₁ : Submodule ℝ E₆ := ℝ ∙ e₀
    let V₂ : Submodule ℝ E₆ := V₁ ⊔ ℝ ∙ e₁
    HasLaw
      (fun x ↦ (‖(V₂ ⊓ V₁ᗮ).starProjection (e₀ + (2 : ℝ) • x)‖ ^ 2 /
          Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ)) /
        (‖V₂ᗮ.starProjection (e₀ + (2 : ℝ) • x)‖ ^ 2 / Module.finrank ℝ ↥(V₂ᗮ)))
      (fisherSnedecorMeasure 1 4) P₆ ∧
    P₆.real {x | ‖e₁‖ ^ 2 + 2 * 1 * ⟪x, e₁⟫ -
        1 ^ 2 * (‖V₁.starProjection x‖ ^ 2 - ‖(⊥ : Submodule ℝ E₆).starProjection x‖ ^ 2) + 0 < 0} ≤
      (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) * exp (-(1 / 8 : ℝ)) := by
  intro E₆ P₆ e₀ e₁ V₁ V₂
  have hU : HasLaw (id : E₆ → E₆) P₆ P₆ := ⟨aemeasurable_id, Measure.map_id⟩
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrArg (fun x : E₆ ↦ x 0) h
    simp [e₀] at this
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have := congrArg (fun x : E₆ ↦ x 1) h
    simp [e₁] at this
  have hortho01 : ⟪e₀, e₁⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁]
  have he₁_orth : e₁ ∈ V₁ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_smul_left, hortho01, mul_zero]
  have hdim_E₆ : Module.finrank ℝ E₆ = 6 := by simp [E₆]
  have hdim_V₁ : Module.finrank ℝ V₁ = 1 := finrank_span_singleton he₀_ne
  have hinf_eq : V₂ ⊓ V₁ᗮ = ℝ ∙ e₁ := by
    apply le_antisymm
    · intro x ⟨hx2, hx1p⟩
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx2
      have hu0 : u = 0 := by
        have hu_p : u ∈ V₁ᗮ := by
          have hw_p : w ∈ V₁ᗮ := by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
            exact Submodule.smul_mem _ c he₁_orth
          simpa using Submodule.sub_mem V₁ᗮ hx1p hw_p
        exact Submodule.disjoint_def.mp V₁.orthogonal_disjoint u hu hu_p
      simpa [hu0] using hw
    · exact le_inf le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).mpr he₁_orth)
  have hdim_inf : Module.finrank ℝ ↥(V₂ ⊓ V₁ᗮ) = 1 := by
    rw [hinf_eq]
    exact finrank_span_singleton he₁_ne
  have hdim_V₂ : Module.finrank ℝ V₂ = 2 := by
    have hdisj : Disjoint V₁ (ℝ ∙ e₁) := by
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have hxp : x ∈ V₁ᗮ :=
        ((Submodule.span_singleton_le_iff_mem _ _).mpr he₁_orth) hx2
      exact Submodule.disjoint_def.mp V₁.orthogonal_disjoint x hx1 hxp
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ (ℝ ∙ e₁)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hdim_V₁,
      finrank_span_singleton he₁_ne] at h
    exact h
  have hdim_V₂p : Module.finrank ℝ ↥(V₂ᗮ) = 4 := by
    have h := V₂.finrank_add_finrank_orthogonal
    omega
  refine ⟨?_, ?_⟩
  · have hF := hU.fisherSnedecor_starProjection_linearModel
      (V₁ := V₁) (V₂ := V₂) le_sup_left (Submodule.mem_span_singleton_self e₀)
      (by norm_num : (2 : ℝ) ≠ 0) (by omega) (by omega)
    simpa [hdim_inf, hdim_V₂p] using hF
  · have hchern := hU.measureReal_quad_proj_diff_add_inner_lt_le_stdGaussian
      (R := ⊥) (K := V₁) (K₀ := ⊥) bot_le bot_le he₁_orth
      (σ := 1) (r := 1 / 2) one_pos (by norm_num) (by norm_num) 0
    have hW_eq : V₁ ⊓ (⊥ : Submodule ℝ E₆)ᗮ = V₁ := by simp
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [PiLp.norm_single]
      norm_num
    rw [hW_eq, hdim_V₁] at hchern
    refine hchern.trans_eq ?_
    rw [he₁_norm]
    norm_num

end Examples

end ProbabilityTheory

end
