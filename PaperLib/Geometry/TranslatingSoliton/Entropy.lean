module

public import PaperLib.Geometry.BrakkeFlow.SphereEntropy
public import PaperLib.Geometry.MeanCurvatureBernstein.ClassicalBernstein
public import PaperLib.Geometry.TranslatingSoliton.Defs
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

import PaperLib.Geometry.MeanCurvatureBernstein.MinimalGraphCalibration
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hypersurface Gaussian Entropy, Cylindrical Products, Area Growth, and Half-Space Non-Existence

Gaussian `F`-functional and Colding–Minicozzi entropy under standard Lean axioms on arbitrary
subsets `Σ ⊆ ℝ^{n+1}` against normalized `n`-dimensional Euclidean Hausdorff measure `μHE[n]`
(`namespace TranslatingSoliton`), parabolic rescaling invariance, unit entropy of affine
hyperplanes, cylindrical graph product stabilization, extrinsic Euclidean ball area growth, and
shrinking-sphere / half-space / bounded-domain non-existence theorems for graphical translating
solitons:

1. **Hypersurface Gaussian functional and entropy** (`hypersurfaceGaussianF`,
   `hypersurfaceEntropy`, `parabolicRescaledTranslatorSlice`): bridge to
   `MeasureTheory.measureGaussianArea` and `MeasureTheory.measureEntropy`, monotonicity,
   invariance under ambient translations, linear isometries, positive dilations, and parabolic
   rescaling of translating families, exact unit entropy `λ(Π) = 1` of affine hyperplanes, the
   graphical immersion Jacobian `(fderiv ℝ (graphImmersion u) x).normDet = graphAreaElement u x`,
   and cylindrical graph product invariance `λ(X_{cyl}(ℝⁿ)) = λ(X_{u₀}(ℝᵐ))` (`m ≤ n`).
2. **Extrinsic Euclidean area growth** (`measure_inter_ball_le_hypersurfaceEntropy`,
   `toReal_measure_inter_ball_le_of_hypersurfaceEntropy_ne_top`): for `R > 0` and finite entropy
   `λ(Σ) < ∞`, `μHE[n](Σ ∩ B_R(x₀)) ≤ e^{1/4} (4π)^{n/2} Rⁿ λ(Σ)`.
3. **Shrinking-sphere avoidance, Kim–Pyo half-space non-existence, and bounded-domain
   non-existence** (`not_disjoint_closedBall_and_mem_translate_of_translator_pde`,
   `not_translator_subset_halfSpace`,
   `not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection`).

## Main declarations
- `TranslatingSoliton.hypersurfaceGaussianF`, `TranslatingSoliton.hypersurfaceEntropy`,
  `TranslatingSoliton.parabolicRescaledTranslatorSlice`.
- `TranslatingSoliton.hypersurfaceEntropy_translate`,
  `TranslatingSoliton.hypersurfaceEntropy_image_linearIsometryEquiv`,
  `TranslatingSoliton.hypersurfaceEntropy_smul`,
  `TranslatingSoliton.hypersurfaceEntropy_parabolicRescaledTranslatorSlice`,
  `TranslatingSoliton.hypersurfaceEntropy_affineHyperplane`,
  `TranslatingSoliton.hypersurfaceEntropy_range_graphImmersion_of_isAffineGraphFun`,
  `TranslatingSoliton.normDet_fderiv_graphImmersion`,
  `TranslatingSoliton.hypersurfaceEntropy_cylindricalGraphLift`,
  `TranslatingSoliton.hypersurfaceEntropy_cylindricalGraphLift_add`.
- `TranslatingSoliton.measure_inter_ball_le_hypersurfaceEntropy`,
  `TranslatingSoliton.measure_inter_ball_ne_top_of_hypersurfaceEntropy_ne_top`,
  `TranslatingSoliton.toReal_measure_inter_ball_le_of_hypersurfaceEntropy_ne_top`.
- `TranslatingSoliton.not_disjoint_closedBall_and_mem_translate_of_translator_pde`,
  `TranslatingSoliton.not_translator_subset_halfSpace`,
  `TranslatingSoliton.not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection`,
  `not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection_of_isComplete`,
  `not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection_of_isProperMap`.

## References

* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace Matrix MeasureTheory Measure Metric Module Set TauCeti
  Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal Pointwise RealInnerProductSpace

namespace TranslatingSoliton

/-! ### Part 1: Euclidean hypersurface Gaussian `F`-functional, entropy, and rescaled slices -/

section EntropyDefs

variable {n : ℕ}

/-- Euclidean hypersurface Gaussian `F`-functional
`F_{x₀, t₀}(S) = (4π t₀)^{-n/2} ∫_S exp(-‖x - x₀‖² / (4 t₀)) dμHE[n](x)` in `ℝ≥0∞`. -/
noncomputable def hypersurfaceGaussianF (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (t₀ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  MeasureTheory.measureGaussianArea n x₀ t₀ ((μHE[n]).restrict S)

/-- Unfolding identity for `TranslatingSoliton.hypersurfaceGaussianF`. -/
theorem hypersurfaceGaussianF_def (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (t₀ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceGaussianF x₀ t₀ S =
      MeasureTheory.measureGaussianArea n x₀ t₀ ((μHE[n]).restrict S) := by rfl

/-- Explicit Lebesgue integral formula for `TranslatingSoliton.hypersurfaceGaussianF`. -/
theorem hypersurfaceGaussianF_eq_lintegral (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (t₀ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceGaussianF x₀ t₀ S =
      ENNReal.ofReal ((4 * Real.pi * t₀) ^ (-(n : ℝ) / 2)) *
        ∫⁻ x in S, ENNReal.ofReal (Real.exp (-‖x - x₀‖ ^ 2 / (4 * t₀))) ∂μHE[n] := by rfl

/-- `TranslatingSoliton.hypersurfaceGaussianF` of the empty set is `0`. -/
@[simp, grind =]
theorem hypersurfaceGaussianF_empty (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (t₀ : ℝ) :
    hypersurfaceGaussianF x₀ t₀ (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [hypersurfaceGaussianF_def]

/-- Monotonicity of `TranslatingSoliton.hypersurfaceGaussianF` with respect to set inclusion. -/
theorem hypersurfaceGaussianF_mono {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {t₀ : ℝ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hsub : S₁ ⊆ S₂) :
    hypersurfaceGaussianF x₀ t₀ S₁ ≤ hypersurfaceGaussianF x₀ t₀ S₂ :=
  MeasureTheory.measureGaussianArea_mono (Measure.restrict_mono hsub le_rfl)

/-- Colding–Minicozzi entropy `λ(S) = sup_{x₀ ∈ ℝ^{n+1}, t₀ > 0} F_{x₀, t₀}(S)` of an arbitrary
subset `S ⊆ ℝ^{n+1}` in `ℝ≥0∞`. -/
noncomputable def hypersurfaceEntropy (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  MeasureTheory.measureEntropy n ((μHE[n]).restrict S)

/-- Unfolding identity for `TranslatingSoliton.hypersurfaceEntropy`. -/
theorem hypersurfaceEntropy_def (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceEntropy S = MeasureTheory.measureEntropy n ((μHE[n]).restrict S) := by rfl

/-- Supremum characterization of `TranslatingSoliton.hypersurfaceEntropy`. -/
theorem hypersurfaceEntropy_eq_iSup (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceEntropy S =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (t₀ : ℝ) (_ : 0 < t₀),
        hypersurfaceGaussianF x₀ t₀ S := by rfl

/-- Every Gaussian `F`-functional value at scale `t₀ > 0` is bounded above by
`TranslatingSoliton.hypersurfaceEntropy S`. -/
theorem hypersurfaceGaussianF_le_hypersurfaceEntropy {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {t₀ : ℝ} (ht₀ : 0 < t₀) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceGaussianF x₀ t₀ S ≤ hypersurfaceEntropy S :=
  MeasureTheory.measureGaussianArea_le_measureEntropy ht₀ ((μHE[n]).restrict S)

/-- `TranslatingSoliton.hypersurfaceEntropy` of the empty set is `0`. -/
@[simp, grind =]
theorem hypersurfaceEntropy_empty :
    hypersurfaceEntropy (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [hypersurfaceEntropy_def]

/-- Monotonicity of `TranslatingSoliton.hypersurfaceEntropy` with respect to set inclusion. -/
theorem hypersurfaceEntropy_mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hsub : S₁ ⊆ S₂) :
    hypersurfaceEntropy S₁ ≤ hypersurfaceEntropy S₂ :=
  MeasureTheory.measureEntropy_mono (Measure.restrict_mono hsub le_rfl)

/-- Parabolically rescaled translating slice
`S^δ_t = {δ • (p + (δ⁻¹ ^ 2 * t) • T) | p ∈ S}` at scale `δ` and time `t`. -/
noncomputable def parabolicRescaledTranslatorSlice (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (T : EuclideanSpace ℝ (Fin (n + 1))) (δ t : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (fun p ↦ δ • (p + (δ⁻¹ ^ 2 * t) • T)) '' S

/-- Unfolding identity for `TranslatingSoliton.parabolicRescaledTranslatorSlice`. -/
theorem parabolicRescaledTranslatorSlice_def (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (T : EuclideanSpace ℝ (Fin (n + 1))) (δ t : ℝ) :
    parabolicRescaledTranslatorSlice S T δ t =
      (fun p ↦ δ • (p + (δ⁻¹ ^ 2 * t) • T)) '' S := by rfl

/-- Membership characterization for `TranslatingSoliton.parabolicRescaledTranslatorSlice`. -/
@[simp, grind =]
theorem mem_parabolicRescaledTranslatorSlice_iff {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {T q : EuclideanSpace ℝ (Fin (n + 1))} {δ t : ℝ} :
    q ∈ parabolicRescaledTranslatorSlice S T δ t ↔
      ∃ p ∈ S, δ • (p + (δ⁻¹ ^ 2 * t) • T) = q := by rfl

/-- Factorization `S^δ_t = (δ • ·) '' ((· + (δ⁻¹ ^ 2 * t) • T) '' S)`. -/
theorem parabolicRescaledTranslatorSlice_eq_smul_translate
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (T : EuclideanSpace ℝ (Fin (n + 1))) (δ t : ℝ) :
    parabolicRescaledTranslatorSlice S T δ t =
      (δ • ·) '' ((· + (δ⁻¹ ^ 2 * t) • T) '' S) := by
  ext q; constructor
  · rintro ⟨p, hpS, rfl⟩; exact ⟨p + (δ⁻¹ ^ 2 * t) • T, ⟨p, hpS, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hpS, rfl⟩, rfl⟩; exact ⟨p, hpS, rfl⟩

end EntropyDefs

/-! ### Part 2: Rigid-motion, dilation, hyperplane, and cylindrical-product entropy laws -/

section EntropyInvarianceAndProducts

private lemma restrict_euclideanHausdorffMeasure_image_isometryEquiv {d : ℕ}
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵢ F) (S : Set E) :
    (μHE[d]).restrict (e '' S) = ((μHE[d]).restrict S).map e := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.restrict_apply hA, Measure.map_apply e.continuous.measurable hA,
    Measure.restrict_apply (hA.preimage e.continuous.measurable)]
  have hinter : A ∩ e '' S = e '' (e ⁻¹' A ∩ S) := by
    ext y; constructor
    · rintro ⟨hyA, x, hxS, rfl⟩; exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩; exact ⟨hxA, x, hxS, rfl⟩
  rw [hinter, euclideanHausdorffMeasure_def, euclideanHausdorffMeasure_def, smul_apply, smul_apply,
    e.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]

/-- Translation invariance of `TranslatingSoliton.hypersurfaceEntropy`: `λ(S + z₀) = λ(S)`. -/
theorem hypersurfaceEntropy_translate {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    hypersurfaceEntropy ((· + z₀) '' S) = hypersurfaceEntropy S := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1)) :=
    IsometryEquiv.vaddConst z₀
  have himg : (· + z₀) '' S = e '' S := by ext p; simp [e, vadd_eq_add, add_comm]
  have hmap : (((μHE[n]).restrict S).map e) = ((μHE[n]).restrict S).map (· + z₀) := by
    have hfun : (e : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =
        (· + z₀) := by funext p; simp [e, vadd_eq_add, add_comm]
    rw [hfun]
  rw [hypersurfaceEntropy_def, himg, restrict_euclideanHausdorffMeasure_image_isometryEquiv, hmap,
    MeasureTheory.measureEntropy_map_add, ← hypersurfaceEntropy_def]

/-- Linear-isometry invariance of `TranslatingSoliton.hypersurfaceEntropy`: `λ(O '' S) = λ(S)`. -/
theorem hypersurfaceEntropy_image_linearIsometryEquiv {n : ℕ}
    (O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceEntropy (O '' S) = hypersurfaceEntropy S := by
  have himg : O '' S = O.toIsometryEquiv '' S := rfl
  have hmap : (((μHE[n]).restrict S).map O.toIsometryEquiv) = ((μHE[n]).restrict S).map O := rfl
  rw [hypersurfaceEntropy_def, himg, restrict_euclideanHausdorffMeasure_image_isometryEquiv, hmap,
    MeasureTheory.measureEntropy_map_linearIsometryEquiv, ← hypersurfaceEntropy_def]

private lemma restrict_euclideanHausdorffMeasure_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    (μHE[n]).restrict ((c • ·) '' S) =
      ENNReal.ofReal (c ^ n) • (((μHE[n]).restrict S).map (c • ·)) := by
  refine Measure.ext fun A hA ↦ ?_
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ c • x) :=
    (continuous_const_smul c).measurable
  rw [Measure.restrict_apply hA, smul_apply, Measure.map_apply hm hA,
    Measure.restrict_apply (hA.preimage hm), smul_eq_mul]
  have hinter : A ∩ (c • ·) '' S = c • ((fun x ↦ c • x) ⁻¹' A ∩ S) := by
    ext y; constructor
    · rintro ⟨hyA, x, hxS, rfl⟩; exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩; exact ⟨hxA, x, hxS, rfl⟩
  rw [hinter, euclideanHausdorffMeasure_def, smul_apply,
    MeasureTheory.Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg n) hc.ne']
  have hpow : (((‖c‖₊ : ℝ≥0) ^ (n : ℝ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (c ^ n) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hc.le n)]
    congr 1
    ext
    rw [NNReal.coe_rpow, coe_nnNorm, Real.norm_of_nonneg hc.le, Real.rpow_natCast]
    rfl
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, hpow]
  ring

/-- Positive-dilation invariance of `TranslatingSoliton.hypersurfaceEntropy`: `λ(c • S) = λ(S)`
for `0 < c`. -/
theorem hypersurfaceEntropy_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    hypersurfaceEntropy ((c • ·) '' S) = hypersurfaceEntropy S := by
  rw [hypersurfaceEntropy_def, restrict_euclideanHausdorffMeasure_smul hc,
    MeasureTheory.measureEntropy_smul_map_smul n hc, ← hypersurfaceEntropy_def]

/-- Parabolic rescaling invariance `λ(S^δ_t) = λ(S)` for every `δ > 0`, `t ∈ ℝ`, and `T`. -/
theorem hypersurfaceEntropy_parabolicRescaledTranslatorSlice {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (T : EuclideanSpace ℝ (Fin (n + 1))) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    hypersurfaceEntropy (parabolicRescaledTranslatorSlice S T δ t) = hypersurfaceEntropy S := by
  rw [parabolicRescaledTranslatorSlice_eq_smul_translate, hypersurfaceEntropy_smul hδ,
    hypersurfaceEntropy_translate]

/-- Every Euclidean affine hyperplane `{p ∈ ℝ^{n+1} | ⟪n₀, p⟫_ℝ = d₀}` with unit normal `‖n₀‖ = 1`
has Colding–Minicozzi entropy equal to `1`. -/
theorem hypersurfaceEntropy_affineHyperplane {n : ℕ} {n₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hn₀ : ‖n₀‖ = 1) (d₀ : ℝ) :
    hypersurfaceEntropy (affineHyperplane n₀ d₀) = 1 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let W : Submodule ℝ E := (ℝ ∙ n₀)ᗮ
  have hn₀_ne : n₀ ≠ 0 := fun h0 ↦ by simp [h0] at hn₀
  have hW_dim : Module.finrank ℝ W = n := by
    have hsum : Module.finrank ℝ (ℝ ∙ n₀) + Module.finrank ℝ W = n + 1 := by
      simpa [E, W] using (ℝ ∙ n₀).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn₀_ne] at hsum
    omega
  have haff : affineHyperplane n₀ d₀ = (· + d₀ • n₀) '' (W : Set E) := by
    ext y; constructor
    · intro hy
      rw [mem_affineHyperplane_iff] at hy
      refine ⟨y - d₀ • n₀, ?_, sub_add_cancel y (d₀ • n₀)⟩
      change y - d₀ • n₀ ∈ (ℝ ∙ n₀)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn₀, one_pow,
        mul_one, real_inner_comm, hy, sub_self]
    · rintro ⟨w, hw, rfl⟩
      rw [mem_affineHyperplane_iff]
      have hw0 : ⟪n₀, w⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
      rw [inner_add_right, hw0, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀,
        one_pow, mul_one]
  rw [haff, hypersurfaceEntropy_translate, hypersurfaceEntropy_def,
    ← MeasureTheory.varifoldWeight_flatPlaneVarifold W hW_dim,
    ← MeasureTheory.coldingMinicozziEntropy_def,
    MeasureTheory.coldingMinicozziEntropy_flatPlaneVarifold W hW_dim]

/-- Every entire affine graph `X_u(ℝⁿ)` (`IsAffineGraphFun u`) has Colding–Minicozzi entropy `1`. -/
theorem hypersurfaceEntropy_range_graphImmersion_of_isAffineGraphFun {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAffineGraphFun u) :
    hypersurfaceEntropy (Set.range (graphImmersion u)) = 1 := by
  rw [range_graphImmersion_eq_affineHyperplane hu]
  exact hypersurfaceEntropy_affineHyperplane (norm_graphUpwardNormal_eq_one u 0) _

/-- Geometric `m`-dimensional Jacobian of `TauCeti.graphImmersion u`:
`(fderiv ℝ (graphImmersion u) x).normDet = graphAreaElement u x`. -/
theorem normDet_fderiv_graphImmersion {m : ℕ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hu : DifferentiableAt ℝ u x) :
    (fderiv ℝ (graphImmersion u) x).normDet = graphAreaElement u x := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let p : Fin m → ℝ := fun i ↦ (∇ u x) i
  have hgram : Matrix.gram ℝ (fun i ↦ (fderiv ℝ (graphImmersion u) x).toLinearMap (b i)) =
      1 + Matrix.replicateCol Unit p * Matrix.replicateRow Unit p := by
    ext i j
    simp only [Matrix.gram_apply, ContinuousLinearMap.coe_coe, b, EuclideanSpace.basisFun_apply,
      inner_fderiv_graphImmersion hu, EuclideanSpace.inner_single_left, PiLp.single_apply,
      conj_trivial, ← gradient_euclidean_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, p]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hp : p ⬝ᵥ p = ‖∇ u x‖ ^ 2 := by
    simp only [dotProduct, p, ← sq, EuclideanSpace.real_norm_sq_eq]
  have hsq : (fderiv ℝ (graphImmersion u) x).normDet ^ 2 = 1 + ‖∇ u x‖ ^ 2 := by
    have h := (fderiv ℝ (graphImmersion u) x).toLinearMap.normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [h, hgram, Matrix.det_one_add_replicateCol_mul_replicateRow, hp]
  rw [← Real.sqrt_sq (fderiv ℝ (graphImmersion u) x).normDet_nonneg, hsq, graphAreaElement_apply]

private def cylBaseEquiv {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨m + j.val, by omega⟩
  invFun k :=
    if hk : k.val < m then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨k.val - m, by omega⟩
  left_inv x := by
    rcases x with i | j <;> dsimp <;> split_ifs <;> try omega
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv k := by
    dsimp; split_ifs with hk
    · ext; rfl
    · ext; dsimp; omega

private def cylAmbEquiv {m n : ℕ} (hmn : m ≤ n) : Fin (m + 1) ⊕ Fin (n - m) ≃ Fin (n + 1) where
  toFun
    | Sum.inl i => if hi : i.val < m then ⟨i.val, by omega⟩ else Fin.last n
    | Sum.inr j => ⟨m + j.val, by omega⟩
  invFun k :=
    if hk1 : k.val < m then Sum.inl ⟨k.val, by omega⟩
    else if hk2 : k.val < n then Sum.inr ⟨k.val - m, by omega⟩
    else Sum.inl (Fin.last m)
  left_inv x := by
    rcases x with i | j
    · dsimp only
      by_cases hi : i.val < m
      · simp [hi]
      · have h1 : ¬ (Fin.last n).val < m := by simp; omega
        have h2 : ¬ (Fin.last n).val < n := by simp
        simp only [hi, h1, h2, ↓reduceDIte]
        congr 1; ext; simp; omega
    · dsimp only
      have h1 : ¬ m + j.val < m := by omega
      have h2 : m + j.val < n := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv k := by
    dsimp only
    by_cases hk1 : k.val < m
    · simp [hk1]
    · by_cases hk2 : k.val < n
      · simp only [hk1, hk2, ↓reduceDIte]
        ext; dsimp; omega
      · have h3 : ¬ (Fin.last m).val < m := by simp
        simp only [hk1, hk2, h3, ↓reduceDIte]
        ext; simp; omega

private noncomputable def cylBaseLIE {m n : ℕ} (hmn : m ≤ n) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n - m))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin (n - m) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cylBaseEquiv hmn))

private noncomputable def cylAmbLIE {m n : ℕ} (hmn : m ≤ n) :
    WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (n - m))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin (m + 1) ⊕ Fin (n - m) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cylAmbEquiv hmn))

private lemma sumPiLp_symm_inl {p q : ℕ}
    (a : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin p ⊕ Fin q ↦ ℝ)).symm
      (WithLp.toLp 2 (a, b)) (Sum.inl i) = a i :=
  rfl

private lemma sumPiLp_symm_inr {p q : ℕ}
    (a : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin p ⊕ Fin q ↦ ℝ)).symm
      (WithLp.toLp 2 (a, b)) (Sum.inr j) = b j :=
  rfl

private lemma cylBaseEquiv_symm_castLE {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (cylBaseEquiv hmn).symm (Fin.castLE hmn i) = Sum.inl i := by
  dsimp [cylBaseEquiv]
  split_ifs <;> simp_all

private lemma cylindricalCoordProj_cylBaseLIE {m n : ℕ} (hmn : m ≤ n)
    (x' : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin (n - m))) :
    cylindricalCoordProj hmn (cylBaseLIE hmn (WithLp.toLp 2 (x', y))) = x' := by
  ext i
  simp [cylBaseLIE, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    cylBaseEquiv_symm_castLE]

private lemma cylAmbLIE_graphImmersion {m n : ℕ} (hmn : m ≤ n)
    (u₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x' : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin (n - m))) :
    cylAmbLIE hmn (WithLp.toLp 2 (graphImmersion u₀ x', y)) =
      graphImmersion (cylindricalGraphLift hmn u₀) (cylBaseLIE hmn (WithLp.toLp 2 (x', y))) := by
  ext k
  refine Fin.lastCases ?_ (fun r ↦ ?_) k
  · have hsymm : (cylAmbEquiv hmn).symm (Fin.last n) = Sum.inl (Fin.last m) := by
      have h1 : ¬ (Fin.last n).val < m := by simp; omega
      have h2 : ¬ (Fin.last n).val < n := by simp
      simp only [cylAmbEquiv, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
    simp only [cylAmbLIE, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, hsymm,
      sumPiLp_symm_inl, graphImmersion_last, cylindricalGraphLift_apply,
      cylindricalCoordProj_cylBaseLIE]
  · by_cases hr : r.val < m
    · have h1 : (cylAmbEquiv hmn).symm r.castSucc = Sum.inl (⟨r.val, hr⟩ : Fin m).castSucc := by
        simp only [cylAmbEquiv, Equiv.coe_fn_symm_mk, Fin.val_castSucc, hr, ↓reduceDIte]
        rfl
      have h2 : (cylBaseEquiv hmn).symm r = Sum.inl ⟨r.val, hr⟩ := by
        simp only [cylBaseEquiv, Equiv.coe_fn_symm_mk, hr, ↓reduceDIte]
      simp only [cylAmbLIE, cylBaseLIE, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, h1, h2,
        sumPiLp_symm_inl, graphImmersion_castSucc]
    · have h1 : (cylAmbEquiv hmn).symm r.castSucc = Sum.inr ⟨r.val - m, by omega⟩ := by
        simp only [cylAmbEquiv, Equiv.coe_fn_symm_mk, Fin.val_castSucc, hr, r.isLt, ↓reduceDIte]
      have h2 : (cylBaseEquiv hmn).symm r = Sum.inr ⟨r.val - m, by omega⟩ := by
        simp only [cylBaseEquiv, Equiv.coe_fn_symm_mk, hr, ↓reduceDIte]
      simp only [cylAmbLIE, cylBaseLIE, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, h1, h2,
        sumPiLp_symm_inr, graphImmersion_castSucc]

private lemma injOn_univ_graphImmersion {k : ℕ} (u : EuclideanSpace ℝ (Fin k) → ℝ) :
    InjOn (graphImmersion u) univ := by
  intro x _ y _ hxy
  have := congrArg horizontalProj hxy
  simpa using this

private lemma continuous_graphImmersion_of_differentiable {k : ℕ}
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Differentiable ℝ u) :
    Continuous (graphImmersion u) := by
  have heq : graphImmersion u = fun x ↦ graphSplitCLE k (x, u x) :=
    funext fun x ↦ (graphSplitCLE_graphImmersion u x).symm
  rw [heq]
  exact (graphSplitCLE k).continuous.comp (continuous_id.prodMk hu.continuous)

private lemma differentiableAt_graphImmersion {k : ℕ}
    {u : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin k)}
    (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (graphImmersion u) x := by
  have heq : graphImmersion u = fun y ↦ graphSplitCLE k (y, u y) :=
    funext fun y ↦ (graphSplitCLE_graphImmersion u y).symm
  rw [heq]
  exact (graphSplitCLE k).differentiableAt.comp x (differentiableAt_id.prodMk hu)

/-- **Cylindrical graph product invariance of Colding–Minicozzi entropy**: for `m ≤ n` and any
differentiable height function `u₀ : ℝᵐ → ℝ`, lifting `u₀` cylindrically to `ℝⁿ` preserves the
entropy of the entire graph:
`λ(range (graphImmersion (cylindricalGraphLift hmn u₀))) = λ(range (graphImmersion u₀))`. -/
theorem hypersurfaceEntropy_cylindricalGraphLift {m n : ℕ} (hmn : m ≤ n)
    {u₀ : EuclideanSpace ℝ (Fin m) → ℝ} (hu₀ : Differentiable ℝ u₀) :
    hypersurfaceEntropy (Set.range (graphImmersion (cylindricalGraphLift hmn u₀))) =
      hypersurfaceEntropy (Set.range (graphImmersion u₀)) := by
  let u := cylindricalGraphLift hmn u₀
  have hu : Differentiable ℝ u := by
    dsimp [u]; rw [cylindricalGraphLift_def]
    exact hu₀.comp (cylindricalCoordProj hmn).differentiable
  let Φ := cylAmbLIE hmn
  let ψ := cylBaseLIE hmn
  let E_m := EuclideanSpace ℝ (Fin m)
  let E_ℓ := EuclideanSpace ℝ (Fin (n - m))
  let E_n := EuclideanSpace ℝ (Fin n)
  let E_m1 := EuclideanSpace ℝ (Fin (m + 1))
  let μ_m := (μHE[m]).restrict (Set.range (graphImmersion u₀))
  let μ_prod := (μ_m.prod (volume : Measure E_ℓ)).map (WithLp.equiv 2 (E_m1 × E_ℓ)).symm
  have hmeas_eq : ((μHE[n]).restrict (Set.range (graphImmersion u))).map Φ.symm = μ_prod := by
    refine Measure.ext fun A hA ↦ ?_
    let g : WithLp 2 (E_m1 × E_ℓ) → ℝ≥0∞ := A.indicator 1
    have hg_meas : Measurable g := measurable_const.indicator hA
    have hlhs : (((μHE[n]).restrict (Set.range (graphImmersion u))).map Φ.symm) A =
        ∫⁻ x : E_n, ENNReal.ofReal (graphAreaElement u x) * g (Φ.symm (graphImmersion u x)) := by
      rw [Measure.map_apply Φ.symm.continuous.measurable hA,
        ← lintegral_indicator_one (hA.preimage Φ.symm.continuous.measurable)]
      have hind : (Φ.symm ⁻¹' A).indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) =
          fun q ↦ g (Φ.symm q) := by
        ext q; by_cases hq : Φ.symm q ∈ A <;> simp [g, hq]
      rw [hind, ← Set.image_univ]
      have harea := lintegral_image_eq_lintegral_normDet_fderiv_mul MeasurableSet.univ
        (fun x _ ↦ differentiableAt_graphImmersion (hu x))
        (fun x _ ↦ injective_fderiv_graphImmersion (hu x)) (injOn_univ_graphImmersion u)
        (fun q ↦ g (Φ.symm q))
      rw [finrank_euclideanSpace_fin] at harea
      rw [harea, setLIntegral_univ]
      exact lintegral_congr fun x ↦ by rw [normDet_fderiv_graphImmersion (hu x)]
    let e_prod : E_m × E_ℓ ≃ᵐ E_n :=
      (MeasurableEquiv.toLp 2 (E_m × E_ℓ)).trans ψ.toMeasurableEquiv
    have hmp : MeasurePreserving e_prod
        ((volume : Measure E_m).prod (volume : Measure E_ℓ)) (volume : Measure E_n) :=
      ψ.measurePreserving.comp (WithLp.volume_preserving_toLp E_m E_ℓ)
    have hmid : ∫⁻ x : E_n,
          ENNReal.ofReal (graphAreaElement u x) * g (Φ.symm (graphImmersion u x)) =
        ∫⁻ z : E_m × E_ℓ,
          ENNReal.ofReal (graphAreaElement u₀ z.1) *
            g (WithLp.toLp 2 (graphImmersion u₀ z.1, z.2)) := by
      rw [← hmp.lintegral_comp_emb e_prod.measurableEmbedding]
      refine lintegral_congr fun ⟨x', y⟩ ↦ ?_
      have he_eq : e_prod (x', y) = ψ (WithLp.toLp 2 (x', y)) := rfl
      rw [he_eq]
      have hproj := cylindricalCoordProj_cylBaseLIE hmn x' y
      have harea_eq : graphAreaElement u (ψ (WithLp.toLp 2 (x', y))) = graphAreaElement u₀ x' := by
        rw [graphAreaElement_cylindricalGraphLift hmn (hu₀ _), hproj]
      have himm_eq : Φ.symm (graphImmersion u (ψ (WithLp.toLp 2 (x', y)))) =
          WithLp.toLp 2 (graphImmersion u₀ x', y) := by
        rw [← cylAmbLIE_graphImmersion hmn u₀ x' y, Φ.symm_apply_apply]
      rw [harea_eq, himm_eq]
    have hm_area0 : Measurable (fun x' : E_m ↦ ENNReal.ofReal (graphAreaElement u₀ x')) := by
      have heq : (fun x' : E_m ↦ ENNReal.ofReal (graphAreaElement u₀ x')) =
          fun x' ↦ ENNReal.ofReal
            (Real.sqrt (1 + ‖(InnerProductSpace.toDual ℝ E_m).symm (fderiv ℝ u₀ x')‖ ^ 2)) := by
        ext x'; rw [graphAreaElement_apply]; rfl
      rw [heq]
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp
          (measurable_const.add
            ((continuous_pow 2).measurable.comp
              (continuous_norm.measurable.comp
                ((InnerProductSpace.toDual ℝ E_m).symm.continuous.measurable.comp
                  (measurable_fderiv ℝ u₀))))))
    have hm_gpair : Measurable (fun z : E_m × E_ℓ ↦
        g (WithLp.toLp 2 (graphImmersion u₀ z.1, z.2))) :=
      hg_meas.comp ((WithLp.measurable_toLp 2 _).comp
        (((continuous_graphImmersion_of_differentiable hu₀).comp continuous_fst).prodMk
          continuous_snd).measurable)
    have hrhs : μ_prod A =
        ∫⁻ z : E_m × E_ℓ,
          ENNReal.ofReal (graphAreaElement u₀ z.1) *
            g (WithLp.toLp 2 (graphImmersion u₀ z.1, z.2)) := by
      dsimp [μ_prod]
      rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hA,
        ← lintegral_indicator_one (hA.preimage (WithLp.measurable_toLp 2 _))]
      have hind : (WithLp.toLp 2 ⁻¹' A).indicator (1 : E_m1 × E_ℓ → ℝ≥0∞) =
          g ∘ WithLp.toLp 2 := by
        ext z; by_cases hz : WithLp.toLp 2 z ∈ A <;> simp [g, hz]
      rw [hind, lintegral_prod _ (hg_meas.comp (WithLp.measurable_toLp 2 _)).aemeasurable]
      change ∫⁻ p in Set.range (graphImmersion u₀),
          (∫⁻ y : E_ℓ, g (WithLp.toLp 2 (p, y))) ∂μHE[m] = _
      rw [← Set.image_univ]
      have harea0 := lintegral_image_eq_lintegral_normDet_fderiv_mul MeasurableSet.univ
        (fun x' _ ↦ differentiableAt_graphImmersion (hu₀ x'))
        (fun x' _ ↦ injective_fderiv_graphImmersion (hu₀ x')) (injOn_univ_graphImmersion u₀)
        (fun p ↦ ∫⁻ y : E_ℓ, g (WithLp.toLp 2 (p, y)))
      rw [finrank_euclideanSpace_fin] at harea0
      have hprod_rhs :
          ∫⁻ z : E_m × E_ℓ,
              ENNReal.ofReal (graphAreaElement u₀ z.1) *
                g (WithLp.toLp 2 (graphImmersion u₀ z.1, z.2)) =
            ∫⁻ x' : E_m, ∫⁻ y : E_ℓ,
              ENNReal.ofReal (graphAreaElement u₀ x') *
                g (WithLp.toLp 2 (graphImmersion u₀ x', y)) :=
        lintegral_prod
          (fun z : E_m × E_ℓ ↦
            ENNReal.ofReal (graphAreaElement u₀ z.1) *
              g (WithLp.toLp 2 (graphImmersion u₀ z.1, z.2)))
          ((hm_area0.comp measurable_fst).mul hm_gpair).aemeasurable
      rw [harea0, setLIntegral_univ, hprod_rhs]
      refine lintegral_congr fun x' ↦ ?_
      rw [normDet_fderiv_graphImmersion (hu₀ x')]
      exact (lintegral_const_mul _
        (hg_meas.comp ((WithLp.measurable_toLp 2 _).comp
          (measurable_const.prodMk measurable_id)))).symm
    rw [hlhs, hmid, hrhs]
  have hent := (MeasureTheory.measureEntropy_map_linearIsometryEquiv n Φ.symm
    ((μHE[n]).restrict (Set.range (graphImmersion u)))).symm
  have hprod_ent : MeasureTheory.measureEntropy (m + (n - m)) μ_prod =
      MeasureTheory.measureEntropy m μ_m :=
    MeasureTheory.measureEntropy_prod_volume m (n - m) μ_m
  rw [Nat.add_sub_of_le hmn] at hprod_ent
  rw [hypersurfaceEntropy_def, hent, hmeas_eq, hprod_ent, ← hypersurfaceEntropy_def]

/-- Additive-dimension specialization of
`TranslatingSoliton.hypersurfaceEntropy_cylindricalGraphLift` for `u : ℝ^{k+ℓ} → ℝ` lifting
`u₀ : ℝ^k → ℝ`. -/
theorem hypersurfaceEntropy_cylindricalGraphLift_add (k ℓ : ℕ)
    {u₀ : EuclideanSpace ℝ (Fin k) → ℝ} (hu₀ : Differentiable ℝ u₀) :
    hypersurfaceEntropy
        (Set.range (graphImmersion (cylindricalGraphLift (Nat.le_add_right k ℓ) u₀))) =
      hypersurfaceEntropy (Set.range (graphImmersion u₀)) :=
  hypersurfaceEntropy_cylindricalGraphLift (Nat.le_add_right k ℓ) hu₀

end EntropyInvarianceAndProducts

/-! ### Part 3: Extrinsic Euclidean area growth from finite entropy -/

section EntropyAreaGrowth

/-- **Extrinsic Euclidean ball area growth bound (`ℝ≥0∞` form)**: for every subset
`S ⊆ ℝ^{n+1}`, center `x₀ ∈ ℝ^{n+1}`, and radius `R > 0`,
`μHE[n](S ∩ B_R(x₀)) ≤ e^{1/4} (4π)^{n/2} Rⁿ λ(S)`. -/
theorem measure_inter_ball_le_hypersurfaceEntropy {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    μHE[n] (S ∩ Metric.ball x₀ R) ≤
      ENNReal.ofReal (Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) * R ^ n) *
        hypersurfaceEntropy S := by
  let t₀ : ℝ := R ^ 2
  have ht₀ : 0 < t₀ := sq_pos_of_pos hR
  have h4π : 0 < 4 * Real.pi := by positivity
  let μS := (μHE[n]).restrict S
  have hpt : ∀ x ∈ Metric.ball x₀ R,
      ENNReal.ofReal (Real.exp (-1 / 4)) ≤
        ENNReal.ofReal (MeasureTheory.gaussianVarifoldWeight x₀ t₀ x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdist : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
    have hsq : ‖x - x₀‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
    have hdiv : -(R ^ 2) / (4 * t₀) ≤ -‖x - x₀‖ ^ 2 / (4 * t₀) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have heq : -(R ^ 2) / (4 * t₀) = -1 / 4 := by dsimp [t₀]; field_simp [hR.ne']
    linarith
  have hlint : ENNReal.ofReal (Real.exp (-1 / 4)) * μHE[n] (S ∩ Metric.ball x₀ R) ≤
      ∫⁻ x, ENNReal.ofReal (MeasureTheory.gaussianVarifoldWeight x₀ t₀ x) ∂μS := by
    have hconst : ENNReal.ofReal (Real.exp (-1 / 4)) * μHE[n] (S ∩ Metric.ball x₀ R) =
        ∫⁻ _ in Metric.ball x₀ R, ENNReal.ofReal (Real.exp (-1 / 4)) ∂μS := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Measure.restrict_apply measurableSet_ball, inter_comm]
    rw [hconst]
    exact (setLIntegral_mono' measurableSet_ball hpt).trans
      (setLIntegral_le_lintegral (Metric.ball x₀ R) _)
  let pref : ℝ := (4 * Real.pi * t₀) ^ (-(n : ℝ) / 2)
  have hpref_pos : 0 < pref := Real.rpow_pos_of_pos (by positivity) _
  have hF_le : ENNReal.ofReal pref *
        (ENNReal.ofReal (Real.exp (-1 / 4)) * μHE[n] (S ∩ Metric.ball x₀ R)) ≤
      hypersurfaceEntropy S := by
    refine (?_ : _ ≤ ENNReal.ofReal pref *
      ∫⁻ x, ENNReal.ofReal (MeasureTheory.gaussianVarifoldWeight x₀ t₀ x) ∂μS).trans
      (hypersurfaceGaussianF_le_hypersurfaceEntropy ht₀ S)
    gcongr
  let C : ℝ := Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) * R ^ n
  have hC_pos : 0 < C := by positivity
  have hcancel : C * (pref * Real.exp (-1 / 4)) = 1 := by
    have hR2 : (R ^ 2) ^ (-(n : ℝ) / 2) = (R ^ n)⁻¹ := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
        show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
        Real.rpow_neg hR.le, Real.rpow_natCast]
    have hpref_split : pref = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (R ^ n)⁻¹ := by
      dsimp [pref, t₀]
      rw [Real.mul_rpow h4π.le (sq_nonneg R), hR2]
    have h4π_mul : (4 * Real.pi) ^ ((n : ℝ) / 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h4π, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have hexp_mul : Real.exp (1 / 4) * Real.exp (-1 / 4) = 1 := by
      rw [← Real.exp_add, show (1 / 4 : ℝ) + (-1 / 4) = 0 by ring, Real.exp_zero]
    dsimp [C]
    rw [hpref_split]
    calc Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) * R ^ n *
          ((4 * Real.pi) ^ (-(n : ℝ) / 2) * (R ^ n)⁻¹ * Real.exp (-1 / 4))
        = (Real.exp (1 / 4) * Real.exp (-1 / 4)) *
            ((4 * Real.pi) ^ ((n : ℝ) / 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2)) *
            (R ^ n * (R ^ n)⁻¹) := by ring
      _ = 1 * 1 * 1 := by rw [hexp_mul, h4π_mul, mul_inv_cancel₀ (pow_ne_zero n hR.ne')]
      _ = 1 := by ring
  have hlhs_eq : ENNReal.ofReal C *
      (ENNReal.ofReal pref *
        (ENNReal.ofReal (Real.exp (-1 / 4)) * μHE[n] (S ∩ Metric.ball x₀ R))) =
      μHE[n] (S ∩ Metric.ball x₀ R) := by
    have hprod1 : ENNReal.ofReal C * ENNReal.ofReal pref = ENNReal.ofReal (C * pref) :=
      (ENNReal.ofReal_mul hC_pos.le).symm
    have hprod2 : ENNReal.ofReal (C * pref) * ENNReal.ofReal (Real.exp (-1 / 4)) =
        ENNReal.ofReal (C * (pref * Real.exp (-1 / 4))) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hC_pos.le hpref_pos.le), mul_assoc]
    rw [← mul_assoc, ← mul_assoc, hprod1, hprod2, hcancel, ENNReal.ofReal_one, one_mul]
  rw [← hlhs_eq]
  gcongr

/-- Finite-entropy subsets `S ⊆ ℝ^{n+1}` have finite `μHE[n]`-measure on every Euclidean ball
`B_R(x₀)` (`R > 0`). -/
theorem measure_inter_ball_ne_top_of_hypersurfaceEntropy_ne_top {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hEnt : hypersurfaceEntropy S ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    μHE[n] (S ∩ Metric.ball x₀ R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_inter_ball_le_hypersurfaceEntropy S x₀ hR)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEnt

/-- **Extrinsic Euclidean ball area growth bound (finite real form)**: if `λ(S) < ∞`, then for
every `x₀ ∈ ℝ^{n+1}` and `R > 0`,
`(μHE[n](S ∩ B_R(x₀))).toReal ≤ e^{1/4} (4π)^{n/2} Rⁿ (λ(S)).toReal`. -/
theorem toReal_measure_inter_ball_le_of_hypersurfaceEntropy_ne_top {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hEnt : hypersurfaceEntropy S ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    (μHE[n] (S ∩ Metric.ball x₀ R)).toReal ≤
      Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) * R ^ n *
        (hypersurfaceEntropy S).toReal := by
  let C : ℝ := Real.exp (1 / 4) * (4 * Real.pi) ^ ((n : ℝ) / 2) * R ^ n
  have hC_nonneg : 0 ≤ C := by positivity
  have hrhs_ne_top : ENNReal.ofReal C * hypersurfaceEntropy S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEnt
  have hle := ENNReal.toReal_mono hrhs_ne_top
    (measure_inter_ball_le_hypersurfaceEntropy S x₀ hR)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nonneg] at hle

end EntropyAreaGrowth

/-! ### Part 4: Shrinking-sphere avoidance, half-space, and bounded-domain non-existence -/

section HalfSpaceAndBoundedNonexistence

private lemma nonneg_second_deriv_of_isLocalMin_zero {f : ℝ → ℝ} {f''0 : ℝ}
    (hf0 : f 0 = 0) (hmin : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ f s)
    (hd1 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s)
    (hd1_0 : HasDerivAt f 0 0) (hd2_0 : HasDerivAt (deriv f) f''0 0) :
    0 ≤ f''0 := by
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hmin.and hd1)
  have hderiv0 : deriv f 0 = 0 := hd1_0.deriv
  have hslope : Tendsto (fun c : ℝ ↦ deriv f c / c) (𝓝[≠] 0) (𝓝 f''0) := by
    have hq := hd2_0.tendsto_slope_zero
    simpa [hderiv0, div_eq_inv_mul] using hq
  have hev_neg : ∀ᶠ c in 𝓝[≠] (0 : ℝ), deriv f c / c < 0 :=
    hslope.eventually (Iio_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hev_neg
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev_neg
  let t : ℝ := min (δ / 2) (η / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (half_pos hη_pos)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ht_lt_η : t < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  have hdiff_Icc : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ f s := fun s hs ↦ by
    refine (hδ ?_).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ht_lt_δ
  obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) ht_pos
    (fun s hs ↦ (hdiff_Icc s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hdiff_Icc s (Ioo_subset_Icc_self hs)).hasDerivAt)
    (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s) (continuous_pow 2).continuousOn
    (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
  have hft_nonneg : 0 ≤ f t := by
    refine (hδ ?_).1
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_δ
  rw [hf0, sub_zero, zero_pow two_ne_zero, sub_zero] at hce
  have hc_dist : dist c 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans ht_lt_η
  have hc_neg : deriv f c / c < 0 := hη hc_dist hc.1.ne'
  have hderiv_neg : deriv f c < 0 := by
    have hmul := mul_neg_of_neg_of_pos hc_neg hc.1
    rwa [div_mul_cancel₀ _ hc.1.ne'] at hmul
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  nlinarith [hc.1]

private lemma graphMetric_trace_sqrtInv_eq {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (∑ k : Fin n,
      (‖(WithLp.toLp 2 fun i ↦ sqrtInvGraphMetricMatrix p i k : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        ⟪p, (WithLp.toLp 2 fun i ↦ sqrtInvGraphMetricMatrix p i k :
          EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2)) =
      (n : ℝ) := by
  set R := sqrtInvGraphMetricMatrix p with hR_def
  set G := graphMetricMatrix p with hG_def
  set Ginv := invGraphMetricMatrix p with hGinv_def
  have hR_symm : R.IsSymm := sqrtInvGraphMetricMatrix_isSymm p
  have hGinv_symm_mat : Ginv.IsSymm := invGraphMetricMatrix_isSymm p
  have hterm (k : Fin n) :
      ‖(WithLp.toLp 2 fun i ↦ R i k : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
        ⟪p, (WithLp.toLp 2 fun i ↦ R i k : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, G i j * R i k * R j k := by
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have h1 : (∑ i : Fin n, R i k ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * R i k * R j k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ite_mul, zero_mul, Finset.sum_ite_eq, sq]
    have h2 : (∑ i : Fin n, R i k * p i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (p i * p j) * R i k * R j k := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hG_def, graphMetricMatrix_apply]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, G i j * R i k * R j k) =
      ∑ i : Fin n, ∑ j : Fin n, G i j * ∑ k : Fin n, R i k * R k j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsymm : R j k = R k j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hR_symm.eq k) j
    rw [hsymm]; ring
  rw [hswap]
  have hmul : (∑ i : Fin n, ∑ j : Fin n, G i j * ∑ k : Fin n, R i k * R k j) =
      ∑ i : Fin n, (G * Ginv) i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hRR : (∑ k : Fin n, R i k * R k j) = Ginv i j := by
      rw [← Matrix.mul_apply, hR_def, hGinv_def, sqrtInvGraphMetricMatrix_mul_self]
    have hGinv_symm : Ginv i j = Ginv j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hGinv_symm_mat.eq j) i
    rw [hRR, hGinv_symm]
  rw [hmul]
  simp [G, Ginv, graphMetricMatrix_mul_invGraphMetricMatrix]

private lemma hessian_trace_sqrtInv_eq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    (∑ k : Fin n,
      fderiv ℝ (fderiv ℝ u) x (WithLp.toLp 2 fun i ↦ sqrtInvGraphMetricMatrix (∇ u x) i k)
        (WithLp.toLp 2 fun i ↦ sqrtInvGraphMetricMatrix (∇ u x) i k)) =
      graphAreaElement u x * graphMeanCurvature u x := by
  set R := sqrtInvGraphMetricMatrix (∇ u x) with hR_def
  have hR_symm : R.IsSymm := sqrtInvGraphMetricMatrix_isSymm (∇ u x)
  have hterm (k : Fin n) :
      fderiv ℝ (fderiv ℝ u) x (WithLp.toLp 2 fun i ↦ R i k)
        (WithLp.toLp 2 fun i ↦ R i k) =
      ∑ i : Fin n, ∑ j : Fin n, R i k * R j k *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    let vk : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ R i k
    have hvk : vk = ∑ i : Fin n, R i k • EuclideanSpace.single i (1 : ℝ) := by
      ext m; simp [vk, Pi.single_apply]
    have hright (z : EuclideanSpace ℝ (Fin n)) :
        fderiv ℝ (fderiv ℝ u) x z vk =
          ∑ j : Fin n, R j k * fderiv ℝ (fderiv ℝ u) x z (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hvk]
      rw [_root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]
    have hleft :
        fderiv ℝ (fderiv ℝ u) x vk vk =
          ∑ i : Fin n, R i k * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) vk := by
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ vk).comp (fderiv ℝ (fderiv ℝ u) x)
      have hL : L vk = ∑ i : Fin n, R i k * L (EuclideanSpace.single i 1) := by
        conv_lhs => rw [hvk]
        rw [_root_.map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
      exact hL
    change fderiv ℝ (fderiv ℝ u) x vk vk = _
    rw [hleft]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hright, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        R i k * R j k *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [← sqrtInvGraphMetricMatrix_mul_self (∇ u x), ← hR_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsymm : R j k = R k j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hR_symm.eq k) j
    rw [hsymm]
  rw [hswap, graphMeanCurvature_eq_sum hu,
    mul_inv_cancel_left₀ (graphAreaElement_ne_zero u x)]

/-- **Shrinking-sphere avoidance for the translator PDE** (arbitrary ambient velocity `V ∈ ℝ^{n+1}`,
not necessarily of unit norm): if `Ω ⊆ ℝⁿ` is open, `u ∈ C²(Ω)` has closed graph `S = X_u(Ω)` in
`ℝ^{n+1}` and satisfies `H_u(x) = ⟪ν_u(x), V⟫_ℝ` on `Ω`, then `S` cannot be disjoint from
`closedBall q₀ r₀` (`r₀ > 0`) while `q₀ ∈ S + tStar • V` (`tStar > 0`, `(2n + 1) tStar < r₀²`). -/
theorem not_disjoint_closedBall_and_mem_translate_of_translator_pde {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hS_closed : IsClosed (graphImmersion u '' Ω))
    {V : EuclideanSpace ℝ (Fin (n + 1))}
    (hpde : ∀ x ∈ Ω, graphMeanCurvature u x = ⟪graphUpwardNormal u x, V⟫_ℝ)
    {q₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₀ tStar : ℝ}
    (hr₀ : 0 < r₀) (htStar : 0 < tStar) (hpar : (2 * (n : ℝ) + 1) * tStar < r₀ ^ 2)
    (hdisj : Disjoint (graphImmersion u '' Ω) (Metric.closedBall q₀ r₀))
    (hmem : q₀ ∈ (· + tStar • V) '' (graphImmersion u '' Ω)) :
    False := by
  let S := graphImmersion u '' Ω
  rcases hmem with ⟨p₀, hp₀S, hp₀_eq⟩
  let Φ : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z ↦ ‖z.2 + z.1 • V - q₀‖ ^ 2 + (2 * (n : ℝ) + 1) * z.1 - r₀ ^ 2
  have hΦ_cont : Continuous Φ := by
    refine (((continuous_snd.add (continuous_fst.smul continuous_const)).sub
      continuous_const).norm.pow 2).add (continuous_const.mul continuous_fst) |>.sub
        continuous_const
  let K : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
    {z | z.1 ∈ Icc 0 tStar ∧ z.2 ∈ S ∧ Φ z ≤ 0}
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((hS_closed.preimage continuous_snd).inter (isClosed_le hΦ_cont continuous_const))
  let RK : ℝ := tStar + (r₀ + tStar * ‖V‖ + ‖q₀‖)
  have hK_sub : K ⊆ Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin (n + 1))) RK := by
    intro z ⟨hz_t, _, hz_Φ⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
    have ht_norm : ‖z.1‖ ≤ RK := by
      rw [Real.norm_of_nonneg hz_t.1]
      have : 0 ≤ r₀ + tStar * ‖V‖ + ‖q₀‖ := by positivity
      linarith [hz_t.2]
    have hw_sq : ‖z.2 + z.1 • V - q₀‖ ^ 2 ≤ r₀ ^ 2 := by
      have : 0 ≤ (2 * (n : ℝ) + 1) * z.1 := mul_nonneg (by positivity) hz_t.1
      dsimp [Φ] at hz_Φ; linarith
    have hw_le : ‖z.2 + z.1 • V - q₀‖ ≤ r₀ := by
      nlinarith [norm_nonneg (z.2 + z.1 • V - q₀)]
    have hp_norm : ‖z.2‖ ≤ RK := by
      have hdecomp : z.2 = (z.2 + z.1 • V - q₀) - z.1 • V + q₀ := by abel
      calc ‖z.2‖ = ‖(z.2 + z.1 • V - q₀) - z.1 • V + q₀‖ := congrArg norm hdecomp
        _ ≤ ‖(z.2 + z.1 • V - q₀) - z.1 • V‖ + ‖q₀‖ := norm_add_le _ _
        _ ≤ ‖z.2 + z.1 • V - q₀‖ + ‖z.1 • V‖ + ‖q₀‖ := by
            linarith [norm_sub_le (z.2 + z.1 • V - q₀) (z.1 • V)]
        _ = ‖z.2 + z.1 • V - q₀‖ + z.1 * ‖V‖ + ‖q₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg hz_t.1]
        _ ≤ r₀ + tStar * ‖V‖ + ‖q₀‖ := by
            gcongr; exact hz_t.2
        _ ≤ RK := by dsimp [RK]; linarith [htStar.le]
    exact max_le ht_norm hp_norm
  have hK_cpt : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ RK) hK_closed hK_sub
  have hK_ne : K.Nonempty := by
    refine ⟨(tStar, p₀), ⟨htStar.le, le_rfl⟩, hp₀S, ?_⟩
    dsimp only at hp₀_eq
    dsimp [Φ]; rw [hp₀_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]; linarith
  obtain ⟨⟨t₁, p₁⟩, ⟨ht₁_Icc, hp₁S, hΦ_le⟩, hmin_t⟩ :=
    hK_cpt.exists_isMinOn hK_ne continuous_fst.continuousOn
  rcases hp₁S with ⟨x₁, hx₁Ω, rfl⟩
  let p₁ := graphImmersion u x₁
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_Icc.1 fun h0 ↦ ?_
    subst h0
    have hsq : ‖p₁ - q₀‖ ^ 2 ≤ r₀ ^ 2 := by
      dsimp [Φ, p₁] at hΦ_le; simp at hΦ_le; linarith
    have hle : dist p₁ q₀ ≤ r₀ := by
      rw [dist_eq_norm]; nlinarith [norm_nonneg (p₁ - q₀)]
    exact Set.disjoint_left.mp hdisj ⟨x₁, hx₁Ω, rfl⟩ (Metric.mem_closedBall.mpr hle)
  have hΦ_ge : ∀ x ∈ Ω, 0 ≤ Φ (t₁, graphImmersion u x) := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hcont_s : Continuous (fun s : ℝ ↦ Φ (s, graphImmersion u x)) :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const)
    have hopen_s : IsOpen {s : ℝ | Φ (s, graphImmersion u x) < 0} :=
      isOpen_lt hcont_s continuous_const
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_s t₁ hlt
    let s : ℝ := max (t₁ / 2) (t₁ - δ / 2)
    have hs_lt : s < t₁ := max_lt (half_lt_self ht₁_pos) (by linarith)
    have hs_Icc : s ∈ Icc 0 tStar :=
      ⟨(le_max_left _ _).trans' (half_pos ht₁_pos).le, hs_lt.le.trans ht₁_Icc.2⟩
    have hs_dist : dist s t₁ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
      have : t₁ - δ / 2 ≤ s := le_max_right _ _
      linarith
    have hs_K : (s, graphImmersion u x) ∈ K :=
      ⟨hs_Icc, ⟨x, hx, rfl⟩, (hδ_sub hs_dist).le⟩
    have hle_s : t₁ ≤ s := hmin_t hs_K
    linarith
  have hΦ_eq0 : Φ (t₁, p₁) = 0 := le_antisymm hΦ_le (hΦ_ge x₁ hx₁Ω)
  let w : EuclideanSpace ℝ (Fin (n + 1)) := p₁ + t₁ • V - q₀
  have htime_ineq : 2 * ⟪w, V⟫_ℝ + (2 * (n : ℝ) + 1) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let A := 2 * ⟪w, V⟫_ℝ + (2 * (n : ℝ) + 1)
    let s : ℝ := max (t₁ / 2) (t₁ - A / (2 * (‖V‖ ^ 2 + 1)))
    have hden_pos : 0 < 2 * (‖V‖ ^ 2 + 1) := by positivity
    have hs_lt : s < t₁ := max_lt (half_lt_self ht₁_pos) (sub_lt_self t₁ (div_pos hpos hden_pos))
    have hs_Icc : s ∈ Icc 0 tStar :=
      ⟨(half_pos ht₁_pos).le.trans (le_max_left _ _), hs_lt.le.trans ht₁_Icc.2⟩
    have hΦ_s_pos : 0 < Φ (s, p₁) := by
      by_contra hle
      push Not at hle
      have hs_K : (s, p₁) ∈ K := ⟨hs_Icc, ⟨x₁, hx₁Ω, rfl⟩, hle⟩
      have : t₁ ≤ s := hmin_t hs_K
      linarith
    have hdiff : Φ (s, p₁) - Φ (t₁, p₁) =
        (s - t₁) * (A + (s - t₁) * ‖V‖ ^ 2) := by
      have hvec : p₁ + s • V - q₀ = w + (s - t₁) • V := by
        dsimp [w]; rw [sub_smul]; abel
      dsimp [Φ]
      rw [hvec, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      dsimp [A, w]; ring
    rw [hΦ_eq0, sub_zero] at hdiff
    have hgap : t₁ - s ≤ A / (2 * (‖V‖ ^ 2 + 1)) := by
      have : t₁ - A / (2 * (‖V‖ ^ 2 + 1)) ≤ s := le_max_right _ _
      linarith
    have hquad_le : (t₁ - s) * ‖V‖ ^ 2 ≤ A / 2 := by
      calc (t₁ - s) * ‖V‖ ^ 2
          ≤ (t₁ - s) * (‖V‖ ^ 2 + 1) := by
            gcongr; linarith [sub_pos.mpr hs_lt]
        _ ≤ (A / (2 * (‖V‖ ^ 2 + 1))) * (‖V‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = A / 2 := by field_simp [(by positivity : ‖V‖ ^ 2 + 1 ≠ 0)]
    have hfactor_pos : 0 < A + (s - t₁) * ‖V‖ ^ 2 := by nlinarith
    have hprod_neg : (s - t₁) * (A + (s - t₁) * ‖V‖ ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hs_lt) hfactor_pos
    linarith
  have hu_at : ContDiffAt ℝ 2 u x₁ := hu_cd.contDiffAt (hΩ_open.mem_nhds hx₁Ω)
  have hu_diff_at : DifferentiableAt ℝ u x₁ := hu_at.differentiableAt (by norm_num)
  have hspace_min : ∀ x ∈ Ω, ‖w‖ ^ 2 ≤ ‖graphImmersion u x + t₁ • V - q₀‖ ^ 2 := by
    intro x hx
    have hge := hΦ_ge x hx
    dsimp [Φ] at hge hΦ_eq0
    dsimp [w]; linarith
  have hvar (v : EuclideanSpace ℝ (Fin n)) :
      2 * ⟪horizontalProj w, v⟫_ℝ + 2 * w (Fin.last n) * ⟪∇ u x₁, v⟫_ℝ = 0 ∧
        0 ≤ 2 * (‖v‖ ^ 2 + ⟪∇ u x₁, v⟫_ℝ ^ 2) +
          2 * w (Fin.last n) * fderiv ℝ (fderiv ℝ u) x₁ v v := by
    let φ : ℝ → ℝ := fun s ↦ u (x₁ + s • v) - u x₁
    let γ : ℝ → ℝ := fun s ↦
      2 * s * ⟪horizontalProj w, v⟫_ℝ + 2 * w (Fin.last n) * φ s +
        s ^ 2 * ‖v‖ ^ 2 + φ s ^ 2
    have hγ_eq (s : ℝ) :
        γ s = ‖graphImmersion u (x₁ + s • v) + t₁ • V - q₀‖ ^ 2 - ‖w‖ ^ 2 := by
      let δp := graphImmersion u (x₁ + s • v) - p₁
      have hdecomp : graphImmersion u (x₁ + s • v) + t₁ • V - q₀ = w + δp := by
        dsimp [w, δp, p₁]; abel
      have hinner_δp : ⟪w, δp⟫_ℝ =
          s * ⟪horizontalProj w, v⟫_ℝ + w (Fin.last n) * φ s := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
        simp only [δp, p₁, φ, PiLp.sub_apply, graphImmersion_castSucc, graphImmersion_last,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
          horizontalProj_apply_coord, RCLike.inner_apply, conj_trivial]
        rw [Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
        · ring
      have hnorm_δp : ‖δp‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 + φ s ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
        simp only [δp, p₁, φ, PiLp.sub_apply, graphImmersion_castSucc, graphImmersion_last,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdecomp, norm_add_sq_real, hinner_δp, hnorm_δp]
      dsimp [γ]; ring
    have hγ0 : γ 0 = 0 := by simp [γ, φ]
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hcurve_cont : Continuous (fun s : ℝ ↦ x₁ + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ_nonneg_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ γ s := by
      have htend : Tendsto (fun s : ℝ ↦ x₁ + s • v) (𝓝 (0 : ℝ)) (𝓝 x₁) := by
        simpa using hcurve_cont.tendsto (0 : ℝ)
      filter_upwards [htend.eventually (hΩ_open.mem_nhds hx₁Ω)] with s hs
      rw [hγ_eq]
      linarith [hspace_min (x₁ + s • v) hs]
    have hmin_γ : IsLocalMin γ 0 :=
      Filter.EventuallyLE.isLocalMin hγ_nonneg_ev hγ0.symm isLocalMin_const
    have hev_u_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (x₁ + s • v) := by
      have hu_ev : ∀ᶠ y in 𝓝 x₁, DifferentiableAt ℝ u y := by
        filter_upwards [hu_at.eventually (by simp)] with y hy
        exact hy.differentiableAt (by norm_num)
      exact (hcurve_cont.tendsto 0).eventually (by simpa using hu_ev)
    have hφ_hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt φ (fderiv ℝ u (x₁ + s • v) v) s := by
      filter_upwards [hev_u_diff] with s hs
      have hc : HasDerivAt (fun r : ℝ ↦ x₁ + r • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add x₁
      exact (hs.hasFDerivAt.comp_hasDerivAt s hc).sub_const (u x₁)
    have hφ_d0 : HasDerivAt φ ⟪∇ u x₁, v⟫_ℝ 0 := by
      have hc : HasDerivAt (fun r : ℝ ↦ x₁ + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₁
      have hu0 : HasFDerivAt u (fderiv ℝ u x₁) (x₁ + (0 : ℝ) • v) := by
        simpa using hu_diff_at.hasFDerivAt
      have hd := (hu0.comp_hasDerivAt (0 : ℝ) hc).sub_const (u x₁)
      rwa [← inner_gradient_left] at hd
    let γ' : ℝ → ℝ := fun s ↦
      2 * ⟪horizontalProj w, v⟫_ℝ + 2 * w (Fin.last n) * fderiv ℝ u (x₁ + s • v) v +
        2 * s * ‖v‖ ^ 2 + 2 * φ s * fderiv ℝ u (x₁ + s • v) v
    have hγ_hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt γ (γ' s) s := by
      filter_upwards [hφ_hd] with s hs
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r * ⟪horizontalProj w, v⟫_ℝ)
          (2 * ⟪horizontalProj w, v⟫_ℝ) s := by
        simpa [mul_comm, mul_assoc] using
          ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const ⟪horizontalProj w, v⟫_ℝ
      have h2 : HasDerivAt (fun r : ℝ ↦ 2 * w (Fin.last n) * φ r)
          (2 * w (Fin.last n) * fderiv ℝ u (x₁ + s • v) v) s :=
        hs.const_mul (2 * w (Fin.last n))
      have h3 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * ‖v‖ ^ 2) (2 * s * ‖v‖ ^ 2) s := by
        simpa [Nat.cast_ofNat] using (hasDerivAt_pow 2 s).mul_const (‖v‖ ^ 2)
      have h4 : HasDerivAt (fun r : ℝ ↦ φ r ^ 2)
          (2 * φ s * fderiv ℝ u (x₁ + s • v) v) s :=
        ((hasDerivAt_pow 2 (φ s)).comp s hs).congr_deriv (by norm_num)
      exact ((h1.add h2).add h3).add h4
    have hγ_d0 : HasDerivAt γ
        (2 * ⟪horizontalProj w, v⟫_ℝ + 2 * w (Fin.last n) * ⟪∇ u x₁, v⟫_ℝ) 0 := by
      have hd := hγ_hd.self_of_nhds
      dsimp [γ'] at hd
      rw [zero_smul, add_zero, hφ0, mul_zero, zero_mul, add_zero, zero_mul, add_zero,
        ← inner_gradient_left] at hd
      exact hd
    have hfirst : 2 * ⟪horizontalProj w, v⟫_ℝ + 2 * w (Fin.last n) * ⟪∇ u x₁, v⟫_ℝ = 0 :=
      hmin_γ.hasDerivAt_eq_zero hγ_d0
    refine ⟨hfirst, ?_⟩
    have hγ_deriv_ev : deriv γ =ᶠ[𝓝 (0 : ℝ)] γ' := hγ_hd.mono fun _ hs ↦ hs.deriv
    have hfd_u2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x₁ + s • v) v)
        (fderiv ℝ (fderiv ℝ u) x₁ v v) 0 := by
      have hc : HasDerivAt (fun r : ℝ ↦ x₁ + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₁
      have hf2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x₁) (x₁ + (0 : ℝ) • v) := by
        simpa using hu_at.hasFDerivAt_fderiv le_rfl
      have hcomp := hf2.comp_hasDerivAt (0 : ℝ) hc
      exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp)
    have hγ'_d0 : HasDerivAt γ'
        (2 * (‖v‖ ^ 2 + ⟪∇ u x₁, v⟫_ℝ ^ 2) +
          2 * w (Fin.last n) * fderiv ℝ (fderiv ℝ u) x₁ v v) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ 2 * ⟪horizontalProj w, v⟫_ℝ) 0 0 :=
        hasDerivAt_const 0 _
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * w (Fin.last n) * fderiv ℝ u (x₁ + s • v) v)
          (2 * w (Fin.last n) * fderiv ℝ (fderiv ℝ u) x₁ v v) 0 :=
        hfd_u2.const_mul (2 * w (Fin.last n))
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s * ‖v‖ ^ 2) (2 * ‖v‖ ^ 2) 0 := by
        simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (‖v‖ ^ 2)
      have h4 : HasDerivAt (fun s : ℝ ↦ 2 * φ s * fderiv ℝ u (x₁ + s • v) v)
          (2 * ⟪∇ u x₁, v⟫_ℝ ^ 2) 0 := by
        have hp := (hφ_d0.const_mul 2).mul hfd_u2
        rw [zero_smul, add_zero, hφ0, mul_zero, zero_mul, add_zero, ← inner_gradient_left] at hp
        exact hp.congr_deriv (by ring)
      exact (((h1.add h2).add h3).add h4).congr_deriv (by ring)
    have hd2_γ : HasDerivAt (deriv γ)
        (2 * (‖v‖ ^ 2 + ⟪∇ u x₁, v⟫_ℝ ^ 2) +
          2 * w (Fin.last n) * fderiv ℝ (fderiv ℝ u) x₁ v v) 0 :=
      hγ_deriv_ev.hasDerivAt_iff.mpr hγ'_d0
    exact nonneg_second_deriv_of_isLocalMin_zero hγ0 hγ_nonneg_ev
      (hγ_hd.mono fun _ hs ↦ hs.differentiableAt) (hfirst ▸ hγ_d0) hd2_γ
  have hw_normal : w = (graphAreaElement u x₁ * w (Fin.last n)) • graphUpwardNormal u x₁ := by
    have hcoord (i : Fin n) : w i.castSucc = -w (Fin.last n) * (∇ u x₁) i := by
      have h1 := (hvar (EuclideanSpace.single i (1 : ℝ))).1
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, conj_trivial,
        conj_trivial, one_mul, one_mul, horizontalProj_apply_coord] at h1
      linarith
    have hv_ne : graphAreaElement u x₁ ≠ 0 := graphAreaElement_ne_zero u x₁
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [PiLp.smul_apply, smul_eq_mul, graphUpwardNormal_last]; field_simp [hv_ne]
    · simp only [PiLp.smul_apply, smul_eq_mul, graphUpwardNormal_castSucc, hcoord i]
      field_simp [hv_ne]
  let R := sqrtInvGraphMetricMatrix (∇ u x₁)
  have hsum_nonneg : 0 ≤ ∑ k : Fin n,
      (2 * (‖(WithLp.toLp 2 fun i ↦ R i k : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
          ⟪∇ u x₁, (WithLp.toLp 2 fun i ↦ R i k : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2) +
        2 * w (Fin.last n) *
          fderiv ℝ (fderiv ℝ u) x₁ (WithLp.toLp 2 fun i ↦ R i k)
            (WithLp.toLp 2 fun i ↦ R i k)) :=
    Finset.sum_nonneg fun k _ ↦ (hvar (WithLp.toLp 2 fun i ↦ R i k)).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    graphMetric_trace_sqrtInv_eq (∇ u x₁), hessian_trace_sqrtInv_eq hu_at] at hsum_nonneg
  have hinner_wV : w (Fin.last n) * (graphAreaElement u x₁ * graphMeanCurvature u x₁) =
      ⟪w, V⟫_ℝ := by
    rw [hpde x₁ hx₁Ω]
    conv_rhs => rw [hw_normal]
    rw [real_inner_smul_left]; ring
  rw [mul_assoc, hinner_wV] at hsum_nonneg
  linarith

/-- **Kim–Pyo half-space non-existence theorem**: an extrinsically closed graphical translating
soliton `u` on `Ω ⊆ ℝⁿ` moving with unit velocity `V` cannot lie in any closed half-space
`{p ∈ ℝ^{n+1} | ⟪p, η⟫_ℝ ≤ b}` whose unit outer normal `η` satisfies `⟪η, V⟫_ℝ > 0`. -/
theorem not_translator_subset_halfSpace {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {V η : EuclideanSpace ℝ (Fin (n + 1))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω V u)
    (hS_closed : IsClosed (graphImmersion u '' Ω))
    (hη : ‖η‖ = 1) (hinner : 0 < ⟪η, V⟫_ℝ) (b : ℝ) :
    ¬ (graphImmersion u '' Ω ⊆ {p | ⟪p, η⟫_ℝ ≤ b}) := by
  intro hsub
  rcases isGraphicalTranslatorOn_iff.mp hu with ⟨⟨x₀, hx₀⟩, hΩ_open, _, hu_cd, hpde⟩
  let p₀ := graphImmersion u x₀
  have hp₀_le : ⟪p₀, η⟫_ℝ ≤ b := hsub ⟨x₀, hx₀, rfl⟩
  let d₀ : ℝ := b - ⟪p₀, η⟫_ℝ
  have hd₀_nonneg : 0 ≤ d₀ := sub_nonneg.mpr hp₀_le
  let α : ℝ := ⟪η, V⟫_ℝ
  have hα_pos : 0 < α := hinner
  let A : ℝ := (2 * (n : ℝ) + 1) / α
  have hA_pos : 0 < A := div_pos (by positivity) hα_pos
  let r₀ : ℝ := A + d₀ + 2
  have hr₀_pos : 0 < r₀ := by positivity
  let L : ℝ := d₀ + r₀ + 1
  have hL_pos : 0 < L := by positivity
  let tStar : ℝ := L / α
  have htStar_pos : 0 < tStar := div_pos hL_pos hα_pos
  have hpar : (2 * (n : ℝ) + 1) * tStar < r₀ ^ 2 := by
    have heq : (2 * (n : ℝ) + 1) * tStar = A * L := by
      dsimp [A, tStar]; ring
    rw [heq]
    dsimp [L, r₀]
    nlinarith [sq_nonneg d₀]
  let q₀ : EuclideanSpace ℝ (Fin (n + 1)) := p₀ + tStar • V
  have hq₀_eta : ⟪q₀, η⟫_ℝ = b + r₀ + 1 := by
    have hVη : ⟪V, η⟫_ℝ = α := real_inner_comm η V
    have htα : tStar * α = L := div_mul_cancel₀ L hα_pos.ne'
    dsimp [q₀]
    rw [inner_add_left, real_inner_smul_left, hVη, htα]
    dsimp [L, d₀]; ring
  have hdisj : Disjoint (graphImmersion u '' Ω) (Metric.closedBall q₀ r₀) := by
    refine Set.disjoint_left.mpr fun p hpS hpB ↦ ?_
    have hp_le : ⟪p, η⟫_ℝ ≤ b := hsub hpS
    have hpq_le : ‖p - q₀‖ ≤ r₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hpB
    have hcs : |⟪p - q₀, η⟫_ℝ| ≤ r₀ := by
      calc |⟪p - q₀, η⟫_ℝ| ≤ ‖p - q₀‖ * ‖η‖ := abs_real_inner_le_norm (p - q₀) η
        _ = ‖p - q₀‖ := by rw [hη, mul_one]
        _ ≤ r₀ := hpq_le
    have hp_ge : b + 1 ≤ ⟪p, η⟫_ℝ := by
      have hdecomp : ⟪p, η⟫_ℝ = ⟪q₀, η⟫_ℝ + ⟪p - q₀, η⟫_ℝ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith [(abs_le.mp hcs).1]
    linarith
  exact not_disjoint_closedBall_and_mem_translate_of_translator_pde hΩ_open
    (hu_cd.of_le (by simp)) hS_closed hpde hr₀_pos htStar_pos hpar hdisj
    ⟨p₀, ⟨x₀, hx₀, rfl⟩, rfl⟩

/-- **Bounded-domain non-existence of non-vertical graphical translating solitons**: no
extrinsically closed graphical translating soliton moving in a non-vertical direction exists over
a bounded open domain `Ω ⊆ ℝⁿ`. -/
theorem not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {V : EuclideanSpace ℝ (Fin (n + 1))} (hV : IsNonVerticalDirection V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω V u)
    (hS_closed : IsClosed (graphImmersion u '' Ω)) :
    False := by
  let V' := horizontalProj V
  have hV'_ne : V' ≠ 0 := isNonVerticalDirection_iff_horizontalProj_ne_zero.mp hV
  have hV'_pos : 0 < ‖V'‖ := norm_pos_iff.mpr hV'_ne
  let η : EuclideanSpace ℝ (Fin (n + 1)) := ‖V'‖⁻¹ • graphSplitCLE n (V', 0)
  have hnorm_base : ‖graphSplitCLE n (V', 0)‖ = ‖V'‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
    simp
  have hη_norm : ‖η‖ = 1 := by
    dsimp [η]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV'_pos.le), hnorm_base,
      inv_mul_cancel₀ hV'_pos.ne']
  have hinner : 0 < ⟪η, V⟫_ℝ := by
    have hbase_V : ⟪graphSplitCLE n (V', 0), V⟫_ℝ = ‖V'‖ ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
      simp only [graphSplitCLE_castSucc, graphSplitCLE_last, RCLike.inner_apply,
        conj_trivial, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [V', horizontalProj_apply_coord, sq]
    dsimp [η]
    rw [real_inner_smul_left, hbase_V]
    have : ‖V'‖⁻¹ * ‖V'‖ ^ 2 = ‖V'‖ := by field_simp [hV'_pos.ne']
    linarith
  obtain ⟨R, hR_sub⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hsub : graphImmersion u '' Ω ⊆ {p | ⟪p, η⟫_ℝ ≤ R} := by
    rintro _ ⟨x, hxΩ, rfl⟩
    have hx_le : ‖x‖ ≤ R := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR_sub hxΩ)
    have hp_eta : ⟪graphImmersion u x, η⟫_ℝ = ‖V'‖⁻¹ * ⟪x, V'⟫_ℝ := by
      dsimp [η]
      rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
      simp only [graphSplitCLE_castSucc, graphSplitCLE_last, graphImmersion_castSucc,
        RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
    simp only [Set.mem_ofPred_eq, hp_eta]
    have hcs : ⟪x, V'⟫_ℝ ≤ ‖x‖ * ‖V'‖ := real_inner_le_norm x V'
    calc ‖V'‖⁻¹ * ⟪x, V'⟫_ℝ
        ≤ ‖V'‖⁻¹ * (‖x‖ * ‖V'‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hV'_pos.le)
      _ = ‖x‖ := by field_simp [hV'_pos.ne']
      _ ≤ R := hx_le
  exact not_translator_subset_halfSpace hu hS_closed hη_norm hinner R hsub

/-- Extrinsic-completeness (`IsComplete`) formulation of
`TranslatingSoliton.not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection`. -/
theorem not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection_of_isComplete {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {V : EuclideanSpace ℝ (Fin (n + 1))} (hV : IsNonVerticalDirection V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω V u)
    (hS_complete : IsComplete (graphImmersion u '' Ω)) :
    False :=
  not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection hΩ_bdd hV hu
    (isComplete_image_graphImmersion_iff_isClosed.mp hS_complete)

/-- Proper-immersion (`IsProperMap`) formulation of
`TranslatingSoliton.not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection`. -/
theorem not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection_of_isProperMap {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {V : EuclideanSpace ℝ (Fin (n + 1))} (hV : IsNonVerticalDirection V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω V u)
    (hS_proper : IsProperMap (fun x : Ω ↦ graphImmersion u x.val)) :
    False :=
  not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection hΩ_bdd hV hu
    ((isProperMap_graphImmersion_iff_isClosed
      (isGraphicalTranslatorOn_iff.mp hu).2.2.2.1.continuousOn).mp hS_proper)

end HalfSpaceAndBoundedNonexistence

end TranslatingSoliton

end
