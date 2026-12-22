module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.RandomPolytope.BoundarySample
public import PaperLib.Geometry.RandomPolytope.SmoothCurvature

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import PaperLib.Geometry.RandomPolytope.CapCovering
import PaperLib.Geometry.RandomPolytope.CapMeasure
import PaperLib.Geometry.RandomPolytope.DumbgenWalther
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Glasauer–Schneider Boundary Hausdorff Convergence Theorem

Weighted boundary Hausdorff sampling measures `ConvexBody.boundaryDensityMeasure` and
`ConvexBody.boundaryDensitySampleMeasure`, the Glasauer–Schneider asymptotic constants
`ConvexBody.glasauerSchneiderConst` ($c(K, h)$) and `ConvexBody.glasauerSchneiderUniformConst`
($c_K$), closed-form evaluations on Euclidean balls and the planar unit disk, the proof under
standard Lean axioms of
the Glasauer–Schneider convergence-in-probability theorem
(`ConvexBody.tendsto_in_prob_glasauer_schneider`), its uniform boundary sampling, `L^p`-moment, and
expectation corollaries (`ConvexBody.tendsto_in_prob_glasauer_schneider_uniform`,
`ConvexBody.tendsto_integral_rpow_glasauer_schneider_uniform`,
`ConvexBody.tendsto_integral_glasauer_schneider_uniform`), and $C^3_+$-sharpness witnesses.

## Main declarations

- **Weighted boundary sampling** (`ConvexBody`): `ConvexBody.boundaryDensityMeasure`,
  `ConvexBody.boundaryDensityMeasure_def`, `ConvexBody.boundaryDensityMeasure_apply`,
  `ConvexBody.boundaryDensitySampleMeasure`, `ConvexBody.boundaryDensitySampleMeasure_def`,
  `ConvexBody.isProbabilityMeasure_boundaryDensityMeasure`,
  `ConvexBody.isProbabilityMeasure_boundaryDensitySampleMeasure`,
  `ConvexBody.uniformDensity_frontier_props`,
  `ConvexBody.boundaryDensityMeasure_const_eq_boundaryUniformMeasure`,
  `ConvexBody.boundaryDensitySampleMeasure_const_eq_boundarySampleMeasure`.
- **Glasauer–Schneider constants** (`ConvexBody`): `ConvexBody.glasauerSchneiderConst`,
  `ConvexBody.glasauerSchneiderConst_def`, `ConvexBody.glasauerSchneiderUniformConst`,
  `ConvexBody.glasauerSchneiderUniformConst_def`,
  `ConvexBody.IsSmooth.glasauerSchneiderConst_const_eq_uniform`,
  `ConvexBody.IsC2Plus.glasauerSchneiderConst_const_eq_uniform`,
  `ConvexBody.IsC2Plus.glasauerSchneiderConst_pos`,
  `ConvexBody.IsC2Plus.glasauerSchneiderUniformConst_pos`,
  `ConvexBody.sSup_sqrt_gaussKroneckerCurvature_closedBall`,
  `ConvexBody.glasauerSchneiderUniformConst_closedBall`,
  `ConvexBody.glasauerSchneiderUniformConst_unitBall_two`.
- **Glasauer–Schneider theorem & uniform corollaries** (`ConvexBody`):
  `ConvexBody.tendsto_in_prob_glasauer_schneider`,
  `ConvexBody.tendsto_in_prob_glasauer_schneider_uniform`,
  `ConvexBody.tendsto_integral_rpow_glasauer_schneider_uniform`,
  `ConvexBody.tendsto_integral_glasauer_schneider_uniform`.
- **witnesses under standard Lean axioms** (`ConvexBody`):
  `ConvexBody.glasauerSchneiderConst_unitBall_two_uniform`,
  `ConvexBody.tendsto_integral_polytope_smooth_scale_atTop`,
  `ConvexBody.not_tendsto_in_prob_polytope_smooth_scale`,
  `ConvexBody.exists_polytope_not_tendsto_in_prob_glasauer_schneider_fin_two`.

## References

* Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner, *Random
  approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### 1. Weighted Boundary Density Measure and Product Sample Measure -/

/-- The **weighted boundary measure** $\nu_h = h\,\mathcal{H}^{d-1}\!\llcorner_{\partial K}$ on the
topological boundary of `K` with density `h : E → ℝ` relative to `μHE[dim E - 1]`. -/
noncomputable def boundaryDensityMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) (h : E → ℝ) :
    Measure E :=
  ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (frontier (K : Set E))).withDensity
    (fun x ↦ ENNReal.ofReal (h x))

/-- The `n`-fold product measure $\nu_h^{\otimes n}$ on `Fin n → E` of independent boundary samples
drawn from `K.boundaryDensityMeasure h`. -/
noncomputable def boundaryDensitySampleMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (h : E → ℝ) (n : ℕ) : Measure (Fin n → E) :=
  Measure.pi (fun _ : Fin n ↦ K.boundaryDensityMeasure h)

section BoundaryDensityAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional unfolding of `ConvexBody.boundaryDensityMeasure`. -/
theorem boundaryDensityMeasure_def (K : ConvexBody E) (h : E → ℝ) :
    K.boundaryDensityMeasure h =
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (frontier (K : Set E))).withDensity
        (fun x ↦ ENNReal.ofReal (h x)) :=
  (rfl)

@[simp, grind =]
theorem boundaryDensityMeasure_apply (K : ConvexBody E) (h : E → ℝ) {s : Set E}
    (hs : MeasurableSet s) :
    K.boundaryDensityMeasure h s =
      ∫⁻ x in s ∩ frontier (K : Set E), ENNReal.ofReal (h x) ∂μHE[Module.finrank ℝ E - 1] := by
  rw [boundaryDensityMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- Definitional unfolding of `ConvexBody.boundaryDensitySampleMeasure`. -/
theorem boundaryDensitySampleMeasure_def (K : ConvexBody E) (h : E → ℝ) (n : ℕ) :
    K.boundaryDensitySampleMeasure h n = Measure.pi (fun _ : Fin n ↦ K.boundaryDensityMeasure h) :=
  (rfl)

/-- If `h` is nonnegative on `frontier (K : Set E)` and `∫ x in frontier K, h x ∂μHE[d - 1] = 1`,
then `K.boundaryDensityMeasure h` is a probability measure. -/
theorem isProbabilityMeasure_boundaryDensityMeasure (K : ConvexBody E) {h : E → ℝ}
    (hh_nonneg : ∀ x ∈ frontier (K : Set E), 0 ≤ h x)
    (hh_norm : ∫ x in frontier (K : Set E), h x ∂μHE[Module.finrank ℝ E - 1] = 1) :
    IsProbabilityMeasure (K.boundaryDensityMeasure h) := by
  let ν : Measure E := (μHE[Module.finrank ℝ E - 1] : Measure E).restrict (frontier (K : Set E))
  have hh_int : Integrable h ν := by
    by_contra hnot; exact one_ne_zero (hh_norm.symm.trans (integral_undef hnot))
  have hh_ae : 0 ≤ᵐ[ν] h := ae_restrict_of_forall_mem isClosed_frontier.measurableSet hh_nonneg
  refine ⟨?_⟩
  rw [boundaryDensityMeasure_apply K h MeasurableSet.univ, Set.univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal hh_int hh_ae, hh_norm, ENNReal.ofReal_one]

/-- If `h` is nonnegative on `frontier (K : Set E)` and `∫ x in frontier K, h x ∂μHE[d - 1] = 1`,
then `K.boundaryDensitySampleMeasure h n` is a probability measure for every `n : ℕ`. -/
theorem isProbabilityMeasure_boundaryDensitySampleMeasure (K : ConvexBody E) {h : E → ℝ}
    (hh_nonneg : ∀ x ∈ frontier (K : Set E), 0 ≤ h x)
    (hh_norm : ∫ x in frontier (K : Set E), h x ∂μHE[Module.finrank ℝ E - 1] = 1) (n : ℕ) :
    IsProbabilityMeasure (K.boundaryDensitySampleMeasure h n) := by
  have := K.isProbabilityMeasure_boundaryDensityMeasure hh_nonneg hh_norm
  rw [boundaryDensitySampleMeasure_def]; infer_instance

/-- For the constant density `h ≡ ((μHE[dim E - 1] (frontier K)).toReal)⁻¹`, the weighted boundary
measure `K.boundaryDensityMeasure h` coincides with `Convex.boundaryUniformMeasure (K : Set E)`. -/
@[simp, grind =]
theorem boundaryDensityMeasure_const_eq_boundaryUniformMeasure (K : ConvexBody E) :
    K.boundaryDensityMeasure
        (fun _ : E ↦ ((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal)⁻¹) =
      Convex.boundaryUniformMeasure (K : Set E) := by
  rw [boundaryDensityMeasure_def, Convex.boundaryUniformMeasure_def, withDensity_const]
  rcases eq_or_ne (μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))) 0 with hm0 | hm0
  · rw [Measure.restrict_eq_zero.mpr hm0, smul_zero, smul_zero]
  · rcases eq_or_ne (μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))) ∞ with hmt | hmt
    · rw [hmt]; simp
    · rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm0 hmt), ENNReal.ofReal_toReal hmt]

/-- For the constant density `h ≡ ((μHE[dim E - 1] (frontier K)).toReal)⁻¹`, the `n`-fold weighted
sample measure coincides with `Convex.boundarySampleMeasure (K : Set E) n`. -/
@[simp, grind =]
theorem boundaryDensitySampleMeasure_const_eq_boundarySampleMeasure (K : ConvexBody E) (n : ℕ) :
    K.boundaryDensitySampleMeasure
        (fun _ : E ↦ ((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal)⁻¹) n =
      Convex.boundarySampleMeasure (K : Set E) n := by
  rw [boundaryDensitySampleMeasure_def, Convex.boundarySampleMeasure_def]
  simp only [boundaryDensityMeasure_const_eq_boundaryUniformMeasure]

end BoundaryDensityAPI

/-- When `0 < μHE[dim E - 1] (frontier K) < ∞`, the constant function
`x ↦ ((μHE[dim E - 1] (frontier K)).toReal)⁻¹` is `C¹`, strictly positive on `frontier K`, and
integrates to `1` over `frontier K` with respect to `μHE[dim E - 1]`. -/
theorem uniformDensity_frontier_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E)
    (hpos : 0 < μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)))
    (hfin : μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)) < ∞) :
    let h : E → ℝ := fun _ ↦ ((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal)⁻¹
    ContDiff ℝ 1 h ∧ (∀ x ∈ frontier (K : Set E), 0 < h x) ∧
      ∫ x in frontier (K : Set E), h x ∂μHE[Module.finrank ℝ E - 1] = 1 := by
  have htoReal : 0 < (μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  refine ⟨contDiff_const, fun _ _ ↦ inv_pos.mpr htoReal, ?_⟩
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_inv_cancel₀ htoReal.ne']

/-! ### 2. Glasauer–Schneider Asymptotic Constants $c(K, h)$ and $c_K$ -/

/-- The **Glasauer–Schneider constant**
$c(K, h) = \frac{1}{2}\bigl(\frac{1}{\kappa_{d-1}}
  \sup_{x \in \partial K} \frac{\sqrt{\kappa_K(x)}}{h(x)}\bigr)^{2/(d-1)}$. -/
noncomputable def glasauerSchneiderConst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) (hSmooth : K.IsSmooth) (h : E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 / ConvexBody.unitBallVol (Module.finrank ℝ E - 1)) *
    sSup ((fun x : E ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x) / h x) ''
      frontier (K : Set E))) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))

/-- Definitional unfolding of `ConvexBody.glasauerSchneiderConst`. -/
theorem glasauerSchneiderConst_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ConvexBody E) (hSmooth : K.IsSmooth) (h : E → ℝ) :
    K.glasauerSchneiderConst hSmooth h =
      (1 / 2 : ℝ) * ((1 / ConvexBody.unitBallVol (Module.finrank ℝ E - 1)) *
        sSup ((fun x : E ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x) / h x) ''
          frontier (K : Set E))) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) :=
  (rfl)

/-- The **uniform Glasauer–Schneider constant**
$c_K = \frac{1}{2}\bigl(\frac{\mathcal{H}^{d-1}(\partial K)}{\kappa_{d-1}}
  \sup_{x \in \partial K} \sqrt{\kappa_K(x)}\bigr)^{2/(d-1)}$. -/
noncomputable def glasauerSchneiderUniformConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) (hSmooth : K.IsSmooth) : ℝ :=
  (1 / 2 : ℝ) * (((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal /
    ConvexBody.unitBallVol (Module.finrank ℝ E - 1)) *
    sSup ((fun x : E ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x)) ''
      frontier (K : Set E))) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))

section GlasauerSchneiderConstAPI

/-- Strict positivity of `glasauerSchneiderConst` on any `C²_+` convex body in dimension `d ≥ 2` for
any density `h` continuous and strictly positive on `frontier (K : Set E)`. -/
theorem IsC2Plus.glasauerSchneiderConst_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) {h : E → ℝ} (hh_cont : ContinuousOn h (frontier (K : Set E)))
    (hh_pos : ∀ x ∈ frontier (K : Set E), 0 < h x) :
    0 < K.glasauerSchneiderConst (hK.isSmooth hdim) h := by
  have hfr_cpt : IsCompact (frontier (K : Set E)) := K.isCompact.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans_eq K.isClosed.closure_eq)
  obtain ⟨x₀, hx₀, -, -, -, -, -, -⟩ := hK.exists_isMinOn_isMaxOn_gaussKroneckerCurvature hdim
  let f : E → ℝ := fun x ↦ Real.sqrt (K.gaussKroneckerCurvature (hK.isSmooth hdim) x) / h x
  have hf_cont : ContinuousOn f (frontier (K : Set E)) :=
    (hK.continuousOn_gaussKroneckerCurvature hdim).sqrt.div hh_cont fun x hx ↦ (hh_pos x hx).ne'
  have hbdd : BddAbove (f '' frontier (K : Set E)) :=
    (hfr_cpt.image_of_continuousOn hf_cont).bddAbove
  have hfx₀_pos : 0 < f x₀ :=
    div_pos (Real.sqrt_pos.mpr (hK.gaussKroneckerCurvature_pos hdim hx₀)) (hh_pos x₀ hx₀)
  have hsup_pos : 0 < sSup (f '' frontier (K : Set E)) :=
    hfx₀_pos.trans_le (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  rw [glasauerSchneiderConst_def]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos
    (mul_pos (div_pos one_pos (ConvexBody.unitBallVol_pos _)) hsup_pos) _)

/-- On `frontier (ConvexBody.closedBall x₀ r)` (`r > 0`) in a nontrivial space `E`, the supremum of
$\sqrt{\kappa_B}$ equals $(r^{(d - 1)/2})^{-1}$. -/
theorem sSup_sqrt_gaussKroneckerCurvature_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hSmooth : (ConvexBody.closedBall x₀ _ hr.le).IsSmooth) :
    sSup ((fun x : E ↦ Real.sqrt ((ConvexBody.closedBall x₀ _ hr.le).gaussKroneckerCurvature
      hSmooth x)) '' frontier (ConvexBody.closedBall x₀ _ hr.le : Set E)) =
      (r ^ (((Module.finrank ℝ E : ℝ) - 1) / 2))⁻¹ := by
  have hfr_ne : (frontier (ConvexBody.closedBall x₀ _ hr.le : Set E)).Nonempty := by
    rw [coe_closedBall, frontier_closedBall x₀ hr.ne']; exact NormedSpace.sphere_nonempty.mpr hr.le
  have hconst : ∀ x ∈ frontier (ConvexBody.closedBall x₀ _ hr.le : Set E),
      Real.sqrt ((ConvexBody.closedBall x₀ _ hr.le).gaussKroneckerCurvature hSmooth x) =
        (r ^ (((Module.finrank ℝ E : ℝ) - 1) / 2))⁻¹ := fun x hx ↦ by
    rw [gaussKroneckerCurvature_closedBall x₀ hr hSmooth hx, Real.sqrt_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast r (Module.finrank ℝ E - 1), ← Real.rpow_mul hr.le,
      Nat.cast_sub Module.finrank_pos, Nat.cast_one, mul_one_div]
  have himg : ((fun x : E ↦ Real.sqrt ((ConvexBody.closedBall x₀ _ hr.le).gaussKroneckerCurvature
      hSmooth x)) '' frontier (ConvexBody.closedBall x₀ _ hr.le : Set E)) =
      {(r ^ (((Module.finrank ℝ E : ℝ) - 1) / 2))⁻¹} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]; rcases hfr_ne with ⟨x₁, hx₁⟩
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy.symm.trans (hconst x hx),
      fun hy ↦ ⟨x₁, hx₁, (hconst x₁ hx₁).trans hy.symm⟩⟩
  rw [himg, csSup_singleton]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional unfolding of `ConvexBody.glasauerSchneiderUniformConst`. -/
theorem glasauerSchneiderUniformConst_def (K : ConvexBody E) (hSmooth : K.IsSmooth) :
    K.glasauerSchneiderUniformConst hSmooth =
      (1 / 2 : ℝ) * (((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal /
        ConvexBody.unitBallVol (Module.finrank ℝ E - 1)) *
        sSup ((fun x : E ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x)) ''
          frontier (K : Set E))) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) := (rfl)

/-- Evaluating `glasauerSchneiderConst` at the constant uniform boundary density recovers
`glasauerSchneiderUniformConst` for any smooth convex body `K`. -/
theorem IsSmooth.glasauerSchneiderConst_const_eq_uniform {K : ConvexBody E}
    (hSmooth : K.IsSmooth) :
    K.glasauerSchneiderConst hSmooth
        (fun _ : E ↦ ((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal)⁻¹) =
      K.glasauerSchneiderUniformConst hSmooth := by
  set P : ℝ := (μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal
  have himg : ((fun x : E ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x) / P⁻¹) ''
      frontier (K : Set E)) =
      P • ((fun x : E ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x)) ''
        frontier (K : Set E)) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, div_inv_eq_mul, mul_comm _ P]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, hy⟩, fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩
  rw [glasauerSchneiderConst_def, glasauerSchneiderUniformConst_def, himg,
    Real.sSup_smul_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
  congr 2; ring

/-- For any `C²_+` convex body `K` in dimension `d ≥ 2`, evaluating `glasauerSchneiderConst` at the
constant uniform density recovers `glasauerSchneiderUniformConst`. -/
theorem IsC2Plus.glasauerSchneiderConst_const_eq_uniform {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    K.glasauerSchneiderConst (hK.isSmooth hdim)
        (fun _ : E ↦ ((μHE[Module.finrank ℝ E - 1] (frontier (K : Set E))).toReal)⁻¹) =
      K.glasauerSchneiderUniformConst (hK.isSmooth hdim) :=
  (hK.isSmooth hdim).glasauerSchneiderConst_const_eq_uniform

/-- Strict positivity of `glasauerSchneiderUniformConst` on any `C²_+` convex body in dimension
`d ≥ 2`. -/
theorem IsC2Plus.glasauerSchneiderUniformConst_pos {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) :
    0 < K.glasauerSchneiderUniformConst (hK.isSmooth hdim) := by
  obtain ⟨hpos, hfin⟩ := hK.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  rw [← hK.glasauerSchneiderConst_const_eq_uniform hdim]
  exact hK.glasauerSchneiderConst_pos hdim continuousOn_const
    fun _ _ ↦ inv_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin.ne)

/-! ### 3. Closed-Form Evaluation on Closed Balls and the Planar Unit Disk -/

private lemma toReal_frontier_closedBall (x₀ : E) {r : ℝ} (hr : 0 < r) :
    (μHE[Module.finrank ℝ E - 1] (frontier (ConvexBody.closedBall x₀ _ hr.le : Set E))).toReal =
      (Module.finrank ℝ E : ℝ) * r ^ (Module.finrank ℝ E - 1) *
        ConvexBody.unitBallVol (Module.finrank ℝ E) := by
  have hvol_eq : (volume : Measure E).real (Metric.ball (0 : E) 1) =
      ConvexBody.unitBallVol (Module.finrank ℝ E) := by
    rw [ConvexBody.unitBallVol_def, TauCeti.volume_real_unitBall, TauCeti.volume_real_unitBall,
      finrank_euclideanSpace_fin]
  rw [coe_closedBall, frontier_closedBall x₀ hr.ne', ← frontier_ball x₀ hr.ne',
    ← (convex_ball x₀ r).perimeter_eq_euclideanHausdorffMeasure_frontier_of_isOpen isOpen_ball,
    TauCeti.perimeter_ball hr, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← Measure.real_def, hvol_eq]

/-- Closed-form formula for `glasauerSchneiderUniformConst` on `ConvexBody.closedBall x₀ r`
(`r > 0`) in dimension `d = dim E ≥ 2`:
$c_{\overline{B}(x_0, r)} = \frac{1}{2}(d\kappa_d / \kappa_{d-1})^{2/(d-1)} r$. -/
theorem glasauerSchneiderUniformConst_closedBall (hdim : 2 ≤ Module.finrank ℝ E) (x₀ : E) {r : ℝ}
    (hr : 0 < r) (hSmooth : (ConvexBody.closedBall x₀ _ hr.le).IsSmooth) :
    (ConvexBody.closedBall x₀ _ hr.le).glasauerSchneiderUniformConst hSmooth =
      (1 / 2 : ℝ) * (((Module.finrank ℝ E : ℝ) * ConvexBody.unitBallVol (Module.finrank ℝ E)) /
        ConvexBody.unitBallVol (Module.finrank ℝ E - 1)) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * r := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).mp (by omega)
  set d := Module.finrank ℝ E
  have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hdim; linarith
  have hr_pow : r ^ (d - 1) * (r ^ (((d : ℝ) - 1) / 2))⁻¹ = r ^ (((d : ℝ) - 1) / 2) := by
    have hsq : r ^ (d - 1) = r ^ (((d : ℝ) - 1) / 2) * r ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
        ← Real.rpow_add hr, add_halves]
    rw [hsq, mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hr _).ne']
  have hbase_nonneg : 0 ≤ ((d : ℝ) * ConvexBody.unitBallVol d) / ConvexBody.unitBallVol (d - 1) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg d) (ConvexBody.unitBallVol_pos d).le)
      (ConvexBody.unitBallVol_pos (d - 1)).le
  rw [glasauerSchneiderUniformConst_def, sSup_sqrt_gaussKroneckerCurvature_closedBall x₀ hr hSmooth,
    toReal_frontier_closedBall x₀ hr,
    show ((d : ℝ) * r ^ (d - 1) * ConvexBody.unitBallVol d /
        ConvexBody.unitBallVol (d - 1)) * (r ^ (((d : ℝ) - 1) / 2))⁻¹ =
      (((d : ℝ) * ConvexBody.unitBallVol d) / ConvexBody.unitBallVol (d - 1)) *
        (r ^ (d - 1) * (r ^ (((d : ℝ) - 1) / 2))⁻¹) by ring,
    hr_pow, Real.mul_rpow hbase_nonneg (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
    show (((d : ℝ) - 1) / 2) * ((2 : ℝ) / ((d : ℝ) - 1)) = 1 by field_simp [hd_sub.ne'],
    Real.rpow_one, mul_assoc]

end GlasauerSchneiderConstAPI

/-- On the planar closed unit disk `closedUnitBall (EuclideanSpace ℝ (Fin 2))`, the uniform
Glasauer–Schneider constant equals $\pi^2 / 2$. -/
@[simp, grind =]
theorem glasauerSchneiderUniformConst_unitBall_two
    (hSmooth : (closedUnitBall (EuclideanSpace ℝ (Fin 2))).IsSmooth) :
    (closedUnitBall (EuclideanSpace ℝ (Fin 2))).glasauerSchneiderUniformConst hSmooth =
      Real.pi ^ 2 / 2 := by
  have hB : closedUnitBall (EuclideanSpace ℝ (Fin 2)) =
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :=
    SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm)
  have hSmooth' :
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsSmooth := by
    rwa [← hB]
  calc (closedUnitBall (EuclideanSpace ℝ (Fin 2))).glasauerSchneiderUniformConst hSmooth
      = (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2))
          1 zero_le_one).glasauerSchneiderUniformConst hSmooth' := by
        congr 1
    _ = Real.pi ^ 2 / 2 := by
        rw [glasauerSchneiderUniformConst_closedBall (by simp) 0 zero_lt_one hSmooth',
          finrank_euclideanSpace_fin, Nat.cast_ofNat, unitBallVol_two, show 2 - 1 = 1 from rfl,
          ConvexBody.unitBallVol_one, show (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
        ring

/-! ### 4. Proof Helpers for the Glasauer–Schneider Theorem -/

section GlasauerSchneiderProof

private lemma ae_range_subset_frontier_boundaryDensitySampleMeasure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) {h : E → ℝ} (hh_nonneg : ∀ x ∈ frontier (K : Set E), 0 ≤ h x)
    (hh_norm : ∫ x in frontier (K : Set E), h x ∂μHE[Module.finrank ℝ E - 1] = 1) (n : ℕ) :
    ∀ᵐ ω ∂K.boundaryDensitySampleMeasure h n, Set.range ω ⊆ frontier (K : Set E) := by
  have := K.isProbabilityMeasure_boundaryDensityMeasure hh_nonneg hh_norm
  have hmem : ∀ᵐ x ∂K.boundaryDensityMeasure h, x ∈ frontier (K : Set E) := by
    rw [ae_iff]; change K.boundaryDensityMeasure h (frontier (K : Set E))ᶜ = 0
    rw [boundaryDensityMeasure_apply K h isClosed_frontier.measurableSet.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  rw [boundaryDensitySampleMeasure_def]; simp_rw [Set.range_subset_iff]; rw [eventually_all]
  exact fun _ ↦ Measure.tendsto_eval_ae_ae.eventually hmem

private lemma exp_neg_sub_sq_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-p - p ^ 2) ≤ 1 - p := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hcont : ContinuousOn φ (Icc 0 (1 / 2)) := fun t ht ↦
    (((Real.continuousAt_log (by linarith [ht.2] : (1 - t) ≠ 0)).comp
      (continuousAt_const.sub continuousAt_id)).add continuousAt_id |>.add
      (continuousAt_id.pow 2)).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv φ t := fun t ht ↦ by
    rw [interior_Icc] at ht; have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd : HasDerivAt φ (-1 / (1 - t) + 1 + 2 * t) t := by
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_id' t).const_sub 1).log h1t.ne'
      exact (hlog.add (hasDerivAt_id' t)).add (by simpa using hasDerivAt_pow 2 t)
    rw [hd.deriv, show -1 / (1 - t) + 1 + 2 * t = (t * (1 - 2 * t)) / (1 - t) by
      field_simp [h1t.ne']; ring]
    exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) h1t.le
  have hmono : MonotoneOn φ (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact ((((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2])).add
        (hasDerivAt_id' t) |>.add (hasDerivAt_pow 2 t)).differentiableAt.differentiableWithinAt)
      hderiv
  have h0_le := hmono ⟨le_rfl, by norm_num⟩ ⟨hp0, hp1⟩ hp0
  have hlog_ge : -p - p ^ 2 ≤ Real.log (1 - p) := by
    have hφ0 : φ 0 = 0 := by simp [φ]
    dsimp [φ] at h0_le; linarith
  exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log (by linarith))

private lemma tendsto_log_div_id_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_radius_nhds_zero {d : ℕ} (hd : 2 ≤ d) (c' : ℝ) :
    Tendsto (fun n : ℕ ↦
      c' * (Real.log (n : ℝ) / (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))) atTop (𝓝 0) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp_pos : (0 : ℝ) < (2 : ℝ) / ((d : ℝ) - 1) := div_pos two_pos (by linarith)
  simpa [Real.zero_rpow hexp_pos.ne'] using
    (tendsto_log_div_id_nhds_zero.rpow_const (Or.inr hexp_pos.le)).const_mul c'

private lemma scale_mul_radius_eq {d n : ℕ} (hn : 2 ≤ n) (c' : ℝ) :
    let q_n := Real.log (n : ℝ) / (n : ℝ)
    ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
        (c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1))) = c' := by
  intro q_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hqn_pos : 0 < q_n := div_pos hlog_pos hn_pos
  rw [← mul_assoc, mul_comm (((n : ℝ) / Real.log (n : ℝ)) ^ _) c', mul_assoc,
    ← Real.mul_rpow (div_nonneg hn_pos.le hlog_pos.le) hqn_pos.le,
    show (n : ℝ) / Real.log (n : ℝ) * q_n = 1 by
      dsimp [q_n]; field_simp [hn_pos.ne', hlog_pos.ne'], Real.one_rpow, mul_one]

private lemma sqrt_radius_pow_eq {d : ℕ} (hd : 2 ≤ d) {c' q_n : ℝ}
    (hc' : 0 < c') (hqn : 0 < q_n) :
    let β : ℝ := ((d : ℝ) - 1) / 2
    (Real.sqrt (c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1)))) ^ (d - 1) = c' ^ β * q_n := by
  intro β
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub : (d : ℝ) - 1 ≠ 0 := by linarith
  have hrn_pos : 0 < c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1)) :=
    mul_pos hc' (Real.rpow_pos_of_pos hqn _)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul hrn_pos.le,
    show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
    show (1 / 2 : ℝ) * ((d : ℝ) - 1) = β by dsimp [β]; ring,
    Real.mul_rpow hc'.le (Real.rpow_nonneg hqn.le _), ← Real.rpow_mul hqn.le,
    show ((2 : ℝ) / ((d : ℝ) - 1)) * β = 1 by dsimp [β]; field_simp [hd_sub], Real.rpow_one]

private lemma two_cGS_mul_two_rn_pow {d : ℕ} (hd : 2 ≤ d) {c_GS c' q_n : ℝ}
    (hc_GS : 0 < c_GS) (hc' : 0 < c') (hqn : 0 < q_n) :
    let β : ℝ := ((d : ℝ) - 1) / 2
    (2 * c_GS) ^ (-β) * (2 * (c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1)))) ^ β =
      (c' / c_GS) ^ β * q_n := by
  intro β
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub : (d : ℝ) - 1 ≠ 0 := by linarith
  have hrn_eq : 2 * (c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1))) =
      (2 * c_GS) * ((c' / c_GS) * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1))) := by
    field_simp [hc_GS.ne']
  have h1 : (2 * (c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1)))) ^ β =
      (2 * c_GS) ^ β * ((c' / c_GS) ^ β * (q_n ^ ((2 : ℝ) / ((d : ℝ) - 1))) ^ β) := by
    rw [hrn_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hqn.le _)]
  rw [h1, ← mul_assoc, ← Real.rpow_add (by positivity : 0 < 2 * c_GS), neg_add_cancel,
    Real.rpow_zero, one_mul, ← Real.rpow_mul hqn.le,
    show ((2 : ℝ) / ((d : ℝ) - 1)) * β = 1 by dsimp [β]; field_simp [hd_sub], Real.rpow_one]

private lemma tendsto_prob_eq_zero_of_toReal {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (μ : ∀ n, Measure (α n)) (s : ∀ n, Set (α n)) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    {g : ℕ → ℝ} (hg0 : Tendsto g atTop (𝓝 0))
    (hle : ∀ᶠ n : ℕ in atTop, (μ n (s n)).toReal ≤ g n) :
    Tendsto (fun n : ℕ ↦ μ n (s n)) atTop (𝓝 0) := by
  have hreal0 : Tendsto (fun n : ℕ ↦ (μ n (s n)).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg0
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hle
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (μ n (s n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal0
  refine hlim.congr' ?_
  filter_upwards with n; have := hprob n
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)

private lemma upper_tail_cap_covering_inclusion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} (hK : K.IsC2Plus)
    {M L_grad : ℝ} (hM_pos : 0 < M) (hL0 : 0 ≤ L_grad)
    (houter : ∀ {u : E}, ‖u‖ = 1 →
      (K : Set E) ⊆ Metric.closedBall (gradient K.innerSupportFun u - M • u) M)
    (hlip : ∀ {u₁ u₂ : E}, ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ‖gradient K.innerSupportFun u₁ - gradient K.innerSupportFun u₂‖ ≤ L_grad * ‖u₁ - u₂‖)
    {n : ℕ} (hn : 1 ≤ n) {α_n r_n c' η η_net : ℝ} (hη0 : 0 ≤ η) (hrn_pos : 0 < r_n)
    (hαn_pos : 0 < α_n) (hαn_rn : α_n * r_n = c')
    (hquad : L_grad * η_net ^ 2 + Real.sqrt (2 * M) * η_net ≤ η)
    {Y : Finset E} (hY_sub : (Y : Set E) ⊆ Metric.sphere (0 : E) 1)
    (hY_cov : Metric.sphere (0 : E) 1 ⊆ ⋃ u ∈ Y, Metric.closedBall u (η_net * Real.sqrt r_n)) :
    {ω : Fin n → E | c' < α_n *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} ∩
      {ω : Fin n → E | Set.range ω ⊆ frontier (K : Set E)} ⊆
        ⋃ u_j ∈ Y, Set.univ.pi (fun _ : Fin n ↦ (K.boundaryCap u_j ((1 - η) * r_n))ᶜ) := by
  intro ω ⟨hgt, hωfr⟩; by_contra hnot
  let r'_n : ℝ := (1 - η) * r_n
  have hmeet : ∀ u_j ∈ Y, (K.boundaryCap u_j r'_n ∩ Set.range ω).Nonempty := fun u_j hu_j ↦ by
    by_contra hno; rw [Set.not_nonempty_iff_eq_empty] at hno
    refine hnot (Set.mem_iUnion₂.mpr ⟨u_j, hu_j, fun i _ hmem ↦ ?_⟩)
    have : ω i ∈ K.boundaryCap u_j r'_n ∩ Set.range ω := ⟨hmem, Set.mem_range_self i⟩
    rw [hno] at this; exact this
  have hcov_all : ∀ u : Metric.sphere (0 : E) 1,
      (K.boundaryCap (u : E) r_n ∩ Set.range ω).Nonempty := fun u_sph ↦ by
    obtain ⟨u_j, hu_j, hdist⟩ := Set.mem_iUnion₂.mp (hY_cov u_sph.property)
    obtain ⟨x, hx_cap, i, rfl⟩ := hmeet u_j hu_j
    refine ⟨ω i, mem_boundaryCap_iff.mpr ⟨(mem_boundaryCap_iff.mp hx_cap).1, ?_⟩,
      Set.mem_range_self i⟩
    have hu_norm : ‖(u_sph : E)‖ = 1 := norm_eq_of_mem_sphere u_sph
    have huj_norm : ‖u_j‖ = 1 := mem_sphere_zero_iff_norm.mp (hY_sub (Finset.mem_coe.mpr hu_j))
    have hu_dist : ‖(u_sph : E) - u_j‖ ≤ η_net * Real.sqrt r_n := by
      rwa [Metric.mem_closedBall, dist_eq_norm] at hdist
    let y := gradient K.innerSupportFun (u_sph : E)
    let y_j := gradient K.innerSupportFun u_j
    have hy_K : y ∈ (K : Set E) :=
      (frontier_subset_closure.trans_eq K.isClosed.closure_eq) (hK.mem_frontier_gradient hu_norm)
    have hyj_self : ⟪y_j, u_j⟫ = K.innerSupportFun u_j :=
      inner_gradient_self_eq (isC2Plus_iff.mp hK).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
        (fun h0 ↦ by rw [h0, norm_zero] at huj_norm; norm_num at huj_norm)
    have hy_self : ⟪y, (u_sph : E)⟫ = K.innerSupportFun (u_sph : E) :=
      inner_gradient_self_eq (isC2Plus_iff.mp hK).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
        (fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm)
    have h1 : K.innerSupportFun (u_sph : E) - ⟪y_j, (u_sph : E)⟫ ≤
        L_grad * ‖(u_sph : E) - u_j‖ ^ 2 := by
      have hy_uj : ⟪y, u_j⟫ ≤ ⟪y_j, u_j⟫ :=
        (K.inner_le_innerSupportFun u_j hy_K).trans_eq hyj_self.symm
      rw [show K.innerSupportFun (u_sph : E) - ⟪y_j, (u_sph : E)⟫ =
          ⟪y - y_j, u_j⟫ + ⟪y - y_j, (u_sph : E) - u_j⟫ by
        rw [← hy_self, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]; ring]
      calc ⟪y - y_j, u_j⟫ + ⟪y - y_j, (u_sph : E) - u_j⟫
          ≤ 0 + ‖y - y_j‖ * ‖(u_sph : E) - u_j‖ :=
            add_le_add (by rw [inner_sub_left]; linarith) (real_inner_le_norm _ _)
        _ ≤ (L_grad * ‖(u_sph : E) - u_j‖) * ‖(u_sph : E) - u_j‖ := by
            rw [zero_add]; exact mul_le_mul_of_nonneg_right (hlip hu_norm huj_norm) (norm_nonneg _)
        _ = L_grad * ‖(u_sph : E) - u_j‖ ^ 2 := by ring
    have h2 : ⟪y_j - ω i, (u_sph : E) - u_j⟫ ≤
        Real.sqrt (2 * M * r_n) * ‖(u_sph : E) - u_j‖ := by
      have hsq := hK.norm_sub_gradient_le_of_mem_boundaryCap houter huj_norm hx_cap
      have hr'n_le : r'_n ≤ r_n := mul_le_of_le_one_left hrn_pos.le (by linarith)
      have hlen : ‖y_j - ω i‖ ≤ Real.sqrt (2 * M * r_n) := by
        rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_left hr'n_le (by positivity)))
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlen (norm_nonneg _))
    have h3 : K.innerSupportFun u_j - ⟪ω i, u_j⟫ ≤ r'_n := (mem_boundaryCap_iff.mp hx_cap).2
    have hid : K.innerSupportFun (u_sph : E) - ⟪ω i, (u_sph : E)⟫ =
        (K.innerSupportFun (u_sph : E) - ⟪y_j, (u_sph : E)⟫) +
          ⟪y_j - ω i, (u_sph : E) - u_j⟫ + (K.innerSupportFun u_j - ⟪ω i, u_j⟫) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hyj_self]; ring
    have hquad_eq : L_grad * (η_net * Real.sqrt r_n) ^ 2 +
        Real.sqrt (2 * M * r_n) * (η_net * Real.sqrt r_n) =
        (L_grad * η_net ^ 2 + Real.sqrt (2 * M) * η_net) * r_n := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * M), mul_pow, Real.sq_sqrt hrn_pos.le]
      calc L_grad * (η_net ^ 2 * r_n) + Real.sqrt (2 * M) * Real.sqrt r_n * (η_net * Real.sqrt r_n)
          = L_grad * (η_net ^ 2 * r_n) +
              Real.sqrt (2 * M) * η_net * (Real.sqrt r_n * Real.sqrt r_n) := by ring
        _ = L_grad * (η_net ^ 2 * r_n) + Real.sqrt (2 * M) * η_net * r_n := by
            rw [Real.mul_self_sqrt hrn_pos.le]
        _ = (L_grad * η_net ^ 2 + Real.sqrt (2 * M) * η_net) * r_n := by ring
    calc K.innerSupportFun (u_sph : E) - ⟪ω i, (u_sph : E)⟫
        ≤ L_grad * ‖(u_sph : E) - u_j‖ ^ 2 +
            Real.sqrt (2 * M * r_n) * ‖(u_sph : E) - u_j‖ + r'_n := by rw [hid]; gcongr
      _ ≤ L_grad * (η_net * Real.sqrt r_n) ^ 2 +
            Real.sqrt (2 * M * r_n) * (η_net * Real.sqrt r_n) + r'_n := by gcongr
      _ = (L_grad * η_net ^ 2 + Real.sqrt (2 * M) * η_net) * r_n + (1 - η) * r_n := by
          rw [hquad_eq]
      _ ≤ η * r_n + (1 - η) * r_n := by gcongr
      _ = r_n := by ring
  have hdist_le := ConvexBody.hausdorffDist_le_of_forall_boundaryCap_nonempty hn hωfr hrn_pos.le
    hcov_all
  have hmul_le : α_n * Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) ≤ c' :=
    (mul_le_mul_of_nonneg_left hdist_le hαn_pos.le).trans_eq hαn_rn
  exact (Set.mem_ofPred_eq.mp hgt).not_ge hmul_le

private lemma tendsto_upper_tail_glasauer_schneider {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E) (hK : K.IsC2Plus)
    {h : E → ℝ} (hh_cont : ContinuousOn h (frontier (K : Set E)))
    (hh_pos : ∀ x ∈ frontier (K : Set E), 0 < h x)
    (hh_norm : ∫ x in frontier (K : Set E), h x ∂μHE[Module.finrank ℝ E - 1] = 1)
    {c' : ℝ} (hc' : K.glasauerSchneiderConst (hK.isSmooth hdim) h < c') :
    Tendsto (fun n : ℕ ↦ K.boundaryDensitySampleMeasure h n
      {ω : Fin n → E | c' < ((n : ℝ) / Real.log (n : ℝ)) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}) atTop (𝓝 0) := by
  have hSmooth := hK.isSmooth hdim
  have := K.isProbabilityMeasure_boundaryDensityMeasure (fun x hx ↦ (hh_pos x hx).le) hh_norm
  set d := Module.finrank ℝ E
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  set β : ℝ := ((d : ℝ) - 1) / 2
  have hβ_pos : 0 < β := div_pos (by linarith) two_pos
  set c_GS : ℝ := K.glasauerSchneiderConst hSmooth h
  have hc_GS_pos : 0 < c_GS := hK.glasauerSchneiderConst_pos hdim hh_cont hh_pos
  have hc'_pos : 0 < c' := hc_GS_pos.trans hc'
  set α : ℝ := (c' / c_GS) ^ β
  have hα_gt1 : 1 < α := Real.one_lt_rpow ((one_lt_div hc_GS_pos).mpr hc') hβ_pos
  have hcont_t : ContinuousAt (fun t : ℝ ↦ (1 - t) * (1 - t) ^ β * α) 0 :=
    ((continuousAt_const.sub continuousAt_id).mul
      ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
        (Or.inl (by norm_num)))).mul continuousAt_const
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.tendsto_nhds_nhds.mp hcont_t ((α - 1) / 2) (by linarith)
  let η : ℝ := min (η₀ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_gap : 1 < (1 - η) * (1 - η) ^ β * α := by
    have hη_lt : η < η₀ := (min_le_left (η₀ / 2) (1 / 2)).trans_lt (half_lt_self hη₀_pos)
    have h1 := hη₀ (x := η) (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt)
    simp only [Real.dist_eq, sub_zero, Real.one_rpow, mul_one, one_mul] at h1
    rw [abs_lt] at h1; linarith
  set q_pos : ℝ := (1 - η) * (1 - η) ^ β * α - 1
  have hq_pos : 0 < q_pos := sub_pos.mpr hη_gap
  obtain ⟨r₀_cap, hr₀_cap, hcap_meas⟩ :=
    hK.exists_boundaryCap_withDensity_bounds hdim hh_cont hh_pos hη_pos hη_lt1
  obtain ⟨M, hM_pos, houter⟩ := hK.exists_subset_closedBall_outer hdim
  obtain ⟨L_grad, ℓ_inv, hL_grad, hℓ_inv, hlip_grad⟩ := hK.exists_lipschitz_gradient_sphere hdim
  obtain ⟨C_net, ρ_max, hC_net, hρ_max, hnet⟩ := Metric.exists_sphere_covering_net (E := E) hdim
  let η_net : ℝ := min 1 (η / (L_grad + Real.sqrt (2 * M) + 1))
  have hη_net_pos : 0 < η_net := lt_min one_pos (by positivity)
  have hη_net_le1 : η_net ≤ 1 := min_le_left _ _
  have hη_net_quad : L_grad * η_net ^ 2 + Real.sqrt (2 * M) * η_net ≤ η := by
    have h1 : η_net ^ 2 ≤ η_net := by nlinarith [sq_nonneg η_net]
    have h2 : η_net ≤ η / (L_grad + Real.sqrt (2 * M) + 1) := min_le_right _ _
    have hden : 0 < L_grad + Real.sqrt (2 * M) + 1 := by positivity
    rw [le_div_iff₀ hden] at h2
    calc L_grad * η_net ^ 2 + Real.sqrt (2 * M) * η_net
        ≤ L_grad * η_net + Real.sqrt (2 * M) * η_net := by gcongr
      _ ≤ (L_grad + Real.sqrt (2 * M) + 1) * η_net := by nlinarith [hη_net_pos]
      _ = η_net * (L_grad + Real.sqrt (2 * M) + 1) := mul_comm _ _
      _ ≤ η := h2
  have hfr_cpt : IsCompact (frontier (K : Set E)) := K.isCompact.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans_eq K.isClosed.closure_eq)
  let f_GS : E → ℝ := fun x ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x) / h x
  have hf_GS_cont : ContinuousOn f_GS (frontier (K : Set E)) :=
    (hK.continuousOn_gaussKroneckerCurvature hdim).sqrt.div hh_cont fun x hx ↦ (hh_pos x hx).ne'
  have hf_GS_bdd : BddAbove (f_GS '' frontier (K : Set E)) :=
    (hfr_cpt.image_of_continuousOn hf_GS_cont).bddAbove
  have hS_pos : 0 < sSup (f_GS '' frontier (K : Set E)) := by
    let b := stdOrthonormalBasis ℝ E
    let x₁ := gradient K.innerSupportFun (b ⟨0, by omega⟩)
    have hx₁ : x₁ ∈ frontier (K : Set E) := hK.mem_frontier_gradient (b.orthonormal.1 _)
    exact (div_pos (Real.sqrt_pos.mpr (hK.gaussKroneckerCurvature_pos hdim hx₁))
      (hh_pos x₁ hx₁)).trans_le (le_csSup hf_GS_bdd ⟨x₁, hx₁, rfl⟩)
  have hS_rel : ConvexBody.unitBallVol (d - 1) / sSup (f_GS '' frontier (K : Set E)) =
      (2 * c_GS) ^ (-β) := by
    have hc_eq : 2 * c_GS = ((1 / ConvexBody.unitBallVol (d - 1)) *
        sSup (f_GS '' frontier (K : Set E))) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
      dsimp [c_GS]; rw [glasauerSchneiderConst_def]; ring
    have hbase_nn :
        0 ≤ (1 / ConvexBody.unitBallVol (d - 1)) * sSup (f_GS '' frontier (K : Set E)) :=
      mul_nonneg (div_nonneg zero_le_one (ConvexBody.unitBallVol_pos _).le) hS_pos.le
    rw [hc_eq, ← Real.rpow_mul hbase_nn,
      show ((2 : ℝ) / ((d : ℝ) - 1)) * (-β) = -1 by
        dsimp [β]; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith],
      Real.rpow_neg_one, one_div_mul_eq_div, inv_div]
  let C_net' : ℝ := C_net / (η_net ^ (d - 1) * c' ^ β)
  have hC_net' : 0 < C_net' := div_pos hC_net
    (mul_pos (pow_pos hη_net_pos _) (Real.rpow_pos_of_pos hc'_pos β))
  have hr_tendsto := tendsto_radius_nhds_zero hdim c'
  have hnet_rad_tendsto : Tendsto (fun n : ℕ ↦
      η_net * Real.sqrt (c' * (Real.log (n : ℝ) / (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))))
      atTop (𝓝 0) := by
    simpa using (hr_tendsto.sqrt.const_mul η_net)
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      (K.boundaryDensitySampleMeasure h n
        {ω : Fin n → E | c' < ((n : ℝ) / Real.log (n : ℝ)) ^
            ((2 : ℝ) / ((d : ℝ) - 1)) *
          Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}).toReal ≤
        C_net' * ((n : ℝ) ^ (-q_pos) / Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hr_tendsto.eventually_le_const hr₀_cap,
      hnet_rad_tendsto.eventually_le_const hρ_max] with n hn hr_le hρ_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set q_n : ℝ := Real.log (n : ℝ) / (n : ℝ)
    have hqn_pos : 0 < q_n := div_pos hlog_pos hn_pos
    set α_n : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))
    have hαn_pos : 0 < α_n := Real.rpow_pos_of_pos (div_pos hn_pos hlog_pos) _
    set r_n : ℝ := c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1))
    have hrn_pos : 0 < r_n := mul_pos hc'_pos (Real.rpow_pos_of_pos hqn_pos _)
    have hαn_rn : α_n * r_n = c' := scale_mul_radius_eq hn c'
    let ρ : ℝ := η_net * Real.sqrt r_n
    have hρ_pos : 0 < ρ := mul_pos hη_net_pos (Real.sqrt_pos.mpr hrn_pos)
    obtain ⟨Y, hY_sub, hY_cov, hY_card⟩ := hnet hρ_pos hρ_le
    have hρ_pow : ρ ^ (d - 1) = η_net ^ (d - 1) * c' ^ β * q_n := by
      dsimp [ρ]; rw [mul_pow, sqrt_radius_pow_eq hdim hc'_pos hqn_pos]; ring
    have hY_card_le : (Y.card : ℝ) ≤ C_net' * ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [hρ_pow] at hY_card
      have hden_pos : 0 < η_net ^ (d - 1) * c' ^ β * q_n :=
        mul_pos (mul_pos (pow_pos hη_net_pos _) (Real.rpow_pos_of_pos hc'_pos β)) hqn_pos
      refine ((le_div_iff₀ hden_pos).mpr hY_card).trans_eq ?_
      dsimp [C_net', q_n]
      field_simp [hlog_pos.ne', hn_pos.ne', (pow_pos hη_net_pos (d - 1)).ne',
        (Real.rpow_pos_of_pos hc'_pos β).ne']
    let r'_n : ℝ := (1 - η) * r_n
    have hr'n_pos : 0 < r'_n := mul_pos (by linarith) hrn_pos
    have hr'n_le : r'_n ≤ r₀_cap := (mul_le_of_le_one_left hrn_pos.le (by linarith)).trans hr_le
    have hp_j_ge : ∀ u_j ∈ Y,
        ENNReal.ofReal ((1 + q_pos) * q_n) ≤ K.boundaryDensityMeasure h (K.boundaryCap u_j r'_n) :=
      fun u_j hu_j ↦ by
        let u_sph : Metric.sphere (0 : E) 1 := ⟨u_j, hY_sub (Finset.mem_coe.mpr hu_j)⟩
        obtain ⟨hlo, -⟩ := hcap_meas u_sph hr'n_pos hr'n_le
        rw [← boundaryDensityMeasure_def] at hlo
        let x_u : E := gradient K.innerSupportFun u_j
        have hx_u_fr : x_u ∈ frontier (K : Set E) :=
          hK.mem_frontier_gradient (norm_eq_of_mem_sphere u_sph)
        have hf_le : f_GS x_u ≤ sSup (f_GS '' frontier (K : Set E)) :=
          le_csSup hf_GS_bdd ⟨x_u, hx_u_fr, rfl⟩
        have hcurv_pos : 0 < Real.sqrt (K.gaussKroneckerCurvature hSmooth x_u) :=
          Real.sqrt_pos.mpr (hK.gaussKroneckerCurvature_pos hdim hx_u_fr)
        have hratio_ge : (sSup (f_GS '' frontier (K : Set E)))⁻¹ ≤
            h x_u / Real.sqrt (K.gaussKroneckerCurvature hSmooth x_u) := by
          rw [← one_div, div_le_div_iff₀ hS_pos hcurv_pos]
          have := mul_le_mul_of_nonneg_left hf_le (hh_pos x_u hx_u_fr).le
          dsimp [f_GS] at this; rw [mul_div_cancel₀ _ (hh_pos x_u hx_u_fr).ne'] at this; linarith
        have hr_rn : (2 * r'_n) ^ β = (1 - η) ^ β * (2 * r_n) ^ β := by
          dsimp [r'_n]; rw [show 2 * ((1 - η) * r_n) = (1 - η) * (2 * r_n) by ring,
            Real.mul_rpow (by linarith) (by positivity)]
        have h2rn := two_cGS_mul_two_rn_pow hdim hc_GS_pos hc'_pos hqn_pos
        have h_est : (1 + q_pos) * q_n ≤
            (1 - η) * (ConvexBody.unitBallVol (d - 1) *
              (h x_u / Real.sqrt (K.gaussKroneckerCurvature hSmooth x_u)) *
              (2 * r'_n) ^ β) := by
          calc (1 + q_pos) * q_n
              = (1 - η) * (1 - η) ^ β * (α * q_n) := by dsimp [q_pos]; ring
            _ = (1 - η) * ((1 - η) ^ β * ((2 * c_GS) ^ (-β) * (2 * r_n) ^ β)) := by
                dsimp [α]; rw [h2rn]; ring
            _ = (1 - η) * (ConvexBody.unitBallVol (d - 1) / sSup (f_GS '' frontier (K : Set E)) *
                  ((1 - η) ^ β * (2 * r_n) ^ β)) := by rw [hS_rel]; ring
            _ = (1 - η) * (ConvexBody.unitBallVol (d - 1) *
                  (sSup (f_GS '' frontier (K : Set E)))⁻¹ * (2 * r'_n) ^ β) := by
                rw [← hr_rn]; ring
            _ ≤ (1 - η) * (ConvexBody.unitBallVol (d - 1) *
                  (h x_u / Real.sqrt (K.gaussKroneckerCurvature hSmooth x_u)) *
                  (2 * r'_n) ^ β) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hratio_ge (ConvexBody.unitBallVol_pos _).le)
                  (Real.rpow_nonneg (by positivity) _)) (by linarith)
        exact (ENNReal.ofReal_le_ofReal h_est).trans hlo
    have hp_qn_le1 : (1 + q_pos) * q_n ≤ 1 := by
      have hy := hY_cov (by
        let b := stdOrthonormalBasis ℝ E
        exact mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 ⟨0, by omega⟩))
      obtain ⟨u_j, hu_j, -⟩ := Set.mem_iUnion₂.mp hy
      exact ENNReal.ofReal_le_one.mp ((hp_j_ge u_j hu_j).trans prob_le_one)
    let μ_n := K.boundaryDensitySampleMeasure h n
    have : IsProbabilityMeasure μ_n :=
      K.isProbabilityMeasure_boundaryDensitySampleMeasure (fun x hx ↦ (hh_pos x hx).le) hh_norm n
    let Ω₀ : Set (Fin n → E) := {ω | Set.range ω ⊆ frontier (K : Set E)}
    have hΩ₀_compl : μ_n Ω₀ᶜ = 0 :=
      ae_iff.mp (ae_range_subset_frontier_boundaryDensitySampleMeasure K
        (fun x hx ↦ (hh_pos x hx).le) hh_norm n)
    have hcov_ev := upper_tail_cap_covering_inclusion hK hM_pos hL_grad.le houter
      (fun hu₁ hu₂ ↦ (hlip_grad hu₁ hu₂).1) (by omega : 1 ≤ n) hη_pos.le hrn_pos hαn_pos
      hαn_rn hη_net_quad hY_sub hY_cov
    have hy_cyl : ∀ u_j ∈ Y,
        μ_n (Set.univ.pi fun _ : Fin n ↦ (K.boundaryCap u_j r'_n)ᶜ) ≤
          ENNReal.ofReal ((1 - (1 + q_pos) * q_n) ^ n) := fun u_j hu_j ↦ by
      have hcompl : K.boundaryDensityMeasure h (K.boundaryCap u_j r'_n)ᶜ ≤
          ENNReal.ofReal (1 - (1 + q_pos) * q_n) := by
        rw [prob_compl_eq_one_sub (K.measurableSet_boundaryCap u_j r'_n)]
        exact tsub_le_tsub_left (hp_j_ge u_j hu_j) 1 |>.trans_eq
          (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)])
      rw [show μ_n = K.boundaryDensitySampleMeasure h n from rfl, boundaryDensitySampleMeasure_def,
        Measure.pi_pi, Finset.prod_const, Finset.card_fin,
        ENNReal.ofReal_pow (sub_nonneg.mpr hp_qn_le1) n]
      exact pow_le_pow_left hcompl n
    have hmeas_le : μ_n {ω : Fin n → E | c' < α_n *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} ≤
          ENNReal.ofReal ((Y.card : ℝ) * (1 - (1 + q_pos) * q_n) ^ n) := by
      calc μ_n {ω | c' < α_n * Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}
          ≤ μ_n ({ω | c' < α_n *
              Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} ∩ Ω₀) + μ_n Ω₀ᶜ :=
            (measure_mono fun ω hω ↦ (Classical.em (ω ∈ Ω₀)).elim
              (fun h ↦ Or.inl ⟨hω, h⟩) Or.inr).trans (measure_union_le _ _)
        _ ≤ ∑ u_j ∈ Y, μ_n (Set.univ.pi fun _ : Fin n ↦ (K.boundaryCap u_j r'_n)ᶜ) := by
            rw [hΩ₀_compl, add_zero]
            exact (measure_mono hcov_ev).trans (measure_biUnion_finset_le Y _)
        _ ≤ ENNReal.ofReal ((Y.card : ℝ) * (1 - (1 + q_pos) * q_n) ^ n) := by
            refine (Finset.sum_le_sum hy_cyl).trans_eq ?_
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
    have hexp : (1 - (1 + q_pos) * q_n) ^ n ≤ (n : ℝ) ^ (-(1 + q_pos)) := by
      have hlin : 1 - (1 + q_pos) * q_n ≤ Real.exp (-((1 + q_pos) * q_n)) := by
        linarith [Real.add_one_le_exp (-((1 + q_pos) * q_n))]
      calc (1 - (1 + q_pos) * q_n) ^ n
          ≤ (Real.exp (-((1 + q_pos) * q_n))) ^ n :=
            pow_le_pow_left₀ (sub_nonneg.mpr hp_qn_le1) hlin n
        _ = Real.exp (-((n : ℝ) * ((1 + q_pos) * q_n))) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
        _ = (n : ℝ) ^ (-(1 + q_pos)) := by
            rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp [q_n]; field_simp [hn_pos.ne']
    have hpow_eq : ((n : ℝ) / Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 + q_pos)) =
        (n : ℝ) ^ (-q_pos) / Real.log (n : ℝ) := by
      have h1 : (n : ℝ) * (n : ℝ) ^ (-(1 + q_pos)) = (n : ℝ) ^ (-q_pos) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [div_mul_eq_mul_div, h1]
    exact (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp_qn_le1) n)) hmeas_le).trans
      ((mul_le_mul hY_card_le hexp (pow_nonneg (sub_nonneg.mpr hp_qn_le1) n)
        (mul_nonneg hC_net'.le (div_nonneg hn_pos.le hlog_pos.le))).trans_eq
        (by rw [mul_assoc, hpow_eq]))
  have hlim_zero : Tendsto (fun n : ℕ ↦ C_net' * ((n : ℝ) ^ (-q_pos) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-q_pos) / Real.log 2) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hq_pos).comp tendsto_natCast_atTop_atTop).div_const
        (Real.log 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiv0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-q_pos) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log two_pos (by exact_mod_cast hn)
        exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hlog2_pos.le.trans hlog_ge)
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log two_pos (by exact_mod_cast hn)
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog2_pos hlog_ge
    simpa only [mul_zero] using hdiv0.const_mul C_net'
  exact tendsto_prob_eq_zero_of_toReal (K.boundaryDensitySampleMeasure h) _
    (fun n ↦ K.isProbabilityMeasure_boundaryDensitySampleMeasure (fun x hx ↦ (hh_pos x hx).le)
      hh_norm n)
    hlim_zero hbound_ev

private lemma lower_tail_disjoint_caps {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} (hK : K.IsC2Plus)
    {M ℓ_inv r_n : ℝ} (hM_pos : 0 < M) (hℓ_inv : 0 < ℓ_inv) (hrn_pos : 0 < r_n)
    (houter : ∀ {u : E}, ‖u‖ = 1 →
      (K : Set E) ⊆ Metric.closedBall (gradient K.innerSupportFun u - M • u) M)
    (hlip : ∀ {u₁ u₂ : E}, ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      ‖u₁ - u₂‖ ≤ ℓ_inv * ‖gradient K.innerSupportFun u₁ - gradient K.innerSupportFun u₂‖)
    {S : Finset E} (hS_sub : (S : Set E) ⊆ Metric.sphere (0 : E) 1)
    (hS_sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 3 * ℓ_inv * Real.sqrt (2 * M * r_n) < dist u v) :
    (S : Set E).PairwiseDisjoint (fun u ↦ K.boundaryCap u r_n) := by
  intro u hu v hv huv
  dsimp only [Function.onFun]
  rw [Set.disjoint_iff]
  intro x ⟨hxu, hxv⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hS_sub hu)
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hS_sub hv)
  have hx_u := hK.norm_sub_gradient_le_of_mem_boundaryCap houter hu_norm hxu
  have hx_v := hK.norm_sub_gradient_le_of_mem_boundaryCap houter hv_norm hxv
  have hlen_u : ‖x - gradient K.innerSupportFun u‖ ≤ Real.sqrt (2 * M * r_n) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hx_u
  have hlen_v : ‖x - gradient K.innerSupportFun v‖ ≤ Real.sqrt (2 * M * r_n) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hx_v
  have htri : ‖gradient K.innerSupportFun u - gradient K.innerSupportFun v‖ ≤
      2 * Real.sqrt (2 * M * r_n) := by
    calc ‖gradient K.innerSupportFun u - gradient K.innerSupportFun v‖
        = ‖(x - gradient K.innerSupportFun v) - (x - gradient K.innerSupportFun u)‖ := by
            congr 1; abel
      _ ≤ ‖x - gradient K.innerSupportFun v‖ + ‖x - gradient K.innerSupportFun u‖ :=
          norm_sub_le _ _
      _ ≤ 2 * Real.sqrt (2 * M * r_n) := by linarith
  have huv_dist : dist u v ≤ 2 * ℓ_inv * Real.sqrt (2 * M * r_n) := by
    rw [dist_eq_norm]
    exact (hlip hu_norm hv_norm).trans
      ((mul_le_mul_of_nonneg_left htri hℓ_inv.le).trans_eq (by ring))
  have hlt := hS_sep u hu v hv huv
  have hsqrt_pos : 0 < Real.sqrt (2 * M * r_n) := Real.sqrt_pos.mpr (by positivity)
  nlinarith [hℓ_inv, hsqrt_pos]

private lemma lower_tail_exp_term_lb {n : ℕ} (hn : 3 ≤ n) {q_neg p_u : ℝ}
    (hq_neg_pos : 0 < q_neg) (hpu0 : 0 ≤ p_u) (hpu_ub : p_u ≤ (1 - q_neg) * (Real.log (n : ℝ) / n))
    (hqn_half : (1 - q_neg) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2)
    (hlog_sq1 : Real.log (n : ℝ) ^ 2 / (n : ℝ) ≤ 1) :
    Real.exp (-1) * (n : ℝ) ^ (-(1 - q_neg)) ≤ (1 - p_u) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set q_n : ℝ := Real.log (n : ℝ) / (n : ℝ)
  have hqn_pos : 0 < q_n := div_pos hlog_pos hn_pos
  have h1 : Real.exp (-p_u - p_u ^ 2) ≤ 1 - p_u :=
    exp_neg_sub_sq_le_one_sub hpu0 (hpu_ub.trans hqn_half)
  have h2 : Real.exp (-((n : ℝ) * p_u) - (n : ℝ) * p_u ^ 2) ≤ (1 - p_u) ^ n := by
    have := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    rwa [← Real.exp_natCast_mul, show (n : ℝ) * (-p_u - p_u ^ 2) =
      -((n : ℝ) * p_u) - (n : ℝ) * p_u ^ 2 by ring] at this
  have hnpu : (n : ℝ) * p_u ≤ (1 - q_neg) * Real.log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hpu_ub hn_pos.le).trans_eq (by
      dsimp [q_n]; field_simp [hn_pos.ne'])
  have hnpu_sq : (n : ℝ) * p_u ^ 2 ≤ 1 := by
    have hsq : p_u ^ 2 ≤ q_n ^ 2 := by
      have hqn_le : (1 - q_neg) * q_n ≤ q_n :=
        mul_le_of_le_one_left hqn_pos.le (by linarith)
      exact pow_le_pow_left₀ hpu0 (hpu_ub.trans hqn_le) 2
    calc (n : ℝ) * p_u ^ 2 ≤ (n : ℝ) * q_n ^ 2 := mul_le_mul_of_nonneg_left hsq hn_pos.le
      _ = Real.log (n : ℝ) ^ 2 / (n : ℝ) := by dsimp [q_n]; field_simp [hn_pos.ne']
      _ ≤ 1 := hlog_sq1
  have hexp_ge : -1 - (1 - q_neg) * Real.log (n : ℝ) ≤ -((n : ℝ) * p_u) - (n : ℝ) * p_u ^ 2 := by
    linarith
  calc Real.exp (-1) * (n : ℝ) ^ (-(1 - q_neg))
      = Real.exp (-1) * Real.exp (-(1 - q_neg) * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    _ = Real.exp (-1 - (1 - q_neg) * Real.log (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-((n : ℝ) * p_u) - (n : ℝ) * p_u ^ 2) := Real.exp_le_exp.mpr hexp_ge
    _ ≤ (1 - p_u) ^ n := h2

private lemma tendsto_lower_tail_glasauer_schneider {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) (K : ConvexBody E) (hK : K.IsC2Plus)
    {h : E → ℝ} (hh_cont : ContinuousOn h (frontier (K : Set E)))
    (hh_pos : ∀ x ∈ frontier (K : Set E), 0 < h x)
    (hh_norm : ∫ x in frontier (K : Set E), h x ∂μHE[Module.finrank ℝ E - 1] = 1)
    {c' : ℝ} (hc'_pos : 0 < c')
    (hc'_lt : c' < K.glasauerSchneiderConst (hK.isSmooth hdim) h) :
    Tendsto (fun n : ℕ ↦ K.boundaryDensitySampleMeasure h n
      {ω : Fin n → E | ((n : ℝ) / Real.log (n : ℝ)) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) < c'}) atTop (𝓝 0) := by
  have hSmooth := hK.isSmooth hdim
  have := K.isProbabilityMeasure_boundaryDensityMeasure (fun x hx ↦ (hh_pos x hx).le) hh_norm
  set d := Module.finrank ℝ E
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  set β : ℝ := ((d : ℝ) - 1) / 2
  have hβ_pos : 0 < β := div_pos (by linarith) two_pos
  set c_GS : ℝ := K.glasauerSchneiderConst hSmooth h
  have hc_GS_pos : 0 < c_GS := hK.glasauerSchneiderConst_pos hdim hh_cont hh_pos
  set α : ℝ := (c' / c_GS) ^ β
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hc'_pos hc_GS_pos) β
  have hα_lt1 : α < 1 := Real.rpow_lt_one (div_pos hc'_pos hc_GS_pos).le
    ((div_lt_one hc_GS_pos).mpr hc'_lt) hβ_pos
  have hcont_t : ContinuousAt (fun t : ℝ ↦ (1 + t) * (1 + t) * α) 0 :=
    ((continuousAt_const.add continuousAt_id).mul
      (continuousAt_const.add continuousAt_id)).mul continuousAt_const
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.tendsto_nhds_nhds.mp hcont_t ((1 - α) / 2) (by linarith)
  let η : ℝ := min (η₀ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_gap : (1 + η) * (1 + η) * α < 1 := by
    have hη_lt : η < η₀ := (min_le_left (η₀ / 2) (1 / 2)).trans_lt (half_lt_self hη₀_pos)
    have h1 := hη₀ (x := η) (by simpa [Real.dist_eq, abs_of_pos hη_pos] using hη_lt)
    simp only [Real.dist_eq, add_zero, one_mul] at h1
    rw [abs_lt] at h1; linarith
  set q_neg : ℝ := 1 - (1 + η) * (1 + η) * α
  have hq_neg_pos : 0 < q_neg := sub_pos.mpr hη_gap
  have h1mq_pos : 0 < 1 - q_neg := by
    have h1 : 1 - q_neg = (1 + η) * (1 + η) * α := by dsimp [q_neg]; ring
    rw [h1]; positivity
  have hfr_cpt : IsCompact (frontier (K : Set E)) := K.isCompact.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans_eq K.isClosed.closure_eq)
  have hfr_ne : (frontier (K : Set E)).Nonempty := by
    let b := stdOrthonormalBasis ℝ E
    exact ⟨gradient K.innerSupportFun (b ⟨0, by omega⟩),
      hK.mem_frontier_gradient (b.orthonormal.1 _)⟩
  let f_GS : E → ℝ := fun x ↦ Real.sqrt (K.gaussKroneckerCurvature hSmooth x) / h x
  have hf_GS_cont : ContinuousOn f_GS (frontier (K : Set E)) :=
    (hK.continuousOn_gaussKroneckerCurvature hdim).sqrt.div hh_cont fun x hx ↦ (hh_pos x hx).ne'
  obtain ⟨x₀, hx₀_fr, hx₀_max⟩ := hfr_cpt.exists_isMaxOn hfr_ne hf_GS_cont
  have hf_GS_sup : sSup (f_GS '' frontier (K : Set E)) = f_GS x₀ :=
    le_antisymm (csSup_le (hfr_ne.image f_GS) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hx₀_max hx)
      (le_csSup (hfr_cpt.image_of_continuousOn hf_GS_cont).bddAbove ⟨x₀, hx₀_fr, rfl⟩)
  let u₀ : E := K.outerNormal hSmooth x₀
  have hu₀_sph : u₀ ∈ Metric.sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (K.norm_outerNormal hSmooth hx₀_fr)
  have hgu₀ : gradient K.innerSupportFun u₀ = x₀ := hK.gradient_outerNormal hdim hx₀_fr
  let g_ratio : E → ℝ := fun u ↦ h (gradient K.innerSupportFun u) /
    Real.sqrt (K.gaussKroneckerCurvature hSmooth (gradient K.innerSupportFun u))
  have hg_cont : ContinuousOn g_ratio (Metric.sphere (0 : E) 1) := by
    have hgrad_cont : ContinuousOn (gradient K.innerSupportFun) (Metric.sphere (0 : E) 1) := by
      have hc : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
          gradient K.innerSupportFun (u : E)) := by
        simpa only [Function.comp_def, IsC2Plus.coe_homeomorphSphereFrontier_apply] using
          continuous_subtypeVal.comp (hK.homeomorphSphereFrontier hdim).continuous
      exact continuousOn_iff_continuous_domRestrict.mpr hc
    have hmaps : Set.MapsTo (gradient K.innerSupportFun) (Metric.sphere (0 : E) 1)
        (frontier (K : Set E)) :=
      fun u hu ↦ hK.mem_frontier_gradient (mem_sphere_zero_iff_norm.mp hu)
    refine (hh_cont.comp hgrad_cont hmaps).div
      ((hK.continuousOn_gaussKroneckerCurvature hdim).comp hgrad_cont hmaps).sqrt fun u hu ↦ ?_
    exact (Real.sqrt_pos.mpr (hK.gaussKroneckerCurvature_pos hdim (hmaps hu))).ne'
  have hgu₀_pos : 0 < g_ratio u₀ := by
    dsimp [g_ratio]; rw [hgu₀]
    exact div_pos (hh_pos x₀ hx₀_fr)
      (Real.sqrt_pos.mpr (hK.gaussKroneckerCurvature_pos hdim hx₀_fr))
  obtain ⟨ρ₀_raw, hρ₀_raw, hρ₀⟩ := Metric.continuousWithinAt_iff.mp
    (hg_cont u₀ hu₀_sph) (η * g_ratio u₀) (mul_pos hη_pos hgu₀_pos)
  let ρ₀ : ℝ := ρ₀_raw / 2
  have hρ₀_pos : 0 < ρ₀ := half_pos hρ₀_raw
  have hu_ratio_le : ∀ u ∈ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u₀ ρ₀,
      g_ratio u ≤ (1 + η) * g_ratio u₀ := fun u ⟨hu_sph, hu_ball⟩ ↦ by
    have hd : dist (g_ratio u) (g_ratio u₀) < η * g_ratio u₀ :=
      hρ₀ hu_sph ((Metric.mem_closedBall.mp hu_ball).trans_lt (half_lt_self hρ₀_raw))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hc_GS_rel : ConvexBody.unitBallVol (d - 1) * g_ratio u₀ = (2 * c_GS) ^ (-β) := by
    have hgu₀_eq : g_ratio u₀ = (f_GS x₀)⁻¹ := by dsimp [g_ratio, f_GS]; rw [hgu₀, inv_div]
    have hf_pos : 0 < f_GS x₀ :=
      div_pos (Real.sqrt_pos.mpr (hK.gaussKroneckerCurvature_pos hdim hx₀_fr)) (hh_pos x₀ hx₀_fr)
    have hbase_nn : 0 ≤ (1 / ConvexBody.unitBallVol (d - 1)) * f_GS x₀ :=
      mul_nonneg (div_nonneg zero_le_one (ConvexBody.unitBallVol_pos _).le) hf_pos.le
    have hc_eq : 2 * c_GS = ((1 / ConvexBody.unitBallVol (d - 1)) * f_GS x₀) ^
        ((2 : ℝ) / ((d : ℝ) - 1)) := by
      dsimp [c_GS]; rw [glasauerSchneiderConst_def, hf_GS_sup]; ring
    rw [hgu₀_eq, hc_eq, ← Real.rpow_mul hbase_nn,
      show ((2 : ℝ) / ((d : ℝ) - 1)) * (-β) = -1 by
        dsimp [β]; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith],
      Real.rpow_neg_one, one_div_mul_eq_div, inv_div]
    dsimp [f_GS]
    field_simp [(ConvexBody.unitBallVol_pos (d - 1)).ne', (hh_pos x₀ hx₀_fr).ne',
      (Real.sqrt_pos.mpr (hK.gaussKroneckerCurvature_pos hdim hx₀_fr)).ne']
  obtain ⟨r₀_cap, hr₀_cap, hcap_meas⟩ :=
    hK.exists_boundaryCap_withDensity_bounds hdim hh_cont hh_pos hη_pos hη_lt1
  obtain ⟨c_pack, δ_max, hc_pack, hδ_max, hpack⟩ :=
    Metric.exists_sphere_local_packing (E := E) hdim hu₀_sph hρ₀_pos
  obtain ⟨M, hM_pos, houter⟩ := hK.exists_subset_closedBall_outer hdim
  obtain ⟨L_grad, ℓ_inv, hL_grad, hℓ_inv, hlip_grad⟩ := hK.exists_lipschitz_gradient_sphere hdim
  have hr_tendsto := tendsto_radius_nhds_zero hdim c'
  have hδ_tendsto : Tendsto (fun n : ℕ ↦
      3 * ℓ_inv * Real.sqrt (2 * M *
        (c' * (Real.log (n : ℝ) / (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))))) atTop (𝓝 0) := by
    simpa using ((hr_tendsto.const_mul (2 * M)).sqrt.const_mul (3 * ℓ_inv))
  have hlog_sq_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hsq : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using h0.pow 2
    refine (hsq.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Function.comp_apply, div_pow]
    conv_lhs => arg 2; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  let c_pack' : ℝ := c_pack / ((3 * ℓ_inv * Real.sqrt (2 * M)) ^ (d - 1) * c' ^ β)
  have hc_pack' : 0 < c_pack' := div_pos hc_pack
    (mul_pos (pow_pos (by positivity) _) (Real.rpow_pos_of_pos hc'_pos β))
  have hqn_half_ev : ∀ᶠ n : ℕ in atTop,
      (1 - q_neg) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 - q_neg) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_log_div_id_nhds_zero.const_mul (1 - q_neg)
    exact hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      (K.boundaryDensitySampleMeasure h n
        {ω : Fin n → E | ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
          Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) < c'}).toReal ≤
        (c_pack' * Real.exp (-1))⁻¹ * (Real.log (n : ℝ) / (n : ℝ) ^ q_neg) := by
    filter_upwards [eventually_ge_atTop 3, hr_tendsto.eventually_le_const hr₀_cap,
      hδ_tendsto.eventually_le_const hδ_max, hqn_half_ev,
      hlog_sq_div.eventually_le_const zero_lt_one]
      with n hn hr_le hδ_le hqn_half hlog_sq1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set q_n : ℝ := Real.log (n : ℝ) / (n : ℝ)
    have hqn_pos : 0 < q_n := div_pos hlog_pos hn_pos
    set α_n : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))
    have hαn_pos : 0 < α_n := Real.rpow_pos_of_pos (div_pos hn_pos hlog_pos) _
    set r_n : ℝ := c' * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1))
    have hrn_pos : 0 < r_n := mul_pos hc'_pos (Real.rpow_pos_of_pos hqn_pos _)
    have hαn_rn : α_n * r_n = c' := scale_mul_radius_eq (by omega : 2 ≤ n) c'
    let δ_sep : ℝ := 3 * ℓ_inv * Real.sqrt (2 * M * r_n)
    have hδ_sep_pos : 0 < δ_sep := by positivity
    obtain ⟨S, hS_sub, hS_sep, hS_card⟩ := hpack hδ_sep_pos hδ_le
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
        at hS_card
      linarith [hc_pack]
    have hS_disj := lower_tail_disjoint_caps hK hM_pos hℓ_inv hrn_pos houter
      (fun hu₁ hu₂ ↦ (hlip_grad hu₁ hu₂).2) (hS_sub.trans Set.inter_subset_left) hS_sep
    have hp_ub : ∀ u ∈ S,
        (K.boundaryDensityMeasure h (K.boundaryCap u r_n)).toReal ≤ (1 - q_neg) * q_n :=
      fun u huS ↦ by
        have hu_mem := hS_sub (Finset.mem_coe.mpr huS)
        obtain ⟨-, hhi⟩ := hcap_meas ⟨u, hu_mem.1⟩ hrn_pos hr_le
        rw [← boundaryDensityMeasure_def] at hhi
        have h2rn := two_cGS_mul_two_rn_pow hdim hc_GS_pos hc'_pos hqn_pos
        have hgr := hu_ratio_le u hu_mem
        have h_est : (1 + η) * (ConvexBody.unitBallVol (d - 1) * g_ratio u * (2 * r_n) ^ β) ≤
            (1 - q_neg) * q_n := by
          calc (1 + η) * (ConvexBody.unitBallVol (d - 1) * g_ratio u * (2 * r_n) ^ β)
              ≤ (1 + η) * (ConvexBody.unitBallVol (d - 1) * ((1 + η) * g_ratio u₀) *
                  (2 * r_n) ^ β) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hgr (ConvexBody.unitBallVol_pos _).le)
                  (Real.rpow_nonneg (by positivity) _)) (by linarith [hη_pos])
            _ = (1 + η) * (1 + η) * ((ConvexBody.unitBallVol (d - 1) * g_ratio u₀) *
                  (2 * r_n) ^ β) := by ring
            _ = (1 + η) * (1 + η) * (α * q_n) := by dsimp [α]; rw [hc_GS_rel, h2rn]
            _ = (1 - q_neg) * q_n := by dsimp [q_neg]; ring
        exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg h1mq_pos.le hqn_pos.le)
          (hhi.trans (ENNReal.ofReal_le_ofReal h_est))
    let μ_n := K.boundaryDensitySampleMeasure h n
    have : IsProbabilityMeasure μ_n :=
      K.isProbabilityMeasure_boundaryDensitySampleMeasure (fun x hx ↦ (hh_pos x hx).le) hh_norm n
    obtain ⟨hm_pos, hB_le⟩ := MeasureTheory.second_moment_disjoint_avoidance_le
      (K.boundaryDensityMeasure h) n S hS_ne (fun u ↦ K.boundaryCap u r_n)
      (fun u _ ↦ K.measurableSet_boundaryCap u r_n) hS_disj (hqn_half.trans_lt (by norm_num)) hp_ub
    let E_u : E → Set (Fin n → E) := fun u ↦ Set.univ.pi (fun _ : Fin n ↦ (K.boundaryCap u r_n)ᶜ)
    let B : Set (Fin n → E) := {ω : Fin n → E | ∀ u ∈ S, ω ∉ E_u u}
    let Ω₀ : Set (Fin n → E) := {ω | Set.range ω ⊆ frontier (K : Set E)}
    have hΩ₀_compl : μ_n Ω₀ᶜ = 0 :=
      ae_iff.mp (ae_range_subset_frontier_boundaryDensitySampleMeasure K
        (fun x hx ↦ (hh_pos x hx).le) hh_norm n)
    have hsub_ev : {ω : Fin n → E | α_n *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) < c'} ∩ Ω₀ ⊆ B := by
      intro ω ⟨hlt, hωfr⟩ u huS hωEu
      have hemp : K.boundaryCap u r_n ∩ Set.range ω = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false,
          not_and, not_exists]
        intro hxu i hxi; exact hωEu i trivial (hxi ▸ hxu)
      have hge := ConvexBody.le_hausdorffDist_of_boundaryCap_empty hK (by omega : 1 ≤ n) hωfr
        ⟨u, (hS_sub (Finset.mem_coe.mpr huS)).1⟩ hemp
      exact (Set.mem_ofPred_eq.mp hlt).not_ge
        (hαn_rn ▸ mul_le_mul_of_nonneg_left hge hαn_pos.le)
    have hμ_le_B : (μ_n {ω | α_n *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) < c'}).toReal ≤
        μ_n.real B := by
      refine ENNReal.toReal_mono (measure_ne_top μ_n B) ?_
      calc μ_n {ω | α_n * Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) < c'}
          ≤ μ_n ({ω | α_n *
              Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) < c'} ∩ Ω₀) +
              μ_n Ω₀ᶜ :=
            (measure_mono fun ω hω ↦ (Classical.em (ω ∈ Ω₀)).elim
              (fun h ↦ Or.inl ⟨hω, h⟩) Or.inr).trans (measure_union_le _ _)
        _ ≤ μ_n B := by rw [hΩ₀_compl, add_zero]; exact measure_mono hsub_ev
    have hterm_low : ∀ u ∈ S, Real.exp (-1) * (n : ℝ) ^ (-(1 - q_neg)) ≤
        (1 - (K.boundaryDensityMeasure h (K.boundaryCap u r_n)).toReal) ^ n := fun u huS ↦
      lower_tail_exp_term_lb hn hq_neg_pos ENNReal.toReal_nonneg (hp_ub u huS) hqn_half hlog_sq1
    have hδ_sep_pow :
        δ_sep ^ (d - 1) = (3 * ℓ_inv * Real.sqrt (2 * M)) ^ (d - 1) * c' ^ β * q_n := by
      have hrn_pow : (Real.sqrt r_n) ^ (d - 1) = c' ^ β * q_n :=
        sqrt_radius_pow_eq hdim hc'_pos hqn_pos
      dsimp [δ_sep]
      rw [show 3 * ℓ_inv * Real.sqrt (2 * M * r_n) =
          (3 * ℓ_inv * Real.sqrt (2 * M)) * Real.sqrt r_n by
        rw [Real.sqrt_mul (by positivity)]; ring, mul_pow, hrn_pow]; ring
    have hS_card_ge : c_pack' * ((n : ℝ) / Real.log (n : ℝ)) ≤ (S.card : ℝ) := by
      rw [hδ_sep_pow] at hS_card
      have hden_pos : 0 < (3 * ℓ_inv * Real.sqrt (2 * M)) ^ (d - 1) * c' ^ β * q_n :=
        mul_pos (mul_pos (pow_pos (by positivity) _) (Real.rpow_pos_of_pos hc'_pos β)) hqn_pos
      refine le_trans ?_ ((div_le_iff₀ hden_pos).mpr hS_card)
      dsimp [c_pack', q_n]
      field_simp [hlog_pos.ne', hn_pos.ne', (pow_pos (by positivity :
        0 < 3 * ℓ_inv * Real.sqrt (2 * M)) (d - 1)).ne', (Real.rpow_pos_of_pos hc'_pos β).ne']
      exact le_rfl
    have hsum_low : c_pack' * Real.exp (-1) * ((n : ℝ) ^ q_neg / Real.log (n : ℝ)) ≤
        ∑ u ∈ S, (1 - (K.boundaryDensityMeasure h (K.boundaryCap u r_n)).toReal) ^ n := by
      have hpow_mul : ((n : ℝ) / Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 - q_neg)) =
          (n : ℝ) ^ q_neg / Real.log (n : ℝ) := by
        have h1 : (n : ℝ) * (n : ℝ) ^ (-(1 - q_neg)) = (n : ℝ) ^ q_neg := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [div_mul_eq_mul_div, h1]
      calc c_pack' * Real.exp (-1) * ((n : ℝ) ^ q_neg / Real.log (n : ℝ))
          = (c_pack' * ((n : ℝ) / Real.log (n : ℝ))) *
              (Real.exp (-1) * (n : ℝ) ^ (-(1 - q_neg))) := by rw [← hpow_mul]; ring
        _ ≤ (S.card : ℝ) * (Real.exp (-1) * (n : ℝ) ^ (-(1 - q_neg))) :=
              mul_le_mul_of_nonneg_right hS_card_ge (by positivity)
        _ = ∑ _u ∈ S, Real.exp (-1) * (n : ℝ) ^ (-(1 - q_neg)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S, (1 - (K.boundaryDensityMeasure h (K.boundaryCap u r_n)).toReal) ^ n :=
              Finset.sum_le_sum hterm_low
    have hpos_lhs : 0 < c_pack' * Real.exp (-1) * ((n : ℝ) ^ q_neg / Real.log (n : ℝ)) :=
      mul_pos (mul_pos hc_pack' (Real.exp_pos _))
        (div_pos (Real.rpow_pos_of_pos hn_pos q_neg) hlog_pos)
    exact (hμ_le_B.trans hB_le).trans
      ((inv_anti₀ hpos_lhs hsum_low).trans_eq (by rw [mul_inv, inv_div]))
  have hlim_zero : Tendsto (fun n : ℕ ↦
      (c_pack' * Real.exp (-1))⁻¹ * (Real.log (n : ℝ) / (n : ℝ) ^ q_neg)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ q_neg) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop hq_neg_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h0.const_mul _
  exact tendsto_prob_eq_zero_of_toReal (K.boundaryDensitySampleMeasure h) _
    (fun n ↦ K.isProbabilityMeasure_boundaryDensitySampleMeasure (fun x hx ↦ (hh_pos x hx).le)
      hh_norm n)
    hlim_zero hbound_ev

end GlasauerSchneiderProof

/-! ### 5. Glasauer–Schneider Theorem and Uniform Corollaries -/

/-- **Glasauer–Schneider Boundary Hausdorff Convergence in Probability**
(S. Glasauer and R. Schneider, *Forum Math.* **8**(3):363–377, 1996): for any `C³_+` convex body
`K` in a finite-dimensional real inner product space `E` of dimension `d ≥ 2` and any `C¹` function
`h : E → ℝ` strictly positive on `∂K` with `∫_{∂K} h dℋ^{d-1} = 1`, the rescaled Hausdorff distance
`(n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n)` under `K.boundaryDensitySampleMeasure h n` converges in
probability as `n → ∞` to `K.glasauerSchneiderConst (hK.isC2Plus.isSmooth hdim) h`. -/
theorem tendsto_in_prob_glasauer_schneider
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hK : K.IsC3Plus) {h : E → ℝ} (hh_c1 : ContDiff ℝ 1 h)
    (hh_pos : ∀ x ∈ frontier (K : Set E), 0 < h x)
    (hh_norm : ∫ x in frontier (K : Set E), h x ∂μHE[Module.finrank ℝ E - 1] = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ K.boundaryDensitySampleMeasure h n
      {ω : Fin n → E | ε ≤ |((n : ℝ) / Real.log (n : ℝ)) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) -
        K.glasauerSchneiderConst (hK.isC2Plus.isSmooth hdim) h|}) atTop (𝓝 0) := by
  have hC2 := hK.isC2Plus
  have hSmooth := hC2.isSmooth hdim
  have hh_cont : ContinuousOn h (frontier (K : Set E)) := hh_c1.continuous.continuousOn
  set c_GS : ℝ := K.glasauerSchneiderConst hSmooth h
  have hc_GS_pos : 0 < c_GS := hC2.glasauerSchneiderConst_pos hdim hh_cont hh_pos
  let ε' : ℝ := min (ε / 2) (c_GS / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hc_GS_pos)
  let c_hi : ℝ := c_GS + ε'
  let c_lo : ℝ := c_GS - ε'
  have hc_hi : c_GS < c_hi := lt_add_of_pos_right c_GS hε'_pos
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo, ε']; linarith [min_le_right (ε / 2) (c_GS / 2)]
  have hc_lo_lt : c_lo < c_GS := sub_lt_self c_GS hε'_pos
  have hupp := tendsto_upper_tail_glasauer_schneider hdim K hC2 hh_cont hh_pos hh_norm hc_hi
  have hlow := tendsto_lower_tail_glasauer_schneider hdim K hC2 hh_cont hh_pos hh_norm
    hc_lo_pos hc_lo_lt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hupp.add hlow) (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub : {ω : Fin n → E | ε ≤ |((n : ℝ) / Real.log (n : ℝ)) ^
      ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
      Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) - c_GS|} ⊆
      {ω : Fin n → E | c_hi < ((n : ℝ) / Real.log (n : ℝ)) ^
        ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} ∪
      {ω : Fin n → E | ((n : ℝ) / Real.log (n : ℝ)) ^
        ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) < c_lo} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases le_abs.mp hω with hge | hle
    · left; dsimp [c_hi]; linarith [min_le_left (ε / 2) (c_GS / 2)]
    · right; dsimp [c_lo]; linarith [min_le_left (ε / 2) (c_GS / 2)]
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Uniform Boundary Glasauer–Schneider Convergence in Probability**: for any `C³_+` convex body
`K` in dimension `d ≥ 2`, under uniform boundary sampling
`Convex.boundarySampleMeasure (K : Set E) n`, the rescaled Hausdorff distance
`(n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n)` converges in probability to
`K.glasauerSchneiderUniformConst (hK.isC2Plus.isSmooth hdim)`. -/
theorem tendsto_in_prob_glasauer_schneider_uniform
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hK : K.IsC3Plus) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Convex.boundarySampleMeasure (K : Set E) n
      {ω : Fin n → E | ε ≤ |((n : ℝ) / Real.log (n : ℝ)) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) -
        K.glasauerSchneiderUniformConst (hK.isC2Plus.isSmooth hdim)|}) atTop (𝓝 0) := by
  obtain ⟨hpos, hfin⟩ := hK.isC2Plus.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  obtain ⟨hh_c1, hh_pos, hh_norm⟩ := K.uniformDensity_frontier_props hpos hfin
  have hconv := tendsto_in_prob_glasauer_schneider hdim K hK hh_c1 hh_pos hh_norm hε
  simpa only [boundaryDensitySampleMeasure_const_eq_boundarySampleMeasure,
    hK.isC2Plus.glasauerSchneiderConst_const_eq_uniform hdim] using hconv

/-- **Uniform Boundary Glasauer–Schneider `L^p`-Moment Convergence**: for any `C³_+` convex body
`K` in dimension `d ≥ 2` and any `p ≥ 1`, under uniform boundary sampling,
`((n / log n) ^ (2 / (d - 1))) ^ p * E[δ_H(K, K_n) ^ p] → c_K ^ p` as `n → ∞`. -/
theorem tendsto_integral_rpow_glasauer_schneider_uniform
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hK : K.IsC3Plus) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) * p / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) ^ p
          ∂(Convex.boundarySampleMeasure (K : Set E) n))
      atTop (𝓝 (K.glasauerSchneiderUniformConst (hK.isC2Plus.isSmooth hdim) ^ p)) :=
  hK.isC2Plus.tendsto_integral_rpow_of_tendsto_in_prob hdim
    (hK.isC2Plus.glasauerSchneiderUniformConst_pos hdim).le hp
    (fun _ hε ↦ tendsto_in_prob_glasauer_schneider_uniform hdim K hK hε)

/-- **Uniform Boundary Glasauer–Schneider Expectation Convergence**: for any `C³_+` convex body
`K` in dimension `d ≥ 2`, under uniform boundary sampling,
`(n / log n) ^ (2 / (d - 1)) * E[δ_H(K, K_n)] → c_K` as `n → ∞`. -/
theorem tendsto_integral_glasauer_schneider_uniform
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    (K : ConvexBody E) (hK : K.IsC3Plus) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure (K : Set E) n))
      atTop (𝓝 (K.glasauerSchneiderUniformConst (hK.isC2Plus.isSmooth hdim))) :=
  hK.isC2Plus.tendsto_integral_of_tendsto_in_prob hdim
    (hK.isC2Plus.glasauerSchneiderUniformConst_pos hdim).le
    (fun _ hε ↦ tendsto_in_prob_glasauer_schneider_uniform hdim K hK hε)

/-! ### 6. standard Lean axioms Base-Case and $C^3_+$-Sharpness Witnesses -/

section Witnesses

/-- witness under standard Lean axioms on `closedUnitBall (EuclideanSpace ℝ (Fin 2))`: the constant
density `(2 * π)⁻¹` satisfies all hypotheses of `tendsto_in_prob_glasauer_schneider` on the `C³_+`
body `closedUnitBall (EuclideanSpace ℝ (Fin 2))` with asymptotic constant $\pi^2 / 2$. -/
theorem glasauerSchneiderConst_unitBall_two_uniform :
    let K := closedUnitBall (EuclideanSpace ℝ (Fin 2))
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (2 * Real.pi)⁻¹
    K.IsC3Plus ∧ ContDiff ℝ 1 h ∧ (∀ x ∈ frontier (K : Set _), 0 < h x) ∧
      ∫ x in frontier (K : Set _),
        h x ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] = 1 ∧
      IsProbabilityMeasure (K.boundaryDensityMeasure h) ∧
      K.glasauerSchneiderConst ((isC2Plus_closedUnitBall 2).isSmooth (by simp)) h =
        Real.pi ^ 2 / 2 := by
  dsimp only
  have hB : closedUnitBall (EuclideanSpace ℝ (Fin 2)) =
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :=
    SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm)
  have hC3 : (closedUnitBall (EuclideanSpace ℝ (Fin 2))).IsC3Plus := by
    rw [hB]; exact isC3Plus_closedBall_zero_one_fin_two
  have hperim : (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]
      (frontier (closedUnitBall (EuclideanSpace ℝ (Fin 2)) :
        Set (EuclideanSpace ℝ (Fin 2))))).toReal = 2 * Real.pi := by
    rw [hB, toReal_frontier_closedBall 0 zero_lt_one,
      finrank_euclideanSpace_fin, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, mul_one,
      unitBallVol_two]
  have hh_eq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi)⁻¹) =
      fun _ ↦ ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]
        (frontier (closedUnitBall (EuclideanSpace ℝ (Fin 2)) :
          Set (EuclideanSpace ℝ (Fin 2))))).toReal)⁻¹ := by
    ext _; rw [hperim]
  obtain ⟨hpos, hfin⟩ := hC3.isC2Plus.euclideanHausdorffMeasure_frontier_pos_and_lt_top (by simp)
  obtain ⟨hh_c1, hh_pos, hh_norm⟩ :=
    (closedUnitBall (EuclideanSpace ℝ (Fin 2))).uniformDensity_frontier_props hpos hfin
  rw [← hh_eq] at hh_c1 hh_pos hh_norm
  refine ⟨hC3, hh_c1, hh_pos, hh_norm,
    (closedUnitBall (EuclideanSpace ℝ (Fin 2))).isProbabilityMeasure_boundaryDensityMeasure
      (fun x hx ↦ (hh_pos x hx).le) hh_norm, ?_⟩
  rw [hh_eq, hC3.isC2Plus.glasauerSchneiderConst_const_eq_uniform (by simp),
    glasauerSchneiderUniformConst_unitBall_two]

private lemma isPolytope_unitSquareEuclideanFinTwo :
    Convex.IsPolytope (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {-e₀ - e₁, e₀ - e₁, -e₀ + e₁, e₀ + e₁}
  refine ⟨S, Set.Subset.antisymm (convexHull_min (fun v hv ↦ ?_)
    unitSquareEuclideanFinTwo.convex) (fun x hx ↦ ?_)⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, S] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      exact mem_unitSquareEuclideanFinTwo.mpr ⟨by simp [e₀, e₁], by simp [e₀, e₁]⟩
  · obtain ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩ := mem_unitSquareEuclideanFinTwo.mp hx
    have hm (v : EuclideanSpace ℝ (Fin 2)) (hv : v ∈ S) :
        v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hc := convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
    convert hc (hc (hm (-e₀ - e₁) (by simp [S])) (hm (e₀ - e₁) (by simp [S]))
        (by linarith : 0 ≤ (1 - x 0) / 2) (by linarith : 0 ≤ (1 + x 0) / 2) (by ring))
      (hc (hm (-e₀ + e₁) (by simp [S])) (hm (e₀ + e₁) (by simp [S]))
        (by linarith : 0 ≤ (1 - x 0) / 2) (by linarith : 0 ≤ (1 + x 0) / 2) (by ring))
      (by linarith : 0 ≤ (1 - x 1) / 2) (by linarith : 0 ≤ (1 + x 1) / 2) (by ring) using 1
    ext i; fin_cases i <;> simp [e₀, e₁] <;> ring

private lemma tendsto_smooth_scale_mul_barany_atTop {d : ℕ} (hd : 2 ≤ d) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
        (c₀ * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)))) atTop atTop := by
  have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hexp_pos : 0 < (1 : ℝ) / ((d : ℝ) - 1) := by positivity
  have hlog_pow : Tendsto (fun x : ℝ ↦ Real.log x ^ (2 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_two] using
      isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
  have hbase_top : Tendsto (fun x : ℝ ↦ x / Real.log x ^ (2 : ℝ)) atTop atTop := by
    have hinv : Tendsto (fun x : ℝ ↦ (Real.log x ^ (2 : ℝ) / x ^ (1 / 2 : ℝ)) / x ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      simpa using hlog_pow.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ (2 : ℝ) / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hx) 2) (zero_lt_one.trans hx)
    have hzero : Tendsto (fun x : ℝ ↦ Real.log x ^ (2 : ℝ) / x) atTop (𝓝 0) := by
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_div, ← Real.rpow_add hx, add_halves, Real.rpow_one]
    have hnhds : Tendsto (fun x : ℝ ↦ Real.log x ^ (2 : ℝ) / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hpos
    refine (tendsto_inv_nhdsGT_zero.comp hnhds).congr' ?_
    filter_upwards with x; simp
  have hrpow_top : Tendsto (fun n : ℕ ↦
      c₀ * ((n : ℝ) / Real.log (n : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))) atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).comp
      (hbase_top.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hc₀
  refine hrpow_top.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [Real.div_rpow hn_pos.le hlog_pos.le,
    Real.div_rpow hn_pos.le (Real.rpow_nonneg hlog_pos.le 2),
    ← Real.rpow_mul hlog_pos.le,
    show (2 : ℝ) * ((1 : ℝ) / ((d : ℝ) - 1)) = (2 : ℝ) / ((d : ℝ) - 1) by ring]
  have hnum : (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) =
      (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc c₀ * ((n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) /
          Real.log (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)))
      = c₀ * (((n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) /
          Real.log (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1))) := by rw [hnum]
    _ = (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) / Real.log (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
          (c₀ * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) := by ring

/-- standard Lean axioms sharpness: for every full-dimensional convex polytope `Q ⊆ E` in dimension
  `d ≥ 2`,
the smoothly rescaled expected Hausdorff distance
`(n / log n) ^ (2 / (d - 1)) * E[δ_H(Q, Q_n)]` diverges to `+∞`. -/
theorem tendsto_integral_polytope_smooth_scale_atTop {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {Q : Set E} (hQ : Convex.IsPolytope Q)
    (hInt : (interior Q).Nonempty) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure Q n))
      atTop atTop := by
  obtain ⟨c₁, _, hc₁, -, hbounds⟩ := hQ.exists_barany_hausdorffDist_bounds hdim hInt
  refine tendsto_atTop_mono' atTop ?_ (tendsto_smooth_scale_mul_barany_atTop hdim hc₁)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  exact mul_le_mul_of_nonneg_left (hbounds n (by omega)).1 (by positivity)

/-- standard Lean axioms sharpness in probability: for every full-dimensional convex polytope `Q ⊆
  E` in
dimension `d ≥ 2` and every `c ε : ℝ` (in particular every `ε > 0`), the smoothly rescaled
Hausdorff distance `(n / log n) ^ (2 / (d - 1)) * δ_H(Q, Q_n)` under uniform boundary sampling
does not converge in probability to `c`. -/
theorem not_tendsto_in_prob_polytope_smooth_scale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {Q : Set E} (hQ : Convex.IsPolytope Q)
    (hInt : (interior Q).Nonempty) (c ε : ℝ) :
    ¬ Tendsto (fun n : ℕ ↦ Convex.boundarySampleMeasure Q n
        {ω : Fin n → E | ε ≤ |((n : ℝ) / Real.log (n : ℝ)) ^
            ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
          Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω) - c|}) atTop (𝓝 0) := by
  obtain ⟨c₀, hc₀, htail⟩ := hQ.exists_barany_hausdorffDist_lower_tail hdim hInt
  intro hconv
  have hdiv := tendsto_smooth_scale_mul_barany_atTop hdim hc₀
  obtain ⟨n, ⟨hn2, hge⟩, hlt⟩ := (((eventually_ge_atTop 2).and
    (hdiv.eventually_ge_atTop (|c| + ε))).and
    (hconv.eventually (Iio_mem_nhds
      (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2))))).exists
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hsub : {ω : Fin n → E |
      c₀ * (n : ℝ) ^ (-(1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ≤
        Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω)} ⊆
      {ω : Fin n → E | ε ≤ |((n : ℝ) / Real.log (n : ℝ)) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist Q (Convex.randomBoundaryHull n ω) - c|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hprod := hge.trans (mul_le_mul_of_nonneg_left hω (by positivity))
    exact le_trans (by linarith [le_abs_self c]) (le_abs_self _)
  exact hlt.not_ge ((htail n (by omega)).trans (measure_mono hsub))

/-- Under standard Lean axioms, sharpness witness in `EuclideanSpace ℝ (Fin 2)`:
`unitSquareEuclideanFinTwo` fails `IsC3Plus`, and under uniform boundary sampling
`(n / log n) ^ 2 * δ_H(K, K_n)` does not converge in probability to any `c : ℝ`, showing
`K.IsC3Plus` cannot be omitted. -/
theorem exists_polytope_not_tendsto_in_prob_glasauer_schneider_fin_two :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧ ¬ K.IsC3Plus ∧
      ∀ c : ℝ, ¬ Tendsto (fun n : ℕ ↦
        Convex.boundarySampleMeasure (K : Set (EuclideanSpace ℝ (Fin 2))) n
          {ω : Fin n → EuclideanSpace ℝ (Fin 2) |
            1 ≤ |((n : ℝ) / Real.log (n : ℝ)) ^
                ((2 : ℝ) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1)) *
              Metric.hausdorffDist (K : Set (EuclideanSpace ℝ (Fin 2)))
                (Convex.randomBoundaryHull n ω) - c|}) atTop (𝓝 0) := by
  let K := unitSquareEuclideanFinTwo
  have hInt : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), fun x hx ↦ ?_, isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩; rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 := abs_lt.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans_lt hx)
    have h1 := abs_lt.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans_lt hx)
    exact mem_unitSquareEuclideanFinTwo.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨K, hInt, not_isC3Plus_unitSquareEuclideanFinTwo, fun c ↦
    not_tendsto_in_prob_polytope_smooth_scale (by simp)
      isPolytope_unitSquareEuclideanFinTwo hInt c 1⟩
end Witnesses
end ConvexBody
