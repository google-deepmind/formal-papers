module

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RepresentationTheory.Compact.ApproximateIdentity

/-!
# Hardy Spaces on Ordered Compact Abelian Groups and Helson–Lowdenslager Factorization

Let $G$ be a compact commutative topological group with normalized Haar probability measure
`TauCeti.haarProb G`, whose Pontryagin dual $\widehat{G}$ carries a translation-invariant linear
order (`[LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)]`). This module
develops the $L^2$ and $L^\infty$ Hardy theory on $G$ and proves the Helson–Lowdenslager bounded
outer factorization theorem under standard Lean axioms:

1. **Cones and Hardy subspaces**: the positive, strictly positive, and negative cones
   (`positiveCone`, `strictPosCone`, `negativeCone`), $L^1(G)$ Fourier uniqueness
   (`eq_ae_zero_of_forall_fourierCoeff_eq_zero`), the Hardy subspace `hardySubmodule`
   (`HardySpace`), and its orthogonal complement `negHardySubmodule` (`NegHardySpace`).
2. **Orthonormal bases, projections, shifts, and translations**: `hardyBasis`, `negHardyBasis`,
   `projPlus`, `projMinus`, `charToLinfty`, `bilateralShift`, `posShift`, `negShift`,
   `translateLpG`, and `translateHardy`.
3. **Bounded analytic functions and Helson–Lowdenslager factorization**: `hInftySubmodule`,
   `hInftySubalgebra`, and `exists_hInfty_factorization_of_bounds`, together with a nontrivial
   realization on `Circle`.

## References

* A. R. Mirotin, *$\mu$-Hankel Operators on Compact Abelian Groups*, arXiv:2208.06215 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace CompactAbelianHardy

/-! ### 1. Cones, $L^1$ Fourier Uniqueness, and Hardy Subspaces -/

section Cones

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]

/-- The strictly positive cone $\{\chi \in \widehat{G} : 1 < \chi\}$. -/
def strictPosCone : Set (PontryaginDual G) := {χ : PontryaginDual G | 1 < χ}

/-- Definitional unfolding of `strictPosCone`. -/
theorem strictPosCone_def : strictPosCone G = {χ : PontryaginDual G | 1 < χ} := by rfl

/-- Membership in `strictPosCone G`. -/
@[simp, grind =]
theorem mem_strictPosCone_iff (χ : PontryaginDual G) : χ ∈ strictPosCone G ↔ 1 < χ := by rfl

/-- The strictly negative cone $\{\chi \in \widehat{G} : \chi < 1\}$. -/
def negativeCone : Set (PontryaginDual G) := {χ : PontryaginDual G | χ < 1}

/-- Definitional unfolding of `negativeCone`. -/
theorem negativeCone_def : negativeCone G = {χ : PontryaginDual G | χ < 1} := by rfl

/-- Membership in `negativeCone G`. -/
@[simp, grind =]
theorem mem_negativeCone_iff (χ : PontryaginDual G) : χ ∈ negativeCone G ↔ χ < 1 := by rfl

section OrderedMonoid

variable [IsOrderedMonoid (PontryaginDual G)]

/-- The positive cone $\widehat{G}_+ = \{\chi \in \widehat{G} : 1 \le \chi\}$ as a submonoid of
the Pontryagin dual. -/
def positiveCone : Submonoid (PontryaginDual G) where
  carrier := {χ : PontryaginDual G | 1 ≤ χ}
  one_mem' := le_rfl
  mul_mem' ha hb := one_le_mul ha hb

/-- Definitional unfolding of `positiveCone`. -/
theorem positiveCone_def :
    (positiveCone G : Set (PontryaginDual G)) = {χ : PontryaginDual G | 1 ≤ χ} := by rfl

/-- Membership in `positiveCone G`. -/
@[simp, grind =]
theorem mem_positiveCone_iff (χ : PontryaginDual G) : χ ∈ positiveCone G ↔ 1 ≤ χ := by rfl

variable {G}

/-- The inverse of a character lies in `negativeCone G` iff the character exceeds `1`. -/
theorem inv_mem_negativeCone_iff (χ : PontryaginDual G) :
    χ⁻¹ ∈ negativeCone G ↔ 1 < χ := by rw [mem_negativeCone_iff, inv_lt_one_iff_one_lt]

/-- The inverse of a character lies in `strictPosCone G` iff the character is below `1`. -/
theorem inv_mem_strictPosCone_iff (χ : PontryaginDual G) :
    χ⁻¹ ∈ strictPosCone G ↔ χ < 1 := by rw [mem_strictPosCone_iff, one_lt_inv]

/-- A character lies outside `negativeCone G` iff it lies in `positiveCone G`. -/
theorem not_mem_negativeCone_iff (χ : PontryaginDual G) :
    χ ∉ negativeCone G ↔ χ ∈ positiveCone G := by
  rw [mem_negativeCone_iff, mem_positiveCone_iff, not_lt]

/-- A character lies outside `positiveCone G` iff it lies in `negativeCone G`. -/
theorem not_mem_positiveCone_iff (χ : PontryaginDual G) :
    χ ∉ positiveCone G ↔ χ ∈ negativeCone G := by
  rw [mem_negativeCone_iff, mem_positiveCone_iff, not_le]

/-- `strictPosCone G` is contained in `positiveCone G`. -/
theorem strictPosCone_subset_positiveCone :
    strictPosCone G ⊆ (positiveCone G : Set (PontryaginDual G)) := fun _ h ↦ le_of_lt h

end OrderedMonoid

end Cones

section FourierUniqueness

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Without assuming `T2Space G`, the $\mathbb{C}$-linear span of continuous characters is
uniformly dense in $C(G, \mathbb{C})$ via approximate-identity convolution and $L^2$ Fourier
expansion. -/
theorem dense_span_toContinuousMap :
    Dense ((Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G))) :
      Submodule ℂ C(G, ℂ)) : Set C(G, ℂ)) := by
  let S := Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G)))
  have hconv_char (k : C(G, ℂ)) (χ : PontryaginDual G) :
      TauCeti.convolutionCLM k (PontryaginDual.toLp χ) =
        (∫ z : G, k z * star (χ z : ℂ) ∂TauCeti.haarProb G) •
          PontryaginDual.toContinuousMap χ := by
    ext x
    rw [PontryaginDual.toLp_def, TauCeti.convolutionCLM_toLp_apply, smul_apply,
      PontryaginDual.toContinuousMap_apply, smul_eq_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [PontryaginDual.toContinuousMap_apply, map_mul, map_inv, Circle.coe_mul,
      Circle.coe_inv_eq_conj, ← Complex.star_def, mul_assoc]
  intro f; refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨k, -, hk⟩ :=
    TauCeti.exists_isMollifier_norm_convolutionCLM_toLp_sub_le ℂ f (half_pos hε) Filter.univ_mem
  let F : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f
  have hsum := (PontryaginDual.hasSum_fourierCoeff_toLp F).map
    (TauCeti.convolutionCLM k).toLinearMap (TauCeti.convolutionCLM k).continuous
  have hev : ∀ᶠ s in atTop, (∑ χ ∈ s, TauCeti.convolutionCLM k
      (PontryaginDual.fourierCoeff (F : G → ℂ) χ • PontryaginDual.toLp χ)) ∈
      Metric.ball (TauCeti.convolutionCLM k F) (ε / 2) :=
    hsum (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨s₀, hs₀⟩ := hev.exists
  let g : C(G, ℂ) := ∑ χ ∈ s₀,
    TauCeti.convolutionCLM k (PontryaginDual.fourierCoeff (F : G → ℂ) χ • PontryaginDual.toLp χ)
  refine ⟨g, S.sum_mem fun χ _ ↦ ?_, ?_⟩
  · rw [map_smul, hconv_char k χ]
    exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨χ, rfl⟩))
  · rw [Metric.mem_ball, dist_comm] at hs₀
    exact (dist_triangle f (TauCeti.convolutionCLM k F) g).trans_lt <| by
      rw [dist_comm f _, dist_eq_norm]; linarith

private lemma norm_sub_toLp_one_eq_integral {f : G → ℂ} (hf : MemLp f 1 (TauCeti.haarProb G))
    (g : C(G, ℂ)) :
    ‖hf.toLp f - ContinuousMap.toLp 1 (TauCeti.haarProb G) ℂ g‖ =
      ∫ x : G, ‖f x - g x‖ ∂TauCeti.haarProb G := by
  let μ := TauCeti.haarProb G
  have hsq := Lp.integral_norm_rpow_eq_norm_rpow (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top
    (hf.toLp f - ContinuousMap.toLp 1 μ ℂ g)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hsq; rw [← hsq]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (ContinuousMap.toLp 1 μ ℂ g), hf.coeFn_toLp,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ g] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

private lemma norm_clipUnitDisk_sub_le {z w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(max (1 : ℝ) ‖z‖)⁻¹ • z - w‖ ≤ 2 * ‖z - w‖ := by
  set r : ℝ := max 1 ‖z‖
  have hclip : ‖r⁻¹ • z - z‖ ≤ ‖z - w‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [show r = 1 from max_eq_left hz, inv_one, one_smul, sub_self, norm_zero]
      exact norm_nonneg _
    · have hgt : 1 < ‖z‖ := lt_of_not_ge hz
      have hsub : r⁻¹ • z - z = (‖z‖⁻¹ - 1) • z := by
        dsimp [r]; rw [max_eq_right hgt.le]; push_cast; ring
      rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hgt.le)),
        neg_sub, sub_mul, one_mul, inv_mul_cancel₀ (zero_lt_one.trans hgt).ne']
      exact (sub_le_sub_left hw ‖z‖).trans (norm_sub_norm_le z w)
  have htri : ‖r⁻¹ • z - w‖ ≤ ‖r⁻¹ • z - z‖ + ‖z - w‖ := by
    simpa [sub_eq_add_neg, add_assoc] using norm_add_le (r⁻¹ • z - z) (z - w)
  linarith

/-- **$L^1(G, \mu_G)$ Fourier uniqueness**: any Haar-integrable function `f : G → ℂ` whose
Fourier coefficients vanish at every $\chi \in \widehat{G}$ vanishes almost everywhere with
respect to `TauCeti.haarProb G`. -/
theorem eq_ae_zero_of_forall_fourierCoeff_eq_zero {f : G → ℂ}
    (hf : Integrable f (TauCeti.haarProb G))
    (hfour : ∀ χ : PontryaginDual G, PontryaginDual.fourierCoeff f χ = 0) :
    f =ᵐ[TauCeti.haarProb G] 0 := by
  let μ := TauCeti.haarProb G
  have hmul_int (φ : C(G, ℂ)) : Integrable (fun x ↦ φ x * f x) μ :=
    hf.bdd_mul φ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm φ x)
  have hcont_orth (g : C(G, ℂ)) : ∫ x : G, g x * f x ∂μ = 0 := by
    let L : C(G, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun φ ↦ ∫ x : G, φ x * f x ∂μ
        map_add' := fun φ₁ φ₂ ↦ by simpa [add_mul] using integral_add (hmul_int φ₁) (hmul_int φ₂)
        map_smul' := fun c φ ↦ by
          simpa [smul_eq_mul, mul_assoc] using integral_const_mul c (fun x ↦ φ x * f x) }
      (∫ x : G, ‖f x‖ ∂μ) fun φ ↦ (norm_integral_le_integral_norm _).trans <|
        (integral_mono (hmul_int φ).norm (hf.norm.const_mul ‖φ‖) fun x ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            (ContinuousMap.norm_coe_le_norm φ x) (norm_nonneg _)).trans_eq
          (by rw [integral_const_mul, mul_comm])
    have hL_span : Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G))) ≤
        L.ker := Submodule.span_le.mpr <| by
      rintro _ ⟨χ, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ∫ x : G, PontryaginDual.toContinuousMap χ x * f x ∂μ = 0
      rw [show (fun x : G ↦ PontryaginDual.toContinuousMap χ x * f x) =
          fun x : G ↦ star ((χ⁻¹ x : Circle) : ℂ) * f x from funext fun x ↦ by
        rw [PontryaginDual.toContinuousMap_apply, PontryaginDual.inv_apply,
          Circle.coe_inv_eq_conj, ← Complex.star_def, star_star],
        ← PontryaginDual.fourierCoeff_def]; exact hfour χ⁻¹
    exact LinearMap.mem_ker.mp
      (L.isClosed_ker.closure_subset_iff.mpr hL_span (dense_span_toContinuousMap g))
  by_contra hne
  have hnorm_pos : 0 < ∫ x : G, ‖f x‖ ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hf.norm]
    by_contra hzero; simp only [not_lt, nonpos_iff_eq_zero] at hzero
    exact hne (by simpa [EventuallyEq, ae_iff, Function.support, norm_eq_zero] using hzero)
  set I : ℝ := ∫ x : G, ‖f x‖ ∂μ
  have hf_memLp : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have hf_dense : DenseRange (ContinuousMap.toLp 1 μ ℂ : C(G, ℂ) →L[ℂ] Lp ℂ 1 μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top
  obtain ⟨f₀, hf₀⟩ :=
    Metric.mem_closure_range_iff.mp (hf_dense (hf_memLp.toLp f)) (I / 8) (by positivity)
  rw [dist_eq_norm, norm_sub_toLp_one_eq_integral hf_memLp f₀] at hf₀
  let u : G → ℂ := fun x ↦ if f x = 0 then 0 else star (f x) / (‖f x‖ : ℂ)
  have hu_meas : AEStronglyMeasurable u μ := ((Measurable.ite (measurableSet_singleton (0 : ℂ))
    measurable_const (continuous_star.measurable.div (Complex.continuous_ofReal.comp
      continuous_norm).measurable)).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  have hu_norm (x : G) : ‖u x‖ ≤ 1 := by
    dsimp [u]; split_ifs with hx <;> simp [hx]
  have hu_memLp : MemLp u 1 μ := MemLp.of_bound hu_meas 1 (Eventually.of_forall hu_norm)
  let δ : ℝ := I / (8 * (‖f₀‖ + 1))
  obtain ⟨g₀, hg₀⟩ :=
    Metric.mem_closure_range_iff.mp (hf_dense (hu_memLp.toLp u)) δ (by positivity)
  rw [dist_eq_norm, norm_sub_toLp_one_eq_integral hu_memLp g₀] at hg₀
  let g₁ : C(G, ℂ) := ⟨fun x ↦ (max (1 : ℝ) ‖g₀ x‖)⁻¹ • g₀ x,
    (((continuous_const.max continuous_norm).inv₀ fun _ ↦ by positivity).smul
      continuous_id).comp g₀.continuous⟩
  have hg₁_norm (x : G) : ‖g₁ x‖ ≤ 1 := by
    rw [ContinuousMap.coe_mk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
      inv_mul_eq_div, div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact le_max_right _ _
  have hug (x : G) : ‖u x - g₁ x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hu_norm x, hg₁_norm x])
  have hu_g1_int : Integrable (fun x : G ↦ ‖u x - g₁ x‖) μ :=
    Integrable.of_bound (hu_meas.sub g₁.continuous.aestronglyMeasurable).norm 2
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hug x)
  have hg₁_int : ∫ x : G, ‖u x - g₁ x‖ ∂μ < 2 * δ := by
    have hi2 : Integrable (fun x : G ↦ 2 * ‖u x - g₀ x‖) μ :=
      (Integrable.of_bound (hu_meas.sub g₀.continuous.aestronglyMeasurable).norm (1 + ‖g₀‖)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans
            (add_le_add (hu_norm x) (ContinuousMap.norm_coe_le_norm g₀ x)))).const_mul 2
    have hmono := integral_mono hu_g1_int hi2 fun x ↦ by
      rw [norm_sub_rev (u x) (g₁ x), norm_sub_rev (u x) (g₀ x)]
      exact norm_clipUnitDisk_sub_le (hu_norm x)
    rw [integral_const_mul 2] at hmono; linarith
  have huf_eq (x : G) : u x * f x = (‖f x‖ : ℂ) := by
    dsimp [u]; split_ifs with hx
    · simp [hx]
    · change ((starRingEnd ℂ) (f x) / (‖f x‖ : ℂ)) * f x = (‖f x‖ : ℂ)
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))]
  have hint_diff : ((I : ℝ) : ℂ) = ∫ x : G, (u x - g₁ x) * f x ∂μ := by
    have hi_uf : Integrable (fun x : G ↦ u x * f x) μ :=
      (Complex.ofRealCLM.integrable_comp hf.norm).congr
        (Eventually.of_forall fun x ↦ (huf_eq x).symm)
    rw [show (fun x : G ↦ (u x - g₁ x) * f x) = fun x : G ↦ u x * f x - g₁ x * f x by ext; ring,
      integral_sub hi_uf (hf.bdd_mul g₁.continuous.aestronglyMeasurable
      (Eventually.of_forall hg₁_norm)), hcont_orth g₁, sub_zero]
    simp_rw [huf_eq, integral_complex_ofReal]; rfl
  have hf_f0_int : Integrable (fun x : G ↦ ‖f x - f₀ x‖) μ := (hf.sub
    (f₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).norm
  have hbd (x : G) : ‖(u x - g₁ x) * f x‖ ≤ 2 * ‖f x - f₀ x‖ + ‖f₀‖ * ‖u x - g₁ x‖ := by
    rw [show (u x - g₁ x) * f x = (u x - g₁ x) * (f x - f₀ x) + (u x - g₁ x) * f₀ x by ring]
    refine (norm_add_le _ _).trans ?_; simp only [norm_mul]
    have := hug x; have := ContinuousMap.norm_coe_le_norm f₀ x
    nlinarith [norm_nonneg (f x - f₀ x), norm_nonneg (u x - g₁ x)]
  have hI_le : I ≤ 2 * (I / 8) + ‖f₀‖ * (2 * δ) := by
    calc I = ‖∫ x : G, (u x - g₁ x) * f x ∂μ‖ := by
          rw [← hint_diff, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
      _ ≤ ∫ x : G, ‖(u x - g₁ x) * f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : G, (2 * ‖f x - f₀ x‖ + ‖f₀‖ * ‖u x - g₁ x‖) ∂μ :=
          integral_mono ((hf.norm.const_mul 2).mono'
            ((hu_meas.sub g₁.continuous.aestronglyMeasurable).mul hf.aestronglyMeasurable).norm
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
              exact mul_le_mul_of_nonneg_right (hug x) (norm_nonneg _)))
            ((hf_f0_int.const_mul 2).add (hu_g1_int.const_mul ‖f₀‖)) hbd
      _ = 2 * ∫ x : G, ‖f x - f₀ x‖ ∂μ + ‖f₀‖ * ∫ x : G, ‖u x - g₁ x‖ ∂μ := by
          rw [integral_add (hf_f0_int.const_mul 2) (hu_g1_int.const_mul ‖f₀‖),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (I / 8) + ‖f₀‖ * (2 * δ) := by gcongr
  have hbound : ‖f₀‖ * (2 * δ) ≤ I / 4 := by
    rw [show ‖f₀‖ * (2 * δ) = (‖f₀‖ / (‖f₀‖ + 1)) * (I / 4) by dsimp [δ]; field_simp; ring]
    exact mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  linarith

/-- **$L^1(G, \mu_G)$ Fourier uniqueness (equality version)**: two Haar-integrable functions with
identical Fourier coefficients agree almost everywhere. -/
theorem eq_ae_eq_of_forall_fourierCoeff_eq {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ (TauCeti.haarProb G)) (hf₂ : Integrable f₂ (TauCeti.haarProb G))
    (hfour : ∀ χ : PontryaginDual G,
      PontryaginDual.fourierCoeff f₁ χ = PontryaginDual.fourierCoeff f₂ χ) :
    f₁ =ᵐ[TauCeti.haarProb G] f₂ := by
  refine (eq_ae_zero_of_forall_fourierCoeff_eq_zero (hf₁.sub hf₂) fun χ ↦ ?_).mono fun _ hx ↦
    sub_eq_zero.mp hx
  have hneg : PontryaginDual.fourierCoeff (-f₂) χ = -PontryaginDual.fourierCoeff f₂ χ := by
    simpa using PontryaginDual.fourierCoeff_smul (-1 : ℂ) f₂ χ
  rw [sub_eq_add_neg, PontryaginDual.fourierCoeff_add hf₁ hf₂.neg χ, hneg, hfour χ,
    add_neg_cancel]

end FourierUniqueness

section HardySubspaces

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]

/-- The Hardy subspace $H^2(G) \le L^2(G, \mu_G)$, defined as the closed linear span of the
nonnegative characters $\{\chi \in \widehat{G} : 1 \le \chi\}$. -/
def hardySubmodule : Submodule ℂ (Lp ℂ 2 (TauCeti.haarProb G)) :=
  (Submodule.span ℂ {f : Lp ℂ 2 (TauCeti.haarProb G) |
    ∃ χ : PontryaginDual G, 1 ≤ χ ∧ PontryaginDual.toLp χ = f}).topologicalClosure

/-- The Hardy Hilbert space $H^2(G)$, inheriting its norm and inner product from
`Lp ℂ 2 (TauCeti.haarProb G)`. -/
abbrev HardySpace := ↥(hardySubmodule G)

/-- Definitional unfolding of `hardySubmodule`. -/
theorem hardySubmodule_def :
    hardySubmodule G = (Submodule.span ℂ {f : Lp ℂ 2 (TauCeti.haarProb G) |
      ∃ χ : PontryaginDual G, 1 ≤ χ ∧ PontryaginDual.toLp χ = f}).topologicalClosure := by rfl

/-- `hardySubmodule G` is closed in $L^2(G, \mu_G)$. -/
theorem isClosed_hardySubmodule :
    IsClosed (hardySubmodule G : Set (Lp ℂ 2 (TauCeti.haarProb G))) :=
  Submodule.isClosed_topologicalClosure _

/-- `HardySpace G` is a complete inner product space. -/
instance instCompleteSpaceHardySpace : CompleteSpace (HardySpace G) :=
  (isClosed_hardySubmodule G).completeSpace_coe

variable {G}

/-- Every character with $1 \le \chi$ lies in `hardySubmodule G`. -/
theorem toLp_mem_hardySubmodule {χ : PontryaginDual G} (hχ : 1 ≤ χ) :
    PontryaginDual.toLp χ ∈ hardySubmodule G :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ, hχ, rfl⟩)

/-- An $L^2(G, \mu_G)$ function belongs to $H^2(G)$ iff all its strictly negative Fourier
coefficients vanish. -/
theorem mem_hardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    f ∈ hardySubmodule G ↔
      ∀ χ : PontryaginDual G, χ < 1 → PontryaginDual.fourierCoeff f χ = 0 := by
  classical
  constructor
  · intro hf χ hχ
    have hle : hardySubmodule G ≤ (innerSL ℂ (PontryaginDual.toLp χ)).ker := by
      rw [hardySubmodule_def]
      refine Submodule.topologicalClosure_minimal _ ?_
        (innerSL ℂ (PontryaginDual.toLp χ)).isClosed_ker
      rw [Submodule.span_le]; rintro _ ⟨ψ, hψ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ⟪PontryaginDual.toLp χ, PontryaginDual.toLp ψ⟫_ℂ = 0
      rw [PontryaginDual.inner_toLp_eq_ite,
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt (lt_of_lt_of_le hχ hψ))]
    have hker : ⟪PontryaginDual.toLp χ, f⟫_ℂ = 0 := hle hf
    rwa [← PontryaginDual.coe_hilbertBasis χ, ← HilbertBasis.repr_apply_apply,
      PontryaginDual.hilbertBasis_repr_apply] at hker
  · intro hf
    refine (isClosed_hardySubmodule G).mem_of_tendsto (PontryaginDual.hasSum_fourierCoeff_toLp f)
      (Eventually.of_forall fun _ ↦ (hardySubmodule G).sum_mem fun χ _ ↦ ?_)
    by_cases hχ : 1 ≤ χ
    · exact (hardySubmodule G).smul_mem _ (toLp_mem_hardySubmodule hχ)
    · rw [hf χ (lt_of_not_ge hχ), zero_smul]; exact (hardySubmodule G).zero_mem

variable (G)

/-- The negative Hardy subspace $H^2_-(G) \coloneqq H^2(G)^\perp \le L^2(G, \mu_G)$. -/
def negHardySubmodule : Submodule ℂ (Lp ℂ 2 (TauCeti.haarProb G)) := (hardySubmodule G)ᗮ

/-- The negative Hardy Hilbert space $H^2_-(G)$. -/
abbrev NegHardySpace := ↥(negHardySubmodule G)

/-- Definitional unfolding of `negHardySubmodule`. -/
theorem negHardySubmodule_def : negHardySubmodule G = (hardySubmodule G)ᗮ := by rfl

/-- `negHardySubmodule G` is closed in $L^2(G, \mu_G)$. -/
theorem isClosed_negHardySubmodule :
    IsClosed (negHardySubmodule G : Set (Lp ℂ 2 (TauCeti.haarProb G))) :=
  (hardySubmodule G).isClosed_orthogonal

/-- `NegHardySpace G` is a complete inner product space. -/
instance instCompleteSpaceNegHardySpace : CompleteSpace (NegHardySpace G) :=
  (isClosed_negHardySubmodule G).completeSpace_coe

variable {G}

private lemma mem_negHardySubmodule_of_forall {f : Lp ℂ 2 (TauCeti.haarProb G)}
    (hf : ∀ χ : PontryaginDual G, 1 ≤ χ → PontryaginDual.fourierCoeff f χ = 0) :
    f ∈ negHardySubmodule G := by
  rw [negHardySubmodule_def, Submodule.mem_orthogonal]; intro x hx
  have hle : hardySubmodule G ≤ (innerSL ℂ f).ker := by
    rw [hardySubmodule_def]
    refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ f).isClosed_ker
    rw [Submodule.span_le]; rintro _ ⟨χ, hχ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ⟪f, PontryaginDual.toLp χ⟫_ℂ = 0
    rw [inner_eq_zero_symm, ← PontryaginDual.coe_hilbertBasis χ,
      ← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply, hf χ hχ]
  exact inner_eq_zero_symm.mp (hle hx)

/-- An $L^2(G, \mu_G)$ function belongs to $H^2_-(G)$ iff all its nonnegative Fourier
coefficients vanish. -/
theorem mem_negHardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    f ∈ negHardySubmodule G ↔
      ∀ χ : PontryaginDual G, 1 ≤ χ → PontryaginDual.fourierCoeff f χ = 0 := by
  refine ⟨fun hf χ hχ ↦ ?_, mem_negHardySubmodule_of_forall⟩
  rw [← PontryaginDual.hilbertBasis_repr_apply, HilbertBasis.repr_apply_apply,
    PontryaginDual.coe_hilbertBasis]
  exact (hardySubmodule G).inner_right_of_mem_orthogonal (toLp_mem_hardySubmodule hχ) hf

/-- Every strictly negative character lies in `negHardySubmodule G`. -/
theorem toLp_mem_negHardySubmodule {χ : PontryaginDual G} (hχ : χ < 1) :
    PontryaginDual.toLp χ ∈ negHardySubmodule G := by
  classical
  refine mem_negHardySubmodule_of_forall fun ψ hψ ↦ ?_
  rw [← PontryaginDual.hilbertBasis_repr_apply, HilbertBasis.repr_apply_apply,
    PontryaginDual.coe_hilbertBasis, PontryaginDual.inner_toLp_eq_ite,
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt (lt_of_lt_of_le hχ hψ))]

variable (G)

/-- The orthogonal complement $H^2_-(G)$ equals the closed span of the strictly negative
characters $\{\chi \in \widehat{G} : \chi < 1\}$. -/
theorem negHardySubmodule_eq :
    negHardySubmodule G = (Submodule.span ℂ {f : Lp ℂ 2 (TauCeti.haarProb G) |
      ∃ χ : PontryaginDual G, χ < 1 ∧ PontryaginDual.toLp χ = f}).topologicalClosure := by
  classical
  refine le_antisymm (fun f hf ↦ (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (PontryaginDual.hasSum_fourierCoeff_toLp f) (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun χ _ ↦ ?_)) ?_
  · by_cases hχ : χ < 1
    · exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨χ, hχ, rfl⟩))
    · rw [(mem_negHardySubmodule_iff f).mp hf χ (not_lt.mp hχ), zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_negHardySubmodule G)
    rw [Submodule.span_le]; rintro _ ⟨χ, hχ, rfl⟩; exact toLp_mem_negHardySubmodule hχ

end HardySubspaces

/-! ### 2. Orthonormal Bases, Projections, Shifts, and Translations -/

section BasesAndProjections

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]

section HardyBasisSec

variable [IsOrderedMonoid (PontryaginDual G)]

private def hardyMode (χ : positiveCone G) : HardySpace G :=
  ⟨PontryaginDual.toLp χ.val, toLp_mem_hardySubmodule ((mem_positiveCone_iff G _).mp χ.property)⟩

private lemma orthonormal_hardyMode : Orthonormal ℂ (hardyMode G) :=
  ((hardySubmodule G).subtypeₗᵢ.orthonormal_comp_iff).mp <| PontryaginDual.orthonormal_toLp.comp
    (Subtype.val : positiveCone G → PontryaginDual G) Subtype.val_injective

private lemma orthogonal_span_hardyMode_eq_bot :
    (Submodule.span ℂ (Set.range (hardyMode G)))ᗮ = ⊥ := by
  refine le_antisymm (fun x hx ↦ Subtype.ext ?_) bot_le
  rw [Submodule.coe_zero]; apply (PontryaginDual.hilbertBasis G).repr.injective
  rw [map_zero]; apply lp.ext; funext χ
  rw [FunLike.coe_zero, Pi.zero_apply, PontryaginDual.hilbertBasis_repr_apply]
  by_cases hχ : 1 ≤ χ
  · rw [← PontryaginDual.hilbertBasis_repr_apply, HilbertBasis.repr_apply_apply,
      PontryaginDual.coe_hilbertBasis]
    change ⟪(hardyMode G ⟨χ, hχ⟩ : Lp ℂ 2 (TauCeti.haarProb G)), x.val⟫_ℂ = 0
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨⟨χ, hχ⟩, rfl⟩)
  · exact (mem_hardySubmodule_iff x.val).mp x.property χ (lt_of_not_ge hχ)

/-- Canonical Hilbert basis of `HardySpace G` indexed by `positiveCone G`. -/
def hardyBasis : HilbertBasis (positiveCone G) ℂ (HardySpace G) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hardyMode G) (orthogonal_span_hardyMode_eq_bot G)

variable {G}

/-- Each `hardyBasis G χ` coerces to the character `PontryaginDual.toLp χ.1` in $L^2$. -/
@[simp]
theorem coe_hardyBasis (χ : positiveCone G) :
    (hardyBasis G χ : Lp ℂ 2 (TauCeti.haarProb G)) = PontryaginDual.toLp χ.val := by
  rw [hardyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

/-- Coordinates in `hardyBasis G` are the nonnegative Fourier coefficients. -/
@[simp]
theorem hardyBasis_repr (f : HardySpace G) (χ : positiveCone G) :
    (hardyBasis G).repr f χ =
      PontryaginDual.fourierCoeff (f : Lp ℂ 2 (TauCeti.haarProb G)) χ.val := by
  rw [HilbertBasis.repr_apply_apply, ← (hardySubmodule G).subtypeₗᵢ.inner_map_map]
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, coe_hardyBasis,
    ← PontryaginDual.coe_hilbertBasis χ.val, ← HilbertBasis.repr_apply_apply,
    PontryaginDual.hilbertBasis_repr_apply]

/-- Each nonnegative Fourier coefficient of `f : HardySpace G` is bounded by `‖f‖`. -/
theorem HardySpace.norm_fourierCoeff_le (f : HardySpace G) (χ : positiveCone G) :
    ‖PontryaginDual.fourierCoeff (f : Lp ℂ 2 (TauCeti.haarProb G)) χ.val‖ ≤ ‖f‖ := by
  rw [← hardyBasis_repr, ← (hardyBasis G).repr.norm_map f]
  exact lp.norm_apply_le_norm two_ne_zero _ χ

end HardyBasisSec

section
variable {G}
/-- Functions in `HardySpace G` have vanishing Fourier coefficients on `χ < 1`. -/
theorem HardySpace.fourierCoeff_eq_zero (f : HardySpace G) {χ : PontryaginDual G} (hχ : χ < 1) :
    PontryaginDual.fourierCoeff (f : Lp ℂ 2 (TauCeti.haarProb G)) χ = 0 :=
  (mem_hardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb G))).mp f.property χ hχ
end

section NegBasis

variable [IsOrderedMonoid (PontryaginDual G)]

private def negMode (ξ : {ξ : PontryaginDual G // 1 < ξ}) : NegHardySpace G :=
  ⟨PontryaginDual.toLp ξ.val⁻¹, toLp_mem_negHardySubmodule (inv_lt_one_iff_one_lt.mpr ξ.property)⟩

private lemma orthonormal_negMode : Orthonormal ℂ (negMode G) :=
  ((negHardySubmodule G).subtypeₗᵢ.orthonormal_comp_iff).mp <|
    PontryaginDual.orthonormal_toLp.comp (fun ξ : {ξ : PontryaginDual G // 1 < ξ} ↦ ξ.val⁻¹)
      fun _ _ h ↦ Subtype.ext (inv_injective h)

private lemma orthogonal_span_negMode_eq_bot :
    (Submodule.span ℂ (Set.range (negMode G)))ᗮ = ⊥ := by
  refine le_antisymm (fun x hx ↦ Subtype.ext ?_) bot_le
  rw [Submodule.coe_zero]; apply (PontryaginDual.hilbertBasis G).repr.injective
  rw [map_zero]; apply lp.ext; funext χ
  rw [FunLike.coe_zero, Pi.zero_apply, PontryaginDual.hilbertBasis_repr_apply]
  by_cases hχ : χ < 1
  · have hinv : 1 < χ⁻¹ := one_lt_inv.mpr hχ
    rw [← PontryaginDual.hilbertBasis_repr_apply, HilbertBasis.repr_apply_apply,
      PontryaginDual.coe_hilbertBasis, show PontryaginDual.toLp χ =
        (negMode G ⟨χ⁻¹, hinv⟩ : Lp ℂ 2 (TauCeti.haarProb G)) by
          change _ = PontryaginDual.toLp χ⁻¹⁻¹; rw [inv_inv]]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨⟨χ⁻¹, hinv⟩, rfl⟩)
  · exact (mem_negHardySubmodule_iff x.val).mp x.property χ (not_lt.mp hχ)

/-- Canonical Hilbert basis of `NegHardySpace G` sending `ξ` (`1 < ξ`) to `toLp ξ⁻¹`. -/
def negHardyBasis : HilbertBasis {ξ : PontryaginDual G // 1 < ξ} ℂ (NegHardySpace G) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_negMode G) (orthogonal_span_negMode_eq_bot G)

variable {G}

/-- Each `negHardyBasis G ξ` coerces to `PontryaginDual.toLp ξ.1⁻¹` in $L^2$. -/
@[simp]
theorem coe_negHardyBasis (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    (negHardyBasis G ξ : Lp ℂ 2 (TauCeti.haarProb G)) = PontryaginDual.toLp ξ.val⁻¹ := by
  rw [negHardyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

/-- Coordinates in `negHardyBasis G` are the Fourier coefficients at `ξ.1⁻¹`. -/
@[simp]
theorem negHardyBasis_repr (f : NegHardySpace G) (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    (negHardyBasis G).repr f ξ =
      PontryaginDual.fourierCoeff (f : Lp ℂ 2 (TauCeti.haarProb G)) ξ.val⁻¹ := by
  rw [HilbertBasis.repr_apply_apply, ← (negHardySubmodule G).subtypeₗᵢ.inner_map_map]
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, coe_negHardyBasis,
    ← PontryaginDual.coe_hilbertBasis ξ.val⁻¹, ← HilbertBasis.repr_apply_apply,
    PontryaginDual.hilbertBasis_repr_apply]

end NegBasis

section
variable {G}
/-- Functions in `NegHardySpace G` have vanishing Fourier coefficients on `1 ≤ χ`. -/
theorem NegHardySpace.fourierCoeff_eq_zero (f : NegHardySpace G) {χ : PontryaginDual G}
    (hχ : 1 ≤ χ) : PontryaginDual.fourierCoeff (f : Lp ℂ 2 (TauCeti.haarProb G)) χ = 0 :=
  (mem_negHardySubmodule_iff (f : Lp ℂ 2 (TauCeti.haarProb G))).mp f.property χ hχ
end

section Projections

/-- Orthogonal projection $P_+ : L^2(G, \mu_G) \to H^2(G)$. -/
def projPlus : Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] HardySpace G :=
  (hardySubmodule G).orthogonalProjectionOnto

/-- Orthogonal projection $P_- : L^2(G, \mu_G) \to H^2_-(G)$. -/
def projMinus : Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] NegHardySpace G :=
  (negHardySubmodule G).orthogonalProjectionOnto

/-- Definitional unfolding of `projPlus`. -/
theorem projPlus_def : projPlus G = (hardySubmodule G).orthogonalProjectionOnto := by rfl

/-- Definitional unfolding of `projMinus`. -/
theorem projMinus_def : projMinus G = (negHardySubmodule G).orthogonalProjectionOnto := by rfl

variable {G}

/-- `projPlus G` fixes `HardySpace G`. -/
@[simp]
theorem projPlus_mem_subspace_eq_self (f : HardySpace G) :
    projPlus G (f : Lp ℂ 2 (TauCeti.haarProb G)) = f :=
  (hardySubmodule G).orthogonalProjectionOnto_mem_subspace_eq_self f

/-- `projMinus G` fixes `NegHardySpace G`. -/
@[simp]
theorem projMinus_mem_subspace_eq_self (f : NegHardySpace G) :
    projMinus G (f : Lp ℂ 2 (TauCeti.haarProb G)) = f :=
  (negHardySubmodule G).orthogonalProjectionOnto_mem_subspace_eq_self f

/-- `projPlus G` retains nonnegative Fourier modes and annihilates strictly negative ones. -/
@[simp]
theorem fourierCoeff_coe_projPlus [IsOrderedMonoid (PontryaginDual G)]
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (χ : PontryaginDual G) [Decidable (1 ≤ χ)] :
    PontryaginDual.fourierCoeff ((projPlus G f : HardySpace G) : Lp ℂ 2 (TauCeti.haarProb G)) χ =
      if 1 ≤ χ then PontryaginDual.fourierCoeff f χ else 0 := by
  split_ifs with hχ
  · rw [← hardyBasis_repr (projPlus G f) ⟨χ, hχ⟩, projPlus_def, HilbertBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, coe_hardyBasis,
      ← PontryaginDual.coe_hilbertBasis χ, ← HilbertBasis.repr_apply_apply,
      PontryaginDual.hilbertBasis_repr_apply]
  · exact HardySpace.fourierCoeff_eq_zero (projPlus G f) (lt_of_not_ge hχ)

/-- `projMinus G` retains strictly negative Fourier modes and annihilates nonnegative ones. -/
@[simp]
theorem fourierCoeff_coe_projMinus [IsOrderedMonoid (PontryaginDual G)]
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (χ : PontryaginDual G) [Decidable (χ < 1)] :
    PontryaginDual.fourierCoeff
        ((projMinus G f : NegHardySpace G) : Lp ℂ 2 (TauCeti.haarProb G)) χ =
      if χ < 1 then PontryaginDual.fourierCoeff f χ else 0 := by
  split_ifs with hχ
  · have hrepr := negHardyBasis_repr (projMinus G f) ⟨χ⁻¹, one_lt_inv.mpr hχ⟩
    rw [inv_inv] at hrepr
    rw [← hrepr, projMinus_def, HilbertBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, coe_negHardyBasis, inv_inv,
      ← PontryaginDual.coe_hilbertBasis χ, ← HilbertBasis.repr_apply_apply,
      PontryaginDual.hilbertBasis_repr_apply]
  · exact NegHardySpace.fourierCoeff_eq_zero (projMinus G f) (not_lt.mp hχ)

/-- Orthogonal decomposition $P_+ f + P_- f = f$ in $L^2(G, \mu_G)$. -/
theorem coe_projPlus_add_coe_projMinus (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    ((projPlus G f : HardySpace G) : Lp ℂ 2 (TauCeti.haarProb G)) +
      ((projMinus G f : NegHardySpace G) : Lp ℂ 2 (TauCeti.haarProb G)) = f := by
  change ((hardySubmodule G).orthogonalProjectionOnto f : Lp ℂ 2 (TauCeti.haarProb G)) +
      (((hardySubmodule G)ᗮ).orthogonalProjectionOnto f : Lp ℂ 2 (TauCeti.haarProb G)) = f
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    (hardySubmodule G).starProjection_orthogonal_val f, add_sub_cancel]

end Projections

end BasesAndProjections

section ShiftsAndTranslations

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Continuous character $\chi \in \widehat{G}$ viewed in `Lp ℂ ∞ (TauCeti.haarProb G)`. -/
def charToLinfty (χ : PontryaginDual G) : Lp ℂ ∞ (TauCeti.haarProb G) :=
  ContinuousMap.toLp ∞ (TauCeti.haarProb G) ℂ (PontryaginDual.toContinuousMap χ)

/-- Definitional unfolding of `charToLinfty`. -/
theorem charToLinfty_def (χ : PontryaginDual G) :
    charToLinfty χ =
      ContinuousMap.toLp ∞ (TauCeti.haarProb G) ℂ (PontryaginDual.toContinuousMap χ) := by rfl

/-- Almost-everywhere representative of `charToLinfty χ`. -/
theorem coeFn_charToLinfty (χ : PontryaginDual G) :
    (charToLinfty χ : G → ℂ) =ᵐ[TauCeti.haarProb G] fun g ↦ (χ g : ℂ) :=
  (ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) (TauCeti.haarProb G)
    (PontryaginDual.toContinuousMap χ)).trans
    (Eventually.of_forall fun g ↦ PontryaginDual.toContinuousMap_apply χ g)

/-- `charToLinfty` maps the trivial character to `1`. -/
@[simp]
theorem charToLinfty_one : charToLinfty (1 : PontryaginDual G) = 1 := by
  ext; filter_upwards [coeFn_charToLinfty (1 : PontryaginDual G),
    (Lp.coeFn_one : ((1 : Lp ℂ ∞ (TauCeti.haarProb G)) : G → ℂ) =ᵐ[_] 1)]
    with g hg h1; simp [hg, h1]

/-- `charToLinfty` is multiplicative. -/
@[simp]
theorem charToLinfty_mul (χ ψ : PontryaginDual G) :
    charToLinfty (χ * ψ) = charToLinfty χ * charToLinfty ψ := by
  ext; filter_upwards [coeFn_charToLinfty (χ * ψ), Lp.coeFn_mul (charToLinfty χ)
    (charToLinfty ψ), coeFn_charToLinfty χ, coeFn_charToLinfty ψ] with g hm hlp h1 h2
  rw [hm, hlp, Pi.mul_apply, h1, h2, PontryaginDual.mul_apply, Circle.coe_mul]

/-- Star involution on `charToLinfty` corresponds to character inversion. -/
@[simp]
theorem star_charToLinfty (χ : PontryaginDual G) :
    star (charToLinfty χ) = charToLinfty χ⁻¹ := by
  ext; filter_upwards [Lp.coeFn_star (charToLinfty χ), coeFn_charToLinfty χ,
    coeFn_charToLinfty χ⁻¹] with g hs h1 h2
  rw [hs, Pi.star_apply, h1, h2, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]; rfl

/-- `charToLinfty χ` has modulus `1` almost everywhere. -/
theorem norm_charToLinfty_apply_ae (χ : PontryaginDual G) :
    ∀ᵐ g ∂TauCeti.haarProb G, ‖charToLinfty χ g‖ = 1 :=
  (coeFn_charToLinfty χ).mono fun _ hg ↦ by rw [hg, Circle.norm_coe]

/-- Bilateral shift on $L^2(G, \mu_G)$ given by multiplication by `charToLinfty χ`. -/
def bilateralShift (χ : PontryaginDual G) :
    Lp ℂ 2 (TauCeti.haarProb G) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  Lp.multiplicationOperator (charToLinfty χ)

/-- Definitional unfolding of `bilateralShift`. -/
theorem bilateralShift_def (χ : PontryaginDual G) :
    bilateralShift χ = Lp.multiplicationOperator (charToLinfty χ) := by rfl

/-- Action of `bilateralShift χ` as $L^\infty \cdot L^2$ scalar multiplication. -/
theorem bilateralShift_apply (χ : PontryaginDual G) (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    bilateralShift χ f = charToLinfty χ • f := by
  rw [bilateralShift_def, Lp.multiplicationOperator_apply]

/-- Almost-everywhere representative of `bilateralShift χ f`. -/
theorem coeFn_bilateralShift (χ : PontryaginDual G) (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    (bilateralShift χ f : G → ℂ) =ᵐ[TauCeti.haarProb G] fun g ↦ (χ g : ℂ) * f g := by
  filter_upwards [Lp.multiplicationOperator_ae (charToLinfty χ) f,
    coeFn_charToLinfty χ] with g hm hc; rw [bilateralShift_def, hm, hc, smul_eq_mul]

/-- `bilateralShift χ` maps `toLp ψ` to `toLp (χ * ψ)`. -/
@[simp]
theorem bilateralShift_toLp (χ ψ : PontryaginDual G) :
    bilateralShift χ (PontryaginDual.toLp ψ) = PontryaginDual.toLp (χ * ψ) := by
  apply Lp.ext; filter_upwards [coeFn_bilateralShift χ (PontryaginDual.toLp ψ),
    PontryaginDual.coeFn_toLp ψ, PontryaginDual.coeFn_toLp (χ * ψ)] with g h1 h2 h3
  rw [h1, h2, h3, PontryaginDual.mul_apply, Circle.coe_mul]

/-- Every bilateral shift is an isometry on $L^2(G, \mu_G)$. -/
theorem isometry_bilateralShift (χ : PontryaginDual G) :
    Isometry (bilateralShift (G := G) χ) :=
  AddMonoidHomClass.isometry_of_norm _ fun f ↦
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (norm_charToLinfty_apply_ae χ) f

/-- `bilateralShift 1` is the identity operator. -/
@[simp]
theorem bilateralShift_one :
    bilateralShift (G := G) 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (TauCeti.haarProb G)) := by
  ext f; filter_upwards [coeFn_bilateralShift (1 : PontryaginDual G) f] with g hg; simp [hg]

/-- Composition of bilateral shifts multiplies the characters. -/
@[simp]
theorem bilateralShift_comp (χ ψ : PontryaginDual G) :
    bilateralShift (G := G) χ ∘L bilateralShift ψ = bilateralShift (χ * ψ) := by
  rw [bilateralShift_def, bilateralShift_def, bilateralShift_def,
    Lp.multiplicationOperator_comp_multiplicationOperator, charToLinfty_mul]

/-- The adjoint of `bilateralShift χ` is `bilateralShift χ⁻¹`. -/
@[simp]
theorem adjoint_bilateralShift (χ : PontryaginDual G) :
    ContinuousLinearMap.adjoint (bilateralShift (G := G) χ) = bilateralShift χ⁻¹ := by
  rw [bilateralShift_def, bilateralShift_def, Lp.adjoint_multiplicationOperator,
    star_charToLinfty]

/-- Fourier coefficients of `bilateralShift χ f` shift by `χ⁻¹`. -/
@[simp]
theorem fourierCoeff_bilateralShift (χ : PontryaginDual G)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (ψ : PontryaginDual G) :
    PontryaginDual.fourierCoeff (bilateralShift χ f : G → ℂ) ψ =
      PontryaginDual.fourierCoeff f (χ⁻¹ * ψ) := by
  rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
  refine integral_congr_ae ?_; filter_upwards [coeFn_bilateralShift χ f] with g hg
  rw [hg, PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul,
    Circle.coe_inv_eq_conj, ← Complex.star_def, star_mul, star_star]; ring

section PositiveShifts

variable [LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)]

private lemma bilateralShift_mem_hardySubmodule (χ : positiveCone G)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : f ∈ hardySubmodule G) :
    bilateralShift χ.val f ∈ hardySubmodule G := by
  rw [mem_hardySubmodule_iff] at hf ⊢; intro ψ hψ; rw [fourierCoeff_bilateralShift]
  exact hf _ (lt_of_le_of_lt ((mul_le_mul_left (inv_le_one_of_one_le
    ((mem_positiveCone_iff G _).mp χ.property)) ψ).trans_eq (one_mul ψ)) hψ)

private lemma bilateralShift_inv_mem_negHardySubmodule (χ : positiveCone G)
    {f : Lp ℂ 2 (TauCeti.haarProb G)} (hf : f ∈ negHardySubmodule G) :
    bilateralShift χ.val⁻¹ f ∈ negHardySubmodule G := by
  rw [mem_negHardySubmodule_iff] at hf ⊢; intro ψ hψ; rw [fourierCoeff_bilateralShift, inv_inv]
  exact hf _ (one_le_mul ((mem_positiveCone_iff G _).mp χ.property) hψ)

/-- The unilateral forward shift $S_\chi : H^2(G) \to H^2(G)$ for $\chi \ge 1$. -/
def posShift (χ : positiveCone G) : HardySpace G →L[ℂ] HardySpace G :=
  (bilateralShift χ.val).restrict fun _ hf ↦ bilateralShift_mem_hardySubmodule χ hf

/-- The conjugate shift $S_{\overline{\chi}} : H^2_-(G) \to H^2_-(G)$ for $\chi \ge 1$. -/
def negShift (χ : positiveCone G) : NegHardySpace G →L[ℂ] NegHardySpace G :=
  (bilateralShift χ.val⁻¹).restrict fun _ hf ↦ bilateralShift_inv_mem_negHardySubmodule χ hf

/-- `posShift χ f` acts in $L^2$ as `bilateralShift χ.1 f`. -/
@[simp]
theorem coe_posShift_apply (χ : positiveCone G) (f : HardySpace G) :
    (posShift χ f : Lp ℂ 2 (TauCeti.haarProb G)) = bilateralShift χ.val f := by rfl

/-- `negShift χ f` acts in $L^2$ as `bilateralShift χ.1⁻¹ f`. -/
@[simp]
theorem coe_negShift_apply (χ : positiveCone G) (f : NegHardySpace G) :
    (negShift χ f : Lp ℂ 2 (TauCeti.haarProb G)) = bilateralShift χ.val⁻¹ f := by rfl

/-- Every positive shift `posShift χ` is an isometry on `HardySpace G`. -/
theorem isometry_posShift (χ : positiveCone G) : Isometry (posShift χ) :=
  AddMonoidHomClass.isometry_of_norm _ fun f ↦
    (isometry_bilateralShift χ.val).norm_map_of_map_zero (map_zero _) f.val

/-- Every negative shift `negShift χ` is an isometry on `NegHardySpace G`. -/
theorem isometry_negShift (χ : positiveCone G) : Isometry (negShift χ) :=
  AddMonoidHomClass.isometry_of_norm _ fun f ↦
    (isometry_bilateralShift χ.val⁻¹).norm_map_of_map_zero (map_zero _) f.val

/-- `posShift χ` sends `hardyBasis G ψ` to `hardyBasis G (χ * ψ)`. -/
@[simp]
theorem posShift_hardyBasis (χ ψ : positiveCone G) :
    posShift χ (hardyBasis G ψ) = hardyBasis G (χ * ψ) := by
  apply Subtype.ext; rw [coe_posShift_apply, coe_hardyBasis, coe_hardyBasis, bilateralShift_toLp]
  rfl

/-- `negShift χ` sends `negHardyBasis G ξ` to `negHardyBasis G ⟨χ.1 * ξ.1, ...⟩`. -/
@[simp]
theorem negShift_negHardyBasis (χ : positiveCone G) (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    negShift χ (negHardyBasis G ξ) = negHardyBasis G ⟨χ.val * ξ.val,
      lt_of_lt_of_le ξ.property (le_mul_of_one_le_left'
          ((mem_positiveCone_iff G _).mp χ.property))⟩ := by
  apply Subtype.ext; rw [coe_negShift_apply, coe_negHardyBasis, coe_negHardyBasis,
    bilateralShift_toLp, mul_inv_rev, mul_comm ξ.val⁻¹ χ.val⁻¹]

/-- The adjoint of `posShift χ` is the compression $P_+ \circ \mathcal{S}_{\chi^{-1}}|_{H^2}$. -/
theorem adjoint_posShift (χ : positiveCone G) :
    ContinuousLinearMap.adjoint (posShift χ) =
      projPlus G ∘L bilateralShift χ.val⁻¹ ∘L (hardySubmodule G).subtypeL := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    projPlus_def, ← inner_conj_symm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_conj_symm, Submodule.coe_inner, coe_posShift_apply, ← adjoint_bilateralShift χ.val,
    ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint of `negShift χ` is the compression $P_- \circ \mathcal{S}_\chi|_{H^2_-}$. -/
theorem adjoint_negShift (χ : positiveCone G) :
    ContinuousLinearMap.adjoint (negShift χ) =
      projMinus G ∘L bilateralShift χ.val ∘L (negHardySubmodule G).subtypeL := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    projMinus_def, ← inner_conj_symm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_conj_symm, Submodule.coe_inner, coe_negShift_apply, ← inv_inv χ.val,
    ← adjoint_bilateralShift χ.val⁻¹, inv_inv, ContinuousLinearMap.adjoint_inner_left]

end PositiveShifts

section Translations

variable (G)

/-- Left translation $f \mapsto f(g \cdot -)$ as a linear isometric equivalence of
$L^2(G, \mu_G)$. -/
def translateLpG (g : G) : Lp ℂ 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_mul_left (TauCeti.haarProb G) g)
    (measurePreserving_mul_left (TauCeti.haarProb G) g⁻¹) (Eventually.of_forall fun x ↦ by simp)

/-- Definitional unfolding of `translateLpG`. -/
theorem translateLpG_def (g : G) :
    translateLpG G g = Lp.compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_mul_left (TauCeti.haarProb G) g)
      (measurePreserving_mul_left (TauCeti.haarProb G) g⁻¹)
      (Eventually.of_forall fun x ↦ by simp) := by rfl

variable {G}

/-- Almost-everywhere representative of `translateLpG G g f`. -/
theorem coeFn_translateLpG (g : G) (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    (translateLpG G g f : G → ℂ) =ᵐ[TauCeti.haarProb G] fun x ↦ f (g * x) := by
  rw [translateLpG_def]; exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ f

/-- `translateLpG G g` acts on a character `toLp χ` by multiplication by `(χ g : ℂ)`. -/
@[simp]
theorem translateLpG_toLp (g : G) (χ : PontryaginDual G) :
    translateLpG G g (PontryaginDual.toLp χ) = (χ g : ℂ) • PontryaginDual.toLp χ := by
  apply Lp.ext
  have hcomp : (fun x : G ↦ (PontryaginDual.toLp χ : G → ℂ) (g * x)) =ᵐ[TauCeti.haarProb G]
      fun x ↦ (χ (g * x) : ℂ) :=
    (measurePreserving_mul_left (TauCeti.haarProb G) g).quasiMeasurePreserving.ae_eq_comp
      (PontryaginDual.coeFn_toLp χ)
  filter_upwards [coeFn_translateLpG g (PontryaginDual.toLp χ), hcomp,
    Lp.coeFn_smul (χ g : ℂ) (PontryaginDual.toLp χ), PontryaginDual.coeFn_toLp χ] with
    x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
  exact (congrArg (fun z : Circle ↦ (z : ℂ)) (map_mul χ g x)).trans (Circle.coe_mul _ _)

/-- Left translation multiplies Fourier coefficients by `(χ g : ℂ)`. -/
@[simp]
theorem fourierCoeff_translateLpG (g : G) (f : Lp ℂ 2 (TauCeti.haarProb G))
    (χ : PontryaginDual G) :
    PontryaginDual.fourierCoeff (translateLpG G g f : G → ℂ) χ =
      (χ g : ℂ) * PontryaginDual.fourierCoeff f χ := by
  rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
  have h1 : ∫ x : G, star (χ x : ℂ) * (translateLpG G g f : G → ℂ) x ∂TauCeti.haarProb G =
      ∫ x : G, star (χ x : ℂ) * f (g * x) ∂TauCeti.haarProb G :=
    integral_congr_ae ((coeFn_translateLpG g f).mono fun x hx ↦ by dsimp only; congr 1)
  have hunit : (χ g : ℂ) * star (χ g : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  have h2 : (fun x : G ↦ star (χ x : ℂ) * f (g * x)) =
      fun x : G ↦ (χ g : ℂ) * (star (χ (g * x) : ℂ) * f (g * x)) := funext fun x ↦ by
    calc star (χ x : ℂ) * f (g * x)
        = (χ g : ℂ) * star (χ g : ℂ) * star (χ x : ℂ) * f (g * x) := by rw [hunit, one_mul]
      _ = (χ g : ℂ) * (star (χ (g * x) : ℂ) * f (g * x)) := by
          rw [map_mul, Circle.coe_mul, star_mul]; ring
  rw [h1, h2, integral_const_mul,
    integral_mul_left_eq_self (μ := TauCeti.haarProb G) (fun y : G ↦ star (χ y : ℂ) * f y) g]

section HardyTranslations

variable [LinearOrder (PontryaginDual G)]

private lemma translateLpG_mem_hardySubmodule (g : G) {f : Lp ℂ 2 (TauCeti.haarProb G)}
    (hf : f ∈ hardySubmodule G) : translateLpG G g f ∈ hardySubmodule G := by
  rw [mem_hardySubmodule_iff] at hf ⊢; intro χ hχ
  rw [fourierCoeff_translateLpG, hf χ hχ, mul_zero]

private lemma translateLpG_symm_mem_hardySubmodule (g : G) {f : Lp ℂ 2 (TauCeti.haarProb G)}
    (hf : f ∈ hardySubmodule G) : (translateLpG G g).symm f ∈ hardySubmodule G := by
  rw [mem_hardySubmodule_iff] at hf ⊢; intro χ hχ
  have heq : (translateLpG G g).symm f = translateLpG G g⁻¹ f := by
    apply Lp.ext; rw [translateLpG_def]
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ f,
      coeFn_translateLpG g⁻¹ f] with x h1 h2; exact h1.trans h2.symm
  rw [heq, fourierCoeff_translateLpG, hf χ hχ, mul_zero]

variable (G)

/-- Left translation by $g \in G$ restricted to a linear isometric equivalence of
`HardySpace G`. -/
def translateHardy (g : G) : HardySpace G ≃ₗᵢ[ℂ] HardySpace G where
  toFun f := ⟨translateLpG G g f.val, translateLpG_mem_hardySubmodule g f.property⟩
  invFun f := ⟨(translateLpG G g).symm f.val, translateLpG_symm_mem_hardySubmodule g f.property⟩
  left_inv f := Subtype.ext ((translateLpG G g).left_inv f.val)
  right_inv f := Subtype.ext ((translateLpG G g).right_inv f.val)
  map_add' f₁ f₂ := Subtype.ext ((translateLpG G g).map_add f₁.val f₂.val)
  map_smul' c f := Subtype.ext ((translateLpG G g).map_smul c f.val)
  norm_map' f := (translateLpG G g).norm_map f.val

variable {G}

/-- `translateHardy G g` coerces to `translateLpG G g` in $L^2$. -/
@[simp]
theorem coe_translateHardy_apply (g : G) (f : HardySpace G) :
    (translateHardy G g f : Lp ℂ 2 (TauCeti.haarProb G)) = translateLpG G g f.val := by rfl

/-- `hardyBasis G χ` is an eigenvector of `translateHardy G g` with eigenvalue `(χ.1 g : ℂ)`. -/
@[simp]
theorem translateHardy_hardyBasis [IsOrderedMonoid (PontryaginDual G)] (g : G)
    (χ : positiveCone G) :
    translateHardy G g (hardyBasis G χ) = (χ.val g : ℂ) • hardyBasis G χ := by
  apply Subtype.ext; rw [coe_translateHardy_apply, coe_hardyBasis, translateLpG_toLp,
    Submodule.coe_smul_of_tower, coe_hardyBasis]

/-- Translation equivariance with the positive shift:
$T_g \circ S_\chi = \chi(g)\, S_\chi \circ T_g$ on $H^2(G)$. -/
theorem translateHardy_comp_posShift [IsOrderedMonoid (PontryaginDual G)]
    (g : G) (χ : positiveCone G) :
    (translateHardy G g).toLinearIsometry.toContinuousLinearMap ∘L posShift χ =
      (χ.val g : ℂ) • (posShift χ ∘L
        (translateHardy G g).toLinearIsometry.toContinuousLinearMap) := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext (Lp.ext ?_)
  have h1 : (translateLpG G g (bilateralShift χ.val f.val) : G → ℂ) =ᵐ[TauCeti.haarProb G]
      fun x ↦ (χ.val (g * x) : ℂ) * f.val (g * x) := (coeFn_translateLpG g _).trans
    ((measurePreserving_mul_left (TauCeti.haarProb G) g).quasiMeasurePreserving.ae_eq_comp
      (coeFn_bilateralShift χ.val f.val))
  filter_upwards [h1, Lp.coeFn_smul (χ.val g : ℂ) (bilateralShift χ.val (translateLpG G g f.val)),
    coeFn_bilateralShift χ.val (translateLpG G g f.val), coeFn_translateLpG g f.val] with
    x hx1 hsm hb ht
  change (translateLpG G g (bilateralShift χ.val f.val) : G → ℂ) x =
    (((χ.val g : ℂ) • bilateralShift χ.val (translateLpG G g f.val) :
      Lp ℂ 2 (TauCeti.haarProb G)) : G → ℂ) x
  rw [hx1, hsm, Pi.smul_apply, smul_eq_mul, hb, ht, map_mul, Circle.coe_mul, mul_assoc]

end HardyTranslations

end Translations

end ShiftsAndTranslations

/-! ### 3. $H^\infty(G)$ and Helson–Lowdenslager Bounded Outer Factorization -/

section HInfty

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma fourierCoeff_congr_ae {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[TauCeti.haarProb G] f₂)
    (χ : PontryaginDual G) :
    PontryaginDual.fourierCoeff f₁ χ = PontryaginDual.fourierCoeff f₂ χ := by
  rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
  exact integral_congr_ae (h.mono fun g hg ↦ by dsimp only; congr 1)

section Helpers

variable (G)

private def fourierCoeffLpInfty (χ : PontryaginDual G) :
    Lp ℂ ∞ (TauCeti.haarProb G) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ PontryaginDual.fourierCoeff (φ : G → ℂ) χ
      map_add' := fun φ₁ φ₂ ↦ by
        rw [fourierCoeff_congr_ae (Lp.coeFn_add φ₁ φ₂) χ]
        exact PontryaginDual.fourierCoeff_add ((Lp.memLp φ₁).integrable le_top)
          ((Lp.memLp φ₂).integrable le_top) χ
      map_smul' := fun c φ ↦ by
        rw [fourierCoeff_congr_ae (Lp.coeFn_smul c φ) χ, RingHom.id_apply]
        exact PontryaginDual.fourierCoeff_smul c (φ : G → ℂ) χ }
    1 fun φ ↦ by
      change ‖PontryaginDual.fourierCoeff (φ : G → ℂ) χ‖ ≤ 1 * ‖φ‖
      rw [one_mul, PontryaginDual.fourierCoeff_def]
      refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖φ‖)
        ((Lp.ae_norm_le_norm_top φ).mono fun g hg ↦ by
          simpa [norm_mul, norm_star, Circle.norm_coe] using hg)).trans_eq (by simp)

private lemma fourierCoeffLpInfty_apply (χ : PontryaginDual G) (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    fourierCoeffLpInfty G χ φ = PontryaginDual.fourierCoeff (φ : G → ℂ) χ := by rfl

private def toLp2OfInfty (φ : Lp ℂ ∞ (TauCeti.haarProb G)) : Lp ℂ 2 (TauCeti.haarProb G) :=
  ((Lp.memLp φ).mono_exponent le_top).toLp (φ : G → ℂ)

private lemma coeFn_toLp2OfInfty (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    (toLp2OfInfty G φ : G → ℂ) =ᵐ[TauCeti.haarProb G] φ :=
  MemLp.coeFn_toLp ((Lp.memLp φ).mono_exponent le_top)

end Helpers

section HInftySubmodule

variable (G) [LinearOrder (PontryaginDual G)]

/-- The bounded Hardy submodule $H^\infty(G) \le L^\infty(G, \mu_G)$, consisting of essentially
bounded functions whose strictly negative Fourier coefficients vanish. -/
def hInftySubmodule : Submodule ℂ (Lp ℂ ∞ (TauCeti.haarProb G)) where
  carrier := {φ : Lp ℂ ∞ (TauCeti.haarProb G) |
    ∀ χ : PontryaginDual G, χ < 1 → PontryaginDual.fourierCoeff (φ : G → ℂ) χ = 0}
  zero_mem' χ _ := by
    rw [fourierCoeff_congr_ae (Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := TauCeti.haarProb G)) χ,
      PontryaginDual.fourierCoeff_zero]
  add_mem' {φ₁ φ₂} h₁ h₂ χ hχ := by
    rw [← fourierCoeffLpInfty_apply G χ, map_add, fourierCoeffLpInfty_apply,
      fourierCoeffLpInfty_apply, h₁ χ hχ, h₂ χ hχ, add_zero]
  smul_mem' c {φ} hφ χ hχ := by
    rw [← fourierCoeffLpInfty_apply G χ, map_smul, smul_eq_mul, fourierCoeffLpInfty_apply,
      hφ χ hχ, mul_zero]

/-- Carrier characterization of `hInftySubmodule`. -/
theorem hInftySubmodule_def :
    (hInftySubmodule G : Set (Lp ℂ ∞ (TauCeti.haarProb G))) =
      {φ : Lp ℂ ∞ (TauCeti.haarProb G) |
        ∀ χ : PontryaginDual G, χ < 1 → PontryaginDual.fourierCoeff (φ : G → ℂ) χ = 0} := by
  rfl

variable {G}

/-- An $L^\infty(G, \mu_G)$ function belongs to `hInftySubmodule G` iff its strictly negative
Fourier coefficients vanish. -/
theorem mem_hInftySubmodule_iff (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    φ ∈ hInftySubmodule G ↔
      ∀ χ : PontryaginDual G, χ < 1 → PontryaginDual.fourierCoeff (φ : G → ℂ) χ = 0 := by rfl

variable (G)

/-- `hInftySubmodule G` is closed in $L^\infty(G, \mu_G)$. -/
theorem isClosed_hInftySubmodule :
    IsClosed (hInftySubmodule G : Set (Lp ℂ ∞ (TauCeti.haarProb G))) := by
  have heq : (hInftySubmodule G : Set (Lp ℂ ∞ (TauCeti.haarProb G))) =
      ⋂ χ : {χ : PontryaginDual G // χ < 1}, (fourierCoeffLpInfty G χ.val).ker := by
    ext φ; simp [mem_hInftySubmodule_iff, fourierCoeffLpInfty_apply]
  rw [heq]; exact isClosed_iInter fun χ ↦ (fourierCoeffLpInfty G χ.val).isClosed_ker

private lemma toLp2OfInfty_mem_hardy {φ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hφ : φ ∈ hInftySubmodule G) : toLp2OfInfty G φ ∈ hardySubmodule G := by
  rw [mem_hardySubmodule_iff]; intro χ hχ
  rw [fourierCoeff_congr_ae (coeFn_toLp2OfInfty G φ) χ]
  exact (mem_hInftySubmodule_iff φ).mp hφ χ hχ

private lemma algebraMap_mem_hInftySubmodule (c : ℂ) :
    algebraMap ℂ (Lp ℂ ∞ (TauCeti.haarProb G)) c ∈ hInftySubmodule G := fun χ hχ ↦ by
  rw [fourierCoeff_congr_ae (Lp.coeFn_algebraMap (R := ℂ) c) χ,
    show (fun _ : G ↦ algebraMap ℂ ℂ c) =
      c • (PontryaginDual.toContinuousMap (1 : PontryaginDual G) : G → ℂ) by ext; simp,
    PontryaginDual.fourierCoeff_smul, PontryaginDual.fourierCoeff_toContinuousMap,
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hχ), mul_zero]

section HInftyAlgebra

variable [IsOrderedMonoid (PontryaginDual G)]

private lemma mul_mem_hInftySubmodule {φ ψ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hφ : φ ∈ hInftySubmodule G) (hψ : ψ ∈ hInftySubmodule G) :
    φ * ψ ∈ hInftySubmodule G := by
  have hle : hardySubmodule G ≤
      (hardySubmodule G).comap (Lp.multiplicationOperator φ).toLinearMap := by
    conv_lhs => rw [hardySubmodule_def]
    refine Submodule.topologicalClosure_minimal _ ?_
      ((isClosed_hardySubmodule G).preimage (Lp.multiplicationOperator φ).continuous)
    rw [Submodule.span_le]; rintro _ ⟨ξ, hξ, rfl⟩
    change Lp.multiplicationOperator φ (PontryaginDual.toLp ξ) ∈ hardySubmodule G
    rw [mem_hardySubmodule_iff]; intro χ hχ
    have hlt : χ * ξ⁻¹ < 1 :=
      ((mul_le_mul_right (inv_le_one_of_one_le hξ) χ).trans_eq (mul_one χ)).trans_lt hχ
    have hint : PontryaginDual.fourierCoeff
        (Lp.multiplicationOperator φ (PontryaginDual.toLp ξ) : G → ℂ) χ =
        PontryaginDual.fourierCoeff (φ : G → ℂ) (χ * ξ⁻¹) := by
      rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.multiplicationOperator_ae φ (PontryaginDual.toLp ξ),
        PontryaginDual.coeFn_toLp ξ] with g hm hx
      rw [hm, smul_eq_mul, hx, PontryaginDual.mul_apply, PontryaginDual.inv_apply,
        Circle.coe_mul, Circle.coe_inv_eq_conj, ← Complex.star_def, star_mul, star_star]; ring
    rw [hint]; exact (mem_hInftySubmodule_iff φ).mp hφ (χ * ξ⁻¹) hlt
  have hprod := hle (toLp2OfInfty_mem_hardy G hψ)
  rw [mem_hInftySubmodule_iff]; intro χ hχ
  have hae : ((φ * ψ : Lp ℂ ∞ (TauCeti.haarProb G)) : G → ℂ) =ᵐ[TauCeti.haarProb G]
      (Lp.multiplicationOperator φ (toLp2OfInfty G ψ) : G → ℂ) := by
    filter_upwards [Lp.coeFn_mul φ ψ, Lp.multiplicationOperator_ae φ (toLp2OfInfty G ψ),
      coeFn_toLp2OfInfty G ψ] with g h1 h2 h3; rw [h1, Pi.mul_apply, h2, smul_eq_mul, h3]
  rw [fourierCoeff_congr_ae hae χ]; exact (mem_hardySubmodule_iff _).mp hprod χ hχ

/-- The bounded Hardy subalgebra $H^\infty(G) \le L^\infty(G, \mu_G)$. -/
def hInftySubalgebra : Subalgebra ℂ (Lp ℂ ∞ (TauCeti.haarProb G)) :=
  { (hInftySubmodule G : Submodule ℂ (Lp ℂ ∞ (TauCeti.haarProb G))) with
    one_mem' := by
      change (1 : Lp ℂ ∞ (TauCeti.haarProb G)) ∈ hInftySubmodule G
      rw [← map_one (algebraMap ℂ (Lp ℂ ∞ (TauCeti.haarProb G)))]
      exact algebraMap_mem_hInftySubmodule G 1
    mul_mem' := fun ha hb ↦ mul_mem_hInftySubmodule G ha hb
    algebraMap_mem' := algebraMap_mem_hInftySubmodule G }

/-- Carrier characterization of `hInftySubalgebra`. -/
theorem hInftySubalgebra_def :
    (hInftySubalgebra G : Set (Lp ℂ ∞ (TauCeti.haarProb G))) = hInftySubmodule G := by rfl

/-- The underlying submodule of `hInftySubalgebra G` is `hInftySubmodule G`. -/
theorem toSubmodule_hInftySubalgebra :
    (hInftySubalgebra G).toSubmodule = hInftySubmodule G := by rfl

variable {G}

/-- Membership in `hInftySubalgebra G`. -/
@[simp] theorem mem_hInftySubalgebra_iff (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    φ ∈ hInftySubalgebra G ↔ φ ∈ hInftySubmodule G := by rfl

end HInftyAlgebra

end HInftySubmodule

section HelsonLowdenslager

variable [LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)]

/-- **Helson–Lowdenslager bounded outer factorization**: for any essentially bounded weight
$w : G \to \mathbb{R}$ satisfying $0 < \varepsilon \le w \le M$ almost everywhere with respect
to `TauCeti.haarProb G`, there exist $\Phi, \Psi \in H^\infty(G)$ such that $\Phi \Psi = 1$,
$\|\Phi\|^2 w = 1$ a.e., and $\|\Psi\|^2 = w$ a.e. -/
theorem exists_hInfty_factorization_of_bounds {w : G → ℝ} {ε M : ℝ}
    (hw : AEMeasurable w (TauCeti.haarProb G)) (hε : 0 < ε)
    (hw_bd : ∀ᵐ g ∂TauCeti.haarProb G, ε ≤ w g ∧ w g ≤ M) :
    ∃ Φ Ψ : Lp ℂ ∞ (TauCeti.haarProb G),
      Φ ∈ hInftySubmodule G ∧ Ψ ∈ hInftySubmodule G ∧ Φ * Ψ = 1 ∧
      (∀ᵐ g ∂TauCeti.haarProb G, ‖Φ g‖ ^ 2 * w g = 1) ∧
      (∀ᵐ g ∂TauCeti.haarProb G, ‖Ψ g‖ ^ 2 = w g) := by
  let μ := TauCeti.haarProb G
  obtain ⟨_, hg₀ε, hg₀M⟩ := hw_bd.exists
  have hεM : ε ≤ M := hg₀ε.trans hg₀M; have hM : 0 < M := hε.trans_le hεM
  let w₀ : G → ℝ := fun g ↦ max ε (min M (hw.mk w g))
  have hw₀_meas : Measurable w₀ := measurable_const.max (measurable_const.min hw.measurable_mk)
  have hw₀_ge (g : G) : ε ≤ w₀ g := le_max_left _ _
  have hw₀_le (g : G) : w₀ g ≤ M := max_le hεM (min_le_left _ _)
  have hw₀_pos (g : G) : 0 < w₀ g := hε.trans_le (hw₀_ge g)
  have hw₀_ae : w₀ =ᵐ[μ] w := hw_bd.mp (hw.ae_eq_mk.mono fun g hmk ⟨hge, hle⟩ ↦ by
    rw [hmk] at hge hle; dsimp [w₀]; rw [min_eq_right hle, max_eq_right hge, ← hmk])
  let wNN : G → ℝ≥0 := fun g ↦ ⟨w₀ g, (hw₀_pos g).le⟩
  have hwNN_meas : Measurable wNN := hw₀_meas.nnreal_mk
  let μw : Measure G := μ.withDensity (fun g ↦ (wNN g : ℝ≥0∞))
  have hμw_fin : IsFiniteMeasure μw := isFiniteMeasure_withDensity <| by
    have hle : (∫⁻ g : G, (wNN g : ℝ≥0∞) ∂μ) ≤ ∫⁻ _ : G, ENNReal.ofReal M ∂μ :=
      lintegral_mono fun g ↦ by
        rw [ENNReal.ofReal_eq_coe_nnreal hM.le]; exact ENNReal.coe_le_coe.mpr (hw₀_le g)
    rw [lintegral_const, measure_univ, mul_one] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hac₂ : μ ≪ μw := withDensity_absolutelyContinuous'
    hwNN_meas.coe_nnreal_ennreal.aemeasurable (Eventually.of_forall fun g ↦
      ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp (hw₀_pos g).ne'))
  let e_w : PontryaginDual G → Lp ℂ 2 μw :=
    fun χ ↦ ContinuousMap.toLp 2 μw ℂ (PontryaginDual.toContinuousMap χ)
  have he_w_ae (χ : PontryaginDual G) : (e_w χ : G → ℂ) =ᵐ[μw] fun g ↦ (χ g : ℂ) :=
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μw _).trans
      (Eventually.of_forall fun g ↦ PontryaginDual.toContinuousMap_apply χ g)
  let χ_w (χ : PontryaginDual G) : Lp ℂ ∞ μw :=
    ContinuousMap.toLp ∞ μw ℂ (PontryaginDual.toContinuousMap χ)
  let S_w : PontryaginDual G → Lp ℂ 2 μw →L[ℂ] Lp ℂ 2 μw :=
    fun χ ↦ Lp.multiplicationOperator (χ_w χ)
  have hSw_apply (χ ψ : PontryaginDual G) : S_w χ (e_w ψ) = e_w (χ * ψ) := by
    apply Lp.ext; filter_upwards [Lp.multiplicationOperator_ae (χ_w χ) (e_w ψ),
      ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) μw _,
      he_w_ae ψ, he_w_ae (χ * ψ)] with g hm hc hp hcp
    rw [hm, smul_eq_mul, hc, PontryaginDual.toContinuousMap_apply, hp, hcp,
      PontryaginDual.mul_apply, Circle.coe_mul]
  have hinv_le (g : G) {r : ℝ} (hr : 0 ≤ r) : r ≤ ε⁻¹ * (w₀ g * r) := by
    simpa [← mul_assoc, inv_mul_cancel₀ hε.ne'] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw₀_ge g) hr) (inv_nonneg.mpr hε.le)
  have hu_wmul (u : Lp ℂ 2 μw) : Integrable (fun g ↦ w₀ g • (u : G → ℂ) g) μ :=
    (integrable_withDensity_iff_integrable_coe_smul hwNN_meas).mp
      ((Lp.memLp u).integrable one_le_two)
  have hu_int (u : Lp ℂ 2 μw) : Integrable (u : G → ℂ) μ :=
    (hu_wmul u).norm.const_mul ε⁻¹ |>.mono' ((Lp.aestronglyMeasurable u).mono_ac hac₂)
      (Eventually.of_forall fun g ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw₀_pos g).le]; exact hinv_le g (norm_nonneg _))
  have hu_sq_wmul (u : Lp ℂ 2 μw) : Integrable (fun g ↦ w₀ g * ‖(u : G → ℂ) g‖ ^ 2) μ :=
    (integrable_withDensity_iff_integrable_coe_smul hwNN_meas).mp (Lp.memLp u).norm.integrable_sq
  let φ_w : PontryaginDual G → Lp ℂ 2 μw →L[ℂ] ℂ := fun χ ↦
    LinearMap.mkContinuous
      { toFun := fun u ↦ PontryaginDual.fourierCoeff (u : G → ℂ) χ
        map_add' := fun u₁ u₂ ↦ by
          rw [fourierCoeff_congr_ae (hac₂.ae_eq (Lp.coeFn_add u₁ u₂)) χ]
          exact PontryaginDual.fourierCoeff_add (hu_int u₁) (hu_int u₂) χ
        map_smul' := fun c u ↦ by
          rw [fourierCoeff_congr_ae (hac₂.ae_eq (Lp.coeFn_smul c u)) χ, RingHom.id_apply]
          exact PontryaginDual.fourierCoeff_smul c (u : G → ℂ) χ }
      (ε⁻¹ * (μw Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) fun u ↦ by
        have hint_w : Integrable (fun g : G ↦ ε⁻¹ * (w₀ g * ‖(u : G → ℂ) g‖)) μ :=
          ((hu_wmul u).norm.const_mul ε⁻¹).congr (Eventually.of_forall fun g ↦ by
            simp [Real.norm_of_nonneg (hw₀_pos g).le])
        change ‖PontryaginDual.fourierCoeff (u : G → ℂ) χ‖ ≤ _
        calc ‖PontryaginDual.fourierCoeff (u : G → ℂ) χ‖
            ≤ ∫ g : G, ‖(u : G → ℂ) g‖ ∂μ := by
              rw [PontryaginDual.fourierCoeff_def]
              exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
                (Eventually.of_forall fun g ↦ by simp [Circle.norm_coe]))
          _ ≤ ∫ g : G, ε⁻¹ * (w₀ g * ‖(u : G → ℂ) g‖) ∂μ :=
              integral_mono (hu_int u).norm hint_w fun g ↦ hinv_le g (norm_nonneg _)
          _ = ε⁻¹ * ∫ g : G, ‖(u : G → ℂ) g‖ ∂μw := by
              rw [integral_const_mul ε⁻¹, show (fun g : G ↦ w₀ g * ‖(u : G → ℂ) g‖) =
                fun g ↦ wNN g • ‖(u : G → ℂ) g‖ from rfl,
                ← integral_withDensity_eq_integral_smul hwNN_meas]
          _ ≤ (ε⁻¹ * (μw Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) * ‖u‖ := by
              rw [mul_assoc]; gcongr; exact Lp.integral_norm_le_mul_norm u
  let K : Submodule ℂ (Lp ℂ 2 μw) := (Submodule.span ℂ
    {u : Lp ℂ 2 μw | ∃ χ : PontryaginDual G, 1 < χ ∧ e_w χ = u}).topologicalClosure
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 μw)) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace K := hK_closed.completeSpace_coe
  let F : Lp ℂ 2 μw := e_w 1 - K.starProjection (e_w 1)
  have hF_orth : F ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (e_w 1)
  have hF_four (χ : PontryaginDual G) (hχ : χ ≤ 1) :
      PontryaginDual.fourierCoeff (F : G → ℂ) χ = if χ = 1 then 1 else 0 := by
    classical
    have hK_ker : K ≤ (φ_w χ).ker := by
      refine Submodule.topologicalClosure_minimal _ ?_ (φ_w χ).isClosed_ker
      rw [Submodule.span_le]; rintro _ ⟨ψ, hψ, rfl⟩; change φ_w χ (e_w ψ) = 0; dsimp [φ_w]
      rw [fourierCoeff_congr_ae (hac₂.ae_eq (he_w_ae ψ)) χ,
        show (fun g : G ↦ (ψ g : ℂ)) = PontryaginDual.toContinuousMap ψ from
          funext fun g ↦ (PontryaginDual.toContinuousMap_apply ψ g).symm,
        PontryaginDual.fourierCoeff_toContinuousMap,
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt (lt_of_le_of_lt hχ hψ))]
    have hk0 : φ_w χ (K.starProjection (e_w 1)) = 0 := hK_ker (K.starProjection_apply_mem (e_w 1))
    change φ_w χ (e_w 1 - K.starProjection (e_w 1)) = _; rw [map_sub, hk0, sub_zero]; dsimp [φ_w]
    rw [fourierCoeff_congr_ae (hac₂.ae_eq (he_w_ae 1)) χ,
      show (fun g : G ↦ ((1 : PontryaginDual G) g : ℂ)) = PontryaginDual.toContinuousMap 1 from
        funext fun g ↦ (PontryaginDual.toContinuousMap_apply 1 g).symm,
      PontryaginDual.fourierCoeff_toContinuousMap]
  let c : ℝ := ‖F‖ ^ 2
  have hmul_eq : ∫ g : G, w₀ g * ‖(F : G → ℂ) g‖ ^ 2 ∂μ = c := by
    change ∫ g : G, (wNN g : ℝ≥0) • ‖(F : G → ℂ) g‖ ^ 2 ∂μ = ‖F‖ ^ 2
    rw [← integral_withDensity_eq_integral_smul hwNN_meas, Lp.integral_norm_sq_eq_norm_sq F]
  have hF_sq_int : Integrable (fun g : G ↦ ‖(F : G → ℂ) g‖ ^ 2) μ :=
    ((hu_sq_wmul F).const_mul ε⁻¹).mono' (((Lp.aestronglyMeasurable F).mono_ac hac₂).norm.pow 2)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hinv_le g (sq_nonneg _))
  have hc_ge : ε ≤ c := by
    have hF_int1 : ∫ g : G, (F : G → ℂ) g ∂μ = 1 := by
      simpa [PontryaginDual.fourierCoeff_def] using hF_four 1 le_rfl
    have h1_le : 1 ≤ ∫ g : G, ‖(F : G → ℂ) g‖ ∂μ := by
      simpa [hF_int1] using norm_integral_le_integral_norm (F : G → ℂ) (μ := μ)
    have h2 : 2 * ∫ g : G, ‖(F : G → ℂ) g‖ ∂μ ≤ (∫ g : G, ‖(F : G → ℂ) g‖ ^ 2 ∂μ) + 1 := by
      rw [← integral_const_mul, show (∫ g : G, ‖(F : G → ℂ) g‖ ^ 2 ∂μ) + 1 =
          ∫ g : G, (‖(F : G → ℂ) g‖ ^ 2 + 1) ∂μ by
            simp [integral_add hF_sq_int (integrable_const 1)]]
      exact integral_mono ((hu_int F).norm.const_mul 2) (hF_sq_int.add (integrable_const 1))
        fun g ↦ by nlinarith [sq_nonneg (‖(F : G → ℂ) g‖ - 1)]
    calc ε ≤ ε * ∫ g : G, ‖(F : G → ℂ) g‖ ^ 2 ∂μ := le_mul_of_one_le_right hε.le (by linarith)
      _ = ∫ g : G, ε * ‖(F : G → ℂ) g‖ ^ 2 ∂μ := (integral_const_mul ε _).symm
      _ ≤ c := (integral_mono (hF_sq_int.const_mul ε) (hu_sq_wmul F) fun g ↦ by
          gcongr; exact hw₀_ge g).trans_eq hmul_eq
  have hc_pos : 0 < c := hε.trans_le hc_ge
  let f : G → ℂ := fun g ↦ ((w₀ g * ‖(F : G → ℂ) g‖ ^ 2 : ℝ) : ℂ)
  have hf_pos (ξ : PontryaginDual G) (hξ : 1 < ξ) : PontryaginDual.fourierCoeff f ξ = 0 := by
    have hSw_K : K ≤ K.comap (S_w ξ).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ (hK_closed.preimage (S_w ξ).continuous)
      rw [Submodule.span_le]; rintro _ ⟨ψ, hψ, rfl⟩; change S_w ξ (e_w ψ) ∈ K; rw [hSw_apply]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨ξ * ψ, lt_of_lt_of_le hξ (le_mul_of_one_le_right' hψ.le), rfl⟩)
    have hSwF : S_w ξ F ∈ K := by
      have h1 : S_w ξ (e_w 1) ∈ K := by
        rw [hSw_apply, mul_one]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, hξ, rfl⟩)
      dsimp [F]; rw [map_sub]; exact K.sub_mem h1 (hSw_K (K.starProjection_apply_mem (e_w 1)))
    have hinner0 : ⟪S_w ξ F, F⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hF_orth _ hSwF
    have hintegrand : (fun g : G ↦ ⟪(S_w ξ F : G → ℂ) g, (F : G → ℂ) g⟫_ℂ) =ᵐ[μw]
        fun g : G ↦ star (ξ g : ℂ) * (star ((F : G → ℂ) g) * (F : G → ℂ) g) := by
      filter_upwards [Lp.multiplicationOperator_ae (χ_w ξ) F,
        ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) μw _] with g hm hc
      rw [RCLike.inner_apply, hm, smul_eq_mul, hc, PontryaginDual.toContinuousMap_apply,
        ← Complex.star_def, star_mul]; ring
    rw [L2.inner_def, integral_congr_ae hintegrand,
      integral_withDensity_eq_integral_smul hwNN_meas] at hinner0
    have hcongr : (fun g : G ↦ (wNN g : ℝ≥0) •
        (star (ξ g : ℂ) * (star ((F : G → ℂ) g) * (F : G → ℂ) g))) =
        fun g : G ↦ star (ξ g : ℂ) * f g := funext fun g ↦ by
      rw [NNReal.smul_def, Complex.real_smul]; change ((w₀ g : ℝ) : ℂ) *
        (star (ξ g : ℂ) * ((starRingEnd ℂ) ((F : G → ℂ) g) * (F : G → ℂ) g)) = _
      rw [Complex.conj_mul']; dsimp [f]; push_cast; ring
    rwa [hcongr, ← PontryaginDual.fourierCoeff_def] at hinner0
  have hf_ae_eq : f =ᵐ[μ] fun _ : G ↦ (c : ℂ) := by
    refine eq_ae_eq_of_forall_fourierCoeff_eq
      (Complex.ofRealCLM.integrable_comp (hu_sq_wmul F)) (integrable_const (c : ℂ)) fun ξ ↦ ?_
    have hconst : PontryaginDual.fourierCoeff (fun _ : G ↦ (c : ℂ)) ξ =
        if ξ = 1 then (c : ℂ) else 0 := by
      classical
      rw [show (fun _ : G ↦ (c : ℂ)) = (c : ℂ) •
          (PontryaginDual.toContinuousMap (1 : PontryaginDual G) : G → ℂ) by ext; simp,
        PontryaginDual.fourierCoeff_smul, PontryaginDual.fourierCoeff_toContinuousMap]
      split_ifs <;> simp
    rw [hconst]; rcases lt_trichotomy ξ 1 with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
      have hstar :
          star (PontryaginDual.fourierCoeff f ξ⁻¹) = PontryaginDual.fourierCoeff f ξ := by
        rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def, Complex.star_def,
          ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_); rw [← Complex.star_def]
        change star (star ((ξ⁻¹ g : Circle) : ℂ) * f g) = star ((ξ g : Circle) : ℂ) * f g
        rw [star_mul, star_star, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
          ← Complex.star_def, show star (f g) = f g from Complex.conj_ofReal _, mul_comm]
      rw [← hstar, hf_pos ξ⁻¹ (one_lt_inv.mpr hlt), star_zero]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PontryaginDual.fourierCoeff_def,
        show (fun g : G ↦ star ((1 : PontryaginDual G) g : ℂ) * f g) =
          fun g ↦ ((w₀ g * ‖(F : G → ℂ) g‖ ^ 2 : ℝ) : ℂ) by ext; simp [f],
        integral_complex_ofReal, hmul_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']; exact hf_pos ξ hgt
  have hFw_ae : ∀ᵐ g ∂μ, ‖(F : G → ℂ) g‖ ^ 2 * w₀ g = c := hf_ae_eq.mono fun g hg ↦ by
    have hre := congrArg Complex.re hg; dsimp [f] at hre; rwa [mul_comm] at hre
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc_pos.le
  let Φ₀ : G → ℂ := fun g ↦ ((s⁻¹ : ℝ) : ℂ) * (F : G → ℂ) g
  let Ψ₀ : G → ℂ := fun g ↦ ((s⁻¹ : ℝ) : ℂ) * (w₀ g : ℂ) * star ((F : G → ℂ) g)
  have hF_bd : ∀ᵐ g ∂μ, ‖(F : G → ℂ) g‖ ≤ Real.sqrt (c / ε) := hFw_ae.mono fun g hg ↦
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hε).mpr
      ((mul_le_mul_of_nonneg_left (hw₀_ge g) (sq_nonneg _)).trans_eq hg))
  have hΦ_mem : MemLp Φ₀ ∞ μ := memLp_top_of_bound
    (aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable F).mono_ac hac₂))
    (s⁻¹ * Real.sqrt (c / ε)) (hF_bd.mono fun g hg ↦ by dsimp [Φ₀]; rw [norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]; gcongr)
  have hΨ_mem : MemLp Ψ₀ ∞ μ := memLp_top_of_bound ((aestronglyMeasurable_const.mul
    (Complex.continuous_ofReal.measurable.comp hw₀_meas).aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable F).mono_ac hac₂).star) (s⁻¹ * M * Real.sqrt (c / ε))
    (hF_bd.mono fun g hg ↦ by dsimp [Ψ₀]; rw [norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      Real.norm_of_nonneg (hw₀_pos g).le, Complex.norm_conj]; gcongr; exact hw₀_le g)
  refine ⟨hΦ_mem.toLp Φ₀, hΨ_mem.toLp Ψ₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_hInftySubmodule_iff]; intro χ hχ
    rw [fourierCoeff_congr_ae hΦ_mem.coeFn_toLp χ]
    change PontryaginDual.fourierCoeff (((s⁻¹ : ℝ) : ℂ) • (F : G → ℂ)) χ = 0
    rw [PontryaginDual.fourierCoeff_smul, hF_four χ hχ.le,
      ite_eq_right_iff.mpr fun h ↦ absurd h hχ.ne, mul_zero]
  · rw [mem_hInftySubmodule_iff]; intro χ hχ
    rw [fourierCoeff_congr_ae hΨ_mem.coeFn_toLp χ, PontryaginDual.fourierCoeff_def]
    have hinner0 : ⟪e_w χ⁻¹, F⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hF_orth _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ⁻¹, one_lt_inv.mpr hχ, rfl⟩))
    have hint_ae : (fun g : G ↦ ⟪(e_w χ⁻¹ : G → ℂ) g, (F : G → ℂ) g⟫_ℂ) =ᵐ[μw]
        fun g : G ↦ (χ g : ℂ) * (F : G → ℂ) g := (he_w_ae χ⁻¹).mono fun g hg ↦ by
      change ⟪(e_w χ⁻¹ : G → ℂ) g, (F : G → ℂ) g⟫_ℂ = ((χ g : Circle) : ℂ) * (F : G → ℂ) g
      rw [RCLike.inner_apply, hg]; dsimp only
      rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star,
        mul_comm]
    rw [L2.inner_def, integral_congr_ae hint_ae,
      integral_withDensity_eq_integral_smul hwNN_meas] at hinner0
    have hstar0 : ∫ g : G, star ((wNN g : ℝ≥0) • ((χ g : ℂ) * (F : G → ℂ) g)) ∂μ = 0 := by
      simp_rw [Complex.star_def]; rw [integral_conj, hinner0, map_zero]
    have hcongr : (fun g : G ↦ star (χ g : ℂ) * Ψ₀ g) = fun g : G ↦
        ((s⁻¹ : ℝ) : ℂ) * star ((wNN g : ℝ≥0) • ((χ g : ℂ) * (F : G → ℂ) g)) := funext fun g ↦ by
      rw [NNReal.smul_def, Complex.real_smul, star_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.star_def]
      change star (χ g : ℂ) * (((s⁻¹ : ℝ) : ℂ) * (w₀ g : ℂ) * star ((F : G → ℂ) g)) =
        ((s⁻¹ : ℝ) : ℂ) * (star ((F : G → ℂ) g) * star (χ g : ℂ) * (w₀ g : ℂ)); ring
    rw [hcongr, integral_const_mul, hstar0, mul_zero]
  · apply Lp.ext
    filter_upwards [Lp.coeFn_mul (hΦ_mem.toLp Φ₀) (hΨ_mem.toLp Ψ₀), hΦ_mem.coeFn_toLp,
      hΨ_mem.coeFn_toLp, (Lp.coeFn_one : ((1 : Lp ℂ ∞ μ) : G → ℂ) =ᵐ[μ] 1), hFw_ae] with
      g hm h1 h2 h1e hfw
    rw [hm, Pi.mul_apply, h1, h2, h1e, Pi.one_apply]
    have hff : (F : G → ℂ) g * star ((F : G → ℂ) g) = ((‖(F : G → ℂ) g‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul']; push_cast; rfl
    dsimp [Φ₀, Ψ₀]; rw [← Complex.star_def]
    rw [show ((s⁻¹ : ℝ) : ℂ) * (F : G → ℂ) g *
        (((s⁻¹ : ℝ) : ℂ) * (w₀ g : ℂ) * star ((F : G → ℂ) g)) =
      (((s ^ 2)⁻¹ : ℝ) : ℂ) * ((F : G → ℂ) g * star ((F : G → ℂ) g) * (w₀ g : ℂ)) by
        push_cast; ring, hff, hs_sq,
      show (((c : ℝ)⁻¹ : ℝ) : ℂ) * (((‖(F : G → ℂ) g‖ ^ 2 : ℝ) : ℂ) * (w₀ g : ℂ)) =
        ((c⁻¹ * (‖(F : G → ℂ) g‖ ^ 2 * w₀ g) : ℝ) : ℂ) by push_cast; ring,
      hfw, inv_mul_cancel₀ hc_pos.ne']; simp
  · filter_upwards [hΦ_mem.coeFn_toLp, hFw_ae, hw₀_ae] with g h1 hfw hw_eq
    rw [h1]; dsimp [Φ₀]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow, hs_sq, mul_assoc,
      ← hw_eq, hfw, inv_mul_cancel₀ hc_pos.ne']
  · filter_upwards [hΨ_mem.coeFn_toLp, hFw_ae, hw₀_ae] with g h2 hfw hw_eq
    rw [h2]; dsimp [Ψ₀]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), Real.norm_of_nonneg (hw₀_pos g).le,
      Complex.norm_conj, mul_pow, mul_pow, inv_pow, hs_sq, ← hw_eq,
      show c⁻¹ * w₀ g ^ 2 * ‖(F : G → ℂ) g‖ ^ 2 = c⁻¹ * w₀ g * (‖(F : G → ℂ) g‖ ^ 2 * w₀ g) by
        ring,
      hfw, mul_comm (c⁻¹ * w₀ g) c, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

end HelsonLowdenslager

end HInfty

/-! ### 4. Joint-Satisfiability and Nontriviality Witness on `Circle` -/

section CircleWitness

/-- Concrete nontriviality and joint-satisfiability witness on `Circle`: equipped with the
integer-exponent dual order pulled back via `PontryaginDual.zpowEquiv`, `PontryaginDual Circle`
is an ordered monoid, `hardySubmodule Circle` is proper (`⊥ < hardySubmodule Circle < ⊤`), and
the nonconstant weight $z \mapsto 2 + \mathrm{Re}(z)$ admits an $H^\infty(\mathbb{T})$ outer
factorization. -/
theorem circle_hardy_witness :
    ∃ ord : LinearOrder (PontryaginDual Circle),
      let _ := ord
      IsOrderedMonoid (PontryaginDual Circle) ∧
        ⊥ < hardySubmodule Circle ∧ hardySubmodule Circle < ⊤ ∧
        ∃ Φ Ψ : Lp ℂ ∞ (TauCeti.haarProb Circle),
          Φ ∈ hInftySubmodule Circle ∧ Ψ ∈ hInftySubmodule Circle ∧ Φ * Ψ = 1 ∧
          (∀ᵐ z ∂TauCeti.haarProb Circle, ‖Φ z‖ ^ 2 * (2 + (z : ℂ).re) = 1) ∧
          (∀ᵐ z ∂TauCeti.haarProb Circle, ‖Ψ z‖ ^ 2 = 2 + (z : ℂ).re) := by
  let ord : LinearOrder (PontryaginDual Circle) := LinearOrder.lift'
    (fun χ : PontryaginDual Circle ↦ Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm χ))
    (Multiplicative.toAdd.injective.comp PontryaginDual.zpowEquiv.symm.injective)
  refine ⟨ord, ?_⟩; let _ := ord
  have hord : IsOrderedMonoid (PontryaginDual Circle) :=
    { mul_le_mul_left := fun a b hab c ↦ by
        change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (a * c)) ≤
          Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (b * c))
        simp only [map_mul, toAdd_mul]; exact add_le_add hab le_rfl }
  have hbot : ⊥ < hardySubmodule Circle := bot_lt_iff_ne_bot.mpr fun h ↦ by
    have hm := toLp_mem_hardySubmodule (G := Circle) (le_rfl : (1 : PontryaginDual Circle) ≤ 1)
    rw [h, Submodule.mem_bot] at hm
    have hn := PontryaginDual.orthonormal_toLp.norm_eq_one (1 : PontryaginDual Circle)
    rw [hm, norm_zero] at hn; exact zero_ne_one hn
  have hsym (k : ℤ) : PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom k) =
      Multiplicative.ofAdd k := PontryaginDual.zpowEquiv.symm_apply_eq.mpr <|
    PontryaginDual.ext fun z ↦ by
      rw [PontryaginDual.zpowEquiv_apply, toAdd_ofAdd, PontryaginDual.zpowHom_apply]
  have htop : hardySubmodule Circle < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ by
    let χ : PontryaginDual Circle := PontryaginDual.zpowHom (-1)
    have hlt : χ < 1 := by
      rw [← PontryaginDual.zpowHom_zero]
      change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom (-1))) <
        Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom 0))
      rw [hsym (-1), hsym 0, toAdd_ofAdd, toAdd_ofAdd]; norm_num
    have hz := (mem_hardySubmodule_iff (PontryaginDual.toLp χ)).mp (by rw [h]; trivial) χ hlt
    rw [← PontryaginDual.hilbertBasis_repr_apply, HilbertBasis.repr_apply_apply,
      PontryaginDual.coe_hilbertBasis, PontryaginDual.inner_toLp_eq_ite,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hz
    exact one_ne_zero hz
  let w : Circle → ℝ := fun z ↦ 2 + (z : ℂ).re
  have hw_bd : ∀ᵐ z ∂TauCeti.haarProb Circle, (1 : ℝ) ≤ w z ∧ w z ≤ 3 :=
    Eventually.of_forall fun z ↦ by
      have hre := abs_le.mp <| by simpa [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
      dsimp [w]; constructor <;> linarith
  have hw_meas : AEMeasurable w (TauCeti.haarProb Circle) := (continuous_const.add
    (Complex.continuous_re.comp continuous_subtypeVal)).measurable.aemeasurable
  exact ⟨hord, hbot, htop, exists_hInfty_factorization_of_bounds hw_meas one_pos hw_bd⟩

end CircleWitness

end CompactAbelianHardy
