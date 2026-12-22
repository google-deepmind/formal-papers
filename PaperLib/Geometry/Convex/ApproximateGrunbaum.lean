module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Grunbaum
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Directional Width, Approximate Grünbaum Bounds, and Minkowski Ball Contraction

This module develops the Euclidean directional width functional `Convex.width` for subsets of a
real inner product space, bridges it with `ConvexBody.width` and `Convex.centroid` /
`Convex.barycenter`, and proves quantitative volume-ratio and Minkowski ball-neighborhood bounds
for hyperplane and near-centroid halfspace sections of full-dimensional convex bodies:

1. **Directional width (`Convex.width`)**: for `K : Set E` and `u : E`,
   `width K u = sSup ((fun x ↦ ⟪u, x⟫_ℝ) '' K) - sInf ((fun x ↦ ⟪u, x⟫_ℝ) '' K)`, with complete
   invariance, scaling, Minkowski-sum, closed-ball, `ConvexBody.width` bridge, and strict
   positivity APIs on full-dimensional convex bodies.
2. **Grünbaum halfspace volume ratios (`Convex.grunbaum_halfspace_volume_ratio`,
   `Convex.grunbaum_halfspace_volume_ratio_exp_neg_one`)**: ratio formulations of Grünbaum's (1960)
   centroid halfspace theorem in terms of `Convex.centroid`.
3. **Approximate Grünbaum inequality (`Convex.approx_grunbaum_halfspace_volume_ratio`)**: for a
   full-dimensional convex body `K ⊆ E`, unit vector `u`, and `t ≥ 0`,
   `Real.exp (-1) - 2 * t * (Module.finrank ℝ E + 1) / width K u ≤`
   `volume.real (K ∩ {x | t ≤ ⟪u, x - centroid K⟫_ℝ}) / volume.real K`
   (Bertsimas–Vempala 2004; Bubeck–Eldan–Lee–Singh 2020).
4. **Hyperplane section Minkowski ball bound
   (`Convex.volumeReal_inter_hyperplane_add_closedBall_le`)**: via Brunn's concavity principle and
   the double-cone lower bound inside `K + r • closedBall 0 1`,
   `volume.real ((K ∩ {x | ⟪x, u⟫_ℝ = b}) + r • Metric.closedBall 0 1) ≤`
   `(2 * r * Module.finrank ℝ E / width K u) * volume.real (K + r • Metric.closedBall 0 1)`.
5. **Near-centroid halfspace Minkowski ball contraction
   (`Convex.volumeReal_inter_halfspace_add_closedBall_le`)**: when both `r ≥ 0` and `|b|` are at
   most `width K u / (16 * Real.exp 1 * Module.finrank ℝ E)`,
   `volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}) + r • Metric.closedBall 0 1) ≤`
   `(9 / 10 : ℝ) * volume.real (K + r • Metric.closedBall 0 1)` where
   `c = centroid (K + r • Metric.closedBall 0 1)` (Bubeck–Eldan–Lee–Singh 2020).

## Main declarations

- `Convex.centroid_eq_barycenter`: compatibility identity `centroid K = barycenter K`.
- `Convex.width`, `Convex.width_def`, `Convex.width_eq_convexBody_width`, `Convex.width_nonneg`,
  `Convex.width_pos_of_isConvexBody`, `Convex.width_closedBall`, `Convex.width_translate`,
  `Convex.width_vadd`, `Convex.width_smul`, `Convex.width_smul_right`,
  `Convex.width_image_linearEquiv`, `Convex.width_image_linearIsometryEquiv`, `Convex.width_add`,
  `Convex.width_add_closedBall`, `Convex.width_le_width_add_closedBall`: Euclidean directional width
  and its algebraic/metric API.
- `Convex.grunbaum_halfspace_volume_ratio`, `Convex.grunbaum_halfspace_volume_ratio_exp_neg_one`:
  centroid volume-ratio forms of Grünbaum's (1960) theorem.
- `Convex.approx_grunbaum_halfspace_volume_ratio`: Bertsimas–Vempala / Bubeck–Eldan–Lee–Singh
  approximate Grünbaum halfspace volume ratio bound.
- `Convex.volumeReal_inter_hyperplane_add_closedBall_le`: cone cross-section upper bound on the
  `r`-ball neighborhood of a hyperplane slice of `K`.
- `Convex.volumeReal_inter_halfspace_add_closedBall_le`: `9 / 10` volume contraction for the
  `r`-ball neighborhood of a near-centroid halfspace intersection.
- `Convex.width_Icc`, `Convex.witness_approx_grunbaum_Icc`,
  `Convex.witness_volumeReal_inter_halfspace_add_closedBall_le_closedBall`: concrete Euclidean
  witnesses.

## References

* Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, et
  al., *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms*, arXiv:2106.04819
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Centroid–barycenter bridge -/

section CentroidBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Convex.centroid` and `Convex.barycenter` coincide identically on every subset `K ⊆ E`. -/
theorem centroid_eq_barycenter (K : Set E) : centroid K = barycenter K := by
  rw [centroid_def, barycenter_def]

end CentroidBridge

/-! ### Euclidean directional width (`Convex.width`) -/

section Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional width of a subset `K ⊆ E` along a vector `u ∈ E`, defined as
`sup {⟪u, x⟫ | x ∈ K} - inf {⟪u, x⟫ | x ∈ K}`. -/
noncomputable def width (K : Set E) (u : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪u, x⟫) '' K) - sInf ((fun x : E ↦ ⟪u, x⟫) '' K)

/-- Definitional unfolding of `Convex.width`. -/
theorem width_def (K : Set E) (u : E) :
    width K u = sSup ((fun x : E ↦ ⟪u, x⟫) '' K) - sInf ((fun x : E ↦ ⟪u, x⟫) '' K) := by
  rfl

@[simp, grind =]
theorem width_empty (u : E) : width (∅ : Set E) u = 0 := by
  simp [width_def]

@[simp, grind =]
theorem width_singleton (x u : E) : width ({x} : Set E) u = 0 := by
  simp [width_def]

@[simp, grind =]
theorem width_zero_right (K : Set E) : width K 0 = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have himg : (fun x : E ↦ ⟪(0 : E), x⟫) '' K = {(0 : ℝ)} := by
      ext r
      simp only [mem_image, inner_zero_left, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨x₀, hx₀, hr.symm⟩⟩
    rw [width_def, himg, csSup_singleton, csInf_singleton, sub_self]

@[simp, grind =]
theorem width_neg_right (K : Set E) (u : E) : width K (-u) = width K u := by
  have himg : (fun x : E ↦ ⟪-u, x⟫) '' K = -((fun x : E ↦ ⟪u, x⟫) '' K) := by
    ext r
    simp only [mem_image, mem_neg, inner_neg_left]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by ring⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, by linarith⟩
  rw [width_def, width_def, himg, Real.sSup_neg, Real.sInf_neg]
  ring

@[simp, grind =]
theorem width_neg_left (K : Set E) (u : E) : width (-K) u = width K u := by
  have himg : (fun x : E ↦ ⟪u, x⟫) '' (-K) = -((fun x : E ↦ ⟪u, x⟫) '' K) := by
    ext r
    simp only [mem_image, mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hx, by simp [inner_neg_right]⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨-y, by simpa using hy, by simp [inner_neg_right, h]⟩
  rw [width_def, width_def, himg, Real.sSup_neg, Real.sInf_neg]
  ring

/-- Directional width is nonnegative on every bounded set `K ⊆ E`. -/
theorem width_nonneg {K : Set E} (hK : Bornology.IsBounded K) (u : E) : 0 ≤ width K u := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hbdd : Bornology.IsBounded ((fun x : E ↦ ⟪u, x⟫) '' K) :=
      (innerSL ℝ u).lipschitzWith.isBounded_image hK
    have hlo : sInf ((fun x : E ↦ ⟪u, x⟫) '' K) ≤ ⟪u, x₀⟫ :=
      csInf_le hbdd.bddBelow ⟨x₀, hx₀, rfl⟩
    have hhi : ⟪u, x₀⟫ ≤ sSup ((fun x : E ↦ ⟪u, x⟫) '' K) :=
      le_csSup hbdd.bddAbove ⟨x₀, hx₀, rfl⟩
    rw [width_def]
    linarith

/-- For any bounded nonempty set `K` and any `x, y ∈ K`, `⟪u, x⟫ - ⟪u, y⟫ ≤ width K u`. -/
theorem inner_sub_inner_le_width {K : Set E} (hK : Bornology.IsBounded K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (u : E) : ⟪u, x⟫ - ⟪u, y⟫ ≤ width K u := by
  have hbdd : Bornology.IsBounded ((fun z : E ↦ ⟪u, z⟫) '' K) :=
    (innerSL ℝ u).lipschitzWith.isBounded_image hK
  have hhi : ⟪u, x⟫ ≤ sSup ((fun z : E ↦ ⟪u, z⟫) '' K) :=
    le_csSup hbdd.bddAbove ⟨x, hx, rfl⟩
  have hlo : sInf ((fun z : E ↦ ⟪u, z⟫) '' K) ≤ ⟪u, y⟫ :=
    csInf_le hbdd.bddBelow ⟨y, hy, rfl⟩
  rw [width_def]
  linarith

private lemma csSup_image_add_const_real {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddAbove S)
    (c : ℝ) : sSup ((fun r : ℝ ↦ r + c) '' S) = sSup S + c := by
  have hba : BddAbove ((fun r : ℝ ↦ r + c) '' S) := by
    refine ⟨sSup S + c, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (le_csSup hbdd hr) c
  refine le_antisymm (csSup_le (hS.image _) ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (le_csSup hbdd hr) c
  · rw [← le_sub_iff_add_le]
    refine csSup_le hS fun r hr ↦ ?_
    rw [le_sub_iff_add_le]
    exact le_csSup hba ⟨r, hr, rfl⟩

private lemma csInf_image_add_const_real {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddBelow S)
    (c : ℝ) : sInf ((fun r : ℝ ↦ r + c) '' S) = sInf S + c := by
  have hbb : BddBelow ((fun r : ℝ ↦ r + c) '' S) := by
    refine ⟨sInf S + c, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (csInf_le hbdd hr) c
  refine le_antisymm ?_ (le_csInf (hS.image _) ?_)
  · rw [← sub_le_iff_le_add]
    refine le_csInf hS fun r hr ↦ ?_
    rw [sub_le_iff_le_add]
    exact csInf_le hbb ⟨r, hr, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact add_le_add_left (csInf_le hbdd hr) c

/-- Translation invariance of `Convex.width` under `a +ᵥ K`. -/
@[simp, grind =]
theorem width_vadd (a : E) {K : Set E} (hK : Bornology.IsBounded K) (u : E) :
    width (a +ᵥ K) u = width K u := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · have himg : (fun x : E ↦ ⟪u, x⟫) '' (a +ᵥ K) =
        (fun r : ℝ ↦ r + ⟪u, a⟫) '' ((fun x : E ↦ ⟪u, x⟫) '' K) := by
      ext r
      simp only [mem_image, mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨⟪u, x⟫, ⟨x, hx, rfl⟩, by rw [inner_add_right, add_comm]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨a + x, ⟨x, hx, rfl⟩, by rw [inner_add_right, add_comm]⟩
    have hbdd : Bornology.IsBounded ((fun x : E ↦ ⟪u, x⟫) '' K) :=
      (innerSL ℝ u).lipschitzWith.isBounded_image hK
    rw [width_def, width_def, himg,
      csSup_image_add_const_real (hKne.image _) hbdd.bddAbove ⟪u, a⟫,
      csInf_image_add_const_real (hKne.image _) hbdd.bddBelow ⟪u, a⟫]
    ring

/-- Translation invariance of `Convex.width` under `(· + a) '' K`. -/
theorem width_translate {K : Set E} (hK : Bornology.IsBounded K) (a u : E) :
    width ((· + a) '' K) u = width K u := by
  have heq : (· + a) '' K = a +ᵥ K := by
    ext x
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, add_comm a y⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, add_comm y a⟩
  rw [heq, width_vadd a hK u]

private lemma image_mul_const_sSup_sInf {S : Set ℝ} (hS : S.Nonempty) (hbdd : Bornology.IsBounded S)
    {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun r : ℝ ↦ c * r) '' S) - sInf ((fun r : ℝ ↦ c * r) '' S) =
      c * (sSup S - sInf S) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨r₀, hr₀⟩ := hS
    have himg : (fun r : ℝ ↦ (0 : ℝ) * r) '' S = {(0 : ℝ)} := by
      ext t
      simp only [mem_image, zero_mul, mem_singleton_iff]
      exact ⟨fun ⟨_, _, ht⟩ ↦ ht.symm, fun ht ↦ ⟨r₀, hr₀, ht.symm⟩⟩
    rw [himg, csSup_singleton, csInf_singleton, sub_self, zero_mul]
  · have hsup : sSup ((fun r : ℝ ↦ c * r) '' S) = c * sSup S := by
      have hba : BddAbove ((fun r : ℝ ↦ c * r) '' S) := by
        refine ⟨c * sSup S, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd.bddAbove hr) hc_pos.le
      refine le_antisymm (csSup_le (hS.image _) ?_) ?_
      · rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd.bddAbove hr) hc_pos.le
      · rw [← le_inv_mul_iff₀ hc_pos]
        refine csSup_le hS fun r hr ↦ ?_
        rw [le_inv_mul_iff₀ hc_pos]
        exact le_csSup hba ⟨r, hr, rfl⟩
    have hinf : sInf ((fun r : ℝ ↦ c * r) '' S) = c * sInf S := by
      have hbb : BddBelow ((fun r : ℝ ↦ c * r) '' S) := by
        refine ⟨c * sInf S, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd.bddBelow hr) hc_pos.le
      refine le_antisymm ?_ (le_csInf (hS.image _) ?_)
      · rw [← inv_mul_le_iff₀ hc_pos]
        refine le_csInf hS fun r hr ↦ ?_
        rw [inv_mul_le_iff₀ hc_pos]
        exact csInf_le hbb ⟨r, hr, rfl⟩
      · rintro _ ⟨r, hr, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd.bddBelow hr) hc_pos.le
    rw [hsup, hinf, mul_sub]

/-- Scaling homogeneity of `Convex.width` in the set argument:
`width (r • K) u = |r| * width K u` for every bounded `K ⊆ E` and `r ∈ ℝ`. -/
theorem width_smul {K : Set E} (hK : Bornology.IsBounded K) (r : ℝ) (u : E) :
    width (r • K) u = |r| * width K u := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · rcases le_total 0 r with hr | hr
    · have himg : (fun x : E ↦ ⟪u, x⟫) '' (r • K) =
          (fun t : ℝ ↦ r * t) '' ((fun x : E ↦ ⟪u, x⟫) '' K) := by
        ext t
        simp only [mem_image, mem_smul_set]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, ht⟩ ↦
            ⟨⟪u, x⟫, ⟨x, hx, rfl⟩, by simpa [inner_smul_right] using ht⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, ht⟩ ↦
            ⟨r • x, ⟨x, hx, rfl⟩, by simpa [inner_smul_right] using ht⟩⟩
      rw [abs_of_nonneg hr, width_def, width_def, himg]
      exact image_mul_const_sSup_sInf (hKne.image _)
        ((innerSL ℝ u).lipschitzWith.isBounded_image hK) hr
    · have hset : r • K = -((-r) • K) := by
        ext x
        simp only [mem_neg, mem_smul_set]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, by rw [neg_smul]⟩
        · rintro ⟨y, hy, hyx⟩
          exact ⟨y, hy, by
            have h1 : -((-r) • y) = -(-x) := congrArg Neg.neg hyx
            rw [neg_smul, neg_neg, neg_neg] at h1
            exact h1⟩
      have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have himg : (fun x : E ↦ ⟪u, x⟫) '' ((-r) • K) =
          (fun t : ℝ ↦ (-r) * t) '' ((fun x : E ↦ ⟪u, x⟫) '' K) := by
        ext t
        simp only [mem_image, mem_smul_set]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, ht⟩ ↦
            ⟨⟪u, x⟫, ⟨x, hx, rfl⟩, by simpa [inner_smul_right] using ht⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, ht⟩ ↦
            ⟨(-r) • x, ⟨x, hx, rfl⟩, by simpa [inner_smul_right] using ht⟩⟩
      rw [hset, width_neg_left, abs_of_nonpos hr, width_def, width_def, himg]
      exact image_mul_const_sSup_sInf (hKne.image _)
        ((innerSL ℝ u).lipschitzWith.isBounded_image hK) hnr

/-- Scaling homogeneity of `Convex.width` in the direction argument:
`width K (r • u) = |r| * width K u` for every bounded `K ⊆ E` and `r ∈ ℝ`. -/
theorem width_smul_right {K : Set E} (hK : Bornology.IsBounded K) (r : ℝ) (u : E) :
    width K (r • u) = |r| * width K u := by
  have himg_eq : (fun x : E ↦ ⟪r • u, x⟫) '' K = (fun x : E ↦ ⟪u, x⟫) '' (r • K) := by
    ext t
    simp only [mem_image, mem_smul_set]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨r • x, ⟨x, hx, rfl⟩, by rw [inner_smul_left, inner_smul_right, conj_trivial]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [inner_smul_left, inner_smul_right, conj_trivial]⟩
  have hsame : width K (r • u) = width (r • K) u := by
    rw [width_def, width_def, himg_eq]
  rw [hsame, width_smul hK r u]

/-- Bridge between `Convex.width` on subsets and `ConvexBody.width` on bundled convex bodies in a
complete real inner product space. -/
theorem width_eq_convexBody_width [CompleteSpace E] (K : ConvexBody E) (u : E) :
    width (K : Set E) u = K.width (InnerProductSpace.toDual ℝ E u) := by
  let f : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u
  have himg_pos : (fun x : E ↦ ⟪u, x⟫) '' (K : Set E) = f '' (K : Set E) := by
    ext r
    simp [f, InnerProductSpace.toDual_apply_apply]
  have himg_neg : (-f) '' (K : Set E) = -((fun x : E ↦ ⟪u, x⟫) '' (K : Set E)) := by
    ext r
    simp [f, InnerProductSpace.toDual_apply_apply, neg_eq_iff_eq_neg]
  rw [width_def, ConvexBody.width_def, ConvexBody.supportFun_def, ConvexBody.supportFun_def,
    himg_pos, himg_neg, Real.sSup_neg, ← himg_pos, sub_eq_add_neg]

/-- Transformation rule for `Convex.width` under a linear equivalence `T : E ≃ₗ[ℝ] F` between
finite-dimensional real inner product spaces via the Hilbert adjoint `LinearMap.adjoint`. -/
theorem width_image_linearEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E ≃ₗ[ℝ] F) (K : Set E) (v : F) :
    width (T '' K) v = width K (LinearMap.adjoint T.toLinearMap v) := by
  have himg : (fun y : F ↦ ⟪v, y⟫) '' (T '' K) =
      (fun x : E ↦ ⟪LinearMap.adjoint T.toLinearMap v, x⟫) '' K := by
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, LinearMap.adjoint_inner_left T.toLinearMap x v⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T x, ⟨x, hx, rfl⟩, (LinearMap.adjoint_inner_left T.toLinearMap x v).symm⟩
  rw [width_def, width_def, himg]

/-- Orthogonal equivariance of `Convex.width`: `width (g '' K) (g u) = width K u` for any linear
isometry equivalence `g : E ≃ₗᵢ[ℝ] F`. -/
@[simp, grind =]
theorem width_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : E ≃ₗᵢ[ℝ] F) (K : Set E) (u : E) :
    width (g '' K) (g u) = width K u := by
  have himg : (fun y : F ↦ ⟪g u, y⟫) '' (g '' K) = (fun x : E ↦ ⟪u, x⟫) '' K := by
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (g.inner_map_map u x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x, ⟨x, hx, rfl⟩, g.inner_map_map u x⟩
  rw [width_def, width_def, himg]

/-- Minkowski additivity of `Convex.width` on nonempty compact convex sets in a complete real inner
product space. -/
theorem width_add [CompleteSpace E] {K L : Set E}
    (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (hLc : Convex ℝ L) (hLcp : IsCompact L) (hLne : L.Nonempty) (u : E) :
    width (K + L) u = width K u + width L u := by
  let KB : ConvexBody E := ⟨K, hKc, hKcp, hKne⟩
  let LB : ConvexBody E := ⟨L, hLc, hLcp, hLne⟩
  have hcoe : ((KB + LB : ConvexBody E) : Set E) = K + L := ConvexBody.coe_add KB LB
  rw [← hcoe, width_eq_convexBody_width, ConvexBody.width_add, ← width_eq_convexBody_width,
    ← width_eq_convexBody_width]
  rfl

/-- Directional width of a closed Euclidean ball `Metric.closedBall x₀ r` (`r ≥ 0`) in a
finite-dimensional real inner product space: `width (closedBall x₀ r) u = 2 * r * ‖u‖`. -/
@[simp, grind =]
theorem width_closedBall [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) (u : E) :
    width (Metric.closedBall x₀ r) u = 2 * r * ‖u‖ := by
  rw [← ConvexBody.coe_closedBall x₀ _ hr, width_eq_convexBody_width,
    ConvexBody.width_closedBall x₀ hr, LinearIsometryEquiv.norm_map]

/-- Exact formula for the directional width of the `r`-ball neighborhood of a nonempty compact
convex set: `width (K + r • closedBall 0 1) u = width K u + 2 * r * ‖u‖` for `r ≥ 0`. -/
theorem width_add_closedBall [FiniteDimensional ℝ E] {K : Set E}
    (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty) {r : ℝ} (hr : 0 ≤ r) (u : E) :
    width (K + r • Metric.closedBall (0 : E) 1) u = width K u + 2 * r * ‖u‖ := by
  have hBne : (Metric.closedBall (0 : E) 1).Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  rw [width_add hKc hKcp hKne ((convex_closedBall (0 : E) 1).smul r)
      ((isCompact_closedBall (0 : E) 1).smul r) hBne.smul_set u,
    width_smul Metric.isBounded_closedBall r u, abs_of_nonneg hr,
    width_closedBall (0 : E) zero_le_one u]
  ring

/-- Adding `r • Metric.closedBall 0 1` (`r ≥ 0`) never decreases directional width on a nonempty
compact convex set `K`. -/
theorem width_le_width_add_closedBall [FiniteDimensional ℝ E] {K : Set E}
    (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty) {r : ℝ} (hr : 0 ≤ r) (u : E) :
    width K u ≤ width (K + r • Metric.closedBall (0 : E) 1) u := by
  rw [width_add_closedBall hKc hKcp hKne hr u]
  have hnn : 0 ≤ 2 * r * ‖u‖ := by positivity
  linarith

/-- Every full-dimensional convex body `K ⊆ E` has strictly positive directional width along any
nonzero vector `u ≠ 0`. -/
theorem width_pos_of_isConvexBody {K : Set E} (hK : IsConvexBody K) {u : E} (hu : u ≠ 0) :
    0 < width K u := by
  obtain ⟨p, hp⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set δ : ℝ := ε / (2 * ‖u‖)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hnorm_δu : ‖δ • u‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hcalc : δ * ‖u‖ = ε / 2 := by
      dsimp only [δ]
      field_simp [hu_pos.ne']
    linarith
  have hp_add : p + δ • u ∈ K :=
    interior_subset (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm_δu))
  have hp_sub : p - δ • u ∈ K :=
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hnorm_δu))
  have hdiff : ⟪u, p + δ • u⟫ - ⟪u, p - δ • u⟫ = 2 * δ * ‖u‖ ^ 2 := by
    rw [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hpos_diff : 0 < 2 * δ * ‖u‖ ^ 2 := by positivity
  linarith [inner_sub_inner_le_width hK.isBounded hp_add hp_sub u]

/-- Unit-direction specialization: if `IsConvexBody K` and `‖u‖ = 1`, then `0 < width K u`. -/
theorem IsConvexBody.width_pos_of_norm_eq_one {K : Set E} (hK : IsConvexBody K) {u : E}
    (hu : ‖u‖ = 1) : 0 < width K u :=
  width_pos_of_isConvexBody hK (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))

end Width

/-! ### Grünbaum and approximate Grünbaum halfspace volume ratios -/

section ApproxGrunbaum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Grünbaum's Centroid Halfspace Theorem (ratio form, 1960)**:
for any full-dimensional convex body `K ⊆ E` in a nontrivial finite-dimensional real inner product
space `E` (`d = Module.finrank ℝ E ≥ 1`), with `c = centroid K` and unit vector `‖u‖ = 1`,
`((d : ℝ) / (d + 1)) ^ d ≤ volume.real (K ∩ {x | 0 ≤ ⟪u, x - c⟫}) / volume.real K`. -/
theorem grunbaum_halfspace_volume_ratio [Nontrivial E] {K : Set E} (hK : IsConvexBody K)
    {u : E} (hu : ‖u‖ = 1) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ (Module.finrank ℝ E) ≤
      volume.real (K ∩ {x | 0 ≤ ⟪u, x - centroid K⟫}) / volume.real K := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hvol_pos : 0 < volume.real K := hK.volumeReal_pos
  rw [le_div_iff₀ hvol_pos, centroid_eq_barycenter]
  exact grunbaum_halfspace_volume hd hK.convex hK.isCompact hvol_pos hu_ne

/-- Dimension-free `e⁻¹` ratio corollary of Grünbaum's centroid halfspace theorem:
`Real.exp (-1) ≤ volume.real (K ∩ {x | 0 ≤ ⟪u, x - centroid K⟫}) / volume.real K`. -/
theorem grunbaum_halfspace_volume_ratio_exp_neg_one [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) {u : E} (hu : ‖u‖ = 1) :
    Real.exp (-1) ≤ volume.real (K ∩ {x | 0 ≤ ⟪u, x - centroid K⟫}) / volume.real K := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  calc Real.exp (-1)
      = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ (Module.finrank ℝ E) :=
        (inv_exp_lt_pow_div_add_one hd).le
    _ ≤ volume.real (K ∩ {x | 0 ≤ ⟪u, x - centroid K⟫}) / volume.real K :=
        grunbaum_halfspace_volume_ratio hK hu

/-- For a bounded measurable set `K ⊆ E` and unit vector `e`, the hyperplane-section volume
profile `φ(t) = volume.real {y : (ℝ ∙ e)ᗮ | y + t • e ∈ K}` is integrable on `ℝ` and satisfies
Cavalieri's identity `∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I}` on every measurable
`I ⊆ ℝ`. -/
private lemma section_profile_cavalieri {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_meas : MeasurableSet K) {e : E} (he : ‖e‖ = 1) :
    let φ : ℝ → ℝ := fun t ↦ volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K}
    Integrable φ ∧ (∫ t, φ t = volume.real K) ∧
      (∀ {I : Set ℝ}, MeasurableSet I →
        ∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I}) := by
  intro φ
  have hfin (t : ℝ) := (hK_bdd.volume_hyperplaneSection_lt_top e t).ne
  have hm := TauCeti.measurable_volume_hyperplaneSection e he hK_meas
  have hφ_int : Integrable φ := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by
    rw [← TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he hK_meas.nullMeasurableSet]
    exact hK_bdd.measure_lt_top.ne)
  have hI : ∀ {I : Set ℝ}, MeasurableSet I →
      ∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I} := fun {I} hIm ↦ by
    have hlin : ∫⁻ t in I, volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} =
        ENNReal.ofReal (∫ t in I, φ t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      exact setLIntegral_congr_fun hIm fun t _ ↦ (ENNReal.ofReal_toReal (hfin t)).symm
    rw [measureReal_def,
      TauCeti.volume_sep_inner_mem_eq_setLIntegral e he hK_meas.nullMeasurableSet hIm, hlin]
    exact (ENNReal.toReal_ofReal (setIntegral_nonneg hIm fun _ _ ↦ ENNReal.toReal_nonneg)).symm
  refine ⟨hφ_int, ?_, hI⟩
  simpa using hI MeasurableSet.univ

/-- Lower bound for a `1/k`-concave function on `[p, q]`: integrating from `p` to `t₀` gives at
least `((t₀ - p) / (k + 1)) * f t₀`. -/
private lemma integral_cone_lower_of_concaveOn_rpow {k : ℕ} (hk : 1 ≤ k) {p t₀ : ℝ}
    (hpt : p ≤ t₀) {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : IntegrableOn f (Icc p t₀))
    (hg_conc : ConcaveOn ℝ (Icc p t₀) (fun t ↦ (f t) ^ ((k : ℝ)⁻¹))) :
    ((t₀ - p) / ((k : ℝ) + 1)) * f t₀ ≤ ∫ t in Icc p t₀, f t := by
  rcases eq_or_lt_of_le hpt with rfl | hlt
  · simp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun t ↦ (f t) ^ ((k : ℝ)⁻¹)
  have hg_pow : ∀ t, g t ^ k = f t := fun t ↦ by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn t), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  have hp_mem : p ∈ Icc p t₀ := left_mem_Icc.mpr hlt.le
  have ht_mem : t₀ ∈ Icc p t₀ := right_mem_Icc.mpr hlt.le
  let h : ℝ → ℝ := fun t ↦ ((t - p) / (t₀ - p)) ^ k * f t₀
  have hle : ∀ t ∈ Icc p t₀, h t ≤ f t := fun t ht ↦ by
    have hθ_nn : 0 ≤ (t - p) / (t₀ - p) := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hlt).le
    have h1θ_nn : 0 ≤ 1 - (t - p) / (t₀ - p) :=
      sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 p))
    have hsum : (1 - (t - p) / (t₀ - p)) + (t - p) / (t₀ - p) = 1 := sub_add_cancel _ _
    have hcomb : (1 - (t - p) / (t₀ - p)) • p + ((t - p) / (t₀ - p)) • t₀ = t := by
      simp only [smul_eq_mul]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have hc := hg_conc.2 hp_mem ht_mem h1θ_nn hθ_nn hsum
    rw [hcomb] at hc
    simp only [smul_eq_mul] at hc
    have hgp_nn : 0 ≤ g p := Real.rpow_nonneg (hf_nn p) _
    have hgt_low : ((t - p) / (t₀ - p)) * g t₀ ≤ g t := by
      nlinarith [mul_nonneg h1θ_nn hgp_nn]
    calc h t
        = (((t - p) / (t₀ - p)) * g t₀) ^ k := by rw [mul_pow, hg_pow t₀]
      _ ≤ g t ^ k := pow_le_pow_left₀ (mul_nonneg hθ_nn (Real.rpow_nonneg (hf_nn t₀) _)) hgt_low k
      _ = f t := hg_pow t
  have hh_cont : Continuous h :=
    (((continuous_id.sub continuous_const).div_const (t₀ - p)).pow k).mul continuous_const
  have hint_h : ∫ t in Icc p t₀, h t = ((t₀ - p) / ((k : ℝ) + 1)) * f t₀ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
    let F : ℝ → ℝ := fun t ↦ ((t₀ - p) / ((k : ℝ) + 1)) * ((t - p) / (t₀ - p)) ^ (k + 1) * f t₀
    have hderiv : ∀ t ∈ uIcc p t₀, HasDerivAt F (h t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - p) / (t₀ - p)) (1 / (t₀ - p)) t :=
        ((hasDerivAt_id t).sub_const p).div_const (t₀ - p)
      have h2 : HasDerivAt (fun s : ℝ ↦ ((s - p) / (t₀ - p)) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * ((t - p) / (t₀ - p)) ^ k * (1 / (t₀ - p))) t := by
        convert h1.pow (k + 1) using 1
        simp
      have h3 := (h2.const_mul ((t₀ - p) / ((k : ℝ) + 1))).mul_const (f t₀)
      convert h3 using 1
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have htp : t₀ - p ≠ 0 := (sub_pos.mpr hlt).ne'
      dsimp only [h]
      push_cast
      field_simp [hk1, htp]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hh_cont.intervalIntegrable p t₀)]
    dsimp only [F]
    rw [sub_self, zero_div, zero_pow (Nat.succ_ne_zero k), div_self (sub_pos.mpr hlt).ne',
      one_pow]
    ring
  calc ((t₀ - p) / ((k : ℝ) + 1)) * f t₀
      = ∫ t in Icc p t₀, h t := hint_h.symm
    _ ≤ ∫ t in Icc p t₀, f t :=
        setIntegral_mono_on hh_cont.continuousOn.integrableOn_Icc hf_int measurableSet_Icc hle

/-- Symmetric lower bound for a `1/k`-concave function on `[t₀, q]`: integrating from `t₀` to `q`
gives at least `((q - t₀) / (k + 1)) * f t₀`. -/
private lemma integral_cone_lower_of_concaveOn_rpow_right {k : ℕ} (hk : 1 ≤ k) {t₀ q : ℝ}
    (htq : t₀ ≤ q) {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : IntegrableOn f (Icc t₀ q))
    (hg_conc : ConcaveOn ℝ (Icc t₀ q) (fun t ↦ (f t) ^ ((k : ℝ)⁻¹))) :
    ((q - t₀) / ((k : ℝ) + 1)) * f t₀ ≤ ∫ t in Icc t₀ q, f t := by
  let f' : ℝ → ℝ := fun t ↦ f (-t)
  have hf'_nn : ∀ t, 0 ≤ f' t := fun t ↦ hf_nn (-t)
  have hpre : Neg.neg ⁻¹' Icc t₀ q = Icc (-q) (-t₀) := by
    ext t
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hf'_int : IntegrableOn f' (Icc (-q) (-t₀)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Icc t₀ q) |>.mpr hf_int
    rw [hpre] at hmp
    exact hmp
  have hg'_conc : ConcaveOn ℝ (Icc (-q) (-t₀)) (fun t ↦ (f' t) ^ ((k : ℝ)⁻¹)) := by
    refine ⟨convex_Icc (-q) (-t₀), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxc : -x ∈ Icc t₀ q := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hyc : -y ∈ Icc t₀ q := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := hg_conc.2 hxc hyc ha hb hab
    have hneg : a • (-x) + b • (-y) = -(a • x + b • y) := by simp only [smul_eq_mul]; ring
    rw [hneg] at h
    exact h
  have hleft := integral_cone_lower_of_concaveOn_rpow hk (neg_le_neg htq) hf'_nn hf'_int hg'_conc
  have hint_eq : ∫ t in Icc (-q) (-t₀), f' t = ∫ t in Icc t₀ q, f t := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_neg htq), ← intervalIntegral.integral_of_le htq]
    simp [f']
  rw [hint_eq] at hleft
  simpa [f', neg_neg, sub_neg_eq_add, neg_add_eq_sub] using hleft

/-- **Double-cone hyperplane section bound**: for any full-dimensional convex body `K ⊆ E`, unit
vector `u` (`‖u‖ = 1`), and real height `b`,
`volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ K} ≤ Module.finrank ℝ E * volume.real K / width K u`.
Works in every dimension `d ≥ 1`. -/
private lemma volumeReal_hyperplaneSection_le_finrank_mul_div_width [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {u : E} (hu : ‖u‖ = 1) (b : ℝ) :
    volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ K} ≤
      (Module.finrank ℝ E : ℝ) * volume.real K / width K u := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hw_pos : 0 < width K u := hK.width_pos_of_norm_eq_one hu
  have hK_bdd : Bornology.IsBounded K := hK.isBounded
  have hK_meas : MeasurableSet K := hK.measurableSet
  let I : Set ℝ := (fun x : E ↦ ⟪u, x⟫) '' K
  have hI_eq : I = Icc (sInf I) (sSup I) :=
    eq_Icc_of_connected_compact
      ⟨hK.nonempty.image _, (hK.convex.linear_image (innerₛₗ ℝ u)).isPreconnected⟩
      (hK.isCompact.image (continuous_const.inner continuous_id))
  set p := sInf I
  set q := sSup I
  have hw_eq : width K u = q - p := by rw [width_def]
  by_cases hb : b ∈ Icc p q
  · obtain ⟨hφ_int, hφ_tot, _⟩ := section_profile_cavalieri hK_bdd hK_meas hu
    let φ : ℝ → ℝ := fun t ↦ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K}
    have hφ_nn : ∀ t, 0 ≤ φ t := fun _ ↦ ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hd with hd1 | hd2
    · have hfin1 : Module.finrank ℝ E = 1 := hd1.symm
      have hspan_top : (ℝ ∙ u) = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| by
          rw [finrank_span_singleton (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)), hfin1]
      have hsub_orth : Subsingleton (ℝ ∙ u)ᗮ := by
        have hfr : Module.finrank ℝ (ℝ ∙ u)ᗮ = 0 := by
          have := Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one (𝕜 := ℝ)
            (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))
          omega
        exact Module.finrank_zero_iff.mp hfr
      let c₀ : ℝ := volume.real (univ : Set (ℝ ∙ u)ᗮ)
      have hφ_le_c₀ : φ b ≤ c₀ := by
        refine ENNReal.toReal_mono (measure_ne_top volume univ) (measure_mono (subset_univ _))
      have hφ_eq_c₀ : ∀ t ∈ Ioo p q, φ t = c₀ := fun t ht ↦ by
        obtain ⟨x₁, hx₁, hinner₁⟩ := hI_eq ▸ Ioo_subset_Icc_self ht
        have hmem_t : t ∈ I := hI_eq ▸ Ioo_subset_Icc_self ht
        obtain ⟨x, hx, hxt⟩ := hmem_t
        have hx_eq : x = t • u := by
          have hx_span : x ∈ ℝ ∙ u := hspan_top ▸ Submodule.mem_top
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
          simp only [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hxt
          rw [hxt]
        have hsec : {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K} = univ := by
          ext y
          have hy0 : (y : E) = 0 := congrArg Subtype.val (Subsingleton.elim y 0)
          simp only [mem_ofPred_eq, hy0, zero_add, mem_univ, iff_true]
          exact hx_eq ▸ hx
        simp [φ, c₀, hsec]
      have hvol_eq : volume.real K = c₀ * (q - p) := by
        have hI_cc : ∫ t, φ t = ∫ t in Icc p q, φ t := by
          rw [← integral_indicator measurableSet_Icc]
          congr 1
          ext t
          by_cases ht : t ∈ Icc p q
          · simp [ht]
          · have hemp : {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K} = ∅ := by
              ext y
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
              intro hmem
              apply ht
              rw [← hI_eq]
              exact ⟨(y : E) + t • u, hmem, TauCeti.inner_add_smul u hu y t⟩
            simp [φ, ht, hemp]
        rw [← hφ_tot, hI_cc, integral_Icc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo hφ_eq_c₀, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo_of_le (hb.1.trans hb.2), mul_comm]
      rw [hfin1, hw_eq, hvol_eq, Nat.cast_one, one_mul, mul_div_cancel_right₀ _
        (by rw [← hw_eq]; exact hw_pos.ne')]
      exact hφ_le_c₀
    · set k : ℕ := Module.finrank ℝ E - 1
      have hk : 1 ≤ k := by omega
      have hk_add : (k : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
        have : k + 1 = Module.finrank ℝ E := by omega
        exact_mod_cast this
      have hφ_conc : ConcaveOn ℝ (Icc p q) (fun t ↦ (φ t) ^ ((k : ℝ)⁻¹)) := by
        have h := hK.convex.concaveOn_volume_real_hyperplaneSection_rpow hu
          (fun t ↦ (hK_bdd.volume_hyperplaneSection_lt_top u t).ne)
        rwa [← hI_eq]
      have hleft := integral_cone_lower_of_concaveOn_rpow hk hb.1 hφ_nn hφ_int.integrableOn
        ⟨convex_Icc p b, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦
          hφ_conc.2 (Icc_subset_Icc le_rfl hb.2 hx) (Icc_subset_Icc le_rfl hb.2 hy) hc₁ hc₂ hsum⟩
      have hright := integral_cone_lower_of_concaveOn_rpow_right hk hb.2 hφ_nn hφ_int.integrableOn
        ⟨convex_Icc b q, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦
          hφ_conc.2 (Icc_subset_Icc hb.1 le_rfl hx) (Icc_subset_Icc hb.1 le_rfl hy) hc₁ hc₂ hsum⟩
      have hsplit : (∫ t in Icc p b, φ t) + (∫ t in Icc b q, φ t) = ∫ t in Icc p q, φ t := by
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.1,
          ← intervalIntegral.integral_of_le hb.2,
          ← intervalIntegral.integral_of_le (hb.1.trans hb.2)]
        exact intervalIntegral.integral_add_adjacent_intervals
          hφ_int.integrableOn.intervalIntegrable hφ_int.integrableOn.intervalIntegrable
      have hI_le_tot : ∫ t in Icc p q, φ t ≤ ∫ t, φ t :=
        setIntegral_le_integral hφ_int (ae_of_all _ hφ_nn)
      have hsum : ((q - p) / ((k : ℝ) + 1)) * φ b ≤ volume.real K := by
        have h1 : ((b - p) / ((k : ℝ) + 1)) * φ b + ((q - b) / ((k : ℝ) + 1)) * φ b =
            ((q - p) / ((k : ℝ) + 1)) * φ b := by ring
        linarith [hφ_tot]
      rw [hk_add, ← hw_eq] at hsum
      have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
      have hsum' : φ b * width K u / (Module.finrank ℝ E : ℝ) ≤ volume.real K := by
        linarith [show width K u / (Module.finrank ℝ E : ℝ) * φ b =
          φ b * width K u / (Module.finrank ℝ E : ℝ) by ring]
      rw [le_div_iff₀ hw_pos]
      have hmul := (div_le_iff₀ hd_pos).mp hsum'
      nlinarith
  · have hemp : {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ K} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hmem
      apply hb
      rw [← hI_eq]
      exact ⟨(y : E) + b • u, hmem, TauCeti.inner_add_smul u hu y b⟩
    simp only [hemp, measureReal_empty]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hw_pos.le

/-- **Approximate Grünbaum Inequality (Bertsimas–Vempala 2004; Bubeck–Eldan–Lee–Singh 2020)**:
for any full-dimensional convex body `K ⊆ E` in a nontrivial finite-dimensional real inner product
space `E`, unit vector `u` (`‖u‖ = 1`), and `t ≥ 0`,
`Real.exp (-1) - 2 * t * (Module.finrank ℝ E + 1) / width K u ≤`
`volume.real (K ∩ {x | t ≤ ⟪u, x - centroid K⟫}) / volume.real K`. -/
theorem approx_grunbaum_halfspace_volume_ratio [Nontrivial E] {K : Set E} (hK : IsConvexBody K)
    {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-1) - 2 * t * ((Module.finrank ℝ E : ℝ) + 1) / width K u ≤
      volume.real (K ∩ {x | t ≤ ⟪u, x - centroid K⟫}) / volume.real K := by
  have hvol_pos : 0 < volume.real K := hK.volumeReal_pos
  have hw_pos : 0 < width K u := hK.width_pos_of_norm_eq_one hu
  have hd_le : (Module.finrank ℝ E : ℝ) ≤ 2 * ((Module.finrank ℝ E : ℝ) + 1) := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  let c₀ : ℝ := ⟪u, centroid K⟫
  let A : Set E := K ∩ {x | t ≤ ⟪u, x - centroid K⟫}
  let B : Set E := K ∩ {x | ⟪u, x - centroid K⟫ ∈ Ico 0 t}
  let H₀ : Set E := K ∩ {x | 0 ≤ ⟪u, x - centroid K⟫}
  have hsub : H₀ ⊆ A ∪ B := by
    intro x hx
    rcases le_or_gt t ⟪u, x - centroid K⟫ with hxt | hxt
    · exact Or.inl ⟨hx.1, hxt⟩
    · exact Or.inr ⟨hx.1, ⟨hx.2, hxt⟩⟩
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top hK.volume_ne_top (measure_mono inter_subset_left)
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top hK.volume_ne_top (measure_mono inter_subset_left)
  have hH_le : volume.real H₀ ≤ volume.real A + volume.real B := by
    have hm1 : volume H₀ ≤ volume (A ∪ B) := measure_mono hsub
    have hm2 : volume (A ∪ B) ≤ volume A + volume B := measure_union_le A B
    have hm : volume H₀ ≤ volume A + volume B := hm1.trans hm2
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_fin, hB_fin⟩) hm
    rw [ENNReal.toReal_add hA_fin hB_fin] at hto
    exact hto
  obtain ⟨hφ_int, _, hφ_part⟩ := section_profile_cavalieri hK.isBounded hK.measurableSet hu
  let φ : ℝ → ℝ := fun s ↦ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + s • u ∈ K}
  have hB_eq : B = {x ∈ K | ⟪u, x⟫ ∈ Ico c₀ (c₀ + t)} := by
    ext x
    simp only [B, mem_inter_iff, mem_ofPred_eq, inner_sub_right, c₀]
    constructor
    · rintro ⟨hxK, hx0, hxt⟩
      exact ⟨hxK, by linarith, by linarith⟩
    · rintro ⟨hxK, hx0, hxt⟩
      exact ⟨hxK, by linarith, by linarith⟩
  have hB_int : volume.real B = ∫ s in Ico c₀ (c₀ + t), φ s := by
    rw [hB_eq, ← hφ_part measurableSet_Ico]
  have hB_bound : volume.real B ≤ t * ((Module.finrank ℝ E : ℝ) * volume.real K / width K u) := by
    rw [hB_int]
    have hle_const : ∫ s in Ico c₀ (c₀ + t), φ s ≤
        ∫ _s in Ico c₀ (c₀ + t), ((Module.finrank ℝ E : ℝ) * volume.real K / width K u) :=
      setIntegral_mono_on hφ_int.integrableOn (integrableOn_const (by simp)) measurableSet_Ico
        fun s _ ↦ volumeReal_hyperplaneSection_le_finrank_mul_div_width hK hu s
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, add_sub_cancel_left,
      max_eq_left ht] at hle_const
    exact hle_const
  have hratio_B : volume.real B / volume.real K ≤ t * (Module.finrank ℝ E : ℝ) / width K u := by
    rw [div_le_iff₀ hvol_pos]
    calc volume.real B
        ≤ t * ((Module.finrank ℝ E : ℝ) * volume.real K / width K u) := hB_bound
      _ = t * (Module.finrank ℝ E : ℝ) / width K u * volume.real K := by ring
  have hgrun := grunbaum_halfspace_volume_ratio_exp_neg_one hK hu
  have hsplit : volume.real H₀ / volume.real K ≤
      volume.real A / volume.real K + volume.real B / volume.real K := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hH_le hvol_pos.le
  have hsharp : Real.exp (-1) - t * (Module.finrank ℝ E : ℝ) / width K u ≤
      volume.real A / volume.real K := by
    linarith
  have hmono : 2 * t * ((Module.finrank ℝ E : ℝ) + 1) / width K u ≥
      t * (Module.finrank ℝ E : ℝ) / width K u := by
    refine div_le_div_of_nonneg_right ?_ hw_pos.le
    calc t * (Module.finrank ℝ E : ℝ)
        ≤ t * (2 * ((Module.finrank ℝ E : ℝ) + 1)) := mul_le_mul_of_nonneg_left hd_le ht
      _ = 2 * t * ((Module.finrank ℝ E : ℝ) + 1) := by ring
  linarith

end ApproxGrunbaum

/-! ### Hyperplane and near-centroid Minkowski ball contraction -/

section BallNeighborhoodContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Adding a scaled closed unit ball `r • Metric.closedBall 0 1` (`0 ≤ r`) to a full-dimensional
convex body produces a full-dimensional convex body. -/
private lemma isConvexBody_add_closedBall {K : Set E} (hK : IsConvexBody K) (r : ℝ) :
    IsConvexBody (K + r • Metric.closedBall (0 : E) 1) :=
  hK.add_of_convex_isCompact_nonempty ((convex_closedBall (0 : E) 1).smul r)
    ((isCompact_closedBall (0 : E) 1).smul r) (Metric.nonempty_closedBall.mpr zero_le_one).smul_set

/-- **Cone cross-section bound for Minkowski ball neighborhoods (Bubeck–Eldan–Lee–Singh 2020)**:
for any full-dimensional convex body `K ⊆ E` in a nontrivial finite-dimensional real inner product
space `E`, unit vector `u` (`‖u‖ = 1`), real height `b`, and `r ≥ 0`,
`volume.real ((K ∩ {x | ⟪x, u⟫ = b}) + r • Metric.closedBall 0 1) ≤`
`(2 * r * Module.finrank ℝ E / width K u) * volume.real (K + r • Metric.closedBall 0 1)`. -/
theorem volumeReal_inter_hyperplane_add_closedBall_le [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) {u : E} (hu : ‖u‖ = 1) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((K ∩ {x | ⟪x, u⟫ = b}) + r • Metric.closedBall (0 : E) 1) ≤
      (2 * r * (Module.finrank ℝ E : ℝ) / width K u) *
        volume.real (K + r • Metric.closedBall (0 : E) 1) := by
  let L : Set E := K + r • Metric.closedBall (0 : E) 1
  have hL : IsConvexBody L := isConvexBody_add_closedBall hK r
  have hwK_pos : 0 < width K u := hK.width_pos_of_norm_eq_one hu
  have hwKL : width K u ≤ width L u :=
    width_le_width_add_closedBall hK.convex hK.isCompact hK.nonempty hr u
  let S : Set E := (K ∩ {x | ⟪x, u⟫ = b}) + r • Metric.closedBall (0 : E) 1
  have hS_compact : IsCompact S :=
    (hK.isCompact.inter_right (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const)).add ((isCompact_closedBall (0 : E) 1).smul r)
  have hS_bdd : Bornology.IsBounded S := hS_compact.isBounded
  have hS_meas : MeasurableSet S := hS_compact.isClosed.measurableSet
  obtain ⟨hS_int, hS_tot, hS_part⟩ := section_profile_cavalieri hS_bdd hS_meas hu
  let φS : ℝ → ℝ := fun t ↦ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ S}
  have hS_slice_sub : ∀ t : ℝ,
      {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ S} ⊆ {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} := by
    intro t y hy
    rcases hy with ⟨x, ⟨hxK, hxb⟩, _, ⟨z, hz, rfl⟩, hy_eq⟩
    change x + r • z = (y : E) + t • u at hy_eq
    have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    let z_perp : E := z - ⟪u, z⟫ • u
    have hz_perp_norm : ‖z_perp‖ ≤ 1 := by
      have hpyth : ‖z_perp‖ ^ 2 + ⟪u, z⟫ ^ 2 = ‖z‖ ^ 2 := by
        have hinner_orth : ⟪z_perp, ⟪u, z⟫ • u⟫ = 0 := by
          dsimp only [z_perp]
          rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm z u]
          simp [real_inner_comm]
        have hadd : z_perp + ⟪u, z⟫ • u = z := sub_add_cancel z (⟪u, z⟫ • u)
        have hsq := norm_add_sq_real z_perp (⟪u, z⟫ • u)
        rw [hadd, hinner_orth, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs] at hsq
        linarith
      have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hz_norm]
      have hsq : ‖z_perp‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ⟪u, z⟫, hz_sq]
      exact (sq_le_sq₀ (norm_nonneg z_perp) zero_le_one).mp hsq
    have hinner_x : ⟪u, x⟫ = b := by rw [real_inner_comm]; exact hxb
    have ht_eq : t = b + r * ⟪u, z⟫ := by
      have := congrArg (fun w : E ↦ ⟪u, w⟫) hy_eq
      rw [TauCeti.inner_add_smul u hu y t, inner_add_right, inner_smul_right, hinner_x] at this
      exact this.symm
    have hy_sum : (y : E) + b • u = x + r • z_perp := by
      have heq1 : (y : E) + t • u = (y : E) + b • u + (r * ⟪u, z⟫) • u := by
        rw [ht_eq, add_smul]
        abel
      have heq2 : x + r • z = x + r • z_perp + (r * ⟪u, z⟫) • u := by
        dsimp only [z_perp]
        rw [smul_sub, smul_smul]
        abel
      have heq3 := hy_eq.trans heq1
      rw [heq2] at heq3
      exact (add_right_cancel heq3).symm
    refine ⟨x, hxK, r • z_perp, ⟨z_perp, by simpa [Metric.mem_closedBall, dist_zero_right] using
      hz_perp_norm, rfl⟩, hy_sum.symm⟩
  have hS_supp : ∀ t : ℝ, (y : (ℝ ∙ u)ᗮ) → (y : E) + t • u ∈ S → t ∈ Icc (b - r) (b + r) := by
    intro t y hy
    rcases hy with ⟨x, ⟨_, hxb⟩, _, ⟨z, hz, rfl⟩, hy_eq⟩
    change x + r • z = (y : E) + t • u at hy_eq
    have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hinner_x : ⟪u, x⟫ = b := by rw [real_inner_comm]; exact hxb
    have ht_eq : t - b = r * ⟪u, z⟫ := by
      have := congrArg (fun w : E ↦ ⟪u, w⟫) hy_eq
      rw [TauCeti.inner_add_smul u hu y t, inner_add_right, inner_smul_right, hinner_x] at this
      linarith
    have habs : |t - b| ≤ r := by
      rw [ht_eq, abs_mul, abs_of_nonneg hr]
      calc r * |⟪u, z⟫| ≤ r * (‖u‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u z) hr
        _ = r * ‖z‖ := by rw [hu, one_mul]
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hz_norm hr
        _ = r := mul_one r
    exact abs_sub_le_iff.mp habs |>.symm |> fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hφS_eq_zero : ∀ t : ℝ, t ∉ Icc (b - r) (b + r) → φS t = 0 := fun t ht ↦ by
    have hemp : {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ S} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      exact ht (hS_supp t y hy)
    simp [φS, hemp]
  have hL_fin : volume {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} ≠ ⊤ :=
    (hL.isBounded.volume_hyperplaneSection_lt_top u b).ne
  have hφS_le : ∀ t : ℝ, φS t ≤ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} := fun t ↦
    ENNReal.toReal_mono hL_fin (measure_mono (hS_slice_sub t))
  have hS_vol_Icc : volume.real S = ∫ t in Icc (b - r) (b + r), φS t := by
    rw [← hS_tot, ← integral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Icc (b - r) (b + r)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      exact hφS_eq_zero t ht
  have hS_le_slab : volume.real S ≤
      (2 * r) * volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} := by
    rw [hS_vol_Icc]
    have hle := setIntegral_mono_on (s := Icc (b - r) (b + r)) hS_int.integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc (fun t _ ↦ hφS_le t)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hle
    calc ∫ t in Icc (b - r) (b + r), φS t
        ≤ (b + r - (b - r)) * volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} := hle
      _ = (2 * r) * volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} := by ring_nf
  have hL_sec := volumeReal_hyperplaneSection_le_finrank_mul_div_width hL hu b
  have hL_sec_K : volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} ≤
      (Module.finrank ℝ E : ℝ) * volume.real L / width K u :=
    hL_sec.trans (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      hwK_pos hwKL)
  calc volume.real S
      ≤ (2 * r) * volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + b • u ∈ L} := hS_le_slab
    _ ≤ (2 * r) * ((Module.finrank ℝ E : ℝ) * volume.real L / width K u) :=
        mul_le_mul_of_nonneg_left hL_sec_K (by positivity)
    _ = (2 * r * (Module.finrank ℝ E : ℝ) / width K u) * volume.real L := by ring

/-- Hyperplane `{x : E | ⟪u, x - c⟫ = t}` has zero Haar measure when `‖u‖ = 1`. -/
private lemma volume_shifted_hyperplane_eq_zero {u : E} (hu : ‖u‖ = 1) (c : E) (t : ℝ) :
    volume {x : E | ⟪u, x - c⟫ = t} = 0 := by
  have hsub : {x : E | ⟪u, x - c⟫ = t} = (c + t • u) +ᵥ ((ℝ ∙ u)ᗮ : Set E) := by
    ext x
    simp only [mem_ofPred_eq, mem_vadd_set, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, vadd_eq_add]
    constructor
    · intro hx
      refine ⟨x - (c + t • u), ?_, by abel⟩
      rw [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
        one_pow, mul_one]
      have hx' : ⟪u, x⟫ - ⟪u, c⟫ = t := by rwa [inner_sub_right] at hx
      linarith
    · rintro ⟨y, hy, rfl⟩
      have heq : c + t • u + y - c = y + t • u := by abel
      rw [heq, inner_add_right, hy, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
  have hne_top : (ℝ ∙ u)ᗮ ≠ ⊤ := by
    intro htop
    have hmem : u ∈ (ℝ ∙ u)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, hu] at hmem
    norm_num at hmem
  rw [hsub, measure_vadd]
  exact Measure.addHaar_submodule volume (ℝ ∙ u)ᗮ hne_top

/-- **Near-centroid halfspace Minkowski ball contraction (Bubeck–Eldan–Lee–Singh 2020)**:
let `K ⊆ E` be a full-dimensional convex body in a nontrivial finite-dimensional real inner product
space `E`, `u` a unit vector (`‖u‖ = 1`), `r ≥ 0`, `b : ℝ`, and
`c = centroid (K + r • Metric.closedBall 0 1)`. If both
`r ≤ width K u / (16 * Real.exp 1 * Module.finrank ℝ E)` and
`|b| ≤ width K u / (16 * Real.exp 1 * Module.finrank ℝ E)`, then
`volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫}) + r • Metric.closedBall 0 1) ≤`
`(9 / 10 : ℝ) * volume.real (K + r • Metric.closedBall 0 1)`. -/
theorem volumeReal_inter_halfspace_add_closedBall_le [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) {u : E} (hu : ‖u‖ = 1) (b : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hr_le : r ≤ width K u / (16 * Real.exp 1 * (Module.finrank ℝ E : ℝ)))
    (hb_le : |b| ≤ width K u / (16 * Real.exp 1 * (Module.finrank ℝ E : ℝ))) :
    let c : E := centroid (K + r • Metric.closedBall (0 : E) 1)
    volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫}) + r • Metric.closedBall (0 : E) 1) ≤
      (9 / 10 : ℝ) * volume.real (K + r • Metric.closedBall (0 : E) 1) := by
  intro c
  let L : Set E := K + r • Metric.closedBall (0 : E) 1
  have hL : IsConvexBody L := isConvexBody_add_closedBall hK r
  have hL_vol_pos : 0 < volume.real L := hL.volumeReal_pos
  have hwK_pos : 0 < width K u := hK.width_pos_of_norm_eq_one hu
  have hwKL : width K u ≤ width L u :=
    width_le_width_add_closedBall hK.convex hK.isCompact hK.nonempty hr u
  have hwL_pos : 0 < width L u := hwK_pos.trans_le hwKL
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  let t : ℝ := |b| + r
  have ht_nn : 0 ≤ t := add_nonneg (abs_nonneg b) hr
  have hS_sub : (K ∩ {x | -b ≤ ⟪u, x - c⟫}) + r • Metric.closedBall (0 : E) 1 ⊆
      L ∩ {y | -t ≤ ⟪u, y - c⟫} := by
    rintro y ⟨x, ⟨hxK, hxb⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    refine ⟨⟨x, hxK, r • z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
    have hrz : -r ≤ ⟪u, r • z⟫ := by
      have habs : |⟪u, r • z⟫| ≤ r := by
        rw [inner_smul_right, abs_mul, abs_of_nonneg hr]
        calc r * |⟪u, z⟫| ≤ r * (‖u‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u z) hr
          _ = r * ‖z‖ := by rw [hu, one_mul]
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left hz_norm hr
          _ = r := mul_one r
      linarith [neg_abs_le ⟪u, r • z⟫]
    have heq : ⟪u, x + r • z - c⟫ = ⟪u, x - c⟫ + ⟪u, r • z⟫ := by
      rw [show x + r • z - c = (x - c) + r • z by abel, inner_add_right]
    have hxb' : -b ≤ ⟪u, x - c⟫ := hxb
    have hb_neg : -|b| ≤ -b := neg_le_neg (le_abs_self b)
    change -(|b| + r) ≤ ⟪u, x + r • z - c⟫
    linarith
  have hS_vol_le : volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫}) + r • Metric.closedBall (0 : E) 1) ≤
      volume.real (L ∩ {y | -t ≤ ⟪u, y - c⟫}) :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top hL.volume_ne_top (measure_mono inter_subset_left))
      (measure_mono hS_sub)
  let A : Set E := L ∩ {y | -t ≤ ⟪u, y - c⟫}
  let B : Set E := L ∩ {y | t ≤ ⟪-u, y - c⟫}
  have hAB_union : A ∪ B = L := by
    ext y
    simp only [A, B, mem_union, mem_inter_iff, mem_ofPred_eq, inner_neg_left]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hy ↦
      (le_total (-t) ⟪u, y - c⟫).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, by linarith⟩)⟩
  have hAB_inter : volume (A ∩ B) = 0 := by
    have hsub : A ∩ B ⊆ {y : E | ⟪u, y - c⟫ = -t} := by
      intro y ⟨hA, hB⟩
      have h1 : -t ≤ ⟪u, y - c⟫ := hA.2
      have h2 : t ≤ -⟪u, y - c⟫ := by
        have hB2 : t ≤ ⟪-u, y - c⟫ := hB.2
        rwa [inner_neg_left] at hB2
      change ⟪u, y - c⟫ = -(|b| + r)
      change -(|b| + r) ≤ ⟪u, y - c⟫ at h1
      change |b| + r ≤ -⟪u, y - c⟫ at h2
      linarith
    exact measure_mono_null hsub (volume_shifted_hyperplane_eq_zero hu c (-t))
  have hB_meas : MeasurableSet B := by
    have hcont : Continuous (fun y : E ↦ ⟪-u, y - c⟫) :=
      continuous_const.inner (continuous_id.sub continuous_const)
    exact hL.measurableSet.inter (isClosed_le continuous_const hcont).measurableSet
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top hL.volume_ne_top (measure_mono inter_subset_left)
  have hB_fin : volume B ≠ ⊤ :=
    ne_top_of_le_ne_top hL.volume_ne_top (measure_mono inter_subset_left)
  have hsum_AB : volume.real A + volume.real B = volume.real L := by
    have h := measure_union_add_inter (μ := volume) A hB_meas
    rw [hAB_union, hAB_inter, add_zero] at h
    have hreal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add hA_fin hB_fin] at hreal
    exact hreal.symm
  -- Sharp lower bound on `volume.real B / volume.real L`:
  have hnu : ‖-u‖ = 1 := by simpa using hu
  have hgrun_B := grunbaum_halfspace_volume_ratio_exp_neg_one hL hnu
  let c₀ : ℝ := ⟪-u, c⟫
  let H₀ : Set E := L ∩ {y | 0 ≤ ⟪-u, y - c⟫}
  let Bstrip : Set E := L ∩ {y | ⟪-u, y - c⟫ ∈ Ico 0 t}
  have hH₀_sub : H₀ ⊆ B ∪ Bstrip := by
    intro y hy
    rcases le_or_gt t ⟪-u, y - c⟫ with hyt | hyt
    · exact Or.inl ⟨hy.1, hyt⟩
    · exact Or.inr ⟨hy.1, ⟨hy.2, hyt⟩⟩
  have hBstrip_fin : volume Bstrip ≠ ⊤ :=
    ne_top_of_le_ne_top hL.volume_ne_top (measure_mono inter_subset_left)
  have hH₀_le : volume.real H₀ ≤ volume.real B + volume.real Bstrip := by
    have hm1 : volume H₀ ≤ volume (B ∪ Bstrip) := measure_mono hH₀_sub
    have hm2 : volume (B ∪ Bstrip) ≤ volume B + volume Bstrip := measure_union_le B Bstrip
    have hm : volume H₀ ≤ volume B + volume Bstrip := hm1.trans hm2
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB_fin, hBstrip_fin⟩) hm
    rw [ENNReal.toReal_add hB_fin hBstrip_fin] at hto
    exact hto
  obtain ⟨hφ_int, _, hφ_part⟩ := section_profile_cavalieri hL.isBounded hL.measurableSet hnu
  let φL : ℝ → ℝ := fun s ↦ volume.real {y : (ℝ ∙ (-u))ᗮ | (y : E) + s • (-u) ∈ L}
  have hBstrip_eq : Bstrip = {y ∈ L | ⟪-u, y⟫ ∈ Ico c₀ (c₀ + t)} := by
    ext y
    simp only [Bstrip, mem_inter_iff, mem_ofPred_eq, inner_sub_right, c₀]
    constructor
    · rintro ⟨hyL, hy0, hyt⟩; exact ⟨hyL, by linarith, by linarith⟩
    · rintro ⟨hyL, hy0, hyt⟩; exact ⟨hyL, by linarith, by linarith⟩
  have hBstrip_bound :
      volume.real Bstrip ≤ t * ((Module.finrank ℝ E : ℝ) * volume.real L / width L (-u)) := by
    rw [hBstrip_eq, ← hφ_part measurableSet_Ico]
    have hle_const := setIntegral_mono_on (s := Ico c₀ (c₀ + t)) hφ_int.integrableOn
      (integrableOn_const (by simp)) measurableSet_Ico fun s _ ↦
      volumeReal_hyperplaneSection_le_finrank_mul_div_width hL hnu s
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, add_sub_cancel_left,
      max_eq_left ht_nn] at hle_const
    exact hle_const
  have hwL_neg : width L (-u) = width L u := width_neg_right L u
  have ht_bound : t ≤ width K u / (8 * Real.exp 1 * (Module.finrank ℝ E : ℝ)) := by
    calc t = |b| + r := rfl
      _ ≤ width K u / (16 * Real.exp 1 * (Module.finrank ℝ E : ℝ)) +
            width K u / (16 * Real.exp 1 * (Module.finrank ℝ E : ℝ)) := add_le_add hb_le hr_le
      _ = width K u / (8 * Real.exp 1 * (Module.finrank ℝ E : ℝ)) := by ring
  have hstrip_div : volume.real Bstrip / volume.real L ≤ 1 / (8 * Real.exp 1) := by
    calc volume.real Bstrip / volume.real L
        ≤ t * (Module.finrank ℝ E : ℝ) / width L (-u) := by
          rw [div_le_iff₀ hL_vol_pos]
          calc volume.real Bstrip
              ≤ t * ((Module.finrank ℝ E : ℝ) * volume.real L / width L (-u)) := hBstrip_bound
            _ = t * (Module.finrank ℝ E : ℝ) / width L (-u) * volume.real L := by ring
      _ ≤ (width K u / (8 * Real.exp 1 * (Module.finrank ℝ E : ℝ))) *
            (Module.finrank ℝ E : ℝ) / width K u := by
          rw [hwL_neg]
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right ht_bound hd_pos.le) hwK_pos hwKL
      _ = 1 / (8 * Real.exp 1) := by
          field_simp [hwK_pos.ne', hd_pos.ne', (Real.exp_pos 1).ne']
  have hB_low : (7 / (8 * Real.exp 1)) * volume.real L ≤ volume.real B := by
    have h1 : Real.exp (-1) - 1 / (8 * Real.exp 1) ≤ volume.real B / volume.real L := by
      have hH_ratio : Real.exp (-1) ≤ volume.real H₀ / volume.real L := hgrun_B
      have hsplit : volume.real H₀ / volume.real L ≤
          volume.real B / volume.real L + volume.real Bstrip / volume.real L := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hH₀_le hL_vol_pos.le
      linarith
    have h2 : Real.exp (-1) - 1 / (8 * Real.exp 1) = 7 / (8 * Real.exp 1) := by
      rw [Real.exp_neg, ← one_div]
      field_simp [(Real.exp_pos 1).ne']
      ring
    rw [h2, le_div_iff₀ hL_vol_pos] at h1
    exact h1
  have hexp_bound : (1 / 10 : ℝ) ≤ 7 / (8 * Real.exp 1) := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hB_tenth : (1 / 10 : ℝ) * volume.real L ≤ volume.real B :=
    (mul_le_mul_of_nonneg_right hexp_bound hL_vol_pos.le).trans hB_low
  linarith

end BallNeighborhoodContraction

/-! ### Concrete witnesses -/

section ConcreteWitnesses

/-- Directional width of a closed interval `Icc a b` (`a ≤ b`) in `ℝ` along `u : ℝ` equals
`|u| * (b - a)`. -/
theorem width_Icc {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    width (Icc a b) u = |u| * (b - a) := by
  have himg_one : (fun x : ℝ ↦ ⟪(1 : ℝ), x⟫) '' Icc a b = Icc a b := by
    ext t; simp
  have h1 : width (Icc a b) (1 : ℝ) = b - a := by
    rw [width_def, himg_one, csSup_Icc hab, csInf_Icc hab]
  have hsmul : width (Icc a b) (u • (1 : ℝ)) = |u| * width (Icc a b) 1 :=
    width_smul_right (Metric.isBounded_Icc a b) u 1
  simpa [h1] using hsmul

/-- Concrete 1D witness on `Icc (-1 : ℝ) 1 ⊂ ℝ` at offset `t = 1 / 10` instantiating
`Convex.approx_grunbaum_halfspace_volume_ratio`. -/
theorem witness_approx_grunbaum_Icc :
    Real.exp (-1) - 2 * (1 / 10 : ℝ) * ((Module.finrank ℝ ℝ : ℝ) + 1) /
        width (Icc (-1 : ℝ) 1) (1 : ℝ) ≤
      volume.real (Icc (-1 : ℝ) 1 ∩
          {x | (1 / 10 : ℝ) ≤ ⟪(1 : ℝ), x - centroid (Icc (-1 : ℝ) 1)⟫}) /
        volume.real (Icc (-1 : ℝ) 1) := by
  have hK : IsConvexBody (Icc (-1 : ℝ) 1) := by
    refine ⟨convex_Icc (-1) 1, isCompact_Icc, ⟨0, ?_⟩⟩
    rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  exact approx_grunbaum_halfspace_volume_ratio hK (by norm_num) (by norm_num)

/-- Concrete 2D witness on the closed unit ball `Metric.closedBall 0 1 ⊂ EuclideanSpace ℝ (Fin 2)`
instantiating `Convex.volumeReal_inter_halfspace_add_closedBall_le`. -/
theorem witness_volumeReal_inter_halfspace_add_closedBall_le_closedBall :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let r : ℝ := 1 / (32 * Real.exp 1)
    let b : ℝ := 1 / (32 * Real.exp 1)
    let c : EuclideanSpace ℝ (Fin 2) :=
      centroid (K + r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫}) +
        r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
      (9 / 10 : ℝ) * volume.real (K + r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro K u r b c
  have hK : IsConvexBody K := isConvexBody_closedBall 0 one_pos
  have hu : ‖u‖ = 1 := by simp [u]
  have hr : 0 ≤ r := by positivity
  have hrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hw : width K u = 2 := by
    rw [show K = Metric.closedBall 0 1 from rfl, width_closedBall 0 zero_le_one u, hu]
    norm_num
  have hr_le : r ≤ width K u /
      (16 * Real.exp 1 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) := by
    rw [hw, hrank]
    dsimp only [r]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hb_le : |b| ≤ width K u /
      (16 * Real.exp 1 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ b), hw, hrank]
    dsimp only [b]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact volumeReal_inter_halfspace_add_closedBall_le hK hu b hr hr_le hb_le

end ConcreteWitnesses

end Convex
