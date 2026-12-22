module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Symmetrization.Basic

import PaperLib.Geometry.Convex.ConvexJoin
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff

/-!
# Support-Function Sphere Isometry, Nikodým Metric, and Hausdorff–Nikodým Equivalence

This module develops the metric, measure-theoretic, and topological bridges between the Hausdorff
metric, the support-function uniform norm on the unit sphere, and the Nikodým symmetric-difference
distance on `ConvexBody E` in finite-dimensional real inner product spaces:

- **Support-function sphere isometry**: restricting `ConvexBody.innerSupportFun` to the unit
  sphere `Metric.sphere (0 : E) 1` (`ConvexBody.innerSupportFunSphere`) gives an isometry into
  `C(Metric.sphere (0 : E) 1, ℝ)` (`ConvexBody.dist_eq_sSup_sphere_abs_innerSupportFun_sub`,
  `ConvexBody.dist_eq_norm_innerSupportFunSphere_sub`, `ConvexBody.isometry_innerSupportFunSphere`).
- **Nikodým distance and Steiner contraction**:
  `ConvexBody.nikodymDist K L = volume.real ((K : Set E) ∆ L)` is a symmetric, subadditive
  pseudometric on `ConvexBody E` satisfying nested equality, scaling homogeneity, equal-volume
  halving, and `1`-Lipschitz contraction under Steiner symmetrization
  (`ConvexBody.nikodymDist_steinerSymmetral_le`,
  `ConvexBody.nikodymDist_iteratedSteinerSymmetral_le`).
- **Minkowski coordinate-slab comparison (`d_N ≤ C(d, R) * d_H`)**: telescoping `d` axial
  segments along `stdOrthonormalBasis ℝ E` via orthogonal-slice Fubini gives an explicit uniform
  Lipschitz bound `ConvexBody.nikodymDist_le_mul_dist` and Hausdorff continuity of `volume.real`
  and `nikodymDist`.
- **Dimension-general cap comparison (`d_H ≤ C(d) * d_N^(2/(d+1))`)**: a coordinate-free
  orthogonal-slice cap volume lower bound works uniformly for every positive dimension `d ≥ 1`,
  yielding `ConvexBody.dist_closedBall_one_le_mul_nikodymDist_rpow` and its rescaled positive-volume
  form `ConvexBody.hausdorffDist_closedBall_le_mul_nikodymDist_rpow`.
- **Measurability, separability, and topology equivalence**: canonical `SecondCountableTopology`,
  `SeparableSpace`, `MeasurableSpace`, and `BorelSpace` instances on `ConvexBody E` (via
  `ConvexBody.isClosedEmbedding_toNonemptyCompacts`), Hausdorff–Nikodým convergence and topology
  equivalence on full-dimensional bodies `{K : ConvexBody E // (interior (K : Set E)).Nonempty}`,
  and `[Nontrivial]` non-vacuity and sharpness witnesses showing that distinct null-volume
  segments have zero Nikodým distance.

## Main declarations

- `ConvexBody.innerSupportFunSphere`, `ConvexBody.dist_eq_sSup_sphere_abs_innerSupportFun_sub`,
  `ConvexBody.dist_eq_norm_innerSupportFunSphere_sub`,
  `ConvexBody.isometry_innerSupportFunSphere`: support-function isometry on the unit sphere.
- `ConvexBody.nikodymDist`, `ConvexBody.nikodymDist_self`, `ConvexBody.nikodymDist_comm`,
  `ConvexBody.nikodymDist_triangle`, `ConvexBody.nikodymDist_of_le`,
  `ConvexBody.nikodymDist_smul`, `ConvexBody.nikodymDist_eq_two_mul_sdiff`,
  `ConvexBody.nikodymDist_steinerSymmetral_le`,
  `ConvexBody.nikodymDist_iteratedSteinerSymmetral_le`: Nikodým distance and Steiner contraction.
- `ConvexBody.nikodymDist_le_mul_dist`, `ConvexBody.continuous_volumeReal`,
  `ConvexBody.continuous_nikodymDist`: Minkowski slab comparison and Hausdorff continuity of volume.
- `ConvexBody.dist_closedBall_one_le_mul_nikodymDist_rpow`,
  `ConvexBody.hausdorffDist_closedBall_le_mul_nikodymDist_rpow`: dimension-general cap comparison
  between Hausdorff and Nikodým distances to a centered ball.
- `ConvexBody.instSecondCountableTopology`, `ConvexBody.instSeparableSpace`,
  `ConvexBody.instMeasurableSpace`, `ConvexBody.instBorelSpace`: hyperspace Borel and
  second-countability instances.
- `ConvexBody.nikodymDist_eq_zero_iff_of_nonempty_interior`,
  `ConvexBody.tendsto_iff_tendsto_nikodymDist_of_nonempty_interior`,
  `ConvexBody.tendsto_subtype_nonempty_interior_iff`,
  `ConvexBody.exists_fullDim_distinct_nikodymDist_pos_finTwo`,
  `ConvexBody.exists_distinct_nikodymDist_zero_finTwo`: Hausdorff–Nikodým equivalence on
  full-dimensional convex bodies and `[Nontrivial]` non-vacuity / sharpness witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise symmDiff Topology

namespace ConvexBody

/-! ### Support-function isometry on the unit sphere -/

section SphereSupportIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The restriction of `K.innerSupportFun` to the unit sphere `Metric.sphere (0 : E) 1`, bundled
as a continuous function `C(Metric.sphere (0 : E) 1, ℝ)`. -/
noncomputable def innerSupportFunSphere (K : ConvexBody E) : C(sphere (0 : E) 1, ℝ) :=
  ⟨fun θ ↦ K.innerSupportFun θ.val, K.continuous_innerSupportFun_on_sphere⟩

/-- Definitional unfolding of `ConvexBody.innerSupportFunSphere`. -/
theorem innerSupportFunSphere_def (K : ConvexBody E) :
    K.innerSupportFunSphere =
      ⟨fun θ ↦ K.innerSupportFun θ.val, K.continuous_innerSupportFun_on_sphere⟩ := rfl

/-- Evaluation of `ConvexBody.innerSupportFunSphere` at a unit vector `θ`. -/
@[simp, grind =]
theorem innerSupportFunSphere_apply (K : ConvexBody E) (θ : sphere (0 : E) 1) :
    K.innerSupportFunSphere θ = K.innerSupportFun θ.val := rfl

/-- Additivity of `ConvexBody.innerSupportFunSphere` under Minkowski addition. -/
@[simp, grind =]
theorem innerSupportFunSphere_add (K L : ConvexBody E) :
    (K + L).innerSupportFunSphere = K.innerSupportFunSphere + L.innerSupportFunSphere := by
  ext θ; simp

/-- Nonnegative scalar dilation of `ConvexBody.innerSupportFunSphere`. -/
theorem innerSupportFunSphere_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    (c • K).innerSupportFunSphere = c • K.innerSupportFunSphere := by
  ext θ; simp [innerSupportFun_smul_left_of_nonneg hc]

/-- On a nontrivial complete real inner product space, the Hausdorff distance between two convex
bodies equals the supremum of `|H_K(θ) - H_L(θ)|` over the unit sphere `Metric.sphere 0 1`. -/
theorem dist_eq_sSup_sphere_abs_innerSupportFun_sub [CompleteSpace E] [Nontrivial E]
    (K L : ConvexBody E) :
    dist K L =
      sSup ((fun θ : E ↦ |K.innerSupportFun θ - L.innerSupportFun θ|) '' sphere (0 : E) 1) := by
  let S_sph : Set ℝ :=
    (fun θ : E ↦ |K.innerSupportFun θ - L.innerSupportFun θ|) '' sphere (0 : E) 1
  let S_ball : Set ℝ :=
    (fun f : StrongDual ℝ E ↦ |K.supportFun f - L.supportFun f|) ''
      Metric.closedBall (0 : StrongDual ℝ E) 1
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  have hS_sph_ne : S_sph.Nonempty := ⟨_, e₀, mem_sphere_zero_iff_norm.mpr he₀, rfl⟩
  have hS_ball_ne : S_ball.Nonempty := ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hdual : ∀ (A : ConvexBody E) (f : StrongDual ℝ E),
      A.supportFun f = A.innerSupportFun ((InnerProductSpace.toDual ℝ E).symm f) := fun A f ↦ by
    rw [A.innerSupportFun_eq_supportFun_toDual, LinearIsometryEquiv.apply_symm_apply]
  have hbound : ∀ u : E, ‖u‖ ≤ 1 →
      |K.innerSupportFun u - L.innerSupportFun u| ≤ K.circumradius + L.circumradius := fun u hu ↦ by
    have hK := K.abs_innerSupportFun_sub_le_circumradius_mul_norm u 0
    have hL := L.abs_innerSupportFun_sub_le_circumradius_mul_norm u 0
    rw [innerSupportFun_zero, sub_zero, sub_zero] at hK hL
    exact (abs_sub _ _).trans (add_le_add
      (hK.trans (mul_le_of_le_one_right K.circumradius_nonneg hu))
      (hL.trans (mul_le_of_le_one_right L.circumradius_nonneg hu)))
  have hS_sph_bdd : BddAbove S_sph :=
    ⟨K.circumradius + L.circumradius, by
      rintro _ ⟨θ, hθ, rfl⟩; exact hbound θ (mem_sphere_zero_iff_norm.mp hθ).le⟩
  have hS_ball_bdd : BddAbove S_ball :=
    ⟨K.circumradius + L.circumradius, by
      rintro _ ⟨f, hf, rfl⟩; dsimp only; rw [hdual K f, hdual L f]
      exact hbound _ (by rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.mp hf)⟩
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub K L]
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ball_ne ?_
    rintro _ ⟨f, hf, rfl⟩
    dsimp only; rw [hdual K f, hdual L f]
    set u : E := (InnerProductSpace.toDual ℝ E).symm f
    by_cases hu0 : u = 0
    · rw [hu0, innerSupportFun_zero, innerSupportFun_zero, sub_self, abs_zero]
      exact (abs_nonneg _).trans
        (le_csSup hS_sph_bdd ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀, rfl⟩)
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hu_le : ‖u‖ ≤ 1 := by
        rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.mp hf
      let θ : E := ‖u‖⁻¹ • u
      have hθ : θ ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      rw [show u = ‖u‖ • θ by simp [θ, smul_smul, mul_inv_cancel₀ hu_pos.ne'],
        K.innerSupportFun_smul_of_nonneg θ hu_pos.le,
        L.innerSupportFun_smul_of_nonneg θ hu_pos.le, ← mul_sub, abs_mul,
        abs_of_nonneg hu_pos.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu_le).trans (le_csSup hS_sph_bdd ⟨θ, hθ, rfl⟩)
  · refine csSup_le hS_sph_ne ?_
    rintro _ ⟨θ, hθ, rfl⟩; dsimp only
    have hf_mem : InnerProductSpace.toDual ℝ E θ ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp hθ]
    rw [K.innerSupportFun_eq_supportFun_toDual θ, L.innerSupportFun_eq_supportFun_toDual θ]
    exact le_csSup hS_ball_bdd ⟨InnerProductSpace.toDual ℝ E θ, hf_mem, rfl⟩

/-- On a nontrivial finite-dimensional real inner product space, the Hausdorff distance between
convex bodies equals `‖K.innerSupportFunSphere - L.innerSupportFunSphere‖`. -/
theorem dist_eq_norm_innerSupportFunSphere_sub [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : ConvexBody E) :
    dist K L = ‖K.innerSupportFunSphere - L.innerSupportFunSphere‖ := by
  rw [dist_eq_sSup_sphere_abs_innerSupportFun_sub K L, ContinuousMap.norm_eq_iSup_norm, sSup_image']
  exact iSup_congr fun θ ↦ by simp [Real.norm_eq_abs]

/-- `ConvexBody.innerSupportFunSphere` is an isometric embedding of `ConvexBody E` into
`C(Metric.sphere (0 : E) 1, ℝ)`. -/
theorem isometry_innerSupportFunSphere [FiniteDimensional ℝ E] [Nontrivial E] :
    Isometry (innerSupportFunSphere (E := E)) :=
  Isometry.of_dist_eq fun K L ↦ by rw [dist_eq_norm, dist_eq_norm_innerSupportFunSphere_sub]

end SphereSupportIsometry

/-! ### Nikodým symmetric-difference distance and Steiner contraction -/

section NikodymDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Nikodým symmetric-difference distance $d_N(K, L) = \mathrm{vol}(K \triangle L)$ between
two convex bodies in a finite-dimensional real inner product space. -/
noncomputable def nikodymDist (K L : ConvexBody E) : ℝ :=
  volume.real ((K : Set E) ∆ (L : Set E))

/-- Definitional unfolding of `ConvexBody.nikodymDist`. -/
theorem nikodymDist_def (K L : ConvexBody E) :
    nikodymDist K L = volume.real ((K : Set E) ∆ (L : Set E)) := rfl

private lemma volume_symmDiff_ne_top (K L : ConvexBody E) :
    volume ((K : Set E) ∆ (L : Set E)) ≠ ∞ :=
  measure_symmDiff_ne_top K.isCompact.measure_lt_top.ne L.isCompact.measure_lt_top.ne

/-- The Nikodým distance is always nonnegative. -/
theorem nikodymDist_nonneg (K L : ConvexBody E) : 0 ≤ nikodymDist K L :=
  measureReal_nonneg

/-- The Nikodým distance from a convex body to itself is zero. -/
@[simp, grind =]
theorem nikodymDist_self (K : ConvexBody E) : nikodymDist K K = 0 := by
  simp [nikodymDist_def]

/-- The Nikodým distance is symmetric. -/
theorem nikodymDist_comm (K L : ConvexBody E) : nikodymDist K L = nikodymDist L K := by
  rw [nikodymDist_def, nikodymDist_def, symmDiff_comm]

/-- The Nikodým distance satisfies the triangle inequality. -/
theorem nikodymDist_triangle (K L M : ConvexBody E) :
    nikodymDist K M ≤ nikodymDist K L + nikodymDist L M := by
  rw [nikodymDist_def, nikodymDist_def, nikodymDist_def]
  exact measureReal_symmDiff_le (s := (K : Set E)) (t := (L : Set E)) (M : Set E)
    K.isCompact.measure_lt_top.ne L.isCompact.measure_lt_top.ne

/-- Additive decomposition `d_N(K, L) = vol(K \ L) + vol(L \ K)`. -/
theorem nikodymDist_eq_add_sdiff (K L : ConvexBody E) :
    nikodymDist K L =
      volume.real ((K : Set E) \ (L : Set E)) + volume.real ((L : Set E) \ (K : Set E)) := by
  rw [nikodymDist_def]
  exact measureReal_symmDiff_eq K.isClosed.measurableSet L.isClosed.measurableSet
    K.isCompact.measure_lt_top.ne L.isCompact.measure_lt_top.ne

/-- For nested convex bodies `K ≤ L`, the Nikodým distance equals `vol(L) - vol(K)`. -/
theorem nikodymDist_of_le {K L : ConvexBody E} (hKL : K ≤ L) :
    nikodymDist K L = volume.real (L : Set E) - volume.real (K : Set E) := by
  rw [nikodymDist_def, symmDiff_of_le hKL,
    measureReal_sdiff hKL K.isClosed.measurableSet L.isCompact.measure_lt_top.ne]

/-- Volume difference is controlled by Nikodým distance: `|vol(K) - vol(L)| ≤ d_N(K, L)`. -/
theorem abs_volume_sub_le_nikodymDist (K L : ConvexBody E) :
    |volume.real (K : Set E) - volume.real (L : Set E)| ≤ nikodymDist K L := by
  rw [nikodymDist_def, measureReal_def, measureReal_def, measureReal_def]
  exact TauCeti.MeasureTheory.abs_toReal_sub_le_toReal_symmDiff
    K.isCompact.measure_lt_top.ne L.isCompact.measure_lt_top.ne

/-- For convex bodies of equal volume, `d_N(K, L) = 2 * vol(K \ L)`. -/
theorem nikodymDist_eq_two_mul_sdiff {K L : ConvexBody E}
    (hvol : volume.real (K : Set E) = volume.real (L : Set E)) :
    nikodymDist K L = 2 * volume.real ((K : Set E) \ (L : Set E)) := by
  have hK := measureReal_sdiff_add_inter (μ := (volume : Measure E))
    (s := (K : Set E)) (t := (L : Set E)) L.isClosed.measurableSet K.isCompact.measure_lt_top.ne
  have hL := measureReal_sdiff_add_inter (μ := (volume : Measure E))
    (s := (L : Set E)) (t := (K : Set E)) K.isClosed.measurableSet L.isCompact.measure_lt_top.ne
  rw [inter_comm] at hL; rw [nikodymDist_eq_add_sdiff]; linarith

/-- Scaling homogeneity of the Nikodým distance:
`d_N(c • K, c • L) = |c| ^ finrank ℝ E * d_N(K, L)`. -/
theorem nikodymDist_smul (c : ℝ) (K L : ConvexBody E) :
    nikodymDist (c • K) (c • L) = |c| ^ Module.finrank ℝ E * nikodymDist K L := by
  by_cases hc : c = 0
  · subst hc
    have h0 : ∀ A : ConvexBody E, ((0 : ℝ) • A : ConvexBody E) = 0 := fun A ↦
      ConvexBody.ext (by simp [coe_smul, Set.zero_smul_set A.nonempty])
    rw [h0 K, h0 L, nikodymDist_self]
    rcases subsingleton_or_nontrivial E with hE | hE
    · have hKL : K = L := ConvexBody.ext ((Subsingleton.eq_univ_of_nonempty K.nonempty).trans
        (Subsingleton.eq_univ_of_nonempty L.nonempty).symm)
      rw [hKL, nikodymDist_self, mul_zero]
    · simp [zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne']
  · have hsd : ((c • K : ConvexBody E) : Set E) ∆ ((c • L : ConvexBody E) : Set E) =
        c • ((K : Set E) ∆ (L : Set E)) := by
      ext x; simp only [coe_smul, mem_symmDiff, mem_smul_set_iff_inv_smul_mem₀ hc]
    rw [nikodymDist_def, nikodymDist_def, hsd, measureReal_def, measureReal_def,
      Measure.addHaar_smul volume c, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_pow]

/-- **Steiner symmetrization is `1`-Lipschitz for the Nikodým distance**:
`d_N(S_u K, S_u L) ≤ d_N(K, L)` for every direction `u : E`. -/
theorem nikodymDist_steinerSymmetral_le (u : E) (K L : ConvexBody E) :
    nikodymDist (K.steinerSymmetral u) (L.steinerSymmetral u) ≤ nikodymDist K L := by
  by_cases hu : u = 0
  · simp [hu]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    rw [← K.steinerSymmetral_smul_left (inv_ne_zero hnorm.ne') u,
      ← L.steinerSymmetral_smul_left (inv_ne_zero hnorm.ne') u,
      nikodymDist_def, nikodymDist_def, measureReal_def, measureReal_def,
      coe_steinerSymmetral, coe_steinerSymmetral,
      measure_congr ((Set.steinerSymmetral_ae_eq_tauCeti he K.isCompact K.convex).symmDiff
        (Set.steinerSymmetral_ae_eq_tauCeti he L.isCompact L.convex))]
    exact ENNReal.toReal_mono (volume_symmDiff_ne_top K L)
      (TauCeti.volume_steinerSymmetrization_symmDiff_le e he
        K.isClosed.measurableSet.nullMeasurableSet L.isClosed.measurableSet.nullMeasurableSet)

/-- Iterated Steiner symmetrization is `1`-Lipschitz for the Nikodým distance at every step `n`. -/
theorem nikodymDist_iteratedSteinerSymmetral_le (u : ℕ → E) (K L : ConvexBody E) (n : ℕ) :
    nikodymDist (K.iteratedSteinerSymmetral u n) (L.iteratedSteinerSymmetral u n) ≤
      nikodymDist K L := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact (nikodymDist_steinerSymmetral_le (u k) _ _).trans ih

end NikodymDistance

/-! ### Minkowski coordinate-slab comparison (`d_N ≤ C(d, R) * d_H`) -/

section SlabComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Adding a centered segment `[-ε, ε] • e` along a unit vector `e` to a compact convex set
contained in `closedBall 0 M` increases its volume by at most
`2 * ε * volume.real (closedBall (0 : (ℝ ∙ e)ᗮ) M)`. -/
private lemma volume_add_segment_sdiff_le {e : E} (he : ‖e‖ = 1) {S : Set E}
    (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hS_sub : S ⊆ Metric.closedBall (0 : E) M) :
    volume.real ((S + (fun t : ℝ ↦ t • e) '' Icc (-ε) ε) \ S) ≤
      2 * ε * volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) M) := by
  let seg : Set E := (fun t : ℝ ↦ t • e) '' Icc (-ε) ε
  have hadd_cpt : IsCompact (S + seg) := hS_cpt.add (isCompact_Icc.image (by fun_prop))
  have hdiff_null : NullMeasurableSet ((S + seg) \ S) volume :=
    (hadd_cpt.isClosed.measurableSet.diff hS_cpt.isClosed.measurableSet).nullMeasurableSet
  have hslice_le : ∀ y : (ℝ ∙ e)ᗮ,
      volume {t : ℝ | (y : E) + t • e ∈ (S + seg) \ S} ≤
        (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) M).indicator
          (fun _ ↦ ENNReal.ofReal (2 * ε)) y := by
    intro y
    let Iy : Set ℝ := {t : ℝ | (y : E) + t • e ∈ S}
    let Jy : Set ℝ := {t : ℝ | (y : E) + t • e ∈ S + seg}
    have hsect_diff : {t : ℝ | (y : E) + t • e ∈ (S + seg) \ S} = Jy \ Iy := by
      ext t; simp [Iy, Jy]
    rw [hsect_diff]
    have hshift : ∀ {t : ℝ}, t ∈ Jy → ∃ s ∈ Icc (-ε) ε, t - s ∈ Iy := by
      rintro t ⟨x, hxS, _, ⟨s, hs, rfl⟩, hxeq⟩
      have hxeq' : x + s • e = (y : E) + t • e := hxeq
      have hx_eq : (y : E) + (t - s) • e = x := by
        calc (y : E) + (t - s) • e = ((y : E) + t • e) - s • e := by module
          _ = (x + s • e) - s • e := by rw [← hxeq']
          _ = x := add_sub_cancel_right x (s • e)
      exact ⟨s, hs, by change (y : E) + (t - s) • e ∈ S; rwa [hx_eq]⟩
    by_cases hIy_ne : Iy.Nonempty
    · have hpyth_le : ∀ {t : ℝ}, t ∈ Iy → ‖y‖ ^ 2 + t ^ 2 ≤ M ^ 2 := fun {t} ht ↦ by
        rw [← TauCeti.norm_add_smul_sq e he y t]
        exact (sq_le_sq₀ (norm_nonneg _) hM).mpr (mem_closedBall_zero_iff.mp (hS_sub ht))
      have hy_mem : y ∈ Metric.closedBall (0 : (ℝ ∙ e)ᗮ) M := by
        obtain ⟨t₀, ht₀⟩ := hIy_ne
        exact mem_closedBall_zero_iff.mpr
          ((sq_le_sq₀ (norm_nonneg y) hM).mp (by linarith [hpyth_le ht₀, sq_nonneg t₀]))
      rw [Set.indicator_of_mem hy_mem]
      have hIy_cpt : IsCompact Iy :=
        Metric.isCompact_of_isClosed_isBounded (hS_cpt.isClosed.preimage (by fun_prop))
          ((Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨M, fun t ht ↦ by
            rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
            exact (sq_le_sq₀ (abs_nonneg t) hM).mp
              (by rw [sq_abs]; linarith [hpyth_le ht, sq_nonneg ‖y‖])⟩)
      have hIy_conv : Convex ℝ Iy := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        change (y : E) + (a * t₁ + b * t₂) • e ∈ S
        convert hS_conv ht₁ ht₂ ha hb hab using 1
        calc (y : E) + (a * t₁ + b * t₂) • e
            = (a + b) • (y : E) + (a * t₁ + b * t₂) • e := by rw [hab, one_smul]
          _ = a • ((y : E) + t₁ • e) + b • ((y : E) + t₂ • e) := by module
      set a : ℝ := sInf Iy; set b : ℝ := sSup Iy
      have hIy_eq : Iy = Icc a b :=
        Subset.antisymm (fun _ ht ↦ ⟨csInf_le hIy_cpt.bddBelow ht, le_csSup hIy_cpt.bddAbove ht⟩)
          (fun _ ht ↦ hIy_conv.ordConnected.out
            (hIy_cpt.isClosed.csInf_mem hIy_ne hIy_cpt.bddBelow)
            (hIy_cpt.isClosed.csSup_mem hIy_ne hIy_cpt.bddAbove) ht)
      have hsub_union : Jy \ Iy ⊆ Icc (a - ε) a ∪ Icc b (b + ε) := by
        intro t ⟨htJ, htI⟩
        obtain ⟨s, hs, hts⟩ := hshift htJ
        rw [hIy_eq] at hts htI
        rw [mem_Icc, not_and_or, not_le, not_le] at htI
        exact htI.elim (fun h ↦ Or.inl ⟨by linarith [hts.1, hs.1], h.le⟩)
          (fun h ↦ Or.inr ⟨h.le, by linarith [hts.2, hs.2]⟩)
      calc volume (Jy \ Iy)
          ≤ volume (Icc (a - ε) a ∪ Icc b (b + ε)) := measure_mono hsub_union
        _ ≤ volume (Icc (a - ε) a) + volume (Icc b (b + ε)) := measure_union_le _ _
        _ = ENNReal.ofReal (2 * ε) := by
            rw [Real.volume_Icc, Real.volume_Icc, sub_sub_cancel, add_sub_cancel_left,
              ← ENNReal.ofReal_add hε hε, two_mul]
    · have hJy_empty : Jy = ∅ := eq_empty_of_forall_notMem fun t ht ↦ by
        obtain ⟨s, _, hts⟩ := hshift ht; exact hIy_ne ⟨t - s, hts⟩
      rw [hJy_empty, empty_sdiff, measure_empty]; exact zero_le
  have hlint : volume ((S + seg) \ S) ≤
      ENNReal.ofReal (2 * ε) * volume (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) M) := by
    rw [TauCeti.volume_eq_lintegral_volume_lineSection e he hdiff_null]
    calc ∫⁻ y : (ℝ ∙ e)ᗮ, volume {t : ℝ | (y : E) + t • e ∈ (S + seg) \ S}
        ≤ ∫⁻ y : (ℝ ∙ e)ᗮ, (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) M).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ε)) y := lintegral_mono hslice_le
      _ = ENNReal.ofReal (2 * ε) * volume (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) M) := by
            rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
  rw [measureReal_def, measureReal_def,
    ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ε), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) hlint

/-- Volume of the closed ball of radius `r` in `(ℝ ∙ e)ᗮ` is independent of the unit vector `e`. -/
private lemma volume_real_orth_closedBall_eq {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (r : ℝ) :
    volume.real (Metric.closedBall (0 : (ℝ ∙ e₁)ᗮ) r) =
      volume.real (Metric.closedBall (0 : (ℝ ∙ e₂)ᗮ) r) := by
  have hdim : Module.finrank ℝ (ℝ ∙ e₁)ᗮ = Module.finrank ℝ (ℝ ∙ e₂)ᗮ := by
    have h1 := (ℝ ∙ e₁).finrank_add_finrank_orthogonal
    have h2 := (ℝ ∙ e₂).finrank_add_finrank_orthogonal
    have hs1 : Module.finrank ℝ (ℝ ∙ e₁) = 1 :=
      finrank_span_singleton (by intro h; simp [h] at he₁)
    have hs2 : Module.finrank ℝ (ℝ ∙ e₂) = 1 :=
      finrank_span_singleton (by intro h; simp [h] at he₂)
    omega
  let φ : (ℝ ∙ e₁)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e₂)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ e₁)ᗮ).equiv (stdOrthonormalBasis ℝ (ℝ ∙ e₂)ᗮ) (finCongr hdim)
  have hpre : φ ⁻¹' Metric.closedBall (0 : (ℝ ∙ e₂)ᗮ) r =
      Metric.closedBall (0 : (ℝ ∙ e₁)ᗮ) r := by ext y; simp
  rw [measureReal_def, measureReal_def,
    ← φ.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet, hpre]

/-- **Minkowski coordinate-slab comparison (`d_N ≤ C(d, R) * d_H`)**: for every radius `R ≥ 0`
in a finite-dimensional real inner product space `E`, there exists an explicit constant `C > 0`
(depending only on `E` and `R`) such that every pair of convex bodies `K, L ⊆ closedBall 0 R`
satisfies `nikodymDist K L ≤ C * dist K L`. -/
theorem nikodymDist_le_mul_dist {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ K L : ConvexBody E,
      (K : Set E) ⊆ Metric.closedBall 0 R →
      (L : Set E) ⊆ Metric.closedBall 0 R →
      nikodymDist K L ≤ C * dist K L := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, zero_lt_one, fun K L _ _ ↦ ?_⟩
    have hKL : K = L := ConvexBody.ext ((Subsingleton.eq_univ_of_nonempty K.nonempty).trans
      (Subsingleton.eq_univ_of_nonempty L.nonempty).symm)
    rw [hKL, nikodymDist_self, dist_self, mul_zero]
  · set d : ℕ := Module.finrank ℝ E
    have hd_pos : 0 < d := Module.finrank_pos
    let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin d := ⟨0, hd_pos⟩
    have hbi_norm : ∀ i : Fin d, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
    let M : ℝ := R + 2 * (d : ℝ) * R
    let ω : ℝ := volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) M)
    have hω_nonneg : 0 ≤ ω := measureReal_nonneg
    let C : ℝ := 4 * (d : ℝ) * ω + 1
    refine ⟨C, by positivity, fun K L hKR hLR ↦ ?_⟩
    have honeside : ∀ A B : ConvexBody E,
        (A : Set E) ⊆ Metric.closedBall 0 R → (B : Set E) ⊆ Metric.closedBall 0 R →
        volume.real ((A : Set E) \ (B : Set E)) ≤ 2 * (d : ℝ) * ω * dist A B := by
      intro A B hAR hBR
      have hd_le_2R : dist A B ≤ 2 * R := by
        have hpair : ∀ {X Y : ConvexBody E}, (X : Set E) ⊆ Metric.closedBall 0 R →
            (Y : Set E) ⊆ Metric.closedBall 0 R →
            ∀ x ∈ (X : Set E), ∃ y ∈ (Y : Set E), dist x y ≤ 2 * R := by
          intro X Y hXR hYR x hx
          obtain ⟨y, hy⟩ := Y.nonempty
          refine ⟨y, hy, (dist_triangle x 0 y).trans ?_⟩
          rw [dist_zero_right, dist_zero_left]
          linarith [mem_closedBall_zero_iff.mp (hXR hx), mem_closedBall_zero_iff.mp (hYR hy)]
        exact hausdorffDist_le_of_mem_dist (by positivity) (hpair hAR hBR) (hpair hBR hAR)
      have hstep_eps : ∀ ε : ℝ, dist A B < ε →
          volume.real ((A : Set E) \ (B : Set E)) ≤
            2 * (d : ℝ) * ε * volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ)
              (R + (d : ℝ) * ε)) := by
        intro ε hε_gt
        have hε_pos : 0 < ε := dist_nonneg.trans_lt hε_gt
        let seg (j : Fin d) : Set E := (fun t : ℝ ↦ t • b j) '' Icc (-ε) ε
        let Bseq : ℕ → Set E := Nat.rec (B : Set E) fun k S ↦
          if hk : k < d then S + seg ⟨k, hk⟩ else S
        have hBseq_props : ∀ k ≤ d, IsCompact (Bseq k) ∧ Convex ℝ (Bseq k) ∧
            Bseq k ⊆ Metric.closedBall (0 : E) (R + (k : ℝ) * ε) := by
          intro k hk
          induction k with
          | zero => exact ⟨B.isCompact, B.convex, by simpa [Bseq] using hBR⟩
          | succ m ih =>
            have hm_lt : m < d := Nat.lt_of_succ_le hk
            obtain ⟨hcm, hconvm, hsubm⟩ := ih (Nat.le_of_succ_le hk)
            rw [show Bseq (m + 1) = Bseq m + seg ⟨m, hm_lt⟩ by simp [Bseq, hm_lt]]
            refine ⟨hcm.add (isCompact_Icc.image (by fun_prop)),
              hconvm.add ((convex_Icc (-ε) ε).linear_image (LinearMap.toSpanSingleton ℝ E _)), ?_⟩
            rintro _ ⟨x, hx, _, ⟨t, ht, rfl⟩, rfl⟩
            rw [mem_closedBall_zero_iff]
            have hx_norm := mem_closedBall_zero_iff.mp (hsubm hx)
            have ht_norm : ‖t • b ⟨m, hm_lt⟩‖ ≤ ε := by
              rw [norm_smul, Real.norm_eq_abs, hbi_norm, mul_one, abs_le]; exact ht
            calc ‖x + t • b ⟨m, hm_lt⟩‖ ≤ ‖x‖ + ‖t • b ⟨m, hm_lt⟩‖ := norm_add_le _ _
              _ ≤ (R + (m : ℝ) * ε) + ε := add_le_add hx_norm ht_norm
              _ = R + ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
        have hA_sub_Bd : (A : Set E) ⊆ Bseq d := by
          intro x hx
          obtain ⟨y, hyB, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx
            (by rwa [hausdorffDist_coe]) hausdorffEDist_ne_top
          have hcoord : ∀ j : Fin d, ⟪b j, x - y⟫_ℝ ∈ Icc (-ε) ε := fun j ↦ by
            rw [mem_Icc, ← abs_le]
            exact (abs_real_inner_le_norm _ _).trans
              (by rw [hbi_norm, one_mul, ← dist_eq_norm]; exact hxy.le)
          have hsum_mem : ∀ k ≤ d,
              y + ∑ j : Fin d with j.val < k, ⟪b j, x - y⟫_ℝ • b j ∈ Bseq k := by
            intro k hk
            induction k with
            | zero => simp [Bseq, hyB]
            | succ m ih =>
              have hm_lt : m < d := Nat.lt_of_succ_le hk
              rw [show Bseq (m + 1) = Bseq m + seg ⟨m, hm_lt⟩ by simp [Bseq, hm_lt]]
              have hsplit : (Finset.univ.filter fun j : Fin d ↦ j.val < m + 1) =
                  insert (⟨m, hm_lt⟩ : Fin d) (Finset.univ.filter fun j : Fin d ↦ j.val < m) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              rw [hsplit, Finset.sum_insert (by simp),
                add_comm (⟪b ⟨m, hm_lt⟩, x - y⟫_ℝ • b ⟨m, hm_lt⟩), ← add_assoc]
              exact ⟨_, ih (Nat.le_of_succ_le hk), _, ⟨_, hcoord ⟨m, hm_lt⟩, rfl⟩, rfl⟩
          have hall := hsum_mem d le_rfl
          have huniv : (Finset.univ.filter fun j : Fin d ↦ j.val < d) = Finset.univ := by
              ext j; simp
          rwa [huniv, b.sum_repr' (x - y), add_sub_cancel] at hall
        have htele : ∀ k ≤ d, volume.real (Bseq k \ (B : Set E)) ≤
            (k : ℝ) * (2 * ε * volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ)
              (R + (d : ℝ) * ε))) := by
          intro k hk
          induction k with
          | zero => simp [Bseq]
          | succ m ih =>
            have hm_lt : m < d := Nat.lt_of_succ_le hk
            obtain ⟨hcm, hconvm, hsubm⟩ := hBseq_props m (Nat.le_of_succ_le hk)
            have hstep_eq : Bseq (m + 1) = Bseq m + seg ⟨m, hm_lt⟩ := by simp [Bseq, hm_lt]
            have hsub_ball : Bseq m ⊆ Metric.closedBall (0 : E) (R + (d : ℝ) * ε) :=
              hsubm.trans (Metric.closedBall_subset_closedBall (by
                have : (m : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hm_lt.le; nlinarith))
            have hstep_vol : volume.real (Bseq (m + 1) \ Bseq m) ≤
                2 * ε * volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) (R + (d : ℝ) * ε)) := by
              rw [hstep_eq, ← volume_real_orth_closedBall_eq (hbi_norm ⟨m, hm_lt⟩) (hbi_norm i₀)]
              exact volume_add_segment_sdiff_le (hbi_norm ⟨m, hm_lt⟩) hcm hconvm
                (by positivity) hε_pos.le hsub_ball
            have hdiff_sub : Bseq (m + 1) \ (B : Set E) ⊆
                (Bseq (m + 1) \ Bseq m) ∪ (Bseq m \ (B : Set E)) := fun z ⟨hz1, hzB⟩ ↦
              (Classical.em (z ∈ Bseq m)).elim (fun h ↦ Or.inr ⟨h, hzB⟩) (fun h ↦ Or.inl ⟨hz1, h⟩)
            have hfin_u : volume ((Bseq (m + 1) \ Bseq m) ∪ (Bseq m \ (B : Set E))) ≠ ∞ :=
              ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
                ⟨measure_ne_top_of_subset sdiff_subset (hBseq_props (m + 1) hk).1.measure_lt_top.ne,
                  measure_ne_top_of_subset sdiff_subset hcm.measure_lt_top.ne⟩)
                (measure_union_le _ _)
            have hstep_add : volume.real (Bseq (m + 1) \ (B : Set E)) ≤
                volume.real (Bseq (m + 1) \ Bseq m) + volume.real (Bseq m \ (B : Set E)) :=
              (measureReal_mono hdiff_sub hfin_u).trans (measureReal_union_le _ _)
            have ihm := ih (Nat.le_of_succ_le hk)
            push_cast; linarith
        have hBd_fin : volume (Bseq d \ (B : Set E)) ≠ ∞ :=
          measure_ne_top_of_subset sdiff_subset (hBseq_props d le_rfl).1.measure_lt_top.ne
        have hle := (measureReal_mono (sdiff_subset_sdiff_left hA_sub_Bd) hBd_fin).trans
          (htele d le_rfl)
        linarith
      have hcont_ball : Continuous fun t : ℝ ↦
          2 * (d : ℝ) * t *
            ((R + (d : ℝ) * t) ^ Module.finrank ℝ (ℝ ∙ b i₀)ᗮ *
              volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) 1)) := by fun_prop
      have hlim_val :
          volume.real ((A : Set E) \ (B : Set E)) ≤
            2 * (d : ℝ) * dist A B *
              ((R + (d : ℝ) * dist A B) ^ Module.finrank ℝ (ℝ ∙ b i₀)ᗮ *
                volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) 1)) := by
        refine ge_of_tendsto ((hcont_ball.tendsto (dist A B)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (dist A B)))) ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : dist A B < ε)
        have hε_pos : 0 < ε := dist_nonneg.trans_lt hε
        have hball_eq :
            volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) (R + (d : ℝ) * ε)) =
              (R + (d : ℝ) * ε) ^ Module.finrank ℝ (ℝ ∙ b i₀)ᗮ *
                volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) 1) :=
          Measure.addHaar_real_closedBall' volume (0 : (ℝ ∙ b i₀)ᗮ) (by positivity)
        simpa only [hball_eq] using hstep_eps ε hε
      have hpow_le :
          (R + (d : ℝ) * dist A B) ^ Module.finrank ℝ (ℝ ∙ b i₀)ᗮ *
            volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) 1) ≤ ω := by
        rw [show ω = M ^ Module.finrank ℝ (ℝ ∙ b i₀)ᗮ *
            volume.real (Metric.closedBall (0 : (ℝ ∙ b i₀)ᗮ) 1) from
          Measure.addHaar_real_closedBall' volume (0 : (ℝ ∙ b i₀)ᗮ) (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by dsimp only [M]; nlinarith [hd_le_2R]) _)
          measureReal_nonneg
      calc volume.real ((A : Set E) \ (B : Set E))
          ≤ 2 * (d : ℝ) * dist A B * ω :=
            hlim_val.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        _ = 2 * (d : ℝ) * ω * dist A B := by ring
    rw [nikodymDist_eq_add_sdiff]
    have h1 := honeside K L hKR hLR
    have h2 := honeside L K hLR hKR
    rw [dist_comm L K] at h2
    have hdn : 0 ≤ dist K L := dist_nonneg
    dsimp only [C]; nlinarith

/-- Joint continuity of `ConvexBody.nikodymDist` in the Hausdorff metric topology. -/
theorem continuous_nikodymDist :
    Continuous fun p : ConvexBody E × ConvexBody E ↦ nikodymDist p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨K₀, L₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let R : ℝ := max K₀.circumradius L₀.circumradius + 1
  have hR : 0 ≤ R := by positivity [K₀.circumradius_nonneg]
  obtain ⟨C, hC_pos, hC⟩ := nikodymDist_le_mul_dist (E := E) hR
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨K, L⟩ hKL
  rw [Prod.dist_eq, max_lt_iff] at hKL
  have hsub_of_close : ∀ {A B : ConvexBody E}, dist A B < 1 →
      B.circumradius ≤ max K₀.circumradius L₀.circumradius →
      (A : Set E) ⊆ Metric.closedBall 0 R := by
    intro A B hAB hB_rad x hx
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx
      (by rwa [hausdorffDist_coe]) hausdorffEDist_ne_top
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 + B.circumradius := add_le_add (by rw [← dist_eq_norm]; exact hxy.le)
          (B.norm_le_circumradius hy)
      _ ≤ R := by dsimp only [R]; linarith
  have hK0_sub : (K₀ : Set E) ⊆ Metric.closedBall 0 R := fun x hx ↦
    mem_closedBall_zero_iff.mpr
      ((K₀.norm_le_circumradius hx).trans ((le_max_left _ _).trans (by linarith)))
  have hL0_sub : (L₀ : Set E) ⊆ Metric.closedBall 0 R := fun x hx ↦
    mem_closedBall_zero_iff.mpr
      ((L₀.norm_le_circumradius hx).trans ((le_max_right _ _).trans (by linarith)))
  have h1 := (nikodymDist_triangle K K₀ L).trans
    (add_le_add_right (nikodymDist_triangle K₀ L₀ L) (nikodymDist K K₀))
  have h2 := (nikodymDist_triangle K₀ K L₀).trans
    (add_le_add_right (nikodymDist_triangle K L L₀) (nikodymDist K₀ K))
  rw [nikodymDist_comm L₀ L] at h1; rw [nikodymDist_comm K₀ K] at h2
  have hKK₀ := hC K K₀ (hsub_of_close (hKL.1.trans_le (min_le_left _ _)) (le_max_left _ _)) hK0_sub
  have hLL₀ := hC L L₀ (hsub_of_close (hKL.2.trans_le (min_le_left _ _)) (le_max_right _ _)) hL0_sub
  have hK_bd : C * dist K K₀ < ε / 2 :=
    (mul_lt_mul_of_pos_left (hKL.1.trans_le (min_le_right _ _)) hC_pos).trans_eq (by field_simp)
  have hL_bd : C * dist L L₀ < ε / 2 :=
    (mul_lt_mul_of_pos_left (hKL.2.trans_le (min_le_right _ _)) hC_pos).trans_eq (by field_simp)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Volume `K ↦ volume.real (K : Set E)` is continuous on `ConvexBody E` in the Hausdorff metric. -/
theorem continuous_volumeReal :
    Continuous fun K : ConvexBody E ↦ volume.real (K : Set E) := by
  rw [continuous_iff_continuousAt]
  intro K₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont : Continuous fun K : ConvexBody E ↦ nikodymDist K K₀ :=
    continuous_nikodymDist.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  refine ⟨δ, hδ, fun K hK ↦ ?_⟩
  have hN : nikodymDist K K₀ < ε := by
    simpa [Real.dist_eq, nikodymDist_self, abs_of_nonneg (nikodymDist_nonneg K K₀)] using h hK
  exact (abs_volume_sub_le_nikodymDist K K₀).trans_lt hN

/-- Convergence in the Hausdorff metric implies convergence in the Nikodým distance. -/
theorem tendsto_nikodymDist_of_tendsto {ι : Type*} {l : Filter ι}
    {K : ι → ConvexBody E} {L : ConvexBody E} (h : Tendsto K l (𝓝 L)) :
    Tendsto (fun i ↦ nikodymDist (K i) L) l (𝓝 0) := by
  have hcont : Continuous fun A : ConvexBody E ↦ nikodymDist A L :=
    continuous_nikodymDist.comp (continuous_id.prodMk continuous_const)
  have hcomp := (hcont.tendsto L).comp h
  simpa [Function.comp_def, nikodymDist_self] using hcomp

end SlabComparison

/-! ### Dimension-general cap comparison (`d_H ≤ C(d) * d_N^(2/(d+1))`) -/

section CapComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lower bound for the volume of a right circular cylinder in orthogonal line coordinates. -/
private lemma mul_pow_le_volume_real_of_cylinder_subset {e : E} (he : ‖e‖ = 1) {S : Set E}
    (hS_fin : volume S ≠ ∞) {a b ρ : ℝ} (hab : a ≤ b) (hρ : 0 ≤ ρ)
    (hsub : ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ), ‖y‖ ≤ ρ → t ∈ Icc a b → (y : E) + t • e ∈ S) :
    (b - a) * (ρ ^ Module.finrank ℝ (ℝ ∙ e)ᗮ *
      volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1)) ≤ volume.real S := by
  let Cset : Set E :=
    TauCeti.orthogonalLineEquiv e he '' (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) ρ ×ˢ Icc a b)
  have hCsub : Cset ⊆ S := by
    rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [TauCeti.orthogonalLineEquiv_apply]
    exact hsub y t (mem_closedBall_zero_iff.mp hy) ht
  have hCvol : volume Cset =
      volume (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) ρ) * volume (Icc a b) := by
    have hpre : TauCeti.orthogonalLineEquiv e he ⁻¹' Cset =
        Metric.closedBall (0 : (ℝ ∙ e)ᗮ) ρ ×ˢ Icc a b :=
      Set.preimage_image_eq _ (TauCeti.orthogonalLineEquiv e he).injective
    have hCmeas : NullMeasurableSet Cset volume :=
      ((TauCeti.orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_closedBall.prod measurableSet_Icc)).nullMeasurableSet
    rw [← (TauCeti.measurePreserving_orthogonalLineEquiv e he).measure_preimage hCmeas, hpre,
      Measure.prod_prod]
  have hCvol_real : volume.real Cset =
      (b - a) * (ρ ^ Module.finrank ℝ (ℝ ∙ e)ᗮ *
        volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1)) := by
    rw [measureReal_def, hCvol, ENNReal.toReal_mul, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← measureReal_def,
      Measure.addHaar_real_closedBall' volume (0 : (ℝ ∙ e)ᗮ) hρ, mul_comm]
  rw [← hCvol_real]
  exact measureReal_mono hCsub hS_fin

/-- Volume of the unit closed ball in `(ℝ ∙ e)ᗮ` is strictly positive for any `e` (including
dimension `1`, where `(ℝ ∙ e)ᗮ` is `0`-dimensional with unit ball volume `1`). -/
private lemma volume_real_orth_unitClosedBall_pos {e : E} :
    0 < volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne

/-- Outer-cap volume lower bound (uniform for all `d ≥ 1`). -/
private lemma cap_volume_outer_lower_bound {K : ConvexBody E} {r : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2)
    (hin : Metric.closedBall (0 : E) (1 - r) ⊆ (K : Set E))
    {e : E} (he : ‖e‖ = 1) (ha_mem : (1 + r) • e ∈ K) :
    (r / 4) * ((Real.sqrt r / 9) ^ Module.finrank ℝ (ℝ ∙ e)ᗮ *
      volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1)) ≤
      volume.real ((K : Set E) \ Metric.closedBall (0 : E) 1) := by
  have hcyl : ((1 + r / 2) - (1 + r / 4)) *
      ((Real.sqrt r / 9) ^ Module.finrank ℝ (ℝ ∙ e)ᗮ *
        volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1)) ≤
      volume.real ((K : Set E) \ Metric.closedBall (0 : E) 1) := by
    refine mul_pow_le_volume_real_of_cylinder_subset he
      (measure_ne_top_of_subset sdiff_subset K.isCompact.measure_lt_top.ne)
      (by linarith) (by positivity) fun y t hy_norm ht_mem ↦ ?_
    set s : ℝ := (1 + r - t) / (3 * r)
    have hs_ge : (1 / 6 : ℝ) ≤ s := by rw [le_div_iff₀ (by positivity)]; linarith [ht_mem.2]
    have hs_le : s ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith [ht_mem.1]
    have hs_pos : 0 < s := by linarith
    have hw_mem : s⁻¹ • (y : E) + (1 - 2 * r) • e ∈ K := by
      apply hin
      rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp ?_
      have hsy_norm : ‖s⁻¹ • y‖ ≤ 6 * (Real.sqrt r / 9) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
        exact mul_le_mul ((inv_le_comm₀ hs_pos (by positivity)).mpr (by linarith)) hy_norm
          (norm_nonneg _) (by positivity)
      have hsy_sq : ‖s⁻¹ • y‖ ^ 2 ≤ (4 / 9 : ℝ) * r :=
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsy_norm).trans_eq
          (by rw [mul_pow, div_pow, Real.sq_sqrt hr_pos.le]; ring)
      change ‖((s⁻¹ • y : (ℝ ∙ e)ᗮ) : E) + (1 - 2 * r) • e‖ ^ 2 ≤ (1 - r) ^ 2
      rw [TauCeti.norm_add_smul_sq e he (s⁻¹ • y) (1 - 2 * r)]
      nlinarith [hr_pos, hr_le]
    refine ⟨?_, ?_⟩
    · convert K.convex ha_mem hw_mem (by linarith : 0 ≤ 1 - s) hs_pos.le
        (sub_add_cancel 1 s) using 1
      have ht_eq : (1 - s) * (1 + r) + s * (1 - 2 * r) = t := by dsimp only [s]; field_simp; ring
      calc (y : E) + t • e
          = (s * s⁻¹) • (y : E) + ((1 - s) * (1 + r) + s * (1 - 2 * r)) • e := by
              rw [mul_inv_cancel₀ hs_pos.ne', one_smul, ht_eq]
        _ = (1 - s) • ((1 + r) • e) + s • (s⁻¹ • (y : E) + (1 - 2 * r) • e) := by module
    · rw [mem_closedBall_zero_iff, not_le]
      refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
      rw [TauCeti.norm_add_smul_sq e he y t]
      nlinarith [sq_nonneg ‖y‖, ht_mem.1, hr_pos]
  simpa [show (1 + r / 2) - (1 + r / 4) = r / 4 by ring] using hcyl

/-- Inner-cap volume lower bound (uniform for all `d ≥ 1`). -/
private lemma cap_volume_inner_lower_bound {K : ConvexBody E} {r : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2)
    {e : E} (he : ‖e‖ = 1) (hsup : K.innerSupportFun e ≤ 1 - r) :
    (r / 4) * ((Real.sqrt r / 2) ^ Module.finrank ℝ (ℝ ∙ e)ᗮ *
      volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1)) ≤
      volume.real (Metric.closedBall (0 : E) 1 \ (K : Set E)) := by
  have hcyl : ((1 - r / 2) - (1 - 3 * r / 4)) *
      ((Real.sqrt r / 2) ^ Module.finrank ℝ (ℝ ∙ e)ᗮ *
        volume.real (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1)) ≤
      volume.real (Metric.closedBall (0 : E) 1 \ (K : Set E)) := by
    refine mul_pow_le_volume_real_of_cylinder_subset he
      (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)
      (by linarith) (by positivity) fun y t hy_norm ht_mem ↦ ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [TauCeti.norm_add_smul_sq e he y t]
      have hy_sq : ‖y‖ ^ 2 ≤ r / 4 :=
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hy_norm).trans_eq
          (by rw [div_pow, Real.sq_sqrt hr_pos.le]; ring)
      have ht_sq : t ^ 2 ≤ (1 - r / 2) ^ 2 :=
        (sq_le_sq₀ (by linarith [ht_mem.1, hr_le]) (by linarith)).mpr ht_mem.2
      nlinarith [hr_pos, hr_le]
    · intro hmem
      have hle := (K.inner_le_innerSupportFun e hmem).trans hsup
      rw [real_inner_comm, TauCeti.inner_add_smul e he y t] at hle
      linarith [ht_mem.1]
  simpa [show (1 - r / 2) - (1 - 3 * r / 4) = r / 4 by ring] using hcyl

/-- **Dimension-general cap comparison for the unit ball** (without assuming `vol(K) = vol(D)`):
in any nontrivial finite-dimensional real inner product space `E` of dimension
`d = Module.finrank ℝ E`, there exists `C > 0` (depending only on `E`) such that every convex body
`K` with `dist K (closedBall 0 1) ≤ 1 / 2` satisfies
`dist K (closedBall 0 1) ≤ C * nikodymDist K (closedBall 0 1) ^ (2 / (d + 1))`. -/
theorem dist_closedBall_one_le_mul_nikodymDist_rpow [Nontrivial E] :
    ∃ C > 0, ∀ K : ConvexBody E,
      dist K (closedBall (0 : E) 1 zero_le_one) ≤ 1 / 2 →
      dist K (closedBall (0 : E) 1 zero_le_one) ≤
        C * (nikodymDist K (closedBall (0 : E) 1 zero_le_one)) ^
          ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let ω : ℝ := volume.real (Metric.closedBall (0 : (ℝ ∙ e₀)ᗮ) 1)
  have hω_pos : 0 < ω := volume_real_orth_unitClosedBall_pos
  let c : ℝ := (1 / 4 : ℝ) * (1 / 9 : ℝ) ^ (d - 1) * ω
  have hc_pos : 0 < c := by positivity
  let p : ℝ := (2 : ℝ) / ((d : ℝ) + 1)
  have hp_pos : 0 < p := by positivity
  let C : ℝ := c⁻¹ ^ p
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (inv_pos.mpr hc_pos) p
  refine ⟨C, hC_pos, fun K hdist_le ↦ ?_⟩
  set D : ConvexBody E := closedBall (0 : E) 1 zero_le_one
  set r : ℝ := dist K D
  rcases (dist_nonneg (x := K) (y := D)).eq_or_lt with hr0 | hr_pos
  · rw [show r = 0 from hr0.symm]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg (nikodymDist_nonneg K D) p)
  · have hvol_lower : c * r ^ (((d : ℝ) + 1) / 2) ≤ nikodymDist K D := by
      let φ : sphere (0 : E) 1 → ℝ := fun θ ↦ |K.innerSupportFun θ.val - D.innerSupportFun θ.val|
      have hφ_cont : Continuous φ :=
        (K.continuous_innerSupportFun_on_sphere.sub D.continuous_innerSupportFun_on_sphere).abs
      obtain ⟨θ₀, -, hθ₀_max⟩ := isCompact_univ.exists_isMaxOn
        ⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩, mem_univ _⟩ hφ_cont.continuousOn
      have hr_eq_φ : r = φ θ₀ := by
        rw [show r = dist K D from rfl, dist_eq_sSup_sphere_abs_innerSupportFun_sub K D]
        refine le_antisymm
          (csSup_le ⟨_, e₀, mem_sphere_zero_iff_norm.mpr he₀, rfl⟩
            (by rintro _ ⟨θ, hθ, rfl⟩; exact hθ₀_max (mem_univ (⟨θ, hθ⟩ : sphere (0 : E) 1))))
          (le_csSup ⟨φ θ₀, by
            rintro _ ⟨θ, hθ, rfl⟩; exact hθ₀_max (mem_univ (⟨θ, hθ⟩ : sphere (0 : E) 1))⟩
            ⟨θ₀.val, θ₀.property, rfl⟩)
      have hθ₀_norm : ‖θ₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ₀.property
      have hD_sup : ∀ u : E, D.innerSupportFun u = ‖u‖ := fun u ↦ by simp [D]
      have hθ₀_val : |K.innerSupportFun θ₀.val - 1| = r := by
        simpa [φ, hD_sup, hθ₀_norm] using hr_eq_φ.symm
      have hin : Metric.closedBall (0 : E) (1 - r) ⊆ (K : Set E) := by
        have hle_cb : closedBall (0 : E) _ (by linarith : 0 ≤ 1 - r) ≤ K := by
          rw [le_iff_forall_supportFun_le]
          intro f
          let u : E := (InnerProductSpace.toDual ℝ E).symm f
          have hf_eq : ∀ A : ConvexBody E, A.supportFun f = A.innerSupportFun u := fun A ↦ by
            rw [A.innerSupportFun_eq_supportFun_toDual u, LinearIsometryEquiv.apply_symm_apply]
          rw [hf_eq, hf_eq, innerSupportFun_closedBall (by linarith)]
          by_cases hu : u = 0
          · simp [hu]
          · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
            let θ : sphere (0 : E) 1 := ⟨‖u‖⁻¹ • u, by
              rw [mem_sphere_zero_iff_norm, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']⟩
            have hθ_le : |K.innerSupportFun θ.val - 1| ≤ r := by
              rw [hr_eq_φ]
              simpa [φ, hD_sup, mem_sphere_zero_iff_norm.mp θ.property] using hθ₀_max (mem_univ θ)
            have h1 : 1 - r ≤ K.innerSupportFun θ.val := by linarith [(abs_le.mp hθ_le).1]
            have hK_smul : K.innerSupportFun u = ‖u‖ * K.innerSupportFun θ.val := by
              conv_lhs => rw [show u =
                  ‖u‖ • θ.val by simp [θ, smul_smul, mul_inv_cancel₀ hu_pos.ne']]
              exact K.innerSupportFun_smul_of_nonneg θ.val hu_pos.le
            rw [hK_smul]; nlinarith [hu_pos]
        exact fun x hx ↦ hle_cb (show x ∈ (closedBall (0 : E) _ (by linarith : 0 ≤
          1 - r) : Set E) by
          rwa [coe_closedBall])
      have hpow_eq : r * Real.sqrt r ^ (d - 1) = r ^ (((d : ℝ) + 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)), ← Real.rpow_mul hr_pos.le]
        conv_lhs => rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr_pos]
        congr 1
        have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          simpa using (Nat.cast_sub hd_pos : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - (1 : ℕ))
        rw [hd1]; ring
      have hcap_factor : ∀ {v : E} (hv : ‖v‖ = 1),
          (r / 4) * ((Real.sqrt r / 9) ^ Module.finrank ℝ (ℝ ∙ v)ᗮ *
            volume.real (Metric.closedBall (0 : (ℝ ∙ v)ᗮ) 1)) =
            c * r ^ (((d : ℝ) + 1) / 2) := fun {v} hv ↦ by
        have hdim_v : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
          have hadd := (ℝ ∙ v).finrank_add_finrank_orthogonal
          have hs : Module.finrank ℝ (ℝ ∙ v) = 1 :=
            finrank_span_singleton (by intro h; simp [h] at hv)
          omega
        rw [hdim_v, volume_real_orth_closedBall_eq hv he₀ 1, div_pow, ← hpow_eq]
        dsimp only [c, ω]; rw [div_pow, one_pow]; ring
      rcases eq_or_eq_neg_of_abs_eq hθ₀_val with houter | hinner
      · obtain ⟨a, haK, ha_inner⟩ := K.exists_mem_inner_eq_innerSupportFun θ₀.val
        have ha_norm : 1 + r ≤ ‖a‖ := by
          have hcs := abs_real_inner_le_norm a θ₀.val
          rw [hθ₀_norm, mul_one, ha_inner] at hcs
          linarith [le_abs_self (K.innerSupportFun θ₀.val)]
        have ha_pos : 0 < ‖a‖ := by linarith
        set e : E := ‖a‖⁻¹ • a
        have he : ‖e‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
        have ha'_mem : (1 + r) • e ∈ K := by
          have hconv := K.convex (hin (Metric.mem_closedBall_self (by linarith))) haK
            (sub_nonneg.mpr ((div_le_one ha_pos).mpr ha_norm)) (by positivity) (sub_add_cancel _ _)
          rw [smul_zero, zero_add] at hconv
          rwa [show ((1 + r) / ‖a‖) • a = (1 + r) • e by
            dsimp only [e]; rw [smul_smul, div_eq_mul_inv]] at hconv
        have hcap := cap_volume_outer_lower_bound hr_pos hdist_le hin he ha'_mem
        rw [hcap_factor he] at hcap
        rw [nikodymDist_eq_add_sdiff, show (D : Set E) = Metric.closedBall 0 1 by simp [D]]
        linarith [measureReal_nonneg (μ := (volume : Measure E))
          (s := Metric.closedBall (0 : E) 1 \ (K : Set E))]
      · have hcap := cap_volume_inner_lower_bound hr_pos hdist_le hθ₀_norm (by linarith)
        have hrad_le : (Real.sqrt r / 9) ^ Module.finrank ℝ (ℝ ∙ θ₀.val)ᗮ ≤
            (Real.sqrt r / 2) ^ Module.finrank ℝ (ℝ ∙ θ₀.val)ᗮ :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left (Real.sqrt_nonneg r) (by positivity) (by norm_num)) _
        have hmono := (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrad_le measureReal_nonneg) (by positivity)).trans hcap
        rw [hcap_factor hθ₀_norm] at hmono
        rw [nikodymDist_eq_add_sdiff, show (D : Set E) = Metric.closedBall 0 1 by simp [D]]
        linarith [measureReal_nonneg (μ := (volume : Measure E))
          (s := (K : Set E) \ Metric.closedBall (0 : E) 1)]
    have hrpow_le : r ^ (((d : ℝ) + 1) / 2) ≤ c⁻¹ * nikodymDist K D := by
      rw [← div_eq_inv_mul, le_div_iff₀' hc_pos]; exact hvol_lower
    have hp_inv : (((d : ℝ) + 1) / 2) * p = 1 := by dsimp only [p]; field_simp
    calc r = (r ^ (((d : ℝ) + 1) / 2)) ^ p := by
            rw [← Real.rpow_mul hr_pos.le, hp_inv, Real.rpow_one]
      _ ≤ (c⁻¹ * nikodymDist K D) ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg hr_pos.le _) hrpow_le hp_pos.le
      _ = C * (nikodymDist K D) ^ p :=
            Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (nikodymDist_nonneg K D)

/-- **Rescaled cap comparison for a ball of arbitrary positive radius `ρ > 0`**: in any
nontrivial finite-dimensional real inner product space `E` of dimension `d`, there exists `C > 0`
(depending only on `E`) such that for every `ρ > 0` and every convex body `K` with
`dist K (closedBall 0 ρ) ≤ ρ / 2`,
`dist K (closedBall 0 ρ) ≤ C * ρ ^ (1 - 2d/(d+1)) * nikodymDist K (closedBall 0 ρ) ^ (2/(d+1))`. -/
theorem hausdorffDist_closedBall_le_mul_nikodymDist_rpow [Nontrivial E] :
    ∃ C > 0, ∀ (K : ConvexBody E) {ρ : ℝ} (hρ : 0 < ρ),
      dist K (closedBall (0 : E) _ hρ.le) ≤ ρ / 2 →
      dist K (closedBall (0 : E) _ hρ.le) ≤
        C * ρ ^ ((1 : ℝ) - 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
          (nikodymDist K (closedBall (0 : E) _ hρ.le)) ^
            ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := dist_closedBall_one_le_mul_nikodymDist_rpow (E := E)
  refine ⟨C, hC_pos, fun K ρ hρ hdist ↦ ?_⟩
  set d : ℕ := Module.finrank ℝ E
  set p : ℝ := (2 : ℝ) / ((d : ℝ) + 1)
  have hsmul_ball : ρ⁻¹ • closedBall (0 : E) _ hρ.le = closedBall (0 : E) 1 zero_le_one := by
    ext x
    simp only [coe_smul, coe_closedBall, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hρ.ne'),
      inv_inv, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact ⟨(mul_le_iff_le_one_right hρ).mp, (mul_le_iff_le_one_right hρ).mpr⟩
  have hdist_scaled :
      dist (ρ⁻¹ • K) (closedBall (0 : E) 1 zero_le_one) =
        ρ⁻¹ * dist K (closedBall (0 : E) _ hρ.le) := by
    rw [← hsmul_ball, dist_smul, abs_of_pos (inv_pos.mpr hρ)]
  have hstep := hC (ρ⁻¹ • K) (by rw [hdist_scaled, inv_mul_le_iff₀ hρ]; linarith)
  have hnik_scaled :
      nikodymDist (ρ⁻¹ • K) (closedBall (0 : E) 1 zero_le_one) =
        (ρ⁻¹) ^ d * nikodymDist K (closedBall (0 : E) _ hρ.le) := by
    rw [← hsmul_ball, nikodymDist_smul, abs_of_pos (inv_pos.mpr hρ)]
  rw [hdist_scaled, hnik_scaled,
    Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hρ.le) d) (nikodymDist_nonneg _ _)] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hρ.le
  rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at hmul
  have hexp : ρ * ((ρ⁻¹) ^ d) ^ p = ρ ^ ((1 : ℝ) - 2 * (d : ℝ) / ((d : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (ρ⁻¹) d, ← Real.rpow_mul (inv_nonneg.mpr hρ.le),
      Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le]
    calc ρ * ρ ^ (-((d : ℝ) * p))
        = ρ ^ (1 : ℝ) * ρ ^ (-((d : ℝ) * p)) := by rw [Real.rpow_one]
      _ = ρ ^ ((1 : ℝ) + -((d : ℝ) * p)) := (Real.rpow_add hρ _ _).symm
      _ = ρ ^ ((1 : ℝ) - 2 * (d : ℝ) / ((d : ℝ) + 1)) := by congr 1; dsimp only [p]; ring
  calc dist K (closedBall (0 : E) _ hρ.le)
      ≤ ρ * (C * (((ρ⁻¹) ^ d) ^ p * (nikodymDist K (closedBall (0 : E) _ hρ.le)) ^ p)) := hmul
    _ = C * (ρ * ((ρ⁻¹) ^ d) ^ p) * (nikodymDist K (closedBall (0 : E) _ hρ.le)) ^ p := by ring
    _ = C * ρ ^ ((1 : ℝ) - 2 * (d : ℝ) / ((d : ℝ) + 1)) *
          (nikodymDist K (closedBall (0 : E) _ hρ.le)) ^ p := by rw [hexp]

end CapComparison

/-! ### Measurability, separability, and Hausdorff–Nikodým topology equivalence -/

section SecondCountableBorel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `ConvexBody V` is second countable whenever `V` is second countable, inherited via the closed
isometric embedding `ConvexBody.isClosedEmbedding_toNonemptyCompacts`. -/
instance instSecondCountableTopology [SecondCountableTopology V] :
    SecondCountableTopology (ConvexBody V) :=
  isClosedEmbedding_toNonemptyCompacts.isEmbedding.secondCountableTopology

/-- `ConvexBody V` is separable whenever `V` is second countable. -/
instance instSeparableSpace [SecondCountableTopology V] :
    TopologicalSpace.SeparableSpace (ConvexBody V) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Canonical Borel measurable space structure on `ConvexBody V`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (ConvexBody V) :=
  borel (ConvexBody V)

/-- `ConvexBody V` carries its Borel σ-algebra. -/
instance instBorelSpace : BorelSpace (ConvexBody V) :=
  ⟨rfl⟩

end SecondCountableBorel

section FullDimensionalEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On convex bodies with nonempty interior, zero Nikodým distance characterizes equality:
`nikodymDist K L = 0 ↔ K = L`. -/
theorem nikodymDist_eq_zero_iff_of_nonempty_interior {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    nikodymDist K L = 0 ↔ K = L := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, nikodymDist_self]⟩
  have hsd_zero : volume ((K : Set E) ∆ (L : Set E)) = 0 := by
    rw [nikodymDist_def, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (volume_symmDiff_ne_top K L)
  have hsub : ∀ {A B : ConvexBody E}, (interior (A : Set E)).Nonempty →
      volume ((A : Set E) \ (B : Set E)) = 0 → (A : Set E) ⊆ (B : Set E) := by
    intro A B hA_int hdiff_zero
    have hint_sub : interior (A : Set E) ⊆ (B : Set E) := fun x hx ↦ by
      by_contra hxB
      have hpos : 0 < volume (interior (A : Set E) ∩ (B : Set E)ᶜ) :=
        (isOpen_interior.inter B.isClosed.isOpen_compl).measure_pos volume ⟨x, hx, hxB⟩
      have hle : volume (interior (A : Set E) ∩ (B : Set E)ᶜ) ≤
          volume ((A : Set E) \ (B : Set E)) := measure_mono fun y hy ↦ ⟨interior_subset hy.1, hy.2⟩
      exact absurd (hpos.trans_le (hle.trans_eq hdiff_zero)) (lt_irrefl 0)
    have hcl_eq : closure (interior (A : Set E)) = (A : Set E) := by
      rw [A.convex.closure_interior_eq_closure_of_nonempty_interior hA_int, A.isClosed.closure_eq]
    rw [← hcl_eq]
    exact closure_minimal hint_sub B.isClosed
  exact ConvexBody.ext (Subset.antisymm
    (hsub hK (measure_mono_null subset_union_left hsd_zero))
    (hsub hL (measure_mono_null subset_union_right hsd_zero)))

/-- Half-ball volume lower bound via central reflection `w ↦ 2 • z - w`. -/
private lemma half_volume_closedBall_le_halfBall (z : E) (r : ℝ) (f : StrongDual ℝ E) :
    volume.real (Metric.closedBall (0 : E) r) / 2 ≤
      volume.real {w ∈ Metric.closedBall z r | f z ≤ f w} := by
  let Hpos : Set E := {w ∈ Metric.closedBall z r | f z ≤ f w}
  let Hneg : Set E := {w ∈ Metric.closedBall z r | f w ≤ f z}
  have hcov : Metric.closedBall z r ⊆ Hpos ∪ Hneg := fun w hw ↦
    (le_total (f z) (f w)).elim (fun h ↦ Or.inl ⟨hw, h⟩) (fun h ↦ Or.inr ⟨hw, h⟩)
  have hrefl : (fun w : E ↦ (2 : ℝ) • z - w) ⁻¹' Hpos = Hneg := by
    ext w
    simp only [Hpos, Hneg, mem_preimage, mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
    have hdist : (2 : ℝ) • z - w - z = -(w - z) := by module
    have hf : f ((2 : ℝ) • z - w) = 2 * f z - f w := by rw [map_sub, map_smul, smul_eq_mul]
    rw [hdist, norm_neg, hf]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hmp : MeasurePreserving (fun w : E ↦ (2 : ℝ) • z - w) volume volume := by
    rw [show (fun w : E ↦ (2 : ℝ) • z - w) = (fun x ↦ (2 : ℝ) • z + x) ∘ (fun w ↦ -w) by
      ext w; simp [sub_eq_add_neg]]
    exact (measurePreserving_add_left volume ((2 : ℝ) • z)).comp
      (Measure.measurePreserving_neg volume)
  have hHpos_meas : MeasurableSet Hpos :=
    measurableSet_closedBall.inter (isClosed_le continuous_const f.continuous).measurableSet
  have hvol_eq : volume Hneg = volume Hpos := by
    rw [← hrefl, hmp.measure_preimage hHpos_meas.nullMeasurableSet]
  have hfin : volume (Hpos ∪ Hneg) ≠ ∞ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono (union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)))
  have hle : volume.real (Metric.closedBall z r) ≤ volume.real Hpos + volume.real Hneg :=
    (measureReal_mono hcov hfin).trans (measureReal_union_le Hpos Hneg)
  have hreal_eq : volume.real Hneg = volume.real Hpos := by
    rw [measureReal_def, measureReal_def, hvol_eq]
  rw [Measure.addHaar_real_closedBall_center volume z r, hreal_eq] at hle
  linarith

/-- If `closedBall x₀ (2 * r) ⊆ L` and `nikodymDist K L < vol(closedBall 0 r) / 2`, then
`closedBall x₀ r ⊆ K`. -/
private lemma closedBall_subset_of_nikodymDist_lt {K L : ConvexBody E} {x₀ : E} {r : ℝ}
    (hBL : Metric.closedBall x₀ (2 * r) ⊆ (L : Set E))
    (hN : nikodymDist K L < volume.real (Metric.closedBall (0 : E) r) / 2) :
    Metric.closedBall x₀ r ⊆ (K : Set E) := by
  intro z hz
  by_contra hzK
  obtain ⟨f, u, hfK, hfz⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hzK
  let Hpos : Set E := {w ∈ Metric.closedBall z r | f z ≤ f w}
  have hH_sub : Hpos ⊆ (L : Set E) \ (K : Set E) := by
    intro w ⟨hw_ball, hw_f⟩
    refine ⟨hBL ?_, fun hwK ↦ by linarith [hfK w hwK]⟩
    rw [Metric.mem_closedBall] at hz hw_ball ⊢
    linarith [dist_triangle w z x₀]
  have hvol_le : volume.real Hpos ≤ nikodymDist K L := by
    rw [nikodymDist_eq_add_sdiff]
    have hLfin : volume ((L : Set E) \ (K : Set E)) ≠ ∞ :=
      measure_ne_top_of_subset sdiff_subset L.isCompact.measure_lt_top.ne
    have hmono := measureReal_mono hH_sub hLfin
    linarith [measureReal_nonneg (μ := (volume : Measure E)) (s := (K : Set E) \ (L : Set E))]
  linarith [half_volume_closedBall_le_halfBall z r f]

/-- If `closedBall x₀ r ⊆ K` (`0 < r`) and `nikodymDist K L < vol(closedBall 0 (r / 2))`, then
`K` is contained in `closedBall 0 (3 * ‖x₀‖ + 2 * L.circumradius + 2 * r + 2)`. -/
private lemma subset_closedBall_of_closedBall_subset_of_nikodymDist_lt {K L : ConvexBody E}
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hBK : Metric.closedBall x₀ r ⊆ (K : Set E))
    (hN : nikodymDist K L < volume.real (Metric.closedBall (0 : E) (r / 2))) :
    (K : Set E) ⊆ Metric.closedBall (0 : E) (3 * ‖x₀‖ + 2 * L.circumradius + 2 * r + 2) := by
  intro a haK
  by_contra ha_out
  rw [mem_closedBall_zero_iff, not_le] at ha_out
  let m : E := (1 / 2 : ℝ) • (a + x₀)
  have hm_sub : Metric.closedBall m (r / 2) ⊆ (K : Set E) \ (L : Set E) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    let y : E := (2 : ℝ) • w - a
    have hy_ball : y ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show y - x₀ = (2 : ℝ) • (w - m) by dsimp only [y, m]; module,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    refine ⟨?_, fun hwL ↦ ?_⟩
    · rw [show w = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • y by dsimp only [y]; module]
      exact K.convex haK (hBK hy_ball) (by positivity) (by positivity) (by norm_num)
    · have hw_norm := L.norm_le_circumradius hwL
      have hm_norm : ‖m‖ ≤ ‖w‖ + r / 2 := by
        calc ‖m‖ = ‖w - (w - m)‖ := by congr 1; abel
          _ ≤ ‖w‖ + ‖w - m‖ := norm_sub_le w (w - m)
          _ ≤ ‖w‖ + r / 2 := add_le_add le_rfl hw
      have ha_le : ‖a‖ ≤ 2 * ‖m‖ + ‖x₀‖ := by
        rw [show a = (2 : ℝ) • m - x₀ by dsimp only [m]; module]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (by positivity)])
      linarith [norm_nonneg x₀, L.circumradius_nonneg]
  have hvol_le : volume.real (Metric.closedBall m (r / 2)) ≤ nikodymDist K L := by
    rw [nikodymDist_eq_add_sdiff]
    have hKfin : volume ((K : Set E) \ (L : Set E)) ≠ ∞ :=
      measure_ne_top_of_subset sdiff_subset K.isCompact.measure_lt_top.ne
    have hmono := measureReal_mono hm_sub hKfin
    linarith [measureReal_nonneg (μ := (volume : Measure E)) (s := (L : Set E) \ (K : Set E))]
  rw [Measure.addHaar_real_closedBall_center volume m (r / 2)] at hvol_le
  linarith

/-- **Hausdorff–Nikodým convergence equivalence at any full-dimensional convex body `L`**:
for any filter `l` on `ι`, family `K : ι → ConvexBody E`, and convex body `L` with nonempty
interior, `Tendsto K l (𝓝 L)` iff `Tendsto (fun i ↦ nikodymDist (K i) L) l (𝓝 0)`. -/
theorem tendsto_iff_tendsto_nikodymDist_of_nonempty_interior {ι : Type*} {l : Filter ι}
    {K : ι → ConvexBody E} {L : ConvexBody E} (hL : (interior (L : Set E)).Nonempty) :
    Tendsto K l (𝓝 L) ↔ Tendsto (fun i ↦ nikodymDist (K i) L) l (𝓝 0) := by
  refine ⟨tendsto_nikodymDist_of_tendsto, fun hN ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hconst : K = fun _ ↦ L := funext fun i ↦
      ConvexBody.ext ((Subsingleton.eq_univ_of_nonempty (K i).nonempty).trans
        (Subsingleton.eq_univ_of_nonempty L.nonempty).symm)
    rw [hconst]; exact tendsto_const_nhds
  · obtain ⟨x₀, hx₀⟩ := hL
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let r : ℝ := r₀ / 4
    have hr_pos : 0 < r := by positivity
    have h2r_sub : Metric.closedBall x₀ (2 * r) ⊆ (L : Set E) :=
      (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans
        (hr₀_sub.trans interior_subset)
    have hvol_pos : ∀ {ρ : ℝ}, 0 < ρ → 0 < volume.real (Metric.closedBall (0 : E) ρ) := fun hρ ↦ by
      rw [measureReal_def]
      exact ENNReal.toReal_pos
        ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hρ)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
    let δ₀ : ℝ := min (volume.real (Metric.closedBall (0 : E) r) / 2)
      (volume.real (Metric.closedBall (0 : E) (r / 2)))
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos (hvol_pos hr_pos)) (hvol_pos (half_pos hr_pos))
    let R : ℝ := 3 * ‖x₀‖ + 2 * L.circumradius + 2 * r + 2
    let S : Set (ConvexBody E) :=
      {A : ConvexBody E | Metric.closedBall x₀ r ⊆ (A : Set E) ∧
        (A : Set E) ⊆ Metric.closedBall (0 : E) R}
    have hS_cpt : IsCompact S := by
      have hR_cpt : IsCompact {A : ConvexBody E | (A : Set E) ⊆ Metric.closedBall (0 : E) R} :=
        isCompact_setOf_subset_of_isClosed_of_isBounded isClosed_closedBall isBounded_closedBall
      have hcl : IsClosed {A : ConvexBody E | Metric.closedBall x₀ r ⊆ (A : Set E)} := by
        rw [← isSeqClosed_iff_isClosed]
        intro Aseq A hAseq hlim y hy
        rw [A.isClosed.mem_iff_infDist_zero A.nonempty]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
        rw [zero_add]
        obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
        obtain ⟨z, hz, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt (hAseq n hy)
          (by rwa [hausdorffDist_coe]) hausdorffEDist_ne_top
        exact (infDist_le_dist_of_mem hz).trans hyz.le
      exact hR_cpt.of_isClosed_subset (hcl.inter hR_cpt.isClosed) (fun _ h ↦ h.2)
    have hev_lt : ∀ {η : ℝ}, 0 < η → ∀ᶠ i in l, nikodymDist (K i) L < η := fun {η} hη ↦ by
      filter_upwards [Metric.tendsto_nhds.mp hN η hη] with i hi
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (nikodymDist_nonneg _ _)] at hi
    have hev_S : ∀ᶠ i in l, K i ∈ S := by
      filter_upwards [hev_lt hδ₀_pos] with i hi
      have hBi := closedBall_subset_of_nikodymDist_lt h2r_sub (hi.trans_le (min_le_left _ _))
      exact ⟨hBi, subset_closedBall_of_closedBall_subset_of_nikodymDist_lt hr_pos hBi
        (hi.trans_le (min_le_right _ _))⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    let T : Set (ConvexBody E) := S ∩ (Metric.ball L ε)ᶜ
    have hT_cpt : IsCompact T := hS_cpt.inter_right Metric.isOpen_ball.isClosed_compl
    by_cases hT_empty : T = ∅
    · filter_upwards [hev_S] with i hi
      by_contra hnot
      have hmem : K i ∈ T := ⟨hi, by simpa [Metric.mem_ball] using hnot⟩
      rw [hT_empty] at hmem; exact hmem
    · have hcont_N : Continuous fun A : ConvexBody E ↦ nikodymDist A L :=
        continuous_nikodymDist.comp (continuous_id.prodMk continuous_const)
      obtain ⟨A₀, hA₀T, hA₀_min⟩ :=
        hT_cpt.exists_isMinOn (Set.ne_empty_iff_nonempty.mp hT_empty) hcont_N.continuousOn
      have hA₀_int : (interior (A₀ : Set E)).Nonempty :=
        ⟨x₀, interior_mono hA₀T.1.1 (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x₀ hr_pos))⟩
      have hA₀_ne : A₀ ≠ L := fun hEq ↦ hA₀T.2 (hEq ▸ Metric.mem_ball_self hε)
      have hmin_pos : 0 < nikodymDist A₀ L :=
        lt_of_le_of_ne (nikodymDist_nonneg A₀ L) fun h0 ↦ hA₀_ne
          ((nikodymDist_eq_zero_iff_of_nonempty_interior hA₀_int ⟨x₀, hx₀⟩).mp h0.symm)
      filter_upwards [hev_S, hev_lt hmin_pos] with i hiS hilt
      by_contra hnot
      exact absurd (hA₀_min ⟨hiS, by simpa [Metric.mem_ball] using hnot⟩) (not_le.mpr hilt)

/-- **Hausdorff–Nikodým topology equivalence on the subtype of full-dimensional convex bodies**:
a filter converges in `{K : ConvexBody E // (interior (K : Set E)).Nonempty}` with the subspace
Hausdorff topology if and only if the Nikodým distance to the limit tends to `0`. -/
theorem tendsto_subtype_nonempty_interior_iff {ι : Type*} {l : Filter ι}
    {K : ι → {A : ConvexBody E // (interior (A : Set E)).Nonempty}}
    {L : {A : ConvexBody E // (interior (A : Set E)).Nonempty}} :
    Tendsto K l (𝓝 L) ↔ Tendsto (fun i ↦ nikodymDist (K i).val L.val) l (𝓝 0) := by
  rw [tendsto_subtype_rng, tendsto_iff_tendsto_nikodymDist_of_nonempty_interior L.property]

end FullDimensionalEquivalence

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist two distinct full-dimensional
convex bodies (the closed balls of radii `1` and `2`) with strictly positive Nikodým distance. -/
theorem exists_fullDim_distinct_nikodymDist_pos_finTwo :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      K ≠ L ∧ 0 < nikodymDist K L := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 zero_le_one
  let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedBall 0 _ (by norm_num : (0 : ℝ) ≤ 2)
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨0, by
      rw [coe_closedBall]
      exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)⟩
  have hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨0, by
      rw [coe_closedBall]
      exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 2))⟩
  have hKL_ne : K ≠ L := by
    intro hEq
    have hmem : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ K := by
      rw [hEq, mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      simp [PiLp.norm_single]
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmem
    simp [PiLp.norm_single] at hmem
  have hpos : 0 < nikodymDist K L :=
    lt_of_le_of_ne (nikodymDist_nonneg K L) fun h0 ↦
      hKL_ne ((nikodymDist_eq_zero_iff_of_nonempty_interior hK_int hL_int).mp h0.symm)
  exact ⟨K, L, hK_int, hL_int, hKL_ne, hpos⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the nonempty-interior hypothesis in
`ConvexBody.nikodymDist_eq_zero_iff_of_nonempty_interior` is essential — there exist two distinct
compact convex segments (hence with empty interior and zero area) whose Nikodým distance is `0`
while their Hausdorff distance is strictly positive. -/
theorem exists_distinct_nikodymDist_zero_finTwo :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      K ≠ L ∧ 0 < dist K L ∧ nikodymDist K L = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(fun t : ℝ ↦ t • e₀) '' Icc 0 1,
      (convex_Icc (0 : ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ _ e₀),
      isCompact_Icc.image (by fun_prop), ⟨0, 0, ⟨le_rfl, zero_le_one⟩, zero_smul _ _⟩⟩
  let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(fun t : ℝ ↦ t • e₁) '' Icc 0 1,
      (convex_Icc (0 : ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ _ e₁),
      isCompact_Icc.image (by fun_prop), ⟨0, 0, ⟨le_rfl, zero_le_one⟩, zero_smul _ _⟩⟩
  have hKL_ne : K ≠ L := by
    intro hEq
    have he0_K : e₀ ∈ K := ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
    rw [hEq] at he0_K
    obtain ⟨t, _, ht⟩ := he0_K
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ht
    simp [e₀, e₁] at h0
  have hvol_span : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      volume ((fun t : ℝ ↦ t • v) '' Icc (0 : ℝ) 1) = 0 := by
    intro v hv
    have hproper : (ℝ ∙ v) ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
      omega
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume (ℝ ∙ v) hproper)
    rintro _ ⟨t, _, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton v))
  have hvolK : volume (K : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    hvol_span e₀ fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀] at this
  have hvolL : volume (L : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    hvol_span e₁ fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp [e₁] at this
  have hN0 : nikodymDist K L = 0 := by
    rw [nikodymDist_def, measureReal_def]
    have hsd0 : volume ((K : Set (EuclideanSpace ℝ (Fin 2))) ∆ L) = 0 :=
      measure_mono_null symmDiff_subset_union
        (le_antisymm ((measure_union_le _ _).trans (by rw [hvolK, hvolL, add_zero])) zero_le)
    rw [hsd0, ENNReal.toReal_zero]
  exact ⟨K, L, hKL_ne, dist_pos.mpr hKL_ne, hN0⟩

end Witnesses

end ConvexBody
