/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.SubspaceBall
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Intrinsic Ball Volume Estimates for Convex Sets

This module establishes quantitative intrinsic ball volume formulas and Ahlfors-type lower
volume bounds for convex sets in finite-dimensional Euclidean spaces with respect to the
Euclidean Hausdorff measure `μHE[s]`, where `s = Module.finrank ℝ (affineSpan ℝ K).direction`
is the intrinsic (affine) dimension of `K`, expressed in terms of the canonical unit Euclidean ball
volume `EuclideanSpace.unitBallVolume`.

## Main definitions

- `Convex.affineInradius`: the supremum of positive radii `t` for which the intrinsic open ball
  `Metric.ball x₀ t ∩ affineSpan ℝ K` is contained in `K`.
- `Convex.affineOutradius`: the infimum of positive radii `t` for which `K` is contained in
  `Metric.ball x₀ t ∩ affineSpan ℝ K`.
- `Convex.intrinsicBallVolumeConst`: the explicit Ahlfors lower-bound constant
  `EuclideanSpace.unitBallVolume s * (min r 1 / (2 * max (R + r) 1)) ^ s`.

## Main results

- `Convex.exists_inradius_outradius_of_isBounded`, `Convex.exists_inradius_outradius_of_isCompact`:
  every point `x₀ ∈ intrinsicInterior ℝ K` of a bounded (or compact) set `K` admits radii
  `0 < r ≤ R` sandwiching `K` between intrinsic open balls around `x₀`.
- `Convex.affineInradius_pos`, `Convex.affineInradius_le_affineOutradius`,
  `Convex.ball_affineInradius_inter_affineSpan_subset`,
  `Convex.subset_closedBall_affineOutradius`: positivity, ordering, and extremal ball inclusions for
  `affineInradius` and `affineOutradius`.
- `Convex.euclideanHausdorffMeasure_ball_inter_affineSubspace`,
  `Convex.euclideanHausdorffMeasure_ball_inter_affineSubspace_of_pos_finrank`,
  `Convex.euclideanHausdorffMeasure_closedBall_inter_affineSubspace`: exact `μHE[s]` volume of
  open and closed Euclidean balls intersected with an `s`-dimensional affine subspace.
- `Convex.euclideanHausdorffMeasure_lt_top_of_isBounded`,
  `Convex.euclideanHausdorffMeasure_lt_top_of_isCompact`,
  `Convex.euclideanHausdorffMeasure_pos_of_convex`: finiteness and positivity of the intrinsic
  `s`-dimensional volume of a nonempty bounded convex set.
- `Convex.homothetic_ball_inter_affineSpan_subset`: homothetic contraction of an intrinsic ball
  centered at `x₀ ∈ affineSpan ℝ K` towards any point `x ∈ K`.
- `Convex.intrinsicBallVolumeLower`, `Convex.intrinsicBallVolumeLower_toReal`,
  `Convex.intrinsicBallVolumeLower_zero`, `Convex.intrinsicBallVolumeLower_zero_toReal`,
  `Convex.intrinsicBallVolumeLower_of_affineRadii`,
  `Convex.intrinsicBallVolumeLower_of_affineRadii_toReal`,
  `Convex.exists_intrinsicBallVolumeLower_of_isCompact`: Ahlfors-type lower bounds on
  `μHE[s] (Metric.ball x ε ∩ K)` for every `x ∈ K` and `ε ∈ (0, 1]`.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, Cambridge, 1995, `doi:10.1017/cbo9780511623813`,
  ISBN 0-521-46576-1.
- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag,
  Berlin–Heidelberg, 1996, `doi:10.1007/978-3-642-62010-2`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014,
  `doi:10.1017/cbo9781139003858`, ISBN 978-1-107-60101-7.
- P. M. Gruber, *Convex and Discrete Geometry*, Springer, Berlin–Heidelberg, 2007,
  `doi:10.1007/978-3-540-71133-9`, ISBN 978-3-540-71132-2.
* Oscar Leong, Yann Traonmilin, *A Recovery Theory for Diffusion Priors: Deterministic Analysis
  of the Implicit Prior Algorithm*, arXiv:2509.20511 (2025) (source licensed under CC BY 4.0).

## Tags

convex set, affine span, intrinsic interior, affine inradius, affine outradius,
Euclidean Hausdorff measure, Ahlfors lower bound
-/

public section

open MeasureTheory Metric Module Real Set
open scoped ENNReal

namespace Convex

/-! ### Ahlfors constant and affine radii -/

private theorem sqrt_pi_pow_div_gamma_eq_unitBallVolume (s : ℕ) :
    √Real.pi ^ s / Real.Gamma ((s : ℝ) / 2 + 1) = EuclideanSpace.unitBallVolume s := by
  rw [EuclideanSpace.unitBallVolume_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

/-- Explicit constant `κ_s * (min r 1 / (2 * max (R + r) 1)) ^ s` for the intrinsic Ahlfors
lower volume bound of a convex set sandwiched between balls of radii `r` and `R`, where
`κ_s = EuclideanSpace.unitBallVolume s`. -/
noncomputable def intrinsicBallVolumeConst (s : ℕ) (r R : ℝ) : ℝ :=
  EuclideanSpace.unitBallVolume s * (min r 1 / (2 * max (R + r) 1)) ^ s

/-- Unfolding identity for `intrinsicBallVolumeConst`. -/
theorem intrinsicBallVolumeConst_def (s : ℕ) (r R : ℝ) :
    intrinsicBallVolumeConst s r R =
      EuclideanSpace.unitBallVolume s * (min r 1 / (2 * max (R + r) 1)) ^ s := by
  rfl

/-- At intrinsic dimension `s = 0`, `intrinsicBallVolumeConst 0 r R = 1`. -/
@[simp] theorem intrinsicBallVolumeConst_zero_dim (r R : ℝ) :
    intrinsicBallVolumeConst 0 r R = 1 := by
  simp [intrinsicBallVolumeConst_def, EuclideanSpace.unitBallVolume_zero]

/-- Positivity of `intrinsicBallVolumeConst` when `0 < r`. -/
theorem intrinsicBallVolumeConst_pos (s : ℕ) {r R : ℝ} (hr : 0 < r) :
    0 < intrinsicBallVolumeConst s r R := by
  rw [intrinsicBallVolumeConst_def]
  apply mul_pos (EuclideanSpace.unitBallVolume_pos s)
  apply pow_pos
  apply div_pos (lt_min hr zero_lt_one)
  have hmax : (0 : ℝ) < max (R + r) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  linarith

/-- Nonnegativity of `intrinsicBallVolumeConst` when `0 < r`. -/
theorem intrinsicBallVolumeConst_nonneg (s : ℕ) {r R : ℝ} (hr : 0 < r) :
    0 ≤ intrinsicBallVolumeConst s r R :=
  (intrinsicBallVolumeConst_pos s hr).le

/-! ### Affine inradius, outradius, and intrinsic interior balls -/

section Radii

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intrinsic (affine) inradius of `K` at `x₀`: the supremum of positive radii `t` for which
`Metric.ball x₀ t ∩ affineSpan ℝ K ⊆ K`. -/
noncomputable def affineInradius (K : Set E) (x₀ : E) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E) ⊆ K}

/-- Unfolding identity for `affineInradius`. -/
theorem affineInradius_def (K : Set E) (x₀ : E) :
    affineInradius K x₀ =
      sSup {t : ℝ | 0 < t ∧ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E) ⊆ K} := by
  rfl

/-- The intrinsic (affine) outradius of `K` at `x₀`: the infimum of positive radii `t` for which
`K ⊆ Metric.ball x₀ t ∩ affineSpan ℝ K`. -/
noncomputable def affineOutradius (K : Set E) (x₀ : E) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ K ⊆ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E)}

/-- Unfolding identity for `affineOutradius`. -/
theorem affineOutradius_def (K : Set E) (x₀ : E) :
    affineOutradius K x₀ =
      sInf {t : ℝ | 0 < t ∧ K ⊆ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E)} := by
  rfl

/-- Every set whose affine span has positive dimension is nonempty. -/
theorem nonempty_of_one_le_finrank_affineSpan {K : Set E}
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction) : K.Nonempty := by
  by_contra hK
  rw [Set.not_nonempty_iff_eq_empty] at hK
  subst hK
  rw [(affineSpan_eq_bot ℝ).mpr rfl, AffineSubspace.direction_bot, finrank_bot] at hs
  exact Nat.not_succ_le_zero 0 hs

/-- Every convex set whose affine span has positive dimension has nonempty intrinsic interior. -/
theorem intrinsicInterior_nonempty_of_one_le_finrank [FiniteDimensional ℝ E] {K : Set E}
    (hK : Convex ℝ K) (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction) :
    (intrinsicInterior ℝ K).Nonempty :=
  (nonempty_of_one_le_finrank_affineSpan hs).intrinsicInterior hK

/-- Every point in the intrinsic interior of `K` admits a positive radius `r` such that
`Metric.ball x₀ r ∩ affineSpan ℝ K ⊆ K`. -/
theorem exists_ball_inter_affineSpan_subset_of_mem_intrinsicInterior {K : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K) :
    ∃ r > 0, Metric.ball x₀ r ∩ (affineSpan ℝ K : Set E) ⊆ K := by
  rcases hx₀ with ⟨y, hy, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  rcases hy with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun z hz ↦ hball (show (⟨z, hz.2⟩ : affineSpan ℝ K) ∈ Metric.ball y r from hz.1)⟩

/-- Every point in the intrinsic interior of a bounded set `K` admits radii `0 < r ≤ R`
sandwiching `K` between intrinsic open balls around `x₀`. -/
theorem exists_inradius_outradius_of_isBounded {K : Set E} {x₀ : E}
    (hK : Bornology.IsBounded K) (hx₀ : x₀ ∈ intrinsicInterior ℝ K) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧
      Metric.ball x₀ r ∩ (affineSpan ℝ K : Set E) ⊆ K ∧
      K ⊆ Metric.ball x₀ R ∩ (affineSpan ℝ K : Set E) := by
  rcases exists_ball_inter_affineSpan_subset_of_mem_intrinsicInterior hx₀ with ⟨r, hr, hsub⟩
  rcases hK.subset_ball x₀ with ⟨R₀, hR₀⟩
  refine ⟨r, max R₀ r, hr, le_max_right _ _, hsub, fun z hz ↦ ?_⟩
  exact ⟨Metric.ball_subset_ball (le_max_left _ _) (hR₀ hz), subset_affineSpan ℝ K hz⟩

/-- Every point in the intrinsic interior of a compact set `K` admits radii `0 < r ≤ R`
sandwiching `K` between intrinsic open balls around `x₀`. -/
theorem exists_inradius_outradius_of_isCompact {K : Set E} {x₀ : E}
    (hK : IsCompact K) (hx₀ : x₀ ∈ intrinsicInterior ℝ K) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧
      Metric.ball x₀ r ∩ (affineSpan ℝ K : Set E) ⊆ K ∧
      K ⊆ Metric.ball x₀ R ∩ (affineSpan ℝ K : Set E) :=
  exists_inradius_outradius_of_isBounded hK.isBounded hx₀

/-- If `K` has positive affine dimension, any intrinsic ball radius contained in `K` is bounded
above by any radius whose ball around `x₀` contains `K`. -/
private theorem inradius_le_outradius_aux {K : Set E} {x₀ : E} {t R : ℝ}
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction)
    (hx₀ : x₀ ∈ affineSpan ℝ K)
    (hR : 0 < R)
    (ht : Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E) ⊆ K)
    (hK : K ⊆ Metric.ball x₀ R ∩ (affineSpan ℝ K : Set E)) : t ≤ R := by
  by_contra hlt
  push Not at hlt
  have hnt : Nontrivial (affineSpan ℝ K).direction :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le zero_lt_one hs)
  rcases exists_ne (0 : (affineSpan ℝ K).direction) with ⟨v, hv⟩
  have hv0 : (v : E) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hnorm : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv0
  let u : E := (R / ‖(v : E)‖) • (v : E)
  have hu_dir : u ∈ (affineSpan ℝ K).direction :=
    (affineSpan ℝ K).direction.smul_mem _ v.property
  have hy_aff : u + x₀ ∈ affineSpan ℝ K := by
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hu_dir hx₀
  have hdist : dist (u + x₀) x₀ = R := by
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hnorm), div_mul_cancel₀ _ hnorm.ne']
  have hy_K : u + x₀ ∈ K := ht ⟨by simp [Metric.mem_ball, hdist, hlt], hy_aff⟩
  have hy_ball : dist (u + x₀) x₀ < R := (hK hy_K).1
  linarith

private theorem inradius_set_nonempty {K : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K) :
    {t : ℝ | 0 < t ∧ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E) ⊆ K}.Nonempty :=
  let ⟨r, hr, hsub⟩ := exists_ball_inter_affineSpan_subset_of_mem_intrinsicInterior hx₀
  ⟨r, hr, hsub⟩

private theorem outradius_set_nonempty {K : Set E} {x₀ : E} (hK : Bornology.IsBounded K) :
    {t : ℝ | 0 < t ∧ K ⊆ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E)}.Nonempty := by
  rcases hK.subset_ball x₀ with ⟨R₀, hR₀⟩
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz ↦ ?_⟩
  exact ⟨Metric.ball_subset_ball (le_max_left _ _) (hR₀ hz), subset_affineSpan ℝ K hz⟩

private theorem inradius_set_bddAbove {K : Set E} {x₀ : E}
    (hK : Bornology.IsBounded K)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction)
    (hx₀ : x₀ ∈ affineSpan ℝ K) :
    BddAbove {t : ℝ | 0 < t ∧ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E) ⊆ K} := by
  rcases outradius_set_nonempty (x₀ := x₀) hK with ⟨R, hR, hKR⟩
  exact ⟨R, fun _ ht ↦ inradius_le_outradius_aux hs hx₀ hR ht.2 hKR⟩

/-- For a bounded set `K` of positive affine dimension and `x₀ ∈ intrinsicInterior ℝ K`,
`affineInradius K x₀` is strictly positive. -/
theorem affineInradius_pos {K : Set E} {x₀ : E}
    (hK : Bornology.IsBounded K)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K) :
    0 < affineInradius K x₀ := by
  rcases exists_ball_inter_affineSpan_subset_of_mem_intrinsicInterior hx₀ with ⟨r, hr, hsub⟩
  have hbdd := inradius_set_bddAbove hK hs (subset_affineSpan ℝ K (intrinsicInterior_subset hx₀))
  exact lt_of_lt_of_le hr (le_csSup hbdd ⟨hr, hsub⟩)

/-- For a bounded set `K` of positive affine dimension and `x₀ ∈ intrinsicInterior ℝ K`,
`affineInradius K x₀ ≤ affineOutradius K x₀`. -/
theorem affineInradius_le_affineOutradius {K : Set E} {x₀ : E}
    (hK : Bornology.IsBounded K)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K) :
    affineInradius K x₀ ≤ affineOutradius K x₀ := by
  rw [affineInradius_def, affineOutradius_def]
  have hx₀_aff : x₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K (intrinsicInterior_subset hx₀)
  refine le_csInf (outradius_set_nonempty hK) fun R hR ↦ ?_
  exact csSup_le (inradius_set_nonempty hx₀) fun _ ht ↦
    inradius_le_outradius_aux hs hx₀_aff hR.1 ht.2 hR.2

/-- Whenever `0 < affineInradius K x₀`, the intrinsic open ball of radius `affineInradius K x₀`
around `x₀` is contained in `K`. -/
theorem ball_affineInradius_inter_affineSpan_subset {K : Set E} {x₀ : E}
    (hr : 0 < affineInradius K x₀) :
    Metric.ball x₀ (affineInradius K x₀) ∩ (affineSpan ℝ K : Set E) ⊆ K := by
  intro y hy
  set S : Set ℝ := {t : ℝ | 0 < t ∧ Metric.ball x₀ t ∩ (affineSpan ℝ K : Set E) ⊆ K}
  have hrS : 0 < sSup S := by simpa [affineInradius_def, S] using hr
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Real.sSup_empty] at hrS
    exact lt_irrefl 0 hrS
  have hbdd : BddAbove S := by
    by_contra h
    rw [Real.sSup_of_not_bddAbove h] at hrS
    exact lt_irrefl 0 hrS
  have hlt : dist y x₀ < sSup S := hy.1
  rcases (lt_csSup_iff hbdd hne).mp hlt with ⟨t, ht, hyt⟩
  exact ht.2 ⟨hyt, hy.2⟩

/-- Every bounded set `K` is contained in the closed ball around `x₀` of radius
`affineOutradius K x₀`. -/
theorem subset_closedBall_affineOutradius {K : Set E} {x₀ : E}
    (hK : Bornology.IsBounded K) :
    K ⊆ Metric.closedBall x₀ (affineOutradius K x₀) := by
  intro y hy
  rw [Metric.mem_closedBall, affineOutradius_def]
  refine le_csInf (outradius_set_nonempty hK) fun t ht ↦ ?_
  exact le_of_lt (ht.2 hy).1

end Radii

section AffineBallVolume

open scoped Pointwise

private lemma vadd_direction_inter_eq_inter_vadd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AffineSubspace ℝ E) {y : E} (hy : y ∈ A) (S : Set E) :
    y +ᵥ ((A.direction : Set E) ∩ S) = (y +ᵥ S) ∩ (A : Set E) := by
  ext z
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_inter_iff, SetLike.mem_coe,
    vadd_eq_add, neg_add_eq_sub]
  refine ⟨fun ⟨hz_dir, hzS⟩ ↦ ⟨hzS, ?_⟩, fun ⟨hzS, hzA⟩ ↦ ⟨?_, hzS⟩⟩
  · have hz_add : (z - y) + y ∈ A := by
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hz_dir hy
    simpa [sub_add_cancel] using hz_add
  · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hzA hy

private lemma vadd_direction_inter_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AffineSubspace ℝ E) {y : E} (hy : y ∈ A) (ρ : ℝ) :
    y +ᵥ ((A.direction : Set E) ∩ Metric.ball (0 : E) ρ) =
      Metric.ball y ρ ∩ (A : Set E) := by
  rw [vadd_direction_inter_eq_inter_vadd A hy, vadd_ball_zero]

private lemma vadd_direction_inter_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : AffineSubspace ℝ E) {y : E} (hy : y ∈ A) (ρ : ℝ) :
    y +ᵥ ((A.direction : Set E) ∩ Metric.closedBall (0 : E) ρ) =
      Metric.closedBall y ρ ∩ (A : Set E) := by
  rw [vadd_direction_inter_eq_inter_vadd A hy, vadd_closedBall_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact `s`-dimensional Euclidean Hausdorff measure of an open ball of nonnegative radius `ρ`
centered on an affine subspace `A` of positive dimension `s ≥ 1`. -/
theorem euclideanHausdorffMeasure_ball_inter_affineSubspace_of_pos_finrank
    (A : AffineSubspace ℝ E) (hs : 1 ≤ Module.finrank ℝ A.direction)
    {y : E} (hy : y ∈ A) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    μHE[Module.finrank ℝ A.direction] (Metric.ball y ρ ∩ (A : Set E)) =
      ENNReal.ofReal (ρ ^ Module.finrank ℝ A.direction *
        EuclideanSpace.unitBallVolume (Module.finrank ℝ A.direction)) := by
  set s := Module.finrank ℝ A.direction
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (lt_of_lt_of_le zero_lt_one hs)
  let T : EuclideanSpace ℝ (Fin s) ≃ₗᵢ[ℝ] A.direction :=
    (stdOrthonormalBasis ℝ A.direction).repr.symm
  have hiso : Isometry (A.direction.subtype ∘ T) := isometry_subtypeVal.comp T.isometry
  rw [← vadd_direction_inter_ball A hy ρ, measure_vadd,
    ← EuclideanSpace.image_ball_subspaceIsometry A.direction T ρ,
    hiso.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (pow_nonneg hρ s),
    sqrt_pi_pow_div_gamma_eq_unitBallVolume]

/-- Exact `s`-dimensional Euclidean Hausdorff measure of an open ball of positive radius `ρ`
centered on an `s`-dimensional affine subspace `A`. -/
theorem euclideanHausdorffMeasure_ball_inter_affineSubspace
    (A : AffineSubspace ℝ E) {y : E} (hy : y ∈ A) {ρ : ℝ} (hρ : 0 < ρ) :
    μHE[Module.finrank ℝ A.direction] (Metric.ball y ρ ∩ (A : Set E)) =
      ENNReal.ofReal (ρ ^ Module.finrank ℝ A.direction *
        EuclideanSpace.unitBallVolume (Module.finrank ℝ A.direction)) := by
  by_cases hs : Module.finrank ℝ A.direction = 0
  · rw [hs]
    have hdir : A.direction = ⊥ := Submodule.finrank_eq_zero.mp hs
    have hset : Metric.ball y ρ ∩ (A : Set E) = {y} := by
      ext z
      simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hz⟩
        have hsub : z - y ∈ A.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz hy
        rw [hdir, Submodule.mem_bot] at hsub
        exact sub_eq_zero.mp hsub
      · rintro rfl
        exact ⟨by simpa using hρ, hy⟩
    rw [hset, Measure.euclideanHausdorffMeasure_zero]
    simp [EuclideanSpace.unitBallVolume_zero]
  · exact euclideanHausdorffMeasure_ball_inter_affineSubspace_of_pos_finrank A
      (Nat.one_le_iff_ne_zero.mpr hs) hy hρ.le

/-- Exact `s`-dimensional Euclidean Hausdorff measure of a closed ball of nonnegative radius `ρ`
centered on an `s`-dimensional affine subspace `A`. -/
theorem euclideanHausdorffMeasure_closedBall_inter_affineSubspace
    (A : AffineSubspace ℝ E) {y : E} (hy : y ∈ A) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    μHE[Module.finrank ℝ A.direction] (Metric.closedBall y ρ ∩ (A : Set E)) =
      ENNReal.ofReal (ρ ^ Module.finrank ℝ A.direction *
        EuclideanSpace.unitBallVolume (Module.finrank ℝ A.direction)) := by
  rw [← vadd_direction_inter_closedBall A hy ρ,
    EuclideanSpace.euclideanHausdorffMeasure_vadd_subspace_inter_closedBall A.direction rfl y hρ,
    mul_comm]

/-- Every bounded subset `K` of a finite-dimensional Euclidean space has finite intrinsic
`s`-dimensional Euclidean Hausdorff measure, where `s = finrank ℝ (affineSpan ℝ K).direction`. -/
theorem euclideanHausdorffMeasure_lt_top_of_isBounded {K : Set E} (hK : Bornology.IsBounded K) :
    μHE[Module.finrank ℝ (affineSpan ℝ K).direction] K < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · rcases hK.subset_ball x₀ with ⟨R₀, hR₀⟩
    set R := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hsub : K ⊆ Metric.ball x₀ R ∩ (affineSpan ℝ K : Set E) := fun z hz ↦
      ⟨Metric.ball_subset_ball (le_max_left _ _) (hR₀ hz), subset_affineSpan ℝ K hz⟩
    calc
      μHE[Module.finrank ℝ (affineSpan ℝ K).direction] K
          ≤ μHE[Module.finrank ℝ (affineSpan ℝ K).direction]
              (Metric.ball x₀ R ∩ (affineSpan ℝ K : Set E)) := measure_mono hsub
      _ = ENNReal.ofReal (R ^ Module.finrank ℝ (affineSpan ℝ K).direction *
            EuclideanSpace.unitBallVolume (Module.finrank ℝ (affineSpan ℝ K).direction)) :=
          euclideanHausdorffMeasure_ball_inter_affineSubspace (affineSpan ℝ K)
            (subset_affineSpan ℝ K hx₀) hR
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- Every compact subset `K` has finite intrinsic `s`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_lt_top_of_isCompact {K : Set E} (hK : IsCompact K) :
    μHE[Module.finrank ℝ (affineSpan ℝ K).direction] K < ⊤ :=
  euclideanHausdorffMeasure_lt_top_of_isBounded hK.isBounded

/-- Every nonempty convex subset `K` has strictly positive intrinsic `s`-dimensional Euclidean
Hausdorff measure, where `s = finrank ℝ (affineSpan ℝ K).direction`. -/
theorem euclideanHausdorffMeasure_pos_of_convex {K : Set E} (hK : Convex ℝ K)
    (hne : K.Nonempty) :
    0 < μHE[Module.finrank ℝ (affineSpan ℝ K).direction] K := by
  rcases hne.intrinsicInterior hK with ⟨x₀, hx₀⟩
  rcases exists_ball_inter_affineSpan_subset_of_mem_intrinsicInterior hx₀ with ⟨r, hr, hsub⟩
  have hpos :
      0 < r ^ Module.finrank ℝ (affineSpan ℝ K).direction *
        EuclideanSpace.unitBallVolume (Module.finrank ℝ (affineSpan ℝ K).direction) :=
    mul_pos (pow_pos hr _) (EuclideanSpace.unitBallVolume_pos _)
  calc
    0 < ENNReal.ofReal (r ^ Module.finrank ℝ (affineSpan ℝ K).direction *
          EuclideanSpace.unitBallVolume (Module.finrank ℝ (affineSpan ℝ K).direction)) :=
        ENNReal.ofReal_pos.mpr hpos
    _ = μHE[Module.finrank ℝ (affineSpan ℝ K).direction]
          (Metric.ball x₀ r ∩ (affineSpan ℝ K : Set E)) :=
        (euclideanHausdorffMeasure_ball_inter_affineSubspace (affineSpan ℝ K)
          (subset_affineSpan ℝ K (intrinsicInterior_subset hx₀)) hr).symm
    _ ≤ μHE[Module.finrank ℝ (affineSpan ℝ K).direction] K := measure_mono hsub

end AffineBallVolume

/-! ### Ahlfors-type lower volume bound for convex sets -/

section HomotheticBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma homotheticScale_pos_and_le_one {r R ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < ε / (2 * max (R + r) 1) ∧ ε / (2 * max (R + r) 1) ≤ 1 := by
  have hM1 : (1 : ℝ) ≤ max (R + r) 1 := le_max_right _ _
  have h2Mpos : 0 < 2 * max (R + r) 1 := by linarith
  exact ⟨div_pos hε0 h2Mpos, (div_le_one h2Mpos).mpr (by linarith)⟩

private lemma convex_comb_mem_affineSpan {K : Set E} {x x₀ : E} {δ : ℝ}
    (hx : x ∈ K) (hx₀ : x₀ ∈ affineSpan ℝ K) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) • x + δ • x₀ ∈ affineSpan ℝ K :=
  (affineSpan ℝ K).convex (subset_affineSpan ℝ K hx) hx₀ (sub_nonneg.mpr hδ1) hδ0 (by ring)

/-- Homothetic ball inclusion: if `K` is convex, `x₀ ∈ affineSpan ℝ K`,
`Metric.ball x₀ r ∩ affineSpan ℝ K ⊆ K`, and `K ⊆ Metric.closedBall x₀ R`, then for every `x ∈ K`
and `0 < ε ≤ 1`, the homothetic intrinsic ball around `x_δ = (1 - δ) • x + δ • x₀` of radius
`δ * min r 1` (with `δ = ε / (2 * max (R + r) 1)`) lies inside `Metric.ball x ε ∩ K`. -/
theorem homothetic_ball_inter_affineSpan_subset {K : Set E} {x₀ x : E} {r R ε : ℝ}
    (hK : Convex ℝ K)
    (hx₀ : x₀ ∈ affineSpan ℝ K)
    (hr : 0 < r)
    (hball : Metric.ball x₀ r ∩ (affineSpan ℝ K : Set E) ⊆ K)
    (hbound : K ⊆ Metric.closedBall x₀ R)
    (hx : x ∈ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let δ := ε / (2 * max (R + r) 1)
    Metric.ball ((1 - δ) • x + δ • x₀) (δ * min r 1) ∩ (affineSpan ℝ K : Set E) ⊆
      Metric.ball x ε ∩ K := by
  intro δ y hy
  -- Step 1: bound the homothetic ratio `0 < δ ≤ 1` and locate `xδ ∈ affineSpan ℝ K`.
  set M := max (R + r) 1
  have h2Mpos : 0 < 2 * M := by linarith [le_max_right (R + r) 1]
  have hδpos : 0 < δ := (homotheticScale_pos_and_le_one (r := r) (R := R) hε0 hε1).1
  have hδle : δ ≤ 1 := (homotheticScale_pos_and_le_one (r := r) (R := R) hε0 hε1).2
  have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδle
  set xδ := (1 - δ) • x + δ • x₀
  have hxδ_aff : xδ ∈ affineSpan ℝ K := convex_comb_mem_affineSpan hx hx₀ hδpos.le hδle
  -- Step 2: invert the homothety around `x` to place `z = x₀ + δ⁻¹ • (y - xδ)` in `K`, hence
  -- `y ∈ K`.
  set z := x₀ + δ⁻¹ • (y - xδ)
  have hy_sub_dir : y - xδ ∈ (affineSpan ℝ K).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy.2 hxδ_aff
  have hz_aff : z ∈ affineSpan ℝ K := by
    have hsmul : δ⁻¹ • (y - xδ) ∈ (affineSpan ℝ K).direction :=
      (affineSpan ℝ K).direction.smul_mem _ hy_sub_dir
    simpa [z, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsmul hx₀
  have hy_dist : ‖y - xδ‖ < δ * min r 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy.1
  have hz_ball : z ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - x₀ = δ⁻¹ • (y - xδ) := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδpos)]
    calc
      δ⁻¹ * ‖y - xδ‖ < δ⁻¹ * (δ * min r 1) :=
        mul_lt_mul_of_pos_left hy_dist (inv_pos.mpr hδpos)
      _ = min r 1 := by field_simp [hδpos.ne']
      _ ≤ r := min_le_left _ _
  have hy_eq : y = (1 - δ) • x + δ • z := by
    have hδne : δ ≠ 0 := hδpos.ne'
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ hδne, one_smul, xδ]
    module
  have hy_K : y ∈ K := by
    rw [hy_eq]
    exact hK hx (hball ⟨hz_ball, hz_aff⟩) h1mδ hδpos.le (by ring)
  -- Step 3: bound `‖y - x‖ < ε` via the triangle inequality and `x ∈ closedBall x₀ R`.
  have hx_dist : ‖x₀ - x‖ ≤ R := by
    have h : dist x x₀ ≤ R := by simpa [Metric.mem_closedBall] using hbound hx
    rwa [dist_comm, dist_eq_norm] at h
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp : y - x = (y - xδ) + δ • (x₀ - x) := by
      simp only [xδ]
      module
    have hnorm_smul : ‖δ • (x₀ - x)‖ ≤ δ * R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
      exact mul_le_mul_of_nonneg_left hx_dist hδpos.le
    have hsum_le : min r 1 + R ≤ 2 * M := by
      linarith [min_le_left r 1, le_max_left (R + r) 1]
    calc
      ‖y - x‖ = ‖(y - xδ) + δ • (x₀ - x)‖ := by rw [hdecomp]
      _ ≤ ‖y - xδ‖ + ‖δ • (x₀ - x)‖ := norm_add_le _ _
      _ < δ * min r 1 + δ * R := add_lt_add_of_lt_of_le hy_dist hnorm_smul
      _ = δ * (min r 1 + R) := by ring
      _ ≤ δ * (2 * M) := mul_le_mul_of_nonneg_left hsum_le hδpos.le
      _ = ε := by
        dsimp only [δ, M]
        field_simp [h2Mpos.ne']
  exact ⟨hy_ball, hy_K⟩

end HomotheticBall

section AhlforsLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- General Ahlfors-type lower volume bound for convex sets with respect to `μHE[s]`:
if `K` is convex with `x₀ ∈ intrinsicInterior ℝ K`, `Metric.ball x₀ r ∩ affineSpan ℝ K ⊆ K`,
and `K ⊆ Metric.closedBall x₀ R`, then for every `x ∈ K` and `0 < ε ≤ 1`,
`ENNReal.ofReal (intrinsicBallVolumeConst s r R * ε ^ s) ≤ μHE[s] (Metric.ball x ε ∩ K)`. -/
theorem intrinsicBallVolumeLower {K : Set E} {x₀ x : E} {r R ε : ℝ}
    (hK : Convex ℝ K)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K)
    (hr : 0 < r)
    (hball : Metric.ball x₀ r ∩ (affineSpan ℝ K : Set E) ⊆ K)
    (hbound : K ⊆ Metric.closedBall x₀ R)
    (hx : x ∈ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal
      (intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ K).direction) r R *
        ε ^ Module.finrank ℝ (affineSpan ℝ K).direction) ≤
      μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K) := by
  set s := Module.finrank ℝ (affineSpan ℝ K).direction
  set M := max (R + r) 1
  set δ := ε / (2 * M)
  set xδ := (1 - δ) • x + δ • x₀
  have hδpos : 0 < δ := (homotheticScale_pos_and_le_one (r := r) (R := R) hε0 hε1).1
  have hδle : δ ≤ 1 := (homotheticScale_pos_and_le_one (r := r) (R := R) hε0 hε1).2
  have hx₀_aff : x₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K (intrinsicInterior_subset hx₀)
  have hxδ_aff : xδ ∈ affineSpan ℝ K := convex_comb_mem_affineSpan hx hx₀_aff hδpos.le hδle
  have hρpos : 0 < δ * min r 1 := mul_pos hδpos (lt_min hr zero_lt_one)
  have hsub := homothetic_ball_inter_affineSpan_subset hK hx₀_aff hr hball hbound hx hε0 hε1
  have hvol :=
    euclideanHausdorffMeasure_ball_inter_affineSubspace (affineSpan ℝ K) hxδ_aff hρpos
  have hconst_eq :
      (δ * min r 1) ^ s * EuclideanSpace.unitBallVolume s =
        intrinsicBallVolumeConst s r R * ε ^ s := by
    rw [intrinsicBallVolumeConst_def]
    have hmul : δ * min r 1 = (min r 1 / (2 * M)) * ε := by
      dsimp only [δ]
      ring
    rw [hmul, mul_pow]
    ring
  calc
    ENNReal.ofReal (intrinsicBallVolumeConst s r R * ε ^ s)
        = ENNReal.ofReal ((δ * min r 1) ^ s * EuclideanSpace.unitBallVolume s) := by rw [hconst_eq]
    _ = μHE[s] (Metric.ball xδ (δ * min r 1) ∩ (affineSpan ℝ K : Set E)) := hvol.symm
    _ ≤ μHE[s] (Metric.ball x ε ∩ K) := measure_mono hsub

/-- Real-valued (`.toReal`) version of `Convex.intrinsicBallVolumeLower`. -/
theorem intrinsicBallVolumeLower_toReal {K : Set E} {x₀ x : E} {r R ε : ℝ}
    (hK : Convex ℝ K)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K)
    (hr : 0 < r)
    (hball : Metric.ball x₀ r ∩ (affineSpan ℝ K : Set E) ⊆ K)
    (hbound : K ⊆ Metric.closedBall x₀ R)
    (hx : x ∈ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ K).direction) r R *
      ε ^ Module.finrank ℝ (affineSpan ℝ K).direction ≤
      (μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K)).toReal := by
  set s := Module.finrank ℝ (affineSpan ℝ K).direction
  have hle := intrinsicBallVolumeLower hK hx₀ hr hball hbound hx hε0 hε1
  have hne_top : μHE[s] (Metric.ball x ε ∩ K) ≠ ⊤ := by
    have hsub : Metric.ball x ε ∩ K ⊆ Metric.ball x ε ∩ (affineSpan ℝ K : Set E) :=
      Set.inter_subset_inter_right _ (subset_affineSpan ℝ K)
    have hlt : μHE[s] (Metric.ball x ε ∩ K) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) <| by
        rw [euclideanHausdorffMeasure_ball_inter_affineSubspace (affineSpan ℝ K)
          (subset_affineSpan ℝ K hx) hε0]
        exact ENNReal.ofReal_lt_top
    exact hlt.ne
  have hnonneg : 0 ≤ intrinsicBallVolumeConst s r R * ε ^ s :=
    mul_nonneg (intrinsicBallVolumeConst_nonneg s hr) (pow_nonneg hε0.le s)
  simpa [s, ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono hne_top hle

/-- Specialization of `Convex.intrinsicBallVolumeLower` to the case `0 ∈ intrinsicInterior ℝ K`. -/
theorem intrinsicBallVolumeLower_zero {K : Set E} {x : E} {r R ε : ℝ}
    (hK : Convex ℝ K)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ K)
    (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ∩ (affineSpan ℝ K : Set E) ⊆ K)
    (hbound : K ⊆ Metric.closedBall (0 : E) R)
    (hx : x ∈ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal
      (intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ K).direction) r R *
        ε ^ Module.finrank ℝ (affineSpan ℝ K).direction) ≤
      μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K) :=
  intrinsicBallVolumeLower hK h0 hr hball hbound hx hε0 hε1

/-- Real-valued (`.toReal`) specialization of `Convex.intrinsicBallVolumeLower` to
`0 ∈ intrinsicInterior ℝ K`. -/
theorem intrinsicBallVolumeLower_zero_toReal {K : Set E} {x : E} {r R ε : ℝ}
    (hK : Convex ℝ K)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ K)
    (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ∩ (affineSpan ℝ K : Set E) ⊆ K)
    (hbound : K ⊆ Metric.closedBall (0 : E) R)
    (hx : x ∈ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ K).direction) r R *
      ε ^ Module.finrank ℝ (affineSpan ℝ K).direction ≤
      (μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K)).toReal :=
  intrinsicBallVolumeLower_toReal hK h0 hr hball hbound hx hε0 hε1

/-- Ahlfors-type lower volume bound expressed directly in terms of `affineInradius` and
`affineOutradius` at any `x₀ ∈ intrinsicInterior ℝ K` of a bounded convex set `K` of positive
affine dimension. -/
theorem intrinsicBallVolumeLower_of_affineRadii {K : Set E} {x₀ x : E} {ε : ℝ}
    (hK : Convex ℝ K)
    (hbdd : Bornology.IsBounded K)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K)
    (hx : x ∈ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal
      (intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ K).direction)
          (affineInradius K x₀) (affineOutradius K x₀) *
        ε ^ Module.finrank ℝ (affineSpan ℝ K).direction) ≤
      μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K) := by
  have hr : 0 < affineInradius K x₀ := affineInradius_pos hbdd hs hx₀
  exact intrinsicBallVolumeLower hK hx₀ hr
    (ball_affineInradius_inter_affineSpan_subset hr)
    (subset_closedBall_affineOutradius hbdd) hx hε0 hε1

/-- Real-valued (`.toReal`) Ahlfors-type lower volume bound expressed directly in terms of
`affineInradius` and `affineOutradius`. -/
theorem intrinsicBallVolumeLower_of_affineRadii_toReal {K : Set E} {x₀ x : E} {ε : ℝ}
    (hK : Convex ℝ K)
    (hbdd : Bornology.IsBounded K)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ K)
    (hx : x ∈ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ K).direction)
        (affineInradius K x₀) (affineOutradius K x₀) *
      ε ^ Module.finrank ℝ (affineSpan ℝ K).direction ≤
      (μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K)).toReal := by
  have hr : 0 < affineInradius K x₀ := affineInradius_pos hbdd hs hx₀
  exact intrinsicBallVolumeLower_toReal hK hx₀ hr
    (ball_affineInradius_inter_affineSpan_subset hr)
    (subset_closedBall_affineOutradius hbdd) hx hε0 hε1

/-- Every compact convex set `K` of positive affine dimension `s ≥ 1` satisfies a uniform
Ahlfors-type lower volume bound on `Metric.ball x ε ∩ K` for all `x ∈ K` and `ε ∈ (0, 1)`. -/
theorem exists_intrinsicBallVolumeLower_of_isCompact {K : Set E}
    (hcomp : IsCompact K) (hK : Convex ℝ K)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ K).direction) :
    ∃ c > 0, ∀ x ∈ K, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c * ε ^ Module.finrank ℝ (affineSpan ℝ K).direction) ≤
        μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K) ∧
      c * ε ^ Module.finrank ℝ (affineSpan ℝ K).direction ≤
        (μHE[Module.finrank ℝ (affineSpan ℝ K).direction] (Metric.ball x ε ∩ K)).toReal := by
  rcases intrinsicInterior_nonempty_of_one_le_finrank hK hs with ⟨x₀, hx₀⟩
  rcases exists_inradius_outradius_of_isCompact hcomp hx₀ with ⟨r, R, hr, _, hball, hbound⟩
  have hbound' : K ⊆ Metric.closedBall x₀ R :=
    fun z hz ↦ Metric.ball_subset_closedBall (hbound hz).1
  refine ⟨intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ K).direction) r R,
    intrinsicBallVolumeConst_pos _ hr, fun x hx ε hε ↦ ?_⟩
  exact ⟨intrinsicBallVolumeLower hK hx₀ hr hball hbound' hx hε.1 hε.2.le,
    intrinsicBallVolumeLower_toReal hK hx₀ hr hball hbound' hx hε.1 hε.2.le⟩

end AhlforsLowerBound

end Convex
