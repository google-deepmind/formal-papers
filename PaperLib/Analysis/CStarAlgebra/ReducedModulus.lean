module

public import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
public import PaperLib.Analysis.OperatorTheory.NormAttaining.MinimumModulus
public import PaperLib.Analysis.Normed.HomogeneousOperator.ReducedModulus

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Reduced Minimum Modulus, Spectral Lower Bounds, and C⋆-Moore–Penrose Inverses

This module specializes Kato's reduced minimum modulus `ContinuousLinearMap.reducedMinModulus` to
bounded operators on complex Hilbert spaces, develops the spectral lower bound $\beta(a)$ and
commuting Moore–Penrose inverse $b^+$ of positive elements in unital complex $C^*$-algebras, and
establishes the single-factor formula and projection uniqueness for Kaplansky orthogonalization of
idempotents.

## Main declarations

* Reduced minimum modulus on complex Hilbert spaces:
  `ContinuousLinearMap.reducedMinModulus_mul_norm_le_norm_apply`,
  `ContinuousLinearMap.reducedMinModulus_eq_sInf`,
  `ContinuousLinearMap.reducedMinModulus_eq_minimumModulus_ker_orthogonal`,
  `ContinuousLinearMap.le_reducedMinModulus_iff`,
  `ContinuousLinearMap.reducedMinModulus_le_norm`,
  `ContinuousLinearMap.spectrum_modulus_sdiff_zero_nonempty`,
  `ContinuousLinearMap.reducedMinModulus_eq_sInf_spectrum_modulus`,
  `ContinuousLinearMap.reducedMinModulus_pos_iff_isClosed_range`,
  `ContinuousLinearMap.reducedMinModulus_pos_iff_zero_isolated`,
  `ContinuousLinearMap.reducedMinModulus_pos_iff_not_accPt`,
  `ContinuousLinearMap.reducedMinModulus_eq_inv_norm_inv_of_isUnit`,
  `ContinuousLinearMap.inv_norm_le_reducedMinModulus_of_comp_eq`.
* Spectral lower bound and commuting Moore–Penrose inverse in unital $C^*$-algebras:
  `CStarAlgebra.spectralLowerBound`, `CStarAlgebra.spectralLowerBound_def`,
  `CStarAlgebra.spectralLowerBound_zero`,
  `CStarAlgebra.spectralLowerBound_eq_ofReal_sInf`,
  `CStarAlgebra.spectralLowerBound_eq_reducedMinModulus`,
  `CStarAlgebra.spectralLowerBound_pos_iff`,
  `CStarAlgebra.spectralLowerBound_pos_iff_not_clusterPt`,
  `CStarAlgebra.spectralLowerBound_pos_iff_not_accPt`,
  `CStarAlgebra.spectralLowerBound_pos_iff_isClosed_range`,
  `CStarAlgebra.inv_norm_le_spectralLowerBound_of_mul_mul_eq`,
  `CStarAlgebra.inv_norm_le_toReal_spectralLowerBound_of_mul_mul_eq`,
  `CStarAlgebra.moorePenrose`, `CStarAlgebra.moorePenrose_def`,
  `CStarAlgebra.moorePenrose_zero`, `CStarAlgebra.moorePenrose_nonneg`,
  `CStarAlgebra.commute_moorePenrose`, `CStarAlgebra.mul_moorePenrose_mul_self`,
  `CStarAlgebra.moorePenrose_mul_self_mul`, `CStarAlgebra.isSelfAdjoint_mul_moorePenrose`,
  `CStarAlgebra.isStarProjection_mul_moorePenrose`,
  `CStarAlgebra.moorePenrose_eq_ringInverse_of_isUnit`,
  `CStarAlgebra.eq_moorePenrose_of_commute`.
* Kaplansky single-factor orthogonalization and projection uniqueness:
  `IsIdempotentElem.isUnit_add_star_sub_one`,
  `IsIdempotentElem.kaplanskyOrthogonalize_eq_mul_inv`,
  `CStarAlgebra.eq_kaplanskyOrthogonalize_of_mul_eq`.
* Concrete `[Nontrivial]` witnesses on `CStarMatrix (Fin 2) (Fin 2) ℂ` and
  `EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)`:
  `CStarAlgebra.witness_diagTwoZero_moorePenrose`,
  `CStarAlgebra.witness_diagOneZero_diagOneHalf_sharpness`,
  `CStarAlgebra.witness_obliqueIdempotentFinTwo_kaplansky`,
  `ContinuousLinearMap.witness_finTwoDiag_reducedMinModulus`.

## References

* Shanwen Hu, Yifeng Xue, *Completeness of $n$--tuple of projections in $C^*$--algebras*,
  arXiv:1210.4670 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Metric Set Submodule Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal

private lemma not_accPt_zero_spectrum_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) :
    ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ a)) ↔
      ((0 : ℝ) ∈ spectrum ℝ a → ∃ δ > 0, ∀ t ∈ spectrum ℝ a, t = 0 ∨ δ ≤ t) := by
  have hS_nn : ∀ t ∈ spectrum ℝ a, 0 ≤ t := fun t ht ↦ spectrum_nonneg_of_nonneg ha ht
  constructor
  · intro h _
    rw [accPt_iff_nhds] at h
    push Not at h
    obtain ⟨U, hU, hU_eq⟩ := h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · refine Or.inr ?_
      by_contra! hlt
      exact ht0 (hU_eq t ⟨hball (by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hS_nn t ht)]
          using hlt), ht⟩)
  · intro h hacc
    rw [accPt_iff_nhds] at hacc
    by_cases h0 : (0 : ℝ) ∈ spectrum ℝ a
    · obtain ⟨δ, hδ, hgap⟩ := h h0
      obtain ⟨y, ⟨hyB, hyS⟩, hy0⟩ := hacc (Metric.ball 0 δ) (Metric.ball_mem_nhds 0 hδ)
      have hlt : y < δ := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hS_nn y hyS)]
          using hyB
      rcases hgap y hyS with rfl | hle
      · exact hy0 rfl
      · linarith
    · have hcl : IsClosed (spectrum ℝ a) := (spectrum.isCompact ℝ a).isClosed
      obtain ⟨y, ⟨hyC, hyS⟩, _⟩ := hacc (spectrum ℝ a)ᶜ (hcl.isOpen_compl.mem_nhds h0)
      exact hyC hyS

/-! ### Section 1: Reduced minimum modulus on complex Hilbert spaces -/

namespace ContinuousLinearMap

section ReducedMinModulusBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma infDist_ker_eq_norm_of_mem_orthogonal (C : H →L[ℂ] H) {x : H} (hx : x ∈ C.kerᗮ) :
    Metric.infDist x (C.ker : Set H) = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem C.ker.zero_mem).trans (by simp [dist_zero_right])
  · refine (Metric.le_infDist ⟨0, C.ker.zero_mem⟩).mpr fun y hy ↦ ?_
    have horth : ⟪-y, x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal C.ker x).mp hx (-y) (C.ker.neg_mem hy)
    have hpyth : ‖-y + x‖ ^ 2 = ‖-y‖ ^ 2 + ‖x‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (-y) x horth
    have hsub : -y + x = x - y := by abel
    rw [hsub] at hpyth
    rw [dist_eq_norm]
    have hsq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith [sq_nonneg ‖-y‖]
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]

/-- Homogeneous lower bound on `C.kerᗮ`: `C.reducedMinModulus * ‖x‖ ≤ ‖C x‖` for all
`x ∈ C.kerᗮ`. -/
theorem reducedMinModulus_mul_norm_le_norm_apply (C : H →L[ℂ] H) {x : H} (hx : x ∈ C.kerᗮ) :
    C.reducedMinModulus * ‖x‖ ≤ ‖C x‖ := by
  rw [← infDist_ker_eq_norm_of_mem_orthogonal C hx]
  exact C.reducedMinModulus_mul_infDist_le x

/-- The reduced minimum modulus never exceeds the operator norm: `C.reducedMinModulus ≤ ‖C‖`. -/
theorem reducedMinModulus_le_norm (C : H →L[ℂ] H) : C.reducedMinModulus ≤ ‖C‖ :=
  C.reducedMinModulus_le_opNorm

end ReducedMinModulusBasic

section ReducedMinModulusComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma infDist_ker_eq_norm_starProjection_orthogonal (C : H →L[ℂ] H) (x : H) :
    Metric.infDist x (C.ker : Set H) = ‖C.kerᗮ.starProjection x‖ := by
  have : CompleteSpace C.ker := C.isClosed_ker.completeSpace_coe
  set u : H := C.ker.starProjection x
  set w : H := C.kerᗮ.starProjection x
  have hsum : u + w = x := C.ker.starProjection_add_starProjection_orthogonal x
  have hu : u ∈ C.ker := C.ker.starProjection_apply_mem x
  have hw : w ∈ C.kerᗮ := C.kerᗮ.starProjection_apply_mem x
  refine le_antisymm ?_ ?_
  · calc Metric.infDist x (C.ker : Set H) ≤ dist x u := Metric.infDist_le_dist_of_mem hu
      _ = ‖x - u‖ := dist_eq_norm x u
      _ = ‖w‖ := by rw [← hsum, add_sub_cancel_left]
  · refine (Metric.le_infDist ⟨0, C.ker.zero_mem⟩).mpr fun y hy ↦ ?_
    have hy' : y - u ∈ C.ker := C.ker.sub_mem hy hu
    calc ‖w‖ = Metric.infDist w (C.ker : Set H) :=
          (infDist_ker_eq_norm_of_mem_orthogonal C hw).symm
      _ ≤ dist w (y - u) := Metric.infDist_le_dist_of_mem hy'
      _ = ‖w - (y - u)‖ := dist_eq_norm w (y - u)
      _ = ‖x - y‖ := by rw [← hsum]; congr 1; abel
      _ = dist x y := (dist_eq_norm x y).symm

private lemma apply_starProjection_orthogonal_eq (C : H →L[ℂ] H) (x : H) :
    C (C.kerᗮ.starProjection x) = C x := by
  have : CompleteSpace C.ker := C.isClosed_ker.completeSpace_coe
  have hsum := C.ker.starProjection_add_starProjection_orthogonal x
  have h0 : C (C.ker.starProjection x) = 0 :=
    LinearMap.mem_ker.mp (C.ker.starProjection_apply_mem x)
  calc C (C.kerᗮ.starProjection x)
      = C (C.ker.starProjection x) + C (C.kerᗮ.starProjection x) := by rw [h0, zero_add]
    _ = C x := by rw [← map_add, hsum]

/-- On a complex Hilbert space, `C.reducedMinModulus` equals the infimum of `‖C x‖` over unit
vectors `x ∈ C.kerᗮ`. -/
theorem reducedMinModulus_eq_sInf (C : H →L[ℂ] H) :
    C.reducedMinModulus = sInf ((fun x : H ↦ ‖C x‖) '' {x ∈ C.kerᗮ | ‖x‖ = 1}) := by
  rw [reducedMinModulus_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx1 : Metric.infDist x (C.ker : Set H) = 1, rfl⟩
    exact ⟨C.kerᗮ.starProjection x,
      ⟨C.kerᗮ.starProjection_apply_mem x,
        (infDist_ker_eq_norm_starProjection_orthogonal C x).symm.trans hx1⟩,
      congrArg norm (apply_starProjection_orthogonal_eq C x)⟩
  · rintro ⟨x, ⟨hxK, hx1⟩, rfl⟩
    exact ⟨x, (infDist_ker_eq_norm_of_mem_orthogonal C hxK).trans hx1, rfl⟩

/-- On a complex Hilbert space, Kato's reduced minimum modulus `C.reducedMinModulus` coincides
with the minimum modulus of `C` restricted to `C.kerᗮ`. -/
theorem reducedMinModulus_eq_minimumModulus_ker_orthogonal (C : H →L[ℂ] H) :
    C.reducedMinModulus =
      PaperLib.ContinuousLinearMap.minimumModulus (C.comp C.kerᗮ.subtypeL) := by
  rw [reducedMinModulus_eq_sInf, PaperLib.ContinuousLinearMap.minimumModulus_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, ⟨hxK, hx1⟩, rfl⟩
    exact ⟨⟨x, hxK⟩, by simpa [Metric.mem_sphere, dist_zero_right] using hx1, rfl⟩
  · rintro ⟨x, hx1, rfl⟩
    exact ⟨x.val, ⟨x.property, by simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩, rfl⟩

private lemma ker_orthogonal_ne_bot_of_ne_zero {C : H →L[ℂ] H} (hC : C ≠ 0) : C.kerᗮ ≠ ⊥ := by
  intro hbot
  apply hC
  ext x
  have : CompleteSpace C.ker := C.isClosed_ker.completeSpace_coe
  have hsplit : C.ker.starProjection x + C.kerᗮ.starProjection x = x :=
    C.ker.starProjection_add_starProjection_orthogonal x
  have h0 : C.kerᗮ.starProjection x ∈ C.kerᗮ := C.kerᗮ.starProjection_apply_mem x
  have h0_bot : C.kerᗮ.starProjection x ∈ (⊥ : Submodule ℂ H) := hbot ▸ h0
  rw [Submodule.mem_bot] at h0_bot
  rw [h0_bot, add_zero] at hsplit
  have hmem : x ∈ C.ker := hsplit ▸ C.ker.starProjection_apply_mem x
  exact LinearMap.mem_ker.mp hmem

/-- Lower-bound characterization for `C.reducedMinModulus` when `C ≠ 0`. -/
theorem le_reducedMinModulus_iff {C : H →L[ℂ] H} (hC : C ≠ 0) {c : ℝ} :
    c ≤ C.reducedMinModulus ↔ ∀ x ∈ C.kerᗮ, c * ‖x‖ ≤ ‖C x‖ := by
  have : Nontrivial C.kerᗮ :=
    Submodule.nontrivial_iff_ne_bot.mpr (ker_orthogonal_ne_bot_of_ne_zero hC)
  rw [reducedMinModulus_eq_minimumModulus_ker_orthogonal,
    PaperLib.ContinuousLinearMap.le_minimumModulus_iff (C.comp C.kerᗮ.subtypeL)]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.val x.property⟩

/-- For any nonzero bounded operator `C : H →L[ℂ] H`, the nonzero real spectrum
`spectrum ℝ C.modulus \ {0}` of `|C|` is nonempty. -/
theorem spectrum_modulus_sdiff_zero_nonempty {C : H →L[ℂ] H} (hC : C ≠ 0) :
    (spectrum ℝ C.modulus \ {0}).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hid : C.modulus = 0 := by
    calc C.modulus = cfc (fun t : ℝ ↦ t) C.modulus :=
          (cfc_id' ℝ C.modulus C.isPositive_modulus.isSelfAdjoint).symm
      _ = cfc (0 : ℝ → ℝ) C.modulus := cfc_congr fun t ht ↦ by
          by_contra ht0
          exact Set.notMem_empty t (hne ▸ ⟨ht, ht0⟩)
      _ = 0 := cfc_zero ℝ C.modulus
  exact hC (norm_eq_zero.mp (by rw [← C.norm_modulus, hid, norm_zero]))

private lemma realSpectrum_eq_spectrum_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) :
    realSpectrum T = spectrum ℝ T := by
  ext x
  rw [mem_realSpectrum_iff, spectrum.mem_iff, spectrum.mem_iff,
    IsScalarTower.algebraMap_apply ℝ ℂ (E →L[ℂ] E) x]
  rfl

private lemma spectrum_modulus_sdiff_zero_eq {C : H →L[ℂ] H}
    (hinv : ∀ x ∈ C.kerᗮ, C.modulus x ∈ C.kerᗮ) :
    let _ : CompleteSpace C.kerᗮ := C.ker.isClosed_orthogonal.completeSpace_coe
    spectrum ℝ C.modulus \ {0} = spectrum ℝ (C.modulus.restrict hinv) \ {0} := by
  let K : Submodule ℂ H := C.kerᗮ
  let P : H →L[ℂ] H := C.modulus
  have : CompleteSpace K := C.ker.isClosed_orthogonal.completeSpace_coe
  have : CompleteSpace C.ker := C.isClosed_ker.completeSpace_coe
  let P_K : K →L[ℂ] K := P.restrict hinv
  have hP_ker : ∀ v : H, P (C.ker.starProjection v) = 0 := fun v ↦ by
    have hv : C.ker.starProjection v ∈ P.ker := by
      rw [C.ker_modulus]; exact C.ker.starProjection_apply_mem v
    exact LinearMap.mem_ker.mp hv
  have hP_eq : ∀ v : H, P v = P (K.starProjection v) := fun v ↦ by
    have hsum := C.ker.starProjection_add_starProjection_orthogonal v
    conv_lhs => rw [← hsum, map_add, hP_ker, zero_add]
  ext t
  simp only [Set.mem_sdiff, mem_singleton_iff, and_congr_left_iff]
  intro ht
  simp only [spectrum.mem_iff, not_iff_not]
  let At : H →L[ℂ] H := algebraMap ℝ (H →L[ℂ] H) t - P
  let Bt : K →L[ℂ] K := algebraMap ℝ (K →L[ℂ] K) t - P_K
  have hAt_alg : algebraMap ℝ (H →L[ℂ] H) t = (t : ℂ) • (1 : H →L[ℂ] H) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) t, Algebra.algebraMap_eq_smul_one]
    rfl
  have hBt_alg : algebraMap ℝ (K →L[ℂ] K) t = (t : ℂ) • (1 : K →L[ℂ] K) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (K →L[ℂ] K) t, Algebra.algebraMap_eq_smul_one]
    rfl
  have hAt_ker : ∀ v ∈ C.ker, At v = (t : ℂ) • v := fun v hv ↦ by
    have hv' : v ∈ P.ker := by rw [C.ker_modulus]; exact hv
    have hPv : P v = 0 := LinearMap.mem_ker.mp hv'
    simp [At, hAt_alg, hPv]
  have hAt_K : ∀ w : K, At (w : H) = (Bt w : H) := fun w ↦ by
    simp [At, Bt, hAt_alg, hBt_alg, P_K]
  constructor
  · intro hAt
    let T : H →L[ℂ] H := (hAt.unit⁻¹ : (H →L[ℂ] H)ˣ).val
    have hAt_unit : (hAt.unit : H →L[ℂ] H) = At := hAt.unit_spec
    have hTA : T * At = 1 := by rw [← hAt_unit]; exact hAt.unit.inv_val
    have hAT : At * T = 1 := by rw [← hAt_unit]; exact hAt.unit.val_inv
    have hT_inv : ∀ x ∈ K, T x ∈ K := fun x hx ↦ by
      let v0 : H := C.ker.starProjection (T x)
      let v1 : H := K.starProjection (T x)
      have hv0 : v0 ∈ C.ker := C.ker.starProjection_apply_mem (T x)
      have hv1 : v1 ∈ K := K.starProjection_apply_mem (T x)
      have hsum : v0 + v1 = T x := C.ker.starProjection_add_starProjection_orthogonal (T x)
      have hAx : At (T x) = x := by simpa using DFunLike.congr_fun hAT x
      have hdecomp : (t : ℂ) • v0 = x - (Bt ⟨v1, hv1⟩ : H) := by
        rw [← hAx, ← hsum, map_add, hAt_ker v0 hv0, hAt_K ⟨v1, hv1⟩]; abel
      have htv0_K : (t : ℂ) • v0 ∈ K := hdecomp ▸ K.sub_mem hx (Bt ⟨v1, hv1⟩).property
      have hv0_K : v0 ∈ K := by
        have hmem := K.smul_mem (t : ℂ)⁻¹ htv0_K
        rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ht)] at hmem
      have hv0_bot : v0 ∈ C.ker ⊓ K := ⟨hv0, hv0_K⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hv0_bot
      rw [← hsum, hv0_bot, zero_add]
      exact hv1
    refine ⟨⟨Bt, T.restrict hT_inv, ?_, ?_⟩, rfl⟩
    · ext w; change (Bt (T.restrict hT_inv w) : H) = (w : H)
      rw [← hAt_K, coe_restrict_apply]; simpa using DFunLike.congr_fun hAT (w : H)
    · ext w; change (T.restrict hT_inv (Bt w) : H) = (w : H)
      rw [coe_restrict_apply, ← hAt_K]; simpa using DFunLike.congr_fun hTA (w : H)
  · intro hBt
    let R : K →L[ℂ] K := (hBt.unit⁻¹ : (K →L[ℂ] K)ˣ).val
    have hBt_unit : (hBt.unit : K →L[ℂ] K) = Bt := hBt.unit_spec
    have hRB : R * Bt = 1 := by rw [← hBt_unit]; exact hBt.unit.inv_val
    have hBR : Bt * R = 1 := by rw [← hBt_unit]; exact hBt.unit.val_inv
    let S : H →L[ℂ] H := (t⁻¹ : ℂ) • C.ker.starProjection +
      K.subtypeL.comp (R.comp K.orthogonalProjectionOnto)
    have hP_proj : ∀ v : H, P v ∈ K := fun v ↦ hP_eq v ▸ hinv _ (K.starProjection_apply_mem v)
    have hS_At : ∀ v : H, S (At v) = v := fun v ↦ by
      have hker_P : C.ker.starProjection (P v) = 0 := C.ker.starProjection_apply_eq_zero_iff.mpr
        (by simpa [K, Submodule.orthogonal_orthogonal] using hP_proj v)
      have hker_At : C.ker.starProjection (At v) = (t : ℂ) • C.ker.starProjection v := by
        simp [At, hAt_alg, hker_P]
      have hK_At : K.orthogonalProjectionOnto (At v) = Bt (K.orthogonalProjectionOnto v) := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        have hP_comm : K.starProjection (P v) = (P_K (K.orthogonalProjectionOnto v) : H) := by
          rw [hP_eq v, K.starProjection_eq_self_iff.mpr (hinv _ (K.starProjection_apply_mem v))]
          rfl
        simp [At, Bt, hAt_alg, hBt_alg, hP_comm]
      simp only [S, add_apply, smul_apply, comp_apply, Submodule.subtypeL_apply, hker_At, hK_At]
      have hRBv : R (Bt (K.orthogonalProjectionOnto v)) = K.orthogonalProjectionOnto v := by
        simpa using DFunLike.congr_fun hRB (K.orthogonalProjectionOnto v)
      rw [hRBv, Submodule.coe_orthogonalProjectionOnto_apply, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one,
        one_smul]
      exact C.ker.starProjection_add_starProjection_orthogonal v
    have hAt_S : ∀ v : H, At (S v) = v := fun v ↦ by
      simp only [S, add_apply, smul_apply, comp_apply, Submodule.subtypeL_apply, map_add, map_smul,
        hAt_ker _ (C.ker.starProjection_apply_mem v), hAt_K]
      have hBRv : Bt (R (K.orthogonalProjectionOnto v)) = K.orthogonalProjectionOnto v := by
        simpa using DFunLike.congr_fun hBR (K.orthogonalProjectionOnto v)
      rw [hBRv, Submodule.coe_orthogonalProjectionOnto_apply, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ ht, Complex.ofReal_one,
        one_smul]
      exact C.ker.starProjection_add_starProjection_orthogonal v
    exact ⟨⟨At, S, ext hAt_S, ext hS_At⟩, rfl⟩

/-- Spectral characterization of the reduced minimum modulus: for any nonzero bounded operator
`C : H →L[ℂ] H`, `C.reducedMinModulus = sInf (spectrum ℝ C.modulus \ {0})`. -/
theorem reducedMinModulus_eq_sInf_spectrum_modulus {C : H →L[ℂ] H} (hC : C ≠ 0) :
    C.reducedMinModulus = sInf (spectrum ℝ C.modulus \ {0}) := by
  let K : Submodule ℂ H := C.kerᗮ
  let P : H →L[ℂ] H := C.modulus
  have hK_nt : Nontrivial K :=
    Submodule.nontrivial_iff_ne_bot.mpr (ker_orthogonal_ne_bot_of_ne_zero hC)
  have : CompleteSpace K := C.ker.isClosed_orthogonal.completeSpace_coe
  have hP_pos : P.IsPositive := C.isPositive_modulus
  have hinv : ∀ x ∈ K, P x ∈ K := fun x _ k hk ↦ by
    have hkP : k ∈ P.ker := by rw [C.ker_modulus]; exact hk
    have hPk : P k = 0 := LinearMap.mem_ker.mp hkP
    calc ⟪k, P x⟫_ℂ = ⟪P k, x⟫_ℂ := (hP_pos.isSymmetric k x).symm
      _ = 0 := by rw [hPk, inner_zero_left]
  let P_K : K →L[ℂ] K := P.restrict hinv
  have hPK_pos : P_K.IsPositive := (isPositive_iff P_K).mpr
    ⟨fun x y ↦ hP_pos.isSymmetric x y, fun x ↦ hP_pos.inner_nonneg_left x⟩
  have hm_eq : PaperLib.ContinuousLinearMap.minimumModulus P_K = C.reducedMinModulus := by
    rw [reducedMinModulus_eq_minimumModulus_ker_orthogonal,
      PaperLib.ContinuousLinearMap.minimumModulus_def,
      PaperLib.ContinuousLinearMap.minimumModulus_def]
    congr 1; ext r; simp only [mem_image, Metric.mem_sphere, dist_zero_right]
    refine ⟨fun ⟨x, hx1, hrx⟩ ↦ ⟨x, hx1, ?_⟩, fun ⟨x, hx1, hrx⟩ ↦ ⟨x, hx1, ?_⟩⟩
    · rw [← hrx, ← Submodule.norm_coe (P_K x), coe_restrict_apply]
      exact (C.norm_modulus_apply (x : H)).symm
    · rw [← hrx, ← Submodule.norm_coe (P_K x), coe_restrict_apply]
      exact C.norm_modulus_apply (x : H)
  have hleast : IsLeast (spectrum ℝ P_K) C.reducedMinModulus := by
    rw [← hm_eq, ← realSpectrum_eq_spectrum_real]
    exact PaperLib.ContinuousLinearMap.IsPositive.isLeast_realSpectrum_minimumModulus hPK_pos
  have hPK_inj : Function.Injective P_K := (injective_iff_map_eq_zero P_K).mpr fun x hx ↦ by
    have hxker : (x : H) ∈ P.ker := LinearMap.mem_ker.mpr (congrArg Subtype.val hx)
    rw [C.ker_modulus] at hxker
    have hbot : (x : H) ∈ C.ker ⊓ K := ⟨hxker, x.property⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  rw [spectrum_modulus_sdiff_zero_eq hinv]
  by_cases h0 : (0 : ℝ) ∈ spectrum ℝ P_K
  · have hPK_nonneg : 0 ≤ P_K := nonneg_iff_isPositive.mpr hPK_pos
    have hm0 : C.reducedMinModulus = 0 :=
      hleast.unique ⟨h0, fun t ht ↦ spectrum_nonneg_of_nonneg hPK_nonneg ht⟩
    rw [hm0]
    have hPK_ne : P_K ≠ 0 := fun h0op ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : K)
      exact hv (hPK_inj (by simp [h0op]))
    have hsInf_nn : 0 ≤ sInf (spectrum ℝ P_K \ {0}) :=
      Real.sInf_nonneg fun t ht ↦ spectrum_nonneg_of_nonneg hPK_nonneg ht.1
    refine Eq.symm (le_antisymm ?_ hsInf_nn)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    by_contra! hgt
    have hgap : ∀ t ∈ spectrum ℝ P_K, t = 0 ∨ δ ≤ t := fun t ht ↦ by
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · exact Or.inr (hgt.le.trans (csInf_le ⟨0, fun s hs ↦
          spectrum_nonneg_of_nonneg hPK_nonneg hs.1⟩ ⟨ht, ht0⟩))
    let g : ℝ → ℝ := fun t ↦ max 0 (1 - t / δ)
    have hg_cont : Continuous g :=
      continuous_const.max (continuous_const.sub (continuous_id.div_const δ))
    have hPK_g : P_K * cfc g P_K = 0 := by
      have hid := cfc_id' ℝ P_K hPK_pos.isSelfAdjoint
      calc P_K * cfc g P_K
          = cfc (fun t : ℝ ↦ t) P_K * cfc g P_K := by rw [hid]
        _ = cfc (fun t : ℝ ↦ t * g t) P_K :=
            (cfc_mul (fun t : ℝ ↦ t) g P_K continuousOn_id hg_cont.continuousOn).symm
        _ = cfc (0 : ℝ → ℝ) P_K := by
            refine cfc_congr fun t ht ↦ ?_
            rcases hgap t ht with rfl | htd
            · simp
            · have hle : 1 - t / δ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hδ]; linarith
              simp [g, max_eq_left hle]
        _ = 0 := cfc_zero ℝ P_K
    have h1_mem : (1 : ℝ) ∈ spectrum ℝ (cfc g P_K) := by
      rw [cfc_map_spectrum g P_K hPK_pos.isSelfAdjoint hg_cont.continuousOn]
      exact ⟨0, h0, by simp [g]⟩
    have hcfc_ne : cfc g P_K ≠ 0 := fun h0c ↦ by
      rw [h0c, CFC.spectrum_zero_eq] at h1_mem
      norm_num at h1_mem
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hcfc_ne
    have hzero : P_K (cfc g P_K v) = 0 := by simpa using DFunLike.congr_fun hPK_g v
    exact hv (hPK_inj (hzero.trans (map_zero P_K).symm))
  · rw [sdiff_singleton_eq_self h0]
    exact hleast.csInf_eq.symm

/-- For `C ≠ 0`, `0 < C.reducedMinModulus` iff `C` has closed range. -/
theorem reducedMinModulus_pos_iff_isClosed_range {C : H →L[ℂ] H} (hC : C ≠ 0) :
    0 < C.reducedMinModulus ↔ IsClosed (C.range : Set H) :=
  (isClosed_range_iff_reducedMinModulus_pos hC).symm

/-- For `C ≠ 0`, `0 < C.reducedMinModulus` iff `0` (if in `spectrum ℝ C.modulus`) is isolated in
`spectrum ℝ C.modulus`. -/
theorem reducedMinModulus_pos_iff_zero_isolated {C : H →L[ℂ] H} (hC : C ≠ 0) :
    0 < C.reducedMinModulus ↔
      ((0 : ℝ) ∈ spectrum ℝ C.modulus →
        ∃ δ > 0, ∀ t ∈ spectrum ℝ C.modulus, t = 0 ∨ δ ≤ t) := by
  have : Nontrivial H := by
    by_contra h
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
    exact hC (Subsingleton.elim C 0)
  have hmod_ne : C.modulus ≠ 0 := fun h0 ↦
    hC (norm_eq_zero.mp (by rw [← C.norm_modulus, h0, norm_zero]))
  have hne : (spectrum ℝ C.modulus \ {0}).Nonempty :=
    ⟨‖C.modulus‖, CStarAlgebra.norm_mem_spectrum_of_nonneg C.modulus C.modulus_nonneg,
      norm_ne_zero_iff.mpr hmod_ne⟩
  have hbdd : BddBelow (spectrum ℝ C.modulus \ {0}) :=
    ⟨0, fun t ht ↦ spectrum_nonneg_of_nonneg C.modulus_nonneg ht.1⟩
  rw [reducedMinModulus_eq_sInf_spectrum_modulus hC]
  constructor
  · intro hpos _
    refine ⟨sInf (spectrum ℝ C.modulus \ {0}), hpos, fun t ht ↦ ?_⟩
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · exact Or.inr (csInf_le hbdd ⟨ht, ht0⟩)
  · intro h
    by_cases h0 : (0 : ℝ) ∈ spectrum ℝ C.modulus
    · obtain ⟨δ, hδ, hgap⟩ := h h0
      exact hδ.trans_le (le_csInf hne fun t ht ↦ (hgap t ht.1).resolve_left ht.2)
    · have hcl : IsClosed (spectrum ℝ C.modulus) := (spectrum.isCompact ℝ C.modulus).isClosed
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds h0)
      refine hδ.trans_le (le_csInf hne fun t ht ↦ ?_)
      by_contra! hlt
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg C.modulus_nonneg ht.1
      exact hball (by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0] using hlt)
        ht.1

/-- For `C ≠ 0`, `0 < C.reducedMinModulus` iff `0` is not an accumulation point of
`spectrum ℝ C.modulus`. -/
theorem reducedMinModulus_pos_iff_not_accPt {C : H →L[ℂ] H} (hC : C ≠ 0) :
    0 < C.reducedMinModulus ↔ ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ C.modulus)) :=
  (reducedMinModulus_pos_iff_zero_isolated hC).trans
    (not_accPt_zero_spectrum_iff C.modulus_nonneg).symm

/-- For an invertible operator `C : H →L[ℂ] H` on a nontrivial complex Hilbert space,
`C.reducedMinModulus` equals `‖(hC.unit⁻¹ : (H →L[ℂ] H)ˣ).val‖⁻¹`. -/
theorem reducedMinModulus_eq_inv_norm_inv_of_isUnit [Nontrivial H] {C : H →L[ℂ] H} (hC : IsUnit C) :
    C.reducedMinModulus = ‖(hC.unit⁻¹ : (H →L[ℂ] H)ˣ).val‖⁻¹ := by
  set B : H →L[ℂ] H := (hC.unit⁻¹ : (H →L[ℂ] H)ˣ).val
  have hBC : B ∘L C = 1 := by change B * C = 1; rw [← hC.unit_spec]; exact hC.unit.inv_val
  have hCB : C ∘L B = 1 := by change C * B = 1; rw [← hC.unit_spec]; exact hC.unit.val_inv
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h1 : (1 : H →L[ℂ] H) = 0 := by rw [← hCB, h0, zero_comp]
    exact hv (by simpa using DFunLike.congr_fun h1 v)
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h1 : (1 : H →L[ℂ] H) = 0 := by rw [← hBC, h0, zero_comp]
    exact hv (by simpa using DFunLike.congr_fun h1 v)
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
  have hker_orth : C.kerᗮ = ⊤ := by
    rw [Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    have hCx : C x = 0 := LinearMap.mem_ker.mp hx
    simpa [hCx] using (DFunLike.congr_fun hBC x).symm
  refine le_antisymm ?_ ((le_reducedMinModulus_iff hC_ne).mpr fun x _ ↦ ?_)
  · have hm_pos : 0 < C.reducedMinModulus := by
      refine (inv_pos.mpr hB_pos).trans_le ((le_reducedMinModulus_iff hC_ne).mpr fun x _ ↦ ?_)
      rw [inv_mul_le_iff₀ hB_pos]
      calc ‖x‖ = ‖B (C x)‖ := by simpa using congrArg norm (DFunLike.congr_fun hBC x).symm
        _ ≤ ‖B‖ * ‖C x‖ := B.le_opNorm (C x)
    rw [le_inv_comm₀ hm_pos hB_pos]
    exact B.opNorm_le_bound (inv_nonneg.mpr hm_pos.le) fun y ↦ by
      have hBy : B y ∈ C.kerᗮ := hker_orth ▸ Submodule.mem_top
      have h1 := C.reducedMinModulus_mul_norm_le_norm_apply hBy
      rw [show C (B y) = y by simpa using DFunLike.congr_fun hCB y] at h1
      rwa [inv_mul_eq_div, le_div_iff₀' hm_pos]
  · rw [inv_mul_le_iff₀ hB_pos]
    calc ‖x‖ = ‖B (C x)‖ := by simpa using congrArg norm (DFunLike.congr_fun hBC x).symm
      _ ≤ ‖B‖ * ‖C x‖ := B.le_opNorm (C x)

/-- Lower bound on the reduced minimum modulus from an inner generalized inverse: if `C ≠ 0`,
`B ≠ 0`, and `C ∘L B ∘L C = C`, then `‖B‖⁻¹ ≤ C.reducedMinModulus`. -/
theorem inv_norm_le_reducedMinModulus_of_comp_eq {C B : H →L[ℂ] H} (hC : C ≠ 0) (hB : B ≠ 0)
    (hCBC : C ∘L B ∘L C = C) : ‖B‖⁻¹ ≤ C.reducedMinModulus := by
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  refine (le_reducedMinModulus_iff hC).mpr fun x hx ↦ ?_
  have hker : B (C x) - x ∈ C.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub]
    have hx' : C (B (C x)) = C x := DFunLike.congr_fun hCBC x
    rw [hx', sub_self]
  have horth : ⟪B (C x) - x, x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx _ hker
  have hpyth : ‖(B (C x) - x) + x‖ ^ 2 = ‖B (C x) - x‖ ^ 2 + ‖x‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [sub_add_cancel] at hpyth
  have hnorm_le : ‖x‖ ≤ ‖B (C x)‖ := by
    have hsq : ‖x‖ ^ 2 ≤ ‖B (C x)‖ ^ 2 := by linarith [sq_nonneg ‖B (C x) - x‖]
    nlinarith [norm_nonneg x, norm_nonneg (B (C x))]
  have hle : ‖x‖ ≤ ‖B‖ * ‖C x‖ := hnorm_le.trans (B.le_opNorm (C x))
  rwa [inv_mul_le_iff₀ hB_pos]

end ReducedMinModulusComplete

end ContinuousLinearMap

/-! ### Section 2: Spectral lower bound and commuting Moore–Penrose inverse in $C^*$-algebras -/

namespace CStarAlgebra

section SpectralLowerBound

variable {A : Type*} [CStarAlgebra A]

/-- The **spectral lower bound** $\beta(a) = \inf (\sigma_{\mathbb{R}}(a) \setminus \{0\})$ in
$\mathbb{R}_{\ge 0}^\infty$ for an element `a` of a unital complex $C^*$-algebra `A`
(taking the value $\top$ when $\sigma_{\mathbb{R}}(a) \subseteq \{0\}$). -/
noncomputable def spectralLowerBound (a : A) : ℝ≥0∞ :=
  ⨅ t ∈ (spectrum ℝ a \ {0}), ENNReal.ofReal t

/-- Definitional unfolding of `CStarAlgebra.spectralLowerBound`. -/
theorem spectralLowerBound_def (a : A) :
    spectralLowerBound a = ⨅ t ∈ (spectrum ℝ a \ {0}), ENNReal.ofReal t := rfl

/-- The spectral lower bound of `0` is `⊤`. -/
@[simp, grind =]
theorem spectralLowerBound_zero : spectralLowerBound (0 : A) = ⊤ := by
  have hempty : spectrum ℝ (0 : A) \ {0} = ∅ := by
    ext t
    refine ⟨fun ⟨ht, ht0⟩ ↦ ?_, False.elim⟩
    have hunit : IsUnit (algebraMap ℝ A t - 0) := by
      rw [sub_zero]
      exact (IsUnit.mk0 t ht0).map (algebraMap ℝ A)
    exact (spectrum.notMem_iff.mpr hunit) ht
  rw [spectralLowerBound_def, hempty]
  simp

end SpectralLowerBound

section SpectralLowerBoundOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For a nonzero positive element `0 ≤ a` in `A`, `spectralLowerBound a` equals
`ENNReal.ofReal (sInf (spectrum ℝ a \ {0}))`. -/
theorem spectralLowerBound_eq_ofReal_sInf {a : A} (ha : 0 ≤ a) (ha0 : a ≠ 0) :
    spectralLowerBound a = ENNReal.ofReal (sInf (spectrum ℝ a \ {0})) := by
  have : Nontrivial A := ⟨a, 0, ha0⟩
  let S : Set ℝ := spectrum ℝ a \ {0}
  have hne : S.Nonempty := ⟨‖a‖, norm_mem_spectrum_of_nonneg a ha, norm_ne_zero_iff.mpr ha0⟩
  have hnn : ∀ t ∈ S, 0 ≤ t := fun t ht ↦ spectrum_nonneg_of_nonneg ha ht.1
  have hbdd : BddBelow S := ⟨0, hnn⟩
  rw [spectralLowerBound_def]
  refine le_antisymm ?_
    (le_iInf fun t ↦ le_iInf fun ht ↦ ENNReal.ofReal_le_ofReal (csInf_le hbdd ht))
  obtain ⟨t₀, ht₀⟩ := id hne
  have hlt_top : (⨅ t ∈ S, ENNReal.ofReal t) < ⊤ :=
    (iInf₂_le t₀ ht₀).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hlt_top.ne]
  refine ENNReal.ofReal_le_ofReal (le_csInf hne fun t ht ↦ ?_)
  have hle : ENNReal.ofReal (⨅ s ∈ S, ENNReal.ofReal s).toReal ≤ ENNReal.ofReal t := by
    rw [ENNReal.ofReal_toReal hlt_top.ne]
    exact iInf₂_le t ht
  exact (ENNReal.ofReal_le_ofReal_iff (hnn t ht)).mp hle

/-- Identification of `spectralLowerBound a` with `(ψ a).reducedMinModulus` along any injective
unital `*`-homomorphism `ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H)` when `0 ≤ a` and `a ≠ 0`. -/
theorem spectralLowerBound_eq_reducedMinModulus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hψ : Function.Injective ψ) {a : A} (ha : 0 ≤ a) (ha0 : a ≠ 0) :
    spectralLowerBound a = ENNReal.ofReal (ψ a).reducedMinModulus := by
  have hψa_ne : ψ a ≠ 0 := fun h0 ↦ ha0 (hψ (h0.trans (map_zero ψ).symm))
  have hψa_nn : 0 ≤ ψ a := by simpa only [map_zero] using OrderHomClass.mono ψ ha
  have hψa_pos : (ψ a).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hψa_nn
  have hspec : spectrum ℝ (ψ a) = spectrum ℝ a := ha.isSelfAdjoint.map_spectrum_real ψ hψ
  rw [spectralLowerBound_eq_ofReal_sInf ha ha0,
    ContinuousLinearMap.reducedMinModulus_eq_sInf_spectrum_modulus hψa_ne,
    hψa_pos.modulus_eq, hspec]

/-- Characterization of `0 < spectralLowerBound a` for `0 ≤ a`: zero (when `a` is non-invertible,
so `0 ∈ spectrum ℝ a`) is isolated in `spectrum ℝ a`. -/
theorem spectralLowerBound_pos_iff {a : A} (ha : 0 ≤ a) :
    0 < spectralLowerBound a ↔
      (¬ IsUnit a → (0 : ℝ) ∈ spectrum ℝ a → ∃ δ > 0, ∀ t ∈ spectrum ℝ a, t = 0 ∨ δ ≤ t) := by
  constructor
  · intro hpos _ _
    by_cases hempty : (spectrum ℝ a \ {0}).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hempty
      have hlt_top : spectralLowerBound a < ⊤ := by
        rw [spectralLowerBound_def]
        exact (iInf₂_le t₀ ht₀).trans_lt ENNReal.ofReal_lt_top
      have hδ_pos : 0 < (spectralLowerBound a).toReal :=
        ENNReal.toReal_pos hpos.ne' hlt_top.ne
      refine ⟨(spectralLowerBound a).toReal, hδ_pos, fun t ht ↦ ?_⟩
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · refine Or.inr ?_
        have hle : ENNReal.ofReal (spectralLowerBound a).toReal ≤ ENNReal.ofReal t := by
          rw [ENNReal.ofReal_toReal hlt_top.ne, spectralLowerBound_def]
          exact iInf₂_le t ⟨ht, ht0⟩
        exact (ENNReal.ofReal_le_ofReal_iff (spectrum_nonneg_of_nonneg ha ht)).mp hle
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine ⟨1, zero_lt_one, fun t ht ↦ Or.inl ?_⟩
      by_contra ht0
      have hmem : t ∈ spectrum ℝ a \ {0} := ⟨ht, ht0⟩
      rw [hempty] at hmem
      exact hmem
  · intro h
    by_cases hu : IsUnit a
    · rcases subsingleton_or_nontrivial A with hsub | _
      · rw [Subsingleton.elim a 0, spectralLowerBound_zero]
        exact bot_lt_top
      · have h0 : (0 : ℝ) ∉ spectrum ℝ a := spectrum.zero_notMem ℝ hu
        have hcl : IsClosed (spectrum ℝ a) := (spectrum.isCompact ℝ a).isClosed
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds h0)
        refine (ENNReal.ofReal_pos.mpr hδ).trans_le ?_
        rw [spectralLowerBound_def]
        refine le_iInf fun t ↦ le_iInf fun ht ↦ ENNReal.ofReal_le_ofReal ?_
        by_contra! hlt
        have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht.1
        exact hball (by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0] using hlt)
          ht.1
    · have h0 : (0 : ℝ) ∈ spectrum ℝ a := by simpa [spectrum.mem_iff] using hu
      obtain ⟨δ, hδ, hgap⟩ := h hu h0
      refine (ENNReal.ofReal_pos.mpr hδ).trans_le ?_
      rw [spectralLowerBound_def]
      exact le_iInf fun t ↦ le_iInf fun ht ↦
        ENNReal.ofReal_le_ofReal ((hgap t ht.1).resolve_left ht.2)

/-- Isolated-point characterization of `0 < spectralLowerBound a` for `0 ≤ a` via
`¬ AccPt 0 (𝓟 (spectrum ℝ a))`. -/
theorem spectralLowerBound_pos_iff_not_accPt {a : A} (ha : 0 ≤ a) :
    0 < spectralLowerBound a ↔ ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ a)) :=
  (spectralLowerBound_pos_iff ha).trans <| by
    refine ⟨fun h ↦ (not_accPt_zero_spectrum_iff ha).mpr fun h0 ↦
        h (by simpa [spectrum.mem_iff] using h0) h0,
      fun h _ h0 ↦ (not_accPt_zero_spectrum_iff ha).mp h h0⟩

/-- Isolated-point characterization of `0 < spectralLowerBound a` for `0 ≤ a` via
`¬ ClusterPt 0 (𝓟 (spectrum ℝ a \ {0}))`. -/
theorem spectralLowerBound_pos_iff_not_clusterPt {a : A} (ha : 0 ≤ a) :
    0 < spectralLowerBound a ↔ ¬ ClusterPt (0 : ℝ) (𝓟 (spectrum ℝ a \ {0})) := by
  rw [spectralLowerBound_pos_iff_not_accPt ha, accPt_principal_iff_clusterPt]

/-- For `0 ≤ a` with `a ≠ 0` and any injective `ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H)`,
`0 < spectralLowerBound a` iff `ψ a` has closed range. -/
theorem spectralLowerBound_pos_iff_isClosed_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hψ : Function.Injective ψ) {a : A} (ha : 0 ≤ a) (ha0 : a ≠ 0) :
    0 < spectralLowerBound a ↔ IsClosed ((ψ a).range : Set H) := by
  have hψa_ne : ψ a ≠ 0 := fun h0 ↦ ha0 (hψ (h0.trans (map_zero ψ).symm))
  rw [spectralLowerBound_eq_reducedMinModulus ψ hψ ha ha0, ENNReal.ofReal_pos,
    ContinuousLinearMap.reducedMinModulus_pos_iff_isClosed_range hψa_ne]

/-- Lower bound on `spectralLowerBound a` from an inner generalized inverse: if `0 ≤ a`, `0 ≤ c`,
`c ≠ 0`, and `a * c * a = a`, then `(ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound a`. -/
theorem inv_norm_le_spectralLowerBound_of_mul_mul_eq {a c : A} (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hc0 : c ≠ 0) (haca : a * c * a = a) :
    (ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound a := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · obtain ⟨H, _, _, _, ψ, hψ_iso⟩ := CStarAlgebra.exists_unital_isometric_starAlgHom A
    have hψ_inj : Function.Injective ψ := hψ_iso.injective
    have hψa_ne : ψ a ≠ 0 := fun h0 ↦ ha0 (hψ_inj (h0.trans (map_zero ψ).symm))
    have hψc_ne : ψ c ≠ 0 := fun h0 ↦ hc0 (hψ_inj (h0.trans (map_zero ψ).symm))
    have hcomp : ψ a ∘L ψ c ∘L ψ a = ψ a := by
      change ψ a * ψ c * ψ a = ψ a; rw [← map_mul, ← map_mul, haca]
    have hle := ContinuousLinearMap.inv_norm_le_reducedMinModulus_of_comp_eq hψa_ne hψc_ne hcomp
    have hnormc : ‖ψ c‖ = ‖c‖ := NonUnitalStarAlgHom.norm_map ψ hψ_inj c
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    rw [hnormc] at hle
    rw [spectralLowerBound_eq_reducedMinModulus ψ hψ_inj ha ha0, ← ENNReal.ofReal_inv_of_pos hc_pos]
    exact ENNReal.ofReal_le_ofReal hle

/-- Real-valued lower bound on `(spectralLowerBound a).toReal` when `0 ≤ a`, `a ≠ 0`, `0 ≤ c`,
`c ≠ 0`, and `a * c * a = a`. -/
theorem inv_norm_le_toReal_spectralLowerBound_of_mul_mul_eq {a c : A} (ha : 0 ≤ a) (ha0 : a ≠ 0)
    (hc : 0 ≤ c) (hc0 : c ≠ 0) (haca : a * c * a = a) :
    ‖c‖⁻¹ ≤ (spectralLowerBound a).toReal := by
  have hle := inv_norm_le_spectralLowerBound_of_mul_mul_eq ha hc hc0 haca
  have hinv : ENNReal.ofReal ‖c‖⁻¹ = (ENNReal.ofReal ‖c‖)⁻¹ :=
    ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hc0)
  rw [← hinv] at hle
  have htop : spectralLowerBound a ≠ ⊤ := by
    rw [spectralLowerBound_eq_ofReal_sInf ha ha0]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle

end SpectralLowerBoundOrder

/-! ### Section 3: Commuting Moore–Penrose inverse in unital $C^*$-algebras -/

section MoorePenroseDef

variable {A : Type*} [CStarAlgebra A]

/-- The **Moore–Penrose inverse** `b⁺ := cfc (fun t : ℝ ↦ if t = 0 then 0 else t⁻¹) b` of an
element `b` in a unital complex $C^*$-algebra `A`. -/
noncomputable def moorePenrose (b : A) : A :=
  cfc (fun t : ℝ ↦ if t = 0 then 0 else t⁻¹) b

/-- Definitional unfolding of `CStarAlgebra.moorePenrose`. -/
theorem moorePenrose_def (b : A) :
    moorePenrose b = cfc (fun t : ℝ ↦ if t = 0 then 0 else t⁻¹) b := rfl

/-- The Moore–Penrose inverse of `0` is `0`. -/
@[simp, grind =]
theorem moorePenrose_zero : moorePenrose (0 : A) = 0 := by
  rw [moorePenrose_def, cfc_apply_zero]
  simp

/-- Any element `b` commutes with `moorePenrose b`. -/
theorem commute_moorePenrose (b : A) : b * moorePenrose b = moorePenrose b * b :=
  (Commute.cfc_real (Commute.refl b) _).symm.eq

end MoorePenroseDef

section MoorePenroseOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma continuousOn_moorePenrose_of_spectralLowerBound_pos {b : A} (hb : 0 ≤ b)
    (hpos : 0 < spectralLowerBound b) :
    ContinuousOn (fun t : ℝ ↦ if t = 0 then 0 else t⁻¹) (spectrum ℝ b) := by
  have hgap : ∃ δ > 0, ∀ t ∈ spectrum ℝ b, t = 0 ∨ δ ≤ t := by
    by_cases h0 : (0 : ℝ) ∈ spectrum ℝ b
    · exact (spectralLowerBound_pos_iff hb).mp hpos (by simpa [spectrum.mem_iff] using h0) h0
    · rcases subsingleton_or_nontrivial A with _ | _
      · exact ⟨1, zero_lt_one, fun t ht ↦ by simp [Subsingleton.elim b 0] at ht⟩
      · have hcl : IsClosed (spectrum ℝ b) := (spectrum.isCompact ℝ b).isClosed
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds h0)
        refine ⟨δ, hδ, fun t ht ↦ Or.inr ?_⟩
        by_contra! hlt
        have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hb ht
        exact hball (by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0] using hlt)
          ht
  obtain ⟨δ, hδ, hspec⟩ := hgap
  let h : ℝ → ℝ := fun t ↦ min 1 (max 0 (2 * t / δ - 1)) * (max (δ / 2) t)⁻¹
  have h_cont : Continuous h := by
    refine (continuous_const.min (continuous_const.max
      (((continuous_const.mul continuous_id).div_const δ).sub continuous_const))).mul ?_
    refine Continuous.inv₀ (continuous_const.max continuous_id) fun t ↦ ?_
    have hle : δ / 2 ≤ max (δ / 2) t := le_max_left _ _
    linarith [half_pos hδ]
  refine h_cont.continuousOn.congr fun t ht ↦ ?_
  rcases hspec t ht with rfl | htd
  · have hle : 2 * (0 : ℝ) / δ - 1 ≤ 0 := by norm_num
    simp [h]
  · have h1 : 1 ≤ 2 * t / δ - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]; nlinarith
    have h2 : δ / 2 ≤ t := by linarith
    have ht0 : t ≠ 0 := (hδ.trans_le htd).ne'
    simp [h, ht0, max_eq_right (zero_le_one.trans h1), min_eq_left h1, max_eq_right h2]

/-- For `0 ≤ b`, `0 ≤ moorePenrose b`. -/
theorem moorePenrose_nonneg {b : A} (hb : 0 ≤ b) : 0 ≤ moorePenrose b := by
  rw [moorePenrose_def]
  refine cfc_nonneg fun t ht ↦ ?_
  by_cases ht0 : t = 0
  · simp [ht0]
  · simp [ht0, inv_nonneg.mpr (spectrum_nonneg_of_nonneg hb ht)]

/-- First Penrose equation `b * b⁺ * b = b` for `0 ≤ b` with `0 < spectralLowerBound b`. -/
theorem mul_moorePenrose_mul_self {b : A} (hb : 0 ≤ b) (hpos : 0 < spectralLowerBound b) :
    b * moorePenrose b * b = b := by
  have hf := continuousOn_moorePenrose_of_spectralLowerBound_pos hb hpos
  have hsa : IsSelfAdjoint b := hb.isSelfAdjoint
  have hid := cfc_id' ℝ b hsa
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t⁻¹
  calc b * moorePenrose b * b
      = cfc (fun t : ℝ ↦ t) b * cfc f b * cfc (fun t : ℝ ↦ t) b := by rw [hid, moorePenrose_def]
    _ = cfc (fun t : ℝ ↦ t * f t) b * cfc (fun t : ℝ ↦ t) b := by
        rw [cfc_mul (fun t : ℝ ↦ t) f b continuousOn_id hf]
    _ = cfc (fun t : ℝ ↦ t * f t * t) b :=
        (cfc_mul (fun t : ℝ ↦ t * f t) (fun t : ℝ ↦ t) b (continuousOn_id.mul hf)
          continuousOn_id).symm
    _ = cfc (fun t : ℝ ↦ t) b := by
        refine cfc_congr fun t _ ↦ ?_
        by_cases ht0 : t = 0 <;> simp [f, ht0]
    _ = b := hid

/-- Second Penrose equation `b⁺ * b * b⁺ = b⁺` for `0 ≤ b` with `0 < spectralLowerBound b`. -/
theorem moorePenrose_mul_self_mul {b : A} (hb : 0 ≤ b) (hpos : 0 < spectralLowerBound b) :
    moorePenrose b * b * moorePenrose b = moorePenrose b := by
  have hf := continuousOn_moorePenrose_of_spectralLowerBound_pos hb hpos
  have hsa : IsSelfAdjoint b := hb.isSelfAdjoint
  have hid := cfc_id' ℝ b hsa
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t⁻¹
  calc moorePenrose b * b * moorePenrose b
      = cfc f b * cfc (fun t : ℝ ↦ t) b * cfc f b := by rw [hid, moorePenrose_def]
    _ = cfc (fun t : ℝ ↦ f t * t) b * cfc f b := by
        rw [cfc_mul f (fun t : ℝ ↦ t) b hf continuousOn_id]
    _ = cfc (fun t : ℝ ↦ f t * t * f t) b :=
        (cfc_mul (fun t : ℝ ↦ f t * t) f b (hf.mul continuousOn_id) hf).symm
    _ = cfc f b := by
        refine cfc_congr fun t _ ↦ ?_
        by_cases ht0 : t = 0 <;> simp [f, ht0]
    _ = moorePenrose b := rfl

/-- Self-adjointness of `b * moorePenrose b` for `0 ≤ b`. -/
theorem isSelfAdjoint_mul_moorePenrose {b : A} (hb : 0 ≤ b) :
    IsSelfAdjoint (b * moorePenrose b) := by
  have hcomm := commute_moorePenrose b
  have h1 : IsSelfAdjoint b := hb.isSelfAdjoint
  have h2 : IsSelfAdjoint (moorePenrose b) := (moorePenrose_nonneg hb).isSelfAdjoint
  rw [IsSelfAdjoint, star_mul, h1.star_eq, h2.star_eq, ← hcomm]

/-- For `0 ≤ b` with `0 < spectralLowerBound b`, `b * moorePenrose b` is a `*`-projection. -/
theorem isStarProjection_mul_moorePenrose {b : A} (hb : 0 ≤ b) (hpos : 0 < spectralLowerBound b) :
    IsStarProjection (b * moorePenrose b) where
  isIdempotentElem := by
    change (b * moorePenrose b) * (b * moorePenrose b) = b * moorePenrose b
    calc (b * moorePenrose b) * (b * moorePenrose b)
        = (b * moorePenrose b * b) * moorePenrose b := by simp only [mul_assoc]
      _ = b * moorePenrose b := by rw [mul_moorePenrose_mul_self hb hpos]
  isSelfAdjoint := isSelfAdjoint_mul_moorePenrose hb

/-- For an invertible positive element `b : A`, `moorePenrose b = Ring.inverse b`. -/
theorem moorePenrose_eq_ringInverse_of_isUnit {b : A} (hb : 0 ≤ b) (hu : IsUnit b) :
    moorePenrose b = Ring.inverse b := by
  have hsa : IsSelfAdjoint b := hb.isSelfAdjoint
  rw [moorePenrose_def, ← cfc_ringInverse_id (R := ℝ) b hu hsa]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : t ≠ 0 := fun h0 ↦ spectrum.zero_notMem ℝ hu (h0 ▸ ht)
  simp [ht0]

/-- Uniqueness of the commuting Moore–Penrose inverse: for `0 ≤ b`, any `x : A` satisfying
`b * x * b = b`, `x * b * x = x`, and `b * x = x * b` equals `moorePenrose b`. -/
theorem eq_moorePenrose_of_commute {b x : A} (hb : 0 ≤ b) (h1 : b * x * b = b)
    (h2 : x * b * x = x) (hcomm : b * x = x * b) : x = moorePenrose b := by
  by_cases hb0 : b = 0
  · subst hb0; rw [moorePenrose_zero, ← h2]; simp
  · have hx0 : x ≠ 0 := fun hx ↦ hb0 (by rw [← h1, hx, mul_zero, zero_mul])
    have hpos : 0 < spectralLowerBound b := by
      obtain ⟨H, _, _, _, ψ, hψ_iso⟩ := CStarAlgebra.exists_unital_isometric_starAlgHom A
      have hψ_inj : Function.Injective ψ := hψ_iso.injective
      have hψb : ψ b ≠ 0 := fun h0 ↦ hb0 (hψ_inj (h0.trans (map_zero ψ).symm))
      have hψx : ψ x ≠ 0 := fun h0 ↦ hx0 (hψ_inj (h0.trans (map_zero ψ).symm))
      have hcomp : ψ b ∘L ψ x ∘L ψ b = ψ b := by
        change ψ b * ψ x * ψ b = ψ b; rw [← map_mul, ← map_mul, h1]
      have hle := ContinuousLinearMap.inv_norm_le_reducedMinModulus_of_comp_eq hψb hψx hcomp
      rw [spectralLowerBound_eq_reducedMinModulus ψ hψ_inj hb hb0, ENNReal.ofReal_pos]
      exact (inv_pos.mpr (norm_pos_iff.mpr hψx)).trans_le hle
    let y : A := moorePenrose b
    have hy1 : b * y * b = b := mul_moorePenrose_mul_self hb hpos
    have hy2 : y * b * y = y := moorePenrose_mul_self_mul hb hpos
    have hyc : b * y = y * b := commute_moorePenrose b
    have hbx_eq : b * x = b * y := calc
      b * x = (b * y * b) * x := by rw [hy1]
        _ = (y * b) * (b * x) := by rw [hyc]; simp only [mul_assoc]
        _ = y * (b * (b * x)) := by simp only [mul_assoc]
        _ = y * (b * (x * b)) := by rw [hcomm]
        _ = y * (b * x * b) := by simp only [mul_assoc]
        _ = y * b := by rw [h1]
        _ = b * y := hyc.symm
    calc x = x * b * x := h2.symm
      _ = x * (b * y) := by simp only [mul_assoc, hbx_eq]
      _ = (b * x) * y := by simp only [← mul_assoc, ← hcomm]
      _ = y * b * y := by rw [hbx_eq, hyc]
      _ = y := hy2

end MoorePenroseOrder

end CStarAlgebra

/-! ### Section 4: Kaplansky single-factor orthogonalization and projection uniqueness -/

section KaplanskySingleFactor

private lemma add_star_sub_one_sq {A : Type*} [Ring A] [StarRing A] {p : A}
    (hp : IsIdempotentElem p) :
    (p + star p - 1) * (p + star p - 1) = CStarAlgebra.kaplanskyWeight p := by
  rw [CStarAlgebra.kaplanskyWeight_def, star_sub, star_star]
  have h1 : (p + star p - 1) * (p + star p - 1) = p * p + p * star p - p + star p * p +
      star p * star p - star p - p - star p + 1 := by noncomm_ring
  have h2 : 1 + (star p - p) * (p - star p) =
      1 + star p * p - star p * star p - p * p + p * star p := by noncomm_ring
  rw [h1, h2, hp.eq, hp.star.eq]
  abel

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For any idempotent `p : A` in a unital complex $C^*$-algebra, `p + star p - 1` is invertible. -/
theorem IsIdempotentElem.isUnit_add_star_sub_one {p : A} (hp : IsIdempotentElem p) :
    IsUnit (p + Star.star p - 1) := by
  let z : A := p + Star.star p - 1
  have hw : IsUnit (CStarAlgebra.kaplanskyWeight p) := CStarAlgebra.isUnit_kaplanskyWeight p
  rw [← add_star_sub_one_sq hp] at hw
  exact ((Commute.refl z).isUnit_mul_iff.mp hw).1

/-- Single-factor Kaplansky orthogonalization formula:
`kaplanskyOrthogonalize p = p * ↑(hp.isUnit_add_star_sub_one.unit)⁻¹`. -/
theorem IsIdempotentElem.kaplanskyOrthogonalize_eq_mul_inv {p : A} (hp : IsIdempotentElem p) :
    CStarAlgebra.kaplanskyOrthogonalize p =
      p * ↑(hp.isUnit_add_star_sub_one.unit⁻¹ : Aˣ) := by
  let z : A := p + Star.star p - 1
  let u : Aˣ := hp.isUnit_add_star_sub_one.unit
  let w : Aˣ := CStarAlgebra.kaplanskyWeightUnit p
  have hu_val : (u : A) = z := hp.isUnit_add_star_sub_one.unit_spec
  have hw_val : (w : A) = CStarAlgebra.kaplanskyWeight p := CStarAlgebra.coe_kaplanskyWeightUnit p
  have hmul1 : (u : A) * (z * ↑(w⁻¹ : Aˣ)) = 1 := by
    rw [hu_val, ← mul_assoc, add_star_sub_one_sq hp, ← hw_val, w.mul_inv]
  have hinv_eq : (↑(u⁻¹ : Aˣ) : A) = z * ↑(w⁻¹ : Aˣ) := calc
    (↑(u⁻¹ : Aˣ) : A) = (↑(u⁻¹ : Aˣ) : A) * ((u : A) * (z * ↑(w⁻¹ : Aˣ))) := by rw [hmul1, mul_one]
    _ = ((↑(u⁻¹ : Aˣ) : A) * (u : A)) * (z * ↑(w⁻¹ : Aˣ)) := by simp only [mul_assoc]
    _ = z * ↑(w⁻¹ : Aˣ) := by rw [u.inv_mul, one_mul]
  have hpz : p * z = p * Star.star p := by
    dsimp only [z]; rw [mul_sub, mul_add, hp.eq, mul_one, add_sub_cancel_left]
  rw [CStarAlgebra.kaplanskyOrthogonalize_def, hinv_eq, ← mul_assoc, hpz]

/-- Uniqueness of the Kaplansky orthogonalization projection: any `*`-projection `r : A` with
`p * r = r` and `r * p = p` equals `CStarAlgebra.kaplanskyOrthogonalize p`. -/
theorem CStarAlgebra.eq_kaplanskyOrthogonalize_of_mul_eq {p r : A} (hr : IsStarProjection r)
    (hpr : p * r = r) (hrp : r * p = p) :
    r = CStarAlgebra.kaplanskyOrthogonalize p := by
  have hp : IsIdempotentElem p := calc
    p * p = p * (r * p) := by rw [hrp]
    _ = (p * r) * p := by rw [mul_assoc]
    _ = r * p := by rw [hpr]
    _ = p := hrp
  have hkap : IsStarProjection (CStarAlgebra.kaplanskyOrthogonalize p) :=
    CStarAlgebra.isStarProjection_kaplanskyOrthogonalize hp
  have hpk : p * CStarAlgebra.kaplanskyOrthogonalize p = CStarAlgebra.kaplanskyOrthogonalize p :=
    CStarAlgebra.mul_kaplanskyOrthogonalize hp
  have hkp : CStarAlgebra.kaplanskyOrthogonalize p * p = p :=
    CStarAlgebra.kaplanskyOrthogonalize_mul_self hp
  have h1 : CStarAlgebra.kaplanskyOrthogonalize p * r = r := by rw [← hpr, ← mul_assoc, hkp]
  have h2 : r * CStarAlgebra.kaplanskyOrthogonalize p = CStarAlgebra.kaplanskyOrthogonalize p := by
    rw [← hpk, ← mul_assoc, hrp]
  calc r = star r := hr.isSelfAdjoint.star_eq.symm
    _ = star (CStarAlgebra.kaplanskyOrthogonalize p * r) := by rw [h1]
    _ = star r * star (CStarAlgebra.kaplanskyOrthogonalize p) := star_mul _ _
    _ = r * CStarAlgebra.kaplanskyOrthogonalize p := by
        rw [hr.isSelfAdjoint.star_eq, hkap.isSelfAdjoint.star_eq]
    _ = CStarAlgebra.kaplanskyOrthogonalize p := h2

end KaplanskySingleFactor

/-! ### Section 5: Concrete `[Nontrivial]` witnesses -/

section MatrixWitnesses

private lemma algebraMap_real_cstar_eq {A : Type*} [CStarAlgebra A] (t : ℝ) :
    algebraMap ℝ A t = (t : ℂ) • (1 : A) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ A t, Algebra.algebraMap_eq_smul_one]
  rfl

private lemma twoByTwo_diag_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ CStarMatrix.twoByTwo (α : ℂ) 0 0 (β : ℂ) := by
  rw [CStarMatrix.nonneg_twoByTwo_diag_iff]
  exact ⟨Complex.zero_le_real.mpr hα, Complex.zero_le_real.mpr hβ⟩

private lemma spectrum_twoByTwo_diag_inst (inst : Algebra ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ))
    (htow : ∀ t : ℝ, @algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) _ _ inst t =
      (t : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) (α β : ℝ) :
    @spectrum ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) _ _ inst
      (CStarMatrix.twoByTwo (α : ℂ) 0 0 (β : ℂ)) = {α, β} := by
  ext t
  simp only [spectrum.mem_iff]
  have hsub : @algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) _ _ inst t -
      CStarMatrix.twoByTwo (α : ℂ) 0 0 (β : ℂ) =
      CStarMatrix.twoByTwo ((t - α : ℝ) : ℂ) 0 0 ((t - β : ℝ) : ℂ) := by
    rw [htow t, ← CStarMatrix.twoByTwo_one, CStarMatrix.smul_twoByTwo, CStarMatrix.twoByTwo_sub]
    simp [smul_eq_mul]
  rw [hsub]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hnu
    by_contra hne
    push Not at hne
    have h1 : ((t - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne.1)
    have h2 : ((t - β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne.2)
    apply hnu
    refine ⟨⟨CStarMatrix.twoByTwo ((t - α : ℝ) : ℂ) 0 0 ((t - β : ℝ) : ℂ),
      CStarMatrix.twoByTwo (((t - α : ℝ) : ℂ)⁻¹) 0 0 (((t - β : ℝ) : ℂ)⁻¹), ?_, ?_⟩, rfl⟩
    · rw [CStarMatrix.twoByTwo_mul, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]
      simp [CStarMatrix.twoByTwo_one]
    · rw [CStarMatrix.twoByTwo_mul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]
      simp [CStarMatrix.twoByTwo_one]
  · rintro (rfl | rfl) hu
    · have hmul := congr_fun (congr_fun hu.mul_val_inv 0) 0
      simp [CStarMatrix.mul_apply, CStarMatrix.twoByTwo_apply] at hmul
    · have hmul := congr_fun (congr_fun hu.mul_val_inv 1) 1
      simp [CStarMatrix.mul_apply, CStarMatrix.twoByTwo_apply] at hmul

private lemma norm_twoByTwo_diag {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖CStarMatrix.twoByTwo (α : ℂ) 0 0 (β : ℂ)‖ = max α β := by
  have hd_nn := twoByTwo_diag_nonneg hα hβ
  have hmem := CStarAlgebra.norm_mem_spectrum_of_nonneg _ hd_nn
  rw [spectrum_twoByTwo_diag_inst _ (algebraMap_real_cstar_eq (A := CStarMatrix (Fin 2) (Fin 2) ℂ))]
    at hmem
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rcases hmem with h1 | h2
    · rw [h1]; exact le_max_left α β
    · rw [h2]; exact le_max_right α β
  · have h_alg : ∀ t : ℝ, algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) t =
        (t : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := fun t ↦ by
      ext i j; rw [CStarMatrix.algebraMap_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hα_mem : α ∈ spectrum ℝ (CStarMatrix.twoByTwo (α : ℂ) 0 0 (β : ℂ)) := by
      rw [spectrum_twoByTwo_diag_inst _ h_alg]; exact Or.inl rfl
    have hle := spectrum.norm_le_norm_of_mem hα_mem
    rwa [Real.norm_eq_abs, abs_of_nonneg hα] at hle
  · have h_alg : ∀ t : ℝ, algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) t =
        (t : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := fun t ↦ by
      ext i j; rw [CStarMatrix.algebraMap_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hβ_mem : β ∈ spectrum ℝ (CStarMatrix.twoByTwo (α : ℂ) 0 0 (β : ℂ)) := by
      rw [spectrum_twoByTwo_diag_inst _ h_alg]; exact Or.inr rfl
    have hle := spectrum.norm_le_norm_of_mem hβ_mem
    rwa [Real.norm_eq_abs, abs_of_nonneg hβ] at hle

end MatrixWitnesses

namespace CStarAlgebra

/-- Concrete `[Nontrivial]` witness in `CStarMatrix (Fin 2) (Fin 2) ℂ`: `d = diag(2, 0)` has
`spectralLowerBound d = ENNReal.ofReal 2`, and `moorePenrose d = diag(1 / 2, 0)` satisfies all
four Penrose equations and commutes with `d`. -/
theorem witness_diagTwoZero_moorePenrose :
    ∃ d mp : CStarMatrix (Fin 2) (Fin 2) ℂ,
      d = CStarMatrix.twoByTwo 2 0 0 0 ∧ mp = CStarMatrix.twoByTwo (1 / 2) 0 0 0 ∧
      0 ≤ d ∧ spectralLowerBound d = ENNReal.ofReal 2 ∧ moorePenrose d = mp ∧
      d * moorePenrose d * d = d ∧ moorePenrose d * d * moorePenrose d = moorePenrose d ∧
      d * moorePenrose d = moorePenrose d * d ∧
      IsSelfAdjoint (d * moorePenrose d) ∧ IsSelfAdjoint (moorePenrose d * d) := by
  let d : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo ((2 : ℝ) : ℂ) 0 0 ((0 : ℝ) : ℂ)
  let mp : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo (1 / 2) 0 0 0
  have hd_nn : 0 ≤ d := twoByTwo_diag_nonneg (by norm_num) (le_refl 0)
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [d, CStarMatrix.twoByTwo_apply] at h00
  have hbeta : spectralLowerBound d = ENNReal.ofReal 2 := by
    rw [spectralLowerBound_eq_ofReal_sInf hd_nn hd_ne,
      spectrum_twoByTwo_diag_inst _ (algebraMap_real_cstar_eq (A := CStarMatrix (Fin 2) (Fin 2) ℂ))]
    have hset : ({(2 : ℝ), 0} \ {0} : Set ℝ) = {2} := by
      ext t
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨ht, ht0⟩ ↦ ht.resolve_right ht0, fun ht ↦ ⟨Or.inl ht, by norm_num [ht]⟩⟩
    rw [hset, csInf_singleton]
  have hdmp : d * mp * d = d := by
    dsimp only [d, mp]; simp only [Complex.ofReal_ofNat, Complex.ofReal_zero]
    rw [CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_mul]; norm_num
  have hmpd : mp * d * mp = mp := by
    dsimp only [d, mp]; simp only [Complex.ofReal_ofNat, Complex.ofReal_zero]
    rw [CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_mul]; norm_num
  have hcomm : d * mp = mp * d := by
    dsimp only [d, mp]; simp only [Complex.ofReal_ofNat, Complex.ofReal_zero]
    rw [CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_mul]; norm_num
  have hmp_eq : moorePenrose d = mp := (eq_moorePenrose_of_commute hd_nn hdmp hmpd hcomm).symm
  have hbeta_pos : 0 < spectralLowerBound d := by rw [hbeta, ENNReal.ofReal_pos]; norm_num
  have hsa1 : IsSelfAdjoint (d * moorePenrose d) := isSelfAdjoint_mul_moorePenrose hd_nn
  have hsa2 : IsSelfAdjoint (moorePenrose d * d) := (commute_moorePenrose d) ▸ hsa1
  refine ⟨d, mp, by simp [d], rfl, hd_nn, hbeta, hmp_eq, mul_moorePenrose_mul_self hd_nn hbeta_pos,
    moorePenrose_mul_self_mul hd_nn hbeta_pos, commute_moorePenrose d, hsa1, hsa2⟩

/-- Concrete `[Nontrivial]` sharpness witness in `CStarMatrix (Fin 2) (Fin 2) ℂ`:
`a = diag(1, 0)` and `c = diag(1, 1 / 2)` satisfy `a * c * a = a` and `c ≠ 0` with
`(ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound a`, while
`spectralLowerBound c = ENNReal.ofReal (1 / 2) < (ENNReal.ofReal ‖c‖)⁻¹`. -/
theorem witness_diagOneZero_diagOneHalf_sharpness :
    ∃ a c : CStarMatrix (Fin 2) (Fin 2) ℂ,
      a = CStarMatrix.twoByTwo 1 0 0 0 ∧ c = CStarMatrix.twoByTwo 1 0 0 (1 / 2) ∧
      0 ≤ a ∧ 0 ≤ c ∧ c ≠ 0 ∧ a * c * a = a ∧
      spectralLowerBound a = 1 ∧ (ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound a ∧
      spectralLowerBound c = ENNReal.ofReal (1 / 2) ∧
      spectralLowerBound c < (ENNReal.ofReal ‖c‖)⁻¹ := by
  let a : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo ((1 : ℝ) : ℂ) 0 0 ((0 : ℝ) : ℂ)
  let c : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.twoByTwo ((1 : ℝ) : ℂ) 0 0 ((1 / 2 : ℝ) : ℂ)
  have ha_nn : 0 ≤ a := twoByTwo_diag_nonneg zero_le_one (le_refl 0)
  have hc_nn : 0 ≤ c := twoByTwo_diag_nonneg zero_le_one (by norm_num)
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [a, CStarMatrix.twoByTwo_apply] at h00
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [c, CStarMatrix.twoByTwo_apply] at h00
  have haca : a * c * a = a := by
    dsimp only [a, c]; push_cast
    rw [CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_mul]; norm_num
  have hbeta_a : spectralLowerBound a = 1 := by
    rw [spectralLowerBound_eq_ofReal_sInf ha_nn ha_ne,
      spectrum_twoByTwo_diag_inst _ (algebraMap_real_cstar_eq (A := CStarMatrix (Fin 2) (Fin 2) ℂ))]
    have hset : ({(1 : ℝ), 0} \ {0} : Set ℝ) = {1} := by
      ext t
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨ht, ht0⟩ ↦ ht.resolve_right ht0, fun ht ↦ ⟨Or.inl ht, by norm_num [ht]⟩⟩
    rw [hset, csInf_singleton, ENNReal.ofReal_one]
  have hnorm_c : ‖c‖ = 1 := by
    rw [show ‖c‖ = max 1 (1 / 2) from norm_twoByTwo_diag zero_le_one (by norm_num)]
    norm_num
  have hbeta_c : spectralLowerBound c = ENNReal.ofReal (1 / 2) := by
    rw [spectralLowerBound_eq_ofReal_sInf hc_nn hc_ne,
      spectrum_twoByTwo_diag_inst _ (algebraMap_real_cstar_eq (A := CStarMatrix (Fin 2) (Fin 2) ℂ))]
    have hset : ({(1 : ℝ), 1 / 2} \ {0} : Set ℝ) = {1, 1 / 2} := by
      ext t
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ht ↦ ⟨ht, by rcases ht with rfl | rfl <;> norm_num⟩⟩
    rw [hset]
    have hsInf_c : sInf ({(1 : ℝ), 1 / 2} : Set ℝ) = 1 / 2 := by
      refine le_antisymm (csInf_le ⟨0, by rintro t (rfl | rfl) <;> norm_num⟩ (Or.inr rfl)) ?_
      exact le_csInf ⟨1, Or.inl rfl⟩ (by rintro t (rfl | rfl) <;> norm_num)
    rw [hsInf_c]
  have hlt_c : spectralLowerBound c < (ENNReal.ofReal ‖c‖)⁻¹ := by
    rw [hbeta_c, hnorm_c, ENNReal.ofReal_one, inv_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  refine ⟨a, c, by simp [a], by simp [c], ha_nn, hc_nn, hc_ne, haca, hbeta_a,
    inv_norm_le_spectralLowerBound_of_mul_mul_eq ha_nn hc_nn hc_ne haca, hbeta_c, hlt_c⟩

/-- Concrete `[Nontrivial]` Kaplansky witness in `CStarMatrix (Fin 2) (Fin 2) ℂ`: for the
oblique idempotent `p = obliqueIdempotentFinTwo`, `p + star p - 1` is invertible and
`rankOneProjLeftFinTwo` equals both `kaplanskyOrthogonalize p` and
`p * ↑(hp.isUnit_add_star_sub_one.unit)⁻¹`. -/
theorem witness_obliqueIdempotentFinTwo_kaplansky :
    let p := obliqueIdempotentFinTwo
    ∃ hp : IsIdempotentElem p,
      IsUnit (p + star p - 1) ∧
      kaplanskyOrthogonalize p = rankOneProjLeftFinTwo ∧
      rankOneProjLeftFinTwo = p * (↑(hp.isUnit_add_star_sub_one.unit⁻¹) :
        CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  have hp : IsIdempotentElem obliqueIdempotentFinTwo :=
    isIdempotentElem_and_not_isStarProjection_obliqueIdempotentFinTwo.1
  have hproj : IsStarProjection rankOneProjLeftFinTwo :=
    ⟨by rw [IsIdempotentElem, rankOneProjLeftFinTwo_def]; simp,
     by rw [IsSelfAdjoint, rankOneProjLeftFinTwo_def]; simp⟩
  have hpr : obliqueIdempotentFinTwo * rankOneProjLeftFinTwo = rankOneProjLeftFinTwo := by
    rw [obliqueIdempotentFinTwo_def, rankOneProjLeftFinTwo_def]; simp
  have hrp : rankOneProjLeftFinTwo * obliqueIdempotentFinTwo = obliqueIdempotentFinTwo := by
    rw [rankOneProjLeftFinTwo_def, obliqueIdempotentFinTwo_def]; simp
  have hkap : kaplanskyOrthogonalize obliqueIdempotentFinTwo = rankOneProjLeftFinTwo :=
    (eq_kaplanskyOrthogonalize_of_mul_eq hproj hpr hrp).symm
  exact ⟨hp, hp.isUnit_add_star_sub_one, hkap, hkap.symm.trans hp.kaplanskyOrthogonalize_eq_mul_inv⟩

end CStarAlgebra

namespace ContinuousLinearMap

private noncomputable def finTwoDiagCLM (α β : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then α * x 0 else β * x 1)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma finTwoDiagCLM_apply (α β : ℂ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    finTwoDiagCLM α β x i = if i = 0 then α * x 0 else β * x 1 := rfl

private lemma norm_finTwoDiagCLM {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖finTwoDiagCLM α β‖ = max α β := by
  let M := finTwoDiagCLM α β
  have hmax : 0 ≤ max α β := le_max_of_le_left hα
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine M.opNorm_le_bound hmax fun x ↦ ?_
    have hsq : ‖M x‖ ^ 2 ≤ (max α β) ^ 2 * ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖M x 0‖ ^ 2 + ‖M x 1‖ ^ 2 ≤ (max α β) ^ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
      simp only [M, finTwoDiagCLM_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα,
        Real.norm_of_nonneg hβ]
      have h1 : α ^ 2 ≤ (max α β) ^ 2 := sq_le_sq' (by linarith) (le_max_left α β)
      have h2 : β ^ 2 ≤ (max α β) ^ 2 := sq_le_sq' (by linarith) (le_max_right α β)
      nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    nlinarith [norm_nonneg (M x), mul_nonneg hmax (norm_nonneg x)]
  · have hle := M.le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    have hMe : ‖M (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ = α := by
      have hsq : ‖M (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ ^ 2 = α ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, M, finTwoDiagCLM_apply,
          abs_of_nonneg hα]
      nlinarith [norm_nonneg (M (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))]
    simpa [hMe] using hle
  · have hle := M.le_opNorm (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
    have hMe : ‖M (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ = β := by
      have hsq : ‖M (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ ^ 2 = β ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, M, finTwoDiagCLM_apply,
          abs_of_nonneg hβ]
      nlinarith [norm_nonneg (M (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))]
    simpa [hMe] using hle

/-- Concrete `[Nontrivial]` Hilbert-space witness on `EuclideanSpace ℂ (Fin 2)`:
`T = diag(2, 0)` has `T.ker ≠ ⊥`, closed range, and `T.reducedMinModulus = 2`, while
`D = diag(1, 1 / 2)` is invertible with `D.reducedMinModulus = 1 / 2 = ‖D⁻¹‖⁻¹`. -/
theorem witness_finTwoDiag_reducedMinModulus :
    ∃ (T B D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hD : IsUnit D),
      T ≠ 0 ∧ B ≠ 0 ∧ T.ker ≠ ⊥ ∧ T ∘L B ∘L T = T ∧
      IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
      T.reducedMinModulus = 2 ∧
      D.reducedMinModulus = 1 / 2 ∧
      D.reducedMinModulus = ‖(hD.unit⁻¹ : (_ →L[ℂ] _)ˣ).val‖⁻¹ := by
  let T := finTwoDiagCLM 2 0
  let B := finTwoDiagCLM ((1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ)
  let D := finTwoDiagCLM 1 (1 / 2)
  let Dinv := finTwoDiagCLM ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ)
  have hD : IsUnit D := ⟨⟨D, Dinv,
    by ext x i; fin_cases i <;> simp [D, Dinv, finTwoDiagCLM_apply],
    by ext x i; fin_cases i <;> simp [D, Dinv, finTwoDiagCLM_apply]⟩, rfl⟩
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      f (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) h0
    simp [T, finTwoDiagCLM_apply] at hval
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      f (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) h0
    simp [B, finTwoDiagCLM_apply] at hval
  have hT_ker : T.ker ≠ ⊥ := fun hbot ↦ by
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ T.ker := by
      rw [LinearMap.mem_ker, coe_coe]; ext i; fin_cases i <;> simp [T, finTwoDiagCLM_apply]
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hmem
    simp at h1
  have hTBT : T ∘L B ∘L T = T := by
    ext x i; fin_cases i <;> simp [T, B, finTwoDiagCLM_apply]
  have hB_norm : ‖B‖ = 1 / 2 := by
    simpa [B] using (norm_finTwoDiagCLM (α := 1 / 2) (β := 0) (by norm_num) (le_refl 0)).trans
      (by norm_num)
  have hT_mod : T.reducedMinModulus = 2 := by
    have hlow : 2 ≤ T.reducedMinModulus := by
      have hinv := inv_norm_le_reducedMinModulus_of_comp_eq hT_ne hB_ne hTBT
      rw [hB_norm] at hinv; norm_num at hinv; exact hinv
    have he0_orth : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ T.kerᗮ := fun k hk ↦ by
      rw [LinearMap.mem_ker, coe_coe] at hk
      have hk0 : k 0 = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hk
        simpa [T, finTwoDiagCLM_apply] using h0
      simp [EuclideanSpace.inner_single_right, hk0]
    have hup : T.reducedMinModulus ≤ 2 := by
      have hmul := T.reducedMinModulus_mul_norm_le_norm_apply he0_orth
      have hTe0 : ‖T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ = 2 := by
        have hsq : ‖T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ ^ 2 = 2 ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, T, finTwoDiagCLM_apply]
        nlinarith [norm_nonneg (T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))]
      simpa [hTe0] using hmul
    exact le_antisymm hup hlow
  have hT_closed : IsClosed (T.range : Set (EuclideanSpace ℂ (Fin 2))) :=
    (reducedMinModulus_pos_iff_isClosed_range hT_ne).mp (by rw [hT_mod]; norm_num)
  have hD_inv_eq : (hD.unit⁻¹ : (_ →L[ℂ] _)ˣ).val = Dinv := by
    have h1 : D * Dinv = 1 := by ext x i; fin_cases i <;> simp [D, Dinv, finTwoDiagCLM_apply]
    calc (hD.unit⁻¹ : (_ →L[ℂ] _)ˣ).val
        = (hD.unit⁻¹ : (_ →L[ℂ] _)ˣ).val * (D * Dinv) := by rw [h1, mul_one]
      _ = ((hD.unit⁻¹ : (_ →L[ℂ] _)ˣ).val * (hD.unit : _)) * Dinv := by
          rw [hD.unit_spec, mul_assoc]
      _ = Dinv := by rw [Units.inv_mul, one_mul]
  have hDinv_norm : ‖Dinv‖ = 2 := by
    simpa [Dinv] using (norm_finTwoDiagCLM (α := 1) (β := 2) zero_le_one (by norm_num)).trans
      (by norm_num)
  have hD_mod_eq := reducedMinModulus_eq_inv_norm_inv_of_isUnit hD
  have hD_mod : D.reducedMinModulus = 1 / 2 := by
    rw [hD_mod_eq, hD_inv_eq, hDinv_norm]; norm_num
  exact ⟨T, B, D, hD, hT_ne, hB_ne, hT_ker, hTBT, hT_closed, hT_mod, hD_mod, hD_mod_eq⟩

end ContinuousLinearMap
