module

public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Defs

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Orthonormal Fusion Bases, Canonical Duals, and the Casazza--Fickus Subspace Potential

Extending the weighted finite fusion frame predicates and operator
`PaperLib.InnerProductSpace.fusionOp` from `PaperLib.Analysis.InnerProductSpace.FusionFrame.Defs`,
this module develops orthonormal fusion bases, strict positivity and invertibility of `fusionOp`,
the finite-dimensional spanning characterization of unweighted fusion frames, the
Casazza--Kutyniok--Li local-frame union equivalence, canonical dual fusion frames, unitary
invariance, and the Casazza--Fickus fusion frame potential lower bound and tight-frame equality
characterization over `𝕜` (`[RCLike 𝕜]`), proved under standard Lean axioms.

## Main declarations

* `PaperLib.FusionFrame`: `IsOrthonormalBasis`, `isOrthonormalBasis_def`,
  `isOrthonormalBasis_iff`, `isTightFusionFrameWithBound_one_iff_fusionOp_eq_smul_one`,
  `isFusionFrame_iff_isStrictlyPositive_fusionOp`, `IsOrthonormalBasis.fusionOp_one_eq_one`,
  `IsOrthonormalBasis.isParsevalFusionFrame`, `IsOrthonormalBasis.isFusionFrame`,
  `isFusionFrame_one_iff_iSup_eq_top`, `isFrame_sigma_iff_isFusionFrame`, `canonicalDual`,
  `canonicalDual_def`, `canonicalDual_apply`, `IsOrthonormalBasis.canonicalDual_eq_self`,
  `starProjection_map_linearIsometryEquiv`,
  `isFusionFrameWithBounds_map_linearIsometryEquiv_iff`,
  `isFusionFrame_map_linearIsometryEquiv_iff`, `trace_starProjection_eq_finrank`,
  `re_trace_starProjection_eq_finrank`, `potential`, `potential_def`, `potential_apply`,
  `potential_eq_re_trace_fusionOp_sq`, `potential_nonneg`,
  `sq_sum_finrank_div_finrank_le_potential`,
  `potential_eq_sq_sum_finrank_div_finrank_iff_fusionOp`,
  `potential_eq_sq_sum_finrank_div_finrank_iff_exists_isTightFusionFrameWithBound`,
  `potential_map_linearIsometryEquiv`, `orthoBasisFinThree`, `orthoBasisFinThree_def`,
  `isOrthonormalBasis_orthoBasisFinThree`, `isFusionFrame_orthoBasisFinThree`,
  `potential_orthoBasisFinThree`, `potential_orthoBasisFinThree_eq_bound`, `coordPlanesFinThree`,
  `coordPlanesFinThree_def`, `isFusionFrameWithBounds_coordPlanesFinThree`,
  `isFusionFrame_coordPlanesFinThree`, `not_isTightFusionFrameWithBound_coordPlanesFinThree`,
  `lt_potential_coordPlanesFinThree`, `bound_lt_potential_coordPlanesFinThree`.
* `PaperLib.InnerProductSpace`: `IsFusionFrame.isUnit_fusionOp`,
  `IsFusionFrame.bijective_fusionOp`, `IsFusionFrame.fusionOp_comp_inverse`,
  `IsFusionFrame.inverse_comp_fusionOp`, `IsFusionFrame.isFusionFrame_canonicalDual`,
  `IsTightFusionFrameWithBound.canonicalDual_eq_self`,
  `IsParsevalFusionFrame.canonicalDual_eq_self`,
  `IsFusionFrame.potential_eq_sq_sum_finrank_div_finrank_iff`.

## References

* P. G. Casazza and G. Kutyniok, *Frames of subspaces*, Contemp. Math. **345** (2004), 87--113,
  `doi:10.1090/conm/345/06242`.
* P. G. Casazza, G. Kutyniok, and S. Li, *Fusion frames and distributed processing*,
  Appl. Comput. Harmon. Anal. **25** (2008), 114--132, `doi:10.1016/j.acha.2007.10.001`.
* P. G. Casazza and M. Fickus, *Minimizing fusion frame potential*, Acta Appl. Math. **107**
  (2009), 7--24, `doi:10.1007/s10440-008-9348-3`.
* S. B. Heineken, P. M. Morillas, A. M. Benavente, and M. I. Zakowicz, *Dual fusion frames*,
  Arch. Math. (Basel) **103** (2014), 355--365, `doi:10.1007/s00013-014-0674-5`.
* Joseph W. Iverson, Emily J. King, Dustin G. Mixon, *A note on tight projective 2-designs*,
  arXiv:2101.11756 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace PaperLib

open Module (finrank)
open PaperLib.InnerProductSpace
open scoped _root_.InnerProductSpace

namespace FusionFrame

section Predicates
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜) in
/-- `W : ι → Submodule 𝕜 E` is an orthonormal fusion basis if pairwise orthogonal and spanning. -/
def IsOrthonormalBasis (W : ι → Submodule 𝕜 E) : Prop :=
  Pairwise (fun i j ↦ (W i).IsOrtho (W j)) ∧ ⨆ i, W i = ⊤

variable (𝕜) in
/-- Definitional equation for `PaperLib.FusionFrame.IsOrthonormalBasis`. -/
theorem isOrthonormalBasis_def (W : ι → Submodule 𝕜 E) :
    IsOrthonormalBasis 𝕜 W = (Pairwise (fun i j ↦ (W i).IsOrtho (W j)) ∧ ⨆ i, W i = ⊤) := by rfl

/-- Characterization of `PaperLib.FusionFrame.IsOrthonormalBasis`. -/
@[grind =] theorem isOrthonormalBasis_iff {W : ι → Submodule 𝕜 E} :
    IsOrthonormalBasis 𝕜 W ↔ Pairwise (fun i j ↦ (W i).IsOrtho (W j)) ∧ ⨆ i, W i = ⊤ := by
  rw [isOrthonormalBasis_def]
end Predicates

section FrameOperator
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

private lemma eq_zero_of_isSymmetric_of_re_inner_self_eq_zero {T : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric) (h0 : ∀ x : E, RCLike.re ⟪T x, x⟫_𝕜 = 0) : T = 0 := by
  ext x; have hre : ∀ y : E, RCLike.re ⟪T x, y⟫_𝕜 = 0 := fun y ↦ by
    have hsum := h0 (x + y)
    have hyx : RCLike.re ⟪T y, x⟫_𝕜 = RCLike.re ⟪T x, y⟫_𝕜 := by
      rw [hT y x, ← inner_conj_symm, RCLike.conj_re]
    simp only [map_add, inner_add_left, inner_add_right, h0 x, h0 y, hyx] at hsum; linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((inner_self_eq_norm_sq (𝕜 := 𝕜) (T x)).symm.trans (hre (T x))))

/-- `(W, 1)` is an `A`-tight unweighted fusion frame iff `0 < A` and
`fusionOp W 1 = (A : 𝕜) • 1`. -/
theorem isTightFusionFrameWithBound_one_iff_fusionOp_eq_smul_one {A : ℝ}
    {W : ι → Submodule 𝕜 E} [∀ i, (W i).HasOrthogonalProjection] :
    IsTightFusionFrameWithBound W 1 A ↔ 0 < A ∧ fusionOp W 1 = (A : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [isTightFusionFrameWithBound_one_fintype_iff]
  refine ⟨fun ⟨hA, hform⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, heq⟩ ↦ ⟨hA, fun x ↦ ?_⟩⟩
  · set D : E →L[𝕜] E := fusionOp W 1 - (A : 𝕜) • (1 : E →L[𝕜] E)
    have hsym : (D : E →ₗ[𝕜] E).IsSymmetric := fun x y ↦ by
      have hWsym : ⟪fusionOp W 1 x, y⟫_𝕜 = ⟪x, fusionOp W 1 y⟫_𝕜 := isSymmetric_fusionOp W 1 x y
      simp only [D, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, one_apply_eq_self,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
        hWsym]
    have hzero : (D : E →ₗ[𝕜] E) = 0 := eq_zero_of_isSymmetric_of_re_inner_self_eq_zero hsym
      fun x ↦ by
        have hre : RCLike.re ⟪fusionOp W 1 x, x⟫_𝕜 = ∑ i, ‖(W i).starProjection x‖ ^ 2 := by
          simpa using re_inner_fusionOp_self W 1 x
        simp only [D, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, one_apply_eq_self,
          inner_sub_left, map_sub, hre, hform x, inner_smul_left, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, inner_self_eq_norm_sq, sub_self]
    ext x; exact sub_eq_zero.mp (LinearMap.congr_fun hzero x)
  · have hre : RCLike.re ⟪fusionOp W 1 x, x⟫_𝕜 = ∑ i, ‖(W i).starProjection x‖ ^ 2 := by
      simpa using re_inner_fusionOp_self W 1 x
    rw [← hre, heq, smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

section Complete
variable [CompleteSpace E] {W : ι → Submodule 𝕜 E} [∀ i, (W i).HasOrthogonalProjection]
  {w : ι → ℝ}

/-- On a complete Hilbert space with positive weights `w`, `(W, w)` is a fusion frame iff
`fusionOp W w` is strictly positive. -/
theorem isFusionFrame_iff_isStrictlyPositive_fusionOp (hw : ∀ i, 0 < w i) :
    IsFusionFrame W w ↔ IsStrictlyPositive (fusionOp W w) := by
  rw [isFusionFrame_iff, ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive]
  refine ⟨fun ⟨A, _, hAB⟩ ↦ ⟨isSelfAdjoint_fusionOp W w, A, hAB.lower_pos, fun x ↦ ?_⟩,
    fun ⟨_, A, hA, hcoerc⟩ ↦ ⟨A, max A ‖fusionOp W w‖,
      isFusionFrameWithBounds_fintype_iff.mpr ⟨hw, hA, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩⟩⟩
  · rw [inner_re_symm, re_inner_fusionOp_self]
    simpa only [tsum_fintype] using hAB.lower_le x
  · rw [← re_inner_fusionOp_self, inner_re_symm]; exact hcoerc x
  · rw [← re_inner_fusionOp_self]
    refine ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      ((mul_le_mul_of_nonneg_right ((fusionOp W w).le_opNorm x) (norm_nonneg x)).trans ?_)
    rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖)
end Complete
end FrameOperator
end FusionFrame

namespace InnerProductSpace
section FrameOperatorComplete
open FusionFrame
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  [CompleteSpace E] {W : ι → Submodule 𝕜 E} [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ}

/-- The fusion frame operator of any fusion frame on a complete Hilbert space is a unit. -/
theorem IsFusionFrame.isUnit_fusionOp (hW : IsFusionFrame W w) : IsUnit (fusionOp W w) :=
  ((isFusionFrame_iff_isStrictlyPositive_fusionOp hW.weight_pos).mp hW).isUnit

/-- The fusion frame operator of any fusion frame on a complete Hilbert space is bijective. -/
theorem IsFusionFrame.bijective_fusionOp (hW : IsFusionFrame W w) :
    Function.Bijective (fusionOp W w) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp hW.isUnit_fusionOp

/-- Right inverse identity `fusionOp W w ∘L Ring.inverse (fusionOp W w) = 1`. -/
theorem IsFusionFrame.fusionOp_comp_inverse (hW : IsFusionFrame W w) :
    fusionOp W w ∘L Ring.inverse (fusionOp W w) = 1 :=
  Ring.mul_inverse_cancel (fusionOp W w) hW.isUnit_fusionOp

/-- Left inverse identity `Ring.inverse (fusionOp W w) ∘L fusionOp W w = 1`. -/
theorem IsFusionFrame.inverse_comp_fusionOp (hW : IsFusionFrame W w) :
    Ring.inverse (fusionOp W w) ∘L fusionOp W w = 1 :=
  Ring.inverse_mul_cancel (fusionOp W w) hW.isUnit_fusionOp
end FrameOperatorComplete
end InnerProductSpace

namespace FusionFrame
section FiniteDimensional
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {W : ι → Submodule 𝕜 E}

/-- In finite dimension, the unweighted fusion frame operator of an orthonormal fusion basis is
`1`. -/
theorem IsOrthonormalBasis.fusionOp_one_eq_one [Fintype ι] (hW : IsOrthonormalBasis 𝕜 W) :
    fusionOp W 1 = 1 := by
  obtain ⟨horth, hsup⟩ := isOrthonormalBasis_iff.mp hW
  exact fusionOp_one_of_orthogonal_iSup_eq_top horth hsup

/-- Every finite-dimensional orthonormal fusion basis is an unweighted Parseval fusion frame. -/
theorem IsOrthonormalBasis.isParsevalFusionFrame [Finite ι] (hW : IsOrthonormalBasis 𝕜 W) :
    IsParsevalFusionFrame W 1 := by
  obtain ⟨horth, hsup⟩ := isOrthonormalBasis_iff.mp hW
  exact isParsevalFusionFrame_of_orthogonal_iSup_eq_top horth hsup

/-- Every finite-dimensional orthonormal fusion basis is an unweighted fusion frame. -/
theorem IsOrthonormalBasis.isFusionFrame [Finite ι] (hW : IsOrthonormalBasis 𝕜 W) :
    IsFusionFrame W 1 :=
  hW.isParsevalFusionFrame.isFusionFrame

/-- In finite dimension, `(W, 1)` is an unweighted fusion frame iff `⨆ i, W i = ⊤`. -/
theorem isFusionFrame_one_iff_iSup_eq_top [Finite ι] : IsFusionFrame W 1 ↔ ⨆ i, W i = ⊤ := by
  have := Fintype.ofFinite ι
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  refine ⟨fun hW ↦ eq_top_iff.mpr fun y _ ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hW.bijective_fusionOp.surjective y
    rw [fusionOp_one, FunLike.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ le_iSup W i ((W i).starProjection_apply_mem x)
  · rw [isFusionFrame_iff_isStrictlyPositive_fusionOp (w := (1 : ι → ℝ)) (fun _ ↦ zero_lt_one)]
    refine IsUnit.isStrictlyPositive (ContinuousLinearMap.isUnit_iff_bijective.mpr ?_)
      (fusionOp_nonneg W 1)
    have hinj : Function.Injective (fusionOp W 1).toLinearMap := fun x y hxy ↦ by
      have hsum0 : ∑ i, ‖(W i).starProjection (x - y)‖ ^ 2 = 0 := by
        have hre : RCLike.re ⟪fusionOp W 1 (x - y), x - y⟫_𝕜 =
            ∑ i, ‖(W i).starProjection (x - y)‖ ^ 2 := by
          simpa using re_inner_fusionOp_self W 1 (x - y)
        rw [← hre, show fusionOp W 1 (x - y) = 0 by
          rw [map_sub, sub_eq_zero]; exact hxy, inner_zero_left, map_zero]
      have hmem : x - y ∈ ⨅ i, (W i)ᗮ := (Submodule.mem_iInf _).mpr fun i ↦
        (W i).starProjection_apply_eq_zero_iff.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
            (Finset.mem_univ i))))
      rw [Submodule.iInf_orthogonal, htop, Submodule.top_orthogonal_eq_bot,
        Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
end FiniteDimensional

section LocalFrameUnion
open _root_.FiniteFrame
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **Casazza--Kutyniok--Li local-frame union theorem.** Given local frames `F i : κ i → ↥(W i)`,
`(p : Σ i, κ i) ↦ (F p.1 p.2 : E)` is a finite frame in `E` iff `(W, 1)` is a fusion frame in `E`.
-/
theorem isFrame_sigma_iff_isFusionFrame {W : ι → Submodule 𝕜 E}
    [∀ i, (W i).HasOrthogonalProjection] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {F : ∀ i, κ i → ↥(W i)} (hF : ∀ i, IsFrame 𝕜 (F i)) :
    IsFrame 𝕜 (fun p : Σ i, κ i ↦ (F p.1 p.2 : E)) ↔ IsFusionFrame W 1 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp [isFrame_iff, hasBounds_iff, isFusionFrame_iff, isFusionFrameWithBounds_one_fintype_iff]
  choose A B hAB using fun i ↦ isFrame_iff.mp (hF i)
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  set a : ℝ := Finset.univ.inf' hne A; set b : ℝ := Finset.univ.sup' hne B
  have ha_pos : 0 < a := (Finset.lt_inf'_iff _).mpr fun i _ ↦ (hAB i).pos_lower
  have hab : a ≤ b := (Finset.inf'_le A (Finset.mem_univ i₀)).trans
    ((hAB i₀).lower_le_upper.trans (Finset.le_sup' B (Finset.mem_univ i₀)))
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hsand : ∀ x : E,
      a * ∑ i, ‖(W i).starProjection x‖ ^ 2 ≤ ∑ p : Σ i, κ i, ‖⟪(F p.1 p.2 : E), x⟫_𝕜‖ ^ 2 ∧
      ∑ p : Σ i, κ i, ‖⟪(F p.1 p.2 : E), x⟫_𝕜‖ ^ 2 ≤ b * ∑ i, ‖(W i).starProjection x‖ ^ 2 :=
    fun x ↦ by
      rw [Fintype.sum_sigma, Finset.mul_sum, Finset.mul_sum]
      have hloc : ∀ i, ∑ j : κ i, ‖⟪(F i j : E), x⟫_𝕜‖ ^ 2 =
          ∑ j : κ i, ‖⟪F i j, (W i).orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 := fun i ↦
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (F i j) x]
      have hnorm : ∀ i, ‖(W i).orthogonalProjectionOnto x‖ = ‖(W i).starProjection x‖ :=
        fun i ↦ by rw [(W i).starProjection_apply x, Submodule.norm_coe]
      refine ⟨Finset.sum_le_sum fun i hi ↦ ?_, Finset.sum_le_sum fun i hi ↦ ?_⟩
      · rw [hloc i, ← hnorm i]
        exact (mul_le_mul_of_nonneg_right (Finset.inf'_le A hi) (sq_nonneg _)).trans
          ((hAB i).lower_bound _)
      · rw [hloc i, ← hnorm i]
        exact ((hAB i).upper_bound _).trans
          (mul_le_mul_of_nonneg_right (Finset.le_sup' B hi) (sq_nonneg _))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, D, hCD⟩ := isFrame_iff.mp h
    refine ((isFusionFrameWithBounds_one_fintype_iff (V := W) (A := C / b) (B := D / a)).mpr
      ⟨div_pos hCD.pos_lower hb_pos,
        (div_le_div_of_nonneg_left hCD.pos_lower.le ha_pos hab).trans
          (div_le_div_of_nonneg_right hCD.lower_le_upper ha_pos.le),
        fun x ↦ ⟨?_, ?_⟩⟩).isFusionFrame
    · rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
      exact (hCD.lower_bound x).trans ((hsand x).2.trans_eq (mul_comm _ _))
    · rw [div_mul_eq_mul_div, le_div_iff₀' ha_pos]; exact (hsand x).1.trans (hCD.upper_bound x)
  · obtain ⟨C, D, hCD⟩ := isFusionFrame_iff.mp h
    refine ((hasBounds_iff (𝕜 := 𝕜) (A := a * C) (B := b * D)).mpr
      ⟨mul_pos ha_pos hCD.lower_pos, mul_le_mul hab hCD.le hCD.lower_pos.le hb_pos.le,
        fun x ↦ ⟨?_, ?_⟩⟩).isFrame
    · have hlow : C * ‖x‖ ^ 2 ≤ ∑ i, ‖(W i).starProjection x‖ ^ 2 := by
        simpa only [tsum_fintype, Pi.one_apply, one_pow, one_mul] using hCD.lower_le x
      exact (mul_assoc a C _).trans_le
        ((mul_le_mul_of_nonneg_left hlow ha_pos.le).trans (hsand x).1)
    · have hup : ∑ i, ‖(W i).starProjection x‖ ^ 2 ≤ D * ‖x‖ ^ 2 := by
        simpa only [tsum_fintype, Pi.one_apply, one_pow, one_mul] using hCD.le_upper x
      refine (hsand x).2.trans ?_
      exact (mul_le_mul_of_nonneg_left hup hb_pos.le).trans_eq (mul_assoc b D _).symm
end LocalFrameUnion

section CanonicalDual
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The canonical dual fusion frame `i ↦ (W i).map (Ring.inverse (fusionOp W 1)).toLinearMap`. -/
def canonicalDual (W : ι → Submodule 𝕜 E) (i : ι) : Submodule 𝕜 E :=
  (W i).map (Ring.inverse (fusionOp W 1)).toLinearMap

variable (𝕜) in
/-- Definitional equation for `PaperLib.FusionFrame.canonicalDual`. -/
theorem canonicalDual_def (W : ι → Submodule 𝕜 E) :
    canonicalDual 𝕜 W = fun i ↦ (W i).map (Ring.inverse (fusionOp W 1)).toLinearMap := by rfl

/-- Pointwise evaluation of `PaperLib.FusionFrame.canonicalDual`. -/
@[grind =] theorem canonicalDual_apply (W : ι → Submodule 𝕜 E) (i : ι) :
    canonicalDual 𝕜 W i = (W i).map (Ring.inverse (fusionOp W 1)).toLinearMap := by rfl
end CanonicalDual
end FusionFrame

namespace InnerProductSpace
section CanonicalDualProps
open FusionFrame
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma map_smul_id_eq_self (U : Submodule 𝕜 E) {c : 𝕜} (hc : c ≠ 0) :
    U.map (c • (1 : E →L[𝕜] E)).toLinearMap = U := by
  ext y; simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ U.smul_mem c hx,
    fun hy ↦ ⟨c⁻¹ • y, U.smul_mem c⁻¹ hy, smul_inv_smul₀ hc y⟩⟩

variable [FiniteDimensional 𝕜 E] [Fintype ι]

/-- The canonical dual of any finite-dimensional unweighted fusion frame is again an unweighted
fusion frame. -/
theorem IsFusionFrame.isFusionFrame_canonicalDual {W : ι → Submodule 𝕜 E}
    (hW : IsFusionFrame W 1) : IsFusionFrame (canonicalDual 𝕜 W) 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [isFusionFrame_one_iff_iSup_eq_top, canonicalDual_def, ← Submodule.map_iSup,
    isFusionFrame_one_iff_iSup_eq_top.mp hW, Submodule.map_top, LinearMap.range_eq_top]
  exact fun y ↦ ⟨fusionOp W 1 y, by
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] using DFunLike.congr_fun hW.inverse_comp_fusionOp y⟩

/-- Every `A`-tight unweighted fusion frame coincides with its canonical dual fusion frame. -/
theorem IsTightFusionFrameWithBound.canonicalDual_eq_self {A : ℝ} {W : ι → Submodule 𝕜 E}
    (hW : IsTightFusionFrameWithBound W 1 A) : canonicalDual 𝕜 W = W := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨hA, hS⟩ := isTightFusionFrameWithBound_one_iff_fusionOp_eq_smul_one.mp hW
  have hA0 : (A : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hA.ne'
  have hinv : (Ring.inverse (fusionOp W 1)).toLinearMap =
      ((A : 𝕜)⁻¹ • (1 : E →L[𝕜] E)).toLinearMap := by
    ext x; have hx := DFunLike.congr_fun hW.isFusionFrame.fusionOp_comp_inverse x
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hx
    have hx' : (A : 𝕜) • Ring.inverse (fusionOp W 1) x = x := by
      simpa only [smul_apply, one_apply_eq_self] using
        (DFunLike.congr_fun hS (Ring.inverse (fusionOp W 1) x)).symm.trans hx
    simpa [smul_smul, inv_mul_cancel₀ hA0] using congrArg ((A : 𝕜)⁻¹ • ·) hx'
  funext i; rw [canonicalDual_apply, hinv]; exact map_smul_id_eq_self (W i) (inv_ne_zero hA0)

/-- Every unweighted Parseval fusion frame coincides with its canonical dual fusion frame. -/
theorem IsParsevalFusionFrame.canonicalDual_eq_self {W : ι → Submodule 𝕜 E}
    (hW : IsParsevalFusionFrame W 1) : canonicalDual 𝕜 W = W :=
  hW.isTightFusionFrameWithBound.canonicalDual_eq_self
end CanonicalDualProps
end InnerProductSpace

namespace FusionFrame
section CanonicalDualOrtho
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- Every orthonormal fusion basis coincides with its canonical dual fusion frame. -/
theorem IsOrthonormalBasis.canonicalDual_eq_self {W : ι → Submodule 𝕜 E}
    (hW : IsOrthonormalBasis 𝕜 W) : canonicalDual 𝕜 W = W :=
  hW.isParsevalFusionFrame.canonicalDual_eq_self
end CanonicalDualOrtho

section Potential
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Orthogonal projection onto `V.map U` equals `U ∘L V.starProjection ∘L U.symm`. -/
theorem starProjection_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] :
    (V.map U.toLinearEquiv.toLinearMap).starProjection =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L V.starProjection ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x; exact V.starProjection_map_apply U x

/-- Fusion frame bounds are preserved under simultaneous action of a unitary equivalence `U`. -/
theorem isFusionFrameWithBounds_map_linearIsometryEquiv_iff [Finite ι] (U : E ≃ₗᵢ[𝕜] E)
    (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ) (C D : ℝ) :
    IsFusionFrameWithBounds (fun i ↦ (W i).map U.toLinearEquiv.toLinearMap) w C D ↔
      IsFusionFrameWithBounds W w C D := by
  have := Fintype.ofFinite ι
  have hsum : ∀ x : E,
      ∑ i, w i ^ 2 * ‖((W i).map U.toLinearEquiv.toLinearMap).starProjection x‖ ^ 2 =
        ∑ i, w i ^ 2 * ‖(W i).starProjection (U.symm x)‖ ^ 2 := fun x ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [(W i).starProjection_map_apply U x, U.norm_map]
  simp only [isFusionFrameWithBounds_fintype_iff, hsum]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h y ↦ by simpa [U.norm_map] using h (U y),
      fun h x ↦ by simpa [U.symm.norm_map] using h (U.symm x)⟩

/-- Being a fusion frame is preserved under simultaneous action of a unitary equivalence `U`. -/
theorem isFusionFrame_map_linearIsometryEquiv_iff [Finite ι] (U : E ≃ₗᵢ[𝕜] E)
    (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ) :
    IsFusionFrame (fun i ↦ (W i).map U.toLinearEquiv.toLinearMap) w ↔ IsFusionFrame W w := by
  simp only [isFusionFrame_iff, isFusionFrameWithBounds_map_linearIsometryEquiv_iff]

variable [FiniteDimensional 𝕜 E]

/-- The ambient trace of `U.starProjection` equals `(finrank 𝕜 U : 𝕜)`. -/
theorem trace_starProjection_eq_finrank (U : Submodule 𝕜 E) :
    LinearMap.trace 𝕜 E U.starProjection.toLinearMap = (finrank 𝕜 U : 𝕜) := by
  set b := stdOrthonormalBasis 𝕜 U
  have hidem : U.starProjection.toLinearMap ∘ₗ (LinearMap.id : E →ₗ[𝕜] E) ∘ₗ
      U.starProjection.toLinearMap = U.starProjection.toLinearMap := by
    ext x; exact Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)
  rw [← hidem, LinearMap.trace_starProjection_comp_eq_sum_inner (LinearMap.id : E →ₗ[𝕜] E) U b,
    Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.id_apply, inner_self_eq_norm_sq_to_K, Submodule.norm_coe,
        b.orthonormal.norm_eq_one i, RCLike.ofReal_one, one_pow],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The real part of the ambient trace of `U.starProjection` equals `(finrank 𝕜 U : ℝ)`. -/
theorem re_trace_starProjection_eq_finrank (U : Submodule 𝕜 E) :
    RCLike.re (LinearMap.trace 𝕜 E U.starProjection.toLinearMap) = (finrank 𝕜 U : ℝ) := by
  rw [trace_starProjection_eq_finrank, RCLike.natCast_re]

variable [Fintype ι]
variable (𝕜) in
/-- The **Casazza--Fickus fusion frame potential** `∑ i, ∑ j, Re tr(P_{W i} ∘ P_{W j})`. -/
def potential (W : ι → Submodule 𝕜 E) : ℝ :=
  ∑ i, ∑ j, RCLike.re (LinearMap.trace 𝕜 E
    ((W i).starProjection.toLinearMap ∘ₗ (W j).starProjection.toLinearMap))

variable (𝕜) in
/-- Definitional equation for `PaperLib.FusionFrame.potential`. -/
theorem potential_def :
    potential 𝕜 (E := E) (ι := ι) = fun W ↦ ∑ i, ∑ j, RCLike.re (LinearMap.trace 𝕜 E
      ((W i).starProjection.toLinearMap ∘ₗ (W j).starProjection.toLinearMap)) := by rfl

/-- Pointwise evaluation of `PaperLib.FusionFrame.potential`. -/
@[grind =] theorem potential_apply (W : ι → Submodule 𝕜 E) :
    potential 𝕜 W = ∑ i, ∑ j, RCLike.re (LinearMap.trace 𝕜 E
      ((W i).starProjection.toLinearMap ∘ₗ (W j).starProjection.toLinearMap)) := by rfl

/-- The fusion frame potential equals `Re tr(S_W ^ 2)` where `S_W = fusionOp W 1`. -/
theorem potential_eq_re_trace_fusionOp_sq (W : ι → Submodule 𝕜 E) :
    potential 𝕜 W = RCLike.re (LinearMap.trace 𝕜 E (fusionOp W 1 ∘L fusionOp W 1).toLinearMap) := by
  have hsq : (fusionOp W 1 ∘L fusionOp W 1).toLinearMap =
      ∑ i, ∑ j, ((W i).starProjection.toLinearMap ∘ₗ (W j).starProjection.toLinearMap) := by
    ext x; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, fusionOp_one,
      FunLike.coe_sum, Finset.sum_apply, map_sum, LinearMap.sum_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [potential_apply, hsq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sum, map_sum]

private lemma sum_eigenvalues_fusionOp_eq_sum_finrank [CompleteSpace E]
    (W : ι → Submodule 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) :
    ∑ k : Fin n, (isSelfAdjoint_fusionOp W 1).isSymmetric.eigenvalues hn k =
      ∑ i, (finrank 𝕜 (W i) : ℝ) := by
  have htr1 :=
    ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues (isSelfAdjoint_fusionOp W 1) hn
  have htr2 : LinearMap.trace 𝕜 E (fusionOp W 1).toLinearMap =
      ∑ i, LinearMap.trace 𝕜 E (W i).starProjection.toLinearMap := by
    rw [show (fusionOp W 1).toLinearMap = ∑ i, (W i).starProjection.toLinearMap by
      ext x; simp [fusionOp_one], map_sum]
  simpa only [map_sum, RCLike.ofReal_re, re_trace_starProjection_eq_finrank] using
    congrArg RCLike.re (htr1.symm.trans htr2)

private lemma potential_eq_sum_sq_eigenvalues [CompleteSpace E]
    (W : ι → Submodule 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) :
    potential 𝕜 W =
      ∑ k : Fin n, ((isSelfAdjoint_fusionOp W 1).isSymmetric.eigenvalues hn k) ^ 2 := by
  set hS := isSelfAdjoint_fusionOp W 1; set b := hS.isSymmetric.eigenvectorBasis hn
  rw [potential_eq_re_trace_fusionOp_sq,
    ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbk : fusionOp W 1 (b k) = (hS.isSymmetric.eigenvalues hn k : 𝕜) • b k :=
    hS.isSymmetric.apply_eigenvectorBasis hn k
  rw [ContinuousLinearMap.comp_apply, hbk, map_smul, hbk, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one k, RCLike.ofReal_one, one_pow, mul_one,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, sq]

private lemma potential_sub_bound_eq_sum_sq [CompleteSpace E]
    (W : ι → Submodule 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) (hn0 : 0 < n) :
    potential 𝕜 W - (∑ i, (finrank 𝕜 (W i) : ℝ)) ^ 2 / (n : ℝ) =
      ∑ k : Fin n, ((isSelfAdjoint_fusionOp W 1).isSymmetric.eigenvalues hn k -
        (∑ i, (finrank 𝕜 (W i) : ℝ)) / (n : ℝ)) ^ 2 := by
  set ev := (isSelfAdjoint_fusionOp W 1).isSymmetric.eigenvalues hn
  set M : ℝ := ∑ i, (finrank 𝕜 (W i) : ℝ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hexp : ∑ k : Fin n, (ev k - M / (n : ℝ)) ^ 2 =
      (∑ k : Fin n, ev k ^ 2) - 2 * (M / (n : ℝ)) * M + (n : ℝ) * (M / (n : ℝ)) ^ 2 := by
    simp_rw [show ∀ k : Fin n, (ev k - M / (n : ℝ)) ^ 2 =
      ev k ^ 2 - 2 * (M / (n : ℝ)) * ev k + (M / (n : ℝ)) ^ 2 from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_eigenvalues_fusionOp_eq_sum_finrank W hn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [potential_eq_sum_sq_eigenvalues W hn, hexp]; field_simp [hn_ne]; ring

/-- The fusion frame potential is nonnegative. -/
theorem potential_nonneg (W : ι → Submodule 𝕜 E) : 0 ≤ potential 𝕜 W := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [potential_eq_sum_sq_eigenvalues W rfl]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Casazza--Fickus fusion frame potential lower bound.** -/
theorem sq_sum_finrank_div_finrank_le_potential (W : ι → Submodule 𝕜 E) :
    (∑ i, (finrank 𝕜 (W i) : ℝ)) ^ 2 / (finrank 𝕜 E : ℝ) ≤ potential 𝕜 W := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with hn0 | hn_pos
  · rw [hn0, Nat.cast_zero, div_zero]; exact potential_nonneg W
  · have hge : 0 ≤ potential 𝕜 W - (∑ i, (finrank 𝕜 (W i) : ℝ)) ^ 2 / (finrank 𝕜 E : ℝ) := by
      rw [potential_sub_bound_eq_sum_sq W rfl hn_pos]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

private lemma fusionOp_eq_smul_one_iff_forall_eigenvalues [CompleteSpace E]
    (W : ι → Submodule 𝕜 E) {n : ℕ} (hn : finrank 𝕜 E = n) (c : ℝ) :
    fusionOp W 1 = (c : 𝕜) • (1 : E →L[𝕜] E) ↔
      ∀ k : Fin n, (isSelfAdjoint_fusionOp W 1).isSymmetric.eigenvalues hn k = c := by
  set hS := isSelfAdjoint_fusionOp W 1; set b := hS.isSymmetric.eigenvectorBasis hn
  refine ⟨fun heq k ↦ ?_, fun hall ↦ ?_⟩
  · have hbk : fusionOp W 1 (b k) = (hS.isSymmetric.eigenvalues hn k : 𝕜) • b k :=
      hS.isSymmetric.apply_eigenvectorBasis hn k
    have hbk' : fusionOp W 1 (b k) = (c : 𝕜) • b k := by rw [heq, smul_apply, one_apply_eq_self]
    exact RCLike.ofReal_inj.mp (smul_left_injective 𝕜 (b.orthonormal.ne_zero k)
      (hbk.symm.trans hbk'))
  · ext x; rw [← b.sum_repr x, map_sum, smul_apply, one_apply_eq_self, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbk : fusionOp W 1 (b k) = (c : 𝕜) • b k := by
      rw [← hall k]; exact hS.isSymmetric.apply_eigenvectorBasis hn k
    rw [map_smul, hbk, smul_comm]

/-- **Casazza--Fickus operator equality characterization** on `[Nontrivial E]`. -/
theorem potential_eq_sq_sum_finrank_div_finrank_iff_fusionOp [Nontrivial E]
    (W : ι → Submodule 𝕜 E) :
    potential 𝕜 W = (∑ i, (finrank 𝕜 (W i) : ℝ)) ^ 2 / (finrank 𝕜 E : ℝ) ↔
      fusionOp W 1 =
        (((∑ i, (finrank 𝕜 (W i) : ℝ)) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [← sub_eq_zero, potential_sub_bound_eq_sum_sq W rfl Module.finrank_pos,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    fusionOp_eq_smul_one_iff_forall_eigenvalues W rfl]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- **Casazza--Fickus tight-frame equality characterization** when `∃ i, W i ≠ ⊥`. -/
theorem potential_eq_sq_sum_finrank_div_finrank_iff_exists_isTightFusionFrameWithBound
    [Nontrivial E] {W : ι → Submodule 𝕜 E} (hW : ∃ i, W i ≠ ⊥) :
    potential 𝕜 W = (∑ i, (finrank 𝕜 (W i) : ℝ)) ^ 2 / (finrank 𝕜 E : ℝ) ↔
      ∃ A, IsTightFusionFrameWithBound W 1 A := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hn_pos : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨i₀, hi₀⟩ := hW
  have hM_pos : 0 < ∑ i, (finrank 𝕜 (W i) : ℝ) :=
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hi₀))).trans_le
      (Finset.single_le_sum (f := fun i ↦ (finrank 𝕜 (W i) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀))
  rw [potential_eq_sq_sum_finrank_div_finrank_iff_fusionOp]
  refine ⟨fun hS ↦ ⟨(∑ i, (finrank 𝕜 (W i) : ℝ)) / (finrank 𝕜 E : ℝ),
    isTightFusionFrameWithBound_one_iff_fusionOp_eq_smul_one.mpr ⟨div_pos hM_pos hn_pos, hS⟩⟩,
    fun ⟨A, hA⟩ ↦ ?_⟩
  obtain ⟨_, hSA⟩ := isTightFusionFrameWithBound_one_iff_fusionOp_eq_smul_one.mp hA
  have hsum := sum_eigenvalues_fusionOp_eq_sum_finrank W rfl
  simp only [(fusionOp_eq_smul_one_iff_forall_eigenvalues W rfl A).mp hSA, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rwa [← (eq_div_iff hn_pos.ne').mpr (mul_comm A _ ▸ hsum)]

/-- Unitary invariance of the Casazza--Fickus fusion frame potential. -/
theorem potential_map_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] E) (W : ι → Submodule 𝕜 E) :
    potential 𝕜 (fun i ↦ (W i).map U.toLinearEquiv.toLinearMap) = potential 𝕜 W := by
  simp only [potential_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hconj : ((W i).map U.toLinearEquiv.toLinearMap).starProjection.toLinearMap ∘ₗ
        ((W j).map U.toLinearEquiv.toLinearMap).starProjection.toLinearMap =
      U.toLinearEquiv.toLinearMap ∘ₗ
        (((W i).starProjection.toLinearMap ∘ₗ (W j).starProjection.toLinearMap) ∘ₗ
          U.symm.toLinearEquiv.toLinearMap) := by
    ext x; simp [(W i).starProjection_map_apply U, (W j).starProjection_map_apply U]
  have hid : (((W i).starProjection.toLinearMap ∘ₗ (W j).starProjection.toLinearMap) ∘ₗ
      U.symm.toLinearEquiv.toLinearMap) ∘ₗ U.toLinearEquiv.toLinearMap =
      (W i).starProjection.toLinearMap ∘ₗ (W j).starProjection.toLinearMap := by ext x; simp
  rw [hconj, LinearMap.trace_comp_comm', hid]
end Potential
end FusionFrame

namespace InnerProductSpace
section PotentialFrame
open FusionFrame
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- **Casazza--Fickus theorem for unweighted fusion frames** on `[Nontrivial E]`. -/
theorem IsFusionFrame.potential_eq_sq_sum_finrank_div_finrank_iff [Nontrivial E]
    {W : ι → Submodule 𝕜 E} (hW : IsFusionFrame W 1) :
    potential 𝕜 W = (∑ i, (finrank 𝕜 (W i) : ℝ)) ^ 2 / (finrank 𝕜 E : ℝ) ↔
      ∃ A, IsTightFusionFrameWithBound W 1 A := by
  refine potential_eq_sq_sum_finrank_div_finrank_iff_exists_isTightFusionFrameWithBound ?_
  by_contra hbot; push Not at hbot
  have htop := isFusionFrame_one_iff_iSup_eq_top.mp hW
  simp only [hbot, iSup_bot] at htop; exact bot_ne_top htop
end PotentialFrame
end InnerProductSpace

namespace FusionFrame
section Witnesses
/-- Orthonormal fusion basis (`xy`-plane and `z`-axis) of `EuclideanSpace ℝ (Fin 3)`. -/
def orthoBasisFinThree : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ![(ℝ ∙ EuclideanSpace.single 2 1)ᗮ, ℝ ∙ EuclideanSpace.single 2 1]

/-- Definitional equation for `PaperLib.FusionFrame.orthoBasisFinThree`. -/
theorem orthoBasisFinThree_def : orthoBasisFinThree =
    ![(ℝ ∙ EuclideanSpace.single 2 1)ᗮ, ℝ ∙ EuclideanSpace.single 2 1] := by rfl

/-- Non-tight fusion frame (`xy`-plane and `yz`-plane) of `EuclideanSpace ℝ (Fin 3)`. -/
def coordPlanesFinThree : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ![(ℝ ∙ EuclideanSpace.single 2 1)ᗮ, (ℝ ∙ EuclideanSpace.single 0 1)ᗮ]

/-- Definitional equation for `PaperLib.FusionFrame.coordPlanesFinThree`. -/
theorem coordPlanesFinThree_def : coordPlanesFinThree =
    ![(ℝ ∙ EuclideanSpace.single 2 1)ᗮ, (ℝ ∙ EuclideanSpace.single 0 1)ᗮ] := by rfl

private lemma norm_single_finThree (k : Fin 3) : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one k

private lemma finrank_span_single_finThree (k : Fin 3) :
    finrank ℝ (ℝ ∙ EuclideanSpace.single k (1 : ℝ)) = 1 :=
  finrank_span_singleton fun h ↦ by
    have h1 := norm_single_finThree k; rw [h, norm_zero] at h1; exact zero_ne_one h1

private lemma finrank_orth_single_finThree (k : Fin 3) :
    finrank ℝ (ℝ ∙ EuclideanSpace.single k (1 : ℝ))ᗮ = 2 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ EuclideanSpace.single k (1 : ℝ))
  rw [finrank_span_single_finThree k, finrank_euclideanSpace_fin] at h; omega

private lemma norm_starProjection_orth_single_sq (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(ℝ ∙ EuclideanSpace.single k (1 : ℝ))ᗮ.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - (x k) ^ 2 := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection x
    (ℝ ∙ EuclideanSpace.single k (1 : ℝ))
  have hproj : ‖(ℝ ∙ EuclideanSpace.single k (1 : ℝ)).starProjection x‖ ^ 2 = (x k) ^ 2 := by
    rw [Submodule.starProjection_unit_singleton ℝ (norm_single_finThree k) x, norm_smul,
      norm_single_finThree k, mul_one, Real.norm_eq_abs, sq_abs]
    simp [EuclideanSpace.inner_single_left]
  linarith

private lemma orthoBasisFinThree_all :
    IsOrthonormalBasis ℝ orthoBasisFinThree ∧ IsFusionFrame orthoBasisFinThree 1 ∧
      potential ℝ orthoBasisFinThree = 3 ∧
      potential ℝ orthoBasisFinThree =
        (∑ i : Fin 2, (finrank ℝ (orthoBasisFinThree i) : ℝ)) ^ 2 /
          (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) := by
  set zAx : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ EuclideanSpace.single 2 1
  have horth : IsOrthonormalBasis ℝ orthoBasisFinThree := by
    refine isOrthonormalBasis_iff.mpr ⟨fun i j hij ↦ ?_, eq_top_iff.mpr ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact zAx.isOrtho_orthogonal_left
      · exact zAx.isOrtho_orthogonal_right
      · exact absurd rfl hij
    · rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := zAx)]
      exact sup_le (le_iSup orthoBasisFinThree 1) (le_iSup orthoBasisFinThree 0)
  have hpot : potential ℝ orthoBasisFinThree = 3 := by
    rw [potential_eq_re_trace_fusionOp_sq, horth.fusionOp_one_eq_one,
      show ((1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∘L 1).toLinearMap =
        LinearMap.id by ext x; simp, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨horth, horth.isFusionFrame, hpot, ?_⟩
  rw [hpot, Fin.sum_univ_two, finrank_euclideanSpace_fin,
    show finrank ℝ (orthoBasisFinThree 0) = 2 from finrank_orth_single_finThree 2,
    show finrank ℝ (orthoBasisFinThree 1) = 1 from finrank_span_single_finThree 2]
  norm_num

/-- `orthoBasisFinThree` is an orthonormal fusion basis of `ℝ³`. -/
theorem isOrthonormalBasis_orthoBasisFinThree : IsOrthonormalBasis ℝ orthoBasisFinThree :=
  orthoBasisFinThree_all.1

/-- `(orthoBasisFinThree, 1)` is an unweighted fusion frame on `ℝ³`. -/
theorem isFusionFrame_orthoBasisFinThree : IsFusionFrame orthoBasisFinThree 1 :=
  orthoBasisFinThree_all.2.1

/-- The fusion frame potential of `orthoBasisFinThree` equals `3`. -/
theorem potential_orthoBasisFinThree : potential ℝ orthoBasisFinThree = 3 :=
  orthoBasisFinThree_all.2.2.1

/-- `orthoBasisFinThree` attains equality in the Casazza--Fickus potential lower bound. -/
theorem potential_orthoBasisFinThree_eq_bound :
    potential ℝ orthoBasisFinThree =
      (∑ i : Fin 2, (finrank ℝ (orthoBasisFinThree i) : ℝ)) ^ 2 /
        (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) :=
  orthoBasisFinThree_all.2.2.2

private lemma coordPlanesFinThree_all :
    IsFusionFrameWithBounds coordPlanesFinThree 1 1 2 ∧ IsFusionFrame coordPlanesFinThree 1 ∧
      (¬ ∃ A, IsTightFusionFrameWithBound coordPlanesFinThree 1 A) ∧
      (16 / 3 : ℝ) < potential ℝ coordPlanesFinThree ∧
      (∑ i : Fin 2, (finrank ℝ (coordPlanesFinThree i) : ℝ)) ^ 2 /
        (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < potential ℝ coordPlanesFinThree := by
  have hbds : IsFusionFrameWithBounds coordPlanesFinThree 1 1 2 :=
    isFusionFrameWithBounds_one_fintype_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ by
      rw [Fin.sum_univ_two, show ‖(coordPlanesFinThree 0).starProjection x‖ ^ 2 =
        ‖x‖ ^ 2 - (x 2) ^ 2 from norm_starProjection_orth_single_sq 2 x,
        show ‖(coordPlanesFinThree 1).starProjection x‖ ^ 2 =
        ‖x‖ ^ 2 - (x 0) ^ 2 from norm_starProjection_orth_single_sq 0 x]
      have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs, add_assoc]
      rw [hnorm]
      exact ⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]⟩⟩
  have hnt : ¬ ∃ A, IsTightFusionFrameWithBound coordPlanesFinThree 1 A := fun ⟨A, hA⟩ ↦ by
    have he0 := (isTightFusionFrameWithBound_one_fintype_iff.mp hA).2 (EuclideanSpace.single 0 1)
    have he1 := (isTightFusionFrameWithBound_one_fintype_iff.mp hA).2 (EuclideanSpace.single 1 1)
    rw [Fin.sum_univ_two, coordPlanesFinThree_def] at he0 he1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_starProjection_orth_single_sq, norm_single_finThree, EuclideanSpace.single,
      PiLp.single_apply] at he0 he1
    norm_num at he0 he1; linarith
  have hlt : (∑ i : Fin 2, (finrank ℝ (coordPlanesFinThree i) : ℝ)) ^ 2 /
      (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < potential ℝ coordPlanesFinThree :=
    lt_of_le_of_ne (sq_sum_finrank_div_finrank_le_potential _)
      (Ne.symm (hbds.isFusionFrame.potential_eq_sq_sum_finrank_div_finrank_iff.not.mpr hnt))
  have h16 : (∑ i : Fin 2, (finrank ℝ (coordPlanesFinThree i) : ℝ)) ^ 2 /
      (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 16 / 3 := by
    rw [Fin.sum_univ_two, finrank_euclideanSpace_fin,
      show finrank ℝ (coordPlanesFinThree 0) = 2 from finrank_orth_single_finThree 2,
      show finrank ℝ (coordPlanesFinThree 1) = 2 from finrank_orth_single_finThree 0]
    norm_num
  exact ⟨hbds, hbds.isFusionFrame, hnt, h16 ▸ hlt, hlt⟩

/-- `(coordPlanesFinThree, 1)` has unweighted fusion frame bounds `(1, 2)`. -/
theorem isFusionFrameWithBounds_coordPlanesFinThree :
    IsFusionFrameWithBounds coordPlanesFinThree 1 1 2 := coordPlanesFinThree_all.1

/-- `(coordPlanesFinThree, 1)` is an unweighted fusion frame on `ℝ³`. -/
theorem isFusionFrame_coordPlanesFinThree : IsFusionFrame coordPlanesFinThree 1 :=
  coordPlanesFinThree_all.2.1

/-- `(coordPlanesFinThree, 1)` is not `A`-tight for any `A : ℝ`. -/
theorem not_isTightFusionFrameWithBound_coordPlanesFinThree :
    ¬ ∃ A, IsTightFusionFrameWithBound coordPlanesFinThree 1 A := coordPlanesFinThree_all.2.2.1

/-- The potential of `coordPlanesFinThree` strictly exceeds `16 / 3`. -/
theorem lt_potential_coordPlanesFinThree : (16 / 3 : ℝ) < potential ℝ coordPlanesFinThree :=
  coordPlanesFinThree_all.2.2.2.1

/-- The potential of `coordPlanesFinThree` strictly exceeds its Casazza--Fickus lower bound. -/
theorem bound_lt_potential_coordPlanesFinThree :
    (∑ i : Fin 2, (finrank ℝ (coordPlanesFinThree i) : ℝ)) ^ 2 /
      (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < potential ℝ coordPlanesFinThree :=
  coordPlanesFinThree_all.2.2.2.2
end Witnesses
end FusionFrame

end PaperLib
end
