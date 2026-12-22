module

public import PaperLib.Analysis.InnerProductSpace.FrameAlgorithm
public import PaperLib.Analysis.SeipSamplingInterpolation.DynamicalFrameEquivalence
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Hilbert Frame Operator Bounds, Canonical Dual Inner Products, and Surjective Operator Images

Operator-theoretic properties of Hilbert frames over an arbitrary `RCLike` scalar field `𝕜`:
canonical dual inner product bounds `0 ≤ Re ⟪S_v⁻¹ v_i, v_i⟫ ≤ 1` with biorthogonality at
equality, canonical duals of tight frames, quantitative and qualitative preservation of Hilbert
frames under surjective bounded linear operators, and sharpness examples on
`EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- Canonical dual inner products & tight-frame duals (`InnerProductSpace`):
  `IsHilbertFrame.re_inner_dualFamily_nonneg`, `IsHilbertFrame.inner_dualFamily_self_eq_re`,
  `IsHilbertFrame.re_inner_dualFamily_le_one`,
  `IsHilbertFrame.inner_eq_zero_of_re_inner_dualFamily_eq_one`, `IsTightFrame.dualFamily_apply`,
  `IsTightFrame.re_inner_dualFamily_eq`.
- Bounded linear operator images (`InnerProductSpace`):
  `IsHilbertFrame.comp_clm_of_preimage_norm_le`, `IsHilbertFrame.comp_clm_of_surjective`,
  `IsHilbertFrame.surjective_of_isHilbertFrame_comp`,
  `IsHilbertFrame.exists_isHilbertFrame_comp_clm_iff_surjective`.
- Sharpness examples on `EuclideanSpace ℂ (Fin 2)` (`InnerProductSpace`):
  `exists_dualFamily_inner_sharpness_euclideanFinTwo`,
  `exists_frame_clm_surjective_sharpness_euclideanFinTwo`.

## References

* Ole Christensen, Marzieh Hasannasab, Friedrich Philipp, Diana Stoeva, *The mystery of Carleson
  frames*, arXiv:2312.11978 (2023) (source licensed under CC0 1.0).
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace InnerProductSpace

/-! ### Canonical dual inner product bounds and tight-frame operators -/

section DualInnerProduct

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- For every element `v i` of a Hilbert frame, the real part of the canonical dual inner product
`⟪hf.dualFamily i, v i⟫_𝕜` is nonnegative. -/
theorem IsHilbertFrame.re_inner_dualFamily_nonneg {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (i : ι) : 0 ≤ RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB : 0 < B := hA.trans_le hAB
  rw [hf.dualFamily_apply]
  exact (mul_nonneg (inv_nonneg.mpr hB.le) (sq_nonneg ‖v i‖)).trans
    (hf.re_inner_frameEquiv_symm_bounds (v i)).1

/-- Self-adjointness of `S_v⁻¹` makes `⟪hf.dualFamily i, v i⟫_𝕜` real: it equals the scalar cast
of its real part. -/
theorem IsHilbertFrame.inner_dualFamily_self_eq_re {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (i : ι) :
    ⟪hf.dualFamily i, v i⟫_𝕜 = ((RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 : ℝ) : 𝕜) := by
  refine (RCLike.conj_eq_iff_re.mp ?_).symm
  rw [inner_conj_symm, hf.inner_dualFamily_left, hf.dualFamily_apply]

private lemma tsum_norm_inner_dualFamily_eq_re {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (i : ι) :
    (∑' j, ‖⟪v j, hf.dualFamily i⟫_𝕜‖ ^ 2) = RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 := by
  calc (∑' j, ‖⟪v j, hf.dualFamily i⟫_𝕜‖ ^ 2)
      = RCLike.re ⟪hf.isBesselFamily.frameCLM (hf.dualFamily i), hf.dualFamily i⟫_𝕜 :=
        (hf.isBesselFamily.re_inner_frameCLM_self (hf.dualFamily i)).symm
    _ = RCLike.re ⟪v i, hf.dualFamily i⟫_𝕜 := by
        rw [hf.dualFamily_apply, hf.frameCLM_frameEquiv_symm]
    _ = RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 := inner_re_symm (v i) (hf.dualFamily i)

/-- **Canonical dual diagonal bound**: for every element `v i` of a Hilbert frame,
`RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 ≤ 1`. -/
theorem IsHilbertFrame.re_inner_dualFamily_le_one {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (i : ι) : RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 ≤ 1 := by
  set t : ℝ := RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜
  have ht0 : 0 ≤ t := hf.re_inner_dualFamily_nonneg i
  have hle_tsum : ‖⟪v i, hf.dualFamily i⟫_𝕜‖ ^ 2 ≤ t := by
    rw [show t = ∑' j, ‖⟪v j, hf.dualFamily i⟫_𝕜‖ ^ 2 from
      (tsum_norm_inner_dualFamily_eq_re hf i).symm]
    exact (hf.isBesselFamily.summable (hf.dualFamily i)).le_tsum i fun _ _ ↦ sq_nonneg _
  have ht_sq : t ^ 2 ≤ ‖⟪v i, hf.dualFamily i⟫_𝕜‖ ^ 2 := by
    have habs : |RCLike.re ⟪v i, hf.dualFamily i⟫_𝕜| ≤ ‖⟪v i, hf.dualFamily i⟫_𝕜‖ :=
      RCLike.abs_re_le_norm _
    have hsq := sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr habs
    simpa [t, inner_re_symm, sq_abs] using hsq
  nlinarith

/-- **Biorthogonality at equality**: if `RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 = 1`, then the
canonical dual vector `hf.dualFamily i` is orthogonal to `v j` for every `j ≠ i`. -/
theorem IsHilbertFrame.inner_eq_zero_of_re_inner_dualFamily_eq_one {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {i j : ι} (heq : RCLike.re ⟪hf.dualFamily i, v i⟫_𝕜 = 1)
    (hij : j ≠ i) : ⟪v j, hf.dualFamily i⟫_𝕜 = 0 := by
  classical
  have htsum : (∑' k, ‖⟪v k, hf.dualFamily i⟫_𝕜‖ ^ 2) = 1 := by
    rw [tsum_norm_inner_dualFamily_eq_re hf i, heq]
  have hi_ge : (1 : ℝ) ≤ ‖⟪v i, hf.dualFamily i⟫_𝕜‖ ^ 2 := by
    have hre : (1 : ℝ) = RCLike.re ⟪v i, hf.dualFamily i⟫_𝕜 := by
      rw [inner_re_symm, heq]
    have habs : (1 : ℝ) ≤ ‖⟪v i, hf.dualFamily i⟫_𝕜‖ := by
      rw [hre]; exact RCLike.re_le_norm _
    nlinarith
  have hsum_pair :
      ‖⟪v i, hf.dualFamily i⟫_𝕜‖ ^ 2 + ‖⟪v j, hf.dualFamily i⟫_𝕜‖ ^ 2 ≤ 1 := by
    rw [← htsum]
    have hfin := (hf.isBesselFamily.summable (hf.dualFamily i)).sum_le_tsum ({i, j} : Finset ι)
      fun _ _ ↦ sq_nonneg _
    rwa [Finset.sum_pair hij.symm] at hfin
  have hj_sq : ‖⟪v j, hf.dualFamily i⟫_𝕜‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖⟪v j, hf.dualFamily i⟫_𝕜‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)

/-- The canonical dual family of an `A`-tight frame is `i ↦ (A⁻¹ : 𝕜) • v i`. -/
theorem IsTightFrame.dualFamily_apply {v : ι → H} {A : ℝ} (ht : IsTightFrame 𝕜 v A) (i : ι) :
    (isTightFrame_iff.mp ht).dualFamily i = (A⁻¹ : 𝕜) • v i := by
  rw [(isTightFrame_iff.mp ht).dualFamily_apply, ht.frameEquiv_symm_apply, RCLike.ofReal_inv]

/-- For an `A`-tight frame, `RCLike.re ⟪\tilde{v}_i, v_i⟫_𝕜 = A⁻¹ * ‖v i‖ ^ 2`. -/
theorem IsTightFrame.re_inner_dualFamily_eq {v : ι → H} {A : ℝ} (ht : IsTightFrame 𝕜 v A) (i : ι) :
    RCLike.re ⟪(isTightFrame_iff.mp ht).dualFamily i, v i⟫_𝕜 = A⁻¹ * ‖v i‖ ^ 2 := by
  rw [ht.dualFamily_apply, inner_smul_left, ← RCLike.ofReal_inv, RCLike.conj_ofReal,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

end DualInnerProduct

/-! ### Images of Hilbert frames under bounded linear operators and equivalences -/

section OperatorImage

variable {𝕜 H H' ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']

private lemma inv_mul_norm_le_norm_adjoint_of_preimage_norm_le (T : H →L[𝕜] H') {K : ℝ}
    (hK : 0 < K) (hpre : ∀ y : H', ∃ x : H, T x = y ∧ ‖x‖ ≤ K * ‖y‖) (y : H') :
    K⁻¹ * ‖y‖ ≤ ‖T.adjoint y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨x, hTx, hxnorm⟩ := hpre y
  have hinner : ‖y‖ * ‖y‖ ≤ ‖y‖ * (K * ‖T.adjoint y‖) := by
    calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := (sq ‖y‖).symm
      _ = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) y).symm
      _ = RCLike.re ⟪T x, y⟫_𝕜 := by rw [hTx]
      _ = RCLike.re ⟪x, T.adjoint y⟫_𝕜 := by rw [T.adjoint_inner_right]
      _ ≤ ‖x‖ * ‖T.adjoint y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (K * ‖y‖) * ‖T.adjoint y‖ := mul_le_mul_of_nonneg_right hxnorm (norm_nonneg _)
      _ = ‖y‖ * (K * ‖T.adjoint y‖) := by ring
  exact (inv_mul_le_iff₀ hK).mpr (le_of_mul_le_mul_left hinner hy_pos)

/-- **Quantitative bounded-preimage frame transfer**: if `v` is an `(A, B)`-Hilbert frame and
`T : H →L[𝕜] H'` admits preimages of norm at most `K * ‖y‖` (`K > 0`), then `i ↦ T (v i)` is a
Hilbert frame with explicit bounds `(A * K⁻¹ ^ 2, max (A * K⁻¹ ^ 2) (B * ‖T‖ ^ 2))`. -/
theorem IsHilbertFrame.comp_clm_of_preimage_norm_le {v : ι → H} {A B K : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (T : H →L[𝕜] H') (hK : 0 < K)
    (hpre : ∀ y : H', ∃ x : H, T x = y ∧ ‖x‖ ≤ K * ‖y‖) :
    IsHilbertFrame 𝕜 (fun i ↦ T (v i)) (A * K⁻¹ ^ 2) (max (A * K⁻¹ ^ 2) (B * ‖T‖ ^ 2)) := by
  obtain ⟨hA, hAB, hbound⟩ := isHilbertFrame_iff.mp hf
  have hB_nonneg : 0 ≤ B := (hA.trans_le hAB).le
  refine isHilbertFrame_iff.mpr ⟨by positivity, le_max_left _ _, fun y ↦ ?_⟩
  have hinner_eq : (fun i ↦ ‖⟪T (v i), y⟫_𝕜‖ ^ 2) = fun i ↦ ‖⟪v i, T.adjoint y⟫_𝕜‖ ^ 2 := by
    ext i; rw [T.adjoint_inner_right]
  rw [hinner_eq]
  obtain ⟨hsum, hlow, hup⟩ := hbound (T.adjoint y)
  refine ⟨hsum, ?_, ?_⟩
  · have hadj_low : K⁻¹ * ‖y‖ ≤ ‖T.adjoint y‖ :=
      inv_mul_norm_le_norm_adjoint_of_preimage_norm_le T hK hpre y
    have hadj_sq : K⁻¹ ^ 2 * ‖y‖ ^ 2 ≤ ‖T.adjoint y‖ ^ 2 := by
      calc K⁻¹ ^ 2 * ‖y‖ ^ 2 = (K⁻¹ * ‖y‖) ^ 2 := by ring
        _ ≤ ‖T.adjoint y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hadj_low 2
    calc A * K⁻¹ ^ 2 * ‖y‖ ^ 2 = A * (K⁻¹ ^ 2 * ‖y‖ ^ 2) := by ring
      _ ≤ A * ‖T.adjoint y‖ ^ 2 := mul_le_mul_of_nonneg_left hadj_sq hA.le
      _ ≤ ∑' i, ‖⟪v i, T.adjoint y⟫_𝕜‖ ^ 2 := hlow
  · have hadj_up : ‖T.adjoint y‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖y‖ ^ 2 := by
      have hnorm : ‖T.adjoint y‖ ≤ ‖T‖ * ‖y‖ := by
        simpa [LinearIsometryEquiv.norm_map] using T.adjoint.le_opNorm y
      calc ‖T.adjoint y‖ ^ 2 ≤ (‖T‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ‖T‖ ^ 2 * ‖y‖ ^ 2 := mul_pow ‖T‖ ‖y‖ 2
    calc (∑' i, ‖⟪v i, T.adjoint y⟫_𝕜‖ ^ 2) ≤ B * ‖T.adjoint y‖ ^ 2 := hup
      _ ≤ B * (‖T‖ ^ 2 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hadj_up hB_nonneg
      _ = (B * ‖T‖ ^ 2) * ‖y‖ ^ 2 := by ring
      _ ≤ max (A * K⁻¹ ^ 2) (B * ‖T‖ ^ 2) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖y‖)

/-- **Surjective operator image of a Hilbert frame**: if `v` is a Hilbert frame for `H` and
`T : H →L[𝕜] H'` is surjective, then `i ↦ T (v i)` is a Hilbert frame for `H'`. -/
theorem IsHilbertFrame.comp_clm_of_surjective {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (T : H →L[𝕜] H') (hT : Function.Surjective T) :
    ∃ A' B' : ℝ, IsHilbertFrame 𝕜 (fun i ↦ T (v i)) A' B' := by
  obtain ⟨K, hK, hpre⟩ := T.exists_preimage_norm_le hT
  exact ⟨A * K⁻¹ ^ 2, max (A * K⁻¹ ^ 2) (B * ‖T‖ ^ 2),
    hf.comp_clm_of_preimage_norm_le T hK hpre⟩

/-- **Necessity of surjectivity**: if `v` is a Hilbert frame for `H` and `i ↦ T (v i)` is a
Hilbert frame for `H'`, then `T : H →L[𝕜] H'` must be surjective. -/
theorem IsHilbertFrame.surjective_of_isHilbertFrame_comp {v : ι → H} {A B A' B' : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (T : H →L[𝕜] H')
    (hTf : IsHilbertFrame 𝕜 (fun i ↦ T (v i)) A' B') : Function.Surjective T := by
  intro y
  let c := hTf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM y
  refine ⟨hf.isBesselFamily.synthesisCLM c, ?_⟩
  have hTsum : HasSum (fun i ↦ c i • T (v i)) (T (hf.isBesselFamily.synthesisCLM c)) := by
    simpa only [map_smul] using T.hasSum (hf.isBesselFamily.hasSum_synthesisCLM c)
  have hysum : HasSum (fun i ↦ c i • T (v i)) y := by
    simpa only [c, hTf.synthesisCLM_dualFamily_analysisCLM y] using
      hTf.isBesselFamily.hasSum_synthesisCLM c
  exact hTsum.unique hysum

/-- **Surjective operator characterization of frame images**: for a Hilbert frame `v` of `H` and a
bounded linear map `T : H →L[𝕜] H'`, the image family `i ↦ T (v i)` is a Hilbert frame for `H'`
if and only if `T` is surjective. -/
theorem IsHilbertFrame.exists_isHilbertFrame_comp_clm_iff_surjective {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (T : H →L[𝕜] H') :
    (∃ A' B' : ℝ, IsHilbertFrame 𝕜 (fun i ↦ T (v i)) A' B') ↔ Function.Surjective T :=
  ⟨fun ⟨_, _, hTf⟩ ↦ hf.surjective_of_isHilbertFrame_comp T hTf, hf.comp_clm_of_surjective T⟩

end OperatorImage

/-! ### Sharpness examples on `EuclideanSpace ℂ (Fin 2)` -/

section Examples

private def stdBasisFinTwo : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

private lemma isTightFrame_stdBasisFinTwo : IsTightFrame ℂ stdBasisFinTwo 1 := by
  refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  have htsum : (∑' i : Fin 2, ‖⟪stdBasisFinTwo i, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [stdBasisFinTwo, PiLp.inner_apply, Fin.sum_univ_two]
  exact ⟨Summable.of_finite, by rw [htsum, one_mul], by rw [htsum, one_mul]⟩

private lemma norm_stdBasisFinTwo (i : Fin 2) : ‖stdBasisFinTwo i‖ = 1 := by
  fin_cases i <;> simp [stdBasisFinTwo, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma norm_sq_eq_sum_inner_stdBasisFinTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖⟪x, stdBasisFinTwo 0⟫_ℂ‖ ^ 2 + ‖⟪x, stdBasisFinTwo 1⟫_ℂ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [stdBasisFinTwo, PiLp.inner_apply, Fin.sum_univ_two]

/-- **Sharpness of the canonical dual inner product bound** on `EuclideanSpace ℂ (Fin 2)`:
1. On the standard orthonormal basis (`(1, 1)`-Hilbert frame), equality
   `RCLike.re ⟪hf.dualFamily i, v i⟫_ℂ = 1` holds for every `i : Fin 2`;
2. On the redundant Mercedes-Benz `(3 / 2)`-tight frame, the three canonical dual inner products
   sum to `2`, so there exists `i : Fin 3` with
   `RCLike.re ⟪hm.dualFamily i, mercedesBenzFrame i⟫_ℂ < 1`. -/
theorem exists_dualFamily_inner_sharpness_euclideanFinTwo :
    (∃ (v : Fin 2 → EuclideanSpace ℂ (Fin 2)) (hf : IsHilbertFrame ℂ v 1 1),
      ∀ i : Fin 2, RCLike.re ⟪hf.dualFamily i, v i⟫_ℂ = 1) ∧
    (∃ hm : IsHilbertFrame ℂ mercedesBenzFrame (3 / 2) (3 / 2),
      (∑ i : Fin 3, RCLike.re ⟪hm.dualFamily i, mercedesBenzFrame i⟫_ℂ) = 2 ∧
      ∃ i : Fin 3, RCLike.re ⟪hm.dualFamily i, mercedesBenzFrame i⟫_ℂ < 1) := by
  have hm : IsHilbertFrame ℂ mercedesBenzFrame (3 / 2) (3 / 2) :=
    isTightFrame_iff.mp isTightFrame_mercedesBenzFrame
  refine ⟨⟨stdBasisFinTwo, isTightFrame_iff.mp isTightFrame_stdBasisFinTwo, fun i ↦ ?_⟩,
    ⟨hm, ?_⟩⟩
  · rw [isTightFrame_stdBasisFinTwo.re_inner_dualFamily_eq i, norm_stdBasisFinTwo i]
    norm_num
  · have hsum_eval : ∀ x : EuclideanSpace ℂ (Fin 2),
        (∑ i : Fin 3, ‖⟪mercedesBenzFrame i, x⟫_ℂ‖ ^ 2) = (3 / 2) * ‖x‖ ^ 2 := fun x ↦ by
      obtain ⟨_, _, hbound⟩ := isHilbertFrame_iff.mp hm
      have hx := hbound x
      rw [tsum_fintype] at hx
      exact le_antisymm hx.2.2 hx.2.1
    have hsum_norm : ∑ i : Fin 3, ‖mercedesBenzFrame i‖ ^ 2 = 3 := by
      have hsplit : ∑ i : Fin 3, ‖mercedesBenzFrame i‖ ^ 2 =
          (∑ i : Fin 3, ‖⟪mercedesBenzFrame i, stdBasisFinTwo 0⟫_ℂ‖ ^ 2) +
            (∑ i : Fin 3, ‖⟪mercedesBenzFrame i, stdBasisFinTwo 1⟫_ℂ‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ norm_sq_eq_sum_inner_stdBasisFinTwo _
      rw [hsplit, hsum_eval (stdBasisFinTwo 0), hsum_eval (stdBasisFinTwo 1),
        norm_stdBasisFinTwo 0, norm_stdBasisFinTwo 1]
      norm_num
    have hsum_re :
        (∑ i : Fin 3, RCLike.re ⟪hm.dualFamily i, mercedesBenzFrame i⟫_ℂ) = 2 := by
      have heq : ∀ i : Fin 3,
          RCLike.re ⟪hm.dualFamily i, mercedesBenzFrame i⟫_ℂ =
            (3 / 2 : ℝ)⁻¹ * ‖mercedesBenzFrame i‖ ^ 2 := fun i ↦
        isTightFrame_mercedesBenzFrame.re_inner_dualFamily_eq i
      simp_rw [heq, ← Finset.mul_sum, hsum_norm]
      norm_num
    refine ⟨hsum_re, ?_⟩
    by_contra hall
    push Not at hall
    have hge : (3 : ℝ) ≤ ∑ i : Fin 3, RCLike.re ⟪hm.dualFamily i, mercedesBenzFrame i⟫_ℂ := by
      have h1 : (∑ _i : Fin 3, (1 : ℝ)) ≤
          ∑ i : Fin 3, RCLike.re ⟪hm.dualFamily i, mercedesBenzFrame i⟫_ℂ :=
        Finset.sum_le_sum fun i _ ↦ hall i
      simpa using h1
    linarith

private noncomputable def diagScaleTwoFinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }

private noncomputable def coordProjZeroFinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- **Sharpness of surjective operator frame preservation** on `EuclideanSpace ℂ (Fin 2)`:
1. The non-isometric surjective scaling operator `(x₀, x₁) ↦ (x₀, 2 x₁)` maps the Mercedes-Benz
   frame to a Hilbert frame on `EuclideanSpace ℂ (Fin 2)`;
2. The non-surjective coordinate projection `(x₀, x₁) ↦ (x₀, 0)` maps the Mercedes-Benz frame to a
   family that is not a Hilbert frame for any bounds `(A', B')`. -/
theorem exists_frame_clm_surjective_sharpness_euclideanFinTwo :
    (∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Function.Surjective T ∧
      ∃ A' B' : ℝ, IsHilbertFrame ℂ (fun i ↦ T (mercedesBenzFrame i)) A' B') ∧
    (∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ¬ Function.Surjective T ∧
      ∀ A' B' : ℝ, ¬ IsHilbertFrame ℂ (fun i ↦ T (mercedesBenzFrame i)) A' B') := by
  have hm : IsHilbertFrame ℂ mercedesBenzFrame (3 / 2) (3 / 2) :=
    isTightFrame_iff.mp isTightFrame_mercedesBenzFrame
  have hsurj₁ : Function.Surjective diagScaleTwoFinTwo := fun y ↦ by
    refine ⟨WithLp.toLp 2 ![y 0, (2 : ℂ)⁻¹ * y 1], ?_⟩
    ext i; fin_cases i <;> simp [diagScaleTwoFinTwo]
  have hnsurj₂ : ¬ Function.Surjective coordProjZeroFinTwo := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 ![0, 1])
    have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) hx
    simp [coordProjZeroFinTwo] at h1
  refine ⟨⟨diagScaleTwoFinTwo, hsurj₁, hm.comp_clm_of_surjective diagScaleTwoFinTwo hsurj₁⟩,
    ⟨coordProjZeroFinTwo, hnsurj₂, fun A' B' hTf ↦
      hnsurj₂ (hm.surjective_of_isHilbertFrame_comp coordProjZeroFinTwo hTf)⟩⟩

end Examples

end InnerProductSpace
