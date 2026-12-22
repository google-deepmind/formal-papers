/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure.Standard

/-!
# Rank-One Projections, Complex Automorphism Rigidity, and Uhlhorn's Theorem

Order and orthogonality calculus of star projections and rank-one projections on Hilbert spaces,
archimedean rigidity of ring endomorphisms of `ℂ`, Uhlhorn's theorem (1963) in full
infinite-dimensional generality, and its sharpness counterexample on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `PaperLib.ContinuousLinearMap.IsStarProjection.mul_eq_zero_iff_comm`,
  `PaperLib.ContinuousLinearMap.IsStarProjection.mul_eq_zero_iff_add_mul`,
  `PaperLib.ContinuousLinearMap.IsStarProjection.le_iff_mul_eq_right`,
  `PaperLib.ContinuousLinearMap.IsStarProjection.le_iff_mul_eq_left`,
  `PaperLib.ContinuousLinearMap.IsStarProjection.le_iff_inv_two_smul_add_mul`,
  `PaperLib.ContinuousLinearMap.IsStarProjection.add_of_mul_eq_zero`,
  `PaperLib.ContinuousLinearMap.IsStarProjection.add_le_of_mul_eq_zero`,
  `PaperLib.ContinuousLinearMap.IsStarProjection.eq_one_of_injective`.
- `PaperLib.ContinuousLinearMap.IsRankOneProjection`,
  `PaperLib.ContinuousLinearMap.isRankOneProjection_iff`,
  `PaperLib.ContinuousLinearMap.isRankOneProjection_rankOne_self`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.isStarProjection`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.ne_zero`,
  `PaperLib.ContinuousLinearMap.isRankOneProjection_iff_minimal`,
  `PaperLib.ContinuousLinearMap.rankOne_self_mul_rankOne_self_eq_zero_iff`,
  `PaperLib.ContinuousLinearMap.rankOne_self_eq_rankOne_self_iff`,
  `PaperLib.ContinuousLinearMap.linearIsometryEquiv_conj_rankOne`,
  `PaperLib.ContinuousLinearMap.antilinearIsometryEquiv_conj_rankOne`.
- `PaperLib.Complex.ringHom_eq_id_or_conj_of_bddOn_Icc`,
  `PaperLib.Complex.ringHom_eq_id_or_conj_of_mapsTo_nonneg`.
- `PaperLib.ContinuousLinearMap.exists_unitary_or_antiunitary_of_isRankOneProjection_bijOn`,
  `PaperLib.ContinuousLinearMap.exists_unitary_or_antiunitary_of_rankOneProjection_equiv`,
  `PaperLib.ContinuousLinearMap.isRankOneProjection_orth_bijOn_iff_exists_unitary_or_antiunitary`,
  `PaperLib.ContinuousLinearMap.exists_rankOneProjection_equiv_not_unitary_or_antiunitary_fin_two`.

## References

* U. Uhlhorn, *Representation of symmetry transformations in quantum mechanics* (1963).
* L. Molnár, *Orthogonality-preserving transformations and Uhlhorn-type theorems* (1998, 2002).
* V. S. Varadarajan, *Geometry of Quantum Theory* (1968).
* Fadil Chabbabi, *Commuting maps with the Mean Transform under Jordan product*,
  arXiv:2203.15715 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace (rankOne rankOne_apply isStarProjection_rankOne_self rankOne_comp_rankOne)

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Orthogonal Projection Order and Orthogonality Calculus -/

section StarProjectionCalculus

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Two orthogonal projections on a Hilbert space have `P * Q = 0` if and only if `Q * P = 0`. -/
theorem IsStarProjection.mul_eq_zero_iff_comm {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : P * Q = 0 ↔ Q * P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simpa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congrArg star h

/-- Two orthogonal projections satisfy `P * Q = 0` iff `P * Q + Q * P = 0`. -/
theorem IsStarProjection.mul_eq_zero_iff_add_mul {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : P * Q = 0 ↔ P * Q + Q * P = 0 := by
  refine ⟨fun h ↦ by rw [h, (IsStarProjection.mul_eq_zero_iff_comm hP hQ).mp h, add_zero],
    fun h ↦ ?_⟩
  have hleft : P * Q + P * Q * P = 0 := by
    simpa only [mul_add, mul_zero, ← mul_assoc, hP.isIdempotentElem.eq] using
      congrArg (fun T : H →L[𝕜] H ↦ P * T) h
  have hmid2 : (2 : 𝕜) • (P * Q * P) = 0 := by
    have h2 := congrArg (fun T : H →L[𝕜] H ↦ T * P) hleft
    simp only [add_mul, zero_mul, mul_assoc, hP.isIdempotentElem.eq] at h2
    simpa only [← mul_assoc, two_smul] using h2
  rwa [(smul_eq_zero.mp hmid2).resolve_left (two_ne_zero (α := 𝕜)), add_zero] at hleft

/-- For orthogonal projections `P, Q`, `Q ≤ P` in the Loewner order iff `P * Q = Q`. -/
theorem IsStarProjection.le_iff_mul_eq_right {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : Q ≤ P ↔ P * Q = Q := by
  refine ⟨fun hle ↦ ?_, fun hmul ↦ le_def.mpr <|
    IsPositive.of_isStarProjection (hQ.sub_of_mul_eq_right hP hmul)⟩
  have hrng := ((IsStarProjection.isSymmetricProjection hQ).le_iff_range_le_range
    (IsStarProjection.isSymmetricProjection hP)).mp (coe_le_coe_iff.mpr hle)
  ext x; obtain ⟨y, hy⟩ := hrng ⟨x, rfl⟩
  have hPy : P (P y) = P y := congrArg (fun T : H →L[𝕜] H ↦ T y) hP.isIdempotentElem
  change P (Q x) = Q x; change P y = Q x at hy; rw [← hy, hPy]

/-- For orthogonal projections `P, Q`, `Q ≤ P` in the Loewner order iff `Q * P = Q`. -/
theorem IsStarProjection.le_iff_mul_eq_left {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : Q ≤ P ↔ Q * P = Q := by
  rw [IsStarProjection.le_iff_mul_eq_right hP hQ]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simpa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congrArg star h

/-- For orthogonal projections `P, Q`, `Q ≤ P` iff `(2 : 𝕜)⁻¹ • (P * Q + Q * P) = Q`. -/
theorem IsStarProjection.le_iff_inv_two_smul_add_mul {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    Q ≤ P ↔ (2 : 𝕜)⁻¹ • (P * Q + Q * P) = Q := by
  refine ⟨fun h ↦ by
    rw [(IsStarProjection.le_iff_mul_eq_right hP hQ).mp h,
      (IsStarProjection.le_iff_mul_eq_left hP hQ).mp h, ← two_smul 𝕜 Q,
      inv_smul_smul₀ (two_ne_zero (α := 𝕜))], fun h ↦ ?_⟩
  have h2 : P * Q + Q * P = Q + Q := by
    simpa [smul_inv_smul₀ (two_ne_zero (α := 𝕜)), two_smul] using congrArg ((2 : 𝕜) • ·) h
  have hzero := (IsStarProjection.mul_eq_zero_iff_add_mul hP.one_sub hQ).mpr <| by
    calc (1 - P) * Q + Q * (1 - P) = (Q + Q) - (P * Q + Q * P) := by noncomm_ring
      _ = 0 := by rw [h2, sub_self]
  rw [sub_mul, one_mul, sub_eq_zero] at hzero
  exact (IsStarProjection.le_iff_mul_eq_right hP hQ).mpr hzero.symm

/-- The sum of two orthogonal star projections `P, Q` (`P * Q = 0`) is a star projection. -/
theorem IsStarProjection.add_of_mul_eq_zero {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = 0) :
    IsStarProjection (P + Q) := hP.add hQ hPQ

/-- Orthogonal star projections `P, Q` dominated by a star projection `R` satisfy `P + Q ≤ R`. -/
theorem IsStarProjection.add_le_of_mul_eq_zero {P Q R : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hPQ : P * Q = 0) (hPR : P ≤ R) (hQR : Q ≤ R) : P + Q ≤ R := by
  rw [IsStarProjection.le_iff_mul_eq_right hR (IsStarProjection.add_of_mul_eq_zero hP hQ hPQ),
    mul_add, (IsStarProjection.le_iff_mul_eq_right hR hP).mp hPR,
    (IsStarProjection.le_iff_mul_eq_right hR hQ).mp hQR]

/-- An injective orthogonal projection on a Hilbert space equals the identity operator `1`. -/
theorem IsStarProjection.eq_one_of_injective {P : H →L[𝕜] H}
    (hP : IsStarProjection P) (hinj : Function.Injective P) : P = 1 := by
  ext x; exact hinj (congrArg (fun T : H →L[𝕜] H ↦ T x) hP.isIdempotentElem)

end StarProjectionCalculus

/-! ### Rank-One Orthogonal Projections -/

section RankOneProjection
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An operator `P : H →L[𝕜] H` is a **rank-one orthogonal projection** if `P = rankOne 𝕜 x x` for
some unit vector `x : H` (`‖x‖ = 1`). -/
def IsRankOneProjection (P : H →L[𝕜] H) : Prop := ∃ x : H, ‖x‖ = 1 ∧ P = rankOne 𝕜 x x

/-- An operator `P : H →L[𝕜] H` is a rank-one orthogonal projection iff `P = rankOne 𝕜 x x`
for some unit vector `x : H`. -/
@[grind =] theorem isRankOneProjection_iff (P : H →L[𝕜] H) :
    IsRankOneProjection P ↔ ∃ x : H, ‖x‖ = 1 ∧ P = rankOne 𝕜 x x := by rfl

/-- For any unit vector `x : H`, `rankOne 𝕜 x x` is a rank-one orthogonal projection. -/
theorem isRankOneProjection_rankOne_self {x : H} (hx : ‖x‖ = 1) :
    IsRankOneProjection (rankOne 𝕜 x x) := ⟨x, hx, rfl⟩

private lemma ne_zero_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : ‖x‖ = 1) : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx

/-- Every rank-one orthogonal projection is nonzero. -/
theorem IsRankOneProjection.ne_zero {P : H →L[𝕜] H} (hP : IsRankOneProjection P) : P ≠ 0 := by
  rcases hP with ⟨x, hx, rfl⟩; intro h0; have h1 := congrArg (fun T : H →L[𝕜] H ↦ T x) h0
  rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, one_smul,
    zero_apply] at h1; exact ne_zero_of_norm_eq_one hx h1

/-- For nonzero vectors `x, y : H`, `rankOne 𝕜 x x * rankOne 𝕜 y y = 0` iff `⟪x, y⟫_𝕜 = 0`. -/
theorem rankOne_self_mul_rankOne_self_eq_zero_iff {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    rankOne 𝕜 x x * rankOne 𝕜 y y = 0 ↔ ⟪x, y⟫_𝕜 = 0 := by
  change (rankOne 𝕜 x x).comp (rankOne 𝕜 y y) = 0 ↔ ⟪x, y⟫_𝕜 = 0
  rw [rankOne_comp_rankOne, smul_eq_zero]; refine ⟨fun h ↦ h.resolve_right fun hxy ↦ ?_, Or.inl⟩
  have h1 := congrArg (fun T : H →L[𝕜] H ↦ T y) hxy
  rw [rankOne_apply, zero_apply, smul_eq_zero] at h1; exact h1.elim (inner_self_ne_zero.mpr hy) hx

/-- For unit vectors `x, y : H`, `rankOne 𝕜 x x = rankOne 𝕜 y y` iff `y = c • x` (`‖c‖ = 1`). -/
theorem rankOne_self_eq_rankOne_self_iff {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    rankOne 𝕜 x x = rankOne 𝕜 y y ↔ ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, h_eq⟩ ↦ ?_⟩
  · have hy_eq := congrArg (fun T : H →L[𝕜] H ↦ T y) h
    rw [rankOne_apply, rankOne_apply, inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow,
      one_smul] at hy_eq
    refine ⟨⟪x, y⟫_𝕜, ?_, hy_eq.symm⟩
    have hnorm := congrArg norm hy_eq; rwa [norm_smul, hx, mul_one, hy] at hnorm
  · subst h_eq; ext z
    rw [rankOne_apply, rankOne_apply, inner_smul_left, smul_smul,
      show conj c * ⟪x, z⟫_𝕜 * c = (c * conj c) * ⟪x, z⟫_𝕜 by ring,
      RCLike.mul_conj, hc, RCLike.ofReal_one, one_pow, one_mul]

section Conjugation
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
private lemma antilinearIsometryEquiv_inner_map_map (U : H ≃ₗᵢ⋆[𝕜] K) (x y : H) :
    ⟪U x, U y⟫_𝕜 = conj ⟪x, y⟫_𝕜 := U.toLinearIsometry.inner_map_map_eq_conj x y

/-- Conjugating `rankOne 𝕜 x y` by `U : H ≃ₗᵢ[𝕜] K` yields `rankOne 𝕜 (U x) (U y)`. -/
theorem linearIsometryEquiv_conj_rankOne (U : H ≃ₗᵢ[𝕜] K) (x y : H) :
    (U : H →L[𝕜] K).comp ((rankOne 𝕜 x y).comp (U.symm : K →L[𝕜] H)) = rankOne 𝕜 (U x) (U y) := by
  ext z; simp only [comp_apply, LinearIsometryEquiv.coe_coe'', rankOne_apply, map_smul,
    ← U.inner_map_map y (U.symm z), U.apply_symm_apply]

/-- Conjugating `rankOne 𝕜 x y` by `U : H ≃ₗᵢ⋆[𝕜] K` yields `rankOne 𝕜 (U x) (U y)`. -/
theorem antilinearIsometryEquiv_conj_rankOne (U : H ≃ₗᵢ⋆[𝕜] K) (x y : H) :
    (U : H →L⋆[𝕜] K).comp ((rankOne 𝕜 x y).comp (U.symm : K →L⋆[𝕜] H)) = rankOne 𝕜 (U x) (U y) := by
  ext z; simp only [comp_apply, LinearIsometryEquiv.coe_coe'', rankOne_apply, map_smulₛₗ,
    ← antilinearIsometryEquiv_inner_map_map U y (U.symm z), U.apply_symm_apply]
end Conjugation

section Complete
variable [CompleteSpace H]

/-- Every rank-one orthogonal projection on a Hilbert space is a star projection. -/
theorem IsRankOneProjection.isStarProjection {P : H →L[𝕜] H} (hP : IsRankOneProjection P) :
    IsStarProjection P := by rcases hP with ⟨x, hx, rfl⟩; exact isStarProjection_rankOne_self hx

/-- An operator `P : H →L[𝕜] H` on a Hilbert space is a rank-one orthogonal projection if and only
if `P` is a minimal nonzero star projection in the Loewner order. -/
theorem isRankOneProjection_iff_minimal (P : H →L[𝕜] H) :
    IsRankOneProjection P ↔ IsStarProjection P ∧ P ≠ 0 ∧
      ∀ Q : H →L[𝕜] H, IsStarProjection Q → Q ≤ P → Q = 0 ∨ Q = P := by
  refine ⟨fun hP ↦ ⟨hP.isStarProjection, hP.ne_zero, ?_⟩, fun ⟨hP, hP0, hmin⟩ ↦ ?_⟩
  · rcases hP with ⟨u, hu, rfl⟩; intro Q hQ hQP_le
    have hP : IsStarProjection (rankOne 𝕜 u u) := isStarProjection_rankOne_self hu
    have hPQ := (IsStarProjection.le_iff_mul_eq_right hP hQ).mp hQP_le
    have hQP := (IsStarProjection.le_iff_mul_eq_left hP hQ).mp hQP_le
    set c : 𝕜 := ⟪u, Q u⟫_𝕜
    have hc : Q u = c • u := by
      simpa [c, mul_def, rankOne_apply] using (congrArg (fun T : H →L[𝕜] H ↦ T u) hPQ).symm
    have hQ_eq : Q = c • rankOne 𝕜 u u := ext fun z ↦ by
      calc Q z = (Q * rankOne 𝕜 u u) z := by nth_rw 1 [← hQP]
        _ = (c • rankOne 𝕜 u u) z := by
          rw [mul_def, comp_apply, rankOne_apply, map_smul, hc, smul_comm, smul_apply]
          rw [rankOne_apply]
    have hc2 : c * c = c := by
      have hQ2 := congrArg (fun T : H →L[𝕜] H ↦ T u) hQ.isIdempotentElem
      rw [mul_def, comp_apply, hc, map_smul, hc, smul_smul] at hQ2
      exact sub_eq_zero.mp ((smul_eq_zero.mp
        (show (c * c - c) • u = 0 by rw [sub_smul, hQ2, sub_self])).resolve_right
          (ne_zero_of_norm_eq_one hu))
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with hc0 | hc1
    · exact Or.inl (by rw [hQ_eq, hc0, zero_smul])
    · exact Or.inr (by rw [hQ_eq, sub_eq_zero.mp hc1, one_smul])
  · have ⟨v, hv⟩ : ∃ v : H, P v ≠ 0 := by by_contra hall; push Not at hall; exact hP0 (ext hall)
    set u : H := (‖P v‖ : 𝕜)⁻¹ • P v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hu_fix : P u = u := by
      rw [map_smul]; congr 1; exact congrArg (fun T : H →L[𝕜] H ↦ T v) hP.isIdempotentElem
    have hQ_ro : IsRankOneProjection (rankOne 𝕜 u u) := ⟨u, hu_norm, rfl⟩
    have hPQ : P * rankOne 𝕜 u u = rankOne 𝕜 u u := by ext z; simp [mul_def, rankOne_apply, hu_fix]
    have hQ_le := (IsStarProjection.le_iff_mul_eq_right hP hQ_ro.isStarProjection).mpr hPQ
    exact ⟨u, hu_norm, ((hmin _ hQ_ro.isStarProjection hQ_le).resolve_left hQ_ro.ne_zero).symm⟩

end Complete

end RankOneProjection

end PaperLib.ContinuousLinearMap

namespace PaperLib.Complex

open _root_.Complex

/-! ### Archimedean Rigidity of Field Endomorphisms of `ℂ` -/

/-- Every ring endomorphism `f : ℂ →+* ℂ` bounded on `Set.Icc (0 : ℝ) 1` is `id` or `conj`. -/
theorem ringHom_eq_id_or_conj_of_bddOn_Icc (f : ℂ →+* ℂ) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) : f = RingHom.id ℂ ∨ f = starRingEnd ℂ := by
  have hreal_bdd : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ M := fun t ht ↦ by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact hM t ⟨ht0, (abs_le.mp ht).2⟩
    · have hfneg : f ((-t : ℝ) : ℂ) = -f t := by rw [ofReal_neg, map_neg]
      simpa [hfneg] using hM (-t) ⟨by linarith, by linarith [(abs_le.mp ht).1]⟩
  have hI_norm : ‖f I‖ = 1 := by
    have hsq : ‖f I‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow, I_sq, map_neg, map_one, norm_neg, norm_one]
    nlinarith [norm_nonneg (f I)]
  have hdisk_bdd : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w‖ ≤ 2 * M := fun w hw ↦ by
    have hfw : f w = f w.re + f w.im * f I := by
      conv_lhs => rw [← re_add_im w]; rw [map_add, map_mul]
    calc ‖f w‖ ≤ ‖f w.re‖ + ‖f w.im * f I‖ := by rw [hfw]; exact norm_add_le _ _
      _ = ‖f w.re‖ + ‖f w.im‖ := by rw [norm_mul, hI_norm, mul_one]
      _ ≤ 2 * M := by
        linarith [hreal_bdd w.re ((abs_re_le_norm w).trans hw),
          hreal_bdd w.im ((abs_im_le_norm w).trans hw)]
  refine ringHom_eq_id_or_conj_of_continuous <|
    continuous_of_continuousAt_zero f <| Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  let n : ℕ := ⌊2 * M / δ⌋₊ + 1; have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hdiv_lt : 2 * M / (n : ℝ) < δ :=
    (div_lt_comm₀ hδ hn_pos).mp (by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _)
  refine ⟨1 / (n : ℝ), div_pos one_pos hn_pos, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz; rw [map_zero, dist_zero_right]
  have hfnz := hdisk_bdd ((n : ℂ) * z) (by
    rw [norm_mul, _root_.Complex.norm_natCast]; exact ((lt_div_iff₀' hn_pos).mp hz).le)
  rw [map_mul, map_natCast, norm_mul, _root_.Complex.norm_natCast] at hfnz
  exact ((le_div_iff₀' hn_pos).mpr hfnz).trans_lt hdiv_lt

/-- Every ring endomorphism `f : ℂ →+* ℂ` mapping `[0, ∞)` into `[0, ∞)` is `id` or `conj`. -/
theorem ringHom_eq_id_or_conj_of_mapsTo_nonneg (f : ℂ →+* ℂ)
    (h : ∀ r : ℝ, 0 ≤ r → (f r).im = 0 ∧ 0 ≤ (f r).re) :
    f = RingHom.id ℂ ∨ f = starRingEnd ℂ := by
  refine ringHom_eq_id_or_conj_of_bddOn_Icc f (M := 1) fun t ht ↦ ?_
  obtain ⟨him, hre0⟩ := h t ht.1
  have hre1 : (f t).re ≤ 1 := by
    have hsub := (h (1 - t) (sub_nonneg.mpr ht.2)).2
    rw [ofReal_sub, ofReal_one, map_sub, map_one, sub_re, one_re] at hsub; linarith
  have hft : f t = ((f t).re : ℂ) := by conv_lhs => rw [← re_add_im (f t)]; simp [him]
  rw [hft, norm_real, Real.norm_eq_abs, abs_of_nonneg hre0]; exact hre1

end PaperLib.Complex

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Uhlhorn's Theorem in Full Infinite-Dimensional Generality -/

section RayProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma inner_self_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]; norm_num

private lemma norm_add_sq_of_orth {x y : E} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  linarith [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h, sq ‖x + y‖, sq ‖x‖, sq ‖y‖]

private noncomputable def rayProj (x : E) : E →L[ℂ] E := (((‖x‖ ^ 2 : ℝ)⁻¹ : ℂ) • rankOne ℂ x x)

private lemma norm_inv_smul_self {x : E} (hx : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  rw [norm_smul, _root_.Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma rayProj_eq_rankOne_normalize (x : E) :
    rayProj x = rankOne ℂ (((‖x‖⁻¹ : ℝ) : ℂ) • x) (((‖x‖⁻¹ : ℝ) : ℂ) • x) := by
  ext z
  simp only [rayProj, smul_apply, rankOne_apply, inner_smul_left, _root_.Complex.conj_ofReal,
    smul_smul]
  congr 1; push_cast; ring

private lemma isRankOneProjection_rayProj {x : E} (hx : x ≠ 0) :
    IsRankOneProjection (rayProj x) :=
  ⟨_, norm_inv_smul_self hx, rayProj_eq_rankOne_normalize x⟩

private lemma rayProj_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : rayProj x = rankOne ℂ x x := by
  simp [rayProj, hx]

private lemma rayProj_smul {x : E} {c : ℂ} (hc : c ≠ 0) : rayProj (c • x) = rayProj x := by
  rcases eq_or_ne x 0 with rfl | _hx; · simp [rayProj]
  ext z; have hc_norm : (‖c‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (_root_.Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))
  simp only [rayProj, smul_apply, rankOne_apply, norm_smul, mul_pow, inner_smul_left, smul_smul]
  congr 1; have hcc : c * conj c = (‖c‖ : ℂ) ^ 2 := by rw [mul_comm, _root_.Complex.conj_mul']
  calc (((‖c‖ ^ 2 * ‖x‖ ^ 2 : ℝ)⁻¹ : ℂ) * (conj c * ⟪x, z⟫_ℂ * c))
      = ((‖c‖ : ℂ) ^ 2)⁻¹ * (c * conj c) * (((‖x‖ ^ 2 : ℝ)⁻¹ : ℂ) * ⟪x, z⟫_ℂ) := by push_cast; ring
    _ = ((‖x‖ ^ 2 : ℝ)⁻¹ : ℂ) * ⟪x, z⟫_ℂ := by rw [hcc, inv_mul_cancel₀ hc_norm, one_mul]

private lemma rayProj_eq_rayProj_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    rayProj x = rayProj y ↔ ∃ c : ℂ, c ≠ 0 ∧ y = c • x := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, h_eq⟩ ↦ h_eq ▸ (rayProj_smul hc).symm⟩
  rw [rayProj_eq_rankOne_normalize x, rayProj_eq_rankOne_normalize y,
    rankOne_self_eq_rankOne_self_iff (norm_inv_smul_self hx) (norm_inv_smul_self hy)] at h
  rcases h with ⟨μ, hμ, h_eq⟩
  have hy0 : (‖y‖ : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  have hx0 : ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    _root_.Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hsmul := congrArg ((‖y‖ : ℂ) • ·) h_eq; simp only [smul_smul] at hsmul
  have hy_inv : (‖y‖ : ℂ) * ((‖y‖⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← _root_.Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),
      _root_.Complex.ofReal_one]
  rw [hy_inv, one_smul] at hsmul; exact ⟨(‖y‖ : ℂ) * (μ * ((‖x‖⁻¹ : ℝ) : ℂ)),
    mul_ne_zero hy0 (mul_ne_zero (ne_zero_of_norm_eq_one hμ) hx0), hsmul⟩

private lemma rayProj_mul_rayProj_eq_zero_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    rayProj x * rayProj y = 0 ↔ ⟪x, y⟫_ℂ = 0 := by
  have hx0 : ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    _root_.Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hy0 : ((‖y‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    _root_.Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  rw [rayProj_eq_rankOne_normalize x, rayProj_eq_rankOne_normalize y,
    rankOne_self_mul_rankOne_self_eq_zero_iff (smul_ne_zero hx0 hx) (smul_ne_zero hy0 hy),
    inner_smul_left, inner_smul_right, _root_.Complex.conj_ofReal, mul_eq_zero, mul_eq_zero,
    or_iff_right hy0, or_iff_right hx0]

private lemma mem_span_pair_iff_forall_orth {x y z : E} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    z ∈ Submodule.span ℂ {x, y} ↔ ∀ P : E →L[ℂ] E, IsRankOneProjection P →
      P * rayProj x = 0 → P * rayProj y = 0 → P * rayProj z = 0 := by
  set S : Submodule ℂ E := Submodule.span ℂ {x, y}
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.toFinite {x, y})
  refine ⟨fun hz_mem P ⟨u, hu, hP⟩ hPx hPy ↦ ?_, fun hall ↦ ?_⟩
  · subst hP; have hu0 : u ≠ 0 := ne_zero_of_norm_eq_one hu
    rw [← rayProj_of_norm_eq_one hu] at hPx hPy ⊢
    rw [rayProj_mul_rayProj_eq_zero_iff hu0 hx] at hPx
    rw [rayProj_mul_rayProj_eq_zero_iff hu0 hy] at hPy
    rw [rayProj_mul_rayProj_eq_zero_iff hu0 hz]
    rcases Submodule.mem_span_pair.mp hz_mem with ⟨a, b, rfl⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right, hPx, hPy, mul_zero, mul_zero, add_zero]
  · rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro w hw
    rcases eq_or_ne w 0 with rfl | hw0; · exact inner_zero_left z
    have hwx : ⟪w, x⟫_ℂ = 0 := inner_eq_zero_symm.mp (hw x (Submodule.subset_span (by simp)))
    have hwy : ⟪w, y⟫_ℂ = 0 := inner_eq_zero_symm.mp (hw y (Submodule.subset_span (by simp)))
    exact (rayProj_mul_rayProj_eq_zero_iff hw0 hz).mp <|
      hall (rayProj w) (isRankOneProjection_rayProj hw0)
        ((rayProj_mul_rayProj_eq_zero_iff hw0 hx).mpr hwx)
        ((rayProj_mul_rayProj_eq_zero_iff hw0 hy).mpr hwy)

variable (E) in
private structure OrthoTriple where
  (e₀ e₁ e₂ : E) (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
  (he₀₁ : ⟪e₀, e₁⟫_ℂ = 0) (he₀₂ : ⟪e₀, e₂⟫_ℂ = 0) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)

private lemma nonempty_orthoTriple_of_rank_ge_three (hrank : 3 ≤ Module.rank ℂ E) :
    Nonempty (OrthoTriple E) := by
  obtain ⟨b, hb⟩ := Module.le_rank_iff.mp (show ((3 : ℕ) : Cardinal) ≤ Module.rank ℂ E by
    simpa using hrank)
  let V : Submodule ℂ E := Submodule.span ℂ (Set.range b)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  let e := (stdOrthonormalBasis ℂ V).reindex (finCongr (by simpa using finrank_span_eq_card hb))
  exact ⟨⟨e 0, e 1, e 2, e.orthonormal.1 0, e.orthonormal.1 1, e.orthonormal.1 2,
    e.orthonormal.2 (by decide), e.orthonormal.2 (by decide), e.orthonormal.2 (by decide)⟩⟩

private lemma OrthoTriple.exists_indep (T : OrthoTriple E) (u : E) :
    ∃ w : E, ⟪T.e₀, w⟫_ℂ = 0 ∧ w ≠ 0 ∧ ∀ c : ℂ, w ≠ c • u := by
  have he₁_ne := ne_zero_of_norm_eq_one T.he₁; have he₂_ne := ne_zero_of_norm_eq_one T.he₂
  by_cases h1 : ∀ c : ℂ, T.e₁ ≠ c • u; · exact ⟨T.e₁, T.he₀₁, he₁_ne, h1⟩
  push Not at h1; rcases h1 with ⟨c₁, hc₁⟩
  have hc₁_ne : c₁ ≠ 0 := by intro h0; rw [h0, zero_smul] at hc₁; exact he₁_ne hc₁
  refine ⟨T.e₂, T.he₀₂, he₂_ne, fun c₂ hc₂ ↦ ?_⟩
  have hin := congrArg (⟪T.e₁, ·⟫_ℂ) (show T.e₂ = (c₂ * c₁⁻¹) • T.e₁ by
    rw [hc₁, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one, ← hc₂])
  rw [T.he₁₂, inner_smul_right, inner_self_of_norm_eq_one T.he₁, mul_one] at hin
  have hc₂0 : c₂ = 0 := (mul_eq_zero.mp hin.symm).resolve_right (inv_ne_zero hc₁_ne)
  rw [hc₂0, zero_smul] at hc₂; exact he₂_ne hc₂

private lemma add_perp_ne_zero {e v : E} (he : ‖e‖ = 1) (hv : ⟪e, v⟫_ℂ = 0) : e + v ≠ 0 :=
  fun h0 ↦ ne_zero_of_norm_eq_one he (by simpa [inner_add_right, hv] using congrArg (⟪e, ·⟫_ℂ) h0)
end RayProj

section UhlhornTheorem
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private lemma mem_span_pair_iff_of_orth_bijOn {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hbij : Set.BijOn Φ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q})
    (horth : ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q → (P * Q = 0 ↔ Φ P * Φ Q = 0))
    {x y z : H} {x' y' z' : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hx' : x' ≠ 0) (hy' : y' ≠ 0) (hz' : z' ≠ 0) (hΦx : Φ (rayProj x) = rayProj x')
    (hΦy : Φ (rayProj y) = rayProj y') (hΦz : Φ (rayProj z) = rayProj z') :
    z ∈ Submodule.span ℂ {x, y} ↔ z' ∈ Submodule.span ℂ {x', y'} := by
  rw [mem_span_pair_iff_forall_orth hx hy hz, mem_span_pair_iff_forall_orth hx' hy' hz']
  refine ⟨fun h Q hQ hQx' hQy' ↦ ?_, fun h P hP hPx hPy ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := hbij.surjOn hQ
    rw [← hΦx, ← horth P _ hP (isRankOneProjection_rayProj hx)] at hQx'
    rw [← hΦy, ← horth P _ hP (isRankOneProjection_rayProj hy)] at hQy'
    rw [← hΦz, ← horth P _ hP (isRankOneProjection_rayProj hz)]; exact h P hP hQx' hQy'
  · rw [horth P _ hP (isRankOneProjection_rayProj hx), hΦx] at hPx
    rw [horth P _ hP (isRankOneProjection_rayProj hy), hΦy] at hPy
    rw [horth P _ hP (isRankOneProjection_rayProj hz), hΦz]; exact h (Φ P) (hbij.mapsTo hP) hPx hPy

private structure PerpChart (Φ : (H →L[ℂ] H) → (K →L[ℂ] K)) (T : OrthoTriple H) where
  (f₀ : K) (L : H → K) (norm_f₀ : ‖f₀‖ = 1) (map_zero : L 0 = 0)
  hbij : Set.BijOn Φ {P : H →L[ℂ] H | IsRankOneProjection P}
    {Q : K →L[ℂ] K | IsRankOneProjection Q}
  horth : ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q → (P * Q = 0 ↔ Φ P * Φ Q = 0)
  orth_f₀ : ∀ v : H, ⟪f₀, L v⟫_ℂ = 0
  ray_add : ∀ {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → Φ (rayProj (T.e₀ + v)) = rayProj (f₀ + L v)
  surj_perp : ∀ w : K, ⟪f₀, w⟫_ℂ = 0 → ∃ v : H, ⟪T.e₀, v⟫_ℂ = 0 ∧ L v = w
  ray_perp : ∀ {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → v ≠ 0 → L v ≠ 0 ∧ Φ (rayProj v) = rayProj (L v)
  indep_perp : ∀ {u v : H}, ⟪T.e₀, u⟫_ℂ = 0 → ⟪T.e₀, v⟫_ℂ = 0 → u ≠ 0 → v ≠ 0 →
    (∀ c : ℂ, v ≠ c • u) → ∀ c : ℂ, L v ≠ c • L u

private noncomputable def mkPerpChart (T : OrthoTriple H) {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hbij : Set.BijOn Φ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q})
    (horth : ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q →
      (P * Q = 0 ↔ Φ P * Φ Q = 0)) : PerpChart Φ T := by
  have he₀_ne := ne_zero_of_norm_eq_one T.he₀; have he₀_in := inner_self_of_norm_eq_one T.he₀
  let f₀ : K := Classical.choose (hbij.mapsTo (isRankOneProjection_rayProj he₀_ne))
  have hf₀_spec := Classical.choose_spec (hbij.mapsTo (isRankOneProjection_rayProj he₀_ne))
  have hf₀ : ‖f₀‖ = 1 := hf₀_spec.1; have hf₀_ne := ne_zero_of_norm_eq_one hf₀
  have hf₀_in := inner_self_of_norm_eq_one hf₀
  have hΦe₀ : Φ (rayProj T.e₀) = rayProj f₀ := hf₀_spec.2.trans (rayProj_of_norm_eq_one hf₀).symm
  have hchart_ex : ∀ v : H, ∃ z : K, ⟪f₀, z⟫_ℂ = 0 ∧
      Φ (rayProj (T.e₀ + (v - ⟪T.e₀, v⟫_ℂ • T.e₀))) = rayProj (f₀ + z) := fun v ↦ by
    set vp : H := v - ⟪T.e₀, v⟫_ℂ • T.e₀
    have hvp : ⟪T.e₀, vp⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, he₀_in, mul_one, sub_self]
    have hevp_ne := add_perp_ne_zero T.he₀ hvp
    obtain ⟨w, hw_norm, hΦw⟩ := hbij.mapsTo (isRankOneProjection_rayProj hevp_ne)
    have hw_ne := ne_zero_of_norm_eq_one hw_norm
    have hΦw' := hΦw.trans (rayProj_of_norm_eq_one hw_norm).symm
    have hfw_ne : ⟪f₀, w⟫_ℂ ≠ 0 := fun hfw0 ↦ one_ne_zero <| by
      have hin0 := (rayProj_mul_rayProj_eq_zero_iff he₀_ne hevp_ne).mp
        ((horth _ _ (isRankOneProjection_rayProj he₀_ne) (isRankOneProjection_rayProj hevp_ne)).mpr
          (by rw [hΦe₀, hΦw', rayProj_mul_rayProj_eq_zero_iff hf₀_ne hw_ne]; exact hfw0))
      rwa [inner_add_right, he₀_in, hvp, add_zero] at hin0
    exact ⟨(⟪f₀, w⟫_ℂ)⁻¹ • w - f₀,
      by rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hfw_ne, hf₀_in, sub_self],
      by rw [hΦw', add_sub_cancel, rayProj_smul (inv_ne_zero hfw_ne)]⟩
  let L : H → K := fun v ↦ Classical.choose (hchart_ex v)
  have hL_orth : ∀ v : H, ⟪f₀, L v⟫_ℂ = 0 := fun v ↦ (Classical.choose_spec (hchart_ex v)).1
  have hL_ray : ∀ {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → Φ (rayProj (T.e₀ + v)) = rayProj (f₀ + L v) :=
    fun {v} hv ↦ by simpa [L, hv] using (Classical.choose_spec (hchart_ex v)).2
  have hL_uniq : ∀ {v : H} {z : K}, ⟪T.e₀, v⟫_ℂ = 0 → ⟪f₀, z⟫_ℂ = 0 →
      Φ (rayProj (T.e₀ + v)) = rayProj (f₀ + z) → L v = z := fun {v z} hv hz hray ↦ by
    obtain ⟨c, _, hc⟩ := (rayProj_eq_rayProj_iff (add_perp_ne_zero hf₀ (hL_orth v))
      (add_perp_ne_zero hf₀ hz)).mp ((hL_ray hv).symm.trans hray)
    have hin := congrArg (⟪f₀, ·⟫_ℂ) hc
    rw [inner_add_right, inner_smul_right, inner_add_right, hf₀_in, hz, hL_orth v, add_zero,
      mul_one] at hin; rw [← hin, one_smul] at hc; exact (add_left_cancel hc).symm
  have hL_perp : ∀ {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → v ≠ 0 →
      L v ≠ 0 ∧ Φ (rayProj v) = rayProj (L v) := fun {v} hv hv0 ↦ by
    obtain ⟨w, hw_norm, hΦv⟩ := hbij.mapsTo (isRankOneProjection_rayProj hv0)
    have hw_ne := ne_zero_of_norm_eq_one hw_norm
    have hΦv' := hΦv.trans (rayProj_of_norm_eq_one hw_norm).symm
    have hmemK := (mem_span_pair_iff_of_orth_bijOn hbij horth he₀_ne (add_perp_ne_zero T.he₀ hv) hv0
      hf₀_ne (add_perp_ne_zero hf₀ (hL_orth v)) hw_ne hΦe₀ (hL_ray hv) hΦv').mp
      (Submodule.mem_span_pair.mpr ⟨-1, 1, by module⟩)
    have hfw0 : ⟪f₀, w⟫_ℂ = 0 := by
      have hmK := (horth _ _ (isRankOneProjection_rayProj he₀_ne)
        (isRankOneProjection_rayProj hv0)).mp ((rayProj_mul_rayProj_eq_zero_iff he₀_ne hv0).mpr hv)
      rwa [hΦe₀, hΦv', rayProj_mul_rayProj_eq_zero_iff hf₀_ne hw_ne] at hmK
    rcases Submodule.mem_span_pair.mp hmemK with ⟨a, b, hab⟩
    have hab0 : a + b = 0 := by
      have hin := congrArg (⟪f₀, ·⟫_ℂ) hab
      rwa [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, hf₀_in, hL_orth v,
        hfw0, add_zero, mul_one, mul_one] at hin
    have hw_eq : w = b • L v := by
      have h1 : w = (a + b) • f₀ + b • L v := by rw [← hab]; module
      rwa [hab0, zero_smul, zero_add] at h1
    have hb0 : b ≠ 0 := by intro h0; rw [h0, zero_smul] at hw_eq; exact hw_ne hw_eq
    exact ⟨by intro h0; rw [h0, smul_zero] at hw_eq; exact hw_ne hw_eq,
      by rw [hΦv', hw_eq, rayProj_smul hb0]⟩
  exact { f₀ := f₀, L := L, hbij := hbij, horth := horth, norm_f₀ := hf₀
          map_zero := hL_uniq (inner_zero_right T.e₀) (inner_zero_right f₀) (by simp [hΦe₀])
          orth_f₀ := hL_orth, ray_add := hL_ray, ray_perp := hL_perp
          surj_perp := fun w hw ↦ by
            have hfw_ne : f₀ + w ≠ 0 := add_perp_ne_zero hf₀ hw
            obtain ⟨P, ⟨x, hx_norm, rfl⟩, hΦP⟩ := hbij.surjOn (isRankOneProjection_rayProj hfw_ne)
            have hx_ne := ne_zero_of_norm_eq_one hx_norm
            have hΦx : Φ (rayProj x) = rayProj (f₀ + w) := by rwa [rayProj_of_norm_eq_one hx_norm]
            have hex_ne : ⟪T.e₀, x⟫_ℂ ≠ 0 := fun hex0 ↦ one_ne_zero <| by
              have hQmul0 := (horth _ _ (isRankOneProjection_rayProj he₀_ne)
                (isRankOneProjection_rayProj hx_ne)).mp
                ((rayProj_mul_rayProj_eq_zero_iff he₀_ne hx_ne).mpr hex0)
              rwa [hΦe₀, hΦx, rayProj_mul_rayProj_eq_zero_iff hf₀_ne hfw_ne, inner_add_right,
                hf₀_in, hw, add_zero] at hQmul0
            refine ⟨(⟪T.e₀, x⟫_ℂ)⁻¹ • x - T.e₀, ?_, ?_⟩
            · rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hex_ne, he₀_in, sub_self]
            · exact hL_uniq (by rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hex_ne,
                he₀_in, sub_self]) hw (by rw [add_sub_cancel, rayProj_smul (inv_ne_zero hex_ne),
                  hΦx])
          indep_perp := fun {u v} hu hv hu0 hv0 huv c hLc ↦ by
            obtain ⟨_, hΦu⟩ := hL_perp hu hu0; obtain ⟨hLv0, hΦv⟩ := hL_perp hv hv0
            have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hLc; exact hLv0 hLc
            have hray_eq := hbij.injOn (isRankOneProjection_rayProj hv0)
              (isRankOneProjection_rayProj hu0) (by rw [hΦv, hLc, rayProj_smul hc0, ← hΦu])
            obtain ⟨d, _, hd⟩ := (rayProj_eq_rayProj_iff hu0 hv0).mp hray_eq.symm; exact huv d hd }

private lemma PerpChart.map_add_perp {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)} {T : OrthoTriple H}
    (C : PerpChart Φ T) (u v : H) (hu : ⟪T.e₀, u⟫_ℂ = 0) (hv : ⟪T.e₀, v⟫_ℂ = 0) :
    C.L (u + v) = C.L u + C.L v := by
  have hf₀_in := inner_self_of_norm_eq_one C.norm_f₀
  have hL_add_sub : ∀ {u v : H}, ⟪T.e₀, u⟫_ℂ = 0 → ⟪T.e₀, v⟫_ℂ = 0 → u ≠ 0 → v ≠ 0 →
      ∃ b : ℂ, C.L (u + v) - C.L u = b • C.L v := fun {u v} hu hv _ hv0 ↦ by
    have huv_orth : ⟪T.e₀, u + v⟫_ℂ = 0 := by rw [inner_add_right, hu, hv, add_zero]
    obtain ⟨hLv0, hΦv⟩ := C.ray_perp hv hv0
    have hmemK := (mem_span_pair_iff_of_orth_bijOn C.hbij C.horth
      (add_perp_ne_zero T.he₀ hu) hv0 (add_perp_ne_zero T.he₀ huv_orth)
      (add_perp_ne_zero C.norm_f₀ (C.orth_f₀ u)) hLv0
      (add_perp_ne_zero C.norm_f₀ (C.orth_f₀ (u + v)))
      (C.ray_add hu) hΦv (C.ray_add huv_orth)).mp (Submodule.mem_span_pair.mpr ⟨1, 1, by module⟩)
    rcases Submodule.mem_span_pair.mp hmemK with ⟨a, b, hab⟩
    have ha1 : a = 1 := by
      have hin := congrArg (⟪C.f₀, ·⟫_ℂ) hab
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        hf₀_in, C.orth_f₀ u, C.orth_f₀ v, C.orth_f₀ (u + v)] at hin; linear_combination hin
    refine ⟨b, ?_⟩; rw [ha1, one_smul] at hab
    calc C.L (u + v) - C.L u = (C.f₀ + C.L (u + v)) - (C.f₀ + C.L u) := by abel
      _ = b • C.L v := by rw [← hab]; abel
  have hL_add_indep : ∀ {u v : H}, ⟪T.e₀, u⟫_ℂ = 0 → ⟪T.e₀, v⟫_ℂ = 0 → u ≠ 0 → v ≠ 0 →
      (∀ c : ℂ, v ≠ c • u) → C.L (u + v) = C.L u + C.L v := fun {u v} hu hv hu0 hv0 huv ↦ by
    obtain ⟨b, hb⟩ := hL_add_sub hu hv hu0 hv0; obtain ⟨b', hb'⟩ := hL_add_sub hv hu hv0 hu0
    rw [add_comm v u] at hb'
    have hrel : (b - 1) • C.L v = (b' - 1) • C.L u := by
      calc (b - 1) • C.L v = (C.L (u + v) - C.L u) - C.L v := by rw [sub_smul, one_smul, hb]
        _ = (C.L (u + v) - C.L v) - C.L u := by abel
        _ = (b' - 1) • C.L u := by rw [hb', sub_smul, one_smul]
    by_cases hb1 : b = 1
    · rw [hb1, one_smul, sub_eq_iff_eq_add] at hb; exact hb.trans (add_comm _ _)
    · exact False.elim <| C.indep_perp hu hv hu0 hv0 huv ((b - 1)⁻¹ * (b' - 1))
        (by rw [mul_smul, ← hrel, inv_smul_smul₀ (sub_ne_zero.mpr hb1)])
  rcases eq_or_ne u 0 with rfl | hu0; · rw [zero_add, C.map_zero, zero_add]
  rcases eq_or_ne v 0 with rfl | hv0; · rw [add_zero, C.map_zero, add_zero]
  by_cases huv : ∀ c : ℂ, v ≠ c • u; · exact hL_add_indep hu hv hu0 hv0 huv
  push Not at huv; rcases huv with ⟨c, rfl⟩; obtain ⟨w, hw_orth, hw0, hwu⟩ := T.exists_indep u
  have huw : C.L (u + w) = C.L u + C.L w := hL_add_indep hu hw_orth hu0 hw0 hwu
  have huw_ne : u + w ≠ 0 := fun h0 ↦ hwu (-1)
    ((eq_neg_iff_add_eq_zero.mpr (add_comm u w ▸ h0)).trans (neg_one_smul ℂ u).symm)
  have hvuw_indep : ∀ d : ℂ, c • u ≠ d • (u + w) := fun d hd ↦ by
    by_cases hd0 : d = 0; · rw [hd0, zero_smul] at hd; exact hv0 hd
    exact hwu (d⁻¹ * c - 1) (by
      have h1 := congrArg (d⁻¹ • ·) hd; rw [inv_smul_smul₀ hd0, smul_smul] at h1
      calc w = (u + w) - u := by abel
        _ = (d⁻¹ * c - 1) • u := by rw [← h1]; module)
  have huwv : C.L ((u + w) + c • u) = C.L (u + w) + C.L (c • u) :=
    hL_add_indep (by rw [inner_add_right, hu, hw_orth, add_zero]) hv huw_ne hv0 hvuw_indep
  by_cases huv0 : u + c • u = 0
  · rw [show (u + w) + c • u = w by calc (u + w) + c • u = w + (u + c • u) := by abel
        _ = w := by rw [huv0, add_zero], huw] at huwv; rw [huv0, C.map_zero]
    exact add_left_cancel (a := C.L w) (by rw [add_zero]; exact huwv.trans (by abel))
  · have huv_w : C.L ((u + c • u) + w) = C.L (u + c • u) + C.L w :=
      hL_add_indep (by rw [inner_add_right, hu, hv, add_zero]) hw_orth huv0 hw0
        (fun d hd ↦ hwu (d * (1 + c)) (by rw [hd]; module))
    rw [show (u + c • u) + w = (u + w) + c • u by abel, huwv, huw] at huv_w
    exact add_right_cancel (b := C.L w) (by rw [← huv_w]; abel)

private lemma PerpChart.exists_ringHom {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)} {T : OrthoTriple H}
    (C : PerpChart Φ T) :
    ∃ σ : ℂ →+* ℂ, ∀ (α : ℂ) {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → C.L (α • v) = σ α • C.L v := by
  have hL_add := C.map_add_perp
  have hscalar_ex : ∀ {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → v ≠ 0 →
      ∀ α : ℂ, ∃ β : ℂ, C.L (α • v) = β • C.L v := fun {v} hv hv0 α ↦ by
    rcases eq_or_ne α 0 with rfl | hα; · exact ⟨0, by rw [zero_smul, zero_smul, C.map_zero]⟩
    obtain ⟨hLv0, hΦv⟩ := C.ray_perp hv hv0
    obtain ⟨hLαv0, hΦαv⟩ := C.ray_perp (by rw [inner_smul_right, hv, mul_zero])
      (smul_ne_zero hα hv0)
    obtain ⟨β, _, hβ⟩ := (rayProj_eq_rayProj_iff hLv0 hLαv0).mp
      (by rw [← hΦv, ← hΦαv, rayProj_smul hα]); exact ⟨β, hβ⟩
  have he₁_ne := ne_zero_of_norm_eq_one T.he₁
  have hLe₁_ne : C.L T.e₁ ≠ 0 := (C.ray_perp T.he₀₁ he₁_ne).1
  let σFun : ℂ → ℂ := fun α ↦ ((‖C.L T.e₁‖ ^ 2 : ℝ)⁻¹ : ℂ) * ⟪C.L T.e₁, C.L (α • T.e₁)⟫_ℂ
  have hσ_e₁ : ∀ α : ℂ, C.L (α • T.e₁) = σFun α • C.L T.e₁ := fun α ↦ by
    obtain ⟨β, hβ⟩ := hscalar_ex T.he₀₁ he₁_ne α
    have hσ_eq : σFun α = β := by
      dsimp only [σFun]; rw [hβ, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      change ((‖C.L T.e₁‖ ^ 2 : ℝ)⁻¹ : ℂ) * (β * ((‖C.L T.e₁‖ ^ 2 : ℝ) : ℂ)) = β
      rw [mul_comm β, ← mul_assoc, inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hLe₁_ne))), one_mul]
    rwa [hσ_eq]
  have hσ_eq_indep : ∀ {u v : H}, ⟪T.e₀, u⟫_ℂ = 0 → ⟪T.e₀, v⟫_ℂ = 0 → u ≠ 0 → v ≠ 0 →
      (∀ c : ℂ, v ≠ c • u) → ∀ (α β₁ β₂ : ℂ),
        C.L (α • u) = β₁ • C.L u → C.L (α • v) = β₂ • C.L v → β₁ = β₂ :=
    fun {u v} hu hv hu0 hv0 huv α β₁ β₂ hβ₁ hβ₂ ↦ by
      have huv0 : u + v ≠ 0 := fun h0 ↦ huv (-1)
        ((eq_neg_iff_add_eq_zero.mpr (add_comm u v ▸ h0)).trans (neg_one_smul ℂ u).symm)
      obtain ⟨β₃, hβ₃⟩ := hscalar_ex (by rw [inner_add_right, hu, hv, add_zero]) huv0 α
      have hsum : β₁ • C.L u + β₂ • C.L v = β₃ • C.L u + β₃ • C.L v := by
        calc β₁ • C.L u + β₂ • C.L v = C.L (α • u) + C.L (α • v) := by rw [hβ₁, hβ₂]
          _ = C.L (α • (u + v)) := by rw [smul_add, hL_add _ _
            (by rw [inner_smul_right, hu, mul_zero]) (by rw [inner_smul_right, hv, mul_zero])]
          _ = β₃ • C.L u + β₃ • C.L v := by rw [hβ₃, hL_add u v hu hv, smul_add]
      have hrel : (β₂ - β₃) • C.L v = (β₃ - β₁) • C.L u := by
        calc (β₂ - β₃) • C.L v = (β₁ • C.L u + β₂ • C.L v) - (β₁ • C.L u + β₃ • C.L v) := by module
          _ = (β₃ • C.L u + β₃ • C.L v) - (β₁ • C.L u + β₃ • C.L v) := by rw [hsum]
          _ = (β₃ - β₁) • C.L u := by module
      have hb₂₃ : β₂ = β₃ := by
        by_contra hne; exact C.indep_perp hu hv hu0 hv0 huv ((β₂ - β₃)⁻¹ * (β₃ - β₁))
          (by rw [mul_smul, ← hrel, inv_smul_smul₀ (sub_ne_zero.mpr hne)])
      rw [hb₂₃, sub_self, zero_smul] at hrel
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hrel.symm).resolve_right
        (C.ray_perp hu hu0).1)).symm.trans hb₂₃.symm
  have hL_smul : ∀ (α : ℂ) {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → C.L (α • v) = σFun α • C.L v :=
    fun α {v} hv ↦ by
      rcases eq_or_ne v 0 with rfl | hv0; · rw [smul_zero, C.map_zero, smul_zero]
      obtain ⟨β, hβ⟩ := hscalar_ex hv hv0 α
      by_cases hve₁ : ∀ c : ℂ, v ≠ c • T.e₁
      · rw [hβ, hσ_eq_indep T.he₀₁ hv he₁_ne hv0 hve₁ α (σFun α) β (hσ_e₁ α) hβ]
      · obtain ⟨w, hw_orth, hw0, hwu⟩ := T.exists_indep v
        have he₁_w : ∀ d : ℂ, T.e₁ ≠ d • w := fun d hd ↦ by
          push Not at hve₁; rcases hve₁ with ⟨c, rfl⟩
          have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hv0; exact hv0 rfl
          by_cases hd0 : d = 0; · rw [hd0, zero_smul] at hd; exact he₁_ne hd
          exact hwu (d⁻¹ * c⁻¹) (by
            have h1 := congrArg (d⁻¹ • ·) hd; rw [inv_smul_smul₀ hd0] at h1
            rw [← h1, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one])
        obtain ⟨βw, hβw⟩ := hscalar_ex hw_orth hw0 α
        rw [hβ, ← hσ_eq_indep hw_orth T.he₀₁ hw0 he₁_ne he₁_w α βw (σFun α) hβw (hσ_e₁ α),
          hσ_eq_indep hw_orth hv hw0 hv0 (fun d hd ↦ by
            by_cases hd0 : d = 0; · rw [hd0, zero_smul] at hd; exact hv0 hd
            exact hwu d⁻¹ (by rw [hd, inv_smul_smul₀ hd0])) α βw β hβw hβ]
  have hcancel : ∀ {x y : ℂ}, x • C.L T.e₁ = y • C.L T.e₁ → x = y := fun {x y} h ↦
    sub_eq_zero.mp <| (smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hLe₁_ne
  refine ⟨{ toFun := σFun
            map_zero' := hcancel (by rw [← hσ_e₁ 0, zero_smul, C.map_zero, zero_smul])
            map_one' := hcancel (by rw [← hσ_e₁ 1, one_smul, one_smul])
            map_add' := fun α β ↦ hcancel (by
              rw [← hσ_e₁ (α + β), add_smul, hL_add _ _
                (by rw [inner_smul_right, T.he₀₁, mul_zero])
                (by rw [inner_smul_right, T.he₀₁, mul_zero]), hσ_e₁ α, hσ_e₁ β, add_smul])
            map_mul' := fun α β ↦ hcancel (by
              rw [← hσ_e₁ (α * β), mul_smul, hL_smul α
                (by rw [inner_smul_right, T.he₀₁, mul_zero]), hσ_e₁ β, smul_smul]) }, hL_smul⟩

private lemma PerpChart.exists_semilinear_isometry {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    {T : OrthoTriple H} (C : PerpChart Φ T) :
    ∃ σ : ℂ →+* ℂ, (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) ∧
      (∀ (α : ℂ) {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → C.L (α • v) = σ α • C.L v) ∧
      (∀ v : H, ⟪T.e₀, v⟫_ℂ = 0 → ‖C.L v‖ = ‖v‖) := by
  obtain ⟨σ, hL_smul⟩ := C.exists_ringHom
  have he₀_in := inner_self_of_norm_eq_one T.he₀; have hf₀_in := inner_self_of_norm_eq_one C.norm_f₀
  have hσ_norm_sq : ∀ {v : H}, ⟪T.e₀, v⟫_ℂ = 0 → v ≠ 0 →
      σ ((‖v‖ ^ 2 : ℝ) : ℂ) = ((‖C.L v‖ ^ 2 : ℝ) : ℂ) := fun {v} hv hv0 ↦ by
    set r : ℝ := ‖v‖ ^ 2; have hr_pos : 0 < r := pow_pos (norm_pos_iff.mpr hv0) 2
    set w : H := (-((r⁻¹ : ℝ) : ℂ)) • v
    have hw_orth : ⟪T.e₀, w⟫_ℂ = 0 := by rw [inner_smul_right, hv, mul_zero]
    have hx₁_ne := add_perp_ne_zero T.he₀ hv; have hx₂_ne := add_perp_ne_zero T.he₀ hw_orth
    have horth_H : ⟪T.e₀ + v, T.e₀ + w⟫_ℂ = 0 := by
      have hvv : ⟪v, v⟫_ℂ = (r : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
      simp only [w, inner_add_left, inner_add_right, inner_smul_right, he₀_in, hv,
        inner_eq_zero_symm.mp hv, hvv, neg_mul, zero_add, add_zero]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne', Complex.ofReal_one, add_neg_cancel]
    have hmul_K := (C.horth _ _ (isRankOneProjection_rayProj hx₁_ne)
      (isRankOneProjection_rayProj hx₂_ne)).mp
      ((rayProj_mul_rayProj_eq_zero_iff hx₁_ne hx₂_ne).mpr horth_H)
    rw [C.ray_add hv, C.ray_add hw_orth, rayProj_mul_rayProj_eq_zero_iff
      (add_perp_ne_zero C.norm_f₀ (C.orth_f₀ v)) (add_perp_ne_zero C.norm_f₀ (C.orth_f₀ w))]
      at hmul_K
    have hLw : C.L w = (-σ ((r⁻¹ : ℝ) : ℂ)) • C.L v :=
      (hL_smul (-((r⁻¹ : ℝ) : ℂ)) hv).trans (by rw [σ.map_neg])
    have hLvLv : ⟪C.L v, C.L v⟫_ℂ = ((‖C.L v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
    rw [hLw, inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hf₀_in, C.orth_f₀ v, inner_eq_zero_symm.mp (C.orth_f₀ v), hLvLv] at hmul_K
    have h1 : σ ((r⁻¹ : ℝ) : ℂ) * ((‖C.L v‖ ^ 2 : ℝ) : ℂ) = 1 := by linear_combination -hmul_K
    have hinv : σ (r : ℂ) * σ ((r⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← σ.map_mul, ← _root_.Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        _root_.Complex.ofReal_one, σ.map_one]
    calc σ (r : ℂ) = (σ (r : ℂ) * σ ((r⁻¹ : ℝ) : ℂ)) * ((‖C.L v‖ ^ 2 : ℝ) : ℂ) := by
          linear_combination -σ (r : ℂ) * h1
      _ = ((‖C.L v‖ ^ 2 : ℝ) : ℂ) := by rw [hinv, one_mul]
  have hσ_cases : σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ := by
    refine PaperLib.Complex.ringHom_eq_id_or_conj_of_mapsTo_nonneg σ fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp
    set u : H := (Real.sqrt t : ℂ) • T.e₁
    have hu_norm_sq : ‖u‖ ^ 2 = t := by
      rw [norm_smul, _root_.Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr ht_pos), T.he₁, mul_one, Real.sq_sqrt ht]
    have h_eq := hσ_norm_sq (by rw [inner_smul_right, T.he₀₁, mul_zero]) (smul_ne_zero
      (_root_.Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht_pos).ne')
      (ne_zero_of_norm_eq_one T.he₁))
    rw [hu_norm_sq] at h_eq; rw [h_eq]
    exact ⟨_root_.Complex.ofReal_im _, by rw [_root_.Complex.ofReal_re]; exact sq_nonneg _⟩
  refine ⟨σ, hσ_cases, hL_smul, fun v hv ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0; · simp [C.map_zero]
  have hsq_c := hσ_norm_sq hv hv0
  have hσ_r : σ ((‖v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rcases hσ_cases with h | h <;> simp [h]
  rw [hσ_r] at hsq_c
  nlinarith [_root_.Complex.ofReal_injective hsq_c.symm, norm_nonneg (C.L v), norm_nonneg v]

/-- **Uhlhorn's theorem (1963)**: let `H` and `K` be complex inner product spaces (in particular,
complex Hilbert spaces) with `3 ≤ Module.rank ℂ H`, and let `Φ : (H →L[ℂ] H) → (K →L[ℂ] K)` map
the set of rank-one orthogonal projections on `H` bijectively onto the set of rank-one orthogonal
projections on `K` while preserving and reflecting orthogonality (`P * Q = 0 ↔ Φ P * Φ Q = 0`).
Then `Φ` is implemented on all rank-one orthogonal projections either by a linear isometric
equivalence `U : H ≃ₗᵢ[ℂ] K` or by a conjugate-linear isometric equivalence `U : H ≃ₗᵢ⋆[ℂ] K`. -/
theorem exists_unitary_or_antiunitary_of_isRankOneProjection_bijOn
    (hrank : 3 ≤ Module.rank ℂ H) {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hbij : Set.BijOn Φ {P : H →L[ℂ] H | IsRankOneProjection P}
      {Q : K →L[ℂ] K | IsRankOneProjection Q})
    (horth : ∀ P Q : H →L[ℂ] H, IsRankOneProjection P → IsRankOneProjection Q →
      (P * Q = 0 ↔ Φ P * Φ Q = 0)) :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ P : H →L[ℂ] H, IsRankOneProjection P →
      Φ P = (U : H →L[ℂ] K).comp (P.comp (U.symm : K →L[ℂ] H))) ∨
    (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P : H →L[ℂ] H, IsRankOneProjection P →
      Φ P = (U : H →L⋆[ℂ] K).comp (P.comp (U.symm : K →L⋆[ℂ] H))) := by
  obtain ⟨T⟩ := nonempty_orthoTriple_of_rank_ge_three hrank; let C := mkPerpChart T hbij horth
  obtain ⟨σ, hσ_cases, hL_smul, hL_norm⟩ := C.exists_semilinear_isometry
  have he₀_in := inner_self_of_norm_eq_one T.he₀; have hf₀_in := inner_self_of_norm_eq_one C.norm_f₀
  have hperp : ∀ x : H, ⟪T.e₀, x - ⟪T.e₀, x⟫_ℂ • T.e₀⟫_ℂ = 0 := fun x ↦ by
    rw [inner_sub_right, inner_smul_right, he₀_in, mul_one, sub_self]
  let UFun : H → K := fun x ↦ σ ⟪T.e₀, x⟫_ℂ • C.f₀ + C.L (x - ⟪T.e₀, x⟫_ℂ • T.e₀)
  have hU_add : ∀ x y : H, UFun (x + y) = UFun x + UFun y := fun x y ↦ by
    dsimp only [UFun]; rw [show (x + y) - ⟪T.e₀, x + y⟫_ℂ • T.e₀ =
        (x - ⟪T.e₀, x⟫_ℂ • T.e₀) + (y - ⟪T.e₀, y⟫_ℂ • T.e₀) by rw [inner_add_right, add_smul]; abel,
      C.map_add_perp _ _ (hperp x) (hperp y), inner_add_right, σ.map_add, add_smul]; abel
  have hU_smul : ∀ (c : ℂ) (x : H), UFun (c • x) = σ c • UFun x := fun c x ↦ by
    dsimp only [UFun]; rw [show c • x - ⟪T.e₀, c • x⟫_ℂ • T.e₀ = c • (x - ⟪T.e₀, x⟫_ℂ • T.e₀) by
      rw [inner_smul_right, smul_sub, mul_smul], hL_smul c (hperp x), inner_smul_right, σ.map_mul,
      smul_add, mul_smul]
  have hσ_norm : ∀ z : ℂ, ‖σ z‖ = ‖z‖ := fun z ↦ by rcases hσ_cases with h | h <;> simp [h]
  have hU_norm : ∀ x : H, ‖UFun x‖ = ‖x‖ := fun x ↦ by
    set α : ℂ := ⟪T.e₀, x⟫_ℂ; set v : H := x - α • T.e₀; have hv : ⟪T.e₀, v⟫_ℂ = 0 := hperp x
    have hsq_H : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [show x = α • T.e₀ + v by simp [v], norm_add_sq_of_orth
        (by rw [inner_smul_left, hv, mul_zero]), norm_smul, T.he₀, mul_one]
    have hsq_K : ‖UFun x‖ ^ 2 = ‖α‖ ^ 2 + ‖v‖ ^ 2 := by
      change ‖σ α • C.f₀ + C.L v‖ ^ 2 = ‖α‖ ^ 2 + ‖v‖ ^ 2
      rw [norm_add_sq_of_orth (by rw [inner_smul_left, C.orth_f₀ v, mul_zero]), norm_smul,
        C.norm_f₀, mul_one, hσ_norm, hL_norm v hv]
    nlinarith [norm_nonneg (UFun x), norm_nonneg x]
  have hU_surj : Function.Surjective UFun := fun y ↦ by
    set β : ℂ := ⟪C.f₀, y⟫_ℂ; set w : K := y - β • C.f₀
    obtain ⟨v, hv, hLv⟩ := C.surj_perp w (by
      rw [inner_sub_right, inner_smul_right, hf₀_in, mul_one, sub_self])
    obtain ⟨α, hα⟩ : ∃ α : ℂ, σ α = β := by
      rcases hσ_cases with h | h; · exact ⟨β, by simp [h]⟩
      exact ⟨conj β, by simp [h]⟩
    refine ⟨α • T.e₀ + v, ?_⟩; dsimp only [UFun]
    rw [show ⟪T.e₀, α • T.e₀ + v⟫_ℂ = α by
      rw [inner_add_right, inner_smul_right, he₀_in, mul_one, hv, add_zero], hα,
      add_sub_cancel_left, hLv, add_sub_cancel]
  have hΦ_ray : ∀ x : H, ‖x‖ = 1 → Φ (rankOne ℂ x x) = rankOne ℂ (UFun x) (UFun x) := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_zero_of_norm_eq_one hx
    rw [← rayProj_of_norm_eq_one hx, ← rayProj_of_norm_eq_one ((hU_norm x).trans hx)]
    set α : ℂ := ⟪T.e₀, x⟫_ℂ; set v : H := x - α • T.e₀; have hv : ⟪T.e₀, v⟫_ℂ = 0 := hperp x
    rcases eq_or_ne α 0 with hα0 | hα0
    · have hxv : x = v := by simp [v, hα0]
      have hUxv : UFun x = C.L v := by
        change σ α • C.f₀ + C.L v = C.L v; rw [hα0, σ.map_zero, zero_smul, zero_add]
      rw [hUxv, hxv, (C.ray_perp hv (hxv ▸ hx0)).2]
    · have hσα0 : σ α ≠ 0 := fun h0 ↦ hα0 (norm_eq_zero.mp ((hσ_norm α).symm.trans
        (by rw [h0, norm_zero])))
      have hUx_smul : UFun x = σ α • (C.f₀ + C.L (α⁻¹ • v)) := by
        change σ α • C.f₀ + C.L v = σ α • (C.f₀ + C.L (α⁻¹ • v))
        rw [hL_smul α⁻¹ hv, smul_add, smul_smul, ← σ.map_mul, mul_inv_cancel₀ hα0, σ.map_one,
          one_smul]
      rw [← rayProj_smul (inv_ne_zero hα0), show α⁻¹ • x = T.e₀ + α⁻¹ • v by
        rw [show x = α • T.e₀ + v by simp [v], smul_add, inv_smul_smul₀ hα0],
        C.ray_add (by rw [inner_smul_right, hv, mul_zero]), hUx_smul, rayProj_smul hσα0]
  rcases hσ_cases with hσ_id | hσ_conj
  · let U : H ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective
      { toFun := UFun, map_add' := hU_add,
        map_smul' := fun c x ↦ by simpa [hσ_id] using hU_smul c x, norm_map' := hU_norm } hU_surj
    exact Or.inl ⟨U, fun P ⟨x, hx, hP⟩ ↦ hP ▸ (hΦ_ray x hx).trans
      (linearIsometryEquiv_conj_rankOne U x x).symm⟩
  · let U : H ≃ₗᵢ⋆[ℂ] K := LinearIsometryEquiv.ofSurjective
      { toFun := UFun, map_add' := hU_add,
        map_smul' := fun c x ↦ by simpa [hσ_conj] using hU_smul c x, norm_map' := hU_norm } hU_surj
    exact Or.inr ⟨U, fun P ⟨x, hx, hP⟩ ↦ hP ▸ (hΦ_ray x hx).trans
      (antilinearIsometryEquiv_conj_rankOne U x x).symm⟩

/-- **Uhlhorn's theorem (bundled equivalence form)**: for complex inner product spaces `H, K` with
`3 ≤ Module.rank ℂ H`, every orthogonality-preserving bijection
`Φ : {P : H →L[ℂ] H // IsRankOneProjection P} ≃ {Q : K →L[ℂ] K // IsRankOneProjection Q}` is
induced by a linear isometric equivalence `U : H ≃ₗᵢ[ℂ] K` or a conjugate-linear isometric
equivalence `U : H ≃ₗᵢ⋆[ℂ] K`. -/
theorem exists_unitary_or_antiunitary_of_rankOneProjection_equiv (hrank : 3 ≤ Module.rank ℂ H)
    (Φ : {P : H →L[ℂ] H // IsRankOneProjection P} ≃ {Q : K →L[ℂ] K // IsRankOneProjection Q})
    (horth : ∀ P Q : {P : H →L[ℂ] H // IsRankOneProjection P},
      (P : H →L[ℂ] H) * (Q : H →L[ℂ] H) = 0 ↔ (Φ P : K →L[ℂ] K) * (Φ Q : K →L[ℂ] K) = 0) :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ P : {P : H →L[ℂ] H // IsRankOneProjection P},
      (Φ P : K →L[ℂ] K) = (U : H →L[ℂ] K).comp ((P : H →L[ℂ] H).comp (U.symm : K →L[ℂ] H))) ∨
    (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P : {P : H →L[ℂ] H // IsRankOneProjection P},
      (Φ P : K →L[ℂ] K) = (U : H →L⋆[ℂ] K).comp ((P : H →L[ℂ] H).comp (U.symm : K →L⋆[ℂ] H))) := by
  classical
  let Ψ : (H →L[ℂ] H) → (K →L[ℂ] K) := fun P ↦
    if hP : IsRankOneProjection P then (Φ ⟨P, hP⟩).val else 0
  have hΨ : ∀ {P : H →L[ℂ] H} (hP : IsRankOneProjection P), Ψ P = (Φ ⟨P, hP⟩).val :=
    fun {P} hP ↦ by simp only [Ψ, hP, ↓reduceDIte]
  have hbij : Set.BijOn Ψ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q} :=
    ⟨fun P hP ↦ by change IsRankOneProjection (Ψ P); rw [hΨ hP]; exact (Φ ⟨P, hP⟩).property,
     fun P₁ hP₁ P₂ hP₂ h_eq ↦ by
       rw [hΨ hP₁, hΨ hP₂] at h_eq; exact congrArg Subtype.val (Φ.injective (Subtype.ext h_eq)),
     fun Q hQ ↦ ⟨(Φ.symm ⟨Q, hQ⟩).val, (Φ.symm ⟨Q, hQ⟩).property,
       by rw [hΨ (Φ.symm ⟨Q, hQ⟩).property, Φ.apply_symm_apply]⟩⟩
  rcases exists_unitary_or_antiunitary_of_isRankOneProjection_bijOn hrank hbij
    (fun P Q hP hQ ↦ by rw [hΨ hP, hΨ hQ]; exact horth ⟨P, hP⟩ ⟨Q, hQ⟩) with ⟨U, hU⟩ | ⟨U, hU⟩
  · exact Or.inl ⟨U, fun P ↦ (hΨ P.property).symm.trans (hU P.val P.property)⟩
  · exact Or.inr ⟨U, fun P ↦ (hΨ P.property).symm.trans (hU P.val P.property)⟩

private lemma orth_bijOn_of_map_rankOne {Φ : (H →L[ℂ] H) → (K →L[ℂ] K)} (f : H ≃ K)
    (hnorm : ∀ x : H, ‖f x‖ = ‖x‖) (hinner0 : ∀ x y : H, ⟪x, y⟫_ℂ = 0 ↔ ⟪f x, f y⟫_ℂ = 0)
    (hmap : ∀ x : H, ‖x‖ = 1 → Φ (rankOne ℂ x x) = rankOne ℂ (f x) (f x))
    (hrec : ∀ P : H →L[ℂ] H, IsRankOneProjection P → ∀ x : H, f.symm ((Φ P) (f x)) = P x) :
    Set.BijOn Φ {P | IsRankOneProjection P} {Q | IsRankOneProjection Q} ∧
      ∀ P Q, IsRankOneProjection P → IsRankOneProjection Q → (P * Q = 0 ↔ Φ P * Φ Q = 0) := by
  refine ⟨⟨fun P ⟨x, hx, hP⟩ ↦ hP ▸ ⟨f x, (hnorm x).trans hx, hmap x hx⟩,
    fun P₁ hP₁ P₂ hP₂ heq ↦ ext fun x ↦ by rw [← hrec P₁ hP₁ x, ← hrec P₂ hP₂ x, heq],
    fun Q ⟨y, hy, hQ⟩ ↦ ?_⟩, fun P Q ⟨x, hx, hP⟩ ⟨y, hy, hQ⟩ ↦ ?_⟩
  · subst hQ; have hfx : ‖f.symm y‖ = 1 := (hnorm (f.symm y)).symm.trans
      (by rw [f.apply_symm_apply, hy])
    exact ⟨rankOne ℂ (f.symm y) (f.symm y), ⟨f.symm y, hfx, rfl⟩,
      by rw [hmap _ hfx, f.apply_symm_apply]⟩
  · subst hP; subst hQ; rw [hmap x hx, hmap y hy,
      rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one hx)
        (ne_zero_of_norm_eq_one hy),
      rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one ((hnorm x).trans hx))
        (ne_zero_of_norm_eq_one ((hnorm y).trans hy))]; exact hinner0 x y

/-- **Two-way Uhlhorn characterization**: on complex inner product spaces `H, K` with
`3 ≤ Module.rank ℂ H`, `Φ : (H →L[ℂ] H) → (K →L[ℂ] K)` restricts to an orthogonality-preserving
bijection between rank-one orthogonal projections iff `Φ` agrees on rank-one orthogonal projections
with conjugation by `U : H ≃ₗᵢ[ℂ] K` or `U : H ≃ₗᵢ⋆[ℂ] K`. -/
theorem isRankOneProjection_orth_bijOn_iff_exists_unitary_or_antiunitary
    (hrank : 3 ≤ Module.rank ℂ H) (Φ : (H →L[ℂ] H) → (K →L[ℂ] K)) :
    (Set.BijOn Φ {P : H →L[ℂ] H | IsRankOneProjection P}
        {Q : K →L[ℂ] K | IsRankOneProjection Q} ∧
      ∀ P Q : H →L[ℂ] H, IsRankOneProjection P → IsRankOneProjection Q →
        (P * Q = 0 ↔ Φ P * Φ Q = 0)) ↔
    ((∃ U : H ≃ₗᵢ[ℂ] K, ∀ P : H →L[ℂ] H, IsRankOneProjection P →
        Φ P = (U : H →L[ℂ] K).comp (P.comp (U.symm : K →L[ℂ] H))) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P : H →L[ℂ] H, IsRankOneProjection P →
        Φ P = (U : H →L⋆[ℂ] K).comp (P.comp (U.symm : K →L⋆[ℂ] H)))) := by
  refine ⟨fun ⟨hbij, horth⟩ ↦ exists_unitary_or_antiunitary_of_isRankOneProjection_bijOn hrank hbij
    horth, ?_⟩
  rintro (⟨U, hU⟩ | ⟨U, hU⟩)
  · exact orth_bijOn_of_map_rankOne U.toEquiv U.norm_map
      (fun x y ↦ by change ⟪x, y⟫_ℂ = 0 ↔ ⟪U x, U y⟫_ℂ = 0; rw [U.inner_map_map])
      (fun x hx ↦ (hU _ ⟨x, hx, rfl⟩).trans (linearIsometryEquiv_conj_rankOne U x x))
      (fun P hP x ↦ by rw [hU P hP]; simp [U.symm_apply_apply])
  · exact orth_bijOn_of_map_rankOne U.toEquiv U.norm_map
      (fun x y ↦ by
        change ⟪x, y⟫_ℂ = 0 ↔ ⟪U x, U y⟫_ℂ = 0
        rw [antilinearIsometryEquiv_inner_map_map, map_eq_zero])
      (fun x hx ↦ (hU _ ⟨x, hx, rfl⟩).trans (antilinearIsometryEquiv_conj_rankOne U x x))
      (fun P hP x ↦ by rw [hU P hP]; simp [U.symm_apply_apply])

end UhlhornTheorem

/-! ### Dimension-Two Sharpness Counterexample on `EuclideanSpace ℂ (Fin 2)` -/

section DimTwoCounterexample

private abbrev Proj₂ : Type :=
  {P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) // IsRankOneProjection P}

private lemma one_sub_isRankOneProjection_fin_two
    {Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} (hQ : IsRankOneProjection Q) :
    IsRankOneProjection (1 - Q) := by
  rcases hQ with ⟨u, hu, rfl⟩
  have hsum := TauCeti.stdQuaternionicStructure.rankOne_self_add_rankOne_map_self
    TauCeti.stdQuaternionicStructure_stdQuaternionicStructure finrank_euclideanSpace_fin u
  rw [hu, RCLike.ofReal_one, one_pow, one_smul, ← one_def] at hsum
  exact ⟨TauCeti.stdQuaternionicStructure u,
    (TauCeti.stdQuaternionicStructure.norm_map u).trans hu, (eq_sub_of_add_eq' hsum).symm⟩

private lemma mul_eq_zero_iff_eq_one_sub_fin_two
    {P Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) : P * Q = 0 ↔ Q = 1 - P := by
  refine ⟨fun hPQ ↦ ?_, fun hQ_eq ↦ by rw [hQ_eq]; exact hP.isStarProjection.mul_one_sub_self⟩
  have h1P_ro := one_sub_isRankOneProjection_fin_two hP
  have hle := (IsStarProjection.le_iff_mul_eq_right h1P_ro.isStarProjection hQ.isStarProjection).mpr
    (by rw [sub_mul, one_mul, hPQ, sub_zero])
  exact (((isRankOneProjection_iff_minimal (1 - P)).mp h1P_ro).2.2 Q
    hQ.isStarProjection hle).resolve_left hQ.ne_zero

private lemma norm_inner_eq_of_rankOne_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y x' y' : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1)
    (h1 : rankOne ℂ x' x' = rankOne ℂ x x) (h2 : rankOne ℂ y' y' = rankOne ℂ y y) :
    ‖⟪x', y'⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  obtain ⟨c₁, hc₁, rfl⟩ := (rankOne_self_eq_rankOne_self_iff hx hx').mp h1.symm
  obtain ⟨c₂, hc₂, rfl⟩ := (rankOne_self_eq_rankOne_self_iff hy hy').mp h2.symm
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hc₁, hc₂, one_mul,
    one_mul]

/-- **Sharpness of `3 ≤ Module.rank ℂ H` in Uhlhorn's theorem**: on `EuclideanSpace ℂ (Fin 2)`,
there exists an orthogonality-preserving bijection
`Φ : {P // IsRankOneProjection P} ≃ {P // IsRankOneProjection P}` induced by neither unitary nor
antiunitary conjugation. -/
theorem exists_rankOneProjection_equiv_not_unitary_or_antiunitary_fin_two :
    ∃ Φ : {P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) // IsRankOneProjection P} ≃
        {P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) // IsRankOneProjection P},
      (∀ P Q : {P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) //
          IsRankOneProjection P}, P.val * Q.val = 0 ↔ (Φ P).val * (Φ Q).val = 0) ∧
      ¬ (∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2), ∀ P,
          (Φ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
            (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
              ((P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
                (U.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) ∧
      ¬ (∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2), ∀ P,
          (Φ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
            (U : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)).comp
              ((P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).comp
                (U.symm : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)))) := by
  classical
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e₀ e₀
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 - P₀
  have hP₀ : IsRankOneProjection P₀ := ⟨e₀, he₀, rfl⟩
  have hP₁ : IsRankOneProjection P₁ := one_sub_isRankOneProjection_fin_two hP₀
  have hP₁_eq : P₁ = rankOne ℂ e₁ e₁ := ((mul_eq_zero_iff_eq_one_sub_fin_two hP₀ ⟨e₁, he₁, rfl⟩).mp
    (by rw [rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one he₀)
          (ne_zero_of_norm_eq_one he₁)]; simp [e₀, e₁, EuclideanSpace.inner_single_left])).symm
  let p₀ : Proj₂ := ⟨P₀, hP₀⟩; let p₁ : Proj₂ := ⟨P₁, hP₁⟩; let Φ := Equiv.swap p₀ p₁
  let compl : Proj₂ → Proj₂ := fun P ↦ ⟨1 - P.val, one_sub_isRankOneProjection_fin_two P.property⟩
  have hcp₀ : compl p₀ = p₁ := rfl; have hcp₁ : compl p₁ = p₀ := Subtype.ext (sub_sub_cancel 1 P₀)
  have hcinv : ∀ P, compl (compl P) = P := fun P ↦ Subtype.ext (sub_sub_cancel 1 P.val)
  have hswap : ∀ P, Φ (compl P) = compl (Φ P) := fun P ↦ by
    by_cases h0 : P = p₀; · rw [h0, hcp₀, Equiv.swap_apply_right, Equiv.swap_apply_left, hcp₁]
    by_cases h1 : P = p₁; · rw [h1, hcp₁, Equiv.swap_apply_left, Equiv.swap_apply_right, hcp₀]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (by rw [← hcinv P, h, hcp₀]))
      (fun h ↦ h0 (by rw [← hcinv P, h, hcp₁])), Equiv.swap_apply_of_ne_of_ne h0 h1]
  have horth : ∀ P Q : Proj₂, P.val * Q.val = 0 ↔ (Φ P).val * (Φ Q).val = 0 := fun P Q ↦ by
    rw [mul_eq_zero_iff_eq_one_sub_fin_two P.property Q.property,
      mul_eq_zero_iff_eq_one_sub_fin_two (Φ P).property
      (Φ Q).property]; change Q.val = (compl P).val ↔ (Φ Q).val = (compl (Φ P)).val
    rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← hswap P]; exact Φ.apply_eq_iff_eq.symm
  let w : EuclideanSpace ℂ (Fin 2) := ((3 / 5 : ℝ) : ℂ) • e₀ + ((4 / 5 : ℝ) : ℂ) • e₁
  have hw0 : w.ofLp 0 = (3 / 5 : ℂ) := by simp [w, e₀, e₁]
  have hw1 : w.ofLp 1 = (4 / 5 : ℂ) := by simp [w, e₀, e₁]
  have hw : ‖w‖ = 1 := by
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hw0, hw1]; norm_num
    nlinarith [norm_nonneg w]
  let qw : Proj₂ := ⟨rankOne ℂ w w, ⟨w, hw, rfl⟩⟩
  have he₀_w : ⟪e₀, w⟫_ℂ = (3 / 5 : ℂ) := by simp [e₀, EuclideanSpace.inner_single_left, hw0]
  have he₁_w : ⟪e₁, w⟫_ℂ = (4 / 5 : ℂ) := by simp [e₁, EuclideanSpace.inner_single_left, hw1]
  have hqw₀ : qw ≠ p₀ := fun h ↦ by
    have hn := norm_inner_eq_of_rankOne_eq he₀ he₀ hw he₀ (congrArg Subtype.val h) rfl
    rw [inner_self_of_norm_eq_one he₀, ← inner_conj_symm, RCLike.norm_conj, he₀_w] at hn
    norm_num at hn
  have hqw₁ : qw ≠ p₁ := fun h ↦ by
    have hn := norm_inner_eq_of_rankOne_eq he₁ he₁ hw he₁
      ((congrArg Subtype.val h).trans hP₁_eq) rfl
    rw [inner_self_of_norm_eq_one he₁, ← inner_conj_symm, RCLike.norm_conj, he₁_w] at hn
    norm_num at hn
  have hΦ_p₀ : (Φ p₀).val = rankOne ℂ e₁ e₁ := by
    change (Equiv.swap p₀ p₁ p₀).val = rankOne ℂ e₁ e₁; rw [Equiv.swap_apply_left]; exact hP₁_eq
  have hΦ_qw : (Φ qw).val = rankOne ℂ w w := by
    change (Equiv.swap p₀ p₁ qw).val = rankOne ℂ w w; rw [Equiv.swap_apply_of_ne_of_ne hqw₀ hqw₁]
  refine ⟨Φ, horth, ?_, ?_⟩ <;> rintro ⟨U, hU⟩
  · have h1 := (hΦ_p₀.symm.trans (hU p₀)).trans (linearIsometryEquiv_conj_rankOne U e₀ e₀)
    have h2 := (hΦ_qw.symm.trans (hU qw)).trans (linearIsometryEquiv_conj_rankOne U w w)
    have hn := norm_inner_eq_of_rankOne_eq he₁ hw ((U.norm_map e₀).trans he₀)
      ((U.norm_map w).trans hw) h1.symm h2.symm
    rw [U.inner_map_map, he₀_w, he₁_w] at hn; norm_num at hn
  · have h1 := (hΦ_p₀.symm.trans (hU p₀)).trans (antilinearIsometryEquiv_conj_rankOne U e₀ e₀)
    have h2 := (hΦ_qw.symm.trans (hU qw)).trans (antilinearIsometryEquiv_conj_rankOne U w w)
    have hn := norm_inner_eq_of_rankOne_eq he₁ hw ((U.norm_map e₀).trans he₀)
      ((U.norm_map w).trans hw) h1.symm h2.symm
    rw [antilinearIsometryEquiv_inner_map_map, RCLike.norm_conj, he₀_w, he₁_w] at hn
    norm_num at hn

end DimTwoCounterexample

end PaperLib.ContinuousLinearMap

end
