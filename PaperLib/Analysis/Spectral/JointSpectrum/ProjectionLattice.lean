module

public import PaperLib.Analysis.Spectral.JointSpectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Orthogonal Projection Lattice and Rank Calculus

Lattice operations (`projJoin`, `projMeet`, `projISup`, `projIInf`), rank (`projRank`), and
rank-one projections (`spanSingletonProj`) for bounded operators and orthogonal projections on a
finite-dimensional complex Hilbert space, including modular rank additivity, orthogonal rank-one
decomposition, and codimension-one infimum representation.

## Main declarations

* `ContinuousLinearMap.projRange`, `ContinuousLinearMap.projRank`,
  `ContinuousLinearMap.projJoin`, `ContinuousLinearMap.projMeet`,
  `ContinuousLinearMap.projISup`, `ContinuousLinearMap.projIInf`,
  `ContinuousLinearMap.spanSingletonProj`.
* `ContinuousLinearMap.projRank_projJoin_add_projRank_projMeet`.
* `IsStarProjection.eq_starProjection_projRange`,
  `IsStarProjection.mem_projRange_iff`,
  `IsStarProjection.le_iff_projRange_le`,
  `IsStarProjection.one_sub_projRange`,
  `IsStarProjection.projRank_one_sub`,
  `IsStarProjection.mul_eq_zero_iff_projRange_le_orthogonal`,
  `IsStarProjection.mul_eq_zero_iff_inner_eq_zero`,
  `IsStarProjection.projJoin_eq_add_of_mul_eq_zero`,
  `IsStarProjection.one_sub_projJoin`, `IsStarProjection.one_sub_projMeet`,
  `IsStarProjection.one_sub_projISup`, `IsStarProjection.one_sub_projIInf`,
  `IsStarProjection.eq_of_le_of_projRank_eq`,
  `IsStarProjection.projRank_eq_one_iff`,
  `IsStarProjection.exists_sum_rankOneProj`,
  `IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero`,
  `IsStarProjection.exists_eq_projIInf_codimOne`.

## References

* Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, Xin Yi, *Joint spectrum shrinking maps on
  projections*, arXiv:2212.12895 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace ContinuousLinearMap

section ProjRangeRank

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The range submodule `range P` of a bounded operator `P : H →L[ℂ] H`. -/
@[expose] def projRange (P : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.range P.toLinearMap

/-- Definitional unfolding of `ContinuousLinearMap.projRange`. -/
theorem projRange_def (P : H →L[ℂ] H) :
    P.projRange = LinearMap.range P.toLinearMap :=
  rfl

@[simp, grind =]
theorem mem_projRange_iff (P : H →L[ℂ] H) (x : H) :
    x ∈ P.projRange ↔ ∃ y, P y = x :=
  Iff.rfl

/-- `P.projRange` agrees with `P.range`. -/
theorem projRange_eq_range (P : H →L[ℂ] H) :
    P.projRange = P.range :=
  rfl

@[simp]
theorem projRange_zero : (0 : H →L[ℂ] H).projRange = ⊥ :=
  LinearMap.range_zero

@[simp]
theorem projRange_one : (1 : H →L[ℂ] H).projRange = ⊤ :=
  LinearMap.range_id

theorem projRange_unitaryStarConj (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    (unitaryStarConj U T).projRange = T.projRange.map U.symm.toLinearMap :=
  range_unitaryStarConj U T

theorem projRange_antiunitaryConj (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    (antiunitaryConj U T).projRange = T.projRange.map U.symm.toLinearMap :=
  range_antiunitaryConj U T

/-- The rank `Module.finrank ℂ P.projRange` of a bounded operator `P : H →L[ℂ] H`. -/
@[expose] noncomputable def projRank (P : H →L[ℂ] H) : ℕ :=
  Module.finrank ℂ P.projRange

/-- Definitional unfolding of `ContinuousLinearMap.projRank`. -/
theorem projRank_def (P : H →L[ℂ] H) :
    P.projRank = Module.finrank ℂ P.projRange :=
  rfl

@[simp]
theorem projRank_zero : (0 : H →L[ℂ] H).projRank = 0 := by
  rw [projRank_def, projRange_zero, finrank_bot]

@[simp]
theorem projRank_one : (1 : H →L[ℂ] H).projRank = Module.finrank ℂ H := by
  rw [projRank_def, projRange_one, finrank_top]

theorem projRank_unitaryStarConj (U : H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    (unitaryStarConj U T).projRank = T.projRank := by
  rw [projRank_def, projRank_def, projRange_unitaryStarConj]
  exact LinearEquiv.finrank_map_eq U.symm.toLinearEquiv T.projRange

theorem projRank_antiunitaryConj (U : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) :
    (antiunitaryConj U T).projRank = T.projRank := by
  rw [projRank_def, projRank_def, projRange_antiunitaryConj]
  let e := U.symm.toLinearEquiv.submoduleMap T.projRange
  have hbij : Function.Bijective (starRingEnd ℂ) :=
    ⟨star_injective, fun z ↦ ⟨star z, star_star z⟩⟩
  have hrank : Module.rank ℂ (T.projRange.map U.symm.toLinearMap) =
      Module.rank ℂ T.projRange :=
    (rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv hbij
      (fun r m ↦ e.map_smul' r m)).symm
  exact congrArg Cardinal.toNat hrank

/-- The orthogonal projection onto the span `ℂ ∙ v` (rank `1` for `v ≠ 0`, and `0` for `v = 0`). -/
@[expose] noncomputable def spanSingletonProj (v : H) : H →L[ℂ] H :=
  (ℂ ∙ v).starProjection

/-- Definitional unfolding of `ContinuousLinearMap.spanSingletonProj`. -/
theorem spanSingletonProj_def (v : H) :
    spanSingletonProj v = (ℂ ∙ v).starProjection :=
  rfl

@[simp]
theorem spanSingletonProj_isStarProjection [CompleteSpace H] (v : H) :
    IsStarProjection (spanSingletonProj v) :=
  isStarProjection_starProjection

@[simp]
theorem projRange_spanSingletonProj (v : H) :
    (spanSingletonProj v).projRange = ℂ ∙ v := by
  rw [projRange_eq_range, spanSingletonProj_def, (ℂ ∙ v).range_starProjection]

/-- Explicit evaluation formula `spanSingletonProj v x = (⟪v, x⟫_ℂ / ‖v‖ ^ 2) • v`. -/
theorem spanSingletonProj_apply (v x : H) :
    spanSingletonProj v x = (⟪v, x⟫_ℂ / ((‖v‖ : ℂ) ^ 2)) • v := by
  rw [spanSingletonProj_def, Submodule.starProjection_singleton]
  simp [div_eq_inv_mul, sq]

@[simp]
theorem spanSingletonProj_zero : spanSingletonProj (0 : H) = 0 := by
  ext x
  simp [spanSingletonProj_apply]

@[simp]
theorem spanSingletonProj_self (v : H) :
    spanSingletonProj v v = v := by
  rw [spanSingletonProj_def, Submodule.starProjection_eq_self_iff]
  exact Submodule.mem_span_singleton_self v

theorem spanSingletonProj_smul [CompleteSpace H] {c : ℂ} (hc : c ≠ 0) (v : H) :
    spanSingletonProj (c • v) = spanSingletonProj v := by
  refine (IsStarProjection.ext_iff (spanSingletonProj_isStarProjection _)
    (spanSingletonProj_isStarProjection _)).mpr ?_
  rw [← projRange_eq_range, ← projRange_eq_range, projRange_spanSingletonProj,
    projRange_spanSingletonProj]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) v

/-- `spanSingletonProj v` has rank `1` whenever `v ≠ 0`. -/
theorem projRank_spanSingletonProj {v : H} (hv : v ≠ 0) :
    (spanSingletonProj v).projRank = 1 := by
  rw [projRank_def, projRange_spanSingletonProj, finrank_span_singleton hv]

end ProjRangeRank

end ContinuousLinearMap

namespace IsStarProjection

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a star projection `P`, `⟪P x, x⟫_ℂ = ‖P x‖ ^ 2`. -/
theorem inner_apply_self {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (x : H) :
    ⟪P x, x⟫_ℂ = ((‖P x‖ : ℂ) ^ 2) := by
  have h1 : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    calc
      ⟪P x, x⟫_ℂ = ⟪(P * P) x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
      _ = ⟪P (P x), x⟫_ℂ := rfl
      _ = ⟪P x, (star P) x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪P x, P x⟫_ℂ := by rw [hP.isSelfAdjoint.star_eq]
  rw [h1, inner_self_eq_norm_sq_to_K]
  rfl

/-- Two star projections with the same range are equal. -/
theorem projRange_injective {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : P.projRange = Q.projRange) :
    P = Q :=
  (ContinuousLinearMap.IsStarProjection.ext_iff hP hQ).mpr h

/-- Orthogonality of star projections is symmetric: `P * Q = 0 ↔ Q * P = 0`. -/
theorem mul_eq_zero_iff_comm {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q = 0 ↔ Q * P = 0 := by
  constructor
  · intro h
    have hs := congrArg star h
    simpa only [star_mul, star_zero, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using hs
  · intro h
    have hs := congrArg star h
    simpa only [star_mul, star_zero, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using hs

/-- The sum of two orthogonal star projections is a star projection. -/
theorem isStarProjection_add_of_mul_eq_zero {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = 0) :
    IsStarProjection (P + Q) := by
  have hQP : Q * P = 0 := (hP.mul_eq_zero_iff_comm hQ).mp hPQ
  refine ⟨?_, hP.isSelfAdjoint.add hQ.isSelfAdjoint⟩
  change (P + Q) * (P + Q) = P + Q
  rw [add_mul, mul_add, mul_add, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq, hPQ, hQP,
    add_zero, zero_add]

end CompleteHilbert

end IsStarProjection

namespace ContinuousLinearMap

section FiniteDimLattice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section

variable [FiniteDimensional ℂ H]

/-- The rank of any bounded operator is bounded above by `Module.finrank ℂ H`. -/
theorem projRank_le_finrank (P : H →L[ℂ] H) :
    P.projRank ≤ Module.finrank ℂ H :=
  Submodule.finrank_le P.projRange

/-- A bounded operator on a finite-dimensional space has rank `0` iff it is `0`. -/
theorem projRank_eq_zero_iff (P : H →L[ℂ] H) :
    P.projRank = 0 ↔ P = 0 := by
  rw [projRank_def, Submodule.finrank_eq_zero, projRange_def, LinearMap.range_eq_bot]
  exact ⟨fun h ↦ by ext x; simpa using LinearMap.congr_fun h x, fun h ↦ by simp [h]⟩

/-- The lattice join `P ∨ Q` of two operators, defined as the orthogonal projection onto
`P.projRange ⊔ Q.projRange`. -/
@[expose] noncomputable def projJoin (P Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (P.projRange ⊔ Q.projRange).starProjection

/-- Definitional unfolding of `ContinuousLinearMap.projJoin`. -/
theorem projJoin_def (P Q : H →L[ℂ] H) :
    projJoin P Q = (P.projRange ⊔ Q.projRange).starProjection :=
  rfl

/-- The lattice meet `P ∧ Q` of two operators, defined as the orthogonal projection onto
`P.projRange ⊓ Q.projRange`. -/
@[expose] noncomputable def projMeet (P Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (P.projRange ⊓ Q.projRange).starProjection

/-- Definitional unfolding of `ContinuousLinearMap.projMeet`. -/
theorem projMeet_def (P Q : H →L[ℂ] H) :
    projMeet P Q = (P.projRange ⊓ Q.projRange).starProjection :=
  rfl

/-- The indexed lattice supremum `⨆ i, P i`, defined as the orthogonal projection onto
`⨆ i, (P i).projRange`. -/
@[expose] noncomputable def projISup {ι : Type*} (P : ι → H →L[ℂ] H) : H →L[ℂ] H :=
  (⨆ i, (P i).projRange).starProjection

/-- Definitional unfolding of `ContinuousLinearMap.projISup`. -/
theorem projISup_def {ι : Type*} (P : ι → H →L[ℂ] H) :
    projISup P = (⨆ i, (P i).projRange).starProjection :=
  rfl

/-- The indexed lattice infimum `⨅ i, P i`, defined as the orthogonal projection onto
`⨅ i, (P i).projRange`. -/
@[expose] noncomputable def projIInf {ι : Type*} (P : ι → H →L[ℂ] H) : H →L[ℂ] H :=
  (⨅ i, (P i).projRange).starProjection

/-- Definitional unfolding of `ContinuousLinearMap.projIInf`. -/
theorem projIInf_def {ι : Type*} (P : ι → H →L[ℂ] H) :
    projIInf P = (⨅ i, (P i).projRange).starProjection :=
  rfl

@[simp]
theorem projRange_starProjection (U : Submodule ℂ H) :
    U.starProjection.projRange = U := by
  rw [projRange_eq_range, U.range_starProjection]

end

section

variable [CompleteSpace H] [FiniteDimensional ℂ H]

@[simp]
theorem projJoin_isStarProjection (P Q : H →L[ℂ] H) :
    IsStarProjection (projJoin P Q) :=
  isStarProjection_starProjection

@[simp]
theorem projMeet_isStarProjection (P Q : H →L[ℂ] H) :
    IsStarProjection (projMeet P Q) :=
  isStarProjection_starProjection

@[simp]
theorem projISup_isStarProjection {ι : Type*} (P : ι → H →L[ℂ] H) :
    IsStarProjection (projISup P) :=
  isStarProjection_starProjection

@[simp]
theorem projIInf_isStarProjection {ι : Type*} (P : ι → H →L[ℂ] H) :
    IsStarProjection (projIInf P) :=
  isStarProjection_starProjection

end

section

variable [FiniteDimensional ℂ H]

@[simp]
theorem projRange_projJoin (P Q : H →L[ℂ] H) :
    (projJoin P Q).projRange = P.projRange ⊔ Q.projRange :=
  projRange_starProjection _

@[simp]
theorem projRange_projMeet (P Q : H →L[ℂ] H) :
    (projMeet P Q).projRange = P.projRange ⊓ Q.projRange :=
  projRange_starProjection _

@[simp]
theorem projRange_projISup {ι : Type*} (P : ι → H →L[ℂ] H) :
    (projISup P).projRange = ⨆ i, (P i).projRange :=
  projRange_starProjection _

@[simp]
theorem projRange_projIInf {ι : Type*} (P : ι → H →L[ℂ] H) :
    (projIInf P).projRange = ⨅ i, (P i).projRange :=
  projRange_starProjection _

theorem projJoin_comm (P Q : H →L[ℂ] H) :
    projJoin P Q = projJoin Q P := by
  simp only [projJoin_def, sup_comm]

theorem projMeet_comm (P Q : H →L[ℂ] H) :
    projMeet P Q = projMeet Q P := by
  simp only [projMeet_def, inf_comm]

theorem projJoin_assoc (P Q R : H →L[ℂ] H) :
    projJoin (projJoin P Q) R = projJoin P (projJoin Q R) := by
  simp only [projJoin_def, projRange_starProjection, sup_assoc]

theorem projMeet_assoc (P Q R : H →L[ℂ] H) :
    projMeet (projMeet P Q) R = projMeet P (projMeet Q R) := by
  simp only [projMeet_def, projRange_starProjection, inf_assoc]

theorem projJoin_eq_one_iff (P Q : H →L[ℂ] H) :
    projJoin P Q = 1 ↔ P.projRange ⊔ Q.projRange = ⊤ := by
  rw [projJoin_def, ← Submodule.starProjection_top', Submodule.starProjection_inj]

theorem projMeet_eq_zero_iff (P Q : H →L[ℂ] H) :
    projMeet P Q = 0 ↔ P.projRange ⊓ Q.projRange = ⊥ := by
  rw [projMeet_def, ← Submodule.starProjection_bot, Submodule.starProjection_inj]

theorem projISup_eq_one_iff {ι : Type*} (P : ι → H →L[ℂ] H) :
    projISup P = 1 ↔ ⨆ i, (P i).projRange = ⊤ := by
  rw [projISup_def, ← Submodule.starProjection_top', Submodule.starProjection_inj]

theorem projIInf_eq_zero_iff {ι : Type*} (P : ι → H →L[ℂ] H) :
    projIInf P = 0 ↔ ⨅ i, (P i).projRange = ⊥ := by
  rw [projIInf_def, ← Submodule.starProjection_bot, Submodule.starProjection_inj]

/-- The modular rank identity `rank(P ∨ Q) + rank(P ∧ Q) = rank(P) + rank(Q)`. -/
theorem projRank_projJoin_add_projRank_projMeet (P Q : H →L[ℂ] H) :
    (projJoin P Q).projRank + (projMeet P Q).projRank = P.projRank + Q.projRank := by
  rw [projRank_def, projRank_def, projRank_def, projRank_def, projRange_projJoin,
    projRange_projMeet]
  exact Submodule.finrank_sup_add_finrank_inf_eq P.projRange Q.projRange

end

end FiniteDimLattice

end ContinuousLinearMap

namespace IsStarProjection

section FiniteDimLattice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Every star projection on a finite-dimensional Hilbert space equals the orthogonal projection
onto its range. -/
theorem eq_starProjection_projRange {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    P = P.projRange.starProjection := by
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  exact h

/-- For a star projection `P`, `x ∈ P.projRange` iff `P x = x`. -/
theorem mem_projRange_iff {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (x : H) :
    x ∈ P.projRange ↔ P x = x := by
  conv_rhs => rw [hP.eq_starProjection_projRange]
  exact Submodule.starProjection_eq_self_iff.symm

/-- For a star projection `P`, the kernel of `P` equals the orthogonal complement of its range. -/
theorem ker_eq_orthogonal_projRange {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    LinearMap.ker P.toLinearMap = P.projRangeᗮ := by
  conv_lhs => rw [hP.eq_starProjection_projRange]
  exact P.projRange.ker_starProjection

/-- For a star projection `P`, `P x = 0` iff `x` is orthogonal to `P.projRange`. -/
theorem apply_eq_zero_iff {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (x : H) :
    P x = 0 ↔ x ∈ P.projRangeᗮ := by
  rw [← hP.ker_eq_orthogonal_projRange, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- The Loewner order on star projections coincides with inclusion of ranges. -/
theorem le_iff_projRange_le {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ P.projRange ≤ Q.projRange := by
  conv_lhs => rw [hP.eq_starProjection_projRange, hQ.eq_starProjection_projRange]
  exact Submodule.starProjection_le_starProjection_iff

/-- A star projection has full rank iff it equals `1`. -/
theorem projRank_eq_finrank_iff {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    P.projRank = Module.finrank ℂ H ↔ P = 1 := by
  constructor
  · intro h
    have htop : P.projRange = ⊤ := Submodule.eq_top_of_finrank_eq h
    exact hP.projRange_injective (.one (H →L[ℂ] H))
      (by rw [htop, ContinuousLinearMap.projRange_one])
  · rintro rfl
    exact ContinuousLinearMap.projRank_one

/-- The range of `1 - P` is the orthogonal complement `P.projRangeᗮ`. -/
theorem one_sub_projRange {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    (1 - P).projRange = P.projRangeᗮ := by
  have h1 : 1 - P = P.projRangeᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', ← hP.eq_starProjection_projRange]
  rw [h1, ContinuousLinearMap.projRange_starProjection]

/-- The rank of `1 - P` equals `finrank ℂ H - P.projRank`. -/
theorem projRank_one_sub {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    (1 - P).projRank = Module.finrank ℂ H - P.projRank := by
  rw [ContinuousLinearMap.projRank_def, ContinuousLinearMap.projRank_def, hP.one_sub_projRange]
  have h := P.projRange.finrank_add_finrank_orthogonal
  omega

/-- Two star projections satisfy `P * Q = 0` iff `P.projRange ≤ Q.projRangeᗮ`. -/
theorem mul_eq_zero_iff_projRange_le_orthogonal {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q = 0 ↔ P.projRange ≤ Q.projRangeᗮ := by
  conv_lhs => rw [hP.eq_starProjection_projRange, hQ.eq_starProjection_projRange]
  rw [ContinuousLinearMap.mul_def, Submodule.starProjection_comp_starProjection_eq_zero_iff]
  exact Submodule.isOrtho_iff_le

/-- Two star projections satisfy `P * Q = 0` iff their ranges are pairwise orthogonal. -/
theorem mul_eq_zero_iff_inner_eq_zero {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q = 0 ↔ ∀ x y, P x = x → Q y = y → ⟪x, y⟫_ℂ = 0 := by
  rw [hP.mul_eq_zero_iff_projRange_le_orthogonal hQ]
  constructor
  · intro h x y hx hy
    have hx' : x ∈ Q.projRangeᗮ := h ((hP.mem_projRange_iff x).mpr hx)
    have hy' : y ∈ Q.projRange := (hQ.mem_projRange_iff y).mpr hy
    exact Submodule.inner_left_of_mem_orthogonal hy' hx'
  · intro h x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact inner_eq_zero_symm.mp
      (h x y ((hP.mem_projRange_iff x).mp hx) ((hQ.mem_projRange_iff y).mp hy))

/-- Two star projections satisfy `P * Q = 0` iff `P ≤ 1 - Q`. -/
theorem mul_eq_zero_iff_le_one_sub {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q = 0 ↔ P ≤ 1 - Q := by
  rw [hP.mul_eq_zero_iff_projRange_le_orthogonal hQ, ← hQ.one_sub_projRange,
    hP.le_iff_projRange_le hQ.one_sub]

/-- The join of two orthogonal star projections equals their sum. -/
theorem projJoin_eq_add_of_mul_eq_zero {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P * Q = 0) :
    ContinuousLinearMap.projJoin P Q = P + Q := by
  have hQP : Q * P = 0 := (hP.mul_eq_zero_iff_comm hQ).mp hPQ
  have hadd : IsStarProjection (P + Q) := hP.isStarProjection_add_of_mul_eq_zero hQ hPQ
  refine (ContinuousLinearMap.projJoin_isStarProjection P Q).projRange_injective hadd ?_
  rw [ContinuousLinearMap.projRange_projJoin]
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · intro x hx
      rw [hadd.mem_projRange_iff, add_apply, (hP.mem_projRange_iff x).mp hx]
      have hQx : Q x = 0 := by
        rw [← (hP.mem_projRange_iff x).mp hx]
        exact DFunLike.congr_fun hQP x
      rw [hQx, add_zero]
    · intro x hx
      rw [hadd.mem_projRange_iff, add_apply, (hQ.mem_projRange_iff x).mp hx]
      have hPx : P x = 0 := by
        rw [← (hQ.mem_projRange_iff x).mp hx]
        exact DFunLike.congr_fun hPQ x
      rw [hPx, zero_add]
  · rintro _ ⟨y, rfl⟩
    exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩

theorem projJoin_le_iff {P Q R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R) :
    ContinuousLinearMap.projJoin P Q ≤ R ↔ P ≤ R ∧ Q ≤ R := by
  rw [(ContinuousLinearMap.projJoin_isStarProjection P Q).le_iff_projRange_le hR,
    ContinuousLinearMap.projRange_projJoin, sup_le_iff,
    hP.le_iff_projRange_le hR, hQ.le_iff_projRange_le hR]

theorem le_projJoin_left {P Q : H →L[ℂ] H} (hP : IsStarProjection P) :
    P ≤ ContinuousLinearMap.projJoin P Q := by
  rw [hP.le_iff_projRange_le (ContinuousLinearMap.projJoin_isStarProjection P Q),
    ContinuousLinearMap.projRange_projJoin]
  exact le_sup_left

theorem le_projJoin_right {P Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    Q ≤ ContinuousLinearMap.projJoin P Q := by
  rw [hQ.le_iff_projRange_le (ContinuousLinearMap.projJoin_isStarProjection P Q),
    ContinuousLinearMap.projRange_projJoin]
  exact le_sup_right

theorem projMeet_le_left {P Q : H →L[ℂ] H} (hP : IsStarProjection P) :
    ContinuousLinearMap.projMeet P Q ≤ P := by
  rw [(ContinuousLinearMap.projMeet_isStarProjection P Q).le_iff_projRange_le hP,
    ContinuousLinearMap.projRange_projMeet]
  exact inf_le_left

theorem projMeet_le_right {P Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    ContinuousLinearMap.projMeet P Q ≤ Q := by
  rw [(ContinuousLinearMap.projMeet_isStarProjection P Q).le_iff_projRange_le hQ,
    ContinuousLinearMap.projRange_projMeet]
  exact inf_le_right

theorem le_projMeet_iff {P Q R : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hR : IsStarProjection R) :
    R ≤ ContinuousLinearMap.projMeet P Q ↔ R ≤ P ∧ R ≤ Q := by
  rw [hR.le_iff_projRange_le (ContinuousLinearMap.projMeet_isStarProjection P Q),
    ContinuousLinearMap.projRange_projMeet, le_inf_iff,
    hR.le_iff_projRange_le hP, hR.le_iff_projRange_le hQ]

theorem projISup_le_iff {ι : Type*} {P : ι → H →L[ℂ] H} {R : H →L[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) (hR : IsStarProjection R) :
    ContinuousLinearMap.projISup P ≤ R ↔ ∀ i, P i ≤ R := by
  rw [(ContinuousLinearMap.projISup_isStarProjection P).le_iff_projRange_le hR,
    ContinuousLinearMap.projRange_projISup, iSup_le_iff]
  exact forall_congr' fun i ↦ ((hP i).le_iff_projRange_le hR).symm

theorem le_projISup {ι : Type*} {P : ι → H →L[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) (i : ι) :
    P i ≤ ContinuousLinearMap.projISup P := by
  rw [(hP i).le_iff_projRange_le (ContinuousLinearMap.projISup_isStarProjection P),
    ContinuousLinearMap.projRange_projISup]
  exact le_iSup (fun j ↦ (P j).projRange) i

theorem le_projIInf_iff {ι : Type*} {P : ι → H →L[ℂ] H} {R : H →L[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) (hR : IsStarProjection R) :
    R ≤ ContinuousLinearMap.projIInf P ↔ ∀ i, R ≤ P i := by
  rw [hR.le_iff_projRange_le (ContinuousLinearMap.projIInf_isStarProjection P),
    ContinuousLinearMap.projRange_projIInf, le_iInf_iff]
  exact forall_congr' fun i ↦ (hR.le_iff_projRange_le (hP i)).symm

theorem projIInf_le {ι : Type*} {P : ι → H →L[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) (i : ι) :
    ContinuousLinearMap.projIInf P ≤ P i := by
  rw [(ContinuousLinearMap.projIInf_isStarProjection P).le_iff_projRange_le (hP i),
    ContinuousLinearMap.projRange_projIInf]
  exact iInf_le (fun j ↦ (P j).projRange) i

/-- De Morgan law: `1 - (P ∨ Q) = (1 - P) ∧ (1 - Q)`. -/
theorem one_sub_projJoin {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    1 - ContinuousLinearMap.projJoin P Q = ContinuousLinearMap.projMeet (1 - P) (1 - Q) := by
  refine (ContinuousLinearMap.projJoin_isStarProjection P Q).one_sub.projRange_injective
    (ContinuousLinearMap.projMeet_isStarProjection _ _) ?_
  rw [(ContinuousLinearMap.projJoin_isStarProjection P Q).one_sub_projRange,
    ContinuousLinearMap.projRange_projJoin,
    ContinuousLinearMap.projRange_projMeet, hP.one_sub_projRange, hQ.one_sub_projRange,
    Submodule.inf_orthogonal]

/-- De Morgan law: `1 - (P ∧ Q) = (1 - P) ∨ (1 - Q)`. -/
theorem one_sub_projMeet {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    1 - ContinuousLinearMap.projMeet P Q = ContinuousLinearMap.projJoin (1 - P) (1 - Q) := by
  have h := IsStarProjection.one_sub_projJoin hP.one_sub hQ.one_sub
  rw [sub_sub_cancel, sub_sub_cancel] at h
  rw [← h, sub_sub_cancel]

/-- De Morgan law: `1 - (⨆ i, P i) = ⨅ i, (1 - P i)`. -/
theorem one_sub_projISup {ι : Type*} {P : ι → H →L[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) :
    1 - ContinuousLinearMap.projISup P = ContinuousLinearMap.projIInf (fun i ↦ 1 - P i) := by
  refine (ContinuousLinearMap.projISup_isStarProjection P).one_sub.projRange_injective
    (ContinuousLinearMap.projIInf_isStarProjection _) ?_
  rw [(ContinuousLinearMap.projISup_isStarProjection P).one_sub_projRange,
    ContinuousLinearMap.projRange_projISup,
    ContinuousLinearMap.projRange_projIInf, ← Submodule.iInf_orthogonal]
  exact iInf_congr fun i ↦ (hP i).one_sub_projRange.symm

/-- De Morgan law: `1 - (⨅ i, P i) = ⨆ i, (1 - P i)`. -/
theorem one_sub_projIInf {ι : Type*} {P : ι → H →L[ℂ] H}
    (hP : ∀ i, IsStarProjection (P i)) :
    1 - ContinuousLinearMap.projIInf P = ContinuousLinearMap.projISup (fun i ↦ 1 - P i) := by
  have h := IsStarProjection.one_sub_projISup (P := fun i ↦ 1 - P i) (fun i ↦ (hP i).one_sub)
  have hsub : (fun i ↦ 1 - (1 - P i)) = P := funext fun i ↦ sub_sub_cancel 1 (P i)
  rw [hsub] at h
  rw [← h, sub_sub_cancel]

/-- Two comparable star projections with equal rank are equal. -/
theorem eq_of_le_of_projRank_eq {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hle : P ≤ Q)
    (hrank : P.projRank = Q.projRank) :
    P = Q :=
  hP.projRange_injective hQ
    (Submodule.eq_of_le_of_finrank_eq ((hP.le_iff_projRange_le hQ).mp hle) hrank)

omit [FiniteDimensional ℂ H] in
/-- A star projection has rank `1` iff it is of the form `spanSingletonProj v` for some `v ≠ 0`. -/
theorem projRank_eq_one_iff {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    P.projRank = 1 ↔ ∃ v ≠ 0, P = ContinuousLinearMap.spanSingletonProj v := by
  constructor
  · intro hrank
    rw [ContinuousLinearMap.projRank_def, finrank_eq_one_iff'] at hrank
    obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_span⟩ := hrank
    have hv0 : v ≠ 0 := by
      intro h0
      apply hv_ne
      exact Subtype.ext h0
    refine ⟨v, hv0, hP.projRange_injective
      (ContinuousLinearMap.spanSingletonProj_isStarProjection v) ?_⟩
    rw [ContinuousLinearMap.projRange_spanSingletonProj]
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem v P.projRange).mpr hv_mem)
    intro x hx
    obtain ⟨c, hc⟩ := hv_span ⟨x, hx⟩
    have hcx : c • v = x := congrArg Subtype.val hc
    rw [← hcx]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  · rintro ⟨v, hv, rfl⟩
    exact ContinuousLinearMap.projRank_spanSingletonProj hv

/-- Every star projection decomposes as a sum of `P.projRank` pairwise orthogonal rank-`1` star
projections. -/
theorem exists_sum_rankOneProj {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    ∃ Q : Fin P.projRank → H →L[ℂ] H,
      (∀ i, IsStarProjection (Q i)) ∧
      (∀ i, (Q i).projRank = 1) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧
      P = ∑ i, Q i := by
  let b := stdOrthonormalBasis ℂ P.projRange
  let Q : Fin P.projRank → H →L[ℂ] H := fun i ↦ ContinuousLinearMap.spanSingletonProj (b i : H)
  refine ⟨Q, fun i ↦ ContinuousLinearMap.spanSingletonProj_isStarProjection _, ?_, ?_, ?_⟩
  · intro i
    refine ContinuousLinearMap.projRank_spanSingletonProj ?_
    intro h0
    have hnorm : ‖(b i : H)‖ = 1 := b.orthonormal.1 i
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  · intro i j hij
    have hsp := ContinuousLinearMap.spanSingletonProj_isStarProjection (b i : H)
    have hsp' := ContinuousLinearMap.spanSingletonProj_isStarProjection (b j : H)
    rw [hsp.mul_eq_zero_iff_projRange_le_orthogonal hsp',
      ContinuousLinearMap.projRange_spanSingletonProj,
      ContinuousLinearMap.projRange_spanSingletonProj]
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact b.orthonormal.2 hij.symm
  · ext x
    rw [sum_apply]
    have hx_mem : P x ∈ P.projRange := ⟨x, rfl⟩
    have hrepr : (⟨P x, hx_mem⟩ : P.projRange) =
        ∑ i, ⟪b i, (⟨P x, hx_mem⟩ : P.projRange)⟫_ℂ • b i :=
      (b.sum_repr' ⟨P x, hx_mem⟩).symm
    have hval : P x = ∑ i, ⟪b i, (⟨P x, hx_mem⟩ : P.projRange)⟫_ℂ • (b i : H) := by
      simpa using congrArg (P.projRange.subtype : P.projRange →ₗ[ℂ] H) hrepr
    rw [hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : ‖(b i : H)‖ = 1 := b.orthonormal.1 i
    have hinner : ⟪(b i : H), x⟫_ℂ = ⟪b i, (⟨P x, hx_mem⟩ : P.projRange)⟫_ℂ := by
      have hbi : P (b i : H) = (b i : H) := (hP.mem_projRange_iff (b i : H)).mp (b i).property
      calc
        ⟪(b i : H), x⟫_ℂ = ⟪P (b i : H), x⟫_ℂ := by rw [hbi]
        _ = ⟪(b i : H), (star P) x⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪(b i : H), P x⟫_ℂ := by rw [hP.isSelfAdjoint.star_eq]
        _ = ⟪b i, (⟨P x, hx_mem⟩ : P.projRange)⟫_ℂ := rfl
    simp only [Q, ContinuousLinearMap.spanSingletonProj_apply, hnorm, hinner]
    simp

/-- The indexed supremum of pairwise orthogonal star projections indexed by `Fin n` equals
their sum. -/
theorem projISup_eq_sum_of_pairwise_mul_eq_zero :
    ∀ {n : ℕ} {P : Fin n → H →L[ℂ] H},
      (∀ i, IsStarProjection (P i)) →
      (∀ i j, i ≠ j → P i * P j = 0) →
      ContinuousLinearMap.projISup P = ∑ i, P i
  | 0, _, _, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (ContinuousLinearMap.projISup_isStarProjection _).projRange_injective
      (.zero (H →L[ℂ] H)) (by simp)
  | n + 1, P, hP, horth => by
    let P₀ : Fin n → H →L[ℂ] H := fun i ↦ P i.castSucc
    have ih : ContinuousLinearMap.projISup P₀ = ∑ i, P₀ i :=
      projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ hP i.castSucc)
        (fun i j hij ↦ horth i.castSucc j.castSucc ((Fin.castSucc_injective n).ne hij))
    have hsplit : ContinuousLinearMap.projISup P =
        ContinuousLinearMap.projJoin (ContinuousLinearMap.projISup P₀) (P (Fin.last n)) := by
      refine (ContinuousLinearMap.projISup_isStarProjection P).projRange_injective
        (ContinuousLinearMap.projJoin_isStarProjection _ _) ?_
      rw [ContinuousLinearMap.projRange_projISup, ContinuousLinearMap.projRange_projJoin,
        ContinuousLinearMap.projRange_projISup]
      refine le_antisymm (iSup_le fun j ↦ Fin.lastCases le_sup_right
        (fun i ↦ le_trans (le_iSup (fun k : Fin n ↦ (P₀ k).projRange) i) le_sup_left) j) ?_
      exact sup_le (iSup_le fun i ↦ le_iSup (fun j ↦ (P j).projRange) i.castSucc)
        (le_iSup (fun j ↦ (P j).projRange) (Fin.last n))
    have hmul0 : ContinuousLinearMap.projISup P₀ * P (Fin.last n) = 0 := by
      rw [ih, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ horth i.castSucc (Fin.last n) ?_
      exact Fin.ne_of_lt (Fin.castSucc_lt_last i)
    rw [hsplit,
      (ContinuousLinearMap.projISup_isStarProjection P₀).projJoin_eq_add_of_mul_eq_zero
        (hP (Fin.last n)) hmul0,
      ih, Fin.sum_univ_castSucc]

/-- Every star projection `P` is the infimum of `finrank ℂ H - P.projRank` star projections of
codimension `1` (rank `finrank ℂ H - 1`). -/
theorem exists_eq_projIInf_codimOne {P : H →L[ℂ] H}
    (hP : IsStarProjection P) :
    ∃ Q : Fin (Module.finrank ℂ H - P.projRank) → H →L[ℂ] H,
      (∀ i, IsStarProjection (Q i)) ∧
      (∀ i, (Q i).projRank = Module.finrank ℂ H - 1) ∧
      P = ContinuousLinearMap.projIInf Q := by
  obtain ⟨R, hRproj, hRrank, hRorth, hRsum⟩ := hP.one_sub.exists_sum_rankOneProj
  have hdim : (1 - P).projRank = Module.finrank ℂ H - P.projRank := hP.projRank_one_sub
  let e : Fin (Module.finrank ℂ H - P.projRank) ≃ Fin (1 - P).projRank := finCongr hdim.symm
  let Q : Fin (Module.finrank ℂ H - P.projRank) → H →L[ℂ] H := fun i ↦ 1 - R (e i)
  refine ⟨Q, fun i ↦ (hRproj (e i)).one_sub, fun i ↦ ?_, ?_⟩
  · rw [(hRproj (e i)).projRank_one_sub, hRrank (e i)]
  · have hsup : ContinuousLinearMap.projISup (fun i ↦ R (e i)) = 1 - P := by
      rw [IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero (fun i ↦ hRproj (e i))
        (fun i j hij ↦ hRorth (e i) (e j) (e.injective.ne hij))]
      rw [Fintype.sum_equiv e (fun i ↦ R (e i)) R (fun _ ↦ rfl), ← hRsum]
    have hdm := IsStarProjection.one_sub_projISup (P := fun i ↦ R (e i)) (fun i ↦ hRproj (e i))
    rw [hsup, sub_sub_cancel] at hdm
    exact hdm

end FiniteDimLattice

end IsStarProjection
