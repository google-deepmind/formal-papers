module

public import PaperLib.RingTheory.PseudoRank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Normalized Matrix Rank

This module defines the normalized matrix rank `Matrix.normRank` on `Matrix (Fin n) (Fin n) K` over
a field `K` (`A.normRank = (A.rank : ℝ) / (n : ℝ)`, taking the value `0` when `n = 0`), proves its
metric, submultiplicative, conjugation-invariance, and approximate orthogonal-idempotent
additivity properties, and shows that `Matrix.normRank` is a `Ring.IsRankFunction` when `0 < n`.

## Main declarations

- `Matrix.normRank`, `Matrix.normRank_def`, `Matrix.normRank_eq_zero_iff`,
  `Matrix.normRank_conj`: normalized matrix rank and its elementary properties.
- `Matrix.rank_add_rank_le_rank_add_error`,
  `Matrix.normRank_add_normRank_le_normRank_add_error`,
  `Matrix.normRank_add_eq_of_isIdempotentElem`: quantitative approximate orthogonal-idempotent
  rank inequality and exact orthogonal-idempotent additivity.
- `Matrix.isPseudoRankFunction_normRank`, `Matrix.isRankFunction_normRank`,
  `Matrix.isRankFunction_normRank_of_neZero`, `Matrix.exists_nontrivial_isRankFunction_matrix`,
  `Matrix.not_isRankFunction_normRank_zero`: rank-function instance when `0 < n` and witnesses.

## References

* Benjamin Bachner, *Linear sofic representations of amenable algebras*, arXiv:2602.05039 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section NormRank

variable {K : Type*} [Field K] {n : ℕ}

/-- The normalized rank $\mathrm{rk}(A) / n$ of an $n \times n$ matrix `A` over a field `K`
(taking the value `0` when `n = 0`). -/
noncomputable def normRank (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  (A.rank : ℝ) / (n : ℝ)

/-- Definitional unfolding of `Matrix.normRank`. -/
theorem normRank_def (A : Matrix (Fin n) (Fin n) K) :
    A.normRank = (A.rank : ℝ) / (n : ℝ) :=
  rfl

/-- On `0 × 0` matrices, `Matrix.normRank` vanishes. -/
@[simp, grind =]
theorem normRank_of_zero (A : Matrix (Fin 0) (Fin 0) K) : A.normRank = 0 := by
  simp [normRank_def]

/-- Nonnegativity of `Matrix.normRank`. -/
theorem normRank_nonneg (A : Matrix (Fin n) (Fin n) K) : 0 ≤ A.normRank := by
  rw [normRank_def]
  positivity

/-- Upper bound `A.normRank ≤ 1` for `Matrix.normRank`. -/
theorem normRank_le_one (A : Matrix (Fin n) (Fin n) K) : A.normRank ≤ 1 := by
  rw [normRank_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_le_one_of_le₀ (by exact_mod_cast A.rank_le_width) (Nat.cast_nonneg n)

/-- Every normalized rank `A.normRank` lies in `Set.Icc (0 : ℝ) 1`. -/
theorem normRank_mem_Icc (A : Matrix (Fin n) (Fin n) K) : A.normRank ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨A.normRank_nonneg, A.normRank_le_one⟩

/-- The zero matrix has normalized rank `0`. -/
@[simp, grind =]
theorem normRank_zero : (0 : Matrix (Fin n) (Fin n) K).normRank = 0 := by
  simp [normRank_def]

/-- For `0 < n`, the identity matrix `1 : Matrix (Fin n) (Fin n) K` has normalized rank `1`. -/
theorem normRank_one (hn : 0 < n) : (1 : Matrix (Fin n) (Fin n) K).normRank = 1 := by
  rw [normRank_def, Matrix.rank_one, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- For `[NeZero n]`, the identity matrix `1 : Matrix (Fin n) (Fin n) K` has normalized rank `1`. -/
@[simp, grind =]
theorem normRank_one_of_neZero [NeZero n] : (1 : Matrix (Fin n) (Fin n) K).normRank = 1 :=
  normRank_one (NeZero.pos n)

/-- Normalized rank vanishes if and only if the matrix is `0` (including `n = 0`). -/
@[simp, grind =]
theorem normRank_eq_zero_iff {A : Matrix (Fin n) (Fin n) K} : A.normRank = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ normRank_zero⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim A 0
  · rw [normRank_def, div_eq_zero_iff] at h
    have hr0 : A.rank = 0 := by
      rcases h with h | h
      · exact_mod_cast h
      · exact absurd h (Nat.cast_ne_zero.mpr hn.ne')
    exact Matrix.rank_eq_zero_iff.mp hr0

/-- Every nonzero square matrix has strictly positive normalized rank. -/
theorem normRank_pos_of_ne_zero {A : Matrix (Fin n) (Fin n) K} (hA : A ≠ 0) : 0 < A.normRank :=
  lt_of_le_of_ne A.normRank_nonneg fun h ↦ hA (normRank_eq_zero_iff.mp h.symm)

/-- Negation invariance of `Matrix.normRank`. -/
@[simp, grind =]
theorem normRank_neg (A : Matrix (Fin n) (Fin n) K) : (-A).normRank = A.normRank := by
  rw [normRank_def, normRank_def, Matrix.rank_neg]

/-- Nonzero scalar scaling preserves `Matrix.normRank`. -/
theorem normRank_smul {c : K} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) K) :
    (c • A).normRank = A.normRank := by
  rw [normRank_def, normRank_def,
    Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Scalar scaling cannot increase `Matrix.normRank`. -/
theorem normRank_smul_le (c : K) (A : Matrix (Fin n) (Fin n) K) :
    (c • A).normRank ≤ A.normRank := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [normRank_nonneg]
  · rw [normRank_smul hc]

/-- Subadditivity of `Matrix.normRank`. -/
theorem normRank_add_le (A B : Matrix (Fin n) (Fin n) K) :
    (A + B).normRank ≤ A.normRank + B.normRank := by
  rw [normRank_def, normRank_def, normRank_def, ← add_div]
  exact div_le_div_of_nonneg_right (mod_cast Matrix.rank_add_le A B) (Nat.cast_nonneg n)

/-- Difference bound `(A - B).normRank ≤ A.normRank + B.normRank`. -/
theorem normRank_sub_le (A B : Matrix (Fin n) (Fin n) K) :
    (A - B).normRank ≤ A.normRank + B.normRank := by
  rw [sub_eq_add_neg]; exact (normRank_add_le A (-B)).trans_eq (by rw [normRank_neg])

/-- Reverse triangle inequality for `Matrix.normRank`. -/
theorem abs_normRank_sub_le (A B : Matrix (Fin n) (Fin n) K) :
    |A.normRank - B.normRank| ≤ (A - B).normRank := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h : A.normRank ≤ (A - B).normRank + B.normRank := by
      simpa only [sub_add_cancel] using normRank_add_le (A - B) B
    linarith
  · have h : B.normRank ≤ (B - A).normRank + A.normRank := by
      simpa only [sub_add_cancel] using normRank_add_le (B - A) A
    rw [← neg_sub A B, normRank_neg] at h; linarith

/-- Left submultiplicativity `(A * B).normRank ≤ A.normRank`. -/
theorem normRank_mul_le_left (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).normRank ≤ A.normRank := by
  rw [normRank_def, normRank_def]
  exact div_le_div_of_nonneg_right (mod_cast Matrix.rank_mul_le_left A B) (Nat.cast_nonneg n)

/-- Right submultiplicativity `(A * B).normRank ≤ B.normRank`. -/
theorem normRank_mul_le_right (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).normRank ≤ B.normRank := by
  rw [normRank_def, normRank_def]
  exact div_le_div_of_nonneg_right (mod_cast Matrix.rank_mul_le_right A B) (Nat.cast_nonneg n)

/-- Left multiplication by a unit matrix preserves `Matrix.normRank`. -/
theorem normRank_mul_left_of_isUnit {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    (A : Matrix (Fin n) (Fin n) K) : (M * A).normRank = A.normRank := by
  rw [normRank_def, normRank_def,
    Matrix.rank_mul_eq_right_of_isUnit_det M A ((isUnit_iff_isUnit_det M).mp hM)]

/-- Right multiplication by a unit matrix preserves `Matrix.normRank`. -/
theorem normRank_mul_right_of_isUnit {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    (A : Matrix (Fin n) (Fin n) K) : (A * M).normRank = A.normRank := by
  rw [normRank_def, normRank_def,
    Matrix.rank_mul_eq_left_of_isUnit_det M A ((isUnit_iff_isUnit_det M).mp hM)]

/-- Conjugation by an invertible matrix `M` (`IsUnit M`) preserves `Matrix.normRank`. -/
theorem normRank_conj_of_isUnit {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M)
    (A : Matrix (Fin n) (Fin n) K) : (M * A * M⁻¹).normRank = A.normRank := by
  have hMi : IsUnit M⁻¹ := by
    obtain ⟨u, rfl⟩ := hM
    rw [← Matrix.coe_units_inv]; exact (u⁻¹).isUnit
  rw [normRank_mul_right_of_isUnit hMi, normRank_mul_left_of_isUnit hM]

/-- Conjugation by `M : GL (Fin n) K` preserves `Matrix.normRank`. -/
@[simp, grind =]
theorem normRank_conj (M : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    (M.val * A * (M : Matrix (Fin n) (Fin n) K)⁻¹).normRank = A.normRank := by
  exact normRank_conj_of_isUnit M.isUnit A

private lemma rank_le_finrank_map_add_err (E F : Matrix (Fin n) (Fin n) K) :
    E.rank ≤ Module.finrank K
        (Submodule.map E.mulVecLin
          (LinearMap.ker (E * E - E).mulVecLin ⊓ LinearMap.ker (F * E).mulVecLin)) +
      (E * E - E).rank + (F * E).rank := by
  classical
  let K₁ : Submodule K (Fin n → K) :=
    LinearMap.ker (E * E - E).mulVecLin ⊓ LinearMap.ker (F * E).mulVecLin
  have hE_rn := E.mulVecLin.finrank_range_add_finrank_ker
  have hK₁_rn := (E.mulVecLin.comp K₁.subtype).finrank_range_add_finrank_ker
  have hrange : LinearMap.range (E.mulVecLin.comp K₁.subtype) = Submodule.map E.mulVecLin K₁ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker_le : Module.finrank K (LinearMap.ker (E.mulVecLin.comp K₁.subtype)) ≤
      Module.finrank K (LinearMap.ker E.mulVecLin) := by
    have hsub : Submodule.map K₁.subtype (LinearMap.ker (E.mulVecLin.comp K₁.subtype)) ≤
        LinearMap.ker E.mulVecLin := by
      rintro _ ⟨v, hv, rfl⟩; simpa [LinearMap.mem_ker] using hv
    rw [(Submodule.equivMapOfInjective K₁.subtype Subtype.val_injective
      (LinearMap.ker (E.mulVecLin.comp K₁.subtype))).finrank_eq]
    exact Submodule.finrank_mono hsub
  have hE_err := (E * E - E).mulVecLin.finrank_range_add_finrank_ker
  have hFE_err := (F * E).mulVecLin.finrank_range_add_finrank_ker
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (E * E - E).mulVecLin) (LinearMap.ker (F * E).mulVecLin)
  have hsup_le := Submodule.finrank_le
    (LinearMap.ker (E * E - E).mulVecLin ⊔ LinearMap.ker (F * E).mulVecLin)
  have hinf_eq : Module.finrank K ↥K₁ = Module.finrank K
      ↥(LinearMap.ker (E * E - E).mulVecLin ⊓ LinearMap.ker (F * E).mulVecLin) := rfl
  rw [← Matrix.finrank_range_mulVecLin E, ← Matrix.finrank_range_mulVecLin (E * E - E),
    ← Matrix.finrank_range_mulVecLin (F * E)]
  change Module.finrank K (LinearMap.range E.mulVecLin) ≤
    Module.finrank K (Submodule.map E.mulVecLin K₁) +
      Module.finrank K (LinearMap.range (E * E - E).mulVecLin) +
      Module.finrank K (LinearMap.range (F * E).mulVecLin)
  rw [hrange] at hK₁_rn
  omega

/-- Quantitative approximate orthogonal-idempotent rank inequality: for any `E, F : Matrix (Fin n)
(Fin n) K`, `E.rank + F.rank` is bounded by `(E + F).rank` plus the ranks of the idempotency and
orthogonality defects `E^2 - E`, `F * E`, `F^2 - F`, and `E * F`. -/
theorem rank_add_rank_le_rank_add_error (E F : Matrix (Fin n) (Fin n) K) :
    E.rank + F.rank ≤ (E + F).rank + (E * E - E).rank + (F * E).rank +
      (F * F - F).rank + (E * F).rank := by
  let K₁ : Submodule K (Fin n → K) :=
    LinearMap.ker (E * E - E).mulVecLin ⊓ LinearMap.ker (F * E).mulVecLin
  let K₂ : Submodule K (Fin n → K) :=
    LinearMap.ker (F * F - F).mulVecLin ⊓ LinearMap.ker (E * F).mulVecLin
  let S₁ : Submodule K (Fin n → K) := Submodule.map E.mulVecLin K₁
  let S₂ : Submodule K (Fin n → K) := Submodule.map F.mulVecLin K₂
  have hE_fix : ∀ v ∈ S₁, E *ᵥ v = v ∧ F *ᵥ v = 0 := by
    rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec] at hx₁ hx₂ ⊢
    exact ⟨sub_eq_zero.mp hx₁, hx₂⟩
  have hF_fix : ∀ v ∈ S₂, E *ᵥ v = 0 ∧ F *ᵥ v = v := by
    rintro _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec] at hy₁ hy₂ ⊢
    exact ⟨hy₂, sub_eq_zero.mp hy₁⟩
  have hinf : S₁ ⊓ S₂ = ⊥ := by
    refine eq_bot_iff.2 fun v ⟨hv₁, hv₂⟩ ↦ ?_
    have h1 := (hE_fix v hv₁).1
    have h2 := (hF_fix v hv₂).1
    exact (Submodule.mem_bot K).2 (h1.symm.trans h2)
  have hsup_le : S₁ ⊔ S₂ ≤ LinearMap.range (E + F).mulVecLin := by
    refine sup_le ?_ ?_ <;> intro v hv
    · refine ⟨v, ?_⟩
      change (E + F) *ᵥ v = v
      rw [Matrix.add_mulVec, (hE_fix v hv).1, (hE_fix v hv).2, add_zero]
    · refine ⟨v, ?_⟩
      change (E + F) *ᵥ v = v
      rw [Matrix.add_mulVec, (hF_fix v hv).1, (hF_fix v hv).2, zero_add]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hinf, finrank_bot, add_zero] at hsum
  have hS12 : Module.finrank K S₁ + Module.finrank K S₂ ≤ (E + F).rank := by
    rw [← hsum, ← Matrix.finrank_range_mulVecLin]
    exact Submodule.finrank_mono hsup_le
  have hE := rank_le_finrank_map_add_err E F
  have hF := rank_le_finrank_map_add_err F E
  change E.rank ≤ Module.finrank K S₁ + (E * E - E).rank + (F * E).rank at hE
  change F.rank ≤ Module.finrank K S₂ + (F * F - F).rank + (E * F).rank at hF
  omega

/-- Normalized-rank version of `Matrix.rank_add_rank_le_rank_add_error`. -/
theorem normRank_add_normRank_le_normRank_add_error (E F : Matrix (Fin n) (Fin n) K) :
    E.normRank + F.normRank ≤ (E + F).normRank + (E * E - E).normRank + (F * E).normRank +
      (F * F - F).normRank + (E * F).normRank := by
  simp only [normRank_def, ← add_div]
  exact div_le_div_of_nonneg_right (mod_cast rank_add_rank_le_rank_add_error E F)
    (Nat.cast_nonneg n)

/-- Orthogonal idempotent matrices over a field have additive rank. -/
theorem rank_add_eq_of_isIdempotentElem {E F : Matrix (Fin n) (Fin n) K}
    (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) (hEF : E * F = 0) (hFE : F * E = 0) :
    (E + F).rank = E.rank + F.rank := by
  have hge := rank_add_rank_le_rank_add_error E F
  rw [hE.eq, hF.eq, sub_self, sub_self, hEF, hFE, Matrix.rank_zero, add_zero, add_zero, add_zero,
    add_zero] at hge
  exact le_antisymm (Matrix.rank_add_le E F) hge

/-- Orthogonal idempotent matrices over a field have additive normalized rank. -/
theorem normRank_add_eq_of_isIdempotentElem {E F : Matrix (Fin n) (Fin n) K}
    (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) (hEF : E * F = 0) (hFE : F * E = 0) :
    (E + F).normRank = E.normRank + F.normRank := by
  simp only [normRank_def, rank_add_eq_of_isIdempotentElem hE hF hEF hFE, Nat.cast_add, add_div]

/-- For `0 < n`, `Matrix.normRank` is a pseudo-rank function on `Matrix (Fin n) (Fin n) K`. -/
theorem isPseudoRankFunction_normRank (hn : 0 < n) :
    Ring.IsPseudoRankFunction (Matrix.normRank (K := K) (n := n)) :=
  ⟨normRank_mem_Icc, normRank_one hn,
    fun A B ↦ ⟨normRank_mul_le_left A B, normRank_mul_le_right A B⟩,
    fun _ _ hE hF hEF hFE ↦ normRank_add_eq_of_isIdempotentElem hE hF hEF hFE, normRank_add_le⟩

/-- For `0 < n`, `Matrix.normRank` is a rank function on `Matrix (Fin n) (Fin n) K`. -/
theorem isRankFunction_normRank (hn : 0 < n) :
    Ring.IsRankFunction (Matrix.normRank (K := K) (n := n)) :=
  ⟨isPseudoRankFunction_normRank hn, fun _ hA ↦ normRank_pos_of_ne_zero hA⟩

/-- For `[NeZero n]`, `Matrix.normRank` is a rank function on `Matrix (Fin n) (Fin n) K`. -/
theorem isRankFunction_normRank_of_neZero [NeZero n] :
    Ring.IsRankFunction (Matrix.normRank (K := K) (n := n)) :=
  isRankFunction_normRank (NeZero.pos n)

end NormRank

section Witnesses

/-- Non-vacuity witness: `Matrix.normRank` on `Matrix (Fin 2) (Fin 2) K` is a genuine rank
function on a non-commutative unital ring. -/
theorem exists_nontrivial_isRankFunction_matrix (K : Type*) [Field K] :
    ∃ (n : ℕ) (_ : 0 < n), Ring.IsRankFunction (Matrix.normRank (K := K) (n := n)) :=
  ⟨2, Nat.zero_lt_succ 1, Matrix.isRankFunction_normRank (Nat.zero_lt_succ 1)⟩

/-- Sharpness witness: on `0 × 0` matrices, `Matrix.normRank` is not a rank function since
`(1 : Matrix (Fin 0) (Fin 0) K).normRank = 0 ≠ 1`. -/
theorem not_isRankFunction_normRank_zero (K : Type*) [Field K] :
    ¬ Ring.IsRankFunction (Matrix.normRank (K := K) (n := 0)) := by
  intro h
  have h1 : (1 : Matrix (Fin 0) (Fin 0) K).normRank = 1 := Ring.N_one h.1
  have h0 : (1 : Matrix (Fin 0) (Fin 0) K).normRank = 0 := Matrix.normRank_of_zero 1
  linarith

end Witnesses

end Matrix
