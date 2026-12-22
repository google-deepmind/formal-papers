/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Hartwig Minus Partial Order on Matrices

This module develops the algebraic, projector-theoretic, and rank-theoretic theory of Hartwig's
minus partial order (`PaperLib.Matrix.MinusLE`, `PaperLib.Matrix.MinusLT`) on rectangular matrices
over rings, `⋆`-rings, `⋆`-ordered fields, and general fields inside `namespace PaperLib.Matrix`.
All results are proved unconditionally under standard Lean axioms:

1. **Generalized and one-sided inverses over fields**: universal existence of `{1}`- and
   `{1,2}`-inverses (`PaperLib.Matrix.exists_isInnerInverse`,
   `PaperLib.Matrix.exists_isReflexiveInverse`) and left/right inverses for full-rank matrices
   (`PaperLib.Matrix.exists_mul_eq_one_of_rank_eq_card`,
   `PaperLib.Matrix.exists_mul_eq_one_right_of_rank_eq_card`).
2. **Ring-general calculus and equivalence invariance**: difference-annihilation and
   cross-absorption laws, reflexive witness upgrades `G' = G * A * G`, bottom element `0`,
   reflexivity via `{1}`-inverses, ring-general transitivity via `G₂ * A * G₂`, invariance under
   negation, transposition, conjugate transposition, and invertible multiplication, maximality of
   units, and block-diagonal direct sums.
3. **Idempotent dominance and Loewner compatibility**: over any ring, dominance `P.MinusLE Q` below
   an idempotent `Q` reduces to `IsIdempotentElem P ∧ P * Q = P ∧ Q * P = P` and yields the
   complementary idempotent `Q - P`; on Hermitian projections it reduces to `P * Q = P` (or
   `Q * P = P`) and, over `⋆`-ordered fields, coincides with `(Q - P).PosSemidef`.
4. **Range splitting, Marsaglia–Styan rank subtractivity, and partial order over fields**:
   equivalence of `A.MinusLE B` with `range B = range A ⊔ range (B - A)` and disjointness, and with
   `(B - A).rank + A.rank = B.rank`, giving difference symmetry, rank monotonicity, antisymmetry,
   and strict rank increase.
5. **Concrete low-dimensional separation and sharpness witnesses**: explicit `2 × 2` witnesses over
   `ℚ` and `1 × 1` witnesses over `ℤ`.

## Main definitions

* `PaperLib.Matrix.MinusLE`, `PaperLib.Matrix.MinusLT`

## Main results

* `PaperLib.Matrix.exists_isInnerInverse`, `PaperLib.Matrix.exists_isReflexiveInverse`,
  `PaperLib.Matrix.exists_mul_eq_one_of_rank_eq_card`,
  `PaperLib.Matrix.exists_mul_eq_one_right_of_rank_eq_card`
* `PaperLib.Matrix.minusLE_iff_sub_mul_eq_zero`,
  `PaperLib.Matrix.minusLE_iff_exists_isReflexiveInverse`, `PaperLib.Matrix.zero_minusLE`,
  `PaperLib.Matrix.minusLE_zero_iff`, `PaperLib.Matrix.minusLE_self_iff_exists_isInnerInverse`,
  `PaperLib.Matrix.minusLE_refl`, `PaperLib.Matrix.MinusLE.trans`
* `PaperLib.Matrix.minusLE_neg_iff`, `PaperLib.Matrix.minusLE_transpose_iff`,
  `PaperLib.Matrix.minusLE_conjTranspose_iff`, `PaperLib.Matrix.minusLE_units_mul_mul_iff`,
  `PaperLib.Matrix.IsUnit.minusLE_mul_mul_iff`, `PaperLib.Matrix.one_minusLE_iff`,
  `PaperLib.Matrix.IsUnit.minusLE_iff_eq`, `PaperLib.Matrix.minusLE_fromBlocks_zero_iff`
* `PaperLib.Matrix.minusLE_iff_isIdempotentElem_and_mul_eq`,
  `PaperLib.Matrix.minusLE_one_iff_isIdempotentElem`,
  `PaperLib.Matrix.minusLE_iff_mul_eq_of_isHermitian`,
  `PaperLib.Matrix.minusLE_iff_sub_posSemidef_of_isHermitian`
* `PaperLib.Matrix.minusLE_iff_range_eq_sup_and_disjoint`, `PaperLib.Matrix.minusLE_iff_rank_sub`,
  `PaperLib.Matrix.minusLE_iff_cast_rank_sub`, `PaperLib.Matrix.MinusLE.symm_sub`,
  `PaperLib.Matrix.MinusLE.rank_le`, `PaperLib.Matrix.MinusLE.eq_of_rank_eq`,
  `PaperLib.Matrix.MinusLE.antisymm`, `PaperLib.Matrix.MinusLT.rank_lt`
* `PaperLib.Matrix.zero_minusLT_fin_two_proj`, `PaperLib.Matrix.fin_two_proj_minusLT_one`,
  `PaperLib.Matrix.posSemidef_sub_and_not_minusLE_fin_two`,
  `PaperLib.Matrix.minusLE_one_and_not_isHermitian_fin_two_oblique`,
  `PaperLib.Matrix.zero_minusLE_and_not_sub_minusLE_fin_one_int`

## References

* R. E. Hartwig, *How to partially order regular elements*, Math. Japon. **25** (1980), 1–13,
  Zbl 0442.06006.
* G. Marsaglia and G. P. H. Styan, *Equalities and inequalities for ranks of matrices*, Linear and
  Multilinear Algebra **2** (1974), no. 3, 269–292, doi:10.1080/03081087408817070.
* S. K. Mitra, *The minus partial order and the shorted matrix*, Linear Algebra Appl. **83**
  (1986), 1–27, doi:10.1016/0024-3795(86)90262-4.
* S. K. Mitra, P. Bhimasankaram, and S. B. Malik, *Matrix Partial Orders, Shorted Operators and
  Applications*, World Scientific, 2010, doi:10.1142/7170, ISBN 978-981-283-844-5.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366, ISBN 978-0-387-00293-4.
* Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, Janko Marovt, *Bi-monotone maps on the set of
  all variance-covariance matrices with respect to minus partial order*, arXiv:2402.13083 (2024)
  (source licensed under CC BY 4.0).

## Tags

matrix, minus partial order, Hartwig minus order, generalized inverse, rank subtractivity,
Loewner order
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Universal existence of generalized and one-sided inverses over fields -/

section FieldGenInvExistence

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- Over an arbitrary field `K`, every rectangular matrix `A : Matrix m n K` admits an inner
`{1}`-inverse `G : Matrix n m K` satisfying `A * G * A = A`. -/
theorem exists_isInnerInverse (A : Matrix m n K) : ∃ G : Matrix n m K, A.IsInnerInverse G := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_comp_comp_eq_self A.mulVecLin
  refine ⟨LinearMap.toMatrix' g, isInnerInverse_iff.mpr ?_⟩
  have hmat := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin,
    ← Matrix.mul_assoc] at hmat
  exact hmat

/-- Over an arbitrary field `K`, every rectangular matrix `A : Matrix m n K` admits a reflexive
`{1,2}`-inverse `G : Matrix n m K` satisfying `A * G * A = A` and `G * A * G = G`. -/
theorem exists_isReflexiveInverse (A : Matrix m n K) :
    ∃ G : Matrix n m K, A.IsReflexiveInverse G := by
  obtain ⟨G, hG⟩ := exists_isInnerInverse A
  exact ⟨G * A * G, hG.isReflexiveInverse_mul_mul⟩

/-- Over a field `K`, every matrix `L : Matrix m k K` of full column rank `L.rank = Fintype.card k`
admits a left inverse `X : Matrix k m K` satisfying `X * L = 1`. -/
theorem exists_mul_eq_one_of_rank_eq_card {k : Type*} [Fintype k] [DecidableEq k]
    {L : Matrix m k K} (hL : L.rank = Fintype.card k) :
    ∃ X : Matrix k m K, X * L = 1 := by
  obtain ⟨X, hX⟩ := exists_isInnerInverse L
  have hinj : Function.Injective L.mulVec := L.rank_eq_card_iff_mulVec_injective.mp hL
  refine ⟨X, Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ hinj ?_)⟩
  simp only [Matrix.mulVecLin_apply, one_mulVec]
  rw [mulVec_mulVec, ← Matrix.mul_assoc, hX.mul_mul_eq_self]

/-- Over a field `K`, every matrix `R₀ : Matrix k n K` of full row rank `R₀.rank = Fintype.card k`
admits a right inverse `Y : Matrix n k K` satisfying `R₀ * Y = 1`. -/
theorem exists_mul_eq_one_right_of_rank_eq_card {k : Type*} [Fintype k] [DecidableEq k]
    {R₀ : Matrix k n K} (hR₀ : R₀.rank = Fintype.card k) :
    ∃ Y : Matrix n k K, R₀ * Y = 1 := by
  have hRT : R₀ᵀ.rank = Fintype.card k := by rw [rank_transpose, hR₀]
  obtain ⟨Z, hZ⟩ := exists_mul_eq_one_of_rank_eq_card hRT
  refine ⟨Zᵀ, ?_⟩
  simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose hZ

end FieldGenInvExistence

/-! ### 2. Definition and algebraic calculus of Hartwig's minus relation over rings -/

section RingAlgebra

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n]

/-- **Hartwig's minus relation** on `m × n` matrices over a ring `R`: `A.MinusLE B` holds if there
exists an inner `{1}`-inverse `G : Matrix n m R` of `A` satisfying `G * A = G * B` and
`A * G = B * G`. -/
@[expose] def MinusLE (A B : Matrix m n R) : Prop :=
  ∃ G : Matrix n m R, A.IsInnerInverse G ∧ G * A = G * B ∧ A * G = B * G

/-- Definitional equivalence for `PaperLib.Matrix.MinusLE`. -/
theorem minusLE_def (A B : Matrix m n R) :
    MinusLE A B ↔ ∃ G : Matrix n m R, A.IsInnerInverse G ∧ G * A = G * B ∧ A * G = B * G := Iff.rfl

/-- Characterization of `PaperLib.Matrix.MinusLE A B` via an inner `{1}`-inverse `G` of `A` with
`G * A = G * B` and `A * G = B * G`. -/
@[grind =] theorem minusLE_iff {A B : Matrix m n R} :
    MinusLE A B ↔ ∃ G : Matrix n m R, A.IsInnerInverse G ∧ G * A = G * B ∧ A * G = B * G := Iff.rfl

/-- **Strict Hartwig minus relation** on `m × n` matrices over a ring `R`: `A.MinusLT B` holds if
`A.MinusLE B` and `A ≠ B`. -/
@[expose] def MinusLT (A B : Matrix m n R) : Prop :=
  MinusLE A B ∧ A ≠ B

/-- Definitional equivalence for `PaperLib.Matrix.MinusLT`. -/
theorem minusLT_def (A B : Matrix m n R) : MinusLT A B ↔ MinusLE A B ∧ A ≠ B := Iff.rfl

/-- Characterization of `PaperLib.Matrix.MinusLT A B` as `MinusLE A B ∧ A ≠ B`. -/
@[grind =] theorem minusLT_iff {A B : Matrix m n R} : MinusLT A B ↔ MinusLE A B ∧ A ≠ B := Iff.rfl

/-- Projects `MinusLT A B` to `MinusLE A B`. -/
theorem MinusLT.minusLE {A B : Matrix m n R} (h : MinusLT A B) : MinusLE A B := h.1

/-- Projects `MinusLT A B` to `A ≠ B`. -/
theorem MinusLT.ne {A B : Matrix m n R} (h : MinusLT A B) : A ≠ B := h.2

/-- Irreflexivity of `PaperLib.Matrix.MinusLT` over any ring `R`. -/
@[simp] theorem not_minusLT_self (A : Matrix m n R) : ¬ MinusLT A A := fun h ↦ h.ne rfl

/-- Difference-annihilation characterization of `PaperLib.Matrix.MinusLE`: `MinusLE A B` holds if
and only if some inner `{1}`-inverse `G` of `A` satisfies `(B - A) * G = 0` and
`G * (B - A) = 0`. -/
theorem minusLE_iff_sub_mul_eq_zero {A B : Matrix m n R} :
    MinusLE A B ↔ ∃ G : Matrix n m R, A.IsInnerInverse G ∧ (B - A) * G = 0 ∧ G * (B - A) = 0 := by
  refine exists_congr fun G ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mul, sub_eq_zero, Matrix.mul_sub, sub_eq_zero, and_comm]
  exact and_congr eq_comm eq_comm

/-- Left cross-absorption for a minus-order witness: if `A * G * A = A` and `A * G = B * G`, then
`B * G * A = A`. -/
theorem IsInnerInverse.left_mul_eq_self {A B : Matrix m n R} {G : Matrix n m R}
    (hG : A.IsInnerInverse G) (hAG : A * G = B * G) : B * G * A = A := by
  rw [← hAG, hG.mul_mul_eq_self]

/-- Right cross-absorption for a minus-order witness: if `A * G * A = A` and `G * A = G * B`, then
`A * G * B = A`. -/
theorem IsInnerInverse.mul_right_eq_self {A B : Matrix m n R} {G : Matrix n m R}
    (hG : A.IsInnerInverse G) (hGA : G * A = G * B) : A * G * B = A := by
  rw [Matrix.mul_assoc, ← hGA, ← Matrix.mul_assoc, hG.mul_mul_eq_self]

/-- Two-sided cross-absorption for a minus-order witness: if `G` witnesses `MinusLE A B`, then
`B * G * B = A`. -/
theorem IsInnerInverse.mul_mul_eq_of_eq {A B : Matrix m n R} {G : Matrix n m R}
    (hG : A.IsInnerInverse G) (hGA : G * A = G * B) (hAG : A * G = B * G) : B * G * B = A := by
  rw [← hAG, IsInnerInverse.mul_right_eq_self hG hGA]

/-- Sandwiching `A` by any witness `G` of `MinusLE A B` upgrades `G` to `G' = G * A * G`, which is
simultaneously a reflexive `{1,2}`-inverse of `A`, an outer `{2}`-inverse of `B`, and a witness for
`MinusLE A B`. -/
theorem IsInnerInverse.reflexive_minusLE {A B : Matrix m n R} {G : Matrix n m R}
    (hG : A.IsInnerInverse G) (hGA : G * A = G * B) (hAG : A * G = B * G) :
    A.IsReflexiveInverse (G * A * G) ∧ (G * A * G) * A = (G * A * G) * B ∧
      A * (G * A * G) = B * (G * A * G) ∧ B.IsOuterInverse (G * A * G) := by
  have hRefl : A.IsReflexiveInverse (G * A * G) := hG.isReflexiveInverse_mul_mul
  have hL : (G * A * G) * A = (G * A * G) * B := by
    calc (G * A * G) * A = G * (A * G * A) := by simp only [Matrix.mul_assoc]
      _ = G * A := by rw [hG.mul_mul_eq_self]
      _ = G * (A * G * B) := by rw [IsInnerInverse.mul_right_eq_self hG hGA]
      _ = (G * A * G) * B := by simp only [Matrix.mul_assoc]
  have hR : A * (G * A * G) = B * (G * A * G) := by
    calc A * (G * A * G) = (A * G * A) * G := by simp only [Matrix.mul_assoc]
      _ = A * G := by rw [hG.mul_mul_eq_self]
      _ = (B * G * A) * G := by rw [IsInnerInverse.left_mul_eq_self hG hAG]
      _ = B * (G * A * G) := by simp only [Matrix.mul_assoc]
  have hOutB : B.IsOuterInverse (G * A * G) := by
    rw [isOuterInverse_iff, ← hL, hRefl.isOuterInverse.mul_mul_eq_right]
  exact ⟨hRefl, hL, hR, hOutB⟩

/-- Over any ring `R`, `MinusLE A B` holds if and only if some reflexive `{1,2}`-inverse `G` of
`A` satisfies `G * A = G * B` and `A * G = B * G`. -/
theorem minusLE_iff_exists_isReflexiveInverse {A B : Matrix m n R} :
    MinusLE A B ↔ ∃ G : Matrix n m R, A.IsReflexiveInverse G ∧ G * A = G * B ∧ A * G = B * G := by
  refine ⟨?_, fun ⟨G, hG, hGA, hAG⟩ ↦ ⟨G, hG.isInnerInverse, hGA, hAG⟩⟩
  rintro ⟨G, hG, hGA, hAG⟩
  obtain ⟨hRefl, hL, hR, -⟩ := IsInnerInverse.reflexive_minusLE hG hGA hAG
  exact ⟨G * A * G, hRefl, hL, hR⟩

/-- The zero matrix `0 : Matrix m n R` lies below every `A : Matrix m n R` in the minus relation. -/
theorem zero_minusLE (A : Matrix m n R) : MinusLE (0 : Matrix m n R) A :=
  ⟨0, isInnerInverse_zero 0, by simp, by simp⟩

/-- Any matrix `A : Matrix m n R` satisfying `MinusLE A 0` must be zero. -/
theorem MinusLE.eq_zero_of_minusLE_zero {A : Matrix m n R} (h : MinusLE A 0) : A = 0 := by
  obtain ⟨G, hG, -, hAG⟩ := h
  rw [Matrix.zero_mul] at hAG
  rw [← hG.mul_mul_eq_self, hAG, Matrix.zero_mul]

/-- `MinusLE A 0` holds if and only if `A = 0`. -/
@[simp] theorem minusLE_zero_iff {A : Matrix m n R} : MinusLE A 0 ↔ A = 0 := by
  refine ⟨MinusLE.eq_zero_of_minusLE_zero, ?_⟩
  rintro rfl
  exact zero_minusLE 0

/-- Over a ring `R`, `MinusLE A A` holds if and only if `A` admits an inner `{1}`-inverse. -/
theorem minusLE_self_iff_exists_isInnerInverse {A : Matrix m n R} :
    MinusLE A A ↔ ∃ G : Matrix n m R, A.IsInnerInverse G := by
  simp only [minusLE_iff, and_true]

/-- **Explicit reflexive transitivity witness.** Over any ring `R`, if `G₁` witnesses
`MinusLE A B` and `G₂` witnesses `MinusLE B C`, then `G₂ * A * G₂` is a reflexive `{1,2}`-inverse
of `A` witnessing `MinusLE A C`. -/
theorem IsInnerInverse.trans_reflexive_minusLE {A B C : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (hG₁ : A.IsInnerInverse G₁) (hG₁L : G₁ * A = G₁ * B) (hG₁R : A * G₁ = B * G₁)
    (hG₂ : B.IsInnerInverse G₂) (hG₂L : G₂ * B = G₂ * C) (hG₂R : B * G₂ = C * G₂) :
    A.IsReflexiveInverse (G₂ * A * G₂) ∧ (G₂ * A * G₂) * A = (G₂ * A * G₂) * C ∧
      A * (G₂ * A * G₂) = C * (G₂ * A * G₂) := by
  -- Step 1: cross-absorption gives `B * G₂ * A = A`, `A * G₂ * B = A`, and `A * G₂ * A = A`.
  have hAG₁B : A * G₁ * B = A := IsInnerInverse.mul_right_eq_self hG₁ hG₁L
  have hBG₁A : B * G₁ * A = A := IsInnerInverse.left_mul_eq_self hG₁ hG₁R
  have hBG₂A : B * G₂ * A = A := by
    calc B * G₂ * A = B * G₂ * (B * G₁ * A) := by rw [hBG₁A]
      _ = (B * G₂ * B) * G₁ * A := by simp only [Matrix.mul_assoc]
      _ = B * G₁ * A := by rw [hG₂.mul_mul_eq_self]
      _ = A := hBG₁A
  have hAG₂B : A * G₂ * B = A := by
    calc A * G₂ * B = (A * G₁ * B) * G₂ * B := by rw [hAG₁B]
      _ = A * G₁ * (B * G₂ * B) := by simp only [Matrix.mul_assoc]
      _ = A * G₁ * B := by rw [hG₂.mul_mul_eq_self]
      _ = A := hAG₁B
  have hAG₂A : A.IsInnerInverse G₂ := isInnerInverse_iff.mpr <| by
    calc A * G₂ * A = (A * G₁ * B) * G₂ * A := by rw [hAG₁B]
      _ = A * G₁ * (B * G₂ * A) := by simp only [Matrix.mul_assoc]
      _ = A * G₁ * A := by rw [hBG₂A]
      _ = A := hG₁.mul_mul_eq_self
  -- Step 2: the sandwiched inverse `G₂ * A * G₂` is reflexive for `A` and witnesses `MinusLE A C`.
  refine ⟨hAG₂A.isReflexiveInverse_mul_mul, ?_, ?_⟩
  · calc (G₂ * A * G₂) * A = G₂ * (A * G₂ * A) := by simp only [Matrix.mul_assoc]
      _ = G₂ * A := by rw [hAG₂A.mul_mul_eq_self]
      _ = G₂ * (A * G₂ * B) := by rw [hAG₂B]
      _ = G₂ * A * (G₂ * B) := by simp only [Matrix.mul_assoc]
      _ = G₂ * A * (G₂ * C) := by rw [hG₂L]
      _ = (G₂ * A * G₂) * C := by simp only [Matrix.mul_assoc]
  · calc A * (G₂ * A * G₂) = (A * G₂ * A) * G₂ := by simp only [Matrix.mul_assoc]
      _ = A * G₂ := by rw [hAG₂A.mul_mul_eq_self]
      _ = (B * G₂ * A) * G₂ := by rw [hBG₂A]
      _ = (B * G₂) * A * G₂ := by simp only [Matrix.mul_assoc]
      _ = (C * G₂) * A * G₂ := by rw [hG₂R]
      _ = C * (G₂ * A * G₂) := by simp only [Matrix.mul_assoc]

/-- **Hartwig's ring-general transitivity.** Over any ring `R`, if `MinusLE A B` and `MinusLE B C`,
then `MinusLE A C` (explicitly witnessed by `G₂ * A * G₂`, where `G₂` witnesses `MinusLE B C`). -/
theorem MinusLE.trans {A B C : Matrix m n R} (h₁ : MinusLE A B) (h₂ : MinusLE B C) :
    MinusLE A C := by
  obtain ⟨G₁, hG₁, hG₁L, hG₁R⟩ := h₁
  obtain ⟨G₂, hG₂, hG₂L, hG₂R⟩ := h₂
  obtain ⟨hRefl, hL, hR⟩ :=
    IsInnerInverse.trans_reflexive_minusLE hG₁ hG₁L hG₁R hG₂ hG₂L hG₂R
  exact ⟨G₂ * A * G₂, hRefl.isInnerInverse, hL, hR⟩

/-- Negation preserves `PaperLib.Matrix.MinusLE`. -/
theorem MinusLE.neg {A B : Matrix m n R} (h : MinusLE A B) : MinusLE (-A) (-B) := by
  obtain ⟨G, hG, hGA, hAG⟩ := h
  refine ⟨-G, isInnerInverse_iff.mpr ?_, ?_, ?_⟩
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hG.mul_mul_eq_self]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hGA]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hAG]

/-- `MinusLE (-A) (-B)` holds if and only if `MinusLE A B`. -/
theorem minusLE_neg_iff {A B : Matrix m n R} : MinusLE (-A) (-B) ↔ MinusLE A B :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, MinusLE.neg⟩

/-- Negation preserves `PaperLib.Matrix.MinusLT`. -/
theorem MinusLT.neg {A B : Matrix m n R} (h : MinusLT A B) : MinusLT (-A) (-B) :=
  ⟨h.minusLE.neg, neg_injective.ne h.ne⟩

/-- `MinusLT (-A) (-B)` holds if and only if `MinusLT A B`. -/
theorem minusLT_neg_iff {A B : Matrix m n R} : MinusLT (-A) (-B) ↔ MinusLT A B :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, MinusLT.neg⟩

end RingAlgebra

/-! ### 3. Involution, equivalence invariance, unit maximality, and block direct sums -/

section CommRingTranspose

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- Over a commutative ring `R`, transposition preserves `PaperLib.Matrix.MinusLE`. -/
theorem MinusLE.transpose {A B : Matrix m n R} (h : MinusLE A B) : MinusLE Aᵀ Bᵀ := by
  obtain ⟨G, hG, hGA, hAG⟩ := h
  refine ⟨Gᵀ, hG.transpose, ?_, ?_⟩
  · rw [← transpose_mul, ← transpose_mul, hAG]
  · rw [← transpose_mul, ← transpose_mul, hGA]

/-- Over a commutative ring `R`, `MinusLE Aᵀ Bᵀ` holds if and only if `MinusLE A B`. -/
theorem minusLE_transpose_iff {A B : Matrix m n R} : MinusLE Aᵀ Bᵀ ↔ MinusLE A B :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, MinusLE.transpose⟩

/-- Over a commutative ring `R`, transposition preserves `PaperLib.Matrix.MinusLT`. -/
theorem MinusLT.transpose {A B : Matrix m n R} (h : MinusLT A B) : MinusLT Aᵀ Bᵀ :=
  ⟨h.minusLE.transpose, fun hEq ↦ h.ne (transpose_injective hEq)⟩

/-- Over a commutative ring `R`, `MinusLT Aᵀ Bᵀ` holds if and only if `MinusLT A B`. -/
theorem minusLT_transpose_iff {A B : Matrix m n R} : MinusLT Aᵀ Bᵀ ↔ MinusLT A B :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, MinusLT.transpose⟩

end CommRingTranspose

section StarRingConjTranspose

variable {m n R : Type*} [Ring R] [StarRing R] [Fintype m] [Fintype n]

/-- Over a `⋆`-ring `R`, conjugate transposition preserves `PaperLib.Matrix.MinusLE`. -/
theorem MinusLE.conjTranspose {A B : Matrix m n R} (h : MinusLE A B) : MinusLE Aᴴ Bᴴ := by
  obtain ⟨G, hG, hGA, hAG⟩ := h
  refine ⟨Gᴴ, hG.conjTranspose, ?_, ?_⟩
  · rw [← conjTranspose_mul, ← conjTranspose_mul, hAG]
  · rw [← conjTranspose_mul, ← conjTranspose_mul, hGA]

/-- Over a `⋆`-ring `R`, `MinusLE Aᴴ Bᴴ` holds if and only if `MinusLE A B`. -/
theorem minusLE_conjTranspose_iff {A B : Matrix m n R} : MinusLE Aᴴ Bᴴ ↔ MinusLE A B :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    MinusLE.conjTranspose⟩

/-- Over a `⋆`-ring `R`, conjugate transposition preserves `PaperLib.Matrix.MinusLT`. -/
theorem MinusLT.conjTranspose {A B : Matrix m n R} (h : MinusLT A B) : MinusLT Aᴴ Bᴴ :=
  ⟨h.minusLE.conjTranspose, fun hEq ↦ h.ne (conjTranspose_injective hEq)⟩

/-- Over a `⋆`-ring `R`, `MinusLT Aᴴ Bᴴ` holds if and only if `MinusLT A B`. -/
theorem minusLT_conjTranspose_iff {A B : Matrix m n R} : MinusLT Aᴴ Bᴴ ↔ MinusLT A B :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    MinusLT.conjTranspose⟩

end StarRingConjTranspose

section LeftUnitsInvariance

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m]

/-- Left multiplication by a unit `U : (Matrix m m R)ˣ` preserves `PaperLib.Matrix.MinusLE`. -/
theorem MinusLE.units_mul_left (U : (Matrix m m R)ˣ) {A B : Matrix m n R} (h : MinusLE A B) :
    MinusLE ((U : Matrix m m R) * A) ((U : Matrix m m R) * B) := by
  obtain ⟨G, hG, hGA, hAG⟩ := h
  let Uinv : Matrix m m R := ↑U⁻¹
  have hInvMul : Uinv * (U : Matrix m m R) = 1 := Units.inv_mul U
  refine ⟨G * Uinv, isInnerInverse_iff.mpr ?_, ?_, ?_⟩
  · calc ((U : Matrix m m R) * A) * (G * Uinv) * ((U : Matrix m m R) * A)
        = (U : Matrix m m R) * (A * G * (Uinv * (U : Matrix m m R)) * A) := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix m m R) * A := by rw [hInvMul, Matrix.mul_one, hG.mul_mul_eq_self]
  · calc (G * Uinv) * ((U : Matrix m m R) * A)
        = G * (Uinv * (U : Matrix m m R)) * A := by simp only [Matrix.mul_assoc]
      _ = G * A := by rw [hInvMul, Matrix.mul_one]
      _ = G * B := hGA
      _ = G * (Uinv * (U : Matrix m m R)) * B := by rw [hInvMul, Matrix.mul_one]
      _ = (G * Uinv) * ((U : Matrix m m R) * B) := by simp only [Matrix.mul_assoc]
  · calc ((U : Matrix m m R) * A) * (G * Uinv)
        = (U : Matrix m m R) * (A * G) * Uinv := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix m m R) * (B * G) * Uinv := by rw [hAG]
      _ = ((U : Matrix m m R) * B) * (G * Uinv) := by simp only [Matrix.mul_assoc]

/-- Left multiplication by a unit `U : (Matrix m m R)ˣ` preserves and reflects
`PaperLib.Matrix.MinusLE`. -/
theorem minusLE_units_mul_left_iff (U : (Matrix m m R)ˣ) {A B : Matrix m n R} :
    MinusLE ((U : Matrix m m R) * A) ((U : Matrix m m R) * B) ↔ MinusLE A B := by
  refine ⟨fun h ↦ ?_, MinusLE.units_mul_left U⟩
  simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using h.units_mul_left U⁻¹

/-- Left multiplication by an invertible matrix `P : Matrix m m R` preserves and reflects
`PaperLib.Matrix.MinusLE`. -/
theorem IsUnit.minusLE_mul_left_iff {P : Matrix m m R} (hP : IsUnit P) {A B : Matrix m n R} :
    MinusLE (P * A) (P * B) ↔ MinusLE A B := by
  obtain ⟨U, rfl⟩ := hP; exact minusLE_units_mul_left_iff U

/-- Left multiplication by a unit `U : (Matrix m m R)ˣ` preserves and reflects
`PaperLib.Matrix.MinusLT`. -/
theorem minusLT_units_mul_left_iff (U : (Matrix m m R)ˣ) {A B : Matrix m n R} :
    MinusLT ((U : Matrix m m R) * A) ((U : Matrix m m R) * B) ↔ MinusLT A B := by
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨(minusLE_units_mul_left_iff U).mp hle, fun hEq ↦ hne (by rw [hEq])⟩,
    fun ⟨hle, hne⟩ ↦ ⟨hle.units_mul_left U, fun hEq ↦ hne ?_⟩⟩
  have h' := congrArg ((↑U⁻¹ : Matrix m m R) * ·) hEq
  simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using h'

end LeftUnitsInvariance

section RightUnitsInvariance

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq n]

/-- Right multiplication by a unit `V : (Matrix n n R)ˣ` preserves `PaperLib.Matrix.MinusLE`. -/
theorem MinusLE.mul_units_right (V : (Matrix n n R)ˣ) {A B : Matrix m n R} (h : MinusLE A B) :
    MinusLE (A * (V : Matrix n n R)) (B * (V : Matrix n n R)) := by
  obtain ⟨G, hG, hGA, hAG⟩ := h
  let Vinv : Matrix n n R := ↑V⁻¹
  have hMulInv : (V : Matrix n n R) * Vinv = 1 := Units.mul_inv V
  refine ⟨Vinv * G, isInnerInverse_iff.mpr ?_, ?_, ?_⟩
  · calc (A * (V : Matrix n n R)) * (Vinv * G) * (A * (V : Matrix n n R))
        = (A * ((V : Matrix n n R) * Vinv) * G * A) * (V : Matrix n n R) := by
            simp only [Matrix.mul_assoc]
      _ = A * (V : Matrix n n R) := by rw [hMulInv, Matrix.mul_one, hG.mul_mul_eq_self]
  · calc (Vinv * G) * (A * (V : Matrix n n R))
        = Vinv * (G * A) * (V : Matrix n n R) := by simp only [Matrix.mul_assoc]
      _ = Vinv * (G * B) * (V : Matrix n n R) := by rw [hGA]
      _ = (Vinv * G) * (B * (V : Matrix n n R)) := by simp only [Matrix.mul_assoc]
  · calc (A * (V : Matrix n n R)) * (Vinv * G)
        = A * ((V : Matrix n n R) * Vinv) * G := by simp only [Matrix.mul_assoc]
      _ = A * G := by rw [hMulInv, Matrix.mul_one]
      _ = B * G := hAG
      _ = B * ((V : Matrix n n R) * Vinv) * G := by rw [hMulInv, Matrix.mul_one]
      _ = (B * (V : Matrix n n R)) * (Vinv * G) := by simp only [Matrix.mul_assoc]

/-- Right multiplication by a unit `V : (Matrix n n R)ˣ` preserves and reflects
`PaperLib.Matrix.MinusLE`. -/
theorem minusLE_mul_units_right_iff (V : (Matrix n n R)ˣ) {A B : Matrix m n R} :
    MinusLE (A * (V : Matrix n n R)) (B * (V : Matrix n n R)) ↔ MinusLE A B := by
  refine ⟨fun h ↦ ?_, MinusLE.mul_units_right V⟩
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using h.mul_units_right V⁻¹

/-- Right multiplication by an invertible matrix `Q : Matrix n n R` preserves and reflects
`PaperLib.Matrix.MinusLE`. -/
theorem IsUnit.minusLE_mul_right_iff {Q : Matrix n n R} (hQ : IsUnit Q) {A B : Matrix m n R} :
    MinusLE (A * Q) (B * Q) ↔ MinusLE A B := by
  obtain ⟨V, rfl⟩ := hQ; exact minusLE_mul_units_right_iff V

/-- Right multiplication by a unit `V : (Matrix n n R)ˣ` preserves and reflects
`PaperLib.Matrix.MinusLT`. -/
theorem minusLT_mul_units_right_iff (V : (Matrix n n R)ˣ) {A B : Matrix m n R} :
    MinusLT (A * (V : Matrix n n R)) (B * (V : Matrix n n R)) ↔ MinusLT A B := by
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨(minusLE_mul_units_right_iff V).mp hle, fun hEq ↦ hne (by rw [hEq])⟩,
    fun ⟨hle, hne⟩ ↦ ⟨hle.mul_units_right V, fun hEq ↦ hne ?_⟩⟩
  have h' := congrArg (· * (↑V⁻¹ : Matrix n n R)) hEq
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using h'

end RightUnitsInvariance

section TwoSidedUnitsInvariance

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Two-sided multiplication by units `U : (Matrix m m R)ˣ` and `V : (Matrix n n R)ˣ` preserves and
reflects `PaperLib.Matrix.MinusLE`. -/
theorem minusLE_units_mul_mul_iff (U : (Matrix m m R)ˣ) (V : (Matrix n n R)ˣ)
    {A B : Matrix m n R} :
    MinusLE ((U : Matrix m m R) * A * (V : Matrix n n R))
      ((U : Matrix m m R) * B * (V : Matrix n n R)) ↔ MinusLE A B := by
  rw [minusLE_mul_units_right_iff V, minusLE_units_mul_left_iff U]

/-- Two-sided multiplication by invertible matrices `P : Matrix m m R` and `Q : Matrix n n R`
preserves and reflects `PaperLib.Matrix.MinusLE`. -/
theorem IsUnit.minusLE_mul_mul_iff {P : Matrix m m R} {Q : Matrix n n R}
    (hP : IsUnit P) (hQ : IsUnit Q) {A B : Matrix m n R} :
    MinusLE (P * A * Q) (P * B * Q) ↔ MinusLE A B := by
  rw [IsUnit.minusLE_mul_right_iff hQ, IsUnit.minusLE_mul_left_iff hP]

/-- Two-sided multiplication by units `U : (Matrix m m R)ˣ` and `V : (Matrix n n R)ˣ` preserves and
reflects `PaperLib.Matrix.MinusLT`. -/
theorem minusLT_units_mul_mul_iff (U : (Matrix m m R)ˣ) (V : (Matrix n n R)ˣ)
    {A B : Matrix m n R} :
    MinusLT ((U : Matrix m m R) * A * (V : Matrix n n R))
      ((U : Matrix m m R) * B * (V : Matrix n n R)) ↔ MinusLT A B := by
  rw [minusLT_mul_units_right_iff V, minusLT_units_mul_left_iff U]

end TwoSidedUnitsInvariance

section MaximalityAndBlockDirectSum

/-- Over any ring `R`, the identity matrix `1 : Matrix n n R` is maximal in
`PaperLib.Matrix.MinusLE`: `MinusLE (1 : Matrix n n R) B` holds if and only if `B = 1`. -/
theorem one_minusLE_iff {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    {B : Matrix n n R} : MinusLE (1 : Matrix n n R) B ↔ B = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, hGA, -⟩
    have hG1 : G = 1 := by simpa only [isInnerInverse_iff, Matrix.one_mul, Matrix.mul_one] using hG
    subst hG1
    simpa only [Matrix.one_mul, eq_comm] using hGA
  · rintro rfl; exact ⟨1, isInnerInverse_one, rfl, rfl⟩

/-- Every unit `U : (Matrix n n R)ˣ` is maximal in `PaperLib.Matrix.MinusLE`. -/
theorem units_minusLE_iff_eq {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (U : (Matrix n n R)ˣ) {B : Matrix n n R} :
    MinusLE (U : Matrix n n R) B ↔ (U : Matrix n n R) = B := by
  rw [← minusLE_units_mul_left_iff U⁻¹, Units.inv_mul, one_minusLE_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, Units.inv_mul]⟩
  calc (U : Matrix n n R) = (U : Matrix n n R) * 1 := (Matrix.mul_one _).symm
    _ = (U : Matrix n n R) * (↑U⁻¹ * B) := by rw [h]
    _ = B := by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

/-- Every invertible square matrix `A : Matrix n n R` is maximal in `PaperLib.Matrix.MinusLE`:
`MinusLE A B` holds if and only if `A = B`. -/
theorem IsUnit.minusLE_iff_eq {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (hA : IsUnit A) : MinusLE A B ↔ A = B := by
  obtain ⟨U, rfl⟩ := hA; exact units_minusLE_iff_eq U

/-- Block-diagonal direct sums preserve and reflect `PaperLib.Matrix.MinusLE` over any ring `R`. -/
theorem minusLE_fromBlocks_zero_iff {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    {A₁ B₁ : Matrix m₁ n₁ R} {A₂ B₂ : Matrix m₂ n₂ R} :
    MinusLE (fromBlocks A₁ 0 0 A₂) (fromBlocks B₁ 0 0 B₂) ↔ MinusLE A₁ B₁ ∧ MinusLE A₂ B₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, hGA, hAG⟩
    rw [isInnerInverse_iff, ← fromBlocks_toBlocks G] at hG
    rw [← fromBlocks_toBlocks G] at hGA hAG
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      at hG hGA hAG
    refine ⟨⟨G.toBlocks₁₁, isInnerInverse_iff.mpr (congrArg toBlocks₁₁ hG),
        congrArg toBlocks₁₁ hGA, congrArg toBlocks₁₁ hAG⟩,
      ⟨G.toBlocks₂₂, isInnerInverse_iff.mpr (congrArg toBlocks₂₂ hG),
        congrArg toBlocks₂₂ hGA, congrArg toBlocks₂₂ hAG⟩⟩
  · rintro ⟨⟨G₁, hG₁, hGA₁, hAG₁⟩, ⟨G₂, hG₂, hGA₂, hAG₂⟩⟩
    refine ⟨fromBlocks G₁ 0 0 G₂, isInnerInverse_iff.mpr ?_, ?_, ?_⟩
    · simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        hG₁.mul_mul_eq_self, hG₂.mul_mul_eq_self]
    · simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        hGA₁, hGA₂]
    · simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        hAG₁, hAG₂]

end MaximalityAndBlockDirectSum

/-! ### 4. Idempotent dominance and compatibility with the Loewner order -/

section IdempotentRing

variable {n R : Type*} [Ring R] [Fintype n]

/-- **Idempotent dominance over associative rings.** If `Q : Matrix n n R` is idempotent
(`Q * Q = Q`), then `MinusLE P Q` holds if and only if `P` is idempotent and absorbed on both sides
by `Q` (`P * Q = P` and `Q * P = P`). -/
theorem minusLE_iff_isIdempotentElem_and_mul_eq {P Q : Matrix n n R} (hQ : IsIdempotentElem Q) :
    MinusLE P Q ↔ IsIdempotentElem P ∧ P * Q = P ∧ Q * P = P := by
  refine ⟨?_, fun ⟨hP, hPQ, hQP⟩ ↦ ?_⟩
  · rintro ⟨G, hG, hGP, hPG⟩
    have hQGP : Q * G * P = P := IsInnerInverse.left_mul_eq_self hG hPG
    have hPGQ : P * G * Q = P := IsInnerInverse.mul_right_eq_self hG hGP
    have hQP : Q * P = P := by
      calc Q * P = Q * (Q * G * P) := by rw [hQGP]
        _ = (Q * Q) * G * P := by simp only [Matrix.mul_assoc]
        _ = Q * G * P := by rw [hQ.eq]
        _ = P := hQGP
    have hPQ : P * Q = P := by
      calc P * Q = (P * G * Q) * Q := by rw [hPGQ]
        _ = P * G * (Q * Q) := by simp only [Matrix.mul_assoc]
        _ = P * G * Q := by rw [hQ.eq]
        _ = P := hPGQ
    have hPP : IsIdempotentElem P := by
      change P * P = P
      calc P * P = P * (Q * G * P) := by rw [hQGP]
        _ = (P * Q) * G * P := by simp only [Matrix.mul_assoc]
        _ = P * G * P := by rw [hPQ]
        _ = P := hG.mul_mul_eq_self
    exact ⟨hPP, hPQ, hQP⟩
  · refine ⟨P, isInnerInverse_iff.mpr (by rw [hP.eq, hP.eq]), ?_, ?_⟩
    · rw [hP.eq, hPQ]
    · rw [hP.eq, hQP]

/-- Every matrix `P : Matrix n n R` lying below an idempotent `Q` in `PaperLib.Matrix.MinusLE` is
itself idempotent. -/
theorem IsIdempotentElem.of_minusLE {P Q : Matrix n n R} (hQ : IsIdempotentElem Q)
    (h : MinusLE P Q) : IsIdempotentElem P :=
  ((minusLE_iff_isIdempotentElem_and_mul_eq hQ).mp h).1

/-- If `Q : Matrix n n R` is idempotent and `MinusLE P Q`, then the complementary matrix `Q - P` is
also idempotent. -/
theorem IsIdempotentElem.sub_of_minusLE {P Q : Matrix n n R} (hQ : IsIdempotentElem Q)
    (h : MinusLE P Q) : IsIdempotentElem (Q - P) := by
  obtain ⟨hP, hPQ, hQP⟩ := (minusLE_iff_isIdempotentElem_and_mul_eq hQ).mp h
  change (Q - P) * (Q - P) = Q - P
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.eq, hQP, hPQ, hP.eq, sub_self, sub_zero]

/-- If `Q : Matrix n n R` is idempotent and `MinusLE P Q`, then `P * (Q - P) = 0`. -/
theorem MinusLE.mul_sub_eq_zero_of_isIdempotentElem {P Q : Matrix n n R}
    (hQ : IsIdempotentElem Q) (h : MinusLE P Q) : P * (Q - P) = 0 := by
  obtain ⟨hP, hPQ, -⟩ := (minusLE_iff_isIdempotentElem_and_mul_eq hQ).mp h
  rw [Matrix.mul_sub, hPQ, hP.eq, sub_self]

/-- If `Q : Matrix n n R` is idempotent and `MinusLE P Q`, then `(Q - P) * P = 0`. -/
theorem MinusLE.sub_mul_eq_zero_of_isIdempotentElem {P Q : Matrix n n R}
    (hQ : IsIdempotentElem Q) (h : MinusLE P Q) : (Q - P) * P = 0 := by
  obtain ⟨hP, -, hQP⟩ := (minusLE_iff_isIdempotentElem_and_mul_eq hQ).mp h
  rw [Matrix.sub_mul, hQP, hP.eq, sub_self]

/-- Over any ring `R`, if `Q : Matrix n n R` is idempotent and `MinusLE P Q`, then
`MinusLE (Q - P) Q`. Unlike general matrices (where difference symmetry requires regular scalars),
idempotent ceilings preserve difference dominance over every ring. -/
theorem MinusLE.sub_of_isIdempotentElem {P Q : Matrix n n R} (hQ : IsIdempotentElem Q)
    (h : MinusLE P Q) : MinusLE (Q - P) Q := by
  obtain ⟨-, hPQ, hQP⟩ := (minusLE_iff_isIdempotentElem_and_mul_eq hQ).mp h
  refine (minusLE_iff_isIdempotentElem_and_mul_eq hQ).mpr
    ⟨IsIdempotentElem.sub_of_minusLE hQ h, ?_, ?_⟩
  · rw [Matrix.sub_mul, hQ.eq, hPQ]
  · rw [Matrix.mul_sub, hQ.eq, hQP]

end IdempotentRing

section IdempotentOne

variable {n R : Type*} [Ring R] [Fintype n] [DecidableEq n]

/-- Over any ring `R`, `MinusLE P 1` holds if and only if `P` is idempotent (`P * P = P`). -/
theorem minusLE_one_iff_isIdempotentElem {P : Matrix n n R} :
    MinusLE P 1 ↔ IsIdempotentElem P := by
  have h1 : IsIdempotentElem (1 : Matrix n n R) := Matrix.one_mul 1
  simp only [minusLE_iff_isIdempotentElem_and_mul_eq h1, Matrix.mul_one, Matrix.one_mul,
    and_self, and_true]

end IdempotentOne

section HermitianIdempotent

variable {n R : Type*} [Ring R] [StarRing R] [Fintype n]

/-- Over a `⋆`-ring `R`, for Hermitian idempotents `P, Q : Matrix n n R`, `MinusLE P Q` holds if
and only if `P * Q = P`. -/
theorem minusLE_iff_mul_eq_of_isHermitian {P Q : Matrix n n R}
    (hP : P.IsHermitian) (hPi : IsIdempotentElem P)
    (hQ : Q.IsHermitian) (hQi : IsIdempotentElem Q) : MinusLE P Q ↔ P * Q = P := by
  rw [minusLE_iff_isIdempotentElem_and_mul_eq hQi]
  refine ⟨fun h ↦ h.2.1, fun hPQ ↦ ⟨hPi, hPQ, ?_⟩⟩
  calc Q * P = Qᴴ * Pᴴ := by rw [hQ.eq, hP.eq]
    _ = (P * Q)ᴴ := (conjTranspose_mul P Q).symm
    _ = P := by rw [hPQ, hP.eq]

/-- Over a `⋆`-ring `R`, for Hermitian idempotents `P, Q : Matrix n n R`, `MinusLE P Q` holds if
and only if `Q * P = P`. -/
theorem minusLE_iff_left_mul_eq_of_isHermitian {P Q : Matrix n n R}
    (hP : P.IsHermitian) (hPi : IsIdempotentElem P)
    (hQ : Q.IsHermitian) (hQi : IsIdempotentElem Q) : MinusLE P Q ↔ Q * P = P := by
  rw [minusLE_iff_isIdempotentElem_and_mul_eq hQi]
  refine ⟨fun h ↦ h.2.2, fun hQP ↦ ⟨hPi, ?_, hQP⟩⟩
  calc P * Q = Pᴴ * Qᴴ := by rw [hP.eq, hQ.eq]
    _ = (Q * P)ᴴ := (conjTranspose_mul Q P).symm
    _ = P := by rw [hQP, hP.eq]

end HermitianIdempotent

section LoewnerHermitianIdempotent

variable {n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]

/-- **Coincidence of the Hartwig minus order and the Loewner order on Hermitian projections.**
Over a `⋆`-ordered field `R`, for Hermitian idempotents `P, Q : Matrix n n R`, `MinusLE P Q` holds
if and only if `Q - P` is positive semidefinite. -/
theorem minusLE_iff_sub_posSemidef_of_isHermitian {P Q : Matrix n n R}
    (hP : P.IsHermitian) (hPi : IsIdempotentElem P)
    (hQ : Q.IsHermitian) (hQi : IsIdempotentElem Q) : MinusLE P Q ↔ (Q - P).PosSemidef := by
  refine ⟨fun h ↦ ?_, fun hpos ↦ ?_⟩
  · -- Step 1 (`→`): `Q - P` is Hermitian and idempotent, hence `(Q - P)ᴴ * (Q - P) = Q - P`.
    have hD : IsIdempotentElem (Q - P) := IsIdempotentElem.sub_of_minusLE hQi h
    have hDH : (Q - P).IsHermitian := hQ.sub hP
    have hEq : (Q - P)ᴴ * (Q - P) = Q - P := by rw [hDH.eq, hD.eq]
    exact hEq ▸ posSemidef_conjTranspose_mul_self (Q - P)
  · -- Step 2 (`←`): congruence by `1 - Q` sends `Q - P` to `-(Xᴴ * X)` for `X = P * (1 - Q)`.
    classical
    let X : Matrix n n R := P * (1 - Q)
    have h1Q : (1 - Q).IsHermitian := isHermitian_one.sub hQ
    have h1QQ : (1 - Q) * Q = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQi.eq, sub_self]
    have hXX : Xᴴ * X = (1 - Q) * P * (1 - Q) := by
      calc Xᴴ * X = ((1 - Q)ᴴ * Pᴴ) * (P * (1 - Q)) := by rw [conjTranspose_mul]
        _ = (1 - Q) * (P * P) * (1 - Q) := by rw [h1Q.eq, hP.eq]; simp only [Matrix.mul_assoc]
        _ = (1 - Q) * P * (1 - Q) := by rw [hPi.eq]
    have hCong : (1 - Q)ᴴ * (Q - P) * (1 - Q) = -(Xᴴ * X) := by
      calc (1 - Q)ᴴ * (Q - P) * (1 - Q)
          = ((1 - Q) * Q - (1 - Q) * P) * (1 - Q) := by rw [h1Q.eq, Matrix.mul_sub (1 - Q) Q P]
        _ = -(Xᴴ * X) := by rw [h1QQ, zero_sub, Matrix.neg_mul, hXX]
    -- Step 3: trace nonnegativity forces `trace (Xᴴ * X) = 0`, hence `X = 0` and `P * Q = P`.
    have hNegPos : (-(Xᴴ * X)).PosSemidef := hCong ▸ hpos.conjTranspose_mul_mul_same (1 - Q)
    have htr_le : (Xᴴ * X).trace ≤ 0 := by
      have hnonneg := hNegPos.trace_nonneg
      rwa [trace_neg, Left.nonneg_neg_iff] at hnonneg
    have htr_ge : 0 ≤ (Xᴴ * X).trace := (posSemidef_conjTranspose_mul_self X).trace_nonneg
    have hX0 : X = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (le_antisymm htr_le htr_ge)
    have hPQ : P * Q = P := by
      have hsub : P - P * Q = 0 := by simpa only [X, Matrix.mul_sub, Matrix.mul_one] using hX0
      exact (sub_eq_zero.mp hsub).symm
    exact (minusLE_iff_mul_eq_of_isHermitian hP hPi hQ hQi).mpr hPQ

end LoewnerHermitianIdempotent

/-! ### 5. Direct-sum range splitting, Marsaglia–Styan rank subtractivity, and partial order -/

section FieldRankAux

variable {K m n : Type*} [Field K] [Fintype n]

private lemma rank_sub_of_range_eq_sup_and_disjoint {A B : Matrix m n K}
    (h : LinearMap.range B.mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range (B - A).mulVecLin ∧
      Disjoint (LinearMap.range A.mulVecLin) (LinearMap.range (B - A).mulVecLin)) :
    (B - A).rank + A.rank = B.rank := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range (B - A).mulVecLin)
  rw [← h.1, h.2.eq_bot, finrank_bot, add_zero, finrank_range_mulVecLin,
    finrank_range_mulVecLin, finrank_range_mulVecLin] at hsum
  omega

end FieldRankAux

section FieldPartialOrder

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

private lemma minusLE_imp_range_eq_sup_and_disjoint {A B : Matrix m n K} (h : MinusLE A B) :
    LinearMap.range B.mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range (B - A).mulVecLin ∧
    Disjoint (LinearMap.range A.mulVecLin) (LinearMap.range (B - A).mulVecLin) := by
  obtain ⟨G, hG, hGA, hAG⟩ := h
  have hBGA : B * G * A = A := IsInnerInverse.left_mul_eq_self hG hAG
  have hAGB : A * G * B = A := IsInnerInverse.mul_right_eq_self hG hGA
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_), Submodule.disjoint_def.mpr ?_⟩
  · rintro - ⟨x, rfl⟩
    have hsplit : B *ᵥ x = A *ᵥ x + (B - A) *ᵥ x := by rw [← add_mulVec, add_sub_cancel]
    rw [mulVecLin_apply, hsplit]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  · rintro - ⟨x, rfl⟩
    refine ⟨(G * A) *ᵥ x, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, hBGA]
  · rintro - ⟨x, rfl⟩
    refine ⟨x - (G * A) *ᵥ x, ?_⟩
    simp only [mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hBGA, sub_mulVec]
  · rintro v ⟨x, rfl⟩ ⟨y, hy⟩
    simp only [mulVecLin_apply] at hy ⊢
    have h1 : (A * G) *ᵥ (A *ᵥ x) = A *ᵥ x := by rw [mulVec_mulVec, hG.mul_mul_eq_self]
    have h2 : (A * G) *ᵥ (A *ᵥ x) = 0 := by
      rw [← hy, mulVec_mulVec, Matrix.mul_sub, hAGB, hG.mul_mul_eq_self, sub_self, zero_mulVec]
    exact h1.symm.trans h2

private lemma minusLE_of_rank_sub {A B : Matrix m n K} (hrank : (B - A).rank + A.rank = B.rank) :
    MinusLE A B := by
  -- Step 1: full-rank factorizations `A = L₁ * R₁`, `B - A = L₂ * R₂` concatenate to `B = L * R₀`.
  obtain ⟨r₁, hr₁, L₁, R₁, hA⟩ :
      ∃ r₁ : ℕ, A.rank = r₁ ∧ ∃ (L₁ : Matrix m (Fin r₁) K) (R₁ : Matrix (Fin r₁) n K),
        A = L₁ * R₁ := ⟨A.rank, rfl, A.exists_eq_mul_fin_rank⟩
  obtain ⟨r₂, hr₂, L₂, R₂, hD⟩ :
      ∃ r₂ : ℕ, (B - A).rank = r₂ ∧ ∃ (L₂ : Matrix m (Fin r₂) K) (R₂ : Matrix (Fin r₂) n K),
        B - A = L₂ * R₂ := ⟨(B - A).rank, rfl, (B - A).exists_eq_mul_fin_rank⟩
  let L : Matrix m (Fin r₁ ⊕ Fin r₂) K := fromCols L₁ L₂
  let R₀ : Matrix (Fin r₁ ⊕ Fin r₂) n K := fromRows R₁ R₂
  have hLR₀ : L * R₀ = B := by rw [fromCols_mul_fromRows, ← hA, ← hD, add_sub_cancel]
  have hcard : Fintype.card (Fin r₁ ⊕ Fin r₂) = B.rank := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  -- Step 2: full column rank of `L` and row rank of `R₀` yield one-sided inverses `X` and `Y`.
  have hL : L.rank = Fintype.card (Fin r₁ ⊕ Fin r₂) := by
    refine le_antisymm L.rank_le_card_width ?_
    calc Fintype.card (Fin r₁ ⊕ Fin r₂) = B.rank := hcard
      _ = (L * R₀).rank := by rw [hLR₀]
      _ ≤ L.rank := rank_mul_le_left L R₀
  have hR₀ : R₀.rank = Fintype.card (Fin r₁ ⊕ Fin r₂) := by
    refine le_antisymm R₀.rank_le_card_height ?_
    calc Fintype.card (Fin r₁ ⊕ Fin r₂) = B.rank := hcard
      _ = (L * R₀).rank := by rw [hLR₀]
      _ ≤ R₀.rank := rank_mul_le_right L R₀
  obtain ⟨X, hXL⟩ := exists_mul_eq_one_of_rank_eq_card hL
  obtain ⟨Y, hR₀Y⟩ := exists_mul_eq_one_right_of_rank_eq_card hR₀
  have hXblocks :
      fromBlocks (X.toRows₁ * L₁) (X.toRows₁ * L₂) (X.toRows₂ * L₁) (X.toRows₂ * L₂) =
        fromBlocks 1 0 0 1 := by
    rw [← fromRows_mul_fromCols, fromRows_toRows, fromBlocks_one]; exact hXL
  have hYblocks :
      fromBlocks (R₁ * Y.toCols₁) (R₁ * Y.toCols₂) (R₂ * Y.toCols₁) (R₂ * Y.toCols₂) =
        fromBlocks 1 0 0 1 := by
    rw [← fromRows_mul_fromCols, fromCols_toCols, fromBlocks_one]; exact hR₀Y
  -- Step 3: `Y.toCols₁ * X.toRows₁` is an inner inverse of `A` annihilating `B - A`.
  have hP₁L₁ : X.toRows₁ * L₁ = 1 := congrArg toBlocks₁₁ hXblocks
  have hP₁L₂ : X.toRows₁ * L₂ = 0 := congrArg toBlocks₁₂ hXblocks
  have hR₁Q₁ : R₁ * Y.toCols₁ = 1 := congrArg toBlocks₁₁ hYblocks
  have hR₂Q₁ : R₂ * Y.toCols₁ = 0 := congrArg toBlocks₂₁ hYblocks
  refine minusLE_iff_sub_mul_eq_zero.mpr ⟨Y.toCols₁ * X.toRows₁, isInnerInverse_iff.mpr ?_,
    ?_, ?_⟩
  · calc A * (Y.toCols₁ * X.toRows₁) * A
        = L₁ * (R₁ * Y.toCols₁) * (X.toRows₁ * L₁) * R₁ := by rw [hA]; simp only [Matrix.mul_assoc]
      _ = L₁ * R₁ := by rw [hR₁Q₁, hP₁L₁, Matrix.mul_one, Matrix.mul_one]
      _ = A := hA.symm
  · calc (B - A) * (Y.toCols₁ * X.toRows₁)
        = L₂ * (R₂ * Y.toCols₁) * X.toRows₁ := by rw [hD]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hR₂Q₁, Matrix.mul_zero, Matrix.zero_mul]
  · calc (Y.toCols₁ * X.toRows₁) * (B - A)
        = Y.toCols₁ * (X.toRows₁ * L₂) * R₂ := by rw [hD]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP₁L₂, Matrix.mul_zero, Matrix.zero_mul]

/-- **Reflexivity of Hartwig's minus order over fields.** Every matrix `A : Matrix m n K` over a
field `K` satisfies `MinusLE A A`. -/
@[refl] theorem minusLE_refl (A : Matrix m n K) : MinusLE A A :=
  minusLE_self_iff_exists_isInnerInverse.mpr (exists_isInnerInverse A)

/-- **Direct-sum range characterization of Hartwig's minus order.** Over a field `K`,
`MinusLE A B` holds if and only if the column space of `B` is the internal direct sum of the column
spaces of `A` and `B - A`. -/
theorem minusLE_iff_range_eq_sup_and_disjoint {A B : Matrix m n K} :
    MinusLE A B ↔
      LinearMap.range B.mulVecLin =
        LinearMap.range A.mulVecLin ⊔ LinearMap.range (B - A).mulVecLin ∧
      Disjoint (LinearMap.range A.mulVecLin) (LinearMap.range (B - A).mulVecLin) :=
  ⟨minusLE_imp_range_eq_sup_and_disjoint,
    fun h ↦ minusLE_of_rank_sub (rank_sub_of_range_eq_sup_and_disjoint h)⟩

/-- **Marsaglia–Styan rank subtractivity.** Over a field `K`, `MinusLE A B` holds if and only if
`(B - A).rank + A.rank = B.rank`. -/
theorem minusLE_iff_rank_sub {A B : Matrix m n K} :
    MinusLE A B ↔ (B - A).rank + A.rank = B.rank :=
  ⟨fun h ↦ rank_sub_of_range_eq_sup_and_disjoint (minusLE_imp_range_eq_sup_and_disjoint h),
    minusLE_of_rank_sub⟩

/-- **Integer rank subtractivity.** Over a field `K`, `MinusLE A B` holds if and only if
`((B - A).rank : ℤ) = (B.rank : ℤ) - (A.rank : ℤ)`. -/
theorem minusLE_iff_cast_rank_sub {A B : Matrix m n K} :
    MinusLE A B ↔ ((B - A).rank : ℤ) = (B.rank : ℤ) - (A.rank : ℤ) := by
  rw [minusLE_iff_rank_sub]; omega

/-- Guarded natural-number rank subtractivity: over a field `K`, `MinusLE A B` holds if and only
if `A.rank ≤ B.rank` and `(B - A).rank = B.rank - A.rank`. -/
theorem minusLE_iff_nat_rank_sub {A B : Matrix m n K} :
    MinusLE A B ↔ A.rank ≤ B.rank ∧ (B - A).rank = B.rank - A.rank := by
  rw [minusLE_iff_rank_sub]; omega

/-- **Difference symmetry over fields.** If `MinusLE A B` over a field `K`, then
`MinusLE (B - A) B`. -/
theorem MinusLE.symm_sub {A B : Matrix m n K} (h : MinusLE A B) : MinusLE (B - A) B := by
  rw [minusLE_iff_rank_sub, sub_sub_self]
  have hr := minusLE_iff_rank_sub.mp h; omega

/-- **Rank monotonicity.** Over a field `K`, `MinusLE A B` implies `A.rank ≤ B.rank`. -/
theorem MinusLE.rank_le {A B : Matrix m n K} (h : MinusLE A B) : A.rank ≤ B.rank := by
  have hr := minusLE_iff_rank_sub.mp h; omega

/-- **Rank equality rigidity.** Over a field `K`, if `MinusLE A B` and `A.rank = B.rank`, then
`A = B`. -/
theorem MinusLE.eq_of_rank_eq {A B : Matrix m n K} (h : MinusLE A B) (hr : A.rank = B.rank) :
    A = B := by
  have hsub := minusLE_iff_rank_sub.mp h
  have h0 : (B - A).rank = 0 := by omega
  exact (sub_eq_zero.mp (rank_eq_zero_iff.mp h0)).symm

/-- **Antisymmetry of Hartwig's minus order over fields.** If `MinusLE A B` and `MinusLE B A`,
then `A = B`. -/
theorem MinusLE.antisymm {A B : Matrix m n K} (h₁ : MinusLE A B) (h₂ : MinusLE B A) : A = B :=
  h₁.eq_of_rank_eq (le_antisymm h₁.rank_le h₂.rank_le)

/-- **Strict rank monotonicity.** Over a field `K`, `MinusLT A B` implies `A.rank < B.rank`. -/
theorem MinusLT.rank_lt {A B : Matrix m n K} (h : MinusLT A B) : A.rank < B.rank :=
  lt_of_le_of_ne h.minusLE.rank_le fun hr ↦ h.ne (h.minusLE.eq_of_rank_eq hr)

/-- Over a field `K`, `MinusLT A B` precludes `MinusLE B A`. -/
theorem MinusLT.not_minusLE {A B : Matrix m n K} (h : MinusLT A B) : ¬ MinusLE B A :=
  fun hBA ↦ h.ne (h.minusLE.antisymm hBA)

/-- Asymmetry of `PaperLib.Matrix.MinusLT` over a field `K`. -/
theorem MinusLT.asymm {A B : Matrix m n K} (h : MinusLT A B) : ¬ MinusLT B A :=
  fun hBA ↦ h.not_minusLE hBA.minusLE

/-- Mixed transitivity `MinusLT A B → MinusLE B C → MinusLT A C` over a field `K`. -/
theorem MinusLT.trans_minusLE {A B C : Matrix m n K} (h₁ : MinusLT A B) (h₂ : MinusLE B C) :
    MinusLT A C :=
  ⟨h₁.minusLE.trans h₂, fun hEq ↦ (lt_of_lt_of_le h₁.rank_lt h₂.rank_le).ne (hEq ▸ rfl)⟩

/-- Mixed transitivity `MinusLE A B → MinusLT B C → MinusLT A C` over a field `K`. -/
theorem MinusLE.trans_minusLT {A B C : Matrix m n K} (h₁ : MinusLE A B) (h₂ : MinusLT B C) :
    MinusLT A C :=
  ⟨h₁.trans h₂.minusLE, fun hEq ↦ (lt_of_le_of_lt h₁.rank_le h₂.rank_lt).ne (hEq ▸ rfl)⟩

/-- Transitivity of `PaperLib.Matrix.MinusLT` over a field `K`. -/
theorem MinusLT.trans {A B C : Matrix m n K} (h₁ : MinusLT A B) (h₂ : MinusLT B C) :
    MinusLT A C :=
  h₁.trans_minusLE h₂.minusLE

end FieldPartialOrder

/-! ### 6. Concrete low-dimensional separation and sharpness witnesses -/

section Witnesses

private lemma isIdempotentElem_finTwoProj {R : Type*} [Semiring R] :
    IsIdempotentElem (Matrix.of ![![(1 : R), 0], ![0, 0]]) := by
  change Matrix.of ![![(1 : R), 0], ![0, 0]] * Matrix.of ![![(1 : R), 0], ![0, 0]] = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isIdempotentElem_finTwoOblique {R : Type*} [Semiring R] :
    IsIdempotentElem (Matrix.of ![![(1 : R), 1], ![0, 0]]) := by
  change Matrix.of ![![(1 : R), 1], ![0, 0]] * Matrix.of ![![(1 : R), 1], ![0, 0]] = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isHermitian_finTwoProjRat :
    (Matrix.of ![![(1 : ℚ), 0], ![0, 0]]).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

/-- Strict minus inequality `MinusLT (0 : Matrix (Fin 2) (Fin 2) ℚ) ![![1, 0], ![0, 0]]`. -/
theorem zero_minusLT_fin_two_proj :
    MinusLT (0 : Matrix (Fin 2) (Fin 2) ℚ) (Matrix.of ![![(1 : ℚ), 0], ![0, 0]]) := by
  refine ⟨zero_minusLE _, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h; norm_num at h00

/-- Strict minus inequality `MinusLT ![![1, 0], ![0, 0]] (1 : Matrix (Fin 2) (Fin 2) ℚ)`. -/
theorem fin_two_proj_minusLT_one :
    MinusLT (Matrix.of ![![(1 : ℚ), 0], ![0, 0]]) (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨minusLE_one_iff_isIdempotentElem.mpr isIdempotentElem_finTwoProj, fun h ↦ ?_⟩
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 1) h; norm_num at h11

/-- Strict two-step minus-order chain `0 <⁻ diag(1, 0) <⁻ 1` in `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem minusLT_chain_fin_two_rat :
    MinusLT (0 : Matrix (Fin 2) (Fin 2) ℚ) (Matrix.of ![![(1 : ℚ), 0], ![0, 0]]) ∧
      MinusLT (Matrix.of ![![(1 : ℚ), 0], ![0, 0]]) (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨zero_minusLT_fin_two_proj, fin_two_proj_minusLT_one⟩

/-- **Separation of the Loewner semidefinite order from Hartwig's minus order.** On `Fin 2` over
`ℚ`, `A = ![![1, 0], ![0, 0]]` and `B = ![![2, 0], ![0, 0]]` satisfy `(B - A).PosSemidef` and
`A ≠ B`, yet `¬ MinusLE A B`. -/
theorem posSemidef_sub_and_not_minusLE_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 0], ![0, 0]]
    (B - A).PosSemidef ∧ A ≠ B ∧ ¬ MinusLE A B := by
  intro A B
  have hBA : B - A = A := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hB : B = A + A := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hne : A ≠ B := by
    intro hEq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) hEq
    norm_num [A, B] at h00
  refine ⟨?_, hne, ?_⟩
  · rw [hBA]
    have hAA : Aᴴ * A = A := by rw [isHermitian_finTwoProjRat.eq, isIdempotentElem_finTwoProj.eq]
    exact hAA ▸ posSemidef_conjTranspose_mul_self A
  · rintro ⟨G, hG, hGA, -⟩
    have hEq : A = B := by
      calc A = A * G * B := (IsInnerInverse.mul_right_eq_self hG hGA).symm
        _ = A * G * (A + A) := by rw [hB]
        _ = A * G * A + A * G * A := by rw [Matrix.mul_add]
        _ = A + A := by rw [hG.mul_mul_eq_self]
        _ = B := hB.symm
    exact hne hEq

/-- **Oblique idempotent dominance without self-adjointness.** On `Fin 2` over `ℚ`, the
non-Hermitian idempotent `P = ![![1, 1], ![0, 0]]` satisfies `MinusLE P 1` while
`¬ P.IsHermitian`. -/
theorem minusLE_one_and_not_isHermitian_fin_two_oblique :
    let P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 0]]
    MinusLE P 1 ∧ ¬ P.IsHermitian := by
  intro P
  refine ⟨minusLE_one_iff_isIdempotentElem.mpr isIdempotentElem_finTwoOblique, fun hH ↦ ?_⟩
  have h10 := hH.apply 1 0
  norm_num [P] at h10

/-- For the oblique idempotent `P = ![![1, 1], ![0, 0]]` over `ℚ`, `MinusLE P 1` holds yet `1 - P`
is not positive semidefinite, showing that `minusLE_iff_sub_posSemidef_of_isHermitian` requires the
Hermitian hypothesis. -/
theorem not_posSemidef_one_sub_fin_two_oblique :
    let P : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 0]]
    MinusLE P 1 ∧ ¬ (1 - P).PosSemidef := by
  intro P
  refine ⟨minusLE_one_and_not_isHermitian_fin_two_oblique.1, fun hpos ↦ ?_⟩
  have h10 := hpos.isHermitian.apply 1 0
  norm_num [P] at h10

/-- **Sharpness of regular scalars for reflexivity and difference symmetry.** Over `ℤ`, the `1 × 1`
matrix `M = ![![2]]` satisfies `MinusLE 0 M`, yet `¬ MinusLE (M - 0) M`. -/
theorem zero_minusLE_and_not_sub_minusLE_fin_one_int :
    let M : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of ![![2]]
    MinusLE (0 : Matrix (Fin 1) (Fin 1) ℤ) M ∧ ¬ MinusLE (M - 0) M := by
  intro M
  refine ⟨zero_minusLE M, ?_⟩
  rw [sub_zero, minusLE_self_iff_exists_isInnerInverse]
  rintro ⟨G, hG⟩
  have h00 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℤ ↦ X 0 0) hG.mul_mul_eq_self
  simp only [M, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    of_apply, cons_val_zero] at h00
  omega

end Witnesses

end PaperLib.Matrix
