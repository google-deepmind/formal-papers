/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Row Contractions, Row Isometries, and the Frazho–Bunce–Popescu Dilation Theorem

This module develops multivariable noncommutative dilation theory for finite families of bounded
linear operators on a Hilbert space over an arbitrary `RCLike 𝕜`:

1. **Column contractions and the column operator**: `OperatorDilation.IsColumnContraction`,
   characterizing `∑ i, (B i)† ∘L B i ≤ 1` via the operator norm `‖columnOp B‖ ≤ 1` of the column
   operator `columnOp B : H →L[𝕜] PiLp 2 (fun _ : ι ↦ H)` and via the quadratic sum bound
   `∀ x, ∑ i, ‖B i x‖ ^ 2 ≤ ‖x‖ ^ 2`, together with `‖B i‖ ≤ 1` and positivity of the defect
   operator `1 - columnOp B ∘L (columnOp B)†`.
2. **Row isometries with orthogonal ranges**: `OperatorDilation.IsRowIsometry`, requiring each
   `S i` to be an isometry with `(S i)† ∘L S j = 0` for `i ≠ j`, and its characterization
   `(S i)† ∘L S j = if i = j then 1 else 0`.
3. **Word operators on `FreeMonoid ι`**: `OperatorDilation.wordOp` (the monoid homomorphism
   `FreeMonoid.lift S`) and word reversal `OperatorDilation.wordRev`, together with the
   intertwining and compression identities `OperatorDilation.wordOp_reverse_adjoint` and
   `OperatorDilation.adjoint_comp_wordOp_comp_of_isometry`.
4. **Explicit Frazho–Bunce–Popescu isometric dilation**: the Hilbert space
   `OperatorDilation.RowDilationSpace`, the canonical isometric embedding
   `OperatorDilation.rowDilationEmbed`, the explicit row-isometric shift coextension
   `OperatorDilation.rowDilationShift`, the existential theorem
   `OperatorDilation.frazhoBuncePopescu_dilation`, and the converse necessity theorem
   `OperatorDilation.isColumnContraction_of_isRowIsometry_coextension`.
5. **Witnesses**: a concrete `ℂ`-scalar `Fin 2` column contraction `(1 / 2) • 1` admitting a
   row-isometric coextension, and the sharpness counterexample `B 0 = 1, B 1 = 1` failing
   `IsColumnContraction` and admitting no row-isometric coextension.

## Main declarations

* `OperatorDilation.IsColumnContraction`, `OperatorDilation.columnOp`,
  `OperatorDilation.norm_sq_columnOp`, `OperatorDilation.isColumnContraction_iff_opNorm_le_one`,
  `OperatorDilation.isColumnContraction_iff_sum_norm_sq_le`,
  `OperatorDilation.IsColumnContraction.opNorm_le_one`,
  `OperatorDilation.IsColumnContraction.one_sub_columnOp_comp_adjoint_nonneg`.
* `OperatorDilation.IsRowIsometry`, `OperatorDilation.isRowIsometry_iff_adjoint_comp`,
  `OperatorDilation.IsRowIsometry.adjoint_comp_self`,
  `OperatorDilation.IsRowIsometry.adjoint_comp_ne`,
  `OperatorDilation.IsRowIsometry.inner_apply_ne`.
* `OperatorDilation.wordOp`, `OperatorDilation.wordRev`, `OperatorDilation.wordRev_mul_of`,
  `OperatorDilation.wordOp_reverse_adjoint`,
  `OperatorDilation.adjoint_comp_wordOp_comp_of_isometry`.
* `OperatorDilation.RowDilationSpace`, `OperatorDilation.rowDilationEmbed`,
  `OperatorDilation.rowDilationShift`, `OperatorDilation.isRowIsometry_rowDilationShift`,
  `OperatorDilation.rowDilationShift_adjoint_comp_embed`,
  `OperatorDilation.frazhoBuncePopescu_dilation`,
  `OperatorDilation.isColumnContraction_of_isRowIsometry_coextension`.
* `OperatorDilation.isColumnContraction_half_finTwo_witness`,
  `OperatorDilation.exists_rowIsometry_coextension_half_finTwo_witness`,
  `OperatorDilation.not_isColumnContraction_one_finTwo_witness`,
  `OperatorDilation.not_exists_rowIsometry_coextension_one_finTwo_witness`.

## References

* James Tian, *Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$*, arXiv:2510.10935
  (2025) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace OperatorDilation

universe u₁ u₂

/-! ### Section 1: Column Contractions and Column Operator -/

section ColumnContraction

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A finite family `B : ι → H →L[𝕜] H` is a **column contraction** if
`∑ i, (B i)† ∘L B i ≤ 1` in the Loewner order (equivalently, `B†` is a row contraction). -/
def IsColumnContraction [CompleteSpace H] {ι : Type*} [Fintype ι] (B : ι → H →L[𝕜] H) : Prop :=
  ∑ i, ((B i)†) ∘L B i ≤ 1

/-- Unfolds `OperatorDilation.IsColumnContraction`. -/
theorem isColumnContraction_def [CompleteSpace H] {ι : Type*} [Fintype ι]
    (B : ι → H →L[𝕜] H) : IsColumnContraction B = (∑ i, ((B i)†) ∘L B i ≤ 1) := by rfl

/-- Characterization of `OperatorDilation.IsColumnContraction`. -/
@[simp, grind =]
theorem isColumnContraction_iff [CompleteSpace H] {ι : Type*} [Fintype ι]
    (B : ι → H →L[𝕜] H) : IsColumnContraction B ↔ ∑ i, ((B i)†) ∘L B i ≤ 1 := by rfl

/-- The **column operator** `x ↦ (B i x)_{i ∈ ι}` from `H` into `PiLp 2 (fun _ : ι ↦ H)`. -/
noncomputable def columnOp {ι : Type*} (B : ι → H →L[𝕜] H) :
    H →L[𝕜] PiLp 2 (fun _ : ι ↦ H) where
  toFun x := WithLp.toLp 2 (fun i ↦ B i x)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (B i).continuous)

/-- Explicit formula for `columnOp B x`. -/
theorem columnOp_apply {ι : Type*} (B : ι → H →L[𝕜] H) (x : H) :
    columnOp B x = WithLp.toLp 2 (fun i ↦ B i x) := by rfl

/-- Coordinate formula for `columnOp B x i`. -/
@[simp]
theorem columnOp_apply_coord {ι : Type*} (B : ι → H →L[𝕜] H) (x : H) (i : ι) :
    columnOp B x i = B i x := by rfl

/-- The squared norm of `columnOp B x` is the sum of squared norms `∑ i, ‖B i x‖ ^ 2`. -/
theorem norm_sq_columnOp {ι : Type*} [Fintype ι] (B : ι → H →L[𝕜] H) (x : H) :
    ‖columnOp B x‖ ^ 2 = ∑ i, ‖B i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp

variable [CompleteSpace H]

/-- The Gram operator `(columnOp B)† ∘L columnOp B` equals `∑ i, (B i)† ∘L B i`. -/
@[simp]
theorem adjoint_columnOp_comp_columnOp {ι : Type*} [Fintype ι] (B : ι → H →L[𝕜] H) :
    ((columnOp B)†) ∘L columnOp B = ∑ i, ((B i)†) ∘L B i := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, PiLp.inner_apply, sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [columnOp_apply_coord, columnOp_apply_coord, comp_apply, adjoint_inner_left]

/-- Action of `(columnOp B)†` on a vector `v : PiLp 2 (fun _ : ι ↦ H)`. -/
theorem adjoint_columnOp_apply {ι : Type*} [Fintype ι] (B : ι → H →L[𝕜] H)
    (v : PiLp 2 (fun _ : ι ↦ H)) : ((columnOp B)†) v = ∑ i, ((B i)†) (v i) := by
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [columnOp_apply_coord, adjoint_inner_left]

/-- Action of `(columnOp B)†` on a single-coordinate vector `PiLp.single 2 i x`. -/
@[simp]
theorem adjoint_columnOp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → H →L[𝕜] H)
    (i : ι) (x : H) :
    ((columnOp B)†) (PiLp.single (β := fun _ : ι ↦ H) 2 i x) = ((B i)†) x := by
  rw [adjoint_columnOp_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hji; rw [PiLp.single_eq_of_ne 2 hji, map_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma le_one_iff_re_inner_le {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    T ≤ 1 ↔ ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
  rw [le_def, isPositive_def']
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨(IsSelfAdjoint.one (R := H →L[𝕜] H)).sub hT, fun x ↦ ?_⟩⟩
  · have hx := h x
    simp only [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] at hx
    linarith
  · simp only [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
    exact sub_nonneg.mpr (h x)

/-- A family `B` is a column contraction if and only if `‖columnOp B‖ ≤ 1`. -/
theorem isColumnContraction_iff_opNorm_le_one {ι : Type*} [Fintype ι] (B : ι → H →L[𝕜] H) :
    IsColumnContraction B ↔ ‖columnOp B‖ ≤ 1 := by
  rw [isColumnContraction_iff, ← adjoint_columnOp_comp_columnOp,
    le_one_iff_re_inner_le (isPositive_adjoint_comp_self (columnOp B)).isSelfAdjoint]
  have hnorm : ∀ x : H,
      RCLike.re ⟪(((columnOp B)†) ∘L columnOp B) x, x⟫_𝕜 = ‖columnOp B x‖ ^ 2 := fun x ↦ by
    rw [comp_apply, adjoint_inner_left, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  simp_rw [hnorm]
  constructor
  · intro h
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact h x
  · intro h x
    have hx := le_of_opNorm_le _ h x
    rw [one_mul] at hx
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx

/-- A family `B` is a column contraction if and only if `∑ i, ‖B i x‖ ^ 2 ≤ ‖x‖ ^ 2` for all
`x : H`. -/
theorem isColumnContraction_iff_sum_norm_sq_le {ι : Type*} [Fintype ι] (B : ι → H →L[𝕜] H) :
    IsColumnContraction B ↔ ∀ x : H, ∑ i, ‖B i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [isColumnContraction_iff_opNorm_le_one]
  simp_rw [← norm_sq_columnOp B]
  constructor
  · intro h x
    have hx := le_of_opNorm_le _ h x
    rw [one_mul] at hx
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx
  · intro h
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact h x

/-- Each member of a column contraction is a contraction: `‖B i‖ ≤ 1`. -/
theorem IsColumnContraction.opNorm_le_one {ι : Type*} [Fintype ι] {B : ι → H →L[𝕜] H}
    (hB : IsColumnContraction B) (i : ι) : ‖B i‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (Finset.single_le_sum (f := fun j ↦ ‖B j x‖ ^ 2) (fun j _ ↦ sq_nonneg _)
    (Finset.mem_univ i)).trans ((isColumnContraction_iff_sum_norm_sq_le B).mp hB x)

/-- For a column contraction `B`, the defect operator `1 - columnOp B ∘L (columnOp B)†` is
positive (nonnegative in the Loewner order). -/
theorem IsColumnContraction.one_sub_columnOp_comp_adjoint_nonneg {ι : Type*} [Fintype ι]
    {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B) :
    0 ≤ 1 - columnOp B ∘L (columnOp B)† := by
  have hnorm : ‖(columnOp B)†‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (isColumnContraction_iff_opNorm_le_one B).mp hB
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨(IsSelfAdjoint.one (R := PiLp 2 (fun _ : ι ↦ H) →L[𝕜]
      PiLp 2 (fun _ : ι ↦ H))).sub (isPositive_self_comp_adjoint (columnOp B)).isSelfAdjoint,
    fun v ↦ ?_⟩
  simp only [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, comp_apply, inner_sub_left,
    map_sub, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  rw [← adjoint_inner_right, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hv : ‖((columnOp B)†) v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using le_of_opNorm_le _ hnorm v
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv)

end ColumnContraction

/-! ### Section 2: Row Isometries with Orthogonal Ranges -/

section RowIsometry

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  [CompleteSpace K]

/-- A family `S : ι → K →L[𝕜] K` is a **row isometry** (with pairwise orthogonal ranges) if
each `S i` is an isometry and `(S i)† ∘L S j = 0` for all `i ≠ j`. -/
def IsRowIsometry {ι : Type*} (S : ι → K →L[𝕜] K) : Prop :=
  (∀ i, Isometry (S i)) ∧ ∀ i j, i ≠ j → ((S i)†) ∘L S j = 0

/-- Unfolds `OperatorDilation.IsRowIsometry`. -/
theorem isRowIsometry_def {ι : Type*} (S : ι → K →L[𝕜] K) :
    IsRowIsometry S = ((∀ i, Isometry (S i)) ∧ ∀ i j, i ≠ j → ((S i)†) ∘L S j = 0) := by rfl

/-- Characterization of `OperatorDilation.IsRowIsometry`. -/
@[simp, grind =]
theorem isRowIsometry_iff {ι : Type*} (S : ι → K →L[𝕜] K) :
    IsRowIsometry S ↔ (∀ i, Isometry (S i)) ∧ ∀ i j, i ≠ j → ((S i)†) ∘L S j = 0 := by rfl

/-- Characterization of a row isometry via the Cuntz-type relation
`(S i)† ∘L S j = if i = j then 1 else 0`. -/
theorem isRowIsometry_iff_adjoint_comp {ι : Type*} [DecidableEq ι] (S : ι → K →L[𝕜] K) :
    IsRowIsometry S ↔ ∀ i j, ((S i)†) ∘L S j = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    split_ifs with hij
    · subst hij
      exact (isometry_iff_adjoint_comp_self (S i)).mp (h.1 i)
    · exact h.2 i j hij
  · intro h
    refine ⟨fun i ↦ (isometry_iff_adjoint_comp_self (S i)).mpr ?_, fun i j hij ↦ ?_⟩
    · simpa only [↓reduceIte] using h i i
    · simpa only [hij, ↓reduceIte] using h i j

/-- Each component of a row isometry satisfies `(S i)† ∘L S i = 1`. -/
theorem IsRowIsometry.adjoint_comp_self {ι : Type*} {S : ι → K →L[𝕜] K}
    (hS : IsRowIsometry S) (i : ι) : ((S i)†) ∘L S i = 1 :=
  (isometry_iff_adjoint_comp_self (S i)).mp (hS.1 i)

/-- Distinct components of a row isometry satisfy `(S i)† ∘L S j = 0`. -/
theorem IsRowIsometry.adjoint_comp_ne {ι : Type*} {S : ι → K →L[𝕜] K}
    (hS : IsRowIsometry S) {i j : ι} (hij : i ≠ j) : ((S i)†) ∘L S j = 0 :=
  hS.2 i j hij

/-- Distinct components of a row isometry have pairwise orthogonal ranges. -/
theorem IsRowIsometry.inner_apply_ne {ι : Type*} {S : ι → K →L[𝕜] K}
    (hS : IsRowIsometry S) {i j : ι} (hij : i ≠ j) (x y : K) :
    ⟪S i x, S j y⟫_𝕜 = 0 := by
  rw [← adjoint_inner_right, ← comp_apply, hS.adjoint_comp_ne hij, zero_apply, inner_zero_right]

/-- Each component of a row isometry preserves inner products. -/
theorem IsRowIsometry.inner_apply_self {ι : Type*} {S : ι → K →L[𝕜] K}
    (hS : IsRowIsometry S) (i : ι) (x y : K) : ⟪S i x, S i y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [← adjoint_inner_right, ← comp_apply, hS.adjoint_comp_self i, one_apply_eq_self]

end RowIsometry

/-! ### Section 3: Word Operators on `FreeMonoid ι` -/

section WordOperators

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- The **word operator** `γ ↦ S_{γ₁} ⋯ S_{γₙ}` associated to a family `S : ι → K →L[𝕜] K`,
defined as the monoid homomorphism `FreeMonoid.lift S : FreeMonoid ι →* (K →L[𝕜] K)`. -/
noncomputable def wordOp {ι : Type*} (S : ι → K →L[𝕜] K) : FreeMonoid ι →* (K →L[𝕜] K) :=
  FreeMonoid.lift S

theorem wordOp_def {ι : Type*} (S : ι → K →L[𝕜] K) :
    wordOp S = FreeMonoid.lift S := by rfl

@[simp]
theorem wordOp_one {ι : Type*} (S : ι → K →L[𝕜] K) : wordOp S 1 = 1 :=
  map_one (wordOp S)

@[simp]
theorem wordOp_of {ι : Type*} (S : ι → K →L[𝕜] K) (i : ι) :
    wordOp S (FreeMonoid.of i) = S i := by
  rw [wordOp_def, FreeMonoid.lift_eval_of]

theorem wordOp_mul {ι : Type*} (S : ι → K →L[𝕜] K) (γ₁ γ₂ : FreeMonoid ι) :
    wordOp S (γ₁ * γ₂) = wordOp S γ₁ ∘L wordOp S γ₂ :=
  map_mul (wordOp S) γ₁ γ₂

theorem wordOp_mul_of {ι : Type*} (S : ι → K →L[𝕜] K) (γ : FreeMonoid ι) (i : ι) :
    wordOp S (γ * FreeMonoid.of i) = wordOp S γ ∘L S i := by
  rw [wordOp_mul, wordOp_of]

theorem wordOp_of_mul {ι : Type*} (S : ι → K →L[𝕜] K) (i : ι) (γ : FreeMonoid ι) :
    wordOp S (FreeMonoid.of i * γ) = S i ∘L wordOp S γ := by
  rw [wordOp_mul, wordOp_of]

/-- Word reversal on `FreeMonoid ι`, reversing the underlying list of letters. -/
def wordRev {ι : Type*} (γ : FreeMonoid ι) : FreeMonoid ι :=
  FreeMonoid.ofList γ.toList.reverse

@[simp]
theorem wordRev_one {ι : Type*} : wordRev (1 : FreeMonoid ι) = 1 := by rfl

@[simp]
theorem wordRev_of {ι : Type*} (i : ι) : wordRev (FreeMonoid.of i) = FreeMonoid.of i := by rfl

theorem wordRev_mul {ι : Type*} (γ₁ γ₂ : FreeMonoid ι) :
    wordRev (γ₁ * γ₂) = wordRev γ₂ * wordRev γ₁ := by
  ext1
  exact List.reverse_append

theorem wordRev_mul_of {ι : Type*} (γ : FreeMonoid ι) (i : ι) :
    wordRev (γ * FreeMonoid.of i) = FreeMonoid.of i * wordRev γ := by
  rw [wordRev_mul, wordRev_of]

theorem wordRev_of_mul {ι : Type*} (i : ι) (γ : FreeMonoid ι) :
    wordRev (FreeMonoid.of i * γ) = wordRev γ * FreeMonoid.of i := by
  rw [wordRev_mul, wordRev_of]

@[simp]
theorem wordRev_wordRev {ι : Type*} (γ : FreeMonoid ι) : wordRev (wordRev γ) = γ := by
  ext1
  exact List.reverse_reverse _

variable [CompleteSpace K]

/-- **Coextension intertwining on words**: if `(S i)† ∘L J = J ∘L B i` for every letter `i`,
then `(wordOp S γ)† ∘L J = J ∘L wordOp B (wordRev γ)` for every word `γ : FreeMonoid ι`. -/
theorem wordOp_reverse_adjoint {ι : Type*} {S : ι → K →L[𝕜] K} {B : ι → H →L[𝕜] H}
    {J : H →L[𝕜] K} (h : ∀ i, ((S i)†) ∘L J = J ∘L B i) (γ : FreeMonoid ι) :
    ((wordOp S γ)†) ∘L J = J ∘L wordOp B (wordRev γ) := by
  induction γ using FreeMonoid.inductionOn' with
  | one =>
    rw [wordOp_one, wordRev_one, wordOp_one, ← star_eq_adjoint, star_one]
    ext x
    simp
  | of_mul i γ ih =>
    rw [wordOp_of_mul, adjoint_comp, comp_assoc, h i, ← comp_assoc, ih, comp_assoc,
      ← wordOp_mul_of, ← wordRev_of_mul]

variable [CompleteSpace H]

/-- **Dilation identity on words**: if `J : H →ₗᵢ[𝕜] K` is a linear isometry satisfying the
coextension intertwining `(S i)† ∘L J = J ∘L B i` for all `i`, then for every word `γ`,
`J† ∘L wordOp S γ ∘L J = (wordOp B (wordRev γ))†`. -/
theorem adjoint_comp_wordOp_comp_of_isometry {ι : Type*} {S : ι → K →L[𝕜] K}
    {B : ι → H →L[𝕜] H} {J : H →ₗᵢ[𝕜] K}
    (h : ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B i)
    (γ : FreeMonoid ι) :
    J.toContinuousLinearMap† ∘L wordOp S γ ∘L J.toContinuousLinearMap =
      (wordOp B (wordRev γ))† := by
  have hadj : J.toContinuousLinearMap† ∘L wordOp S γ =
      ((wordOp B (wordRev γ))†) ∘L J.toContinuousLinearMap† := by
    have h1 := congrArg ContinuousLinearMap.adjoint (wordOp_reverse_adjoint h γ)
    simpa only [adjoint_comp, adjoint_adjoint] using h1
  rw [← comp_assoc, hadj, comp_assoc, J.adjoint_comp_self]
  ext x
  simp

end WordOperators

/-! ### Section 4: Explicit Frazho–Bunce–Popescu Isometric Dilation -/

section FrazhoBuncePopescu

/-- The Frazho–Bunce–Popescu dilation space
`H ⊕₂ ℓ²(FreeMonoid ι, PiLp 2 (fun _ : ι ↦ H))`. -/
noncomputable abbrev RowDilationSpace (ι H : Type*) [NormedAddCommGroup H] [Fintype ι] :=
  WithLp 2 (H × lp (fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2)

private noncomputable abbrev DilationSeq (ι H : Type*) [NormedAddCommGroup H] [Fintype ι] :=
  lp (fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2

section Embed

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]

/-- The canonical isometric embedding `x ↦ (x, 0)` of `H` into `RowDilationSpace ι H`. -/
noncomputable def rowDilationEmbed : H →ₗᵢ[𝕜] RowDilationSpace ι H where
  toFun x := WithLp.toLp 2 (x, (0 : DilationSeq ι H))
  map_add' x y := by apply WithLp.ofLp_injective 2; simp
  map_smul' c x := by apply WithLp.ofLp_injective 2; simp
  norm_map' x := WithLp.norm_toLp_fst 2 H (DilationSeq ι H) x

@[simp]
theorem rowDilationEmbed_apply (x : H) :
    rowDilationEmbed (𝕜 := 𝕜) (ι := ι) x =
      WithLp.toLp 2 (x, (0 : lp (fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2)) := by rfl

/-- The adjoint of `rowDilationEmbed` is projection onto the `H`-coordinate. -/
@[simp]
theorem adjoint_rowDilationEmbed_apply [CompleteSpace H] (u : RowDilationSpace ι H) :
    ((rowDilationEmbed (𝕜 := 𝕜) (ι := ι)).toContinuousLinearMap†) u = u.fst := by
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap, rowDilationEmbed_apply,
    WithLp.prod_inner_apply]
  simp only [inner_zero_right, add_zero]
  rfl

end Embed

section Shift

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]

private noncomputable def singleCoordCLM (i : ι) : H →L[𝕜] PiLp 2 (fun _ : ι ↦ H) where
  toFun x :=
    let _ := Classical.decEq ι
    PiLp.single (β := fun _ : ι ↦ H) 2 i x
  map_add' x y := by
    let _ := Classical.decEq ι
    exact PiLp.single_add 2 i
  map_smul' c x := by
    let _ := Classical.decEq ι
    ext j
    simp only [PiLp.smul_apply, PiLp.ofLp_single]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  cont := by
    let _ := Classical.decEq ι
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Pi.single_eq_same]; exact continuous_id
      · simp only [Pi.single_eq_of_ne h]; exact continuous_const)

omit [Fintype ι] in
private lemma singleCoordCLM_eq_single [DecidableEq ι] (i : ι) (x : H) :
    singleCoordCLM (𝕜 := 𝕜) i x = PiLp.single (β := fun _ : ι ↦ H) 2 i x := by
  ext j
  change (let _ := Classical.decEq ι; PiLp.single (β := fun _ : ι ↦ H) 2 i x j) =
    PiLp.single (β := fun _ : ι ↦ H) 2 i x j
  simp only [PiLp.ofLp_single, Pi.single_apply]
  split_ifs <;> rfl

private lemma inner_singleCoordCLM (i j : ι) (x y : H) :
    ⟪singleCoordCLM (𝕜 := 𝕜) i x, singleCoordCLM (𝕜 := 𝕜) j y⟫_𝕜 =
      @ite _ (i = j) (Classical.propDecidable _) ⟪x, y⟫_𝕜 0 := by
  classical
  rw [singleCoordCLM_eq_single, singleCoordCLM_eq_single, PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hij, Finset.sum_eq_zero]
    intro k _
    by_cases hki : k = i
    · subst hki; simp [Ne.symm hij]
    · simp [hki]

private lemma adjoint_columnOp_singleCoordCLM [CompleteSpace H] (B : ι → H →L[𝕜] H)
    (i : ι) (x : H) : ((columnOp B)†) (singleCoordCLM (𝕜 := 𝕜) i x) = ((B i)†) x := by
  classical
  rw [singleCoordCLM_eq_single, adjoint_columnOp_single]

private noncomputable def shiftWordFun (i : ι) (f : DilationSeq ι H) (w : FreeMonoid ι) :
    PiLp 2 (fun _ : ι ↦ H) :=
  let _ := Classical.decEq ι
  match w.toList with
  | [] => 0
  | k :: ts => if k = i then f (FreeMonoid.ofList ts) else 0

private lemma shiftWordFun_one (i : ι) (f : DilationSeq ι H) :
    shiftWordFun i f 1 = 0 := rfl

private lemma shiftWordFun_of_mul (i k : ι) (u : FreeMonoid ι) (f : DilationSeq ι H) :
    shiftWordFun i f (FreeMonoid.of k * u) =
      @ite _ (k = i) (Classical.propDecidable _) (f u) 0 := by
  change (let _ := Classical.decEq ι;
    if k = i then f (FreeMonoid.ofList u.toList) else 0) = _
  rw [FreeMonoid.ofList_toList]

private lemma shiftWordFun_hasSum_norm_sq (i : ι) (f : DilationSeq ι H) :
    HasSum (fun w : FreeMonoid ι ↦ ‖shiftWordFun i f w‖ ^ 2) (‖f‖ ^ 2) := by
  classical
  let φ : FreeMonoid ι → FreeMonoid ι := fun u ↦ FreeMonoid.of i * u
  have hφ : Function.Injective φ := fun _ _ h ↦ mul_left_cancel h
  let e : FreeMonoid ι ≃ Set.range φ := Equiv.ofInjective φ hφ
  have hsum : HasSum (fun u : FreeMonoid ι ↦ ‖f u‖ ^ 2) (‖f‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) f
  have hsub : HasSum (fun s : Set.range φ ↦ ‖shiftWordFun i f s‖ ^ 2) (‖f‖ ^ 2) := by
    rw [← e.hasSum_iff]
    refine hsum.congr_fun fun u ↦ ?_
    change ‖shiftWordFun i f (φ u)‖ ^ 2 = ‖f u‖ ^ 2
    rw [shiftWordFun_of_mul, ite_eq_left rfl]
  have hsupp : Function.support (fun w ↦ ‖shiftWordFun i f w‖ ^ 2) ⊆ Set.range φ := by
    intro w hw
    rcases hs : w.toList with _ | ⟨k, ts⟩
    · have hw1 : w = 1 := by ext1; exact hs
      simp [hw1, shiftWordFun_one] at hw
    · have hk : k = i := by
        by_contra hki
        have : shiftWordFun i f w = 0 := by
          have hw_eq : w = FreeMonoid.of k * FreeMonoid.ofList ts := by
            ext1; simpa using hs
          rw [hw_eq, shiftWordFun_of_mul, ite_eq_right hki]
        simp [this] at hw
      subst hk
      exact ⟨FreeMonoid.ofList ts, by ext1; exact hs.symm⟩
  exact (hasSum_subtype_iff_of_support_subset hsupp).mp hsub

private lemma shiftWordFun_memℓp (i : ι) (f : DilationSeq ι H) :
    Memℓp (shiftWordFun i f) 2 :=
  memℓp_gen (by simpa using (shiftWordFun_hasSum_norm_sq i f).summable)

private noncomputable def shiftWord (i : ι) : DilationSeq ι H →ₗᵢ[𝕜] DilationSeq ι H where
  toFun f := ⟨shiftWordFun i f, shiftWordFun_memℓp i f⟩
  map_add' f g := by
    ext w j
    change (shiftWordFun i (f + g) w) j = (shiftWordFun i f w + shiftWordFun i g w) j
    induction w using FreeMonoid.mulCasesOn with
    | one => simp [shiftWordFun_one]
    | of_mul k u =>
      simp only [shiftWordFun_of_mul, FunLike.coe_add, Pi.add_apply]
      split_ifs <;> simp
  map_smul' c f := by
    ext w j
    change (shiftWordFun i (c • f) w) j = (c • shiftWordFun i f w) j
    induction w using FreeMonoid.mulCasesOn with
    | one => simp [shiftWordFun_one]
    | of_mul k u =>
      simp only [shiftWordFun_of_mul, FunLike.coe_smul, Pi.smul_apply]
      split_ifs <;> simp
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hlhs : HasSum (fun w : FreeMonoid ι ↦ ‖shiftWordFun i f w‖ ^ 2)
        (‖(⟨shiftWordFun i f, shiftWordFun_memℓp i f⟩ : DilationSeq ι H)‖ ^ 2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num)
        (⟨shiftWordFun i f, shiftWordFun_memℓp i f⟩ : DilationSeq ι H)
    exact hlhs.unique (shiftWordFun_hasSum_norm_sq i f)

private lemma shiftWord_apply (i : ι) (f : DilationSeq ι H) (w : FreeMonoid ι) :
    shiftWord (𝕜 := 𝕜) i f w = shiftWordFun i f w := rfl

private lemma inner_shiftWord_ne {i j : ι} (hij : i ≠ j) (f g : DilationSeq ι H) :
    ⟪shiftWord (𝕜 := 𝕜) i f, shiftWord (𝕜 := 𝕜) j g⟫_𝕜 = 0 := by
  rw [lp.inner_eq_tsum]
  have hzero : ∀ w : FreeMonoid ι,
      ⟪shiftWord (𝕜 := 𝕜) i f w, shiftWord (𝕜 := 𝕜) j g w⟫_𝕜 = 0 := fun w ↦ by
    induction w using FreeMonoid.mulCasesOn with
    | one => simp [shiftWord_apply, shiftWordFun_one]
    | of_mul k u =>
      simp only [shiftWord_apply, shiftWordFun_of_mul]
      by_cases hki : k = i
      · subst hki; rw [ite_eq_left rfl, ite_eq_right hij, inner_zero_right]
      · rw [ite_eq_right hki, inner_zero_left]
  simp_rw [hzero, tsum_zero]

variable [CompleteSpace H]

/-- The explicit Frazho–Bunce–Popescu isometric shift operators on `RowDilationSpace ι H`
associated to a column contraction `B`. -/
noncomputable def rowDilationShift {B : ι → H →L[𝕜] H} (_hB : IsColumnContraction B) (i : ι) :
    RowDilationSpace ι H →L[𝕜] RowDilationSpace ι H :=
  let D := (1 - columnOp B ∘L (columnOp B)†).posSqrt
  let _ := Classical.decEq (FreeMonoid ι)
  let top : RowDilationSpace ι H →L[𝕜] H := ((B i)†) ∘L WithLp.fstL 2 𝕜 H (DilationSeq ι H)
  let bot1 : RowDilationSpace ι H →L[𝕜] DilationSeq ι H :=
    lp.singleContinuousLinearMap 𝕜 _ 2 (1 : FreeMonoid ι) ∘L
      D ∘L singleCoordCLM (𝕜 := 𝕜) i ∘L WithLp.fstL 2 𝕜 H (DilationSeq ι H)
  let bot2 : RowDilationSpace ι H →L[𝕜] DilationSeq ι H :=
    (shiftWord (𝕜 := 𝕜) i).toContinuousLinearMap ∘L WithLp.sndL 2 𝕜 H (DilationSeq ι H)
  (WithLp.prodContinuousLinearEquiv 2 𝕜 H (DilationSeq ι H)).symm.toContinuousLinearMap ∘L
    top.prod (bot1 + bot2)

private lemma rowDilationShift_apply_raw {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B)
    (i : ι) (u : RowDilationSpace ι H) :
    rowDilationShift hB i u =
      WithLp.toLp 2 (((B i)†) u.fst,
        (let _ := Classical.decEq (FreeMonoid ι)
        lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
          ((1 - columnOp B ∘L (columnOp B)†).posSqrt (singleCoordCLM (𝕜 := 𝕜) i u.fst))) +
          shiftWord (𝕜 := 𝕜) i u.snd) := by rfl

@[simp]
theorem rowDilationShift_apply_fst {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B) (i : ι)
    (u : RowDilationSpace ι H) :
    (rowDilationShift hB i u).fst = ((B i)†) u.fst := by
  rw [rowDilationShift_apply_raw, WithLp.toLp_fst]

theorem rowDilationShift_apply_snd_one [DecidableEq ι] {B : ι → H →L[𝕜] H}
    (hB : IsColumnContraction B) (i : ι) (u : RowDilationSpace ι H) :
    (rowDilationShift hB i u).snd 1 =
      (1 - columnOp B ∘L (columnOp B)†).posSqrt
        (PiLp.single (β := fun _ : ι ↦ H) 2 i u.fst) := by
  rw [rowDilationShift_apply_raw, WithLp.toLp_snd, FunLike.coe_add, Pi.add_apply, shiftWord_apply,
    shiftWordFun_one, add_zero, singleCoordCLM_eq_single]
  classical
  change (let _ := Classical.decEq (FreeMonoid ι);
    lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2
      (1 : FreeMonoid ι) _ 1) = _
  simp [lp.single_apply]

theorem rowDilationShift_apply_snd_of_mul {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B)
    (i k : ι) (w : FreeMonoid ι) (u : RowDilationSpace ι H) :
    (rowDilationShift hB i u).snd (FreeMonoid.of k * w) =
      @ite _ (k = i) (Classical.propDecidable _) (u.snd w) 0 := by
  rw [rowDilationShift_apply_raw, WithLp.toLp_snd, FunLike.coe_add, Pi.add_apply, shiftWord_apply,
    shiftWordFun_of_mul]
  have hne : FreeMonoid.of k * w ≠ 1 := by
    intro h
    have := congrArg (fun a : FreeMonoid ι ↦ a.toList.length) h
    simp at this
  have hzero : (let _ := Classical.decEq (FreeMonoid ι);
      lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
        ((1 - columnOp B ∘L (columnOp B)†).posSqrt (singleCoordCLM (𝕜 := 𝕜) i u.fst))
        (FreeMonoid.of k * w)) = 0 := by
    simp [lp.single_apply, hne]
  rw [hzero, zero_add]

private lemma inner_rowDilationShift {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B)
    (i j : ι) (u v : RowDilationSpace ι H) :
    ⟪rowDilationShift hB i u, rowDilationShift hB j v⟫_𝕜 =
      @ite _ (i = j) (Classical.propDecidable _) ⟪u, v⟫_𝕜 0 := by
  classical
  set D := (1 - columnOp B ∘L (columnOp B)†).posSqrt
  have hDpos : 0 ≤ 1 - columnOp B ∘L (columnOp B)† :=
    hB.one_sub_columnOp_comp_adjoint_nonneg
  have hDsq : D ∘L D = 1 - columnOp B ∘L (columnOp B)† := posSqrt_comp_posSqrt hDpos
  have hDadj : D† = D := adjoint_posSqrt _
  have hD_inner : ⟪D (singleCoordCLM (𝕜 := 𝕜) i u.fst),
      D (singleCoordCLM (𝕜 := 𝕜) j v.fst)⟫_𝕜 =
      (if i = j then ⟪u.fst, v.fst⟫_𝕜 else 0) - ⟪((B i)†) u.fst, ((B j)†) v.fst⟫_𝕜 := by
    rw [← adjoint_inner_left, hDadj, ← comp_apply, hDsq, sub_apply, one_apply_eq_self,
      comp_apply, inner_sub_left, inner_singleCoordCLM, ← adjoint_inner_right,
      adjoint_columnOp_singleCoordCLM, adjoint_columnOp_singleCoordCLM]
  have h1 : ∀ z, ⟪lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2
      (1 : FreeMonoid ι) z, shiftWord (𝕜 := 𝕜) j v.snd⟫_𝕜 = 0 :=
    fun z ↦ by rw [lp.inner_single_left, shiftWord_apply, shiftWordFun_one, inner_zero_right]
  have h2 : ∀ z, ⟪shiftWord (𝕜 := 𝕜) i u.snd,
      lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2
      (1 : FreeMonoid ι) z⟫_𝕜 = 0 :=
    fun z ↦ by rw [lp.inner_single_right, shiftWord_apply, shiftWordFun_one, inner_zero_left]
  rw [rowDilationShift_apply_raw, rowDilationShift_apply_raw, WithLp.prod_inner_apply]
  dsimp only [WithLp.ofLp_toLp]
  have hsnd : ⟪(let _ := Classical.decEq (FreeMonoid ι);
        lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
          (D (singleCoordCLM (𝕜 := 𝕜) i u.fst))) + shiftWord (𝕜 := 𝕜) i u.snd,
      (let _ := Classical.decEq (FreeMonoid ι);
        lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
          (D (singleCoordCLM (𝕜 := 𝕜) j v.fst))) + shiftWord (𝕜 := 𝕜) j v.snd⟫_𝕜 =
      ⟪D (singleCoordCLM (𝕜 := 𝕜) i u.fst), D (singleCoordCLM (𝕜 := 𝕜) j v.fst)⟫_𝕜 +
        ⟪shiftWord (𝕜 := 𝕜) i u.snd, shiftWord (𝕜 := 𝕜) j v.snd⟫_𝕜 := by
    have hs1 : (let _ := Classical.decEq (FreeMonoid ι);
        lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
          (D (singleCoordCLM (𝕜 := 𝕜) i u.fst))) =
        lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
          (D (singleCoordCLM (𝕜 := 𝕜) i u.fst)) := by
      ext w; simp only [lp.coeFn_single, Pi.single_apply]
    have hs2 : (let _ := Classical.decEq (FreeMonoid ι);
        lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
          (D (singleCoordCLM (𝕜 := 𝕜) j v.fst))) =
        lp.single (E := fun _ : FreeMonoid ι ↦ PiLp 2 (fun _ : ι ↦ H)) 2 (1 : FreeMonoid ι)
          (D (singleCoordCLM (𝕜 := 𝕜) j v.fst)) := by
      ext w; simp only [lp.coeFn_single, Pi.single_apply]
    rw [hs1, hs2, inner_add_left, inner_add_right, inner_add_right, h1, h2, lp.inner_single_left,
      lp.single_apply_self, add_zero, zero_add]
  rw [hsnd, hD_inner]
  by_cases hij : i = j
  · subst hij
    have hsw : ⟪shiftWord (𝕜 := 𝕜) i u.snd, shiftWord (𝕜 := 𝕜) i v.snd⟫_𝕜 =
        ⟪u.snd, v.snd⟫_𝕜 :=
      (shiftWord (𝕜 := 𝕜) i).inner_map_map u.snd v.snd
    rw [ite_eq_left rfl, ite_eq_left rfl, hsw, WithLp.prod_inner_apply]
    change ⟪((B i)†) u.fst, ((B i)†) v.fst⟫_𝕜 +
        (⟪u.fst, v.fst⟫_𝕜 - ⟪((B i)†) u.fst, ((B i)†) v.fst⟫_𝕜 + ⟪u.snd, v.snd⟫_𝕜) =
      ⟪u.fst, v.fst⟫_𝕜 + ⟪u.snd, v.snd⟫_𝕜
    ring
  · rw [ite_eq_right hij, ite_eq_right hij, inner_shiftWord_ne hij]
    ring

/-- The Frazho–Bunce–Popescu shift tuple `rowDilationShift hB` is a row isometry. -/
theorem isRowIsometry_rowDilationShift {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B) :
    IsRowIsometry (rowDilationShift hB) := by
  classical
  refine (isRowIsometry_iff_adjoint_comp (rowDilationShift hB)).mpr fun i j ↦ ?_
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left 𝕜 fun u ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_rowDilationShift]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- Coextension intertwining:
`(rowDilationShift hB i)† ∘L rowDilationEmbed = rowDilationEmbed ∘L B i` for every `i : ι`. -/
theorem rowDilationShift_adjoint_comp_embed {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B)
    (i : ι) :
    ((rowDilationShift hB i)†) ∘L
        (rowDilationEmbed (𝕜 := 𝕜) (ι := ι)).toContinuousLinearMap =
      (rowDilationEmbed (𝕜 := 𝕜) (ι := ι)).toContinuousLinearMap ∘L B i := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun u ↦ ?_
  rw [comp_apply, adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    rowDilationEmbed_apply, rowDilationShift_apply_raw, WithLp.prod_inner_apply]
  dsimp only [WithLp.ofLp_toLp]
  rw [inner_zero_left, add_zero, adjoint_inner_right, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, rowDilationEmbed_apply, WithLp.prod_inner_apply]
  dsimp only [WithLp.ofLp_toLp]
  rw [inner_zero_left, add_zero]
  rfl

end Shift

end FrazhoBuncePopescu

section FrazhoBuncePopescuTheorem

/-- **Frazho–Bunce–Popescu isometric dilation theorem**: every column contraction
`B : ι → H →L[𝕜] H` on a Hilbert space `H` over `RCLike 𝕜` admits a Hilbert space `K`, an
isometric embedding `J : H →ₗᵢ[𝕜] K`, and a row isometry `S : ι → K →L[𝕜] K` coextending `B`,
i.e. `(S i)† ∘L J = J ∘L B i` for all `i : ι` (equivalently
`J† ∘L wordOp S γ ∘L J = (wordOp B (wordRev γ))†` for all words `γ : FreeMonoid ι`). -/
theorem frazhoBuncePopescu_dilation {𝕜 : Type*} {H : Type u₁} {ι : Type u₂}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [Fintype ι] {B : ι → H →L[𝕜] H} (hB : IsColumnContraction B) :
    ∃ (K : Type (max u₁ u₂)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K)
      (_ : CompleteSpace K) (S : ι → K →L[𝕜] K) (J : H →ₗᵢ[𝕜] K),
      IsRowIsometry S ∧
      ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B i :=
  ⟨RowDilationSpace ι H, inferInstance, inferInstance, inferInstance,
    rowDilationShift hB, rowDilationEmbed, isRowIsometry_rowDilationShift hB,
    rowDilationShift_adjoint_comp_embed hB⟩

end FrazhoBuncePopescuTheorem

section Necessity

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Fintype ι]

/-- **Necessity of the column contraction condition**: if a finite family `B : ι → H →L[𝕜] H`
admits a row-isometric coextension `(S, J)`, then `B` must be a column contraction. -/
theorem isColumnContraction_of_isRowIsometry_coextension {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {B : ι → H →L[𝕜] H} {S : ι → K →L[𝕜] K} {J : H →ₗᵢ[𝕜] K}
    (hS : IsRowIsometry S)
    (hco : ∀ i, ((S i)†) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L B i) :
    IsColumnContraction B := by
  rw [isColumnContraction_iff_sum_norm_sq_le]
  intro x
  let y : K := J x
  let w : K := ∑ i, S i (((S i)†) y)
  have hinner_yw : ⟪y, w⟫_𝕜 = ∑ i, ⟪((S i)†) y, ((S i)†) y⟫_𝕜 := by
    dsimp only [w]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (adjoint_inner_left (S i) (((S i)†) y) y).symm
  have hinner_ww : ⟪w, w⟫_𝕜 = ∑ i, ⟪((S i)†) y, ((S i)†) y⟫_𝕜 := by
    dsimp only [w]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact hS.inner_apply_self i (((S i)†) y) (((S i)†) y)
    · intro j _ hji
      exact hS.inner_apply_ne (Ne.symm hji) (((S i)†) y) (((S j)†) y)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hre_yw : RCLike.re ⟪y, w⟫_𝕜 = ∑ i, ‖((S i)†) y‖ ^ 2 := by
    rw [hinner_yw, map_sum]
    simp_rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hnorm_w : ‖w‖ ^ 2 = ∑ i, ‖((S i)†) y‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), hinner_ww, map_sum]
    simp_rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hnorm_sub : ‖y - w‖ ^ 2 = ‖y‖ ^ 2 - ∑ i, ‖((S i)†) y‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hre_yw, hnorm_w]
    ring
  have hsum_adj : ∑ i, ‖((S i)†) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    linarith [sq_nonneg ‖y - w‖]
  have hBx : ∀ i, ‖B i x‖ = ‖((S i)†) y‖ := fun i ↦ by
    have h1 : ((S i)†) y = J (B i x) := by
      simpa only [y, comp_apply, LinearIsometry.coe_toContinuousLinearMap] using congr($(hco i) x)
    rw [h1, J.norm_map]
  have hJx : ‖y‖ = ‖x‖ := J.norm_map x
  simp_rw [hBx]
  rwa [hJx] at hsum_adj

end Necessity

/-! ### Section 5: Concrete Witness and Sharpness Counterexample -/

section Witnesses

/-- Concrete `Fin 2` column contraction on `ℂ`: `B 0 = (1/2) • 1`, `B 1 = (1/2) • 1`. -/
theorem isColumnContraction_half_finTwo_witness :
    IsColumnContraction (fun _ : Fin 2 ↦ ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ))) := by
  rw [isColumnContraction_iff_sum_norm_sq_le]
  intro x
  rw [Fin.sum_univ_two]
  simp only [smul_apply, one_apply_eq_self, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  nlinarith [sq_nonneg ‖x‖]

/-- The concrete `Fin 2` column contraction `(1/2) • 1` on `ℂ` admits a row-isometric coextension
on `RowDilationSpace (Fin 2) ℂ`. -/
theorem exists_rowIsometry_coextension_half_finTwo_witness :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : Fin 2 → K →L[ℂ] K) (J : ℂ →ₗᵢ[ℂ] K),
      IsRowIsometry S ∧
      ∀ i, ((S i)†) ∘L J.toContinuousLinearMap =
        J.toContinuousLinearMap ∘L ((1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) :=
  frazhoBuncePopescu_dilation isColumnContraction_half_finTwo_witness

/-- Sharpness counterexample: `B 0 = 1, B 1 = 1` on `ℂ` is not a column contraction. -/
theorem not_isColumnContraction_one_finTwo_witness :
    ¬ IsColumnContraction (fun _ : Fin 2 ↦ (1 : ℂ →L[ℂ] ℂ)) := by
  rw [isColumnContraction_iff_sum_norm_sq_le]
  intro h
  have h1 := h (1 : ℂ)
  simp only [Fin.sum_univ_two, one_apply_eq_self, norm_one, one_pow] at h1
  norm_num at h1

/-- Sharpness counterexample: `B 0 = 1, B 1 = 1` on `ℂ` admits no row-isometric coextension in
any Hilbert space `K`. -/
theorem not_exists_rowIsometry_coextension_one_finTwo_witness :
    ¬ ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : Fin 2 → K →L[ℂ] K) (J : ℂ →ₗᵢ[ℂ] K),
      IsRowIsometry S ∧
      ∀ i, ((S i)†) ∘L J.toContinuousLinearMap =
        J.toContinuousLinearMap ∘L (1 : ℂ →L[ℂ] ℂ) := by
  rintro ⟨K, _, _, _, S, J, hS, hco⟩
  exact not_isColumnContraction_one_finTwo_witness
    (isColumnContraction_of_isRowIsometry_coextension hS hco)

end Witnesses

end OperatorDilation
