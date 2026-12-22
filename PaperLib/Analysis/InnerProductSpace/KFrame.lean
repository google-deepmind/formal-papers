module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Finite K-Frames, Duality, Trace Laws, and Schur--Horn Existence

Finite-indexed `K`-frames, tight and Parseval `K`-frames, `K`-duals and `K`-dual pairs for a
bounded linear operator `K : E →L[𝕜] E` over `𝕜` (`[RCLike 𝕜]`), permutation and unitary
invariance, frame-operator and closed-range Moore--Penrose canonical-dual theory, Douglas
factorization existence and range-inclusion characterization, affine biorthogonal parameterization
and biorthogonality trace identities, finite-dimensional trace laws and rank/trace bounds,
Schur--Horn uniform self-dual `K`-dual pair existence, and concrete witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Predicates and basic bounds: `KFrame.HasBounds`, `KFrame.IsFrame`, `KFrame.IsTight`,
  `KFrame.IsParseval`, `KFrame.IsDual`, `KFrame.IsDualPair`, with `_def`/`_iff` characterizations,
  projection lemmas, `K = 1` bridges (`hasBounds_one_iff_finiteFrame`,
  `isFrame_one_iff_finiteFrame`, `isTight_one_iff_finiteFrame`,
  `isParseval_one_iff_finiteFrame`), `isDual_adjoint_iff`, `isDualPair_iff_isDual`,
  `isDualPair_iff_symm`, `IsDual.isFrame`, and `IsDual.isFrame_dual`.
* Invariance: `hasBounds_comp_equiv_iff`, `isFrame_comp_equiv_iff`,
  `isTight_comp_equiv_iff`, `isParseval_comp_equiv_iff`, `isDual_comp_equiv_iff`,
  `isDualPair_comp_equiv_iff`, unitary conjugation (`*_conj_unitary_iff`), and commuting unitary
  invariance (`*_comp_unitary_iff`).
* Frame operator, canonical dual, and Douglas existence: `hasBounds_iff_loewner`,
  `isTight_iff_frameOp_eq`, `isParseval_iff_frameOp_eq`, `IsTight.mem_range`,
  `IsParseval.mem_range`, `canonicalDual`, `canonicalDual_def`, `canonicalDual_apply`,
  `IsParseval.isDual_canonicalDual`, `IsParseval.isDualPair_canonicalDual`,
  `IsTight.isDual_smul_canonicalDual`, `IsFrame.exists_isDual`, `isFrame_iff_exists_isDual`, and
  `isFrame_iff_range_le_span`.
* Affine parameterization and biorthogonality trace identity:
  `isDual_iff_sub_inner_smul_eq_zero`, `isDual_iff_sub_eq_zero`,
  `isDual_iff_exists_biorthogonal_add`, `sum_inner_apply_eq_zero_of_sum_inner_smul_eq_zero`,
  `sum_apply_inner_eq_zero_of_sum_inner_smul_eq_zero`, and
  `sum_inner_apply_eq_zero_of_sum_inner_smul_flip_eq_zero`.
* Trace laws and rank bounds: `IsDual.sum_rankOne_eq`, `IsDual.sum_inner_eq_trace`,
  `IsDual.sum_inner_flip_eq_trace_adjoint`, `IsDual.sum_inner_mul_inner_eq_trace_sq`,
  `IsDual.sum_inner_mul_inner_flip_eq_trace_adjoint_sq`, `IsDual.finrank_range_le_card`,
  `IsFrame.finrank_range_le_card`, `not_exists_isDual_of_card_lt_finrank_range`, and
  `IsDual.re_trace_sq_le_card_mul_re_trace_comp_self`.
* Schur--Horn existence: `exists_uniform_isDualPair_self`.
* Witnesses on `EuclideanSpace ℝ (Fin 2)`: `rankOneProjFinTwo`, `diagTwoOneFinTwo`,
  `dupUnitFirstFinTwo`, `altDualDupFinTwo`, `uniformTwoOneFinThree`,
  `isParseval_dupUnitFirstFinTwo`, `canonicalDual_dupUnitFirstFinTwo`, `isDual_altDualDupFinTwo`,
  `altDualDupFinTwo_ne_canonicalDual`, `isFrame_stdFrame_rankOneProjFinTwo`,
  `stdFrame_one_not_mem_range`, `isDualPair_uniformTwoOneFinThree`,
  `frameOp_uniformTwoOneFinThree`, `norm_sq_uniformTwoOneFinThree`, `not_isFrame_zeroFinTwo`,
  `not_exists_isDual_finOne_id`.

## References

* Shankhadeep Mondal, Deguang Han, R. N. Mohapatra, *Optimal K dual frames and pairs in the
  presence of erasures*, arXiv:2508.01964 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace KFrame

/-! ### K-Frame Predicates and Dual Pairs -/

section DualPredicate

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `G : ι → E` is a `K`-dual (synthesis-dual) of `F : ι → E` for
`K : E →L[𝕜] E` if `∑ i, ⟪G i, x⟫_𝕜 • F i = K x` for every `x : E`. -/
def IsDual (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  ∀ x : E, ∑ i, ⟪G i, x⟫_𝕜 • F i = K x

variable (𝕜) in
/-- Definitional equation for `KFrame.IsDual`. -/
theorem isDual_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsDual 𝕜 K F G = (∀ x : E, ∑ i, ⟪G i, x⟫_𝕜 • F i = K x) := rfl

/-- Characterization of `KFrame.IsDual`. -/
@[simp, grind =]
theorem isDual_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsDual 𝕜 K F G ↔ ∀ x : E, ∑ i, ⟪G i, x⟫_𝕜 • F i = K x := Iff.rfl

end DualPredicate

section Predicates

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

variable (𝕜) in
/-- A finite family `F : ι → E` has `K`-frame bounds `(A, B)` over `𝕜` if `0 < A ≤ B` and
`A * ‖K.adjoint x‖ ^ 2 ≤ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2` for every `x : E`. -/
def HasBounds (K : E →L[𝕜] E) (A B : ℝ) (F : ι → E) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : E,
    A * ‖K.adjoint x‖ ^ 2 ≤ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ∧ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `KFrame.HasBounds`. -/
theorem hasBounds_def (K : E →L[𝕜] E) (A B : ℝ) (F : ι → E) :
    HasBounds 𝕜 K A B F = (0 < A ∧ A ≤ B ∧ ∀ x : E,
      A * ‖K.adjoint x‖ ^ 2 ≤ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ∧ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2) :=
  rfl

/-- Characterization of `KFrame.HasBounds`. -/
@[simp, grind =]
theorem hasBounds_iff {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E} :
    HasBounds 𝕜 K A B F ↔ 0 < A ∧ A ≤ B ∧ ∀ x : E,
      A * ‖K.adjoint x‖ ^ 2 ≤ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ∧ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 :=
  Iff.rfl

/-- Strict positivity of the lower `K`-frame bound. -/
theorem HasBounds.pos_lower {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E} (h : HasBounds 𝕜 K A B F) :
    0 < A := h.1

/-- Ordering `A ≤ B` between the lower and upper `K`-frame bounds. -/
theorem HasBounds.lower_le_upper {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E}
    (h : HasBounds 𝕜 K A B F) : A ≤ B := h.2.1

/-- Strict positivity of the upper `K`-frame bound. -/
theorem HasBounds.pos_upper {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E} (h : HasBounds 𝕜 K A B F) :
    0 < B := h.1.trans_le h.2.1

/-- Lower `K`-frame inequality `A * ‖K.adjoint x‖ ^ 2 ≤ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2`. -/
theorem HasBounds.lower_bound {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E} (h : HasBounds 𝕜 K A B F)
    (x : E) : A * ‖K.adjoint x‖ ^ 2 ≤ ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 := (h.2.2 x).1

/-- Upper Bessel inequality `∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2`. -/
theorem HasBounds.upper_bound {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E} (h : HasBounds 𝕜 K A B F)
    (x : E) : ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := (h.2.2 x).2

/-- Monotonicity of `K`-frame bounds under widening `[A, B] ⊆ [A', B']` with `0 < A'`. -/
theorem HasBounds.mono {K : E →L[𝕜] E} {A B A' B' : ℝ} {F : ι → E} (h : HasBounds 𝕜 K A B F)
    (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') : HasBounds 𝕜 K A' B' F :=
  ⟨hA', hAA'.trans (h.lower_le_upper.trans hBB'), fun x ↦
    ⟨(mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖K.adjoint x‖)).trans (h.lower_bound x),
      (h.upper_bound x).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))⟩⟩

/-- For `K = 1`, `K`-frame bounds `(A, B)` coincide with ordinary `FiniteFrame.HasBounds`. -/
theorem hasBounds_one_iff_finiteFrame {A B : ℝ} {F : ι → E} :
    HasBounds 𝕜 (1 : E →L[𝕜] E) A B F ↔ FiniteFrame.HasBounds 𝕜 A B F := by
  have h1 : (1 : E →L[𝕜] E).adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  simp only [hasBounds_iff, FiniteFrame.hasBounds_iff, h1, one_apply_eq_self]

variable (𝕜) in
/-- A finite family `F : ι → E` is a `K`-frame over `𝕜` if it admits some `K`-frame bounds
`(A, B)`. -/
def IsFrame (K : E →L[𝕜] E) (F : ι → E) : Prop := ∃ A B, HasBounds 𝕜 K A B F

variable (𝕜) in
/-- Definitional equation for `KFrame.IsFrame`. -/
theorem isFrame_def (K : E →L[𝕜] E) (F : ι → E) :
    IsFrame 𝕜 K F = (∃ A B, HasBounds 𝕜 K A B F) := rfl

/-- Characterization of `KFrame.IsFrame`. -/
@[simp, grind =]
theorem isFrame_iff {K : E →L[𝕜] E} {F : ι → E} :
    IsFrame 𝕜 K F ↔ ∃ A B, HasBounds 𝕜 K A B F := Iff.rfl

/-- Every family with `K`-frame bounds `(A, B)` is a `K`-frame. -/
theorem HasBounds.isFrame {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E} (h : HasBounds 𝕜 K A B F) :
    IsFrame 𝕜 K F := ⟨A, B, h⟩

/-- Every `K`-frame admits a positive Bessel upper bound `B > 0`. -/
theorem IsFrame.bessel_bound {K : E →L[𝕜] E} {F : ι → E} (h : IsFrame 𝕜 K F) :
    ∃ B > 0, ∀ x : E, ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨_, B, hAB⟩ := h
  exact ⟨B, hAB.pos_upper, hAB.upper_bound⟩

/-- For `K = 1`, being a `K`-frame coincides with being an ordinary `FiniteFrame.IsFrame`. -/
theorem isFrame_one_iff_finiteFrame {F : ι → E} :
    IsFrame 𝕜 (1 : E →L[𝕜] E) F ↔ FiniteFrame.IsFrame 𝕜 F := by
  simp only [isFrame_iff, FiniteFrame.isFrame_iff, hasBounds_one_iff_finiteFrame]

variable (𝕜) in
/-- A finite family `F : ι → E` is an `A`-tight `K`-frame over `𝕜` if `0 < A` and
`∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = A * ‖K.adjoint x‖ ^ 2` for every `x : E`. -/
def IsTight (K : E →L[𝕜] E) (A : ℝ) (F : ι → E) : Prop :=
  0 < A ∧ ∀ x : E, ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = A * ‖K.adjoint x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `KFrame.IsTight`. -/
theorem isTight_def (K : E →L[𝕜] E) (A : ℝ) (F : ι → E) :
    IsTight 𝕜 K A F = (0 < A ∧ ∀ x : E, ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = A * ‖K.adjoint x‖ ^ 2) := rfl

/-- Characterization of `KFrame.IsTight`. -/
@[simp, grind =]
theorem isTight_iff {K : E →L[𝕜] E} {A : ℝ} {F : ι → E} :
    IsTight 𝕜 K A F ↔ 0 < A ∧ ∀ x : E, ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = A * ‖K.adjoint x‖ ^ 2 :=
  Iff.rfl

/-- Strict positivity of the tightness constant of a tight `K`-frame. -/
theorem IsTight.pos {K : E →L[𝕜] E} {A : ℝ} {F : ι → E} (h : IsTight 𝕜 K A F) : 0 < A := h.1

/-- Quadratic identity `∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = A * ‖K.adjoint x‖ ^ 2` for an `A`-tight
`K`-frame. -/
theorem IsTight.sum_norm_inner_sq {K : E →L[𝕜] E} {A : ℝ} {F : ι → E} (h : IsTight 𝕜 K A F)
    (x : E) : ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = A * ‖K.adjoint x‖ ^ 2 := h.2 x

/-- An `A`-tight `K`-frame has `K`-frame bounds `(A, max A (A * ‖K.adjoint‖ ^ 2))`. -/
theorem IsTight.hasBounds {K : E →L[𝕜] E} {A : ℝ} {F : ι → E} (h : IsTight 𝕜 K A F) :
    HasBounds 𝕜 K A (max A (A * ‖K.adjoint‖ ^ 2)) F := by
  refine ⟨h.1, le_max_left _ _, fun x ↦ ⟨(h.2 x).ge, ?_⟩⟩
  rw [h.2 x]
  have hnorm : ‖K.adjoint x‖ ^ 2 ≤ ‖K.adjoint‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.adjoint.le_opNorm x) 2
  calc A * ‖K.adjoint x‖ ^ 2
      ≤ A * (‖K.adjoint‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm h.1.le
    _ = (A * ‖K.adjoint‖ ^ 2) * ‖x‖ ^ 2 := by ring
    _ ≤ max A (A * ‖K.adjoint‖ ^ 2) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖)

/-- Every `A`-tight `K`-frame is a `K`-frame. -/
theorem IsTight.isFrame {K : E →L[𝕜] E} {A : ℝ} {F : ι → E} (h : IsTight 𝕜 K A F) :
    IsFrame 𝕜 K F := h.hasBounds.isFrame

/-- For `K = 1`, being an `A`-tight `K`-frame coincides with `FiniteFrame.IsTight`. -/
theorem isTight_one_iff_finiteFrame {A : ℝ} {F : ι → E} :
    IsTight 𝕜 (1 : E →L[𝕜] E) A F ↔ FiniteFrame.IsTight 𝕜 A F := by
  have h1 : (1 : E →L[𝕜] E).adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  simp only [isTight_iff, FiniteFrame.isTight_iff, h1, one_apply_eq_self]

variable (𝕜) in
/-- A finite family `F : ι → E` is a Parseval `K`-frame over `𝕜` if
`∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = ‖K.adjoint x‖ ^ 2` for every `x : E`. -/
def IsParseval (K : E →L[𝕜] E) (F : ι → E) : Prop :=
  ∀ x : E, ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = ‖K.adjoint x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `KFrame.IsParseval`. -/
theorem isParseval_def (K : E →L[𝕜] E) (F : ι → E) :
    IsParseval 𝕜 K F = (∀ x : E, ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = ‖K.adjoint x‖ ^ 2) := rfl

/-- Characterization of `KFrame.IsParseval`. -/
@[simp, grind =]
theorem isParseval_iff {K : E →L[𝕜] E} {F : ι → E} :
    IsParseval 𝕜 K F ↔ ∀ x : E, ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 = ‖K.adjoint x‖ ^ 2 := Iff.rfl

/-- A family is a Parseval `K`-frame if and only if it is a `1`-tight `K`-frame. -/
theorem isParseval_iff_isTight_one {K : E →L[𝕜] E} {F : ι → E} :
    IsParseval 𝕜 K F ↔ IsTight 𝕜 K 1 F := by
  simp [isParseval_iff, isTight_iff]

/-- Every Parseval `K`-frame is `1`-tight. -/
theorem IsParseval.isTight {K : E →L[𝕜] E} {F : ι → E} (h : IsParseval 𝕜 K F) :
    IsTight 𝕜 K 1 F := isParseval_iff_isTight_one.mp h

/-- Every Parseval `K`-frame has `K`-frame bounds `(1, max 1 (‖K.adjoint‖ ^ 2))`. -/
theorem IsParseval.hasBounds {K : E →L[𝕜] E} {F : ι → E} (h : IsParseval 𝕜 K F) :
    HasBounds 𝕜 K 1 (max 1 (‖K.adjoint‖ ^ 2)) F := by
  simpa only [one_mul] using h.isTight.hasBounds

/-- Every Parseval `K`-frame is a `K`-frame. -/
theorem IsParseval.isFrame {K : E →L[𝕜] E} {F : ι → E} (h : IsParseval 𝕜 K F) :
    IsFrame 𝕜 K F := h.hasBounds.isFrame

/-- For `K = 1`, being a Parseval `K`-frame coincides with `FiniteFrame.IsParseval`. -/
theorem isParseval_one_iff_finiteFrame {F : ι → E} :
    IsParseval 𝕜 (1 : E →L[𝕜] E) F ↔ FiniteFrame.IsParseval 𝕜 F := by
  rw [isParseval_iff_isTight_one, isTight_one_iff_finiteFrame,
    FiniteFrame.isParseval_iff_isTight_one]

variable (𝕜) in
/-- A pair `(F, G)` of finite families is a `K`-dual pair if `G` is `K`-dual to `F` and `F` is
`K.adjoint`-dual to `G`. -/
def IsDualPair (K : E →L[𝕜] E) (F G : ι → E) : Prop :=
  IsDual 𝕜 K F G ∧ IsDual 𝕜 K.adjoint G F

variable (𝕜) in
/-- Definitional equation for `KFrame.IsDualPair`. -/
theorem isDualPair_def (K : E →L[𝕜] E) (F G : ι → E) :
    IsDualPair 𝕜 K F G = (IsDual 𝕜 K F G ∧ IsDual 𝕜 K.adjoint G F) := rfl

/-- Characterization of `KFrame.IsDualPair`. -/
@[simp, grind =]
theorem isDualPair_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsDualPair 𝕜 K F G ↔ IsDual 𝕜 K F G ∧ IsDual 𝕜 K.adjoint G F := Iff.rfl

private lemma isDual_imp_adjoint {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    IsDual 𝕜 K.adjoint G F := by
  intro x
  refine ext_inner_right 𝕜 fun y ↦ ?_
  have hlhs : ⟪∑ i, ⟪F i, x⟫_𝕜 • G i, y⟫_𝕜 = ∑ i, ⟪G i, y⟫_𝕜 * ⟪x, F i⟫_𝕜 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_conj_symm, mul_comm]
  have hrhs : ⟪K.adjoint x, y⟫_𝕜 = ∑ i, ⟪G i, y⟫_𝕜 * ⟪x, F i⟫_𝕜 := by
    rw [K.adjoint_inner_left, ← h y, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
  exact hlhs.trans hrhs.symm

/-- Adjoint symmetry of `K`-duality: `IsDual 𝕜 K F G ↔ IsDual 𝕜 K.adjoint G F`. -/
theorem isDual_adjoint_iff {K : E →L[𝕜] E} {F G : ι → E} :
    IsDual 𝕜 K F G ↔ IsDual 𝕜 K.adjoint G F :=
  ⟨isDual_imp_adjoint, fun h ↦ by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using isDual_imp_adjoint h⟩

/-- If `G` is `K`-dual to `F`, then `F` is `K.adjoint`-dual to `G`. -/
theorem IsDual.adjoint {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    IsDual 𝕜 K.adjoint G F := isDual_adjoint_iff.mp h

/-- Every `K`-dual gives a `K`-dual pair. -/
theorem IsDual.isDualPair {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    IsDualPair 𝕜 K F G := ⟨h, h.adjoint⟩

/-- `IsDualPair 𝕜 K F G` is equivalent to `IsDual 𝕜 K F G` on a complete Hilbert space. -/
theorem isDualPair_iff_isDual {K : E →L[𝕜] E} {F G : ι → E} :
    IsDualPair 𝕜 K F G ↔ IsDual 𝕜 K F G := ⟨fun h ↦ h.1, IsDual.isDualPair⟩

/-- Symmetry of `K`-dual pairs: `IsDualPair 𝕜 K F G ↔ IsDualPair 𝕜 K.adjoint G F`. -/
theorem isDualPair_iff_symm {K : E →L[𝕜] E} {F G : ι → E} :
    IsDualPair 𝕜 K F G ↔ IsDualPair 𝕜 K.adjoint G F := by
  rw [isDualPair_iff_isDual, isDualPair_iff_isDual, isDual_adjoint_iff]

/-- Every family `F` admitting a `K`-dual `G` is a `K`-frame. -/
theorem IsDual.isFrame {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    IsFrame 𝕜 K F := by
  have hadj : IsDual 𝕜 K.adjoint G F := h.adjoint
  let M : ℝ := max 1 (∑ i, ‖G i‖ ^ 2)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : ℝ := M⁻¹
  let B : ℝ := max A (∑ i, ‖F i‖ ^ 2)
  refine ⟨A, B, inv_pos.mpr hMpos, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · have hcs : (∑ i, ‖⟪F i, x⟫_𝕜‖ * ‖G i‖) ^ 2 ≤
        (∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2) * (∑ i, ‖G i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖⟪F i, x⟫_𝕜‖) (fun i ↦ ‖G i‖)
    have htri : ‖K.adjoint x‖ ≤ ∑ i, ‖⟪F i, x⟫_𝕜‖ * ‖G i‖ := by
      rw [← hadj x]
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul]
    have hsq : ‖K.adjoint x‖ ^ 2 ≤ (∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2) * M := by
      calc ‖K.adjoint x‖ ^ 2
          ≤ (∑ i, ‖⟪F i, x⟫_𝕜‖ * ‖G i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2) * (∑ i, ‖G i‖ ^ 2) := hcs
        _ ≤ (∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2) * M :=
            mul_le_mul_of_nonneg_left (le_max_right _ _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc A * ‖K.adjoint x‖ ^ 2
        ≤ A * ((∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2) * M) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hMpos.le)
      _ = ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 := by
          rw [mul_comm (∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2) M, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
  · calc ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2
        ≤ ∑ i, (‖F i‖ * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (F i) x) 2
      _ = (∑ i, ‖F i‖ ^ 2) * ‖x‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ B * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖x‖)

/-- If `G` is `K`-dual to `F`, then `G` is a `K.adjoint`-frame. -/
theorem IsDual.isFrame_dual {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    IsFrame 𝕜 K.adjoint G := h.adjoint.isFrame

/-- The left family of a `K`-dual pair is a `K`-frame. -/
theorem IsDualPair.isFrame {K : E →L[𝕜] E} {F G : ι → E} (h : IsDualPair 𝕜 K F G) :
    IsFrame 𝕜 K F := h.1.isFrame

/-- The right family of a `K`-dual pair is a `K.adjoint`-frame. -/
theorem IsDualPair.isFrame_dual {K : E →L[𝕜] E} {F G : ι → E} (h : IsDualPair 𝕜 K F G) :
    IsFrame 𝕜 K.adjoint G := h.2.isFrame

end Predicates

/-! ### Permutation and Unitary Invariance -/

section Invariance

variable {𝕜 E ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [Fintype ι']

/-- `K`-duality is invariant under index reparametrization along an equivalence `σ : ι' ≃ ι`. -/
theorem isDual_comp_equiv_iff (σ : ι' ≃ ι) (K : E →L[𝕜] E) (F G : ι → E) :
    IsDual 𝕜 K (F ∘ σ) (G ∘ σ) ↔ IsDual 𝕜 K F G := by
  simp only [isDual_iff, Function.comp_apply]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← Equiv.sum_comp σ (fun i ↦ ⟪G i, x⟫_𝕜 • F i)]; exact h x
  · rw [Equiv.sum_comp σ (fun i ↦ ⟪G i, x⟫_𝕜 • F i)]; exact h x

section CompleteInvariance

variable [CompleteSpace E]

/-- `K`-frame bounds are invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem hasBounds_comp_equiv_iff (σ : ι' ≃ ι) (K : E →L[𝕜] E) (A B : ℝ) (F : ι → E) :
    HasBounds 𝕜 K A B (F ∘ σ) ↔ HasBounds 𝕜 K A B F := by
  simp only [hasBounds_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [Equiv.sum_comp σ (fun i ↦ ‖⟪F i, x⟫_𝕜‖ ^ 2)]

/-- Being a `K`-frame is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isFrame_comp_equiv_iff (σ : ι' ≃ ι) (K : E →L[𝕜] E) (F : ι → E) :
    IsFrame 𝕜 K (F ∘ σ) ↔ IsFrame 𝕜 K F := by
  simp only [isFrame_iff, hasBounds_comp_equiv_iff]

/-- Being an `A`-tight `K`-frame is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isTight_comp_equiv_iff (σ : ι' ≃ ι) (K : E →L[𝕜] E) (A : ℝ) (F : ι → E) :
    IsTight 𝕜 K A (F ∘ σ) ↔ IsTight 𝕜 K A F := by
  simp only [isTight_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [Equiv.sum_comp σ (fun i ↦ ‖⟪F i, x⟫_𝕜‖ ^ 2)]

/-- Being a Parseval `K`-frame is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isParseval_comp_equiv_iff (σ : ι' ≃ ι) (K : E →L[𝕜] E) (F : ι → E) :
    IsParseval 𝕜 K (F ∘ σ) ↔ IsParseval 𝕜 K F := by
  simp only [isParseval_iff_isTight_one, isTight_comp_equiv_iff]

/-- Being a `K`-dual pair is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isDualPair_comp_equiv_iff (σ : ι' ≃ ι) (K : E →L[𝕜] E) (F G : ι → E) :
    IsDualPair 𝕜 K (F ∘ σ) (G ∘ σ) ↔ IsDualPair 𝕜 K F G := by
  simp only [isDualPair_iff_isDual, isDual_comp_equiv_iff]

private lemma unitary_adjoint_comp_self (U : unitary (E →L[𝕜] E)) :
    (U : E →L[𝕜] E).adjoint ∘L (U : E →L[𝕜] E) = 1 :=
  Unitary.star_mul_self_of_mem U.property

private lemma unitary_self_comp_adjoint (U : unitary (E →L[𝕜] E)) :
    (U : E →L[𝕜] E) ∘L (U : E →L[𝕜] E).adjoint = 1 :=
  Unitary.mul_star_self_of_mem U.property

private lemma unitary_apply_adjoint (U : unitary (E →L[𝕜] E)) (y : E) :
    (U : E →L[𝕜] E) ((U : E →L[𝕜] E).adjoint y) = y := by
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
    DFunLike.congr_fun (unitary_self_comp_adjoint U) y

private lemma unitary_adjoint_apply (U : unitary (E →L[𝕜] E)) (x : E) :
    (U : E →L[𝕜] E).adjoint ((U : E →L[𝕜] E) x) = x := by
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
    DFunLike.congr_fun (unitary_adjoint_comp_self U) x

private lemma unitary_norm_adjoint (U : unitary (E →L[𝕜] E)) (y : E) :
    ‖(U : E →L[𝕜] E).adjoint y‖ = ‖y‖ := by
  have h := (Unitary.norm_map U ((U : E →L[𝕜] E).adjoint y)).symm
  rwa [unitary_apply_adjoint U y] at h

private lemma unitary_conj_eq_self_of_commute {U : unitary (E →L[𝕜] E)} {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) :
    (U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint = K := by
  calc (U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint
      = ((U : E →L[𝕜] E) * K) * (U : E →L[𝕜] E).adjoint := rfl
    _ = (K * (U : E →L[𝕜] E)) * (U : E →L[𝕜] E).adjoint := by rw [hcomm.eq]
    _ = K * ((U : E →L[𝕜] E) ∘L (U : E →L[𝕜] E).adjoint) := rfl
    _ = K := by rw [unitary_self_comp_adjoint U, mul_one]

private lemma unitary_adjoint_conj (U : unitary (E →L[𝕜] E)) (K : E →L[𝕜] E) :
    ((U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint).adjoint =
      (U : E →L[𝕜] E) ∘L K.adjoint ∘L (U : E →L[𝕜] E).adjoint := by
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Unitary conjugation invariance of `HasBounds`: `U ∘ F` has `(U K U†)`-frame bounds `(A, B)`
if and only if `F` has `K`-frame bounds `(A, B)`. -/
theorem hasBounds_conj_unitary_iff (U : unitary (E →L[𝕜] E)) (K : E →L[𝕜] E) (A B : ℝ)
    (F : ι → E) :
    HasBounds 𝕜 ((U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint) A B
        (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ HasBounds 𝕜 K A B F := by
  simp only [hasBounds_iff, unitary_adjoint_conj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h ((U : E →L[𝕜] E) x)
    have hsum : ∑ i, ‖⟪(U : E →L[𝕜] E) (F i), (U : E →L[𝕜] E) x⟫_𝕜‖ ^ 2 =
        ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Unitary.inner_map_map U (F i) x]
    have hk : ‖((U : E →L[𝕜] E) ∘L K.adjoint ∘L (U : E →L[𝕜] E).adjoint)
        ((U : E →L[𝕜] E) x)‖ = ‖K.adjoint x‖ := by
      simp only [ContinuousLinearMap.comp_apply, unitary_adjoint_apply U x, Unitary.norm_map U]
    rwa [hsum, hk, Unitary.norm_map U] at hx
  · have hy := h ((U : E →L[𝕜] E).adjoint y)
    have hsum : ∑ i, ‖⟪(U : E →L[𝕜] E) (F i), y⟫_𝕜‖ ^ 2 =
        ∑ i, ‖⟪F i, (U : E →L[𝕜] E).adjoint y⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.adjoint_inner_right]
    have hk : ‖((U : E →L[𝕜] E) ∘L K.adjoint ∘L (U : E →L[𝕜] E).adjoint) y‖ =
        ‖K.adjoint ((U : E →L[𝕜] E).adjoint y)‖ := by
      simp only [ContinuousLinearMap.comp_apply, Unitary.norm_map U]
    rw [unitary_norm_adjoint U y] at hy
    rwa [hsum, hk]

/-- Unitary conjugation invariance of `IsFrame`. -/
theorem isFrame_conj_unitary_iff (U : unitary (E →L[𝕜] E)) (K : E →L[𝕜] E) (F : ι → E) :
    IsFrame 𝕜 ((U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint)
        (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ IsFrame 𝕜 K F := by
  simp only [isFrame_iff, hasBounds_conj_unitary_iff]

/-- Unitary conjugation invariance of `IsTight`. -/
theorem isTight_conj_unitary_iff (U : unitary (E →L[𝕜] E)) (K : E →L[𝕜] E) (A : ℝ) (F : ι → E) :
    IsTight 𝕜 ((U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint) A
        (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ IsTight 𝕜 K A F := by
  simp only [isTight_iff, unitary_adjoint_conj]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h ((U : E →L[𝕜] E) x)
    have hsum : ∑ i, ‖⟪(U : E →L[𝕜] E) (F i), (U : E →L[𝕜] E) x⟫_𝕜‖ ^ 2 =
        ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Unitary.inner_map_map U (F i) x]
    have hk : ‖((U : E →L[𝕜] E) ∘L K.adjoint ∘L (U : E →L[𝕜] E).adjoint)
        ((U : E →L[𝕜] E) x)‖ = ‖K.adjoint x‖ := by
      simp only [ContinuousLinearMap.comp_apply, unitary_adjoint_apply U x, Unitary.norm_map U]
    rwa [hsum, hk] at hx
  · have hy := h ((U : E →L[𝕜] E).adjoint y)
    have hsum : ∑ i, ‖⟪(U : E →L[𝕜] E) (F i), y⟫_𝕜‖ ^ 2 =
        ∑ i, ‖⟪F i, (U : E →L[𝕜] E).adjoint y⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.adjoint_inner_right]
    have hk : ‖((U : E →L[𝕜] E) ∘L K.adjoint ∘L (U : E →L[𝕜] E).adjoint) y‖ =
        ‖K.adjoint ((U : E →L[𝕜] E).adjoint y)‖ := by
      simp only [ContinuousLinearMap.comp_apply, Unitary.norm_map U]
    rwa [hsum, hk]

/-- Unitary conjugation invariance of `IsParseval`. -/
theorem isParseval_conj_unitary_iff (U : unitary (E →L[𝕜] E)) (K : E →L[𝕜] E) (F : ι → E) :
    IsParseval 𝕜 ((U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint)
        (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ IsParseval 𝕜 K F := by
  simp only [isParseval_iff_isTight_one, isTight_conj_unitary_iff]

/-- Unitary conjugation invariance of `IsDual`. -/
theorem isDual_conj_unitary_iff (U : unitary (E →L[𝕜] E)) (K : E →L[𝕜] E) (F G : ι → E) :
    IsDual 𝕜 ((U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint)
        (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔
      IsDual 𝕜 K F G := by
  have hu_inj : Function.Injective (U : E →L[𝕜] E) := fun x₁ x₂ h ↦ by
    have h' := congrArg (U : E →L[𝕜] E).adjoint h
    simpa only [← ContinuousLinearMap.comp_apply, unitary_adjoint_comp_self U,
      one_apply_eq_self] using h'
  have hsum : ∀ y : E,
      ∑ i, ⟪(U : E →L[𝕜] E) (G i), y⟫_𝕜 • (U : E →L[𝕜] E) (F i) =
        (U : E →L[𝕜] E) (∑ i, ⟪G i, (U : E →L[𝕜] E).adjoint y⟫_𝕜 • F i) := fun y ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ContinuousLinearMap.adjoint_inner_right]
  simp only [isDual_iff, ContinuousLinearMap.comp_apply]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h ((U : E →L[𝕜] E) x)
    have hux : (U : E →L[𝕜] E).adjoint ((U : E →L[𝕜] E) x) = x := by
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (unitary_adjoint_comp_self U) x
    rw [hsum, hux] at hx
    exact hu_inj hx
  · rw [hsum]
    exact congrArg (U : E →L[𝕜] E) (h ((U : E →L[𝕜] E).adjoint y))

/-- Unitary conjugation invariance of `IsDualPair`. -/
theorem isDualPair_conj_unitary_iff (U : unitary (E →L[𝕜] E)) (K : E →L[𝕜] E) (F G : ι → E) :
    IsDualPair 𝕜 ((U : E →L[𝕜] E) ∘L K ∘L (U : E →L[𝕜] E).adjoint)
        (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔
      IsDualPair 𝕜 K F G := by
  simp only [isDualPair_iff_isDual, isDual_conj_unitary_iff]

/-- Any unitary `U` commuting with `K` preserves and reflects `K`-frame bounds. -/
theorem hasBounds_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (A B : ℝ) (F : ι → E) :
    HasBounds 𝕜 K A B (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ HasBounds 𝕜 K A B F := by
  conv_lhs => rw [← unitary_conj_eq_self_of_commute hcomm]
  exact hasBounds_conj_unitary_iff U K A B F

/-- Any unitary `U` commuting with `K` preserves and reflects `K`-frames. -/
theorem isFrame_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F : ι → E) :
    IsFrame 𝕜 K (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ IsFrame 𝕜 K F := by
  simp only [isFrame_iff, hasBounds_comp_unitary_iff U hcomm]

/-- Any unitary `U` commuting with `K` preserves and reflects `A`-tight `K`-frames. -/
theorem isTight_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (A : ℝ) (F : ι → E) :
    IsTight 𝕜 K A (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ IsTight 𝕜 K A F := by
  conv_lhs => rw [← unitary_conj_eq_self_of_commute hcomm]
  exact isTight_conj_unitary_iff U K A F

/-- Any unitary `U` commuting with `K` preserves and reflects Parseval `K`-frames. -/
theorem isParseval_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F : ι → E) :
    IsParseval 𝕜 K (fun i ↦ (U : E →L[𝕜] E) (F i)) ↔ IsParseval 𝕜 K F := by
  conv_lhs => rw [← unitary_conj_eq_self_of_commute hcomm]
  exact isParseval_conj_unitary_iff U K F

/-- Any unitary `U` commuting with `K` preserves and reflects `K`-duality. -/
theorem isDual_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    IsDual 𝕜 K (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔
      IsDual 𝕜 K F G := by
  conv_lhs => rw [← unitary_conj_eq_self_of_commute hcomm]
  exact isDual_conj_unitary_iff U K F G

/-- Any unitary `U` commuting with `K` preserves and reflects `K`-dual pairs. -/
theorem isDualPair_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    IsDualPair 𝕜 K (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔
      IsDualPair 𝕜 K F G := by
  conv_lhs => rw [← unitary_conj_eq_self_of_commute hcomm]
  exact isDualPair_conj_unitary_iff U K F G

end CompleteInvariance

end Invariance

/-! ### Frame Operator, Canonical Dual, and Douglas Existence -/

section CanonicalDualDef

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

variable (𝕜) in
/-- The canonical `K`-dual `i ↦ K.moorePenrose hK (F i)` of `F : ι → E` when `K.range` is closed.
-/
def canonicalDual {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E)) (F : ι → E) (i : ι) : E :=
  K.moorePenrose hK (F i)

variable (𝕜) in
/-- Definitional equation for `KFrame.canonicalDual`. -/
theorem canonicalDual_def {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E)) (F : ι → E) :
    canonicalDual 𝕜 hK F = fun i ↦ K.moorePenrose hK (F i) := rfl

/-- Pointwise formula for the canonical `K`-dual `canonicalDual 𝕜 hK F i`. -/
@[simp, grind =]
theorem canonicalDual_apply {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E)) (F : ι → E)
    (i : ι) : canonicalDual 𝕜 hK F i = K.moorePenrose hK (F i) := rfl

end CanonicalDualDef

section FrameOperatorAndCanonicalDual

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

private lemma re_inner_ofReal_smul_self_comp_adjoint (A : ℝ) (K : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪((A : 𝕜) • (K ∘L K.adjoint)) x, x⟫_𝕜 = A * ‖K.adjoint x‖ ^ 2 := by
  rw [smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
    ContinuousLinearMap.comp_apply, ← K.adjoint_inner_right, inner_self_eq_norm_sq]

omit [CompleteSpace E] in
private lemma re_inner_ofReal_smul_one (B : ℝ) (x : E) :
    RCLike.re ⟪((B : 𝕜) • (1 : E →L[𝕜] E)) x, x⟫_𝕜 = B * ‖x‖ ^ 2 := by
  rw [smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq]

private lemma isSelfAdjoint_ofReal_smul_self_comp_adjoint (A : ℝ) (K : E →L[𝕜] E) :
    IsSelfAdjoint ((A : 𝕜) • (K ∘L K.adjoint)) := by
  have hA : IsSelfAdjoint (A : 𝕜) := RCLike.conj_ofReal A
  exact hA.smul (ContinuousLinearMap.isPositive_self_comp_adjoint K).isSelfAdjoint

/-- Loewner-order characterization of `K`-frame bounds: `HasBounds 𝕜 K A B F` holds if and only
if `0 < A ≤ B` and `(A : 𝕜) • (K ∘L K.adjoint) ≤ FiniteFrame.frameOp 𝕜 F ≤ (B : 𝕜) • 1`. -/
theorem hasBounds_iff_loewner {K : E →L[𝕜] E} {A B : ℝ} {F : ι → E} :
    HasBounds 𝕜 K A B F ↔ 0 < A ∧ A ≤ B ∧
      (A : 𝕜) • (K ∘L K.adjoint) ≤ FiniteFrame.frameOp 𝕜 F ∧
        FiniteFrame.frameOp 𝕜 F ≤ (B : 𝕜) • (1 : E →L[𝕜] E) := by
  have h1 : IsSelfAdjoint (FiniteFrame.frameOp 𝕜 F - (A : 𝕜) • (K ∘L K.adjoint)) :=
    (FiniteFrame.isSelfAdjoint_frameOp F).sub (isSelfAdjoint_ofReal_smul_self_comp_adjoint A K)
  have hB : IsSelfAdjoint (B : 𝕜) := RCLike.conj_ofReal B
  have h2 : IsSelfAdjoint ((B : 𝕜) • (1 : E →L[𝕜] E) - FiniteFrame.frameOp 𝕜 F) :=
    (hB.smul ContinuousLinearMap.isPositive_one.isSelfAdjoint).sub
      (FiniteFrame.isSelfAdjoint_frameOp F)
  simp only [hasBounds_iff, ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def',
    h1, h2, true_and, ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left,
    map_sub, FiniteFrame.re_inner_frameOp_self, re_inner_ofReal_smul_self_comp_adjoint,
    re_inner_ofReal_smul_one, sub_nonneg, forall_and]

/-- Frame-operator characterization of `A`-tight `K`-frames:
`IsTight 𝕜 K A F ↔ 0 < A ∧ FiniteFrame.frameOp 𝕜 F = (A : 𝕜) • (K ∘L K.adjoint)`. -/
theorem isTight_iff_frameOp_eq {K : E →L[𝕜] E} {A : ℝ} {F : ι → E} :
    IsTight 𝕜 K A F ↔ 0 < A ∧ FiniteFrame.frameOp 𝕜 F = (A : 𝕜) • (K ∘L K.adjoint) := by
  rw [isTight_iff]
  refine and_congr_right fun _ ↦ ?_
  let T : E →L[𝕜] E := FiniteFrame.frameOp 𝕜 F - (A : 𝕜) • (K ∘L K.adjoint)
  have hTsym : (T : E →ₗ[𝕜] E).IsSymmetric :=
    (FiniteFrame.isSymmetric_frameOp F).sub
      ((isSelfAdjoint_ofReal_smul_self_comp_adjoint A K).isSymmetric)
  rw [← sub_eq_zero, ← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
    ← hTsym.inner_map_self_eq_zero]
  refine forall_congr' fun x ↦ ?_
  rw [← hTsym.coe_re_inner_apply_self x, RCLike.ofReal_eq_zero]
  simp only [T, ContinuousLinearMap.coe_coe, sub_apply, inner_sub_left, map_sub,
    FiniteFrame.re_inner_frameOp_self, re_inner_ofReal_smul_self_comp_adjoint, sub_eq_zero]

/-- Frame-operator characterization of Parseval `K`-frames:
`IsParseval 𝕜 K F ↔ FiniteFrame.frameOp 𝕜 F = K ∘L K.adjoint`. -/
theorem isParseval_iff_frameOp_eq {K : E →L[𝕜] E} {F : ι → E} :
    IsParseval 𝕜 K F ↔ FiniteFrame.frameOp 𝕜 F = K ∘L K.adjoint := by
  rw [isParseval_iff_isTight_one, isTight_iff_frameOp_eq, RCLike.ofReal_one, one_smul]
  exact and_iff_right zero_lt_one

/-- Every vector of an `A`-tight `K`-frame lies in `K.range` whenever `K.range` is closed. -/
theorem IsTight.mem_range {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E)) {A : ℝ}
    {F : ι → E} (hF : IsTight 𝕜 K A F) (i : ι) : F i ∈ K.range := by
  have hmem : F i ∈ (K.rangeᗮ)ᗮ := by
    intro y hy
    rw [K.orthogonal_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have hsum : ∑ j, ‖⟪F j, y⟫_𝕜‖ ^ 2 = 0 := by
      rw [hF.sum_norm_inner_sq y, hy, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i
      (Finset.mem_univ i)
    exact inner_eq_zero_symm.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj))
  rwa [K.range.orthogonal_orthogonal_eq_closure, hK.submodule_topologicalClosure_eq] at hmem

/-- Every vector of a Parseval `K`-frame lies in `K.range` whenever `K.range` is closed. -/
theorem IsParseval.mem_range {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E)) {F : ι → E}
    (hF : IsParseval 𝕜 K F) (i : ι) : F i ∈ K.range := hF.isTight.mem_range hK i

private lemma comp_adjoint_moorePenrose_adjoint {K : E →L[𝕜] E}
    (hK : IsClosed (K.range : Set E)) :
    K ∘L K.adjoint ∘L (K.moorePenrose hK).adjoint = K := by
  have hcomp : K ∘L K.moorePenrose hK ∘L K = K :=
    ContinuousLinearMap.coe_injective (K.isMoorePenroseInverse_moorePenrose hK).comp_comp_self
  have hadj : (K.moorePenrose hK ∘L K).adjoint = K.moorePenrose hK ∘L K := by
    rw [K.moorePenrose_comp_eq_starProjection_ker_orthogonal hK,
      (isSelfAdjoint_starProjection K.kerᗮ).adjoint_eq]
  rw [← ContinuousLinearMap.adjoint_comp, hadj]
  exact hcomp

/-- For any Parseval `K`-frame `F` with closed `K.range`, `canonicalDual 𝕜 hK F` is a `K`-dual of
`F`. -/
theorem IsParseval.isDual_canonicalDual {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E))
    {F : ι → E} (hF : IsParseval 𝕜 K F) :
    IsDual 𝕜 K F (canonicalDual 𝕜 hK F) := by
  intro x
  have hsum : ∑ i, ⟪canonicalDual 𝕜 hK F i, x⟫_𝕜 • F i =
      FiniteFrame.frameOp 𝕜 F ((K.moorePenrose hK).adjoint x) := by
    rw [FiniteFrame.frameOp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [canonicalDual_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [hsum, isParseval_iff_frameOp_eq.mp hF,
    ← ContinuousLinearMap.comp_apply (K ∘L K.adjoint) (K.moorePenrose hK).adjoint,
    ContinuousLinearMap.comp_assoc, comp_adjoint_moorePenrose_adjoint hK]

/-- For any Parseval `K`-frame `F` with closed `K.range`, `(F, canonicalDual 𝕜 hK F)` is a
`K`-dual pair. -/
theorem IsParseval.isDualPair_canonicalDual {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E))
    {F : ι → E} (hF : IsParseval 𝕜 K F) :
    IsDualPair 𝕜 K F (canonicalDual 𝕜 hK F) :=
  (hF.isDual_canonicalDual hK).isDualPair

/-- For any `A`-tight `K`-frame `F` with closed `K.range`, `i ↦ (A⁻¹ : 𝕜) • canonicalDual 𝕜 hK F i`
is a `K`-dual of `F`. -/
theorem IsTight.isDual_smul_canonicalDual {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E))
    {A : ℝ} {F : ι → E} (hF : IsTight 𝕜 K A F) :
    IsDual 𝕜 K F (fun i ↦ ((A⁻¹ : ℝ) : 𝕜) • canonicalDual 𝕜 hK F i) := by
  intro x
  have hsum : ∑ i, ⟪((A⁻¹ : ℝ) : 𝕜) • canonicalDual 𝕜 hK F i, x⟫_𝕜 • F i =
      ((A⁻¹ : ℝ) : 𝕜) • FiniteFrame.frameOp 𝕜 F ((K.moorePenrose hK).adjoint x) := by
    rw [FiniteFrame.frameOp_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_left, RCLike.conj_ofReal, smul_smul, canonicalDual_apply,
        ContinuousLinearMap.adjoint_inner_right]
  rw [hsum, (isTight_iff_frameOp_eq.mp hF).2, smul_apply, smul_smul, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ hF.pos.ne', RCLike.ofReal_one, one_smul,
    ← ContinuousLinearMap.comp_apply (K ∘L K.adjoint) (K.moorePenrose hK).adjoint,
    ContinuousLinearMap.comp_assoc, comp_adjoint_moorePenrose_adjoint hK]

variable (𝕜) in
omit [CompleteSpace E] in
private def synthesisCLM (F : ι → E) : EuclideanSpace 𝕜 ι →L[𝕜] E :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).smulRight (F i)

omit [CompleteSpace E] in
private lemma synthesisCLM_apply (F : ι → E) (a : EuclideanSpace 𝕜 ι) :
    synthesisCLM 𝕜 F a = ∑ i, a i • F i := by
  simp [synthesisCLM]

omit [CompleteSpace E] in
private lemma range_synthesisCLM (F : ι → E) :
    (synthesisCLM 𝕜 F).range = Submodule.span 𝕜 (Set.range F) := by
  have hto : (synthesisCLM 𝕜 F).toLinearMap = TauCeti.synthesisMap 𝕜 F := by
    ext a; simp [synthesisCLM_apply, TauCeti.synthesisMap_apply]
  change LinearMap.range (synthesisCLM 𝕜 F).toLinearMap = _
  rw [hto, TauCeti.range_synthesisMap]

private lemma adjoint_synthesisCLM_apply (F : ι → E) (x : E) (i : ι) :
    ((synthesisCLM 𝕜 F).adjoint x) i = ⟪F i, x⟫_𝕜 := by
  classical
  have h := EuclideanSpace.inner_single_left i (1 : 𝕜) ((synthesisCLM 𝕜 F).adjoint x)
  rw [map_one, one_mul, ContinuousLinearMap.adjoint_inner_right, synthesisCLM_apply] at h
  have hsingle : (∑ j : ι, (EuclideanSpace.single i (1 : 𝕜) : EuclideanSpace 𝕜 ι) j • F j) =
      F i := by
    simp [EuclideanSpace.single]
  rw [hsingle] at h
  exact h.symm

private lemma norm_adjoint_synthesisCLM_sq (F : ι → E) (x : E) :
    ‖(synthesisCLM 𝕜 F).adjoint x‖ ^ 2 = ∑ i, ‖⟪F i, x⟫_𝕜‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [adjoint_synthesisCLM_apply]

private lemma douglas_factor_of_isFrame {K : E →L[𝕜] E} {F : ι → E} (hF : IsFrame 𝕜 K F) :
    ∃ D : E →L[𝕜] EuclideanSpace 𝕜 ι, synthesisCLM 𝕜 F ∘L D = K := by
  obtain ⟨A, _, hAB⟩ := hF
  have hc : 0 ≤ Real.sqrt A⁻¹ := Real.sqrt_nonneg _
  have hmaj : ∀ z : E, ‖K.adjoint z‖ ≤ Real.sqrt A⁻¹ * ‖(synthesisCLM 𝕜 F).adjoint z‖ := by
    intro z
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hAB.pos_lower.le), norm_adjoint_synthesisCLM_sq]
    exact (le_inv_mul_iff₀ hAB.pos_lower).mpr (by simpa only [mul_comm] using hAB.lower_bound z)
  obtain ⟨D, hD, _⟩ :=
    ((ContinuousLinearMap.douglas_range_le_tfae K (synthesisCLM 𝕜 F) hc).out 1 3).mp hmaj
  exact ⟨D, hD⟩

private lemma isDual_of_synthesisCLM_comp [DecidableEq ι] {K : E →L[𝕜] E} {F : ι → E}
    {D : E →L[𝕜] EuclideanSpace 𝕜 ι} (hD : synthesisCLM 𝕜 F ∘L D = K) :
    IsDual 𝕜 K F (fun i ↦ D.adjoint (EuclideanSpace.single i (1 : 𝕜))) := by
  intro x
  have hinner : ∀ i : ι, ⟪D.adjoint (EuclideanSpace.single i (1 : 𝕜)), x⟫_𝕜 = D x i := fun i ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simpa only [map_one, one_mul] using EuclideanSpace.inner_single_left i (1 : 𝕜) (D x)
  simp_rw [hinner, ← synthesisCLM_apply F (D x), ← ContinuousLinearMap.comp_apply, hD]

/-- **Douglas existence of `K`-duals.** Every `K`-frame `F : ι → E` on a complete Hilbert space
admits at least one `K`-dual `G : ι → E`. -/
theorem IsFrame.exists_isDual {K : E →L[𝕜] E} {F : ι → E} (hF : IsFrame 𝕜 K F) :
    ∃ G : ι → E, IsDual 𝕜 K F G := by
  classical
  obtain ⟨D, hD⟩ := douglas_factor_of_isFrame hF
  exact ⟨_, isDual_of_synthesisCLM_comp hD⟩

/-- A finite family `F` is a `K`-frame if and only if it admits a `K`-dual `G`. -/
theorem isFrame_iff_exists_isDual {K : E →L[𝕜] E} {F : ι → E} :
    IsFrame 𝕜 K F ↔ ∃ G : ι → E, IsDual 𝕜 K F G :=
  ⟨IsFrame.exists_isDual, fun ⟨_, hG⟩ ↦ hG.isFrame⟩

/-- **Găvruţa's range-inclusion characterization.** A finite family `F : ι → E` is a `K`-frame
if and only if `K.range ≤ Submodule.span 𝕜 (Set.range F)`. -/
theorem isFrame_iff_range_le_span {K : E →L[𝕜] E} {F : ι → E} :
    IsFrame 𝕜 K F ↔ K.range ≤ Submodule.span 𝕜 (Set.range F) := by
  classical
  rw [← range_synthesisCLM F, ContinuousLinearMap.range_le_iff_exists_comp_eq]
  exact ⟨douglas_factor_of_isFrame, fun ⟨_, hD⟩ ↦ (isDual_of_synthesisCLM_comp hD).isFrame⟩

end FrameOperatorAndCanonicalDual

/-! ### Affine Parameterization and Biorthogonality Trace Identity -/

section AffineAndBiorthogonal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Given a `K`-dual `G₀` of `F`, `G` is `K`-dual to `F` if and only if
`∀ x, ∑ i, ⟪G i - G₀ i, x⟫_𝕜 • F i = 0`. -/
theorem isDual_iff_sub_inner_smul_eq_zero [Fintype ι] {K : E →L[𝕜] E} {F G G₀ : ι → E}
    (h₀ : IsDual 𝕜 K F G₀) :
    IsDual 𝕜 K F G ↔ ∀ x : E, ∑ i, ⟪G i - G₀ i, x⟫_𝕜 • F i = 0 := by
  simp only [isDual_iff]
  refine forall_congr' fun x ↦ ?_
  have hsub : ∑ i, ⟪G i - G₀ i, x⟫_𝕜 • F i =
      ∑ i, ⟪G i, x⟫_𝕜 • F i - ∑ i, ⟪G₀ i, x⟫_𝕜 • F i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_left, sub_smul]
  rw [hsub, h₀ x, sub_eq_zero]

section CompleteAffine

variable [CompleteSpace E] [Fintype ι]

/-- Given a `K`-dual `G₀` of `F`, `G` is `K`-dual to `F` if and only if
`∀ x, ∑ i, ⟪F i, x⟫_𝕜 • (G i - G₀ i) = 0`. -/
theorem isDual_iff_sub_eq_zero {K : E →L[𝕜] E} {F G G₀ : ι → E} (h₀ : IsDual 𝕜 K F G₀) :
    IsDual 𝕜 K F G ↔ ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • (G i - G₀ i) = 0 := by
  rw [isDual_iff_sub_inner_smul_eq_zero h₀]
  have h0 : ∀ U : ι → E,
      (∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0) ↔ ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0 := fun U ↦ by
    have hadj := isDual_adjoint_iff (𝕜 := 𝕜) (K := (0 : E →L[𝕜] E)) (F := F) (G := U)
    simpa only [isDual_iff, map_zero, zero_apply] using hadj
  exact h0 (fun i ↦ G i - G₀ i)

/-- **Affine parameterization of `K`-duals.** For a Parseval `K`-frame `F` with closed `K.range`,
`G` is `K`-dual to `F` if and only if `G = canonicalDual 𝕜 hK F + U` for some family `U`
satisfying `∀ x, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0`. -/
theorem isDual_iff_exists_biorthogonal_add {K : E →L[𝕜] E} (hK : IsClosed (K.range : Set E))
    {F G : ι → E} (hF : IsParseval 𝕜 K F) :
    IsDual 𝕜 K F G ↔ ∃ U : ι → E,
      (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0) ∧ ∀ i, G i = canonicalDual 𝕜 hK F i + U i := by
  rw [isDual_iff_sub_eq_zero (hF.isDual_canonicalDual hK)]
  refine ⟨fun h ↦ ⟨fun i ↦ G i - canonicalDual 𝕜 hK F i, h, fun i ↦ (add_sub_cancel _ _).symm⟩,
    fun ⟨U, hU, hG⟩ x ↦ ?_⟩
  have hUG : ∀ i, G i - canonicalDual 𝕜 hK F i = U i := fun i ↦ sub_eq_of_eq_add' (hG i)
  simp_rw [hUG]
  exact hU x

end CompleteAffine

section BiorthogonalTrace

variable [FiniteDimensional 𝕜 E]

/-- **Biorthogonality trace identity.** If `s : Finset ι` and `∀ x, ∑ i ∈ s, ⟪U i, x⟫_𝕜 • F i = 0`,
then `∑ i ∈ s, ⟪U i, L (F i)⟫_𝕜 = 0` for every bounded linear operator `L : E →L[𝕜] E`. -/
theorem sum_inner_apply_eq_zero_of_sum_inner_smul_eq_zero {s : Finset ι} {F U : ι → E}
    (hU : ∀ x : E, ∑ i ∈ s, ⟪U i, x⟫_𝕜 • F i = 0) (L : E →L[𝕜] E) :
    ∑ i ∈ s, ⟪U i, L (F i)⟫_𝕜 = 0 := by
  have hop : ∑ i ∈ s, InnerProductSpace.rankOne 𝕜 (F i) (U i) = (0 : E →L[𝕜] E) := by
    ext x
    simpa only [sum_apply, InnerProductSpace.rankOne_apply, zero_apply] using hU x
  have hcomp : ∑ i ∈ s, InnerProductSpace.rankOne 𝕜 (L (F i)) (U i) = (0 : E →L[𝕜] E) := by
    calc ∑ i ∈ s, InnerProductSpace.rankOne 𝕜 (L (F i)) (U i)
        = ∑ i ∈ s, L ∘L InnerProductSpace.rankOne 𝕜 (F i) (U i) :=
          Finset.sum_congr rfl fun i _ ↦ (InnerProductSpace.comp_rankOne (F i) (U i) L).symm
      _ = L ∘L ∑ i ∈ s, InnerProductSpace.rankOne 𝕜 (F i) (U i) := by
          rw [ContinuousLinearMap.comp_finsetSum]
      _ = 0 := by rw [hop, ContinuousLinearMap.comp_zero]
  have htr := congrArg (fun T : E →L[𝕜] E ↦ LinearMap.trace 𝕜 E T.toLinearMap) hcomp
  simpa only [ContinuousLinearMap.toLinearMap_sum, map_sum, InnerProductSpace.trace_rankOne,
    ContinuousLinearMap.toLinearMap_zero, map_zero] using htr

/-- **Conjugate biorthogonality trace identity.** If `∀ x, ∑ i ∈ s, ⟪U i, x⟫_𝕜 • F i = 0`, then
`∑ i ∈ s, ⟪L (F i), U i⟫_𝕜 = 0` for every `L : E →L[𝕜] E`. -/
theorem sum_apply_inner_eq_zero_of_sum_inner_smul_eq_zero {s : Finset ι} {F U : ι → E}
    (hU : ∀ x : E, ∑ i ∈ s, ⟪U i, x⟫_𝕜 • F i = 0) (L : E →L[𝕜] E) :
    ∑ i ∈ s, ⟪L (F i), U i⟫_𝕜 = 0 := by
  have h := congrArg (starRingEnd 𝕜)
    (sum_inner_apply_eq_zero_of_sum_inner_smul_eq_zero hU L)
  simpa only [map_sum, inner_conj_symm, map_zero] using h

/-- **Biorthogonality trace identity (flipped form).** If `∀ x, ∑ i ∈ s, ⟪F i, x⟫_𝕜 • U i = 0`,
then `∑ i ∈ s, ⟪U i, L (F i)⟫_𝕜 = 0` for every `L : E →L[𝕜] E`. -/
theorem sum_inner_apply_eq_zero_of_sum_inner_smul_flip_eq_zero {s : Finset ι} {F U : ι → E}
    (hU : ∀ x : E, ∑ i ∈ s, ⟪F i, x⟫_𝕜 • U i = 0) (L : E →L[𝕜] E) :
    ∑ i ∈ s, ⟪U i, L (F i)⟫_𝕜 = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have h := sum_apply_inner_eq_zero_of_sum_inner_smul_eq_zero hU L.adjoint
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ ↦ (ContinuousLinearMap.adjoint_inner_left L (F i) (U i)).symm

end BiorthogonalTrace

end AffineAndBiorthogonal

/-! ### Trace Laws and Rank Bounds -/

section TraceAndRankLaws

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Any `K`-dual pair `(F, G)` gives the rank-one decomposition `∑ i, rankOne 𝕜 (F i) (G i) = K`.
-/
theorem IsDual.sum_rankOne_eq {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    ∑ i, InnerProductSpace.rankOne 𝕜 (F i) (G i) = K := by
  ext x
  simpa only [sum_apply, InnerProductSpace.rankOne_apply] using h x

section FiniteDimTrace

variable [FiniteDimensional 𝕜 E]

/-- **First `K`-dual trace law:** `∑ i, ⟪G i, F i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap`. -/
theorem IsDual.sum_inner_eq_trace {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    ∑ i, ⟪G i, F i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap := by
  have htr := congrArg (fun T : E →L[𝕜] E ↦ LinearMap.trace 𝕜 E T.toLinearMap) h.sum_rankOne_eq
  simpa only [ContinuousLinearMap.toLinearMap_sum, map_sum, InnerProductSpace.trace_rankOne]
    using htr

/-- **Adjoint `K`-dual trace law:**
`∑ i, ⟪F i, G i⟫_𝕜 = LinearMap.trace 𝕜 E K.adjoint.toLinearMap`. -/
theorem IsDual.sum_inner_flip_eq_trace_adjoint [CompleteSpace E] {K : E →L[𝕜] E} {F G : ι → E}
    (h : IsDual 𝕜 K F G) :
    ∑ i, ⟪F i, G i⟫_𝕜 = LinearMap.trace 𝕜 E K.adjoint.toLinearMap :=
  h.adjoint.sum_inner_eq_trace

/-- **Second `K`-dual trace law:**
`∑ i, ∑ j, ⟪G i, F j⟫_𝕜 * ⟪G j, F i⟫_𝕜 = LinearMap.trace 𝕜 E (K ∘L K).toLinearMap`. -/
theorem IsDual.sum_inner_mul_inner_eq_trace_sq {K : E →L[𝕜] E} {F G : ι → E}
    (h : IsDual 𝕜 K F G) :
    ∑ i, ∑ j, ⟪G i, F j⟫_𝕜 * ⟪G j, F i⟫_𝕜 = LinearMap.trace 𝕜 E (K ∘L K).toLinearMap := by
  have hcomp : K ∘L K =
      ∑ i, ∑ j, ⟪G i, F j⟫_𝕜 • InnerProductSpace.rankOne 𝕜 (F i) (G j) := by
    calc K ∘L K
        = (∑ i, InnerProductSpace.rankOne 𝕜 (F i) (G i)) ∘L
            (∑ j, InnerProductSpace.rankOne 𝕜 (F j) (G j)) := by rw [h.sum_rankOne_eq]
      _ = ∑ i, (InnerProductSpace.rankOne 𝕜 (F i) (G i) ∘L
            ∑ j, InnerProductSpace.rankOne 𝕜 (F j) (G j)) := by
            rw [ContinuousLinearMap.finsetSum_comp]
      _ = ∑ i, ∑ j, InnerProductSpace.rankOne 𝕜 (F i) (G i) ∘L
            InnerProductSpace.rankOne 𝕜 (F j) (G j) := by
            simp_rw [ContinuousLinearMap.comp_finsetSum]
      _ = ∑ i, ∑ j, ⟪G i, F j⟫_𝕜 • InnerProductSpace.rankOne 𝕜 (F i) (G j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              InnerProductSpace.rankOne_comp_rankOne (F i) (G i) (F j) (G j)
  have htr := congrArg (fun T : E →L[𝕜] E ↦ LinearMap.trace 𝕜 E T.toLinearMap) hcomp
  simpa only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
    map_sum, map_smul, smul_eq_mul, InnerProductSpace.trace_rankOne] using htr.symm

/-- **Adjoint quadratic `K`-dual trace law:**
`∑ i, ∑ j, ⟪F i, G j⟫_𝕜 * ⟪F j, G i⟫_𝕜 = LinearMap.trace 𝕜 E (K.adjoint ∘L K.adjoint).toLinearMap`.
-/
theorem IsDual.sum_inner_mul_inner_flip_eq_trace_adjoint_sq [CompleteSpace E] {K : E →L[𝕜] E}
    {F G : ι → E} (h : IsDual 𝕜 K F G) :
    ∑ i, ∑ j, ⟪F i, G j⟫_𝕜 * ⟪F j, G i⟫_𝕜 =
      LinearMap.trace 𝕜 E (K.adjoint ∘L K.adjoint).toLinearMap :=
  h.adjoint.sum_inner_mul_inner_eq_trace_sq

/-- **Rank lower bound for `K`-duals:** any `K`-dual pair `(F, G)` indexed by `ι` satisfies
`finrank 𝕜 K.range ≤ Fintype.card ι`. -/
theorem IsDual.finrank_range_le_card {K : E →L[𝕜] E} {F G : ι → E} (h : IsDual 𝕜 K F G) :
    finrank 𝕜 K.range ≤ Fintype.card ι := by
  have hsub : K.range ≤ Submodule.span 𝕜 (Set.range F) := by
    rintro _ ⟨x, rfl⟩
    change K x ∈ Submodule.span 𝕜 (Set.range F)
    rw [← h x]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Submodule.finrank_mono hsub).trans (_root_.finrank_range_le_card F)

/-- **Rank lower bound for `K`-frames:** any `K`-frame `F : ι → E` satisfies
`finrank 𝕜 K.range ≤ Fintype.card ι`. -/
theorem IsFrame.finrank_range_le_card [CompleteSpace E] {K : E →L[𝕜] E} {F : ι → E}
    (hF : IsFrame 𝕜 K F) : finrank 𝕜 K.range ≤ Fintype.card ι := by
  obtain ⟨_, hG⟩ := hF.exists_isDual
  exact hG.finrank_range_le_card

/-- If `Fintype.card ι < finrank 𝕜 K.range`, no `ι`-indexed `K`-dual pair exists. -/
theorem not_exists_isDual_of_card_lt_finrank_range {K : E →L[𝕜] E}
    (hlt : Fintype.card ι < finrank 𝕜 K.range) :
    ¬ ∃ F G : ι → E, IsDual 𝕜 K F G := by
  rintro ⟨_, _, h⟩
  exact hlt.not_ge h.finrank_range_le_card

/-- **Cauchy--Schwarz trace bound for positive `K`:** if `0 ≤ K` and `IsDual 𝕜 K F G`, then
`(RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap)) ^ 2 ≤
  (Fintype.card ι : ℝ) * RCLike.re (LinearMap.trace 𝕜 E (K ∘L K).toLinearMap)`. -/
theorem IsDual.re_trace_sq_le_card_mul_re_trace_comp_self {K : E →L[𝕜] E} (hK : 0 ≤ K)
    {F G : ι → E} (h : IsDual 𝕜 K F G) :
    (RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap)) ^ 2 ≤
      (Fintype.card ι : ℝ) * RCLike.re (LinearMap.trace 𝕜 E (K ∘L K).toLinearMap) := by
  let hKpos : K.toLinearMap.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hK
  let hsym := hKpos.isSymmetric
  let μ : Fin (finrank 𝕜 E) → ℝ := hsym.eigenvalues rfl
  let b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E := hsym.eigenvectorBasis rfl
  have htr1 : RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) = ∑ k, μ k :=
    hsym.re_trace_eq_sum_eigenvalues rfl
  have htr2 : RCLike.re (LinearMap.trace 𝕜 E (K ∘L K).toLinearMap) = ∑ k, μ k ^ 2 := by
    have htr : LinearMap.trace 𝕜 E (K ∘L K).toLinearMap =
        ∑ k, ((μ k ^ 2 : ℝ) : 𝕜) := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : K (b k) = (μ k : 𝕜) • b k := hsym.apply_eigenvectorBasis rfl k
      have hk2 : (K ∘L K).toLinearMap (b k) = ((μ k ^ 2 : ℝ) : 𝕜) • b k := by
        change K (K (b k)) = _
        rw [hk1, map_smul, hk1, smul_smul, ← RCLike.ofReal_mul, sq]
      rw [hk2, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one k,
        RCLike.ofReal_one, one_pow, mul_one]
    rw [htr, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ RCLike.ofReal_re _
  let S : Finset (Fin (finrank 𝕜 E)) := Finset.univ.filter fun k ↦ μ k ≠ 0
  have hS_card_range : S.card ≤ finrank 𝕜 K.range := by
    have hmem : ∀ k ∈ S, b k ∈ K.range := fun k hk ↦ by
      have hne : μ k ≠ 0 := (Finset.mem_filter.mp hk).2
      refine ⟨((μ k : ℝ)⁻¹ : 𝕜) • b k, ?_⟩
      change K (((μ k : ℝ)⁻¹ : 𝕜) • b k) = b k
      rw [map_smul, show K (b k) = (K : E →ₗ[𝕜] E) (b k) from rfl,
        hsym.apply_eigenvectorBasis rfl k, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ hne, RCLike.ofReal_one, one_smul]
    let v : S → K.range := fun k ↦ ⟨b k.val, hmem k.val k.property⟩
    have hv_lin : LinearIndependent 𝕜 v := by
      have hsub : LinearIndependent 𝕜 (K.range.subtype ∘ v) :=
        b.toBasis.linearIndependent.comp _ Subtype.coe_injective
      exact LinearIndependent.of_comp K.range.subtype hsub
    simpa only [Fintype.card_coe] using hv_lin.fintype_card_le_finrank
  have hS_le : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast hS_card_range.trans h.finrank_range_le_card
  have hsum1 : ∑ k, μ k = ∑ k ∈ S, μ k := by rw [← Finset.sum_filter_ne_zero (f := μ)]
  have hsum2 : ∑ k, μ k ^ 2 = ∑ k ∈ S, μ k ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    have hk0 : μ k = 0 := by
      by_contra hne
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    rw [hk0, sq, mul_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) μ
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [htr1, htr2, hsum1, hsum2]
  exact hcs.trans (mul_le_mul_of_nonneg_right hS_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end FiniteDimTrace

end TraceAndRankLaws

/-! ### Schur--Horn Existence of Uniform Self-Dual K-Dual Pairs -/

section SchurHornExistence

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι]

private lemma prefixSum_const_le_of_antitone {N : ℕ} (hN : 0 < N) {μ : Fin N → ℝ}
    (hμ : Antitone μ) (k : ℕ) :
    TauCeti.prefixSum k (fun _ : Fin N ↦ (∑ i, μ i) / (N : ℝ)) ≤ TauCeti.prefixSum k μ := by
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k μ]
  set m : ℕ := min k N
  have hmN : m ≤ N := min_le_right k N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hconst : TauCeti.prefixSum m (fun _ : Fin N ↦ (∑ i, μ i) / (N : ℝ)) =
      (m : ℝ) * ((∑ i, μ i) / (N : ℝ)) := by
    rw [TauCeti.prefixSum_eq_sum_castLE hmN, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hconst, ← mul_div_assoc, div_le_iff₀ hNpos, mul_comm (TauCeti.prefixSum m μ) (N : ℝ)]
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m
  let B : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ¬ (j : ℕ) < m
  have hAcard : (A.card : ℝ) = (m : ℝ) := by
    have h1 := TauCeti.prefixSum_eq_sum_castLE hmN (fun _ : Fin N ↦ (1 : ℝ))
    rw [TauCeti.prefixSum_def] at h1
    simpa only [A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using h1
  have hBcard : (B.card : ℝ) + (A.card : ℝ) = (N : ℝ) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i : Fin N ↦ (i : ℕ) < m)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    change A.card + B.card = N at hpart
    exact_mod_cast (add_comm B.card A.card).trans hpart
  have hμsplit : ∑ j : Fin N, μ j = (∑ i ∈ A, μ i) + ∑ j ∈ B, μ j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ (i : ℕ) < m) μ).symm
  have hdiff : (N : ℝ) * TauCeti.prefixSum m μ - (m : ℝ) * ∑ j : Fin N, μ j =
      ∑ i ∈ A, ∑ j ∈ B, (μ i - μ j) := by
    rw [TauCeti.prefixSum_def, show Finset.univ.filter (fun i : Fin N ↦ i.val < m) = A from rfl,
      hμsplit, ← hBcard, hAcard]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hAcard]
    ring
  have hnonneg : 0 ≤ ∑ i ∈ A, ∑ j ∈ B, (μ i - μ j) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hi_lt : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
    have hj_ge : ¬ (j : ℕ) < m := (Finset.mem_filter.mp hj).2
    exact sub_nonneg.mpr (hμ (Fin.le_def.mpr (by omega)))
  linarith

/-- **Schur--Horn existence of uniform self-dual `K`-dual pairs.** For any positive operator
`K : E →L[𝕜] E` with `finrank 𝕜 K.range ≤ Fintype.card ι` and `[Nonempty ι]`, there exists
`F : ι → E` such that `(F, F)` is a `K`-dual pair, `F` is a `K`-frame,
`FiniteFrame.frameOp 𝕜 F = K`, and every `F i` has constant squared norm
`RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)`. -/
theorem exists_uniform_isDualPair_self [Nonempty ι] {K : E →L[𝕜] E}
    (hK : 0 ≤ K) (hcard : finrank 𝕜 K.range ≤ Fintype.card ι) :
    ∃ F : ι → E, IsDualPair 𝕜 K F F ∧ IsFrame 𝕜 K F ∧ FiniteFrame.frameOp 𝕜 F = K ∧
      ∀ i, ‖F i‖ ^ 2 = RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) := by
  classical
  let N : ℕ := Fintype.card ι
  have hNpos : 0 < N := Fintype.card_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let R : Submodule 𝕜 E := K.range
  let v : OrthonormalBasis (Fin (finrank 𝕜 R)) 𝕜 R := stdOrthonormalBasis 𝕜 R
  let eN : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
    EuclideanSpace.basisFun (Fin N) 𝕜
  let w : Fin (finrank 𝕜 R) → EuclideanSpace 𝕜 (Fin N) := fun j ↦ eN (Fin.castLE hcard j)
  let f : R →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) := v.toBasis.constr 𝕜 w
  have hfw : (f ∘ v.toBasis) = w := funext fun j ↦ v.toBasis.constr_basis 𝕜 w j
  have hw : Orthonormal 𝕜 (f ∘ v.toBasis) := by
    rw [hfw]
    exact eN.orthonormal.comp _ (Fin.castLE_injective hcard)
  let U : R →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N) := f.isometryOfOrthonormal v.orthonormal hw
  let U_clm : R →L[𝕜] EuclideanSpace 𝕜 (Fin N) := U.toContinuousLinearMap
  let V : E →L[𝕜] EuclideanSpace 𝕜 (Fin N) := U_clm ∘L R.orthogonalProjectionOnto
  have hVadj : V.adjoint = R.subtypeL ∘L U_clm.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, R.adjoint_orthogonalProjectionOnto]
  have hVadjV : V.adjoint ∘L V = R.starProjection := by
    calc V.adjoint ∘L V
        = R.subtypeL ∘L (U_clm.adjoint ∘L U_clm) ∘L R.orthogonalProjectionOnto := by
          rw [hVadj, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
      _ = R.subtypeL ∘L R.orthogonalProjectionOnto := by
          rw [U.adjoint_comp_self]; ext x; simp
      _ = R.starProjection := rfl
  have hKpos_clm : K.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hK
  have hKadj : K.adjoint = K := hKpos_clm.isSelfAdjoint.adjoint_eq
  have hRK : R.starProjection ∘L K = K := by
    ext x; exact R.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have hKR : K ∘L R.starProjection = K := by
    ext x
    have hker : x - R.starProjection x ∈ K.ker := by
      simpa only [R, K.orthogonal_range, hKadj] using R.sub_starProjection_mem_orthogonal x
    have hzero : K (x - R.starProjection x) = 0 := hker
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  let K_N : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) := V ∘L K ∘L V.adjoint
  have hK_N_back : V.adjoint ∘L K_N ∘L V = K := by
    calc V.adjoint ∘L (V ∘L K ∘L V.adjoint) ∘L V
        = (V.adjoint ∘L V) ∘L K ∘L (V.adjoint ∘L V) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = R.starProjection ∘L K ∘L R.starProjection := by rw [hVadjV]
      _ = K := by rw [← ContinuousLinearMap.comp_assoc, hRK, hKR]
  let M : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) := K_N.toLinearMap
  have hMpos : M.IsPositive := (hKpos_clm.conj_adjoint V).toLinearMap
  have hMsym : M.IsSymmetric := hMpos.isSymmetric
  have htrM : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N)) M = LinearMap.trace 𝕜 E K.toLinearMap :=
    calc LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N)) M
        = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N))
            (V.toLinearMap ∘ₗ (K ∘L V.adjoint).toLinearMap) := rfl
      _ = LinearMap.trace 𝕜 E ((K ∘L V.adjoint).toLinearMap ∘ₗ V.toLinearMap) :=
            (LinearMap.trace_comp_comm' _ _).symm
      _ = LinearMap.trace 𝕜 E (K ∘L (V.adjoint ∘L V)).toLinearMap := rfl
      _ = LinearMap.trace 𝕜 E K.toLinearMap := by rw [hVadjV, hKR]
  let hn : finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
  let μ : Fin N → ℝ := hMsym.eigenvalues hn
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (N : ℝ)
  let d : Fin N → ℝ := fun _ ↦ c
  have hsum_μ : ∑ i, μ i = RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) := by
    rw [← hMsym.re_trace_eq_sum_eigenvalues hn, htrM]
  have hd_le : ∀ k : ℕ, TauCeti.prefixSum k (d ∘ Tuple.sortDesc d) ≤ TauCeti.prefixSum k μ := by
    intro k
    have hsort : d ∘ Tuple.sortDesc d = fun _ : Fin N ↦ (∑ i, μ i) / (N : ℝ) :=
      funext fun _ ↦ by simp [d, c, ← hsum_μ]
    rw [hsort]
    exact prefixSum_const_le_of_antitone hNpos (hMsym.eigenvalues_antitone hn) k
  have hd_sum : ∑ i, d i = ∑ i, μ i := by
    simp only [d, c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← hsum_μ, mul_div_cancel₀ _ hNR.ne']
  obtain ⟨b, hb⟩ := (hMsym.exists_orthonormalBasis_re_inner_apply_self_eq_iff hn).mpr
    ⟨hd_le, hd_sum⟩
  let Q : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) := hMpos.sqrt
  let σ : ι ≃ Fin N := Fintype.equivFin ι
  let F : ι → E := fun i ↦ V.adjoint (Q (b (σ i)))
  have hframeOp : FiniteFrame.frameOp 𝕜 F = K := by
    ext x
    rw [FiniteFrame.frameOp_apply]
    have hinner : ∀ i : ι, ⟪F i, x⟫_𝕜 = ⟪b (σ i), Q (V x)⟫_𝕜 := fun i ↦ by
      simp only [F, ContinuousLinearMap.adjoint_inner_left]
      exact hMpos.sqrt_isSymmetric (b (σ i)) (V x)
    have hsum : ∑ i : ι, ⟪F i, x⟫_𝕜 • F i =
        V.adjoint (Q (∑ i : ι, ⟪b (σ i), Q (V x)⟫_𝕜 • b (σ i))) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, hinner i]
    have hbasis : ∑ i : ι, ⟪b (σ i), Q (V x)⟫_𝕜 • b (σ i) = Q (V x) := by
      rw [Equiv.sum_comp σ (fun k : Fin N ↦ ⟪b k, Q (V x)⟫_𝕜 • b k)]
      exact b.sum_repr' (Q (V x))
    rw [hsum, hbasis, ← LinearMap.comp_apply, hMpos.sqrt_sq]
    change (V.adjoint ∘L K_N ∘L V) x = K x
    rw [hK_N_back]
  have hdual : IsDual 𝕜 K F F := fun x ↦ by
    simpa only [FiniteFrame.frameOp_apply] using DFunLike.congr_fun hframeOp x
  refine ⟨F, hdual.isDualPair, hdual.isFrame, hframeOp, fun i ↦ ?_⟩
  have hmemU : Q (b (σ i)) ∈ LinearMap.range U_clm.toLinearMap := by
    have hQ : Q (b (σ i)) ∈ LinearMap.range Q := LinearMap.mem_range_self _ _
    rw [hMpos.range_sqrt] at hQ
    rcases hQ with ⟨z, hz⟩
    exact ⟨R.orthogonalProjectionOnto (K (V.adjoint z)), hz⟩
  obtain ⟨z, hz⟩ := hmemU
  change U_clm z = Q (b (σ i)) at hz
  have hnorm_Vadj : ‖V.adjoint (Q (b (σ i)))‖ = ‖Q (b (σ i))‖ := by
    have hleft : U_clm.adjoint (U_clm z) = z := DFunLike.congr_fun U.adjoint_comp_self z
    rw [← hz, hVadj, ContinuousLinearMap.comp_apply, hleft, R.subtypeL_apply]
    exact (U.norm_map z).symm
  rw [show F i = V.adjoint (Q (b (σ i))) from rfl, hnorm_Vadj, hMpos.norm_sqrt_apply_sq,
    hb (σ i)]

end SchurHornExistence

/-! ### Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Rank-one orthogonal projection `diag(1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rankOneProjFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.diagFinTwo 1 0

/-- Diagonal positive definite operator `diag(2, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagTwoOneFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.diagFinTwo 2 1

/-- Parseval `rankOneProjFinTwo`-frame `((√2)⁻¹ e₀, (√2)⁻¹ e₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def dupUnitFirstFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0]

/-- Alternative non-canonical `rankOneProjFinTwo`-dual of `dupUnitFirstFinTwo` obtained by
perturbing with the biorthogonal null family `(e₁, -e₁)`. -/
def altDualDupFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => dupUnitFirstFinTwo 0 + WithLp.toLp 2 ![0, 1]
  | 1 => dupUnitFirstFinTwo 1 - WithLp.toLp 2 ![0, 1]

/-- Uniform `Fin 3` self-dual `diagTwoOneFinTwo`-dual pair `(e₀, (√2)⁻¹(e₀ + e₁), (√2)⁻¹(e₀ - e₁))`
with squared norm `1 = tr(diag(2, 1)) / 3`. -/
def uniformTwoOneFinThree : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  | 2 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma isSelfAdjoint_rankOneProjFinTwo : IsSelfAdjoint rankOneProjFinTwo := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rankOneProjFinTwo, ContinuousLinearMap.diagFinTwo_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma adjoint_rankOneProjFinTwo : rankOneProjFinTwo.adjoint = rankOneProjFinTwo :=
  isSelfAdjoint_rankOneProjFinTwo.adjoint_eq

/-- `dupUnitFirstFinTwo` is a Parseval `rankOneProjFinTwo`-frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isParseval_dupUnitFirstFinTwo : IsParseval ℝ rankOneProjFinTwo dupUnitFirstFinTwo := by
  intro x
  rw [Fin.sum_univ_two, adjoint_rankOneProjFinTwo, norm_sq_finTwo]
  have h0 : ⟪dupUnitFirstFinTwo 0, x⟫_ℝ = (Real.sqrt 2)⁻¹ * x 0 := by
    simp only [dupUnitFirstFinTwo, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 : ⟪dupUnitFirstFinTwo 1, x⟫_ℝ = (Real.sqrt 2)⁻¹ * x 0 := h0
  rw [h0, h1]
  simp only [rankOneProjFinTwo, ContinuousLinearMap.diagFinTwo_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The canonical `rankOneProjFinTwo`-dual of `dupUnitFirstFinTwo` equals `dupUnitFirstFinTwo`. -/
theorem canonicalDual_dupUnitFirstFinTwo
    (hK : IsClosed (rankOneProjFinTwo.range : Set (EuclideanSpace ℝ (Fin 2)))) :
    canonicalDual ℝ hK dupUnitFirstFinTwo = dupUnitFirstFinTwo := by
  have hmp : rankOneProjFinTwo.moorePenrose hK = rankOneProjFinTwo := by
    symm
    refine (rankOneProjFinTwo.eq_moorePenrose_iff_isMoorePenroseInverse hK
      rankOneProjFinTwo).mp ?_
    have hcomp : rankOneProjFinTwo ∘L rankOneProjFinTwo = rankOneProjFinTwo := by
      ext x j; fin_cases j <;> simp [rankOneProjFinTwo]
    have hlin : (rankOneProjFinTwo : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        (rankOneProjFinTwo : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (rankOneProjFinTwo : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      congrArg ContinuousLinearMap.toLinearMap hcomp
    have hsym := isSelfAdjoint_rankOneProjFinTwo.isSymmetric
    exact ⟨by rw [hlin, hlin], by rw [hlin, hlin], by rw [hlin]; exact hsym,
      by rw [hlin]; exact hsym⟩
  funext i
  rw [canonicalDual_apply, hmp]
  ext j
  fin_cases j <;> simp [rankOneProjFinTwo, dupUnitFirstFinTwo]

/-- `altDualDupFinTwo` is also a `rankOneProjFinTwo`-dual of `dupUnitFirstFinTwo`. -/
theorem isDual_altDualDupFinTwo :
    IsDual ℝ rankOneProjFinTwo dupUnitFirstFinTwo altDualDupFinTwo := by
  have hK : IsClosed (rankOneProjFinTwo.range : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hcan : IsDual ℝ rankOneProjFinTwo dupUnitFirstFinTwo
      (canonicalDual ℝ hK dupUnitFirstFinTwo) :=
    isParseval_dupUnitFirstFinTwo.isDual_canonicalDual hK
  rw [canonicalDual_dupUnitFirstFinTwo] at hcan
  refine (isDual_iff_sub_eq_zero hcan).mpr fun x ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : altDualDupFinTwo 0 - dupUnitFirstFinTwo 0 = WithLp.toLp 2 ![0, 1] := by
    simp [altDualDupFinTwo]
  have h1 : altDualDupFinTwo 1 - dupUnitFirstFinTwo 1 = -WithLp.toLp 2 ![0, 1] := by
    simp [altDualDupFinTwo]
  have hin : ⟪dupUnitFirstFinTwo 0, x⟫_ℝ = ⟪dupUnitFirstFinTwo 1, x⟫_ℝ := rfl
  rw [h0, h1, hin, smul_neg, add_neg_cancel]

/-- Non-uniqueness witness: `altDualDupFinTwo` is a `rankOneProjFinTwo`-dual distinct from the
canonical dual at `N = 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem altDualDupFinTwo_ne_canonicalDual
    (hK : IsClosed (rankOneProjFinTwo.range : Set (EuclideanSpace ℝ (Fin 2)))) :
    altDualDupFinTwo ≠ canonicalDual ℝ hK dupUnitFirstFinTwo := by
  rw [canonicalDual_dupUnitFirstFinTwo]
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (congrFun heq 0)
  simp [altDualDupFinTwo, dupUnitFirstFinTwo] at h0

/-- `FiniteFrame.stdFrameFinTwo` is a `rankOneProjFinTwo`-frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_stdFrame_rankOneProjFinTwo :
    IsFrame ℝ rankOneProjFinTwo FiniteFrame.stdFrameFinTwo := by
  refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul, FiniteFrame.isParseval_stdFrameFinTwo x, adjoint_rankOneProjFinTwo, norm_sq_finTwo,
      norm_sq_finTwo]
    simp only [rankOneProjFinTwo, ContinuousLinearMap.diagFinTwo_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    exact sq_nonneg (x 1)
  · rw [one_mul, FiniteFrame.isParseval_stdFrameFinTwo x]

/-- Sharpness witness for `IsParseval.mem_range`: `FiniteFrame.stdFrameFinTwo` is a
`rankOneProjFinTwo`-frame, yet its second vector does not lie in `rankOneProjFinTwo.range`. -/
theorem stdFrame_one_not_mem_range :
    FiniteFrame.stdFrameFinTwo 1 ∉ rankOneProjFinTwo.range := by
  rintro ⟨x, hx⟩
  have hx1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
  have h1 : ((rankOneProjFinTwo : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) x) 1 =
      0 := by
    change 0 * x 1 = 0
    ring
  have hs : (FiniteFrame.stdFrameFinTwo 1) 1 = 1 := rfl
  rw [h1, hs] at hx1
  norm_num at hx1

/-- `uniformTwoOneFinThree` is a self-dual `diagTwoOneFinTwo`-dual pair `(F, F)`. -/
theorem isDualPair_uniformTwoOneFinThree :
    IsDualPair ℝ diagTwoOneFinTwo uniformTwoOneFinThree uniformTwoOneFinThree := by
  rw [isDualPair_iff_isDual]
  intro x
  have h0 : ⟪uniformTwoOneFinThree 0, x⟫_ℝ = x 0 := by
    simp [uniformTwoOneFinThree, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have h1 : ⟪uniformTwoOneFinThree 1, x⟫_ℝ = (Real.sqrt 2)⁻¹ * (x 0 + x 1) := by
    simp [uniformTwoOneFinThree, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  have h2 : ⟪uniformTwoOneFinThree 2, x⟫_ℝ = (Real.sqrt 2)⁻¹ * (x 0 - x 1) := by
    simp [uniformTwoOneFinThree, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext j
  revert j
  rw [Fin.forall_fin_two, Fin.sum_univ_three]
  constructor
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h0, h1, h2]
    simp only [uniformTwoOneFinThree, diagTwoOneFinTwo, ContinuousLinearMap.diagFinTwo_apply,
      Matrix.cons_val_zero]
    linear_combination (2 * x 0) * hs
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h0, h1, h2]
    simp only [uniformTwoOneFinThree, diagTwoOneFinTwo, ContinuousLinearMap.diagFinTwo_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (2 * x 1) * hs

/-- The frame operator of `uniformTwoOneFinThree` equals `diagTwoOneFinTwo`. -/
theorem frameOp_uniformTwoOneFinThree :
    FiniteFrame.frameOp ℝ uniformTwoOneFinThree = diagTwoOneFinTwo := by
  ext x j
  rw [FiniteFrame.frameOp_apply]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) (isDualPair_uniformTwoOneFinThree.1 x)

/-- Every vector of `uniformTwoOneFinThree` has squared norm
`1 = RCLike.re (LinearMap.trace ℝ _ diagTwoOneFinTwo.toLinearMap) / 3`. -/
theorem norm_sq_uniformTwoOneFinThree (i : Fin 3) :
    ‖uniformTwoOneFinThree i‖ ^ 2 = 1 ∧
      ‖uniformTwoOneFinThree i‖ ^ 2 =
        RCLike.re (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) diagTwoOneFinTwo.toLinearMap) /
          (Fintype.card (Fin 3) : ℝ) := by
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : ‖uniformTwoOneFinThree i‖ ^ 2 = 1 := by
    rw [norm_sq_finTwo]
    fin_cases i
    · simp [uniformTwoOneFinThree]
    · simp only [uniformTwoOneFinThree, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · simp only [uniformTwoOneFinThree, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
      linarith
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) diagTwoOneFinTwo.toLinearMap = 3 := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
    simp only [ContinuousLinearMap.coe_coe, diagTwoOneFinTwo, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [EuclideanSpace.single]
    norm_num
  refine ⟨hnorm, ?_⟩
  rw [hnorm, htr, RCLike.re_to_real, Fintype.card_fin]
  norm_num

/-- Non-frame negative witness: the zero family on `Fin 2` is not a `1`-frame on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isFrame_zeroFinTwo :
    ¬ IsFrame ℝ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2))) := by
  intro ⟨A, B, hAB⟩
  have hlo := hAB.lower_bound (WithLp.toLp 2 ![1, 0])
  have h1 : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  rw [h1, one_apply_eq_self, norm_sq_finTwo] at hlo
  simp only [inner_zero_left, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hlo
  norm_num at hlo
  linarith [hAB.pos_lower]

/-- Rank-bound negative witness: no `Fin 1`-indexed `1`-dual pair exists on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_isDual_finOne_id :
    ¬ ∃ F G : Fin 1 → EuclideanSpace ℝ (Fin 2),
      IsDual ℝ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) F G := by
  refine not_exists_isDual_of_card_lt_finrank_range ?_
  have hr : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).range = ⊤ :=
    LinearMap.range_id
  rw [hr, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin]
  decide

end Witnesses

end KFrame
