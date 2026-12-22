module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Fredholm.Inessential
public import PaperLib.Analysis.Fredholm.SemiFredholm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Bases
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Small

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# One-Sided Invertibility, Semi-Weyl Operators, and Separable Hilbert Tools

This module develops one-sided invertibility (`IsLeftInvertible`, `IsRightInvertible`),
semi-Fredholm (`IsSemiFredholm`) and semi-Weyl (`IsUpperSemiWeyl`, `IsLowerSemiWeyl`) operator
classes, their associated spectra (`leftSpectrum`, `rightSpectrum`, `upperSemiFredholmSpectrum`,
`lowerSemiFredholmSpectrum`, `upperSemiWeylSpectrum`, `lowerSemiWeylSpectrum`), unitary
classification and orthogonal splitting of separable Hilbert spaces, and the Hilbert-space
characterization of non-compact operators via closed infinite-dimensional subspaces on which an
operator is bounded below.

## Main declarations

- `ContinuousLinearMap.IsLeftInvertible`, `ContinuousLinearMap.IsRightInvertible`,
  `ContinuousLinearMap.IsSemiFredholm`, `ContinuousLinearMap.IsUpperSemiWeyl`,
  `ContinuousLinearMap.IsLowerSemiWeyl`
- `ContinuousLinearMap.isLeftInvertible_iff_injective_and_isClosed_range`,
  `ContinuousLinearMap.isRightInvertible_iff_surjective`,
  `ContinuousLinearMap.isInvertible_iff_isLeftInvertible_and_isRightInvertible`,
  `ContinuousLinearMap.isUpperSemiWeyl_iff_nullity_le_deficiency`,
  `ContinuousLinearMap.isLowerSemiWeyl_iff_deficiency_le_nullity`
- `ContinuousLinearMap.isLeftInvertible_adjoint_iff`,
  `ContinuousLinearMap.isRightInvertible_adjoint_iff`,
  `ContinuousLinearMap.isSemiFredholm_adjoint_iff`,
  `ContinuousLinearMap.isUpperSemiWeyl_adjoint_iff`,
  `ContinuousLinearMap.isLowerSemiWeyl_adjoint_iff`
- `ContinuousLinearMap.leftSpectrum`, `ContinuousLinearMap.rightSpectrum`,
  `ContinuousLinearMap.upperSemiFredholmSpectrum`,
  `ContinuousLinearMap.lowerSemiFredholmSpectrum`,
  `ContinuousLinearMap.upperSemiWeylSpectrum`,
  `ContinuousLinearMap.lowerSemiWeylSpectrum`
- `ContinuousLinearMap.nonempty_linearIsometryEquiv_of_toENat_rank_eq`,
  `ContinuousLinearMap.exists_closed_submodule_toENat_rank_eq_and_infinite_orthogonal`,
  `ContinuousLinearMap.exists_orthonormal_seq_pairwise_ortho_apply_of_not_isCompactOperator`,
  `ContinuousLinearMap.isCompactOperator_iff_isStrictlySingular`

## References

* Shifang Zhang, Huaijie Zhong, Junde Wu, *Fredholm Perturbation of Spectra of $2\times 2$ Upper
  Triangular Matrix*, arXiv:0906.5056 (2009) (source licensed under CC BY 3.0).
-/

open Filter Module Set Submodule Topology
open scoped ENNReal NNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap
@[expose] public noncomputable section

/-! ### 1. One-Sided Invertibility, Semi-Fredholm, and Semi-Weyl Operator Classes -/

section OperatorClassesDefs

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- Left invertibility of a bounded linear operator ($T \in G_l(E, F)$): there exists
$L \colon F \to_L E$ with $L \circ T = \mathrm{id}_E$. -/
def IsLeftInvertible (T : E →L[𝕜] F) : Prop :=
  ∃ L : F →L[𝕜] E, L.comp T = ContinuousLinearMap.id 𝕜 E

/-- Definitional unfolding of `ContinuousLinearMap.IsLeftInvertible`. -/
theorem isLeftInvertible_def (T : E →L[𝕜] F) :
    T.IsLeftInvertible = (∃ L : F →L[𝕜] E, L.comp T = ContinuousLinearMap.id 𝕜 E) := rfl

/-- Characterization of `ContinuousLinearMap.IsLeftInvertible`. -/
@[simp, grind =] theorem isLeftInvertible_iff (T : E →L[𝕜] F) :
    T.IsLeftInvertible ↔ ∃ L : F →L[𝕜] E, L.comp T = ContinuousLinearMap.id 𝕜 E := Iff.rfl

/-- Right invertibility of a bounded linear operator ($T \in G_r(E, F)$): there exists
$R \colon F \to_L E$ with $T \circ R = \mathrm{id}_F$. -/
def IsRightInvertible (T : E →L[𝕜] F) : Prop :=
  ∃ R : F →L[𝕜] E, T.comp R = ContinuousLinearMap.id 𝕜 F

/-- Definitional unfolding of `ContinuousLinearMap.IsRightInvertible`. -/
theorem isRightInvertible_def (T : E →L[𝕜] F) :
    T.IsRightInvertible = (∃ R : F →L[𝕜] E, T.comp R = ContinuousLinearMap.id 𝕜 F) := rfl

/-- Characterization of `ContinuousLinearMap.IsRightInvertible`. -/
@[simp, grind =] theorem isRightInvertible_iff (T : E →L[𝕜] F) :
    T.IsRightInvertible ↔ ∃ R : F →L[𝕜] E, T.comp R = ContinuousLinearMap.id 𝕜 F := Iff.rfl

/-- Semi-Fredholm predicate ($T \in \Phi_+(E, F) \cup \Phi_-(E, F)$). -/
def IsSemiFredholm (T : E →L[𝕜] F) : Prop :=
  T.IsUpperSemiFredholm ∨ T.IsLowerSemiFredholm

/-- Definitional unfolding of `ContinuousLinearMap.IsSemiFredholm`. -/
theorem isSemiFredholm_def (T : E →L[𝕜] F) :
    T.IsSemiFredholm = (T.IsUpperSemiFredholm ∨ T.IsLowerSemiFredholm) := rfl

/-- Characterization of `ContinuousLinearMap.IsSemiFredholm`. -/
@[simp, grind =] theorem isSemiFredholm_iff (T : E →L[𝕜] F) :
    T.IsSemiFredholm ↔ T.IsUpperSemiFredholm ∨ T.IsLowerSemiFredholm := Iff.rfl

/-- Upper semi-Weyl predicate ($T \in \Phi_+^-(E, F)$): upper semi-Fredholm with
$\mathrm{ind}_{\mathrm{ext}}(T) \le 0$. -/
def IsUpperSemiWeyl (T : E →L[𝕜] F) : Prop :=
  T.IsUpperSemiFredholm ∧ T.extendedIndex ≤ 0

/-- Definitional unfolding of `ContinuousLinearMap.IsUpperSemiWeyl`. -/
theorem isUpperSemiWeyl_def (T : E →L[𝕜] F) :
    T.IsUpperSemiWeyl = (T.IsUpperSemiFredholm ∧ T.extendedIndex ≤ 0) := rfl

/-- Characterization of `ContinuousLinearMap.IsUpperSemiWeyl`. -/
@[simp, grind =] theorem isUpperSemiWeyl_iff (T : E →L[𝕜] F) :
    T.IsUpperSemiWeyl ↔ T.IsUpperSemiFredholm ∧ T.extendedIndex ≤ 0 := Iff.rfl

/-- Lower semi-Weyl predicate ($T \in \Phi_-^+(E, F)$): lower semi-Fredholm with
$\mathrm{ind}_{\mathrm{ext}}(T) \ge 0$. -/
def IsLowerSemiWeyl (T : E →L[𝕜] F) : Prop :=
  T.IsLowerSemiFredholm ∧ 0 ≤ T.extendedIndex

/-- Definitional unfolding of `ContinuousLinearMap.IsLowerSemiWeyl`. -/
theorem isLowerSemiWeyl_def (T : E →L[𝕜] F) :
    T.IsLowerSemiWeyl = (T.IsLowerSemiFredholm ∧ 0 ≤ T.extendedIndex) := rfl

/-- Characterization of `ContinuousLinearMap.IsLowerSemiWeyl`. -/
@[simp, grind =] theorem isLowerSemiWeyl_iff (T : E →L[𝕜] F) :
    T.IsLowerSemiWeyl ↔ T.IsLowerSemiFredholm ∧ 0 ≤ T.extendedIndex := Iff.rfl

/-- Every left-invertible operator is injective. -/
theorem IsLeftInvertible.injective {T : E →L[𝕜] F} (hT : T.IsLeftInvertible) :
    Function.Injective T := by
  obtain ⟨L, hL⟩ := hT
  exact Function.LeftInverse.injective (g := L) fun x ↦ by
    simpa using DFunLike.congr_fun hL x

/-- Every right-invertible operator is surjective. -/
theorem IsRightInvertible.surjective {T : E →L[𝕜] F} (hT : T.IsRightInvertible) :
    Function.Surjective T := by
  obtain ⟨R, hR⟩ := hT
  exact Function.RightInverse.surjective (g := R) fun y ↦ by
    simpa using DFunLike.congr_fun hR y

/-- Every invertible operator is left invertible. -/
theorem IsInvertible.isLeftInvertible {T : E →L[𝕜] F} (hT : T.IsInvertible) :
    T.IsLeftInvertible := by
  obtain ⟨e, rfl⟩ := hT
  exact ⟨(e.symm : F →L[𝕜] E), by ext x; simp⟩

/-- Every invertible operator is right invertible. -/
theorem IsInvertible.isRightInvertible {T : E →L[𝕜] F} (hT : T.IsInvertible) :
    T.IsRightInvertible := by
  obtain ⟨e, rfl⟩ := hT
  exact ⟨(e.symm : F →L[𝕜] E), by ext y; simp⟩

/-- An operator is invertible if and only if it is both left and right invertible. -/
theorem isInvertible_iff_isLeftInvertible_and_isRightInvertible (T : E →L[𝕜] F) :
    T.IsInvertible ↔ T.IsLeftInvertible ∧ T.IsRightInvertible := by
  refine ⟨fun h ↦ ⟨h.isLeftInvertible, h.isRightInvertible⟩, fun ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ ↦ ?_⟩
  have hLR : L = R := by
    calc L = L.comp (ContinuousLinearMap.id 𝕜 F) := by ext; simp
      _ = L.comp (T.comp R) := by rw [hR]
      _ = (L.comp T).comp R := by ext; simp
      _ = R := by rw [hL]; ext; simp
  subst hLR
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap T L hR hL, rfl⟩

/-- Composition of left-invertible operators is left invertible. -/
theorem IsLeftInvertible.comp {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S.IsLeftInvertible) (hT : T.IsLeftInvertible) : (S.comp T).IsLeftInvertible := by
  obtain ⟨LS, hLS⟩ := hS; obtain ⟨LT, hLT⟩ := hT
  refine ⟨LT.comp LS, ?_⟩
  ext x
  have h1 : LS (S (T x)) = T x := by simpa using DFunLike.congr_fun hLS (T x)
  have h2 : LT (T x) = x := by simpa using DFunLike.congr_fun hLT x
  simp [h1, h2]

/-- Composition of right-invertible operators is right invertible. -/
theorem IsRightInvertible.comp {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S.IsRightInvertible) (hT : T.IsRightInvertible) : (S.comp T).IsRightInvertible := by
  obtain ⟨RS, hRS⟩ := hS; obtain ⟨RT, hRT⟩ := hT
  refine ⟨RT.comp RS, ?_⟩
  ext z
  have h1 : T (RT (RS z)) = RS z := by simpa using DFunLike.congr_fun hRT (RS z)
  have h2 : S (RS z) = z := by simpa using DFunLike.congr_fun hRS z
  simp [h1, h2]

/-- Postcomposing a left-invertible operator with an equivalence preserves left invertibility. -/
theorem IsLeftInvertible.equiv_comp {T : E →L[𝕜] F} (hT : T.IsLeftInvertible) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).IsLeftInvertible :=
  (IsInvertible.isLeftInvertible (⟨e, rfl⟩ : (e : F →L[𝕜] G).IsInvertible)).comp hT

/-- Precomposing a left-invertible operator with an equivalence preserves left invertibility. -/
theorem IsLeftInvertible.comp_equiv {T : E →L[𝕜] F} (hT : T.IsLeftInvertible) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).IsLeftInvertible :=
  hT.comp (IsInvertible.isLeftInvertible (⟨e, rfl⟩ : (e : G →L[𝕜] E).IsInvertible))

/-- Postcomposing a right-invertible operator with an equivalence preserves right invertibility. -/
theorem IsRightInvertible.equiv_comp {T : E →L[𝕜] F} (hT : T.IsRightInvertible) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).IsRightInvertible :=
  (IsInvertible.isRightInvertible (⟨e, rfl⟩ : (e : F →L[𝕜] G).IsInvertible)).comp hT

/-- Precomposing a right-invertible operator with an equivalence preserves right invertibility. -/
theorem IsRightInvertible.comp_equiv {T : E →L[𝕜] F} (hT : T.IsRightInvertible) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).IsRightInvertible :=
  hT.comp (IsInvertible.isRightInvertible (⟨e, rfl⟩ : (e : G →L[𝕜] E).IsInvertible))

/-- Negating a left-invertible operator preserves left invertibility. -/
theorem IsLeftInvertible.neg [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    {T : E →L[𝕜] F} (hT : T.IsLeftInvertible) : (-T).IsLeftInvertible := by
  obtain ⟨L, hL⟩ := hT
  exact ⟨-L, by ext x; simpa using DFunLike.congr_fun hL x⟩

/-- Negating a right-invertible operator preserves right invertibility. -/
theorem IsRightInvertible.neg [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    {T : E →L[𝕜] F} (hT : T.IsRightInvertible) : (-T).IsRightInvertible := by
  obtain ⟨R, hR⟩ := hT
  exact ⟨-R, by ext y; simpa using DFunLike.congr_fun hR y⟩

/-- Nonzero scalar multiples of left-invertible operators are left invertible. -/
theorem IsLeftInvertible.smul [ContinuousConstSMul 𝕜 E] [ContinuousConstSMul 𝕜 F]
    {T : E →L[𝕜] F} (hT : T.IsLeftInvertible) {c : 𝕜} (hc : c ≠ 0) :
    (c • T).IsLeftInvertible := by
  obtain ⟨L, hL⟩ := hT
  refine ⟨c⁻¹ • L, ?_⟩
  ext x
  have hx : L (T x) = x := by simpa using DFunLike.congr_fun hL x
  simp [smul_smul, mul_inv_cancel₀ hc, hx]

/-- Nonzero scalar multiples of right-invertible operators are right invertible. -/
theorem IsRightInvertible.smul [ContinuousConstSMul 𝕜 E] [ContinuousConstSMul 𝕜 F]
    {T : E →L[𝕜] F} (hT : T.IsRightInvertible) {c : 𝕜} (hc : c ≠ 0) :
    (c • T).IsRightInvertible := by
  obtain ⟨R, hR⟩ := hT
  refine ⟨c⁻¹ • R, ?_⟩
  ext y
  have hy : T (R y) = y := by simpa using DFunLike.congr_fun hR y
  simp [smul_smul, inv_mul_cancel₀ hc, hy]

/-- Every upper semi-Fredholm operator is semi-Fredholm. -/
theorem IsUpperSemiFredholm.isSemiFredholm {T : E →L[𝕜] F} (hT : T.IsUpperSemiFredholm) :
    T.IsSemiFredholm := Or.inl hT

/-- Every lower semi-Fredholm operator is semi-Fredholm. -/
theorem IsLowerSemiFredholm.isSemiFredholm {T : E →L[𝕜] F} (hT : T.IsLowerSemiFredholm) :
    T.IsSemiFredholm := Or.inr hT

/-- Every Fredholm operator is semi-Fredholm. -/
theorem IsFredholm.isSemiFredholm {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.IsSemiFredholm := hT.isUpperSemiFredholm.isSemiFredholm

/-- Every upper semi-Weyl operator is upper semi-Fredholm. -/
theorem IsUpperSemiWeyl.isUpperSemiFredholm {T : E →L[𝕜] F} (hT : T.IsUpperSemiWeyl) :
    T.IsUpperSemiFredholm := hT.1

/-- Every upper semi-Weyl operator has nonpositive extended Fredholm index. -/
theorem IsUpperSemiWeyl.extendedIndex_le_zero {T : E →L[𝕜] F} (hT : T.IsUpperSemiWeyl) :
    T.extendedIndex ≤ 0 := hT.2

/-- Every lower semi-Weyl operator is lower semi-Fredholm. -/
theorem IsLowerSemiWeyl.isLowerSemiFredholm {T : E →L[𝕜] F} (hT : T.IsLowerSemiWeyl) :
    T.IsLowerSemiFredholm := hT.1

/-- Every lower semi-Weyl operator has nonnegative extended Fredholm index. -/
theorem IsLowerSemiWeyl.zero_le_extendedIndex {T : E →L[𝕜] F} (hT : T.IsLowerSemiWeyl) :
    0 ≤ T.extendedIndex := hT.2

/-- Every Weyl operator is upper semi-Weyl. -/
theorem IsWeyl.isUpperSemiWeyl {T : E →L[𝕜] F} (hT : T.IsWeyl) : T.IsUpperSemiWeyl :=
  ⟨hT.isFredholm.isUpperSemiFredholm,
    by simp [extendedIndex_of_isFredholm hT.isFredholm, hT.index_eq_zero]⟩

/-- Every Weyl operator is lower semi-Weyl. -/
theorem IsWeyl.isLowerSemiWeyl {T : E →L[𝕜] F} (hT : T.IsWeyl) : T.IsLowerSemiWeyl :=
  ⟨hT.isFredholm.isLowerSemiFredholm,
    by simp [extendedIndex_of_isFredholm hT.isFredholm, hT.index_eq_zero]⟩

/-- An operator is Weyl if and only if it is both upper semi-Weyl and lower semi-Weyl. -/
theorem isWeyl_iff_isUpperSemiWeyl_and_isLowerSemiWeyl (T : E →L[𝕜] F) :
    T.IsWeyl ↔ T.IsUpperSemiWeyl ∧ T.IsLowerSemiWeyl := by
  refine ⟨fun h ↦ ⟨h.isUpperSemiWeyl, h.isLowerSemiWeyl⟩, fun ⟨hu, hl⟩ ↦ ?_⟩
  have hfred : T.IsFredholm :=
    (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm T).mpr ⟨hu.1, hl.1⟩
  have hidx0 : T.extendedIndex = 0 := le_antisymm hu.2 hl.2
  rw [extendedIndex_of_isFredholm hfred] at hidx0
  have hreal : (T.index : ℝ) = 0 := by exact_mod_cast hidx0
  exact isWeyl_iff.mpr ⟨hfred, by exact_mod_cast hreal⟩

/-- Defect characterization of upper semi-Weyl operators: $T \in \Phi_+^-(E, F)$ iff
$T \in \Phi_+(E, F)$ and $\alpha(T) \le \beta(T)$ in $\mathbb{N}_\infty$. -/
theorem isUpperSemiWeyl_iff_nullity_le_deficiency (T : E →L[𝕜] F) :
    T.IsUpperSemiWeyl ↔ T.IsUpperSemiFredholm ∧ T.nullity ≤ T.deficiency := by
  refine ⟨fun ⟨hu, hle⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hle⟩ ↦ ⟨hu, ?_⟩⟩
  · by_cases hc : T.range.CoFG
    · have hfred : T.IsFredholm :=
        ⟨hu.isStrictMap, hu.isClosed_range, hu.finite_ker, hc, hu.closedComplemented_ker⟩
      rw [extendedIndex_of_isFredholm hfred] at hle
      have hr : (T.index : ℝ) ≤ 0 := by exact_mod_cast hle
      have hi : T.index ≤ 0 := by exact_mod_cast hr
      rw [index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency] at hi
      have hna : T.nullity < ⊤ := (nullity_lt_top_iff T).mpr hu.finite_ker
      have hnb : T.deficiency < ⊤ := (deficiency_lt_top_iff T).mpr hc
      rw [← ENat.natCast_toNat hna.ne, ← ENat.natCast_toNat hnb.ne]
      have hi' : (T.nullity.toNat : ℤ) - (T.deficiency.toNat : ℤ) ≤ 0 := hi
      exact_mod_cast (by omega : T.nullity.toNat ≤ T.deficiency.toNat)
    · rw [(deficiency_eq_top_iff T).mpr hc]; exact le_top
  · by_cases hc : T.range.CoFG
    · have hfred : T.IsFredholm :=
        ⟨hu.isStrictMap, hu.isClosed_range, hu.finite_ker, hc, hu.closedComplemented_ker⟩
      have hna : T.nullity < ⊤ := (nullity_lt_top_iff T).mpr hu.finite_ker
      have hnb : T.deficiency < ⊤ := (deficiency_lt_top_iff T).mpr hc
      rw [← ENat.natCast_toNat hna.ne, ← ENat.natCast_toNat hnb.ne] at hle
      have hnat : T.nullity.toNat ≤ T.deficiency.toNat := by exact_mod_cast hle
      rw [extendedIndex_of_isFredholm hfred]
      have hi : T.index ≤ 0 := by
        rw [index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency]
        change (T.nullity.toNat : ℤ) - (T.deficiency.toNat : ℤ) ≤ 0
        omega
      have hr : (T.index : ℝ) ≤ 0 := by exact_mod_cast hi
      exact_mod_cast hr
    · rw [(extendedIndex_eq_bot_iff T).mpr ⟨hu.finite_ker, hc⟩]; exact bot_le

/-- Defect characterization of lower semi-Weyl operators: $T \in \Phi_-^+(E, F)$ iff
$T \in \Phi_-(E, F)$ and $\beta(T) \le \alpha(T)$ in $\mathbb{N}_\infty$. -/
theorem isLowerSemiWeyl_iff_deficiency_le_nullity (T : E →L[𝕜] F) :
    T.IsLowerSemiWeyl ↔ T.IsLowerSemiFredholm ∧ T.deficiency ≤ T.nullity := by
  refine ⟨fun ⟨hl, hge⟩ ↦ ⟨hl, ?_⟩, fun ⟨hl, hle⟩ ↦ ⟨hl, ?_⟩⟩
  · by_cases hk : FiniteDimensional 𝕜 T.ker
    · have hfred : T.IsFredholm :=
        ⟨hl.isStrictMap, hl.isClosed_range, hk, hl.finite_coker, hl.closedComplemented_ker⟩
      rw [extendedIndex_of_isFredholm hfred] at hge
      have hr : (0 : ℝ) ≤ (T.index : ℝ) := by exact_mod_cast hge
      have hi : 0 ≤ T.index := by exact_mod_cast hr
      rw [index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency] at hi
      have hna : T.nullity < ⊤ := (nullity_lt_top_iff T).mpr hk
      have hnb : T.deficiency < ⊤ := (deficiency_lt_top_iff T).mpr hl.finite_coker
      rw [← ENat.natCast_toNat hna.ne, ← ENat.natCast_toNat hnb.ne]
      have hi' : 0 ≤ (T.nullity.toNat : ℤ) - (T.deficiency.toNat : ℤ) := hi
      exact_mod_cast (by omega : T.deficiency.toNat ≤ T.nullity.toNat)
    · rw [(nullity_eq_top_iff T).mpr hk]; exact le_top
  · by_cases hk : FiniteDimensional 𝕜 T.ker
    · have hfred : T.IsFredholm :=
        ⟨hl.isStrictMap, hl.isClosed_range, hk, hl.finite_coker, hl.closedComplemented_ker⟩
      have hna : T.nullity < ⊤ := (nullity_lt_top_iff T).mpr hk
      have hnb : T.deficiency < ⊤ := (deficiency_lt_top_iff T).mpr hl.finite_coker
      rw [← ENat.natCast_toNat hna.ne, ← ENat.natCast_toNat hnb.ne] at hle
      have hnat : T.deficiency.toNat ≤ T.nullity.toNat := by exact_mod_cast hle
      rw [extendedIndex_of_isFredholm hfred]
      have hi : 0 ≤ T.index := by
        rw [index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency]
        change 0 ≤ (T.nullity.toNat : ℤ) - (T.deficiency.toNat : ℤ)
        omega
      have hr : (0 : ℝ) ≤ (T.index : ℝ) := by exact_mod_cast hi
      exact_mod_cast hr
    · rw [(extendedIndex_eq_top_iff T).mpr ⟨hk, hl.finite_coker⟩]; exact le_top

private lemma closedComplemented_map_equiv {K : Submodule 𝕜 E} (hK : K.ClosedComplemented)
    (e : E ≃L[𝕜] G) : (K.map (e : E →ₗ[𝕜] G)).ClosedComplemented := by
  obtain ⟨P, hP⟩ := hK
  let eK : K →L[𝕜] K.map (e : E →ₗ[𝕜] G) :=
    { toLinearMap := (e.toLinearEquiv.submoduleMap K).toLinearMap
      cont := (e.continuous.comp continuous_subtypeVal).subtype_mk _ }
  refine ⟨eK.comp (P.comp (e.symm : G →L[𝕜] E)), fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := x.property
  apply Subtype.ext
  have hyx : e.symm (x : G) = y := by rw [← hxy]; exact e.symm_apply_apply y
  change e (P (e.symm x)) = x
  rw [hyx, hP ⟨y, hy⟩]
  exact hxy

/-- Postcomposing an upper semi-Fredholm operator with an equivalence preserves $\Phi_+$. -/
theorem IsUpperSemiFredholm.equiv_comp {T : E →L[𝕜] F} (hT : T.IsUpperSemiFredholm)
    (e : F ≃L[𝕜] G) : ((e : F →L[𝕜] G).comp T).IsUpperSemiFredholm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Topology.IsStrictMap (fun x ↦ e (T x))
    exact e.toHomeomorph.comp_isStrictMap_iff.mpr hT.isStrictMap
  · rw [toLinearMap_comp, LinearMap.range_comp]
    simpa [Submodule.map_coe] using e.isClosed_image.2 hT.isClosed_range
  · rw [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      LinearEquiv.ker_comp]
    exact hT.finite_ker
  · rw [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      LinearEquiv.ker_comp]
    exact hT.closedComplemented_ker

/-- Precomposing an upper semi-Fredholm operator with an equivalence preserves $\Phi_+$. -/
theorem IsUpperSemiFredholm.comp_equiv {T : E →L[𝕜] F} (hT : T.IsUpperSemiFredholm)
    (e : G ≃L[𝕜] E) : (T.comp (e : G →L[𝕜] E)).IsUpperSemiFredholm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Topology.IsStrictMap (fun x ↦ T (e x))
    exact e.toHomeomorph.isStrictMap_comp_iff.mpr hT.isStrictMap
  · simpa using hT.isClosed_range
  · rw [toLinearMap_comp, LinearMap.ker_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      Submodule.comap_equiv_eq_map_symm]
    have := hT.finite_ker
    exact (e.symm.submoduleMap _).finiteDimensional
  · rw [toLinearMap_comp, LinearMap.ker_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      Submodule.comap_equiv_eq_map_symm]
    exact closedComplemented_map_equiv hT.closedComplemented_ker e.symm

/-- Postcomposing a lower semi-Fredholm operator with an equivalence preserves $\Phi_-$. -/
theorem IsLowerSemiFredholm.equiv_comp {T : E →L[𝕜] F} (hT : T.IsLowerSemiFredholm)
    (e : F ≃L[𝕜] G) : ((e : F →L[𝕜] G).comp T).IsLowerSemiFredholm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Topology.IsStrictMap (fun x ↦ e (T x))
    exact e.toHomeomorph.comp_isStrictMap_iff.mpr hT.isStrictMap
  · rw [toLinearMap_comp, LinearMap.range_comp]
    simpa [Submodule.map_coe] using e.isClosed_image.2 hT.isClosed_range
  · rw [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      LinearMap.range_comp]
    have := hT.finite_coker
    exact (Submodule.Quotient.equiv _ _ e.toLinearEquiv rfl).finiteDimensional
  · rw [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      LinearEquiv.ker_comp]
    exact hT.closedComplemented_ker

/-- Precomposing a lower semi-Fredholm operator with an equivalence preserves $\Phi_-$. -/
theorem IsLowerSemiFredholm.comp_equiv {T : E →L[𝕜] F} (hT : T.IsLowerSemiFredholm)
    (e : G ≃L[𝕜] E) : (T.comp (e : G →L[𝕜] E)).IsLowerSemiFredholm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Topology.IsStrictMap (fun x ↦ T (e x))
    exact e.toHomeomorph.isStrictMap_comp_iff.mpr hT.isStrictMap
  · simpa using hT.isClosed_range
  · simpa using hT.finite_coker
  · rw [toLinearMap_comp, LinearMap.ker_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      Submodule.comap_equiv_eq_map_symm]
    exact closedComplemented_map_equiv hT.closedComplemented_ker e.symm

/-- Postcomposing with a continuous linear equivalence preserves nullity. -/
theorem nullity_equiv_comp (T : E →L[𝕜] F) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).nullity = T.nullity := by
  rw [nullity_def, nullity_def, LinearMap.nullity_def, LinearMap.nullity_def, toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearEquiv.ker_comp]

/-- Precomposing with a continuous linear equivalence preserves nullity. -/
theorem nullity_comp_equiv (T : E →L[𝕜] F) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).nullity = T.nullity := by
  rw [nullity_def, nullity_def, LinearMap.nullity_def, LinearMap.nullity_def, toLinearMap_comp,
    LinearMap.ker_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    Submodule.comap_equiv_eq_map_symm]
  have h1 := congrArg Cardinal.toENat
    (e.symm.toLinearEquiv.submoduleMap (LinearMap.ker (T : E →ₗ[𝕜] F))).lift_rank_eq
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h1
  exact h1.symm

/-- Postcomposing with a continuous linear equivalence preserves deficiency. -/
theorem deficiency_equiv_comp (T : E →L[𝕜] F) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).deficiency = T.deficiency := by
  rw [deficiency_def, deficiency_def, LinearMap.deficiency_def, LinearMap.deficiency_def,
    toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearMap.range_comp]
  let eqv := Submodule.Quotient.equiv (LinearMap.range (T : E →ₗ[𝕜] F))
    (Submodule.map (e.toLinearEquiv : F →ₗ[𝕜] G) (LinearMap.range (T : E →ₗ[𝕜] F)))
    e.toLinearEquiv rfl
  have h1 := congrArg Cardinal.toENat eqv.lift_rank_eq
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h1
  exact h1.symm

/-- Precomposing with a continuous linear equivalence preserves deficiency. -/
theorem deficiency_comp_equiv (T : E →L[𝕜] F) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).deficiency = T.deficiency := by
  rw [deficiency_def, deficiency_def, LinearMap.deficiency_def, LinearMap.deficiency_def,
    toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearMap.range_comp_of_range_eq_top _ e.toLinearEquiv.range]

/-- Postcomposing a semi-Fredholm operator with an equivalence preserves semi-Fredholmness. -/
theorem IsSemiFredholm.equiv_comp {T : E →L[𝕜] F} (hT : T.IsSemiFredholm) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).IsSemiFredholm :=
  hT.elim (fun h ↦ (h.equiv_comp e).isSemiFredholm) (fun h ↦ (h.equiv_comp e).isSemiFredholm)

/-- Precomposing a semi-Fredholm operator with an equivalence preserves semi-Fredholmness. -/
theorem IsSemiFredholm.comp_equiv {T : E →L[𝕜] F} (hT : T.IsSemiFredholm) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).IsSemiFredholm :=
  hT.elim (fun h ↦ (h.comp_equiv e).isSemiFredholm) (fun h ↦ (h.comp_equiv e).isSemiFredholm)

/-- Postcomposing an upper semi-Weyl operator with an equivalence preserves $\Phi_+^-$. -/
theorem IsUpperSemiWeyl.equiv_comp {T : E →L[𝕜] F} (hT : T.IsUpperSemiWeyl) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).IsUpperSemiWeyl := by
  rw [isUpperSemiWeyl_iff_nullity_le_deficiency] at hT ⊢
  rw [nullity_equiv_comp, deficiency_equiv_comp]
  exact ⟨hT.1.equiv_comp e, hT.2⟩

/-- Precomposing an upper semi-Weyl operator with an equivalence preserves $\Phi_+^-$. -/
theorem IsUpperSemiWeyl.comp_equiv {T : E →L[𝕜] F} (hT : T.IsUpperSemiWeyl) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).IsUpperSemiWeyl := by
  rw [isUpperSemiWeyl_iff_nullity_le_deficiency] at hT ⊢
  rw [nullity_comp_equiv, deficiency_comp_equiv]
  exact ⟨hT.1.comp_equiv e, hT.2⟩

/-- Postcomposing a lower semi-Weyl operator with an equivalence preserves $\Phi_-^+$. -/
theorem IsLowerSemiWeyl.equiv_comp {T : E →L[𝕜] F} (hT : T.IsLowerSemiWeyl) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).IsLowerSemiWeyl := by
  rw [isLowerSemiWeyl_iff_deficiency_le_nullity] at hT ⊢
  rw [nullity_equiv_comp, deficiency_equiv_comp]
  exact ⟨hT.1.equiv_comp e, hT.2⟩

/-- Precomposing a lower semi-Weyl operator with an equivalence preserves $\Phi_-^+$. -/
theorem IsLowerSemiWeyl.comp_equiv {T : E →L[𝕜] F} (hT : T.IsLowerSemiWeyl) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).IsLowerSemiWeyl := by
  rw [isLowerSemiWeyl_iff_deficiency_le_nullity] at hT ⊢
  rw [nullity_comp_equiv, deficiency_comp_equiv]
  exact ⟨hT.1.comp_equiv e, hT.2⟩

/-- Postcomposing with a continuous linear equivalence preserves extended index. -/
theorem extendedIndex_equiv_comp (T : E →L[𝕜] F) (e : F ≃L[𝕜] G) :
    ((e : F →L[𝕜] G).comp T).extendedIndex = T.extendedIndex := by
  classical
  have hker : FiniteDimensional 𝕜 ((e : F →L[𝕜] G).comp T).ker ↔ FiniteDimensional 𝕜 T.ker := by
    rw [← nullity_lt_top_iff, nullity_equiv_comp, nullity_lt_top_iff]
  have hcoker : ((e : F →L[𝕜] G).comp T).range.CoFG ↔ T.range.CoFG := by
    rw [← deficiency_lt_top_iff, deficiency_equiv_comp, deficiency_lt_top_iff]
  by_cases hk : FiniteDimensional 𝕜 T.ker <;> by_cases hc : T.range.CoFG
  · rw [extendedIndex_of_finite_ker_coker (hker.mpr hk) (hcoker.mpr hc),
      extendedIndex_of_finite_ker_coker hk hc, index_equiv_comp]
  · rw [(extendedIndex_eq_bot_iff _).mpr ⟨hker.mpr hk, mt hcoker.mp hc⟩,
      (extendedIndex_eq_bot_iff T).mpr ⟨hk, hc⟩]
  · rw [(extendedIndex_eq_top_iff _).mpr ⟨mt hker.mp hk, hcoker.mpr hc⟩,
      (extendedIndex_eq_top_iff T).mpr ⟨hk, hc⟩]
  · have hk' : ¬ FiniteDimensional 𝕜 ((e : F →L[𝕜] G).comp T).ker := mt hker.mp hk
    have hc' : ¬ ((e : F →L[𝕜] G).comp T).range.CoFG := mt hcoker.mp hc
    rw [extendedIndex_def, extendedIndex_def, ite_eq_right hk', ite_eq_right hc', ite_eq_right hk,
      ite_eq_right hc]

/-- Precomposing with a continuous linear equivalence preserves extended index. -/
theorem extendedIndex_comp_equiv (T : E →L[𝕜] F) (e : G ≃L[𝕜] E) :
    (T.comp (e : G →L[𝕜] E)).extendedIndex = T.extendedIndex := by
  classical
  have hker : FiniteDimensional 𝕜 (T.comp (e : G →L[𝕜] E)).ker ↔ FiniteDimensional 𝕜 T.ker := by
    rw [← nullity_lt_top_iff, nullity_comp_equiv, nullity_lt_top_iff]
  have hcoker : (T.comp (e : G →L[𝕜] E)).range.CoFG ↔ T.range.CoFG := by
    rw [← deficiency_lt_top_iff, deficiency_comp_equiv, deficiency_lt_top_iff]
  by_cases hk : FiniteDimensional 𝕜 T.ker <;> by_cases hc : T.range.CoFG
  · rw [extendedIndex_of_finite_ker_coker (hker.mpr hk) (hcoker.mpr hc),
      extendedIndex_of_finite_ker_coker hk hc, index_comp_equiv]
  · rw [(extendedIndex_eq_bot_iff _).mpr ⟨hker.mpr hk, mt hcoker.mp hc⟩,
      (extendedIndex_eq_bot_iff T).mpr ⟨hk, hc⟩]
  · rw [(extendedIndex_eq_top_iff _).mpr ⟨mt hker.mp hk, hcoker.mpr hc⟩,
      (extendedIndex_eq_top_iff T).mpr ⟨hk, hc⟩]
  · have hk' : ¬ FiniteDimensional 𝕜 (T.comp (e : G →L[𝕜] E)).ker := mt hker.mp hk
    have hc' : ¬ (T.comp (e : G →L[𝕜] E)).range.CoFG := mt hcoker.mp hc
    rw [extendedIndex_def, extendedIndex_def, ite_eq_right hk', ite_eq_right hc', ite_eq_right hk,
      ite_eq_right hc]

end OperatorClassesDefs

section HilbertOperatorClasses

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- On Hilbert spaces, $T$ is left invertible if and only if $T$ is injective with closed range. -/
theorem isLeftInvertible_iff_injective_and_isClosed_range (T : E →L[𝕜] F) :
    T.IsLeftInvertible ↔ Function.Injective T ∧ IsClosed (T.range : Set F) := by
  refine ⟨fun hT ↦ ⟨hT.injective, ?_⟩, fun ⟨hinj, hclosed⟩ ↦ ?_⟩
  · obtain ⟨L, hL⟩ := hT
    have hrange : (T.range : Set F) = ((ContinuousLinearMap.id 𝕜 F - T.comp L).ker : Set F) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply,
        id_apply, comp_apply, sub_eq_zero]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨L y, hy.symm⟩⟩
      rw [← hx]
      simpa using congrArg T (DFunLike.congr_fun hL x).symm
    rw [hrange]
    exact (ContinuousLinearMap.id 𝕜 F - T.comp L).isClosed_ker
  · have : CompleteSpace T.range := hclosed.completeSpace_coe
    let e : E ≃L[𝕜] T.range :=
      (LinearEquiv.ofInjective (T : E →ₗ[𝕜] F) hinj).toContinuousLinearEquivOfContinuous
        (T.continuous.subtype_mk _)
    refine ⟨(e.symm : T.range →L[𝕜] E).comp T.range.orthogonalProjectionOnto, ?_⟩
    ext x
    have hx : T.range.orthogonalProjectionOnto (T x) = ⟨T x, ⟨x, rfl⟩⟩ :=
      Subtype.ext (by
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x))
    have he : e x = ⟨T x, ⟨x, rfl⟩⟩ := Subtype.ext rfl
    simp only [comp_apply, id_apply, hx, ← he, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]

/-- On Hilbert spaces, $T$ is left invertible iff $T \in \Phi_+(E, F)$ with $\alpha(T) = 0$. -/
theorem isLeftInvertible_iff_isUpperSemiFredholm_and_nullity_eq_zero (T : E →L[𝕜] F) :
    T.IsLeftInvertible ↔ T.IsUpperSemiFredholm ∧ T.nullity = 0 := by
  rw [isLeftInvertible_iff_injective_and_isClosed_range,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker, nullity_eq_zero_iff]
  have hinj : Function.Injective T ↔ T.ker = ⊥ :=
    (LinearMap.ker_eq_bot (f := (T : E →ₗ[𝕜] F))).symm
  rw [hinj]
  refine ⟨fun ⟨hk, hc⟩ ↦ ⟨⟨hc, by rw [hk]; infer_instance⟩, hk⟩, fun ⟨⟨hc, _⟩, hk⟩ ↦ ⟨hk, hc⟩⟩

/-- Every left-invertible operator between Hilbert spaces is upper semi-Weyl. -/
theorem IsLeftInvertible.isUpperSemiWeyl {T : E →L[𝕜] F} (hT : T.IsLeftInvertible) :
    T.IsUpperSemiWeyl := by
  obtain ⟨hu, h0⟩ := (isLeftInvertible_iff_isUpperSemiFredholm_and_nullity_eq_zero T).mp hT
  exact (isUpperSemiWeyl_iff_nullity_le_deficiency T).mpr ⟨hu, h0.symm ▸ zero_le⟩

/-- On Hilbert spaces, $T$ is right invertible if and only if $T$ is surjective. -/
theorem isRightInvertible_iff_surjective (T : E →L[𝕜] F) :
    T.IsRightInvertible ↔ Function.Surjective T := by
  refine ⟨IsRightInvertible.surjective, fun hsurj ↦ ?_⟩
  have hrange : T.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hclosed : IsClosed (T.range : Set F) := by rw [hrange]; exact isClosed_univ
  let e : T.kerᗮ ≃L[𝕜] T.range := T.orthogonalKerEquivRange hclosed
  let q : F →L[𝕜] T.range :=
    { toFun := fun y ↦ ⟨y, hrange ▸ Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id.subtype_mk _ }
  refine ⟨T.kerᗮ.subtypeL.comp ((e.symm : T.range →L[𝕜] T.kerᗮ).comp q), ?_⟩
  ext y
  simp [e, q]

/-- On Hilbert spaces, $T$ is right invertible iff $T \in \Phi_-(E, F)$ with $\beta(T) = 0$. -/
theorem isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero (T : E →L[𝕜] F) :
    T.IsRightInvertible ↔ T.IsLowerSemiFredholm ∧ T.deficiency = 0 := by
  rw [isRightInvertible_iff_surjective, isLowerSemiFredholm_iff_cofg_range, deficiency_eq_zero_iff]
  have hsurj : Function.Surjective T ↔ T.range = ⊤ :=
    (LinearMap.range_eq_top (f := (T : E →ₗ[𝕜] F))).symm
  rw [hsurj]
  refine ⟨fun hr ↦ ⟨by rw [hr]; exact Submodule.CoFG.top, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩

/-- Every right-invertible operator between Hilbert spaces is lower semi-Weyl. -/
theorem IsRightInvertible.isLowerSemiWeyl {T : E →L[𝕜] F} (hT : T.IsRightInvertible) :
    T.IsLowerSemiWeyl := by
  obtain ⟨hl, h0⟩ := (isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero T).mp hT
  exact (isLowerSemiWeyl_iff_deficiency_le_nullity T).mpr ⟨hl, h0.symm ▸ zero_le⟩

/-- Compact perturbation invariance of semi-Fredholm operators on Hilbert spaces. -/
theorem IsSemiFredholm.add_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.IsSemiFredholm) (hK : IsCompactOperator K) : (T + K).IsSemiFredholm :=
  hT.elim (fun h ↦ (h.add_of_isCompactOperator hK).isSemiFredholm)
    (fun h ↦ (h.add_of_isCompactOperator hK).isSemiFredholm)

/-- Compact perturbation invariance of upper semi-Weyl operators on Hilbert spaces. -/
theorem IsUpperSemiWeyl.add_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.IsUpperSemiWeyl) (hK : IsCompactOperator K) : (T + K).IsUpperSemiWeyl :=
  ⟨hT.1.add_of_isCompactOperator hK,
    (extendedIndex_add_of_isUpperSemiFredholm_of_isCompactOperator hT.1 hK).trans_le hT.2⟩

/-- Compact perturbation invariance of lower semi-Weyl operators on Hilbert spaces. -/
theorem IsLowerSemiWeyl.add_of_isCompactOperator {T K : E →L[𝕜] F}
    (hT : T.IsLowerSemiWeyl) (hK : IsCompactOperator K) : (T + K).IsLowerSemiWeyl :=
  ⟨hT.1.add_of_isCompactOperator hK,
    hT.2.trans_eq (extendedIndex_add_of_isLowerSemiFredholm_of_isCompactOperator hT.1 hK).symm⟩

/-- Hilbert-space adjoint duality: $T^* \in G_l(F, E) \iff T \in G_r(E, F)$. -/
@[grind =] theorem isLeftInvertible_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsLeftInvertible ↔ T.IsRightInvertible := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L†, ?_⟩, fun ⟨R, hR⟩ ↦ ⟨R†, ?_⟩⟩
  · have h := congrArg (fun S : F →L[𝕜] F ↦ S†) hL
    have hid : (ContinuousLinearMap.id 𝕜 F)† = ContinuousLinearMap.id 𝕜 F := by
      simpa only [one_def] using (adjoint_one (𝕜 := 𝕜) (E := F))
    simpa [adjoint_comp, adjoint_adjoint, hid] using h
  · have h := congrArg (fun S : F →L[𝕜] F ↦ S†) hR
    have hid : (ContinuousLinearMap.id 𝕜 F)† = ContinuousLinearMap.id 𝕜 F := by
      simpa only [one_def] using (adjoint_one (𝕜 := 𝕜) (E := F))
    simpa [adjoint_comp, hid] using h

/-- Hilbert-space adjoint duality: $T^* \in G_r(F, E) \iff T \in G_l(E, F)$. -/
@[grind =] theorem isRightInvertible_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsRightInvertible ↔ T.IsLeftInvertible := by
  simpa only [adjoint_adjoint] using (isLeftInvertible_adjoint_iff (T†)).symm

/-- Hilbert-space adjoint duality for semi-Fredholm operators. -/
@[grind =] theorem isSemiFredholm_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsSemiFredholm ↔ T.IsSemiFredholm := by
  rw [isSemiFredholm_iff, isSemiFredholm_iff, isUpperSemiFredholm_adjoint_iff,
    isLowerSemiFredholm_adjoint_iff, or_comm]

/-- Hilbert-space adjoint duality: $T^* \in \Phi_+^-(F, E) \iff T \in \Phi_-^+(E, F)$. -/
@[grind =] theorem isUpperSemiWeyl_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsUpperSemiWeyl ↔ T.IsLowerSemiWeyl := by
  rw [isUpperSemiWeyl_iff, isLowerSemiWeyl_iff, isUpperSemiFredholm_adjoint_iff]
  refine ⟨fun ⟨hl, hle⟩ ↦ ⟨hl, ?_⟩, fun ⟨hl, hge⟩ ↦ ⟨hl, ?_⟩⟩
  · rw [extendedIndex_adjoint T hl.isClosed_range] at hle
    exact EReal.neg_le_zero.mp hle
  · rw [extendedIndex_adjoint T hl.isClosed_range]
    exact EReal.neg_le_zero.mpr hge

/-- Hilbert-space adjoint duality: $T^* \in \Phi_-^+(F, E) \iff T \in \Phi_+^-(E, F)$. -/
@[grind =] theorem isLowerSemiWeyl_adjoint_iff (T : E →L[𝕜] F) :
    (T†).IsLowerSemiWeyl ↔ T.IsUpperSemiWeyl := by
  simpa only [adjoint_adjoint] using (isUpperSemiWeyl_adjoint_iff (T†)).symm

omit [CompleteSpace E] in
/-- On Hilbert spaces, the deficiency of a closed-range operator equals the extended dimension of
`T.rangeᗮ`. -/
theorem deficiency_eq_toENat_rank_orthogonal_range (T : E →L[𝕜] F)
    (hclosed : IsClosed (T.range : Set F)) :
    T.deficiency = Cardinal.toENat (Module.rank 𝕜 T.rangeᗮ) := by
  have : CompleteSpace T.range := hclosed.completeSpace_coe
  rw [deficiency_def, LinearMap.deficiency_def]
  have he : (F ⧸ T.range) ≃ₗ[𝕜] T.rangeᗮ :=
    Submodule.quotientEquivOfIsCompl T.range T.rangeᗮ T.range.isCompl_orthogonal
  exact congrArg Cardinal.toENat he.rank_eq

end HilbertOperatorClasses

/-! ### 2. One-Sided, Semi-Fredholm, and Semi-Weyl Spectra -/

section SpectraDefs

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

variable (𝕜) in
/-- The **left spectrum** $\sigma_l(T) = \{\lambda \in \mathbb{K} : T - \lambda I \notin G_l\}$. -/
def leftSpectrum (T : E →L[𝕜] E) : Set 𝕜 := {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsLeftInvertible}

/-- Definitional unfolding of `ContinuousLinearMap.leftSpectrum`. -/
theorem leftSpectrum_def (T : E →L[𝕜] E) :
    leftSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsLeftInvertible} := rfl

/-- Membership characterization of `ContinuousLinearMap.leftSpectrum`. -/
@[simp, grind =] theorem mem_leftSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ leftSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsLeftInvertible := Iff.rfl

variable (𝕜) in
/-- The **right spectrum** $\sigma_r(T) = \{\lambda \in \mathbb{K} : T - \lambda I \notin G_r\}$. -/
def rightSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsRightInvertible}

/-- Definitional unfolding of `ContinuousLinearMap.rightSpectrum`. -/
theorem rightSpectrum_def (T : E →L[𝕜] E) :
    rightSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsRightInvertible} := rfl

/-- Membership characterization of `ContinuousLinearMap.rightSpectrum`. -/
@[simp, grind =] theorem mem_rightSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ rightSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsRightInvertible := Iff.rfl

variable (𝕜) in
/-- The **upper semi-Fredholm spectrum** $\sigma_{\mathrm{SF}+}(T)$. -/
def upperSemiFredholmSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsUpperSemiFredholm}

/-- Definitional unfolding of `ContinuousLinearMap.upperSemiFredholmSpectrum`. -/
theorem upperSemiFredholmSpectrum_def (T : E →L[𝕜] E) :
    upperSemiFredholmSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsUpperSemiFredholm} :=
  rfl

/-- Membership characterization of `ContinuousLinearMap.upperSemiFredholmSpectrum`. -/
@[simp, grind =] theorem mem_upperSemiFredholmSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ upperSemiFredholmSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsUpperSemiFredholm := Iff.rfl

variable (𝕜) in
/-- The **lower semi-Fredholm spectrum** $\sigma_{\mathrm{SF}-}(T)$. -/
def lowerSemiFredholmSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsLowerSemiFredholm}

/-- Definitional unfolding of `ContinuousLinearMap.lowerSemiFredholmSpectrum`. -/
theorem lowerSemiFredholmSpectrum_def (T : E →L[𝕜] E) :
    lowerSemiFredholmSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsLowerSemiFredholm} :=
  rfl

/-- Membership characterization of `ContinuousLinearMap.lowerSemiFredholmSpectrum`. -/
@[simp, grind =] theorem mem_lowerSemiFredholmSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ lowerSemiFredholmSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsLowerSemiFredholm := Iff.rfl

variable (𝕜) in
/-- The **upper semi-Weyl spectrum** $\sigma_{\mathrm{aw}}(T)$. -/
def upperSemiWeylSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsUpperSemiWeyl}

/-- Definitional unfolding of `ContinuousLinearMap.upperSemiWeylSpectrum`. -/
theorem upperSemiWeylSpectrum_def (T : E →L[𝕜] E) :
    upperSemiWeylSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsUpperSemiWeyl} := rfl

/-- Membership characterization of `ContinuousLinearMap.upperSemiWeylSpectrum`. -/
@[simp, grind =] theorem mem_upperSemiWeylSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ upperSemiWeylSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsUpperSemiWeyl := Iff.rfl

variable (𝕜) in
/-- The **lower semi-Weyl spectrum** $\sigma_{\mathrm{sw}}(T)$. -/
def lowerSemiWeylSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsLowerSemiWeyl}

/-- Definitional unfolding of `ContinuousLinearMap.lowerSemiWeylSpectrum`. -/
theorem lowerSemiWeylSpectrum_def (T : E →L[𝕜] E) :
    lowerSemiWeylSpectrum 𝕜 T = {μ : 𝕜 | ¬ (T - μ • (1 : E →L[𝕜] E)).IsLowerSemiWeyl} := rfl

/-- Membership characterization of `ContinuousLinearMap.lowerSemiWeylSpectrum`. -/
@[simp, grind =] theorem mem_lowerSemiWeylSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ lowerSemiWeylSpectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsLowerSemiWeyl := Iff.rfl

/-- `μ ∈ spectrum 𝕜 T` if and only if `T - μ • 1` is not invertible. -/
theorem mem_spectrum_iff_not_isInvertible {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ spectrum 𝕜 T ↔ ¬ (T - μ • (1 : E →L[𝕜] E)).IsInvertible := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hneg : IsUnit (μ • (1 : E →L[𝕜] E) - T) ↔ IsUnit (T - μ • (1 : E →L[𝕜] E)) := by
    rw [show μ • (1 : E →L[𝕜] E) - T = -(T - μ • (1 : E →L[𝕜] E)) by abel, IsUnit.neg_iff]
  rw [hneg]
  refine not_congr ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rw [← hu]
    exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap (u : E →L[𝕜] E) (↑u⁻¹ : E →L[𝕜] E)
      u.mul_inv u.inv_mul, rfl⟩
  · rw [← he]
    exact ⟨⟨(e : E →L[𝕜] E), (e.symm : E →L[𝕜] E), by ext; simp, by ext; simp⟩, rfl⟩

/-- $\sigma_{\mathrm{SF}+}(T) \subseteq \sigma_{\mathrm{aw}}(T)$. -/
theorem upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum (T : E →L[𝕜] E) :
    upperSemiFredholmSpectrum 𝕜 T ⊆ upperSemiWeylSpectrum 𝕜 T :=
  fun _ h hmem ↦ h hmem.isUpperSemiFredholm

/-- $\sigma_{\mathrm{SF}-}(T) \subseteq \sigma_{\mathrm{sw}}(T)$. -/
theorem lowerSemiFredholmSpectrum_subset_lowerSemiWeylSpectrum (T : E →L[𝕜] E) :
    lowerSemiFredholmSpectrum 𝕜 T ⊆ lowerSemiWeylSpectrum 𝕜 T :=
  fun _ h hmem ↦ h hmem.isLowerSemiFredholm

/-- $\sigma_l(T) \subseteq \sigma(T)$. -/
theorem leftSpectrum_subset_spectrum (T : E →L[𝕜] E) : leftSpectrum 𝕜 T ⊆ spectrum 𝕜 T :=
  fun _ h hmem ↦
    h (mem_spectrum_iff_not_isInvertible.not_left.mp (not_not.mpr hmem)).isLeftInvertible

/-- $\sigma_r(T) \subseteq \sigma(T)$. -/
theorem rightSpectrum_subset_spectrum (T : E →L[𝕜] E) : rightSpectrum 𝕜 T ⊆ spectrum 𝕜 T :=
  fun _ h hmem ↦
    h (mem_spectrum_iff_not_isInvertible.not_left.mp (not_not.mpr hmem)).isRightInvertible

/-- $\sigma(T) = \sigma_l(T) \cup \sigma_r(T)$. -/
theorem spectrum_eq_leftSpectrum_union_rightSpectrum (T : E →L[𝕜] E) :
    spectrum 𝕜 T = leftSpectrum 𝕜 T ∪ rightSpectrum 𝕜 T := by
  ext μ
  simp only [Set.mem_union, mem_spectrum_iff_not_isInvertible, mem_leftSpectrum_iff,
    mem_rightSpectrum_iff, isInvertible_iff_isLeftInvertible_and_isRightInvertible, not_and_or]

/-- $\sigma_{\mathrm{ess}}(T) = \sigma_{\mathrm{SF}+}(T) \cup \sigma_{\mathrm{SF}-}(T)$. -/
theorem essentialSpectrum_eq_upperSemiFredholmSpectrum_union_lowerSemiFredholmSpectrum
    (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 T = upperSemiFredholmSpectrum 𝕜 T ∪ lowerSemiFredholmSpectrum 𝕜 T := by
  ext μ
  simp only [Set.mem_union, mem_essentialSpectrum_iff, mem_upperSemiFredholmSpectrum_iff,
    mem_lowerSemiFredholmSpectrum_iff,
    isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm, not_and_or]

/-- $\sigma_{\mathrm{W}}(T) = \sigma_{\mathrm{aw}}(T) \cup \sigma_{\mathrm{sw}}(T)$. -/
theorem weylSpectrum_eq_upperSemiWeylSpectrum_union_lowerSemiWeylSpectrum (T : E →L[𝕜] E) :
    weylSpectrum 𝕜 T = upperSemiWeylSpectrum 𝕜 T ∪ lowerSemiWeylSpectrum 𝕜 T := by
  ext μ
  simp only [Set.mem_union, mem_weylSpectrum_iff, mem_upperSemiWeylSpectrum_iff,
    mem_lowerSemiWeylSpectrum_iff, isWeyl_iff_isUpperSemiWeyl_and_isLowerSemiWeyl, not_and_or]

end SpectraDefs

section HilbertSpectra

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- On Hilbert spaces, $\sigma_{\mathrm{aw}}(T) \subseteq \sigma_l(T)$. -/
theorem upperSemiWeylSpectrum_subset_leftSpectrum (T : E →L[𝕜] E) :
    upperSemiWeylSpectrum 𝕜 T ⊆ leftSpectrum 𝕜 T :=
  fun _ h hmem ↦ h hmem.isUpperSemiWeyl

/-- On Hilbert spaces, $\sigma_{\mathrm{sw}}(T) \subseteq \sigma_r(T)$. -/
theorem lowerSemiWeylSpectrum_subset_rightSpectrum (T : E →L[𝕜] E) :
    lowerSemiWeylSpectrum 𝕜 T ⊆ rightSpectrum 𝕜 T :=
  fun _ h hmem ↦ h hmem.isLowerSemiWeyl

/-- Compact perturbation invariance of $\sigma_{\mathrm{SF}+}(T)$. -/
theorem upperSemiFredholmSpectrum_add_of_isCompactOperator {T K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    upperSemiFredholmSpectrum 𝕜 (T + K) = upperSemiFredholmSpectrum 𝕜 T := by
  ext μ
  simp only [mem_upperSemiFredholmSpectrum_iff, add_sub_right_comm]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ h.add_of_isCompactOperator hK⟩
  have hneg : IsCompactOperator (-K : E →L[𝕜] E) := by simpa only [FunLike.coe_neg] using hK.neg
  simpa [add_assoc] using h.add_of_isCompactOperator hneg

/-- Compact perturbation invariance of $\sigma_{\mathrm{SF}-}(T)$. -/
theorem lowerSemiFredholmSpectrum_add_of_isCompactOperator {T K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    lowerSemiFredholmSpectrum 𝕜 (T + K) = lowerSemiFredholmSpectrum 𝕜 T := by
  ext μ
  simp only [mem_lowerSemiFredholmSpectrum_iff, add_sub_right_comm]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ h.add_of_isCompactOperator hK⟩
  have hneg : IsCompactOperator (-K : E →L[𝕜] E) := by simpa only [FunLike.coe_neg] using hK.neg
  simpa [add_assoc] using h.add_of_isCompactOperator hneg

/-- Compact perturbation invariance of $\sigma_{\mathrm{aw}}(T)$. -/
theorem upperSemiWeylSpectrum_add_of_isCompactOperator {T K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    upperSemiWeylSpectrum 𝕜 (T + K) = upperSemiWeylSpectrum 𝕜 T := by
  ext μ
  simp only [mem_upperSemiWeylSpectrum_iff, add_sub_right_comm]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ h.add_of_isCompactOperator hK⟩
  have hneg : IsCompactOperator (-K : E →L[𝕜] E) := by simpa only [FunLike.coe_neg] using hK.neg
  simpa [add_assoc] using h.add_of_isCompactOperator hneg

/-- Compact perturbation invariance of $\sigma_{\mathrm{sw}}(T)$. -/
theorem lowerSemiWeylSpectrum_add_of_isCompactOperator {T K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    lowerSemiWeylSpectrum 𝕜 (T + K) = lowerSemiWeylSpectrum 𝕜 T := by
  ext μ
  simp only [mem_lowerSemiWeylSpectrum_iff, add_sub_right_comm]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ h.add_of_isCompactOperator hK⟩
  have hneg : IsCompactOperator (-K : E →L[𝕜] E) := by simpa only [FunLike.coe_neg] using hK.neg
  simpa [add_assoc] using h.add_of_isCompactOperator hneg

private lemma adjoint_sub_smul_one (T : E →L[𝕜] E) (μ : 𝕜) :
    (T - μ • (1 : E →L[𝕜] E))† = T† - star μ • (1 : E →L[𝕜] E) := by
  rw [map_sub, map_smulₛₗ, starRingEnd_apply, adjoint_one]

/-- Adjoint duality: $\overline{\mu} \in \sigma_l(T^*) \iff \mu \in \sigma_r(T)$. -/
theorem star_mem_leftSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ leftSpectrum 𝕜 (T†) ↔ μ ∈ rightSpectrum 𝕜 T := by
  rw [mem_leftSpectrum_iff, mem_rightSpectrum_iff, ← adjoint_sub_smul_one,
    isLeftInvertible_adjoint_iff]

/-- Adjoint duality: $\overline{\mu} \in \sigma_r(T^*) \iff \mu \in \sigma_l(T)$. -/
theorem star_mem_rightSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ rightSpectrum 𝕜 (T†) ↔ μ ∈ leftSpectrum 𝕜 T := by
  rw [mem_rightSpectrum_iff, mem_leftSpectrum_iff, ← adjoint_sub_smul_one,
    isRightInvertible_adjoint_iff]

/-- Adjoint duality: $\overline{\mu} \in \sigma_{\mathrm{SF}+}(T^*) \iff
\mu \in \sigma_{\mathrm{SF}-}(T)$. -/
theorem star_mem_upperSemiFredholmSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ upperSemiFredholmSpectrum 𝕜 (T†) ↔ μ ∈ lowerSemiFredholmSpectrum 𝕜 T := by
  rw [mem_upperSemiFredholmSpectrum_iff, mem_lowerSemiFredholmSpectrum_iff,
    ← adjoint_sub_smul_one, isUpperSemiFredholm_adjoint_iff]

/-- Adjoint duality: $\overline{\mu} \in \sigma_{\mathrm{SF}-}(T^*) \iff
\mu \in \sigma_{\mathrm{SF}+}(T)$. -/
theorem star_mem_lowerSemiFredholmSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ lowerSemiFredholmSpectrum 𝕜 (T†) ↔ μ ∈ upperSemiFredholmSpectrum 𝕜 T := by
  rw [mem_lowerSemiFredholmSpectrum_iff, mem_upperSemiFredholmSpectrum_iff,
    ← adjoint_sub_smul_one, isLowerSemiFredholm_adjoint_iff]

/-- Adjoint duality: $\overline{\mu} \in \sigma_{\mathrm{aw}}(T^*) \iff
\mu \in \sigma_{\mathrm{sw}}(T)$. -/
theorem star_mem_upperSemiWeylSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ upperSemiWeylSpectrum 𝕜 (T†) ↔ μ ∈ lowerSemiWeylSpectrum 𝕜 T := by
  rw [mem_upperSemiWeylSpectrum_iff, mem_lowerSemiWeylSpectrum_iff, ← adjoint_sub_smul_one,
    isUpperSemiWeyl_adjoint_iff]

/-- Adjoint duality: $\overline{\mu} \in \sigma_{\mathrm{sw}}(T^*) \iff
\mu \in \sigma_{\mathrm{aw}}(T)$. -/
theorem star_mem_lowerSemiWeylSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ lowerSemiWeylSpectrum 𝕜 (T†) ↔ μ ∈ upperSemiWeylSpectrum 𝕜 T := by
  rw [mem_lowerSemiWeylSpectrum_iff, mem_upperSemiWeylSpectrum_iff, ← adjoint_sub_smul_one,
    isLowerSemiWeyl_adjoint_iff]

/-- Adjoint duality: $\overline{\mu} \in \sigma_{\mathrm{ess}}(T^*) \iff
\mu \in \sigma_{\mathrm{ess}}(T)$. -/
theorem star_mem_essentialSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ essentialSpectrum 𝕜 (T†) ↔ μ ∈ essentialSpectrum 𝕜 T := by
  rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, ← adjoint_sub_smul_one]
  exact not_congr ⟨fun h ↦ by simpa using h.adjoint, IsFredholm.adjoint⟩

/-- Adjoint duality: $\overline{\mu} \in \sigma_{\mathrm{W}}(T^*) \iff
\mu \in \sigma_{\mathrm{W}}(T)$. -/
theorem star_mem_weylSpectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ weylSpectrum 𝕜 (T†) ↔ μ ∈ weylSpectrum 𝕜 T := by
  rw [mem_weylSpectrum_iff, mem_weylSpectrum_iff, ← adjoint_sub_smul_one, isWeyl_adjoint_iff]

/-- Adjoint duality: $\overline{\mu} \in \sigma(T^*) \iff \mu \in \sigma(T)$. -/
theorem star_mem_spectrum_adjoint_iff (T : E →L[𝕜] E) (μ : 𝕜) :
    star μ ∈ spectrum 𝕜 (T†) ↔ μ ∈ spectrum 𝕜 T := by
  rw [mem_spectrum_iff_not_isInvertible, mem_spectrum_iff_not_isInvertible,
    ← adjoint_sub_smul_one, isInvertible_adjoint_iff]

end HilbertSpectra

/-! ### 3. Unitary Classification and Splitting of Separable Hilbert Spaces -/

section SeparableHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Unitary classification of separable Hilbert spaces by their extended dimension in `ℕ∞`:
if `E` and `F` are separable Hilbert spaces with
`Cardinal.toENat (Module.rank 𝕜 E) = Cardinal.toENat (Module.rank 𝕜 F)`, then `E ≃ₗᵢ[𝕜] F`. -/
theorem nonempty_linearIsometryEquiv_of_toENat_rank_eq [CompleteSpace E] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F]
    (hrank : Cardinal.toENat (Module.rank 𝕜 E) = Cardinal.toENat (Module.rank 𝕜 F)) :
    Nonempty (E ≃ₗᵢ[𝕜] F) := by
  by_cases hE : FiniteDimensional 𝕜 E
  · have hlt : Cardinal.toENat (Module.rank 𝕜 E) < ⊤ := by
      rw [Cardinal.toENat_lt_top]
      exact Module.rank_lt_aleph0 𝕜 E
    have hF : FiniteDimensional 𝕜 F := by
      rw [hrank, Cardinal.toENat_lt_top] at hlt
      exact Module.rank_lt_aleph0_iff.mp hlt
    have hfin : Module.finrank 𝕜 E = Module.finrank 𝕜 F := by
      have hE' : Cardinal.toENat (Module.rank 𝕜 E) = (Module.finrank 𝕜 E : ℕ∞) := by
        rw [← Module.finrank_eq_rank 𝕜 E]; simp
      have hF' : Cardinal.toENat (Module.rank 𝕜 F) = (Module.finrank 𝕜 F : ℕ∞) := by
        rw [← Module.finrank_eq_rank 𝕜 F]; simp
      rw [hE', hF'] at hrank
      exact_mod_cast hrank
    exact (TauCeti.nonempty_linearIsometryEquiv_iff_finrank_eq (𝕜 := 𝕜)).mpr hfin
  · have htop : Cardinal.toENat (Module.rank 𝕜 E) = ⊤ :=
      Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))
    have hF : ¬ FiniteDimensional 𝕜 F := by
      intro hfin
      have hlt : Cardinal.toENat (Module.rank 𝕜 F) < ⊤ :=
        Cardinal.toENat_lt_top.mpr (Module.rank_lt_aleph0 𝕜 F)
      rw [← hrank, htop] at hlt
      exact lt_irrefl _ hlt
    exact TauCeti.nonempty_linearIsometryEquiv_of_separableSpace_of_not_finiteDimensional hE hF

private lemma infinite_of_orthonormal_nat {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {u : ℕ → V} (hu : Orthonormal 𝕜 u) : ¬ FiniteDimensional 𝕜 V := by
  intro hfin
  have hli := hu.linearIndependent
  have hle := hli.cardinal_lift_le_rank
  have hlt : Module.rank 𝕜 V < Cardinal.aleph0 := Module.rank_lt_aleph0 𝕜 V
  have hlt' : Cardinal.lift.{0} (Module.rank 𝕜 V) < Cardinal.aleph0 := by simp
  have hge : Cardinal.aleph0 ≤ Cardinal.lift.{0} (Module.rank 𝕜 V) := by
    simpa using hle
  exact hge.not_gt hlt'

/-- Every infinite-dimensional separable Hilbert space admits a closed subspace of any prescribed
extended dimension `d : ℕ∞` whose orthogonal complement is infinite-dimensional. -/
theorem exists_closed_submodule_toENat_rank_eq_and_infinite_orthogonal [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) (d : ℕ∞) :
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧
      Cardinal.toENat (Module.rank 𝕜 M) = d ∧ ¬ FiniteDimensional 𝕜 Mᗮ := by
  obtain ⟨b⟩ :=
    (TauCeti.nonempty_hilbertBasis_nat_iff (𝕜 := 𝕜) (E := E)).mpr ⟨inferInstance, hinf⟩
  cases d with
  | top =>
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun k : ℕ ↦ b (2 * k))
    let M : Submodule 𝕜 E := S.topologicalClosure
    have hM_closed : IsClosed (M : Set E) := S.isClosed_topologicalClosure
    have huM : Orthonormal 𝕜 (fun k : ℕ ↦
        (⟨b (2 * k), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩ : M)) :=
      b.orthonormal.comp (fun k ↦ 2 * k) (fun a c h ↦ by dsimp at h; omega)
    have hM_inf : ¬ FiniteDimensional 𝕜 M := infinite_of_orthonormal_nat huM
    have hmem_orth (k : ℕ) : b (2 * k + 1) ∈ Mᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      have hsub : S ≤ (Submodule.span 𝕜 {b (2 * k + 1)})ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change b (2 * j) ∈ (Submodule.span 𝕜 {b (2 * k + 1)})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact b.orthonormal.2 (by omega)
      have hcl : M ≤ (Submodule.span 𝕜 {b (2 * k + 1)})ᗮ :=
        S.topologicalClosure_minimal hsub (Submodule.isClosed_orthogonal _)
      have h0 : ⟪b (2 * k + 1), x⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right (u := b (2 * k + 1)) (v := x)).mp
          (hcl hx)
      rw [← inner_conj_symm, h0, map_zero]
    have huO : Orthonormal 𝕜 (fun k : ℕ ↦ (⟨b (2 * k + 1), hmem_orth k⟩ : Mᗮ)) :=
      b.orthonormal.comp (fun k ↦ 2 * k + 1) (fun a c h ↦ by dsimp at h; omega)
    refine ⟨M, hM_closed, ?_, infinite_of_orthonormal_nat huO⟩
    exact Cardinal.toENat_eq_top.mpr (not_lt.mp (by rwa [Module.rank_lt_aleph0_iff]))
  | coe n =>
    let M : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun i : Fin n ↦ b i.val)
    have : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    have hM_closed : IsClosed (M : Set E) := Submodule.isClosed_of_finiteDimensional M
    have hli : LinearIndependent 𝕜 (fun i : Fin n ↦ b i.val) :=
      (b.orthonormal.comp Fin.val Fin.val_injective).linearIndependent
    have hrankM : Module.finrank 𝕜 M = n := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hmem_orth (k : ℕ) : b (n + k) ∈ Mᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      have hsub : M ≤ (Submodule.span 𝕜 {b (n + k)})ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change b i.val ∈ (Submodule.span 𝕜 {b (n + k)})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact b.orthonormal.2 (by omega)
      have h0 : ⟪b (n + k), x⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right (u := b (n + k)) (v := x)).mp
          (hsub hx)
      rw [← inner_conj_symm, h0, map_zero]
    have huO : Orthonormal 𝕜 (fun k : ℕ ↦ (⟨b (n + k), hmem_orth k⟩ : Mᗮ)) :=
      b.orthonormal.comp (fun k ↦ n + k) (fun a c h ↦ by dsimp at h; omega)
    refine ⟨M, hM_closed, ?_, infinite_of_orthonormal_nat huO⟩
    rw [← Module.finrank_eq_rank 𝕜 M, hrankM]; simp

end SeparableHilbert

/-! ### 4. Hilbert-Space Characterization of Non-Compact Operators -/

section NonCompactHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma norm_sum_sq_of_pairwise_inner_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {ι : Type*} (s : Finset ι) (f : ι → V)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : ⟪f a, ∑ i ∈ t, f i⟫_𝕜 = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        horth a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ t, f i) hinner
    have hih := ih fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [sq, sq]
    rw [sq] at hih
    linarith

omit [CompleteSpace E] in
private lemma exists_pos_forall_finiteDimensional_exists_unit_norm_ge {T : E →L[𝕜] F}
    (hnc : ¬ IsCompactOperator T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Submodule 𝕜 E, FiniteDimensional 𝕜 V →
      ∃ u ∈ Vᗮ, ‖u‖ = 1 ∧ δ ≤ ‖T u‖ := by
  by_contra hno
  push Not at hno
  have hcl : IsClosed {S : E →L[𝕜] F | IsCompactOperator S} :=
    isClosed_setOfPred_isCompactOperator
  refine hnc ((Metric.mem_of_closed' hcl).mpr fun ε hε ↦ ?_)
  obtain ⟨V, hVfin, hVbound⟩ := hno (ε / 2) (half_pos hε)
  have : FiniteDimensional 𝕜 V := hVfin
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let R : E →L[𝕜] F := T.comp V.starProjection
  have hR_comp : IsCompactOperator R := by
    apply LinearMap.HasFiniteRange.isCompactOperator
    rw [LinearMap.HasFiniteRange, toLinearMap_comp, LinearMap.range_comp,
      Submodule.fg_iff_finiteDimensional]
    have hsub : LinearMap.range (V.starProjection : E →ₗ[𝕜] E) ≤ V := by
      rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem V x
    have : FiniteDimensional 𝕜 (LinearMap.range (V.starProjection : E →ₗ[𝕜] E)) :=
      Submodule.finiteDimensional_of_le hsub
    infer_instance
  refine ⟨R, hR_comp, ?_⟩
  rw [dist_eq_norm]
  have hle : ‖T - R‖ ≤ ε / 2 := by
    refine opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
    set w : E := x - V.starProjection x
    have hw_mem : w ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hw_norm : ‖w‖ ≤ ‖x‖ := by
      have horth : ⟪V.starProjection x, w⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal _ _).mp hw_mem _ (Submodule.starProjection_apply_mem V x)
      have hpyth : ‖V.starProjection x + w‖ * ‖V.starProjection x + w‖ =
          ‖V.starProjection x‖ * ‖V.starProjection x‖ + ‖w‖ * ‖w‖ :=
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      have hsum : V.starProjection x + w = x := by simp [w]
      rw [hsum] at hpyth
      have hsq : ‖w‖ * ‖w‖ ≤ ‖x‖ * ‖x‖ := by nlinarith [mul_self_nonneg ‖V.starProjection x‖]
      nlinarith [norm_nonneg w, norm_nonneg x]
    have hTRx : (T - R) x = T w := by simp [R, w, map_sub]
    rw [hTRx]
    by_cases hw0 : w = 0
    · rw [hw0, map_zero, norm_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : E := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
      have hu_mem : u ∈ Vᗮ := Vᗮ.smul_mem _ hw_mem
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hTu : ‖T u‖ < ε / 2 := hVbound u hu_mem hu_norm
      have hTw : ‖T w‖ = ‖w‖ * ‖T u‖ := by
        simp only [u, map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hw_pos]
        field_simp [hw_pos.ne']
      calc ‖T w‖ = ‖w‖ * ‖T u‖ := hTw
        _ ≤ ‖w‖ * (ε / 2) := mul_le_mul_of_nonneg_left hTu.le (norm_nonneg w)
        _ ≤ ‖x‖ * (ε / 2) := mul_le_mul_of_nonneg_right hw_norm (half_pos hε).le
        _ = (ε / 2) * ‖x‖ := mul_comm _ _
  linarith

/-- For any non-compact bounded operator $T \colon E \to F$ between Hilbert spaces, there exist
$\delta > 0$ and an orthonormal sequence $(e_n)_{n \in \mathbb{N}}$ in $E$ such that
$(T e_n)_{n \in \mathbb{N}}$ is pairwise orthogonal in $F$ and $\|T e_n\| \ge \delta$ for all
$n \in \mathbb{N}$. -/
theorem exists_orthonormal_seq_pairwise_ortho_apply_of_not_isCompactOperator {T : E →L[𝕜] F}
    (hnc : ¬ IsCompactOperator T) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℕ → E, Orthonormal 𝕜 e ∧
      Pairwise (fun m n ↦ ⟪T (e m), T (e n)⟫_𝕜 = 0) ∧ ∀ n, δ ≤ ‖T (e n)‖ := by
  classical
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_forall_finiteDimensional_exists_unit_norm_ge hnc
  let Data (n : ℕ) :=
    { u : Fin n → E // Orthonormal 𝕜 u ∧
      Pairwise (fun i j ↦ ⟪T (u i), T (u j)⟫_𝕜 = 0) ∧ ∀ i, δ ≤ ‖T (u i)‖ }
  have hinit : Data 0 := ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0,
    fun i ↦ i.elim0⟩
  have hnext : ∀ n (d : Data n), ∃ d' : Data (n + 1), ∀ i : Fin n, d'.val i.castSucc = d.val i := by
    intro n ⟨u, hu_ortho, hu_Tortho, hu_ge⟩
    let V : Submodule 𝕜 E :=
      Submodule.span 𝕜 (Set.range u) ⊔
        Submodule.span 𝕜 (Set.range fun i : Fin n ↦ (T†) (T (u i)))
    have hVfin : FiniteDimensional 𝕜 V := by
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range u)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun i : Fin n ↦ (T†) (T (u i)))) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
      infer_instance
    obtain ⟨w, hwV, hw_norm, hw_ge⟩ := hstep V hVfin
    have hw_orth_u (i : Fin n) : ⟪u i, w⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal _ _).mp hwV (u i)
        (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
    have hw_orth_Tu (i : Fin n) : ⟪T (u i), T w⟫_𝕜 = 0 := by
      rw [← T.adjoint_inner_left]
      exact (Submodule.mem_orthogonal _ _).mp hwV ((T†) (T (u i)))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
    let v : Fin (n + 1) → E := Fin.snoc (α := fun _ ↦ E) u w
    have hv_cast (i : Fin n) : v i.castSucc = u i := by simp [v]
    have hv_last : v (Fin.last n) = w := by simp [v]
    refine ⟨⟨v, ?_, ?_, ?_⟩, hv_cast⟩
    · refine ⟨fun k ↦ Fin.lastCases (by rw [hv_last]; exact hw_norm)
          (fun i ↦ by rw [hv_cast]; exact hu_ortho.1 i) k,
        fun i j hij ↦ ?_⟩
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro h; exact absurd rfl h
      · intro _
        rw [hv_last, hv_cast, ← inner_conj_symm, hw_orth_u j', map_zero]
      · intro _
        rw [hv_cast, hv_last]
        exact hw_orth_u i'
      · intro h
        rw [hv_cast, hv_cast]
        exact hu_ortho.2 (fun h' ↦ h (congrArg Fin.castSucc h'))
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro h; exact absurd rfl h
      · intro _
        rw [hv_last, hv_cast, ← inner_conj_symm, hw_orth_Tu j', map_zero]
      · intro _
        rw [hv_cast, hv_last]
        exact hw_orth_Tu i'
      · intro h
        rw [hv_cast, hv_cast]
        exact hu_Tortho (fun h' ↦ h (congrArg Fin.castSucc h'))
    · exact fun k ↦ Fin.lastCases (by rw [hv_last]; exact hw_ge)
        (fun i ↦ by rw [hv_cast]; exact hu_ge i) k
  let seq : ∀ n : ℕ, Data n :=
    fun n ↦ Nat.recOn n hinit fun k prev ↦ Classical.choose (hnext k prev)
  let e : ℕ → E := fun k ↦ (seq (k + 1)).val (Fin.last k)
  have he_agree : ∀ n (i : Fin n), (seq n).val i = e i.val := fun n ↦
    Nat.recOn n (fun i ↦ i.elim0) fun k ih i ↦ Fin.lastCases rfl
      (fun j ↦ by rw [Classical.choose_spec (hnext k (seq k)) j, ih j]; rfl) i
  refine ⟨δ, hδ, e, ⟨fun k ↦ ?_, fun m n hmn ↦ ?_⟩, fun m n hmn ↦ ?_, fun k ↦ ?_⟩
  · simpa [e] using (seq (k + 1)).property.1.1 (Fin.last k)
  · let N := max m n + 1
    have hm : m < N := Nat.lt_succ_of_le (le_max_left m n)
    have hn : n < N := Nat.lt_succ_of_le (le_max_right m n)
    have h : ⟪(seq N).val ⟨m, hm⟩, (seq N).val ⟨n, hn⟩⟫_𝕜 = 0 :=
      (seq N).property.1.2 (i := ⟨m, hm⟩) (j := ⟨n, hn⟩) (by simpa [Fin.ext_iff] using hmn)
    rw [he_agree N ⟨m, hm⟩, he_agree N ⟨n, hn⟩] at h
    exact h
  · let N := max m n + 1
    have hm : m < N := Nat.lt_succ_of_le (le_max_left m n)
    have hn : n < N := Nat.lt_succ_of_le (le_max_right m n)
    have h : ⟪T ((seq N).val ⟨m, hm⟩), T ((seq N).val ⟨n, hn⟩)⟫_𝕜 = 0 :=
      (seq N).property.2.1 (i := ⟨m, hm⟩) (j := ⟨n, hn⟩) (by simpa [Fin.ext_iff] using hmn)
    rw [he_agree N ⟨m, hm⟩, he_agree N ⟨n, hn⟩] at h
    exact h
  · simpa [e] using (seq (k + 1)).property.2.2 (Fin.last k)

/-- Between Hilbert spaces, a bounded linear operator is compact if and only if it is strictly
singular. -/
theorem isCompactOperator_iff_isStrictlySingular (T : E →L[𝕜] F) :
    IsCompactOperator T ↔ T.IsStrictlySingular := by
  refine ⟨IsCompactOperator.isStrictlySingular, fun hss ↦ ?_⟩
  by_contra hnc
  obtain ⟨δ, hδ, e, he_ortho, he_Tortho, he_ge⟩ :=
    exists_orthonormal_seq_pairwise_ortho_apply_of_not_isCompactOperator hnc
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range e)
  let M : Submodule 𝕜 E := S.topologicalClosure
  have hM_closed : IsClosed (M : Set E) := S.isClosed_topologicalClosure
  have hM_inf : ¬ Module.Finite 𝕜 M :=
    infinite_of_orthonormal_nat (u := fun n ↦
      (⟨e n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩ : M))
      he_ortho
  refine hss M hM_closed hM_inf ⟨δ, hδ, fun x ↦ ?_⟩
  have hspan : (S : Set E) ⊆ {y : E | δ * ‖y‖ ≤ ‖T y‖} := by
    intro y hy
    change δ * ‖y‖ ≤ ‖T y‖
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨c, rfl⟩ := hy
    have hnorm_y : ‖∑ i ∈ c.support, c i • e i‖ ^ 2 = ∑ i ∈ c.support, ‖c i‖ ^ 2 := by
      rw [norm_sum_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, he_ortho.1 i, mul_one]
      · intro i _ j _ hij
        rw [inner_smul_left, inner_smul_right, he_ortho.2 hij, mul_zero, mul_zero]
    have hnorm_Ty : ‖T (∑ i ∈ c.support, c i • e i)‖ ^ 2 =
        ∑ i ∈ c.support, ‖c i‖ ^ 2 * ‖T (e i)‖ ^ 2 := by
      rw [map_sum, norm_sum_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, norm_smul, mul_pow]
      · intro i _ j _ hij
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right, he_Tortho hij, mul_zero,
          mul_zero]
    have hsq : (δ * ‖∑ i ∈ c.support, c i • e i‖) ^ 2 ≤ ‖T (∑ i ∈ c.support, c i • e i)‖ ^ 2 := by
      rw [mul_pow, hnorm_y, hnorm_Ty, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (δ ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (he_ge i) 2) (sq_nonneg _)
    have hsum_eq : ∑ i ∈ c.support, c i • e i = c.sum fun i a ↦ a • e i := rfl
    rw [← hsum_eq]
    nlinarith [norm_nonneg (T (∑ i ∈ c.support, c i • e i)),
      mul_nonneg hδ.le (norm_nonneg (∑ i ∈ c.support, c i • e i))]
  exact closure_minimal hspan
    (isClosed_le (continuous_const.mul continuous_norm)
        (continuous_norm.comp T.continuous)) x.property

end NonCompactHilbert

/-! ### 5. Shift Witnesses -/

section ShiftWitnesses

/-- `lpDoubleShift` is left invertible on `ℓ²(ℕ × ℕ, ℂ)`. -/
theorem isLeftInvertible_lpDoubleShift : lpDoubleShift.IsLeftInvertible :=
  (isLeftInvertible_iff_isUpperSemiFredholm_and_nullity_eq_zero lpDoubleShift).mpr
    ⟨isUpperSemiFredholm_lpDoubleShift, nullity_lpDoubleShift⟩

/-- `lpDoubleShift` is upper semi-Weyl on `ℓ²(ℕ × ℕ, ℂ)`. -/
theorem isUpperSemiWeyl_lpDoubleShift : lpDoubleShift.IsUpperSemiWeyl :=
  isLeftInvertible_lpDoubleShift.isUpperSemiWeyl

/-- `lpDoubleShift` is not right invertible on `ℓ²(ℕ × ℕ, ℂ)`. -/
theorem not_isRightInvertible_lpDoubleShift : ¬ lpDoubleShift.IsRightInvertible := fun h ↦
  not_isFredholm_lpDoubleShift
    ((isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
      ⟨isUpperSemiFredholm_lpDoubleShift,
        (isRightInvertible_iff_isLowerSemiFredholm_and_deficiency_eq_zero _).mp h |>.1⟩)

/-- The adjoint `lpDoubleShift†` is right invertible on `ℓ²(ℕ × ℕ, ℂ)`. -/
theorem isRightInvertible_adjoint_lpDoubleShift : (lpDoubleShift†).IsRightInvertible :=
  (isRightInvertible_adjoint_iff lpDoubleShift).mpr isLeftInvertible_lpDoubleShift

/-- The adjoint `lpDoubleShift†` is lower semi-Weyl on `ℓ²(ℕ × ℕ, ℂ)`. -/
theorem isLowerSemiWeyl_adjoint_lpDoubleShift : (lpDoubleShift†).IsLowerSemiWeyl :=
  (isLowerSemiWeyl_adjoint_iff lpDoubleShift).mpr isUpperSemiWeyl_lpDoubleShift

/-- The adjoint `lpDoubleShift†` is not left invertible on `ℓ²(ℕ × ℕ, ℂ)`. -/
theorem not_isLeftInvertible_adjoint_lpDoubleShift : ¬ (lpDoubleShift†).IsLeftInvertible := by
  rw [isLeftInvertible_adjoint_iff]; exact not_isRightInvertible_lpDoubleShift

end ShiftWitnesses

end
end ContinuousLinearMap
