module

public import PaperLib.Analysis.Normed.LipschitzFreeP.PMetricSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Linear Isomorphic Embeddings, Crude Finite Representability, and Basis Perturbation Stability

Quantitative linear isomorphic embeddings, crude finite representability, and finite-dimensional
basis perturbation stability for real `p`-normed and `p`-Banach spaces (`0 < p ≤ 1`):
1. **Linear isomorphic embeddings** (`PaperLib.NormedSpace.IsLinearIsomorphicEmbeddingWith`,
   `PaperLib.NormedSpace.IsSubmoduleLinearEmbeddingWith`): two-sided bounds
   `a * ‖x‖ ≤ ‖T x‖ ≤ b * ‖x‖` (`0 < a, b`, `b / a ≤ C`) on ambient spaces and submodules, with
   monotonicity, `1 ≤ C`, identity/inclusion, injectivity, composition (`C₁ * C₂`), rescaling,
   and `LinearIsometry` / `SeminormedAddCommGroup` bridges.
2. **Crude finite representability** (`PaperLib.NormedSpace.IsCrudelyFinitelyRepresentableWith`,
   `PaperLib.NormedSpace.IsCrudelyFinitelyRepresentable`): reflexivity (`C = 1`), transitivity
   (`C₁ * C₂`), global embedding and subspace inheritance, and finite-dimensional characterization.
3. **Finite-dimensional basis perturbation stability**: for `0 < p ≤ 1`, `C > 1`, and linearly
   independent `b : Fin n → X` (or basis `B` of `F : Submodule ℝ X`), small perturbations `b'`
   stay linearly independent and induce a `C`-isomorphic linear embedding (`C = 2` specialized).
4. **Witnesses**: `ℝ` in `ℝ`, `EllHalfTwo` ($\ell^{1/2}_2$) perturbations, `¬` `EllHalfTwo` in `ℝ`,
   and `0 : X →ₗ[ℝ] Y`.

## Main definitions

* `PaperLib.NormedSpace.IsLinearIsomorphicEmbeddingWith`
* `PaperLib.NormedSpace.IsSubmoduleLinearEmbeddingWith`
* `PaperLib.NormedSpace.IsCrudelyFinitelyRepresentableWith`
* `PaperLib.NormedSpace.IsCrudelyFinitelyRepresentable`

## Main results

* `PaperLib.NormedSpace.IsLinearIsomorphicEmbeddingWith.comp`,
  `PaperLib.NormedSpace.IsLinearIsomorphicEmbeddingWith.smul`,
  `PaperLib.NormedSpace.IsLinearIsomorphicEmbeddingWith.injective`,
  `PaperLib.NormedSpace.IsLinearIsomorphicEmbeddingWith.of_linearIsometry`
* `PaperLib.NormedSpace.isSubmoduleLinearEmbeddingWith_iff_isLinearIsomorphicEmbeddingWith`,
  `PaperLib.NormedSpace.isLinearIsomorphicEmbeddingWith_iff_top`,
  `PaperLib.NormedSpace.IsSubmoduleLinearEmbeddingWith.comp`,
  `PaperLib.NormedSpace.IsSubmoduleLinearEmbeddingWith.comp_submodule`,
  `PaperLib.NormedSpace.IsSubmoduleLinearEmbeddingWith.injective`
* `PaperLib.NormedSpace.IsCrudelyFinitelyRepresentableWith.refl`,
  `PaperLib.NormedSpace.IsCrudelyFinitelyRepresentableWith.trans`,
  `PaperLib.NormedSpace.IsCrudelyFinitelyRepresentable.trans`,
  `PaperLib.NormedSpace.IsCrudelyFinitelyRepresentable.submodule`
* `PaperLib.NormedSpace.exists_norm_lower_bound_of_linearIndependent`,
  `PaperLib.NormedSpace.exists_linearIsomorphicEmbeddingWith_perturbation`,
  `PaperLib.NormedSpace.IsPBanachSpace.exists_linearIsomorphicEmbeddingWith_perturbation`,
  `PaperLib.NormedSpace.exists_submodule_perturbation_embedding`,
  `PaperLib.NormedSpace.exists_two_isomorphic_perturbation`,
  `PaperLib.NormedSpace.exists_submodule_two_isomorphic_perturbation`,
  `PaperLib.NormedSpace.IsPBanachSpace.exists_submodule_two_isomorphic_perturbation`
* `PaperLib.NormedSpace.isCrudelyFinitelyRepresentableWith_one_real`,
  `PaperLib.NormedSpace.isCrudelyFinitelyRepresentable_real`,
  `PaperLib.NormedSpace.exists_two_isomorphic_perturbation_ellHalfTwo`,
  `PaperLib.NormedSpace.not_isCrudelyFinitelyRepresentable_ellHalfTwo_real`,
  `PaperLib.NormedSpace.not_isLinearIsomorphicEmbeddingWith_zero`

## References

* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Lipschitz free p-spaces for 0 < p < 1*,
  Israel J. Math. **240** (2020), no. 1, 65–98, DOI `10.1007/s11856-020-2061-5`.
* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Embeddability of `ℓ_p` and bases in
  Lipschitz free p-spaces for `0 < p ≤ 1`*, J. Funct. Anal. **278** (2020), no. 4, 108354,
  DOI `10.1016/j.jfa.2019.108354`.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge Univ. Press, 1984,
  DOI `10.1017/cbo9780511662447`.
* Marek Cúth, Tomáš Raunig, *Canonical embedding of Lipschitz-free $p$-spaces*, arXiv:2311.02920
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Set
open scoped Topology

namespace PaperLib.NormedSpace

open _root_.NormedSpace

section LinearEmbedding

/-- Predicate asserting that `T : X →ₗ[ℝ] Y` is a *`C`-isomorphic linear embedding*: there exist
`a, b > 0` with `b / a ≤ C` such that `a * ‖x‖ ≤ ‖T x‖ ≤ b * ‖x‖` for every `x : X`. -/
def IsLinearIsomorphicEmbeddingWith {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] (C : ℝ) (T : X →ₗ[ℝ] Y) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b / a ≤ C ∧ ∀ x : X, a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖

theorem isLinearIsomorphicEmbeddingWith_def {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] (C : ℝ) (T : X →ₗ[ℝ] Y) :
    IsLinearIsomorphicEmbeddingWith C T = (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b / a ≤ C ∧
      ∀ x : X, a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖) := propext Iff.rfl

@[grind =] theorem isLinearIsomorphicEmbeddingWith_iff {X Y : Type*} [AddCommGroup X]
    [Module ℝ X] [Norm X] [AddCommGroup Y] [Module ℝ Y] [Norm Y] {C : ℝ} {T : X →ₗ[ℝ] Y} :
    IsLinearIsomorphicEmbeddingWith C T ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b / a ≤ C ∧
      ∀ x : X, a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖ := Iff.rfl

/-- Product-form characterization `b ≤ C * a` of `IsLinearIsomorphicEmbeddingWith`. -/
theorem isLinearIsomorphicEmbeddingWith_iff_exists_bounds {X Y : Type*} [AddCommGroup X]
    [Module ℝ X] [Norm X] [AddCommGroup Y] [Module ℝ Y] [Norm Y] {C : ℝ} {T : X →ₗ[ℝ] Y} :
    IsLinearIsomorphicEmbeddingWith C T ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ≤ C * a ∧
      ∀ x : X, a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖ := by
  rw [isLinearIsomorphicEmbeddingWith_iff]
  exact exists_congr fun a ↦ exists_congr fun _ ↦ and_congr_right fun ha ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ div_le_iff₀ ha

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]
  [AddCommGroup Y] [Module ℝ Y] [Norm Y] [AddCommGroup Z] [Module ℝ Z] [Norm Z]

/-- Every `C`-isomorphic linear embedding has `0 < C`. -/
theorem IsLinearIsomorphicEmbeddingWith.pos {C : ℝ} {T : X →ₗ[ℝ] Y}
    (h : IsLinearIsomorphicEmbeddingWith C T) : 0 < C :=
  let ⟨_, _, ha, hb, hba, _⟩ := h; (div_pos hb ha).trans_le hba

/-- Whenever `X` contains `x` with `0 < ‖x‖`, any `C`-isomorphic linear embedding has `1 ≤ C`. -/
theorem IsLinearIsomorphicEmbeddingWith.one_le {C : ℝ} {T : X →ₗ[ℝ] Y}
    (h : IsLinearIsomorphicEmbeddingWith C T) {x : X} (hx : 0 < ‖x‖) : 1 ≤ C :=
  let ⟨_, _, ha, _, hba, hT⟩ := h
  ((one_le_div ha).mpr ((mul_le_mul_iff_left₀ hx).mp ((hT x).1.trans (hT x).2))).trans hba

/-- Monotonicity of `IsLinearIsomorphicEmbeddingWith` in `C ≤ C'`. -/
theorem IsLinearIsomorphicEmbeddingWith.of_le {C C' : ℝ} {T : X →ₗ[ℝ] Y}
    (h : IsLinearIsomorphicEmbeddingWith C T) (hC : C ≤ C') :
    IsLinearIsomorphicEmbeddingWith C' T :=
  let ⟨a, b, ha, hb, hba, hT⟩ := h; ⟨a, b, ha, hb, hba.trans hC, hT⟩

/-- The identity linear map `LinearMap.id : X →ₗ[ℝ] X` is a `1`-isomorphic linear embedding. -/
theorem IsLinearIsomorphicEmbeddingWith.id :
    IsLinearIsomorphicEmbeddingWith 1 (LinearMap.id : X →ₗ[ℝ] X) :=
  ⟨1, 1, zero_lt_one, zero_lt_one, by norm_num, fun x ↦ by simp⟩

/-- Composition of `C₁`- and `C₂`-isomorphic linear embeddings is `(C₁ * C₂)`-isomorphic. -/
theorem IsLinearIsomorphicEmbeddingWith.comp {C₁ C₂ : ℝ} {T : X →ₗ[ℝ] Y} {S : Y →ₗ[ℝ] Z}
    (hS : IsLinearIsomorphicEmbeddingWith C₂ S) (hT : IsLinearIsomorphicEmbeddingWith C₁ T) :
    IsLinearIsomorphicEmbeddingWith (C₁ * C₂) (S.comp T) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hba₁, hT'⟩ := isLinearIsomorphicEmbeddingWith_iff_exists_bounds.mp hT
  obtain ⟨a₂, b₂, ha₂, hb₂, hba₂, hS'⟩ := isLinearIsomorphicEmbeddingWith_iff_exists_bounds.mp hS
  rw [isLinearIsomorphicEmbeddingWith_iff_exists_bounds]
  refine ⟨a₂ * a₁, b₂ * b₁, mul_pos ha₂ ha₁, mul_pos hb₂ hb₁,
    by linarith [mul_le_mul hba₂ hba₁ hb₁.le (mul_nonneg hS.pos.le ha₂.le)], fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hT' x).1 ha₂.le, (hS' (T x)).1],
    by linarith [mul_le_mul_of_nonneg_left (hT' x).2 hb₂.le, (hS' (T x)).2]⟩

/-- Nonzero scalar rescaling `c • T` (`c ≠ 0`) preserves `IsLinearIsomorphicEmbeddingWith C`. -/
theorem IsLinearIsomorphicEmbeddingWith.smul {C : ℝ} {T : X →ₗ[ℝ] Y}
    (h : IsLinearIsomorphicEmbeddingWith C T) (hsmul : ∀ (r : ℝ) (y : Y), ‖r • y‖ = |r| * ‖y‖)
    {c : ℝ} (hc : c ≠ 0) : IsLinearIsomorphicEmbeddingWith C (c • T) := by
  obtain ⟨a, b, ha, hb, hba, hT⟩ := isLinearIsomorphicEmbeddingWith_iff_exists_bounds.mp h
  have hcp : 0 < |c| := abs_pos.mpr hc
  rw [isLinearIsomorphicEmbeddingWith_iff_exists_bounds]
  refine ⟨|c| * a, |c| * b, mul_pos hcp ha, mul_pos hcp hb, by nlinarith, fun x ↦ ?_⟩
  simp only [LinearMap.smul_apply, hsmul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hT x).1 hcp.le],
    by linarith [mul_le_mul_of_nonneg_left (hT x).2 hcp.le]⟩

/-- Any `C`-isomorphic linear embedding from a point-separating space into `‖0‖ = 0` is
injective. -/
theorem IsLinearIsomorphicEmbeddingWith.injective {C : ℝ} {T : X →ₗ[ℝ] Y}
    (h : IsLinearIsomorphicEmbeddingWith C T) (hX : ∀ x : X, x ≠ 0 → 0 < ‖x‖)
    (hY0 : ‖(0 : Y)‖ = 0) : Function.Injective T := by
  obtain ⟨a, _, ha, _, _, hT⟩ := h
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  by_contra hne; exact not_lt_of_ge (by simpa only [hx, hY0] using (hT x).1) (mul_pos ha (hX x hne))

/-- A norm-preserving linear map `‖T x‖ = ‖x‖` is a `1`-isomorphic linear embedding. -/
theorem IsLinearIsomorphicEmbeddingWith.isometry {T : X →ₗ[ℝ] Y} (hT : ∀ x : X, ‖T x‖ = ‖x‖) :
    IsLinearIsomorphicEmbeddingWith 1 T :=
  ⟨1, 1, zero_lt_one, zero_lt_one, by norm_num, fun x ↦ by simp [hT x]⟩

/-- Every Mathlib `LinearIsometry` between real seminormed spaces is `1`-isomorphic. -/
theorem IsLinearIsomorphicEmbeddingWith.of_linearIsometry {E F : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup F] [Module ℝ F]
    (f : E →ₗᵢ[ℝ] F) : IsLinearIsomorphicEmbeddingWith 1 f.toLinearMap :=
  IsLinearIsomorphicEmbeddingWith.isometry f.norm_map

end LinearEmbedding

section SubmoduleEmbedding

/-- Predicate asserting that `T : F →ₗ[ℝ] X` on `F : Submodule ℝ Y` is a *`C`-isomorphic linear
embedding* with respect to the ambient norm on `Y`: there exist `a, b > 0` with `b / a ≤ C` such
that `a * ‖(x : Y)‖ ≤ ‖T x‖ ≤ b * ‖(x : Y)‖` for every `x : F`. -/
def IsSubmoduleLinearEmbeddingWith {Y X : Type*} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    [AddCommGroup X] [Module ℝ X] [Norm X] (C : ℝ) (F : Submodule ℝ Y) (T : F →ₗ[ℝ] X) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b / a ≤ C ∧ ∀ x : F, a * ‖(x : Y)‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖(x : Y)‖

theorem isSubmoduleLinearEmbeddingWith_def {Y X : Type*} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    [AddCommGroup X] [Module ℝ X] [Norm X] (C : ℝ) (F : Submodule ℝ Y) (T : F →ₗ[ℝ] X) :
    IsSubmoduleLinearEmbeddingWith C F T = (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b / a ≤ C ∧
      ∀ x : F, a * ‖(x : Y)‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖(x : Y)‖) := propext Iff.rfl

@[grind =] theorem isSubmoduleLinearEmbeddingWith_iff {Y X : Type*} [AddCommGroup Y]
    [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X]
    {C : ℝ} {F : Submodule ℝ Y} {T : F →ₗ[ℝ] X} :
    IsSubmoduleLinearEmbeddingWith C F T ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b / a ≤ C ∧
      ∀ x : F, a * ‖(x : Y)‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖(x : Y)‖ := Iff.rfl

/-- Product-form characterization `b ≤ C * a` of `IsSubmoduleLinearEmbeddingWith`. -/
theorem isSubmoduleLinearEmbeddingWith_iff_exists_bounds {Y X : Type*} [AddCommGroup Y]
    [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X]
    {C : ℝ} {F : Submodule ℝ Y} {T : F →ₗ[ℝ] X} :
    IsSubmoduleLinearEmbeddingWith C F T ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ≤ C * a ∧
      ∀ x : F, a * ‖(x : Y)‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖(x : Y)‖ := by
  rw [isSubmoduleLinearEmbeddingWith_iff]
  exact exists_congr fun a ↦ exists_congr fun _ ↦ and_congr_right fun ha ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ div_le_iff₀ ha

/-- On real seminormed spaces, `IsSubmoduleLinearEmbeddingWith` coincides with
`IsLinearIsomorphicEmbeddingWith`. -/
theorem isSubmoduleLinearEmbeddingWith_iff_isLinearIsomorphicEmbeddingWith {E X : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [AddCommGroup X] [Module ℝ X] [Norm X]
    {C : ℝ} {F : Submodule ℝ E} {T : F →ₗ[ℝ] X} :
    IsSubmoduleLinearEmbeddingWith C F T ↔ IsLinearIsomorphicEmbeddingWith C T := by
  simp only [isSubmoduleLinearEmbeddingWith_iff, isLinearIsomorphicEmbeddingWith_iff,
    Submodule.norm_coe]

/-- Embedding `Y` `C`-isomorphically into `X` is equivalent to embedding `(⊤ : Submodule ℝ Y)`. -/
theorem isLinearIsomorphicEmbeddingWith_iff_top {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X] {C : ℝ} {T : Y →ₗ[ℝ] X} :
    IsLinearIsomorphicEmbeddingWith C T ↔
      IsSubmoduleLinearEmbeddingWith C (⊤ : Submodule ℝ Y)
        (T.comp (⊤ : Submodule ℝ Y).subtype) := by
  rw [isLinearIsomorphicEmbeddingWith_iff, isSubmoduleLinearEmbeddingWith_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ h x.val, fun h y ↦ h ⟨y, trivial⟩⟩

variable {Y X Z : Type*} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
  [AddCommGroup X] [Module ℝ X] [Norm X] [AddCommGroup Z] [Module ℝ Z] [Norm Z]

/-- Every `C`-isomorphic submodule embedding has `0 < C`. -/
theorem IsSubmoduleLinearEmbeddingWith.pos {C : ℝ} {F : Submodule ℝ Y} {T : F →ₗ[ℝ] X}
    (h : IsSubmoduleLinearEmbeddingWith C F T) : 0 < C :=
  let ⟨_, _, ha, hb, hba, _⟩ := h; (div_pos hb ha).trans_le hba

/-- Whenever `F` contains `x` with `0 < ‖(x : Y)‖`, any `C`-isomorphic submodule embedding
satisfies `1 ≤ C`. -/
theorem IsSubmoduleLinearEmbeddingWith.one_le {C : ℝ} {F : Submodule ℝ Y} {T : F →ₗ[ℝ] X}
    (h : IsSubmoduleLinearEmbeddingWith C F T) {x : F} (hx : 0 < ‖(x : Y)‖) : 1 ≤ C :=
  let ⟨_, _, ha, _, hba, hT⟩ := h
  ((one_le_div ha).mpr ((mul_le_mul_iff_left₀ hx).mp ((hT x).1.trans (hT x).2))).trans hba

/-- Monotonicity of `IsSubmoduleLinearEmbeddingWith` in `C ≤ C'`. -/
theorem IsSubmoduleLinearEmbeddingWith.of_le {C C' : ℝ} {F : Submodule ℝ Y} {T : F →ₗ[ℝ] X}
    (h : IsSubmoduleLinearEmbeddingWith C F T) (hC : C ≤ C') :
    IsSubmoduleLinearEmbeddingWith C' F T :=
  let ⟨a, b, ha, hb, hba, hT⟩ := h; ⟨a, b, ha, hb, hba.trans hC, hT⟩

/-- The canonical inclusion `F.subtype : F →ₗ[ℝ] Y` is a `1`-isomorphic submodule embedding. -/
theorem IsSubmoduleLinearEmbeddingWith.subtype (F : Submodule ℝ Y) :
    IsSubmoduleLinearEmbeddingWith 1 F F.subtype :=
  ⟨1, 1, zero_lt_one, zero_lt_one, by norm_num, fun x ↦ by simp⟩

/-- Post-composing `T : F →ₗ[ℝ] X` (`C₁`-isomorphic) with `S : X →ₗ[ℝ] Z` (`C₂`-isomorphic) yields
a `(C₁ * C₂)`-isomorphic submodule embedding. -/
theorem IsSubmoduleLinearEmbeddingWith.comp {C₁ C₂ : ℝ} {F : Submodule ℝ Y} {T : F →ₗ[ℝ] X}
    {S : X →ₗ[ℝ] Z} (hS : IsLinearIsomorphicEmbeddingWith C₂ S)
    (hT : IsSubmoduleLinearEmbeddingWith C₁ F T) :
    IsSubmoduleLinearEmbeddingWith (C₁ * C₂) F (S.comp T) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hba₁, hT'⟩ := isSubmoduleLinearEmbeddingWith_iff_exists_bounds.mp hT
  obtain ⟨a₂, b₂, ha₂, hb₂, hba₂, hS'⟩ := isLinearIsomorphicEmbeddingWith_iff_exists_bounds.mp hS
  rw [isSubmoduleLinearEmbeddingWith_iff_exists_bounds]
  refine ⟨a₂ * a₁, b₂ * b₁, mul_pos ha₂ ha₁, mul_pos hb₂ hb₁,
    by linarith [mul_le_mul hba₂ hba₁ hb₁.le (mul_nonneg hS.pos.le ha₂.le)], fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hT' x).1 ha₂.le, (hS' (T x)).1],
    by linarith [mul_le_mul_of_nonneg_left (hT' x).2 hb₂.le, (hS' (T x)).2]⟩

/-- Composing `T : F →ₗ[ℝ] X` (`C₁`-isomorphic) with `S : LinearMap.range T →ₗ[ℝ] Z`
(`C₂`-isomorphic) yields a `(C₁ * C₂)`-isomorphic submodule embedding `S.comp T.rangeRestrict`. -/
theorem IsSubmoduleLinearEmbeddingWith.comp_submodule {C₁ C₂ : ℝ} {F : Submodule ℝ Y}
    {T : F →ₗ[ℝ] X} {S : LinearMap.range T →ₗ[ℝ] Z}
    (hS : IsSubmoduleLinearEmbeddingWith C₂ (LinearMap.range T) S)
    (hT : IsSubmoduleLinearEmbeddingWith C₁ F T) :
    IsSubmoduleLinearEmbeddingWith (C₁ * C₂) F (S.comp T.rangeRestrict) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hba₁, hT'⟩ := isSubmoduleLinearEmbeddingWith_iff_exists_bounds.mp hT
  obtain ⟨a₂, b₂, ha₂, hb₂, hba₂, hS'⟩ := isSubmoduleLinearEmbeddingWith_iff_exists_bounds.mp hS
  rw [isSubmoduleLinearEmbeddingWith_iff_exists_bounds]
  refine ⟨a₂ * a₁, b₂ * b₁, mul_pos ha₂ ha₁, mul_pos hb₂ hb₁,
    by linarith [mul_le_mul hba₂ hba₁ hb₁.le (mul_nonneg hS.pos.le ha₂.le)], fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply]
  have hcoe : ((T.rangeRestrict x : LinearMap.range T) : X) = T x := rfl
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hT' x).1 ha₂.le,
    (hcoe ▸ (hS' (T.rangeRestrict x)).1 : a₂ * ‖T x‖ ≤ ‖S (T.rangeRestrict x)‖)],
    by linarith [mul_le_mul_of_nonneg_left (hT' x).2 hb₂.le,
      (hcoe ▸ (hS' (T.rangeRestrict x)).2 : ‖S (T.rangeRestrict x)‖ ≤ b₂ * ‖T x‖)]⟩

/-- Any `C`-isomorphic submodule embedding is injective when `y ≠ 0 → 0 < ‖y‖` and
`‖(0 : X)‖ = 0`. -/
theorem IsSubmoduleLinearEmbeddingWith.injective {C : ℝ} {F : Submodule ℝ Y} {T : F →ₗ[ℝ] X}
    (h : IsSubmoduleLinearEmbeddingWith C F T) (hY : ∀ y : Y, y ≠ 0 → 0 < ‖y‖)
    (hX0 : ‖(0 : X)‖ = 0) : Function.Injective T := by
  obtain ⟨a, _, ha, _, _, hT⟩ := h
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  by_contra hne; exact not_lt_of_ge (by simpa only [hx, hX0] using (hT x).1)
    (mul_pos ha (hY x.val (Subtype.coe_ne_coe.mpr hne)))

end SubmoduleEmbedding

section CrudeRepresentabilityDefs

/-- Quantitative crude finite representability: `1 ≤ C` and every finite-dimensional subspace
`F : Submodule ℝ Y` embeds `C`-isomorphically into `X`. -/
def IsCrudelyFinitelyRepresentableWith (C : ℝ) (Y X : Type*)
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X] : Prop :=
  1 ≤ C ∧ ∀ F : Submodule ℝ Y, FiniteDimensional ℝ F →
    ∃ T : F →ₗ[ℝ] X, IsSubmoduleLinearEmbeddingWith C F T

theorem isCrudelyFinitelyRepresentableWith_def (C : ℝ) (Y X : Type*)
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X] :
    IsCrudelyFinitelyRepresentableWith C Y X = (1 ≤ C ∧ ∀ F : Submodule ℝ Y,
      FiniteDimensional ℝ F → ∃ T : F →ₗ[ℝ] X, IsSubmoduleLinearEmbeddingWith C F T) :=
  propext Iff.rfl

@[grind =] theorem isCrudelyFinitelyRepresentableWith_iff {C : ℝ} {Y X : Type*}
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X] :
    IsCrudelyFinitelyRepresentableWith C Y X ↔ 1 ≤ C ∧ ∀ F : Submodule ℝ Y,
      FiniteDimensional ℝ F → ∃ T : F →ₗ[ℝ] X, IsSubmoduleLinearEmbeddingWith C F T := Iff.rfl

/-- Crude finite representability: there exists `C ≥ 1` such that every finite-dimensional subspace
`F : Submodule ℝ Y` embeds `C`-isomorphically into `X`. -/
def IsCrudelyFinitelyRepresentable (Y X : Type*)
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X] : Prop :=
  ∃ C : ℝ, IsCrudelyFinitelyRepresentableWith C Y X

theorem isCrudelyFinitelyRepresentable_def (Y X : Type*)
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X] :
    IsCrudelyFinitelyRepresentable Y X = ∃ C : ℝ, IsCrudelyFinitelyRepresentableWith C Y X :=
  propext Iff.rfl

@[grind =] theorem isCrudelyFinitelyRepresentable_iff {Y X : Type*}
    [AddCommGroup Y] [Module ℝ Y] [Norm Y] [AddCommGroup X] [Module ℝ X] [Norm X] :
    IsCrudelyFinitelyRepresentable Y X ↔ ∃ C ≥ 1, ∀ F : Submodule ℝ Y,
      FiniteDimensional ℝ F → ∃ T : F →ₗ[ℝ] X, IsSubmoduleLinearEmbeddingWith C F T := by
  simp only [isCrudelyFinitelyRepresentable_def, isCrudelyFinitelyRepresentableWith_iff]

/-- Reflexivity with constant `1`: `X` is `1`-crudely finitely representable in `X`. -/
theorem IsCrudelyFinitelyRepresentableWith.refl (X : Type*) [AddCommGroup X] [Module ℝ X]
    [Norm X] : IsCrudelyFinitelyRepresentableWith 1 X X :=
  ⟨le_rfl, fun F _ ↦ ⟨F.subtype, IsSubmoduleLinearEmbeddingWith.subtype F⟩⟩

/-- Reflexivity of crude finite representability. -/
theorem IsCrudelyFinitelyRepresentable.refl (X : Type*) [AddCommGroup X] [Module ℝ X] [Norm X] :
    IsCrudelyFinitelyRepresentable X X := ⟨1, IsCrudelyFinitelyRepresentableWith.refl X⟩

end CrudeRepresentabilityDefs

section CrudeRepresentabilityAPI

variable {Y X Z : Type*} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
  [AddCommGroup X] [Module ℝ X] [Norm X] [AddCommGroup Z] [Module ℝ Z] [Norm Z]

/-- Monotonicity of `IsCrudelyFinitelyRepresentableWith` in `C ≤ C'`. -/
theorem IsCrudelyFinitelyRepresentableWith.of_le {C C' : ℝ}
    (h : IsCrudelyFinitelyRepresentableWith C Y X) (hC : C ≤ C') :
    IsCrudelyFinitelyRepresentableWith C' Y X :=
  ⟨h.1.trans hC, fun F hF ↦ let ⟨T, hT⟩ := h.2 F hF; ⟨T, hT.of_le hC⟩⟩

/-- Every `C`-crudely finitely representable pair is crudely finitely representable. -/
theorem IsCrudelyFinitelyRepresentableWith.isCrudelyFinitelyRepresentable {C : ℝ}
    (h : IsCrudelyFinitelyRepresentableWith C Y X) : IsCrudelyFinitelyRepresentable Y X := ⟨C, h⟩

/-- Transitivity of quantitative crude finite representability with constant `C₁ * C₂`. -/
theorem IsCrudelyFinitelyRepresentableWith.trans {C₁ C₂ : ℝ}
    (hZY : IsCrudelyFinitelyRepresentableWith C₁ Z Y)
    (hYX : IsCrudelyFinitelyRepresentableWith C₂ Y X) :
    IsCrudelyFinitelyRepresentableWith (C₁ * C₂) Z X :=
  ⟨one_le_mul_of_one_le_of_one_le hZY.1 hYX.1, fun F hF ↦
    let ⟨T, hT⟩ := hZY.2 F hF
    let ⟨S, hS⟩ := hYX.2 (LinearMap.range T) (LinearMap.finiteDimensional_range T)
    ⟨S.comp T.rangeRestrict, hS.comp_submodule hT⟩⟩

/-- Transitivity of crude finite representability. -/
theorem IsCrudelyFinitelyRepresentable.trans
    (hZY : IsCrudelyFinitelyRepresentable Z Y) (hYX : IsCrudelyFinitelyRepresentable Y X) :
    IsCrudelyFinitelyRepresentable Z X :=
  let ⟨C₁, h₁⟩ := hZY; let ⟨C₂, h₂⟩ := hYX; ⟨C₁ * C₂, h₁.trans h₂⟩

/-- If `Y` embeds `C`-isomorphically into `X` (`1 ≤ C`), then `Y` is `C`-crudely finitely
representable in `X`. -/
theorem IsCrudelyFinitelyRepresentableWith.of_linearIsomorphicEmbedding {C : ℝ} (hC : 1 ≤ C)
    {T : Y →ₗ[ℝ] X} (hT : IsLinearIsomorphicEmbeddingWith C T) :
    IsCrudelyFinitelyRepresentableWith C Y X :=
  ⟨hC, fun F _ ↦ ⟨T.comp F.subtype,
    by simpa only [one_mul] using (IsSubmoduleLinearEmbeddingWith.subtype F).comp hT⟩⟩

/-- Global `C`-isomorphic embeddability implies crude finite representability. -/
theorem IsCrudelyFinitelyRepresentable.of_linearIsomorphicEmbedding {C : ℝ} {T : Y →ₗ[ℝ] X}
    (hT : IsLinearIsomorphicEmbeddingWith C T) : IsCrudelyFinitelyRepresentable Y X :=
  ⟨max C 1, IsCrudelyFinitelyRepresentableWith.of_linearIsomorphicEmbedding (le_max_right C 1)
    (hT.of_le (le_max_left C 1))⟩

/-- Subspace inheritance on real seminormed spaces. -/
theorem IsCrudelyFinitelyRepresentable.submodule {E_amb : Type*}
    [SeminormedAddCommGroup E_amb] [Module ℝ E_amb]
    (h : IsCrudelyFinitelyRepresentable E_amb X) (S : Submodule ℝ E_amb) :
    IsCrudelyFinitelyRepresentable S X :=
  (IsCrudelyFinitelyRepresentable.of_linearIsomorphicEmbedding
    (IsLinearIsomorphicEmbeddingWith.isometry (T := S.subtype) Submodule.norm_coe)).trans h

/-- For finite-dimensional `Y` and `1 ≤ C`, `IsCrudelyFinitelyRepresentableWith C Y X` is
equivalent to existence of a `C`-isomorphic linear embedding `Y →ₗ[ℝ] X`. -/
theorem isCrudelyFinitelyRepresentableWith_iff_exists_embedding_of_finiteDimensional
    [FiniteDimensional ℝ Y] {C : ℝ} (hC : 1 ≤ C) :
    IsCrudelyFinitelyRepresentableWith C Y X ↔
      ∃ T : Y →ₗ[ℝ] X, IsLinearIsomorphicEmbeddingWith C T :=
  ⟨fun h ↦ let ⟨S, a, b, ha, hb, hba, hS⟩ := h.2 ⊤ inferInstance
    ⟨S.comp Submodule.topEquiv.symm.toLinearMap, a, b, ha, hb, hba,
      fun y ↦ by simpa using hS (Submodule.topEquiv.symm y)⟩,
    fun ⟨_, hT⟩ ↦ IsCrudelyFinitelyRepresentableWith.of_linearIsomorphicEmbedding hC hT⟩

end CrudeRepresentabilityAPI

section PerturbationStability

private lemma continuous_norm_rpow_linear_comb {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]
    {p : ℝ} (hsub : IsPSubadditiveNorm X p) (h0 : ‖(0 : X)‖ = 0)
    (hsmul : ∀ (c : ℝ) (x : X), ‖c • x‖ = |c| * ‖x‖) {n : ℕ} (b : Fin n → X) :
    Continuous (fun c : Fin n → ℝ ↦ ‖∑ i, c i • b i‖ ^ p) := by
  have hneg : ∀ x : X, ‖-x‖ = ‖x‖ := fun x ↦ by
    rw [← neg_one_smul ℝ x, hsmul, abs_neg, abs_one, one_mul]
  rw [continuous_iff_continuousAt]; intro c₀
  rw [ContinuousAt, _root_.Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := 1 + ∑ i : Fin n, ‖b i‖ ^ p
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hsub.norm_nonneg (b i)) p)
  let δ : ℝ := (ε / M) ^ (1 / p)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hM) (1 / p)
  filter_upwards [_root_.Metric.ball_mem_nhds c₀ hδ] with c hc
  rw [_root_.Metric.mem_ball, dist_eq_norm] at hc; rw [Real.dist_eq]
  have hdiff : ∑ i, c i • b i - ∑ i, c₀ i • b i = ∑ i, (c i - c₀ i) • b i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  calc |‖∑ i, c i • b i‖ ^ p - ‖∑ i, c₀ i • b i‖ ^ p|
      ≤ ∑ i, ‖(c i - c₀ i) • b i‖ ^ p :=
          (hdiff ▸ hsub.abs_norm_rpow_sub_le hneg _ _).trans
            (hsub.norm_sum_rpow_le h0 Finset.univ _)
    _ ≤ δ ^ p * ∑ i, ‖b i‖ ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hsmul, Real.mul_rpow (abs_nonneg _) (hsub.norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) ((norm_le_pi_norm (c - c₀) i).trans hc.le)
              hsub.pos.le) (Real.rpow_nonneg (hsub.norm_nonneg _) p)
    _ < δ ^ p * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) (Real.rpow_pos_of_pos hδ p)
    _ = ε := by
        dsimp [δ]; rw [← Real.rpow_mul (div_pos hε hM).le, one_div_mul_cancel hsub.pos.ne',
          Real.rpow_one, div_mul_cancel₀ _ hM.ne']

/-- **Uniform coordinate lower bound for linearly independent families in `p`-normed spaces**. -/
theorem exists_norm_lower_bound_of_linearIndependent {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] {p : ℝ} (hsub : IsPSubadditiveNorm X p) (h0 : ∀ x : X, ‖x‖ = 0 ↔ x = 0)
    (hsmul : ∀ (c : ℝ) (x : X), ‖c • x‖ = |c| * ‖x‖) {n : ℕ} {b : Fin n → X}
    (hb : LinearIndependent ℝ b) :
    ∃ m > 0, ∀ c : Fin n → ℝ,
      m ^ p * ∑ i, |c i| ^ p ≤ ‖∑ i, c i • b i‖ ^ p ∧ m * ‖c‖ ≤ ‖∑ i, c i • b i‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun c ↦ by
      rw [show ‖c‖ = 0 by rw [Subsingleton.elim c 0, norm_zero]]
      simp [hsub.norm_nonneg, Real.rpow_nonneg]⟩
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hzero : ‖(0 : X)‖ = 0 := (h0 0).mpr rfl
    let g : (Fin n → ℝ) → ℝ := fun c ↦ ‖∑ i, c i • b i‖
    have hg_cont : Continuous g :=
      ((continuous_norm_rpow_linear_comb hsub hzero hsmul b).rpow_const
        fun _ ↦ Or.inr (one_div_pos.mpr hsub.pos).le).congr fun c ↦ by
        rw [← Real.rpow_mul (hsub.norm_nonneg _), mul_one_div_cancel hsub.pos.ne', Real.rpow_one]
    obtain ⟨c₀, hc₀S, hc₀_min⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      ⟨fun _ ↦ 1, by simp [pi_norm_const (1 : ℝ)]⟩ hg_cont.continuousOn
    rw [_root_.Metric.mem_sphere, dist_zero_right] at hc₀S
    have hg_c₀_pos : 0 < g c₀ := lt_of_le_of_ne (hsub.norm_nonneg _) (Ne.symm fun hz ↦ by
      simp [funext (Fintype.linearIndependent_iff.mp hb c₀ ((h0 _).mp hz))] at hc₀S)
    have hsup : ∀ c : Fin n → ℝ, g c₀ * ‖c‖ ≤ g c := fun c ↦ by
      by_cases hc : c = 0
      · subst hc; simp [g, hzero]
      · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have huS : (‖c‖⁻¹ • c) ∈ _root_.Metric.sphere (0 : Fin n → ℝ) 1 := by
          rw [_root_.Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hcn), inv_mul_cancel₀ hcn.ne']
        have hmin : g c₀ ≤ ‖c‖⁻¹ * g c := (hc₀_min huS).trans_eq (by
          dsimp only [g]; change ‖∑ i, (‖c‖⁻¹ * c i) • b i‖ = ‖c‖⁻¹ * ‖∑ i, c i • b i‖
          rw [show ∑ i, (‖c‖⁻¹ * c i) • b i = ‖c‖⁻¹ • ∑ i, c i • b i by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm,
            hsmul, abs_of_pos (inv_pos.mpr hcn)])
        have hmul := mul_le_mul_of_nonneg_left hmin hcn.le
        rwa [mul_comm ‖c‖ (g c₀), ← mul_assoc, mul_inv_cancel₀ hcn.ne', one_mul] at hmul
    let m : ℝ := g c₀ / (n : ℝ) ^ (1 / p)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : 0 < m := div_pos hg_c₀_pos (Real.rpow_pos_of_pos hn_pos (1 / p))
    refine ⟨m, hm_pos, fun c ↦ ⟨?_, (mul_le_mul_of_nonneg_right
      (div_le_self hg_c₀_pos.le (Real.one_le_rpow (Nat.one_le_cast.mpr hn)
        (one_div_pos.mpr hsub.pos).le)) (norm_nonneg c)).trans (hsup c)⟩⟩
    have hmp : m ^ p * (n : ℝ) = g c₀ ^ p := by
      dsimp only [m]; rw [Real.div_rpow hg_c₀_pos.le (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hsub.pos.ne', Real.rpow_one,
        div_mul_cancel₀ _ hn_pos.ne']
    calc m ^ p * ∑ i, |c i| ^ p
        ≤ m ^ p * ∑ _i : Fin n, ‖c‖ ^ p := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow (abs_nonneg _) (norm_le_pi_norm c i) hsub.pos.le)
            (Real.rpow_nonneg hm_pos.le p)
      _ = (g c₀ * ‖c‖) ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, hmp, Real.mul_rpow hg_c₀_pos.le (norm_nonneg c)]
      _ ≤ ‖∑ i, c i • b i‖ ^ p :=
          Real.rpow_le_rpow (mul_nonneg hg_c₀_pos.le (norm_nonneg c)) (hsup c) hsub.pos.le

/-- **Finite-dimensional basis perturbation stability for `p`-normed spaces**. -/
theorem exists_linearIsomorphicEmbeddingWith_perturbation {X : Type*} [AddCommGroup X]
    [Module ℝ X] [Norm X] {p : ℝ} (hsub : IsPSubadditiveNorm X p) (h0 : ∀ x : X, ‖x‖ = 0 ↔ x = 0)
    (hsmul : ∀ (c : ℝ) (x : X), ‖c • x‖ = |c| * ‖x‖) {n : ℕ} {b : Fin n → X}
    (hb : LinearIndependent ℝ b) {C : ℝ} (hC : 1 < C) :
    ∃ δ > 0, ∀ b' : Fin n → X, (∀ i, ‖b i - b' i‖ < δ) →
      LinearIndependent ℝ b' ∧ IsSubmoduleLinearEmbeddingWith C
        (Submodule.span ℝ (Set.range b)) ((Module.Basis.span hb).constr ℝ b') := by
  have hzero : ‖(0 : X)‖ = 0 := (h0 0).mpr rfl
  have hneg : ∀ x : X, ‖-x‖ = ‖x‖ := fun x ↦ by
    rw [← neg_one_smul ℝ x, hsmul, abs_neg, abs_one, one_mul]
  obtain ⟨m, hm_pos, hm_bound⟩ := exists_norm_lower_bound_of_linearIndependent hsub h0 hsmul hb
  have hCp_gt : 1 < C ^ p := Real.one_lt_rpow hC hsub.pos
  let η : ℝ := (C ^ p - 1) / (C ^ p + 1)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hCp_gt) (by linarith)
  have hη_lt_one : η < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let δ : ℝ := m * η ^ (1 / p)
  have hδp : δ ^ p = m ^ p * η := by
    dsimp only [δ]; rw [Real.mul_rpow hm_pos.le (Real.rpow_nonneg hη_pos.le _),
      ← Real.rpow_mul hη_pos.le, one_div_mul_cancel hsub.pos.ne', Real.rpow_one]
  refine ⟨δ, mul_pos hm_pos (Real.rpow_pos_of_pos hη_pos (1 / p)), fun b' hb' ↦ ?_⟩
  let B := Module.Basis.span hb
  have hdiff : ∀ c : Fin n → ℝ,
      ‖∑ i, c i • b' i - ∑ i, c i • b i‖ ^ p ≤ η * ‖∑ i, c i • b i‖ ^ p := fun c ↦ by
    have hrew : ∑ i, c i • b' i - ∑ i, c i • b i = ∑ i, c i • (b' i - b i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    calc ‖∑ i, c i • b' i - ∑ i, c i • b i‖ ^ p
        ≤ ∑ i, ‖c i • (b' i - b i)‖ ^ p := hrew ▸ hsub.norm_sum_rpow_le hzero Finset.univ _
      _ ≤ ∑ i, |c i| ^ p * δ ^ p := Finset.sum_le_sum fun i _ ↦ by
            rw [hsmul, Real.mul_rpow (abs_nonneg _) (hsub.norm_nonneg _),
              ← neg_sub (b i) (b' i), hneg]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hsub.norm_nonneg _) (hb' i).le hsub.pos.le)
              (Real.rpow_nonneg (abs_nonneg _) p)
      _ = η * (m ^ p * ∑ i, |c i| ^ p) := by rw [← Finset.sum_mul, hδp]; ring
      _ ≤ η * ‖∑ i, c i • b i‖ ^ p := mul_le_mul_of_nonneg_left (hm_bound c).1 hη_pos.le
  let a : ℝ := (1 - η) ^ (1 / p); let β : ℝ := (1 + η) ^ (1 / p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by linarith) (1 / p)
  have hratio_le : β / a ≤ C := by
    have hreq : (1 + η) / (1 - η) = C ^ p := by
      dsimp only [η]; have : C ^ p + 1 ≠ 0 := by linarith
      field_simp; ring
    dsimp only [a, β]; rw [← Real.div_rpow (by linarith) (by linarith), hreq,
      ← Real.rpow_mul (by linarith : 0 ≤ C), mul_one_div_cancel hsub.pos.ne', Real.rpow_one]
  have hcomb : ∀ c : Fin n → ℝ,
      a * ‖∑ i, c i • b i‖ ≤ ‖∑ i, c i • b' i‖ ∧
        ‖∑ i, c i • b' i‖ ≤ β * ‖∑ i, c i • b i‖ := fun c ↦ by
    set u : X := ∑ i, c i • b i; set v : X := ∑ i, c i • b' i
    have hsub_le := abs_sub_le_iff.mp ((hsub.abs_norm_rpow_sub_le hneg v u).trans (hdiff c))
    refine ⟨?_, ?_⟩
    · have hpow := Real.rpow_le_rpow
        (mul_nonneg (by linarith) (Real.rpow_nonneg (hsub.norm_nonneg u) p))
        (by linarith [hsub_le.2] : (1 - η) * ‖u‖ ^ p ≤ ‖v‖ ^ p) (one_div_pos.mpr hsub.pos).le
      rwa [Real.mul_rpow (by linarith) (Real.rpow_nonneg (hsub.norm_nonneg u) p),
        ← Real.rpow_mul (hsub.norm_nonneg u), ← Real.rpow_mul (hsub.norm_nonneg v),
        mul_one_div_cancel hsub.pos.ne', Real.rpow_one, Real.rpow_one] at hpow
    · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hsub.norm_nonneg v) p)
        (by linarith [hsub_le.1] : ‖v‖ ^ p ≤ (1 + η) * ‖u‖ ^ p) (one_div_pos.mpr hsub.pos).le
      rwa [Real.mul_rpow (by linarith) (Real.rpow_nonneg (hsub.norm_nonneg u) p),
        ← Real.rpow_mul (hsub.norm_nonneg v), ← Real.rpow_mul (hsub.norm_nonneg u),
        mul_one_div_cancel hsub.pos.ne', Real.rpow_one, Real.rpow_one] at hpow
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_,
    a, β, ha_pos, Real.rpow_pos_of_pos (by linarith) (1 / p), hratio_le, fun x ↦ ?_⟩
  · have h1 := (hcomb c).1; rw [hc, hzero] at h1
    exact Fintype.linearIndependent_iff.mp hb c
      ((h0 _).mp (le_antisymm (nonpos_of_mul_nonpos_right h1 ha_pos) (hsub.norm_nonneg _)))
  · let c : Fin n → ℝ := B.equivFun x
    have hB : ((x : Submodule.span ℝ (Set.range b)) : X) = ∑ i, c i • b i := by
      conv_lhs => rw [← B.sum_equivFun x]
      rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Submodule.coe_smul, Module.Basis.span_apply]
    have hT : B.constr ℝ b' x = ∑ i, c i • b' i := by
      conv_lhs => rw [← B.sum_equivFun x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Module.Basis.constr_basis]
    rw [hB, hT]; exact hcomb c

/-- `IsPBanachSpace` specialization of `exists_linearIsomorphicEmbeddingWith_perturbation`. -/
theorem IsPBanachSpace.exists_linearIsomorphicEmbeddingWith_perturbation {X : Type*}
    [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hX : IsPBanachSpace X p) {n : ℕ}
    {b : Fin n → X} (hb : LinearIndependent ℝ b) {C : ℝ} (hC : 1 < C) :
    ∃ δ > 0, ∀ b' : Fin n → X, (∀ i, ‖b i - b' i‖ < δ) → LinearIndependent ℝ b' ∧
      IsSubmoduleLinearEmbeddingWith C (Submodule.span ℝ (Set.range b))
        ((Module.Basis.span hb).constr ℝ b') :=
  PaperLib.NormedSpace.exists_linearIsomorphicEmbeddingWith_perturbation
    hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul hb hC

/-- **Submodule basis perturbation stability**: for `B : Module.Basis (Fin n) ℝ F` on
`F : Submodule ℝ X` and `C > 1`, sufficiently close `b' : Fin n → X` yields linear independence
and `IsSubmoduleLinearEmbeddingWith C F (B.constr ℝ b')`. -/
theorem exists_submodule_perturbation_embedding {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] {p : ℝ} (hsub : IsPSubadditiveNorm X p) (h0 : ∀ x : X, ‖x‖ = 0 ↔ x = 0)
    (hsmul : ∀ (c : ℝ) (x : X), ‖c • x‖ = |c| * ‖x‖) (F : Submodule ℝ X)
    {n : ℕ} (B : Module.Basis (Fin n) ℝ F) {C : ℝ} (hC : 1 < C) :
    ∃ δ > 0, ∀ b' : Fin n → X, (∀ i, ‖(B i : X) - b' i‖ < δ) →
      LinearIndependent ℝ b' ∧ IsSubmoduleLinearEmbeddingWith C F (B.constr ℝ b') := by
  let b : Fin n → X := fun i ↦ (B i : X)
  have hb : LinearIndependent ℝ b := B.linearIndependent.map' F.subtype F.ker_subtype
  obtain ⟨δ, hδ, hpert⟩ := exists_linearIsomorphicEmbeddingWith_perturbation hsub h0 hsmul hb hC
  refine ⟨δ, hδ, fun b' hb' ↦ ?_⟩
  obtain ⟨hli, a, β, ha, hβ, hba, hT⟩ := hpert b' hb'
  refine ⟨hli, a, β, ha, hβ, hba, fun x ↦ ?_⟩
  let x_span : Submodule.span ℝ (Set.range b) := ∑ i, B.equivFun x i • Module.Basis.span hb i
  have hcoe : (x_span : X) = (x : X) := by
    conv_rhs => rw [← B.sum_equivFun x]
    rw [Submodule.coe_sum, Submodule.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.coe_smul, Submodule.coe_smul, Module.Basis.span_apply]
  have hmap : (Module.Basis.span hb).constr ℝ b' x_span = B.constr ℝ b' x := by
    dsimp only [x_span]; conv_rhs => rw [← B.sum_equivFun x]
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, Module.Basis.constr_basis, Module.Basis.constr_basis]
  simpa only [hcoe, hmap] using hT x_span

/-- `IsPBanachSpace` specialization of `exists_submodule_perturbation_embedding`. -/
theorem IsPBanachSpace.exists_submodule_perturbation_embedding {X : Type*} [AddCommGroup X]
    [Module ℝ X] [Norm X] {p : ℝ} (hX : IsPBanachSpace X p) (F : Submodule ℝ X)
    {n : ℕ} (B : Module.Basis (Fin n) ℝ F) {C : ℝ} (hC : 1 < C) :
    ∃ δ > 0, ∀ b' : Fin n → X, (∀ i, ‖(B i : X) - b' i‖ < δ) →
      LinearIndependent ℝ b' ∧ IsSubmoduleLinearEmbeddingWith C F (B.constr ℝ b') :=
  PaperLib.NormedSpace.exists_submodule_perturbation_embedding
    hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul F B hC

/-- **`2`-isomorphic basis perturbation lemma** (`C = 2` specialization). -/
theorem exists_two_isomorphic_perturbation {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]
    {p : ℝ} (hsub : IsPSubadditiveNorm X p) (h0 : ∀ x : X, ‖x‖ = 0 ↔ x = 0)
    (hsmul : ∀ (c : ℝ) (x : X), ‖c • x‖ = |c| * ‖x‖) {n : ℕ} {b : Fin n → X}
    (hb : LinearIndependent ℝ b) :
    ∃ δ > 0, ∀ b' : Fin n → X, (∀ i, ‖b i - b' i‖ < δ) → LinearIndependent ℝ b' ∧
      IsSubmoduleLinearEmbeddingWith 2 (Submodule.span ℝ (Set.range b))
        ((Module.Basis.span hb).constr ℝ b') :=
  exists_linearIsomorphicEmbeddingWith_perturbation hsub h0 hsmul hb one_lt_two

/-- `IsPBanachSpace` specialization of `exists_two_isomorphic_perturbation`. -/
theorem IsPBanachSpace.exists_two_isomorphic_perturbation {X : Type*} [AddCommGroup X]
    [Module ℝ X] [Norm X] {p : ℝ} (hX : IsPBanachSpace X p) {n : ℕ} {b : Fin n → X}
    (hb : LinearIndependent ℝ b) :
    ∃ δ > 0, ∀ b' : Fin n → X, (∀ i, ‖b i - b' i‖ < δ) → LinearIndependent ℝ b' ∧
      IsSubmoduleLinearEmbeddingWith 2 (Submodule.span ℝ (Set.range b))
        ((Module.Basis.span hb).constr ℝ b') :=
  hX.exists_linearIsomorphicEmbeddingWith_perturbation hb one_lt_two

/-- **`2`-isomorphic submodule perturbation lemma** for finite-dimensional `F : Submodule ℝ X`. -/
theorem exists_submodule_two_isomorphic_perturbation {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] {p : ℝ} (hsub : IsPSubadditiveNorm X p) (h0 : ∀ x : X, ‖x‖ = 0 ↔ x = 0)
    (hsmul : ∀ (c : ℝ) (x : X), ‖c • x‖ = |c| * ‖x‖) (F : Submodule ℝ X) [FiniteDimensional ℝ F] :
    ∃ (B : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F) (δ : ℝ), 0 < δ ∧
      ∀ b' : Fin (Module.finrank ℝ F) → X, (∀ i, ‖(B i : X) - b' i‖ < δ) →
        LinearIndependent ℝ b' ∧ IsSubmoduleLinearEmbeddingWith 2 F (B.constr ℝ b') ∧
          LinearMap.range (B.constr ℝ b') ≤ Submodule.span ℝ (Set.range b') := by
  let B := Module.finBasis ℝ F
  obtain ⟨δ, hδ, hpert⟩ := exists_submodule_perturbation_embedding hsub h0 hsmul F B one_lt_two
  refine ⟨B, δ, hδ, fun b' hb' ↦ ⟨(hpert b' hb').1, (hpert b' hb').2, fun _ ⟨x, hx⟩ ↦ ?_⟩⟩
  rw [← hx, ← B.sum_equivFun x, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [map_smul, Module.Basis.constr_basis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `IsPBanachSpace` specialization of `exists_submodule_two_isomorphic_perturbation`. -/
theorem IsPBanachSpace.exists_submodule_two_isomorphic_perturbation {X : Type*} [AddCommGroup X]
    [Module ℝ X] [Norm X] {p : ℝ} (hX : IsPBanachSpace X p) (F : Submodule ℝ X)
    [FiniteDimensional ℝ F] :
    ∃ (B : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F) (δ : ℝ), 0 < δ ∧
      ∀ b' : Fin (Module.finrank ℝ F) → X, (∀ i, ‖(B i : X) - b' i‖ < δ) →
        LinearIndependent ℝ b' ∧ IsSubmoduleLinearEmbeddingWith 2 F (B.constr ℝ b') ∧
          LinearMap.range (B.constr ℝ b') ≤ Submodule.span ℝ (Set.range b') :=
  PaperLib.NormedSpace.exists_submodule_two_isomorphic_perturbation
    hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul F

end PerturbationStability

section Witnesses

/-- Positive witness: `ℝ` is `1`-crudely finitely representable in `ℝ`. -/
theorem isCrudelyFinitelyRepresentableWith_one_real : IsCrudelyFinitelyRepresentableWith 1 ℝ ℝ :=
  IsCrudelyFinitelyRepresentableWith.refl ℝ

/-- Positive witness: `ℝ` is crudely finitely representable in `ℝ`. -/
theorem isCrudelyFinitelyRepresentable_real : IsCrudelyFinitelyRepresentable ℝ ℝ :=
  IsCrudelyFinitelyRepresentable.refl ℝ

private lemma linearIndependent_ellHalfTwo_std :
    LinearIndependent ℝ ![EllHalfTwo.e₁, EllHalfTwo.e₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h1 := congrArg EllHalfTwo.fst hg; have h2 := congrArg EllHalfTwo.snd hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, EllHalfTwo.add_fst,
    EllHalfTwo.add_snd, EllHalfTwo.smul_fst, EllHalfTwo.smul_snd, EllHalfTwo.e₁_fst,
    EllHalfTwo.e₁_snd, EllHalfTwo.e₂_fst, EllHalfTwo.e₂_snd, EllHalfTwo.zero_fst,
    EllHalfTwo.zero_snd, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  intro i; fin_cases i <;> assumption

/-- Positive non-normable perturbation witness on `EllHalfTwo` ($\ell^{1/2}_2$). -/
theorem exists_two_isomorphic_perturbation_ellHalfTwo :
    ∃ δ > 0, ∀ b' : Fin 2 → EllHalfTwo,
      (∀ i, ‖![EllHalfTwo.e₁, EllHalfTwo.e₂] i - b' i‖ < δ) → LinearIndependent ℝ b' ∧
        ∃ T : Submodule.span ℝ (Set.range ![EllHalfTwo.e₁, EllHalfTwo.e₂]) →ₗ[ℝ] EllHalfTwo,
          (∀ i : Fin 2,
            T ⟨![EllHalfTwo.e₁, EllHalfTwo.e₂] i, Submodule.subset_span ⟨i, rfl⟩⟩ = b' i) ∧
            IsSubmoduleLinearEmbeddingWith 2
              (Submodule.span ℝ (Set.range ![EllHalfTwo.e₁, EllHalfTwo.e₂])) T := by
  obtain ⟨δ, hδ, hpert⟩ :=
    isPBanachSpace_ellHalfTwo.exists_two_isomorphic_perturbation linearIndependent_ellHalfTwo_std
  refine ⟨δ, hδ, fun b' hb' ↦ ⟨(hpert b' hb').1,
    (Module.Basis.span linearIndependent_ellHalfTwo_std).constr ℝ b', fun i ↦ ?_, (hpert b' hb').2⟩⟩
  have hi : (⟨![EllHalfTwo.e₁, EllHalfTwo.e₂] i, Submodule.subset_span ⟨i, rfl⟩⟩ :
      Submodule.span ℝ (Set.range ![EllHalfTwo.e₁, EllHalfTwo.e₂])) =
      Module.Basis.span linearIndependent_ellHalfTwo_std i :=
    Subtype.ext (by simp [Module.Basis.span_apply])
  rw [hi, Module.Basis.constr_basis]

/-- Negative witness: `EllHalfTwo` is not crudely finitely representable in `ℝ`. -/
theorem not_isCrudelyFinitelyRepresentable_ellHalfTwo_real :
    ¬ IsCrudelyFinitelyRepresentable EllHalfTwo ℝ := by
  intro ⟨C, _, hC⟩; let S := Submodule.span ℝ (Set.range ![EllHalfTwo.e₁, EllHalfTwo.e₂])
  obtain ⟨T, hT⟩ := hC S (FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
  have hT_inj : Function.Injective T := hT.injective
    (fun y hy ↦ lt_of_le_of_ne (isPBanachSpace_ellHalfTwo.norm_nonneg y)
      (Ne.symm (mt (isPBanachSpace_ellHalfTwo.norm_eq_zero y).mp hy))) norm_zero
  have hle := LinearMap.finrank_le_finrank_of_injective hT_inj
  rw [show Module.finrank ℝ S = 2 by
    dsimp only [S]; rw [finrank_span_eq_card linearIndependent_ellHalfTwo_std, Fintype.card_fin],
    Module.finrank_self] at hle; omega

/-- Negative witness: on any nontrivial point-separating space `X` and `‖(0 : Y)‖ = 0`,
`0 : X →ₗ[ℝ] Y` is not a `C`-isomorphic linear embedding for any `C : ℝ`. -/
theorem not_isLinearIsomorphicEmbeddingWith_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] [Nontrivial X] [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hX : ∀ x : X, x ≠ 0 → 0 < ‖x‖) (hY0 : ‖(0 : Y)‖ = 0) (C : ℝ) :
    ¬ IsLinearIsomorphicEmbeddingWith C (0 : X →ₗ[ℝ] Y) := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : X); exact hv (h.injective hX hY0 (by simp))

end Witnesses

end PaperLib.NormedSpace
