/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import PaperLib.RingTheory.GeneralizedInverse.OneSidedDrazin
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# B-Fredholm and Left/Right B-Fredholm Operators on Banach Spaces

Foundational definitions and subspace-stability properties of B-Fredholm, upper/lower
semi-B-Fredholm, and left/right B-Fredholm bounded linear operators on Banach spaces
(Berkani 1999; Berkani--Sarih 2001; Ghorbel 2023; Zivkovic-Zlatanovic--Djordjevic 2022):

* **Stable iteration degree**: `ContinuousLinearMap.stableIterationSet` ($\Delta(T)$) and
  `ContinuousLinearMap.stableIterationDegree` ($\mathrm{dis}(T) \in \mathbb{N}_\infty$).
* **B-Fredholm and one-sided B-Fredholm operators**: `ContinuousLinearMap.IsBFredholm`,
  `ContinuousLinearMap.IsUpperSemiBFredholm`, `ContinuousLinearMap.IsLowerSemiBFredholm`,
  `ContinuousLinearMap.IsLeftBFredholm`, `ContinuousLinearMap.IsRightBFredholm`,
  `ContinuousLinearMap.bfredholmIndex`, and the B-Fredholm spectra
  `ContinuousLinearMap.bfredholmSpectrum`, `ContinuousLinearMap.leftBFredholmSpectrum`,
  `ContinuousLinearMap.rightBFredholmSpectrum`.
* **Finite-rank quotient algebra**: `ContinuousLinearMap.FiniteRankQuotient`
  ($\mathcal{B}(X)/\mathcal{F}(X)$) and the canonical quotient homomorphism
  `ContinuousLinearMap.finiteRankMk`.

## Main declarations

* `ContinuousLinearMap.stableIterationSet`, `ContinuousLinearMap.stableIterationDegree`,
  `ContinuousLinearMap.restrictRangePow`, `ContinuousLinearMap.IsBFredholm`,
  `ContinuousLinearMap.IsUpperSemiBFredholm`, `ContinuousLinearMap.IsLowerSemiBFredholm`,
  `ContinuousLinearMap.IsLeftBFredholm`, `ContinuousLinearMap.IsRightBFredholm`,
  `ContinuousLinearMap.bfredholmIndex`,
  `ContinuousLinearMap.bfredholmIndex_eq_index_of_isFredholm_restrictRangePow`,
  `ContinuousLinearMap.bfredholmIndex_eq_finrank_sub_of_isFredholm_restrictRangePow`,
  `ContinuousLinearMap.IsFredholm.bfredholmIndex_eq_index`,
  `ContinuousLinearMap.bfredholmSpectrum`, `ContinuousLinearMap.leftBFredholmSpectrum`,
  `ContinuousLinearMap.rightBFredholmSpectrum`.
* `ContinuousLinearMap.FiniteRankQuotient`, `ContinuousLinearMap.finiteRankMk`.
* `ContinuousLinearMap.IsFredholm.isBFredholm`,
  `ContinuousLinearMap.IsUpperSemiFredholm.isUpperSemiBFredholm`,
  `ContinuousLinearMap.IsLowerSemiFredholm.isLowerSemiBFredholm`,
  `ContinuousLinearMap.IsBFredholm.isUpperSemiBFredholm`,
  `ContinuousLinearMap.IsBFredholm.isLowerSemiBFredholm`,
  `ContinuousLinearMap.isBFredholm_of_same_index_semi`,
  `ContinuousLinearMap.isBFredholm_iff_isUpperSemiBFredholm_and_isLowerSemiBFredholm`.
* `ContinuousLinearMap.isLeftBFredholm_one`, `ContinuousLinearMap.isRightBFredholm_one`,
  `ContinuousLinearMap.isBFredholm_one`, `ContinuousLinearMap.isLeftBFredholm_zero`,
  `ContinuousLinearMap.isRightBFredholm_zero`, `ContinuousLinearMap.isBFredholm_zero`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Module Submodule Topology

namespace ContinuousLinearMap

/-! ### 1. Stable Iteration Degree, B-Fredholm Operators, and Finite-Rank Quotient -/

section BFredholmDefs

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The set $\Delta(T) = \{n \in \mathbb{N} : \forall m \ge n,\,
\mathcal{N}(T) \cap \mathcal{R}(T^n) = \mathcal{N}(T) \cap \mathcal{R}(T^m)\}$ of iteration
indices at which $\mathcal{N}(T) \cap \mathcal{R}(T^n)$ stabilizes. -/
@[expose] def stableIterationSet (T : X →L[𝕜] X) : Set ℕ :=
  {n : ℕ | ∀ m ≥ n, T.ker ⊓ (T ^ n).range = T.ker ⊓ (T ^ m).range}

/-- Definitional unfolding of `ContinuousLinearMap.stableIterationSet`. -/
theorem stableIterationSet_def (T : X →L[𝕜] X) :
    T.stableIterationSet =
      {n : ℕ | ∀ m ≥ n, T.ker ⊓ (T ^ n).range = T.ker ⊓ (T ^ m).range} := rfl

/-- Membership characterization for `ContinuousLinearMap.stableIterationSet`. -/
@[simp, grind =] theorem mem_stableIterationSet_iff {T : X →L[𝕜] X} {n : ℕ} :
    n ∈ T.stableIterationSet ↔ ∀ m ≥ n, T.ker ⊓ (T ^ n).range = T.ker ⊓ (T ^ m).range :=
  Iff.rfl

/-- The *degree of stable iteration* $\mathrm{dis}(T) = \inf \Delta(T) \in \mathbb{N}_\infty$
(with $\mathrm{dis}(T) = \top$ when $\Delta(T) = \emptyset$). -/
@[expose] noncomputable def stableIterationDegree (T : X →L[𝕜] X) : ℕ∞ :=
  sInf (WithTop.some '' T.stableIterationSet)

/-- Definitional unfolding of `ContinuousLinearMap.stableIterationDegree`. -/
theorem stableIterationDegree_def (T : X →L[𝕜] X) :
    T.stableIterationDegree = sInf (WithTop.some '' T.stableIterationSet) := rfl

/-- Invariance of $\mathcal{R}(T^n)$ under $T$. -/
theorem mapsTo_range_pow (T : X →L[𝕜] X) (n : ℕ) :
    Set.MapsTo T ((T ^ n).range : Set X) ((T ^ n).range : Set X) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨T x, ?_⟩
  change (T ^ n) (T x) = T ((T ^ n) x)
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ,
    pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- The restriction of $T \in \mathcal{B}(X)$ to the invariant subspace $\mathcal{R}(T^n)$. -/
@[expose] noncomputable def restrictRangePow (T : X →L[𝕜] X) (n : ℕ) :
    (T ^ n).range →L[𝕜] (T ^ n).range :=
  T.restrict (T.mapsTo_range_pow n)

/-- Evaluation of `ContinuousLinearMap.restrictRangePow`. -/
@[simp] theorem coe_restrictRangePow_apply (T : X →L[𝕜] X) (n : ℕ) (y : (T ^ n).range) :
    ((T.restrictRangePow n y : (T ^ n).range) : X) = T y := rfl

/-- An operator $T \in \mathcal{B}(X)$ is *B-Fredholm* if there exists $n \in \mathbb{N}$ such that
$\mathcal{R}(T^n)$ is closed and $T|_{\mathcal{R}(T^n)}$ is Fredholm. -/
@[expose] def IsBFredholm (T : X →L[𝕜] X) : Prop :=
  ∃ n : ℕ, IsClosed ((T ^ n).range : Set X) ∧ (T.restrictRangePow n).IsFredholm

/-- Definitional unfolding of `ContinuousLinearMap.IsBFredholm`. -/
@[simp, grind =] theorem isBFredholm_iff (T : X →L[𝕜] X) :
    T.IsBFredholm ↔ ∃ n : ℕ, IsClosed ((T ^ n).range : Set X) ∧ (T.restrictRangePow n).IsFredholm :=
  Iff.rfl

/-- An operator $T \in \mathcal{B}(X)$ is *upper semi-B-Fredholm* if there exists $n \in \mathbb{N}$
such that $\mathcal{R}(T^n)$ is closed and $T|_{\mathcal{R}(T^n)}$ is upper semi-Fredholm. -/
def IsUpperSemiBFredholm (T : X →L[𝕜] X) : Prop :=
  ∃ n : ℕ, IsClosed ((T ^ n).range : Set X) ∧ (T.restrictRangePow n).IsUpperSemiFredholm

/-- Definitional unfolding of `ContinuousLinearMap.IsUpperSemiBFredholm`. -/
@[simp, grind =] theorem isUpperSemiBFredholm_iff (T : X →L[𝕜] X) :
    T.IsUpperSemiBFredholm ↔
      ∃ n : ℕ, IsClosed ((T ^ n).range : Set X) ∧ (T.restrictRangePow n).IsUpperSemiFredholm :=
  Iff.rfl

/-- An operator $T \in \mathcal{B}(X)$ is *lower semi-B-Fredholm* if there exists $n \in \mathbb{N}$
such that $\mathcal{R}(T^n)$ is closed and $T|_{\mathcal{R}(T^n)}$ is lower semi-Fredholm. -/
def IsLowerSemiBFredholm (T : X →L[𝕜] X) : Prop :=
  ∃ n : ℕ, IsClosed ((T ^ n).range : Set X) ∧ (T.restrictRangePow n).IsLowerSemiFredholm

/-- Definitional unfolding of `ContinuousLinearMap.IsLowerSemiBFredholm`. -/
@[simp, grind =] theorem isLowerSemiBFredholm_iff (T : X →L[𝕜] X) :
    T.IsLowerSemiBFredholm ↔
      ∃ n : ℕ, IsClosed ((T ^ n).range : Set X) ∧ (T.restrictRangePow n).IsLowerSemiFredholm :=
  Iff.rfl

/-- The *B-Fredholm index* $\mathrm{ind}(T) = \mathrm{ind}(T|_{\mathcal{R}(T^n)}) \in \mathbb{Z}$
of a B-Fredholm operator $T$ (and $0$ when $T$ is not B-Fredholm). -/
@[expose] noncomputable def bfredholmIndex (T : X →L[𝕜] X) : ℤ := by
  classical
  exact if h : T.IsBFredholm then (T.restrictRangePow (Classical.choose h)).index else 0

/-- Definitional unfolding of `ContinuousLinearMap.bfredholmIndex`. -/
theorem bfredholmIndex_def (T : X →L[𝕜] X) :
    T.bfredholmIndex =
      (by classical exact if h : T.IsBFredholm then
        (T.restrictRangePow (Classical.choose h)).index else 0) := rfl

/-- When $T$ is not B-Fredholm, `T.bfredholmIndex = 0`. -/
theorem bfredholmIndex_eq_zero_of_not_isBFredholm {T : X →L[𝕜] X} (hT : ¬ T.IsBFredholm) :
    T.bfredholmIndex = 0 := by
  classical exact dite_eq_right_iff.mpr fun h ↦ absurd h hT

/-- An operator $T \in \mathcal{B}(X)$ is *left B-Fredholm* (left essentially Drazin invertible) if
$d := \mathrm{dis}(T)$ is finite, $\mathcal{N}(T) \cap \mathcal{R}(T^d)$ is finite-dimensional,
and $\mathcal{R}(T) + \mathcal{N}(T^d)$ is topologically complemented in $X$. -/
def IsLeftBFredholm (T : X →L[𝕜] X) : Prop :=
  ∃ d : ℕ, T.stableIterationDegree = d ∧
    FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) ∧
    (T.range ⊔ (T ^ d).ker).ClosedComplemented

/-- Definitional unfolding of `ContinuousLinearMap.IsLeftBFredholm`. -/
@[simp, grind =] theorem isLeftBFredholm_iff (T : X →L[𝕜] X) :
    T.IsLeftBFredholm ↔
      ∃ d : ℕ, T.stableIterationDegree = d ∧
        FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) ∧
        (T.range ⊔ (T ^ d).ker).ClosedComplemented := Iff.rfl

/-- An operator $T \in \mathcal{B}(X)$ is *right B-Fredholm* (right essentially Drazin invertible)
if $d := \mathrm{dis}(T)$ is finite, $\mathcal{R}(T) + \mathcal{N}(T^d)$ is closed of finite
codimension, and $\mathcal{N}(T) \cap \mathcal{R}(T^d)$ is topologically complemented in $X$. -/
def IsRightBFredholm (T : X →L[𝕜] X) : Prop :=
  ∃ d : ℕ, T.stableIterationDegree = d ∧
    IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X) ∧
    (T.range ⊔ (T ^ d).ker).CoFG ∧
    (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented

/-- Definitional unfolding of `ContinuousLinearMap.IsRightBFredholm`. -/
@[simp, grind =] theorem isRightBFredholm_iff (T : X →L[𝕜] X) :
    T.IsRightBFredholm ↔
      ∃ d : ℕ, T.stableIterationDegree = d ∧
        IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X) ∧
        (T.range ⊔ (T ^ d).ker).CoFG ∧
        (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented := Iff.rfl

end BFredholmDefs

section BFredholmSpectra

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The *B-Fredholm spectrum* $\sigma_{BF}(T) = \{\mu \in \mathbb{k} : \mu I - T \text{ is not
B-Fredholm}\}$. -/
@[expose] def bfredholmSpectrum (T : X →L[𝕜] X) : Set 𝕜 :=
  {μ | ¬ (algebraMap 𝕜 (X →L[𝕜] X) μ - T).IsBFredholm}

/-- Membership characterization for `ContinuousLinearMap.bfredholmSpectrum`. -/
@[simp, grind =] theorem mem_bfredholmSpectrum_iff {μ : 𝕜} {T : X →L[𝕜] X} :
    μ ∈ bfredholmSpectrum 𝕜 T ↔ ¬ (algebraMap 𝕜 (X →L[𝕜] X) μ - T).IsBFredholm := Iff.rfl

/-- The *left B-Fredholm spectrum* $\sigma_{LBF}(T) = \{\mu \in \mathbb{k} : \mu I - T \text{ is
not left B-Fredholm}\}$. -/
@[expose] def leftBFredholmSpectrum (T : X →L[𝕜] X) : Set 𝕜 :=
  {μ | ¬ (algebraMap 𝕜 (X →L[𝕜] X) μ - T).IsLeftBFredholm}

/-- Membership characterization for `ContinuousLinearMap.leftBFredholmSpectrum`. -/
@[simp, grind =] theorem mem_leftBFredholmSpectrum_iff {μ : 𝕜} {T : X →L[𝕜] X} :
    μ ∈ leftBFredholmSpectrum 𝕜 T ↔ ¬ (algebraMap 𝕜 (X →L[𝕜] X) μ - T).IsLeftBFredholm := Iff.rfl

/-- The *right B-Fredholm spectrum* $\sigma_{RBF}(T) = \{\mu \in \mathbb{k} : \mu I - T \text{ is
not right B-Fredholm}\}$. -/
@[expose] def rightBFredholmSpectrum (T : X →L[𝕜] X) : Set 𝕜 :=
  {μ | ¬ (algebraMap 𝕜 (X →L[𝕜] X) μ - T).IsRightBFredholm}

/-- Membership characterization for `ContinuousLinearMap.rightBFredholmSpectrum`. -/
@[simp, grind =] theorem mem_rightBFredholmSpectrum_iff {μ : 𝕜} {T : X →L[𝕜] X} :
    μ ∈ rightBFredholmSpectrum 𝕜 T ↔ ¬ (algebraMap 𝕜 (X →L[𝕜] X) μ - T).IsRightBFredholm := Iff.rfl

end BFredholmSpectra

section FiniteRankQuotientDefs

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The quotient $\mathcal{B}(X) / \mathcal{F}(X)$ of bounded endomorphisms modulo the two-sided
ideal of bounded finite-rank operators. -/
abbrev FiniteRankQuotient : Type _ :=
  (X →L[𝕜] X) ⧸ finiteRankTwoSidedIdeal 𝕜 X

/-- The canonical surjective $\mathbb{k}$-algebra homomorphism
$\pi : \mathcal{B}(X) \to \mathcal{B}(X) / \mathcal{F}(X)$. -/
noncomputable def finiteRankMk :
    (X →L[𝕜] X) →ₐ[𝕜] FiniteRankQuotient 𝕜 X :=
  Ideal.Quotient.mkₐ 𝕜 (finiteRankTwoSidedIdeal 𝕜 X).asIdeal

end FiniteRankQuotientDefs

section BFredholmDefs

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Agreement between `finiteRankMk` and `TwoSidedIdeal.Quotient.mk`. -/
theorem finiteRankMk_eq_quotientMk (T : X →L[𝕜] X) :
    finiteRankMk 𝕜 X T = TwoSidedIdeal.Quotient.mk (finiteRankTwoSidedIdeal 𝕜 X) T :=
  TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk (finiteRankTwoSidedIdeal 𝕜 X) T

/-- Surjectivity of `ContinuousLinearMap.finiteRankMk`. -/
theorem finiteRankMk_surjective : Function.Surjective (finiteRankMk 𝕜 X) := by
  intro x
  obtain ⟨T, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (finiteRankTwoSidedIdeal 𝕜 X) x
  exact ⟨T, finiteRankMk_eq_quotientMk T⟩

/-- The kernel of `ContinuousLinearMap.finiteRankMk` is the finite-rank ideal. -/
@[simp] theorem finiteRankMk_eq_zero_iff {T : X →L[𝕜] X} :
    finiteRankMk 𝕜 X T = 0 ↔ T ∈ finiteRankTwoSidedIdeal 𝕜 X := by
  rw [finiteRankMk_eq_quotientMk, TwoSidedIdeal.Quotient.eq_zero_iff_mem]

/-- Two operators have the same image under `finiteRankMk` iff their difference has finite rank. -/
@[simp] theorem finiteRankMk_eq_iff {T S : X →L[𝕜] X} :
    finiteRankMk 𝕜 X T = finiteRankMk 𝕜 X S ↔ T - S ∈ finiteRankTwoSidedIdeal 𝕜 X := by
  rw [finiteRankMk_eq_quotientMk, finiteRankMk_eq_quotientMk, TwoSidedIdeal.Quotient.eq]

end BFredholmDefs

/-! ### 2. Subspace Stability and Basic Bridges -/

section SubspaceStability

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma pow_succ_apply (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ (n + 1)) x = T ((T ^ n) x) := by
  rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private lemma pow_apply_comm (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    T ((T ^ n) x) = (T ^ n) (T x) := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
    pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Ranges of powers are antitone: $\mathcal{R}(T^m) \subseteq \mathcal{R}(T^n)$ for $n \le m$. -/
theorem range_pow_antitone (T : X →L[𝕜] X) {n m : ℕ} (hnm : n ≤ m) :
    (T ^ m).range ≤ (T ^ n).range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(T ^ (m - n)) x, ?_⟩
  change (T ^ n) ((T ^ (m - n)) x) = (T ^ m) x
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
    Nat.add_sub_of_le hnm]

/-- Kernels of powers are monotone: $\mathcal{N}(T^n) \subseteq \mathcal{N}(T^m)$ for $n \le m$. -/
theorem ker_pow_monotone (T : X →L[𝕜] X) {n m : ℕ} (hnm : n ≤ m) :
    (T ^ n).ker ≤ (T ^ m).ker := by
  intro x hx
  change (T ^ n) x = 0 at hx
  change (T ^ m) x = 0
  have hpow : (T ^ m) x = (T ^ (m - n)) ((T ^ n) x) := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
      Nat.sub_add_cancel hnm]
  rw [hpow, hx, map_zero]

private noncomputable def rangePowZeroEquiv (T : X →L[𝕜] X) :
    (((T ^ 0).range : Submodule 𝕜 X) : Type _) ≃L[𝕜] X where
  toFun y := y.val
  invFun x := ⟨x, ⟨x, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

private lemma isClosed_range_pow_zero (T : X →L[𝕜] X) :
    IsClosed (((T ^ 0).range : Submodule 𝕜 X) : Set X) := by
  have htop : ((T ^ 0).range : Submodule 𝕜 X) = ⊤ := eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
  rw [htop]; exact isClosed_univ

private noncomputable def restrictRangePowZeroKerEquiv (T : X →L[𝕜] X) :
    (T.restrictRangePow 0).ker ≃L[𝕜] T.ker where
  toFun y := ⟨y.val.val, Subtype.ext_iff.mp y.property⟩
  invFun x := ⟨⟨x.val, ⟨x.val, rfl⟩⟩, Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal).subtype_mk _).subtype_mk _

private lemma restrictRangePow_zero_isStrictMap {T : X →L[𝕜] X} (hs : IsStrictMap T) :
    IsStrictMap (T.restrictRangePow 0) :=
  let e₀ := rangePowZeroEquiv T
  (e₀.symm.toHomeomorph.isEmbedding.isStrictMap_iff (f := T ∘ e₀)).mp
    (e₀.toHomeomorph.isStrictMap_comp_iff.mpr hs)

private lemma restrictRangePow_zero_isClosed_range {T : X →L[𝕜] X}
    (hc : IsClosed (T.range : Set X)) :
    IsClosed (((T.restrictRangePow 0).range : Submodule 𝕜 (T ^ 0).range) : Set (T ^ 0).range) := by
  let e₀ := rangePowZeroEquiv T
  have hset : ((T.restrictRangePow 0).range : Set (T ^ 0).range) = e₀ ⁻¹' (T.range : Set X) := by
    ext ⟨y, _⟩
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, Subtype.ext_iff.mp hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨⟨z, ⟨z, rfl⟩⟩, Subtype.ext hz⟩⟩
  rw [hset]; exact hc.preimage e₀.continuous

private lemma restrictRangePow_zero_closedComplemented_ker {T : X →L[𝕜] X}
    (hc : T.ker.ClosedComplemented) : (T.restrictRangePow 0).ker.ClosedComplemented := by
  obtain ⟨P, hP⟩ := hc
  let ek := restrictRangePowZeroKerEquiv T
  refine ⟨ek.symm.toContinuousLinearMap.comp
    (P.comp (rangePowZeroEquiv T).toContinuousLinearMap), fun y ↦ ?_⟩
  exact (congrArg ek.symm (hP (ek y))).trans (ek.symm_apply_apply y)

private lemma isUpperSemiFredholm_restrictRangePow_zero {T : X →L[𝕜] X}
    (hT : T.IsUpperSemiFredholm) : (T.restrictRangePow 0).IsUpperSemiFredholm :=
  ⟨restrictRangePow_zero_isStrictMap hT.isStrictMap,
    restrictRangePow_zero_isClosed_range hT.isClosed_range,
    have := hT.finite_ker; (restrictRangePowZeroKerEquiv T).symm.finiteDimensional,
    restrictRangePow_zero_closedComplemented_ker hT.closedComplemented_ker⟩

private lemma isLowerSemiFredholm_restrictRangePow_zero {T : X →L[𝕜] X}
    (hT : T.IsLowerSemiFredholm) : (T.restrictRangePow 0).IsLowerSemiFredholm := by
  let e₀ := rangePowZeroEquiv T
  let φ : X →ₗ[𝕜] ((T ^ 0).range ⧸ (T.restrictRangePow 0).range) :=
    (T.restrictRangePow 0).range.mkQ.comp (e₀.symm : X →ₗ[𝕜] (T ^ 0).range)
  have hφ_surj : Function.Surjective φ :=
    (Submodule.Quotient.mk_surjective _).comp e₀.symm.surjective
  have hφ_ker : LinearMap.ker φ = T.range := by
    ext x
    rw [LinearMap.mem_ker, show φ x = Submodule.Quotient.mk ⟨x, ⟨x, rfl⟩⟩ from rfl,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, congrArg Subtype.val hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨⟨z, ⟨z, rfl⟩⟩, Subtype.ext hz⟩⟩
  have := hT.finite_coker
  exact ⟨restrictRangePow_zero_isStrictMap hT.isStrictMap,
    restrictRangePow_zero_isClosed_range hT.isClosed_range,
    ((φ.quotKerEquivOfSurjective hφ_surj).symm.trans
      (Submodule.quotEquivOfEq _ _ hφ_ker)).symm.finiteDimensional,
    restrictRangePow_zero_closedComplemented_ker hT.closedComplemented_ker⟩

private lemma isFredholm_restrictRangePow_zero {T : X →L[𝕜] X} (hT : T.IsFredholm) :
    (T.restrictRangePow 0).IsFredholm :=
  (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
    ⟨isUpperSemiFredholm_restrictRangePow_zero hT.isUpperSemiFredholm,
      isLowerSemiFredholm_restrictRangePow_zero hT.isLowerSemiFredholm⟩

/-- Every upper semi-Fredholm operator is upper semi-B-Fredholm (at index $n = 0$). -/
theorem IsUpperSemiFredholm.isUpperSemiBFredholm {T : X →L[𝕜] X} (hT : T.IsUpperSemiFredholm) :
    T.IsUpperSemiBFredholm :=
  ⟨0, isClosed_range_pow_zero T, isUpperSemiFredholm_restrictRangePow_zero hT⟩

/-- Every lower semi-Fredholm operator is lower semi-B-Fredholm (at index $n = 0$). -/
theorem IsLowerSemiFredholm.isLowerSemiBFredholm {T : X →L[𝕜] X} (hT : T.IsLowerSemiFredholm) :
    T.IsLowerSemiBFredholm :=
  ⟨0, isClosed_range_pow_zero T, isLowerSemiFredholm_restrictRangePow_zero hT⟩

/-- Every Fredholm operator is B-Fredholm (at index $n = 0$). -/
theorem IsFredholm.isBFredholm {T : X →L[𝕜] X} (hT : T.IsFredholm) : T.IsBFredholm :=
  ⟨0, isClosed_range_pow_zero T, isFredholm_restrictRangePow_zero hT⟩

/-- Every B-Fredholm operator is upper semi-B-Fredholm. -/
theorem IsBFredholm.isUpperSemiBFredholm {T : X →L[𝕜] X} (hT : T.IsBFredholm) :
    T.IsUpperSemiBFredholm :=
  let ⟨n, hcl, hf⟩ := hT; ⟨n, hcl, hf.isUpperSemiFredholm⟩

/-- Every B-Fredholm operator is lower semi-B-Fredholm. -/
theorem IsBFredholm.isLowerSemiBFredholm {T : X →L[𝕜] X} (hT : T.IsBFredholm) :
    T.IsLowerSemiBFredholm :=
  let ⟨n, hcl, hf⟩ := hT; ⟨n, hcl, hf.isLowerSemiFredholm⟩

/-- A B-Fredholm operator is simultaneously upper and lower semi-B-Fredholm; conversely, if a
single iteration index witnesses both, then $T$ is B-Fredholm. -/
theorem isBFredholm_of_same_index_semi {T : X →L[𝕜] X} {n : ℕ}
    (hcl : IsClosed ((T ^ n).range : Set X))
    (hu : (T.restrictRangePow n).IsUpperSemiFredholm)
    (hl : (T.restrictRangePow n).IsLowerSemiFredholm) :
    T.IsBFredholm :=
  ⟨n, hcl, (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr ⟨hu, hl⟩⟩

private noncomputable def rangePowSuccIncl (T : X →L[𝕜] X) (n : ℕ) :
    (T ^ (n + 1)).range →L[𝕜] (T ^ n).range where
  toLinearMap := Submodule.inclusion (range_pow_antitone T (Nat.le_succ n))
  cont := continuous_subtypeVal.subtype_mk _

private lemma range_rangePowSuccIncl (T : X →L[𝕜] X) (n : ℕ) :
    (rangePowSuccIncl T n).range = (T.restrictRangePow n).range := by
  ext ⟨y, hy⟩
  simp only [LinearMap.mem_range, rangePowSuccIncl]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, ⟨x, rfl⟩⟩, hxy⟩
    have hy_eq : y = T ((T ^ n) x) := (congrArg Subtype.val hxy).symm.trans (pow_succ_apply T n x)
    exact ⟨⟨(T ^ n) x, ⟨x, rfl⟩⟩, Subtype.ext hy_eq.symm⟩
  · rintro ⟨⟨_, ⟨x, rfl⟩⟩, hxy⟩
    have hy_eq : (T ^ (n + 1)) x = y := (pow_succ_apply T n x).trans (congrArg Subtype.val hxy)
    exact ⟨⟨y, ⟨x, hy_eq⟩⟩, rfl⟩

private lemma isClosed_range_pow_succ_of_isClosed_range_restrict {T : X →L[𝕜] X} {n : ℕ}
    (hRn : IsClosed ((T ^ n).range : Set X))
    (hTn : IsClosed (((T.restrictRangePow n).range : Submodule 𝕜 (T ^ n).range) :
      Set (T ^ n).range)) :
    IsClosed ((T ^ (n + 1)).range : Set X) := by
  have himg : ((T ^ (n + 1)).range : Set X) =
      Subtype.val '' (((T.restrictRangePow n).range : Submodule 𝕜 (T ^ n).range) :
        Set (T ^ n).range) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_image, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨(T ^ (n + 1)) x, range_pow_antitone T (Nat.le_succ n) ⟨x, rfl⟩⟩, ?_, rfl⟩
      exact ⟨⟨(T ^ n) x, ⟨x, rfl⟩⟩, Subtype.ext (pow_succ_apply T n x).symm⟩
    · rintro ⟨_, ⟨⟨_, ⟨x, rfl⟩⟩, h⟩, rfl⟩
      exact ⟨x, (pow_succ_apply T n x).trans (congrArg Subtype.val h)⟩
  rw [himg]
  exact hRn.isClosedEmbedding_subtypeVal.isClosedMap _ hTn

private lemma isUpperSemiFredholm_restrictRangePow_succ [IsRCLikeNormedField 𝕜]
    [CompleteSpace X] {T : X →L[𝕜] X} {n : ℕ} (hRn : IsClosed ((T ^ n).range : Set X))
    (hu : (T.restrictRangePow n).IsUpperSemiFredholm) :
    IsClosed ((T ^ (n + 1)).range : Set X) ∧ (T.restrictRangePow (n + 1)).IsUpperSemiFredholm := by
  have hRn1 := isClosed_range_pow_succ_of_isClosed_range_restrict hRn hu.isClosed_range
  have : CompleteSpace (T ^ n).range := hRn.completeSpace_coe
  have : CompleteSpace (T ^ (n + 1)).range := hRn1.completeSpace_coe
  let ι := rangePowSuccIncl T n
  have hι_ker : ι.ker = ⊥ :=
    eq_bot_iff.mpr fun ⟨y, _⟩ hy ↦ by
      change ι ⟨y, _⟩ = 0 at hy
      exact Subtype.ext (congrArg (Subtype.val : (T ^ n).range → X) hy)
  have hι_fin : FiniteDimensional 𝕜 ι.ker := hι_ker ▸ inferInstance
  have hι_cl : IsClosed (ι.range : Set (T ^ n).range) := by
    rw [range_rangePowSuccIncl]; exact hu.isClosed_range
  have hcomp_u : ((T.restrictRangePow n).comp ι).IsUpperSemiFredholm :=
    hu.comp (.of_isClosed_range_of_finite_ker ι hι_cl hι_fin)
  have hrange_eq : ((T.restrictRangePow (n + 1)).range : Set (T ^ (n + 1)).range) =
      ι ⁻¹' (((T.restrictRangePow n).comp ι).range : Set (T ^ n).range) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_preimage, LinearMap.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg ι hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext (congrArg (Subtype.val : (T ^ n).range → X) hz)⟩⟩
  have hcl_next : IsClosed (((T.restrictRangePow (n + 1)).range : Submodule 𝕜 _) :
      Set (T ^ (n + 1)).range) := hrange_eq ▸ hcomp_u.isClosed_range.preimage ι.continuous
  let φ_ker : (T.restrictRangePow (n + 1)).ker →ₗ[𝕜] (T.restrictRangePow n).ker :=
    { toFun := fun y ↦ ⟨ι y.val, by
        change T.restrictRangePow n (ι y.val) = 0
        exact Subtype.ext (congrArg (Subtype.val : (T ^ (n + 1)).range → X) y.property)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional 𝕜 (T.restrictRangePow n).ker := hu.finite_ker
  have hker_next : FiniteDimensional 𝕜 (T.restrictRangePow (n + 1)).ker :=
    FiniteDimensional.of_injective φ_ker fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val.val) h))
  exact ⟨hRn1, .of_isClosed_range_of_finite_ker _ hcl_next hker_next⟩

private lemma isLowerSemiFredholm_restrictRangePow_succ [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
    [CompleteSpace X] {T : X →L[𝕜] X} {n : ℕ} (hRn : IsClosed ((T ^ n).range : Set X))
    (hl : (T.restrictRangePow n).IsLowerSemiFredholm) :
    IsClosed ((T ^ (n + 1)).range : Set X) ∧ (T.restrictRangePow (n + 1)).IsLowerSemiFredholm := by
  have hRn1 := isClosed_range_pow_succ_of_isClosed_range_restrict hRn hl.isClosed_range
  have : CompleteSpace (T ^ n).range := hRn.completeSpace_coe
  have : CompleteSpace (T ^ (n + 1)).range := hRn1.completeSpace_coe
  let ι := rangePowSuccIncl T n
  have hι_cofg : ι.range.CoFG := by rw [range_rangePowSuccIncl]; exact hl.finite_coker
  have hcomp_coker : ((T.restrictRangePow n).comp ι).HasClosedFiniteCoker :=
    hl.hasClosedFiniteCoker.comp (.of_cofg_range ι hι_cofg)
  have hle_map : (T.restrictRangePow (n + 1)).range ≤
      Submodule.comap (ι : _ →ₗ[𝕜] _) ((T.restrictRangePow n).comp ι).range := by
    rintro y ⟨z, hz⟩
    exact ⟨z, congrArg ι hz⟩
  let ψ : ((T ^ (n + 1)).range ⧸ (T.restrictRangePow (n + 1)).range) →ₗ[𝕜]
      ((T ^ n).range ⧸ ((T.restrictRangePow n).comp ι).range) :=
    (T.restrictRangePow (n + 1)).range.mapQ _ (ι : _ →ₗ[𝕜] _) hle_map
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (ι y) =
      (0 : (T ^ n).range ⧸ ((T.restrictRangePow n).comp ι).range) at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    rcases hq with ⟨z, hz⟩
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact ⟨z, Subtype.ext (congrArg (Subtype.val : (T ^ n).range → X) hz)⟩
  have : FiniteDimensional 𝕜 ((T ^ n).range ⧸ ((T.restrictRangePow n).comp ι).range) :=
    hcomp_coker.finite_coker
  have hcofg_next : (T.restrictRangePow (n + 1)).range.CoFG :=
    FiniteDimensional.of_injective ψ hψ_inj
  have hc_next := HasClosedFiniteCoker.of_cofg_range (T.restrictRangePow (n + 1)) hcofg_next
  let K_n := (T.restrictRangePow n).ker
  let M := ι.range
  have hM_eq : M = (T.restrictRangePow n).range := range_rangePowSuccIncl T n
  have : FiniteDimensional 𝕜 ((T ^ n).range ⧸ M) := hι_cofg
  let qK : K_n →ₗ[𝕜] ((T ^ n).range ⧸ M) := M.mkQ.comp K_n.subtype
  have hqK_ker : LinearMap.ker qK = M.comap K_n.subtype := by ext x; simp [qK]
  have : FiniteDimensional 𝕜 (K_n ⧸ M.comap K_n.subtype) :=
    FiniteDimensional.of_injective
      ((LinearMap.range qK).subtype.comp (qK.quotKerEquivRange.toLinearMap.comp
        (Submodule.quotEquivOfEq _ _ hqK_ker.symm).toLinearMap))
      fun _ _ hab ↦ (Submodule.quotEquivOfEq _ _ hqK_ker.symm).injective
        (qK.quotKerEquivRange.injective (Subtype.ext hab))
  obtain ⟨F₀, hF₀⟩ := (M.comap K_n.subtype).exists_isCompl
  have : FiniteDimensional 𝕜 F₀ := (Submodule.quotientEquivOfIsCompl _ _ hF₀).finiteDimensional
  let F : Submodule 𝕜 (T ^ n).range := Submodule.map K_n.subtype F₀
  have : FiniteDimensional 𝕜 F := Module.Finite.map F₀ K_n.subtype
  obtain ⟨Z_n, hKZ⟩ := hl.closedComplemented_ker.exists_isTopCompl
  have hFZ_closed : IsClosed ((F ⊔ Z_n : Submodule 𝕜 (T ^ n).range) : Set (T ^ n).range) := by
    rw [sup_comm]
    exact Submodule.isClosed_sup_finiteDimensional Z_n F hKZ.symm.closedComplemented.isClosed
  have hKM_closed : IsClosed ((K_n ⊓ M : Submodule 𝕜 (T ^ n).range) : Set (T ^ n).range) :=
    (T.restrictRangePow n).isClosed_ker.inter (hM_eq ▸ hl.isClosed_range)
  have hcompl_KM : IsCompl (K_n ⊓ M) (F ⊔ Z_n) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨hxKM, hxFZ⟩ ↦ ?_, fun h ↦ by simp [h]⟩
      rcases Submodule.mem_sup.mp hxFZ with ⟨f, hfF, z, hzZ, rfl⟩
      rcases Submodule.mem_map.mp hfF with ⟨f₀, hf₀, rfl⟩
      have hzK : z ∈ K_n := by
        have : (f₀.val + z) - f₀.val ∈ K_n := K_n.sub_mem hxKM.1 f₀.property
        simpa using this
      have hz0 : z = 0 := by
        have hmem : z ∈ K_n ⊓ Z_n := ⟨hzK, hzZ⟩
        rwa [hKZ.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hf_comap : f₀ ∈ M.comap K_n.subtype := by simpa [hz0] using hxKM.2
      have hf0 : f₀ = 0 := by
        have hmem : f₀ ∈ (M.comap K_n.subtype) ⊓ F₀ := ⟨hf_comap, hf₀⟩
        rwa [hF₀.inf_eq_bot, Submodule.mem_bot] at hmem
      simp [hf0, hz0]
    · rw [eq_top_iff]
      intro x _
      have hxKZ : x ∈ K_n ⊔ Z_n := by rw [hKZ.isCompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hxKZ with ⟨k, hk, z, hz, rfl⟩
      have hk_top : (⟨k, hk⟩ : K_n) ∈ (M.comap K_n.subtype) ⊔ F₀ := by
        rw [hF₀.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hk_top with ⟨u, hu, f₀, hf₀, hukf⟩
      have hkeq : k = u.val + f₀.val := (congrArg Subtype.val hukf).symm
      rw [hkeq, add_assoc]
      exact Submodule.add_mem_sup ⟨u.property, hu⟩
        (Submodule.add_mem_sup (Submodule.mem_map_of_mem hf₀) hz)
  let htop := hcompl_KM.isTopCompl_of_isClosed hKM_closed hFZ_closed
  let P : (T ^ n).range →L[𝕜] ↥(K_n ⊓ M) := (K_n ⊓ M).projectionOntoL (F ⊔ Z_n) htop
  have hP_mem (y : (T ^ (n + 1)).range) : (P (ι y)).val.val ∈ (T ^ (n + 1)).range := by
    rcases (P (ι y)).property.2 with ⟨w, hw⟩
    rw [show ((P (ι y)).val : (T ^ n).range).val = (ι w).val from congrArg Subtype.val hw.symm]
    exact w.property
  have hQ_ker (y : (T ^ (n + 1)).range) :
      (⟨(P (ι y)).val.val, hP_mem y⟩ : (T ^ (n + 1)).range) ∈ (T.restrictRangePow (n + 1)).ker :=
    Subtype.ext (congrArg (Subtype.val : (T ^ n).range → X) (P (ι y)).property.1)
  have hQ_cont : Continuous (fun y : (T ^ (n + 1)).range ↦ (P (ι y)).val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp (P.continuous.comp ι.continuous))
  let Q : (T ^ (n + 1)).range →L[𝕜] (T.restrictRangePow (n + 1)).ker :=
    { toFun := fun y ↦ ⟨⟨(P (ι y)).val.val, hP_mem y⟩, hQ_ker y⟩
      map_add' := fun a b ↦ by ext; simp [map_add]
      map_smul' := fun c a ↦ by ext; simp [map_smul]
      cont := (hQ_cont.subtype_mk hP_mem).subtype_mk hQ_ker }
  refine ⟨hRn1, hc_next.isStrictMap, hc_next.isClosed_range, hc_next.finite_coker, ⟨Q, fun y ↦ ?_⟩⟩
  have hyKM : ι y.val ∈ K_n ⊓ M :=
    ⟨Subtype.ext (congrArg (Subtype.val : (T ^ (n + 1)).range → X) y.property), ⟨y.val, rfl⟩⟩
  have hPy := Submodule.projectionOntoL_apply_left htop ⟨ι y.val, hyKM⟩
  ext
  exact congrArg (fun z : ↥(K_n ⊓ M) ↦ (z.val : X)) hPy

private lemma isUpperSemiBFredholm_add [IsRCLikeNormedField 𝕜]
    [CompleteSpace X] {T : X →L[𝕜] X} {n : ℕ}
    (hcl : IsClosed ((T ^ n).range : Set X)) (hu : (T.restrictRangePow n).IsUpperSemiFredholm) :
    ∀ k : ℕ, IsClosed ((T ^ (n + k)).range : Set X) ∧
      (T.restrictRangePow (n + k)).IsUpperSemiFredholm
  | 0 => ⟨hcl, hu⟩
  | k + 1 =>
    let ⟨hcl_k, hu_k⟩ := isUpperSemiBFredholm_add hcl hu k
    isUpperSemiFredholm_restrictRangePow_succ hcl_k hu_k

private lemma isLowerSemiBFredholm_add [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
    [CompleteSpace X] {T : X →L[𝕜] X} {n : ℕ}
    (hcl : IsClosed ((T ^ n).range : Set X)) (hl : (T.restrictRangePow n).IsLowerSemiFredholm) :
    ∀ k : ℕ, IsClosed ((T ^ (n + k)).range : Set X) ∧
      (T.restrictRangePow (n + k)).IsLowerSemiFredholm
  | 0 => ⟨hcl, hl⟩
  | k + 1 =>
    let ⟨hcl_k, hl_k⟩ := isLowerSemiBFredholm_add hcl hl k
    isLowerSemiFredholm_restrictRangePow_succ hcl_k hl_k

/-- Over Banach spaces over $\mathbb{R}$ or $\mathbb{C}$, an operator $T \in \mathcal{B}(X)$
is B-Fredholm iff it is both upper semi-B-Fredholm and lower semi-B-Fredholm. -/
theorem isBFredholm_iff_isUpperSemiBFredholm_and_isLowerSemiBFredholm
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace X] {T : X →L[𝕜] X} :
    T.IsBFredholm ↔ T.IsUpperSemiBFredholm ∧ T.IsLowerSemiBFredholm := by
  refine ⟨fun h ↦ ⟨h.isUpperSemiBFredholm, h.isLowerSemiBFredholm⟩,
    fun ⟨⟨n₁, hcl₁, hu₁⟩, ⟨n₂, hcl₂, hl₂⟩⟩ ↦ ?_⟩
  let m := max n₁ n₂
  obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_add_of_le (le_max_left n₁ n₂)
  obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_add_of_le (le_max_right n₁ n₂)
  have hu_m := (isUpperSemiBFredholm_add hcl₁ hu₁ k₁).2
  have hl_m := (isLowerSemiBFredholm_add hcl₂ hl₂ k₂).2
  rw [← hk₁] at hu_m
  rw [← hk₂] at hl_m
  exact isBFredholm_of_same_index_semi (hk₁ ▸ (isUpperSemiBFredholm_add hcl₁ hu₁ k₁).1) hu_m hl_m

private noncomputable def restrictRangePowKerEquiv (T : X →L[𝕜] X) (n : ℕ) :
    ((T.restrictRangePow n : (T ^ n).range →L[𝕜] (T ^ n).range) :
      (T ^ n).range →ₗ[𝕜] (T ^ n).range).ker ≃ₗ[𝕜]
      (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X) where
  toFun y := ⟨y.val.val, Subtype.ext_iff.mp y.property, y.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, Subtype.ext x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def restrictRangePowCokerEquiv (T : X →L[𝕜] X) (n : ℕ) :
    ((T ^ n).range ⧸ (T.restrictRangePow n).range) ≃ₗ[𝕜]
      (X ⧸ (T.range ⊔ (T ^ n).ker)) := by
  let φ : X →ₗ[𝕜] ((T ^ n).range ⧸ (T.restrictRangePow n).range) :=
    { toFun := fun x ↦ Submodule.Quotient.mk ⟨(T ^ n) x, ⟨x, rfl⟩⟩
      map_add' := fun a b ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ a b)
      map_smul' := fun c a ↦ by
        rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (map_smul _ c a) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  have hφ_ker : LinearMap.ker φ = T.range ⊔ (T ^ n).ker := by
    ext x
    rw [LinearMap.mem_ker, show φ x = Submodule.Quotient.mk ⟨(T ^ n) x, ⟨x, rfl⟩⟩ from rfl,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, ⟨u, rfl⟩⟩, hu⟩
      have hu_val : T ((T ^ n) u) = (T ^ n) x := congrArg Subtype.val hu
      have heq : (T ^ n) (x - T u) = 0 := by
        rw [map_sub, ← pow_apply_comm, hu_val, sub_self]
      exact Submodule.mem_sup.mpr ⟨T u, ⟨u, rfl⟩, x - T u, heq, add_sub_cancel _ _⟩
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u, rfl⟩, z, hz, hxz⟩
      change T u + z = x at hxz
      refine ⟨⟨(T ^ n) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
      change T ((T ^ n) u) = (T ^ n) x
      rw [pow_apply_comm, ← hxz, map_add, show (T ^ n) z = 0 from hz, add_zero]
  exact (φ.quotKerEquivOfSurjective hφ_surj).symm.trans (Submodule.quotEquivOfEq _ _ hφ_ker)

/-- Dimension formula for the index of $T|_{\mathcal{R}(T^n)}$:
$\mathrm{ind}(T|_{\mathcal{R}(T^n)}) = \dim(\mathcal{N}(T)\cap\mathcal{R}(T^n)) -
\dim(X/(\mathcal{R}(T)+\mathcal{N}(T^n)))$. -/
theorem restrictRangePow_index_eq_finrank_sub (T : X →L[𝕜] X) (n : ℕ) :
    (T.restrictRangePow n).index =
      (Module.finrank 𝕜 (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X) : ℤ) -
        (Module.finrank 𝕜 (X ⧸ (T.range ⊔ (T ^ n).ker)) : ℤ) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, (restrictRangePowKerEquiv T n).finrank_eq,
    (restrictRangePowCokerEquiv T n).finrank_eq]

/-- Stability of the restricted index from $n$ to $n + 1$ whenever $\mathcal{N}(T) \cap
\mathcal{R}(T^n)$ is finite-dimensional and $\mathcal{R}(T) + \mathcal{N}(T^n)$ has finite
codimension. -/
theorem restrictRangePow_index_succ_eq (T : X →L[𝕜] X) (n : ℕ)
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X))
    (hcofg : (T.range ⊔ (T ^ n).ker).CoFG) :
    (T.restrictRangePow (n + 1)).index = (T.restrictRangePow n).index := by
  let K_n : Submodule 𝕜 X := T.ker ⊓ (T ^ n).range
  let K₁ : Submodule 𝕜 X := T.ker ⊓ (T ^ (n + 1)).range
  let M_n : Submodule 𝕜 X := T.range ⊔ (T ^ n).ker
  let M₁ : Submodule 𝕜 X := T.range ⊔ (T ^ (n + 1)).ker
  have hKle : K₁ ≤ K_n := inf_le_inf_left _ (range_pow_antitone T (Nat.le_succ n))
  have hMle : M_n ≤ M₁ := sup_le_sup_left (ker_pow_monotone T (Nat.le_succ n)) T.range
  let α : (T ^ (n + 1)).ker →ₗ[𝕜] (K_n ⧸ K₁.comap K_n.subtype) :=
    { toFun := fun x ↦ Submodule.Quotient.mk
        ⟨(T ^ n) x.val, show T ((T ^ n) x.val) =
            0 from (pow_succ_apply T n x.val).symm.trans x.property,
          ⟨x.val, rfl⟩⟩
      map_add' := fun a b ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (map_add _ a.val b.val)
      map_smul' := fun c a ↦ by
        rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (map_smul _ c a.val) }
  let β : (T ^ (n + 1)).ker →ₗ[𝕜] (M₁ ⧸ M_n.comap M₁.subtype) :=
    (M_n.comap M₁.subtype).mkQ.comp (Submodule.inclusion (le_sup_right : (T ^ (n + 1)).ker ≤ M₁))
  have hα_surj : Function.Surjective α := by
    rintro ⟨y, hyKer, ⟨x, hxy⟩⟩
    change (T ^ n) x = y at hxy
    refine ⟨⟨x, ?_⟩, congrArg Submodule.Quotient.mk (Subtype.ext hxy)⟩
    change (T ^ (n + 1)) x = 0
    rw [pow_succ_apply, hxy]; exact hyKer
  have hβ_surj : Function.Surjective β := by
    rintro ⟨z, hzM₁⟩
    rcases Submodule.mem_sup.mp hzM₁ with ⟨_, ⟨u, rfl⟩, w, hw, rfl⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    change (Submodule.Quotient.mk ⟨w, Submodule.mem_sup_right hw⟩ :
        M₁ ⧸ M_n.comap M₁.subtype) = Submodule.Quotient.mk ⟨_, hzM₁⟩
    rw [eq_comm, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_sub]
    dsimp only
    rw [add_sub_cancel_right]
    exact Submodule.mem_sup_left ⟨u, rfl⟩
  have hα_ker : LinearMap.ker α = M_n.comap (T ^ (n + 1)).ker.subtype := by
    ext ⟨x, hx⟩
    change (Submodule.Quotient.mk ⟨(T ^ n) x,
      (pow_succ_apply T n x).symm.trans hx, ⟨x, rfl⟩⟩ : K_n ⧸ K₁.comap K_n.subtype) = 0 ↔ x ∈ M_n
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_inf]
    refine ⟨fun ⟨_, ⟨u, hu⟩⟩ ↦ ?_, fun hxMn ↦ ?_⟩
    · have hu_val : (T ^ (n + 1)) u = (T ^ n) x := hu
      have hker_diff : (T ^ n) (x - T u) = 0 := by
        rw [map_sub, ← pow_apply_comm, ← pow_succ_apply, hu_val, sub_self]
      exact Submodule.mem_sup.mpr ⟨T u, ⟨u, rfl⟩, x - T u, hker_diff, add_sub_cancel _ _⟩
    · rcases Submodule.mem_sup.mp hxMn with ⟨_, ⟨u, rfl⟩, z, hz, hxz⟩
      change T u + z = x at hxz
      refine ⟨(pow_succ_apply T n x).symm.trans hx, ⟨u, ?_⟩⟩
      change (T ^ (n + 1)) u = (T ^ n) x
      rw [pow_succ_apply, pow_apply_comm, ← hxz, map_add, show (T ^ n) z = 0 from hz, add_zero]
  have hβ_ker : LinearMap.ker β = M_n.comap (T ^ (n + 1)).ker.subtype := by
    ext ⟨x, hx⟩
    simp [β]
  let e_step : (M₁ ⧸ M_n.comap M₁.subtype) ≃ₗ[𝕜] (K_n ⧸ K₁.comap K_n.subtype) :=
    (β.quotKerEquivOfSurjective hβ_surj).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hβ_ker.trans hα_ker.symm)).trans
        (α.quotKerEquivOfSurjective hα_surj))
  have : FiniteDimensional 𝕜 K_n := hfin
  have : FiniteDimensional 𝕜 (X ⧸ M_n) := hcofg
  have hK_sum := Submodule.finrank_quotient_add_finrank (K₁.comap K_n.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hKle).finrank_eq] at hK_sum
  let fac := Submodule.factor hMle
  have hfac_sum := LinearMap.finrank_range_add_finrank_ker fac
  have hfac_range : LinearMap.range fac = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.factor_surjective hMle)
  have hfac_range_dim : Module.finrank 𝕜 (LinearMap.range fac) = Module.finrank 𝕜 (X ⧸ M₁) := by
    rw [hfac_range]; exact Submodule.topEquiv.finrank_eq
  let qM : M₁ →ₗ[𝕜] LinearMap.ker fac :=
    (M_n.mkQ.domRestrict M₁).codRestrict (LinearMap.ker fac) fun ⟨x, hx⟩ ↦ by
      change fac (M_n.mkQ x) = 0
      rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
  have hqM_surj : Function.Surjective qM := by
    rintro ⟨y, hy⟩
    rcases Submodule.Quotient.mk_surjective M_n y with ⟨x, rfl⟩
    have hxM₁ : x ∈ M₁ := by
      change fac (M_n.mkQ x) = 0 at hy
      rwa [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    exact ⟨⟨x, hxM₁⟩, rfl⟩
  have hqM_ker : LinearMap.ker qM = M_n.comap M₁.subtype := by
    ext ⟨x, hx⟩; simp [qM]
  have hfac_ker_dim : Module.finrank 𝕜 (LinearMap.ker fac) =
      Module.finrank 𝕜 (M₁ ⧸ M_n.comap M₁.subtype) :=
    ((Submodule.quotEquivOfEq _ _ hqM_ker).symm.trans
      (qM.quotKerEquivOfSurjective hqM_surj)).symm.finrank_eq
  rw [hfac_range_dim, hfac_ker_dim, e_step.finrank_eq] at hfac_sum
  rw [restrictRangePow_index_eq_finrank_sub, restrictRangePow_index_eq_finrank_sub]
  change (Module.finrank 𝕜 K₁ : ℤ) - (Module.finrank 𝕜 (X ⧸ M₁) : ℤ) =
    (Module.finrank 𝕜 K_n : ℤ) - (Module.finrank 𝕜 (X ⧸ M_n) : ℤ)
  omega

/-- Stability of the restricted index along $n \le m$ whenever $\mathcal{N}(T) \cap
\mathcal{R}(T^n)$ is finite-dimensional and $\mathcal{R}(T) + \mathcal{N}(T^n)$ has finite
codimension. -/
theorem restrictRangePow_index_eq_of_le (T : X →L[𝕜] X) {n m : ℕ} (hnm : n ≤ m)
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X))
    (hcofg : (T.range ⊔ (T ^ n).ker).CoFG) :
    (T.restrictRangePow m).index = (T.restrictRangePow n).index := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simp
  | succ k ih =>
    have hfin_k : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (n + k)).range : Submodule 𝕜 X) := by
      have := hfin
      exact Submodule.finiteDimensional_of_le
        (inf_le_inf_left _ (range_pow_antitone T (Nat.le_add_right n k)))
    have hcofg_k : (T.range ⊔ (T ^ (n + k)).ker).CoFG := by
      have : FiniteDimensional 𝕜 (X ⧸ (T.range ⊔ (T ^ n).ker)) := hcofg
      exact Module.Finite.of_surjective
        (Submodule.factor (sup_le_sup_left (ker_pow_monotone T (Nat.le_add_right n k)) T.range))
        (Submodule.factor_surjective _)
    exact (restrictRangePow_index_succ_eq T (n + k) hfin_k hcofg_k).trans
      (ih (Nat.le_add_right n k))

private lemma finite_ker_and_cofg_of_isFredholm_restrictRangePow {T : X →L[𝕜] X} {n : ℕ}
    (hf : (T.restrictRangePow n).IsFredholm) :
    FiniteDimensional 𝕜 (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X) ∧
      (T.range ⊔ (T ^ n).ker).CoFG := by
  have : FiniteDimensional 𝕜 (T.restrictRangePow n).ker := hf.finite_ker
  have : FiniteDimensional 𝕜 ((T ^ n).range ⧸ (T.restrictRangePow n).range) := hf.finite_coker
  exact ⟨(restrictRangePowKerEquiv T n).finiteDimensional,
    (restrictRangePowCokerEquiv T n).finiteDimensional⟩

/-- Independence of the restricted index $\mathrm{ind}(T|_{\mathcal{R}(T^n)})$ across any two
iteration indices $n_1, n_2$ where the restriction is Fredholm. -/
theorem restrictRangePow_index_eq_of_isFredholm {T : X →L[𝕜] X} {n₁ n₂ : ℕ}
    (h₁ : (T.restrictRangePow n₁).IsFredholm) (h₂ : (T.restrictRangePow n₂).IsFredholm) :
    (T.restrictRangePow n₁).index = (T.restrictRangePow n₂).index := by
  rcases le_total n₁ n₂ with hle | hle
  · obtain ⟨hfin, hcofg⟩ := finite_ker_and_cofg_of_isFredholm_restrictRangePow h₁
    exact (restrictRangePow_index_eq_of_le T hle hfin hcofg).symm
  · obtain ⟨hfin, hcofg⟩ := finite_ker_and_cofg_of_isFredholm_restrictRangePow h₂
    exact restrictRangePow_index_eq_of_le T hle hfin hcofg

/-- Well-definedness of `ContinuousLinearMap.bfredholmIndex`: for any $n$ such that
$\mathcal{R}(T^n)$ is closed and $T|_{\mathcal{R}(T^n)}$ is Fredholm,
`T.bfredholmIndex = (T.restrictRangePow n).index`. -/
theorem bfredholmIndex_eq_index_of_isFredholm_restrictRangePow {T : X →L[𝕜] X} {n : ℕ}
    (hcl : IsClosed ((T ^ n).range : Set X)) (hf : (T.restrictRangePow n).IsFredholm) :
    T.bfredholmIndex = (T.restrictRangePow n).index := by
  classical
  have hB : T.IsBFredholm := ⟨n, hcl, hf⟩
  rw [bfredholmIndex_def, dite_eq_left_of_eq_true (eq_true hB)]
  exact restrictRangePow_index_eq_of_isFredholm (Classical.choose_spec hB).2 hf

/-- Dimension formula for the B-Fredholm index: whenever $\mathcal{R}(T^n)$ is closed and
$T|_{\mathcal{R}(T^n)}$ is Fredholm,
$\mathrm{ind}(T) = \dim(\mathcal{N}(T)\cap\mathcal{R}(T^n)) -
\dim(X/(\mathcal{R}(T)+\mathcal{N}(T^n)))$. -/
theorem bfredholmIndex_eq_finrank_sub_of_isFredholm_restrictRangePow {T : X →L[𝕜] X} {n : ℕ}
    (hcl : IsClosed ((T ^ n).range : Set X)) (hf : (T.restrictRangePow n).IsFredholm) :
    T.bfredholmIndex =
      (Module.finrank 𝕜 (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X) : ℤ) -
        (Module.finrank 𝕜 (X ⧸ (T.range ⊔ (T ^ n).ker)) : ℤ) :=
  (bfredholmIndex_eq_index_of_isFredholm_restrictRangePow hcl hf).trans
    (restrictRangePow_index_eq_finrank_sub T n)

/-- On every Fredholm operator $T$, the B-Fredholm index coincides with `T.index`. -/
theorem IsFredholm.bfredholmIndex_eq_index {T : X →L[𝕜] X} (hT : T.IsFredholm) :
    T.bfredholmIndex = T.index := by
  let e₀ := rangePowZeroEquiv T
  rw [bfredholmIndex_eq_index_of_isFredholm_restrictRangePow
    (isClosed_range_pow_zero T) (isFredholm_restrictRangePow_zero hT)]
  have heq : T.restrictRangePow 0 =
      (e₀.symm : X →L[𝕜] (T ^ 0).range).comp (T.comp (e₀ : (T ^ 0).range →L[𝕜] X)) := rfl
  rw [heq, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

private lemma finiteDimensional_range_of_mem_finiteRankTwoSidedIdeal {F : X →L[𝕜] X}
    (hF : F ∈ finiteRankTwoSidedIdeal 𝕜 X) : FiniteDimensional 𝕜 F.range := by
  rw [mem_finiteRankTwoSidedIdeal_iff, LinearMap.hasFiniteRange_iff_range] at hF
  exact Module.Finite.iff_fg.mpr hF

/-- If $E \in \mathcal{B}(X)$ satisfies $E^2 - E \in \mathcal{F}(X)$, then $\mathcal{N}(1 - E)$ is
closed and topologically complemented in $X$. -/
theorem closedComplemented_of_almost_idempotent [CompleteSpace 𝕜]
    [CompleteSpace X] {E : X →L[𝕜] X} (hE : E ^ 2 - E ∈ finiteRankTwoSidedIdeal 𝕜 X) :
    (1 - E).ker.ClosedComplemented := by
  let K : X →L[𝕜] X := E - E ^ 2
  have hK : K ∈ finiteRankTwoSidedIdeal 𝕜 X := by
    simpa [K] using (finiteRankTwoSidedIdeal 𝕜 X).neg_mem hE
  have : FiniteDimensional 𝕜 K.range := finiteDimensional_range_of_mem_finiteRankTwoSidedIdeal hK
  let A : Submodule 𝕜 X := (1 - E).ker
  let B : Submodule 𝕜 X := E.ker
  have hA_closed : IsClosed (A : Set X) := ContinuousLinearMap.isClosed_ker _
  have hB_closed : IsClosed (B : Set X) := ContinuousLinearMap.isClosed_ker _
  have h1E : ∀ y : X, (1 - E) y = y - E y := fun _ ↦ rfl
  have hAB_disj : Disjoint A B := by
    rw [disjoint_iff]
    ext x
    simp only [A, B, LinearMap.mem_ker, Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    change (1 - E) x = 0 at h1; change E x = 0 at h2
    rw [h1E, h2, sub_zero] at h1; exact h1
  have hKker_le : K.ker ≤ A ⊔ B := by
    intro x hxK
    have hK_eval : E x - E (E x) = 0 := hxK
    have h1 : E x ∈ A := hK_eval
    have h2 : (1 - E) x ∈ B := by
      change E ((1 - E) x) = 0; rw [h1E, map_sub]; exact hK_eval
    rw [show x = E x + (1 - E) x by simp]
    exact Submodule.add_mem_sup h1 h2
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hKW_inj : Function.Injective ((K : X →ₗ[𝕜] X).rangeRestrict.domRestrict W) := by
    intro w₁ w₂ hw
    have hsub : (w₁ : X) - (w₂ : X) ∈ (A ⊔ B) ⊓ W := by
      refine ⟨hKker_le ?_, Submodule.sub_mem W w₁.property w₂.property⟩
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hw
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hsub
    exact Subtype.ext (sub_eq_zero.mp hsub)
  have : FiniteDimensional 𝕜 W :=
    FiniteDimensional.of_injective ((K : X →ₗ[𝕜] X).rangeRestrict.domRestrict W) hKW_inj
  have hBW_closed : IsClosed ((B ⊔ W : Submodule 𝕜 X) : Set X) :=
    Submodule.isClosed_sup_finiteDimensional B W hB_closed
  have hcompl_A : IsCompl A (B ⊔ W) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, by rw [← sup_assoc, hW.sup_eq_top]⟩
    ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxA, hxBW⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    rcases Submodule.mem_sup.mp hxBW with ⟨b, hbB, w, hwW, rfl⟩
    have hw_in : w ∈ (A ⊔ B) ⊓ W := ⟨by
      rw [show w = (b + w) - b from (add_sub_cancel_left b w).symm]
      exact Submodule.sub_mem (A ⊔ B) (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hbB),
      hwW⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hw_in
    subst hw_in; rw [add_zero] at hxA
    have hab_in : b ∈ A ⊓ B := ⟨hxA, hbB⟩
    rw [hAB_disj.eq_bot, Submodule.mem_bot] at hab_in
    simp [hab_in]
  exact (hcompl_A.isTopCompl_of_isClosed hA_closed hBW_closed).closedComplemented

/-- For any finite-dimensional subspace $W \subseteq X$, the preimage $(T^m)^{-1}(W)$ is contained
in $\mathcal{N}(T^m) + W'$ for some finite-dimensional subspace $W' \subseteq X$. -/
theorem comap_pow_finiteDimensional_le
    (T : X →L[𝕜] X) (m : ℕ) {W : Submodule 𝕜 X} [FiniteDimensional 𝕜 W] :
    ∃ W' : Submodule 𝕜 X, FiniteDimensional 𝕜 W' ∧
      Submodule.comap ((T ^ m : X →L[𝕜] X) : X →ₗ[𝕜] X) W ≤ (T ^ m).ker ⊔ W' := by
  let U : Submodule 𝕜 X := Submodule.comap ((T ^ m : X →L[𝕜] X) : X →ₗ[𝕜] X) W
  let φ : U →ₗ[𝕜] W :=
    { toFun := fun u ↦ ⟨(T ^ m) u.val, u.property⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (T ^ m) a.val b.val)
      map_smul' := fun c a ↦ Subtype.ext (map_smul (T ^ m) c a.val) }
  let K₀ : Submodule 𝕜 U := LinearMap.ker φ
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl K₀
  have hC₀_inj : Function.Injective (φ.domRestrict C₀) := by
    intro a b hab
    have hsub : a.val - b.val ∈ K₀ ⊓ C₀ := by
      refine ⟨?_, Submodule.sub_mem C₀ a.property b.property⟩
      change (a : U) - (b : U) ∈ LinearMap.ker φ
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
    rw [hC₀.inf_eq_bot, Submodule.mem_bot] at hsub
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hsub)))
  have : FiniteDimensional 𝕜 C₀ := FiniteDimensional.of_injective (φ.domRestrict C₀) hC₀_inj
  let W' : Submodule 𝕜 X := Submodule.map U.subtype C₀
  refine ⟨W', Module.Finite.map C₀ U.subtype, fun x hxU ↦ ?_⟩
  have hx_split : (⟨x, hxU⟩ : U) ∈ K₀ ⊔ C₀ := by rw [hC₀.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx_split with ⟨k, hkK₀, c, hcC₀, hkc⟩
  have hxeq : (k : X) + (c : X) = x := congrArg Subtype.val hkc
  rw [← hxeq]
  exact Submodule.add_mem_sup (by rw [LinearMap.mem_ker]; exact congrArg Subtype.val hkK₀)
    (Submodule.mem_map_of_mem hcC₀)

/-- The stable iteration set $\Delta(T)$ is upward closed: $d \in \Delta(T)$ and $d \le m$ imply
$m \in \Delta(T)$. -/
theorem stableIterationSet_upward {T : X →L[𝕜] X} {d m : ℕ}
    (hd : d ∈ T.stableIterationSet) (hdm : d ≤ m) : m ∈ T.stableIterationSet := by
  intro r hmr
  rw [← hd m hdm, ← hd r (hdm.trans hmr)]

/-- When $\Delta(T)$ is nonempty, $\mathrm{dis}(T)$ equals the least element of $\Delta(T)$. -/
theorem stableIterationDegree_eq_natFind {T : X →L[𝕜] X}
    (hne : T.stableIterationSet.Nonempty) :
    T.stableIterationDegree = (@Nat.find _ (Classical.decPred _) hne : ℕ∞) := by
  rw [stableIterationDegree_def]
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _)
      ⟨@Nat.find _ (Classical.decPred _) hne, @Nat.find_spec _ (Classical.decPred _) hne, rfl⟩
  · refine le_csInf ⟨(@Nat.find _ (Classical.decPred _) hne : ℕ∞),
      @Nat.find _ (Classical.decPred _) hne, @Nat.find_spec _ (Classical.decPred _) hne, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr (@Nat.find_min' _ (Classical.decPred _) hne m hm)

/-- If $\mathrm{dis}(T) = d \in \mathbb{N}$, then $d \in \Delta(T)$. -/
theorem mem_stableIterationSet_of_stableIterationDegree_eq {T : X →L[𝕜] X} {d : ℕ}
    (hd : T.stableIterationDegree = d) : d ∈ T.stableIterationSet := by
  have hne : T.stableIterationSet.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [stableIterationDegree_def, hemp, Set.image_empty, sInf_empty] at hd
    exact ENat.top_ne_natCast d hd
  classical
  have hfind := stableIterationDegree_eq_natFind hne
  rw [hd] at hfind
  have hd_eq : d = Nat.find hne := WithTop.coe_inj.mp hfind
  rw [hd_eq]
  exact Nat.find_spec hne

private lemma ker_pow_succ_le_range_sup_ker_of_mem_stableIterationSet {T : X →L[𝕜] X} {d : ℕ}
    (hd : d ∈ T.stableIterationSet) :
    (T ^ (d + 1)).ker ≤ T.range ⊔ (T ^ d).ker := by
  intro x hx
  change (T ^ (d + 1)) x = 0 at hx
  have hTx_in : (T ^ d) x ∈ T.ker ⊓ (T ^ d).range := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    change T ((T ^ d) x) = 0
    have hpow : T ((T ^ d) x) = (T ^ (d + 1)) x := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
    rw [hpow, hx]
  rw [hd (d + 1) (Nat.le_succ d)] at hTx_in
  rcases hTx_in.2 with ⟨u, hu⟩
  change (T ^ (d + 1)) u = (T ^ d) x at hu
  have hu_eq : (T ^ d) (T u) = (T ^ d) x := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
    exact hu
  have hdiff_ker : x - T u ∈ (T ^ d).ker := by
    change (T ^ d) (x - T u) = 0
    rw [map_sub, hu_eq, sub_self]
  have hxeq : x = T u + (x - T u) := by abel
  rw [hxeq]
  exact Submodule.add_mem_sup ⟨u, rfl⟩ hdiff_ker

/-- If $d \in \Delta(T)$ and $d \le m$, then $\mathcal{R}(T) + \mathcal{N}(T^m) =
\mathcal{R}(T) + \mathcal{N}(T^d)$. -/
theorem range_sup_ker_pow_eq_of_mem_stableIterationSet {T : X →L[𝕜] X} {d m : ℕ}
    (hd : d ∈ T.stableIterationSet) (hdm : d ≤ m) :
    T.range ⊔ (T ^ m).ker = T.range ⊔ (T ^ d).ker := by
  refine le_antisymm ?_ (sup_le_sup_left (ker_pow_monotone T hdm) T.range)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdm
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [← Nat.add_assoc]
    have hd_r : d + r ∈ T.stableIterationSet := stableIterationSet_upward hd (Nat.le_add_right d r)
    calc T.range ⊔ (T ^ (d + r + 1)).ker
        ≤ T.range ⊔ (T.range ⊔ (T ^ (d + r)).ker) :=
          sup_le_sup_left (ker_pow_succ_le_range_sup_ker_of_mem_stableIterationSet hd_r) T.range
      _ = T.range ⊔ (T ^ (d + r)).ker := by rw [← sup_assoc, sup_idem]
      _ ≤ T.range ⊔ (T ^ d).ker := ihr (Nat.le_add_right d r)

end SubspaceStability

/-! ### 3. Atkinson-Type Theorem for Left B-Fredholm Operators -/

section LeftBFredholmAtkinson

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace X] in
/-- If $\mathcal{N}(T) \cap \mathcal{R}(T^d)$ is finite-dimensional, then so is
$\mathcal{N}(T^j) \cap \mathcal{R}(T^d)$ for every $j \in \mathbb{N}$. -/
theorem finiteDimensional_ker_pow_inf_range_of_mem_stableIterationSet {T : X →L[𝕜] X}
    {d : ℕ}
    (hfin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X)) (j : ℕ) :
    FiniteDimensional 𝕜 ((T ^ j).ker ⊓ (T ^ d).range : Submodule 𝕜 X) := by
  induction j with
  | zero =>
    have hbot : ((T ^ 0).ker ⊓ (T ^ d).range : Submodule 𝕜 X) = ⊥ := by
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot, pow_zero]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, hx ▸ Submodule.zero_mem _⟩⟩
    rw [hbot]
    infer_instance
  | succ j ih =>
    let U : Submodule 𝕜 X := (T ^ (j + 1)).ker ⊓ (T ^ d).range
    let V : Submodule 𝕜 X := (T ^ j).ker ⊓ (T ^ d).range
    let K : Submodule 𝕜 X := T.ker ⊓ (T ^ d).range
    let φ : U →ₗ[𝕜] V :=
      { toFun := fun u ↦ ⟨T u.val, by
          refine ⟨?_, T.mapsTo_range_pow d u.property.2⟩
          change (T ^ j) (T u.val) = 0
          have hpow : (T ^ j) (T u.val) = (T ^ (j + 1)) u.val := by
            rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
          rw [hpow]
          exact u.property.1⟩
        map_add' := fun a b ↦ Subtype.ext (map_add T a.val b.val)
        map_smul' := fun c a ↦ Subtype.ext (map_smul T c a.val) }
    let ψ : LinearMap.ker φ →ₗ[𝕜] K :=
      { toFun := fun k ↦ ⟨k.val.val, by
          have hk0 : φ k.val = 0 := k.property
          exact ⟨congrArg Subtype.val hk0, k.val.property.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hψ_inj : Function.Injective ψ := fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : K → X) hab))
    have : FiniteDimensional 𝕜 K := hfin
    have : FiniteDimensional 𝕜 V := ih
    have : FiniteDimensional 𝕜 (LinearMap.ker φ) := FiniteDimensional.of_injective ψ hψ_inj
    have : FiniteDimensional 𝕜 (LinearMap.range φ) := Submodule.finiteDimensional_of_le le_top
    have : FiniteDimensional 𝕜 (U ⧸ LinearMap.ker φ) :=
      LinearEquiv.finiteDimensional φ.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker φ)

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace X] in
/-- If $d \in \Delta(T)$ and $d \le m$, then $\mathcal{N}(T^j) \cap \mathcal{R}(T^d) =
\mathcal{N}(T^j) \cap \mathcal{R}(T^m)$ for all $j \in \mathbb{N}$. -/
theorem ker_pow_inf_range_pow_eq_of_mem_stableIterationSet {T : X →L[𝕜] X}
    {d : ℕ} (hd : d ∈ T.stableIterationSet) (j m : ℕ) (hdm : d ≤ m) :
    ((T ^ j).ker ⊓ (T ^ d).range : Submodule 𝕜 X) =
      ((T ^ j).ker ⊓ (T ^ m).range : Submodule 𝕜 X) := by
  induction j generalizing d m with
  | zero =>
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, pow_zero]
    exact ⟨fun ⟨hx, _⟩ ↦ ⟨hx, by
        change (1 : X →L[𝕜] X) x = 0 at hx
        have hx0 : x = 0 := hx
        rw [hx0]; exact Submodule.zero_mem _⟩,
      fun ⟨hx, _⟩ ↦ ⟨hx, by
        change (1 : X →L[𝕜] X) x = 0 at hx
        have hx0 : x = 0 := hx
        rw [hx0]; exact Submodule.zero_mem _⟩⟩
  | succ j ih =>
    refine le_antisymm ?_ (inf_le_inf_left _ (range_pow_antitone T hdm))
    rintro y ⟨hy_ker, hy_rd⟩
    refine ⟨hy_ker, ?_⟩
    rcases hy_rd with ⟨x, rfl⟩
    have hd1 : d + 1 ∈ T.stableIterationSet := fun k hk ↦ by
      rw [← hd (d + 1) (Nat.le_succ d), hd k (Nat.le_of_succ_le hk)]
    have hTy_in : T ((T ^ d) x) ∈ (T ^ j).ker ⊓ (T ^ (d + 1)).range := by
      refine ⟨?_, ⟨x, ?_⟩⟩
      · change (T ^ j) (T ((T ^ d) x)) = 0
        have hpow : (T ^ j) (T ((T ^ d) x)) = (T ^ (j + 1)) ((T ^ d) x) := by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
        rw [hpow]
        exact hy_ker
      · change (T ^ (d + 1)) x = T ((T ^ d) x)
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [ih hd1 (m + 1) (Nat.add_le_add_right hdm 1)] at hTy_in
    rcases hTy_in.2 with ⟨u, hu⟩
    change (T ^ (m + 1)) u = T ((T ^ d) x) at hu
    have hu_eq : T ((T ^ m) u) = T ((T ^ d) x) := by
      have hpow : T ((T ^ m) u) = (T ^ (m + 1)) u := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
      rw [hpow, hu]
    have hdiff_in : (T ^ d) x - (T ^ m) u ∈ T.ker ⊓ (T ^ d).range := by
      refine ⟨?_, Submodule.sub_mem _ ⟨x, rfl⟩ (range_pow_antitone T hdm ⟨u, rfl⟩)⟩
      change T ((T ^ d) x - (T ^ m) u) = 0
      rw [map_sub, hu_eq, sub_self]
    rw [hd m hdm] at hdiff_in
    have hsum : (T ^ d) x = ((T ^ d) x - (T ^ m) u) + (T ^ m) u := by abel
    change (T ^ d) x ∈ (T ^ m).range
    rw [hsum]
    exact Submodule.add_mem _ hdiff_in.2 ⟨u, rfl⟩

omit [CompleteSpace X] in
private lemma exists_closed_isCompl_of_near
    {M A W₁ W₂ : Submodule 𝕜 X} (hA : A.ClosedComplemented)
    [FiniteDimensional 𝕜 W₁] [FiniteDimensional 𝕜 W₂]
    (hM_le : M ≤ A ⊔ W₁) (hA_le : A ≤ M ⊔ W₂) :
    ∃ Z_M : Submodule 𝕜 X, IsCompl M Z_M ∧ IsClosed (Z_M : Set X) := by
  obtain ⟨Z_A, hZA⟩ := hA.exists_isTopCompl
  have hZ_A_closed : IsClosed (Z_A : Set X) := hZA.symm.closedComplemented.isClosed
  let B : Submodule 𝕜 X := W₂ ⊔ Z_A
  have hB_closed : IsClosed (B : Set X) := by
    rw [show B = Z_A ⊔ W₂ from sup_comm W₂ Z_A]
    exact Submodule.isClosed_sup_finiteDimensional Z_A W₂ hZ_A_closed
  let W : Submodule 𝕜 X := W₁ ⊔ W₂
  have : FiniteDimensional 𝕜 W := Submodule.finiteDimensional_sup W₁ W₂
  let PZ : X →L[𝕜] X := Z_A.projectionL A hZA.symm
  have hMB_le_fin : M ⊓ B ≤
      Submodule.map ((1 - PZ : X →L[𝕜] X) : X →ₗ[𝕜] X) W ⊔
      Submodule.map (PZ : X →ₗ[𝕜] X) W := by
    rintro x ⟨hxM, hxB⟩
    rcases Submodule.mem_sup.mp ((hM_le.trans (sup_le_sup_left le_sup_left A)) hxM) with
      ⟨a, haA, w₁, hw₁W, rfl⟩
    rcases Submodule.mem_sup.mp ((sup_le_sup_right le_sup_right Z_A) hxB) with
      ⟨w₂, hw₂W, z, hzZ, hwz⟩
    have hPZ_a : PZ a = 0 := (Submodule.projectionL_apply_eq_zero_iff hZA.symm).mpr haA
    have h1PZ_z : (1 - PZ) z = 0 := by
      change z - PZ z = 0
      rw [(Submodule.projectionL_eq_self_iff hZA.symm z).mpr hzZ, sub_self]
    have hsplit : a + w₁ = (1 - PZ) (a + w₁) + PZ (a + w₁) := by
      change a + w₁ = (a + w₁ - PZ (a + w₁)) + PZ (a + w₁); abel
    rw [hsplit, show (1 - PZ) (a + w₁) = (1 - PZ) w₂ by rw [← hwz, map_add, h1PZ_z, add_zero],
      show PZ (a + w₁) = PZ w₁ by rw [map_add, hPZ_a, zero_add]]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hw₂W) (Submodule.mem_map_of_mem hw₁W)
  have : FiniteDimensional 𝕜 (M ⊓ B : Submodule 𝕜 X) := Submodule.finiteDimensional_of_le hMB_le_fin
  obtain ⟨Z_M₀, hZM₀⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional (M ⊓ B : Submodule 𝕜 X)).exists_isTopCompl
  let Z_M : Submodule 𝕜 X := Z_M₀ ⊓ B
  have hB_split : B = (M ⊓ B) ⊔ Z_M := by
    refine le_antisymm ?_ (sup_le inf_le_right inf_le_right)
    intro b hbB
    rcases Submodule.mem_sup.mp (by rw [hZM₀.isCompl.sup_eq_top]; trivial :
        b ∈ (M ⊓ B) ⊔ Z_M₀) with ⟨u, huMB, z, hz₀, rfl⟩
    exact Submodule.add_mem_sup huMB ⟨hz₀, by
      simpa using Submodule.sub_mem B hbB huMB.2⟩
  refine ⟨Z_M, ?_, hZM₀.symm.closedComplemented.isClosed.inter hB_closed⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxM, hx₀, hxB⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    have hx_inf : x ∈ (M ⊓ B) ⊓ Z_M₀ := ⟨⟨hxM, hxB⟩, hx₀⟩
    rwa [hZM₀.isCompl.inf_eq_bot, Submodule.mem_bot] at hx_inf
  · rw [eq_top_iff]; intro x _
    rcases Submodule.mem_sup.mp (by rw [hZA.isCompl.sup_eq_top]; trivial : x ∈ A ⊔ Z_A) with
      ⟨a, haA, z, hzZ, rfl⟩
    rcases Submodule.mem_sup.mp (hA_le haA) with ⟨m, hmM, w₂, hw₂W, rfl⟩
    have hwzB : w₂ + z ∈ B := Submodule.add_mem_sup hw₂W hzZ
    rw [hB_split] at hwzB
    rcases Submodule.mem_sup.mp hwzB with ⟨u, huMB, zm, hzm, hwz_eq⟩
    rw [show (m + w₂) + z = (m + u) + zm by rw [add_assoc, ← hwz_eq, add_assoc]]
    exact Submodule.add_mem_sup (Submodule.add_mem M hmM huMB.1) hzm

/-- If $A$ is closed and complemented in $X$ and $\mathcal{R}(P_1) + \mathcal{N}(P_2)$ differs from
$A$ by finite-dimensional subspaces, then $\mathcal{R}(P_1) + \mathcal{N}(P_2)$ is closed and
topologically complemented in $X$. -/
theorem closedComplemented_range_sup_ker_of_near
    {P₁ P₂ : X →L[𝕜] X} {A W₁ W₂ : Submodule 𝕜 X}
    (hA : A.ClosedComplemented) [FiniteDimensional 𝕜 W₁] [FiniteDimensional 𝕜 W₂]
    (hM_le : P₁.range ⊔ P₂.ker ≤ A ⊔ W₁) (hA_le : A ≤ (P₁.range ⊔ P₂.ker) ⊔ W₂) :
    (P₁.range ⊔ P₂.ker).ClosedComplemented := by
  let M : Submodule 𝕜 X := P₁.range ⊔ P₂.ker
  obtain ⟨Z_M, hcompl_M, hZM_closed⟩ := exists_closed_isCompl_of_near hA hM_le hA_le
  have : CompleteSpace Z_M := hZM_closed.completeSpace_coe
  have : CompleteSpace P₂.ker := (ContinuousLinearMap.isClosed_ker P₂).completeSpace_coe
  let Ψ : X × P₂.ker × Z_M →L[𝕜] X :=
    (P₁.comp (ContinuousLinearMap.fst 𝕜 X (P₂.ker × Z_M))) +
      ((P₂.ker.subtypeL.comp (ContinuousLinearMap.fst 𝕜 P₂.ker Z_M)).comp
        (ContinuousLinearMap.snd 𝕜 X (P₂.ker × Z_M))) +
      ((Z_M.subtypeL.comp (ContinuousLinearMap.snd 𝕜 P₂.ker Z_M)).comp
        (ContinuousLinearMap.snd 𝕜 X (P₂.ker × Z_M)))
  have hΨ_surj : Function.Surjective Ψ := by
    intro x
    rcases Submodule.mem_sup.mp (by rw [hcompl_M.sup_eq_top]; trivial : x ∈ M ⊔ Z_M) with
      ⟨m, hmM, zm, hzm, rfl⟩
    rcases Submodule.mem_sup.mp hmM with ⟨_, ⟨y, rfl⟩, u, huP2, rfl⟩
    exact ⟨(y, ⟨u, huP2⟩, ⟨zm, hzm⟩), by simp [Ψ, add_assoc]⟩
  let S_closed : Set (X × P₂.ker × Z_M) := {p | p.2.2 = 0}
  have hS_closed : IsClosed S_closed :=
    isClosed_eq (continuous_snd.comp continuous_snd) continuous_const
  have hM_image : (M : Set X) = Ψ '' S_closed := by
    ext x; simp only [SetLike.mem_coe, Set.mem_image, S_closed, Set.mem_ofPred_eq]
    refine ⟨fun hxM ↦ ?_, ?_⟩
    · rcases Submodule.mem_sup.mp hxM with ⟨_, ⟨y, rfl⟩, u, huP2, rfl⟩
      exact ⟨(y, ⟨u, huP2⟩, 0), rfl, by simp [Ψ]⟩
    · rintro ⟨⟨y, u, zm⟩, hzm0, rfl⟩
      have hzm0' : zm = 0 := hzm0
      rw [show Ψ (y, u, zm) = P₁ y + u.val by simp [Ψ, hzm0']]
      exact Submodule.add_mem_sup ⟨y, rfl⟩ u.property
  have hM_compl_image : (M : Set X)ᶜ = Ψ '' S_closedᶜ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_image]
    refine ⟨fun hxM ↦ ?_, ?_⟩
    · obtain ⟨⟨y, u, zm⟩, rfl⟩ := hΨ_surj x
      exact ⟨(y, u, zm), fun hzm0 ↦ hxM (hM_image ▸ ⟨(y, u, zm), hzm0, rfl⟩), rfl⟩
    · rintro ⟨⟨y, u, zm⟩, hzm_ne, rfl⟩ hxM'
      rw [show Ψ (y, u, zm) = (P₁ y + u.val) + zm.val by simp [Ψ, add_assoc]] at hxM'
      have hzm_in : zm.val ∈ M ⊓ Z_M := ⟨by
        rw [show zm.val =
            ((P₁ y + u.val) + zm.val) - (P₁ y + u.val) from (add_sub_cancel_left _ _).symm]
        exact Submodule.sub_mem M hxM' (Submodule.add_mem_sup ⟨y, rfl⟩ u.property), zm.property⟩
      rw [hcompl_M.inf_eq_bot, Submodule.mem_bot] at hzm_in
      exact hzm_ne (Subtype.ext hzm_in)
  have hM_closed : IsClosed (M : Set X) := by
    rw [← isOpen_compl_iff, hM_compl_image]
    exact (Ψ.isOpenMap hΨ_surj) _ hS_closed.isOpen_compl
  exact (hcompl_M.isTopCompl_of_isClosed hM_closed hZM_closed).closedComplemented

/-- If $M$ is closed, $A$ is closed and complemented in $X$, and $M$ differs from $A$ by
finite-dimensional subspaces, then $M$ is topologically complemented in $X$. -/
theorem closedComplemented_of_near
    {M A W₁ W₂ : Submodule 𝕜 X} (hM_closed : IsClosed (M : Set X))
    (hA : A.ClosedComplemented) [FiniteDimensional 𝕜 W₁] [FiniteDimensional 𝕜 W₂]
    (hM_le : M ≤ A ⊔ W₁) (hA_le : A ≤ M ⊔ W₂) :
    M.ClosedComplemented :=
  let ⟨_, hcompl_M, hZM_closed⟩ := exists_closed_isCompl_of_near hA hM_le hA_le
  (hcompl_M.isTopCompl_of_isClosed hM_closed hZM_closed).closedComplemented

end LeftBFredholmAtkinson

section ZeroAndOneWitnesses

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- $0 \in \Delta(1)$ for the identity operator $1 \in \mathcal{B}(X)$. -/
theorem zero_mem_stableIterationSet_one : (0 : ℕ) ∈ (1 : X →L[𝕜] X).stableIterationSet := by
  intro m _; ext x; simp [pow_zero, one_pow]

/-- $\mathrm{dis}(1) = 0$ for the identity operator $1 \in \mathcal{B}(X)$. -/
@[simp] theorem stableIterationDegree_one : (1 : X →L[𝕜] X).stableIterationDegree = 0 :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨0, zero_mem_stableIterationSet_one, rfl⟩) bot_le

private lemma one_ker_inf_range_zero :
    ((1 : X →L[𝕜] X).ker ⊓ ((1 : X →L[𝕜] X) ^ 0).range : Submodule 𝕜 X) = ⊥ := by
  ext x; simp

private lemma one_range_sup_ker_zero :
    ((1 : X →L[𝕜] X).range ⊔ ((1 : X →L[𝕜] X) ^ 0).ker : Submodule 𝕜 X) = ⊤ := by
  ext x; simp only [Submodule.mem_sup, LinearMap.mem_range, Submodule.mem_top, iff_true]
  exact ⟨x, ⟨x, rfl⟩, 0, by simp, add_zero x⟩

/-- The identity operator $1 \in \mathcal{B}(X)$ is left B-Fredholm. -/
theorem isLeftBFredholm_one : (1 : X →L[𝕜] X).IsLeftBFredholm :=
  ⟨0, stableIterationDegree_one,
    (one_ker_inf_range_zero (𝕜 := 𝕜) (X := X)).symm ▸ inferInstance,
    (one_range_sup_ker_zero (𝕜 := 𝕜) (X := X)).symm ▸ Submodule.closedComplemented_top⟩

/-- The identity operator $1 \in \mathcal{B}(X)$ is right B-Fredholm. -/
theorem isRightBFredholm_one : (1 : X →L[𝕜] X).IsRightBFredholm :=
  ⟨0, stableIterationDegree_one,
    (one_range_sup_ker_zero (𝕜 := 𝕜) (X := X)).symm ▸ isClosed_univ,
    (one_range_sup_ker_zero (𝕜 := 𝕜) (X := X)).symm ▸ ⟨∅, Subsingleton.elim _ _⟩,
    (one_ker_inf_range_zero (𝕜 := 𝕜) (X := X)).symm ▸ Submodule.closedComplemented_bot⟩

/-- The identity operator $1 \in \mathcal{B}(X)$ is B-Fredholm. -/
theorem isBFredholm_one : (1 : X →L[𝕜] X).IsBFredholm := by
  refine ⟨0, ?_, ?_⟩
  · rw [show (((1 : X →L[𝕜] X) ^ 0).range : Submodule 𝕜 X) = ⊤ from
      eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩]
    exact isClosed_univ
  · let e : (((1 : X →L[𝕜] X) ^ 0).range : Submodule 𝕜 X) ≃L[𝕜]
        (((1 : X →L[𝕜] X) ^ 0).range : Submodule 𝕜 X) :=
      ContinuousLinearEquiv.refl 𝕜 _
    rw [show (1 : X →L[𝕜] X).restrictRangePow 0 = (e : _ →L[𝕜] _) from ContinuousLinearMap.ext
      fun _ ↦ rfl]
    exact e.isFredholm

/-- $1 \in \Delta(0)$ for the zero operator $0 \in \mathcal{B}(X)$. -/
theorem one_mem_stableIterationSet_zero : (1 : ℕ) ∈ (0 : X →L[𝕜] X).stableIterationSet := by
  intro m hm; ext x; simp [zero_pow (by omega : m ≠ 0)]

/-- $\mathrm{dis}(0) \le 1$ for the zero operator $0 \in \mathcal{B}(X)$. -/
theorem stableIterationDegree_zero_le_one : (0 : X →L[𝕜] X).stableIterationDegree ≤ 1 :=
  csInf_le (OrderBot.bddBelow _) ⟨1, one_mem_stableIterationSet_zero, rfl⟩

private lemma zero_bfredholm_subspace_aux :
    ∃ d : ℕ, (0 : X →L[𝕜] X).stableIterationDegree = d ∧
      ((0 : X →L[𝕜] X).ker ⊓ ((0 : X →L[𝕜] X) ^ d).range : Submodule 𝕜 X) = ⊥ ∧
      ((0 : X →L[𝕜] X).range ⊔ ((0 : X →L[𝕜] X) ^ d).ker : Submodule 𝕜 X) = ⊤ := by
  have hne : (0 : X →L[𝕜] X).stableIterationSet.Nonempty := ⟨1, one_mem_stableIterationSet_zero⟩
  have hdeg : (0 : X →L[𝕜] X).stableIterationDegree ≠ ⊤ := by
    classical rw [stableIterationDegree_eq_natFind hne]; exact WithTop.coe_ne_top
  set d := (0 : X →L[𝕜] X).stableIterationDegree.toNat
  have hd_eq : (0 : X →L[𝕜] X).stableIterationDegree = d := (ENat.natCast_toNat hdeg).symm
  have hd_le : d ≤ 1 := by
    have hcoe : (d : ℕ∞) ≤ (1 : ℕ) := by
      simpa [← hd_eq] using stableIterationDegree_zero_le_one (𝕜 := 𝕜) (X := X)
    exact WithTop.coe_le_coe.mp hcoe
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le with hd0 | hd1
  · by_cases hnt : Nontrivial X
    · exfalso
      have h0 : (0 : ℕ) ∈ (0 : X →L[𝕜] X).stableIterationSet :=
        mem_stableIterationSet_of_stableIterationDegree_eq (by rw [hd_eq, hd0])
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      have hx_in : x ∈ (0 : X →L[𝕜] X).ker ⊓ ((0 : X →L[𝕜] X) ^ 0).range := by simp [pow_zero]
      rw [h0 1 (Nat.zero_le 1)] at hx_in
      rcases hx_in.2 with ⟨y, hy⟩
      exact hx (hy : (0 : X) = x).symm
    · have hsub := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨d, hd_eq, by ext x; simp [hsub.elim x 0], by ext x; simp [hsub.elim x 0]⟩
  · exact ⟨d, hd_eq, by ext x; simp [hd1], by ext x; simp [hd1]⟩

/-- The zero operator $0 \in \mathcal{B}(X)$ is left B-Fredholm. -/
theorem isLeftBFredholm_zero : (0 : X →L[𝕜] X).IsLeftBFredholm :=
  let ⟨d, hd, hbot, htop⟩ := zero_bfredholm_subspace_aux (𝕜 := 𝕜) (X := X)
  ⟨d, hd, hbot.symm ▸ inferInstance, htop.symm ▸ Submodule.closedComplemented_top⟩

/-- The zero operator $0 \in \mathcal{B}(X)$ is right B-Fredholm. -/
theorem isRightBFredholm_zero : (0 : X →L[𝕜] X).IsRightBFredholm :=
  let ⟨d, hd, hbot, htop⟩ := zero_bfredholm_subspace_aux (𝕜 := 𝕜) (X := X)
  ⟨d, hd, htop.symm ▸ isClosed_univ, htop.symm ▸ ⟨∅, Subsingleton.elim _ _⟩,
    hbot.symm ▸ Submodule.closedComplemented_bot⟩

/-- The zero operator $0 \in \mathcal{B}(X)$ is B-Fredholm. -/
theorem isBFredholm_zero [CompleteSpace 𝕜] : (0 : X →L[𝕜] X).IsBFredholm := by
  refine ⟨1, ?_, ?_⟩
  · rw [show (((0 : X →L[𝕜] X) ^ 1).range : Submodule 𝕜 X) = ⊥ from by ext x; simp]
    exact isClosed_singleton
  · have : Subsingleton (((0 : X →L[𝕜] X) ^ 1).range : Submodule 𝕜 X) :=
      ⟨fun a b ↦ Subtype.ext (by
        have ha : a.val = 0 := by rcases a.property with ⟨x, hx⟩; simpa using hx.symm
        have hb : b.val = 0 := by rcases b.property with ⟨x, hx⟩; simpa using hx.symm
        rw [ha, hb])⟩
    exact isFredholm_of_finiteDimensional _

end ZeroAndOneWitnesses

end ContinuousLinearMap
