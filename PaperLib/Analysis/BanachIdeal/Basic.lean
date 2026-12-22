/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Abstract, Normed, Banach, Dual, and Classical Concrete Operator Ideals

Pietsch's theory of complex operator ideals, normed/Banach operator ideals, dual operator ideals,
and the five classical ideals $\mathcal{F}, \overline{\mathcal{F}}, \mathcal{K}, \mathcal{S},
\mathcal{W}$ between complex Banach spaces.

## Main declarations

* `ContinuousLinearMap.OperatorIdeal`: abstract Pietsch operator ideals with components
  `component E F : Submodule ℂ (E →L[ℂ] F)`, `@[ext]` extensionality, `PartialOrder`, and ideal
  properties `OperatorIdeal.IsClosed`, `OperatorIdeal.IsInjective`, `OperatorIdeal.IsSurjective`.
* `ContinuousLinearMap.NormedOperatorIdeal`, `ContinuousLinearMap.NormedOperatorIdeal.Carrier`,
  `ContinuousLinearMap.BanachOperatorIdeal`,
  `ContinuousLinearMap.OperatorIdeal.toBanachOperatorIdeal`: normed and Banach operator ideals
  with `Carrier E F` normed spaces and contractive embeddings into `E →L[ℂ] F`.
* `ContinuousLinearMap.OperatorIdeal.dual`, `ContinuousLinearMap.NormedOperatorIdeal.dual`,
  `ContinuousLinearMap.BanachOperatorIdeal.dual`: dual operator ideals via `precomp ℂ T`.
* `ContinuousLinearMap.IsSeparableOperator`,
  `ContinuousLinearMap.isClosed_setOfPred_isWeaklyCompact`: separable operators and
  norm-closedness of weakly compact operators via Gantmacher's criterion.
* `ContinuousLinearMap.finiteRankIdeal`, `ContinuousLinearMap.approximableIdeal`,
  `ContinuousLinearMap.compactIdeal`, `ContinuousLinearMap.separableIdeal`,
  `ContinuousLinearMap.weaklyCompactIdeal`, and Banach ideal lifts: inclusions, closedness,
  non-closedness of `finiteRankIdeal` on `lp (fun _ : ℕ ↦ ℂ) 2`, injectivity and surjectivity of
  `compactIdeal`, `separableIdeal`, `weaklyCompactIdeal`, and Pietsch's dual-ideal identities
  $\mathcal{F}^{\mathrm{dual}} = \mathcal{F}$,
  $\overline{\mathcal{F}}^{\mathrm{dual}} = \overline{\mathcal{F}}$,
  $\mathcal{K}^{\mathrm{dual}} = \mathcal{K}$, and
  $\mathcal{W}^{\mathrm{dual}} = \mathcal{W}$.

## References

* A. Pietsch, *Operator Ideals*, North-Holland, 1980, §§1.1, 4.2, 4.4, 4.6, 4.7, 6.1.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal Topology

universe u

namespace ContinuousLinearMap

/-! ### 1. Abstract Pietsch operator ideals -/

/-- A complex **operator ideal** on Banach spaces in universe `u`: a family of submodules
`component E F ≤ (E →L[ℂ] F)` containing all rank-one operators and stable under two-sided
composition with continuous linear maps. -/
structure OperatorIdeal : Type (u + 1) where
  /-- The `ℂ`-submodule of operators in the ideal from `E` to `F`. -/
  component : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F], Submodule ℂ (E →L[ℂ] F)
  /-- Every rank-one operator `x ↦ f x • y` belongs to `component E F`. -/
  smulRight_mem : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : StrongDual ℂ E) (y : F), f.smulRight y ∈ component E F
  /-- Two-sided ideal stability: `S.comp (T.comp R)` lies in `component H G` whenever
  `T ∈ component E F`. -/
  comp_mem : ∀ {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (S : F →L[ℂ] G) (T : E →L[ℂ] F) (R : H →L[ℂ] E),
    T ∈ component E F → S.comp (T.comp R) ∈ component H G

private lemma exists_sum_smulRight_of_hasFiniteRange {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : E →L[ℂ] F} (hT : (T : E →ₗ[ℂ] F).HasFiniteRange) :
    ∃ (m : ℕ) (f : Fin m → StrongDual ℂ E) (y : Fin m → F),
      T = ∑ i : Fin m, (f i).smulRight (y i) := by
  have : Module.Finite ℂ (LinearMap.range (T : E →ₗ[ℂ] F)) := Module.Finite.iff_fg.mpr hT
  let b := Module.finBasis ℂ (LinearMap.range (T : E →ₗ[ℂ] F))
  let f (i : Fin (Module.finrank ℂ (LinearMap.range (T : E →ₗ[ℂ] F)))) : StrongDual ℂ E :=
    (LinearMap.toContinuousLinearMap (b.coord i)) ∘L T.rangeRestrict
  refine ⟨_, f, fun i ↦ (b i : F), ?_⟩
  ext x
  simp only [sum_apply, smulRight_apply, f, comp_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_codRestrict_apply] using
    (congrArg Subtype.val (b.sum_repr (T.rangeRestrict x))).symm

namespace OperatorIdeal

/-- Two operator ideals are equal iff their components agree on every pair of Banach spaces. -/
@[ext]
theorem ext {I J : OperatorIdeal.{u}}
    (h : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F),
      T ∈ I.component E F ↔ T ∈ J.component E F) : I = J := by
  cases I; cases J; congr; funext E F _ _ _ _ _ _; exact Submodule.ext h

instance : PartialOrder OperatorIdeal.{u} where
  le I J := ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F], I.component E F ≤ J.component E F
  le_refl _ _ _ _ _ _ _ _ _ := le_rfl
  le_trans _ _ _ hIJ hJK _ _ _ _ _ _ _ _ := le_trans hIJ hJK
  le_antisymm _ _ hIJ hJI := ext fun T ↦ ⟨fun h ↦ hIJ h, fun h ↦ hJI h⟩

/-- Inclusion of operator ideals unfolded to component membership. -/
@[simp, grind =]
theorem le_iff {I J : OperatorIdeal.{u}} :
    I ≤ J ↔ ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F),
      T ∈ I.component E F → T ∈ J.component E F := Iff.rfl

/-- Inclusion of component submodules from operator-ideal inclusion. -/
theorem component_le {I J : OperatorIdeal.{u}} (h : I ≤ J) (E F : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    I.component E F ≤ J.component E F := h

section BasicMem

variable (I : OperatorIdeal.{u}) {H E F G : Type u}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- The zero operator belongs to every operator ideal. -/
theorem zero_mem : (0 : E →L[ℂ] F) ∈ I.component E F := (I.component E F).zero_mem

/-- Operator ideals are closed under addition. -/
theorem add_mem {S T : E →L[ℂ] F} (hS : S ∈ I.component E F) (hT : T ∈ I.component E F) :
    S + T ∈ I.component E F := (I.component E F).add_mem hS hT

/-- Operator ideals are closed under negation. -/
theorem neg_mem {T : E →L[ℂ] F} (hT : T ∈ I.component E F) : -T ∈ I.component E F :=
  (I.component E F).neg_mem hT

/-- Operator ideals are closed under subtraction. -/
theorem sub_mem {S T : E →L[ℂ] F} (hS : S ∈ I.component E F) (hT : T ∈ I.component E F) :
    S - T ∈ I.component E F := (I.component E F).sub_mem hS hT

/-- Operator ideals are closed under scalar multiplication. -/
theorem smul_mem (c : ℂ) {T : E →L[ℂ] F} (hT : T ∈ I.component E F) :
    c • T ∈ I.component E F := (I.component E F).smul_mem c hT

/-- Left ideal stability under postcomposition. -/
theorem comp_left_mem (S : F →L[ℂ] G) {T : E →L[ℂ] F} (hT : T ∈ I.component E F) :
    S.comp T ∈ I.component E G := by simpa using I.comp_mem S T (ContinuousLinearMap.id ℂ E) hT

/-- Right ideal stability under precomposition. -/
theorem comp_right_mem {T : E →L[ℂ] F} (R : H →L[ℂ] E) (hT : T ∈ I.component E F) :
    T.comp R ∈ I.component H F := by simpa using I.comp_mem (ContinuousLinearMap.id ℂ F) T R hT

/-- Every continuous linear map of finite rank belongs to every operator ideal. -/
theorem hasFiniteRange_mem {T : E →L[ℂ] F} (hT : (T : E →ₗ[ℂ] F).HasFiniteRange) :
    T ∈ I.component E F := by
  obtain ⟨m, f, y, rfl⟩ := exists_sum_smulRight_of_hasFiniteRange hT
  exact (I.component E F).sum_mem fun i _ ↦ I.smulRight_mem (f i) (y i)

end BasicMem

/-- An operator ideal is **closed** if every component `I.component E F` is closed in the
operator-norm topology on `E →L[ℂ] F`. -/
def IsClosed (I : OperatorIdeal.{u}) : Prop :=
  ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F],
    _root_.IsClosed (I.component E F : Set (E →L[ℂ] F))

/-- Unfolding characterization of `OperatorIdeal.IsClosed`. -/
theorem isClosed_iff {I : OperatorIdeal.{u}} :
    I.IsClosed ↔ ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F],
      _root_.IsClosed (I.component E F : Set (E →L[ℂ] F)) := Iff.rfl

/-- Each component of a closed operator ideal is closed in `E →L[ℂ] F`. -/
theorem IsClosed.isClosed_component {I : OperatorIdeal.{u}} (hI : I.IsClosed) (E F : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    _root_.IsClosed (I.component E F : Set (E →L[ℂ] F)) := hI E F

/-- An operator ideal `I` is **injective** if `T ∈ I.component E F` whenever
`ι.comp T ∈ I.component E G` for an injective closed-range operator `ι : F →L[ℂ] G`
(characterized by a lower bound `∃ c > 0, ∀ y, c * ‖y‖ ≤ ‖ι y‖`). -/
def IsInjective (I : OperatorIdeal.{u}) : Prop :=
  ∀ {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (T : E →L[ℂ] F) (ι : F →L[ℂ] G),
    (∃ c > 0, ∀ y : F, c * ‖y‖ ≤ ‖ι y‖) → ι.comp T ∈ I.component E G → T ∈ I.component E F

section InjectiveHelpers

variable {I : OperatorIdeal.{u}} {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- An injective operator ideal detects membership along any linear isometry into a Banach space.
-/
theorem IsInjective.mem_of_isometry (hI : I.IsInjective) {T : E →L[ℂ] F} {ι : F →L[ℂ] G}
    (hι : Isometry ι) (hιT : ι.comp T ∈ I.component E G) : T ∈ I.component E F :=
  hI T ι ⟨1, one_pos, fun y ↦ by simpa [dist_eq_norm] using (hι.dist_eq y 0).ge⟩ hιT

/-- An injective operator ideal detects membership along any injective closed-range operator. -/
theorem IsInjective.mem_of_injective_of_isClosed_range (hI : I.IsInjective) {T : E →L[ℂ] F}
    {ι : F →L[ℂ] G} (hinj : Function.Injective ι) (hclosed : _root_.IsClosed (Set.range ι))
    (hιT : ι.comp T ∈ I.component E G) : T ∈ I.component E F := by
  obtain ⟨K, hK⟩ := ι.antilipschitz_of_injective_of_isClosed_range hinj hclosed
  refine hI T ι ⟨((K : ℝ) + 1)⁻¹, by positivity, fun y ↦ ?_⟩ hιT
  have hle : ‖y‖ ≤ ((K : ℝ) + 1) * ‖ι y‖ :=
    (hK.le_mul_norm (map_zero ι) y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rwa [inv_mul_le_iff₀ (by positivity)]

end InjectiveHelpers

/-- An operator ideal `I` is **surjective** if `T ∈ I.component E F` whenever
`T.comp π ∈ I.component G F` for a surjective bounded operator `π : G →L[ℂ] E`. -/
def IsSurjective (I : OperatorIdeal.{u}) : Prop :=
  ∀ {G E F : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (π : G →L[ℂ] E),
    Function.Surjective π → T.comp π ∈ I.component G F → T ∈ I.component E F

end OperatorIdeal

/-! ### 2. Normed and Banach operator ideals -/

/-- A **normed operator ideal** on Banach spaces in universe `u`: an `OperatorIdeal` equipped with
an ideal norm `opNorm` on every component satisfying the Pietsch norm axioms. -/
structure NormedOperatorIdeal extends OperatorIdeal.{u} where
  /-- Ideal norm on each component `component E F`. -/
  opNorm : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F], component E F → ℝ
  /-- Triangle inequality for `opNorm`. -/
  opNorm_add_le : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (S T : component E F), opNorm (S + T) ≤ opNorm S + opNorm T
  /-- Absolute homogeneity of `opNorm`. -/
  opNorm_smul : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (c : ℂ) (T : component E F), opNorm (c • T) = ‖c‖ * opNorm T
  /-- The ideal norm dominates the operator norm. -/
  norm_le_opNorm : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : component E F), ‖(T : E →L[ℂ] F)‖ ≤ opNorm T
  /-- Ideal norm of a rank-one operator equals the product of the norms. -/
  opNorm_smulRight : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : StrongDual ℂ E) (y : F), opNorm ⟨f.smulRight y, smulRight_mem f y⟩ = ‖f‖ * ‖y‖
  /-- Two-sided ideal norm bound under composition with bounded linear maps. -/
  opNorm_comp_le : ∀ {H E F G : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (S : F →L[ℂ] G) (T : component E F) (R : H →L[ℂ] E),
    opNorm ⟨S.comp (T.val.comp R), comp_mem S T.val R T.property⟩ ≤ ‖S‖ * opNorm T * ‖R‖

namespace NormedOperatorIdeal

/-- Two normed operator ideals are equal iff their components and ideal norms agree. -/
@[ext]
theorem ext {N₁ N₂ : NormedOperatorIdeal.{u}}
    (hc : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F),
      T ∈ N₁.component E F ↔ T ∈ N₂.component E F)
    (hn : ∀ {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F)
      (h₁ : T ∈ N₁.component E F) (h₂ : T ∈ N₂.component E F),
      N₁.opNorm ⟨T, h₁⟩ = N₂.opNorm ⟨T, h₂⟩) : N₁ = N₂ := by
  have hI : N₁.toOperatorIdeal = N₂.toOperatorIdeal := OperatorIdeal.ext hc
  cases N₁; cases N₂; dsimp at hI; subst hI; congr
  funext E F _ _ _ _ _ _ T; exact hn T.val T.property T.property

section NormLaws

variable (N : NormedOperatorIdeal.{u}) {H E F G : Type u}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- The ideal norm is nonnegative. -/
theorem opNorm_nonneg (T : N.component E F) : 0 ≤ N.opNorm T :=
  (norm_nonneg (T : E →L[ℂ] F)).trans (N.norm_le_opNorm T)

/-- The zero operator has ideal norm zero. -/
@[simp] theorem opNorm_zero : N.opNorm (0 : N.component E F) = 0 := by
  simpa using N.opNorm_smul (0 : ℂ) (0 : N.component E F)

/-- Negating an operator preserves its ideal norm. -/
@[simp] theorem opNorm_neg (T : N.component E F) : N.opNorm (-T) = N.opNorm T := by
  simpa using N.opNorm_smul (-1 : ℂ) T

/-- An operator in a normed operator ideal has ideal norm zero iff it is zero. -/
@[simp] theorem opNorm_eq_zero_iff (T : N.component E F) : N.opNorm T = 0 ↔ T = 0 :=
  ⟨fun h ↦ Subtype.ext (norm_le_zero_iff.mp (h ▸ N.norm_le_opNorm T)), fun h ↦ h ▸ N.opNorm_zero⟩

/-- Left ideal norm inequality for postcomposition. -/
theorem opNorm_comp_left_le (S : F →L[ℂ] G) (T : N.component E F) :
    N.opNorm ⟨S.comp T.val, N.comp_left_mem S T.property⟩ ≤ ‖S‖ * N.opNorm T := by
  have h : N.opNorm ⟨S.comp T.val, N.comp_left_mem S T.property⟩ ≤
      ‖S‖ * N.opNorm T * ‖ContinuousLinearMap.id ℂ E‖ := by
    simpa using N.opNorm_comp_le S T (ContinuousLinearMap.id ℂ E)
  exact h.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg S) (N.opNorm_nonneg T))
    ContinuousLinearMap.norm_id_le)

/-- Right ideal norm inequality for precomposition. -/
theorem opNorm_comp_right_le (T : N.component E F) (R : H →L[ℂ] E) :
    N.opNorm ⟨T.val.comp R, N.comp_right_mem R T.property⟩ ≤ N.opNorm T * ‖R‖ := by
  have h : N.opNorm ⟨T.val.comp R, N.comp_right_mem R T.property⟩ ≤
      ‖ContinuousLinearMap.id ℂ F‖ * N.opNorm T * ‖R‖ := by
    simpa using N.opNorm_comp_le (ContinuousLinearMap.id ℂ F) T R
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (N.opNorm_nonneg T) ContinuousLinearMap.norm_id_le) (norm_nonneg R))

end NormLaws

section Carrier

variable (N : NormedOperatorIdeal.{u}) (E F : Type u)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The normed carrier of operators in `N.component E F`, equipped with the ideal norm `N.opNorm`
rather than the subspace operator norm. -/
@[ext]
structure Carrier where
  /-- The underlying bounded linear operator. -/
  toContinuousLinearMap : E →L[ℂ] F
  /-- Proof that the operator lies in `N.component E F`. -/
  mem_component : toContinuousLinearMap ∈ N.component E F

variable {N E F}

/-- The underlying map `Carrier.toContinuousLinearMap` is injective. -/
theorem Carrier.toContinuousLinearMap_injective :
    Function.Injective (Carrier.toContinuousLinearMap : N.Carrier E F → E →L[ℂ] F) :=
  fun _ _ ↦ Carrier.ext

@[simp] theorem Carrier.toContinuousLinearMap_inj {S T : N.Carrier E F} :
    S.toContinuousLinearMap = T.toContinuousLinearMap ↔ S = T :=
  Carrier.toContinuousLinearMap_injective.eq_iff

@[simp] theorem Carrier.range_toContinuousLinearMap :
    Set.range (Carrier.toContinuousLinearMap : N.Carrier E F → E →L[ℂ] F) = N.component E F := by
  ext T; exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ S.mem_component, fun hT ↦ ⟨⟨T, hT⟩, rfl⟩⟩

instance : Zero (N.Carrier E F) := ⟨⟨0, N.zero_mem⟩⟩

instance : Add (N.Carrier E F) :=
  ⟨fun S T ↦ ⟨S.toContinuousLinearMap + T.toContinuousLinearMap,
    N.add_mem S.mem_component T.mem_component⟩⟩

instance : Neg (N.Carrier E F) :=
  ⟨fun T ↦ ⟨-T.toContinuousLinearMap, N.neg_mem T.mem_component⟩⟩

instance : Sub (N.Carrier E F) :=
  ⟨fun S T ↦ ⟨S.toContinuousLinearMap - T.toContinuousLinearMap,
    N.sub_mem S.mem_component T.mem_component⟩⟩

instance {R : Type*} [SMul R ℂ] [SMul R (E →L[ℂ] F)] [IsScalarTower R ℂ (E →L[ℂ] F)] :
    SMul R (N.Carrier E F) :=
  ⟨fun c T ↦ ⟨c • T.toContinuousLinearMap,
    (N.component E F).smul_of_tower_mem c T.mem_component⟩⟩

@[simp] theorem Carrier.toContinuousLinearMap_zero :
    (0 : N.Carrier E F).toContinuousLinearMap = 0 := rfl

@[simp] theorem Carrier.toContinuousLinearMap_add (S T : N.Carrier E F) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap := rfl

@[simp] theorem Carrier.toContinuousLinearMap_neg (T : N.Carrier E F) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := rfl

@[simp] theorem Carrier.toContinuousLinearMap_sub (S T : N.Carrier E F) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap := rfl

@[simp] theorem Carrier.toContinuousLinearMap_smul {R : Type*} [SMul R ℂ] [SMul R (E →L[ℂ] F)]
    [IsScalarTower R ℂ (E →L[ℂ] F)] (c : R) (T : N.Carrier E F) :
    (c • T).toContinuousLinearMap = c • T.toContinuousLinearMap := rfl

instance : AddCommGroup (N.Carrier E F) :=
  Carrier.toContinuousLinearMap_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (N.Carrier E F) :=
  Carrier.toContinuousLinearMap_injective.module ℂ
    { toFun := Carrier.toContinuousLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

variable (N E F) in
/-- The ideal norm packaged as an `AddGroupNorm` on `N.Carrier E F`. -/
def Carrier.addGroupNorm : AddGroupNorm (N.Carrier E F) where
  toFun T := N.opNorm ⟨T.toContinuousLinearMap, T.mem_component⟩
  map_zero' := N.opNorm_zero
  add_le' S T := N.opNorm_add_le ⟨S.toContinuousLinearMap, S.mem_component⟩
    ⟨T.toContinuousLinearMap, T.mem_component⟩
  neg' T := N.opNorm_neg ⟨T.toContinuousLinearMap, T.mem_component⟩
  eq_zero_of_map_eq_zero' T hT := by
    rw [N.opNorm_eq_zero_iff, Subtype.ext_iff] at hT; exact Carrier.ext hT

instance : NormedAddCommGroup (N.Carrier E F) := (Carrier.addGroupNorm N E F).toNormedAddCommGroup

/-- The norm on `N.Carrier E F` is the ideal norm `N.opNorm`. -/
theorem Carrier.norm_def (T : N.Carrier E F) :
    ‖T‖ = N.opNorm ⟨T.toContinuousLinearMap, T.mem_component⟩ := rfl

instance : NormedSpace ℂ (N.Carrier E F) where
  norm_smul_le c T := by
    rw [Carrier.norm_def, Carrier.norm_def]
    exact (N.opNorm_smul c ⟨T.toContinuousLinearMap, T.mem_component⟩).le

/-- The operator norm is bounded above by the ideal norm on `N.Carrier E F`. -/
theorem Carrier.norm_toContinuousLinearMap_le (T : N.Carrier E F) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ :=
  N.norm_le_opNorm ⟨T.toContinuousLinearMap, T.mem_component⟩

end Carrier

section CarrierMap

variable (N : NormedOperatorIdeal.{u}) {E F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The contractive inclusion of `N.Carrier E F` into `E →L[ℂ] F`. -/
def toContinuousLinearMapL : N.Carrier E F →L[ℂ] (E →L[ℂ] F) :=
  LinearMap.mkContinuous
    { toFun := Carrier.toContinuousLinearMap, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    1 (fun T ↦ by simpa using T.norm_toContinuousLinearMap_le)

@[simp] theorem toContinuousLinearMapL_apply (T : N.Carrier E F) :
    N.toContinuousLinearMapL T = T.toContinuousLinearMap := rfl

/-- The inclusion `N.toContinuousLinearMapL` has operator norm at most `1`. -/
theorem norm_toContinuousLinearMapL_le :
    ‖(N.toContinuousLinearMapL : N.Carrier E F →L[ℂ] (E →L[ℂ] F))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end CarrierMap

end NormedOperatorIdeal

/-- A **Banach operator ideal** on Banach spaces in universe `u`: a `NormedOperatorIdeal` whose
carriers `Carrier E F` are complete for all complex Banach spaces `E, F`. -/
structure BanachOperatorIdeal extends NormedOperatorIdeal.{u} where
  /-- Each component carrier `Carrier E F` is a Banach space. -/
  completeSpace : ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F],
    CompleteSpace (toNormedOperatorIdeal.Carrier E F)

namespace BanachOperatorIdeal

instance instCompleteSpaceCarrier (B : BanachOperatorIdeal.{u}) (E F : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    CompleteSpace (B.Carrier E F) := B.completeSpace E F

/-- Two Banach operator ideals are equal iff their underlying normed operator ideals agree. -/
@[ext]
theorem ext {B₁ B₂ : BanachOperatorIdeal.{u}}
    (h : B₁.toNormedOperatorIdeal = B₂.toNormedOperatorIdeal) : B₁ = B₂ := by
  cases B₁; cases B₂; dsimp at h; subst h; rfl

end BanachOperatorIdeal

namespace OperatorIdeal

/-- Equip any `OperatorIdeal` with the operator norm as a `NormedOperatorIdeal`. -/
def toNormedOperatorIdeal (I : OperatorIdeal.{u}) : NormedOperatorIdeal.{u} where
  toOperatorIdeal := I
  opNorm := fun {E F} _ _ _ _ _ _ T ↦ ‖(T : E →L[ℂ] F)‖
  opNorm_add_le := fun {E F} _ _ _ _ _ _ S T ↦ norm_add_le (S : E →L[ℂ] F) (T : E →L[ℂ] F)
  opNorm_smul := fun {E F} _ _ _ _ _ _ c T ↦ norm_smul c (T : E →L[ℂ] F)
  norm_le_opNorm := fun _ ↦ le_rfl
  opNorm_smulRight := fun f y ↦ f.norm_smulRight_apply y
  opNorm_comp_le := fun S T R ↦ (opNorm_comp_le S (T.val.comp R)).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (opNorm_comp_le T.val R) (norm_nonneg S)

@[simp] theorem toNormedOperatorIdeal_toOperatorIdeal (I : OperatorIdeal.{u}) :
    I.toNormedOperatorIdeal.toOperatorIdeal = I := rfl

@[simp] theorem toNormedOperatorIdeal_opNorm (I : OperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : I.component E F) :
    I.toNormedOperatorIdeal.opNorm T = ‖(T : E →L[ℂ] F)‖ := rfl

/-- Equip a closed `OperatorIdeal` with the operator norm as a `BanachOperatorIdeal`. -/
def toBanachOperatorIdeal (I : OperatorIdeal.{u}) (hI : I.IsClosed) :
    BanachOperatorIdeal.{u} where
  toNormedOperatorIdeal := I.toNormedOperatorIdeal
  completeSpace E F := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hcu : CauchySeq (fun n ↦ (u n).toContinuousLinearMap) :=
      (I.toNormedOperatorIdeal.toContinuousLinearMapL
        (E := E) (F := F)).uniformContinuous.comp_cauchySeq hu
    obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcu
    have hAmem : A ∈ I.component E F :=
      (hI.isClosed_component E F).mem_of_tendsto hA
        (Eventually.of_forall fun n ↦ (u n).mem_component)
    refine ⟨⟨A, hAmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hA ε hε
    exact ⟨N, fun n hn ↦ by
      simpa [dist_eq_norm, NormedOperatorIdeal.Carrier.norm_def] using hN n hn⟩

@[simp] theorem toBanachOperatorIdeal_toNormedOperatorIdeal (I : OperatorIdeal.{u})
    (hI : I.IsClosed) :
    (I.toBanachOperatorIdeal hI).toNormedOperatorIdeal = I.toNormedOperatorIdeal := rfl

@[simp] theorem toBanachOperatorIdeal_toOperatorIdeal (I : OperatorIdeal.{u}) (hI : I.IsClosed) :
    (I.toBanachOperatorIdeal hI).toOperatorIdeal = I := rfl

@[simp] theorem toBanachOperatorIdeal_opNorm (I : OperatorIdeal.{u}) (hI : I.IsClosed)
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : I.component E F) :
    (I.toBanachOperatorIdeal hI).opNorm T = ‖(T : E →L[ℂ] F)‖ := rfl

end OperatorIdeal

/-! ### 3. Dual operator ideals -/

private lemma precomp_smulRight {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : StrongDual ℂ E) (y : F) :
    (precomp ℂ (f.smulRight y) : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) =
      (NormedSpace.inclusionInDoubleDual ℂ F y).smulRight f := by
  ext g x; simp [NormedSpace.dual_def, mul_comm]

/-- Precomposition `T ↦ precomp ℂ T` as a `ℂ`-linear map between operator spaces. -/
def dualPrecompLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    (E →L[ℂ] F) →ₗ[ℂ] (StrongDual ℂ F →L[ℂ] StrongDual ℂ E) where
  toFun T := precomp ℂ T
  map_add' _ _ := by ext g x; simp
  map_smul' _ _ := by ext g x; simp

@[simp] theorem dualPrecompLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) :
    dualPrecompLM E F T = precomp ℂ T := rfl

namespace OperatorIdeal

/-- The **dual operator ideal** `I.dual`: `T : E →L[ℂ] F` belongs to `I.dual.component E F` iff
its Banach-space adjoint `precomp ℂ T` belongs to `I.component (StrongDual ℂ F) (StrongDual ℂ E)`.
-/
def dual (I : OperatorIdeal.{u}) : OperatorIdeal.{u} where
  component E F := (I.component (StrongDual ℂ F) (StrongDual ℂ E)).comap (dualPrecompLM E F)
  smulRight_mem := fun {E F} _ _ _ _ _ _ f y ↦ by
    rw [Submodule.mem_comap]
    change (precomp ℂ (f.smulRight y) : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) ∈
      I.component (StrongDual ℂ F) (StrongDual ℂ E)
    rw [precomp_smulRight]; exact I.smulRight_mem _ f
  comp_mem := fun {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ S T R hT ↦ by
    rw [Submodule.mem_comap]
    change (precomp ℂ (S.comp (T.comp R)) : StrongDual ℂ G →L[ℂ] StrongDual ℂ H) ∈
      I.component (StrongDual ℂ G) (StrongDual ℂ H)
    let S' : StrongDual ℂ G →L[ℂ] StrongDual ℂ F := precomp ℂ S
    let T' : StrongDual ℂ F →L[ℂ] StrongDual ℂ E := precomp ℂ T
    let R' : StrongDual ℂ E →L[ℂ] StrongDual ℂ H := precomp ℂ R
    have hcomp : (precomp ℂ (S.comp (T.comp R)) : StrongDual ℂ G →L[ℂ] StrongDual ℂ H) =
        R'.comp (T'.comp S') := by ext g x; rfl
    rw [hcomp]; exact I.comp_mem R' T' S' hT

/-- Characterization of membership in the dual operator ideal. -/
@[simp, grind =]
theorem mem_dual_component_iff (I : OperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : E →L[ℂ] F) :
    T ∈ I.dual.component E F ↔
      (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) ∈
        I.component (StrongDual ℂ F) (StrongDual ℂ E) := Iff.rfl

/-- Taking the dual ideal is monotone under inclusion of operator ideals. -/
theorem dual_mono {I J : OperatorIdeal.{u}} (h : I ≤ J) : I.dual ≤ J.dual :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ h hT

/-- The dual of a closed operator ideal is closed. -/
theorem IsClosed.dual {I : OperatorIdeal.{u}} (hI : I.IsClosed) : I.dual.IsClosed := by
  intro E F _ _ _ _ _ _
  have hpre : (I.dual.component E F : Set (E →L[ℂ] F)) =
      (precompLinearIsometry (𝕜 := ℂ) (E := E) (F := F)) ⁻¹'
        (I.component (StrongDual ℂ F) (StrongDual ℂ E) : Set _) := by
    ext T; simp [precompLinearIsometry_apply]
  rw [hpre]
  exact (hI.isClosed_component (StrongDual ℂ F) (StrongDual ℂ E)).preimage
    (precompLinearIsometry (𝕜 := ℂ) (E := E) (F := F)).continuous

end OperatorIdeal

namespace NormedOperatorIdeal

/-- The **dual normed operator ideal** `N.dual`, normed by `opNorm T = N.opNorm (precomp ℂ T)`. -/
def dual (N : NormedOperatorIdeal.{u}) : NormedOperatorIdeal.{u} where
  toOperatorIdeal := N.toOperatorIdeal.dual
  opNorm {E F} _ _ _ _ _ _ T :=
    N.opNorm ⟨(precomp ℂ T.val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
      (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal T.val).1 T.property⟩
  opNorm_add_le {E F} _ _ _ _ _ _ S T := by
    let pS : N.component (StrongDual ℂ F) (StrongDual ℂ E) :=
      ⟨(precomp ℂ S.val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
        (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal S.val).1 S.property⟩
    let pT : N.component (StrongDual ℂ F) (StrongDual ℂ E) :=
      ⟨(precomp ℂ T.val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
        (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal T.val).1 T.property⟩
    have hadd : (⟨(precomp ℂ (S + T).val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
        (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal (S + T).val).1 (S + T).property⟩ :
        N.component (StrongDual ℂ F) (StrongDual ℂ E)) = pS + pT := by
      ext g x; simp [pS, pT]
    rw [hadd]; exact N.opNorm_add_le pS pT
  opNorm_smul {E F} _ _ _ _ _ _ c T := by
    let pT : N.component (StrongDual ℂ F) (StrongDual ℂ E) :=
      ⟨(precomp ℂ T.val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
        (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal T.val).1 T.property⟩
    have hsmul : (⟨(precomp ℂ (c • T).val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
        (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal (c • T).val).1 (c • T).property⟩ :
        N.component (StrongDual ℂ F) (StrongDual ℂ E)) = c • pT := by
      ext g x; simp [pT]
    rw [hsmul]; exact N.opNorm_smul c pT
  norm_le_opNorm {E F} _ _ _ _ _ _ T := by
    rw [← norm_precomp (𝕜 := ℂ) T.val]
    exact N.norm_le_opNorm ⟨(precomp ℂ T.val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
      (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal T.val).1 T.property⟩
  opNorm_smulRight := fun {E F} _ _ _ _ _ _ f y ↦ by
    have heq : (⟨(precomp ℂ (f.smulRight y) : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
        (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal (f.smulRight y)).1
          (N.toOperatorIdeal.dual.smulRight_mem f y)⟩ :
        N.component (StrongDual ℂ F) (StrongDual ℂ E)) =
        ⟨(NormedSpace.inclusionInDoubleDual ℂ F y).smulRight f, N.smulRight_mem _ f⟩ :=
      Subtype.ext (precomp_smulRight f y)
    have hnorm : ‖NormedSpace.inclusionInDoubleDual ℂ F y‖ = ‖y‖ :=
      (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).norm_map y
    dsimp only; rw [heq, N.opNorm_smulRight, hnorm, mul_comm]
  opNorm_comp_le := fun {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ S T R ↦ by
    let R' : StrongDual ℂ E →L[ℂ] StrongDual ℂ H := precomp ℂ R
    let S' : StrongDual ℂ G →L[ℂ] StrongDual ℂ F := precomp ℂ S
    let T' : StrongDual ℂ F →L[ℂ] StrongDual ℂ E := precomp ℂ T.val
    let pT : N.component (StrongDual ℂ F) (StrongDual ℂ E) :=
      ⟨T', (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal T.val).1 T.property⟩
    have heq : (⟨(precomp ℂ (S.comp (T.val.comp R)) : StrongDual ℂ G →L[ℂ] StrongDual ℂ H),
        (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal (S.comp (T.val.comp R))).1
          (N.toOperatorIdeal.dual.comp_mem S T.val R T.property)⟩ :
        N.component (StrongDual ℂ G) (StrongDual ℂ H)) =
        ⟨R'.comp (T'.comp S'), N.comp_mem R' T' S' pT.property⟩ := by ext g x; rfl
    dsimp only; rw [heq]
    refine (N.opNorm_comp_le R' pT S').trans_eq ?_
    have hR : ‖R'‖ = ‖R‖ := norm_precomp R
    have hS : ‖S'‖ = ‖S‖ := norm_precomp S
    rw [hR, hS]; ring

@[simp] theorem dual_toOperatorIdeal (N : NormedOperatorIdeal.{u}) :
    N.dual.toOperatorIdeal = N.toOperatorIdeal.dual := rfl

@[simp] theorem dual_opNorm (N : NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (T : N.dual.component E F) :
    N.dual.opNorm T = N.opNorm ⟨(precomp ℂ T.val : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
      (OperatorIdeal.mem_dual_component_iff N.toOperatorIdeal T.val).1 T.property⟩ := rfl

end NormedOperatorIdeal

namespace BanachOperatorIdeal

/-- The **dual Banach operator ideal** `B.dual`. -/
def dual (B : BanachOperatorIdeal.{u}) : BanachOperatorIdeal.{u} where
  toNormedOperatorIdeal := B.toNormedOperatorIdeal.dual
  completeSpace E F := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    let v : ℕ → B.Carrier (StrongDual ℂ F) (StrongDual ℂ E) :=
      fun n ↦ ⟨(precomp ℂ (u n).toContinuousLinearMap : StrongDual ℂ F →L[ℂ] StrongDual ℂ E),
        (OperatorIdeal.mem_dual_component_iff B.toOperatorIdeal _).1 (u n).mem_component⟩
    have hv : CauchySeq v := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm, NormedOperatorIdeal.Carrier.norm_def,
        NormedOperatorIdeal.dual_opNorm] at hdist
      have hsub : (precomp ℂ ((u m).toContinuousLinearMap - (u n).toContinuousLinearMap) :
          StrongDual ℂ F →L[ℂ] StrongDual ℂ E) =
          precomp ℂ (u m).toContinuousLinearMap - precomp ℂ (u n).toContinuousLinearMap := by
        ext g x; simp
      rw [dist_eq_norm, NormedOperatorIdeal.Carrier.norm_def]
      simpa only [v, NormedOperatorIdeal.Carrier.toContinuousLinearMap_sub, hsub] using hdist
    obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hv
    have hu_op : CauchySeq (fun n ↦ (u n).toContinuousLinearMap) :=
      (B.toNormedOperatorIdeal.dual.toContinuousLinearMapL
        (E := E) (F := F)).uniformContinuous.comp_cauchySeq hu
    obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hu_op
    have hV_lim : Tendsto
        (fun n ↦ (precomp ℂ (u n).toContinuousLinearMap : StrongDual ℂ F →L[ℂ] StrongDual ℂ E))
        atTop (𝓝 V.toContinuousLinearMap) :=
      (B.toContinuousLinearMapL (E := StrongDual ℂ F) (F := StrongDual ℂ E)).continuous.tendsto
        V |>.comp hV
    have hT_lim : Tendsto
        (fun n ↦ (precomp ℂ (u n).toContinuousLinearMap : StrongDual ℂ F →L[ℂ] StrongDual ℂ E))
        atTop (𝓝 (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E)) := by
      simpa only [Function.comp_def, precompLinearIsometry_apply] using
        ((precompLinearIsometry (𝕜 := ℂ) (E := E) (F := F)).continuous.tendsto T).comp hT
    have hEq : (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) =
        V.toContinuousLinearMap := tendsto_nhds_unique hT_lim hV_lim
    have hTmem : T ∈ B.toNormedOperatorIdeal.dual.component E F := by
      rw [NormedOperatorIdeal.dual_toOperatorIdeal, OperatorIdeal.mem_dual_component_iff, hEq]
      exact V.mem_component
    refine ⟨⟨T, hTmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hV ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' := hN n hn
    rw [dist_eq_norm, NormedOperatorIdeal.Carrier.norm_def] at hn'
    have hsub : (precomp ℂ ((u n).toContinuousLinearMap - T) :
        StrongDual ℂ F →L[ℂ] StrongDual ℂ E) =
        precomp ℂ (u n).toContinuousLinearMap - V.toContinuousLinearMap := by
      rw [← hEq]; ext g x; simp
    rw [dist_eq_norm, NormedOperatorIdeal.Carrier.norm_def, NormedOperatorIdeal.dual_opNorm]
    simpa only [v, NormedOperatorIdeal.Carrier.toContinuousLinearMap_sub, hsub] using hn'

@[simp] theorem dual_toNormedOperatorIdeal (B : BanachOperatorIdeal.{u}) :
    B.dual.toNormedOperatorIdeal = B.toNormedOperatorIdeal.dual := rfl

@[simp] theorem dual_toOperatorIdeal (B : BanachOperatorIdeal.{u}) :
    B.dual.toOperatorIdeal = B.toOperatorIdeal.dual := rfl

end BanachOperatorIdeal

/-! ### 4. Separable operators and norm-closedness of weakly compact operators -/

section SeparableOperator

/-- A continuous linear map `T : E →L[𝕜] F` is a **separable operator** if the image of the
closed unit ball `T '' Metric.closedBall 0 1` is topologically separable. -/
def IsSeparableOperator {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F] (T : E →L[𝕜] F) : Prop :=
  TopologicalSpace.IsSeparable (T '' closedBall 0 1)

/-- Definitional unfolding of `ContinuousLinearMap.IsSeparableOperator`. -/
theorem isSeparableOperator_def {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F] (T : E →L[𝕜] F) :
    T.IsSeparableOperator ↔ TopologicalSpace.IsSeparable (T '' closedBall 0 1) := Iff.rfl

/-- A continuous linear map over a nontrivially normed field is a separable operator iff its entire
range is topologically separable. -/
theorem isSeparableOperator_iff_isSeparable_range {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace F] [AddCommMonoid F]
    [Module 𝕜 F] [ContinuousConstSMul 𝕜 F] (T : E →L[𝕜] F) :
    T.IsSeparableOperator ↔ TopologicalSpace.IsSeparable (Set.range T) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (Set.image_subset_range T (closedBall 0 1))⟩
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (one_pos.trans hc).ne'
  have hcover : Set.range T = ⋃ n : ℕ, ((c ^ n : 𝕜) • ·) '' (T '' closedBall 0 1) := by
    refine Subset.antisymm ?_ (iUnion_subset fun n ↦ ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ hc
      refine mem_iUnion.2 ⟨n, T ((c ^ n)⁻¹ • x), ⟨(c ^ n)⁻¹ • x, ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_pow,
          inv_mul_le_iff₀ (pow_pos (one_pos.trans hc) n), mul_one]
        exact hn.le
      · dsimp only; rw [map_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hc0), one_smul]
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact ⟨c ^ n • x, map_smul T (c ^ n) x⟩
  rw [hcover]
  exact TopologicalSpace.IsSeparable.iUnion fun n ↦ h.image (continuous_const_smul (c ^ n))

/-- Every compact continuous linear map into a seminormed space is separable. -/
theorem _root_.IsCompactOperator.isSeparableOperator {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) : T.IsSeparableOperator := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (σ₁₂ := RingHom.id 𝕜) 1
  exact hK.isSeparable.mono hTK

/-- The separable operators form a norm-closed subset of `E →L[𝕜] F`. -/
theorem isClosed_setOfPred_isSeparableOperator {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] :
    IsClosed {T : E →L[𝕜] F | T.IsSeparableOperator} := by
  refine isClosed_of_closure_subset fun T hT ↦ ?_
  have happrox : ∀ n : ℕ, ∃ S : E →L[𝕜] F, S.IsSeparableOperator ∧ ‖T - S‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      obtain ⟨S, hS, hTS⟩ := Metric.mem_closure_iff.1 hT (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨S, hS, by rwa [dist_eq_norm] at hTS⟩
  choose S hS hTS using happrox
  have hC : ∀ n : ℕ, ∃ C : Set F, C.Countable ∧ S n '' closedBall 0 1 ⊆ closure C := fun n ↦ hS n
  choose C hCc hSC using hC
  refine ⟨⋃ n : ℕ, C n, countable_iUnion hCc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hdist : dist (T x) (S n x) < ε / 2 := by
    rw [dist_eq_norm, ← sub_apply]
    calc ‖(T - S n) x‖ ≤ ‖T - S n‖ * ‖x‖ := (T - S n).le_opNorm x
      _ ≤ ‖T - S n‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (norm_nonneg _)
      _ < 1 / ((n : ℝ) + 1) := by simpa using hTS n
      _ < ε / 2 := by simpa using hn
  obtain ⟨y, hyC, hy⟩ := Metric.mem_closure_iff.1 (hSC n ⟨x, hx, rfl⟩) (ε / 2) (half_pos hε)
  exact ⟨y, mem_iUnion.2 ⟨n, hyC⟩, (dist_triangle (T x) (S n x) y).trans_lt (by linarith)⟩

end SeparableOperator

section WeaklyCompactClosed

/-- The weakly compact operators into a Banach space over `ℝ` or `ℂ` form a norm-closed subset of
`E →L[𝕜] F`, proved via Gantmacher's criterion and norm-closedness of the canonical bidual image.
-/
theorem isClosed_setOfPred_isWeaklyCompact {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    IsClosed {T : E →L[𝕜] F | T.IsWeaklyCompact} := by
  have hκ : IsClosed (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 F)) :=
    (NormedSpace.inclusionInDoubleDualLi 𝕜
      (E := F)).isometry.isUniformInducing.isComplete_range.isClosed
  have heq : {T : E →L[𝕜] F | T.IsWeaklyCompact} =
      ⋂ Φ : StrongDual 𝕜 (StrongDual 𝕜 E),
        (fun T : E →L[𝕜] F ↦ precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) Φ) ⁻¹'
          Set.range (NormedSpace.inclusionInDoubleDual 𝕜 F) := by
    ext T
    simp only [mem_ofPred_eq, isWeaklyCompact_iff_range_subset, mem_iInter, mem_preimage,
      Set.range_subset_iff]
  rw [heq]
  refine isClosed_iInter fun Φ ↦ hκ.preimage (Metric.continuous_iff.2 fun T ε hε ↦ ?_)
  refine ⟨ε / (‖Φ‖ + 1), by positivity, fun S hST ↦ ?_⟩
  rw [dist_eq_norm] at hST ⊢
  calc ‖precomp 𝕜 (precomp 𝕜 S : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) Φ -
        precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) Φ‖
      = ‖precomp 𝕜 (precomp 𝕜 (S - T) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) Φ‖ := by
        congr 1; ext f; simp
    _ ≤ ‖(precomp 𝕜 (precomp 𝕜 (S - T) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E))‖ * ‖Φ‖ :=
        le_opNorm _ _
    _ ≤ ‖(precomp 𝕜 (S - T) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)‖ * ‖Φ‖ :=
        mul_le_mul_of_nonneg_right (norm_precomp_le _) (norm_nonneg _)
    _ ≤ ‖S - T‖ * ‖Φ‖ := mul_le_mul_of_nonneg_right (norm_precomp_le _) (norm_nonneg _)
    _ ≤ ‖S - T‖ * (‖Φ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < ε := (lt_div_iff₀ (by positivity)).1 hST

end WeaklyCompactClosed

/-! ### 5. The five classical concrete ideals and their Banach lifts -/

section ConcreteIdeals

/-- The operator ideal $\mathcal{F}$ of bounded finite-rank operators. -/
def finiteRankIdeal : OperatorIdeal.{u} where
  component E F :=
    { carrier := {T : E →L[ℂ] F | (T : E →ₗ[ℂ] F).HasFiniteRange}
      zero_mem' := by simp
      add_mem' := fun {S T} hS hT ↦ by simpa using hS.add hT
      smul_mem' := fun c {T} hT ↦ by
        have h : ((c • T : E →L[ℂ] F) : E →ₗ[ℂ] F) =
            (c • LinearMap.id (R := ℂ) (M := F)) ∘ₗ (T : E →ₗ[ℂ] F) := by ext x; simp
        rw [mem_ofPred_eq, h]; exact hT.comp_left _ }
  smulRight_mem := fun {E F} _ _ _ _ _ _ f y ↦ by
    change ((f.smulRight y : E →L[ℂ] F) : E →ₗ[ℂ] F).HasFiniteRange
    have h : (f.smulRight y : E →ₗ[ℂ] F) = (toSpanSingleton ℂ y).toLinearMap ∘ₗ f.toLinearMap := by
      ext x; simp
    rw [h]; exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  comp_mem := fun {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ S T R hT ↦
    ((hT.comp_right (R : H →ₗ[ℂ] E)).comp_left (S : F →ₗ[ℂ] G) :
      ((S.comp (T.comp R) : H →L[ℂ] G) : H →ₗ[ℂ] G).HasFiniteRange)

/-- The operator ideal $\overline{\mathcal{F}}$ of **approximable operators** (norm-closure of
bounded finite-rank operators). -/
def approximableIdeal : OperatorIdeal.{u} where
  component E F := (finiteRankIdeal.component E F).topologicalClosure
  smulRight_mem f y := Submodule.le_topologicalClosure _ (finiteRankIdeal.smulRight_mem f y)
  comp_mem := fun {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ S T R hT ↦ by
    have hcont : Continuous fun A : E →L[ℂ] F ↦ S.comp (A.comp R) :=
      (compL ℂ H F G S).continuous.comp (((compL ℂ H E F).flip R).continuous)
    refine closure_minimal ?_ (finiteRankIdeal.component H G).isClosed_topologicalClosure
      (image_closure_subset_closure_image hcont ⟨T, hT, rfl⟩)
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.le_topologicalClosure _ (finiteRankIdeal.comp_mem S A R hA)

/-- The operator ideal $\mathcal{K}$ of compact operators. -/
def compactIdeal : OperatorIdeal.{u} where
  component E F := compactOperator (RingHom.id ℂ) E F
  smulRight_mem := fun {E F} _ _ _ _ _ _ f y ↦
    LinearMap.HasFiniteRange.isCompactOperator
      (show ((f.smulRight y : E →L[ℂ] F) : E →ₗ[ℂ] F).HasFiniteRange from
        finiteRankIdeal.smulRight_mem f y)
  comp_mem := fun S _ R hT ↦ (hT.comp_clm R).clm_comp S

/-- The operator ideal $\mathcal{S}$ of separable operators. -/
def separableIdeal : OperatorIdeal.{u} where
  component E F :=
    { carrier := {T : E →L[ℂ] F | T.IsSeparableOperator}
      zero_mem' := by
        refine (Set.finite_singleton (0 : F)).isSeparable.mono ?_
        rintro _ ⟨x, -, rfl⟩; simp
      add_mem' := fun {S T} hS hT ↦ by
        rw [mem_ofPred_eq, isSeparableOperator_iff_isSeparable_range] at hS hT ⊢
        refine ((hS.prod hT).image continuous_add).mono ?_
        rintro _ ⟨x, rfl⟩; exact ⟨(S x, T x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
      smul_mem' := fun c {T} hT ↦ by
        rw [mem_ofPred_eq, isSeparableOperator_iff_isSeparable_range] at hT ⊢
        refine (hT.image (continuous_const_smul c)).mono ?_
        rintro _ ⟨x, rfl⟩; exact ⟨T x, ⟨x, rfl⟩, rfl⟩ }
  smulRight_mem := fun {E F} _ _ _ _ _ _ f y ↦
    (LinearMap.HasFiniteRange.isCompactOperator
      (show ((f.smulRight y : E →L[ℂ] F) : E →ₗ[ℂ] F).HasFiniteRange from
        finiteRankIdeal.smulRight_mem f y)).isSeparableOperator
  comp_mem := fun S T R hT ↦ by
    change (S.comp (T.comp R)).IsSeparableOperator
    change T.IsSeparableOperator at hT
    rw [isSeparableOperator_iff_isSeparable_range] at hT ⊢
    refine (hT.image S.continuous).mono ?_
    rintro _ ⟨x, rfl⟩; exact ⟨T (R x), ⟨R x, rfl⟩, rfl⟩

/-- The operator ideal $\mathcal{W}$ of weakly compact operators. -/
def weaklyCompactIdeal : OperatorIdeal.{u} where
  component E F :=
    { carrier := {T : E →L[ℂ] F | T.IsWeaklyCompact}
      zero_mem' := isWeaklyCompact_zero
      add_mem' := fun hS hT ↦ hS.add hT
      smul_mem' := fun c _ hT ↦ hT.smul c }
  smulRight_mem := fun {E F} _ _ _ _ _ _ f y ↦
    (LinearMap.HasFiniteRange.isCompactOperator
      (show ((f.smulRight y : E →L[ℂ] F) : E →ₗ[ℂ] F).HasFiniteRange from
        finiteRankIdeal.smulRight_mem f y)).isWeaklyCompact
  comp_mem := fun S _ R hT ↦ (hT.comp_clm R).clm_comp S

section Membership

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Membership in `finiteRankIdeal` means `HasFiniteRange`. -/
@[simp, grind =] theorem mem_finiteRankIdeal_iff {T : E →L[ℂ] F} :
    T ∈ finiteRankIdeal.component E F ↔ (T : E →ₗ[ℂ] F).HasFiniteRange := Iff.rfl

/-- Membership in `approximableIdeal` means membership in the norm closure of finite-rank maps. -/
@[simp, grind =] theorem mem_approximableIdeal_iff {T : E →L[ℂ] F} :
    T ∈ approximableIdeal.component E F ↔
      T ∈ closure {S : E →L[ℂ] F | (S : E →ₗ[ℂ] F).HasFiniteRange} := Iff.rfl

/-- Membership in `compactIdeal` means `IsCompactOperator`. -/
@[simp, grind =] theorem mem_compactIdeal_iff {T : E →L[ℂ] F} :
    T ∈ compactIdeal.component E F ↔ IsCompactOperator T := Iff.rfl

/-- Membership in `separableIdeal` means `IsSeparableOperator`. -/
@[simp, grind =] theorem mem_separableIdeal_iff {T : E →L[ℂ] F} :
    T ∈ separableIdeal.component E F ↔ T.IsSeparableOperator := Iff.rfl

/-- Membership in `weaklyCompactIdeal` means `IsWeaklyCompact`. -/
@[simp, grind =] theorem mem_weaklyCompactIdeal_iff {T : E →L[ℂ] F} :
    T ∈ weaklyCompactIdeal.component E F ↔ T.IsWeaklyCompact := Iff.rfl

end Membership

/-! ### 6. Inclusions, closedness, non-closedness, injectivity, and surjectivity -/

/-- $\mathcal{F} \subseteq \overline{\mathcal{F}}$. -/
theorem finiteRankIdeal_le_approximableIdeal : finiteRankIdeal.{u} ≤ approximableIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ subset_closure hT

/-- Every closed operator ideal contains $\overline{\mathcal{F}}$. -/
theorem approximableIdeal_le_of_isClosed {I : OperatorIdeal.{u}} (hI : I.IsClosed) :
    approximableIdeal.{u} ≤ I :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦
    closure_minimal (fun _ hS ↦ I.hasFiniteRange_mem hS) (hI.isClosed_component _ _) hT

/-- $\overline{\mathcal{F}}$ is a closed operator ideal. -/
theorem isClosed_approximableIdeal : approximableIdeal.{u}.IsClosed :=
  fun E F ↦ (finiteRankIdeal.component E F).isClosed_topologicalClosure

/-- $\mathcal{K}$ is a closed operator ideal. -/
theorem isClosed_compactIdeal : compactIdeal.{u}.IsClosed :=
  fun _ _ ↦ isClosed_setOfPred_isCompactOperator

/-- $\mathcal{S}$ is a closed operator ideal. -/
theorem isClosed_separableIdeal : separableIdeal.{u}.IsClosed :=
  fun _ _ ↦ isClosed_setOfPred_isSeparableOperator

/-- $\mathcal{W}$ is a closed operator ideal. -/
theorem isClosed_weaklyCompactIdeal : weaklyCompactIdeal.{u}.IsClosed :=
  fun _ _ ↦ isClosed_setOfPred_isWeaklyCompact

/-- $\overline{\mathcal{F}} \subseteq \mathcal{K}$. -/
theorem approximableIdeal_le_compactIdeal : approximableIdeal.{u} ≤ compactIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦
    closure_minimal (fun _ hS ↦ LinearMap.HasFiniteRange.isCompactOperator hS)
      isClosed_setOfPred_isCompactOperator hT

/-- $\mathcal{K} \subseteq \mathcal{W}$. -/
theorem compactIdeal_le_weaklyCompactIdeal : compactIdeal.{u} ≤ weaklyCompactIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.isWeaklyCompact

/-- $\mathcal{K} \subseteq \mathcal{S}$. -/
theorem compactIdeal_le_separableIdeal : compactIdeal.{u} ≤ separableIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.isSeparableOperator

/-- The Banach operator ideal of approximable operators $(\overline{\mathcal{F}}, \|\cdot\|)$. -/
def approximableBanachIdeal : BanachOperatorIdeal.{u} :=
  approximableIdeal.toBanachOperatorIdeal isClosed_approximableIdeal

/-- The Banach operator ideal of compact operators $(\mathcal{K}, \|\cdot\|)$. -/
def compactBanachIdeal : BanachOperatorIdeal.{u} :=
  compactIdeal.toBanachOperatorIdeal isClosed_compactIdeal

/-- The Banach operator ideal of separable operators $(\mathcal{S}, \|\cdot\|)$. -/
def separableBanachIdeal : BanachOperatorIdeal.{u} :=
  separableIdeal.toBanachOperatorIdeal isClosed_separableIdeal

/-- The Banach operator ideal of weakly compact operators $(\mathcal{W}, \|\cdot\|)$. -/
def weaklyCompactBanachIdeal : BanachOperatorIdeal.{u} :=
  weaklyCompactIdeal.toBanachOperatorIdeal isClosed_weaklyCompactIdeal

@[simp] theorem approximableBanachIdeal_toOperatorIdeal :
    approximableBanachIdeal.{u}.toOperatorIdeal = approximableIdeal.{u} := rfl

@[simp] theorem compactBanachIdeal_toOperatorIdeal :
    compactBanachIdeal.{u}.toOperatorIdeal = compactIdeal.{u} := rfl

@[simp] theorem separableBanachIdeal_toOperatorIdeal :
    separableBanachIdeal.{u}.toOperatorIdeal = separableIdeal.{u} := rfl

@[simp] theorem weaklyCompactBanachIdeal_toOperatorIdeal :
    weaklyCompactBanachIdeal.{u}.toOperatorIdeal = weaklyCompactIdeal.{u} := rfl

section NonClosedFiniteRank

private lemma hasFiniteRange_diagonalTruncation {ι : Type u} [DecidableEq ι]
    (d : lp (fun _ : ι ↦ ℂ) ∞) (s : Finset ι) :
    ((lp.diagonalTruncation (p := 2) d s :
      lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
      lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).HasFiniteRange := by
  have : Module.Finite ℂ (LinearMap.range (lp.diagonalTruncation (p := 2) d s).toLinearMap) :=
    Module.rank_lt_aleph0_iff.mp
      ((lp.rank_diagonalTruncation_le (p := 2) d s).trans_lt Cardinal.natCast_lt_aleph0)
  exact Module.Finite.iff_fg.mp this

private lemma exists_mem_approximable_notMem_finiteRank_lp_equiv {ι : Type u} (e : ι ≃ ℕ) :
    ∃ T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2,
      T ∈ approximableIdeal.{u}.component _ _ ∧ T ∉ finiteRankIdeal.{u}.component _ _ := by
  classical
  let c : ι → ℂ := fun i ↦ ((1 / 2 : ℝ) ^ (e i) : ℂ)
  have hcnorm (i : ι) : ‖c i‖ = (1 / 2 : ℝ) ^ (e i) := by simp [c]
  have hc_mem : Memℓp c ∞ := memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; dsimp only; rw [hcnorm]
    exact pow_le_one₀ (by positivity) (by norm_num)⟩
  let d : lp (fun _ : ι ↦ ℂ) ∞ := ⟨c, hc_mem⟩
  let T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  refine ⟨T, ?_, ?_⟩
  · let s (n : ℕ) : Finset ι := (Finset.range n).image e.symm
    have hlim : Tendsto (fun n ↦ lp.diagonalTruncation (p := 2) d (s n)) atTop (𝓝 T) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rw [norm_sub_rev]
      refine lp.norm_diagonalCLM_sub_diagonalTruncation_le d (s n) (by positivity) fun i hi ↦ ?_
      have hge : n ≤ e i := by
        by_contra! hlt
        exact hi (Finset.mem_image.2 ⟨e i, Finset.mem_range.2 hlt, e.symm_apply_apply i⟩)
      change ‖c i‖ ≤ (1 / 2 : ℝ) ^ n; rw [hcnorm]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hge
    exact mem_closure_of_tendsto hlim
      (Eventually.of_forall fun n ↦ hasFiniteRange_diagonalTruncation d (s n))
  · intro hT
    rw [mem_finiteRankIdeal_iff] at hT
    have : Module.Finite ℂ
        (LinearMap.range (T : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2)) :=
      Module.Finite.iff_fg.mpr hT
    have hmem (i : ι) :
        lp.single 2 i (1 : ℂ) ∈
          LinearMap.range (T : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2) := by
      have hd0 : d i ≠ 0 := by simp [d, c]
      refine ⟨lp.single 2 i (d i)⁻¹, ?_⟩
      change lp.diagonalCLM (p := 2) d (lp.single 2 i (d i)⁻¹) = lp.single 2 i 1
      rw [lp.diagonalCLM_single, mul_inv_cancel₀ hd0]
    let v (i : ι) :
        LinearMap.range (T : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2) :=
      ⟨lp.single 2 i 1, hmem i⟩
    have hv : LinearIndependent ℂ v := by
      refine LinearIndependent.of_comp
        (LinearMap.range (T : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2)).subtype ?_
      simpa [Function.comp_def, v] using lp.linearIndependent_single_one (ι := ι) (𝕜 := ℂ) (p := 2)
    have : Infinite ι := Infinite.of_surjective e e.surjective
    exact Module.Finite.not_linearIndependent_of_infinite v hv

/-- Explicit witness on `lp (fun _ : ℕ ↦ ℂ) 2` separating `finiteRankIdeal` from
`approximableIdeal`. -/
theorem exists_mem_approximableIdeal_notMem_finiteRankIdeal_lp :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      T ∈ approximableIdeal.{0}.component _ _ ∧ T ∉ finiteRankIdeal.{0}.component _ _ :=
  exists_mem_approximable_notMem_finiteRank_lp_equiv (Equiv.refl ℕ)

/-- The finite-rank operator ideal $\mathcal{F}$ is not norm-closed. -/
theorem not_isClosed_finiteRankIdeal : ¬ finiteRankIdeal.{u}.IsClosed := by
  intro hclosed
  obtain ⟨T, hTapp, hTnfr⟩ :=
    exists_mem_approximable_notMem_finiteRank_lp_equiv (Equiv.ulift : ULift.{u} ℕ ≃ ℕ)
  have hsub : T ∈ closure (finiteRankIdeal.component (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2)
      (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2) : Set _) := hTapp
  rw [(hclosed.isClosed_component (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2)
    (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2)).closure_eq] at hsub
  exact hTnfr hsub

end NonClosedFiniteRank

section InjectivitySurjectivity

private lemma antilipschitzWith_of_forall_mul_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι : E →L[ℂ] F} {c : ℝ} (hc : 0 < c) (h : ∀ y : E, c * ‖y‖ ≤ ‖ι y‖) :
    AntilipschitzWith ⟨c⁻¹, inv_nonneg.2 hc.le⟩ ι :=
  AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖ι (x - y)‖ := mul_le_mul_of_nonneg_left (h (x - y)) (inv_nonneg.2 hc.le)

private lemma isCompactOperator_of_comp_surjective {G E M : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [TopologicalSpace M]
    {f : E → M} {π : G →L[ℂ] E} (hπ : Function.Surjective π)
    (hfπ : IsCompactOperator (f ∘ π)) : IsCompactOperator f := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact] at hfπ ⊢
  obtain ⟨V, hV, K, hK, hVK⟩ := hfπ
  refine ⟨π '' V, by simpa using (π.isOpenMap hπ).image_mem_nhds hV, K, hK, ?_⟩
  simpa [Set.image_image] using hVK

/-- The compact operator ideal $\mathcal{K}$ is injective. -/
theorem isInjective_compactIdeal : compactIdeal.{u}.IsInjective := by
  intro E F G _ _ _ _ _ _ _ _ _ T ι ⟨c, hc, hι⟩ hcomp
  rw [mem_compactIdeal_iff] at hcomp ⊢
  have hanti := antilipschitzWith_of_forall_mul_norm_le hc hι
  have hpre : TotallyBounded (ι ⁻¹' ((ι.comp T) '' closedBall 0 1)) :=
    totallyBounded_preimage (hanti.isUniformInducing ι.uniformContinuous)
      (hcomp.totallyBounded_image_closedBall (σ₁₂ := RingHom.id ℂ) 1)
  refine (isCompactOperator_iff_totallyBounded_image_closedBall (T : E →ₗ[ℂ] F) one_pos).2
    (hpre.subset ?_)
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

/-- The compact operator ideal $\mathcal{K}$ is surjective. -/
theorem isSurjective_compactIdeal : compactIdeal.{u}.IsSurjective := by
  intro G E F _ _ _ _ _ _ _ _ _ T π hπ hcomp
  exact isCompactOperator_of_comp_surjective hπ hcomp

/-- The separable operator ideal $\mathcal{S}$ is injective. -/
theorem isInjective_separableIdeal : separableIdeal.{u}.IsInjective := by
  intro E F G _ _ _ _ _ _ _ _ _ T ι ⟨c, hc, hι⟩ hsep
  rw [mem_separableIdeal_iff] at hsep ⊢
  have hanti := antilipschitzWith_of_forall_mul_norm_le hc hι
  have hpre : TopologicalSpace.IsSeparable (ι ⁻¹' ((ι.comp T) '' closedBall 0 1)) :=
    (hanti.isEmbedding ι.continuous).isSeparable_preimage hsep
  refine hpre.mono ?_
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

/-- The separable operator ideal $\mathcal{S}$ is surjective. -/
theorem isSurjective_separableIdeal : separableIdeal.{u}.IsSurjective := by
  intro G E F _ _ _ _ _ _ _ _ _ T π hπ hsep
  rw [mem_separableIdeal_iff, isSeparableOperator_iff_isSeparable_range] at hsep ⊢
  have hrange : Set.range (T.comp π) = Set.range T := by
    ext y
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨π z, hz⟩, fun ⟨x, hx⟩ ↦ let ⟨z, hz⟩ := hπ x; ⟨z, by simp [hz, hx]⟩⟩
  rwa [← hrange]

/-- The weakly compact operator ideal $\mathcal{W}$ is injective. -/
theorem isInjective_weaklyCompactIdeal : weaklyCompactIdeal.{u}.IsInjective := by
  intro E F G _ _ _ _ _ _ _ _ _ T ι ⟨c, hc, hι⟩ hwc
  have hanti := antilipschitzWith_of_forall_mul_norm_le hc hι
  have hinj : Function.Injective ι := hanti.injective
  have hclosed : _root_.IsClosed (Set.range ι) := hanti.isClosed_range ι.uniformContinuous
  have hpre_surj : Function.Surjective (precomp ℂ ι : StrongDual ℂ G →L[ℂ] StrongDual ℂ F) := by
    intro f
    let e := ι.equivRange hinj hclosed
    let f' : StrongDual ℂ ι.range := f.comp e.symm.toContinuousLinearMap
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq ι.range f'
    refine ⟨g, ContinuousLinearMap.ext fun y ↦ ?_⟩
    have hgy := hg (e y); have hey : (e y : G) = ι y := rfl
    change g (ι y) = f y; rw [← hey, hgy]
    change f (e.symm ⟨ι y, ⟨y, rfl⟩⟩) = f y
    rw [ContinuousLinearMap.equivRange_symm_apply]
  have hbid_inj : Function.Injective
      (precomp ℂ (precomp ℂ ι : StrongDual ℂ G →L[ℂ] StrongDual ℂ F) :
        StrongDual ℂ (StrongDual ℂ F) →L[ℂ] StrongDual ℂ (StrongDual ℂ G)) := by
    intro Ψ₁ Ψ₂ hΨ; ext f; obtain ⟨g, rfl⟩ := hpre_surj f; exact DFunLike.congr_fun hΨ g
  rw [mem_weaklyCompactIdeal_iff, isWeaklyCompact_iff_range_subset] at hwc ⊢
  rintro _ ⟨Φ, rfl⟩
  obtain ⟨z, hz⟩ := hwc ⟨Φ, rfl⟩
  have hz_mem : z ∈ ι.range := by
    by_contra hz_not
    obtain ⟨g, hg_zero, hg_one⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hclosed hz_not
    have h1 := congrArg (fun Ψ : StrongDual ℂ (StrongDual ℂ G) ↦ Ψ g) hz
    have hcomp_g : g.comp (ι.comp T) = 0 :=
      ContinuousLinearMap.ext fun x ↦ hg_zero (ι (T x)) ⟨T x, rfl⟩
    have h0 : precomp ℂ (precomp ℂ (ι.comp T) : StrongDual ℂ G →L[ℂ] StrongDual ℂ E) Φ g = 0 := by
      simp only [precomp_apply, comp_apply, hcomp_g, map_zero]
    exact one_ne_zero (hg_one.symm.trans (h1.trans h0))
  obtain ⟨y, rfl⟩ := hz_mem
  refine ⟨y, hbid_inj (ContinuousLinearMap.ext fun g ↦ ?_)⟩
  have h := congrArg (fun Ψ : StrongDual ℂ (StrongDual ℂ G) ↦ Ψ g) hz
  simp only [precomp_apply, comp_apply, NormedSpace.dual_def] at h ⊢
  exact h

/-- The weakly compact operator ideal $\mathcal{W}$ is surjective. -/
theorem isSurjective_weaklyCompactIdeal : weaklyCompactIdeal.{u}.IsSurjective := by
  intro G E F _ _ _ _ _ _ _ _ _ T π hπ hwc
  rw [mem_weaklyCompactIdeal_iff, isWeaklyCompact_iff_isCompactOperator] at hwc ⊢
  exact isCompactOperator_of_comp_surjective hπ hwc

end InjectivitySurjectivity

/-! ### 7. Dual-ideal identities (Pietsch Prop. 4.4.7) and separation witnesses -/

section DualIdentities

private lemma hasFiniteRange_of_comp_injective {E F G : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    {T : E →ₗ[ℂ] F} {ι : F →ₗ[ℂ] G} (hι : Function.Injective ι)
    (h : (ι ∘ₗ T).HasFiniteRange) : T.HasFiniteRange := by
  have : Module.Finite ℂ (LinearMap.range (ι ∘ₗ T)) := Module.Finite.iff_fg.mpr h
  rw [LinearMap.range_comp] at this
  exact Module.Finite.iff_fg.mp
    (Module.Finite.equiv (Submodule.equivMapOfInjective ι hι (LinearMap.range T)).symm)

private lemma hasFiniteRange_precomp_of_hasFiniteRange {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {S : A →L[ℂ] B} (hS : (S : A →ₗ[ℂ] B).HasFiniteRange) :
    ((precomp ℂ S : StrongDual ℂ B →L[ℂ] StrongDual ℂ A) :
      StrongDual ℂ B →ₗ[ℂ] StrongDual ℂ A).HasFiniteRange := by
  obtain ⟨m, f, y, rfl⟩ := exists_sum_smulRight_of_hasFiniteRange hS
  have hpre : (precomp ℂ (∑ i : Fin m, (f i).smulRight (y i)) :
      StrongDual ℂ B →L[ℂ] StrongDual ℂ A) =
      ∑ i : Fin m, (NormedSpace.inclusionInDoubleDual ℂ B (y i)).smulRight (f i) := by
    ext g a; simp [NormedSpace.dual_def, mul_comm]
  rw [hpre]
  have hsingle (i : Fin m) :
      (((NormedSpace.inclusionInDoubleDual ℂ B (y i)).smulRight (f i) :
        StrongDual ℂ B →L[ℂ] StrongDual ℂ A) :
        StrongDual ℂ B →ₗ[ℂ] StrongDual ℂ A).HasFiniteRange := by
    have h : (((NormedSpace.inclusionInDoubleDual ℂ B (y i)).smulRight (f i) :
        StrongDual ℂ B →L[ℂ] StrongDual ℂ A) :
        StrongDual ℂ B →ₗ[ℂ] StrongDual ℂ A) =
        (toSpanSingleton ℂ (f i)).toLinearMap ∘ₗ
          (NormedSpace.inclusionInDoubleDual ℂ B (y i)).toLinearMap := by ext g a; simp
    rw [h]; exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  clear hpre
  exact Finset.sum_induction _ (fun U : StrongDual ℂ B →L[ℂ] StrongDual ℂ A ↦
      (U : StrongDual ℂ B →ₗ[ℂ] StrongDual ℂ A).HasFiniteRange)
    (fun {U V} hU hV ↦ by simpa using hU.add hV) (by simp) fun i _ ↦ hsingle i

private lemma hasFiniteRange_precomp_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) :
    ((precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) :
      StrongDual ℂ F →ₗ[ℂ] StrongDual ℂ E).HasFiniteRange ↔ (T : E →ₗ[ℂ] F).HasFiniteRange := by
  refine ⟨fun hT ↦ ?_, hasFiniteRange_precomp_of_hasFiniteRange⟩
  let Tstar : StrongDual ℂ F →L[ℂ] StrongDual ℂ E := precomp ℂ T
  let Tbid : StrongDual ℂ (StrongDual ℂ E) →L[ℂ] StrongDual ℂ (StrongDual ℂ F) := precomp ℂ Tstar
  have hbid : ((Tbid : StrongDual ℂ (StrongDual ℂ E) →ₗ[ℂ]
      StrongDual ℂ (StrongDual ℂ F))).HasFiniteRange := hasFiniteRange_precomp_of_hasFiniteRange hT
  have hnat : ((NormedSpace.inclusionInDoubleDual ℂ F : F →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ F)) ∘ₗ
        (T : E →ₗ[ℂ] F)) =
      ((Tbid : StrongDual ℂ (StrongDual ℂ E) →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ F)) ∘ₗ
        (NormedSpace.inclusionInDoubleDual ℂ E : E →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ E))) := by
    ext x g; rfl
  exact hasFiniteRange_of_comp_injective (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).injective
    (hnat ▸ hbid.comp_right
      (NormedSpace.inclusionInDoubleDual ℂ E : E →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ E)))

/-- Pietsch [Pie-80, Prop. 4.4.7]: $\mathcal{F}^{\mathrm{dual}} = \mathcal{F}$. -/
@[simp] theorem finiteRankIdeal_dual : finiteRankIdeal.{u}.dual = finiteRankIdeal.{u} :=
  OperatorIdeal.ext fun T ↦ hasFiniteRange_precomp_iff T

/-- Pietsch [Pie-80, Prop. 4.4.7]: $\mathcal{K}^{\mathrm{dual}} = \mathcal{K}$
(Schauder's theorem). -/
@[simp] theorem compactIdeal_dual : compactIdeal.{u}.dual = compactIdeal.{u} :=
  OperatorIdeal.ext fun _ ↦ isCompactOperator_precomp_iff

/-- Pietsch [Pie-80, Prop. 4.4.7]: $\mathcal{W}^{\mathrm{dual}} = \mathcal{W}$
(Gantmacher's theorem). -/
@[simp] theorem weaklyCompactIdeal_dual : weaklyCompactIdeal.{u}.dual = weaklyCompactIdeal.{u} :=
  OperatorIdeal.ext fun _ ↦ isWeaklyCompact_precomp_iff

/-- Pietsch [Pie-80, Prop. 4.4.7]: $\overline{\mathcal{F}}^{\mathrm{dual}} =
\overline{\mathcal{F}}$, proved via Schauder's theorem and the principle of local reflexivity. -/
@[simp]
theorem approximableIdeal_dual : approximableIdeal.{u}.dual = approximableIdeal.{u} := by
  refine OperatorIdeal.ext fun {E F} _ _ _ _ _ _ T ↦ ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · rw [OperatorIdeal.mem_dual_component_iff] at hT
    have hTcomp : IsCompactOperator T :=
      IsCompactOperator.of_precomp (approximableIdeal_le_compactIdeal hT)
    rw [mem_approximableIdeal_iff, Metric.mem_closure_iff] at hT ⊢
    intro ε hε
    set δ := ε / 6 with hδ_def
    have hδ : 0 < δ := by positivity
    obtain ⟨U, hU_fr, hTU⟩ := hT δ hδ
    rw [dist_eq_norm] at hTU
    obtain ⟨m, Φ, f, rfl⟩ := exists_sum_smulRight_of_hasFiniteRange hU_fr
    let A₀ : E →L[ℂ] StrongDual ℂ (StrongDual ℂ F) := ∑ i : Fin m, (f i).smulRight (Φ i)
    have hA₀_bound (x : E) : ‖NormedSpace.inclusionInDoubleDual ℂ F (T x) - A₀ x‖ ≤ δ * ‖x‖ := by
      refine opNorm_le_bound _ (mul_nonneg hδ.le (norm_nonneg x)) fun g ↦ ?_
      have heval : (NormedSpace.inclusionInDoubleDual ℂ F (T x) - A₀ x) g =
          (((precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) -
            ∑ i : Fin m, (Φ i).smulRight (f i)) g) x := by
        simp only [sub_apply, NormedSpace.dual_def, A₀, sum_apply, smulRight_apply]
        simp [mul_comm]
      rw [heval]
      calc ‖(((precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) -
              ∑ i : Fin m, (Φ i).smulRight (f i)) g) x‖
          ≤ ‖((precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) -
              ∑ i : Fin m, (Φ i).smulRight (f i)) g‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
        _ ≤ (‖(precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) -
              ∑ i : Fin m, (Φ i).smulRight (f i)‖ * ‖g‖) * ‖x‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ g
        _ ≤ (δ * ‖g‖) * ‖x‖ := by gcongr
        _ = (δ * ‖x‖) * ‖g‖ := by ring
    obtain ⟨t, ht, hcover⟩ := totallyBounded_iff.1 (hTcomp.totallyBounded_image_closedBall 1) δ hδ
    let V : Submodule ℂ (StrongDual ℂ (StrongDual ℂ F)) :=
      Submodule.span ℂ (Set.range Φ ∪ NormedSpace.inclusionInDoubleDual ℂ F '' t)
    have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ
      ((Set.finite_range Φ).union (ht.image (NormedSpace.inclusionInDoubleDual ℂ F)))
    obtain ⟨L, hL_norm, -, hL_inv⟩ := V.subtypeₗᵢ.exists_continuousLinearMap_of_doubleDual ⊥ one_pos
    have hA₀_mem (x : E) : A₀ x ∈ V := by
      dsimp only [A₀]; rw [sum_apply]
      exact Submodule.sum_mem V fun i _ ↦
        Submodule.smul_mem V _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
    let A : E →L[ℂ] V := A₀.codRestrict V hA₀_mem
    let R : E →L[ℂ] F := L.comp A
    have hR_fr : (R : E →ₗ[ℂ] F).HasFiniteRange :=
      (LinearMap.HasFiniteRange.of_isNoetherian_rng (V := E) (V₂ := V)).comp_left (L : V →ₗ[ℂ] F)
    refine ⟨R, hR_fr, ?_⟩
    rw [dist_eq_norm]
    refine (opNorm_le_of_unit_norm (by positivity : 0 ≤ 5 * δ) fun x hx ↦ ?_).trans_lt
      (by rw [hδ_def]; linarith)
    obtain ⟨y, hyt, hxy⟩ :=
      mem_iUnion₂.1 (hcover (mem_image_of_mem T (mem_closedBall_zero_iff.2 hx.le)))
    rw [mem_ball, dist_eq_norm] at hxy
    let vy : V := ⟨NormedSpace.inclusionInDoubleDual ℂ F y,
      Submodule.subset_span (Or.inr ⟨y, hyt, rfl⟩)⟩
    have hdiff : (T - R) x = (T x - y) + L (vy - A x) := by
      simp [R, map_sub, hL_inv vy y rfl]
    have hvyA : ‖vy - A x‖ ≤ ‖y - T x‖ + δ * ‖x‖ := by
      have h1 : ‖vy - A x‖ = ‖NormedSpace.inclusionInDoubleDual ℂ F y - A₀ x‖ := rfl
      have h2 : NormedSpace.inclusionInDoubleDual ℂ F y - A₀ x =
          NormedSpace.inclusionInDoubleDual ℂ F (y - T x) +
            (NormedSpace.inclusionInDoubleDual ℂ F (T x) - A₀ x) := by rw [map_sub]; abel
      rw [h1, h2]
      exact (norm_add_le _ _).trans
        (add_le_add (NormedSpace.double_dual_bound ℂ F (y - T x)) (hA₀_bound x))
    calc ‖(T - R) x‖ = ‖(T x - y) + L (vy - A x)‖ := congrArg norm hdiff
      _ ≤ ‖T x - y‖ + ‖L (vy - A x)‖ := norm_add_le _ _
      _ ≤ ‖T x - y‖ + (1 + 1) * ‖vy - A x‖ := add_le_add le_rfl (hL_norm (vy - A x)).2
      _ ≤ δ + 2 * (δ + δ * 1) := by
        have hyTx : ‖y - T x‖ ≤ δ := by rw [norm_sub_rev]; exact hxy.le
        nlinarith [hx, hxy.le, hyTx, hvyA]
      _ = 5 * δ := by ring
  · rw [OperatorIdeal.mem_dual_component_iff, mem_approximableIdeal_iff]
    rw [mem_approximableIdeal_iff] at hT
    have himg : (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) ∈
        closure ((precompLinearIsometry (𝕜 := ℂ) (E := E) (F := F)) ''
          {S : E →L[ℂ] F | (S : E →ₗ[ℂ] F).HasFiniteRange}) :=
      image_closure_subset_closure_image
        (precompLinearIsometry (𝕜 := ℂ) (E := E) (F := F)).continuous
        ⟨T, hT, precompLinearIsometry_apply T⟩
    refine closure_mono ?_ himg
    rintro _ ⟨S, hS, rfl⟩
    rw [precompLinearIsometry_apply]
    exact (hasFiniteRange_precomp_iff S).2 hS

/-- Dual equality for `approximableBanachIdeal`. -/
@[simp] theorem approximableBanachIdeal_dual :
    approximableBanachIdeal.{u}.dual = approximableBanachIdeal.{u} := by
  refine BanachOperatorIdeal.ext (NormedOperatorIdeal.ext (fun _ ↦ ?_) (fun T _ _ ↦ ?_))
  · rw [BanachOperatorIdeal.dual_toOperatorIdeal, approximableBanachIdeal_toOperatorIdeal,
      approximableIdeal_dual]
  · change ‖(precomp ℂ T : StrongDual ℂ _ →L[ℂ] StrongDual ℂ _)‖ = ‖T‖; exact norm_precomp T

/-- Dual equality for `compactBanachIdeal`. -/
@[simp] theorem compactBanachIdeal_dual :
    compactBanachIdeal.{u}.dual = compactBanachIdeal.{u} := by
  refine BanachOperatorIdeal.ext (NormedOperatorIdeal.ext (fun _ ↦ ?_) (fun T _ _ ↦ ?_))
  · rw [BanachOperatorIdeal.dual_toOperatorIdeal, compactBanachIdeal_toOperatorIdeal,
      compactIdeal_dual]
  · change ‖(precomp ℂ T : StrongDual ℂ _ →L[ℂ] StrongDual ℂ _)‖ = ‖T‖; exact norm_precomp T

/-- Dual equality for `weaklyCompactBanachIdeal`. -/
@[simp] theorem weaklyCompactBanachIdeal_dual :
    weaklyCompactBanachIdeal.{u}.dual = weaklyCompactBanachIdeal.{u} := by
  refine BanachOperatorIdeal.ext (NormedOperatorIdeal.ext (fun _ ↦ ?_) (fun T _ _ ↦ ?_))
  · rw [BanachOperatorIdeal.dual_toOperatorIdeal, weaklyCompactBanachIdeal_toOperatorIdeal,
      weaklyCompactIdeal_dual]
  · change ‖(precomp ℂ T : StrongDual ℂ _ →L[ℂ] StrongDual ℂ _)‖ = ‖T‖; exact norm_precomp T

end DualIdentities

section SeparationWitnesses

/-- The identity on `lp (fun _ : ℕ ↦ ℂ) 2` is weakly compact (since `ℓ²` is reflexive). -/
theorem id_mem_weaklyCompactIdeal_lp_two :
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∈ weaklyCompactIdeal.{0}.component _ _ := by
  rw [mem_weaklyCompactIdeal_iff, isWeaklyCompact_id_iff]
  exact lp.surjective_inclusionInDoubleDual (p := 2) (by norm_num) (by simp)

/-- The identity on `lp (fun _ : ℕ ↦ ℂ) 2` is a separable operator. -/
theorem id_mem_separableIdeal_lp_two :
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∈ separableIdeal.{0}.component _ _ := by
  rw [mem_separableIdeal_iff, isSeparableOperator_iff_isSeparable_range]
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (p := 2) (by simp)
  simpa [coe_id', Set.range_id] using TopologicalSpace.isSeparable_univ_iff.2 this

/-- The identity on `lp (fun _ : ℕ ↦ ℂ) 2` is not compact. -/
theorem id_notMem_compactIdeal_lp_two :
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∉ compactIdeal.{0}.component _ _ := by
  rw [mem_compactIdeal_iff]
  intro hcomp
  have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).1 hcomp
  exact Module.Finite.not_linearIndependent_of_infinite
    (fun i : ℕ ↦ lp.single 2 i (1 : ℂ)) (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℂ) (p := 2))

end SeparationWitnesses

end ConcreteIdeals

end ContinuousLinearMap

end
