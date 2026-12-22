/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Amenable.GromovMeanDimension
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Topology.Dimension.CoveringDimension
import PaperLib.Topology.Dimension.CubePartition
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Topology.Connected.PathConnected
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Completely Positive Mean Dimension, Completely Infinite Entropy, and Path-Connected Full Shifts

This module develops completely positive mean topological dimension, completely infinite
topological entropy, open-cover entropy monotonicity under topological semiconjugacies
(`Dynamics.IsTopologicalSemiconj` / `Dynamics.IsTopologicalFactor`), the cube-face separation
lower bound for Gromov width dimension, and the Lindenstrauss–Weiss / Li / Coornaert theorem that
every nontrivial compact metrizable factor of a two-sided full shift $(K^\mathbb{Z}, \sigma)$ over
a path-connected compact metrizable alphabet $K$ has positive mean dimension and infinite
topological entropy. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.HasCompletelyPositiveMeanDim`: every nontrivial compact metrizable factor of `(X, T)`
  has strictly positive Gromov mean dimension.
- `Dynamics.HasCompletelyInfiniteEntropy`: every nontrivial compact metrizable factor of `(X, T)`
  has infinite Adler–Konheim–McAndrew topological entropy.
- `Dynamics.FactorEntropyMeanDimConjecture`: open conjecture asserting equivalence between
  completely infinite entropy and completely positive mean dimension for compact metrizable
  homeomorphisms.

## Main results

- `Dynamics.IsTopologicalSemiconj.akmEntropy_le`: monotonicity of Adler–Konheim–McAndrew
  open-cover entropy under topological semiconjugacies.
- `Dynamics.HasCompletelyPositiveMeanDim.meanDim_pos`,
  `Dynamics.HasCompletelyInfiniteEntropy.akmEntropy_eq_top`,
  `Dynamics.HasCompletelyInfiniteEntropy.coverEntropy_eq_top`: universe-polymorphic factor
  elimination lemmas.
- `Dynamics.HasCompletelyPositiveMeanDim.of_factor`,
  `Dynamics.HasCompletelyInfiniteEntropy.of_factor`,
  `Dynamics.IsTopologicallyConjugate.hasCompletelyPositiveMeanDim_iff`,
  `Dynamics.IsTopologicallyConjugate.hasCompletelyInfiniteEntropy_iff`,
  `Dynamics.HasCompletelyPositiveMeanDim.of_iterate`,
  `Dynamics.HasCompletelyInfiniteEntropy.of_iterate`: factor, conjugacy, and iterate permanence.
- `Dynamics.le_widimWith_of_cube_face_sep`: cube-face separation lower bound
  $\mathrm{widim}_\varepsilon(Y, \rho_Y) \ge k$ for continuous maps $[0, 1]^k \to Y$.
- `Dynamics.meanDim_pos_of_factor_twoSidedShift`,
  `Dynamics.akmEntropy_eq_top_of_factor_twoSidedShift`,
  `Dynamics.coverEntropy_eq_top_of_factor_twoSidedShift`,
  `Dynamics.hasCompletelyPositiveMeanDim_twoSidedShift`,
  `Dynamics.hasCompletelyInfiniteEntropy_twoSidedShift`: positive mean dimension and infinite
  topological entropy for nontrivial factors of path-connected full shifts.
- `Dynamics.hasCompletelyInfiniteEntropy_iff_hasCompletelyPositiveMeanDim_twoSidedShift`,
  `Dynamics.exists_hasCompletelyPositiveMeanDim_and_not`: confirmation of the factor conjecture
  for path-connected full shifts, together with positive and negative examples.

## References

- E. Lindenstrauss, *Mean dimension, small entropy factors and an embedding theorem*,
  Publ. Math. Inst. Hautes Études Sci. **89** (1999), 227–262, `doi:10.1007/bf02698858`.
- E. Lindenstrauss and B. Weiss, *Mean topological dimension*, Israel J. Math. **115** (2000),
  1–24, `doi:10.1007/bf02810577`.
- M. Coornaert, *Topological Dimension and Dynamical Systems*, Universitext, Springer, Cham, 2015,
  `doi:10.1007/978-3-319-19794-4`.
- P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
* Lei Jin, Yixiao Qiao, *Infinite topological entropy, positive mean dimension, and factors of
  subshifts*, arXiv:2504.11040 (2025) (source licensed under CC BY 4.0).

## Tags

mean dimension, topological entropy, full shift, topological factor, KKM theorem
-/

public section

open ExpGrowth Filter Function Set Topology
open scoped BigOperators ENNReal Pointwise Topology unitInterval

namespace Dynamics

/-! ### Complete positivity predicates and factor permanence -/

section FactorMapsAndPredicates

universe u v

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Under a topological semiconjugacy (factor map) $\pi : (X, T) \to (Y, S)$, the
Adler–Konheim–McAndrew open-cover entropy of $(Y, S)$ is bounded above by that of $(X, T)$. -/
theorem IsTopologicalSemiconj.akmEntropy_le {π : X → Y} {T : X → X} {S : Y → Y}
    (h : IsTopologicalSemiconj π T S) :
    akmEntropy S Set.univ ≤ akmEntropy T Set.univ := by
  have himg : π '' Set.univ = Set.univ := by
    rw [Set.image_univ, h.surjective.range_eq]
  rw [← himg]
  exact akmEntropy_image_le_of_semiconj h.continuous h.semiconj Set.univ

/-- A dynamical system $(X, T)$ has *completely positive mean dimension* if every nontrivial
compact metrizable factor $(Y, S)$ of $(X, T)$ satisfies $\mathrm{mdim}(Y, S) > 0$. -/
@[expose]
def HasCompletelyPositiveMeanDim (T : X → X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [Nontrivial Y] (S : Y → Y), Continuous S → IsTopologicalFactor S T → 0 < meanDim S

/-- Definitional formula for `Dynamics.HasCompletelyPositiveMeanDim`. -/
theorem hasCompletelyPositiveMeanDim_def (T : X → X) :
    HasCompletelyPositiveMeanDim T =
      (∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
        [Nontrivial Y] (S : Y → Y), Continuous S → IsTopologicalFactor S T → 0 < meanDim S) := by
  rfl

/-- Equivalence characterization of `Dynamics.HasCompletelyPositiveMeanDim`. -/
@[simp, grind =]
theorem hasCompletelyPositiveMeanDim_iff {T : X → X} :
    HasCompletelyPositiveMeanDim T ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
        [Nontrivial Y] (S : Y → Y), Continuous S → IsTopologicalFactor S T → 0 < meanDim S :=
  Iff.rfl

/-- A dynamical system $(X, T)$ has *completely infinite topological entropy* if every nontrivial
compact metrizable factor $(Y, S)$ of $(X, T)$ satisfies $h_{\mathrm{AKM}}(S, Y) = \infty$. -/
@[expose]
def HasCompletelyInfiniteEntropy (T : X → X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [Nontrivial Y] (S : Y → Y), Continuous S → IsTopologicalFactor S T →
      akmEntropy S Set.univ = ⊤

/-- Definitional formula for `Dynamics.HasCompletelyInfiniteEntropy`. -/
theorem hasCompletelyInfiniteEntropy_def (T : X → X) :
    HasCompletelyInfiniteEntropy T =
      (∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
        [Nontrivial Y] (S : Y → Y), Continuous S → IsTopologicalFactor S T →
          akmEntropy S Set.univ = ⊤) := by rfl

/-- Equivalence characterization of `Dynamics.HasCompletelyInfiniteEntropy`. -/
@[simp, grind =]
theorem hasCompletelyInfiniteEntropy_iff {T : X → X} :
    HasCompletelyInfiniteEntropy T ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
        [Nontrivial Y] (S : Y → Y), Continuous S → IsTopologicalFactor S T →
          akmEntropy S Set.univ = ⊤ := Iff.rfl

private noncomputable def factorPullbackType {π : X → Y} (hπ : Surjective π) : Type u :=
  Set.range (surjInv hπ)

private noncomputable def factorPullbackEquiv {π : X → Y} (hπ : Surjective π) :
    factorPullbackType hπ ≃ Y where
  toFun z := π z.val
  invFun y := ⟨surjInv hπ y, Set.mem_range_self y⟩
  left_inv z := by
    rcases z with ⟨x, y, rfl⟩
    exact Subtype.ext (congrArg (surjInv hπ) (surjInv_eq hπ y))
  right_inv y := surjInv_eq hπ y

private noncomputable instance instTopologicalSpaceFactorPullback {π : X → Y} (hπ : Surjective π) :
    TopologicalSpace (factorPullbackType hπ) :=
  TopologicalSpace.induced (factorPullbackEquiv hπ) ‹TopologicalSpace Y›

private noncomputable def factorPullbackHomeomorph {π : X → Y} (hπ : Surjective π) :
    factorPullbackType hπ ≃ₜ Y :=
  (factorPullbackEquiv hπ).toHomeomorphOfIsInducing ⟨rfl⟩

private lemma factorPullback_setup {T : X → X} {S : Y → Y} {π : X → Y}
    (hS : Continuous S) (hπ : IsTopologicalSemiconj π T S)
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nontrivial Y] :
    let e := factorPullbackHomeomorph hπ.surjective
    let S₀ := e.symm ∘ S ∘ e
    CompactSpace (factorPullbackType hπ.surjective) ∧
      TopologicalSpace.MetrizableSpace (factorPullbackType hπ.surjective) ∧
      Nontrivial (factorPullbackType hπ.surjective) ∧
      Continuous S₀ ∧
      e.IsTopologicalConjugacy S₀ S ∧
      IsTopologicalSemiconj (e.symm ∘ π) T S₀ := by
  let e := factorPullbackHomeomorph hπ.surjective
  refine ⟨e.symm.compactSpace, e.isEmbedding.metrizableSpace, e.toEquiv.nontrivial,
    e.symm.continuous.comp (hS.comp e.continuous), fun z ↦ by simp, ?_⟩
  exact (Homeomorph.IsTopologicalConjugacy.isTopologicalSemiconj (h := e.symm)
    fun y ↦ by simp [e]).comp hπ

/-- Universe-polymorphic elimination for `Dynamics.HasCompletelyPositiveMeanDim`: any nontrivial
compact metrizable factor $(Y, S)$ of $(X, T)$ (in an arbitrary universe `v`) satisfies
$0 < \mathrm{mdim}(Y, S)$. -/
theorem HasCompletelyPositiveMeanDim.meanDim_pos {T : X → X}
    (hT : HasCompletelyPositiveMeanDim T)
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nontrivial Y]
    {S : Y → Y} (hS : Continuous S) {π : X → Y} (hπ : IsTopologicalSemiconj π T S) :
    0 < meanDim S := by
  let e := factorPullbackHomeomorph hπ.surjective
  let S₀ := e.symm ∘ S ∘ e
  obtain ⟨_, _, _, hS₀, he_conj, hπ₀⟩ := factorPullback_setup hS hπ
  have hconj : IsTopologicallyConjugate S₀ S := isTopologicallyConjugate_iff.mpr ⟨e, he_conj⟩
  rw [← hconj.meanDim_eq]
  exact hT (factorPullbackType hπ.surjective) S₀ hS₀ ⟨e.symm ∘ π, hπ₀⟩

/-- Universe-polymorphic elimination for `Dynamics.HasCompletelyInfiniteEntropy`: any nontrivial
compact metrizable factor $(Y, S)$ of $(X, T)$ (in an arbitrary universe `v`) satisfies
$h_{\mathrm{AKM}}(S, Y) = \infty$. -/
theorem HasCompletelyInfiniteEntropy.akmEntropy_eq_top {T : X → X}
    (hT : HasCompletelyInfiniteEntropy T)
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nontrivial Y]
    {S : Y → Y} (hS : Continuous S) {π : X → Y} (hπ : IsTopologicalSemiconj π T S) :
    akmEntropy S Set.univ = ⊤ := by
  let e := factorPullbackHomeomorph hπ.surjective
  let S₀ := e.symm ∘ S ∘ e
  obtain ⟨_, _, _, hS₀, he_conj, hπ₀⟩ := factorPullback_setup hS hπ
  have heq : akmEntropy S Set.univ = akmEntropy S₀ Set.univ := by
    have h1 := akmEntropy_image_homeomorph e he_conj Set.univ
    rwa [Set.image_univ, e.surjective.range_eq] at h1
  rw [heq]
  exact hT (factorPullbackType hπ.surjective) S₀ hS₀ ⟨e.symm ∘ π, hπ₀⟩

/-- Universe-polymorphic uniform-cover entropy elimination for
`Dynamics.HasCompletelyInfiniteEntropy`: on any nontrivial compact metrizable uniform space $Y$,
any factor $(Y, S)$ of $(X, T)$ satisfies `coverEntropy S Set.univ = ⊤`. -/
theorem HasCompletelyInfiniteEntropy.coverEntropy_eq_top {Y : Type v} [UniformSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nontrivial Y]
    {T : X → X} (hT : HasCompletelyInfiniteEntropy T)
    {S : Y → Y} (hS : Continuous S) {π : X → Y} (hπ : IsTopologicalSemiconj π T S) :
    coverEntropy S Set.univ = ⊤ := by
  rw [← akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ S Set.univ)]
  exact hT.akmEntropy_eq_top hS hπ

/-- If $\pi : (X, T) \to (Y, S)$ is a topological semiconjugacy (factor map) and $(X, T)$ has
completely positive mean dimension, then so does $(Y, S)$. -/
theorem HasCompletelyPositiveMeanDim.of_factor {T : X → X} {S : Y → Y} {π : X → Y}
    (hT : HasCompletelyPositiveMeanDim T) (hπ : IsTopologicalSemiconj π T S) :
    HasCompletelyPositiveMeanDim S :=
  fun _ _ _ _ _ _ hR ⟨_, hψ⟩ ↦ hT.meanDim_pos hR (hψ.comp hπ)

/-- If $\pi : (X, T) \to (Y, S)$ is a topological semiconjugacy (factor map) and $(X, T)$ has
completely infinite topological entropy, then so does $(Y, S)$. -/
theorem HasCompletelyInfiniteEntropy.of_factor {T : X → X} {S : Y → Y} {π : X → Y}
    (hT : HasCompletelyInfiniteEntropy T) (hπ : IsTopologicalSemiconj π T S) :
    HasCompletelyInfiniteEntropy S :=
  fun _ _ _ _ _ _ hR ⟨_, hψ⟩ ↦ hT.akmEntropy_eq_top hR (hψ.comp hπ)

/-- Topological conjugacy invariance of `Dynamics.HasCompletelyPositiveMeanDim`. -/
theorem IsTopologicallyConjugate.hasCompletelyPositiveMeanDim_iff {T : X → X} {S : Y → Y}
    (hconj : IsTopologicallyConjugate T S) :
    HasCompletelyPositiveMeanDim T ↔ HasCompletelyPositiveMeanDim S := by
  obtain ⟨e, he⟩ := isTopologicallyConjugate_iff.mp hconj
  obtain ⟨e', he'⟩ := isTopologicallyConjugate_iff.mp hconj.symm
  exact ⟨fun h ↦ h.of_factor he.isTopologicalSemiconj,
    fun h ↦ h.of_factor he'.isTopologicalSemiconj⟩

/-- Topological conjugacy invariance of `Dynamics.HasCompletelyInfiniteEntropy`. -/
theorem IsTopologicallyConjugate.hasCompletelyInfiniteEntropy_iff {T : X → X} {S : Y → Y}
    (hconj : IsTopologicallyConjugate T S) :
    HasCompletelyInfiniteEntropy T ↔ HasCompletelyInfiniteEntropy S := by
  obtain ⟨e, he⟩ := isTopologicallyConjugate_iff.mp hconj
  obtain ⟨e', he'⟩ := isTopologicallyConjugate_iff.mp hconj.symm
  exact ⟨fun h ↦ h.of_factor he.isTopologicalSemiconj,
    fun h ↦ h.of_factor he'.isTopologicalSemiconj⟩

/-- If $T^k$ ($k \in \mathbb{N}$) has completely positive mean dimension, then so does $T$. -/
theorem HasCompletelyPositiveMeanDim.of_iterate {T : X → X} {k : ℕ}
    (hTk : HasCompletelyPositiveMeanDim (T^[k])) :
    HasCompletelyPositiveMeanDim T := by
  intro W _ _ _ _ S hS ⟨π, hπ⟩
  have hpos : 0 < meanDim (S^[k]) :=
    hTk W (S^[k]) (hS.iterate k) ⟨π, hπ.iterate k⟩
  rw [meanDim_iterate hS k] at hpos
  exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos

/-- If $T^k$ ($k \in \mathbb{N}$) has completely infinite topological entropy, then so does $T$. -/
theorem HasCompletelyInfiniteEntropy.of_iterate {T : X → X} {k : ℕ}
    (hTk : HasCompletelyInfiniteEntropy (T^[k])) :
    HasCompletelyInfiniteEntropy T := by
  intro W _ _ _ _ S hS ⟨π, hπ⟩
  let uW : UniformSpace W :=
    (TopologicalSpace.metrizableSpaceMetric W).toUniformSpace
  have htop_k : @coverEntropy W uW (S^[k]) Set.univ = ⊤ := by
    rw [← @akmEntropy_eq_coverEntropy W uW (S^[k]) Set.univ isCompact_univ
      (mapsTo_univ (S^[k]) Set.univ)]
    exact hTk W (S^[k]) (hS.iterate k) ⟨π, hπ.iterate k⟩
  rw [@akmEntropy_eq_coverEntropy W uW S Set.univ isCompact_univ (mapsTo_univ S Set.univ)]
  by_cases hk : 1 ≤ k
  · rw [@coverEntropy_iterate_of_compactSpace W uW _ S hS Set.univ k hk] at htop_k
    by_contra hne
    rcases eq_bot_or_bot_lt (@coverEntropy W uW S Set.univ) with hbot | hbot_lt
    · have hne_empty : (Set.univ : Set W).Nonempty :=
        Set.nonempty_iff_univ_nonempty.mp inferInstance
      have h0 : (0 : EReal) ≤ @coverEntropy W uW S Set.univ := by
        rw [← @akmEntropy_eq_coverEntropy W uW S Set.univ isCompact_univ (mapsTo_univ S Set.univ)]
        refine le_iSup₂_of_le ({Set.univ} : Set (Set W)) (isOpenCover_singleton_univ Set.univ) ?_
        rw [akmCoverEntropy_eq_sInf hne_empty (mapsTo_univ S Set.univ)
          (by rw [subcoverMincard_singleton_univ hne_empty]; exact WithTop.one_lt_top)]
        refine EReal.coe_nonneg.mpr (Real.sInf_nonneg ?_)
        rintro _ ⟨n, _, rfl⟩
        exact div_nonneg (akmLogSubcoverSeq_nonneg hne_empty (mapsTo_univ S Set.univ)
          (by rw [subcoverMincard_singleton_univ hne_empty]; exact WithTop.one_lt_top) n)
          (Nat.cast_nonneg n)
      rw [hbot] at h0
      exact not_lt_of_ge h0 EReal.bot_lt_zero
    · lift (@coverEntropy W uW S Set.univ) to ℝ using ⟨hne, hbot_lt.ne'⟩ with r
      have hk_coe : (k : EReal) = ((k : ℝ) : EReal) := (EReal.coe_natCast (n := k)).symm
      rw [hk_coe, ← EReal.coe_mul] at htop_k
      exact EReal.coe_ne_top _ htop_k
  · have hk0 : k = 0 := by omega
    subst hk0
    have hne_empty : (Set.univ : Set W).Nonempty := Set.nonempty_iff_univ_nonempty.mp inferInstance
    have htb : @TotallyBounded W uW Set.univ := isCompact_univ.totallyBounded
    rw [@coverEntropy_iterate_zero_of_totallyBounded W uW S Set.univ hne_empty htb] at htop_k
    exact False.elim (EReal.zero_ne_top htop_k)

/-- Canonical open conjecture asserting that for every compact metrizable space $X$ and
self-homeomorphism $T : X \simeq_t X$, every nontrivial factor of $(X, T)$ has infinite
topological entropy if and only if every nontrivial factor of $(X, T)$ has positive mean
dimension. -/
@[expose]
def FactorEntropyMeanDimConjecture : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    (T : X ≃ₜ X), HasCompletelyInfiniteEntropy (⇑T) ↔ HasCompletelyPositiveMeanDim (⇑T)

/-- Definitional formula for `Dynamics.FactorEntropyMeanDimConjecture`. -/
theorem factorEntropyMeanDimConjecture_def :
    FactorEntropyMeanDimConjecture =
      (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
        (T : X ≃ₜ X),
        HasCompletelyInfiniteEntropy (⇑T) ↔ HasCompletelyPositiveMeanDim (⇑T)) := by rfl

end FactorMapsAndPredicates

/-! ### Cube-face separation bound and path-connected full shifts -/

section CubeFaceAndFullShifts

universe u v

/-- **Cube-face separation lower bound for Gromov width dimension**: if $Y$ is a compact space with
compatible metric $\rho_Y$, $\varepsilon > 0$, and $f : [0, 1]^k \to Y$ is a continuous map such
that $\rho_Y(f(x), f(x')) \ge \varepsilon$ whenever $x_i = 1$ and $x'_i = 0$ for some coordinate
$i \in \mathrm{Fin}\,k$, then $\mathrm{widim}_\varepsilon(Y, \rho_Y) \ge k$. -/
theorem le_widimWith_of_cube_face_sep {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    {ρY : Y → Y → ℝ} (hρY : TopologicalSpace.IsCompatibleMetric ρY)
    {k : ℕ} {ε : ℝ}
    {f : (Fin k → unitInterval) → Y} (hf_cont : Continuous f)
    (hsep : ∀ (x x' : Fin k → unitInterval) (i : Fin k),
      (x i : ℝ) = 1 → (x' i : ℝ) = 0 → ε ≤ ρY (f x) (f x')) :
    (k : ℕ∞) ≤ widimWith ρY ε := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact bot_le
  · have : Nonempty Y := ⟨f fun _ ↦ 0⟩
    by_contra hlt
    push Not at hlt
    -- Step 1: Extract a finite open cover `U` of multiplicity `≤ k` and mesh `< ε`.
    let d : ℕ := k - 1
    have hkd : d + 1 = k := Nat.sub_add_cancel hk
    have hwd : widimWith ρY ε ≤ (d : ℕ∞) := by
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
      rw [← hm] at hlt ⊢
      exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
    obtain ⟨r, U, hUo, hUc, hUmult, hUmesh⟩ :=
      (widimWith_le_nat_iff_exists_isOpen_cover hρY).mp hwd
    let Δ := kkmSimplex (Fin (k + 1))
    have : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (k + 1)))
    let g : Δ → (Fin k → unitInterval) := fun w i ↦
      ⟨min 1 ((k : ℝ) * w.val i.succ),
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k)
          ((mem_kkmSimplex_iff.mp w.property).1 i.succ)),
        min_le_left _ _⟩
    have hg_cont : Continuous g := continuous_pi fun i ↦
      (continuous_const.min (continuous_const.mul
        ((continuous_apply i.succ).comp continuous_subtypeVal))).subtype_mk _
    -- Step 2: Assign each `U m` a simplex vertex `idx m` where `w (idx m) > 0` on `(f∘g) ⁻¹' U m`.
    have hface : ∀ m : Fin r, ∃ j : Fin (k + 1), ∀ w : Δ, f (g w) ∈ U m → 0 < w.val j := by
      intro m
      by_contra hno
      push Not at hno
      have hex0 : ∀ j : Fin (k + 1), ∃ w : Δ, f (g w) ∈ U m ∧ w.val j = 0 := fun j ↦ by
        obtain ⟨w, hwU, hwle⟩ := hno j
        exact ⟨w, hwU, le_antisymm hwle ((mem_kkmSimplex_iff.mp w.property).1 j)⟩
      obtain ⟨w₀, hw₀U, hw₀0⟩ := hex0 0
      have hsum_tail : ∑ i : Fin k, w₀.val i.succ = 1 := by
        have h1 := (mem_kkmSimplex_iff.mp w₀.property).2
        rw [Fin.sum_univ_succ, hw₀0, zero_add] at h1
        exact h1
      have hex_i : ∃ i : Fin k, 1 ≤ (k : ℝ) * w₀.val i.succ := by
        by_contra hall_lt
        push Not at hall_lt
        have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        have hsum_lt : ∑ i : Fin k, (k : ℝ) * w₀.val i.succ < ∑ _i : Fin k, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall_lt i
        rw [← Finset.mul_sum, hsum_tail, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_one] at hsum_lt
        exact lt_irrefl _ hsum_lt
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hgw₀ : (g w₀ i₀ : ℝ) = 1 := min_eq_left hi₀
      obtain ⟨w₁, hw₁U, hw₁0⟩ := hex0 i₀.succ
      have hgw₁ : (g w₁ i₀ : ℝ) = 0 := by
        change min 1 ((k : ℝ) * w₁.val i₀.succ) = 0
        rw [hw₁0, mul_zero]
        exact min_eq_right zero_le_one
      have hge : ε ≤ ρY (f (g w₀)) (f (g w₁)) := hsep (g w₀) (g w₁) i₀ hgw₀ hgw₁
      have hlt_mesh : ρY (f (g w₀)) (f (g w₁)) < ε := hUmesh m (f (g w₀)) hw₀U (f (g w₁)) hw₁U
      exact hlt_mesh.not_ge hge
    choose idx hidx using hface
    let V : Fin (k + 1) → Set Δ := fun j ↦ ⋃ (m : Fin r) (_ : idx m = j), (f ∘ g) ⁻¹' U m
    have hVo : ∀ j, IsOpen (V j) := fun j ↦
      isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ (hUo m).preimage (hf_cont.comp hg_cont)
    have hV_sub : ∀ j : Fin (k + 1), ∀ w ∈ V j, 0 < w.val j := fun j w hw ↦ by
      rcases mem_iUnion₂.mp hw with ⟨m, rfl, hwm⟩
      exact hidx m w hwm
    have hVc : (⋃ j, V j) = univ := eq_univ_of_forall fun w ↦ by
      obtain ⟨m, hwm⟩ := mem_iUnion.mp (hUc ▸ mem_univ (f (g w)))
      exact mem_iUnion.mpr ⟨idx m, mem_iUnion₂.mpr ⟨m, rfl, hwm⟩⟩
    have hVcard : ∀ w : Δ, {j : Fin (k + 1) | w ∈ V j}.ncard ≤ k := fun w ↦ by
      have hsub : {j : Fin (k + 1) | w ∈ V j} ⊆ idx '' {m : Fin r | f (g w) ∈ U m} := by
        intro j hj
        rcases mem_iUnion₂.mp hj with ⟨m, rfl, hwm⟩
        exact ⟨m, hwm, rfl⟩
      exact ((Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (toFinite _))).trans
        ((hUmult (f (g w))).trans_eq hkd)
    -- Step 3: Shrink `V` to a closed cover `C` of `Δ` and contradict `hVcard` via KKM.
    obtain ⟨W, -, -, hW_cov, -, hW_cl⟩ :=
      exists_pointFinite_open_closure_subset hVo (pointFinite_of_finite V) hVc
    have hW_ne : ∀ j : Fin (k + 1), (closure (W j)).Nonempty := fun j ↦ by
      let v : Δ := ⟨fun l ↦ if l = j then 1 else 0, by
        rw [mem_kkmSimplex_iff]
        refine ⟨fun l ↦ by by_cases hlj : l = j <;> simp [hlj], by simp⟩⟩
      obtain ⟨l, hvl⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ v)
      have hv_pos : 0 < v.val l := hV_sub l v (hW_cl l (subset_closure hvl))
      have hlj : l = j := by by_contra hne; simp [v, hne] at hv_pos
      subst hlj; exact ⟨v, subset_closure hvl⟩
    have hΔ_closed : IsClosed Δ := (isCompact_kkmSimplex (Fin (k + 1))).isClosed
    let C : Fin (k + 1) → Set (Fin (k + 1) → ℝ) := fun j ↦ (Subtype.val : Δ → _) '' closure (W j)
    have hC_closed : ∀ j, IsClosed (C j) := fun j ↦
      hΔ_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
    have hcov : ∀ w ∈ Δ, ∃ j, 0 < w j ∧ w ∈ C j := fun w hw ↦ by
      obtain ⟨j, hwj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ (⟨w, hw⟩ : Δ))
      exact ⟨j, hV_sub j ⟨w, hw⟩ (hW_cl j (subset_closure hwj)), ⟨w, hw⟩, subset_closure hwj, rfl⟩
    obtain ⟨w, hw, hall⟩ :=
      exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed (fun j ↦ (hW_ne j).image _) hcov
    have hwV : ∀ j : Fin (k + 1), (⟨w, hw⟩ : Δ) ∈ V j := fun j ↦ by
      rcases hall j with ⟨w', hw', heq⟩
      have hww' : w' = ⟨w, hw⟩ := Subtype.ext heq
      exact hW_cl j (hww' ▸ hw')
    have hcard := hVcard ⟨w, hw⟩
    rw [show {j : Fin (k + 1) | (⟨w, hw⟩ : Δ) ∈ V j} = univ from eq_univ_of_forall hwV,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega

private lemma exists_window_eq_bound_of_compact_pi {K : Type u} {Y : Type v}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [TopologicalSpace Y] {ρY : Y → Y → ℝ} (hρY : TopologicalSpace.IsCompatibleMetric ρY)
    {π : (ℤ → K) → Y} (hπ : Continuous π) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ u v : ℤ → K,
      (∀ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u i = v i) → ρY (π u) (π v) < ε := by
  obtain ⟨ρK, hρK⟩ := TopologicalSpace.exists_isCompatibleMetric K
  have hcont : Continuous (fun q : (ℤ → K) × (ℤ → K) ↦ ρY (π q.1) (π q.2)) :=
    hρY.continuous.comp ((hπ.comp continuous_fst).prodMk (hπ.comp continuous_snd))
  let C : Set ((ℤ → K) × (ℤ → K)) := {q | ε ≤ ρY (π q.1) (π q.2)}
  have hC_comp : IsCompact C := (isClosed_le continuous_const hcont).isCompact
  let O : ℕ → Set ((ℤ → K) × (ℤ → K)) := fun M ↦
    ⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), {q | 1 / ((M : ℝ) + 1) < ρK (q.1 k) (q.2 k)}
  have hO_open : ∀ M, IsOpen (O M) := fun _ ↦ isOpen_biUnion fun k _ ↦ by
    have hp : Continuous (fun q : (ℤ → K) × (ℤ → K) ↦ (q.1 k, q.2 k)) :=
      ((continuous_apply k).comp continuous_fst).prodMk ((continuous_apply k).comp continuous_snd)
    exact isOpen_lt continuous_const (hρK.continuous.comp hp)
  have hO_mono : Monotone O := fun M₁ M₂ hle q hq ↦ by
    rcases Set.mem_iUnion₂.mp hq with ⟨k, hk, hkq⟩; rw [Finset.mem_Icc] at hk
    have hm1_pos : (0 : ℝ) < (M₁ : ℝ) + 1 := by positivity
    have hm_le : (M₁ : ℝ) + 1 ≤ (M₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (one_div_le_one_div_of_le hm1_pos hm_le).trans_lt hkq⟩
  have hC_sub : C ⊆ ⋃ M : ℕ, O M := fun q hq ↦ by
    have hne : q.1 ≠ q.2 := fun heq ↦ by
      change ε ≤ ρY (π q.1) (π q.2) at hq
      rw [heq, hρY.dist_self] at hq
      linarith
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have hpos : 0 < ρK (q.1 k₀) (q.2 k₀) := hρK.dist_pos.mpr hk₀
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρK (q.1 k₀) (q.2 k₀))
    let M : ℕ := max k₀.natAbs N
    have hk_mem : k₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      have : k₀.natAbs ≤ M := le_max_left _ _
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hNM : (N : ℝ) < (M : ℝ) + 1 := by
      exact_mod_cast Nat.lt_succ_of_le (le_max_right k₀.natAbs N)
    rw [div_lt_iff₀ hpos] at hN
    have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    exact Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion₂.mpr ⟨k₀, hk_mem,
      (div_lt_iff₀ hM_pos).mpr (by nlinarith)⟩⟩
  obtain ⟨s, hs⟩ := hC_comp.elim_finite_subcover O hO_open hC_sub
  let M : ℕ := s.sup _root_.id
  refine ⟨M, fun u v heq ↦ ?_⟩
  by_contra hge
  have hmemC : (u, v) ∈ C := not_lt.mp hge
  obtain ⟨m, hms, hxm⟩ := Set.mem_iUnion₂.mp (hs hmemC)
  rcases Set.mem_iUnion₂.mp (hO_mono (Finset.le_sup (f := _root_.id) hms) hxm) with ⟨k, hk, hgt⟩
  change 1 / ((M : ℝ) + 1) < ρK (u k) (v k) at hgt
  rw [heq k hk, hρK.dist_self] at hgt
  have : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  linarith

private noncomputable def blockInterpSeq {K : Type u} (Γ : unitInterval → ℤ → K) (x₀ : K)
    (M k : ℕ) (t : Fin k → unitInterval) (n : ℤ) : K :=
  let L : ℕ := 2 * M + 1
  if hn : 0 ≤ n ∧ n.toNat < k * L then
    have hr : n.toNat / L < k := Nat.div_lt_of_lt_mul (by linarith [mul_comm k L])
    Γ (t ⟨n.toNat / L, hr⟩) (((n.toNat % L : ℕ) : ℤ) - (M : ℤ))
  else
    x₀

private lemma continuous_blockInterpSeq {K : Type u} [TopologicalSpace K]
    {Γ : unitInterval → ℤ → K} (hΓ : ∀ i : ℤ, Continuous fun s : unitInterval ↦ Γ s i)
    (x₀ : K) (M k : ℕ) :
    Continuous (blockInterpSeq Γ x₀ M k) := by
  refine continuous_pi fun n ↦ ?_
  dsimp only [blockInterpSeq]
  by_cases hn : 0 ≤ n ∧ n.toNat < k * (2 * M + 1)
  · have hr : n.toNat / (2 * M + 1) < k :=
      Nat.div_lt_of_lt_mul (by linarith [mul_comm k (2 * M + 1)])
    refine ((hΓ (((n.toNat % (2 * M + 1) : ℕ) : ℤ) - (M : ℤ))).comp
      (continuous_apply ⟨n.toNat / (2 * M + 1), hr⟩)).congr fun t ↦ ?_
    simp [hn]
  · exact (continuous_const (y := x₀)).congr fun t ↦ by simp [hn]

private lemma twoSidedShift_iterate_blockInterpSeq_eq {K : Type u} [TopologicalSpace K]
    (Γ : unitInterval → ℤ → K) (x₀ : K) (M k : ℕ) (t : Fin k → unitInterval)
    (r : Fin k) {i : ℤ} (hi : i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    (⇑(twoSidedShift K))^[r.val * (2 * M + 1) + M] (blockInterpSeq Γ x₀ M k t) i =
      Γ (t r) i := by
  rw [twoSidedShift_iterate_apply]
  rw [Finset.mem_Icc] at hi
  let L : ℕ := 2 * M + 1
  have hL : 0 < L := by dsimp [L]; omega
  let u : ℕ := (i + (M : ℤ)).toNat
  have hu_eq : (u : ℤ) = i + (M : ℤ) := Int.toNat_of_nonneg (by omega)
  have hu_lt : u < L := by dsimp [u, L]; omega
  let n : ℤ := i + ((r.val * L + M : ℕ) : ℤ)
  have hn_eq : n = ((r.val * L + u : ℕ) : ℤ) := by dsimp [n]; omega
  have hn_nonneg : 0 ≤ n := by rw [hn_eq]; exact Nat.cast_nonneg _
  have hn_toNat : n.toNat = r.val * L + u := by rw [hn_eq, Int.toNat_natCast]
  have hn_lt : n.toNat < k * L := by
    rw [hn_toNat]
    have : r.val + 1 ≤ k := r.isLt
    nlinarith
  have hn_cond : 0 ≤ n ∧ n.toNat < k * (2 * M + 1) := ⟨hn_nonneg, hn_lt⟩
  change blockInterpSeq Γ x₀ M k t n = Γ (t r) i
  dsimp only [blockInterpSeq]
  split_ifs
  have hdiv : n.toNat / (2 * M + 1) = r.val := by
    change n.toNat / L = r.val
    rw [hn_toNat, mul_comm r.val L, Nat.mul_add_div hL, Nat.div_eq_zero_iff.mpr (Or.inr hu_lt),
      add_zero]
  have hmod : n.toNat % (2 * M + 1) = u := by
    change n.toNat % L = u
    rw [hn_toNat, mul_comm r.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
  have hr_eq :
      (⟨n.toNat / (2 * M + 1),
        Nat.div_lt_of_lt_mul (by linarith [mul_comm k (2 * M + 1)])⟩ : Fin k) = r :=
    Fin.ext hdiv
  have hi_eq : ((n.toNat % (2 * M + 1) : ℕ) : ℤ) - (M : ℤ) = i := by
    rw [hmod, hu_eq]; ring
  rw [hr_eq, hi_eq]

private lemma dist_iterate_pi_blockInterpSeq_lt {K : Type u} {Y : Type v}
    [TopologicalSpace K] [TopologicalSpace Y]
    {ρY : Y → Y → ℝ} {S : Y → Y} {π : (ℤ → K) → Y}
    (hπ : IsTopologicalSemiconj π ⇑(twoSidedShift K) S)
    {ε : ℝ} {M : ℕ}
    (hM : ∀ u v : ℤ → K,
      (∀ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u i = v i) → ρY (π u) (π v) < ε)
    {Γ : unitInterval → ℤ → K} {x₀ : K} {k : ℕ} {t : Fin k → unitInterval}
    {r : Fin k} {s : unitInterval} {x : ℤ → K} {y : Y}
    (htr : t r = s) (hΓs : Γ s = x) (hπx : π x = y) :
    ρY (S^[r.val * (2 * M + 1) + M] (π (blockInterpSeq Γ x₀ M k t))) y < ε := by
  have hy_eq : y = π (Γ (t r)) := by rw [← hπx, ← hΓs, ← htr]
  rw [← hπ.semiconj.iterate_right (r.val * (2 * M + 1) + M) (blockInterpSeq Γ x₀ M k t), hy_eq]
  exact hM _ _ fun i hi ↦ twoSidedShift_iterate_blockInterpSeq_eq Γ x₀ M k t r hi

/-- **Lindenstrauss–Weiss / Li / Coornaert mean dimension theorem for path-connected full
shifts**: for any path-connected compact metrizable space $K$, every nontrivial compact metrizable
factor $(Y, S)$ of the two-sided full shift $(K^\mathbb{Z}, \sigma)$ has strictly positive Gromov
mean dimension $\mathrm{mdim}(Y, S) > 0$. -/
theorem meanDim_pos_of_factor_twoSidedShift {K : Type u} {Y : Type v}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [PathConnectedSpace K]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nontrivial Y]
    {S : Y → Y} (hS : Continuous S) {π : (ℤ → K) → Y}
    (hπ : IsTopologicalSemiconj π ⇑(twoSidedShift K) S) :
    0 < meanDim S := by
  -- Step 1: Choose distinct points `y₀ ≠ y₁`, window half-width `M`, and coordinatewise paths `Γ`.
  obtain ⟨ρY, hρY⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  obtain ⟨y₀, y₁, hy_ne⟩ := exists_pair_ne Y
  obtain ⟨x₀, hx₀⟩ := hπ.surjective y₀
  obtain ⟨x₁, hx₁⟩ := hπ.surjective y₁
  let δ₀ : ℝ := ρY y₀ y₁
  have hδ₀ : 0 < δ₀ := hρY.dist_pos.mpr hy_ne
  let ε : ℝ := δ₀ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M, hM⟩ := exists_window_eq_bound_of_compact_pi hρY hπ.continuous hε
  let L : ℕ := 2 * M + 1
  have hL_pos : 0 < L := by dsimp [L]; omega
  let γ : ∀ i : ℤ, Path (x₀ i) (x₁ i) := fun i ↦ PathConnectedSpace.somePath (x₀ i) (x₁ i)
  let Γ : unitInterval → ℤ → K := fun s i ↦ γ i s
  have hΓ_cont : ∀ i : ℤ, Continuous fun s : unitInterval ↦ Γ s i := fun i ↦ (γ i).continuous
  have hΓ0 : Γ 0 = x₀ := funext fun i ↦ (γ i).source
  have hΓ1 : Γ 1 = x₁ := funext fun i ↦ (γ i).target
  -- Step 2: Deduce `widimWith (dynDist S ρY (k * L)) ε ≥ k` via cube-face separation.
  have hwidim : ∀ k : ℕ, 0 < k → (k : ℕ∞) ≤ widimWith (dynDist S ρY (k * L)) ε := by
    intro k hk
    let f : (Fin k → unitInterval) → Y := π ∘ blockInterpSeq Γ (x₀ 0) M k
    have hf_cont : Continuous f := hπ.continuous.comp (continuous_blockInterpSeq hΓ_cont (x₀ 0) M k)
    refine le_widimWith_of_cube_face_sep (hρY.dynDist hS (Nat.mul_pos hk hL_pos)) hf_cont ?_
    intro t t' r htr htr'
    let q : ℕ := r.val * L + M
    have hq_lt : q < k * L := by
      have : r.val + 1 ≤ k := r.isLt
      dsimp [q, L]; nlinarith
    have h1 : ρY (S^[q] (f t)) y₁ < ε :=
      dist_iterate_pi_blockInterpSeq_lt hπ hM (Subtype.ext htr) hΓ1 hx₁
    have h0 : ρY (S^[q] (f t')) y₀ < ε :=
      dist_iterate_pi_blockInterpSeq_lt hπ hM (Subtype.ext htr') hΓ0 hx₀
    have htri1 := hρY.dist_triangle y₀ (S^[q] (f t')) (S^[q] (f t))
    have htri2 := hρY.dist_triangle y₀ (S^[q] (f t)) y₁
    rw [hρY.dist_comm y₀ (S^[q] (f t'))] at htri1
    have hsep_q : ε ≤ ρY (S^[q] (f t)) (S^[q] (f t')) := by
      rw [hρY.dist_comm (S^[q] (f t)) (S^[q] (f t'))]
      dsimp [ε, δ₀] at h0 h1 ⊢
      linarith
    exact hsep_q.trans (le_dynDist_of_lt S ρY hq_lt (f t) (f t'))
  -- Step 3: Pass to the subsequence `k * L` to obtain `1 / L ≤ meanWidimWith S ρY ε ≤ meanDim S`.
  have hb_top : Tendsto (fun k : ℕ ↦ k * L) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N, fun k hk ↦ by nlinarith⟩
  have hle_mean : (1 : ℝ≥0∞) / (L : ℝ≥0∞) ≤ meanWidimWith S ρY ε := by
    refine le_meanWidimWith_of_subseq hρY hS hε hb_top ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hcast : ((k : ℝ≥0∞) / ((k * L : ℕ) : ℝ≥0∞)) = (1 : ℝ≥0∞) / (L : ℝ≥0∞) := by
      have h1 :
          ((k : ℝ≥0∞) * 1) / ((k : ℝ≥0∞) * (L : ℝ≥0∞)) = (1 : ℝ≥0∞) / (L : ℝ≥0∞) :=
        ENNReal.mul_div_mul_left (1 : ℝ≥0∞) (L : ℝ≥0∞) (Nat.cast_ne_zero.mpr hk.ne')
          (ENNReal.natCast_ne_top k)
      simpa [Nat.cast_mul] using h1
    rw [← hcast]
    exact ENNReal.div_le_div_right (by simpa using ENat.toENNReal_mono (hwidim k hk)) _
  have hpos_inv : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (L : ℝ≥0∞) :=
    ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top L)
  exact hpos_inv.trans_le (hle_mean.trans (le_meanDim_of_isCompatibleMetric hρY hε))

private lemma exists_mem_cubeSet_eq_of_face_bounds {k : ℕ}
    {H : (Fin k → ℝ) → (Fin k → ℝ)} (hH : Continuous H) (v : Fin k → ℝ)
    (hlo : ∀ x ∈ cubeSet 1 k, ∀ r : Fin k, x r = 0 → H x r ≤ v r)
    (hhi : ∀ x ∈ cubeSet 1 k, ∀ r : Fin k, x r = 1 → v r ≤ H x r) :
    ∃ x ∈ cubeSet 1 k, H x = v := by
  let d : Fin k → (Fin k → ℝ) → ℝ := fun r x ↦ H x r - v r
  have hd_cont : ∀ r, Continuous (d r) := fun r ↦
    ((continuous_apply r).comp hH).sub continuous_const
  let T : (Fin k → ℝ) → (Fin k → ℝ) := fun x r ↦ min 1 (max 0 (x r - d r x))
  have hT_cont : Continuous T := continuous_pi fun r ↦
    continuous_const.min (continuous_const.max ((continuous_apply r).sub (hd_cont r)))
  have hT_maps : MapsTo T (cubeSet 1 k) (cubeSet 1 k) := fun x _ r ↦
    ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
  let f : C(cubeSet 1 k, cubeSet 1 k) :=
    ⟨hT_maps.restrict T (cubeSet 1 k) (cubeSet 1 k),
      (hT_cont.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨⟨x, hx_cube⟩, hfx⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_cubeSet 1 k) (convex_cubeSet 1 k) (cubeSet_nonempty zero_le_one k) f
  have hx_fix : ∀ r : Fin k, min 1 (max 0 (x r - d r x)) = x r := fun r ↦
    congr_fun (congr_arg Subtype.val hfx) r
  refine ⟨x, hx_cube, funext fun r ↦ sub_eq_zero.mp ?_⟩
  change d r x = 0
  rcases lt_trichotomy (d r x) 0 with hlt | heq | hgt
  · have hmax : max 0 (x r - d r x) = x r - d r x :=
      max_eq_right (by linarith [(hx_cube r).1])
    have hfixr := hx_fix r
    rw [hmax] at hfixr
    have hx_eq_one : x r = 1 := by
      rcases le_total 1 (x r - d r x) with h1le | hle1
      · rw [min_eq_left h1le] at hfixr; exact hfixr.symm
      · rw [min_eq_right hle1] at hfixr; linarith
    have hge := hhi x hx_cube r hx_eq_one
    dsimp [d] at hlt; linarith
  · exact heq
  · have hmin : min 1 (max 0 (x r - d r x)) = max 0 (x r - d r x) :=
      min_eq_right (max_le zero_le_one (by linarith [(hx_cube r).2]))
    have hfixr := hx_fix r
    rw [hmin] at hfixr
    have hx_eq_zero : x r = 0 := by
      rcases le_total 0 (x r - d r x) with h0le | hle0
      · rw [max_eq_right h0le] at hfixr; linarith
      · rw [max_eq_left hle0] at hfixr; exact hfixr.symm
    have hle := hlo x hx_cube r hx_eq_zero
    dsimp [d] at hgt; linarith

private lemma exists_orbit_dist_eq_of_factor_twoSidedShift {K : Type u} {Y : Type v}
    [TopologicalSpace K] [TopologicalSpace Y]
    {ρY : Y → Y → ℝ} (hρY : TopologicalSpace.IsCompatibleMetric ρY)
    {S : Y → Y} (hS : Continuous S) {π : (ℤ → K) → Y}
    (hπ : IsTopologicalSemiconj π ⇑(twoSidedShift K) S)
    {y₀ y₁ : Y} {x₀ x₁ : ℤ → K} (hx₀ : π x₀ = y₀) (hx₁ : π x₁ = y₁)
    {M : ℕ}
    (hM : ∀ u v : ℤ → K,
      (∀ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), u i = v i) → ρY (π u) (π v) < ρY y₀ y₁ / 4)
    {Γ : unitInterval → ℤ → K} (hΓ_cont : ∀ i : ℤ, Continuous fun s : unitInterval ↦ Γ s i)
    (hΓ0 : Γ 0 = x₀) (hΓ1 : Γ 1 = x₁)
    (k : ℕ) (v : Fin k → ℝ)
    (hv : ∀ r : Fin k, v r ∈ Set.Icc (ρY y₀ y₁ / 4) (3 * (ρY y₀ y₁ / 4))) :
    ∃ y : Y, ∀ r : Fin k, ρY (S^[r.val * (2 * M + 1) + M] y) y₀ = v r := by
  let ε : ℝ := ρY y₀ y₁ / 4
  let L : ℕ := 2 * M + 1
  let clampIcc : ℝ → unitInterval := fun a ↦
    ⟨min 1 (max 0 a), le_min zero_le_one (le_max_left 0 a), min_le_left 1 _⟩
  have hclamp_cont : Continuous clampIcc :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
  have hclamp_zero : clampIcc 0 = 0 := by ext; simp [clampIcc]
  have hclamp_one : clampIcc 1 = 1 := by ext; simp [clampIcc]
  let f : (Fin k → unitInterval) → Y := π ∘ blockInterpSeq Γ (x₀ 0) M k
  have hf_cont : Continuous f := hπ.continuous.comp (continuous_blockInterpSeq hΓ_cont (x₀ 0) M k)
  let Ψ : Y → (Fin k → ℝ) := fun y r ↦ ρY (S^[r.val * L + M] y) y₀
  have hΨ_cont : Continuous Ψ := continuous_pi fun r ↦
    hρY.continuous.comp ((hS.iterate (r.val * L + M)).prodMk continuous_const)
  let H : (Fin k → ℝ) → (Fin k → ℝ) := fun x ↦ Ψ (f (fun r ↦ clampIcc (x r)))
  have hH_cont : Continuous H :=
    hΨ_cont.comp (hf_cont.comp (continuous_pi fun r ↦ hclamp_cont.comp (continuous_apply r)))
  obtain ⟨x, _, hx_eq⟩ := exists_mem_cubeSet_eq_of_face_bounds hH_cont v
    (fun x _ r hxr0 ↦ by
      let t : Fin k → unitInterval := fun j ↦ clampIcc (x j)
      have h0 : ρY (S^[r.val * L + M] (f t)) y₀ < ε :=
        dist_iterate_pi_blockInterpSeq_lt hπ hM (by dsimp [t]; rw [hxr0, hclamp_zero]) hΓ0 hx₀
      exact h0.le.trans (hv r).1)
    (fun x _ r hxr1 ↦ by
      let t : Fin k → unitInterval := fun j ↦ clampIcc (x j)
      let q : ℕ := r.val * L + M
      have h1 : ρY (S^[q] (f t)) y₁ < ε :=
        dist_iterate_pi_blockInterpSeq_lt hπ hM (by dsimp [t]; rw [hxr1, hclamp_one]) hΓ1 hx₁
      have htri := hρY.dist_triangle y₀ (S^[q] (f t)) y₁
      rw [hρY.dist_comm y₀ (S^[q] (f t))] at htri
      have h3 : 3 * ε ≤ ρY (S^[q] (f t)) y₀ := by dsimp [ε] at h1 htri ⊢; linarith
      exact (hv r).2.trans h3)
  exact ⟨f (fun r ↦ clampIcc (x r)), fun r ↦ congr_fun hx_eq r⟩

/-- **Infinite open-cover topological entropy of nontrivial factors of path-connected full
shifts**: for any path-connected compact metrizable space $K$, every nontrivial metrizable factor
$(Y, S)$ of $(K^\mathbb{Z}, \sigma)$ satisfies $h_{\mathrm{AKM}}(S, Y) = \infty$. -/
theorem akmEntropy_eq_top_of_factor_twoSidedShift {K : Type u} {Y : Type v}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [PathConnectedSpace K]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nontrivial Y]
    {S : Y → Y} (hS : Continuous S) {π : (ℤ → K) → Y}
    (hπ : IsTopologicalSemiconj π ⇑(twoSidedShift K) S) :
    akmEntropy S Set.univ = ⊤ := by
  -- Step 1: Choose distinct points `y₀ ≠ y₁`, window half-width `M`, and coordinatewise paths `Γ`.
  obtain ⟨ρY, hρY⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  obtain ⟨y₀, y₁, hy_ne⟩ := exists_pair_ne Y
  obtain ⟨x₀, hx₀⟩ := hπ.surjective y₀
  obtain ⟨x₁, hx₁⟩ := hπ.surjective y₁
  let δ₀ : ℝ := ρY y₀ y₁
  have hδ₀ : 0 < δ₀ := hρY.dist_pos.mpr hy_ne
  let ε : ℝ := δ₀ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M, hM⟩ := exists_window_eq_bound_of_compact_pi hρY hπ.continuous hε
  let L : ℕ := 2 * M + 1
  have hL_pos : 0 < L := by dsimp [L]; omega
  let γ : ∀ i : ℤ, Path (x₀ i) (x₁ i) := fun i ↦ PathConnectedSpace.somePath (x₀ i) (x₁ i)
  let Γ : unitInterval → ℤ → K := fun s i ↦ γ i s
  have hΓ_cont : ∀ i : ℤ, Continuous fun s : unitInterval ↦ Γ s i := fun i ↦ (γ i).continuous
  have hΓ0 : Γ 0 = x₀ := funext fun i ↦ (γ i).source
  have hΓ1 : Γ 1 = x₁ := funext fun i ↦ (γ i).target
  have hsurj_cube : ∀ (k : ℕ) (v : Fin k → ℝ),
      (∀ r : Fin k, v r ∈ Set.Icc ε (3 * ε)) →
      ∃ y : Y, ∀ r : Fin k, ρY (S^[r.val * L + M] y) y₀ = v r :=
    exists_orbit_dist_eq_of_factor_twoSidedShift hρY hS hπ hx₀ hx₁ hM hΓ_cont hΓ0 hΓ1
  -- Step 2: Lower bound `L * akmEntropy S univ ≥ log m` for `m ≥ 1` via `m^k` separated points.
  have hbound : ∀ m : ℕ, 1 ≤ m →
      ENNReal.log (m : ℝ≥0∞) ≤ (L : EReal) * akmEntropy S Set.univ := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let η : ℝ := ε / (m : ℝ)
    have hη : 0 < η := div_pos hε hm_pos
    let C : Set (Set Y) := Set.range fun z : Y ↦ {y : Y | ρY y z < η}
    have hC_open : IsOpenCover Set.univ C := by
      refine ⟨?_, fun y _ ↦ Set.mem_sUnion.mpr ⟨{w : Y | ρY w y < η}, ⟨y, rfl⟩, ?_⟩⟩
      · rintro A ⟨z, rfl⟩
        exact isOpen_lt (hρY.continuous.comp (continuous_id.prodMk continuous_const))
          continuous_const
      · change ρY y y < η; rw [hρY.dist_self]; exact hη
    have hcard_k : ∀ k : ℕ,
        ((m : ℝ≥0∞) ^ k) ≤ (subcoverMincard Set.univ (dynSetCover S C (L * k))).toENNReal := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hne_univ : (Set.univ : Set Y).Nonempty :=
          Set.nonempty_iff_univ_nonempty.mp inferInstance
        simp [dynSetCover_zero, subcoverMincard_singleton_univ hne_univ]
      · have hmk : ((m ^ k : ℕ) : ℕ∞) ≤ subcoverMincard Set.univ (dynSetCover S C (L * k)) := by
          rcases eq_top_or_lt_top (subcoverMincard Set.univ (dynSetCover S C (L * k))) with
            htop | hfin
          · rw [htop]; exact le_top
          · obtain ⟨G, hGC, hGcov, hGcard⟩ :=
              (subcoverMincard_finite_iff Set.univ (dynSetCover S C (L * k))).mp hfin
            let gridVal : Fin m → ℝ := fun j ↦ ε + ((j.val : ℝ) / (m : ℝ)) * (2 * ε)
            have hgrid_mem : ∀ j : Fin m, gridVal j ∈ Set.Icc ε (3 * ε) := fun j ↦ by
              have hj_le : (j.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr j.isLt.le
              have hdiv_nonneg : 0 ≤ (j.val : ℝ) / (m : ℝ) :=
                  div_nonneg (Nat.cast_nonneg _) hm_pos.le
              have hdiv_le_one : (j.val : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hj_le
              dsimp [gridVal]; constructor <;> nlinarith
            choose y_of hy_of using fun w : (Fin k → Fin m) ↦
              hsurj_cube k (fun r ↦ gridVal (w r)) (fun r ↦ hgrid_mem (w r))
            obtain ⟨n0, hn0⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hL_pos hk).ne'
            have hmemG : ∀ w : Fin k → Fin m, ∃ E ∈ G, y_of w ∈ E := fun w ↦ by
              obtain ⟨E, hEG, hwE⟩ := Set.mem_iUnion₂.mp (hGcov (Set.mem_univ (y_of w)))
              exact ⟨E, hEG, hwE⟩
            choose E_of hE_mem hy_in_E using hmemG
            let φ : (Fin k → Fin m) → G := fun w ↦ ⟨E_of w, hE_mem w⟩
            have hφ_inj : Injective φ := fun w₁ w₂ hφeq ↦ by
              by_contra hne
              obtain ⟨r, hwr⟩ := Function.ne_iff.mp hne
              have hE_in_dyn : E_of w₁ ∈ dynSetCover S C (n0 + 1) := by
                simpa [hn0] using hGC (hE_mem w₁)
              obtain ⟨A, hAC, hE_eq⟩ := mem_dynSetCover_succ_iff.mp hE_in_dyn
              let q : ℕ := r.val * L + M
              have hq_lt : q < n0 + 1 := by
                have : r.val + 1 ≤ k := r.isLt
                have h1 : q < L * k := by dsimp [q, L]; nlinarith
                omega
              let qFin : Fin (n0 + 1) := ⟨q, hq_lt⟩
              have h1_in : S^[q] (y_of w₁) ∈ A qFin := by
                have h := hy_in_E w₁
                rw [hE_eq] at h
                exact Set.mem_iInter.mp h qFin
              have h2_in : S^[q] (y_of w₂) ∈ A qFin := by
                have h := hy_in_E w₂
                have hE12 : E_of w₂ = E_of w₁ := congrArg Subtype.val hφeq.symm
                rw [hE12, hE_eq] at h
                exact Set.mem_iInter.mp h qFin
              obtain ⟨z, hzA⟩ := hAC qFin
              rw [← hzA] at h1_in h2_in
              change ρY (S^[q] (y_of w₁)) z < η at h1_in
              change ρY (S^[q] (y_of w₂)) z < η at h2_in
              have hdist_lt : ρY (S^[q] (y_of w₁)) (S^[q] (y_of w₂)) < 2 * η := by
                have htri := hρY.dist_triangle (S^[q] (y_of w₁)) z (S^[q] (y_of w₂))
                rw [hρY.dist_comm z (S^[q] (y_of w₂))] at htri
                linarith
              have htri0 := hρY.dist_triangle (S^[q] (y_of w₁)) (S^[q] (y_of w₂)) y₀
              have htri0' := hρY.dist_triangle (S^[q] (y_of w₂)) (S^[q] (y_of w₁)) y₀
              rw [hρY.dist_comm (S^[q] (y_of w₂)) (S^[q] (y_of w₁))] at htri0'
              have hval1 := hy_of w₁ r
              have hval2 := hy_of w₂ r
              have hne_val : (w₁ r).val ≠ (w₂ r).val := Fin.val_ne_of_ne hwr
              have hdiff_ge : (1 : ℝ) ≤ |((w₁ r).val : ℝ) - ((w₂ r).val : ℝ)| := by
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have hle : (w₁ r).val + 1 ≤ (w₂ r).val := hlt
                  have hleR : ((w₁ r).val : ℝ) + 1 ≤ ((w₂ r).val : ℝ) := by exact_mod_cast hle
                  exact le_abs.mpr (Or.inr (by linarith))
                · have hle : (w₂ r).val + 1 ≤ (w₁ r).val := hgt
                  have hleR : ((w₂ r).val : ℝ) + 1 ≤ ((w₁ r).val : ℝ) := by exact_mod_cast hle
                  exact le_abs.mpr (Or.inl (by linarith))
              have h2η_pos : 0 < 2 * η := by positivity
              have hgrid_sep : 2 * η ≤ |gridVal (w₁ r) - gridVal (w₂ r)| := by
                have heq_sub : gridVal (w₁ r) - gridVal (w₂ r) =
                    (((w₁ r).val : ℝ) - ((w₂ r).val : ℝ)) * (2 * η) := by
                  dsimp [gridVal, η]; ring
                rw [heq_sub, abs_mul, abs_of_pos h2η_pos]
                nlinarith
              have habs_le : |gridVal (w₁ r) - gridVal (w₂ r)| ≤
                  ρY (S^[q] (y_of w₁)) (S^[q] (y_of w₂)) := by
                rw [← hval1, ← hval2, abs_sub_le_iff]
                exact ⟨by linarith, by linarith⟩
              linarith
            have hcard_le : Fintype.card (Fin k → Fin m) ≤ Fintype.card G :=
              Fintype.card_le_of_injective φ hφ_inj
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hcard_le
            rw [← hGcard]
            exact WithTop.coe_le_coe.mpr hcard_le
        simpa [ENat.toENNReal_coe] using ENat.toENNReal_mono hmk
    have cv_mono : Monotone fun n ↦ (subcoverMincard Set.univ (dynSetCover S C n)).toENNReal :=
      fun _ _ hnm ↦ ENat.toENNReal_mono (subcoverMincard_dynSetCover_monotone S Set.univ C hnm)
    have hcomp :
        expGrowthSup (fun k ↦ (subcoverMincard Set.univ (dynSetCover S C (L * k))).toENNReal) =
          (L : EReal) * akmCoverEntropy S Set.univ C :=
      cv_mono.expGrowthSup_comp_mul hL_pos.ne'
    have hle_C : ENNReal.log (m : ℝ≥0∞) ≤ (L : EReal) * akmCoverEntropy S Set.univ C := by
      rw [← hcomp, ← expGrowthSup_pow]
      exact expGrowthSup_monotone hcard_k
    refine hle_C.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg' L))
    exact le_iSup₂ (f := fun (U : Set (Set Y)) (_ : IsOpenCover Set.univ U) ↦
      akmCoverEntropy S Set.univ U) C hC_open
  -- Step 3: Conclude `akmEntropy S Set.univ = ⊤` by letting `m → ∞`.
  by_contra hne
  have h1 := hbound 2 (by omega)
  have hlog2_pos : (0 : EReal) < ENNReal.log (2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.log_ofReal_of_pos zero_lt_two]
    exact EReal.coe_pos.mpr (Real.log_pos one_lt_two)
  have hbot_lt : ⊥ < akmEntropy S Set.univ := by
    by_contra hle_bot
    have hbot : akmEntropy S Set.univ = ⊥ := eq_bot_iff.mpr (not_lt.mp hle_bot)
    have hL_pos_ereal : (0 : EReal) < (L : EReal) := by exact_mod_cast hL_pos
    rw [hbot, EReal.mul_bot_of_pos hL_pos_ereal] at h1
    exact not_lt_of_ge h1 (EReal.bot_lt_zero.trans hlog2_pos)
  lift (akmEntropy S Set.univ) to ℝ using ⟨hne, hbot_lt.ne'⟩ with r
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((L : ℝ) * max r 0))
  let m : ℕ := max N 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hle_m := hbound m hm1
  have hL_coe : (L : EReal) = ((L : ℝ) : EReal) := (EReal.coe_natCast (n := L)).symm
  rw [← ENNReal.ofReal_natCast m, ENNReal.log_ofReal_of_pos hm_pos, hL_coe,
    ← EReal.coe_mul] at hle_m
  have hlog_le : Real.log (m : ℝ) ≤ (L : ℝ) * r := EReal.coe_le_coe_iff.mp hle_m
  have hlog_le' : Real.log (m : ℝ) ≤ (L : ℝ) * max r 0 :=
    hlog_le.trans (mul_le_mul_of_nonneg_left (le_max_left r 0) (Nat.cast_nonneg L))
  have hm_le_exp : (m : ℝ) ≤ Real.exp ((L : ℝ) * max r 0) :=
    (Real.log_le_iff_le_exp hm_pos).mp hlog_le'
  have hN_le_m : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left N 2)
  linarith

/-- **Infinite Bowen–Dinaburg uniform cover entropy of nontrivial factors of path-connected full
shifts**: for any path-connected compact metrizable space $K$ and any nontrivial compact metrizable
uniform space $Y$, every factor $(Y, S)$ of $(K^\mathbb{Z}, \sigma)$ satisfies
$h_{\mathrm{top}}(S, Y) = \infty$. -/
theorem coverEntropy_eq_top_of_factor_twoSidedShift {K : Type u} {Y : Type v}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [PathConnectedSpace K]
    [UniformSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nontrivial Y]
    {S : Y → Y} (hS : Continuous S) {π : (ℤ → K) → Y}
    (hπ : IsTopologicalSemiconj π ⇑(twoSidedShift K) S) :
    coverEntropy S Set.univ = ⊤ := by
  rw [← akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ S Set.univ)]
  exact akmEntropy_eq_top_of_factor_twoSidedShift hS hπ

/-- For any path-connected compact metrizable space $K$, the two-sided full shift
$(K^\mathbb{Z}, \sigma)$ has completely positive mean dimension. -/
theorem hasCompletelyPositiveMeanDim_twoSidedShift (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [PathConnectedSpace K] :
    HasCompletelyPositiveMeanDim ⇑(twoSidedShift K) :=
  fun _ _ _ _ _ _ hS ⟨_, hπ⟩ ↦ meanDim_pos_of_factor_twoSidedShift hS hπ

/-- For any path-connected compact metrizable space $K$, the two-sided full shift
$(K^\mathbb{Z}, \sigma)$ has completely infinite topological entropy. -/
theorem hasCompletelyInfiniteEntropy_twoSidedShift (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [PathConnectedSpace K] :
    HasCompletelyInfiniteEntropy ⇑(twoSidedShift K) :=
  fun _ _ _ _ _ _ hS ⟨_, hπ⟩ ↦ akmEntropy_eq_top_of_factor_twoSidedShift hS hπ

/-- Unconditional verification of the factor entropy–mean dimension equivalence for the two-sided
full shift $(K^\mathbb{Z}, \sigma)$ over any path-connected compact metrizable alphabet $K$. -/
theorem hasCompletelyInfiniteEntropy_iff_hasCompletelyPositiveMeanDim_twoSidedShift (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [PathConnectedSpace K] :
    HasCompletelyInfiniteEntropy ⇑(twoSidedShift K) ↔
      HasCompletelyPositiveMeanDim ⇑(twoSidedShift K) :=
  ⟨fun _ ↦ hasCompletelyPositiveMeanDim_twoSidedShift K,
    fun _ ↦ hasCompletelyInfiniteEntropy_twoSidedShift K⟩

/-- Nontriviality witnesses for `Dynamics.HasCompletelyPositiveMeanDim` and
`Dynamics.HasCompletelyInfiniteEntropy`: the Hilbert cube full shift `twoSidedShift unitInterval`
satisfies both predicates, while the identity map on `Bool` satisfies neither. -/
theorem exists_hasCompletelyPositiveMeanDim_and_not :
    HasCompletelyPositiveMeanDim ⇑(twoSidedShift unitInterval) ∧
      HasCompletelyInfiniteEntropy ⇑(twoSidedShift unitInterval) ∧
      ¬ HasCompletelyPositiveMeanDim (_root_.id : Bool → Bool) ∧
      ¬ HasCompletelyInfiniteEntropy (_root_.id : Bool → Bool) := by
  have : PathConnectedSpace unitInterval :=
    ⟨inferInstance, fun x y ↦ ⟨⟨⟨fun t ↦
      ⟨(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (y : ℝ),
        by nlinarith [t.property.1, t.property.2, x.property.1, y.property.1],
        by nlinarith [t.property.1, t.property.2, x.property.2, y.property.2]⟩,
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)).subtype_mk _⟩,
      by ext; simp, by ext; simp⟩⟩⟩
  refine ⟨hasCompletelyPositiveMeanDim_twoSidedShift unitInterval,
    hasCompletelyInfiniteEntropy_twoSidedShift unitInterval, ?_, ?_⟩
  · intro hpos
    have hgt : 0 < meanDim (_root_.id : Bool → Bool) :=
      hpos.meanDim_pos continuous_id (IsTopologicalSemiconj.id _)
    have hzero : meanDim (_root_.id : Bool → Bool) = 0 :=
      meanDim_eq_zero_of_coveringDim_lt_top
        (by rw [coveringDim_eq_zero_of_finite_of_t1Space Bool]; decide)
    rw [hzero] at hgt
    exact lt_irrefl 0 hgt
  · intro hinf
    have htop : akmEntropy (_root_.id : Bool → Bool) Set.univ = ⊤ :=
      hinf.akmEntropy_eq_top continuous_id (IsTopologicalSemiconj.id _)
    let uB : UniformSpace Bool := (TopologicalSpace.metrizableSpaceMetric Bool).toUniformSpace
    have hzero : akmEntropy (_root_.id : Bool → Bool) Set.univ = 0 := by
      rw [@akmEntropy_eq_coverEntropy Bool uB _root_.id Set.univ isCompact_univ
        (mapsTo_univ _ Set.univ)]
      exact @coverEntropy_of_finite Bool uB _root_.id Set.univ Set.univ_nonempty Set.finite_univ
    rw [hzero] at htop
    exact EReal.zero_ne_top htop

end CubeFaceAndFullShifts

end Dynamics
