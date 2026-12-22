/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.Inessential
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import PaperLib.Analysis.Fredholm.Incomparability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Perturbation Classes and Fredholm Groups

This module formalizes perturbation classes and Banach perturbation classes of bounded linear
operators on a Banach space `E` over `𝕜` (`[RCLike 𝕜]`), together with their associated Fredholm
groups `GL_P(E) = GL(E) ∩ (I + P)` equipped with their open-subset topology, smooth Banach
manifold structure, and Banach-Lie group structure.

1. **Perturbation classes** (`ContinuousLinearMap.PerturbationClass`): subspaces of `E →L[𝕜] E`
   containing all bounded finite-rank operators, forming a two-sided ideal in `E →L[𝕜] E`, and
   preserving Fredholm operators under addition (`Φ(E) + P = Φ(E)`).
2. **Normed and Banach perturbation classes** (`ContinuousLinearMap.NormedPerturbationClass`,
   `ContinuousLinearMap.BanachPerturbationClass`): perturbation classes equipped with a norm making
   the inclusion into `E →L[𝕜] E` continuous and bilateral ideal multiplication bounded; for a
   Banach perturbation class (complete algebra norm with continuous inclusion into `E →L[𝕜] E`),
   bilateral continuity follows automatically from the Closed Graph Theorem and the Uniform
   Boundedness Principle (`BanachPerturbationClass.toNormedPerturbationClass`).
3. **Fredholm groups** (`ContinuousLinearMap.NormedPerturbationClass.FredholmGroup`): the normal
   subgroup `GL_P(E) = {T ∈ (E →L[𝕜] E)ˣ | T - 1 ∈ P}` topologized by requiring the offset map
   `T ↦ T - 1` onto the open set `O_P = {K ∈ P | IsUnit (1 + K)}` to be a homeomorphism. This
   makes `GL_P(E)` a smooth Banach manifold modeled on `P.Carrier`, and for a Banach perturbation
   class, a Banach-Lie group (established via the `L¹`-unitization `WithLp 1 (Unitization 𝕜 P)`).
4. **Canonical examples**: finite-rank operators (`finiteRankPerturbationClass`), compact
   operators (`compactBanachPerturbationClass`), Schatten classes `P_q(E)` for `1 ≤ q < ∞` on a
   Hilbert space (`schattenBanachPerturbationClass`), strictly singular operators
   (`strictlySingularBanachPerturbationClass`), and inessential operators
   (`inessentialBanachPerturbationClass`).

## Main declarations

* `ContinuousLinearMap.PerturbationClass`, `ContinuousLinearMap.PerturbationClass.fredholm_add_eq`
* `ContinuousLinearMap.NormedPerturbationClass`,
  `ContinuousLinearMap.NormedPerturbationClass.Carrier`,
  `ContinuousLinearMap.NormedPerturbationClass.inclL`,
  `ContinuousLinearMap.NormedPerturbationClass.compLeftL`,
  `ContinuousLinearMap.NormedPerturbationClass.compRightL`,
  `ContinuousLinearMap.NormedPerturbationClass.sandwichL`
* `ContinuousLinearMap.BanachPerturbationClass`,
  `ContinuousLinearMap.BanachPerturbationClass.toNormedPerturbationClass`
* `ContinuousLinearMap.NormedPerturbationClass.FredholmGroup`,
  `ContinuousLinearMap.NormedPerturbationClass.FredholmGroup.toOffset`,
  `ContinuousLinearMap.NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset`,
  `ContinuousLinearMap.NormedPerturbationClass.FredholmGroup.toOffsetHomeomorph`,
  `ContinuousLinearMap.BanachPerturbationClass.instLieGroupFredholmGroup`
* `ContinuousLinearMap.finiteRankPerturbationClass`,
  `ContinuousLinearMap.finiteRankNormedPerturbationClass`,
  `ContinuousLinearMap.compactBanachPerturbationClass`,
  `ContinuousLinearMap.schattenBanachPerturbationClass`,
  `ContinuousLinearMap.strictlySingularBanachPerturbationClass`,
  `ContinuousLinearMap.inessentialBanachPerturbationClass`

Standard theory of perturbation classes and Fredholm groups following K. D. Elworthy and
A. J. Tromba, *Differential structures and Fredholm maps on Banach manifolds*, Proc. Sympos.
Pure Math. XV, AMS (1970), pp. 45–94, and P. de la Harpe, *Classical Banach-Lie Algebras and
Banach-Lie Groups of Operators in Hilbert Space*, LNM 285, Springer (1972). Exposition:
* `PerturbationClass`, `NormedPerturbationClass`,
  `BanachPerturbationClass`, `PerturbationClass.fredholm_add_eq`.
* `PerturbationClass.closure`,
  `PerturbationClass.closureBanachPerturbationClass`.
* `BanachPerturbationClass.toNormedPerturbationClass`.
* `NormedPerturbationClass.FredholmGroup`,
  `BanachPerturbationClass.FredholmGroup`, `FredholmGroup.ofOffset`,
  `FredholmGroup.isOpenEmbedding_toOffset`, `FredholmGroup.toOffsetHomeomorph`.
* `FredholmGroup.instIsManifold`, `FredholmGroup.mfderiv_toOffset`,
  `BanachPerturbationClass.instLieGroupFredholmGroup`.
* `finiteRankPerturbationClass`,
  `compactBanachPerturbationClass`, `schattenBanachPerturbationClass`,
  `strictlySingularBanachPerturbationClass`, `inessentialBanachPerturbationClass`.

## References

* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold ContDiff ENNReal

namespace ContinuousLinearMap

section PerturbationClass

variable (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A perturbation class on a Banach space `E` is a linear subspace of `E →L[𝕜] E` containing all
bounded finite-rank operators, forming a two-sided ideal in `E →L[𝕜] E`, and preserving the set
of Fredholm operators under addition. -/
structure PerturbationClass where
  /-- The underlying `𝕜`-subspace of `E →L[𝕜] E`. -/
  toSubmodule : Submodule 𝕜 (E →L[𝕜] E)
  /-- Every bounded finite-rank operator belongs to the perturbation class. -/
  finiteRank_le : ∀ T : E →L[𝕜] E, (T : E →ₗ[𝕜] E).HasFiniteRange → T ∈ toSubmodule
  /-- Closure under left composition with bounded operators. -/
  comp_left_mem : ∀ (S : E →L[𝕜] E) {T : E →L[𝕜] E}, T ∈ toSubmodule → S.comp T ∈ toSubmodule
  /-- Closure under right composition with bounded operators. -/
  comp_right_mem : ∀ {T : E →L[𝕜] E} (S : E →L[𝕜] E), T ∈ toSubmodule → T.comp S ∈ toSubmodule
  /-- Fredholm operators are stable under additive perturbations from the class. -/
  isFredholm_add : ∀ {T K : E →L[𝕜] E}, T.IsFredholm → K ∈ toSubmodule → (T + K).IsFredholm

namespace PerturbationClass

variable {𝕜 E}

instance : SetLike (PerturbationClass 𝕜 E) (E →L[𝕜] E) where
  coe P := (P.toSubmodule : Set (E →L[𝕜] E))
  coe_injective P Q h := by
    cases P
    cases Q
    congr
    exact SetLike.coe_injective h

@[ext]
theorem ext {P Q : PerturbationClass 𝕜 E} (h : ∀ T, T ∈ P ↔ T ∈ Q) : P = Q :=
  SetLike.ext h

@[simp]
theorem mem_toSubmodule {P : PerturbationClass 𝕜 E} {T : E →L[𝕜] E} :
    T ∈ P.toSubmodule ↔ T ∈ P := Iff.rfl

theorem zero_mem (P : PerturbationClass 𝕜 E) : (0 : E →L[𝕜] E) ∈ P := P.toSubmodule.zero_mem

theorem add_mem (P : PerturbationClass 𝕜 E) {S T : E →L[𝕜] E} (hS : S ∈ P) (hT : T ∈ P) :
    S + T ∈ P := P.toSubmodule.add_mem hS hT

theorem neg_mem (P : PerturbationClass 𝕜 E) {T : E →L[𝕜] E} (hT : T ∈ P) : -T ∈ P :=
  P.toSubmodule.neg_mem hT

theorem sub_mem (P : PerturbationClass 𝕜 E) {S T : E →L[𝕜] E} (hS : S ∈ P) (hT : T ∈ P) :
    S - T ∈ P := P.toSubmodule.sub_mem hS hT

theorem smul_mem (P : PerturbationClass 𝕜 E) (c : 𝕜) {T : E →L[𝕜] E} (hT : T ∈ P) :
    c • T ∈ P := P.toSubmodule.smul_mem c hT

/-- Exact set-addition formulation `Φ(E) + P(E) = Φ(E)` of the perturbation property. -/
theorem fredholm_add_eq (P : PerturbationClass 𝕜 E) :
    Set.image2 (· + ·) {T : E →L[𝕜] E | T.IsFredholm} (P : Set (E →L[𝕜] E)) =
      {T : E →L[𝕜] E | T.IsFredholm} := by
  ext A
  constructor
  · rintro ⟨T, hT, K, hK, rfl⟩
    exact P.isFredholm_add hT hK
  · intro hA
    exact ⟨A, hA, 0, P.zero_mem, add_zero A⟩

/-- Every element of a perturbation class on an infinite-dimensional normed space differs from
the identity: `1 ∉ P`. -/
theorem one_not_mem (P : PerturbationClass 𝕜 E) (hinf : ¬ FiniteDimensional 𝕜 E) :
    (1 : E →L[𝕜] E) ∉ P := by
  intro h1
  have hid : (1 : E →L[𝕜] E).IsFredholm := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.IsFredholm.id (𝕜 := 𝕜) (E := E)
  have h0 : (0 : E →L[𝕜] E).IsFredholm := by simpa using P.isFredholm_add hid (P.neg_mem h1)
  have hfin : FiniteDimensional 𝕜 (0 : E →L[𝕜] E).ker := h0.finite_ker
  have hker : (0 : E →L[𝕜] E).ker = ⊤ := by ext x; simp
  rw [hker] at hfin
  exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := E)))

/-- The operator-norm closure of any perturbation class on a Banach space is again a closed
perturbation class. -/
def closure [CompleteSpace E] (P : PerturbationClass 𝕜 E) : PerturbationClass 𝕜 E where
  toSubmodule := P.toSubmodule.topologicalClosure
  finiteRank_le T hT := P.toSubmodule.le_topologicalClosure (P.finiteRank_le T hT)
  comp_left_mem S {T} hT := by
    have hcont : Continuous (fun X : E →L[𝕜] E ↦ S.comp X) :=
      (ContinuousLinearMap.compL 𝕜 E E E S).continuous
    have hmem : S.comp T ∈ _root_.closure ((fun X : E →L[𝕜] E ↦ S.comp X) ''
        (P.toSubmodule : Set (E →L[𝕜] E))) :=
      image_closure_subset_closure_image hcont ⟨T, hT, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨X, hX, rfl⟩
    exact P.comp_left_mem S hX
  comp_right_mem {T} S hT := by
    have hcont : Continuous (fun X : E →L[𝕜] E ↦ X.comp S) :=
      ((ContinuousLinearMap.compL 𝕜 E E E).flip S).continuous
    have hmem : T.comp S ∈ _root_.closure ((fun X : E →L[𝕜] E ↦ X.comp S) ''
        (P.toSubmodule : Set (E →L[𝕜] E))) :=
      image_closure_subset_closure_image hcont ⟨T, hT, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨X, hX, rfl⟩
    exact P.comp_right_mem S hX
  isFredholm_add {T K} hT hK := by
    have hnhds : {A : E →L[𝕜] E | A.IsFredholm} ∈ 𝓝 T :=
      isOpen_setOfPred_isFredholm.mem_nhds hT
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    have hKcl : K ∈ _root_.closure (P.toSubmodule : Set (E →L[𝕜] E)) := hK
    obtain ⟨K', hK'P, hdist⟩ := Metric.mem_closure_iff.1 hKcl δ hδ
    have hpert : (T + (K - K')).IsFredholm := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [dist_eq_norm] at hdist
    have hEq : T + K = T + (K - K') + K' := by abel
    rw [hEq]
    exact P.isFredholm_add hpert hK'P

@[simp]
theorem mem_closure_iff [CompleteSpace E] {P : PerturbationClass 𝕜 E} {T : E →L[𝕜] E} :
    T ∈ P.closure ↔ T ∈ _root_.closure (P : Set (E →L[𝕜] E)) := by rfl

theorem isClosed_closure [CompleteSpace E] (P : PerturbationClass 𝕜 E) :
    IsClosed (P.closure : Set (E →L[𝕜] E)) :=
  P.toSubmodule.isClosed_topologicalClosure

/-- The normal subgroup `GL_P(E) = GL(E) ∩ (I + P)` of `(E →L[𝕜] E)ˣ`. -/
def fredholmSubgroup (P : PerturbationClass 𝕜 E) : Subgroup (E →L[𝕜] E)ˣ where
  carrier := {u : (E →L[𝕜] E)ˣ | (u : E →L[𝕜] E) - 1 ∈ P}
  one_mem' := by
    change (1 : E →L[𝕜] E) - 1 ∈ P
    simpa using P.zero_mem
  mul_mem' {u v} hu hv := by
    change ((u * v : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) - 1 ∈ P
    have hEq : ((u * v : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) - 1 =
        ((u : E →L[𝕜] E) - 1) + ((v : E →L[𝕜] E) - 1) +
          ((u : E →L[𝕜] E) - 1).comp ((v : E →L[𝕜] E) - 1) := by
      ext x
      simp [sub_apply, add_apply, comp_apply]
      abel
    rw [hEq]
    exact P.add_mem (P.add_mem hu hv) (P.comp_left_mem _ hv)
  inv_mem' {u} hu := by
    change ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) - 1 ∈ P
    have hEq : ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) - 1 =
        -(((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E).comp ((u : E →L[𝕜] E) - 1)) := by
      ext x
      have hmul : ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ((u : E →L[𝕜] E) x) = x :=
        congrArg (fun f : E →L[𝕜] E ↦ f x) u.inv_mul
      simp [sub_apply, comp_apply, hmul]
    rw [hEq]
    exact P.neg_mem (P.comp_left_mem _ hu)

@[simp]
theorem mem_fredholmSubgroup_iff (P : PerturbationClass 𝕜 E) (u : (E →L[𝕜] E)ˣ) :
    u ∈ P.fredholmSubgroup ↔ (u : E →L[𝕜] E) - 1 ∈ P := by rfl

/-- `GL_P(E)` is a normal subgroup of `GL(E) = (E →L[𝕜] E)ˣ`. -/
instance instNormalFredholmSubgroup (P : PerturbationClass 𝕜 E) :
    P.fredholmSubgroup.Normal where
  conj_mem u hu g := by
    change ((g * u * g⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) - 1 ∈ P
    have hEq : ((g * u * g⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) - 1 =
        ((g : E →L[𝕜] E).comp ((u : E →L[𝕜] E) - 1)).comp ((g⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) := by
      ext x
      have hgg : (g : E →L[𝕜] E) (((g⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x) = x :=
        congrArg (fun f : E →L[𝕜] E ↦ f x) g.mul_inv
      simp [sub_apply, comp_apply, hgg]
    rw [hEq]
    exact P.comp_right_mem _ (P.comp_left_mem _ hu)

end PerturbationClass

/-- A normed perturbation class is a perturbation class equipped with a submultiplicative algebra
norm dominating the operator norm (up to a constant) and admitting bounded bilateral multiplication
by `E →L[𝕜] E`. Both plain perturbation classes (under operator norm) and Banach perturbation
classes (by Closed Graph and Banach-Steinhaus) canonically yield normed perturbation classes. -/
structure NormedPerturbationClass extends PerturbationClass 𝕜 E where
  /-- The algebra norm on the perturbation class. -/
  classNorm : toSubmodule → ℝ
  /-- Nonnegativity of `classNorm`. -/
  classNorm_nonneg : ∀ x, 0 ≤ classNorm x
  /-- Definiteness of `classNorm`. -/
  classNorm_eq_zero : ∀ x, classNorm x = 0 ↔ x = 0
  /-- Triangle inequality for `classNorm`. -/
  classNorm_add_le : ∀ x y, classNorm (x + y) ≤ classNorm x + classNorm y
  /-- Homogeneity of `classNorm`. -/
  classNorm_smul : ∀ (c : 𝕜) x, classNorm (c • x) = ‖c‖ * classNorm x
  /-- Submultiplicativity of `classNorm`. -/
  classNorm_mul_le : ∀ x y,
    classNorm ⟨x.val.comp y.val, comp_left_mem x.val y.property⟩ ≤ classNorm x * classNorm y
  /-- Continuity of the inclusion into `E →L[𝕜] E`. -/
  exists_opNorm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : toSubmodule, ‖(x : E →L[𝕜] E)‖ ≤ C * classNorm x
  /-- Uniform bilateral boundedness of ideal multiplication by `E →L[𝕜] E`. -/
  exists_bilateral_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A B : E →L[𝕜] E) (x : toSubmodule),
      classNorm ⟨(A.comp x.val).comp B, comp_right_mem B (comp_left_mem A x.property)⟩ ≤
        C * ‖A‖ * classNorm x * ‖B‖

/-- A Banach perturbation class on `E` is a perturbation class equipped with a complete algebra norm
such that the inclusion into `E →L[𝕜] E` is continuous. -/
structure BanachPerturbationClass extends PerturbationClass 𝕜 E where
  /-- The complete algebra norm on the perturbation class. -/
  classNorm : toSubmodule → ℝ
  /-- Nonnegativity of `classNorm`. -/
  classNorm_nonneg : ∀ x, 0 ≤ classNorm x
  /-- Definiteness of `classNorm`. -/
  classNorm_eq_zero : ∀ x, classNorm x = 0 ↔ x = 0
  /-- Triangle inequality for `classNorm`. -/
  classNorm_add_le : ∀ x y, classNorm (x + y) ≤ classNorm x + classNorm y
  /-- Homogeneity of `classNorm`. -/
  classNorm_smul : ∀ (c : 𝕜) x, classNorm (c • x) = ‖c‖ * classNorm x
  /-- Submultiplicativity of `classNorm`. -/
  classNorm_mul_le : ∀ x y,
    classNorm ⟨x.val.comp y.val, comp_left_mem x.val y.property⟩ ≤ classNorm x * classNorm y
  /-- Continuity of the inclusion into `E →L[𝕜] E`. -/
  exists_opNorm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : toSubmodule, ‖(x : E →L[𝕜] E)‖ ≤ C * classNorm x
  /-- Sequential completeness in `classNorm`. -/
  complete : ∀ u : ℕ → toSubmodule,
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, classNorm (u m - u n) < ε) →
    ∃ x : toSubmodule, ∀ ε > 0, ∃ N, ∀ n ≥ N, classNorm (u n - x) < ε

namespace PerturbationClass

variable {𝕜 E}

/-- Any perturbation class becomes a normed perturbation class under the operator norm. -/
def toNormedPerturbationClass (P : PerturbationClass 𝕜 E) :
    NormedPerturbationClass 𝕜 E where
  toPerturbationClass := P
  classNorm x := ‖(x : E →L[𝕜] E)‖
  classNorm_nonneg _ := norm_nonneg _
  classNorm_eq_zero x := by
    rw [norm_eq_zero]
    exact Submodule.coe_eq_zero
  classNorm_add_le _ _ := norm_add_le _ _
  classNorm_smul c _ := norm_smul c _
  classNorm_mul_le x y := opNorm_comp_le x.val y.val
  exists_opNorm_le := ⟨1, zero_le_one, fun _ ↦ by simp⟩
  exists_bilateral_le := ⟨1, zero_le_one, fun A B x ↦ by
    calc ‖(A.comp x.val).comp B‖ ≤ ‖A.comp x.val‖ * ‖B‖ := opNorm_comp_le _ _
      _ ≤ (‖A‖ * ‖x.val‖) * ‖B‖ := mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
      _ = 1 * ‖A‖ * ‖x.val‖ * ‖B‖ := by ring⟩

/-- The underlying perturbation class of `P.toNormedPerturbationClass` is `P`. -/
@[simp]
theorem toNormedPerturbationClass_toPerturbationClass (P : PerturbationClass 𝕜 E) :
    P.toNormedPerturbationClass.toPerturbationClass = P := by rfl

end PerturbationClass

namespace NormedPerturbationClass

variable {𝕜 E}

/-- The normed carrier type of a normed perturbation class `P`, carrying `P.classNorm`. -/
@[ext]
structure Carrier (P : NormedPerturbationClass 𝕜 E) where
  /-- The underlying bounded linear operator. -/
  toCLM : E →L[𝕜] E
  /-- Membership in the perturbation class. -/
  mem : toCLM ∈ P.toSubmodule

namespace Carrier

variable {P : NormedPerturbationClass 𝕜 E}

/-- View a carrier element as a subtype of `P.toSubmodule`. -/
def toSub (x : P.Carrier) : P.toSubmodule := ⟨x.toCLM, x.mem⟩

@[simp] theorem toSub_coe (x : P.Carrier) : (x.toSub : E →L[𝕜] E) = x.toCLM := by rfl

theorem toCLM_injective : Function.Injective (toCLM : P.Carrier → E →L[𝕜] E) := by
  intro x y h
  exact Carrier.ext h

@[simp]
theorem toCLM_inj {x y : P.Carrier} : x.toCLM = y.toCLM ↔ x = y :=
  toCLM_injective.eq_iff

instance : Zero P.Carrier := ⟨⟨0, P.zero_mem⟩⟩

instance : Add P.Carrier := ⟨fun x y ↦ ⟨x.toCLM + y.toCLM, P.add_mem x.mem y.mem⟩⟩

instance : Neg P.Carrier := ⟨fun x ↦ ⟨-x.toCLM, P.neg_mem x.mem⟩⟩

instance : Sub P.Carrier := ⟨fun x y ↦ ⟨x.toCLM - y.toCLM, P.sub_mem x.mem y.mem⟩⟩

instance : Mul P.Carrier := ⟨fun x y ↦ ⟨x.toCLM.comp y.toCLM, P.comp_left_mem x.toCLM y.mem⟩⟩

instance : SMul 𝕜 P.Carrier := ⟨fun c x ↦ ⟨c • x.toCLM, P.smul_mem c x.mem⟩⟩

@[simp] theorem toCLM_zero : (0 : P.Carrier).toCLM = 0 := by rfl

@[simp] theorem toCLM_add (x y : P.Carrier) : (x + y).toCLM = x.toCLM + y.toCLM := by rfl

@[simp] theorem toCLM_neg (x : P.Carrier) : (-x).toCLM = -x.toCLM := by rfl

@[simp] theorem toCLM_sub (x y : P.Carrier) : (x - y).toCLM = x.toCLM - y.toCLM := by rfl

@[simp] theorem toCLM_mul (x y : P.Carrier) : (x * y).toCLM = x.toCLM.comp y.toCLM := by rfl

@[simp] theorem toCLM_smul (c : 𝕜) (x : P.Carrier) : (c • x).toCLM = c • x.toCLM := by rfl

@[simp]
theorem toCLM_eq_zero_iff {x : P.Carrier} : x.toCLM = 0 ↔ x = 0 := by
  rw [← toCLM_zero, toCLM_inj]

instance : NonUnitalRing P.Carrier where
  add_assoc _ _ _ := Carrier.ext (add_assoc _ _ _)
  zero_add _ := Carrier.ext (zero_add _)
  add_zero _ := Carrier.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := Carrier.ext (neg_add_cancel _)
  add_comm _ _ := Carrier.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Carrier.ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := Carrier.ext (comp_assoc _ _ _)
  zero_mul _ := Carrier.ext (zero_comp _)
  mul_zero _ := Carrier.ext (comp_zero _)
  left_distrib _ _ _ := Carrier.ext (comp_add _ _ _)
  right_distrib _ _ _ := Carrier.ext (add_comp _ _ _)

instance : Module 𝕜 P.Carrier where
  one_smul _ := Carrier.ext (one_smul 𝕜 _)
  mul_smul c d _ := Carrier.ext (mul_smul c d _)
  smul_zero c := Carrier.ext (smul_zero c)
  smul_add c _ _ := Carrier.ext (smul_add c _ _)
  add_smul c d _ := Carrier.ext (add_smul c d _)
  zero_smul _ := Carrier.ext (zero_smul 𝕜 _)

instance : IsScalarTower 𝕜 P.Carrier P.Carrier where
  smul_assoc c _ _ := Carrier.ext (smul_comp c _ _)

instance : SMulCommClass 𝕜 P.Carrier P.Carrier where
  smul_comm c _ _ := Carrier.ext (comp_smul _ c _).symm

/-- The `AddGroupNorm` on `P.Carrier` given by `P.classNorm`. -/
def addGroupNorm (P : NormedPerturbationClass 𝕜 E) : AddGroupNorm P.Carrier where
  toFun x := P.classNorm x.toSub
  map_zero' := (P.classNorm_eq_zero 0).2 rfl
  add_le' x y := P.classNorm_add_le x.toSub y.toSub
  neg' x := by
    have hneg : (-x).toSub = (-1 : 𝕜) • x.toSub := by
      ext
      simp
    rw [hneg, P.classNorm_smul, norm_neg, norm_one, one_mul]
  eq_zero_of_map_eq_zero' x hx := by
    have h0 := (P.classNorm_eq_zero x.toSub).1 hx
    exact Carrier.ext (congrArg Subtype.val h0)

instance : NonUnitalNormedRing P.Carrier :=
  { (addGroupNorm P).toNormedAddCommGroup, (inferInstance : NonUnitalRing P.Carrier) with
    norm_mul_le := fun x y ↦ by exact P.classNorm_mul_le x.toSub y.toSub }

theorem norm_def (x : P.Carrier) : ‖x‖ = P.classNorm x.toSub := by rfl

instance : NormedSpace 𝕜 P.Carrier where
  norm_smul_le c x := by
    simp only [norm_def]
    exact (P.classNorm_smul c x.toSub).le

end Carrier

/-- The canonical continuous linear inclusion `P.Carrier →L[𝕜] (E →L[𝕜] E)`. -/
def inclL (P : NormedPerturbationClass 𝕜 E) : P.Carrier →L[𝕜] (E →L[𝕜] E) :=
  LinearMap.mkContinuous
    { toFun := Carrier.toCLM
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    P.exists_opNorm_le.choose
    (fun x ↦ by
      change ‖(x.toSub : E →L[𝕜] E)‖ ≤ _
      rw [Carrier.norm_def]
      exact P.exists_opNorm_le.choose_spec.2 x.toSub)

@[simp]
theorem inclL_apply (P : NormedPerturbationClass 𝕜 E) (x : P.Carrier) :
    P.inclL x = x.toCLM := by rfl

theorem inclL_injective (P : NormedPerturbationClass 𝕜 E) : Function.Injective P.inclL :=
  Carrier.toCLM_injective

theorem inclL_mul (P : NormedPerturbationClass 𝕜 E) (x y : P.Carrier) :
    P.inclL (x * y) = (P.inclL x).comp (P.inclL y) := by rfl

/-- Left ideal multiplication `K ↦ A ∘L K` as a bounded linear operator on `P.Carrier`. -/
def compLeftL (P : NormedPerturbationClass 𝕜 E) (A : E →L[𝕜] E) : P.Carrier →L[𝕜] P.Carrier :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨A.comp x.toCLM, P.comp_left_mem A x.mem⟩
      map_add' := fun _ _ ↦ Carrier.ext (comp_add _ _ _)
      map_smul' := fun _ _ ↦ Carrier.ext (comp_smul _ _ _) }
    (P.exists_bilateral_le.choose * ‖A‖ * ‖(1 : E →L[𝕜] E)‖)
    (fun x ↦ by
      have h := P.exists_bilateral_le.choose_spec.2 A (1 : E →L[𝕜] E) x.toSub
      change ‖(⟨A.comp x.toCLM, P.comp_left_mem A x.mem⟩ : P.Carrier)‖ ≤ _
      simp only [Carrier.norm_def]
      calc P.classNorm ⟨A.comp x.toCLM, _⟩
          = P.classNorm ⟨(A.comp x.toCLM).comp 1, _⟩ := by congr 1
        _ ≤ P.exists_bilateral_le.choose * ‖A‖ * P.classNorm x.toSub * ‖(1 : E →L[𝕜] E)‖ := h
        _ = (P.exists_bilateral_le.choose * ‖A‖ * ‖(1 : E →L[𝕜] E)‖) * P.classNorm x.toSub := by
          ring)

@[simp]
theorem toCLM_compLeftL (P : NormedPerturbationClass 𝕜 E) (A : E →L[𝕜] E) (x : P.Carrier) :
    (P.compLeftL A x).toCLM = A.comp x.toCLM := by rfl

@[simp]
theorem compLeftL_one (P : NormedPerturbationClass 𝕜 E) :
    P.compLeftL 1 = ContinuousLinearMap.id 𝕜 P.Carrier := by
  ext x v
  simp [ContinuousLinearMap.one_def]

theorem compLeftL_comp (P : NormedPerturbationClass 𝕜 E) (A B : E →L[𝕜] E) :
    P.compLeftL (A.comp B) = (P.compLeftL A).comp (P.compLeftL B) := by
  ext x v
  simp

/-- Right ideal multiplication `K ↦ K ∘L B` as a bounded linear operator on `P.Carrier`. -/
def compRightL (P : NormedPerturbationClass 𝕜 E) (B : E →L[𝕜] E) : P.Carrier →L[𝕜] P.Carrier :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x.toCLM.comp B, P.comp_right_mem B x.mem⟩
      map_add' := fun _ _ ↦ Carrier.ext (add_comp _ _ _)
      map_smul' := fun _ _ ↦ Carrier.ext (smul_comp _ _ _) }
    (P.exists_bilateral_le.choose * ‖(1 : E →L[𝕜] E)‖ * ‖B‖)
    (fun x ↦ by
      have h := P.exists_bilateral_le.choose_spec.2 (1 : E →L[𝕜] E) B x.toSub
      change ‖(⟨x.toCLM.comp B, P.comp_right_mem B x.mem⟩ : P.Carrier)‖ ≤ _
      simp only [Carrier.norm_def]
      calc P.classNorm ⟨x.toCLM.comp B, _⟩
          = P.classNorm ⟨((1 : E →L[𝕜] E).comp x.toCLM).comp B, _⟩ := by congr 1
        _ ≤ P.exists_bilateral_le.choose * ‖(1 : E →L[𝕜] E)‖ * P.classNorm x.toSub * ‖B‖ := h
        _ = (P.exists_bilateral_le.choose * ‖(1 : E →L[𝕜] E)‖ * ‖B‖) * P.classNorm x.toSub := by
          ring)

@[simp]
theorem toCLM_compRightL (P : NormedPerturbationClass 𝕜 E) (B : E →L[𝕜] E) (x : P.Carrier) :
    (P.compRightL B x).toCLM = x.toCLM.comp B := by rfl

@[simp]
theorem compRightL_one (P : NormedPerturbationClass 𝕜 E) :
    P.compRightL 1 = ContinuousLinearMap.id 𝕜 P.Carrier := by
  ext x v
  simp [ContinuousLinearMap.one_def]

theorem compRightL_comp (P : NormedPerturbationClass 𝕜 E) (A B : E →L[𝕜] E) :
    P.compRightL (A.comp B) = (P.compRightL B).comp (P.compRightL A) := by
  ext x v
  simp

/-- Two-sided sandwich operator `K ↦ A ∘L K ∘L B` as a bounded linear map on `P.Carrier`. -/
def sandwichL (P : NormedPerturbationClass 𝕜 E) (A B : E →L[𝕜] E) : P.Carrier →L[𝕜] P.Carrier :=
  (P.compRightL B).comp (P.compLeftL A)

@[simp]
theorem toCLM_sandwichL (P : NormedPerturbationClass 𝕜 E) (A B : E →L[𝕜] E) (x : P.Carrier) :
    (P.sandwichL A B x).toCLM = (A.comp x.toCLM).comp B := by rfl

@[simp]
theorem sandwichL_one_one (P : NormedPerturbationClass 𝕜 E) :
    P.sandwichL 1 1 = ContinuousLinearMap.id 𝕜 P.Carrier := by
  ext x v
  simp [ContinuousLinearMap.one_def]

theorem sandwichL_comp (P : NormedPerturbationClass 𝕜 E) (A₁ A₂ B₁ B₂ : E →L[𝕜] E) :
    P.sandwichL (A₁.comp A₂) (B₂.comp B₁) = (P.sandwichL A₁ B₁).comp (P.sandwichL A₂ B₂) := by
  ext x v
  simp

end NormedPerturbationClass

namespace PerturbationClass

variable {𝕜 E}

/-- The norm on `P.toNormedPerturbationClass.Carrier` is the operator norm. -/
@[simp]
theorem toNormedPerturbationClass_norm (P : PerturbationClass 𝕜 E)
    (x : P.toNormedPerturbationClass.Carrier) :
    ‖x‖ = ‖x.toCLM‖ := by rfl

end PerturbationClass

namespace BanachPerturbationClass

variable {𝕜 E}

/-- Internal pre-normed carrier of a Banach perturbation class used to apply the Closed Graph
Theorem and Banach-Steinhaus before assembling `toNormedPerturbationClass`. -/
private structure PreCarrier (P : BanachPerturbationClass 𝕜 E) where
  toCLM : E →L[𝕜] E
  mem : toCLM ∈ P.toSubmodule

section Pre

variable {P : BanachPerturbationClass 𝕜 E}

private def PreCarrier.toSub (x : PreCarrier P) : P.toSubmodule := ⟨x.toCLM, x.mem⟩

private lemma PreCarrier.ext {x y : PreCarrier P} (h : x.toCLM = y.toCLM) : x = y := by
  cases x; cases y; cases h; rfl

private instance instZeroPreCarrier : Zero (PreCarrier P) := ⟨⟨0, P.zero_mem⟩⟩

private instance instAddPreCarrier : Add (PreCarrier P) :=
  ⟨fun x y ↦ ⟨x.toCLM + y.toCLM, P.add_mem x.mem y.mem⟩⟩

private instance instNegPreCarrier : Neg (PreCarrier P) := ⟨fun x ↦ ⟨-x.toCLM, P.neg_mem x.mem⟩⟩

private instance instSubPreCarrier : Sub (PreCarrier P) :=
  ⟨fun x y ↦ ⟨x.toCLM - y.toCLM, P.sub_mem x.mem y.mem⟩⟩

private instance instAddCommGroupPreCarrier : AddCommGroup (PreCarrier P) where
  add_assoc _ _ _ := PreCarrier.ext (add_assoc _ _ _)
  zero_add _ := PreCarrier.ext (zero_add _)
  add_zero _ := PreCarrier.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := PreCarrier.ext (neg_add_cancel _)
  add_comm _ _ := PreCarrier.ext (add_comm _ _)
  sub_eq_add_neg _ _ := PreCarrier.ext (sub_eq_add_neg _ _)

private instance instModulePreCarrier : Module 𝕜 (PreCarrier P) where
  smul c x := ⟨c • x.toCLM, P.smul_mem c x.mem⟩
  one_smul _ := PreCarrier.ext (one_smul 𝕜 _)
  mul_smul _ _ _ := PreCarrier.ext (mul_smul _ _ _)
  smul_zero _ := PreCarrier.ext (smul_zero _)
  smul_add _ _ _ := PreCarrier.ext (smul_add _ _ _)
  add_smul _ _ _ := PreCarrier.ext (add_smul _ _ _)
  zero_smul _ := PreCarrier.ext (zero_smul 𝕜 _)

private def preAddGroupNorm (P : BanachPerturbationClass 𝕜 E) : AddGroupNorm (PreCarrier P) where
  toFun x := P.classNorm x.toSub
  map_zero' := (P.classNorm_eq_zero 0).2 rfl
  add_le' x y := P.classNorm_add_le x.toSub y.toSub
  neg' x := by
    have hneg : (-x).toSub = (-1 : 𝕜) • x.toSub :=
      Subtype.ext (by change -x.toCLM = (-1 : 𝕜) • x.toCLM; simp)
    rw [hneg, P.classNorm_smul, norm_neg, norm_one, one_mul]
  eq_zero_of_map_eq_zero' x hx :=
    PreCarrier.ext (congrArg Subtype.val ((P.classNorm_eq_zero x.toSub).1 hx))

private instance instNormedAddCommGroupPreCarrier : NormedAddCommGroup (PreCarrier P) :=
  AddGroupNorm.toNormedAddCommGroup (preAddGroupNorm P)

private lemma preNorm_def (x : PreCarrier P) : ‖x‖ = P.classNorm x.toSub := rfl

private lemma preToSub_sub (x y : PreCarrier P) : (x - y).toSub = x.toSub - y.toSub :=
  Subtype.ext rfl

private instance instNormedSpacePreCarrier : NormedSpace 𝕜 (PreCarrier P) where
  norm_smul_le c x := by
    simp only [preNorm_def]
    exact (P.classNorm_smul c x.toSub).le

end Pre

private instance instCompleteSpacePreCarrier (P : BanachPerturbationClass 𝕜 E) :
    CompleteSpace (PreCarrier P) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨x, hx⟩ := P.complete (fun n ↦ (u n).toSub) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        simpa [dist_eq_norm, preNorm_def, preToSub_sub] using hN m hm n hn⟩
    refine ⟨⟨x.val, x.property⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm, preNorm_def, preToSub_sub]
      exact hN n hn⟩

private def preInclL (P : BanachPerturbationClass 𝕜 E) : PreCarrier P →L[𝕜] (E →L[𝕜] E) :=
  LinearMap.mkContinuous
    { toFun := PreCarrier.toCLM
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    P.exists_opNorm_le.choose
    (fun x ↦ P.exists_opNorm_le.choose_spec.2 x.toSub)

private def mkPreCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (P : BanachPerturbationClass 𝕜 E) (g : X →ₗ[𝕜] PreCarrier P)
    (hcont : Continuous (fun x : X ↦ (g x).toCLM)) : X →L[𝕜] PreCarrier P :=
  ContinuousLinearMap.ofIsClosedGraph (g := g) <| by
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hlim
    have hclm1 : Tendsto (fun n ↦ (g (u n).1).toCLM) atTop (𝓝 (g p.1).toCLM) :=
      hcont.continuousAt.tendsto.comp ((continuous_fst.tendsto p).comp hlim)
    have hclm2 : Tendsto (fun n ↦ (u n).2.toCLM) atTop (𝓝 p.2.toCLM) :=
      (preInclL P).continuous.continuousAt.tendsto.comp ((continuous_snd.tendsto p).comp hlim)
    have heq : (fun n ↦ (u n).2.toCLM) = fun n ↦ (g (u n).1).toCLM :=
      funext fun n ↦ congrArg PreCarrier.toCLM (hu n)
    rw [heq] at hclm2
    exact PreCarrier.ext (tendsto_nhds_unique hclm2 hclm1)

private lemma exists_bilin_bound [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    (F : (E →L[𝕜] E) → PreCarrier P → PreCarrier P)
    (hadd_left : ∀ A₁ A₂ x, F (A₁ + A₂) x = F A₁ x + F A₂ x)
    (hsmul_left : ∀ (c : 𝕜) A x, F (c • A) x = c • F A x)
    (hadd_right : ∀ A x₁ x₂, F A (x₁ + x₂) = F A x₁ + F A x₂)
    (hsmul_right : ∀ (c : 𝕜) A x, F A (c • x) = c • F A x)
    (hcont_right : ∀ A, Continuous (fun x : PreCarrier P ↦ (F A x).toCLM))
    (hcont_left : ∀ x, Continuous (fun A : E →L[𝕜] E ↦ (F A x).toCLM)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E →L[𝕜] E) (x : PreCarrier P), ‖F A x‖ ≤ C * ‖A‖ * ‖x‖ := by
  let L : (E →L[𝕜] E) → PreCarrier P →L[𝕜] PreCarrier P := fun A ↦
    mkPreCLM P ⟨⟨F A, hadd_right A⟩, fun c x ↦ hsmul_right c A x⟩ (hcont_right A)
  let R : PreCarrier P → (E →L[𝕜] E) →L[𝕜] PreCarrier P := fun x ↦
    mkPreCLM P ⟨⟨fun A ↦ F A x, fun A₁ A₂ ↦ hadd_left A₁ A₂ x⟩,
      fun c A ↦ hsmul_left c A x⟩ (hcont_left x)
  have hpt : ∀ x : PreCarrier P, ∃ C : ℝ, ∀ A : {A : E →L[𝕜] E // ‖A‖ ≤ 1}, ‖L A.val x‖ ≤ C := by
    intro x
    refine ⟨‖R x‖, fun A ↦ ?_⟩
    have hEq : L A.val x = R x A.val := rfl
    rw [hEq]
    calc ‖R x A.val‖ ≤ ‖R x‖ * ‖A.val‖ := le_opNorm _ _
      _ ≤ ‖R x‖ * 1 := mul_le_mul_of_nonneg_left A.property (norm_nonneg (R x))
      _ = ‖R x‖ := mul_one _
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun A : {A : E →L[𝕜] E // ‖A‖ ≤ 1} ↦ L A.val) hpt
  refine ⟨max C 0, le_max_right _ _, fun A x ↦ ?_⟩
  by_cases hA : A = 0
  · subst hA
    have h0 : F 0 x = 0 := by simpa using hsmul_left 0 0 x
    rw [h0, norm_zero, norm_zero, mul_zero, zero_mul]
  · have hAnorm : 0 < ‖A‖ := norm_pos_iff.2 hA
    let B : {B : E →L[𝕜] E // ‖B‖ ≤ 1} := ⟨((‖A‖ : 𝕜)⁻¹) • A, by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hAnorm.le,
        inv_mul_cancel₀ hAnorm.ne']⟩
    have hLB : ‖L B.val x‖ ≤ max C 0 * ‖x‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((hC B).trans (le_max_left _ _))
        (norm_nonneg x))
    have hscale : F A x = ((‖A‖ : ℝ) : 𝕜) • L B.val x := by
      change F A x = ((‖A‖ : 𝕜)) • F (((‖A‖ : 𝕜)⁻¹) • A) x
      rw [← hsmul_left, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hAnorm.ne'), one_smul]
    have hnorm := congrArg norm hscale
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hAnorm.le] at hnorm
    rw [hnorm]
    calc ‖A‖ * ‖L B.val x‖ ≤ ‖A‖ * (max C 0 * ‖x‖) := mul_le_mul_of_nonneg_left hLB hAnorm.le
      _ = max C 0 * ‖A‖ * ‖x‖ := by ring

private lemma exists_left_bound [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : E →L[𝕜] E) (x : P.toSubmodule),
      P.classNorm ⟨A.comp x.val, P.comp_left_mem A x.property⟩ ≤ C * ‖A‖ * P.classNorm x := by
  obtain ⟨C, hC, h⟩ := exists_bilin_bound P
    (fun A x ↦ ⟨A.comp x.toCLM, P.comp_left_mem A x.mem⟩)
    (fun _ _ _ ↦ PreCarrier.ext (add_comp _ _ _))
    (fun _ _ _ ↦ PreCarrier.ext (smul_comp _ _ _))
    (fun _ _ _ ↦ PreCarrier.ext (comp_add _ _ _))
    (fun _ _ _ ↦ PreCarrier.ext (comp_smul _ _ _))
    (fun A ↦ (ContinuousLinearMap.compL 𝕜 E E E A).continuous.comp (preInclL P).continuous)
    (fun x ↦ ((ContinuousLinearMap.compL 𝕜 E E E).flip x.toCLM).continuous)
  exact ⟨C, hC, fun A x ↦ by simpa [preNorm_def, PreCarrier.toSub] using h A ⟨x.val, x.property⟩⟩

private lemma exists_right_bound [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : E →L[𝕜] E) (x : P.toSubmodule),
      P.classNorm ⟨x.val.comp B, P.comp_right_mem B x.property⟩ ≤ C * P.classNorm x * ‖B‖ := by
  obtain ⟨C, hC, h⟩ := exists_bilin_bound P
    (fun B x ↦ ⟨x.toCLM.comp B, P.comp_right_mem B x.mem⟩)
    (fun _ _ _ ↦ PreCarrier.ext (comp_add _ _ _))
    (fun _ _ _ ↦ PreCarrier.ext (comp_smul _ _ _))
    (fun _ _ _ ↦ PreCarrier.ext (add_comp _ _ _))
    (fun _ _ _ ↦ PreCarrier.ext (smul_comp _ _ _))
    (fun B ↦ ((ContinuousLinearMap.compL 𝕜 E E E).flip B).continuous.comp (preInclL P).continuous)
    (fun x ↦ (ContinuousLinearMap.compL 𝕜 E E E x.toCLM).continuous)
  exact ⟨C, hC, fun B x ↦ by
    simpa [preNorm_def, PreCarrier.toSub, mul_right_comm] using h B ⟨x.val, x.property⟩⟩

/-- Every Banach perturbation class on a Banach space automatically satisfies uniform bilateral
ideal boundedness (by the Closed Graph Theorem and Banach-Steinhaus), yielding a
`NormedPerturbationClass`. -/
def toNormedPerturbationClass [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) :
    NormedPerturbationClass 𝕜 E where
  toPerturbationClass := P.toPerturbationClass
  classNorm := P.classNorm
  classNorm_nonneg := P.classNorm_nonneg
  classNorm_eq_zero := P.classNorm_eq_zero
  classNorm_add_le := P.classNorm_add_le
  classNorm_smul := P.classNorm_smul
  classNorm_mul_le := P.classNorm_mul_le
  exists_opNorm_le := P.exists_opNorm_le
  exists_bilateral_le := by
    obtain ⟨C₁, hC₁, hL⟩ := exists_left_bound P
    obtain ⟨C₂, hC₂, hR⟩ := exists_right_bound P
    refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun A B x ↦ ?_⟩
    calc P.classNorm ⟨(A.comp x.val).comp B, _⟩
        ≤ C₂ * P.classNorm ⟨A.comp x.val, P.comp_left_mem A x.property⟩ * ‖B‖ :=
          hR B ⟨A.comp x.val, P.comp_left_mem A x.property⟩
      _ ≤ C₂ * (C₁ * ‖A‖ * P.classNorm x) * ‖B‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL A x) hC₂) (norm_nonneg B)
      _ = (C₂ * C₁) * ‖A‖ * P.classNorm x * ‖B‖ := by ring

/-- The carrier Banach space of a Banach perturbation class. -/
abbrev Carrier [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) : Type _ :=
  P.toNormedPerturbationClass.Carrier

instance instCompleteSpaceCarrier [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) :
    CompleteSpace P.Carrier :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨x, hx⟩ := P.complete (fun n ↦ (u n).toSub) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        have hmn := hN m hm n hn
        rwa [dist_eq_norm, NormedPerturbationClass.Carrier.norm_def] at hmn⟩
    refine ⟨⟨x.val, x.property⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm, NormedPerturbationClass.Carrier.norm_def]
      exact hN n hn⟩

/-- The underlying perturbation class of `P.toNormedPerturbationClass` is `P.toPerturbationClass`.
-/
@[simp]
theorem toNormedPerturbationClass_toPerturbationClass [CompleteSpace E]
    (P : BanachPerturbationClass 𝕜 E) :
    P.toNormedPerturbationClass.toPerturbationClass = P.toPerturbationClass := by rfl

/-- An element of `P.Carrier` has underlying bounded operator in `P.toPerturbationClass`. -/
theorem mem_toPerturbationClass_of_carrier [CompleteSpace E]
    {P : BanachPerturbationClass 𝕜 E} (x : P.Carrier) :
    x.toCLM ∈ P.toPerturbationClass :=
  x.mem

/-- The norm of `x : P.Carrier` equals `P.classNorm ⟨x.toCLM, _⟩`. -/
theorem carrier_norm_eq [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) (x : P.Carrier) :
    ‖x‖ = P.classNorm ⟨x.toCLM, mem_toPerturbationClass_of_carrier x⟩ := by rfl

/-- Build a `BanachPerturbationClass` from a closed perturbation class under the operator norm. -/
def ofIsClosed [CompleteSpace E] (P : PerturbationClass 𝕜 E)
    (hclosed : IsClosed (P : Set (E →L[𝕜] E))) : BanachPerturbationClass 𝕜 E where
  toPerturbationClass := P
  classNorm x := ‖(x : E →L[𝕜] E)‖
  classNorm_nonneg _ := norm_nonneg _
  classNorm_eq_zero x := by
    rw [norm_eq_zero]
    exact Submodule.coe_eq_zero
  classNorm_add_le _ _ := norm_add_le _ _
  classNorm_smul c _ := norm_smul c _
  classNorm_mul_le x y := opNorm_comp_le x.val y.val
  exists_opNorm_le := ⟨1, zero_le_one, fun _ ↦ by simp⟩
  complete u hu := by
    have hCauchy : CauchySeq (fun n ↦ (u n : E →L[𝕜] E)) :=
      Metric.cauchySeq_iff.2 (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hu ε hε
        exact ⟨N, fun m hm n hn ↦ by simpa [dist_eq_norm] using hN m hm n hn⟩)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hxP : x ∈ (P : Set (E →L[𝕜] E)) :=
      hclosed.mem_of_tendsto hx (Filter.Eventually.of_forall fun n ↦ (u n).property)
    refine ⟨⟨x, hxP⟩, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε hε
    exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn⟩

/-- The underlying perturbation class of `ofIsClosed P hclosed` is `P`. -/
@[simp]
theorem ofIsClosed_toPerturbationClass [CompleteSpace E] (P : PerturbationClass 𝕜 E)
    (hclosed : IsClosed (P : Set (E →L[𝕜] E))) :
    (ofIsClosed P hclosed).toPerturbationClass = P := by rfl

/-- The norm on `(ofIsClosed P hclosed).Carrier` is the operator norm. -/
@[simp]
theorem ofIsClosed_norm [CompleteSpace E] (P : PerturbationClass 𝕜 E)
    (hclosed : IsClosed (P : Set (E →L[𝕜] E))) (x : (ofIsClosed P hclosed).Carrier) :
    ‖x‖ = ‖x.toCLM‖ := by rfl

end BanachPerturbationClass

namespace PerturbationClass

variable {𝕜 E}

/-- The operator-norm closure of any perturbation class as a Banach perturbation class. -/
def closureBanachPerturbationClass [CompleteSpace E] (P : PerturbationClass 𝕜 E) :
    BanachPerturbationClass 𝕜 E :=
  BanachPerturbationClass.ofIsClosed P.closure P.isClosed_closure

/-- The underlying perturbation class of `closureBanachPerturbationClass P` is `P.closure`. -/
@[simp]
theorem closureBanachPerturbationClass_toPerturbationClass [CompleteSpace E]
    (P : PerturbationClass 𝕜 E) :
    (closureBanachPerturbationClass P).toPerturbationClass = P.closure := by rfl

/-- The norm on `(closureBanachPerturbationClass P).Carrier` is the operator norm. -/
@[simp]
theorem closureBanachPerturbationClass_norm [CompleteSpace E]
    (P : PerturbationClass 𝕜 E) (x : (closureBanachPerturbationClass P).Carrier) :
    ‖x‖ = ‖x.toCLM‖ := by rfl

end PerturbationClass

/-! ### Fredholm groups as Banach manifolds and Banach-Lie groups -/

namespace NormedPerturbationClass

variable {𝕜 E}

/-- The open subset `O_P = {K ∈ P | IsUnit (1 + K)}` of `P.Carrier`. -/
def openUnitOffset (P : NormedPerturbationClass 𝕜 E) : Set P.Carrier :=
  {K : P.Carrier | IsUnit (1 + P.inclL K)}

@[simp]
theorem mem_openUnitOffset_iff {P : NormedPerturbationClass 𝕜 E} {K : P.Carrier} :
    K ∈ P.openUnitOffset ↔ IsUnit (1 + P.inclL K) := by rfl

theorem isOpen_openUnitOffset [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) :
    IsOpen P.openUnitOffset := by
  have hpre : P.openUnitOffset = (fun x : P.Carrier ↦ 1 + P.inclL x) ⁻¹' Set.range Units.val := by
    ext K
    simp [mem_openUnitOffset_iff, IsUnit]
  rw [hpre]
  exact Units.isOpen.preimage (continuous_const.add P.inclL.continuous)

/-- The Fredholm group `GL_P(E) = GL(E) ∩ (I + P)` associated with a normed perturbation class `P`,
carrying the topology induced by `T ↦ T - I` into the normed space `P.Carrier`. -/
@[ext]
structure FredholmGroup (P : NormedPerturbationClass 𝕜 E) where
  /-- The underlying invertible bounded operator in `GL(E)`. -/
  toUnit : (E →L[𝕜] E)ˣ
  /-- The perturbation `T - I` lies in `P`. -/
  sub_one_mem : (toUnit : E →L[𝕜] E) - 1 ∈ P.toSubmodule

namespace FredholmGroup

variable {P : NormedPerturbationClass 𝕜 E}

/-- The canonical offset map `T ↦ T - I` from `GL_P(E)` into `P.Carrier`. -/
def toOffset (T : P.FredholmGroup) : P.Carrier :=
  ⟨(T.toUnit : E →L[𝕜] E) - 1, T.sub_one_mem⟩

@[simp]
theorem toCLM_toOffset (T : P.FredholmGroup) :
    (T.toOffset).toCLM = (T.toUnit : E →L[𝕜] E) - 1 := by rfl

theorem toOffset_injective : Function.Injective (toOffset (P := P)) := by
  intro S T h
  have h1 : (S.toUnit : E →L[𝕜] E) - 1 = (T.toUnit : E →L[𝕜] E) - 1 :=
    congrArg Carrier.toCLM h
  exact FredholmGroup.ext (Units.ext (sub_left_inj.1 h1))

/-- The inverse offset map `K ↦ I + K` from `P.openUnitOffset` into `P.FredholmGroup`. -/
def ofOffset (K : P.openUnitOffset) : P.FredholmGroup where
  toUnit := (mem_openUnitOffset_iff.1 K.property).unit
  sub_one_mem := by
    have hval : ((mem_openUnitOffset_iff.1 K.property).unit : E →L[𝕜] E) = 1 + K.val.toCLM := by
      rw [IsUnit.unit_spec, inclL_apply]
    rw [hval, add_sub_cancel_left]
    exact K.val.mem

@[simp]
theorem toUnit_ofOffset (K : P.openUnitOffset) :
    ((ofOffset K).toUnit : E →L[𝕜] E) = 1 + K.val.toCLM := by
  change ((mem_openUnitOffset_iff.1 K.property).unit : E →L[𝕜] E) = 1 + K.val.toCLM
  rw [IsUnit.unit_spec, inclL_apply]

@[simp]
theorem toOffset_ofOffset (K : P.openUnitOffset) : (ofOffset K).toOffset = K.val := by
  apply Carrier.ext
  rw [toCLM_toOffset, toUnit_ofOffset, add_sub_cancel_left]

theorem range_toOffset : Set.range (toOffset (P := P)) = P.openUnitOffset := by
  ext K
  constructor
  · rintro ⟨T, rfl⟩
    rw [mem_openUnitOffset_iff, inclL_apply, toCLM_toOffset, add_sub_cancel]
    exact T.toUnit.isUnit
  · intro hK
    exact ⟨ofOffset ⟨K, hK⟩, toOffset_ofOffset ⟨K, hK⟩⟩

theorem toOffset_mem_openUnitOffset (T : P.FredholmGroup) : T.toOffset ∈ P.openUnitOffset := by
  rw [← range_toOffset]
  exact ⟨T, rfl⟩

@[simp]
theorem ofOffset_toOffset (T : P.FredholmGroup) :
    ofOffset ⟨T.toOffset, T.toOffset_mem_openUnitOffset⟩ = T :=
  toOffset_injective (toOffset_ofOffset _)

/-- Group structure on `GL_P(E)` inherited from `P.toPerturbationClass.fredholmSubgroup`. -/
instance : Group P.FredholmGroup where
  one := ⟨1, by simp⟩
  mul S T :=
    ⟨S.toUnit * T.toUnit,
      (PerturbationClass.mem_fredholmSubgroup_iff P.toPerturbationClass _).1
        (P.toPerturbationClass.fredholmSubgroup.mul_mem
          ((PerturbationClass.mem_fredholmSubgroup_iff P.toPerturbationClass _).2 S.sub_one_mem)
          ((PerturbationClass.mem_fredholmSubgroup_iff P.toPerturbationClass _).2 T.sub_one_mem))⟩
  inv T :=
    ⟨T.toUnit⁻¹,
      (PerturbationClass.mem_fredholmSubgroup_iff P.toPerturbationClass _).1
        (P.toPerturbationClass.fredholmSubgroup.inv_mem
          ((PerturbationClass.mem_fredholmSubgroup_iff P.toPerturbationClass _).2 T.sub_one_mem))⟩
  mul_assoc _ _ _ := FredholmGroup.ext (mul_assoc _ _ _)
  one_mul _ := FredholmGroup.ext (one_mul _)
  mul_one _ := FredholmGroup.ext (mul_one _)
  inv_mul_cancel _ := FredholmGroup.ext (inv_mul_cancel _)

@[simp] theorem toUnit_one : (1 : P.FredholmGroup).toUnit = 1 := by rfl

@[simp] theorem toUnit_mul (S T : P.FredholmGroup) : (S * T).toUnit = S.toUnit * T.toUnit := by rfl

@[simp] theorem toUnit_inv (T : P.FredholmGroup) : (T⁻¹).toUnit = T.toUnit⁻¹ := by rfl

@[simp]
theorem toOffset_one : (1 : P.FredholmGroup).toOffset = 0 := by
  apply Carrier.ext; simp

@[simp]
theorem toOffset_mul (S T : P.FredholmGroup) :
    (S * T).toOffset = S.toOffset + T.toOffset + S.toOffset * T.toOffset := by
  apply Carrier.ext
  ext x
  simp [toCLM_toOffset, Carrier.toCLM_add, Carrier.toCLM_mul, sub_apply, add_apply, comp_apply]
  abel

/-- The injective group homomorphism `GL_P(E) →* GL(E)`. -/
def toUnitHom (P : NormedPerturbationClass 𝕜 E) : P.FredholmGroup →* (E →L[𝕜] E)ˣ where
  toFun := toUnit
  map_one' := by rfl
  map_mul' _ _ := by rfl

@[simp]
theorem toUnitHom_apply (T : P.FredholmGroup) : toUnitHom P T = T.toUnit := by rfl

theorem toUnitHom_injective : Function.Injective (toUnitHom P) :=
  fun _ _ h ↦ FredholmGroup.ext h

theorem range_toUnitHom : (toUnitHom P).range = P.toPerturbationClass.fredholmSubgroup := by
  ext u
  rw [MonoidHom.mem_range, PerturbationClass.mem_fredholmSubgroup_iff]
  constructor
  · rintro ⟨T, rfl⟩
    exact T.sub_one_mem
  · intro hu
    exact ⟨⟨u, hu⟩, by rfl⟩

/-- Topologize `GL_P(E)` as the topology induced by the offset bijection `T ↦ T - I` into
`P.Carrier`. -/
instance : TopologicalSpace P.FredholmGroup :=
  TopologicalSpace.induced toOffset inferInstance

/-- The offset map `T ↦ T - I : GL_P(E) → P.Carrier` is an open embedding. -/
theorem isOpenEmbedding_toOffset [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) :
    Topology.IsOpenEmbedding (toOffset (P := P)) where
  eq_induced := rfl
  injective := toOffset_injective
  isOpen_range := by
    rw [range_toOffset]
    exact P.isOpen_openUnitOffset

/-- The canonical homeomorphism `GL_P(E) ≃ₜ O_P ⊂ P.Carrier` sending `I + K ↦ K`. -/
def toOffsetHomeomorph [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) :
    P.FredholmGroup ≃ₜ P.openUnitOffset where
  toFun T := ⟨T.toOffset, T.toOffset_mem_openUnitOffset⟩
  invFun := ofOffset
  left_inv := ofOffset_toOffset
  right_inv K := Subtype.ext (toOffset_ofOffset K)
  continuous_toFun := (isOpenEmbedding_toOffset P).continuous.subtype_mk _
  continuous_invFun := by
    rw [(isOpenEmbedding_toOffset P).isInducing.continuous_iff]
    have hcomp : toOffset ∘ (ofOffset (P := P)) = Subtype.val :=
      funext toOffset_ofOffset
    rw [hcomp]
    exact continuous_subtypeVal

@[simp]
theorem toOffsetHomeomorph_apply [CompleteSpace E] (T : P.FredholmGroup) :
    (toOffsetHomeomorph P T : P.Carrier) = T.toOffset := by rfl

@[simp]
theorem toOffsetHomeomorph_symm_apply [CompleteSpace E] (K : P.openUnitOffset) :
    (toOffsetHomeomorph P).symm K = ofOffset K := by rfl

/-- Singleton Banach-manifold charted space on `GL_P(E)` induced by `toOffset`. -/
instance instChartedSpace [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) :
    ChartedSpace P.Carrier P.FredholmGroup :=
  (isOpenEmbedding_toOffset P).singletonChartedSpace

theorem chartAt_apply [CompleteSpace E] (a b : P.FredholmGroup) :
    chartAt P.Carrier a b = b.toOffset := by
  exact congrFun (Topology.IsOpenEmbedding.singletonChartedSpace_chartAt_eq
    (isOpenEmbedding_toOffset P)) b

theorem chartAt_source [CompleteSpace E] (a : P.FredholmGroup) :
    (chartAt P.Carrier a).source = Set.univ := by
  exact OpenPartialHomeomorph.singletonChartedSpace_chartAt_source
    (e := (isOpenEmbedding_toOffset P).toOpenPartialHomeomorph _)
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _)

/-- `GL_P(E)` is a `C^n` Banach manifold modeled on `P.Carrier` for every `n : ℕ∞ω`. -/
instance instIsManifold [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) (n : ℕ∞ω) :
    IsManifold 𝓘(𝕜, P.Carrier) n P.FredholmGroup :=
  (isOpenEmbedding_toOffset P).isManifold_singleton

/-- `GL_P(E)` is Hausdorff, via its open embedding into `P.Carrier`. -/
instance instT2Space [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) :
    T2Space P.FredholmGroup :=
  (isOpenEmbedding_toOffset P).t2Space

/-- The offset map `T ↦ T - I : GL_P(E) → P.Carrier` is continuous. -/
theorem continuous_toOffset [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) :
    Continuous (toOffset (P := P)) :=
  (isOpenEmbedding_toOffset P).continuous

/-- The offset map `T ↦ T - I : GL_P(E) → P.Carrier` is `C^n` for every `n : ℕ∞ω`. -/
theorem contMDiff_toOffset [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E) (n : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, P.Carrier) 𝓘(𝕜, P.Carrier) n (toOffset (P := P)) :=
  contMDiff_isOpenEmbedding (isOpenEmbedding_toOffset P)

/-- In the global chart induced by `toOffset`, the manifold derivative of `toOffset` at every
point `T ∈ GL_P(E)` is the identity operator on `P.Carrier`. -/
@[simp]
theorem mfderiv_toOffset [CompleteSpace E] (T : P.FredholmGroup) :
    mfderiv 𝓘(𝕜, P.Carrier) 𝓘(𝕜, P.Carrier) (toOffset (P := P)) T =
      ContinuousLinearMap.id 𝕜 P.Carrier := by
  have hEq : (toOffset (P := P)) = extChartAt 𝓘(𝕜, P.Carrier) T := by
    funext b
    simp [extChartAt]
  rw [hEq]
  exact mfderiv_extChartAt_self

private lemma isBoundedBilinearMap_mul_carrier (P : NormedPerturbationClass 𝕜 E) :
    IsBoundedBilinearMap 𝕜 (fun p : P.Carrier × P.Carrier ↦ p.1 * p.2) where
  add_left := right_distrib
  smul_left := smul_mul_assoc
  add_right := left_distrib
  smul_right := mul_smul_comm
  bound := ⟨1, one_pos, fun x y ↦ by rw [one_mul]; exact norm_mul_le x y⟩

private lemma contMDiff_mul_fredholmGroup [CompleteSpace E] (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ∞ω) :
    ContMDiff (𝓘(𝕜, P.Carrier).prod 𝓘(𝕜, P.Carrier)) 𝓘(𝕜, P.Carrier) n
      (fun x : P.FredholmGroup × P.FredholmGroup ↦ x.1 * x.2) := by
  have hopen := isOpenEmbedding_toOffset P
  have htoOffset := contMDiff_toOffset P n
  apply ContMDiff.of_comp_isOpenEmbedding hopen
  have hcomp : toOffset (P := P) ∘ (fun x : P.FredholmGroup × P.FredholmGroup ↦ x.1 * x.2) =
      (fun p : P.Carrier × P.Carrier ↦ p.1 + p.2 + p.1 * p.2) ∘
        (fun x : P.FredholmGroup × P.FredholmGroup ↦ (x.1.toOffset, x.2.toOffset)) := by
    funext x
    simp [toOffset_mul]
  rw [hcomp]
  have hpair : ContMDiff (𝓘(𝕜, P.Carrier).prod 𝓘(𝕜, P.Carrier)) 𝓘(𝕜, P.Carrier × P.Carrier) n
      (fun x : P.FredholmGroup × P.FredholmGroup ↦ (x.1.toOffset, x.2.toOffset)) :=
    (htoOffset.comp contMDiff_fst).prodMk_space (htoOffset.comp contMDiff_snd)
  refine ContMDiff.comp ?_ hpair
  rw [contMDiff_iff_contDiff]
  exact (contDiff_fst.add contDiff_snd).add (isBoundedBilinearMap_mul_carrier P).contDiff

end FredholmGroup

end NormedPerturbationClass

namespace BanachPerturbationClass

variable {𝕜 E}

/-- The Fredholm group `GL_P(E)` associated with a Banach perturbation class `P`. -/
abbrev FredholmGroup [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) : Type _ :=
  P.toNormedPerturbationClass.FredholmGroup

private def unitizationEmb [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    (K : P.Carrier) : WithLp 1 (Unitization 𝕜 P.Carrier) :=
  1 + WithLp.toLp 1 (K : Unitization 𝕜 P.Carrier)

private def unitizationProj [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    (u : WithLp 1 (Unitization 𝕜 P.Carrier)) : P.Carrier :=
  (WithLp.ofLp u).snd

private lemma unitizationEmb_mul_eq_one [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    {K L : P.Carrier} (h : K + L + K * L = 0) :
    unitizationEmb P K * unitizationEmb P L = 1 := by
  apply WithLp.ofLp_injective 1
  apply Unitization.ext
  · simp [unitizationEmb]
  · simp only [unitizationEmb, WithLp.unitization_mul, WithLp.ofLp_add,
      WithLp.unitization_ofLp_one, Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one,
      Unitization.fst_inr, add_zero, one_smul, Unitization.snd_add, Unitization.snd_one,
      Unitization.snd_inr, zero_add]
    rw [add_comm L K]
    exact h

private def unitizationUnit [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    (T : P.FredholmGroup) : (WithLp 1 (Unitization 𝕜 P.Carrier))ˣ where
  val := unitizationEmb P T.toOffset
  inv := unitizationEmb P (T⁻¹).toOffset
  val_inv := unitizationEmb_mul_eq_one P <| by
    rw [← NormedPerturbationClass.FredholmGroup.toOffset_mul, mul_inv_cancel,
      NormedPerturbationClass.FredholmGroup.toOffset_one]
  inv_val := unitizationEmb_mul_eq_one P <| by
    rw [← NormedPerturbationClass.FredholmGroup.toOffset_mul, inv_mul_cancel,
      NormedPerturbationClass.FredholmGroup.toOffset_one]

private lemma contMDiff_inv_fredholmGroup [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    (n : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, P.Carrier) 𝓘(𝕜, P.Carrier) n (fun x : P.FredholmGroup ↦ x⁻¹) := by
  let Q := P.toNormedPerturbationClass
  have hopen := NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset Q
  have htoOffset := NormedPerturbationClass.FredholmGroup.contMDiff_toOffset Q n
  apply ContMDiff.of_comp_isOpenEmbedding hopen
  let U := WithLp 1 (Unitization 𝕜 P.Carrier)
  have hemb : ContDiff 𝕜 n (unitizationEmb P) := by
    refine contDiff_const.add ?_
    let inrL : P.Carrier →L[𝕜] U := LinearMap.mkContinuous
      ((WithLp.linearEquiv 1 𝕜 (Unitization 𝕜 P.Carrier)).symm.toLinearMap.comp
        (Unitization.inrHom 𝕜 𝕜 P.Carrier))
      1 (fun K ↦ by
        change ‖WithLp.toLp 1 (K : Unitization 𝕜 P.Carrier)‖ ≤ 1 * ‖K‖
        rw [one_mul, WithLp.unitization_norm_inr])
    exact inrL.contDiff
  have hproj : ContDiff 𝕜 n (unitizationProj P) := by
    let projL : U →L[𝕜] P.Carrier := LinearMap.mkContinuous
      { toFun := unitizationProj P
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun u ↦ by
        rw [one_mul, WithLp.unitization_norm_def]
        exact le_add_of_nonneg_left (norm_nonneg _))
    exact projL.contDiff
  have hformula : NormedPerturbationClass.FredholmGroup.toOffset (P := Q) ∘
      (fun x : Q.FredholmGroup ↦ x⁻¹) =
      (fun K : P.Carrier ↦ unitizationProj P (Ring.inverse (unitizationEmb P K))) ∘
        NormedPerturbationClass.FredholmGroup.toOffset (P := Q) := by
    funext T
    simp only [Function.comp_apply]
    have hinv : Ring.inverse (unitizationEmb P T.toOffset) = unitizationEmb P (T⁻¹).toOffset := by
      change Ring.inverse ((unitizationUnit P T : Uˣ) : U) = ((unitizationUnit P T)⁻¹ : Uˣ)
      exact Ring.inverse_unit (unitizationUnit P T)
    rw [hinv]
    simp [unitizationProj, unitizationEmb]
  rw [hformula, ContMDiff]
  intro T
  refine ContMDiffAt.comp T ?_ (htoOffset T)
  rw [contMDiffAt_iff_contDiffAt]
  have hring : ContDiffAt 𝕜 n Ring.inverse (unitizationEmb P T.toOffset) :=
    contDiffAt_ringInverse (𝕜 := 𝕜) (n := n) (unitizationUnit P T)
  exact (hproj.contDiffAt.comp _ hring).comp _ hemb.contDiffAt

/-- The Banach-Lie group structure on `GL_P(E)` for any Banach perturbation class `P` on a Banach
space `E`. Multiplication is polynomial in `P.Carrier`, and inversion is analytic via the
`L¹`-unitization `WithLp 1 (Unitization 𝕜 P.Carrier)`. -/
instance instLieGroupFredholmGroup [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    (n : ℕ∞ω) :
    LieGroup 𝓘(𝕜, P.Carrier) n P.FredholmGroup where
  contMDiff_mul :=
    NormedPerturbationClass.FredholmGroup.contMDiff_mul_fredholmGroup P.toNormedPerturbationClass n
  contMDiff_inv := contMDiff_inv_fredholmGroup P n

end BanachPerturbationClass

end PerturbationClass

/-! ### Canonical examples of perturbation classes -/

section Examples

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The finite-rank bounded operators `F(E)` form a perturbation class on any Banach space `E`. -/
def finiteRankPerturbationClass (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    PerturbationClass 𝕜 E where
  toSubmodule :=
    { carrier := {T : E →L[𝕜] E | (T : E →ₗ[𝕜] E).HasFiniteRange}
      zero_mem' := by
        change (0 : E →ₗ[𝕜] E).HasFiniteRange
        rw [LinearMap.hasFiniteRange_iff_range, LinearMap.range_zero]
        exact Submodule.fg_bot
      add_mem' := fun {S T} hS hT ↦ by simpa using hS.add hT
      smul_mem' := fun c T hT ↦ by simpa using hT.smul c }
  finiteRank_le _ hT := hT
  comp_left_mem S {T} hT := by simpa [coe_comp] using hT.comp_left (S : E →ₗ[𝕜] E)
  comp_right_mem {T} S hT := by simpa [coe_comp] using hT.comp_right (S : E →ₗ[𝕜] E)
  isFredholm_add hT hK := hT.add_hasFiniteRange hK

@[simp]
theorem mem_finiteRankPerturbationClass_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} :
    T ∈ finiteRankPerturbationClass 𝕜 E ↔ (T : E →ₗ[𝕜] E).HasFiniteRange := by rfl

/-- The finite-rank operators `F(E)` as a normed perturbation class under the operator norm. -/
def finiteRankNormedPerturbationClass (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    NormedPerturbationClass 𝕜 E :=
  (finiteRankPerturbationClass 𝕜 E).toNormedPerturbationClass

/-- The underlying perturbation class of `finiteRankNormedPerturbationClass 𝕜 E` is
`finiteRankPerturbationClass 𝕜 E`. -/
@[simp]
theorem finiteRankNormedPerturbationClass_toPerturbationClass (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (finiteRankNormedPerturbationClass 𝕜 E).toPerturbationClass =
      finiteRankPerturbationClass 𝕜 E := by rfl

/-- The norm on `(finiteRankNormedPerturbationClass 𝕜 E).Carrier` is the operator norm. -/
@[simp]
theorem finiteRankNormedPerturbationClass_norm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : (finiteRankNormedPerturbationClass 𝕜 E).Carrier) :
    ‖x‖ = ‖x.toCLM‖ := by rfl

/-- The compact operators `K(E)` form a Banach perturbation class on any Banach space `E`. -/
def compactBanachPerturbationClass (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] : BanachPerturbationClass 𝕜 E :=
  BanachPerturbationClass.ofIsClosed
    { toSubmodule := compactOperator (RingHom.id 𝕜) E E
      finiteRank_le := fun _ hT ↦ hT.isCompactOperator
      comp_left_mem := fun S _ hT ↦ hT.clm_comp S
      comp_right_mem := fun S hT ↦ hT.comp_clm S
      isFredholm_add := fun hT hK ↦ hT.add_of_isCompactOperator hK }
    (isClosed_setOfPred_isCompactOperator (𝕜₁ := 𝕜) (𝕜₂ := 𝕜) (σ₁₂ := RingHom.id 𝕜)
      (M₁ := E) (M₂ := E))

@[simp]
theorem mem_compactBanachPerturbationClass_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {T : E →L[𝕜] E} :
    T ∈ (compactBanachPerturbationClass 𝕜 E).toPerturbationClass ↔ IsCompactOperator T := by rfl

@[simp]
theorem compactBanachPerturbationClass_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (x : (compactBanachPerturbationClass 𝕜 E).Carrier) :
    ‖x‖ = ‖x.toCLM‖ := by
  rw [NormedPerturbationClass.Carrier.norm_def]
  rfl

/-- The Schatten `q`-class `P_q(E)` (`1 ≤ q < ∞`) forms a Banach perturbation class on any
Hilbert space `E`. -/
def schattenBanachPerturbationClass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (q : ℝ) (hq : 1 ≤ q) : BanachPerturbationClass 𝕜 E where
  toSubmodule := ((TauCeti.OperatorIdealFamily.schatten 𝕜 q hq).operatorGauge E E).finiteSubmodule
  finiteRank_le T hT :=
    TauCeti.mem_schatten_of_finiteRank q hq
      (Module.Finite.iff_fg.2 (LinearMap.hasFiniteRange_iff_range.1 hT))
  comp_left_mem S _ hT :=
    (TauCeti.OperatorIdealFamily.schatten 𝕜 q hq).comp_left_mem_finiteSubmodule S hT
  comp_right_mem {T} S hT :=
    (TauCeti.OperatorIdealFamily.schatten 𝕜 q hq).comp_right_mem_finiteSubmodule hT S
  isFredholm_add {_ K} hT hK := by
    have hlt : (TauCeti.OperatorIdealFamily.schatten 𝕜 q hq).gauge K < (⊤ : ℝ≥0∞) := by
      rw [← TauCeti.OperatorIdealFamily.operatorGauge_apply]
      exact (TauCeti.OperatorGauge.mem_finiteSubmodule).1 hK
    exact hT.add_of_isCompactOperator (TauCeti.isCompactOperator_of_gauge_schatten_lt_top hq hlt)
  classNorm x := ‖(⟨x.val, x.property⟩ : TauCeti.SchattenEnd 𝕜 E q hq)‖
  classNorm_nonneg _ := norm_nonneg _
  classNorm_eq_zero x := by
    rw [norm_eq_zero]
    refine ⟨fun h ↦ Subtype.ext (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap h),
      fun h ↦ TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
        (congrArg Subtype.val h)⟩
  classNorm_add_le x y :=
      norm_add_le (⟨x.val, x.property⟩ : TauCeti.SchattenEnd 𝕜 E q hq) ⟨y.val, y.property⟩
  classNorm_smul c x := norm_smul c (⟨x.val, x.property⟩ : TauCeti.SchattenEnd 𝕜 E q hq)
  classNorm_mul_le x y := by
    let Φ := TauCeti.OperatorIdealFamily.schatten 𝕜 q hq
    have hop : ‖x.val‖ₑ ≤ Φ.gauge x.val := Φ.enorm_le_gauge x.val
    have hmul : Φ.gauge (x.val.comp y.val) ≤ Φ.gauge x.val * Φ.gauge y.val :=
      (Φ.gauge_comp_left_le x.val y.val).trans (by gcongr)
    have hne : ∀ z : (Φ.operatorGauge E E).finiteSubmodule, Φ.gauge z.val ≠ ⊤ := fun z ↦ by
      rw [← Φ.operatorGauge_apply]
      exact ((TauCeti.OperatorGauge.mem_finiteSubmodule).1 z.property).ne
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (hne x) (hne y)) hmul
    rw [ENNReal.toReal_mul] at htoReal
    simpa only [TauCeti.SchattenSpace.norm_def] using htoReal
  exists_opNorm_le := ⟨1, zero_le_one, fun x ↦ by
    rw [one_mul]
    exact TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le
      (⟨x.val, x.property⟩ : TauCeti.SchattenEnd 𝕜 E q hq)⟩
  complete u hu := by
    let v : ℕ → TauCeti.SchattenEnd 𝕜 E q hq := fun n ↦ ⟨(u n).val, (u n).property⟩
    have hCauchy : CauchySeq v := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hsub : (⟨(u m - u n).val, (u m - u n).property⟩ : TauCeti.SchattenEnd 𝕜 E q hq) =
          v m - v n :=
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective (by
          simp [v, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub])
      rw [dist_eq_norm, ← hsub]
      exact hN m hm n hn
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCauchy
    refine ⟨⟨x.toContinuousLinearMap, x.mem_finiteSubmodule⟩, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsub : (⟨(u n).val - x.toContinuousLinearMap,
        (u n - ⟨x.toContinuousLinearMap, x.mem_finiteSubmodule⟩).property⟩ :
        TauCeti.SchattenEnd 𝕜 E q hq) = v n - x :=
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective (by
        simp [v, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub])
    have hn' := hN n hn
    rw [dist_eq_norm, ← hsub] at hn'
    exact hn'

@[simp]
theorem mem_schattenBanachPerturbationClass_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {q : ℝ} {hq : 1 ≤ q} {T : E →L[𝕜] E} :
    T ∈ (schattenBanachPerturbationClass 𝕜 E q hq).toPerturbationClass ↔
      TauCeti.IsSchatten q hq T := by rfl

@[simp]
theorem schattenBanachPerturbationClass_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {q : ℝ} {hq : 1 ≤ q}
    (x : (schattenBanachPerturbationClass 𝕜 E q hq).Carrier) :
    ‖x‖ = ((TauCeti.OperatorIdealFamily.schatten 𝕜 q hq).gauge x.toCLM).toReal := by
  rw [NormedPerturbationClass.Carrier.norm_def]
  exact TauCeti.SchattenSpace.norm_def (⟨x.toCLM, x.mem⟩ : TauCeti.SchattenEnd 𝕜 E q hq)

/-- The strictly singular operators `S(E)` form a Banach perturbation class on any Banach space
`E`. -/
def strictlySingularBanachPerturbationClass (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] : BanachPerturbationClass 𝕜 E :=
  BanachPerturbationClass.ofIsClosed
    { toSubmodule :=
        { carrier := {T : E →L[𝕜] E | T.IsStrictlySingular}
          zero_mem' := isStrictlySingular_zero
          add_mem' := fun hS hT ↦ hS.add hT
          smul_mem' := fun c _ hT ↦ hT.smul c }
      finiteRank_le := fun _ hT ↦ hT.isCompactOperator.isStrictlySingular
      comp_left_mem := fun S _ hT ↦ hT.clm_comp S
      comp_right_mem := fun S hT ↦ hT.comp_clm S
      isFredholm_add := fun hT hK ↦ hT.add_of_isInessential hK.isInessential }
    isClosed_setOf_isStrictlySingular

@[simp]
theorem mem_strictlySingularBanachPerturbationClass_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E} :
    T ∈ (strictlySingularBanachPerturbationClass 𝕜 E).toPerturbationClass ↔
      T.IsStrictlySingular := by rfl

/-- The inessential operators `I(E)` form a Banach perturbation class on any Banach space `E`. -/
def inessentialBanachPerturbationClass (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] : BanachPerturbationClass 𝕜 E :=
  BanachPerturbationClass.ofIsClosed
    { toSubmodule :=
        { carrier := {T : E →L[𝕜] E | T.IsInessential}
          zero_mem' := isInessential_zero
          add_mem' := fun hS hT ↦ hS.add hT
          smul_mem' := fun c _ hT ↦ hT.smul c }
      finiteRank_le := fun _ hT ↦ hT.isCompactOperator.isInessential
      comp_left_mem := fun S _ hT ↦ hT.clm_comp S
      comp_right_mem := fun S hT ↦ hT.comp_clm S
      isFredholm_add := fun hT hK ↦ hT.add_of_isInessential hK }
    isClosed_setOf_isInessential

@[simp]
theorem mem_inessentialBanachPerturbationClass_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E} :
    T ∈ (inessentialBanachPerturbationClass 𝕜 E).toPerturbationClass ↔
      T.IsInessential := by rfl

end Examples

end ContinuousLinearMap
