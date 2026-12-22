/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.PerturbationClass
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import Mathlib.Topology.Order

/-!
# Flag Filtrations, Matricial Perturbation Classes, and Finite-Dimensional GL(∞)

This module develops flag filtrations of normed and Banach spaces, the induced matrix filtrations
of normed and Banach perturbation classes, and the associated finite-dimensional general linear
groups `GL(n)` and their inductive limit `GL(∞)`.

1. **Inductive limit topology on a countable union** (`Topology.InductiveLimitUnion`): given a
   family `S: ℕ+ → Set X` of subsets of a topological space `X`, equips `⋃ n: ℕ+, S n` with the
   final (inductive limit) topology coinduced by the step inclusions `S n → ⋃ k, S k`, characterized
   by the universal property `Continuous f ↔ ∀ n, Continuous (f ∘ ofStep S n)`.
2. **Flag filtrations** (`ContinuousLinearMap.DeltaFlag`, `ContinuousLinearMap.NatFlag`,
   `ContinuousLinearMap.sqDimSeq`): strictly increasing dense filtrations by finite-dimensional
   subspaces `E_n` of dimension `Δ n` paired with decreasing closed complements `E^{\infty - n}`.
   Every `Δ`-flag canonically induces commuting continuous projections `F.proj n` satisfying
   `F.proj m ∘ F.proj n = F.proj (min m n)`, forces `E` to be infinite-dimensional and separable,
   and arises naturally from any Schauder basis (`schauderNatFlag`) or Hilbert basis
   (`hilbertBasisNatFlag`).
3. **Induced matrix filtration and matricial perturbation classes** (`DeltaFlag.matrixProj`,
   `DeltaFlag.matrixSubmodule`, `DeltaFlag.matrixCompl`, `DeltaFlag.matrixDeltaFlag`,
   `BanachPerturbationClass.IsMatricial`): for a normed perturbation class `P` and a flag `F`,
   the sandwich projections `K ↦ P_n K P_n` decompose `P` into finite-dimensional matrix subspaces
   `M(n) ≃ End(E_n)` of dimension `(Δ n)^2` (hence `n^2` for a `NatFlag`) and decreasing closed
   complements `M^{\infty - n}`. A Banach perturbation class is matricial if and only if
   `⋃ n, M(n)` is dense in `P.Carrier` for some `NatFlag`.
4. **Finite-dimensional general linear groups `GL(n)` and `GL(∞)`** (`DeltaFlag.finiteGLSubgroup`,
   `DeltaFlag.finiteGLInf`, `DeltaFlag.finiteGLInfIncl`): subgroups
   `GL(n) = {T ∈ GL_P(E) | T - I ∈ M(n)}` of operators preserving `E_n` and fixing `E^{\infty - n}`
   pointwise, together with their inductive limit `GL(∞)` and canonical continuous injection
   `GL(∞) → GL_P(E)`.

## Main declarations

* `Topology.InductiveLimitUnion`, `Topology.InductiveLimitUnion.ofStep`,
  `Topology.InductiveLimitUnion.continuous_iff`, `Topology.InductiveLimitUnion.valContinuousMap`
* `ContinuousLinearMap.sqDimSeq`, `ContinuousLinearMap.DeltaFlag`, `ContinuousLinearMap.NatFlag`,
  `ContinuousLinearMap.DeltaFlag.proj`, `ContinuousLinearMap.DeltaFlag.proj_comp_proj`,
  `ContinuousLinearMap.DeltaFlag.not_finiteDimensional`,
  `ContinuousLinearMap.DeltaFlag.separableSpace`
* `ContinuousLinearMap.schauderNatFlag`, `ContinuousLinearMap.hilbertBasisNatFlag`
* `ContinuousLinearMap.DeltaFlag.matrixProj`, `ContinuousLinearMap.DeltaFlag.matrixSubmodule`,
  `ContinuousLinearMap.DeltaFlag.matrixCompl`, `ContinuousLinearMap.DeltaFlag.matrixSubmoduleEquiv`,
  `ContinuousLinearMap.DeltaFlag.finrank_matrixSubmodule`,
  `ContinuousLinearMap.DeltaFlag.matrixDeltaFlag`
* `ContinuousLinearMap.BanachPerturbationClass.IsMatricial`,
  `ContinuousLinearMap.BanachPerturbationClass.isMatricial_iff_dense`,
  `ContinuousLinearMap.BanachPerturbationClass.isMatricial_of_tendsto_matrixProj`
* `ContinuousLinearMap.DeltaFlag.finiteGLSubgroup`, `ContinuousLinearMap.DeltaFlag.finiteGLInf`,
  `ContinuousLinearMap.DeltaFlag.finiteGLInfIncl`

Standard theory of Banach flags, direct-limit topologies, and finite-dimensional approximations of
Fredholm groups following K. K. Mukherjea, *Cohomology theory for Banach manifolds*, J. Math.
Mech. 19 (1970), 731–744, and K. D. Elworthy and A. J. Tromba, *Differential structures and
Fredholm maps on Banach manifolds*, Proc. Sympos. Pure Math. XV, AMS (1970), pp. 45–94. Exposition:
*:
  `Topology.InductiveLimitUnion`, `Topology.InductiveLimitUnion.continuous_iff`,
  `Topology.InductiveLimitUnion.valContinuousMap`, `Topology.InductiveLimitUnion.continuous_lift`.
*
: `DeltaFlag`, `NatFlag`, `DeltaFlag.proj`,
  `DeltaFlag.proj_comp_proj`, `DeltaFlag.not_finiteDimensional`, `DeltaFlag.separableSpace`.
* `schauderNatFlag`, `hilbertBasisNatFlag`,
  `schauderNatFlag_proj`, `hilbertBasisNatFlag_compl_eq_orthogonal`.
*
: `DeltaFlag.matrixProj`,
  `DeltaFlag.matrixSubmodule`, `DeltaFlag.matrixCompl`, `DeltaFlag.matrixSubmoduleEquiv`,
  `DeltaFlag.finrank_matrixSubmodule`, `DeltaFlag.matrixDeltaFlag`,
  `BanachPerturbationClass.IsMatricial`, `BanachPerturbationClass.isMatricial_iff_dense`,
  `BanachPerturbationClass.isMatricial_of_tendsto_matrixProj`.
*
: `DeltaFlag.finiteGLSubgroup`,
  `DeltaFlag.mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl`, `DeltaFlag.finiteGLInf`,
  `DeltaFlag.finiteGLInfIncl`, `DeltaFlag.finiteGLInfIncl_injective`,
  `DeltaFlag.range_finiteGLInfIncl`.

## References

* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology

/-! ### Inductive limit topology on a countable union -/

namespace Topology

/-- The underlying set `⋃ n : ℕ+, S n` equipped with the inductive limit (final) topology
coinduced by the step inclusions `S n → ⋃ k : ℕ+, S k`. -/
structure InductiveLimitUnion {X : Type*} (S : ℕ+ → Set X) where
  /-- The underlying point in the ambient space `X`. -/
  val : X
  /-- Membership of `val` in the countable union `⋃ n : ℕ+, S n`. -/
  mem : val ∈ ⋃ n : ℕ+, S n

namespace InductiveLimitUnion

variable {X : Type*}

@[ext]
theorem ext {S : ℕ+ → Set X} {x y : InductiveLimitUnion S} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Canonical inclusion of the `n`-th step `S n` into the inductive limit union. -/
def ofStep (S : ℕ+ → Set X) (n : ℕ+) (x : S n) : InductiveLimitUnion S :=
  ⟨x.val, Set.mem_iUnion.2 ⟨n, x.property⟩⟩

@[simp]
theorem ofStep_val {S : ℕ+ → Set X} (n : ℕ+) (x : S n) : (ofStep S n x).val = x.val := by rfl

theorem ofStep_injective (S : ℕ+ → Set X) (n : ℕ+) : Function.Injective (ofStep S n) := by
  intro x y h
  exact Subtype.ext (congrArg InductiveLimitUnion.val h)

theorem val_injective (S : ℕ+ → Set X) :
    Function.Injective (val : InductiveLimitUnion S → X) :=
  fun _ _ h ↦ ext h

theorem range_val (S : ℕ+ → Set X) :
    Set.range (val : InductiveLimitUnion S → X) = ⋃ n : ℕ+, S n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.mem
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The inductive limit (final) topology on `InductiveLimitUnion S`, given by the supremum of the
topologies coinduced by the step inclusions `ofStep S n`. -/
instance instTopologicalSpace [TopologicalSpace X] (S : ℕ+ → Set X) :
    TopologicalSpace (InductiveLimitUnion S) :=
  ⨆ n : ℕ+, TopologicalSpace.coinduced (ofStep S n) inferInstance

theorem isOpen_iff [TopologicalSpace X] {S : ℕ+ → Set X} {U : Set (InductiveLimitUnion S)} :
    IsOpen U ↔ ∀ n : ℕ+, IsOpen (ofStep S n ⁻¹' U) := by
  change @IsOpen _ (⨆ n : ℕ+, TopologicalSpace.coinduced (ofStep S n) inferInstance) U ↔ _
  rw [isOpen_iSup_iff]
  rfl

theorem isClosed_iff [TopologicalSpace X] {S : ℕ+ → Set X} {F : Set (InductiveLimitUnion S)} :
    IsClosed F ↔ ∀ n : ℕ+, IsClosed (ofStep S n ⁻¹' F) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

/-- Universal property of the inductive limit topology: a map out of `InductiveLimitUnion S` is
continuous if and only if its restriction to every step `S n` is continuous. -/
theorem continuous_iff [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {S : ℕ+ → Set X}
    {f : InductiveLimitUnion S → Y} :
    Continuous f ↔ ∀ n : ℕ+, Continuous (f ∘ ofStep S n) := by
  change @Continuous _ _ (⨆ n : ℕ+, TopologicalSpace.coinduced (ofStep S n) inferInstance) _ f ↔ _
  rw [continuous_iSup_dom]
  simp only [continuous_coinduced_dom]

theorem continuous_ofStep [TopologicalSpace X] (S : ℕ+ → Set X) (n : ℕ+) :
    Continuous (ofStep S n) :=
  continuous_iff.1 continuous_id n

theorem continuous_val [TopologicalSpace X] (S : ℕ+ → Set X) :
    Continuous (val : InductiveLimitUnion S → X) :=
  continuous_iff.2 fun _ ↦ continuous_subtypeVal

/-- The canonical continuous inclusion `InductiveLimitUnion S → X` into the ambient space. -/
def valContinuousMap [TopologicalSpace X] (S : ℕ+ → Set X) : C(InductiveLimitUnion S, X) :=
  ⟨val, continuous_val S⟩

@[simp]
theorem valContinuousMap_apply [TopologicalSpace X] {S : ℕ+ → Set X}
    (x : InductiveLimitUnion S) :
    valContinuousMap S x = x.val := by rfl

instance instT2Space [TopologicalSpace X] [T2Space X] (S : ℕ+ → Set X) :
    T2Space (InductiveLimitUnion S) :=
  T2Space.of_injective_continuous (val_injective S) (continuous_val S)

/-- Functoriality criterion for continuity of a map between inductive limit unions: it suffices
that each step `S n` maps continuously into some target step `T m`. -/
theorem continuous_lift [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {S : ℕ+ → Set X} {T : ℕ+ → Set Y} {g : InductiveLimitUnion S → InductiveLimitUnion T}
    (hg : ∀ n : ℕ+, ∃ (m : ℕ+) (hm : ∀ x : S n, (g (ofStep S n x)).val ∈ T m),
      Continuous (fun x : S n ↦ (⟨(g (ofStep S n x)).val, hm x⟩ : T m))) :
    Continuous g := by
  rw [continuous_iff]
  intro n
  obtain ⟨m, hm, hcont⟩ := hg n
  have hcomp :
      g ∘ ofStep S n = ofStep T m ∘ fun x : S n ↦ (⟨(g (ofStep S n x)).val, hm x⟩ : T m) := by
    funext x
    exact ext rfl
  rw [hcomp]
  exact (continuous_ofStep T m).comp hcont

end InductiveLimitUnion

end Topology

/-! ### Flag filtrations of normed spaces -/

namespace ContinuousLinearMap

/-- The quadratic dimension sequence `n ↦ n^2` for induced matrix filtrations. -/
def sqDimSeq : ℕ+ → ℕ := fun n ↦ (n : ℕ) ^ 2

@[simp]
theorem sqDimSeq_apply (n : ℕ+) : sqDimSeq n = (n : ℕ) ^ 2 := by rfl

theorem strictMono_sqDimSeq : StrictMono sqDimSeq := by
  intro m n h
  simp only [sqDimSeq_apply]
  exact Nat.pow_lt_pow_left h (by decide)

section DeltaFlag

variable (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A `Δ`-flag on a normed space `E` over `𝕜` is a strictly increasing sequence of
finite-dimensional subspaces `E_n` of dimension `Δ n` whose union is dense in `E`, paired with a
decreasing sequence of closed topological complements `E^{\infty - n}`. -/
structure DeltaFlag (Δ : ℕ+ → ℕ) where
  /-- The dimension sequence `Δ` is strictly increasing. -/
  strictMono : StrictMono Δ
  /-- The increasing filtration of finite-dimensional subspaces `E_n`. -/
  subspace : ℕ+ → Submodule 𝕜 E
  /-- Each subspace `E_n` is finite-dimensional. -/
  finiteDimensional : ∀ n, FiniteDimensional 𝕜 (subspace n)
  /-- The dimension of `E_n` equals `Δ n`. -/
  finrank_subspace : ∀ n, Module.finrank 𝕜 (subspace n) = Δ n
  /-- Successive inclusion `E_n ≤ E_{n+1}`. -/
  mono_subspace : ∀ n, subspace n ≤ subspace (n + 1)
  /-- Density of the union `⋃ n, E_n` in `E`. -/
  dense_iUnion : Dense (⋃ n : ℕ+, (subspace n : Set E))
  /-- The decreasing sequence of closed complements `E^{\infty - n}`. -/
  compl : ℕ+ → Submodule 𝕜 E
  /-- Each complement `E^{\infty - n}` is closed in `E`. -/
  isClosed_compl : ∀ n, IsClosed (compl n : Set E)
  /-- `E_n` and `E^{\infty - n}` are complementary subspaces of `E`. -/
  isCompl : ∀ n, IsCompl (subspace n) (compl n)
  /-- Antitonicity `E^{\infty - (n+1)} ≤ E^{\infty - n}`. -/
  anti_compl : ∀ n, compl (n + 1) ≤ compl n

/-- A standard flag (`ℕ`-flag) on `E`, with `dim E_n = n`. -/
abbrev NatFlag := DeltaFlag 𝕜 E (fun n : ℕ+ ↦ (n : ℕ))

namespace DeltaFlag

variable {𝕜 E} {Δ : ℕ+ → ℕ}

instance instFiniteDimensionalSubspace (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) :
    FiniteDimensional 𝕜 (F.subspace n) :=
  F.finiteDimensional n

theorem subspace_mono (F : DeltaFlag 𝕜 E Δ) {m n : ℕ+} (h : m ≤ n) :
    F.subspace m ≤ F.subspace n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (m : ℕ) ≤ (n : ℕ) from h)
  induction k generalizing n with
  | zero =>
    have hmn : m = n := PNat.eq (by omega)
    subst hmn
    exact le_rfl
  | succ k ih =>
    have hpos : 0 < (m : ℕ) + k := by have := m.pos; omega
    let p : ℕ+ := ⟨(m : ℕ) + k, hpos⟩
    have hp : p + 1 = n := PNat.eq (by change (m : ℕ) + k + 1 = (n : ℕ); omega)
    have hmp : m ≤ p := show (m : ℕ) ≤ (m : ℕ) + k by omega
    rw [← hp]
    exact (ih hmp rfl).trans (F.mono_subspace p)

theorem compl_anti (F : DeltaFlag 𝕜 E Δ) {m n : ℕ+} (h : m ≤ n) :
    F.compl n ≤ F.compl m := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (m : ℕ) ≤ (n : ℕ) from h)
  induction k generalizing n with
  | zero =>
    have hmn : m = n := PNat.eq (by omega)
    subst hmn
    exact le_rfl
  | succ k ih =>
    have hpos : 0 < (m : ℕ) + k := by have := m.pos; omega
    let p : ℕ+ := ⟨(m : ℕ) + k, hpos⟩
    have hp : p + 1 = n := PNat.eq (by change (m : ℕ) + k + 1 = (n : ℕ); omega)
    have hmp : m ≤ p := show (m : ℕ) ≤ (m : ℕ) + k by omega
    rw [← hp]
    exact (F.anti_compl p).trans (ih hmp rfl)

theorem isClosed_subspace (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) :
    IsClosed (F.subspace n : Set E) :=
  (F.subspace n).isClosed_of_finiteDimensional

/-- At every level `n`, `F.subspace n` and `F.compl n` are topological complements in `E`. -/
theorem isTopCompl (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) :
    Submodule.IsTopCompl (F.subspace n) (F.compl n) :=
  (Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional
    (F.isCompl n).symm (F.isClosed_compl n)).symm

/-- The continuous linear projection `P_n : E →L[𝕜] E` onto `F.subspace n` along `F.compl n`. -/
def proj (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) : E →L[𝕜] E :=
  (F.subspace n).projectionL (F.compl n) (F.isTopCompl n)

@[simp]
theorem proj_apply_mem (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) {x : E} (hx : x ∈ F.subspace n) :
    F.proj n x = x :=
  Submodule.projectionL_apply_left (F.isTopCompl n) ⟨x, hx⟩

@[simp]
theorem proj_apply_compl (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) {x : E} (hx : x ∈ F.compl n) :
    F.proj n x = 0 :=
  Submodule.projectionL_apply_right (F.isTopCompl n) ⟨x, hx⟩

theorem proj_mem_subspace (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) (x : E) :
    F.proj n x ∈ F.subspace n :=
  Submodule.projectionL_apply_mem (F.isTopCompl n) x

theorem sub_proj_mem_compl (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) (x : E) :
    x - F.proj n x ∈ F.compl n := by
  have hEq : x - F.proj n x =
      (F.compl n).projectionL (F.subspace n) (F.isTopCompl n).symm x :=
    (Submodule.projectionL_eq_self_sub_projectionL (F.isTopCompl n) x).symm
  rw [hEq]
  exact Submodule.projectionL_apply_mem (F.isTopCompl n).symm x

theorem proj_eq_self_iff (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) {x : E} :
    F.proj n x = x ↔ x ∈ F.subspace n :=
  Submodule.projectionL_eq_self_iff (F.isTopCompl n) x

theorem proj_eq_zero_iff (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) {x : E} :
    F.proj n x = 0 ↔ x ∈ F.compl n :=
  Submodule.projectionL_apply_eq_zero_iff (F.isTopCompl n)

theorem range_proj (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) :
    (F.proj n).range = F.subspace n :=
  Submodule.range_projectionL (F.isTopCompl n)

theorem ker_proj (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) :
    (F.proj n).ker = F.compl n :=
  Submodule.ker_projectionL (F.isTopCompl n)

/-- The flag projections form a commuting family satisfying `P_m ∘ P_n = P_{min(m, n)}`. -/
theorem proj_comp_proj (F : DeltaFlag 𝕜 E Δ) (m n : ℕ+) :
    (F.proj m).comp (F.proj n) = F.proj (min m n) := by
  ext x
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn, ContinuousLinearMap.comp_apply]
    have hsub : x - F.proj n x ∈ F.compl m :=
      F.compl_anti hmn (F.sub_proj_mem_compl n x)
    have hzero : F.proj m (x - F.proj n x) = 0 := F.proj_apply_compl m hsub
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  · rw [min_eq_right hnm, ContinuousLinearMap.comp_apply]
    exact F.proj_apply_mem m (F.subspace_mono hnm (F.proj_mem_subspace n x))

theorem proj_idem (F : DeltaFlag 𝕜 E Δ) (n : ℕ+) :
    (F.proj n).comp (F.proj n) = F.proj n := by
  simpa using F.proj_comp_proj n n

/-- Any normed space admitting a `Δ`-flag is infinite-dimensional. -/
theorem not_finiteDimensional (F : DeltaFlag 𝕜 E Δ) : ¬ FiniteDimensional 𝕜 E := by
  intro hfin
  let f : ℕ → ℕ := fun k ↦ Δ ⟨k + 1, Nat.succ_pos k⟩
  have hf : StrictMono f := fun a b hab ↦ F.strictMono (show (⟨a + 1, _⟩ : ℕ+) < ⟨b + 1, _⟩ by
    change a + 1 < b + 1; omega)
  let d : ℕ := Module.finrank 𝕜 E
  let n : ℕ+ := ⟨d + 2, Nat.succ_pos _⟩
  have h1 : d + 1 ≤ Δ n := hf.id_le (d + 1)
  have h2 : Δ n ≤ d := by
    rw [← F.finrank_subspace n]
    exact Submodule.finrank_le (F.subspace n)
  omega

/-- Any normed space admitting a `Δ`-flag is separable. -/
theorem separableSpace (F : DeltaFlag 𝕜 E Δ) : TopologicalSpace.SeparableSpace E := by
  have hstep : ∀ n : ℕ+, ∃ D : Set E, D.Countable ∧ (F.subspace n : Set E) ⊆ closure D := by
    intro n
    have : ProperSpace (F.subspace n) := FiniteDimensional.proper 𝕜 (F.subspace n)
    obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (F.subspace n)
    refine ⟨Subtype.val '' S, hSc.image _, fun x hx ↦ ?_⟩
    have hmem : (⟨x, hx⟩ : F.subspace n) ∈ closure S := hSd ⟨x, hx⟩
    exact image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x, hx⟩, hmem, rfl⟩
  choose D hDc hDsub using hstep
  refine ⟨⟨⋃ n : ℕ+, D n, Set.countable_iUnion hDc, fun x ↦ ?_⟩⟩
  have hsub : (⋃ n : ℕ+, (F.subspace n : Set E)) ⊆ closure (⋃ n : ℕ+, D n) := by
    refine Set.iUnion_subset fun n ↦ (hDsub n).trans (closure_mono (Set.subset_iUnion D n))
  exact closure_minimal hsub isClosed_closure (F.dense_iUnion x)

end DeltaFlag

end DeltaFlag

/-! ### Flags induced by Schauder and Hilbert bases -/

section BasisFlags

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma isIdempotentElem_schauderProj (b : SchauderBasis 𝕜 E) (n : ℕ) :
    IsIdempotentElem (b.proj n) := by
  change (b.proj n).comp (b.proj n) = b.proj n
  ext x
  change b.proj n (b.proj n x) = b.proj n x
  rw [b.proj_comp, min_self]

/-- The canonical `NatFlag` on `E` induced by a Schauder basis `b`, with `n`-th subspace the range
of `b.proj n` and `n`-th complement its kernel. -/
def schauderNatFlag (b : SchauderBasis 𝕜 E) : NatFlag 𝕜 E where
  strictMono _ _ h := h
  subspace n := (b.proj (n : ℕ)).range
  finiteDimensional n := by
    change FiniteDimensional 𝕜 (b.proj (n : ℕ)).toLinearMap.range
    rw [b.range_proj_eq_span]
    exact FiniteDimensional.span_of_finite 𝕜 ((Finset.range (n : ℕ)).finite_toSet.image b)
  finrank_subspace n := b.finrank_range_proj (n : ℕ)
  mono_subspace n := by
    rintro y ⟨x, rfl⟩
    refine ⟨b.proj (n : ℕ) x, ?_⟩
    change b.proj ((n : ℕ) + 1) (b.proj (n : ℕ) x) = b.proj (n : ℕ) x
    rw [b.proj_comp, min_eq_right (Nat.le_succ (n : ℕ))]
  dense_iUnion x := by
    have hlim : Tendsto (fun k : ℕ ↦ b.proj (k + 1) x) atTop (𝓝 x) :=
      (b.tendsto_proj x).comp (tendsto_add_atTop_nat 1)
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
    exact Set.mem_iUnion.2 ⟨⟨k + 1, Nat.succ_pos k⟩, ⟨x, rfl⟩⟩
  compl n := (b.proj (n : ℕ)).ker
  isClosed_compl n := (b.proj (n : ℕ)).isClosed_ker
  isCompl n :=
    (ContinuousLinearMap.IsIdempotentElem.isTopCompl
      (isIdempotentElem_schauderProj b (n : ℕ))).isCompl
  anti_compl n := by
    intro x hx
    change b.proj (n : ℕ) x = 0
    have hx' : b.proj ((n : ℕ) + 1) x = 0 := hx
    have hcomp := b.proj_comp (n : ℕ) ((n : ℕ) + 1) x
    rw [min_eq_left (Nat.le_succ (n : ℕ)), hx', map_zero] at hcomp
    exact hcomp.symm

@[simp]
theorem schauderNatFlag_subspace (b : SchauderBasis 𝕜 E) (n : ℕ+) :
    (schauderNatFlag b).subspace n = (b.proj (n : ℕ)).range := by rfl

@[simp]
theorem schauderNatFlag_compl (b : SchauderBasis 𝕜 E) (n : ℕ+) :
    (schauderNatFlag b).compl n = (b.proj (n : ℕ)).ker := by rfl

theorem schauderNatFlag_proj (b : SchauderBasis 𝕜 E) (n : ℕ+) :
    (schauderNatFlag b).proj n = b.proj (n : ℕ) := by
  ext x
  have h1 : b.proj (n : ℕ) x ∈ (schauderNatFlag b).subspace n := ⟨x, rfl⟩
  have h2 : x - b.proj (n : ℕ) x ∈ (schauderNatFlag b).compl n := by
    change b.proj (n : ℕ) (x - b.proj (n : ℕ) x) = 0
    rw [map_sub, b.proj_comp, min_self, sub_self]
  have hdec : x = b.proj (n : ℕ) x + (x - b.proj (n : ℕ) x) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hdec]
  rw [map_add, DeltaFlag.proj_apply_mem _ _ h1, DeltaFlag.proj_apply_compl _ _ h2, add_zero]

end BasisFlags

section HilbertBasisFlag

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The canonical `NatFlag` on an inner product (or Hilbert) space induced by a countable
`HilbertBasis ℕ 𝕜 E`. -/
def hilbertBasisNatFlag (b : HilbertBasis ℕ 𝕜 E) : NatFlag 𝕜 E :=
  schauderNatFlag b.toSchauderBasis

@[simp]
theorem hilbertBasisNatFlag_subspace (b : HilbertBasis ℕ 𝕜 E) (n : ℕ+) :
    (hilbertBasisNatFlag b).subspace n = (b.toSchauderBasis.proj (n : ℕ)).range := by rfl

@[simp]
theorem hilbertBasisNatFlag_compl (b : HilbertBasis ℕ 𝕜 E) (n : ℕ+) :
    (hilbertBasisNatFlag b).compl n = (b.toSchauderBasis.proj (n : ℕ)).ker := by rfl

theorem hilbertBasisNatFlag_proj (b : HilbertBasis ℕ 𝕜 E) (n : ℕ+) :
    (hilbertBasisNatFlag b).proj n = b.toSchauderBasis.proj (n : ℕ) :=
  schauderNatFlag_proj b.toSchauderBasis n

theorem hilbertBasisNatFlag_compl_eq_orthogonal (b : HilbertBasis ℕ 𝕜 E) (n : ℕ+) :
    (hilbertBasisNatFlag b).compl n = ((hilbertBasisNatFlag b).subspace n)ᗮ := by
  ext x
  rw [hilbertBasisNatFlag_compl, hilbertBasisNatFlag_subspace]
  have hspan :
      (b.toSchauderBasis.proj (n : ℕ)).range =
        Submodule.span 𝕜 (b '' ↑(Finset.range (n : ℕ))) := by
    simpa [HilbertBasis.toSchauderBasis] using b.toSchauderBasis.range_proj_eq_span (n : ℕ)
  rw [hspan, Submodule.mem_orthogonal]
  constructor
  · intro hx u hu
    have hx' : b.toSchauderBasis.proj (n : ℕ) x = 0 := hx
    refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by
      rw [inner_add_left, hy, hz, add_zero]) (fun c y _ hy ↦ by
      rw [inner_smul_left, hy, mul_zero]) hu
    rintro _ ⟨i, hi, rfl⟩
    have hcoord := congrArg (inner 𝕜 (b i)) hx'
    rw [inner_zero_right, SchauderBasis.proj_apply, inner_sum] at hcoord
    have hsum :
        ∑ j ∈ Finset.range (n : ℕ),
          inner 𝕜 (b i) (b.toSchauderBasis.coord j x • b.toSchauderBasis j) =
          inner 𝕜 (b i) x := by
      rw [Finset.sum_eq_single i]
      · simp only [HilbertBasis.toSchauderBasis, innerSL_apply_apply, inner_smul_right]
        rw [(orthonormal_iff_ite.1 b.orthonormal) i i]
        simp
      · intro j _ hji
        simp only [HilbertBasis.toSchauderBasis, innerSL_apply_apply, inner_smul_right]
        rw [b.orthonormal.2 hji.symm, mul_zero]
      · intro hi'
        exact absurd (Finset.mem_coe.1 hi) hi'
    rw [hsum] at hcoord
    exact hcoord
  · intro horth
    change b.toSchauderBasis.proj (n : ℕ) x = 0
    rw [SchauderBasis.proj_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hmem : b i ∈ Submodule.span 𝕜 (b '' ↑(Finset.range (n : ℕ))) :=
      Submodule.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩
    have hzero : inner 𝕜 (b i) x = 0 := horth (b i) hmem
    simp [HilbertBasis.toSchauderBasis, innerSL_apply_apply, hzero]

end HilbertBasisFlag

/-! ### Induced matrix filtration and matricial perturbation classes -/

namespace DeltaFlag

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {Δ : ℕ+ → ℕ}

/-- The `n`-th matrix compression projection `K ↦ P_n ∘ K ∘ P_n` on `P.Carrier`. -/
def matrixProj (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    P.Carrier →L[𝕜] P.Carrier :=
  P.sandwichL (F.proj n) (F.proj n)

@[simp]
theorem toCLM_matrixProj (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+)
    (K : P.Carrier) :
    (F.matrixProj P n K).toCLM = ((F.proj n).comp K.toCLM).comp (F.proj n) :=
  P.toCLM_sandwichL (F.proj n) (F.proj n) K

theorem matrixProj_comp_matrixProj (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (m n : ℕ+) :
    (F.matrixProj P m).comp (F.matrixProj P n) = F.matrixProj P (min m n) := by
  change (P.sandwichL (F.proj m) (F.proj m)).comp (P.sandwichL (F.proj n) (F.proj n)) =
    P.sandwichL (F.proj (min m n)) (F.proj (min m n))
  rw [← P.sandwichL_comp, F.proj_comp_proj m n, F.proj_comp_proj n m, min_comm n m]

theorem matrixProj_idem (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    (F.matrixProj P n).comp (F.matrixProj P n) = F.matrixProj P n := by
  simpa using F.matrixProj_comp_matrixProj P n n

/-- The `n`-th finite-dimensional matrix subspace `M(n) = im(K ↦ P_n K P_n) ⊆ P.Carrier`. -/
def matrixSubmodule (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    Submodule 𝕜 P.Carrier :=
  LinearMap.range (F.matrixProj P n).toLinearMap

/-- The `n`-th complementary subspace `M^{\infty - n} = ker(K ↦ P_n K P_n) ⊆ P.Carrier`. -/
def matrixCompl (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    Submodule 𝕜 P.Carrier :=
  LinearMap.ker (F.matrixProj P n).toLinearMap

theorem mem_matrixSubmodule_iff_proj (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) {K : P.Carrier} :
    K ∈ F.matrixSubmodule P n ↔ F.matrixProj P n K = K := by
  constructor
  · rintro ⟨L, rfl⟩
    exact congrArg (fun f : P.Carrier →L[𝕜] P.Carrier ↦ f L) (F.matrixProj_idem P n)
  · intro hK
    exact ⟨K, hK⟩

theorem mem_matrixCompl_iff_proj (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) {K : P.Carrier} :
    K ∈ F.matrixCompl P n ↔ F.matrixProj P n K = 0 := by rfl

/-- Characterization of `M(n)`: an operator `K ∈ P` lies in `M(n)` if and only if it maps
`F.subspace n` into itself and vanishes on `F.compl n`. -/
theorem mem_matrixSubmodule_iff (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) {K : P.Carrier} :
    K ∈ F.matrixSubmodule P n ↔
      (∀ x ∈ F.subspace n, K.toCLM x ∈ F.subspace n) ∧ (∀ y ∈ F.compl n, K.toCLM y = 0) := by
  rw [F.mem_matrixSubmodule_iff_proj P n]
  constructor
  · intro hK
    have hpt : ∀ v : E, F.proj n (K.toCLM (F.proj n v)) = K.toCLM v := fun v ↦ by
      have hv := congrArg (fun T : P.Carrier ↦ T.toCLM v) hK
      simpa using hv
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← hpt x]
      exact F.proj_mem_subspace n _
    · rw [← hpt y, F.proj_apply_compl n hy, map_zero, map_zero]
  · rintro ⟨hsub, hcompl⟩
    apply NormedPerturbationClass.Carrier.ext
    ext v
    rw [toCLM_matrixProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hv : K.toCLM (v - F.proj n v) = 0 := hcompl _ (F.sub_proj_mem_compl n v)
    rw [map_sub, sub_eq_zero] at hv
    rw [F.proj_apply_mem n (hsub _ (F.proj_mem_subspace n v)), ← hv]

theorem matrixSubmodule_mono (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    {m n : ℕ+} (h : m ≤ n) :
    F.matrixSubmodule P m ≤ F.matrixSubmodule P n := by
  intro K hK
  rw [F.mem_matrixSubmodule_iff_proj P m] at hK
  rw [F.mem_matrixSubmodule_iff_proj P n]
  have hcomp := congrArg (fun f : P.Carrier →L[𝕜] P.Carrier ↦ f K)
    (F.matrixProj_comp_matrixProj P n m)
  rw [ContinuousLinearMap.comp_apply, min_eq_right h, hK] at hcomp
  exact hcomp

theorem mono_matrixSubmodule (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    F.matrixSubmodule P n ≤ F.matrixSubmodule P (n + 1) :=
  F.matrixSubmodule_mono P (show (n : ℕ) ≤ (n : ℕ) + 1 by omega)

theorem isClosed_matrixCompl (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    IsClosed (F.matrixCompl P n : Set P.Carrier) :=
  (F.matrixProj P n).isClosed_ker

theorem isTopCompl_matrixSubmodule_matrixCompl (F : DeltaFlag 𝕜 E Δ)
    (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    Submodule.IsTopCompl (F.matrixSubmodule P n) (F.matrixCompl P n) :=
  ContinuousLinearMap.IsIdempotentElem.isTopCompl (f := F.matrixProj P n) (F.matrixProj_idem P n)

theorem isCompl_matrixSubmodule_matrixCompl (F : DeltaFlag 𝕜 E Δ)
    (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    IsCompl (F.matrixSubmodule P n) (F.matrixCompl P n) :=
  (F.isTopCompl_matrixSubmodule_matrixCompl P n).isCompl

theorem matrixCompl_anti (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    {m n : ℕ+} (h : m ≤ n) :
    F.matrixCompl P n ≤ F.matrixCompl P m := by
  intro K hK
  rw [F.mem_matrixCompl_iff_proj P n] at hK
  rw [F.mem_matrixCompl_iff_proj P m]
  have hcomp := congrArg (fun f : P.Carrier →L[𝕜] P.Carrier ↦ f K)
    (F.matrixProj_comp_matrixProj P m n)
  rw [ContinuousLinearMap.comp_apply, min_eq_left h, hK, map_zero] at hcomp
  exact hcomp.symm

theorem anti_matrixCompl (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    F.matrixCompl P (n + 1) ≤ F.matrixCompl P n :=
  F.matrixCompl_anti P (show (n : ℕ) ≤ (n : ℕ) + 1 by omega)

private def matrixSubmoduleInvOp (F : DeltaFlag 𝕜 E Δ) (n : ℕ+)
    (A : F.subspace n →ₗ[𝕜] F.subspace n) : E →L[𝕜] E :=
  (F.subspace n).subtypeL.comp
    (A.toContinuousLinearMap.comp ((F.subspace n).projectionOntoL (F.compl n) (F.isTopCompl n)))

private lemma matrixSubmoduleInvOp_mem (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) (A : F.subspace n →ₗ[𝕜] F.subspace n) :
    matrixSubmoduleInvOp F n A ∈ P.toSubmodule := by
  apply P.finiteRank_le
  rw [LinearMap.hasFiniteRange_iff_range]
  have hle : (matrixSubmoduleInvOp F n A).toLinearMap.range ≤ F.subspace n := by
    rintro _ ⟨v, rfl⟩
    exact (A ((F.subspace n).projectionOntoL (F.compl n) (F.isTopCompl n) v)).property
  have hfin : FiniteDimensional 𝕜 (matrixSubmoduleInvOp F n A).toLinearMap.range :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact (Module.Finite.iff_fg).1 hfin

/-- The canonical linear equivalence `M(n) ≃ₗ[𝕜] End_𝕜(E_n)` restricting `K ∈ M(n)` to
`F.subspace n`. -/
def matrixSubmoduleEquiv (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    F.matrixSubmodule P n ≃ₗ[𝕜] (F.subspace n →ₗ[𝕜] F.subspace n) where
  toFun K :=
    { toFun := fun x ↦ ⟨K.val.toCLM x,
        ((F.mem_matrixSubmodule_iff P n).1 K.property).1 x x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add K.val.toCLM x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul K.val.toCLM c x.val) }
  map_add' K₁ K₂ := by
    ext x
    rfl
  map_smul' c K := by
    ext x
    rfl
  invFun A :=
    ⟨⟨matrixSubmoduleInvOp F n A, matrixSubmoduleInvOp_mem F P n A⟩, by
      rw [F.mem_matrixSubmodule_iff P n]
      refine ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩
      · exact (A ((F.subspace n).projectionOntoL (F.compl n) (F.isTopCompl n) x)).property
      · change ((A ((F.subspace n).projectionOntoL (F.compl n) (F.isTopCompl n) y) :
          F.subspace n) : E) = 0
        rw [Submodule.projectionOntoL_apply_right (F.isTopCompl n) ⟨y, hy⟩,
          map_zero, ZeroMemClass.coe_zero]⟩
  left_inv K := by
    apply Subtype.ext
    apply NormedPerturbationClass.Carrier.ext
    ext v
    change K.val.toCLM ((F.subspace n).projectionOntoL (F.compl n) (F.isTopCompl n) v : E) =
      K.val.toCLM v
    rw [Submodule.coe_projectionOntoL_apply]
    have hcomp := ((F.mem_matrixSubmodule_iff P n).1 K.property).2 _ (F.sub_proj_mem_compl n v)
    rw [map_sub, sub_eq_zero] at hcomp
    exact hcomp.symm
  right_inv A := by
    ext x
    change ((A ((F.subspace n).projectionOntoL (F.compl n) (F.isTopCompl n) x) :
      F.subspace n) : E) = (A x : E)
    rw [Submodule.projectionOntoL_apply_left (F.isTopCompl n) x]

@[simp]
theorem matrixSubmoduleEquiv_apply (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) (K : F.matrixSubmodule P n) (x : F.subspace n) :
    (F.matrixSubmoduleEquiv P n K x : E) = K.val.toCLM x := by rfl

theorem finiteDimensional_matrixSubmodule (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) :
    FiniteDimensional 𝕜 (F.matrixSubmodule P n) :=
  (F.matrixSubmoduleEquiv P n).symm.finiteDimensional

theorem finrank_matrixSubmodule_eq_sq (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) :
    Module.finrank 𝕜 (F.matrixSubmodule P n) = (Δ n) ^ 2 := by
  rw [(F.matrixSubmoduleEquiv P n).finrank_eq, Module.finrank_linearMap, F.finrank_subspace n, sq]

theorem finrank_matrixSubmodule (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    Module.finrank 𝕜 (F.matrixSubmodule P n) = (n : ℕ) ^ 2 :=
  F.finrank_matrixSubmodule_eq_sq P n

/-- Given a `NatFlag` `F` on `E` whose induced matrix subspaces `M(n)` have dense union in
`P.Carrier`, assemble the induced `sqDimSeq`-flag on `P.Carrier`. -/
def matrixDeltaFlag (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (hdense : Dense (⋃ n : ℕ+, (F.matrixSubmodule P n : Set P.Carrier))) :
    DeltaFlag 𝕜 P.Carrier sqDimSeq where
  strictMono := strictMono_sqDimSeq
  subspace := F.matrixSubmodule P
  finiteDimensional := F.finiteDimensional_matrixSubmodule P
  finrank_subspace := F.finrank_matrixSubmodule P
  mono_subspace := F.mono_matrixSubmodule P
  dense_iUnion := hdense
  compl := F.matrixCompl P
  isClosed_compl := F.isClosed_matrixCompl P
  isCompl := F.isCompl_matrixSubmodule_matrixCompl P
  anti_compl := F.anti_matrixCompl P

@[simp]
theorem matrixDeltaFlag_subspace (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (hdense : Dense (⋃ n : ℕ+, (F.matrixSubmodule P n : Set P.Carrier))) (n : ℕ+) :
    (F.matrixDeltaFlag P hdense).subspace n = F.matrixSubmodule P n := by rfl

@[simp]
theorem matrixDeltaFlag_compl (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (hdense : Dense (⋃ n : ℕ+, (F.matrixSubmodule P n : Set P.Carrier))) (n : ℕ+) :
    (F.matrixDeltaFlag P hdense).compl n = F.matrixCompl P n := by rfl

theorem matrixDeltaFlag_proj (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E)
    (hdense : Dense (⋃ n : ℕ+, (F.matrixSubmodule P n : Set P.Carrier))) (n : ℕ+) :
    (F.matrixDeltaFlag P hdense).proj n = F.matrixProj P n := by
  ext K
  have h1 : F.matrixProj P n K ∈ (F.matrixDeltaFlag P hdense).subspace n := ⟨K, rfl⟩
  have h2 : K - F.matrixProj P n K ∈ (F.matrixDeltaFlag P hdense).compl n := by
    rw [matrixDeltaFlag_compl, F.mem_matrixCompl_iff_proj P n, map_sub]
    have hidem := congrArg (fun f : P.Carrier →L[𝕜] P.Carrier ↦ f K) (F.matrixProj_idem P n)
    rw [ContinuousLinearMap.comp_apply] at hidem
    rw [hidem, sub_self]
  have hdec : K = F.matrixProj P n K + (K - F.matrixProj P n K) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hdec]
  rw [map_add, DeltaFlag.proj_apply_mem _ _ h1, DeltaFlag.proj_apply_compl _ _ h2, add_zero]

end DeltaFlag

namespace BanachPerturbationClass

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A Banach perturbation class `P` on `E` is *matricial* if there exist a `NatFlag` `F` on `E`
and a `sqDimSeq`-flag `G` on `P.Carrier` whose `n`-th subspace coincides with `F.matrixSubmodule`
for every `n : ℕ+`. -/
def IsMatricial [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) : Prop :=
  ∃ F : NatFlag 𝕜 E, ∃ G : DeltaFlag 𝕜 P.Carrier sqDimSeq,
    ∀ n : ℕ+, G.subspace n = F.matrixSubmodule P.toNormedPerturbationClass n

/-- A Banach perturbation class is matricial if and only if the union of the matrix subspaces
`M(n)` induced by some `NatFlag` is dense in `P.Carrier`. -/
theorem isMatricial_iff_dense [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E) :
    P.IsMatricial ↔
      ∃ F : NatFlag 𝕜 E,
        Dense (⋃ n : ℕ+, (F.matrixSubmodule P.toNormedPerturbationClass n : Set P.Carrier)) := by
  constructor
  · rintro ⟨F, G, hG⟩
    refine ⟨F, ?_⟩
    have hEq : (⋃ n : ℕ+, (G.subspace n : Set P.Carrier)) =
        ⋃ n : ℕ+, (F.matrixSubmodule P.toNormedPerturbationClass n : Set P.Carrier) := by
      congr 1
      funext n
      rw [hG n]
    rw [← hEq]
    exact G.dense_iUnion
  · rintro ⟨F, hdense⟩
    exact ⟨F, F.matrixDeltaFlag P.toNormedPerturbationClass hdense, fun _ ↦ rfl⟩

/-- Strong convergence `P_n K P_n → K` in `P.Carrier` for all `K ∈ P` implies that `P` is
matricial. -/
theorem isMatricial_of_tendsto_matrixProj [CompleteSpace E] (P : BanachPerturbationClass 𝕜 E)
    (F : NatFlag 𝕜 E)
    (hlim : ∀ K : P.Carrier,
      Tendsto (fun n : ℕ+ ↦ F.matrixProj P.toNormedPerturbationClass n K) atTop (𝓝 K)) :
    P.IsMatricial := by
  rw [P.isMatricial_iff_dense]
  refine ⟨F, fun K ↦ ?_⟩
  refine mem_closure_of_tendsto (hlim K) (Filter.Eventually.of_forall fun n ↦ ?_)
  exact Set.mem_iUnion.2 ⟨n, ⟨K, rfl⟩⟩

end BanachPerturbationClass

/-! ### Finite-dimensional general linear groups `GL(n)` and `GL(∞)` -/

namespace DeltaFlag

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {Δ : ℕ+ → ℕ}

/-- The `n`-th finite-dimensional general linear subgroup `GL(n) ⊆ GL_P(E)`, consisting of
invertible operators `T ∈ GL_P(E)` with offset `T - I ∈ M(n)`. -/
def finiteGLSubgroup (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    Subgroup P.FredholmGroup where
  carrier := {T : P.FredholmGroup | T.toOffset ∈ F.matrixSubmodule P n}
  one_mem' := by
    change (1 : P.FredholmGroup).toOffset ∈ F.matrixSubmodule P n
    rw [NormedPerturbationClass.FredholmGroup.toOffset_one]
    exact (F.matrixSubmodule P n).zero_mem
  mul_mem' {S T} hS hT := by
    change (S * T).toOffset ∈ F.matrixSubmodule P n
    rw [NormedPerturbationClass.FredholmGroup.toOffset_mul]
    have hmul : S.toOffset * T.toOffset ∈ F.matrixSubmodule P n := by
      rw [F.mem_matrixSubmodule_iff P n]
      have hS' := (F.mem_matrixSubmodule_iff P n).1 hS
      have hT' := (F.mem_matrixSubmodule_iff P n).1 hT
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [NormedPerturbationClass.Carrier.toCLM_mul, ContinuousLinearMap.comp_apply]
        exact hS'.1 _ (hT'.1 x hx)
      · rw [NormedPerturbationClass.Carrier.toCLM_mul, ContinuousLinearMap.comp_apply,
          hT'.2 y hy, map_zero]
    exact (F.matrixSubmodule P n).add_mem ((F.matrixSubmodule P n).add_mem hS hT) hmul
  inv_mem' {T} hT := by
    change T⁻¹.toOffset ∈ F.matrixSubmodule P n
    have hT' := (F.mem_matrixSubmodule_iff P n).1 hT
    have hmaps : ∀ x ∈ F.subspace n, (T.toUnit : E →L[𝕜] E) x ∈ F.subspace n := fun x hx ↦ by
      have hsub : (T.toUnit : E →L[𝕜] E) x - x ∈ F.subspace n := by
        simpa using hT'.1 x hx
      simpa [sub_add_cancel] using (F.subspace n).add_mem hsub hx
    have hfix : ∀ y ∈ F.compl n, (T.toUnit : E →L[𝕜] E) y = y := fun y hy ↦ by
      have h0 : (T.toUnit : E →L[𝕜] E) y - y = 0 := by
        simpa using hT'.2 y hy
      exact sub_eq_zero.1 h0
    let f : F.subspace n →ₗ[𝕜] F.subspace n :=
      { toFun := fun z ↦ ⟨(T.toUnit : E →L[𝕜] E) z.val, hmaps z.val z.property⟩
        map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add _ z₁.val z₂.val)
        map_smul' := fun c z ↦ Subtype.ext (map_smul _ c z.val) }
    have hfinj : Function.Injective f := by
      intro z₁ z₂ hz
      have hval : (T.toUnit : E →L[𝕜] E) z₁.val = (T.toUnit : E →L[𝕜] E) z₂.val :=
        congrArg Subtype.val hz
      have hinv := congrArg (fun v ↦ ((T.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) v) hval
      have hleft : ∀ v : E,
          ((T.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ((T.toUnit : E →L[𝕜] E) v) = v := fun v ↦
        congrArg (fun u : E →L[𝕜] E ↦ u v) T.toUnit.inv_mul
      rw [hleft, hleft] at hinv
      exact Subtype.ext hinv
    have hfsurj : Function.Surjective f := LinearMap.injective_iff_surjective.1 hfinj
    rw [F.mem_matrixSubmodule_iff P n]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hfsurj ⟨x, hx⟩
      have hzx : (T.toUnit : E →L[𝕜] E) z.val = x := congrArg Subtype.val hz
      have hinvx : ((T.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x = z.val := by
        rw [← hzx]
        exact congrArg (fun u : E →L[𝕜] E ↦ u z.val) T.toUnit.inv_mul
      have hsub : ((T.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) x - x ∈ F.subspace n := by
        rw [hinvx]
        exact (F.subspace n).sub_mem z.property hx
      simpa using hsub
    · have hinvy : ((T.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) y = y := by
        conv_lhs => rw [← hfix y hy]
        exact congrArg (fun u : E →L[𝕜] E ↦ u y) T.toUnit.inv_mul
      have hsub : ((T.toUnit⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) y - y = 0 := by
        rw [hinvy, sub_self]
      simpa using hsub

@[simp]
theorem mem_finiteGLSubgroup_iff (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (n : ℕ+) {T : P.FredholmGroup} :
    T ∈ F.finiteGLSubgroup P n ↔ T.toOffset ∈ F.matrixSubmodule P n := by rfl

/-- Characterization of `GL(n)` as the subgroup `GL(E, E_n, E^{\infty - n})` of invertible
operators preserving `E_n` and acting as the identity on `E^{\infty - n}`. -/
theorem mem_finiteGLSubgroup_iff_mapsTo_and_eq_on_compl (F : DeltaFlag 𝕜 E Δ)
    (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) {T : P.FredholmGroup} :
    T ∈ F.finiteGLSubgroup P n ↔
      (∀ x ∈ F.subspace n, (T.toUnit : E →L[𝕜] E) x ∈ F.subspace n) ∧
        (∀ y ∈ F.compl n, (T.toUnit : E →L[𝕜] E) y = y) := by
  rw [F.mem_finiteGLSubgroup_iff P n, F.mem_matrixSubmodule_iff P n]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hsub : (T.toUnit : E →L[𝕜] E) x - x ∈ F.subspace n := by simpa using h1 x hx
      simpa [sub_add_cancel] using (F.subspace n).add_mem hsub hx
    · exact sub_eq_zero.1 (by simpa using h2 y hy)
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · simpa using (F.subspace n).sub_mem (h1 x hx) hx
    · simp [h2 y hy]

theorem finiteGLSubgroup_mono_of_le (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    {m n : ℕ+} (h : m ≤ n) :
    F.finiteGLSubgroup P m ≤ F.finiteGLSubgroup P n :=
  fun _ hT ↦ F.matrixSubmodule_mono P h hT

theorem finiteGLSubgroup_mono (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    F.finiteGLSubgroup P n ≤ F.finiteGLSubgroup P (n + 1) :=
  fun _ hT ↦ F.mono_matrixSubmodule P n hT

theorem finiteGLSubgroup_eq_preimage_toOffset (F : DeltaFlag 𝕜 E Δ)
    (P : NormedPerturbationClass 𝕜 E) (n : ℕ+) :
    (F.finiteGLSubgroup P n : Set P.FredholmGroup) =
      NormedPerturbationClass.FredholmGroup.toOffset ⁻¹'
        (F.matrixSubmodule P n : Set P.Carrier) := by rfl

/-- The inductive limit `GL(∞) = ⋃ n : ℕ+, GL(n)` equipped with the direct-limit topology
coinduced by the finite-dimensional subgroups `GL(n)`. -/
abbrev finiteGLInf (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) : Type _ :=
  Topology.InductiveLimitUnion (fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup))

/-- The canonical continuous inclusion `GL(∞) → GL_P(E)`. -/
def finiteGLInfIncl (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) :
    C(F.finiteGLInf P, P.FredholmGroup) :=
  Topology.InductiveLimitUnion.valContinuousMap _

@[simp]
theorem finiteGLInfIncl_apply (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E)
    (x : F.finiteGLInf P) :
    F.finiteGLInfIncl P x = x.val := by rfl

theorem finiteGLInfIncl_injective (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) :
    Function.Injective (F.finiteGLInfIncl P) :=
  Topology.InductiveLimitUnion.val_injective _

theorem range_finiteGLInfIncl (F : DeltaFlag 𝕜 E Δ) (P : NormedPerturbationClass 𝕜 E) :
    Set.range (F.finiteGLInfIncl P) = ⋃ n : ℕ+, (F.finiteGLSubgroup P n : Set P.FredholmGroup) :=
  Topology.InductiveLimitUnion.range_val _

end DeltaFlag

end ContinuousLinearMap
