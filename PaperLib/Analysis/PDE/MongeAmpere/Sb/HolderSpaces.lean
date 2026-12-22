/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder

/-!
# Domain `C^{k,α}` Hölder spaces on closures of open sets

This file constructs the Banach space `PaperLib.PDE.DomainCkHolderSpace k α U F` of `C^k` maps on
an open set `U ⊆ E` whose iterated Fréchet derivatives through order `k` extend continuously to
`closure U` with the `k`-th derivative `α`-Hölder on `closure U`.

Setting `α = 0` gives the Banach space `C^k(closure U)` up to norm equivalence. On bounded convex
open sets `U` with finite-dimensional `E, F`, we prove:

* `PaperLib.PDE.DomainCkHolderSpace.instCompleteSpace`: completeness when `F` is complete.
* `PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn`: construction from classical `C^k(U)` functions
  with bounded derivatives and `α`-Hölder `k`-th derivative (`α > 0`).
* `PaperLib.PDE.DomainCkHolderSpace.ofContDiffOnSucc`: construction from `C^{k+1}(U)` functions
  with bounded derivatives through order `k + 1` (covering `C^5 ↪ C^{4,β}` and `C^3 ↪ C^{2,β}`).
* `PaperLib.PDE.DomainCkHolderSpace.isCompactOperator_inclusionExponentL`: compact embedding
  `C^{k,β}(closure U) ↪ C^{k,γ}(closure U)` for `γ < β`.
* `PaperLib.PDE.DomainCkHolderSpace.isCompactOperator_inclusionOrderL`: compact embedding
  `C^{k+1,α}(closure U) ↪ C^{k,γ}(closure U)` for `γ < 1` (including `γ = 0`).
* `PaperLib.PDE.DomainCkHolderSpace.zeroBoundarySubmodule`: the closed subspace of functions
  vanishing on `frontier U`.
* `PaperLib.PDE.holderOnWith_interpolate_of_le`: Hölder seminorm interpolation on arbitrary subsets.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter Metric Set Topology
open TauCeti (HolderSpace)
open scoped ENNReal NNReal BoundedContinuousFunction

section Helpers

/-- Every finite-dimensional multilinear operator space `E [×i]→L[ℝ] F` is finite-dimensional. -/
theorem finiteDimensional_continuousMultilinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (i : ℕ) :
    FiniteDimensional ℝ (E [×i]→L[ℝ] F) := by
  induction i with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ i ih =>
    have hclm : FiniteDimensional ℝ (E →L[ℝ] (E [×i]→L[ℝ] F)) :=
      Module.Finite.of_surjective
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E [×i]→L[ℝ] F)).toLinearMap
        (fun f ↦ ⟨f.toLinearMap, rfl⟩)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) F).symm.toLinearEquiv
      |>.finiteDimensional

/-- **Hölder seminorm interpolation on a set**: if `‖f x‖ ≤ M` and `HolderOnWith K β f s` with
`0 < β` and `γ ≤ β`, then `f` is `γ`-Hölder on `s` with constant
`K ^ (γ / β) * (2 * M) ^ (1 - γ / β)`. -/
theorem holderOnWith_interpolate_of_le {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {s : Set X} {f : X → Y} {M K : ℝ≥0} {γ β : ℝ≥0}
    (hβ : 0 < β) (hγβ : γ ≤ β) (hM : ∀ x ∈ s, ‖f x‖₊ ≤ M) (hK : HolderOnWith K β f s) :
    HolderOnWith (K ^ ((γ / β : ℝ≥0) : ℝ) * (2 * M) ^ ((1 - γ / β : ℝ≥0) : ℝ)) γ f s := by
  have h₀ : HolderOnWith (2 * M) 0 f s := by
    intro x hx y hy
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, eDist_eq_eNorm_sub]
    calc ‖f x - f y‖ₑ ≤ ‖f x‖ₑ + ‖f y‖ₑ := eNorm_sub_le
      _ ≤ (M : ℝ≥0∞) + (M : ℝ≥0∞) := add_le_add (ENNReal.coe_le_coe.2 (hM x hx))
          (ENNReal.coe_le_coe.2 (hM y hy))
      _ = ((2 * M : ℝ≥0) : ℝ≥0∞) := by
          push_cast
          ring
  have hθ : γ / β + (1 - γ / β) = 1 :=
    add_tsub_cancel_of_le (div_le_one_of_le₀ hγβ β.coe_nonneg)
  have hexp : β * (γ / β) + 0 * (1 - γ / β) = γ := by
    rw [zero_mul, add_zero, mul_div_cancel₀ _ hβ.ne']
  have h := hK.interpolate h₀ hθ
  rwa [hexp] at h

/-- The open set `U` sits as a dense subset of its closure `closure U`. -/
theorem dense_open_in_closure {E : Type*} [TopologicalSpace E] (s : Set E) :
    Dense {y : closure s | (y : E) ∈ s} := by
  rw [dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [mem_univ, iff_true]
  rw [_root_.mem_closure_iff]
  intro o ho hxo
  obtain ⟨u, hu, rfl⟩ := isOpen_induced_iff.1 ho
  obtain ⟨z, hzu, hzs⟩ := _root_.mem_closure_iff.1 hx u hu hxo
  exact ⟨⟨z, subset_closure hzs⟩, hzu, hzs⟩

private theorem mem_of_dense_isClosed {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : Dense s) (ht : IsClosed t) (h : s ⊆ t) (x : X) : x ∈ t :=
  closure_minimal h ht (by rw [hs.closure_eq]; exact mem_univ x)

/-- Extend a uniformly continuous function on `s` into a complete space to a continuous function on
`closure s`. -/
def extendToClosure {E G : Type*} [MetricSpace E] [MetricSpace G]
    (s : Set E) (g : E → G) : closure s → G :=
  (dense_open_in_closure s).extend (fun y : {y : closure s | (y : E) ∈ s} ↦ g y.val.val)

theorem uniformContinuous_extendToClosure {E G : Type*} [MetricSpace E] [MetricSpace G]
    [CompleteSpace G] {s : Set E} {g : E → G} (hg : UniformContinuousOn g s) :
    UniformContinuous (extendToClosure s g) := by
  refine (dense_open_in_closure s).uniformContinuous_extend ?_
  rw [uniformContinuousOn_iff_restrict] at hg
  let e : {y : closure s | (y : E) ∈ s} → s := fun y ↦ ⟨y.val.val, y.property⟩
  have he : UniformContinuous e :=
    (uniformContinuous_subtypeVal.comp uniformContinuous_subtypeVal).subtype_mk _
  exact hg.comp he

theorem extendToClosure_apply_of_mem {E G : Type*} [MetricSpace E] [MetricSpace G]
    {s : Set E} {g : E → G} (hg : UniformContinuousOn g s)
    {x : E} (hx : x ∈ s) :
    extendToClosure s g ⟨x, subset_closure hx⟩ = g x := by
  have hg' : UniformContinuous (fun y : {y : closure s | (y : E) ∈ s} ↦ g y.val.val) := by
    rw [uniformContinuousOn_iff_restrict] at hg
    let e : {y : closure s | (y : E) ∈ s} → s := fun y ↦ ⟨y.val.val, y.property⟩
    have he : UniformContinuous e :=
      (uniformContinuous_subtypeVal.comp uniformContinuous_subtypeVal).subtype_mk _
    exact hg.comp he
  exact (dense_open_in_closure s).extend_of_ind hg' ⟨⟨x, subset_closure hx⟩, hx⟩

theorem norm_extendToClosure_le {E G : Type*} [MetricSpace E] [NormedAddCommGroup G]
    [CompleteSpace G] {s : Set E} {g : E → G} (hg : UniformContinuousOn g s) {M : ℝ}
    (hM : ∀ x ∈ s, ‖g x‖ ≤ M) (y : closure s) :
    ‖extendToClosure s g y‖ ≤ M := by
  have hclosed : IsClosed {z : closure s | ‖extendToClosure s g z‖ ≤ M} :=
    isClosed_le (continuous_norm.comp (uniformContinuous_extendToClosure hg).continuous)
      continuous_const
  exact mem_of_dense_isClosed (dense_open_in_closure s) hclosed
    (fun z hz ↦ by
      change ‖extendToClosure s g z‖ ≤ M
      have hzeq : z = ⟨z.val, subset_closure hz⟩ := rfl
      rw [hzeq, extendToClosure_apply_of_mem hg hz]
      exact hM z.val hz) y

theorem holderWith_extendToClosure {E G : Type*} [MetricSpace E] [MetricSpace G]
    [CompleteSpace G] {s : Set E} {g : E → G} {K α : ℝ≥0}
    (hg : UniformContinuousOn g s) (hK : HolderOnWith K α g s) :
    HolderWith K α (extendToClosure s g) := by
  intro y₁ y₂
  have hdense : Dense ({y : closure s | (y : E) ∈ s} ×ˢ {y : closure s | (y : E) ∈ s}) :=
    (dense_open_in_closure s).prod (dense_open_in_closure s)
  have hcont : Continuous (extendToClosure s g) :=
    (uniformContinuous_extendToClosure hg).continuous
  have hclosed : IsClosed {p : closure s × closure s |
      dist (extendToClosure s g p.1) (extendToClosure s g p.2) ≤
        (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)} :=
    isClosed_le
      (continuous_dist.comp ((hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd)))
      (continuous_const.mul ((Real.continuous_rpow_const α.coe_nonneg).comp
        (continuous_dist.comp (continuous_fst.prodMk continuous_snd))))
  have hdist : dist (extendToClosure s g y₁) (extendToClosure s g y₂) ≤
      (K : ℝ) * dist y₁ y₂ ^ (α : ℝ) :=
    mem_of_dense_isClosed hdense hclosed (fun p ⟨ha, hb⟩ ↦ by
      change dist (extendToClosure s g p.1) (extendToClosure s g p.2) ≤
        (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)
      have h1 : p.1 = ⟨p.1.val, subset_closure ha⟩ := rfl
      have h2 : p.2 = ⟨p.2.val, subset_closure hb⟩ := rfl
      rw [h1, h2, extendToClosure_apply_of_mem hg ha, extendToClosure_apply_of_mem hg hb]
      exact hK.dist_le ha hb) (y₁, y₂)
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (extendToClosure s g y₁) (extendToClosure s g y₂))
      ≤ ENNReal.ofReal ((K : ℝ) * dist y₁ y₂ ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hdist
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (dist y₁ y₂) ^ (α : ℝ) := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

end Helpers

section DomainCkHolderSpace

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local `NormedAddCommGroup` instance on bounded continuous fields over `closure U`. -/
local instance DomainCkHolderSpace.instNormedAddCommGroupBCF
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens E) (m : ℕ) :
    NormedAddCommGroup (closure (U : Set E) →ᵇ (E [×m]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedSpace ℝ` instance on bounded continuous derivative fields over `closure U`. -/
local instance DomainCkHolderSpace.instNormedSpaceBCF
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens E) (m : ℕ) :
    NormedSpace ℝ (closure (U : Set E) →ᵇ (E [×m]→L[ℝ] F)) :=
  inferInstance

/-- Zero-extension of a bounded continuous field on `closure U` to the ambient space `E`. -/
@[expose] def ckExtendZero {G : Type*} [NormedAddCommGroup G] (U : TopologicalSpace.Opens E)
    (g : closure (U : Set E) →ᵇ G) (x : E) : G := by
  classical
  exact if hx : x ∈ closure (U : Set E) then g ⟨x, hx⟩ else 0

omit [NormedSpace ℝ E] in
@[simp]
theorem ckExtendZero_of_mem {G : Type*} [NormedAddCommGroup G] (U : TopologicalSpace.Opens E)
    (g : closure (U : Set E) →ᵇ G) {x : E} (hx : x ∈ closure (U : Set E)) :
    ckExtendZero U g x = g ⟨x, hx⟩ := by
  classical
  simp only [ckExtendZero, hx, ↓reduceDIte]

omit [NormedSpace ℝ E] in
@[simp]
theorem ckExtendZero_zero {G : Type*} [NormedAddCommGroup G] (U : TopologicalSpace.Opens E) :
    ckExtendZero U (0 : closure (U : Set E) →ᵇ G) = fun _ ↦ 0 := by
  classical
  ext x
  by_cases hx : x ∈ closure (U : Set E)
  · simp only [ckExtendZero, hx, ↓reduceDIte, FunLike.coe_zero, Pi.zero_apply]
  · simp only [ckExtendZero, hx, ↓reduceDIte]

omit [NormedSpace ℝ E] in
@[simp]
theorem ckExtendZero_add {G : Type*} [NormedAddCommGroup G] (U : TopologicalSpace.Opens E)
    (f g : closure (U : Set E) →ᵇ G) :
    ckExtendZero U (f + g) = ckExtendZero U f + ckExtendZero U g := by
  classical
  ext x
  by_cases hx : x ∈ closure (U : Set E)
  · simp only [ckExtendZero, hx, ↓reduceDIte, FunLike.coe_add, Pi.add_apply]
  · simp only [ckExtendZero, hx, ↓reduceDIte, Pi.add_apply, add_zero]

omit [NormedSpace ℝ E] in
@[simp]
theorem ckExtendZero_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : TopologicalSpace.Opens E) (c : ℝ) (f : closure (U : Set E) →ᵇ G) :
    ckExtendZero U (c • f) = c • ckExtendZero U f := by
  classical
  ext x
  by_cases hx : x ∈ closure (U : Set E)
  · simp only [ckExtendZero, hx, ↓reduceDIte, FunLike.coe_smul, Pi.smul_apply]
  · simp only [ckExtendZero, hx, ↓reduceDIte, Pi.smul_apply, smul_zero]

/-- The Banach space `C^{k,α}(closure U, F)` of `C^k` maps on the open set `U` whose iterated
Fréchet derivatives through order `k` extend continuously to `closure U`, with the `k`-th
derivative `α`-Hölder on `closure U`. Its norm is `∑_{i ≤ k} ‖D^i f‖_∞ + [D^k f]_α`. -/
@[expose] def DomainCkHolderSpace (k : ℕ) (α : ℝ≥0)
    (U : TopologicalSpace.Opens E) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Type _ :=
  let field (i : Fin (k + 1)) :
      WithLp 1 ((PiLp 1 fun i : Fin k ↦ closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)) ×
        HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F)) →L[ℝ]
        (closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)) :=
    Fin.lastCases (motive := fun i : Fin (k + 1) ↦ WithLp 1
        ((PiLp 1 fun i : Fin k ↦ closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)) ×
          HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F)) →L[ℝ]
        (closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)))
      (HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
      (fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)) i
  let graph : Submodule ℝ (WithLp 1
      ((PiLp 1 fun i : Fin k ↦ closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)) ×
        HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F))) :=
    { carrier := {J | ∀ (j : Fin k) (x : E) (hx : x ∈ (U : Set E)),
        HasFDerivAt (ckExtendZero U (field j.castSucc J))
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
            (field j.succ J ⟨x, subset_closure hx⟩)) x}
      zero_mem' := fun j x hx ↦ by
        simp only [map_zero, ckExtendZero_zero, FunLike.coe_zero, Pi.zero_apply]
        exact hasFDerivAt_const (x := x) (c := (0 : E [×j]→L[ℝ] F))
      add_mem' := fun {J K} hJ hK j x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hJ hK ⊢
        rw [map_add, ckExtendZero_add, map_add, FunLike.coe_add, Pi.add_apply, map_add]
        exact (hJ j x hx).add (hK j x hx)
      smul_mem' := fun c {J} hJ j x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hJ ⊢
        rw [map_smul, ckExtendZero_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, map_smul]
        exact (hJ j x hx).const_smul c }
  graph

namespace DomainCkHolderSpace

private abbrev Jet (k : ℕ) (α : ℝ≥0) (U : TopologicalSpace.Opens E) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] := WithLp 1
  ((PiLp 1 fun i : Fin k ↦ closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)) ×
    HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F))

section API

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {α : ℝ≥0} {U : TopologicalSpace.Opens E}

private def fieldL (i : Fin (k + 1)) :
    Jet k α U F →L[ℝ] (closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)) :=
  Fin.lastCases (motive := fun i : Fin (k + 1) ↦ Jet k α U F →L[ℝ]
      (closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)))
    (HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)) i

private theorem fieldL_castSucc (j : Fin k) (J : Jet k α U F) :
    fieldL j.castSucc J = J.ofLp.1 j :=
  congrArg (· J) (Fin.lastCases_castSucc (motive := fun i : Fin (k + 1) ↦
    Jet k α U F →L[ℝ] (closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F))) j)

private theorem fieldL_last (J : Jet k α U F) :
    fieldL (Fin.last k) J = J.ofLp.2.toBoundedContinuousFunction :=
  (congrArg (· J) (Fin.lastCases_last (motive := fun i : Fin (k + 1) ↦
    Jet k α U F →L[ℝ] (closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)))
    (last := HolderSpace.toBoundedContinuousFunctionCLM.comp (WithLp.sndL 1 ℝ _ _))
    (cast := fun j ↦ (PiLp.proj 1 _ j).comp (WithLp.fstL 1 ℝ _ _)))).trans (by
      rw [ContinuousLinearMap.comp_apply, WithLp.sndL_apply,
        HolderSpace.toBoundedContinuousFunctionCLM_apply]
      rfl)

variable (E F) in
private def curryLeftL (j : ℕ) : (E [×j + 1]→L[ℝ] F) →L[ℝ] E →L[ℝ] (E [×j]→L[ℝ] F) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).toContinuousLinearEquiv

private theorem curryLeftL_apply (j : ℕ) (g : E [×j + 1]→L[ℝ] F) :
    curryLeftL E F j g = g.curryLeft := by
  ext x v
  simp [curryLeftL]

private def IsJetGraph (J : Jet k α U F) : Prop :=
  ∀ (j : Fin k) (x : E) (hx : x ∈ (U : Set E)),
    HasFDerivAt (ckExtendZero U (fieldL j.castSucc J))
      (curryLeftL E F j (fieldL j.succ J ⟨x, subset_closure hx⟩)) x

private theorem isJetGraph_of_hasFDerivAt {J : Jet k α U F}
    (h : ∀ (j : Fin k) (x : E) (hx : x ∈ (U : Set E)),
      HasFDerivAt (ckExtendZero U (fieldL j.castSucc J))
        (curryLeftL E F j (fieldL j.succ J ⟨x, subset_closure hx⟩)) x) :
    IsJetGraph J :=
  h

private def equivSubtype :
    DomainCkHolderSpace k α U F ≃ {J : Jet k α U F // IsJetGraph J} :=
  Equiv.refl _

private def toJet (f : DomainCkHolderSpace k α U F) : Jet k α U F := (equivSubtype f).val

private def mk (J : Jet k α U F) (hJ : IsJetGraph J) : DomainCkHolderSpace k α U F :=
  equivSubtype.symm ⟨J, hJ⟩

private theorem toJet_injective :
    Function.Injective (toJet (k := k) (α := α) (U := U) (F := F)) :=
  fun _ _ h ↦ equivSubtype.injective (Subtype.ext h)

private theorem toJet_mk (J : Jet k α U F) (hJ) : toJet (mk J hJ) = J := by
  rw [toJet, mk, Equiv.apply_symm_apply]

private theorem hasFDerivAt_fieldL (f : DomainCkHolderSpace k α U F) (j : Fin k)
    {x : E} (hx : x ∈ (U : Set E)) :
    HasFDerivAt (ckExtendZero U (fieldL j.castSucc (toJet f)))
      (curryLeftL E F j (fieldL j.succ (toJet f) ⟨x, subset_closure hx⟩)) x :=
  (equivSubtype f).property j x hx

instance instNormedAddCommGroup : NormedAddCommGroup (DomainCkHolderSpace k α U F) := by
  unfold DomainCkHolderSpace
  infer_instance

instance instNormedSpace : NormedSpace ℝ (DomainCkHolderSpace k α U F) := by
  unfold DomainCkHolderSpace
  infer_instance

private theorem toJet_add (f g : DomainCkHolderSpace k α U F) :
    toJet (f + g) = toJet f + toJet g := rfl

private theorem toJet_sub (f g : DomainCkHolderSpace k α U F) :
    toJet (f - g) = toJet f - toJet g := rfl

private theorem toJet_smul (c : ℝ) (f : DomainCkHolderSpace k α U F) :
    toJet (c • f) = c • toJet f := rfl

private theorem norm_toJet (f : DomainCkHolderSpace k α U F) : ‖toJet f‖ = ‖f‖ :=
  Submodule.norm_coe f

private def toJetL : DomainCkHolderSpace k α U F →L[ℝ] Jet k α U F := by
  unfold DomainCkHolderSpace
  exact Submodule.subtypeL _

private theorem toJetL_apply (f : DomainCkHolderSpace k α U F) : toJetL f = toJet f := rfl

/-- The `i`-th continuous derivative field on `closure U`, for `i ≤ k`. -/
def iteratedFDeriv (f : DomainCkHolderSpace k α U F) (i : Fin (k + 1)) :
    closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F) :=
  fieldL i (toJet f)

/-- The `k`-th derivative field on `closure U` as an element of `HolderSpace α`. -/
def iteratedFDerivHolder (f : DomainCkHolderSpace k α U F) :
    HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F) :=
  (toJet f).ofLp.2

/-- The underlying function on `closure U`. -/
def toFun (f : DomainCkHolderSpace k α U F) (x : closure (U : Set E)) : F :=
  (f.iteratedFDeriv ⟨0, k.succ_pos⟩ x).curry0

/-- The ambient zero-extended function `E → F`, agreeing with `toFun` on `closure U`. -/
def toAmbientFun (f : DomainCkHolderSpace k α U F) (x : E) : F :=
  (ckExtendZero U (f.iteratedFDeriv ⟨0, k.succ_pos⟩) x).curry0

theorem toAmbientFun_of_mem (f : DomainCkHolderSpace k α U F) {x : E}
    (hx : x ∈ closure (U : Set E)) :
    f.toAmbientFun x = f.toFun ⟨x, hx⟩ := by
  simp only [toAmbientFun, toFun, ckExtendZero_of_mem U _ hx]

private def series (f : DomainCkHolderSpace k α U F) (x : E) :
    FormalMultilinearSeries ℝ E F :=
  fun m ↦ if h : m < k + 1 then ckExtendZero U (f.iteratedFDeriv ⟨m, h⟩) x else 0

private theorem series_of_lt (f : DomainCkHolderSpace k α U F) (x : E) {m : ℕ} (h : m < k + 1) :
    series f x m = ckExtendZero U (f.iteratedFDeriv ⟨m, h⟩) x := by
  simp [series, h]

private theorem hasFTaylorSeriesUpToOn (f : DomainCkHolderSpace k α U F) :
    HasFTaylorSeriesUpToOn k f.toAmbientFun (series f) (U : Set E) where
  zero_eq x _ := by
    rw [series_of_lt f x k.succ_pos, toAmbientFun]
  fderivWithin m hm x hx := by
    have hmk : m < k := by exact_mod_cast hm
    have hfun : (fun y ↦ series f y m) =
        ckExtendZero U (fieldL (⟨m, hmk⟩ : Fin k).castSucc (toJet f)) :=
      funext fun y ↦ series_of_lt f y (by omega)
    rw [hfun, series_of_lt f x (by omega), ckExtendZero_of_mem U _ (subset_closure hx),
      ← curryLeftL_apply]
    exact (hasFDerivAt_fieldL f ⟨m, hmk⟩ hx).hasFDerivWithinAt
  cont m hm := by
    have hmk : m < k + 1 := by
      have hmle : m ≤ k := by exact_mod_cast hm
      omega
    have hcont_cl : ContinuousOn (ckExtendZero U (f.iteratedFDeriv ⟨m, hmk⟩))
        (closure (U : Set E)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (f.iteratedFDeriv ⟨m, hmk⟩).continuous.congr fun ⟨y, hy⟩ ↦
        (ckExtendZero_of_mem U _ hy).symm
    have hfun : (fun y ↦ series f y m) = ckExtendZero U (f.iteratedFDeriv ⟨m, hmk⟩) :=
      funext fun y ↦ series_of_lt f y hmk
    rw [hfun]
    exact hcont_cl.mono subset_closure

/-- On the open set `U`, the `i`-th iterated Fréchet derivative of `f.toAmbientFun` equals the
recorded derivative field `f.iteratedFDeriv i`. -/
theorem iteratedFDeriv_toAmbientFun_eq (f : DomainCkHolderSpace k α U F) (i : Fin (k + 1))
    {x : E} (hx : x ∈ (U : Set E)) :
    _root_.iteratedFDeriv ℝ i f.toAmbientFun x = f.iteratedFDeriv i ⟨x, subset_closure hx⟩ := by
  rw [← iteratedFDerivWithin_of_isOpen (i : ℕ) U.isOpen hx,
    ← (hasFTaylorSeriesUpToOn f).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (by exact_mod_cast i.is_le) U.isOpen.uniqueDiffOn hx,
    series_of_lt f x i.isLt, ckExtendZero_of_mem U _ (subset_closure hx)]

/-- Two elements agreeing on the open set `U` are equal. -/
theorem ext_on_open {f g : DomainCkHolderSpace k α U F}
    (h : ∀ x (hx : x ∈ (U : Set E)),
      f.toFun ⟨x, subset_closure hx⟩ = g.toFun ⟨x, subset_closure hx⟩) :
    f = g := by
  have hamb : Set.EqOn f.toAmbientFun g.toAmbientFun (U : Set E) := fun x hx ↦ by
    rw [toAmbientFun_of_mem f (subset_closure hx), toAmbientFun_of_mem g (subset_closure hx)]
    exact h x hx
  have hfield : ∀ i : Fin (k + 1), f.iteratedFDeriv i = g.iteratedFDeriv i := fun i ↦ by
    ext1 y
    have hclosed : IsClosed {z : closure (U : Set E) |
        f.iteratedFDeriv i z = g.iteratedFDeriv i z} :=
      isClosed_eq (f.iteratedFDeriv i).continuous (g.iteratedFDeriv i).continuous
    refine mem_of_dense_isClosed (dense_open_in_closure (U : Set E)) hclosed (fun z hz ↦ ?_) y
    change f.iteratedFDeriv i z = g.iteratedFDeriv i z
    have hzeq : z = ⟨z.val, subset_closure hz⟩ := rfl
    rw [hzeq, ← iteratedFDeriv_toAmbientFun_eq f i hz, ← iteratedFDeriv_toAmbientFun_eq g i hz]
    have hnhds : f.toAmbientFun =ᶠ[𝓝 z.val] g.toAmbientFun :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨(U : Set E), U.isOpen.mem_nhds hz, hamb⟩
    exact hnhds.iteratedFDeriv ℝ i |>.eq_of_nhds
  apply toJet_injective
  apply WithLp.ofLp_injective 1
  apply Prod.ext
  · apply WithLp.ofLp_injective 1
    funext j
    have hj := hfield j.castSucc
    rwa [iteratedFDeriv, iteratedFDeriv, fieldL_castSucc, fieldL_castSucc] at hj
  · apply HolderSpace.ext
    intro y
    have hk := DFunLike.congr_fun (hfield (Fin.last k)) y
    rwa [iteratedFDeriv, iteratedFDeriv, fieldL_last, fieldL_last,
      HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply] at hk

theorem toFun_injective :
    Function.Injective (toFun (k := k) (α := α) (U := U) (F := F)) := by
  intro f g hfg
  exact ext_on_open fun x hx ↦ congrFun hfg ⟨x, subset_closure hx⟩

instance instFunLike : FunLike (DomainCkHolderSpace k α U F) (closure (U : Set E)) F where
  coe := toFun
  coe_injective := toFun_injective

@[simp]
theorem toFun_eq_coe (f : DomainCkHolderSpace k α U F) : f.toFun = ⇑f := rfl

@[ext]
theorem ext {f g : DomainCkHolderSpace k α U F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The underlying ambient function is `C^k` on the open set `U`. -/
theorem contDiffOn (f : DomainCkHolderSpace k α U F) : ContDiffOn ℝ k f.toAmbientFun U :=
  (hasFTaylorSeriesUpToOn f).contDiffOn

/-- The underlying ambient function is continuous on `closure U`. -/
theorem continuousOn_closure (f : DomainCkHolderSpace k α U F) :
    ContinuousOn f.toAmbientFun (closure (U : Set E)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h0 : Continuous (fun y : closure (U : Set E) ↦ f y) := by
    change Continuous fun y ↦ (f.iteratedFDeriv ⟨0, k.succ_pos⟩ y).curry0
    exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp
      (f.iteratedFDeriv ⟨0, k.succ_pos⟩).continuous
  exact h0.congr fun ⟨y, hy⟩ ↦ (toAmbientFun_of_mem f hy).symm

@[simp]
theorem toBoundedContinuousFunction_iteratedFDerivHolder (f : DomainCkHolderSpace k α U F) :
    f.iteratedFDerivHolder.toBoundedContinuousFunction = f.iteratedFDeriv (Fin.last k) := by
  rw [iteratedFDeriv, fieldL_last, iteratedFDerivHolder]

/-- The `C^{k,α}` norm equals the sum of derivative sup-norms plus the `k`-th Hölder seminorm. -/
theorem norm_eq (f : DomainCkHolderSpace k α U F) :
    ‖f‖ = ∑ i : Fin (k + 1), ‖f.iteratedFDeriv i‖ +
      nnHolderNorm α (f.iteratedFDerivHolder : closure (U : Set E) → E [×k]→L[ℝ] F) := by
  rw [← norm_toJet, WithLp.prod_norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_castSucc,
    HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction, add_assoc]
  simp only [iteratedFDeriv, fieldL_castSucc, fieldL_last, iteratedFDerivHolder,
    WithLp.ofLp_fst, WithLp.ofLp_snd]

theorem norm_iteratedFDeriv_le (f : DomainCkHolderSpace k α U F) (i : Fin (k + 1)) :
    ‖f.iteratedFDeriv i‖ ≤ ‖f‖ := by
  rw [norm_eq]
  exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (f.iteratedFDeriv j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))

theorem norm_iteratedFDeriv_apply_le (f : DomainCkHolderSpace k α U F) {i : ℕ} (hi : i ≤ k)
    {x : E} (hx : x ∈ (U : Set E)) :
    ‖_root_.iteratedFDeriv ℝ i f.toAmbientFun x‖ ≤ ‖f‖ := by
  rw [iteratedFDeriv_toAmbientFun_eq f ⟨i, Nat.lt_succ_of_le hi⟩ hx]
  exact ((f.iteratedFDeriv _).norm_coe_le_norm _).trans (norm_iteratedFDeriv_le f _)

theorem norm_apply_le (f : DomainCkHolderSpace k α U F) (x : closure (U : Set E)) :
    ‖f x‖ ≤ ‖f‖ := by
  have h0 : ‖f x‖ = ‖f.iteratedFDeriv ⟨0, k.succ_pos⟩ x‖ := by
    change ‖(f.iteratedFDeriv ⟨0, k.succ_pos⟩ x).curry0‖ = _
    exact (continuousMultilinearCurryFin0 ℝ E F).norm_map _
  rw [h0]
  exact ((f.iteratedFDeriv ⟨0, k.succ_pos⟩).norm_coe_le_norm x).trans (norm_iteratedFDeriv_le f _)

theorem nnHolderNorm_iteratedFDerivHolder_le (f : DomainCkHolderSpace k α U F) :
    (nnHolderNorm α (f.iteratedFDerivHolder : closure (U : Set E) → E [×k]→L[ℝ] F) : ℝ) ≤
      ‖f‖ := by
  rw [norm_eq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)

/-- The `k`-th iterated derivative of `f.toAmbientFun` is `α`-Hölder on `U` with constant `‖f‖₊`. -/
theorem holderOnWith_iteratedFDeriv (f : DomainCkHolderSpace k α U F) :
    HolderOnWith ‖f‖₊ α (_root_.iteratedFDeriv ℝ k f.toAmbientFun) (U : Set E) := by
  intro x hx y hy
  have hkx := iteratedFDeriv_toAmbientFun_eq f (Fin.last k) hx
  have hky := iteratedFDeriv_toAmbientFun_eq f (Fin.last k) hy
  simp only [Fin.val_last] at hkx hky
  rw [hkx, hky, ← toBoundedContinuousFunction_iteratedFDerivHolder,
    HolderSpace.toBoundedContinuousFunction_apply,
    HolderSpace.toBoundedContinuousFunction_apply]
  have h1 := f.iteratedFDerivHolder.holderWith ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩
  have hle : nnHolderNorm α (f.iteratedFDerivHolder : _) ≤ ‖f‖₊ := by
    exact_mod_cast f.nnHolderNorm_iteratedFDerivHolder_le
  exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hle) zero_le)

private theorem iteratedFDeriv_eq_fieldL (f : DomainCkHolderSpace k α U F) (i : Fin (k + 1)) :
    f.iteratedFDeriv i = fieldL i (toJet f) := rfl

/-- Continuous linear map extracting the `i`-th derivative field. -/
def iteratedFDerivL (i : Fin (k + 1)) :
    DomainCkHolderSpace k α U F →L[ℝ] (closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F)) :=
  (fieldL i).comp toJetL

@[simp]
theorem iteratedFDerivL_apply (i : Fin (k + 1)) (f : DomainCkHolderSpace k α U F) :
    iteratedFDerivL i f = f.iteratedFDeriv i := by
  rw [iteratedFDerivL, ContinuousLinearMap.comp_apply, toJetL_apply, iteratedFDeriv]

/-- Continuous linear map extracting the `k`-th Hölder derivative field. -/
def iteratedFDerivHolderL :
    DomainCkHolderSpace k α U F →L[ℝ] HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F) :=
  (WithLp.sndL 1 ℝ _ _).comp toJetL

@[simp]
theorem iteratedFDerivHolderL_apply (f : DomainCkHolderSpace k α U F) :
    iteratedFDerivHolderL f = f.iteratedFDerivHolder := by
  rw [iteratedFDerivHolderL, ContinuousLinearMap.comp_apply, toJetL_apply, WithLp.sndL_apply,
    iteratedFDerivHolder, WithLp.ofLp_snd]

@[simp]
theorem iteratedFDeriv_zero (i : Fin (k + 1)) :
    (0 : DomainCkHolderSpace k α U F).iteratedFDeriv i = 0 := by
  simpa only [iteratedFDerivL_apply] using
    (iteratedFDerivL (α := α) (U := U) (F := F) i).map_zero

@[simp]
theorem iteratedFDeriv_add (f g : DomainCkHolderSpace k α U F) (i : Fin (k + 1)) :
    (f + g).iteratedFDeriv i = f.iteratedFDeriv i + g.iteratedFDeriv i := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL i).map_add f g

@[simp]
theorem iteratedFDeriv_smul (c : ℝ) (f : DomainCkHolderSpace k α U F) (i : Fin (k + 1)) :
    (c • f).iteratedFDeriv i = c • f.iteratedFDeriv i := by
  simpa only [iteratedFDerivL_apply] using (iteratedFDerivL i).map_smul c f

@[simp]
theorem coe_zero : ⇑(0 : DomainCkHolderSpace k α U F) = 0 := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_zero, Pi.zero_apply, FunLike.coe_zero]
  simp

@[simp]
theorem coe_add (f g : DomainCkHolderSpace k α U F) : ⇑(f + g) = f + g := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_add, Pi.add_apply, _root_.add_apply]
  simp

@[simp]
theorem coe_smul (c : ℝ) (f : DomainCkHolderSpace k α U F) : ⇑(c • f) = c • ⇑f := by
  ext x
  simp only [← toFun_eq_coe, toFun, iteratedFDeriv_smul, Pi.smul_apply, _root_.smul_apply]
  simp

/-- The derivative graph is closed under uniform convergence on `closure U`. -/
private theorem isClosed_isJetGraph : IsClosed {J : Jet k α U F | IsJetGraph J} := by
  rw [← isSeqClosed_iff_isClosed]
  intro Jseq J hJseq hJlim j x hx
  have hval : Tendsto (fun m ↦ fieldL j.castSucc (Jseq m)) atTop (𝓝 (fieldL j.castSucc J)) :=
    ((fieldL (k := k) (α := α) (U := U) (F := F) j.castSucc).continuous.tendsto J).comp hJlim
  have hder : Tendsto (fun m ↦ fieldL j.succ (Jseq m)) atTop (𝓝 (fieldL j.succ J)) :=
    ((fieldL (k := k) (α := α) (U := U) (F := F) j.succ).continuous.tendsto J).comp hJlim
  have hder_unif : TendstoUniformlyOn
      (fun m y ↦ curryLeftL E F j (ckExtendZero U (fieldL j.succ (Jseq m)) y))
      (fun y ↦ curryLeftL E F j (ckExtendZero U (fieldL j.succ J) y)) atTop (U : Set E) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hsub : Tendsto (fun m ↦ fieldL j.succ (Jseq m) - fieldL j.succ J) atTop (𝓝 0) := by
      simpa only [sub_self] using hder.sub (tendsto_const_nhds (x := fieldL j.succ J))
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.1
      ((curryLeftL E F j).continuous.continuousAt (x := 0)) ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsub δ hδ
    filter_upwards [Filter.eventually_ge_atTop N] with m hm y hy
    have hycl : y ∈ closure (U : Set E) := subset_closure hy
    rw [ckExtendZero_of_mem U _ hycl, ckExtendZero_of_mem U _ hycl, dist_eq_norm, norm_sub_rev,
      ← map_sub]
    have hpt : dist (fieldL j.succ (Jseq m) ⟨y, hycl⟩ - fieldL j.succ J ⟨y, hycl⟩) 0 < δ := by
      rw [dist_zero_right]
      exact ((fieldL j.succ (Jseq m) - fieldL j.succ J).norm_coe_le_norm ⟨y, hycl⟩).trans_lt
        (by simpa only [dist_zero_right] using hN m hm)
    have hlt := hδ_bound hpt
    rwa [map_zero, dist_zero_right] at hlt
  have hpt : ∀ y ∈ (U : Set E), Tendsto (fun m ↦ ckExtendZero U (fieldL j.castSucc (Jseq m)) y)
      atTop (𝓝 (ckExtendZero U (fieldL j.castSucc J) y)) := by
    intro y hy
    have hycl : y ∈ closure (U : Set E) := subset_closure hy
    simp only [ckExtendZero_of_mem U _ hycl]
    exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hval).tendsto_at ⟨y, hycl⟩
  have hderiv_at := hasFDerivAt_of_tendstoUniformlyOn U.isOpen hder_unif
    (fun m y hy ↦ by
      rw [ckExtendZero_of_mem U _ (subset_closure hy)]
      exact hJseq m j y hy)
    hpt hx
  rwa [ckExtendZero_of_mem U _ (subset_closure hx)] at hderiv_at

/-- `DomainCkHolderSpace k α U F` is a Banach space whenever `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (DomainCkHolderSpace k α U F) := by
  unfold DomainCkHolderSpace
  exact isClosed_isJetGraph.completeSpace_coe

/-- On a convex open set `U`, every lower derivative field `i < k` is `‖f‖`-Lipschitz on
`closure U`. -/
theorem holderWith_one_iteratedFDeriv_of_lt (hU : Convex ℝ (U : Set E))
    (f : DomainCkHolderSpace k α U F) (j : Fin k) :
    HolderWith ‖f‖₊ 1 (f.iteratedFDeriv j.castSucc) := by
  have hlip_U : HolderOnWith ‖f‖₊ 1 (ckExtendZero U (f.iteratedFDeriv j.castSucc)) (U : Set E) := by
    have hmvt := hU.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (C := ‖f‖₊)
      (f := ckExtendZero U (f.iteratedFDeriv j.castSucc))
      (f' := fun x ↦ curryLeftL E F j (ckExtendZero U (f.iteratedFDeriv j.succ) x))
      (fun x hx ↦ by
        rw [ckExtendZero_of_mem U _ (subset_closure hx)]
        exact (hasFDerivAt_fieldL f j hx).hasFDerivWithinAt)
      (fun x hx ↦ by
        rw [ckExtendZero_of_mem U _ (subset_closure hx)]
        have hnorm : ‖curryLeftL E F j (f.iteratedFDeriv j.succ ⟨x, subset_closure hx⟩)‖ =
            ‖f.iteratedFDeriv j.succ ⟨x, subset_closure hx⟩‖ :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).norm_map _
        exact_mod_cast (hnorm.trans_le (((f.iteratedFDeriv j.succ).norm_coe_le_norm _).trans
          (norm_iteratedFDeriv_le f j.succ))))
    exact hmvt.holderOnWith
  intro y₁ y₂
  have hdense : Dense ({y : closure (U : Set E) | (y : E) ∈ (U : Set E)} ×ˢ
      {y : closure (U : Set E) | (y : E) ∈ (U : Set E)}) :=
    (dense_open_in_closure (U : Set E)).prod (dense_open_in_closure (U : Set E))
  have hcont := (f.iteratedFDeriv j.castSucc).continuous
  have hclosed : IsClosed {p : closure (U : Set E) × closure (U : Set E) |
      dist (f.iteratedFDeriv j.castSucc p.1) (f.iteratedFDeriv j.castSucc p.2) ≤
        (‖f‖₊ : ℝ) * dist p.1 p.2 ^ ((1 : ℝ≥0) : ℝ)} :=
    isClosed_le
      (continuous_dist.comp ((hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd)))
      (continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
        (continuous_dist.comp (continuous_fst.prodMk continuous_snd))))
  have hdist : dist (f.iteratedFDeriv j.castSucc y₁) (f.iteratedFDeriv j.castSucc y₂) ≤
      (‖f‖₊ : ℝ) * dist y₁ y₂ ^ ((1 : ℝ≥0) : ℝ) :=
    mem_of_dense_isClosed hdense hclosed (fun p ⟨ha, hb⟩ ↦ by
      change dist (f.iteratedFDeriv j.castSucc p.1) (f.iteratedFDeriv j.castSucc p.2) ≤
        (‖f‖₊ : ℝ) * dist p.1 p.2 ^ ((1 : ℝ≥0) : ℝ)
      have h := hlip_U.dist_le ha hb
      rwa [ckExtendZero_of_mem U _ p.1.property, ckExtendZero_of_mem U _ p.2.property] at h) (y₁,
        y₂)
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f.iteratedFDeriv j.castSucc y₁) (f.iteratedFDeriv j.castSucc y₂))
      ≤ ENNReal.ofReal ((‖f‖₊ : ℝ) * dist y₁ y₂ ^ ((1 : ℝ≥0) : ℝ)) := ENNReal.ofReal_le_ofReal hdist
    _ = (‖f‖₊ : ℝ≥0∞) * ENNReal.ofReal (dist y₁ y₂) ^ ((1 : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_mul ‖f‖₊.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]

private theorem memHolder_ofNormedAddCommGroup {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {α K : ℝ≥0} {f : X → Y} {hf : Continuous f} {C : ℝ}
    {hC : ∀ x, ‖f x‖ ≤ C} (h : HolderWith K α f) :
    MemHolder α (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC : X → Y) :=
  h.memHolder

/-- Construct a `DomainCkHolderSpace 0 α U F` element directly from a
`HolderSpace α (closure U) F` element on an arbitrary open set `U` and any `α : ℝ≥0`. -/
def ofHolderSpaceZero (g : HolderSpace α (closure (U : Set E)) F) :
    DomainCkHolderSpace 0 α U F :=
  let e0 := (continuousMultilinearCurryFin0 ℝ E F).symm
  let bcf : closure (U : Set E) →ᵇ (E [×0]→L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ e0 (g.toBoundedContinuousFunction y))
      (e0.continuous.comp g.toBoundedContinuousFunction.continuous)
      ‖g.toBoundedContinuousFunction‖
      (fun y ↦ by rw [e0.norm_map]; exact g.toBoundedContinuousFunction.norm_coe_le_norm y)
  have hH : HolderWith (nnHolderNorm α (g : closure (U : Set E) → F)) α
      (bcf : closure (U : Set E) → _) := fun x y ↦ by
    change edist (e0 (g.toBoundedContinuousFunction x)) (e0 (g.toBoundedContinuousFunction y)) ≤ _
    rw [e0.isometry.edist_eq, HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact g.holderWith x y
  mk (WithLp.toLp 1 (WithLp.toLp 1 (fun i : Fin 0 ↦ i.elim0),
    HolderSpace.ofBoundedContinuousFunction bcf hH.memHolder))
    (isJetGraph_of_hasFDerivAt fun j ↦ Fin.elim0 j)

theorem ofHolderSpaceZero_apply (g : HolderSpace α (closure (U : Set E)) F)
    (y : closure (U : Set E)) :
    ofHolderSpaceZero g y = g y := by
  change ((fieldL (Fin.last 0) (toJet (ofHolderSpaceZero g))) y).curry0 = g y
  unfold ofHolderSpaceZero
  rw [toJet_mk, fieldL_last, WithLp.ofLp_toLp,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  change ((continuousMultilinearCurryFin0 ℝ E F).symm
    (g.toBoundedContinuousFunction y)).curry0 = g y
  rw [HolderSpace.toBoundedContinuousFunction_apply]
  simp [ContinuousMultilinearMap.curry0_apply]

/-- Construct a `DomainCkHolderSpace k α U F` element from a classical `C^k` function on an
arbitrary open set `U` whose derivatives through order `k` are bounded and uniformly continuous
on `U`, and whose `k`-th derivative is `α`-Hölder on `U`. -/
def ofContDiffOnUniform [CompleteSpace F]
    (g : E → F) (hg_cd : ContDiffOn ℝ k g (U : Set E))
    (hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    (hg_unif : ∀ i : Fin (k + 1), UniformContinuousOn (_root_.iteratedFDeriv ℝ i g) (U : Set E))
    {K : ℝ≥0} (hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U) :
    DomainCkHolderSpace k α U F := by
  let extField (i : Fin (k + 1)) : closure (U : Set E) →ᵇ (E [×i]→L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (extendToClosure (U : Set E) (_root_.iteratedFDeriv ℝ i g))
      (uniformContinuous_extendToClosure (hg_unif i)).continuous
      (max (hg_bdd i (Nat.le_of_lt_succ i.isLt)).choose 0)
      (fun y ↦ norm_extendToClosure_le (hg_unif i)
        (fun x hx ↦
          ((hg_bdd i (Nat.le_of_lt_succ i.isLt)).choose_spec x hx).trans (le_max_left _ _)) y)
  have hlast_holder : MemHolder α (extField (Fin.last k) : closure (U : Set E) → _) :=
    memHolder_ofNormedAddCommGroup (holderWith_extendToClosure (hg_unif (Fin.last k)) hg_holder)
  let J : Jet k α U F := WithLp.toLp 1
    (WithLp.toLp 1 fun j : Fin k ↦ extField j.castSucc,
      HolderSpace.ofBoundedContinuousFunction (extField (Fin.last k)) hlast_holder)
  refine mk J (isJetGraph_of_hasFDerivAt fun j x hx ↦ ?_)
  have hfield_all : ∀ (i : Fin (k + 1)) (y : E) (hy : y ∈ (U : Set E)),
      fieldL i J ⟨y, subset_closure hy⟩ = _root_.iteratedFDeriv ℝ i g y := by
    intro i y hy
    induction i using Fin.lastCases with
    | last =>
      dsimp only [J]
      rw [fieldL_last, WithLp.ofLp_toLp,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      exact extendToClosure_apply_of_mem (hg_unif (Fin.last k)) hy
    | cast m =>
      rw [fieldL_castSucc]
      exact extendToClosure_apply_of_mem (hg_unif m.castSucc) hy
  have hfield_j : ∀ y ∈ (U : Set E),
      ckExtendZero U (fieldL j.castSucc J) y = _root_.iteratedFDeriv ℝ j g y := fun y hy ↦ by
    rw [ckExtendZero_of_mem U _ (subset_closure hy)]
    exact hfield_all j.castSucc y hy
  have hfield_succ : fieldL j.succ J ⟨x, subset_closure hx⟩ =
      _root_.iteratedFDeriv ℝ (j + 1) g x :=
    hfield_all j.succ x hx
  have hdiff := (hg_cd.differentiableOn_iteratedFDerivWithin (m := j)
    (by exact_mod_cast j.isLt) U.isOpen.uniqueDiffOn x hx).differentiableAt (U.isOpen.mem_nhds hx)
  have heq_w : _root_.iteratedFDerivWithin ℝ j g (U : Set E) =ᶠ[𝓝 x]
      _root_.iteratedFDeriv ℝ j g :=
    Filter.eventuallyEq_iff_exists_mem.2 ⟨(U : Set E), U.isOpen.mem_nhds hx,
      fun y hy ↦ iteratedFDerivWithin_of_isOpen j U.isOpen hy⟩
  have hf := hdiff.hasFDerivAt.congr_of_eventuallyEq heq_w.symm
  rw [heq_w.fderiv_eq, fderiv_iteratedFDeriv, Function.comp_apply] at hf
  have heq_ext : ckExtendZero U (fieldL j.castSucc J) =ᶠ[𝓝 x] _root_.iteratedFDeriv ℝ j g :=
    Filter.eventuallyEq_iff_exists_mem.2 ⟨(U : Set E), U.isOpen.mem_nhds hx, hfield_j⟩
  rw [hfield_succ]
  exact hf.congr_of_eventuallyEq heq_ext

theorem ofContDiffOnUniform_apply_of_mem [CompleteSpace F]
    (g : E → F) (hg_cd : ContDiffOn ℝ k g (U : Set E))
    (hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    (hg_unif : ∀ i : Fin (k + 1), UniformContinuousOn (_root_.iteratedFDeriv ℝ i g) (U : Set E))
    {K : ℝ≥0} (hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U)
    {x : E} (hx : x ∈ (U : Set E)) :
    ofContDiffOnUniform g hg_cd hg_bdd hg_unif hg_holder ⟨x, subset_closure hx⟩ = g x := by
  change ((fieldL ⟨0, k.succ_pos⟩
    (toJet (ofContDiffOnUniform g hg_cd hg_bdd hg_unif hg_holder)))
    ⟨x, subset_closure hx⟩).curry0 = g x
  unfold ofContDiffOnUniform
  rw [toJet_mk]
  cases k with
  | zero =>
    have h0 : UniformContinuousOn (_root_.iteratedFDeriv ℝ 0 g) (U : Set E) :=
      hg_unif (Fin.last 0)
    change ((fieldL (Fin.last 0) _) ⟨x, subset_closure hx⟩).curry0 = g x
    rw [fieldL_last, WithLp.ofLp_toLp,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    change (extendToClosure (U : Set E) (_root_.iteratedFDeriv ℝ 0 g)
      ⟨x, subset_closure hx⟩).curry0 = g x
    rw [extendToClosure_apply_of_mem h0 hx]
    simp
  | succ k' =>
    have h0 : UniformContinuousOn (_root_.iteratedFDeriv ℝ 0 g) (U : Set E) :=
      hg_unif ⟨0, Nat.succ_pos _⟩
    change ((fieldL (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)).castSucc _)
      ⟨x, subset_closure hx⟩).curry0 = g x
    rw [fieldL_castSucc]
    change (extendToClosure (U : Set E) (_root_.iteratedFDeriv ℝ 0 g)
      ⟨x, subset_closure hx⟩).curry0 = g x
    rw [extendToClosure_apply_of_mem h0 hx]
    simp

/-- If `g` is already continuous on `closure U`, then `ofContDiffOnUniform` agrees with `g` on all
of `closure U`. -/
theorem ofContDiffOnUniform_apply_closure [CompleteSpace F]
    (g : E → F) (hg_cont : ContinuousOn g (closure (U : Set E)))
    (hg_cd : ContDiffOn ℝ k g (U : Set E))
    (hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    (hg_unif : ∀ i : Fin (k + 1), UniformContinuousOn (_root_.iteratedFDeriv ℝ i g) (U : Set E))
    {K : ℝ≥0} (hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U)
    (y : closure (U : Set E)) :
    ofContDiffOnUniform g hg_cd hg_bdd hg_unif hg_holder y = g y.val := by
  let f := ofContDiffOnUniform g hg_cd hg_bdd hg_unif hg_holder
  have hcont_f : Continuous (fun z : closure (U : Set E) ↦ f z) :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp
      (f.iteratedFDeriv ⟨0, k.succ_pos⟩).continuous
  have hcont_g : Continuous (fun z : closure (U : Set E) ↦ g z.val) :=
    continuousOn_iff_continuous_domRestrict.1 hg_cont
  exact mem_of_dense_isClosed (dense_open_in_closure (U : Set E)) (isClosed_eq hcont_f hcont_g)
    (fun z hz ↦ by
      have hzeq : z = ⟨z.val, subset_closure hz⟩ := rfl
      change f z = g z.val
      rw [hzeq]
      exact ofContDiffOnUniform_apply_of_mem g hg_cd hg_bdd hg_unif hg_holder hz) y

private theorem lipschitzOnWith_iteratedFDeriv_of_convex (hU : Convex ℝ (U : Set E))
    {g : E → F} {i m : ℕ} (hi : i < m) (hg_cd : ContDiffOn ℝ m g (U : Set E)) {C : ℝ}
    (hC : ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ (i + 1) g x‖ ≤ C) :
    LipschitzOnWith (max C 0).toNNReal (_root_.iteratedFDeriv ℝ i g) (U : Set E) :=
  hU.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (f' := fun x ↦ curryLeftL E F i (_root_.iteratedFDeriv ℝ (i + 1) g x))
    (fun x hx ↦ by
      have hdiff := (hg_cd.differentiableOn_iteratedFDerivWithin (m := i)
        (by exact_mod_cast hi) U.isOpen.uniqueDiffOn x hx).differentiableAt (U.isOpen.mem_nhds hx)
      have heq : _root_.iteratedFDerivWithin ℝ i g (U : Set E) =ᶠ[𝓝 x]
          _root_.iteratedFDeriv ℝ i g :=
        Filter.eventuallyEq_iff_exists_mem.2 ⟨(U : Set E), U.isOpen.mem_nhds hx,
          fun y hy ↦ iteratedFDerivWithin_of_isOpen i U.isOpen hy⟩
      have hf' := hdiff.hasFDerivAt.congr_of_eventuallyEq heq.symm
      rw [heq.fderiv_eq, fderiv_iteratedFDeriv, Function.comp_apply] at hf'
      exact hf'.hasFDerivWithinAt)
    (fun x hx ↦ by
      have hnorm : ‖curryLeftL E F i (_root_.iteratedFDeriv ℝ (i + 1) g x)‖ =
          ‖_root_.iteratedFDeriv ℝ (i + 1) g x‖ :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) F).norm_map _
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
      exact hnorm.trans_le ((hC x hx).trans (le_max_left C 0)))

private theorem uniformContinuousOn_iteratedFDeriv_of_convex (hU : Convex ℝ (U : Set E))
    (g : E → F) (hg_cd : ContDiffOn ℝ k g (U : Set E))
    (hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    {K : ℝ≥0} (hα : 0 < α) (hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U) :
    ∀ i : Fin (k + 1), UniformContinuousOn (_root_.iteratedFDeriv ℝ i g) (U : Set E) := by
  intro i
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
  · obtain ⟨C, hC⟩ := hg_bdd (i + 1) hilt
    exact (lipschitzOnWith_iteratedFDeriv_of_convex hU hilt hg_cd hC).uniformContinuousOn
  · rw [hieq]; exact hg_holder.uniformContinuousOn hα

/-- Construct a `DomainCkHolderSpace k α U F` element from a classical `C^k` function on a convex
open set `U` whose derivatives through order `k` are bounded and whose `k`-th derivative is
`α`-Hölder on `U` (`0 < α`). -/
def ofContDiffOn [CompleteSpace F] (hU : Convex ℝ (U : Set E))
    (g : E → F) (hg_cd : ContDiffOn ℝ k g (U : Set E))
    (hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    {K : ℝ≥0} (hα : 0 < α) (hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U) :
    DomainCkHolderSpace k α U F :=
  ofContDiffOnUniform g hg_cd hg_bdd
    (uniformContinuousOn_iteratedFDeriv_of_convex hU g hg_cd hg_bdd hα hg_holder) hg_holder

theorem ofContDiffOn_apply_of_mem [CompleteSpace F] (hU : Convex ℝ (U : Set E))
    (g : E → F) (hg_cd : ContDiffOn ℝ k g (U : Set E))
    (hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    {K : ℝ≥0} (hα : 0 < α) (hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U)
    {x : E} (hx : x ∈ (U : Set E)) :
    ofContDiffOn hU g hg_cd hg_bdd hα hg_holder ⟨x, subset_closure hx⟩ = g x :=
  ofContDiffOnUniform_apply_of_mem g hg_cd hg_bdd
    (uniformContinuousOn_iteratedFDeriv_of_convex hU g hg_cd hg_bdd hα hg_holder) hg_holder hx

/-- If `g` is already continuous on `closure U`, then `ofContDiffOn` agrees with `g` on all of
`closure U`. -/
theorem ofContDiffOn_apply_closure [CompleteSpace F] (hU : Convex ℝ (U : Set E))
    (g : E → F) (hg_cont : ContinuousOn g (closure (U : Set E)))
    (hg_cd : ContDiffOn ℝ k g (U : Set E))
    (hg_bdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    {K : ℝ≥0} (hα : 0 < α) (hg_holder : HolderOnWith K α (_root_.iteratedFDeriv ℝ k g) U)
    (y : closure (U : Set E)) :
    ofContDiffOn hU g hg_cd hg_bdd hα hg_holder y = g y.val :=
  ofContDiffOnUniform_apply_closure g hg_cont hg_cd hg_bdd
    (uniformContinuousOn_iteratedFDeriv_of_convex hU g hg_cd hg_bdd hα hg_holder) hg_holder y

/-- On a bounded convex open set `U`, a `C^{k+1}(U)` function with bounded derivatives through
order `k + 1` belongs to `DomainCkHolderSpace k α U F` for every `0 < α ≤ 1`. -/
def ofContDiffOnSucc [CompleteSpace F] (hU_bdd : Bornology.IsBounded (U : Set E))
    (hU_conv : Convex ℝ (U : Set E)) (g : E → F)
    (hg_cd : ContDiffOn ℝ (k + 1) g (U : Set E))
    (hg_bdd : ∀ i ≤ k + 1, ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    DomainCkHolderSpace k α U F :=
  let hlip := (lipschitzOnWith_iteratedFDeriv_of_convex hU_conv (Nat.lt_succ_self k) hg_cd
    (hg_bdd (k + 1) le_rfl).choose_spec).holderOnWith
  have hdiam : ∀ x ∈ (U : Set E), ∀ y ∈ (U : Set E),
      edist x y ≤ ((Metric.diam (U : Set E)).toNNReal : ℝ≥0∞) := fun x hx y hy ↦ by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem hU_bdd hx hy)
  ofContDiffOn hU_conv g (hg_cd.of_le (by exact_mod_cast Nat.le_succ k))
    (fun i hi ↦ hg_bdd i (hi.trans (Nat.le_succ k))) hα0 (hlip.of_le hdiam hα1)

section Embeddings

omit [NormedSpace ℝ E] in
/-- Boundedness of `U` makes `closure U` a `BoundedSpace`. -/
theorem boundedSpace_closure (hU_bdd : Bornology.IsBounded (U : Set E)) :
    BoundedSpace (closure (U : Set E)) := by
  rw [← Bornology.isBounded_univ]
  have hcl : Bornology.IsBounded (closure (U : Set E)) := hU_bdd.closure
  rw [Metric.isBounded_iff] at hcl ⊢
  obtain ⟨C, hC⟩ := hcl
  exact ⟨C, fun x _ y _ ↦ hC x.property y.property⟩

omit [NormedSpace ℝ E] in
/-- Boundedness of `U` in a proper space makes `closure U` compact. -/
theorem compactSpace_closure [ProperSpace E] (hU_bdd : Bornology.IsBounded (U : Set E)) :
    CompactSpace (closure (U : Set E)) :=
  isCompact_iff_compactSpace.1 hU_bdd.isCompact_closure

private theorem isJetGraph_inclusionExponent (hU_bdd : Bornology.IsBounded (U : Set E))
    {γ β : ℝ≥0} (hγβ : γ ≤ β) (f : DomainCkHolderSpace k β U F) :
    let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
    IsJetGraph (WithLp.toLp 1 (WithLp.toLp 1 fun j : Fin k ↦ f.iteratedFDeriv j.castSucc,
      HolderSpace.inclusionL hγβ f.iteratedFDerivHolder)) := by
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  refine isJetGraph_of_hasFDerivAt fun j x hx ↦ ?_
  have hall : ∀ i : Fin (k + 1), fieldL i (WithLp.toLp 1
      (WithLp.toLp 1 fun j : Fin k ↦ f.iteratedFDeriv j.castSucc,
        HolderSpace.inclusionL hγβ f.iteratedFDerivHolder)) =
      fieldL i (toJet f) := fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      rw [fieldL_last, WithLp.ofLp_toLp, HolderSpace.toBoundedContinuousFunction_inclusionL,
        toBoundedContinuousFunction_iteratedFDerivHolder]
      exact iteratedFDeriv_eq_fieldL f (Fin.last k)
    | cast m =>
      rw [fieldL_castSucc]
      exact iteratedFDeriv_eq_fieldL f m.castSucc
  rw [hall j.castSucc, hall j.succ]
  exact hasFDerivAt_fieldL f j hx

/-- Continuous linear inclusion `C^{k,β}(closure U) → C^{k,γ}(closure U)` for `γ ≤ β` on a bounded
open set `U`. -/
def inclusionExponentL (hU_bdd : Bornology.IsBounded (U : Set E)) {γ β : ℝ≥0} (hγβ : γ ≤ β) :
    DomainCkHolderSpace k β U F →L[ℝ] DomainCkHolderSpace k γ U F := by
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  let M : ℝ := max 1 (((Metric.diam (univ : Set (closure (U : Set E)))).toNNReal : ℝ) ^
    ((β : ℝ) - γ))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine LinearMap.mkContinuous
    { toFun f := mk
        (WithLp.toLp 1 (WithLp.toLp 1 fun j : Fin k ↦ f.iteratedFDeriv j.castSucc,
          HolderSpace.inclusionL hγβ f.iteratedFDerivHolder))
        (isJetGraph_inclusionExponent hU_bdd hγβ f)
      map_add' f g := by
        apply toJet_injective
        rw [toJet_mk, toJet_add, toJet_mk, toJet_mk]
        apply WithLp.ofLp_injective 1
        apply Prod.ext
        · apply WithLp.ofLp_injective 1
          funext j
          simp [iteratedFDeriv_add]
        · exact (HolderSpace.inclusionL hγβ).map_add f.iteratedFDerivHolder g.iteratedFDerivHolder
      map_smul' c f := by
        apply toJet_injective
        rw [RingHom.id_apply, toJet_mk, toJet_smul, toJet_mk]
        apply WithLp.ofLp_injective 1
        apply Prod.ext
        · apply WithLp.ofLp_injective 1
          funext j
          simp [iteratedFDeriv_smul]
        · exact (HolderSpace.inclusionL hγβ).map_smul c f.iteratedFDerivHolder }
    M fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← norm_toJet, toJet_mk, WithLp.prod_norm_eq_of_L1,
        PiLp.norm_eq_of_L1, ← norm_toJet f, WithLp.prod_norm_eq_of_L1, PiLp.norm_eq_of_L1]
      have hinc : ‖HolderSpace.inclusionL hγβ f.iteratedFDerivHolder‖ ≤
          M * ‖f.iteratedFDerivHolder‖ := by
        calc ‖HolderSpace.inclusionL hγβ f.iteratedFDerivHolder‖
            ≤ ‖HolderSpace.inclusionL (X := closure (U : Set E)) (Y := E [×k]→L[ℝ] F) hγβ‖ *
                ‖f.iteratedFDerivHolder‖ := (HolderSpace.inclusionL hγβ).le_opNorm _
          _ ≤ M * ‖f.iteratedFDerivHolder‖ :=
              mul_le_mul_of_nonneg_right (HolderSpace.norm_inclusionL_le hγβ) (norm_nonneg _)
      have hsum_eq : ∑ j : Fin k, ‖f.iteratedFDeriv j.castSucc‖ =
          ∑ j : Fin k, ‖(toJet f).ofLp.1 j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [iteratedFDeriv_eq_fieldL, fieldL_castSucc]
      have hsum_nonneg : 0 ≤ ∑ j : Fin k, ‖(toJet f).ofLp.1 j‖ :=
        Finset.sum_nonneg fun j _ ↦ norm_nonneg _
      have hfst : ∑ j : Fin k, ‖f.iteratedFDeriv j.castSucc‖ ≤
          M * ∑ j : Fin k, ‖(toJet f).ofLp.1 j‖ := by
        rw [hsum_eq]
        nlinarith
      change (∑ j : Fin k, ‖f.iteratedFDeriv j.castSucc‖) +
          ‖HolderSpace.inclusionL hγβ f.iteratedFDerivHolder‖ ≤
          M * ((∑ j : Fin k, ‖(toJet f).ofLp.1 j‖) + ‖f.iteratedFDerivHolder‖)
      linarith

@[simp]
theorem inclusionExponentL_apply (hU_bdd : Bornology.IsBounded (U : Set E)) {γ β : ℝ≥0}
    (hγβ : γ ≤ β) (f : DomainCkHolderSpace k β U F) (x : closure (U : Set E)) :
    inclusionExponentL hU_bdd hγβ f x = f x := by
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  change ((fieldL ⟨0, k.succ_pos⟩ (toJet (inclusionExponentL hU_bdd hγβ f))) x).curry0 =
    ((fieldL ⟨0, k.succ_pos⟩ (toJet f)) x).curry0
  unfold inclusionExponentL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [toJet_mk]
  cases k with
  | zero =>
    change ((fieldL (Fin.last 0) _) x).curry0 = ((fieldL (Fin.last 0) _) x).curry0
    rw [fieldL_last, fieldL_last, WithLp.ofLp_toLp,
      HolderSpace.toBoundedContinuousFunction_inclusionL]
    rfl
  | succ k' =>
    change ((fieldL (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)).castSucc _) x).curry0 =
      ((fieldL (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)).castSucc _) x).curry0
    rw [fieldL_castSucc, fieldL_castSucc, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      iteratedFDeriv_eq_fieldL, fieldL_castSucc]

private def lastHolderOne (hU_conv : Convex ℝ (U : Set E)) {α : ℝ≥0}
    (f : DomainCkHolderSpace (k + 1) α U F) :
    HolderSpace 1 (closure (U : Set E)) (E [×k]→L[ℝ] F) :=
  HolderSpace.ofBoundedContinuousFunction (f.iteratedFDeriv (Fin.last k).castSucc)
    (holderWith_one_iteratedFDeriv_of_lt hU_conv f (Fin.last k)).memHolder

private theorem isJetGraph_inclusionOrder (hU_bdd : Bornology.IsBounded (U : Set E))
    (hU_conv : Convex ℝ (U : Set E)) {α γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : DomainCkHolderSpace (k + 1) α U F) :
    let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
    IsJetGraph (WithLp.toLp 1 (WithLp.toLp 1 fun j : Fin k ↦ f.iteratedFDeriv j.castSucc.castSucc,
      HolderSpace.inclusionL hγ1 (lastHolderOne hU_conv f))) := by
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  refine isJetGraph_of_hasFDerivAt fun j x hx ↦ ?_
  have hall : ∀ i : Fin (k + 1), fieldL i (WithLp.toLp 1
      (WithLp.toLp 1 fun j : Fin k ↦ f.iteratedFDeriv j.castSucc.castSucc,
        HolderSpace.inclusionL hγ1 (lastHolderOne hU_conv f))) =
      fieldL i.castSucc (toJet f) := fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      rw [fieldL_last, WithLp.ofLp_toLp, HolderSpace.toBoundedContinuousFunction_inclusionL]
      dsimp only [lastHolderOne]
      rw [HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      exact iteratedFDeriv_eq_fieldL f (Fin.last k).castSucc
    | cast m =>
      rw [fieldL_castSucc]
      exact iteratedFDeriv_eq_fieldL f m.castSucc.castSucc
  rw [hall j.castSucc, hall j.succ]
  exact hasFDerivAt_fieldL f j.castSucc hx

/-- Continuous linear inclusion `C^{k+1,α}(closure U) → C^{k,γ}(closure U)` for `γ ≤ 1` on a
bounded convex open set `U`. -/
def inclusionOrderL (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    {α γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    DomainCkHolderSpace (k + 1) α U F →L[ℝ] DomainCkHolderSpace k γ U F := by
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  let M : ℝ := max 1 (((Metric.diam (univ : Set (closure (U : Set E)))).toNNReal : ℝ) ^
    ((1 : ℝ) - γ))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine LinearMap.mkContinuous
    { toFun f := mk
        (WithLp.toLp 1 (WithLp.toLp 1 fun j : Fin k ↦ f.iteratedFDeriv j.castSucc.castSucc,
          HolderSpace.inclusionL hγ1 (lastHolderOne hU_conv f)))
        (isJetGraph_inclusionOrder hU_bdd hU_conv hγ1 f)
      map_add' f g := by
        apply toJet_injective
        rw [toJet_mk, toJet_add, toJet_mk, toJet_mk]
        apply WithLp.ofLp_injective 1
        apply Prod.ext
        · apply WithLp.ofLp_injective 1
          funext j
          simp [iteratedFDeriv_add]
        · apply HolderSpace.toBoundedContinuousFunction_injective
          dsimp only [lastHolderOne]
          rw [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
            HolderSpace.toBoundedContinuousFunction_add,
            HolderSpace.toBoundedContinuousFunction_inclusionL,
            HolderSpace.toBoundedContinuousFunction_inclusionL,
            HolderSpace.toBoundedContinuousFunction_inclusionL,
            HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
            HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
            HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
            iteratedFDeriv_add]
      map_smul' c f := by
        apply toJet_injective
        rw [RingHom.id_apply, toJet_mk, toJet_smul, toJet_mk]
        apply WithLp.ofLp_injective 1
        apply Prod.ext
        · apply WithLp.ofLp_injective 1
          funext j
          simp [iteratedFDeriv_smul]
        · apply HolderSpace.toBoundedContinuousFunction_injective
          dsimp only [lastHolderOne]
          rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_snd,
            HolderSpace.toBoundedContinuousFunction_smul,
            HolderSpace.toBoundedContinuousFunction_inclusionL,
            HolderSpace.toBoundedContinuousFunction_inclusionL,
            HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
            HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
            iteratedFDeriv_smul] }
    (2 * M + 1) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← norm_toJet, toJet_mk, WithLp.prod_norm_eq_of_L1,
        PiLp.norm_eq_of_L1]
      have hlast_norm : ‖lastHolderOne hU_conv f‖ ≤ 2 * ‖f‖ := by
        dsimp only [lastHolderOne]
        rw [HolderSpace.norm_def,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
        have h1 : ‖f.iteratedFDeriv (Fin.last k).castSucc‖ ≤ ‖f‖ :=
          norm_iteratedFDeriv_le f (Fin.last k).castSucc
        have h2 : (nnHolderNorm 1 (f.iteratedFDeriv (Fin.last k).castSucc : _) : ℝ) ≤ ‖f‖ := by
          exact_mod_cast
            (holderWith_one_iteratedFDeriv_of_lt hU_conv f (Fin.last k)).nnholderNorm_le
        linarith
      have hinc : ‖HolderSpace.inclusionL hγ1 (lastHolderOne hU_conv f)‖ ≤ 2 * M * ‖f‖ := by
        calc ‖HolderSpace.inclusionL hγ1 (lastHolderOne hU_conv f)‖
            ≤ ‖HolderSpace.inclusionL (X := closure (U : Set E)) (Y := E [×k]→L[ℝ] F) hγ1‖ *
                ‖lastHolderOne hU_conv f‖ := (HolderSpace.inclusionL hγ1).le_opNorm _
          _ ≤ M * (2 * ‖f‖) := by
              have hM_nonneg : 0 ≤ M := zero_le_one.trans hM1
              exact mul_le_mul (HolderSpace.norm_inclusionL_le hγ1) hlast_norm (norm_nonneg _)
                hM_nonneg
          _ = 2 * M * ‖f‖ := by ring
      have hsum : ∑ j : Fin k, ‖f.iteratedFDeriv j.castSucc.castSucc‖ ≤ ‖f‖ := by
        rw [norm_eq f]
        refine le_trans ?_ (le_add_of_nonneg_right (NNReal.coe_nonneg _))
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hnn1 : 0 ≤ ‖f.iteratedFDeriv (Fin.last (k + 1))‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖f.iteratedFDeriv (Fin.last k).castSucc‖ := norm_nonneg _
        linarith
      change (∑ j : Fin k, ‖f.iteratedFDeriv j.castSucc.castSucc‖) +
          ‖HolderSpace.inclusionL hγ1 (lastHolderOne hU_conv f)‖ ≤ (2 * M + 1) * ‖f‖
      linarith

@[simp]
theorem inclusionOrderL_apply (hU_bdd : Bornology.IsBounded (U : Set E))
    (hU_conv : Convex ℝ (U : Set E)) {α γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : DomainCkHolderSpace (k + 1) α U F) (x : closure (U : Set E)) :
    inclusionOrderL hU_bdd hU_conv hγ1 f x = f x := by
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  change ((fieldL ⟨0, k.succ_pos⟩ (toJet (inclusionOrderL hU_bdd hU_conv hγ1 f))) x).curry0 =
    ((fieldL ⟨0, (k + 1).succ_pos⟩ (toJet f)) x).curry0
  unfold inclusionOrderL
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [toJet_mk]
  cases k with
  | zero =>
    change ((fieldL (Fin.last 0) _) x).curry0 = ((fieldL (Fin.last 0).castSucc _) x).curry0
    rw [fieldL_last, fieldL_castSucc, WithLp.ofLp_toLp,
      HolderSpace.toBoundedContinuousFunction_inclusionL]
    dsimp only [lastHolderOne]
    rw [HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
      iteratedFDeriv_eq_fieldL, fieldL_castSucc]
  | succ k' =>
    change ((fieldL (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)).castSucc _) x).curry0 =
      ((fieldL (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)).castSucc.castSucc _) x).curry0
    rw [fieldL_castSucc, fieldL_castSucc, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      iteratedFDeriv_eq_fieldL, fieldL_castSucc]

/-- Total boundedness criterion in `DomainCkHolderSpace`: a subset is totally bounded whenever all
lower derivative projections and the top Hölder projection are totally bounded. -/
private theorem totallyBounded_of_projections {S : Set (DomainCkHolderSpace k α U F)}
    (hlow : ∀ j : Fin k, TotallyBounded ((fun f : DomainCkHolderSpace k α U F ↦
      f.iteratedFDeriv j.castSucc) '' S))
    (htop : TotallyBounded ((fun f : DomainCkHolderSpace k α U F ↦
      f.iteratedFDerivHolder) '' S)) :
    TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let δ : ℝ := ε / (2 * ((k : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlow_cov : ∀ j : Fin k, ∃ t : Set (closure (U : Set E) →ᵇ (E [×j.castSucc]→L[ℝ] F)),
      t.Finite ∧ ((fun f : DomainCkHolderSpace k α U F ↦ f.iteratedFDeriv j.castSucc) '' S) ⊆
        ⋃ c ∈ t, Metric.ball c δ := fun j ↦ Metric.totallyBounded_iff.1 (hlow j) δ hδ
  choose tlow htlow_fin htlow_sub using hlow_cov
  obtain ⟨ttop, httop_fin, httop_sub⟩ := Metric.totallyBounded_iff.1 htop δ hδ
  let T : Set ((∀ j : Fin k, closure (U : Set E) →ᵇ (E [×j.castSucc]→L[ℝ] F)) ×
      HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F)) :=
    (Set.univ.pi tlow) ×ˢ ttop
  have hT_fin : T.Finite := (Set.Finite.pi fun j ↦ htlow_fin j).prod httop_fin
  let cell (p : (∀ j : Fin k, closure (U : Set E) →ᵇ (E [×j.castSucc]→L[ℝ] F)) ×
      HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F)) :
      Set (DomainCkHolderSpace k α U F) :=
    {f ∈ S | (∀ j : Fin k, dist (f.iteratedFDeriv j.castSucc) (p.1 j) < δ) ∧
      dist f.iteratedFDerivHolder p.2 < δ}
  have hpick_ex : ∀ p : (∀ j : Fin k, closure (U : Set E) →ᵇ (E [×j.castSucc]→L[ℝ] F)) ×
      HolderSpace α (closure (U : Set E)) (E [×k]→L[ℝ] F),
      ∃ g : DomainCkHolderSpace k α U F, (cell p).Nonempty → g ∈ cell p := fun p ↦ by
    by_cases h : (cell p).Nonempty
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose pick hpick using hpick_ex
  refine ⟨pick '' T, hT_fin.image pick, fun f hf ↦ ?_⟩
  have hfj : ∀ j : Fin k, ∃ c ∈ tlow j, dist (f.iteratedFDeriv j.castSucc) c < δ := fun j ↦ by
    obtain ⟨c, hc, hdist⟩ := Set.mem_iUnion₂.1 (htlow_sub j ⟨f, hf, rfl⟩)
    exact ⟨c, hc, Metric.mem_ball.1 hdist⟩
  choose c hc_mem hc_dist using hfj
  obtain ⟨d, hd_mem, hd_ball⟩ := Set.mem_iUnion₂.1 (httop_sub ⟨f, hf, rfl⟩)
  have hd_dist : dist f.iteratedFDerivHolder d < δ := Metric.mem_ball.1 hd_ball
  have hpT : (c, d) ∈ T := ⟨fun j _ ↦ hc_mem j, hd_mem⟩
  have hne : (cell (c, d)).Nonempty := ⟨f, hf, hc_dist, hd_dist⟩
  have hg : pick (c, d) ∈ cell (c, d) := hpick (c, d) hne
  refine Set.mem_iUnion₂.2 ⟨pick (c, d), ⟨(c, d), hpT, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← norm_toJet, toJet_sub, WithLp.prod_norm_eq_of_L1,
    PiLp.norm_eq_of_L1]
  have hlow_lt : ∀ j : Fin k, ‖((toJet f - toJet (pick (c, d))).ofLp.1 j)‖ < 2 * δ := fun j ↦ by
    have heq : (toJet f - toJet (pick (c, d))).ofLp.1 j =
        f.iteratedFDeriv j.castSucc - (pick (c, d)).iteratedFDeriv j.castSucc := by
      rw [iteratedFDeriv_eq_fieldL, iteratedFDeriv_eq_fieldL, fieldL_castSucc, fieldL_castSucc,
        WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply]
    rw [heq, ← dist_eq_norm]
    exact (dist_triangle_right _ _ (c j)).trans_lt (by linarith [hc_dist j, hg.2.1 j])
  have htop_lt : ‖(toJet f - toJet (pick (c, d))).ofLp.2‖ < 2 * δ := by
    have heq : (toJet f - toJet (pick (c, d))).ofLp.2 =
        f.iteratedFDerivHolder - (pick (c, d)).iteratedFDerivHolder := by
      rw [WithLp.ofLp_sub, Prod.snd_sub]
      rfl
    rw [heq, ← dist_eq_norm]
    exact (dist_triangle_right _ _ d).trans_lt (by linarith [hd_dist, hg.2.2])
  have hsum_le : ∑ j : Fin k, ‖(toJet f - toJet (pick (c, d))).ofLp.1 j‖ ≤ (k : ℝ) * (2 * δ) := by
    calc ∑ j : Fin k, ‖(toJet f - toJet (pick (c, d))).ofLp.1 j‖
        ≤ ∑ _j : Fin k, (2 * δ) := Finset.sum_le_sum fun j _ ↦ (hlow_lt j).le
      _ = (k : ℝ) * (2 * δ) := by simp
  have htot : (k : ℝ) * (2 * δ) + 2 * δ = ε := by
    dsimp only [δ]
    field_simp
  change (∑ j : Fin k, ‖(toJet f - toJet (pick (c, d))).ofLp.1 j‖) +
      ‖(toJet f - toJet (pick (c, d))).ofLp.2‖ < ε
  linarith

/-- A bounded subset of `HolderSpace 1 (closure U) G` maps to a totally bounded subset of
`closure U →ᵇ G` when `U` is bounded and `E, G` are finite-dimensional. -/
private theorem totallyBounded_bcf_of_holderOne [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (hU_bdd : Bornology.IsBounded (U : Set E))
    {S : Set (closure (U : Set E) →ᵇ G)} {R : ℝ≥0}
    (hS : ∀ g ∈ S, ‖g‖ ≤ R ∧ HolderWith R 1 g) :
    TotallyBounded S := by
  let _ : CompactSpace (closure (U : Set E)) := compactSpace_closure hU_bdd
  let _ : ProperSpace G := FiniteDimensional.proper ℝ G
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  have h01 : (0 : ℝ≥0) < 1 := zero_lt_one
  have hcpt := HolderSpace.isCompactOperator_inclusionL (X := closure (U : Set E)) (Y := G) h01
  let B : Set (HolderSpace 1 (closure (U : Set E)) G) :=
    Metric.closedBall 0 (2 * (R : ℝ))
  have htbB : TotallyBounded (HolderSpace.inclusionL h01.le '' B) :=
    hcpt.totallyBounded_image_closedBall (2 * (R : ℝ))
  have htb_img : TotallyBounded
      (HolderSpace.toBoundedContinuousFunctionCLM '' (HolderSpace.inclusionL h01.le '' B)) :=
    htbB.image HolderSpace.toBoundedContinuousFunctionCLM.uniformContinuous
  refine htb_img.subset ?_
  intro g hg
  obtain ⟨hgnorm, hghold⟩ := hS g hg
  let h1 : HolderSpace 1 (closure (U : Set E)) G :=
    HolderSpace.ofBoundedContinuousFunction g hghold.memHolder
  refine ⟨HolderSpace.inclusionL h01.le h1, ⟨h1, ?_, rfl⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, HolderSpace.norm_def]
    dsimp only [h1]
    rw [HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    have hnn : (nnHolderNorm 1 (g : closure (U : Set E) → G) : ℝ) ≤ R := by
      exact_mod_cast hghold.nnholderNorm_le
    linarith
  · rw [HolderSpace.toBoundedContinuousFunctionCLM_apply,
      HolderSpace.toBoundedContinuousFunction_inclusionL]
    dsimp only [h1]
    rw [HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]

/-- **Compactness of the Hölder exponent embedding**: on a bounded convex open set `U` in a
finite-dimensional space, `C^{k,β}(closure U) → C^{k,γ}(closure U)` is a compact operator whenever
`γ < β`. -/
theorem isCompactOperator_inclusionExponentL [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    {γ β : ℝ≥0} (hγβ : γ < β) :
    IsCompactOperator (inclusionExponentL (k := k) (U := U) (F := F) hU_bdd hγβ.le) := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let _ : CompactSpace (closure (U : Set E)) := compactSpace_closure hU_bdd
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (inclusionExponentL (k := k) (U := U) (F := F) hU_bdd hγβ.le :
      DomainCkHolderSpace k β U F →ₗ[ℝ] DomainCkHolderSpace k γ U F) one_pos).2 ?_
  refine totallyBounded_of_projections ?_ ?_
  · intro j
    let _ : FiniteDimensional ℝ (E [×j.castSucc]→L[ℝ] F) :=
      finiteDimensional_continuousMultilinearMap j.castSucc
    refine totallyBounded_bcf_of_holderOne hU_bdd (R := 1) ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
    have heq : (inclusionExponentL hU_bdd hγβ.le f).iteratedFDeriv j.castSucc =
        f.iteratedFDeriv j.castSucc := by
      unfold inclusionExponentL
      simp only [iteratedFDeriv_eq_fieldL, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, toJet_mk, fieldL_castSucc]
    simp only [ContinuousLinearMap.coe_coe]
    rw [heq]
    refine ⟨(norm_iteratedFDeriv_le f j.castSucc).trans hf1,
      (holderWith_one_iteratedFDeriv_of_lt hU_conv f j).mono (by exact_mod_cast hf1)⟩
  · let _ : FiniteDimensional ℝ (E [×k]→L[ℝ] F) := finiteDimensional_continuousMultilinearMap k
    let _ : ProperSpace (E [×k]→L[ℝ] F) := FiniteDimensional.proper ℝ _
    have hcpt := HolderSpace.isCompactOperator_inclusionL
      (X := closure (U : Set E)) (Y := E [×k]→L[ℝ] F) hγβ
    refine (hcpt.totallyBounded_image_closedBall 1).subset ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
    have heq : (inclusionExponentL hU_bdd hγβ.le f).iteratedFDerivHolder =
        HolderSpace.inclusionL hγβ.le f.iteratedFDerivHolder := by
      unfold inclusionExponentL
      simp only [iteratedFDerivHolder, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, toJet_mk, WithLp.ofLp_toLp]
    simp only [ContinuousLinearMap.coe_coe]
    rw [heq]
    refine ⟨f.iteratedFDerivHolder, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖f.iteratedFDerivHolder‖
        = ‖WithLp.snd (toJet f)‖ := rfl
      _ ≤ ‖WithLp.fst (toJet f)‖ + ‖WithLp.snd (toJet f)‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ = ‖toJet f‖ := (WithLp.prod_norm_eq_of_L1 (toJet f)).symm
      _ = ‖f‖ := norm_toJet f
      _ ≤ 1 := hf1

/-- **Compactness of the derivative-order embedding**: on a bounded convex open set `U` in a
finite-dimensional space, `C^{k+1,α}(closure U) → C^{k,γ}(closure U)` is a compact operator
whenever `γ < 1` (including `γ = 0`). -/
theorem isCompactOperator_inclusionOrderL [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    {α γ : ℝ≥0} (hγ1 : γ < 1) :
    IsCompactOperator
      (inclusionOrderL (k := k) (U := U) (F := F) hU_bdd hU_conv (α := α) hγ1.le) := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let _ : CompactSpace (closure (U : Set E)) := compactSpace_closure hU_bdd
  let _ : BoundedSpace (closure (U : Set E)) := boundedSpace_closure hU_bdd
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (inclusionOrderL (k := k) (U := U) (F := F) hU_bdd hU_conv (α := α) hγ1.le :
      DomainCkHolderSpace (k + 1) α U F →ₗ[ℝ] DomainCkHolderSpace k γ U F) one_pos).2 ?_
  refine totallyBounded_of_projections ?_ ?_
  · intro j
    let _ : FiniteDimensional ℝ (E [×j.castSucc]→L[ℝ] F) :=
      finiteDimensional_continuousMultilinearMap j.castSucc
    refine totallyBounded_bcf_of_holderOne hU_bdd (R := 1) ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
    have heq : (inclusionOrderL hU_bdd hU_conv hγ1.le f).iteratedFDeriv j.castSucc =
        f.iteratedFDeriv j.castSucc.castSucc := by
      unfold inclusionOrderL
      simp only [iteratedFDeriv_eq_fieldL, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, toJet_mk, fieldL_castSucc]
    simp only [ContinuousLinearMap.coe_coe]
    rw [heq]
    refine ⟨(norm_iteratedFDeriv_le f j.castSucc.castSucc).trans hf1,
      (holderWith_one_iteratedFDeriv_of_lt hU_conv f j.castSucc).mono (by exact_mod_cast hf1)⟩
  · let _ : FiniteDimensional ℝ (E [×k]→L[ℝ] F) := finiteDimensional_continuousMultilinearMap k
    let _ : ProperSpace (E [×k]→L[ℝ] F) := FiniteDimensional.proper ℝ _
    have hcpt := HolderSpace.isCompactOperator_inclusionL
      (X := closure (U : Set E)) (Y := E [×k]→L[ℝ] F) hγ1
    refine (hcpt.totallyBounded_image_closedBall 2).subset ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hf
    let h1 : HolderSpace 1 (closure (U : Set E)) (E [×k]→L[ℝ] F) :=
      HolderSpace.ofBoundedContinuousFunction (f.iteratedFDeriv (Fin.last k).castSucc)
        (holderWith_one_iteratedFDeriv_of_lt hU_conv f (Fin.last k)).memHolder
    have heq : (inclusionOrderL hU_bdd hU_conv hγ1.le f).iteratedFDerivHolder =
        HolderSpace.inclusionL hγ1.le h1 := by
      unfold inclusionOrderL
      simp only [iteratedFDerivHolder, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, toJet_mk, WithLp.ofLp_toLp]
      rfl
    simp only [ContinuousLinearMap.coe_coe]
    rw [heq]
    refine ⟨h1, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, HolderSpace.norm_def]
    dsimp only [h1]
    rw [HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    have h1a : ‖f.iteratedFDeriv (Fin.last k).castSucc‖ ≤ 1 :=
      (norm_iteratedFDeriv_le f (Fin.last k).castSucc).trans hf1
    have h1b : (nnHolderNorm 1 (f.iteratedFDeriv (Fin.last k).castSucc : _) : ℝ) ≤ 1 := by
      have hn : (nnHolderNorm 1 (f.iteratedFDeriv (Fin.last k).castSucc : _) : ℝ) ≤ ‖f‖ := by
        exact_mod_cast (holderWith_one_iteratedFDeriv_of_lt hU_conv f (Fin.last k)).nnholderNorm_le
      exact hn.trans hf1
    linarith

end Embeddings

end API

/-- The closed submodule of `C^{k,α}(closure U, F)` maps vanishing on `frontier U`. -/
def zeroBoundarySubmodule (k : ℕ) (α : ℝ≥0) (U : TopologicalSpace.Opens E) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (DomainCkHolderSpace k α U F) where
  carrier := {f | ∀ z : E, ∀ hz : z ∈ frontier (U : Set E), f ⟨z, frontier_subset_closure hz⟩ = 0}
  zero_mem' z _ := by simp
  add_mem' {f g} hf hg z hz := by simp [hf z hz, hg z hz]
  smul_mem' c {f} hf z hz := by simp [hf z hz]

section ZeroBoundary

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {α : ℝ≥0} {U : TopologicalSpace.Opens E}

theorem mem_zeroBoundarySubmodule_iff {f : DomainCkHolderSpace k α U F} :
    f ∈ zeroBoundarySubmodule k α U F ↔
      ∀ z : E, ∀ hz : z ∈ frontier (U : Set E), f ⟨z, frontier_subset_closure hz⟩ = 0 :=
  Iff.rfl

/-- Vanishing on `frontier U` defines a closed (hence Banach) subspace of `C^{k,α}(closure U)`. -/
theorem isClosed_zeroBoundarySubmodule :
    IsClosed (zeroBoundarySubmodule k α U F : Set (DomainCkHolderSpace k α U F)) := by
  have hset : (zeroBoundarySubmodule k α U F : Set (DomainCkHolderSpace k α U F)) =
      ⋂ (z : E) (hz : z ∈ frontier (U : Set E)),
        (fun f : DomainCkHolderSpace k α U F ↦ f ⟨z, frontier_subset_closure hz⟩) ⁻¹' {0} := by
    ext f
    simp [zeroBoundarySubmodule]
  rw [hset]
  refine isClosed_iInter fun z ↦ isClosed_iInter fun hz ↦ isClosed_singleton.preimage ?_
  have hev : Continuous (fun f : DomainCkHolderSpace k α U F ↦
      (f.iteratedFDeriv ⟨0, k.succ_pos⟩ ⟨z, frontier_subset_closure hz⟩).curry0) :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp
      ((BoundedContinuousFunction.evalCLM ℝ
          (β := E [×(⟨0, k.succ_pos⟩ : Fin (k + 1))]→L[ℝ] F)
          ⟨z, frontier_subset_closure hz⟩).continuous.comp
        (iteratedFDerivL ⟨0, k.succ_pos⟩).continuous)
  exact hev

instance instCompleteSpaceZeroBoundary [CompleteSpace F] :
    CompleteSpace (zeroBoundarySubmodule k α U F) :=
  isClosed_zeroBoundarySubmodule.completeSpace_coe

end ZeroBoundary

attribute [irreducible]
  instNormedAddCommGroup instNormedSpace _root_.PaperLib.PDE.DomainCkHolderSpace

end DomainCkHolderSpace

end DomainCkHolderSpace

end PaperLib.PDE
