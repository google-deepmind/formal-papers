/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Basic
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.RContinuity

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import PaperLib.Analysis.FormalizedPaper.XuRecurrence
import PaperLib.Optimization.MonotoneOperator.Perturbation
import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Transformed Resolvents, Warped Resolvents, and Halpern–Wittmann Convergence

This module consolidates the Bùi–Combettes transformed resolvent $T_F^v = v \circ (F + v)^{-1}$
and warped resolvent $J_F^v = (F + v)^{-1} \circ v$, pair-monotonicity calculus extensions,
weak-strong closed-graph bridges, and Halpern–Wittmann strong convergence under eventually
nonnegative step sizes on real inner product and Hilbert spaces:

1. **Sequential weak-to-strong closed-graph criteria**: finite-dimensional closed-graph
   operators and maximally monotone operators satisfy
   `PaperLib.MonotoneOperator.IsSeqWeakToStrongClosed`
   (`PaperLib.MonotoneOperator.isSeqWeakToStrongClosed_of_isClosed`,
   `PaperLib.MonotoneOperator.isSeqWeakToStrongClosed_of_isMaximalMonotone`), with a separation
   witness (`PaperLib.MonotoneOperator.exists_nontrivial_not_isSeqWeakToStrongClosed`).
2. **Pair-monotonicity bridges**: identity strong-monotonicity equivalence, injectivity of `v` on
   `effectiveDomain F` and uniqueness of zeros under strong pair monotonicity, right-slot addition
   and domain translation (`PaperLib.MonotoneOperator.isSetPairStronglyMonotone_ofFun_id_iff`,
   `PaperLib.MonotoneOperator.injOn_effectiveDomain_of_isSetPairStronglyMonotone`,
   `PaperLib.MonotoneOperator.subsingleton_zeroSet_of_isSetPairStronglyMonotone_pair`).
3. **Transformed and warped resolvent calculus**: set-valued fixed points
   (`PaperLib.MonotoneOperator.setFixedPoints`),
   `PaperLib.MonotoneOperator.setTransformedResolvent`,
   `PaperLib.MonotoneOperator.setWarpedResolvent`, and totalized single-valued selectors
   `PaperLib.MonotoneOperator.transformedResolvent` and
   `PaperLib.MonotoneOperator.warpedResolvent`, together with domain, range, fixed-point, zero-set,
   firm nonexpansiveness, strong-monotonicity contraction, and primal Lipschitz stability bounds.
4. **Halpern–Wittmann strong convergence**: convergence to
   `Metric.nearestPointProj (Function.fixedPoints T) u` under eventually nonnegative step sizes
   for $k \ge 0$ (`PaperLib.MonotoneOperator.tendsto_nearestPointProj_of_halpernSeq`) and
   $k \ge 1$ (`PaperLib.MonotoneOperator.tendsto_nearestPointProj_of_halpernSeq_ge_one`).
5. **Nontrivial and sharpness witnesses**: concrete non-monotone firmly nonexpansive and
   contractive pair-monotone resolvents, non-uniqueness of warped resolvents when `v` is not
   injective, and sharpness examples for Halpern–Wittmann step sizes.

## Main definitions

- `PaperLib.MonotoneOperator.setFixedPoints`: fixed-point set $\{x \mid x \in T(x)\}$ of a
  set-valued operator.
- `PaperLib.MonotoneOperator.setTransformedResolvent`: set-valued transformed resolvent
  $T_F^v(w) = v\bigl((F + v)^{-1}(w)\bigr)$.
- `PaperLib.MonotoneOperator.setWarpedResolvent`: set-valued warped resolvent
  $J_F^v(x) = (F + v)^{-1}(v(x))$.
- `PaperLib.MonotoneOperator.transformedResolvent`: totalized single-valued selector for
  `setTransformedResolvent`, returning `0` outside `operatorRange (opAdd F (ofFun v))`.
- `PaperLib.MonotoneOperator.warpedResolvent`: totalized single-valued selector for
  `setWarpedResolvent`, returning `0` outside `v ⁻¹' operatorRange (opAdd F (ofFun v))`.

## Main results

- `PaperLib.MonotoneOperator.isSeqWeakToStrongClosed_of_isClosed`,
  `PaperLib.MonotoneOperator.isSeqWeakToStrongClosed_of_isMaximalMonotone`
- `PaperLib.MonotoneOperator.isSetPairStronglyMonotone_ofFun_id_iff`,
  `PaperLib.MonotoneOperator.injOn_effectiveDomain_of_isSetPairStronglyMonotone`,
  `PaperLib.MonotoneOperator.subsingleton_zeroSet_of_isSetPairStronglyMonotone_pair`,
  `PaperLib.MonotoneOperator.isSetPairMonotone_opAdd_right`,
  `PaperLib.MonotoneOperator.isSetPairMonotone_opAdd_ofFun_right`
- `PaperLib.MonotoneOperator.effectiveDomain_setTransformedResolvent`,
  `PaperLib.MonotoneOperator.operatorRange_setTransformedResolvent_eq`,
  `PaperLib.MonotoneOperator.setFixedPoints_setTransformedResolvent_eq_image`,
  `PaperLib.MonotoneOperator.setFixedPoints_setWarpedResolvent`
- `PaperLib.MonotoneOperator.subsingleton_setTransformedResolvent`,
  `PaperLib.MonotoneOperator.isFirmlyNonexpansive_transformedResolvent`,
  `PaperLib.MonotoneOperator.isFirmlyNonexpansive_transformedResolvent_of_surjective`,
  `PaperLib.MonotoneOperator.norm_transformedResolvent_sub_le`,
  `PaperLib.MonotoneOperator.contractingWith_transformedResolvent_of_stronglyMonotone`,
  `PaperLib.MonotoneOperator.mem_zeroSet_opAdd_ofFun_iff_mem_opAdd`,
  `PaperLib.MonotoneOperator.transformedResolvent_sub_smul_eq_of_mem_zeroSet`
- `PaperLib.MonotoneOperator.isAtMostSingleValued_setWarpedResolvent`,
  `PaperLib.MonotoneOperator.strong_ineq_of_mem_setWarpedResolvent`,
  `PaperLib.MonotoneOperator.norm_v_sub_le_of_mem_setWarpedResolvent`,
  `PaperLib.MonotoneOperator.norm_sub_le_of_mem_setWarpedResolvent`,
  `PaperLib.MonotoneOperator.norm_sub_le_of_mem_setWarpedResolvent_of_stronglyMonotone`,
  `PaperLib.MonotoneOperator.norm_sub_le_of_mem_setWarpedResolvent_of_lipschitz`
- `PaperLib.MonotoneOperator.tendsto_nearestPointProj_of_halpernSeq`,
  `PaperLib.MonotoneOperator.tendsto_nearestPointProj_of_halpernSeq_ge_one`

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  `doi:10.1007/978-3-319-48311-5`.
- M. N. Bùi and P. L. Combettes, "Warped proximal iterations for monotone inclusions",
  *J. Math. Anal. Appl.* **491** (2020), no. 1, 124315, `doi:10.1016/j.jmaa.2020.124315`.
- B. R. Halpern, "Fixed points of nonexpanding maps", *Bull. Amer. Math. Soc.* **73** (1967),
  957–961, `doi:10.1090/s0002-9904-1967-11864-0`.
- R. T. Rockafellar, "Monotone operators and the proximal point algorithm", *SIAM J. Control
  Optim.* **14** (1976), no. 5, 877–898, `doi:10.1137/0314056`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, Berlin, 1998, `doi:10.1007/978-3-642-02431-3`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, Cambridge University Press, 2022, `doi:10.1017/9781009160865`.
- R. Wittmann, "Approximation of fixed points of nonexpansive mappings", *Arch. Math. (Basel)*
  **58** (1992), 486–491, `doi:10.1007/bf01322455`.
- H.-K. Xu, "Iterative algorithms for nonlinear operators", *J. London Math. Soc. (2)* **66**
  (2002), 240–256, `doi:10.1112/s0024610702003332`.
* Ba Khiet Le, Zakaria Mazgouri, Michel Théra, *Splitting Algorithms Using Pairs Monotonicity to
  Solve the Sum of Two Non-monotone Operators Problem*, arXiv:2609.27974 (2026) (source licensed
  under CC BY 4.0).

## Tags

warped resolvent, transformed resolvent, pair monotonicity, monotone operator, Halpern iteration
-/

open Bornology Filter Set Topology
open _root_.MonotoneOperator
open scoped InnerProductSpace NNReal

public section

namespace PaperLib.MonotoneOperator

/-! ### Weak-Strong Sequentially Closed Graphs -/

section WeakStrongClosedGraph

/-- In finite dimensions, every operator with a closed graph is sequentially weak-to-strong
closed. -/
theorem isSeqWeakToStrongClosed_of_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace F] {A : E → Set F} (hA : IsClosed (graph A)) :
    IsSeqWeakToStrongClosed A := fun x u x₀ u₀ hmem hx hu ↦ by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  have hx_strong := TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact
    (isCompact_closedBall (0 : E) C)
    (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hC (x k) (mem_range_self k))) hx
  have hprod : Tendsto (fun n ↦ (x n, u n)) atTop (𝓝 (x₀, u₀)) := by
    rw [nhds_prod_eq]
    exact hx_strong.prodMk hu
  exact (mem_graph_iff (A := A) (p := (x₀, u₀))).mp <| hA.mem_of_tendsto hprod
    (Eventually.of_forall fun n ↦ (mem_graph_iff (A := A) (p := (x n, u n))).mpr (hmem n))

/-- Every maximally monotone operator is sequentially weak-to-strong closed. -/
theorem isSeqWeakToStrongClosed_of_isMaximalMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A) :
    IsSeqWeakToStrongClosed A :=
  fun _ _ _ _ hmem hx hu ↦ hA.mem_of_tendsto_toWeakSpace_of_tendsto hx hu hmem

end WeakStrongClosedGraph

/-! ### Pair-Monotonicity Extensions -/

section PairMonotonicityExtensions

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $\alpha$-strong pair monotonicity with `ofFun id` coincides with
`MonotoneOperator.IsSetStronglyMonotone`. -/
theorem isSetPairStronglyMonotone_ofFun_id_iff {α : ℝ} {F : H → Set H} :
    IsSetPairStronglyMonotone α F (ofFun id) ↔ IsSetStronglyMonotone α F := by
  rw [isSetPairStronglyMonotone_ofFun_right_iff, isSetStronglyMonotone_iff]
  refine ⟨fun h _ _ _ _ hu₁ hu₂ ↦ ?_, fun h _ _ _ _ hu₁ hu₂ ↦ ?_⟩ <;> rw [real_inner_comm]
  · exact h hu₁ hu₂
  · exact h hu₁ hu₂

/-- If `(F, ofFun v)` is $\alpha$-strongly pair monotone ($\alpha > 0$), then `v` is injective on
`effectiveDomain F`. -/
theorem injOn_effectiveDomain_of_isSetPairStronglyMonotone {α : ℝ} {F : H → Set H} {v : H → H}
    (h : IsSetPairStronglyMonotone α F (ofFun v)) (hα : 0 < α) :
    Set.InjOn v (effectiveDomain F) := fun x hx y hy hvxy ↦ by
  obtain ⟨u₁, hu₁⟩ := mem_effectiveDomain_iff.mp hx
  obtain ⟨u₂, hu₂⟩ := mem_effectiveDomain_iff.mp hy
  have hineq := isSetPairStronglyMonotone_ofFun_right_iff.mp h hu₁ hu₂
  rw [hvxy, sub_self, inner_zero_right] at hineq
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [norm_nonneg (x - y), nonpos_of_mul_nonpos_right hineq hα]))

/-- If `(F, ofFun v)` is $\alpha$-strongly pair monotone ($\alpha > 0$) and
`effectiveDomain F = Set.univ`, then `v` is injective. -/
theorem injective_of_isSetPairStronglyMonotone {α : ℝ} {F : H → Set H} {v : H → H}
    (h : IsSetPairStronglyMonotone α F (ofFun v)) (hα : 0 < α)
    (hdom : effectiveDomain F = Set.univ) : Function.Injective v := by
  rw [← Set.injOn_univ, ← hdom]
  exact injOn_effectiveDomain_of_isSetPairStronglyMonotone h hα

/-- If `(F₁, F₂)` is $\alpha$-strongly pair monotone ($\alpha > 0$), then
`zeroSet F₁ ∩ effectiveDomain F₂` is a subsingleton. -/
theorem subsingleton_zeroSet_inter_effectiveDomain_of_isSetPairStronglyMonotone {α : ℝ}
    {F₁ F₂ : H → Set H} (h : IsSetPairStronglyMonotone α F₁ F₂) (hα : 0 < α) :
    (zeroSet F₁ ∩ effectiveDomain F₂).Subsingleton := by
  rintro x ⟨hx₀, hxd⟩ y ⟨hy₀, hyd⟩
  obtain ⟨v₁, hv₁⟩ := mem_effectiveDomain_iff.mp hxd
  obtain ⟨v₂, hv₂⟩ := mem_effectiveDomain_iff.mp hyd
  have hineq := h (mem_zeroSet_iff.mp hx₀) (mem_zeroSet_iff.mp hy₀) hv₁ hv₂
  rw [sub_self, inner_zero_left] at hineq
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [norm_nonneg (x - y), nonpos_of_mul_nonpos_right hineq hα]))

/-- If `(F₁, F₂)` is $\alpha$-strongly pair monotone ($\alpha > 0$) and
`zeroSet F₁ ⊆ effectiveDomain F₂`, then `zeroSet F₁` is a subsingleton. -/
theorem subsingleton_zeroSet_of_isSetPairStronglyMonotone_subset {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsSetPairStronglyMonotone α F₁ F₂) (hα : 0 < α)
    (hsub : zeroSet F₁ ⊆ effectiveDomain F₂) : (zeroSet F₁).Subsingleton :=
  fun _ hx _ hy ↦ subsingleton_zeroSet_inter_effectiveDomain_of_isSetPairStronglyMonotone h hα
    ⟨hx, hsub hx⟩ ⟨hy, hsub hy⟩

/-- If `(F, ofFun v)` is $\alpha$-strongly pair monotone ($\alpha > 0$), then `zeroSet F` is a
subsingleton. -/
theorem subsingleton_zeroSet_of_isSetPairStronglyMonotone_pair {α : ℝ} {F : H → Set H}
    {v : H → H} (h : IsSetPairStronglyMonotone α F (ofFun v)) (hα : 0 < α) :
    (zeroSet F).Subsingleton :=
  subsingleton_zeroSet_of_isSetPairStronglyMonotone_subset h hα fun x _ ↦
    mem_effectiveDomain_iff.mpr ⟨v x, rfl⟩

/-- Pair monotonicity is preserved under Minkowski addition in the right slot. -/
theorem isSetPairMonotone_opAdd_right {F₁ F₂ G₂ : ι → Set H}
    (hF : IsSetPairMonotone F₁ F₂) (hG : IsSetPairMonotone F₁ G₂) :
    IsSetPairMonotone F₁ (opAdd F₂ G₂) :=
  (hF.symm.opAdd_left hG.symm).symm

/-- Adding `ofFun v` to `F` preserves pair monotonicity with `ofFun v`. -/
theorem isSetPairMonotone_opAdd_ofFun_right {F : H → Set H} {v : H → H}
    (h : IsSetPairMonotone F (ofFun v)) : IsSetPairMonotone (opAdd F (ofFun v)) (ofFun v) := by
  refine h.opAdd_left (isSetPairMonotone_ofFun_right_iff.mpr fun x y _ _ hv₁ hv₂ ↦ ?_)
  rw [mem_ofFun_iff] at hv₁ hv₂
  subst hv₁
  subst hv₂
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Domain translation preserves set-valued pair monotonicity. -/
theorem isSetPairMonotone_comp_add {F₁ F₂ : H → Set H} (h : IsSetPairMonotone F₁ F₂) (a : H) :
    IsSetPairMonotone (fun x ↦ F₁ (x + a)) (fun x ↦ F₂ (x + a)) :=
  fun _ _ _ _ _ _ hu₁ hu₂ hv₁ hv₂ ↦ h hu₁ hu₂ hv₁ hv₂

/-- Domain translation preserves $\alpha$-strong pair monotonicity with the same constant. -/
theorem isSetPairStronglyMonotone_comp_add {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsSetPairStronglyMonotone α F₁ F₂) (a : H) :
    IsSetPairStronglyMonotone α (fun x ↦ F₁ (x + a)) (fun x ↦ F₂ (x + a)) :=
  fun _ _ _ _ _ _ hu₁ hu₂ hv₁ hv₂ ↦ by
    simpa only [add_sub_add_right_eq_sub] using h hu₁ hu₂ hv₁ hv₂

end PairMonotonicityExtensions

/-! ### Transformed and Warped Resolvents -/

section SetFixedPointsAndResolvents

/-- The set of fixed points $\{x \mid x \in T(x)\}$ of a set-valued map
`T : α → Set α`. -/
@[expose]
def setFixedPoints {α : Type*} (T : α → Set α) : Set α := {x | x ∈ T x}

/-- Definitional unfolding of `PaperLib.MonotoneOperator.setFixedPoints`. -/
theorem setFixedPoints_def {α : Type*} (T : α → Set α) : setFixedPoints T = {x | x ∈ T x} := rfl

/-- Membership characterization for `PaperLib.MonotoneOperator.setFixedPoints`. -/
@[simp, grind =]
theorem mem_setFixedPoints_iff {α : Type*} {T : α → Set α} {x : α} :
    x ∈ setFixedPoints T ↔ x ∈ T x := Iff.rfl

/-- Fixed points of `ofFun T` coincide with `Function.fixedPoints T`. -/
@[simp]
theorem setFixedPoints_ofFun {α : Type*} (T : α → α) :
    setFixedPoints (ofFun T) = Function.fixedPoints T := by
  ext x
  simp only [mem_setFixedPoints_iff, mem_ofFun_iff, Function.mem_fixedPoints,
    Function.IsFixedPt, eq_comm]

section SetResolvents

variable {H : Type*} [Add H]

/-- The set-valued transformed resolvent $T_F^v(w) = v\bigl((F + v)^{-1}(w)\bigr)$ of a
set-valued operator `F : H → Set H` with respect to `v : H → H`. -/
@[expose]
def setTransformedResolvent (F : H → Set H) (v : H → H) (w : H) : Set H :=
  v '' opInv (opAdd F (ofFun v)) w

/-- Definitional unfolding of `PaperLib.MonotoneOperator.setTransformedResolvent`. -/
theorem setTransformedResolvent_def (F : H → Set H) (v : H → H) (w : H) :
    setTransformedResolvent F v w = v '' opInv (opAdd F (ofFun v)) w := rfl

/-- Membership characterization for `PaperLib.MonotoneOperator.setTransformedResolvent`. -/
@[grind =]
theorem mem_setTransformedResolvent_iff {F : H → Set H} {v : H → H} {w u : H} :
    u ∈ setTransformedResolvent F v w ↔
      ∃ x : H, (∃ fx ∈ F x, fx + v x = w) ∧ v x = u := by
  simp only [setTransformedResolvent_def, mem_image, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff]
  constructor
  · rintro ⟨x, ⟨fx, hfx, _, rfl, hsum⟩, rfl⟩
    exact ⟨x, ⟨fx, hfx, hsum⟩, rfl⟩
  · rintro ⟨x, ⟨fx, hfx, hsum⟩, rfl⟩
    exact ⟨x, ⟨fx, hfx, v x, rfl, hsum⟩, rfl⟩

/-- Effective domain of `setTransformedResolvent`: $\mathrm{dom}(v \circ (F + v)^{-1}) =
\mathrm{ran}(F + v)$. -/
theorem effectiveDomain_setTransformedResolvent (F : H → Set H) (v : H → H) :
    effectiveDomain (setTransformedResolvent F v) = operatorRange (opAdd F (ofFun v)) := by
  ext w
  simp only [mem_effectiveDomain_iff, Set.Nonempty, mem_setTransformedResolvent_iff,
    mem_operatorRange_iff, mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun ⟨_, x, ⟨fx, hfx, hsum⟩, rfl⟩ ↦ ⟨x, fx, hfx, v x, rfl, hsum⟩,
    fun ⟨x, fx, hfx, _, rfl, hsum⟩ ↦ ⟨v x, x, ⟨fx, hfx, hsum⟩, rfl⟩⟩

/-- Exact range of `setTransformedResolvent`: $\mathrm{ran}(v \circ (F + v)^{-1}) =
v(\mathrm{dom}(F))$. -/
theorem operatorRange_setTransformedResolvent_eq (F : H → Set H) (v : H → H) :
    operatorRange (setTransformedResolvent F v) = v '' effectiveDomain F := by
  ext u
  simp only [mem_operatorRange_iff, mem_setTransformedResolvent_iff, Set.mem_image,
    mem_effectiveDomain_iff, Set.Nonempty]
  constructor
  · rintro ⟨_, x, ⟨fx, hfx, _⟩, rfl⟩
    exact ⟨x, ⟨fx, hfx⟩, rfl⟩
  · rintro ⟨x, ⟨fx, hfx⟩, rfl⟩
    exact ⟨fx + v x, x, ⟨fx, hfx, rfl⟩, rfl⟩

/-- The range of `setTransformedResolvent F v` is contained in `Set.range v`. -/
theorem operatorRange_setTransformedResolvent_subset (F : H → Set H) (v : H → H) :
    operatorRange (setTransformedResolvent F v) ⊆ Set.range v := by
  rw [operatorRange_setTransformedResolvent_eq]
  exact Set.image_subset_range v (effectiveDomain F)

/-- The set-valued warped resolvent $J_F^v(x) = (F + v)^{-1}(v(x))$ of `F : H → Set H` with
kernel `v : H → H`. -/
@[expose]
def setWarpedResolvent (F : H → Set H) (v : H → H) (x : H) : Set H :=
  opInv (opAdd F (ofFun v)) (v x)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.setWarpedResolvent`. -/
theorem setWarpedResolvent_def (F : H → Set H) (v : H → H) (x : H) :
    setWarpedResolvent F v x = opInv (opAdd F (ofFun v)) (v x) := rfl

/-- Membership characterization for `PaperLib.MonotoneOperator.setWarpedResolvent`. -/
@[grind =]
theorem mem_setWarpedResolvent_iff {F : H → Set H} {v : H → H} {x y : H} :
    y ∈ setWarpedResolvent F v x ↔ ∃ fy ∈ F y, fy + v y = v x := by
  simp only [setWarpedResolvent_def, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun ⟨fy, hfy, _, rfl, hsum⟩ ↦ ⟨fy, hfy, hsum⟩,
    fun ⟨fy, hfy, hsum⟩ ↦ ⟨fy, hfy, v y, rfl, hsum⟩⟩

/-- Effective domain of `setWarpedResolvent`. -/
theorem effectiveDomain_setWarpedResolvent (F : H → Set H) (v : H → H) :
    effectiveDomain (setWarpedResolvent F v) = v ⁻¹' operatorRange (opAdd F (ofFun v)) := by
  ext x
  simp only [mem_effectiveDomain_iff, Set.Nonempty, mem_setWarpedResolvent_iff,
    Set.mem_preimage, mem_operatorRange_iff, mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun ⟨y, fy, hfy, hsum⟩ ↦ ⟨y, fy, hfy, v y, rfl, hsum⟩,
    fun ⟨y, fy, hfy, _, rfl, hsum⟩ ↦ ⟨y, fy, hfy, hsum⟩⟩

/-- If `Set.range v ⊆ operatorRange (opAdd F (ofFun v))`, then `setWarpedResolvent F v` has full
effective domain `Set.univ`. -/
theorem effectiveDomain_setWarpedResolvent_eq_univ {F : H → Set H} {v : H → H}
    (h : Set.range v ⊆ operatorRange (opAdd F (ofFun v))) :
    effectiveDomain (setWarpedResolvent F v) = Set.univ := by
  rw [effectiveDomain_setWarpedResolvent]
  ext x
  simpa only [Set.mem_preimage, Set.mem_univ, iff_true] using h (Set.mem_range_self x)

end SetResolvents

section Selectors

variable {H : Type*} [Add H] [Zero H]

/-- Single-valued transformed resolvent selector $T_F^v(w)$, returning `v x` for a witness
`x ∈ (F + v)⁻¹(w)` when `w ∈ operatorRange (opAdd F (ofFun v))`, and `0` otherwise. -/
@[expose]
noncomputable def transformedResolvent (F : H → Set H) (v : H → H) (w : H) : H := by
  classical
  exact if h : ∃ x : H, w ∈ opAdd F (ofFun v) x then v (Classical.choose h) else 0

/-- Definitional unfolding of `PaperLib.MonotoneOperator.transformedResolvent`. -/
theorem transformedResolvent_def (F : H → Set H) (v : H → H) (w : H) :
    transformedResolvent F v w = by
      classical
      exact if h : ∃ x : H, w ∈ opAdd F (ofFun v) x then v (Classical.choose h) else 0 := rfl

/-- Totalized-value guard: outside `operatorRange (opAdd F (ofFun v))`, `transformedResolvent`
evaluates to `0`. -/
theorem transformedResolvent_eq_zero_of_notMem_operatorRange {F : H → Set H} {v : H → H} {w : H}
    (hw : w ∉ operatorRange (opAdd F (ofFun v))) :
    transformedResolvent F v w = 0 := by
  classical
  have hne : ¬ ∃ x : H, w ∈ opAdd F (ofFun v) x := hw
  rw [transformedResolvent_def]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Whenever `w ∈ operatorRange (opAdd F (ofFun v))`, there is a witness `x` in
`(F + v)⁻¹(w)` with `v x = transformedResolvent F v w`. -/
theorem transformedResolvent_spec {F : H → Set H} {v : H → H} {w : H}
    (hw : w ∈ operatorRange (opAdd F (ofFun v))) :
    ∃ x : H, w ∈ opAdd F (ofFun v) x ∧ v x = transformedResolvent F v w := by
  classical
  have hex : ∃ x : H, w ∈ opAdd F (ofFun v) x := hw
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  rw [transformedResolvent_def]
  exact (dite_eq_left_iff.mpr fun h ↦ absurd hex h).symm

/-- Whenever `w ∈ operatorRange (opAdd F (ofFun v))`, `transformedResolvent F v w` lies in
`setTransformedResolvent F v w`. -/
theorem transformedResolvent_mem_setTransformedResolvent {F : H → Set H} {v : H → H} {w : H}
    (hw : w ∈ operatorRange (opAdd F (ofFun v))) :
    transformedResolvent F v w ∈ setTransformedResolvent F v w := by
  obtain ⟨x, hx, hvx⟩ := transformedResolvent_spec hw
  exact hvx ▸ mem_image_of_mem v hx

/-- Single-valued warped resolvent selector $J_F^v(x)$, returning a witness from
`setWarpedResolvent F v x` when nonempty, and `0` otherwise. -/
@[expose]
noncomputable def warpedResolvent (F : H → Set H) (v : H → H) (x : H) : H := by
  classical
  exact if h : (setWarpedResolvent F v x).Nonempty then h.choose else 0

/-- Definitional unfolding of `PaperLib.MonotoneOperator.warpedResolvent`. -/
theorem warpedResolvent_def (F : H → Set H) (v : H → H) (x : H) :
    warpedResolvent F v x = by
      classical
      exact if h : (setWarpedResolvent F v x).Nonempty then h.choose else 0 := rfl

/-- Totalized-value guard: when `setWarpedResolvent F v x` is empty, `warpedResolvent F v x`
evaluates to `0`. -/
theorem warpedResolvent_eq_zero_of_not_nonempty {F : H → Set H} {v : H → H} {x : H}
    (h : ¬ (setWarpedResolvent F v x).Nonempty) :
    warpedResolvent F v x = 0 := by
  classical
  rw [warpedResolvent_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Whenever `(setWarpedResolvent F v x).Nonempty`, `warpedResolvent F v x` lies in
`setWarpedResolvent F v x`. -/
theorem warpedResolvent_spec {F : H → Set H} {v : H → H} {x : H}
    (h : (setWarpedResolvent F v x).Nonempty) :
    warpedResolvent F v x ∈ setWarpedResolvent F v x := by
  classical
  have heq : warpedResolvent F v x = h.choose := by simp only [warpedResolvent_def, h, ↓reduceDIte]
  exact heq ▸ h.choose_spec

/-- Whenever `setWarpedResolvent F v x` is a subsingleton and `y ∈ setWarpedResolvent F v x`,
`warpedResolvent F v x = y`. -/
theorem warpedResolvent_eq_of_subsingleton_mem {F : H → Set H} {v : H → H} {x y : H}
    (hsub : (setWarpedResolvent F v x).Subsingleton) (hy : y ∈ setWarpedResolvent F v x) :
    warpedResolvent F v x = y :=
  hsub (warpedResolvent_spec ⟨y, hy⟩) hy

end Selectors

section ResolventCalculusGroup

variable {H : Type*} [AddCommGroup H]

/-- Difference characterization of `setTransformedResolvent`. -/
theorem mem_setTransformedResolvent_iff_sub {F : H → Set H} {v : H → H} {w u : H} :
    u ∈ setTransformedResolvent F v w ↔ ∃ x : H, w - u ∈ F x ∧ v x = u := by
  rw [mem_setTransformedResolvent_iff]
  constructor
  · rintro ⟨x, ⟨fx, hfx, hsum⟩, rfl⟩
    exact ⟨x, by rwa [← hsum, add_sub_cancel_right], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨w - v x, hx, sub_add_cancel w (v x)⟩, rfl⟩

/-- Difference characterization of `setWarpedResolvent`. -/
theorem mem_setWarpedResolvent_iff_sub {F : H → Set H} {v : H → H} {x y : H} :
    y ∈ setWarpedResolvent F v x ↔ v x - v y ∈ F y := by
  rw [mem_setWarpedResolvent_iff]
  exact ⟨fun ⟨fy, hfy, hsum⟩ ↦ by rwa [← hsum, add_sub_cancel_right],
    fun h ↦ ⟨v x - v y, h, sub_add_cancel (v x) (v y)⟩⟩

/-- Membership characterization for fixed points of `setTransformedResolvent F v`. -/
theorem setFixedPoints_setTransformedResolvent {F : H → Set H} {v : H → H} {u : H} :
    u ∈ setFixedPoints (setTransformedResolvent F v) ↔ ∃ x ∈ zeroSet F, v x = u := by
  rw [mem_setFixedPoints_iff, mem_setTransformedResolvent_iff_sub, sub_self]
  simp only [mem_zeroSet_iff]

/-- The fixed-point set of `setTransformedResolvent F v` equals `v '' zeroSet F`. -/
theorem setFixedPoints_setTransformedResolvent_eq_image (F : H → Set H) (v : H → H) :
    setFixedPoints (setTransformedResolvent F v) = v '' zeroSet F := by
  ext u
  exact setFixedPoints_setTransformedResolvent

/-- The fixed-point set of `setWarpedResolvent F v` coincides with `zeroSet F`. -/
theorem setFixedPoints_setWarpedResolvent (F : H → Set H) (v : H → H) :
    setFixedPoints (setWarpedResolvent F v) = zeroSet F := by
  ext x
  rw [mem_setFixedPoints_iff, mem_setWarpedResolvent_iff_sub, sub_self, mem_zeroSet_iff]

end ResolventCalculusGroup

end SetFixedPointsAndResolvents

/-! ### Firm Nonexpansiveness, Contraction Bounds, and Zero-Set Bridges -/

section ResolventProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_le_inv_mul_of_mul_norm_sq_le_inner {c : ℝ} (hc : 0 < c) {a b : H}
    (h : c * ‖a‖ ^ 2 ≤ ⟪b, a⟫_ℝ) : ‖a‖ ≤ c⁻¹ * ‖b‖ := by
  rcases eq_or_lt_of_le (norm_nonneg a) with hzero | hpos
  · rw [← hzero]
    positivity
  · have hcs : c * ‖a‖ ^ 2 ≤ ‖b‖ * ‖a‖ := h.trans (real_inner_le_norm _ _)
    exact (le_inv_mul_iff₀ hc).mpr (le_of_mul_le_mul_right (by linarith) hpos)

private lemma norm_le_contraction_of_pair_ineq {c : ℝ} {L : ℝ≥0} (hc : 0 ≤ c) (hL : 0 < L)
    {a b d : H} (hd : ‖d‖ ≤ (L : ℝ) * ‖a‖) (hpair : c * ‖a‖ ^ 2 ≤ ⟪b - d, d⟫_ℝ) :
    ‖d‖ ≤ (1 + c / (L : ℝ) ^ 2)⁻¹ * ‖b‖ := by
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  have hsq : ‖d‖ ^ 2 / (L : ℝ) ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos), mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hpair
  have h1 := mul_le_mul_of_nonneg_left hsq hc
  rw [show c * (‖d‖ ^ 2 / (L : ℝ) ^ 2) = (c / (L : ℝ) ^ 2) * ‖d‖ ^ 2 by ring] at h1
  exact norm_le_inv_mul_of_mul_norm_sq_le_inner (by positivity) (by linarith)

/-- Inner-product inequality for `setTransformedResolvent`. -/
theorem inner_sq_le_of_mem_setTransformedResolvent {F : H → Set H} {v : H → H}
    (hpair : IsSetPairMonotone F (ofFun v)) {w₁ w₂ u₁ u₂ : H}
    (hu₁ : u₁ ∈ setTransformedResolvent F v w₁) (hu₂ : u₂ ∈ setTransformedResolvent F v w₂) :
    ‖u₁ - u₂‖ ^ 2 ≤ ⟪w₁ - w₂, u₁ - u₂⟫_ℝ := by
  rw [mem_setTransformedResolvent_iff_sub] at hu₁ hu₂
  obtain ⟨z₁, hz₁, rfl⟩ := hu₁
  obtain ⟨z₂, hz₂, rfl⟩ := hu₂
  have hmono := isSetPairMonotone_ofFun_right_iff.mp hpair hz₁ hz₂
  rw [show (w₁ - v z₁) - (w₂ - v z₂) = (w₁ - w₂) - (v z₁ - v z₂) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  linarith

/-- Firmly nonexpansive inequality for `setTransformedResolvent`. -/
theorem isFirmlyNonexpansive_ineq_of_mem_setTransformedResolvent {F : H → Set H} {v : H → H}
    (hpair : IsSetPairMonotone F (ofFun v)) {w₁ w₂ u₁ u₂ : H}
    (hu₁ : u₁ ∈ setTransformedResolvent F v w₁) (hu₂ : u₂ ∈ setTransformedResolvent F v w₂) :
    ‖u₁ - u₂‖ ^ 2 + ‖(w₁ - u₁) - (w₂ - u₂)‖ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
  have hineq := inner_sq_le_of_mem_setTransformedResolvent hpair hu₁ hu₂
  rw [show (w₁ - u₁) - (w₂ - u₂) = (w₁ - w₂) - (u₁ - u₂) by abel, norm_sub_sq_real (w₁ - w₂)]
  linarith

/-- If `(F, v)` is monotone, then the set-valued transformed resolvent `setTransformedResolvent F v`
is at most single-valued everywhere on `H`. -/
theorem subsingleton_setTransformedResolvent {F : H → Set H} {v : H → H}
    (hF : IsSetPairMonotone F (ofFun v)) (w : H) :
    (setTransformedResolvent F v w).Subsingleton := by
  rintro u₁ hu₁ u₂ hu₂
  have hsq := inner_sq_le_of_mem_setTransformedResolvent hF hu₁ hu₂
  rw [sub_self, inner_zero_left] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u₁ - u₂)]))

/-- Under pair monotonicity of `(F, ofFun v)`, `setTransformedResolvent F v` is at most
single-valued. -/
theorem isAtMostSingleValued_setTransformedResolvent {F : H → Set H} {v : H → H}
    (hF : IsSetPairMonotone F (ofFun v)) :
    IsAtMostSingleValued (setTransformedResolvent F v) :=
  subsingleton_setTransformedResolvent hF

/-- If `(F, v)` is monotone and `w ∈ opAdd F (ofFun v) x`, then
`transformedResolvent F v w = v x`. -/
theorem transformedResolvent_eq_of_mem {F : H → Set H} {v : H → H}
    (hF : IsSetPairMonotone F (ofFun v)) {x w : H} (hw : w ∈ opAdd F (ofFun v) x) :
    transformedResolvent F v w = v x := by
  have hmem₁ : transformedResolvent F v w ∈ setTransformedResolvent F v w :=
    transformedResolvent_mem_setTransformedResolvent ⟨x, hw⟩
  have hmem₂ : v x ∈ setTransformedResolvent F v w := mem_image_of_mem v hw
  exact subsingleton_setTransformedResolvent hF w hmem₁ hmem₂

/-- Under pair monotonicity, `transformedResolvent F v w` recovers any element of
`setTransformedResolvent F v w`. -/
theorem transformedResolvent_eq_of_mem_set {F : H → Set H} {v : H → H}
    (hF : IsSetPairMonotone F (ofFun v)) {w u : H}
    (hu : u ∈ setTransformedResolvent F v w) : transformedResolvent F v w = u := by
  have hw : w ∈ operatorRange (opAdd F (ofFun v)) := by
    rw [← effectiveDomain_setTransformedResolvent]
    exact ⟨u, hu⟩
  exact subsingleton_setTransformedResolvent hF w
    (transformedResolvent_mem_setTransformedResolvent hw) hu

/-- If `(F, v)` is monotone and `w ∈ operatorRange (opAdd F (ofFun v))`, then
`setTransformedResolvent F v w = {transformedResolvent F v w}`. -/
theorem setTransformedResolvent_eq_singleton {F : H → Set H} {v : H → H}
    (hF : IsSetPairMonotone F (ofFun v)) {w : H} (hw : w ∈ operatorRange (opAdd F (ofFun v))) :
    setTransformedResolvent F v w = {transformedResolvent F v w} := by
  ext u
  have hmem := transformedResolvent_mem_setTransformedResolvent hw
  exact ⟨fun hu ↦ subsingleton_setTransformedResolvent hF w hu hmem, fun hu ↦ hu ▸ hmem⟩

/-- When `(F, ofFun v)` is pair monotone and `F + ofFun v` is surjective, `transformedResolvent F v`
is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_transformedResolvent_of_surjective {F : H → Set H} {v : H → H}
    (hpair : IsSetPairMonotone F (ofFun v))
    (hsurj : operatorRange (opAdd F (ofFun v)) = Set.univ) :
    IsFirmlyNonexpansive (transformedResolvent F v) := by
  rw [isFirmlyNonexpansive_iff]
  intro w₁ w₂
  exact isFirmlyNonexpansive_ineq_of_mem_setTransformedResolvent hpair
    (transformedResolvent_mem_setTransformedResolvent (hsurj ▸ mem_univ w₁))
    (transformedResolvent_mem_setTransformedResolvent (hsurj ▸ mem_univ w₂))

/-- Under `(B, v)` monotone, `γ > 0`, and full range `ran(γ B + v) = univ`, the transformed
resolvent `transformedResolvent (opSmul γ B) v` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_transformedResolvent {B : H → Set H} {v : H → H} {γ : ℝ}
    (hγ : 0 < γ) (hB : IsSetPairMonotone B (ofFun v))
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ) :
    IsFirmlyNonexpansive (transformedResolvent (opSmul γ B) v) :=
  isFirmlyNonexpansive_transformedResolvent_of_surjective (hB.opSmul_left hγ.le) hran

/-- Under `(B, v)` monotone, `γ > 0`, and `ran(γ B + v) = univ`, the transformed resolvent
`transformedResolvent (opSmul γ B) v` is `1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_transformedResolvent {B : H → Set H} {v : H → H} {γ : ℝ}
    (hγ : 0 < γ) (hB : IsSetPairMonotone B (ofFun v))
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ) :
    LipschitzWith 1 (transformedResolvent (opSmul γ B) v) :=
  (isFirmlyNonexpansive_transformedResolvent hγ hB hran).lipschitzWith_one

/-- Under pair monotonicity and surjectivity of `F + ofFun v`, fixed points of
`transformedResolvent F v` equal `v '' zeroSet F`. -/
theorem fixedPoints_transformedResolvent_of_surjective {F : H → Set H} {v : H → H}
    (hpair : IsSetPairMonotone F (ofFun v))
    (hsurj : operatorRange (opAdd F (ofFun v)) = Set.univ) :
    Function.fixedPoints (transformedResolvent F v) = v '' zeroSet F := by
  ext y
  rw [Function.mem_fixedPoints, Function.IsFixedPt,
    ← setFixedPoints_setTransformedResolvent_eq_image, mem_setFixedPoints_iff]
  refine ⟨fun h ↦ ?_, fun hy ↦ transformedResolvent_eq_of_mem_set hpair hy⟩
  have hspec := transformedResolvent_mem_setTransformedResolvent (hsurj ▸ mem_univ y)
  rwa [h] at hspec

/-- Strict contraction factor inequality: `(1 + α * γ / L ^ 2)⁻¹ < 1` for `α, γ, L > 0`. -/
theorem transformedResolvent_contractionRate_lt_one {α γ : ℝ} {L : ℝ≥0}
    (hα : 0 < α) (hγ : 0 < γ) (hL : 0 < L) : (1 + α * γ / (L : ℝ) ^ 2)⁻¹ < 1 := by
  have hterm : 0 < α * γ / (L : ℝ) ^ 2 := by positivity
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Contraction bound for scaled set-valued transformed resolvents:
`‖u₁ - u₂‖ ≤ (1 + α * γ / L ^ 2)⁻¹ * ‖w₁ - w₂‖`. -/
theorem norm_sub_le_of_mem_setTransformedResolvent_of_stronglyMonotone {F : H → Set H} {v : H → H}
    {α γ : ℝ} {L : ℝ≥0} (hpair : IsSetPairStronglyMonotone α F (ofFun v))
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hv : LipschitzWith L v) (hL : 0 < L) {w₁ w₂ u₁ u₂ : H}
    (hu₁ : u₁ ∈ setTransformedResolvent (opSmul γ F) v w₁)
    (hu₂ : u₂ ∈ setTransformedResolvent (opSmul γ F) v w₂) :
    ‖u₁ - u₂‖ ≤ (1 + α * γ / (L : ℝ) ^ 2)⁻¹ * ‖w₁ - w₂‖ := by
  rw [mem_setTransformedResolvent_iff_sub] at hu₁ hu₂
  obtain ⟨z₁, hz₁, rfl⟩ := hu₁
  obtain ⟨z₂, hz₂, rfl⟩ := hu₂
  have hsm := isSetPairStronglyMonotone_ofFun_right_iff.mp (hpair.opSmul_left hγ) hz₁ hz₂
  rw [show (w₁ - v z₁) - (w₂ - v z₂) = (w₁ - w₂) - (v z₁ - v z₂) by abel, mul_comm γ α] at hsm
  exact norm_le_contraction_of_pair_ineq (mul_nonneg hα hγ) hL
    (by simpa [dist_eq_norm] using hv.dist_le_mul z₁ z₂) hsm

/-- Banach contraction corollary for `transformedResolvent (opSmul γ F) v`. -/
theorem contractingWith_transformedResolvent_of_stronglyMonotone {F : H → Set H} {v : H → H}
    {α γ : ℝ} {L : ℝ≥0} (hpair : IsSetPairStronglyMonotone α F (ofFun v))
    (hα : 0 < α) (hγ : 0 < γ) (hv : LipschitzWith L v) (hL : 0 < L)
    (hsurj : operatorRange (opAdd (opSmul γ F) (ofFun v)) = Set.univ) :
    ContractingWith ⟨(1 + α * γ / (L : ℝ) ^ 2)⁻¹, inv_nonneg.mpr (by positivity)⟩
      (transformedResolvent (opSmul γ F) v) := by
  refine ⟨by exact_mod_cast transformedResolvent_contractionRate_lt_one hα hγ hL,
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_sub_le_of_mem_setTransformedResolvent_of_stronglyMonotone hpair hα.le hγ.le hv hL
    (transformedResolvent_mem_setTransformedResolvent (hsurj ▸ mem_univ w₁))
    (transformedResolvent_mem_setTransformedResolvent (hsurj ▸ mem_univ w₂))

/-- Under `(B, v)` `α`-strongly monotone (`α > 0`), `v` `L_v`-Lipschitz (`L_v > 0`), `γ > 0`,
and `ran(γ B + v) = univ`, `transformedResolvent (opSmul γ B) v` is
`(1 + α * γ * L_v⁻¹ ^ 2)⁻¹`-Lipschitz. -/
theorem norm_transformedResolvent_sub_le {B : H → Set H} {v : H → H} {α γ L_v : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hLv : 0 < L_v)
    (hB : IsSetPairStronglyMonotone α B (ofFun v))
    (hv : ∀ x y : H, ‖v x - v y‖ ≤ L_v * ‖x - y‖)
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ) (w₁ w₂ : H) :
    ‖transformedResolvent (opSmul γ B) v w₁ - transformedResolvent (opSmul γ B) v w₂‖ ≤
      (1 + α * γ * L_v⁻¹ ^ 2)⁻¹ * ‖w₁ - w₂‖ := by
  have hcoe : (L_v.toNNReal : ℝ) = L_v := Real.coe_toNNReal L_v hLv.le
  have hLpos : (0 : ℝ≥0) < L_v.toNNReal := Real.toNNReal_pos.mpr hLv
  have hv_lip : LipschitzWith L_v.toNNReal v := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, hcoe]
    exact hv x y
  have h := norm_sub_le_of_mem_setTransformedResolvent_of_stronglyMonotone hB hα.le hγ.le hv_lip
    hLpos (transformedResolvent_mem_setTransformedResolvent (hran ▸ mem_univ w₁))
    (transformedResolvent_mem_setTransformedResolvent (hran ▸ mem_univ w₂))
  rw [hcoe, div_eq_mul_inv, ← inv_pow] at h
  exact h

/-- Squared-norm contraction estimate for `transformedResolvent` under `(B, v)` `α`-strongly
monotone (`α > 0`), `v` `L_v`-Lipschitz (`L_v > 0`), `γ > 0`, and `ran(γ B + v) = univ`. -/
theorem norm_sq_transformedResolvent_sub_le {B : H → Set H} {v : H → H} {α γ L_v : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hLv : 0 < L_v)
    (hB : IsSetPairStronglyMonotone α B (ofFun v))
    (hv : ∀ x y : H, ‖v x - v y‖ ≤ L_v * ‖x - y‖)
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ) (w₁ w₂ : H) :
    ‖transformedResolvent (opSmul γ B) v w₁ - transformedResolvent (opSmul γ B) v w₂‖ ^ 2 ≤
      (1 + α * γ * L_v⁻¹ ^ 2)⁻¹ * ‖w₁ - w₂‖ ^ 2 := by
  have hden_ge : 1 ≤ 1 + α * γ * L_v⁻¹ ^ 2 := by
    have hnn : 0 ≤ α * γ * L_v⁻¹ ^ 2 := by positivity
    linarith
  have hden_pos : 0 < 1 + α * γ * L_v⁻¹ ^ 2 := by positivity
  have hlin := norm_transformedResolvent_sub_le hα hγ hLv hB hv hran w₁ w₂
  have hsq :
      ‖transformedResolvent (opSmul γ B) v w₁ - transformedResolvent (opSmul γ B) v w₂‖ ^ 2 ≤
        ((1 + α * γ * L_v⁻¹ ^ 2)⁻¹ * ‖w₁ - w₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have hinv_le : ((1 + α * γ * L_v⁻¹ ^ 2)⁻¹) ^ 2 ≤ (1 + α * γ * L_v⁻¹ ^ 2)⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hden_pos.le) (inv_le_one_of_one_le₀ hden_ge)
  calc ‖transformedResolvent (opSmul γ B) v w₁ - transformedResolvent (opSmul γ B) v w₂‖ ^ 2
      ≤ ((1 + α * γ * L_v⁻¹ ^ 2)⁻¹) ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
        simpa [mul_pow] using hsq
    _ ≤ (1 + α * γ * L_v⁻¹ ^ 2)⁻¹ * ‖w₁ - w₂‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)

/-- Zero-set inclusion equivalence: for `γ ≠ 0`, `x ∈ zeroSet (opAdd (ofFun A) B)` if and only if
`v x - γ • A x ∈ opAdd (opSmul γ B) (ofFun v) x`. -/
theorem mem_zeroSet_opAdd_ofFun_iff_mem_opAdd {A v : H → H} {B : H → Set H} {γ : ℝ}
    (hγ : γ ≠ 0) {x : H} :
    x ∈ zeroSet (opAdd (ofFun A) B) ↔ v x - γ • A x ∈ opAdd (opSmul γ B) (ofFun v) x := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, mem_opSmul_iff]
  constructor
  · rintro ⟨_, rfl, bx, hbx, hsum⟩
    refine ⟨γ • bx, ⟨bx, hbx, rfl⟩, v x, rfl, ?_⟩
    have hbx_eq : bx = -A x := eq_neg_of_add_eq_zero_right hsum
    rw [hbx_eq, smul_neg]
    abel
  · rintro ⟨_, ⟨bx, hbx, rfl⟩, _, rfl, hsum⟩
    refine ⟨A x, rfl, bx, hbx, ?_⟩
    have hgb : γ • bx = -(γ • A x) := by
      have := eq_sub_of_add_eq hsum
      rw [this]
      abel
    have hsm : γ • (A x + bx) = 0 := by rw [smul_add, hgb, add_neg_cancel]
    exact (smul_eq_zero.mp hsm).resolve_left hγ

/-- If `(B, v)` is monotone, `γ > 0`, and `x ∈ zeroSet (opAdd (ofFun A) B)`, then
`transformedResolvent (opSmul γ B) v (v x - γ • A x) = v x`. -/
theorem transformedResolvent_sub_smul_eq_of_mem_zeroSet {A v : H → H} {B : H → Set H} {γ : ℝ}
    (hγ : 0 < γ) (hB : IsSetPairMonotone B (ofFun v)) {x : H}
    (hx : x ∈ zeroSet (opAdd (ofFun A) B)) :
    transformedResolvent (opSmul γ B) v (v x - γ • A x) = v x :=
  transformedResolvent_eq_of_mem (hB.opSmul_left hγ.le)
    ((mem_zeroSet_opAdd_ofFun_iff_mem_opAdd hγ.ne').mp hx)

/-- Inner-product inequality for `setWarpedResolvent`. -/
theorem inner_sq_le_of_mem_setWarpedResolvent {F : H → Set H} {v : H → H}
    (hpair : IsSetPairMonotone F (ofFun v)) {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ setWarpedResolvent F v x₁) (hy₂ : y₂ ∈ setWarpedResolvent F v x₂) :
    ‖v y₁ - v y₂‖ ^ 2 ≤ ⟪v x₁ - v x₂, v y₁ - v y₂⟫_ℝ := by
  rw [mem_setWarpedResolvent_iff_sub] at hy₁ hy₂
  have hmono := isSetPairMonotone_ofFun_right_iff.mp hpair hy₁ hy₂
  rw [show (v x₁ - v y₁) - (v x₂ - v y₂) = (v x₁ - v x₂) - (v y₁ - v y₂) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  linarith

/-- Under pair monotonicity and injectivity of `v` on `effectiveDomain F`, `setWarpedResolvent F v`
is at most single-valued. -/
theorem isAtMostSingleValued_setWarpedResolvent {F : H → Set H} {v : H → H}
    (hpair : IsSetPairMonotone F (ofFun v)) (hinj : Set.InjOn v (effectiveDomain F)) :
    IsAtMostSingleValued (setWarpedResolvent F v) := by
  rw [isAtMostSingleValued_iff]
  intro x y₁ hy₁ y₂ hy₂
  have hsq := inner_sq_le_of_mem_setWarpedResolvent hpair hy₁ hy₂
  rw [sub_self, inner_zero_left] at hsq
  have hv_eq : v y₁ = v y₂ :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v y₁ - v y₂)]))
  exact hinj (mem_effectiveDomain_iff.mpr ⟨v x - v y₁, mem_setWarpedResolvent_iff_sub.mp hy₁⟩)
    (mem_effectiveDomain_iff.mpr ⟨v x - v y₂, mem_setWarpedResolvent_iff_sub.mp hy₂⟩) hv_eq

/-- Under $\alpha$-strong pair monotonicity ($\alpha > 0$), `setWarpedResolvent F v` is at most
single-valued. -/
theorem isAtMostSingleValued_setWarpedResolvent_of_stronglyMonotone {α : ℝ} {F : H → Set H}
    {v : H → H} (hpair : IsSetPairStronglyMonotone α F (ofFun v)) (hα : 0 < α) :
    IsAtMostSingleValued (setWarpedResolvent F v) :=
  isAtMostSingleValued_setWarpedResolvent (hpair.isSetPairMonotone hα.le)
    (injOn_effectiveDomain_of_isSetPairStronglyMonotone hpair hα)

/-- Under pair monotonicity and injectivity of `v` on `effectiveDomain F`, `warpedResolvent F v x`
recovers any element of `setWarpedResolvent F v x`. -/
theorem warpedResolvent_eq_of_mem {F : H → Set H} {v : H → H}
    (hpair : IsSetPairMonotone F (ofFun v)) (hinj : Set.InjOn v (effectiveDomain F))
    {x y : H} (hy : y ∈ setWarpedResolvent F v x) : warpedResolvent F v x = y :=
  warpedResolvent_eq_of_subsingleton_mem (isAtMostSingleValued_setWarpedResolvent hpair hinj x) hy

/-- Strong warped-resolvent inequality:
`‖v y₁ - v y₂‖ ^ 2 + α * ‖y₁ - y₂‖ ^ 2 ≤ ⟪v x₁ - v x₂, v y₁ - v y₂⟫_ℝ`. -/
theorem strong_ineq_of_mem_setWarpedResolvent {α : ℝ} {F : H → Set H} {v : H → H}
    (hpair : IsSetPairStronglyMonotone α F (ofFun v)) {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ setWarpedResolvent F v x₁) (hy₂ : y₂ ∈ setWarpedResolvent F v x₂) :
    ‖v y₁ - v y₂‖ ^ 2 + α * ‖y₁ - y₂‖ ^ 2 ≤ ⟪v x₁ - v x₂, v y₁ - v y₂⟫_ℝ := by
  rw [mem_setWarpedResolvent_iff_sub] at hy₁ hy₂
  have hstrong := isSetPairStronglyMonotone_ofFun_right_iff.mp hpair hy₁ hy₂
  rw [show (v x₁ - v y₁) - (v x₂ - v y₂) = (v x₁ - v x₂) - (v y₁ - v y₂) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hstrong
  linarith

/-- Image contraction bound for `setWarpedResolvent`:
`‖v y₁ - v y₂‖ ≤ (1 + α / L ^ 2)⁻¹ * ‖v x₁ - v x₂‖`. -/
theorem norm_v_sub_le_of_mem_setWarpedResolvent {α : ℝ} {F : H → Set H} {v : H → H} {L : ℝ≥0}
    (hpair : IsSetPairStronglyMonotone α F (ofFun v)) (hα : 0 ≤ α)
    (hv : LipschitzWith L v) (hL : 0 < L) {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ setWarpedResolvent F v x₁) (hy₂ : y₂ ∈ setWarpedResolvent F v x₂) :
    ‖v y₁ - v y₂‖ ≤ (1 + α / (L : ℝ) ^ 2)⁻¹ * ‖v x₁ - v x₂‖ :=
  norm_le_contraction_of_pair_ineq hα hL
    (by simpa [dist_eq_norm] using hv.dist_le_mul y₁ y₂)
    (by rw [inner_sub_left, real_inner_self_eq_norm_sq]
        linarith [strong_ineq_of_mem_setWarpedResolvent hpair hy₁ hy₂])

omit [InnerProductSpace ℝ H] in
private lemma norm_sub_le_lip_v_of_mem_setWarpedResolvent {F : H → Set H} {v vInv : H → H}
    {ℓ : ℝ≥0} (hvInv : LipschitzWith ℓ vInv)
    (hinv : ∀ y ∈ effectiveDomain F, vInv (v y) = y)
    {x₁ x₂ y₁ y₂ : H} (hy₁ : y₁ ∈ setWarpedResolvent F v x₁)
    (hy₂ : y₂ ∈ setWarpedResolvent F v x₂) :
    ‖y₁ - y₂‖ ≤ (ℓ : ℝ) * ‖v y₁ - v y₂‖ := by
  have hd₁ : y₁ ∈ effectiveDomain F :=
    mem_effectiveDomain_iff.mpr ⟨v x₁ - v y₁, mem_setWarpedResolvent_iff_sub.mp hy₁⟩
  have hd₂ : y₂ ∈ effectiveDomain F :=
    mem_effectiveDomain_iff.mpr ⟨v x₂ - v y₂, mem_setWarpedResolvent_iff_sub.mp hy₂⟩
  have hdist := hvInv.dist_le_mul (v y₁) (v y₂)
  rwa [hinv y₁ hd₁, hinv y₂ hd₂, dist_eq_norm, dist_eq_norm] at hdist

/-- Primal stability bound for `setWarpedResolvent` via an `ℓ`-Lipschitz left inverse
`vInv` on `effectiveDomain F`: `‖y₁ - y₂‖ ≤ ℓ * ‖v x₁ - v x₂‖`. -/
theorem norm_sub_le_of_mem_setWarpedResolvent {F : H → Set H} {v vInv : H → H} {ℓ : ℝ≥0}
    (hpair : IsSetPairMonotone F (ofFun v)) (hvInv : LipschitzWith ℓ vInv)
    (hinv : ∀ y ∈ effectiveDomain F, vInv (v y) = y) {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ setWarpedResolvent F v x₁) (hy₂ : y₂ ∈ setWarpedResolvent F v x₂) :
    ‖y₁ - y₂‖ ≤ (ℓ : ℝ) * ‖v x₁ - v x₂‖ := by
  have h2 : ‖v y₁ - v y₂‖ ≤ ‖v x₁ - v x₂‖ := by
    simpa only [inv_one, one_mul] using norm_le_inv_mul_of_mul_norm_sq_le_inner zero_lt_one
      (by simpa only [one_mul] using inner_sq_le_of_mem_setWarpedResolvent hpair hy₁ hy₂)
  exact (norm_sub_le_lip_v_of_mem_setWarpedResolvent hvInv hinv hy₁ hy₂).trans
    (mul_le_mul_of_nonneg_left h2 ℓ.coe_nonneg)

/-- Refined primal stability bound for `setWarpedResolvent` under $\alpha$-strong pair
monotonicity: `‖y₁ - y₂‖ ≤ ℓ * (1 + α / L ^ 2)⁻¹ * ‖v x₁ - v x₂‖`. -/
theorem norm_sub_le_of_mem_setWarpedResolvent_of_stronglyMonotone {α : ℝ} {F : H → Set H}
    {v vInv : H → H} {L ℓ : ℝ≥0} (hpair : IsSetPairStronglyMonotone α F (ofFun v))
    (hα : 0 ≤ α) (hv : LipschitzWith L v) (hL : 0 < L) (hvInv : LipschitzWith ℓ vInv)
    (hinv : ∀ y ∈ effectiveDomain F, vInv (v y) = y) {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ setWarpedResolvent F v x₁) (hy₂ : y₂ ∈ setWarpedResolvent F v x₂) :
    ‖y₁ - y₂‖ ≤ (ℓ : ℝ) * (1 + α / (L : ℝ) ^ 2)⁻¹ * ‖v x₁ - v x₂‖ :=
  (norm_sub_le_lip_v_of_mem_setWarpedResolvent hvInv hinv hy₁ hy₂).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_v_sub_le_of_mem_setWarpedResolvent hpair hα hv hL hy₁ hy₂) ℓ.coe_nonneg

/-- Primal Lipschitz bound for `setWarpedResolvent` in terms of `‖x₁ - x₂‖`. -/
theorem norm_sub_le_of_mem_setWarpedResolvent_of_lipschitz {α : ℝ} {F : H → Set H}
    {v vInv : H → H} {L ℓ : ℝ≥0} (hpair : IsSetPairStronglyMonotone α F (ofFun v))
    (hα : 0 ≤ α) (hv : LipschitzWith L v) (hL : 0 < L) (hvInv : LipschitzWith ℓ vInv)
    (hinv : ∀ y ∈ effectiveDomain F, vInv (v y) = y) {x₁ x₂ y₁ y₂ : H}
    (hy₁ : y₁ ∈ setWarpedResolvent F v x₁) (hy₂ : y₂ ∈ setWarpedResolvent F v x₂) :
    ‖y₁ - y₂‖ ≤ (ℓ : ℝ) * (L : ℝ) * (1 + α / (L : ℝ) ^ 2)⁻¹ * ‖x₁ - x₂‖ := by
  have hrate_nn : 0 ≤ (ℓ : ℝ) * (1 + α / (L : ℝ) ^ 2)⁻¹ :=
    mul_nonneg ℓ.coe_nonneg (inv_nonneg.mpr (by positivity))
  calc ‖y₁ - y₂‖ ≤ (ℓ : ℝ) * (1 + α / (L : ℝ) ^ 2)⁻¹ * ‖v x₁ - v x₂‖ :=
        norm_sub_le_of_mem_setWarpedResolvent_of_stronglyMonotone hpair hα hv hL hvInv hinv hy₁ hy₂
    _ ≤ (ℓ : ℝ) * (1 + α / (L : ℝ) ^ 2)⁻¹ * ((L : ℝ) * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hv.dist_le_mul x₁ x₂) hrate_nn
    _ = (ℓ : ℝ) * (L : ℝ) * (1 + α / (L : ℝ) ^ 2)⁻¹ * ‖x₁ - x₂‖ := by ring

end ResolventProperties

/-! ### Halpern–Wittmann Convergence Under Eventually Nonnegative Step Sizes -/

section HalpernWittmann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma tendsto_sum_range_atTop_of_eventually_nonneg_of_not_summable {θ : ℕ → ℝ}
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ_nsum : ¬ Summable θ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, θ k) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hθ₀
  have hshift_div := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    fun k ↦ hN (k + N) (Nat.le_add_left N k)).mp (by rwa [summable_nat_add_iff N])
  refine (tendsto_atTop_add_const_left atTop (∑ k ∈ Finset.range N, θ k)
    (hshift_div.comp (tendsto_sub_atTop_nat N))).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsplit := Finset.sum_range_add θ N (n - N)
  rw [Nat.add_sub_of_le hn] at hsplit
  rw [hsplit]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

private lemma halpernSeq_bound {T : H → H} (hT : LipschitzWith 1 T) {u p : H}
    (hp_mem : p ∈ Function.fixedPoints T) {lam : ℕ → ℝ} {y : ℕ → H}
    (hstep : ∀ k, y (k + 1) = lam k • u + (1 - lam k) • T (y k))
    (hlam_tail : ∀ᶠ k in atTop, 0 ≤ lam k ∧ lam k ≤ 1) :
    ∃ M ≥ 0, (∀ k, ‖y k - p‖ ≤ M) ∧ (∀ k, ‖u - T (y k)‖ ≤ 2 * M) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlam_tail
  set R : ℝ := max ‖y N₀ - p‖ ‖u - p‖
  have hy_tail : ∀ m : ℕ, ‖y (N₀ + m) - p‖ ≤ R := fun m ↦ by
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      have hk := Nat.le_add_right N₀ m
      have h0 := (hN₀ _ hk).1
      have h1 := (hN₀ _ hk).2
      have hp : p = lam (N₀ + m) • p + (1 - lam (N₀ + m)) • p := by
        rw [← add_smul, add_sub_cancel, one_smul]
      have hsub : y (N₀ + (m + 1)) - p =
          lam (N₀ + m) • (u - p) + (1 - lam (N₀ + m)) • (T (y (N₀ + m)) - p) := by
        rw [← Nat.add_assoc, hstep (N₀ + m)]
        conv_lhs => rw [hp]
        rw [smul_sub, smul_sub]
        abel
      calc ‖y (N₀ + (m + 1)) - p‖
          ≤ ‖lam (N₀ + m) • (u - p)‖ + ‖(1 - lam (N₀ + m)) • (T (y (N₀ + m)) - p)‖ :=
            hsub ▸ norm_add_le _ _
        _ = lam (N₀ + m) * ‖u - p‖ + (1 - lam (N₀ + m)) * ‖T (y (N₀ + m)) - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h0,
              Real.norm_of_nonneg (sub_nonneg.mpr h1)]
        _ ≤ R := by
            nlinarith [le_max_right ‖y N₀ - p‖ ‖u - p‖,
              (hT.isQuasiNonexpansive (y (N₀ + m)) p hp_mem).trans ih, sub_nonneg.mpr h1]
  set M : ℝ := max R ((Finset.range (N₀ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ fun k ↦ ‖y k - p‖)
  have hM : R ≤ M := le_max_left _ _
  have hy_bd : ∀ k, ‖y k - p‖ ≤ M := fun k ↦ by
    by_cases hk : N₀ ≤ k
    · have hk' := hy_tail (k - N₀)
      rw [Nat.add_sub_of_le hk] at hk'
      exact hk'.trans hM
    · exact (Finset.le_sup' (fun j ↦ ‖y j - p‖) (Finset.mem_range.mpr (by omega))).trans
        (le_max_right _ _)
  refine ⟨M, (norm_nonneg (u - p)).trans ((le_max_right _ _).trans hM), hy_bd, fun k ↦ ?_⟩
  calc ‖u - T (y k)‖ = ‖(u - p) - (T (y k) - p)‖ := by congr 1; abel
    _ ≤ ‖u - p‖ + ‖T (y k) - p‖ := norm_sub_le _ _
    _ ≤ 2 * M := by
        linarith [(le_max_right ‖y N₀ - p‖ ‖u - p‖).trans hM,
          (hT.isQuasiNonexpansive (y k) p hp_mem).trans (hy_bd k)]

private lemma halpernSeq_res_zero {T : H → H} (hT : LipschitzWith 1 T)
    {u : H} {lam : ℕ → ℝ} {y : ℕ → H} {M : ℝ}
    (hstep : ∀ k, y (k + 1) = lam k • u + (1 - lam k) • T (y k))
    (huTy_bd : ∀ k, ‖u - T (y k)‖ ≤ 2 * M)
    (hlam_nn : ∀ᶠ k in atTop, 0 ≤ lam k) (hlam_lt : ∀ᶠ k in atTop, lam k < 1)
    (hlam_zero : Tendsto lam atTop (𝓝 0)) (hlam_div : ¬ Summable lam)
    (hlam_var : Summable (fun k ↦ |lam (k + 1) - lam k|)) :
    Tendsto (fun k ↦ y k - T (y k)) atTop (𝓝 0) := by
  have hsnn := (tendsto_add_atTop_nat 1).eventually hlam_nn
  have hsle := (tendsto_add_atTop_nat 1).eventually (hlam_lt.mono fun _ h ↦ h.le)
  have hsdiv := tendsto_sum_range_atTop_of_eventually_nonneg_of_not_summable hsnn
    (by rwa [summable_nat_add_iff 1])
  have hrec_diff : ∀ᶠ k in atTop, ‖y (k + 2) - y (k + 1)‖ ≤
      (1 - lam (k + 1)) * ‖y (k + 1) - y k‖ + lam (k + 1) * 0 +
        2 * M * |lam (k + 1) - lam k| := by
    filter_upwards [hsle] with k hlam1
    have hdec : y (k + 2) - y (k + 1) = (1 - lam (k + 1)) • (T (y (k + 1)) - T (y k)) +
        (lam (k + 1) - lam k) • (u - T (y k)) := by
      rw [hstep (k + 1), hstep k, smul_sub, smul_sub, sub_smul, sub_smul, sub_smul, sub_smul,
        sub_smul, one_smul, one_smul]
      abel
    have hTlip : ‖T (y (k + 1)) - T (y k)‖ ≤ ‖y (k + 1) - y k‖ := by
      simpa [dist_eq_norm] using hT.dist_le_mul (y (k + 1)) (y k)
    have hbd1 := mul_le_mul_of_nonneg_left hTlip (sub_nonneg.mpr hlam1)
    have hbd2 := mul_le_mul_of_nonneg_left (huTy_bd k) (abs_nonneg (lam (k + 1) - lam k))
    calc ‖y (k + 2) - y (k + 1)‖
        ≤ ‖(1 - lam (k + 1)) • (T (y (k + 1)) - T (y k))‖ +
            ‖(lam (k + 1) - lam k) • (u - T (y k))‖ := hdec ▸ norm_add_le _ _
      _ = (1 - lam (k + 1)) * ‖T (y (k + 1)) - T (y k)‖ +
            |lam (k + 1) - lam k| * ‖u - T (y k)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1), Real.norm_eq_abs]
      _ ≤ (1 - lam (k + 1)) * ‖y (k + 1) - y k‖ + lam (k + 1) * 0 +
            2 * M * |lam (k + 1) - lam k| := by linarith
  have hsucc := xu_tendsto_zero_of_summable_add (U := fun k ↦ ‖y (k + 1) - y k‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hsnn hsle hrec_diff hsdiv
    (fun _ hδ ↦ Eventually.of_forall fun _ ↦ hδ.le)
    (Eventually.of_forall fun k ↦ mul_nonneg (by
      linarith [norm_nonneg (u - T (y k)), huTy_bd k]) (abs_nonneg _)) (hlam_var.mul_left (2 * M))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hsucc.add (hlam_zero.mul_const (2 * M)))
  filter_upwards [hlam_nn] with k hk0
  have h1 : y (k + 1) - T (y k) = lam k • (u - T (y k)) := by
    rw [hstep k, sub_smul, one_smul, smul_sub]
    abel
  calc ‖y k - T (y k)‖ = ‖(y k - y (k + 1)) + (y (k + 1) - T (y k))‖ := by congr 1; abel
    _ ≤ ‖y k - y (k + 1)‖ + ‖y (k + 1) - T (y k)‖ := norm_add_le _ _
    _ = ‖y (k + 1) - y k‖ + lam k * ‖u - T (y k)‖ := by
        rw [norm_sub_rev, h1, norm_smul, Real.norm_of_nonneg hk0]
    _ ≤ ‖y (k + 1) - y k‖ + lam k * (2 * M) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (huTy_bd k) hk0) _

/-- **Halpern–Wittmann strong convergence theorem (eventually nonnegative step sizes)**:
if `T` is `1`-Lipschitz with `(Function.fixedPoints T).Nonempty`,
`y (k + 1) = lam k • u + (1 - lam k) • T (y k)` for all `k`, eventually `0 ≤ lam k`,
`lam k → 0`, `¬ Summable lam`, and `Summable (fun k ↦ |lam (k + 1) - lam k|)`,
then `y` converges strongly to `Metric.nearestPointProj (Function.fixedPoints T) u`. -/
theorem tendsto_nearestPointProj_of_halpernSeq [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    {u : H} {lam : ℕ → ℝ} {y : ℕ → H}
    (hstep : ∀ k, y (k + 1) = lam k • u + (1 - lam k) • T (y k))
    (hlam_nonneg : ∀ᶠ k in atTop, 0 ≤ lam k) (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_div : ¬ Summable lam) (hlam_var : Summable (fun k ↦ |lam (k + 1) - lam k|)) :
    Tendsto y atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) u)) := by
  have hclosed := isClosed_fixedPoints_of_lipschitzWith_one hT
  have hconv := convex_fixedPoints_of_lipschitzWith_one hT
  set p : H := Metric.nearestPointProj (Function.fixedPoints T) u
  have hp_mem : p ∈ Function.fixedPoints T := Metric.nearestPointProj_mem_of_mem_unpSet <| by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hfix hclosed hconv]
    trivial
  have hp_vi := (_root_.VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    hfix hclosed hconv u).2
  have hlam_lt_one : ∀ᶠ k in atTop, lam k < 1 := (tendsto_order.mp hlam_zero).2 1 zero_lt_one
  have hlam_tail := hlam_nonneg.and (hlam_lt_one.mono fun _ h ↦ h.le)
  obtain ⟨M, -, hy_bd, huTy_bd⟩ := halpernSeq_bound hT hp_mem hstep hlam_tail
  have hrange_bd : Bornology.IsBounded (Set.range y) := isBounded_iff_forall_norm_le.mpr
    ⟨M + ‖p‖, by rintro _ ⟨k, rfl⟩; linarith [norm_le_norm_sub_add (y k) p, hy_bd k]⟩
  have hres_zero := halpernSeq_res_zero hT hstep huTy_bd hlam_nonneg hlam_lt_one hlam_zero hlam_div
    hlam_var
  let s : ℕ → ℝ := fun k ↦ ⟪u - p, y (k + 1) - p⟫_ℝ
  have hs_limsup_le : limsup s atTop ≤ 0 := by
    have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range y)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hrange_bd
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq : ∃ᶠ k in atTop, limsup s atTop - ε < s k :=
      frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun k ↦ neg_le_of_abs_le <|
          (abs_real_inner_le_norm (u - p) (y (k + 1) - p)).trans
            (mul_le_mul_of_nonneg_left (hy_bd (k + 1)) (norm_nonneg _)))) (by linarith)
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨z, ψ, hψ_mono, hz_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      hcomp (u := fun n ↦ y (φ n + 1)) fun n ↦ mem_range_self _
    have hz_fix := hT.isWeaklyDemiclosedAtZero _ z hz_weak
      (hres_zero.comp ((hφ_mono.comp hψ_mono).add_const 1).tendsto_atTop)
    have hs_sub : Tendsto (fun n ↦ s (φ (ψ n))) atTop (𝓝 ⟪u - p, z - p⟫_ℝ) := by
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak)
        (innerSL ℝ (u - p))
      simpa only [s, innerSL_apply_apply, inner_sub_right] using heval.sub_const ⟪u - p, p⟫_ℝ
    linarith [ge_of_tendsto hs_sub (Eventually.of_forall fun n ↦ (hφ_lt (ψ n)).le), hp_vi z hz_fix]
  have hrec_sq : ∀ᶠ k in atTop,
      ‖y (k + 1) - p‖ ^ 2 ≤ (1 - lam k) * ‖y k - p‖ ^ 2 + lam k * (2 * s k) := by
    filter_upwards [hlam_tail] with k ⟨hk0, hk1⟩
    have hsplit : (1 - lam k) • (T (y k) - p) = (y (k + 1) - p) - lam k • (u - p) := by
      rw [hstep k, smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    have hexp : ‖(1 - lam k) • (T (y k) - p)‖ ^ 2 =
        ‖y (k + 1) - p‖ ^ 2 - 2 * lam k * s k + lam k ^ 2 * ‖u - p‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm (u - p) (y (k + 1) - p), norm_smul, Real.norm_of_nonneg hk0, mul_pow]
      dsimp only [s]
      ring
    have hT_sq : ‖(1 - lam k) • (T (y k) - p)‖ ^ 2 ≤ (1 - lam k) * ‖y k - p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hk1), mul_pow]
      exact (mul_le_mul_of_nonneg_right (by nlinarith : (1 - lam k) ^ 2 ≤ 1 - lam k)
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hT.isQuasiNonexpansive (y k) p hp_mem) 2) (sub_nonneg.mpr hk1))
    linarith [show 0 ≤ lam k ^ 2 * ‖u - p‖ ^ 2 by positivity]
  have h2s_ev : ∀ δ > 0, ∀ᶠ k in atTop, 2 * s k ≤ δ := fun δ hδ ↦ by
    have hs_bdd : IsBoundedUnder (· ≤ ·) atTop s := isBoundedUnder_of ⟨‖u - p‖ * M, fun k ↦
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hy_bd (k + 1)) (norm_nonneg _))⟩
    exact (eventually_lt_of_limsup_lt (hs_limsup_le.trans_lt (half_pos hδ)) hs_bdd).mono
      fun _ hk ↦ by linarith
  have hnorm_sq_zero := xu_tendsto_zero_of_eventually_mul_of_not_summable
    (U := fun k ↦ ‖y k - p‖ ^ 2) (Eventually.of_forall fun _ ↦ sq_nonneg _) hlam_nonneg
    (hlam_lt_one.mono fun _ h ↦ h.le) hrec_sq hlam_div h2s_ev
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_zero

/-- Shifted Halpern–Wittmann strong convergence theorem where the recursion holds for `k ≥ 1`. -/
theorem tendsto_nearestPointProj_of_halpernSeq_ge_one [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    {u : H} {lam : ℕ → ℝ} {y : ℕ → H}
    (hstep : ∀ k ≥ 1, y (k + 1) = lam k • u + (1 - lam k) • T (y k))
    (hlam_nonneg : ∀ᶠ k in atTop, 0 ≤ lam k) (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_div : ¬ Summable lam) (hlam_var : Summable (fun k ↦ |lam (k + 1) - lam k|)) :
    Tendsto y atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints T) u)) :=
  (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_nearestPointProj_of_halpernSeq hT hfix (u := u)
      (lam := fun k ↦ lam (k + 1)) (y := fun k ↦ y (k + 1))
      (fun k ↦ hstep (k + 1) (Nat.succ_pos k)) ((tendsto_add_atTop_nat 1).eventually hlam_nonneg)
      (hlam_zero.comp (tendsto_add_atTop_nat 1))
      ((summable_nat_add_iff 1).not.mpr hlam_div) ((summable_nat_add_iff 1).mpr hlam_var)

end HalpernWittmann

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin 2)`, there exist a non-monotone set-valued operator `B` and an
injective diagonal map `v` such that `(B, v)` is monotone, `ran(B + v) = univ`, and the
transformed resolvent `T_B^v` is nonzero and firmly nonexpansive. -/
theorem exists_nonmonotone_transformedResolvent_isFirmlyNonexpansive :
    ∃ (B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ¬ IsSetMonotone B ∧ IsSetPairMonotone B (ofFun v) ∧ Function.Injective v ∧
        operatorRange (opAdd (opSmul (1 : ℝ) B) (ofFun v)) = Set.univ ∧
        IsFirmlyNonexpansive (transformedResolvent (opSmul (1 : ℝ) B) v) ∧
        transformedResolvent (opSmul (1 : ℝ) B) v ≠ 0 := by
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ {WithLp.toLp 2 ![x 0, -x 1]}
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, -2 * x 1]
  have hv_mono : IsSetPairMonotone B (ofFun v) := by
    rw [isSetPairMonotone_ofFun_right_iff]
    rintro x y _ _ rfl rfl
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, v]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hran : operatorRange (opAdd (opSmul (1 : ℝ) B) (ofFun v)) = Set.univ := by
    ext w
    simp only [mem_operatorRange_iff, mem_opAdd_iff, mem_opSmul_iff, one_smul, mem_ofFun_iff,
      mem_univ, iff_true]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w 0 / 2, -w 1 / 3]
    refine ⟨x, WithLp.toLp 2 ![x 0, -x 1], ⟨WithLp.toLp 2 ![x 0, -x 1], rfl, rfl⟩,
      v x, rfl, ?_⟩
    ext i
    fin_cases i
    · simp [x, v]
    · simp [x, v]; ring
  refine ⟨B, v, ?_, hv_mono, ?_, hran,
    isFirmlyNonexpansive_transformedResolvent zero_lt_one hv_mono hran, ?_⟩
  · intro hmono
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h0 := hmono (x := e₁) (y := 0) (u := WithLp.toLp 2 ![0, -1])
      (v := WithLp.toLp 2 ![0, 0]) (by simp [B, e₁]) (by simp [B])
    rw [PiLp.inner_apply] at h0
    simp only [Fin.sum_univ_two, PiLp.sub_apply, sub_zero, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, e₁] at h0
    norm_num at h0
  · intro x y hxy
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxy
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hxy
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · change x 1 = y 1
      linarith
  · intro hzero
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    have hw₀ : w₀ ∈ opAdd (opSmul (1 : ℝ) B) (ofFun v) x₀ := by
      refine ⟨WithLp.toLp 2 ![x₀ 0, -x₀ 1],
        ⟨WithLp.toLp 2 ![x₀ 0, -x₀ 1], rfl, by simp⟩,
        v x₀, rfl, ?_⟩
      ext i
      fin_cases i
      · simp [x₀, w₀, v]; norm_num
      · simp [x₀, w₀, v]
    have heq := transformedResolvent_eq_of_mem (hv_mono.opSmul_left zero_le_one) hw₀
    have hcon := congrFun hzero w₀
    simp only [Pi.zero_apply] at hcon
    rw [hcon] at heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [v, x₀] at h0

/-- Nontrivial separation witness: `F = ofFun (-id)` and `v = -id` are `1`-strongly pair
monotone while `F` is not monotone, and both resolvents equal `{(1 / 2 : ℝ) • x}`. -/
theorem exists_nontrivial_isSetPairStronglyMonotone_not_isSetMonotone (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (F : H → Set H) (v : H → H),
      IsSetPairStronglyMonotone 1 F (ofFun v) ∧ IsSetPairMonotone F (ofFun v) ∧
      ¬ IsSetMonotone F ∧
      (∀ x : H, setTransformedResolvent F v x = {(1 / 2 : ℝ) • x}) ∧
      (∀ x : H, setWarpedResolvent F v x = {(1 / 2 : ℝ) • x}) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hpair : IsSetPairStronglyMonotone 1 (ofFun fun x : H ↦ -x) (ofFun fun x : H ↦ -x) := by
    rw [isSetPairStronglyMonotone_ofFun_right_iff]
    intro x y u₁ u₂ hu₁ hu₂
    rw [mem_ofFun_iff] at hu₁ hu₂
    subst hu₁
    subst hu₂
    rw [show -x - -y = -(x - y) by abel, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, one_mul]
  refine ⟨ofFun (fun x ↦ -x), fun x ↦ -x, hpair, hpair.isSetPairMonotone zero_le_one,
    fun hmono ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h0 := hmono (x := w) (y := 0) (u := -w) (v := -0) rfl rfl
    simp only [sub_zero, neg_zero, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at h0
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hw)]
  · ext y
    simp only [mem_setTransformedResolvent_iff_sub, mem_ofFun_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← show (2 : ℝ) • (-z) = x by rw [two_smul]; exact (sub_eq_iff_eq_add.mp hz).symm,
        smul_smul]
      norm_num
    · rintro rfl
      refine ⟨-((1 / 2 : ℝ) • x), ?_, by rw [neg_neg]⟩
      rw [neg_neg]
      calc x - (1 / 2 : ℝ) • x = (1 - 1 / 2 : ℝ) • x := by rw [sub_smul, one_smul]
        _ = (1 / 2 : ℝ) • x := by norm_num
  · ext y
    simp only [mem_setWarpedResolvent_iff_sub, mem_ofFun_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h2 : (2 : ℝ) • y = x := by
        rw [two_smul]
        exact (sub_eq_iff_eq_add.mp (neg_inj.mp (by
          simpa [show -x - -y = -(x - y) by abel] using h))).symm
      rw [← h2, smul_smul]
      norm_num
    · rintro rfl
      calc -x - -((1 / 2 : ℝ) • x) = (-1 + 1 / 2 : ℝ) • x := by
            rw [add_smul, neg_smul, one_smul]
            abel
        _ = -((1 / 2 : ℝ) • x) := by norm_num

/-- Sharpness witness for `InjOn v (effectiveDomain F)` in
`isAtMostSingleValued_setWarpedResolvent`. -/
theorem exists_nontrivial_transformedResolvent_single_warpedResolvent_not_single (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (F : H → Set H) (v : H → H),
      IsSetPairMonotone F (ofFun v) ∧
      IsAtMostSingleValued (setTransformedResolvent F v) ∧
      ¬ IsAtMostSingleValued (setWarpedResolvent F v) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hpair : IsSetPairMonotone (ofFun (0 : H → H)) (ofFun fun _ ↦ 0) := by
    rw [isSetPairMonotone_ofFun_right_iff]
    intro _ _ _ _ _ _
    simp
  refine ⟨ofFun 0, fun _ ↦ 0, hpair, isAtMostSingleValued_setTransformedResolvent hpair,
    fun h ↦ ?_⟩
  have h0 : (0 : H) ∈ setWarpedResolvent (ofFun (0 : H → H)) (fun _ ↦ 0) 0 := by
    rw [mem_setWarpedResolvent_iff_sub, mem_ofFun_iff, sub_self]
    rfl
  have hw_mem : w ∈ setWarpedResolvent (ofFun (0 : H → H)) (fun _ ↦ 0) 0 := by
    rw [mem_setWarpedResolvent_iff_sub, mem_ofFun_iff, sub_self]
    rfl
  exact hw (h 0 hw_mem h0)

/-- Nontrivial sharpness witness for `IsSeqWeakToStrongClosed`. -/
theorem exists_nontrivial_not_isSeqWeakToStrongClosed (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    (∃ A : H → Set H, (graph A).Nonempty ∧ IsSeqWeakToStrongClosed A) ∧
      (∃ B : H → Set H, (graph B).Nonempty ∧ IsSetMonotone B ∧
        ¬ IsSeqWeakToStrongClosed B) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨⟨ofFun id, ⟨(0, 0), rfl⟩,
      isSeqWeakToStrongClosed_of_isMaximalMonotone isMaximalMonotone_ofFun_id⟩,
    ⟨fun x ↦ if x = 0 then (∅ : Set H) else {0}, ⟨(v, 0), by simp [hv]⟩, ?_,
      fun hclosed ↦ ?_⟩⟩
  · intro x y _ _ _ _
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
  · let seq : ℕ → H := fun n ↦ ((n : ℝ) + 1)⁻¹ • v
    have hnorm : Tendsto seq atTop (𝓝 (0 : H)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    have hweak := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hnorm
    have hmem : ∀ n : ℕ, (0 : H) ∈ (if seq n = 0 then (∅ : Set H) else {0}) := fun n ↦ by
      have hne : seq n ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hv
      simp [hne]
    simpa using hclosed seq (fun _ ↦ 0) 0 0 hmem hweak tendsto_const_nhds

private lemma one_sub_sum_le_prod {f : ℕ → ℝ} (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1)
    (m : ℕ) : 1 - ∑ i ∈ Finset.range m, f i ≤ ∏ i ∈ Finset.range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h3 := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hf₁ m))
    have hsum_nn := Finset.sum_nonneg (s := Finset.range m) fun i _ ↦ hf₀ i
    nlinarith [mul_nonneg hsum_nn (hf₀ m)]

-- Positive non-vacuity check: negative initial step `lam 0 = -1` with harmonic tail converges.
example :
    let T : ℝ → ℝ := fun x ↦ x / 2
    let lam : ℕ → ℝ := fun k ↦ if k = 0 then -1 else 1 / ((k : ℝ) + 1)
    let y : ℕ → ℝ := Nat.rec 0 fun k yk ↦ lam k • (1 : ℝ) + (1 - lam k) • T yk
    lam 0 < 0 ∧ (∀ᶠ k in atTop, 0 ≤ lam k) ∧ Tendsto lam atTop (𝓝 0) ∧
      ¬ Summable lam ∧ Summable (fun k ↦ |lam (k + 1) - lam k|) ∧ Tendsto y atTop (𝓝 0) := by
  intro T lam y
  have hT : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [T, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [← sub_div, abs_div, abs_two]
    linarith [abs_nonneg (a - b)]
  have hfix : Function.fixedPoints T = {0} := by
    ext x
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, T, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlam_nn : ∀ᶠ k in atTop, 0 ≤ lam k := eventually_atTop.mpr ⟨1, fun k hk ↦ by
    simp only [lam, show k ≠ 0 by omega, ↓reduceIte]
    positivity⟩
  have hlam_zero : Tendsto lam atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with k hk
      simp [lam, show k ≠ 0 by omega]
  have hlam_div : ¬ Summable lam := fun hsum ↦ by
    have hshift : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 1] at hsum
      exact hsum.congr fun k ↦ by simp [lam]; ring
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2).mp
      hshift)
  have hlam_var : Summable (fun k ↦ |lam (k + 1) - lam k|) := by
    rw [← summable_nat_add_iff 1]
    have hsq : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hinv_le : ∀ k : ℕ, |lam (k + 2) - lam (k + 1)| ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      fun k ↦ by
        simp only [lam, show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte, one_div]
        have hle : ((k : ℝ) + 3)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        rw [show ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 by push_cast; ring,
          show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring,
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
        rw [show ((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹ = (((k : ℝ) + 2) * ((k : ℝ) + 3))⁻¹ by
          field_simp; ring]
        exact inv_anti₀ (by positivity) (by push_cast; nlinarith)
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hinv_le
      ((summable_nat_add_iff 1).mpr hsq)
  have hproj : Metric.nearestPointProj (Function.fixedPoints T) (1 : ℝ) = 0 := by
    have hmem := Metric.nearestPointProj_mem_of_mem_unpSet (S := Function.fixedPoints T)
      (x := (1 : ℝ)) (by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, by simp [hfix]⟩
          (isClosed_fixedPoints_of_lipschitzWith_one hT)
          (convex_fixedPoints_of_lipschitzWith_one hT)]
        trivial)
    exact Set.mem_singleton_iff.mp (show Metric.nearestPointProj (Function.fixedPoints T) (1 : ℝ) ∈
      ({0} : Set ℝ) by rw [← hfix]; exact hmem)
  have hy_lim := tendsto_nearestPointProj_of_halpernSeq hT ⟨0, by simp [hfix]⟩
    (u := (1 : ℝ)) (lam := lam) (y := y) (fun _ ↦ rfl) hlam_nn hlam_zero hlam_div hlam_var
  rw [hproj] at hy_lim
  exact ⟨by norm_num [lam], hlam_nn, hlam_zero, hlam_div, hlam_var, hy_lim⟩

-- Hypothesis-sharpness check for `¬ Summable lam` in `tendsto_nearestPointProj_of_halpernSeq`.
example :
    let lam : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let y : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.range k, (1 - lam i)
    (∀ k, y (k + 1) = lam k • (0 : ℝ) + (1 - lam k) • (id (y k))) ∧
      (∀ᶠ k in atTop, 0 ≤ lam k) ∧ Tendsto lam atTop (𝓝 0) ∧ Summable lam ∧
      Summable (fun k ↦ |lam (k + 1) - lam k|) ∧ (∀ k, (1 / 4 : ℝ) ≤ y k) ∧
      ¬ Tendsto y atTop (𝓝 (Metric.nearestPointProj (Function.fixedPoints (id : ℝ → ℝ)) 0)) := by
  intro lam y
  have hstep : ∀ k, y (k + 1) = lam k • (0 : ℝ) + (1 - lam k) • (id (y k)) := fun k ↦ by
    simp only [y, Finset.prod_range_succ, smul_eq_mul, id_eq]
    ring
  have hlam_nn : ∀ᶠ k in atTop, 0 ≤ lam k := Eventually.of_forall fun k ↦ by dsimp [lam]; positivity
  have hlam_lt : ∀ k, lam k ≤ 1 := fun k ↦ (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.zero_le (k + 1))).trans_eq (pow_zero _)
  have hlam_zero : Tendsto lam atTop (𝓝 0) := by
    simpa [lam, pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hlam_sum : Summable lam := by
    rw [show lam = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) by ext k; simp [lam, pow_succ]]
    exact summable_geometric_two.mul_right (1 / 2 : ℝ)
  have hsum2 : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ (i + 2)) =
      1 / 2 - (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ m hm => rw [Finset.sum_range_succ, hm, pow_succ]; ring
  have hy_ge : ∀ k, (1 / 4 : ℝ) ≤ y k := fun k ↦ by
    cases k with
    | zero => simp [y]; norm_num
    | succ m =>
      have hsplit : y (m + 1) = (∏ i ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (i + 2))) * (1 / 2) :=
        by dsimp only [y, lam]; rw [Finset.prod_range_succ']; norm_num
      have hbern := one_sub_sum_le_prod (f := fun i ↦ (1 / 2 : ℝ) ^ (i + 2))
        (fun _ ↦ by positivity) (fun i ↦ hlam_lt (i + 1)) m
      rw [hsum2] at hbern
      have htail : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (i + 2)) := by
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
      rw [hsplit]
      linarith
  have hproj : Metric.nearestPointProj (Function.fixedPoints (id : ℝ → ℝ)) 0 = 0 := by
    have hfix : Function.fixedPoints (id : ℝ → ℝ) = Set.univ := by ext; simp
    rw [hfix]
    simpa only [add_zero] using (_root_.VariationalAnalysis.mem_convexNormalCone_iff_proj_eq
      (x := (0 : ℝ)) (v := (0 : ℝ)) Set.univ_nonempty isClosed_univ convex_univ
      (Set.mem_univ 0)).mp ⟨Set.mem_univ 0, fun _ _ ↦ by simp⟩
  refine ⟨hstep, hlam_nn, hlam_zero, hlam_sum,
    ((hlam_sum.comp_injective (add_left_injective 1)).sub hlam_sum).abs, hy_ge, fun hlim ↦ ?_⟩
  rw [hproj] at hlim
  linarith [ge_of_tendsto' hlim hy_ge]

end Witnesses

end PaperLib.MonotoneOperator
