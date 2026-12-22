module

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.DirectTranscription
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Piecewise-Constant Linear Steering and Uniform Ensemble Reachability

This module develops continuous-time piecewise-constant actuation for finite-dimensional linear
time-invariant systems and parameter-indexed linear ensembles over compact topological spaces:

1. **Piecewise-constant signals and piecewise differentiable Duhamel trajectories**: the
   locally-constant-off-finite-set predicate `Dynamics.IsPiecewiseConstantOn`, equivalence with
   finite monotone and strictly monotone partitions, algebraic closure, uniform-grid ZOH
   compatibility, Bochner interval integrability, and piecewise differentiability plus uniqueness
   off finite breakpoint sets for `Matrix.linearVariationOfConstants`.
2. **Finite-dimensional piecewise-constant controllability equivalence**: the horizon-$T$
   piecewise-constant reachable submodule `Matrix.piecewiseConstantReachableSubmodule`, its exact
   equality with `Matrix.reachableSubmodule` for all $T > 0$, and equivalence of
   `Matrix.IsControllable` with exact and $\varepsilon$-approximate piecewise-constant steering.
3. **Uniform ensemble reachability and Krylov density bridge**: `Dynamics.ensembleTrajectory` in
   $C(K, \mathbb{R}^n)$ over compact $K$, uniform matrix-exponential Krylov series convergence, the
   Hahn–Banach equivalence between `Dynamics.IsUniformlyEnsembleControllable` (at variable or fixed
   horizon $T > 0$, and under any linearly isomorphic norm on $\mathbb{R}^n$) and density of
   `Dynamics.ensembleReachableSpan`, pointwise and finite-subensemble Kalman controllability
   necessity, and controllable versus uncontrollable benchmark ensembles on $[0, 1]$.

## Main declarations

- `Dynamics.IsPiecewiseConstantOn`, `Dynamics.isPiecewiseConstantOn_iff_exists_monotone_partition`,
  `Dynamics.IsPiecewiseConstantOn.exists_strictMono_partition`,
  `Dynamics.isPiecewiseConstantOn_clampedPiecewiseConstFun`,
  `Dynamics.IsPiecewiseConstantOn.intervalIntegrable`,
  `Dynamics.IsPiecewiseConstantOn.integral_eq_sum_of_partition`.
- `Matrix.hasDerivAt_linearVariationOfConstants_off_finset`,
  `Matrix.eq_linearVariationOfConstants_of_hasDerivAt_off_finset`,
  `Matrix.piecewiseConstantReachableSubmodule`,
  `Matrix.piecewiseConstantReachableSubmodule_eq_reachableSubmodule`,
  `Matrix.isControllable_iff_piecewiseConstant_steering_of_pos`,
  `Matrix.isControllable_iff_exists_pos_piecewiseConstant_steering`,
  `Matrix.isControllable_iff_approx_piecewiseConstant_steering`.
- `Dynamics.ensembleHomogeneousFlow`, `Dynamics.ensembleKernel`, `Dynamics.ensembleTrajectory`,
  `Dynamics.ensembleKrylovGen`, `Dynamics.ensembleReachableSpan`,
  `Dynamics.ensemblePiecewiseReachableSubmodule`, `Dynamics.IsUniformlyEnsembleControllable`,
  `Dynamics.topologicalClosure_ensemblePiecewiseReachableSubmodule_eq`,
  `Dynamics.isUniformlyEnsembleControllable_iff_topologicalClosure_eq_top`,
  `Dynamics.isUniformlyEnsembleControllable_iff_dense_ensembleReachableSpan`,
  `Dynamics.isUniformlyEnsembleControllable_iff_forall_of_pos`,
  `Dynamics.isUniformlyEnsembleControllable_iff_linearEquiv_norm`,
  `Dynamics.IsUniformlyEnsembleControllable.isControllable_apply`,
  `Dynamics.ensembleBlockDiagDrift`, `Dynamics.ensembleStackedInput`,
  `Dynamics.IsUniformlyEnsembleControllable.isControllable_subensemble`,
  `Dynamics.exists_uniformlyEnsembleControllable_and_not_unitInterval`.

## References

* Wei Miao, Gong Cheng, Jr-Shin Li, *On Uniform Ensemble Controllability of Diagonalizable
  Linear Ensemble Systems*, arXiv:2112.14301 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Matrix

/-! ### 1. General piecewise-constant signals and partition equivalence -/

namespace Dynamics

/-- A signal `u : ℝ → U` is **piecewise constant** on `(a, b)` if there exists a finite breakpoint
set `P : Finset ℝ` such that `u` is locally constant at every `s ∈ Set.Ioo a b \ P`. -/
def IsPiecewiseConstantOn {U : Type*} (u : ℝ → U) (a b : ℝ) : Prop :=
  ∃ P : Finset ℝ, ∀ s ∈ Ioo a b \ (P : Set ℝ), u =ᶠ[nhds s] Function.const ℝ (u s)

/-- Definitional unfolding of `Dynamics.IsPiecewiseConstantOn`. -/
theorem isPiecewiseConstantOn_def {U : Type*} (u : ℝ → U) (a b : ℝ) :
    IsPiecewiseConstantOn u a b =
      (∃ P : Finset ℝ, ∀ s ∈ Ioo a b \ (P : Set ℝ), u =ᶠ[nhds s] Function.const ℝ (u s)) := rfl

@[simp, grind =] lemma isPiecewiseConstantOn_iff {U : Type*} {u : ℝ → U} {a b : ℝ} :
    IsPiecewiseConstantOn u a b ↔
      ∃ P : Finset ℝ, ∀ s ∈ Ioo a b \ (P : Set ℝ), u =ᶠ[nhds s] Function.const ℝ (u s) := Iff.rfl

/-- Every constant function `Function.const ℝ c` is piecewise constant on `(a, b)`. -/
theorem isPiecewiseConstantOn_const {U : Type*} (c : U) (a b : ℝ) :
    IsPiecewiseConstantOn (Function.const ℝ c) a b := ⟨∅, fun _ _ ↦ EventuallyEq.rfl⟩

/-- When `b ≤ a`, every signal is vacuously piecewise constant on `(a, b)`. -/
theorem IsPiecewiseConstantOn.of_le {U : Type*} (u : ℝ → U) {a b : ℝ} (hab : b ≤ a) :
    IsPiecewiseConstantOn u a b :=
  ⟨∅, fun _ hs ↦ (not_lt_of_ge hab (hs.1.1.trans hs.1.2)).elim⟩

/-- `IsPiecewiseConstantOn` depends only on the values of `u` inside `Ioo a b`. -/
theorem IsPiecewiseConstantOn.congr_Ioo {U : Type*} {u v : ℝ → U} {a b : ℝ}
    (hu : IsPiecewiseConstantOn u a b) (huv : EqOn u v (Ioo a b)) :
    IsPiecewiseConstantOn v a b := by
  obtain ⟨P, hP⟩ := hu; refine ⟨P, fun s hs ↦ ?_⟩
  have heq : u =ᶠ[nhds s] v := eventually_of_mem (isOpen_Ioo.mem_nhds hs.1) fun y hy ↦ huv hy
  exact heq.symm.trans ((hP s hs).trans (EventuallyEq.of_eq (congrArg _ (huv hs.1))))

/-- Restriction of `IsPiecewiseConstantOn` to any subinterval `(c, d)` with `a ≤ c` and `d ≤ b`. -/
theorem IsPiecewiseConstantOn.mono {U : Type*} {u : ℝ → U} {a b c d : ℝ}
    (hu : IsPiecewiseConstantOn u a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsPiecewiseConstantOn u c d :=
  let ⟨P, hP⟩ := hu; ⟨P, fun s hs ↦ hP s ⟨Ioo_subset_Ioo hac hdb hs.1, hs.2⟩⟩

/-- Post-composition with an arbitrary function `g : U → V` preserves `IsPiecewiseConstantOn`. -/
theorem IsPiecewiseConstantOn.comp {U V : Type*} {u : ℝ → U} {a b : ℝ}
    (hu : IsPiecewiseConstantOn u a b) (g : U → V) :
    IsPiecewiseConstantOn (fun s ↦ g (u s)) a b :=
  let ⟨P, hP⟩ := hu; ⟨P, fun s hs ↦ (hP s hs).fun_comp g⟩

private lemma IsPiecewiseConstantOn.prodMk {U V : Type*} {u : ℝ → U} {v : ℝ → V} {a b : ℝ}
    (hu : IsPiecewiseConstantOn u a b) (hv : IsPiecewiseConstantOn v a b) :
    IsPiecewiseConstantOn (fun s ↦ (u s, v s)) a b := by
  classical
  obtain ⟨P₁, hP₁⟩ := hu; obtain ⟨P₂, hP₂⟩ := hv
  refine ⟨P₁ ∪ P₂, fun s hs ↦ (hP₁ s ⟨hs.1, fun h ↦ hs.2 (Finset.mem_coe.mpr
    (Finset.mem_union_left P₂ h))⟩).prodMk (hP₂ s ⟨hs.1, fun h ↦ hs.2 (Finset.mem_coe.mpr
    (Finset.mem_union_right P₁ h))⟩)⟩

/-- Pointwise sum of piecewise-constant signals on `(a, b)` is piecewise constant. -/
theorem IsPiecewiseConstantOn.add {U : Type*} [Add U] {u v : ℝ → U} {a b : ℝ}
    (hu : IsPiecewiseConstantOn u a b) (hv : IsPiecewiseConstantOn v a b) :
    IsPiecewiseConstantOn (u + v) a b := (hu.prodMk hv).comp fun p ↦ p.1 + p.2

/-- Pointwise difference of piecewise-constant signals on `(a, b)` is piecewise constant. -/
theorem IsPiecewiseConstantOn.sub {U : Type*} [Sub U] {u v : ℝ → U} {a b : ℝ}
    (hu : IsPiecewiseConstantOn u a b) (hv : IsPiecewiseConstantOn v a b) :
    IsPiecewiseConstantOn (u - v) a b := (hu.prodMk hv).comp fun p ↦ p.1 - p.2

/-- Pointwise negation of a piecewise-constant signal on `(a, b)` is piecewise constant. -/
theorem IsPiecewiseConstantOn.neg {U : Type*} [Neg U] {u : ℝ → U} {a b : ℝ}
    (hu : IsPiecewiseConstantOn u a b) : IsPiecewiseConstantOn (-u) a b := hu.comp fun x ↦ -x

/-- Pointwise scalar product of piecewise-constant scalar and vector signals is piecewise constant.
-/
theorem IsPiecewiseConstantOn.smul {R U : Type*} [SMul R U] {c : ℝ → R} {u : ℝ → U} {a b : ℝ}
    (hc : IsPiecewiseConstantOn c a b) (hu : IsPiecewiseConstantOn u a b) :
    IsPiecewiseConstantOn (fun s ↦ c s • u s) a b := (hc.prodMk hu).comp fun p ↦ p.1 • p.2

/-- Left scalar multiplication by a constant scalar `r` preserves `IsPiecewiseConstantOn`. -/
theorem IsPiecewiseConstantOn.const_smul {R U : Type*} [SMul R U] {u : ℝ → U} {a b : ℝ}
    (hu : IsPiecewiseConstantOn u a b) (r : R) : IsPiecewiseConstantOn (r • u) a b :=
  hu.comp fun x ↦ r • x

private noncomputable def openIntervalPulse {U : Type*} [Zero U] (t₁ t₂ : ℝ) (v : U) (s : ℝ) : U :=
  (Ioo t₁ t₂).indicator (fun _ ↦ v) s

private lemma isPiecewiseConstantOn_openIntervalPulse {U : Type*} [Zero U] (t₁ t₂ : ℝ) (v : U)
    (a b : ℝ) : IsPiecewiseConstantOn (openIntervalPulse t₁ t₂ v) a b := by
  classical
  rcases le_or_gt t₁ t₂ with hle | hgt
  · refine ⟨{t₁, t₂}, fun s hs ↦ ?_⟩
    have hne₁ : s ≠ t₁ := fun h ↦ hs.2 (by simp [h])
    have hne₂ : s ≠ t₂ := fun h ↦ hs.2 (by simp [h])
    by_cases hmem : s ∈ Ioo t₁ t₂
    · exact eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun y hy ↦ by
        simp [openIntervalPulse, hmem, hy]
    · have hs_compl : s ∈ (Icc t₁ t₂)ᶜ := fun hIcc ↦
        hmem ⟨lt_of_le_of_ne hIcc.1 hne₁.symm, lt_of_le_of_ne hIcc.2 hne₂⟩
      refine eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hs_compl) fun y hy ↦ ?_
      simp [openIntervalPulse, hmem, show y ∉ Ioo t₁ t₂ from fun h ↦ hy (Ioo_subset_Icc_self h)]
  · refine ⟨∅, fun s _ ↦ Eventually.of_forall fun y ↦ ?_⟩
    simp [openIntervalPulse, show y ∉ Ioo t₁ t₂ from fun h ↦ (h.1.trans h.2).not_gt hgt,
      show s ∉ Ioo t₁ t₂ from fun h ↦ (h.1.trans h.2).not_gt hgt]

private lemma eq_on_Ioo_of_eventuallyEq_const {U : Type*} {u : ℝ → U} {c d : ℝ}
    (hloc : ∀ s ∈ Ioo c d, u =ᶠ[nhds s] Function.const ℝ (u s))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo c d) (hs₂ : s₂ ∈ Ioo c d) : u s₁ = u s₂ := by
  let O₁ : Set ℝ := {s ∈ Ioo c d | u s = u s₁}
  let O₂ : Set ℝ := {s ∈ Ioo c d | u s ≠ u s₁}
  have hO₁ : IsOpen O₁ := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds hs.1, hloc s hs.1] with y hy₁ hy₂
    exact ⟨hy₁, hy₂.trans hs.2⟩
  have hO₂ : IsOpen O₂ := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds hs.1, hloc s hs.1] with y hy₁ hy₂
    exact ⟨hy₁, fun hy_eq ↦ hs.2 (hy₂.symm.trans hy_eq)⟩
  have hcov : Ioo c d ⊆ O₁ ∪ O₂ := fun s hs ↦
    (em (u s = u s₁)).elim (fun h ↦ Or.inl ⟨hs, h⟩) (fun h ↦ Or.inr ⟨hs, h⟩)
  by_contra hne
  obtain ⟨_, _, hy₁, hy₂⟩ := isPreconnected_Ioo O₁ O₂ hO₁ hO₂ hcov
    ⟨s₁, hs₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs₂, Ne.symm hne⟩
  exact hy₂.2 hy₁.2

/-- **Strictly monotone partition extraction (`a < b`).** -/
theorem IsPiecewiseConstantOn.exists_strictMono_partition {U : Type*} {u : ℝ → U} {a b : ℝ}
    (hab : a < b) (hu : IsPiecewiseConstantOn u a b) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (c : Fin N → U),
      0 < N ∧ t 0 = a ∧ t (Fin.last N) = b ∧ StrictMono t ∧
        ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = c k := by
  classical
  obtain ⟨P, hP⟩ := hu
  let Q : Finset ℝ := insert a (insert b (P.filter fun x ↦ a < x ∧ x < b))
  have haQ : a ∈ Q := Finset.mem_insert_self a _
  have hbQ : b ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hcard_two : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨a, haQ, b, hbQ, hab.ne⟩
  let N : ℕ := Q.card - 1
  have hQ_card : Q.card = N + 1 := by omega
  let e : Fin (N + 1) ↪o ℝ := Q.orderEmbOfFin hQ_card
  have he_surj : ∀ x ∈ Q, ∃ j : Fin (N + 1), e j = x := fun x hx ↦ by
    have hx_coe : x ∈ (Q : Set ℝ) := hx; rwa [← Finset.range_orderEmbOfFin Q hQ_card] at hx_coe
  have hQ_bounds : ∀ x ∈ Q, a ≤ x ∧ x ≤ b := fun x hx ↦ by
    simp only [Q, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, hxa, hxb⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨hxa.le, hxb.le⟩
  have he0 : e 0 = a := by
    obtain ⟨j, hj⟩ := he_surj a haQ
    exact le_antisymm (hj ▸ e.monotone (Fin.zero_le j))
      (hQ_bounds (e 0) (Q.orderEmbOfFin_mem hQ_card 0)).1
  have helast : e (Fin.last N) = b := by
    obtain ⟨j, hj⟩ := he_surj b hbQ
    exact le_antisymm (hQ_bounds (e (Fin.last N)) (Q.orderEmbOfFin_mem hQ_card _)).2
      (hj ▸ e.monotone (Fin.le_last j))
  refine ⟨N, e, fun k ↦ u ((e k.castSucc + e k.succ) / 2), by omega, he0, helast, e.strictMono,
    fun k s hs ↦ ?_⟩
  have hmid : (e k.castSucc + e k.succ) / 2 ∈ Ioo (e k.castSucc) (e k.succ) := by
    have hlt : e k.castSucc < e k.succ := e.strictMono Fin.castSucc_lt_succ
    exact ⟨by linarith, by linarith⟩
  have hdisj : ∀ y ∈ Ioo (e k.castSucc) (e k.succ), y ∈ Ioo a b \ (P : Set ℝ) := fun y hy ↦ by
    have ha_le : a ≤ e k.castSucc := he0 ▸ e.monotone (Fin.zero_le k.castSucc)
    have hb_ge : e k.succ ≤ b := helast ▸ e.monotone (Fin.le_last k.succ)
    have hy_ab : y ∈ Ioo a b := ⟨ha_le.trans_lt hy.1, hy.2.trans_le hb_ge⟩
    refine ⟨hy_ab, fun hyP ↦ ?_⟩
    obtain ⟨j, hj⟩ := he_surj y
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyP, hy_ab⟩)))
    have hj1 : (k : ℕ) < (j : ℕ) := e.strictMono.lt_iff_lt.mp (hj ▸ hy.1)
    have hj2 : (j : ℕ) < (k : ℕ) + 1 := e.strictMono.lt_iff_lt.mp (hj ▸ hy.2)
    omega
  exact eq_on_Ioo_of_eventuallyEq_const (fun y hy ↦ hP y (hdisj y hy)) hs hmid

/-- **Monotone partition characterization (`a ≤ b`).** -/
theorem isPiecewiseConstantOn_iff_exists_monotone_partition {U : Type*} {u : ℝ → U} {a b : ℝ}
    (hab : a ≤ b) :
    IsPiecewiseConstantOn u a b ↔
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (c : Fin N → U),
        t 0 = a ∧ t (Fin.last N) = b ∧ Monotone t ∧
          ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = c k := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨0, fun _ ↦ a, Fin.elim0, rfl, rfl, monotone_const, fun k ↦ Fin.elim0 k⟩
    · obtain ⟨N, t, c, _, ht0, htl, hstrict, hc⟩ := hu.exists_strictMono_partition hlt
      exact ⟨N, t, c, ht0, htl, hstrict.monotone, hc⟩
  · classical
    rintro ⟨N, t, c, ht0, htl, _, hc⟩; refine ⟨Finset.univ.image t, fun s hs ↦ ?_⟩
    have hs_not : ∀ i : Fin (N + 1), t i ≠ s := fun i hi ↦
      hs.2 (Finset.mem_coe.mpr (hi ▸ Finset.mem_image_of_mem t (Finset.mem_univ i)))
    let S : Finset (Fin (N + 1)) := Finset.univ.filter fun i ↦ t i < s
    have h0S : (0 : Fin (N + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht0 ▸ hs.1.1⟩
    let i₀ : Fin (N + 1) := S.max' ⟨0, h0S⟩
    have hi₀_lt : t i₀ < s := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
    have hi₀_ne_last : i₀ ≠ Fin.last N := fun h ↦ (htl ▸ h ▸ hi₀_lt).not_gt hs.1.2
    let k : Fin N := ⟨i₀.val, Nat.lt_of_le_of_ne (Fin.is_le i₀) (fun hv ↦ hi₀_ne_last (Fin.ext hv))⟩
    have hk_cast : k.castSucc = i₀ := Fin.ext rfl
    have hk_succ_ge : s ≤ t k.succ := by
      by_contra hlt_s; push Not at hlt_s
      exact (hk_cast ▸ Fin.castSucc_lt_succ (i := k)).not_ge
        (S.le_max' k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_s⟩))
    have hs_sub : s ∈ Ioo (t k.castSucc) (t k.succ) :=
      ⟨hk_cast ▸ hi₀_lt, lt_of_le_of_ne hk_succ_ge (hs_not k.succ).symm⟩
    refine eventually_of_mem (isOpen_Ioo.mem_nhds hs_sub) fun y hy ↦ ?_
    change u y = u s; rw [hc k y hy, hc k s hs_sub]

/-- Unclamped uniform time-grid interpolants `piecewiseConstFun a b N u` (`0 < N`) satisfy
`IsPiecewiseConstantOn` on `(a, b)`. -/
theorem isPiecewiseConstantOn_piecewiseConstFun {U : Type*} (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (u : ℕ → U) : IsPiecewiseConstantOn (piecewiseConstFun a b N u) a b := by
  rcases le_or_gt b a with hba | hab
  · exact IsPiecewiseConstantOn.of_le _ hba
  · rw [isPiecewiseConstantOn_iff_exists_monotone_partition hab.le]
    refine ⟨N, fun i ↦ timeGridNode a b N i.val, fun k ↦ u k.val, timeGridNode_zero a b N,
      timeGridNode_eq_right a b hN.ne', fun _ _ hij ↦ monotone_timeGridNode hab.le N hij,
      fun k s hs ↦ ?_⟩
    dsimp only at hs ⊢
    rw [Fin.val_castSucc, Fin.val_succ,
      ← uIoo_of_le (monotone_timeGridNode hab.le N (Nat.le_succ k.val))] at hs
    exact piecewiseConstFun_apply_of_mem_uIoo hab.ne hN u hs

/-- Clamped uniform time-grid interpolants `clampedPiecewiseConstFun a b N u` (`0 < N`) satisfy
`IsPiecewiseConstantOn` on `(a, b)`. -/
theorem isPiecewiseConstantOn_clampedPiecewiseConstFun {U : Type*} (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (u : ℕ → U) : IsPiecewiseConstantOn (clampedPiecewiseConstFun a b N u) a b := by
  rcases le_or_gt b a with hba | hab
  · exact IsPiecewiseConstantOn.of_le _ hba
  · rw [isPiecewiseConstantOn_iff_exists_monotone_partition hab.le]
    refine ⟨N, fun i ↦ timeGridNode a b N i.val, fun k ↦ u k.val, timeGridNode_zero a b N,
      timeGridNode_eq_right a b hN.ne', fun _ _ hij ↦ monotone_timeGridNode hab.le N hij,
      fun k s hs ↦ ?_⟩
    dsimp only at hs ⊢
    rw [Fin.val_castSucc, Fin.val_succ,
      ← uIoo_of_le (monotone_timeGridNode hab.le N (Nat.le_succ k.val))] at hs
    exact clampedPiecewiseConstFun_apply_of_mem_uIoo hab.ne hN k.isLt u hs

private lemma intervalIntegrable_partition_step {U E : Type*} [NormedAddCommGroup E]
    {u : ℝ → U} {a b : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ} {c : Fin N → U}
    (ht0 : t 0 = a) (htl : t (Fin.last N) = b) (hmono : Monotone t)
    (hc : ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = c k)
    {F : ℝ → U → E} (hF : ∀ v : U, ContinuousOn (fun s ↦ F s v) (Icc a b)) (k : Fin N) :
    IntervalIntegrable (fun s ↦ F s (u s)) volume (t k.castSucc) (t k.succ) := by
  have hle : t k.castSucc ≤ t k.succ := hmono (Fin.castSucc_le_succ k)
  have hsub : uIcc (t k.castSucc) (t k.succ) ⊆ Icc a b := by
    rw [uIcc_of_le hle]
    exact Icc_subset_Icc (ht0 ▸ hmono (Fin.zero_le _)) (htl ▸ hmono (Fin.le_last _))
  refine (((hF (c k)).mono hsub).intervalIntegrable).congr_uIoo fun s hs ↦ ?_
  rw [uIoo_of_le hle] at hs; rw [hc k s hs]

/-- **Bochner interval integrability along a piecewise-constant signal.** -/
theorem IsPiecewiseConstantOn.intervalIntegrable {U E : Type*} [NormedAddCommGroup E]
    {u : ℝ → U} {a b : ℝ} (hu : IsPiecewiseConstantOn u a b) (hab : a ≤ b)
    {F : ℝ → U → E} (hF : ∀ v : U, ContinuousOn (fun s ↦ F s v) (Icc a b)) :
    IntervalIntegrable (fun s ↦ F s (u s)) volume a b := by
  obtain ⟨N, t, c, ht0, htl, hmono, hc⟩ :=
    (isPiecewiseConstantOn_iff_exists_monotone_partition hab).mp hu
  let τ : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then t ⟨k, hk⟩ else b
  have hτ0 : τ 0 = a := by simp only [τ, Nat.zero_lt_succ, ↓reduceDIte]; exact ht0
  have hτN : τ N = b := by simp only [τ, Nat.lt_succ_self, ↓reduceDIte]; exact htl
  rw [← hτ0, ← hτN]; refine IntervalIntegrable.trans_iterate fun k hk ↦ ?_
  simp only [τ, Nat.lt_succ_of_lt hk, Nat.succ_lt_succ hk, ↓reduceDIte]
  exact intervalIntegrable_partition_step ht0 htl hmono hc hF ⟨k, hk⟩

/-- Jointly continuous uncurried variant of `IsPiecewiseConstantOn.intervalIntegrable`. -/
theorem IsPiecewiseConstantOn.intervalIntegrable_uncurry {U E : Type*} [TopologicalSpace U]
    [NormedAddCommGroup E] {u : ℝ → U} {a b : ℝ} (hu : IsPiecewiseConstantOn u a b) (hab : a ≤ b)
    {F : ℝ × U → E} (hF : Continuous F) :
    IntervalIntegrable (fun s ↦ F (s, u s)) volume a b :=
  hu.intervalIntegrable hab fun v ↦
    (hF.comp (continuous_id.prodMk (continuous_const (y := v)))).continuousOn

/-- **Partition integral decomposition.** -/
theorem IsPiecewiseConstantOn.integral_eq_sum_of_partition {U E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → U} {a b : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ} {c : Fin N → U}
    (ht0 : t 0 = a) (htl : t (Fin.last N) = b) (hmono : Monotone t)
    (hc : ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = c k)
    {F : ℝ → U → E} (hF : ∀ v : U, ContinuousOn (fun s ↦ F s v) (Icc a b)) :
    ∫ s in a..b, F s (u s) = ∑ k : Fin N, ∫ s in t k.castSucc..t k.succ, F s (c k) := by
  let τ : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then t ⟨k, hk⟩ else b
  have hτ_int : ∀ k < N,
      IntervalIntegrable (fun s ↦ F s (u s)) volume (τ k) (τ (k + 1)) := fun k hk ↦ by
    simp only [τ, Nat.lt_succ_of_lt hk, Nat.succ_lt_succ hk, ↓reduceDIte]
    exact intervalIntegrable_partition_step ht0 htl hmono hc hF ⟨k, hk⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hτ_int
  have hτ0 : τ 0 = a := by simp only [τ, Nat.zero_lt_succ, ↓reduceDIte]; exact ht0
  have hτN : τ N = b := by simp only [τ, Nat.lt_succ_self, ↓reduceDIte]; exact htl
  rw [hτ0, hτN] at hsum; rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [τ, Nat.lt_succ_of_lt k.isLt, Nat.succ_lt_succ k.isLt, ↓reduceDIte]
  have hle : t k.castSucc ≤ t k.succ := hmono (Fin.castSucc_le_succ k)
  refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
  change s ∈ uIoo (t k.castSucc) (t k.succ) at hs
  rw [uIoo_of_le hle] at hs; rw [hc k s hs]

end Dynamics

/-! ### 2. Real-analytic, pulse-integral, and Hahn–Banach closure helpers -/

section AnalyticAndHahnBanachHelpers

private lemma eq_zero_on_Ioo_of_integral_eq_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo a b))
    (hint : ∀ t₁ t₂ : ℝ, a < t₁ → t₁ < t₂ → t₂ < b → ∫ s in t₁..t₂, g s = 0) :
    ∀ s ∈ Ioo a b, g s = 0 := by
  have hnonpos : ∀ {h : ℝ → ℝ}, ContinuousOn h (Ioo a b) →
      (∀ t₁ t₂ : ℝ, a < t₁ → t₁ < t₂ → t₂ < b → ∫ s in t₁..t₂, h s = 0) →
      ∀ s₀ ∈ Ioo a b, h s₀ ≤ 0 := by
    intro h hh h_int s₀ hs₀; by_contra hpos; push Not at hpos
    obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem
      (isOpen_Ioo.mem_nhds hs₀)
      ((hh.continuousAt (isOpen_Ioo.mem_nhds hs₀)).eventually (Ici_mem_nhds (half_lt_self hpos))))
    have hdist_sub : ∀ s ∈ Icc (s₀ - δ / 2) (s₀ + δ / 2), dist s s₀ < δ := fun s hs ↦ by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht₁_mem := (hball (hdist_sub (s₀ - δ / 2) ⟨le_rfl, by linarith⟩)).1
    have ht₂_mem := (hball (hdist_sub (s₀ + δ / 2) ⟨by linarith, le_rfl⟩)).1
    have hh_int : IntervalIntegrable h volume (s₀ - δ / 2) (s₀ + δ / 2) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]
      exact hh.mono fun s hs ↦ ⟨ht₁_mem.1.trans_le hs.1, hs.2.trans_lt ht₂_mem.2⟩
    have hmono := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hh_int
      fun s hs ↦ (hball (hdist_sub s hs)).2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      h_int (s₀ - δ / 2) (s₀ + δ / 2) ht₁_mem.1 (by linarith) ht₂_mem.2] at hmono
    nlinarith
  intro s hs; refine le_antisymm (hnonpos hg hint s hs) ?_
  have hneg : (fun x ↦ -g x) s ≤ 0 := hnonpos (show ContinuousOn (fun x ↦ -g x) (Ioo a b) from
    hg.neg) (fun t₁ t₂ h1 h2 h3 ↦ by
      rw [intervalIntegral.integral_neg, hint t₁ t₂ h1 h2 h3, neg_zero]) s hs
  dsimp only at hneg; linarith

private lemma eq_zero_of_entire_powerSeries_eq_zero_on_Ioo {a : ℕ → ℝ} {T : ℝ} (hT : 0 < T)
    (hconv : ∀ τ : ℝ, Summable fun k : ℕ ↦ a k * τ ^ k)
    (hzero : ∀ τ ∈ Ioo 0 T, (∑' k : ℕ, a k * τ ^ k) = 0) : ∀ k : ℕ, a k = 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hp_sum : ∀ τ : ℝ, HasSum (fun k : ℕ ↦ p k fun _ ↦ τ) (∑' k : ℕ, a k * τ ^ k) := fun τ ↦
    (hconv τ).hasSum.congr_fun fun k ↦ by simp [p, FormalMultilinearSeries.ofScalars]
  have hp_top : p.radius = ⊤ := ENNReal.eq_top_of_forall_nnreal_le fun r ↦
    p.le_radius_of_summable ((hconv r).norm.congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg r.coe_nonneg k)]; simp [p])
  have hf_ball : HasFPowerSeriesOnBall (fun τ ↦ ∑' k : ℕ, a k * τ ^ k) p 0 ⊤ :=
    ⟨hp_top.ge, ENNReal.zero_lt_top, fun {y} _ ↦ by simpa using hp_sum y⟩
  have hf_an : AnalyticOnNhd ℝ (fun τ ↦ ∑' k : ℕ, a k * τ ^ k) univ := fun _ _ ↦
    hf_ball.analyticAt_of_mem (by simp)
  have hmem_nhds : Ioo 0 T ∈ nhds (T / 2) := isOpen_Ioo.mem_nhds ⟨half_pos hT, half_lt_self hT⟩
  have hfreq : ∃ᶠ τ in nhdsWithin (T / 2) {T / 2}ᶜ, (∑' k : ℕ, a k * τ ^ k) = 0 :=
    Filter.frequently_iff.mpr fun {U} hU ↦
      let ⟨y, hy⟩ := Filter.nonempty_of_mem (inter_mem hU (mem_nhdsWithin_of_mem_nhds hmem_nhds))
      ⟨y, hy.1, hzero y hy.2⟩
  have hall := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ (T / 2)) hfreq
  have hp0 : HasFPowerSeriesAt 0 p 0 :=
    hf_ball.hasFPowerSeriesAt.congr (Eventually.of_forall fun z ↦ hall (mem_univ z))
  intro k; simpa [p, FormalMultilinearSeries.ofScalars] using hp0.apply_eq_zero k 1

private lemma mem_topologicalClosure_iff_forall_dual_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Submodule ℝ E) (z : E) :
    z ∈ W.topologicalClosure ↔ ∀ φ : E →L[ℝ] ℝ, (∀ w ∈ W, φ w = 0) → φ z = 0 := by
  refine ⟨fun hz φ hφ ↦ (isClosed_eq φ.continuous continuous_const).closure_subset_iff.mpr
    (show (W : Set E) ⊆ {x : E | φ x = 0} from hφ) hz, fun hdual ↦ ?_⟩
  by_contra hz
  obtain ⟨φ, u, hW_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
    W.topologicalClosure.convex W.isClosed_topologicalClosure hz
  have hφ0_on_W : ∀ w ∈ W, φ w = 0 := fun w hw ↦ by
    by_contra hne
    have hlt := hW_lt (((u + 1) / φ w) • w) (W.le_topologicalClosure (W.smul_mem _ hw))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt; linarith
  have hu_pos : 0 < u := by simpa using hW_lt 0 W.topologicalClosure.zero_mem
  exact (hu_pos.trans hu_lt).ne' (hdual φ hφ0_on_W)

private lemma intervalIntegral_mem_topologicalClosure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : Submodule ℝ E} {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E}
    (hγ : IntervalIntegrable γ volume a b)
    (hmem : ∀ s ∈ Ioo a b, γ s ∈ W.topologicalClosure) :
    (∫ s in a..b, γ s) ∈ W.topologicalClosure := by
  rw [mem_topologicalClosure_iff_forall_dual_eq_zero]; intro φ hφ
  rw [← φ.intervalIntegral_comp_comm hγ,
    intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [uIoo_of_le hab] at hs
      exact (mem_topologicalClosure_iff_forall_dual_eq_zero W (γ s)).mp (hmem s hs) φ hφ,
    intervalIntegral.integral_zero]

private lemma integral_piecewiseConstant_mem_topologicalClosure {U E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : Submodule ℝ E} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → U}
    (hu : Dynamics.IsPiecewiseConstantOn u 0 T) {F : ℝ → U → E}
    (hF : ∀ v : U, ContinuousOn (fun s ↦ F s v) (Icc 0 T))
    (hmem : ∀ (s : ℝ) (v : U), F s v ∈ W.topologicalClosure) :
    (∫ s in (0 : ℝ)..T, F s (u s)) ∈ W.topologicalClosure := by
  obtain ⟨N, t, c, ht0, htl, hmono, hc⟩ :=
    (Dynamics.isPiecewiseConstantOn_iff_exists_monotone_partition hT).mp hu
  rw [Dynamics.IsPiecewiseConstantOn.integral_eq_sum_of_partition ht0 htl hmono hc hF]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have hle : t k.castSucc ≤ t k.succ := hmono (Fin.castSucc_le_succ k)
  have hsub : uIcc (t k.castSucc) (t k.succ) ⊆ Icc 0 T := by
    rw [uIcc_of_le hle]
    exact Icc_subset_Icc (ht0 ▸ hmono (Fin.zero_le _)) (htl ▸ hmono (Fin.le_last _))
  exact intervalIntegral_mem_topologicalClosure hle (((hF (c k)).mono hsub).intervalIntegrable)
    fun s _ ↦ hmem s (c k)

private lemma integral_openIntervalPulse_eq {U E : Type*} [Zero U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ t₂ T : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < T) (v : U)
    {F : ℝ → U → E} (hF0 : ∀ s : ℝ, F s 0 = 0) (hF_cont : ∀ w : U, Continuous (fun s ↦ F s w)) :
    ∫ s in (0 : ℝ)..T, F s (Dynamics.openIntervalPulse t₁ t₂ v s) = ∫ s in t₁..t₂, F s v := by
  have hT : 0 ≤ T := (ht₁.trans (ht₁₂.trans ht₂)).le
  let u : ℝ → U := Dynamics.openIntervalPulse t₁ t₂ v
  have hu_int := (Dynamics.isPiecewiseConstantOn_openIntervalPulse t₁ t₂ v 0 T).intervalIntegrable
    hT fun w ↦ (hF_cont w).continuousOn
  have h01 := hu_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le hT]; exact ⟨ht₁.le, (ht₁₂.trans ht₂).le⟩))
  have h12 := hu_int.mono_set (uIcc_subset_uIcc
    (by rw [uIcc_of_le hT]; exact ⟨ht₁.le, (ht₁₂.trans ht₂).le⟩)
    (by rw [uIcc_of_le hT]; exact ⟨(ht₁.trans ht₁₂).le, ht₂.le⟩))
  have h2T := hu_int.mono_set (uIcc_subset_uIcc
    (by rw [uIcc_of_le hT]; exact ⟨(ht₁.trans ht₁₂).le, ht₂.le⟩) right_mem_uIcc)
  have hint_01 : ∫ s in (0 : ℝ)..t₁, F s (u s) = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : E)) fun s hs ↦ by
      rw [uIoo_of_le ht₁.le] at hs
      simp [u, Dynamics.openIntervalPulse, show s ∉ Ioo t₁ t₂ from fun h ↦ hs.2.not_gt h.1, hF0],
      intervalIntegral.integral_zero]
  have hint_2T : ∫ s in t₂..T, F s (u s) = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : E)) fun s hs ↦ by
      rw [uIoo_of_le ht₂.le] at hs
      simp [u, Dynamics.openIntervalPulse, show s ∉ Ioo t₁ t₂ from fun h ↦ hs.1.not_gt h.2, hF0],
      intervalIntegral.integral_zero]
  have hint_12 : ∫ s in t₁..t₂, F s (u s) = ∫ s in t₁..t₂, F s v :=
    intervalIntegral.integral_congr_uIoo fun s hs ↦ by
      rw [uIoo_of_le ht₁₂.le] at hs; simp [u, Dynamics.openIntervalPulse, hs]
  rw [← intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h2T,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h12,
    hint_01, hint_12, hint_2T, zero_add, add_zero]

private lemma dual_apply_eq_zero_of_pulse_integrals_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {Φ : ℝ → E} (hΦ_cont : Continuous Φ) {w : ℕ → E}
    (hsum : ∀ τ : ℝ, HasSum (fun k : ℕ ↦ (τ ^ k / (Nat.factorial k : ℝ)) • w k) (Φ τ))
    (φ : E →L[ℝ] ℝ)
    (hpulse : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < T → φ (∫ s in t₁..t₂, Φ (T - s)) = 0)
    (k : ℕ) : φ (w k) = 0 := by
  have hsub_cont : Continuous (fun s : ℝ ↦ Φ (T - s)) :=
    hΦ_cont.comp (continuous_const.sub continuous_id)
  have hzero_Ioo := eq_zero_on_Ioo_of_integral_eq_zero (φ.continuous.comp hsub_cont).continuousOn
    fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦
      (φ.intervalIntegral_comp_comm (hsub_cont.intervalIntegrable (μ := volume) t₁ t₂)).trans
        (hpulse t₁ t₂ ht₁ ht₁₂ ht₂)
  have hzero_τ : ∀ τ ∈ Ioo 0 T, φ (Φ τ) = 0 := fun τ hτ ↦ by
    simpa [sub_sub_cancel] using hzero_Ioo (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hseries : ∀ τ : ℝ,
      HasSum (fun m_idx : ℕ ↦ (φ (w m_idx) / (Nat.factorial m_idx : ℝ)) * τ ^ m_idx) (φ (Φ τ)) :=
    fun τ ↦ ((hsum τ).map φ φ.continuous).congr_fun fun m_idx ↦ by
      dsimp only [Function.comp_def]; rw [map_smul, smul_eq_mul]; ring
  have hcoeff := eq_zero_of_entire_powerSeries_eq_zero_on_Ioo hT
    (fun τ ↦ (hseries τ).summable) (fun τ hτ ↦ (hseries τ).tsum_eq.trans (hzero_τ τ hτ)) k
  exact (div_eq_zero_iff.mp hcoeff).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private lemma topologicalClosure_eq_self_of_finDim {n : Type*} [Finite n]
    (V : Submodule ℝ (n → ℝ)) : V.topologicalClosure = V :=
  SetLike.coe_injective V.isClosed_of_finiteDimensional.closure_eq

end AnalyticAndHahnBanachHelpers

/-! ### 3. Piecewise-constant ODE trajectories and finite-dimensional controllability -/

namespace Matrix

/-- Joint continuity of matrix-vector multiplication `(M, v) ↦ M *ᵥ v` over `ℝ`. -/
theorem continuous_mulVec {n p : Type*} [Fintype p] :
    Continuous fun q : Matrix n p ℝ × (p → ℝ) ↦ q.1 *ᵥ q.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun q : Matrix n p ℝ × (p → ℝ) ↦ ∑ j : p, q.1 i j * q.2 j
  fun_prop

/-- Continuity of the real matrix exponential `NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ`. -/
theorem continuous_exp_real {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ) := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) :=
    { __ := (inferInstance : Algebra ℚ (Matrix n n ℝ))
      norm_smul_le := fun q X ↦ by
        have hq : q • X = (q : ℝ) • X := by ext i j; simp [Rat.smul_def]
        rw [hq]; exact (norm_smul_le (q : ℝ) X).trans_eq (by rw [Rat.norm_cast_real]) }
  exact NormedSpace.exp_continuous

/-- If `u : ℝ → m → ℝ` is piecewise constant on `(a, b)` (`a ≤ b`), then `s ↦ B *ᵥ u s` is Bochner
interval integrable on `a..b`. -/
theorem intervalIntegrable_mulVec_of_isPiecewiseConstantOn {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) {u : ℝ → m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : Dynamics.IsPiecewiseConstantOn u a b) :
    IntervalIntegrable (fun s ↦ B *ᵥ u s) volume a b :=
  hu.intervalIntegrable hab fun v ↦ continuousOn_const (c := B *ᵥ v)

section PiecewiseConstantODE
open scoped Matrix.Norms.L2Operator
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma continuous_exp_smul_local (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_exp_real.comp (continuous_id.smul continuous_const)

/-- If `u : ℝ → m → ℝ` is piecewise constant on `(a, b)` (`a ≤ b`), then
`s ↦ exp ((T - s) • A) *ᵥ (B *ᵥ u s)` is Bochner interval integrable on `a..b` for any `T : ℝ`. -/
theorem intervalIntegrable_exp_smul_mulVec_of_isPiecewiseConstantOn (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (T : ℝ) {u : ℝ → m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : Dynamics.IsPiecewiseConstantOn u a b) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) volume a b :=
  hu.intervalIntegrable hab fun v ↦
    (continuous_mulVec.comp (((continuous_exp_smul_local A).comp
      (continuous_const.sub continuous_id)).prodMk (continuous_const (y := B *ᵥ v)))).continuousOn

/-- Under a piecewise-constant control `u` on `(a, b)` (`a ≤ b`), the Duhamel state trajectory is
continuous on `[a, b]`. -/
theorem continuousOn_linearVariationOfConstants_of_isPiecewiseConstantOn (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : n → ℝ) {u : ℝ → m → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : Dynamics.IsPiecewiseConstantOn u a b) :
    ContinuousOn (linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀) (Icc a b) :=
  continuousOn_linearVariationOfConstants A x₀ hab
    (intervalIntegrable_mulVec_of_isPiecewiseConstantOn B hab hu)

/-- **Pointwise ODE differentiability at locally constant control points.** -/
theorem hasDerivAt_linearVariationOfConstants_of_eventuallyEq_const (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : n → ℝ) {u : ℝ → m → ℝ} {a b t : ℝ}
    (hab : a ≤ b) (hu : Dynamics.IsPiecewiseConstantOn u a b)
    (ht : t ∈ Ioo a b) (hloc : u =ᶠ[nhds t] Function.const ℝ (u t)) :
    HasDerivAt (linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀)
      (A *ᵥ linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀ t + B *ᵥ u t) t := by
  set g : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)
  set g₀ : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u t)
  have hg_int : IntervalIntegrable g volume a b := by
    simpa [g, zero_sub] using
      intervalIntegrable_exp_smul_mulVec_of_isPiecewiseConstantOn A B 0 hab hu
  have hg_at : IntervalIntegrable g volume a t :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht))
  have hg₀_cont : Continuous g₀ := continuous_mulVec.comp
    (((continuous_exp_smul_local A).comp continuous_neg).prodMk (continuous_const (y := B *ᵥ u t)))
  have hg_eq : g =ᶠ[nhds t] g₀ := by
    filter_upwards [hloc] with s hs; dsimp only [g, g₀]; rw [hs]; rfl
  have hg_meas : StronglyMeasurableAtFilter g (nhds t) volume :=
    ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, (hg_int.1.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable⟩
  have hexp_sub : ∀ τ r : ℝ,
      NormedSpace.exp ((τ - r) • A) = NormedSpace.exp (τ • A) * NormedSpace.exp ((-r) • A) := by
    intro τ r; rw [sub_eq_add_neg, add_smul]
    exact Matrix.exp_add_of_commute (τ • A) ((-r) • A)
      (((Commute.refl A).smul_left τ).smul_right (-r))
  set H : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp ((-a) • A) *ᵥ x₀ + ∫ s in a..τ, g s
  have hH_deriv : HasDerivAt H (g t) t := by
    have hint_deriv := intervalIntegral.integral_hasDerivAt_right hg_at hg_meas
      (hg₀_cont.continuousAt.congr hg_eq.symm)
    simpa [H] using hint_deriv.const_add (NormedSpace.exp ((-a) • A) *ᵥ x₀)
  have hprod_deriv : HasDerivAt (fun τ ↦ NormedSpace.exp (τ • A) *ᵥ H τ)
      ((A * NormedSpace.exp (t • A)) *ᵥ H t + NormedSpace.exp (t • A) *ᵥ g t) t := by
    rw [hasDerivAt_pi]; intro i
    have hexp_ij : ∀ j : n, HasDerivAt (fun τ ↦ NormedSpace.exp (τ • A) i j)
        ((A * NormedSpace.exp (t • A)) i j) t :=
      fun j ↦ (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_exp_smul_const' A t)) i)) j
    have hH_j : ∀ j : n, HasDerivAt (fun τ ↦ H τ j) (g t j) t :=
      fun j ↦ (hasDerivAt_pi.mp hH_deriv) j
    refine (HasDerivAt.fun_sum fun j _ ↦ (hexp_ij j).mul (hH_j j)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have hev_eq : (fun τ ↦ NormedSpace.exp (τ • A) *ᵥ H τ) =ᶠ[nhds t]
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    have hg_aτ := hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hτ))
    have hcomm : (∫ s in a..τ, NormedSpace.exp (τ • A) *ᵥ g s) =
        NormedSpace.exp (τ • A) *ᵥ ∫ s in a..τ, g s :=
      (NormedSpace.exp (τ • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hg_aτ
    rw [linearVariationOfConstants_def, mulVec_add, mulVec_mulVec, ← hexp_sub τ a, ← hcomm]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
      simp only [g, mulVec_mulVec, hexp_sub τ s, Matrix.mul_assoc]
  have hHt_eq : NormedSpace.exp (t • A) *ᵥ H t =
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀ t := hev_eq.eq_of_nhds
  have hderiv_val : (A * NormedSpace.exp (t • A)) *ᵥ H t + NormedSpace.exp (t • A) *ᵥ g t =
      A *ᵥ linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀ t + B *ᵥ u t := by
    rw [show (A * NormedSpace.exp (t • A)) *ᵥ H t =
          A *ᵥ linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀ t by
          rw [← hHt_eq, mulVec_mulVec],
        show NormedSpace.exp (t • A) *ᵥ g t = B *ᵥ u t by
          dsimp only [g]; rw [mulVec_mulVec, mulVec_mulVec, ← hexp_sub t t, sub_self, zero_smul,
            NormedSpace.exp_zero, Matrix.one_mul]]
  exact (hprod_deriv.congr_deriv hderiv_val).congr_of_eventuallyEq hev_eq.symm

/-- **Piecewise-`C¹` ODE solution property off breakpoints.** -/
theorem hasDerivAt_linearVariationOfConstants_off_finset (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x₀ : n → ℝ) {u : ℝ → m → ℝ} {a b : ℝ} {P : Finset ℝ}
    (hab : a ≤ b) (hP : ∀ s ∈ Ioo a b \ (P : Set ℝ), u =ᶠ[nhds s] Function.const ℝ (u s)) :
    ∀ t ∈ Ioo a b \ (P : Set ℝ),
      HasDerivAt (linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀)
        (A *ᵥ linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀ t + B *ᵥ u t) t :=
  fun _ ht ↦ hasDerivAt_linearVariationOfConstants_of_eventuallyEq_const A B x₀ hab ⟨P, hP⟩
    ht.1 (hP _ ht)

/-- **Uniqueness of piecewise-differentiable linear ODE solutions off a finite breakpoint set.** -/
theorem eq_linearVariationOfConstants_of_hasDerivAt_off_finset {A : Matrix n n ℝ} {f : ℝ → n → ℝ}
    {x : ℝ → n → ℝ} {a b : ℝ} {F : Finset ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (A *ᵥ x t + f t) t) :
    ∀ t ∈ Icc a b, x t = linearVariationOfConstants A f a (x a) t := by
  refine eq_linearVariationOfConstants_of_integralEq hab hx hf fun t ht ↦ ?_
  have hft := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab]))
  have hAx : IntervalIntegrable (fun s ↦ A *ᵥ x s) volume a t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.1]
    exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
      (hx.mono (Icc_subset_Icc_right ht.2))
  have hx_at : ContinuousOn x (uIcc a t) := by
    rw [uIcc_of_le ht.1]; exact hx.mono (Icc_subset_Icc_right ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F) hx_at
    (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩) (hAx.add hft)
  rw [hftc, add_sub_cancel]

/-- Uniqueness specialization for piecewise-constant controls `u` with `x a = x₀`. -/
theorem eq_linearVariationOfConstants_mulVec_of_hasDerivAt_off_finset {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {x₀ : n → ℝ} {a b : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hu : Dynamics.IsPiecewiseConstantOn u a b)
    (hx₀ : x a = x₀) (hx : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) :
    ∀ t ∈ Icc a b, x t = linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a x₀ t :=
  hx₀ ▸ eq_linearVariationOfConstants_of_hasDerivAt_off_finset hab hx
    (intervalIntegrable_mulVec_of_isPiecewiseConstantOn B hab hu) hderiv

end PiecewiseConstantODE

section FiniteDimensionalControllability
open scoped Matrix.Norms.L2Operator
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The **horizon-`T` piecewise-constant reachable submodule** (`0 ≤ T`) from zero initial state. -/
noncomputable def piecewiseConstantReachableSubmodule (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {T : ℝ} (hT : 0 ≤ T) : Submodule ℝ (n → ℝ) where
  carrier := {y : n → ℝ | ∃ u : ℝ → m → ℝ,
    Dynamics.IsPiecewiseConstantOn u 0 T ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T = y}
  zero_mem' := ⟨0, Dynamics.isPiecewiseConstantOn_const 0 0 T, by
    simp [linearVariationOfConstants_def]⟩
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩; refine ⟨u₁ + u₂, hu₁.add hu₂, ?_⟩
    simp only [linearVariationOfConstants_def, mulVec_zero, zero_add, Pi.add_apply, mulVec_add]
    exact intervalIntegral.integral_add
      (intervalIntegrable_exp_smul_mulVec_of_isPiecewiseConstantOn A B T hT hu₁)
      (intervalIntegrable_exp_smul_mulVec_of_isPiecewiseConstantOn A B T hT hu₂)
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩; refine ⟨c • u, hu.const_smul c, ?_⟩
    simp only [linearVariationOfConstants_def, mulVec_zero, zero_add, Pi.smul_apply, mulVec_smul]
    exact intervalIntegral.integral_smul c _

@[simp, grind =] lemma mem_piecewiseConstantReachableSubmodule_iff {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {T : ℝ} (hT : 0 ≤ T) {y : n → ℝ} :
    y ∈ piecewiseConstantReachableSubmodule A B hT ↔
      ∃ u : ℝ → m → ℝ, Dynamics.IsPiecewiseConstantOn u 0 T ∧
        linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T = y := Iff.rfl

private lemma hasSum_exp_smul_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (τ : ℝ) (v : m → ℝ) :
    HasSum (fun k : ℕ ↦ (τ ^ k / (Nat.factorial k : ℝ)) • ((A ^ k * B) *ᵥ v))
      (NormedSpace.exp (τ • A) *ᵥ (B *ᵥ v)) := by
  have hexp : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (τ • A) ^ k)
      (NormedSpace.exp (τ • A)) := NormedSpace.exp_series_hasSum_exp' (τ • A)
  let L_lin : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun M ↦ M *ᵥ (B *ᵥ v), map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ _,
      map_smul' := fun c M ↦ smul_mulVec c M _ }
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := L_lin.toContinuousLinearMap
  refine (hexp.map L L.continuous).congr_fun fun k ↦ ?_
  have hL : (L ∘ fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (τ • A) ^ k) k =
      (((Nat.factorial k : ℝ)⁻¹) • (τ • A) ^ k) *ᵥ (B *ᵥ v) := rfl
  rw [hL, smul_pow, smul_smul, smul_mulVec, mulVec_mulVec, div_eq_inv_mul]

private lemma exp_smul_mulVec_mem_reachableSubmodule (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (τ : ℝ) (v : m → ℝ) : NormedSpace.exp (τ • A) *ᵥ (B *ᵥ v) ∈ reachableSubmodule A B :=
  (reachableSubmodule A B).isClosed_of_finiteDimensional.mem_of_tendsto
    (hasSum_exp_smul_mulVec A B τ v).tendsto_sum_nat (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (pow_mul_mulVec_mem_reachableSubmodule A B k v))

/-- Every zero-state piecewise-constant trajectory state at `T ≥ 0` lies in `reachableSubmodule`. -/
theorem linearVariationOfConstants_zero_init_mem_reachableSubmodule (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {T : ℝ} (hT : 0 ≤ T) {u : ℝ → m → ℝ}
    (hu : Dynamics.IsPiecewiseConstantOn u 0 T) :
    linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T ∈ reachableSubmodule A B := by
  rw [linearVariationOfConstants_def, mulVec_zero, zero_add,
    ← topologicalClosure_eq_self_of_finDim (reachableSubmodule A B)]
  exact integral_piecewiseConstant_mem_topologicalClosure hT hu
    (fun v ↦ (continuous_mulVec.comp (((continuous_exp_smul_local A).comp
      (continuous_const.sub continuous_id)).prodMk (continuous_const (y := B *ᵥ v)))).continuousOn)
    fun s v ↦ by
      rw [topologicalClosure_eq_self_of_finDim]
      exact exp_smul_mulVec_mem_reachableSubmodule A B (T - s) v

/-- Inclusion of `piecewiseConstantReachableSubmodule` inside `reachableSubmodule` for `T ≥ 0`. -/
theorem piecewiseConstantReachableSubmodule_le_reachableSubmodule (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {T : ℝ} (hT : 0 ≤ T) :
    piecewiseConstantReachableSubmodule A B hT ≤ reachableSubmodule A B := by
  rintro _ ⟨u, hu, rfl⟩; exact linearVariationOfConstants_zero_init_mem_reachableSubmodule A B hT hu

/-- **Equality of piecewise-constant and Kalman reachable submodules (`T > 0`).** -/
theorem piecewiseConstantReachableSubmodule_eq_reachableSubmodule (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {T : ℝ} (hT : 0 < T) :
    piecewiseConstantReachableSubmodule A B hT.le = reachableSubmodule A B := by
  let S := piecewiseConstantReachableSubmodule A B hT.le
  refine le_antisymm (piecewiseConstantReachableSubmodule_le_reachableSubmodule A B hT.le) ?_
  rw [reachableSubmodule_def]; refine iSup_le fun k ↦ ?_
  rintro _ ⟨v, rfl⟩; change (A ^ k * B) *ᵥ v ∈ S
  rw [← topologicalClosure_eq_self_of_finDim S, mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro φ hφ
  refine dual_apply_eq_zero_of_pulse_integrals_eq_zero hT
    (continuous_mulVec.comp ((continuous_exp_smul_local A).prodMk (continuous_const (y := B *ᵥ v))))
    (fun τ ↦ hasSum_exp_smul_mulVec A B τ v) φ (fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_) k
  refine hφ _ ⟨Dynamics.openIntervalPulse t₁ t₂ v,
    Dynamics.isPiecewiseConstantOn_openIntervalPulse t₁ t₂ v 0 T, ?_⟩
  rw [linearVariationOfConstants_def, mulVec_zero, zero_add]
  exact integral_openIntervalPulse_eq ht₁ ht₁₂ ht₂ v (fun _ ↦ by simp) fun w ↦
    continuous_mulVec.comp
      (((continuous_exp_smul_local A).comp (continuous_const.sub continuous_id)).prodMk
        (continuous_const (y := B *ᵥ w)))

/-- **Fixed-horizon exact piecewise-constant controllability equivalence (`T > 0`).** -/
theorem isControllable_iff_piecewiseConstant_steering_of_pos {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {T : ℝ} (hT : 0 < T) :
    IsControllable A B ↔
      ∀ x₀ x_F : n → ℝ, ∃ u : ℝ → m → ℝ,
        Dynamics.IsPiecewiseConstantOn u 0 T ∧
          linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x₀ T = x_F := by
  rw [isControllable_iff, ← piecewiseConstantReachableSubmodule_eq_reachableSubmodule A B hT,
    Submodule.eq_top_iff']
  refine ⟨fun h x₀ x_F ↦ ?_, fun h y ↦ let ⟨u, hu, hu_eq⟩ := h 0 y; ⟨u, hu, hu_eq⟩⟩
  obtain ⟨u, hu, hu_eq⟩ := h (x_F - NormedSpace.exp (T • A) *ᵥ x₀); refine ⟨u, hu, ?_⟩
  have hsplit : linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x₀ T =
      NormedSpace.exp (T • A) *ᵥ x₀ + linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T := by
    simp [linearVariationOfConstants_def]
  rw [hsplit, hu_eq, add_sub_cancel]

/-- **Existential-horizon exact piecewise-constant controllability equivalence.** -/
theorem isControllable_iff_exists_pos_piecewiseConstant_steering {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} :
    IsControllable A B ↔
      ∀ x₀ x_F : n → ℝ, ∃ T > 0, ∃ u : ℝ → m → ℝ,
        Dynamics.IsPiecewiseConstantOn u 0 T ∧
          linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x₀ T = x_F := by
  refine ⟨fun h x₀ x_F ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu, hu_eq⟩ :=
      (isControllable_iff_piecewiseConstant_steering_of_pos zero_lt_one).mp h x₀ x_F
    exact ⟨1, zero_lt_one, u, hu, hu_eq⟩
  · rw [isControllable_iff, Submodule.eq_top_iff']; intro y
    obtain ⟨T, hT, u, hu, hu_eq⟩ := h 0 y
    exact hu_eq ▸ linearVariationOfConstants_zero_init_mem_reachableSubmodule A B hT.le hu

/-- **Approximate (`ε`-neighborhood) piecewise-constant controllability equivalence.** -/
theorem isControllable_iff_approx_piecewiseConstant_steering {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} :
    IsControllable A B ↔
      ∀ ε : ℝ, 0 < ε → ∀ x₀ x_F : n → ℝ, ∃ T > 0, ∃ u : ℝ → m → ℝ,
        Dynamics.IsPiecewiseConstantOn u 0 T ∧
          ‖linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x₀ T - x_F‖ < ε := by
  refine ⟨fun h ε hε x₀ x_F ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨T, hT, u, hu, hu_eq⟩ :=
      isControllable_iff_exists_pos_piecewiseConstant_steering.mp h x₀ x_F
    exact ⟨T, hT, u, hu, by simp [hu_eq, hε]⟩
  · rw [isControllable_iff, Submodule.eq_top_iff']; intro y
    refine (reachableSubmodule A B).isClosed_of_finiteDimensional.closure_subset
      (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨T, hT, u, hu, hdist⟩ := h ε hε 0 y
    refine ⟨linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T,
      linearVariationOfConstants_zero_init_mem_reachableSubmodule A B hT.le hu, ?_⟩
    rwa [dist_comm, dist_eq_norm]

end FiniteDimensionalControllability

end Matrix

/-! ### 4. Uniform ensemble reachability and the Krylov density bridge -/

namespace Dynamics

section EnsembleDefinitions

/-- **Ensemble homogeneous flow** `β ↦ exp (t • A β) *ᵥ X₀ β` in `C(K, n → ℝ)`. -/
noncomputable def ensembleHomogeneousFlow {K n : Type*} [TopologicalSpace K] [Fintype n]
    [DecidableEq n] (A : C(K, Matrix n n ℝ)) (X₀ : C(K, n → ℝ)) (t : ℝ) : C(K, n → ℝ) :=
  ContinuousMap.mk (fun β ↦ NormedSpace.exp (t • A β) *ᵥ X₀ β)
    (Matrix.continuous_mulVec.comp ((Matrix.continuous_exp_real.comp
      ((continuous_const (y := t)).smul A.continuous)).prodMk X₀.continuous))

/-- Definitional unfolding of `Dynamics.ensembleHomogeneousFlow`. -/
theorem ensembleHomogeneousFlow_def {K n : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n]
    (A : C(K, Matrix n n ℝ)) (X₀ : C(K, n → ℝ)) (t : ℝ) :
    (ensembleHomogeneousFlow A X₀ t : K → n → ℝ) =
      fun β ↦ NormedSpace.exp (t • A β) *ᵥ X₀ β := rfl

@[simp, grind =] lemma ensembleHomogeneousFlow_apply {K n : Type*} [TopologicalSpace K] [Fintype n]
    [DecidableEq n] (A : C(K, Matrix n n ℝ)) (X₀ : C(K, n → ℝ)) (t : ℝ) (β : K) :
    ensembleHomogeneousFlow A X₀ t β = NormedSpace.exp (t • A β) *ᵥ X₀ β := rfl

/-- **Ensemble impulse-response kernel** `β ↦ exp (τ • A β) *ᵥ (B β *ᵥ v)` in `C(K, n → ℝ)`. -/
noncomputable def ensembleKernel {K n m : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    (τ : ℝ) (v : m → ℝ) : C(K, n → ℝ) :=
  ContinuousMap.mk (fun β ↦ NormedSpace.exp (τ • A β) *ᵥ (B β *ᵥ v))
    (Matrix.continuous_mulVec.comp ((Matrix.continuous_exp_real.comp
      ((continuous_const (y := τ)).smul A.continuous)).prodMk
      (Matrix.continuous_mulVec.comp (B.continuous.prodMk (continuous_const (y := v))))))

/-- Definitional unfolding of `Dynamics.ensembleKernel`. -/
theorem ensembleKernel_def {K n m : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) (τ : ℝ) (v : m → ℝ) :
    (ensembleKernel A B τ v : K → n → ℝ) =
      fun β ↦ NormedSpace.exp (τ • A β) *ᵥ (B β *ᵥ v) := rfl

@[simp, grind =] lemma ensembleKernel_apply {K n m : Type*} [TopologicalSpace K] [Fintype n]
    [DecidableEq n] [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    (τ : ℝ) (v : m → ℝ) (β : K) :
    ensembleKernel A B τ v β = NormedSpace.exp (τ • A β) *ᵥ (B β *ᵥ v) := rfl

/-- Continuity of `τ ↦ ensembleKernel A B τ v` into `C(K, n → ℝ)`. -/
theorem continuous_ensembleKernel {K n m : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) (v : m → ℝ) :
    Continuous fun τ : ℝ ↦ ensembleKernel A B τ v :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (Matrix.continuous_mulVec.comp
      ((Matrix.continuous_exp_real.comp (continuous_fst.smul (A.continuous.comp continuous_snd)))
        |>.prodMk (Matrix.continuous_mulVec.comp
          ((B.continuous.comp continuous_snd).prodMk (continuous_const (y := v))))))

/-- **Ensemble Krylov generator** `β ↦ ((A β) ^ k * B β) *ᵥ v` in `C(K, n → ℝ)`. -/
def ensembleKrylovGen {K n m : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n] [Fintype m]
    (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) (k : ℕ) (v : m → ℝ) : C(K, n → ℝ) :=
  ContinuousMap.mk (fun β ↦ ((A β) ^ k * B β) *ᵥ v)
    (Matrix.continuous_mulVec.comp
      ((Continuous.matrix_mul (A.continuous.pow k) B.continuous).prodMk
        (continuous_const (y := v))))

/-- Definitional unfolding of `Dynamics.ensembleKrylovGen`. -/
theorem ensembleKrylovGen_def {K n m : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) (k : ℕ) (v : m → ℝ) :
    (ensembleKrylovGen A B k v : K → n → ℝ) = fun β ↦ ((A β) ^ k * B β) *ᵥ v := rfl

@[simp, grind =] lemma ensembleKrylovGen_apply {K n m : Type*} [TopologicalSpace K] [Fintype n]
    [DecidableEq n] [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    (k : ℕ) (v : m → ℝ) (β : K) :
    ensembleKrylovGen A B k v β = ((A β) ^ k * B β) *ᵥ v := rfl

/-- **Ensemble Krylov/Kalman span** in `C(K, n → ℝ)` generated by all `ensembleKrylovGen A B k v`.
-/
def ensembleReachableSpan {K n m : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) : Submodule ℝ C(K, n → ℝ) :=
  Submodule.span ℝ {f : C(K, n → ℝ) | ∃ (k : ℕ) (v : m → ℝ), f = ensembleKrylovGen A B k v}

/-- Definitional unfolding of `Dynamics.ensembleReachableSpan`. -/
theorem ensembleReachableSpan_def {K n m : Type*} [TopologicalSpace K] [Fintype n] [DecidableEq n]
    [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) :
    ensembleReachableSpan A B =
      Submodule.span ℝ
        {f : C(K, n → ℝ) | ∃ (k : ℕ) (v : m → ℝ), f = ensembleKrylovGen A B k v} := rfl

/-- Every Krylov generator `ensembleKrylovGen A B k v` belongs to `ensembleReachableSpan A B`. -/
theorem ensembleKrylovGen_mem_ensembleReachableSpan {K n m : Type*} [TopologicalSpace K]
    [Fintype n] [DecidableEq n] [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    (k : ℕ) (v : m → ℝ) : ensembleKrylovGen A B k v ∈ ensembleReachableSpan A B :=
  Submodule.subset_span ⟨k, v, rfl⟩

/-- `ensembleReachableSpan A B` is invariant under pointwise left multiplication by `A`. -/
theorem mulVec_mem_ensembleReachableSpan {K n m : Type*} [TopologicalSpace K] [Fintype n]
    [DecidableEq n] [Fintype m] (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    {f : C(K, n → ℝ)} (hf : f ∈ ensembleReachableSpan A B) :
    ContinuousMap.mk (fun β ↦ A β *ᵥ f β)
      (Matrix.continuous_mulVec.comp (A.continuous.prodMk f.continuous)) ∈
      ensembleReachableSpan A B := by
  let L : C(K, n → ℝ) →ₗ[ℝ] C(K, n → ℝ) :=
    { toFun := fun g ↦ ContinuousMap.mk (fun β ↦ A β *ᵥ g β)
        (Matrix.continuous_mulVec.comp (A.continuous.prodMk g.continuous))
      map_add' := fun g₁ g₂ ↦ by ext β i; exact congrFun (Matrix.mulVec_add (A β) (g₁ β) (g₂ β)) i
      map_smul' := fun c g ↦ by ext β i; exact congrFun (Matrix.mulVec_smul (A β) c (g β)) i }
  change L f ∈ ensembleReachableSpan A B
  refine Submodule.span_induction (p := fun g _ ↦ L g ∈ ensembleReachableSpan A B)
    (fun _ hg ↦ ?_) (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c _ _ hg ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hg) hf
  rcases hg with ⟨k, v, rfl⟩
  have heq : L (ensembleKrylovGen A B k v) = ensembleKrylovGen A B (k + 1) v := by
    ext β i
    have hL : (L (ensembleKrylovGen A B k v)) β = A β *ᵥ ensembleKrylovGen A B k v β := rfl
    rw [hL, ensembleKrylovGen_apply, ensembleKrylovGen_apply, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← pow_succ']
  rw [heq]; exact ensembleKrylovGen_mem_ensembleReachableSpan A B (k + 1) v

/-- Equivalence between spanning over `v : m → ℝ` and over basis columns `Pi.single j 1`. -/
theorem ensembleReachableSpan_eq_span_single {K n m : Type*} [TopologicalSpace K] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) :
    ensembleReachableSpan A B =
      Submodule.span ℝ {f : C(K, n → ℝ) | ∃ (k : ℕ) (j : m),
        ∀ β : K, f β = ((A β) ^ k * B β) *ᵥ Pi.single j 1} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, v, rfl⟩
    have hv : ensembleKrylovGen A B k v =
        ∑ j : m, v j • ensembleKrylovGen A B k (Pi.single j 1) := by
      ext β i
      have h_vec : v = ∑ j : m, v j • Pi.single j (1 : ℝ) := by ext r; simp [Pi.single_apply]
      have hmul : ((A β) ^ k * B β) *ᵥ v =
          ∑ j : m, v j • (((A β) ^ k * B β) *ᵥ Pi.single j (1 : ℝ)) := by
        conv_lhs => rw [h_vec]
        rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
      simp [ensembleKrylovGen_apply, hmul]
    rw [hv]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j)
      (Submodule.subset_span ⟨k, j, fun β ↦ ensembleKrylovGen_apply A B k (Pi.single j 1) β⟩)
  · rintro f ⟨k, j, hf⟩
    have hfeq : f = ensembleKrylovGen A B k (Pi.single j 1) := by
      ext β i; rw [hf β, ensembleKrylovGen_apply]
    rw [hfeq]; exact ensembleKrylovGen_mem_ensembleReachableSpan A B k _

end EnsembleDefinitions

section CompactEnsemble
variable {K n m : Type*} [TopologicalSpace K] [CompactSpace K]
  [Fintype n] [DecidableEq n] [Fintype m]

/-- **Continuous-time linear ensemble trajectory** in the Banach space `C(K, n → ℝ)`. -/
noncomputable def ensembleTrajectory (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    (X₀ : C(K, n → ℝ)) (u : ℝ → m → ℝ) (t : ℝ) : C(K, n → ℝ) :=
  ensembleHomogeneousFlow A X₀ t + ∫ s in (0 : ℝ)..t, ensembleKernel A B (t - s) (u s)

/-- Definitional unfolding of `Dynamics.ensembleTrajectory`. -/
theorem ensembleTrajectory_def (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    (X₀ : C(K, n → ℝ)) (u : ℝ → m → ℝ) (t : ℝ) :
    ensembleTrajectory A B X₀ u t =
      ensembleHomogeneousFlow A X₀ t + ∫ s in (0 : ℝ)..t, ensembleKernel A B (t - s) (u s) := rfl

@[simp, grind =] lemma ensembleTrajectory_zero_time (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) (X₀ : C(K, n → ℝ)) (u : ℝ → m → ℝ) :
    ensembleTrajectory A B X₀ u 0 = X₀ := by ext β i; simp [ensembleTrajectory]

/-- Superposition splitting of `ensembleTrajectory` into unforced plus zero-state forced response.
-/
theorem ensembleTrajectory_eq_add_zero_init (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ))
    (X₀ : C(K, n → ℝ)) (u : ℝ → m → ℝ) (t : ℝ) :
    ensembleTrajectory A B X₀ u t =
      ensembleTrajectory A B X₀ 0 t + ensembleTrajectory A B 0 u t := by
  have h0k : ∀ s : ℝ, ensembleKernel A B (t - s) 0 = 0 := fun _ ↦ by ext β i; simp
  have h0f : ensembleHomogeneousFlow A 0 t = 0 := by ext β i; simp
  simp [ensembleTrajectory, h0k, h0f]

/-- **Normal / uniform convergence of the matrix-exponential Krylov power series** in `C(K, n → ℝ)`.
-/
theorem hasSum_ensembleKrylovGen_eq_ensembleKernel (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) (τ : ℝ) (v : m → ℝ) :
    HasSum (fun k : ℕ ↦ (τ ^ k / (Nat.factorial k : ℝ)) • ensembleKrylovGen A B k v)
      (ensembleKernel A B τ v) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨C_A, hC_A⟩ := isCompact_univ.exists_bound_of_continuousOn A.continuous.continuousOn
  let M_A : ℝ := max C_A 0
  let Bv : C(K, n → ℝ) := ensembleKrylovGen A B 0 v
  let term : ℕ → C(K, n → ℝ) :=
    fun k ↦ (τ ^ k / (Nat.factorial k : ℝ)) • ensembleKrylovGen A B k v
  have hdom : ∀ k : ℕ, ‖term k‖ ≤ ‖Bv‖ * ((|τ| * M_A) ^ k / (Nat.factorial k : ℝ)) := fun k ↦ by
    have hbound_nn : 0 ≤ ‖Bv‖ * ((|τ| * M_A) ^ k / (Nat.factorial k : ℝ)) :=
      mul_nonneg (norm_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _)
        (le_max_right _ _)) k) (Nat.cast_nonneg _))
    rw [ContinuousMap.norm_le _ hbound_nn]; intro β
    open scoped Matrix.Norms.Operator in
    have hAβ : ‖A β‖ ≤ M_A := (hC_A β (mem_univ β)).trans (le_max_left _ _)
    have hBvβ : ‖B β *ᵥ v‖ ≤ ‖Bv‖ := by
      simpa [Bv, ensembleKrylovGen_apply] using Bv.norm_coe_le_norm β
    simp only [term, FunLike.coe_smul, Pi.smul_apply, ensembleKrylovGen_apply,
      norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, ← Matrix.mulVec_mulVec]
    rcases isEmpty_or_nonempty n with hn | hn
    · rw [Subsingleton.elim ((A β) ^ k *ᵥ (B β *ᵥ v)) 0, norm_zero, mul_zero]; exact hbound_nn
    · open scoped Matrix.Norms.Operator in
      have hop := (Matrix.linfty_opNorm_mulVec ((A β) ^ k) (B β *ᵥ v)).trans
        ((mul_le_mul (norm_pow_le (A β) k) hBvβ (norm_nonneg _) (pow_nonneg (norm_nonneg _) k))
          |>.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hAβ k)
            (norm_nonneg _)))
      exact (mul_le_mul_of_nonneg_left hop (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have hsum_term : Summable term :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|τ| * M_A)).mul_left ‖Bv‖) hdom
  have heq : (∑' k : ℕ, term k) = ensembleKernel A B τ v := by
    ext β i; let evβ : C(K, n → ℝ) →L[ℝ] (n → ℝ) := ContinuousMap.evalCLM ℝ β
    have hmap := (hsum_term.hasSum.map evβ evβ.continuous).congr_fun
      (g := fun k ↦ (τ ^ k / (Nat.factorial k : ℝ)) • (((A β) ^ k * B β) *ᵥ v))
      fun k ↦ by simp [evβ, term]
    exact congrFun (hmap.unique (Matrix.hasSum_exp_smul_mulVec (A β) (B β) τ v)) i
  rw [← heq]; exact hsum_term.hasSum

/-- Every impulse-response state `ensembleKernel A B τ v` lies in
`(ensembleReachableSpan A B).topologicalClosure`. -/
theorem ensembleKernel_mem_topologicalClosure_ensembleReachableSpan (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) (τ : ℝ) (v : m → ℝ) :
    ensembleKernel A B τ v ∈ (ensembleReachableSpan A B).topologicalClosure :=
  (ensembleReachableSpan A B).isClosed_topologicalClosure.mem_of_tendsto
    (hasSum_ensembleKrylovGen_eq_ensembleKernel A B τ v).tendsto_sum_nat
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      ((ensembleReachableSpan A B).le_topologicalClosure
        (ensembleKrylovGen_mem_ensembleReachableSpan A B k v)))

/-- Whenever `u` is interval integrable on `0..t`, `s ↦ ensembleKernel A B (t - s) (u s)` is
interval integrable on `0..t` in `C(K, n → ℝ)`. -/
theorem intervalIntegrable_ensembleKernel_of_intervalIntegrable (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) {u : ℝ → m → ℝ} {t : ℝ} (hu : IntervalIntegrable u volume 0 t) :
    IntervalIntegrable (fun s ↦ ensembleKernel A B (t - s) (u s)) volume 0 t := by
  classical
  have hdecomp : (fun s ↦ ensembleKernel A B (t - s) (u s)) =
      ∑ j : m, fun s ↦ u s j • ensembleKernel A B (t - s) (Pi.single j 1) := by
    ext s β i
    have hu_eq : u s = ∑ j : m, u s j • Pi.single j (1 : ℝ) := by ext r; simp [Pi.single_apply]
    have hmul : B β *ᵥ u s = ∑ j : m, u s j • (B β *ᵥ Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hu_eq]
      rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
    simp [ensembleKernel_apply, hmul, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hdecomp]; refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let proj_j : (m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  have huj : IntervalIntegrable (fun s ↦ u s j) volume 0 t :=
    ⟨proj_j.integrable_comp hu.1, proj_j.integrable_comp hu.2⟩
  exact IntervalIntegrable.smul_continuousOn huj
    (((continuous_ensembleKernel A B (Pi.single j 1)).comp
      (continuous_const.sub continuous_id)).continuousOn)

/-- **Pointwise parameter evaluation of `ensembleTrajectory`** for interval-integrable `u`. -/
theorem ensembleTrajectory_apply_of_intervalIntegrable (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) (X₀ : C(K, n → ℝ)) {u : ℝ → m → ℝ} {t : ℝ}
    (hu : IntervalIntegrable u volume 0 t) (β : K) :
    ensembleTrajectory A B X₀ u t β =
      Matrix.linearVariationOfConstants (A β) (fun s ↦ B β *ᵥ u s) 0 (X₀ β) t := by
  let evβ : C(K, n → ℝ) →L[ℝ] (n → ℝ) := ContinuousMap.evalCLM ℝ β
  have hint := intervalIntegrable_ensembleKernel_of_intervalIntegrable A B hu
  simp only [ensembleTrajectory_def, add_apply, ensembleHomogeneousFlow_apply,
    Matrix.linearVariationOfConstants_def, sub_zero]
  exact congrArg (NormedSpace.exp (t • A β) *ᵥ X₀ β + ·) (evβ.intervalIntegral_comp_comm hint).symm

/-- **Pointwise parameter evaluation of `ensembleTrajectory`** for piecewise-constant `u` (`0 ≤ t`).
-/
theorem ensembleTrajectory_apply_of_isPiecewiseConstantOn (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) (X₀ : C(K, n → ℝ)) {u : ℝ → m → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : IsPiecewiseConstantOn u 0 t) (β : K) :
    ensembleTrajectory A B X₀ u t β =
      Matrix.linearVariationOfConstants (A β) (fun s ↦ B β *ᵥ u s) 0 (X₀ β) t :=
  ensembleTrajectory_apply_of_intervalIntegrable A B X₀
    (hu.intervalIntegrable ht (F := fun _ v ↦ v) fun v ↦ continuousOn_const (c := v)) β

/-- **Horizon-`T` zero-state piecewise-constant ensemble reachable submodule** (`0 ≤ T`). -/
noncomputable def ensemblePiecewiseReachableSubmodule (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) {T : ℝ} (hT : 0 ≤ T) : Submodule ℝ C(K, n → ℝ) where
  carrier := {Y : C(K, n → ℝ) | ∃ u : ℝ → m → ℝ,
    IsPiecewiseConstantOn u 0 T ∧ ensembleTrajectory A B 0 u T = Y}
  zero_mem' := ⟨0, isPiecewiseConstantOn_const 0 0 T, by
    have h0k : ∀ s : ℝ, ensembleKernel A B (T - s) 0 = 0 := fun _ ↦ by ext β i; simp
    have h0f : ensembleHomogeneousFlow A 0 T = 0 := by ext β i; simp
    simp [ensembleTrajectory_def, h0k, h0f]⟩
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩; refine ⟨u₁ + u₂, hu₁.add hu₂, ?_⟩
    have h0f : ensembleHomogeneousFlow A 0 T = 0 := by ext β i; simp
    have hadd : ∀ s : ℝ, ensembleKernel A B (T - s) (u₁ s + u₂ s) =
        ensembleKernel A B (T - s) (u₁ s) + ensembleKernel A B (T - s) (u₂ s) := fun _ ↦ by
      ext β i; simp [ensembleKernel_apply, Matrix.mulVec_add]
    simp only [ensembleTrajectory_def, h0f, zero_add, Pi.add_apply, hadd]
    exact intervalIntegral.integral_add
      (intervalIntegrable_ensembleKernel_of_intervalIntegrable A B
        (hu₁.intervalIntegrable hT (F := fun _ v ↦ v) fun v ↦ continuousOn_const (c := v)))
      (intervalIntegrable_ensembleKernel_of_intervalIntegrable A B
        (hu₂.intervalIntegrable hT (F := fun _ v ↦ v) fun v ↦ continuousOn_const (c := v)))
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩; refine ⟨c • u, hu.const_smul c, ?_⟩
    have h0f : ensembleHomogeneousFlow A 0 T = 0 := by ext β i; simp
    have hsm : ∀ s : ℝ, ensembleKernel A B (T - s) (c • u s) =
        c • ensembleKernel A B (T - s) (u s) := fun _ ↦ by
      ext β i; simp [ensembleKernel_apply, Matrix.mulVec_smul]
    simp only [ensembleTrajectory_def, h0f, zero_add, Pi.smul_apply, hsm]
    exact intervalIntegral.integral_smul c _

@[simp, grind =] lemma mem_ensemblePiecewiseReachableSubmodule_iff {A : C(K, Matrix n n ℝ)}
    {B : C(K, Matrix n m ℝ)} {T : ℝ} (hT : 0 ≤ T) {Y : C(K, n → ℝ)} :
    Y ∈ ensemblePiecewiseReachableSubmodule A B hT ↔
      ∃ u : ℝ → m → ℝ, IsPiecewiseConstantOn u 0 T ∧ ensembleTrajectory A B 0 u T = Y := Iff.rfl

/-- Inclusion of `ensemblePiecewiseReachableSubmodule` inside the topological closure of
`ensembleReachableSpan`. -/
theorem ensemblePiecewiseReachableSubmodule_le_topologicalClosure (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    ensemblePiecewiseReachableSubmodule A B hT ≤
      (ensembleReachableSpan A B).topologicalClosure := by
  rintro _ ⟨u, hu, rfl⟩
  have h0f : ensembleHomogeneousFlow A 0 T = 0 := by ext β i; simp
  rw [ensembleTrajectory_def, h0f, zero_add]
  exact integral_piecewiseConstant_mem_topologicalClosure hT hu
    (fun v ↦ ((continuous_ensembleKernel A B v).comp
      (continuous_const.sub continuous_id)).continuousOn)
    fun s v ↦ ensembleKernel_mem_topologicalClosure_ensembleReachableSpan A B (T - s) v

/-- **Hahn–Banach closure identity (`T > 0`).** -/
theorem topologicalClosure_ensemblePiecewiseReachableSubmodule_eq (A : C(K, Matrix n n ℝ))
    (B : C(K, Matrix n m ℝ)) {T : ℝ} (hT : 0 < T) :
    (ensemblePiecewiseReachableSubmodule A B hT.le).topologicalClosure =
      (ensembleReachableSpan A B).topologicalClosure := by
  let S := ensemblePiecewiseReachableSubmodule A B hT.le
  refine le_antisymm
    ((ensembleReachableSpan A B).isClosed_topologicalClosure.closure_subset_iff.mpr
      (ensemblePiecewiseReachableSubmodule_le_topologicalClosure A B hT.le))
    (S.isClosed_topologicalClosure.closure_subset_iff.mpr (Submodule.span_le.mpr ?_))
  rintro _ ⟨k, v, rfl⟩
  rw [SetLike.mem_coe, mem_topologicalClosure_iff_forall_dual_eq_zero]; intro φ hφ
  refine dual_apply_eq_zero_of_pulse_integrals_eq_zero hT (continuous_ensembleKernel A B v)
    (fun τ ↦ hasSum_ensembleKrylovGen_eq_ensembleKernel A B τ v) φ (fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_) k
  refine hφ _ ⟨openIntervalPulse t₁ t₂ v, isPiecewiseConstantOn_openIntervalPulse t₁ t₂ v 0 T, ?_⟩
  have h0f : ensembleHomogeneousFlow A 0 T = 0 := by ext β i; simp
  rw [ensembleTrajectory_def, h0f, zero_add]
  exact integral_openIntervalPulse_eq ht₁ ht₁₂ ht₂ v (fun _ ↦ by ext β i; simp) fun w ↦
    (continuous_ensembleKernel A B w).comp (continuous_const.sub continuous_id)

/-- **Uniform ensemble controllability** on `C(K, n → ℝ)` under shared piecewise-constant controls.
-/
def IsUniformlyEnsembleControllable (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X₀ X_F : C(K, n → ℝ),
    ∃ T > 0, ∃ u : ℝ → m → ℝ,
      IsPiecewiseConstantOn u 0 T ∧ ‖ensembleTrajectory A B X₀ u T - X_F‖ < ε

/-- Definitional unfolding of `Dynamics.IsUniformlyEnsembleControllable`. -/
theorem isUniformlyEnsembleControllable_def (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) :
    IsUniformlyEnsembleControllable A B =
      (∀ ε : ℝ, 0 < ε → ∀ X₀ X_F : C(K, n → ℝ),
        ∃ T > 0, ∃ u : ℝ → m → ℝ,
          IsPiecewiseConstantOn u 0 T ∧ ‖ensembleTrajectory A B X₀ u T - X_F‖ < ε) := rfl

@[simp, grind =] lemma isUniformlyEnsembleControllable_iff {A : C(K, Matrix n n ℝ)}
    {B : C(K, Matrix n m ℝ)} :
    IsUniformlyEnsembleControllable A B ↔
      ∀ ε : ℝ, 0 < ε → ∀ X₀ X_F : C(K, n → ℝ),
        ∃ T > 0, ∃ u : ℝ → m → ℝ,
          IsPiecewiseConstantOn u 0 T ∧ ‖ensembleTrajectory A B X₀ u T - X_F‖ < ε := Iff.rfl

private lemma exists_piecewiseConstant_of_topologicalClosure_eq_top
    {A : C(K, Matrix n n ℝ)} {B : C(K, Matrix n m ℝ)}
    (htop : (ensembleReachableSpan A B).topologicalClosure = ⊤)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (X₀ X_F : C(K, n → ℝ)) :
    ∃ u : ℝ → m → ℝ,
      IsPiecewiseConstantOn u 0 T ∧ ‖ensembleTrajectory A B X₀ u T - X_F‖ < ε := by
  have hS_top : (ensemblePiecewiseReachableSubmodule A B hT.le).topologicalClosure = ⊤ :=
    (topologicalClosure_ensemblePiecewiseReachableSubmodule_eq A B hT).trans htop
  let Z : C(K, n → ℝ) := X_F - ensembleTrajectory A B X₀ 0 T
  have hZ_mem : Z ∈ closure (ensemblePiecewiseReachableSubmodule A B hT.le : Set C(K, n → ℝ)) := by
    change Z ∈ (ensemblePiecewiseReachableSubmodule A B hT.le).topologicalClosure
    rw [hS_top]; trivial
  obtain ⟨_, ⟨u, hu, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hZ_mem ε hε
  refine ⟨u, hu, ?_⟩; rw [dist_comm, dist_eq_norm] at hdist
  have heq : ensembleTrajectory A B X₀ u T - X_F = ensembleTrajectory A B 0 u T - Z := by
    rw [ensembleTrajectory_eq_add_zero_init]; dsimp only [Z]; abel
  rwa [heq]

/-- **Fundamental Ensemble Krylov Density Bridge Theorem (`topologicalClosure` form).** -/
theorem isUniformlyEnsembleControllable_iff_topologicalClosure_eq_top
    {A : C(K, Matrix n n ℝ)} {B : C(K, Matrix n m ℝ)} :
    IsUniformlyEnsembleControllable A B ↔
      (ensembleReachableSpan A B).topologicalClosure = ⊤ := by
  refine ⟨fun hctrl ↦ ?_, fun htop ε hε X₀ X_F ↦ ?_⟩
  · rw [Submodule.eq_top_iff']; intro X_F
    refine (ensembleReachableSpan A B).isClosed_topologicalClosure.closure_subset
      (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨T, hT, u, hu, hdist⟩ := hctrl ε hε 0 X_F
    refine ⟨ensembleTrajectory A B 0 u T,
      ensemblePiecewiseReachableSubmodule_le_topologicalClosure A B hT.le ⟨u, hu, rfl⟩, ?_⟩
    rwa [dist_comm, dist_eq_norm]
  · obtain ⟨u, hu, hdist⟩ :=
      exists_piecewiseConstant_of_topologicalClosure_eq_top htop zero_lt_one hε X₀ X_F
    exact ⟨1, zero_lt_one, u, hu, hdist⟩

/-- **Fundamental Ensemble Krylov Density Bridge Theorem (`Dense` form).** -/
theorem isUniformlyEnsembleControllable_iff_dense_ensembleReachableSpan
    {A : C(K, Matrix n n ℝ)} {B : C(K, Matrix n m ℝ)} :
    IsUniformlyEnsembleControllable A B ↔
      Dense (ensembleReachableSpan A B : Set C(K, n → ℝ)) := by
  rw [isUniformlyEnsembleControllable_iff_topologicalClosure_eq_top, dense_iff_closure_eq,
    Submodule.eq_top_iff', Set.eq_univ_iff_forall]
  rfl

/-- **Fixed-horizon uniform ensemble controllability equivalence (`T > 0`).** -/
theorem isUniformlyEnsembleControllable_iff_forall_of_pos
    {A : C(K, Matrix n n ℝ)} {B : C(K, Matrix n m ℝ)} {T : ℝ} (hT : 0 < T) :
    IsUniformlyEnsembleControllable A B ↔
      ∀ ε : ℝ, 0 < ε → ∀ X₀ X_F : C(K, n → ℝ),
        ∃ u : ℝ → m → ℝ,
          IsPiecewiseConstantOn u 0 T ∧ ‖ensembleTrajectory A B X₀ u T - X_F‖ < ε :=
  ⟨fun hctrl _ hε X₀ X_F ↦ exists_piecewiseConstant_of_topologicalClosure_eq_top
      (isUniformlyEnsembleControllable_iff_topologicalClosure_eq_top.mp hctrl) hT hε X₀ X_F,
   fun h ε hε X₀ X_F ↦ let ⟨u, hu, hdist⟩ := h ε hε X₀ X_F; ⟨T, hT, u, hu, hdist⟩⟩

/-- **Norm-invariance of uniform ensemble controllability** under any linear isomorphism
`e : (n → ℝ) ≃ₗ[ℝ] E` onto a normed space `E`. -/
theorem isUniformlyEnsembleControllable_iff_linearEquiv_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (n → ℝ) ≃ₗ[ℝ] E)
    {A : C(K, Matrix n n ℝ)} {B : C(K, Matrix n m ℝ)} :
    IsUniformlyEnsembleControllable A B ↔
      ∀ ε : ℝ, 0 < ε → ∀ X₀ X_F : C(K, n → ℝ),
        ∃ T > 0, ∃ u : ℝ → m → ℝ,
          IsPiecewiseConstantOn u 0 T ∧
            ‖ContinuousMap.comp (ContinuousMap.mk e e.toLinearMap.continuous_of_finiteDimensional)
              (ensembleTrajectory A B X₀ u T) -
              ContinuousMap.comp (ContinuousMap.mk e e.toLinearMap.continuous_of_finiteDimensional)
              X_F‖ < ε := by
  have _ : FiniteDimensional ℝ E := Module.Finite.equiv e
  let eCLM : (n → ℝ) →L[ℝ] E := e.toLinearMap.toContinuousLinearMap
  let eSymmCLM : E →L[ℝ] (n → ℝ) := e.symm.toLinearMap.toContinuousLinearMap
  let ce : C(n → ℝ, E) := ContinuousMap.mk e e.toLinearMap.continuous_of_finiteDimensional
  refine ⟨fun hctrl ε hε X₀ X_F ↦ ?_, fun hctrl ε hε X₀ X_F ↦ ?_⟩
  · obtain ⟨T, hT, u, hu, hdist⟩ := hctrl (ε / (‖eCLM‖ + 1)) (div_pos hε (by positivity)) X₀ X_F
    let D : C(K, n → ℝ) := ensembleTrajectory A B X₀ u T - X_F
    have hle : ‖ContinuousMap.comp ce (ensembleTrajectory A B X₀ u T) -
        ContinuousMap.comp ce X_F‖ ≤ (‖eCLM‖ + 1) * ‖D‖ := by
      rw [ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg _))]; intro β
      rw [show (ContinuousMap.comp ce (ensembleTrajectory A B X₀ u T) -
          ContinuousMap.comp ce X_F) β = eCLM (D β) from
        (map_sub e (ensembleTrajectory A B X₀ u T β) (X_F β)).symm]
      exact (eCLM.le_opNorm (D β)).trans (mul_le_mul (by linarith)
        (D.norm_coe_le_norm β) (norm_nonneg _) (by positivity))
    exact ⟨T, hT, u, hu, hle.trans_lt ((mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity)))⟩
  · obtain ⟨T, hT, u, hu, hdist⟩ :=
      hctrl (ε / (‖eSymmCLM‖ + 1)) (div_pos hε (by positivity)) X₀ X_F
    let DE : C(K, E) := ContinuousMap.comp ce (ensembleTrajectory A B X₀ u T) -
      ContinuousMap.comp ce X_F
    have hle : ‖ensembleTrajectory A B X₀ u T - X_F‖ ≤ (‖eSymmCLM‖ + 1) * ‖DE‖ := by
      rw [ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg _))]; intro β
      have hβ : (ensembleTrajectory A B X₀ u T - X_F) β = eSymmCLM (DE β) := by
        change ensembleTrajectory A B X₀ u T β - X_F β =
          e.symm (e (ensembleTrajectory A B X₀ u T β) - e (X_F β))
        rw [map_sub, e.symm_apply_apply, e.symm_apply_apply]
      rw [hβ]; exact (eSymmCLM.le_opNorm (DE β)).trans (mul_le_mul (by linarith)
        (DE.norm_coe_le_norm β) (norm_nonneg _) (by positivity))
    exact ⟨T, hT, u, hu, hle.trans_lt ((mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity)))⟩

/-- **Pointwise Kalman controllability necessity.** -/
theorem IsUniformlyEnsembleControllable.isControllable_apply
    {A : C(K, Matrix n n ℝ)} {B : C(K, Matrix n m ℝ)}
    (hctrl : IsUniformlyEnsembleControllable A B) (β : K) :
    Matrix.IsControllable (A β) (B β) := by
  rw [Matrix.isControllable_iff_approx_piecewiseConstant_steering]; intro ε hε x₀ x_F
  obtain ⟨T, hT, u, hu, hdist⟩ :=
    hctrl ε hε (ContinuousMap.const K x₀) (ContinuousMap.const K x_F)
  have hle := (ensembleTrajectory A B (ContinuousMap.const K x₀) u T -
    ContinuousMap.const K x_F).norm_coe_le_norm β
  rw [sub_apply,
    ensembleTrajectory_apply_of_isPiecewiseConstantOn A B _ hT.le hu β,
    ContinuousMap.const_apply, ContinuousMap.const_apply] at hle
  exact ⟨T, hT, u, hu, hle.trans_lt hdist⟩

end CompactEnsemble

section SubensembleMatrices

/-- **Block-diagonal finite-subensemble drift matrix** $\mathcal{D}_A(\iota)$. -/
def ensembleBlockDiagDrift {K F n : Type*} [TopologicalSpace K] [DecidableEq F]
    (A : C(K, Matrix n n ℝ)) (ι : F → K) : Matrix (F × n) (F × n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then A (ι p.1) p.2 q.2 else 0

/-- Definitional unfolding of `Dynamics.ensembleBlockDiagDrift`. -/
theorem ensembleBlockDiagDrift_def {K F n : Type*} [TopologicalSpace K] [DecidableEq F]
    (A : C(K, Matrix n n ℝ)) (ι : F → K) :
    ensembleBlockDiagDrift A ι =
      Matrix.of fun p q ↦ if p.1 = q.1 then A (ι p.1) p.2 q.2 else 0 := rfl

@[simp, grind =] lemma ensembleBlockDiagDrift_apply {K F n : Type*} [TopologicalSpace K]
    [DecidableEq F] (A : C(K, Matrix n n ℝ)) (ι : F → K) (p q : F × n) :
    ensembleBlockDiagDrift A ι p q = if p.1 = q.1 then A (ι p.1) p.2 q.2 else 0 := rfl

/-- **Vertically stacked finite-subensemble input matrix** $\mathcal{V}_B(\iota)$. -/
def ensembleStackedInput {K F n m : Type*} [TopologicalSpace K] (B : C(K, Matrix n m ℝ))
    (ι : F → K) : Matrix (F × n) m ℝ := Matrix.of fun p j ↦ B (ι p.1) p.2 j

/-- Definitional unfolding of `Dynamics.ensembleStackedInput`. -/
theorem ensembleStackedInput_def {K F n m : Type*} [TopologicalSpace K] (B : C(K, Matrix n m ℝ))
    (ι : F → K) : ensembleStackedInput B ι = Matrix.of fun p j ↦ B (ι p.1) p.2 j := rfl

@[simp, grind =] lemma ensembleStackedInput_apply {K F n m : Type*} [TopologicalSpace K]
    (B : C(K, Matrix n m ℝ)) (ι : F → K) (p : F × n) (j : m) :
    ensembleStackedInput B ι p j = B (ι p.1) p.2 j := rfl

private lemma pow_ensembleBlockDiagDrift_mul_stackedInput_mulVec {K F n m : Type*}
    [TopologicalSpace K] [Fintype F] [DecidableEq F] [Fintype n] [DecidableEq n] [Fintype m]
    (A : C(K, Matrix n n ℝ)) (B : C(K, Matrix n m ℝ)) (ι : F → K)
    (k : ℕ) (v : m → ℝ) (p : F × n) :
    (((ensembleBlockDiagDrift A ι) ^ k * ensembleStackedInput B ι) *ᵥ v) p =
      (((A (ι p.1)) ^ k * B (ι p.1)) *ᵥ v) p.2 := by
  induction k generalizing p with
  | zero => simp [Matrix.mulVec, dotProduct]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    change ∑ q : F × n, ensembleBlockDiagDrift A ι p q *
      (((ensembleBlockDiagDrift A ι) ^ k * ensembleStackedInput B ι) *ᵥ v) q = _
    rw [Fintype.sum_prod_type]; simp only [ensembleBlockDiagDrift_apply, ih]
    rw [Finset.sum_eq_single p.1
      (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm])
      (fun h ↦ (h (Finset.mem_univ p.1)).elim)]
    simp only [↓reduceIte, pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; rfl

end SubensembleMatrices

section SubensembleControllability
variable {K F n m : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [Fintype F] [DecidableEq F] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Finite-subensemble Kalman controllability necessity on compact Hausdorff spaces.** -/
theorem IsUniformlyEnsembleControllable.isControllable_subensemble
    {A : C(K, Matrix n n ℝ)} {B : C(K, Matrix n m ℝ)}
    (hctrl : IsUniformlyEnsembleControllable A B) {ι : F → K} (hι : Function.Injective ι) :
    Matrix.IsControllable (ensembleBlockDiagDrift A ι) (ensembleStackedInput B ι) := by
  classical
  let evLin : C(K, n → ℝ) →ₗ[ℝ] (F × n → ℝ) :=
    { toFun := fun f p ↦ f (ι p.1) p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_cont : Continuous evLin :=
    continuous_pi fun p ↦ (continuous_apply p.2).comp (ContinuousMap.evalCLM ℝ (ι p.1)).continuous
  have hev_surj : Function.Surjective evLin := fun y ↦ by
    let S : Set K := Set.range ι
    have hS_fin : S.Finite := Set.finite_range ι
    have _ : DiscreteTopology S := hS_fin.to_subtype.instDiscreteTopology
    let yS : C(S, n → ℝ) :=
        ⟨fun x i ↦ y (Classical.choose x.property, i), continuous_of_discreteTopology⟩
    obtain ⟨g, hg⟩ := yS.exists_restrict_eq hS_fin.isClosed
    refine ⟨g, funext fun p ↦ ?_⟩
    have hpS : ι p.1 ∈ S := ⟨p.1, rfl⟩
    have hg_eq : g (ι p.1) = yS ⟨ι p.1, hpS⟩ := congrArg (fun f : C(S, n → ℝ) ↦ f ⟨ι p.1, hpS⟩) hg
    have hr_eq : Classical.choose hpS = p.1 := hι (Classical.choose_spec hpS)
    change g (ι p.1) p.2 = y p; rw [hg_eq]; simp [yS, hr_eq]
  have hdense_img := hev_surj.denseRange.dense_image hev_cont
    (isUniformlyEnsembleControllable_iff_dense_ensembleReachableSpan.mp hctrl)
  let R := Matrix.reachableSubmodule (ensembleBlockDiagDrift A ι) (ensembleStackedInput B ι)
  have himg_sub :
      evLin '' (ensembleReachableSpan A B : Set C(K, n → ℝ)) ⊆ (R : Set (F × n → ℝ)) := by
    rintro _ ⟨f, hf, rfl⟩; change evLin f ∈ R
    refine Submodule.span_induction (p := fun g _ ↦ evLin g ∈ R) (fun _ hg ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun c _ _ hg ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hg) hf
    rcases hg with ⟨k, v, rfl⟩
    have heq : evLin (ensembleKrylovGen A B k v) =
        ((ensembleBlockDiagDrift A ι) ^ k * ensembleStackedInput B ι) *ᵥ v := by
      ext p; simp only [evLin, LinearMap.coe_mk, AddHom.coe_mk, ensembleKrylovGen_apply]
      exact (pow_ensembleBlockDiagDrift_mul_stackedInput_mulVec A B ι k v p).symm
    rw [heq]; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k v
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro y
  exact R.isClosed_of_finiteDimensional.closure_subset ((hdense_img.mono himg_sub) y)

end SubensembleControllability

section UnitIntervalWitnesses

/-- **Concrete controllable vs. uncontrollable linear ensembles on `Icc (0 : ℝ) 1`.**
`dx/dt = β x + u` is uniformly ensemble controllable, whereas `dx/dt = x + u` is pointwise Kalman
controllable at every `β ∈ [0, 1]` yet fails uniform ensemble controllability. -/
theorem exists_uniformlyEnsembleControllable_and_not_unitInterval :
    (∃ (A : C(Icc (0 : ℝ) 1, Matrix (Fin 1) (Fin 1) ℝ))
       (B : C(Icc (0 : ℝ) 1, Matrix (Fin 1) (Fin 1) ℝ)),
      IsUniformlyEnsembleControllable A B) ∧
    (∃ (A : C(Icc (0 : ℝ) 1, Matrix (Fin 1) (Fin 1) ℝ))
       (B : C(Icc (0 : ℝ) 1, Matrix (Fin 1) (Fin 1) ℝ)),
      (∀ β : Icc (0 : ℝ) 1, Matrix.IsControllable (A β) (B β)) ∧
        ¬ IsUniformlyEnsembleControllable A B) := by
  let K₀ := Icc (0 : ℝ) 1
  let B₁ : C(K₀, Matrix (Fin 1) (Fin 1) ℝ) := ContinuousMap.const K₀ 1
  refine ⟨?_, ?_⟩
  · let A_pos : C(K₀, Matrix (Fin 1) (Fin 1) ℝ) :=
      ContinuousMap.mk (fun β ↦ Matrix.of fun _ _ ↦ (β : ℝ))
        (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_subtypeVal)
    refine ⟨A_pos, B₁, isUniformlyEnsembleControllable_iff_topologicalClosure_eq_top.mpr ?_⟩
    rw [Submodule.eq_top_iff']; intro X_F
    let f_scalar : C(K₀, ℝ) :=
      ContinuousMap.mk (fun β ↦ X_F β 0) ((continuous_apply 0).comp X_F.continuous)
    refine (ensembleReachableSpan A_pos B₁).isClosed_topologicalClosure.closure_subset
      (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f_scalar ε hε
    let g_poly : C(K₀, Fin 1 → ℝ) :=
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k • ensembleKrylovGen A_pos B₁ k (fun _ ↦ 1)
    have hg_mem : g_poly ∈ (ensembleReachableSpan A_pos B₁).topologicalClosure :=
      (ensembleReachableSpan A_pos B₁).le_topologicalClosure
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (p.coeff k)
          (ensembleKrylovGen_mem_ensembleReachableSpan A_pos B₁ k _))
    have hpow_beta : ∀ (k : ℕ) (β : K₀),
        ((A_pos β) ^ k * B₁ β) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ (β : ℝ) ^ k := by
      intro k β; induction k with
      | zero => ext i; fin_cases i; simp [B₁, Matrix.mulVec, dotProduct]
      | succ k ih =>
        ext i; fin_cases i
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ih]
        have hA_val : A_pos β 0 0 = (β : ℝ) := rfl
        simp [Matrix.mulVec, dotProduct, hA_val, pow_succ']
    have hg_eval : ∀ β : K₀, g_poly β 0 = p.eval (β : ℝ) := fun β ↦ by
      simp only [g_poly, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, ensembleKrylovGen_apply, hpow_beta, smul_eq_mul,
        Polynomial.eval_eq_sum_range]
    refine ⟨g_poly, hg_mem, ?_⟩
    rw [dist_comm, dist_eq_norm, (g_poly - X_F).norm_lt_iff hε]; intro β
    rw [pi_norm_lt_iff hε]; intro i; fin_cases i
    have hpβ := (p.toContinuousMapOn K₀ - f_scalar).norm_lt_iff hε |>.mp hp β
    simpa [sub_apply, hg_eval β, f_scalar, sub_eq_neg_add, abs_sub_comm] using hpβ
  · let A_neg : C(K₀, Matrix (Fin 1) (Fin 1) ℝ) := ContinuousMap.const K₀ 1
    refine ⟨A_neg, B₁, fun β ↦ ?_, fun hctrl ↦ ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro x
      rw [show x = ((A_neg β ^ 0 * B₁ β) *ᵥ x) by
        ext i; fin_cases i; simp [B₁, Matrix.mulVec, dotProduct]]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 x
    · have htop := isUniformlyEnsembleControllable_iff_topologicalClosure_eq_top.mp hctrl
      let φ : C(K₀, Fin 1 → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
          (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : K₀) -
            ContinuousMap.evalCLM ℝ (⟨0, le_rfl, zero_le_one⟩ : K₀))
      have hφ_span : ∀ g ∈ ensembleReachableSpan A_neg B₁, φ g = 0 := fun g hg ↦
        Submodule.span_induction (p := fun f _ ↦ φ f = 0)
          (by rintro _ ⟨k, v, rfl⟩; simp [φ, A_neg, B₁]) (map_zero φ)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
          (fun c _ _ hf ↦ by rw [map_smul, hf, smul_zero]) hg
      let target : C(K₀, Fin 1 → ℝ) :=
        ContinuousMap.mk (fun β _ ↦ (β : ℝ)) (continuous_pi fun _ ↦ continuous_subtypeVal)
      have h0 := (mem_topologicalClosure_iff_forall_dual_eq_zero _ target).mp
        (by rw [htop]; trivial) φ hφ_span
      simp [φ, target] at h0
end UnitIntervalWitnesses
end Dynamics
