/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Data.Nat.Nth
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Rosenthal Sets, Rosenthal's $\ell_1$ Dichotomy, and Rosenthal Operators

A subset `s` of a complex normed space `F` is a *Rosenthal set* if it is bounded and every
sequence in `s` admits a weakly Cauchy subsequence. A bounded linear operator `T : E →L[ℂ] F` is a
*Rosenthal operator* if `T '' closedBall 0 1` is a Rosenthal set.

## Main declarations

* `NormedSpace.IsWeaklyCauchy`: `n ↦ f (u n)` is Cauchy for every `f : StrongDual 𝕜 F`.
* `NormedSpace.IsRosenthalSet`: boundedness together with existence of weakly Cauchy subsequences.
* `ContinuousLinearMap.IsRosenthalOperator`: `IsRosenthalSet (T '' Metric.closedBall 0 1)`.
* `ContinuousLinearMap.isClosed_setOfPred_isRosenthalOperator`: norm limits of Rosenthal
  operators are Rosenthal.
* `ContinuousLinearMap.IsRosenthalOperator.of_injective_of_isClosed_range_comp` and
  `ContinuousLinearMap.IsRosenthalOperator.of_comp_surjective`: injectivity and surjectivity
  between complex Banach spaces.
* `ContinuousLinearMap.IsWeaklyCompact.isRosenthalOperator`: weakly compact operators are
  Rosenthal.
* `NormedSpace.rosenthal_combinatorial_lemma`: Rosenthal's combinatorial lemma via finite-family
  diagonalization.
* `NormedSpace.exists_strictMono_real_l1_bound_of_not_exists_isWeaklyCauchy` and
  `NormedSpace.rosenthal_l1_dichotomy`: Rosenthal's real $\ell_1$ dichotomy.
* `NormedSpace.IsRosenthalSet.closure_convexHull_balancedHull`: the closed balanced convex hull
  of a Rosenthal set in a complex Banach space is Rosenthal.
* `ContinuousLinearMap.isRosenthalOperator_iff_isRosenthalSet_of_subset`: hull transfer,
  together with positive (`ℂ`) and negative (`lp _ 1`) witnesses.

## References

* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace NormedSpace

section WeaklyCauchy

/-- A sequence `u : ℕ → F` is weakly Cauchy over `𝕜` if `n ↦ f (u n)` is a Cauchy sequence in
`𝕜` for every continuous linear functional `f : StrongDual 𝕜 F`. -/
def IsWeaklyCauchy (𝕜 : Type*) {F : Type*} [Semiring 𝕜] [UniformSpace 𝕜]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F] (u : ℕ → F) : Prop :=
  ∀ f : StrongDual 𝕜 F, CauchySeq (fun n ↦ f (u n))

/-- Unfolding characterization of `NormedSpace.IsWeaklyCauchy`. -/
theorem isWeaklyCauchy_def (𝕜 : Type*) {F : Type*} [Semiring 𝕜] [UniformSpace 𝕜]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F] (u : ℕ → F) :
    IsWeaklyCauchy 𝕜 u ↔ ∀ f : StrongDual 𝕜 F, CauchySeq (fun n ↦ f (u n)) :=
  Iff.rfl

/-- Precomposing a weakly Cauchy sequence with a map tending to `atTop` is weakly Cauchy. -/
theorem IsWeaklyCauchy.comp {𝕜 F : Type*} [Semiring 𝕜] [UniformSpace 𝕜]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F] {u : ℕ → F} (hu : IsWeaklyCauchy 𝕜 u)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : IsWeaklyCauchy 𝕜 (u ∘ φ) :=
  fun f ↦ (hu f).comp_tendsto hφ

/-- Every subsequence of a weakly Cauchy sequence is weakly Cauchy. -/
theorem IsWeaklyCauchy.comp_strictMono {𝕜 F : Type*} [Semiring 𝕜] [UniformSpace 𝕜]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F] {u : ℕ → F} (hu : IsWeaklyCauchy 𝕜 u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsWeaklyCauchy 𝕜 (u ∘ φ) :=
  hu.comp hφ.tendsto_atTop

/-- A continuous linear map preserves weakly Cauchy sequences. -/
theorem IsWeaklyCauchy.map {𝕜 F G : Type*} [Semiring 𝕜] [UniformSpace 𝕜]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F]
    [AddCommMonoid G] [TopologicalSpace G] [Module 𝕜 G]
    (S : F →L[𝕜] G) {u : ℕ → F} (hu : IsWeaklyCauchy 𝕜 u) : IsWeaklyCauchy 𝕜 (S ∘ u) :=
  fun g ↦ hu (g.comp S)

/-- Scalar multiples of a weakly Cauchy sequence are weakly Cauchy. -/
theorem IsWeaklyCauchy.smul {𝕜 F : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜]
    [UniformContinuousConstSMul 𝕜 𝕜] [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F]
    (c : 𝕜) {u : ℕ → F} (hu : IsWeaklyCauchy 𝕜 u) : IsWeaklyCauchy 𝕜 (fun n ↦ c • u n) :=
  fun f ↦ by simpa only [map_smul, Function.comp_def] using
    (uniformContinuous_const_smul c).comp_cauchySeq (hu f)

/-- Termwise sums of weakly Cauchy sequences are weakly Cauchy. -/
theorem IsWeaklyCauchy.add {𝕜 F : Type*} [Ring 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F] {u v : ℕ → F}
    (hu : IsWeaklyCauchy 𝕜 u) (hv : IsWeaklyCauchy 𝕜 v) :
    IsWeaklyCauchy 𝕜 (fun n ↦ u n + v n) := fun f ↦ by
  have h := (hu f).add (hv f)
  change CauchySeq (fun n ↦ f (u n) + f (v n)) at h
  simpa only [map_add] using h

/-- Every weakly convergent sequence is weakly Cauchy. -/
theorem IsWeaklyCauchy.of_tendsto_toWeakSpace {𝕜 F : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid F] [TopologicalSpace F]
    [Module 𝕜 F] {u : ℕ → F} {x : F}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 F (u n)) atTop (𝓝 (toWeakSpace 𝕜 F x))) :
    IsWeaklyCauchy 𝕜 u :=
  fun f ↦ (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu f).cauchySeq

/-- A weakly Cauchy sequence in a real or complex seminormed space is norm bounded. -/
theorem IsWeaklyCauchy.isBounded {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {u : ℕ → F} (hu : IsWeaklyCauchy 𝕜 u) : Bornology.IsBounded (range u) := by
  rw [TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜]
  exact fun f ↦ by simpa only [← range_comp, Function.comp_def] using (hu f).isBounded_range

end WeaklyCauchy

section RosenthalSet

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- A subset `s` of a complex seminormed space `F` is a *Rosenthal set* if it is bounded and
every sequence in `s` has a weakly Cauchy subsequence. -/
def IsRosenthalSet (s : Set F) : Prop :=
  Bornology.IsBounded s ∧
    ∀ u : ℕ → F, (∀ n, u n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ)

/-- Unfolding characterization of `NormedSpace.IsRosenthalSet`. -/
theorem isRosenthalSet_def (s : Set F) :
    IsRosenthalSet s ↔
      Bornology.IsBounded s ∧
        ∀ u : ℕ → F, (∀ n, u n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ) :=
  Iff.rfl

/-- Every Rosenthal set is bounded. -/
theorem IsRosenthalSet.isBounded {s : Set F} (hs : IsRosenthalSet s) : Bornology.IsBounded s :=
  hs.1

/-- The empty set is Rosenthal. -/
@[simp]
theorem isRosenthalSet_empty : IsRosenthalSet (∅ : Set F) :=
  ⟨isBounded_empty, fun _ hu ↦ (hu 0).elim⟩

/-- Every singleton set is Rosenthal. -/
@[simp]
theorem isRosenthalSet_singleton (x : F) : IsRosenthalSet ({x} : Set F) := by
  refine ⟨isBounded_singleton, fun u hu ↦ ⟨id, strictMono_id, fun f ↦ ?_⟩⟩
  rw [Function.comp_id, show (fun n ↦ f (u n)) = fun _ ↦ f x from funext fun n ↦ congrArg f (hu n)]
  exact cauchySeq_const _

/-- Any subset of a Rosenthal set is Rosenthal. -/
theorem IsRosenthalSet.subset {s t : Set F} (hst : s ⊆ t) (ht : IsRosenthalSet t) :
    IsRosenthalSet s :=
  ⟨ht.1.subset hst, fun u hu ↦ ht.2 u fun n ↦ hst (hu n)⟩

/-- Scalar multiples of a Rosenthal set are Rosenthal. -/
theorem IsRosenthalSet.smul (c : ℂ) {s : Set F} (hs : IsRosenthalSet s) :
    IsRosenthalSet (c • s) := by
  have himg : c • s = (c • ContinuousLinearMap.id ℂ F) '' s := by ext; simp
  refine ⟨himg ▸ (c • ContinuousLinearMap.id ℂ F).lipschitzWith.isBounded_image hs.1,
    fun u hu ↦ ?_⟩
  choose v hv huv using hu; obtain ⟨φ, hφ, hvφ⟩ := hs.2 v hv
  refine ⟨φ, hφ, ?_⟩
  rw [show u ∘ φ = fun n ↦ c • v (φ n) from funext fun n ↦ (huv (φ n)).symm]
  exact hvφ.smul c

/-- The Minkowski sum of two Rosenthal sets is Rosenthal. -/
theorem IsRosenthalSet.add {s t : Set F} (hs : IsRosenthalSet s) (ht : IsRosenthalSet t) :
    IsRosenthalSet (s + t) := by
  refine ⟨hs.1.add ht.1, fun w hw ↦ ?_⟩
  choose u hu v hv huv using hw
  obtain ⟨φ₁, hφ₁, hu₁⟩ := hs.2 u hu
  obtain ⟨φ₂, hφ₂, hv₂⟩ := ht.2 (v ∘ φ₁) fun n ↦ hv (φ₁ n)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
  rw [show w ∘ (φ₁ ∘ φ₂) = fun n ↦ u (φ₁ (φ₂ n)) + v (φ₁ (φ₂ n)) from
    funext fun n ↦ (huv (φ₁ (φ₂ n))).symm]
  exact IsWeaklyCauchy.add (hu₁.comp_strictMono hφ₂) hv₂

/-- The union of two Rosenthal sets is Rosenthal. -/
theorem IsRosenthalSet.union {s t : Set F} (hs : IsRosenthalSet s) (ht : IsRosenthalSet t) :
    IsRosenthalSet (s ∪ t) := by
  classical
  refine ⟨hs.1.union ht.1, fun u hu ↦ ?_⟩
  by_cases hinf : {n : ℕ | u n ∈ s}.Infinite
  · obtain ⟨σ, hσ, hwc⟩ := hs.2 (u ∘ Nat.nth (fun n ↦ u n ∈ s)) (Nat.nth_mem_of_infinite hinf)
    exact ⟨Nat.nth (fun n ↦ u n ∈ s) ∘ σ, (Nat.nth_strictMono hinf).comp hσ, hwc⟩
  · obtain ⟨N, hN⟩ := (Set.not_infinite.mp hinf).bddAbove
    obtain ⟨σ, hσ, hwc⟩ := ht.2 (fun k ↦ u (k + (N + 1))) fun k ↦
      (hu (k + (N + 1))).resolve_left fun h ↦ absurd (hN h) (by omega)
    exact ⟨fun k ↦ σ k + (N + 1), fun _ _ hab ↦ Nat.add_lt_add_right (hσ hab) (N + 1), hwc⟩

/-- The image of a Rosenthal set under a bounded linear operator is Rosenthal. -/
theorem IsRosenthalSet.image {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (S : F →L[ℂ] G) {s : Set F} (hs : IsRosenthalSet s) : IsRosenthalSet (S '' s) := by
  refine ⟨S.lipschitzWith.isBounded_image hs.1, fun u hu ↦ ?_⟩
  choose v hv huv using hu; obtain ⟨φ, hφ, hvφ⟩ := hs.2 v hv
  refine ⟨φ, hφ, ?_⟩
  rw [show u ∘ φ = S ∘ (v ∘ φ) from funext fun n ↦ (huv (φ n)).symm]
  exact hvφ.map S

/-- The norm closure of a Rosenthal set is Rosenthal. -/
theorem IsRosenthalSet.closure {s : Set F} (hs : IsRosenthalSet s) :
    IsRosenthalSet (closure s) := by
  refine ⟨hs.1.closure, fun u hu ↦ ?_⟩
  choose v hv hdist using fun n : ℕ ↦ Metric.mem_closure_iff.1 (hu n) (1 / ((n : ℝ) + 1))
    (by positivity)
  obtain ⟨φ, hφ, hvφ⟩ := hs.2 v hv
  refine ⟨φ, hφ, fun f ↦ Metric.cauchySeq_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / (3 * (‖f‖ + 1)) by positivity)
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 (hvφ f) (ε / 3) (by positivity)
  refine ⟨max K M, fun m hm n hn ↦ ?_⟩
  have hdist_f (k : ℕ) (hk : K ≤ k) : dist (f (u (φ k))) (f (v (φ k))) < ε / 3 :=
    calc dist (f (u (φ k))) (f (v (φ k)))
        ≤ ‖f‖ * dist (u (φ k)) (v (φ k)) := by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact f.le_opNorm _
      _ ≤ (‖f‖ + 1) * (1 / ((K : ℝ) + 1)) := mul_le_mul (by linarith) ((hdist (φ k)).le.trans
          (one_div_le_one_div_of_le (by positivity)
            (by linarith [show (K : ℝ) ≤ φ k from Nat.cast_le.2 (hk.trans (hφ.id_le k))])))
          dist_nonneg (by positivity)
      _ < (‖f‖ + 1) * (ε / (3 * (‖f‖ + 1))) := mul_lt_mul_of_pos_left hK (by positivity)
      _ = ε / 3 := by field_simp
  dsimp only [Function.comp_apply] at hM ⊢
  linarith [dist_triangle4 (f (u (φ m))) (f (v (φ m))) (f (v (φ n))) (f (u (φ n))),
    dist_comm (f (u (φ n))) (f (v (φ n))), hdist_f m ((le_max_left K M).trans hm),
    hdist_f n ((le_max_left K M).trans hn), hM m ((le_max_right K M).trans hm)
      n ((le_max_right K M).trans hn)]

/-- If `ι : F →L[ℂ] G` is bounded below (`c * ‖y‖ ≤ ‖ι y‖` with `0 < c`) and `ι '' s` is
Rosenthal, then `s` is Rosenthal by the Hahn--Banach theorem. -/
theorem IsRosenthalSet.of_lower_bound {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (ι : F →L[ℂ] G) {c : ℝ} (hc : 0 < c) (hι : ∀ y : F, c * ‖y‖ ≤ ‖ι y‖) {s : Set F}
    (hs : IsRosenthalSet (ι '' s)) : IsRosenthalSet s := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hs.1
  refine ⟨isBounded_iff_forall_norm_le.2 ⟨M / c, fun y hy ↦
    (le_div_iff₀ hc).2 (mul_comm c ‖y‖ ▸ (hι y).trans (hM _ (mem_image_of_mem _ hy)))⟩,
    fun u hu ↦ ?_⟩
  obtain ⟨φ, hφ, hwc⟩ := hs.2 (ι ∘ u) fun n ↦ mem_image_of_mem _ (hu n)
  refine ⟨φ, hφ, fun f ↦ ?_⟩
  have hker : LinearMap.ker ι.toLinearMap ≤ LinearMap.ker f.toLinearMap := fun y hy ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    have hnorm0 : ‖y‖ = 0 := by
      have hle : c * ‖y‖ ≤ 0 := by simpa [hy] using hι y
      nlinarith [norm_nonneg y]
    exact norm_eq_zero.1 (le_antisymm (by simpa [hnorm0] using f.le_opNorm y) (norm_nonneg _))
  let f₁ : LinearMap.range ι.toLinearMap →ₗ[ℂ] ℂ :=
    (LinearMap.ker ι.toLinearMap).liftQ f.toLinearMap hker ∘ₗ
      ι.toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hf₁ (y : F) : f₁ ⟨ι y, ⟨y, rfl⟩⟩ = f y := by
    have hq : ι.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk y) = ⟨ι y, ⟨y, rfl⟩⟩ := rfl
    rw [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, ← hq,
      LinearEquiv.symm_apply_apply]; rfl
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range ι.toLinearMap)
    (f₁.mkContinuous (‖f‖ / c) fun ⟨_, y, rfl⟩ ↦ by
      have hval := hf₁ y; simp only [ContinuousLinearMap.coe_coe] at hval ⊢; rw [hval]
      calc ‖f y‖ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
        _ = (‖f‖ / c) * (c * ‖y‖) := by field_simp
        _ ≤ (‖f‖ / c) * ‖(⟨ι y, ⟨y, rfl⟩⟩ : LinearMap.range ι.toLinearMap)‖ := by
            gcongr; exact hι y)
  have hfg (y : F) : g (ι y) = f y := by
    simpa [LinearMap.mkContinuous_apply, hf₁ y] using hg ⟨ι y, ⟨y, rfl⟩⟩
  simpa only [Function.comp_apply, hfg] using hwc g

/-- If `ι : F →L[ℂ] G` is anti-Lipschitz and `ι '' s` is Rosenthal, then `s` is Rosenthal. -/
theorem IsRosenthalSet.of_antilipschitz {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (ι : F →L[ℂ] G) {K : ℝ≥0} (hι : AntilipschitzWith K ι) {s : Set F}
    (hs : IsRosenthalSet (ι '' s)) : IsRosenthalSet s := by
  refine hs.of_lower_bound ι (c := 1 / ((K : ℝ) + 1)) (by positivity) fun y ↦ ?_
  have hle : ‖y‖ ≤ ((K : ℝ) + 1) * ‖ι y‖ := by
    have h := hι.le_mul_dist y 0; simp only [dist_zero_right, map_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  simpa [one_div, inv_mul_eq_div] using (div_le_iff₀' (show 0 < (K : ℝ) + 1 by positivity)).2 hle

/-- Every compact subset of a complex normed space is Rosenthal. -/
theorem IsCompact.isRosenthalSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} (hs : IsCompact s) : IsRosenthalSet s := by
  refine ⟨hs.isBounded, fun u hu ↦ ?_⟩
  obtain ⟨x, -, φ, hφ, hlim⟩ := hs.isSeqCompact hu
  exact ⟨φ, hφ, fun f ↦ ((f.continuous.tendsto x).comp hlim).cauchySeq⟩

end RosenthalSet

end NormedSpace

namespace ContinuousLinearMap

open NormedSpace

section RosenthalOperator

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F]

/-- A bounded linear operator `T : E →L[ℂ] F` is a *Rosenthal operator* if it maps the closed
unit ball of `E` to a Rosenthal set in `F`. -/
def IsRosenthalOperator (T : E →L[ℂ] F) : Prop :=
  IsRosenthalSet (T '' closedBall 0 1)

/-- Unfolding characterization of `ContinuousLinearMap.IsRosenthalOperator`. -/
theorem isRosenthalOperator_def (T : E →L[ℂ] F) :
    T.IsRosenthalOperator ↔ IsRosenthalSet (T '' closedBall 0 1) :=
  Iff.rfl

/-- The zero operator is Rosenthal. -/
@[simp]
theorem isRosenthalOperator_zero : (0 : E →L[ℂ] F).IsRosenthalOperator :=
  (isRosenthalSet_singleton (0 : F)).subset (by rintro _ ⟨x, -, rfl⟩; simp)

/-- Scalar multiples of Rosenthal operators are Rosenthal. -/
theorem IsRosenthalOperator.smul (c : ℂ) {T : E →L[ℂ] F} (hT : T.IsRosenthalOperator) :
    (c • T).IsRosenthalOperator :=
  IsRosenthalSet.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩)
    (IsRosenthalSet.smul c hT)

/-- The negative of a Rosenthal operator is Rosenthal. -/
theorem IsRosenthalOperator.neg {T : E →L[ℂ] F} (hT : T.IsRosenthalOperator) :
    (-T).IsRosenthalOperator := by
  simpa using hT.smul (-1)

/-- The sum of two Rosenthal operators is Rosenthal. -/
theorem IsRosenthalOperator.add {S T : E →L[ℂ] F} (hS : S.IsRosenthalOperator)
    (hT : T.IsRosenthalOperator) : (S + T).IsRosenthalOperator :=
  IsRosenthalSet.subset
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨S x, ⟨x, hx, rfl⟩, T x, ⟨x, hx, rfl⟩, rfl⟩)
    (IsRosenthalSet.add hS hT)

/-- The difference of two Rosenthal operators is Rosenthal. -/
theorem IsRosenthalOperator.sub {S T : E →L[ℂ] F} (hS : S.IsRosenthalOperator)
    (hT : T.IsRosenthalOperator) : (S - T).IsRosenthalOperator := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

/-- Precomposing a Rosenthal operator with a bounded linear operator gives a Rosenthal operator. -/
theorem IsRosenthalOperator.comp_clm {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℂ D]
    {T : E →L[ℂ] F} (hT : T.IsRosenthalOperator) (S : D →L[ℂ] E) :
    (T.comp S).IsRosenthalOperator := by
  let c : ℝ := ‖S‖ + 1
  have hc : 0 < c := by positivity
  refine IsRosenthalSet.subset ?_ (IsRosenthalSet.smul (c : ℂ) hT)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨T ((c⁻¹ : ℂ) • S x), ⟨(c⁻¹ : ℂ) • S x, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    calc c⁻¹ * ‖S x‖ ≤ c⁻¹ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
      _ ≤ c⁻¹ * c := by gcongr; exact (mul_le_of_le_one_right (norm_nonneg _)
          (mem_closedBall_zero_iff.1 hx)).trans (by linarith)
      _ = 1 := inv_mul_cancel₀ hc.ne'
  · dsimp only
    rw [comp_apply, map_smul, smul_smul,
      show (c : ℂ) * (c⁻¹ : ℂ) = 1 from by exact_mod_cast mul_inv_cancel₀ hc.ne', one_smul]

/-- Postcomposing a Rosenthal operator with a bounded linear operator gives a Rosenthal operator. -/
theorem IsRosenthalOperator.clm_comp {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    {T : E →L[ℂ] F} (hT : T.IsRosenthalOperator) (S : F →L[ℂ] G) :
    (S.comp T).IsRosenthalOperator := by
  rw [isRosenthalOperator_def, coe_comp, image_comp]; exact IsRosenthalSet.image S hT

/-- The set of Rosenthal operators is closed in the operator-norm topology. -/
theorem isClosed_setOfPred_isRosenthalOperator :
    IsClosed {T : E →L[ℂ] F | T.IsRosenthalOperator} := by
  classical
  refine isClosed_of_closure_subset fun T hT ↦ ?_
  change T.IsRosenthalOperator
  rw [isRosenthalOperator_def, isRosenthalSet_def]
  refine ⟨T.lipschitzWith.isBounded_image isBounded_closedBall, fun u hu ↦ ?_⟩
  choose x hx hux using hu
  have happrox (k : ℕ) : ∃ S : E →L[ℂ] F, S.IsRosenthalOperator ∧ ‖T - S‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨S, hS, hST⟩ := Metric.mem_closure_iff.1 hT (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨S, hS, by rwa [dist_eq_norm] at hST⟩
  choose S hS hTS using happrox
  have hstep (k : ℕ) (ψ : ℕ → ℕ) : ∃ σ : ℕ → ℕ,
      (StrictMono ψ → StrictMono σ ∧ IsWeaklyCauchy ℂ (fun n ↦ S k (x (ψ (σ n))))) := by
    by_cases hψ : StrictMono ψ
    · obtain ⟨σ, hσ, hwc⟩ := (hS k).2 (fun n ↦ S k (x (ψ n)))
        fun n ↦ mem_image_of_mem _ (hx (ψ n))
      exact ⟨σ, fun _ ↦ ⟨hσ, hwc⟩⟩
    · exact ⟨id, fun h ↦ absurd h hψ⟩
  choose σ hσ using hstep
  let τ : ℕ → ℕ → ℕ := Nat.rec (σ 0 id) (fun k ψ ↦ ψ ∘ σ (k + 1) ψ)
  have hτ_mono (k : ℕ) : StrictMono (τ k) := by
    induction k with
    | zero => exact (hσ 0 id strictMono_id).1
    | succ k ih => exact ih.comp (hσ (k + 1) (τ k) ih).1
  have hτ_wc (k : ℕ) : IsWeaklyCauchy ℂ (fun n ↦ S k (x (τ k n))) := by
    cases k with
    | zero => exact (hσ 0 id strictMono_id).2
    | succ k => exact (hσ (k + 1) (τ k) (hτ_mono k)).2
  let ρ (k : ℕ) : ℕ → ℕ → ℕ := Nat.rec id (fun m η ↦ η ∘ σ (k + m + 1) (τ (k + m)))
  have hρ_mono (k m : ℕ) : StrictMono (ρ k m) := by
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hσ (k + m + 1) (τ (k + m)) (hτ_mono (k + m))).1
  have hτ_comp (k m : ℕ) : τ (k + m) = τ k ∘ ρ k m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change τ (k + m) ∘ σ (k + m + 1) (τ (k + m)) = τ k ∘ (ρ k m ∘ σ (k + m + 1) (τ (k + m)))
      rw [ih, Function.comp_assoc]
  let φ (n : ℕ) : ℕ := τ n n
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    change τ k k < (τ k ∘ σ (k + 1) (τ k)) (k + 1)
    rw [Function.comp_apply]
    exact (hτ_mono k) (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((hσ (k + 1) (τ k) (hτ_mono k)).1.id_le (k + 1)))
  refine ⟨φ, hφ, fun f ↦ Metric.cauchySeq_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / (3 * (‖f‖ + 1)) by positivity)
  let j (n : ℕ) : ℕ := if k ≤ n then ρ k (n - k) n else 0
  have hj_tendsto : Tendsto j atTop atTop := tendsto_atTop_atTop.2 fun b ↦
    ⟨max k b, fun n hn ↦ by
      simp only [j, (le_max_left k b).trans hn, ↓reduceIte]
      exact (le_max_right k b).trans (hn.trans ((hρ_mono k (n - k)).id_le n))⟩
  have hSk_shift : CauchySeq (fun n ↦ f (S k (x (φ (n + k))))) := by
    have heq : (fun n ↦ f (S k (x (φ (n + k))))) = fun n ↦ f (S k (x (τ k (j (n + k))))) := by
      ext n; simp only [φ, j, Nat.le_add_left k n, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.add_comm n k, hτ_comp k n, Function.comp_apply]
    rw [heq]; exact (((hτ_wc k).comp hj_tendsto) f).comp_tendsto (tendsto_add_atTop_nat k)
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1
    ((cauchySeq_shift (u := fun n ↦ f (S k (x (φ n)))) k).1 hSk_shift) (ε / 3) (by positivity)
  refine ⟨M, fun m hm n hn ↦ ?_⟩
  have happrox_f (r : ℕ) : dist (f (u (φ r))) (f (S k (x (φ r)))) < ε / 3 :=
    calc dist (f (u (φ r))) (f (S k (x (φ r))))
        = ‖f ((T - S k) (x (φ r)))‖ := by rw [dist_eq_norm, ← hux (φ r), ← map_sub, sub_apply]
      _ ≤ (‖f‖ + 1) * (1 / ((k : ℝ) + 1)) :=
          (f.le_opNorm _).trans (mul_le_mul (by linarith) (((T - S k).le_opNorm _).trans
            ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 (hx (φ r)))).trans
              (hTS k).le)) (norm_nonneg _) (by positivity))
      _ < (‖f‖ + 1) * (ε / (3 * (‖f‖ + 1))) := mul_lt_mul_of_pos_left hk (by positivity)
      _ = ε / 3 := by field_simp
  dsimp only [Function.comp_apply] at hM ⊢
  linarith [dist_triangle4 (f (u (φ m))) (f (S k (x (φ m)))) (f (S k (x (φ n)))) (f (u (φ n))),
    dist_comm (f (u (φ n))) (f (S k (x (φ n)))), happrox_f m, happrox_f n, hM m hm n hn]

/-- If `ι : F →L[ℂ] G` is bounded below and `ι.comp T` is Rosenthal, then `T` is Rosenthal. -/
theorem IsRosenthalOperator.of_lower_bound_comp {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℂ G] (ι : F →L[ℂ] G) {c : ℝ} (hc : 0 < c) (hι : ∀ y : F, c * ‖y‖ ≤ ‖ι y‖)
    {T : E →L[ℂ] F} (h : (ι.comp T).IsRosenthalOperator) : T.IsRosenthalOperator := by
  rw [isRosenthalOperator_def, coe_comp, image_comp] at h
  exact IsRosenthalSet.of_lower_bound ι hc hι h

/-- If `ι : F →L[ℂ] G` is anti-Lipschitz and `ι.comp T` is Rosenthal, then `T` is Rosenthal. -/
theorem IsRosenthalOperator.of_antilipschitz_comp {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℂ G] (ι : F →L[ℂ] G) {K : ℝ≥0} (hι : AntilipschitzWith K ι)
    {T : E →L[ℂ] F} (h : (ι.comp T).IsRosenthalOperator) : T.IsRosenthalOperator := by
  rw [isRosenthalOperator_def, coe_comp, image_comp] at h
  exact IsRosenthalSet.of_antilipschitz ι hι h

end RosenthalOperator

section BanachIdealOperations

/-- Injectivity of the ideal of Rosenthal operators between complex Banach spaces: if
`ι : F →L[ℂ] G` is injective with closed range and `ι.comp T` is Rosenthal, then `T` is
Rosenthal. -/
theorem IsRosenthalOperator.of_injective_of_isClosed_range_comp {E F G : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (ι : F →L[ℂ] G) (hinj : Function.Injective ι) (hclosed : IsClosed (Set.range ι))
    {T : E →L[ℂ] F} (h : (ι.comp T).IsRosenthalOperator) : T.IsRosenthalOperator := by
  obtain ⟨K, hK⟩ := ι.antilipschitz_of_injective_of_isClosed_range hinj hclosed
  exact h.of_antilipschitz_comp ι hK

/-- Surjectivity of the ideal of Rosenthal operators between complex Banach spaces: if
`π : G →L[ℂ] E` is surjective and `T.comp π` is Rosenthal, then `T` is Rosenthal by the open
mapping theorem. -/
theorem IsRosenthalOperator.of_comp_surjective {E F G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] (π : G →L[ℂ] E)
    (hsurj : Function.Surjective π) {T : E →L[ℂ] F} (h : (T.comp π).IsRosenthalOperator) :
    T.IsRosenthalOperator := by
  obtain ⟨C, hC, hpre⟩ := π.exists_preimage_norm_le hsurj
  rw [isRosenthalOperator_def] at h ⊢
  refine IsRosenthalSet.subset ?_ (IsRosenthalSet.smul (C : ℂ) h)
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨z, rfl, hz⟩ := hpre x
  refine ⟨(T.comp π) ((C⁻¹ : ℂ) • z), ⟨(C⁻¹ : ℂ) • z, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hC.le]
    calc C⁻¹ * ‖z‖ ≤ C⁻¹ * (C * ‖π z‖) := by gcongr
      _ ≤ C⁻¹ * (C * 1) := by gcongr; exact mem_closedBall_zero_iff.1 hx
      _ = 1 := by field_simp
  · simp [← smul_assoc,
      show (C : ℂ) * (C⁻¹ : ℂ) = 1 from by exact_mod_cast mul_inv_cancel₀ hC.ne']

/-- Every weakly compact operator is a Rosenthal operator. -/
theorem IsWeaklyCompact.isRosenthalOperator {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {T : E →L[ℂ] F}
    (hT : T.IsWeaklyCompact) : T.IsRosenthalOperator := by
  rw [isRosenthalOperator_def, isRosenthalSet_def]
  rw [isWeaklyCompact_def, TauCeti.isCompact_closure_toWeakSpace_iff] at hT
  refine ⟨TauCeti.isBounded_of_forall_tendsto_subseq_toWeakSpace hT, fun u hu ↦ ?_⟩
  obtain ⟨x, φ, hφ, hlim⟩ := hT u hu
  exact ⟨φ, hφ, IsWeaklyCauchy.of_tendsto_toWeakSpace hlim⟩

end BanachIdealOperations

end ContinuousLinearMap

namespace NormedSpace

section CombinatorialLemma

/-- A sequence of set pairs `(A n, B n)` is *convergent on `X` along `M`* if no point of `X`
belongs to `A n` for infinitely many `n ∈ M` and to `B n` for infinitely many `n ∈ M`. -/
def IsPairConvergentOn {S : Type*} (A B : ℕ → Set S) (X : Set S) (M : Set ℕ) : Prop :=
  ∀ s ∈ X, ({n ∈ M | s ∈ A n}).Finite ∨ ({n ∈ M | s ∈ B n}).Finite

/-- Unfolding characterization of `NormedSpace.IsPairConvergentOn`. -/
theorem isPairConvergentOn_def {S : Type*} (A B : ℕ → Set S) (X : Set S) (M : Set ℕ) :
    IsPairConvergentOn A B X M ↔
      ∀ s ∈ X, ({n ∈ M | s ∈ A n}).Finite ∨ ({n ∈ M | s ∈ B n}).Finite :=
  Iff.rfl

/-- A subsequence `φ` is *Boolean independent* for `(A, B)` if every disjoint pair of finite
index sets has nonempty intersection `(⋂ i ∈ I, A (φ i)) ∩ (⋂ j ∈ J, B (φ j))`. -/
def IsBooleanIndependent {S : Type*} (A B : ℕ → Set S) (φ : ℕ → ℕ) : Prop :=
  ∀ I J : Finset ℕ, Disjoint I J → ((⋂ i ∈ I, A (φ i)) ∩ (⋂ j ∈ J, B (φ j))).Nonempty

/-- Unfolding characterization of `NormedSpace.IsBooleanIndependent`. -/
theorem isBooleanIndependent_def {S : Type*} (A B : ℕ → Set S) (φ : ℕ → ℕ) :
    IsBooleanIndependent A B φ ↔
      ∀ I J : Finset ℕ, Disjoint I J → ((⋂ i ∈ I, A (φ i)) ∩ (⋂ j ∈ J, B (φ j))).Nonempty :=
  Iff.rfl

private theorem isPairConvergentOn_mono_right {S : Type*} {A B : ℕ → Set S} {X : Set S}
    {M N : Set ℕ} (hMN : M ⊆ N) (hN : IsPairConvergentOn A B X N) :
    IsPairConvergentOn A B X M := fun s hs ↦
  (hN s hs).imp (fun h ↦ h.subset fun _ hn ↦ ⟨hMN hn.1, hn.2⟩)
    (fun h ↦ h.subset fun _ hn ↦ ⟨hMN hn.1, hn.2⟩)

private theorem isPairConvergentOn_of_diff_finite {S : Type*} {A B : ℕ → Set S} {X : Set S}
    {M M' : Set ℕ} (hdiff : (M \ M').Finite) (hM' : IsPairConvergentOn A B X M') :
    IsPairConvergentOn A B X M := fun s hs ↦
  (hM' s hs).imp
    (fun h ↦ (h.union hdiff).subset fun n hn ↦ by
      by_cases hn' : n ∈ M' <;> [exact Or.inl ⟨hn', hn.2⟩; exact Or.inr ⟨hn.1, hn'⟩])
    (fun h ↦ (h.union hdiff).subset fun n hn ↦ by
      by_cases hn' : n ∈ M' <;> [exact Or.inl ⟨hn', hn.2⟩; exact Or.inr ⟨hn.1, hn'⟩])

private theorem rosenthal_step {S ι : Type*} [Finite ι] (A B : ℕ → Set S) (ℱ : ι → Set S)
    (M : Set ℕ) (hM : M.Infinite)
    (hℱ : ∀ j : ι, ∀ N ⊆ M, N.Infinite → ¬ IsPairConvergentOn A B (ℱ j) N) :
    ∃ n ∈ M, ∃ M' ⊆ M ∩ Set.Ioi n, M'.Infinite ∧
      ∀ (j : ι) (b : Bool), ∀ N ⊆ M', N.Infinite →
        ¬ IsPairConvergentOn A B (ℱ j ∩ if b then A n else B n) N := by
  classical
  by_contra hcon; push Not at hcon
  have hstep : ∀ q : {N : Set ℕ // N ⊆ M ∧ N.Infinite},
      ∃ n ∈ q.val, ∃ j : ι, ∃ b : Bool, ∃ N' ⊆ q.val ∩ Set.Ioi n, N'.Infinite ∧
        IsPairConvergentOn A B (ℱ j ∩ if b then A n else B n) N' := fun ⟨N, hNM, hNinf⟩ ↦ by
    let n : ℕ := hNinf.nonempty.some
    obtain ⟨j, b, N', hN'sub, hN'inf, hconv⟩ := hcon n (hNM hNinf.nonempty.some_mem)
      (N ∩ Set.Ioi n) (inter_subset_inter_left _ hNM)
      ((hNinf.sdiff (Set.finite_le_nat n)).mono
        (by rintro k ⟨h1, h2⟩; exact ⟨h1, Nat.lt_of_not_ge h2⟩))
    exact ⟨n, hNinf.nonempty.some_mem, j, b, N', hN'sub, hN'inf, hconv⟩
  choose ch_n hch_n ch_j ch_b ch_N hch_Nsub hch_Ninf hch_conv using hstep
  let Q := {N : Set ℕ // N ⊆ M ∧ N.Infinite}
  let adv (q : Q) : Q :=
    ⟨ch_N q, (hch_Nsub q).trans (inter_subset_left.trans q.property.1), hch_Ninf q⟩
  let qseq (k : ℕ) : Q := adv^[k] ⟨M, Subset.rfl, hM⟩
  let nseq (k : ℕ) : ℕ := ch_n (qseq k)
  let pseq (k : ℕ) : ι × Bool := (ch_j (qseq k), ch_b (qseq k))
  have hq_succ (k : ℕ) : qseq (k + 1) = adv (qseq k) := Function.iterate_succ_apply' adv k _
  have hq_anti : Antitone (fun k ↦ (qseq k).val) := antitone_nat_of_succ_le fun k ↦ by
    rw [hq_succ]; exact (hch_Nsub (qseq k)).trans inter_subset_left
  have hn_strict : StrictMono nseq := strictMono_nat_of_lt_succ fun k ↦ by
    have hm := hch_n (qseq (k + 1)); dsimp only [nseq]; rw [hq_succ] at hm ⊢
    exact (hch_Nsub (qseq k) hm).2
  obtain ⟨p, hp_inf_inst⟩ := Finite.exists_infinite_fiber pseq
  have hp_inf : {k : ℕ | pseq k = p}.Infinite := Set.infinite_coe_iff.1 hp_inf_inst
  let σ : ℕ → ℕ := Nat.nth (fun k ↦ pseq k = p)
  have hσ_strict : StrictMono σ := Nat.nth_strictMono hp_inf
  let m (i : ℕ) : ℕ := nseq (σ i)
  let Mstar : Set ℕ := range m
  have hMstar_conv (i : ℕ) :
      IsPairConvergentOn A B (ℱ p.1 ∩ if p.2 then A (m i) else B (m i)) Mstar := by
    refine isPairConvergentOn_of_diff_finite (M' := {m r | r > i})
      (((Finset.range (i + 1)).image m).finite_toSet.subset ?_)
      (isPairConvergentOn_mono_right (N := (qseq (σ i + 1)).val) ?_ ?_)
    · rintro _ ⟨⟨r, rfl⟩, hr⟩
      simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
      exact ⟨r, by by_contra hge; exact hr ⟨r, by omega, rfl⟩, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩; exact hq_anti (Nat.succ_le_of_lt (hσ_strict hr)) (hch_n (qseq (σ r)))
    · have hpeq : pseq (σ i) = p := Nat.nth_mem_of_infinite hp_inf i
      rw [← congrArg Prod.fst hpeq, ← congrArg Prod.snd hpeq, hq_succ]; exact hch_conv (qseq (σ i))
  have hnot := hℱ p.1 Mstar
    (by rintro _ ⟨i, rfl⟩; exact (qseq (σ i)).property.1 (hch_n (qseq (σ i))))
    (infinite_range_of_injective (hn_strict.comp hσ_strict).injective)
  rw [isPairConvergentOn_def] at hnot; push Not at hnot
  obtain ⟨s, hsℱ, hsA, hsB⟩ := hnot
  obtain ⟨k, hkM, hsk⟩ : ∃ k ∈ Mstar, s ∈ if p.2 then A k else B k := by
    cases hb : p.2
    · obtain ⟨k, hkM, hkB⟩ := hsB.nonempty; exact ⟨k, hkM, by simpa [hb] using hkB⟩
    · obtain ⟨k, hkM, hkA⟩ := hsA.nonempty; exact ⟨k, hkM, by simpa [hb] using hkA⟩
  obtain ⟨i, rfl⟩ := hkM
  rcases hMstar_conv i s ⟨hsℱ, hsk⟩ with hfin | hfin <;> [exact hsA hfin; exact hsB hfin]

/-- **Rosenthal's combinatorial lemma**: if `(A n, B n)` is a sequence of pairs of subsets of `S`
such that no infinite subset of `ℕ` is convergent on `S`, then there exists a Boolean-independent
subsequence `φ : ℕ → ℕ`. -/
theorem rosenthal_combinatorial_lemma {S : Type*} (A B : ℕ → Set S)
    (hnonconv : ∀ M : Set ℕ, M.Infinite → ¬ IsPairConvergentOn A B Set.univ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBooleanIndependent A B φ := by
  classical
  let P (k : ℕ) := {p : (Fin k → ℕ) × Set ℕ //
    p.2.Infinite ∧ (∀ (i : Fin k) (x : ℕ), x ∈ p.2 → p.1 i < x) ∧
      ∀ ε : Fin k → Bool, ∀ N ⊆ p.2, N.Infinite →
        ¬ IsPairConvergentOn A B (⋂ i : Fin k, if ε i then A (p.1 i) else B (p.1 i)) N}
  have hbase : P 0 := ⟨(Fin.elim0, Set.univ), infinite_univ, fun i ↦ i.elim0,
    fun _ _ _ hN ↦ by simpa using hnonconv _ hN⟩
  let hsucc (k : ℕ) (pk : P k) : P (k + 1) := by
    have hex := rosenthal_step A B
      (fun ε : Fin k → Bool ↦ ⋂ i : Fin k, if ε i then A (pk.val.1 i) else B (pk.val.1 i))
      pk.val.2 pk.property.1 pk.property.2.2
    let m : ℕ := hex.choose
    have hm_spec := hex.choose_spec
    let M' : Set ℕ := hm_spec.2.choose
    have hM'_spec := hm_spec.2.choose_spec
    refine ⟨(Fin.snoc (α := fun _ ↦ ℕ) pk.val.1 m, M'), hM'_spec.2.1, fun i x hx ↦ ?_,
      fun ε N hNM' hNinf ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa only [Fin.snoc_last] using Set.mem_Ioi.1 (hM'_spec.1 hx).2
      · simpa only [Fin.snoc_castSucc] using
          (pk.property.2.1 i' m hm_spec.1).trans (Set.mem_Ioi.1 (hM'_spec.1 hx).2)
    · have heq : (⋂ i : Fin (k + 1), if ε i then A (Fin.snoc (α := fun _ ↦ ℕ) pk.val.1 m i) else
          B (Fin.snoc (α := fun _ ↦ ℕ) pk.val.1 m i)) =
          (⋂ i : Fin k, if ε (Fin.castSucc i) then A (pk.val.1 i) else B (pk.val.1 i)) ∩
            if ε (Fin.last k) then A m else B m := by
        ext s; simp only [mem_inter_iff, mem_iInter]
        refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
        · simpa only [Fin.snoc_castSucc] using h (Fin.castSucc i)
        · simpa only [Fin.snoc_last] using h (Fin.last k)
        · simpa only [Fin.snoc_last] using h2
        · simpa only [Fin.snoc_castSucc] using h1 j
      rw [heq]; exact hM'_spec.2.2 (fun i ↦ ε (Fin.castSucc i)) (ε (Fin.last k)) N hNM' hNinf
  let seq : ∀ k : ℕ, P k := Nat.rec hbase hsucc
  let φ (k : ℕ) : ℕ := (seq (k + 1)).val.1 (Fin.last k)
  have hseq_cast (k : ℕ) (j : Fin k) : (seq (k + 1)).val.1 (Fin.castSucc j) = (seq k).val.1 j := by
    change (hsucc k (seq k)).val.1 (Fin.castSucc j) = (seq k).val.1 j
    simp only [hsucc, Fin.snoc_castSucc]
  have hseq_eq : ∀ (k : ℕ) (i : Fin k), (seq k).val.1 i = φ i := by
    intro k; induction k with
    | zero => intro i; exact i.elim0
    | succ k ih =>
      intro i; refine Fin.lastCases rfl (fun j ↦ ?_) i
      simpa only [Fin.val_castSucc] using (hseq_cast k j).trans (ih j)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (seq (k + 1)).property.2.1 (Fin.last k) (φ (k + 1)) (by
      change (hsucc (k + 1) (seq (k + 1))).val.1 (Fin.last (k + 1)) ∈ (seq (k + 1)).val.2
      simp only [hsucc, Fin.snoc_last]
      exact (rosenthal_step A B _ (seq (k + 1)).val.2 (seq (k + 1)).property.1
        (seq (k + 1)).property.2.2).choose_spec.1)
  refine ⟨φ, hφ, fun I J hIJ ↦ ?_⟩
  let N : ℕ := (I ∪ J).sup id + 1
  let ε (i : Fin N) : Bool := decide ((i : ℕ) ∈ I)
  have hne : (⋂ i : Fin N, if ε i then A (φ i) else B (φ i)).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have heq' : (⋂ i : Fin N, if ε i then A ((seq N).val.1 i) else B ((seq N).val.1 i)) = ∅ := by
      simpa [hseq_eq N] using hempty
    exact (seq N).property.2.2 ε (seq N).val.2 Subset.rfl (seq N).property.1
      (by rw [heq']; intro s hs; exact False.elim hs)
  obtain ⟨s, hs⟩ := hne; rw [mem_iInter] at hs
  refine ⟨s, mem_inter (mem_iInter₂.2 fun i hi ↦ ?_) (mem_iInter₂.2 fun j hj ↦ ?_)⟩
  · have hsi := hs ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left J hi))⟩
    simpa only [ε, decide_eq_true hi, ↓reduceIte] using hsi
  · have hsj := hs ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right I hj))⟩
    simpa only [ε, decide_eq_false (Finset.disjoint_right.1 hIJ hj), Bool.false_eq_true,
      ↓reduceIte] using hsj

end CombinatorialLemma

section RealL1Dichotomy

private theorem cauchySeq_real_of_bounded_of_rat_pair {a : ℕ → ℝ} {B : ℝ}
    (ha : ∀ n, |a n| ≤ B)
    (hpair : ∀ p q : ℚ, p < q → ({n : ℕ | a n < p}.Finite ∨ {n : ℕ | (q : ℝ) < a n}.Finite)) :
    CauchySeq a := by
  classical
  by_contra hnc; rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
  obtain ⟨ε, hε, hdiff⟩ := hnc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  let K : ℕ := Nat.ceil B + 1
  have hBK : B < (K : ℝ) :=
    (Nat.le_ceil B).trans_lt (by exact_mod_cast Nat.lt_succ_self (Nat.ceil B))
  let h : ℚ := 1 / ((m : ℚ) + 1)
  have hh_lt : (h : ℝ) < ε / 3 := by simpa [h] using hm
  let t (j : ℕ) : ℚ := -(K : ℚ) + (j : ℚ) * h
  have h0_fin : {n : ℕ | a n < t 0}.Finite := by
    have heq : {n : ℕ | a n < t 0} = ∅ := by
      ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, t, Nat.cast_zero,
        zero_mul, add_zero, Rat.cast_neg, Rat.cast_natCast]
      linarith [neg_le_of_abs_le (ha n)]
    rw [heq]; exact finite_empty
  let J : ℕ := 2 * K * (m + 1) + 1
  have hJ_inf : {n : ℕ | a n < t J}.Infinite := by
    have heq : {n : ℕ | a n < t J} = Set.univ := by
      ext n; simp only [mem_ofPred_eq, mem_univ, iff_true]
      have hm0 : ((m : ℚ) + 1 : ℚ) ≠ 0 := by positivity
      have hJ_val : (t J : ℝ) = (K : ℝ) + (h : ℝ) := by push_cast [t, J, h]; field_simp; ring
      linarith [le_abs_self (a n), ha n, show (0 : ℝ) < h by positivity]
    rw [heq]; exact infinite_univ
  have hex : ∃ j, {n : ℕ | a n < t j}.Infinite := ⟨J, hJ_inf⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_inf : {n : ℕ | a n < t j₀}.Infinite := Nat.find_spec hex
  have hj₀_pos : 1 ≤ j₀ := by
    by_contra h0; exact h0_fin.not_infinite ((by omega : j₀ = 0) ▸ hj₀_inf)
  have hj₀_prev_fin : {n : ℕ | a n < t (j₀ - 1)}.Finite :=
    Set.not_infinite.1 (Nat.find_min hex (by omega))
  have hj₀_next_fin : {n : ℕ | (t (j₀ + 1) : ℝ) < a n}.Finite :=
    (hpair (t j₀) (t (j₀ + 1)) (by
      simp only [t, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [show (0 : ℚ) < h by positivity])).resolve_left hj₀_inf.not_finite
  obtain ⟨N, hN⟩ := (hj₀_prev_fin.union hj₀_next_fin).bddAbove
  obtain ⟨p, hp, q, hq, hpq⟩ := hdiff (N + 1)
  have hbound_at (r : ℕ) (hr : N + 1 ≤ r) :
      (t (j₀ - 1) : ℝ) ≤ a r ∧ a r ≤ (t (j₀ + 1) : ℝ) :=
    ⟨by by_contra hlt; have : r ≤ N := hN (Or.inl (not_le.1 hlt)); omega,
     by by_contra hlt; have : r ≤ N := hN (Or.inr (not_le.1 hlt)); omega⟩
  have hbp := hbound_at p hp; have hbq := hbound_at q hq
  have hwidth : (t (j₀ + 1) : ℝ) - (t (j₀ - 1) : ℝ) = 2 * (h : ℝ) := by
    have hj1 : ((j₀ - 1 : ℕ) : ℝ) = (j₀ : ℝ) - 1 := by rw [Nat.cast_sub hj₀_pos, Nat.cast_one]
    push_cast [t]; rw [hj1]; ring
  rw [Real.dist_eq] at hpq
  have hdiff_le : |a p - a q| ≤ 2 * (h : ℝ) := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  linarith

private theorem isWeaklyCauchy_complex_iff_re_unitBall {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] {u : ℕ → F} :
    IsWeaklyCauchy ℂ u ↔
      ∀ f : StrongDual ℂ F, ‖f‖ ≤ 1 → CauchySeq (fun n ↦ Complex.re (f (u n))) := by
  refine ⟨fun hu f _ ↦ Complex.reCLM.uniformContinuous.comp_cauchySeq (hu f), fun h f ↦ ?_⟩
  let r : ℝ := ‖f‖ + 1
  have hr : 0 < r := by positivity
  let g : StrongDual ℂ F := (r⁻¹ : ℂ) • f
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    linarith
  have him : CauchySeq (fun n ↦ Complex.im (g (u n))) := by
    have heq : (fun n ↦ Complex.im (g (u n))) = fun n ↦ -Complex.re ((Complex.I • g) (u n)) := by
      ext n; simp [Complex.mul_re]
    rw [heq]; exact uniformContinuous_neg.comp_cauchySeq
      (h (Complex.I • g) (by simpa [norm_smul] using hg_norm))
  have hg_cauchy : CauchySeq (fun n ↦ g (u n)) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ((h g hg_norm).prodMk him) (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn; rw [Prod.dist_eq, max_lt_iff] at hmn
    obtain ⟨hre_d, him_d⟩ := hmn; rw [Real.dist_eq] at hre_d him_d
    rw [dist_eq_norm, ← Complex.re_add_im (g (u m) - g (u n))]
    calc ‖(Complex.re (g (u m) - g (u n)) : ℂ) + (Complex.im (g (u m) - g (u n)) : ℂ) * Complex.I‖
        ≤ ‖(Complex.re (g (u m) - g (u n)) : ℂ)‖ +
            ‖(Complex.im (g (u m) - g (u n)) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Complex.re (g (u m) - g (u n))| + |Complex.im (g (u m) - g (u n))| := by
          simp only [Complex.norm_real, Complex.norm_mul, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Complex.sub_re, Complex.sub_im]
      _ < ε / 2 + ε / 2 := add_lt_add hre_d him_d
      _ = ε := add_halves ε
  have hf_eq : (fun n ↦ f (u n)) = fun n ↦ (r : ℂ) • g (u n) := funext fun n ↦ by
    simp [g, smul_eq_mul, ← mul_assoc,
      show (r : ℂ) * (r⁻¹ : ℂ) = 1 from by exact_mod_cast mul_inv_cancel₀ hr.ne']
  rw [hf_eq]; exact (uniformContinuous_const_smul (r : ℂ)).comp_cauchySeq hg_cauchy

private theorem exists_rat_pair_nonconvergent {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] {u : ℕ → F} (hbound : Bornology.IsBounded (range u))
    (hno : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ)) :
    ∃ p q : ℚ, p < q ∧ ∃ M : Set ℕ, M.Infinite ∧
      ∀ N ⊆ M, N.Infinite → ¬ IsPairConvergentOn
        (fun n ↦ {f : {f : StrongDual ℂ F // ‖f‖ ≤ 1} |
          Complex.re ((f : StrongDual ℂ F) (u n)) < p})
        (fun n ↦ {f : {f : StrongDual ℂ F // ‖f‖ ≤ 1} |
          (q : ℝ) < Complex.re ((f : StrongDual ℂ F) (u n))})
        Set.univ N := by
  classical
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hbound
  let S := {f : StrongDual ℂ F // ‖f‖ ≤ 1}
  let A (p : ℚ) (n : ℕ) : Set S := {f : S | Complex.re ((f : StrongDual ℂ F) (u n)) < p}
  let Bset (q : ℚ) (n : ℕ) : Set S := {f : S | (q : ℝ) < Complex.re ((f : StrongDual ℂ F) (u n))}
  by_contra hconv; push Not at hconv
  let RatPair := {pq : ℚ × ℚ // pq.1 < pq.2}
  have : Nonempty RatPair := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat RatPair
  have hstep (m : ℕ) (M : {M : Set ℕ // M.Infinite}) :
      ∃ M' : {M' : Set ℕ // M'.Infinite},
        M'.val ⊆ M.val ∧ IsPairConvergentOn (A (e m).val.1) (Bset (e m).val.2) Set.univ M'.val := by
    obtain ⟨N, hNM, hNinf, hNconv⟩ := hconv (e m).val.1 (e m).val.2 (e m).property M.val M.property
    exact ⟨⟨N, hNinf⟩, hNM, hNconv⟩
  choose next hnext_sub hnext_conv using hstep
  let Mseq : ℕ → {M : Set ℕ // M.Infinite} :=
    Nat.rec ⟨Set.univ, infinite_univ⟩ (fun m M ↦ next m M)
  have hM_anti : Antitone (fun m ↦ (Mseq m).val) := antitone_nat_of_succ_le fun m ↦
    hnext_sub m (Mseq m)
  let φ : ℕ → ℕ := Nat.rec (Mseq 0).property.nonempty.some fun k prev ↦
    ((Mseq (k + 1)).property.sdiff (Set.finite_le_nat prev)).nonempty.some
  have hφ_mem (k : ℕ) : φ k ∈ (Mseq k).val := by
    cases k with
    | zero => exact (Mseq 0).property.nonempty.some_mem
    | succ k => exact (((Mseq (k +
      1)).property.sdiff (Set.finite_le_nat (φ k))).nonempty.some_mem).1
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_not_ge fun hle ↦
      (((Mseq (k + 1)).property.sdiff (Set.finite_le_nat (φ k))).nonempty.some_mem).2 hle
  refine hno ⟨φ, hφ_strict, isWeaklyCauchy_complex_iff_re_unitBall.2 fun f hf ↦ ?_⟩
  refine cauchySeq_real_of_bounded_of_rat_pair (B := B) (fun n ↦ ?_) (fun p q hpq ↦ ?_)
  · have hBu : ‖u (φ n)‖ ≤ B := hB _ (mem_range_self _)
    calc |Complex.re (f (u (φ n)))| ≤ ‖f (u (φ n))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖f‖ * ‖u (φ n)‖ := f.le_opNorm _
      _ ≤ 1 * B := mul_le_mul hf hBu (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  · obtain ⟨m, hm⟩ := he_surj ⟨(p, q), hpq⟩
    have hm_conv : IsPairConvergentOn (A p) (Bset q) Set.univ (Mseq (m + 1)).val := by
      simpa [hm] using hnext_conv m (Mseq m)
    let Mφ : Set ℕ := range (fun k ↦ φ (k + (m + 1)))
    have hMφ_sub : Mφ ⊆ (Mseq (m + 1)).val := by
      rintro _ ⟨k, rfl⟩; exact hM_anti (Nat.le_add_left (m + 1) k) (hφ_mem (k + (m + 1)))
    have hshift {P : ℕ → Prop} (hfin : {n ∈ Mφ | P n}.Finite) : {n : ℕ | P (φ n)}.Finite :=
      ((Finset.range (m + 1)).finite_toSet.union
        (hfin.preimage hφ_strict.injective.injOn)).subset fun n hn ↦ by
          by_cases hlt : n < m + 1
          · exact Or.inl (Finset.mem_coe.2 (Finset.mem_range.2 hlt))
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hlt)
            exact Or.inr ⟨⟨k, rfl⟩, hn⟩
    exact (isPairConvergentOn_mono_right hMφ_sub hm_conv ⟨f, hf⟩ (mem_univ _)).imp hshift hshift

/-- **Rosenthal's real $\ell_1$ theorem**: if `u : ℕ → F` is a bounded sequence in a complex
seminormed space with no weakly Cauchy subsequence, then there exist a subsequence `u ∘ φ` and
`δ > 0` such that `δ * ∑ i, |c i| ≤ ‖∑ i, c i • u (φ i)‖` for every finite real linear
combination. -/
theorem exists_strictMono_real_l1_bound_of_not_exists_isWeaklyCauchy {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {u : ℕ → F}
    (hbound : Bornology.IsBounded (range u))
    (hno : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0,
      ∀ (N : ℕ) (c : Fin N → ℝ), δ * ∑ i : Fin N, |c i| ≤ ‖∑ i : Fin N, c i • u (φ i)‖ := by
  classical
  let S := {f : StrongDual ℂ F // ‖f‖ ≤ 1}
  let A (p : ℚ) (n : ℕ) : Set S := {f : S | Complex.re ((f : StrongDual ℂ F) (u n)) < p}
  let Bset (q : ℚ) (n : ℕ) : Set S := {f : S | (q : ℝ) < Complex.re ((f : StrongDual ℂ F) (u n))}
  obtain ⟨p, q, hpq, M, hMinf, hM⟩ := exists_rat_pair_nonconvergent hbound hno
  let ψ : ℕ → ℕ := Nat.nth (· ∈ M)
  have hψ_strict : StrictMono ψ := Nat.nth_strictMono hMinf
  have hnonconv : ∀ K : Set ℕ, K.Infinite →
      ¬ IsPairConvergentOn (fun k ↦ A p (ψ k)) (fun k ↦ Bset q (ψ k)) Set.univ K := by
    intro K hK hconv
    apply hM (ψ '' K) (by rintro _ ⟨k, -, rfl⟩; exact Nat.nth_mem_of_infinite hMinf k)
      (hK.image hψ_strict.injective.injOn)
    intro f _
    exact (hconv f (mem_univ _)).imp
      (fun h ↦ (h.image ψ).subset (by rintro _ ⟨⟨k, hkK, rfl⟩, hkA⟩; exact ⟨k, ⟨hkK, hkA⟩, rfl⟩))
      (fun h ↦ (h.image ψ).subset (by rintro _ ⟨⟨k, hkK, rfl⟩, hkB⟩; exact ⟨k, ⟨hkK, hkB⟩, rfl⟩))
  obtain ⟨σ, hσ_strict, hσ_indep⟩ := rosenthal_combinatorial_lemma
    (fun k ↦ A p (ψ k)) (fun k ↦ Bset q (ψ k)) hnonconv
  let φ : ℕ → ℕ := ψ ∘ σ
  let δ : ℝ := ((q : ℝ) - p) / 2
  have hδ : 0 < δ := div_pos (sub_pos.2 (by exact_mod_cast hpq)) zero_lt_two
  refine ⟨φ, hψ_strict.comp hσ_strict, δ, hδ, fun N c ↦ ?_⟩
  let I₀ : Finset (Fin N) := Finset.univ.filter fun i ↦ 0 ≤ c i
  let J₀ : Finset (Fin N) := Finset.univ.filter fun i ↦ c i < 0
  have hIJ : Disjoint (I₀.image Fin.val) (J₀.image Fin.val) :=
    Finset.disjoint_left.2 fun k hkI hkJ ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hkI
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hkJ
    have : i = j := Fin.ext hij.symm
    subst this; linarith [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
  obtain ⟨f₁, hf₁⟩ := hσ_indep (J₀.image Fin.val) (I₀.image Fin.val) hIJ.symm
  obtain ⟨f₂, hf₂⟩ := hσ_indep (I₀.image Fin.val) (J₀.image Fin.val) hIJ
  let z : F := ∑ i : Fin N, c i • u (φ i)
  let Psum : ℝ := ∑ i ∈ I₀, c i
  let Qsum : ℝ := ∑ j ∈ J₀, (-c j)
  have hnot_filter : Finset.univ.filter (fun i : Fin N ↦ ¬ 0 ≤ c i) = J₀ := by
    ext i; simp [J₀, not_le]
  have hsum_abs : ∑ i : Fin N, |c i| = Psum + Qsum := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ 0 ≤ c i)
      (fun i ↦ |c i|)
    rw [hnot_filter] at hsplit
    rw [← hsplit, Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.1 hi).2,
      Finset.sum_congr rfl fun j hj ↦ abs_of_neg (Finset.mem_filter.1 hj).2]
  have hsum_eval (g : StrongDual ℂ F) :
      Complex.re (g z) = ∑ i ∈ I₀, c i * Complex.re (g (u (φ i))) +
        ∑ j ∈ J₀, c j * Complex.re (g (u (φ j))) := by
    have hre_smul (r : ℝ) (y : F) : Complex.re (g (r • y)) = r * Complex.re (g y) := by
      rw [g.map_smul_of_tower r y, Complex.real_smul, Complex.re_ofReal_mul]
    simp only [z, map_sum, Complex.re_sum, hre_smul]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ 0 ≤ c i)
      (fun i ↦ c i * Complex.re (g (u (φ i))))
    rw [hnot_filter] at hsplit; exact hsplit.symm
  have hre_norm (f : S) : |Complex.re ((f : StrongDual ℂ F) z)| ≤ ‖z‖ :=
    (Complex.abs_re_le_norm _).trans (((f : StrongDual ℂ F).le_opNorm z).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right f.property (norm_nonneg z)))
  have hlow₁ : (q : ℝ) * Psum - (p : ℝ) * Qsum ≤ ‖z‖ := by
    have h1 : (q : ℝ) * Psum ≤ ∑ i ∈ I₀, c i * Complex.re ((f₁ : StrongDual ℂ F) (u (φ i))) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_comm (q : ℝ) (c i)]
      exact mul_le_mul_of_nonneg_left
        (show (q : ℝ) < Complex.re ((f₁ : StrongDual ℂ F) (u (φ i))) from
          mem_iInter₂.1 hf₁.2 i (Finset.mem_image_of_mem _ hi)).le (Finset.mem_filter.1 hi).2
    have h2 : -((p : ℝ) * Qsum) ≤
        ∑ j ∈ J₀, c j * Complex.re ((f₁ : StrongDual ℂ F) (u (φ j))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hc : c j < 0 := (Finset.mem_filter.1 hj).2
      have hlt : Complex.re ((f₁ : StrongDual ℂ F) (u (φ j))) < p :=
        mem_iInter₂.1 hf₁.1 j (Finset.mem_image_of_mem _ hj)
      nlinarith
    linarith [(le_abs_self _).trans (hre_norm f₁), hsum_eval (f₁ : StrongDual ℂ F)]
  have hlow₂ : (q : ℝ) * Qsum - (p : ℝ) * Psum ≤ ‖z‖ := by
    have h1 : ∑ i ∈ I₀, c i * Complex.re ((f₂ : StrongDual ℂ F) (u (φ i))) ≤
        (p : ℝ) * Psum := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_comm (p : ℝ) (c i)]
      exact mul_le_mul_of_nonneg_left
        (show Complex.re ((f₂ : StrongDual ℂ F) (u (φ i))) < p from
          mem_iInter₂.1 hf₂.1 i (Finset.mem_image_of_mem _ hi)).le (Finset.mem_filter.1 hi).2
    have h2 : ∑ j ∈ J₀, c j * Complex.re ((f₂ : StrongDual ℂ F) (u (φ j))) ≤
        -((q : ℝ) * Qsum) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hc : c j < 0 := (Finset.mem_filter.1 hj).2
      have hgt : (q : ℝ) < Complex.re ((f₂ : StrongDual ℂ F) (u (φ j))) :=
        mem_iInter₂.1 hf₂.2 j (Finset.mem_image_of_mem _ hj)
      nlinarith
    linarith [(neg_le_abs _).trans (hre_norm f₂), hsum_eval (f₂ : StrongDual ℂ F)]
  calc δ * ∑ i : Fin N, |c i|
      = (((q : ℝ) * Psum - (p : ℝ) * Qsum) + ((q : ℝ) * Qsum - (p : ℝ) * Psum)) / 2 := by
        rw [hsum_abs]; dsimp [δ]; ring
    _ ≤ (‖z‖ + ‖z‖) / 2 := by linarith
    _ = ‖z‖ := by ring

/-- **Rosenthal's $\ell_1$ dichotomy**: every bounded sequence in a complex seminormed space
either has a weakly Cauchy subsequence or has a subsequence satisfying a uniform real $\ell_1$
lower bound. -/
theorem rosenthal_l1_dichotomy {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    {u : ℕ → F} (hbound : Bornology.IsBounded (range u)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ)) ∨
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0,
        ∀ (N : ℕ) (c : Fin N → ℝ), δ * ∑ i : Fin N, |c i| ≤ ‖∑ i : Fin N, c i • u (φ i)‖) := by
  by_cases h : ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ)
  · exact Or.inl h
  · exact Or.inr (exists_strictMono_real_l1_bound_of_not_exists_isWeaklyCauchy hbound h)

end RealL1Dichotomy

section ConvexBalancedHull

private theorem isBounded_closure_convexHull_balancedHull {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {s : Set F} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (closure (convexHull ℝ (balancedHull ℂ s))) := by
  obtain ⟨R, hR0, hR⟩ := hs.exists_pos_norm_le
  have hbal : Balanced ℂ (closedBall (0 : F) R) := fun r hr y ⟨x, hx, hxy⟩ ↦ by
    subst hxy; rw [mem_closedBall_zero_iff, norm_smul]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg x)).trans
      (by simpa [one_mul] using
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) zero_le_one)
  exact isBounded_closedBall.subset (closure_minimal (convexHull_min
    (hbal.balancedHull_subset_of_subset fun _ hx ↦ mem_closedBall_zero_iff.2 (hR _ hx))
    (convex_closedBall 0 R)) isClosed_closedBall)

private theorem totallyBounded_of_forall_subseq_cauchy {α : Type*} [PseudoMetricSpace α]
    {s : Set α}
    (hs : ∀ u : ℕ → α, (∀ n, u n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)) :
    TotallyBounded s := by
  classical
  by_contra hnot; rw [Metric.totallyBounded_iff] at hnot; push Not at hnot
  obtain ⟨ε, hε, hcov⟩ := hnot
  have hstep : ∀ t : Finset α, ∃ y ∈ s, ∀ x ∈ t, ε ≤ dist y x := fun t ↦ by
    obtain ⟨y, hys, hy_not⟩ := not_subset.1 fun h ↦ hcov t t.finite_toSet h
    exact ⟨y, hys, fun x hx ↦ not_lt.1 fun hlt ↦
      hy_not (mem_iUnion₂.2 ⟨x, hx, by simpa [dist_comm] using hlt⟩)⟩
  let u : ℕ → α := WellFounded.fix Nat.lt_wfRel.wf fun n ih ↦
    (hstep (Finset.univ.image fun i : Fin n ↦ ih i.val i.isLt)).choose
  have hu (n : ℕ) : u n ∈ s := by
    dsimp only [u]; rw [WellFounded.fix_eq]; exact (hstep _).choose_spec.1
  have hdist {m n : ℕ} (hmn : m < n) : ε ≤ dist (u n) (u m) := by
    conv_rhs => dsimp only [u]; rw [WellFounded.fix_eq]
    exact (hstep _).choose_spec.2 (u m) (Finset.mem_image.2 ⟨⟨m, hmn⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨φ, hφ, hcauchy⟩ := hs u hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy ε hε
  have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
  dsimp only [Function.comp_apply] at hlt
  linarith [hlt, hdist (hφ (Nat.lt_succ_self N))]

private theorem exists_weakDual_ball_re_eq_of_l1_bound {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℂ F₀] {w : ℕ → F₀} {δ : ℝ} (hδ : 0 < δ)
    (hl1 : ∀ (N : ℕ) (c : Fin N → ℝ), δ * ∑ i : Fin N, |c i| ≤ ‖∑ i : Fin N, c i • w i‖)
    (N : ℕ) (ε : Fin N → Bool) :
    ∃ y : WeakDual ℂ F₀,
      y ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ F₀) 1 ∧
        ∀ i : Fin N, Complex.re (y (w i)) = if ε i then δ else -δ := by
  let : NormedSpace ℝ F₀ := NormedSpace.restrictScalars ℝ ℂ F₀
  let : IsScalarTower ℝ ℂ F₀ := RestrictScalars.isScalarTower ℝ ℂ F₀
  have hli : LinearIndependent ℝ (fun i : Fin N ↦ w i) :=
    Fintype.linearIndependent_iff.2 fun c hc i ↦ by
      have hsum0 : ∑ j : Fin N, |c j| = 0 := le_antisymm
        (by nlinarith [show δ * ∑ j : Fin N, |c j| ≤ 0 from by simpa [hc] using hl1 N c])
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ abs_nonneg (c j))).1 hsum0 i (Finset.mem_univ i))
  let b := Module.Basis.span hli
  let W := Submodule.span ℝ (range fun i : Fin N ↦ w i)
  let σ (i : Fin N) : ℝ := if ε i then δ else -δ
  let φ₀ : W →ₗ[ℝ] ℝ := b.constr ℝ σ
  have hφ₀_bound (z : W) : ‖φ₀ z‖ ≤ 1 * ‖z‖ := by
    let c : Fin N → ℝ := b.repr z
    have hz_eq : (z : F₀) = ∑ i : Fin N, c i • w i := by
      simpa [c, b, Module.Basis.span_apply] using (congrArg Subtype.val (b.sum_repr z)).symm
    have hval : φ₀ z = ∑ i : Fin N, c i * σ i := by
      calc φ₀ z = φ₀ (∑ i : Fin N, c i • b i) := by rw [b.sum_repr]
        _ = ∑ i : Fin N, c i * σ i := by simp [φ₀, b.constr_basis]
    rw [one_mul, Real.norm_eq_abs, hval]
    calc |∑ i : Fin N, c i * σ i| ≤ ∑ i : Fin N, |c i * σ i| := Finset.abs_sum_le_sum_abs _ _
      _ = δ * ∑ i : Fin N, |c i| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hσ_abs : |σ i| = δ := by cases h : ε i <;> simp [σ, h, abs_of_pos hδ]
          rw [abs_mul, hσ_abs, mul_comm]
      _ ≤ ‖∑ i : Fin N, c i • w i‖ := hl1 N c
      _ = ‖z‖ := by rw [← hz_eq]; rfl
  obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq W (φ₀.mkContinuous 1 hφ₀_bound)
  let y : StrongDual ℂ F₀ := ψ.extendRCLike
  have hy_norm : ‖y‖ ≤ 1 := by
    dsimp [y]; rw [StrongDual.norm_extendRCLike, hψ_norm]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine ⟨StrongDual.toWeakDual y, by simpa using hy_norm, fun i ↦ ?_⟩
  have hre : Complex.re (y (w i)) = ψ (w i) := by
    rw [← RCLike.re_to_complex]; exact StrongDual.re_extendRCLike_apply ψ (w i)
  have hmem : w i ∈ W := Submodule.subset_span (mem_range_self i)
  have hψw : ψ (w i) = φ₀ ⟨w i, hmem⟩ := by
    simpa [LinearMap.mkContinuous_apply] using hψ_ext ⟨w i, hmem⟩
  change Complex.re (y (w i)) = σ i
  rw [hre, hψw, ← Module.Basis.span_apply hli i]
  exact b.constr_basis ℝ σ i

private theorem exists_probMeasure_pullback_infinitePi {L : Type*} [TopologicalSpace L]
    [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L] (π : L → ℕ → Bool)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (ν₀ : MeasureTheory.Measure Bool) [MeasureTheory.IsProbabilityMeasure ν₀] :
    ∃ μ : MeasureTheory.Measure L, MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ g : C(ℕ → Bool, ℝ),
        ∫ y, g (π y) ∂μ = ∫ ω, g ω ∂(MeasureTheory.Measure.infinitePi fun _ ↦ ν₀) := by
  let ν : MeasureTheory.Measure (ℕ → Bool) := MeasureTheory.Measure.infinitePi (fun _ ↦ ν₀)
  let πC : C(L, ℕ → Bool) := ⟨π, hπ_cont⟩
  let πComp : C(ℕ → Bool, ℝ) →ₗᵢ[ℝ] C(L, ℝ) :=
    { toFun g := g.comp πC
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' g := le_antisymm
        ((ContinuousMap.norm_le _ (norm_nonneg g)).2 fun y ↦ ContinuousMap.norm_coe_le_norm g (π y))
        ((ContinuousMap.norm_le _ (norm_nonneg (g.comp πC))).2 fun ω ↦ by
          obtain ⟨y, rfl⟩ := hπ_surj ω; exact ContinuousMap.norm_coe_le_norm (g.comp πC) y) }
  let Λ₀_lm : C(ℕ → Bool, ℝ) →ₗ[ℝ] ℝ :=
    { toFun g := ∫ ω, g ω ∂ν
      map_add' g₁ g₂ := MeasureTheory.integral_add
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₁))
        (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₂))
      map_smul' r g := MeasureTheory.integral_smul r g }
  let Λ₀ : StrongDual ℝ C(ℕ → Bool, ℝ) := Λ₀_lm.mkContinuous 1 fun g ↦ by
    rw [one_mul, Real.norm_eq_abs]
    calc |∫ ω, g ω ∂ν| ≤ ∫ ω, |g ω| ∂ν := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _, ‖g‖ ∂ν := MeasureTheory.integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (MeasureTheory.integrable_const _)
          (Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm g ω)
      _ = ‖g‖ := by simp [ν]
  have hΛ₀_norm : ‖Λ₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := πComp.exists_extension_norm_eq Λ₀
  have hΛ_apply (g : C(ℕ → Bool, ℝ)) : Λ (g.comp πC) = ∫ ω, g ω ∂ν :=
    ContinuousLinearMap.ext_iff.1 hΛ_ext g
  have hΛ1 : Λ 1 = 1 := by simpa [πComp] using hΛ_apply 1
  have hΛ_pos : ∀ h : C(L, ℝ), 0 ≤ h → 0 ≤ Λ h := fun h hh ↦ by
    have hbound : ‖‖h‖ • (1 : C(L, ℝ)) - h‖ ≤ ‖h‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg h)).2 fun y ↦ by
        simp only [sub_apply, smul_apply, one_apply,
          smul_eq_mul, mul_one, Real.norm_eq_abs]
        have hy0 : 0 ≤ h y := hh y
        have hy1 : h y ≤ ‖h‖ := (le_abs_self (h y)).trans (ContinuousMap.norm_coe_le_norm h y)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hle : ‖h‖ - Λ h ≤ ‖h‖ :=
      calc ‖h‖ - Λ h = Λ (‖h‖ • 1 - h) := by simp [map_sub, map_smul, hΛ1]
        _ ≤ |Λ (‖h‖ • 1 - h)| := le_abs_self _
        _ ≤ ‖Λ‖ * ‖‖h‖ • (1 : C(L, ℝ)) - h‖ := Λ.le_opNorm _
        _ ≤ 1 * ‖h‖ := by gcongr; exact hΛ_norm.le.trans hΛ₀_norm
        _ = ‖h‖ := one_mul _
    linarith
  obtain ⟨μ, hμ_prob, _, hμ_int⟩ :=
    Λ.toLinearMap.exists_isProbabilityMeasure_integral_eq_div (by simp [hΛ1]) hΛ_pos
  refine ⟨μ, hμ_prob, fun g ↦ ?_⟩
  calc ∫ y, g (π y) ∂μ = ∫ y, (g.comp πC) y ∂μ := rfl
    _ = Λ (g.comp πC) := by rw [hμ_int (g.comp πC), ContinuousLinearMap.coe_coe, hΛ1, div_one]
    _ = ∫ ω, g ω ∂ν := hΛ_apply g

private theorem integral_bool_abs_diff_infinitePi {δ : ℝ} (hδ : 0 < δ)
    (ν₀ : MeasureTheory.Measure Bool) [MeasureTheory.IsProbabilityMeasure ν₀]
    (htrue : ν₀ {true} = 1 / 2) (hfalse : ν₀ {false} = 1 / 2) {j k : ℕ} (hjk : j ≠ k) :
    ∫ ω, |(if ω j then δ else -δ) - (if ω k then δ else -δ)|
      ∂(MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ ν₀) = δ := by
  let JK : Finset ℕ := {j, k}
  let S₁ : Set (ℕ → Bool) := Set.pi (JK : Set ℕ) fun i ↦ if i = j then {true} else {false}
  let S₂ : Set (ℕ → Bool) := Set.pi (JK : Set ℕ) fun i ↦ if i = j then {false} else {true}
  have hmS (b₁ b₂ : Bool) :
      MeasurableSet (Set.pi (JK : Set ℕ) fun i ↦ if i = j then {b₁} else {b₂}) :=
    MeasurableSet.pi JK.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete
  have hmem_pi (ω : ℕ → Bool) (b₁ b₂ : Bool) (hj : ω j = b₁) (hk : ω k = b₂) :
      ω ∈ Set.pi (JK : Set ℕ) fun i ↦ if i = j then {b₁} else {b₂} := fun i hi ↦ by
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hi) with rfl | hi'
    · simp [hj]
    · rw [Finset.mem_singleton.1 hi']; simp [hjk.symm, hk]
  have hj_JK : j ∈ (JK : Set ℕ) := by simp [JK]
  have hk_JK : k ∈ (JK : Set ℕ) := by simp [JK]
  have hg_sum : (fun ω : ℕ → Bool ↦ |(if ω j then δ else -δ) - (if ω k then δ else -δ)|) =
      fun ω ↦ S₁.indicator (fun _ ↦ 2 * δ) ω + S₂.indicator (fun _ ↦ 2 * δ) ω := by
    ext ω
    cases hjv : ω j <;> cases hkv : ω k
    · have h1 : ω ∉ S₁ := fun h ↦ by have := h j hj_JK; simp [hjv] at this
      have h2 : ω ∉ S₂ := fun h ↦ by have := h k hk_JK; simp [hjk.symm, hkv] at this
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : ω ∉ S₁ := fun h ↦ by have := h j hj_JK; simp [hjv] at this
      have h2 : ω ∈ S₂ := hmem_pi ω false true hjv hkv
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
        show (-δ - δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity : 0 < 2 * δ)]
    · have h1 : ω ∈ S₁ := hmem_pi ω true false hjv hkv
      have h2 : ω ∉ S₂ := fun h ↦ by have := h j hj_JK; simp [hjv] at this
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        show δ - -δ = 2 * δ by ring, abs_of_pos (by positivity : 0 < 2 * δ)]
    · have h1 : ω ∉ S₁ := fun h ↦ by have := h k hk_JK; simp [hjk.symm, hkv] at this
      have h2 : ω ∉ S₂ := fun h ↦ by have := h j hj_JK; simp [hjv] at this
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hν_pair (b₁ b₂ : Bool) :
      MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ ν₀)
        (Set.pi (JK : Set ℕ) fun i ↦ if i = j then {b₁} else {b₂}) = 1 / 4 := by
    rw [MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_pair hjk]
    have hb (b : Bool) : ν₀ {b} = 1 / 2 := by cases b <;> assumption
    simp only [hjk.symm, ↓reduceIte, hb, one_div]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  rw [hg_sum, MeasureTheory.integral_add
    ((MeasureTheory.integrable_const (2 * δ)).indicator (hmS true false))
    ((MeasureTheory.integrable_const (2 * δ)).indicator (hmS false true)),
    MeasureTheory.integral_indicator (hmS true false),
    MeasureTheory.integral_indicator (hmS false true),
    MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
    smul_eq_mul, smul_eq_mul, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    hν_pair true false, hν_pair false true]
  norm_num; ring

private theorem exists_weakDual_sign_pullback {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℂ F₀] {w : ℕ → F₀} {δ : ℝ} (hδ : 0 < δ)
    (hl1 : ∀ (N : ℕ) (c : Fin N → ℝ), δ * ∑ i : Fin N, |c i| ≤ ‖∑ i : Fin N, c i • w i‖) :
    ∃ (L : Set (WeakDual ℂ F₀)) (π : L → ℕ → Bool),
      L ⊆ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ F₀) 1 ∧ IsCompact L ∧
        Continuous π ∧ Function.Surjective π ∧
        ∀ (y : L) (r : ℕ), Complex.re ((y : WeakDual ℂ F₀) (w r)) = if π y r then δ else -δ := by
  let K : Set (WeakDual ℂ F₀) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ F₀) 1
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall 0 1
  let L : Set (WeakDual ℂ F₀) :=
    {y ∈ K | ∀ k : ℕ, Complex.re (y (w k)) = -δ ∨ Complex.re (y (w k)) = δ}
  have hL_sub : L ⊆ K := fun _ hy ↦ hy.1
  have hclosed_eq (k : ℕ) (v : ℝ) : IsClosed {y : WeakDual ℂ F₀ | Complex.re (y (w k)) = v} :=
    isClosed_eq (Complex.continuous_re.comp (WeakDual.continuous_eval continuous_id (w k)))
      continuous_const
  have hL_closed : IsClosed L := by
    dsimp only [L, K]; rw [Set.ofPred_and]
    refine (WeakDual.isClosed_closedBall (0 : StrongDual ℂ F₀) 1).inter ?_
    rw [show {y : WeakDual ℂ F₀ | ∀ k : ℕ, Complex.re (y (w k)) = -δ ∨ Complex.re (y (w k)) = δ} =
        ⋂ k : ℕ, ({y : WeakDual ℂ F₀ | Complex.re (y (w k)) = -δ} ∪
          {y : WeakDual ℂ F₀ | Complex.re (y (w k)) = δ}) by ext; simp [mem_iInter]]
    exact isClosed_iInter fun k ↦ (hclosed_eq k (-δ)).union (hclosed_eq k δ)
  have hL_compact : IsCompact L := hK_compact.of_isClosed_subset hL_closed hL_sub
  let π : L → (ℕ → Bool) := fun y k ↦ decide (Complex.re ((y : WeakDual ℂ F₀) (w k)) = δ)
  have hπ_cont : Continuous π := continuous_pi fun k ↦ continuous_discrete_rng.2 fun b ↦ by
    have hcl (v : ℝ) : IsClosed {y : L | Complex.re ((y : WeakDual ℂ F₀) (w k)) = v} :=
      (hclosed_eq k v).preimage continuous_subtypeVal
    have hpre_true : (fun y : L ↦ π y k) ⁻¹' {true} =
        {y : L | Complex.re ((y : WeakDual ℂ F₀) (w k)) = δ} := by ext y; simp [π]
    have hpre_false : (fun y : L ↦ π y k) ⁻¹' {false} =
        {y : L | Complex.re ((y : WeakDual ℂ F₀) (w k)) = -δ} := by
      ext y; simp only [mem_preimage, mem_singleton_iff, π, decide_eq_false_iff_not, mem_ofPred_eq]
      rcases y.property.2 k with h | h
      · exact ⟨fun _ ↦ h, fun _ ↦ by linarith⟩
      · exact ⟨fun hne ↦ absurd h hne, fun _ ↦ by linarith⟩
    cases b
    · rw [show (fun y : L ↦ π y k) ⁻¹' {false} = ((fun y : L ↦ π y k) ⁻¹' {true})ᶜ by ext; simp,
        hpre_true]; exact (hcl δ).isOpen_compl
    · rw [show (fun y : L ↦ π y k) ⁻¹' {true} = ((fun y : L ↦ π y k) ⁻¹' {false})ᶜ by ext; simp,
        hpre_false]; exact (hcl (-δ)).isOpen_compl
  have hπ_surj : Function.Surjective π := fun ε ↦ by
    let C (N : ℕ) : Set (WeakDual ℂ F₀) :=
      {y ∈ K | ∀ k : ℕ, k < N → Complex.re (y (w k)) = if ε k then δ else -δ}
    have hC_closed (N : ℕ) : IsClosed (C N) := by
      dsimp only [C, K]; rw [Set.ofPred_and]
      refine (WeakDual.isClosed_closedBall (0 : StrongDual ℂ F₀) 1).inter ?_
      rw [show {y : WeakDual ℂ F₀ | ∀ k : ℕ, k < N →
            Complex.re (y (w k)) = if ε k then δ else -δ} =
          ⋂ k : Fin N, {y : WeakDual ℂ F₀ | Complex.re (y (w k)) = if ε k then δ else -δ} by
        ext; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h k ↦ h k.val k.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩]
      exact isClosed_iInter fun k ↦ hclosed_eq k (if ε k then δ else -δ)
    obtain ⟨y, hy_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun m y hy ↦ ⟨hy.1, fun k hk ↦ hy.2 k (hk.trans_le (Nat.le_succ m))⟩)
      (fun N ↦ by
        obtain ⟨y, hyK, hy_eq⟩ := exists_weakDual_ball_re_eq_of_l1_bound hδ hl1 N (fun i ↦ ε i)
        exact ⟨y, hyK, fun k hk ↦ hy_eq ⟨k, hk⟩⟩)
      (hK_compact.of_isClosed_subset (hC_closed 0) (fun _ hy ↦ hy.1)) hC_closed
    have hy_all (k : ℕ) : Complex.re (y (w k)) = if ε k then δ else -δ :=
      (mem_iInter.1 hy_inter (k + 1)).2 k (Nat.lt_succ_self k)
    refine ⟨⟨y, (mem_iInter.1 hy_inter 0).1, fun k ↦ by cases h : ε k <;> simp [hy_all k, h]⟩,
      funext fun k ↦ ?_⟩
    cases h : ε k
    · simp only [π, hy_all k, h, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; linarith
    · simp [π, hy_all k, h]
  refine ⟨L, π, hL_sub, hL_compact, hπ_cont, hπ_surj, fun y r ↦ ?_⟩
  rcases y.property.2 r with h | h
  · have hf : π y r = false := decide_eq_false (by linarith); simp [hf, h]
  · have ht : π y r = true := decide_eq_true h; simp [ht, h]

private theorem false_of_l1_bound_and_totallyBounded_eval {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℂ F₀] {w : ℕ → F₀} {s₀' : Set F₀}
    (hw_hull : ∀ k, w k ∈ convexHull ℝ (balancedHull ℂ s₀')) {δ : ℝ} (hδ : 0 < δ)
    (hl1 : ∀ (N : ℕ) (c : Fin N → ℝ), δ * ∑ i : Fin N, |c i| ≤ ‖∑ i : Fin N, c i • w i‖)
    (hros : ∀ u : ℕ → F₀, (∀ n, u n ∈ s₀' ∪ Complex.I • s₀') →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ))
    {B₀ : ℝ} (hB₀ : ∀ x ∈ s₀' ∪ Complex.I • s₀', ‖x‖ ≤ B₀) : False := by
  classical
  obtain ⟨L, π, hL_sub, hL_compact, hπ_cont, hπ_surj, hy_coord⟩ :=
    exists_weakDual_sign_pullback hδ hl1
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL_compact
  let ν₀ : MeasureTheory.Measure Bool :=
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac true
  have hν₀_prob : MeasureTheory.IsProbabilityMeasure ν₀ :=
    ⟨by simp only [ν₀, add_apply, smul_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  obtain ⟨μ, _, hμ_pullback⟩ := exists_probMeasure_pullback_infinitePi π hπ_cont hπ_surj ν₀
  let : NormedSpace ℝ F₀ := NormedSpace.restrictScalars ℝ ℂ F₀
  let : IsScalarTower ℝ ℂ F₀ := RestrictScalars.isScalarTower ℝ ℂ F₀
  have hre_bound (y : L) (x : F₀) {C : ℝ} (hx : ‖x‖ ≤ C) :
      ‖Complex.re ((y : WeakDual ℂ F₀) x)‖ ≤ C :=
    calc ‖Complex.re ((y : WeakDual ℂ F₀) x)‖
        ≤ ‖(y : WeakDual ℂ F₀) x‖ := by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      _ ≤ ‖WeakDual.toStrongDual (y : WeakDual ℂ F₀)‖ * ‖x‖ :=
          (WeakDual.toStrongDual (y : WeakDual ℂ F₀)).le_opNorm x
      _ ≤ 1 * C := mul_le_mul (mem_closedBall_zero_iff.1 (hL_sub y.property)) hx (norm_nonneg x)
          zero_le_one
      _ = C := one_mul C
  let evalReLM : F₀ →ₗ[ℝ] C(L, ℝ) :=
    { toFun x :=
        { toFun y := Complex.re ((y : WeakDual ℂ F₀) x)
          continuous_toFun :=
            Complex.continuous_re.comp (WeakDual.continuous_eval continuous_subtypeVal x) }
      map_add' _ _ := by ext; simp
      map_smul' r x := by
        ext y; simp only [ContinuousMap.coe_mk, RingHom.id_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [show r • x = (r : ℂ) • x from rfl, map_smul, smul_eq_mul, Complex.re_ofReal_mul] }
  let evalRe : F₀ →L[ℝ] C(L, ℝ) := evalReLM.mkContinuous 1 fun x ↦ by
    rw [one_mul]; refine (ContinuousMap.norm_le (evalReLM x) (norm_nonneg x)).2 fun y ↦ ?_
    change ‖Complex.re ((y : WeakDual ℂ F₀) x)‖ ≤ ‖x‖; exact hre_bound y x le_rfl
  let Ψ : F₀ →L[ℝ] MeasureTheory.Lp ℝ 1 μ := (ContinuousMap.toLp 1 μ ℝ).comp evalRe
  have hΨ_dist (j k : ℕ) (hjk : j ≠ k) : dist (Ψ (w j)) (Ψ (w k)) = δ := by
    rw [dist_eq_norm, ← Ψ.map_sub, MeasureTheory.L1.norm_eq_integral_norm]
    have hcoe : (⇑(Ψ (w j - w k)) : L → ℝ) =ᵐ[μ] fun y ↦
        Complex.re ((y : WeakDual ℂ F₀) (w j)) - Complex.re ((y : WeakDual ℂ F₀) (w k)) :=
      (ContinuousMap.coeFn_toLp μ (evalRe (w j - w k))).trans (.of_eq (funext fun y ↦ by
        simp [evalRe, evalReLM]))
    rw [MeasureTheory.integral_congr_ae (hcoe.mono fun y hy ↦ congrArg norm hy)]
    let f_bool (b : Bool) : ℝ := if b then δ else -δ
    let g : C(ℕ → Bool, ℝ) :=
      { toFun ω := |f_bool (ω j) - f_bool (ω k)|
        continuous_toFun := ((continuous_of_discreteTopology (f := f_bool)).comp
          (continuous_apply j)).sub ((continuous_of_discreteTopology (f := f_bool)).comp
          (continuous_apply k)) |>.abs }
    have hcongr : (fun y : L ↦ ‖Complex.re ((y : WeakDual ℂ F₀) (w j)) -
        Complex.re ((y : WeakDual ℂ F₀) (w k))‖) = fun y ↦ g (π y) := by
      ext y; simp [g, Real.norm_eq_abs, hy_coord y j, hy_coord y k, f_bool]
    rw [hcongr, hμ_pullback g]
    exact integral_bool_abs_diff_infinitePi hδ ν₀ (by simp [ν₀]) (by simp [ν₀]) hjk
  have hT_tb : TotallyBounded (Ψ '' (s₀' ∪ Complex.I • s₀')) := by
    refine totallyBounded_of_forall_subseq_cauchy fun f hf ↦ ?_
    choose a ha haf using hf; obtain ⟨ψ, hψ, hwc⟩ := hros a ha
    have hpt (y : L) : ∃ g_y : ℝ,
        Tendsto (fun n ↦ Complex.re ((y : WeakDual ℂ F₀) (a (ψ n)))) atTop (𝓝 g_y) :=
      cauchySeq_tendsto_of_complete (Complex.reCLM.uniformContinuous.comp_cauchySeq
        (hwc (WeakDual.toStrongDual (y : WeakDual ℂ F₀))))
    choose g hg using hpt
    have hg_meas : MeasureTheory.AEStronglyMeasurable g μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (evalRe (a (ψ n))).continuous.aestronglyMeasurable) (Eventually.of_forall hg)
    have hg_bound (y : L) : ‖g y‖ ≤ B₀ :=
      le_of_tendsto (hg y).norm (Eventually.of_forall fun n ↦ hre_bound y _ (hB₀ _ (ha (ψ n))))
    have hg_mem : MeasureTheory.MemLp g 1 μ :=
      MeasureTheory.MemLp.of_bound hg_meas B₀ (Eventually.of_forall hg_bound)
    have hdom : Tendsto (fun n ↦ ∫ y, ‖Complex.re ((y : WeakDual ℂ F₀) (a (ψ n))) - g y‖ ∂μ)
        atTop (𝓝 0) := by
      have hdom' := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : L ↦ 2 * B₀)
        (F := fun n (y : L) ↦ ‖Complex.re ((y : WeakDual ℂ F₀) (a (ψ n))) - g y‖)
        (fun n ↦ ((evalRe (a (ψ n))).continuous.aestronglyMeasurable.sub hg_meas).norm)
        (MeasureTheory.integrable_const _)
        (fun n ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_norm]
          exact (norm_sub_le _ _).trans
            (by linarith [hre_bound y _ (hB₀ _ (ha (ψ n))), hg_bound y]))
        (Eventually.of_forall fun y ↦ by simpa using ((hg y).sub_const (g y)).norm)
      rwa [MeasureTheory.integral_zero] at hdom'
    have hLp_lim : Tendsto (fun n ↦ f (ψ n)) atTop (𝓝 (hg_mem.toLp g)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hdist_eq (n : ℕ) : dist (f (ψ n)) (hg_mem.toLp g) =
          ∫ y, ‖Complex.re ((y : WeakDual ℂ F₀) (a (ψ n))) - g y‖ ∂μ := by
        rw [← haf (ψ n), dist_eq_norm, MeasureTheory.L1.norm_eq_integral_norm]
        exact MeasureTheory.integral_congr_ae
          (((MeasureTheory.Lp.coeFn_sub _ _).trans
            ((ContinuousMap.coeFn_toLp μ (evalRe (a (ψ n)))).sub
              hg_mem.coeFn_toLp)).mono fun y hy ↦ congrArg norm hy)
      simpa only [hdist_eq] using hdom
    exact ⟨ψ, hψ, hLp_lim.cauchySeq⟩
  have hbal_tb : TotallyBounded (Ψ '' balancedHull ℂ s₀') := by
    let Φ : ℂ × MeasureTheory.Lp ℝ 1 μ × MeasureTheory.Lp ℝ 1 μ → MeasureTheory.Lp ℝ 1 μ :=
      fun p ↦ p.1.re • p.2.1 + p.1.im • p.2.2
    have hT_comp : IsCompact (closure (Ψ '' (s₀' ∪ Complex.I • s₀'))) :=
      hT_tb.closure.isCompact_of_isClosed isClosed_closure
    refine (((isCompact_closedBall (0 : ℂ) 1).prod (hT_comp.prod hT_comp)).image
      (by fun_prop : Continuous Φ)).totallyBounded.subset ?_
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨z, hz, a, ha, rfl⟩ := mem_balancedHull_iff.1 hx
    have hsplit : z • a = z.re • a + z.im • (Complex.I • a) := by
      conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
      simp
    refine ⟨(z, Ψ a, Ψ (Complex.I • a)), ⟨mem_closedBall_zero_iff.2 hz,
      subset_closure (mem_image_of_mem _ (Or.inl ha)),
      subset_closure (mem_image_of_mem _ (Or.inr ⟨a, ha, rfl⟩))⟩, by simp [Φ, hsplit]⟩
  have hch_tb : TotallyBounded (Ψ '' convexHull ℝ (balancedHull ℂ s₀')) := by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.image_convexHull]; exact hbal_tb.convexHull
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.1 hch_tb) (δ / 2) (by positivity)
  have hmem (k : ℕ) : ∃ x ∈ t, Ψ (w k) ∈ ball x (δ / 2) := by
    simpa only [mem_iUnion₂, exists_prop] using ht_cov (mem_image_of_mem Ψ (hw_hull k))
  choose center hcenter_mem hcenter_ball using hmem
  have : Finite t := ht_fin.to_subtype
  obtain ⟨⟨c₀, hc₀⟩, hc₀_inf⟩ :=
    Finite.exists_infinite_fiber (fun k : ℕ ↦ (⟨center k, hcenter_mem k⟩ : t))
  obtain ⟨j, hj⟩ := hc₀_inf.nonempty
  obtain ⟨k, hk, hlt⟩ := (Set.infinite_coe_iff.1 hc₀_inf).exists_gt j
  have hcj : center j = c₀ := congrArg Subtype.val hj
  have hck : center k = c₀ := congrArg Subtype.val hk
  linarith [dist_triangle_right (Ψ (w j)) (Ψ (w k)) c₀,
    mem_ball.1 (hcj ▸ hcenter_ball j), mem_ball.1 (hck ▸ hcenter_ball k), hΨ_dist j k hlt.ne]

/-- The closed balanced convex hull of a Rosenthal set in a complex normed space is Rosenthal. -/
theorem IsRosenthalSet.closure_convexHull_balancedHull {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {s : Set F} (hs : IsRosenthalSet s) :
    IsRosenthalSet (_root_.closure (convexHull ℝ (balancedHull ℂ s))) := by
  classical
  suffices hch : IsRosenthalSet (convexHull ℝ (balancedHull ℂ s)) from IsRosenthalSet.closure hch
  have hbound : Bornology.IsBounded (convexHull ℝ (balancedHull ℂ s)) :=
    (isBounded_closure_convexHull_balancedHull hs.1).subset subset_closure
  refine ⟨hbound, fun v hv ↦ ?_⟩
  by_contra hno
  obtain ⟨φ, -, δ, hδ, hl1⟩ := exists_strictMono_real_l1_bound_of_not_exists_isWeaklyCauchy
    (hbound.subset (range_subset_iff.2 hv)) hno
  let w : ℕ → F := v ∘ φ
  have hex_fin (k : ℕ) : ∃ T : Finset F, (T : Set F) ⊆ s ∧
      w k ∈ convexHull ℝ (balancedHull ℂ (T : Set F)) := by
    have hwk := hv (φ k); rw [convexHull_eq_union_convexHull_finite_subsets] at hwk
    simp only [mem_iUnion] at hwk; obtain ⟨t, ht_sub, hwk_t⟩ := hwk
    have hy_ex (y : t) : ∃ a ∈ s, ∃ r : ℂ, ‖r‖ ≤ 1 ∧ r • a = y := by
      obtain ⟨r, hr, a, ha, hya⟩ := mem_balancedHull_iff.1 (ht_sub y.property)
      exact ⟨a, ha, r, hr, hya⟩
    choose a ha r hr hyeq using hy_ex
    refine ⟨t.attach.image a, fun x hx ↦ ?_, convexHull_mono (fun y hy ↦ ?_) hwk_t⟩
    · simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists] at hx
      obtain ⟨z, hz, rfl⟩ := hx; exact ha ⟨z, hz⟩
    · rw [mem_balancedHull_iff]
      exact ⟨r ⟨y, hy⟩, hr ⟨y, hy⟩, a ⟨y, hy⟩,
        Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_attach t ⟨y, hy⟩)), hyeq ⟨y, hy⟩⟩
  choose T hTs hwT using hex_fin
  let s₀ : Set F := ⋃ k : ℕ, (T k : Set F)
  have hs₀_sub : s₀ ⊆ s := iUnion_subset hTs
  have hw_s₀ (k : ℕ) : w k ∈ convexHull ℝ (balancedHull ℂ s₀) :=
    convexHull_mono (balancedHull_mono (subset_iUnion (fun k ↦ (T k : Set F)) k)) (hwT k)
  let F₀ : Submodule ℂ F := (Submodule.span ℂ s₀).topologicalClosure
  have hs₀_F₀ : s₀ ⊆ (F₀ : Set F) := Submodule.subset_span.trans (Submodule.le_topologicalClosure _)
  have hF₀_bal : Balanced ℂ (F₀ : Set F) := fun r _ _ ⟨x, hx, hxy⟩ ↦ hxy ▸ F₀.smul_mem r hx
  have hw_F₀ (k : ℕ) : w k ∈ F₀ :=
    (convexHull_min (hF₀_bal.balancedHull_subset_of_subset hs₀_F₀)
      (F₀.restrictScalars ℝ).convex) (hw_s₀ k)
  let w₀ : ℕ → F₀ := fun k ↦ ⟨w k, hw_F₀ k⟩
  let s₀' : Set F₀ := F₀.subtype ⁻¹' s₀
  have hs₀'_img : F₀.subtype '' s₀' = s₀ := by
    ext x; simp only [s₀', mem_image, mem_preimage, Submodule.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hs₀_F₀ hx, hx⟩⟩
  have hw₀_hull (k : ℕ) : w₀ k ∈ convexHull ℝ (balancedHull ℂ s₀') := by
    have hbal_eq : F₀.subtype '' balancedHull ℂ s₀' = balancedHull ℂ s₀ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨r, hr, a, ha, rfl⟩ := mem_balancedHull_iff.1 hy
        exact mem_balancedHull_iff.2 ⟨r, hr, (a : F), hs₀'_img ▸ mem_image_of_mem _ ha, rfl⟩
      · intro z hz
        obtain ⟨r, hr, a, ha, rfl⟩ := mem_balancedHull_iff.1 hz
        exact ⟨r • ⟨a, hs₀_F₀ ha⟩, mem_balancedHull_iff.2 ⟨r, hr, ⟨a, hs₀_F₀ ha⟩, ha, rfl⟩, rfl⟩
    have hch_eq : F₀.subtype '' convexHull ℝ (balancedHull ℂ s₀') =
        convexHull ℝ (balancedHull ℂ s₀) := by
      rw [← LinearMap.coe_restrictScalars ℝ F₀.subtype, LinearMap.image_convexHull,
        LinearMap.coe_restrictScalars, hbal_eq]
    obtain ⟨z, hz, hzw⟩ := hch_eq.symm ▸ hw_s₀ k
    exact (Subtype.ext hzw : z = w₀ k) ▸ hz
  have hs₀'_ros : IsRosenthalSet (s₀ ∪ Complex.I • s₀) :=
    (hs.subset hs₀_sub).union ((hs.subset hs₀_sub).smul Complex.I)
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.1 hs₀'_ros.1
  have ha_F (x : F₀) (hx : x ∈ s₀' ∪ Complex.I • s₀') : (x : F) ∈ s₀ ∪ Complex.I • s₀ := by
    rcases hx with h | ⟨a, ha, rfl⟩
    · exact Or.inl (hs₀'_img ▸ mem_image_of_mem _ h)
    · exact Or.inr ⟨(a : F), hs₀'_img ▸ mem_image_of_mem _ ha, rfl⟩
  have hros_F₀ : ∀ u : ℕ → F₀, (∀ n, u n ∈ s₀' ∪ Complex.I • s₀') →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeaklyCauchy ℂ (u ∘ φ) := fun u hu ↦ by
    obtain ⟨ψ, hψ, hwc⟩ := hs₀'_ros.2 (fun n ↦ (u n : F)) (fun n ↦ ha_F _ (hu n))
    refine ⟨ψ, hψ, fun f ↦ ?_⟩
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq F₀ f
    simpa [hg] using hwc g
  exact false_of_l1_bound_and_totallyBounded_eval hw₀_hull hδ
    (fun N c ↦ by simpa [w₀, w, AddSubgroupClass.coe_norm] using hl1 N c) hros_F₀
    (fun x hx ↦ hB₀ _ (ha_F x hx))

/-- The balanced convex hull of a Rosenthal set is Rosenthal in a complex normed space. -/
theorem IsRosenthalSet.convexHull_balancedHull {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {s : Set F} (hs : IsRosenthalSet s) :
    IsRosenthalSet (convexHull ℝ (balancedHull ℂ s)) :=
  hs.closure_convexHull_balancedHull.subset subset_closure

end ConvexBalancedHull

end NormedSpace

namespace ContinuousLinearMap

open NormedSpace

section HullTransferAndWitnesses

/-- **Hull transfer** for Rosenthal operators: if `s ⊆ T '' closedBall 0 1` and
`T '' closedBall 0 1 ⊆ closure (convexHull ℝ (balancedHull ℂ s))`, then
`T` is Rosenthal iff `s` is a Rosenthal set. -/
theorem isRosenthalOperator_iff_isRosenthalSet_of_subset {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : E →L[ℂ] F} {s : Set F} (hs₁ : s ⊆ T '' closedBall 0 1)
    (hs₂ : T '' closedBall 0 1 ⊆ closure (convexHull ℝ (balancedHull ℂ s))) :
    T.IsRosenthalOperator ↔ IsRosenthalSet s :=
  ⟨fun hT ↦ hT.subset hs₁, fun hs ↦ hs.closure_convexHull_balancedHull.subset hs₂⟩

/-- Positive witness: the identity operator on `ℂ` is a Rosenthal operator. -/
theorem isRosenthalOperator_id_complex : (ContinuousLinearMap.id ℂ ℂ).IsRosenthalOperator := by
  rw [isRosenthalOperator_def, coe_id', image_id]
  exact (isCompact_closedBall (0 : ℂ) 1).isRosenthalSet

/-- Negative witness: the identity operator on `ℓ¹(ℕ, ℂ)` is not a Rosenthal operator. -/
theorem not_isRosenthalOperator_id_lp_one :
    ¬ (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 1)).IsRosenthalOperator := by
  classical
  intro hros
  rw [isRosenthalOperator_def, coe_id', image_id] at hros
  let e (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 1 := lp.single 1 n (1 : ℂ)
  obtain ⟨φ, hφ, hwc⟩ := hros.2 e fun n ↦ by
    rw [mem_closedBall_zero_iff, lp.norm_single zero_lt_one]; simp
  let a (k : ℕ) : ℂ := if h : ∃ m, φ m = k then (-1 : ℂ) ^ (Nat.find h) else 0
  let F : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) :=
    lp.dualEquiv ℂ ℕ ∞ 1 ENNReal.one_ne_top ⟨a, memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩; simp only [a]; split_ifs <;> simp⟩⟩
  have hF_eval (m : ℕ) : F (e (φ m)) = (-1 : ℂ) ^ m := by
    have hfind : Nat.find (⟨m, rfl⟩ : ∃ r, φ r = φ m) = m :=
      (Nat.find_eq_iff _).2 ⟨rfl, fun r hr hne ↦ (hφ.lt_iff_lt.2 hr).ne hne⟩
    simp only [F, e, lp.dualEquiv_apply_single, mul_one, lp.coe_mk, a]
    rw [dite_eq_left (⟨m, rfl⟩ : ∃ r, φ r = φ m), hfind]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hwc F) 1 zero_lt_one
  have hdist : dist (F ((e ∘ φ) (2 * N))) (F ((e ∘ φ) (2 * N + 1))) < 1 :=
    hN (2 * N) (by omega) (2 * N + 1) (by omega)
  simp only [Function.comp_apply, hF_eval, pow_mul, neg_one_pow_two, one_pow, pow_add, pow_one,
    dist_eq_norm] at hdist
  norm_num at hdist

end HullTransferAndWitnesses

end ContinuousLinearMap
