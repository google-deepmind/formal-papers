/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Topological.FurstenbergRecurrence.Families
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Point Recurrence, Arithmetic-Progression Recurrence, and Quasi-Rigidity

This module develops pointwise recurrence, arithmetic-progression ($\mathcal{AP}$) recurrence,
quasi-rigidity, and their Baire-category equivalences for discrete systems $f : X \to X$.

1. **Return-time bridges and point recurrence**: infinite return-time characterization, positive
   single-return criterion for continuous maps, and density of the recurrent locus
   (`Dynamics.IsPointRecurrent`).
2. **$\mathcal{AP}$-recurrence**: pointwise $\mathcal{AP}$-recurrence (`Dynamics.IsAPRecurrentPt`),
   the $\mathcal{AP}$-recurrent locus (`Dynamics.apRecurrentSet`), forward invariance under
   continuous maps, and dense $\mathcal{AP}$-recurrence (`Dynamics.IsAPRecurrent`) implying
   `Dynamics.IsMultiplyRecurrentSystem`.
3. **Quasi-rigidity**: `Dynamics.IsQuasiRigid`, pointwise recurrence, finite-product inheritance
   under `Dynamics.prodMap`, and topological conjugacy invariance.
4. **Baire category and Polish converses**: equivalences between `Dynamics.IsPointRecurrent` and
   `Dynamics.IsTopologicallyRecurrent` and between `Dynamics.IsAPRecurrent` and
   `Dynamics.IsMultiplyRecurrentSystem` on completely metrizable and complete metric spaces, and
   characterization of `Dynamics.IsQuasiRigid` on separable completely metrizable spaces via
   `Dynamics.prodMap`.
5. **Concrete `[Nontrivial]` witnesses**: positive witnesses on `ZMod 2` and negative witnesses
   on `ℤ`.

## Main definitions

* `Dynamics.IsPointRecurrent`: a map $f : X \to X$ whose recurrent locus `Dynamics.recurrentSet` $f$
  is dense in $X$.
* `Dynamics.IsAPRecurrentPt`: a point $x \in X$ whose return times into every neighborhood of $x$
  contain arbitrarily long arithmetic progressions.
* `Dynamics.apRecurrentSet`: the $\mathcal{AP}$-recurrent locus $\{x \in X \mid
  \mathrm{IsAPRecurrentPt}\,f\,x\}$.
* `Dynamics.IsAPRecurrent`: a map $f : X \to X$ whose $\mathcal{AP}$-recurrent locus is dense.
* `Dynamics.IsQuasiRigid`: a map $f : X \to X$ admitting a strictly increasing positive sequence
  $n_k$ with $f^{[n_k]}(x) \to x$ on a dense subset of $X$.

## Main results

* `Dynamics.isRecurrentPt_iff_infinite_returnTimes`,
  `Dynamics.isRecurrentPt_iff_exists_pos_of_continuous`: return-time characterizations of
  pointwise recurrence.
* `Dynamics.IsPointRecurrent.isTopologicallyRecurrent`,
  `Dynamics.IsAPRecurrent.isPointRecurrent`, `Dynamics.IsAPRecurrent.isMultiplyRecurrentSystem`,
  `Dynamics.IsQuasiRigid.isPointRecurrent`, `Dynamics.IsQuasiRigid.prodMap`,
  `Dynamics.isQuasiRigid_iff_of_homeomorph`: hierarchy, product inheritance, and conjugacy laws.
* `Dynamics.isPointRecurrent_iff_isTopologicallyRecurrent_of_completelyMetrizable`,
  `Dynamics.isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completelyMetrizable`,
  `Dynamics.isPointRecurrent_iff_isTopologicallyRecurrent_of_completeSpace`,
  `Dynamics.isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completeSpace`: Baire category
  converses on completely metrizable and complete metric spaces.
* `Dynamics.IsTopologicallyRecurrent.isQuasiRigid_of_polish`,
  `Dynamics.isQuasiRigid_iff_forall_isPointRecurrent_prodMap`: Polish-space characterization of
  quasi-rigidity via finite product recurrence.
* `Dynamics.exists_nontrivial_isPointRecurrent`, `Dynamics.exists_nontrivial_isAPRecurrent`,
  `Dynamics.exists_nontrivial_isQuasiRigid`, `Dynamics.exists_nontrivial_not_isPointRecurrent`,
  `Dynamics.exists_nontrivial_not_isAPRecurrent`,
  `Dynamics.exists_nontrivial_not_isQuasiRigid`: concrete `[Nontrivial]` separation witnesses.

## References

* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, Princeton, NJ, 1981, doi:10.1515/9781400855162.
* E. Akin, *Recurrence in Topological Dynamics: Furstenberg Families and Ellis Actions*,
  University Series in Mathematics, Plenum Press, New York, 1997.
* Illych Alvarez, Antoni López-Martínez, Alfred Peris, *Recurrence in collective dynamics: From
  the hyperspace to fuzzy dynamical systems*, arXiv:2406.15826 (2025) (source licensed under CC
  BY 4.0).

## Tags

topological dynamics, point recurrence, arithmetic progression recurrence, quasi-rigidity,
Baire category, Polish space
-/

public section

namespace Dynamics

open Set Function Filter
open scoped Topology

section PointRecurrence

variable {X : Type*} [TopologicalSpace X]

/-- If $x \in X$ is recurrent for $f : X \to X$, then its return-time set
`Dynamics.returnTimes` $f$ $x$ $U$ is infinite for every neighborhood $U \in \mathcal{N}(x)$. -/
theorem IsRecurrentPt.infinite_returnTimes {f : X → X} {x : X} (hx : IsRecurrentPt f x)
    {U : Set X} (hU : U ∈ 𝓝 x) : (returnTimes f x U).Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  obtain ⟨n, _, hfn⟩ := isRecurrentPt_iff_forall_nhds.mp hx U hU (M + 1)
  have hle : n ≤ M := hM (mem_returnTimes_iff.mpr hfn)
  omega

/-- A point $x \in X$ is recurrent for $f : X \to X$ if and only if
`Dynamics.returnTimes` $f$ $x$ $U$ is infinite for every neighborhood $U \in \mathcal{N}(x)$. -/
theorem isRecurrentPt_iff_infinite_returnTimes {f : X → X} {x : X} :
    IsRecurrentPt f x ↔ ∀ U ∈ 𝓝 x, (returnTimes f x U).Infinite := by
  refine ⟨fun hx U hU ↦ hx.infinite_returnTimes hU, fun h ↦ ?_⟩
  rw [isRecurrentPt_iff_forall_nhds]; intro U hU M
  obtain ⟨n, hnU, hnot⟩ := (h U hU).exists_notMem_finite (Set.finite_lt_nat M)
  rw [Set.mem_ofPred_eq, not_lt] at hnot
  exact ⟨n, hnot, mem_returnTimes_iff.mp hnU⟩

private lemma mem_closure_singleton_mul {f : X → X} (hf : Continuous f) {x : X} {n : ℕ}
    (hx : x ∈ closure {f^[n] x}) (k : ℕ) : x ∈ closure {f^[k * n] x} := by
  induction k with
  | zero => simpa using subset_closure (mem_singleton x)
  | succ k ih =>
    have himg : f^[n] '' {f^[k * n] x} = {f^[(k + 1) * n] x} := by
      rw [image_singleton, ← Function.iterate_add_apply, add_comm, Nat.succ_mul]
    have hfn : f^[n] x ∈ closure {f^[(k + 1) * n] x} :=
      himg ▸ image_closure_subset_closure_image (hf.iterate n) (mem_image_of_mem _ ih)
    exact (closure_minimal (singleton_subset_iff.mpr hfn) isClosed_closure) hx

/-- On any topological space, a point $x \in X$ is recurrent for a continuous map $f : X \to X$
if and only if every neighborhood $U \in \mathcal{N}(x)$ contains $f^{[n]}(x)$ for some $n > 0$. -/
theorem isRecurrentPt_iff_exists_pos_of_continuous {f : X → X} (hf : Continuous f) {x : X} :
    IsRecurrentPt f x ↔ ∀ U ∈ 𝓝 x, ∃ n : ℕ, 0 < n ∧ f^[n] x ∈ U := by
  refine ⟨fun hx U hU ↦ isRecurrentPt_iff_forall_nhds.mp hx U hU 1, fun h ↦ ?_⟩
  classical
  rw [isRecurrentPt_iff_isOpen]; intro U₀ hU₀ hxU₀ M
  by_contra hnot; push Not at hnot
  let S : Finset ℕ := (Finset.Ico 1 M).filter (fun m ↦ x ∉ closure {f^[m] x})
  let V : Set X := U₀ ∩ ⋂ m ∈ S, (closure {f^[m] x})ᶜ
  have hVo : IsOpen V :=
    hU₀.inter (isOpen_biInter_finset fun _ _ ↦ isClosed_closure.isOpen_compl)
  have hxV : x ∈ V := ⟨hxU₀, mem_iInter₂.mpr fun m hm ↦ (Finset.mem_filter.mp hm).2⟩
  obtain ⟨n, hn_pos, hnV⟩ := h V (hVo.mem_nhds hxV)
  have hn_lt : n < M := by_contra fun hge ↦ hnot n (not_lt.mp hge) hnV.1
  have hxn : x ∈ closure {f^[n] x} := by_contra fun hxnot ↦
    (mem_iInter₂.mp hnV.2 n (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn_pos, hn_lt⟩, hxnot⟩))
      (subset_closure (mem_singleton (f^[n] x)))
  obtain ⟨_, hU₀mem, hsing⟩ := mem_closure_iff.mp (mem_closure_singleton_mul hf hxn M) U₀ hU₀ hxU₀
  rw [mem_singleton_iff] at hsing
  exact hnot (M * n) (Nat.le_mul_of_pos_right M hn_pos) (hsing ▸ hU₀mem)

/-- A map $f : X \to X$ is point-recurrent if its recurrent locus `Dynamics.recurrentSet` $f$ is
dense in $X$. -/
@[expose] def IsPointRecurrent (f : X → X) : Prop := Dense (recurrentSet f)

/-- Definitional unfolding of `Dynamics.IsPointRecurrent`. -/
lemma isPointRecurrent_def (f : X → X) : IsPointRecurrent f = Dense (recurrentSet f) := rfl

/-- A map $f : X \to X$ is point-recurrent iff its recurrent locus is dense in $X$. -/
lemma isPointRecurrent_iff {f : X → X} :
    IsPointRecurrent f ↔ Dense (recurrentSet f) := Iff.rfl

/-- Every point-recurrent map $f : X \to X$ is topologically recurrent. -/
theorem IsPointRecurrent.isTopologicallyRecurrent {f : X → X} (hf : IsPointRecurrent f) :
    IsTopologicallyRecurrent f := by
  rw [isTopologicallyRecurrent_iff]; intro U hUo hUne
  obtain ⟨x, hxU, hxrec⟩ := hf.inter_open_nonempty U hUo hUne
  obtain ⟨n, hn, hfn⟩ :=
    isRecurrentPt_iff_forall_nhds.mp (mem_recurrentSet_iff.mp hxrec) U (hUo.mem_nhds hxU) 1
  exact ⟨n, hn, f^[n] x, mem_image_of_mem _ hxU, hfn⟩

end PointRecurrence

section APRecurrence

variable {X : Type*} [TopologicalSpace X]

/-- A point $x \in X$ is $\mathcal{AP}$-recurrent for $f : X \to X$ if for every neighborhood
$U \in \mathcal{N}(x)$ and every length $\ell > 0$, the return set `Dynamics.returnTimes` $f$ $x$
$U$ contains an arithmetic progression $\{n_0 + j n \mid j \le \ell\}$ with $n > 0$. -/
@[expose] def IsAPRecurrentPt (f : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∀ ℓ : ℕ, 0 < ℓ → ∃ n₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ j ≤ ℓ, f^[n₀ + j * n] x ∈ U

/-- Definitional unfolding of `Dynamics.IsAPRecurrentPt`. -/
lemma isAPRecurrentPt_def (f : X → X) (x : X) : IsAPRecurrentPt f x =
    (∀ U ∈ 𝓝 x, ∀ ℓ : ℕ, 0 < ℓ → ∃ n₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ j ≤ ℓ, f^[n₀ + j * n] x ∈ U) := rfl

/-- Characterization of `Dynamics.IsAPRecurrentPt`. -/
lemma isAPRecurrentPt_iff {f : X → X} {x : X} : IsAPRecurrentPt f x ↔
    ∀ U ∈ 𝓝 x, ∀ ℓ : ℕ, 0 < ℓ → ∃ n₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ j ≤ ℓ, f^[n₀ + j * n] x ∈ U :=
  Iff.rfl

/-- Open-neighborhood characterization of `Dynamics.IsAPRecurrentPt`. -/
theorem isAPRecurrentPt_iff_isOpen {f : X → X} {x : X} :
    IsAPRecurrentPt f x ↔ ∀ U : Set X, IsOpen U → x ∈ U → ∀ ℓ : ℕ, 0 < ℓ →
      ∃ n₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ j ≤ ℓ, f^[n₀ + j * n] x ∈ U := by
  rw [isAPRecurrentPt_iff]
  refine ⟨fun h U hUo hx ℓ hℓ ↦ h U (hUo.mem_nhds hx) ℓ hℓ, fun h U hU ℓ hℓ ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  obtain ⟨n₀, n, hn, hV⟩ := h V hVo hxV ℓ hℓ
  exact ⟨n₀, n, hn, fun j hj ↦ hVU (hV j hj)⟩

/-- Every $\mathcal{AP}$-recurrent point for $f : X \to X$ is recurrent. -/
theorem IsAPRecurrentPt.isRecurrentPt {f : X → X} {x : X} (hx : IsAPRecurrentPt f x) :
    IsRecurrentPt f x := by
  rw [isRecurrentPt_iff_forall_nhds]; intro U hU M
  obtain ⟨n₀, n, hn, hmem⟩ := hx U hU (max M 1) (lt_of_lt_of_le one_pos (le_max_right M 1))
  exact ⟨n₀ + max M 1 * n,
    (le_max_left M 1).trans ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_add_left _ _)),
    hmem (max M 1) le_rfl⟩

/-- Under a continuous map $f : X \to X$, the forward image $f(x)$ of an $\mathcal{AP}$-recurrent
point $x$ is $\mathcal{AP}$-recurrent. -/
theorem IsAPRecurrentPt.map {f : X → X} (hf : Continuous f) {x : X} (hx : IsAPRecurrentPt f x) :
    IsAPRecurrentPt f (f x) := by
  rw [isAPRecurrentPt_iff] at hx ⊢; intro U hU ℓ hℓ
  obtain ⟨n₀, n, hn, hmem⟩ := hx (f ⁻¹' U) (hf.continuousAt hU) ℓ hℓ
  refine ⟨n₀, n, hn, fun j hj ↦ ?_⟩
  rw [← Function.iterate_succ_apply f (n₀ + j * n) x, Function.iterate_succ_apply' f (n₀ + j * n) x]
  exact hmem j hj

/-- The $\mathcal{AP}$-recurrent locus $\mathrm{APRec}(f) = \{x \in X \mid
\mathrm{IsAPRecurrentPt}\,f\,x\}$ of a self-map $f : X \to X$. -/
@[expose] def apRecurrentSet (f : X → X) : Set X := {x : X | IsAPRecurrentPt f x}

/-- Definitional unfolding of `Dynamics.apRecurrentSet`. -/
lemma apRecurrentSet_def (f : X → X) : apRecurrentSet f = {x : X | IsAPRecurrentPt f x} := rfl

/-- Membership in `Dynamics.apRecurrentSet` $f$ is `Dynamics.IsAPRecurrentPt` $f$. -/
@[simp, grind =] lemma mem_apRecurrentSet_iff {f : X → X} {x : X} :
    x ∈ apRecurrentSet f ↔ IsAPRecurrentPt f x := Iff.rfl

/-- The $\mathcal{AP}$-recurrent locus $\mathrm{APRec}(f)$ is forward invariant under a continuous
map $f : X \to X$. -/
theorem mapsTo_apRecurrentSet {f : X → X} (hf : Continuous f) :
    Set.MapsTo f (apRecurrentSet f) (apRecurrentSet f) := fun _ hx ↦ hx.map hf

/-- Every $\mathcal{AP}$-recurrent point lies in `Dynamics.recurrentSet`:
$\mathrm{APRec}(f) \subseteq \mathrm{Rec}(f)$. -/
theorem apRecurrentSet_subset_recurrentSet (f : X → X) : apRecurrentSet f ⊆ recurrentSet f :=
  fun _ hx ↦ hx.isRecurrentPt

/-- A map $f : X \to X$ is $\mathcal{AP}$-recurrent if `Dynamics.apRecurrentSet` $f$ is dense in
$X$. -/
@[expose] def IsAPRecurrent (f : X → X) : Prop := Dense (apRecurrentSet f)

/-- Definitional unfolding of `Dynamics.IsAPRecurrent`. -/
lemma isAPRecurrent_def (f : X → X) : IsAPRecurrent f = Dense (apRecurrentSet f) := rfl

/-- A map $f : X \to X$ is $\mathcal{AP}$-recurrent iff `Dynamics.apRecurrentSet` $f$ is dense. -/
lemma isAPRecurrent_iff {f : X → X} :
    IsAPRecurrent f ↔ Dense (apRecurrentSet f) := Iff.rfl

/-- Every $\mathcal{AP}$-recurrent map $f : X \to X$ is point-recurrent. -/
theorem IsAPRecurrent.isPointRecurrent {f : X → X} (hf : IsAPRecurrent f) : IsPointRecurrent f :=
  hf.mono (apRecurrentSet_subset_recurrentSet f)

/-- Every $\mathcal{AP}$-recurrent map $f : X \to X$ is multiply recurrent. -/
theorem IsAPRecurrent.isMultiplyRecurrentSystem {f : X → X} (hf : IsAPRecurrent f) :
    IsMultiplyRecurrentSystem f := by
  rw [isMultiplyRecurrentSystem_iff]; intro ℓ hℓ U hUo hUne
  obtain ⟨x, hxU, hxap⟩ := hf.inter_open_nonempty U hUo hUne
  obtain ⟨n₀, n, hn, hmem⟩ := mem_apRecurrentSet_iff.mp hxap U (hUo.mem_nhds hxU) ℓ hℓ
  refine ⟨n, hn, f^[n₀] x, mem_iInter₂.mpr fun j hj ↦ ?_⟩
  rw [mem_preimage, ← Function.iterate_add_apply, add_comm]; exact hmem j hj

end APRecurrence

section QuasiRigidity

variable {X : Type*} [TopologicalSpace X]

/-- A map $f : X \to X$ is quasi-rigid if there exist a strictly increasing sequence of positive
integers $n : \mathbb{N} \to \mathbb{N}$ and a dense subset $Y \subseteq X$ such that
$f^{[n(k)]}(x) \to x$ as $k \to \infty$ for every $x \in Y$. -/
@[expose] def IsQuasiRigid (f : X → X) : Prop :=
  ∃ (n : ℕ → ℕ) (Y : Set X), StrictMono n ∧ (∀ k, 0 < n k) ∧ Dense Y ∧
    ∀ x ∈ Y, Tendsto (fun k ↦ f^[n k] x) atTop (𝓝 x)

/-- Definitional unfolding of `Dynamics.IsQuasiRigid`. -/
lemma isQuasiRigid_def (f : X → X) : IsQuasiRigid f =
    (∃ (n : ℕ → ℕ) (Y : Set X), StrictMono n ∧ (∀ k, 0 < n k) ∧ Dense Y ∧
      ∀ x ∈ Y, Tendsto (fun k ↦ f^[n k] x) atTop (𝓝 x)) := rfl

/-- Characterization of `Dynamics.IsQuasiRigid`. -/
lemma isQuasiRigid_iff {f : X → X} : IsQuasiRigid f ↔
    ∃ (n : ℕ → ℕ) (Y : Set X), StrictMono n ∧ (∀ k, 0 < n k) ∧ Dense Y ∧
      ∀ x ∈ Y, Tendsto (fun k ↦ f^[n k] x) atTop (𝓝 x) := Iff.rfl

/-- Every quasi-rigid map $f : X \to X$ is point-recurrent. -/
theorem IsQuasiRigid.isPointRecurrent {f : X → X} (hf : IsQuasiRigid f) :
    IsPointRecurrent f := by
  obtain ⟨n, Y, hmono, _, hYdense, htend⟩ := hf
  refine hYdense.mono fun x hxY ↦ ?_
  rw [mem_recurrentSet_iff, isRecurrentPt_iff_forall_nhds]; intro U hU M
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend x hxY hU)
  exact ⟨n (max K M), (le_max_right K M).trans (hmono.id_le _), hK _ (le_max_left K M)⟩

/-- If $f : X \to X$ is quasi-rigid, then every finite product map `Dynamics.prodMap` $f$ $N$ is
also quasi-rigid. -/
theorem IsQuasiRigid.prodMap {f : X → X} (hf : IsQuasiRigid f) (N : ℕ) :
    IsQuasiRigid (Dynamics.prodMap f N) := by
  obtain ⟨n, Y, hmono, hpos, hYdense, htend⟩ := hf
  refine ⟨n, Set.pi Set.univ fun _ ↦ Y, hmono, hpos, dense_pi Set.univ fun _ _ ↦ hYdense, ?_⟩
  intro x hx; simp only [prodMap_iterate]
  exact tendsto_pi_nhds.mpr fun i ↦ htend (x i) (hx i (mem_univ i))

/-- If $f : X \to X$ is quasi-rigid, then every finite product map `Dynamics.prodMap` $f$ $N$ is
point-recurrent. -/
theorem IsQuasiRigid.isPointRecurrent_prodMap {f : X → X} (hf : IsQuasiRigid f) (N : ℕ) :
    IsPointRecurrent (Dynamics.prodMap f N) :=
  (hf.prodMap N).isPointRecurrent

/-- Quasi-rigidity transfers along any topological conjugacy `h : X ≃ₜ Y`. -/
theorem IsQuasiRigid.of_homeomorph {Y : Type*} [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    (hf : IsQuasiRigid f) (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) : IsQuasiRigid g := by
  obtain ⟨n, Z, hmono, hpos, hZdense, htend⟩ := hf
  refine ⟨n, h '' Z, hmono, hpos, h.surjective.denseRange.dense_image h.continuous hZdense, ?_⟩
  rintro _ ⟨x, hxZ, rfl⟩
  simp_rw [← (hconj.iterate_right _).eq x]
  exact (h.continuous.tendsto x).comp (htend x hxZ)

/-- Quasi-rigidity is invariant under topological conjugacy. -/
theorem isQuasiRigid_iff_of_homeomorph {Y : Type*} [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) : IsQuasiRigid f ↔ IsQuasiRigid g :=
  ⟨fun hf ↦ hf.of_homeomorph h hconj,
    fun hg ↦ hg.of_homeomorph h.symm (hconj.inverse_left h.left_inv h.right_inv)⟩

end QuasiRigidity

section BaireAndPolish

section CompletelyMetrizable

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]

private lemma ball_dist_lt_one_div {X : Type*} [PseudoMetricSpace X] {x y z : X} {r δ : ℝ}
    {k : ℕ} (hδ : δ = min r ((1 / ((k : ℝ) + 1)) / 2)) (hy : y ∈ Metric.ball x δ)
    (hz : z ∈ Metric.ball x δ) : dist z y < 1 / ((k : ℝ) + 1) := by
  have hle : δ ≤ (1 / ((k : ℝ) + 1)) / 2 := hδ ▸ min_le_right _ _
  linarith [dist_triangle z x y, dist_comm x y, Metric.mem_ball.mp hy, Metric.mem_ball.mp hz]

/-- **Baire Category Converse for Point Recurrence**: on a completely metrizable space, every
continuous topologically recurrent map $f : X \to X$ is point-recurrent. -/
theorem IsTopologicallyRecurrent.isPointRecurrent_of_completelyMetrizable {f : X → X}
    (hf : Continuous f) (hrec : IsTopologicallyRecurrent f) : IsPointRecurrent f := by
  let _ : MetricSpace X := TopologicalSpace.completelyMetrizableMetric X
  let G : ℕ → Set X := fun k ↦
    ⋃ (n : ℕ) (_ : 0 < n), {y : X | dist (f^[n] y) y < 1 / ((k : ℝ) + 1)}
  have hG_open : ∀ k : ℕ, IsOpen (G k) := fun k ↦ isOpen_iUnion fun n ↦
    isOpen_iUnion fun _ ↦ isOpen_lt (Continuous.dist (hf.iterate n) continuous_id) continuous_const
  have hG_dense : ∀ k : ℕ, Dense (G k) := fun k ↦ dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo x hxU
    let δ : ℝ := min r ((1 / ((k : ℝ) + 1)) / 2)
    obtain ⟨n, hn, z, ⟨y, hy, rfl⟩, hfz⟩ := hrec (Metric.ball x δ) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self (lt_min hr (by positivity))⟩
    exact ⟨y, hrU (Metric.ball_subset_ball (min_le_left _ _) hy),
      mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, ball_dist_lt_one_div rfl hy hfz⟩⟩⟩
  refine (dense_iInter_of_isOpen hG_open hG_dense).mono fun y hy ↦ ?_
  rw [mem_recurrentSet_iff, isRecurrentPt_iff_exists_pos_of_continuous hf]; intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, hdist⟩ := by simpa only [G, mem_iUnion, exists_prop] using mem_iInter.mp hy k
  exact ⟨n, hn, hεU (Metric.mem_ball.mpr (hdist.trans hk))⟩

/-- **Baire Category Converse for $\mathcal{AP}$-Recurrence**: on a completely metrizable space,
every continuous multiply recurrent map $f : X \to X$ is $\mathcal{AP}$-recurrent. -/
theorem IsMultiplyRecurrentSystem.isAPRecurrent_of_completelyMetrizable {f : X → X}
    (hf : Continuous f) (hrec : IsMultiplyRecurrentSystem f) : IsAPRecurrent f := by
  let _ : MetricSpace X := TopologicalSpace.completelyMetrizableMetric X
  let H : ℕ × ℕ → Set X := fun p ↦ ⋃ (n₀ : ℕ) (n : ℕ) (_ : 0 < n),
    ⋂ j ≤ p.1 + 1, {y : X | dist (f^[n₀ + j * n] y) y < 1 / ((p.2 : ℝ) + 1)}
  have hH_open : ∀ p : ℕ × ℕ, IsOpen (H p) := fun p ↦ isOpen_iUnion fun n₀ ↦
    isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ (Set.finite_le_nat (p.1 + 1)).isOpen_biInter
      fun j _ ↦ isOpen_lt (Continuous.dist (hf.iterate (n₀ + j * n)) continuous_id) continuous_const
  have hH_dense : ∀ p : ℕ × ℕ, Dense (H p) := fun p ↦
    dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ by
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo x hxU
      let δ : ℝ := min r ((1 / ((p.2 : ℝ) + 1)) / 2)
      obtain ⟨n, hn, y, hy⟩ := hrec (p.1 + 1) (Nat.succ_pos p.1)
        (Metric.ball x δ) Metric.isOpen_ball ⟨x, Metric.mem_ball_self (lt_min hr (by positivity))⟩
      have hy_ball : y ∈ Metric.ball x δ := by
        simpa using mem_iInter₂.mp hy 0 (Nat.zero_le (p.1 + 1))
      refine ⟨y, hrU (Metric.ball_subset_ball (min_le_left _ _) hy_ball), mem_iUnion.mpr ⟨0,
        mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, mem_iInter₂.mpr fun j hj ↦ ?_⟩⟩⟩⟩
      simpa only [Set.mem_ofPred_eq, zero_add] using
        ball_dist_lt_one_div rfl hy_ball (mem_iInter₂.mp hy j hj)
  refine (dense_iInter_of_isOpen hH_open hH_dense).mono fun y hy ↦ ?_
  rw [mem_apRecurrentSet_iff, isAPRecurrentPt_iff]; intro U hU ℓ hℓ
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n₀, n, hn, hmem⟩ := by
    simpa only [H, mem_iUnion, exists_prop] using mem_iInter.mp hy (ℓ - 1, k)
  exact ⟨n₀, n, hn, fun j hj ↦
    hεU (Metric.mem_ball.mpr ((Set.mem_ofPred_eq.mp (mem_iInter₂.mp hmem j (by omega))).trans hk))⟩

/-- On a completely metrizable space, a continuous map $f : X \to X$ is point-recurrent if and only
if it is topologically recurrent. -/
theorem isPointRecurrent_iff_isTopologicallyRecurrent_of_completelyMetrizable {f : X → X}
    (hf : Continuous f) : IsPointRecurrent f ↔ IsTopologicallyRecurrent f :=
  ⟨fun h ↦ h.isTopologicallyRecurrent, fun h ↦ h.isPointRecurrent_of_completelyMetrizable hf⟩

/-- On a completely metrizable space, a continuous map $f : X \to X$ is $\mathcal{AP}$-recurrent if
and only if it is multiply recurrent. -/
theorem isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completelyMetrizable {f : X → X}
    (hf : Continuous f) : IsAPRecurrent f ↔ IsMultiplyRecurrentSystem f :=
  ⟨fun h ↦ h.isMultiplyRecurrentSystem, fun h ↦ h.isAPRecurrent_of_completelyMetrizable hf⟩

end CompletelyMetrizable

section CompleteMetric

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- On a complete metric space, a continuous map $f : X \to X$ is point-recurrent if and only if it
is topologically recurrent. -/
theorem isPointRecurrent_iff_isTopologicallyRecurrent_of_completeSpace {f : X → X}
    (hf : Continuous f) : IsPointRecurrent f ↔ IsTopologicallyRecurrent f :=
  isPointRecurrent_iff_isTopologicallyRecurrent_of_completelyMetrizable hf

/-- On a complete metric space, a continuous map $f : X \to X$ is $\mathcal{AP}$-recurrent if and
only if it is multiply recurrent. -/
theorem isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completeSpace {f : X → X}
    (hf : Continuous f) : IsAPRecurrent f ↔ IsMultiplyRecurrentSystem f :=
  isAPRecurrent_iff_isMultiplyRecurrentSystem_of_completelyMetrizable hf

end CompleteMetric

section Polish

private def PolishInv {X : Type*} [MetricSpace X] (U : ℕ → Set X) (k : ℕ) (y : ℕ → X)
    (r : ℕ → ℝ) : Prop :=
  ∀ j ≤ k, 0 < r j ∧ r j ≤ (1 / 2 : ℝ) ^ (k + 1) ∧ Metric.closedBall (y j) (r j) ⊆ U j

private lemma polish_step_exists {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    (hrec : ∀ N : ℕ, 0 < N → IsTopologicallyRecurrent (prodMap f N)) (c : ℕ → X)
    (k : ℕ) (s : ℕ × (ℕ → X) × (ℕ → ℝ)) :
    let U : ℕ → Set X := fun j ↦
      Metric.ball (c (Nat.unpair j).1) (1 / (((Nat.unpair j).2 : ℝ) + 1))
    ∃ s' : ℕ × (ℕ → X) × (ℕ → ℝ),
      PolishInv U k s.2.1 s.2.2 →
        s.1 < s'.1 ∧ PolishInv U (k + 1) s'.2.1 s'.2.2 ∧
        ∀ j ≤ k, Metric.closedBall (s'.2.1 j) (s'.2.2 j) ⊆ Metric.ball (s.2.1 j) (s.2.2 j) ∧
          ∀ w ∈ Metric.closedBall (s'.2.1 j) (s'.2.2 j),
            f^[s'.1] w ∈ Metric.ball (s.2.1 j) (s.2.2 j) := by
  intro U
  by_cases hinv : PolishInv U k s.2.1 s.2.2
  · -- Step 1: Apply topological recurrence on the `(k + 1)`-fold product box to get `m > s.1`.
    let V : Fin (k + 1) → Set X := fun i ↦ Metric.ball (s.2.1 i.val) (s.2.2 i.val)
    have hV_open : IsOpen (Set.pi Set.univ V) :=
      isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball
    have hV_ne : (Set.pi Set.univ V).Nonempty :=
      ⟨fun i ↦ s.2.1 i.val, fun i _ ↦ Metric.mem_ball_self (hinv i.val
          (Nat.lt_succ_iff.mp i.isLt)).1⟩
    have hinf := (isTopologicallyRecurrent_iff_infinite (continuous_prodMap hf (k + 1))).mp
      (hrec (k + 1) (Nat.succ_pos k)) _ hV_open hV_ne
    obtain ⟨m, hm_hit, hmn⟩ := hinf.exists_notMem_finite (Set.finite_le_nat s.1)
    obtain ⟨z, hzV, hfzV⟩ := mem_hittingTimes_iff_preimage.mp hm_hit
    -- Step 2: Shrink closed balls around `z i` inside `V i ∩ (f^[m]) ⁻¹' V i` and extend.
    have hδ : ∀ i : Fin (k + 1), ∃ δ > 0,
        Metric.closedBall (z i) δ ⊆ V i ∩ (f^[m]) ⁻¹' V i := fun i ↦
      Metric.nhds_basis_closedBall.mem_iff.mp
        ((Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (hf.iterate m))).mem_nhds
          ⟨hzV i (mem_univ i), by have h := hfzV i (mem_univ i); rwa [prodMap_iterate] at h⟩)
    choose δ hδ_pos hδ_sub using hδ
    let y' : ℕ → X := fun j ↦
      if hj : j ≤ k then z ⟨j, Nat.lt_succ_of_le hj⟩ else c (Nat.unpair (k + 1)).1
    let r' : ℕ → ℝ := fun j ↦
      if hj : j ≤ k then min (δ ⟨j, Nat.lt_succ_of_le hj⟩) ((1 / 2 : ℝ) ^ (k + 2))
      else min ((1 / (((Nat.unpair (k + 1)).2 : ℝ) + 1)) / 2) ((1 / 2 : ℝ) ^ (k + 2))
    have hsub : ∀ j (hj : j ≤ k), Metric.closedBall (y' j) (r' j) ⊆
        V ⟨j, Nat.lt_succ_of_le hj⟩ ∩ (f^[m]) ⁻¹' V ⟨j, Nat.lt_succ_of_le hj⟩ := fun j hj ↦ by
      simp only [y', r', hj, ↓reduceDIte]
      exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (hδ_sub _)
    -- Step 3: Verify `PolishInv U (k + 1)` and the nested-ball contraction property.
    refine ⟨(m, y', r'), fun _ ↦ ⟨Nat.lt_of_not_ge hmn, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
    · by_cases hjk : j ≤ k
      · refine ⟨by simp only [r', hjk, ↓reduceDIte]; exact lt_min (hδ_pos _) (by positivity),
          by simp only [r', hjk, ↓reduceDIte]; exact min_le_right _ _,
          (hsub j hjk).trans (inter_subset_left.trans
            (Metric.ball_subset_closedBall.trans (hinv j hjk).2.2))⟩
      · obtain rfl : j = k + 1 := by omega
        simp only [y', r', Nat.not_succ_le_self k, ↓reduceDIte]
        exact ⟨lt_min (by positivity) (by positivity), min_le_right _ _,
          (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
            (Metric.closedBall_subset_ball (half_lt_self (by positivity)))⟩
    · exact ⟨(hsub j hj).trans inter_subset_left, fun w hw ↦ (hsub j hj hw).2⟩
  · exact ⟨s, fun h ↦ absurd h hinv⟩

private lemma polish_step_sequence {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    (hrec : ∀ N : ℕ, 0 < N → IsTopologicallyRecurrent (prodMap f N)) (c : ℕ → X) :
    let U : ℕ → Set X := fun j ↦
      Metric.ball (c (Nat.unpair j).1) (1 / (((Nat.unpair j).2 : ℝ) + 1))
    ∃ (n : ℕ → ℕ) (y : ℕ → ℕ → X) (r : ℕ → ℕ → ℝ),
      StrictMono n ∧ (∀ k, 0 < n k) ∧
      (∀ k j, j ≤ k → 0 < r k j ∧ r k j ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
        Metric.closedBall (y k j) (r k j) ⊆ U j) ∧
      (∀ k j, j ≤ k →
        Metric.closedBall (y (k + 1) j) (r (k + 1) j) ⊆ Metric.ball (y k j) (r k j) ∧
        ∀ w ∈ Metric.closedBall (y (k + 1) j) (r (k + 1) j),
          f^[n k] w ∈ Metric.ball (y k j) (r k j)) := by
  let U : ℕ → Set X := fun j ↦
    Metric.ball (c (Nat.unpair j).1) (1 / (((Nat.unpair j).2 : ℝ) + 1))
  choose F hF using polish_step_exists hf hrec c
  let s₀ : ℕ × (ℕ → X) × (ℕ → ℝ) := (0, fun j ↦ c (Nat.unpair j).1,
    fun j ↦ min ((1 / (((Nat.unpair j).2 : ℝ) + 1)) / 2) (1 / 2))
  have hs₀ : PolishInv U 0 s₀.2.1 s₀.2.2 := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans (by norm_num),
      (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
        (Metric.closedBall_subset_ball (half_lt_self (by positivity)))⟩
  let S : ℕ → ℕ × (ℕ → X) × (ℕ → ℝ) := Nat.rec s₀ (fun k prev ↦ F k prev)
  have hS_inv : ∀ k, PolishInv U k (S k).2.1 (S k).2.2 := fun k ↦ by
    induction k with | zero => exact hs₀ | succ k ih => exact (hF k (S k) ih).2.1
  have hS_lt : ∀ k, (S k).1 < (S (k + 1)).1 := fun k ↦ (hF k (S k) (hS_inv k)).1
  have hn_mono : StrictMono (fun k ↦ (S (k + 1)).1) :=
    strictMono_nat_of_lt_succ fun k ↦ hS_lt (k + 1)
  refine ⟨fun k ↦ (S (k + 1)).1, fun k ↦ (S k).2.1, fun k ↦ (S k).2.2, hn_mono, fun k ↦
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) (hS_lt 0)) (hn_mono.monotone (Nat.zero_le k)),
    hS_inv, fun k j hj ↦ (hF k (S k) (hS_inv k)).2.2 j hj⟩

private lemma polish_nested_ball_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → X} {U : ℕ → Set X} {n : ℕ → ℕ} {y : ℕ → ℕ → X} {r : ℕ → ℕ → ℝ}
    (hinv : ∀ k j, j ≤ k → 0 < r k j ∧ r k j ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
      Metric.closedBall (y k j) (r k j) ⊆ U j)
    (hstep : ∀ k j, j ≤ k →
      Metric.closedBall (y (k + 1) j) (r (k + 1) j) ⊆ Metric.ball (y k j) (r k j) ∧
      ∀ w ∈ Metric.closedBall (y (k + 1) j) (r (k + 1) j),
        f^[n k] w ∈ Metric.ball (y k j) (r k j))
    (j : ℕ) :
    ∃ z : X, z ∈ U j ∧ ∀ k : ℕ, j ≤ k → dist (f^[n k] z) z < (1 / 2 : ℝ) ^ k := by
  let a : ℕ → X := fun t ↦ y (j + t) j
  let ρ : ℕ → ℝ := fun t ↦ r (j + t) j
  have ha_nested : ∀ t, Metric.closedBall (a (t + 1)) (ρ (t + 1)) ⊆ Metric.ball (a t) (ρ t) :=
    fun t ↦ (hstep (j + t) j (Nat.le_add_right j t)).1
  have hρ_pos : ∀ t, 0 < ρ t := fun t ↦ (hinv (j + t) j (Nat.le_add_right j t)).1
  have hρ_le : ∀ t, ρ t ≤ (1 / 2 : ℝ) ^ (j + t + 1) :=
    fun t ↦ (hinv (j + t) j (Nat.le_add_right j t)).2.1
  -- Step 1: Show `(a t)` is Cauchy by geometric radii and pass to its limit `z`.
  have hcauchy : CauchySeq a := cauchySeq_of_le_geometric_two (C := 1) fun t ↦ by
    have hdist : dist (a t) (a (t + 1)) < ρ t := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (ha_nested t (Metric.mem_closedBall_self (hρ_pos (t + 1)).le))
    have hpow : (1 / 2 : ℝ) ^ (j + t + 1) ≤ 1 / 2 / 2 ^ t :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : t + 1 ≤ j + t + 1)).trans_eq
        (by rw [pow_succ', one_div, div_eq_mul_inv, inv_pow, mul_comm])
    exact hdist.le.trans ((hρ_le t).trans hpow)
  obtain ⟨z, hz_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Step 2: Place `z` in every closed ball `closedBall (a t) (ρ t)` and bound `dist (f^[n k] z) z`.
  have ha_sub : ∀ t m, t ≤ m →
      Metric.closedBall (a m) (ρ m) ⊆ Metric.closedBall (a t) (ρ t) := fun t m htm ↦ by
    induction m, htm using Nat.le_induction with
    | base => exact Subset.rfl
    | succ m _ ih => exact (ha_nested m).trans (Metric.ball_subset_closedBall.trans ih)
  have hz_ball : ∀ t, z ∈ Metric.closedBall (a t) (ρ t) := fun t ↦
    Metric.isClosed_closedBall.mem_of_tendsto hz_tend
      ((Filter.eventually_ge_atTop t).mono fun m hm ↦
        ha_sub t m hm (Metric.mem_closedBall_self (hρ_pos m).le))
  refine ⟨z, (hinv j j le_rfl).2.2 (hz_ball 0), fun k hk ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hz_cur : dist (a t) z < ρ t := by
    rw [dist_comm]; exact Metric.mem_ball.mp (ha_nested t (hz_ball (t + 1)))
  have hfz_cur := Metric.mem_ball.mp
    ((hstep (j + t) j (Nat.le_add_right j t)).2 z (hz_ball (t + 1)))
  have h2ρ : ρ t + ρ t ≤ (1 / 2 : ℝ) ^ (j + t) := by
    have hle := hρ_le t
    have heq : (1 / 2 : ℝ) ^ (j + t + 1) * 2 = (1 / 2 : ℝ) ^ (j + t) := by rw [pow_succ']; ring
    linarith
  exact (dist_triangle _ (a t) _).trans_lt ((add_lt_add hfz_cur hz_cur).trans_le h2ρ)

private lemma isQuasiRigid_of_polish_nonempty {X : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    {f : X → X} (hf : Continuous f)
    (hrec : ∀ N : ℕ, 0 < N → IsTopologicallyRecurrent (prodMap f N)) : IsQuasiRigid f := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨n, y, r, hn_mono, hn_pos, hinv, hstep⟩ := polish_step_sequence hf hrec c
  choose y_lim hy_U hy_dist using polish_nested_ball_limit hinv hstep
  have hY_dense : Dense (Set.range y_lim) := dense_iff_inter_open.mpr fun W hWo ⟨x, hxW⟩ ↦ by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hWo x hxW
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨q, hq⟩ :=
      hc_dense.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self (half_pos hε)⟩
    have hmem : y_lim (Nat.pair q m) ∈ Metric.ball (c q) (1 / ((m : ℝ) + 1)) := by
      simpa only [Nat.unpair_pair] using hy_U (Nat.pair q m)
    exact ⟨y_lim (Nat.pair q m), hεW (Metric.mem_ball.mpr ((dist_triangle _ (c q) x).trans_lt
      (by linarith [Metric.mem_ball.mp hmem, Metric.mem_ball.mp hq]))), Nat.pair q m, rfl⟩
  refine ⟨n, Set.range y_lim, hn_mono, hn_pos, hY_dense, ?_⟩
  rintro _ ⟨j, rfl⟩; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max K₀ j, fun k hk ↦ (hy_dist j k ((le_max_right K₀ j).trans hk)).trans ?_⟩
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((le_max_left K₀ j).trans hk)).trans_lt hK₀

/-- On a separable completely metrizable space, if every finite product map `Dynamics.prodMap` $f$
$N$ ($N > 0$) of a continuous map $f : X \to X$ is topologically recurrent, then $f$ is
quasi-rigid. -/
theorem IsTopologicallyRecurrent.isQuasiRigid_of_polish {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    {f : X → X} (hf : Continuous f)
    (hrec : ∀ N : ℕ, 0 < N → IsTopologicallyRecurrent (prodMap f N)) : IsQuasiRigid f := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨fun k ↦ k + 1, ∅, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_succ_self _,
      fun k ↦ Nat.succ_pos k, dense_iff_inter_open.mpr fun _ _ ⟨x, _⟩ ↦ isEmptyElim x,
      fun x hx ↦ absurd hx (notMem_empty x)⟩
  · exact isQuasiRigid_of_polish_nonempty hf hrec

/-- On a separable completely metrizable space, a continuous map $f : X \to X$ is quasi-rigid if
and only if every finite product map `Dynamics.prodMap` $f$ $N$ ($N > 0$) is point-recurrent. -/
theorem isQuasiRigid_iff_forall_isPointRecurrent_prodMap {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    {f : X → X} (hf : Continuous f) :
    IsQuasiRigid f ↔ ∀ N : ℕ, 0 < N → IsPointRecurrent (prodMap f N) :=
  ⟨fun h N _ ↦ h.isPointRecurrent_prodMap N,
    fun h ↦ IsTopologicallyRecurrent.isQuasiRigid_of_polish hf
      fun N hN ↦ (h N hN).isTopologicallyRecurrent⟩

end Polish

end BaireAndPolish

section Witnesses

private lemma iterate_add_one_zmod_two (k : ℕ) (x : ZMod 2) :
    (fun z : ZMod 2 ↦ z + 1)^[2 * k] x = x := by
  have h2 : ∀ z : ZMod 2, (fun w : ZMod 2 ↦ w + 1)^[2] z = z := by decide
  rw [Function.iterate_mul]
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, h2]

private lemma add_one_zmod_two_ne_id : (fun x : ZMod 2 ↦ x + 1) ≠ id := by
  intro h; have h0 := congrFun h 0; revert h0; decide

/-- Positive witness on `ZMod 2`: $x \mapsto x + 1$ is quasi-rigid. -/
theorem isQuasiRigid_add_one_zmod_two : IsQuasiRigid (fun x : ZMod 2 ↦ x + 1) := by
  refine ⟨fun k ↦ 2 * (k + 1), Set.univ,
    strictMono_nat_of_lt_succ fun k ↦ by omega, fun k ↦ by dsimp only; omega,
    dense_univ, fun x _ ↦ ?_⟩
  simp_rw [iterate_add_one_zmod_two]; exact tendsto_const_nhds

/-- Positive witness on `ZMod 2`: $x \mapsto x + 1$ is point-recurrent. -/
theorem isPointRecurrent_add_one_zmod_two : IsPointRecurrent (fun x : ZMod 2 ↦ x + 1) :=
  isQuasiRigid_add_one_zmod_two.isPointRecurrent

/-- Positive witness on `ZMod 2`: $x \mapsto x + 1$ is $\mathcal{AP}$-recurrent. -/
theorem isAPRecurrent_add_one_zmod_two : IsAPRecurrent (fun x : ZMod 2 ↦ x + 1) := by
  refine dense_univ.mono fun x _ ↦ ?_
  rw [mem_apRecurrentSet_iff, isAPRecurrentPt_iff]; intro U hU ℓ _
  refine ⟨0, 2, by omega, fun j _ ↦ ?_⟩
  rw [zero_add, mul_comm, iterate_add_one_zmod_two]; exact mem_of_mem_nhds hU

/-- Negative witness on $\mathbb{Z}$: $x \mapsto x + 1$ is not point-recurrent. -/
theorem not_isPointRecurrent_add_one_int : ¬ IsPointRecurrent (fun x : ℤ ↦ x + 1) :=
  fun h ↦ not_isTopologicallyRecurrent_add_one_int h.isTopologicallyRecurrent

/-- Negative witness on $\mathbb{Z}$: $x \mapsto x + 1$ is not $\mathcal{AP}$-recurrent. -/
theorem not_isAPRecurrent_add_one_int : ¬ IsAPRecurrent (fun x : ℤ ↦ x + 1) :=
  fun h ↦ not_isPointRecurrent_add_one_int h.isPointRecurrent

/-- Negative witness on $\mathbb{Z}$: $x \mapsto x + 1$ is not quasi-rigid. -/
theorem not_isQuasiRigid_add_one_int : ¬ IsQuasiRigid (fun x : ℤ ↦ x + 1) :=
  fun h ↦ not_isPointRecurrent_add_one_int h.isPointRecurrent

/-- Positive `[Nontrivial]` witness for `Dynamics.IsPointRecurrent` on `ZMod 2`. -/
theorem exists_nontrivial_isPointRecurrent :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ f ≠ id ∧ IsPointRecurrent f :=
  ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun x : ZMod 2 ↦ x + 1,
    continuous_of_discreteTopology, add_one_zmod_two_ne_id, isPointRecurrent_add_one_zmod_two⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsAPRecurrent` on `ZMod 2`. -/
theorem exists_nontrivial_isAPRecurrent :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ f ≠ id ∧ IsAPRecurrent f :=
  ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun x : ZMod 2 ↦ x + 1,
    continuous_of_discreteTopology, add_one_zmod_two_ne_id, isAPRecurrent_add_one_zmod_two⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsQuasiRigid` on `ZMod 2`. -/
theorem exists_nontrivial_isQuasiRigid :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ f ≠ id ∧ IsQuasiRigid f :=
  ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun x : ZMod 2 ↦ x + 1,
    continuous_of_discreteTopology, add_one_zmod_two_ne_id, isQuasiRigid_add_one_zmod_two⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsPointRecurrent` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isPointRecurrent : ∃ (X : Type) (_ : Nontrivial X)
    (_ : TopologicalSpace X) (f : X → X), Continuous f ∧ ¬ IsPointRecurrent f :=
  ⟨ℤ, inferInstance, inferInstance, fun x : ℤ ↦ x + 1,
    continuous_of_discreteTopology, not_isPointRecurrent_add_one_int⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsAPRecurrent` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isAPRecurrent : ∃ (X : Type) (_ : Nontrivial X)
    (_ : TopologicalSpace X) (f : X → X), Continuous f ∧ ¬ IsAPRecurrent f :=
  ⟨ℤ, inferInstance, inferInstance, fun x : ℤ ↦ x + 1,
    continuous_of_discreteTopology, not_isAPRecurrent_add_one_int⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsQuasiRigid` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isQuasiRigid : ∃ (X : Type) (_ : Nontrivial X)
    (_ : TopologicalSpace X) (f : X → X), Continuous f ∧ ¬ IsQuasiRigid f :=
  ⟨ℤ, inferInstance, inferInstance, fun x : ℤ ↦ x + 1,
    continuous_of_discreteTopology, not_isQuasiRigid_add_one_int⟩

end Witnesses

end Dynamics
