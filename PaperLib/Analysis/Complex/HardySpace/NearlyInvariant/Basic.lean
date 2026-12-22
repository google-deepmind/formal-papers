/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.ShiftConjugation

/-!
# General Operator Near Invariance and Toeplitz Kernel Divisibility

General near invariance for bounded linear operators and one-parameter operator semigroups on
complex normed spaces, cyclic closed nearly invariant subspaces, similarity invariance, discrete
semigroup closure, near $S^\dagger$-invariance on `TauCeti.HardySpace`, and inner divisibility of
Toeplitz kernels and model spaces,

## Main declarations

* `OperatorTheory.IsNearlyInvariant`, `OperatorTheory.IsNearlySemigroupInvariant`: near
  invariance of a subspace under a bounded operator or a one-parameter operator family.
* `OperatorTheory.cyclicNearlyInvariant`, `OperatorTheory.cyclicNearlySemigroupInvariant`:
  smallest closed nearly invariant subspaces containing a given vector.
* `OperatorTheory.isNearlyInvariant_map_iff_of_conj`,
  `OperatorTheory.isNearlySemigroupInvariant_map_iff_of_conj`,
  `OperatorTheory.cyclicNearlyInvariant_map_of_conj`,
  `OperatorTheory.cyclicNearlySemigroupInvariant_map_of_conj`: transfer of near invariance
  across bounded linear similarity.
* `OperatorTheory.isNearlyInvariant_list_prod_pow`: discrete semigroup closure under finite
  products of powers.
* `Hardy.IsNearlyBackwardShiftInvariant`,
  `Hardy.isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift`: near $S^\dagger$-
  invariance on `TauCeti.HardySpace` and its equivalence with near $S$-invariance.
* `Hardy.isNearlyInvariant_toeplitz_ker_toeplitz`,
  `Hardy.isNearlyBackwardShiftInvariant_ker_toeplitz`,
  `Hardy.mem_ker_toeplitz_of_eq_toeplitz_of_isInnerMultiplier`: near invariance of Toeplitz
  kernels under all inner Toeplitz operators and stability under division by inner factors.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace OperatorTheory

/-! ### General operator and semigroup near invariance -/

section OperatorNearInvariance

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]

/-- A subspace $M \subseteq H$ is *nearly $T$-invariant* for a bounded linear operator
$T : H \to H$ if $T g \in M$ implies $g \in M$ for every $g \in H$. -/
def IsNearlyInvariant (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ g : H, T g ∈ M → g ∈ M

/-- Explicit propositional formula for `OperatorTheory.IsNearlyInvariant`. -/
theorem isNearlyInvariant_def (T : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsNearlyInvariant T M = (∀ g : H, T g ∈ M → g ∈ M) := (rfl)

/-- Definitional characterization of `OperatorTheory.IsNearlyInvariant`. -/
@[simp, grind =]
theorem isNearlyInvariant_iff {T : H →L[ℂ] H} {M : Submodule ℂ H} :
    IsNearlyInvariant T M ↔ ∀ g : H, T g ∈ M → g ∈ M := Iff.rfl

/-- The whole space `⊤` is nearly invariant under every bounded operator. -/
theorem isNearlyInvariant_top (T : H →L[ℂ] H) : IsNearlyInvariant T ⊤ :=
  fun _ _ ↦ Submodule.mem_top

/-- Near invariance under the identity operator holds for every subspace. -/
theorem isNearlyInvariant_id (M : Submodule ℂ H) :
    IsNearlyInvariant (ContinuousLinearMap.id ℂ H) M :=
  fun _ hg ↦ hg

/-- Near invariance is closed under binary intersections of subspaces. -/
theorem isNearlyInvariant_inf {T : H →L[ℂ] H} {M₁ M₂ : Submodule ℂ H}
    (h₁ : IsNearlyInvariant T M₁) (h₂ : IsNearlyInvariant T M₂) :
    IsNearlyInvariant T (M₁ ⊓ M₂) :=
  fun g hg ↦ ⟨h₁ g hg.1, h₂ g hg.2⟩

/-- Near invariance is closed under arbitrary infima `sInf` of subspaces. -/
theorem isNearlyInvariant_sInf {T : H →L[ℂ] H} {S : Set (Submodule ℂ H)}
    (hS : ∀ M ∈ S, IsNearlyInvariant T M) : IsNearlyInvariant T (sInf S) := by
  intro g hg
  rw [Submodule.mem_sInf] at hg ⊢
  exact fun M hM ↦ hS M hM g (hg M hM)

/-- Near invariance is closed under arbitrary indexed infima `iInf` of subspaces. -/
theorem isNearlyInvariant_iInf {ι : Sort*} {T : H →L[ℂ] H} {M : ι → Submodule ℂ H}
    (hM : ∀ i, IsNearlyInvariant T (M i)) : IsNearlyInvariant T (⨅ i, M i) :=
  isNearlyInvariant_sInf <| by rintro _ ⟨i, rfl⟩; exact hM i

/-- Near invariance is closed under operator composition. -/
theorem isNearlyInvariant_comp {T₁ T₂ : H →L[ℂ] H} {M : Submodule ℂ H}
    (h₁ : IsNearlyInvariant T₁ M) (h₂ : IsNearlyInvariant T₂ M) :
    IsNearlyInvariant (T₁ ∘L T₂) M :=
  fun g hg ↦ h₂ g (h₁ (T₂ g) hg)

/-- Near invariance under $T$ implies near invariance under every nonnegative power $T^n$. -/
theorem isNearlyInvariant_pow {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (h : IsNearlyInvariant T M) (n : ℕ) : IsNearlyInvariant (T ^ n) M := by
  induction n with
  | zero => exact isNearlyInvariant_id M
  | succ k ih =>
    intro g hg
    rw [pow_succ', mul_apply_eq_comp] at hg
    exact ih g (h ((T ^ k) g) hg)

/-- **Discrete semigroup closure.** If $M$ is nearly $T_i$-invariant for every $i \in \iota$,
then $M$ is nearly invariant under any finite product $\prod_k T_{i_k}^{n_k}$ of powers. -/
theorem isNearlyInvariant_list_prod_pow {ι : Type*} (T : ι → H →L[ℂ] H) {M : Submodule ℂ H}
    (h : ∀ i, IsNearlyInvariant (T i) M) (l : List (ι × ℕ)) :
    IsNearlyInvariant (l.map fun p ↦ T p.1 ^ p.2).prod M := by
  induction l with
  | nil => exact isNearlyInvariant_id M
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons]
    exact isNearlyInvariant_comp (isNearlyInvariant_pow (h p.1) p.2) ih

/-- The smallest closed nearly $T$-invariant subspace of $H$ containing a vector $f \in H$. -/
def cyclicNearlyInvariant (T : H →L[ℂ] H) (f : H) : Submodule ℂ H :=
  sInf {M : Submodule ℂ H | IsClosed (M : Set H) ∧ IsNearlyInvariant T M ∧ f ∈ M}

/-- Explicit definitional equation for `OperatorTheory.cyclicNearlyInvariant`. -/
theorem cyclicNearlyInvariant_def (T : H →L[ℂ] H) (f : H) :
    cyclicNearlyInvariant T f =
      sInf {M : Submodule ℂ H | IsClosed (M : Set H) ∧ IsNearlyInvariant T M ∧ f ∈ M} := (rfl)

/-- Every vector belongs to its cyclic closed nearly invariant subspace. -/
theorem mem_cyclicNearlyInvariant_self (T : H →L[ℂ] H) (f : H) :
    f ∈ cyclicNearlyInvariant T f := by
  rw [cyclicNearlyInvariant_def, Submodule.mem_sInf]
  exact fun _ hM ↦ hM.2.2

/-- The cyclic closed nearly invariant subspace is closed. -/
theorem isClosed_cyclicNearlyInvariant (T : H →L[ℂ] H) (f : H) :
    IsClosed (cyclicNearlyInvariant T f : Set H) := by
  rw [cyclicNearlyInvariant_def, Submodule.coe_sInf]
  exact isClosed_biInter fun _ hM ↦ hM.1

/-- The cyclic closed nearly invariant subspace is nearly $T$-invariant. -/
theorem isNearlyInvariant_cyclicNearlyInvariant (T : H →L[ℂ] H) (f : H) :
    IsNearlyInvariant T (cyclicNearlyInvariant T f) :=
  isNearlyInvariant_sInf fun _ hM ↦ hM.2.1

/-- Minimality of `OperatorTheory.cyclicNearlyInvariant`: any closed nearly $T$-invariant subspace
containing $f$ contains `cyclicNearlyInvariant T f`. -/
theorem cyclicNearlyInvariant_le {T : H →L[ℂ] H} {f : H} {M : Submodule ℂ H}
    (hM_closed : IsClosed (M : Set H)) (hM_inv : IsNearlyInvariant T M) (hf : f ∈ M) :
    cyclicNearlyInvariant T f ≤ M :=
  sInf_le ⟨hM_closed, hM_inv, hf⟩

/-- **Similarity invariance of near invariance.** A bounded linear equivalence intertwining
$T_1$ and $T_2$ preserves near invariance of subspaces. -/
theorem isNearlyInvariant_map_iff_of_conj
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} (C : H₁ ≃L[ℂ] H₂)
    (hconj : C.toContinuousLinearMap ∘L T₁ ∘L C.symm.toContinuousLinearMap = T₂)
    (M : Submodule ℂ H₁) :
    IsNearlyInvariant T₁ M ↔ IsNearlyInvariant T₂ (M.map C.toLinearMap) := by
  have hCT : ∀ x : H₁, T₂ (C x) = C (T₁ x) := fun x ↦ by
    rw [← hconj]; simp
  constructor
  · intro h₁ y hy
    have hy' : T₂ (C (C.symm y)) ∈ M.map C.toLinearMap := by simpa using hy
    rw [hCT] at hy'
    rcases hy' with ⟨x, hxM, hx_eq⟩
    have hx : T₁ (C.symm y) ∈ M := by
      have : x = T₁ (C.symm y) := C.injective hx_eq
      rwa [← this]
    exact ⟨C.symm y, h₁ (C.symm y) hx, C.apply_symm_apply y⟩
  · intro h₂ x hx
    have hCx : T₂ (C x) ∈ M.map C.toLinearMap := by
      rw [hCT]; exact ⟨T₁ x, hx, rfl⟩
    rcases h₂ (C x) hCx with ⟨x', hx'M, hx'_eq⟩
    rwa [← C.injective hx'_eq]

/-- **Similarity invariance of cyclic nearly invariant subspaces.** -/
theorem cyclicNearlyInvariant_map_of_conj
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} (C : H₁ ≃L[ℂ] H₂)
    (hconj : C.toContinuousLinearMap ∘L T₁ ∘L C.symm.toContinuousLinearMap = T₂) (f : H₁) :
    (cyclicNearlyInvariant T₁ f).map C.toLinearMap = cyclicNearlyInvariant T₂ (C f) := by
  have hconj' : C.symm.toContinuousLinearMap ∘L T₂ ∘L C.toContinuousLinearMap = T₁ := by
    ext x
    have := congrArg (fun L : H₂ →L[ℂ] H₂ ↦ C.symm (L (C x))) hconj
    simpa using this.symm
  have hclosed_map : ∀ N : Submodule ℂ H₁, IsClosed (N : Set H₁) →
      IsClosed ((N.map C.toLinearMap : Submodule ℂ H₂) : Set H₂) := fun N hN ↦ by
    change IsClosed (C '' (N : Set H₁))
    exact C.toHomeomorph.isClosedMap _ hN
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    have hpre : (cyclicNearlyInvariant T₂ (C f)).comap C.toLinearMap =
        (cyclicNearlyInvariant T₂ (C f)).map C.symm.toLinearMap := by
      ext x
      simp only [Submodule.mem_comap, Submodule.mem_map]
      exact ⟨fun hx ↦ ⟨C x, hx, C.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
        change C x ∈ cyclicNearlyInvariant T₂ (C f)
        have hxy : C.symm y = x := hyx
        rw [← hxy, C.apply_symm_apply]
        exact hy⟩
    rw [hpre]
    refine cyclicNearlyInvariant_le ?_ ?_ ?_
    · change IsClosed (C.symm '' (cyclicNearlyInvariant T₂ (C f) : Set H₂))
      exact C.symm.toHomeomorph.isClosedMap _ (isClosed_cyclicNearlyInvariant T₂ (C f))
    · exact (isNearlyInvariant_map_iff_of_conj C.symm
        (by simpa [ContinuousLinearEquiv.symm_symm] using hconj') _).mp
        (isNearlyInvariant_cyclicNearlyInvariant T₂ (C f))
    · exact ⟨C f, mem_cyclicNearlyInvariant_self T₂ (C f), C.symm_apply_apply f⟩
  · exact cyclicNearlyInvariant_le
      (hclosed_map _ (isClosed_cyclicNearlyInvariant T₁ f))
      ((isNearlyInvariant_map_iff_of_conj C hconj _).mp
        (isNearlyInvariant_cyclicNearlyInvariant T₁ f))
      ⟨f, mem_cyclicNearlyInvariant_self T₁ f, rfl⟩

/-- A subspace $M \subseteq H$ is *nearly invariant for a one-parameter operator family*
$(T(t))_{t \ge 0}$ if whenever $T(t) f \in M$ for some $t > 0$, then $f \in M$. -/
def IsNearlySemigroupInvariant (T : ℝ≥0 → H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∀ f : H, (∃ t : ℝ≥0, 0 < t ∧ T t f ∈ M) → f ∈ M

/-- Explicit propositional formula for `OperatorTheory.IsNearlySemigroupInvariant`. -/
theorem isNearlySemigroupInvariant_def (T : ℝ≥0 → H →L[ℂ] H) (M : Submodule ℂ H) :
    IsNearlySemigroupInvariant T M = (∀ f : H, (∃ t : ℝ≥0, 0 < t ∧ T t f ∈ M) → f ∈ M) := (rfl)

/-- Definitional characterization of `OperatorTheory.IsNearlySemigroupInvariant`. -/
@[simp, grind =]
theorem isNearlySemigroupInvariant_iff {T : ℝ≥0 → H →L[ℂ] H} {M : Submodule ℂ H} :
    IsNearlySemigroupInvariant T M ↔ ∀ f : H, (∃ t : ℝ≥0, 0 < t ∧ T t f ∈ M) → f ∈ M := Iff.rfl

/-- Near semigroup invariance holds if and only if $M$ is nearly $T(t)$-invariant for every
$t > 0$. -/
theorem isNearlySemigroupInvariant_iff_forall_pos {T : ℝ≥0 → H →L[ℂ] H} {M : Submodule ℂ H} :
    IsNearlySemigroupInvariant T M ↔ ∀ t : ℝ≥0, 0 < t → IsNearlyInvariant (T t) M :=
  ⟨fun h t ht f hf ↦ h f ⟨t, ht, hf⟩, fun h f ⟨t, ht, hf⟩ ↦ h t ht f hf⟩

/-- The whole space `⊤` is nearly semigroup invariant for every family $T$. -/
theorem isNearlySemigroupInvariant_top (T : ℝ≥0 → H →L[ℂ] H) :
    IsNearlySemigroupInvariant T ⊤ :=
  fun _ _ ↦ Submodule.mem_top

/-- Near semigroup invariance is closed under binary intersections. -/
theorem isNearlySemigroupInvariant_inf {T : ℝ≥0 → H →L[ℂ] H} {M₁ M₂ : Submodule ℂ H}
    (h₁ : IsNearlySemigroupInvariant T M₁) (h₂ : IsNearlySemigroupInvariant T M₂) :
    IsNearlySemigroupInvariant T (M₁ ⊓ M₂) :=
  fun f ⟨t, ht, htf⟩ ↦ ⟨h₁ f ⟨t, ht, htf.1⟩, h₂ f ⟨t, ht, htf.2⟩⟩

/-- Near semigroup invariance is closed under arbitrary infima `sInf`. -/
theorem isNearlySemigroupInvariant_sInf {T : ℝ≥0 → H →L[ℂ] H} {S : Set (Submodule ℂ H)}
    (hS : ∀ M ∈ S, IsNearlySemigroupInvariant T M) : IsNearlySemigroupInvariant T (sInf S) := by
  intro f ⟨t, ht, htf⟩
  rw [Submodule.mem_sInf] at htf ⊢
  exact fun M hM ↦ hS M hM f ⟨t, ht, htf M hM⟩

/-- Near semigroup invariance is closed under arbitrary indexed infima `iInf`. -/
theorem isNearlySemigroupInvariant_iInf {ι : Sort*} {T : ℝ≥0 → H →L[ℂ] H}
    {M : ι → Submodule ℂ H} (hM : ∀ i, IsNearlySemigroupInvariant T (M i)) :
    IsNearlySemigroupInvariant T (⨅ i, M i) :=
  isNearlySemigroupInvariant_sInf <| by rintro _ ⟨i, rfl⟩; exact hM i

/-- The smallest closed nearly semigroup-invariant subspace containing a vector $f \in H$. -/
def cyclicNearlySemigroupInvariant (T : ℝ≥0 → H →L[ℂ] H) (f : H) : Submodule ℂ H :=
  sInf {M : Submodule ℂ H | IsClosed (M : Set H) ∧ IsNearlySemigroupInvariant T M ∧ f ∈ M}

/-- Explicit definitional equation for `OperatorTheory.cyclicNearlySemigroupInvariant`. -/
theorem cyclicNearlySemigroupInvariant_def (T : ℝ≥0 → H →L[ℂ] H) (f : H) :
    cyclicNearlySemigroupInvariant T f =
      sInf {M : Submodule ℂ H | IsClosed (M : Set H) ∧ IsNearlySemigroupInvariant T M ∧ f ∈ M} :=
  (rfl)

/-- Every vector belongs to its cyclic closed nearly semigroup-invariant subspace. -/
theorem mem_cyclicNearlySemigroupInvariant_self (T : ℝ≥0 → H →L[ℂ] H) (f : H) :
    f ∈ cyclicNearlySemigroupInvariant T f := by
  rw [cyclicNearlySemigroupInvariant_def, Submodule.mem_sInf]
  exact fun _ hM ↦ hM.2.2

/-- The cyclic closed nearly semigroup-invariant subspace is closed. -/
theorem isClosed_cyclicNearlySemigroupInvariant (T : ℝ≥0 → H →L[ℂ] H) (f : H) :
    IsClosed (cyclicNearlySemigroupInvariant T f : Set H) := by
  rw [cyclicNearlySemigroupInvariant_def, Submodule.coe_sInf]
  exact isClosed_biInter fun _ hM ↦ hM.1

/-- The cyclic closed nearly semigroup-invariant subspace is nearly semigroup-invariant. -/
theorem isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant
    (T : ℝ≥0 → H →L[ℂ] H) (f : H) :
    IsNearlySemigroupInvariant T (cyclicNearlySemigroupInvariant T f) :=
  isNearlySemigroupInvariant_sInf fun _ hM ↦ hM.2.1

/-- Minimality of `OperatorTheory.cyclicNearlySemigroupInvariant`: any closed nearly
semigroup-invariant
subspace containing $f$ contains `cyclicNearlySemigroupInvariant T f`. -/
theorem cyclicNearlySemigroupInvariant_le {T : ℝ≥0 → H →L[ℂ] H} {f : H} {M : Submodule ℂ H}
    (hM_closed : IsClosed (M : Set H)) (hM_inv : IsNearlySemigroupInvariant T M) (hf : f ∈ M) :
    cyclicNearlySemigroupInvariant T f ≤ M :=
  sInf_le ⟨hM_closed, hM_inv, hf⟩

/-- **Similarity invariance of near semigroup invariance.** -/
theorem isNearlySemigroupInvariant_map_iff_of_conj
    {T₁ : ℝ≥0 → H₁ →L[ℂ] H₁} {T₂ : ℝ≥0 → H₂ →L[ℂ] H₂} (C : H₁ ≃L[ℂ] H₂)
    (hconj : ∀ t : ℝ≥0, C.toContinuousLinearMap ∘L T₁ t ∘L C.symm.toContinuousLinearMap = T₂ t)
    (M : Submodule ℂ H₁) :
    IsNearlySemigroupInvariant T₁ M ↔ IsNearlySemigroupInvariant T₂ (M.map C.toLinearMap) := by
  simp_rw [isNearlySemigroupInvariant_iff_forall_pos]
  exact forall₂_congr fun t _ ↦ isNearlyInvariant_map_iff_of_conj C (hconj t) M

/-- **Similarity invariance of cyclic nearly semigroup-invariant subspaces.** -/
theorem cyclicNearlySemigroupInvariant_map_of_conj
    {T₁ : ℝ≥0 → H₁ →L[ℂ] H₁} {T₂ : ℝ≥0 → H₂ →L[ℂ] H₂} (C : H₁ ≃L[ℂ] H₂)
    (hconj : ∀ t : ℝ≥0, C.toContinuousLinearMap ∘L T₁ t ∘L C.symm.toContinuousLinearMap = T₂ t)
    (f : H₁) :
    (cyclicNearlySemigroupInvariant T₁ f).map C.toLinearMap =
      cyclicNearlySemigroupInvariant T₂ (C f) := by
  have hconj' : ∀ t : ℝ≥0,
      C.symm.toContinuousLinearMap ∘L T₂ t ∘L C.toContinuousLinearMap = T₁ t := fun t ↦ by
    ext x
    have := congrArg (fun L : H₂ →L[ℂ] H₂ ↦ C.symm (L (C x))) (hconj t)
    simpa using this.symm
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    have hpre : (cyclicNearlySemigroupInvariant T₂ (C f)).comap C.toLinearMap =
        (cyclicNearlySemigroupInvariant T₂ (C f)).map C.symm.toLinearMap := by
      ext x
      simp only [Submodule.mem_comap, Submodule.mem_map]
      exact ⟨fun hx ↦ ⟨C x, hx, C.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
        change C x ∈ cyclicNearlySemigroupInvariant T₂ (C f)
        have hxy : C.symm y = x := hyx
        rw [← hxy, C.apply_symm_apply]
        exact hy⟩
    rw [hpre]
    refine cyclicNearlySemigroupInvariant_le ?_ ?_ ?_
    · change IsClosed (C.symm '' (cyclicNearlySemigroupInvariant T₂ (C f) : Set H₂))
      exact C.symm.toHomeomorph.isClosedMap _ (isClosed_cyclicNearlySemigroupInvariant T₂ (C f))
    · exact (isNearlySemigroupInvariant_map_iff_of_conj C.symm
        (fun t ↦ by simpa [ContinuousLinearEquiv.symm_symm] using hconj' t) _).mp
        (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant T₂ (C f))
    · exact ⟨C f, mem_cyclicNearlySemigroupInvariant_self T₂ (C f), C.symm_apply_apply f⟩
  · refine cyclicNearlySemigroupInvariant_le ?_ ?_
      ⟨f, mem_cyclicNearlySemigroupInvariant_self T₁ f, rfl⟩
    · change IsClosed (C '' (cyclicNearlySemigroupInvariant T₁ f : Set H₁))
      exact C.toHomeomorph.isClosedMap _ (isClosed_cyclicNearlySemigroupInvariant T₁ f)
    · exact (isNearlySemigroupInvariant_map_iff_of_conj C hconj _).mp
        (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant T₁ f)

/-- Positive witness on `ℂ`: the zero subspace is nearly invariant under the identity operator. -/
theorem isNearlyInvariant_id_bot_complex :
    IsNearlyInvariant (ContinuousLinearMap.id ℂ ℂ) (⊥ : Submodule ℂ ℂ) :=
  isNearlyInvariant_id ⊥

/-- Negative witness on `ℂ`: the zero subspace is not nearly invariant under the zero operator. -/
theorem not_isNearlyInvariant_zero_bot_complex :
    ¬ IsNearlyInvariant (0 : ℂ →L[ℂ] ℂ) (⊥ : Submodule ℂ ℂ) := fun h ↦
  one_ne_zero (Submodule.mem_bot ℂ |>.mp (h 1 (by simp)))

/-- Positive witness on `ℂ`: the zero subspace is nearly invariant under the constant identity
semigroup. -/
theorem isNearlySemigroupInvariant_const_id_bot_complex :
    IsNearlySemigroupInvariant (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℂ ℂ) (⊥ : Submodule ℂ ℂ) :=
  fun _ ⟨_, _, hf⟩ ↦ hf

/-- Negative witness on `ℂ`: the zero subspace is not nearly invariant under the zero semigroup. -/
theorem not_isNearlySemigroupInvariant_const_zero_bot_complex :
    ¬ IsNearlySemigroupInvariant (fun _ : ℝ≥0 ↦ (0 : ℂ →L[ℂ] ℂ)) (⊥ : Submodule ℂ ℂ) := fun h ↦
  one_ne_zero (Submodule.mem_bot ℂ |>.mp (h 1 ⟨1, zero_lt_one, by simp⟩))

end OperatorNearInvariance

end OperatorTheory

open OperatorTheory TauCeti

namespace Hardy

/-! ### Near $S^\dagger$-invariance on $H^2(\mathbb{T})$ and Toeplitz kernels -/

section HardyNearInvariance

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

/-- A subspace $M \subseteq H^2(\mathbb{T})$ is *nearly $S^\dagger$-invariant* if every $f \in M$
vanishing at the origin ($F_f(0) = 0$) satisfies $S^\dagger f \in M$. -/
def IsNearlyBackwardShiftInvariant (M : Submodule ℂ HardySpace) : Prop :=
  ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint hardyShift f ∈ M

/-- Explicit propositional formula for `Hardy.IsNearlyBackwardShiftInvariant`. -/
theorem isNearlyBackwardShiftInvariant_def (M : Submodule ℂ HardySpace) :
    IsNearlyBackwardShiftInvariant M =
      (∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint hardyShift f ∈ M) := (rfl)

/-- Definitional characterization of `Hardy.IsNearlyBackwardShiftInvariant`. -/
@[simp, grind =]
theorem isNearlyBackwardShiftInvariant_iff {M : Submodule ℂ HardySpace} :
    IsNearlyBackwardShiftInvariant M ↔
      ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint hardyShift f ∈ M := Iff.rfl

private lemma adjoint_hardyShift_comp_hardyShift (g : HardySpace) :
    ContinuousLinearMap.adjoint hardyShift (hardyShift g) = g := by
  apply hardyBasis.repr.injective
  ext n
  rw [hardyBasis_repr_adjoint_hardyShift, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis n]
  exact ({ toLinearMap := (hardyShift : HardySpace →ₗ[ℂ] HardySpace)
           norm_map' := norm_hardyShift_apply } : HardySpace →ₗᵢ[ℂ] HardySpace).inner_map_map _ _

/-- A Hardy function belongs to the range of `hardyShift` if and only if its disk function
vanishes at the origin. -/
theorem mem_range_hardyShift_iff (f : HardySpace) :
    f ∈ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) ↔ f.diskFunction 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    change (hardyShift g).diskFunction 0 = 0
    rw [diskFunction_hardyShift g (by norm_num), zero_mul]
  · intro hf0
    refine ⟨ContinuousLinearMap.adjoint hardyShift f, ?_⟩
    have h := eq_smul_add_hardyShift f
    rw [hf0, zero_smul, zero_add] at h
    exact h.symm

/-- Near $S^\dagger$-invariance on `TauCeti.HardySpace` is equivalent to near $S$-invariance. -/
theorem isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift
    (M : Submodule ℂ HardySpace) :
    IsNearlyBackwardShiftInvariant M ↔ IsNearlyInvariant hardyShift M := by
  constructor
  · intro hM g hg
    have h0 : (hardyShift g).diskFunction 0 = 0 := by
      rw [diskFunction_hardyShift g (by norm_num), zero_mul]
    simpa only [adjoint_hardyShift_comp_hardyShift] using hM (hardyShift g) hg h0
  · intro hM f hf hf0
    apply hM
    have h := eq_smul_add_hardyShift f
    rw [hf0, zero_smul, zero_add] at h
    rwa [← h]

/-- Every Toeplitz kernel $\ker T_F$ ($F \in L^\infty(\mathbb{T})$) is closed in
`TauCeti.HardySpace`. -/
theorem isClosed_ker_toeplitz (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsClosed ((toeplitz F).ker : Set HardySpace) :=
  (toeplitz F).isClosed_ker

/-- Every Toeplitz kernel $\ker T_F$ ($F \in L^\infty(\mathbb{T})$) is nearly $T_\theta$-invariant
for every inner multiplier $\theta$. -/
theorem isNearlyInvariant_toeplitz_ker_toeplitz
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsNearlyInvariant (toeplitz θ) (toeplitz F).ker := by
  intro g hg
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff] at hg ⊢
  rw [Submodule.mem_orthogonal] at hg ⊢
  intro x hx
  let xH : HardySpace := ⟨x, hx⟩
  have h0 : ⟪(toeplitz θ xH : L2T), F • (toeplitz θ g : L2T)⟫_ℂ = 0 :=
    hg (toeplitz θ xH : L2T) (toeplitz θ xH).property
  rw [← h0, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hxθ : (toeplitz θ xH : L2T) = θ • x := by
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  have hgθ : (toeplitz θ g : L2T) = θ • (g : L2T) := by
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  rw [hxθ, hgθ]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) F (g : L2T),
    Lp.coeFn_lpSMul (r := 2) F (θ • (g : L2T)),
    Lp.coeFn_lpSMul (r := 2) θ x, Lp.coeFn_lpSMul (r := 2) θ (g : L2T),
    hθ.ae_norm_eq_one] with t hFg hFθg hθx hθg h1
  rw [RCLike.inner_apply, RCLike.inner_apply, hFg, hFθg, hθx]
  simp only [Pi.smul_apply', smul_eq_mul, hθg, map_mul]
  have hθ1 : starRingEnd ℂ (θ t) * θ t = 1 := by
    rw [Complex.conj_mul', h1]; norm_num
  calc F t * (g : L2T) t * starRingEnd ℂ (x t)
      = (starRingEnd ℂ (θ t) * θ t) * (F t * (g : L2T) t * starRingEnd ℂ (x t)) := by
          rw [hθ1, one_mul]
    _ = F t * (θ t * (g : L2T) t) * (starRingEnd ℂ (θ t) * starRingEnd ℂ (x t)) := by ring

/-- Dividing a function in a Toeplitz kernel $\ker T_F$ by an inner factor $\theta$ keeps it in
$\ker T_F$. -/
theorem mem_ker_toeplitz_of_eq_toeplitz_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {f g : HardySpace}
    (hf : f ∈ (toeplitz F).ker) (hfg : f = toeplitz θ g) :
    g ∈ (toeplitz F).ker :=
  isNearlyInvariant_toeplitz_ker_toeplitz hθ F g (hfg ▸ hf)

/-- Every Toeplitz kernel $\ker T_F$ ($F \in L^\infty(\mathbb{T})$) is nearly $S^\dagger$-invariant.
-/
theorem isNearlyBackwardShiftInvariant_ker_toeplitz
    (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsNearlyBackwardShiftInvariant (toeplitz F).ker := by
  rw [isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift, hardyShift_def]
  exact isNearlyInvariant_toeplitz_ker_toeplitz (isInnerMultiplier_fourierLp_natCast 1) F

/-- Every model space `Hardy.modelSpace θ` is nearly $T_\varphi$-invariant for every inner
multiplier $\varphi$. -/
theorem isNearlyInvariant_toeplitz_modelSpace
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsInnerMultiplier φ)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsNearlyInvariant (toeplitz φ) (modelSpace θ) := by
  have hker : modelSpace θ = (toeplitz (star θ)).ker := by
    ext f
    exact mem_modelSpace_iff_toeplitz_star_eq_zero θ f
  rw [hker]
  exact isNearlyInvariant_toeplitz_ker_toeplitz hφ (star θ)

/-- Every model space `Hardy.modelSpace θ` is nearly $S^\dagger$-invariant. -/
theorem isNearlyBackwardShiftInvariant_modelSpace
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsNearlyBackwardShiftInvariant (modelSpace θ) := by
  rw [isNearlyBackwardShiftInvariant_iff_isNearlyInvariant_hardyShift, hardyShift_def]
  exact isNearlyInvariant_toeplitz_modelSpace (isInnerMultiplier_fourierLp_natCast 1) θ

/-- Positive witness on `TauCeti.HardySpace`: the whole space `⊤` is nearly $S^\dagger$-invariant.
-/
theorem isNearlyBackwardShiftInvariant_top :
    IsNearlyBackwardShiftInvariant (⊤ : Submodule ℂ HardySpace) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Negative witness on `TauCeti.HardySpace`: the range of `hardyShift` is not nearly
$S^\dagger$-invariant. -/
theorem not_isNearlyBackwardShiftInvariant_range_hardyShift :
    ¬ IsNearlyBackwardShiftInvariant
      (LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace)) := by
  intro h
  have h1 : hardyBasis 1 ∈ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) :=
    ⟨hardyBasis 0, hardyShift_hardyBasis 0⟩
  have h10 : (hardyBasis 1).diskFunction 0 = 0 := by
    rw [HardySpace.diskFunction_hardyBasis, pow_one]
  have h0 : hardyBasis 0 ∈ LinearMap.range (hardyShift : HardySpace →ₗ[ℂ] HardySpace) := by
    simpa only [adjoint_hardyShift_hardyBasis_succ] using h (hardyBasis 1) h1 h10
  have h00 := (mem_range_hardyShift_iff (hardyBasis 0)).mp h0
  rw [HardySpace.diskFunction_hardyBasis, pow_zero] at h00
  exact one_ne_zero h00

end HardyNearInvariance

end Hardy
