/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.ExpandingMap

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Periodic, Limit, and S-Limit Shadowing on Pseudometric and Compact Metric Spaces

This module extends classical one-sided pseudo-orbit shadowing (`Dynamics.HasShadowingProperty` from
`PaperLib.Dynamics.Circle.ExpandingMap`) to periodic, asymptotic, and s-limit shadowing on arbitrary
pseudometric and compact metric spaces. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Periodic and asymptotic pseudo-orbits**: periodic $\delta$-pseudo-orbits
  (`Dynamics.IsPeriodicPseudoOrbit`), asymptotic pseudo-orbits (`Dynamics.IsAsymptoticPseudoOrbit`),
  and asymptotic $\delta$-pseudo-orbits (`Dynamics.IsAsymptoticDeltaPseudoOrbit`).
- **Shadowing properties**: periodic shadowing (`Dynamics.HasPeriodicShadowing`), limit shadowing
  (`Dynamics.HasLimitShadowing`), and s-limit shadowing (`Dynamics.HasSLimitShadowing`).
- **Implications**: s-limit shadowing implies classical shadowing (`hasShadowingProperty`), implies
  limit shadowing unconditionally for surjective self-maps (`hasLimitShadowing_of_surjective`), and
  implies limit shadowing for every continuous self-map on a compact metric space
  (`hasLimitShadowing`) via convergence to the eventual invariant core
  $\bigcap_{m \ge 0} f^m(X)$.
- **Non-vacuity and separation witnesses**: constant maps on arbitrary pseudometric spaces and the
  identity multiplication map `circleMulMap 1` on `UnitAddCircle`.

## Main definitions

* `Dynamics.IsPeriodicPseudoOrbit`, `Dynamics.IsAsymptoticPseudoOrbit`,
  `Dynamics.IsAsymptoticDeltaPseudoOrbit`: periodic and asymptotic pseudo-orbit predicates.
* `Dynamics.HasPeriodicShadowing`, `Dynamics.HasLimitShadowing`, `Dynamics.HasSLimitShadowing`:
  periodic, limit, and s-limit shadowing properties.

## Main results

* `Dynamics.isAsymptoticPseudoOrbit_iterate`, `Dynamics.IsAsymptoticPseudoOrbit.shift`,
  `Dynamics.IsPeriodicPseudoOrbit.isPseudoOrbit`: basic orbit and shift properties.
* `Dynamics.HasSLimitShadowing.hasShadowingProperty`,
  `Dynamics.HasSLimitShadowing.hasLimitShadowing_of_surjective`,
  `Dynamics.HasSLimitShadowing.hasLimitShadowing`: implications from s-limit shadowing to
  classical shadowing and limit shadowing.
* `Dynamics.hasSLimitShadowing_const`, `Dynamics.hasLimitShadowing_const`,
  `Dynamics.hasPeriodicShadowing_const`, `Dynamics.not_hasPeriodicShadowing_circleMulMap_one`,
  `Dynamics.not_hasSLimitShadowing_circleMulMap_one`: concrete positive and negative witnesses on
  pseudometric spaces and `UnitAddCircle`.

## References

* T. Eirola, O. Nevanlinna, and S. Yu. Pilyugin, *Limit shadowing property*, Numer. Funct. Anal.
  Optim. **18** (1997), no. 1–2, 75–92.
* S. Yu. Pilyugin, *Shadowing in Dynamical Systems*, Lecture Notes in Mathematics **1706**,
  Springer-Verlag, Berlin, 1999.
* K. Sakai, *Various shadowing properties for positively expansive maps*, Topology Appl. **131**
  (2003), no. 1, 15–31.
* Jozef Bobok, Jernej Činč, Piotr Oprocha, Serge Troubetzkoy, *S-limit shadowing is generic for
  continuous Lebesgue measure-preserving circle maps*, arXiv:2104.03999 (2021) (source licensed
  under CC BY 4.0).

## Tags

topological dynamics, shadowing, periodic shadowing, limit shadowing, s-limit shadowing
-/

public section

namespace Dynamics

open Filter Function Set
open scoped Topology

section PseudoMetricDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `x : ℕ → X` is a periodic `δ`-pseudo-orbit of period `N ≥ 1` for `f : X → X` if it
is a `δ`-pseudo-orbit and satisfies `x (k + N) = x k` for all `k : ℕ`. -/
@[expose] def IsPeriodicPseudoOrbit (f : X → X) (δ : ℝ) (N : ℕ) (x : ℕ → X) : Prop :=
  IsPseudoOrbit f δ x ∧ 0 < N ∧ ∀ k : ℕ, x (k + N) = x k

/-- Pointwise characterization of `Dynamics.IsPeriodicPseudoOrbit`. -/
@[simp, grind =]
lemma isPeriodicPseudoOrbit_iff {f : X → X} {δ : ℝ} {N : ℕ} {x : ℕ → X} :
    IsPeriodicPseudoOrbit f δ N x ↔ IsPseudoOrbit f δ x ∧ 0 < N ∧ ∀ k : ℕ, x (k + N) = x k :=
  Iff.rfl

/-- Definitional equality for `Dynamics.IsPeriodicPseudoOrbit`. -/
lemma isPeriodicPseudoOrbit_def (f : X → X) (δ : ℝ) (N : ℕ) (x : ℕ → X) :
    IsPeriodicPseudoOrbit f δ N x = (IsPseudoOrbit f δ x ∧ 0 < N ∧ ∀ k : ℕ, x (k + N) = x k) :=
  propext isPeriodicPseudoOrbit_iff

/-- Every periodic pseudo-orbit forgets its periodicity to yield an underlying `δ`-pseudo-orbit. -/
theorem IsPeriodicPseudoOrbit.isPseudoOrbit {f : X → X} {δ : ℝ} {N : ℕ} {x : ℕ → X}
    (h : IsPeriodicPseudoOrbit f δ N x) : IsPseudoOrbit f δ x :=
  h.1

/-- A sequence `x : ℕ → X` is an asymptotic pseudo-orbit of `f : X → X` if
`dist (f (x k)) (x (k + 1)) → 0` as `k → ∞`. -/
@[expose] def IsAsymptoticPseudoOrbit (f : X → X) (x : ℕ → X) : Prop :=
  Tendsto (fun k : ℕ ↦ dist (f (x k)) (x (k + 1))) atTop (𝓝 0)

/-- Characterization of `Dynamics.IsAsymptoticPseudoOrbit`. -/
@[simp, grind =]
lemma isAsymptoticPseudoOrbit_iff {f : X → X} {x : ℕ → X} :
    IsAsymptoticPseudoOrbit f x ↔
      Tendsto (fun k : ℕ ↦ dist (f (x k)) (x (k + 1))) atTop (𝓝 0) :=
  Iff.rfl

/-- Definitional equality for `Dynamics.IsAsymptoticPseudoOrbit`. -/
lemma isAsymptoticPseudoOrbit_def (f : X → X) (x : ℕ → X) :
    IsAsymptoticPseudoOrbit f x =
      Tendsto (fun k : ℕ ↦ dist (f (x k)) (x (k + 1))) atTop (𝓝 0) :=
  propext isAsymptoticPseudoOrbit_iff

/-- Every true forward orbit `n ↦ f^[n] y` is an asymptotic pseudo-orbit. -/
theorem isAsymptoticPseudoOrbit_iterate (f : X → X) (y : X) :
    IsAsymptoticPseudoOrbit f (fun n ↦ f^[n] y) := by
  have hzero : (fun k : ℕ ↦ dist (f (f^[k] y)) (f^[k + 1] y)) = fun _ ↦ (0 : ℝ) := by
    funext k
    rw [iterate_succ_apply', dist_self]
  rw [isAsymptoticPseudoOrbit_iff, hzero]
  exact tendsto_const_nhds

/-- Shifting an asymptotic pseudo-orbit by `K : ℕ` yields an asymptotic pseudo-orbit. -/
theorem IsAsymptoticPseudoOrbit.shift {f : X → X} {x : ℕ → X}
    (hx : IsAsymptoticPseudoOrbit f x) (K : ℕ) :
    IsAsymptoticPseudoOrbit f (fun n ↦ x (n + K)) := by
  rw [isAsymptoticPseudoOrbit_iff] at hx ⊢
  simpa only [Function.comp_def, Nat.add_right_comm] using hx.comp (tendsto_add_atTop_nat K)

/-- A sequence `x : ℕ → X` is an asymptotic `δ`-pseudo-orbit of `f : X → X` if it is both a
`δ`-pseudo-orbit and an asymptotic pseudo-orbit. -/
@[expose] def IsAsymptoticDeltaPseudoOrbit (f : X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  IsPseudoOrbit f δ x ∧ IsAsymptoticPseudoOrbit f x

/-- Characterization of `Dynamics.IsAsymptoticDeltaPseudoOrbit`. -/
@[simp, grind =]
lemma isAsymptoticDeltaPseudoOrbit_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsAsymptoticDeltaPseudoOrbit f δ x ↔
      IsPseudoOrbit f δ x ∧ IsAsymptoticPseudoOrbit f x :=
  Iff.rfl

/-- Definitional equality for `Dynamics.IsAsymptoticDeltaPseudoOrbit`. -/
lemma isAsymptoticDeltaPseudoOrbit_def (f : X → X) (δ : ℝ) (x : ℕ → X) :
    IsAsymptoticDeltaPseudoOrbit f δ x =
      (IsPseudoOrbit f δ x ∧ IsAsymptoticPseudoOrbit f x) :=
  propext isAsymptoticDeltaPseudoOrbit_iff

/-- Periodic shadowing property: for every `ε > 0` there exists `δ > 0` such that every periodic
`δ`-pseudo-orbit is `ε`-shadowed by a periodic point of `f`. -/
@[expose] def HasPeriodicShadowing (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (x : ℕ → X), IsPeriodicPseudoOrbit f δ N x →
    ∃ y ∈ periodicPts f, Shadows f ε x y

/-- Characterization of `Dynamics.HasPeriodicShadowing`. -/
@[simp, grind =]
lemma hasPeriodicShadowing_iff {f : X → X} :
    HasPeriodicShadowing f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (x : ℕ → X), IsPeriodicPseudoOrbit f δ N x →
        ∃ y ∈ periodicPts f, Shadows f ε x y :=
  Iff.rfl

/-- Definitional equality for `Dynamics.HasPeriodicShadowing`. -/
lemma hasPeriodicShadowing_def (f : X → X) :
    HasPeriodicShadowing f =
      (∀ ε > 0, ∃ δ > 0, ∀ (N : ℕ) (x : ℕ → X), IsPeriodicPseudoOrbit f δ N x →
        ∃ y ∈ periodicPts f, Shadows f ε x y) :=
  propext hasPeriodicShadowing_iff

/-- Limit shadowing property: every asymptotic pseudo-orbit `x` is asymptotically traced by the
forward orbit of some point `p : X`, i.e. `dist (f^[n] p) (x n) → 0`. -/
@[expose] def HasLimitShadowing (f : X → X) : Prop :=
  ∀ x : ℕ → X, IsAsymptoticPseudoOrbit f x →
    ∃ p : X, Tendsto (fun n : ℕ ↦ dist (f^[n] p) (x n)) atTop (𝓝 0)

/-- Characterization of `Dynamics.HasLimitShadowing`. -/
@[simp, grind =]
lemma hasLimitShadowing_iff {f : X → X} :
    HasLimitShadowing f ↔
      ∀ x : ℕ → X, IsAsymptoticPseudoOrbit f x →
        ∃ p : X, Tendsto (fun n : ℕ ↦ dist (f^[n] p) (x n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Definitional equality for `Dynamics.HasLimitShadowing`. -/
lemma hasLimitShadowing_def (f : X → X) :
    HasLimitShadowing f =
      (∀ x : ℕ → X, IsAsymptoticPseudoOrbit f x →
        ∃ p : X, Tendsto (fun n : ℕ ↦ dist (f^[n] p) (x n)) atTop (𝓝 0)) :=
  propext hasLimitShadowing_iff

/-- S-limit shadowing property: for every `ε > 0` there exists `δ > 0` such that every
`δ`-pseudo-orbit is `ε`-shadowed, and every asymptotic `δ`-pseudo-orbit is simultaneously
`ε`-shadowed and asymptotically traced by a common point `p : X`. -/
@[expose] def HasSLimitShadowing (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    (∀ x : ℕ → X, IsPseudoOrbit f δ x → ∃ p : X, Shadows f ε x p) ∧
    (∀ x : ℕ → X, IsAsymptoticDeltaPseudoOrbit f δ x →
      ∃ p : X, Shadows f ε x p ∧ Tendsto (fun n : ℕ ↦ dist (f^[n] p) (x n)) atTop (𝓝 0))

/-- Characterization of `Dynamics.HasSLimitShadowing`. -/
@[simp, grind =]
lemma hasSLimitShadowing_iff {f : X → X} :
    HasSLimitShadowing f ↔
      ∀ ε > 0, ∃ δ > 0,
        (∀ x : ℕ → X, IsPseudoOrbit f δ x → ∃ p : X, Shadows f ε x p) ∧
        (∀ x : ℕ → X, IsAsymptoticDeltaPseudoOrbit f δ x →
          ∃ p : X, Shadows f ε x p ∧ Tendsto (fun n : ℕ ↦ dist (f^[n] p) (x n)) atTop (𝓝 0)) :=
  Iff.rfl

/-- Definitional equality for `Dynamics.HasSLimitShadowing`. -/
lemma hasSLimitShadowing_def (f : X → X) :
    HasSLimitShadowing f =
      (∀ ε > 0, ∃ δ > 0,
        (∀ x : ℕ → X, IsPseudoOrbit f δ x → ∃ p : X, Shadows f ε x p) ∧
        (∀ x : ℕ → X, IsAsymptoticDeltaPseudoOrbit f δ x →
          ∃ p : X, Shadows f ε x p ∧ Tendsto (fun n : ℕ ↦ dist (f^[n] p) (x n)) atTop (𝓝 0))) :=
  propext hasSLimitShadowing_iff

/-- On any pseudometric space, s-limit shadowing implies classical shadowing. -/
theorem HasSLimitShadowing.hasShadowingProperty {f : X → X} (hf : HasSLimitShadowing f) :
    HasShadowingProperty f := fun ε hε ↦ by
  obtain ⟨δ, hδ, hshad, _⟩ := hf ε hε
  exact ⟨δ, hδ, hshad⟩

private lemma exists_nat_tail_lt_of_asymptotic {f : X → X} {x : ℕ → X}
    (hx : IsAsymptoticPseudoOrbit f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, dist (f (x k)) (x (k + 1)) < δ := by
  have hev := Metric.tendsto_nhds.mp hx δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨N, fun k hk ↦
    by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN k hk⟩

private lemma hasLimitShadowing_of_preimage_tail {f : X → X} (hf : HasSLimitShadowing f)
    (hreach : ∀ (δ : ℝ), 0 < δ → ∀ (x : ℕ → X), IsAsymptoticPseudoOrbit f x →
      ∃ (N : ℕ) (u : ℕ → X),
        (∀ k ≥ N, dist (f (x k)) (x (k + 1)) < δ) ∧
        (∀ k < N, k + 1 < N → dist (f (u k)) (u (k + 1)) < δ) ∧
        (N = 0 ∨ dist (f (u (N - 1))) (x N) < δ)) :
    HasLimitShadowing f := by
  intro x hx
  obtain ⟨δ, hδ, -, hlim⟩ := hf 1 one_pos
  obtain ⟨N, u, htail, hpref, hlink⟩ := hreach δ hδ x hx
  let z : ℕ → X := fun k ↦ if k < N then u k else x k
  have hz_po : IsPseudoOrbit f δ z := fun k ↦ by
    by_cases hk1 : k + 1 < N
    · have hk : k < N := by omega
      simpa only [z, hk, hk1, ↓reduceIte] using hpref k hk hk1
    · by_cases hk : k < N
      · have hk_eq : k + 1 = N := by omega
        have hk_sub : k = N - 1 := by omega
        rcases hlink with rfl | hlnk
        · exact absurd hk (Nat.not_lt_zero _)
        · have hk1' : ¬ k + 1 < N := hk1
          simp only [z, hk, hk1', ↓reduceIte]
          rwa [hk_eq, hk_sub]
      · have hk1' : ¬ k + 1 < N := by omega
        simp only [z, hk, hk1', ↓reduceIte]
        exact htail k (not_lt.mp hk)
  have hz_as : IsAsymptoticPseudoOrbit f z := by
    rw [isAsymptoticPseudoOrbit_iff]
    refine hx.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hk' : ¬ k < N := not_lt.mpr hk
    have hk1' : ¬ k + 1 < N := by omega
    simp only [z, hk', hk1', ↓reduceIte]
  obtain ⟨p, -, hp_lim⟩ := hlim z ⟨hz_po, hz_as⟩
  exact ⟨p, hp_lim.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
    simp only [z, not_lt.mpr hn, ↓reduceIte]⟩)⟩

/-- On any pseudometric space, every surjective self-map with s-limit shadowing has limit
shadowing. -/
theorem HasSLimitShadowing.hasLimitShadowing_of_surjective {f : X → X}
    (hf : HasSLimitShadowing f) (hsurj : Surjective f) : HasLimitShadowing f := by
  refine hasLimitShadowing_of_preimage_tail hf fun δ hδ x hx ↦ ?_
  obtain ⟨N, htail⟩ := exists_nat_tail_lt_of_asymptotic hx hδ
  classical
  let prev : ℕ → X := fun j ↦ Nat.rec (x N) (fun _ y ↦ Classical.choose (hsurj y)) j
  have hprev : ∀ j : ℕ, f (prev (j + 1)) = prev j := fun j ↦
    Classical.choose_spec (hsurj (prev j))
  refine ⟨N, fun k ↦ prev (N - k), htail, fun k _ hk1 ↦ ?_, ?_⟩
  · have hsub : N - k = (N - (k + 1)) + 1 := by omega
    dsimp only
    rw [hsub, hprev, dist_self]
    exact hδ
  · rcases eq_or_ne N 0 with rfl | hN0
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hsub : N - (N - 1) = 1 := by omega
      have h1 : f (prev 1) = x N := hprev 0
      dsimp only
      rw [hsub, h1, dist_self]
      exact hδ

end PseudoMetricDefs

section CompactMetricLimitShadowing

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma exists_iterate_preimage_in_core {f : X → X} (hcont : Continuous f) [Nonempty X] :
    (⋂ m : ℕ, f^[m] '' Set.univ).Nonempty ∧
      ∀ y ∈ ⋂ m : ℕ, f^[m] '' Set.univ, ∃ z ∈ ⋂ m : ℕ, f^[m] '' Set.univ, f z = y := by
  let C : ℕ → Set X := fun m ↦ f^[m] '' Set.univ
  have hC_cpt : ∀ m : ℕ, IsCompact (C m) := fun m ↦ isCompact_univ.image (hcont.iterate m)
  have hC_cl : ∀ m : ℕ, IsClosed (C m) := fun m ↦ (hC_cpt m).isClosed
  have hC_ne : ∀ m : ℕ, (C m).Nonempty := fun m ↦ Set.univ_nonempty.image _
  have hC_anti : ∀ m : ℕ, C (m + 1) ⊆ C m := by
    rintro m y ⟨w, _, rfl⟩
    exact ⟨f w, Set.mem_univ _, (Function.iterate_succ_apply f m w).symm⟩
  have hK_ne : (⋂ m : ℕ, C m).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hC_anti hC_ne
      (hC_cpt 0) hC_cl
  refine ⟨hK_ne, fun y hy ↦ ?_⟩
  let P : ℕ → Set X := fun m ↦ {z : X | f z = y} ∩ C m
  have hP_anti : ∀ m : ℕ, P (m + 1) ⊆ P m := fun m z hz ↦ ⟨hz.1, hC_anti m hz.2⟩
  have hP_ne : ∀ m : ℕ, (P m).Nonempty := fun m ↦ by
    obtain ⟨w, _, hw⟩ := Set.mem_iInter.mp hy (m + 1)
    rw [Function.iterate_succ_apply'] at hw
    exact ⟨f^[m] w, hw, ⟨w, Set.mem_univ _, rfl⟩⟩
  have hP_cl : ∀ m : ℕ, IsClosed (P m) := fun m ↦
    (isClosed_singleton.preimage hcont).inter (hC_cl m)
  have hP_cpt : IsCompact (P 0) := (hC_cpt 0).of_isClosed_subset (hP_cl 0) Set.inter_subset_right
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed P hP_anti hP_ne hP_cpt hP_cl
  exact ⟨z, Set.mem_iInter.mpr fun m ↦ (Set.mem_iInter.mp hz m).2, (Set.mem_iInter.mp hz 0).1⟩

private lemma exists_iterate_ball_core {f : X → X} (hcont : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ u : X, ∃ y ∈ (⋂ m : ℕ, f^[m] '' Set.univ), dist (f^[M] u) y < δ / 2 := by
  let C : ℕ → Set X := fun m ↦ f^[m] '' Set.univ
  let K : Set X := ⋂ m : ℕ, C m
  let U : Set X := ⋃ y ∈ K, Metric.ball y (δ / 2)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hK_sub : K ⊆ U := fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self (half_pos hδ))
  let D : ℕ → Set X := fun m ↦ C m \ U
  have hD_cpt : ∀ m : ℕ, IsCompact (D m) := fun m ↦
    (isCompact_univ.image (hcont.iterate m)).diff hU_open
  have hD_cl : ∀ m : ℕ, IsClosed (D m) := fun m ↦ (hD_cpt m).isClosed
  have hD_anti : ∀ m : ℕ, D (m + 1) ⊆ D m := by
    rintro m y ⟨⟨w, _, rfl⟩, hyU⟩
    exact ⟨⟨f w, Set.mem_univ _, (Function.iterate_succ_apply f m w).symm⟩, hyU⟩
  by_contra! hnot
  have hD_ne : ∀ m : ℕ, (D m).Nonempty := fun m ↦ by
    obtain ⟨u, hu⟩ := hnot (m + 1) (Nat.le_add_left 1 m)
    refine ⟨f^[m + 1] u, ?_⟩
    have huU : f^[m + 1] u ∉ U := fun hmem ↦ by
      obtain ⟨y, hyK, hyb⟩ := Set.mem_iUnion₂.mp hmem
      exact (hu y hyK).not_gt (Metric.mem_ball.mp hyb)
    exact hD_anti m ⟨⟨u, Set.mem_univ _, rfl⟩, huU⟩
  obtain ⟨w, hw⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hD_anti hD_ne
      (hD_cpt 0) hD_cl
  exact (Set.mem_iInter.mp hw 0).2
    (hK_sub (Set.mem_iInter.mpr fun m ↦ (Set.mem_iInter.mp hw m).1))

private lemma exists_nat_tail_iterate_lt_of_asymptotic {f : X → X} (hcont : Continuous f)
    {x : ℕ → X} (hx : IsAsymptoticPseudoOrbit f x) :
    ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ k ≥ N, dist (f^[m] (x k)) (x (k + m)) < η := by
  intro m
  induction m with
  | zero =>
    intro η hη
    exact ⟨0, fun k _ ↦ by simpa only [Nat.add_zero, iterate_zero_apply, dist_self] using hη⟩
  | succ m ih =>
    intro η hη
    obtain ⟨ζ, hζ_pos, hζ⟩ :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hcont)
        (η / 2) (half_pos hη)
    obtain ⟨N₁, hN₁⟩ := ih ζ hζ_pos
    obtain ⟨N₂, hN₂⟩ := exists_nat_tail_lt_of_asymptotic hx (half_pos hη)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 : dist (f (f^[m] (x k))) (f (x (k + m))) < η / 2 :=
      hζ (hN₁ k ((le_max_left N₁ N₂).trans hk))
    have h2 : dist (f (x (k + m))) (x (k + m + 1)) < η / 2 :=
      hN₂ (k + m) ((le_max_right N₁ N₂).trans (hk.trans (Nat.le_add_right k m)))
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact (dist_triangle _ (f (x (k + m))) _).trans_lt (by linarith)

/-- **Compact Metric S-Limit Implies Limit Shadowing**: on any compact metric space, every
continuous self-map with the s-limit shadowing property also has the limit shadowing property. -/
theorem HasSLimitShadowing.hasLimitShadowing {f : X → X} (hf : HasSLimitShadowing f)
    (hcont : Continuous f) : HasLimitShadowing f := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · intro x; exact False.elim (hEmpty.false (x 0))
  refine hasLimitShadowing_of_preimage_tail hf fun δ hδ x hx ↦ ?_
  -- Step 1: Extract the invariant core `K`, uniform closeness after `M` steps, and tail indices.
  let K : Set X := ⋂ m : ℕ, f^[m] '' Set.univ
  obtain ⟨-, hK_surj⟩ := exists_iterate_preimage_in_core hcont
  obtain ⟨M, hM_pos, hM⟩ := exists_iterate_ball_core hcont hδ
  obtain ⟨N₁, hN₁⟩ := exists_nat_tail_iterate_lt_of_asymptotic hcont hx M (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_tail_lt_of_asymptotic hx hδ
  -- Step 2: Anchor `y ∈ K` within `δ` of `x (k₀ + M)`.
  let k₀ : ℕ := max N₁ N₂
  let N : ℕ := k₀ + M
  obtain ⟨y, hyK, hy_dist⟩ := hM (x k₀)
  have hy_xN : dist y (x N) < δ := by
    have hstep := hN₁ k₀ (le_max_left N₁ N₂)
    rw [dist_comm] at hy_dist
    exact (dist_triangle y (f^[M] (x k₀)) (x (k₀ + M))).trans_lt (by linarith)
  -- Step 3: Build a backward `f`-chain in `K` from `y` to form the prefix `u`.
  classical
  let stepBack : K → K := fun w ↦
    let h := hK_surj w.val w.property
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hstepBack : ∀ w : K, f (stepBack w).val = w.val := fun w ↦
    (Classical.choose_spec (hK_surj w.val w.property)).2
  let prev : ℕ → K := fun j ↦ stepBack^[j] ⟨y, hyK⟩
  have hprev : ∀ j : ℕ, f (prev (j + 1)).val = (prev j).val := fun j ↦ by
    dsimp only [prev]
    rw [Function.iterate_succ_apply', hstepBack]
  refine ⟨N, fun k ↦ (prev (N - k)).val, ?_, fun k _ hk1 ↦ ?_, ?_⟩
  · intro k hk
    exact hN₂ k ((le_max_right N₁ N₂).trans (le_trans (Nat.le_add_right k₀ M) hk))
  · have hsub : N - k = (N - (k + 1)) + 1 := by omega
    dsimp only
    rw [hsub, hprev, dist_self]
    exact hδ
  · refine Or.inr ?_
    have hN_pos : 1 ≤ N := hM_pos.trans (Nat.le_add_left M k₀)
    have hsub : N - (N - 1) = 1 := by omega
    dsimp only
    rw [hsub, hprev 0]
    simpa only [prev, Function.iterate_zero_apply] using hy_xN

end CompactMetricLimitShadowing

section Witnesses

/-- Every constant self-map on a pseudometric space has s-limit shadowing. -/
theorem hasSLimitShadowing_const {X : Type*} [PseudoMetricSpace X] (c : X) :
    HasSLimitShadowing (fun _ : X ↦ c) := by
  intro ε hε
  refine ⟨ε, hε, ?_, ?_⟩
  · intro x hx
    refine ⟨x 0, fun n ↦ ?_⟩
    cases n with
    | zero => simpa only [Function.iterate_zero_apply, dist_self] using hε
    | succ k =>
      simpa only [Function.iterate_succ_apply', Function.const_apply] using hx k
  · intro x hx
    refine ⟨x 0, fun n ↦ ?_, ?_⟩
    · cases n with
      | zero => simpa only [Function.iterate_zero_apply, dist_self] using hε
      | succ k =>
        simpa only [Function.iterate_succ_apply', Function.const_apply] using hx.1 k
    · have has := hx.2
      rw [isAsymptoticPseudoOrbit_iff] at has
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa only [Function.iterate_succ_apply', Function.const_apply] using has

/-- Every constant self-map on a pseudometric space has limit shadowing. -/
theorem hasLimitShadowing_const {X : Type*} [PseudoMetricSpace X] (c : X) :
    HasLimitShadowing (fun _ : X ↦ c) := by
  intro x hx
  rw [isAsymptoticPseudoOrbit_iff] at hx
  refine ⟨c, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Function.iterate_succ_apply', Function.const_apply] using hx

/-- Every constant self-map on a pseudometric space has periodic shadowing. -/
theorem hasPeriodicShadowing_const {X : Type*} [PseudoMetricSpace X] (c : X) :
    HasPeriodicShadowing (fun _ : X ↦ c) := by
  intro ε hε
  refine ⟨ε, hε, fun N x hx ↦ ?_⟩
  have hc_per : c ∈ periodicPts (fun _ : X ↦ c) := ⟨1, one_pos, rfl⟩
  refine ⟨c, hc_per, fun n ↦ ?_⟩
  cases n with
  | zero =>
    have h0 : x 0 = x N := (hx.2.2 0).symm.trans (by simp only [zero_add])
    have hN : N = (N - 1) + 1 := by have := hx.2.1; omega
    have hgoal := hx.1 (N - 1)
    rw [← hN, ← h0] at hgoal
    simpa only [Function.iterate_zero_apply] using hgoal
  | succ k =>
    simpa only [Function.iterate_succ_apply', Function.const_apply] using hx.1 k

/-- Negative witness: `circleMulMap 1` (the identity map on `UnitAddCircle`) does not satisfy
`HasPeriodicShadowing`. -/
theorem not_hasPeriodicShadowing_circleMulMap_one :
    ¬ HasPeriodicShadowing (circleMulMap 1) := by
  intro h
  obtain ⟨δ, hδ, hsh⟩ := (hasPeriodicShadowing_iff.mp h) (1 / 4) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  let N : ℕ := 2 * (m + 1)
  let s : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 2 := by
    dsimp only [s]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs_lt : s < δ := by
    have : 2 * s = 1 / ((m : ℝ) + 1) := by dsimp only [s]; field_simp
    linarith
  let idx : ℕ → ℕ := fun k ↦ if k % N ≤ m + 1 then k % N else N - (k % N)
  let x : ℕ → UnitAddCircle := fun k ↦ (((idx k : ℝ) * s : ℝ) : UnitAddCircle)
  have hpo : IsPeriodicPseudoOrbit (circleMulMap 1) δ N x := by
    refine ⟨fun k ↦ ?_, by positivity, fun k ↦ ?_⟩
    · have hmod_diff : idx k = idx (k + 1) + 1 ∨ idx (k + 1) = idx k + 1 := by
        let a : ℕ := k % N
        let b : ℕ := (k + 1) % N
        have ha_lt : a < N := Nat.mod_lt k (by positivity)
        have hb_eq : b = (a + 1) % N := Nat.add_mod k 1 N
        change (if a ≤ m + 1 then a else N - a) = (if b ≤ m + 1 then b else N - b) + 1 ∨
          (if b ≤ m + 1 then b else N - b) = (if a ≤ m + 1 then a else N - a) + 1
        rcases eq_or_ne (a + 1) N with heq | hne
        · have hb0 : b = 0 := by rw [hb_eq, heq, Nat.mod_self]
          rw [hb0]
          split_ifs <;> omega
        · have hb1 : b = a + 1 := by rw [hb_eq, Nat.mod_eq_of_lt (by omega)]
          rw [hb1]
          split_ifs <;> omega
      have hdiff : |(idx k : ℝ) * s - (idx (k + 1) : ℝ) * s| = s := by
        rcases hmod_diff with h | h <;> rw [h] <;> push_cast
        · rw [show ((idx (k + 1) : ℝ) + 1) * s - (idx (k + 1) : ℝ) * s = s by ring,
            abs_of_pos hs_pos]
        · rw [show (idx k : ℝ) * s - ((idx k : ℝ) + 1) * s = -s by ring, abs_neg,
            abs_of_pos hs_pos]
      simp only [x, circleMulMap_apply, one_smul]
      exact (UnitAddCircle.dist_coe_eq_abs_of_le_half (hdiff.le.trans hs_le)).trans_lt
        (hdiff.trans_lt hs_lt)
    · simp only [x, idx, Nat.add_mod_right]
  obtain ⟨y, -, hy⟩ := hsh N x hpo
  have hy0 : dist y (x 0) < 1 / 4 := by
    simpa only [Function.iterate_zero_apply] using hy 0
  have hym : dist y (x (m + 1)) < 1 / 4 := by
    simpa only [circleMulMap_iterate, one_pow, circleMulMap_apply, one_smul] using hy (m + 1)
  have hx0 : x 0 = ((0 : ℝ) : UnitAddCircle) := by
    simp only [x, idx, Nat.zero_mod, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_mul]
  have hxm : x (m + 1) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    have hmod_m : (m + 1) % N = m + 1 := Nat.mod_eq_of_lt (by dsimp [N]; omega)
    have hidx : idx (m + 1) = m + 1 := by simp only [idx, hmod_m, le_refl, ↓reduceIte]
    simp only [x, hidx, s]
    congr 1
    push_cast
    field_simp
  have hdist : dist (x 0) (x (m + 1)) = 1 / 2 := by
    rw [hx0, hxm, UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]
    norm_num
  linarith [dist_triangle_left (x 0) (x (m + 1)) y]

/-- Negative witness: `circleMulMap 1` (the identity map on `UnitAddCircle`) does not satisfy
`HasSLimitShadowing`. -/
theorem not_hasSLimitShadowing_circleMulMap_one : ¬ HasSLimitShadowing (circleMulMap 1) :=
  fun h ↦ not_hasShadowingProperty_circleMulMap_one h.hasShadowingProperty

end Witnesses

end Dynamics
