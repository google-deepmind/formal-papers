/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.Plasticity
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Expand-Contract Plasticity for Binary Distance Functions

This module provides the binary-distance-function compatibility API
`Metric.IsExpandContractPlasticOn` bridged onto the canonical pseudometric plasticity predicate
`Metric.IsExpandContractPlastic` from `PaperLib.Analysis.Normed.Plasticity`, together with the
Naimpally--Piotrowski--Wingler (2006) consequences
(`Metric.exists_dist_lt_of_totallyBounded_of_exists_dist_gt`,
`Metric.isometry_of_totallyBounded_of_forall_dist_le`,
`Metric.isExpandContractPlasticOn_dist_of_totallyBounded`). All results in this module are proved
under standard Lean axioms.

## Main definitions

* `Metric.IsExpandContractPlasticOn`: predicate asserting that every bijective non-expansive
  self-map with respect to a binary distance function $d : X \to X \to \mathbb{R}$ is a
  $d$-isometry.

## Main results

* `Metric.isExpandContractPlasticOn_iff_noncontractive`: equivalence between bijective
  non-expansive and bijective non-contractive self-maps preserving $d$.
* `Metric.isExpandContractPlasticOn_dist_iff`: bridge equivalence showing that on any
  pseudometric space `X`, `Metric.IsExpandContractPlasticOn (dist : X → X → ℝ)` is equivalent
  to the canonical predicate `Metric.IsExpandContractPlastic X`.
* `Metric.isometry_of_totallyBounded_of_forall_dist_le`: Naimpally--Piotrowski--Wingler
  Corollary 1.2: every non-contractive self-map of a totally bounded pseudometric space is an
  isometry.
* `Metric.exists_dist_lt_of_totallyBounded_of_exists_dist_gt`: Naimpally--Piotrowski--Wingler
  Theorem 1.1: if $(X, d)$ is a totally bounded pseudometric space and $f : X \to X$ strictly
  increases the distance between some pair of points, then $f$ strictly decreases the distance
  between some pair of points.
* `Metric.isExpandContractPlasticOn_dist_of_totallyBounded`,
  `Metric.isExpandContractPlasticOn_dist_of_compactSpace`: every totally bounded (in particular,
  compact) pseudometric space has expand-contract plastic distance `dist`.
* `Metric.isExpandContractPlasticOn_dist_Icc_real`,
  `Metric.not_isExpandContractPlasticOn_dist_real`: non-vacuity on $[0, 1]$ and sharpness
  counterexample on $\mathbb{R}$.

## References

* S. A. Naimpally, Z. Piotrowski, and E. J. Wingler, *Plasticity in metric spaces*,
  J. Math. Anal. Appl. **313** (2006), no. 1, 38--48, `doi:10.1016/j.jmaa.2005.04.070`.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Grad. Stud. Math. **33**,
  Amer. Math. Soc., Providence, RI, 2001, `doi:10.1090/gsm/033`.
* Olesia Zavarzina, *On expand-contract plasticity in quasi-metric spaces*, arXiv:2207.11513
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Function Set

namespace Metric

section Definitions

variable {X : Type*}

/-- A binary distance function $d : X \to X \to \mathbb{R}$ is *expand-contract plastic* if every
bijective $d$-non-expansive self-map $f : X \to X$ preserves $d$ identically. -/
@[expose]
def IsExpandContractPlasticOn (d : X → X → ℝ) : Prop :=
  ∀ f : X → X, Function.Bijective f → (∀ x y : X, d (f x) (f y) ≤ d x y) →
    ∀ x y : X, d (f x) (f y) = d x y

/-- Definitional unfolding of `Metric.IsExpandContractPlasticOn`. -/
lemma isExpandContractPlasticOn_def (d : X → X → ℝ) :
    IsExpandContractPlasticOn d =
      (∀ f : X → X, Function.Bijective f → (∀ x y : X, d (f x) (f y) ≤ d x y) →
        ∀ x y : X, d (f x) (f y) = d x y) := rfl

/-- Equational characterization of `Metric.IsExpandContractPlasticOn`. -/
@[simp, grind =]
lemma isExpandContractPlasticOn_iff {d : X → X → ℝ} :
    IsExpandContractPlasticOn d ↔
      ∀ f : X → X, Function.Bijective f → (∀ x y : X, d (f x) (f y) ≤ d x y) →
        ∀ x y : X, d (f x) (f y) = d x y := Iff.rfl

private lemma eq_of_bijective_inv {d : X → X → ℝ} {R : ℝ → ℝ → Prop}
    (h : ∀ g : X → X, Function.Bijective g → (∀ a b : X, R (d (g a) (g b)) (d a b)) →
      ∀ a b : X, d (g a) (g b) = d a b)
    {f : X → X} (hbij : Function.Bijective f)
    (hf : ∀ x y : X, R (d x y) (d (f x) (f y))) (x y : X) :
    d (f x) (f y) = d x y := by
  let e := Equiv.ofBijective f hbij
  have hinv : ∀ a b : X, R (d (e.symm a) (e.symm b)) (d a b) := fun a b ↦ by
    have h1 := hf (e.symm a) (e.symm b)
    rwa [Equiv.ofBijective_apply_symm_apply f hbij a,
      Equiv.ofBijective_apply_symm_apply f hbij b] at h1
  have hiso := h e.symm e.symm.bijective hinv (f x) (f y)
  rw [Equiv.ofBijective_symm_apply_apply f hbij x,
    Equiv.ofBijective_symm_apply_apply f hbij y] at hiso
  exact hiso.symm

/-- A binary distance function is expand-contract plastic if and only if every bijective
$d$-non-contractive self-map preserves $d$ identically. -/
theorem isExpandContractPlasticOn_iff_noncontractive {d : X → X → ℝ} :
    IsExpandContractPlasticOn d ↔
      ∀ f : X → X, Function.Bijective f → (∀ x y : X, d x y ≤ d (f x) (f y)) →
        ∀ x y : X, d (f x) (f y) = d x y :=
  ⟨fun h _ hbij hnc ↦ eq_of_bijective_inv (R := (· ≤ ·)) h hbij hnc,
    fun h _ hbij hne ↦ eq_of_bijective_inv (R := fun u v ↦ v ≤ u) h hbij hne⟩

/-- On any pseudometric space `X`, `Metric.IsExpandContractPlasticOn (dist : X → X → ℝ)` is
equivalent to `Metric.IsExpandContractPlastic X`. -/
theorem isExpandContractPlasticOn_dist_iff [PseudoMetricSpace X] :
    IsExpandContractPlasticOn (dist : X → X → ℝ) ↔ IsExpandContractPlastic X :=
  isExpandContractPlastic_iff_dist.symm

end Definitions

section TotallyBoundedPlasticity

variable {X : Type*}

/-- **Naimpally--Piotrowski--Wingler Corollary 1.2**: Every non-contractive self-map $f : X \to X$
of a totally bounded pseudometric space $(X, d)$ is an isometry. -/
theorem isometry_of_totallyBounded_of_forall_dist_le [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {f : X → X}
    (hnc : ∀ x y : X, dist x y ≤ dist (f x) (f y)) : Isometry f :=
  isometry_of_antilipschitzWith_one_of_totallyBounded htb
    (AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      simpa only [NNReal.coe_one, one_mul] using hnc x y)

/-- **Naimpally--Piotrowski--Wingler Theorem 1.1**: If $(X, d)$ is a totally bounded pseudometric
space and $f : X \to X$ strictly increases the distance between some pair of points $p, q \in X$,
then there exist points $r, s \in X$ such that $d(f(r), f(s)) < d(r, s)$. -/
theorem exists_dist_lt_of_totallyBounded_of_exists_dist_gt [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {f : X → X}
    (hex : ∃ p q : X, dist p q < dist (f p) (f q)) :
    ∃ r s : X, dist (f r) (f s) < dist r s := by
  by_contra! hnc
  obtain ⟨p, q, hpq⟩ := hex
  have hiso := isometry_of_totallyBounded_of_forall_dist_le htb hnc
  exact hpq.ne (hiso.dist_eq p q).symm

/-- Every totally bounded pseudometric space has expand-contract plastic distance `dist`. -/
theorem isExpandContractPlasticOn_dist_of_totallyBounded [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) :
    IsExpandContractPlasticOn (dist : X → X → ℝ) :=
  isExpandContractPlasticOn_dist_iff.mpr (isExpandContractPlastic_of_totallyBounded htb)

/-- Every compact pseudometric space has expand-contract plastic distance `dist`. -/
theorem isExpandContractPlasticOn_dist_of_compactSpace [PseudoMetricSpace X] [CompactSpace X] :
    IsExpandContractPlasticOn (dist : X → X → ℝ) :=
  isExpandContractPlasticOn_dist_iff.mpr isExpandContractPlastic_of_compactSpace

end TotallyBoundedPlasticity

section Witnesses

/-- The compact unit interval $[0, 1] \subset \mathbb{R}$ has expand-contract plastic distance
`dist`. -/
theorem isExpandContractPlasticOn_dist_Icc_real :
    IsExpandContractPlasticOn (dist : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ) :=
  isExpandContractPlasticOn_dist_iff.mpr (isExpandContractPlastic_Icc_real 0 1)

/-- The unbounded real line $\mathbb{R}$ does not have expand-contract plastic distance `dist`:
$x \mapsto x / 2$ is a bijective non-expansive self-map that fails to preserve distances. -/
theorem not_isExpandContractPlasticOn_dist_real :
    ¬ IsExpandContractPlasticOn (dist : ℝ → ℝ → ℝ) :=
  fun h ↦ not_isExpandContractPlastic_real (isExpandContractPlasticOn_dist_iff.mp h)

end Witnesses

end Metric
