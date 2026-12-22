/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import PaperLib.Topology.MetricSpace.NegativeType.GeneralizedRoundness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg

/-!
# Polygonal Equalities, Strict $p$-Negative Type, and Affine Dependence

This module develops the theory of $p$-polygonal equalities on pseudometric and metric spaces,
their equivalence with isotropic zero-sum quadratic forms and strict $p$-negative type, and their
geometric realization in inner-product spaces at the Euclidean exponent $p = 2$:

1. **Polygonal equalities and nontrivial polygonal equalities (`Metric.IsPolygonalEquality`,
   `Metric.IsNontrivialPolygonalEquality`, `Metric.HasNontrivialPolygonalEquality`)**:
   signed-weight $p$-polygonal equalities, coalesced signed-weight nontriviality without assuming
   decidable equality on the ambient space, a criterion for injective disjoint vertex tuples,
   and invariance under injective isometries and isometric equivalences.
2. **Zero-sum quadratic equivalence and positive-weight canonical form
   (`Metric.hasNontrivialPolygonalEquality_iff_exists_zeroSumSubmodule_inner_eq_zero`,
   `Metric.hasNontrivialPolygonalEquality_fintype_iff`,
   `Metric.hasNontrivialPolygonalEquality_iff_exists_positive_weights`)**:
   equivalence between nontrivial $p$-polygonal equalities, nonzero isotropic vectors in
   the zero-sum hyperplane $F_0$, and normalized polygonal equalities with strictly positive
   weights on pairwise distinct vertices.
3. **Characterization of strict $p$-negative type
   (`Metric.isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality`,
   `Metric.mem_setOf_hasNontrivialPolygonalEquality_iff`)**:
   the Doust–Weston equivalence between strict $p$-negative type and the absence of nontrivial
   $p$-polygonal equalities for all $p \in \mathbb{R}$ via the intermediate value theorem, and the
   exponent locus $[ \wp(X), \infty )$ on finite metric spaces.
4. **Inner-product $2$-polygonal equalities and the affine-dependence kernel
   (`Metric.affineDepSubmodule`, `Metric.inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq`,
   `Metric.inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq_of_rclike`,
   `Metric.isAffineDependent_iff_hasNontrivialPolygonalEquality_two`,
   `Metric.isLeast_pNegativeTypeGap_two`, `Metric.pNegativeTypeGap_two_eq_sInf`)**:
   the affine-dependence submodule, the quadratic norm-squared formula on real and `RCLike`
   inner-product spaces, equivalence between affine dependence and $2$-polygonal equalities, and
   the variational formula for the $2$-negative type gap $\Gamma_2(s)$.
5. **Concrete benchmarks**: nonexistence of nontrivial $p$-polygonal equalities on $\{0, 1\}
   \subset \mathbb{R}$ for all $p \in \mathbb{R}$, nonexistence at $p = 1$ on $\{0, 1, 2\} \subset
   \mathbb{R}$, and existence at $p = 2$ on $\{0, 1, 2\} \subset \mathbb{R}$. All results hold
   under standard Lean axioms.

## Main definitions

* `Metric.IsPolygonalEquality`: signed-weight $p$-polygonal equality relation.
* `Metric.IsNontrivialPolygonalEquality`: nontrivial $p$-polygonal equality whose coalesced
  signed weight measure is nonzero at some vertex.
* `Metric.HasNontrivialPolygonalEquality`: existence of a nontrivial $p$-polygonal equality in a
  pseudometric space.
* `Metric.affineDepSubmodule`: submodule of zero-sum affine dependence vectors for an indexed
  family in a real module.

## Main results

* `Metric.isNontrivialPolygonalEquality_of_injective_elim`,
  `Isometry.hasNontrivialPolygonalEquality`,
  `IsometryEquiv.hasNontrivialPolygonalEquality_iff`: injective-tuple nontriviality criterion and
  isometric invariance.
* `Metric.hasNontrivialPolygonalEquality_iff_exists_zeroSumSubmodule_inner_eq_zero`,
  `Metric.hasNontrivialPolygonalEquality_fintype_iff`,
  `Metric.hasNontrivialPolygonalEquality_iff_exists_positive_weights`: equivalence between
  nontrivial $p$-polygonal equalities, nonzero isotropic vectors in $F_0$, and strictly positive
  normalized forms.
* `Metric.isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality`,
  `Metric.mem_setOf_hasNontrivialPolygonalEquality_iff`: characterization of strict $p$-negative
  type by absence of nontrivial $p$-polygonal equalities.
* `Metric.affineDepSubmodule_eq_bot_iff_affineIndependent`,
  `Metric.inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq`,
  `Metric.inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq_of_rclike`,
  `Metric.mem_affineDepSubmodule_iff_inner_pDistLin_two`,
  `Metric.isAffineDependent_iff_hasNontrivialPolygonalEquality_two`: Euclidean quadratic identity
  and affine-dependence characterization of $2$-polygonal equalities.
* `Metric.isLeast_pNegativeTypeGap_two`, `Metric.pNegativeTypeGap_two_eq_sInf`: variational
  formula for the $2$-negative type gap $\Gamma_2(s)$.
* `Metric.not_hasNontrivialPolygonalEquality_pair_zero_one`,
  `Metric.not_hasNontrivialPolygonalEquality_collinear_three_one`,
  `Metric.hasNontrivialPolygonalEquality_collinear_three_two`: benchmark examples.

## References

* I. Doust and A. Weston, *Polygonal equalities and $p$-negative type*,
  Proc. Amer. Math. Soc. Ser. B (2025), doi:10.1090/bproc/263.
* H. Li and A. Weston, *Strict $p$-negative type of a metric space*,
  Positivity (2010), doi:10.1007/s11117-009-0035-2.
* C. J. Lennard, A. M. Tonge, and A. Weston, *Generalized roundness and negative type*,
  Michigan Math. J. (1997), doi:10.1307/mmj/1029005619.
* M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*,
  Springer-Verlag, Berlin (1997), doi:10.1007/978-3-642-04295-9.
* J. H. Wells and L. R. Williams, *Embeddings and Extensions in Analysis*,
  Springer-Verlag, Berlin (1975), doi:10.1007/978-3-642-66037-5.
* Ian Doust, Anthony Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming
  cubes*, arXiv:2404.06684 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Polygonal Equalities and Nontrivial Polygonal Equalities -/

namespace Metric

section PolygonalDefinitions

/-- A **$p$-polygonal equality** in a pseudometric space $X$: finite configurations
$x : \mathrm{Fin}\,s \to X$ and $y : \mathrm{Fin}\,t \to X$ with real weights
$m : \mathrm{Fin}\,s \to \mathbb{R}$ and $n : \mathrm{Fin}\,t \to \mathbb{R}$ satisfying
$\sum_i m_i = \sum_j n_j$ and
$$\sum_{i, j} m_i n_j d(x_i, y_j)^p
  = \sum_{i_1 < i_2} m_{i_1} m_{i_2} d(x_{i_1}, x_{i_2})^p
  + \sum_{j_1 < j_2} n_{j_1} n_{j_2} d(y_{j_1}, y_{j_2})^p.$$ -/
def IsPolygonalEquality {p : ℝ} {X : Type*} [PseudoMetricSpace X] {s t : ℕ}
    (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) : Prop :=
  (∑ i : Fin s, m i = ∑ j : Fin t, n j) ∧
    (∑ i : Fin s, ∑ j : Fin t, m i * n j * distPow p (x i) (y j) =
      (∑ i₁ : Fin s, ∑ i₂ ∈ Finset.Ioi i₁, m i₁ * m i₂ * distPow p (x i₁) (x i₂)) +
        (∑ j₁ : Fin t, ∑ j₂ ∈ Finset.Ioi j₁, n j₁ * n j₂ * distPow p (y j₁) (y j₂)))

/-- Definitional unfolding of `Metric.IsPolygonalEquality`. -/
theorem isPolygonalEquality_def {p : ℝ} {X : Type*} [PseudoMetricSpace X] {s t : ℕ}
    (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) :
    IsPolygonalEquality (p := p) x y m n =
      ((∑ i : Fin s, m i = ∑ j : Fin t, n j) ∧
        (∑ i : Fin s, ∑ j : Fin t, m i * n j * distPow p (x i) (y j) =
          (∑ i₁ : Fin s, ∑ i₂ ∈ Finset.Ioi i₁, m i₁ * m i₂ * distPow p (x i₁) (x i₂)) +
            (∑ j₁ : Fin t, ∑ j₂ ∈ Finset.Ioi j₁, n j₁ * n j₂ * distPow p (y j₁) (y j₂)))) := by
  rfl

/-- Characterization of `Metric.IsPolygonalEquality`. -/
@[simp, grind =]
theorem isPolygonalEquality_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] {s t : ℕ}
    (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) :
    IsPolygonalEquality (p := p) x y m n ↔
      (∑ i : Fin s, m i = ∑ j : Fin t, n j) ∧
        (∑ i : Fin s, ∑ j : Fin t, m i * n j * distPow p (x i) (y j) =
          (∑ i₁ : Fin s, ∑ i₂ ∈ Finset.Ioi i₁, m i₁ * m i₂ * distPow p (x i₁) (x i₂)) +
            (∑ j₁ : Fin t, ∑ j₂ ∈ Finset.Ioi j₁, n j₁ * n j₂ * distPow p (y j₁) (y j₂))) := by
  rfl

/-- For strictly positive exponents $p > 0$, `Metric.IsPolygonalEquality` is equivalent to the
same balance and quadratic equations written with real powers $\mathrm{dist}(u, v)^p$. -/
theorem isPolygonalEquality_iff_rpow {p : ℝ} {X : Type*} [PseudoMetricSpace X] (hp : 0 < p)
    {s t : ℕ} (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) :
    IsPolygonalEquality (p := p) x y m n ↔
      (∑ i : Fin s, m i = ∑ j : Fin t, n j) ∧
        (∑ i : Fin s, ∑ j : Fin t, m i * n j * dist (x i) (y j) ^ p =
          (∑ i₁ : Fin s, ∑ i₂ ∈ Finset.Ioi i₁, m i₁ * m i₂ * dist (x i₁) (x i₂) ^ p) +
            (∑ j₁ : Fin t, ∑ j₂ ∈ Finset.Ioi j₁, n j₁ * n j₂ * dist (y j₁) (y j₂) ^ p)) := by
  simp_rw [isPolygonalEquality_iff, distPow_of_pos hp]

/-- A **nontrivial $p$-polygonal equality** in $X$: a $p$-polygonal equality whose coalesced
signed weight measure $\sum_i m_i \delta_{x_i} - \sum_j n_j \delta_{y_j}$ is nonzero at some
point $z \in X$. -/
def IsNontrivialPolygonalEquality {p : ℝ} {X : Type*} [PseudoMetricSpace X] {s t : ℕ}
    (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) : Prop :=
  IsPolygonalEquality (p := p) x y m n ∧
    ∃ z : X, by
      classical
      exact (∑ i : Fin s, if x i = z then m i else 0) ≠
        ∑ j : Fin t, if y j = z then n j else 0

/-- Definitional unfolding of `Metric.IsNontrivialPolygonalEquality`. -/
theorem isNontrivialPolygonalEquality_def {p : ℝ} {X : Type*} [PseudoMetricSpace X] {s t : ℕ}
    (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) :
    IsNontrivialPolygonalEquality (p := p) x y m n =
      (IsPolygonalEquality (p := p) x y m n ∧
        ∃ z : X, by
          classical
          exact (∑ i : Fin s, if x i = z then m i else 0) ≠
            ∑ j : Fin t, if y j = z then n j else 0) := by
  rfl

/-- Characterization of `Metric.IsNontrivialPolygonalEquality`. -/
@[simp, grind =]
theorem isNontrivialPolygonalEquality_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] {s t : ℕ}
    (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) :
    IsNontrivialPolygonalEquality (p := p) x y m n ↔
      IsPolygonalEquality (p := p) x y m n ∧
        ∃ z : X, by
          classical
          exact (∑ i : Fin s, if x i = z then m i else 0) ≠
            ∑ j : Fin t, if y j = z then n j else 0 := by
  rfl

private lemma sum_ite_eq_of_injective {α β : Type*} [Fintype α] {f : α → β}
    (hf : Function.Injective f) (w : α → ℝ) (a₀ : α)
    [∀ a, Decidable (f a = f a₀)] :
    (∑ a : α, if f a = f a₀ then w a else 0) = w a₀ := by
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha
    simp [hf.ne ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private lemma sum_ite_eq_zero_of_ne {α β : Type*} [Fintype α] {f : α → β} (w : α → ℝ) {u : β}
    [∀ a, Decidable (f a = u)] (hne : ∀ a, f a ≠ u) :
    (∑ a : α, if f a = u then w a else 0) = 0 :=
  Finset.sum_eq_zero fun a _ ↦ by simp [hne a]

/-- If the combined vertex tuple `Sum.elim x y` is injective and at least one weight is nonzero,
then any $p$-polygonal equality on $(x, y, m, n)$ is nontrivial. -/
theorem isNontrivialPolygonalEquality_of_injective_elim {p : ℝ} {X : Type*} [PseudoMetricSpace X]
    {s t : ℕ} {x : Fin s → X} {y : Fin t → X} {m : Fin s → ℝ} {n : Fin t → ℝ}
    (hpol : IsPolygonalEquality (p := p) x y m n) (hinj : Function.Injective (Sum.elim x y))
    (hne : (∃ i : Fin s, m i ≠ 0) ∨ (∃ j : Fin t, n j ≠ 0)) :
    IsNontrivialPolygonalEquality (p := p) x y m n := by
  rw [isNontrivialPolygonalEquality_iff]
  classical
  have hx : Function.Injective x := hinj.comp Sum.inl_injective
  have hy : Function.Injective y := hinj.comp Sum.inr_injective
  refine ⟨hpol, ?_⟩
  rcases hne with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · refine ⟨x i₀, ?_⟩
    rw [sum_ite_eq_of_injective hx m i₀,
      sum_ite_eq_zero_of_ne n fun j h ↦ Sum.inr_ne_inl (hinj (by simpa using h))]
    exact hi₀
  · refine ⟨y j₀, ?_⟩
    rw [sum_ite_eq_zero_of_ne m fun i h ↦ Sum.inl_ne_inr (hinj (by simpa using h)),
      sum_ite_eq_of_injective hy n j₀]
    exact Ne.symm hj₀

/-- Existence of a nontrivial $p$-polygonal equality in a pseudometric space $X$. -/
def HasNontrivialPolygonalEquality (p : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (s t : ℕ) (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ),
    IsNontrivialPolygonalEquality (p := p) x y m n

/-- Definitional unfolding of `Metric.HasNontrivialPolygonalEquality`. -/
theorem hasNontrivialPolygonalEquality_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasNontrivialPolygonalEquality p X =
      ∃ (s t : ℕ) (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ),
        IsNontrivialPolygonalEquality (p := p) x y m n := by
  rfl

/-- Characterization of `Metric.HasNontrivialPolygonalEquality`. -/
@[simp, grind =]
theorem hasNontrivialPolygonalEquality_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] :
    HasNontrivialPolygonalEquality p X ↔
      ∃ (s t : ℕ) (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ),
        IsNontrivialPolygonalEquality (p := p) x y m n := by
  rfl

private lemma hasNontrivialPolygonalEquality_of_isometry_injective {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (hinj : Function.Injective f) {p : ℝ} (hX : HasNontrivialPolygonalEquality p X) :
    HasNontrivialPolygonalEquality p Y := by
  rcases hX with ⟨s, t, x, y, m, n, hpol, z, hz⟩
  refine ⟨s, t, f ∘ x, f ∘ y, m, n, ?_, f z, ?_⟩
  · rw [isPolygonalEquality_iff] at hpol ⊢
    simpa only [Function.comp_apply, hf.distPow_comp] using hpol
  · classical
    have hx : ∀ i : Fin s, (if f (x i) = f z then m i else 0) = if x i = z then m i else 0 :=
      fun i ↦ by by_cases h : x i = z <;> simp [h, hinj.eq_iff]
    have hy : ∀ j : Fin t, (if f (y j) = f z then n j else 0) = if y j = z then n j else 0 :=
      fun j ↦ by by_cases h : y j = z <;> simp [h, hinj.eq_iff]
    simpa only [Function.comp_apply, hx, hy] using hz

end PolygonalDefinitions

end Metric

namespace Isometry

/-- Pushforward of nontrivial $p$-polygonal equalities along an isometry out of a metric space.
-/
theorem hasNontrivialPolygonalEquality {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {p : ℝ} (hX : Metric.HasNontrivialPolygonalEquality p X) :
    Metric.HasNontrivialPolygonalEquality p Y :=
  Metric.hasNontrivialPolygonalEquality_of_isometry_injective hf hf.injective hX

end Isometry

namespace IsometryEquiv

/-- Isometric equivalences preserve the existence of nontrivial $p$-polygonal equalities. -/
theorem hasNontrivialPolygonalEquality_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {p : ℝ} :
    Metric.HasNontrivialPolygonalEquality p X ↔ Metric.HasNontrivialPolygonalEquality p Y :=
  ⟨Metric.hasNontrivialPolygonalEquality_of_isometry_injective e.isometry e.injective,
    Metric.hasNontrivialPolygonalEquality_of_isometry_injective e.symm.isometry e.symm.injective⟩

end IsometryEquiv

/-! ### Zero-Sum Quadratic Equivalence and Positive-Weight Canonical Form -/

namespace Metric

section ZeroSumAndPositiveWeights

private noncomputable def basisVec {ι : Type*} (w : ι) : EuclideanSpace ℝ ι := by
  classical
  exact WithLp.toLp 2 fun z ↦ if z = w then (1 : ℝ) else 0

private lemma ofLp_basisVec {ι : Type*} [DecidableEq ι] (w z : ι) :
    (basisVec w).ofLp z = if z = w then (1 : ℝ) else 0 := by
  unfold basisVec; by_cases h : z = w <;> simp [h]

private lemma inner_pDistLin_basisVec {X : Type*} [PseudoMetricSpace X] [Fintype X] (p : ℝ)
    (u v : X) : ⟪pDistLin p X (basisVec u), basisVec v⟫_ℝ = distPow p v u := by
  unfold basisVec
  classical
  rw [inner_pDistLin_eq_sum]
  have h1 : ∀ x : X, (∑ y : X, distPow p x y * (if y = u then (1 : ℝ) else 0) *
      (if x = v then (1 : ℝ) else 0)) = if x = v then distPow p x u else 0 := fun x ↦ by
    by_cases hx : x = v <;> simp [hx]
  simp_rw [h1]
  simp

private lemma sum_univ_sum_univ_eq_two_mul_sum_Ioi {α : Type*} [Fintype α] [LinearOrder α]
    [LocallyFiniteOrderTop α] (f : α → α → ℝ) (hdiag : ∀ i, f i i = 0)
    (hsymm : ∀ i j, f i j = f j i) :
    (∑ i : α, ∑ j : α, f i j) = 2 * ∑ i : α, ∑ j ∈ Finset.Ioi i, f i j := by
  have hsplit : ∀ i j : α,
      f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, lt_asymm hij]
    · simp [hdiag i]
    · simp [hji, lt_asymm hji, hsymm i j]
  have hIoi : ∀ i : α, (∑ j : α, if i < j then f i j else 0) = ∑ j ∈ Finset.Ioi i, f i j :=
    fun i ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp [Finset.mem_Ioi]
  calc
    (∑ i : α, ∑ j : α, f i j)
      = ∑ i : α, ∑ j : α, ((if i < j then f i j else 0) + (if j < i then f j i else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : α, ∑ j : α, if i < j then f i j else 0) +
          ∑ i : α, ∑ j : α, if j < i then f j i else 0 := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : α, ∑ j : α, if i < j then f i j else 0) +
          ∑ j : α, ∑ i : α, if j < i then f j i else 0 := by
        congr 1; exact Finset.sum_comm
    _ = 2 * ∑ i : α, ∑ j ∈ Finset.Ioi i, f i j := by
        simp_rw [hIoi]; ring

private lemma ofLp_weightedBasisVec_sub {X : Type*} [DecidableEq X] {s t : ℕ} (x : Fin s → X)
    (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) (z : X) :
    ((∑ i : Fin s, m i • basisVec (x i)) - ∑ j : Fin t, n j • basisVec (y j)).ofLp z =
      (∑ i : Fin s, if x i = z then m i else 0) -
        ∑ j : Fin t, if y j = z then n j else 0 := by
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    ofLp_basisVec]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i = z
    · simp [h]
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : y j = z
    · simp [h]
    · simp [h, Ne.symm h]

private lemma inner_pDistLin_weightedBasisVec_sub {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (p : ℝ) {s t : ℕ} (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ) :
    let ξ : EuclideanSpace ℝ X :=
      (∑ i : Fin s, m i • basisVec (x i)) - ∑ j : Fin t, n j • basisVec (y j)
    (∑ z : X, ξ.ofLp z) = (∑ i : Fin s, m i) - ∑ j : Fin t, n j ∧
      ⟪pDistLin p X ξ, ξ⟫_ℝ =
        2 * ((∑ i₁ : Fin s, ∑ i₂ ∈ Finset.Ioi i₁, m i₁ * m i₂ * distPow p (x i₁) (x i₂)) +
          (∑ j₁ : Fin t, ∑ j₂ ∈ Finset.Ioi j₁, n j₁ * n j₂ * distPow p (y j₁) (y j₂)) -
          ∑ i : Fin s, ∑ j : Fin t, m i * n j * distPow p (x i) (y j)) := by
  intro ξ
  set A : EuclideanSpace ℝ X := ∑ i : Fin s, m i • basisVec (x i)
  set B : EuclideanSpace ℝ X := ∑ j : Fin t, n j • basisVec (y j)
  have hξ_eq : ξ = A - B := rfl
  refine ⟨?_, ?_⟩
  · have hsum_basis : ∀ w : X, ∑ z : X, (basisVec w).ofLp z = 1 := fun w ↦ by
      unfold basisVec; classical simp
    have hA_sum : ∑ z : X, A.ofLp z = ∑ i : Fin s, m i := by
      simp only [A, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, hsum_basis (x i), mul_one]
    have hB_sum : ∑ z : X, B.ofLp z = ∑ j : Fin t, n j := by
      simp only [B, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, hsum_basis (y j), mul_one]
    simp only [hξ_eq, PiLp.sub_apply, Finset.sum_sub_distrib, hA_sum, hB_sum]
  · have hAA : ⟪pDistLin p X A, A⟫_ℝ =
        ∑ i₁ : Fin s, ∑ i₂ : Fin s, m i₁ * m i₂ * distPow p (x i₁) (x i₂) := by
      simp only [A, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, inner_pDistLin_basisVec]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
      ring
    have hBB : ⟪pDistLin p X B, B⟫_ℝ =
        ∑ j₁ : Fin t, ∑ j₂ : Fin t, n j₁ * n j₂ * distPow p (y j₁) (y j₂) := by
      simp only [B, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, inner_pDistLin_basisVec]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      ring
    have hAB : ⟪pDistLin p X A, B⟫_ℝ =
        ∑ i : Fin s, ∑ j : Fin t, m i * n j * distPow p (x i) (y j) := by
      simp only [A, B, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, inner_pDistLin_basisVec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [distPow_comm p (y j) (x i)]; ring
    have hBA : ⟪pDistLin p X B, A⟫_ℝ = ⟪pDistLin p X A, B⟫_ℝ := by
      rw [inner_pDistLin_left_eq_right, real_inner_comm]
    have hquad : ⟪pDistLin p X ξ, ξ⟫_ℝ =
        ⟪pDistLin p X A, A⟫_ℝ + ⟪pDistLin p X B, B⟫_ℝ - 2 * ⟪pDistLin p X A, B⟫_ℝ := by
      rw [hξ_eq]
      simp only [map_sub, inner_sub_left, inner_sub_right]
      rw [hBA]; ring
    rw [hquad, hAA, hBB, hAB,
      sum_univ_sum_univ_eq_two_mul_sum_Ioi (fun i₁ i₂ ↦ m i₁ * m i₂ * distPow p (x i₁) (x i₂))
        (fun i ↦ by simp) (fun i₁ i₂ ↦ by rw [distPow_comm p (x i₁) (x i₂)]; ring),
      sum_univ_sum_univ_eq_two_mul_sum_Ioi (fun j₁ j₂ ↦ n j₁ * n j₂ * distPow p (y j₁) (y j₂))
        (fun j ↦ by simp) (fun j₁ j₂ ↦ by rw [distPow_comm p (y j₁) (y j₂)]; ring)]
    ring

private lemma exists_positive_weights_of_zeroSumSubmodule_inner_eq_zero {p : ℝ} {X : Type*}
    [PseudoMetricSpace X] (S : Finset X) {ξ : EuclideanSpace ℝ S}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule S) (hne : ξ ≠ 0)
    (hquad : ⟪pDistLin p S ξ, ξ⟫_ℝ = 0) :
    ∃ (s t : ℕ) (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ),
      0 < s ∧ 0 < t ∧ Function.Injective (Sum.elim x y) ∧
        (∀ i, 0 < m i) ∧ (∀ j, 0 < n j) ∧ IsPolygonalEquality (p := p) x y m n := by
  classical
  let sPos : Finset S := Finset.univ.filter (fun u : S ↦ 0 < ξ.ofLp u)
  let sNeg : Finset S := Finset.univ.filter (fun u : S ↦ ξ.ofLp u < 0)
  have hsum : ∑ u : S, ξ.ofLp u = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : S, ξ.ofLp u₀ ≠ 0 := by
    by_contra! hall
    exact hne (by ext u; exact hall u)
  have hsPos_ne : sPos.Nonempty := by
    rcases lt_or_gt_of_ne hu₀ with hlt | hgt
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hnonpos : ∀ u : S, ξ.ofLp u ≤ 0 := fun u ↦ by
        by_contra! hpos
        have hmem : u ∈ sPos := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
        rw [hempty] at hmem; exact (Finset.notMem_empty u) hmem
      have hle : -ξ.ofLp u₀ ≤ ∑ u : S, -ξ.ofLp u :=
        Finset.single_le_sum (fun u _ ↦ neg_nonneg.mpr (hnonpos u)) (Finset.mem_univ u₀)
      rw [Finset.sum_neg_distrib, hsum, neg_zero] at hle
      linarith
    · exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hgt⟩⟩
  have hsNeg_ne : sNeg.Nonempty := by
    rcases lt_or_gt_of_ne hu₀ with hlt | hgt
    · exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hlt⟩⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hnonneg : ∀ u : S, 0 ≤ ξ.ofLp u := fun u ↦ by
        by_contra! hneg
        have hmem : u ∈ sNeg := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hneg⟩
        rw [hempty] at hmem; exact (Finset.notMem_empty u) hmem
      have hle : ξ.ofLp u₀ ≤ ∑ u : S, ξ.ofLp u :=
        Finset.single_le_sum (fun u _ ↦ hnonneg u) (Finset.mem_univ u₀)
      linarith
  let ePos : Fin sPos.card ≃ sPos := sPos.equivFin.symm
  let eNeg : Fin sNeg.card ≃ sNeg := sNeg.equivFin.symm
  let x' : Fin sPos.card → S := fun i ↦ (ePos i).val
  let y' : Fin sNeg.card → S := fun j ↦ (eNeg j).val
  let x : Fin sPos.card → X := fun i ↦ (x' i).val
  let y : Fin sNeg.card → X := fun j ↦ (y' j).val
  let m : Fin sPos.card → ℝ := fun i ↦ ξ.ofLp (x' i)
  let n : Fin sNeg.card → ℝ := fun j ↦ -ξ.ofLp (y' j)
  have hx'_inj : Function.Injective x' :=
    Subtype.val_injective.comp ePos.injective
  have hy'_inj : Function.Injective y' :=
    Subtype.val_injective.comp eNeg.injective
  have hxy'_disj : ∀ i j, x' i ≠ y' j := fun i j h ↦ by
    have hpos : 0 < ξ.ofLp (x' i) := (Finset.mem_filter.mp (ePos i).property).2
    have hneg : ξ.ofLp (y' j) < 0 := (Finset.mem_filter.mp (eNeg j).property).2
    rw [h] at hpos; linarith
  have hinj : Function.Injective (Sum.elim x y) := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (hx'_inj (Subtype.ext h))
    · exact (hxy'_disj i₁ j₂ (Subtype.ext h)).elim
    · exact (hxy'_disj i₂ j₁ (Subtype.ext h.symm)).elim
    · exact congrArg Sum.inr (hy'_inj (Subtype.ext h))
  have hm_pos : ∀ i, 0 < m i := fun i ↦ (Finset.mem_filter.mp (ePos i).property).2
  have hn_pos : ∀ j, 0 < n j := fun j ↦
    neg_pos.mpr (Finset.mem_filter.mp (eNeg j).property).2
  let ξ' : EuclideanSpace ℝ S :=
    (∑ i : Fin sPos.card, m i • basisVec (x' i)) - ∑ j : Fin sNeg.card, n j • basisVec (y' j)
  have hξ'_eq : ξ' = ξ := by
    ext u
    rw [ofLp_weightedBasisVec_sub x' y' m n u]
    by_cases hpos : u ∈ sPos
    · let i₀ : Fin sPos.card := ePos.symm ⟨u, hpos⟩
      have hx'i₀ : x' i₀ = u := by simp [i₀, x']
      have hx'sum : (∑ i : Fin sPos.card, if x' i = u then m i else 0) = m i₀ := by
        simpa only [hx'i₀] using sum_ite_eq_of_injective hx'_inj m i₀
      have hy'sum : (∑ j : Fin sNeg.card, if y' j = u then n j else 0) = 0 :=
        sum_ite_eq_zero_of_ne n fun j h ↦ by
          have hj' : ξ.ofLp (y' j) < 0 := (Finset.mem_filter.mp (eNeg j).property).2
          have hu' : 0 < ξ.ofLp u := (Finset.mem_filter.mp hpos).2
          rw [h] at hj'; linarith
      rw [hx'sum, hy'sum, sub_zero]
      simp [m, hx'i₀]
    · by_cases hneg : u ∈ sNeg
      · let j₀ : Fin sNeg.card := eNeg.symm ⟨u, hneg⟩
        have hy'j₀ : y' j₀ = u := by simp [j₀, y']
        have hx'sum : (∑ i : Fin sPos.card, if x' i = u then m i else 0) = 0 :=
          sum_ite_eq_zero_of_ne m fun i h ↦ by
            have hi' : 0 < ξ.ofLp (x' i) := (Finset.mem_filter.mp (ePos i).property).2
            have hu' : ξ.ofLp u < 0 := (Finset.mem_filter.mp hneg).2
            rw [h] at hi'; linarith
        have hy'sum : (∑ j : Fin sNeg.card, if y' j = u then n j else 0) = n j₀ := by
          simpa only [hy'j₀] using sum_ite_eq_of_injective hy'_inj n j₀
        rw [hx'sum, hy'sum, zero_sub]
        simp [n, hy'j₀]
      · have hu0 : ξ.ofLp u = 0 := by
          have h1 : ¬ 0 < ξ.ofLp u := fun h ↦ hpos (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
          have h2 : ¬ ξ.ofLp u < 0 := fun h ↦ hneg (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
          linarith
        have hx'sum : (∑ i : Fin sPos.card, if x' i = u then m i else 0) = 0 :=
          sum_ite_eq_zero_of_ne m fun i h ↦ by
            have hi' : 0 < ξ.ofLp (x' i) := (Finset.mem_filter.mp (ePos i).property).2
            rw [h, hu0] at hi'; exact lt_irrefl 0 hi'
        have hy'sum : (∑ j : Fin sNeg.card, if y' j = u then n j else 0) = 0 :=
          sum_ite_eq_zero_of_ne n fun j h ↦ by
            have hj' : ξ.ofLp (y' j) < 0 := (Finset.mem_filter.mp (eNeg j).property).2
            rw [h, hu0] at hj'; exact lt_irrefl 0 hj'
        rw [hx'sum, hy'sum, sub_zero, hu0]
  obtain ⟨hbal, hq⟩ := inner_pDistLin_weightedBasisVec_sub p x' y' m n
  have hbal' : ∑ z : S, ξ'.ofLp z = (∑ i : Fin sPos.card, m i) - ∑ j : Fin sNeg.card, n j := hbal
  have hq' : ⟪pDistLin p S ξ', ξ'⟫_ℝ =
      2 * ((∑ i₁ : Fin sPos.card, ∑ i₂ ∈ Finset.Ioi i₁,
          m i₁ * m i₂ * distPow p (x' i₁) (x' i₂)) +
        (∑ j₁ : Fin sNeg.card, ∑ j₂ ∈ Finset.Ioi j₁,
          n j₁ * n j₂ * distPow p (y' j₁) (y' j₂)) -
        ∑ i : Fin sPos.card, ∑ j : Fin sNeg.card, m i * n j * distPow p (x' i) (y' j)) := hq
  rw [hξ'_eq] at hbal' hq'
  have hdist : ∀ u v : S, distPow p u v = distPow p u.val v.val := fun u v ↦ by
    simp only [distPow_def, Subtype.dist_eq]
  simp_rw [hdist] at hq'
  refine ⟨sPos.card, sNeg.card, x, y, m, n, hsPos_ne.card_pos, hsNeg_ne.card_pos,
    hinj, hm_pos, hn_pos, ?_⟩
  rw [isPolygonalEquality_iff]
  refine ⟨by linarith [hbal', hsum], by linarith [hq', hquad]⟩

/-- A pseudometric space $X$ admits a nontrivial $p$-polygonal equality if and only if some finite
subset $s \subseteq X$ carries a nonzero zero-sum vector $\xi \in F_0(s)$ isotropic for $D_p$:
$\langle D_p \xi, \xi \rangle = 0$. -/
theorem hasNontrivialPolygonalEquality_iff_exists_zeroSumSubmodule_inner_eq_zero {p : ℝ}
    {X : Type*} [PseudoMetricSpace X] :
    HasNontrivialPolygonalEquality p X ↔
      ∃ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s ∧ ξ ≠ 0 ∧ ⟪pDistLin p s ξ, ξ⟫_ℝ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨S, ξ, hξ, hne, hquad⟩ ↦ ?_⟩
  · classical
    rcases h with ⟨s, t, x, y, m, n, hpol, z, hz⟩
    let S : Finset X := Finset.univ.image x ∪ Finset.univ.image y
    let x' : Fin s → S :=
      fun i ↦ ⟨x i, Finset.mem_union_left _ (Finset.mem_image_of_mem x (by simp))⟩
    let y' : Fin t → S :=
      fun j ↦ ⟨y j, Finset.mem_union_right _ (Finset.mem_image_of_mem y (by simp))⟩
    let ξ : EuclideanSpace ℝ S :=
      (∑ i : Fin s, m i • basisVec (x' i)) - ∑ j : Fin t, n j • basisVec (y' j)
    obtain ⟨hbal, hquad⟩ := inner_pDistLin_weightedBasisVec_sub p x' y' m n
    rw [isPolygonalEquality_iff] at hpol
    have hdist : ∀ u v : S, distPow p u v = distPow p u.val v.val := fun u v ↦ by
      simp only [distPow_def, Subtype.dist_eq]
    simp_rw [hdist] at hquad
    have hz_mem : z ∈ S := by
      by_contra hz_not
      refine hz ((Finset.sum_eq_zero fun i _ ↦ ?_).trans (Finset.sum_eq_zero fun j _ ↦ ?_).symm)
      · have hne' : x i ≠ z := fun h ↦
          hz_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))
        simp [hne']
      · have hne' : y j ≠ z := fun h ↦
          hz_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩))
        simp [hne']
    have hξ_mem : ξ ∈ EuclideanSpace.zeroSumSubmodule S := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff, hbal, hpol.1, sub_self]
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
      have hcoord := congr_fun (congr_arg WithLp.ofLp h0) ⟨z, hz_mem⟩
      rw [ofLp_weightedBasisVec_sub x' y' m n ⟨z, hz_mem⟩, WithLp.ofLp_zero,
        Pi.zero_apply] at hcoord
      refine hz (sub_eq_zero.mp (Eq.trans ?_ hcoord))
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : x i = z <;> simp [h, x', Subtype.ext_iff]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : y j = z <;> simp [h, y', Subtype.ext_iff]
    refine ⟨S, ξ, hξ_mem, hξ_ne, ?_⟩
    rw [hquad, hpol.2]; ring
  · obtain ⟨s, t, x, y, m, n, hs, _, hinj, hm, _, hpol⟩ :=
      exists_positive_weights_of_zeroSumSubmodule_inner_eq_zero S hξ hne hquad
    exact ⟨s, t, x, y, m, n,
      isNontrivialPolygonalEquality_of_injective_elim hpol hinj
        (Or.inl ⟨⟨0, hs⟩, (hm ⟨0, hs⟩).ne'⟩)⟩

/-- On a finite pseudometric space $X$, existence of a nontrivial $p$-polygonal equality is
equivalent to the existence of a nonzero vector $\xi \in F_0(X)$ with
$\langle D_p \xi, \xi \rangle = 0$. -/
theorem hasNontrivialPolygonalEquality_fintype_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X]
    [Fintype X] :
    HasNontrivialPolygonalEquality p X ↔
      ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 ∧ ⟪pDistLin p X ξ, ξ⟫_ℝ = 0 := by
  rw [hasNontrivialPolygonalEquality_iff_exists_zeroSumSubmodule_inner_eq_zero]
  refine ⟨fun ⟨s, ξ, hξ, hne, hquad⟩ ↦ ?_, fun ⟨ξ, hξ, hne, hquad⟩ ↦ ?_⟩
  · refine ⟨EuclideanSpace.extendZero s ξ,
      (EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff s ξ).mpr hξ,
      (EuclideanSpace.extendZero_eq_zero_iff s ξ).not.mpr hne, ?_⟩
    rwa [inner_pDistLin_extendZero]
  · let ξ' : EuclideanSpace ℝ (Finset.univ : Finset X) := WithLp.toLp 2 fun x ↦ ξ.ofLp x.val
    have hext : EuclideanSpace.extendZero Finset.univ ξ' = ξ := by
      ext x; exact EuclideanSpace.ofLp_extendZero_of_mem ξ' (Finset.mem_univ x)
    have hξ' : ξ' ∈ EuclideanSpace.zeroSumSubmodule (Finset.univ : Finset X) := by
      rwa [← EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff, hext]
    have hne' : ξ' ≠ 0 := fun h0 ↦ hne (by rw [← hext, h0, EuclideanSpace.extendZero_zero])
    refine ⟨Finset.univ, ξ', hξ', hne', ?_⟩
    simpa only [← inner_pDistLin_extendZero Finset.univ p ξ', hext] using hquad

/-- Positive-weight canonical form: $X$ admits a nontrivial $p$-polygonal equality if and only if
$X$ admits a $p$-polygonal equality with $s, t > 0$, pairwise distinct vertices
`Function.Injective (Sum.elim x y)`, and strictly positive weights $m_i > 0$, $n_j > 0$. -/
theorem hasNontrivialPolygonalEquality_iff_exists_positive_weights {p : ℝ} {X : Type*}
    [PseudoMetricSpace X] :
    HasNontrivialPolygonalEquality p X ↔
      ∃ (s t : ℕ) (x : Fin s → X) (y : Fin t → X) (m : Fin s → ℝ) (n : Fin t → ℝ),
        0 < s ∧ 0 < t ∧ Function.Injective (Sum.elim x y) ∧
          (∀ i, 0 < m i) ∧ (∀ j, 0 < n j) ∧ IsPolygonalEquality (p := p) x y m n := by
  refine ⟨fun h ↦ ?_, fun ⟨s, t, x, y, m, n, hs, _, hinj, hm, _, hpol⟩ ↦ ?_⟩
  · obtain ⟨S, ξ, hξ, hne, hquad⟩ :=
      hasNontrivialPolygonalEquality_iff_exists_zeroSumSubmodule_inner_eq_zero.mp h
    exact exists_positive_weights_of_zeroSumSubmodule_inner_eq_zero S hξ hne hquad
  · exact ⟨s, t, x, y, m, n,
      isNontrivialPolygonalEquality_of_injective_elim hpol hinj
        (Or.inl ⟨⟨0, hs⟩, (hm ⟨0, hs⟩).ne'⟩)⟩

end ZeroSumAndPositiveWeights

/-! ### Strict $p$-Negative Type Equivalence -/

section StrictEquivalence

/-- **Doust–Weston polygonal-equality theorem**: for every real exponent $p \in \mathbb{R}$, a
pseudometric space $X$ has strict $p$-negative type if and only if $X$ admits no nontrivial
$p$-polygonal equalities. -/
theorem isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality {p : ℝ} {X : Type*}
    [PseudoMetricSpace X] :
    IsStrictPNegativeType p X ↔ ¬ HasNontrivialPolygonalEquality p X := by
  rw [hasNontrivialPolygonalEquality_iff_exists_zeroSumSubmodule_inner_eq_zero]
  refine ⟨fun hstrict ⟨s, ξ, hξ, hne, hquad⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · exact (isStrictPNegativeType_iff.mp hstrict s ξ hξ hne).ne hquad
  · rw [isStrictPNegativeType_iff]
    intro s ξ hξ hne
    have hneq0 : ⟪pDistLin p s ξ, ξ⟫_ℝ ≠ 0 := fun h0 ↦ hnot ⟨s, ξ, hξ, hne, h0⟩
    by_contra! hge0
    have hpos : 0 < ⟪pDistLin p s ξ, ξ⟫_ℝ := lt_of_le_of_ne hge0 (Ne.symm hneq0)
    have hex_dist : ∃ u₀ u₁ : s, dist u₀ u₁ ≠ 0 := by
      by_contra! hall
      have hzero : ⟪pDistLin p s ξ, ξ⟫_ℝ = 0 := by
        rw [inner_pDistLin_self]
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        rw [distPow_eq_zero_of_dist_eq_zero (hall u v), zero_mul, zero_mul]
      exact hpos.ne' hzero
    obtain ⟨u₀, u₁, hd⟩ := hex_dist
    let η : EuclideanSpace ℝ s := pairZeroSumVec u₀ u₁
    have hη_mem : η ∈ EuclideanSpace.zeroSumSubmodule s :=
      pairZeroSumVec_mem_zeroSumSubmodule u₀ u₁
    have hd_pos : 0 < dist u₀ u₁ := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    have hdp_pos : 0 < distPow p u₀ u₁ := by
      rw [distPow_of_dist_ne_zero hd]
      exact Real.rpow_pos_of_pos hd_pos p
    have hη_lt : ⟪pDistLin p s η, η⟫_ℝ < 0 := by
      rw [inner_pDistLin_pairZeroSumVec]
      linarith
    let γ : ℝ → EuclideanSpace ℝ s := fun t ↦ (1 - t) • η + t • ξ
    let φ : ℝ → ℝ := fun t ↦ ⟪pDistLin p s (γ t), γ t⟫_ℝ
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hφ_cont : Continuous φ :=
      ((continuous_pDistQuad s).comp (Continuous.prodMk_right p)).comp hγ_cont
    have hφ0 : φ 0 = ⟪pDistLin p s η, η⟫_ℝ := by simp [φ, γ]
    have hφ1 : φ 1 = ⟪pDistLin p s ξ, ξ⟫_ℝ := by simp [φ, γ]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := ⟨hφ0.symm ▸ hη_lt.le, hφ1.symm ▸ hpos.le⟩
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
      hφ_cont.continuousOn h0_mem
    have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ by
      rw [h0, hφ0] at ht₀
      exact hη_lt.ne ht₀
    have hγ_mem : γ t₀ ∈ EuclideanSpace.zeroSumSubmodule s :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hη_mem) (Submodule.smul_mem _ _ hξ)
    have hγ_ne : γ t₀ ≠ 0 := fun hγ0 ↦ by
      have hscaled : t₀ • ξ = -((1 - t₀) • η) := eq_neg_of_add_eq_zero_right hγ0
      have hξ_eq : ξ = (-((1 - t₀) / t₀)) • η := by
        calc ξ = t₀⁻¹ • (t₀ • ξ) := (inv_smul_smul₀ ht₀_ne ξ).symm
          _ = t₀⁻¹ • -((1 - t₀) • η) := by rw [hscaled]
          _ = (-((1 - t₀) / t₀)) • η := by
              rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
      have hξ_le : ⟪pDistLin p s ξ, ξ⟫_ℝ ≤ 0 := by
        rw [hξ_eq, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        have hsq : (-((1 - t₀) / t₀)) * ((-((1 - t₀) / t₀)) * ⟪pDistLin p s η, η⟫_ℝ) =
            (-((1 - t₀) / t₀)) ^ 2 * ⟪pDistLin p s η, η⟫_ℝ := by ring
        rw [hsq]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hη_lt.le
      linarith
    exact hnot ⟨s, γ t₀, hγ_mem, hγ_ne, ht₀⟩

/-- On a finite metric space $X$, for every $p \ge 0$, $X$ admits a nontrivial $p$-polygonal
equality if and only if $\wp(X) \le \mathrm{ofReal}(p)$; thus the nonnegative exponents admitting
nontrivial $p$-polygonal equalities form $[\wp(X), \infty)$ when $\wp(X) < \infty$ and the empty
set when $\wp(X) = \infty$. -/
theorem mem_setOf_hasNontrivialPolygonalEquality_iff {X : Type*} [MetricSpace X] [Finite X]
    {p : ℝ} (hp : 0 ≤ p) :
    HasNontrivialPolygonalEquality p X ↔ supremalPNegativeType X ≤ ENNReal.ofReal p := by
  rw [← not_iff_not, ← isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality, not_le,
    isStrictPNegativeType_iff_lt_supremalPNegativeType hp]

end StrictEquivalence

/-! ### Inner-Product $2$-Polygonal Equalities and Affine-Dependence Kernel -/

section AffineDependenceAndInner

/-- The **affine-dependence submodule** of an indexed family $x : \iota \to V$ in an
$\mathbb{R}$-module $V$: the linear subspace of zero-sum Euclidean weight vectors
$\xi \in \mathbb{R}^\iota$ satisfying both $\sum_i \xi_i = 0$ and $\sum_i \xi_i x_i = 0$. -/
noncomputable def affineDepSubmodule {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    (x : ι → V) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {ξ : EuclideanSpace ℝ ι |
    (∑ i : ι, ξ.ofLp i = 0) ∧ (∑ i : ι, ξ.ofLp i • x i = 0)}
  add_mem' {ξ η} hξ hη := by
    have hξ₁ : ∑ i : ι, ξ.ofLp i = 0 := hξ.1; have hξ₂ : ∑ i : ι, ξ.ofLp i • x i = 0 := hξ.2
    have hη₁ : ∑ i : ι, η.ofLp i = 0 := hη.1; have hη₂ : ∑ i : ι, η.ofLp i • x i = 0 := hη.2
    refine ⟨?_, ?_⟩
    · change ∑ i : ι, (ξ + η).ofLp i = 0
      simp only [PiLp.add_apply, Finset.sum_add_distrib, hξ₁, hη₁, add_zero]
    · change ∑ i : ι, (ξ + η).ofLp i • x i = 0
      simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, hξ₂, hη₂, add_zero]
  zero_mem' := by simp
  smul_mem' c {ξ} hξ := by
    have hξ₁ : ∑ i : ι, ξ.ofLp i = 0 := hξ.1; have hξ₂ : ∑ i : ι, ξ.ofLp i • x i = 0 := hξ.2
    refine ⟨?_, ?_⟩
    · change ∑ i : ι, (c • ξ).ofLp i = 0
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hξ₁, mul_zero]
    · change ∑ i : ι, (c • ξ).ofLp i • x i = 0
      simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hξ₂, smul_zero]

/-- Definitional unfolding of `Metric.affineDepSubmodule`. -/
theorem affineDepSubmodule_def {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    (x : ι → V) :
    affineDepSubmodule x =
      { carrier := {ξ : EuclideanSpace ℝ ι |
          (∑ i : ι, ξ.ofLp i = 0) ∧ (∑ i : ι, ξ.ofLp i • x i = 0)}
        add_mem' := fun {ξ η} hξ hη ↦ by
          have hξ₁ : ∑ i : ι, ξ.ofLp i = 0 := hξ.1; have hξ₂ : ∑ i : ι, ξ.ofLp i • x i = 0 := hξ.2
          have hη₁ : ∑ i : ι, η.ofLp i = 0 := hη.1; have hη₂ : ∑ i : ι, η.ofLp i • x i = 0 := hη.2
          refine ⟨?_, ?_⟩
          · change ∑ i : ι, (ξ + η).ofLp i = 0
            simp only [PiLp.add_apply, Finset.sum_add_distrib, hξ₁, hη₁, add_zero]
          · change ∑ i : ι, (ξ + η).ofLp i • x i = 0
            simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, hξ₂, hη₂, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {ξ} hξ ↦ by
          have hξ₁ : ∑ i : ι, ξ.ofLp i = 0 := hξ.1; have hξ₂ : ∑ i : ι, ξ.ofLp i • x i = 0 := hξ.2
          refine ⟨?_, ?_⟩
          · change ∑ i : ι, (c • ξ).ofLp i = 0
            simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hξ₁, mul_zero]
          · change ∑ i : ι, (c • ξ).ofLp i • x i = 0
            simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hξ₂,
              smul_zero] } := by
  rfl

/-- Membership characterization for `Metric.affineDepSubmodule`. -/
@[simp, grind =]
theorem mem_affineDepSubmodule {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    (x : ι → V) {ξ : EuclideanSpace ℝ ι} :
    ξ ∈ affineDepSubmodule x ↔ (∑ i : ι, ξ.ofLp i = 0) ∧ (∑ i : ι, ξ.ofLp i • x i = 0) := by
  rfl

/-- The affine-dependence submodule is contained in the zero-sum hyperplane $F_0(\iota)$. -/
theorem affineDepSubmodule_le_zeroSumSubmodule {ι V : Type*} [Fintype ι] [AddCommMonoid V]
    [Module ℝ V] (x : ι → V) :
    affineDepSubmodule x ≤ EuclideanSpace.zeroSumSubmodule ι :=
  fun _ hξ ↦ EuclideanSpace.mem_zeroSumSubmodule_iff.mpr ((mem_affineDepSubmodule x).mp hξ).1

/-- A finite family $x : \iota \to V$ is affinely independent over $\mathbb{R}$ if and only if
its affine-dependence submodule is trivial. -/
theorem affineDepSubmodule_eq_bot_iff_affineIndependent {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (x : ι → V) :
    affineDepSubmodule x = ⊥ ↔ AffineIndependent ℝ x := by
  rw [affineIndependent_iff_of_fintype ℝ x, Submodule.eq_bot_iff]
  refine ⟨fun hbot w hw hsum i ↦ ?_, fun hind ξ hξ ↦ ?_⟩
  · have hsum' : ∑ j : ι, w j • x j = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w x hw 0,
        Finset.weightedVSubOfPoint_apply] at hsum
      simpa only [vsub_eq_sub, sub_zero] using hsum
    have hξ : WithLp.toLp 2 w ∈ affineDepSubmodule x :=
      (mem_affineDepSubmodule x).mpr ⟨hw, hsum'⟩
    have h0 := congr_fun (congr_arg WithLp.ofLp (hbot _ hξ)) i
    simpa using h0
  · obtain ⟨hw, hsum⟩ := (mem_affineDepSubmodule x).mp hξ
    have hsum' : Finset.univ.weightedVSub x ξ.ofLp = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ ξ.ofLp x hw 0,
        Finset.weightedVSubOfPoint_apply]
      simpa only [vsub_eq_sub, sub_zero] using hsum
    ext i
    exact hind ξ.ofLp hw hsum' i

/-- On any real inner-product space $Y$, for a finite subset $s \subseteq Y$ and any zero-sum
vector $\xi \in F_0(s)$, $\langle D_2 \xi, \xi \rangle = -2 \lVert \sum_{x \in s} \xi_x x
\rVert^2$. -/
theorem inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq {Y : Type*} [SeminormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (s : Finset Y) {ξ : EuclideanSpace ℝ s}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule s) :
    ⟪pDistLin 2 s ξ, ξ⟫_ℝ = -2 * ‖∑ x : s, ξ.ofLp x • x.val‖ ^ 2 := by
  have hsum : ∑ x : s, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  rw [inner_pDistLin_self]
  have hdist : ∀ u v : s, distPow 2 u v = ‖u.val‖ ^ 2 - 2 * ⟪u.val, v.val⟫_ℝ + ‖v.val‖ ^ 2 :=
      fun u v ↦ by
    rw [distPow_of_pos two_pos, Subtype.dist_eq, dist_eq_norm, Real.rpow_two, norm_sub_sq_real]
  have hterm : ∀ u v : s, distPow 2 u v * ξ.ofLp u * ξ.ofLp v =
      (ξ.ofLp u * ‖u.val‖ ^ 2) * ξ.ofLp v + ξ.ofLp u * (ξ.ofLp v * ‖v.val‖ ^ 2) -
        2 * ⟪ξ.ofLp u • u.val, ξ.ofLp v • v.val⟫_ℝ := fun u v ↦ by
    rw [hdist u v, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ u : s, ∑ v : s, (ξ.ofLp u * ‖u.val‖ ^ 2) * ξ.ofLp v) = 0 := by
    simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
  have h2 : (∑ u : s, ∑ v : s, ξ.ofLp u * (ξ.ofLp v * ‖v.val‖ ^ 2)) = 0 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, zero_mul]
  have h3 : (∑ u : s, ∑ v : s, 2 * ⟪ξ.ofLp u • u.val, ξ.ofLp v • v.val⟫_ℝ) =
      2 * ‖∑ u : s, ξ.ofLp u • u.val‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  rw [h1, h2, h3]
  ring

/-- Extension of `Metric.inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq` to inner-product spaces
over `𝕜` with `[RCLike 𝕜]`. -/
theorem inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq_of_rclike (𝕜 : Type*) {Y : Type*}
    [RCLike 𝕜] [SeminormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (s : Finset Y) {ξ : EuclideanSpace ℝ s}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule s) :
    ⟪pDistLin 2 s ξ, ξ⟫_ℝ = -2 * ‖∑ x : s, ξ.ofLp x • x.val‖ ^ 2 := by
  let instR : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal 𝕜 Y
  have h := @inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq Y _ instR s ξ hξ
  refine h.trans ?_
  congr 3
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact algebraMap_smul 𝕜 (ξ.ofLp x) x.val

/-- For a zero-sum vector $\xi \in F_0(s)$ supported on a finite subset $s$ of a real
inner-product space $Y$, $\xi$ lies in the affine-dependence submodule if and only if
$\langle D_2 \xi, \xi \rangle = 0$. -/
theorem mem_affineDepSubmodule_iff_inner_pDistLin_two {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (s : Finset Y) {ξ : EuclideanSpace ℝ s}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule s) :
    ξ ∈ affineDepSubmodule (Subtype.val : s → Y) ↔ ⟪pDistLin 2 s ξ, ξ⟫_ℝ = 0 := by
  rw [mem_affineDepSubmodule, inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq s hξ]
  have hsum : ∑ x : s, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  simp only [hsum, true_and, mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or,
    sq_eq_zero_iff, norm_eq_zero]

/-- Extension of `Metric.mem_affineDepSubmodule_iff_inner_pDistLin_two` to inner-product spaces
over `𝕜` with `[RCLike 𝕜]`. -/
theorem mem_affineDepSubmodule_iff_inner_pDistLin_two_of_rclike (𝕜 : Type*) {Y : Type*}
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (s : Finset Y) {ξ : EuclideanSpace ℝ s}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule s) :
    ξ ∈ affineDepSubmodule (Subtype.val : s → Y) ↔ ⟪pDistLin 2 s ξ, ξ⟫_ℝ = 0 := by
  rw [mem_affineDepSubmodule, inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 s hξ]
  have hsum : ∑ x : s, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  simp only [hsum, true_and, mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or,
    sq_eq_zero_iff, norm_eq_zero]

/-- A finite subset $s$ of a real inner-product space admits a nontrivial $2$-polygonal equality
if and only if its affine-dependence submodule is nontrivial. -/
theorem affineDepSubmodule_ne_bot_iff_hasNontrivialPolygonalEquality_two {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (s : Finset Y) :
    affineDepSubmodule (Subtype.val : s → Y) ≠ ⊥ ↔ HasNontrivialPolygonalEquality 2 s := by
  rw [hasNontrivialPolygonalEquality_fintype_iff, Submodule.ne_bot_iff]
  refine ⟨fun ⟨ξ, hξ, hne⟩ ↦ ?_, fun ⟨ξ, hξ, hne, hquad⟩ ↦ ?_⟩
  · have hmem := affineDepSubmodule_le_zeroSumSubmodule (Subtype.val : s → Y) hξ
    exact ⟨ξ, hmem, hne, (mem_affineDepSubmodule_iff_inner_pDistLin_two s hmem).mp hξ⟩
  · exact ⟨ξ, (mem_affineDepSubmodule_iff_inner_pDistLin_two s hξ).mpr hquad, hne⟩

/-- A finite subset $s$ of a real inner-product space is affinely dependent over $\mathbb{R}$
if and only if $s$ admits a nontrivial $2$-polygonal equality. -/
theorem isAffineDependent_iff_hasNontrivialPolygonalEquality_two {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (s : Finset Y) :
    ¬ AffineIndependent ℝ (Subtype.val : s → Y) ↔ HasNontrivialPolygonalEquality 2 s := by
  rw [← affineDepSubmodule_eq_bot_iff_affineIndependent (Subtype.val : s → Y),
    ← ne_eq, affineDepSubmodule_ne_bot_iff_hasNontrivialPolygonalEquality_two]

/-- Variational attainment of the $2$-negative type gap $\Gamma_2(s)$ on a nontrivial finite
subset $s$ of a real inner-product space: $\Gamma_2(s)$ is the minimum of
$4 \lVert \sum_{x \in s} \xi_x x \rVert^2$ on the $\ell^1$-normalized zero-sum sphere. -/
theorem isLeast_pNegativeTypeGap_two {Y : Type*} [SeminormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (s : Finset Y) [Nontrivial s] :
    IsLeast ((fun ξ : EuclideanSpace ℝ s ↦ 4 * ‖∑ x : s, ξ.ofLp x • x.val‖ ^ 2) ''
      {ξ ∈ EuclideanSpace.zeroSumSubmodule s | ∑ x : s, |ξ.ofLp x| = 1})
      (pNegativeTypeGap 2 s) := by
  have hp2 : IsPNegativeType 2 s :=
    isometry_subtypeVal.isPNegativeType (isPNegativeType_two_of_innerProductSpace Y)
  have hleast := isLeast_pNegativeTypeGap hp2
  have himg : ((fun ξ : EuclideanSpace ℝ s ↦ -2 * ⟪pDistLin 2 s ξ, ξ⟫_ℝ) ''
      {ξ : EuclideanSpace ℝ s |
        ξ ∈ EuclideanSpace.zeroSumSubmodule s ∧ ∑ x : s, |ξ.ofLp x| = 1}) =
      ((fun ξ : EuclideanSpace ℝ s ↦ 4 * ‖∑ x : s, ξ.ofLp x • x.val‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule s | ∑ x : s, |ξ.ofLp x| = 1}) := by
    refine Set.image_congr fun ξ hξ ↦ ?_
    rw [inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq s hξ.1]
    ring
  rwa [himg] at hleast

/-- Infimum formula for the $2$-negative type gap $\Gamma_2(s)$ on a nontrivial finite subset $s$
of a real inner-product space. -/
theorem pNegativeTypeGap_two_eq_sInf {Y : Type*} [SeminormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (s : Finset Y) [Nontrivial s] :
    pNegativeTypeGap 2 s =
      sInf ((fun ξ : EuclideanSpace ℝ s ↦ 4 * ‖∑ x : s, ξ.ofLp x • x.val‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule s | ∑ x : s, |ξ.ofLp x| = 1}) :=
  (isLeast_pNegativeTypeGap_two s).csInf_eq.symm

end AffineDependenceAndInner

/-! ### Concrete Benchmarks on $\{0, 1\} \subset \mathbb{R}$ and $\{0, 1, 2\} \subset \mathbb{R}$
-/

section Benchmarks

private noncomputable def equivFinTwoPairZeroOne : Fin 2 ≃ ({0, 1} : Set ℝ) where
  toFun i := if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
  invFun x := by
    classical
    exact if (x : ℝ) = 0 then 0 else 1
  left_inv i := by fin_cases i <;> classical simp
  right_inv x := by
    rcases x with ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> classical simp

/-- The two-point metric subspace $\{0, 1\} \subset \mathbb{R}$ admits no nontrivial
$p$-polygonal equalities for any exponent $p \in \mathbb{R}$. -/
theorem not_hasNontrivialPolygonalEquality_pair_zero_one (p : ℝ) :
    ¬ HasNontrivialPolygonalEquality p ({0, 1} : Set ℝ) := by
  let _ : Fintype ({0, 1} : Set ℝ) := Fintype.ofEquiv (Fin 2) equivFinTwoPairZeroOne
  have hcard : Fintype.card ({0, 1} : Set ℝ) ≤ 2 := by
    rw [Fintype.card_congr equivFinTwoPairZeroOne.symm, Fintype.card_fin]
  exact isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality.mp
    (isStrictPNegativeType_of_card_le_two hcard p)

/-- The collinear three-point metric subspace $\{0, 1, 2\} \subset \mathbb{R}$ admits no
nontrivial $1$-polygonal equalities. -/
theorem not_hasNontrivialPolygonalEquality_collinear_three_one :
    ¬ HasNontrivialPolygonalEquality 1 ({0, 1, 2} : Set ℝ) := by
  rw [mem_setOf_hasNontrivialPolygonalEquality_iff zero_le_one,
    ← maximalGeneralizedRoundness_eq_supremalPNegativeType,
    maximalGeneralizedRoundness_collinear_three]
  norm_num

/-- The collinear three-point metric subspace $\{0, 1, 2\} \subset \mathbb{R}$ admits a
nontrivial $2$-polygonal equality. -/
theorem hasNontrivialPolygonalEquality_collinear_three_two :
    HasNontrivialPolygonalEquality 2 ({0, 1, 2} : Set ℝ) := by
  rw [mem_setOf_hasNontrivialPolygonalEquality_iff (by norm_num),
    ← maximalGeneralizedRoundness_eq_supremalPNegativeType,
    maximalGeneralizedRoundness_collinear_three]
  simp

end Benchmarks

end Metric
