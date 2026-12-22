module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Submodular Set Function Objectives

Standard submodular and polymatroid objective functions on finite ground sets `Finset E`:

1. **Facility Location (`Optimization.facilityLocation`)**:
   $f_{\mathrm{FL}}(A) = \sum_{i \in E} \max_{j \in A} s_{ij}$
   (with $\max_{j \in \emptyset} s_{ij} = 0$), normalized, monotone, and submodular whenever
   $s_{ij} \ge 0$.
2. **Graph Cut (`Optimization.graphCut`)**:
   $f_{\mathrm{GC}}(A) = \sum_{i \in E} \sum_{j \in A} s_{ij} -
   \lambda \sum_{i \in A} \sum_{j \in A} s_{ij}$,
   normalized and submodular whenever $s_{ij} \ge 0$ and $\lambda \ge 0$.
3. **Log-Determinant (`Optimization.logDetSetFn`)**:
   $f_{\mathrm{LD}}(A) = \log \det(S_A)$ for a matrix $S \in \mathbb{R}^{E \times E}$,
   normalized at $\emptyset$.
4. **Probabilistic Set Cover (`Optimization.probSetCover`)**:
   $f_{\mathrm{PSC}}(A) = \sum_{i \in E} \left(1 - \prod_{j \in A} (1 - p_{ij})\right)$,
   normalized, monotone, and submodular whenever $0 \le p_{ij} \le 1$.
5. **Saturated Coverage (`Optimization.saturatedCoverage`)**:
   $f_{\mathrm{SC}}(A) = \sum_{i \in E} \min\left(\alpha, \sum_{j \in A} s_{ij}\right)$,
   normalized, monotone, and submodular whenever $\alpha \ge 0$ and $s_{ij} \ge 0$.
6. **Feature-Based Concave-Over-Modular Coverage (`Optimization.featureCoverage`)**:
   $f_{\mathrm{FB}}(A) = \sum_{\ell \in F} \psi\left(\sum_{j \in A} x_{j\ell}\right)$,
   normalized, monotone, and submodular whenever $x_{j\ell} \ge 0$, $\psi(0) = 0$, and $\psi$ is
   monotone and concave on $[0, \infty)$.

## Main declarations

* `Optimization.facilityLocation`, `Optimization.isPolymatroidFn_facilityLocation`.
* `Optimization.graphCut`, `Optimization.isSubmodular_graphCut`.
* `Optimization.logDetSetFn`, `Optimization.logDetSetFn_empty`.
* `Optimization.probSetCover`, `Optimization.isPolymatroidFn_probSetCover`.
* `Optimization.saturatedCoverage`, `Optimization.isPolymatroidFn_saturatedCoverage`.
* `Optimization.featureCoverage`, `Optimization.isPolymatroidFn_featureCoverage`.

## References

* Rishabh Iyer, *Complement Submodular Information Measures for Balanced and Robust Data
  Selection*, arXiv:2605.24779 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Facility location -/

section FacilityLocation

variable {E : Type*} [Fintype E]

/-- Facility location objective $f_{\mathrm{FL}}(A) = \sum_{i \in E} \max_{j \in A} s_{ij}$,
using the convention $\max_{j \in \emptyset} s_{ij} = 0$. -/
@[expose] noncomputable def facilityLocation (s : E → E → ℝ) (A : Finset E) : ℝ :=
  ∑ i : E, if h : A.Nonempty then A.sup' h (s i) else 0

theorem facilityLocation_def (s : E → E → ℝ) (A : Finset E) :
    facilityLocation s A = ∑ i : E, if h : A.Nonempty then A.sup' h (s i) else 0 := rfl

@[simp]
theorem facilityLocation_empty (s : E → E → ℝ) :
    facilityLocation s ∅ = 0 := by
  simp [facilityLocation_def]

theorem facilityLocation_univ (s : E → E → ℝ) [Nonempty E] :
    facilityLocation s Finset.univ =
      ∑ i : E, Finset.univ.sup' Finset.univ_nonempty (s i) := by
  simp [facilityLocation_def]

private noncomputable def singleFacilityCov {α : Type*} (s : α → α → ℝ) (i : α)
    (A : Finset α) : ℝ :=
  if h : A.Nonempty then A.sup' h (s i) else 0

private lemma singleFacilityCov_nonneg {α : Type*} {s : α → α → ℝ} (hs : ∀ i j, 0 ≤ s i j)
    (i : α) (A : Finset α) :
    0 ≤ singleFacilityCov s i A := by
  dsimp only [singleFacilityCov]
  split_ifs with hA
  · obtain ⟨j, hj⟩ := hA
    exact (hs i j).trans (Finset.le_sup' (s i) hj)
  · exact le_rfl

private lemma singleFacilityCov_mono {α : Type*} {s : α → α → ℝ} (hs : ∀ i j, 0 ≤ s i j)
    (i : α) :
    Monotone (singleFacilityCov s i) := by
  intro A B hAB
  dsimp only [singleFacilityCov]
  split_ifs with hA hB hB
  · exact Finset.sup'_mono (s i) hAB hA
  · exact False.elim (hB (hA.mono hAB))
  · obtain ⟨j, hj⟩ := hB
    exact (hs i j).trans (Finset.le_sup' (s i) hj)
  · exact le_rfl

private lemma singleFacilityCov_submodular {α : Type*} [DecidableEq α] {s : α → α → ℝ}
    (hs : ∀ i j, 0 ≤ s i j) (i : α) :
    TauCeti.IsSubmodular (singleFacilityCov s i) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
      have hunion : singleFacilityCov s i (A ∪ B) =
          max (singleFacilityCov s i A) (singleFacilityCov s i B) := by
        dsimp only [singleFacilityCov]
        split_ifs
        exact Finset.sup'_union hA hB (s i)
      have hinter : singleFacilityCov s i (A ∩ B) ≤
          min (singleFacilityCov s i A) (singleFacilityCov s i B) :=
        le_min (singleFacilityCov_mono hs i Finset.inter_subset_left)
          (singleFacilityCov_mono hs i Finset.inter_subset_right)
      have hmaxmin : max (singleFacilityCov s i A) (singleFacilityCov s i B) +
          min (singleFacilityCov s i A) (singleFacilityCov s i B) =
          singleFacilityCov s i A + singleFacilityCov s i B :=
        max_add_min _ _
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      simp [singleFacilityCov]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    simp [singleFacilityCov]

theorem isPolymatroidFn_facilityLocation [DecidableEq E] {s : E → E → ℝ}
    (hs : ∀ i j, 0 ≤ s i j) :
    IsPolymatroidFn (facilityLocation s) := by
  rw [isPolymatroidFn_iff]
  refine ⟨facilityLocation_empty s, ?_, ?_⟩
  · intro A B hAB
    exact Finset.sum_le_sum fun i _ ↦ singleFacilityCov_mono hs i hAB
  · rw [TauCeti.isSubmodular_def]
    intro A B
    simp only [facilityLocation_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      (TauCeti.isSubmodular_def _).mp (singleFacilityCov_submodular hs i) A B

end FacilityLocation

/-! ### Graph cut -/

section GraphCut

variable {E : Type*} [Fintype E]

/-- Graph cut objective $f_{\mathrm{GC}}(A) = \sum_{i \in E} \sum_{j \in A} s_{ij} -
\lambda \sum_{i \in A} \sum_{j \in A} s_{ij}$. -/
@[expose] def graphCut (s : E → E → ℝ) (lam : ℝ) (A : Finset E) : ℝ :=
  (∑ i : E, ∑ j ∈ A, s i j) - lam * ∑ i ∈ A, ∑ j ∈ A, s i j

theorem graphCut_def (s : E → E → ℝ) (lam : ℝ) (A : Finset E) :
    graphCut s lam A = (∑ i : E, ∑ j ∈ A, s i j) - lam * ∑ i ∈ A, ∑ j ∈ A, s i j := rfl

@[simp]
theorem graphCut_empty (s : E → E → ℝ) (lam : ℝ) :
    graphCut s lam ∅ = 0 := by
  simp [graphCut_def]

private lemma pairSum_supermodular {α : Type*} [DecidableEq α] {s : α → α → ℝ}
    (hs : ∀ i j, 0 ≤ s i j) (A B : Finset α) :
    (∑ i ∈ A, ∑ j ∈ A, s i j) + (∑ i ∈ B, ∑ j ∈ B, s i j) ≤
      (∑ i ∈ A ∪ B, ∑ j ∈ A ∪ B, s i j) + (∑ i ∈ A ∩ B, ∑ j ∈ A ∩ B, s i j) := by
  have hrow : ∀ i ∈ A ∪ B,
      (if i ∈ A then ∑ j ∈ A, s i j else 0) + (if i ∈ B then ∑ j ∈ B, s i j else 0) ≤
        (∑ j ∈ A ∪ B, s i j) + (if i ∈ A ∩ B then ∑ j ∈ A ∩ B, s i j else 0) := by
    intro i _
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
    · have hiI : i ∈ A ∩ B := Finset.mem_inter.mpr ⟨hiA, hiB⟩
      simp only [hiA, hiB, hiI, ↓reduceIte]
      exact (Finset.sum_union_inter (f := s i)).ge
    · have hiI : i ∉ A ∩ B := fun h ↦ hiB (Finset.mem_inter.mp h).2
      simp only [hiA, hiB, hiI, ↓reduceIte, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun j _ _ ↦ hs i j)
    · have hiI : i ∉ A ∩ B := fun h ↦ hiA (Finset.mem_inter.mp h).1
      simp only [hiA, hiB, hiI, ↓reduceIte, zero_add, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun j _ _ ↦ hs i j)
    · have hiI : i ∉ A ∩ B := by simp [hiA]
      simp only [hiA, hiB, hiI, ↓reduceIte, add_zero]
      exact Finset.sum_nonneg fun j _ ↦ hs i j
  have hsum : ∑ i ∈ A ∪ B,
      ((if i ∈ A then ∑ j ∈ A, s i j else 0) + (if i ∈ B then ∑ j ∈ B, s i j else 0)) ≤
      ∑ i ∈ A ∪ B,
        ((∑ j ∈ A ∪ B, s i j) + (if i ∈ A ∩ B then ∑ j ∈ A ∩ B, s i j else 0)) :=
    Finset.sum_le_sum hrow
  have hA : ∑ i ∈ A ∪ B, (if i ∈ A then ∑ j ∈ A, s i j else 0) = ∑ i ∈ A, ∑ j ∈ A, s i j := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.subset_union_left]
  have hB : ∑ i ∈ A ∪ B, (if i ∈ B then ∑ j ∈ B, s i j else 0) = ∑ i ∈ B, ∑ j ∈ B, s i j := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.subset_union_right]
  have hI : ∑ i ∈ A ∪ B, (if i ∈ A ∩ B then ∑ j ∈ A ∩ B, s i j else 0) =
      ∑ i ∈ A ∩ B, ∑ j ∈ A ∩ B, s i j := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)]
  simp only [Finset.sum_add_distrib, hA, hB, hI] at hsum
  exact hsum

theorem isSubmodular_graphCut [DecidableEq E] {s : E → E → ℝ} (hs : ∀ i j, 0 ≤ s i j)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.IsSubmodular (graphCut s lam) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hmod : (∑ i : E, ∑ j ∈ A ∪ B, s i j) + (∑ i : E, ∑ j ∈ A ∩ B, s i j) =
      (∑ i : E, ∑ j ∈ A, s i j) + (∑ i : E, ∑ j ∈ B, s i j) := by
    simp only [← Finset.sum_add_distrib, Finset.sum_union_inter]
  have hpair := pairSum_supermodular hs A B
  have hmul : lam * ((∑ i ∈ A, ∑ j ∈ A, s i j) + (∑ i ∈ B, ∑ j ∈ B, s i j)) ≤
      lam * ((∑ i ∈ A ∪ B, ∑ j ∈ A ∪ B, s i j) + (∑ i ∈ A ∩ B, ∑ j ∈ A ∩ B, s i j)) :=
    mul_le_mul_of_nonneg_left hpair hlam
  simp only [graphCut_def]
  linarith

end GraphCut

/-! ### Log-determinant set function -/

section LogDet

variable {E : Type*} [DecidableEq E]

/-- Log-determinant objective $f_{\mathrm{LD}}(A) = \log \det(S_A)$ on principal submatrices
of `S : Matrix E E ℝ`. -/
@[expose] noncomputable def logDetSetFn (S : Matrix E E ℝ) (A : Finset E) : ℝ :=
  Real.log (S.submatrix (fun i : A ↦ i.val) (fun j : A ↦ j.val)).det

theorem logDetSetFn_def (S : Matrix E E ℝ) (A : Finset E) :
    logDetSetFn S A = Real.log (S.submatrix (fun i : A ↦ i.val) (fun j : A ↦ j.val)).det := rfl

@[simp]
theorem logDetSetFn_empty (S : Matrix E E ℝ) :
    logDetSetFn S ∅ = 0 := by
  simp [logDetSetFn_def]

end LogDet

/-! ### Probabilistic set cover -/

section ProbSetCover

variable {E : Type*} [Fintype E]

/-- Probabilistic set cover objective
$f_{\mathrm{PSC}}(A) = \sum_{i \in E} \left(1 - \prod_{j \in A} (1 - p_{ij})\right)$. -/
@[expose] def probSetCover (p : E → E → ℝ) (A : Finset E) : ℝ :=
  ∑ i : E, (1 - ∏ j ∈ A, (1 - p i j))

theorem probSetCover_def (p : E → E → ℝ) (A : Finset E) :
    probSetCover p A = ∑ i : E, (1 - ∏ j ∈ A, (1 - p i j)) := rfl

@[simp]
theorem probSetCover_empty (p : E → E → ℝ) :
    probSetCover p ∅ = 0 := by
  simp [probSetCover_def]

private lemma prod_one_sub_nonneg {α : Type*} {p : α → α → ℝ} (hp1 : ∀ i j, p i j ≤ 1)
    (i : α) (A : Finset α) :
    0 ≤ ∏ j ∈ A, (1 - p i j) :=
  Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hp1 i j)

private lemma prod_one_sub_le_one {α : Type*} {p : α → α → ℝ} (hp0 : ∀ i j, 0 ≤ p i j)
    (hp1 : ∀ i j, p i j ≤ 1) (i : α) (A : Finset α) :
    ∏ j ∈ A, (1 - p i j) ≤ 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj]
    nlinarith [sub_nonneg.mpr (hp1 i j), sub_le_self 1 (hp0 i j), prod_one_sub_nonneg hp1 i S]

theorem isPolymatroidFn_probSetCover [DecidableEq E] {p : E → E → ℝ} (hp0 : ∀ i j, 0 ≤ p i j)
    (hp1 : ∀ i j, p i j ≤ 1) :
    IsPolymatroidFn (probSetCover p) := by
  rw [isPolymatroidFn_iff]
  refine ⟨probSetCover_empty p, ?_, ?_⟩
  · intro A B hAB
    apply Finset.sum_le_sum
    intro i _
    have hprod : ∏ j ∈ B, (1 - p i j) ≤ ∏ j ∈ A, (1 - p i j) := by
      rw [← Finset.prod_sdiff hAB]
      exact mul_le_of_le_one_left (prod_one_sub_nonneg hp1 i A)
        (prod_one_sub_le_one hp0 hp1 i (B \ A))
    linarith
  · rw [TauCeti.isSubmodular_def]
    intro A B
    simp only [probSetCover_def, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    let c := ∏ j ∈ A ∩ B, (1 - p i j)
    let u := ∏ j ∈ A \ B, (1 - p i j)
    let v := ∏ j ∈ B \ A, (1 - p i j)
    have hc : 0 ≤ c := prod_one_sub_nonneg hp1 i (A ∩ B)
    have hu : u ≤ 1 := prod_one_sub_le_one hp0 hp1 i (A \ B)
    have hv : v ≤ 1 := prod_one_sub_le_one hp0 hp1 i (B \ A)
    have hqA : ∏ j ∈ A, (1 - p i j) = u * c := by
      have hsub : A ∩ B ⊆ A := Finset.inter_subset_left
      have hsdiff : A \ (A ∩ B) = A \ B := Finset.sdiff_inter_self_left A B
      rw [← Finset.prod_sdiff hsub, hsdiff]
    have hqB : ∏ j ∈ B, (1 - p i j) = v * c := by
      have hsub : A ∩ B ⊆ B := Finset.inter_subset_right
      have hsdiff : B \ (A ∩ B) = B \ A := Finset.sdiff_inter_self_right B A
      rw [← Finset.prod_sdiff hsub, hsdiff]
    have hqU : ∏ j ∈ A ∪ B, (1 - p i j) = u * (v * c) := by
      have hsub : B ⊆ A ∪ B := Finset.subset_union_right
      have hsdiff : (A ∪ B) \ B = A \ B := by
        ext x
        simp
      rw [← Finset.prod_sdiff hsub, hsdiff, hqB]
    have hfact : 0 ≤ c * (1 - u) * (1 - v) :=
      mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hu)) (sub_nonneg.mpr hv)
    dsimp only [c, u, v] at hqA hqB hqU hfact
    rw [hqA, hqB, hqU]
    linarith

end ProbSetCover

/-! ### Saturated coverage -/

section SaturatedCoverage

variable {E : Type*} [Fintype E]

/-- Saturated coverage objective $f_{\mathrm{SC}}(A) = \sum_{i \in E} \min\left(\alpha,
\sum_{j \in A} s_{ij}\right)$. -/
@[expose] def saturatedCoverage (s : E → E → ℝ) (α : ℝ) (A : Finset E) : ℝ :=
  ∑ i : E, min α (∑ j ∈ A, s i j)

theorem saturatedCoverage_def (s : E → E → ℝ) (α : ℝ) (A : Finset E) :
    saturatedCoverage s α A = ∑ i : E, min α (∑ j ∈ A, s i j) := rfl

@[simp]
theorem saturatedCoverage_empty (s : E → E → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    saturatedCoverage s α ∅ = 0 := by
  simp [saturatedCoverage_def, min_eq_right hα]

private lemma min_submodular_of_le {α x y z : ℝ} (hzx : z ≤ x) (hzy : z ≤ y) :
    min α (x + y - z) + min α z ≤ min α x + min α y := by
  by_cases hx : α ≤ x
  · by_cases hy : α ≤ y
    · have h1 : min α (x + y - z) ≤ α := min_le_left _ _
      have h2 : min α z ≤ α := min_le_left _ _
      rw [min_eq_left hx, min_eq_left hy]
      linarith
    · push Not at hy
      have hzα : z ≤ α := hzy.trans hy.le
      have h1 : min α (x + y - z) ≤ α := min_le_left _ _
      rw [min_eq_left hx, min_eq_right hy.le, min_eq_right hzα]
      linarith
  · push Not at hx
    by_cases hy : α ≤ y
    · have hzα : z ≤ α := hzx.trans hx.le
      have h1 : min α (x + y - z) ≤ α := min_le_left _ _
      rw [min_eq_right hx.le, min_eq_left hy, min_eq_right hzα]
      linarith
    · push Not at hy
      have hzα : z ≤ α := hzx.trans hx.le
      have h1 : min α (x + y - z) ≤ x + y - z := min_le_right _ _
      rw [min_eq_right hx.le, min_eq_right hy.le, min_eq_right hzα]
      linarith

theorem isPolymatroidFn_saturatedCoverage [DecidableEq E] {s : E → E → ℝ}
    (hs : ∀ i j, 0 ≤ s i j) {α : ℝ} (hα : 0 ≤ α) :
    IsPolymatroidFn (saturatedCoverage s α) := by
  rw [isPolymatroidFn_iff]
  refine ⟨saturatedCoverage_empty s hα, ?_, ?_⟩
  · intro A B hAB
    apply Finset.sum_le_sum
    intro i _
    exact min_le_min_left α (Finset.sum_le_sum_of_subset_of_nonneg hAB (fun j _ _ ↦ hs i j))
  · rw [TauCeti.isSubmodular_def]
    intro A B
    simp only [saturatedCoverage_def, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hmod : (∑ j ∈ A ∪ B, s i j) =
        (∑ j ∈ A, s i j) + (∑ j ∈ B, s i j) - ∑ j ∈ A ∩ B, s i j := by
      linarith [Finset.sum_union_inter (f := s i) (s₁ := A) (s₂ := B)]
    rw [hmod]
    exact min_submodular_of_le
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun j _ _ ↦ hs i j))
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun j _ _ ↦ hs i j))

end SaturatedCoverage

/-! ### Feature-based concave-over-modular coverage -/

section FeatureCoverage

variable {E : Type*}

/-- Feature-based concave-over-modular coverage objective
$f_{\mathrm{FB}}(A) = \sum_{\ell \in F} \psi\left(\sum_{j \in A} x_{j\ell}\right)$. -/
@[expose] def featureCoverage {ι : Type*} (features : Finset ι) (x : E → ι → ℝ) (ψ : ℝ → ℝ)
    (A : Finset E) : ℝ :=
  ∑ l ∈ features, ψ (∑ j ∈ A, x j l)

theorem featureCoverage_def {ι : Type*} (features : Finset ι) (x : E → ι → ℝ) (ψ : ℝ → ℝ)
    (A : Finset E) :
    featureCoverage features x ψ A = ∑ l ∈ features, ψ (∑ j ∈ A, x j l) := rfl

@[simp]
theorem featureCoverage_empty {ι : Type*} (features : Finset ι) (x : E → ι → ℝ) {ψ : ℝ → ℝ}
    (hψ0 : ψ 0 = 0) :
    featureCoverage features x ψ ∅ = 0 := by
  simp [featureCoverage_def, hψ0]

private lemma concaveOn_Ici_submodular_add {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Set.Ici 0) ψ)
    {z a b : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ψ (z + a + b) + ψ z ≤ ψ (z + a) + ψ (z + b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · ring_nf
    exact le_rfl
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · ring_nf
      exact le_rfl
    · have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
      have hcoef : b / (a + b) + a / (a + b) = 1 := by
        rw [← add_div, add_comm b a, div_self hab_pos.ne']
      have hcoef' : a / (a + b) + b / (a + b) = 1 := by
        rw [add_comm]
        exact hcoef
      have h1 := hψ.2 (show 0 ≤ z from hz)
        (show 0 ≤ z + a + b by linarith)
        (div_nonneg hb_pos.le hab_pos.le)
        (div_nonneg ha_pos.le hab_pos.le)
        hcoef
      have h2 := hψ.2 (show 0 ≤ z from hz)
        (show 0 ≤ z + a + b by linarith)
        (div_nonneg ha_pos.le hab_pos.le)
        (div_nonneg hb_pos.le hab_pos.le)
        hcoef'
      have hcomb1 : (b / (a + b)) • z + (a / (a + b)) • (z + a + b) = z + a := by
        rw [smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      have hcomb2 : (a / (a + b)) • z + (b / (a + b)) • (z + a + b) = z + b := by
        rw [smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [hcomb1] at h1
      rw [hcomb2] at h2
      have hsum : (b / (a + b)) • ψ z + (a / (a + b)) • ψ (z + a + b) +
          ((a / (a + b)) • ψ z + (b / (a + b)) • ψ (z + a + b)) = ψ (z + a + b) + ψ z := by
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        calc
          b / (a + b) * ψ z + a / (a + b) * ψ (z + a + b) +
              (a / (a + b) * ψ z + b / (a + b) * ψ (z + a + b))
              = (a / (a + b) + b / (a + b)) * ψ (z + a + b) +
                  (b / (a + b) + a / (a + b)) * ψ z := by ring
          _ = ψ (z + a + b) + ψ z := by rw [hcoef', hcoef]; ring
      linarith

theorem isPolymatroidFn_featureCoverage [DecidableEq E] {ι : Type*} (features : Finset ι)
    {x : E → ι → ℝ} (hx : ∀ j l, 0 ≤ x j l) {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ) :
    IsPolymatroidFn (featureCoverage features x ψ) := by
  rw [isPolymatroidFn_iff]
  refine ⟨featureCoverage_empty features x hψ0, ?_, ?_⟩
  · intro A B hAB
    apply Finset.sum_le_sum
    intro l _
    exact hψ_mono (Finset.sum_nonneg fun j _ ↦ hx j l) (Finset.sum_nonneg fun j _ ↦ hx j l)
      (Finset.sum_le_sum_of_subset_of_nonneg hAB (fun j _ _ ↦ hx j l))
  · rw [TauCeti.isSubmodular_def]
    intro A B
    simp only [featureCoverage_def, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    let z := ∑ j ∈ A ∩ B, x j l
    let a := ∑ j ∈ A \ B, x j l
    let b := ∑ j ∈ B \ A, x j l
    have hz : 0 ≤ z := Finset.sum_nonneg fun j _ ↦ hx j l
    have ha : 0 ≤ a := Finset.sum_nonneg fun j _ ↦ hx j l
    have hb : 0 ≤ b := Finset.sum_nonneg fun j _ ↦ hx j l
    have hwA : ∑ j ∈ A, x j l = z + a := by
      have hsub : A ∩ B ⊆ A := Finset.inter_subset_left
      have hsdiff : A \ (A ∩ B) = A \ B := Finset.sdiff_inter_self_left A B
      rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]
    have hwB : ∑ j ∈ B, x j l = z + b := by
      have hsub : A ∩ B ⊆ B := Finset.inter_subset_right
      have hsdiff : B \ (A ∩ B) = B \ A := Finset.sdiff_inter_self_right B A
      rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]
    have hwU : ∑ j ∈ A ∪ B, x j l = z + a + b := by
      have hsub : B ⊆ A ∪ B := Finset.subset_union_right
      have hsdiff : (A ∪ B) \ B = A \ B := by
        ext x
        simp
      rw [← Finset.sum_sdiff hsub, hsdiff, hwB]
      ring
    dsimp only [z, a, b] at hwA hwB hwU
    rw [hwA, hwB, hwU]
    exact concaveOn_Ici_submodular_add hψ_conc hz ha hb

end FeatureCoverage

end Optimization
