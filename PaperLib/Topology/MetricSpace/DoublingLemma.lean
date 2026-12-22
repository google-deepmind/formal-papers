/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import PaperLib.Topology.MetricSpace.MetricDoubling

/-!
# Poláčik–Quittner–Souplet Metric Doubling Lemma (Subtype-Domain API)

This module provides the subtype-domain (`M : D → ℝ`, `0 < M x`) formulation of the
Poláčik–Quittner–Souplet metric doubling lemma on complete metric spaces, factored onto the
canonical ambient-domain (`M : X → ℝ`, `0 ≤ M x`) development in
`PaperLib.Topology.MetricSpace.MetricDoubling` (`Metric.exists_doubling_point_of_completeSpace`),
together with a completeness necessity counterexample on `(0, 2) ⊂ ℝ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Metric.exists_doubling_point_of_lt_mul_infDist`: Poláčik–Quittner–Souplet doubling lemma on
  complete metric spaces for positive `M : D → ℝ` bounded above on compact subsets of `D`,
  deduced from `Metric.exists_doubling_point_of_completeSpace`.
* `Metric.exists_doubling_point_of_lt_mul_infDist_compl`: specialization to `Σ = Set.univ`, where
  `Γ = Dᶜ`.
* `Metric.not_exists_doubling_point_without_complete`: completeness necessity counterexample on
  `(0, 2) ⊂ ℝ`.

## References

* P. Poláčik, P. Quittner, and P. Souplet, *Singularity and decay estimates in superlinear
  problems via Liouville-type theorems. I. Elliptic equations and systems*, Duke Math. J.
  **139** (2007), no. 3, 555–579, `doi:10.1215/s0012-7094-07-13935-8`, Lemma 5.1.
* Wenguo Liang, Zhengce Zhang, *Gradient estimates and Liouville-type theorems for the
  semilinear elliptic equation involving the nonlinear gradient source*, arXiv:2609.13738 (2026)
  (source licensed under CC BY 4.0).

## Tags

metric space, doubling lemma, complete metric space, blow-up
-/

public section

noncomputable section

open Set

namespace Metric

section DoublingLemma

variable {X : Type*} [MetricSpace X]

/-- **Poláčik–Quittner–Souplet doubling lemma** on a complete metric space `(X, d)`.

Given a complete metric space `(X, d)`, subsets `D ⊆ Σ ⊆ X` with `Σ` closed (`Γ := Σ \ D`),
a positive function `M : D → ℝ` bounded above on every compact subset of `D`, and a parameter
`k > 0`: if `y ∈ D` satisfies `2 * k < M ⟨y, hyD⟩ * Metric.infDist y Γ`, then there exists
`x ∈ D` such that
1. `2 * k < M ⟨x, hxD⟩ * Metric.infDist x Γ`,
2. `M ⟨y, hyD⟩ ≤ M ⟨x, hxD⟩`, and
3. `M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩` for all `z ∈ D ∩ Metric.closedBall x (k / M ⟨x, hxD⟩)`. -/
theorem exists_doubling_point_of_lt_mul_infDist [CompleteSpace X] {D Sigma : Set X}
    (hDSigma : D ⊆ Sigma) (hSigma : IsClosed Sigma) (M : D → ℝ) (hMpos : ∀ x : D, 0 < M x)
    (hMbdd : ∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.val ∈ K → M x ≤ B)
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M ⟨y, hyD⟩ * infDist y (Sigma \ D)) :
    ∃ (x : X) (hxD : x ∈ D),
      2 * k < M ⟨x, hxD⟩ * infDist x (Sigma \ D) ∧
      M ⟨y, hyD⟩ ≤ M ⟨x, hxD⟩ ∧
      ∀ (z : X) (hzD : z ∈ D), z ∈ closedBall x (k / M ⟨x, hxD⟩) →
        M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩ := by
  classical
  let M' : X → ℝ := fun x ↦ if hx : x ∈ D then M ⟨x, hx⟩ else 0
  have hM' : ∀ (x : X) (hx : x ∈ D), M' x = M ⟨x, hx⟩ := fun _ hx ↦ dite_eq_left hx
  have hM'_nonneg : ∀ x ∈ D, 0 ≤ M' x := fun x hx ↦ by
    rw [hM' x hx]
    exact (hMpos ⟨x, hx⟩).le
  have hM'_bdd : ∀ K ⊆ D, IsCompact K → BddAbove (M' '' K) := by
    intro K hKD hK
    obtain ⟨B, hB⟩ := hMbdd K hK hKD
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    rw [hM' x (hKD hxK)]
    exact hB ⟨x, hKD hxK⟩ hxK
  have hy' : 2 * k < M' y * infDist y (Sigma \ D) := by
    rwa [hM' y hyD]
  obtain ⟨x, hxD, hx_dist, hMyx, hball⟩ :=
    exists_doubling_point_of_completeSpace hSigma hDSigma hM'_nonneg hM'_bdd hk hyD hy'
  rw [hM' x hxD] at hx_dist
  rw [hM' y hyD, hM' x hxD] at hMyx
  refine ⟨x, hxD, hx_dist, hMyx, fun z hzD hzcb ↦ ?_⟩
  have hball' : M' z ≤ 2 * M' x := hball z ⟨hzD, by rwa [hM' x hxD]⟩
  rwa [hM' z hzD, hM' x hxD] at hball'

/-- Specialization of the Poláčik–Quittner–Souplet doubling lemma to `Σ = Set.univ`, where
`Γ = Dᶜ`. -/
theorem exists_doubling_point_of_lt_mul_infDist_compl [CompleteSpace X] {D : Set X}
    (M : D → ℝ) (hMpos : ∀ x : D, 0 < M x)
    (hMbdd : ∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.val ∈ K → M x ≤ B)
    {k : ℝ} (hk : 0 < k) {y : X} (hyD : y ∈ D)
    (hy : 2 * k < M ⟨y, hyD⟩ * infDist y Dᶜ) :
    ∃ (x : X) (hxD : x ∈ D),
      2 * k < M ⟨x, hxD⟩ * infDist x Dᶜ ∧
      M ⟨y, hyD⟩ ≤ M ⟨x, hxD⟩ ∧
      ∀ (z : X) (hzD : z ∈ D), z ∈ closedBall x (k / M ⟨x, hxD⟩) →
        M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩ := by
  have hcompl : (univ : Set X) \ D = Dᶜ := by ext z; simp
  simpa only [hcompl] using
    exists_doubling_point_of_lt_mul_infDist (subset_univ D) isClosed_univ M hMpos hMbdd hk hyD
      (by simpa only [hcompl] using hy)

end DoublingLemma

section Counterexample

/-- Completeness of the ambient metric space is essential: on the incomplete space `X = (0, 2)`
with `D = (0, 1)`, `M(x) = 1 / x`, and `k = 3 / 4`, `y = 1/4` satisfies the doubling inequality and
`M` is bounded on every compact subset of `D`, yet no doubling point exists in `D`. -/
theorem not_exists_doubling_point_without_complete :
    let X := Set.Ioo (0 : ℝ) 2
    let D : Set X := {x | x.val < 1}
    let M : D → ℝ := fun x ↦ 1 / x.val.val
    (∀ x : D, 0 < M x) ∧
    (∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.val ∈ K → M x ≤ B) ∧
    (∃ (y : X) (hyD : y ∈ D), 2 * (3 / 4 : ℝ) < M ⟨y, hyD⟩ * infDist y Dᶜ) ∧
    ¬ ∃ (x : X) (hxD : x ∈ D),
      ∀ (z : X) (hzD : z ∈ D), z ∈ closedBall x ((3 / 4 : ℝ) / M ⟨x, hxD⟩) →
        M ⟨z, hzD⟩ ≤ 2 * M ⟨x, hxD⟩ := by
  let X := Set.Ioo (0 : ℝ) 2
  let D : Set X := {x | x.val < 1}
  let M : D → ℝ := fun x ↦ 1 / x.val.val
  have hMpos : ∀ x : D, 0 < M x := fun x ↦ div_pos one_pos x.val.property.1
  have hMbdd : ∀ K : Set X, IsCompact K → K ⊆ D → ∃ B : ℝ, ∀ x : D, x.val ∈ K → M x ≤ B :=
    fun K hK _ ↦ by
      have hMcont : ContinuousOn (fun x : X ↦ 1 / x.val) K :=
        continuousOn_const.div continuous_subtypeVal.continuousOn fun x _ ↦ x.property.1.ne'
      obtain ⟨B, hB⟩ := hK.bddAbove_image hMcont
      exact ⟨B, fun x hx ↦ hB ⟨x.val, hx, rfl⟩⟩
  let y : X := ⟨1 / 4, by constructor <;> norm_num⟩
  have hyD : y ∈ D := by simp [D, y]; norm_num
  have hGamma_ne : (Dᶜ : Set X).Nonempty :=
    ⟨⟨3 / 2, by constructor <;> norm_num⟩, by simp [D]; norm_num⟩
  have hinf : 3 / 4 ≤ infDist y Dᶜ := by
    rw [le_infDist hGamma_ne]
    intro z hz
    have hz1 : 1 ≤ z.val := not_lt.mp hz
    rw [Subtype.dist_eq, Real.dist_eq]
    have hle : (3 / 4 : ℝ) ≤ -(y.val - z.val) := by change 3 / 4 ≤ -(1 / 4 - z.val); linarith
    exact hle.trans (neg_le_abs _)
  have hy_ineq : 2 * (3 / 4 : ℝ) < M ⟨y, hyD⟩ * infDist y Dᶜ := by
    have hMy : M ⟨y, hyD⟩ = 4 := by norm_num [M, y]
    rw [hMy]
    linarith
  refine ⟨hMpos, hMbdd, ⟨y, hyD, hy_ineq⟩, ?_⟩
  rintro ⟨x, hxD, hx⟩
  have hxlt : x.val < 1 := hxD
  let z : X := ⟨x.val / 3, by constructor <;> linarith [x.property.1, x.property.2]⟩
  have hzD : z ∈ D := by change x.val / 3 < 1; linarith
  have hzcb : z ∈ closedBall x ((3 / 4 : ℝ) / M ⟨x, hxD⟩) := by
    rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]
    have hMval : (3 / 4 : ℝ) / M ⟨x, hxD⟩ = (3 / 4 : ℝ) * x.val := by
      simp only [M, div_div_eq_mul_div, div_one]
    rw [hMval, show z.val - x.val = -(2 / 3 * x.val) by simp [z]; ring, abs_neg,
      abs_of_pos (by linarith [x.property.1])]
    linarith [x.property.1]
  have hle := hx z hzD hzcb
  have hMz : M ⟨z, hzD⟩ = 3 * M ⟨x, hxD⟩ := by
    simp only [M, z]
    field_simp [x.property.1.ne']
  have hMx : 0 < M ⟨x, hxD⟩ := hMpos ⟨x, hxD⟩
  linarith

end Counterexample

end Metric
