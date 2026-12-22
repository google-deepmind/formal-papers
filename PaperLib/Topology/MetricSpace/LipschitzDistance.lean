/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lipschitz Distance Between Pseudometric Spaces

This module formalizes the logarithmic bi-Lipschitz distortion (`Metric.bilipLogDist`) of a
bijection between pseudometric spaces and the extended and real-valued Lipschitz distances
(`Metric.lipschitzEDist` and `Metric.lipschitzDist`) between pseudometric spaces, following
Burago--Burago--Ivanov (Chapter 7, Definition 7.2.1).

For a bijection $e : X \simeq Y$ between pseudometric spaces, `Metric.bilipLogDist e` is the
infimum in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ of all $\delta \ge 0$ such that
$$e^{-\delta} d_X(x, x') \le d_Y(e(x), e(x')) \le e^{\delta} d_X(x, x')$$
for all $x, x' \in X$. When $X$ is a nontrivial metric space, for any bi-Lipschitz bijection $e$,
this quantity equals $\log \max(\mathrm{Lip}(e), \mathrm{Lip}(e^{-1}))$. Taking the infimum over
all bijections $e : X \simeq Y$ defines the extended Lipschitz pseudometric
`Metric.lipschitzEDist X Y` and its real-valued projection `Metric.lipschitzDist X Y`.

## Main definitions

* `Metric.bilipLogDist`: logarithmic bi-Lipschitz distortion of a bijection `e : X ≃ Y` in `ℝ≥0∞`.
* `Metric.lipschitzEDist`: extended Lipschitz distance between pseudometric spaces in `ℝ≥0∞`.
* `Metric.lipschitzDist`: real-valued projection `(Metric.lipschitzEDist X Y).toReal`.

## Main results

* `Metric.bilipLogDist_refl`, `Metric.bilipLogDist_symm`, `Metric.bilipLogDist_trans`,
  `Metric.bilipLogDist_eq_zero_of_isometryEquiv`, `Metric.bilipLogDist_eq_top_of_not_isLipschitz`,
  `Metric.bilipLogDist_eq_top_of_not_isLipschitz_symm`: extended pseudometric, isometry, and
  non-Lipschitz properties of `Metric.bilipLogDist`.
* `Metric.one_le_max_lipschitzSeminorm_symm`, `Metric.bilipLogDist_eq_of_nontrivial`: exact
  logarithmic seminorm formula $\log \max(\mathrm{Lip}(e), \mathrm{Lip}(e^{-1}))$ for
  bi-Lipschitz bijections from a nontrivial metric space to a pseudometric space.
* `Metric.lipschitzEDist_le_bilipLogDist`, `Metric.lipschitzEDist_self`,
  `Metric.lipschitzEDist_comm`, `Metric.lipschitzEDist_triangle`,
  `Metric.lipschitzEDist_eq_zero_of_isometryEquiv`, `Metric.lipschitzEDist_isometryEquiv_left`,
  `Metric.lipschitzEDist_isometryEquiv_right`: extended pseudometric laws and invariance under
  isometric equivalences.
* `Metric.lipschitzDist_nonneg`, `Metric.lipschitzDist_self`, `Metric.lipschitzDist_comm`,
  `Metric.lipschitzDist_triangle`, `Metric.lipschitzDist_eq_zero_of_isometryEquiv`,
  `Metric.lipschitzDist_isometryEquiv_left`, `Metric.lipschitzDist_isometryEquiv_right`:
  corresponding basic laws for the real-valued Lipschitz distance.
* `Metric.lipschitzEDist_eq_zero_iff`: $(1 \pm \varepsilon)$-distortion characterization of
  zero extended Lipschitz distance.
* `Metric.lipschitzEDist_Icc_zero_one_zero_two`: exact evaluation
  `lipschitzEDist (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) = ENNReal.ofReal (Real.log 2)`.

## References

* D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, Providence, RI, 2001, Chapter 7,
  Definition 7.2.1, `doi:10.1090/gsm/033`, `ISBN 0-8218-2129-6`.
* Ivan N. Mikhailov, *Lipschitz distance between clouds*, arXiv:2510.22696 (2025) (source
  licensed under CC BY 4.0).

## Tags

Lipschitz distance, bi-Lipschitz distortion, pseudometric space, metric geometry
-/

public section

open Set
open scoped ENNReal

universe u v

namespace Metric

section BilipLogDist

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

private lemma exp_neg_mul_le_iff {δ a b : ℝ} :
    Real.exp (-δ) * a ≤ b ↔ a ≤ Real.exp δ * b := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos δ)]

/-- The *logarithmic bi-Lipschitz distortion* of a bijection `e : X ≃ Y` between pseudometric
spaces, defined in `ℝ≥0∞` as the infimum of all `δ ≥ 0` such that
`Real.exp (-δ) * dist x x' ≤ dist (e x) (e x') ≤ Real.exp δ * dist x x'` for all `x, x' : X`.
When `e` is not bi-Lipschitz, the admissible set is empty and the infimum evaluates to `⊤`. -/
@[expose] noncomputable def bilipLogDist (e : X ≃ Y) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 ≤ δ)
    (_ : ∀ x x' : X, Real.exp (-δ) * dist x x' ≤ dist (e x) (e x') ∧
      dist (e x) (e x') ≤ Real.exp δ * dist x x'),
    ENNReal.ofReal δ

/-- Explicit equational unfolding of `Metric.bilipLogDist`. -/
theorem bilipLogDist_def (e : X ≃ Y) :
    bilipLogDist e =
      ⨅ (δ : ℝ) (_ : 0 ≤ δ)
        (_ : ∀ x x' : X, Real.exp (-δ) * dist x x' ≤ dist (e x) (e x') ∧
          dist (e x) (e x') ≤ Real.exp δ * dist x x'),
        ENNReal.ofReal δ :=
  rfl

/-- Any nonnegative real logarithmic distortion bound `δ` for `e` bounds `Metric.bilipLogDist e`
from above by `ENNReal.ofReal δ`. -/
theorem bilipLogDist_le_ofReal {e : X ≃ Y} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x x' : X, Real.exp (-δ) * dist x x' ≤ dist (e x) (e x') ∧
      dist (e x) (e x') ≤ Real.exp δ * dist x x') :
    bilipLogDist e ≤ ENNReal.ofReal δ :=
  (iInf_le _ δ).trans ((iInf_le _ hδ).trans (iInf_le _ h))

/-- The identity equivalence on a pseudometric space has logarithmic bi-Lipschitz distortion `0`. -/
@[simp]
theorem bilipLogDist_refl : bilipLogDist (Equiv.refl X) = 0 := by
  refine le_antisymm ?_ zero_le
  simpa using bilipLogDist_le_ofReal le_rfl fun x x' ↦ by simp

private lemma bilipLogDist_symm_le (e : X ≃ Y) : bilipLogDist e.symm ≤ bilipLogDist e := by
  refine le_iInf fun δ ↦ le_iInf fun hδ ↦ le_iInf fun h ↦ ?_
  refine bilipLogDist_le_ofReal hδ fun y y' ↦ ?_
  obtain ⟨hlo, hhi⟩ := h (e.symm y) (e.symm y')
  simp only [Equiv.apply_symm_apply] at hlo hhi
  exact ⟨exp_neg_mul_le_iff.mpr hhi, exp_neg_mul_le_iff.mp hlo⟩

/-- Symmetry of `Metric.bilipLogDist`: inverting a bijection preserves its logarithmic
bi-Lipschitz distortion. -/
@[simp]
theorem bilipLogDist_symm (e : X ≃ Y) : bilipLogDist e.symm = bilipLogDist e :=
  le_antisymm (bilipLogDist_symm_le e) (by simpa using bilipLogDist_symm_le e.symm)

/-- Triangle inequality for `Metric.bilipLogDist` under composition of bijections. -/
theorem bilipLogDist_trans (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    bilipLogDist (e₁.trans e₂) ≤ bilipLogDist e₁ + bilipLogDist e₂ := by
  let P₁ (δ : ℝ) : Prop := 0 ≤ δ ∧
    ∀ x x' : X, Real.exp (-δ) * dist x x' ≤ dist (e₁ x) (e₁ x') ∧
      dist (e₁ x) (e₁ x') ≤ Real.exp δ * dist x x'
  let P₂ (δ : ℝ) : Prop := 0 ≤ δ ∧
    ∀ y y' : Y, Real.exp (-δ) * dist y y' ≤ dist (e₂ y) (e₂ y') ∧
      dist (e₂ y) (e₂ y') ≤ Real.exp δ * dist y y'
  have h₁ : bilipLogDist e₁ = ⨅ p : {δ : ℝ // P₁ δ}, ENNReal.ofReal p.val := by
    simp only [bilipLogDist_def, P₁, iInf_subtype, iInf_and]
  have h₂ : bilipLogDist e₂ = ⨅ q : {δ : ℝ // P₂ δ}, ENNReal.ofReal q.val := by
    simp only [bilipLogDist_def, P₂, iInf_subtype, iInf_and]
  rw [h₁, h₂, ENNReal.iInf_add]
  refine le_iInf fun p ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q ↦ ?_
  rw [← ENNReal.ofReal_add p.property.1 q.property.1]
  refine bilipLogDist_le_ofReal (add_nonneg p.property.1 q.property.1) fun x x' ↦ ?_
  obtain ⟨hlo₁, hhi₁⟩ := p.property.2 x x'
  obtain ⟨hlo₂, hhi₂⟩ := q.property.2 (e₁ x) (e₁ x')
  simp only [Equiv.trans_apply]
  constructor
  · calc Real.exp (-(p.val + q.val)) * dist x x'
      _ = (Real.exp (-q.val) * Real.exp (-p.val)) * dist x x' := by
        rw [← Real.exp_add, neg_add_rev]
      _ = Real.exp (-q.val) * (Real.exp (-p.val) * dist x x') := mul_assoc _ _ _
      _ ≤ Real.exp (-q.val) * dist (e₁ x) (e₁ x') :=
        mul_le_mul_of_nonneg_left hlo₁ (Real.exp_nonneg _)
      _ ≤ dist (e₂ (e₁ x)) (e₂ (e₁ x')) := hlo₂
  · calc dist (e₂ (e₁ x)) (e₂ (e₁ x'))
      _ ≤ Real.exp q.val * dist (e₁ x) (e₁ x') := hhi₂
      _ ≤ Real.exp q.val * (Real.exp p.val * dist x x') :=
        mul_le_mul_of_nonneg_left hhi₁ (Real.exp_nonneg _)
      _ = (Real.exp p.val * Real.exp q.val) * dist x x' := by ring
      _ = Real.exp (p.val + q.val) * dist x x' := by rw [← Real.exp_add]

/-- Every isometric equivalence between pseudometric spaces has logarithmic bi-Lipschitz
distortion `0`. -/
theorem bilipLogDist_eq_zero_of_isometryEquiv (e : X ≃ᵢ Y) :
    bilipLogDist e.toEquiv = 0 := by
  refine le_antisymm ?_ zero_le
  simpa using bilipLogDist_le_ofReal le_rfl fun x x' ↦ by simp [e.dist_eq]

/-- If `e : X ≃ Y` is not Lipschitz, then `Metric.bilipLogDist e = ⊤`. -/
theorem bilipLogDist_eq_top_of_not_isLipschitz {e : X ≃ Y} (hf : ¬ IsLipschitz e) :
    bilipLogDist e = ⊤ := by
  rw [bilipLogDist_def]
  refine iInf_eq_top.mpr fun δ ↦ iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun h ↦ ?_
  exact False.elim (hf (isLipschitz_iff_exists_real.mpr
    ⟨Real.exp δ, Real.exp_nonneg δ, fun x x' ↦ (h x x').2⟩))

/-- If `e.symm : Y ≃ X` is not Lipschitz, then `Metric.bilipLogDist e = ⊤`. -/
theorem bilipLogDist_eq_top_of_not_isLipschitz_symm {e : X ≃ Y} (hf : ¬ IsLipschitz e.symm) :
    bilipLogDist e = ⊤ := by
  rw [← bilipLogDist_symm]
  exact bilipLogDist_eq_top_of_not_isLipschitz hf

end BilipLogDist

section SeminormFormula

/-- On a nontrivial metric space, the maximum of the optimal Lipschitz seminorms of a
bi-Lipschitz bijection `e : X ≃ Y` and its inverse `e.symm` is at least `1`. -/
theorem one_le_max_lipschitzSeminorm_symm {X Y : Type*} [MetricSpace X] [Nontrivial X]
    [PseudoMetricSpace Y] {e : X ≃ Y} (hf : IsLipschitz e) (hf_inv : IsLipschitz e.symm) :
    1 ≤ max (lipschitzSeminorm e) (lipschitzSeminorm e.symm) := by
  obtain ⟨x, x', hne⟩ := exists_pair_ne X
  have hd_pos : 0 < dist x x' := dist_pos.mpr hne
  have hprod : dist x x' ≤
      (lipschitzSeminorm e.symm * lipschitzSeminorm e) * dist x x' := by
    calc dist x x'
      _ = dist (e.symm (e x)) (e.symm (e x')) := by simp
      _ ≤ lipschitzSeminorm e.symm * dist (e x) (e x') :=
        dist_le_lipschitzSeminorm_mul_dist hf_inv (e x) (e x')
      _ ≤ lipschitzSeminorm e.symm * (lipschitzSeminorm e * dist x x') :=
        mul_le_mul_of_nonneg_left (dist_le_lipschitzSeminorm_mul_dist hf x x')
          (lipschitzSeminorm_nonneg e.symm)
      _ = (lipschitzSeminorm e.symm * lipschitzSeminorm e) * dist x x' := (mul_assoc _ _ _).symm
  have h1 : 1 ≤ lipschitzSeminorm e.symm * lipschitzSeminorm e := by
    nlinarith
  by_contra! hlt
  have hlt₁ : lipschitzSeminorm e < 1 := (le_max_left _ _).trans_lt hlt
  have hlt₂ : lipschitzSeminorm e.symm < 1 := (le_max_right _ _).trans_lt hlt
  have hnn₂ : 0 ≤ lipschitzSeminorm e.symm := lipschitzSeminorm_nonneg e.symm
  nlinarith

/-- Exact seminorm formula for `Metric.bilipLogDist`: for any bi-Lipschitz bijection `e : X ≃ Y`
from a nontrivial metric space `X` to a pseudometric space `Y`,
`bilipLogDist e = ENNReal.ofReal (Real.log (max (lipschitzSeminorm e) (lipschitzSeminorm e.symm)))`.
-/
theorem bilipLogDist_eq_of_nontrivial {X Y : Type*} [MetricSpace X] [Nontrivial X]
    [PseudoMetricSpace Y] {e : X ≃ Y} (hf : IsLipschitz e) (hf_inv : IsLipschitz e.symm) :
    bilipLogDist e =
      ENNReal.ofReal (Real.log (max (lipschitzSeminorm e) (lipschitzSeminorm e.symm))) := by
  set M := max (lipschitzSeminorm e) (lipschitzSeminorm e.symm)
  have h1M : 1 ≤ M := one_le_max_lipschitzSeminorm_symm hf hf_inv
  have hM_pos : 0 < M := zero_lt_one.trans_le h1M
  set δ₀ := Real.log M
  have hδ₀_nonneg : 0 ≤ δ₀ := Real.log_nonneg h1M
  have hexp_δ₀ : Real.exp δ₀ = M := Real.exp_log hM_pos
  refine le_antisymm ?_ ?_
  · refine bilipLogDist_le_ofReal hδ₀_nonneg fun x x' ↦ ?_
    have hhi : dist (e x) (e x') ≤ Real.exp δ₀ * dist x x' := by
      calc dist (e x) (e x')
        _ ≤ lipschitzSeminorm e * dist x x' := dist_le_lipschitzSeminorm_mul_dist hf x x'
        _ ≤ M * dist x x' := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
        _ = Real.exp δ₀ * dist x x' := by rw [hexp_δ₀]
    have hinv : dist x x' ≤ Real.exp δ₀ * dist (e x) (e x') := by
      calc dist x x'
        _ = dist (e.symm (e x)) (e.symm (e x')) := by simp
        _ ≤ lipschitzSeminorm e.symm * dist (e x) (e x') :=
          dist_le_lipschitzSeminorm_mul_dist hf_inv (e x) (e x')
        _ ≤ M * dist (e x) (e x') := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
        _ = Real.exp δ₀ * dist (e x) (e x') := by rw [hexp_δ₀]
    exact ⟨exp_neg_mul_le_iff.mpr hinv, hhi⟩
  · refine le_iInf fun δ ↦ le_iInf fun _ ↦ le_iInf fun h ↦ ?_
    have hlip₁ : lipschitzSeminorm e ≤ Real.exp δ :=
      lipschitzSeminorm_le_of_forall (Real.exp_nonneg δ) fun x x' ↦ (h x x').2
    have hlip₂ : lipschitzSeminorm e.symm ≤ Real.exp δ := by
      refine lipschitzSeminorm_le_of_forall (Real.exp_nonneg δ) fun y y' ↦ ?_
      have hlo := (h (e.symm y) (e.symm y')).1
      simp only [Equiv.apply_symm_apply] at hlo
      exact exp_neg_mul_le_iff.mp hlo
    have hM_le : M ≤ Real.exp δ := max_le hlip₁ hlip₂
    have hδ₀_le : δ₀ ≤ δ := (Real.log_le_iff_le_exp hM_pos).mpr hM_le
    exact ENNReal.ofReal_le_ofReal hδ₀_le

end SeminormFormula

section LipschitzDistanceExplicit

/-- The *extended Lipschitz distance* between two pseudometric spaces `X` and `Y`, defined in
`ℝ≥0∞` as the infimum of `Metric.bilipLogDist e` over all bijections `e : X ≃ Y`. When `X` and
`Y` are not bi-Lipschitz equivalent, the infimum evaluates to `⊤`. -/
@[expose] noncomputable def lipschitzEDist (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] : ℝ≥0∞ :=
  ⨅ (e : X ≃ Y), bilipLogDist e

/-- The *real-valued Lipschitz distance* between two pseudometric spaces `X` and `Y`, defined as
`(Metric.lipschitzEDist X Y).toReal` (taking the totalized value `0` when `lipschitzEDist X Y = ⊤`).
-/
@[expose] noncomputable def lipschitzDist (X Y : Type*) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] : ℝ :=
  (lipschitzEDist X Y).toReal

/-- Explicit equational unfolding of `Metric.lipschitzEDist`. -/
theorem lipschitzEDist_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    lipschitzEDist X Y = ⨅ (e : X ≃ Y), bilipLogDist e :=
  rfl

/-- Explicit equational unfolding of `Metric.lipschitzDist`. -/
theorem lipschitzDist_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    lipschitzDist X Y = (lipschitzEDist X Y).toReal :=
  rfl

/-- The extended Lipschitz distance from any pseudometric space to itself is `0`. -/
@[simp]
theorem lipschitzEDist_self (X : Type*) [PseudoMetricSpace X] :
    lipschitzEDist X X = 0 :=
  le_antisymm ((iInf_le _ (Equiv.refl X)).trans_eq bilipLogDist_refl) zero_le

private lemma lipschitzEDist_le_symm (X : Type u) (Y : Type v) [PseudoMetricSpace X]
    [PseudoMetricSpace Y] : lipschitzEDist X Y ≤ lipschitzEDist Y X :=
  le_iInf fun e ↦ (iInf_le _ e.symm).trans_eq (bilipLogDist_symm e)

/-- Symmetry of the extended Lipschitz distance. -/
theorem lipschitzEDist_comm (X : Type u) [PseudoMetricSpace X] (Y : Type v) [PseudoMetricSpace Y] :
    lipschitzEDist X Y = lipschitzEDist Y X :=
  le_antisymm (lipschitzEDist_le_symm X Y) (lipschitzEDist_le_symm Y X)

/-- Triangle inequality for the extended Lipschitz distance. -/
theorem lipschitzEDist_triangle (X Y Z : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] :
    lipschitzEDist X Z ≤ lipschitzEDist X Y + lipschitzEDist Y Z := by
  rw [lipschitzEDist_def X Z, lipschitzEDist_def X Y, lipschitzEDist_def Y Z, ENNReal.iInf_add]
  refine le_iInf fun e₁ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun e₂ ↦ ?_
  exact (iInf_le _ (e₁.trans e₂)).trans (bilipLogDist_trans e₁ e₂)

/-- The real-valued Lipschitz distance is nonnegative. -/
theorem lipschitzDist_nonneg (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    0 ≤ lipschitzDist X Y := by
  rw [lipschitzDist_def]
  exact ENNReal.toReal_nonneg

/-- The real-valued Lipschitz distance from any pseudometric space to itself is `0`. -/
@[simp]
theorem lipschitzDist_self (X : Type*) [PseudoMetricSpace X] :
    lipschitzDist X X = 0 := by
  simp [lipschitzDist_def]

/-- Symmetry of the real-valued Lipschitz distance. -/
theorem lipschitzDist_comm (X : Type u) [PseudoMetricSpace X] (Y : Type v) [PseudoMetricSpace Y] :
    lipschitzDist X Y = lipschitzDist Y X := by
  rw [lipschitzDist_def, lipschitzDist_def, lipschitzEDist_comm X Y]

/-- Triangle inequality for `Metric.lipschitzDist` when the intermediate extended distances are
finite. -/
theorem lipschitzDist_triangle (X Y Z : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (hXY : lipschitzEDist X Y ≠ ⊤) (hYZ : lipschitzEDist Y Z ≠ ⊤) :
    lipschitzDist X Z ≤ lipschitzDist X Y + lipschitzDist Y Z := by
  rw [lipschitzDist_def, lipschitzDist_def, lipschitzDist_def, ← ENNReal.toReal_add hXY hYZ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXY, hYZ⟩) (lipschitzEDist_triangle X Y Z)

/-- Characterization of zero extended Lipschitz distance: `lipschitzEDist X Y = 0` if and only
if for every `ε ∈ (0, 1)` there exists a bijection `e : X ≃ Y` with `(1 ± ε)` two-sided
multiplicative distance distortion. -/
theorem lipschitzEDist_eq_zero_iff (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    lipschitzEDist X Y = 0 ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ e : X ≃ Y, ∀ x x' : X,
          (1 - ε) * dist x x' ≤ dist (e x) (e x') ∧
          dist (e x) (e x') ≤ (1 + ε) * dist x x' ∧
          (1 - ε) * dist (e x) (e x') ≤ dist x x' ∧
          dist x x' ≤ (1 + ε) * dist (e x) (e x') := by
  constructor
  · intro h0 ε hε₀ hε₁
    have hlog₁ : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hlog₂ : 0 < -Real.log (1 - ε) :=
      neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    set δ := min (Real.log (1 + ε)) (-Real.log (1 - ε))
    have hδ_pos : 0 < δ := lt_min hlog₁ hlog₂
    have hlt : lipschitzEDist X Y < ENNReal.ofReal δ := by
      rw [h0]
      exact ENNReal.ofReal_pos.mpr hδ_pos
    rw [lipschitzEDist_def, iInf_lt_iff] at hlt
    obtain ⟨e, he_lt⟩ := hlt
    rw [bilipLogDist_def, iInf_lt_iff] at he_lt
    obtain ⟨δ', he_lt⟩ := he_lt
    rw [iInf_lt_iff] at he_lt
    obtain ⟨_, he_lt⟩ := he_lt
    rw [iInf_lt_iff] at he_lt
    obtain ⟨he, hofReal⟩ := he_lt
    have hδ'_lt : δ' < δ := by
      by_contra! hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hofReal
    have hexp_hi : Real.exp δ' ≤ 1 + ε := by
      calc Real.exp δ'
        _ ≤ Real.exp (Real.log (1 + ε)) :=
          Real.exp_le_exp.mpr (hδ'_lt.le.trans (min_le_left _ _))
        _ = 1 + ε := Real.exp_log (by linarith)
    have hexp_lo : 1 - ε ≤ Real.exp (-δ') := by
      have hneg : Real.log (1 - ε) ≤ -δ' :=
        le_neg.mp (hδ'_lt.le.trans (min_le_right _ _))
      calc 1 - ε
        _ = Real.exp (Real.log (1 - ε)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (-δ') := Real.exp_le_exp.mpr hneg
    refine ⟨e, fun x x' ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := he x x'
    have h1 : (1 - ε) * dist x x' ≤ dist (e x) (e x') :=
      (mul_le_mul_of_nonneg_right hexp_lo dist_nonneg).trans hlo
    have h2 : dist (e x) (e x') ≤ (1 + ε) * dist x x' :=
      hhi.trans (mul_le_mul_of_nonneg_right hexp_hi dist_nonneg)
    have h3 : (1 - ε) * dist (e x) (e x') ≤ dist x x' :=
      (mul_le_mul_of_nonneg_right hexp_lo dist_nonneg).trans (exp_neg_mul_le_iff.mpr hhi)
    have h4 : dist x x' ≤ (1 + ε) * dist (e x) (e x') :=
      (exp_neg_mul_le_iff.mp hlo).trans (mul_le_mul_of_nonneg_right hexp_hi dist_nonneg)
    exact ⟨h1, h2, h3, h4⟩
  · intro h
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
    rw [zero_add]
    set t : ℝ := (r : ℝ)
    have ht : 0 < t := NNReal.coe_pos.mpr hr
    have hexp_neg_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    set ε := min (1 - Real.exp (-t)) (1 / 2)
    have hε₀ : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε₁ : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hexp_lo : Real.exp (-t) ≤ 1 - ε := by
      have : ε ≤ 1 - Real.exp (-t) := min_le_left _ _
      linarith
    have hexp_hi : 1 + ε ≤ Real.exp t := by
      have h1 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
      have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      linarith
    obtain ⟨e, he⟩ := h ε hε₀ hε₁
    have hle_ofReal : lipschitzEDist X Y ≤ ENNReal.ofReal t := by
      refine (iInf_le _ e).trans (bilipLogDist_le_ofReal ht.le fun x x' ↦ ?_)
      obtain ⟨h1, h2, _, _⟩ := he x x'
      exact ⟨(mul_le_mul_of_nonneg_right hexp_lo dist_nonneg).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hexp_hi dist_nonneg)⟩
    simpa [t] using hle_ofReal

end LipschitzDistanceExplicit

section LipschitzDistanceImplicit

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- The extended Lipschitz distance between `X` and `Y` is bounded above by the logarithmic
bi-Lipschitz distortion of any bijection `e : X ≃ Y`. -/
theorem lipschitzEDist_le_bilipLogDist (e : X ≃ Y) :
    lipschitzEDist X Y ≤ bilipLogDist e :=
  iInf_le _ e

/-- Isometrically equivalent pseudometric spaces have extended Lipschitz distance `0`. -/
theorem lipschitzEDist_eq_zero_of_isometryEquiv (e : X ≃ᵢ Y) :
    lipschitzEDist X Y = 0 :=
  le_antisymm
    ((lipschitzEDist_le_bilipLogDist e.toEquiv).trans_eq
      (bilipLogDist_eq_zero_of_isometryEquiv e))
    zero_le

/-- Invariance of `Metric.lipschitzEDist` under isometric equivalence in the first argument. -/
theorem lipschitzEDist_isometryEquiv_left (e : X ≃ᵢ Y) :
    lipschitzEDist X Z = lipschitzEDist Y Z := by
  refine le_antisymm ?_ ?_
  · calc lipschitzEDist X Z
      _ ≤ lipschitzEDist X Y + lipschitzEDist Y Z := lipschitzEDist_triangle X Y Z
      _ = lipschitzEDist Y Z := by rw [lipschitzEDist_eq_zero_of_isometryEquiv e, zero_add]
  · calc lipschitzEDist Y Z
      _ ≤ lipschitzEDist Y X + lipschitzEDist X Z := lipschitzEDist_triangle Y X Z
      _ = lipschitzEDist X Z := by
        rw [lipschitzEDist_eq_zero_of_isometryEquiv e.symm, zero_add]

/-- Invariance of `Metric.lipschitzEDist` under isometric equivalence in the second argument. -/
theorem lipschitzEDist_isometryEquiv_right (e : Y ≃ᵢ Z) :
    lipschitzEDist X Y = lipschitzEDist X Z := by
  rw [lipschitzEDist_comm X Y, lipschitzEDist_comm X Z]
  exact lipschitzEDist_isometryEquiv_left e

/-- Isometrically equivalent pseudometric spaces have real-valued Lipschitz distance `0`. -/
theorem lipschitzDist_eq_zero_of_isometryEquiv (e : X ≃ᵢ Y) :
    lipschitzDist X Y = 0 := by
  simp [lipschitzDist_def, lipschitzEDist_eq_zero_of_isometryEquiv e]

/-- Invariance of `Metric.lipschitzDist` under isometric equivalence in the first argument. -/
theorem lipschitzDist_isometryEquiv_left (e : X ≃ᵢ Y) :
    lipschitzDist X Z = lipschitzDist Y Z := by
  rw [lipschitzDist_def, lipschitzDist_def, lipschitzEDist_isometryEquiv_left e]

/-- Invariance of `Metric.lipschitzDist` under isometric equivalence in the second argument. -/
theorem lipschitzDist_isometryEquiv_right (e : Y ≃ᵢ Z) :
    lipschitzDist X Y = lipschitzDist X Z := by
  rw [lipschitzDist_def, lipschitzDist_def, lipschitzEDist_isometryEquiv_right e]

end LipschitzDistanceImplicit

section Examples

/-- Concrete evaluation: the extended Lipschitz distance between the closed intervals `[0, 1]`
and `[0, 2]` in `ℝ` equals `ENNReal.ofReal (Real.log 2)`. -/
theorem lipschitzEDist_Icc_zero_one_zero_two :
    lipschitzEDist (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 2) = ENNReal.ofReal (Real.log 2) := by
  refine le_antisymm ?_ ?_
  · let e : Icc (0 : ℝ) 1 ≃ Icc (0 : ℝ) 2 :=
      { toFun := fun x ↦ ⟨2 * x.val, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩
        invFun := fun y ↦ ⟨y.val / 2, ⟨by linarith [y.property.1], by linarith [y.property.2]⟩⟩
        left_inv := fun x ↦ Subtype.ext (by ring)
        right_inv := fun y ↦ Subtype.ext (by ring) }
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine (lipschitzEDist_le_bilipLogDist e).trans
      (bilipLogDist_le_ofReal hlog2 fun x x' ↦ ?_)
    have hdist : dist (e x) (e x') = 2 * dist x x' := by
      change dist (2 * x.val) (2 * x'.val) = 2 * dist x.val x'.val
      rw [Real.dist_eq, Real.dist_eq]
      have hfactor : 2 * x.val - 2 * x'.val = 2 * (x.val - x'.val) := by ring
      rw [hfactor, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hdist, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hd_nn : 0 ≤ dist x x' := dist_nonneg
    constructor <;> nlinarith
  · refine le_iInf fun e ↦ le_iInf fun δ ↦ le_iInf fun _ ↦ le_iInf fun h ↦ ?_
    let y₀ : Icc (0 : ℝ) 2 := ⟨0, by norm_num⟩
    let y₂ : Icc (0 : ℝ) 2 := ⟨2, by norm_num⟩
    have hy_dist : dist y₀ y₂ = 2 := by
      change dist (0 : ℝ) 2 = 2
      rw [Real.dist_eq]
      norm_num
    have hx_dist : dist (e.symm y₀) (e.symm y₂) ≤ 1 := by
      change dist (e.symm y₀).val (e.symm y₂).val ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;>
        linarith [(e.symm y₀).property.1, (e.symm y₀).property.2, (e.symm y₂).property.1,
            (e.symm y₂).property.2]
    have hhi := (h (e.symm y₀) (e.symm y₂)).2
    simp only [Equiv.apply_symm_apply, hy_dist] at hhi
    have h2_le : (2 : ℝ) ≤ Real.exp δ := by
      nlinarith [Real.exp_nonneg δ]
    have hlog_le : Real.log 2 ≤ δ :=
      (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr h2_le
    exact ENNReal.ofReal_le_ofReal hlog_le

end Examples

end Metric
