/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HyperbolicDomain.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Complex.HyperbolicDomain
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# The Triangular Ratio Metric

This module defines the triangular boundary sum `Metric.triangularBoundarySum` and the
triangular ratio metric `Metric.triangularRatioDist` on arbitrary pseudometric spaces, develops
their basic metric-space, continuity, similarity-invariance, and domain-monotonicity properties,
establishes exact formulas and equivalence with `Real.tanh (domainHyperbolicDist / 2)` on open
half-planes in `ℂ`, and records explicit positive and negative witnesses.

## Main declarations

* `Metric.triangularBoundarySum`, `Metric.triangularBoundarySum_def`,
  `Metric.triangularBoundarySum_comm`, `Metric.triangularBoundarySum_nonneg`,
  `Metric.triangularBoundarySum_self`, `Metric.triangularBoundarySum_pos_of_mem_isOpen`,
  `Metric.continuous_triangularBoundarySum`: the boundary distance sum
  `⨅ z : frontier D, dist x z.1 + dist z.1 y` and its Lipschitz continuity.
* `Metric.triangularRatioDist`, `Metric.triangularRatioDist_def`, `Metric.triangularRatioDist_self`,
  `Metric.triangularRatioDist_comm`, `Metric.triangularRatioDist_nonneg`,
  `Metric.triangularRatioDist_le_one`, `Metric.triangularRatioDist_eq_zero_iff`,
  `Metric.triangularRatioDist_eq_iSup`, `Metric.continuousOn_triangularRatioDist`:
  the triangular ratio metric `dist x y / triangularBoundarySum D x y`.
* `Metric.triangularRatioDist_image_vadd`, `Metric.triangularRatioDist_image_smul`,
  `Metric.triangularRatioDist_le_of_subset`: similarity invariance and open-domain monotonicity in
  real normed spaces.
* `Complex.triangularRatioDist_affine`, `Complex.triangularRatioDist_conj`,
  `Complex.frontier_upperHalfPlaneSet`, `Complex.triangularBoundarySum_upperHalfPlaneSet`,
  `Complex.triangularRatioDist_upperHalfPlaneSet`,
  `Complex.triangularRatioDist_eq_tanh_domainHyperbolicDist_upperHalfPlaneSet`,
  `Complex.triangularRatioDist_eq_tanh_domainHyperbolicDist_affine_upperHalfPlane`:
  exact evaluation on half-planes in `ℂ` and agreement with `Real.tanh (ρ_H / 2)`.
* `Complex.triangularRatioDist_upperHalfPlaneSet_I_two_I`,
  `Complex.triangularRatioDist_ball_zero_one_neg_half_half`,
  `Complex.triangularRatioDist_punctured_ball_neg_half_half`: positive and negative witnesses.

## References

* A. Kushaeva, S. Nasyrov, *Comparison of hyperbolic metric and triangular ratio metric in a
  square*, arXiv:2602.04733 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Metric

/-! ### Definition and Basic Properties -/

section PseudoMetricSpace

variable {α : Type*} [PseudoMetricSpace α]

/-- The **triangular boundary sum** of two points `x, y` with respect to `D ⊆ α`, defined as
`⨅ z : frontier D, dist x z.1 + dist z.1 y`. -/
noncomputable def triangularBoundarySum (D : Set α) (x y : α) : ℝ :=
  ⨅ z : frontier D, dist x z.val + dist z.val y

/-- Definitional formula for `Metric.triangularBoundarySum`. -/
theorem triangularBoundarySum_def (D : Set α) (x y : α) :
    triangularBoundarySum D x y = ⨅ z : frontier D, dist x z.val + dist z.val y :=
  rfl

/-- Symmetry of `Metric.triangularBoundarySum`. -/
theorem triangularBoundarySum_comm (D : Set α) (x y : α) :
    triangularBoundarySum D x y = triangularBoundarySum D y x := by
  simp only [triangularBoundarySum_def]
  refine iInf_congr fun z ↦ ?_
  rw [dist_comm x z.val, dist_comm z.val y, add_comm]

private lemma triangularBoundarySum_empty {D : Set α} (h : ¬ (frontier D).Nonempty) (x y : α) :
    triangularBoundarySum D x y = 0 := by
  have hmt : frontier D = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have : IsEmpty (frontier D) := hmt ▸ Subtype.isEmpty_false
  rw [triangularBoundarySum_def, Real.iInf_of_isEmpty]

private lemma bddBelow_triangularBoundarySum (D : Set α) (x y : α) :
    BddBelow (Set.range fun z : frontier D ↦ dist x z.val + dist z.val y) :=
  ⟨0, fun _ ⟨_, hz⟩ ↦ hz ▸ add_nonneg dist_nonneg dist_nonneg⟩

/-- Nonnegativity of `Metric.triangularBoundarySum`. -/
theorem triangularBoundarySum_nonneg (D : Set α) (x y : α) :
    0 ≤ triangularBoundarySum D x y := by
  by_cases hne : (frontier D).Nonempty
  · have : Nonempty (frontier D) := hne.to_subtype
    exact le_ciInf fun _ ↦ add_nonneg dist_nonneg dist_nonneg
  · rw [triangularBoundarySum_empty hne]

/-- Pointwise upper bound `triangularBoundarySum D x y ≤ dist x z + dist z y` for
`z ∈ frontier D`. -/
theorem triangularBoundarySum_le_dist_add {D : Set α} {z : α} (hz : z ∈ frontier D) (x y : α) :
    triangularBoundarySum D x y ≤ dist x z + dist z y :=
  ciInf_le (bddBelow_triangularBoundarySum D x y) ⟨z, hz⟩

/-- Characterization of lower bounds for `Metric.triangularBoundarySum D x y` when `frontier D` is
nonempty. -/
theorem le_triangularBoundarySum_iff {D : Set α} (hne : (frontier D).Nonempty) {x y : α}
    {r : ℝ} :
    r ≤ triangularBoundarySum D x y ↔ ∀ z ∈ frontier D, r ≤ dist x z + dist z y := by
  have : Nonempty (frontier D) := hne.to_subtype
  simp only [triangularBoundarySum_def, le_ciInf_iff (bddBelow_triangularBoundarySum D x y),
    Subtype.forall]

/-- Triangle inequality lower bound `dist x y ≤ triangularBoundarySum D x y` when `frontier D` is
nonempty. -/
theorem dist_le_triangularBoundarySum {D : Set α} (hne : (frontier D).Nonempty) (x y : α) :
    dist x y ≤ triangularBoundarySum D x y :=
  (le_triangularBoundarySum_iff hne).mpr fun z _ ↦ dist_triangle x z y

/-- On the diagonal, `triangularBoundarySum D x x = 2 * Metric.infDist x (frontier D)`. -/
theorem triangularBoundarySum_self (D : Set α) (x : α) :
    triangularBoundarySum D x x = 2 * Metric.infDist x (frontier D) := by
  by_cases hne : (frontier D).Nonempty
  · have : Nonempty (frontier D) := hne.to_subtype
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2), Metric.infDist_eq_iInf]
      refine le_ciInf fun z ↦ ?_
      rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
      calc triangularBoundarySum D x x ≤ dist x z.val + dist z.val x :=
            triangularBoundarySum_le_dist_add z.property x x
        _ = 2 * dist x z.val := by rw [dist_comm z.val x, two_mul]
    · rw [le_triangularBoundarySum_iff hne]
      intro z hz
      rw [dist_comm z x, ← two_mul]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hz) (by norm_num)
  · have hmt : frontier D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [triangularBoundarySum_empty hne, hmt, Metric.infDist_empty, mul_zero]

/-- Positivity of `triangularBoundarySum D x y` when `D` is open, `frontier D` is nonempty, and
`x ∈ D`. -/
theorem triangularBoundarySum_pos_of_mem_isOpen {D : Set α} (hD : IsOpen D)
    (hne : (frontier D).Nonempty) {x : α} (hx : x ∈ D) (y : α) :
    0 < triangularBoundarySum D x y := by
  have hx_not : x ∉ frontier D := fun hmem ↦ by
    have : x ∈ interior D := hD.interior_eq.symm ▸ hx
    exact hmem.2 this
  have hpos : 0 < Metric.infDist x (frontier D) :=
    (isClosed_frontier.notMem_iff_infDist_pos hne).mp hx_not
  refine hpos.trans_le ((le_triangularBoundarySum_iff hne).mpr fun z hz ↦ ?_)
  exact le_add_of_le_of_nonneg (Metric.infDist_le_dist_of_mem hz) dist_nonneg

/-- Positivity of `triangularBoundarySum D x y` when `D` is open, `frontier D` is nonempty, and
`y ∈ D`. -/
theorem triangularBoundarySum_pos_of_mem_isOpen_right {D : Set α} (hD : IsOpen D)
    (hne : (frontier D).Nonempty) (x : α) {y : α} (hy : y ∈ D) :
    0 < triangularBoundarySum D x y := by
  rw [triangularBoundarySum_comm]
  exact triangularBoundarySum_pos_of_mem_isOpen hD hne hy x

/-- `1`-Lipschitz estimate for `triangularBoundarySum D` in each coordinate when `frontier D` is
nonempty. -/
theorem abs_triangularBoundarySum_sub_le {D : Set α} (hne : (frontier D).Nonempty)
    (x y x' y' : α) :
    |triangularBoundarySum D x y - triangularBoundarySum D x' y'| ≤ dist x x' + dist y y' := by
  have hle : ∀ a b c d : α,
      triangularBoundarySum D a b - triangularBoundarySum D c d ≤ dist a c + dist b d := by
    intro a b c d
    have hlow : triangularBoundarySum D a b - (dist a c + dist b d) ≤
        triangularBoundarySum D c d := by
      refine (le_triangularBoundarySum_iff hne).mpr fun z hz ↦ ?_
      have htri := add_le_add (dist_triangle a c z) (dist_triangle z d b)
      have hsub := triangularBoundarySum_le_dist_add hz a b
      rw [dist_comm d b] at htri
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith [hle x' y' x y, dist_comm x' x, dist_comm y' y], hle x y x' y'⟩

/-- Continuity of `triangularBoundarySum D` on `α × α` when `frontier D` is nonempty. -/
theorem continuous_triangularBoundarySum {D : Set α} (hne : (frontier D).Nonempty) :
    Continuous (fun p : α × α ↦ triangularBoundarySum D p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  rw [Real.dist_eq]
  exact (abs_triangularBoundarySum_sub_le hne q.1 q.2 p.1 p.2).trans_lt (by linarith [hq.1, hq.2])

/-- The **triangular ratio metric** `s_D(x, y) = dist x y / triangularBoundarySum D x y` on `α`
with respect to `D ⊆ α` (taking value `0` when `x = y` or `frontier D = ∅`). -/
noncomputable def triangularRatioDist (D : Set α) (x y : α) : ℝ :=
  dist x y / triangularBoundarySum D x y

/-- Definitional formula for `Metric.triangularRatioDist`. -/
theorem triangularRatioDist_def (D : Set α) (x y : α) :
    triangularRatioDist D x y = dist x y / triangularBoundarySum D x y :=
  rfl

/-- On the diagonal, the triangular ratio metric vanishes. -/
@[simp]
theorem triangularRatioDist_self (D : Set α) (x : α) :
    triangularRatioDist D x x = 0 := by
  simp [triangularRatioDist_def]

/-- Symmetry of the triangular ratio metric. -/
theorem triangularRatioDist_comm (D : Set α) (x y : α) :
    triangularRatioDist D x y = triangularRatioDist D y x := by
  rw [triangularRatioDist_def, triangularRatioDist_def, dist_comm, triangularBoundarySum_comm]

/-- Nonnegativity of the triangular ratio metric. -/
theorem triangularRatioDist_nonneg (D : Set α) (x y : α) :
    0 ≤ triangularRatioDist D x y :=
  div_nonneg dist_nonneg (triangularBoundarySum_nonneg D x y)

/-- The triangular ratio metric never exceeds `1`. -/
theorem triangularRatioDist_le_one (D : Set α) (x y : α) :
    triangularRatioDist D x y ≤ 1 := by
  rw [triangularRatioDist_def]
  by_cases hne : (frontier D).Nonempty
  · rcases eq_or_lt_of_le (triangularBoundarySum_nonneg D x y) with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr (dist_le_triangularBoundarySum hne x y)
  · rw [triangularBoundarySum_empty hne, div_zero]; exact zero_le_one

/-- Expressing `triangularRatioDist D x y` as a supremum over `frontier D`. -/
theorem triangularRatioDist_eq_iSup {D : Set α} (hne : (frontier D).Nonempty) {x y : α}
    (hpos : 0 < triangularBoundarySum D x y) :
    triangularRatioDist D x y = ⨆ z : frontier D, dist x y / (dist x z.val + dist z.val y) := by
  have : Nonempty (frontier D) := hne.to_subtype
  have hbdd : BddAbove (Set.range fun z : frontier D ↦ dist x y / (dist x z.val +
      dist z.val y)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hzpos : 0 < dist x z.val + dist z.val y :=
      hpos.trans_le (triangularBoundarySum_le_dist_add z.property x y)
    exact (div_le_one hzpos).mpr (dist_triangle x z.val y)
  refine le_antisymm ?_ (ciSup_le fun z ↦ ?_)
  · rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hdpos
    · have h0' : dist x y = 0 := h0.symm
      obtain ⟨z⟩ := ‹Nonempty (frontier D)›
      have hlhs : dist x y / (dist x z.val + dist z.val y) = 0 := by rw [h0', zero_div]
      calc triangularRatioDist D x y
          = dist x y / triangularBoundarySum D x y := triangularRatioDist_def D x y
        _ = 0 := by rw [h0', zero_div]
        _ ≤ ⨆ z : frontier D, dist x y / (dist x z.val + dist z.val y) :=
            hlhs.symm.trans_le (le_ciSup hbdd z)
    · set R := ⨆ z : frontier D, dist x y / (dist x z.val + dist z.val y)
      have hRpos : 0 < R := by
        obtain ⟨z⟩ := ‹Nonempty (frontier D)›
        have hzpos : 0 < dist x z.val + dist z.val y :=
          hpos.trans_le (triangularBoundarySum_le_dist_add z.property x y)
        exact (div_pos hdpos hzpos).trans_le (le_ciSup hbdd z)
      rw [triangularRatioDist_def, div_le_iff₀ hpos, ← div_le_iff₀' hRpos]
      refine (le_triangularBoundarySum_iff hne).mpr fun z hz ↦ ?_
      have hzpos : 0 < dist x z + dist z y :=
        hpos.trans_le (triangularBoundarySum_le_dist_add hz x y)
      have hle : dist x y / (dist x z + dist z y) ≤ R := le_ciSup hbdd ⟨z, hz⟩
      rwa [div_le_iff₀ hzpos, ← div_le_iff₀' hRpos] at hle
  · rw [triangularRatioDist_def]
    exact div_le_div_of_nonneg_left dist_nonneg hpos
        (triangularBoundarySum_le_dist_add z.property x y)

/-- Continuity of `triangularRatioDist D` on `{p : α × α | p.1 ∈ D ∨ p.2 ∈ D}` when `D` is open
and `frontier D` is nonempty. -/
theorem continuousOn_triangularRatioDist {D : Set α} (hD : IsOpen D)
    (hne : (frontier D).Nonempty) :
    ContinuousOn (fun p : α × α ↦ triangularRatioDist D p.1 p.2)
      {p : α × α | p.1 ∈ D ∨ p.2 ∈ D} := by
  refine ContinuousOn.div continuous_dist.continuousOn
    (continuous_triangularBoundarySum hne).continuousOn fun p hp ↦ ?_
  rcases hp with hp1 | hp2
  · exact (triangularBoundarySum_pos_of_mem_isOpen hD hne hp1 p.2).ne'
  · exact (triangularBoundarySum_pos_of_mem_isOpen_right hD hne p.1 hp2).ne'

end PseudoMetricSpace

section MetricSpace

variable {α : Type*} [MetricSpace α]

/-- Definiteness of `triangularRatioDist D` on an open set `D` with nonempty frontier. -/
theorem triangularRatioDist_eq_zero_iff {D : Set α} (hD : IsOpen D)
    (hne : (frontier D).Nonempty) {x y : α} (hx : x ∈ D) :
    triangularRatioDist D x y = 0 ↔ x = y := by
  have hpos := triangularBoundarySum_pos_of_mem_isOpen hD hne hx y
  rw [triangularRatioDist_def, div_eq_zero_iff, dist_eq_zero]
  exact ⟨fun h ↦ h.elim id fun h0 ↦ absurd h0 hpos.ne', fun h ↦ Or.inl h⟩

end MetricSpace

/-! ### Similarity Invariance and Domain Monotonicity in Normed Spaces -/

section HomeoScale

private lemma triangularBoundarySum_image_homeo_scale {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (D : Set α) (h : α ≃ₜ β) (r : ℝ) (hr : 0 ≤ r) (x y : α)
    (hscale : ∀ z : α, dist (h x) (h z) + dist (h z) (h y) = (dist x z + dist z y) * r) :
    triangularBoundarySum (h '' D) (h x) (h y) = r * triangularBoundarySum D x y := by
  have hfr : frontier (h '' D) = h '' frontier D := (h.image_frontier D).symm
  rw [triangularBoundarySum_def, triangularBoundarySum_def, hfr, mul_comm,
    Real.iInf_mul_of_nonneg hr]
  let e : frontier D ≃ h '' frontier D := Equiv.Set.image h (frontier D) h.injective
  refine (Equiv.iInf_congr e fun z ↦ ?_).symm
  change dist (h x) (h z.val) + dist (h z.val) (h y) = (dist x z.val + dist z.val y) * r
  exact hscale z.val

end HomeoScale

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Translation invariance of `Metric.triangularBoundarySum`. -/
theorem triangularBoundarySum_image_vadd (D : Set E) (v x y : E) :
    triangularBoundarySum ((· + v) '' D) (x + v) (y + v) = triangularBoundarySum D x y := by
  let h : E ≃ₜ E :=
    { toFun := (· + v)
      invFun := (· - v)
      left_inv := fun z ↦ add_sub_cancel_right z v
      right_inv := fun z ↦ sub_add_cancel z v
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.sub continuous_const }
  have hres := triangularBoundarySum_image_homeo_scale D h 1 zero_le_one x y fun z ↦ by
    change dist (x + v) (z + v) + dist (z + v) (y + v) = (dist x z + dist z y) * 1
    rw [dist_add_right, dist_add_right, mul_one]
  rw [one_mul] at hres
  exact hres

/-- Translation invariance of `Metric.triangularRatioDist`. -/
theorem triangularRatioDist_image_vadd (D : Set E) (v x y : E) :
    triangularRatioDist ((· + v) '' D) (x + v) (y + v) = triangularRatioDist D x y := by
  rw [triangularRatioDist_def, triangularRatioDist_def, triangularBoundarySum_image_vadd,
    dist_add_right]

end NormedAddCommGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling behavior of `Metric.triangularBoundarySum` under `c • ·` (`c ≠ 0`). -/
theorem triangularBoundarySum_image_smul (D : Set E) {c : ℝ} (hc : c ≠ 0) (x y : E) :
    triangularBoundarySum ((c • ·) '' D) (c • x) (c • y) =
      |c| * triangularBoundarySum D x y := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero c hc
  exact triangularBoundarySum_image_homeo_scale D h |c| (abs_nonneg c) x y fun z ↦ by
    change dist (c • x) (c • z) + dist (c • z) (c • y) = (dist x z + dist z y) * |c|
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    ring

/-- Scaling invariance of `Metric.triangularRatioDist` under `c • ·` (`c ≠ 0`). -/
theorem triangularRatioDist_image_smul (D : Set E) {c : ℝ} (hc : c ≠ 0) (x y : E) :
    triangularRatioDist ((c • ·) '' D) (c • x) (c • y) = triangularRatioDist D x y := by
  rw [triangularRatioDist_def, triangularRatioDist_def, triangularBoundarySum_image_smul D hc,
    dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_div_mul_left _ _ (abs_pos.mpr hc).ne'

/-- On any line segment `[x, z]` from `x ∈ D` to `z ∉ D` for an open set `D` in a real normed
space, there exists a frontier point `w ∈ frontier D` satisfying
`dist x w + dist w z = dist x z`. -/
theorem exists_mem_frontier_dist_add_eq {D : Set E} (hD : IsOpen D) {x z : E}
    (hx : x ∈ D) (hz : z ∉ D) :
    ∃ w ∈ frontier D, dist x w + dist w z = dist x z := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • z
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ D}
  have hT_ne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hz⟩
  have hT_closed : IsClosed T := isClosed_Icc.inter (hD.isClosed_compl.preimage hγ_cont)
  have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf T
  have ht₀_mem : t₀ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 (fun h0 ↦ ?_)
    have hmem : γ t₀ ∈ D := by simpa [γ, ← h0] using hx
    exact ht₀_mem.2 hmem
  have hseq_mem : ∀ n : ℕ, γ (t₀ - t₀ / ((n : ℝ) + 2)) ∈ D := by
    intro n
    have hlt : t₀ - t₀ / ((n : ℝ) + 2) < t₀ := sub_lt_self t₀ (by positivity)
    have hge : 0 ≤ t₀ - t₀ / ((n : ℝ) + 2) := by
      have : t₀ / ((n : ℝ) + 2) ≤ t₀ := div_le_self ht₀_pos.le (by linarith)
      linarith
    have hle1 : t₀ - t₀ / ((n : ℝ) + 2) ≤ 1 := (hlt.le).trans ht₀_mem.1.2
    by_contra hnot
    exact absurd (csInf_le hT_bdd ⟨⟨hge, hle1⟩, hnot⟩) (not_le.mpr hlt)
  have htend : Tendsto (fun n : ℕ ↦ γ (t₀ - t₀ / ((n : ℝ) + 2))) atTop (𝓝 (γ t₀)) := by
    refine hγ_cont.continuousAt.tendsto.comp ?_
    have h0 : Tendsto (fun n : ℕ ↦ t₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hcl : γ t₀ ∈ closure D := mem_closure_of_tendsto htend (Eventually.of_forall hseq_mem)
  have hfr : γ t₀ ∈ frontier D := ⟨hcl, by rw [hD.interior_eq]; exact ht₀_mem.2⟩
  refine ⟨γ t₀, hfr, ?_⟩
  have h1 : γ t₀ - x = t₀ • (z - x) := by
    simp only [γ]
    module
  have h2 : γ t₀ - z = -(1 - t₀) • (z - x) := by
    simp only [γ]
    module
  rw [dist_comm x (γ t₀), dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
    Real.norm_of_nonneg ht₀_mem.1.1, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr ht₀_mem.1.2), ← add_mul, add_sub_cancel, one_mul, norm_sub_rev]

/-- Domain monotonicity for `Metric.triangularBoundarySum`: if `D ⊆ H` are open sets in a real
normed space with `(frontier H).Nonempty` and `x ∈ D`, then
`triangularBoundarySum D x y ≤ triangularBoundarySum H x y` (and `(frontier D).Nonempty`). -/
theorem triangularBoundarySum_le_of_subset {D H : Set E} (hD : IsOpen D) (hH : IsOpen H)
    (hsub : D ⊆ H) (hne : (frontier H).Nonempty) {x : E} (hx : x ∈ D) (y : E) :
    triangularBoundarySum D x y ≤ triangularBoundarySum H x y ∧ (frontier D).Nonempty := by
  have ⟨z₀, hz₀⟩ := hne
  have hz₀_not : z₀ ∉ D := fun hzD ↦ hz₀.2 (hH.interior_eq.symm ▸ hsub hzD)
  obtain ⟨w₀, hw₀, _⟩ := exists_mem_frontier_dist_add_eq hD hx hz₀_not
  have hneD : (frontier D).Nonempty := ⟨w₀, hw₀⟩
  refine ⟨(le_triangularBoundarySum_iff hne).mpr fun z hz ↦ ?_, hneD⟩
  have hz_not : z ∉ D := fun hzD ↦ hz.2 (hH.interior_eq.symm ▸ hsub hzD)
  obtain ⟨w, hw, hseg⟩ := exists_mem_frontier_dist_add_eq hD hx hz_not
  calc triangularBoundarySum D x y ≤ dist x w + dist w y :=
        triangularBoundarySum_le_dist_add hw x y
    _ ≤ dist x w + (dist w z + dist z y) := add_le_add le_rfl (dist_triangle w z y)
    _ = dist x z + dist z y := by linarith

/-- **Domain monotonicity of the triangular ratio metric**: if `D ⊆ H` are open sets in a real
normed space with `(frontier H).Nonempty` and `x ∈ D`, then
`triangularRatioDist H x y ≤ triangularRatioDist D x y`. -/
theorem triangularRatioDist_le_of_subset {D H : Set E} (hD : IsOpen D) (hH : IsOpen H)
    (hsub : D ⊆ H) (hne : (frontier H).Nonempty) {x : E} (hx : x ∈ D) (y : E) :
    triangularRatioDist H x y ≤ triangularRatioDist D x y := by
  obtain ⟨hle, hneD⟩ := triangularBoundarySum_le_of_subset hD hH hsub hne hx y
  have hposD : 0 < triangularBoundarySum D x y :=
    triangularBoundarySum_pos_of_mem_isOpen hD hneD hx y
  rw [triangularRatioDist_def, triangularRatioDist_def]
  exact div_le_div_of_nonneg_left dist_nonneg hposD hle

end NormedSpace

end Metric

/-! ### Complex Similarity Invariance and Exact Half-Plane Formulas -/

namespace Complex

/-- Complex affine scaling of `Metric.triangularBoundarySum` under `w ↦ a * w + b` (`a ≠ 0`). -/
theorem triangularBoundarySum_affine (D : Set ℂ) {a : ℂ} (ha : a ≠ 0) (b x y : ℂ) :
    Metric.triangularBoundarySum ((fun w ↦ a * w + b) '' D) (a * x + b) (a * y + b) =
      ‖a‖ * Metric.triangularBoundarySum D x y := by
  let h : ℂ ≃ₜ ℂ :=
    { toFun := fun w ↦ a * w + b
      invFun := fun w ↦ (w - b) / a
      left_inv := fun w ↦ by simp [ha]
      right_inv := fun w ↦ by dsimp only; rw [mul_div_cancel₀ _ ha, sub_add_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact Metric.triangularBoundarySum_image_homeo_scale D h ‖a‖ (norm_nonneg a) x y fun z ↦ by
    change dist (a * x + b) (a * z + b) + dist (a * z + b) (a * y + b) =
      (dist x z + dist z y) * ‖a‖
    simp only [dist_eq_norm]
    rw [show a * x + b - (a * z + b) = a * (x - z) by ring,
      show a * z + b - (a * y + b) = a * (z - y) by ring, norm_mul, norm_mul]
    ring

/-- Complex affine similarity invariance of `Metric.triangularRatioDist` under `w ↦ a * w + b`
(`a ≠ 0`). -/
theorem triangularRatioDist_affine (D : Set ℂ) {a : ℂ} (ha : a ≠ 0) (b x y : ℂ) :
    Metric.triangularRatioDist ((fun w ↦ a * w + b) '' D) (a * x + b) (a * y + b) =
      Metric.triangularRatioDist D x y := by
  rw [Metric.triangularRatioDist_def, Metric.triangularRatioDist_def,
    triangularBoundarySum_affine D ha, dist_eq_norm, dist_eq_norm,
    show a * x + b - (a * y + b) = a * (x - y) by ring, norm_mul]
  exact mul_div_mul_left _ _ (norm_pos_iff.mpr ha).ne'

/-- Complex conjugation invariance of `Metric.triangularBoundarySum`. -/
theorem triangularBoundarySum_conj (D : Set ℂ) (x y : ℂ) :
    Metric.triangularBoundarySum (starRingEnd ℂ '' D) (conj x) (conj y) =
      Metric.triangularBoundarySum D x y := by
  let h : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have hres := Metric.triangularBoundarySum_image_homeo_scale D h 1 zero_le_one x y fun z ↦ by
    change dist (conj x) (conj z) + dist (conj z) (conj y) = (dist x z + dist z y) * 1
    simp only [dist_eq_norm, ← map_sub, norm_conj, mul_one]
  rw [one_mul] at hres
  exact hres

/-- Complex conjugation invariance of `Metric.triangularRatioDist`. -/
theorem triangularRatioDist_conj (D : Set ℂ) (x y : ℂ) :
    Metric.triangularRatioDist (starRingEnd ℂ '' D) (conj x) (conj y) =
      Metric.triangularRatioDist D x y := by
  rw [Metric.triangularRatioDist_def, Metric.triangularRatioDist_def, triangularBoundarySum_conj,
    dist_eq_norm, dist_eq_norm, ← map_sub, norm_conj]

/-- The topological frontier of the open upper half-plane `UpperHalfPlane.upperHalfPlaneSet` is
the real axis `{z : ℂ | z.im = 0}`. -/
theorem frontier_upperHalfPlaneSet :
    frontier UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | z.im = 0} := by
  have hopen : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hcl : closure UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | 0 ≤ z.im} := by
    refine subset_antisymm ?_ ?_
    · exact closure_minimal (fun z (hz : 0 < z.im) ↦ hz.le)
        (isClosed_le continuous_const Complex.continuous_im)
    · intro z hz
      have hseq : ∀ n : ℕ, z + Complex.I / ((n : ℂ) + 1) ∈ UpperHalfPlane.upperHalfPlaneSet :=
        fun n ↦ by
          change 0 < (z + Complex.I / ((n : ℂ) + 1)).im
          have him : (Complex.I / ((n : ℂ) + 1)).im = 1 / ((n : ℝ) + 1) := by
            have hn : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
            rw [hn, div_ofReal_im, I_im]
          rw [add_im, him]
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith [show 0 ≤ z.im from hz]
      have htend : Tendsto (fun n : ℕ ↦ z + Complex.I / ((n : ℂ) + 1)) atTop (𝓝 z) := by
        have h0 :
            Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul
            tendsto_const_nhds
        have heq : (fun n : ℕ ↦ z + Complex.I / ((n : ℂ) + 1)) =
            fun n : ℕ ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
          ext n
          have hn : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [hn, ofReal_div, ofReal_one, one_div, mul_comm, div_eq_mul_inv]
        rw [heq]
        simpa using tendsto_const_nhds.add h0
      exact mem_closure_of_tendsto htend (Eventually.of_forall hseq)
  rw [frontier, hopen.interior_eq, hcl]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, UpperHalfPlane.upperHalfPlaneSet]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1, fun h ↦ ⟨h.ge, not_lt.mpr h.le⟩⟩

/-- Exact formula for `Metric.triangularBoundarySum` on the upper half-plane
`UpperHalfPlane.upperHalfPlaneSet`: for `0 ≤ x.im` and `0 ≤ y.im`,
`triangularBoundarySum UpperHalfPlane.upperHalfPlaneSet x y = ‖x - conj y‖`. -/
theorem triangularBoundarySum_upperHalfPlaneSet {x y : ℂ} (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) :
    Metric.triangularBoundarySum UpperHalfPlane.upperHalfPlaneSet x y = ‖x - conj y‖ := by
  have hne : (frontier UpperHalfPlane.upperHalfPlaneSet).Nonempty :=
    ⟨0, by rw [frontier_upperHalfPlaneSet]; simp⟩
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
    · have hx0 : x.im = 0 := by linarith
      have hy0 : y.im = 0 := by linarith
      have hx_fr : x ∈ frontier UpperHalfPlane.upperHalfPlaneSet := by
        rw [frontier_upperHalfPlaneSet]; exact hx0
      have hyc : conj y = y := Complex.ext rfl (by simp [hy0])
      calc Metric.triangularBoundarySum UpperHalfPlane.upperHalfPlaneSet x y
          ≤ dist x x + dist x y := Metric.triangularBoundarySum_le_dist_add hx_fr x y
        _ = ‖x - conj y‖ := by rw [dist_self, zero_add, dist_eq_norm, hyc]
    · set t : ℝ := x.im / (x.im + y.im)
      have ht0 : 0 ≤ t := div_nonneg hx hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      set z : ℂ := (1 - t) • x + t • conj y
      have hz_im : z.im = 0 := by
        simp only [z, add_im, real_smul, ofReal_re, ofReal_im, mul_im, zero_mul, add_zero, conj_im]
        dsimp only [t]
        field_simp [hpos.ne']
        ring
      have hz_fr : z ∈ frontier UpperHalfPlane.upperHalfPlaneSet := by
        rw [frontier_upperHalfPlaneSet]; exact hz_im
      have hzc : conj z = z := Complex.ext rfl (by simp [hz_im])
      have h1 : x - z = t • (x - conj y) := by simp only [z]; module
      have h2 : z - conj y = (1 - t) • (x - conj y) := by simp only [z]; module
      have hdz : dist z y = ‖z - conj y‖ := by
        rw [dist_eq_norm, ← norm_conj (z - y), map_sub, hzc]
      calc Metric.triangularBoundarySum UpperHalfPlane.upperHalfPlaneSet x y
          ≤ dist x z + dist z y := Metric.triangularBoundarySum_le_dist_add hz_fr x y
        _ = ‖x - z‖ + ‖z - conj y‖ := by rw [dist_eq_norm, hdz]
        _ = (t + (1 - t)) * ‖x - conj y‖ := by
            rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
              Real.norm_of_nonneg (sub_nonneg.mpr ht1), add_mul]
        _ = ‖x - conj y‖ := by ring
  · refine (Metric.le_triangularBoundarySum_iff hne).mpr fun z hz ↦ ?_
    rw [frontier_upperHalfPlaneSet] at hz
    have hzc : conj z = z := Complex.ext rfl (by simp [show z.im = 0 from hz])
    have hdz : dist z y = dist z (conj y) := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_conj (z - y), map_sub, hzc]
    rw [hdz, ← dist_eq_norm x (conj y)]
    exact dist_triangle x z (conj y)

/-- Exact formula for `Metric.triangularRatioDist` on `UpperHalfPlane.upperHalfPlaneSet`: for
`0 ≤ x.im` and `0 ≤ y.im`,
`triangularRatioDist UpperHalfPlane.upperHalfPlaneSet x y = ‖x - y‖ / ‖x - conj y‖`. -/
theorem triangularRatioDist_upperHalfPlaneSet {x y : ℂ} (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) :
    Metric.triangularRatioDist UpperHalfPlane.upperHalfPlaneSet x y = ‖x - y‖ / ‖x - conj y‖ := by
  rw [Metric.triangularRatioDist_def, triangularBoundarySum_upperHalfPlaneSet hx hy, dist_eq_norm]

private lemma convex_upperHalfPlaneSet : Convex ℝ UpperHalfPlane.upperHalfPlaneSet :=
  convex_halfSpace_gt ⟨fun _ _ ↦ add_im _ _, fun _ _ ↦ by simp⟩ 0

private lemma isHyperbolicOpen_upperHalfPlaneSet :
    IsHyperbolicOpen UpperHalfPlane.upperHalfPlaneSet := by
  have hU_open : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  let φ : ℂ → ℂ := fun z ↦ -I * z
  let ψ : ℂ → ℂ := fun w ↦ I * w
  have hφ_maps : MapsTo φ UpperHalfPlane.upperHalfPlaneSet {z : ℂ | (0 : ℝ) < z.re} :=
    fun z hz ↦ by simpa [φ] using show 0 < z.im from hz
  have hψ_maps : MapsTo ψ {z : ℂ | (0 : ℝ) < z.re} UpperHalfPlane.upperHalfPlaneSet :=
    fun w hw ↦ by simpa [ψ] using show 0 < w.re from hw
  obtain ⟨-, -, p, hpmaps, hpdiff, hpcov⟩ := isHyperbolicDomain_rightHalfPlane 0
  have hmaps : MapsTo (ψ ∘ p) (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet :=
    hψ_maps.comp hpmaps
  have hdiff : DifferentiableOn ℂ (ψ ∘ p) (ball (0 : ℂ) 1) :=
    fun w hw ↦ ((differentiableAt_id.const_mul I).differentiableWithinAt.comp w
      (hpdiff w hw) (mapsTo_univ _ _))
  let e : {z : ℂ | (0 : ℝ) < z.re} ≃ₜ UpperHalfPlane.upperHalfPlaneSet :=
    { toFun := fun z ↦ ⟨ψ z.val, hψ_maps z.property⟩
      invFun := fun z ↦ ⟨φ z.val, hφ_maps z.property⟩
      left_inv := fun z ↦ Subtype.ext (by simp [φ, ψ, ← mul_assoc])
      right_inv := fun z ↦ Subtype.ext (by simp [φ, ψ, ← mul_assoc])
      continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _ }
  have hcov : IsCoveringMap (hmaps.restrict (ψ ∘ p) (ball (0 : ℂ) 1)
      UpperHalfPlane.upperHalfPlaneSet) := by
    have : hmaps.restrict (ψ ∘ p) (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet =
        e ∘ hpmaps.restrict p (ball (0 : ℂ) 1) {z : ℂ | (0 : ℝ) < z.re} := rfl
    rw [this]
    exact hpcov.homeomorph_comp e
  have hU_hyp : IsHyperbolicDomain UpperHalfPlane.upperHalfPlaneSet :=
    ⟨hU_open, convex_upperHalfPlaneSet.isConnected ⟨I, by simp⟩, ψ ∘ p, hmaps, hdiff, hcov⟩
  exact hU_hyp.isHyperbolicOpen

/-- Exact formula for `Complex.domainHyperbolicDist` on the open upper half-plane
`UpperHalfPlane.upperHalfPlaneSet` via the Cayley transform `z ↦ (z - I) / (z + I)`. -/
theorem domainHyperbolicDist_upperHalfPlaneSet {x y : ℂ}
    (hx : x ∈ UpperHalfPlane.upperHalfPlaneSet) (hy : y ∈ UpperHalfPlane.upperHalfPlaneSet) :
    domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet x y =
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist ((x - I) / (x + I)) ((y - I) / (y + I))) := by
  let φ : ℂ → ℂ := fun z ↦ -I * z
  let ψ : ℂ → ℂ := fun w ↦ I * w
  have hφ_diff : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet := by
    intro _ _; exact (differentiableAt_id.const_mul (-I)).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ ψ {z : ℂ | (0 : ℝ) < z.re} := by
    intro _ _; exact (differentiableAt_id.const_mul I).differentiableWithinAt
  have hφ_maps : MapsTo φ UpperHalfPlane.upperHalfPlaneSet {z : ℂ | (0 : ℝ) < z.re} :=
    fun z hz ↦ by simpa [φ] using show 0 < z.im from hz
  have hψ_maps : MapsTo ψ {z : ℂ | (0 : ℝ) < z.re} UpperHalfPlane.upperHalfPlaneSet :=
    fun w hw ↦ by simpa [ψ] using show 0 < w.re from hw
  have hU_hyp := isHyperbolicOpen_upperHalfPlaneSet
  have hle₁ : domainHyperbolicDist {z : ℂ | (0 : ℝ) < z.re} (φ x) (φ y) ≤
      domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet x y :=
    domainHyperbolicDist_map_le hU_hyp (isHyperbolicDomain_rightHalfPlane 0).isHyperbolicOpen
      hφ_diff hφ_maps hx y
  have hle₂ : domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet x y ≤
      domainHyperbolicDist {z : ℂ | (0 : ℝ) < z.re} (φ x) (φ y) := by
    have hψφ_x : ψ (φ x) = x := by simp [φ, ψ, ← mul_assoc]
    have hψφ_y : ψ (φ y) = y := by simp [φ, ψ, ← mul_assoc]
    calc domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet x y
        = domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet (ψ (φ x)) (ψ (φ y)) := by
          rw [hψφ_x, hψφ_y]
      _ ≤ domainHyperbolicDist {z : ℂ | (0 : ℝ) < z.re} (φ x) (φ y) :=
          domainHyperbolicDist_map_le (isHyperbolicDomain_rightHalfPlane 0).isHyperbolicOpen hU_hyp
            hψ_diff hψ_maps (hφ_maps hx) (φ y)
  have heq_dist : domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet x y =
      domainHyperbolicDist {z : ℂ | (0 : ℝ) < z.re} (φ x) (φ y) := le_antisymm hle₂ hle₁
  rw [heq_dist, domainHyperbolicDist_rightHalfPlane (hφ_maps hx) (hφ_maps hy)]
  have hcx : (φ x - (0 : ℝ) - 1) / (φ x - (0 : ℝ) + 1) = (x - I) / (x + I) := by
    simp only [φ, ofReal_zero, sub_zero]
    have h1 : -I * x - 1 = -I * (x - I) := by
      calc -I * x - 1 = -I * x + I * I := by rw [I_mul_I]; ring
        _ = -I * (x - I) := by ring
    have h2 : -I * x + 1 = -I * (x + I) := by
      calc -I * x + 1 = -I * x - I * I := by rw [I_mul_I]; ring
        _ = -I * (x + I) := by ring
    rw [h1, h2, mul_div_mul_left _ _ (neg_ne_zero.mpr I_ne_zero)]
  have hcy : (φ y - (0 : ℝ) - 1) / (φ y - (0 : ℝ) + 1) = (y - I) / (y + I) := by
    simp only [φ, ofReal_zero, sub_zero]
    have h1 : -I * y - 1 = -I * (y - I) := by
      calc -I * y - 1 = -I * y + I * I := by rw [I_mul_I]; ring
        _ = -I * (y - I) := by ring
    have h2 : -I * y + 1 = -I * (y + I) := by
      calc -I * y + 1 = -I * y - I * I := by rw [I_mul_I]; ring
        _ = -I * (y + I) := by ring
    rw [h1, h2, mul_div_mul_left _ _ (neg_ne_zero.mpr I_ne_zero)]
  rw [hcx, hcy]

/-- **Equivalence on the upper half-plane**: for all `x, y ∈ UpperHalfPlane.upperHalfPlaneSet`,
`triangularRatioDist UpperHalfPlane.upperHalfPlaneSet x y` equals
`Real.tanh ((domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet x y).toReal / 2)`. -/
theorem triangularRatioDist_eq_tanh_domainHyperbolicDist_upperHalfPlaneSet {x y : ℂ}
    (hx : x ∈ UpperHalfPlane.upperHalfPlaneSet) (hy : y ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Metric.triangularRatioDist UpperHalfPlane.upperHalfPlaneSet x y =
      Real.tanh ((domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet x y).toReal / 2) := by
  have hx0 : 0 < x.im := hx
  have hy0 : 0 < y.im := hy
  rw [triangularRatioDist_upperHalfPlaneSet hx0.le hy0.le,
    domainHyperbolicDist_upperHalfPlaneSet hx hy]
  have hnn : 0 ≤ 2 * TauCeti.hyperbolicDist ((x - I) / (x + I)) ((y - I) / (y + I)) :=
    mul_nonneg (by norm_num) (TauCeti.hyperbolicDist_nonneg _ _)
  have hxB : ‖(x - I) / (x + I)‖ < 1 :=
    mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hx)
  have hyB : ‖(y - I) / (y + I)‖ < 1 :=
    mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hy)
  rw [ENNReal.toReal_ofReal hnn, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    TauCeti.tanh_hyperbolicDist hxB hyB, TauCeti.pseudoHyperbolicExpr_def]
  have hxI : x + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hx0.le
  have hyI : y + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hy0.le
  have hycI : conj y - I ≠ 0 := by
    intro h0
    have h1 : conj (y + I) = 0 := by
      calc conj (y + I) = conj y - I := by rw [map_add, conj_I, sub_eq_add_neg]
        _ = 0 := h0
    exact hyI ((map_eq_zero (starRingEnd ℂ)).mp h1)
  have hnum : (x - I) / (x + I) - (y - I) / (y + I) = 2 * I * (x - y) / ((x + I) * (y + I)) := by
    field_simp [hxI, hyI]; ring
  have hden : 1 - conj ((y - I) / (y + I)) * ((x - I) / (x + I)) =
      2 * I * (conj y - x) / ((conj y - I) * (x + I)) := by
    have hc : conj ((y - I) / (y + I)) = (conj y + I) / (conj y - I) := by
      simp [map_div₀, map_add, sub_eq_add_neg]
    rw [hc]
    field_simp [hxI, hycI]
    ring
  rw [hnum, hden, norm_div, norm_div, norm_div, norm_mul, norm_mul, norm_mul (2 * I) (conj y - x),
    norm_mul (conj y - I) (x + I), norm_mul (x + I) (y + I)]
  have hy_norm : ‖conj y - I‖ = ‖y + I‖ := by
    rw [← norm_conj (y + I), map_add, conj_I, sub_eq_add_neg]
  have hxy_norm : ‖conj y - x‖ = ‖x - conj y‖ := norm_sub_rev _ _
  have h2I : ‖(2 : ℂ) * I‖ ≠ 0 := by simp
  have hxI_n : ‖x + I‖ ≠ 0 := norm_ne_zero_iff.mpr hxI
  have hyI_n : ‖y + I‖ ≠ 0 := norm_ne_zero_iff.mpr hyI
  rw [hy_norm, hxy_norm, ← norm_mul (2 : ℂ) I]
  field_simp [h2I, hxI_n, hyI_n]

/-- **Equivalence on any open affine half-plane**: for any `a ≠ 0`, `b : ℂ`, and
`x, y ∈ (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet`, the triangular ratio metric
equals `Real.tanh ((domainHyperbolicDist H x y).toReal / 2)`. -/
theorem triangularRatioDist_eq_tanh_domainHyperbolicDist_affine_upperHalfPlane {a : ℂ}
    (ha : a ≠ 0) (b : ℂ) {x y : ℂ}
    (hx : x ∈ (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet)
    (hy : y ∈ (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet) :
    Metric.triangularRatioDist ((fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet) x y =
      Real.tanh ((domainHyperbolicDist ((fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet)
        x y).toReal / 2) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [triangularRatioDist_affine _ ha b u v,
    triangularRatioDist_eq_tanh_domainHyperbolicDist_upperHalfPlaneSet hu hv]
  congr 2
  let H := (fun w ↦ a * w + b) '' UpperHalfPlane.upperHalfPlaneSet
  have hU_open : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  let φ : ℂ → ℂ := fun w ↦ a * w + b
  let ψ : ℂ → ℂ := fun w ↦ (w - b) / a
  have hbij : BijOn φ UpperHalfPlane.upperHalfPlaneSet H :=
    ⟨mapsTo_image _ _, fun _ _ _ _ h ↦ mul_left_cancel₀ ha (add_right_cancel h), surjOn_image _ _⟩
  have hH_open : IsOpen H := by
    have heq : H = ψ ⁻¹' UpperHalfPlane.upperHalfPlaneSet := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa [ψ, ha] using hz
      · intro hw; exact ⟨ψ w, hw, by dsimp only [φ, ψ]; rw [mul_div_cancel₀ _ ha, sub_add_cancel]⟩
    rw [heq]
    exact hU_open.preimage (by fun_prop)
  have hU_hyp := isHyperbolicOpen_upperHalfPlaneSet
  have hH_hyp : IsHyperbolicOpen H := by
    have hinv_mem : ∀ z : H, ψ z.val ∈ UpperHalfPlane.upperHalfPlaneSet := fun z ↦ by
      rcases z.property with ⟨w, hw, hw'⟩; rw [← hw']; simpa [ψ, ha] using hw
    let h_homeo : UpperHalfPlane.upperHalfPlaneSet ≃ₜ H :=
      { toFun := fun z ↦ ⟨φ z.val, mem_image_of_mem φ z.property⟩
        invFun := fun z ↦ ⟨ψ z.val, hinv_mem z⟩
        left_inv := fun z ↦ Subtype.ext (by simp [φ, ψ, ha])
        right_inv := fun z ↦ Subtype.ext (by
          dsimp only [φ, ψ]; rw [mul_div_cancel₀ _ ha, sub_add_cancel])
        continuous_toFun := Continuous.subtype_mk
          (continuous_const.mul continuous_subtypeVal |>.add continuous_const)
          (fun z ↦ mem_image_of_mem φ z.property)
        continuous_invFun := Continuous.subtype_mk
          ((continuous_subtypeVal.sub continuous_const).div_const a) hinv_mem }
    obtain ⟨-, _, p, hpmaps, hpdiff, hpcov⟩ :=
      hU_hyp.isHyperbolicDomain_connectedComponentIn (x := I) (by simp)
    have hccU : connectedComponentIn UpperHalfPlane.upperHalfPlaneSet I =
        UpperHalfPlane.upperHalfPlaneSet :=
      convex_upperHalfPlaneSet.isPreconnected.connectedComponentIn (by simp)
    have hmaps' : MapsTo p (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet :=
      hccU ▸ hpmaps
    have hcov' : IsCoveringMap (hmaps'.restrict p (ball (0 : ℂ) 1)
        UpperHalfPlane.upperHalfPlaneSet) := by
      have heq : hmaps'.restrict p (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet =
          (Homeomorph.setCongr hccU) ∘
            hpmaps.restrict p (ball (0 : ℂ) 1)
              (connectedComponentIn UpperHalfPlane.upperHalfPlaneSet I) := by
        ext ⟨w, hw⟩; rfl
      rw [heq]
      exact hpcov.homeomorph_comp (Homeomorph.setCongr hccU)
    have hmapsH : MapsTo (φ ∘ p) (ball (0 : ℂ) 1) H := fun w hw ↦ mem_image_of_mem φ (hmaps' hw)
    have hdiffH : DifferentiableOn ℂ (φ ∘ p) (ball (0 : ℂ) 1) :=
      fun w hw ↦ ((differentiableAt_id.const_mul a).add_const b).differentiableWithinAt.comp w
        (hpdiff w hw) (mapsTo_univ _ _)
    have hcovH : IsCoveringMap (hmapsH.restrict (φ ∘ p) (ball (0 : ℂ) 1) H) := by
      have : hmapsH.restrict (φ ∘ p) (ball (0 : ℂ) 1) H =
          h_homeo ∘ hmaps'.restrict p (ball (0 : ℂ) 1) UpperHalfPlane.upperHalfPlaneSet := rfl
      rw [this]
      exact hcov'.homeomorph_comp h_homeo
    have hconnH : IsConnected H := by
      simpa [H, φ] using convex_upperHalfPlaneSet.isConnected ⟨I, by simp⟩ |>.image φ
        (by fun_prop : Continuous φ).continuousOn
    have hH_dom : IsHyperbolicDomain H := ⟨hH_open, hconnH, φ ∘ p, hmapsH, hdiffH, hcovH⟩
    exact hH_dom.isHyperbolicOpen
  have hle₁ : domainHyperbolicDist H (φ u) (φ v) ≤
      domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet u v :=
    domainHyperbolicDist_map_le hU_hyp hH_hyp
      (fun _ _ ↦ ((differentiableAt_id.const_mul a).add_const b).differentiableWithinAt)
      hbij.mapsTo hu v
  have hle₂ : domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet u v ≤
      domainHyperbolicDist H (φ u) (φ v) := by
    have hψu : ψ (φ u) = u := by simp [φ, ψ, ha]
    have hψv : ψ (φ v) = v := by simp [φ, ψ, ha]
    calc domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet u v
        = domainHyperbolicDist UpperHalfPlane.upperHalfPlaneSet (ψ (φ u)) (ψ (φ v)) := by
          rw [hψu, hψv]
      _ ≤ domainHyperbolicDist H (φ u) (φ v) :=
          domainHyperbolicDist_map_le hH_hyp hU_hyp
            (fun _ _ ↦ ((differentiableAt_id.sub_const b).div_const a).differentiableWithinAt)
            (fun _ ⟨z, hz, hzw⟩ ↦ by subst hzw; simpa [ψ, ha] using hz) (hbij.mapsTo hu) (φ v)
  rw [le_antisymm hle₁ hle₂]

/-! ### Positive and Negative Witnesses -/

/-- Positive witness in the upper half-plane: `s_ℍ(i, 2i) = 1 / 3`. -/
theorem triangularRatioDist_upperHalfPlaneSet_I_two_I :
    Metric.triangularRatioDist UpperHalfPlane.upperHalfPlaneSet I (2 * I) = 1 / 3 := by
  rw [triangularRatioDist_upperHalfPlaneSet (by simp) (by simp)]
  have hnum : ‖I - 2 * I‖ = 1 := by
    rw [show I - 2 * I = -I by ring, norm_neg, norm_I]
  have hden : ‖I - conj (2 * I)‖ = 3 := by
    rw [map_mul, conj_ofNat, conj_I, show I - 2 * -I = (3 : ℂ) * I by ring, norm_mul,
      Complex.norm_ofNat, norm_I, mul_one]
  rw [hnum, hden]

/-- Positive witness in the unit disk: `s_𝔻(-1/2, 1/2) = 1 / 2`. -/
theorem triangularRatioDist_ball_zero_one_neg_half_half :
    Metric.triangularRatioDist (Metric.ball (0 : ℂ) 1) (-(1 / 2)) (1 / 2) = 1 / 2 := by
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
  have hne : (frontier (Metric.ball (0 : ℂ) 1)).Nonempty := by
    rw [hfr]; exact ⟨1, by simp⟩
  have hsum : Metric.triangularBoundarySum (Metric.ball (0 : ℂ) 1) (-(1 / 2)) (1 / 2) = 2 := by
    refine le_antisymm ?_ ?_
    · have h1 : (1 : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1) := by rw [hfr]; simp
      calc Metric.triangularBoundarySum (Metric.ball (0 : ℂ) 1) (-(1 / 2)) (1 / 2)
          ≤ dist (-(1 / 2) : ℂ) 1 + dist (1 : ℂ) (1 / 2) :=
            Metric.triangularBoundarySum_le_dist_add h1 _ _
        _ = 2 := by
            rw [dist_eq_norm, dist_eq_norm, show -(1 / 2 : ℂ) - 1 = -((3 / 2 : ℝ) : ℂ) by norm_num,
              show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_neg, norm_real, norm_real,
              Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
            norm_num
    · refine (Metric.le_triangularBoundarySum_iff hne).mpr fun z hz ↦ ?_
      rw [hfr, mem_sphere_zero_iff_norm] at hz
      calc (2 : ℝ) = ‖2 * z‖ := by rw [norm_mul, hz, mul_one]; norm_num
        _ = ‖(z + 1 / 2) + (z - 1 / 2)‖ := by congr 1; ring
        _ ≤ ‖z + 1 / 2‖ + ‖z - 1 / 2‖ := norm_add_le _ _
        _ = dist (-(1 / 2) : ℂ) z + dist z (1 / 2) := by
            rw [dist_eq_norm, dist_eq_norm, ← norm_neg (-(1 / 2 : ℂ) - z),
              show -(-(1 / 2 : ℂ) - z) = z + 1 / 2 by ring]
  rw [Metric.triangularRatioDist_def, hsum, dist_eq_norm,
    show -(1 / 2 : ℂ) - 1 / 2 = -1 by ring, norm_neg, norm_one]

/-- Negative/non-convex witness: removing the origin from the unit disk makes
`s_{𝔻 \ {0}}(-1/2, 1/2) = 1`, showing that strict inequality `s_D(x, y) < 1` for `x, y ∈ D`
can fail when `D` is non-convex. -/
theorem triangularRatioDist_punctured_ball_neg_half_half :
    Metric.triangularRatioDist (Metric.ball (0 : ℂ) 1 \ {0}) (-(1 / 2)) (1 / 2) = 1 := by
  have h0_fr : (0 : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1 \ {0}) := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) (1 / 2)
      refine ⟨(δ : ℂ), ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ δ)]
        exact (min_le_right _ _).trans_lt (by norm_num)
      · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
        exact (lt_min (half_pos hε) (by norm_num)).ne'
      · simp only [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ δ)]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · intro hmem
      exact (interior_subset hmem).2 rfl
  have hne : (frontier (Metric.ball (0 : ℂ) 1 \ {0})).Nonempty := ⟨0, h0_fr⟩
  have hsum :
      Metric.triangularBoundarySum (Metric.ball (0 : ℂ) 1 \ {0}) (-(1 / 2)) (1 / 2) = 1 := by
    refine le_antisymm ?_ ?_
    · calc Metric.triangularBoundarySum (Metric.ball (0 : ℂ) 1 \ {0}) (-(1 / 2)) (1 / 2)
          ≤ dist (-(1 / 2) : ℂ) 0 + dist 0 (1 / 2) :=
            Metric.triangularBoundarySum_le_dist_add h0_fr _ _
        _ = 1 := by simp [dist_eq_norm]; norm_num
    · calc (1 : ℝ) = dist (-(1 / 2) : ℂ) (1 / 2) := by
            rw [dist_eq_norm, show -(1 / 2 : ℂ) - 1 / 2 = -1 by ring, norm_neg, norm_one]
        _ ≤ Metric.triangularBoundarySum (Metric.ball (0 : ℂ) 1 \ {0}) (-(1 / 2)) (1 / 2) :=
            Metric.dist_le_triangularBoundarySum hne _ _
  rw [Metric.triangularRatioDist_def, hsum, div_one, dist_eq_norm,
    show -(1 / 2 : ℂ) - 1 / 2 = -1 by ring, norm_neg, norm_one]

end Complex
