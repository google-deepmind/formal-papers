/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Switching
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.Graph.Simple

/-!
# Circular Coloring of Graphs and Signed Multigraphs

This module develops circular geometry on `AddCircle p`, circular `r`-colorings and the circular
chromatic number `circChromaticNum` for multigraphs (`Graph`), simple graphs (`SimpleGraph`), and
signed multigraphs (`SignedGraph`), switching invariance, universal `2 * χ_c(G)` upper bounds,
the exact signed digon theorem `χ_c(D(G)) = 2 * χ_c(G)`, and concrete `K₃` triangle witnesses.

## Main declarations

* **Circular geometry on `AddCircle`**:
  `AddCircle.antipode`, `AddCircle.scale`, `AddCircle.halfQuot`, `AddCircle.repIco`,
  `AddCircle.dist_antipode_right`, `AddCircle.dist_antipode_left`, `AddCircle.dist_scale`,
  `AddCircle.norm_halfQuot`, `AddCircle.dist_halfQuot`, `AddCircle.dist_coe_repIco_double`,
  `AddCircle.two_mul_le_of_pairwise_dist`.
* **Circular coloring on `Graph` and `SimpleGraph`**:
  `Graph.IsCircularColoring`, `Graph.HasCircularColoring`, `Graph.IsCircularColorable`,
  `Graph.circChromaticNum`, `Graph.Hom.circChromaticNum_le`, `Graph.Iso.circChromaticNum_eq`,
  `Graph.circChromaticNum_toSimpleGraph`, `SimpleGraph.IsCircularColoring`,
  `SimpleGraph.HasCircularColoring`, `SimpleGraph.IsCircularColorable`,
  `SimpleGraph.circChromaticNum`, `SimpleGraph.Colorable.hasCircularColoring`,
  `SimpleGraph.Colorable.circChromaticNum_le`,
  `SimpleGraph.circChromaticNum_eq_two_of_colorable_two`,
  `SimpleGraph.circChromaticNum_le_chromaticNumber`, `SimpleGraph.completeGraph_circChromaticNum`.
* **Circular coloring on `SignedGraph`, switching invariance, and the digon theorem**:
  `SignedGraph.IsCircularColoring`, `SignedGraph.HasCircularColoring`,
  `SignedGraph.IsCircularColorable`, `SignedGraph.circChromaticNum`,
  `SignedGraph.circChromaticNum_allPos`, `SignedGraph.circChromaticNum_allNeg`,
  `SignedGraph.Hom.circChromaticNum_le`, `SignedGraph.IsSignedSubgraph.circChromaticNum_le`,
  `SignedGraph.Iso.circChromaticNum_eq`, `SignedGraph.IsCircularColoring.switch`,
  `SignedGraph.circChromaticNum_switch`, `SignedGraph.SwitchingEquiv.circChromaticNum_eq`,
  `SignedGraph.IsBalanced.circChromaticNum_eq_graph`,
  `SignedGraph.isCircularColorable_of_finite_loopless`,
  `SignedGraph.circChromaticNum_le_two_mul_card`, `SignedGraph.circChromaticNum_le_two_mul`,
  `SignedGraph.circChromaticNum_digonGraph_le`, `SignedGraph.circChromaticNum_digonGraph`, and
  concrete `K₃` witnesses.

## References

* Ebode Atangana Pie Desire, *Circular chromatic number of Cartesian product of signed graphs*,
  arXiv:2404.06360 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph Sym2

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Circular Geometry on `AddCircle` -/

namespace AddCircle

/-- For any real `x` and period `p`, the quotient norm `‖(x : AddCircle p)‖` is at most `|x|`. -/
theorem norm_coe_le_abs (p x : ℝ) : ‖(x : AddCircle p)‖ ≤ |x| := by
  simpa only [Real.norm_eq_abs] using
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples p)

/-- When `0 < p` and `|x| ≤ p`, `‖(x : AddCircle p)‖ = min |x| (p - |x|)`. -/
theorem norm_coe_eq_min_of_abs_le {p x : ℝ} (hp : 0 < p) (hx : |x| ≤ p) :
    ‖(x : AddCircle p)‖ = min |x| (p - |x|) := by
  by_cases hhalf : |x| ≤ p / 2
  · have hnorm : ‖(x : AddCircle p)‖ = |x| :=
      (norm_coe_eq_abs_iff p hp.ne').mpr (by simpa [abs_of_pos hp] using hhalf)
    rw [hnorm, min_eq_left (by linarith)]
  · have hlt : p / 2 < |x| := lt_of_not_ge hhalf
    rcases le_or_gt 0 x with hx0 | hx0
    · have hxp : x ≤ p := by rwa [abs_of_nonneg hx0] at hx
      have hhalf' : p / 2 < x := by rwa [abs_of_nonneg hx0] at hlt
      have hnorm : ‖((x - p : ℝ) : AddCircle p)‖ = |x - p| :=
        (norm_coe_eq_abs_iff p hp.ne').mpr (by
          rw [abs_of_pos hp, abs_le]; constructor <;> linarith)
      have hcoe : ((x - p : ℝ) : AddCircle p) = (x : AddCircle p) := by
        rw [coe_sub, coe_period, sub_zero]
      rw [← hcoe, hnorm, abs_of_nonneg hx0, abs_of_nonpos (by linarith),
        min_eq_right (by linarith)]
      linarith
    · have hxp : -x ≤ p := by rwa [abs_of_neg hx0] at hx
      have hhalf' : p / 2 < -x := by rwa [abs_of_neg hx0] at hlt
      have hnorm : ‖((x + p : ℝ) : AddCircle p)‖ = |x + p| :=
        (norm_coe_eq_abs_iff p hp.ne').mpr (by
          rw [abs_of_pos hp, abs_le]; constructor <;> linarith)
      have hcoe : ((x + p : ℝ) : AddCircle p) = (x : AddCircle p) := coe_add_period p x
      rw [← hcoe, hnorm, abs_of_neg hx0, abs_of_nonneg (by linarith),
        min_eq_right (by linarith)]
      linarith

/-- Negating the half-period element in `AddCircle p` leaves it unchanged. -/
@[simp]
theorem neg_half_period_coe (p : ℝ) : -(↑(p / 2) : AddCircle p) = ↑(p / 2) := by
  refine neg_eq_of_add_eq_zero_left ?_
  rw [← coe_add, add_halves, coe_period]

/-- The antipodal map on `AddCircle p`, translating by half the period `p / 2`. -/
noncomputable def antipode (p : ℝ) (x : AddCircle p) : AddCircle p :=
  x + (↑(p / 2) : AddCircle p)

/-- Definitional unfolding of `AddCircle.antipode`. -/
theorem antipode_def (p : ℝ) (x : AddCircle p) :
    antipode p x = x + (↑(p / 2) : AddCircle p) := rfl

/-- Applying `antipode p` twice is the identity. -/
@[simp]
theorem antipode_antipode (p : ℝ) (x : AddCircle p) : antipode p (antipode p x) = x := by
  rw [antipode_def, antipode_def, add_assoc, ← coe_add, add_halves, coe_period, add_zero]

/-- Translating an addition on the left commutes with `antipode p`. -/
@[simp]
theorem antipode_add (p : ℝ) (x y : AddCircle p) : antipode p (x + y) = antipode p x + y := by
  rw [antipode_def, antipode_def, add_right_comm]

/-- Translating an addition on the right commutes with `antipode p`. -/
theorem add_antipode (p : ℝ) (x y : AddCircle p) : x + antipode p y = antipode p (x + y) := by
  rw [antipode_def, antipode_def, add_assoc]

/-- The antipodal map is an isometry on `AddCircle p`. -/
@[simp]
theorem dist_antipode_antipode (p : ℝ) (x y : AddCircle p) :
    dist (antipode p x) (antipode p y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, antipode_def, antipode_def, add_sub_add_right_eq_sub]

/-- Symmetry of antipodal distance: `dist x (antipode p y) = dist y (antipode p x)`. -/
theorem dist_antipode_comm (p : ℝ) (x y : AddCircle p) :
    dist x (antipode p y) = dist y (antipode p x) := by
  rw [dist_eq_norm, dist_eq_norm, antipode_def, antipode_def, ← norm_neg]
  congr 1
  calc
    -(x - (y + (↑(p / 2) : AddCircle p)))
      = y - x + (↑(p / 2) : AddCircle p) := by abel
    _ = y - x + -(↑(p / 2) : AddCircle p) := by rw [neg_half_period_coe]
    _ = y - (x + (↑(p / 2) : AddCircle p)) := by abel

/-- For `0 < p`, the norm of `antipode p d` is `p / 2 - ‖d‖`. -/
theorem norm_antipode {p : ℝ} (hp : 0 < p) (d : AddCircle p) :
    ‖antipode p d‖ = p / 2 - ‖d‖ := by
  have hfact : Fact (0 < p) := ⟨hp⟩
  obtain ⟨t, ht, rfl⟩ := eq_coe_Ico (p := p) d
  rw [antipode_def, ← coe_add]
  rcases le_or_gt t (p / 2) with htp | htp
  · have hnd : ‖(t : AddCircle p)‖ = t := by
      rw [(norm_coe_eq_abs_iff p hp.ne').mpr (by rw [abs_of_pos hp, abs_of_nonneg ht.1]; exact htp),
        abs_of_nonneg ht.1]
    have hcoe : ((t + p / 2 : ℝ) : AddCircle p) = ((t - p / 2 : ℝ) : AddCircle p) := by
      rw [show t + p / 2 = (t - p / 2) + p by ring, coe_add_period]
    have hna : ‖((t + p / 2 : ℝ) : AddCircle p)‖ = p / 2 - t := by
      rw [hcoe, (norm_coe_eq_abs_iff p hp.ne').mpr (by
        rw [abs_of_pos hp, abs_of_nonpos (by linarith [ht.1])]; linarith [ht.1]),
        abs_of_nonpos (by linarith [ht.1])]
      ring
    linarith
  · have hcoe_d : (t : AddCircle p) = ((t - p : ℝ) : AddCircle p) := by
      rw [coe_sub, coe_period, sub_zero]
    have hnd : ‖(t : AddCircle p)‖ = p - t := by
      rw [hcoe_d, (norm_coe_eq_abs_iff p hp.ne').mpr (by
        rw [abs_of_pos hp, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]),
        abs_of_nonpos (by linarith [ht.2])]
      ring
    have hcoe_a : ((t + p / 2 : ℝ) : AddCircle p) = ((t - p / 2 : ℝ) : AddCircle p) := by
      rw [show t + p / 2 = (t - p / 2) + p by ring, coe_add_period]
    have hna : ‖((t + p / 2 : ℝ) : AddCircle p)‖ = t - p / 2 := by
      rw [hcoe_a, (norm_coe_eq_abs_iff p hp.ne').mpr (by
        rw [abs_of_pos hp, abs_of_nonneg (by linarith)]; linarith [ht.2]),
        abs_of_nonneg (by linarith)]
    linarith

/-- For `0 < p`, `dist x (antipode p y) = p / 2 - dist x y`. -/
theorem dist_antipode_right {p : ℝ} (hp : 0 < p) (x y : AddCircle p) :
    dist x (antipode p y) = p / 2 - dist x y := by
  have hsub : x - antipode p y = antipode p (x - y) := by
    rw [antipode_def, antipode_def]
    calc
      x - (y + (↑(p / 2) : AddCircle p)) = (x - y) + -(↑(p / 2) : AddCircle p) := by abel
      _ = (x - y) + (↑(p / 2) : AddCircle p) := by rw [neg_half_period_coe]
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_antipode hp]

/-- For `0 < p`, `dist (antipode p x) y = p / 2 - dist x y`. -/
theorem dist_antipode_left {p : ℝ} (hp : 0 < p) (x y : AddCircle p) :
    dist (antipode p x) y = p / 2 - dist x y := by
  rw [dist_comm, dist_antipode_right hp, dist_comm]

/-- Rescaling homomorphism `AddCircle p →+ AddCircle q` sending
`(x : ℝ) ↦ ((q / p) * x : AddCircle q)` for positive periods `p, q > 0`. -/
noncomputable def scale (p q : ℝ) (hp : 0 < p) (hq : 0 < q) : AddCircle p →+ AddCircle q :=
  (equivAddCircle p q hp.ne' hq.ne').toAddMonoidHom

/-- Definitional unfolding of `AddCircle.scale` via `AddCircle.equivAddCircle`. -/
theorem scale_def (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    scale p q hp hq = (equivAddCircle p q hp.ne' hq.ne').toAddMonoidHom := rfl

/-- Evaluation of `AddCircle.scale` on real representatives. -/
@[simp]
theorem scale_coe (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    scale p q hp hq (x : AddCircle p) = ((q / p) * x : AddCircle q) := by
  change ((x * (p⁻¹ * q) : ℝ) : AddCircle q) = (((q / p) * x : ℝ) : AddCircle q)
  ring_nf

/-- Rescaling from period `p` to period `p` is the identity. -/
@[simp]
theorem scale_self (p : ℝ) (hp : 0 < p) (x : AddCircle p) : scale p p hp hp x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H x => rw [scale_coe, div_self hp.ne', one_mul]

/-- Composition of circle rescalings as `AddMonoidHom`. -/
@[simp]
theorem scale_comp (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (scale q r hq hr).comp (scale p q hp hq) = scale p r hp hr := by
  ext x
  change scale q r hq hr (scale p q hp hq (x : AddCircle p)) = scale p r hp hr (x : AddCircle p)
  rw [scale_coe, scale_coe, scale_coe]
  have hmul : (r / q) * ((q / p) * x) = (r / p) * x := by
    field_simp [hq.ne', hp.ne']
  rw [hmul]

/-- Pointwise composition of circle rescalings. -/
@[simp]
theorem scale_scale {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (x : AddCircle p) :
    scale q r hq hr (scale p q hp hq x) = scale p r hp hr x :=
  DFunLike.congr_fun (scale_comp p q r hp hq hr) x

/-- Circle rescaling commutes with `antipode`. -/
@[simp]
theorem scale_antipode (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (x : AddCircle p) :
    scale p q hp hq (antipode p x) = antipode q (scale p q hp hq x) := by
  rw [antipode_def, antipode_def, map_add, scale_coe]
  have hhalf : (q / p) * (p / 2) = q / 2 := by field_simp [hp.ne']
  rw [hhalf]

/-- Norm scaling under `AddCircle.scale`. -/
theorem norm_scale {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (d : AddCircle p) :
    ‖scale p q hp hq d‖ = (q / p) * ‖d‖ := by
  induction d using QuotientAddGroup.induction_on with
  | H x =>
    rw [scale_coe]
    have hnorm := norm_coe_mul p x (q / p)
    rw [abs_of_pos (div_pos hq hp), div_mul_cancel₀ q hp.ne'] at hnorm
    exact hnorm

/-- Distance scaling under `AddCircle.scale`. -/
theorem dist_scale {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y : AddCircle p) :
    dist (scale p q hp hq x) (scale p q hp hq y) = (q / p) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_scale hp hq]

/-- Quotient homomorphism `AddCircle p →+ AddCircle (p / 2)` sending
`(x : ℝ) ↦ (x : AddCircle (p / 2))`. -/
noncomputable def halfQuot (p : ℝ) : AddCircle p →+ AddCircle (p / 2) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples p)
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (p / 2)))
    fun x hx ↦ by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      change ((n • p : ℝ) : AddCircle (p / 2)) = 0
      rw [zsmul_eq_mul, show (n : ℝ) * p = ((2 * n : ℤ) : ℝ) * (p / 2) by push_cast; ring,
        ← zsmul_eq_mul, coe_zsmul, coe_period, smul_zero]

/-- Definitional characterization of `AddCircle.halfQuot` on real representatives. -/
theorem halfQuot_def (p x : ℝ) : halfQuot p (x : AddCircle p) = (x : AddCircle (p / 2)) := rfl

/-- Evaluation of `AddCircle.halfQuot` on real representatives. -/
@[simp]
theorem halfQuot_coe (p x : ℝ) : halfQuot p (x : AddCircle p) = (x : AddCircle (p / 2)) := rfl

/-- Antipodal points map to the same point under `AddCircle.halfQuot`. -/
@[simp]
theorem halfQuot_antipode (p : ℝ) (x : AddCircle p) : halfQuot p (antipode p x) = halfQuot p x := by
  rw [antipode_def, map_add, halfQuot_coe, coe_period, add_zero]

/-- For `0 < p`, `‖halfQuot p d‖ = min ‖d‖ (p / 2 - ‖d‖)`. -/
theorem norm_halfQuot {p : ℝ} (hp : 0 < p) (d : AddCircle p) :
    ‖halfQuot p d‖ = min ‖d‖ (p / 2 - ‖d‖) := by
  have hfact : Fact (0 < p) := ⟨hp⟩
  obtain ⟨t, ht, rfl⟩ := eq_coe_Ico (p := p) d
  rw [halfQuot_coe]
  have hp2 : 0 < p / 2 := half_pos hp
  rcases le_or_gt t (p / 2) with htp | htp
  · have hnd : ‖(t : AddCircle p)‖ = t := by
      rw [(norm_coe_eq_abs_iff p hp.ne').mpr (by rw [abs_of_pos hp, abs_of_nonneg ht.1]; exact htp),
        abs_of_nonneg ht.1]
    have hnh : ‖(t : AddCircle (p / 2))‖ = min t (p / 2 - t) := by
      have hmin := norm_coe_eq_min_of_abs_le (x := t) hp2 (by rw [abs_of_nonneg ht.1]; exact htp)
      rwa [abs_of_nonneg ht.1] at hmin
    rw [hnd, hnh]
  · have hcoe_d : (t : AddCircle p) = ((t - p : ℝ) : AddCircle p) := by
      rw [coe_sub, coe_period, sub_zero]
    have hnd : ‖(t : AddCircle p)‖ = p - t := by
      rw [hcoe_d, (norm_coe_eq_abs_iff p hp.ne').mpr (by
        rw [abs_of_pos hp, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]),
        abs_of_nonpos (by linarith [ht.2])]
      ring
    have hcoe_h : (t : AddCircle (p / 2)) = ((t - p / 2 : ℝ) : AddCircle (p / 2)) := by
      rw [coe_sub, coe_period, sub_zero]
    have hnh : ‖(t : AddCircle (p / 2))‖ = min (t - p / 2) (p / 2 - (t - p / 2)) := by
      rw [hcoe_h]
      have hmin := norm_coe_eq_min_of_abs_le (x := t - p / 2) hp2
        (by rw [abs_of_nonneg (by linarith)]; linarith [ht.2])
      rwa [abs_of_nonneg (by linarith)] at hmin
    rw [hnd, hnh, min_comm]
    congr 1 <;> ring

/-- For `0 < p`, `dist (halfQuot p x) (halfQuot p y) = min (dist x y) (p / 2 - dist x y)`. -/
theorem dist_halfQuot {p : ℝ} (hp : 0 < p) (x y : AddCircle p) :
    dist (halfQuot p x) (halfQuot p y) = min (dist x y) (p / 2 - dist x y) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_halfQuot hp]

/-- Canonical representative of `x : AddCircle p` in the half-open interval `[0, p)` for `0 < p`.
-/
noncomputable def repIco (p : ℝ) (hp : 0 < p) (x : AddCircle p) : ℝ :=
  (equivIco (hp := ⟨hp⟩) p 0 x : ℝ)

/-- Definitional unfolding of `AddCircle.repIco`. -/
theorem repIco_def (p : ℝ) (hp : 0 < p) (x : AddCircle p) :
    repIco p hp x = (equivIco (hp := ⟨hp⟩) p 0 x : ℝ) := rfl

/-- Every representative `repIco p hp x` is nonnegative. -/
theorem repIco_nonneg (p : ℝ) (hp : 0 < p) (x : AddCircle p) : 0 ≤ repIco p hp x :=
  (equivIco (hp := ⟨hp⟩) p 0 x).property.1

/-- Every representative `repIco p hp x` is strictly less than `p`. -/
theorem repIco_lt (p : ℝ) (hp : 0 < p) (x : AddCircle p) : repIco p hp x < p := by
  have h : repIco p hp x < 0 + p := (equivIco (hp := ⟨hp⟩) p 0 x).property.2
  linarith

/-- Coercing `repIco p hp x` back to `AddCircle p` recovers `x`. -/
@[simp]
theorem coe_repIco (p : ℝ) (hp : 0 < p) (x : AddCircle p) :
    (repIco p hp x : AddCircle p) = x :=
  coe_equivIco (hp := ⟨hp⟩)

/-- For `x ∈ [0, p)`, `repIco p hp (x : AddCircle p) = x`. -/
theorem repIco_coe_of_mem {p x : ℝ} (hp : 0 < p) (hx0 : 0 ≤ x) (hxp : x < p) :
    repIco p hp (x : AddCircle p) = x :=
  equivIco_coe_of_mem (hp := ⟨hp⟩) ⟨hx0, by simpa only [zero_add] using hxp⟩

/-- Doubling the period via `[0, p)` representatives separates both pairs `(a, b)` and
`(a, antipode (2 * p) b)` whenever `2 ≤ p` and `1 ≤ dist x y` in `AddCircle p`. -/
theorem dist_coe_repIco_double {p : ℝ} (hp : 2 ≤ p) {x y : AddCircle p} (hxy : 1 ≤ dist x y) :
    1 ≤ dist (repIco p (by linarith) x : AddCircle (2 * p)) (repIco p (by linarith) y) ∧
      1 ≤ dist (repIco p (by linarith) x : AddCircle (2 * p))
        (antipode (2 * p) (repIco p (by linarith) y)) := by
  have hp0 : 0 < p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  set a := repIco p hp0 x
  set b := repIco p hp0 y
  have ha0 : 0 ≤ a := repIco_nonneg p hp0 x
  have hap : a < p := repIco_lt p hp0 x
  have hb0 : 0 ≤ b := repIco_nonneg p hp0 y
  have hbp : b < p := repIco_lt p hp0 y
  have hab_lt : |a - b| < p := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdist_p : dist x y = min |a - b| (p - |a - b|) := by
    rw [← coe_repIco p hp0 x, ← coe_repIco p hp0 y, dist_eq_norm, ← coe_sub]
    exact norm_coe_eq_min_of_abs_le hp0 hab_lt.le
  rw [hdist_p, le_min_iff] at hxy
  have hdist_2p : dist (a : AddCircle (2 * p)) (b : AddCircle (2 * p)) = |a - b| := by
    rw [dist_eq_norm, ← coe_sub, (norm_coe_eq_abs_iff (2 * p) h2p0.ne').mpr]
    rw [abs_of_pos h2p0]
    linarith [hab_lt]
  refine ⟨by rw [hdist_2p]; exact hxy.1, ?_⟩
  rw [dist_antipode_right h2p0, hdist_2p]
  linarith [hxy.2]

/-- If `n ≥ 2` points in `AddCircle r` (`r > 0`) have pairwise distances at least `δ ≥ 0`, then
`n * δ ≤ r`. -/
theorem two_mul_le_of_pairwise_dist {n : ℕ} (hn : 2 ≤ n) {r δ : ℝ} (hr : 0 < r) (_hδ : 0 ≤ δ)
    (q : Fin n → AddCircle r) (hq : ∀ i j, i ≠ j → δ ≤ dist (q i) (q j)) :
    (n : ℝ) * δ ≤ r := by
  let y : Fin n → ℝ := fun i ↦ repIco r hr (q i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort y
  let z : Fin n → ℝ := y ∘ σ
  have hz_mono : Monotone z := Tuple.monotone_sort y
  have hz_nonneg : ∀ k, 0 ≤ z k := fun k ↦ repIco_nonneg r hr (q (σ k))
  have hz_lt : ∀ k, z k < r := fun k ↦ repIco_lt r hr (q (σ k))
  have hq_coe : ∀ k, (z k : AddCircle r) = q (σ k) := fun k ↦ coe_repIco r hr (q (σ k))
  let w : ℕ → ℝ := fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0
  have hstep : ∀ i ∈ Finset.range (n - 1), δ ≤ w (i + 1) - w i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi_lt : i < n := by omega
    have hi1_lt : i + 1 < n := by omega
    let a : Fin n := ⟨i, hi_lt⟩
    let b : Fin n := ⟨i + 1, hi1_lt⟩
    have hab_ne : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hab_le : z a ≤ z b := hz_mono (show a ≤ b from Nat.le_succ i)
    have hdist : δ ≤ dist (z a : AddCircle r) (z b : AddCircle r) := by
      simpa only [hq_coe] using hq (σ a) (σ b) (σ.injective.ne hab_ne)
    have hle : dist (z a : AddCircle r) (z b : AddCircle r) ≤ z b - z a := by
      rw [dist_comm, dist_eq_norm, ← coe_sub]
      exact (norm_coe_le_abs r (z b - z a)).trans_eq (abs_of_nonneg (sub_nonneg.mpr hab_le))
    simpa only [w, hi_lt, hi1_lt, dite_true] using hdist.trans hle
  have hsum : ((n - 1 : ℕ) : ℝ) * δ ≤ w (n - 1) - w 0 := by
    calc
      ((n - 1 : ℕ) : ℝ) * δ = ∑ _i ∈ Finset.range (n - 1), δ := by simp
      _ ≤ ∑ i ∈ Finset.range (n - 1), (w (i + 1) - w i) := Finset.sum_le_sum hstep
      _ = w (n - 1) - w 0 := Finset.sum_range_sub w (n - 1)
  have h0_lt : 0 < n := by omega
  have hn1_lt : n - 1 < n := by omega
  let first : Fin n := ⟨0, h0_lt⟩
  let last : Fin n := ⟨n - 1, hn1_lt⟩
  have hne_wrap : last ≠ first := by simp [last, first, Fin.ext_iff]; omega
  have hwrap_dist : δ ≤ dist (z last : AddCircle r) (z first : AddCircle r) := by
    simpa only [hq_coe] using hq (σ last) (σ first) (σ.injective.ne hne_wrap)
  have hwrap_le : dist (z last : AddCircle r) (z first : AddCircle r) ≤ z first + r - z last := by
    have hcoe : (z last : AddCircle r) = ((z last - r : ℝ) : AddCircle r) := by
      rw [coe_sub, coe_period, sub_zero]
    rw [hcoe, dist_eq_norm, ← coe_sub]
    have hnonpos : (z last - r) - z first ≤ 0 := by linarith [hz_lt last, hz_nonneg first]
    exact (norm_coe_le_abs r ((z last - r) - z first)).trans_eq
      (by rw [abs_of_nonpos hnonpos]; ring)
  have hw0 : w 0 = z first := by simp [w, h0_lt, first]
  have hwn1 : w (n - 1) = z last := by simp [w, hn1_lt, last]
  rw [hw0, hwn1] at hsum
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have : (n - 1) + 1 = n := by omega
    exact_mod_cast this
  calc
    (n : ℝ) * δ = (((n - 1 : ℕ) : ℝ) + 1) * δ := by rw [hcast]
    _ = ((n - 1 : ℕ) : ℝ) * δ + δ := by ring
    _ ≤ (z last - z first) + (z first + r - z last) := add_le_add hsum (hwrap_dist.trans hwrap_le)
    _ = r := by ring

end AddCircle

/-! ### 2. Circular Coloring on Multigraphs (`Graph`) -/

namespace Graph

section CircularColoring

variable {α : Type u} {β : Type v} {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {G H : Graph α β} {r s t : ℝ}

/-- A circular `r`-coloring of a multigraph `G` is a map `f : α → AddCircle r` with `2 ≤ r` such
that endpoints of every link in `G` are at circular distance at least `1`. -/
def IsCircularColoring (G : Graph α β) (r : ℝ) (f : α → AddCircle r) : Prop :=
  2 ≤ r ∧ ∀ ⦃e x y⦄, G.IsLink e x y → 1 ≤ dist (f x) (f y)

/-- Definitional unfolding of `Graph.IsCircularColoring`. -/
theorem isCircularColoring_def (G : Graph α β) (r : ℝ) (f : α → AddCircle r) :
    G.IsCircularColoring r f ↔ 2 ≤ r ∧ ∀ ⦃e x y⦄, G.IsLink e x y → 1 ≤ dist (f x) (f y) :=
  Iff.rfl

/-- Any circular `r`-coloring satisfies `2 ≤ r`. -/
theorem IsCircularColoring.two_le {f : α → AddCircle r} (hf : G.IsCircularColoring r f) :
    2 ≤ r := hf.1

/-- Any circular `r`-coloring separates endpoints of every link by distance at least `1`. -/
theorem IsCircularColoring.dist_ge_one {f : α → AddCircle r} (hf : G.IsCircularColoring r f)
    {e : β} {x y : α} (hxy : G.IsLink e x y) : 1 ≤ dist (f x) (f y) :=
  hf.2 hxy

/-- Rescaling a circular `r`-coloring to period `s ≥ r` preserves validity. -/
theorem IsCircularColoring.scale {f : α → AddCircle r} (hf : G.IsCircularColoring r f)
    (hrs : r ≤ s) :
    G.IsCircularColoring s (fun x ↦ AddCircle.scale r s (by linarith [hf.1])
      (by linarith [hf.1]) (f x)) := by
  have hr0 : 0 < r := by linarith [hf.1]
  have hs0 : 0 < s := by linarith [hf.1]
  refine ⟨hf.1.trans hrs, fun e x y hxy ↦ ?_⟩
  rw [AddCircle.dist_scale hr0 hs0]
  have h1 : 1 ≤ s / r := (one_le_div hr0).mpr hrs
  nlinarith [hf.2 hxy]

/-- A circular `r`-coloring of `G` restricts to any subgraph `H ≤ G`. -/
theorem IsCircularColoring.mono_left {f : α → AddCircle r} (hle : H ≤ G)
    (hf : G.IsCircularColoring r f) : H.IsCircularColoring r f :=
  ⟨hf.1, fun _ _ _ hxy ↦ hf.2 (hxy.mono hle)⟩

/-- A multigraph `G` has a circular `r`-coloring if there exists `f : α → AddCircle r` satisfying
`G.IsCircularColoring r f`. -/
def HasCircularColoring (G : Graph α β) (r : ℝ) : Prop :=
  ∃ f : α → AddCircle r, G.IsCircularColoring r f

/-- Definitional unfolding of `Graph.HasCircularColoring`. -/
theorem hasCircularColoring_def (G : Graph α β) (r : ℝ) :
    G.HasCircularColoring r ↔ ∃ f : α → AddCircle r, G.IsCircularColoring r f := Iff.rfl

/-- Any `r` admitting a circular `r`-coloring satisfies `2 ≤ r`. -/
theorem HasCircularColoring.two_le (h : G.HasCircularColoring r) : 2 ≤ r :=
  h.choose_spec.1

/-- Monotonicity of `Graph.HasCircularColoring` in the circle circumference `r`. -/
theorem HasCircularColoring.mono (hrs : r ≤ s) (h : G.HasCircularColoring r) :
    G.HasCircularColoring s :=
  ⟨_, h.choose_spec.scale hrs⟩

/-- Antitonicity of `Graph.HasCircularColoring` under subgraph inclusion. -/
theorem HasCircularColoring.mono_left (hle : H ≤ G) (h : G.HasCircularColoring r) :
    H.HasCircularColoring r :=
  ⟨h.choose, h.choose_spec.mono_left hle⟩

/-- Any multigraph admitting a circular `r`-coloring is loopless. -/
theorem HasCircularColoring.loopless (h : G.HasCircularColoring r) : G.Loopless := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun e x hloop ↦ ?_⟩
  have h1 : 1 ≤ dist (f x) (f x) := hf.2 hloop
  rw [dist_self] at h1
  linarith

/-- A multigraph `G` is circular colorable if it admits a circular `r`-coloring for some `r`. -/
def IsCircularColorable (G : Graph α β) : Prop :=
  ∃ r : ℝ, G.HasCircularColoring r

/-- Definitional unfolding of `Graph.IsCircularColorable`. -/
theorem isCircularColorable_def (G : Graph α β) :
    G.IsCircularColorable ↔ ∃ r : ℝ, G.HasCircularColoring r := Iff.rfl

/-- Every circular colorable multigraph is loopless. -/
theorem IsCircularColorable.loopless (h : G.IsCircularColorable) : G.Loopless :=
  h.choose_spec.loopless

/-- The circular chromatic number `χ_c(G)` of a multigraph `G`, defined as the infimum of all
`r : ℝ` for which `G` admits a circular `r`-coloring (defaulting to `0` when uncolorable). -/
noncomputable def circChromaticNum (G : Graph α β) : ℝ :=
  sInf {r : ℝ | G.HasCircularColoring r}

/-- Definitional unfolding of `Graph.circChromaticNum`. -/
theorem circChromaticNum_def (G : Graph α β) :
    G.circChromaticNum = sInf {r : ℝ | G.HasCircularColoring r} := rfl

private theorem bddBelow_hasCircularColoring (G : Graph α β) :
    BddBelow {r : ℝ | G.HasCircularColoring r} :=
  ⟨2, fun _ hr ↦ hr.two_le⟩

/-- Every circular colorable multigraph satisfies `2 ≤ G.circChromaticNum`. -/
theorem two_le_circChromaticNum (hcol : G.IsCircularColorable) : 2 ≤ G.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ hr.two_le

/-- If `G.HasCircularColoring r`, then `G.circChromaticNum ≤ r`. -/
theorem circChromaticNum_le_of_hasCircularColoring (h : G.HasCircularColoring r) :
    G.circChromaticNum ≤ r :=
  csInf_le (bddBelow_hasCircularColoring G) h

/-- If `G` is circular colorable and `G.circChromaticNum < r`, then `G.HasCircularColoring r`. -/
theorem hasCircularColoring_of_circChromaticNum_lt (hcol : G.IsCircularColorable)
    (hlt : G.circChromaticNum < r) : G.HasCircularColoring r := by
  obtain ⟨s, hs, hsr⟩ := (csInf_lt_iff (bddBelow_hasCircularColoring G) hcol).mp hlt
  exact hs.mono hsr.le

/-- Lower bound criterion for `G.circChromaticNum`. -/
theorem le_circChromaticNum_of_forall_not_hasCircularColoring (hcol : G.IsCircularColorable)
    (h : ∀ r < t, ¬ G.HasCircularColoring r) : t ≤ G.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ not_lt.mp fun hlt ↦ h _ hlt hr

/-- An uncolorable multigraph has `G.circChromaticNum = 0` by totalized `sInf ∅ = 0`. -/
theorem circChromaticNum_eq_zero_of_not_isCircularColorable (h : ¬ G.IsCircularColorable) :
    G.circChromaticNum = 0 := by
  have hempty : {r : ℝ | G.HasCircularColoring r} = ∅ :=
    Set.eq_empty_of_forall_notMem fun r hr ↦ h ⟨r, hr⟩
  rw [circChromaticNum_def, hempty, Real.sInf_empty]

/-- Subgraph monotonicity for `Graph.circChromaticNum`, guarded by `G.IsCircularColorable`. -/
theorem circChromaticNum_mono (hle : H ≤ G) (hcol : G.IsCircularColorable) :
    H.circChromaticNum ≤ G.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ H.circChromaticNum_le_of_hasCircularColoring (hr.mono_left hle)

/-- Pullback of circular `r`-colorings along a multigraph homomorphism `φ : G₁.Hom G₂`,
assigning `0` to ambient vertices outside `V(G₁)`. -/
theorem Hom.hasCircularColoring {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (φ : G₁.Hom G₂)
    (h : G₂.HasCircularColoring r) : G₁.HasCircularColoring r := by
  classical
  obtain ⟨f, hf2, hflink⟩ := h
  refine ⟨fun x ↦ if hx : x ∈ V(G₁) then f (φ.vertexFun ⟨x, hx⟩) else 0, hf2, fun e x y hxy ↦ ?_⟩
  simp only [hxy.left_mem, hxy.right_mem, dite_true]
  exact hflink (φ.map_isLink hxy)

/-- Homomorphisms reflect circular colorability of multigraphs. -/
theorem Hom.isCircularColorable {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (φ : G₁.Hom G₂)
    (h : G₂.IsCircularColorable) : G₁.IsCircularColorable :=
  ⟨h.choose, φ.hasCircularColoring h.choose_spec⟩

/-- Homomorphism monotonicity for `Graph.circChromaticNum`, guarded by `G₂.IsCircularColorable`. -/
theorem Hom.circChromaticNum_le {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (φ : G₁.Hom G₂)
    (hcol : G₂.IsCircularColorable) : G₁.circChromaticNum ≤ G₂.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ G₁.circChromaticNum_le_of_hasCircularColoring (φ.hasCircularColoring hr)

/-- Multigraph isomorphisms preserve circular `r`-colorability. -/
theorem Iso.hasCircularColoring_iff {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂)
    (r : ℝ) : G₁.HasCircularColoring r ↔ G₂.HasCircularColoring r :=
  ⟨fun h ↦ Φ.symm.toHom.hasCircularColoring h, fun h ↦ Φ.toHom.hasCircularColoring h⟩

/-- Multigraph isomorphisms preserve circular colorability. -/
theorem Iso.isCircularColorable_iff {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) :
    G₁.IsCircularColorable ↔ G₂.IsCircularColorable :=
  exists_congr (Φ.hasCircularColoring_iff ·)

/-- Multigraph isomorphisms preserve `circChromaticNum`. -/
theorem Iso.circChromaticNum_eq {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) :
    G₁.circChromaticNum = G₂.circChromaticNum := by
  have hset : {r : ℝ | G₁.HasCircularColoring r} = {r : ℝ | G₂.HasCircularColoring r} := by
    ext r; exact Φ.hasCircularColoring_iff r
  rw [circChromaticNum_def, circChromaticNum_def, hset]

/-- Any loopless multigraph on finitely many vertices admits a circular coloring with circumference
`max 2 |V(G)|`. -/
theorem hasCircularColoring_max_two_card (G : Graph α β) [Finite V(G)] [G.Loopless] :
    G.HasCircularColoring (max 2 (Nat.card V(G) : ℝ)) := by
  classical
  let n : ℕ := Nat.card V(G)
  have hequiv : V(G) ≃ Fin n := Finite.equivFinOfCardEq rfl
  rcases le_or_gt n 1 with hn1 | hn2
  · have hmax : max 2 (n : ℝ) = 2 := max_eq_left (by exact_mod_cast (by omega : n ≤ 2))
    rw [hmax]
    refine ⟨fun _ ↦ 0, le_rfl, fun e x y hxy ↦ ?_⟩
    have hss : Subsingleton V(G) := by
      have hfin : Subsingleton (Fin n) := ⟨fun a b ↦ by omega⟩
      exact hequiv.subsingleton
    have hxy_eq : x = y :=
      congrArg Subtype.val (@Subsingleton.elim V(G) hss ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩)
    exact (G.not_isLoopAt e x (hxy_eq ▸ hxy)).elim
  · have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hmax : max 2 (n : ℝ) = n := max_eq_right hn2_real
    rw [hmax]
    let f : α → AddCircle (n : ℝ) := fun x ↦
      if hx : x ∈ V(G) then (((hequiv ⟨x, hx⟩ : ℕ) : ℝ) : AddCircle (n : ℝ)) else 0
    refine ⟨f, hn2_real, fun e x y hxy ↦ ?_⟩
    have hne : x ≠ y := hxy.ne
    have hne_fin : hequiv ⟨x, hxy.left_mem⟩ ≠ hequiv ⟨y, hxy.right_mem⟩ :=
      fun h ↦ hne (congrArg Subtype.val (hequiv.injective h))
    have hne_nat : (hequiv ⟨x, hxy.left_mem⟩ : ℕ) ≠ (hequiv ⟨y, hxy.right_mem⟩ : ℕ) :=
      fun h ↦ hne_fin (Fin.ext h)
    set a : ℝ := ((hequiv ⟨x, hxy.left_mem⟩ : ℕ) : ℝ)
    set b : ℝ := ((hequiv ⟨y, hxy.right_mem⟩ : ℕ) : ℝ)
    have ha_le : a ≤ (n : ℝ) - 1 := by
      have : (hequiv ⟨x, hxy.left_mem⟩ : ℕ) + 1 ≤ n := (hequiv ⟨x, hxy.left_mem⟩).isLt
      have : a + 1 ≤ n := by dsimp only [a]; exact_mod_cast this
      linarith
    have hb_le : b ≤ (n : ℝ) - 1 := by
      have : (hequiv ⟨y, hxy.right_mem⟩ : ℕ) + 1 ≤ n := (hequiv ⟨y, hxy.right_mem⟩).isLt
      have : b + 1 ≤ n := by dsimp only [b]; exact_mod_cast this
      linarith
    have hab_ge : 1 ≤ |a - b| := by
      have hz : ((hequiv ⟨x, hxy.left_mem⟩ : ℕ) : ℤ) ≠ ((hequiv ⟨y, hxy.right_mem⟩ : ℕ) : ℤ) := by
        exact_mod_cast hne_nat
      have h1 : (1 : ℤ) ≤ |((hequiv ⟨x, hxy.left_mem⟩ : ℕ) : ℤ) -
          ((hequiv ⟨y, hxy.right_mem⟩ : ℕ) : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hz)
      have h1r : (1 : ℝ) ≤ (|((hequiv ⟨x, hxy.left_mem⟩ : ℕ) : ℤ) -
          ((hequiv ⟨y, hxy.right_mem⟩ : ℕ) : ℤ)| : ℝ) := by exact_mod_cast h1
      dsimp only [a, b]
      push_cast at h1r ⊢
      exact h1r
    have hab_le : |a - b| ≤ (n : ℝ) - 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (hequiv ⟨x, hxy.left_mem⟩ : ℕ),
        Nat.cast_nonneg (α := ℝ) (hequiv ⟨y, hxy.right_mem⟩ : ℕ)]
    have hn0 : (0 : ℝ) < n := by linarith
    simp only [f, hxy.left_mem, hxy.right_mem, dite_true]
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_coe_eq_min_of_abs_le hn0
      (by linarith), le_min_iff]
    exact ⟨hab_ge, by linarith⟩

/-- Every finite-vertex loopless multigraph is circular colorable. -/
theorem isCircularColorable_of_finite_loopless (G : Graph α β) [Finite V(G)] [G.Loopless] :
    G.IsCircularColorable :=
  ⟨_, G.hasCircularColoring_max_two_card⟩

/-- Upper bound `G.circChromaticNum ≤ max 2 |V(G)|` for finite-vertex loopless multigraphs. -/
theorem circChromaticNum_le_max_two_card (G : Graph α β) [Finite V(G)] [G.Loopless] :
    G.circChromaticNum ≤ max 2 (Nat.card V(G) : ℝ) :=
  G.circChromaticNum_le_of_hasCircularColoring G.hasCircularColoring_max_two_card

/-- Upper bound `G.circChromaticNum ≤ 2 * |V(G)|` on nonempty finite-vertex loopless multigraphs. -/
theorem circChromaticNum_le_two_mul_card (G : Graph α β) [Finite V(G)] [Nonempty V(G)]
    [G.Loopless] : G.circChromaticNum ≤ 2 * (Nat.card V(G) : ℝ) := by
  have hpos : 1 ≤ Nat.card V(G) := Nat.card_pos
  have hle : max 2 (Nat.card V(G) : ℝ) ≤ 2 * (Nat.card V(G) : ℝ) := by
    apply max_le <;> linarith [show (1 : ℝ) ≤ Nat.card V(G) by exact_mod_cast hpos]
  exact G.circChromaticNum_le_max_two_card.trans hle

end CircularColoring

end Graph

/-! ### 3. Circular Coloring on `SimpleGraph` and Bridge to `Graph` -/

namespace SimpleGraph

section CircularColoring

variable {V : Type u} {W : Type v} {G H : SimpleGraph V} {G' : SimpleGraph W} {r s t : ℝ}

/-- A circular `r`-coloring of a simple graph `G` is a map `f : V → AddCircle r` with `2 ≤ r`
such that adjacent vertices have distance at least `1`. -/
def IsCircularColoring (G : SimpleGraph V) (r : ℝ) (f : V → AddCircle r) : Prop :=
  2 ≤ r ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ Dist.dist (f u) (f v)

/-- Definitional unfolding of `SimpleGraph.IsCircularColoring`. -/
theorem isCircularColoring_def (G : SimpleGraph V) (r : ℝ) (f : V → AddCircle r) :
    G.IsCircularColoring r f ↔ 2 ≤ r ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ Dist.dist (f u) (f v) := Iff.rfl

/-- Compatibility of `SimpleGraph.IsCircularColoring` with `Graph.ofSimpleGraph`. -/
theorem isCircularColoring_iff_ofSimpleGraph (G : SimpleGraph V) (r : ℝ) (f : V → AddCircle r) :
    G.IsCircularColoring r f ↔ (Graph.ofSimpleGraph G).IsCircularColoring r f := by
  rw [isCircularColoring_def, Graph.isCircularColoring_def]
  refine and_congr_right fun _ ↦ ⟨fun h e x y hxy ↦ ?_, fun h u v huv ↦ ?_⟩
  · exact h ((Graph.ofSimpleGraph_adj_iff x y).mp hxy.adj)
  · obtain ⟨e, he⟩ := (Graph.ofSimpleGraph_adj_iff u v).mpr huv
    exact h he

/-- A simple graph `G` has a circular `r`-coloring if there exists `f : V → AddCircle r` with
`G.IsCircularColoring r f`. -/
def HasCircularColoring (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∃ f : V → AddCircle r, G.IsCircularColoring r f

/-- Definitional unfolding of `SimpleGraph.HasCircularColoring`. -/
theorem hasCircularColoring_def (G : SimpleGraph V) (r : ℝ) :
    G.HasCircularColoring r ↔ ∃ f : V → AddCircle r, G.IsCircularColoring r f := Iff.rfl

/-- `Graph.ofSimpleGraph G` has a circular `r`-coloring iff `G` does. -/
@[simp]
theorem hasCircularColoring_ofSimpleGraph (G : SimpleGraph V) (r : ℝ) :
    (Graph.ofSimpleGraph G).HasCircularColoring r ↔ G.HasCircularColoring r :=
  exists_congr fun f ↦ (isCircularColoring_iff_ofSimpleGraph G r f).symm

/-- Monotonicity of `SimpleGraph.HasCircularColoring` in `r`. -/
theorem HasCircularColoring.mono (hrs : r ≤ s) (h : G.HasCircularColoring r) :
    G.HasCircularColoring s := by
  rw [← hasCircularColoring_ofSimpleGraph] at h ⊢
  exact Graph.HasCircularColoring.mono hrs h

/-- A simple graph `G` is circular colorable if it admits a circular `r`-coloring for some `r`. -/
def IsCircularColorable (G : SimpleGraph V) : Prop :=
  ∃ r : ℝ, G.HasCircularColoring r

/-- Definitional unfolding of `SimpleGraph.IsCircularColorable`. -/
theorem isCircularColorable_def (G : SimpleGraph V) :
    G.IsCircularColorable ↔ ∃ r : ℝ, G.HasCircularColoring r := Iff.rfl

/-- `Graph.ofSimpleGraph G` is circular colorable iff `G` is. -/
@[simp]
theorem isCircularColorable_ofSimpleGraph (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).IsCircularColorable ↔ G.IsCircularColorable := by
  simp only [Graph.isCircularColorable_def, isCircularColorable_def,
    hasCircularColoring_ofSimpleGraph]

/-- The circular chromatic number `χ_c(G)` of a simple graph `G`. -/
noncomputable def circChromaticNum (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | G.HasCircularColoring r}

/-- Definitional unfolding of `SimpleGraph.circChromaticNum`. -/
theorem circChromaticNum_def (G : SimpleGraph V) :
    G.circChromaticNum = sInf {r : ℝ | G.HasCircularColoring r} := rfl

/-- `Graph.ofSimpleGraph G` and `G` have the same circular chromatic number. -/
@[simp]
theorem circChromaticNum_ofSimpleGraph (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).circChromaticNum = G.circChromaticNum := by
  simp only [Graph.circChromaticNum_def, circChromaticNum_def, hasCircularColoring_ofSimpleGraph]

/-- Every circular colorable simple graph satisfies `2 ≤ G.circChromaticNum`. -/
theorem two_le_circChromaticNum (hcol : G.IsCircularColorable) : 2 ≤ G.circChromaticNum := by
  rw [← circChromaticNum_ofSimpleGraph]
  exact Graph.two_le_circChromaticNum ((isCircularColorable_ofSimpleGraph G).mpr hcol)

/-- If `G.HasCircularColoring r`, then `G.circChromaticNum ≤ r`. -/
theorem circChromaticNum_le_of_hasCircularColoring (h : G.HasCircularColoring r) :
    G.circChromaticNum ≤ r := by
  rw [← circChromaticNum_ofSimpleGraph]
  exact Graph.circChromaticNum_le_of_hasCircularColoring
    ((hasCircularColoring_ofSimpleGraph G r).mpr h)

/-- If `G` is circular colorable and `G.circChromaticNum < r`, then `G.HasCircularColoring r`. -/
theorem hasCircularColoring_of_circChromaticNum_lt (hcol : G.IsCircularColorable)
    (hlt : G.circChromaticNum < r) : G.HasCircularColoring r := by
  rw [← hasCircularColoring_ofSimpleGraph]
  exact Graph.hasCircularColoring_of_circChromaticNum_lt
    ((isCircularColorable_ofSimpleGraph G).mpr hcol) (by simpa using hlt)

/-- Lower bound criterion for `SimpleGraph.circChromaticNum`. -/
theorem le_circChromaticNum_of_forall_not_hasCircularColoring (hcol : G.IsCircularColorable)
    (h : ∀ r < t, ¬ G.HasCircularColoring r) : t ≤ G.circChromaticNum := by
  rw [← circChromaticNum_ofSimpleGraph]
  exact Graph.le_circChromaticNum_of_forall_not_hasCircularColoring
    ((isCircularColorable_ofSimpleGraph G).mpr hcol) (by simpa using h)

/-- Pullback of circular `r`-colorings along a simple-graph homomorphism `φ : G →g G'`. -/
theorem Hom.hasCircularColoring (φ : G →g G') (h : G'.HasCircularColoring r) :
    G.HasCircularColoring r := by
  obtain ⟨f, hf2, hadj⟩ := h
  exact ⟨fun v ↦ f (φ v), hf2, fun _ _ huv ↦ hadj (φ.map_rel huv)⟩

/-- Simple-graph homomorphism monotonicity for `circChromaticNum`, guarded by
`G'.IsCircularColorable`. -/
theorem Hom.circChromaticNum_le (φ : G →g G') (hcol : G'.IsCircularColorable) :
    G.circChromaticNum ≤ G'.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ G.circChromaticNum_le_of_hasCircularColoring (φ.hasCircularColoring hr)

/-- Simple-graph isomorphisms preserve `circChromaticNum`. -/
theorem Iso.circChromaticNum_eq (Φ : G ≃g G') :
    G.circChromaticNum = G'.circChromaticNum := by
  have hset : {r : ℝ | G.HasCircularColoring r} = {r : ℝ | G'.HasCircularColoring r} := by
    ext r
    exact ⟨fun h ↦ Φ.symm.toHom.hasCircularColoring h, fun h ↦ Φ.toHom.hasCircularColoring h⟩
  rw [circChromaticNum_def, circChromaticNum_def, hset]

/-- Any proper `k`-coloring with `2 ≤ k` gives a circular `k`-coloring. -/
theorem Colorable.hasCircularColoring {k : ℕ} (hk : 2 ≤ k) (hc : G.Colorable k) :
    G.HasCircularColoring k := by
  obtain ⟨c⟩ := hc
  let f : V → AddCircle (k : ℝ) := fun v ↦ ((c v : ℕ) : ℝ)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨f, by exact_mod_cast hk, fun u v huv ↦ ?_⟩
  have hne : c u ≠ c v := c.valid huv
  have hne_nat : (c u : ℕ) ≠ (c v : ℕ) := fun h ↦ hne (Fin.ext h)
  have hne_int : ((c u : ℕ) : ℤ) ≠ ((c v : ℕ) : ℤ) := by exact_mod_cast hne_nat
  have hge1 : 1 ≤ |((c u : ℕ) : ℝ) - ((c v : ℕ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_int)
  have hu_le : ((c u : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
    have : (c u : ℕ) + 1 ≤ k := (c u).isLt
    have : ((c u : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  have hv_le : ((c v : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
    have : (c v : ℕ) + 1 ≤ k := (c v).isLt
    have : ((c v : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  have hle_k1 : |((c u : ℕ) : ℝ) - ((c v : ℕ) : ℝ)| ≤ (k : ℝ) - 1 := by
    rw [abs_le]
    constructor <;>
      linarith [Nat.cast_nonneg (α := ℝ) (c u : ℕ), Nat.cast_nonneg (α := ℝ) (c v : ℕ)]
  change 1 ≤ Dist.dist (((c u : ℕ) : ℝ) : AddCircle (k : ℝ))
    (((c v : ℕ) : ℝ) : AddCircle (k : ℝ))
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_coe_eq_min_of_abs_le hk0
    (by linarith), le_min_iff]
  exact ⟨hge1, by linarith⟩

/-- Any `k`-colorable simple graph is circular colorable. -/
theorem Colorable.isCircularColorable {k : ℕ} (hc : G.Colorable k) : G.IsCircularColorable :=
  ⟨(max 2 k : ℕ), (hc.mono (Nat.le_max_right 2 k)).hasCircularColoring (Nat.le_max_left 2 k)⟩

/-- Any `k`-colorable simple graph with `2 ≤ k` satisfies `G.circChromaticNum ≤ k`. -/
theorem Colorable.circChromaticNum_le {k : ℕ} (hk : 2 ≤ k) (hc : G.Colorable k) :
    G.circChromaticNum ≤ k :=
  circChromaticNum_le_of_hasCircularColoring (hc.hasCircularColoring hk)

/-- Every `2`-colorable simple graph has circular chromatic number `2`. -/
theorem circChromaticNum_eq_two_of_colorable_two (hc : G.Colorable 2) :
    G.circChromaticNum = 2 :=
  le_antisymm (by simpa using hc.circChromaticNum_le le_rfl)
    (two_le_circChromaticNum ⟨2, by simpa using hc.hasCircularColoring le_rfl⟩)

/-- Circular chromatic number is bounded above by the chromatic number whenever `G` is finitely
colorable with `2 ≤ G.chromaticNumber`. -/
theorem circChromaticNum_le_chromaticNumber (hfin : G.chromaticNumber ≠ ⊤)
    (h2 : 2 ≤ G.chromaticNumber) : G.circChromaticNum ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hc : G.Colorable (ENat.toNat G.chromaticNumber) := colorable_of_chromaticNumber_ne_top hfin
  have h2_nat : 2 ≤ ENat.toNat G.chromaticNumber := by
    rw [← ENat.natCast_toNat hfin] at h2
    exact_mod_cast h2
  exact hc.circChromaticNum_le h2_nat

/-- The circular chromatic number of the complete graph `K_n` (`n ≥ 2`) equals `n`. -/
theorem completeGraph_circChromaticNum {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).circChromaticNum = n := by
  have hc : (SimpleGraph.completeGraph (Fin n)).Colorable n := by
    simpa using (SimpleGraph.completeGraph (Fin n)).selfColoring.colorable
  refine le_antisymm (hc.circChromaticNum_le hn) ?_
  refine le_circChromaticNum_of_forall_not_hasCircularColoring hc.isCircularColorable ?_
  rintro r hlt ⟨f, hf2, hadj⟩
  have hle := AddCircle.two_mul_le_of_pairwise_dist hn (by linarith) zero_le_one f
    fun i j hij ↦ hadj hij
  linarith

end CircularColoring

end SimpleGraph

namespace Graph

/-- A loopless multigraph and its underlying simple graph have the same circular `r`-colorings. -/
theorem hasCircularColoring_toSimpleGraph_iff {α : Type u} {β : Type v} (G : Graph α β)
    [G.Loopless] (r : ℝ) : G.toSimpleGraph.HasCircularColoring r ↔ G.HasCircularColoring r := by
  classical
  constructor
  · rintro ⟨g, hr2, hadj⟩
    refine ⟨fun x ↦ if hx : x ∈ V(G) then g ⟨x, hx⟩ else 0, hr2, fun e x y hxy ↦ ?_⟩
    simp only [hxy.left_mem, hxy.right_mem, dite_true]
    exact hadj ((G.toSimpleGraph_adj_iff ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩).mpr hxy.adj)
  · rintro ⟨f, hr2, hlink⟩
    refine ⟨fun v ↦ f v.val, hr2, fun u v huv ↦ ?_⟩
    obtain ⟨e, he⟩ := (G.toSimpleGraph_adj_iff u v).mp huv
    exact hlink he

/-- A loopless multigraph is circular colorable iff its underlying simple graph is. -/
theorem isCircularColorable_toSimpleGraph_iff {α : Type u} {β : Type v} (G : Graph α β)
    [G.Loopless] : G.toSimpleGraph.IsCircularColorable ↔ G.IsCircularColorable :=
  exists_congr (G.hasCircularColoring_toSimpleGraph_iff ·)

/-- A loopless multigraph and its underlying simple graph have the same circular chromatic
number. -/
theorem circChromaticNum_toSimpleGraph {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless] :
    G.toSimpleGraph.circChromaticNum = G.circChromaticNum := by
  have hset : {r : ℝ | G.toSimpleGraph.HasCircularColoring r} =
      {r : ℝ | G.HasCircularColoring r} := by
    ext r; exact G.hasCircularColoring_toSimpleGraph_iff r
  rw [SimpleGraph.circChromaticNum_def, circChromaticNum_def, hset]

/-- For a simple multigraph, `Graph.ofSimpleGraphToSimpleGraphIso` preserves `circChromaticNum`. -/
theorem circChromaticNum_ofSimpleGraph_toSimpleGraph {α : Type u} {β : Type v} (G : Graph α β)
    [G.Simple] : (Graph.ofSimpleGraph G.toSimpleGraph).circChromaticNum = G.circChromaticNum :=
  (G.ofSimpleGraphToSimpleGraphIso).circChromaticNum_eq

end Graph

/-! ### 4. Circular Coloring on Signed Multigraphs (`SignedGraph`) -/

namespace SignedGraph

section CircularColoring

variable {α : Type u} {β : Type v} {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {Sg Sg₁ Sg₂ : SignedGraph α β} {r s t : ℝ}

/-- A circular `r`-coloring of a signed multigraph `Sg` is a map `f : α → AddCircle r` with
`2 ≤ r` such that every positive link `e` satisfies `1 ≤ dist (f x) (f y)` and every negative
link `e` satisfies `1 ≤ dist (f x) (antipode r (f y))`. -/
def IsCircularColoring (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) : Prop :=
  2 ≤ r ∧ ∀ ⦃e x y⦄, Sg.graph.IsLink e x y →
    (Sg.sign e = .pos → 1 ≤ dist (f x) (f y)) ∧
      (Sg.sign e = .neg → 1 ≤ dist (f x) (AddCircle.antipode r (f y)))

/-- Definitional unfolding of `SignedGraph.IsCircularColoring`. -/
theorem isCircularColoring_def (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) :
    Sg.IsCircularColoring r f ↔
      2 ≤ r ∧ ∀ ⦃e x y⦄, Sg.graph.IsLink e x y →
        (Sg.sign e = .pos → 1 ≤ dist (f x) (f y)) ∧
          (Sg.sign e = .neg → 1 ≤ dist (f x) (AddCircle.antipode r (f y))) :=
  Iff.rfl

/-- Circular `r`-colorings of `allPos G` coincide with circular `r`-colorings of `G`. -/
theorem isCircularColoring_allPos_iff (G : Graph α β) (r : ℝ) (f : α → AddCircle r) :
    (allPos G).IsCircularColoring r f ↔ G.IsCircularColoring r f := by
  rw [isCircularColoring_def, Graph.isCircularColoring_def]
  refine and_congr_right fun _ ↦ forall₃_congr fun e x y ↦ ?_
  simp only [graph_allPos, sign_allPos, forall_true_left, Graph.Sign.pos_ne_neg,
    IsEmpty.forall_iff, and_true]

/-- Rescaling a signed circular `r`-coloring to period `s ≥ r` preserves validity. -/
theorem IsCircularColoring.scale {f : α → AddCircle r} (hf : Sg.IsCircularColoring r f)
    (hrs : r ≤ s) :
    Sg.IsCircularColoring s (fun x ↦ AddCircle.scale r s (by linarith [hf.1])
      (by linarith [hf.1]) (f x)) := by
  have hr0 : 0 < r := by linarith [hf.1]
  have hs0 : 0 < s := by linarith [hf.1]
  have h1 : 1 ≤ s / r := (one_le_div hr0).mpr hrs
  refine ⟨hf.1.trans hrs, fun e x y hxy ↦ ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩⟩
  · rw [AddCircle.dist_scale hr0 hs0]
    nlinarith [(hf.2 hxy).1 hpos]
  · rw [← AddCircle.scale_antipode r s hr0 hs0, AddCircle.dist_scale hr0 hs0]
    nlinarith [(hf.2 hxy).2 hneg]

/-- A signed multigraph `Sg` has a circular `r`-coloring if some `f : α → AddCircle r` satisfies
`Sg.IsCircularColoring r f`. -/
def HasCircularColoring (Sg : SignedGraph α β) (r : ℝ) : Prop :=
  ∃ f : α → AddCircle r, Sg.IsCircularColoring r f

/-- Definitional unfolding of `SignedGraph.HasCircularColoring`. -/
theorem hasCircularColoring_def (Sg : SignedGraph α β) (r : ℝ) :
    Sg.HasCircularColoring r ↔ ∃ f : α → AddCircle r, Sg.IsCircularColoring r f := Iff.rfl

/-- Any `r` admitting a circular `r`-coloring of `Sg` satisfies `2 ≤ r`. -/
theorem HasCircularColoring.two_le (h : Sg.HasCircularColoring r) : 2 ≤ r :=
  h.choose_spec.1

/-- `allPos G` has a circular `r`-coloring iff `G` does. -/
@[simp]
theorem hasCircularColoring_allPos (G : Graph α β) (r : ℝ) :
    (allPos G).HasCircularColoring r ↔ G.HasCircularColoring r :=
  exists_congr fun f ↦ isCircularColoring_allPos_iff G r f

/-- Monotonicity of `SignedGraph.HasCircularColoring` in `r`. -/
theorem HasCircularColoring.mono (hrs : r ≤ s) (h : Sg.HasCircularColoring r) :
    Sg.HasCircularColoring s :=
  ⟨_, h.choose_spec.scale hrs⟩

/-- A signed multigraph `Sg` is circular colorable if it admits a circular `r`-coloring for some
`r`. -/
def IsCircularColorable (Sg : SignedGraph α β) : Prop :=
  ∃ r : ℝ, Sg.HasCircularColoring r

/-- Definitional unfolding of `SignedGraph.IsCircularColorable`. -/
theorem isCircularColorable_def (Sg : SignedGraph α β) :
    Sg.IsCircularColorable ↔ ∃ r : ℝ, Sg.HasCircularColoring r := Iff.rfl

/-- `allPos G` is circular colorable iff `G` is. -/
@[simp]
theorem isCircularColorable_allPos (G : Graph α β) :
    (allPos G).IsCircularColorable ↔ G.IsCircularColorable := by
  simp only [isCircularColorable_def, Graph.isCircularColorable_def, hasCircularColoring_allPos]

/-- The circular chromatic number `χ_c(Sg)` of a signed multigraph `Sg`. -/
noncomputable def circChromaticNum (Sg : SignedGraph α β) : ℝ :=
  sInf {r : ℝ | Sg.HasCircularColoring r}

/-- Definitional unfolding of `SignedGraph.circChromaticNum`. -/
theorem circChromaticNum_def (Sg : SignedGraph α β) :
    Sg.circChromaticNum = sInf {r : ℝ | Sg.HasCircularColoring r} := rfl

private theorem bddBelow_hasCircularColoring (Sg : SignedGraph α β) :
    BddBelow {r : ℝ | Sg.HasCircularColoring r} :=
  ⟨2, fun _ hr ↦ hr.two_le⟩

/-- The circular chromatic number of `allPos G` equals `G.circChromaticNum`. -/
@[simp]
theorem circChromaticNum_allPos (G : Graph α β) :
    (allPos G).circChromaticNum = G.circChromaticNum := by
  simp only [circChromaticNum_def, Graph.circChromaticNum_def, hasCircularColoring_allPos]

/-- Every all-negative signed multigraph has circular chromatic number `2`. -/
@[simp]
theorem circChromaticNum_allNeg (G : Graph α β) :
    (allNeg G).circChromaticNum = 2 := by
  have h2 : (allNeg G).HasCircularColoring 2 := by
    refine ⟨fun _ ↦ 0, le_rfl, fun e x y _ ↦ ⟨fun hp ↦ ?_, fun _ ↦ ?_⟩⟩
    · exact absurd hp (by simp [Graph.Sign.neg_ne_pos])
    · dsimp only
      rw [AddCircle.antipode_def, zero_add, dist_zero_left, AddCircle.norm_half_period_eq]
      norm_num
  exact le_antisymm (csInf_le (bddBelow_hasCircularColoring _) h2)
    (le_csInf ⟨2, h2⟩ fun _ hr ↦ hr.two_le)

/-- Every circular colorable signed multigraph satisfies `2 ≤ Sg.circChromaticNum`. -/
theorem two_le_circChromaticNum (hcol : Sg.IsCircularColorable) : 2 ≤ Sg.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ hr.two_le

/-- If `Sg.HasCircularColoring r`, then `Sg.circChromaticNum ≤ r`. -/
theorem circChromaticNum_le_of_hasCircularColoring (h : Sg.HasCircularColoring r) :
    Sg.circChromaticNum ≤ r :=
  csInf_le (bddBelow_hasCircularColoring Sg) h

/-- If `Sg` is circular colorable and `Sg.circChromaticNum < r`, then `Sg.HasCircularColoring r`.
-/
theorem hasCircularColoring_of_circChromaticNum_lt (hcol : Sg.IsCircularColorable)
    (hlt : Sg.circChromaticNum < r) : Sg.HasCircularColoring r := by
  obtain ⟨s, hs, hsr⟩ := (csInf_lt_iff (bddBelow_hasCircularColoring Sg) hcol).mp hlt
  exact hs.mono hsr.le

/-- Lower bound criterion for `SignedGraph.circChromaticNum`. -/
theorem le_circChromaticNum_of_forall_not_hasCircularColoring (hcol : Sg.IsCircularColorable)
    (h : ∀ r < t, ¬ Sg.HasCircularColoring r) : t ≤ Sg.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ not_lt.mp fun hlt ↦ h _ hlt hr

/-- Pullback of circular `r`-colorings along a signed multigraph homomorphism `φ : Sg₁.Hom Sg₂`,
extending `f` by `0` outside `V(Sg₁.graph)`. -/
theorem Hom.hasCircularColoring {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (φ : Sg₁.Hom Sg₂) (h : Sg₂.HasCircularColoring r) : Sg₁.HasCircularColoring r := by
  classical
  obtain ⟨f, hf2, hflink⟩ := h
  refine ⟨fun x ↦ if hx : x ∈ V(Sg₁.graph) then f (φ.toGraphHom.vertexFun ⟨x, hx⟩) else 0,
    hf2, fun e x y hxy ↦ ?_⟩
  simp only [hxy.left_mem, hxy.right_mem, dite_true]
  have hlink2 := hflink (φ.toGraphHom.map_isLink hxy)
  rw [φ.map_sign ⟨e, hxy.edge_mem⟩] at hlink2
  exact hlink2

/-- Signed multigraph homomorphisms reflect circular colorability. -/
theorem Hom.isCircularColorable {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (φ : Sg₁.Hom Sg₂) (h : Sg₂.IsCircularColorable) : Sg₁.IsCircularColorable :=
  ⟨h.choose, φ.hasCircularColoring h.choose_spec⟩

/-- Homomorphism monotonicity for `SignedGraph.circChromaticNum`, guarded by
`Sg₂.IsCircularColorable`. -/
theorem Hom.circChromaticNum_le {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (φ : Sg₁.Hom Sg₂) (hcol : Sg₂.IsCircularColorable) :
    Sg₁.circChromaticNum ≤ Sg₂.circChromaticNum :=
  le_csInf hcol fun _ hr ↦ Sg₁.circChromaticNum_le_of_hasCircularColoring (φ.hasCircularColoring hr)

/-- Signed subgraphs inherit circular `r`-colorings. -/
theorem IsSignedSubgraph.hasCircularColoring (hsub : Sg₁.IsSignedSubgraph Sg₂)
    (h : Sg₂.HasCircularColoring r) : Sg₁.HasCircularColoring r :=
  (Hom.ofIsSignedSubgraph hsub).hasCircularColoring h

/-- Signed subgraphs inherit circular colorability. -/
theorem IsSignedSubgraph.isCircularColorable (hsub : Sg₁.IsSignedSubgraph Sg₂)
    (h : Sg₂.IsCircularColorable) : Sg₁.IsCircularColorable :=
  (Hom.ofIsSignedSubgraph hsub).isCircularColorable h

/-- Signed subgraph monotonicity for `circChromaticNum`, guarded by `Sg₂.IsCircularColorable`. -/
theorem IsSignedSubgraph.circChromaticNum_le (hsub : Sg₁.IsSignedSubgraph Sg₂)
    (hcol : Sg₂.IsCircularColorable) : Sg₁.circChromaticNum ≤ Sg₂.circChromaticNum :=
  (Hom.ofIsSignedSubgraph hsub).circChromaticNum_le hcol

/-- Signed multigraph isomorphisms preserve circular `r`-colorability. -/
theorem Iso.hasCircularColoring_iff {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (Φ : Sg₁.Iso Sg₂) (r : ℝ) : Sg₁.HasCircularColoring r ↔ Sg₂.HasCircularColoring r :=
  ⟨fun h ↦ Φ.symm.toHom.hasCircularColoring h, fun h ↦ Φ.toHom.hasCircularColoring h⟩

/-- Signed multigraph isomorphisms preserve circular colorability. -/
theorem Iso.isCircularColorable_iff {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (Φ : Sg₁.Iso Sg₂) : Sg₁.IsCircularColorable ↔ Sg₂.IsCircularColorable :=
  exists_congr (Φ.hasCircularColoring_iff ·)

/-- Signed multigraph isomorphisms preserve `circChromaticNum`. -/
theorem Iso.circChromaticNum_eq {Sg₁ : SignedGraph α₁ β₁} {Sg₂ : SignedGraph α₂ β₂}
    (Φ : Sg₁.Iso Sg₂) : Sg₁.circChromaticNum = Sg₂.circChromaticNum := by
  have hset : {r : ℝ | Sg₁.HasCircularColoring r} = {r : ℝ | Sg₂.HasCircularColoring r} := by
    ext r; exact Φ.hasCircularColoring_iff r
  rw [circChromaticNum_def, circChromaticNum_def, hset]

/-- Switching a circular `r`-coloring `f` along `X` by applying `antipode r` on `X` produces a
circular `r`-coloring of `Sg.switch X`. -/
theorem IsCircularColoring.switch {f : α → AddCircle r} (hf : Sg.IsCircularColoring r f)
    (X : Set α) [DecidablePred (· ∈ X)] :
    (Sg.switch X).IsCircularColoring r
      (fun x ↦ if x ∈ X then AddCircle.antipode r (f x) else f x) := by
  refine ⟨hf.1, fun e x y hxy ↦ ?_⟩
  rw [graph_switch] at hxy
  rw [Sg.sign_switch_of_isLink hxy]
  have hlink := hf.2 hxy
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · simp only [hx, hy, iff_self, ite_true]
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · rw [AddCircle.dist_antipode_antipode]; exact hlink.1 hpos
    · rw [AddCircle.antipode_antipode, dist_comm, AddCircle.dist_antipode_comm]
      exact hlink.2 hneg
  · simp only [hx, hy, true_iff, ite_true, ite_false]
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · have hs : Sg.sign e = .neg := by
        cases h : Sg.sign e
        · rw [h, Graph.Sign.neg_pos] at hpos; exact absurd hpos Graph.Sign.neg_ne_pos
        · rfl
      rw [dist_comm, AddCircle.dist_antipode_comm]
      exact hlink.2 hs
    · have hs : Sg.sign e = .pos := by
        cases h : Sg.sign e
        · rfl
        · rw [h, Graph.Sign.neg_neg] at hneg; exact absurd hneg Graph.Sign.pos_ne_neg
      rw [AddCircle.dist_antipode_antipode]
      exact hlink.1 hs
  · simp only [hx, hy, false_iff, not_true_eq_false, ite_false, ite_true]
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · have hs : Sg.sign e = .neg := by
        cases h : Sg.sign e
        · rw [h, Graph.Sign.neg_pos] at hpos; exact absurd hpos Graph.Sign.neg_ne_pos
        · rfl
      exact hlink.2 hs
    · have hs : Sg.sign e = .pos := by
        cases h : Sg.sign e
        · rfl
        · rw [h, Graph.Sign.neg_neg] at hneg; exact absurd hneg Graph.Sign.pos_ne_neg
      rw [AddCircle.antipode_antipode]
      exact hlink.1 hs
  · simp only [hx, hy, iff_self, ite_true, ite_false]
    exact hlink

/-- Switching preserves circular `r`-colorability. -/
@[simp]
theorem hasCircularColoring_switch_iff (Sg : SignedGraph α β) (X : Set α) (r : ℝ) :
    (Sg.switch X).HasCircularColoring r ↔ Sg.HasCircularColoring r := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨_, hf.switch X⟩⟩
  have h := hf.switch X
  rw [switch_idem] at h
  exact ⟨_, h⟩

/-- Switching preserves circular colorability. -/
@[simp]
theorem isCircularColorable_switch_iff (Sg : SignedGraph α β) (X : Set α) :
    (Sg.switch X).IsCircularColorable ↔ Sg.IsCircularColorable := by
  simp only [isCircularColorable_def, hasCircularColoring_switch_iff]

/-- Switching leaves `circChromaticNum` invariant. -/
@[simp]
theorem circChromaticNum_switch (Sg : SignedGraph α β) (X : Set α) :
    (Sg.switch X).circChromaticNum = Sg.circChromaticNum := by
  simp only [circChromaticNum_def, hasCircularColoring_switch_iff]

/-- Switching equivalent signed multigraphs have the same circular `r`-colorings. -/
theorem SwitchingEquiv.hasCircularColoring_iff (h : Sg₁.SwitchingEquiv Sg₂) (r : ℝ) :
    Sg₁.HasCircularColoring r ↔ Sg₂.HasCircularColoring r := by
  obtain ⟨X, hG, hsign⟩ := h
  exact (Sg₁.hasCircularColoring_switch_iff X r).symm.trans
    ((SwitchingEquiv.isoOfEq hG hsign).hasCircularColoring_iff r)

/-- Switching equivalent signed multigraphs are simultaneously circular colorable. -/
theorem SwitchingEquiv.isCircularColorable_iff (h : Sg₁.SwitchingEquiv Sg₂) :
    Sg₁.IsCircularColorable ↔ Sg₂.IsCircularColorable :=
  exists_congr (h.hasCircularColoring_iff ·)

/-- Switching equivalent signed multigraphs have the same circular chromatic number. -/
theorem SwitchingEquiv.circChromaticNum_eq (h : Sg₁.SwitchingEquiv Sg₂) :
    Sg₁.circChromaticNum = Sg₂.circChromaticNum := by
  obtain ⟨X, hG, hsign⟩ := h
  exact (Sg₁.circChromaticNum_switch X).symm.trans
    (SwitchingEquiv.isoOfEq hG hsign).circChromaticNum_eq

/-- Every balanced signed multigraph has circular chromatic number equal to that of its underlying
multigraph. -/
theorem IsBalanced.circChromaticNum_eq_graph {Sg : SignedGraph α β} (hbal : Sg.IsBalanced) :
    Sg.circChromaticNum = Sg.graph.circChromaticNum :=
  ((Sg.isBalanced_iff_switchingEquiv_allPos).mp hbal).circChromaticNum_eq.trans
    (circChromaticNum_allPos Sg.graph)

/-- Lifting a circular `r`-coloring of `Sg.graph` via `[0, r)` representatives yields a signed
circular `(2 * r)`-coloring of `Sg`. -/
theorem hasCircularColoring_two_mul_of_graph {Sg : SignedGraph α β} {r : ℝ}
    (h : Sg.graph.HasCircularColoring r) : Sg.HasCircularColoring (2 * r) := by
  obtain ⟨f, hr2, hlink⟩ := h
  let g : α → AddCircle (2 * r) := fun x ↦
    (AddCircle.repIco r (by linarith) (f x) : AddCircle (2 * r))
  refine ⟨g, by linarith, fun e x y hxy ↦ ?_⟩
  obtain ⟨hpos, hneg⟩ := AddCircle.dist_coe_repIco_double hr2 (hlink hxy)
  exact ⟨fun _ ↦ hpos, fun _ ↦ hneg⟩

/-- If the underlying multigraph `Sg.graph` is circular colorable, then so is `Sg`. -/
theorem isCircularColorable_of_graph {Sg : SignedGraph α β} (h : Sg.graph.IsCircularColorable) :
    Sg.IsCircularColorable :=
  ⟨2 * h.choose, hasCircularColoring_two_mul_of_graph h.choose_spec⟩

/-- **Universal bound**: `Sg.circChromaticNum ≤ 2 * Sg.graph.circChromaticNum` whenever `Sg.graph`
is circular colorable. -/
theorem circChromaticNum_le_two_mul (Sg : SignedGraph α β) (hcol : Sg.graph.IsCircularColorable) :
    Sg.circChromaticNum ≤ 2 * Sg.graph.circChromaticNum := by
  have hle : Sg.circChromaticNum / 2 ≤ Sg.graph.circChromaticNum := by
    refine le_csInf hcol fun r hr ↦ ?_
    have h2r := Sg.circChromaticNum_le_of_hasCircularColoring
      (hasCircularColoring_two_mul_of_graph hr)
    linarith
  linarith

/-- Every finite-vertex loopless signed multigraph is circular colorable. -/
theorem isCircularColorable_of_finite_loopless (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    [Sg.graph.Loopless] : Sg.IsCircularColorable :=
  isCircularColorable_of_graph Sg.graph.isCircularColorable_of_finite_loopless

/-- Upper bound `Sg.circChromaticNum ≤ 2 * |V(Sg.graph)|` on nonempty finite-vertex loopless signed
multigraphs. -/
theorem circChromaticNum_le_two_mul_card (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    [Nonempty V(Sg.graph)] [Sg.graph.Loopless] :
    Sg.circChromaticNum ≤ 2 * (Nat.card V(Sg.graph) : ℝ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.card_pos (α := V(Sg.graph)))) with h1 | h2
  · have hss : Subsingleton V(Sg.graph) := by
      have hequiv : V(Sg.graph) ≃ Fin 1 := Finite.equivFinOfCardEq h1.symm
      exact hequiv.subsingleton
    have h2col : Sg.HasCircularColoring 2 := by
      refine ⟨fun _ ↦ 0, le_rfl, fun e x y hxy ↦ ?_⟩
      have hxy_eq : x = y := congrArg Subtype.val
        (@Subsingleton.elim V(Sg.graph) hss ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩)
      exact (Sg.graph.not_isLoopAt e x (hxy_eq ▸ hxy)).elim
    have hle2 := Sg.circChromaticNum_le_of_hasCircularColoring h2col
    have hcard : (Nat.card V(Sg.graph) : ℝ) = 1 := by exact_mod_cast h1.symm
    linarith
  · have hmax : Sg.graph.circChromaticNum ≤ (Nat.card V(Sg.graph) : ℝ) := by
      have hle := Sg.graph.circChromaticNum_le_max_two_card
      rwa [max_eq_right (by exact_mod_cast (by omega : 2 ≤ Nat.card V(Sg.graph)))] at hle
    exact (Sg.circChromaticNum_le_two_mul
      Sg.graph.isCircularColorable_of_finite_loopless).trans (by linarith)

/-- Upper bound `(digonGraph G).circChromaticNum ≤ 2 * G.circChromaticNum`. -/
theorem circChromaticNum_digonGraph_le (G : Graph α β) (hcol : G.IsCircularColorable) :
    (digonGraph G).circChromaticNum ≤ 2 * G.circChromaticNum := by
  have hcol_d : (digonGraph G).graph.IsCircularColorable := by
    obtain ⟨r, f, hf2, hlink⟩ := hcol
    exact ⟨r, f, hf2, fun e x y hxy ↦ hlink ((digonGraph_isLink G e x y).mp hxy)⟩
  have hle_graph : (digonGraph G).graph.circChromaticNum ≤ G.circChromaticNum := by
    refine le_csInf hcol fun r ⟨f, hf2, hlink⟩ ↦ ?_
    exact (digonGraph G).graph.circChromaticNum_le_of_hasCircularColoring
      ⟨f, hf2, fun e x y hxy ↦ hlink ((digonGraph_isLink G e x y).mp hxy)⟩
  exact ((digonGraph G).circChromaticNum_le_two_mul hcol_d).trans (by linarith)

/-- **Digon theorem**: if `G` is circular colorable and has at least one edge, then
`(digonGraph G).circChromaticNum = 2 * G.circChromaticNum`. -/
theorem circChromaticNum_digonGraph (G : Graph α β) (hcol : G.IsCircularColorable)
    (hE : E(G).Nonempty) : (digonGraph G).circChromaticNum = 2 * G.circChromaticNum := by
  refine le_antisymm (circChromaticNum_digonGraph_le G hcol) ?_
  have hcol_d : (digonGraph G).IsCircularColorable := by
    obtain ⟨r, hr⟩ := hcol
    exact ⟨2 * r, hasCircularColoring_two_mul_of_graph (Sg := digonGraph G)
      ⟨hr.choose, hr.choose_spec.1, fun e x y hxy ↦
        hr.choose_spec.2 ((digonGraph_isLink G e x y).mp hxy)⟩⟩
  refine le_csInf hcol_d fun r ⟨f, hr2, hlink⟩ ↦ ?_
  have hr0 : 0 < r := by linarith
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨x₀, y₀, hx₀y₀⟩ := G.exists_isLink_of_mem_edgeSet he₀
  have hpos0 : 1 ≤ dist (f x₀) (f y₀) :=
    (hlink ((digonGraph_isLink G (e₀, .pos) x₀ y₀).mpr hx₀y₀)).1
      (sign_digonGraph G (e₀, .pos))
  have hneg0 : 1 ≤ dist (f x₀) (AddCircle.antipode r (f y₀)) :=
    (hlink ((digonGraph_isLink G (e₀, .neg) x₀ y₀).mpr hx₀y₀)).2
      (sign_digonGraph G (e₀, .neg))
  rw [AddCircle.dist_antipode_right hr0] at hneg0
  have hr4 : 4 ≤ r := by linarith
  have hg : G.IsCircularColoring (r / 2) (fun v ↦ AddCircle.halfQuot r (f v)) := by
    refine ⟨by linarith, fun e x y hxy ↦ ?_⟩
    have hpos : 1 ≤ dist (f x) (f y) :=
      (hlink ((digonGraph_isLink G (e, .pos) x y).mpr hxy)).1 (sign_digonGraph G (e, .pos))
    have hneg : 1 ≤ dist (f x) (AddCircle.antipode r (f y)) :=
      (hlink ((digonGraph_isLink G (e, .neg) x y).mpr hxy)).2 (sign_digonGraph G (e, .neg))
    rw [AddCircle.dist_antipode_right hr0] at hneg
    rw [AddCircle.dist_halfQuot hr0, le_min_iff]
    exact ⟨hpos, hneg⟩
  have hle_half := G.circChromaticNum_le_of_hasCircularColoring ⟨_, hg⟩
  linarith

/-! ### 5. Concrete Triangle Witnesses on `K₃` -/

section ConcreteWitnesses

/-- The all-positive triangle `allPos K₃` has circular chromatic number `3`. -/
theorem circChromaticNum_allPos_completeGraph_three :
    (allPos (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))).circChromaticNum = 3 := by
  rw [circChromaticNum_allPos, SimpleGraph.circChromaticNum_ofSimpleGraph]
  simpa using SimpleGraph.completeGraph_circChromaticNum (n := 3) (by decide)

/-- `SignedGraph.balancedTriangle` is switching equivalent to `allPos K₃`, hence has circular
chromatic number `3`. -/
theorem circChromaticNum_balancedTriangle : balancedTriangle.circChromaticNum = 3 := by
  have hbal := isBalanced_balancedTriangle.circChromaticNum_eq_graph
  rw [hbal]
  have hk3 : balancedTriangle.graph = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)) := rfl
  rw [hk3, SimpleGraph.circChromaticNum_ofSimpleGraph]
  simpa using SimpleGraph.completeGraph_circChromaticNum (n := 3) (by decide)

/-- `SignedGraph.weaklyNegTriangle` has circular chromatic number `2`, witnessed by mapping
`0, 2 ↦ 0` and `1 ↦ 1` in `AddCircle 2`. -/
theorem circChromaticNum_weaklyNegTriangle : weaklyNegTriangle.circChromaticNum = 2 := by
  let f : Fin 3 → AddCircle (2 : ℝ) := fun i ↦ if i = 1 then ((1 : ℝ) : AddCircle (2 : ℝ)) else 0
  have hf : weaklyNegTriangle.IsCircularColoring 2 f := by
    have hgraph :
        weaklyNegTriangle.graph =
          Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)) := rfl
    have hsign :
        ∀ e : Sym2 (Fin 3), weaklyNegTriangle.sign e = if e = s(0, 2) then .neg else .pos :=
      fun _ ↦ rfl
    refine ⟨le_rfl, fun e x y hxy ↦ ?_⟩
    have hlink : e = s(x, y) ∧ ¬e.IsDiag := by
      rw [hgraph] at hxy
      simpa [Graph.ofSimpleGraph_isLink] using hxy
    have h1norm : ‖((1 : ℝ) : AddCircle (2 : ℝ))‖ = 1 := by
      simpa using AddCircle.norm_half_period_eq (p := (2 : ℝ))
    have hdist01 : dist (0 : AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)) = 1 := by
      rw [dist_zero_left, h1norm]
    have hdist10 : dist ((1 : ℝ) : AddCircle (2 : ℝ)) (0 : AddCircle (2 : ℝ)) = 1 := by
      rw [dist_zero_right, h1norm]
    have hant0 : AddCircle.antipode (2 : ℝ) 0 = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
      rw [AddCircle.antipode_def, zero_add]; norm_num
    rcases hlink with ⟨rfl, hne⟩
    fin_cases x <;> fin_cases y
    · simp at hne
    · refine ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩
      · simpa [f] using hdist01.ge
      · rw [hsign] at hn; simp at hn
    · refine ⟨fun hp ↦ ?_, fun _ ↦ ?_⟩
      · rw [hsign] at hp; simp at hp
      · simpa [f, hant0] using hdist01.ge
    · refine ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩
      · simpa [f] using hdist10.ge
      · rw [hsign] at hn; simp at hn
    · simp at hne
    · refine ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩
      · simpa [f] using hdist10.ge
      · rw [hsign] at hn; simp at hn
    · refine ⟨fun hp ↦ ?_, fun _ ↦ ?_⟩
      · rw [hsign] at hp; simp at hp
      · simpa [f, hant0] using hdist01.ge
    · refine ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩
      · simpa [f] using hdist01.ge
      · rw [hsign] at hn; simp at hn
    · simp at hne
  exact le_antisymm (circChromaticNum_le_of_hasCircularColoring ⟨f, hf⟩)
    (two_le_circChromaticNum ⟨2, f, hf⟩)

/-- `SignedGraph.allNegTriangle` has circular chromatic number `2`. -/
theorem circChromaticNum_allNegTriangle : allNegTriangle.circChromaticNum = 2 := by
  change (allNeg (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))).circChromaticNum = 2
  exact circChromaticNum_allNeg _

/-- The signed digon graph of `K₃` has circular chromatic number `6`. -/
theorem circChromaticNum_digonGraph_completeGraph_three :
    (digonGraph (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))).circChromaticNum =
      6 := by
  have hcol : (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))).IsCircularColorable := by
    rw [SimpleGraph.isCircularColorable_ofSimpleGraph]
    have hc3 : (SimpleGraph.completeGraph (Fin 3)).Colorable 3 := by
      simpa using (SimpleGraph.completeGraph (Fin 3)).selfColoring.colorable
    exact ⟨3, by simpa using hc3.hasCircularColoring (by decide : 2 ≤ 3)⟩
  have hE : E(Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))).Nonempty :=
    ⟨s(0, 1), by simp [Graph.edgeSet_ofSimpleGraph]⟩
  rw [circChromaticNum_digonGraph _ hcol hE, SimpleGraph.circChromaticNum_ofSimpleGraph]
  have hk3 : (SimpleGraph.completeGraph (Fin 3)).circChromaticNum = 3 := by
    simpa using SimpleGraph.completeGraph_circChromaticNum (n := 3) (by decide)
  rw [hk3]
  norm_num

end ConcreteWitnesses

end CircularColoring

end SignedGraph
