/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Function
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Extreme Points, Minkowski–Weyl Decomposition, and Concave Minima on Line-Free Polyhedra

This module establishes finiteness of extreme points, recession-cone characterization, the
vertex-plus-recession Minkowski–Weyl decomposition, and Bauer's concave extreme-point minimum
principle for finite-intersection polyhedra `TauCeti.polyhedron f c` in real vector spaces:

1. **Finiteness of extreme points and recession cone**:
   - `Convex.finite_extremePoints_polyhedron`: every polyhedron `TauCeti.polyhedron f c` cut out by
     finitely many linear inequalities (`[Finite ι]`) has finitely many extreme points, proved via
     injectivity of the active-constraint map `TauCeti.activeSet f c` on extreme points.
   - `Convex.mem_recessionCone_polyhedron_iff`: on a nonempty polyhedron `TauCeti.polyhedron f c`,
     a vector `v` belongs to `Set.recessionCone ℝ (TauCeti.polyhedron f c)` if and only if
     `0 ≤ f j v` for every constraint index `j`.
2. **Vertex-plus-recession decomposition for line-free polyhedra**:
   - `Convex.polyhedron_eq_convexHull_extremePoints_add_recessionCone`: in a finite-dimensional
     real vector space, every line-free polyhedron `P = TauCeti.polyhedron f c` (satisfying
     `∀ w, (∀ j, f j w = 0) → w = 0`) decomposes as
     `convexHull ℝ (P.extremePoints ℝ) + (Set.recessionCone ℝ P : Set E)`, proved by strong
     induction on the affine dimension `Module.finrank ℝ (affineSpan ℝ P).direction`.
3. **Concave extreme-point minimum principle**:
   - `ConcaveOn.forall_mem_polyhedron_iff_extremePoints` and
     `ConcaveOn.exists_isMinOn_polyhedron_extremePoints`: a concave function on a nonempty
     line-free finite-dimensional polyhedron that is nondecreasing along recession rays attains its
     global minimum at an extreme point.
4. **Examples and sharpness of hypotheses**:
   - `Convex.nonnegQuadrant_fin2_decomposition`: on the nonnegative quadrant
     $[0, \infty)^2 \subseteq \mathbb{R}^2$, the unique extreme point is $0$ and the linear
     functional $x \mapsto x_0 + 2 x_1$ attains its global minimum at $0$.
   - `Convex.polyhedron_univ_real_not_decomp`: sharpness of the line-freeness hypothesis on
     $\mathbb{R}$ (empty constraint family `Fin 0`), where $\mathrm{ext}(\mathbb{R}) = \emptyset$.
   - `Convex.neg_sq_not_min_at_extremePoint_Ici`: sharpness of the recession-monotonicity
     hypothesis on $[0, \infty) \subseteq \mathbb{R}$ for the concave function $x \mapsto -x^2$.

## Main declarations

* `Convex.finite_extremePoints_polyhedron`
* `Convex.mem_recessionCone_polyhedron_iff`
* `Convex.polyhedron_eq_convexHull_extremePoints_add_recessionCone`
* `ConcaveOn.forall_mem_polyhedron_iff_extremePoints`
* `ConcaveOn.exists_isMinOn_polyhedron_extremePoints`
* `Convex.nonnegQuadrant_fin2_decomposition`
* `Convex.polyhedron_univ_real_not_decomp`
* `Convex.neg_sq_not_min_at_extremePoint_Ici`

## References

* Bai Cui, Ahmed Zamzam, Andrey Bernstein, *Enabling Grid-Aware Market Participation of
  Aggregate Flexible Resources*, arXiv:2207.12685 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Pointwise

namespace Convex

section PolyhedronDecomposition

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every finite-intersection polyhedron `TauCeti.polyhedron f c` has finitely many extreme points,
because the active-constraint map `TauCeti.activeSet f c` is injective on extreme points. -/
theorem finite_extremePoints_polyhedron {ι : Type*} [Finite ι]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    (Set.extremePoints ℝ (TauCeti.polyhedron f c)).Finite := by
  classical
  have hinj : Set.InjOn (TauCeti.activeSet f c) (Set.extremePoints ℝ (TauCeti.polyhedron f c)) := by
    intro x hx y hy hxy
    have hker : ∀ j ∈ TauCeti.activeSet f c x, f j (x - y) = 0 := by
      intro j hj
      have hjy : j ∈ TauCeti.activeSet f c y := hxy ▸ hj
      rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hjy, sub_self]
    exact sub_eq_zero.mp ((TauCeti.mem_extremePoints_polyhedron_iff.mp hx).2 (x - y) hker)
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-- Characterization of the recession cone of a nonempty polyhedron `TauCeti.polyhedron f c`:
`v ∈ Set.recessionCone ℝ (TauCeti.polyhedron f c)` if and only if `0 ≤ f j v` for all `j`. -/
theorem mem_recessionCone_polyhedron_iff {ι : Type*}
    {f : ι → Module.Dual ℝ E} {c : ι → ℝ} (hne : (TauCeti.polyhedron f c).Nonempty) {v : E} :
    v ∈ Set.recessionCone ℝ (TauCeti.polyhedron f c) ↔ ∀ j : ι, 0 ≤ f j v := by
  constructor
  · intro hv j
    obtain ⟨x, hx⟩ := hne
    by_contra hneg
    have hlt : f j v < 0 := lt_of_not_ge hneg
    have hpos : 0 < -f j v := neg_pos.mpr hlt
    let t : ℝ := (f j x - c j + 1) / (-f j v)
    have hxj : c j ≤ f j x := TauCeti.mem_polyhedron.mp hx j
    have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have hle : c j ≤ f j (x + t • v) :=
      TauCeti.mem_polyhedron.mp ((Set.mem_recessionCone.mp hv) x hx t ht) j
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hmul : t * f j v = -(f j x - c j + 1) := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_eq_iff hpos.ne']
      ring
    linarith
  · intro hv
    rw [Set.mem_recessionCone]
    intro x hx t ht
    rw [TauCeti.mem_polyhedron]
    intro j
    rw [map_add, map_smul, smul_eq_mul]
    linarith [TauCeti.mem_polyhedron.mp hx j, mul_nonneg ht (hv j)]

private lemma step_to_active_face {n : ℕ} (f : Fin n → Module.Dual ℝ E) (c : Fin n → ℝ)
    {x w : E} (hx : x ∈ TauCeti.polyhedron f c)
    (hw_act : ∀ j ∈ TauCeti.activeSet f c x, f j w = 0)
    (hpos_ex : ∃ j : Fin n, 0 < f j w) :
    ∃ (j₀ : Fin n) (t : ℝ) (y : E),
      0 < t ∧ c j₀ < f j₀ x ∧ y ∈ TauCeti.polyhedron f c ∧ f j₀ y = c j₀ ∧
        y = x - t • w := by
  classical
  let Jpos : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < f j w
  have hJpos_ne : Jpos.Nonempty := by
    obtain ⟨j, hj⟩ := hpos_ex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let ratio : Fin n → ℝ := fun j ↦ (f j x - c j) / f j w
  obtain ⟨j₀, hj₀_mem, hj₀_le⟩ := Finset.exists_min_image Jpos ratio hJpos_ne
  have hj₀_pos : 0 < f j₀ w := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_lt : c j₀ < f j₀ x := by
    refine lt_of_le_of_ne (TauCeti.mem_polyhedron.mp hx j₀) fun heq ↦ ?_
    have hact : j₀ ∈ TauCeti.activeSet f c x := TauCeti.mem_activeSet.mpr heq.symm
    have hzero := hw_act j₀ hact
    linarith
  let t : ℝ := ratio j₀
  have ht_pos : 0 < t := div_pos (by linarith) hj₀_pos
  let y : E := x - t • w
  refine ⟨j₀, t, y, ht_pos, hj₀_lt, ?_, ?_, rfl⟩
  · rw [TauCeti.mem_polyhedron]
    intro j
    rw [map_sub, map_smul, smul_eq_mul]
    have hxj : c j ≤ f j x := TauCeti.mem_polyhedron.mp hx j
    by_cases hj : 0 < f j w
    · have hj_mem : j ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hle_ratio : t ≤ ratio j := hj₀_le j hj_mem
      have hmul : t * f j w ≤ ratio j * f j w := mul_le_mul_of_nonneg_right hle_ratio hj.le
      have hcancel : ratio j * f j w = f j x - c j := by
        dsimp [ratio]; field_simp [hj.ne']
      linarith
    · have hj_nonpos : f j w ≤ 0 := le_of_not_gt hj
      have hmul : t * f j w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hj_nonpos
      linarith
  · dsimp [y, t, ratio]
    rw [map_sub, map_smul, smul_eq_mul]
    field_simp [hj₀_pos.ne']
    ring

private lemma polyhedron_subset_convexHull_add_recessionCone_aux [Module.Finite ℝ E] :
    ∀ (d : ℕ) {n : ℕ} (f : Fin n → Module.Dual ℝ E) (c : Fin n → ℝ),
      (∀ w : E, (∀ j, f j w = 0) → w = 0) →
      Module.finrank ℝ (affineSpan ℝ (TauCeti.polyhedron f c)).direction ≤ d →
      TauCeti.polyhedron f c ⊆
        convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ) +
          (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n f c hline hdim x hx
    let P := TauCeti.polyhedron f c
    by_cases hx_ext : x ∈ P.extremePoints ℝ
    · exact ⟨x, subset_convexHull ℝ _ hx_ext, 0, (Set.recessionCone ℝ P).zero_mem, add_zero x⟩
    · have hnot : ¬ ∀ w : E, (∀ j ∈ TauCeti.activeSet f c x, f j w = 0) → w = 0 := fun hw ↦
        hx_ext (TauCeti.mem_extremePoints_polyhedron_iff.mpr ⟨hx, hw⟩)
      push Not at hnot
      obtain ⟨w₀, hw₀_act, hw₀_ne⟩ := hnot
      have hnot_zero : ¬ ∀ j : Fin n, f j w₀ = 0 := fun h0 ↦ hw₀_ne (hline w₀ h0)
      push Not at hnot_zero
      obtain ⟨j_wit, hj_wit⟩ := hnot_zero
      obtain ⟨w, hw_act, _, hj_pos⟩ :
          ∃ w : E, (∀ j ∈ TauCeti.activeSet f c x, f j w = 0) ∧ w ≠ 0 ∧
            ∃ j : Fin n, 0 < f j w := by
        rcases lt_or_gt_of_ne hj_wit with hlt | hgt
        · refine ⟨-w₀, fun j hj ↦ ?_, neg_ne_zero.mpr hw₀_ne, j_wit, ?_⟩
          · rw [map_neg, hw₀_act j hj, neg_zero]
          · rw [map_neg]; linarith
        · exact ⟨w₀, hw₀_act, hw₀_ne, j_wit, hgt⟩
      have hstep_face : ∀ (j₀ : Fin n), c j₀ < f j₀ x → ∀ y ∈ P, f j₀ y = c j₀ →
          y ∈ convexHull ℝ (P.extremePoints ℝ) + (Set.recessionCone ℝ P : Set E) := by
        intro j₀ hj₀_lt y hy_mem hy_eq
        let f' : Fin (n + 1) → Module.Dual ℝ E := Fin.snoc f (-f j₀)
        let c' : Fin (n + 1) → ℝ := Fin.snoc c (-c j₀)
        let F : Set E := TauCeti.polyhedron f' c'
        have hF_eq : F = P ∩ {z | f j₀ z = c j₀} := by
          ext z
          simp only [F, TauCeti.mem_polyhedron, Set.mem_inter_iff, Set.mem_ofPred_eq, P]
          constructor
          · intro h
            refine ⟨fun i ↦ ?_, le_antisymm ?_ ?_⟩
            · simpa only [f', c', Fin.snoc_castSucc] using h i.castSucc
            · have hlast := h (Fin.last n)
              simp only [f', c', Fin.snoc_last, LinearMap.neg_apply, neg_le_neg_iff] at hlast
              exact hlast
            · simpa only [f', c', Fin.snoc_castSucc] using h j₀.castSucc
          · rintro ⟨hzP, hzeq⟩
            intro i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [f', c', hzeq]
            · simpa only [f', c', Fin.snoc_castSucc] using hzP j
        have hF_ext : IsExtreme ℝ P F := by
          rw [hF_eq]
          have hsub : {z | {j₀} ⊆ TauCeti.activeSet f c z} = {z | f j₀ z = c j₀} := by
            ext z; simp [TauCeti.mem_activeSet]
          rw [← hsub]
          exact TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet {j₀}
        have hy_F : y ∈ F := by rw [hF_eq]; exact ⟨hy_mem, hy_eq⟩
        have hline' : ∀ u : E, (∀ i : Fin (n + 1), f' i u = 0) → u = 0 :=
          fun u hu ↦ hline u fun j ↦ by simpa [f'] using hu j.castSucc
        have hF_sub_P : F ⊆ P := by rw [hF_eq]; exact Set.inter_subset_left
        have hdir_lt : (affineSpan ℝ F).direction < (affineSpan ℝ P).direction := by
          refine lt_of_le_of_ne (AffineSubspace.direction_le (affineSpan_mono ℝ hF_sub_P)) ?_
          intro heq
          have hy_affP : y ∈ affineSpan ℝ P := subset_affineSpan ℝ P (hF_sub_P hy_F)
          have hy_affF : y ∈ affineSpan ℝ F := subset_affineSpan ℝ F hy_F
          have hx_affP : x ∈ affineSpan ℝ P := subset_affineSpan ℝ P hx
          have hsub_dir : x -ᵥ y ∈ (affineSpan ℝ F).direction := by
            rw [heq]; exact AffineSubspace.vsub_mem_direction hx_affP hy_affP
          have hx_affF : x ∈ affineSpan ℝ F := by
            simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hsub_dir hy_affF
          have hconst : F.EqOn (f j₀).toAffineMap (AffineMap.const ℝ E (c j₀)) := fun z hz ↦ by
            rw [hF_eq] at hz; exact hz.2
          have hx_eq := AffineMap.eqOn_affineSpan hconst hx_affF
          simp only [LinearMap.coe_toAffineMap, AffineMap.const_apply] at hx_eq
          linarith
        have hfin_lt : Module.finrank ℝ (affineSpan ℝ F).direction <
            Module.finrank ℝ (affineSpan ℝ P).direction :=
          Submodule.finrank_lt_finrank_of_lt hdir_lt
        have hIH := ih (Module.finrank ℝ (affineSpan ℝ F).direction)
          (lt_of_lt_of_le hfin_lt hdim) f' c' hline' le_rfl hy_F
        rcases hIH with ⟨v, hv_hull, r, hr_rec, hrfl⟩
        have hv_hull_P : v ∈ convexHull ℝ (P.extremePoints ℝ) :=
          convexHull_mono hF_ext.extremePoints_subset_extremePoints hv_hull
        have hr_rec' : r ∈ Set.recessionCone ℝ (TauCeti.polyhedron f' c') := hr_rec
        have hr_rec_P : r ∈ Set.recessionCone ℝ P := by
          rw [mem_recessionCone_polyhedron_iff ⟨x, hx⟩]
          rw [mem_recessionCone_polyhedron_iff ⟨y, hy_F⟩] at hr_rec'
          intro j
          simpa [f'] using hr_rec' j.castSucc
        exact ⟨v, hv_hull_P, r, hr_rec_P, hrfl⟩
      obtain ⟨j_m, t_m, y_m, ht_m_pos, hlt_m, hy_m_mem, hy_m_eq, hy_m_def⟩ :=
        step_to_active_face f c hx hw_act hj_pos
      have hy_m_decomp := hstep_face j_m hlt_m y_m hy_m_mem hy_m_eq
      by_cases hrec : w ∈ Set.recessionCone ℝ P
      · rcases hy_m_decomp with ⟨v, hv_hull, r, hr_rec, hy_eq⟩
        have hy_eq' : v + r = y_m := hy_eq
        refine ⟨v, hv_hull, r + t_m • w,
          (Set.recessionCone ℝ P).add_mem hr_rec
            ((Set.recessionCone ℝ P).smul_mem' ⟨t_m, ht_m_pos.le⟩ hrec), ?_⟩
        calc
          v + (r + t_m • w) = (v + r) + t_m • w := by abel
          _ = y_m + t_m • w := by rw [hy_eq']
          _ = (x - t_m • w) + t_m • w := by rw [hy_m_def]
          _ = x := sub_add_cancel x (t_m • w)
      · have hnot_all : ¬ ∀ j : Fin n, 0 ≤ f j w := by
          rwa [← mem_recessionCone_polyhedron_iff ⟨x, hx⟩]
        push Not at hnot_all
        obtain ⟨j_n, hj_n_neg⟩ := hnot_all
        have hw_neg_act : ∀ j ∈ TauCeti.activeSet f c x, f j (-w) = 0 := fun j hj ↦ by
          rw [map_neg, hw_act j hj, neg_zero]
        have hj_neg_pos : ∃ j : Fin n, 0 < f j (-w) := ⟨j_n, by rw [map_neg]; linarith⟩
        obtain ⟨j_p, t_p, y_p, ht_p_pos, hlt_p, hy_p_mem, hy_p_eq, hy_p_def⟩ :=
          step_to_active_face f c hx hw_neg_act hj_neg_pos
        have hy_p_decomp := hstep_face j_p hlt_p y_p hy_p_mem hy_p_eq
        have hconv :
            Convex ℝ
              (convexHull ℝ (P.extremePoints ℝ) + (Set.recessionCone ℝ P : Set E)) :=
          (convex_convexHull ℝ _).add (Set.recessionCone ℝ P).convex
        let a : ℝ := t_p / (t_m + t_p)
        let b : ℝ := t_m / (t_m + t_p)
        have hdenom_pos : 0 < t_m + t_p := add_pos ht_m_pos ht_p_pos
        have ha : 0 ≤ a := div_nonneg ht_p_pos.le hdenom_pos.le
        have hb : 0 ≤ b := div_nonneg ht_m_pos.le hdenom_pos.le
        have hab : a + b = 1 := by
          dsimp [a, b]; rw [← add_div, add_comm t_p t_m, div_self hdenom_pos.ne']
        have hx_combo : a • y_m + b • y_p = x := by
          have hcoeff : a * t_m - b * t_p = 0 := by
            dsimp [a, b]; field_simp [hdenom_pos.ne']; ring
          rw [hy_m_def, hy_p_def]
          calc
            a • (x - t_m • w) + b • (x - t_p • (-w))
              = (a + b) • x - (a * t_m - b * t_p) • w := by
                  simp only [smul_neg, sub_eq_add_neg, smul_add, smul_smul, add_smul]
                  module
            _ = (1 : ℝ) • x - (0 : ℝ) • w := by rw [hab, hcoeff]
            _ = x := by simp only [one_smul, zero_smul, sub_zero]
        rw [← hx_combo]
        exact hconv hy_m_decomp hy_p_decomp ha hb hab

/-- **Minkowski–Weyl vertex-plus-recession decomposition for line-free polyhedra**: in a
finite-dimensional real vector space, every polyhedron `P = TauCeti.polyhedron f c` with trivial
lineality (`∀ w, (∀ j, f j w = 0) → w = 0`) equals the Minkowski sum of the convex hull of its
extreme points and its recession cone. -/
theorem polyhedron_eq_convexHull_extremePoints_add_recessionCone {ι : Type*} [Finite ι]
    [Module.Finite ℝ E] (f : ι → Module.Dual ℝ E) (c : ι → ℝ)
    (hline : ∀ w : E, (∀ j : ι, f j w = 0) → w = 0) :
    TauCeti.polyhedron f c =
      convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ) +
        (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f' : Fin n → Module.Dual ℝ E := f ∘ e.symm
  let c' : Fin n → ℝ := c ∘ e.symm
  have hP_eq : TauCeti.polyhedron f c = TauCeti.polyhedron f' c' := by
    ext x
    simp only [TauCeti.mem_polyhedron, f', c', Function.comp_apply]
    exact ⟨fun h j ↦ h (e.symm j), fun h i ↦ by simpa using h (e i)⟩
  have hline' : ∀ w : E, (∀ j : Fin n, f' j w = 0) → w = 0 := fun w hw ↦
    hline w fun i ↦ by simpa [f'] using hw (e i)
  refine Set.Subset.antisymm ?_ ?_
  · rw [hP_eq]
    exact polyhedron_subset_convexHull_add_recessionCone_aux _ f' c' hline' le_rfl
  · rintro _ ⟨v, hv, r, hr, rfl⟩
    have hv_mem : v ∈ TauCeti.polyhedron f c :=
      convexHull_min extremePoints_subset TauCeti.convex_polyhedron hv
    simpa only [one_smul] using (Set.mem_recessionCone.mp hr) v hv_mem 1 zero_le_one

end PolyhedronDecomposition

end Convex

namespace ConcaveOn

section ConcavePolyhedronMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]

/-- **Concave extreme-point minimum principle on line-free polyhedra**: if
`P = TauCeti.polyhedron f c` is line-free in finite dimension, `g : E → ℝ` is concave on `P`, and
`g` is nondecreasing along all recession rays of `P`, then `a ≤ g x` holds on `P` if and only if
`a ≤ g v` holds on `P.extremePoints ℝ`. -/
theorem forall_mem_polyhedron_iff_extremePoints {ι : Type*} [Finite ι]
    {f : ι → Module.Dual ℝ E} {c : ι → ℝ} {g : E → ℝ}
    (hg_conc : ConcaveOn ℝ (TauCeti.polyhedron f c) g)
    (hline : ∀ w : E, (∀ j : ι, f j w = 0) → w = 0)
    (hg_rec : ∀ x ∈ TauCeti.polyhedron f c, ∀ r ∈ Set.recessionCone ℝ (TauCeti.polyhedron f c),
      g x ≤ g (x + r)) (a : ℝ) :
    (∀ x ∈ TauCeti.polyhedron f c, a ≤ g x) ↔
      ∀ v ∈ (TauCeti.polyhedron f c).extremePoints ℝ, a ≤ g v := by
  constructor
  · exact fun h v hv ↦ h v (extremePoints_subset hv)
  · intro hv x hx
    rw [Convex.polyhedron_eq_convexHull_extremePoints_add_recessionCone f c hline] at hx
    rcases hx with ⟨y, hy_hull, r, hr_rec, rfl⟩
    have hy_mem : y ∈ TauCeti.polyhedron f c :=
      convexHull_min extremePoints_subset TauCeti.convex_polyhedron hy_hull
    obtain ⟨v, hv_ext, hvy⟩ := hg_conc.exists_le_of_mem_convexHull extremePoints_subset hy_hull
    exact (hv v hv_ext).trans (hvy.trans (hg_rec y hy_mem r hr_rec))

/-- **Global minimum attainment at an extreme point**: a concave function on a nonempty line-free
finite-dimensional polyhedron that is nondecreasing along recession rays attains its global minimum
on the polyhedron at an extreme point. -/
theorem exists_isMinOn_polyhedron_extremePoints {ι : Type*} [Finite ι]
    {f : ι → Module.Dual ℝ E} {c : ι → ℝ} {g : E → ℝ}
    (hg_conc : ConcaveOn ℝ (TauCeti.polyhedron f c) g)
    (hline : ∀ w : E, (∀ j : ι, f j w = 0) → w = 0)
    (hne : (TauCeti.polyhedron f c).Nonempty)
    (hg_rec : ∀ x ∈ TauCeti.polyhedron f c, ∀ r ∈ Set.recessionCone ℝ (TauCeti.polyhedron f c),
      g x ≤ g (x + r)) :
    ∃ v ∈ (TauCeti.polyhedron f c).extremePoints ℝ, IsMinOn g (TauCeti.polyhedron f c) v := by
  classical
  have hfin : ((TauCeti.polyhedron f c).extremePoints ℝ).Finite :=
    Convex.finite_extremePoints_polyhedron f c
  have hext_ne : ((TauCeti.polyhedron f c).extremePoints ℝ).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨x₀, hx₀⟩ := hne
    have hdec := Convex.polyhedron_eq_convexHull_extremePoints_add_recessionCone f c hline
    rw [h_empty, convexHull_empty, Set.empty_add] at hdec
    rw [hdec] at hx₀
    exact Set.notMem_empty _ hx₀
  have hfs_ne : hfin.toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hext_ne
    exact ⟨x₀, hfin.mem_toFinset.mpr hx₀⟩
  obtain ⟨v, hv_fs, hv_min⟩ := Finset.exists_min_image hfin.toFinset g hfs_ne
  have hv_ext : v ∈ (TauCeti.polyhedron f c).extremePoints ℝ := hfin.mem_toFinset.mp hv_fs
  refine ⟨v, hv_ext, fun x hx ↦ ?_⟩
  exact (hg_conc.forall_mem_polyhedron_iff_extremePoints hline hg_rec (g v)).mpr
    (fun u hu ↦ hv_min u (hfin.mem_toFinset.mpr hu)) x hx

end ConcavePolyhedronMin

end ConcaveOn

namespace Convex

section Examples

/-- On the nonnegative quadrant $[0, \infty)^2 \subseteq \mathbb{R}^2$ cut out by the coordinate
projections, the unique extreme point is `0`, and `x ↦ x 0 + 2 * x 1` attains its global minimum
at `0`. -/
theorem nonnegQuadrant_fin2_decomposition :
    (TauCeti.polyhedron ((fun i ↦ LinearMap.proj i) : Fin 2 → Module.Dual ℝ (Fin 2 → ℝ))
      (0 : Fin 2 → ℝ)).extremePoints ℝ = {0} ∧
      IsMinOn (fun x : Fin 2 → ℝ ↦ x 0 + 2 * x 1)
        (TauCeti.polyhedron ((fun i ↦ LinearMap.proj i) : Fin 2 → Module.Dual ℝ (Fin 2 → ℝ))
          (0 : Fin 2 → ℝ)) 0 := by
  let f : Fin 2 → Module.Dual ℝ (Fin 2 → ℝ) := fun i ↦ LinearMap.proj i
  let c : Fin 2 → ℝ := 0
  change (TauCeti.polyhedron f c).extremePoints ℝ = {0} ∧
    IsMinOn (fun x : Fin 2 → ℝ ↦ x 0 + 2 * x 1) (TauCeti.polyhedron f c) 0
  have h0_mem : (0 : Fin 2 → ℝ) ∈ TauCeti.polyhedron f c := by
    rw [TauCeti.mem_polyhedron]; intro _; exact le_rfl
  refine ⟨Set.Subset.antisymm ?_ ?_, fun x hx ↦ ?_⟩
  · intro x hx
    rw [TauCeti.mem_extremePoints_polyhedron_iff] at hx
    rw [Set.mem_singleton_iff]
    ext i
    by_contra hxi
    have hw0 : ∀ j ∈ TauCeti.activeSet f c x, f j (Pi.single i (1 : ℝ)) = 0 := by
      intro j hj
      rw [TauCeti.mem_activeSet] at hj
      have hne : j ≠ i := fun hji ↦ hxi (hji ▸ hj)
      simp [f, hne]
    have hsingle := congrFun (hx.2 (Pi.single i 1) hw0) i
    simp at hsingle
  · rw [Set.singleton_subset_iff, TauCeti.mem_extremePoints_polyhedron_iff]
    refine ⟨h0_mem, fun w hw ↦ ?_⟩
    ext i
    exact hw i (TauCeti.mem_activeSet.mpr rfl)
  · rw [TauCeti.mem_polyhedron] at hx
    have h0 : 0 ≤ x 0 := hx 0
    have h1 : 0 ≤ x 1 := hx 1
    change (0 : ℝ) + 2 * 0 ≤ x 0 + 2 * x 1
    linarith

/-- Sharpness of line-freeness: on $\mathbb{R}$ cut out by the empty family `Fin 0`, the polyhedron
is `Set.univ` (which contains a full line), its extreme-point set is empty, and the Minkowski sum
`convexHull ℝ (P.extremePoints ℝ) + recessionCone` is empty rather than `P`. -/
theorem polyhedron_univ_real_not_decomp :
    TauCeti.polyhedron (Fin.elim0 : Fin 0 → Module.Dual ℝ ℝ) (Fin.elim0 : Fin 0 → ℝ) =
      Set.univ ∧
      (TauCeti.polyhedron (Fin.elim0 : Fin 0 → Module.Dual ℝ ℝ)
        (Fin.elim0 : Fin 0 → ℝ)).extremePoints ℝ = ∅ ∧
      convexHull ℝ ((TauCeti.polyhedron (Fin.elim0 : Fin 0 → Module.Dual ℝ ℝ)
        (Fin.elim0 : Fin 0 → ℝ)).extremePoints ℝ) +
        (Set.recessionCone ℝ (TauCeti.polyhedron (Fin.elim0 : Fin 0 → Module.Dual ℝ ℝ)
          (Fin.elim0 : Fin 0 → ℝ)) : Set ℝ) ≠
        TauCeti.polyhedron (Fin.elim0 : Fin 0 → Module.Dual ℝ ℝ)
          (Fin.elim0 : Fin 0 → ℝ) := by
  let f : Fin 0 → Module.Dual ℝ ℝ := Fin.elim0
  let c : Fin 0 → ℝ := Fin.elim0
  change TauCeti.polyhedron f c = Set.univ ∧
    (TauCeti.polyhedron f c).extremePoints ℝ = ∅ ∧
    convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ) +
      (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set ℝ) ≠ TauCeti.polyhedron f c
  have huniv : TauCeti.polyhedron f c = Set.univ := by
    ext x; simp [TauCeti.mem_polyhedron]
  have hext : (Set.univ : Set ℝ).extremePoints ℝ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hseg : x ∈ openSegment ℝ (x - 1) (x + 1) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp; ring⟩
    have heq := (mem_extremePoints.mp hx).2 (x - 1) trivial (x + 1) trivial hseg
    linarith [heq.1]
  refine ⟨huniv, by rw [huniv, hext], ?_⟩
  rw [huniv, hext, convexHull_empty, Set.empty_add]
  intro h
  exact Set.notMem_empty (0 : ℝ) (h ▸ trivial)

/-- Sharpness of recession-ray monotonicity: on the line-free ray $[0, \infty) \subseteq
\mathbb{R}$, the concave function $g(x) = -x^2$ satisfies $0 \le g(v)$ at the unique extreme point
$v = 0$, yet fails $0 \le g(x)$ at $x = 2 \in [0, \infty)$ because $g$ decreases along the
recession ray. -/
theorem neg_sq_not_min_at_extremePoint_Ici :
    (∀ w : ℝ, (Fin 1 → (LinearMap.id : Module.Dual ℝ ℝ) w = 0) → w = 0) ∧
      ConcaveOn ℝ (TauCeti.polyhedron ((fun _ ↦ LinearMap.id) : Fin 1 → Module.Dual ℝ ℝ)
        (0 : Fin 1 → ℝ)) (fun x : ℝ ↦ -(x ^ 2)) ∧
      (∀ v ∈ (TauCeti.polyhedron ((fun _ ↦ LinearMap.id) : Fin 1 → Module.Dual ℝ ℝ)
        (0 : Fin 1 → ℝ)).extremePoints ℝ, 0 ≤ -(v ^ 2)) ∧
      ¬ (∀ x ∈ TauCeti.polyhedron ((fun _ ↦ LinearMap.id) : Fin 1 → Module.Dual ℝ ℝ)
        (0 : Fin 1 → ℝ), 0 ≤ -(x ^ 2)) := by
  let f : Fin 1 → Module.Dual ℝ ℝ := fun _ ↦ LinearMap.id
  let c : Fin 1 → ℝ := 0
  change (∀ w : ℝ, (∀ j : Fin 1, f j w = 0) → w = 0) ∧
    ConcaveOn ℝ (TauCeti.polyhedron f c) (fun x : ℝ ↦ -(x ^ 2)) ∧
    (∀ v ∈ (TauCeti.polyhedron f c).extremePoints ℝ, 0 ≤ -(v ^ 2)) ∧
    ¬ (∀ x ∈ TauCeti.polyhedron f c, 0 ≤ -(x ^ 2))
  refine ⟨fun w hw ↦ hw 0, ?_, ?_, ?_⟩
  · refine ⟨TauCeti.convex_polyhedron, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hsq : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
    simp only [smul_eq_mul]
    nlinarith
  · intro v hv
    rw [TauCeti.mem_extremePoints_polyhedron_iff] at hv
    have hv0 : v = 0 := by
      by_contra hne
      have hact : ∀ j ∈ TauCeti.activeSet f c v, f j (1 : ℝ) = 0 := by
        intro j hj
        rw [TauCeti.mem_activeSet] at hj
        exact False.elim (hne hj)
      have h1 : (1 : ℝ) = 0 := hv.2 1 hact
      norm_num at h1
    simp [hv0]
  · intro hall
    have h2 : (2 : ℝ) ∈ TauCeti.polyhedron f c := by
      rw [TauCeti.mem_polyhedron]; intro _; norm_num [f, c]
    have hle := hall 2 h2
    norm_num at hle

end Examples

end Convex
