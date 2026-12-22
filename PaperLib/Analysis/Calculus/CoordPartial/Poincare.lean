/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.Calculus.CoordPartial.Basic

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré Lemma and Multiplicative Log-Potentials on Open Convex Boxes

This module proves the $N$-dimensional rectangular Poincaré lemma for closed $C^1$ 1-forms on open
convex coordinate boxes $U = \prod_{i=0}^{N-1} I_i \subseteq \mathbb{R}^N$ under standard Lean
axioms, both via the explicit coordinate-axis path-integral potential `boxPotential` and via
`exists_potential_of_closed_box`, together with multiplicative log-potential existence
`exists_pos_potential_of_closed_box`.

## Main definitions

* `CoordPartial.boxSegmentPoint`: intermediate point along the coordinate-axis path from `x₀` to
  `x`, agreeing with `x` below `k`, `t` at `k`, and `x₀` above `k`.
* `CoordPartial.boxPotential`: explicit rectangular path-integral potential anchored at `x₀`.
* `CoordPartial.quadForm3`: explicit closed quadratic 1-form on `Fin 3 → ℝ` used in non-vacuity
  witnesses.

## Main results

* `CoordPartial.boxPotential_coordPartial_eq_sub`: fundamental theorem of calculus along coordinate
  segments, expressing `G x - G x₀` as `boxPotential (fun i ↦ coordPartial G i) x₀ x` for any `C¹`
  map `G` on an open convex box.
* `CoordPartial.contDiffOn_boxPotential`, `CoordPartial.hasFDerivAt_boxPotential`,
  `CoordPartial.coordPartial_boxPotential`: `C²` regularity, Fréchet derivative, and coordinate
  partial derivatives of `boxPotential F x₀`.
* `CoordPartial.exists_potential_hasFDerivAt_of_closed_box`,
  `CoordPartial.exists_potential_of_closed_box`: existence of a `C²` potential `G` on an open
  convex box `Set.univ.pi I` with prescribed value `G x₀ = c₀` and `coordPartial G i x = F i x`
  (and Fréchet derivative `coordLinearMap (fun i ↦ F i x)`).
* `CoordPartial.exists_pos_potential_of_closed_box`,
  `CoordPartial.exists_pos_potential_div_of_closed_box`,
  `CoordPartial.exists_pos_potential_with_value_of_closed_box`: existence of strictly positive `C²`
  solutions `h` to `coordPartial h i x = a i x * h x` (equivalently
  `coordPartial h i x / h x = a i x`) for a closed `C¹` scalar 1-form `a` on an open convex box.
* `CoordPartial.boxPotential_quadForm3_witness`, `CoordPartial.expLogPotential_witness`,
  `CoordPartial.not_exists_potential_of_nonclosed_box`: non-vacuity and sharpness witnesses.

## References

* W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw–Hill, 1976, Theorem 10.39
  (Poincaré lemma on convex open sets).
* M. Spivak, *Calculus on Manifolds*, W. A. Benjamin, 1965, Chapter 4 (Poincaré's lemma).
* Adam Doliwa, *Bäcklund transformations as integrable discretization. The geometric approach*,
  arXiv:2308.15959 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace CoordPartial

/-! ### 1. Explicit Coordinate-Path Potential and Fundamental Theorem Along Segments -/

section BoxPotential

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intermediate point along the coordinate-axis path from `x₀` to `x`: agrees with `x` on
indices `< k`, equals `t` at index `k`, and agrees with `x₀` on indices `> k`. -/
@[expose]
def boxSegmentPoint (x₀ x : Fin N → ℝ) (k : Fin N) (t : ℝ) : Fin N → ℝ :=
  fun j ↦ if j < k then x j else if j = k then t else x₀ j

@[simp]
theorem boxSegmentPoint_apply_lt {x₀ x : Fin N → ℝ} {k j : Fin N} (h : j < k) (t : ℝ) :
    boxSegmentPoint x₀ x k t j = x j := by
  simp [boxSegmentPoint, h]

@[simp]
theorem boxSegmentPoint_apply_self (x₀ x : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    boxSegmentPoint x₀ x k t k = t := by
  simp [boxSegmentPoint]

@[simp]
theorem boxSegmentPoint_apply_gt {x₀ x : Fin N → ℝ} {k j : Fin N} (h : k < j) (t : ℝ) :
    boxSegmentPoint x₀ x k t j = x₀ j := by
  have h1 : ¬ j < k := not_lt.mpr h.le
  have h2 : j ≠ k := h.ne'
  simp [boxSegmentPoint, h1, h2]

/-- Explicit rectangular path-integral potential of `F : Fin N → (Fin N → ℝ) → E` anchored at
`x₀`, obtained by integrating each component `F k` along the `k`-th coordinate segment from `x₀`
to `x`. -/
@[expose]
noncomputable def boxPotential (F : Fin N → (Fin N → ℝ) → E) (x₀ x : Fin N → ℝ) : E :=
  ∑ k : Fin N, ∫ t in x₀ k..x k, F k (boxSegmentPoint x₀ x k t)

/-- Definitional unfolding of `boxPotential`. -/
theorem boxPotential_def (F : Fin N → (Fin N → ℝ) → E) (x₀ x : Fin N → ℝ) :
    boxPotential F x₀ x = ∑ k : Fin N, ∫ t in x₀ k..x k, F k (boxSegmentPoint x₀ x k t) := rfl

/-- The rectangular path-integral potential vanishes at its anchor point `x₀`. -/
@[simp]
theorem boxPotential_self (F : Fin N → (Fin N → ℝ) → E) (x₀ : Fin N → ℝ) :
    boxPotential F x₀ x₀ = 0 := by
  simp [boxPotential_def]

private def boxVertex (x₀ x : Fin N → ℝ) (m : ℕ) : Fin N → ℝ :=
  fun j ↦ if (j : ℕ) < m then x j else x₀ j

private lemma boxVertex_mem {I : Fin N → Set ℝ} {x₀ x : Fin N → ℝ}
    (hx₀ : x₀ ∈ Set.univ.pi I) (hx : x ∈ Set.univ.pi I) (m : ℕ) :
    boxVertex x₀ x m ∈ Set.univ.pi I := by
  intro j _
  by_cases hj : (j : ℕ) < m
  · simpa [boxVertex, hj] using hx j (Set.mem_univ j)
  · simpa [boxVertex, hj] using hx₀ j (Set.mem_univ j)

private lemma boxSegmentPoint_eq_update_boxVertex (x₀ x : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    boxSegmentPoint x₀ x k t = Function.update (boxVertex x₀ x k) k t := by
  ext j
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hjk : (j : ℕ) < k := hlt
    simp [boxSegmentPoint_apply_lt hlt, Function.update_of_ne hlt.ne, boxVertex, hjk]
  · simp
  · have hjk : ¬ ((j : ℕ) < k) := not_lt.mpr hgt.le
    simp [boxSegmentPoint_apply_gt hgt, Function.update_of_ne hgt.ne', boxVertex, hjk]

private lemma update_boxVertex_self (x₀ x : Fin N → ℝ) (k : Fin N) :
    Function.update (boxVertex x₀ x k) k (x k) = boxVertex x₀ x (k + 1) := by
  ext j
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have h1 : (j : ℕ) < k := hlt
    have h2 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
    simp [Function.update_of_ne hlt.ne, boxVertex, h1, h2]
  · simp [boxVertex]
  · have h1 : ¬ ((j : ℕ) < k) := not_lt.mpr hgt.le
    have h2 : ¬ ((j : ℕ) < k + 1) := not_lt.mpr (Nat.succ_le_of_lt hgt)
    simp [Function.update_of_ne hgt.ne', boxVertex, h1, h2]

private lemma update_boxVertex_base (x₀ x : Fin N → ℝ) (k : Fin N) :
    Function.update (boxVertex x₀ x k) k (x₀ k) = boxVertex x₀ x k := by
  ext j
  by_cases hj : j = k
  · subst hj
    simp [boxVertex]
  · simp [Function.update_of_ne hj]

/-- **Fundamental theorem of calculus along coordinate segments**: for any `C¹` map `G` on an open
convex box `Set.univ.pi I` and any `x₀, x ∈ Set.univ.pi I`, the rectangular path integral of the
coordinate partial derivatives of `G` from `x₀` to `x` equals `G x - G x₀`. -/
theorem boxPotential_coordPartial_eq_sub [CompleteSpace E] {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i)) {G : (Fin N → ℝ) → E}
    (hG : ContDiffOn ℝ 1 G (Set.univ.pi I))
    {x₀ x : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I) (hx : x ∈ Set.univ.pi I) :
    boxPotential (fun k ↦ coordPartial G k) x₀ x = G x - G x₀ := by
  have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).1
  have hterm : ∀ k : Fin N,
      (∫ t in x₀ k..x k, coordPartial G k (boxSegmentPoint x₀ x k t)) =
        G (boxVertex x₀ x (k + 1)) - G (boxVertex x₀ x k) := by
    intro k
    have hseg_mem : ∀ t ∈ Set.uIcc (x₀ k) (x k),
        Function.update (boxVertex x₀ x k) k t ∈ Set.univ.pi I := by
      intro t ht j _
      by_cases hj : j = k
      · subst hj
        simpa using (hI j).2.ordConnected.uIcc_subset
          (hx₀ j (Set.mem_univ j)) (hx j (Set.mem_univ j)) ht
      · simpa [Function.update_of_ne hj] using boxVertex_mem hx₀ hx k j (Set.mem_univ j)
    have hderiv : ∀ t ∈ Set.uIcc (x₀ k) (x k),
        HasDerivAt (fun s ↦ G (Function.update (boxVertex x₀ x k) k s))
          (coordPartial G k (boxSegmentPoint x₀ x k t)) t := by
      intro t ht
      have hdt := (hG.differentiableAt_update hU le_rfl (hseg_mem t ht) k).hasDerivAt
      rw [boxSegmentPoint_eq_update_boxVertex]
      simpa [coordPartial_def] using hdt
    have hint : IntervalIntegrable (fun t ↦ coordPartial G k (boxSegmentPoint x₀ x k t))
        volume (x₀ k) (x k) := by
      have hG1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) G (Set.univ.pi I) := by simpa using hG
      have hcont_part : ContinuousOn (coordPartial G k) (Set.univ.pi I) :=
        (hG1.coordPartial hU k).continuousOn
      have hcont_seg : Continuous (fun t : ℝ ↦ boxSegmentPoint x₀ x k t) := by
        simp_rw [boxSegmentPoint_eq_update_boxVertex]
        exact continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_update (boxVertex x₀ x k) k t).continuousAt
      refine (hcont_part.comp hcont_seg.continuousOn fun t ht ↦ ?_).intervalIntegrable
      rw [boxSegmentPoint_eq_update_boxVertex]
      exact hseg_mem t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      update_boxVertex_self, update_boxVertex_base]
  rw [boxPotential_def]
  simp_rw [hterm]
  have hsum : (∑ k : Fin N, (G (boxVertex x₀ x (k + 1)) - G (boxVertex x₀ x k))) =
      ∑ k ∈ Finset.range N, (G (boxVertex x₀ x (k + 1)) - G (boxVertex x₀ x k)) := by
    refine Fin.sum_univ_eq_sum_range (fun k ↦ G (boxVertex x₀ x (k + 1)) - G (boxVertex x₀ x k)) N
  rw [hsum, Finset.sum_range_sub (fun k ↦ G (boxVertex x₀ x k)) N]
  have hv0 : boxVertex x₀ x 0 = x₀ := by
    ext j
    simp [boxVertex]
  have hvN : boxVertex x₀ x N = x := by
    ext j
    simp [boxVertex, j.isLt]
  rw [hv0, hvN]

end BoxPotential

/-! ### 2. Rectangular Poincaré Lemma on Open Convex Boxes -/

section PoincareBox

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exists_global_primitive_of_closed_box {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (F i) j x = coordPartial (F j) i x) :
    ∃ g : (Fin N → ℝ) → E, ContDiffOn ℝ 2 g (Set.univ.pi I) ∧
      (∀ i, ∀ x ∈ Set.univ.pi I, coordPartial g i x = F i x) ∧
      (∀ x ∈ Set.univ.pi I, HasFDerivAt g (coordLinearMap (fun i ↦ F i x)) x) := by
  let U : Set (Fin N → ℝ) := Set.univ.pi I
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).1
  have hU_conv : Convex ℝ U := convex_pi fun i _ ↦ (hI i).2
  let form : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] E := fun x ↦ coordLinearMap (fun i ↦ F i x)
  have hform_cd : ContDiffOn ℝ 1 form U := ContDiffOn.coordLinearMap hF
  have hform_diff : DifferentiableOn ℝ form U := hform_cd.differentiableOn one_ne_zero
  have hform_eval : ∀ a ∈ U, ∀ u v : Fin N → ℝ,
      fderiv ℝ form a v u = ∑ i : Fin N, ∑ j : Fin N, (u i * v j) • coordPartial (F i) j a := by
    intro a ha u v
    have hform_at : DifferentiableAt ℝ form a := hform_diff.differentiableAt (hU_open.mem_nhds ha)
    have hfd1 : HasFDerivAt (fun y ↦ form y u)
        ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ form a)) a :=
      (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp a hform_at.hasFDerivAt
    have hfd2 : HasFDerivAt (fun y ↦ form y u)
        (∑ i : Fin N, u i • coordLinearMap (fun j ↦ coordPartial (F i) j a)) a := by
      have heq : (fun y ↦ form y u) = fun y ↦ ∑ i : Fin N, u i • F i y := by
        ext y
        simp [form, coordLinearMap_apply]
      rw [heq]
      exact HasFDerivAt.fun_sum fun i _ ↦
        ((hF i).hasFDerivAt_of_coordPartial hU_open ha).const_smul (u i)
    have huniq := congrArg (fun L : (Fin N → ℝ) →L[ℝ] E ↦ L v) (hfd1.unique hfd2)
    simpa [coordLinearMap_apply, Finset.smul_sum, smul_smul] using huniq
  have hform_symm : ∀ a ∈ U, ∀ u v : Fin N → ℝ, fderiv ℝ form a u v = fderiv ℝ form a v u := by
    intro a ha u v
    rw [hform_eval a ha v u, hform_eval a ha u v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (v j) (u i), hclosed j i a ha]
  obtain ⟨g, hg⟩ :=
    hU_conv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU_open hform_diff hform_symm
  refine ⟨g, ?_, ?_, hg⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
    refine ⟨fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hform_cd.congr fun x hx ↦ (hg x hx).fderiv
  · intro i x hx
    rw [(hg x hx).coordPartial_eq]
    simp [form]

private lemma boxPotential_eq_sub_primitive {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (F i) j x = coordPartial (F j) i x) :
    ∃ g : (Fin N → ℝ) → E, ContDiffOn ℝ 2 g (Set.univ.pi I) ∧
      EqOn (boxPotential F x₀) (fun x ↦ g x - g x₀) (Set.univ.pi I) ∧
      ∀ x ∈ Set.univ.pi I, HasFDerivAt g (coordLinearMap (fun i ↦ F i x)) x := by
  obtain ⟨g, hg_cd, hg_part, hg_fd⟩ :=
    exists_global_primitive_of_closed_box (E := E) hI hF hclosed
  refine ⟨g, hg_cd, fun x hx ↦ ?_, hg_fd⟩
  have hsub := boxPotential_coordPartial_eq_sub hI (hg_cd.of_le (by norm_num)) hx₀ hx
  have hcongr : boxPotential F x₀ x = boxPotential (fun k ↦ coordPartial g k) x₀ x := by
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
    have hseg : boxSegmentPoint x₀ x k t ∈ Set.univ.pi I := by
      intro j _
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · simpa [boxSegmentPoint_apply_lt hlt] using hx j (Set.mem_univ j)
      · simpa using (hI j).2.ordConnected.uIcc_subset
          (hx₀ j (Set.mem_univ j)) (hx j (Set.mem_univ j)) ht
      · simpa [boxSegmentPoint_apply_gt hgt] using hx₀ j (Set.mem_univ j)
    exact (hg_part k (boxSegmentPoint x₀ x k t) hseg).symm
  exact hcongr.trans hsub

/-- On an open convex box `Set.univ.pi I`, the explicit rectangular path-integral potential
`boxPotential F x₀` of a closed `C¹` 1-form `F` is `C²` on `Set.univ.pi I`. -/
theorem contDiffOn_boxPotential {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (F i) j x = coordPartial (F j) i x) :
    ContDiffOn ℝ 2 (boxPotential F x₀) (Set.univ.pi I) := by
  obtain ⟨_, hg_cd, heq, _⟩ := boxPotential_eq_sub_primitive hI hx₀ hF hclosed
  exact (hg_cd.sub contDiffOn_const).congr heq

/-- On an open convex box `Set.univ.pi I`, the explicit rectangular path-integral potential
`boxPotential F x₀` of a closed `C¹` 1-form `F` has Fréchet derivative
`coordLinearMap (fun i ↦ F i x)` at every `x ∈ Set.univ.pi I`. -/
theorem hasFDerivAt_boxPotential {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (F i) j x = coordPartial (F j) i x)
    {x : Fin N → ℝ} (hx : x ∈ Set.univ.pi I) :
    HasFDerivAt (boxPotential F x₀) (coordLinearMap (fun i ↦ F i x)) x := by
  have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).1
  obtain ⟨g, _, heq, hg_fd⟩ := boxPotential_eq_sub_primitive hI hx₀ hF hclosed
  refine ((hg_fd x hx).sub_const (g x₀)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact heq hy

/-- On an open convex box `Set.univ.pi I`, the `i`-th coordinate partial derivative of
`boxPotential F x₀` for a closed `C¹` 1-form `F` equals `F i x`. -/
theorem coordPartial_boxPotential {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (F i) j x = coordPartial (F j) i x)
    (i : Fin N) {x : Fin N → ℝ} (hx : x ∈ Set.univ.pi I) :
    coordPartial (boxPotential F x₀) i x = F i x := by
  rw [(hasFDerivAt_boxPotential hI hx₀ hF hclosed hx).coordPartial_eq]
  simp

/-- **Rectangular Poincaré lemma on open convex boxes (with Fréchet derivative)**: if
`U = Set.univ.pi I` is an open convex box containing `x₀` and `F : Fin N → (Fin N → ℝ) → E` is a
closed `C¹` 1-form on `U` (`coordPartial (F i) j x = coordPartial (F j) i x`), then for any
`c₀ : E` there exists a `C²` potential `G` on `U` with `G x₀ = c₀`,
`coordPartial G i x = F i x`, and `HasFDerivAt G (coordLinearMap (fun i ↦ F i x)) x` on `U`. -/
theorem exists_potential_hasFDerivAt_of_closed_box {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I) (c₀ : E)
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (F i) j x = coordPartial (F j) i x) :
    ∃ G : (Fin N → ℝ) → E, ContDiffOn ℝ 2 G (Set.univ.pi I) ∧
      G x₀ = c₀ ∧
      (∀ i, ∀ x ∈ Set.univ.pi I, coordPartial G i x = F i x) ∧
      (∀ x ∈ Set.univ.pi I, HasFDerivAt G (coordLinearMap (fun i ↦ F i x)) x) := by
  refine ⟨fun x ↦ c₀ + boxPotential F x₀ x,
    contDiffOn_const.add (contDiffOn_boxPotential hI hx₀ hF hclosed),
    by simp,
    fun i x hx ↦ ?_,
    fun x hx ↦ (hasFDerivAt_boxPotential hI hx₀ hF hclosed hx).const_add c₀⟩
  exact (hasFDerivAt_boxPotential hI hx₀ hF hclosed hx).const_add c₀ |>.coordPartial_eq.trans
    (by simp)

/-- **Rectangular Poincaré lemma on open convex boxes**: every closed `C¹` 1-form
`F : Fin N → (Fin N → ℝ) → E` on an open convex box `Set.univ.pi I` admits a `C²`
potential `G` on `Set.univ.pi I` taking any prescribed value `c₀` at `x₀ ∈ Set.univ.pi I`. -/
theorem exists_potential_of_closed_box {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I) (c₀ : E)
    {F : Fin N → (Fin N → ℝ) → E} (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (F i) j x = coordPartial (F j) i x) :
    ∃ G : (Fin N → ℝ) → E, ContDiffOn ℝ 2 G (Set.univ.pi I) ∧
      G x₀ = c₀ ∧
      ∀ i, ∀ x ∈ Set.univ.pi I, coordPartial G i x = F i x := by
  obtain ⟨G, hcd, h0, hpart, _⟩ :=
    exists_potential_hasFDerivAt_of_closed_box (E := E) hI hx₀ c₀ hF hclosed
  exact ⟨G, hcd, h0, hpart⟩

end PoincareBox

/-! ### 3. Multiplicative Log-Potentials on Open Convex Boxes -/

section MultiplicativePotential

/-- **Multiplicative log-potential existence on open convex boxes**: given a closed `C¹` scalar
1-form `a : Fin N → (Fin N → ℝ) → ℝ` on an open convex box `Set.univ.pi I`, there exists a
strictly positive `C²` function `h : (Fin N → ℝ) → ℝ` on `Set.univ.pi I` solving
`coordPartial h i x = a i x * h x` for all `i` and `x ∈ Set.univ.pi I`. -/
theorem exists_pos_potential_of_closed_box {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {a : Fin N → (Fin N → ℝ) → ℝ}
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (a i) j x = coordPartial (a j) i x) :
    ∃ h : (Fin N → ℝ) → ℝ, ContDiffOn ℝ 2 h (Set.univ.pi I) ∧
      (∀ x ∈ Set.univ.pi I, 0 < h x) ∧
      ∀ i, ∀ x ∈ Set.univ.pi I, coordPartial h i x = a i x * h x := by
  rcases (Set.univ.pi I).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · refine ⟨fun _ ↦ 1, contDiffOn_const, ?_, ?_⟩ <;> simp [hemp]
  · obtain ⟨G, hG_cd, _, hG_part⟩ := exists_potential_of_closed_box hI hx₀ (0 : ℝ) ha hclosed
    have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).1
    refine ⟨fun x ↦ Real.exp (G x), hG_cd.exp, fun x _ ↦ Real.exp_pos (G x), fun i x hx ↦ ?_⟩
    have hG_diff : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i) :=
      (hG_cd.of_le (by norm_num)).differentiableAt_update hU le_rfl hx i
    rw [coordPartial_comp_scalar Real.differentiableAt_exp hG_diff, Real.deriv_exp,
      hG_part i x hx, mul_comm]

/-- Logarithmic-derivative quotient form of `exists_pos_potential_of_closed_box`: produces a
strictly positive `C²` function `h` on `Set.univ.pi I` satisfying both
`coordPartial h i x = a i x * h x` and `coordPartial h i x / h x = a i x`. -/
theorem exists_pos_potential_div_of_closed_box {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {a : Fin N → (Fin N → ℝ) → ℝ}
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (a i) j x = coordPartial (a j) i x) :
    ∃ h : (Fin N → ℝ) → ℝ, ContDiffOn ℝ 2 h (Set.univ.pi I) ∧
      (∀ x ∈ Set.univ.pi I, 0 < h x) ∧
      (∀ i, ∀ x ∈ Set.univ.pi I, coordPartial h i x = a i x * h x) ∧
      ∀ i, ∀ x ∈ Set.univ.pi I, coordPartial h i x / h x = a i x := by
  obtain ⟨h, hh_cd, hh_pos, hh_eq⟩ := exists_pos_potential_of_closed_box hI ha hclosed
  refine ⟨h, hh_cd, hh_pos, hh_eq, fun i x hx ↦ ?_⟩
  rw [hh_eq i x hx, mul_div_cancel_right₀ _ (hh_pos x hx).ne']

/-- Pointed form of `exists_pos_potential_of_closed_box` prescribing a positive value `h x₀ = c₀`
at `x₀ ∈ Set.univ.pi I`. -/
theorem exists_pos_potential_with_value_of_closed_box {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {a : Fin N → (Fin N → ℝ) → ℝ}
    (ha : ∀ i, ContDiffOn ℝ 1 (a i) (Set.univ.pi I))
    (hclosed : ∀ i j, ∀ x ∈ Set.univ.pi I, coordPartial (a i) j x = coordPartial (a j) i x) :
    ∃ h : (Fin N → ℝ) → ℝ, ContDiffOn ℝ 2 h (Set.univ.pi I) ∧
      h x₀ = c₀ ∧
      (∀ x ∈ Set.univ.pi I, 0 < h x) ∧
      (∀ i, ∀ x ∈ Set.univ.pi I, coordPartial h i x = a i x * h x) ∧
      ∀ i, ∀ x ∈ Set.univ.pi I, coordPartial h i x / h x = a i x := by
  obtain ⟨G, hG_cd, hG_x₀, hG_part⟩ := exists_potential_of_closed_box hI hx₀ (0 : ℝ) ha hclosed
  have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).1
  have hmul : ∀ i, ∀ x ∈ Set.univ.pi I,
      coordPartial (fun y ↦ c₀ * Real.exp (G y)) i x = a i x * (c₀ * Real.exp (G x)) := by
    intro i x hx
    have hG_diff : DifferentiableAt ℝ (fun t ↦ G (Function.update x i t)) (x i) :=
      (hG_cd.of_le (by norm_num)).differentiableAt_update hU le_rfl hx i
    have hexp_diff : DifferentiableAt ℝ (fun t ↦ Real.exp (G (Function.update x i t))) (x i) :=
      Real.differentiableAt_exp.comp (x i) hG_diff
    rw [coordPartial_mul (differentiableAt_const c₀) hexp_diff, coordPartial_const, zero_mul,
      zero_add, coordPartial_comp_scalar Real.differentiableAt_exp hG_diff, Real.deriv_exp,
      hG_part i x hx]
    ring
  refine ⟨fun x ↦ c₀ * Real.exp (G x), contDiffOn_const.mul hG_cd.exp,
    by simp [hG_x₀], fun x _ ↦ mul_pos hc₀ (Real.exp_pos (G x)), hmul, fun i x hx ↦ ?_⟩
  rw [hmul i x hx, mul_div_cancel_right₀ _ (mul_pos hc₀ (Real.exp_pos (G x))).ne']

end MultiplicativePotential

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Exact quadratic 1-form on `Fin 3 → ℝ`:
`(2 x₀ + 3 x₁) dx₀ + (3 x₀ - 2 x₂) dx₁ + (-2 x₁ + 10 x₂) dx₂`. -/
@[expose]
def quadForm3 : Fin 3 → (Fin 3 → ℝ) → ℝ
  | 0, x => 2 * x 0 + 3 * x 1
  | 1, x => 3 * x 0 - 2 * x 2
  | 2, x => -2 * x 1 + 10 * x 2

/-- Closedness witness: `quadForm3` satisfies `∂ⱼ (quadForm3 i)(x) = ∂ᵢ (quadForm3 j)(x)` for all
`i, j : Fin 3` and `x : Fin 3 → ℝ`. -/
theorem quadForm3_closed (i j : Fin 3) (x : Fin 3 → ℝ) :
    coordPartial (quadForm3 i) j x = coordPartial (quadForm3 j) i x := by
  have heq : ∀ k, quadForm3 k = coordPartial quadWitness3 k := by
    intro k
    fin_cases k
    · exact (funext coordPartial_quadWitness3_zero).symm
    · exact (funext coordPartial_quadWitness3_one).symm
    · exact (funext coordPartial_quadWitness3_two).symm
  rw [heq i, heq j]
  exact coordPartial_comm isOpen_univ (contDiff_quadWitness3.contDiffOn) (Set.mem_univ x) i j

/-- Explicit potential witness: `boxPotential quadForm3 0 x = quadWitness3 x`. -/
theorem boxPotential_quadForm3_witness (x : Fin 3 → ℝ) :
    boxPotential quadForm3 0 x = quadWitness3 x := by
  have hI : ∀ _ : Fin 3, IsOpen (Set.univ : Set ℝ) ∧ Convex ℝ (Set.univ : Set ℝ) :=
    fun _ ↦ ⟨isOpen_univ, convex_univ⟩
  have hsub := boxPotential_coordPartial_eq_sub hI
    (contDiff_quadWitness3.of_le (by norm_num)).contDiffOn
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) (x₀ := 0) (x := x)
  have h0 : quadWitness3 0 = 0 := by
    rw [quadWitness3_apply]
    norm_num
  have hform : (fun k : Fin 3 ↦ coordPartial quadWitness3 k) = quadForm3 := by
    ext k y
    fin_cases k
    · exact coordPartial_quadWitness3_zero y
    · exact coordPartial_quadWitness3_one y
    · exact coordPartial_quadWitness3_two y
  rw [h0, sub_zero, hform] at hsub
  exact hsub

/-- Non-vacuous multiplicative log-potential witness on `Fin 2 → ℝ`: for `a i x = 2 * x i`, the
positive `C²` function `h x = Real.exp (x 0 ^ 2 + x 1 ^ 2)` satisfies `0 < h x` and
`coordPartial h i x = a i x * h x` for all `i` and `x`. -/
theorem expLogPotential_witness (i : Fin 2) (x : Fin 2 → ℝ) :
    let h : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.exp (y 0 ^ 2 + y 1 ^ 2)
    0 < h x ∧ coordPartial h i x = (2 * x i) * h x := by
  dsimp only
  refine ⟨Real.exp_pos _, ?_⟩
  have hg_cd : ContDiff ℝ 1 (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2) := by fun_prop
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update x i t 0 ^ 2 +
      Function.update x i t 1 ^ 2) (x i) :=
    hg_cd.contDiffOn.differentiableAt_update isOpen_univ le_rfl (Set.mem_univ x) i
  rw [coordPartial_comp_scalar Real.differentiableAt_exp hg, Real.deriv_exp]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + x 1 ^ 2) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)
    have heq : (fun t : ℝ ↦ Function.update x 0 t 0 ^ 2 + Function.update x 0 t 1 ^ 2) =
        fun t : ℝ ↦ t ^ 2 + x 1 ^ 2 := by
      ext t
      simp
    rw [coordPartial_def, heq, hd.deriv]
    ring
  · have hd : HasDerivAt (fun t : ℝ ↦ x 0 ^ 2 + t ^ 2) (2 * x 1) (x 1) := by
      convert (hasDerivAt_const (x 1) (x 0 ^ 2)).fun_add (hasDerivAt_pow 2 (x 1)) using 1
      ring
    have heq : (fun t : ℝ ↦ Function.update x 1 t 0 ^ 2 + Function.update x 1 t 1 ^ 2) =
        fun t : ℝ ↦ x 0 ^ 2 + t ^ 2 := by
      ext t
      simp
    rw [coordPartial_def, heq, hd.deriv]
    ring

/-- Sharpness witness for `exists_potential_of_closed_box`: on any nonempty open set
`U ⊆ Fin 2 → ℝ`, the non-closed 1-form `x₁ dx₀ + 0 dx₁` admits no `C²` potential `G`
on `U`. -/
theorem not_exists_potential_of_nonclosed_box {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ¬ ∃ G : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ 2 G U ∧
      (∀ x ∈ U, coordPartial G 0 x = x 1) ∧ (∀ x ∈ U, coordPartial G 1 x = 0) := by
  rintro ⟨G, hG, h0, h1⟩
  obtain ⟨x, hx⟩ := hne
  have hsymm := coordPartial_comm hU hG hx 0 1
  rw [coordPartial_congrOn hU hx h0, coordPartial_congrOn hU hx h1] at hsymm
  simp at hsymm

end Witnesses

end CoordPartial
