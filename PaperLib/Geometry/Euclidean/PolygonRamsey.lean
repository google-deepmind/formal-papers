module

public import PaperLib.Geometry.Euclidean.CupCap.Polygon
public import PaperLib.Geometry.Euclidean.ConvexTriangle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Lattice.Nat

/-!
# Planar Convex-Polygon Ramsey Theory and Erdős–Szekeres Lower Bound

This module develops the convex-polygon Ramsey number `EuclideanGeometry.planarPolygonRamsey` in
`EuclideanSpace ℝ (Fin 2)` together with rotational genericity, exact small values for $n \le 4$
(including the Happy Ending Theorem at $n = 4$), the general parabolic height-hierarchy convexity
obstruction theorem, the Erdős–Szekeres (1961) exponential lower bound $2^{n - 2} \le
\mathrm{ES}(n)$, and the canonical Erdős–Szekeres convex polygon conjecture, all proved under
standard Lean axioms:

* **Rotational polygon invariance and generic rotation**: invariance of `IsInPlanarConvexPosition`,
  `HasConvexNGon`, and `IsPolygonFree` under `EuclideanGeometry.planarRotate`, and
  `EuclideanGeometry.exists_planarRotate_isPlanarGeneric_of_inAffineGeneralPosition`.
* **Convex-polygon Ramsey function and upper bounds**: `EuclideanGeometry.planarPolygonRamsey`,
  nonemptiness and upper-boundedness via `EuclideanGeometry.planarCupCapRamsey`, attainment
  `EuclideanGeometry.exists_isPolygonFree_card_eq_planarPolygonRamsey`, and exact evaluations for
  $n \in \{0, 1, 2, 3\}$.
* **Happy Ending Theorem ($n = 4$)**: `EuclideanGeometry.hasConvexNGon_four_of_five_le` (any $5$
  points in affine general position contain a convex quadrilateral) and
  `EuclideanGeometry.planarPolygonRamsey_four`.
* **Parabolic height hierarchy and Erdős–Szekeres lower bound**:
  `EuclideanGeometry.height_hierarchy_of_parabolic_balls`,
  `EuclideanGeometry.isInPlanarConvexPosition_height_hierarchy_card_lt`,
  `EuclideanGeometry.isPlanarGeneric_iUnion_of_parabolic_hierarchy`,
  `EuclideanGeometry.isPolygonFree_of_parabolic_hierarchy`,
  `EuclideanGeometry.erdosSzekeresPolygonLowerBound_block`, and
  `EuclideanGeometry.pow_sub_two_le_planarPolygonRamsey`.
* **Open conjecture**: `EuclideanGeometry.ErdosSzekeresPolygonConjecture` (asserting
  $\mathrm{ES}(n) = 2^{n - 2}$ for all $n \ge 2$).

## Main declarations

* `EuclideanGeometry.isInPlanarConvexPosition_image_planarRotate_iff`,
  `EuclideanGeometry.hasConvexNGon_image_planarRotate_iff`,
  `EuclideanGeometry.isPolygonFree_image_planarRotate_iff`,
  `EuclideanGeometry.exists_planarRotate_isPlanarGeneric_of_inAffineGeneralPosition`.
* `EuclideanGeometry.planarPolygonRamsey`, `EuclideanGeometry.planarPolygonRamsey_def`,
  `EuclideanGeometry.planarPolygonRamsey_set_nonempty`,
  `EuclideanGeometry.planarPolygonRamsey_set_bddAbove`,
  `EuclideanGeometry.planarPolygonRamsey_le_planarCupCapRamsey`,
  `EuclideanGeometry.exists_isPolygonFree_card_eq_planarPolygonRamsey`,
  `EuclideanGeometry.planarPolygonRamsey_zero`, `EuclideanGeometry.planarPolygonRamsey_one`,
  `EuclideanGeometry.planarPolygonRamsey_two`, `EuclideanGeometry.planarPolygonRamsey_three`.
* `EuclideanGeometry.hasConvexNGon_four_of_five_le`, `EuclideanGeometry.planarPolygonRamsey_four`.
* `EuclideanGeometry.height_hierarchy_of_parabolic_balls`,
  `EuclideanGeometry.isInPlanarConvexPosition_height_hierarchy_card_lt`,
  `EuclideanGeometry.isPlanarGeneric_iUnion_of_parabolic_hierarchy`,
  `EuclideanGeometry.isPolygonFree_of_parabolic_hierarchy`,
  `EuclideanGeometry.erdosSzekeresPolygonLowerBound_block`,
  `EuclideanGeometry.pow_sub_two_le_planarPolygonRamsey`.
* `EuclideanGeometry.ErdosSzekeresPolygonConjecture`,
  `EuclideanGeometry.erdosSzekeresPolygonConjecture_def`,
  `EuclideanGeometry.erdosSzekeresPolygonConjecture_iff`.

## References

* Gábor Damásdi, Zichao Dong, Manfred Scheucher, Ji Zeng, *Saturation results around the
  Erdős–Szekeres problem*, arXiv:2312.01223 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open scoped EuclideanSpace

/-! ### Rotational Polygon Invariance and Genericity -/

section PlanarRotation

/-- Planar rotation preserves `IsInPlanarConvexPosition`. -/
@[simp]
theorem isInPlanarConvexPosition_image_planarRotate_iff (θ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsInPlanarConvexPosition (planarRotate θ '' S) ↔ IsInPlanarConvexPosition S := by
  simpa only [show ⇑(planarRotateAffineEquiv θ) = planarRotate θ from
    funext (planarRotateAffineEquiv_apply θ)] using
    isInPlanarConvexPosition_image_affineEquiv_iff (planarRotateAffineEquiv θ) S

/-- Planar rotation preserves `HasConvexNGon`. -/
@[simp]
theorem hasConvexNGon_image_planarRotate_iff (θ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    HasConvexNGon (planarRotate θ '' S) n ↔ HasConvexNGon S n := by
  simpa only [show ⇑(planarRotateAffineEquiv θ) = planarRotate θ from
    funext (planarRotateAffineEquiv_apply θ)] using
    hasConvexNGon_image_affineEquiv_iff (planarRotateAffineEquiv θ) S n

/-- Planar rotation preserves `IsPolygonFree`. -/
@[simp]
theorem isPolygonFree_image_planarRotate_iff (θ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    IsPolygonFree (planarRotate θ '' S) n ↔ IsPolygonFree S n := by
  simpa only [show ⇑(planarRotateAffineEquiv θ) = planarRotate θ from
    funext (planarRotateAffineEquiv_apply θ)] using
    isPolygonFree_image_affineEquiv_iff (planarRotateAffineEquiv θ) S n

/-- Any finite planar set in affine general position can be rotated by some angle
`θ ∈ (-π / 2, π / 2)` (outside a finite bad set) into a planar generic set of the same
cardinality and polygon-freeness status. -/
theorem exists_planarRotate_isPlanarGeneric_of_inAffineGeneralPosition
    [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      IsPlanarGeneric ((P.image (planarRotate θ) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      (P.image (planarRotate θ)).card = P.card ∧
      ∀ n : ℕ,
        IsPolygonFree ((P.image (planarRotate θ) : Finset _) :
          Set (EuclideanSpace ℝ (Fin 2))) n ↔
          IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n := by
  classical
  let bad : Finset ℝ :=
    P.offDiag.image (fun pq ↦ Real.arctan ((pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))
  have hinf : (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) \ (bad : Set ℝ)).Infinite :=
    (Set.Ioo_infinite (by linarith [Real.pi_pos])).sdiff bad.finite_toSet
  obtain ⟨θ, hθ_mem, hθ_not_bad⟩ := hinf.nonempty
  refine ⟨θ, hθ_mem, ⟨?_, ?_⟩, Finset.card_image_of_injective P (planarRotate_injective θ), ?_⟩
  · rw [Finset.coe_image, inAffineGeneralPosition_image_planarRotate_iff]; exact hP
  · rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h0
    by_contra hab
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
    have hdiff : Real.cos θ * (a 0 - b 0) = Real.sin θ * (a 1 - b 1) := by
      simp only [planarRotate_apply_zero] at h0; linarith
    have hy_ne : a 1 - b 1 ≠ 0 := fun hy0 ↦ by
      rw [hy0, mul_zero] at hdiff
      have hx0 : a 0 = b 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcos_pos.ne')
      exact hab (congrArg (planarRotate θ) (ext_fin_two.mpr ⟨hx0, sub_eq_zero.mp hy0⟩))
    have htan : Real.tan θ = (a 0 - b 0) / (a 1 - b 1) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_pos.ne' hy_ne]; linarith
    exact hθ_not_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_coe.mp ha, Finset.mem_coe.mp hb,
        fun h ↦ hab (congrArg (planarRotate θ) h)⟩, Real.arctan_eq_of_tan_eq htan hθ_mem⟩))
  · intro n; rw [Finset.coe_image, isPolygonFree_image_planarRotate_iff]

end PlanarRotation

/-! ### Planar Convex-Polygon Ramsey Number and Upper Bounds -/

section PlanarPolygonRamsey

/-- The **planar convex-polygon Ramsey number** $\mathrm{ES}(n)$: the maximum cardinality of a
finite planar set in affine general position containing no convex $n$-gon. -/
noncomputable def planarPolygonRamsey (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    P.card = m ∧ EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n}

theorem planarPolygonRamsey_def (n : ℕ) :
    planarPolygonRamsey n =
      sSup {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = m ∧ EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n} := by
  rfl

theorem planarPolygonRamsey_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = m ∧ EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n}.Nonempty := by
  refine ⟨0, ∅, Finset.card_empty, ?_, ?_⟩
  · intro _ _ T hT _; have hT0 : T = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hT)
    subst hT0; simp
  · rw [isPolygonFree_iff, hasConvexNGon_iff]; rintro ⟨G, hG, hcard, _⟩
    have hG0 : G = ∅ := Finset.subset_empty.mp (Finset.coe_subset.mp hG)
    subst hG0; simp at hcard; omega

/-- Any finite planar set in affine general position that is $n$-gon-free ($n \ge 2$) has
cardinality at most `planarCupCapRamsey n n`. -/
theorem card_le_planarCupCapRamsey_of_isPolygonFree {n : ℕ} (hn : 2 ≤ n)
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hfree : IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n) :
    P.card ≤ planarCupCapRamsey n n := by
  classical
  obtain ⟨θ, _, hrot_gen, hrot_card, hrot_free⟩ :=
    exists_planarRotate_isPlanarGeneric_of_inAffineGeneralPosition hgen
  let P' := P.image (planarRotate θ)
  have hfree' : IsPolygonFree (P' : Set (EuclideanSpace ℝ (Fin 2))) n := (hrot_free n).mpr hfree
  rw [isPolygonFree_iff] at hfree'
  rw [← hrot_card]
  exact le_csSup (planarCupCapRamsey_set_bddAbove (by omega) (by omega))
    ⟨P', rfl, hrot_gen, fun hcup ↦ hfree' hcup.hasConvexNGon,
      fun hcap ↦ hfree' hcap.hasConvexNGon⟩

theorem planarPolygonRamsey_set_bddAbove {n : ℕ} (hn : 2 ≤ n) :
    BddAbove {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = m ∧ EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n} :=
  ⟨planarCupCapRamsey n n, fun _ ⟨_, hcard, hgen, hfree⟩ ↦
    hcard ▸ card_le_planarCupCapRamsey_of_isPolygonFree hn hgen hfree⟩

/-- Erdős–Szekeres upper bound in terms of the cup–cap Ramsey number: for $n \ge 2$,
`planarPolygonRamsey n ≤ planarCupCapRamsey n n`. -/
theorem planarPolygonRamsey_le_planarCupCapRamsey {n : ℕ} (hn : 2 ≤ n) :
    planarPolygonRamsey n ≤ planarCupCapRamsey n n :=
  csSup_le (planarPolygonRamsey_set_nonempty (by omega))
    (fun _ ⟨_, hcard, hgen, hfree⟩ ↦
      hcard ▸ card_le_planarCupCapRamsey_of_isPolygonFree hn hgen hfree)

/-- Attainment of `planarPolygonRamsey n`: for every $n \ge 1$, there exists a finite planar set
in affine general position of cardinality `planarPolygonRamsey n` avoiding convex $n$-gons. -/
theorem exists_isPolygonFree_card_eq_planarPolygonRamsey {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = planarPolygonRamsey n ∧
      EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine Nat.sSup_mem (planarPolygonRamsey_set_nonempty hn) ⟨0, fun m ⟨P, hcard, _, hfree⟩ ↦ ?_⟩
    rw [isPolygonFree_iff] at hfree; by_contra! hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    exact hfree (hasConvexNGon_one_iff.mpr ⟨x, hx⟩)
  · exact Nat.sSup_mem (planarPolygonRamsey_set_nonempty hn)
      (planarPolygonRamsey_set_bddAbove hn2)

@[simp]
theorem planarPolygonRamsey_zero : planarPolygonRamsey 0 = 0 := by
  have hempty : {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = m ∧ EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) 0} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro P _ _ hfree; rw [isPolygonFree_iff] at hfree; exact hfree (hasConvexNGon_zero _)
  rw [planarPolygonRamsey_def, hempty]; simp

@[simp]
theorem planarPolygonRamsey_one : planarPolygonRamsey 1 = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le (planarPolygonRamsey_set_nonempty le_rfl) ?_)
  rintro m ⟨P, hcard, _, hfree⟩; rw [isPolygonFree_iff] at hfree; by_contra! hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  exact hfree (hasConvexNGon_one_iff.mpr ⟨x, hx⟩)

@[simp]
theorem planarPolygonRamsey_two : planarPolygonRamsey 2 = 1 := by
  apply le_antisymm
  · rw [← planarCupCapRamsey_two_left (by omega : 2 ≤ 2)]
    exact planarPolygonRamsey_le_planarCupCapRamsey (by omega)
  · refine le_csSup (planarPolygonRamsey_set_bddAbove (by omega))
      ⟨{planarPoint 0 0}, by simp, ?_, ?_⟩
    · simpa using (isPlanarGeneric_singleton (planarPoint 0 0)).inAffineGeneralPosition
    · rw [isPolygonFree_iff]; intro h; obtain ⟨p, hp, q, hq, hpq⟩ := hasConvexNGon_two_iff.mp h
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp hq
      exact hpq (hp.trans hq.symm)

@[simp]
theorem planarPolygonRamsey_three : planarPolygonRamsey 3 = 2 := by
  apply le_antisymm
  · refine csSup_le (planarPolygonRamsey_set_nonempty (by omega)) ?_
    rintro m ⟨P, hcard, hgen, hfree⟩; rw [isPolygonFree_iff] at hfree; by_contra! hgt
    exact hfree (hasConvexNGon_three_of_inAffineGeneralPosition hgen (by omega))
  · classical
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := {planarPoint 0 0, planarPoint 1 0}
    refine le_csSup (planarPolygonRamsey_set_bddAbove (by omega))
      ⟨P, Finset.card_pair (by simp), ?_, ?_⟩
    · simpa [P] using (isPlanarGeneric_pair_of_fst_ne (by simp : (planarPoint 0 0) 0 ≠
        (planarPoint 1 0) 0)).inAffineGeneralPosition
    · rw [isPolygonFree_iff, hasConvexNGon_iff]; rintro ⟨G, hGP, hGcard, _⟩
      have hle := Finset.card_le_card (Finset.coe_subset.mp hGP)
      have : P.card = 2 := Finset.card_pair (by simp)
      omega

end PlanarPolygonRamsey

/-! ### The Happy Ending Theorem ($n = 4$) -/

section HappyEnding

private lemma isStrictlyPosConvex_quad_of_signs
    {p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (h01_2 : 0 < stdPlaneOrientation.areaForm (p₁ - p₀) (p₂ - p₀))
    (h01_3 : 0 < stdPlaneOrientation.areaForm (p₁ - p₀) (p₃ - p₀))
    (h12_3 : 0 < stdPlaneOrientation.areaForm (p₂ - p₁) (p₃ - p₁))
    (h12_0 : 0 < stdPlaneOrientation.areaForm (p₂ - p₁) (p₀ - p₁))
    (h23_0 : 0 < stdPlaneOrientation.areaForm (p₃ - p₂) (p₀ - p₂))
    (h23_1 : 0 < stdPlaneOrientation.areaForm (p₃ - p₂) (p₁ - p₂))
    (h30_1 : 0 < stdPlaneOrientation.areaForm (p₀ - p₃) (p₁ - p₃))
    (h30_2 : 0 < stdPlaneOrientation.areaForm (p₀ - p₃) (p₂ - p₃)) :
    HasConvexNGon ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) 4 := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![p₀, p₁, p₂, p₃]⟩
  have hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation := by
    refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
    fin_cases i <;> fin_cases k <;>
      first | exact absurd rfl hki | exact absurd rfl hkr | exact h01_2 | exact h01_3 |
        exact h12_3 | exact h12_0 | exact h23_0 | exact h23_1 | exact h30_1 | exact h30_2
  have hset : poly.vertexSet = ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z; simp only [Polygon.mem_vertexSet_iff, poly, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  rw [← hset]; exact hpoly.hasConvexNGon

private lemma happy_ending_wedge_case
    {u v w x y : EuclideanSpace ℝ (Fin 2)}
    (huxvx : 0 < stdPlaneOrientation.areaForm (u - x) (v - x))
    (hvxwx : 0 < stdPlaneOrientation.areaForm (v - x) (w - x))
    (hwxux : 0 < stdPlaneOrientation.areaForm (w - x) (u - x))
    (huxyx : 0 < stdPlaneOrientation.areaForm (u - x) (y - x))
    (hvxyx : stdPlaneOrientation.areaForm (v - x) (y - x) < 0)
    (hgen : EuclideanSpace.InAffineGeneralPosition
      ({u, v, w, x, y} : Set (EuclideanSpace ℝ (Fin 2))))
    (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) :
    HasConvexNGon ({u, v, w, x, y} : Set (EuclideanSpace ℝ (Fin 2))) 4 := by
  have huvy_ne : stdPlaneOrientation.areaForm (v - u) (y - u) ≠ 0 :=
    (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen u (by simp) v (by simp)
      y (by simp) huv huy hvy
  have hyxw_ne : stdPlaneOrientation.areaForm (y - x) (w - x) ≠ 0 :=
    (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen x (by simp) y (by simp)
      w (by simp) hxy hwx.symm hwy.symm
  have hsub : ∀ p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
      p₀ ∈ ({u, v, w, x, y} : Set _) → p₁ ∈ ({u, v, w, x, y} : Set _) →
      p₂ ∈ ({u, v, w, x, y} : Set _) → p₃ ∈ ({u, v, w, x, y} : Set _) →
      HasConvexNGon ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) 4 →
      HasConvexNGon ({u, v, w, x, y} : Set (EuclideanSpace ℝ (Fin 2))) 4 :=
    fun p₀ p₁ p₂ p₃ hp₀ hp₁ hp₂ hp₃ h ↦ h.mono fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  rcases lt_or_gt_of_ne huvy_ne with huvy_neg | huvy_pos
  · simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at huxvx huxyx hvxyx huvy_neg
    refine hsub u y v x (by simp) (by simp) (by simp) (by simp)
      (isStrictlyPosConvex_quad_of_signs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      · simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; linarith
  · have hind_xuv : AffineIndependent ℝ ![x, u, v] :=
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent x u v).mp huxvx.ne'
    have hy_int : y ∈ interior (convexHull ℝ ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [mem_interior_convexHull_triple_iff_areaForm hind_xuv]
      refine Or.inl ⟨huxvx, huvy_pos, ?_, huxyx⟩
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hvxyx ⊢; linarith
    obtain ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hsum, hy_eq⟩ :=
      exists_pos_barycentric_of_mem_interior_convexHull_triple hind_xuv hy_int
    have hwu_y : 0 < stdPlaneOrientation.areaForm (u - w) (y - w) := by
      have h1 : 0 < stdPlaneOrientation.areaForm (u - w) (x - w) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hwxux ⊢; linarith
      have h2 : 0 < stdPlaneOrientation.areaForm (u - w) (v - w) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at huxvx hvxwx hwxux ⊢
        linarith
      rw [show stdPlaneOrientation.areaForm (u - w) (y - w) =
          t₀ * stdPlaneOrientation.areaForm (u - w) (x - w) +
            t₂ * stdPlaneOrientation.areaForm (u - w) (v - w) by
        subst hy_eq; rw [show t₁ = 1 - t₀ - t₂ by linarith]
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring]; positivity
    have hwv_y : 0 < stdPlaneOrientation.areaForm (w - v) (y - v) := by
      have h1 : 0 < stdPlaneOrientation.areaForm (w - v) (x - v) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hvxwx ⊢; linarith
      have h2 : 0 < stdPlaneOrientation.areaForm (w - v) (u - v) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at huxvx hvxwx hwxux ⊢
        linarith
      rw [show stdPlaneOrientation.areaForm (w - v) (y - v) =
          t₀ * stdPlaneOrientation.areaForm (w - v) (x - v) +
            t₁ * stdPlaneOrientation.areaForm (w - v) (u - v) by
        subst hy_eq; rw [show t₂ = 1 - t₀ - t₁ by linarith]
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring]; positivity
    rcases lt_or_gt_of_ne hyxw_ne with hyxw_neg | hyxw_pos
    · simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hwxux huxyx hyxw_neg hwu_y
      refine hsub y x w u (by simp) (by simp) (by simp) (by simp)
        (isStrictlyPosConvex_quad_of_signs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        · simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; linarith
    · simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hvxwx hvxyx hyxw_pos hwv_y
      refine hsub x y v w (by simp) (by simp) (by simp) (by simp)
        (isStrictlyPosConvex_quad_of_signs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        · simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; linarith

private lemma set_five_rot (a b c d e : EuclideanSpace ℝ (Fin 2)) :
    ({b, c, a, d, e} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c, d, e} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- **Happy Ending Theorem (1933 / Erdős–Szekeres 1935)**: any finite set of at least $5$ planar
points in affine general position contains a convex quadrilateral ($4$-gon). -/
theorem hasConvexNGon_four_of_five_le {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hcard : 5 ≤ P.card) :
    HasConvexNGon (P : Set (EuclideanSpace ℝ (Fin 2))) 4 := by
  classical
  by_cases hconv : IsInPlanarConvexPosition (P : Set (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨G, hGP, hGcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ P.card)
    exact hasConvexNGon_iff.mpr
      ⟨G, Finset.coe_subset.mpr hGP, hGcard, hconv.subset (Finset.coe_subset.mpr hGP)⟩
  · obtain ⟨x, hx, a, ha, b, hb, c, hc, hxa, hxb, hxc, hab, hac, hbc, hint⟩ :=
      (not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple hP).mp hconv
    have h4_le : ({x, a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    have hsdiff_ne : (P \ {x, a, b, c}).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro hempty
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty); omega
    obtain ⟨y, hy_sdiff⟩ := hsdiff_ne
    have hy : y ∈ P := (Finset.mem_sdiff.mp hy_sdiff).1
    have ⟨hyx, hya, hyb, hyc⟩ : y ≠ x ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c := by
      have hy_not := (Finset.mem_sdiff.mp hy_sdiff).2
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hy_not
    have harea_ne : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0 :=
      (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hP a ha b hb c hc hab hac hbc
    have hperm : ∀ {p q r : EuclideanSpace ℝ (Fin 2)},
        p ∈ P → q ∈ P → r ∈ P → p ≠ q → p ≠ r → q ≠ r →
        x ≠ p → x ≠ q → x ≠ r → y ≠ p → y ≠ q → y ≠ r →
        0 < stdPlaneOrientation.areaForm (q - p) (r - p) →
        x ∈ interior (convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) →
        HasConvexNGon (P : Set (EuclideanSpace ℝ (Fin 2))) 4 := by
      intro p q r hp hq hr hpq hpr hqr hxp hxq hxr hyp hyq hyr hΔ hx_in
      have hind : AffineIndependent ℝ ![p, q, r] :=
        (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p q r).mp hΔ.ne'
      obtain ⟨_, hqr_x, hrp_x, hpq_x⟩ :=
        ((mem_interior_convexHull_triple_iff_areaForm hind).mp hx_in).resolve_right
          (fun h ↦ hΔ.not_gt h.1)
      have hpxqx : 0 < stdPlaneOrientation.areaForm (p - x) (q - x) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hpq_x ⊢; linarith
      have hqxrx : 0 < stdPlaneOrientation.areaForm (q - x) (r - x) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hqr_x ⊢; linarith
      have hrxpx : 0 < stdPlaneOrientation.areaForm (r - x) (p - x) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hrp_x ⊢; linarith
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hx_eq⟩ :=
        exists_pos_barycentric_of_mem_interior_convexHull_triple hind hx_in
      have hsp_ne : stdPlaneOrientation.areaForm (p - x) (y - x) ≠ 0 :=
        (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hP x hx p hp y hy
          hxp hyx.symm hyp.symm
      have hsq_ne : stdPlaneOrientation.areaForm (q - x) (y - x) ≠ 0 :=
        (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hP x hx q hq y hy
          hxq hyx.symm hyq.symm
      have hsr_ne : stdPlaneOrientation.areaForm (r - x) (y - x) ≠ 0 :=
        (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hP x hx r hr y hy
          hxr hyx.symm hyr.symm
      have hlin_zero : w₀ * stdPlaneOrientation.areaForm (p - x) (y - x) +
          w₁ * stdPlaneOrientation.areaForm (q - x) (y - x) +
          w₂ * stdPlaneOrientation.areaForm (r - x) (y - x) = 0 := by
        rw [hx_eq, show w₂ = 1 - w₀ - w₁ by linarith]
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      have hsub5 : ({p, q, r, x, y} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (P : Set (EuclideanSpace ℝ (Fin 2))) := fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hgen5 := hP.subset hsub5
      have hc1 : ∀ (u v w : EuclideanSpace ℝ (Fin 2)),
          0 < stdPlaneOrientation.areaForm (u - x) (v - x) →
          0 < stdPlaneOrientation.areaForm (v - x) (w - x) →
          0 < stdPlaneOrientation.areaForm (w - x) (u - x) →
          0 < stdPlaneOrientation.areaForm (u - x) (y - x) →
          stdPlaneOrientation.areaForm (v - x) (y - x) < 0 →
          ({u, v, w, x, y} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r, x, y} →
          u ≠ v → u ≠ y → v ≠ y → w ≠ x → w ≠ y →
          HasConvexNGon (P : Set (EuclideanSpace ℝ (Fin 2))) 4 := by
        intro u v w h1 h2 h3 h4 h5 hset huv' huy' hvy' hwx' hwy'
        exact (happy_ending_wedge_case h1 h2 h3 h4 h5 (hset ▸ hgen5) huv' huy' hvy' hwx' hwy'
          hyx.symm).mono (hset ▸ hsub5)
      rcases lt_or_gt_of_ne hsp_ne with hsp | hsp
      · rcases lt_or_gt_of_ne hsr_ne with hsr | hsr
        · rcases lt_or_gt_of_ne hsq_ne with hsq | hsq
          · exfalso; nlinarith
          · exact hc1 q r p hqxrx hrxpx hpxqx hsq hsr (set_five_rot p q r x y)
              hqr hyq.symm hyr.symm hxp.symm hyp.symm
        · exact hc1 r p q hrxpx hpxqx hqxrx hsr hsp
            ((set_five_rot q r p x y).trans (set_five_rot p q r x y))
            hpr.symm hyr.symm hyp.symm hxq.symm hyq.symm
      · rcases lt_or_gt_of_ne hsq_ne with hsq | hsq
        · exact hc1 p q r hpxqx hqxrx hrxpx hsp hsq rfl
            hpq hyp.symm hyq.symm hxr.symm hyr.symm
        · rcases lt_or_gt_of_ne hsr_ne with hsr | hsr
          · exact hc1 q r p hqxrx hrxpx hpxqx hsq hsr (set_five_rot p q r x y)
              hqr hyq.symm hyr.symm hxp.symm hyp.symm
          · exfalso; nlinarith
    rcases lt_or_gt_of_ne harea_ne with hneg | hpos
    · have hΔ' : 0 < stdPlaneOrientation.areaForm (c - a) (b - a) := by
        rw [stdPlaneOrientation.areaForm_swap]; exact neg_pos.mpr hneg
      have hset3 : ({a, c, b} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> rintro (rfl | rfl | rfl) <;> simp
      exact hperm ha hc hb hac hab hbc.symm hxa hxc hxb hya hyc hyb hΔ' (hset3 ▸ hint)
    · exact hperm ha hb hc hab hac hbc hxa hxb hxc hya hyb hyc hpos hint

end HappyEnding

/-! ### Parabolic Height-Hierarchy Blocks and Erdős–Szekeres (1961) Lower Bound -/

section ErdosSzekeresLowerBound

private lemma parabolic_det_identity (ti tj tk dxa dxb dxc dya dyb dyc : ℝ) :
    -((tk + dxc - (ti + dxa)) * (tj ^ 2 + dyb - (ti ^ 2 + dya)) -
        (tk ^ 2 + dyc - (ti ^ 2 + dya)) * (tj + dxb - (ti + dxa))) =
      (tk - tj) * (tj - ti) * (tk - ti) +
      ((dxc - dxb) * ti ^ 2 + (dxb - dxa) * tk ^ 2 - (dxc - dxa) * tj ^ 2) +
      ((tk + dxc - (tj + dxb)) * dya + (tj + dxb - (ti + dxa)) * dyc -
        (tk + dxc - (ti + dxa)) * dyb) := by
  ring

private lemma fst_ne_of_lt {a b : EuclideanSpace ℝ (Fin 2)} (h : a 0 < b 0) : a ≠ b :=
  fun he ↦ h.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) he)

/-- Placing planar generic finite sets `B i` (`i : Fin (n - 1)`, `2 ≤ n`) inside tiny rectangles
around `(i + 1, (i + 1)^2)` with bounded internal chord slopes yields strict $x$-ordering, height
hierarchy (`StrictAboveLine` / `StrictBelowLine`), and parabolic convexity. -/
theorem height_hierarchy_of_parabolic_balls {n : ℕ} (hn : 2 ≤ n)
    {B : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i : Fin (n - 1), IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))))
    {δx δy ε : ℝ} (hδx0 : 0 ≤ δx) (hδy0 : 0 ≤ δy) (hε0 : 0 ≤ ε)
    (hδx : 2 * δx < 1)
    (hheight : 2 * δy + ε * (n : ℝ) < 3)
    (hparab_err : 6 * δx * (n : ℝ) ^ 2 + 2 * δy * (n : ℝ) < 2)
    (hball : ∀ i : Fin (n - 1), ∀ p ∈ B i,
      |p 0 - ((i.val : ℝ) + 1)| ≤ δx ∧ |p 1 - ((i.val : ℝ) + 1) ^ 2| ≤ δy)
    (hslope : ∀ i : Fin (n - 1), ∀ a ∈ B i, ∀ b ∈ B i, a ≠ b → |planarSlope a b| ≤ ε) :
    (∀ {i j : Fin (n - 1)}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0) ∧
    (∀ {i j : Fin (n - 1)}, i < j →
      ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → ∀ b ∈ B j, StrictAboveLine a₁ a₂ b) ∧
    (∀ {i j : Fin (n - 1)}, i < j →
      ∀ b₁ ∈ B j, ∀ b₂ ∈ B j, b₁ ≠ b₂ → ∀ a ∈ B i, StrictBelowLine b₁ b₂ a) ∧
    (∀ {i j k : Fin (n - 1)}, i < j → j < k →
      ∀ a ∈ B i, ∀ b ∈ B j, ∀ c ∈ B k, StrictBelowLine a c b) := by
  have hsepX : ∀ {i j : Fin (n - 1)}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0 := by
    intro i j hij a ha b hb
    have hax := (abs_le.mp (hball i a ha).1).2
    have hbx := (abs_le.mp (hball j b hb).1).1
    have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hij : i.val < j.val)
    linarith
  have hdx_bound : ∀ {i j : Fin (n - 1)}, i < j → ∀ a ∈ B i, ∀ b ∈ B j,
      b 0 - a 0 ≤ (n : ℝ) := by
    intro i j hij a ha b hb
    have hax := (abs_le.mp (hball i a ha).1).1
    have hbx := (abs_le.mp (hball j b hb).1).2
    have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hj_le : (j.val : ℝ) + 2 ≤ (n : ℝ) := by
      exact_mod_cast (by have := j.isLt; omega : j.val + 2 ≤ n)
    linarith
  have hsq_gap : ∀ {i j : Fin (n - 1)}, i < j →
      ((j.val : ℝ) + 1) ^ 2 - ((i.val : ℝ) + 1) ^ 2 ≥ 3 := by
    intro i j hij
    have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hij : i.val < j.val)
    have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨hsepX, ?_, ?_, ?_⟩
  · intro i j hij a₁ ha₁ a₂ ha₂ hne b hb
    refine ⟨(hgen i).fst_ne ha₁ ha₂ hne, ?_⟩
    have ha1_y := (abs_le.mp (hball i a₁ ha₁).2).2
    have hb_y := (abs_le.mp (hball j b hb).2).1
    have hgap := hsq_gap hij
    have hdx_pos : 0 < b 0 - a₁ 0 := sub_pos.mpr (hsepX hij a₁ ha₁ b hb)
    have hsl : planarSlope a₁ a₂ * (b 0 - a₁ 0) ≤ ε * (n : ℝ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos hdx_pos]
      exact mul_le_mul (hslope i a₁ ha₁ a₂ ha₂ hne) (hdx_bound hij a₁ ha₁ b hb) hdx_pos.le hε0
    linarith
  · intro i j hij b₁ hb₁ b₂ hb₂ hne a ha
    refine ⟨(hgen j).fst_ne hb₁ hb₂ hne, ?_⟩
    have ha_y := (abs_le.mp (hball i a ha).2).2
    have hb1_y := (abs_le.mp (hball j b₁ hb₁).2).1
    have hgap := hsq_gap hij
    have hdx_pos : 0 < b₁ 0 - a 0 := sub_pos.mpr (hsepX hij a ha b₁ hb₁)
    have hsl : -(ε * (n : ℝ)) ≤ planarSlope b₁ b₂ * (a 0 - b₁ 0) := by
      have habs : |planarSlope b₁ b₂ * (a 0 - b₁ 0)| ≤ ε * (n : ℝ) := by
        rw [abs_mul, abs_sub_comm, abs_of_pos hdx_pos]
        exact mul_le_mul (hslope j b₁ hb₁ b₂ hb₂ hne) (hdx_bound hij a ha b₁ hb₁) hdx_pos.le hε0
      linarith [(abs_le.mp habs).1]
    linarith
  · intro i j k hij hjk a ha b hb c hc
    have hac : a 0 < c 0 := hsepX (hij.trans hjk) a ha c hc
    have hab : a 0 < b 0 := hsepX hij a ha b hb
    have hbc : b 0 < c 0 := hsepX hjk b hb c hc
    rw [strictBelowLine_iff_areaForm_neg hac]
    have ht_le : ∀ r : Fin (n - 1), (r.val : ℝ) + 1 ≤ (n : ℝ) := fun r ↦ by
      exact_mod_cast (by have := r.isLt; omega : r.val + 1 ≤ n)
    have ht_diff : ∀ {r s : Fin (n - 1)}, r < s →
        (1 : ℝ) ≤ ((s.val : ℝ) + 1) - ((r.val : ℝ) + 1) := fun {r s} hrs ↦ by
      have : (r.val : ℝ) + 1 ≤ (s.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hrs : r.val < s.val)
      linarith
    have htij := ht_diff hij
    have htjk := ht_diff hjk
    have hquad_gap : (2 : ℝ) ≤ (((k.val : ℝ) + 1) - ((j.val : ℝ) + 1)) *
        (((j.val : ℝ) + 1) - ((i.val : ℝ) + 1)) * (((k.val : ℝ) + 1) - ((i.val : ℝ) + 1)) := by
      have h12 : (1 : ℝ) ≤ (((k.val : ℝ) + 1) - ((j.val : ℝ) + 1)) *
          (((j.val : ℝ) + 1) - ((i.val : ℝ) + 1)) := by nlinarith
      nlinarith
    have hmul_sq : ∀ (d₁ d₂ t : ℝ), |d₁| ≤ δx → |d₂| ≤ δx → 0 ≤ t → t ≤ (n : ℝ) →
        |(d₁ - d₂) * t ^ 2| ≤ 2 * δx * (n : ℝ) ^ 2 := fun d₁ d₂ t hd₁ hd₂ ht0 htn ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul ((abs_sub d₁ d₂).trans (by linarith)) (by nlinarith)
        (sq_nonneg t) (by linarith)
    have hb1 := hmul_sq _ _ ((i.val : ℝ) + 1) (hball k c hc).1 (hball j b hb).1
      (by positivity) (ht_le i)
    have hb2 := hmul_sq _ _ ((k.val : ℝ) + 1) (hball j b hb).1 (hball i a ha).1
      (by positivity) (ht_le k)
    have hb3 := hmul_sq _ _ ((j.val : ℝ) + 1) (hball k c hc).1 (hball i a ha).1
      (by positivity) (ht_le j)
    have herr_x : |((c 0 - ((k.val : ℝ) + 1)) - (b 0 - ((j.val : ℝ) + 1))) * ((i.val : ℝ) + 1) ^ 2 +
        ((b 0 - ((j.val : ℝ) + 1)) - (a 0 - ((i.val : ℝ) + 1))) * ((k.val : ℝ) + 1) ^ 2 -
        ((c 0 - ((k.val : ℝ) + 1)) - (a 0 - ((i.val : ℝ) + 1))) * ((j.val : ℝ) + 1) ^ 2| ≤
        6 * δx * (n : ℝ) ^ 2 := by
      have h1 := abs_sub
        (((c 0 - ((k.val : ℝ) + 1)) - (b 0 - ((j.val : ℝ) + 1))) * ((i.val : ℝ) + 1) ^ 2 +
          ((b 0 - ((j.val : ℝ) + 1)) - (a 0 - ((i.val : ℝ) + 1))) * ((k.val : ℝ) + 1) ^ 2)
        (((c 0 - ((k.val : ℝ) + 1)) - (a 0 - ((i.val : ℝ) + 1))) * ((j.val : ℝ) + 1) ^ 2)
      have h2 := abs_add_le
        (((c 0 - ((k.val : ℝ) + 1)) - (b 0 - ((j.val : ℝ) + 1))) * ((i.val : ℝ) + 1) ^ 2)
        (((b 0 - ((j.val : ℝ) + 1)) - (a 0 - ((i.val : ℝ) + 1))) * ((k.val : ℝ) + 1) ^ 2)
      linarith
    have hca_le : c 0 - a 0 ≤ (n : ℝ) := hdx_bound (hij.trans hjk) a ha c hc
    have herr_y : |(c 0 - b 0) * (a 1 - ((i.val : ℝ) + 1) ^ 2) +
        (b 0 - a 0) * (c 1 - ((k.val : ℝ) + 1) ^ 2) -
        (c 0 - a 0) * (b 1 - ((j.val : ℝ) + 1) ^ 2)| ≤ 2 * δy * (n : ℝ) := by
      have h1 := abs_sub
        ((c 0 - b 0) * (a 1 - ((i.val : ℝ) + 1) ^ 2) + (b 0 - a 0) * (c 1 - ((k.val : ℝ) + 1) ^ 2))
        ((c 0 - a 0) * (b 1 - ((j.val : ℝ) + 1) ^ 2))
      have h2 := abs_add_le ((c 0 - b 0) * (a 1 - ((i.val : ℝ) + 1) ^ 2))
        ((b 0 - a 0) * (c 1 - ((k.val : ℝ) + 1) ^ 2))
      rw [abs_mul, abs_of_pos (sub_pos.mpr hac)] at h1
      rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hbc), abs_of_pos (sub_pos.mpr hab)] at h2
      have hya := mul_le_mul_of_nonneg_left (hball i a ha).2 (sub_pos.mpr hbc).le
      have hyc := mul_le_mul_of_nonneg_left (hball k c hc).2 (sub_pos.mpr hab).le
      have hyb := mul_le_mul_of_nonneg_left (hball j b hb).2 (sub_pos.mpr hac).le
      have h4 : 2 * (c 0 - a 0) * δy ≤ 2 * (n : ℝ) * δy := by nlinarith
      linarith
    have harea_eq : -stdPlaneOrientation.areaForm (c - a) (b - a) =
        (((k.val : ℝ) + 1) - ((j.val : ℝ) + 1)) * (((j.val : ℝ) + 1) - ((i.val : ℝ) + 1)) *
          (((k.val : ℝ) + 1) - ((i.val : ℝ) + 1)) +
        (((c 0 - ((k.val : ℝ) + 1)) - (b 0 - ((j.val : ℝ) + 1))) * ((i.val : ℝ) + 1) ^ 2 +
          ((b 0 - ((j.val : ℝ) + 1)) - (a 0 - ((i.val : ℝ) + 1))) * ((k.val : ℝ) + 1) ^ 2 -
          ((c 0 - ((k.val : ℝ) + 1)) - (a 0 - ((i.val : ℝ) + 1))) * ((j.val : ℝ) + 1) ^ 2) +
        ((c 0 - b 0) * (a 1 - ((i.val : ℝ) + 1) ^ 2) +
          (b 0 - a 0) * (c 1 - ((k.val : ℝ) + 1) ^ 2) -
          (c 0 - a 0) * (b 1 - ((j.val : ℝ) + 1) ^ 2)) := by
      have hid := parabolic_det_identity ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) ((k.val : ℝ) + 1)
        (a 0 - ((i.val : ℝ) + 1)) (b 0 - ((j.val : ℝ) + 1)) (c 0 - ((k.val : ℝ) + 1))
        (a 1 - ((i.val : ℝ) + 1) ^ 2) (b 1 - ((j.val : ℝ) + 1) ^ 2) (c 1 - ((k.val : ℝ) + 1) ^ 2)
      rw [stdPlaneOrientation_areaForm_apply]; simp only [PiLp.sub_apply]; linarith
    have hx_low := (abs_le.mp herr_x).1
    have hy_low := (abs_le.mp herr_y).1
    linarith

private lemma card_inter_le_one_of_parabolic_hierarchy {m : ℕ}
    {B : Fin m → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i : Fin m, IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))))
    (hsepX : ∀ {i j : Fin m}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0)
    (habove : ∀ {i j : Fin m}, i < j →
      ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → ∀ b ∈ B j, StrictAboveLine a₁ a₂ b)
    (hbelow : ∀ {i j : Fin m}, i < j →
      ∀ b₁ ∈ B j, ∀ b₂ ∈ B j, b₁ ≠ b₂ → ∀ a ∈ B i, StrictBelowLine b₁ b₂ a)
    (hparab : ∀ {i j k : Fin m}, i < j → j < k →
      ∀ a ∈ B i, ∀ b ∈ B j, ∀ c ∈ B k, StrictBelowLine a c b)
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG_conv : IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))))
    {i j k : Fin m} (hij : i < j) (hjk : j < k)
    {q₁ q₄ : EuclideanSpace ℝ (Fin 2)} (hq₁G : q₁ ∈ G) (hq₁B : q₁ ∈ B i)
    (hq₄G : q₄ ∈ G) (hq₄B : q₄ ∈ B k) :
    (G ∩ B j).card ≤ 1 := by
  classical
  by_contra! hgt
  obtain ⟨p₂, hp₂, p₃, hp₃, hp₂₃⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_inter] at hp₂ hp₃
  obtain ⟨q₂, hq₂, q₃, hq₃, hq₂₃⟩ : ∃ q₂ ∈ G ∩ B j, ∃ q₃ ∈ G ∩ B j, q₂ 0 < q₃ 0 := by
    rcases lt_or_gt_of_ne ((hgen j).fst_ne hp₂.2 hp₃.2 hp₂₃) with hlt | hgt'
    · exact ⟨p₂, Finset.mem_inter.mpr hp₂, p₃, Finset.mem_inter.mpr hp₃, hlt⟩
    · exact ⟨p₃, Finset.mem_inter.mpr hp₃, p₂, Finset.mem_inter.mpr hp₂, hgt'⟩
  rw [Finset.mem_inter] at hq₂ hq₃
  have h12 : q₁ 0 < q₂ 0 := hsepX hij q₁ hq₁B q₂ hq₂.2
  have h34 : q₃ 0 < q₄ 0 := hsepX hjk q₃ hq₃.2 q₄ hq₄B
  have h14 : q₁ 0 < q₄ 0 := h12.trans (hq₂₃.trans h34)
  have h134 : 0 < stdPlaneOrientation.areaForm (q₃ - q₁) (q₄ - q₁) := by
    have hsb := (strictBelowLine_iff_areaForm_neg h14).mp
      (hparab hij hjk q₁ hq₁B q₃ hq₃.2 q₄ hq₄B)
    rw [stdPlaneOrientation.areaForm_swap] at hsb; linarith
  have h342 : 0 < stdPlaneOrientation.areaForm (q₄ - q₃) (q₂ - q₃) := by
    have habv := habove hjk q₂ hq₂.2 q₃ hq₃.2 (fst_ne_of_lt hq₂₃) q₄ hq₄B
    exact (strictAboveLine_iff_areaForm_pos h34).mp ((planarSlope_lt_iff_strictAboveLine_left
      hq₂₃ h34).mp ((planarSlope_lt_iff_strictAboveLine_right hq₂₃ h34).mpr habv))
  have h412 : 0 < stdPlaneOrientation.areaForm (q₁ - q₄) (q₂ - q₄) := by
    have hsb := (strictBelowLine_iff_areaForm_neg h14).mp
      (hparab hij hjk q₁ hq₁B q₂ hq₂.2 q₄ hq₄B)
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hsb ⊢; linarith
  have h132 : 0 < stdPlaneOrientation.areaForm (q₃ - q₁) (q₂ - q₁) := by
    have hsb := (strictBelowLine_iff_areaForm_neg hq₂₃).mp
      (hbelow hij q₂ hq₂.2 q₃ hq₃.2 (fst_ne_of_lt hq₂₃) q₁ hq₁B)
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hsb ⊢; linarith
  have hind : AffineIndependent ℝ ![q₁, q₃, q₄] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent q₁ q₃ q₄).mp h134.ne'
  have hint : q₂ ∈ interior (convexHull ℝ ({q₁, q₃, q₄} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (mem_interior_convexHull_triple_iff_areaForm hind).mpr (Or.inl ⟨h134, h342, h412, h132⟩)
  exact (not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple
    hG_conv.inAffineGeneralPosition).mpr ⟨q₂, hq₂.1, q₁, hq₁G, q₃, hq₃.1, q₄, hq₄G,
      (fst_ne_of_lt h12).symm, fst_ne_of_lt hq₂₃, fst_ne_of_lt (hq₂₃.trans h34),
      fst_ne_of_lt (h12.trans hq₂₃), fst_ne_of_lt h14, fst_ne_of_lt h34, hint⟩ hG_conv

private lemma isCup_inter_of_lt_of_parabolic_hierarchy {m : ℕ}
    {B : Fin m → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i : Fin m, IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))))
    (hsepX : ∀ {i j : Fin m}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0)
    (habove : ∀ {i j : Fin m}, i < j →
      ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → ∀ b ∈ B j, StrictAboveLine a₁ a₂ b)
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG_conv : IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))))
    {i j : Fin m} (hij : i < j) {r : EuclideanSpace ℝ (Fin 2)} (hrG : r ∈ G) (hrB : r ∈ B j) :
    IsCup (G ∩ B i) := by
  classical
  have hgen_i : IsPlanarGeneric ((G ∩ B i : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    (hgen i).subset (Finset.coe_subset.mpr Finset.inter_subset_right)
  rw [← not_hasCap_three_iff_isCup hgen_i]
  intro hcap
  obtain ⟨p, hpS, hp⟩ := hasCap_iff_exists_isCapSeq.mp hcap
  let a := p 0; let b := p 1; let c := p 2
  have hmem : ∀ idx : Fin 3, p idx ∈ G ∧ p idx ∈ B i :=
    fun idx ↦ Finset.mem_inter.mp (Finset.mem_coe.mp (hpS (Set.mem_range_self idx)))
  have hab : a 0 < b 0 := hp.1 (by decide : (0 : Fin 3) < 1)
  have hbc : b 0 < c 0 := hp.1 (by decide : (1 : Fin 3) < 2)
  have hac : a 0 < c 0 := hab.trans hbc
  have hcr : c 0 < r 0 := hsepX hij c (hmem 2).2 r hrB
  have hacr : 0 < stdPlaneOrientation.areaForm (c - a) (r - a) :=
    (strictAboveLine_iff_areaForm_pos hac).mp
      (habove hij a (hmem 0).2 c (hmem 2).2 (fst_ne_of_lt hac) r hrB)
  have hcrb : 0 < stdPlaneOrientation.areaForm (r - c) (b - c) :=
    (strictAboveLine_iff_areaForm_pos hcr).mp ((planarSlope_lt_iff_strictAboveLine_left
      hbc hcr).mp ((planarSlope_lt_iff_strictAboveLine_right hbc hcr).mpr
        (habove hij b (hmem 1).2 c (hmem 2).2 (fst_ne_of_lt hbc) r hrB)))
  have harb : 0 < stdPlaneOrientation.areaForm (a - r) (b - r) := by
    have habv := (strictAboveLine_iff_areaForm_pos hab).mp
      (habove hij a (hmem 0).2 b (hmem 1).2 (fst_ne_of_lt hab) r hrB)
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at habv ⊢; linarith
  have hacb : 0 < stdPlaneOrientation.areaForm (c - a) (b - a) :=
    (strictAboveLine_iff_areaForm_pos hac).mp
      (hp.strictAboveLine_between (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2))
  have hind : AffineIndependent ℝ ![a, c, r] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a c r).mp hacr.ne'
  have hint : b ∈ interior (convexHull ℝ ({a, c, r} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (mem_interior_convexHull_triple_iff_areaForm hind).mpr (Or.inl ⟨hacr, hcrb, harb, hacb⟩)
  exact (not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple
    hG_conv.inAffineGeneralPosition).mpr ⟨b, (hmem 1).1, a, (hmem 0).1, c, (hmem 2).1, r, hrG,
      (fst_ne_of_lt hab).symm, fst_ne_of_lt hbc, fst_ne_of_lt (hbc.trans hcr),
      fst_ne_of_lt hac, fst_ne_of_lt (hac.trans hcr), fst_ne_of_lt hcr, hint⟩ hG_conv

private lemma isCap_inter_of_lt_of_parabolic_hierarchy {m : ℕ}
    {B : Fin m → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i : Fin m, IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))))
    (hsepX : ∀ {i j : Fin m}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0)
    (hbelow : ∀ {i j : Fin m}, i < j →
      ∀ b₁ ∈ B j, ∀ b₂ ∈ B j, b₁ ≠ b₂ → ∀ a ∈ B i, StrictBelowLine b₁ b₂ a)
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG_conv : IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))))
    {i j : Fin m} (hij : i < j) {r : EuclideanSpace ℝ (Fin 2)} (hrG : r ∈ G) (hrB : r ∈ B i) :
    IsCap (G ∩ B j) := by
  classical
  have hgen_j : IsPlanarGeneric ((G ∩ B j : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    (hgen j).subset (Finset.coe_subset.mpr Finset.inter_subset_right)
  rw [← not_hasCup_three_iff_isCap hgen_j]
  intro hcup
  obtain ⟨p, hpS, hp⟩ := hasCup_iff_exists_isCupSeq.mp hcup
  let a := p 0; let b := p 1; let c := p 2
  have hmem : ∀ idx : Fin 3, p idx ∈ G ∧ p idx ∈ B j :=
    fun idx ↦ Finset.mem_inter.mp (Finset.mem_coe.mp (hpS (Set.mem_range_self idx)))
  have hab : a 0 < b 0 := hp.1 (by decide : (0 : Fin 3) < 1)
  have hbc : b 0 < c 0 := hp.1 (by decide : (1 : Fin 3) < 2)
  have hac : a 0 < c 0 := hab.trans hbc
  have hra : r 0 < a 0 := hsepX hij r hrB a (hmem 0).2
  have hacr : stdPlaneOrientation.areaForm (c - a) (r - a) < 0 :=
    (strictBelowLine_iff_areaForm_neg hac).mp
      (hbelow hij a (hmem 0).2 c (hmem 2).2 (fst_ne_of_lt hac) r hrB)
  have hcrb : stdPlaneOrientation.areaForm (r - c) (b - c) < 0 := by
    have hsb := (strictBelowLine_iff_areaForm_neg hbc).mp
      (hbelow hij b (hmem 1).2 c (hmem 2).2 (fst_ne_of_lt hbc) r hrB)
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hsb ⊢; linarith
  have harb : stdPlaneOrientation.areaForm (a - r) (b - r) < 0 := by
    have hsb := (strictBelowLine_iff_areaForm_neg hab).mp
      (hbelow hij a (hmem 0).2 b (hmem 1).2 (fst_ne_of_lt hab) r hrB)
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hsb ⊢; linarith
  have hacb : stdPlaneOrientation.areaForm (c - a) (b - a) < 0 :=
    (strictBelowLine_iff_areaForm_neg hac).mp
      (hp.strictBelowLine_between (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2))
  have hind : AffineIndependent ℝ ![a, c, r] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a c r).mp hacr.ne
  have hint : b ∈ interior (convexHull ℝ ({a, c, r} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (mem_interior_convexHull_triple_iff_areaForm hind).mpr (Or.inr ⟨hacr, hcrb, harb, hacb⟩)
  exact (not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple
    hG_conv.inAffineGeneralPosition).mpr ⟨b, (hmem 1).1, a, (hmem 0).1, c, (hmem 2).1, r, hrG,
      (fst_ne_of_lt hab).symm, fst_ne_of_lt hbc, (fst_ne_of_lt (hra.trans hab)).symm,
      fst_ne_of_lt hac, (fst_ne_of_lt hra).symm, (fst_ne_of_lt ((hra.trans hab).trans hbc)).symm,
      hint⟩ hG_conv

private lemma isCap_above_chord_of_isInPlanarConvexPosition
    {G C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG_gen : IsPlanarGeneric (G : Set (EuclideanSpace ℝ (Fin 2))))
    (hG_conv : IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))))
    {xmin xmax : EuclideanSpace ℝ (Fin 2)} (hxmin : xmin ∈ G) (hxmax : xmax ∈ G)
    (hxmm : xmin 0 < xmax 0) (hbounds : ∀ z ∈ G, xmin 0 ≤ z 0 ∧ z 0 ≤ xmax 0)
    (hC_sub : C ⊆ G) (hC_abv : ∀ z ∈ C, z = xmin ∨ z = xmax ∨ StrictAboveLine xmin xmax z) :
    IsCap C := by
  classical
  rw [← not_hasCup_three_iff_isCap (hG_gen.subset (Finset.coe_subset.mpr hC_sub))]
  intro hcup
  obtain ⟨q, hqS, hq⟩ := hasCup_iff_exists_isCupSeq.mp hcup
  let a := q 0; let b := q 1; let c := q 2
  have hmemC : ∀ idx : Fin 3, q idx ∈ C :=
    fun idx ↦ Finset.mem_coe.mp (hqS (Set.mem_range_self idx))
  have haG : a ∈ G := hC_sub (hmemC 0); have hbG : b ∈ G := hC_sub (hmemC 1)
  have hcG : c ∈ G := hC_sub (hmemC 2)
  have hab : a 0 < b 0 := hq.1 (by decide : (0 : Fin 3) < 1)
  have hbc : b 0 < c 0 := hq.1 (by decide : (1 : Fin 3) < 2)
  have hac : a 0 < c 0 := hab.trans hbc
  have hmb : xmin 0 < b 0 := (hbounds a haG).1.trans_lt hab
  have hbx : b 0 < xmax 0 := hbc.trans_le (hbounds c hcG).2
  have hb_abv : StrictAboveLine xmin xmax b :=
    ((hC_abv b (hmemC 1)).resolve_left (fst_ne_of_lt hmb).symm).resolve_left (fst_ne_of_lt hbx)
  have hcb_below : StrictBelowLine a c b :=
    hq.strictBelowLine_between (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)
  let t : ℝ := (b 0 - a 0) / (c 0 - a 0)
  let s : ℝ := (b 0 - xmin 0) / (xmax 0 - xmin 0)
  let m₁ := AffineMap.lineMap a c t; let m₂ := AffineMap.lineMap xmin xmax s
  have hm₁_mem : m₁ ∈ convexHull ℝ ((G : Set (EuclideanSpace ℝ (Fin 2))) \ {b}) :=
    segment_subset_convexHull (s := (G : Set (EuclideanSpace ℝ (Fin 2))) \ {b})
      ⟨haG, fst_ne_of_lt hab⟩ ⟨hcG, (fst_ne_of_lt hbc).symm⟩
      (lineMap_mem_segment ℝ a c ⟨div_nonneg (sub_pos.mpr hab).le (sub_pos.mpr hac).le,
        div_le_one_of_le₀ (by linarith) (sub_pos.mpr hac).le⟩)
  have hm₂_mem : m₂ ∈ convexHull ℝ ((G : Set (EuclideanSpace ℝ (Fin 2))) \ {b}) :=
    segment_subset_convexHull (s := (G : Set (EuclideanSpace ℝ (Fin 2))) \ {b})
      ⟨hxmin, fst_ne_of_lt hmb⟩ ⟨hxmax, (fst_ne_of_lt hbx).symm⟩
      (lineMap_mem_segment ℝ xmin xmax ⟨div_nonneg (sub_pos.mpr hmb).le (sub_pos.mpr hxmm).le,
        div_le_one_of_le₀ (by linarith) (sub_pos.mpr hxmm).le⟩)
  have hm₁_x : m₁ 0 = b 0 := by
    dsimp only [m₁, t]; rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [(sub_pos.mpr hac).ne']; ring
  have hm₂_x : m₂ 0 = b 0 := by
    dsimp only [m₂, s]; rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [(sub_pos.mpr hxmm).ne']; ring
  have hm₁_y : b 1 < m₁ 1 := by
    have hsb := (strictBelowLine_iff.mp hcb_below).2
    rw [planarSlope_def] at hsb
    dsimp only [m₁, t]; rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : (1 - (b 0 - a 0) / (c 0 - a 0)) * a 1 + (b 0 - a 0) / (c 0 - a 0) * c 1 - b 1 =
        (c 1 - a 1) / (c 0 - a 0) * (b 0 - a 0) - (b 1 - a 1) := by
      field_simp [(sub_pos.mpr hac).ne']; ring
    linarith
  have hm₂_y : m₂ 1 < b 1 := by
    have habv := (strictAboveLine_iff.mp hb_abv).2
    rw [planarSlope_def] at habv
    dsimp only [m₂, s]; rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : b 1 - ((1 - (b 0 - xmin 0) / (xmax 0 - xmin 0)) * xmin 1 +
        (b 0 - xmin 0) / (xmax 0 - xmin 0) * xmax 1) =
        (b 1 - xmin 1) - (xmax 1 - xmin 1) / (xmax 0 - xmin 0) * (b 0 - xmin 0) := by
      field_simp [(sub_pos.mpr hxmm).ne']; ring
    linarith
  let u : ℝ := (b 1 - m₂ 1) / (m₁ 1 - m₂ 1)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_pos.mpr hm₂_y).le (sub_pos.mpr (hm₂_y.trans hm₁_y)).le,
      div_le_one_of_le₀ (by linarith) (sub_pos.mpr (hm₂_y.trans hm₁_y)).le⟩
  have hb_eq : b = AffineMap.lineMap m₂ m₁ u := by
    rw [ext_fin_two, AffineMap.lineMap_apply_module]; dsimp only [u]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by rw [hm₁_x, hm₂_x]; ring, ?_⟩
    field_simp [(sub_pos.mpr (hm₂_y.trans hm₁_y)).ne']; ring
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hG_conv.convexIndependent
    b (Finset.mem_coe.mpr hbG) (hb_eq ▸ (convex_convexHull ℝ _).segment_subset
      hm₂_mem hm₁_mem (lineMap_mem_segment ℝ m₂ m₁ hu))

private noncomputable def planarReflectYEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := planarReflectY
      map_add' := fun _ _ ↦ ext_fin_two.mpr ⟨by simp, by simp; ring⟩
      map_smul' := fun _ _ ↦ ext_fin_two.mpr ⟨by simp, by simp⟩ }
  (LinearEquiv.ofLinearMap L L (LinearMap.ext planarReflectY_involutive)
    (LinearMap.ext planarReflectY_involutive)).toAffineEquiv

private lemma exists_isCup_isCap_of_subset_chord_split
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG_gen : IsPlanarGeneric (G : Set (EuclideanSpace ℝ (Fin 2))))
    (hG_conv : IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))))
    (hcard : 2 ≤ G.card) :
    ∃ C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2)),
      C₁ ⊆ G ∧ C₂ ⊆ G ∧ IsCup C₁ ∧ IsCap C₂ ∧ G.card + 2 ≤ C₁.card + C₂.card := by
  classical
  obtain ⟨p, hrange, hmono⟩ := exists_strictMono_fst_range_eq G hG_gen
  let xmin := p ⟨0, by omega⟩; let xmax := p ⟨G.card - 1, by omega⟩
  have hxmin : xmin ∈ G := Finset.mem_coe.mp (hrange ▸ Set.mem_range_self _)
  have hxmax : xmax ∈ G := Finset.mem_coe.mp (hrange ▸ Set.mem_range_self _)
  have hxmm : xmin 0 < xmax 0 := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hbounds : ∀ z ∈ G, xmin 0 ≤ z 0 ∧ z 0 ≤ xmax 0 := fun z hz ↦ by
    rcases (hrange.symm ▸ Finset.mem_coe.mpr hz) with ⟨i, rfl⟩
    exact ⟨hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
      hmono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))⟩
  let C₂ := G.filter (fun z ↦ z = xmin ∨ z = xmax ∨ StrictAboveLine xmin xmax z)
  let C₁ := G.filter (fun z ↦ z = xmin ∨ z = xmax ∨ StrictBelowLine xmin xmax z)
  have hC₂_cap : IsCap C₂ :=
    isCap_above_chord_of_isInPlanarConvexPosition hG_gen hG_conv hxmin hxmax
      hxmm hbounds (Finset.filter_subset _ G) fun _ hz ↦ (Finset.mem_filter.mp hz).2
  have hC₁_cup : IsCup C₁ := by
    rw [← isCap_image_planarReflectY_iff]
    refine isCap_above_chord_of_isInPlanarConvexPosition
      (by rw [Finset.coe_image, isPlanarGeneric_image_planarReflectY]; exact hG_gen)
      (by rw [Finset.coe_image]
          exact (isInPlanarConvexPosition_image_affineEquiv_iff planarReflectYEquiv _).mpr hG_conv)
      (Finset.mem_image_of_mem _ hxmin) (Finset.mem_image_of_mem _ hxmax) (by simpa using hxmm)
      (fun z hz ↦ by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; simpa using hbounds w hw)
      (Finset.image_subset_image (Finset.filter_subset _ G)) fun z hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases (Finset.mem_filter.mp hw).2 with rfl | rfl | hsb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp only [strictAboveLine_iff, strictBelowLine_iff, planarReflectY_apply_zero,
        planarReflectY_apply_one, planarSlope_planarReflectY] at hsb ⊢
      exact Or.inr (Or.inr ⟨hsb.1, by linarith [hsb.2]⟩)
  have hunion : C₁ ∪ C₂ = G := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter, C₁, C₂]
    refine ⟨by rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz, fun hz ↦ ?_⟩
    by_cases h1 : z = xmin
    · exact Or.inl ⟨hz, Or.inl h1⟩
    · by_cases h2 : z = xmax
      · exact Or.inl ⟨hz, Or.inr (Or.inl h2)⟩
      · rcases lt_or_gt_of_ne (hG_gen.areaForm_ne_zero hxmin hxmax hz (fst_ne_of_lt hxmm)
          (Ne.symm h1) (Ne.symm h2)) with hneg | hpos
        · exact Or.inl ⟨hz, Or.inr (Or.inr ((strictBelowLine_iff_areaForm_neg hxmm).mpr hneg))⟩
        · exact Or.inr ⟨hz, Or.inr (Or.inr ((strictAboveLine_iff_areaForm_pos hxmm).mpr hpos))⟩
  have hinter_le : 2 ≤ (C₁ ∩ C₂).card := by
    have hsub : {xmin, xmax} ⊆ C₁ ∩ C₂ := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, Finset.mem_filter,
        C₁, C₂] at hz ⊢
      rcases hz with rfl | rfl <;> simp [hxmin, hxmax]
    simpa [Finset.card_pair (fst_ne_of_lt hxmm)] using Finset.card_le_card hsub
  have hcard_eq := Finset.card_union_add_card_inter C₁ C₂
  rw [hunion] at hcard_eq
  exact ⟨C₁, C₂, Finset.filter_subset _ G, Finset.filter_subset _ G, hC₁_cup, hC₂_cap, by omega⟩

/-- **Parabolic height-hierarchy obstruction theorem**: let `n ≥ 2` and let
`B : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))` be a family of planar generic blocks such
that `B i` is `(i + 2, n - i)`-cup-cap-free and the blocks satisfy strict $x$-ordering, mutual
height hierarchy (`StrictAboveLine` / `StrictBelowLine`), and parabolic convexity
(`StrictBelowLine a c b` for `i < j < k`). Then any subset `G ⊆ ⋃ i, B i` in convex position has
cardinality `< n`. -/
theorem isInPlanarConvexPosition_height_hierarchy_card_lt {n : ℕ} (hn : 2 ≤ n)
    {B : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i : Fin (n - 1), IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))))
    (hfree : ∀ i : Fin (n - 1),
      IsCupCapFree (B i : Set (EuclideanSpace ℝ (Fin 2))) (i.val + 2) (n - i.val))
    (hsepX : ∀ {i j : Fin (n - 1)}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0)
    (habove : ∀ {i j : Fin (n - 1)}, i < j →
      ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → ∀ b ∈ B j, StrictAboveLine a₁ a₂ b)
    (hbelow : ∀ {i j : Fin (n - 1)}, i < j →
      ∀ b₁ ∈ B j, ∀ b₂ ∈ B j, b₁ ≠ b₂ → ∀ a ∈ B i, StrictBelowLine b₁ b₂ a)
    (hparab : ∀ {i j k : Fin (n - 1)}, i < j → j < k →
      ∀ a ∈ B i, ∀ b ∈ B j, ∀ c ∈ B k, StrictBelowLine a c b)
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hG_sub : (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ⋃ i : Fin (n - 1), (B i : Set (EuclideanSpace ℝ (Fin 2))))
    (hG_conv : IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2)))) :
    G.card < n := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hG_ne
  · simp; omega
  let I : Finset (Fin (n - 1)) := Finset.univ.filter (fun i ↦ (G ∩ B i).Nonempty)
  have hI_ne : I.Nonempty := by
    obtain ⟨g, hg⟩ := hG_ne
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hG_sub (Finset.mem_coe.mpr hg))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, g, Finset.mem_inter.mpr ⟨hg, hi⟩⟩⟩
  have hdisj : (I : Set (Fin (n - 1))).PairwiseDisjoint (fun i ↦ G ∩ B i) :=
    fun i _ j _ hij ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hxi hxj; rw [Finset.mem_inter] at hxi hxj
      rcases lt_or_gt_of_ne hij with h | h
      exacts [(hsepX h x hxi.2 x hxj.2).ne rfl, (hsepX h x hxj.2 x hxi.2).ne rfl]
  have hG_sum : G.card = ∑ i ∈ I, (G ∩ B i).card := by
    rw [← Finset.card_biUnion hdisj]; congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, I, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun hxG ↦ ?_, by rintro ⟨_, _, hxG, _⟩; exact hxG⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hG_sub (Finset.mem_coe.mpr hxG))
    exact ⟨i, ⟨x, Finset.mem_inter.mpr ⟨hxG, hi⟩⟩, hxG, hi⟩
  let i₁ := I.min' hI_ne; let i₂ := I.max' hI_ne
  have hi₁_mem : i₁ ∈ I := Finset.min'_mem I hI_ne
  have hi₂_mem : i₂ ∈ I := Finset.max'_mem I hI_ne
  obtain ⟨r₁, hr₁⟩ := (Finset.mem_filter.mp hi₁_mem).2
  obtain ⟨r₂, hr₂⟩ := (Finset.mem_filter.mp hi₂_mem).2
  rw [Finset.mem_inter] at hr₁ hr₂
  rcases eq_or_lt_of_le (Finset.min'_le I i₂ hi₂_mem) with heq | hlt
  · have hG_sub_i₁ : G ⊆ B i₁ := fun x hxG ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hG_sub (Finset.mem_coe.mpr hxG))
      have hjI : j ∈ I :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, x, Finset.mem_inter.mpr ⟨hxG, hj⟩⟩
      have hji : j = i₁ :=
        le_antisymm ((Finset.le_max' I j hjI).trans heq.symm.le) (Finset.min'_le I j hjI)
      subst hji; exact hj
    by_cases hcard2 : G.card ≤ 2
    · rcases eq_or_lt_of_le hn with rfl | hn3
      · have hle1 : (B i₁).card ≤ 1 := by
          by_contra! hgt1
          have hi1_0 : i₁.val = 0 := by omega
          rcases hasCup_or_hasCap_of_card_ge 4 2 2 le_rfl le_rfl rfl (B i₁) (hgen i₁) hgt1 with
            h | h
          · exact (hfree i₁).1 (by simpa [hi1_0] using h)
          · exact (hfree i₁).2 (by simpa [hi1_0] using h)
        exact (Finset.card_le_card hG_sub_i₁).trans_lt (hle1.trans_lt (by omega))
      · omega
    · push Not at hcard2
      obtain ⟨C₁, C₂, hC₁G, hC₂G, hC₁_cup, hC₂_cap, hsum_c⟩ :=
        exists_isCup_isCap_of_subset_chord_split
          ((hgen i₁).subset (Finset.coe_subset.mpr hG_sub_i₁)) hG_conv hcard2.le
      have hC₁_le : C₁.card ≤ i₁.val + 1 := by
        by_contra! hgt
        exact (hfree i₁).1 (HasCup.anti_length
          ⟨C₁, Finset.coe_subset.mpr (hC₁G.trans hG_sub_i₁), rfl, hC₁_cup⟩ hgt)
      have hC₂_le : C₂.card ≤ n - i₁.val - 1 := by
        by_contra! hgt
        exact (hfree i₁).2 (HasCap.anti_length
          ⟨C₂, Finset.coe_subset.mpr (hC₂G.trans hG_sub_i₁), rfl, hC₂_cap⟩ (by omega))
      have hi₁_lt : i₁.val < n - 1 := i₁.isLt; omega
  · have hcup₁ := isCup_inter_of_lt_of_parabolic_hierarchy hgen hsepX habove hG_conv hlt
      hr₂.1 hr₂.2
    have hcap₂ := isCap_inter_of_lt_of_parabolic_hierarchy hgen hsepX hbelow hG_conv hlt
      hr₁.1 hr₁.2
    have hcard₁ : (G ∩ B i₁).card ≤ i₁.val + 1 := by
      by_contra! hgt
      exact (hfree i₁).1 (HasCup.anti_length
        ⟨G ∩ B i₁, Finset.coe_subset.mpr Finset.inter_subset_right, rfl, hcup₁⟩ hgt)
    have hcard₂ : (G ∩ B i₂).card ≤ n - i₂.val - 1 := by
      by_contra! hgt
      exact (hfree i₂).2 (HasCap.anti_length
        ⟨G ∩ B i₂, Finset.coe_subset.mpr Finset.inter_subset_right, rfl, hcap₂⟩ (by omega))
    let M : Finset (Fin (n - 1)) := (I.erase i₁).erase i₂
    have hM_mem : ∀ j ∈ M, i₁ < j ∧ j < i₂ := fun j hjM ↦
      ⟨lt_of_le_of_ne (Finset.min'_le I j (Finset.mem_erase.mp (Finset.mem_erase.mp hjM).2).2)
        (Finset.mem_erase.mp (Finset.mem_erase.mp hjM).2).1.symm,
      lt_of_le_of_ne (Finset.le_max' I j (Finset.mem_erase.mp (Finset.mem_erase.mp hjM).2).2)
        (Finset.mem_erase.mp hjM).1⟩
    have hM_card : M.card ≤ i₂.val - i₁.val - 1 := by
      have hsub : M.image Fin.val ⊆ Finset.Ioo i₁.val i₂.val := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨j, hjM, rfl⟩
        exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp (hM_mem j hjM).1, Fin.lt_def.mp (hM_mem j hjM).2⟩
      have h1 := (Finset.card_image_of_injective M Fin.val_injective).symm
      have h2 := Finset.card_le_card hsub; have h3 := Nat.card_Ioo i₁.val i₂.val; omega
    have hM_sum : ∑ j ∈ M, (G ∩ B j).card ≤ M.card :=
      (Finset.sum_le_sum fun j hjM ↦ card_inter_le_one_of_parabolic_hierarchy hgen hsepX
        habove hbelow hparab hG_conv (hM_mem j hjM).1 (hM_mem j hjM).2
        hr₁.1 hr₁.2 hr₂.1 hr₂.2).trans_eq (by simp)
    have hsplit : ∑ i ∈ I, (G ∩ B i).card =
        (G ∩ B i₁).card + (G ∩ B i₂).card + ∑ j ∈ M, (G ∩ B j).card := by
      rw [← Finset.add_sum_erase I (fun i ↦ (G ∩ B i).card) hi₁_mem,
        ← Finset.add_sum_erase (I.erase i₁) (fun i ↦ (G ∩ B i).card)
          (Finset.mem_erase.mpr ⟨hlt.ne', hi₂_mem⟩)]
      dsimp [M]; ring
    have hi₁₂_val : i₁.val < i₂.val := Fin.lt_def.mp hlt
    have hi₂_lt : i₂.val < n - 1 := i₂.isLt; omega

/-- The union of a parabolic height-hierarchy family of planar generic blocks is planar
generic. -/
theorem isPlanarGeneric_iUnion_of_parabolic_hierarchy {m : ℕ}
    {B : Fin m → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i : Fin m, IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))))
    (hsepX : ∀ {i j : Fin m}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0)
    (habove : ∀ {i j : Fin m}, i < j →
      ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → ∀ b ∈ B j, StrictAboveLine a₁ a₂ b)
    (hbelow : ∀ {i j : Fin m}, i < j →
      ∀ b₁ ∈ B j, ∀ b₂ ∈ B j, b₁ ≠ b₂ → ∀ a ∈ B i, StrictBelowLine b₁ b₂ a)
    (hparab : ∀ {i j k : Fin m}, i < j → j < k →
      ∀ a ∈ B i, ∀ b ∈ B j, ∀ c ∈ B k, StrictBelowLine a c b) :
    IsPlanarGeneric (⋃ i : Fin m, (B i : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  have hswap : ∀ u v : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm u v ≠ 0 ↔ stdPlaneOrientation.areaForm v u ≠ 0 :=
    fun u v ↦ by rw [stdPlaneOrientation.areaForm_swap, neg_ne_zero]
  have hcyc : ∀ a b c : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (b - a) (c - a) =
        stdPlaneOrientation.areaForm (c - b) (a - b) :=
    fun a b c ↦ by simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hsorted_ne : ∀ {p q r : EuclideanSpace ℝ (Fin 2)},
      p ∈ ⋃ i : Fin m, (B i : Set _) → q ∈ ⋃ i : Fin m, (B i : Set _) →
      r ∈ ⋃ i : Fin m, (B i : Set _) →
      p ≠ q → p ≠ r → q ≠ r → p 0 ≤ q 0 → q 0 ≤ r 0 →
      stdPlaneOrientation.areaForm (q - p) (r - p) ≠ 0 := by
    intro p q r hp hq hr hpq hpr hqr hpq0 hqr0
    obtain ⟨ip, hip⟩ := Set.mem_iUnion.mp hp
    obtain ⟨iq, hiq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨ir, hir⟩ := Set.mem_iUnion.mp hr
    have hipq : ip ≤ iq := by by_contra! hgt; exact (hsepX hgt q hiq p hip).not_ge hpq0
    have hiqr : iq ≤ ir := by by_contra! hgt; exact (hsepX hgt r hir q hiq).not_ge hqr0
    rcases eq_or_lt_of_le hipq with rfl | hpq_lt <;>
      rcases eq_or_lt_of_le hiqr with rfl | hqr_lt
    · exact (hgen ip).areaForm_ne_zero hip hiq hir hpq hpr hqr
    · have h0 := lt_of_le_of_ne hpq0 ((hgen ip).fst_ne hip hiq hpq)
      exact ((strictAboveLine_iff_areaForm_pos h0).mp (habove hqr_lt p hip q hiq hpq r hir)).ne'
    · have h0 := lt_of_le_of_ne hqr0 ((hgen iq).fst_ne hiq hir hqr)
      have hsb := (strictBelowLine_iff_areaForm_neg h0).mp (hbelow hpq_lt q hiq r hir hqr p hip)
      rw [hcyc p q r]; exact hsb.ne
    · have h0 := hsepX (hpq_lt.trans hqr_lt) p hip r hir
      have hsb := (strictBelowLine_iff_areaForm_neg h0).mp
        (hparab hpq_lt hqr_lt p hip q hiq r hir)
      rw [stdPlaneOrientation.areaForm_swap]; exact neg_ne_zero.mpr hsb.ne
  have hhalf : ∀ {a b c : EuclideanSpace ℝ (Fin 2)},
      a ∈ ⋃ i : Fin m, (B i : Set _) → b ∈ ⋃ i : Fin m, (B i : Set _) →
      c ∈ ⋃ i : Fin m, (B i : Set _) → a ≠ b → a ≠ c → b ≠ c → a 0 ≤ b 0 →
      stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0 := by
    intro a b c ha hb hc hab hac hbc hab0
    rcases le_total (b 0) (c 0) with h2 | h2
    · exact hsorted_ne ha hb hc hab hac hbc hab0 h2
    · rcases le_total (a 0) (c 0) with h3 | h3
      · rw [hswap]; exact hsorted_ne ha hc hb hac hab hbc.symm h3 h2
      · rw [hcyc a b c, hcyc b c a]; exact hsorted_ne hc ha hb hac.symm hbc.symm hab h3 hab0
  refine ⟨fun p hp q hq r hr hpq hpr hqr ↦ ?_, fun p hp q hq h0 ↦ ?_⟩
  · rcases le_total (p 0) (q 0) with h | h
    · exact hhalf hp hq hr hpq hpr hqr h
    · rw [hcyc p q r, hswap]; exact hhalf hq hp hr hpq.symm hqr hpr h
  · obtain ⟨ip, hip⟩ := Set.mem_iUnion.mp hp
    obtain ⟨iq, hiq⟩ := Set.mem_iUnion.mp hq
    rcases lt_trichotomy ip iq with hlt | rfl | hgt
    · exact absurd h0 (hsepX hlt p hip q hiq).ne
    · exact (hgen ip).2 hip hiq h0
    · exact absurd h0.symm (hsepX hgt q hiq p hip).ne

/-- Any parabolic height-hierarchy family of `(i + 2, n - i)`-cup-cap-free planar generic blocks
(`i : Fin (n - 1)`, `2 ≤ n`) has an $n$-gon-free union. -/
theorem isPolygonFree_of_parabolic_hierarchy {n : ℕ} (hn : 2 ≤ n)
    {B : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i : Fin (n - 1), IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))))
    (hfree : ∀ i : Fin (n - 1),
      IsCupCapFree (B i : Set (EuclideanSpace ℝ (Fin 2))) (i.val + 2) (n - i.val))
    (hsepX : ∀ {i j : Fin (n - 1)}, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 < b 0)
    (habove : ∀ {i j : Fin (n - 1)}, i < j →
      ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → ∀ b ∈ B j, StrictAboveLine a₁ a₂ b)
    (hbelow : ∀ {i j : Fin (n - 1)}, i < j →
      ∀ b₁ ∈ B j, ∀ b₂ ∈ B j, b₁ ≠ b₂ → ∀ a ∈ B i, StrictBelowLine b₁ b₂ a)
    (hparab : ∀ {i j k : Fin (n - 1)}, i < j → j < k →
      ∀ a ∈ B i, ∀ b ∈ B j, ∀ c ∈ B k, StrictBelowLine a c b) :
    IsPolygonFree (⋃ i : Fin (n - 1), (B i : Set (EuclideanSpace ℝ (Fin 2)))) n := by
  rw [isPolygonFree_iff, hasConvexNGon_iff]
  rintro ⟨G, hG_sub, hG_card, hG_conv⟩
  have hlt := isInPlanarConvexPosition_height_hierarchy_card_lt hn hgen hfree hsepX habove hbelow
    hparab hG_sub hG_conv
  omega

private lemma isCupCapFree_image_scale_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : EuclideanSpace ℝ (Fin 2)) (Q : Finset (EuclideanSpace ℝ (Fin 2))) {k l : ℕ}
    (hQ : IsCupCapFree (Q : Set (EuclideanSpace ℝ (Fin 2))) k l) :
    IsCupCapFree ((Q.image (fun q ↦ planarAnisoScale α β q + t) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) k l := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ planarAnisoScale α β q + t
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ planarAnisoScale α⁻¹ β⁻¹ (p + (-t))
  have hgf : ∀ q, g (f q) = q := fun q ↦ by rw [ext_fin_two]; simp [f, g, hα.ne', hβ.ne']
  have hginj : Function.Injective g := fun _ _ h ↦
    add_right_cancel (planarAnisoScale_injective (inv_ne_zero hα.ne') (inv_ne_zero hβ.ne') h)
  have hsubQ : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ((Q.image f : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) →
      ((C.image g : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro C hC x hx
    rw [Finset.coe_image] at hx hC
    rcases hx with ⟨y, hy, rfl⟩
    rcases hC hy with ⟨q, hq, rfl⟩
    rw [hgf]; exact Finset.mem_coe.mpr hq
  have himg : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
      C.image g = (C.image (· + (-t))).image (planarAnisoScale α⁻¹ β⁻¹) := fun C ↦ by
    rw [Finset.image_image]; rfl
  rw [isCupCapFree_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hCQ, hCc, hC⟩
    refine hQ.1 ⟨C.image g, hsubQ C hCQ, (Finset.card_image_of_injective C hginj).trans hCc, ?_⟩
    rwa [himg, isCup_image_planarAnisoScale_iff (inv_pos.mpr hα) (inv_pos.mpr hβ),
      isCup_image_add_right_iff]
  · rintro ⟨C, hCQ, hCc, hC⟩
    refine hQ.2 ⟨C.image g, hsubQ C hCQ, (Finset.card_image_of_injective C hginj).trans hCc, ?_⟩
    rwa [himg, isCap_image_planarAnisoScale_iff (inv_pos.mpr hα) (inv_pos.mpr hβ),
      isCap_image_add_right_iff]

/-- **Erdős–Szekeres (1961) explicit lower-bound construction**: for every $n \ge 2$, placing
flattened and scaled `(i + 2, n - i)`-cup-cap-free sets inside tiny rectangles around
`(i + 1, (i + 1)^2)` (`i = 0, ..., n - 2`) yields a planar set of cardinality $2^{n - 2}$ in
affine general position avoiding convex $n$-gons. -/
theorem erdosSzekeresPolygonLowerBound_block {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 2 ^ (n - 2) ∧
      EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n := by
  classical
  have hex : ∀ i : Fin (n - 1), ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneric (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapFree (Q : Set (EuclideanSpace ℝ (Fin 2))) (i.val + 2) (n - i.val) ∧
      Q.card = (n - 2).choose i.val := fun i ↦ by
    obtain ⟨Q, hQg, hQf, hQc⟩ := exists_isCupCapFree_card_eq ((i.val + 2) + (n - i.val))
      (i.val + 2) (n - i.val) (by omega) (by have := i.isLt; omega) rfl
    rw [show (i.val + 2) + (n - i.val) - 4 = n - 2 by have := i.isLt; omega,
      show i.val + 2 - 2 = i.val by omega] at hQc
    exact ⟨Q, hQg, hQf, hQc⟩
  choose Q hQ_gen hQ_free hQ_card using hex
  let δx : ℝ := 1 / (8 * (n : ℝ) ^ 2 + 4)
  let δy : ℝ := 1 / (8 * (n : ℝ))
  let ε : ℝ := 1 / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδx_pos : 0 < δx := by dsimp [δx]; positivity
  have hδy_pos : 0 < δy := by dsimp [δy]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hδx_lt : 2 * δx < 1 := by
    dsimp [δx]; rw [mul_one_div, div_lt_one (by positivity)]; nlinarith
  have hheight : 2 * δy + ε * (n : ℝ) < 3 := by
    dsimp [δy, ε]
    have h1 : 2 * (1 / (8 * (n : ℝ))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 : (1 / (2 * (n : ℝ))) * (n : ℝ) = 1 / 2 := by field_simp
    linarith
  have hparab_err : 6 * δx * (n : ℝ) ^ 2 + 2 * δy * (n : ℝ) < 2 := by
    dsimp [δx, δy]
    have h1 : 6 * (1 / (8 * (n : ℝ) ^ 2 + 4)) * (n : ℝ) ^ 2 < 1 := by
      rw [mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith
    have h2 : 2 * (1 / (8 * (n : ℝ))) * (n : ℝ) = 1 / 4 := by field_simp; ring
    linarith
  let Xmax : ℝ := 1 + ∑ i : Fin (n - 1), ∑ q ∈ Q i, |q 0|
  let Ymax : ℝ := 1 + ∑ i : Fin (n - 1), ∑ q ∈ Q i, |q 1|
  let Mslope : ℝ := 1 + ∑ i : Fin (n - 1), ∑ a ∈ Q i, ∑ b ∈ Q i, |planarSlope a b|
  have hXmax_ge : 1 ≤ Xmax :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hYmax_ge : 1 ≤ Ymax :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hMslope_ge : 1 ≤ Mslope := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let α : ℝ := δx / Xmax
  let β : ℝ := min (δy / Ymax) (ε * α / Mslope)
  have hα_pos : 0 < α := div_pos hδx_pos (by linarith)
  have hβ_pos : 0 < β :=
    lt_min (div_pos hδy_pos (by linarith)) (div_pos (mul_pos hε_pos hα_pos) (by linarith))
  let center : Fin (n - 1) → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ planarPoint ((i.val : ℝ) + 1) (((i.val : ℝ) + 1) ^ 2)
  let B : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ (Q i).image (fun q ↦ planarAnisoScale α β q + center i)
  have hmap_inj : ∀ i : Fin (n - 1),
      Function.Injective (fun q ↦ planarAnisoScale α β q + center i) := fun _ _ _ h ↦
    planarAnisoScale_injective hα_pos.ne' hβ_pos.ne' (add_right_cancel h)
  have hB_card : ∀ i : Fin (n - 1), (B i).card = (n - 2).choose i.val := fun i ↦ by
    rw [Finset.card_image_of_injective _ (hmap_inj i), hQ_card i]
  have hB_gen : ∀ i : Fin (n - 1), IsPlanarGeneric (B i : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    have himg : (B i : Set (EuclideanSpace ℝ (Fin 2))) =
        (· + center i) '' (planarAnisoScale α β '' (Q i : Set (EuclideanSpace ℝ (Fin 2)))) := by
      simp only [B, Finset.coe_image, Set.image_image]
    rw [himg, isPlanarGeneric_image_add_right,
      isPlanarGeneric_image_planarAnisoScale hα_pos hβ_pos]
    exact hQ_gen i
  have hB_free : ∀ i : Fin (n - 1),
      IsCupCapFree (B i : Set (EuclideanSpace ℝ (Fin 2))) (i.val + 2) (n - i.val) :=
    fun i ↦ isCupCapFree_image_scale_add hα_pos hβ_pos (center i) (Q i) (hQ_free i)
  have hball : ∀ i : Fin (n - 1), ∀ p ∈ B i,
      |p 0 - ((i.val : ℝ) + 1)| ≤ δx ∧ |p 1 - ((i.val : ℝ) + 1) ^ 2| ≤ δy := by
    intro i p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hq_le : ∀ k : Fin 2, |q k| ≤ 1 + ∑ j : Fin (n - 1), ∑ x ∈ Q j, |x k| := fun k ↦
      (Finset.single_le_sum (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ |x k|)
        (fun _ _ ↦ abs_nonneg _) hq).trans <|
      (Finset.single_le_sum (f := fun j : Fin (n - 1) ↦ ∑ x ∈ Q j, |x k|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    refine ⟨?_, ?_⟩
    · rw [show (planarAnisoScale α β q + center i) 0 - ((i.val : ℝ) + 1) = α * q 0 by simp [center],
        abs_mul, abs_of_pos hα_pos]
      exact (mul_le_mul_of_nonneg_left (hq_le 0) hα_pos.le).trans_eq
        (div_mul_cancel₀ δx (by linarith))
    · rw [show (planarAnisoScale α β q + center i) 1 - ((i.val : ℝ) + 1) ^ 2 = β * q 1 by
        simp [center], abs_mul, abs_of_pos hβ_pos]
      exact (mul_le_mul (min_le_left _ _) (hq_le 1) (abs_nonneg _) (by positivity)).trans_eq
        (div_mul_cancel₀ δy (by linarith))
  have hslope : ∀ i : Fin (n - 1), ∀ a ∈ B i, ∀ b ∈ B i, a ≠ b → |planarSlope a b| ≤ ε := by
    intro i a ha b hb _
    rcases Finset.mem_image.mp ha with ⟨qa, hqa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨qb, hqb, rfl⟩
    have hsl_le : |planarSlope qa qb| ≤ Mslope :=
      (Finset.single_le_sum (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ |planarSlope qa y|)
        (fun _ _ ↦ abs_nonneg _) hqb).trans <|
      (Finset.single_le_sum (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
          ∑ y ∈ Q i, |planarSlope x y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hqa).trans <|
      (Finset.single_le_sum (f := fun j : Fin (n - 1) ↦
          ∑ x ∈ Q j, ∑ y ∈ Q j, |planarSlope x y|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    rw [planarSlope_add_right, planarSlope_planarAnisoScale, abs_mul,
      abs_of_pos (div_pos hβ_pos hα_pos)]
    have hdiv_le : β / α ≤ ε / Mslope := by
      rw [div_le_div_iff₀ hα_pos (by linarith)]
      have h := mul_le_mul_of_nonneg_right (min_le_right (δy / Ymax) (ε * α / Mslope))
        (by linarith : 0 ≤ Mslope)
      rw [div_mul_cancel₀ _ (by linarith)] at h; linarith
    exact (mul_le_mul hdiv_le hsl_le (abs_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ ε (by linarith))
  obtain ⟨hsepX, habove, hbelow, hparab⟩ :=
    height_hierarchy_of_parabolic_balls hn hB_gen hδx_pos.le hδy_pos.le hε_pos.le
      hδx_lt hheight hparab_err hball hslope
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.biUnion B
  have hP_coe : (P : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ i : Fin (n - 1), (B i : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp [P]
  have hP_disj :
      ((Finset.univ : Finset (Fin (n - 1))) : Set (Fin (n - 1))).PairwiseDisjoint B :=
    fun i _ j _ hij ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      exacts [(hsepX hlt x hxi x hxj).ne rfl, (hsepX hgt x hxj x hxi).ne rfl]
  have hP_card : P.card = 2 ^ (n - 2) := by
    rw [Finset.card_biUnion hP_disj,
      Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hB_card i),
      ← Finset.sum_range (fun i ↦ (n - 2).choose i),
      show n - 1 = (n - 2) + 1 by omega, Nat.sum_range_choose]
  exact ⟨P, hP_card,
    hP_coe ▸ (isPlanarGeneric_iUnion_of_parabolic_hierarchy hB_gen hsepX habove hbelow
      hparab).inAffineGeneralPosition,
    hP_coe ▸ isPolygonFree_of_parabolic_hierarchy hn hB_gen hB_free hsepX habove hbelow hparab⟩

/-- **Erdős–Szekeres Lower Bound (1961)**: for all $n \ge 2$,
`2 ^ (n - 2) ≤ planarPolygonRamsey n`. -/
theorem pow_sub_two_le_planarPolygonRamsey {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 2) ≤ planarPolygonRamsey n := by
  obtain ⟨P, hcard, hgen, hfree⟩ := erdosSzekeresPolygonLowerBound_block hn
  rw [← hcard]
  exact le_csSup (planarPolygonRamsey_set_bddAbove hn) ⟨P, rfl, hgen, hfree⟩

/-- Exact Happy Ending evaluation: `planarPolygonRamsey 4 = 4`. -/
@[simp]
theorem planarPolygonRamsey_four : planarPolygonRamsey 4 = 4 := by
  apply le_antisymm
  · refine csSup_le (planarPolygonRamsey_set_nonempty (by omega)) ?_
    rintro m ⟨P, hcard, hgen, hfree⟩
    rw [isPolygonFree_iff] at hfree
    by_contra! hgt
    exact hfree (hasConvexNGon_four_of_five_le hgen (by omega))
  · simpa using pow_sub_two_le_planarPolygonRamsey (by omega : 2 ≤ 4)

end ErdosSzekeresLowerBound

/-! ### Canonical Open Conjecture Definition -/

section ErdosSzekeresPolygonConjecture

/-- **Erdős–Szekeres Convex Polygon Conjecture (1935)**: for every integer $n \ge 2$,
`planarPolygonRamsey n = 2 ^ (n - 2)` (equivalently, every $2^{n - 2} + 1$ planar points in affine
general position contain a convex $n$-gon). Proved in the literature for $n \le 6$ and established
here for $n = 2, 3, 4$. -/
def ErdosSzekeresPolygonConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → planarPolygonRamsey n = 2 ^ (n - 2)

theorem erdosSzekeresPolygonConjecture_def :
    ErdosSzekeresPolygonConjecture =
      (∀ n : ℕ, 2 ≤ n → planarPolygonRamsey n = 2 ^ (n - 2)) := by
  rfl

@[simp, grind =]
theorem erdosSzekeresPolygonConjecture_iff :
    ErdosSzekeresPolygonConjecture ↔
      ∀ n : ℕ, 2 ≤ n → planarPolygonRamsey n = 2 ^ (n - 2) :=
  Iff.rfl

end ErdosSzekeresPolygonConjecture

end EuclideanGeometry
