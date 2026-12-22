module

public import PaperLib.Geometry.Euclidean.ConvexPosition
public import PaperLib.Geometry.Euclidean.CupCap.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Planar Carathéodory Triangles, Slope Chains, and Perturbations

This module develops planar barycentric triangle characterizations via
`stdPlaneOrientation.areaForm`, Carathéodory decomposition theorems for points in convex hulls
under affine general position,
slope-chain inequalities for points strictly inside a triangle, a four-point interior-triangle
characterization of planar convex position, and orientation-preserving horizontal perturbations to
planar generic sets, all proved under standard Lean axioms.

## Main declarations

* **Area-form barycentric identities and interior triangles**:
  `EuclideanGeometry.areaForm_vsub_cyclic`, `EuclideanGeometry.areaForm_barycentric_sum_eq`,
  `EuclideanGeometry.areaForm_barycentric_smul_eq`,
  `EuclideanGeometry.areaForm_vsub_left_of_barycentric`,
  `EuclideanGeometry.areaForm_vsub_mid_of_barycentric`,
  `EuclideanGeometry.areaForm_vsub_right_of_barycentric`,
  `EuclideanGeometry.mem_interior_convexHull_triple_of_pos_barycentric`,
  `EuclideanGeometry.exists_pos_barycentric_of_mem_interior_convexHull_triple`,
  `EuclideanGeometry.mem_interior_convexHull_triple_iff_areaForm`,
  `EuclideanGeometry.mem_interior_convexHull_triple_iff_areaForm_pos_iff`.
* **Planar Carathéodory triangle theorems**:
  `EuclideanGeometry.exists_pos_barycentric_of_mem_convexHull`,
  `EuclideanGeometry.exists_triangle_of_mem_convexHull_union`,
  `EuclideanGeometry.exists_sorted_triangle_of_mem_convexHull_union`,
  `EuclideanGeometry.split_two_one_of_not_subset_pair`.
* **Barycentric slope chains and line sides**:
  `EuclideanGeometry.fst_lt_of_pos_barycentric`,
  `EuclideanGeometry.strictLineSides_of_mem_pos_barycentric_above`,
  `EuclideanGeometry.strictLineSides_of_mem_pos_barycentric_below`,
  `EuclideanGeometry.slope_chain_of_mem_pos_barycentric_triangle`,
  `EuclideanGeometry.planarSlope_left_lt_of_mem_pos_barycentric_above`,
  `EuclideanGeometry.slope_chain_of_mem_pos_barycentric_triangle_below`,
  `EuclideanGeometry.planarSlope_right_lt_of_mem_pos_barycentric_below`,
  `EuclideanGeometry.slope_chain_of_mem_pos_barycentric_triangle_mid_right`.
* **Convex-position characterization and planar generic perturbation**:
  `EuclideanGeometry.not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple`,
  `EuclideanGeometry.isInPlanarConvexPosition_iff_of_areaForm_pos_iff`,
  `EuclideanGeometry.isInPlanarConvexPosition_insert_iff_of_areaForm_iff`,
  `EuclideanGeometry.hasConvexNGon_insert_iff_of_isInPlanarConvexPosition_equiv`,
  `EuclideanGeometry.exists_perturbation_isPlanarGeneric_insert`.

## References

* Gábor Damásdi, Zichao Dong, Manfred Scheucher, Ji Zeng, *Saturation results around the
  Erdős–Szekeres problem*, arXiv:2312.01223 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open scoped EuclideanSpace

/-! ### Area-Form Barycentric Identities and Interior Triangles -/

section PlanarBarycentricArea

/-- Cyclic invariance of `stdPlaneOrientation.areaForm` on a planar triangle `(a, b, c)`. -/
theorem areaForm_vsub_cyclic (a b c : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (b - a) (c - a) =
      stdPlaneOrientation.areaForm (c - b) (a - b) := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

/-- The signed areas of the three subtriangles formed with a point `x` sum to the signed area
of `(a, b, c)`. -/
theorem areaForm_barycentric_sum_eq (a b c x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (c - b) (x - b) +
        stdPlaneOrientation.areaForm (a - c) (x - c) +
        stdPlaneOrientation.areaForm (b - a) (x - a) =
      stdPlaneOrientation.areaForm (b - a) (c - a) := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

/-- Cramer's rule identity expressing `areaForm (b - a) (c - a) • x` as a combination of the
vertices `(a, b, c)` weighted by the three subtriangle area forms. -/
theorem areaForm_barycentric_smul_eq (a b c x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (c - b) (x - b) • a +
        stdPlaneOrientation.areaForm (a - c) (x - c) • b +
        stdPlaneOrientation.areaForm (b - a) (x - a) • c =
      stdPlaneOrientation.areaForm (b - a) (c - a) • x := by
  apply ext_fin_two.mpr
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply,
    PiLp.sub_apply]
  constructor <;> ring

/-- First barycentric area identity: for `q = w₀ • a + w₁ • b + w₂ • c` with `w₀ + w₁ + w₂ = 1`,
`stdPlaneOrientation.areaForm (c - b) (q - b)` equals
`w₀ * stdPlaneOrientation.areaForm (b - a) (c - a)`. -/
theorem areaForm_vsub_left_of_barycentric {a b c q : EuclideanSpace ℝ (Fin 2)}
    {w₀ w₁ w₂ : ℝ} (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    stdPlaneOrientation.areaForm (c - b) (q - b) =
      w₀ * stdPlaneOrientation.areaForm (b - a) (c - a) := by
  subst hq
  have hw₂ : w₂ = 1 - w₀ - w₁ := by linarith
  rw [hw₂]
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Second barycentric area identity: for `q = w₀ • a + w₁ • b + w₂ • c` with `w₀ + w₁ + w₂ = 1`,
`stdPlaneOrientation.areaForm (a - c) (q - c)` equals
`w₁ * stdPlaneOrientation.areaForm (b - a) (c - a)`. -/
theorem areaForm_vsub_mid_of_barycentric {a b c q : EuclideanSpace ℝ (Fin 2)}
    {w₀ w₁ w₂ : ℝ} (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    stdPlaneOrientation.areaForm (a - c) (q - c) =
      w₁ * stdPlaneOrientation.areaForm (b - a) (c - a) := by
  subst hq
  have hw₂ : w₂ = 1 - w₀ - w₁ := by linarith
  rw [hw₂]
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Third barycentric area identity: for `q = w₀ • a + w₁ • b + w₂ • c` with `w₀ + w₁ + w₂ = 1`,
`stdPlaneOrientation.areaForm (b - a) (q - a)` equals
`w₂ * stdPlaneOrientation.areaForm (b - a) (c - a)`. -/
theorem areaForm_vsub_right_of_barycentric {a b c q : EuclideanSpace ℝ (Fin 2)}
    {w₀ w₁ w₂ : ℝ} (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    stdPlaneOrientation.areaForm (b - a) (q - a) =
      w₂ * stdPlaneOrientation.areaForm (b - a) (c - a) := by
  subst hq
  have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith
  rw [hw₀]
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private noncomputable def planarTriangleBasis {a b c : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![a, b, c]) :
    AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![a, b, c], hind, (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)⟩

private lemma range_planarTriangleBasis {a b c : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![a, b, c]) :
    Set.range (planarTriangleBasis hind) = ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  change Set.range ![a, b, c] = {a, b, c}
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, IsEmpty.exists_iff, or_false]
  tauto

/-- A strictly positive barycentric combination of an affinely independent planar triangle lies in
the interior of its convex hull. -/
theorem mem_interior_convexHull_triple_of_pos_barycentric
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hind : AffineIndependent ℝ ![a, b, c])
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let B := planarTriangleBasis hind
  rw [← range_planarTriangleBasis hind, B.interior_convexHull]
  have hsum_w : ∑ i : Fin 3, ![w₀, w₁, w₂] i = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hcomb : Finset.univ.affineCombination ℝ B ![w₀, w₁, w₂] = q := by
    change Finset.univ.affineCombination ℝ ![a, b, c] ![w₀, w₁, w₂] = q
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_w, Fin.sum_univ_three]
    simpa [add_assoc] using hq.symm
  intro i
  rw [← hcomb, B.coord_apply_combination_of_mem (Finset.mem_univ i) hsum_w]
  fin_cases i <;> assumption

/-- Every point in the interior of the convex hull of an affinely independent planar triangle has
strictly positive barycentric coordinates summing to `1`. -/
theorem exists_pos_barycentric_of_mem_interior_convexHull_triple
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hind : AffineIndependent ℝ ![a, b, c])
    (hq : q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      q = w₀ • a + w₁ • b + w₂ • c := by
  let B := planarTriangleBasis hind
  rw [← range_planarTriangleBasis hind, B.interior_convexHull] at hq
  refine ⟨B.coord 0 q, B.coord 1 q, B.coord 2 q, hq 0, hq 1, hq 2, ?_, ?_⟩
  · have hsum := B.sum_coord_apply_eq_one q
    rw [Fin.sum_univ_three] at hsum
    linarith
  · have hsum := B.sum_coord_apply_eq_one q
    have hself := B.affineCombination_coord_eq_self q
    change Finset.univ.affineCombination ℝ ![a, b, c] (fun i ↦ B.coord i q) = q at hself
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three] at hself
    simpa [add_assoc] using hself.symm

/-- Oriented-area characterization of membership in the interior of the convex hull of an
affinely independent planar triangle `(a, b, c)`. -/
theorem mem_interior_convexHull_triple_iff_areaForm
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hind : AffineIndependent ℝ ![a, b, c]) :
    q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      (0 < stdPlaneOrientation.areaForm (b - a) (c - a) ∧
          0 < stdPlaneOrientation.areaForm (c - b) (q - b) ∧
          0 < stdPlaneOrientation.areaForm (a - c) (q - c) ∧
          0 < stdPlaneOrientation.areaForm (b - a) (q - a)) ∨
        (stdPlaneOrientation.areaForm (b - a) (c - a) < 0 ∧
          stdPlaneOrientation.areaForm (c - b) (q - b) < 0 ∧
          stdPlaneOrientation.areaForm (a - c) (q - c) < 0 ∧
          stdPlaneOrientation.areaForm (b - a) (q - a) < 0) := by
  have hne : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0 :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mpr hind
  constructor
  · intro hq
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hq_eq⟩ :=
      exists_pos_barycentric_of_mem_interior_convexHull_triple hind hq
    rw [areaForm_vsub_left_of_barycentric hsum hq_eq,
      areaForm_vsub_mid_of_barycentric hsum hq_eq,
      areaForm_vsub_right_of_barycentric hsum hq_eq]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      exact ⟨hneg, mul_neg_of_pos_of_neg hw₀ hneg, mul_neg_of_pos_of_neg hw₁ hneg,
        mul_neg_of_pos_of_neg hw₂ hneg⟩
    · left
      exact ⟨hpos, mul_pos hw₀ hpos, mul_pos hw₁ hpos, mul_pos hw₂ hpos⟩
  · intro h
    let Δ := stdPlaneOrientation.areaForm (b - a) (c - a)
    let w₀ := stdPlaneOrientation.areaForm (c - b) (q - b) / Δ
    let w₁ := stdPlaneOrientation.areaForm (a - c) (q - c) / Δ
    let w₂ := stdPlaneOrientation.areaForm (b - a) (q - a) / Δ
    have hsum : w₀ + w₁ + w₂ = 1 := by
      dsimp [w₀, w₁, w₂]
      rw [← add_div, ← add_div, areaForm_barycentric_sum_eq]
      exact div_self hne
    have hq_eq : q = w₀ • a + w₁ • b + w₂ • c := by
      have hsmul : Δ • q = Δ • (w₀ • a + w₁ • b + w₂ • c) := by
        dsimp [w₀, w₁, w₂, Δ]
        rw [← areaForm_barycentric_smul_eq a b c q]
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ hne]
      exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hne hsmul
    rcases h with ⟨hΔ, h0, h1, h2⟩ | ⟨hΔ, h0, h1, h2⟩
    · exact mem_interior_convexHull_triple_of_pos_barycentric hind
        (div_pos h0 hΔ) (div_pos h1 hΔ) (div_pos h2 hΔ) hsum hq_eq
    · exact mem_interior_convexHull_triple_of_pos_barycentric hind
        (div_pos_of_neg_of_neg h0 hΔ) (div_pos_of_neg_of_neg h1 hΔ)
        (div_pos_of_neg_of_neg h2 hΔ) hsum hq_eq

/-- Under affine general position of `{q, a, b, c}`, `q ∈ interior (convexHull ℝ {a, b, c})` holds
iff the signed areas of `(b - a, c - a)`, `(c - b, q - b)`, `(a - c, q - c)`, and
`(b - a, q - a)` all have the same strict positivity sign. -/
theorem mem_interior_convexHull_triple_iff_areaForm_pos_iff
    {a b c q : EuclideanSpace ℝ (Fin 2)}
    (hgen : EuclideanSpace.InAffineGeneralPosition
      ({q, a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (hqa : q ≠ a) (hqb : q ≠ b) (hqc : q ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      (0 < stdPlaneOrientation.areaForm (b - a) (c - a) ↔
          0 < stdPlaneOrientation.areaForm (c - b) (q - b)) ∧
        (0 < stdPlaneOrientation.areaForm (b - a) (c - a) ↔
          0 < stdPlaneOrientation.areaForm (a - c) (q - c)) ∧
        (0 < stdPlaneOrientation.areaForm (b - a) (c - a) ↔
          0 < stdPlaneOrientation.areaForm (b - a) (q - a)) := by
  have hne_all := (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen
  have hΔ : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0 :=
    hne_all a (by simp) b (by simp) c (by simp) hab hac hbc
  have hα₀ : stdPlaneOrientation.areaForm (c - b) (q - b) ≠ 0 :=
    hne_all b (by simp) c (by simp) q (by simp) hbc hqb.symm hqc.symm
  have hα₁ : stdPlaneOrientation.areaForm (a - c) (q - c) ≠ 0 :=
    hne_all c (by simp) a (by simp) q (by simp) hac.symm hqc.symm hqa.symm
  have hα₂ : stdPlaneOrientation.areaForm (b - a) (q - a) ≠ 0 :=
    hne_all a (by simp) b (by simp) q (by simp) hab hqa.symm hqb.symm
  have hind : AffineIndependent ℝ ![a, b, c] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp hΔ
  rw [mem_interior_convexHull_triple_iff_areaForm hind]
  constructor
  · rintro (⟨hd, h0, h1, h2⟩ | ⟨hd, h0, h1, h2⟩)
    · exact ⟨⟨fun _ ↦ h0, fun _ ↦ hd⟩, ⟨fun _ ↦ h1, fun _ ↦ hd⟩, ⟨fun _ ↦ h2, fun _ ↦ hd⟩⟩
    · exact ⟨⟨fun h ↦ absurd h hd.not_gt, fun h ↦ absurd h h0.not_gt⟩,
        ⟨fun h ↦ absurd h hd.not_gt, fun h ↦ absurd h h1.not_gt⟩,
        ⟨fun h ↦ absurd h hd.not_gt, fun h ↦ absurd h h2.not_gt⟩⟩
  · rintro ⟨e0, e1, e2⟩
    rcases lt_or_gt_of_ne hΔ with hd | hd
    · right
      refine ⟨hd, (lt_or_gt_of_ne hα₀).resolve_right (fun h ↦ hd.not_gt (e0.mpr h)),
        (lt_or_gt_of_ne hα₁).resolve_right (fun h ↦ hd.not_gt (e1.mpr h)),
        (lt_or_gt_of_ne hα₂).resolve_right (fun h ↦ hd.not_gt (e2.mpr h))⟩
    · left
      exact ⟨hd, e0.mp hd, e1.mp hd, e2.mp hd⟩

end PlanarBarycentricArea

/-! ### Planar Carathéodory Triangle Theorems -/

section PlanarCaratheodory

/-- **Planar Carathéodory triangle theorem**: if `q ∈ convexHull ℝ S`, `q ∉ S`, and
`insert q S` is in affine general position in `ℝ²`, then `q` is a strictly positive barycentric
combination of three pairwise distinct points `a, b, c ∈ S` and lies in the interior of
`convexHull ℝ {a, b, c}`. -/
theorem exists_pos_barycentric_of_mem_convexHull
    {S : Set (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ convexHull ℝ S) (hqS : q ∉ S)
    (hgen : EuclideanSpace.InAffineGeneralPosition (insert q S)) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        q = w₀ • a + w₁ • b + w₂ • c ∧
        q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨ι, _, z, w, hzS, hind, hw_pos, hw_sum, hq_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hq
  have hle : Fintype.card ι ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at h2
    omega
  have hne0 : Fintype.card ι ≠ 0 := by
    intro h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp at hw_sum
  have hne1 : Fintype.card ι ≠ 1 := by
    intro h1
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    have hw1 : w i₀ = 1 := by
      rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ absurd (hi₀ b) hb)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hw_sum
      exact hw_sum
    have hq_eq : q = z i₀ := by
      rw [← hq_sum, Finset.sum_eq_single i₀ (fun b _ hb ↦ absurd (hi₀ b) hb)
        (fun h ↦ absurd (Finset.mem_univ i₀) h), hw1, one_smul]
    exact hqS (hq_eq ▸ hzS (Set.mem_range_self i₀))
  have hne2 : Fintype.card ι ≠ 2 := by
    intro h2
    let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq h2).symm
    let p₀ := z (e 0)
    let p₁ := z (e 1)
    let c₀ := w (e 0)
    let c₁ := w (e 1)
    have hp01 : p₀ ≠ p₁ := fun h ↦ by
      have h01 : (0 : Fin 2) = 1 := e.injective (hind.injective h)
      exact absurd h01 (by decide)
    have hp0q : p₀ ≠ q := fun h ↦ hqS (h ▸ hzS (Set.mem_range_self (e 0)))
    have hp1q : p₁ ≠ q := fun h ↦ hqS (h ▸ hzS (Set.mem_range_self (e 1)))
    have hsum2 : c₀ + c₁ = 1 := by
      simpa [c₀, c₁, Fin.sum_univ_two] using (Equiv.sum_comp e w).trans hw_sum
    have hq2 : q = c₀ • p₀ + c₁ • p₁ := by
      simpa [c₀, c₁, p₀, p₁, Fin.sum_univ_two] using
        ((Equiv.sum_comp e (fun i ↦ w i • z i)).trans hq_sum).symm
    have hsub : q - p₀ = c₁ • (p₁ - p₀) := by
      have hc0 : c₀ = 1 - c₁ := by linarith
      rw [hq2, hc0, sub_smul, one_smul, smul_sub]
      abel
    have harea0 : stdPlaneOrientation.areaForm (p₁ - p₀) (q - p₀) = 0 := by
      rw [hsub, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero]
    have harea_ne : stdPlaneOrientation.areaForm (p₁ - p₀) (q - p₀) ≠ 0 :=
      (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen
        p₀ (Set.mem_insert_of_mem q (hzS (Set.mem_range_self (e 0))))
        p₁ (Set.mem_insert_of_mem q (hzS (Set.mem_range_self (e 1))))
        q (Set.mem_insert q S) hp01 hp0q hp1q
    exact harea_ne harea0
  have h3 : Fintype.card ι = 3 := by omega
  let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq h3).symm
  let a := z (e 0)
  let b := z (e 1)
  let c := z (e 2)
  let w₀ := w (e 0)
  let w₁ := w (e 1)
  let w₂ := w (e 2)
  have hab : a ≠ b := fun h ↦ by
    have : (0 : Fin 3) = 1 := e.injective (hind.injective h)
    exact absurd this (by decide)
  have hac : a ≠ c := fun h ↦ by
    have : (0 : Fin 3) = 2 := e.injective (hind.injective h)
    exact absurd this (by decide)
  have hbc : b ≠ c := fun h ↦ by
    have : (1 : Fin 3) = 2 := e.injective (hind.injective h)
    exact absurd this (by decide)
  have hsum3 : w₀ + w₁ + w₂ = 1 := by
    simpa [w₀, w₁, w₂, Fin.sum_univ_three, add_assoc] using (Equiv.sum_comp e w).trans hw_sum
  have hq3 : q = w₀ • a + w₁ • b + w₂ • c := by
    simpa [w₀, w₁, w₂, a, b, c, Fin.sum_univ_three, add_assoc] using
      ((Equiv.sum_comp e (fun i ↦ w i • z i)).trans hq_sum).symm
  have hind3 : AffineIndependent ℝ ![a, b, c] := by
    have heq : ![a, b, c] = z ∘ e := by
      ext i; fin_cases i <;> rfl
    rw [heq]
    exact hind.comp_embedding e.toEmbedding
  refine ⟨a, hzS (Set.mem_range_self (e 0)), b, hzS (Set.mem_range_self (e 1)),
    c, hzS (Set.mem_range_self (e 2)), hab, hac, hbc, w₀, w₁, w₂,
    hw_pos (e 0), hw_pos (e 1), hw_pos (e 2), hsum3, hq3, ?_⟩
  exact mem_interior_convexHull_triple_of_pos_barycentric hind3
    (hw_pos (e 0)) (hw_pos (e 1)) (hw_pos (e 2)) hsum3 hq3

/-- **Planar Carathéodory union-splitting theorem**: if `q ∈ convexHull ℝ (A ∪ B)` does not lie in
`convexHull ℝ A` or `convexHull ℝ B`, and `insert q (A ∪ B)` is in affine general position, then
`q` lies in the interior of a mixed triangle `{a, b, c} ⊆ A ∪ B` meeting both `A \ B` and
`B \ A`. -/
theorem exists_triangle_of_mem_convexHull_union
    {A B : Set (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ convexHull ℝ (A ∪ B)) (hqA : q ∉ convexHull ℝ A) (hqB : q ∉ convexHull ℝ B)
    (hgen : EuclideanSpace.InAffineGeneralPosition (insert q (A ∪ B))) :
    ∃ a ∈ A ∪ B, ∃ b ∈ A ∪ B, ∃ c ∈ A ∪ B,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ (({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) ∧
      ¬ (({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B) ∧
      q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        q = w₀ • a + w₁ • b + w₂ • c := by
  have hqAB : q ∉ A ∪ B := by
    rintro (h | h)
    · exact hqA (subset_convexHull ℝ A h)
    · exact hqB (subset_convexHull ℝ B h)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hq_eq, hint⟩ :=
    exists_pos_barycentric_of_mem_convexHull hq hqAB hgen
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, ?_, ?_, hint, w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum,
    hq_eq⟩
  · intro hsub
    exact hqA (convexHull_mono hsub (interior_subset hint))
  · intro hsub
    exact hqB (convexHull_mono hsub (interior_subset hint))

/-- Combinatorial $2 + 1$ / $1 + 2$ partition of a mixed triple `{a, b, c} ⊆ A ∪ B` satisfying
`¬ ({a, b, c} ⊆ A)` and `¬ ({a, b, c} ⊆ B)`. -/
theorem split_two_one_of_not_subset_pair {α : Type*} {A B : Set α} {a b c : α}
    (ha : a ∈ A ∪ B) (hb : b ∈ A ∪ B) (hc : c ∈ A ∪ B)
    (hnA : ¬ ({a, b, c} ⊆ A)) (hnB : ¬ ({a, b, c} ⊆ B)) :
    (∃ x y z : α, ({x, y, z} : Set α) = {a, b, c} ∧ x ∈ A ∧ y ∈ A ∧ z ∈ B \ A) ∨
      (∃ x y z : α, ({x, y, z} : Set α) = {a, b, c} ∧ x ∈ B ∧ y ∈ B ∧ z ∈ A \ B) := by
  have hperm1 : ({a, c, b} : Set α) = {a, b, c} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hperm2 : ({b, c, a} : Set α) = {a, b, c} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA : c ∈ A
  · exact absurd (fun t ht ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl <;> assumption) hnA
  · exact Or.inl ⟨a, b, c, rfl, haA, hbA, ⟨hc.resolve_left hcA, hcA⟩⟩
  · exact Or.inl ⟨a, c, b, hperm1, haA, hcA, ⟨hb.resolve_left hbA, hbA⟩⟩
  · have hbB : b ∈ B := hb.resolve_left hbA
    have hcB : c ∈ B := hc.resolve_left hcA
    exact Or.inr ⟨b, c, a, hperm2, hbB, hcB, ⟨haA, fun haB ↦
      hnB (fun t ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl <;> assumption)⟩⟩
  · exact Or.inl ⟨b, c, a, hperm2, hbA, hcA, ⟨ha.resolve_left haA, haA⟩⟩
  · have haB : a ∈ B := ha.resolve_left haA
    have hcB : c ∈ B := hc.resolve_left hcA
    exact Or.inr ⟨a, c, b, hperm1, haB, hcB, ⟨hbA, fun hbB ↦
      hnB (fun t ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl <;> assumption)⟩⟩
  · have haB : a ∈ B := ha.resolve_left haA
    have hbB : b ∈ B := hb.resolve_left hbA
    exact Or.inr ⟨a, b, c, rfl, haB, hbB, ⟨hcA, fun hcB ↦
      hnB (fun t ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl <;> assumption)⟩⟩
  · exact absurd (fun t ht ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact ha.resolve_left haA
      · exact hb.resolve_left hbA
      · exact hc.resolve_left hcA) hnB

private lemma exists_sorted_triple_of_fst_inj
    {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) (hpr : p 0 ≠ r 0) (hqr : q 0 ≠ r 0) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r} ∧ a 0 < b 0 ∧ b 0 < c 0 := by
  have hperm1 : ({p, r, q} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hperm2 : ({q, p, r} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hperm3 : ({q, r, p} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hperm4 : ({r, p, q} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hperm5 : ({r, q, p} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, r} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rcases lt_or_gt_of_ne hpq with hpq' | hqp' <;>
    rcases lt_or_gt_of_ne hpr with hpr' | hrp' <;>
    rcases lt_or_gt_of_ne hqr with hqr' | hrq'
  · exact ⟨p, q, r, rfl, hpq', hqr'⟩
  · exact ⟨p, r, q, hperm1, hpr', hrq'⟩
  · exact absurd (hrp'.trans hpq') hqr'.asymm
  · exact ⟨r, p, q, hperm4, hrp', hpq'⟩
  · exact ⟨q, p, r, hperm2, hqp', hpr'⟩
  · exact absurd (hqp'.trans hpr') hrq'.asymm
  · exact ⟨q, r, p, hperm3, hqr', hrp'⟩
  · exact ⟨r, q, p, hperm5, hrq', hqp'⟩

/-- Sorted version of `exists_triangle_of_mem_convexHull_union` when `x`-coordinates on `A ∪ B`
are distinct: the mixed triangle `(a, b, c)` is ordered `a 0 < b 0 < c 0`, satisfies either
`StrictAboveLine a b c` or `StrictBelowLine a b c`, and contains `q` in its interior with strictly
positive barycentric weights. -/
theorem exists_sorted_triangle_of_mem_convexHull_union
    {A B : Set (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hinj : Set.InjOn (fun p ↦ p 0) (A ∪ B))
    (hq : q ∈ convexHull ℝ (A ∪ B)) (hqA : q ∉ convexHull ℝ A) (hqB : q ∉ convexHull ℝ B)
    (hgen : EuclideanSpace.InAffineGeneralPosition (insert q (A ∪ B))) :
    ∃ a ∈ A ∪ B, ∃ b ∈ A ∪ B, ∃ c ∈ A ∪ B,
      a 0 < b 0 ∧ b 0 < c 0 ∧
      (StrictAboveLine a b c ∨ StrictBelowLine a b c) ∧
      ¬ (({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) ∧
      ¬ (({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B) ∧
      q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        q = w₀ • a + w₁ • b + w₂ • c := by
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hnA, hnB, hint, _⟩ :=
    exists_triangle_of_mem_convexHull_union hq hqA hqB hgen
  have hp12 : p₁ 0 ≠ p₂ 0 := fun h ↦ h12 (hinj hp₁ hp₂ h)
  have hp13 : p₁ 0 ≠ p₃ 0 := fun h ↦ h13 (hinj hp₁ hp₃ h)
  have hp23 : p₂ 0 ≠ p₃ 0 := fun h ↦ h23 (hinj hp₂ hp₃ h)
  obtain ⟨a, b, c, hset, hab, hbc⟩ := exists_sorted_triple_of_fst_inj hp12 hp13 hp23
  have ha : a ∈ A ∪ B := by
    have hmem : a ∈ ({p₁, p₂, p₃} : Set _) := hset ▸ Set.mem_insert a _
    rcases hmem with rfl | rfl | rfl <;> assumption
  have hb : b ∈ A ∪ B := by
    have hmem : b ∈ ({p₁, p₂, p₃} : Set _) := hset ▸ Set.mem_insert_of_mem a (Set.mem_insert b _)
    rcases hmem with rfl | rfl | rfl <;> assumption
  have hc : c ∈ A ∪ B := by
    have hmem : c ∈ ({p₁, p₂, p₃} : Set _) :=
      hset ▸ Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))
    rcases hmem with rfl | rfl | rfl <;> assumption
  have hab_ne : a ≠ b := fun h ↦ hab.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  have hac_ne : a ≠ c := fun h ↦ (hab.trans hbc).ne
    (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  have hbc_ne : b ≠ c := fun h ↦ hbc.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  have harea : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0 :=
    (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen
      a (Set.mem_insert_of_mem q ha) b (Set.mem_insert_of_mem q hb)
      c (Set.mem_insert_of_mem q hc) hab_ne hac_ne hbc_ne
  have hind : AffineIndependent ℝ ![a, b, c] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp harea
  have hint' : q ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rwa [hset]
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hq_eq⟩ :=
    exists_pos_barycentric_of_mem_interior_convexHull_triple hind hint'
  have hline : StrictAboveLine a b c ∨ StrictBelowLine a b c := by
    rcases lt_or_gt_of_ne harea with hneg | hpos
    · exact Or.inr ((strictBelowLine_iff_areaForm_neg hab).mpr hneg)
    · exact Or.inl ((strictAboveLine_iff_areaForm_pos hab).mpr hpos)
  refine ⟨a, ha, b, hb, c, hc, hab, hbc, hline, ?_, ?_, hint', w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum,
    hq_eq⟩
  · rwa [hset]
  · rwa [hset]

end PlanarCaratheodory

/-! ### Line Sides and Slope Chains in Planar Triangles -/

section BarycentricSlopeChain

private lemma areaForm_eq_mul_planarSlope_sub_left {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 ≠ q 0) (hpr : p 0 ≠ r 0) :
    stdPlaneOrientation.areaForm (q - p) (r - p) =
      (q 0 - p 0) * (r 0 - p 0) * (planarSlope p r - planarSlope p q) := by
  have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : r 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpr.symm
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply, planarSlope_def]
  field_simp [h1, h2]

private lemma areaForm_eq_mul_planarSlope_sub_right {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpr : p 0 ≠ r 0) (hqr : q 0 ≠ r 0) :
    stdPlaneOrientation.areaForm (r - p) (q - p) =
      (r 0 - p 0) * (r 0 - q 0) * (planarSlope p r - planarSlope q r) := by
  have h1 : r 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpr.symm
  have h2 : r 0 - q 0 ≠ 0 := sub_ne_zero.mpr hqr.symm
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply, planarSlope_def]
  field_simp [h1, h2]
  ring

/-- For `a 0 < b 0 < c 0`, any strictly positive barycentric combination `q = w₀ • a + w₁ • b +
w₂ • c` satisfies `a 0 < q 0 < c 0`. -/
theorem fst_lt_of_pos_barycentric {a b c q : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    a 0 < q 0 ∧ q 0 < c 0 := by
  have hq0 : q 0 = w₀ * a 0 + w₁ * b 0 + w₂ * c 0 := by
    rw [hq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hleft : q 0 - a 0 = w₁ * (b 0 - a 0) + w₂ * (c 0 - a 0) := by
    have hw₀_eq : w₀ = 1 - w₁ - w₂ := by linarith
    rw [hq0, hw₀_eq]; ring
  have hright : c 0 - q 0 = w₀ * (c 0 - a 0) + w₁ * (c 0 - b 0) := by
    have hw₂_eq : w₂ = 1 - w₀ - w₁ := by linarith
    rw [hq0, hw₂_eq]; ring
  have h1 : 0 < w₁ * (b 0 - a 0) := mul_pos hw₁ (sub_pos.mpr hab)
  have h2 : 0 < w₂ * (c 0 - a 0) := mul_pos hw₂ (sub_pos.mpr (hab.trans hbc))
  have h3 : 0 < w₀ * (c 0 - a 0) := mul_pos hw₀ (sub_pos.mpr (hab.trans hbc))
  have h4 : 0 < w₁ * (c 0 - b 0) := mul_pos hw₁ (sub_pos.mpr hbc)
  exact ⟨by linarith, by linarith⟩

/-- Line-side inequalities for a point `q` in the interior of a positively oriented
(`StrictAboveLine a b c`) triangle with `a 0 < b 0 < c 0`: `q` lies strictly above `aff(a, b)`,
strictly below `aff(a, c)`, and strictly above `aff(b, c)`. -/
theorem strictLineSides_of_mem_pos_barycentric_above
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (habove : StrictAboveLine a b c) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    a 0 < q 0 ∧ q 0 < c 0 ∧
      StrictAboveLine a b q ∧ StrictBelowLine a c q ∧ StrictAboveLine b c q := by
  obtain ⟨haq, hqc⟩ := fst_lt_of_pos_barycentric hab hbc hw₀ hw₁ hw₂ hsum hq
  have hΔ : 0 < stdPlaneOrientation.areaForm (b - a) (c - a) :=
    (strictAboveLine_iff_areaForm_pos hab).mp habove
  have h_abq : 0 < stdPlaneOrientation.areaForm (b - a) (q - a) := by
    rw [areaForm_vsub_right_of_barycentric hsum hq]
    exact mul_pos hw₂ hΔ
  have h_acq : stdPlaneOrientation.areaForm (c - a) (q - a) < 0 := by
    have heq : stdPlaneOrientation.areaForm (c - a) (q - a) =
        -stdPlaneOrientation.areaForm (a - c) (q - c) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    rw [heq, areaForm_vsub_mid_of_barycentric hsum hq]
    linarith [mul_pos hw₁ hΔ]
  have h_bcq : 0 < stdPlaneOrientation.areaForm (c - b) (q - b) := by
    rw [areaForm_vsub_left_of_barycentric hsum hq]
    exact mul_pos hw₀ hΔ
  exact ⟨haq, hqc, (strictAboveLine_iff_areaForm_pos hab).mpr h_abq,
    (strictBelowLine_iff_areaForm_neg (hab.trans hbc)).mpr h_acq,
    (strictAboveLine_iff_areaForm_pos hbc).mpr h_bcq⟩

/-- Line-side inequalities for a point `q` in the interior of a negatively oriented
(`StrictBelowLine a b c`) triangle with `a 0 < b 0 < c 0`: `q` lies strictly below `aff(a, b)`,
strictly above `aff(a, c)`, and strictly below `aff(b, c)`. -/
theorem strictLineSides_of_mem_pos_barycentric_below
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hbelow : StrictBelowLine a b c) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    a 0 < q 0 ∧ q 0 < c 0 ∧
      StrictBelowLine a b q ∧ StrictAboveLine a c q ∧ StrictBelowLine b c q := by
  obtain ⟨haq, hqc⟩ := fst_lt_of_pos_barycentric hab hbc hw₀ hw₁ hw₂ hsum hq
  have hΔ : stdPlaneOrientation.areaForm (b - a) (c - a) < 0 :=
    (strictBelowLine_iff_areaForm_neg hab).mp hbelow
  have h_abq : stdPlaneOrientation.areaForm (b - a) (q - a) < 0 := by
    rw [areaForm_vsub_right_of_barycentric hsum hq]
    exact mul_neg_of_pos_of_neg hw₂ hΔ
  have h_acq : 0 < stdPlaneOrientation.areaForm (c - a) (q - a) := by
    have heq : stdPlaneOrientation.areaForm (c - a) (q - a) =
        -stdPlaneOrientation.areaForm (a - c) (q - c) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    rw [heq, areaForm_vsub_mid_of_barycentric hsum hq]
    linarith [mul_neg_of_pos_of_neg hw₁ hΔ]
  have h_bcq : stdPlaneOrientation.areaForm (c - b) (q - b) < 0 := by
    rw [areaForm_vsub_left_of_barycentric hsum hq]
    exact mul_neg_of_pos_of_neg hw₀ hΔ
  exact ⟨haq, hqc, (strictBelowLine_iff_areaForm_neg hab).mpr h_abq,
    (strictAboveLine_iff_areaForm_pos (hab.trans hbc)).mpr h_acq,
    (strictBelowLine_iff_areaForm_neg hbc).mpr h_bcq⟩

/-- **Slope chain for an interior point of a positively oriented triangle**: when
`a 0 < b 0 < c 0`, `StrictAboveLine a b c`, and `q = w₀ • a + w₁ • b + w₂ • c` with
`0 < w₀, w₁, w₂` and `w₀ + w₁ + w₂ = 1`, we have `a 0 < q 0 < c 0` and
`planarSlope a q < planarSlope a c < planarSlope q c < planarSlope b c`. -/
theorem slope_chain_of_mem_pos_barycentric_triangle
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (habove : StrictAboveLine a b c) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    a 0 < q 0 ∧ q 0 < c 0 ∧
      planarSlope a q < planarSlope a c ∧
      planarSlope a c < planarSlope q c ∧
      planarSlope q c < planarSlope b c := by
  obtain ⟨haq, hqc, _, hbelow_acq, habove_bcq⟩ :=
    strictLineSides_of_mem_pos_barycentric_above hab hbc habove hw₀ hw₁ hw₂ hsum hq
  have haqc : planarSlope a q < planarSlope q c :=
    (planarSlope_lt_iff_strictBelowLine_mid haq hqc).mpr hbelow_acq
  have h1 : planarSlope a q < planarSlope a c := (planarSlope_lt_iff_left haq hqc).mp haqc
  have h2 : planarSlope a c < planarSlope q c := (planarSlope_lt_iff_right haq hqc).mp haqc
  have h_bcq : 0 < stdPlaneOrientation.areaForm (c - b) (q - b) :=
    (strictAboveLine_iff_areaForm_pos hbc).mp habove_bcq
  rw [areaForm_eq_mul_planarSlope_sub_right hbc.ne hqc.ne] at h_bcq
  have hpos : 0 < (c 0 - b 0) * (c 0 - q 0) := mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hqc)
  have h3 : planarSlope q c < planarSlope b c :=
    sub_pos.mp ((mul_pos_iff_of_pos_left hpos).mp h_bcq)
  exact ⟨haq, hqc, h1, h2, h3⟩

/-- Leftmost extension of `slope_chain_of_mem_pos_barycentric_triangle`: under the same
hypotheses, `planarSlope a b < planarSlope a q`. -/
theorem planarSlope_left_lt_of_mem_pos_barycentric_above
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (habove : StrictAboveLine a b c) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    planarSlope a b < planarSlope a q := by
  obtain ⟨haq, _, habove_abq, _⟩ :=
    strictLineSides_of_mem_pos_barycentric_above hab hbc habove hw₀ hw₁ hw₂ hsum hq
  have h_abq : 0 < stdPlaneOrientation.areaForm (b - a) (q - a) :=
    (strictAboveLine_iff_areaForm_pos hab).mp habove_abq
  rw [areaForm_eq_mul_planarSlope_sub_left hab.ne haq.ne] at h_abq
  have hpos : 0 < (b 0 - a 0) * (q 0 - a 0) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr haq)
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hpos).mp h_abq)

/-- Dual slope chain when `a 0 < b 0 < c 0` and `StrictBelowLine a b c`:
`a 0 < q 0 < c 0` and `planarSlope q c < planarSlope a c < planarSlope a q < planarSlope a b`. -/
theorem slope_chain_of_mem_pos_barycentric_triangle_below
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hbelow : StrictBelowLine a b c) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    a 0 < q 0 ∧ q 0 < c 0 ∧
      planarSlope q c < planarSlope a c ∧
      planarSlope a c < planarSlope a q ∧
      planarSlope a q < planarSlope a b := by
  obtain ⟨haq, hqc, hbelow_abq, habove_acq, _⟩ :=
    strictLineSides_of_mem_pos_barycentric_below hab hbc hbelow hw₀ hw₁ hw₂ hsum hq
  have h_acq : 0 < stdPlaneOrientation.areaForm (c - a) (q - a) :=
    (strictAboveLine_iff_areaForm_pos (hab.trans hbc)).mp habove_acq
  have h_qca : stdPlaneOrientation.areaForm (q - a) (c - a) < 0 := by
    rw [stdPlaneOrientation.areaForm_swap]; exact neg_lt_zero.mpr h_acq
  have hqc_aq : planarSlope q c < planarSlope a q :=
    (areaForm_neg_iff_planarSlope_lt haq hqc).mp h_qca
  have h1 : planarSlope q c < planarSlope a c := by
    have hpos1 : 0 < q 0 - a 0 := sub_pos.mpr haq
    have hpos2 : 0 < c 0 - q 0 := sub_pos.mpr hqc
    have hpos3 : 0 < c 0 - a 0 := sub_pos.mpr (haq.trans hqc)
    simp only [planarSlope_def] at hqc_aq ⊢
    rw [div_lt_div_iff₀ hpos2 hpos3]; rw [div_lt_div_iff₀ hpos2 hpos1] at hqc_aq
    nlinarith
  have h2 : planarSlope a c < planarSlope a q := by
    have hpos1 : 0 < q 0 - a 0 := sub_pos.mpr haq
    have hpos2 : 0 < c 0 - q 0 := sub_pos.mpr hqc
    have hpos3 : 0 < c 0 - a 0 := sub_pos.mpr (haq.trans hqc)
    simp only [planarSlope_def] at hqc_aq ⊢
    rw [div_lt_div_iff₀ hpos3 hpos1]; rw [div_lt_div_iff₀ hpos2 hpos1] at hqc_aq
    nlinarith
  have h_abq : stdPlaneOrientation.areaForm (b - a) (q - a) < 0 :=
    (strictBelowLine_iff_areaForm_neg hab).mp hbelow_abq
  rw [areaForm_eq_mul_planarSlope_sub_left hab.ne haq.ne] at h_abq
  have hpos : 0 < (b 0 - a 0) * (q 0 - a 0) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr haq)
  have h3 : planarSlope a q < planarSlope a b :=
    sub_neg.mp ((mul_neg_iff.mp h_abq).elim (·.2) (fun h ↦ absurd h.1 hpos.not_gt))
  exact ⟨haq, hqc, h1, h2, h3⟩

/-- Rightmost extension of `slope_chain_of_mem_pos_barycentric_triangle_below`: under the same
hypotheses, `planarSlope b c < planarSlope q c`. -/
theorem planarSlope_right_lt_of_mem_pos_barycentric_below
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hbelow : StrictBelowLine a b c) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    planarSlope b c < planarSlope q c := by
  obtain ⟨_, hqc, _, _, hbelow_bcq⟩ :=
    strictLineSides_of_mem_pos_barycentric_below hab hbc hbelow hw₀ hw₁ hw₂ hsum hq
  have h_bcq : stdPlaneOrientation.areaForm (c - b) (q - b) < 0 :=
    (strictBelowLine_iff_areaForm_neg hbc).mp hbelow_bcq
  rw [areaForm_eq_mul_planarSlope_sub_right hbc.ne hqc.ne] at h_bcq
  have hpos : 0 < (c 0 - b 0) * (c 0 - q 0) := mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hqc)
  exact sub_neg.mp ((mul_neg_iff.mp h_bcq).elim (·.2) (fun h ↦ absurd h.1 hpos.not_gt))

/-- Symmetric slope chain when `a 0 < c 0 < b 0` and `StrictAboveLine a b c`:
`a 0 < q 0 < b 0` and `planarSlope q b < planarSlope a b < planarSlope a q < planarSlope a c`. -/
theorem slope_chain_of_mem_pos_barycentric_triangle_mid_right
    {a b c q : EuclideanSpace ℝ (Fin 2)} (hac : a 0 < c 0) (hcb : c 0 < b 0)
    (habove : StrictAboveLine a b c) {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hq : q = w₀ • a + w₁ • b + w₂ • c) :
    a 0 < q 0 ∧ q 0 < b 0 ∧
      planarSlope q b < planarSlope a b ∧
      planarSlope a b < planarSlope a q ∧
      planarSlope a q < planarSlope a c := by
  have hab : a 0 < b 0 := hac.trans hcb
  have hpos : 0 < stdPlaneOrientation.areaForm (b - a) (c - a) :=
    (strictAboveLine_iff_areaForm_pos hab).mp habove
  have hneg : stdPlaneOrientation.areaForm (c - a) (b - a) < 0 := by
    rw [stdPlaneOrientation.areaForm_swap]; exact neg_lt_zero.mpr hpos
  have hbelow : StrictBelowLine a c b := (strictBelowLine_iff_areaForm_neg hac).mpr hneg
  have hsum' : w₀ + w₂ + w₁ = 1 := by linarith
  have hq' : q = w₀ • a + w₂ • c + w₁ • b := by rw [hq]; abel
  exact slope_chain_of_mem_pos_barycentric_triangle_below hac hcb hbelow hw₀ hw₂ hw₁ hsum' hq'

end BarycentricSlopeChain

/-! ### Convex-Position Characterization and Planar Generic Perturbations -/

section ConvexPositionCharacterization

/-- A planar set `S` in affine general position fails to be in convex position iff some point
`x ∈ S` lies in the interior of the convex hull of three distinct points `a, b, c ∈ S \ {x}`. -/
theorem not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hgen : EuclideanSpace.InAffineGeneralPosition S) :
    ¬ IsInPlanarConvexPosition S ↔
      ∃ x ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
        x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        x ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [isInPlanarConvexPosition_iff_convexIndependent,
    convexIndependent_set_iff_notMem_convexHull_sdiff]
  push Not
  constructor
  · rintro ⟨x, hx, hmem⟩
    have hgen_ins : EuclideanSpace.InAffineGeneralPosition (insert x (S \ {x})) := by
      have hsub : insert x (S \ {x}) ⊆ S := by
        intro t ht
        rcases ht with rfl | ht'
        · exact hx
        · exact ht'.1
      exact hgen.subset hsub
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, _, _, _, _, _, _, _, _, hint⟩ :=
      exists_pos_barycentric_of_mem_convexHull hmem (fun h ↦ h.2 rfl) hgen_ins
    exact ⟨x, hx, a, ha.1, b, hb.1, c, hc.1, Ne.symm ha.2, Ne.symm hb.2, Ne.symm hc.2,
      hab, hac, hbc, hint⟩
  · rintro ⟨x, hx, a, ha, b, hb, c, hc, hxa, hxb, hxc, _, _, _, hint⟩
    refine ⟨x, hx, convexHull_mono (fun t ht ↦ ?_) (interior_subset hint)⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨ha, hxa.symm⟩
    · exact ⟨hb, hxb.symm⟩
    · exact ⟨hc, hxc.symm⟩

/-- **Order-type invariance of convex position**: any bijection `f` between two planar sets
`S, S'` in affine general position that preserves the strict positivity sign of
`stdPlaneOrientation.areaForm (b - a) (c - a)` on pairwise distinct triples preserves
`IsInPlanarConvexPosition`. -/
theorem isInPlanarConvexPosition_iff_of_areaForm_pos_iff
    {S S' : Set (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hgen : EuclideanSpace.InAffineGeneralPosition S)
    (hgen' : EuclideanSpace.InAffineGeneralPosition S')
    (hinj : Set.InjOn f S) (himg : f '' S = S')
    (hsign : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (0 < stdPlaneOrientation.areaForm (b - a) (c - a) ↔
        0 < stdPlaneOrientation.areaForm (f b - f a) (f c - f a))) :
    IsInPlanarConvexPosition S' ↔ IsInPlanarConvexPosition S := by
  have hnot : ¬ IsInPlanarConvexPosition S' ↔ ¬ IsInPlanarConvexPosition S := by
    rw [not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple hgen',
      not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple hgen]
    constructor
    · rintro ⟨x', hx', a', ha', b', hb', c', hc', hx'a, hx'b, hx'c, ha'b, ha'c, hb'c, hint'⟩
      rw [← himg] at hx' ha' hb' hc'
      rcases hx' with ⟨x, hx, rfl⟩
      rcases ha' with ⟨a, ha, rfl⟩
      rcases hb' with ⟨b, hb, rfl⟩
      rcases hc' with ⟨c, hc, rfl⟩
      have hxa : x ≠ a := fun h ↦ hx'a (congrArg f h)
      have hxb : x ≠ b := fun h ↦ hx'b (congrArg f h)
      have hxc : x ≠ c := fun h ↦ hx'c (congrArg f h)
      have hab : a ≠ b := fun h ↦ ha'b (congrArg f h)
      have hac : a ≠ c := fun h ↦ ha'c (congrArg f h)
      have hbc : b ≠ c := fun h ↦ hb'c (congrArg f h)
      have hsub : ({x, a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hsub' : ({f x, f a, f b, f c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S' := by
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> rw [← himg] <;> exact Set.mem_image_of_mem f ‹_›
      have hiff' := (mem_interior_convexHull_triple_iff_areaForm_pos_iff (hgen'.subset hsub')
        hx'a hx'b hx'c ha'b ha'c hb'c).mp hint'
      refine ⟨x, hx, a, ha, b, hb, c, hc, hxa, hxb, hxc, hab, hac, hbc, ?_⟩
      rw [mem_interior_convexHull_triple_iff_areaForm_pos_iff (hgen.subset hsub)
        hxa hxb hxc hab hac hbc]
      exact ⟨(hsign a ha b hb c hc hab hac hbc).trans
          (hiff'.1.trans (hsign b hb c hc x hx hbc hxb.symm hxc.symm).symm),
        (hsign a ha b hb c hc hab hac hbc).trans
          (hiff'.2.1.trans (hsign c hc a ha x hx hac.symm hxc.symm hxa.symm).symm),
        (hsign a ha b hb c hc hab hac hbc).trans
          (hiff'.2.2.trans (hsign a ha b hb x hx hab hxa.symm hxb.symm).symm)⟩
    · rintro ⟨x, hx, a, ha, b, hb, c, hc, hxa, hxb, hxc, hab, hac, hbc, hint⟩
      have hx'a : f x ≠ f a := fun h ↦ hxa (hinj hx ha h)
      have hx'b : f x ≠ f b := fun h ↦ hxb (hinj hx hb h)
      have hx'c : f x ≠ f c := fun h ↦ hxc (hinj hx hc h)
      have ha'b : f a ≠ f b := fun h ↦ hab (hinj ha hb h)
      have ha'c : f a ≠ f c := fun h ↦ hac (hinj ha hc h)
      have hb'c : f b ≠ f c := fun h ↦ hbc (hinj hb hc h)
      have hsub : ({x, a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hsub' : ({f x, f a, f b, f c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S' := by
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> rw [← himg] <;> exact Set.mem_image_of_mem f ‹_›
      have hiff := (mem_interior_convexHull_triple_iff_areaForm_pos_iff (hgen.subset hsub)
        hxa hxb hxc hab hac hbc).mp hint
      refine ⟨f x, himg ▸ Set.mem_image_of_mem f hx, f a, himg ▸ Set.mem_image_of_mem f ha,
        f b, himg ▸ Set.mem_image_of_mem f hb, f c, himg ▸ Set.mem_image_of_mem f hc,
        hx'a, hx'b, hx'c, ha'b, ha'c, hb'c, ?_⟩
      rw [mem_interior_convexHull_triple_iff_areaForm_pos_iff (hgen'.subset hsub')
        hx'a hx'b hx'c ha'b ha'c hb'c]
      exact ⟨(hsign a ha b hb c hc hab hac hbc).symm.trans
          (hiff.1.trans (hsign b hb c hc x hx hbc hxb.symm hxc.symm)),
        (hsign a ha b hb c hc hab hac hbc).symm.trans
          (hiff.2.1.trans (hsign c hc a ha x hx hac.symm hxc.symm hxa.symm)),
        (hsign a ha b hb c hc hab hac hbc).symm.trans
          (hiff.2.2.trans (hsign a ha b hb x hx hab hxa.symm hxb.symm))⟩
  exact not_iff_not.mp hnot

private lemma areaForm_pos_iff_of_swap_neg {X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hpos : 0 < X ↔ 0 < Y) : 0 < -X ↔ 0 < -Y := by
  have h1 : 0 < -X ↔ ¬ 0 < X :=
    ⟨fun h hx ↦ by linarith, fun h ↦ neg_pos.mpr ((lt_or_gt_of_ne hX).resolve_right h)⟩
  have h2 : 0 < -Y ↔ ¬ 0 < Y :=
    ⟨fun h hy ↦ by linarith, fun h ↦ neg_pos.mpr ((lt_or_gt_of_ne hY).resolve_right h)⟩
  rw [h1, h2, hpos]

/-- Replacing `q ∉ P` by any `q' ∉ P` in the same open cell of the line arrangement generated by
`P` preserves `IsInPlanarConvexPosition (insert q S)` for every subset `S ⊆ P`. -/
theorem isInPlanarConvexPosition_insert_iff_of_areaForm_iff
    {P S : Set (EuclideanSpace ℝ (Fin 2))} {q q' : EuclideanSpace ℝ (Fin 2)}
    (hSP : S ⊆ P) (hq : q ∉ P) (hq' : q' ∉ P)
    (hgen : EuclideanSpace.InAffineGeneralPosition (insert q P))
    (hgen' : EuclideanSpace.InAffineGeneralPosition (insert q' P))
    (hsign : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (0 < stdPlaneOrientation.areaForm (b - a) (q - a) ↔
        0 < stdPlaneOrientation.areaForm (b - a) (q' - a))) :
    IsInPlanarConvexPosition (insert q' S) ↔ IsInPlanarConvexPosition (insert q S) := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ if x = q then q' else x
  have hinj : Set.InjOn f (insert q S) := by
    intro x hx y hy hxy
    rcases hx with hxq | hxS <;> rcases hy with hyq | hyS
    · exact hxq.trans hyq.symm
    · have hy_ne : y ≠ q := fun h ↦ hq (h ▸ hSP hyS)
      simp only [f, hxq, ↓reduceIte, hy_ne] at hxy
      exact absurd hxy.symm (fun h ↦ hq' (h ▸ hSP hyS))
    · have hx_ne : x ≠ q := fun h ↦ hq (h ▸ hSP hxS)
      simp only [f, hx_ne, ↓reduceIte, hyq] at hxy
      exact absurd hxy (fun h ↦ hq' (h ▸ hSP hxS))
    · have hx_ne : x ≠ q := fun h ↦ hq (h ▸ hSP hxS)
      have hy_ne : y ≠ q := fun h ↦ hq (h ▸ hSP hyS)
      simpa only [f, hx_ne, hy_ne, ↓reduceIte] using hxy
  have himg : f '' insert q S = insert q' S := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro ⟨x, hxq | hxS, rfl⟩
      · left; simp [f, hxq]
      · have hx_ne : x ≠ q := fun h ↦ hq (h ▸ hSP hxS)
        right; simpa only [f, hx_ne, ↓reduceIte] using hxS
    · rintro (hyq' | hyS)
      · exact ⟨q, Or.inl rfl, by simp [f, hyq']⟩
      · have hy_ne : y ≠ q := fun h ↦ hq (h ▸ hSP hyS)
        exact ⟨y, Or.inr hyS, by simp [f, hy_ne]⟩
  have hsub : insert q S ⊆ insert q P := Set.insert_subset_insert hSP
  have hsub' : insert q' S ⊆ insert q' P := Set.insert_subset_insert hSP
  refine isInPlanarConvexPosition_iff_of_areaForm_pos_iff f (hgen.subset hsub) (hgen'.subset hsub')
    hinj himg ?_
  intro a ha b hb c hc hab hac hbc
  have hmem_P : ∀ z ∈ insert q S, z ≠ q → z ∈ P := fun z hz hzq ↦ by
    rcases hz with hzq' | hzS
    · exact absurd hzq' hzq
    · exact hSP hzS
  by_cases haq : a = q
  · have hbP : b ∈ P := hmem_P b hb (fun h ↦ hab (haq.trans h.symm))
    have hcP : c ∈ P := hmem_P c hc (fun h ↦ hac (haq.trans h.symm))
    have hbq : b ≠ q := fun h ↦ hab (haq.trans h.symm)
    have hcq : c ≠ q := fun h ↦ hac (haq.trans h.symm)
    simp only [f, haq, ↓reduceIte, hbq, hcq]
    have heq1 : stdPlaneOrientation.areaForm (b - q) (c - q) =
        stdPlaneOrientation.areaForm (c - b) (q - b) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    have heq2 : stdPlaneOrientation.areaForm (b - q') (c - q') =
        stdPlaneOrientation.areaForm (c - b) (q' - b) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    rw [heq1, heq2]
    exact hsign b hbP c hcP hbc
  · by_cases hbq : b = q
    · have haP : a ∈ P := hmem_P a ha haq
      have hcP : c ∈ P := hmem_P c hc (fun h ↦ hbc (hbq.trans h.symm))
      have hcq : c ≠ q := fun h ↦ hbc (hbq.trans h.symm)
      simp only [f, haq, hbq, ↓reduceIte, hcq]
      rw [stdPlaneOrientation.areaForm_swap (q - a) (c - a),
        stdPlaneOrientation.areaForm_swap (q' - a) (c - a)]
      have hne1 : stdPlaneOrientation.areaForm (c - a) (q - a) ≠ 0 :=
        (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen
          a (Set.mem_insert_of_mem q haP) c (Set.mem_insert_of_mem q hcP) q (Set.mem_insert q P)
          hac haq hcq
      have hne2 : stdPlaneOrientation.areaForm (c - a) (q' - a) ≠ 0 :=
        (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen'
          a (Set.mem_insert_of_mem q' haP) c (Set.mem_insert_of_mem q' hcP)
          q' (Set.mem_insert q' P)
          hac (fun h ↦ hq' (h ▸ haP)) (fun h ↦ hq' (h ▸ hcP))
      exact areaForm_pos_iff_of_swap_neg hne1 hne2 (hsign a haP c hcP hac)
    · by_cases hcq : c = q
      · have haP : a ∈ P := hmem_P a ha haq
        have hbP : b ∈ P := hmem_P b hb hbq
        simp only [f, haq, hbq, hcq, ↓reduceIte]
        exact hsign a haP b hbP hab
      · simp only [f, haq, hbq, hcq, ↓reduceIte]

/-- If inserting `q'` vs `q` outside `P` agrees on `IsInPlanarConvexPosition (insert _ G)` for every
finite subset `G ⊆ P`, then `insert q' P` and `insert q P` contain convex `n`-gons for the exact
same `n`. -/
theorem hasConvexNGon_insert_iff_of_isInPlanarConvexPosition_equiv
    {P : Set (EuclideanSpace ℝ (Fin 2))} {q q' : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ P) (hq' : q' ∉ P)
    (heqv : ∀ G : Finset (EuclideanSpace ℝ (Fin 2)), (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P →
      (IsInPlanarConvexPosition (insert q' (G : Set (EuclideanSpace ℝ (Fin 2)))) ↔
        IsInPlanarConvexPosition (insert q (G : Set (EuclideanSpace ℝ (Fin 2))))))
    (n : ℕ) :
    HasConvexNGon (insert q' P) n ↔ HasConvexNGon (insert q P) n := by
  classical
  have hfwd : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∉ P → y ∉ P →
      (∀ G : Finset (EuclideanSpace ℝ (Fin 2)), (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P →
        (IsInPlanarConvexPosition (insert x (G : Set (EuclideanSpace ℝ (Fin 2)))) →
          IsInPlanarConvexPosition (insert y (G : Set (EuclideanSpace ℝ (Fin 2)))))) →
      HasConvexNGon (insert x P) n → HasConvexNGon (insert y P) n := by
    intro x y hxP hyP himp hG
    rw [hasConvexNGon_iff] at hG ⊢
    rcases hG with ⟨G₁, hG₁sub, hcard, hconv⟩
    by_cases hxG : x ∈ G₁
    · let G := G₁.erase x
      have hGP : (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
        intro z hz
        have hz1 : z ∈ G₁ ∧ z ≠ x := by simpa [G] using hz
        rcases hG₁sub hz1.1 with rfl | hzP
        · exact absurd rfl hz1.2
        · exact hzP
      have hyG : y ∉ G := fun h ↦ hyP (hGP h)
      have hG_ins : (insert x (G : Set (EuclideanSpace ℝ (Fin 2)))) =
          (G₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext z
        simp only [G, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase, ne_eq]
        constructor
        · rintro (rfl | ⟨_, hz⟩)
          · exact hxG
          · exact hz
        · intro hz
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨hzx, hz⟩
      refine ⟨insert y G, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hz ⊢
        rcases hz with rfl | hzG
        · exact Or.inl rfl
        · exact Or.inr (hGP hzG)
      · rw [Finset.card_insert_of_notMem hyG]
        have hcard_erase : G.card + 1 = G₁.card := Finset.card_erase_add_one hxG
        omega
      · rw [Finset.coe_insert]
        exact himp G hGP (by rw [hG_ins]; exact hconv)
    · refine ⟨G₁, fun z hz ↦ Set.mem_insert_of_mem y ?_, hcard, hconv⟩
      rcases hG₁sub hz with rfl | hzP
      · exact absurd hz hxG
      · exact hzP
  exact ⟨hfwd hq' hq (fun G hG h ↦ (heqv G hG).mp h),
    hfwd hq hq' (fun G hG h ↦ (heqv G hG).mpr h)⟩

end ConvexPositionCharacterization

section PlanarPerturbation

/-- **Planar generic perturbation theorem**: given a finite planar generic set `P` and a point
`q ∉ P` such that `insert q P` is in affine general position, there exists a small horizontal
perturbation `q' ∉ P` such that `insert q' P` is planar generic, `q'` lies in the exact same
open cell of the line arrangement generated by `P`, and `insert q' G` is in convex position iff
`insert q G` is in convex position for every `G ⊆ P` (so `insert q' P` and `insert q P` contain
convex `n`-gons for the exact same `n`). -/
theorem exists_perturbation_isPlanarGeneric_insert
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))))
    {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ P)
    (hgen : EuclideanSpace.InAffineGeneralPosition
      (insert q (P : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ q' : EuclideanSpace ℝ (Fin 2), q' ∉ P ∧
      IsPlanarGeneric (insert q' (P : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b →
        (0 < stdPlaneOrientation.areaForm (b - a) (q - a) ↔
          0 < stdPlaneOrientation.areaForm (b - a) (q' - a))) ∧
      (∀ G : Finset (EuclideanSpace ℝ (Fin 2)),
        (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) →
          (IsInPlanarConvexPosition (insert q' (G : Set (EuclideanSpace ℝ (Fin 2)))) ↔
            IsInPlanarConvexPosition (insert q (G : Set (EuclideanSpace ℝ (Fin 2)))))) ∧
      (∀ n : ℕ,
        HasConvexNGon (insert q' (P : Set (EuclideanSpace ℝ (Fin 2)))) n ↔
          HasConvexNGon (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) n) := by
  classical
  let B₁ : Finset ℝ := (P.filter (fun p ↦ 0 < p 0 - q 0)).image (fun p ↦ p 0 - q 0)
  let B₂ : Finset ℝ := (P.offDiag.filter (fun ab ↦ ab.2 1 - ab.1 1 ≠ 0)).image
    (fun ab ↦ |stdPlaneOrientation.areaForm (ab.2 - ab.1) (q - ab.1)| / |ab.2 1 - ab.1 1|)
  let B : Finset ℝ := insert 1 (B₁ ∪ B₂)
  have hB_ne : B.Nonempty := Finset.insert_nonempty 1 (B₁ ∪ B₂)
  let m : ℝ := B.min' hB_ne
  have hm_pos : 0 < m := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_offDiag, B₁, B₂] at hr
    rcases hr with rfl | ⟨p, ⟨_, hp⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨⟨haP, hbP, hab⟩, hdy⟩, rfl⟩
    · norm_num
    · exact hp
    · have harea_ne : stdPlaneOrientation.areaForm (b - a) (q - a) ≠ 0 :=
        (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen
          a (Set.mem_insert_of_mem q haP) b (Set.mem_insert_of_mem q hbP) q (Set.mem_insert q _)
          hab (fun h ↦ hqP (h ▸ haP)) (fun h ↦ hqP (h ▸ hbP))
      exact div_pos (abs_pos.mpr harea_ne) (abs_pos.mpr hdy)
  let t : ℝ := m / 2
  have ht_pos : 0 < t := half_pos hm_pos
  have ht_lt : ∀ r ∈ B, t < r := fun r hr ↦ by
    have hm_le : m ≤ r := Finset.min'_le B r hr
    dsimp [t]; linarith
  let q' : EuclideanSpace ℝ (Fin 2) := q + planarPoint t 0
  have hq'0_ne : ∀ p ∈ P, q' 0 ≠ p 0 := by
    intro p hpP hp_eq
    have hq'0 : q' 0 = q 0 + t := by simp [q']
    have ht_eq : p 0 - q 0 = t := by linarith
    have hmemB : t ∈ B := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left B₂ ?_)
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, ?_⟩, ht_eq⟩
      linarith
    exact (ht_lt t hmemB).ne rfl
  have hq'P : q' ∉ P := fun h ↦ hq'0_ne q' h rfl
  have hsign : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (0 < stdPlaneOrientation.areaForm (b - a) (q - a) ↔
        0 < stdPlaneOrientation.areaForm (b - a) (q' - a)) ∧
      stdPlaneOrientation.areaForm (b - a) (q' - a) ≠ 0 := by
    intro a haP b hbP hab
    let Δ := stdPlaneOrientation.areaForm (b - a) (q - a)
    let Δ' := stdPlaneOrientation.areaForm (b - a) (q' - a)
    have hΔ_ne : Δ ≠ 0 :=
      (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero _).mp hgen
        a (Set.mem_insert_of_mem q haP) b (Set.mem_insert_of_mem q hbP) q (Set.mem_insert q _)
        hab (fun h ↦ hqP (h ▸ haP)) (fun h ↦ hqP (h ▸ hbP))
    have hdiff : Δ' - Δ = -t * (b 1 - a 1) := by
      simp only [Δ, Δ', q', stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
        planarPoint_apply_zero, planarPoint_apply_one]
      ring
    have hbound : |Δ' - Δ| < |Δ| := by
      rw [hdiff, abs_mul, abs_neg, abs_of_pos ht_pos]
      by_cases hdy : b 1 - a 1 = 0
      · rw [hdy, abs_zero, mul_zero]; exact abs_pos.mpr hΔ_ne
      · have hmemB : |Δ| / |b 1 - a 1| ∈ B := by
          refine Finset.mem_insert_of_mem (Finset.mem_union_right B₁ ?_)
          exact Finset.mem_image.mpr
            ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨haP, hbP, hab⟩, hdy⟩, rfl⟩
        have hlt := ht_lt _ hmemB
        exact (lt_div_iff₀ (abs_pos.mpr hdy)).mp hlt
    have h1 : 0 < Δ → 0 < Δ' := fun h ↦ by
      have habs : |Δ| = Δ := abs_of_pos h
      linarith [(abs_lt.mp (habs ▸ hbound)).1]
    have h2 : Δ < 0 → Δ' < 0 := fun h ↦ by
      have habs : |Δ| = -Δ := abs_of_neg h
      linarith [(abs_lt.mp (habs ▸ hbound)).2]
    have hΔ'_ne : Δ' ≠ 0 := by
      rcases lt_or_gt_of_ne hΔ_ne with hneg | hpos
      · exact (h2 hneg).ne
      · exact (h1 hpos).ne'
    refine ⟨⟨h1, fun hpos' ↦ ?_⟩, hΔ'_ne⟩
    exact (lt_or_gt_of_ne hΔ_ne).resolve_left (fun hneg ↦ (h2 hneg).not_gt hpos')
  have hgen' : EuclideanSpace.InAffineGeneralPosition
      (insert q' (P : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    intro x hx y hy z hz hxy hxz hyz
    have hP_of : ∀ u ∈ insert q' (P : Set (EuclideanSpace ℝ (Fin 2))), u ≠ q' → u ∈ P :=
      fun u hu huq ↦ (Set.mem_insert_iff.mp hu).resolve_left huq
    by_cases hxq : x = q'
    · subst hxq
      have hyP : y ∈ P := hP_of y hy hxy.symm
      have hzP : z ∈ P := hP_of z hz hxz.symm
      have heq : stdPlaneOrientation.areaForm (y - q') (z - q') =
          stdPlaneOrientation.areaForm (z - y) (q' - y) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [heq]
      exact (hsign y hyP z hzP hyz).2
    · by_cases hyq : y = q'
      · subst hyq
        have hxP : x ∈ P := hP_of x hx hxq
        have hzP : z ∈ P := hP_of z hz hyz.symm
        rw [stdPlaneOrientation.areaForm_swap, neg_ne_zero]
        exact (hsign x hxP z hzP hxz).2
      · by_cases hzq : z = q'
        · subst hzq
          have hxP : x ∈ P := hP_of x hx hxq
          have hyP : y ∈ P := hP_of y hy hyq
          exact (hsign x hxP y hyP hxy).2
        · exact hP.areaForm_ne_zero (hP_of x hx hxq) (hP_of y hy hyq) (hP_of z hz hzq)
            hxy hxz hyz
  have hgeneric' : IsPlanarGeneric (insert q' (P : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨hgen', ?_⟩
    intro x hx y hy h0
    rcases hx with rfl | hxP <;> rcases hy with rfl | hyP
    · rfl
    · exact absurd h0 (hq'0_ne y hyP)
    · exact absurd h0.symm (hq'0_ne x hxP)
    · exact hP.2 hxP hyP h0
  have hconv_equiv : ∀ G : Finset (EuclideanSpace ℝ (Fin 2)),
      (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) →
        (IsInPlanarConvexPosition (insert q' (G : Set (EuclideanSpace ℝ (Fin 2)))) ↔
          IsInPlanarConvexPosition (insert q (G : Set (EuclideanSpace ℝ (Fin 2))))) :=
    fun G hGP ↦ isInPlanarConvexPosition_insert_iff_of_areaForm_iff hGP
      (Finset.mem_coe.not.mpr hqP) (Finset.mem_coe.not.mpr hq'P) hgen hgen'
      (fun a ha b hb hab ↦ (hsign a ha b hb hab).1)
  refine ⟨q', hq'P, hgeneric', fun a ha b hb hab ↦ (hsign a ha b hb hab).1, hconv_equiv,
    fun n ↦ hasConvexNGon_insert_iff_of_isInPlanarConvexPosition_equiv
      (Finset.mem_coe.not.mpr hqP) (Finset.mem_coe.not.mpr hq'P) hconv_equiv n⟩

end PlanarPerturbation

end EuclideanGeometry
