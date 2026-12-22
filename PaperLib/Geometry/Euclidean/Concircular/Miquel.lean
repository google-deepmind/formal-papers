module

public import PaperLib.Geometry.Euclidean.Concircular.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Euclidean.Sphere.Tangent

/-!
# Planar and Three-Dimensional Miquel Theorems

Coordinate-free proofs of Planar Miquel's Theorem and the Euclidean Miquel Cube / 3D Theorem in
real Euclidean affine spaces in the `EuclideanGeometry` namespace, together with uniqueness of the
Miquel point and concrete benchmark witnesses and non-coplanar counterexamples in
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`:

* **Planar Miquel's theorem (`EuclideanGeometry.miquel_theorem_planar`)**: given a non-collinear
  triangle `A, B, C` and points `P_ab ∈ line[ℝ, A, B]`, `P_ac ∈ line[ℝ, A, C]`,
  `P_bc ∈ line[ℝ, B, C]` distinct from `A, B, C`, the circumcircles of `(A, P_ab, P_ac)`,
  `(B, P_ab, P_bc)`, and `(C, P_ac, P_bc)` concur at a common point `M`.
* **Euclidean Miquel's cube / 3D theorem (`EuclideanGeometry.miquel_theorem_euclidean` and
  `EuclideanGeometry.miquel_theorem_euclidean_of_not_coplanar`)**: given seven points
  `r, r_a, r_b, r_c, r_ab, r_ac, r_bc` in generic position such that `{r, r_a, r_b, r_ab}`,
  `{r, r_a, r_c, r_ac}`, and `{r, r_b, r_c, r_bc}` are concyclic, the three circles through
  `{r_a, r_ab, r_ac}`, `{r_b, r_ab, r_bc}`, and `{r_c, r_ac, r_bc}` concur at a common point
  `r_abc`, which is unique (`EuclideanGeometry.miquel_point_unique`) whenever the three circles
  are pairwise distinct.
* **Non-coplanar counterexamples and non-vacuity witnesses**: four cospherical points on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` that are not coplanar and hence not
  concyclic (`EuclideanGeometry.not_concyclic_unitSphere_fin3`), together with explicit planar and
  3D Miquel witnesses.

## Main declarations

* `EuclideanGeometry.concyclic_insert_inversion_line`.
* `EuclideanGeometry.miquel_theorem_planar`.
* `EuclideanGeometry.miquel_theorem_euclidean`,
  `EuclideanGeometry.miquel_theorem_euclidean_of_not_coplanar`,
  `EuclideanGeometry.miquel_point_unique`.
* `EuclideanGeometry.not_coplanar_unitSphere_fin3`,
  `EuclideanGeometry.not_concyclic_unitSphere_fin3`,
  `EuclideanGeometry.miquel_planar_witness_fin2`,
  `EuclideanGeometry.miquel_euclidean_cube_witness_fin3`.

## References

* Adam Doliwa, *Bäcklund transformations as integrable discretization. The geometric approach*,
  arXiv:2308.15959 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set AffineSubspace
open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Line Inversion and Elementary Collinearity Helpers -/

private lemma inversion_vsub_center_norm (o : P) (r : ℝ) (x : P) :
    inversion o r x -ᵥ o = (r ^ 2 / ‖x -ᵥ o‖ ^ 2) • (x -ᵥ o) := by
  rw [inversion_vsub_center, dist_eq_norm_vsub V x o, div_pow]

private lemma lineMap_mem_line (a b : P) (t : ℝ) :
    AffineMap.lineMap a b t ∈ line[ℝ, a, b] := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    ((line[ℝ, a, b] : AffineSubspace ℝ P).direction.smul_mem t
      (vsub_mem_direction (right_mem_affineSpan_pair ℝ a b) (left_mem_affineSpan_pair ℝ a b)))
    (left_mem_affineSpan_pair ℝ a b)

private lemma collinear_of_subset_line {u v x y z : P}
    (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v]) (hz : z ∈ line[ℝ, u, v]) :
    Collinear ℝ ({x, y, z} : Set P) := by
  have hfd : FiniteDimensional ℝ (line[ℝ, u, v] : AffineSubspace ℝ P).direction := by
    rw [direction_affineSpan]; exact finite_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hle : vectorSpan ℝ ({x, y, z} : Set P) ≤
      (line[ℝ, u, v] : AffineSubspace ℝ P).direction := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    have hp' : p ∈ line[ℝ, u, v] := by rcases hp with rfl | rfl | rfl <;> assumption
    have hq' : q ∈ line[ℝ, u, v] := by rcases hq with rfl | rfl | rfl <;> assumption
    exact vsub_mem_direction hp' hq'
  have hfd3 : FiniteDimensional ℝ (vectorSpan ℝ ({x, y, z} : Set P)) :=
    Submodule.finiteDimensional_of_le hle
  rw [collinear_iff_finrank_le_one]
  have hdim1 : Module.finrank ℝ (line[ℝ, u, v] : AffineSubspace ℝ P).direction ≤ 1 := by
    rw [direction_affineSpan, ← collinear_iff_finrank_le_one]
    exact collinear_pair ℝ u v
  exact (Submodule.finrank_mono hle).trans hdim1

private lemma mem_line_iff_exists_lineMap {a b x : P} :
    x ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, x = AffineMap.lineMap a b t := by
  constructor
  · intro hx
    have hv : x -ᵥ a ∈ vectorSpan ℝ ({a, b} : Set P) :=
      (direction_affineSpan ℝ {a, b}).symm ▸
        vsub_mem_direction hx (left_mem_affineSpan_pair ℝ a b)
    rw [vectorSpan_eq_span_vsub_set_left ℝ (by simp : a ∈ ({a, b} : Set P)),
      Set.image_insert_eq, Set.image_singleton, vsub_self, Submodule.span_insert_zero,
      Submodule.mem_span_singleton] at hv
    rcases hv with ⟨t, ht⟩
    exact ⟨-t, by
      rw [AffineMap.lineMap_apply, ← neg_vsub_eq_vsub_rev a b, smul_neg, neg_smul, ht,
        neg_neg, vsub_vadd]⟩
  · rintro ⟨t, rfl⟩
    exact lineMap_mem_line a b t

private lemma exists_line_orth_proj (o a b : P) :
    ∃ p₀ ∈ line[ℝ, a, b], ∀ y ∈ line[ℝ, a, b], ⟪y -ᵥ p₀, o -ᵥ p₀⟫ = 0 := by
  by_cases hab : a = b
  · subst hab
    refine ⟨a, left_mem_affineSpan_pair ℝ a a, fun y hy ↦ ?_⟩
    have hy_eq : y = a := by simpa using hy
    rw [hy_eq, vsub_self, inner_zero_left]
  · set u : V := b -ᵥ a
    have hu : u ≠ 0 := vsub_ne_zero.2 (Ne.symm hab)
    have hu2 : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 hu
    set t₀ : ℝ := ⟪o -ᵥ a, u⟫ / ⟪u, u⟫
    let p₀ : P := AffineMap.lineMap a b t₀
    refine ⟨p₀, lineMap_mem_line a b t₀, fun y hy ↦ ?_⟩
    rcases mem_line_iff_exists_lineMap.1 hy with ⟨t, rfl⟩
    have hyp₀ : AffineMap.lineMap a b t -ᵥ p₀ = (t - t₀) • u := by
      dsimp [p₀]
      rw [← vsub_sub_vsub_cancel_right _ _ a, AffineMap.lineMap_vsub_left,
        AffineMap.lineMap_vsub_left, ← sub_smul]
    have hop₀ : o -ᵥ p₀ = (o -ᵥ a) - t₀ • u := by
      dsimp [p₀]
      rw [← vsub_sub_vsub_cancel_right o _ a, AffineMap.lineMap_vsub_left]
    rw [hyp₀, hop₀, real_inner_smul_left, inner_sub_right, real_inner_smul_right]
    have hzero : ⟪u, o -ᵥ a⟫ - t₀ * ⟪u, u⟫ = 0 := by
      dsimp [t₀]
      rw [real_inner_comm u (o -ᵥ a)]
      field_simp
      ring
    rw [hzero, mul_zero]

/-- Inversion centered at `o ∉ line[ℝ, a, b]` maps `line[ℝ, a, b]` into a circle passing
through `o`. -/
theorem concyclic_insert_inversion_line (o a b : P) (r : ℝ)
    (ho : o ∉ line[ℝ, a, b]) :
    Concyclic (insert o (inversion o r '' (line[ℝ, a, b] : Set P))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine (concyclic_singleton o).subset ?_
    rintro x (rfl | ⟨y, _, rfl⟩) <;> simp
  obtain ⟨p₀, hp₀_mem, hp₀_orth⟩ := exists_line_orth_proj o a b
  have hp₀ne : p₀ ≠ o := fun h ↦ ho (h ▸ hp₀_mem)
  set dsq : ℝ := ‖p₀ -ᵥ o‖ ^ 2
  have hdsq_pos : 0 < dsq := sq_pos_of_pos (norm_pos_iff.2 (vsub_ne_zero.2 hp₀ne))
  have hinner_line : ∀ y ∈ line[ℝ, a, b], ⟪y -ᵥ o, p₀ -ᵥ o⟫ = dsq := by
    intro y hy
    have h1 : y -ᵥ o = (y -ᵥ p₀) + (p₀ -ᵥ o) := (vsub_add_vsub_cancel y p₀ o).symm
    have h2 : ⟪y -ᵥ p₀, p₀ -ᵥ o⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev o p₀, inner_neg_right, hp₀_orth y hy, neg_zero]
    rw [h1, inner_add_left, h2, zero_add, real_inner_self_eq_norm_sq]
  have hnorm_line : ∀ y ∈ line[ℝ, a, b], ‖y -ᵥ o‖ ^ 2 = ‖y -ᵥ p₀‖ ^ 2 + dsq := by
    intro y hy
    have h1 : y -ᵥ o = (y -ᵥ p₀) + (p₀ -ᵥ o) := (vsub_add_vsub_cancel y p₀ o).symm
    have h2 : ⟪y -ᵥ p₀, p₀ -ᵥ o⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev o p₀, inner_neg_right, hp₀_orth y hy, neg_zero]
    rw [h1, norm_add_sq_real, h2, mul_zero, add_zero]
  let c : P := (r ^ 2 / (2 * dsq)) • (p₀ -ᵥ o) +ᵥ o
  let R : ℝ := dist o c
  have hsub_sphere :
      insert o (inversion o r '' (line[ℝ, a, b] : Set P)) ⊆ Metric.sphere c R := by
    rintro x (rfl | ⟨y, hy, rfl⟩)
    · exact Metric.mem_sphere.2 rfl
    · have hy_pos : 0 < ‖y -ᵥ o‖ ^ 2 := by
        linarith [hnorm_line y hy, sq_nonneg ‖y -ᵥ p₀‖]
      have hy_ne : ‖y -ᵥ o‖ ^ 2 ≠ 0 := hy_pos.ne'
      rw [Metric.mem_sphere, dist_eq_norm_vsub V, ← sq_eq_sq₀ (norm_nonneg _) dist_nonneg,
        dist_eq_norm_vsub V o c]
      have hdiff : inversion o r y -ᵥ c =
          (r ^ 2 / ‖y -ᵥ o‖ ^ 2) • (y -ᵥ o) - (r ^ 2 / (2 * dsq)) • (p₀ -ᵥ o) := by
        rw [← vsub_sub_vsub_cancel_right (inversion o r y) c o,
          inversion_vsub_center_norm, vadd_vsub]
      have hoc : o -ᵥ c = -((r ^ 2 / (2 * dsq)) • (p₀ -ᵥ o)) := by
        dsimp [c]
        rw [vsub_vadd_eq_vsub_sub, vsub_self, zero_sub]
      have ha2 : ‖(r ^ 2 / ‖y -ᵥ o‖ ^ 2) • (y -ᵥ o)‖ ^ 2 = r ^ 4 / ‖y -ᵥ o‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
        field_simp
      have hb2 : ‖(r ^ 2 / (2 * dsq)) • (p₀ -ᵥ o)‖ ^ 2 = r ^ 4 / (4 * dsq) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
        change (r ^ 2) ^ 2 / (2 * dsq) ^ 2 * dsq = r ^ 4 / (4 * dsq)
        field_simp
        ring
      have hab : ⟪(r ^ 2 / ‖y -ᵥ o‖ ^ 2) • (y -ᵥ o), (r ^ 2 / (2 * dsq)) • (p₀ -ᵥ o)⟫ =
          r ^ 4 / (2 * ‖y -ᵥ o‖ ^ 2) := by
        rw [real_inner_smul_left, real_inner_smul_right, hinner_line y hy]
        field_simp
      rw [hdiff, norm_sub_sq_real, ha2, hb2, hab, hoc, norm_neg, hb2]
      ring
  let pl : AffineSubspace ℝ P := affineSpan ℝ ({o, a, b} : Set P)
  have hsub_pl : insert o (inversion o r '' (line[ℝ, a, b] : Set P)) ⊆ (pl : Set P) := by
    have hopl : o ∈ pl := mem_affineSpan ℝ (by simp)
    have hline_le : line[ℝ, a, b] ≤ pl :=
      affineSpan_le.2 (by rintro z (rfl | rfl) <;> exact mem_affineSpan ℝ (by simp))
    rintro x (rfl | ⟨y, hy, rfl⟩)
    · exact hopl
    · exact mapsTo_inversion_affineSubspace_of_mem hopl (hline_le hy)
  have hfd : FiniteDimensional ℝ pl.direction := by
    rw [direction_affineSpan]
    exact finite_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hdim : Module.finrank ℝ pl.direction ≤ 2 := by
    rw [direction_affineSpan, ← coplanar_iff_finrank_le_two]
    have hset : ({o, a, b} : Set P) = insert o ({a, b} : Set P) := rfl
    rw [hset]
    exact (collinear_pair ℝ a b).coplanar_insert o
  exact concyclic_of_subset_sphere_of_le hsub_sphere hsub_pl hdim

private lemma left_mem_line_of_right_mem {a b c : P}
    (hbc : c ∈ line[ℝ, a, b]) (hca : c ≠ a) : b ∈ line[ℝ, a, c] := by
  rcases mem_line_iff_exists_lineMap.1 hbc with ⟨t, rfl⟩
  have ht : t ≠ 0 := by
    rintro rfl
    simp at hca
  rw [mem_line_iff_exists_lineMap]
  refine ⟨t⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_vsub_left, smul_smul,
    inv_mul_cancel₀ ht, one_smul, vsub_vadd]

private lemma not_collinear_vertex_of_mem_lines {A B C P_ab P_ac : P}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hPab : P_ab ∈ line[ℝ, A, B]) (hPabA : P_ab ≠ A)
    (hPac : P_ac ∈ line[ℝ, A, C]) (hPacA : P_ac ≠ A) :
    ¬ Collinear ℝ ({A, P_ab, P_ac} : Set P) := by
  intro hcol
  apply hABC
  have hPac_ab : P_ac ∈ line[ℝ, A, P_ab] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPabA.symm
  have hle_ab : line[ℝ, A, P_ab] ≤ line[ℝ, A, B] :=
    affineSpan_le.2 (by
      rintro x (rfl | rfl)
      · exact left_mem_affineSpan_pair _ _ _
      · exact hPab)
  have hPac_AB : P_ac ∈ line[ℝ, A, B] := hle_ab hPac_ab
  have hC_mem : C ∈ line[ℝ, A, P_ac] := left_mem_line_of_right_mem hPac hPacA
  have hle_ac : line[ℝ, A, P_ac] ≤ line[ℝ, A, B] :=
    affineSpan_le.2 (by
      rintro x (rfl | rfl)
      · exact left_mem_affineSpan_pair _ _ _
      · exact hPac_AB)
  exact (collinear_insert_of_mem_affineSpan_pair (hle_ac hC_mem)).subset
    (by rintro x (rfl | rfl | rfl) <;> simp)

private lemma mem_line_inversion_self {o A X : P} {r : ℝ}
    (hA : A ≠ o) (hX : X ≠ o) (hmem : X ∈ line[ℝ, o, A]) :
    inversion o r X ∈ line[ℝ, o, inversion o r A] := by
  rcases mem_line_iff_exists_lineMap.1 hmem with ⟨t, rfl⟩
  have ht : t ≠ 0 := by
    rintro rfl
    simp at hX
  have hAv_ne : ‖A -ᵥ o‖ ≠ 0 := norm_ne_zero_iff.2 (vsub_ne_zero.2 hA)
  rw [mem_line_iff_exists_lineMap]
  refine ⟨t⁻¹, vsub_left_cancel (p := o) ?_⟩
  rw [inversion_vsub_center_norm, AffineMap.lineMap_vsub_left, AffineMap.lineMap_vsub_left,
    inversion_vsub_center_norm, smul_smul, smul_smul]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

private lemma mem_line_inversion_self_iff {o A X : P} {r : ℝ} (hr : r ≠ 0)
    (hA : A ≠ o) (hX : X ≠ o) :
    inversion o r X ∈ line[ℝ, o, inversion o r A] ↔ X ∈ line[ℝ, o, A] := by
  refine ⟨fun h ↦ ?_, mem_line_inversion_self hA hX⟩
  have h2 := mem_line_inversion_self (r := r)
    ((inversion_eq_center hr).not.2 hA) ((inversion_eq_center hr).not.2 hX) h
  simpa only [inversion_inversion o hr] using h2

private lemma not_collinear_inversion_of_ne {o A B : P} {r : ℝ} (hr : r ≠ 0)
    (hABC : ¬ Collinear ℝ ({o, A, B} : Set P)) :
    ¬ Collinear ℝ ({o, inversion o r A, inversion o r B} : Set P) := by
  have hA : A ≠ o := fun h ↦ hABC
    ((collinear_pair ℝ o B).subset (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  have hB : B ≠ o := fun h ↦ hABC
    ((collinear_pair ℝ o A).subset (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  have hA' : inversion o r A ≠ o := (inversion_eq_center hr).not.2 hA
  intro hcol
  have hmem' : inversion o r B ∈ line[ℝ, o, inversion o r A] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hA'.symm
  have hmem : B ∈ line[ℝ, o, A] := (mem_line_inversion_self_iff hr hA hB).1 hmem'
  exact hABC ((collinear_insert_of_mem_affineSpan_pair hmem).subset
    (by rintro x (rfl | rfl | rfl) <;> simp))

/-! ### Planar Miquel's Theorem -/

open scoped Module.Oriented.Arbitrary in
private lemma miquel_inverted_concurrence (pl : AffineSubspace ℝ P) [Nonempty pl]
    [Fact (Module.finrank ℝ pl.direction = 2)] [Module.Oriented ℝ pl.direction (Fin 2)]
    {C A' B' P_ab' P_ac' P_bc' : pl} {s_AB' s_A' s_B' : Sphere pl}
    (hC_sAB' : C ∈ s_AB') (hA'_sAB' : A' ∈ s_AB') (hB'_sAB' : B' ∈ s_AB')
    (hPab'_sAB' : P_ab' ∈ s_AB')
    (hA'_sA' : A' ∈ s_A') (hPab'_sA' : P_ab' ∈ s_A') (hPac'_sA' : P_ac' ∈ s_A')
    (hB'_sB' : B' ∈ s_B') (hPab'_sB' : P_ab' ∈ s_B') (hPbc'_sB' : P_bc' ∈ s_B')
    (hC_not_sA' : C ∉ s_A')
    (hA'B' : A' ≠ B') (hPab'A' : P_ab' ≠ A') (hPab'B' : P_ab' ≠ B')
    (hPac'A' : P_ac' ≠ A') (hPbc'B' : P_bc' ≠ B')
    (hPab'Pac' : P_ab' ≠ P_ac') (hPac'Pbc' : P_ac' ≠ P_bc') (hPab'Pbc' : P_ab' ≠ P_bc')
    (hA'C : A' ≠ C) (hB'C : B' ≠ C)
    (hcol1 : (2 : ℤ) • ∡ P_ac' A' P_ab' = (2 : ℤ) • ∡ C A' P_ab')
    (hcol2 : (2 : ℤ) • ∡ P_ab' B' P_bc' = (2 : ℤ) • ∡ P_ab' B' C) :
    ∃ M' : pl, M' ∈ s_A' ∧ M' ∈ s_B' ∧ M' ∈ line[ℝ, P_ac', P_bc'] := by
  have hcenters_ne : s_A'.center ≠ s_B'.center := by
    intro hceq
    have hreq : s_A'.radius = s_B'.radius := by
      rw [← Sphere.mem_coe.1 hPab'_sA', ← Sphere.mem_coe.1 hPab'_sB', hceq]
    have hs_eq : s_A' = s_B' := Sphere.ext hceq hreq
    have hB'_sA' : B' ∈ s_A' := hs_eq ▸ hB'_sB'
    have hfd_pl : FiniteDimensional ℝ pl.direction :=
      Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ pl.direction = 2)
    let e_top : (⊤ : Submodule ℝ pl.direction) ≃ₗ[ℝ] pl.direction := Submodule.topEquiv
    have hfd_top : FiniteDimensional ℝ (⊤ : AffineSubspace ℝ pl).direction := by
      rw [direction_top]
      exact e_top.symm.finiteDimensional
    have hdim_top : Module.finrank ℝ (⊤ : AffineSubspace ℝ pl).direction = 2 := by
      rw [direction_top]
      exact e_top.finrank_eq.trans Fact.out
    have hcirc_eq : ((s_A' : Set pl) ∩ (⊤ : AffineSubspace ℝ pl)) =
        ((s_AB' : Set pl) ∩ (⊤ : AffineSubspace ℝ pl)) := by
      by_contra hne
      rcases @eq_or_eq_of_mem_circle_inter pl.direction pl _ _ _ _
        s_A' s_AB' ⊤ ⊤ hfd_top hfd_top
        (by simp) (by simp) hdim_top hdim_top hne
        A' B' P_ab'
        hA'_sA' (by simp) hA'_sAB' (by simp)
        hB'_sA' (by simp) hB'_sAB' (by simp)
        hPab'_sA' (by simp) hPab'_sAB' (by simp) with h | h | h
      · exact hA'B' h
      · exact hPab'A' h.symm
      · exact hPab'B' h.symm
    have hC_inter : C ∈ ((s_A' : Set pl) ∩ (⊤ : AffineSubspace ℝ pl)) :=
      hcirc_eq ▸ ⟨hC_sAB', by simp⟩
    exact hC_not_sA' hC_inter.1
  let o : Orientation ℝ pl.direction (Fin 2) := Module.Oriented.positiveOrientation
  let v : pl.direction := o.rotation (Real.pi / 2 : ℝ) (s_B'.center -ᵥ s_A'.center)
  have hv_ne : v ≠ 0 := by
    simp only [v, ne_eq, LinearIsometryEquiv.map_eq_zero_iff, vsub_eq_zero_iff_eq]
    exact hcenters_ne.symm
  have hv_orth : ⟪v, s_A'.center -ᵥ s_B'.center⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev s_B'.center s_A'.center, inner_neg_right]
    exact neg_eq_zero.2 (o.inner_rotation_pi_div_two_left (s_B'.center -ᵥ s_A'.center))
  let M' : pl := s_A'.secondInter P_ab' v
  have hM'_sA' : M' ∈ s_A' := (Sphere.secondInter_mem v).2 hPab'_sA'
  have hM'_eq : M' = s_B'.secondInter P_ab' v := by
    rw [← vsub_eq_zero_iff_eq, Sphere.secondInter_vsub_secondInter, hv_orth, mul_zero,
      zero_div, zero_smul]
  have hM'_sB' : M' ∈ s_B' := hM'_eq ▸ (Sphere.secondInter_mem v).2 hPab'_sB'
  refine ⟨M', hM'_sA', hM'_sB', ?_⟩
  by_cases hMPac : M' = P_ac'
  · rw [hMPac]; exact left_mem_affineSpan_pair ℝ P_ac' P_bc'
  by_cases hMPbc : M' = P_bc'
  · rw [hMPbc]; exact right_mem_affineSpan_pair ℝ P_ac' P_bc'
  have hcyc : (2 : ℤ) • ∡ C A' P_ab' = (2 : ℤ) • ∡ C B' P_ab' :=
    Sphere.two_zsmul_oangle_eq hC_sAB' hA'_sAB' hB'_sAB' hPab'_sAB'
      hA'C hPab'A'.symm hB'C hPab'B'.symm
  have h2z_zero : (2 : ℤ) • ∡ P_ac' M' P_bc' = 0 := by
    by_cases hMPab : M' = P_ab'
    · have hv_radA : ⟪v, P_ab' -ᵥ s_A'.center⟫ = 0 :=
        Sphere.secondInter_eq_self_iff.1 hMPab
      have hv_radB : ⟪v, P_ab' -ᵥ s_B'.center⟫ = 0 := by
        rw [← vsub_add_vsub_cancel P_ab' s_A'.center s_B'.center, inner_add_right,
          hv_radA, hv_orth, add_zero]
      let Q : pl := v +ᵥ P_ab'
      have hQPab : Q ≠ P_ab' := fun h ↦ hv_ne (by simpa [Q] using congrArg (· -ᵥ P_ab') h)
      have htanA : s_A'.IsTangentAt P_ab' line[ℝ, P_ab', Q] := by
        refine ⟨hPab'_sA', left_mem_affineSpan_pair ℝ P_ab' Q, affineSpan_le.2 ?_⟩
        rintro x (rfl | rfl)
        · exact s_A'.self_mem_orthRadius x
        · rw [SetLike.mem_coe, Sphere.mem_orthRadius_iff_inner_left]
          simpa [Q] using (real_inner_comm v (P_ab' -ᵥ s_A'.center) ▸ hv_radA)
      have htanB : s_B'.IsTangentAt P_ab' line[ℝ, P_ab', Q] := by
        refine ⟨hPab'_sB', left_mem_affineSpan_pair ℝ P_ab' Q, affineSpan_le.2 ?_⟩
        rintro x (rfl | rfl)
        · exact s_B'.self_mem_orthRadius x
        · rw [SetLike.mem_coe, Sphere.mem_orthRadius_iff_inner_left]
          simpa [Q] using (real_inner_comm v (P_ab' -ᵥ s_B'.center) ▸ hv_radB)
      have ht1 : (2 : ℤ) • ∡ Q P_ab' P_ac' = (2 : ℤ) • ∡ P_ab' A' P_ac' :=
        Sphere.two_zsmul_oangle_tangent_eq hPab'_sA' hPac'_sA' hA'_sA' htanA
          hQPab hPab'A'.symm hPac'A'.symm
      have ht2 : (2 : ℤ) • ∡ Q P_ab' P_bc' = (2 : ℤ) • ∡ P_ab' B' P_bc' :=
        Sphere.two_zsmul_oangle_tangent_eq hPab'_sB' hPbc'_sB' hB'_sB' htanB
          hQPab hPab'B'.symm hPbc'B'.symm
      have hsum : ∡ P_ac' P_ab' P_bc' = -∡ Q P_ab' P_ac' + ∡ Q P_ab' P_bc' := by
        rw [← oangle_rev Q P_ab' P_ac',
          oangle_add hPab'Pac'.symm hQPab hPab'Pbc'.symm]
      rw [hMPab, hsum, smul_add, smul_neg, ht1, ht2, ← smul_neg, ← oangle_rev,
        hcol1, hcol2, hcyc, ← smul_add, oangle_add hB'C.symm hPab'B' hB'C.symm,
        oangle_self_left_right]
      simp
    · have h1 : (2 : ℤ) • ∡ P_ac' M' P_ab' = (2 : ℤ) • ∡ P_ac' A' P_ab' :=
        Sphere.two_zsmul_oangle_eq hPac'_sA' hM'_sA' hA'_sA' hPab'_sA'
          hMPac hMPab hPac'A'.symm hPab'A'.symm
      have h2 : (2 : ℤ) • ∡ P_ab' M' P_bc' = (2 : ℤ) • ∡ P_ab' B' P_bc' :=
        Sphere.two_zsmul_oangle_eq hPab'_sB' hM'_sB' hB'_sB' hPbc'_sB'
          hMPab hMPbc hPab'B'.symm hPbc'B'.symm
      rw [← oangle_add (Ne.symm hMPac) (Ne.symm hMPab) (Ne.symm hMPbc), smul_add,
        h1, h2, hcol1, hcol2, hcyc, ← smul_add, oangle_add hB'C.symm hPab'B' hB'C.symm,
        oangle_self_left_right]
      simp
  have hcolM : Collinear ℝ ({P_ac', M', P_bc'} : Set pl) :=
    oangle_eq_zero_or_eq_pi_iff_collinear.1 (Real.Angle.two_zsmul_eq_zero_iff.1 h2z_zero)
  exact hcolM.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPac'Pbc'

private lemma miquel_planar_subspace (pl : AffineSubspace ℝ P) [Nonempty pl]
    [Fact (Module.finrank ℝ pl.direction = 2)] [Module.Oriented ℝ pl.direction (Fin 2)]
    {A B C P_ab P_ac P_bc : pl}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set pl))
    (hPab : P_ab ∈ line[ℝ, A, B]) (hPabA : P_ab ≠ A) (hPabB : P_ab ≠ B)
    (hPac : P_ac ∈ line[ℝ, A, C]) (hPacA : P_ac ≠ A) (hPacC : P_ac ≠ C)
    (hPbc : P_bc ∈ line[ℝ, B, C]) (hPbcB : P_bc ≠ B) (hPbcC : P_bc ≠ C) :
    ∃ M : pl,
      Concyclic ({A, P_ab, P_ac, M} : Set pl) ∧
      Concyclic ({B, P_ab, P_bc, M} : Set pl) ∧
      Concyclic ({C, P_ac, P_bc, M} : Set pl) := by
  have hAC : A ≠ C := fun h ↦ hABC
    ((collinear_pair ℝ B C).subset (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  have hBC : B ≠ C := fun h ↦ hABC
    ((collinear_pair ℝ A C).subset (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  have hAB : A ≠ B := fun h ↦ hABC
    ((collinear_pair ℝ B C).subset (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  have hPabC : P_ab ≠ C := by
    intro h
    rw [← h] at hABC
    exact hABC ((collinear_insert_of_mem_affineSpan_pair hPab).subset
      (by rintro x (rfl | rfl | rfl) <;> simp))
  let f : pl → pl := inversion C 1
  have hf_inv : Function.Involutive f := inversion_involutive C one_ne_zero
  let A' := f A
  let B' := f B
  let P_ab' := f P_ab
  let P_ac' := f P_ac
  let P_bc' := f P_bc
  have hA'C : A' ≠ C := (inversion_eq_center one_ne_zero).not.2 hAC
  have hB'C : B' ≠ C := (inversion_eq_center one_ne_zero).not.2 hBC
  have hPac'C : P_ac' ≠ C := (inversion_eq_center one_ne_zero).not.2 hPacC
  have hPbc'C : P_bc' ≠ C := (inversion_eq_center one_ne_zero).not.2 hPbcC
  have hA'B' : A' ≠ B' := fun h ↦ hAB (hf_inv.injective h)
  have hPab'A' : P_ab' ≠ A' := fun h ↦ hPabA (hf_inv.injective h)
  have hPab'B' : P_ab' ≠ B' := fun h ↦ hPabB (hf_inv.injective h)
  have hPac'A' : P_ac' ≠ A' := fun h ↦ hPacA (hf_inv.injective h)
  have hPbc'B' : P_bc' ≠ B' := fun h ↦ hPbcB (hf_inv.injective h)
  have hPab'Pac' : P_ab' ≠ P_ac' := by
    intro h
    have heq : P_ab = P_ac := hf_inv.injective h
    have hle_ac : line[ℝ, A, P_ab] ≤ line[ℝ, A, C] :=
      affineSpan_le.2 (by
        rintro x (rfl | rfl)
        · exact left_mem_affineSpan_pair _ _ _
        · exact heq ▸ hPac)
    exact hABC ((collinear_insert_of_mem_affineSpan_pair
      (hle_ac (left_mem_line_of_right_mem hPab hPabA))).subset
        (by rintro x (rfl | rfl | rfl) <;> simp))
  have hPac'Pbc' : P_ac' ≠ P_bc' := by
    intro h
    have heq : P_ac = P_bc := hf_inv.injective h
    have hle_bc : line[ℝ, C, P_ac] ≤ line[ℝ, B, C] :=
      affineSpan_le.2 (by
        rintro x (rfl | rfl)
        · exact right_mem_affineSpan_pair _ _ _
        · exact heq ▸ hPbc)
    rw [affineSpan_pair_comm] at hPac
    exact hABC ((collinear_insert_of_mem_affineSpan_pair
      (hle_bc (left_mem_line_of_right_mem hPac hPacC))).subset
        (by rintro x (rfl | rfl | rfl) <;> simp))
  have hPab'Pbc' : P_ab' ≠ P_bc' := by
    intro h
    have heq : P_ab = P_bc := hf_inv.injective h
    have hle_bc : line[ℝ, B, P_ab] ≤ line[ℝ, B, C] :=
      affineSpan_le.2 (by
        rintro x (rfl | rfl)
        · exact left_mem_affineSpan_pair _ _ _
        · exact heq ▸ hPbc)
    rw [affineSpan_pair_comm] at hPab
    exact hABC ((collinear_insert_of_mem_affineSpan_pair
      (hle_bc (left_mem_line_of_right_mem hPab hPabB))).subset
        (by rintro x (rfl | rfl | rfl) <;> simp))
  have hCA'B' : ¬ Collinear ℝ ({C, A', B'} : Set pl) :=
    not_collinear_inversion_of_ne one_ne_zero
      (fun h ↦ hABC (h.subset (by rintro x (rfl | rfl | rfl) <;> simp)))
  have hPac'_line : P_ac' ∈ line[ℝ, C, A'] :=
    mem_line_inversion_self hAC hPacC (by rw [affineSpan_pair_comm]; exact hPac)
  have hPbc'_line : P_bc' ∈ line[ℝ, C, B'] :=
    mem_line_inversion_self hBC hPbcC (by rw [affineSpan_pair_comm]; exact hPbc)
  have hcol_CA'Pac' : Collinear ℝ ({P_ac', A', C} : Set pl) :=
    (collinear_insert_of_mem_affineSpan_pair hPac'_line).subset
      (by rintro x (rfl | rfl | rfl) <;> simp)
  have hcol_CB'Pbc' : Collinear ℝ ({P_bc', B', C} : Set pl) :=
    (collinear_insert_of_mem_affineSpan_pair hPbc'_line).subset
      (by rintro x (rfl | rfl | rfl) <;> simp)
  have hA'tri : ¬ Collinear ℝ ({A', P_ab', P_ac'} : Set pl) := by
    intro hcol
    have hPab'_mem : P_ab' ∈ line[ℝ, A', P_ac'] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPac'A'.symm
    have hle : line[ℝ, A', P_ac'] ≤ line[ℝ, C, A'] :=
      affineSpan_le.2 (by
        rintro x (rfl | rfl)
        · exact right_mem_affineSpan_pair _ _ _
        · exact hPac'_line)
    have hPab_CA : P_ab ∈ line[ℝ, C, A] :=
      (mem_line_inversion_self_iff one_ne_zero hAC hPabC).1 (hle hPab'_mem)
    rw [affineSpan_pair_comm] at hPab_CA
    exact not_collinear_vertex_of_mem_lines hABC hPab hPabA hPab_CA hPabA
      ((collinear_pair ℝ A P_ab).subset (by rintro x (rfl | rfl | rfl) <;> simp))
  have hB'tri : ¬ Collinear ℝ ({B', P_ab', P_bc'} : Set pl) := by
    intro hcol
    have hPab'_mem : P_ab' ∈ line[ℝ, B', P_bc'] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPbc'B'.symm
    have hle : line[ℝ, B', P_bc'] ≤ line[ℝ, C, B'] :=
      affineSpan_le.2 (by
        rintro x (rfl | rfl)
        · exact right_mem_affineSpan_pair _ _ _
        · exact hPbc'_line)
    have hPab_CB : P_ab ∈ line[ℝ, C, B] :=
      (mem_line_inversion_self_iff one_ne_zero hBC hPabC).1 (hle hPab'_mem)
    rw [affineSpan_pair_comm] at hPab_CB
    have hBAC : ¬ Collinear ℝ ({B, A, C} : Set pl) := fun h ↦
      hABC (h.subset (by rintro x (rfl | rfl | rfl) <;> simp))
    rw [affineSpan_pair_comm] at hPab
    exact not_collinear_vertex_of_mem_lines hBAC hPab hPabB hPab_CB hPabB
      ((collinear_pair ℝ B P_ab).subset (by rintro x (rfl | rfl | rfl) <;> simp))
  let t_CAB : Affine.Triangle ℝ pl :=
    ⟨![C, A', B'], affineIndependent_iff_not_collinear_set.2 hCA'B'⟩
  let s_AB' : Sphere pl := t_CAB.circumsphere
  have hC_sAB' : C ∈ s_AB' := t_CAB.mem_circumsphere 0
  have hA'_sAB' : A' ∈ s_AB' := t_CAB.mem_circumsphere 1
  have hB'_sAB' : B' ∈ s_AB' := t_CAB.mem_circumsphere 2
  have hPab'_sAB' : P_ab' ∈ s_AB' := by
    have hc_ne : s_AB'.center ≠ C :=
      (Sphere.ne_center_of_mem_of_mem_of_ne hC_sAB' hA'_sAB' hA'C.symm).symm
    let y₀ : pl := f s_AB'.center
    have hmem_iff : ∀ X : pl, X ≠ C →
        (f X ∈ (s_AB' : Set pl) ↔ X ∈ AffineSubspace.perpBisector C y₀) := by
      intro X hXC
      have h1 := (inversion_mem_perpBisector_inversion_iff (c := C) (R := 1)
        (y := s_AB'.center) one_ne_zero
        ((inversion_eq_center one_ne_zero).not.2 hXC) hc_ne).symm
      have hfx : inversion C 1 (f X) = X := hf_inv X
      rw [hfx] at h1
      change dist (f X) s_AB'.center = s_AB'.radius ↔ X ∈ AffineSubspace.perpBisector C y₀
      have hCs : dist C s_AB'.center = s_AB'.radius := hC_sAB'
      rw [← hCs, dist_comm C s_AB'.center]
      exact h1
    have hA_pb : A ∈ AffineSubspace.perpBisector C y₀ := (hmem_iff A hAC).1 hA'_sAB'
    have hB_pb : B ∈ AffineSubspace.perpBisector C y₀ := (hmem_iff B hBC).1 hB'_sAB'
    have hle_pb : line[ℝ, A, B] ≤ AffineSubspace.perpBisector C y₀ :=
      affineSpan_le.2 (by rintro x (rfl | rfl) <;> assumption)
    exact (hmem_iff P_ab hPabC).2 (hle_pb hPab)
  let t_A' : Affine.Triangle ℝ pl :=
    ⟨![A', P_ab', P_ac'], affineIndependent_iff_not_collinear_set.2 hA'tri⟩
  let s_A' : Sphere pl := t_A'.circumsphere
  have hA'_sA' : A' ∈ s_A' := t_A'.mem_circumsphere 0
  have hPab'_sA' : P_ab' ∈ s_A' := t_A'.mem_circumsphere 1
  have hPac'_sA' : P_ac' ∈ s_A' := t_A'.mem_circumsphere 2
  let t_B' : Affine.Triangle ℝ pl :=
    ⟨![B', P_ab', P_bc'], affineIndependent_iff_not_collinear_set.2 hB'tri⟩
  let s_B' : Sphere pl := t_B'.circumsphere
  have hB'_sB' : B' ∈ s_B' := t_B'.mem_circumsphere 0
  have hPab'_sB' : P_ab' ∈ s_B' := t_B'.mem_circumsphere 1
  have hPbc'_sB' : P_bc' ∈ s_B' := t_B'.mem_circumsphere 2
  have hC_not_sA' : C ∉ s_A' := fun hCs ↦
    not_collinear_of_mem_sphere_of_pairwise_ne hPac'_sA' hA'_sA' hCs
      hPac'A' hPac'C hA'C hcol_CA'Pac'
  have hC_not_sB' : C ∉ s_B' := fun hCs ↦
    not_collinear_of_mem_sphere_of_pairwise_ne hPbc'_sB' hB'_sB' hCs
      hPbc'B' hPbc'C hB'C hcol_CB'Pbc'
  have hcol1 : (2 : ℤ) • ∡ P_ac' A' P_ab' = (2 : ℤ) • ∡ C A' P_ab' :=
    hcol_CA'Pac'.two_zsmul_oangle_eq_left hPac'A' hA'C.symm
  have hcol2 : (2 : ℤ) • ∡ P_ab' B' P_bc' = (2 : ℤ) • ∡ P_ab' B' C :=
    hcol_CB'Pbc'.two_zsmul_oangle_eq_right hPbc'B' hB'C.symm
  obtain ⟨M', hM'_sA', hM'_sB', hM'_line⟩ := miquel_inverted_concurrence pl
    hC_sAB' hA'_sAB' hB'_sAB' hPab'_sAB'
    hA'_sA' hPab'_sA' hPac'_sA' hB'_sB' hPab'_sB' hPbc'_sB'
    hC_not_sA' hA'B' hPab'A' hPab'B' hPac'A' hPbc'B'
    hPab'Pac' hPac'Pbc' hPab'Pbc' hA'C hB'C hcol1 hcol2
  let M : pl := f M'
  refine ⟨M, ?_, ?_, ?_⟩
  · have himg : ({A, P_ab, P_ac, M} : Set pl) ⊆ f '' (s_A' : Set pl) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨A', hA'_sA', hf_inv _⟩
      · exact ⟨P_ab', hPab'_sA', hf_inv _⟩
      · exact ⟨P_ac', hPac'_sA', hf_inv _⟩
      · exact ⟨M', hM'_sA', rfl⟩
    exact (concyclic_inversion_of_notMem (Set.Subset.refl _)
      (coplanar_of_fact_finrank_eq_two _) hC_not_sA').subset himg
  · have himg : ({B, P_ab, P_bc, M} : Set pl) ⊆ f '' (s_B' : Set pl) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨B', hB'_sB', hf_inv _⟩
      · exact ⟨P_ab', hPab'_sB', hf_inv _⟩
      · exact ⟨P_bc', hPbc'_sB', hf_inv _⟩
      · exact ⟨M', hM'_sB', rfl⟩
    exact (concyclic_inversion_of_notMem (Set.Subset.refl _)
      (coplanar_of_fact_finrank_eq_two _) hC_not_sB').subset himg
  · have hC_not_line : C ∉ line[ℝ, P_ac', P_bc'] := by
      intro hC_mem
      have hle1 : line[ℝ, C, P_ac'] ≤ line[ℝ, P_ac', P_bc'] :=
        affineSpan_le.2 (by
          rintro x (rfl | rfl)
          · exact hC_mem
          · exact left_mem_affineSpan_pair _ _ _)
      have hA'_mem : A' ∈ line[ℝ, P_ac', P_bc'] :=
        hle1 (hcol_CA'Pac'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPac'C.symm)
      have hle2 : line[ℝ, C, P_bc'] ≤ line[ℝ, P_ac', P_bc'] :=
        affineSpan_le.2 (by
          rintro x (rfl | rfl)
          · exact hC_mem
          · exact right_mem_affineSpan_pair _ _ _)
      have hB'_mem : B' ∈ line[ℝ, P_ac', P_bc'] :=
        hle2 (hcol_CB'Pbc'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPbc'C.symm)
      exact hCA'B' (collinear_of_subset_line hC_mem hA'_mem hB'_mem)
    have hsub : ({C, P_ac, P_bc, M} : Set pl) ⊆
        insert C (f '' (line[ℝ, P_ac', P_bc'] : Set pl)) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _
          ⟨P_ac', left_mem_affineSpan_pair ℝ P_ac' P_bc', hf_inv _⟩
      · exact Set.mem_insert_of_mem _
          ⟨P_bc', right_mem_affineSpan_pair ℝ P_ac' P_bc', hf_inv _⟩
      · exact Set.mem_insert_of_mem _ ⟨M', hM'_line, rfl⟩
    exact (concyclic_insert_inversion_line C P_ac' P_bc' 1 hC_not_line).subset hsub

private lemma mem_line_subtype_of_mem' {pl : AffineSubspace ℝ P} [Nonempty pl] {a b x : pl}
    (hx : (x : P) ∈ line[ℝ, (a : P), (b : P)]) : x ∈ line[ℝ, a, b] := by
  have hmap : (line[ℝ, a, b]).map pl.subtype = line[ℝ, (a : P), (b : P)] := by
    rw [AffineSubspace.map_span, Set.image_pair]
    rfl
  rw [← hmap, AffineSubspace.mem_map] at hx
  rcases hx with ⟨y, hy, hyx⟩
  exact Subtype.ext hyx ▸ hy

private lemma concyclic_subtype_to_ambient {pl : AffineSubspace ℝ P} [Nonempty pl]
    [FiniteDimensional ℝ pl.direction] (hd : Module.finrank ℝ pl.direction = 2)
    {S : Set pl} (hS : Concyclic S) :
    Concyclic ((pl.subtype '' S) : Set P) := by
  obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.1 hS.Cospherical
  have himg_sphere : ((pl.subtype '' S) : Set P) ⊆ Metric.sphere (s.center : P) s.radius := by
    rintro _ ⟨x, hx, rfl⟩
    exact Metric.mem_sphere.2 (Sphere.mem_coe.1 (hs hx))
  have himg_pl : ((pl.subtype '' S) : Set P) ⊆ (pl : Set P) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.prop
  exact concyclic_of_subset_sphere_of_le himg_sphere himg_pl (le_of_eq hd)

open scoped Module.Oriented.Arbitrary in
/-- **Planar Miquel's theorem**: given a non-collinear triangle `A, B, C` in a Euclidean affine
space and points `P_ab ∈ line[ℝ, A, B]`, `P_ac ∈ line[ℝ, A, C]`, `P_bc ∈ line[ℝ, B, C]` distinct
from `A, B, C`, the three circumcircles of `(A, P_ab, P_ac)`, `(B, P_ab, P_bc)`, and
`(C, P_ac, P_bc)` concur at a common point `M`. -/
theorem miquel_theorem_planar {A B C P_ab P_ac P_bc : P}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hPab : P_ab ∈ line[ℝ, A, B]) (hPabA : P_ab ≠ A) (hPabB : P_ab ≠ B)
    (hPac : P_ac ∈ line[ℝ, A, C]) (hPacA : P_ac ≠ A) (hPacC : P_ac ≠ C)
    (hPbc : P_bc ∈ line[ℝ, B, C]) (hPbcB : P_bc ≠ B) (hPbcC : P_bc ≠ C) :
    ∃ M : P,
      Concyclic ({A, P_ab, P_ac, M} : Set P) ∧
      Concyclic ({B, P_ab, P_bc, M} : Set P) ∧
      Concyclic ({C, P_ac, P_bc, M} : Set P) := by
  let pl : AffineSubspace ℝ P := affineSpan ℝ ({A, B, C} : Set P)
  have hA : A ∈ pl := mem_affineSpan ℝ (by simp)
  have hB : B ∈ pl := mem_affineSpan ℝ (by simp)
  have hC : C ∈ pl := mem_affineSpan ℝ (by simp)
  have hdim : Module.finrank ℝ pl.direction = 2 := by
    have hind : AffineIndependent ℝ ![A, B, C] :=
      affineIndependent_iff_not_collinear_set.2 hABC
    have hrange : Set.range ![A, B, C] = ({A, B, C} : Set P) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [direction_affineSpan, ← hrange]
    exact hind.finrank_vectorSpan (Fintype.card_fin 3)
  have : Nonempty pl := ⟨⟨A, hA⟩⟩
  have : Fact (Module.finrank ℝ pl.direction = 2) := ⟨hdim⟩
  let qA : pl := ⟨A, hA⟩
  let qB : pl := ⟨B, hB⟩
  let qC : pl := ⟨C, hC⟩
  have hAB_le : line[ℝ, A, B] ≤ pl := affineSpan_le.2 (by rintro x (rfl | rfl) <;> assumption)
  have hAC_le : line[ℝ, A, C] ≤ pl := affineSpan_le.2 (by rintro x (rfl | rfl) <;> assumption)
  have hBC_le : line[ℝ, B, C] ≤ pl := affineSpan_le.2 (by rintro x (rfl | rfl) <;> assumption)
  let qPab : pl := ⟨P_ab, hAB_le hPab⟩
  let qPac : pl := ⟨P_ac, hAC_le hPac⟩
  let qPbc : pl := ⟨P_bc, hBC_le hPbc⟩
  have hqABC : ¬ Collinear ℝ ({qA, qB, qC} : Set pl) := by
    intro hcol
    have hAB : A ≠ B := fun h ↦ hABC
      ((collinear_pair ℝ B C).subset (by rintro x (rfl | rfl | rfl) <;> simp [h]))
    have hqAB : qA ≠ qB := fun h ↦ hAB (congrArg Subtype.val h)
    have hqC : qC ∈ line[ℝ, qA, qB] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hqAB
    have hmap : (line[ℝ, qA, qB]).map pl.subtype = line[ℝ, A, B] := by
      rw [AffineSubspace.map_span, Set.image_pair]
      rfl
    have hC_mem : C ∈ line[ℝ, A, B] := hmap ▸ AffineSubspace.mem_map_of_mem pl.subtype hqC
    exact hABC ((collinear_insert_of_mem_affineSpan_pair hC_mem).subset
      (by rintro x (rfl | rfl | rfl) <;> simp))
  obtain ⟨qM, hM1, hM2, hM3⟩ := miquel_planar_subspace pl hqABC
    (mem_line_subtype_of_mem' (a := qA) (b := qB) (x := qPab) hPab)
    (fun h ↦ hPabA (congrArg Subtype.val h))
    (fun h ↦ hPabB (congrArg Subtype.val h))
    (mem_line_subtype_of_mem' (a := qA) (b := qC) (x := qPac) hPac)
    (fun h ↦ hPacA (congrArg Subtype.val h))
    (fun h ↦ hPacC (congrArg Subtype.val h))
    (mem_line_subtype_of_mem' (a := qB) (b := qC) (x := qPbc) hPbc)
    (fun h ↦ hPbcB (congrArg Subtype.val h))
    (fun h ↦ hPbcC (congrArg Subtype.val h))
  refine ⟨(qM : P), ?_, ?_, ?_⟩
  · have h1 := concyclic_subtype_to_ambient hdim hM1
    have heq : (pl.subtype '' ({qA, qPab, qPac, qM} : Set pl) : Set P) =
        {A, P_ab, P_ac, (qM : P)} := by
      simp only [Set.image_insert_eq, Set.image_singleton]; rfl
    exact heq ▸ h1
  · have h2 := concyclic_subtype_to_ambient hdim hM2
    have heq : (pl.subtype '' ({qB, qPab, qPbc, qM} : Set pl) : Set P) =
        {B, P_ab, P_bc, (qM : P)} := by
      simp only [Set.image_insert_eq, Set.image_singleton]; rfl
    exact heq ▸ h2
  · have h3 := concyclic_subtype_to_ambient hdim hM3
    have heq : (pl.subtype '' ({qC, qPac, qPbc, qM} : Set pl) : Set P) =
        {C, P_ac, P_bc, (qM : P)} := by
      simp only [Set.image_insert_eq, Set.image_singleton]; rfl
    exact heq ▸ h3

/-! ### Euclidean Miquel's Cube / 3D Theorem and Uniqueness -/

private lemma mem_line_of_collinear_inversion {r a b ab : P}
    (hcirc : Concyclic ({r, a, b, ab} : Set P))
    (hab : a ≠ b) (hra : a ≠ r) (hrb : b ≠ r) (hrab : ab ≠ r) :
    inversion r 1 ab ∈ line[ℝ, inversion r 1 a, inversion r 1 b] := by
  have hcol : Collinear ℝ (inversion r 1 '' ({r, a, b, ab} \ {r})) :=
    collinear_inversion_sdiff_of_mem hcirc (by simp)
  have ha_mem : inversion r 1 a ∈ inversion r 1 '' ({r, a, b, ab} \ {r}) :=
    ⟨a, ⟨by simp, hra⟩, rfl⟩
  have hb_mem : inversion r 1 b ∈ inversion r 1 '' ({r, a, b, ab} \ {r}) :=
    ⟨b, ⟨by simp, hrb⟩, rfl⟩
  have hab_mem : inversion r 1 ab ∈ inversion r 1 '' ({r, a, b, ab} \ {r}) :=
    ⟨ab, ⟨by simp, hrab⟩, rfl⟩
  have hne' : inversion r 1 a ≠ inversion r 1 b := fun h ↦
    hab (Function.Involutive.injective (inversion_involutive r one_ne_zero) h)
  exact hcol.mem_affineSpan_of_mem_of_ne ha_mem hb_mem hab_mem hne'

private lemma concyclic_inversion_circle {r u v w : P}
    (s : Sphere P) {S : Set P} (hS_s : S ⊆ (s : Set P)) (hcop : Coplanar ℝ S)
    (huS : u ∈ S) (hvS : v ∈ S) (hwS : w ∈ S)
    (hur : u ≠ r) (hvr : v ≠ r) (hwr : w ≠ r)
    (htri : ¬ Collinear ℝ ({inversion r 1 u, inversion r 1 v, inversion r 1 w} : Set P)) :
    Concyclic (inversion r 1 '' S) := by
  by_cases hr_span : r ∉ affineSpan ℝ S
  · exact concyclic_inversion_of_notMem_affineSpan hS_s hcop hr_span
  rw [not_not] at hr_span
  by_cases hrs : r ∉ (s : Set P)
  · exact concyclic_inversion_of_notMem hS_s hcop hrs
  rw [not_not] at hrs
  exfalso
  have hsub4 : ({r, u, v, w} : Set P) ⊆ (s : Set P) := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      [exact hrs; exact hS_s huS; exact hS_s hvS; exact hS_s hwS]
  have hspan_le : affineSpan ℝ ({r, u, v, w} : Set P) ≤ affineSpan ℝ S :=
    affineSpan_le.2 (by
      rintro x (rfl | rfl | rfl | rfl) <;>
        [exact hr_span; exact mem_affineSpan ℝ huS;
         exact mem_affineSpan ℝ hvS; exact mem_affineSpan ℝ hwS])
  have hfdS : FiniteDimensional ℝ (vectorSpan ℝ S) := hcop.finiteDimensional_vectorSpan
  have hle_vec : vectorSpan ℝ ({r, u, v, w} : Set P) ≤ vectorSpan ℝ S := by
    rw [← direction_affineSpan ℝ ({r, u, v, w} : Set P), ← direction_affineSpan ℝ S]
    exact AffineSubspace.direction_le hspan_le
  have hfd4 : FiniteDimensional ℝ (vectorSpan ℝ ({r, u, v, w} : Set P)) :=
    Submodule.finiteDimensional_of_le hle_vec
  have hdim4 : Module.finrank ℝ (vectorSpan ℝ ({r, u, v, w} : Set P)) ≤ 2 :=
    (Submodule.finrank_mono hle_vec).trans (coplanar_iff_finrank_le_two.1 hcop)
  have hcol : Collinear ℝ (inversion r 1 '' ({r, u, v, w} \ {r})) :=
    collinear_inversion_sdiff_of_mem
      ⟨(cospherical_def _).2 ⟨s.center, s.radius, hsub4⟩,
        coplanar_iff_finrank_le_two.2 hdim4⟩ (by simp)
  refine htri (hcol.subset ?_)
  rintro x (rfl | rfl | rfl) <;>
    [exact ⟨u, ⟨by simp, hur⟩, rfl⟩; exact ⟨v, ⟨by simp, hvr⟩, rfl⟩;
      exact ⟨w, ⟨by simp, hwr⟩, rfl⟩]

/-- **Euclidean Miquel's cube / 3D theorem**: given seven points
`r, r_a, r_b, r_c, r_ab, r_ac, r_bc` in a Euclidean affine space in generic position such that
`{r, r_a, r_b, r_ab}`, `{r, r_a, r_c, r_ac}`, and `{r, r_b, r_c, r_bc}` are concyclic, the
three circles through `{r_a, r_ab, r_ac}`, `{r_b, r_ab, r_bc}`, and `{r_c, r_ac, r_bc}` concur
at a common point `r_abc`. -/
theorem miquel_theorem_euclidean
    {r r_a r_b r_c r_ab r_ac r_bc : P}
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (h_bc : Concyclic ({r, r_b, r_c, r_bc} : Set P))
    (h_base : ¬ Concyclic ({r, r_a, r_b, r_c} : Set P))
    (hra : r_a ≠ r) (hrb : r_b ≠ r) (hrc : r_c ≠ r)
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r) (hrbc : r_bc ≠ r)
    (ha₁ : r_ab ≠ r_a) (hb₁ : r_ab ≠ r_b)
    (ha₂ : r_ac ≠ r_a) (hc₁ : r_ac ≠ r_c)
    (hb₂ : r_bc ≠ r_b) (hc₂ : r_bc ≠ r_c)
    (h_triA : ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P))
    (h_triB : ¬ Collinear ℝ ({r_b, r_ab, r_bc} : Set P))
    (h_triC : ¬ Collinear ℝ ({r_c, r_ac, r_bc} : Set P)) :
    ∃ r_abc : P,
      Concyclic ({r_a, r_ab, r_ac, r_abc} : Set P) ∧
      Concyclic ({r_b, r_ab, r_bc, r_abc} : Set P) ∧
      Concyclic ({r_c, r_ac, r_bc, r_abc} : Set P) := by
  have hab : r_a ≠ r_b := by
    rintro rfl
    exact h_base (h_ac.subset (by intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hac : r_a ≠ r_c := by
    rintro rfl
    exact h_base (h_ab.subset (by intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hbc : r_b ≠ r_c := by
    rintro rfl
    exact h_base (h_ab.subset (by intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  let f : P → P := inversion r 1
  have hf_inv : Function.Involutive f := inversion_involutive r one_ne_zero
  let a' := f r_a
  let b' := f r_b
  let c' := f r_c
  let ab' := f r_ab
  let ac' := f r_ac
  let bc' := f r_bc
  have ha'b' : a' ≠ b' := fun h ↦ hab (hf_inv.injective h)
  have hncol' : ¬ Collinear ℝ ({a', b', c'} : Set P) := by
    intro hcol'
    by_cases hr_line : r ∈ line[ℝ, a', b']
    · have ha'_r : a' ≠ r := (inversion_eq_center one_ne_zero).not.2 hra
      have hb'_mem : b' ∈ line[ℝ, r, a'] := by
        have hb' := left_mem_line_of_right_mem hr_line ha'_r.symm
        rwa [affineSpan_pair_comm] at hb'
      have ha_mem : r_a ∈ line[ℝ, r, a'] :=
        (hf_inv r_a) ▸ mapsTo_inversion_affineSubspace_of_mem
          (left_mem_affineSpan_pair ℝ r a') (right_mem_affineSpan_pair ℝ r a')
      have hb_mem : r_b ∈ line[ℝ, r, a'] :=
        (hf_inv r_b) ▸ mapsTo_inversion_affineSubspace_of_mem
          (left_mem_affineSpan_pair ℝ r a') hb'_mem
      have hcol_rab : Collinear ℝ ({r, r_a, r_b} : Set P) :=
        collinear_of_subset_line (left_mem_affineSpan_pair _ _ _) ha_mem hb_mem
      obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.1 h_ab.Cospherical
      exact not_collinear_of_mem_sphere_of_pairwise_ne
        (hs (by simp)) (hs (by simp)) (hs (by simp))
        hra.symm hrb.symm hab hcol_rab
    · have hcirc' : Concyclic (insert r (f '' (line[ℝ, a', b'] : Set P))) :=
        concyclic_insert_inversion_line r a' b' 1 hr_line
      have hsub : ({r, r_a, r_b, r_c} : Set P) ⊆
          insert r (f '' (line[ℝ, a', b'] : Set P)) := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨a', left_mem_affineSpan_pair ℝ a' b', hf_inv x⟩
        · exact Set.mem_insert_of_mem _ ⟨b', right_mem_affineSpan_pair ℝ a' b', hf_inv x⟩
        · exact Set.mem_insert_of_mem _
            ⟨c', hcol'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ha'b', hf_inv x⟩
      exact h_base (hcirc'.subset hsub)
  obtain ⟨M', hMA', hMB', hMC'⟩ := miquel_theorem_planar hncol'
    (mem_line_of_collinear_inversion h_ab hab hra hrb hrab)
    (fun h ↦ ha₁ (hf_inv.injective h)) (fun h ↦ hb₁ (hf_inv.injective h))
    (mem_line_of_collinear_inversion h_ac hac hra hrc hrac)
    (fun h ↦ ha₂ (hf_inv.injective h)) (fun h ↦ hc₁ (hf_inv.injective h))
    (mem_line_of_collinear_inversion h_bc hbc hrb hrc hrbc)
    (fun h ↦ hb₂ (hf_inv.injective h)) (fun h ↦ hc₂ (hf_inv.injective h))
  obtain ⟨sA', _, hsA'_sub⟩ := hMA'.exists_sphere_center_mem ⟨a', by simp⟩
  obtain ⟨sB', _, hsB'_sub⟩ := hMB'.exists_sphere_center_mem ⟨b', by simp⟩
  obtain ⟨sC', _, hsC'_sub⟩ := hMC'.exists_sphere_center_mem ⟨c', by simp⟩
  have htriA' : ¬ Collinear ℝ
      ({inversion r 1 a', inversion r 1 ab', inversion r 1 ac'} : Set P) := by
    have hset : ({inversion r 1 a', inversion r 1 ab',
        inversion r 1 ac'} : Set P) = {r_a, r_ab, r_ac} := by
      simp only [a', ab', ac', f, hf_inv r_a, hf_inv r_ab, hf_inv r_ac]
    rwa [hset]
  have htriB' : ¬ Collinear ℝ
      ({inversion r 1 b', inversion r 1 ab', inversion r 1 bc'} : Set P) := by
    have hset : ({inversion r 1 b', inversion r 1 ab',
        inversion r 1 bc'} : Set P) = {r_b, r_ab, r_bc} := by
      simp only [b', ab', bc', f, hf_inv r_b, hf_inv r_ab, hf_inv r_bc]
    rwa [hset]
  have htriC' : ¬ Collinear ℝ
      ({inversion r 1 c', inversion r 1 ac', inversion r 1 bc'} : Set P) := by
    have hset : ({inversion r 1 c', inversion r 1 ac',
        inversion r 1 bc'} : Set P) = {r_c, r_ac, r_bc} := by
      simp only [c', ac', bc', f, hf_inv r_c, hf_inv r_ac, hf_inv r_bc]
    rwa [hset]
  let r_abc : P := f M'
  have himg_mem : ∀ u v w : P,
      ({u, v, w, r_abc} : Set P) ⊆ f '' ({f u, f v, f w, M'} : Set P) :=
    fun u v w z hz ↦ by
      rcases hz with h | h | h | h
      · exact ⟨f u, Or.inl rfl, h ▸ hf_inv u⟩
      · exact ⟨f v, Or.inr (Or.inl rfl), h ▸ hf_inv v⟩
      · exact ⟨f w, Or.inr (Or.inr (Or.inl rfl)), h ▸ hf_inv w⟩
      · exact ⟨M', Or.inr (Or.inr (Or.inr rfl)), h.symm⟩
  refine ⟨r_abc, ?_, ?_, ?_⟩
  · have hcircA := concyclic_inversion_circle sA' hsA'_sub hMA'.Coplanar
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
      ((inversion_eq_center one_ne_zero).not.2 hra)
      ((inversion_eq_center one_ne_zero).not.2 hrab)
      ((inversion_eq_center one_ne_zero).not.2 hrac) htriA'
    exact hcircA.subset (himg_mem r_a r_ab r_ac)
  · have hcircB := concyclic_inversion_circle sB' hsB'_sub hMB'.Coplanar
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
      ((inversion_eq_center one_ne_zero).not.2 hrb)
      ((inversion_eq_center one_ne_zero).not.2 hrab)
      ((inversion_eq_center one_ne_zero).not.2 hrbc) htriB'
    exact hcircB.subset (himg_mem r_b r_ab r_bc)
  · have hcircC := concyclic_inversion_circle sC' hsC'_sub hMC'.Coplanar
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
      ((inversion_eq_center one_ne_zero).not.2 hrc)
      ((inversion_eq_center one_ne_zero).not.2 hrac)
      ((inversion_eq_center one_ne_zero).not.2 hrbc) htriC'
    exact hcircC.subset (himg_mem r_c r_ac r_bc)

private lemma not_collinear_top_face_of_not_coplanar
    {r r_a r_b r_c r_ab r_ac : P}
    (h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set P))
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r)
    (ha₁ : r_ab ≠ r_a) (ha₂ : r_ac ≠ r_a) :
    ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P) := by
  intro hcol
  apply h3d
  have hra : r_a ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_b} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]
    exact (collinear_pair ℝ r r_b).coplanar_insert r_c)
  obtain ⟨s₁, hs₁⟩ := cospherical_iff_exists_sphere.1 h_ab.Cospherical
  obtain ⟨s₂, hs₂⟩ := cospherical_iff_exists_sphere.1 h_ac.Cospherical
  have hncol1 : ¬ Collinear ℝ ({r, r_a, r_ab} : Set P) :=
    not_collinear_of_mem_sphere_of_pairwise_ne
      (hs₁ (by simp)) (hs₁ (by simp)) (hs₁ (by simp))
      hra.symm hrab.symm ha₁.symm
  have hncol2 : ¬ Collinear ℝ ({r, r_a, r_ac} : Set P) :=
    not_collinear_of_mem_sphere_of_pairwise_ne
      (hs₂ (by simp)) (hs₂ (by simp)) (hs₂ (by simp))
      hra.symm hrac.symm ha₂.symm
  have hline_eq : line[ℝ, r_a, r_ab] = line[ℝ, r_a, r_ac] := by
    have hac_mem : r_ac ∈ line[ℝ, r_a, r_ab] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ha₁.symm
    have hab_mem : r_ab ∈ line[ℝ, r_a, r_ac] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ha₂.symm
    exact le_antisymm
      (affineSpan_le.2 (by
        rintro x (rfl | rfl)
        · exact left_mem_affineSpan_pair _ _ _
        · exact hab_mem))
      (affineSpan_le.2 (by
        rintro x (rfl | rfl)
        · exact left_mem_affineSpan_pair _ _ _
        · exact hac_mem))
  have hspan_insert : ∀ x y : P, affineSpan ℝ ({r, x, y} : Set P) =
      affineSpan ℝ (insert r (line[ℝ, x, y] : Set P)) := fun x y ↦
    le_antisymm (affineSpan_mono ℝ (by
      rintro z (rfl | rfl | rfl)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (left_mem_affineSpan_pair _ _ _)
      · exact Set.mem_insert_of_mem _ (right_mem_affineSpan_pair _ _ _)))
      (affineSpan_le.2 (by
        rintro z (rfl | hz)
        · exact mem_affineSpan ℝ (by simp)
        · exact affineSpan_mono ℝ (by rintro w (rfl | rfl) <;> simp) hz))
  have hpl_eq : affineSpan ℝ ({r, r_a, r_ab} : Set P) = affineSpan ℝ ({r, r_a, r_ac} : Set P) := by
    rw [hspan_insert r_a r_ab, hspan_insert r_a r_ac, hline_eq]
  have hb_mem : r_b ∈ affineSpan ℝ ({r, r_a, r_ab} : Set P) :=
    (concyclic_four_iff r r_a r_ab r_b).1 (h_ab.subset (by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)) |>.2.resolve_left hncol1
  have hc_mem : r_c ∈ affineSpan ℝ ({r, r_a, r_ac} : Set P) :=
    (concyclic_four_iff r r_a r_ac r_c).1 (h_ac.subset (by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)) |>.2.resolve_left hncol2
  rw [← hpl_eq] at hc_mem
  have hsub : ({r, r_a, r_b, r_c} : Set P) ⊆ (affineSpan ℝ ({r, r_a, r_ab} : Set P) : Set P) := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact hb_mem
    · exact hc_mem
  have hle : vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P) ≤
      (affineSpan ℝ ({r, r_a, r_ab} : Set P)).direction := by
    rw [← direction_affineSpan ℝ ({r, r_a, r_b, r_c} : Set P)]
    exact AffineSubspace.direction_le (affineSpan_le.2 hsub)
  have hfd : FiniteDimensional ℝ (affineSpan ℝ ({r, r_a, r_ab} : Set P)).direction := by
    rw [direction_affineSpan]; exact finite_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hfd4 : FiniteDimensional ℝ (vectorSpan ℝ ({r, r_a, r_b, r_c} : Set P)) :=
    Submodule.finiteDimensional_of_le hle
  rw [coplanar_iff_finrank_le_two]
  have hdim_ab : Module.finrank ℝ (affineSpan ℝ ({r, r_a, r_ab} : Set P)).direction ≤ 2 := by
    rw [direction_affineSpan, ← coplanar_iff_finrank_le_two]
    exact (collinear_pair ℝ r_a r_ab).coplanar_insert r
  exact (Submodule.finrank_mono hle).trans hdim_ab

/-- **Euclidean Miquel's cube / 3D theorem (non-coplanar hexahedron form)**: whenever
`r, r_a, r_b, r_c` are non-coplanar and `{r, r_a, r_b, r_ab}`, `{r, r_a, r_c, r_ac}`,
`{r, r_b, r_c, r_bc}` are concyclic with distinct edge endpoints, the three top-face circles
through `{r_a, r_ab, r_ac}`, `{r_b, r_ab, r_bc}`, and `{r_c, r_ac, r_bc}` concur at a common
point `r_abc`. -/
theorem miquel_theorem_euclidean_of_not_coplanar
    {r r_a r_b r_c r_ab r_ac r_bc : P}
    (h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set P))
    (h_ab : Concyclic ({r, r_a, r_b, r_ab} : Set P))
    (h_ac : Concyclic ({r, r_a, r_c, r_ac} : Set P))
    (h_bc : Concyclic ({r, r_b, r_c, r_bc} : Set P))
    (hrab : r_ab ≠ r) (hrac : r_ac ≠ r) (hrbc : r_bc ≠ r)
    (ha₁ : r_ab ≠ r_a) (hb₁ : r_ab ≠ r_b)
    (ha₂ : r_ac ≠ r_a) (hc₁ : r_ac ≠ r_c)
    (hb₂ : r_bc ≠ r_b) (hc₂ : r_bc ≠ r_c) :
    ∃ r_abc : P,
      Concyclic ({r_a, r_ab, r_ac, r_abc} : Set P) ∧
      Concyclic ({r_b, r_ab, r_bc, r_abc} : Set P) ∧
      Concyclic ({r_c, r_ac, r_bc, r_abc} : Set P) := by
  have hra : r_a ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_b} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_b).coplanar_insert r_c)
  have hrb : r_b ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_c ({r, r_a} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_a).coplanar_insert r_c)
  have hrc : r_c ≠ r := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = insert r_b ({r, r_a} : Set P) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
    rw [hset]; exact (collinear_pair ℝ r r_a).coplanar_insert r_b)
  have h_base : ¬ Concyclic ({r, r_a, r_b, r_c} : Set P) := fun h ↦ h3d h.Coplanar
  have h_triA : ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P) :=
    not_collinear_top_face_of_not_coplanar h3d h_ab h_ac hrab hrac ha₁ ha₂
  have h3d_b : ¬ Coplanar ℝ ({r, r_b, r_a, r_c} : Set P) := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = {r, r_b, r_a, r_c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hset ▸ h)
  have h_ab' : Concyclic ({r, r_b, r_a, r_ab} : Set P) := h_ab.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  have h_triB : ¬ Collinear ℝ ({r_b, r_ab, r_bc} : Set P) :=
    not_collinear_top_face_of_not_coplanar h3d_b h_ab' h_bc hrab hrbc hb₁ hb₂
  have h3d_c : ¬ Coplanar ℝ ({r, r_c, r_a, r_b} : Set P) := fun h ↦ h3d (by
    have hset : ({r, r_a, r_b, r_c} : Set P) = {r, r_c, r_a, r_b} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hset ▸ h)
  have h_ac' : Concyclic ({r, r_c, r_a, r_ac} : Set P) := h_ac.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  have h_bc' : Concyclic ({r, r_c, r_b, r_bc} : Set P) := h_bc.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  have h_triC : ¬ Collinear ℝ ({r_c, r_ac, r_bc} : Set P) :=
    not_collinear_top_face_of_not_coplanar h3d_c h_ac' h_bc' hrac hrbc hc₁ hc₂
  exact miquel_theorem_euclidean h_ab h_ac h_bc h_base hra hrb hrc hrab hrac hrbc
    ha₁ hb₁ ha₂ hc₁ hb₂ hc₂ h_triA h_triB h_triC

private lemma circle_eq_of_not_collinear (u v w : P)
    (htri : ¬ Collinear ℝ ({u, v, w} : Set P)) :
    ∃ s : Sphere P, s.center ∈ affineSpan ℝ ({u, v, w} : Set P) ∧
      Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set P)).direction = 2 ∧
      {x : P | Concyclic ({u, v, w, x} : Set P)} =
        ((s : Set P) ∩ (affineSpan ℝ ({u, v, w} : Set P) : Set P)) := by
  have hind : AffineIndependent ℝ ![u, v, w] :=
    affineIndependent_iff_not_collinear_set.2 htri
  let t : Affine.Triangle ℝ P := ⟨![u, v, w], hind⟩
  have hdim : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set P)).direction = 2 := by
    have hrange : Set.range ![u, v, w] = ({u, v, w} : Set P) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [direction_affineSpan, ← hrange]
    exact hind.finrank_vectorSpan (Fintype.card_fin 3)
  have hrange : Set.range t.points = ({u, v, w} : Set P) := by
    ext x
    simp only [t, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hcenter : t.circumsphere.center ∈ affineSpan ℝ ({u, v, w} : Set P) :=
    hrange ▸ t.circumcenter_mem_affineSpan
  refine ⟨t.circumsphere, hcenter, hdim, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · intro hcirc
    have hx_pl : x ∈ affineSpan ℝ ({u, v, w} : Set P) :=
      (concyclic_four_iff u v w x).1 hcirc |>.2.resolve_left htri
    obtain ⟨s', hs'_mem, hs'_sub⟩ := hcirc.exists_sphere_center_mem ⟨u, by simp⟩
    have hpl_eq : affineSpan ℝ ({u, v, w, x} : Set P) = affineSpan ℝ ({u, v, w} : Set P) :=
      le_antisymm (affineSpan_le.2 (by
        rintro y (rfl | rfl | rfl | rfl)
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · exact hx_pl))
        (affineSpan_mono ℝ (by intro y hy; rcases hy with rfl | rfl | rfl <;> simp))
    have hs'_center : s'.center ∈ affineSpan ℝ ({u, v, w} : Set P) := hpl_eq ▸ hs'_mem
    have heq_center : s'.center = t.circumsphere.center := by
      refine t.eq_circumcenter_of_dist_eq (r := s'.radius) (hrange ▸ hs'_center) fun i ↦ ?_
      fin_cases i <;> exact Sphere.mem_coe.1 (hs'_sub (by simp [t]))
    have heq_rad : s'.radius = t.circumsphere.radius := by
      have ht0 : dist u t.circumsphere.center = t.circumsphere.radius :=
        Sphere.mem_coe.1 (t.mem_circumsphere 0)
      rw [← Sphere.mem_coe.1 (hs'_sub (Set.mem_insert u _)), heq_center, ht0]
    have hs_eq : s' = t.circumsphere := Sphere.ext heq_center heq_rad
    exact ⟨hs_eq ▸ hs'_sub (by simp), hx_pl⟩
  · rintro ⟨hxs, hxpl⟩
    have hsub : ({u, v, w, x} : Set P) ⊆ (t.circumsphere : Set P) := by
      rintro y (rfl | rfl | rfl | rfl)
      · exact t.mem_circumsphere 0
      · exact t.mem_circumsphere 1
      · exact t.mem_circumsphere 2
      · exact hxs
    have hsub_pl : ({u, v, w, x} : Set P) ⊆ (affineSpan ℝ ({u, v, w} : Set P) : Set P) := by
      rintro y (rfl | rfl | rfl | rfl)
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact hxpl
    have hfd : FiniteDimensional ℝ (affineSpan ℝ ({u, v, w} : Set P)).direction := by
      rw [direction_affineSpan]
      exact finite_vectorSpan_of_finite ℝ (Set.toFinite _)
    exact concyclic_of_subset_sphere_of_le hsub hsub_pl (le_of_eq hdim)

/-- **Uniqueness of the Miquel point**: whenever the three circles through `{r_a, r_ab, r_ac}`,
`{r_b, r_ab, r_bc}`, and `{r_c, r_ac, r_bc}` are pairwise distinct, they have at most one common
point. -/
theorem miquel_point_unique
    {r_a r_b r_c r_ab r_ac r_bc p q : P}
    (h_triA : ¬ Collinear ℝ ({r_a, r_ab, r_ac} : Set P))
    (h_triB : ¬ Collinear ℝ ({r_b, r_ab, r_bc} : Set P))
    (h_triC : ¬ Collinear ℝ ({r_c, r_ac, r_bc} : Set P))
    (hdiffAB : {x : P | Concyclic ({r_a, r_ab, r_ac, x} : Set P)} ≠
      {x : P | Concyclic ({r_b, r_ab, r_bc, x} : Set P)})
    (hdiffAC : {x : P | Concyclic ({r_a, r_ab, r_ac, x} : Set P)} ≠
      {x : P | Concyclic ({r_c, r_ac, r_bc, x} : Set P)})
    (hdiffBC : {x : P | Concyclic ({r_b, r_ab, r_bc, x} : Set P)} ≠
      {x : P | Concyclic ({r_c, r_ac, r_bc, x} : Set P)})
    (hpA : Concyclic ({r_a, r_ab, r_ac, p} : Set P))
    (hpB : Concyclic ({r_b, r_ab, r_bc, p} : Set P))
    (hpC : Concyclic ({r_c, r_ac, r_bc, p} : Set P))
    (hqA : Concyclic ({r_a, r_ab, r_ac, q} : Set P))
    (hqB : Concyclic ({r_b, r_ab, r_bc, q} : Set P))
    (hqC : Concyclic ({r_c, r_ac, r_bc, q} : Set P)) :
    p = q := by
  have h12 : r_ab ≠ r_ac := fun h ↦ h_triA ((collinear_pair ℝ r_a r_ab).subset
    (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  have h13 : r_ab ≠ r_bc := fun h ↦ h_triB ((collinear_pair ℝ r_b r_ab).subset
    (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  have h23 : r_ac ≠ r_bc := fun h ↦ h_triC ((collinear_pair ℝ r_c r_ac).subset
    (by rintro x (rfl | rfl | rfl) <;> simp [h]))
  by_contra hpq
  obtain ⟨sA, hsA_c, hdA, heqA⟩ := circle_eq_of_not_collinear r_a r_ab r_ac h_triA
  obtain ⟨sB, hsB_c, hdB, heqB⟩ := circle_eq_of_not_collinear r_b r_ab r_bc h_triB
  obtain ⟨sC, hsC_c, hdC, heqC⟩ := circle_eq_of_not_collinear r_c r_ac r_bc h_triC
  have hfdA : FiniteDimensional ℝ (affineSpan ℝ ({r_a, r_ab, r_ac} : Set P)).direction := by
    rw [direction_affineSpan]; exact finite_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hfdB : FiniteDimensional ℝ (affineSpan ℝ ({r_b, r_ab, r_bc} : Set P)).direction := by
    rw [direction_affineSpan]; exact finite_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hfdC : FiniteDimensional ℝ (affineSpan ℝ ({r_c, r_ac, r_bc} : Set P)).direction := by
    rw [direction_affineSpan]; exact finite_vectorSpan_of_finite ℝ (Set.toFinite _)
  have hmem_of : ∀ {u v w : P} {s : Sphere P},
      {x : P | Concyclic ({u, v, w, x} : Set P)} =
        ((s : Set P) ∩ (affineSpan ℝ ({u, v, w} : Set P) : Set P)) →
      ∀ x, Concyclic ({u, v, w, x} : Set P) →
        x ∈ s ∧ x ∈ affineSpan ℝ ({u, v, w} : Set P) := by
    intro u v w s heq x hx
    have hmem : x ∈ {y : P | Concyclic ({u, v, w, y} : Set P)} := hx
    rw [heq] at hmem
    exact hmem
  have hpA' := hmem_of heqA p hpA
  have hqA' := hmem_of heqA q hqA
  have hpB' := hmem_of heqB p hpB
  have hqB' := hmem_of heqB q hqB
  have hpC' := hmem_of heqC p hpC
  have hqC' := hmem_of heqC q hqC
  have hrab_A := hmem_of heqA r_ab (concyclic_triple h_triA |>.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hrac_A := hmem_of heqA r_ac (concyclic_triple h_triA |>.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hrab_B := hmem_of heqB r_ab (concyclic_triple h_triB |>.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hrbc_B := hmem_of heqB r_bc (concyclic_triple h_triB |>.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hrac_C := hmem_of heqC r_ac (concyclic_triple h_triC |>.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hrbc_C := hmem_of heqC r_bc (concyclic_triple h_triC |>.subset (by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
  have hrab_pq : r_ab = p ∨ r_ab = q := by
    rcases eq_or_eq_of_mem_circle_inter hsA_c hsB_c hdA hdB (heqA ▸ heqB ▸ hdiffAB)
      hrab_A.1 hrab_A.2 hrab_B.1 hrab_B.2 hpA'.1 hpA'.2 hpB'.1 hpB'.2
      hqA'.1 hqA'.2 hqB'.1 hqB'.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hpq
  have hrac_pq : r_ac = p ∨ r_ac = q := by
    rcases eq_or_eq_of_mem_circle_inter hsA_c hsC_c hdA hdC (heqA ▸ heqC ▸ hdiffAC)
      hrac_A.1 hrac_A.2 hrac_C.1 hrac_C.2 hpA'.1 hpA'.2 hpC'.1 hpC'.2
      hqA'.1 hqA'.2 hqC'.1 hqC'.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hpq
  have hrbc_pq : r_bc = p ∨ r_bc = q := by
    rcases eq_or_eq_of_mem_circle_inter hsB_c hsC_c hdB hdC (heqB ▸ heqC ▸ hdiffBC)
      hrbc_B.1 hrbc_B.2 hrbc_C.1 hrbc_C.2 hpB'.1 hpB'.2 hpC'.1 hpC'.2
      hqB'.1 hqB'.2 hqC'.1 hqC'.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hpq
  rcases hrab_pq with hab_eq | hab_eq <;> rcases hrac_pq with hac_eq | hac_eq <;>
      rcases hrbc_pq with hbc_eq | hbc_eq
  · exact h12 (hab_eq.trans hac_eq.symm)
  · exact h12 (hab_eq.trans hac_eq.symm)
  · exact h13 (hab_eq.trans hbc_eq.symm)
  · exact h23 (hac_eq.trans hbc_eq.symm)
  · exact h23 (hac_eq.trans hbc_eq.symm)
  · exact h13 (hab_eq.trans hbc_eq.symm)
  · exact h12 (hab_eq.trans hac_eq.symm)
  · exact h12 (hab_eq.trans hac_eq.symm)

/-! ### Non-Coplanar Counterexamples and Non-Vacuity Witnesses -/

/-- The four points `(1, 0, 0)`, `(0, 1, 0)`, `(-1, 0, 0)`, `(0, 0, 1)` on the unit sphere in
`EuclideanSpace ℝ (Fin 3)` are not coplanar. -/
theorem not_coplanar_unitSphere_fin3 :
    ¬ Coplanar ℝ
      ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[-1, 0, 0], !₂[0, 0, 1]} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcop
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]
  let p₃ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  change Coplanar ℝ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))) at hcop
  have hle : Module.finrank ℝ
      (vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 :=
    coplanar_iff_finrank_le_two.1 hcop
  have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
      vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq, Submodule.span_le]
    rintro v ⟨i, rfl⟩
    rw [OrthonormalBasis.coe_toBasis]
    have h02 : p₀ -ᵥ p₂ ∈ vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have h12 : p₁ -ᵥ p₂ ∈ vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have h32 : p₃ -ᵥ p₂ ∈ vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    fin_cases i
    · have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 0 : EuclideanSpace ℝ (Fin 3)) =
          (1 / 2 : ℝ) • (p₀ -ᵥ p₂) := by
        ext j; fin_cases j <;> simp [p₀, p₂]; norm_num
      dsimp
      rw [heq]
      exact Submodule.smul_mem _ _ h02
    · have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 1 : EuclideanSpace ℝ (Fin 3)) =
          (p₁ -ᵥ p₂) - (1 / 2 : ℝ) • (p₀ -ᵥ p₂) := by
        ext j; fin_cases j <;> simp [p₀, p₁, p₂]; norm_num
      dsimp
      rw [heq]
      exact Submodule.sub_mem _ h12 (Submodule.smul_mem _ _ h02)
    · have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 2 : EuclideanSpace ℝ (Fin 3)) =
          (p₃ -ᵥ p₂) - (1 / 2 : ℝ) • (p₀ -ᵥ p₂) := by
        ext j; fin_cases j <;> simp [p₀, p₂, p₃]; norm_num
      dsimp
      rw [heq]
      exact Submodule.sub_mem _ h32 (Submodule.smul_mem _ _ h02)
  have hfin3 : 3 ≤ Module.finrank ℝ
      (vectorSpan ℝ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3)))) := by
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, finrank_euclideanSpace_fin] at h1
    exact h1
  omega

/-- Four points on the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` that are not
coplanar and hence not concyclic. -/
theorem not_concyclic_unitSphere_fin3 :
    ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[-1, 0, 0], !₂[0, 0, 1]} :
        Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
    ¬ Concyclic
      ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[-1, 0, 0], !₂[0, 0, 1]} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨?_, fun h ↦ not_coplanar_unitSphere_fin3 h.Coplanar⟩
  rintro x (rfl | rfl | rfl | rfl) <;>
  · rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]

/-- Non-vacuity witness for Planar Miquel's Theorem in `EuclideanSpace ℝ (Fin 2)`. -/
theorem miquel_planar_witness_fin2 :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[6, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 6]
    let P_ab : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let P_ac : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let P_bc : EuclideanSpace ℝ (Fin 2) := !₂[3, 3]
    let M : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
    ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    P_ab ∈ line[ℝ, A, B] ∧ P_ab ≠ A ∧ P_ab ≠ B ∧
    P_ac ∈ line[ℝ, A, C] ∧ P_ac ≠ A ∧ P_ac ≠ C ∧
    P_bc ∈ line[ℝ, B, C] ∧ P_bc ≠ B ∧ P_bc ≠ C ∧
    Concyclic ({A, P_ab, P_ac, M} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Concyclic ({B, P_ab, P_bc, M} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Concyclic ({C, P_ac, P_bc, M} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro A B C P_ab P_ac P_bc M
  have hPab : P_ab ∈ line[ℝ, A, B] := by
    rw [mem_line_iff_exists_lineMap]
    refine ⟨1 / 3, ?_⟩
    ext i; fin_cases i <;> simp [A, B, P_ab, AffineMap.lineMap_apply]; norm_num
  have hPac : P_ac ∈ line[ℝ, A, C] := by
    rw [mem_line_iff_exists_lineMap]
    refine ⟨1 / 3, ?_⟩
    ext i; fin_cases i <;> simp [A, C, P_ac, AffineMap.lineMap_apply]; norm_num
  have hPbc : P_bc ∈ line[ℝ, B, C] := by
    rw [mem_line_iff_exists_lineMap]
    refine ⟨1 / 2, ?_⟩
    ext i; fin_cases i <;> simp [B, C, P_bc, AffineMap.lineMap_apply] <;> norm_num
  have hABC : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    have hAB : A ≠ B := by
      intro h
      have h0 : (A 0 : ℝ) = B 0 := congrArg (fun v ↦ v 0) h
      simp [A, B] at h0
    have hC_mem : C ∈ line[ℝ, A, B] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB
    rcases mem_line_iff_exists_lineMap.1 hC_mem with ⟨t, ht⟩
    have h1 := congrArg (fun v ↦ v 1) ht
    simp [A, B, C, AffineMap.lineMap_apply] at h1
  have hne : P_ab ≠ A ∧ P_ab ≠ B ∧ P_ac ≠ A ∧ P_ac ≠ C ∧ P_bc ≠ B ∧ P_bc ≠ C := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have h0 := congrArg (fun v ↦ v 0) h; simp [P_ab, A] at h0
    · have h0 := congrArg (fun v ↦ v 0) h; simp [P_ab, B] at h0
    · have h1 := congrArg (fun v ↦ v 1) h; simp [P_ac, A] at h1
    · have h1 := congrArg (fun v ↦ v 1) h; simp [P_ac, C] at h1
    · have h0 := congrArg (fun v ↦ v 0) h; simp [P_bc, B] at h0
    · have h0 := congrArg (fun v ↦ v 0) h; simp [P_bc, C] at h0
  refine ⟨hABC, hPab, hne.1, hne.2.1, hPac, hne.2.2.1, hne.2.2.2.1,
    hPbc, hne.2.2.2.2.1, hne.2.2.2.2.2, ?_, ?_, ?_⟩
  · refine concyclic_of_subset_sphere_of_le (c := !₂[1, 1]) (R := √2)
      ?_ (Set.subset_univ _) (by rw [direction_top, finrank_top, finrank_euclideanSpace_fin])
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [A, P_ab, P_ac, M, Fin.sum_univ_two]
      norm_num
  · refine concyclic_of_subset_sphere_of_le (c := !₂[4, 1]) (R := √5)
      ?_ (Set.subset_univ _) (by rw [direction_top, finrank_top, finrank_euclideanSpace_fin])
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [B, P_ab, P_bc, M, Fin.sum_univ_two]
      norm_num
  · refine concyclic_of_subset_sphere_of_le (c := !₂[1, 4]) (R := √5)
      ?_ (Set.subset_univ _) (by rw [direction_top, finrank_top, finrank_euclideanSpace_fin])
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [C, P_ac, P_bc, M, Fin.sum_univ_two]
      norm_num

private lemma concyclic_of_affine_quad_sphere
    (p₀ p₁ p₂ p₃ c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (haff : p₃ = ((p₁ -ᵥ p₀) + (p₂ -ᵥ p₀)) +ᵥ p₀)
    (hs : ∀ x ∈ ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))), x ∈ Metric.sphere c R) :
    Concyclic ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))) := by
  let pl : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    affineSpan ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 3)))
  have hp₀ : p₀ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₁ : p₁ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₂ : p₂ ∈ pl := mem_affineSpan ℝ (by simp)
  have hp₃ : p₃ ∈ pl := haff ▸ AffineSubspace.vadd_mem_of_mem_direction
    (pl.direction.add_mem (vsub_mem_direction hp₁ hp₀) (vsub_mem_direction hp₂ hp₀)) hp₀
  have hsub_pl : ({p₀, p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (pl : Set _) := by
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have hdim : Module.finrank ℝ pl.direction ≤ 2 := by
    rw [direction_affineSpan, ← coplanar_iff_finrank_le_two]
    exact (collinear_pair ℝ p₁ p₂).coplanar_insert p₀
  exact concyclic_of_subset_sphere_of_le hs hsub_pl hdim

/-- Non-vacuity witness for Euclidean Miquel's Cube Theorem in `EuclideanSpace ℝ (Fin 3)` on the
unit cube vertices. -/
theorem miquel_euclidean_cube_witness_fin3 :
    let r : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let r_a : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let r_b : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let r_c : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let r_ab : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    let r_ac : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
    let r_bc : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 1]
    let r_abc : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
    ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r, r_a, r_b, r_ab} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r, r_a, r_c, r_ac} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r, r_b, r_c, r_bc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r_a, r_ab, r_ac, r_abc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r_b, r_ab, r_bc, r_abc} : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Concyclic ({r_c, r_ac, r_bc, r_abc} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro r r_a r_b r_c r_ab r_ac r_bc r_abc
  have h3d : ¬ Coplanar ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro hcop
    have hle : Module.finrank ℝ
        (vectorSpan ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 :=
      coplanar_iff_finrank_le_two.1 hcop
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
        vectorSpan ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq, Submodule.span_le]
      rintro v ⟨i, rfl⟩
      rw [OrthonormalBasis.coe_toBasis]
      have h02 : r_a -ᵥ r ∈ vectorSpan ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) :=
        vsub_mem_vectorSpan ℝ (by simp) (by simp)
      have h12 : r_b -ᵥ r ∈ vectorSpan ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) :=
        vsub_mem_vectorSpan ℝ (by simp) (by simp)
      have h32 : r_c -ᵥ r ∈ vectorSpan ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3))) :=
        vsub_mem_vectorSpan ℝ (by simp) (by simp)
      fin_cases i
      · have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 0 : EuclideanSpace ℝ (Fin 3)) =
            r_a -ᵥ r := by
          ext j; fin_cases j <;> simp [r, r_a]
        dsimp; rw [heq]; exact h02
      · have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 1 : EuclideanSpace ℝ (Fin 3)) =
            r_b -ᵥ r := by
          ext j; fin_cases j <;> simp [r, r_b]
        dsimp; rw [heq]; exact h12
      · have heq : (EuclideanSpace.basisFun (Fin 3) ℝ 2 : EuclideanSpace ℝ (Fin 3)) =
            r_c -ᵥ r := by
          ext j; fin_cases j <;> simp [r, r_c]
        dsimp; rw [heq]; exact h32
    have hfin3 : 3 ≤ Module.finrank ℝ
        (vectorSpan ℝ ({r, r_a, r_b, r_c} : Set (EuclideanSpace ℝ (Fin 3)))) := by
      have h1 := Submodule.finrank_mono htop
      rw [finrank_top, finrank_euclideanSpace_fin] at h1
      exact h1
    omega
  refine ⟨h3d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine concyclic_of_affine_quad_sphere r r_a r_b r_ab !₂[1 / 2, 1 / 2, 0] (√(1 / 2))
      (by ext j; fin_cases j <;> simp [r, r_a, r_b, r_ab]) ?_
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r, r_a, r_b, r_ab, Fin.sum_univ_three]; norm_num
  · refine concyclic_of_affine_quad_sphere r r_a r_c r_ac !₂[1 / 2, 0, 1 / 2] (√(1 / 2))
      (by ext j; fin_cases j <;> simp [r, r_a, r_c, r_ac]) ?_
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r, r_a, r_c, r_ac, Fin.sum_univ_three]; norm_num
  · refine concyclic_of_affine_quad_sphere r r_b r_c r_bc !₂[0, 1 / 2, 1 / 2] (√(1 / 2))
      (by ext j; fin_cases j <;> simp [r, r_b, r_c, r_bc]) ?_
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r, r_b, r_c, r_bc, Fin.sum_univ_three]; norm_num
  · refine concyclic_of_affine_quad_sphere r_a r_ab r_ac r_abc !₂[1, 1 / 2, 1 / 2] (√(1 / 2))
      (by ext j; fin_cases j <;> simp [r_a, r_ab, r_ac, r_abc]) ?_
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r_a, r_ab, r_ac, r_abc, Fin.sum_univ_three]; norm_num
  · refine concyclic_of_affine_quad_sphere r_b r_ab r_bc r_abc !₂[1 / 2, 1, 1 / 2] (√(1 / 2))
      (by ext j; fin_cases j <;> simp [r_b, r_ab, r_bc, r_abc]) ?_
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r_b, r_ab, r_bc, r_abc, Fin.sum_univ_three]; norm_num
  · refine concyclic_of_affine_quad_sphere r_c r_ac r_bc r_abc !₂[1 / 2, 1 / 2, 1] (√(1 / 2))
      (by ext j; fin_cases j <;> simp [r_c, r_ac, r_bc, r_abc]) ?_
    rintro x (rfl | rfl | rfl | rfl) <;>
    · rw [Metric.mem_sphere, dist_eq_norm_vsub, EuclideanSpace.norm_eq]
      simp [r_c, r_ac, r_bc, r_abc, Fin.sum_univ_three]; norm_num

end EuclideanGeometry
