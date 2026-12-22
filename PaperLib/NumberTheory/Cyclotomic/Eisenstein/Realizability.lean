module

public import PaperLib.NumberTheory.Cyclotomic.Eisenstein.Basic
public import PaperLib.NumberTheory.Real.Besicovitch

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Equable Eisenstein Lattice Polygons and the Aebi–Cairns Triangle Realizability Theorem

This module proves two fundamental geometric-arithmetic theorems relating planar Euclidean
polygons and triangles to the hexagonal lattice $\mathbb{Z}[\omega] \subset \mathbb{C}$:

1. **Equable Eisenstein lattice polygons** (`PaperLib.Polygon.IsEisensteinLatticePolygon`,
   `PaperLib.Polygon.exists_nat_edgeLength_eq_mul_sqrt_three_of_equable`):
   for every simple polygon in $\mathbb{R}^2$ whose vertices lie in the Eisenstein lattice
   $\mathbb{Z}[\omega]$ and whose perimeter equals its Jordan enclosed Lebesgue area, every edge
   length is a positive integer multiple of $\sqrt{3}$. The proof combines the
   $\frac{\sqrt{3}}{4}\mathbb{Z}$ signed-area quantization from
   `PaperLib.NumberTheory.Cyclotomic.Eisenstein.Basic` with Besicovitch's $\mathbb{Q}$-linear
   independence theorem for square roots of square-free integers
   (`Real.linearIndependent_sqrt_of_squarefree`).
2. **Aebi–Cairns triangle realizability theorem**
   (`PaperLib.Affine.Triangle.IsEisensteinRealizable`,
   `PaperLib.Affine.Triangle.isEisensteinRealizable_iff`):
   a nondegenerate Euclidean triangle $t$ in $\mathbb{R}^2$ can be isometrically embedded with all
   three vertices in $\mathbb{Z}[\omega] \subset \mathbb{C}$ if and only if:
   - $\mathrm{Area}(t) = \frac{n\sqrt{3}}{4}$ for some integer $n > 0$;
   - every squared side length $d_{ij}^2$ is an integer;
   - some side has length $r\sqrt{s}$ with integers $r, s > 0$ such that no prime
     $p \equiv 2 \pmod{3}$ divides $s$.
   We also prove equivalence with bare metric isometry
   (`PaperLib.Affine.Triangle.isEisensteinRealizable_iff_exists_isometry`) and exhibit concrete
   positive and negative witnesses on the equilateral unit Eisenstein triangle $(0, 1, 1 + \omega)$
   and the $(3, 4, 5)$ right triangle.

## Main declarations

- `PaperLib.Polygon.IsEisensteinLatticePolygon`, `PaperLib.Polygon.isEisensteinLatticePolygon_def`,
  `PaperLib.Polygon.isEisensteinLatticePolygon_iff`,
  `PaperLib.Polygon.exists_nat_edgeLength_eq_mul_sqrt_three_of_equable`: Eisenstein lattice
  polygons and the $\mathbb{N}\sqrt{3}$ edge-length theorem for equable simple lattice polygons.
- `PaperLib.Affine.Triangle.IsEisensteinRealizable`,
  `PaperLib.Affine.Triangle.isEisensteinRealizable_def`,
  `PaperLib.Affine.Triangle.isEisensteinRealizable_iff_exists`,
  `PaperLib.Affine.Triangle.isEisensteinRealizable_iff_exists_isometry`,
  `PaperLib.Affine.Triangle.isEisensteinRealizable_iff`: the Aebi–Cairns realizability criterion
  for Euclidean triangles in $\mathbb{Z}[\omega]$.
- `PaperLib.Affine.Triangle.eisensteinUnitTriangle`,
  `PaperLib.Affine.Triangle.isEisensteinRealizable_eisensteinUnitTriangle`,
  `PaperLib.Affine.Triangle.exists_isEisensteinRealizable_triangle`,
  `PaperLib.Affine.Triangle.threeFourFiveTriangle`,
  `PaperLib.Affine.Triangle.not_isEisensteinRealizable_threeFourFiveTriangle`,
  `PaperLib.Affine.Triangle.exists_not_isEisensteinRealizable_triangle`: concrete positive and
  negative triangle witnesses.

## References

* Christian Aebi, Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice*,
  arXiv:2401.08827 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped EuclideanGeometry

/-! ### Equable Eisenstein lattice polygons -/

section
open Polygon

namespace PaperLib.Polygon

/-- A planar polygon in `EuclideanSpace ℝ (Fin 2)` is an **Eisenstein lattice polygon** if every
vertex maps under `EuclideanGeometry.planeToComplexL2` into $\mathbb{Z}[\omega] \subset \mathbb{C}$.
-/
def IsEisensteinLatticePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  ∀ i : Fin n,
    EuclideanGeometry.planeToComplexL2 (poly i) ∈ Set.range PaperLib.EisensteinInt.toComplex

/-- Definitional unfolding of `PaperLib.Polygon.IsEisensteinLatticePolygon`. -/
theorem isEisensteinLatticePolygon_def {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEisensteinLatticePolygon poly ↔
      ∀ i : Fin n,
        EuclideanGeometry.planeToComplexL2 (poly i) ∈
          Set.range PaperLib.EisensteinInt.toComplex := by
  rfl

/-- Characterization of `PaperLib.Polygon.IsEisensteinLatticePolygon`. -/
@[grind =]
theorem isEisensteinLatticePolygon_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsEisensteinLatticePolygon poly ↔
      ∀ i : Fin n,
        EuclideanGeometry.planeToComplexL2 (poly i) ∈
          Set.range PaperLib.EisensteinInt.toComplex := by
  rfl

/-- Cyclic relabelling preserves Eisenstein lattice vertex membership. -/
theorem isEisensteinLatticePolygon_rotate_iff {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEisensteinLatticePolygon poly.rotate ↔ IsEisensteinLatticePolygon poly := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ by simpa only [rotate_apply] using h (finRotate n i)⟩
  simpa only [rotate_apply, Equiv.apply_symm_apply] using h ((finRotate n).symm i)

/-- Orientation reversal preserves Eisenstein lattice vertex membership. -/
theorem isEisensteinLatticePolygon_reverse_iff {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEisensteinLatticePolygon poly.reverse ↔ IsEisensteinLatticePolygon poly := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ by simpa only [reverse_apply] using h (-i)⟩
  simpa only [reverse_apply, neg_neg] using h (-i)

/-- Every edge of an Eisenstein lattice polygon has integer squared Euclidean length. -/
theorem IsEisensteinLatticePolygon.exists_nat_edgeLength_sq {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hlat : IsEisensteinLatticePolygon poly)
    (i : Fin n) : ∃ c : ℕ, poly.edgeLength i ^ 2 = c := by
  obtain ⟨z₁, hz₁⟩ := hlat i
  obtain ⟨z₂, hz₂⟩ := hlat (finRotate n i)
  let d : ℤ := EisensteinInt.eisensteinNorm (z₁ - z₂)
  refine ⟨d.natAbs, ?_⟩
  have hd_nn : 0 ≤ d := EisensteinInt.eisensteinNorm_nonneg _
  rw [edgeLength_def, ← EuclideanGeometry.planeToComplexL2.dist_map, ← hz₁, ← hz₂,
    PaperLib.EisensteinInt.dist_sq_toComplex, ← Int.cast_natCast d.natAbs,
    Int.natAbs_of_nonneg hd_nn]

/-- Every Eisenstein lattice polygon has oriented signed area in $\frac{\sqrt{3}}{4}\mathbb{Z}$.
-/
theorem IsEisensteinLatticePolygon.exists_int_signedArea {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hlat : IsEisensteinLatticePolygon poly) :
    ∃ k : ℤ,
      poly.signedArea EuclideanGeometry.stdPlaneOrientation = (k : ℝ) * Real.sqrt 3 / 4 := by
  have hmem : ∀ i : Fin n,
      (poly.map EuclideanGeometry.planeToComplexL2) i ∈
        Set.range PaperLib.EisensteinInt.toComplex :=
    fun i ↦ by simpa only [Polygon.map_apply] using hlat i
  obtain ⟨k, hk⟩ :=
    PaperLib.EisensteinInt.signedArea_map_planeToComplexL2_symm_of_mem_range_toComplex hmem
  refine ⟨k, ?_⟩
  have hmap : (poly.map EuclideanGeometry.planeToComplexL2).map
      EuclideanGeometry.planeToComplexL2.symm = poly := by
    ext i
    simp [Polygon.map_apply]
  rwa [hmap] at hk

/-- **Equable Eisenstein lattice polygon theorem**: if `poly` is a simple Eisenstein lattice
polygon whose perimeter equals its Jordan enclosed Lebesgue area, then every edge length is a
positive integer multiple of $\sqrt{3}$. -/
theorem exists_nat_edgeLength_eq_mul_sqrt_three_of_equable {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hlat : IsEisensteinLatticePolygon poly)
    (heq : poly.perimeter = MeasureTheory.volume.real poly.enclosedRegion) :
    ∀ i : Fin n, ∃ m : ℕ, 0 < m ∧ poly.edgeLength i = (m : ℝ) * Real.sqrt 3 := by
  intro i
  cases n with
  | zero => exact i.elim0
  | succ d =>
    classical
    obtain ⟨k, hk⟩ := IsEisensteinLatticePolygon.exists_int_signedArea hlat
    choose z hz using hlat
    let c : Fin (d + 1) → ℕ :=
      fun j ↦ (EisensteinInt.eisensteinNorm (z j - z (finRotate (d + 1) j))).natAbs
    have hc_pos : ∀ j : Fin (d + 1), 0 < c j := by
      intro j
      have hne_v : poly j ≠ poly (finRotate (d + 1) j) := hS.hasNondegenerateEdges j
      have hne_z : z j - z (finRotate (d + 1) j) ≠ 0 := by
        intro h0
        apply hne_v
        apply EuclideanGeometry.planeToComplexL2.injective
        rw [← hz j, ← hz (finRotate (d + 1) j), sub_eq_zero.mp h0]
      have hnorm_pos : 0 < EisensteinInt.eisensteinNorm (z j - z (finRotate (d + 1) j)) :=
        lt_of_le_of_ne (EisensteinInt.eisensteinNorm_nonneg _)
          (Ne.symm ((EisensteinInt.eisensteinNorm_eq_zero_iff _).not.mpr hne_z))
      dsimp [c]
      omega
    have hedge_sq : ∀ j : Fin (d + 1), poly.edgeLength j ^ 2 = (c j : ℝ) := by
      intro j
      have hnn : 0 ≤ EisensteinInt.eisensteinNorm (z j - z (finRotate (d + 1) j)) :=
        EisensteinInt.eisensteinNorm_nonneg _
      rw [edgeLength_def, ← EuclideanGeometry.planeToComplexL2.dist_map, ← hz j,
        ← hz (finRotate (d + 1) j), PaperLib.EisensteinInt.dist_sq_toComplex]
      dsimp [c]
      rw [← Int.cast_natCast (EisensteinInt.eisensteinNorm _).natAbs, Int.natAbs_of_nonneg hnn]
    let a : Fin (d + 1) → ℕ := fun j ↦ PaperLib.Nat.sqfreeCore (c j)
    let r : Fin (d + 1) → ℕ := fun j ↦ PaperLib.Nat.sqfreeRoot (c j)
    have hedge_eq : ∀ j : Fin (d + 1), poly.edgeLength j = (r j : ℝ) * Real.sqrt (a j : ℝ) := by
      intro j
      have hsqrt : poly.edgeLength j = Real.sqrt (c j : ℝ) := by
        rw [← hedge_sq j, Real.sqrt_sq (poly.edgeLength_nonneg j)]
      rw [hsqrt, PaperLib.Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore]
    have hvol : MeasureTheory.volume.real poly.enclosedRegion =
        (k.natAbs : ℝ) / 4 * Real.sqrt 3 := by
      rw [hS.measureReal_enclosedRegion_eq_abs_signedArea, hk, abs_div, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg 3), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      ring
    let S : Finset ℕ := (Finset.univ.image a) ∪ {3}
    have hsq : ∀ x : S, Squarefree x.val := by
      rintro ⟨x, hx⟩
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx
      rcases hx with ⟨j, rfl⟩ | rfl
      · exact PaperLib.Nat.squarefree_sqfreeCore (c j)
      · exact Nat.prime_three.squarefree
    have hli : LinearIndependent ℚ (fun x : S ↦ Real.sqrt (x.val : ℝ)) :=
      Real.linearIndependent_sqrt_of_squarefree Subtype.val_injective hsq
    let g : S → ℚ := fun x ↦
      (∑ j ∈ Finset.univ.filter (fun j ↦ a j = x.val), (r j : ℚ)) -
        if x.val = 3 then (k.natAbs : ℚ) / 4 else 0
    have hsum1 :
        ∑ x : S, (∑ j ∈ Finset.univ.filter (fun j ↦ a j =
            x.val), (r j : ℝ)) * Real.sqrt (x.val : ℝ) =
          poly.perimeter := by
      have hcoe :
          ∑ x : S,
              (∑ j ∈ Finset.univ.filter (fun j ↦ a j = x.val), (r j : ℝ)) * Real.sqrt (x.val : ℝ) =
            ∑ x ∈ S,
              ∑ j ∈ Finset.univ.filter (fun j ↦ a j = x), (r j : ℝ) * Real.sqrt (a j : ℝ) := by
        rw [Finset.sum_coe_sort S (fun x ↦
          (∑ j ∈ Finset.univ.filter (fun j ↦ a j = x), (r j : ℝ)) * Real.sqrt (x : ℝ))]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [hcoe, Finset.sum_fiberwise_of_maps_to
        (fun j _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j)))
        (fun j ↦ (r j : ℝ) * Real.sqrt (a j : ℝ)), perimeter_def]
      exact Finset.sum_congr rfl fun j _ ↦ (hedge_eq j).symm
    have h3_mem : (3 : ℕ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 3)
    have hsum2 :
        ∑ x : S, (if x.val = 3 then (k.natAbs : ℝ) / 4 else 0) * Real.sqrt (x.val : ℝ) =
          MeasureTheory.volume.real poly.enclosedRegion := by
      have hite :
          ∑ x : S, (if x.val = 3 then (k.natAbs : ℝ) / 4 else 0) * Real.sqrt (x.val : ℝ) =
            ∑ x : S, if x = ⟨3, h3_mem⟩ then ((k.natAbs : ℝ) / 4) * Real.sqrt 3 else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x = ⟨3, h3_mem⟩
        · subst hx; simp
        · have hx1 : x.val ≠ 3 := fun h1 ↦ hx (Subtype.ext h1)
          simp [hx, hx1]
      rw [hite]
      simp [Finset.sum_ite_eq', hvol]
    have hcomb : ∑ x : S, g x • Real.sqrt (x.val : ℝ) = 0 := by
      have hterm : ∀ x : S,
          g x • Real.sqrt (x.val : ℝ) =
            (∑ j ∈ Finset.univ.filter (fun j ↦ a j = x.val), (r j : ℝ)) * Real.sqrt (x.val : ℝ) -
              (if x.val = 3 then (k.natAbs : ℝ) / 4 else 0) * Real.sqrt (x.val : ℝ) := by
        intro x
        by_cases hx : x.val = 3
        · simp [g, hx, Rat.smul_def]; ring
        · simp [g, hx, Rat.smul_def]
      simp_rw [hterm, Finset.sum_sub_distrib, hsum1, hsum2, sub_eq_zero]
      exact heq
    have ha_mem : a i ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
    have hg0 : g ⟨a i, ha_mem⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hli g hcomb ⟨a i, ha_mem⟩
    have ha_eq : a i = 3 := by
      by_contra hne
      have hg_pos : 0 < g ⟨a i, ha_mem⟩ := by
        dsimp [g]
        simp only [hne, ↓reduceIte, sub_zero]
        have hi_mem : i ∈ Finset.univ.filter (fun j ↦ a j = a i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        have hle : (r i : ℚ) ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ a j = a i), (r j : ℚ) :=
          Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (r j)) hi_mem
        have hri : (0 : ℚ) < r i := Nat.cast_pos.mpr (PaperLib.Nat.sqfreeRoot_pos (hc_pos i))
        linarith
      linarith
    refine ⟨r i, PaperLib.Nat.sqfreeRoot_pos (hc_pos i), ?_⟩
    rw [hedge_eq i, ha_eq]
    norm_num

end PaperLib.Polygon
end

/-! ### Aebi–Cairns triangle realizability theorem and witnesses -/

namespace PaperLib.Affine.Triangle

/-- A nondegenerate triangle `t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` is **Eisenstein
realizable** if there is an affine isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] ℂ`
mapping all three vertices into $\mathbb{Z}[\omega] \subset \mathbb{C}$. -/
def IsEisensteinRealizable (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] ℂ,
    ∀ i : Fin 3, f (t.points i) ∈ Set.range PaperLib.EisensteinInt.toComplex

/-- Definitional unfolding of `PaperLib.Affine.Triangle.IsEisensteinRealizable`. -/
theorem isEisensteinRealizable_def (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsEisensteinRealizable t ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] ℂ,
        ∀ i : Fin 3, f (t.points i) ∈ Set.range PaperLib.EisensteinInt.toComplex := by
  rfl

/-- Characterization of `PaperLib.Affine.Triangle.IsEisensteinRealizable`. -/
@[grind =]
theorem isEisensteinRealizable_iff_exists
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsEisensteinRealizable t ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] ℂ,
        ∀ i : Fin 3, f (t.points i) ∈ Set.range PaperLib.EisensteinInt.toComplex := by
  rfl

/-- Equivalence between `PaperLib.Affine.Triangle.IsEisensteinRealizable` (via an affine isometric
equivalence) and existence of a metric `Isometry` mapping the three vertices into
$\mathbb{Z}[\omega] \subset \mathbb{C}$. -/
theorem isEisensteinRealizable_iff_exists_isometry
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsEisensteinRealizable t ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
        Isometry f ∧ ∀ i : Fin 3, f (t.points i) ∈ Set.range PaperLib.EisensteinInt.toComplex := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, f.isometry, hf⟩, ?_⟩
  rintro ⟨f, hf_iso, hf_mem⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ f x - f 0
  have hg_norm : ∀ x, ‖g x‖ = ‖x‖ := fun x ↦ by
    simpa [g, dist_eq_norm] using hf_iso.dist_eq x 0
  have hg_dist : ∀ x y, ‖g x - g y‖ = ‖x - y‖ := fun x y ↦ by
    simpa [g, dist_eq_norm, sub_sub_sub_cancel_right] using hf_iso.dist_eq x y
  have hg_inner : ∀ x y : EuclideanSpace ℝ (Fin 2),
      @inner ℝ ℂ _ (g x) (g y) = @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ x y := by
    intro x y
    have h1 : ‖g x - g y‖ ^ 2 = ‖g x‖ ^ 2 - 2 * @inner ℝ ℂ _ (g x) (g y) + ‖g y‖ ^ 2 :=
      norm_sub_sq_real (g x) (g y)
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ x y + ‖y‖ ^ 2 :=
      norm_sub_sq_real x y
    rw [hg_dist, hg_norm, hg_norm] at h1
    linarith
  have hg_add : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hsq : ‖g (x + y) - (g x + g y)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hg_inner]
      ring
    exact sq_eq_zero_iff.mp hsq
  have hg_smul : ∀ (c : ℝ) x, g (c • x) = c • g x := by
    intro c x
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hsq : ‖g (c • x) - c • g x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hg_inner]
      ring
    exact sq_eq_zero_iff.mp hsq
  let gL : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ℂ :=
    { toFun := g
      map_add' := hg_add
      map_smul' := hg_smul
      norm_map' := hg_norm }
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ := by
    rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
  have hg_surj : Function.Surjective gL :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp gL.injective
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ofSurjective gL hg_surj
  let F : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] ℂ :=
    e.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℂ (f 0))
  refine ⟨F, fun i ↦ ?_⟩
  have hFi : F (t.points i) = f (t.points i) := by
    simp [F, e, gL, g, vadd_eq_add]
  rw [hFi]
  exact hf_mem i

/-- Vertex reindexing preserves Eisenstein realizability of triangles. -/
@[simp]
theorem isEisensteinRealizable_reindex_iff
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (e : Fin 3 ≃ Fin 3) :
    IsEisensteinRealizable (t.reindex e) ↔ IsEisensteinRealizable t := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun i ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun i ↦ hf (e.symm i)⟩⟩
  simpa using hf (e i)

private lemma exists_equiv_fin_three {i j : Fin 3} (hij : i ≠ j) :
    ∃ e : Fin 3 ≃ Fin 3, e 0 = i ∧ e 1 = j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1, rfl, rfl⟩
  · exact absurd rfl hij
  · exact ⟨⟨![1, 2, 0], ![2, 0, 1], fun x ↦ by fin_cases x <;> rfl,
      fun x ↦ by fin_cases x <;> rfl⟩, rfl, rfl⟩
  · exact ⟨⟨![2, 0, 1], ![1, 2, 0], fun x ↦ by fin_cases x <;> rfl,
      fun x ↦ by fin_cases x <;> rfl⟩, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 2, rfl, rfl⟩
  · exact absurd rfl hij

/-- **Aebi–Cairns Triangle Realizability Theorem**: a nondegenerate Euclidean triangle `t` in
`EuclideanSpace ℝ (Fin 2)` can be isometrically embedded with all three vertices in
$\mathbb{Z}[\omega] \subset \mathbb{C}$ if and only if:
1. $\mathrm{Area}(t) = \frac{n\sqrt{3}}{4}$ for some $n \in \mathbb{N}$ with $n > 0$;
2. every squared side length $d(t_i, t_j)^2$ is a natural number;
3. some side has length $r\sqrt{s}$ with $r, s > 0$ such that no prime $p \equiv 2 \pmod{3}$
   divides $s$. -/
theorem isEisensteinRealizable_iff (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsEisensteinRealizable t ↔
      (∃ n : ℕ, 0 < n ∧ t.volume = (n : ℝ) * Real.sqrt 3 / 4) ∧
        (∀ i j : Fin 3, ∃ c : ℕ, dist (t.points i) (t.points j) ^ 2 = c) ∧
        (∃ i j : Fin 3, i ≠ j ∧ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
          (∀ p : ℕ, p.Prime → p ∣ s → p % 3 ≠ 2) ∧
          dist (t.points i) (t.points j) = (r : ℝ) * Real.sqrt s) := by
  constructor
  · rintro ⟨f, hf⟩
    choose z hz using hf
    refine ⟨?_, ?_, ?_⟩
    · let g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        f.trans EuclideanGeometry.planeToComplexL2.symm.toAffineIsometryEquiv
      have hmem : ∀ i : Fin 3,
          (t.toPolygon.map f) i ∈ Set.range PaperLib.EisensteinInt.toComplex :=
        fun i ↦ ⟨z i, by simp only [Polygon.map_apply, Affine.Triangle.toPolygon_vertices, hz i]⟩
      obtain ⟨k, hk⟩ :=
        PaperLib.EisensteinInt.signedArea_map_planeToComplexL2_symm_of_mem_range_toComplex hmem
      have hmap_eq : ((t.toPolygon.map f).map EuclideanGeometry.planeToComplexL2.symm) =
          t.toPolygon.map g := by
        ext i
        simp [Polygon.map_apply, g]
      have hvol : t.volume = (k.natAbs : ℝ) * Real.sqrt 3 / 4 := by
        rw [← t.abs_signedArea_toPolygon_eq_volume EuclideanGeometry.stdPlaneOrientation,
          ← Polygon.abs_signedArea_map_affineIsometryEquiv
            EuclideanGeometry.stdPlaneOrientation g t.toPolygon,
          ← hmap_eq, hk, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast]
      have hk_pos : 0 < k.natAbs := by
        have hvp : 0 < t.volume := Affine.Simplex.volume_pos t
        rw [hvol] at hvp
        by_contra hk0
        have hk0' : k.natAbs = 0 := by omega
        rw [hk0'] at hvp
        simp at hvp
      exact ⟨k.natAbs, hk_pos, hvol⟩
    · intro i j
      let d : ℤ := EisensteinInt.eisensteinNorm (z i - z j)
      have hd_nn : 0 ≤ d := EisensteinInt.eisensteinNorm_nonneg _
      refine ⟨d.natAbs, ?_⟩
      rw [← f.dist_map, ← hz i, ← hz j, PaperLib.EisensteinInt.dist_sq_toComplex,
        ← Int.cast_natCast d.natAbs, Int.natAbs_of_nonneg hd_nn]
    · refine ⟨0, 1, by decide, ?_⟩
      let w : EisensteinInt := z 0 - z 1
      let c : ℕ := (EisensteinInt.eisensteinNorm w).natAbs
      have hw0 : w ≠ 0 := by
        intro h0
        have hpt : t.points 0 = t.points 1 := by
          apply f.injective
          rw [← hz 0, ← hz 1, sub_eq_zero.mp h0]
        exact (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)) hpt
      have hwnn : 0 ≤ EisensteinInt.eisensteinNorm w := EisensteinInt.eisensteinNorm_nonneg w
      have hc_pos : 0 < c := by
        have hne : EisensteinInt.eisensteinNorm w ≠ 0 :=
          mt (EisensteinInt.eisensteinNorm_eq_zero_iff w).mp hw0
        dsimp [c]
        omega
      refine ⟨PaperLib.Nat.sqfreeRoot c, PaperLib.Nat.sqfreeCore c,
        PaperLib.Nat.sqfreeRoot_pos hc_pos, PaperLib.Nat.sqfreeCore_pos c, ?_, ?_⟩
      · intro p hp hpdvd hp3
        have heven : Even (c.factorization p) :=
          PaperLib.EisensteinInt.even_factorization_eisensteinNorm_of_mod_three_eq_two hw0 hp hp3
        have hfact_eq : c.factorization p =
            2 * (PaperLib.Nat.sqfreeRoot c).factorization p +
              (PaperLib.Nat.sqfreeCore c).factorization p := by
          conv_lhs => rw [← PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore c]
          rw [Nat.factorization_mul (pow_pos (PaperLib.Nat.sqfreeRoot_pos hc_pos) 2).ne'
            (PaperLib.Nat.sqfreeCore_ne_zero c), FunLike.coe_add, Pi.add_apply,
            Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hle1 : (PaperLib.Nat.sqfreeCore c).factorization p ≤ 1 :=
          (PaperLib.Nat.squarefree_sqfreeCore c).natFactorization_le_one p
        have hpos1 : 1 ≤ (PaperLib.Nat.sqfreeCore c).factorization p :=
          hp.dvd_iff_one_le_factorization (PaperLib.Nat.sqfreeCore_ne_zero c) |>.mp hpdvd
        have heq1 : (PaperLib.Nat.sqfreeCore c).factorization p = 1 := by omega
        rw [hfact_eq, heq1] at heven
        rcases heven with ⟨m, hm⟩
        omega
      · have hsq : dist (t.points 0) (t.points 1) ^ 2 = (c : ℝ) := by
          rw [← f.dist_map, ← hz 0, ← hz 1, PaperLib.EisensteinInt.dist_sq_toComplex,
            ← Int.cast_natCast c, Int.natAbs_of_nonneg hwnn]
        have hdist : dist (t.points 0) (t.points 1) = Real.sqrt (c : ℝ) := by
          rw [← hsq, Real.sqrt_sq dist_nonneg]
        rw [hdist, PaperLib.Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore]
  · rintro ⟨⟨n, hn, hvol⟩, hsq, ⟨i₀, j₀, hij, r, s, hr, hs, hs_cond, hlen⟩⟩
    obtain ⟨e, he0, he1⟩ := exists_equiv_fin_three hij
    rw [← isEisensteinRealizable_reindex_iff e.symm]
    let t' := t.reindex e.symm
    have hvol' : t'.volume = (n : ℝ) * Real.sqrt 3 / 4 := by
      simpa [t', Affine.Simplex.volume_reindex] using hvol
    have hsq' : ∀ i j : Fin 3, ∃ c : ℕ, dist (t'.points i) (t'.points j) ^ 2 = c := fun i j ↦ by
      simpa [t'] using hsq (e i) (e j)
    have hlen' : dist (t'.points 0) (t'.points 1) = (r : ℝ) * Real.sqrt s := by
      simpa [t', he0, he1] using hlen
    let p₀ := t'.points 0
    let p₁ := t'.points 1
    let p₂ := t'.points 2
    let u : ℂ := EuclideanGeometry.planeToComplexL2 (p₁ -ᵥ p₀)
    let v : ℂ := EuclideanGeometry.planeToComplexL2 (p₂ -ᵥ p₀)
    obtain ⟨c₁, hc₁_eq⟩ := hsq' 0 1
    obtain ⟨c₂, hc₂_eq⟩ := hsq' 0 2
    obtain ⟨c₃, hc₃_eq⟩ := hsq' 1 2
    have hu_norm_sq : ‖u‖ ^ 2 = (c₁ : ℝ) := by
      rw [← hc₁_eq, EuclideanGeometry.planeToComplexL2.norm_map,
        ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p₁ p₀, dist_comm]
    have hv_norm_sq : ‖v‖ ^ 2 = (c₂ : ℝ) := by
      rw [← hc₂_eq, EuclideanGeometry.planeToComplexL2.norm_map,
        ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p₂ p₀, dist_comm]
    have hvu_norm_sq : ‖v - u‖ ^ 2 = (c₃ : ℝ) := by
      rw [← hc₃_eq, show v - u = EuclideanGeometry.planeToComplexL2 (p₂ -ᵥ p₁) by
        rw [← map_sub, vsub_sub_vsub_cancel_right],
        EuclideanGeometry.planeToComplexL2.norm_map,
        ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p₂ p₁, dist_comm]
    have hfact : c₁ = r ^ 2 * s := by
      have hc1_real : (c₁ : ℝ) = ((r ^ 2 * s : ℕ) : ℝ) := by
        rw [← hc₁_eq, hlen', mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
        push_cast; ring
      exact Nat.cast_injective hc1_real
    have hc₁_pos : 0 < c₁ := by rw [hfact]; exact Nat.mul_pos (pow_pos hr 2) hs
    have hc₂_pos : 0 < c₂ := by
      have hne : p₀ ≠ p₂ := t'.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2)
      have hpos : 0 < dist p₀ p₂ ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
      rw [hc₂_eq] at hpos
      exact_mod_cast hpos
    let D : ℤ := (c₁ : ℤ) + (c₂ : ℤ) - (c₃ : ℤ)
    have hdot : u.re * v.re + u.im * v.im = (D : ℝ) / 2 := by
      have hu2 : u.re ^ 2 + u.im ^ 2 = (c₁ : ℝ) := by
        simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq u).trans hu_norm_sq
      have hv2 : v.re ^ 2 + v.im ^ 2 = (c₂ : ℝ) := by
        simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq v).trans hv_norm_sq
      have hvu2 : (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2 = (c₃ : ℝ) := by
        simpa [Complex.normSq_apply, sq] using
          (Complex.normSq_eq_norm_sq (v - u)).trans hvu_norm_sq
      dsimp [D]
      push_cast
      linarith
    have hdet_abs : |u.re * v.im - u.im * v.re| = (n : ℝ) * Real.sqrt 3 / 2 := by
      have hvol_area : t'.volume =
          |2⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀)| := by
        rw [← Affine.Triangle.abs_signedArea_toPolygon_eq_volume
          EuclideanGeometry.stdPlaneOrientation t', Polygon.signedArea_three]
        rfl
      have hform : EuclideanGeometry.stdPlaneOrientation.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀) =
          u.re * v.im - u.im * v.re := by
        rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
        simp only [u, v, EuclideanGeometry.planeToComplexL2_re,
          EuclideanGeometry.planeToComplexL2_im]
      rw [hform, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)] at hvol_area
      rw [hvol'] at hvol_area
      linarith
    obtain ⟨E, hE_sq, hdet⟩ : ∃ E : ℤ,
        E ^ 2 = (n : ℤ) ^ 2 ∧ u.re * v.im - u.im * v.re = (E : ℝ) * Real.sqrt 3 / 2 := by
      rcases (abs_eq (by positivity : (0 : ℝ) ≤ (n : ℝ) * Real.sqrt 3 / 2)).mp hdet_abs with
        h | h
      · exact ⟨(n : ℤ), rfl, h⟩
      · exact ⟨-(n : ℤ), by ring, by push_cast; linarith⟩
    have hprod_uv :
        (star u * v).re = (D : ℝ) / 2 ∧
          (star u * v).im = (E : ℝ) * Real.sqrt 3 / 2 := by
      refine ⟨?_, ?_⟩
      · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        linarith
      · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        linarith
    have h4c : 4 * ((c₁ * c₂ : ℕ) : ℤ) = D ^ 2 + 3 * E ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hnsq : Complex.normSq (star u * v) = (c₁ : ℝ) * (c₂ : ℝ) := by
        rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hu_norm_sq, hv_norm_sq]
      have hnsq2 : Complex.normSq (star u * v) = ((D : ℝ) ^ 2 + 3 * (E : ℝ) ^ 2) / 4 := by
        rw [Complex.normSq_apply, hprod_uv.1, hprod_uv.2]
        linear_combination (E : ℝ) ^ 2 / 4 * h3
      have hreal : ((4 * ((c₁ * c₂ : ℕ) : ℤ) : ℤ) : ℝ) = ((D ^ 2 + 3 * E ^ 2 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact Int.cast_injective hreal
    have heven : ∃ a : ℤ, D + E = 2 * a := by
      rcases Int.even_or_odd D with ⟨d₀, hd⟩ | ⟨d₀, hd⟩ <;>
        rcases Int.even_or_odd E with ⟨e₀, he⟩ | ⟨e₀, he⟩
      · exact ⟨d₀ + e₀, by rw [hd, he]; ring⟩
      · exfalso
        have h3mod : 4 * ((c₁ * c₂ : ℕ) : ℤ) = 4 * (d₀ ^ 2 + 3 * e₀ ^ 2 + 3 * e₀) + 3 := by
          rw [hd, he] at h4c
          linear_combination h4c
        omega
      · exfalso
        have h1mod : 4 * ((c₁ * c₂ : ℕ) : ℤ) = 4 * (d₀ ^ 2 + d₀ + 3 * e₀ ^ 2) + 1 := by
          rw [hd, he] at h4c
          linear_combination h4c
        omega
      · exact ⟨d₀ + e₀ + 1, by rw [hd, he]; ring⟩
    obtain ⟨a, ha⟩ := heven
    let w : EisensteinInt := ⟨a, E⟩
    have hw_complex : PaperLib.EisensteinInt.toComplex w = star u * v := by
      apply Complex.ext
      · rw [PaperLib.EisensteinInt.toComplex_re, hprod_uv.1]
        have ha_real : (D : ℝ) + (E : ℝ) = 2 * (a : ℝ) := by exact_mod_cast ha
        linarith
      · rw [PaperLib.EisensteinInt.toComplex_im, hprod_uv.2]
    have hw_norm : EisensteinInt.eisensteinNorm w = ((c₁ * c₂ : ℕ) : ℤ) := by
      have h4w := EisensteinInt.four_mul_eisensteinNorm w
      have h2a : 2 * w.re - w.im = D := by
        change 2 * a - E = D
        linarith
      rw [h2a] at h4w
      change 4 * EisensteinInt.eisensteinNorm w = D ^ 2 + 3 * E ^ 2 at h4w
      omega
    obtain ⟨z₁, z₂, hz₁, hz₂, hmul⟩ :=
      PaperLib.EisensteinInt.exists_factor_of_eisensteinNorm_eq_mul
        hc₁_pos hc₂_pos hfact hs_cond hw_norm
    let q₁ : ℂ := PaperLib.EisensteinInt.toComplex z₁
    let q₂ : ℂ := PaperLib.EisensteinInt.toComplex z₂
    have hq₁_norm_sq : ‖q₁‖ ^ 2 = (c₁ : ℝ) := by
      rw [PaperLib.EisensteinInt.norm_toComplex_sq, hz₁]
      norm_cast
    have hq₁_norm : ‖q₁‖ = ‖u‖ := by
      have hsq_eq : ‖q₁‖ ^ 2 = ‖u‖ ^ 2 := by rw [hq₁_norm_sq, hu_norm_sq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hu_norm_sq
      have : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr hc₁_pos
      linarith
    let α : Circle := ⟨q₁ / u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, hq₁_norm, div_self (norm_ne_zero_iff.mpr hu_ne)])⟩
    let f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] ℂ :=
      ((AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-p₀)).trans
        EuclideanGeometry.planeToComplexL2.toAffineIsometryEquiv).trans
          (_root_.rotation α).toAffineIsometryEquiv
    have hf_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
        f x = (q₁ / u) * EuclideanGeometry.planeToComplexL2 (x -ᵥ p₀) := fun x ↦ by
      change (_root_.rotation α) (EuclideanGeometry.planeToComplexL2 (-p₀ +ᵥ x)) = _
      rw [rotation_apply, vadd_eq_add, add_comm (-p₀) x, ← sub_eq_add_neg, ← vsub_eq_sub]
    refine ⟨f, fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨0, ?_⟩
      rw [hf_eval]
      simp [p₀, t']
    · refine ⟨z₁, ?_⟩
      rw [hf_eval]
      change q₁ = (q₁ / u) * u
      exact (div_mul_cancel₀ q₁ hu_ne).symm
    · refine ⟨z₂, ?_⟩
      rw [hf_eval]
      change q₂ = (q₁ / u) * v
      have hu_mul : u * star u = ((c₁ : ℕ) : ℂ) := by
        apply Complex.ext
        · have hu2 : u.re ^ 2 + u.im ^ 2 = (c₁ : ℝ) := by
            simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq u).trans hu_norm_sq
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.natCast_re]
          linarith
        · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.natCast_im]
          ring
      have hq₁_mul : q₁ * star q₁ = ((c₁ : ℕ) : ℂ) := by
        apply Complex.ext
        · have hq2 : q₁.re ^ 2 + q₁.im ^ 2 = (c₁ : ℝ) := by
            simpa [Complex.normSq_apply, sq] using
              (Complex.normSq_eq_norm_sq q₁).trans hq₁_norm_sq
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.natCast_re]
          linarith
        · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.natCast_im]
          ring
      have hstar_prod : star q₁ * q₂ = star u * v := by
        rw [← hw_complex, ← hmul, map_mul, PaperLib.EisensteinInt.toComplex_star]
      have h_eq : (q₁ / u) * v * (u * star u) = q₂ * (u * star u) := by
        calc
          (q₁ / u) * v * (u * star u) = q₁ * (star u * v) := by field_simp [hu_ne]
          _ = q₁ * (star q₁ * q₂) := by rw [hstar_prod]
          _ = q₂ * (q₁ * star q₁) := by ring
          _ = q₂ * (u * star u) := by rw [hq₁_mul, hu_mul]
      have hc1_ne : ((c₁ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁_pos.ne'
      exact (mul_right_cancel₀ (by rwa [hu_mul]) h_eq).symm

/-! ### Concrete positive and negative triangle witnesses -/

section Witnesses

/-- The unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)` with vertices corresponding to
$0, 1, 1 + \omega \in \mathbb{Z}[\omega] \subset \mathbb{C}$. -/
noncomputable def eisensteinUnitTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![0, EuclideanGeometry.planeToComplexL2.symm 1,
      EuclideanGeometry.planeToComplexL2.symm (1 + PaperLib.EisensteinInt.omegaComplex)], by
    refine (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp
      ?_
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp only [vsub_eq_sub, sub_zero, EuclideanGeometry.planeToComplexL2_symm_apply_zero,
      EuclideanGeometry.planeToComplexL2_symm_apply_one, Complex.one_re, Complex.one_im,
      Complex.add_re, Complex.add_im, PaperLib.EisensteinInt.omegaComplex_re,
      PaperLib.EisensteinInt.omegaComplex_im, one_mul, zero_add]
    have hs : 0 < Real.sqrt 3 := by positivity
    exact ne_of_gt (by linarith)⟩

/-- Vertex evaluation of `eisensteinUnitTriangle`. -/
@[simp]
theorem eisensteinUnitTriangle_points_zero : eisensteinUnitTriangle.points 0 = 0 := by rfl

/-- Vertex `1` of `eisensteinUnitTriangle`. -/
@[simp]
theorem eisensteinUnitTriangle_points_one :
    eisensteinUnitTriangle.points 1 = EuclideanGeometry.planeToComplexL2.symm 1 := by rfl

/-- Vertex `2` of `eisensteinUnitTriangle`. -/
@[simp]
theorem eisensteinUnitTriangle_points_two :
    eisensteinUnitTriangle.points 2 =
      EuclideanGeometry.planeToComplexL2.symm (1 + PaperLib.EisensteinInt.omegaComplex) := by rfl

/-- `eisensteinUnitTriangle` is Eisenstein realizable via `EuclideanGeometry.planeToComplexL2`. -/
theorem isEisensteinRealizable_eisensteinUnitTriangle :
    IsEisensteinRealizable eisensteinUnitTriangle := by
  refine ⟨EuclideanGeometry.planeToComplexL2.toAffineIsometryEquiv, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1 + QuadraticAlgebra.omega, by simp⟩

/-- Positive realizability witness on $(0, 1, 1 + \omega)$. -/
theorem exists_isEisensteinRealizable_triangle :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), IsEisensteinRealizable t :=
  ⟨eisensteinUnitTriangle, isEisensteinRealizable_eisensteinUnitTriangle⟩

/-- The $(3, 4, 5)$ right triangle in `EuclideanSpace ℝ (Fin 2)` with vertices
$(0, 0), (3, 0), (0, 4)$. -/
noncomputable def threeFourFiveTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![!₂[0, 0], !₂[3, 0], !₂[0, 4]], by
    rw [← EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp only [vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num⟩

/-- Vertex `0` of `threeFourFiveTriangle`. -/
@[simp]
theorem threeFourFiveTriangle_points_zero : threeFourFiveTriangle.points 0 = !₂[0, 0] := by rfl

/-- Vertex `1` of `threeFourFiveTriangle`. -/
@[simp]
theorem threeFourFiveTriangle_points_one : threeFourFiveTriangle.points 1 = !₂[3, 0] := by rfl

/-- Vertex `2` of `threeFourFiveTriangle`. -/
@[simp]
theorem threeFourFiveTriangle_points_two : threeFourFiveTriangle.points 2 = !₂[0, 4] := by rfl

/-- The $(3, 4, 5)$ right triangle has Euclidean area $6$. -/
theorem volume_threeFourFiveTriangle : threeFourFiveTriangle.volume = 6 := by
  rw [← Affine.Triangle.abs_signedArea_toPolygon_eq_volume
    EuclideanGeometry.stdPlaneOrientation threeFourFiveTriangle, Polygon.signedArea_three,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  have h0 : (threeFourFiveTriangle.toPolygon).vertices 0 = !₂[(0 : ℝ), 0] := rfl
  have h1 : (threeFourFiveTriangle.toPolygon).vertices 1 = !₂[(3 : ℝ), 0] := rfl
  have h2 : (threeFourFiveTriangle.toPolygon).vertices 2 = !₂[(0 : ℝ), 4] := rfl
  rw [h0, h1, h2]
  simp only [vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The $(3, 4, 5)$ right triangle satisfies integer squared side lengths and has side length $3$,
yet is not Eisenstein realizable because its area $6 \notin \frac{\sqrt{3}}{4}\mathbb{Z}$. -/
theorem not_isEisensteinRealizable_threeFourFiveTriangle :
    ¬ IsEisensteinRealizable threeFourFiveTriangle := by
  intro h
  obtain ⟨⟨n, -, hvol⟩, -, -⟩ := (isEisensteinRealizable_iff threeFourFiveTriangle).mp h
  rw [volume_threeFourFiveTriangle] at hvol
  have h24 : (24 : ℝ) = (n : ℝ) * Real.sqrt 3 := by linarith
  have hsq : (576 : ℝ) = (n : ℝ) ^ 2 * 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination 24 * h24 + (n : ℝ) * Real.sqrt 3 * h24 + (n : ℝ) ^ 2 * h3
  have hnat : n ^ 2 = 192 := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    linarith
  have hle13 : n ≤ 13 := by
    by_contra hgt
    have h14 : 14 ≤ n := by omega
    have hmul : 14 * 14 ≤ n * n := Nat.mul_le_mul h14 h14
    linarith [show n * n = 192 by simpa [sq] using hnat]
  interval_cases n <;> norm_num at hnat

/-- Negative realizability witness on the $(3, 4, 5)$ right triangle. -/
theorem exists_not_isEisensteinRealizable_triangle :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), ¬ IsEisensteinRealizable t :=
  ⟨threeFourFiveTriangle, not_isEisensteinRealizable_threeFourFiveTriangle⟩

end Witnesses

end PaperLib.Affine.Triangle
