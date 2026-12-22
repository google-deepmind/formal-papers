module

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.Basic
public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Avoidance Defect, Left-of-Line Partial Order, and Vertical-Slab Bipartite Extraction

Foundations for the avoidance defect $t(A, B)$ of finite planar point sets, its strict partial
order characterization, and separated dense bipartite subgraph extraction in
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* **Separated sets & line-hull incidence**: `PaperLib.EuclideanGeometry.AreSeparatedSets`
  (`_def`, `_iff`, `.symm`, `areSeparatedSets_comm`, `.disjoint`, `.subset_left`, `.subset_right`,
  `.map_affineEquiv_iff`, `areSeparatedSets_of_first_coord_lt`);
  `PaperLib.EuclideanGeometry.lineMeetsConvexHull` (`_def`, `_iff`, `_comm`,
  `_map_affineEquiv_iff`, `_iff_exists_opposite_sides`).
* **Avoidance defect & partial order**: `PaperLib.EuclideanGeometry.avoidanceDefect` (`_def`,
  `_comm`, `_map_affineEquiv`, `_eq_of_same_areaForm_sign`, `_map_eq_of_same_areaForm_sign`);
  `PaperLib.EuclideanGeometry.leftOfLineOrder` (`_def`, `_iff`, `_irrefl`, `_asymm`, `_trans`,
  `PaperLib.EuclideanGeometry.isStrictOrder_leftOfLineOrder`,
  `PaperLib.EuclideanGeometry.leftOfLineOrder_incomparable_iff_lineMeetsConvexHull`,
  `PaperLib.EuclideanGeometry.avoidanceDefect_eq_card_incomparable`).
* **Bipartite subsampling & vertical-slab extraction**:
  `PaperLib.SimpleGraph.exists_bipartite_subset_edge_density_ge`,
  `PaperLib.SimpleGraph.exists_rotation_distinct_first_coord`,
  `PaperLib.SimpleGraph.exists_separated_bipartite_dense_of_card_ge_slab`,
  `PaperLib.SimpleGraph.exists_separated_bipartite_dense_of_card_ge`.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set Finset

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry
open scoped _root_.EuclideanGeometry

/-! ### 1. Separated Planar Point Sets and Line-Convex-Hull Incidence -/

section SeparatedSets

private lemma convexHull_map_affineEquiv
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    convexHull ℝ ((X.map T.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      T '' convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) := by
  have himg : ((X.map T.toEquiv.toEmbedding : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      T.toAffineMap '' (X : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y; simp [AffineEquiv.coe_toAffineMap]
  rw [himg]; exact (T.toAffineMap.image_convexHull (X : Set _)).symm

/-- Two finite point sets `A` and `B` in `EuclideanSpace ℝ (Fin 2)` are **separated** if their
convex hulls are disjoint. -/
def AreSeparatedSets (A B : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Disjoint (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))))
    (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin 2))))

/-- Definitional expansion of `PaperLib.EuclideanGeometry.AreSeparatedSets`. -/
theorem areSeparatedSets_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    AreSeparatedSets A B ↔
      Disjoint (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))))
        (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- Convex-hull disjointness characterization of `PaperLib.EuclideanGeometry.AreSeparatedSets`. -/
@[simp, grind =]
theorem areSeparatedSets_iff {A B : Finset (EuclideanSpace ℝ (Fin 2))} :
    AreSeparatedSets A B ↔
      Disjoint (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))))
        (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- Separation of finite planar point sets is symmetric. -/
theorem AreSeparatedSets.symm {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : AreSeparatedSets A B) : AreSeparatedSets B A := Disjoint.symm h

/-- Symmetry equivalence for `PaperLib.EuclideanGeometry.AreSeparatedSets`. -/
theorem areSeparatedSets_comm {A B : Finset (EuclideanSpace ℝ (Fin 2))} :
    AreSeparatedSets A B ↔ AreSeparatedSets B A := ⟨AreSeparatedSets.symm, AreSeparatedSets.symm⟩

/-- Separated finite point sets are disjoint. -/
theorem AreSeparatedSets.disjoint {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : AreSeparatedSets A B) : Disjoint A B :=
  Finset.disjoint_coe.mp (h.mono (subset_convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))))
    (subset_convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin 2)))))

/-- Separation is hereditary under shrinking the left set. -/
theorem AreSeparatedSets.subset_left {A A' B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : AreSeparatedSets A B) (hsub : A' ⊆ A) : AreSeparatedSets A' B :=
  h.mono_left (convexHull_mono (Finset.coe_subset.mpr hsub))

/-- Separation is hereditary under shrinking the right set. -/
theorem AreSeparatedSets.subset_right {A B B' : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : AreSeparatedSets A B) (hsub : B' ⊆ B) : AreSeparatedSets A B' :=
  h.mono_right (convexHull_mono (Finset.coe_subset.mpr hsub))

/-- Separation of finite planar point sets is invariant under any affine equivalence `T`. -/
theorem AreSeparatedSets.map_affineEquiv_iff
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    AreSeparatedSets (A.map T.toEquiv.toEmbedding) (B.map T.toEquiv.toEmbedding) ↔
      AreSeparatedSets A B := by
  simp only [areSeparatedSets_iff, convexHull_map_affineEquiv]
  exact Set.disjoint_image_iff T.injective

/-- If every point of `A` has strictly smaller first coordinate than every point of `B`, then `A`
and `B` are separated. -/
theorem areSeparatedSets_of_first_coord_lt {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hlt : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0) : AreSeparatedSets A B := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne; · simp [AreSeparatedSets]
  rcases B.eq_empty_or_nonempty with rfl | hBne; · simp [AreSeparatedSets]
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨a₀, ha₀, hmax⟩ := A.exists_max_image (fun x ↦ x 0) hAne
  obtain ⟨b₀, hb₀, hmin⟩ := B.exists_min_image (fun x ↦ x 0) hBne
  let c : ℝ := (a₀ 0 + b₀ 0) / 2
  have hsubA := convexHull_min (fun a ha ↦ show f a < c from show a 0 < (a₀ 0 + b₀ 0) / 2 by
    linarith [hmax a ha, hlt a₀ ha₀ b₀ hb₀]) (convex_halfSpace_lt f.isLinear c)
  have hsubB := convexHull_min (fun b hb ↦ show c < f b from show (a₀ 0 + b₀ 0) / 2 < b 0 by
    linarith [hmin b hb, hlt a₀ ha₀ b₀ hb₀]) (convex_halfSpace_gt f.isLinear c)
  exact Set.disjoint_left.mpr fun x hxA hxB ↦
    lt_asymm (show f x < c from hsubA hxA) (show c < f x from hsubB hxB)

end SeparatedSets

section LineMeetsConvexHull

/-- The affine line through `p` and `q` in `EuclideanSpace ℝ (Fin 2)` **meets the convex hull** of
`S` if `affineSpan ℝ {p, q}` intersects `convexHull ℝ S`. -/
def lineMeetsConvexHull (p q : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ((affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ∩
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty

/-- Definitional expansion of `PaperLib.EuclideanGeometry.lineMeetsConvexHull`. -/
theorem lineMeetsConvexHull_def (p q : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    lineMeetsConvexHull p q S ↔
      ((affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := Iff.rfl

/-- Intersection characterization of `PaperLib.EuclideanGeometry.lineMeetsConvexHull`. -/
@[simp]
theorem lineMeetsConvexHull_iff {p q : EuclideanSpace ℝ (Fin 2)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    lineMeetsConvexHull p q S ↔
      ((affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := Iff.rfl

/-- Symmetry of `PaperLib.EuclideanGeometry.lineMeetsConvexHull` in its two line-defining
points. -/
theorem lineMeetsConvexHull_comm (p q : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    lineMeetsConvexHull p q S ↔ lineMeetsConvexHull q p S := by
  simp only [lineMeetsConvexHull_iff, Set.pair_comm p q]

/-- Invariance of `PaperLib.EuclideanGeometry.lineMeetsConvexHull` under affine equivalences. -/
theorem lineMeetsConvexHull_map_affineEquiv_iff
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p q : EuclideanSpace ℝ (Fin 2)) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    lineMeetsConvexHull (T p) (T q) (S.map T.toEquiv.toEmbedding) ↔
      lineMeetsConvexHull p q S := by
  have himg : ({T p, T q} : Set (EuclideanSpace ℝ (Fin 2))) =
      T.toAffineMap '' ({p, q} : Set _) := by ext x; simp [AffineEquiv.coe_toAffineMap]
  have hspan : (affineSpan ℝ ({T p, T q} : Set (EuclideanSpace ℝ (Fin 2))) : Set _) =
      T '' (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    rw [himg, ← AffineSubspace.map_span, AffineSubspace.coe_map]
    simp [AffineEquiv.coe_toAffineMap]
  rw [lineMeetsConvexHull_iff, lineMeetsConvexHull_iff, hspan, convexHull_map_affineEquiv,
    ← Set.image_inter T.injective]; exact Set.image_nonempty

private lemma mem_affineSpan_pair_iff_areaForm_eq_zero
    {p q x : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    x ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      stdPlaneOrientation.areaForm (q -ᵥ p) (x -ᵥ p) = 0 := by
  have hiff : Collinear ℝ ({p, q, x} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      stdPlaneOrientation.areaForm (q -ᵥ p) (x -ᵥ p) = 0 := by
    rw [collinear_iff_not_affineIndependent_set,
      ← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent, not_not]
  rw [← hiff]; refine ⟨fun hx ↦ ?_, fun hcol ↦ ?_⟩
  · rw [show ({p, q, x} : Set _) = insert x {p, q} by ext y; simp; tauto]
    exact collinear_insert_of_mem_affineSpan_pair hx
  · rw [Collinear.affineSpan_eq_of_ne hcol (by simp) (by simp) hpq]
    exact subset_affineSpan ℝ ({p, q, x} : Set _) (Or.inr (Or.inr rfl))

private lemma exists_pos_of_weighted_sum_zero {α : Type*} {S : Finset α} {w g : α → ℝ}
    (hw0 : ∀ s ∈ S, 0 ≤ w s) (hw1 : ∑ s ∈ S, w s = 1)
    (hg_nz : ∀ s ∈ S, g s ≠ 0) (hsum : ∑ s ∈ S, w s * g s = 0) : ∃ s ∈ S, 0 < g s := by
  classical
  by_contra hno; push Not at hno
  obtain ⟨s₀, hs₀, hws₀⟩ : ∃ s ∈ S, 0 < w s := by
    by_contra hw_le; push Not at hw_le
    linarith [Finset.sum_eq_zero fun s hs ↦ le_antisymm (hw_le s hs) (hw0 s hs)]
  have hterm : w s₀ * g s₀ < 0 :=
    mul_neg_of_pos_of_neg hws₀ (lt_of_le_of_ne (hno s₀ hs₀) (hg_nz s₀ hs₀))
  have hrest : ∑ s ∈ S.erase s₀, w s * g s ≤ 0 := Finset.sum_nonpos fun s hs ↦
    mul_nonpos_of_nonneg_of_nonpos (hw0 s (Finset.mem_of_mem_erase hs))
      (hno s (Finset.mem_of_mem_erase hs))
  linarith [(Finset.add_sum_erase S (fun s ↦ w s * g s) hs₀).symm]

private lemma lineMeetsConvexHull_iff_areaForm_signs
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    lineMeetsConvexHull p q S ↔
      (∃ s ∈ S, stdPlaneOrientation.areaForm (q -ᵥ p) (s -ᵥ p) = 0) ∨
        ((∃ s₁ ∈ S, 0 < stdPlaneOrientation.areaForm (q -ᵥ p) (s₁ -ᵥ p)) ∧
          (∃ s₂ ∈ S, stdPlaneOrientation.areaForm (q -ᵥ p) (s₂ -ᵥ p) < 0)) := by
  classical
  set ω := stdPlaneOrientation.areaForm; constructor
  · rintro ⟨x, hxspan, hxhull⟩
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_areaForm_eq_zero hpq] at hxspan
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxhull
    have hsum_ω : ∑ s ∈ S, w s * ω (q -ᵥ p) (s -ᵥ p) = 0 := by
      have hv : x -ᵥ p = ∑ s ∈ S, w s • (s -ᵥ p) := by
        simp_rw [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1,
          one_smul, hwx]
      rw [hv, map_sum] at hxspan; simpa only [map_smul, smul_eq_mul] using hxspan
    by_cases hzero : ∃ s ∈ S, ω (q -ᵥ p) (s -ᵥ p) = 0; · exact Or.inl hzero
    have hnz : ∀ s ∈ S, ω (q -ᵥ p) (s -ᵥ p) ≠ 0 := fun s hs h0 ↦ hzero ⟨s, hs, h0⟩
    obtain ⟨s₂, hs₂, hs₂_pos⟩ := exists_pos_of_weighted_sum_zero hw0 hw1
      (fun s hs ↦ neg_ne_zero.mpr (hnz s hs))
      (by simp_rw [mul_neg, Finset.sum_neg_distrib, hsum_ω, neg_zero])
    exact Or.inr ⟨exists_pos_of_weighted_sum_zero hw0 hw1 hnz hsum_ω, s₂, hs₂, neg_pos.mp hs₂_pos⟩
  · rintro (⟨s, hs, h0⟩ | ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩)
    · exact ⟨s, (mem_affineSpan_pair_iff_areaForm_eq_zero hpq).mpr h0,
        subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr hs)⟩
    · set a := ω (q -ᵥ p) (s₁ -ᵥ p); set b := ω (q -ᵥ p) (s₂ -ᵥ p)
      have hab : 0 < a - b := sub_pos.mpr (h2.trans h1); let t := a / (a - b)
      refine ⟨AffineMap.lineMap s₁ s₂ t, ?_, (convex_convexHull ℝ _).lineMap_mem
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs₁))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs₂))
        ⟨div_nonneg h1.le hab.le, (div_le_one hab).mpr (by linarith)⟩⟩
      rw [SetLike.mem_coe, mem_affineSpan_pair_iff_areaForm_eq_zero hpq]
      have hx : AffineMap.lineMap s₁ s₂ t -ᵥ p = (1 - t) • (s₁ -ᵥ p) + t • (s₂ -ᵥ p) := by
        rw [AffineMap.lineMap_apply]; ext i
        simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (1 - a / (a - b)) * a + (a / (a - b)) * b = 0
      have hne : a - b ≠ 0 := hab.ne'; field_simp; ring

/-- **Opposite-side characterization of `PaperLib.EuclideanGeometry.lineMeetsConvexHull`**: when
`p ≠ q` and no point of `S` lies on `affineSpan ℝ {p, q}`, the line through `p` and `q` meets
`convexHull ℝ S` if and only if `S` contains points strictly on opposite sides of that line. -/
theorem lineMeetsConvexHull_iff_exists_opposite_sides
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ s ∈ S, s ∉ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) :
    lineMeetsConvexHull p q S ↔
      ∃ s₁ ∈ S, ∃ s₂ ∈ S,
        stdPlaneOrientation.areaForm (q -ᵥ p) (s₁ -ᵥ p) *
          stdPlaneOrientation.areaForm (q -ᵥ p) (s₂ -ᵥ p) < 0 := by
  rw [lineMeetsConvexHull_iff_areaForm_signs hpq S]
  have hno0 : ¬ ∃ s ∈ S, stdPlaneOrientation.areaForm (q -ᵥ p) (s -ᵥ p) = 0 :=
    fun ⟨s, hs, h0⟩ ↦ hS s hs ((mem_affineSpan_pair_iff_areaForm_eq_zero hpq).mpr h0)
  simp only [hno0, false_or]
  refine ⟨fun ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩ ↦ ⟨s₁, hs₁, s₂, hs₂, mul_neg_of_pos_of_neg h1 h2⟩,
    fun ⟨s₁, hs₁, s₂, hs₂, hmul⟩ ↦ ?_⟩
  rcases mul_neg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩, ⟨⟨s₂, hs₂, h2⟩, ⟨s₁, hs₁, h1⟩⟩]

end LineMeetsConvexHull

/-! ### 2. Avoidance Defect, Affine Equivariance, and Order-Type Sign Invariance -/

section AvoidanceDefect

/-- The **avoidance defect** $t(A, B)$ of two finite planar point sets `A` and `B`: the number of
unordered pairs `{a₁, a₂} ⊆ A` whose spanned line meets `convexHull ℝ B` plus the number of
unordered pairs `{b₁, b₂} ⊆ B` whose spanned line meets `convexHull ℝ A`. -/
noncomputable def avoidanceDefect (A B : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (@Finset.filter _ (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b B)
    (Classical.decPred _) (A.powersetCard 2)).card +
  (@Finset.filter _ (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b A)
    (Classical.decPred _) (B.powersetCard 2)).card

/-- Definitional expansion of `PaperLib.EuclideanGeometry.avoidanceDefect`. -/
theorem avoidanceDefect_def (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    avoidanceDefect A B =
      (@Finset.filter _ (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b B)
        (Classical.decPred _) (A.powersetCard 2)).card +
      (@Finset.filter _ (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b A)
        (Classical.decPred _) (B.powersetCard 2)).card := by rfl

/-- Symmetry of `PaperLib.EuclideanGeometry.avoidanceDefect`. -/
theorem avoidanceDefect_comm (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    avoidanceDefect A B = avoidanceDefect B A := by
  rw [avoidanceDefect_def, avoidanceDefect_def, add_comm]

private lemma finset_pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha := Finset.ext_iff.mp h a; have hb := Finset.ext_iff.mp h b
    have hc := Finset.ext_iff.mp h c; have hd := Finset.ext_iff.mp h d
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_iff,
      iff_true] at ha hb hc hd; aesop
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact Finset.pair_comm a b]

private lemma card_filter_powersetCard_two_map_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (emb : α ↪ β) (P : β → β → Prop)
    [DecidablePred fun s : Finset β ↦ ∃ a b, s = {a, b} ∧ P a b]
    [DecidablePred fun t : Finset α ↦ ∃ x y : α, t = {x, y} ∧ P (emb x) (emb y)] :
    ((S.map emb).powersetCard 2 |>.filter fun s ↦ ∃ a b, s = {a, b} ∧ P a b).card =
      (S.powersetCard 2 |>.filter fun t ↦ ∃ x y : α, t = {x, y} ∧ P (emb x) (emb y)).card := by
  rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
  congr 1; refine Finset.filter_congr fun t ht ↦ ?_
  have hcard : t.card = 2 := (Finset.mem_powersetCard.mp ht).2; constructor
  · rintro ⟨a, b, hab, hPab⟩; obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases finset_pair_eq_pair_iff.mp (by simpa [Finset.mapEmbedding_apply] using hab :
        ({emb x, emb y} : Finset β) = {a, b}) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨x, y, rfl, hPab⟩, ⟨y, x, Finset.pair_comm x y, hPab⟩]
  · rintro ⟨x, y, rfl, hPxy⟩; exact ⟨emb x, emb y, by simp [Finset.mapEmbedding_apply], hPxy⟩

private lemma card_filter_powersetCard_two_eq
    {A A' : Finset (EuclideanSpace ℝ (Fin 2))} (eA : A ≃ A')
    {P P' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop}
    [DecidablePred fun s : Finset (EuclideanSpace ℝ (Fin 2)) ↦ ∃ a b, s = {a, b} ∧ P a b]
    [DecidablePred fun s' : Finset (EuclideanSpace ℝ (Fin 2)) ↦ ∃ a' b', s' = {a', b'} ∧ P' a' b']
    (hP : ∀ x y : A, x ≠ y → (P x.val y.val ↔ P' (eA x).val (eA y).val)) :
    (A.powersetCard 2 |>.filter fun s ↦ ∃ a b, s = {a, b} ∧ P a b).card =
      (A'.powersetCard 2 |>.filter fun s' ↦ ∃ a' b', s' = {a', b'} ∧ P' a' b').card := by
  classical
  let embA : A ↪ EuclideanSpace ℝ (Fin 2) := ⟨Subtype.val, Subtype.val_injective⟩
  let embA' : A ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x ↦ (eA x).val, Subtype.val_injective.comp eA.injective⟩
  have hA : A = A.attach.map embA := by
    ext x; exact ⟨fun hx ↦ Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
      fun h ↦ by rcases Finset.mem_map.mp h with ⟨⟨y, hy⟩, -, rfl⟩; exact hy⟩
  have hA' : A' = A.attach.map embA' := by
    ext y; exact ⟨fun hy ↦ Finset.mem_map.mpr ⟨eA.symm ⟨y, hy⟩, Finset.mem_attach _ _,
      by simp [embA']⟩, fun h ↦ by rcases Finset.mem_map.mp h with ⟨x, -, rfl⟩; exact
          (eA x).property⟩
  conv_lhs => rw [hA, card_filter_powersetCard_two_map_eq]
  conv_rhs => rw [hA', card_filter_powersetCard_two_map_eq]
  congr 1; refine Finset.filter_congr fun t ht ↦ ?_
  have hcard : t.card = 2 := (Finset.mem_powersetCard.mp ht).2
  constructor <;> rintro ⟨x, y, rfl, h⟩ <;>
    have hxy : x ≠ y := fun heq ↦ by subst heq; simp at hcard
  exacts [⟨x, y, rfl, (hP x y hxy).mp h⟩, ⟨x, y, rfl, (hP x y hxy).mpr h⟩]

private noncomputable def subtypeEquivMap {α : Type*} (f : α ↪ α) (S : Finset α) : S ≃ S.map f :=
  { toFun := fun x ↦ ⟨f x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
    invFun := fun y ↦ ⟨(Finset.mem_map.mp y.property).choose,
        (Finset.mem_map.mp y.property).choose_spec.1⟩
    left_inv := fun x ↦ Subtype.ext (f.injective
      (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩)).choose_spec.2)
    right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.property).choose_spec.2 }

/-- Affine-equivariance of `PaperLib.EuclideanGeometry.avoidanceDefect`: every affine equivalence
`T` of `EuclideanSpace ℝ (Fin 2)` preserves `avoidanceDefect A B`. -/
theorem avoidanceDefect_map_affineEquiv
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    avoidanceDefect (A.map T.toEquiv.toEmbedding) (B.map T.toEquiv.toEmbedding) =
      avoidanceDefect A B := by
  classical
  rw [avoidanceDefect_def, avoidanceDefect_def]
  exact congrArg₂ (· + ·)
    (card_filter_powersetCard_two_eq (subtypeEquivMap T.toEquiv.toEmbedding A)
      (P := fun x y ↦ lineMeetsConvexHull x y B)
      (P' := fun x' y' ↦ lineMeetsConvexHull x' y' (B.map T.toEquiv.toEmbedding))
      fun x y _ ↦ (lineMeetsConvexHull_map_affineEquiv_iff T x.val y.val B).symm).symm
    (card_filter_powersetCard_two_eq (subtypeEquivMap T.toEquiv.toEmbedding B)
      (P := fun x y ↦ lineMeetsConvexHull x y A)
      (P' := fun x' y' ↦ lineMeetsConvexHull x' y' (A.map T.toEquiv.toEmbedding))
      fun x y _ ↦ (lineMeetsConvexHull_map_affineEquiv_iff T x.val y.val A).symm).symm

private lemma real_sign_eq_imp_trichotomy {r s : ℝ} (h : Real.sign r = Real.sign s) :
    (r = 0 ↔ s = 0) ∧ (0 < r ↔ 0 < s) ∧ (r < 0 ↔ s < 0) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [hr, hs, hr.ne, hs.ne, hr.not_gt, hs.not_gt]
  · rw [Real.sign_of_neg hr, Real.sign_zero] at h; linarith
  · rw [Real.sign_of_neg hr, Real.sign_of_pos hs] at h; linarith
  · rw [Real.sign_zero, Real.sign_of_neg hs] at h; linarith
  · simp
  · rw [Real.sign_zero, Real.sign_of_pos hs] at h; linarith
  · rw [Real.sign_of_pos hr, Real.sign_of_neg hs] at h; linarith
  · rw [Real.sign_of_pos hr, Real.sign_zero] at h; linarith
  · simp [hr, hs, hr.ne', hs.ne', not_lt_of_gt hr, not_lt_of_gt hs]

private lemma lineMeetsConvexHull_congr_equiv
    {B B' : Finset (EuclideanSpace ℝ (Fin 2))} (eB : B ≃ B')
    {p₁ p₂ q₁ q₂ : EuclideanSpace ℝ (Fin 2)} (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂)
    (hsign : ∀ b : B,
      Real.sign (stdPlaneOrientation.areaForm (p₂ -ᵥ p₁) ((b : EuclideanSpace ℝ (Fin 2)) -ᵥ p₁)) =
        Real.sign (stdPlaneOrientation.areaForm (q₂ -ᵥ q₁)
          ((eB b : EuclideanSpace ℝ (Fin 2)) -ᵥ q₁))) :
    lineMeetsConvexHull p₁ p₂ B ↔ lineMeetsConvexHull q₁ q₂ B' := by
  rw [lineMeetsConvexHull_iff_areaForm_signs hp B, lineMeetsConvexHull_iff_areaForm_signs hq B']
  have hiff (P : ℝ → Prop) (hP : ∀ r s, Real.sign r = Real.sign s → (P r ↔ P s)) :
      (∃ b ∈ B, P (stdPlaneOrientation.areaForm (p₂ -ᵥ p₁) (b -ᵥ p₁))) ↔
        (∃ b' ∈ B', P (stdPlaneOrientation.areaForm (q₂ -ᵥ q₁) (b' -ᵥ q₁))) :=
    ⟨fun ⟨b, hb, hPb⟩ ↦ ⟨(eB ⟨b, hb⟩).val, (eB ⟨b, hb⟩).property, (hP _ _ (hsign ⟨b, hb⟩)).mp hPb⟩,
     fun ⟨b', hb', hPb'⟩ ↦ ⟨(eB.symm ⟨b', hb'⟩).val, (eB.symm ⟨b', hb'⟩).property,
       (hP _ _ (hsign (eB.symm ⟨b', hb'⟩))).mpr (by simpa using hPb')⟩⟩
  rw [hiff (· = 0) (fun _ _ h ↦ (real_sign_eq_imp_trichotomy h).1),
    hiff (0 < ·) (fun _ _ h ↦ (real_sign_eq_imp_trichotomy h).2.1),
    hiff (· < 0) (fun _ _ h ↦ (real_sign_eq_imp_trichotomy h).2.2)]

/-- Any pair of bijections `eA : A ≃ A'` and `eB : B ≃ B'` preserving all triple
`stdPlaneOrientation.areaForm` signs across `(A, B)` preserves
`PaperLib.EuclideanGeometry.avoidanceDefect`. -/
theorem avoidanceDefect_eq_of_same_areaForm_sign
    {A B A' B' : Finset (EuclideanSpace ℝ (Fin 2))} (eA : A ≃ A') (eB : B ≃ B')
    (hAB : ∀ a₁ a₂ : A, ∀ b : B,
      Real.sign (stdPlaneOrientation.areaForm ((a₂ : EuclideanSpace ℝ (Fin 2)) -ᵥ a₁)
          ((b : EuclideanSpace ℝ (Fin 2)) -ᵥ a₁)) =
        Real.sign (stdPlaneOrientation.areaForm
          ((eA a₂ : EuclideanSpace ℝ (Fin 2)) -ᵥ eA a₁)
          ((eB b : EuclideanSpace ℝ (Fin 2)) -ᵥ eA a₁)))
    (hBA : ∀ b₁ b₂ : B, ∀ a : A,
      Real.sign (stdPlaneOrientation.areaForm ((b₂ : EuclideanSpace ℝ (Fin 2)) -ᵥ b₁)
          ((a : EuclideanSpace ℝ (Fin 2)) -ᵥ b₁)) =
        Real.sign (stdPlaneOrientation.areaForm
          ((eB b₂ : EuclideanSpace ℝ (Fin 2)) -ᵥ eB b₁)
          ((eA a : EuclideanSpace ℝ (Fin 2)) -ᵥ eB b₁))) :
    avoidanceDefect A B = avoidanceDefect A' B' := by
  classical
  rw [avoidanceDefect_def, avoidanceDefect_def]
  exact congrArg₂ (· + ·)
    (card_filter_powersetCard_two_eq eA
      (P := fun x y ↦ lineMeetsConvexHull x y B) (P' := fun x' y' ↦ lineMeetsConvexHull x' y' B')
      fun a₁ a₂ hne ↦ lineMeetsConvexHull_congr_equiv eB
        (fun h ↦ hne (Subtype.ext h)) (fun h ↦ hne (eA.injective (Subtype.ext h))) (hAB a₁ a₂))
    (card_filter_powersetCard_two_eq eB
      (P := fun x y ↦ lineMeetsConvexHull x y A) (P' := fun x' y' ↦ lineMeetsConvexHull x' y' A')
      fun b₁ b₂ hne ↦ lineMeetsConvexHull_congr_equiv eA
        (fun h ↦ hne (Subtype.ext h)) (fun h ↦ hne (eB.injective (Subtype.ext h))) (hBA b₁ b₂))

/-- Any embedding `f : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2)` preserving all
triple `stdPlaneOrientation.areaForm` signs on `A ∪ B` preserves `avoidanceDefect A B`. -/
theorem avoidanceDefect_map_eq_of_same_areaForm_sign
    (f : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2))
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hsign : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ∀ z ∈ A ∪ B,
      Real.sign (stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x)) =
        Real.sign (stdPlaneOrientation.areaForm (f y -ᵥ f x) (f z -ᵥ f x))) :
    avoidanceDefect (A.map f) (B.map f) = avoidanceDefect A B := by
  classical
  refine (avoidanceDefect_eq_of_same_areaForm_sign (subtypeEquivMap f A)
    (subtypeEquivMap f B) ?_ ?_).symm
  · intro a₁ a₂ b; exact hsign a₁.val (Finset.mem_union_left B a₁.property)
      a₂.val (Finset.mem_union_left B a₂.property) b.val (Finset.mem_union_right A b.property)
  · intro b₁ b₂ a; exact hsign b₁.val (Finset.mem_union_right A b₁.property)
      b₂.val (Finset.mem_union_right A b₂.property) a.val (Finset.mem_union_left B a.property)

end AvoidanceDefect

/-! ### 3. Left-of-Line Strict Partial Order Characterization -/

section LeftOfLineOrder

/-- Strict left-of-line orientation relation relative to a finite reference set `B`:
`a₁ <_{B} a₂` holds when `a₁ ≠ a₂` and every point `b ∈ B` lies strictly to the left of the
directed line from `a₁` to `a₂`. -/
def leftOfLineOrder (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  a₁ ≠ a₂ ∧ ∀ b ∈ B, 0 < stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (b -ᵥ a₁)

/-- Definitional expansion of `PaperLib.EuclideanGeometry.leftOfLineOrder`. -/
theorem leftOfLineOrder_def (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    leftOfLineOrder B a₁ a₂ ↔
      a₁ ≠ a₂ ∧ ∀ b ∈ B, 0 < stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (b -ᵥ a₁) := Iff.rfl

/-- Characterization of `PaperLib.EuclideanGeometry.leftOfLineOrder`. -/
@[grind =]
theorem leftOfLineOrder_iff {B : Finset (EuclideanSpace ℝ (Fin 2))}
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} :
    leftOfLineOrder B a₁ a₂ ↔
      a₁ ≠ a₂ ∧ ∀ b ∈ B, 0 < stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (b -ᵥ a₁) := Iff.rfl

/-- `PaperLib.EuclideanGeometry.leftOfLineOrder B` is irreflexive. -/
theorem leftOfLineOrder_irrefl (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) : ¬ leftOfLineOrder B a a := fun h ↦ h.1 rfl

private lemma areaForm_swap_endpoints (a₁ a₂ b : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (a₁ -ᵥ a₂) (b -ᵥ a₂) =
      -stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (b -ᵥ a₁) := by
  simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring

/-- When `B` is nonempty, `PaperLib.EuclideanGeometry.leftOfLineOrder B` is asymmetric. -/
theorem leftOfLineOrder_asymm {B : Finset (EuclideanSpace ℝ (Fin 2))} (hB : B.Nonempty)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (h12 : leftOfLineOrder B a₁ a₂) :
    ¬ leftOfLineOrder B a₂ a₁ := fun h21 ↦ by
  rcases hB with ⟨b, hb⟩; linarith [h12.2 b hb, h21.2 b hb, areaForm_swap_endpoints a₁ a₂ b]

private lemma plucker_barycentric_identity (a₁ a₂ a₃ b : EuclideanSpace ℝ (Fin 2)) :
    let u₁ := stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (b -ᵥ a₁)
    let u₂ := stdPlaneOrientation.areaForm (a₃ -ᵥ a₂) (b -ᵥ a₂)
    let u₃ := -stdPlaneOrientation.areaForm (a₃ -ᵥ a₁) (b -ᵥ a₁)
    u₂ • a₁ + u₃ • a₂ + u₁ • a₃ = (u₁ + u₂ + u₃) • b := by
  ext i; fin_cases i <;>
    (simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
       PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring)

/-- For separated point sets `A, B` with `B` nonempty,
`PaperLib.EuclideanGeometry.leftOfLineOrder B` is transitive on `A`. -/
theorem leftOfLineOrder_trans {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsep : AreSeparatedSets A B) (hB : B.Nonempty)
    {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (h12 : leftOfLineOrder B a₁ a₂) (h23 : leftOfLineOrder B a₂ a₃) :
    leftOfLineOrder B a₁ a₃ := by
  refine ⟨fun heq ↦ leftOfLineOrder_asymm hB h12 (heq ▸ h23), fun b hb ↦ ?_⟩
  by_contra hle; push Not at hle
  set u₁ := stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (b -ᵥ a₁)
  set u₂ := stdPlaneOrientation.areaForm (a₃ -ᵥ a₂) (b -ᵥ a₂)
  set u₃ := -stdPlaneOrientation.areaForm (a₃ -ᵥ a₁) (b -ᵥ a₁)
  have hu₁ : 0 < u₁ := h12.2 b hb; have hu₂ : 0 < u₂ := h23.2 b hb
  have hu₃ : 0 ≤ u₃ := neg_nonneg.mpr hle
  set s := u₂ + u₃; set Δ : ℝ := u₁ + u₂ + u₃
  have hs : 0 < s := by positivity
  have hΔ : 0 < Δ := by positivity
  have hcA := convex_convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2)))
  have h12_mem := hcA
    (subset_convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr ha₁))
    (subset_convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr ha₂))
    (div_nonneg hu₂.le hs.le) (div_nonneg hu₃ hs.le) (by dsimp [s]; field_simp)
  have hb_eq : (s / Δ) • ((u₂ / s) • a₁ + (u₃ / s) • a₂) + (u₁ / Δ) • a₃ = b := by
    refine smul_right_injective _ hΔ.ne' ?_; dsimp only
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hΔ.ne', smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne', smul_smul, mul_div_cancel₀ _ hΔ.ne']
    exact plucker_barycentric_identity a₁ a₂ a₃ b
  have hbA : b ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    hb_eq ▸ hcA h12_mem
      (subset_convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr ha₃))
      (div_nonneg hs.le hΔ.le) (div_nonneg hu₁.le hΔ.le) (by dsimp [s, Δ]; field_simp; ring)
  exact Set.disjoint_left.mp hsep hbA
    (subset_convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr hb))

/-- For separated finite sets `A, B` with `B` nonempty,
`PaperLib.EuclideanGeometry.leftOfLineOrder B` restricts to a strict partial order
(`IsStrictOrder`) on `A`. -/
theorem isStrictOrder_leftOfLineOrder {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsep : AreSeparatedSets A B) (hB : B.Nonempty) :
    IsStrictOrder A (fun x y ↦ leftOfLineOrder B x.val y.val) where
  irrefl x := leftOfLineOrder_irrefl B x.val
  trans _ _ _ h12 h23 := leftOfLineOrder_trans hsep hB (by simp) (by simp) (by simp) h12 h23

/-- For distinct points `a₁ ≠ a₂`, incomparability under
`PaperLib.EuclideanGeometry.leftOfLineOrder B` is equivalent to
`PaperLib.EuclideanGeometry.lineMeetsConvexHull a₁ a₂ B`. -/
theorem leftOfLineOrder_incomparable_iff_lineMeetsConvexHull
    {B : Finset (EuclideanSpace ℝ (Fin 2))} {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : a₁ ≠ a₂) :
    (¬ leftOfLineOrder B a₁ a₂ ∧ ¬ leftOfLineOrder B a₂ a₁) ↔
      lineMeetsConvexHull a₁ a₂ B := by
  rw [lineMeetsConvexHull_iff_areaForm_signs hne B, leftOfLineOrder_iff, leftOfLineOrder_iff]
  simp only [hne, hne.symm, ne_eq, not_false_eq_true, true_and, not_forall, not_lt]; constructor
  · rintro ⟨⟨b₁, hb₁, hle⟩, ⟨b₂, hb₂, hge⟩⟩
    have hge' : 0 ≤ stdPlaneOrientation.areaForm (a₂ -ᵥ a₁) (b₂ -ᵥ a₁) := by
      linarith [areaForm_swap_endpoints a₁ a₂ b₂]
    rcases eq_or_lt_of_le hle with heq1 | hlt1; · exact Or.inl ⟨b₁, hb₁, heq1⟩
    rcases eq_or_lt_of_le hge' with heq2 | hlt2
    exacts [Or.inl ⟨b₂, hb₂, heq2.symm⟩, Or.inr ⟨⟨b₂, hb₂, hlt2⟩, ⟨b₁, hb₁, hlt1⟩⟩]
  · rintro (⟨b, hb, h0⟩ | ⟨⟨b₂, hb₂, hgt⟩, ⟨b₁, hb₁, hlt⟩⟩)
    · exact ⟨⟨b, hb, h0.le⟩, ⟨b, hb, by rw [areaForm_swap_endpoints, h0, neg_zero]⟩⟩
    · exact ⟨⟨b₁, hb₁, hlt.le⟩, ⟨b₂, hb₂, by linarith [areaForm_swap_endpoints a₁ a₂ b₂]⟩⟩

/-- **Partial-order characterization of avoidance defect**: `avoidanceDefect A B` equals the
number of unordered incomparable pairs of `A` under `leftOfLineOrder B` plus the number of
unordered incomparable pairs of `B` under `leftOfLineOrder A`. -/
theorem avoidanceDefect_eq_card_incomparable
    (A B : Finset (EuclideanSpace ℝ (Fin 2))) :
    avoidanceDefect A B =
      (@Finset.filter _ (fun s ↦
          ∃ a₁ a₂, s = {a₁, a₂} ∧ ¬ leftOfLineOrder B a₁ a₂ ∧ ¬ leftOfLineOrder B a₂ a₁)
        (Classical.decPred _) (A.powersetCard 2)).card +
      (@Finset.filter _ (fun s ↦
          ∃ b₁ b₂, s = {b₁, b₂} ∧ ¬ leftOfLineOrder A b₁ b₂ ∧ ¬ leftOfLineOrder A b₂ b₁)
        (Classical.decPred _) (B.powersetCard 2)).card := by
  rw [avoidanceDefect_def]
  refine congrArg₂ (· + ·)
    (congrArg Finset.card (Finset.ext fun s ↦ ?_))
    (congrArg Finset.card (Finset.ext fun s ↦ ?_))
  all_goals
    simp only [Finset.mem_filter]
    refine and_congr_right fun hs ↦ ?_
    have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    constructor <;> rintro ⟨x₁, x₂, rfl, h⟩ <;>
    have hne : x₁ ≠ x₂ := fun heq ↦ by subst heq; simp at hcard
  · exact ⟨x₁, x₂, rfl, (leftOfLineOrder_incomparable_iff_lineMeetsConvexHull hne).mpr h⟩
  · exact ⟨x₁, x₂, rfl, (leftOfLineOrder_incomparable_iff_lineMeetsConvexHull hne).mp h⟩
  · exact ⟨x₁, x₂, rfl, (leftOfLineOrder_incomparable_iff_lineMeetsConvexHull hne).mpr h⟩
  · exact ⟨x₁, x₂, rfl, (leftOfLineOrder_incomparable_iff_lineMeetsConvexHull hne).mp h⟩

end LeftOfLineOrder

end PaperLib.EuclideanGeometry

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.EuclideanGeometry PaperLib.EuclideanGeometry
open scoped _root_.EuclideanGeometry

/-! ### 4. Bipartite Edge-Density Subsampling and Vertical-Slab Extraction -/

section BipartiteSubsampling

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∈ S) {m : ℕ} (hm : 1 ≤ m) :
    (S.powersetCard m |>.filter fun T ↦ x ∈ T).card = Nat.choose (S.card - 1) (m - 1) := by
  have himg : (S.powersetCard m |>.filter fun T ↦ x ∈ T) =
      ((S.erase x).powersetCard (m - 1)).image (insert x) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    refine ⟨fun ⟨⟨_, hTcard⟩, hxT⟩ ↦ ⟨T.erase x, ⟨Finset.erase_subset_erase x ‹_›, by
      rw [Finset.card_erase_of_mem hxT, hTcard]⟩, Finset.insert_erase hxT⟩, ?_⟩
    rintro ⟨T₀, ⟨hT₀S, hT₀card⟩, rfl⟩
    have hxT₀ : x ∉ T₀ := fun h ↦ Finset.notMem_erase x S (hT₀S h)
    exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hx, hT₀S.trans (Finset.erase_subset x S)⟩, by
      rw [Finset.card_insert_of_notMem hxT₀, hT₀card, Nat.sub_add_cancel hm]⟩,
      Finset.mem_insert_self x T₀⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  intro T₁ hT₁ T₂ hT₂ heq
  have hx₁ : x ∉ T₁ := fun h ↦ Finset.notMem_erase x S ((Finset.mem_powersetCard.mp hT₁).1 h)
  have hx₂ : x ∉ T₂ := fun h ↦ Finset.notMem_erase x S ((Finset.mem_powersetCard.mp hT₂).1 h)
  simpa only [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using congrArg (·.erase x) heq

/-- **Bipartite edge-density subsampling**: if `U, W : Finset V` satisfy `m ≤ U.card`,
`m ≤ W.card`, and edge density at least `c` across `U ×ˢ W`, then there exist subsets `U' ⊆ U`
and `W' ⊆ W` of exact cardinality `m` with at least `c * m^2` crossing edges. -/
theorem exists_bipartite_subset_edge_density_ge
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W : Finset V} {m : ℕ} {c : ℝ} (hmU : m ≤ U.card) (hmW : m ≤ W.card)
    (hc : c * ((U.card : ℝ) * (W.card : ℝ)) ≤
      (((U ×ˢ W).filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ)) :
    ∃ U' ⊆ U, ∃ W' ⊆ W, U'.card = m ∧ W'.card = m ∧
      c * (m : ℝ) ^ 2 ≤ (((U' ×ˢ W').filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, Finset.empty_subset U, ∅, Finset.empty_subset W, rfl, rfl, by simp⟩
  have hm1 : 1 ≤ m := hm
  let E := (U ×ˢ W).filter (fun e : V × V ↦ G.Adj e.1 e.2)
  let f : Finset V × Finset V → ℕ :=
    fun p ↦ ((p.1 ×ˢ p.2).filter (fun e : V × V ↦ G.Adj e.1 e.2)).card
  let P : Finset (Finset V × Finset V) := U.powersetCard m ×ˢ W.powersetCard m
  have hsum : ∑ p ∈ P, f p =
      E.card * Nat.choose (U.card - 1) (m - 1) * Nat.choose (W.card - 1) (m - 1) := by
    have hstep : ∀ p ∈ P, f p = ∑ e ∈ E, (if e.1 ∈ p.1 ∧ e.2 ∈ p.2 then (1 : ℕ) else 0) := by
      intro p hp
      have hpU := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).1
      have hpW := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).1
      have hsub : (p.1 ×ˢ p.2).filter (fun e : V × V ↦ G.Adj e.1 e.2) =
          E.filter (fun e : V × V ↦ e.1 ∈ p.1 ∧ e.2 ∈ p.2) := by
        ext e; simp only [E, Finset.mem_filter, Finset.mem_product]; tauto
      dsimp only [f]; rw [hsub, Finset.card_filter]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun e he ↦ ?_).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_assoc])
    have hprod : (P.filter fun p ↦ e.1 ∈ p.1 ∧ e.2 ∈ p.2) =
        (U.powersetCard m |>.filter fun U' ↦ e.1 ∈ U') ×ˢ
          (W.powersetCard m |>.filter fun W' ↦ e.2 ∈ W') := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_product]; tauto
    rw [← Finset.card_filter, hprod, Finset.card_product,
      card_powersetCard_filter_mem (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1 hm1,
      card_powersetCard_filter_mem (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2 hm1]
  obtain ⟨⟨U', W'⟩, hUW', hmax⟩ := P.exists_max_image f
    ((Finset.powersetCard_nonempty.mpr hmU).product (Finset.powersetCard_nonempty.mpr hmW))
  obtain ⟨hU'U, hU'm⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hUW').1
  obtain ⟨hW'W, hW'm⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hUW').2
  refine ⟨U', hU'U, W', hW'W, hU'm, hW'm, ?_⟩
  have hch (S : Finset V) (hmS : m ≤ S.card) :
      (S.card : ℝ) * Nat.choose (S.card - 1) (m - 1) = m * Nat.choose S.card m := by
    exact_mod_cast (by
      have := Nat.add_one_mul_choose_eq (S.card - 1) (m - 1)
      rw [Nat.sub_add_cancel (hm1.trans hmS), Nat.sub_add_cancel hm1] at this; simpa [mul_comm] :
      S.card * Nat.choose (S.card - 1) (m - 1) = m * Nat.choose S.card m)
  have hpos_ch : (0 : ℝ) < (Nat.choose U.card m * Nat.choose W.card m : ℝ) := by
    have := Nat.choose_pos hmU; have := Nat.choose_pos hmW; positivity
  have hle_real : (E.card : ℝ) * Nat.choose (U.card - 1) (m - 1) *
      Nat.choose (W.card - 1) (m - 1) ≤
      (Nat.choose U.card m : ℝ) * Nat.choose W.card m * f (U', W') := by
    exact_mod_cast (by
      rw [← hsum, ← (by simp [P, Finset.card_product, Finset.card_powersetCard] :
        P.card = Nat.choose U.card m * Nat.choose W.card m)]
      exact (Finset.sum_le_sum fun p hp ↦ hmax p hp).trans
        (by rw [Finset.sum_const, smul_eq_mul]) :
      E.card * Nat.choose (U.card - 1) (m - 1) * Nat.choose (W.card - 1) (m - 1) ≤
        Nat.choose U.card m * Nat.choose W.card m * f (U', W'))
  have hmul := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤
    (Nat.choose (U.card - 1) (m - 1) : ℝ) * Nat.choose (W.card - 1) (m - 1) by positivity)
  have hEq : c * (m : ℝ) ^ 2 * ((Nat.choose U.card m : ℝ) * Nat.choose W.card m) =
      (c * ((U.card : ℝ) * W.card)) *
        ((Nat.choose (U.card - 1) (m - 1) : ℝ) * Nat.choose (W.card - 1) (m - 1)) := by
    calc _ = c * (((m : ℝ) * Nat.choose U.card m) * ((m : ℝ) * Nat.choose W.card m)) := by ring
      _ = _ := by rw [← hch U hmU, ← hch W hmW]; ring
  exact le_of_mul_le_mul_right (by linarith) hpos_ch

end BipartiteSubsampling

section VerticalSlabExtraction

private noncomputable def planeRotation (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a : ℝ := (1 - t ^ 2) / (1 + t ^ 2); let b : ℝ := 2 * t / (1 + t ^ 2)
  have hdenom : 1 + t ^ 2 ≠ 0 := by positivity
  have hab : a ^ 2 + b ^ 2 = 1 := by dsimp [a, b]; field_simp; ring
  { toFun := fun z ↦ !₂[a * z 0 + b * z 1, -b * z 0 + a * z 1]
    invFun := fun w ↦ !₂[a * w 0 - b * w 1, b * w 0 + a * w 1]
    left_inv := fun z ↦ by
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        first | linear_combination z 0 * hab | linear_combination z 1 * hab
    right_inv := fun w ↦ by
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        first | linear_combination w 0 * hab | linear_combination w 1 * hab
    map_add' := fun z w ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp <;> ring
    norm_map' := fun z ↦ by
      change ‖(!₂[a * z 0 + b * z 1, -b * z 0 + a * z 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine congrArg Real.sqrt ?_
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * hab }

private lemma card_quadratic_roots_le_two (dx dy : ℝ) (hxy : dx ≠ 0 ∨ dy ≠ 0) (M : ℕ) :
    ((Finset.range M).filter fun t : ℕ ↦
      (1 - (t : ℝ) ^ 2) * dx + 2 * (t : ℝ) * dy = 0).card ≤ 2 := by
  by_contra hgt
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
  have hlin {t : ℕ} (ht : (1 - (t : ℝ) ^ 2) * dx + 2 * (t : ℝ) * dy = 0) (hne : t₁ ≠ t) :
      -((t₁ : ℝ) + t) * dx + 2 * dy = 0 := (mul_eq_zero.mp (by
    linear_combination (Finset.mem_filter.mp ht₁).2 - ht :
      ((t₁ : ℝ) - t) * (-((t₁ : ℝ) + t) * dx + 2 * dy) = 0)).resolve_left
    (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
  have hl12 := hlin (Finset.mem_filter.mp ht₂).2 h12
  have hl13 := hlin (Finset.mem_filter.mp ht₃).2 h13
  have hdx : dx = 0 := (mul_eq_zero.mp
    (by linear_combination hl12 - hl13 : ((t₃ : ℝ) - t₂) * dx = 0)).resolve_left
    (sub_ne_zero.mpr (Nat.cast_injective.ne h23.symm))
  have hdy : dy = 0 := by rw [hdx] at hl12; linarith
  rcases hxy with h | h <;> contradiction

/-- **Rotation into distinct first coordinates**: any finite planar configuration `p` in general
position can be rotated by a linear isometry equivalence `T` so that `T ∘ p` remains in general
position and all first coordinates `(T (p v)) 0` are pairwise distinct. -/
theorem exists_rotation_distinct_first_coord {V : Type*} [Finite V]
    (p : V → EuclideanSpace ℝ (Fin 2)) (hp : EuclideanSpace.InGeneralPosition p) :
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      EuclideanSpace.InGeneralPosition (T ∘ p) ∧
      Function.Injective (fun v ↦ (T (p v)) 0) := by
  classical
  cases nonempty_fintype V
  have hp_inj : Function.Injective p := hp.injective (by decide)
  let M : ℕ := 2 * (Fintype.card V) ^ 2 + 1
  let badPair : V × V → Finset ℕ := fun q ↦
    if q.1 = q.2 then ∅ else (Finset.range M).filter fun t : ℕ ↦
      (1 - (t : ℝ) ^ 2) * (p q.1 0 - p q.2 0) + 2 * (t : ℝ) * (p q.1 1 - p q.2 1) = 0
  let badAll : Finset ℕ := (Finset.univ : Finset (V × V)).biUnion badPair
  have hbad_card : badAll.card ≤ 2 * (Fintype.card V) ^ 2 := calc
    badAll.card ≤ ∑ q : V × V, (badPair q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q : V × V, 2 := Finset.sum_le_sum fun q _ ↦ by
        dsimp [badPair]; split_ifs with hq
        · simp
        · refine card_quadratic_roots_le_two _ _ ?_ M
          by_contra hboth; push Not at hboth
          exact hp_inj.ne hq (by ext i; fin_cases i <;> exact sub_eq_zero.mp (by tauto))
    _ = 2 * (Fintype.card V) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]; ring
  have hlt : badAll.card < (Finset.range M).card := by
    rw [Finset.card_range]; exact hbad_card.trans_lt (Nat.lt_succ_self _)
  obtain ⟨t₀, ht₀_range, ht₀_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let T := planeRotation (t₀ : ℝ)
  refine ⟨T, fun s hs ↦ T.toLinearEquiv.toAffineEquiv.affineIndependent_iff.mpr (hp s hs),
    fun u v huv ↦ by_contra fun hne ↦ ?_⟩
  have hnot : t₀ ∉ badPair (u, v) := fun h ↦
    ht₀_notMem (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _, h⟩)
  dsimp [badPair] at hnot
  rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), Finset.mem_filter] at hnot
  apply hnot ⟨ht₀_range, ?_⟩
  have hdenom : (1 + (t₀ : ℝ) ^ 2) ≠ 0 := by positivity
  have h0 : T (p u) 0 - T (p v) 0 = 0 := sub_eq_zero.mpr huv
  change (((1 - (t₀ : ℝ) ^ 2) / (1 + (t₀ : ℝ) ^ 2)) * p u 0 +
      (2 * (t₀ : ℝ) / (1 + (t₀ : ℝ) ^ 2)) * p u 1) -
    (((1 - (t₀ : ℝ) ^ 2) / (1 + (t₀ : ℝ) ^ 2)) * p v 0 +
      (2 * (t₀ : ℝ) / (1 + (t₀ : ℝ) ^ 2)) * p v 1) = 0 at h0
  have hscaled := congrArg ((1 + (t₀ : ℝ) ^ 2) * ·) h0
  rw [mul_zero] at hscaled; field_simp at hscaled; linear_combination hscaled

private lemma delta_lt_half_of_dense {V : Type*} [Fintype V] (G : SimpleGraph V)
    [inst : Fintype G.edgeSet] {δ : ℝ} (hδ : 0 < δ)
    (hG : δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ))
    (hcard : (64 : ℝ) / δ ^ 2 ≤ (Fintype.card V : ℝ)) : δ < 1 / 2 := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hcard
  have hn1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn_pos
  have h2 : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
    rw [Subsingleton.elim inst G.fintypeEdgeSet]; exact G.sum_degrees_eq_twice_card_edges
  have hdeg : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [← h2]; exact (Finset.sum_le_sum fun v _ ↦
      Nat.le_pred_of_lt (G.degree_lt_card_verts v)).trans_eq (by simp)
  have hreal : (2 : ℝ) * G.edgeFinset.card < (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast (by
      rw [sq]; refine lt_of_le_of_lt hdeg ?_
      rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_lt (Nat.mul_pos hn1 hn1) hn1 :
      2 * G.edgeFinset.card < Fintype.card V ^ 2)
  exact lt_of_mul_lt_mul_right (by linarith :
    δ * (Fintype.card V : ℝ) ^ 2 < 1 / 2 * (Fintype.card V : ℝ) ^ 2) (by positivity)

private lemma card_upper_pairs (k : ℕ) :
    ((Finset.univ : Finset (Fin k × Fin k)).filter fun q ↦ q.1 < q.2).card = k * (k - 1) / 2 := by
  let upper := (Finset.univ : Finset (Fin k × Fin k)).filter fun q ↦ q.1 < q.2
  let lower := (Finset.univ : Finset (Fin k × Fin k)).filter fun q ↦ q.2 < q.1
  have hlow_eq : lower.card = upper.card := Finset.card_bij (fun q _ ↦ (q.2, q.1))
    (fun q hq ↦ by simpa [lower, upper] using (Finset.mem_filter.mp hq).2)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), by simpa [lower, upper] using (Finset.mem_filter.mp hq).2, rfl⟩)
  have hdiag : ((Finset.univ : Finset (Fin k × Fin k)).filter fun q ↦ q.1 = q.2).card = k := by
    have himg : (Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 = q.2) =
        Finset.univ.image fun i : Fin k ↦ (i, i) := by ext ⟨a, b⟩; simp
    rw [himg, Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1,
      Finset.card_univ, Fintype.card_fin]
  have hpart : (Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≠ q.2) = upper ∪ lower := by
    ext q; simp only [upper, lower, Finset.mem_filter, Finset.mem_univ, Finset.mem_union,
      true_and, ne_iff_lt_or_gt]
  have htot := Finset.card_filter_add_card_filter_not (fun q : Fin k × Fin k ↦ q.1 = q.2)
    (s := Finset.univ)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag, ← ne_eq] at htot
  have h2 : 2 * upper.card = k * (k - 1) := by
    have hu : (upper ∪ lower).card = 2 * upper.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2), hlow_eq, two_mul]
    rw [← hu, ← hpart, Nat.eq_sub_of_add_eq' htot, Nat.mul_sub_left_distrib, mul_one]
  rw [← h2, Nat.mul_div_right _ (by decide)]

private lemma two_mul_card_edgeFinset_le_slabs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [inst : Fintype G.edgeSet] [DecidableRel G.Adj] {k N : ℕ}
    (slab : Fin k → Finset V) (hslab : ∀ i, (slab i).card = N)
    (hdisj : Pairwise fun i j ↦ Disjoint (slab i) (slab j))
    (hn_rem : Fintype.card V - k * N ≤ k - 1) :
    2 * G.edgeFinset.card ≤ 2 * (k - 1) * Fintype.card V + k * N ^ 2 +
      2 * ∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun q ↦ q.1 < q.2),
        ((slab q.1 ×ˢ slab q.2).filter (fun e ↦ G.Adj e.1 e.2)).card := by
  classical
  let n := Fintype.card V
  let Uall : Finset V := (Finset.univ : Finset (Fin k)).biUnion slab
  let R : Finset V := Finset.univ \ Uall
  have hUall_card : Uall.card = k * N := by
    rw [Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ hdisj hne]; simp [hslab]
  have hR_card : R.card ≤ k - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hUall_card]
    exact hn_rem
  let eCross (i j : Fin k) : ℕ :=
    ((slab i ×ˢ slab j).filter (fun e : V × V ↦ G.Adj e.1 e.2)).card
  have heCross_symm (i j : Fin k) : eCross i j = eCross j i :=
    Finset.card_bij (fun e _ ↦ e.swap)
      (fun e he ↦ by simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
                     exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun e he ↦ by simp only [Finset.mem_filter, Finset.mem_product] at he
                     exact ⟨e.swap, Finset.mem_filter.mpr
                       ⟨Finset.mem_product.mpr ⟨he.1.2, he.1.1⟩, he.2.symm⟩, Prod.swap_swap e⟩)
  let offPairs := (Finset.univ : Finset (Fin k × Fin k)).filter fun q ↦ q.1 < q.2
  let Eall := (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)
  let ER := (R ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ R)
  let Ediag := (Finset.univ : Finset (Fin k)).biUnion fun i ↦ slab i ×ˢ slab i
  let Eoff₁ := offPairs.biUnion fun q ↦ (slab q.1 ×ˢ slab q.2).filter (fun e ↦ G.Adj e.1 e.2)
  let Eoff₂ := offPairs.biUnion fun q ↦ (slab q.2 ×ˢ slab q.1).filter (fun e ↦ G.Adj e.1 e.2)
  have hsub : Eall ⊆ ER ∪ Ediag ∪ (Eoff₁ ∪ Eoff₂) := by
    intro ⟨u, w⟩ he; have hadj : G.Adj u w := (Finset.mem_filter.mp he).2
    by_cases hu : u ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩)))
    by_cases hw : w ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, hw⟩)))
    obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp (by
      by_contra h; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨j, -, hwj⟩ := Finset.mem_biUnion.mp (by
      by_contra h; exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hui, hwj⟩, hadj⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_product.mpr ⟨hui, hwj⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(j, i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hui, hwj⟩, hadj⟩⟩))
  have hER : ER.card ≤ 2 * (k - 1) * n := calc
    ER.card ≤ (R ×ˢ Finset.univ).card + (Finset.univ ×ˢ R).card := Finset.card_union_le _ _
    _ ≤ (k - 1) * n + n * (k - 1) := by simp only [Finset.card_product, Finset.card_univ, n]; gcongr
    _ = 2 * (k - 1) * n := by ring
  have hEdiag : Ediag.card ≤ k * N ^ 2 :=
    (Finset.card_biUnion_le).trans_eq (by simp [hslab, sq])
  have hEoff₁ : Eoff₁.card ≤ ∑ q ∈ offPairs, eCross q.1 q.2 := Finset.card_biUnion_le
  have hEoff₂ : Eoff₂.card ≤ ∑ q ∈ offPairs, eCross q.1 q.2 :=
    (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl fun q _ ↦ heCross_symm q.2 q.1)
  have h2 : 2 * G.edgeFinset.card = Eall.card := by
    rw [Subsingleton.elim inst G.fintypeEdgeSet]; convert G.two_mul_card_edgeFinset
  calc 2 * G.edgeFinset.card = Eall.card := h2
    _ ≤ ER.card + Ediag.card + (Eoff₁.card + Eoff₂.card) :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (by gcongr; exacts [Finset.card_union_le _ _, Finset.card_union_le _ _]))
    _ ≤ 2 * (k - 1) * n + k * N ^ 2 + 2 * ∑ q ∈ offPairs, eCross q.1 q.2 := by linarith

/-- **Vertical-slab separated dense bipartite extraction (exact slab size)**: given a general
position geometric graph `(G, p)` on `V` with at least `δ * |V|^2` edges and `64 / δ^2 ≤ |V|`,
partitioning `V` after a generic rotation into `k = ⌈4 / δ⌉` vertical slabs of size `N = |V| / k`
yields two disjoint separated slabs `U, W` of size `N` with at least `(3 / 2) * δ * N^2` crossing
edges. -/
theorem exists_separated_bipartite_dense_of_card_ge_slab
    {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 2)) (hp : EuclideanSpace.InGeneralPosition p)
    {δ : ℝ} (hδ : 0 < δ)
    (hG : δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ))
    (hcard : (64 : ℝ) / δ ^ 2 ≤ (Fintype.card V : ℝ)) :
    let N := Fintype.card V / Nat.ceil (4 / δ)
    ∃ U W : Finset V, Disjoint U W ∧ U.card = N ∧ W.card = N ∧
      PaperLib.EuclideanGeometry.AreSeparatedSets (U.image p) (W.image p) ∧
      (3 / 2 : ℝ) * δ * (N : ℝ) ^ 2 ≤
        (((U ×ˢ W).filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ) := by
  classical
  dsimp only
  set n : ℕ := Fintype.card V; set k : ℕ := Nat.ceil (4 / δ); set N : ℕ := n / k
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_dense G hδ hG hcard
  have hk_ge_two : 2 ≤ k := by
    have : (8 : ℝ) < k := ((lt_div_iff₀ hδ).mpr (by linarith)).trans_le (Nat.le_ceil _)
    exact_mod_cast (by linarith : (2 : ℝ) ≤ k)
  have hk_pos : 0 < k := by omega
  obtain ⟨T, -, hx_inj⟩ := exists_rotation_distinct_first_coord p hp
  let x : V → ℝ := fun v ↦ (T (p v)) 0
  let iso : Fin n ≃o (Finset.univ.image x : Finset ℝ) :=
    (Finset.univ.image x).orderIsoOfFin
      (by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ])
  let orderV : Fin n → V := fun i ↦ (Finset.mem_image.mp (iso i).property).choose
  have horderV_mono : StrictMono (x ∘ orderV) := fun i j hij ↦ by
    dsimp [Function.comp]; rw [(Finset.mem_image.mp (iso i).property).choose_spec.2,
      (Finset.mem_image.mp (iso j).property).choose_spec.2]; exact iso.strictMono hij
  have hkN_le : k * N ≤ n := Nat.mul_div_le n k
  have hn_rem : n - k * N ≤ k - 1 := by
    rw [(Nat.div_add_mod n k).symm, Nat.add_sub_cancel_left]
    exact Nat.le_pred_of_lt (Nat.mod_lt n hk_pos)
  let slab : Fin k → Finset V := fun i ↦
    (Finset.univ : Finset (Fin N)).image fun j ↦ orderV ⟨i.val * N + j.val, by
      have : (i.val + 1) * N ≤ k * N := Nat.mul_le_mul_right N i.isLt
      have := j.isLt; nlinarith⟩
  have hslab_card (i : Fin k) : (slab i).card = N := by
    rw [Finset.card_image_of_injective, Finset.card_fin]
    intro j₁ j₂ heq
    exact Fin.ext (by simpa using congrArg Fin.val (horderV_mono.injective (congrArg x heq)))
  have hslab_lt {i₁ i₂ : Fin k} (hi₁₂ : i₁ < i₂) {u} (hu : u ∈ slab i₁) {w} (hw : w ∈ slab i₂) :
      x u < x w := by
    rcases Finset.mem_image.mp hu with ⟨j₁, -, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨j₂, -, rfl⟩
    have := Nat.mul_le_mul_right N hi₁₂; have := j₁.isLt
    exact horderV_mono (show i₁.val * N + j₁.val < i₂.val * N + j₂.val by nlinarith)
  have hslab_disj : Pairwise fun i₁ i₂ ↦ Disjoint (slab i₁) (slab i₂) := fun i₁ i₂ hne ↦
    (lt_or_gt_of_ne hne).elim
      (fun h ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ (hslab_lt h h1 h2).false)
      (fun h ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ (hslab_lt h h2 h1).false)
  let offPairs := (Finset.univ : Finset (Fin k × Fin k)).filter fun q ↦ q.1 < q.2
  let eCross (i j : Fin k) : ℕ :=
    ((slab i ×ˢ slab j).filter (fun e : V × V ↦ G.Adj e.1 e.2)).card
  have hoff_card : offPairs.card = k * (k - 1) / 2 := card_upper_pairs k
  have hoff_pos : 0 < offPairs.card := by
    rw [hoff_card]; exact Nat.div_pos (Nat.mul_le_mul hk_ge_two (Nat.sub_pos_of_lt hk_ge_two))
      (by decide)
  obtain ⟨⟨i₀, j₀⟩, hij₀_mem, hmax⟩ :=
    offPairs.exists_max_image (fun q ↦ eCross q.1 q.2) (Finset.card_pos.mp hoff_pos)
  have hij₀ : i₀ < j₀ := (Finset.mem_filter.mp hij₀_mem).2
  refine ⟨slab i₀, slab j₀, hslab_disj hij₀.ne, hslab_card i₀, hslab_card j₀, ?_, ?_⟩
  · have hsep_rot : AreSeparatedSets ((slab i₀).image (T ∘ p)) ((slab j₀).image (T ∘ p)) :=
      areSeparatedSets_of_first_coord_lt fun a ha b hb ↦ by
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩; exact hslab_lt hij₀ hu hw
    have himg (S : Finset V) :
        S.image (T ∘ p) = (S.image p).map T.toLinearEquiv.toAffineEquiv.toEquiv.toEmbedding := by
      ext y; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding,
        AffineEquiv.coe_toEquiv, LinearEquiv.coe_toAffineEquiv, Function.comp_apply]; aesop
    rwa [himg, himg, AreSeparatedSets.map_affineEquiv_iff] at hsep_rot
  · have hk1 : 1 ≤ k := by omega
    have h2_nat : 2 * offPairs.card = k * (k - 1) := by
      rw [hoff_card]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hoff_real : (offPairs.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have h2 : (2 : ℝ) * offPairs.card = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2_nat
      rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at h2; linarith
    have h2edges_r : (2 : ℝ) * G.edgeFinset.card ≤ 2 * (k - 1) * n + k * N ^ 2 +
        2 * (offPairs.card * eCross i₀ j₀) := by
      have hsum_r : (∑ q ∈ offPairs, eCross q.1 q.2 : ℝ) ≤ offPairs.card * eCross i₀ j₀ := by
        exact_mod_cast (Finset.sum_le_sum fun q hq ↦ hmax q hq).trans
          (by rw [Finset.sum_const, smul_eq_mul])
      have hnat_r : (2 * G.edgeFinset.card : ℝ) ≤
          ((2 * (k - 1) * n + k * N ^ 2 + 2 * ∑ q ∈ offPairs, eCross q.1 q.2 : ℕ) : ℝ) := by
        exact_mod_cast two_mul_card_edgeFinset_le_slabs G slab hslab_card hslab_disj hn_rem
      push_cast [hk1] at hnat_r; linarith
    have hk_ceil_lt : (k : ℝ) - 1 < 4 / δ := by
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / δ by positivity)]
    have hk_ge_4 : 4 ≤ δ * k := ((div_le_iff₀ hδ).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _)
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hcard
    have h64 : (64 : ℝ) ≤ δ ^ 2 * n := by
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hcard]
    have hleftover : ((k : ℝ) - 1) * n ≤ 1 / 16 * δ * n ^ 2 := calc
      ((k : ℝ) - 1) * n ≤ 4 / δ * n := mul_le_mul_of_nonneg_right hk_ceil_lt.le hn_pos.le
      _ = 4 / (δ ^ 2 * n) * (δ * n ^ 2) := by field_simp
      _ ≤ 4 / 64 * (δ * n ^ 2) := by gcongr
      _ = 1 / 16 * δ * n ^ 2 := by ring
    have hkN2_r : ((k : ℝ) * N) ^ 2 ≤ n ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkN_le) 2
    have hcomb : 15 / 16 * δ * k ^ 2 * N ^ 2 - k * N ^ 2 / 2 ≤ offPairs.card * eCross i₀ j₀ := by
      nlinarith
    have hgap : (3 / 2 * δ * N ^ 2) * offPairs.card ≤
        15 / 16 * δ * k ^ 2 * N ^ 2 - k * N ^ 2 / 2 := by
      rw [hoff_real]
      have : 0 ≤ (3 / 16 * (δ * k) + 3 / 4 * δ - 1 / 2) * (k * N ^ 2) := by nlinarith
      linarith
    exact le_of_mul_le_mul_right (hgap.trans (hcomb.trans_eq (mul_comm _ _)))
      (by exact_mod_cast hoff_pos)

/-- **Vertical-slab separated dense bipartite extraction**: given a general-position geometric
graph `(G, p)` on `V` with `δ * |V|^2 ≤ |E(G)|` and `64 / δ^2 ≤ |V|`, for any target size
`N ≤ ⌊δ * |V| / 6⌋₊` there exist disjoint vertex subsets `U, W : Finset V` of cardinality `N`
with separated convex hulls (`PaperLib.EuclideanGeometry.AreSeparatedSets (U.image p) (W.image p)`)
and at least `(3 / 2) * δ * N^2` edges between `U` and `W`. -/
theorem exists_separated_bipartite_dense_of_card_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 2)) (hp : EuclideanSpace.InGeneralPosition p)
    {δ : ℝ} (hδ : 0 < δ)
    (hG : δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ))
    (hcard : (64 : ℝ) / δ ^ 2 ≤ (Fintype.card V : ℝ))
    {N : ℕ} (hN : N ≤ Nat.floor (δ * (Fintype.card V : ℝ) / 6)) :
    ∃ U W : Finset V, Disjoint U W ∧ U.card = N ∧ W.card = N ∧
      PaperLib.EuclideanGeometry.AreSeparatedSets (U.image p) (W.image p) ∧
      (3 / 2 : ℝ) * δ * (N : ℝ) ^ 2 ≤
        (((U ×ˢ W).filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ) := by
  classical
  set n : ℕ := Fintype.card V; set k : ℕ := Nat.ceil (4 / δ)
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_dense G hδ hG hcard
  have hk_pos : 0 < k := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) (Nat.le_ceil (4 / δ)) : (0 : ℝ) < k)
  have hN_le : N ≤ n / k := by
    have hN_real : (N : ℝ) ≤ δ * n / 6 := (Nat.le_floor_iff (by positivity)).mp hN
    have hk_lt : (k : ℝ) < 5 / δ := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / δ by positivity)
      have : (1 : ℝ) < 1 / δ := (one_lt_div hδ).mpr (by linarith)
      linarith [show (5 : ℝ) / δ = 4 / δ + 1 / δ by ring]
    have hδn : 128 < δ * n := by
      have := mul_le_mul_of_nonneg_left hcard hδ.le
      rw [show δ * (64 / δ ^ 2) = 64 / δ by field_simp] at this
      linarith [((lt_div_iff₀ hδ).mpr (by linarith : 128 * δ < 64) : 128 < 64 / δ)]
    have hmul_lt : ((N : ℝ) + 1) * k < n := by
      have h1 := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (by linarith : (N : ℝ) + 1 ≤ δ * n / 6 + 1) hk_lt (by positivity) (by positivity)
      have h2 : (δ * n / 6 + 1) * (5 / δ) = 5 / 6 * n + 5 / δ := by field_simp
      have h3 : 5 / δ < 1 / 6 * n := (div_lt_iff₀ hδ).mpr (by linarith)
      linarith
    exact Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hk_pos).mpr
      (Nat.le_of_lt (by exact_mod_cast hmul_lt)))
  obtain ⟨U₀, W₀, hdisj₀, hU₀, hW₀, hsep₀, hdense₀⟩ :=
    exists_separated_bipartite_dense_of_card_ge_slab G p hp hδ hG hcard
  have hdense₀' : (3 / 2 : ℝ) * δ * ((U₀.card : ℝ) * W₀.card) ≤
      (((U₀ ×ˢ W₀).filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ) := by rwa [hU₀, hW₀, ← sq]
  obtain ⟨U, hUU₀, W, hWW₀, hUcard, hWcard, hdense⟩ :=
    exists_bipartite_subset_edge_density_ge G (hU₀ ▸ hN_le) (hW₀ ▸ hN_le) hdense₀'
  exact ⟨U, W, hdisj₀.mono hUU₀ hWW₀, hUcard, hWcard,
    (hsep₀.subset_left (Finset.image_subset_image hUU₀)).subset_right
      (Finset.image_subset_image hWW₀), hdense⟩

end VerticalSlabExtraction

end PaperLib.SimpleGraph

end
