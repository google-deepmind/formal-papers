module

public import PaperLib.Geometry.Euclidean.ConvexPosition
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Data.Fin.Rev

/-!
# Planar Cup–Cap Polygon Gluing and Shared-Endpoint Extensions

This module formalizes polygon gluing constructions for planar cups and caps in
`EuclideanSpace ℝ (Fin 2)`:

* **Horizontal x-reflection**: `EuclideanGeometry.planarReflectX` sending
  $(x, y) \mapsto (-x, y)$, together with slope negation, preservation of cup and cap sequences
  under reversal (`EuclideanGeometry.isCupSeq_planarReflectX_comp_rev_iff`,
  `EuclideanGeometry.isCapSeq_planarReflectX_comp_rev_iff`), preservation of convex position and
  convex $n$-gons, and preservation of strict positive convexity under polygon reversal.
* **Shared-endpoint cup–cap polygon gluing**: `EuclideanGeometry.cupCapPolygon` gluing a cup
  `p : Fin (k + 2) → ℝ²` and a cap `q : Fin (l + 2) → ℝ²` sharing both endpoints into a strictly
  positively convex `(k + l + 2)`-gon (`EuclideanGeometry.isStrictlyPosConvex_cupCapPolygon`),
  placing `Set.range p ∪ Set.range q` in convex position and yielding a convex `(k + l + 2)`-gon.
* **Separated cup–cap polygon gluing**: `EuclideanGeometry.separatedCupCapPolygon` gluing
  strictly separated `p : Fin k → ℝ²` and `q : Fin l → ℝ²` (`2 ≤ k, l`) into a strictly
  positively convex `(k + l)`-gon (`EuclideanGeometry.isStrictlyPosConvex_separatedCupCapPolygon`)
  with convex-position and convex `n`-gon corollaries.
* **Right- and left-endpoint extension gluing**: extending a strictly positively convex separated
  cup–cap polygon by a common right endpoint `t` (`isStrictlyPosConvex_cupCap_common_right`) or
  a common left endpoint `t` (`isStrictlyPosConvex_cupCap_common_left`), yielding a convex
  `(k + l + 1)`-gon on `insert t (Set.range p ∪ Set.range q)`.

## Main declarations

* `EuclideanGeometry.planarReflectX`, `EuclideanGeometry.isCupSeq_planarReflectX_comp_rev_iff`,
  `EuclideanGeometry.isCapSeq_planarReflectX_comp_rev_iff`,
  `EuclideanGeometry.isInPlanarConvexPosition_image_planarReflectX_iff`,
  `EuclideanGeometry.hasConvexNGon_image_planarReflectX_iff`,
  `EuclideanGeometry.isStrictlyPosConvex_reverse_map_planarReflectX_iff`.
* `EuclideanGeometry.cupCapPolygon`, `EuclideanGeometry.cupCapPolygon_apply_lt`,
  `EuclideanGeometry.cupCapPolygon_apply_ge`, `EuclideanGeometry.cupCapPolygon_vertexSet`,
  `EuclideanGeometry.isStrictlyPosConvex_cupCapPolygon`,
  `EuclideanGeometry.isInPlanarConvexPosition_cupCap_union`,
  `EuclideanGeometry.hasConvexNGon_cupCap_union`.
* `EuclideanGeometry.separatedCupCapPolygon`, `EuclideanGeometry.separatedCupCapPolygon_apply_lt`,
  `EuclideanGeometry.separatedCupCapPolygon_apply_ge`,
  `EuclideanGeometry.separatedCupCapPolygon_vertexSet`,
  `EuclideanGeometry.isStrictlyPosConvex_separatedCupCapPolygon`,
  `EuclideanGeometry.isInPlanarConvexPosition_cupCap_separated_union`,
  `EuclideanGeometry.hasConvexNGon_cupCap_separated_union`.
* `EuclideanGeometry.isStrictlyPosConvex_cupCap_common_right`,
  `EuclideanGeometry.isInPlanarConvexPosition_cupCap_common_right`,
  `EuclideanGeometry.hasConvexNGon_cupCap_common_right`,
  `EuclideanGeometry.isStrictlyPosConvex_cupCap_common_left`,
  `EuclideanGeometry.isInPlanarConvexPosition_cupCap_common_left`,
  `EuclideanGeometry.hasConvexNGon_cupCap_common_left`.

## References

* Gábor Damásdi, Zichao Dong, Manfred Scheucher, Ji Zeng, *Saturation results around the
  Erdős–Szekeres problem*, arXiv:2312.01223 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open scoped EuclideanSpace

/-! ### Private Fin, Polygon, and Reflection Helpers -/

private lemma finRotate_eq_of_lt {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    finRotate n i = ⟨i.val + 1, hi⟩ := by
  rw [finRotate_apply]
  exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi])

private lemma finRotate_eq_zero {n : ℕ} [NeZero n] (i : Fin n) (hi : i.val + 1 = n) :
    finRotate n i = 0 := by
  rw [finRotate_apply]
  exact Fin.ext (by simp [Fin.val_add, hi])

private def polygonCast {P : Type*} {m n : ℕ} (h : m = n) (poly : Polygon P m) :
    Polygon P n :=
  ⟨poly.vertices ∘ Fin.cast h.symm⟩

private lemma polygonCast_apply {P : Type*} {m n : ℕ} (h : m = n) (poly : Polygon P m)
    (i : Fin n) : polygonCast h poly i = poly (Fin.cast h.symm i) := rfl

private lemma isStrictlyPosConvex_polygonCast_iff {E P : Type*} {m n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    [AddTorsor E P] (o : Orientation ℝ E (Fin 2)) (h : m = n) (poly : Polygon P m) :
    (polygonCast h poly).IsStrictlyPosConvex o ↔ poly.IsStrictlyPosConvex o := by
  subst h; rfl

private lemma fin_snoc_apply_of_lt {α : Type*} {n : ℕ} (p : Fin n → α) (x : α)
    (i : Fin (n + 1)) (hi : i.val < n) :
    (Fin.snoc (α := fun _ ↦ α) p x) i = p ⟨i.val, hi⟩ := by
  have h : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
  conv_lhs => rw [h, Fin.snoc_castSucc]

private lemma fin_cons_apply_of_pos {α : Type*} {n : ℕ} (x : α) (p : Fin n → α)
    (i : Fin (n + 1)) (hi : 0 < i.val) :
    (Fin.cons (α := fun _ ↦ α) x p) i = p ⟨i.val - 1, by omega⟩ := by
  have h : i = (⟨i.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
  conv_lhs => rw [h, Fin.cons_succ]

private lemma fin_zero_lt_one (k : ℕ) : (0 : Fin (k + 2)) < 1 :=
  Fin.lt_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)])

/-! ### Horizontal x-Reflection and Reversed Cup/Cap Symmetries -/

section PlanarReflectX

/-- Reflection across the vertical axis $(x, y) \mapsto (-x, y)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarReflectX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (-p 0) (p 1)

theorem planarReflectX_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX p = planarPoint (-p 0) (p 1) := by rfl

@[simp, grind =]
theorem planarReflectX_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX p 0 = -p 0 := by
  simp [planarReflectX_def]

@[simp, grind =]
theorem planarReflectX_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX p 1 = p 1 := by
  simp [planarReflectX_def]

@[simp, grind =]
theorem planarReflectX_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX (planarReflectX p) = p := by
  simp [planarReflectX_def]

theorem planarReflectX_injective : Function.Injective planarReflectX :=
  fun _ _ h ↦ by simpa using congrArg planarReflectX h

@[simp, grind =]
theorem planarSlope_planarReflectX (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope (planarReflectX p) (planarReflectX q) = -planarSlope p q := by
  simp only [planarSlope_def, planarReflectX_apply_zero, planarReflectX_apply_one]
  rw [show -q 0 - -p 0 = -(q 0 - p 0) by ring, div_neg]

private noncomputable def planarReflectXLinear :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := planarReflectX
  map_add' x y := ext_fin_two.mpr ⟨by simp; ring, by simp⟩
  map_smul' c x := ext_fin_two.mpr ⟨by simp, by simp⟩

private noncomputable def planarReflectXEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap planarReflectXLinear planarReflectXLinear
    (LinearMap.ext planarReflectX_involutive)
    (LinearMap.ext planarReflectX_involutive)).toAffineEquiv

/-- Reflection across the vertical axis preserves `IsInPlanarConvexPosition`. -/
@[simp]
theorem isInPlanarConvexPosition_image_planarReflectX_iff
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsInPlanarConvexPosition (planarReflectX '' S) ↔ IsInPlanarConvexPosition S := by
  have he : planarReflectX '' S = planarReflectXEquiv '' S := rfl
  rw [he, isInPlanarConvexPosition_image_affineEquiv_iff]

/-- Reflection across the vertical axis preserves `HasConvexNGon`. -/
@[simp]
theorem hasConvexNGon_image_planarReflectX_iff
    (S : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    HasConvexNGon (planarReflectX '' S) n ↔ HasConvexNGon S n := by
  have he : planarReflectX '' S = planarReflectXEquiv '' S := rfl
  rw [he, hasConvexNGon_image_affineEquiv_iff]

private lemma isCupSeq_planarReflectX_comp_rev_aux {k : ℕ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq p) :
    IsCupSeq (planarReflectX ∘ p ∘ Fin.rev) := by
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [Function.comp_apply, planarReflectX_apply_zero, neg_lt_neg_iff]
    exact hp.1 (Fin.rev_lt_rev.mpr hij)
  · simp only [Function.comp_apply, planarSlope_planarReflectX]
    let j : ℕ := k - 1 - (i + 2)
    have h0 : (⟨i, by omega⟩ : Fin k).rev = ⟨j + 2, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev, j]; omega)
    have h1 : (⟨i + 1, by omega⟩ : Fin k).rev = ⟨j + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev, j]; omega)
    have h2 : (⟨i + 2, hi⟩ : Fin k).rev = ⟨j, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev, j]; omega)
    rw [h0, h1, h2, planarSlope_comm (p ⟨j + 2, by omega⟩) (p ⟨j + 1, by omega⟩),
      planarSlope_comm (p ⟨j + 1, by omega⟩) (p ⟨j, by omega⟩), neg_lt_neg_iff]
    exact hp.2 j (by dsimp [j]; omega)

/-- Reflecting in $x$ and reversing index order preserves and reflects `IsCupSeq`. -/
@[simp, grind =]
theorem isCupSeq_planarReflectX_comp_rev_iff {k : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (planarReflectX ∘ p ∘ Fin.rev) ↔ IsCupSeq p := by
  refine ⟨fun h ↦ ?_, isCupSeq_planarReflectX_comp_rev_aux⟩
  have h' := isCupSeq_planarReflectX_comp_rev_aux h
  have heq : planarReflectX ∘ (planarReflectX ∘ p ∘ Fin.rev) ∘ Fin.rev = p := by
    ext i x; simp
  rwa [heq] at h'

/-- Reflecting in $x$ and reversing index order preserves and reflects `IsCapSeq`. -/
@[simp, grind =]
theorem isCapSeq_planarReflectX_comp_rev_iff {k : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCapSeq (planarReflectX ∘ p ∘ Fin.rev) ↔ IsCapSeq p := by
  rw [← isCupSeq_planarReflectY_comp_iff, ← isCupSeq_planarReflectY_comp_iff p]
  have hcomm : planarReflectY ∘ (planarReflectX ∘ p ∘ Fin.rev) =
      planarReflectX ∘ (planarReflectY ∘ p) ∘ Fin.rev := by
    ext i j; fin_cases j <;> simp
  rw [hcomm, isCupSeq_planarReflectX_comp_rev_iff]

private lemma areaForm_planarReflectX (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (planarReflectX u) (planarReflectX v) =
      -stdPlaneOrientation.areaForm u v := by
  simp only [stdPlaneOrientation_areaForm_apply, planarReflectX_apply_zero,
    planarReflectX_apply_one]
  ring

private lemma areaForm_planarReflectY (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (planarReflectY u) (planarReflectY v) =
      -stdPlaneOrientation.areaForm u v := by
  simp only [stdPlaneOrientation_areaForm_apply, planarReflectY_apply_zero,
    planarReflectY_apply_one]
  ring

/-- Reversing vertex cyclic order and reflecting across the vertical axis preserves and reflects
strict positive convexity with respect to `stdPlaneOrientation`. -/
@[simp]
theorem isStrictlyPosConvex_reverse_map_planarReflectX_iff {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.reverse.map planarReflectX).IsStrictlyPosConvex stdPlaneOrientation ↔
      poly.IsStrictlyPosConvex stdPlaneOrientation := by
  have hmap : (poly.reverse.map planarReflectX).IsStrictlyPosConvex stdPlaneOrientation ↔
      poly.reverse.IsStrictlyPosConvex (-stdPlaneOrientation) := by
    simp only [Polygon.isStrictlyPosConvex_iff, Polygon.mem_openEdgeHalfPlane_iff,
      Polygon.edgeVec_def, Polygon.map_apply, Orientation.areaForm_neg_orientation,
      LinearMap.neg_apply]
    have hsub : ∀ a b : EuclideanSpace ℝ (Fin 2),
        planarReflectX a -ᵥ planarReflectX b = planarReflectX (a -ᵥ b) := fun a b ↦ by
      rw [ext_fin_two]; simp [sub_eq_add_neg]; ring
    simp only [hsub, areaForm_planarReflectX]
  rw [hmap, Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff]

private lemma isStrictlyPosConvex_reverse_map_planarReflectY_iff {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    (poly.reverse.map planarReflectY).IsStrictlyPosConvex stdPlaneOrientation ↔
      poly.IsStrictlyPosConvex stdPlaneOrientation := by
  have hmap : (poly.reverse.map planarReflectY).IsStrictlyPosConvex stdPlaneOrientation ↔
      poly.reverse.IsStrictlyPosConvex (-stdPlaneOrientation) := by
    simp only [Polygon.isStrictlyPosConvex_iff, Polygon.mem_openEdgeHalfPlane_iff,
      Polygon.edgeVec_def, Polygon.map_apply, Orientation.areaForm_neg_orientation,
      LinearMap.neg_apply]
    have hsub : ∀ a b : EuclideanSpace ℝ (Fin 2),
        planarReflectY a -ᵥ planarReflectY b = planarReflectY (a -ᵥ b) := fun a b ↦ by
      rw [ext_fin_two]; simp [sub_eq_add_neg]; ring
    simp only [hsub, areaForm_planarReflectY]
  rw [hmap, Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff]

end PlanarReflectX

/-! ### Cup–Cap Polygon Gluing with Shared Endpoints -/

section CupCapPolygon

/-- The `(k + l + 2)`-gon obtained by concatenating a cup `p : Fin (k + 2) → ℝ²` followed by
the interior points of a cap `q : Fin (l + 2) → ℝ²` in reverse order:
`(p 0, ..., p ⟨k + 1, _⟩, q ⟨l, _⟩, ..., q 1)`. -/
def cupCapPolygon {k l : ℕ} (_hk : 1 ≤ k + l)
    (p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2))
    (q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (k + l + 2) :=
  ⟨fun i ↦ if hi : i.val < k + 2 then p ⟨i.val, hi⟩
    else q ⟨k + l + 2 - i.val, by omega⟩⟩

theorem cupCapPolygon_def {k l : ℕ} (hk : 1 ≤ k + l)
    (p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2))
    (q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)) :
    cupCapPolygon hk p q =
      ⟨fun i ↦ if hi : i.val < k + 2 then p ⟨i.val, hi⟩
        else q ⟨k + l + 2 - i.val, by omega⟩⟩ := by rfl

theorem cupCapPolygon_apply {k l : ℕ} (hk : 1 ≤ k + l)
    (p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2))
    (q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)) (i : Fin (k + l + 2)) :
    cupCapPolygon hk p q i =
      if hi : i.val < k + 2 then p ⟨i.val, hi⟩ else q ⟨k + l + 2 - i.val, by omega⟩ := by rfl

@[simp]
theorem cupCapPolygon_apply_lt {k l : ℕ} {hk : 1 ≤ k + l}
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    {i : Fin (k + l + 2)} (hi : i.val < k + 2) :
    cupCapPolygon hk p q i = p ⟨i.val, hi⟩ := by
  rw [cupCapPolygon_apply]; split_ifs; rfl

@[simp]
theorem cupCapPolygon_apply_ge {k l : ℕ} {hk : 1 ≤ k + l}
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    {i : Fin (k + l + 2)} (hi : k + 2 ≤ i.val) :
    cupCapPolygon hk p q i = q ⟨k + l + 2 - i.val, by omega⟩ := by
  rw [cupCapPolygon_apply]; split_ifs with hlt <;> [omega; rfl]

theorem cupCapPolygon_vertexSet {k l : ℕ} {hk : 1 ≤ k + l}
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 = q 0) (hplast : p (Fin.last (k + 1)) = q (Fin.last (l + 1))) :
    (cupCapPolygon hk p q).vertexSet = Set.range p ∪ Set.range q := by
  ext z
  simp only [Polygon.mem_vertexSet_iff, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < k + 2
    · exact Or.inl ⟨⟨i.val, hi⟩, (cupCapPolygon_apply_lt hi).symm⟩
    · exact Or.inr ⟨⟨k + l + 2 - i.val, by omega⟩, (cupCapPolygon_apply_ge (by omega)).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨⟨a.val, by omega⟩, cupCapPolygon_apply_lt a.isLt⟩
    · by_cases hb0 : b.val = 0
      · refine ⟨0, ?_⟩
        have h0 : (⟨((0 : Fin (k + l + 2)) : ℕ), by simp⟩ : Fin (k + 2)) = 0 :=
          Fin.ext (by simp)
        rw [cupCapPolygon_apply_lt (by simp), h0, hp0]
        exact congrArg q (Fin.ext hb0.symm)
      · by_cases hblast : b.val = l + 1
        · refine ⟨⟨k + 1, by omega⟩, ?_⟩
          rw [cupCapPolygon_apply_lt (by dsimp; omega),
            show (⟨k + 1, _⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl, hplast]
          exact congrArg q (Fin.ext hblast.symm)
        · refine ⟨⟨k + l + 2 - b.val, by omega⟩, ?_⟩
          rw [cupCapPolygon_apply_ge (by dsimp; omega)]
          exact congrArg q (Fin.ext (by dsimp; omega))

private lemma line_intercept_eq_of_ne {a b c : EuclideanSpace ℝ (Fin 2)} (hne : a 0 ≠ b 0) :
    b 1 + planarSlope b a * (c 0 - b 0) = a 1 + planarSlope a b * (c 0 - a 0) := by
  have hsub : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [planarSlope_comm a b, planarSlope_def]
  field_simp [hsub]; ring

private lemma lineY_le_of_endpoints {s t u v z : EuclideanSpace ℝ (Fin 2)}
    (hst : s 0 < t 0) (hsz : s 0 ≤ z 0) (hzt : z 0 ≤ t 0)
    (hs : u 1 + planarSlope u v * (s 0 - u 0) ≤ s 1)
    (ht : u 1 + planarSlope u v * (t 0 - u 0) ≤ t 1) :
    u 1 + planarSlope u v * (z 0 - u 0) ≤ s 1 + planarSlope s t * (z 0 - s 0) := by
  have hden : 0 < t 0 - s 0 := sub_pos.mpr hst
  set a : ℝ := (z 0 - s 0) / (t 0 - s 0)
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hsz) hden.le
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one hden).mpr (sub_le_sub_right hzt (s 0)))
  have hz_eq : z 0 = (1 - a) * s 0 + a * t 0 := by
    dsimp [a]; field_simp [hden.ne']; ring
  have hline_st : s 1 + planarSlope s t * (z 0 - s 0) = (1 - a) * s 1 + a * t 1 := by
    rw [planarSlope_def, hz_eq]
    have hmul : (t 1 - s 1) / (t 0 - s 0) * ((1 - a) * s 0 + a * t 0 - s 0) =
        a * (t 1 - s 1) := by
      have h1 : (1 - a) * s 0 + a * t 0 - s 0 = a * (t 0 - s 0) := by ring
      rw [h1, mul_left_comm, div_mul_cancel₀ _ hden.ne']
    rw [hmul]; ring
  have hline_uv : u 1 + planarSlope u v * (z 0 - u 0) =
      (1 - a) * (u 1 + planarSlope u v * (s 0 - u 0)) +
        a * (u 1 + planarSlope u v * (t 0 - u 0)) := by
    rw [hz_eq]; ring
  rw [hline_st, hline_uv]
  exact add_le_add (mul_le_mul_of_nonneg_left hs ha1) (mul_le_mul_of_nonneg_left ht ha0)

private lemma cup_edge_mem_openEdgeHalfPlane {k l : ℕ} (hk : 1 ≤ k + l)
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hp0 : p 0 = q 0) (hplast : p (Fin.last (k + 1)) = q (Fin.last (l + 1)))
    {i m : Fin (k + l + 2)} (hi_cup : i.val < k + 1)
    (hmi : m ≠ i) (hmr : m ≠ finRotate (k + l + 2) i) :
    0 < stdPlaneOrientation.areaForm
      (cupCapPolygon hk p q (finRotate (k + l + 2) i) - cupCapPolygon hk p q i)
      (cupCapPolygon hk p q m - cupCapPolygon hk p q i) := by
  have hst : (p 0) 0 < (p (Fin.last (k + 1))) 0 := hp.1 (Fin.mk_lt_mk.mpr (by simp))
  let a : Fin (k + 2) := ⟨i.val, by omega⟩
  let a₁ : Fin (k + 2) := ⟨i.val + 1, by omega⟩
  have haa₁ : a < a₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  have hrot : finRotate (k + l + 2) i = ⟨i.val + 1, by omega⟩ := finRotate_eq_of_lt i (by omega)
  have hrot_lt : (finRotate (k + l + 2) i).val < k + 2 := by rw [hrot]; dsimp; omega
  rw [cupCapPolygon_apply_lt hrot_lt, cupCapPolygon_apply_lt (by omega)]
  have hrot_eq : (⟨(finRotate (k + l + 2) i).val, hrot_lt⟩ : Fin (k + 2)) = a₁ :=
    Fin.ext (by simpa [a₁] using congrArg Fin.val hrot)
  rw [hrot_eq]
  change 0 < stdPlaneOrientation.areaForm (p a₁ - p a) (cupCapPolygon hk p q m - p a)
  refine (strictAboveLine_iff_areaForm_pos (hp.1 haa₁)).mp ?_
  by_cases hm : m.val < k + 2
  · rw [cupCapPolygon_apply_lt hm]
    let c : Fin (k + 2) := ⟨m.val, hm⟩
    have hca : c ≠ a := fun h ↦ hmi (Fin.ext (by simpa [c, a] using congrArg Fin.val h))
    have hca₁ : c ≠ a₁ := fun h ↦ hmr (by
      rw [hrot]; exact Fin.ext (by simpa [c, a₁] using congrArg Fin.val h))
    rcases lt_or_gt_of_ne hca with hlt | hgt
    · exact hp.strictAboveLine_left hlt haa₁
    · exact hp.strictAboveLine_right haa₁ (Fin.lt_def.mpr (by
        have h1 : a.val < c.val := hgt
        have h2 : c.val ≠ a₁.val := fun h ↦ hca₁ (Fin.ext h)
        dsimp [a, a₁, c] at h1 h2 ⊢; omega))
  · rw [cupCapPolygon_apply_ge (by omega)]
    let b : Fin (l + 2) := ⟨k + l + 2 - m.val, by omega⟩
    have hb0 : 0 < b := Fin.mk_lt_mk.mpr (by dsimp [b]; omega)
    have hblast : b < Fin.last (l + 1) := Fin.mk_lt_mk.mpr (by simp; omega)
    have hs_le : (p a) 1 + planarSlope (p a) (p a₁) * ((p 0) 0 - (p a) 0) ≤ (p 0) 1 := by
      by_cases ha0 : a = 0
      · rw [ha0]; simp
      · exact (hp.strictAboveLine_left (Fin.pos_of_ne_zero ha0) haa₁).2.le
    have ht_le : (p a) 1 + planarSlope (p a) (p a₁) *
        ((p (Fin.last (k + 1))) 0 - (p a) 0) ≤ (p (Fin.last (k + 1))) 1 := by
      by_cases hal : a₁ = Fin.last (k + 1)
      · rw [← line_intercept_eq_of_ne (hp.1 haa₁).ne, hal]; simp
      · exact (hp.strictAboveLine_right haa₁ (lt_of_le_of_ne (Fin.le_last a₁) hal)).2.le
    have hqb_above : StrictAboveLine (p 0) (p (Fin.last (k + 1))) (q b) := by
      rw [hp0, hplast]; exact hq.strictAboveLine_between hb0 hblast
    exact ⟨(hp.1 haa₁).ne, (lineY_le_of_endpoints hst (by rw [hp0]; exact (hq.1 hb0).le)
      (by rw [hplast]; exact (hq.1 hblast).le) hs_le ht_le).trans_lt hqb_above.2⟩

private lemma cupCapPolygon_neg_eq {k l : ℕ} (hk : 1 ≤ k + l)
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 = q 0) (hplast : p (Fin.last (k + 1)) = q (Fin.last (l + 1)))
    (idx : Fin (k + l + 2)) :
    cupCapPolygon (by omega : 1 ≤ l + k) (planarReflectY ∘ q) (planarReflectY ∘ p)
        ⟨idx.val, by omega⟩ =
      planarReflectY (cupCapPolygon hk p q (-idx)) := by
  by_cases h0 : idx = 0
  · subst h0
    simp only [neg_zero]
    rw [cupCapPolygon_apply_lt (by simp), cupCapPolygon_apply_lt (by simp)]
    simp [hp0]
  · have hneg_val : (-idx).val = k + l + 2 - idx.val := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    by_cases hlt : idx.val < l + 2
    · rw [cupCapPolygon_apply_lt (by omega)]
      by_cases hlast : idx.val = l + 1
      · have hneg_lt : (-idx).val < k + 2 := by rw [hneg_val]; omega
        rw [cupCapPolygon_apply_lt hneg_lt]
        have h1 : (⟨idx.val, by omega⟩ : Fin (l + 2)) = Fin.last (l + 1) := Fin.ext hlast
        have h2 : (⟨(-idx).val, hneg_lt⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
          Fin.ext (by rw [hneg_val]; simp [hlast]; omega)
        rw [h1, h2, Function.comp_apply, hplast]
      · have hneg_ge : k + 2 ≤ (-idx).val := by rw [hneg_val]; omega
        rw [cupCapPolygon_apply_ge hneg_ge]
        exact congrArg (fun x ↦ planarReflectY (q x)) (Fin.ext (by simp [hneg_val]; omega))
    · have hneg_lt : (-idx).val < k + 2 := by rw [hneg_val]; omega
      rw [cupCapPolygon_apply_ge (by dsimp; omega), cupCapPolygon_apply_lt hneg_lt]
      exact congrArg (fun x ↦ planarReflectY (p x)) (Fin.ext (by simp [hneg_val]; omega))

/-- **Cup–cap polygon gluing**: if `p : Fin (k + 2) → ℝ²` is a cup sequence and
`q : Fin (l + 2) → ℝ²` is a cap sequence sharing both endpoints (`p 0 = q 0` and
`p (Fin.last _) = q (Fin.last _)`) with `1 ≤ k + l`, then `cupCapPolygon hk p q` is strictly
positively convex with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_cupCapPolygon {k l : ℕ} (hk : 1 ≤ k + l)
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hp0 : p 0 = q 0) (hplast : p (Fin.last (k + 1)) = q (Fin.last (l + 1))) :
    (cupCapPolygon hk p q).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by omega, fun i m hmi hmr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  change 0 < stdPlaneOrientation.areaForm
    (cupCapPolygon hk p q (finRotate (k + l + 2) i) - cupCapPolygon hk p q i)
    (cupCapPolygon hk p q m - cupCapPolygon hk p q i)
  by_cases hi_cup : i.val < k + 1
  · exact cup_edge_mem_openEdgeHalfPlane hk hp hq hp0 hplast hi_cup hmi hmr
  · have hcup' : IsCupSeq (planarReflectY ∘ q) := (isCupSeq_planarReflectY_comp_iff q).mpr hq
    have hcap' : IsCapSeq (planarReflectY ∘ p) := (isCapSeq_planarReflectY_comp_iff p).mpr hp
    have hp0' : (planarReflectY ∘ q) 0 = (planarReflectY ∘ p) 0 := by simp [hp0]
    have hplast' : (planarReflectY ∘ q) (Fin.last (l + 1)) =
        (planarReflectY ∘ p) (Fin.last (k + 1)) := by simp [hplast]
    let j0 : Fin (k + l + 2) := -(finRotate (k + l + 2) i)
    let j : Fin (l + k + 2) := ⟨j0.val, by omega⟩
    let m' : Fin (l + k + 2) := ⟨(-m).val, by omega⟩
    have hj_lt : j.val < l + 1 := by
      by_cases hil : i.val = k + l + 1
      · have hrot0 : finRotate (k + l + 2) i = 0 := finRotate_eq_zero i (by omega)
        have hj0 : j0 = 0 := by simp [j0, hrot0]
        dsimp [j]; rw [hj0]; simp
      · have hrot1 : finRotate (k + l + 2) i = ⟨i.val + 1, by omega⟩ :=
          finRotate_eq_of_lt i (by omega)
        have hnz : finRotate (k + l + 2) i ≠ 0 := Fin.ne_of_val_ne (by rw [hrot1]; simp)
        dsimp [j, j0]
        rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hnz), hrot1]
        dsimp; omega
    have hrot_j : finRotate (l + k + 2) j = ⟨(-i).val, by omega⟩ := by
      rw [finRotate_apply]
      refine Fin.ext ?_
      have hrot_i : finRotate (k + l + 2) i = i + 1 := finRotate_apply i
      have heq_neg : (-i).val = (j0 + 1).val := by
        have : -i = j0 + 1 := by simp [j0, hrot_i, add_comm]
        exact congrArg Fin.val this
      rw [heq_neg]
      simp only [Fin.val_add, Fin.val_one', j,
        Nat.mod_eq_of_lt (by omega : 1 < k + l + 2),
        Nat.mod_eq_of_lt (by omega : 1 < l + k + 2)]
      rw [show l + k + 2 = k + l + 2 by omega]
    have hm'j : m' ≠ j := fun h ↦ hmr (by
      have h1 : (-m).val = j0.val := congrArg (Fin.val (n := l + k + 2)) h
      exact neg_inj.mp (Fin.ext h1))
    have hm'r : m' ≠ finRotate (l + k + 2) j := fun h ↦ hmi (by
      have h1 : (-m).val = (-i).val :=
        (congrArg (Fin.val (n := l + k + 2)) h).trans (congrArg Fin.val hrot_j)
      exact neg_inj.mp (Fin.ext h1))
    have hmem := cup_edge_mem_openEdgeHalfPlane (by omega : 1 ≤ l + k) hcup' hcap' hp0' hplast'
      hj_lt hm'j hm'r
    have hQj : cupCapPolygon (by omega : 1 ≤ l + k) (planarReflectY ∘ q) (planarReflectY ∘ p) j =
        planarReflectY (cupCapPolygon hk p q (finRotate (k + l + 2) i)) := by
      simpa [j, j0] using cupCapPolygon_neg_eq hk hp0 hplast j0
    have hQr : cupCapPolygon (by omega : 1 ≤ l + k) (planarReflectY ∘ q) (planarReflectY ∘ p)
          (finRotate (l + k + 2) j) =
        planarReflectY (cupCapPolygon hk p q i) := by
      rw [hrot_j]
      simpa using cupCapPolygon_neg_eq hk hp0 hplast (-i)
    have hQm : cupCapPolygon (by omega : 1 ≤ l + k) (planarReflectY ∘ q) (planarReflectY ∘ p) m' =
        planarReflectY (cupCapPolygon hk p q m) := by
      simpa [m'] using cupCapPolygon_neg_eq hk hp0 hplast (-m)
    rw [hQj, hQr, hQm] at hmem
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      planarReflectY_apply_zero, planarReflectY_apply_one] at hmem ⊢
    linarith

/-- The union `Set.range p ∪ Set.range q` of a cup `p` and a cap `q` sharing both endpoints is
in convex position. -/
theorem isInPlanarConvexPosition_cupCap_union {k l : ℕ} (hk : 1 ≤ k + l)
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hp0 : p 0 = q 0) (hplast : p (Fin.last (k + 1)) = q (Fin.last (l + 1))) :
    IsInPlanarConvexPosition (Set.range p ∪ Set.range q) := by
  rw [← cupCapPolygon_vertexSet (hk := hk) hp0 hplast]
  exact (isStrictlyPosConvex_cupCapPolygon hk hp hq hp0 hplast).isInPlanarConvexPosition

/-- The union `Set.range p ∪ Set.range q` of a cup `p` and a cap `q` sharing both endpoints
contains a convex `(k + l + 2)`-gon. -/
theorem hasConvexNGon_cupCap_union {k l : ℕ} (hk : 1 ≤ k + l)
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hp0 : p 0 = q 0) (hplast : p (Fin.last (k + 1)) = q (Fin.last (l + 1))) :
    HasConvexNGon (Set.range p ∪ Set.range q) (k + l + 2) := by
  rw [← cupCapPolygon_vertexSet (hk := hk) hp0 hplast]
  exact (isStrictlyPosConvex_cupCapPolygon hk hp hq hp0 hplast).hasConvexNGon

end CupCapPolygon

/-! ### Separated Cup–Cap Polygon Gluing -/

section SeparatedCupCapPolygon

/-- The `(k + l)`-gon obtained by concatenating `p : Fin k → ℝ²` followed by `q : Fin l → ℝ²` in
reverse order: `(p 0, ..., p (k - 1), q (l - 1), ..., q 0)`. -/
def separatedCupCapPolygon {k l : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 2))
    (q : Fin l → EuclideanSpace ℝ (Fin 2)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (k + l) :=
  ⟨fun i ↦ if hi : i.val < k then p ⟨i.val, hi⟩ else q ⟨k + l - 1 - i.val, by omega⟩⟩

theorem separatedCupCapPolygon_def {k l : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 2))
    (q : Fin l → EuclideanSpace ℝ (Fin 2)) :
    separatedCupCapPolygon p q =
      ⟨fun i ↦ if hi : i.val < k then p ⟨i.val, hi⟩ else q ⟨k + l - 1 - i.val, by omega⟩⟩ := by
  rfl

theorem separatedCupCapPolygon_apply {k l : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 2))
    (q : Fin l → EuclideanSpace ℝ (Fin 2)) (i : Fin (k + l)) :
    separatedCupCapPolygon p q i =
      if hi : i.val < k then p ⟨i.val, hi⟩ else q ⟨k + l - 1 - i.val, by omega⟩ := by rfl

@[simp]
theorem separatedCupCapPolygon_apply_lt {k l : ℕ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {i : Fin (k + l)} (hi : i.val < k) :
    separatedCupCapPolygon p q i = p ⟨i.val, hi⟩ := by
  rw [separatedCupCapPolygon_apply]; split_ifs; rfl

@[simp]
theorem separatedCupCapPolygon_apply_ge {k l : ℕ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {i : Fin (k + l)} (hi : k ≤ i.val) :
    separatedCupCapPolygon p q i = q ⟨k + l - 1 - i.val, by omega⟩ := by
  rw [separatedCupCapPolygon_apply]; split_ifs with hlt <;> [omega; rfl]

@[simp]
theorem separatedCupCapPolygon_vertexSet {k l : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin 2))
    (q : Fin l → EuclideanSpace ℝ (Fin 2)) :
    (separatedCupCapPolygon p q).vertexSet = Set.range p ∪ Set.range q := by
  ext z
  simp only [Polygon.mem_vertexSet_iff, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < k
    · exact Or.inl ⟨⟨i.val, hi⟩, (separatedCupCapPolygon_apply_lt hi).symm⟩
    · exact Or.inr ⟨⟨k + l - 1 - i.val, by omega⟩,
        (separatedCupCapPolygon_apply_ge (by omega)).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨⟨a.val, by omega⟩, separatedCupCapPolygon_apply_lt a.isLt⟩
    · refine ⟨⟨k + l - 1 - b.val, by omega⟩, ?_⟩
      rw [separatedCupCapPolygon_apply_ge (by dsimp; omega)]
      exact congrArg q (Fin.ext (by dsimp; omega))

private lemma isCupSeq_cons {k : ℕ}
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq p)
    {s : EuclideanSpace ℝ (Fin 2)} (hsx : s 0 < p 0 0)
    (hsa : StrictAboveLine (p 0) (p 1) s) :
    IsCupSeq (Fin.cons s p) := by
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij.ne
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact hsx.trans_le (hp.1.monotone (Fin.zero_le j'))
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [Fin.cons_succ]
      exact hp.1 (Fin.succ_lt_succ_iff.mp hij)
  · cases i with
    | zero =>
      change planarSlope s (p 0) < planarSlope (p 0) (p 1)
      exact (planarSlope_lt_iff_strictAboveLine_left hsx (hp.1 (fin_zero_lt_one k))).mpr hsa
    | succ i' =>
      have h0 : (⟨i' + 1, by omega⟩ : Fin (k + 3)) = (⟨i', by omega⟩ : Fin (k + 2)).succ := rfl
      have h1 : (⟨i' + 1 + 1, by omega⟩ : Fin (k + 3)) =
          (⟨i' + 1, by omega⟩ : Fin (k + 2)).succ := rfl
      have h2 : (⟨i' + 1 + 2, hi⟩ : Fin (k + 3)) = (⟨i' + 2, by omega⟩ : Fin (k + 2)).succ := rfl
      rw [h0, h1, h2, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      exact hp.2 i' (by omega)

private lemma isCupSeq_snoc {k : ℕ}
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq p)
    {t : EuclideanSpace ℝ (Fin 2)} (htx : p (Fin.last (k + 1)) 0 < t 0)
    (hta : StrictAboveLine (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) t) :
    IsCupSeq (Fin.snoc p t) := by
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hj0 : j.val = k + 2
    · have hi' : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p t) i =
          p ⟨i.val, by omega⟩ :=
        fin_snoc_apply_of_lt p t i (by have := Fin.lt_def.mp hij; omega)
      have hj' : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p t) j = t := by
        rw [show j = Fin.last (k + 2) from Fin.ext hj0, Fin.snoc_last]
      dsimp only
      rw [hi', hj']
      exact (hp.1.monotone (Fin.mk_le_mk.mpr (by
        have := Fin.lt_def.mp hij; simp; omega))).trans_lt htx
    · have hi' : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p t) i =
          p ⟨i.val, by have := Fin.lt_def.mp hij; omega⟩ :=
        fin_snoc_apply_of_lt p t i (by have := Fin.lt_def.mp hij; omega)
      have hj' : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p t) j =
          p ⟨j.val, by omega⟩ :=
        fin_snoc_apply_of_lt p t j (by omega)
      dsimp only
      rw [hi', hj']
      exact hp.1 (Fin.mk_lt_mk.mpr hij)
  · by_cases hik : i + 2 < k + 2
    · have h0 : (⟨i, by omega⟩ : Fin (k + 3)) = (⟨i, by omega⟩ : Fin (k + 2)).castSucc := rfl
      have h1 : (⟨i + 1, by omega⟩ : Fin (k + 3)) =
          (⟨i + 1, by omega⟩ : Fin (k + 2)).castSucc := rfl
      have h2 : (⟨i + 2, hi⟩ : Fin (k + 3)) = (⟨i + 2, hik⟩ : Fin (k + 2)).castSucc := rfl
      rw [h0, h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hp.2 i hik
    · obtain rfl : i = k := by omega
      have h0 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p t) ⟨i, by omega⟩ =
          p (Fin.last i).castSucc :=
        fin_snoc_apply_of_lt p t ⟨i, by omega⟩ (by simp)
      have h1 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p t) ⟨i + 1, by omega⟩ =
          p (Fin.last (i + 1)) :=
        fin_snoc_apply_of_lt p t ⟨i + 1, by omega⟩ (by simp)
      have h2 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p t) ⟨i + 2, hi⟩ = t := by
        rw [show (⟨i + 2, hi⟩ : Fin (i + 3)) = Fin.last (i + 2) from rfl, Fin.snoc_last]
      rw [h0, h1, h2]
      exact (planarSlope_lt_iff_strictAboveLine_right
        (hp.1 (Fin.mk_lt_mk.mpr (by simp))) htx).mpr hta

private lemma isCapSeq_cons {l : ℕ}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)} (hq : IsCapSeq q)
    {s : EuclideanSpace ℝ (Fin 2)} (hsx : s 0 < q 0 0)
    (hsb : StrictBelowLine (q 0) (q 1) s) :
    IsCapSeq (Fin.cons s q) := by
  rw [← isCupSeq_planarReflectY_comp_iff]
  have hcomp : planarReflectY ∘ Fin.cons s q =
      Fin.cons (planarReflectY s) (planarReflectY ∘ q) := by
    funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcomp]
  refine isCupSeq_cons ((isCupSeq_planarReflectY_comp_iff q).mpr hq) (by simpa using hsx) ?_
  simp only [Function.comp_apply, strictAboveLine_iff, planarReflectY_apply_zero,
    planarReflectY_apply_one, planarSlope_planarReflectY]
  exact ⟨hsb.1, by linarith [hsb.2]⟩

private lemma isCapSeq_snoc {l : ℕ}
    {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)} (hq : IsCapSeq q)
    {t : EuclideanSpace ℝ (Fin 2)} (htx : q (Fin.last (l + 1)) 0 < t 0)
    (htb : StrictBelowLine (q (Fin.last l).castSucc) (q (Fin.last (l + 1))) t) :
    IsCapSeq (Fin.snoc q t) := by
  rw [← isCupSeq_planarReflectY_comp_iff]
  have hcomp : planarReflectY ∘ Fin.snoc q t =
      Fin.snoc (planarReflectY ∘ q) (planarReflectY t) := by
    funext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  rw [hcomp]
  refine isCupSeq_snoc ((isCupSeq_planarReflectY_comp_iff q).mpr hq) (by simpa using htx) ?_
  simp only [Function.comp_apply, strictAboveLine_iff, planarReflectY_apply_zero,
    planarReflectY_apply_one, planarSlope_planarReflectY]
  exact ⟨htb.1, by linarith [htb.2]⟩

private lemma separatedCupCapPolygon_of_left {k l : ℕ}
    {p : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)} {q : Fin (l + 2) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hq_above : ∀ i j : Fin (k + 2), i < j → ∀ r : Fin (l + 2),
      StrictAboveLine (p i) (p j) (q r))
    (hp_below : ∀ i j : Fin (l + 2), i < j → ∀ r : Fin (k + 2),
      StrictBelowLine (q i) (q j) (p r))
    (hleft : p 0 0 < q 0 0)
    (hright_ne : p (Fin.last (k + 1)) 0 ≠ q (Fin.last (l + 1)) 0) :
    (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation := by
  rcases lt_or_gt_of_ne hright_ne with hright_pq | hright_qp
  · have hcup : IsCupSeq (Fin.snoc p (q (Fin.last (l + 1)))) :=
      isCupSeq_snoc hp hright_pq
        (hq_above (Fin.last k).castSucc (Fin.last (k + 1)) (by simp) (Fin.last (l + 1)))
    have hcap : IsCapSeq (Fin.cons (p 0) q) :=
      isCapSeq_cons hq hleft (hp_below 0 1 (fin_zero_lt_one l) 0)
    have hp0 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p (q (Fin.last (l + 1)))) 0 =
        (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) (p 0) q) 0 := by
      simp [Fin.snoc_apply_zero]
    have hplast : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) p
          (q (Fin.last (l + 1)))) (Fin.last (k + 2)) =
        (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) (p 0) q) (Fin.last (l + 2)) := by
      simp
    have hsc := isStrictlyPosConvex_cupCapPolygon (by omega : 1 ≤ (k + 1) + (l + 1))
      hcup hcap hp0 hplast
    have heq : polygonCast (by omega : (k + 1) + (l + 1) + 2 = (k + 2) + (l + 2))
        (cupCapPolygon (by omega : 1 ≤ (k + 1) + (l + 1))
          (Fin.snoc p (q (Fin.last (l + 1)))) (Fin.cons (p 0) q)) =
        separatedCupCapPolygon p q := by
      refine Polygon.ext fun i ↦ ?_
      rw [polygonCast_apply]
      by_cases hi : i.val < k + 2
      · rw [cupCapPolygon_apply_lt (by simp; omega), separatedCupCapPolygon_apply_lt hi]
        exact fin_snoc_apply_of_lt p (q (Fin.last (l + 1))) _ (by simp; omega)
      · by_cases hik : i.val = k + 2
        · rw [cupCapPolygon_apply_lt (by simp; omega), separatedCupCapPolygon_apply_ge (by omega)]
          rw [show (⟨(Fin.cast _ i).val, _⟩ : Fin (k + 3)) = Fin.last (k + 2) from
            Fin.ext (by simp [hik]), Fin.snoc_last]
          exact congrArg q (Fin.ext (by simp [hik]))
        · rw [cupCapPolygon_apply_ge (by simp; omega), separatedCupCapPolygon_apply_ge (by omega)]
          rw [fin_cons_apply_of_pos (p 0) q _ (by simp; omega)]
          exact congrArg q (Fin.ext (by simp; omega))
    rw [← heq]
    exact (isStrictlyPosConvex_polygonCast_iff _ _ _).mpr hsc
  · have hcap1 : IsCapSeq (Fin.snoc q (p (Fin.last (k + 1)))) :=
      isCapSeq_snoc hq hright_qp
        (hp_below (Fin.last l).castSucc (Fin.last (l + 1)) (by simp) (Fin.last (k + 1)))
    have hcap : IsCapSeq (Fin.cons (p 0) (Fin.snoc q (p (Fin.last (k + 1))))) :=
      isCapSeq_cons hcap1 (by rw [Fin.snoc_apply_zero]; exact hleft)
        (by rw [Fin.snoc_apply_zero, show (1 : Fin (l + 3)) = (1 : Fin (l + 2)).castSucc from
              rfl, Fin.snoc_castSucc]; exact hp_below 0 1 (fin_zero_lt_one l) 0)
    have hsc := isStrictlyPosConvex_cupCapPolygon (by omega : 1 ≤ k + (l + 2))
      hp hcap rfl (by simp)
    have heq : polygonCast (by omega : k + (l + 2) + 2 = (k + 2) + (l + 2))
        (cupCapPolygon (by omega : 1 ≤ k + (l + 2))
          p (Fin.cons (p 0) (Fin.snoc q (p (Fin.last (k + 1)))))) =
        separatedCupCapPolygon p q := by
      refine Polygon.ext fun i ↦ ?_
      rw [polygonCast_apply]
      by_cases hi : i.val < k + 2
      · rw [cupCapPolygon_apply_lt (by simp; omega), separatedCupCapPolygon_apply_lt hi]; rfl
      · rw [cupCapPolygon_apply_ge (by simp; omega), separatedCupCapPolygon_apply_ge (by omega)]
        rw [fin_cons_apply_of_pos _ _ _ (by simp; omega),
          fin_snoc_apply_of_lt _ _ _ (by simp; omega)]
        exact congrArg q (Fin.ext (by simp; omega))
    rw [← heq]
    exact (isStrictlyPosConvex_polygonCast_iff _ _ _).mpr hsc

/-- **Separated cup–cap polygon gluing**: if `p : Fin k → ℝ²` (`2 ≤ k`) is a cup sequence and
`q : Fin l → ℝ²` (`2 ≤ l`) is a cap sequence such that every point of `q` lies strictly above
every chord of `p`, every point of `p` lies strictly below every chord of `q`, and no `p i` shares
its $x$-coordinate with any `q j`, then `separatedCupCapPolygon p q` is strictly positively convex
with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_separatedCupCapPolygon {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hq_above : ∀ i j : Fin k, i < j → ∀ r : Fin l, StrictAboveLine (p i) (p j) (q r))
    (hp_below : ∀ i j : Fin l, i < j → ∀ r : Fin k, StrictBelowLine (q i) (q j) (p r))
    (hsepX : ∀ i : Fin k, ∀ j : Fin l, p i 0 ≠ q j 0) :
    (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  rcases lt_or_gt_of_ne (hsepX 0 0) with hleft_pq | hleft_qp
  · exact separatedCupCapPolygon_of_left hp hq hq_above hp_below hleft_pq
      (hsepX (Fin.last (k' + 1)) (Fin.last (l' + 1)))
  · have hcup' : IsCupSeq (planarReflectY ∘ q) := (isCupSeq_planarReflectY_comp_iff q).mpr hq
    have hcap' : IsCapSeq (planarReflectY ∘ p) := (isCapSeq_planarReflectY_comp_iff p).mpr hp
    have hq_above' : ∀ i j : Fin (l' + 2), i < j → ∀ r : Fin (k' + 2),
        StrictAboveLine ((planarReflectY ∘ q) i) ((planarReflectY ∘ q) j)
          ((planarReflectY ∘ p) r) := fun i j hij r ↦ by
      have hb := hp_below i j hij r
      simp only [Function.comp_apply, strictAboveLine_iff, strictBelowLine_iff,
        planarReflectY_apply_zero, planarReflectY_apply_one, planarSlope_planarReflectY] at hb ⊢
      exact ⟨hb.1, by linarith [hb.2]⟩
    have hp_below' : ∀ i j : Fin (k' + 2), i < j → ∀ r : Fin (l' + 2),
        StrictBelowLine ((planarReflectY ∘ p) i) ((planarReflectY ∘ p) j)
          ((planarReflectY ∘ q) r) := fun i j hij r ↦ by
      have ha := hq_above i j hij r
      simp only [Function.comp_apply, strictAboveLine_iff, strictBelowLine_iff,
        planarReflectY_apply_zero, planarReflectY_apply_one, planarSlope_planarReflectY] at ha ⊢
      exact ⟨ha.1, by linarith [ha.2]⟩
    have hsc' := separatedCupCapPolygon_of_left hcup' hcap' hq_above' hp_below'
      (by simpa using hleft_qp)
      (by simpa using (hsepX (Fin.last (k' + 1)) (Fin.last (l' + 1))).symm)
    have hrot : (((separatedCupCapPolygon p q).reverse).map planarReflectY).rotate =
        polygonCast (by omega : (l' + 2) + (k' + 2) = (k' + 2) + (l' + 2))
          (separatedCupCapPolygon (planarReflectY ∘ q) (planarReflectY ∘ p)) := by
      refine Polygon.ext fun i ↦ ?_
      rw [Polygon.rotate_apply, Polygon.map_apply, Polygon.reverse_apply, polygonCast_apply,
        finRotate_apply]
      by_cases hil : i.val = k' + 2 + (l' + 2) - 1
      · have h1 : i + 1 = 0 := Fin.ext (by
          simp only [Fin.val_add, Fin.val_one',
            Nat.mod_eq_of_lt (by omega : 1 < k' + 2 + (l' + 2)), hil, Fin.val_zero]
          rw [show k' + 2 + (l' + 2) - 1 + 1 = k' + 2 + (l' + 2) by omega, Nat.mod_self])
        have hrot0 : -(i + 1) = 0 := by rw [h1, neg_zero]
        have h0_lt : (0 : Fin (k' + 2 + (l' + 2))).val < k' + 2 := by simp
        rw [hrot0, separatedCupCapPolygon_apply_lt h0_lt,
          separatedCupCapPolygon_apply_ge (by dsimp; omega)]
        exact congrArg (fun x ↦ planarReflectY (p x))
          (Fin.ext (by simp only [Fin.val_zero]; dsimp; omega))
      · have hadd : (i + 1).val = i.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.val + 1 < k' + 2 + (l' + 2))]
        have hne0 : i + 1 ≠ 0 :=
          Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega)
        have hneg : (-(i + 1)).val = k' + 2 + (l' + 2) - 1 - i.val := by
          rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), hadd]; omega
        by_cases hi : i.val < l' + 2
        · rw [separatedCupCapPolygon_apply_ge (by rw [hneg]; omega),
            separatedCupCapPolygon_apply_lt (by dsimp; omega)]
          exact congrArg (fun x ↦ planarReflectY (q x)) (Fin.ext (by dsimp; rw [hneg]; omega))
        · rw [separatedCupCapPolygon_apply_lt (by rw [hneg]; omega),
            separatedCupCapPolygon_apply_ge (by dsimp; omega)]
          exact congrArg (fun x ↦ planarReflectY (p x)) (Fin.ext (by dsimp; rw [hneg]; omega))
    rw [← isStrictlyPosConvex_reverse_map_planarReflectY_iff,
      ← Polygon.isStrictlyPosConvex_rotate_iff, hrot, isStrictlyPosConvex_polygonCast_iff]
    exact hsc'

/-- The union `Set.range p ∪ Set.range q` of separated cup and cap sequences is in convex
position. -/
theorem isInPlanarConvexPosition_cupCap_separated_union {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hq_above : ∀ i j : Fin k, i < j → ∀ r : Fin l, StrictAboveLine (p i) (p j) (q r))
    (hp_below : ∀ i j : Fin l, i < j → ∀ r : Fin k, StrictBelowLine (q i) (q j) (p r))
    (hsepX : ∀ i : Fin k, ∀ j : Fin l, p i 0 ≠ q j 0) :
    IsInPlanarConvexPosition (Set.range p ∪ Set.range q) := by
  rw [← separatedCupCapPolygon_vertexSet p q]
  exact (isStrictlyPosConvex_separatedCupCapPolygon hk hl hp hq hq_above hp_below
    hsepX).isInPlanarConvexPosition

/-- The union `Set.range p ∪ Set.range q` of separated cup and cap sequences contains a convex
`(k + l)`-gon. -/
theorem hasConvexNGon_cupCap_separated_union {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (hq : IsCapSeq q)
    (hq_above : ∀ i j : Fin k, i < j → ∀ r : Fin l, StrictAboveLine (p i) (p j) (q r))
    (hp_below : ∀ i j : Fin l, i < j → ∀ r : Fin k, StrictBelowLine (q i) (q j) (p r))
    (hsepX : ∀ i : Fin k, ∀ j : Fin l, p i 0 ≠ q j 0) :
    HasConvexNGon (Set.range p ∪ Set.range q) (k + l) := by
  rw [← separatedCupCapPolygon_vertexSet p q]
  exact (isStrictlyPosConvex_separatedCupCapPolygon hk hl hp hq hq_above hp_below
    hsepX).hasConvexNGon

end SeparatedCupCapPolygon

/-! ### Shared-Endpoint Extension Polygon Gluing -/

section CommonEndpointGluing

/-- Appending `t` to `q` in `separatedCupCapPolygon` coincides with inserting `t` after vertex
`k - 1` of `separatedCupCapPolygon p q`. -/
theorem separatedCupCapPolygon_snoc_right {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) (q : Fin l → EuclideanSpace ℝ (Fin 2))
    (t : EuclideanSpace ℝ (Fin 2)) :
    separatedCupCapPolygon p (Fin.snoc q t) =
      (separatedCupCapPolygon p q).insertVertex ⟨k - 1, by omega⟩ t := by
  refine Polygon.ext fun i ↦ ?_
  rw [Polygon.insertVertex_apply]
  split_ifs with h1 h2
  · change i.val ≤ k - 1 at h1
    have hi1 : i.val < k := by omega
    have hi2 : (⟨i.val, by omega⟩ : Fin (k + l)).val < k := by change i.val < k; omega
    rw [separatedCupCapPolygon_apply_lt hi1, separatedCupCapPolygon_apply_lt hi2]
  · change i.val = k - 1 + 1 at h2
    rw [separatedCupCapPolygon_apply_ge (by omega)]
    rw [show (⟨k + (l + 1) - 1 - i.val, _⟩ : Fin (l + 1)) = Fin.last l from
      Fin.ext (by change k + (l + 1) - 1 - i.val = l; omega), Fin.snoc_last]
  · change ¬ i.val ≤ k - 1 at h1
    change ¬ i.val = k - 1 + 1 at h2
    have hge1 : k ≤ i.val := by omega
    have hge2 : k ≤ (⟨i.val - 1, by omega⟩ : Fin (k + l)).val := by change k ≤ i.val - 1; omega
    rw [separatedCupCapPolygon_apply_ge hge1, separatedCupCapPolygon_apply_ge hge2]
    rw [fin_snoc_apply_of_lt _ _ _ (by change k + (l + 1) - 1 - i.val < l; omega)]
    exact congrArg q (Fin.ext (by dsimp; omega))

/-- Prepending `t` to `q` in `separatedCupCapPolygon` coincides with inserting `t` after the last
vertex `k + l - 1` of `separatedCupCapPolygon p q`. -/
theorem separatedCupCapPolygon_cons_right {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) (q : Fin l → EuclideanSpace ℝ (Fin 2))
    (t : EuclideanSpace ℝ (Fin 2)) :
    separatedCupCapPolygon p (Fin.cons t q) =
      (separatedCupCapPolygon p q).insertVertex ⟨k + l - 1, by omega⟩ t := by
  refine Polygon.ext fun i ↦ ?_
  rw [Polygon.insertVertex_apply]
  split_ifs with h1 h2
  · change i.val ≤ k + l - 1 at h1
    by_cases hi : i.val < k
    · have hi2 : (⟨i.val, by omega⟩ : Fin (k + l)).val < k := by dsimp; omega
      rw [separatedCupCapPolygon_apply_lt hi, separatedCupCapPolygon_apply_lt hi2]
    · have hge2 : k ≤ (⟨i.val, by omega⟩ : Fin (k + l)).val := by dsimp; omega
      rw [separatedCupCapPolygon_apply_ge (by omega), separatedCupCapPolygon_apply_ge hge2]
      rw [fin_cons_apply_of_pos _ _ _ (by dsimp; omega)]
      exact congrArg q (Fin.ext (by dsimp; omega))
  · change i.val = k + l - 1 + 1 at h2
    rw [separatedCupCapPolygon_apply_ge (by omega)]
    rw [show (⟨k + (l + 1) - 1 - i.val, _⟩ : Fin (l + 1)) = 0 from
      Fin.ext (by simp only [Fin.val_zero]; omega),
      Fin.cons_zero]
  · change ¬ i.val ≤ k + l - 1 at h1
    change ¬ i.val = k + l - 1 + 1 at h2
    omega

private lemma isCupSeq_prefix_of_snoc {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq (Fin.snoc p t)) : IsCupSeq p := by
  have heq : p = (Fin.snoc p t) ∘ Fin.castLEOrderEmb (Nat.le_succ k) := by
    ext i
    have h : Fin.castLEOrderEmb (Nat.le_succ k) i = i.castSucc := rfl
    rw [Function.comp_apply, h, Fin.snoc_castSucc]
  rw [heq]
  exact hp.comp_orderEmbedding (Fin.castLEOrderEmb (Nat.le_succ k))

private lemma isCapSeq_prefix_of_snoc {l : ℕ} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)} (hq : IsCapSeq (Fin.snoc q t)) : IsCapSeq q := by
  have heq : q = (Fin.snoc q t) ∘ Fin.castLEOrderEmb (Nat.le_succ l) := by
    ext i
    have h : Fin.castLEOrderEmb (Nat.le_succ l) i = i.castSucc := rfl
    rw [Function.comp_apply, h, Fin.snoc_castSucc]
  rw [heq]
  exact hq.comp_orderEmbedding (Fin.castLEOrderEmb (Nat.le_succ l))

private lemma range_fin_snoc {α : Type*} {n : ℕ} (p : Fin n → α) (x : α) :
    Set.range (Fin.snoc p x) = insert x (Set.range p) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact Fin.lastCases (by simp) (fun j ↦ Or.inr ⟨j, by simp⟩) i
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last n, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

private lemma range_fin_cons {α : Type*} {n : ℕ} (x : α) (p : Fin n → α) :
    Set.range (Fin.cons x p) = insert x (Set.range p) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact Fin.cases (by simp) (fun j ↦ Or.inr ⟨j, by simp⟩) i
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨j.succ, by simp⟩

/-- **Right-endpoint extension polygon gluing**: given `2 ≤ k, l`, a strictly positively convex
`separatedCupCapPolygon p q` with `p 0 0 ≠ q 0 0`, and a point `t` extending `p` to a cup
`Fin.snoc p t` and `q` to a cap `Fin.snoc q t`, the extended polygon
`separatedCupCapPolygon p (Fin.snoc q t)` with vertices `(p 0, ..., p (k - 1), t, q (l - 1), ...,
q 0)` is strictly positively convex with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_cupCap_common_right {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hpoly : (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation)
    (hpq0 : p ⟨0, by omega⟩ 0 ≠ q ⟨0, by omega⟩ 0)
    (hp : IsCupSeq (Fin.snoc p t)) (hq : IsCapSeq (Fin.snoc q t)) :
    (separatedCupCapPolygon p (Fin.snoc q t)).IsStrictlyPosConvex stdPlaneOrientation := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  have hp0_seq : IsCupSeq p := isCupSeq_prefix_of_snoc hp
  have hq0_seq : IsCapSeq q := isCapSeq_prefix_of_snoc hq
  rcases lt_or_gt_of_ne hpq0 with hlt | hgt
  · have hbelow : StrictBelowLine (q 0) (q 1) (p 0) := by
      let iq1 : Fin ((k' + 2) + (l' + 2)) := ⟨k' + l' + 2, by omega⟩
      let ir : Fin ((k' + 2) + (l' + 2)) := ⟨k' + l' + 3, by omega⟩
      let ip0 : Fin ((k' + 2) + (l' + 2)) := ⟨0, by omega⟩
      have hiq1_val : iq1.val = k' + l' + 2 := rfl
      have hir_val : ir.val = k' + l' + 3 := rfl
      have hip0_val : ip0.val = 0 := rfl
      have hrot : finRotate ((k' + 2) + (l' + 2)) iq1 = ir :=
        finRotate_eq_of_lt iq1 (by rw [hiq1_val]; omega)
      have hmem := hpoly.vertex_mem_openEdgeHalfPlane iq1 ip0
        (Fin.ne_of_val_ne (by rw [hip0_val, hiq1_val]; omega))
        (by rw [hrot]; exact Fin.ne_of_val_ne (by rw [hip0_val, hir_val]; omega))
      have hir_ge : k' + 2 ≤ ir.val := by rw [hir_val]; omega
      have hiq1_ge : k' + 2 ≤ iq1.val := by rw [hiq1_val]; omega
      have hip0_lt : ip0.val < k' + 2 := by rw [hip0_val]; omega
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot,
        separatedCupCapPolygon_apply_ge hir_ge,
        separatedCupCapPolygon_apply_ge hiq1_ge,
        separatedCupCapPolygon_apply_lt hip0_lt] at hmem
      have hq1_lt : k' + 2 + (l' + 2) - 1 - iq1.val < l' + 2 := by rw [hiq1_val]; omega
      have hq0_lt : k' + 2 + (l' + 2) - 1 - ir.val < l' + 2 := by rw [hir_val]; omega
      have hq1_eq : (⟨k' + 2 + (l' + 2) - 1 - iq1.val, hq1_lt⟩ : Fin (l' + 2)) = 1 :=
        Fin.ext (by
          change k' + 2 + (l' + 2) - 1 - iq1.val = (1 : Fin (l' + 2)).val
          rw [hiq1_val, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < l' + 2)]; omega)
      have hq0_eq : (⟨k' + 2 + (l' + 2) - 1 - ir.val, hq0_lt⟩ : Fin (l' + 2)) = 0 :=
        Fin.ext (by
          change k' + 2 + (l' + 2) - 1 - ir.val = (0 : Fin (l' + 2)).val
          rw [hir_val, Fin.val_zero]; omega)
      have hp0_eq : (⟨ip0.val, hip0_lt⟩ : Fin (k' + 2)) = 0 :=
        Fin.ext (by change ip0.val = (0 : Fin (k' + 2)).val; rw [hip0_val, Fin.val_zero])
      rw [hq1_eq, hq0_eq, hp0_eq] at hmem
      have hswap : stdPlaneOrientation.areaForm (q 1 - q 0) (p 0 - q 0) < 0 := by
        change 0 < stdPlaneOrientation.areaForm (q 0 - q 1) (p 0 - q 1) at hmem
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hmem ⊢; linarith
      exact (strictBelowLine_iff_areaForm_neg (hq0_seq.1 (fin_zero_lt_one l'))).mpr hswap
    have hcap : IsCapSeq (Fin.cons (p 0) (Fin.snoc q t)) :=
      isCapSeq_cons hq (by rw [Fin.snoc_apply_zero]; exact hlt)
        (by rw [Fin.snoc_apply_zero, show (1 : Fin (l' + 3)) = (1 : Fin (l' + 2)).castSucc from
              rfl, Fin.snoc_castSucc]; exact hbelow)
    have hsc := isStrictlyPosConvex_cupCapPolygon (by omega : 1 ≤ (k' + 1) + (l' + 2))
      hp hcap (by simp [Fin.snoc_apply_zero]) (by simp)
    have heq : polygonCast (by omega : (k' + 1) + (l' + 2) + 2 = (k' + 2) + (l' + 3))
        (cupCapPolygon (by omega : 1 ≤ (k' + 1) + (l' + 2))
          (Fin.snoc p t) (Fin.cons (p 0) (Fin.snoc q t))) =
        separatedCupCapPolygon p (Fin.snoc q t) := by
      refine Polygon.ext fun i ↦ ?_
      rw [polygonCast_apply]
      by_cases hi : i.val < k' + 2
      · rw [cupCapPolygon_apply_lt (by simp; omega), separatedCupCapPolygon_apply_lt hi]
        exact fin_snoc_apply_of_lt p t _ (by simp; omega)
      · by_cases hik : i.val = k' + 2
        · rw [cupCapPolygon_apply_lt (by simp; omega), separatedCupCapPolygon_apply_ge (by omega)]
          rw [show (⟨(Fin.cast _ i).val, _⟩ : Fin (k' + 3)) = Fin.last (k' + 2) from
              Fin.ext (by simp [hik]), Fin.snoc_last,
            show (⟨k' + 2 + (l' + 3) - 1 - i.val, _⟩ : Fin (l' + 3)) = Fin.last (l' + 2) from
              Fin.ext (by simp [hik]), Fin.snoc_last]
        · rw [cupCapPolygon_apply_ge (by simp; omega), separatedCupCapPolygon_apply_ge (by omega)]
          rw [fin_cons_apply_of_pos _ _ _ (by simp; omega)]
          exact congrArg (Fin.snoc q t) (Fin.ext (by simp; omega))
    rw [← heq]
    exact (isStrictlyPosConvex_polygonCast_iff _ _ _).mpr hsc
  · have habove : StrictAboveLine (p 0) (p 1) (q 0) := by
      let ip0 : Fin ((k' + 2) + (l' + 2)) := ⟨0, by omega⟩
      let i1 : Fin ((k' + 2) + (l' + 2)) := ⟨1, by omega⟩
      let iq0 : Fin ((k' + 2) + (l' + 2)) := ⟨k' + l' + 3, by omega⟩
      have hip0_val : ip0.val = 0 := rfl
      have hi1_val : i1.val = 1 := rfl
      have hiq0_val : iq0.val = k' + l' + 3 := rfl
      have hrot : finRotate ((k' + 2) + (l' + 2)) ip0 = i1 :=
        finRotate_eq_of_lt ip0 (by rw [hip0_val]; omega)
      have hmem := hpoly.vertex_mem_openEdgeHalfPlane ip0 iq0
        (Fin.ne_of_val_ne (by rw [hip0_val, hiq0_val]; omega))
        (by rw [hrot]; exact Fin.ne_of_val_ne (by rw [hi1_val, hiq0_val]; omega))
      have hi1_lt : i1.val < k' + 2 := by rw [hi1_val]; omega
      have hip0_lt : ip0.val < k' + 2 := by rw [hip0_val]; omega
      have hiq0_ge : k' + 2 ≤ iq0.val := by rw [hiq0_val]; omega
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, hrot,
        separatedCupCapPolygon_apply_lt hi1_lt,
        separatedCupCapPolygon_apply_lt hip0_lt,
        separatedCupCapPolygon_apply_ge hiq0_ge] at hmem
      have hq0_lt : k' + 2 + (l' + 2) - 1 - iq0.val < l' + 2 := by rw [hiq0_val]; omega
      have hp1_eq : (⟨i1.val, hi1_lt⟩ : Fin (k' + 2)) = 1 :=
        Fin.ext (by
          change i1.val = (1 : Fin (k' + 2)).val
          rw [hi1_val, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k' + 2)])
      have hp0_eq : (⟨ip0.val, hip0_lt⟩ : Fin (k' + 2)) = 0 :=
        Fin.ext (by change ip0.val = (0 : Fin (k' + 2)).val; rw [hip0_val, Fin.val_zero])
      have hq0_eq : (⟨k' + 2 + (l' + 2) - 1 - iq0.val, hq0_lt⟩ : Fin (l' + 2)) = 0 :=
        Fin.ext (by
          change k' + 2 + (l' + 2) - 1 - iq0.val = (0 : Fin (l' + 2)).val
          rw [hiq0_val, Fin.val_zero]; omega)
      rw [hp1_eq, hp0_eq, hq0_eq] at hmem
      exact (strictAboveLine_iff_areaForm_pos (hp0_seq.1 (fin_zero_lt_one k'))).mpr hmem
    have hcup : IsCupSeq (Fin.cons (q 0) (Fin.snoc p t)) :=
      isCupSeq_cons hp (by rw [Fin.snoc_apply_zero]; exact hgt)
        (by rw [Fin.snoc_apply_zero, show (1 : Fin (k' + 3)) = (1 : Fin (k' + 2)).castSucc from
              rfl, Fin.snoc_castSucc]; exact habove)
    have hsc := isStrictlyPosConvex_cupCapPolygon (by omega : 1 ≤ (k' + 2) + (l' + 1))
      hcup hq (by simp [Fin.snoc_apply_zero]) (by simp)
    have heq : (polygonCast (by omega : (k' + 2) + (l' + 1) + 2 = (k' + 2) + (l' + 3))
        (cupCapPolygon (by omega : 1 ≤ (k' + 2) + (l' + 1))
          (Fin.cons (q 0) (Fin.snoc p t)) (Fin.snoc q t))).rotate =
        separatedCupCapPolygon p (Fin.snoc q t) := by
      refine Polygon.ext fun i ↦ ?_
      rw [Polygon.rotate_apply, polygonCast_apply, finRotate_apply]
      by_cases hi : i.val < k' + 2
      · have hmod : (i + 1).val = i.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.val + 1 < (k' + 2) + (l' + 3))]
        rw [cupCapPolygon_apply_lt (by simp [hmod]; omega), separatedCupCapPolygon_apply_lt hi,
          fin_cons_apply_of_pos _ _ _ (by simp [hmod]),
          fin_snoc_apply_of_lt _ _ _ (by simpa [hmod] using hi)]
        exact congrArg p (Fin.ext (by simp [hmod]))
      · by_cases hik : i.val = k' + 2
        · have hmod : (i + 1).val = k' + 3 := by
            simp [Fin.val_add, hik, Nat.mod_eq_of_lt (by omega : k' + 3 < (k' + 2) + (l' + 3))]
          rw [cupCapPolygon_apply_lt (by simp [hmod]),
            separatedCupCapPolygon_apply_ge (by omega)]
          rw [show (⟨(Fin.cast _ (i + 1)).val, _⟩ : Fin (k' + 4)) = (Fin.last (k' + 2)).succ from
              Fin.ext (by simp [hmod]), Fin.cons_succ, Fin.snoc_last,
            show (⟨k' + 2 + (l' + 3) - 1 - i.val, _⟩ : Fin (l' + 3)) = Fin.last (l' + 2) from
              Fin.ext (by simp [hik]), Fin.snoc_last]
        · by_cases hil : i.val = k' + l' + 4
          · have hmod : (i + 1).val = 0 := by
              simp only [Fin.val_add, Fin.val_one',
                Nat.mod_eq_of_lt (by omega : 1 < (k' + 2) + (l' + 3)), hil]
              rw [show k' + l' + 4 + 1 = (k' + 2) + (l' + 3) by omega, Nat.mod_self]
            rw [cupCapPolygon_apply_lt (by simp [hmod]),
              separatedCupCapPolygon_apply_ge (by omega)]
            rw [show (⟨(Fin.cast _ (i + 1)).val, _⟩ : Fin (k' + 4)) = 0 from
                Fin.ext (by simp [hmod]), Fin.cons_zero,
              show (⟨k' + 2 + (l' + 3) - 1 - i.val, _⟩ : Fin (l' + 3)) =
                (0 : Fin (l' + 2)).castSucc from Fin.ext (by simp [hil]; omega),
              Fin.snoc_castSucc]
          · have hmod : (i + 1).val = i.val + 1 := by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.val + 1 < (k' + 2) + (l' + 3))]
            rw [cupCapPolygon_apply_ge (by simp [hmod]; omega),
              separatedCupCapPolygon_apply_ge (by omega)]
            exact congrArg (Fin.snoc q t) (Fin.ext (by simp [hmod]; omega))
    rw [← heq, Polygon.isStrictlyPosConvex_rotate_iff, isStrictlyPosConvex_polygonCast_iff]
    exact hsc

/-- **Right-endpoint extension convex position**: under the hypotheses of
`isStrictlyPosConvex_cupCap_common_right`, `insert t (Set.range p ∪ Set.range q)` is in convex
position. -/
theorem isInPlanarConvexPosition_cupCap_common_right {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hpoly : (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation)
    (hpq0 : p ⟨0, by omega⟩ 0 ≠ q ⟨0, by omega⟩ 0)
    (hp : IsCupSeq (Fin.snoc p t)) (hq : IsCapSeq (Fin.snoc q t)) :
    IsInPlanarConvexPosition (insert t (Set.range p ∪ Set.range q)) := by
  have hset : (separatedCupCapPolygon p (Fin.snoc q t)).vertexSet =
      insert t (Set.range p ∪ Set.range q) := by
    rw [separatedCupCapPolygon_vertexSet, range_fin_snoc, Set.union_insert]
  rw [← hset]
  exact (isStrictlyPosConvex_cupCap_common_right hk hl hpoly hpq0 hp hq).isInPlanarConvexPosition

/-- **Right-endpoint extension convex $n$-gon**: under the hypotheses of
`isStrictlyPosConvex_cupCap_common_right`, `insert t (Set.range p ∪ Set.range q)` contains a
convex `(k + l + 1)`-gon. -/
theorem hasConvexNGon_cupCap_common_right {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hpoly : (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation)
    (hpq0 : p ⟨0, by omega⟩ 0 ≠ q ⟨0, by omega⟩ 0)
    (hp : IsCupSeq (Fin.snoc p t)) (hq : IsCapSeq (Fin.snoc q t)) :
    HasConvexNGon (insert t (Set.range p ∪ Set.range q)) (k + l + 1) := by
  have hset : (separatedCupCapPolygon p (Fin.snoc q t)).vertexSet =
      insert t (Set.range p ∪ Set.range q) := by
    rw [separatedCupCapPolygon_vertexSet, range_fin_snoc, Set.union_insert]
  rw [← hset]
  exact (isStrictlyPosConvex_cupCap_common_right hk hl hpoly hpq0 hp hq).hasConvexNGon

private lemma isStrictlyPosConvex_rotate_iterate_iff {E P : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    [AddTorsor E P] (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) (m : ℕ) :
    (Polygon.rotate^[m] poly).IsStrictlyPosConvex o ↔ poly.IsStrictlyPosConvex o := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Polygon.isStrictlyPosConvex_rotate_iff, ih]

private lemma rotate_iterate_apply {P : Type*} {n : ℕ} [NeZero n]
    (poly : Polygon P n) (m : ℕ) (i : Fin n) :
    (Polygon.rotate^[m] poly) i = poly (i + Fin.ofNat n m) := by
  induction m generalizing i with
  | zero => simp [Fin.ofNat]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih, finRotate_apply]
    congr 1
    refine Fin.ext ?_
    simp only [Fin.val_add, Fin.val_one']
    change ((i.val + 1 % n) % n + m % n) % n = (i.val + (m + 1) % n) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm (1 % n) m,
      ← Nat.add_assoc, Nat.add_mod_mod]
    conv_rhs => rw [Nat.add_mod_mod, ← Nat.add_assoc]

private lemma separatedCupCapPolygon_reflectX_rev {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) (q : Fin l → EuclideanSpace ℝ (Fin 2)) :
    Polygon.rotate^[l + 1] ((separatedCupCapPolygon p q).reverse.map planarReflectX) =
      separatedCupCapPolygon (planarReflectX ∘ p ∘ Fin.rev) (planarReflectX ∘ q ∘ Fin.rev) := by
  have : NeZero (k + l) := ⟨by omega⟩
  refine Polygon.ext fun i ↦ ?_
  rw [rotate_iterate_apply, Polygon.map_apply, Polygon.reverse_apply]
  let a : Fin (k + l) := i + Fin.ofNat (k + l) (l + 1)
  let idx : Fin (k + l) := -a
  change planarReflectX (separatedCupCapPolygon p q idx) =
    separatedCupCapPolygon (planarReflectX ∘ p ∘ Fin.rev) (planarReflectX ∘ q ∘ Fin.rev) i
  have ha_val : a.val = (i.val + (l + 1)) % (k + l) := by
    simp only [a, Fin.val_add]
    change (i.val + (l + 1) % (k + l)) % (k + l) = (i.val + (l + 1)) % (k + l)
    rw [Nat.add_mod_mod]
  by_cases hi : i.val < k
  · rw [separatedCupCapPolygon_apply_lt hi]
    by_cases heq : i.val + l + 1 = k + l
    · have ha0 : a = 0 := Fin.ext (by
        rw [ha_val, show i.val + (l + 1) = k + l by omega, Nat.mod_self]; rfl)
      have hidx0 : idx = 0 := by simp [idx, ha0]
      have hidx_val : idx.val = 0 := by rw [hidx0, Fin.val_zero]
      have hidx_lt : idx.val < k := by rw [hidx_val]; omega
      rw [separatedCupCapPolygon_apply_lt hidx_lt]
      simp only [Function.comp_apply, Fin.rev]
      exact congrArg (fun x ↦ planarReflectX (p x))
        (Fin.ext (by change idx.val = k - (i.val + 1); rw [hidx_val]; omega))
    · have ha_nz : a ≠ 0 := Fin.ne_of_val_ne (by
        rw [ha_val, Nat.mod_eq_of_lt (by omega)]; simp only [Fin.val_zero]; omega)
      have hidx_eq : idx.val = k - 1 - i.val := by
        simp only [idx, Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h ha_nz), ha_val,
          Nat.mod_eq_of_lt (by omega : i.val + (l + 1) < k + l)]
        omega
      rw [separatedCupCapPolygon_apply_lt (by omega)]
      simp only [Function.comp_apply, Fin.rev]
      exact congrArg (fun x ↦ planarReflectX (p x)) (Fin.ext (by dsimp; rw [hidx_eq]; omega))
  · have ha_mod : a.val = i.val + l + 1 - (k + l) := by
      have hdecomp : i.val + (l + 1) = (k + l) + (i.val + l + 1 - (k + l)) := by omega
      rw [ha_val, hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have ha_nz : a ≠ 0 := Fin.ne_of_val_ne (by rw [ha_mod]; simp only [Fin.val_zero]; omega)
    have hidx_eq : idx.val = 2 * k + l - 1 - i.val := by
      simp only [idx, Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h ha_nz), ha_mod]; omega
    have hi_ge : k ≤ i.val := by omega
    have hidx_ge : k ≤ idx.val := by omega
    rw [separatedCupCapPolygon_apply_ge hi_ge, separatedCupCapPolygon_apply_ge hidx_ge]
    simp only [Function.comp_apply, Fin.rev]
    exact congrArg (fun x ↦ planarReflectX (q x)) (Fin.ext (by dsimp; rw [hidx_eq]; omega))

/-- **Left-endpoint extension polygon gluing**: given `2 ≤ k, l`, a strictly positively convex
`separatedCupCapPolygon p q` with `p ⟨k - 1, _⟩ 0 ≠ q ⟨l - 1, _⟩ 0`, and a point `t` prepending to
a cup `Fin.cons t p` and a cap `Fin.cons t q`, the extended polygon
`separatedCupCapPolygon p (Fin.cons t q)` is strictly positively convex with respect to
`stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_cupCap_common_left {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hpoly : (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation)
    (hpqlast : p ⟨k - 1, by omega⟩ 0 ≠ q ⟨l - 1, by omega⟩ 0)
    (hp : IsCupSeq (Fin.cons t p)) (hq : IsCapSeq (Fin.cons t q)) :
    (separatedCupCapPolygon p (Fin.cons t q)).IsStrictlyPosConvex stdPlaneOrientation := by
  let p' : Fin k → EuclideanSpace ℝ (Fin 2) := planarReflectX ∘ p ∘ Fin.rev
  let q' : Fin l → EuclideanSpace ℝ (Fin 2) := planarReflectX ∘ q ∘ Fin.rev
  let t' : EuclideanSpace ℝ (Fin 2) := planarReflectX t
  have hpoly' : (separatedCupCapPolygon p' q').IsStrictlyPosConvex stdPlaneOrientation := by
    rw [← separatedCupCapPolygon_reflectX_rev (by omega) (by omega) p q,
      isStrictlyPosConvex_rotate_iterate_iff, isStrictlyPosConvex_reverse_map_planarReflectX_iff]
    exact hpoly
  have hpq0' : p' ⟨0, by omega⟩ 0 ≠ q' ⟨0, by omega⟩ 0 := by
    simp only [p', q', Function.comp_apply, planarReflectX_apply_zero]
    have h1 : (⟨0, by omega⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
    have h2 : (⟨0, by omega⟩ : Fin l).rev = ⟨l - 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
    rw [h1, h2]
    exact neg_inj.ne.mpr hpqlast
  have hp' : IsCupSeq (Fin.snoc p' t') := by
    have heq : Fin.snoc p' t' = planarReflectX ∘ (Fin.cons t p) ∘ Fin.rev := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, Fin.cons_rev]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [p', t']
    rw [heq]
    exact (isCupSeq_planarReflectX_comp_rev_iff _).mpr hp
  have hq' : IsCapSeq (Fin.snoc q' t') := by
    have heq : Fin.snoc q' t' = planarReflectX ∘ (Fin.cons t q) ∘ Fin.rev := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, Fin.cons_rev]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [q', t']
    rw [heq]
    exact (isCapSeq_planarReflectX_comp_rev_iff _).mpr hq
  have hright := isStrictlyPosConvex_cupCap_common_right hk hl hpoly' hpq0' hp' hq'
  have hback : separatedCupCapPolygon p (Fin.cons t q) =
      Polygon.rotate^[l + 2] ((separatedCupCapPolygon p' (Fin.snoc q' t')).reverse.map
        planarReflectX) := by
    have hsnoc_eq : Fin.snoc q' t' = planarReflectX ∘ (Fin.cons t q) ∘ Fin.rev := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, Fin.cons_rev]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [q', t']
    have hrev := separatedCupCapPolygon_reflectX_rev (by omega : 1 ≤ k) (by omega : 1 ≤ l + 1)
      p (Fin.cons t q)
    have hrev' : Polygon.rotate^[l + 2]
        ((separatedCupCapPolygon p (Fin.cons t q)).reverse.map planarReflectX) =
        separatedCupCapPolygon p' (Fin.snoc q' t') := by
      simpa [p', hsnoc_eq] using hrev
    rw [← hrev']
    have : NeZero (k + (l + 1)) := ⟨by omega⟩
    refine Polygon.ext fun i ↦ ?_
    rw [rotate_iterate_apply, Polygon.map_apply, Polygon.reverse_apply, rotate_iterate_apply,
      Polygon.map_apply, Polygon.reverse_apply, planarReflectX_involutive]
    congr 1; abel
  rw [hback, isStrictlyPosConvex_rotate_iterate_iff,
    isStrictlyPosConvex_reverse_map_planarReflectX_iff]
  exact hright

/-- **Left-endpoint extension convex position**: under the hypotheses of
`isStrictlyPosConvex_cupCap_common_left`, `insert t (Set.range p ∪ Set.range q)` is in convex
position. -/
theorem isInPlanarConvexPosition_cupCap_common_left {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hpoly : (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation)
    (hpqlast : p ⟨k - 1, by omega⟩ 0 ≠ q ⟨l - 1, by omega⟩ 0)
    (hp : IsCupSeq (Fin.cons t p)) (hq : IsCapSeq (Fin.cons t q)) :
    IsInPlanarConvexPosition (insert t (Set.range p ∪ Set.range q)) := by
  have hset : (separatedCupCapPolygon p (Fin.cons t q)).vertexSet =
      insert t (Set.range p ∪ Set.range q) := by
    rw [separatedCupCapPolygon_vertexSet, range_fin_cons, Set.union_insert]
  rw [← hset]
  exact (isStrictlyPosConvex_cupCap_common_left hk hl hpoly hpqlast hp hq).isInPlanarConvexPosition

/-- **Left-endpoint extension convex $n$-gon**: under the hypotheses of
`isStrictlyPosConvex_cupCap_common_left`, `insert t (Set.range p ∪ Set.range q)` contains a
convex `(k + l + 1)`-gon. -/
theorem hasConvexNGon_cupCap_common_left {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} {q : Fin l → EuclideanSpace ℝ (Fin 2)}
    {t : EuclideanSpace ℝ (Fin 2)}
    (hpoly : (separatedCupCapPolygon p q).IsStrictlyPosConvex stdPlaneOrientation)
    (hpqlast : p ⟨k - 1, by omega⟩ 0 ≠ q ⟨l - 1, by omega⟩ 0)
    (hp : IsCupSeq (Fin.cons t p)) (hq : IsCapSeq (Fin.cons t q)) :
    HasConvexNGon (insert t (Set.range p ∪ Set.range q)) (k + l + 1) := by
  have hset : (separatedCupCapPolygon p (Fin.cons t q)).vertexSet =
      insert t (Set.range p ∪ Set.range q) := by
    rw [separatedCupCapPolygon_vertexSet, range_fin_cons, Set.union_insert]
  rw [← hset]
  exact (isStrictlyPosConvex_cupCap_common_left hk hl hpoly hpqlast hp hq).hasConvexNGon

end CommonEndpointGluing

end EuclideanGeometry
