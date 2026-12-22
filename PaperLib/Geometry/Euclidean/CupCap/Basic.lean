module

public import PaperLib.Geometry.Euclidean.CrescentConfiguration
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Generic Point Sets, Slopes, Line Sides, Cups, and Caps

This module formalizes planar coordinates, slope/area-form identities, generic point sets,
affine and rotational transformation laws, and structural properties of planar cups and caps:

* **Planar coordinates, slopes, line sides, and generic sets**:
  `EuclideanGeometry.ext_fin_two`, `EuclideanGeometry.planarPoint_injective`,
  `EuclideanGeometry.planarSlope`, `EuclideanGeometry.StrictAboveLine`,
  `EuclideanGeometry.StrictBelowLine`, `EuclideanGeometry.IsPlanarGeneric`,
  `EuclideanGeometry.planarAnisoScale`, `EuclideanGeometry.planarVertShear`,
  `EuclideanGeometry.planarReflectY`, and `EuclideanGeometry.planarRotate` with invariance laws.
* **Planar cups and caps**: `EuclideanGeometry.IsCupSeq`, `EuclideanGeometry.IsCapSeq`,
  `EuclideanGeometry.IsCup`, `EuclideanGeometry.IsCap`, all-pairs slope monotonicity, subsequence
  and subset heredity, strict chord convexity/concavity, the cup--cap intersection bound
  `|C₁ ∩ C₂| ≤ 2`, small-size characterizations, and the $3$-point dichotomy.

## Main declarations

* `EuclideanGeometry.planarSlope`,
  `EuclideanGeometry.StrictAboveLine`, `EuclideanGeometry.StrictBelowLine`,
  `EuclideanGeometry.IsPlanarGeneric`, `EuclideanGeometry.planarRotate`,
  `EuclideanGeometry.planarRotateAffineEquiv`.
* `EuclideanGeometry.IsCupSeq`, `EuclideanGeometry.IsCapSeq`, `EuclideanGeometry.IsCup`,
  `EuclideanGeometry.IsCap`, `EuclideanGeometry.IsCupSeq.planarSlope_lt_of_le`,
  `EuclideanGeometry.IsCapSeq.planarSlope_lt_of_le`, `EuclideanGeometry.IsCup.subset`,
  `EuclideanGeometry.IsCap.subset`, `EuclideanGeometry.card_inter_le_two_of_isCup_of_isCap`,
  `EuclideanGeometry.isCup_or_isCap_of_card_three`.

## References

* Gábor Damásdi, Zichao Dong, Manfred Scheucher, Ji Zeng, *Saturation results around the
  Erdős–Szekeres problem*, arXiv:2312.01223 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open scoped EuclideanSpace

/-! ### Planar Coordinates, Slopes, and Line-Side Predicates -/

section PlanarCoordinates

/-- Extensionality for two points in `EuclideanSpace ℝ (Fin 2)` via their two coordinates. -/
theorem ext_fin_two {p q : EuclideanSpace ℝ (Fin 2)} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i; exacts [h0, h1]

/-- `Function.Injective` uncurried form for `EuclideanGeometry.planarPoint`. -/
theorem planarPoint_injective : Function.Injective (fun q : ℝ × ℝ ↦ planarPoint q.1 q.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; rcases planarPoint_inj.mp h with ⟨rfl, rfl⟩; rfl

/-- Slope `(q 1 - p 1) / (q 0 - p 0)` of the chord between `p` and `q` in
`EuclideanSpace ℝ (Fin 2)` (totalized to `0` when `p 0 = q 0`; geometric slope lemmas assume
`p 0 ≠ q 0` or `p 0 < q 0`). -/
@[expose] noncomputable def planarSlope (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 1 - p 1) / (q 0 - p 0)

theorem planarSlope_def (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope p q = (q 1 - p 1) / (q 0 - p 0) := rfl

@[simp, grind =]
theorem planarSlope_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    planarSlope (planarPoint x₁ y₁) (planarPoint x₂ y₂) = (y₂ - y₁) / (x₂ - x₁) := by
  simp [planarSlope_def]

/-- Symmetry of `EuclideanGeometry.planarSlope` in its two arguments. -/
theorem planarSlope_comm (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope p q = planarSlope q p := by
  simp only [planarSlope_def]; rw [← neg_div_neg_eq (q 1 - p 1) (q 0 - p 0)]; ring_nf

/-- Slope convexity on `x(p) < x(q) < x(r)`:
`planarSlope p q < planarSlope q r ↔ planarSlope p q < planarSlope p r`. -/
theorem planarSlope_lt_iff_left {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0)
    (hqr : q 0 < r 0) :
    planarSlope p q < planarSlope q r ↔ planarSlope p q < planarSlope p r := by
  have h1 : 0 < q 0 - p 0 := sub_pos.mpr hpq
  have h2 : 0 < r 0 - q 0 := sub_pos.mpr hqr
  have h3 : 0 < r 0 - p 0 := sub_pos.mpr (hpq.trans hqr)
  simp only [planarSlope_def]
  rw [div_lt_div_iff₀ h1 h2, div_lt_div_iff₀ h1 h3]
  constructor <;> intro h <;> nlinarith

/-- Slope convexity on `x(p) < x(q) < x(r)`:
`planarSlope p q < planarSlope q r ↔ planarSlope p r < planarSlope q r`. -/
theorem planarSlope_lt_iff_right {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0)
    (hqr : q 0 < r 0) :
    planarSlope p q < planarSlope q r ↔ planarSlope p r < planarSlope q r := by
  have h1 : 0 < q 0 - p 0 := sub_pos.mpr hpq
  have h2 : 0 < r 0 - q 0 := sub_pos.mpr hqr
  have h3 : 0 < r 0 - p 0 := sub_pos.mpr (hpq.trans hqr)
  simp only [planarSlope_def]
  rw [div_lt_div_iff₀ h1 h2, div_lt_div_iff₀ h3 h2]
  constructor <;> intro h <;> nlinarith

/-- Point `r` lies strictly above the non-vertical affine line through `p` and `q`. -/
@[expose] def StrictAboveLine (p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 ≠ q 0 ∧ p 1 + planarSlope p q * (r 0 - p 0) < r 1

theorem strictAboveLine_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    StrictAboveLine p q r = (p 0 ≠ q 0 ∧ p 1 + planarSlope p q * (r 0 - p 0) < r 1) := rfl

@[simp, grind =]
theorem strictAboveLine_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    StrictAboveLine p q r ↔ p 0 ≠ q 0 ∧ p 1 + planarSlope p q * (r 0 - p 0) < r 1 := Iff.rfl

/-- Point `r` lies strictly below the non-vertical affine line through `p` and `q`. -/
@[expose] def StrictBelowLine (p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 ≠ q 0 ∧ r 1 < p 1 + planarSlope p q * (r 0 - p 0)

theorem strictBelowLine_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    StrictBelowLine p q r = (p 0 ≠ q 0 ∧ r 1 < p 1 + planarSlope p q * (r 0 - p 0)) := rfl

@[simp, grind =]
theorem strictBelowLine_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    StrictBelowLine p q r ↔ p 0 ≠ q 0 ∧ r 1 < p 1 + planarSlope p q * (r 0 - p 0) := Iff.rfl

private lemma line_intercept_eq_of_ne {a b c : EuclideanSpace ℝ (Fin 2)} (hne : a 0 ≠ b 0) :
    b 1 + planarSlope b a * (c 0 - b 0) = a 1 + planarSlope a b * (c 0 - a 0) := by
  have hsub : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [planarSlope_comm a b, planarSlope_def]
  field_simp [hsub]; ring

/-- Symmetry of `EuclideanGeometry.StrictAboveLine` in `p` and `q`. -/
theorem strictAboveLine_comm {p q r : EuclideanSpace ℝ (Fin 2)} :
    StrictAboveLine p q r ↔ StrictAboveLine q p r := by
  have aux : ∀ a b c : EuclideanSpace ℝ (Fin 2), StrictAboveLine a b c → StrictAboveLine b a c :=
    fun a b c ⟨hne, hlt⟩ ↦ ⟨hne.symm, by rw [line_intercept_eq_of_ne hne]; exact hlt⟩
  exact ⟨aux p q r, aux q p r⟩

/-- Symmetry of `EuclideanGeometry.StrictBelowLine` in `p` and `q`. -/
theorem strictBelowLine_comm {p q r : EuclideanSpace ℝ (Fin 2)} :
    StrictBelowLine p q r ↔ StrictBelowLine q p r := by
  have aux : ∀ a b c : EuclideanSpace ℝ (Fin 2), StrictBelowLine a b c → StrictBelowLine b a c :=
    fun a b c ⟨hne, hlt⟩ ↦ ⟨hne.symm, by rw [line_intercept_eq_of_ne hne]; exact hlt⟩
  exact ⟨aux p q r, aux q p r⟩

private lemma areaForm_eq_sub_mul_line_residual {p q r : EuclideanSpace ℝ (Fin 2)}
    (hne : p 0 ≠ q 0) :
    stdPlaneOrientation.areaForm (q - p) (r - p) =
      (q 0 - p 0) * (r 1 - (p 1 + planarSlope p q * (r 0 - p 0))) := by
  have hsub : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply, planarSlope_def]
  field_simp [hsub]; ring

/-- When `p 0 < q 0`, `r` lies strictly above `aff(p, q)` iff
`0 < stdPlaneOrientation.areaForm (q - p) (r - p)`. -/
theorem strictAboveLine_iff_areaForm_pos {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0) :
    StrictAboveLine p q r ↔ 0 < stdPlaneOrientation.areaForm (q - p) (r - p) := by
  have hpos : 0 < q 0 - p 0 := sub_pos.mpr hpq
  rw [strictAboveLine_iff, areaForm_eq_sub_mul_line_residual hpq.ne]
  exact ⟨fun ⟨_, hlt⟩ ↦ mul_pos hpos (sub_pos.mpr hlt),
    fun hmul ↦ ⟨hpq.ne, sub_pos.mp ((mul_pos_iff_of_pos_left hpos).mp hmul)⟩⟩

/-- When `p 0 < q 0`, `r` lies strictly below `aff(p, q)` iff
`stdPlaneOrientation.areaForm (q - p) (r - p) < 0`. -/
theorem strictBelowLine_iff_areaForm_neg {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0) :
    StrictBelowLine p q r ↔ stdPlaneOrientation.areaForm (q - p) (r - p) < 0 := by
  have hpos : 0 < q 0 - p 0 := sub_pos.mpr hpq
  rw [strictBelowLine_iff, areaForm_eq_sub_mul_line_residual hpq.ne]
  exact ⟨fun ⟨_, hlt⟩ ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt),
    fun hm ↦ ⟨hpq.ne, sub_neg.mp ((mul_neg_iff.mp hm).elim (·.2) (fun h ↦ absurd h.1 hpos.not_gt))⟩⟩

/-- Determinant factorization for `p 0 ≠ q 0` and `q 0 ≠ r 0`. -/
theorem areaForm_eq_mul_planarSlope_sub {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0)
    (hqr : q 0 ≠ r 0) :
    stdPlaneOrientation.areaForm (q - p) (r - p) =
      (q 0 - p 0) * (r 0 - q 0) * (planarSlope q r - planarSlope p q) := by
  have h1 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : r 0 - q 0 ≠ 0 := sub_ne_zero.mpr hqr.symm
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply, planarSlope_def]
  field_simp [h1, h2]; ring

/-- When `p 0 < q 0` and `q 0 < r 0`, `0 < areaForm (q - p) (r - p)` iff
`planarSlope p q < planarSlope q r`. -/
theorem areaForm_pos_iff_planarSlope_lt {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0)
    (hqr : q 0 < r 0) :
    0 < stdPlaneOrientation.areaForm (q - p) (r - p) ↔ planarSlope p q < planarSlope q r := by
  rw [areaForm_eq_mul_planarSlope_sub hpq.ne hqr.ne,
    mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)), sub_pos]

/-- When `p 0 < q 0` and `q 0 < r 0`, `areaForm (q - p) (r - p) < 0` iff
`planarSlope q r < planarSlope p q`. -/
theorem areaForm_neg_iff_planarSlope_lt {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 < q 0)
    (hqr : q 0 < r 0) :
    stdPlaneOrientation.areaForm (q - p) (r - p) < 0 ↔ planarSlope q r < planarSlope p q := by
  rw [areaForm_eq_mul_planarSlope_sub hpq.ne hqr.ne]
  have hpos : 0 < (q 0 - p 0) * (r 0 - q 0) := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)
  exact ⟨fun hmul ↦ sub_neg.mp ((mul_neg_iff.mp hmul).elim (·.2) (fun h ↦ absurd h.1 hpos.not_gt)),
    fun hlt ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)⟩

/-- When `p 0 < q 0 < r 0`, `planarSlope p q < planarSlope q r` iff `StrictAboveLine p q r`. -/
theorem planarSlope_lt_iff_strictAboveLine_right {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    planarSlope p q < planarSlope q r ↔ StrictAboveLine p q r := by
  rw [← areaForm_pos_iff_planarSlope_lt hpq hqr, strictAboveLine_iff_areaForm_pos hpq]

/-- When `p 0 < q 0 < r 0`, `planarSlope p q < planarSlope q r` iff `StrictBelowLine p r q`. -/
theorem planarSlope_lt_iff_strictBelowLine_mid {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    planarSlope p q < planarSlope q r ↔ StrictBelowLine p r q := by
  rw [← areaForm_pos_iff_planarSlope_lt hpq hqr, strictBelowLine_iff_areaForm_neg (hpq.trans hqr),
    stdPlaneOrientation.areaForm_swap (r - p) (q - p)]
  exact ⟨fun h ↦ neg_lt_zero.mpr h, fun h ↦ by linarith⟩

/-- When `p 0 < q 0 < r 0`, `planarSlope p q < planarSlope q r` iff `StrictAboveLine q r p`. -/
theorem planarSlope_lt_iff_strictAboveLine_left {p q r : EuclideanSpace ℝ (Fin 2)}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) :
    planarSlope p q < planarSlope q r ↔ StrictAboveLine q r p := by
  rw [← areaForm_pos_iff_planarSlope_lt hpq hqr, strictAboveLine_iff_areaForm_pos hqr]
  have hid : stdPlaneOrientation.areaForm (r - q) (p - q) =
      stdPlaneOrientation.areaForm (q - p) (r - p) := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  rw [hid]

end PlanarCoordinates

/-! ### Planar General Position and Generic Point Sets -/

section PlanarGeneric

/-- Characterization of `EuclideanSpace.InAffineGeneralPosition` in dimension $2$ via
nonvanishing of `stdPlaneOrientation.areaForm` on pairwise distinct triples. -/
theorem inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.InAffineGeneralPosition S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
        stdPlaneOrientation.areaForm (q - p) (r - p) ≠ 0 := by
  rw [EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent]
  constructor
  · intro h p hp q hq r hr hpq hpr hqr
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := {p, q, r}
    have hTS : (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, T] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : T.card = 3 := by
      simp only [T]; rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    let f : Fin 3 ↪ T :=
      ⟨![⟨p, by simp [T]⟩, ⟨q, by simp [T]⟩, ⟨r, by simp [T]⟩], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp at hab
        · rfl
        · exact absurd (congrArg Subtype.val hab) hpq
        · exact absurd (congrArg Subtype.val hab) hpr
        · exact absurd (congrArg Subtype.val hab) hpq.symm
        · rfl
        · exact absurd (congrArg Subtype.val hab) hqr
        · exact absurd (congrArg Subtype.val hab) hpr.symm
        · exact absurd (congrArg Subtype.val hab) hqr.symm
        · rfl⟩
    have hind3 : AffineIndependent ℝ ![p, q, r] := by
      have hcomp := (h T hTS hcard).comp_embedding f
      have heq : ((↑) : T → EuclideanSpace ℝ (Fin 2)) ∘ f = ![p, q, r] := by
        ext i; fin_cases i <;> rfl
      simpa [heq] using hcomp
    exact (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p q r).mpr hind3
  · intro h T hTS hcard
    let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    have hpair : ∀ i j : Fin 3, i ≠ j → (e i : EuclideanSpace ℝ (Fin 2)) ≠ e j :=
      fun i j hij heq ↦ hij (e.injective (Subtype.ext heq))
    have harea := h (e 0) (hTS (e 0).property) (e 1) (hTS (e 1).property) (e 2) (hTS (e 2).property)
      (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 1 2 (by decide))
    have hind3 := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
      (e 0 : EuclideanSpace ℝ (Fin 2)) (e 1) (e 2)).mp harea
    have heq : ((↑) : T → EuclideanSpace ℝ (Fin 2)) ∘ e =
        ![(e 0 : EuclideanSpace ℝ (Fin 2)), (e 1 : EuclideanSpace ℝ (Fin 2)),
          (e 2 : EuclideanSpace ℝ (Fin 2))] := by
      ext i; fin_cases i <;> rfl
    rw [← heq] at hind3
    exact (affineIndependent_equiv e).mp hind3

/-- Characterization of `EuclideanSpace.InAffineGeneralPosition` in dimension $2$ via
non-collinearity of pairwise distinct triples. -/
theorem inAffineGeneralPosition_fin_two_iff_not_collinear (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.InAffineGeneralPosition S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
        ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  constructor <;> intro h p hp q hq r hr hpq hpr hqr
  · rw [← affineIndependent_iff_not_collinear_set,
      ← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
    exact h p hp q hq r hr hpq hpr hqr
  · change stdPlaneOrientation.areaForm (q -ᵥ p) (r -ᵥ p) ≠ 0
    rw [stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent,
      affineIndependent_iff_not_collinear_set]
    exact h p hp q hq r hr hpq hpr hqr

/-- A planar point set $S \subseteq \mathbb{R}^2$ is **planar generic** if it is in affine
general position and no two distinct points of $S$ share the same $x$-coordinate. -/
@[expose] def IsPlanarGeneric (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  EuclideanSpace.InAffineGeneralPosition S ∧ Set.InjOn (fun p ↦ p 0) S

theorem isPlanarGeneric_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarGeneric S = (EuclideanSpace.InAffineGeneralPosition S ∧ Set.InjOn (fun p ↦ p 0) S) :=
  rfl

@[grind =]
theorem isPlanarGeneric_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarGeneric S ↔ EuclideanSpace.InAffineGeneralPosition S ∧ Set.InjOn (fun p ↦ p 0) S :=
  Iff.rfl

theorem IsPlanarGeneric.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hS₂ : IsPlanarGeneric S₂) (hsub : S₁ ⊆ S₂) : IsPlanarGeneric S₁ :=
  ⟨hS₂.1.subset hsub, hS₂.2.mono hsub⟩

theorem IsPlanarGeneric.inAffineGeneralPosition {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsPlanarGeneric S) : EuclideanSpace.InAffineGeneralPosition S := hS.1

theorem IsPlanarGeneric.fst_ne {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsPlanarGeneric S)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) : p 0 ≠ q 0 :=
  fun h0 ↦ hpq (hS.2 hp hq h0)

theorem IsPlanarGeneric.areaForm_ne_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsPlanarGeneric S) {p q r : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) (hq : q ∈ S)
    (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    stdPlaneOrientation.areaForm (q - p) (r - p) ≠ 0 :=
  (inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero S).mp hS.1 p hp q hq r hr hpq hpr hqr

@[simp]
theorem isPlanarGeneric_empty : IsPlanarGeneric (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]; simp

@[simp]
theorem isPlanarGeneric_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    IsPlanarGeneric ({p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  simp [Set.injOn_singleton]

/-- Any pair of points with distinct $x$-coordinates is planar generic. -/
theorem isPlanarGeneric_pair_of_fst_ne {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) :
    IsPlanarGeneric ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  refine ⟨fun a ha b hb c hc hab hac hbc ↦ ?_, fun a ha b hb h0 ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact absurd h0 hpq | exact absurd h0.symm hpq

/-- Anisotropic scaling $(x, y) \mapsto (\alpha x, \beta y)$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarAnisoScale (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (α * p 0) (β * p 1)

theorem planarAnisoScale_def (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarAnisoScale α β p = planarPoint (α * p 0) (β * p 1) := rfl

@[simp, grind =] theorem planarAnisoScale_apply_zero (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : planarAnisoScale α β p 0 = α * p 0 := by
  simp [planarAnisoScale_def]

@[simp, grind =] theorem planarAnisoScale_apply_one (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : planarAnisoScale α β p 1 = β * p 1 := by
  simp [planarAnisoScale_def]

/-- Vertical shear $(x, y) \mapsto (x, y + m x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarVertShear (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0) (p 1 + m * p 0)

theorem planarVertShear_def (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarVertShear m p = planarPoint (p 0) (p 1 + m * p 0) := rfl

@[simp, grind =] theorem planarVertShear_apply_zero (m : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : planarVertShear m p 0 = p 0 := by
  simp [planarVertShear_def]

@[simp, grind =] theorem planarVertShear_apply_one (m : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : planarVertShear m p 1 = p 1 + m * p 0 := by
  simp [planarVertShear_def]

/-- Horizontal reflection $(x, y) \mapsto (x, -y)$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarReflectY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0) (-p 1)

theorem planarReflectY_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY p = planarPoint (p 0) (-p 1) := rfl

@[simp, grind =] theorem planarReflectY_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY p 0 = p 0 := by
  simp [planarReflectY_def]

@[simp, grind =] theorem planarReflectY_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY p 1 = -p 1 := by
  simp [planarReflectY_def]

@[simp, grind =] theorem planarReflectY_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY (planarReflectY p) = p := by simp [planarReflectY_def]

theorem planarReflectY_injective : Function.Injective planarReflectY :=
  fun p q h ↦ by simpa using congrArg planarReflectY h

theorem planarAnisoScale_injective {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Function.Injective (planarAnisoScale α β) := fun p q h ↦ by
  rw [ext_fin_two] at h ⊢
  simp only [planarAnisoScale_apply_zero, planarAnisoScale_apply_one] at h
  exact ⟨mul_left_cancel₀ hα h.1, mul_left_cancel₀ hβ h.2⟩

theorem planarVertShear_injective (m : ℝ) : Function.Injective (planarVertShear m) := fun p q h ↦ by
  rw [ext_fin_two] at h ⊢
  simp only [planarVertShear_apply_zero, planarVertShear_apply_one] at h
  have h1 := h.2
  rw [h.1] at h1
  exact ⟨h.1, add_right_cancel h1⟩

@[simp, grind =]
theorem planarSlope_add_right (p q t : EuclideanSpace ℝ (Fin 2)) :
    planarSlope (p + t) (q + t) = planarSlope p q := by
  simp only [planarSlope_def, PiLp.add_apply]; ring_nf

@[simp, grind =]
theorem planarSlope_planarAnisoScale {α β : ℝ} (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope (planarAnisoScale α β p) (planarAnisoScale α β q) =
      (β / α) * planarSlope p q := by
  simp only [planarSlope_def, planarAnisoScale_apply_zero, planarAnisoScale_apply_one]
  rw [← mul_sub β, ← mul_sub α, mul_div_mul_comm]

theorem planarSlope_planarVertShear (m : ℝ) {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p 0 ≠ q 0) :
    planarSlope (planarVertShear m p) (planarVertShear m q) = planarSlope p q + m := by
  have hsub : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
  simp only [planarSlope_def, planarVertShear_apply_zero, planarVertShear_apply_one]
  field_simp [hsub]; ring

@[simp, grind =]
theorem planarSlope_planarReflectY (p q : EuclideanSpace ℝ (Fin 2)) :
    planarSlope (planarReflectY p) (planarReflectY q) = -planarSlope p q := by
  simp only [planarSlope_def, planarReflectY_apply_zero, planarReflectY_apply_one]; ring

private lemma isPlanarGeneric_iff_of_invol
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgf : ∀ p, g (f p) = p) (hf : ∀ A, IsPlanarGeneric A → IsPlanarGeneric (f '' A))
    (hg : ∀ A, IsPlanarGeneric A → IsPlanarGeneric (g '' A))
    (S : Set (EuclideanSpace ℝ (Fin 2))) : IsPlanarGeneric (f '' S) ↔ IsPlanarGeneric S :=
  ⟨fun h ↦ by
    have h' := hg (f '' S) h
    rwa [Set.image_image, show (fun p ↦ g (f p)) = id from funext hgf, Set.image_id] at h',
   hf S⟩

/-- Translation preserves `EuclideanGeometry.IsPlanarGeneric`. -/
theorem isPlanarGeneric_image_add_right (S : Set (EuclideanSpace ℝ (Fin 2)))
    (t : EuclideanSpace ℝ (Fin 2)) :
    IsPlanarGeneric ((· + t) '' S) ↔ IsPlanarGeneric S := by
  have hfwd : ∀ (u : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))),
      IsPlanarGeneric A → IsPlanarGeneric ((· + u) '' A) := fun u A hA ↦
    ⟨(EuclideanSpace.inAffineGeneralPosition_image_add_right A u).mpr hA.1, by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h0
      simp only [PiLp.add_apply] at h0
      exact congrArg (· + u) (hA.2 hp hq (add_right_cancel h0))⟩
  exact isPlanarGeneric_iff_of_invol (fun p ↦ add_neg_cancel_right p t) (hfwd t) (hfwd (-t)) S

/-- Positive anisotropic scaling $(x, y) \mapsto (\alpha x, \beta y)$ ($\alpha, \beta > 0$)
preserves `EuclideanGeometry.IsPlanarGeneric`. -/
@[simp]
theorem isPlanarGeneric_image_planarAnisoScale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarGeneric (planarAnisoScale α β '' S) ↔ IsPlanarGeneric S := by
  have hfwd : ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (A : Set (EuclideanSpace ℝ (Fin 2))),
      IsPlanarGeneric A → IsPlanarGeneric (planarAnisoScale a b '' A) := by
    intro a b ha hb A hA
    rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
      have hdet : stdPlaneOrientation.areaForm
            (planarAnisoScale a b q - planarAnisoScale a b p)
            (planarAnisoScale a b r - planarAnisoScale a b p) =
          (a * b) * stdPlaneOrientation.areaForm (q - p) (r - p) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
          planarAnisoScale_apply_zero, planarAnisoScale_apply_one]; ring
      rw [hdet]
      exact mul_ne_zero (mul_pos ha hb).ne'
        (hA.areaForm_ne_zero hp hq hr (fun h ↦ hpq (congrArg _ h))
          (fun h ↦ hpr (congrArg _ h)) (fun h ↦ hqr (congrArg _ h)))
    · intro x hx y hy h0
      rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
      simp only [planarAnisoScale_apply_zero] at h0
      exact congrArg (planarAnisoScale a b) (hA.2 hp hq (mul_left_cancel₀ ha.ne' h0))
  exact isPlanarGeneric_iff_of_invol
    (fun p ↦ ext_fin_two.mpr ⟨by simp [hα.ne'], by simp [hβ.ne']⟩)
    (hfwd α β hα hβ) (hfwd α⁻¹ β⁻¹ (inv_pos.mpr hα) (inv_pos.mpr hβ)) S

/-- Vertical shear $(x, y) \mapsto (x, y + m x)$ preserves `EuclideanGeometry.IsPlanarGeneric`. -/
@[simp]
theorem isPlanarGeneric_image_planarVertShear (m : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarGeneric (planarVertShear m '' S) ↔ IsPlanarGeneric S := by
  have hfwd : ∀ (c : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))),
      IsPlanarGeneric A → IsPlanarGeneric (planarVertShear c '' A) := by
    intro c A hA
    rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
      have hdet : stdPlaneOrientation.areaForm
            (planarVertShear c q - planarVertShear c p)
            (planarVertShear c r - planarVertShear c p) =
          stdPlaneOrientation.areaForm (q - p) (r - p) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
          planarVertShear_apply_zero, planarVertShear_apply_one]; ring
      rw [hdet]
      exact hA.areaForm_ne_zero hp hq hr (fun h ↦ hpq (congrArg _ h))
        (fun h ↦ hpr (congrArg _ h)) (fun h ↦ hqr (congrArg _ h))
    · intro x hx y hy h0
      rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
      simp only [planarVertShear_apply_zero] at h0
      exact congrArg (planarVertShear c) (hA.2 hp hq h0)
  exact isPlanarGeneric_iff_of_invol (fun p ↦ ext_fin_two.mpr ⟨by simp, by simp⟩)
    (hfwd m) (hfwd (-m)) S

/-- Horizontal reflection $(x, y) \mapsto (x, -y)$ preserves `EuclideanGeometry.IsPlanarGeneric`.
-/
@[simp]
theorem isPlanarGeneric_image_planarReflectY (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarGeneric (planarReflectY '' S) ↔ IsPlanarGeneric S := by
  have hfwd : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))),
      IsPlanarGeneric A → IsPlanarGeneric (planarReflectY '' A) := by
    intro A hA
    rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
      have hdet : stdPlaneOrientation.areaForm
            (planarReflectY q - planarReflectY p) (planarReflectY r - planarReflectY p) =
          -stdPlaneOrientation.areaForm (q - p) (r - p) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
          planarReflectY_apply_zero, planarReflectY_apply_one]; ring
      rw [hdet, neg_ne_zero]
      exact hA.areaForm_ne_zero hp hq hr (fun h ↦ hpq (congrArg _ h))
        (fun h ↦ hpr (congrArg _ h)) (fun h ↦ hqr (congrArg _ h))
    · intro x hx y hy h0
      rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
      simp only [planarReflectY_apply_zero] at h0
      exact congrArg planarReflectY (hA.2 hp hq h0)
  exact isPlanarGeneric_iff_of_invol planarReflectY_involutive hfwd hfwd S

/-- Counterclockwise rotation by angle `θ` around the origin in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRotate (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)

theorem planarRotate_def (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ p =
      planarPoint (Real.cos θ * p 0 - Real.sin θ * p 1)
        (Real.sin θ * p 0 + Real.cos θ * p 1) := by
  rfl

@[simp, grind =]
theorem planarRotate_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ p 0 = Real.cos θ * p 0 - Real.sin θ * p 1 := by
  rw [planarRotate_def, planarPoint_apply_zero]

@[simp, grind =]
theorem planarRotate_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ p 1 = Real.sin θ * p 0 + Real.cos θ * p 1 := by
  rw [planarRotate_def, planarPoint_apply_one]

@[simp, grind =]
theorem planarRotate_zero (p : EuclideanSpace ℝ (Fin 2)) : planarRotate 0 p = p := by
  rw [ext_fin_two]; simp

theorem planarRotate_add (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate (θ₁ + θ₂) p = planarRotate θ₁ (planarRotate θ₂ p) := by
  rw [ext_fin_two]
  simp only [planarRotate_apply_zero, planarRotate_apply_one, Real.cos_add, Real.sin_add]
  constructor <;> ring

@[simp]
theorem planarRotate_neg_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate (-θ) (planarRotate θ p) = p := by
  rw [← planarRotate_add, neg_add_cancel, planarRotate_zero]

@[simp]
theorem planarRotate_apply_neg (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ (planarRotate (-θ) p) = p := by
  rw [← planarRotate_add, add_neg_cancel, planarRotate_zero]

theorem planarRotate_add_vec (θ : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ (a + b) = planarRotate θ a + planarRotate θ b := by
  rw [ext_fin_two]; simp; constructor <;> ring

theorem planarRotate_sub (θ : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ a - planarRotate θ b = planarRotate θ (a - b) := by
  rw [ext_fin_two]; simp; constructor <;> ring

theorem planarRotate_planarAnisoScale_diag (θ α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ (planarAnisoScale α α p) = planarAnisoScale α α (planarRotate θ p) := by
  rw [ext_fin_two]; simp; constructor <;> ring

theorem planarReflectY_planarRotate (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY (planarRotate θ p) = planarRotate (-θ) (planarReflectY p) := by
  rw [ext_fin_two]; simp [Real.cos_neg, Real.sin_neg]; ring

private noncomputable def planarRotateLinear (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := planarRotate θ
  map_add' x y := planarRotate_add_vec θ x y
  map_smul' c x := ext_fin_two.mpr ⟨by simp; ring, by simp; ring⟩

/-- Affine equivalence induced by counterclockwise planar rotation `planarRotate θ`. -/
noncomputable def planarRotateAffineEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap (planarRotateLinear θ) (planarRotateLinear (-θ))
    (LinearMap.ext (planarRotate_apply_neg θ))
    (LinearMap.ext (planarRotate_neg_apply θ))).toAffineEquiv

@[simp]
theorem planarRotateAffineEquiv_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotateAffineEquiv θ p = planarRotate θ p := by
  rfl

theorem planarRotate_injective (θ : ℝ) : Function.Injective (planarRotate θ) :=
  (planarRotateAffineEquiv θ).injective

/-- `planarRotate θ` preserves `stdPlaneOrientation.areaForm`. -/
theorem areaForm_planarRotate (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (planarRotate θ u) (planarRotate θ v) =
      stdPlaneOrientation.areaForm u v := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [stdPlaneOrientation_areaForm_apply, planarRotate_apply_zero,
    planarRotate_apply_one]
  calc
    (Real.cos θ * u 0 - Real.sin θ * u 1) * (Real.sin θ * v 0 + Real.cos θ * v 1) -
        (Real.sin θ * u 0 + Real.cos θ * u 1) * (Real.cos θ * v 0 - Real.sin θ * v 1) =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u 0 * v 1 - u 1 * v 0) := by ring
    _ = u 0 * v 1 - u 1 * v 0 := by rw [hcs, one_mul]

/-- Planar rotation preserves `EuclideanSpace.InAffineGeneralPosition`. -/
theorem inAffineGeneralPosition_image_planarRotate_iff (θ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace.InAffineGeneralPosition (planarRotate θ '' S) ↔
      EuclideanSpace.InAffineGeneralPosition S := by
  have hfwd : ∀ (φ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))),
      EuclideanSpace.InAffineGeneralPosition A →
      EuclideanSpace.InAffineGeneralPosition (planarRotate φ '' A) := by
    intro φ A hA
    rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero] at hA ⊢
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
    rw [planarRotate_sub, planarRotate_sub, areaForm_planarRotate]
    exact hA p hp q hq r hr (fun h ↦ hpq (congrArg _ h)) (fun h ↦ hpr (congrArg _ h))
      (fun h ↦ hqr (congrArg _ h))
  refine ⟨fun h ↦ ?_, hfwd θ S⟩
  have h' := hfwd (-θ) (planarRotate θ '' S) h
  rwa [Set.image_image,
    show (fun x ↦ planarRotate (-θ) (planarRotate θ x)) = id from
      funext (planarRotate_neg_apply θ),
    Set.image_id] at h'

theorem continuous_planarRotate_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : ℝ ↦ planarRotate θ p 0) := by
  simp only [planarRotate_apply_zero]
  exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)

end PlanarGeneric

/-! ### Planar Cups, Caps, Slope Monotonicity, and Chord Convexity -/

section CupsAndCaps

/-- An indexed sequence `p : Fin k → EuclideanSpace ℝ (Fin 2)` is a **cup sequence** if its
$x$-coordinates are strictly increasing and its consecutive chord slopes are strictly increasing. -/
@[expose] def IsCupSeq {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  StrictMono (fun i ↦ p i 0) ∧
    ∀ (i : ℕ) (hi : i + 2 < k),
      planarSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) <
        planarSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩)

theorem isCupSeq_def {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq p = (StrictMono (fun i ↦ p i 0) ∧
      ∀ (i : ℕ) (hi : i + 2 < k),
        planarSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) <
          planarSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩)) := rfl

@[grind =]
theorem isCupSeq_iff {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsCupSeq p ↔ StrictMono (fun i ↦ p i 0) ∧
      ∀ (i : ℕ) (hi : i + 2 < k),
        planarSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) <
          planarSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) := Iff.rfl

/-- An indexed sequence `p : Fin k → EuclideanSpace ℝ (Fin 2)` is a **cap sequence** if its
$x$-coordinates are strictly increasing and its consecutive chord slopes are strictly decreasing. -/
@[expose] def IsCapSeq {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  StrictMono (fun i ↦ p i 0) ∧
    ∀ (i : ℕ) (hi : i + 2 < k),
      planarSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) <
        planarSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)

theorem isCapSeq_def {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCapSeq p = (StrictMono (fun i ↦ p i 0) ∧
      ∀ (i : ℕ) (hi : i + 2 < k),
        planarSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) <
          planarSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)) := rfl

@[grind =]
theorem isCapSeq_iff {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} :
    IsCapSeq p ↔ StrictMono (fun i ↦ p i 0) ∧
      ∀ (i : ℕ) (hi : i + 2 < k),
        planarSlope (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) <
          planarSlope (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := Iff.rfl

@[simp, grind =]
theorem isCupSeq_planarReflectY_comp_iff {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (planarReflectY ∘ p) ↔ IsCapSeq p := by
  simp only [isCupSeq_iff, isCapSeq_iff, Function.comp_apply, planarReflectY_apply_zero,
    planarSlope_planarReflectY, neg_lt_neg_iff]

@[simp, grind =]
theorem isCapSeq_planarReflectY_comp_iff {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCapSeq (planarReflectY ∘ p) ↔ IsCupSeq p := by
  rw [← isCupSeq_planarReflectY_comp_iff (planarReflectY ∘ p)]; simp [Function.comp_def]

theorem IsCupSeq.injective {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq p) :
    Function.Injective p :=
  fun _ _ h ↦ hp.1.injective (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h)

theorem IsCapSeq.injective {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsCapSeq p) :
    Function.Injective p :=
  fun _ _ h ↦ hp.1.injective (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h)

private lemma isCupSeq_planarSlope_triangle {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) :
    ∀ (d a b : ℕ) (ha : a < k) (hb : b + 1 < k), a < b → b - a = d →
      planarSlope (p ⟨a, ha⟩) (p ⟨b, by omega⟩) <
        planarSlope (p ⟨a, ha⟩) (p ⟨b + 1, hb⟩) ∧
      planarSlope (p ⟨a, ha⟩) (p ⟨b + 1, hb⟩) <
        planarSlope (p ⟨b, by omega⟩) (p ⟨b + 1, hb⟩) := by
  intro d
  induction d with
  | zero => intro a b _ _ hab hd; omega
  | succ d ih =>
    intro a b ha hb hab hd
    have hstep : planarSlope (p ⟨a, ha⟩) (p ⟨b, by omega⟩) <
        planarSlope (p ⟨b, by omega⟩) (p ⟨b + 1, hb⟩) := by
      cases d with
      | zero =>
        have hba : b = a + 1 := by omega
        subst hba
        exact hp.2 a hb
      | succ d' =>
        obtain ⟨_, hprev⟩ := ih a (b - 1) ha (by omega) (by omega) (by omega)
        have hconsec := hp.2 (b - 1) (by omega)
        have hb1 : (b - 1) + 1 = b := by omega
        have hb2 : (b - 1) + 2 = b + 1 := by omega
        simp only [hb1, hb2] at hprev hconsec
        exact hprev.trans hconsec
    have hx1 : (p ⟨a, ha⟩) 0 < (p ⟨b, by omega⟩) 0 := hp.1 (Fin.mk_lt_mk.mpr hab)
    have hx2 : (p ⟨b, by omega⟩) 0 < (p ⟨b + 1, hb⟩) 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b))
    exact ⟨(planarSlope_lt_iff_left hx1 hx2).mp hstep,
      (planarSlope_lt_iff_right hx1 hx2).mp hstep⟩

/-- All-pairs right-endpoint monotonicity in a cup sequence:
`a < b < c → planarSlope (p a) (p b) < planarSlope (p a) (p c)`. -/
theorem IsCupSeq.planarSlope_lt_right {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    planarSlope (p a) (p b) < planarSlope (p a) (p c) := by
  have haux : ∀ (n b₀ : ℕ) (hb₀ : b₀ + n + 1 < k), a.val < b₀ →
      planarSlope (p a) (p ⟨b₀, by omega⟩) < planarSlope (p a) (p ⟨b₀ + n + 1, hb₀⟩) := by
    intro n
    induction n with
    | zero =>
      intro b₀ hb₀ hab₀
      simpa using (isCupSeq_planarSlope_triangle hp (b₀ - a.val) a.val b₀ a.isLt hb₀ hab₀ rfl).1
    | succ n ih =>
      intro b₀ hb₀ hab₀
      have h1 := ih b₀ (by omega) hab₀
      have h2 := (isCupSeq_planarSlope_triangle hp (b₀ + n + 1 - a.val) a.val (b₀ + n + 1)
        a.isLt hb₀ (by omega) rfl).1
      exact h1.trans (by simpa [Nat.add_assoc] using h2)
  have hpos : c.val - b.val ≠ 0 := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hc : b.val + m + 1 = c.val := by omega
  have hres := haux m b.val (by omega) hab
  simpa [hc, Fin.eta] using hres

/-- All-pairs left-endpoint monotonicity in a cup sequence:
`a < b < c → planarSlope (p a) (p c) < planarSlope (p b) (p c)`. -/
theorem IsCupSeq.planarSlope_lt_left {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    planarSlope (p a) (p c) < planarSlope (p b) (p c) := by
  have hstep : ∀ (u : ℕ) (hu : u + 1 < c.val),
      planarSlope (p ⟨u, by omega⟩) (p c) < planarSlope (p ⟨u + 1, by omega⟩) (p c) := by
    intro u hu
    have htri := hp.planarSlope_lt_right (a := ⟨u, by omega⟩) (b := ⟨u + 1, by omega⟩)
      (c := c) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self u)) (Fin.mk_lt_mk.mpr hu)
    have hx1 : (p ⟨u, by omega⟩) 0 < (p ⟨u + 1, by omega⟩) 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self u))
    have hx2 : (p ⟨u + 1, by omega⟩) 0 < (p c) 0 := hp.1 (Fin.mk_lt_mk.mpr hu)
    exact (planarSlope_lt_iff_right hx1 hx2).mp ((planarSlope_lt_iff_left hx1 hx2).mpr htri)
  have haux : ∀ (n a₀ : ℕ) (han : a₀ + n + 1 < c.val),
      planarSlope (p ⟨a₀, by omega⟩) (p c) < planarSlope (p ⟨a₀ + n + 1, by omega⟩) (p c) := by
    intro n
    induction n with
    | zero => intro a₀ han; simpa using hstep a₀ han
    | succ n ih =>
      intro a₀ han
      exact (ih a₀ (by omega)).trans (by
        have heq : a₀ + (n + 1) + 1 = (a₀ + n + 1) + 1 := by omega
        simpa [heq] using hstep (a₀ + n + 1) (by omega))
  have hpos : b.val - a.val ≠ 0 := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hb : a.val + m + 1 = b.val := by omega
  have hres := haux m a.val (by omega)
  simpa [hb, Fin.eta] using hres

/-- **All-pairs slope monotonicity for cup sequences**: for `i₁ < j₁` and `i₂ < j₂` with
`i₁ ≤ i₂`, `j₁ ≤ j₂`, and `(i₁, j₁) ≠ (i₂, j₂)`, we have `planarSlope (p i₁) (p j₁) <
planarSlope (p i₂) (p j₂)`. -/
theorem IsCupSeq.planarSlope_lt_of_le {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) {i₁ j₁ i₂ j₂ : Fin k} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    planarSlope (p i₁) (p j₁) < planarSlope (p i₂) (p j₂) := by
  rcases lt_or_eq_of_le hi with hi_lt | rfl
  · rcases lt_or_eq_of_le hj with hj_lt | rfl
    · exact (hp.planarSlope_lt_right h₁ hj_lt).trans (hp.planarSlope_lt_left hi_lt h₂)
    · exact hp.planarSlope_lt_left hi_lt h₂
  · rcases lt_or_eq_of_le hj with hj_lt | rfl
    · exact hp.planarSlope_lt_right h₁ hj_lt
    · exact absurd rfl hne

/-- **All-pairs slope monotonicity for cap sequences**. -/
theorem IsCapSeq.planarSlope_lt_of_le {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCapSeq p) {i₁ j₁ i₂ j₂ : Fin k} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    planarSlope (p i₂) (p j₂) < planarSlope (p i₁) (p j₁) := by
  have hlt := ((isCupSeq_planarReflectY_comp_iff p).mpr hp).planarSlope_lt_of_le h₁ h₂ hi hj hne
  simpa only [Function.comp_apply, planarSlope_planarReflectY, neg_lt_neg_iff] using hlt

/-- Subsequence heredity for cup sequences along any order embedding `Fin m ↪o Fin k`. -/
theorem IsCupSeq.comp_orderEmbedding {k m : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) (ι : Fin m ↪o Fin k) : IsCupSeq (p ∘ ι) := by
  refine ⟨hp.1.comp ι.strictMono, fun i hi ↦ ?_⟩
  have h01 : ι ⟨i, by omega⟩ < ι ⟨i + 1, by omega⟩ := ι.strictMono (by simp)
  have h12 : ι ⟨i + 1, by omega⟩ < ι ⟨i + 2, hi⟩ := ι.strictMono (by simp)
  exact hp.planarSlope_lt_of_le h01 h12 h01.le h12.le (fun h ↦ h01.ne (congrArg Prod.fst h))

/-- Subsequence heredity for cap sequences along any order embedding `Fin m ↪o Fin k`. -/
theorem IsCapSeq.comp_orderEmbedding {k m : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCapSeq p) (ι : Fin m ↪o Fin k) : IsCapSeq (p ∘ ι) := by
  rw [← isCupSeq_planarReflectY_comp_iff]
  exact ((isCupSeq_planarReflectY_comp_iff p).mpr hp).comp_orderEmbedding ι

/-- **Strict chord convexity for cup sequences (interior points)**: for `i < m < j`,
`p m` lies strictly below the line through `p i` and `p j`. -/
theorem IsCupSeq.strictBelowLine_between {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) {i m j : Fin k} (him : i < m) (hmj : m < j) :
    StrictBelowLine (p i) (p j) (p m) :=
  (planarSlope_lt_iff_strictBelowLine_mid (hp.1 him) (hp.1 hmj)).mp
    (hp.planarSlope_lt_of_le him hmj him.le hmj.le (fun h ↦ him.ne (congrArg Prod.fst h)))

/-- **Strict chord convexity for cup sequences (left exterior points)**: for `m < i < j`,
`p m` lies strictly above the line through `p i` and `p j`. -/
theorem IsCupSeq.strictAboveLine_left {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) {m i j : Fin k} (hmi : m < i) (hij : i < j) :
    StrictAboveLine (p i) (p j) (p m) :=
  (planarSlope_lt_iff_strictAboveLine_left (hp.1 hmi) (hp.1 hij)).mp
    (hp.planarSlope_lt_of_le hmi hij hmi.le hij.le (fun h ↦ hmi.ne (congrArg Prod.fst h)))

/-- **Strict chord convexity for cup sequences (right exterior points)**: for `i < j < m`,
`p m` lies strictly above the line through `p i` and `p j`. -/
theorem IsCupSeq.strictAboveLine_right {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) {i j m : Fin k} (hij : i < j) (hjm : j < m) :
    StrictAboveLine (p i) (p j) (p m) :=
  (planarSlope_lt_iff_strictAboveLine_right (hp.1 hij) (hp.1 hjm)).mp
    (hp.planarSlope_lt_of_le hij hjm hij.le hjm.le (fun h ↦ hij.ne (congrArg Prod.fst h)))

/-- **Strict chord concavity for cap sequences (interior points)**: for `i < m < j`,
`p m` lies strictly above the line through `p i` and `p j`. -/
theorem IsCapSeq.strictAboveLine_between {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCapSeq p) {i m j : Fin k} (him : i < m) (hmj : m < j) :
    StrictAboveLine (p i) (p j) (p m) := by
  have h := ((isCupSeq_planarReflectY_comp_iff p).mpr hp).strictBelowLine_between him hmj
  simp only [Function.comp_apply, strictBelowLine_iff, strictAboveLine_iff,
    planarReflectY_apply_zero, planarReflectY_apply_one, planarSlope_planarReflectY] at h ⊢
  exact ⟨h.1, by linarith⟩

/-- **Strict chord concavity for cap sequences (left exterior points)**: for `m < i < j`,
`p m` lies strictly below the line through `p i` and `p j`. -/
theorem IsCapSeq.strictBelowLine_left {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCapSeq p) {m i j : Fin k} (hmi : m < i) (hij : i < j) :
    StrictBelowLine (p i) (p j) (p m) := by
  have h := ((isCupSeq_planarReflectY_comp_iff p).mpr hp).strictAboveLine_left hmi hij
  simp only [Function.comp_apply, strictAboveLine_iff, strictBelowLine_iff,
    planarReflectY_apply_zero, planarReflectY_apply_one, planarSlope_planarReflectY] at h ⊢
  exact ⟨h.1, by linarith⟩

/-- **Strict chord concavity for cap sequences (right exterior points)**: for `i < j < m`,
`p m` lies strictly below the line through `p i` and `p j`. -/
theorem IsCapSeq.strictBelowLine_right {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCapSeq p) {i j m : Fin k} (hij : i < j) (hjm : j < m) :
    StrictBelowLine (p i) (p j) (p m) := by
  have h := ((isCupSeq_planarReflectY_comp_iff p).mpr hp).strictAboveLine_right hij hjm
  simp only [Function.comp_apply, strictAboveLine_iff, strictBelowLine_iff,
    planarReflectY_apply_zero, planarReflectY_apply_one, planarSlope_planarReflectY] at h ⊢
  exact ⟨h.1, by linarith⟩

private lemma eq_of_strictMono_fst_range_eq {k : ℕ} {p q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : StrictMono (fun i ↦ p i 0)) (hq : StrictMono (fun i ↦ q i 0))
    (hrange : Set.range p = Set.range q) : p = q := by
  have hfin : ∀ m : ℕ, ∀ i : Fin k, i.val < m → p i = q i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | him
      · exact ih i hlt
      · obtain ⟨j, hj⟩ := hrange ▸ Set.mem_range_self i
        have hj_ge : i ≤ j := by
          by_contra hltj
          have hji : j < i := lt_of_not_ge hltj
          have h1 : p j 0 = q j 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
            (ih j (by omega))
          have h2 : q j 0 = p i 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hj
          exact (hp hji).ne (h1.trans h2)
        have hj_le : j ≤ i := by
          by_contra hltj
          have hij : i < j := lt_of_not_ge hltj
          obtain ⟨r, hr⟩ := hrange.symm ▸ Set.mem_range_self i
          have hr_ge : i ≤ r := by
            by_contra hltr
            have hri : r < i := lt_of_not_ge hltr
            have h1 : q r 0 = p r 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
              (ih r (by omega)).symm
            have h2 : p r 0 = q i 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hr
            exact (hq hri).ne (h1.trans h2)
          have h1 : q j 0 = p i 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hj
          have h2 : p r 0 = q i 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hr
          exact (hp.monotone hr_ge).not_gt (by linarith [hq hij])
        have hij_eq : i = j := le_antisymm hj_ge hj_le
        subst hij_eq; exact hj.symm
  exact funext fun i ↦ hfin (i.val + 1) i (Nat.lt_succ_self i.val)

/-- Every finite cup sequence has planar generic range. -/
theorem IsCupSeq.isPlanarGeneric_range {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCupSeq p) : IsPlanarGeneric (Set.range p) := by
  rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  refine ⟨?_, fun x hx y hy h0 ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨m, rfl⟩ hij him hjm
    have hlt_ne : ∀ {a b c : Fin k}, a < b → b < c →
        stdPlaneOrientation.areaForm (p b - p a) (p c - p a) ≠ 0 := fun hab hbc ↦ by
      have hs := hp.planarSlope_lt_of_le hab hbc hab.le hbc.le
        (fun h ↦ hab.ne (congrArg Prod.fst h))
      exact ((areaForm_pos_iff_planarSlope_lt (hp.1 hab) (hp.1 hbc)).mpr hs).ne'
    have hswap : ∀ u v : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm u v ≠ 0 ↔ stdPlaneOrientation.areaForm v u ≠ 0 := fun u v ↦ by
      rw [stdPlaneOrientation.areaForm_swap u v, neg_ne_zero]
    have hcyc : ∀ a b c : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm (b - a) (c - a) =
          stdPlaneOrientation.areaForm (c - b) (a - b) := fun a b c ↦ by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    rcases lt_or_gt_of_ne (fun h ↦ hij (congrArg p h)) with hij' | hji'
    · rcases lt_or_gt_of_ne (fun h ↦ hjm (congrArg p h)) with hjm' | hmj'
      · exact hlt_ne hij' hjm'
      · rcases lt_or_gt_of_ne (fun h ↦ him (congrArg p h)) with him' | hmi'
        · exact (hswap _ _).mp (hlt_ne him' hmj')
        · rw [hcyc (p i) (p j) (p m), hcyc (p j) (p m) (p i)]; exact hlt_ne hmi' hij'
    · rcases lt_or_gt_of_ne (fun h ↦ him (congrArg p h)) with him' | hmi'
      · rw [hcyc (p i) (p j) (p m), hswap]; exact hlt_ne hji' him'
      · rcases lt_or_gt_of_ne (fun h ↦ hjm (congrArg p h)) with hjm' | hmj'
        · rw [hcyc (p i) (p j) (p m)]; exact hlt_ne hjm' hmi'
        · rw [hcyc (p i) (p j) (p m), hcyc (p j) (p m) (p i), hswap]; exact hlt_ne hmj' hji'
  · rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩; exact congrArg p (hp.1.injective h0)

/-- Every finite cap sequence has planar generic range. -/
theorem IsCapSeq.isPlanarGeneric_range {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsCapSeq p) : IsPlanarGeneric (Set.range p) := by
  have h := ((isCupSeq_planarReflectY_comp_iff p).mpr hp).isPlanarGeneric_range
  rwa [Set.range_comp, isPlanarGeneric_image_planarReflectY] at h

/-- A finite planar point set $C \subseteq \mathbb{R}^2$ is a **cup** if it is the range of a
cup sequence of length `C.card`. -/
@[expose] def IsCup (C : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCupSeq p

theorem isCup_def (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCup C =
      ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCupSeq p := rfl

@[grind =]
theorem isCup_iff {C : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsCup C ↔
      ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCupSeq p :=
  Iff.rfl

/-- A finite planar point set $C \subseteq \mathbb{R}^2$ is a **cap** if it is the range of a
cap sequence of length `C.card`. -/
@[expose] def IsCap (C : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCapSeq p

theorem isCap_def (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCap C =
      ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCapSeq p := rfl

@[grind =]
theorem isCap_iff {C : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsCap C ↔
      ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCapSeq p :=
  Iff.rfl

/-- Horizontal reflection exchanges finite cups and finite caps:
`IsCup (C.image planarReflectY) ↔ IsCap C`. -/
@[simp]
theorem isCup_image_planarReflectY_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCup (C.image planarReflectY) ↔ IsCap C := by
  have hcard : (C.image planarReflectY).card = C.card :=
    Finset.card_image_of_injective C planarReflectY_injective
  constructor
  · rintro ⟨q, hrange, hq⟩
    refine ⟨planarReflectY ∘ q ∘ Fin.cast hcard.symm, ?_, ?_⟩
    · ext x; simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : q (Fin.cast hcard.symm i) ∈ (C.image planarReflectY : Set _) :=
          hrange ▸ Set.mem_range_self _
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyf⟩
        rw [← hyf, planarReflectY_involutive]; exact hy
      · intro hx
        have hmem : planarReflectY x ∈ (C.image planarReflectY : Set _) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
        rw [← hrange] at hmem; rcases hmem with ⟨i, hi⟩
        exact ⟨Fin.cast hcard i, by simp [hi]⟩
    · rw [← isCupSeq_planarReflectY_comp_iff]
      have hcomp : planarReflectY ∘ (planarReflectY ∘ q ∘ Fin.cast hcard.symm) =
          q ∘ Fin.cast hcard.symm := by ext i; simp
      rw [hcomp]; exact hq.comp_orderEmbedding (Fin.castOrderIso hcard.symm).toOrderEmbedding
  · rintro ⟨p, hrange, hp⟩
    refine ⟨planarReflectY ∘ p ∘ Fin.cast hcard, ?_, ?_⟩
    · ext x; simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨p (Fin.cast hcard i), Finset.mem_coe.mp (hrange ▸ Set.mem_range_self _), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hmem : y ∈ (C : Set _) := hy; rw [← hrange] at hmem; rcases hmem with ⟨i, rfl⟩
        exact ⟨Fin.cast hcard.symm i, by simp⟩
    · exact ((isCupSeq_planarReflectY_comp_iff p).mpr hp).comp_orderEmbedding
        (Fin.castOrderIso hcard).toOrderEmbedding

/-- Horizontal reflection exchanges finite caps and finite cups:
`IsCap (C.image planarReflectY) ↔ IsCup C`. -/
@[simp]
theorem isCap_image_planarReflectY_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCap (C.image planarReflectY) ↔ IsCup C := by
  have himg : (C.image planarReflectY).image planarReflectY = C := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by simpa [← hy] using hz,
      fun hx ↦ ⟨planarReflectY x, ⟨x, hx, rfl⟩, planarReflectY_involutive x⟩⟩
  have h := isCup_image_planarReflectY_iff (C.image planarReflectY)
  rw [himg] at h; exact h.symm

/-- Every cup sequence `p : Fin k → EuclideanSpace ℝ (Fin 2)` induces a finite cup on its image. -/
theorem IsCupSeq.isCup_image {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq p) :
    IsCup (Finset.univ.image p) := by
  classical
  have hcard : (Finset.univ.image p).card = k := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_fin]
  refine ⟨p ∘ Fin.cast hcard, ?_, hp.comp_orderEmbedding (Fin.castOrderIso hcard).toOrderEmbedding⟩
  ext x; simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcard i, hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcard.symm i, by simpa using hi⟩⟩

/-- Every cap sequence `p : Fin k → EuclideanSpace ℝ (Fin 2)` induces a finite cap on its image. -/
theorem IsCapSeq.isCap_image {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsCapSeq p) :
    IsCap (Finset.univ.image p) := by
  classical
  have h := ((isCupSeq_planarReflectY_comp_iff p).mpr hp).isCup_image
  have himg : (Finset.univ.image (planarReflectY ∘ p)) =
      (Finset.univ.image p).image planarReflectY := by
    ext x; simp
  rw [himg, isCup_image_planarReflectY_iff] at h; exact h

theorem IsCup.isPlanarGeneric {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsCup C) :
    IsPlanarGeneric (C : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hC with ⟨p, hrange, hp⟩; rw [← hrange]; exact hp.isPlanarGeneric_range

theorem IsCap.isPlanarGeneric {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsCap C) :
    IsPlanarGeneric (C : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hC with ⟨p, hrange, hp⟩; rw [← hrange]; exact hp.isPlanarGeneric_range

/-- **Subset heredity for cups**: every subset of a cup is a cup. -/
theorem IsCup.subset {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hC₂ : IsCup C₂)
    (hsub : C₁ ⊆ C₂) : IsCup C₁ := by
  classical
  rcases hC₂ with ⟨p, hrange, hp⟩
  let S : Finset (Fin C₂.card) := Finset.univ.filter (fun i ↦ p i ∈ C₁)
  have hS_img : S.image p = C₁ := by
    ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hi'⟩ ↦ hi' ▸ hi, fun hx ↦ ?_⟩
    have hx2 : x ∈ (C₂ : Set (EuclideanSpace ℝ (Fin 2))) := hsub hx
    rw [← hrange] at hx2; rcases hx2 with ⟨i, rfl⟩; exact ⟨i, hx, rfl⟩
  have hS_card : S.card = C₁.card := by
    rw [← hS_img, Finset.card_image_of_injective _ hp.injective]
  let ι : Fin C₁.card ↪o Fin C₂.card := S.orderEmbOfFin hS_card
  refine ⟨p ∘ ι, ?_, hp.comp_orderEmbedding ι⟩
  rw [Set.range_comp, S.range_orderEmbOfFin hS_card, ← Finset.coe_image, hS_img]

/-- **Subset heredity for caps**: every subset of a cap is a cap. -/
theorem IsCap.subset {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hC₂ : IsCap C₂)
    (hsub : C₁ ⊆ C₂) : IsCap C₁ := by
  classical
  rw [← isCup_image_planarReflectY_iff] at hC₂ ⊢
  exact hC₂.subset (Finset.image_subset_image hsub)

/-- No `Finset` of cardinality `≥ 3` can be both a cup and a cap. -/
theorem not_isCap_of_isCup_of_three_le {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcup : IsCup C) (hcap : IsCap C) (hcard : 3 ≤ C.card) : False := by
  rcases hcup with ⟨p, hp_range, hp⟩; rcases hcap with ⟨q, hq_range, hq⟩
  have hpq : p = q := eq_of_strictMono_fst_range_eq hp.1 hq.1 (hp_range.trans hq_range.symm)
  subst hpq; exact (hp.2 0 hcard).asymm (hq.2 0 hcard)

/-- **Cup--cap intersection bound**: a finite cup and a finite cap share at most $2$ points. -/
theorem card_inter_le_two_of_isCup_of_isCap {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] (h₁ : IsCup C₁) (h₂ : IsCap C₂) :
    (C₁ ∩ C₂).card ≤ 2 := by
  by_contra! hgt
  exact not_isCap_of_isCup_of_three_le (h₁.subset Finset.inter_subset_left)
    (h₂.subset Finset.inter_subset_right) hgt

@[simp] theorem isCup_empty : IsCup (∅ : Finset (EuclideanSpace ℝ (Fin 2))) :=
  ⟨Fin.elim0, by simp, ⟨fun i ↦ Fin.elim0 i, fun _ h ↦ by simp at h⟩⟩

@[simp] theorem isCap_empty : IsCap (∅ : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical rw [← isCup_image_planarReflectY_iff, Finset.image_empty]; exact isCup_empty

@[simp] theorem isCup_singleton (p : EuclideanSpace ℝ (Fin 2)) : IsCup {p} := by
  refine ⟨fun _ ↦ p, ?_, ⟨fun a b hab ↦ ?_, fun _ h ↦ by simp at h⟩⟩
  · ext x; simp only [Set.mem_range, Finset.coe_singleton, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, by simp⟩, h.symm⟩⟩
  · have ha : a.val = 0 := by have := a.isLt; simp at this; omega
    have hb : b.val = 0 := by have := b.isLt; simp at this; omega
    exact absurd (Fin.ext (ha.trans hb.symm)) hab.ne

@[simp] theorem isCap_singleton (p : EuclideanSpace ℝ (Fin 2)) : IsCap {p} := by
  classical rw [← isCup_image_planarReflectY_iff, Finset.image_singleton]; exact isCup_singleton _

/-- Any pair of points with distinct $x$-coordinates is a cup. -/
theorem isCup_pair_of_fst_ne {p q : EuclideanSpace ℝ (Fin 2)}
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] (hpq : p 0 ≠ q 0) :
    IsCup ({p, q} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  have aux : ∀ a b : EuclideanSpace ℝ (Fin 2), a 0 < b 0 → IsCup ({a, b} : Finset _) := by
    intro a b hab
    have hne : a ≠ b := fun h ↦ hab.ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
    have hcard : ({a, b} : Finset _).card = 2 := Finset.card_pair hne
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a, b]
    have hg_mono : StrictMono (fun i : Fin 2 ↦ g i 0) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [g]
    refine ⟨g ∘ Fin.cast hcard, ?_, ⟨hg_mono.comp (Fin.castOrderIso hcard).strictMono,
      fun _ hi ↦ by rw [hcard] at hi; omega⟩⟩
    ext z; simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨Fin.cast hcard.symm 0, by simp [g, h]⟩)
      (fun h ↦ ⟨Fin.cast hcard.symm 1, by simp [g, h]⟩)⟩
    have hi2 : (Fin.cast hcard i : Fin 2) = 0 ∨ (Fin.cast hcard i : Fin 2) = 1 := by omega
    rcases hi2 with h0' | h1'
    · left; simpa [g, h0'] using hi.symm
    · right; simpa [g, h1'] using hi.symm
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact aux p q hlt
  · rw [Finset.pair_comm]; exact aux q p hgt

/-- Any pair of points with distinct $x$-coordinates is a cap. -/
theorem isCap_pair_of_fst_ne {p q : EuclideanSpace ℝ (Fin 2)}
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] (hpq : p 0 ≠ q 0) :
    IsCap ({p, q} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  rw [← isCup_image_planarReflectY_iff, Finset.image_insert, Finset.image_singleton]
  exact isCup_pair_of_fst_ne (by simpa using hpq)

/-- Every finite planar generic set `P` admits a unique strictly $x$-increasing enumeration
`Fin P.card → EuclideanSpace ℝ (Fin 2)` onto `P`. -/
theorem exists_strictMono_fst_range_eq (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ p : Fin P.card → EuclideanSpace ℝ (Fin 2),
      Set.range p = (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ StrictMono (fun i ↦ p i 0) := by
  classical
  let X : Finset ℝ := P.image (fun z ↦ z 0)
  have hX_card : X.card = P.card :=
    Finset.card_image_of_injOn (fun a ha b hb h ↦ hP.2 ha hb h)
  let e : Fin P.card ↪o ℝ := X.orderEmbOfFin hX_card
  have hmem : ∀ i : Fin P.card, ∃ z ∈ P, z 0 = e i := fun i ↦ by
    have he : e i ∈ X := Finset.orderEmbOfFin_mem X hX_card i; simpa [X] using he
  choose f hfP hf0 using hmem
  refine ⟨f, ?_, fun i j hij ↦ ?_⟩
  · ext z; simp only [Set.mem_range, Finset.mem_coe]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfP i, fun hz ↦ ?_⟩
    have hzX : (z 0) ∈ (X : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)
    rw [← X.range_orderEmbOfFin hX_card] at hzX
    rcases hzX with ⟨i, hi⟩
    exact ⟨i, hP.2 (hfP i) hz (by change (f i) 0 = z 0; rw [hf0 i, hi])⟩
  · change (f i) 0 < (f j) 0; rw [hf0 i, hf0 j]; exact e.strictMono hij

/-- **3-point dichotomy**: every 3-element planar generic finset is either a 3-cup or a 3-cap. -/
theorem isCup_or_isCap_of_card_three {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPlanarGeneric (C : Set (EuclideanSpace ℝ (Fin 2)))) (hcard : C.card = 3) :
    IsCup C ∨ IsCap C := by
  obtain ⟨p, hrange, hmono⟩ := exists_strictMono_fst_range_eq C hC
  have hi0 : (⟨0, by omega⟩ : Fin C.card) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have hi1 : (⟨1, by omega⟩ : Fin C.card) < ⟨2, by omega⟩ := by simp [Fin.lt_def]
  have harea : stdPlaneOrientation.areaForm (p ⟨1, by omega⟩ - p ⟨0, by omega⟩)
      (p ⟨2, by omega⟩ - p ⟨0, by omega⟩) ≠ 0 :=
    hC.areaForm_ne_zero (hrange ▸ Set.mem_range_self _) (hrange ▸ Set.mem_range_self _)
      (hrange ▸ Set.mem_range_self _)
      (fun h ↦ hi0.ne (hmono.injective (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)))
      (fun h ↦ (hi0.trans hi1).ne
        (hmono.injective (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)))
      (fun h ↦ hi1.ne (hmono.injective (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)))
  have hsne : planarSlope (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) ≠
      planarSlope (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) := by
    intro heq
    have hzero := areaForm_eq_mul_planarSlope_sub (hmono hi0).ne (hmono hi1).ne
    rw [← heq, sub_self, mul_zero] at hzero; exact harea hzero
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · left; refine ⟨p, hrange, hmono, fun i hi ↦ ?_⟩
    have hi0' : i = 0 := by omega
    subst hi0'; exact hlt
  · right; refine ⟨p, hrange, hmono, fun i hi ↦ ?_⟩
    have hi0' : i = 0 := by omega
    subst hi0'; exact hgt


end CupsAndCaps

end EuclideanGeometry
