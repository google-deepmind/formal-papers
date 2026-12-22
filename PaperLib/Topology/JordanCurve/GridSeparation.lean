module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.JordanCurve.ArcCrossing
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.SurfaceMappingClass.PlanarCycleDecomp
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Grid-Envelope Planar Jordan Separation

This module develops checkerboard-free dyadic and shifted planar grid-cell coverings of compact sets
and applies two-regular planar cycle decomposition together with Janiszewski's theorem to prove
planar Jordan separation for disjoint compact and closed subsets of $\mathbb{C}$ (the disjoint case
of Whyburn's planar separation theorem; G. T. Whyburn, *Topological Analysis*, Princeton University
Press, 1964, Chapter II, Separation Theorem, p. 34), together with a $\frac{1}{3}$-shifted
non-dyadic grid separation variant used to bound intersections with dyadic boundaries.

## Main declarations

- `PlanarSeparation.exists_isJordanCurve_separating_compact_of_open`: separates a compact set `K`
  inside an open neighborhood `U` from any `v₂ ∈ Uᶜ` by a planar Jordan curve `γ ⊆ U \ K`.
- `PlanarSeparation.exists_isJordanCurve_separating_compact_of_open_nondyadic`: variant producing a
  Jordan curve lying on finitely many horizontal/vertical lines at coordinates `(i + 1/3) * 2⁻¹^M`.
- `PlanarSeparation.exists_isJordanCurve_separates_of_disjoint`: disjoint-sets planar Jordan
  separation for compact `V₁` and closed `V₂` within an `ε`-neighborhood of `V₁`.

## References

* Subhash Chandra, *Some topological properties and bi-Lipschitz equivalence of graph-directed
  attractors*, arXiv:2605.19097 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PlanarSeparation

open Bornology Complex Function Metric Set Topology TauCeti
open scoped unitInterval Real

/-! ### 1. Grid-cell coverings and disjoint-set planar Jordan separation -/

section DisjointSeparation

/-- Closed square grid cell `[i * η, (i + 1) * η] ×ℂ [j * η, (j + 1) * η]` in `ℂ`. -/
private def gridCell (η : ℝ) (c : ℤ × ℤ) : Set ℂ :=
  Icc ((c.1 : ℝ) * η) (((c.1 + 1 : ℤ) : ℝ) * η) ×ℂ
    Icc ((c.2 : ℝ) * η) (((c.2 + 1 : ℤ) : ℝ) * η)

private lemma mem_gridCell_iff {η : ℝ} {c : ℤ × ℤ} {z : ℂ} :
    z ∈ gridCell η c ↔
      ((c.1 : ℝ) * η ≤ z.re ∧ z.re ≤ ((c.1 + 1 : ℤ) : ℝ) * η) ∧
      ((c.2 : ℝ) * η ≤ z.im ∧ z.im ≤ ((c.2 + 1 : ℤ) : ℝ) * η) := by
  simp only [gridCell, mem_reProdIm, mem_Icc]

private lemma isCompact_gridCell (η : ℝ) (c : ℤ × ℤ) : IsCompact (gridCell η c) := by
  have heq : gridCell η c =
      Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Icc ((c.1 : ℝ) * η) (((c.1 + 1 : ℤ) : ℝ) * η) ×ˢ
          Icc ((c.2 : ℝ) * η) (((c.2 + 1 : ℤ) : ℝ) * η)) := by
    ext z
    simp only [gridCell, mem_reProdIm, mem_Icc, mem_preimage, mem_prod,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
  rw [heq]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

private lemma mem_gridCell_floor {η : ℝ} (hη : 0 < η) (z : ℂ) :
    z ∈ gridCell η (⌊z.re / η⌋, ⌊z.im / η⌋) := by
  rw [mem_gridCell_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_div_iff₀ hη).mp (Int.floor_le (z.re / η))
  · push_cast; exact (div_le_iff₀ hη).mp (Int.lt_floor_add_one (z.re / η)).le
  · exact (le_div_iff₀ hη).mp (Int.floor_le (z.im / η))
  · push_cast; exact (div_le_iff₀ hη).mp (Int.lt_floor_add_one (z.im / η)).le

/-- Grid vertex `(p.1 * η, p.2 * η)` in `ℂ`. -/
private def gridPt (η : ℝ) (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) * η, (p.2 : ℝ) * η⟩

@[simp]
private lemma gridPt_re (η : ℝ) (p : ℤ × ℤ) : (gridPt η p).re = (p.1 : ℝ) * η := rfl

@[simp]
private lemma gridPt_im (η : ℝ) (p : ℤ × ℤ) : (gridPt η p).im = (p.2 : ℝ) * η := rfl

private lemma gridPt_injective {η : ℝ} (hη : 0 < η) : Injective (gridPt η) := by
  intro p q hpq
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) :=
    mul_right_cancel₀ hη.ne' (congrArg Complex.re hpq)
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) :=
    mul_right_cancel₀ hη.ne' (congrArg Complex.im hpq)
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- Horizontal grid segment from `gridPt η p` to `gridPt η (p.1 + 1, p.2)`. -/
private noncomputable def gridHSeg (η : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  segment ℝ (gridPt η p) (gridPt η (p.1 + 1, p.2))

/-- Vertical grid segment from `gridPt η p` to `gridPt η (p.1, p.2 + 1)`. -/
private noncomputable def gridVSeg (η : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  segment ℝ (gridPt η p) (gridPt η (p.1, p.2 + 1))

private lemma mem_gridHSeg_iff {η : ℝ} (hη : 0 < η) (p : ℤ × ℤ) (z : ℂ) :
    z ∈ gridHSeg η p ↔
      ((p.1 : ℝ) * η ≤ z.re ∧ z.re ≤ ((p.1 + 1 : ℤ) : ℝ) * η) ∧ z.im = (p.2 : ℝ) * η := by
  rw [gridHSeg, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, gridPt_re, gridPt_im,
      zero_mul, sub_zero, add_im, mul_im, Int.cast_add, Int.cast_one]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩
  · rintro ⟨⟨hre1, hre2⟩, him⟩
    refine ⟨(z.re - (p.1 : ℝ) * η) / η,
      ⟨div_nonneg (sub_nonneg.mpr hre1) hη.le,
       (div_le_one hη).mpr (by push_cast at hre2; linarith)⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, gridPt_re, gridPt_im,
        zero_mul, sub_zero, Int.cast_add, Int.cast_one]
      field_simp [hη.ne']; ring
    · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, gridPt_re, gridPt_im,
        zero_mul, add_zero, Int.cast_add, Int.cast_one]
      linarith

private lemma mem_gridVSeg_iff {η : ℝ} (hη : 0 < η) (p : ℤ × ℤ) (z : ℂ) :
    z ∈ gridVSeg η p ↔
      z.re = (p.1 : ℝ) * η ∧ ((p.2 : ℝ) * η ≤ z.im ∧ z.im ≤ ((p.2 + 1 : ℤ) : ℝ) * η) := by
  rw [gridVSeg, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, gridPt_re, gridPt_im,
      zero_mul, sub_zero, add_im, mul_im, Int.cast_add, Int.cast_one]
    refine ⟨by ring, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨hre, ⟨him1, him2⟩⟩
    refine ⟨(z.im - (p.2 : ℝ) * η) / η,
      ⟨div_nonneg (sub_nonneg.mpr him1) hη.le,
       (div_le_one hη).mpr (by push_cast at him2; linarith)⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, gridPt_re, gridPt_im,
        zero_mul, sub_zero, Int.cast_add, Int.cast_one]
      linarith
    · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, gridPt_re, gridPt_im,
        zero_mul, add_zero, Int.cast_add, Int.cast_one]
      field_simp [hη.ne']; ring

private lemma gridHSeg_injective {η : ℝ} (hη : 0 < η) : Injective (gridHSeg η) := by
  intro p q hpq
  have hp1 : gridPt η p ∈ gridHSeg η q := hpq ▸ left_mem_segment ℝ _ _
  have hp2 : gridPt η (p.1 + 1, p.2) ∈ gridHSeg η q := hpq ▸ right_mem_segment ℝ _ _
  rw [mem_gridHSeg_iff hη] at hp1 hp2
  simp only [gridPt_re, gridPt_im, Int.cast_add, Int.cast_one] at hp1 hp2
  have hq2 : p.2 = q.2 := by
    have : (p.2 : ℝ) = (q.2 : ℝ) := mul_right_cancel₀ hη.ne' hp1.2
    exact_mod_cast this
  have h1 : (q.1 : ℝ) ≤ (p.1 : ℝ) := (mul_le_mul_iff_of_pos_right hη).mp hp1.1.1
  have h2 : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) + 1 := (mul_le_mul_iff_of_pos_right hη).mp hp2.1.2
  have hq1 : p.1 = q.1 := by exact_mod_cast (show (p.1 : ℝ) = (q.1 : ℝ) by linarith)
  exact Prod.ext hq1 hq2

private lemma gridVSeg_injective {η : ℝ} (hη : 0 < η) : Injective (gridVSeg η) := by
  intro p q hpq
  have hp1 : gridPt η p ∈ gridVSeg η q := hpq ▸ left_mem_segment ℝ _ _
  have hp2 : gridPt η (p.1, p.2 + 1) ∈ gridVSeg η q := hpq ▸ right_mem_segment ℝ _ _
  rw [mem_gridVSeg_iff hη] at hp1 hp2
  simp only [gridPt_re, gridPt_im, Int.cast_add, Int.cast_one] at hp1 hp2
  have hq1 : p.1 = q.1 := by
    have : (p.1 : ℝ) = (q.1 : ℝ) := mul_right_cancel₀ hη.ne' hp1.1
    exact_mod_cast this
  have h1 : (q.2 : ℝ) ≤ (p.2 : ℝ) := (mul_le_mul_iff_of_pos_right hη).mp hp1.2.1
  have h2 : (p.2 : ℝ) + 1 ≤ (q.2 : ℝ) + 1 := (mul_le_mul_iff_of_pos_right hη).mp hp2.2.2
  have hq2 : p.2 = q.2 := by exact_mod_cast (show (p.2 : ℝ) = (q.2 : ℝ) by linarith)
  exact Prod.ext hq1 hq2

private lemma gridHSeg_ne_gridVSeg {η : ℝ} (hη : 0 < η) (p q : ℤ × ℤ) :
    gridHSeg η p ≠ gridVSeg η q := by
  intro hpq
  let mid : ℂ := ⟨(p.1 : ℝ) * η + η / 2, (p.2 : ℝ) * η⟩
  have hmid : mid ∈ gridVSeg η q := by
    rw [← hpq, mem_gridHSeg_iff hη]
    simp only [mid, Int.cast_add, Int.cast_one, and_true]
    exact ⟨by linarith, by linarith⟩
  rw [mem_gridVSeg_iff hη] at hmid
  dsimp only [mid] at hmid
  have h1 : ((q.1 - p.1 : ℤ) : ℝ) * η = η / 2 := by
    push_cast; linarith [hmid.1]
  have h2 : ((q.1 - p.1 : ℤ) : ℝ) = 1 / 2 := mul_right_cancel₀ hη.ne' (by linarith)
  have hlt1 : (0 : ℤ) < q.1 - p.1 := by exact_mod_cast (show (0 : ℝ) < ((q.1 - p.1 : ℤ) : ℝ) by
    linarith)
  have hlt2 : q.1 - p.1 < (1 : ℤ) := by exact_mod_cast (show ((q.1 - p.1 : ℤ) : ℝ) < 1 by
    linarith)
  omega

/-- Predicate for a finite cell set `B : Finset (ℤ × ℤ)` having no checkerboard vertices. -/
private def NoCheckerboard (B : Finset (ℤ × ℤ)) : Prop :=
  ∀ p q : ℤ,
    ¬ (((p, q) ∈ B ∧ (p - 1, q - 1) ∈ B ∧ (p - 1, q) ∉ B ∧ (p, q - 1) ∉ B) ∨
       ((p - 1, q) ∈ B ∧ (p, q - 1) ∈ B ∧ (p, q) ∉ B ∧ (p - 1, q - 1) ∉ B))

/-- Overlapping `5 × 5` neighborhoods `{3m - 1, …, 3m + 3} × {3n - 1, …, 3n + 3}` in `ℤ × ℤ`
satisfy `NoCheckerboard`. -/
private lemma noCheckerboard_block5 (F : Finset (ℤ × ℤ)) :
    NoCheckerboard (F.biUnion fun c ↦
      Finset.Icc (3 * c.1 - 1) (3 * c.1 + 3) ×ˢ Finset.Icc (3 * c.2 - 1) (3 * c.2 + 3)) := by
  intro p q hbad
  have hstepL : ∀ x m m' : ℤ,
      x ∈ Finset.Icc (3 * m - 1) (3 * m + 3) →
      x - 1 ∉ Finset.Icc (3 * m - 1) (3 * m + 3) →
      x - 1 ∈ Finset.Icc (3 * m' - 1) (3 * m' + 3) →
      x ∈ Finset.Icc (3 * m' - 1) (3 * m' + 3) := by
    intro x m m' hx hx1 hx1'
    rw [Finset.mem_Icc] at hx hx1 hx1' ⊢
    omega
  rcases hbad with ⟨hpq, hp1q1, hp1q, hpq1⟩ | ⟨hp1q, hpq1, hpq, hp1q1⟩
  · rcases Finset.mem_biUnion.mp hpq with ⟨c, hcF, hmem⟩
    rcases Finset.mem_biUnion.mp hp1q1 with ⟨c', hc'F, hmem'⟩
    rw [Finset.mem_product] at hmem hmem'
    have hnot1 : p - 1 ∉ Finset.Icc (3 * c.1 - 1) (3 * c.1 + 3) := fun h ↦
      hp1q (Finset.mem_biUnion.mpr ⟨c, hcF, Finset.mem_product.mpr ⟨h, hmem.2⟩⟩)
    have h1 : (p, q - 1).1 ∈ Finset.Icc (3 * c'.1 - 1) (3 * c'.1 + 3) :=
      hstepL p c.1 c'.1 hmem.1 hnot1 hmem'.1
    have h2 : (p, q - 1).2 ∈ Finset.Icc (3 * c'.2 - 1) (3 * c'.2 + 3) := hmem'.2
    exact hpq1 (Finset.mem_biUnion.mpr ⟨c', hc'F, Finset.mem_product.mpr ⟨h1, h2⟩⟩)
  · rcases Finset.mem_biUnion.mp hp1q with ⟨c, hcF, hmem⟩
    rcases Finset.mem_biUnion.mp hpq1 with ⟨c', hc'F, hmem'⟩
    rw [Finset.mem_product] at hmem hmem'
    have hnot2 : q - 1 ∉ Finset.Icc (3 * c.2 - 1) (3 * c.2 + 3) := fun h ↦
      hp1q1 (Finset.mem_biUnion.mpr ⟨c, hcF, Finset.mem_product.mpr ⟨hmem.1, h⟩⟩)
    have h1 : (p, q).1 ∈ Finset.Icc (3 * c'.1 - 1) (3 * c'.1 + 3) := hmem'.1
    have h2 : (p, q).2 ∈ Finset.Icc (3 * c'.2 - 1) (3 * c'.2 + 3) :=
      hstepL q c.2 c'.2 hmem.2 hnot2 hmem'.2
    exact hpq (Finset.mem_biUnion.mpr ⟨c', hc'F, Finset.mem_product.mpr ⟨h1, h2⟩⟩)

/-- Boundary 2-regular `PlanarGraph` of a finite cell union `B : Finset (ℤ × ℤ)`. -/
private noncomputable def gridBoundaryGraph (B : Finset (ℤ × ℤ)) (η : ℝ) (hη : 0 < η) :
    Homeomorph.MappingClassGroup.PlanarGraph := by
  classical
  let isHEdge : ℤ × ℤ → Prop := fun p ↦ ((p ∈ B) ↔ ((p.1, p.2 - 1) ∉ B))
  let isVEdge : ℤ × ℤ → Prop := fun p ↦ ((p ∈ B) ↔ ((p.1 - 1, p.2) ∉ B))
  let candPts : Finset (ℤ × ℤ) :=
    B.biUnion fun c ↦ {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}
  have hEdge_in_cand : ∀ p, isHEdge p → p ∈ candPts := by
    intro p hp
    by_cases h1 : p ∈ B
    · exact Finset.mem_biUnion.mpr ⟨p, h1, by simp⟩
    · have h2 : (p.1, p.2 - 1) ∈ B := by by_contra hnot; exact h1 (hp.mpr hnot)
      refine Finset.mem_biUnion.mpr ⟨(p.1, p.2 - 1), h2, ?_⟩
      simp [sub_add_cancel]
  have vEdge_in_cand : ∀ p, isVEdge p → p ∈ candPts := by
    intro p hp
    by_cases h1 : p ∈ B
    · exact Finset.mem_biUnion.mpr ⟨p, h1, by simp⟩
    · have h2 : (p.1 - 1, p.2) ∈ B := by by_contra hnot; exact h1 (hp.mpr hnot)
      refine Finset.mem_biUnion.mpr ⟨(p.1 - 1, p.2), h2, ?_⟩
      simp [sub_add_cancel]
  let isBdryVert : ℤ × ℤ → Prop := fun p ↦
    isHEdge p ∨ isHEdge (p.1 - 1, p.2) ∨ isVEdge p ∨ isVEdge (p.1, p.2 - 1)
  let vertGrid : Finset (ℤ × ℤ) :=
    (candPts.biUnion fun p ↦ {p, (p.1 + 1, p.2), (p.1, p.2 + 1)}).filter isBdryVert
  have hmem_vertGrid : ∀ p, isBdryVert p → p ∈ vertGrid := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨?_, hp⟩
    rcases hp with h | h | h | h
    · exact Finset.mem_biUnion.mpr ⟨p, hEdge_in_cand p h, by simp⟩
    · refine Finset.mem_biUnion.mpr ⟨(p.1 - 1, p.2), hEdge_in_cand _ h, ?_⟩
      simp [sub_add_cancel]
    · exact Finset.mem_biUnion.mpr ⟨p, vEdge_in_cand p h, by simp⟩
    · refine Finset.mem_biUnion.mpr ⟨(p.1, p.2 - 1), vEdge_in_cand _ h, ?_⟩
      simp [sub_add_cancel]
  exact
    { verts := vertGrid.image (gridPt η)
      edges := ((candPts.filter isHEdge).image (gridHSeg η)) ∪
        ((candPts.filter isVEdge).image (gridVSeg η))
      edge_arc := fun e he ↦ by
        rcases Finset.mem_union.mp he with heH | heV
        · rcases Finset.mem_image.mp heH with ⟨p, hp_filt, rfl⟩
          have hp := (Finset.mem_filter.mp hp_filt).2
          have hp' : isHEdge ((p.1 + 1) - 1, p.2) := by
            have : ((p.1 + 1) - 1, p.2) = p := Prod.ext (add_sub_cancel_right _ _) rfl
            rwa [this]
          have hab : gridPt η p ≠ gridPt η (p.1 + 1, p.2) := fun h ↦ by
            have := Prod.mk.inj (gridPt_injective hη h); omega
          refine ⟨gridPt η p, Finset.mem_image.mpr ⟨p, hmem_vertGrid p (Or.inl hp), rfl⟩,
            gridPt η (p.1 + 1, p.2),
            Finset.mem_image.mpr ⟨(p.1 + 1, p.2), hmem_vertGrid _ (Or.inr (Or.inl hp')), rfl⟩,
            hab, complexSegmentPath _ _, injective_segmentPath hab, range_segmentPath _ _, ?_⟩
          refine Subset.antisymm ?_ (by
            rintro z (rfl | rfl)
            · exact ⟨left_mem_segment ℝ _ _,
                Finset.mem_image.mpr ⟨p, hmem_vertGrid p (Or.inl hp), rfl⟩⟩
            · exact ⟨right_mem_segment ℝ _ _,
                Finset.mem_image.mpr ⟨(p.1 + 1, p.2), hmem_vertGrid _ (Or.inr (Or.inl hp')), rfl⟩⟩)
          rintro z ⟨hz_seg, hzV⟩
          rcases Finset.mem_image.mp hzV with ⟨q, -, rfl⟩
          rw [mem_gridHSeg_iff hη] at hz_seg
          simp only [gridPt_re, gridPt_im, Int.cast_add, Int.cast_one] at hz_seg
          have hq2 : q.2 = p.2 := by
            have : (q.2 : ℝ) = (p.2 : ℝ) := mul_right_cancel₀ hη.ne' hz_seg.2
            exact_mod_cast this
          have h1 : p.1 ≤ q.1 := by exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hz_seg.1.1
          have h2 : q.1 ≤ p.1 + 1 := by
            exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hz_seg.1.2
          rcases (show q.1 = p.1 ∨ q.1 = p.1 + 1 by omega) with hq1 | hq1
          · left; congr 1; exact Prod.ext hq1 hq2
          · right; congr 1; exact Prod.ext hq1 hq2
        · rcases Finset.mem_image.mp heV with ⟨p, hp_filt, rfl⟩
          have hp := (Finset.mem_filter.mp hp_filt).2
          have hp' : isVEdge (p.1, (p.2 + 1) - 1) := by
            have : (p.1, (p.2 + 1) - 1) = p := Prod.ext rfl (add_sub_cancel_right _ _)
            rwa [this]
          have hab : gridPt η p ≠ gridPt η (p.1, p.2 + 1) := fun h ↦ by
            have := Prod.mk.inj (gridPt_injective hη h); omega
          refine ⟨gridPt η p,
            Finset.mem_image.mpr ⟨p, hmem_vertGrid p (Or.inr (Or.inr (Or.inl hp))), rfl⟩,
            gridPt η (p.1, p.2 + 1),
            Finset.mem_image.mpr ⟨(p.1, p.2 + 1),
              hmem_vertGrid _ (Or.inr (Or.inr (Or.inr hp'))), rfl⟩,
            hab, complexSegmentPath _ _, injective_segmentPath hab, range_segmentPath _ _, ?_⟩
          refine Subset.antisymm ?_ (by
            rintro z (rfl | rfl)
            · exact ⟨left_mem_segment ℝ _ _,
                Finset.mem_image.mpr ⟨p, hmem_vertGrid p (Or.inr (Or.inr (Or.inl hp))), rfl⟩⟩
            · exact ⟨right_mem_segment ℝ _ _,
                Finset.mem_image.mpr ⟨(p.1, p.2 + 1),
                  hmem_vertGrid _ (Or.inr (Or.inr (Or.inr hp'))), rfl⟩⟩)
          rintro z ⟨hz_seg, hzV⟩
          rcases Finset.mem_image.mp hzV with ⟨q, -, rfl⟩
          rw [mem_gridVSeg_iff hη] at hz_seg
          simp only [gridPt_re, gridPt_im, Int.cast_add, Int.cast_one] at hz_seg
          have hq1 : q.1 = p.1 := by
            have : (q.1 : ℝ) = (p.1 : ℝ) := mul_right_cancel₀ hη.ne' hz_seg.1
            exact_mod_cast this
          have h1 : p.2 ≤ q.2 := by exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hz_seg.2.1
          have h2 : q.2 ≤ p.2 + 1 := by
            exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hz_seg.2.2
          rcases (show q.2 = p.2 ∨ q.2 = p.2 + 1 by omega) with hq2 | hq2
          · left; congr 1; exact Prod.ext hq1 hq2
          · right; congr 1; exact Prod.ext hq1 hq2
      edge_disj := fun e₁ he₁ e₂ he₂ hne z ⟨hz1, hz2⟩ ↦ by
        rcases Finset.mem_union.mp he₁ with he₁H | he₁V <;>
          rcases Finset.mem_union.mp he₂ with he₂H | he₂V
        · rcases Finset.mem_image.mp he₁H with ⟨p, hp_filt, rfl⟩
          rcases Finset.mem_image.mp he₂H with ⟨q, hq_filt, rfl⟩
          have hpq : p ≠ q := fun h ↦ hne (congrArg (gridHSeg η) h)
          rw [mem_gridHSeg_iff hη] at hz1 hz2
          have hpy : p.2 = q.2 := by
            have : (p.2 : ℝ) = (q.2 : ℝ) := mul_right_cancel₀ hη.ne' (hz1.2.symm.trans hz2.2)
            exact_mod_cast this
          have h1 : p.1 ≤ q.1 + 1 := by
            push_cast at hz2
            exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp
              (show (p.1 : ℝ) * η ≤ ((q.1 : ℝ) + 1) * η by linarith [hz1.1.1, hz2.1.2])
          have h2 : q.1 ≤ p.1 + 1 := by
            push_cast at hz1
            exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp
              (show (q.1 : ℝ) * η ≤ ((p.1 : ℝ) + 1) * η by linarith [hz2.1.1, hz1.1.2])
          rcases (show p.1 = q.1 + 1 ∨ q.1 = p.1 + 1 by
            have : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h hpy); omega) with h | h
          · have hz_eq : z = gridPt η p := by
              apply Complex.ext
              · simp only [gridPt_re]; have : (p.1 : ℝ) = (q.1 : ℝ) + 1 := by exact_mod_cast h
                push_cast at hz2; nlinarith
              · simp only [gridPt_im]; exact hz1.2
            rw [hz_eq]
            exact Finset.mem_image.mpr
              ⟨p, hmem_vertGrid p (Or.inl (Finset.mem_filter.mp hp_filt).2), rfl⟩
          · have hz_eq : z = gridPt η q := by
              apply Complex.ext
              · simp only [gridPt_re]; have : (q.1 : ℝ) = (p.1 : ℝ) + 1 := by exact_mod_cast h
                push_cast at hz1; nlinarith
              · simp only [gridPt_im]; exact hz2.2
            rw [hz_eq]
            exact Finset.mem_image.mpr
              ⟨q, hmem_vertGrid q (Or.inl (Finset.mem_filter.mp hq_filt).2), rfl⟩
        · rcases Finset.mem_image.mp he₁H with ⟨p, _, rfl⟩
          rcases Finset.mem_image.mp he₂V with ⟨q, hq_filt, rfl⟩
          rw [mem_gridHSeg_iff hη] at hz1; rw [mem_gridVSeg_iff hη] at hz2
          have hz_eq : z = gridPt η (q.1, p.2) := Complex.ext hz2.1 hz1.2
          have hq_sub : q.2 ≤ p.2 ∧ p.2 ≤ q.2 + 1 := by
            push_cast at hz2
            have h1 : (q.2 : ℝ) ≤ (p.2 : ℝ) := (mul_le_mul_iff_of_pos_right hη).mp
              (by linarith [hz1.2, hz2.2.1])
            have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) + 1 := (mul_le_mul_iff_of_pos_right hη).mp
              (by linarith [hz1.2, hz2.2.2])
            exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
          rw [hz_eq]
          rcases (show p.2 = q.2 ∨ p.2 = q.2 + 1 by omega) with h | h
          · rw [h]; exact Finset.mem_image.mpr ⟨q, hmem_vertGrid q
              (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp hq_filt).2))), rfl⟩
          · rw [h]
            have hq' : isVEdge (q.1, (q.2 + 1) - 1) := by
              have : (q.1, (q.2 + 1) - 1) = q := Prod.ext rfl (add_sub_cancel_right _ _)
              rw [this]; exact (Finset.mem_filter.mp hq_filt).2
            exact Finset.mem_image.mpr
              ⟨(q.1, q.2 + 1), hmem_vertGrid _ (Or.inr (Or.inr (Or.inr hq'))), rfl⟩
        · rcases Finset.mem_image.mp he₁V with ⟨q, hq_filt, rfl⟩
          rcases Finset.mem_image.mp he₂H with ⟨p, _, rfl⟩
          rw [mem_gridVSeg_iff hη] at hz1; rw [mem_gridHSeg_iff hη] at hz2
          have hz_eq : z = gridPt η (q.1, p.2) := Complex.ext hz1.1 hz2.2
          have hq_sub : q.2 ≤ p.2 ∧ p.2 ≤ q.2 + 1 := by
            push_cast at hz1
            have h1 : (q.2 : ℝ) ≤ (p.2 : ℝ) := (mul_le_mul_iff_of_pos_right hη).mp
              (by linarith [hz2.2, hz1.2.1])
            have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) + 1 := (mul_le_mul_iff_of_pos_right hη).mp
              (by linarith [hz2.2, hz1.2.2])
            exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
          rw [hz_eq]
          rcases (show p.2 = q.2 ∨ p.2 = q.2 + 1 by omega) with h | h
          · rw [h]; exact Finset.mem_image.mpr ⟨q, hmem_vertGrid q
              (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp hq_filt).2))), rfl⟩
          · rw [h]
            have hq' : isVEdge (q.1, (q.2 + 1) - 1) := by
              have : (q.1, (q.2 + 1) - 1) = q := Prod.ext rfl (add_sub_cancel_right _ _)
              rw [this]; exact (Finset.mem_filter.mp hq_filt).2
            exact Finset.mem_image.mpr
              ⟨(q.1, q.2 + 1), hmem_vertGrid _ (Or.inr (Or.inr (Or.inr hq'))), rfl⟩
        · rcases Finset.mem_image.mp he₁V with ⟨p, hp_filt, rfl⟩
          rcases Finset.mem_image.mp he₂V with ⟨q, hq_filt, rfl⟩
          have hpq : p ≠ q := fun h ↦ hne (congrArg (gridVSeg η) h)
          rw [mem_gridVSeg_iff hη] at hz1 hz2
          have hpx : p.1 = q.1 := by
            have : (p.1 : ℝ) = (q.1 : ℝ) := mul_right_cancel₀ hη.ne' (hz1.1.symm.trans hz2.1)
            exact_mod_cast this
          have h1 : p.2 ≤ q.2 + 1 := by
            push_cast at hz2
            exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp
              (show (p.2 : ℝ) * η ≤ ((q.2 : ℝ) + 1) * η by linarith [hz1.2.1, hz2.2.2])
          have h2 : q.2 ≤ p.2 + 1 := by
            push_cast at hz1
            exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp
              (show (q.2 : ℝ) * η ≤ ((p.2 : ℝ) + 1) * η by linarith [hz2.2.1, hz1.2.2])
          rcases (show p.2 = q.2 + 1 ∨ q.2 = p.2 + 1 by
            have : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hpx h); omega) with h | h
          · have hz_eq : z = gridPt η p := by
              apply Complex.ext
              · simp only [gridPt_re]; exact hz1.1
              · simp only [gridPt_im]; have : (p.2 : ℝ) = (q.2 : ℝ) + 1 := by exact_mod_cast h
                push_cast at hz2; nlinarith
            rw [hz_eq]
            exact Finset.mem_image.mpr ⟨p, hmem_vertGrid p
              (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp hp_filt).2))), rfl⟩
          · have hz_eq : z = gridPt η q := by
              apply Complex.ext
              · simp only [gridPt_re]; exact hz2.1
              · simp only [gridPt_im]; have : (q.2 : ℝ) = (p.2 : ℝ) + 1 := by exact_mod_cast h
                push_cast at hz1; nlinarith
            rw [hz_eq]
            exact Finset.mem_image.mpr ⟨q, hmem_vertGrid q
              (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp hq_filt).2))), rfl⟩
      vert_mem_edge := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨p, hp_filt, rfl⟩
        rcases (Finset.mem_filter.mp hp_filt).2 with h | h | h | h
        · exact ⟨gridHSeg η p, Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨hEdge_in_cand p h, h⟩, rfl⟩), left_mem_segment ℝ _ _⟩
        · refine ⟨gridHSeg η (p.1 - 1, p.2), Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(p.1 - 1, p.2), Finset.mem_filter.mpr ⟨hEdge_in_cand _ h, h⟩, rfl⟩), ?_⟩
          have : (p.1 - 1 + 1, p.2) = p := Prod.ext (sub_add_cancel _ _) rfl
          simpa [gridHSeg, this] using right_mem_segment ℝ (gridPt η (p.1 - 1, p.2)) (gridPt η p)
        · exact ⟨gridVSeg η p, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨vEdge_in_cand p h, h⟩, rfl⟩), left_mem_segment ℝ _ _⟩
        · refine ⟨gridVSeg η (p.1, p.2 - 1), Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(p.1, p.2 - 1), Finset.mem_filter.mpr ⟨vEdge_in_cand _ h, h⟩, rfl⟩), ?_⟩
          have : (p.1, p.2 - 1 + 1) = p := Prod.ext rfl (sub_add_cancel _ _)
          simpa [gridVSeg, this] using right_mem_segment ℝ (gridPt η (p.1, p.2 - 1)) (gridPt η p) }

private lemma mem_gridBoundaryGraph_edges_H {B : Finset (ℤ × ℤ)} {η : ℝ} (hη : 0 < η)
    (p : ℤ × ℤ) :
    gridHSeg η p ∈ (gridBoundaryGraph B η hη).edges ↔ ((p ∈ B) ↔ ((p.1, p.2 - 1) ∉ B)) := by
  classical
  dsimp only [gridBoundaryGraph]
  constructor
  · intro he
    rcases Finset.mem_union.mp he with heH | heV
    · rcases Finset.mem_image.mp heH with ⟨q, hq_filt, hq_eq⟩
      have hqp : q = p := gridHSeg_injective hη hq_eq
      subst hqp; exact (Finset.mem_filter.mp hq_filt).2
    · rcases Finset.mem_image.mp heV with ⟨q, _, hq_eq⟩
      exact (gridHSeg_ne_gridVSeg hη p q hq_eq.symm).elim
  · intro h
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, h⟩, rfl⟩)
    by_cases h1 : p ∈ B
    · exact Finset.mem_biUnion.mpr ⟨p, h1, by simp⟩
    · have h2 : (p.1, p.2 - 1) ∈ B := by by_contra hnot; exact h1 (h.mpr hnot)
      exact Finset.mem_biUnion.mpr ⟨(p.1, p.2 - 1), h2, by simp [sub_add_cancel]⟩

private lemma mem_gridBoundaryGraph_edges_V {B : Finset (ℤ × ℤ)} {η : ℝ} (hη : 0 < η)
    (p : ℤ × ℤ) :
    gridVSeg η p ∈ (gridBoundaryGraph B η hη).edges ↔ ((p ∈ B) ↔ ((p.1 - 1, p.2) ∉ B)) := by
  classical
  dsimp only [gridBoundaryGraph]
  constructor
  · intro he
    rcases Finset.mem_union.mp he with heH | heV
    · rcases Finset.mem_image.mp heH with ⟨q, _, hq_eq⟩
      exact (gridHSeg_ne_gridVSeg hη q p hq_eq).elim
    · rcases Finset.mem_image.mp heV with ⟨q, hq_filt, hq_eq⟩
      have hqp : q = p := gridVSeg_injective hη hq_eq
      subst hqp; exact (Finset.mem_filter.mp hq_filt).2
  · intro h
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, h⟩, rfl⟩)
    by_cases h1 : p ∈ B
    · exact Finset.mem_biUnion.mpr ⟨p, h1, by simp⟩
    · have h2 : (p.1 - 1, p.2) ∈ B := by by_contra hnot; exact h1 (h.mpr hnot)
      exact Finset.mem_biUnion.mpr ⟨(p.1 - 1, p.2), h2, by simp [sub_add_cancel]⟩

private noncomputable def quadInc (bR bL bU bD : Bool) (eR eL eU eD : Set ℂ) : Finset (Set ℂ) :=
  (if bR then {eR} else ∅) ∪ (if bL then {eL} else ∅) ∪
    (if bU then {eU} else ∅) ∪ (if bD then {eD} else ∅)

private lemma mem_quadInc_iff {bR bL bU bD : Bool} {eR eL eU eD e : Set ℂ} :
    e ∈ quadInc bR bL bU bD eR eL eU eD ↔
      (e = eR ∧ bR = true) ∨ (e = eL ∧ bL = true) ∨
      (e = eU ∧ bU = true) ∨ (e = eD ∧ bD = true) := by
  cases bR <;> cases bL <;> cases bU <;> cases bD <;> simp [quadInc]

private lemma card_quadInc_eq_two {eR eL eU eD : Set ℂ}
    (hne : eR ≠ eL ∧ eR ≠ eU ∧ eR ≠ eD ∧ eL ≠ eU ∧ eL ≠ eD ∧ eU ≠ eD)
    (b1 b2 b3 b4 : Bool)
    (hno : ¬ ((b1 = true ∧ b3 = true ∧ b2 = false ∧ b4 = false) ∨
              (b2 = true ∧ b4 = true ∧ b1 = false ∧ b3 = false)))
    (hbdry : ((b1 != b4) || (b2 != b3) || (b1 != b2) || (b4 != b3)) = true) :
    (quadInc (b1 != b4) (b2 != b3) (b1 != b2) (b4 != b3) eR eL eU eD).card = 2 := by
  rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all [quadInc]

/-- Every vertex of `gridBoundaryGraph B η hη` has degree `2` when `NoCheckerboard B`. -/
private lemma gridBoundaryGraph_deg_two {B : Finset (ℤ × ℤ)} (hchk : NoCheckerboard B)
    {η : ℝ} (hη : 0 < η) :
    ∀ v ∈ (gridBoundaryGraph B η hη).verts, (gridBoundaryGraph B η hη).degree v = 2 := by
  classical
  intro v hv
  have hv_ex : ∃ p : ℤ × ℤ, gridPt η p = v := by
    dsimp only [gridBoundaryGraph] at hv
    rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
    exact ⟨p, rfl⟩
  rcases hv_ex with ⟨p, rfl⟩
  let eR := gridHSeg η p
  let eL := gridHSeg η (p.1 - 1, p.2)
  let eU := gridVSeg η p
  let eD := gridVSeg η (p.1, p.2 - 1)
  have h4_ne : eR ≠ eL ∧ eR ≠ eU ∧ eR ≠ eD ∧ eL ≠ eU ∧ eL ≠ eD ∧ eU ≠ eD := by
    refine ⟨fun h ↦ by have := Prod.mk.inj (gridHSeg_injective hη h); omega,
      gridHSeg_ne_gridVSeg hη _ _, gridHSeg_ne_gridVSeg hη _ _,
      gridHSeg_ne_gridVSeg hη _ _, gridHSeg_ne_gridVSeg hη _ _,
      fun h ↦ by have := Prod.mk.inj (gridVSeg_injective hη h); omega⟩
  have hinc_sub : (gridBoundaryGraph B η hη).incident (gridPt η p) ⊆ {eR, eL, eU, eD} := by
    intro e he
    obtain ⟨heG, hp_on⟩ := (gridBoundaryGraph B η hη).mem_incident_iff.mp he
    dsimp only [gridBoundaryGraph] at heG
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp heG with heH | heV
    · rcases Finset.mem_image.mp heH with ⟨q, _, rfl⟩
      rw [mem_gridHSeg_iff hη] at hp_on
      simp only [gridPt_re, gridPt_im, Int.cast_add, Int.cast_one] at hp_on
      have hq2 : q.2 = p.2 := by
        have : (q.2 : ℝ) = (p.2 : ℝ) := mul_right_cancel₀ hη.ne' hp_on.2.symm
        exact_mod_cast this
      have h1 : q.1 ≤ p.1 := by
        exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hp_on.1.1
      have h2 : p.1 ≤ q.1 + 1 := by
        exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hp_on.1.2
      rcases (show q.1 = p.1 ∨ q.1 = p.1 - 1 by omega) with hq1 | hq1
      · left; congr 1; exact Prod.ext hq1 hq2
      · right; left; congr 1; exact Prod.ext hq1 hq2
    · rcases Finset.mem_image.mp heV with ⟨q, _, rfl⟩
      rw [mem_gridVSeg_iff hη] at hp_on
      simp only [gridPt_re, gridPt_im, Int.cast_add, Int.cast_one] at hp_on
      have hq1 : q.1 = p.1 := by
        have : (q.1 : ℝ) = (p.1 : ℝ) := mul_right_cancel₀ hη.ne' hp_on.1.symm
        exact_mod_cast this
      have h1 : q.2 ≤ p.2 := by
        exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hp_on.2.1
      have h2 : p.2 ≤ q.2 + 1 := by
        exact_mod_cast (mul_le_mul_iff_of_pos_right hη).mp hp_on.2.2
      rcases (show q.2 = p.2 ∨ q.2 = p.2 - 1 by omega) with hq2 | hq2
      · right; right; left; congr 1; exact Prod.ext hq1 hq2
      · right; right; right; congr 1; exact Prod.ext hq1 hq2
  have heR_iff : eR ∈ (gridBoundaryGraph B η hη).incident (gridPt η p) ↔
      ((p ∈ B) ↔ ((p.1, p.2 - 1) ∉ B)) := by
    rw [(gridBoundaryGraph B η hη).mem_incident_iff, mem_gridBoundaryGraph_edges_H hη]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, left_mem_segment ℝ _ _⟩⟩
  have heL_iff : eL ∈ (gridBoundaryGraph B η hη).incident (gridPt η p) ↔
      (((p.1 - 1, p.2) ∈ B) ↔ ((p.1 - 1, p.2 - 1) ∉ B)) := by
    rw [(gridBoundaryGraph B η hη).mem_incident_iff, mem_gridBoundaryGraph_edges_H hη]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    have : (p.1 - 1 + 1, p.2) = p := Prod.ext (sub_add_cancel _ _) rfl
    simpa [eL, gridHSeg, this] using right_mem_segment ℝ (gridPt η (p.1 - 1, p.2)) (gridPt η p)
  have heU_iff : eU ∈ (gridBoundaryGraph B η hη).incident (gridPt η p) ↔
      ((p ∈ B) ↔ ((p.1 - 1, p.2) ∉ B)) := by
    rw [(gridBoundaryGraph B η hη).mem_incident_iff, mem_gridBoundaryGraph_edges_V hη]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, left_mem_segment ℝ _ _⟩⟩
  have heD_iff : eD ∈ (gridBoundaryGraph B η hη).incident (gridPt η p) ↔
      (((p.1, p.2 - 1) ∈ B) ↔ ((p.1 - 1, p.2 - 1) ∉ B)) := by
    rw [(gridBoundaryGraph B η hη).mem_incident_iff, mem_gridBoundaryGraph_edges_V hη]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    have : (p.1, p.2 - 1 + 1) = p := Prod.ext rfl (sub_add_cancel _ _)
    simpa [eD, gridVSeg, this] using right_mem_segment ℝ (gridPt η (p.1, p.2 - 1)) (gridPt η p)
  let b1 : Bool := decide ((p.1, p.2) ∈ B)
  let b2 : Bool := decide ((p.1 - 1, p.2) ∈ B)
  let b3 : Bool := decide ((p.1 - 1, p.2 - 1) ∈ B)
  let b4 : Bool := decide ((p.1, p.2 - 1) ∈ B)
  have hb1 : (b1 = true) ↔ ((p.1, p.2) ∈ B) := iff_of_eq decide_eq_true_eq
  have hb2 : (b2 = true) ↔ ((p.1 - 1, p.2) ∈ B) := iff_of_eq decide_eq_true_eq
  have hb3 : (b3 = true) ↔ ((p.1 - 1, p.2 - 1) ∈ B) := iff_of_eq decide_eq_true_eq
  have hb4 : (b4 = true) ↔ ((p.1, p.2 - 1) ∈ B) := iff_of_eq decide_eq_true_eq
  have hbne : ∀ x y : Bool, ((x != y) = true) ↔ ((x = true) ↔ ¬ (y = true)) := by
    intro x y; cases x <;> cases y <;> simp
  have hbR : ((b1 != b4) = true) ↔ ((p ∈ B) ↔ ((p.1, p.2 - 1) ∉ B)) :=
    (hbne b1 b4).trans (iff_congr hb1 (not_congr hb4))
  have hbL : ((b2 != b3) = true) ↔ (((p.1 - 1, p.2) ∈ B) ↔ ((p.1 - 1, p.2 - 1) ∉ B)) :=
    (hbne b2 b3).trans (iff_congr hb2 (not_congr hb3))
  have hbU : ((b1 != b2) = true) ↔ ((p ∈ B) ↔ ((p.1 - 1, p.2) ∉ B)) :=
    (hbne b1 b2).trans (iff_congr hb1 (not_congr hb2))
  have hbD : ((b4 != b3) = true) ↔ (((p.1, p.2 - 1) ∈ B) ↔ ((p.1 - 1, p.2 - 1) ∉ B)) :=
    (hbne b4 b3).trans (iff_congr hb4 (not_congr hb3))
  have hinc_eq : (gridBoundaryGraph B η hη).incident (gridPt η p) =
      quadInc (b1 != b4) (b2 != b3) (b1 != b2) (b4 != b3) eR eL eU eD := by
    ext e
    rw [mem_quadInc_iff]
    constructor
    · intro he
      have he4 := hinc_sub he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he4
      rcases he4 with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hbR.mpr (heR_iff.mp he)⟩
      · exact Or.inr (Or.inl ⟨rfl, hbL.mpr (heL_iff.mp he)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hbU.mpr (heU_iff.mp he)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hbD.mpr (heD_iff.mp he)⟩))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact heR_iff.mpr (hbR.mp h)
      · exact heL_iff.mpr (hbL.mp h)
      · exact heU_iff.mpr (hbU.mp h)
      · exact heD_iff.mpr (hbD.mp h)
  have hno_bool : ¬ ((b1 = true ∧ b3 = true ∧ b2 = false ∧ b4 = false) ∨
      (b2 = true ∧ b4 = true ∧ b1 = false ∧ b3 = false)) := by
    simp only [b1, b2, b3, b4, decide_eq_true_eq, decide_eq_false_iff_not]
    exact hchk p.1 p.2
  have hbdry_bool : ((b1 != b4) || (b2 != b3) || (b1 != b2) || (b4 != b3)) = true := by
    obtain ⟨e, he⟩ := (gridBoundaryGraph B η hη).vert_mem_edge (gridPt η p) hv
    have he_inc : e ∈ quadInc (b1 != b4) (b2 != b3) (b1 != b2) (b4 != b3) eR eL eU eD :=
      hinc_eq ▸ ((gridBoundaryGraph B η hη).mem_incident_iff.mpr he)
    rcases mem_quadInc_iff.mp he_inc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  rw [(gridBoundaryGraph B η hη).degree_def, hinc_eq]
  exact card_quadInc_eq_two h4_ne b1 b2 b3 b4 hno_bool hbdry_bool

private lemma gridBoundaryGraph_locus_subset (B : Finset (ℤ × ℤ)) {η : ℝ} (hη : 0 < η) :
    (gridBoundaryGraph B η hη).locus ⊆ ⋃ c ∈ B, gridCell η c := by
  classical
  intro z hz
  rw [(gridBoundaryGraph B η hη).locus_def, mem_iUnion₂] at hz
  rcases hz with ⟨e, heG, hze⟩
  dsimp only [gridBoundaryGraph] at heG
  rcases Finset.mem_union.mp heG with heH | heV
  · rcases Finset.mem_image.mp heH with ⟨p, hp_filt, rfl⟩
    have hp := (Finset.mem_filter.mp hp_filt).2
    rw [mem_gridHSeg_iff hη] at hze
    by_cases hpB : p ∈ B
    · refine mem_iUnion₂.mpr ⟨p, hpB, mem_gridCell_iff.mpr ⟨hze.1, ?_⟩⟩
      push_cast; exact ⟨by linarith [hze.2], by linarith [hze.2]⟩
    · have hpB' : (p.1, p.2 - 1) ∈ B := by by_contra hnot; exact hpB (hp.mpr hnot)
      refine mem_iUnion₂.mpr ⟨(p.1, p.2 - 1), hpB', mem_gridCell_iff.mpr ⟨hze.1, ?_⟩⟩
      push_cast; exact ⟨by linarith [hze.2], by linarith [hze.2]⟩
  · rcases Finset.mem_image.mp heV with ⟨p, hp_filt, rfl⟩
    have hp := (Finset.mem_filter.mp hp_filt).2
    rw [mem_gridVSeg_iff hη] at hze
    by_cases hpB : p ∈ B
    · refine mem_iUnion₂.mpr ⟨p, hpB, mem_gridCell_iff.mpr ⟨?_, hze.2⟩⟩
      push_cast; exact ⟨by linarith [hze.1], by linarith [hze.1]⟩
    · have hpB' : (p.1 - 1, p.2) ∈ B := by by_contra hnot; exact hpB (hp.mpr hnot)
      refine mem_iUnion₂.mpr ⟨(p.1 - 1, p.2), hpB', mem_gridCell_iff.mpr ⟨?_, hze.2⟩⟩
      push_cast; exact ⟨by linarith [hze.1], by linarith [hze.1]⟩

private lemma frontier_gridCellUnion_subset_locus {B : Finset (ℤ × ℤ)}
    {η : ℝ} (hη : 0 < η) :
    frontier (⋃ c ∈ B, gridCell η c) ⊆ (gridBoundaryGraph B η hη).locus := by
  classical
  let U₀ : Set ℂ := ⋃ c ∈ B, gridCell η c
  have hU₀_closed : IsClosed U₀ :=
    (B.isCompact_biUnion fun c _ ↦ isCompact_gridCell η c).isClosed
  intro z hz
  have hzU₀ : z ∈ U₀ := hU₀_closed.frontier_subset hz
  by_contra hzG
  have hz_not_edge : ∀ e ∈ (gridBoundaryGraph B η hη).edges, z ∉ e := fun e he hze ↦
    hzG ((gridBoundaryGraph B η hη).locus_def ▸ mem_iUnion₂.mpr ⟨e, he, hze⟩)
  have hH_in_edges : ∀ p : ℤ × ℤ, ((p ∈ B) ↔ ((p.1, p.2 - 1) ∉ B)) →
      gridHSeg η p ∈ (gridBoundaryGraph B η hη).edges := fun p hh ↦
    (mem_gridBoundaryGraph_edges_H hη p).mpr hh
  have hV_in_edges : ∀ p : ℤ × ℤ, ((p ∈ B) ↔ ((p.1 - 1, p.2) ∉ B)) →
      gridVSeg η p ∈ (gridBoundaryGraph B η hη).edges := fun p hh ↦
    (mem_gridBoundaryGraph_edges_V hη p).mpr hh
  rcases mem_iUnion₂.mp hzU₀ with ⟨⟨i, j⟩, hijB, hz_cell⟩
  rw [mem_gridCell_iff] at hz_cell
  push_cast at hz_cell
  let xLo : ℝ := if z.re = (i : ℝ) * η then ((i : ℝ) - 1) * η else (i : ℝ) * η
  let xHi : ℝ := if z.re = ((i : ℝ) + 1) * η then ((i : ℝ) + 2) * η else ((i : ℝ) + 1) * η
  let yLo : ℝ := if z.im = (j : ℝ) * η then ((j : ℝ) - 1) * η else (j : ℝ) * η
  let yHi : ℝ := if z.im = ((j : ℝ) + 1) * η then ((j : ℝ) + 2) * η else ((j : ℝ) + 1) * η
  have hxLo_lt : xLo < z.re := by
    dsimp only [xLo]; split_ifs with hL
    · nlinarith
    · exact lt_of_le_of_ne hz_cell.1.1 (Ne.symm hL)
  have hxHi_gt : z.re < xHi := by
    dsimp only [xHi]; split_ifs with hR
    · nlinarith
    · exact lt_of_le_of_ne hz_cell.1.2 hR
  have hyLo_lt : yLo < z.im := by
    dsimp only [yLo]; split_ifs with hD
    · nlinarith
    · exact lt_of_le_of_ne hz_cell.2.1 (Ne.symm hD)
  have hyHi_gt : z.im < yHi := by
    dsimp only [yHi]; split_ifs with hU
    · nlinarith
    · exact lt_of_le_of_ne hz_cell.2.2 hU
  let d1 := min (z.re - xLo) (xHi - z.re)
  let d2 := min (z.im - yLo) (yHi - z.im)
  let d := min (min d1 d2) (η / 2)
  have hd_pos : 0 < d := by
    have : 0 < d1 := lt_min (sub_pos.mpr hxLo_lt) (sub_pos.mpr hxHi_gt)
    have : 0 < d2 := lt_min (sub_pos.mpr hyLo_lt) (sub_pos.mpr hyHi_gt)
    exact lt_min (lt_min ‹_› ‹_›) (by positivity)
  have hball_U₀ : ball z d ⊆ U₀ := by
    intro w hw
    rw [mem_ball, Complex.dist_eq] at hw
    have hre_w : |w.re - z.re| < d :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - z)) hw
    have him_w : |w.im - z.im| < d :=
      lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (w - z)) hw
    have hw_xLo : xLo < w.re := by
      have := (abs_lt.mp hre_w).1
      have : d ≤ z.re - xLo := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      linarith
    have hw_xHi : w.re < xHi := by
      have := (abs_lt.mp hre_w).2
      have : d ≤ xHi - z.re := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    have hw_yLo : yLo < w.im := by
      have := (abs_lt.mp him_w).1
      have : d ≤ z.im - yLo := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hw_yHi : w.im < yHi := by
      have := (abs_lt.mp him_w).2
      have : d ≤ yHi - z.im := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have hex_a : ∃ a : ℤ, (a = -1 ∨ a = 0 ∨ a = 1) ∧ (i + a, j) ∈ B ∧
        (((i + a : ℤ) : ℝ) * η ≤ w.re ∧ w.re ≤ ((i + a + 1 : ℤ) : ℝ) * η) := by
      by_cases h1 : w.re < (i : ℝ) * η
      · have hz_eq : z.re = (i : ℝ) * η := by
          by_contra hne; simp only [xLo, hne, ↓reduceIte] at hw_xLo; linarith
        have hL : (i - 1, j) ∈ B := by
          by_contra hL
          exact hz_not_edge (gridVSeg η (i, j)) (hV_in_edges (i, j) (by simp [hijB, hL]))
            ((mem_gridVSeg_iff hη (i, j) z).mpr ⟨hz_eq, by push_cast; exact hz_cell.2⟩)
        refine ⟨-1, Or.inl rfl, by simpa [sub_eq_add_neg] using hL, ?_, ?_⟩
        · simp only [xLo, hz_eq, ↓reduceIte] at hw_xLo; push_cast; linarith
        · push_cast; linarith
      · by_cases h2 : ((i : ℝ) + 1) * η < w.re
        · have hz_eq : z.re = ((i : ℝ) + 1) * η := by
            by_contra hne; simp only [xHi, hne, ↓reduceIte] at hw_xHi; linarith
          have hR : (i + 1, j) ∈ B := by
            by_contra hR
            exact hz_not_edge (gridVSeg η (i + 1, j))
              (hV_in_edges (i + 1, j) (by simp [hijB, hR]))
              ((mem_gridVSeg_iff hη (i + 1, j) z).mpr ⟨by push_cast; exact hz_eq,
                by push_cast; exact hz_cell.2⟩)
          refine ⟨1, Or.inr (Or.inr rfl), hR, ?_, ?_⟩
          · push_cast; linarith
          · simp only [xHi, hz_eq, ↓reduceIte] at hw_xHi; push_cast; linarith
        · exact ⟨0, Or.inr (Or.inl rfl), by simpa using hijB,
            by push_cast; linarith, by push_cast; linarith⟩
    have hex_b : ∃ b : ℤ, (b = -1 ∨ b = 0 ∨ b = 1) ∧ (i, j + b) ∈ B ∧
        (((j + b : ℤ) : ℝ) * η ≤ w.im ∧ w.im ≤ ((j + b + 1 : ℤ) : ℝ) * η) := by
      by_cases h1 : w.im < (j : ℝ) * η
      · have hz_eq : z.im = (j : ℝ) * η := by
          by_contra hne; simp only [yLo, hne, ↓reduceIte] at hw_yLo; linarith
        have hD : (i, j - 1) ∈ B := by
          by_contra hD
          exact hz_not_edge (gridHSeg η (i, j)) (hH_in_edges (i, j) (by simp [hijB, hD]))
            ((mem_gridHSeg_iff hη (i, j) z).mpr ⟨by push_cast; exact hz_cell.1, hz_eq⟩)
        refine ⟨-1, Or.inl rfl, by simpa [sub_eq_add_neg] using hD, ?_, ?_⟩
        · simp only [yLo, hz_eq, ↓reduceIte] at hw_yLo; push_cast; linarith
        · push_cast; linarith
      · by_cases h2 : ((j : ℝ) + 1) * η < w.im
        · have hz_eq : z.im = ((j : ℝ) + 1) * η := by
            by_contra hne; simp only [yHi, hne, ↓reduceIte] at hw_yHi; linarith
          have hU : (i, j + 1) ∈ B := by
            by_contra hU
            exact hz_not_edge (gridHSeg η (i, j + 1))
              (hH_in_edges (i, j + 1) (by simp [hijB, hU]))
              ((mem_gridHSeg_iff hη (i, j + 1) z).mpr ⟨by push_cast; exact hz_cell.1,
                by push_cast; exact hz_eq⟩)
          refine ⟨1, Or.inr (Or.inr rfl), hU, ?_, ?_⟩
          · push_cast; linarith
          · simp only [yHi, hz_eq, ↓reduceIte] at hw_yHi; push_cast; linarith
        · exact ⟨0, Or.inr (Or.inl rfl), by simpa using hijB,
            by push_cast; linarith, by push_cast; linarith⟩
    obtain ⟨a, ha_cases, haB, hwa⟩ := hex_a
    obtain ⟨b, hb_cases, hbB, hwb⟩ := hex_b
    have habB : (i + a, j + b) ∈ B := by
      rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
      · by_contra hnot
        have hz_re : z.re = (i : ℝ) * η := by
          by_contra hne; simp only [xLo, hne, ↓reduceIte] at hw_xLo; push_cast at hwa; linarith
        have hz_im : z.im = (j : ℝ) * η := by
          by_contra hne; simp only [yLo, hne, ↓reduceIte] at hw_yLo; push_cast at hwb; linarith
        have haB' : (i - 1, j) ∈ B := by simpa [sub_eq_add_neg] using haB
        have hnot' : (i - 1, j - 1) ∉ B := by simpa [sub_eq_add_neg] using hnot
        refine hz_not_edge (gridHSeg η (i - 1, j))
          (hH_in_edges (i - 1, j) (by simp [haB', hnot']))
          ((mem_gridHSeg_iff hη (i - 1, j) z).mpr ⟨⟨?_, ?_⟩, hz_im⟩)
        · push_cast; nlinarith
        · push_cast; nlinarith
      · simpa using haB
      · by_contra hnot
        have hz_re : z.re = (i : ℝ) * η := by
          by_contra hne; simp only [xLo, hne, ↓reduceIte] at hw_xLo; push_cast at hwa; linarith
        have hz_im : z.im = ((j : ℝ) + 1) * η := by
          by_contra hne; simp only [yHi, hne, ↓reduceIte] at hw_yHi; push_cast at hwb; linarith
        have haB' : (i - 1, j) ∈ B := by simpa [sub_eq_add_neg] using haB
        have hnot' : (i - 1, j + 1) ∉ B := by simpa [sub_eq_add_neg] using hnot
        refine hz_not_edge (gridHSeg η (i - 1, j + 1))
          (hH_in_edges (i - 1, j + 1) (by simp [haB', hnot']))
          ((mem_gridHSeg_iff hη (i - 1, j + 1) z).mpr ⟨⟨?_, ?_⟩, by push_cast; exact hz_im⟩)
        · push_cast; nlinarith
        · push_cast; nlinarith
      · simpa using hbB
      · simpa using hijB
      · simpa using hbB
      · by_contra hnot
        have hz_re : z.re = ((i : ℝ) + 1) * η := by
          by_contra hne; simp only [xHi, hne, ↓reduceIte] at hw_xHi; push_cast at hwa; linarith
        have hz_im : z.im = (j : ℝ) * η := by
          by_contra hne; simp only [yLo, hne, ↓reduceIte] at hw_yLo; push_cast at hwb; linarith
        have hnot' : (i + 1, j - 1) ∉ B := by simpa [sub_eq_add_neg] using hnot
        refine hz_not_edge (gridHSeg η (i + 1, j))
          (hH_in_edges (i + 1, j) (by simp [haB, hnot']))
          ((mem_gridHSeg_iff hη (i + 1, j) z).mpr ⟨⟨?_, ?_⟩, hz_im⟩)
        · push_cast; nlinarith
        · push_cast; nlinarith
      · simpa using haB
      · by_contra hnot
        have hz_re : z.re = ((i : ℝ) + 1) * η := by
          by_contra hne; simp only [xHi, hne, ↓reduceIte] at hw_xHi; push_cast at hwa; linarith
        have hz_im : z.im = ((j : ℝ) + 1) * η := by
          by_contra hne; simp only [yHi, hne, ↓reduceIte] at hw_yHi; push_cast at hwb; linarith
        refine hz_not_edge (gridHSeg η (i + 1, j + 1))
          (hH_in_edges (i + 1, j + 1) (by simp [haB, hnot]))
          ((mem_gridHSeg_iff hη (i + 1, j + 1) z).mpr ⟨⟨?_, ?_⟩, by push_cast; exact hz_im⟩)
        · push_cast; nlinarith
        · push_cast; nlinarith
    exact mem_iUnion₂.mpr ⟨(i + a, j + b), habB, mem_gridCell_iff.mpr ⟨hwa, hwb⟩⟩
  exact hz.2 (mem_interior.mpr ⟨ball z d, hball_U₀, isOpen_ball, mem_ball_self hd_pos⟩)

private lemma floor_div_mem_Icc {y R s : ℝ} (hs : 0 < s) (hy : |y| < R) :
    ⌊y / s⌋ ∈ Finset.Icc (-(⌈R / s⌉ + 2)) (⌈R / s⌉ + 2) := by
  rw [Finset.mem_Icc]
  have h1 : (-R) / s ≤ y / s := div_le_div_of_nonneg_right (neg_le_of_abs_le hy.le) hs.le
  have h2 : y / s ≤ R / s := div_le_div_of_nonneg_right (le_of_abs_le hy.le) hs.le
  have h3 : (⌊y / s⌋ : ℝ) ≤ (⌈R / s⌉ : ℝ) := ((Int.floor_le _).trans h2).trans (Int.le_ceil _)
  have h4 : (-(⌈R / s⌉ : ℝ) - 1) < (⌊y / s⌋ : ℝ) := by
    have := Int.lt_floor_add_one (y / s)
    have hceil := Int.le_ceil (R / s)
    linarith [show (-R) / s = -(R / s) by ring]
  exact ⟨by exact_mod_cast (show (-(⌈R / s⌉ + 2 : ℤ) : ℝ) ≤ ⌊y / s⌋ by push_cast; linarith),
    by exact_mod_cast (show (⌊y / s⌋ : ℝ) ≤ (⌈R / s⌉ + 2 : ℤ) by push_cast; linarith)⟩

private lemma gridBoundaryGraph_locus_coords (B : Finset (ℤ × ℤ)) {η : ℝ} (hη : 0 < η) :
    ∀ z ∈ (gridBoundaryGraph B η hη).locus,
      (∃ i ∈ (B.biUnion fun c ↦ {c.1, c.1 + 1}), z.re = (i : ℝ) * η) ∨
      (∃ j ∈ (B.biUnion fun c ↦ {c.2, c.2 + 1}), z.im = (j : ℝ) * η) := by
  classical
  intro z hz
  rw [(gridBoundaryGraph B η hη).locus_def, mem_iUnion₂] at hz
  rcases hz with ⟨e, heG, hze⟩
  dsimp only [gridBoundaryGraph] at heG
  rcases Finset.mem_union.mp heG with heH | heV
  · rcases Finset.mem_image.mp heH with ⟨p, hp_filt, rfl⟩
    have hp := (Finset.mem_filter.mp hp_filt).2
    rw [mem_gridHSeg_iff hη] at hze
    right
    refine ⟨p.2, ?_, hze.2⟩
    by_cases hpB : p ∈ B
    · exact Finset.mem_biUnion.mpr ⟨p, hpB, by simp⟩
    · have hpB' : (p.1, p.2 - 1) ∈ B := by by_contra hnot; exact hpB (hp.mpr hnot)
      exact Finset.mem_biUnion.mpr ⟨(p.1, p.2 - 1), hpB', by simp [sub_add_cancel]⟩
  · rcases Finset.mem_image.mp heV with ⟨p, hp_filt, rfl⟩
    have hp := (Finset.mem_filter.mp hp_filt).2
    rw [mem_gridVSeg_iff hη] at hze
    left
    refine ⟨p.1, ?_, hze.1⟩
    by_cases hpB : p ∈ B
    · exact Finset.mem_biUnion.mpr ⟨p, hpB, by simp⟩
    · have hpB' : (p.1 - 1, p.2) ∈ B := by by_contra hnot; exact hpB (hp.mpr hnot)
      exact Finset.mem_biUnion.mpr ⟨(p.1 - 1, p.2), hpB', by simp [sub_add_cancel]⟩

/-- For any compact `K ⊆ ℂ`, `δ > 0`, and step `η > 0` with `10 * η < δ`, constructs a
checkerboard-free cell set `B` whose cell union `U₀` encloses `K` inside `Metric.thickening δ K`
and whose boundary graph locus separates `K` from `U₀ᶜ`. -/
private lemma exists_gridEnvelope_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    {δ η : ℝ} (hη_pos : 0 < η) (h10 : 10 * η < δ) :
    ∃ B : Finset (ℤ × ℤ),
      NoCheckerboard B ∧
      K ⊆ (⋃ c ∈ B, gridCell η c) ∧
      (⋃ c ∈ B, gridCell η c) ⊆ thickening δ K ∧
      Disjoint K (gridBoundaryGraph B η hη_pos).locus ∧
      (gridBoundaryGraph B η hη_pos).locus ⊆ (⋃ c ∈ B, gridCell η c) ∧
      frontier (⋃ c ∈ B, gridCell η c) ⊆ (gridBoundaryGraph B η hη_pos).locus := by
  classical
  have h3η_pos : 0 < 3 * η := by positivity
  obtain ⟨R, _, hK_ball⟩ := hK.isBounded.subset_ball_lt 0 0
  let M : ℤ := ⌈R / (3 * η)⌉ + 2
  let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let F : Finset (ℤ × ℤ) := box.filter fun c ↦ (gridCell (3 * η) c ∩ K).Nonempty
  have hF_cov : ∀ x ∈ K, ∃ c ∈ F, x ∈ gridCell (3 * η) c := by
    intro x hx
    have hxcell : x ∈ gridCell (3 * η) (⌊x.re / (3 * η)⌋, ⌊x.im / (3 * η)⌋) :=
      mem_gridCell_floor h3η_pos x
    have hxR : ‖x‖ < R := by simpa [Complex.dist_eq] using hK_ball hx
    refine ⟨(⌊x.re / (3 * η)⌋, ⌊x.im / (3 * η)⌋), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨floor_div_mem_Icc h3η_pos (lt_of_le_of_lt (Complex.abs_re_le_norm x) hxR),
       floor_div_mem_Icc h3η_pos (lt_of_le_of_lt (Complex.abs_im_le_norm x) hxR)⟩,
      ⟨x, hxcell, hx⟩⟩, hxcell⟩
  let B : Finset (ℤ × ℤ) :=
    F.biUnion fun c ↦
      Finset.Icc (3 * c.1 - 1) (3 * c.1 + 3) ×ˢ Finset.Icc (3 * c.2 - 1) (3 * c.2 + 3)
  let U₀ : Set ℂ := ⋃ c ∈ B, gridCell η c
  have hU₀_sub : U₀ ⊆ thickening δ K := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨⟨i, j⟩, hijB, hz_cell⟩
    rcases Finset.mem_biUnion.mp hijB with ⟨⟨m, n⟩, hmnF, hij_box⟩
    rcases Finset.mem_product.mp hij_box with ⟨hi_icc, hj_icc⟩
    rw [Finset.mem_Icc] at hi_icc hj_icc
    rcases (Finset.mem_filter.mp hmnF).2 with ⟨x, hx_cell, hxK⟩
    rw [mem_gridCell_iff] at hz_cell hx_cell
    have hi_lo : ((3 * m - 1 : ℤ) : ℝ) ≤ i := by exact_mod_cast hi_icc.1
    have hi_hi : (i : ℝ) ≤ ((3 * m + 3 : ℤ) : ℝ) := by exact_mod_cast hi_icc.2
    have hj_lo : ((3 * n - 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast hj_icc.1
    have hj_hi : (j : ℝ) ≤ ((3 * n + 3 : ℤ) : ℝ) := by exact_mod_cast hj_icc.2
    push_cast at hi_lo hi_hi hj_lo hj_hi hz_cell hx_cell
    have hre_diff : |z.re - x.re| ≤ 5 * η := by
      rw [abs_le]; constructor <;> nlinarith [hz_cell.1.1, hz_cell.1.2, hx_cell.1.1, hx_cell.1.2]
    have him_diff : |z.im - x.im| ≤ 5 * η := by
      rw [abs_le]; constructor <;> nlinarith [hz_cell.2.1, hz_cell.2.2, hx_cell.2.1, hx_cell.2.2]
    have hdist : dist z x < δ := by
      rw [Complex.dist_eq]
      have htri := Complex.norm_le_abs_re_add_abs_im (z - x)
      simp only [Complex.sub_re, Complex.sub_im] at htri
      linarith
    exact mem_thickening_iff.mpr ⟨x, hxK, hdist⟩
  have hfloor_icc : ∀ (y : ℝ) (m : ℤ),
      (m : ℝ) * (3 * η) ≤ y → y ≤ ((m + 1 : ℤ) : ℝ) * (3 * η) →
      ⌊y / η⌋ ∈ Finset.Icc (3 * m - 1) (3 * m + 3) := by
    intro y m hy1 hy2
    rw [Finset.mem_Icc]
    have hlt1 : (3 * m - 1 : ℤ) < ⌊y / η⌋ + 1 := by
      exact_mod_cast (show ((3 * m - 1 : ℤ) : ℝ) < (⌊y / η⌋ : ℝ) + 1 by
        have := Int.lt_floor_add_one (y / η)
        have hdiv : ((3 * m - 1 : ℤ) : ℝ) < y / η := by
          rw [lt_div_iff₀ hη_pos]; push_cast at hy1 ⊢; linarith
        linarith)
    have hlt2 : ⌊y / η⌋ < 3 * m + 4 := by
      exact_mod_cast (show (⌊y / η⌋ : ℝ) < ((3 * m + 4 : ℤ) : ℝ) by
        have hdiv : y / η < ((3 * m + 4 : ℤ) : ℝ) := by
          rw [div_lt_iff₀ hη_pos]; push_cast at hy2 ⊢; linarith
        exact (Int.floor_le _).trans_lt hdiv)
    omega
  have hK_U₀ : K ⊆ U₀ := by
    intro x hxK
    obtain ⟨⟨m, n⟩, hmnF, hx_cell⟩ := hF_cov x hxK
    rw [mem_gridCell_iff] at hx_cell
    exact mem_iUnion₂.mpr ⟨(⌊x.re / η⌋, ⌊x.im / η⌋), Finset.mem_biUnion.mpr ⟨(m, n), hmnF,
      Finset.mem_product.mpr ⟨hfloor_icc x.re m hx_cell.1.1 hx_cell.1.2,
        hfloor_icc x.im n hx_cell.2.1 hx_cell.2.2⟩⟩, mem_gridCell_floor hη_pos x⟩
  have hseg_icc : ∀ (q : ℤ) (y : ℝ) (m : ℤ),
      (q : ℝ) * η ≤ y → y ≤ ((q + 1 : ℤ) : ℝ) * η →
      (m : ℝ) * (3 * η) ≤ y → y ≤ ((m + 1 : ℤ) : ℝ) * (3 * η) →
      3 * m - 1 ≤ q ∧ q ≤ 3 * m + 3 := by
    intro q y m hq1 hq2 hm1 hm2
    push_cast at hq2 hm2
    have h1 : (3 * m - 1 : ℤ) < q + 1 := by
      exact_mod_cast (mul_lt_mul_iff_of_pos_right hη_pos).mp
        (show ((3 * m - 1 : ℤ) : ℝ) * η < ((q + 1 : ℤ) : ℝ) * η by push_cast; linarith)
    have h2 : q < 3 * m + 4 := by
      exact_mod_cast (mul_lt_mul_iff_of_pos_right hη_pos).mp
        (show (q : ℝ) * η < ((3 * m + 4 : ℤ) : ℝ) * η by push_cast; linarith)
    omega
  have heq_icc : ∀ (q : ℤ) (y : ℝ) (m : ℤ),
      y = (q : ℝ) * η → (m : ℝ) * (3 * η) ≤ y → y ≤ ((m + 1 : ℤ) : ℝ) * (3 * η) →
      3 * m ≤ q ∧ q ≤ 3 * m + 3 := by
    intro q y m hqy hm1 hm2
    push_cast at hm2
    have h1 : (3 * m : ℤ) ≤ q := by
      exact_mod_cast (mul_le_mul_iff_of_pos_right hη_pos).mp
        (show ((3 * m : ℤ) : ℝ) * η ≤ (q : ℝ) * η by push_cast; linarith)
    have h2 : q ≤ 3 * m + 3 := by
      exact_mod_cast (mul_le_mul_iff_of_pos_right hη_pos).mp
        (show (q : ℝ) * η ≤ ((3 * m + 3 : ℤ) : ℝ) * η by push_cast; linarith)
    omega
  have hK_disj_Glocus : Disjoint K (gridBoundaryGraph B η hη_pos).locus := by
    rw [disjoint_left]
    intro x hxK hxG
    obtain ⟨⟨m, n⟩, hmnF, hx_cell⟩ := hF_cov x hxK
    rw [mem_gridCell_iff] at hx_cell
    have hblock : ∀ a b : ℤ, 3 * m - 1 ≤ a → a ≤ 3 * m + 3 →
        3 * n - 1 ≤ b → b ≤ 3 * n + 3 → (a, b) ∈ B := fun a b ha1 ha2 hb1 hb2 ↦
      Finset.mem_biUnion.mpr ⟨(m, n), hmnF,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha2⟩, Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩⟩
    rw [(gridBoundaryGraph B η hη_pos).locus_def, mem_iUnion₂] at hxG
    rcases hxG with ⟨e, heG, hxe⟩
    dsimp only [gridBoundaryGraph] at heG
    rcases Finset.mem_union.mp heG with heH | heV
    · rcases Finset.mem_image.mp heH with ⟨p, hp_filt, rfl⟩
      rw [mem_gridHSeg_iff hη_pos] at hxe
      obtain ⟨hp1_lo, hp1_hi⟩ := hseg_icc p.1 x.re m hxe.1.1 hxe.1.2 hx_cell.1.1 hx_cell.1.2
      obtain ⟨hp2_lo, hp2_hi⟩ := heq_icc p.2 x.im n hxe.2 hx_cell.2.1 hx_cell.2.2
      exact ((Finset.mem_filter.mp hp_filt).2.mp (hblock p.1 p.2 hp1_lo hp1_hi (by omega) hp2_hi))
        (hblock p.1 (p.2 - 1) hp1_lo hp1_hi (by omega) (by omega))
    · rcases Finset.mem_image.mp heV with ⟨p, hp_filt, rfl⟩
      rw [mem_gridVSeg_iff hη_pos] at hxe
      obtain ⟨hp1_lo, hp1_hi⟩ := heq_icc p.1 x.re m hxe.1 hx_cell.1.1 hx_cell.1.2
      obtain ⟨hp2_lo, hp2_hi⟩ := hseg_icc p.2 x.im n hxe.2.1 hxe.2.2 hx_cell.2.1 hx_cell.2.2
      exact ((Finset.mem_filter.mp hp_filt).2.mp (hblock p.1 p.2 (by omega) hp1_hi hp2_lo hp2_hi))
        (hblock (p.1 - 1) p.2 (by omega) (by omega) hp2_lo hp2_hi)
  exact ⟨B, noCheckerboard_block5 F, hK_U₀, hU₀_sub, hK_disj_Glocus,
    gridBoundaryGraph_locus_subset B hη_pos, frontier_gridCellUnion_subset_locus hη_pos⟩

private theorem exists_isJordanCurve_separating_compact_of_open_step {K U : Set ℂ}
    (hK : IsCompact K) (_hU : IsOpen U) (_hKU : K ⊆ U)
    {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ Uᶜ)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_thick : ∃ δ > 0, thickening δ K ⊆ U ∧ 10 * η < δ) :
    ∃ (γ : Set ℂ) (Ix Iy : Finset ℤ),
      IsJordanCurve γ ∧ JordanSeparates γ v₁ v₂ ∧ γ ⊆ U \ K ∧
      ∀ z ∈ γ, (∃ i ∈ Ix, z.re = (i : ℝ) * η) ∨ (∃ j ∈ Iy, z.im = (j : ℝ) * η) := by
  classical
  obtain ⟨δ, hδ_pos, hδ_sub, h10⟩ := hη_thick
  obtain ⟨B, hchk, hK_U₀, hU₀_thick, hK_disj_Glocus, hGlocus_sub_U₀, hfr_sub_Glocus⟩ :=
    exists_gridEnvelope_of_isCompact hK hη_pos h10
  let U₀ : Set ℂ := ⋃ c ∈ B, gridCell η c
  have hU₀_sub_U : U₀ ⊆ U := hU₀_thick.trans hδ_sub
  let G := gridBoundaryGraph B η hη_pos
  have hU₀_closed : IsClosed U₀ :=
    (B.isCompact_biUnion fun c _ ↦ isCompact_gridCell η c).isClosed
  obtain ⟨r, E, -, hE_sub, hE_disj, hE_jord, -, -, hG_loc⟩ :=
    Homeomorph.MappingClassGroup.exists_cycle_decomposition_of_deg_two G
      (gridBoundaryGraph_deg_two hchk hη_pos)
  let C : Fin r → Set ℂ := fun k ↦ ⋃ e ∈ E k, e
  have hC_sub_Glocus : ∀ k : Fin r, C k ⊆ G.locus := fun k z hz ↦ by
    rw [G.locus_def]; obtain ⟨e, hek, hze⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨e, hE_sub k hek, hze⟩
  have hC_cpt : ∀ k : Fin r, IsCompact (C k) := fun k ↦ (hE_jord k).isCompact
  have hC_bdd : ∀ k : Fin r, IsBounded (C k) := fun k ↦ (hC_cpt k).isBounded
  have hv₁_U₀ : v₁ ∈ U₀ := hK_U₀ hv₁
  have hv₁_not_Glocus : v₁ ∉ G.locus := disjoint_left.mp hK_disj_Glocus hv₁
  have hv₂_not_U₀ : v₂ ∉ U₀ := fun h ↦ hv₂ (hU₀_sub_U h)
  have hv₂_not_Glocus : v₂ ∉ G.locus := fun h ↦ hv₂_not_U₀ (hGlocus_sub_U₀ h)
  have hv₂_not_comp_Glocus : v₂ ∉ connectedComponentIn (G.locus)ᶜ v₁ := by
    intro hcomp
    have hGlocus_closed : IsClosed G.locus := by
      rw [G.locus_def]
      refine (G.edges.isCompact_biUnion fun e he ↦ ?_).isClosed
      obtain ⟨_, _, _, _, _, γ, _, rfl, _⟩ := G.edge_arc e he
      exact isCompact_range γ.continuous
    have hU₀_sdiff_open : IsOpen (U₀ \ G.locus) := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzU, hzG⟩
      have hz_int : z ∈ interior U₀ := by
        rw [← self_sdiff_frontier]
        exact ⟨hzU, fun h ↦ hzG (hfr_sub_Glocus h)⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hz_int,
        hGlocus_closed.isOpen_compl.mem_nhds hzG] with w hw1 hw2
      exact ⟨hw1, hw2⟩
    have hcov : connectedComponentIn (G.locus)ᶜ v₁ ⊆ (U₀ \ G.locus) ∪ U₀ᶜ := by
      intro z hz
      by_cases hzU : z ∈ U₀
      · exact Or.inl ⟨hzU, connectedComponentIn_subset _ _ hz⟩
      · exact Or.inr hzU
    obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_connectedComponentIn (U₀ \ G.locus) U₀ᶜ
      hU₀_sdiff_open hU₀_closed.isOpen_compl hcov
      ⟨v₁, mem_connectedComponentIn hv₁_not_Glocus, hv₁_U₀, hv₁_not_Glocus⟩
      ⟨v₂, hcomp, hv₂_not_U₀⟩
    exact hw2 hw1.1
  have hex_k : ∃ k : Fin r, v₂ ∉ connectedComponentIn (C k)ᶜ v₁ := by
    by_contra hall
    push Not at hall
    have hind : ∀ m : ℕ, m ≤ r →
        v₂ ∈ connectedComponentIn (⋃ (k : Fin r) (_ : k.val < m), C k)ᶜ v₁ := by
      intro m
      induction m with
      | zero =>
        intro _
        have hemp : (⋃ (k : Fin r) (_ : k.val < 0), C k) = ∅ := by simp
        rw [hemp, compl_empty, connectedComponentIn_univ]
        exact isPreconnected_univ.subset_connectedComponent (mem_univ v₁) (mem_univ v₂)
      | succ m ih =>
        intro hm
        let km : Fin r := ⟨m, hm⟩
        let S : Set ℂ := ⋃ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val < m), C k
        have hS_eq : S = ⋃ (k : Fin r) (_ : k.val < m), C k := by ext z; simp [S]
        have hS_cpt : IsCompact S :=
          (Finset.univ.filter fun k : Fin r ↦ k.val < m).isCompact_biUnion fun k _ ↦ hC_cpt k
        have hS_disj : Disjoint S (C km) := by
          rw [disjoint_left]
          intro z hzS hzkm
          rcases mem_iUnion₂.mp hzS with ⟨k, hkm, hzk⟩
          rw [Finset.mem_filter] at hkm
          have hne : k ≠ km := fun h ↦ by subst h; exact Nat.lt_irrefl m hkm.2
          exact disjoint_left.mp (hE_disj hne) hzk hzkm
        have hunion : (⋃ (k : Fin r) (_ : k.val < m + 1), C k) = S ∪ C km := by
          ext z; simp only [S, km, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            exists_prop, mem_union]
          constructor
          · rintro ⟨k, hlt, hzk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
            · exact Or.inl ⟨k, hlt', hzk⟩
            · exact Or.inr hzk
          · rintro (⟨k, hlt, hzk⟩ | hzk)
            · exact ⟨k, Nat.lt_succ_of_lt hlt, hzk⟩
            · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hzk⟩
        rw [hunion]
        exact janiszewski hS_cpt.isClosed (hC_cpt km).isClosed hS_cpt.isBounded (hC_bdd km)
          (by rw [hS_disj.inter_eq]; exact isPreconnected_empty)
          (hS_eq ▸ ih (Nat.le_of_lt hm)) (hall km)
    have hfull : (⋃ (k : Fin r) (_ : k.val < r), C k) = G.locus := by
      rw [hG_loc]
      ext z; simp only [C, mem_iUnion, exists_prop]
      exact ⟨fun ⟨k, _, e, he, hze⟩ ↦ ⟨k, e, he, hze⟩, fun ⟨k, e, he, hze⟩ ↦ ⟨k, k.isLt, e, he,
          hze⟩⟩
    have hmem := hind r le_rfl
    rw [hfull] at hmem
    exact hv₂_not_comp_Glocus hmem
  obtain ⟨k, hk_sep⟩ := hex_k
  have hv₁_not_Ck : v₁ ∉ C k := fun h ↦ hv₁_not_Glocus (hC_sub_Glocus k h)
  have hv₂_not_Ck : v₂ ∉ C k := fun h ↦ hv₂_not_Glocus (hC_sub_Glocus k h)
  refine ⟨C k, B.biUnion (fun c ↦ {c.1, c.1 + 1}), B.biUnion (fun c ↦ {c.2, c.2 + 1}),
    hE_jord k,
    (hE_jord k).jordanSeparates_iff_connectedComponentIn_ne hv₁_not_Ck hv₂_not_Ck |>.mpr
      fun heq ↦ hk_sep (heq ▸ mem_connectedComponentIn hv₂_not_Ck),
    fun z hz ↦ ⟨hU₀_sub_U (hGlocus_sub_U₀ (hC_sub_Glocus k hz)),
      fun hzK ↦ disjoint_right.mp hK_disj_Glocus (hC_sub_Glocus k hz) hzK⟩,
    fun z hz ↦ gridBoundaryGraph_locus_coords B hη_pos z (hC_sub_Glocus k hz)⟩

/-- **Grid-envelope planar Jordan separation**: if `K ⊆ ℂ` is compact and `U ⊆ ℂ` is open with
`K ⊆ U`, then any `v₁ ∈ K` and `v₂ ∈ Uᶜ` are separated by a planar Jordan curve `γ ⊆ U \ K`. -/
theorem exists_isJordanCurve_separating_compact_of_open {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ Uᶜ) :
    ∃ γ : Set ℂ, IsJordanCurve γ ∧ JordanSeparates γ v₁ v₂ ∧ γ ⊆ U \ K := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨γ, _, _, hγ, hsep, hsub, -⟩ := exists_isJordanCurve_separating_compact_of_open_step
    hK hU hKU hv₁ hv₂ (by positivity : 0 < δ / 12) ⟨δ, hδ_pos, hδ_sub, by linarith⟩
  exact ⟨γ, hγ, hsep, hsub⟩

/-- **Non-dyadic shifted grid planar Jordan separation**: if `K ⊆ ℂ` is compact and `U ⊆ ℂ` is
open with `K ⊆ U`, then any `v₁ ∈ K` and `v₂ ∈ Uᶜ` are separated by a planar Jordan curve
`γ ⊆ U \ K` whose points lie on finitely many horizontal or vertical lines with shifted
coordinates `(i + 1 / 3) * (2⁻¹) ^ M`. -/
theorem exists_isJordanCurve_separating_compact_of_open_nondyadic {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ Uᶜ) :
    ∃ (γ : Set ℂ) (M : ℕ) (Ix Iy : Finset ℤ),
      IsJordanCurve γ ∧ JordanSeparates γ v₁ v₂ ∧ γ ⊆ U \ K ∧
      ∀ z ∈ γ, (∃ i ∈ Ix, z.re = ((i : ℝ) + 1 / 3) * (2⁻¹ : ℝ) ^ M) ∨
               (∃ j ∈ Iy, z.im = ((j : ℝ) + 1 / 3) * (2⁻¹ : ℝ) ^ M) := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨M, hM⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < δ / 12) (by norm_num : (2⁻¹ : ℝ) < 1)
  let η : ℝ := (2⁻¹ : ℝ) ^ M
  have hη_pos : 0 < η := by positivity
  have h10 : 10 * η < δ := by dsimp [η]; linarith
  let c₀ : ℂ := ⟨η / 3, η / 3⟩
  let τ : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ z - c₀
      invFun := fun z ↦ z + c₀
      left_inv := fun z ↦ sub_add_cancel z c₀
      right_inv := fun z ↦ add_sub_cancel_right z c₀
      continuous_toFun := continuous_id.sub continuous_const
      continuous_invFun := continuous_id.add continuous_const }
  have hK' : IsCompact (τ '' K) := hK.image τ.continuous
  have hU' : IsOpen (τ '' U) := τ.isOpen_image.mpr hU
  have hKU' : τ '' K ⊆ τ '' U := image_mono hKU
  have hthick' : thickening δ (τ '' K) ⊆ τ '' U := by
    intro w hw
    rw [mem_thickening_iff] at hw
    obtain ⟨y, hy, hwy⟩ := hw
    obtain ⟨x, hxK, rfl⟩ := hy
    refine ⟨w + c₀, hδ_sub (mem_thickening_iff.mpr ⟨x, hxK, ?_⟩), by simp [τ]⟩
    have hdist : w + c₀ - x = w - (x - c₀) := by ring
    simpa [τ, dist_eq_norm, hdist] using (show dist w (x - c₀) < δ from hwy)
  obtain ⟨γ', Ix, Iy, hγ', hsep', hsub', hcoords⟩ :=
    exists_isJordanCurve_separating_compact_of_open_step hK' hU' hKU'
      (mem_image_of_mem τ hv₁) (fun h ↦ hv₂ (by
        rcases h with ⟨x, hxU, hx⟩
        have hxeq : x = v₂ := τ.injective hx
        rwa [← hxeq]))
      hη_pos ⟨δ, hδ_pos, hthick', h10⟩
  refine ⟨τ.symm '' γ', M, Ix, Iy, hγ'.image_homeomorph τ.symm, ?_, ?_, ?_⟩
  · simpa [τ.apply_symm_apply] using
      (jordanSeparates_image_homeomorph_iff τ.symm).mpr hsep'
  · rintro z ⟨w, hwγ', rfl⟩
    have hw := hsub' hwγ'
    refine ⟨?_, ?_⟩
    · rcases hw.1 with ⟨u, hu, huw⟩
      have : u = τ.symm w := by rw [← huw]; exact (τ.symm_apply_apply u).symm
      rwa [← this]
    · intro hzK
      exact hw.2 ⟨τ.symm w, hzK, τ.apply_symm_apply w⟩
  · rintro z ⟨w, hwγ', rfl⟩
    have hwc := hcoords w hwγ'
    rcases hwc with ⟨i, hi, hre⟩ | ⟨j, hj, him⟩
    · left
      refine ⟨i, hi, ?_⟩
      change (w + c₀).re = ((i : ℝ) + 1 / 3) * η
      rw [Complex.add_re, hre]
      dsimp [c₀]
      ring
    · right
      refine ⟨j, hj, ?_⟩
      change (w + c₀).im = ((j : ℝ) + 1 / 3) * η
      rw [Complex.add_im, him]
      dsimp [c₀]
      ring

/-- **Disjoint-sets planar Jordan separation** (Whyburn 1964, Ch. II, p. 34, special case): if
`V₁ ⊆ ℂ` is compact and `V₂ ⊆ ℂ` is closed and disjoint from `V₁`, then any `v₁ ∈ V₁` and
`v₂ ∈ V₂` are separated by a planar Jordan curve `γ ⊆ ℂ` disjoint from `V₁ ∪ V₂` and lying within
the `ε`-neighborhood of `V₁` (`0 < ε`). -/
theorem exists_isJordanCurve_separates_of_disjoint {V₁ V₂ : Set ℂ}
    (hV₁ : IsCompact V₁) (hV₂ : IsClosed V₂) (hdisj : Disjoint V₁ V₂)
    {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Set ℂ, IsJordanCurve γ ∧ JordanSeparates γ v₁ v₂ ∧
      Disjoint γ (V₁ ∪ V₂) ∧ ∀ z ∈ γ, ∃ x ∈ V₁, dist z x < ε := by
  obtain ⟨γ, hγ, hsep, hsub⟩ := exists_isJordanCurve_separating_compact_of_open
    hV₁ (isOpen_thickening.inter hV₂.isOpen_compl)
    (subset_inter (self_subset_thickening hε V₁) hdisj.subset_compl_right)
    hv₁ (fun h ↦ h.2 hv₂)
  refine ⟨γ, hγ, hsep, disjoint_union_right.mpr ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · exact disjoint_left.mpr fun z hz hV₁' ↦ (hsub hz).2 hV₁'
  · exact disjoint_left.mpr fun z hz hV₂' ↦ (hsub hz).1.2 hV₂'
  · exact mem_thickening_iff.mp (hsub hz).1.1

end DisjointSeparation

end PlanarSeparation
