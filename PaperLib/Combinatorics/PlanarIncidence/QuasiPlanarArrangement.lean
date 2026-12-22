module

public import PaperLib.Combinatorics.PlanarIncidence.GeometricDrawing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Planar Subdivision Graph of Quasi-Planar Straight-Line Drawings

Given a general-position straight-line drawing `ν : V → EuclideanSpace ℝ (Fin 2)` of a simple
graph `G` with no three pairwise crossing edges, subdividing each edge at its crossing points
yields a planar straight-line arrangement graph `SimpleGraph.arrangementGraph G ν` on
`SimpleGraph.arrangementVertexSet G ν ⊆ ℂ`, developed completely under standard Lean axioms.

## Main declarations

- `planarToComplex`, `crossingPointSet`, `arrangementVertexSet`, `edgeSubdivPoints`,
  `arrangementGraph` (with `_def` and `_iff` APIs).
- `unique_crossing_of_edgesCross`, `exists_unique_pair_of_mem_crossingPointSet`,
  `arrangementGraph_unique_parentEdge`.
- `finite_crossingPointSet`, `finite_arrangementVertexSet`, `disjoint_range_crossingPointSet`,
  `ncard_arrangementVertexSet`, `ncard_edgeSet_arrangementGraph`.
- `arrangementGraph_vertex_notMem_openSegment`, `arrangementGraph_disjoint_openSegment`.
- `arrangementGraph_ncard_neighborSet_original`, `arrangementGraph_degree_original`,
  `arrangementGraph_crossing_neighbors`, `arrangementGraph_ncard_neighborSet_crossing`,
  `not_arrangementGraph_crossing_triangle`.
-/

public section

namespace SimpleGraph

open scoped Affine

universe u

/-! ### 1. Plane-to-Complex Identification and Affine Line Geometry -/

section PlanarToComplex

/-- Canonical `ℝ`-linear identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
def planarToComplex (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨p 0, p 1⟩

/-- Definitional expansion of `SimpleGraph.planarToComplex`. -/
theorem planarToComplex_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex p = ⟨p 0, p 1⟩ := by rw [planarToComplex]

@[simp]
theorem planarToComplex_re (p : EuclideanSpace ℝ (Fin 2)) : (planarToComplex p).re = p 0 := by
  rw [planarToComplex_def]

@[simp]
theorem planarToComplex_im (p : EuclideanSpace ℝ (Fin 2)) : (planarToComplex p).im = p 1 := by
  rw [planarToComplex_def]

private def complexToPlanar (z : ℂ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.re, z.im]

private lemma complexToPlanar_planarToComplex (p : EuclideanSpace ℝ (Fin 2)) :
    complexToPlanar (planarToComplex p) = p := by
  ext i; fin_cases i <;> simp [complexToPlanar]

private lemma planarToComplex_complexToPlanar (z : ℂ) :
    planarToComplex (complexToPlanar z) = z := by
  apply Complex.ext <;> simp [complexToPlanar]

/-- `SimpleGraph.planarToComplex` is injective. -/
theorem planarToComplex_injective : Function.Injective planarToComplex :=
  Function.LeftInverse.injective complexToPlanar_planarToComplex

@[simp]
theorem planarToComplex_add (p q : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (p + q) = planarToComplex p + planarToComplex q := by
  apply Complex.ext <;> simp [planarToComplex_def]

@[simp]
theorem planarToComplex_smul (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (r • p) = r • planarToComplex p := by
  apply Complex.ext <;> simp [planarToComplex_def, Complex.real_smul]

@[simp]
theorem planarToComplex_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (p - q) = planarToComplex p - planarToComplex q := by
  apply Complex.ext <;> simp [planarToComplex_def]

/-- `SimpleGraph.planarToComplex` preserves and reflects membership in closed segments. -/
theorem planarToComplex_mem_segment_iff {x p q : EuclideanSpace ℝ (Fin 2)} :
    planarToComplex x ∈ segment ℝ (planarToComplex p) (planarToComplex q) ↔
      x ∈ segment ℝ p q :=
  ⟨fun ⟨a, b, ha, hb, hab, h⟩ ↦ ⟨a, b, ha, hb, hab, planarToComplex_injective (by
      simpa [planarToComplex_add, planarToComplex_smul] using h)⟩,
   fun ⟨a, b, ha, hb, hab, h⟩ ↦ ⟨a, b, ha, hb, hab, by
      simp [← h, planarToComplex_add, planarToComplex_smul]⟩⟩

/-- `SimpleGraph.planarToComplex` preserves and reflects membership in open segments. -/
theorem planarToComplex_mem_openSegment_iff {x p q : EuclideanSpace ℝ (Fin 2)} :
    planarToComplex x ∈ openSegment ℝ (planarToComplex p) (planarToComplex q) ↔
      x ∈ openSegment ℝ p q :=
  ⟨fun ⟨a, b, ha, hb, hab, h⟩ ↦ ⟨a, b, ha, hb, hab, planarToComplex_injective (by
      simpa [planarToComplex_add, planarToComplex_smul] using h)⟩,
   fun ⟨a, b, ha, hb, hab, h⟩ ↦ ⟨a, b, ha, hb, hab, by
      simp [← h, planarToComplex_add, planarToComplex_smul]⟩⟩

private lemma mem_openSegment_planarToComplex_iff {z : ℂ} {p q : EuclideanSpace ℝ (Fin 2)} :
    z ∈ openSegment ℝ (planarToComplex p) (planarToComplex q) ↔
      complexToPlanar z ∈ openSegment ℝ p q := by
  rw [← planarToComplex_mem_openSegment_iff, planarToComplex_complexToPlanar]

private lemma mem_affineSpan_planarToComplex_iff {z : ℂ} {p q : EuclideanSpace ℝ (Fin 2)} :
    z ∈ affineSpan ℝ ({planarToComplex p, planarToComplex q} : Set ℂ) ↔
      complexToPlanar z ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, planarToComplex_injective ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
  · rw [AffineMap.lineMap_apply_module, planarToComplex_add, planarToComplex_smul,
      planarToComplex_smul, planarToComplex_complexToPlanar]
    simpa [AffineMap.lineMap_apply_module] using hr
  · have h := congrArg planarToComplex hr
    rw [AffineMap.lineMap_apply_module, planarToComplex_add, planarToComplex_smul,
      planarToComplex_smul, planarToComplex_complexToPlanar] at h
    simpa [AffineMap.lineMap_apply_module] using h

private lemma mem_affineSpan_of_mem_segment_complex {z a b : ℂ} (hz : z ∈ segment ℝ a b) :
    z ∈ affineSpan ℝ ({a, b} : Set ℂ) := by
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  rw [show s = 1 - t by linarith, ← AffineMap.lineMap_apply_module]
  exact AffineMap.lineMap_mem_affineSpan_pair t a b

private lemma mem_affineSpan_of_mem_openSegment_complex {z a b : ℂ}
    (hz : z ∈ openSegment ℝ a b) : z ∈ affineSpan ℝ ({a, b} : Set ℂ) :=
  mem_affineSpan_of_mem_segment_complex (openSegment_subset_segment ℝ a b hz)

private lemma eq_of_left_mem_openSegment_complex {a b : ℂ} (h : a ∈ openSegment ℝ a b) : a = b := by
  rcases h with ⟨s, t, _, ht, hst, heq⟩
  have h1 : t • (b - a) = 0 := by
    have h2 : s • a + t • b - a = t • (b - a) := by rw [show s = 1 - t by linarith]; module
    rw [← h2, sub_eq_zero.mpr heq]
  exact ((smul_eq_zero.mp h1).resolve_left ht.ne' |> sub_eq_zero.mp).symm

private lemma eq_of_right_mem_openSegment_complex {a b : ℂ} (h : b ∈ openSegment ℝ a b) : a = b :=
  (eq_of_left_mem_openSegment_complex (openSegment_symm ℝ a b ▸ h)).symm

private lemma openSegment_eq_of_sym2_eq_complex {V : Type u}
    {ν : V → EuclideanSpace ℝ (Fin 2)} {u v a b : V} (h : s(u, v) = s(a, b)) :
    openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v)) =
      openSegment ℝ (planarToComplex (ν a)) (planarToComplex (ν b)) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact openSegment_symm ℝ _ _

private noncomputable def segParam (a b z : ℂ) : ℝ :=
  ((z - a) * starRingEnd ℂ (b - a)).re / Complex.normSq (b - a)

private lemma segParam_lineMap {a b : ℂ} (hab : a ≠ b) (t : ℝ) :
    segParam a b ((1 - t) • a + t • b) = t := by
  have hns : Complex.normSq (b - a) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)).ne'
  have hsub : (1 - t) • a + t • b - a = t • (b - a) := by module
  unfold segParam
  rw [hsub, Complex.real_smul, mul_assoc, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_div_cancel_right₀ t hns

private lemma segParam_left {a b : ℂ} (hab : a ≠ b) : segParam a b a = 0 := by
  simpa using segParam_lineMap hab 0

private lemma segParam_right {a b : ℂ} (hab : a ≠ b) : segParam a b b = 1 := by
  simpa using segParam_lineMap hab 1

private lemma lineMap_segParam_of_mem_segment {a b z : ℂ} (hab : a ≠ b)
    (hz : z ∈ segment ℝ a b) : (1 - segParam a b z) • a + (segParam a b z) • b = z := by
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  rw [show s = 1 - t by linarith, segParam_lineMap hab]

private lemma segParam_mem_Icc_of_mem_segment {a b z : ℂ} (hab : a ≠ b)
    (hz : z ∈ segment ℝ a b) : segParam a b z ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [show s = 1 - t by linarith, segParam_lineMap hab]; exact ⟨ht, by linarith⟩

private lemma segParam_injOn_segment {a b : ℂ} (hab : a ≠ b) :
    Set.InjOn (segParam a b) (segment ℝ a b) := fun x hx y hy hxy ↦ by
  rw [← lineMap_segParam_of_mem_segment hab hx, ← lineMap_segParam_of_mem_segment hab hy, hxy]

private lemma mem_openSegment_of_segParam_lt {a b z₁ z₂ z₃ : ℂ} (hab : a ≠ b)
    (h₁ : z₁ ∈ segment ℝ a b) (h₂ : z₂ ∈ segment ℝ a b) (h₃ : z₃ ∈ segment ℝ a b)
    (h13 : segParam a b z₁ < segParam a b z₃) (h32 : segParam a b z₃ < segParam a b z₂) :
    z₃ ∈ openSegment ℝ z₁ z₂ := by
  set t₁ := segParam a b z₁; set t₂ := segParam a b z₂; set t₃ := segParam a b z₃
  have hden : 0 < t₂ - t₁ := by linarith
  let r := (t₃ - t₁) / (t₂ - t₁)
  refine ⟨1 - r, r, ?_, div_pos (by linarith) hden, by ring, ?_⟩
  · rw [show 1 - r = (t₂ - t₃) / (t₂ - t₁) by dsimp [r]; field_simp [hden.ne']; ring]
    exact div_pos (by linarith) hden
  · rw [← lineMap_segParam_of_mem_segment hab h₁, ← lineMap_segParam_of_mem_segment hab h₂,
      ← lineMap_segParam_of_mem_segment hab h₃]
    have h1 : (1 - r) • ((1 - t₁) • a + t₁ • b) + r • ((1 - t₂) • a + t₂ • b) =
        (1 - ((1 - r) * t₁ + r * t₂)) • a + ((1 - r) * t₁ + r * t₂) • b := by module
    rw [h1, show (1 - r) * t₁ + r * t₂ = t₃ by dsimp [r]; field_simp [hden.ne']; ring]

private lemma mem_openSegment_iff_segParam_between {a b z₁ z₂ z₃ : ℂ} (hab : a ≠ b)
    (h₁ : z₁ ∈ segment ℝ a b) (h₂ : z₂ ∈ segment ℝ a b) (h₃ : z₃ ∈ segment ℝ a b)
    (hne : z₁ ≠ z₂) :
    z₃ ∈ openSegment ℝ z₁ z₂ ↔
      (segParam a b z₁ < segParam a b z₃ ∧ segParam a b z₃ < segParam a b z₂) ∨
        (segParam a b z₂ < segParam a b z₃ ∧ segParam a b z₃ < segParam a b z₁) := by
  set t₁ := segParam a b z₁; set t₂ := segParam a b z₂; set t₃ := segParam a b z₃
  have htne : t₁ ≠ t₂ := fun h ↦ hne (segParam_injOn_segment hab h₁ h₂ h)
  refine ⟨fun ⟨s, r, hs, hr, hsr, hcomb⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨h13, h32⟩ ↦ mem_openSegment_of_segParam_lt hab h₁ h₂ h₃ h13 h32)
    (fun ⟨h23, h31⟩ ↦ openSegment_symm ℝ z₂ z₁ ▸
      mem_openSegment_of_segParam_lt hab h₂ h₁ h₃ h23 h31)⟩
  have hlin : (1 - (s * t₁ + r * t₂)) • a + (s * t₁ + r * t₂) • b = z₃ := by
    rw [← hcomb, ← lineMap_segParam_of_mem_segment hab h₁,
      ← lineMap_segParam_of_mem_segment hab h₂, show s = 1 - r by linarith]; module
  have ht3 : t₃ = s * t₁ + r * t₂ := by
    have h := congrArg (segParam a b) hlin; rw [segParam_lineMap hab] at h; exact h.symm
  have hd1 : t₃ - t₁ = r * (t₂ - t₁) := by rw [ht3, show s = 1 - r by linarith]; ring
  have hd2 : t₂ - t₃ = s * (t₂ - t₁) := by rw [ht3, show r = 1 - s by linarith]; ring
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · exact Or.inl ⟨by linarith [mul_pos hr (sub_pos.mpr hlt)],
      by linarith [mul_pos hs (sub_pos.mpr hlt)]⟩
  · exact Or.inr ⟨by linarith [mul_pos hs (sub_pos.mpr hgt)],
      by linarith [mul_pos hr (sub_pos.mpr hgt)]⟩

private lemma openSegment_subset_openSegment_of_mem_segment {a b z₁ z₂ : ℂ} (hab : a ≠ b)
    (h₁ : z₁ ∈ segment ℝ a b) (h₂ : z₂ ∈ segment ℝ a b) (hne : z₁ ≠ z₂) :
    openSegment ℝ z₁ z₂ ⊆ openSegment ℝ a b := by
  intro z hz
  have hz_seg := (convex_segment a b).segment_subset h₁ h₂ (openSegment_subset_segment ℝ z₁ z₂ hz)
  have ht₁ := segParam_mem_Icc_of_mem_segment hab h₁
  have ht₂ := segParam_mem_Icc_of_mem_segment hab h₂
  have ht : segParam a b z ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases (mem_openSegment_iff_segParam_between hab h₁ h₂ hz_seg hne).mp hz with
      ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  rw [← lineMap_segParam_of_mem_segment hab hz_seg]
  exact ⟨1 - segParam a b z, segParam a b z, by linarith [ht.2], ht.1, by ring, rfl⟩

private lemma mem_affineSpan_of_im_mul_conj_eq_zero {a b z : ℂ} (hab : a ≠ b)
    (him : ((b - a) * starRingEnd ℂ (z - a)).im = 0) :
    z ∈ affineSpan ℝ ({a, b} : Set ℂ) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; refine ⟨segParam a b z, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hns : Complex.normSq (b - a) ≠ 0 := (Complex.normSq_pos.mpr hba).ne'
  have hprod : ((z - a) - segParam a b z • (b - a)) * starRingEnd ℂ (b - a) = 0 := by
    rw [sub_mul, Complex.real_smul, mul_assoc, Complex.mul_conj]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re, segParam]
      rw [div_mul_cancel₀ _ hns, sub_self]
    · have him' := him
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im] at him'
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.zero_im,
        zero_mul, mul_zero, add_zero, sub_zero]; linarith
  have hdiff : z - a = segParam a b z • (b - a) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right ((map_ne_zero (starRingEnd ℂ)).mpr hba))
  calc (1 - segParam a b z) • a + segParam a b z • b = a + segParam a b z • (b - a) := by module
    _ = z := by rw [← hdiff, add_sub_cancel]

private lemma open_interval_eq_of_no_interior_endpoints {a b c d z : ℝ}
    (hz1 : (a < z ∧ z < b) ∨ (b < z ∧ z < a)) (hz2 : (c < z ∧ z < d) ∨ (d < z ∧ z < c))
    (hc : ¬ ((a < c ∧ c < b) ∨ (b < c ∧ c < a))) (hd : ¬ ((a < d ∧ d < b) ∨ (b < d ∧ d < a)))
    (ha : ¬ ((c < a ∧ a < d) ∨ (d < a ∧ a < c))) (hb : ¬ ((c < b ∧ b < d) ∨ (d < b ∧ b < c))) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  wlog hab : a < z ∧ z < b generalizing a b
  · rcases hz1 with h | h
    · exact absurd h hab
    · exact (this (Or.inl h) (fun x ↦ hc x.symm) (fun x ↦ hd x.symm) hb ha h).elim
        (fun ⟨e1, e2⟩ ↦ Or.inr ⟨e2, e1⟩) (fun ⟨e1, e2⟩ ↦ Or.inl ⟨e2, e1⟩)
  wlog hcd : c < z ∧ z < d generalizing c d
  · rcases hz2 with h | h
    · exact absurd h hcd
    · exact (this (Or.inl h) hd hc (fun x ↦ ha x.symm) (fun x ↦ hb x.symm) h).symm
  refine Or.inl ⟨by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ hc (Or.inl ⟨hlt, by linarith⟩)) (fun hgt ↦ ha (Or.inl ⟨hgt, by linarith⟩)),
    by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ hb (Or.inl ⟨by linarith, hlt⟩)) (fun hgt ↦ hd (Or.inl ⟨by linarith, hgt⟩))⟩

private lemma not_three_mutually_outside {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃) (h31 : t₃ ≠ t₁)
    (h3 : ¬ ((t₁ < t₃ ∧ t₃ < t₂) ∨ (t₂ < t₃ ∧ t₃ < t₁)))
    (h1 : ¬ ((t₂ < t₁ ∧ t₁ < t₃) ∨ (t₃ < t₁ ∧ t₁ < t₂)))
    (h2 : ¬ ((t₃ < t₂ ∧ t₂ < t₁) ∨ (t₁ < t₂ ∧ t₂ < t₃))) : False := by
  rcases lt_or_gt_of_ne h12 with a | a <;> rcases lt_or_gt_of_ne h23 with b | b <;>
    rcases lt_or_gt_of_ne h31 with c | c
  all_goals first | linarith | exact h2 (Or.inr ⟨a, b⟩) | exact h1 (Or.inr ⟨c, a⟩) |
    exact h3 (Or.inl ⟨c, b⟩) | exact h3 (Or.inr ⟨b, c⟩) | exact h1 (Or.inl ⟨a, c⟩) |
    exact h2 (Or.inl ⟨b, a⟩)

end PlanarToComplex

/-! ### 2. Crossing Points, Edge Subdivision Points, and the Arrangement Graph -/

section ArrangementDefs

variable {V : Type u}

/-- The set of crossing points in `ℂ` of a straight-line drawing `ν` of `G`. -/
def crossingPointSet (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) : Set ℂ :=
  {z : ℂ | ∃ u₁ v₁ u₂ v₂ : V,
    G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
    z ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁)) ∧
    z ∈ openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂))}

/-- Definitional expansion of `SimpleGraph.crossingPointSet`. -/
theorem crossingPointSet_def (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) :
    crossingPointSet G ν = {z : ℂ | ∃ u₁ v₁ u₂ v₂ : V,
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      z ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁)) ∧
      z ∈ openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂))} := by
  rw [crossingPointSet]

@[simp]
theorem mem_crossingPointSet_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)} {z : ℂ} :
    z ∈ crossingPointSet G ν ↔ ∃ u₁ v₁ u₂ v₂ : V,
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      z ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁)) ∧
      z ∈ openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂)) := Iff.rfl

/-- The vertex set of the planar arrangement of `(G, ν)`: original embedded vertices together
with all edge crossing points. -/
def arrangementVertexSet (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) : Set ℂ :=
  Set.range (planarToComplex ∘ ν) ∪ crossingPointSet G ν

/-- Definitional expansion of `SimpleGraph.arrangementVertexSet`. -/
theorem arrangementVertexSet_def (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) :
    arrangementVertexSet G ν = Set.range (planarToComplex ∘ ν) ∪ crossingPointSet G ν := by
  rw [arrangementVertexSet]

@[simp]
theorem mem_arrangementVertexSet_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {z : ℂ} :
    z ∈ arrangementVertexSet G ν ↔
      z ∈ Set.range (planarToComplex ∘ ν) ∨ z ∈ crossingPointSet G ν := Iff.rfl

/-- Every embedded original vertex belongs to `SimpleGraph.arrangementVertexSet`. -/
theorem planarToComplex_mem_arrangementVertexSet (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) (v : V) :
    planarToComplex (ν v) ∈ arrangementVertexSet G ν :=
  Or.inl ⟨v, rfl⟩

/-- The subdivision points along edge `(u, v)`: its two endpoints together with all crossing
points lying in its open straight-line segment. -/
def edgeSubdivPoints (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) (u v : V) : Set ℂ :=
  {planarToComplex (ν u), planarToComplex (ν v)} ∪
    {z ∈ crossingPointSet G ν |
      z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v))}

/-- Definitional expansion of `SimpleGraph.edgeSubdivPoints`. -/
theorem edgeSubdivPoints_def (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    edgeSubdivPoints G ν u v = {planarToComplex (ν u), planarToComplex (ν v)} ∪
      {z ∈ crossingPointSet G ν |
        z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v))} := by
  rw [edgeSubdivPoints]

@[simp]
theorem mem_edgeSubdivPoints_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {u v : V} {z : ℂ} :
    z ∈ edgeSubdivPoints G ν u v ↔
      (z = planarToComplex (ν u) ∨ z = planarToComplex (ν v)) ∨
        (z ∈ crossingPointSet G ν ∧
          z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v))) := Iff.rfl

/-- Symmetry of `SimpleGraph.edgeSubdivPoints` in the edge endpoints. -/
theorem edgeSubdivPoints_symm (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    edgeSubdivPoints G ν u v = edgeSubdivPoints G ν v u := by
  ext z; simp only [mem_edgeSubdivPoints_iff, openSegment_symm]; tauto

private lemma edgeSubdivPoints_eq_of_sym2_eq {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} {u v a b : V} (h : s(u, v) = s(a, b)) :
    edgeSubdivPoints G ν u v = edgeSubdivPoints G ν a b := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact edgeSubdivPoints_symm G ν u v

private lemma edgeSubdivPoints_subset_arrangementVertexSet {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (u v : V) :
    edgeSubdivPoints G ν u v ⊆ arrangementVertexSet G ν :=
  fun _ h ↦ h.elim (fun h' ↦ h'.elim (fun e ↦ Or.inl ⟨u, e.symm⟩) (fun e ↦ Or.inl ⟨v, e.symm⟩))
    (fun ⟨hz, _⟩ ↦ Or.inr hz)

private lemma edgeSubdivPoints_subset_segment {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (u v : V) :
    edgeSubdivPoints G ν u v ⊆ segment ℝ (planarToComplex (ν u)) (planarToComplex (ν v)) :=
  fun _ h ↦ h.elim
    (fun h' ↦ h'.elim (fun e ↦ e ▸ left_mem_segment ℝ _ _) (fun e ↦ e ▸ right_mem_segment ℝ _ _))
    (fun ⟨_, hz⟩ ↦ openSegment_subset_segment ℝ _ _ hz)

/-- The planar arrangement (subdivision) graph of `(G, ν)`: two distinct arrangement vertices
are adjacent if they are consecutive subdivision points along some edge of `G`. -/
def arrangementGraph (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)) :
    SimpleGraph (arrangementVertexSet G ν) where
  Adj p q :=
    p ≠ q ∧ ∃ u v : V, G.Adj u v ∧
      p.val ∈ edgeSubdivPoints G ν u v ∧ q.val ∈ edgeSubdivPoints G ν u v ∧
      ∀ r ∈ edgeSubdivPoints G ν u v, r ∉ openSegment ℝ p.val q.val
  symm := ⟨fun p q ⟨hne, u, v, hadj, hp, hq, hconsec⟩ ↦
    ⟨hne.symm, u, v, hadj, hq, hp, fun r hr hmem ↦
      hconsec r hr (openSegment_symm ℝ p.val q.val ▸ hmem)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem arrangementGraph_adj_iff {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}
    {p q : arrangementVertexSet G ν} :
    (arrangementGraph G ν).Adj p q ↔
      p ≠ q ∧ ∃ u v : V, G.Adj u v ∧
        p.val ∈ edgeSubdivPoints G ν u v ∧ q.val ∈ edgeSubdivPoints G ν u v ∧
        ∀ r ∈ edgeSubdivPoints G ν u v, r ∉ openSegment ℝ p.val q.val := Iff.rfl

end ArrangementDefs

/-! ### 3. Uniqueness of Crossings, Parent Edges, and Straight-Line Planarity -/

section GeometryAndPlanarity

variable {V : Type u} {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}

private lemma edge_endpoints_ne (hD : G.IsGeneralPositionDrawing ν) {u v : V} (huv : G.Adj u v) :
    planarToComplex (ν u) ≠ planarToComplex (ν v) :=
  fun h ↦ G.ne_of_adj huv (hD.injective_vertex (planarToComplex_injective h))

private lemma eq_of_mem_affineSpan_edge_inter (hD : G.IsGeneralPositionDrawing ν)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {z₁ z₂ : ℂ}
    (hz₁₁ : z₁ ∈ affineSpan ℝ ({planarToComplex (ν u₁), planarToComplex (ν v₁)} : Set ℂ))
    (hz₁₂ : z₁ ∈ affineSpan ℝ ({planarToComplex (ν u₂), planarToComplex (ν v₂)} : Set ℂ))
    (hz₂₁ : z₂ ∈ affineSpan ℝ ({planarToComplex (ν u₁), planarToComplex (ν v₁)} : Set ℂ))
    (hz₂₂ : z₂ ∈ affineSpan ℝ ({planarToComplex (ν u₂), planarToComplex (ν v₂)} : Set ℂ)) :
    z₁ = z₂ := by
  by_contra hne_z
  have hex : ∃ w w' : V, s(w, w') = s(u₂, v₂) ∧ w ≠ u₁ ∧ w ≠ v₁ := by
    by_cases hu : u₂ ≠ u₁ ∧ u₂ ≠ v₁
    · exact ⟨u₂, v₂, rfl, hu.1, hu.2⟩
    · refine ⟨v₂, u₂, Sym2.eq_swap, fun hv1 ↦ ?_, fun hv2 ↦ ?_⟩ <;>
      · rcases not_and_or.mp hu with h | h <;> rw [not_not] at h
        · first | exact G.ne_of_adj h₂ (h.trans hv1.symm) | exact hne (by rw [h, hv2])
        · first | exact hne (by rw [hv1, h, Sym2.eq_swap]) | exact G.ne_of_adj h₂ (h.trans hv2.symm)
  rcases hex with ⟨w, w', hww', hwu₁, hwv₁⟩
  have hpair : ({planarToComplex (ν w), planarToComplex (ν w')} : Set ℂ) =
      {planarToComplex (ν u₂), planarToComplex (ν v₂)} := by
    rcases Sym2.eq_iff.mp hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.pair_comm _ _
  rw [← hpair] at hz₁₂ hz₂₂
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz₁₂ with ⟨s₁, hs₁⟩
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz₂₂ with ⟨s₂, hs₂⟩
  have hsne : s₁ ≠ s₂ := fun h ↦ hne_z (hs₁.symm.trans (h ▸ hs₂))
  have hden : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hsne.symm
  let c : ℝ := -s₁ / (s₂ - s₁)
  have hw_eq : planarToComplex (ν w) = AffineMap.lineMap z₁ z₂ c := by
    rw [AffineMap.lineMap_apply_module, ← hs₁, ← hs₂,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    have hcomb : (1 - c) • ((1 - s₁) • planarToComplex (ν w) + s₁ • planarToComplex (ν w')) +
        c • ((1 - s₂) • planarToComplex (ν w) + s₂ • planarToComplex (ν w')) =
        ((1 - c) * (1 - s₁) + c * (1 - s₂)) • planarToComplex (ν w) +
        ((1 - c) * s₁ + c * s₂) • planarToComplex (ν w') := by module
    rw [hcomb,
      show (1 - c) * (1 - s₁) + c * (1 - s₂) = 1 by dsimp [c]; field_simp [hden]; ring,
      show (1 - c) * s₁ + c * s₂ = 0 by dsimp [c]; field_simp [hden]; ring,
      one_smul, zero_smul, add_zero]
  have hw_mem : planarToComplex (ν w) ∈
      affineSpan ℝ ({planarToComplex (ν u₁), planarToComplex (ν v₁)} : Set ℂ) :=
    hw_eq ▸ AffineMap.lineMap_mem c hz₁₁ hz₂₁
  rw [mem_affineSpan_planarToComplex_iff, complexToPlanar_planarToComplex] at hw_mem
  exact hD.notMem_affineSpan h₁ hwu₁ hwv₁ hw_mem

/-- In a general-position straight-line drawing, any two distinct edges cross in at most one
point. -/
theorem unique_crossing_of_edgesCross (hD : G.IsGeneralPositionDrawing ν)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁)) ∩
      openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂)))
    (hz₂ : z₂ ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁)) ∩
      openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂))) :
    z₁ = z₂ :=
  eq_of_mem_affineSpan_edge_inter hD h₁ h₂ hne
    (mem_affineSpan_of_mem_openSegment_complex hz₁.1)
    (mem_affineSpan_of_mem_openSegment_complex hz₁.2)
    (mem_affineSpan_of_mem_openSegment_complex hz₂.1)
    (mem_affineSpan_of_mem_openSegment_complex hz₂.2)

/-- In a drawing with no three pairwise crossing edges, every crossing point lies in the open
segments of a unique unordered pair of distinct edges of `G`. -/
theorem exists_unique_pair_of_mem_crossingPointSet
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    {z : ℂ} (hz : z ∈ crossingPointSet G ν) :
    ∃ e₁ e₂ : Sym2 V,
      e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ e₁ ≠ e₂ ∧
      (∃ u₁ v₁, e₁ = s(u₁, v₁) ∧
        z ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁))) ∧
      (∃ u₂ v₂, e₂ = s(u₂, v₂) ∧
        z ∈ openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂))) ∧
      ∀ e : Sym2 V, e ∈ G.edgeSet →
        (∃ u v, e = s(u, v) ∧
          z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v))) →
        e = e₁ ∨ e = e₂ := by
  rcases hz with ⟨u₁, v₁, u₂, v₂, h₁, h₂, hne, hz₁, hz₂⟩
  refine ⟨s(u₁, v₁), s(u₂, v₂), h₁, h₂, hne, ⟨u₁, v₁, rfl, hz₁⟩, ⟨u₂, v₂, rfl, hz₂⟩, ?_⟩
  rintro e he ⟨u, v, rfl, hze⟩
  by_contra hnot; push Not at hnot
  have huv : G.Adj u v := he
  exact hno3 ⟨s(u₁, v₁), s(u₂, v₂), s(u, v),
    (edgesCross_mk_iff h₁ h₂).mpr ⟨hne, ⟨complexToPlanar z,
      mem_openSegment_planarToComplex_iff.mp hz₁, mem_openSegment_planarToComplex_iff.mp hz₂⟩⟩,
    (edgesCross_mk_iff h₁ huv).mpr ⟨hnot.1.symm, ⟨complexToPlanar z,
      mem_openSegment_planarToComplex_iff.mp hz₁, mem_openSegment_planarToComplex_iff.mp hze⟩⟩,
    (edgesCross_mk_iff h₂ huv).mpr ⟨hnot.2.symm, ⟨complexToPlanar z,
      mem_openSegment_planarToComplex_iff.mp hz₂, mem_openSegment_planarToComplex_iff.mp hze⟩⟩⟩

private lemma vertex_notMem_openSegment_edge (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) (w : V) :
    planarToComplex (ν w) ∉ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v)) := by
  intro hw
  have hab := edge_endpoints_ne hD huv
  have hwu : w ≠ u := fun h ↦ hab (eq_of_left_mem_openSegment_complex (h ▸ hw))
  have hwv : w ≠ v := fun h ↦ hab (eq_of_right_mem_openSegment_complex (h ▸ hw))
  have hmem := mem_affineSpan_of_mem_openSegment_complex hw
  rw [mem_affineSpan_planarToComplex_iff, complexToPlanar_planarToComplex] at hmem
  exact hD.notMem_affineSpan huv hwu hwv hmem

/-- Original embedded vertices are disjoint from edge crossing points in a general-position
straight-line drawing. -/
theorem disjoint_range_crossingPointSet (hD : G.IsGeneralPositionDrawing ν) :
    Disjoint (Set.range (planarToComplex ∘ ν)) (crossingPointSet G ν) := by
  rw [Set.disjoint_left]
  rintro z ⟨w, rfl⟩ ⟨u₁, v₁, _, _, h₁, _, _, hz₁, _⟩
  exact vertex_notMem_openSegment_edge hD h₁ w hz₁

/-- Every edge of `arrangementGraph G ν` lies on a unique parent edge of `G`. -/
theorem arrangementGraph_unique_parentEdge (hD : G.IsGeneralPositionDrawing ν)
    {p q : arrangementVertexSet G ν} (hadj : (arrangementGraph G ν).Adj p q) :
    ∃! e : Sym2 V, ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧
      p.val ∈ edgeSubdivPoints G ν u v ∧ q.val ∈ edgeSubdivPoints G ν u v := by
  rcases hadj with ⟨hne, u, v, huv, hp, hq, _⟩
  refine ⟨s(u, v), ⟨u, v, rfl, huv, hp, hq⟩, ?_⟩
  rintro e ⟨u', v', rfl, huv', hp', hq'⟩
  by_contra hne_e
  exact hne (Subtype.ext (eq_of_mem_affineSpan_edge_inter hD huv' huv hne_e
    (mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u' v' hp'))
    (mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u v hp))
    (mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u' v' hq'))
    (mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u v hq))))

/-- Straight-line planarity (vertex avoidance): no arrangement vertex lies in the open segment
of any edge of `arrangementGraph G ν`. -/
theorem arrangementGraph_vertex_notMem_openSegment (hD : G.IsGeneralPositionDrawing ν) :
    ∀ p q : arrangementVertexSet G ν, (arrangementGraph G ν).Adj p q →
      ∀ r : arrangementVertexSet G ν, r.val ∉ openSegment ℝ p.val q.val := by
  rintro p q ⟨hne, u, v, huv, hp, hq, hconsec⟩ r hr
  have hr_open := openSegment_subset_openSegment_of_mem_segment (edge_endpoints_ne hD huv)
    (edgeSubdivPoints_subset_segment u v hp) (edgeSubdivPoints_subset_segment u v hq)
    (fun h ↦ hne (Subtype.ext h)) hr
  rcases r.property with ⟨w, hw⟩ | hcross
  · rw [← hw] at hr_open; exact vertex_notMem_openSegment_edge hD huv w hr_open
  · exact hconsec r.val (Or.inr ⟨hcross, hr_open⟩) hr

private lemma not_segParam_between_of_notMem_openSegment {a b x y w : ℂ} (hab : a ≠ b)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) (hw : w ∈ segment ℝ a b)
    (hxy : x ≠ y) (hno : w ∉ openSegment ℝ x y) :
    ¬ ((segParam a b x < segParam a b w ∧ segParam a b w < segParam a b y) ∨
      (segParam a b y < segParam a b w ∧ segParam a b w < segParam a b x)) :=
  fun h ↦ hno ((mem_openSegment_iff_segParam_between hab hx hy hw hxy).mpr h)

private lemma crossing_mem_openSegment_of_mem_edgeSubdivPoints (hD : G.IsGeneralPositionDrawing ν)
    {z : ℂ} {u v : V} (hz : z ∈ crossingPointSet G ν) (hsub : z ∈ edgeSubdivPoints G ν u v) :
    z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v)) := by
  rcases hsub with (rfl | rfl) | ⟨_, hopen⟩
  · exact absurd ⟨u, rfl⟩ (Set.disjoint_right.mp (disjoint_range_crossingPointSet hD) hz)
  · exact absurd ⟨v, rfl⟩ (Set.disjoint_right.mp (disjoint_range_crossingPointSet hD) hz)
  · exact hopen

/-- Straight-line planarity (edge disjointness): distinct edges of `arrangementGraph G ν` have
disjoint open straight-line segments. -/
theorem arrangementGraph_disjoint_openSegment (hD : G.IsGeneralPositionDrawing ν) :
    ∀ p q p' q' : arrangementVertexSet G ν,
      (arrangementGraph G ν).Adj p q → (arrangementGraph G ν).Adj p' q' →
      s(p, q) ≠ s(p', q') →
      Disjoint (openSegment ℝ p.val q.val) (openSegment ℝ p'.val q'.val) := by
  intro p q p' q' hpq hpq' hne_e
  rw [Set.disjoint_left]; intro z hz hz'
  rcases hpq with ⟨hne1, u₁, v₁, h₁, hp₁, hq₁, hconsec₁⟩
  rcases hpq' with ⟨hne2, u₂, v₂, h₂, hp₂, hq₂, hconsec₂⟩
  have hab₁ := edge_endpoints_ne hD h₁
  have hz₁ := openSegment_subset_openSegment_of_mem_segment hab₁
    (edgeSubdivPoints_subset_segment u₁ v₁ hp₁) (edgeSubdivPoints_subset_segment u₁ v₁ hq₁)
    (fun h ↦ hne1 (Subtype.ext h)) hz
  have hz₂ := openSegment_subset_openSegment_of_mem_segment (edge_endpoints_ne hD h₂)
    (edgeSubdivPoints_subset_segment u₂ v₂ hp₂) (edgeSubdivPoints_subset_segment u₂ v₂ hq₂)
    (fun h ↦ hne2 (Subtype.ext h)) hz'
  by_cases hsame : s(u₁, v₁) = s(u₂, v₂)
  · rw [edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) hsame.symm] at hp₂ hq₂ hconsec₂
    have hp₁s := edgeSubdivPoints_subset_segment u₁ v₁ hp₁
    have hq₁s := edgeSubdivPoints_subset_segment u₁ v₁ hq₁
    have hp₂s := edgeSubdivPoints_subset_segment u₁ v₁ hp₂
    have hq₂s := edgeSubdivPoints_subset_segment u₁ v₁ hq₂
    have hzs := openSegment_subset_segment ℝ _ _ hz₁
    have hcase := open_interval_eq_of_no_interior_endpoints
      ((mem_openSegment_iff_segParam_between hab₁ hp₁s hq₁s hzs
        (fun h ↦ hne1 (Subtype.ext h))).mp hz)
      ((mem_openSegment_iff_segParam_between hab₁ hp₂s hq₂s hzs
        (fun h ↦ hne2 (Subtype.ext h))).mp hz')
      (not_segParam_between_of_notMem_openSegment hab₁ hp₁s hq₁s hp₂s
        (fun h ↦ hne1 (Subtype.ext h)) (hconsec₁ p'.val hp₂))
      (not_segParam_between_of_notMem_openSegment hab₁ hp₁s hq₁s hq₂s
        (fun h ↦ hne1 (Subtype.ext h)) (hconsec₁ q'.val hq₂))
      (not_segParam_between_of_notMem_openSegment hab₁ hp₂s hq₂s hp₁s
        (fun h ↦ hne2 (Subtype.ext h)) (hconsec₂ p.val hp₁))
      (not_segParam_between_of_notMem_openSegment hab₁ hp₂s hq₂s hq₁s
        (fun h ↦ hne2 (Subtype.ext h)) (hconsec₂ q.val hq₁))
    have hinj := segParam_injOn_segment hab₁
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hne_e (by rw [Subtype.ext (hinj hp₁s hp₂s e1), Subtype.ext (hinj hq₁s hq₂s e2)])
    · exact hne_e (by
        rw [Subtype.ext (hinj hp₁s hq₂s e1), Subtype.ext (hinj hq₁s hp₂s e2), Sym2.eq_swap])
  · exact hconsec₁ z (Or.inr ⟨⟨u₁, v₁, u₂, v₂, h₁, h₂, hsame, hz₁, hz₂⟩, hz₁⟩) hz

/-- In a quasi-planar general-position drawing, the arrangement graph contains no triangle whose
three vertices are all crossing points. -/
theorem not_arrangementGraph_crossing_triangle (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃) :
    ¬ ∃ x₁ x₂ x₃ : arrangementVertexSet G ν,
      x₁.val ∈ crossingPointSet G ν ∧ x₂.val ∈ crossingPointSet G ν ∧
        x₃.val ∈ crossingPointSet G ν ∧
      (arrangementGraph G ν).Adj x₁ x₂ ∧
      (arrangementGraph G ν).Adj x₂ x₃ ∧
      (arrangementGraph G ν).Adj x₃ x₁ := by
  rintro ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h23, h31⟩
  have hnot_collinear : ∀ (u v : V) (huv : G.Adj u v),
      x₁.val ∈ edgeSubdivPoints G ν u v → x₂.val ∈ edgeSubdivPoints G ν u v →
      x₃.val ∈ edgeSubdivPoints G ν u v → False := by
    intro u v huv h1 h2 h3
    have hab := edge_endpoints_ne hD huv
    have h1s := edgeSubdivPoints_subset_segment u v h1
    have h2s := edgeSubdivPoints_subset_segment u v h2
    have h3s := edgeSubdivPoints_subset_segment u v h3
    exact not_three_mutually_outside
      (fun h ↦ h12.1 (Subtype.ext (segParam_injOn_segment hab h1s h2s h)))
      (fun h ↦ h23.1 (Subtype.ext (segParam_injOn_segment hab h2s h3s h)))
      (fun h ↦ h31.1 (Subtype.ext (segParam_injOn_segment hab h3s h1s h)))
      (not_segParam_between_of_notMem_openSegment hab h1s h2s h3s
        (fun h ↦ h12.1 (Subtype.ext h)) (arrangementGraph_vertex_notMem_openSegment hD _ _ h12 x₃))
      (not_segParam_between_of_notMem_openSegment hab h2s h3s h1s
        (fun h ↦ h23.1 (Subtype.ext h)) (arrangementGraph_vertex_notMem_openSegment hD _ _ h23 x₁))
      (not_segParam_between_of_notMem_openSegment hab h3s h1s h2s
        (fun h ↦ h31.1 (Subtype.ext h)) (arrangementGraph_vertex_notMem_openSegment hD _ _ h31 x₂))
  rcases h12 with ⟨_, u₁, v₁, hadj₁, hx1_1, hx2_1, _⟩
  rcases h23 with ⟨_, u₂, v₂, hadj₂, hx2_2, hx3_2, _⟩
  rcases h31 with ⟨_, u₃, v₃, hadj₃, hx3_3, hx1_3, _⟩
  have h12_ne_23 : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦
    hnot_collinear u₁ v₁ hadj₁ hx1_1 hx2_1
      (edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) heq.symm ▸ hx3_2)
  have h23_ne_31 : s(u₂, v₂) ≠ s(u₃, v₃) := fun heq ↦
    hnot_collinear u₂ v₂ hadj₂
      (edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) heq.symm ▸ hx1_3) hx2_2 hx3_2
  have h12_ne_31 : s(u₁, v₁) ≠ s(u₃, v₃) := fun heq ↦
    hnot_collinear u₁ v₁ hadj₁ hx1_1 hx2_1
      (edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) heq.symm ▸ hx3_3)
  exact hno3 ⟨s(u₁, v₁), s(u₂, v₂), s(u₃, v₃),
    (edgesCross_mk_iff hadj₁ hadj₂).mpr ⟨h12_ne_23, ⟨complexToPlanar x₂.val,
      mem_openSegment_planarToComplex_iff.mp
        (crossing_mem_openSegment_of_mem_edgeSubdivPoints hD hx₂ hx2_1),
      mem_openSegment_planarToComplex_iff.mp
        (crossing_mem_openSegment_of_mem_edgeSubdivPoints hD hx₂ hx2_2)⟩⟩,
    (edgesCross_mk_iff hadj₁ hadj₃).mpr ⟨h12_ne_31, ⟨complexToPlanar x₁.val,
      mem_openSegment_planarToComplex_iff.mp
        (crossing_mem_openSegment_of_mem_edgeSubdivPoints hD hx₁ hx1_1),
      mem_openSegment_planarToComplex_iff.mp
        (crossing_mem_openSegment_of_mem_edgeSubdivPoints hD hx₁ hx1_3)⟩⟩,
    (edgesCross_mk_iff hadj₂ hadj₃).mpr ⟨h23_ne_31, ⟨complexToPlanar x₃.val,
      mem_openSegment_planarToComplex_iff.mp
        (crossing_mem_openSegment_of_mem_edgeSubdivPoints hD hx₃ hx3_2),
      mem_openSegment_planarToComplex_iff.mp
        (crossing_mem_openSegment_of_mem_edgeSubdivPoints hD hx₃ hx3_3)⟩⟩⟩

end GeometryAndPlanarity

/-! ### 4. Finiteness, Sorted Subdivision Chains, Counts, and Local Structure -/

section FiniteArrangement

variable {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}

/-- In a general-position straight-line drawing of a finite graph, the set of crossing points is
finite. -/
theorem finite_crossingPointSet (hD : G.IsGeneralPositionDrawing ν) :
    (crossingPointSet G ν).Finite := by
  classical
  let P (p : Sym2 V × Sym2 V) : Prop :=
    ∃ z : ℂ, ∃ u₁ v₁ u₂ v₂ : V,
      p.1 = s(u₁, v₁) ∧ p.2 = s(u₂, v₂) ∧ G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      z ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁)) ∧
      z ∈ openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂))
  let f (p : Sym2 V × Sym2 V) : ℂ := if h : P p then Classical.choose h else 0
  have hsub : crossingPointSet G ν ⊆ Set.range f := by
    rintro z ⟨u₁, v₁, u₂, v₂, h₁, h₂, hne, hz₁, hz₂⟩
    refine ⟨(s(u₁, v₁), s(u₂, v₂)), ?_⟩
    have hex : P (s(u₁, v₁), s(u₂, v₂)) := ⟨z, u₁, v₁, u₂, v₂, rfl, rfl, h₁, h₂, hne, hz₁, hz₂⟩
    simp only [f, hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨a₁, b₁, a₂, b₂, he₁, he₂, _, _, _, hcz₁, hcz₂⟩
    rw [← openSegment_eq_of_sym2_eq_complex he₁] at hcz₁
    rw [← openSegment_eq_of_sym2_eq_complex he₂] at hcz₂
    exact unique_crossing_of_edgesCross hD h₁ h₂ hne ⟨hcz₁, hcz₂⟩ ⟨hz₁, hz₂⟩
  exact (Set.finite_range f).subset hsub

/-- In a general-position straight-line drawing of a finite graph, the arrangement vertex set is
finite. -/
theorem finite_arrangementVertexSet (hD : G.IsGeneralPositionDrawing ν) :
    (arrangementVertexSet G ν).Finite :=
  (Set.finite_range _).union (finite_crossingPointSet hD)

private def edgeOpenCrossings (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (u v : V) : Set ℂ :=
  {z ∈ crossingPointSet G ν | z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v))}

private lemma edgeSubdivPoints_finite (hD : G.IsGeneralPositionDrawing ν) (u v : V) :
    (edgeSubdivPoints G ν u v).Finite :=
  (finite_arrangementVertexSet hD).subset (edgeSubdivPoints_subset_arrangementVertexSet u v)

private lemma ncard_edgeSubdivPoints (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) :
    (edgeSubdivPoints G ν u v).ncard = (edgeOpenCrossings G ν u v).ncard + 2 := by
  have hdisj : Disjoint ({planarToComplex (ν u), planarToComplex (ν v)} : Set ℂ)
      (edgeOpenCrossings G ν u v) := by
    rw [Set.disjoint_left]
    rintro z (rfl | rfl) ⟨hz, _⟩
    · exact Set.disjoint_left.mp (disjoint_range_crossingPointSet hD) ⟨u, rfl⟩ hz
    · exact Set.disjoint_left.mp (disjoint_range_crossingPointSet hD) ⟨v, rfl⟩ hz
  rw [edgeSubdivPoints_def, show {z ∈ crossingPointSet G ν |
      z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v))} =
      edgeOpenCrossings G ν u v from rfl,
    Set.ncard_union_eq hdisj (Set.toFinite _)
      ((finite_crossingPointSet hD).subset (fun _ hz ↦ hz.1)),
    Set.ncard_pair (edge_endpoints_ne hD huv), add_comm]

private noncomputable def subdivParamFinset (hD : G.IsGeneralPositionDrawing ν) (u v : V) :
    Finset ℝ :=
  ((edgeSubdivPoints_finite hD u v).image
    (segParam (planarToComplex (ν u)) (planarToComplex (ν v)))).toFinset

private lemma card_subdivParamFinset (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) :
    (subdivParamFinset hD u v).card = (edgeOpenCrossings G ν u v).ncard + 2 := by
  have him_fin := (edgeSubdivPoints_finite hD u v).image
    (segParam (planarToComplex (ν u)) (planarToComplex (ν v)))
  rw [subdivParamFinset, ← Set.ncard_eq_toFinset_card _ him_fin,
    ((segParam_injOn_segment (edge_endpoints_ne hD huv)).mono
      (edgeSubdivPoints_subset_segment u v)).ncard_image,
    ncard_edgeSubdivPoints hD huv]

private noncomputable def subdivOrderEmb (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) : Fin ((edgeOpenCrossings G ν u v).ncard + 2) ↪o ℝ :=
  (subdivParamFinset hD u v).orderEmbOfFin (card_subdivParamFinset hD huv)

private lemma subdivOrderEmb_mem_subdiv (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) (i : Fin ((edgeOpenCrossings G ν u v).ncard + 2)) :
    (1 - subdivOrderEmb hD huv i) • planarToComplex (ν u) +
      (subdivOrderEmb hD huv i) • planarToComplex (ν v) ∈ edgeSubdivPoints G ν u v := by
  have hmem : subdivOrderEmb hD huv i ∈ subdivParamFinset hD u v := Finset.orderEmbOfFin_mem _ _ _
  rw [subdivParamFinset, Set.Finite.mem_toFinset] at hmem
  rcases hmem with ⟨z, hz, htz⟩
  rwa [← htz, lineMap_segParam_of_mem_segment (edge_endpoints_ne hD huv)
    (edgeSubdivPoints_subset_segment u v hz)]

private noncomputable def subdivPt (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) (i : Fin ((edgeOpenCrossings G ν u v).ncard + 2)) :
    arrangementVertexSet G ν :=
  ⟨(1 - subdivOrderEmb hD huv i) • planarToComplex (ν u) +
    (subdivOrderEmb hD huv i) • planarToComplex (ν v),
    edgeSubdivPoints_subset_arrangementVertexSet u v (subdivOrderEmb_mem_subdiv hD huv i)⟩

private lemma subdivPt_mem_segment (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) (i : Fin ((edgeOpenCrossings G ν u v).ncard + 2)) :
    (subdivPt hD huv i).val ∈ segment ℝ (planarToComplex (ν u)) (planarToComplex (ν v)) :=
  edgeSubdivPoints_subset_segment u v (subdivOrderEmb_mem_subdiv hD huv i)

private lemma segParam_subdivPt (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) (i : Fin ((edgeOpenCrossings G ν u v).ncard + 2)) :
    segParam (planarToComplex (ν u)) (planarToComplex (ν v)) (subdivPt hD huv i).val =
      subdivOrderEmb hD huv i :=
  segParam_lineMap (edge_endpoints_ne hD huv) _

private lemma subdivPt_injective (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) : Function.Injective (subdivPt hD huv) := fun i j hij ↦
  (subdivOrderEmb hD huv).injective
    (by rw [← segParam_subdivPt hD huv i, ← segParam_subdivPt hD huv j, hij])

private lemma exists_subdivPt_of_mem (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) {z : ℂ} (hz : z ∈ edgeSubdivPoints G ν u v) :
    ∃ i : Fin ((edgeOpenCrossings G ν u v).ncard + 2), (subdivPt hD huv i).val = z := by
  have hmem : segParam (planarToComplex (ν u)) (planarToComplex (ν v)) z ∈
      Set.range (subdivOrderEmb hD huv) := by
    rw [subdivOrderEmb, Finset.range_orderEmbOfFin, Finset.mem_coe, subdivParamFinset,
      Set.Finite.mem_toFinset]; exact ⟨z, hz, rfl⟩
  rcases hmem with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  change (1 - subdivOrderEmb hD huv i) • planarToComplex (ν u) +
    (subdivOrderEmb hD huv i) • planarToComplex (ν v) = z
  rw [hi]; exact lineMap_segParam_of_mem_segment (edge_endpoints_ne hD huv)
    (edgeSubdivPoints_subset_segment u v hz)

private lemma subdivPt_zero (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) :
    subdivPt hD huv ⟨0, Nat.succ_pos _⟩ =
      ⟨planarToComplex (ν u), planarToComplex_mem_arrangementVertexSet G ν u⟩ := by
  have hab := edge_endpoints_ne hD huv
  obtain ⟨i, hi⟩ := exists_subdivPt_of_mem hD huv (Or.inl (Or.inl rfl))
  have hphi_i : subdivOrderEmb hD huv i = 0 := by
    rw [← segParam_subdivPt hD huv i, hi, segParam_left hab]
  have hphi_0_ge : 0 ≤ subdivOrderEmb hD huv ⟨0, Nat.succ_pos _⟩ := by
    have h := segParam_mem_Icc_of_mem_segment hab (subdivPt_mem_segment hD huv ⟨0, Nat.succ_pos _⟩)
    rw [segParam_subdivPt] at h; exact h.1
  have hphi_0_le : subdivOrderEmb hD huv ⟨0, Nat.succ_pos _⟩ ≤ subdivOrderEmb hD huv i :=
    (subdivOrderEmb hD huv).monotone (Fin.le_def.mpr (Nat.zero_le _))
  have hi0 : i = ⟨0, Nat.succ_pos _⟩ := (subdivOrderEmb hD huv).injective (by linarith)
  exact Subtype.ext (by rw [← hi0]; exact hi)

private lemma subdivPt_last (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v) :
    subdivPt hD huv ⟨(edgeOpenCrossings G ν u v).ncard + 1, by omega⟩ =
      ⟨planarToComplex (ν v), planarToComplex_mem_arrangementVertexSet G ν v⟩ := by
  have hab := edge_endpoints_ne hD huv
  obtain ⟨i, hi⟩ := exists_subdivPt_of_mem hD huv (Or.inl (Or.inr rfl))
  have hphi_i : subdivOrderEmb hD huv i = 1 := by
    rw [← segParam_subdivPt hD huv i, hi, segParam_right hab]
  let last : Fin ((edgeOpenCrossings G ν u v).ncard + 2) :=
    ⟨(edgeOpenCrossings G ν u v).ncard + 1, by omega⟩
  have hphi_last_le : subdivOrderEmb hD huv last ≤ 1 := by
    have h := segParam_mem_Icc_of_mem_segment hab (subdivPt_mem_segment hD huv last)
    rw [segParam_subdivPt] at h; exact h.2
  have hphi_last_ge : subdivOrderEmb hD huv i ≤ subdivOrderEmb hD huv last :=
    (subdivOrderEmb hD huv).monotone (Fin.le_def.mpr (by dsimp [last]; omega))
  have hilast : i = last := (subdivOrderEmb hD huv).injective (by linarith)
  exact Subtype.ext (by change (subdivPt hD huv last).val = _; rw [← hilast]; exact hi)

private lemma arrangementGraph_adj_subdivPt_iff (hD : G.IsGeneralPositionDrawing ν)
    {u v : V} (huv : G.Adj u v)
    (i j : Fin ((edgeOpenCrossings G ν u v).ncard + 2)) :
    (arrangementGraph G ν).Adj (subdivPt hD huv i) (subdivPt hD huv j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  have hab := edge_endpoints_ne hD huv
  constructor
  · rintro ⟨hne, u', v', huv', hp', hq', hconsec'⟩
    have hne_ij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    have hparent : s(u', v') = s(u, v) :=
      (arrangementGraph_unique_parentEdge hD ⟨hne, u', v', huv', hp', hq', hconsec'⟩).unique
        ⟨u', v', rfl, huv', hp', hq'⟩
        ⟨u, v, rfl, huv, subdivOrderEmb_mem_subdiv hD huv i, subdivOrderEmb_mem_subdiv hD huv j⟩
    rw [edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) hparent] at hconsec'
    by_contra hnot; push Not at hnot
    have hmid : ∀ {a b : Fin ((edgeOpenCrossings G ν u v).ncard + 2)}
        (hlt : a.val + 1 < b.val), (subdivPt hD huv ⟨a.val + 1, by omega⟩).val ∈
          openSegment ℝ (subdivPt hD huv a).val (subdivPt hD huv b).val := by
      intro a b hlt
      let m : Fin ((edgeOpenCrossings G ν u v).ncard + 2) := ⟨a.val + 1, by omega⟩
      have hab_ne : subdivPt hD huv a ≠ subdivPt hD huv b :=
        fun h ↦ by have := congrArg Fin.val (subdivPt_injective hD huv h); omega
      rw [mem_openSegment_iff_segParam_between hab (subdivPt_mem_segment hD huv a)
        (subdivPt_mem_segment hD huv b) (subdivPt_mem_segment hD huv m)
        (fun h ↦ hab_ne (Subtype.ext h))]
      left; simp only [segParam_subdivPt]
      exact ⟨(subdivOrderEmb hD huv).strictMono (Fin.lt_def.mpr (by dsimp [m]; omega)),
        (subdivOrderEmb hD huv).strictMono (Fin.lt_def.mpr (by dsimp [m]; omega))⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
    · exact hconsec' _ (subdivOrderEmb_mem_subdiv hD huv ⟨i.val + 1, by omega⟩) (hmid (by omega))
    · exact hconsec' _ (subdivOrderEmb_mem_subdiv hD huv ⟨j.val + 1, by omega⟩)
        (openSegment_symm ℝ (subdivPt hD huv j).val (subdivPt hD huv i).val ▸ hmid (by omega))
  · intro hconsec
    have hne : subdivPt hD huv i ≠ subdivPt hD huv j :=
      fun h ↦ by have := congrArg Fin.val (subdivPt_injective hD huv h); omega
    refine ⟨hne, u, v, huv, subdivOrderEmb_mem_subdiv hD huv i,
      subdivOrderEmb_mem_subdiv hD huv j, fun r hr hopen ↦ ?_⟩
    obtain ⟨m, rfl⟩ := exists_subdivPt_of_mem hD huv hr
    rw [mem_openSegment_iff_segParam_between hab (subdivPt_mem_segment hD huv i)
      (subdivPt_mem_segment hD huv j) (subdivPt_mem_segment hD huv m)
      (fun h ↦ hne (Subtype.ext h))] at hopen
    simp only [segParam_subdivPt] at hopen
    rcases hopen with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hm1 : i.val < m.val := (subdivOrderEmb hD huv).lt_iff_lt.mp h1
      have hm2 : m.val < j.val := (subdivOrderEmb hD huv).lt_iff_lt.mp h2; omega
    · have hm1 : j.val < m.val := (subdivOrderEmb hD huv).lt_iff_lt.mp h1
      have hm2 : m.val < i.val := (subdivOrderEmb hD huv).lt_iff_lt.mp h2; omega

/-- Exact edge count of the arrangement graph: `|E(arrangementGraph)| = |E(G)| + 2|X|`. -/
theorem ncard_edgeSet_arrangementGraph (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃) :
    (arrangementGraph G ν).edgeSet.ncard = G.edgeSet.ncard + 2 * (crossingPointSet G ν).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (arrangementVertexSet G ν) := (finite_arrangementVertexSet hD).fintype
  let E : Finset (Sym2 V) := G.edgeSet.toFinset
  let AE : Finset (Sym2 (arrangementVertexSet G ν)) := (arrangementGraph G ν).edgeSet.toFinset
  let X : Finset ℂ := (finite_crossingPointSet hD).toFinset
  let onEdge (a : Sym2 (arrangementVertexSet G ν)) (e : Sym2 V) : Prop :=
    ∃ p q : arrangementVertexSet G ν, ∃ u v : V, a = s(p, q) ∧ e = s(u, v) ∧ G.Adj u v ∧
      p.val ∈ edgeSubdivPoints G ν u v ∧ q.val ∈ edgeSubdivPoints G ν u v
  let crossOn (z : ℂ) (e : Sym2 V) : Prop :=
    ∃ u v : V, e = s(u, v) ∧ z ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v))
  have hstep1 : AE.card = ∑ e ∈ E, (AE.filter (fun a ↦ onEdge a e)).card := by
    calc AE.card = ∑ a ∈ AE, 1 := by simp
      _ = ∑ a ∈ AE, ∑ e ∈ E, if onEdge a e then 1 else 0 := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha_mem : a ∈ (arrangementGraph G ν).edgeSet := Set.mem_toFinset.mp ha
          induction a using Sym2.ind with
          | _ p q =>
            obtain ⟨e₀, ⟨u₀, v₀, he₀, huv₀, hp₀, hq₀⟩, huniq⟩ :=
              arrangementGraph_unique_parentEdge hD ha_mem
            rw [Finset.sum_eq_single e₀]
            · exact (ite_eq_left_iff.mpr fun hn ↦
                absurd ⟨p, q, u₀, v₀, rfl, he₀, huv₀, hp₀, hq₀⟩ hn).symm
            · intro e _ hne
              refine ite_eq_right_iff.mpr fun ⟨p', q', u', v', hpq', he', huv', hp', hq'⟩ ↦
                absurd ?_ hne
              rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huniq e ⟨u', v', he', huv', hp', hq'⟩
              · exact huniq e ⟨u', v', he', huv', hq', hp'⟩
            · exact fun hnot ↦ absurd (Set.mem_toFinset.mpr (he₀ ▸ huv₀)) hnot
      _ = ∑ e ∈ E, ∑ a ∈ AE, if onEdge a e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, (AE.filter (fun a ↦ onEdge a e)).card :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
  have hstep2 : ∀ e ∈ E,
      (AE.filter (fun a ↦ onEdge a e)).card = (X.filter (fun z ↦ crossOn z e)).card + 1 := by
    intro e he
    have he_mem : e ∈ G.edgeSet := Set.mem_toFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he_mem
      have hk_eq : (X.filter (fun z ↦ crossOn z s(u, v))).card =
          (edgeOpenCrossings G ν u v).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext z
        simp only [Finset.mem_coe, Finset.mem_filter, X, Set.Finite.mem_toFinset,
          edgeOpenCrossings, Set.mem_ofPred_eq, crossOn]
        exact ⟨fun ⟨hz, a, b, hab, hopen⟩ ↦ ⟨hz, openSegment_eq_of_sym2_eq_complex hab ▸ hopen⟩,
          fun ⟨hz, hopen⟩ ↦ ⟨hz, u, v, rfl, hopen⟩⟩
      rw [hk_eq]
      let f : Fin ((edgeOpenCrossings G ν u v).ncard + 1) → Sym2 (arrangementVertexSet G ν) :=
        fun i ↦ s(subdivPt hD huv ⟨i.val, by omega⟩, subdivPt hD huv ⟨i.val + 1, by omega⟩)
      have hf_eq : AE.filter (fun a ↦ onEdge a s(u, v)) = Finset.univ.image f := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          AE, Set.mem_toFinset]
        constructor
        · rintro ⟨ha_edge, p, q, u', v', rfl, he', huv', hp', hq'⟩
          rw [edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) he'.symm] at hp' hq'
          obtain ⟨i, hi⟩ := exists_subdivPt_of_mem hD huv hp'
          obtain ⟨j, hj⟩ := exists_subdivPt_of_mem hD huv hq'
          have hp_eq : subdivPt hD huv i = p := Subtype.ext hi
          have hq_eq : subdivPt hD huv j = q := Subtype.ext hj
          have hadj : (arrangementGraph G ν).Adj (subdivPt hD huv i) (subdivPt hD huv j) := by
            rw [hp_eq, hq_eq]; exact ha_edge
          rcases (arrangementGraph_adj_subdivPt_iff hD huv i j).mp hadj with hij | hji
          · exact ⟨⟨i.val, by omega⟩, by
              dsimp only [f]; rw [show (⟨i.val + 1, by omega⟩ : Fin _) = j from Fin.ext hij,
                hp_eq, hq_eq]⟩
          · exact ⟨⟨j.val, by omega⟩, by
              dsimp only [f]; rw [show (⟨j.val + 1, by omega⟩ : Fin _) = i from Fin.ext hji,
                hp_eq, hq_eq, Sym2.eq_swap]⟩
        · rintro ⟨i, rfl⟩
          exact ⟨(arrangementGraph_adj_subdivPt_iff hD huv _ _).mpr (Or.inl rfl),
            subdivPt hD huv ⟨i.val, by omega⟩, subdivPt hD huv ⟨i.val + 1, by omega⟩, u, v,
            rfl, rfl, huv, subdivOrderEmb_mem_subdiv hD huv _, subdivOrderEmb_mem_subdiv hD huv _⟩
      have hf_inj : Function.Injective f := by
        intro i j hij; dsimp only [f] at hij
        rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by simpa using congrArg Fin.val (subdivPt_injective hD huv h1))
        · have h1' := congrArg Fin.val (subdivPt_injective hD huv h1)
          have h2' := congrArg Fin.val (subdivPt_injective hD huv h2); simp at h1' h2'; omega
      rw [hf_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hstep3 : ∑ e ∈ E, (X.filter (fun z ↦ crossOn z e)).card = 2 * X.card := by
    calc ∑ e ∈ E, (X.filter (fun z ↦ crossOn z e)).card
        = ∑ e ∈ E, ∑ z ∈ X, if crossOn z e then 1 else 0 :=
          Finset.sum_congr rfl fun e _ ↦ Finset.card_filter _ _
      _ = ∑ z ∈ X, ∑ e ∈ E, if crossOn z e then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ X, 2 := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          obtain ⟨e₁, e₂, he₁, he₂, hne, h1, h2, huniq⟩ :=
            exists_unique_pair_of_mem_crossingPointSet hno3 ((Set.Finite.mem_toFinset _).mp hz)
          have hfilt : E.filter (fun e ↦ crossOn z e) = {e₁, e₂} := by
            ext e
            simp only [Finset.mem_filter, E, Set.mem_toFinset, Finset.mem_insert,
              Finset.mem_singleton]
            refine ⟨fun ⟨he, hc⟩ ↦ huniq e he hc, ?_⟩
            rintro (rfl | rfl) <;> [exact ⟨he₁, h1⟩; exact ⟨he₂, h2⟩]
          rw [← Finset.card_filter, hfilt, Finset.card_pair hne]
      _ = 2 * X.card := by simp [mul_comm]
  rw [Set.ncard_eq_toFinset_card' (arrangementGraph G ν).edgeSet,
    Set.ncard_eq_toFinset_card' G.edgeSet,
      Set.ncard_eq_toFinset_card _ (finite_crossingPointSet hD)]
  change AE.card = E.card + 2 * X.card
  rw [hstep1, Finset.sum_congr rfl hstep2, Finset.sum_add_distrib, hstep3,
    Finset.sum_const, smul_eq_mul, mul_one, add_comm]

/-- Original vertices preserve their neighbor-set cardinality in the arrangement graph. -/
theorem arrangementGraph_ncard_neighborSet_original (hD : G.IsGeneralPositionDrawing ν) (v : V) :
    {q : arrangementVertexSet G ν |
      (arrangementGraph G ν).Adj
        ⟨planarToComplex (ν v), planarToComplex_mem_arrangementVertexSet G ν v⟩ q}.ncard =
      {w : V | G.Adj v w}.ncard := by
  classical
  let p₀ : arrangementVertexSet G ν :=
    ⟨planarToComplex (ν v), planarToComplex_mem_arrangementVertexSet G ν v⟩
  let nextPt (w : V) : arrangementVertexSet G ν :=
    if h : G.Adj v w then subdivPt hD h ⟨1, by omega⟩ else p₀
  have hbij : Set.BijOn nextPt {w : V | G.Adj v w}
      {q : arrangementVertexSet G ν | (arrangementGraph G ν).Adj p₀ q} := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw' : G.Adj v w := hw
      change (arrangementGraph G ν).Adj p₀ (nextPt w)
      simp only [nextPt, hw', ↓reduceDIte, p₀]
      rw [← subdivPt_zero hD hw']
      exact (arrangementGraph_adj_subdivPt_iff hD hw' ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩).mpr
        (Or.inl rfl)
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : G.Adj v w₁ := hw₁; have h2 : G.Adj v w₂ := hw₂
      simp only [nextPt, h1, h2, ↓reduceDIte] at heq
      have hadj1 : (arrangementGraph G ν).Adj p₀ (subdivPt hD h1 ⟨1, by omega⟩) := by
        dsimp only [p₀]; rw [← subdivPt_zero hD h1]
        exact (arrangementGraph_adj_subdivPt_iff hD h1 ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩).mpr
          (Or.inl rfl)
      have hs : s(v, w₁) = s(v, w₂) := (arrangementGraph_unique_parentEdge hD hadj1).unique
        ⟨v, w₁, rfl, h1, Or.inl (Or.inl rfl), subdivOrderEmb_mem_subdiv hD h1 _⟩
        ⟨v, w₂, rfl, h2, Or.inl (Or.inl rfl), heq ▸ subdivOrderEmb_mem_subdiv hD h2 _⟩
      rcases Sym2.eq_iff.mp hs with ⟨_, hw⟩ | ⟨hvw, _⟩
      · exact hw
      · exact absurd hvw (G.ne_of_adj h2)
    · rintro q ⟨hne, u, w, huw, hp₀, hq_sub, hconsec⟩
      have hex : ∃ w' : V, G.Adj v w' ∧ q.val ∈ edgeSubdivPoints G ν v w' := by
        rcases hp₀ with (h | h) | ⟨hcross, _⟩
        · obtain rfl := hD.injective_vertex (planarToComplex_injective h); exact ⟨w, huw, hq_sub⟩
        · obtain rfl := hD.injective_vertex (planarToComplex_injective h)
          exact ⟨u, huw.symm, edgeSubdivPoints_symm G ν u v ▸ hq_sub⟩
        · exact absurd ⟨v, rfl⟩ (Set.disjoint_right.mp (disjoint_range_crossingPointSet hD) hcross)
      rcases hex with ⟨w', hvw', hq_sub'⟩
      refine ⟨w', hvw', ?_⟩
      simp only [nextPt, hvw', ↓reduceDIte]
      obtain ⟨j, hj⟩ := exists_subdivPt_of_mem hD hvw' hq_sub'
      have hq_eq : subdivPt hD hvw' j = q := Subtype.ext hj
      have hadj' : (arrangementGraph G ν).Adj (subdivPt hD hvw' ⟨0, Nat.succ_pos _⟩)
          (subdivPt hD hvw' j) := by
        rw [subdivPt_zero hD hvw', hq_eq]; exact ⟨hne, u, w, huw, hp₀, hq_sub, hconsec⟩
      rcases (arrangementGraph_adj_subdivPt_iff hD hvw' ⟨0, Nat.succ_pos _⟩ j).mp hadj' with
        hj1 | hj0
      · rw [show (⟨1, by omega⟩ : Fin _) = j from Fin.ext hj1, hq_eq]
      · simp at hj0
  rw [← hbij.injOn.ncard_image, hbij.image_eq]

/-- In a quasi-planar general-position drawing of a finite graph, every crossing vertex `x` has
degree 4 in `arrangementGraph G ν`, with two opposite collinear neighbors on each of the two
crossing parent edges, forming a non-collinear crossing at `x`. -/
theorem arrangementGraph_crossing_neighbors (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    (x : arrangementVertexSet G ν) (hx : x.val ∈ crossingPointSet G ν) :
    ∃ a₁ b₁ a₂ b₂ : arrangementVertexSet G ν,
      a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂ ∧
      (∀ q, (arrangementGraph G ν).Adj x q ↔ q = a₁ ∨ q = b₁ ∨ q = a₂ ∨ q = b₂) ∧
      x.val ∈ openSegment ℝ a₁.val b₁.val ∧ x.val ∈ openSegment ℝ a₂.val b₂.val ∧
      ((b₁.val - a₁.val) * starRingEnd ℂ (a₂.val - a₁.val)).im ≠ 0 ∧
      ∃ u₁ v₁ u₂ v₂ : V,
        G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
        a₁.val ∈ edgeSubdivPoints G ν u₁ v₁ ∧ b₁.val ∈ edgeSubdivPoints G ν u₁ v₁ ∧
        x.val ∈ openSegment ℝ (planarToComplex (ν u₁)) (planarToComplex (ν v₁)) ∧
        a₂.val ∈ edgeSubdivPoints G ν u₂ v₂ ∧ b₂.val ∈ edgeSubdivPoints G ν u₂ v₂ ∧
        x.val ∈ openSegment ℝ (planarToComplex (ν u₂)) (planarToComplex (ν v₂)) := by
  obtain ⟨e₁, e₂, he₁, he₂, hne_e, ⟨u₁, v₁, rfl, hx_o1⟩, ⟨u₂, v₂, rfl, hx_o2⟩, huniq⟩ :=
    exists_unique_pair_of_mem_crossingPointSet hno3 hx
  have h₁ : G.Adj u₁ v₁ := he₁; have h₂ : G.Adj u₂ v₂ := he₂
  have hchain : ∀ {u v : V} (huv : G.Adj u v),
      x.val ∈ openSegment ℝ (planarToComplex (ν u)) (planarToComplex (ν v)) →
      ∃ a b : arrangementVertexSet G ν,
        a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a.val ∈ edgeSubdivPoints G ν u v ∧
          b.val ∈ edgeSubdivPoints G ν u v ∧
        x.val ∈ openSegment ℝ a.val b.val ∧
        (arrangementGraph G ν).Adj x a ∧ (arrangementGraph G ν).Adj x b ∧
        ∀ q, (arrangementGraph G ν).Adj x q → q.val ∈ edgeSubdivPoints G ν u v → q = a ∨ q = b := by
    intro u v huv hx_o
    obtain ⟨i, hi⟩ := exists_subdivPt_of_mem hD huv (Or.inr ⟨hx, hx_o⟩)
    have hx_eq : subdivPt hD huv i = x := Subtype.ext hi
    have hi0 : i.val ≠ 0 := fun h ↦ Set.disjoint_left.mp (disjoint_range_crossingPointSet hD)
      ⟨u, by rw [← hi, show i = ⟨0, Nat.succ_pos _⟩ from Fin.ext h]; exact
        (congrArg Subtype.val (subdivPt_zero hD huv)).symm⟩ hx
    have hilast : i.val ≠ (edgeOpenCrossings G ν u v).ncard + 1 := fun h ↦
      Set.disjoint_left.mp (disjoint_range_crossingPointSet hD)
        ⟨v, by rw [← hi, show i = ⟨(edgeOpenCrossings G ν u v).ncard + 1, by omega⟩ from Fin.ext h]
               exact (congrArg Subtype.val (subdivPt_last hD huv)).symm⟩ hx
    let j_lo : Fin ((edgeOpenCrossings G ν u v).ncard + 2) := ⟨i.val - 1, by omega⟩
    let j_hi : Fin ((edgeOpenCrossings G ν u v).ncard + 2) := ⟨i.val + 1, by omega⟩
    have hpt_ne : ∀ {r s : Fin ((edgeOpenCrossings G ν u v).ncard + 2)},
        r.val ≠ s.val → subdivPt hD huv r ≠ subdivPt hD huv s :=
      fun hrs h ↦ hrs (congrArg Fin.val (subdivPt_injective hD huv h))
    have hne_ab : subdivPt hD huv j_lo ≠ subdivPt hD huv j_hi :=
      hpt_ne (by dsimp [j_lo, j_hi]; omega)
    refine ⟨subdivPt hD huv j_lo, subdivPt hD huv j_hi, hne_ab,
      hx_eq ▸ hpt_ne (by dsimp [j_lo]; omega), hx_eq ▸ hpt_ne (by dsimp [j_hi]; omega),
      subdivOrderEmb_mem_subdiv hD huv j_lo, subdivOrderEmb_mem_subdiv hD huv j_hi, ?_,
      hx_eq ▸ (arrangementGraph_adj_subdivPt_iff hD huv i j_lo).mpr
        (Or.inr (by dsimp [j_lo]; omega)),
      hx_eq ▸ (arrangementGraph_adj_subdivPt_iff hD huv i j_hi).mpr (Or.inl rfl), ?_⟩
    · rw [← hx_eq, mem_openSegment_iff_segParam_between (edge_endpoints_ne hD huv)
        (subdivPt_mem_segment hD huv j_lo) (subdivPt_mem_segment hD huv j_hi)
        (subdivPt_mem_segment hD huv i) (fun h ↦ hne_ab (Subtype.ext h))]
      left; simp only [segParam_subdivPt]
      exact ⟨(subdivOrderEmb hD huv).strictMono (Fin.lt_def.mpr (by dsimp [j_lo]; omega)),
        (subdivOrderEmb hD huv).strictMono (Fin.lt_def.mpr (by dsimp [j_hi]; omega))⟩
    · intro q hadj hq_sub
      obtain ⟨j, hj⟩ := exists_subdivPt_of_mem hD huv hq_sub
      have hq_eq : subdivPt hD huv j = q := Subtype.ext hj
      rcases (arrangementGraph_adj_subdivPt_iff hD huv i j).mp
        (hx_eq.symm ▸ hq_eq.symm ▸ hadj) with h | h
      · exact Or.inr (hq_eq ▸ congrArg (subdivPt hD huv) (Fin.ext h.symm))
      · exact Or.inl (hq_eq ▸ congrArg (subdivPt hD huv) (Fin.ext (by dsimp [j_lo]; omega)))
  obtain ⟨a₁, b₁, ha₁b₁, ha₁x, hb₁x, ha₁_sub, hb₁_sub, hx_seg1, hadj_a₁, hadj_b₁, hon1⟩ :=
    hchain h₁ hx_o1
  obtain ⟨a₂, b₂, ha₂b₂, ha₂x, hb₂x, ha₂_sub, hb₂_sub, hx_seg2, hadj_a₂, hadj_b₂, hon2⟩ :=
    hchain h₂ hx_o2
  have hcross_disj : ∀ (p q : arrangementVertexSet G ν),
      p ≠ x → p.val ∈ edgeSubdivPoints G ν u₁ v₁ → q.val ∈ edgeSubdivPoints G ν u₂ v₂ → p ≠ q :=
    fun p q hpx hp hq heq ↦ hpx (Subtype.ext (eq_of_mem_affineSpan_edge_inter hD h₁ h₂ hne_e
      (mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u₁ v₁ hp))
      (mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u₂ v₂ (heq ▸ hq)))
      (mem_affineSpan_of_mem_openSegment_complex hx_o1)
      (mem_affineSpan_of_mem_openSegment_complex hx_o2)))
  have hnoncol : ((b₁.val - a₁.val) * starRingEnd ℂ (a₂.val - a₁.val)).im ≠ 0 := by
    intro him
    have ha₂_aff1 := mem_affineSpan_of_im_mul_conj_eq_zero (fun h ↦ ha₁b₁ (Subtype.ext h)) him
    have hle : affineSpan ℝ ({a₁.val, b₁.val} : Set ℂ) ≤
        affineSpan ℝ ({planarToComplex (ν u₁), planarToComplex (ν v₁)} : Set ℂ) := by
      rw [affineSpan_le]; rintro z (rfl | rfl)
      · exact mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u₁ v₁ ha₁_sub)
      · exact mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u₁ v₁ hb₁_sub)
    exact ha₂x (Subtype.ext (eq_of_mem_affineSpan_edge_inter hD h₁ h₂ hne_e (hle ha₂_aff1)
      (mem_affineSpan_of_mem_segment_complex (edgeSubdivPoints_subset_segment u₂ v₂ ha₂_sub))
      (mem_affineSpan_of_mem_openSegment_complex hx_o1)
      (mem_affineSpan_of_mem_openSegment_complex hx_o2)))
  refine ⟨a₁, b₁, a₂, b₂, ha₁b₁,
    hcross_disj a₁ a₂ ha₁x ha₁_sub ha₂_sub, hcross_disj a₁ b₂ ha₁x ha₁_sub hb₂_sub,
    hcross_disj b₁ a₂ hb₁x hb₁_sub ha₂_sub, hcross_disj b₁ b₂ hb₁x hb₁_sub hb₂_sub, ha₂b₂,
    ?_, hx_seg1, hx_seg2, hnoncol, u₁, v₁, u₂, v₂, h₁, h₂, hne_e,
    ha₁_sub, hb₁_sub, hx_o1, ha₂_sub, hb₂_sub, hx_o2⟩
  refine fun q ↦ ⟨fun hadj ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> assumption⟩
  rcases hadj with ⟨hne_xq, u, v, huv, hx_sub, hq_sub, hconsec⟩
  rcases huniq s(u, v) huv
      ⟨u, v, rfl, crossing_mem_openSegment_of_mem_edgeSubdivPoints hD hx hx_sub⟩ with heq1 | heq2
  · rcases hon1 q ⟨hne_xq, u, v, huv, hx_sub, hq_sub, hconsec⟩
      (edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) heq1 ▸ hq_sub) with rfl | rfl <;> tauto
  · rcases hon2 q ⟨hne_xq, u, v, huv, hx_sub, hq_sub, hconsec⟩
      (edgeSubdivPoints_eq_of_sym2_eq (G := G) (ν := ν) heq2 ▸ hq_sub) with rfl | rfl <;> tauto

/-- Every crossing vertex has exactly 4 neighbors in `arrangementGraph G ν`. -/
theorem arrangementGraph_ncard_neighborSet_crossing (hD : G.IsGeneralPositionDrawing ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃)
    (x : arrangementVertexSet G ν) (hx : x.val ∈ crossingPointSet G ν) :
    {q : arrangementVertexSet G ν | (arrangementGraph G ν).Adj x q}.ncard = 4 := by
  obtain ⟨a₁, b₁, a₂, b₂, h12, h13, h14, h23, h24, h34, hiff, _⟩ :=
    arrangementGraph_crossing_neighbors hD hno3 x hx
  have hset : {q : arrangementVertexSet G ν | (arrangementGraph G ν).Adj x q} =
      ({a₁, b₁, a₂, b₂} : Set (arrangementVertexSet G ν)) := by
    ext q; simp only [Set.mem_ofPred_eq, hiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hset, Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]), Set.ncard_pair h34]

end FiniteArrangement

section FintypeArrangement

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {ν : V → EuclideanSpace ℝ (Fin 2)}

/-- Exact vertex count of the arrangement: `|V| + |X|`. -/
theorem ncard_arrangementVertexSet (hD : G.IsGeneralPositionDrawing ν) :
    (arrangementVertexSet G ν).ncard = Fintype.card V + (crossingPointSet G ν).ncard := by
  rw [arrangementVertexSet_def,
    Set.ncard_union_eq (disjoint_range_crossingPointSet hD) (Set.finite_range _)
      (finite_crossingPointSet hD),
    Set.ncard_range_of_injective (planarToComplex_injective.comp hD.injective_vertex),
    Nat.card_eq_fintype_card]

/-- Original vertices preserve their graph degree in `arrangementGraph G ν`. -/
theorem arrangementGraph_degree_original (hD : G.IsGeneralPositionDrawing ν)
    [Fintype (arrangementVertexSet G ν)] [DecidableRel (arrangementGraph G ν).Adj]
    [DecidableRel G.Adj] (v : V) :
    (arrangementGraph G ν).degree
        ⟨planarToComplex (ν v), planarToComplex_mem_arrangementVertexSet G ν v⟩ =
      G.degree v := by
  rw [SimpleGraph.degree, SimpleGraph.degree, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  convert arrangementGraph_ncard_neighborSet_original hD v using 2 <;> (ext; simp)

end FintypeArrangement

end SimpleGraph
