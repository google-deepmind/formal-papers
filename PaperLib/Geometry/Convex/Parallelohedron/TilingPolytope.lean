/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Parallelohedron.Belts

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.Measure

/-!
# Translational Tiling Data, Polytopality, and Asymptotic Tile Counts

This module sets up the geometric tiling infrastructure for the necessity direction of the
Venkov--McMullen characterization of parallelohedra (McMullen 1980, Theorem 1) for an arbitrary
countable translational tiling of a finite-dimensional real inner product space, without any
lattice or face-to-face assumption:

1. **Packing local finiteness and closed unions**: any countable family of interior-disjoint
   translates of a compact body with nonempty interior is locally finite
   (`finite_inter_bounded_of_disjoint_interior`), has closed union
   (`isClosed_biUnion_vadd_of_disjoint_interior`), and satisfies a polynomial-ball cardinality
   bound (`ncard_tileBall_mul_addHaar_le`).
2. **Translational tiling data (`IsTranslationalTilingData`)**: upgrades an almost-everywhere
   additive Haar tiling (`μ ((t₁ +ᵥ P) ∩ (t₂ +ᵥ P)) = 0` and `μ (univ \ ⋃ t ∈ T, t +ᵥ P) = 0`)
   to pairwise disjoint interiors and exact covering of `Set.univ`
   (`isTranslationalTilingData_of_addHaar`), with translation equivariance in both the tile and
   the shift set.
3. **Polytopality (`IsTranslationalTilingData.isPolytope`)**: separating `interior P` from
   `interior (t +ᵥ P)` by Hahn--Banach hyperplanes across a finite local neighborhood shows `P`
   is a compact convex polyhedron and hence a convex polytope by Minkowski--Weyl.
4. **Asymptotic ball tile-count ratio (`IsTranslationalTilingData.tendsto_tileBall_ncard_div`)**:
   the ratio `(tileBall T (R + C)).ncard / (tileBall T R).ncard` tends to `1` as `R → ∞` for
   every shift `C ≥ 0`.

## Main declarations

- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData`
- `PaperLib.Geometry.Convex.Parallelohedron.tileBall`
- `PaperLib.Geometry.Convex.Parallelohedron.finite_inter_bounded_of_disjoint_interior`
- `PaperLib.Geometry.Convex.Parallelohedron.isClosed_biUnion_vadd_of_disjoint_interior`
- `PaperLib.Geometry.Convex.Parallelohedron.isTranslationalTilingData_of_addHaar`
- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.isPolytope`
- `PaperLib.Geometry.Convex.Parallelohedron.IsTranslationalTilingData.tendsto_tileBall_ncard_div`

## References

- P. McMullen, *Convex bodies which tile space by translation*, Mathematika **27** (1980),
  113--121, Lemma 1 and Theorem 1.
- P. M. Gruber, *Convex and Discrete Geometry*, Springer, 2007, Chapter 32.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Geometry.Convex.Parallelohedron

open _root_.Convex

/-! ### 1. Local Finiteness and Closed Unions for Interior-Disjoint Packings -/

section PackingFiniteness

/-- Translates of the interior equal the interior of translates. -/
theorem interior_vadd_set {E : Type*} [NormedAddCommGroup E] (v : E) (S : Set E) :
    interior (v +ᵥ S) = v +ᵥ interior S := by
  have h1 : v +ᵥ S = (Homeomorph.addLeft v) '' S := rfl
  have h2 : v +ᵥ interior S = (Homeomorph.addLeft v) '' interior S := rfl
  rw [h1, h2, (Homeomorph.addLeft v).image_interior]

/-- The set of translation vectors in `T` with norm at most `R`. -/
@[expose] def tileBall {E : Type*} [NormedAddCommGroup E] (T : Set E) (R : ℝ) : Set E :=
  {t ∈ T | ‖t‖ ≤ R}

theorem tileBall_def {E : Type*} [NormedAddCommGroup E] (T : Set E) (R : ℝ) :
    tileBall T R = {t ∈ T | ‖t‖ ≤ R} := rfl

@[simp, grind =] theorem mem_tileBall_iff {E : Type*} [NormedAddCommGroup E]
    {T : Set E} {R : ℝ} {t : E} :
    t ∈ tileBall T R ↔ t ∈ T ∧ ‖t‖ ≤ R := Iff.rfl

theorem tileBall_mono {E : Type*} [NormedAddCommGroup E] {T : Set E} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    tileBall T R₁ ⊆ tileBall T R₂ :=
  fun _ ⟨ht, hnorm⟩ ↦ ⟨ht, hnorm.trans hR⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Local finiteness of interior-disjoint packings**: for any compact set `K` with nonempty
interior and countable shift set `T` whose translates `t +ᵥ K` have pairwise disjoint interiors,
only finitely many translates meet any bounded set `B`. -/
theorem finite_inter_bounded_of_disjoint_interior [FiniteDimensional ℝ E]
    {K T B : Set E} (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hTc : T.Countable)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ K)) (interior (t₂ +ᵥ K)))
    (hB : Bornology.IsBounded B) :
    {t ∈ T | ((t +ᵥ K) ∩ B).Nonempty}.Finite := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  obtain ⟨RK, hRK_pos, hRK⟩ := hKcomp.isBounded.exists_pos_norm_le
  obtain ⟨RB, hRB_pos, hRB⟩ := hB.exists_pos_norm_le
  let S : Set E := {t ∈ T | ((t +ᵥ K) ∩ B).Nonempty}
  have hSc : S.Countable := hTc.mono fun _ h ↦ h.1
  have hsub : (⋃ t : S, interior (t.1 +ᵥ K)) ⊆ Metric.closedBall (0 : E) (RB + 2 * RK) := by
    intro x hx
    obtain ⟨⟨t, htT, y, ⟨p, hpK, hpy⟩, hyB⟩, hxt⟩ := Set.mem_iUnion.mp hx
    rw [interior_vadd_set, Set.mem_vadd_set] at hxt
    obtain ⟨q, hqK, rfl⟩ := hxt
    have ht_norm : ‖t‖ ≤ RB + RK := by
      have h1 : t = y - p := eq_sub_of_add_eq hpy
      rw [h1]
      exact (norm_sub_le y p).trans (add_le_add (hRB y hyB) (hRK p hpK))
    rw [Metric.mem_closedBall, dist_zero_right, vadd_eq_add]
    calc ‖t + q‖ ≤ ‖t‖ + ‖q‖ := norm_add_le t q
      _ ≤ (RB + RK) + RK := add_le_add ht_norm (hRK q (interior_subset hqK))
      _ = RB + 2 * RK := by ring
  have hpw : Pairwise (fun t₁ t₂ : S ↦ Disjoint (interior (t₁.1 +ᵥ K)) (interior (t₂.1 +ᵥ K))) :=
    fun t₁ t₂ hne ↦ hdisj t₁.1 t₁.2.1 t₂.1 t₂.2.1 (Subtype.coe_ne_coe.mpr hne)
  have _ : Countable S := hSc.to_subtype
  have hsum_le : ∑' t : S, μ (interior (t.1 +ᵥ K)) ≤
      μ (Metric.closedBall (0 : E) (RB + 2 * RK)) := by
    rw [← measure_iUnion hpw (fun _ ↦ isOpen_interior.measurableSet)]
    exact measure_mono hsub
  have hmeas_eq (t : S) : μ (interior (t.1 +ᵥ K)) = μ (interior K) := by
    rw [interior_vadd_set, measure_vadd]
  simp_rw [hmeas_eq] at hsum_le
  have hpos : μ (interior K) ≠ 0 := (isOpen_interior.measure_pos μ hKint).ne'
  have hlt : μ (Metric.closedBall (0 : E) (RB + 2 * RK)) < ∞ :=
    (isCompact_closedBall (0 : E) (RB + 2 * RK)).measure_lt_top
  by_contra hinf
  have _ : Infinite S := Set.infinite_coe_iff.mpr hinf
  have htop : ∑' (_ : S), μ (interior K) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero hpos
  exact hlt.ne (top_unique (htop ▸ hsum_le))

/-- Any bounded ball of shift vectors in an interior-disjoint packing is finite. -/
theorem finite_tileBall_of_disjoint_interior [FiniteDimensional ℝ E]
    {K T : Set E} (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hTc : T.Countable)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ K)) (interior (t₂ +ᵥ K)))
    (R : ℝ) : (tileBall T R).Finite := by
  obtain ⟨p₀, hp₀⟩ := hKint.mono interior_subset
  obtain ⟨RK, _, hRK⟩ := hKcomp.isBounded.exists_pos_norm_le
  refine (finite_inter_bounded_of_disjoint_interior hKcomp hKint hTc hdisj
    (Metric.isBounded_closedBall (x := (0 : E)) (r := max R 0 + RK))).subset ?_
  intro t ⟨htT, htR⟩
  refine ⟨htT, t + p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le t p₀).trans (add_le_add (htR.trans (le_max_left R 0)) (hRK p₀ hp₀))

/-- The union of a countable interior-disjoint packing of a compact body with nonempty interior is
closed. -/
theorem isClosed_biUnion_vadd_of_disjoint_interior [FiniteDimensional ℝ E]
    {K T : Set E} (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hTc : T.Countable)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ K)) (interior (t₂ +ᵥ K))) :
    IsClosed (⋃ t ∈ T, t +ᵥ K) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  let F : Set E := {t ∈ T | ((t +ᵥ K) ∩ Metric.ball x 1).Nonempty}
  have hFfin : F.Finite :=
    finite_inter_bounded_of_disjoint_interior hKcomp hKint hTc hdisj Metric.isBounded_ball
  have hFclosed : IsClosed (⋃ t ∈ F, t +ᵥ K) :=
    hFfin.isClosed_biUnion fun t _ ↦ (hKcomp.vadd t).isClosed
  have hxF : x ∈ closure (⋃ t ∈ F, t +ᵥ K) := by
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    obtain ⟨y, hyU, hyd⟩ := hx (min ε 1) (lt_min hε zero_lt_one)
    obtain ⟨t, htT, hyt⟩ := Set.mem_iUnion₂.mp hyU
    have hyB : y ∈ Metric.ball x 1 := by
      rw [Metric.mem_ball, dist_comm]
      exact hyd.trans_le (min_le_right ε 1)
    exact ⟨y, Set.mem_iUnion₂.mpr ⟨t, ⟨htT, y, hyt, hyB⟩, hyt⟩, hyd.trans_le (min_le_left ε 1)⟩
  rw [hFclosed.closure_eq] at hxF
  obtain ⟨t, htF, hxt⟩ := Set.mem_iUnion₂.mp hxF
  exact Set.mem_iUnion₂.mpr ⟨t, htF.1, hxt⟩

/-- Volume upper bound for the number of translates in `tileBall T R` of a convex compact
packing. -/
theorem ncard_tileBall_mul_addHaar_le [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K T : Set E} (hKconv : Convex ℝ K) (hKcomp : IsCompact K) (hKint : (interior K).Nonempty)
    (hTc : T.Countable)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (interior (t₁ +ᵥ K)) (interior (t₂ +ᵥ K)))
    {D : ℝ} (hKD : K ⊆ Metric.closedBall (0 : E) D) (R : ℝ) :
    ((tileBall T R).ncard : ℝ≥0∞) * μ K ≤ μ (Metric.closedBall (0 : E) (R + D)) := by
  have hfin : (tileBall T R).Finite :=
    finite_tileBall_of_disjoint_interior hKcomp hKint hTc hdisj R
  let _ : Fintype (tileBall T R) := hfin.fintype
  have hcard : (tileBall T R).ncard = Fintype.card (tileBall T R) :=
    Set.ncard_eq_toFinset_card' (tileBall T R) ▸ by simp
  rw [hcard, ← hKconv.addHaar_iUnion_vadd (v := fun t : tileBall T R ↦ t.1) (by
    intro t₁ t₂ hne
    simpa only [Function.onFun, ← interior_vadd_set] using
      hdisj t₁.1 t₁.2.1 t₂.1 t₂.2.1 (Subtype.coe_ne_coe.mpr hne))]
  refine measure_mono ?_
  intro x hx
  obtain ⟨⟨t, _, htR⟩, p, hpK, rfl⟩ := Set.mem_iUnion.mp hx
  dsimp only
  rw [Metric.mem_closedBall, dist_zero_right, vadd_eq_add]
  have hpD : ‖p‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hKD hpK
  exact (norm_add_le t p).trans (add_le_add htR hpD)

end PackingFiniteness

/-! ### 2. Translational Tiling Data -/

section TilingData

/-- Geometric translational tiling data for a compact convex body `P` with nonempty interior and a
countable set `T` of translates covering `E` with pairwise disjoint interiors. -/
structure IsTranslationalTilingData {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P T : Set E) : Prop where
  convex : Convex ℝ P
  isCompact : IsCompact P
  nonempty_interior : (interior P).Nonempty
  countable : T.Countable
  disjoint_interior : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
    Disjoint (interior (t₁ +ᵥ P)) (interior (t₂ +ᵥ P))
  iUnion_vadd_eq_univ : (⋃ t ∈ T, t +ᵥ P) = Set.univ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem IsTranslationalTilingData.nonempty {P T : Set E}
    (h : IsTranslationalTilingData P T) : P.Nonempty :=
  h.nonempty_interior.mono interior_subset

theorem IsTranslationalTilingData.nonempty_T {P T : Set E}
    (h : IsTranslationalTilingData P T) : T.Nonempty := by
  have h0 : (0 : E) ∈ ⋃ t ∈ T, t +ᵥ P := h.iUnion_vadd_eq_univ ▸ Set.mem_univ 0
  obtain ⟨t, htT, _⟩ := Set.mem_iUnion₂.mp h0
  exact ⟨t, htT⟩

/-- Translating the tile preserves translational tiling data (with the same shift set). -/
theorem IsTranslationalTilingData.vadd_tile {P T : Set E}
    (h : IsTranslationalTilingData P T) (v : E) :
    IsTranslationalTilingData (v +ᵥ P) T where
  convex := h.convex.vadd v
  isCompact := h.isCompact.vadd v
  nonempty_interior := by
    rw [interior_vadd_set]
    obtain ⟨p, hp⟩ := h.nonempty_interior
    exact ⟨v +ᵥ p, p, hp, rfl⟩
  countable := h.countable
  disjoint_interior := fun t₁ ht₁ t₂ ht₂ hne ↦ by
    rw [vadd_comm t₁ v P, vadd_comm t₂ v P, interior_vadd_set v, interior_vadd_set v]
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy₁, rfl⟩ ⟨z, hz₂, heq⟩
    have hyz : z = y := by simpa [vadd_eq_add] using heq
    exact Set.disjoint_left.mp (h.disjoint_interior t₁ ht₁ t₂ ht₂ hne) hy₁ (hyz ▸ hz₂)
  iUnion_vadd_eq_univ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    have hx : (-v) +ᵥ x ∈ ⋃ t ∈ T, t +ᵥ P := h.iUnion_vadd_eq_univ ▸ Set.mem_univ _
    obtain ⟨t, htT, p, hpP, htp⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨t, htT, v +ᵥ p, ⟨p, hpP, rfl⟩, ?_⟩
    simp only [vadd_eq_add] at htp ⊢
    have := congrArg (v + ·) htp
    simpa [add_assoc, add_left_comm, add_comm] using this

/-- Translating the shift set preserves translational tiling data (with the same tile). -/
theorem IsTranslationalTilingData.vadd_shifts {P T : Set E}
    (h : IsTranslationalTilingData P T) (v : E) :
    IsTranslationalTilingData P (v +ᵥ T) where
  convex := h.convex
  isCompact := h.isCompact
  nonempty_interior := h.nonempty_interior
  countable := h.countable.image (v +ᵥ ·)
  disjoint_interior := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    have ht_ne : t₁ ≠ t₂ := fun heq ↦ hne (heq ▸ rfl)
    rw [vadd_assoc, vadd_assoc, interior_vadd_set v, interior_vadd_set v, Set.disjoint_left]
    rintro _ ⟨y, hy₁, rfl⟩ ⟨z, hz₂, heq⟩
    have hyz : z = y := by simpa [vadd_eq_add] using heq
    exact Set.disjoint_left.mp (h.disjoint_interior t₁ ht₁ t₂ ht₂ ht_ne) hy₁ (hyz ▸ hz₂)
  iUnion_vadd_eq_univ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    have hx : (-v) +ᵥ x ∈ ⋃ t ∈ T, t +ᵥ P := h.iUnion_vadd_eq_univ ▸ Set.mem_univ _
    obtain ⟨t, htT, p, hpP, htp⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨v +ᵥ t, ⟨t, htT, rfl⟩, p, hpP, ?_⟩
    simp only [vadd_eq_add] at htp ⊢
    have := congrArg (v + ·) htp
    simpa [add_assoc] using this

/-- Any translational tiling admits a shifted copy of the shift set containing `0`. -/
theorem IsTranslationalTilingData.exists_zero_mem_shifts {P T : Set E}
    (h : IsTranslationalTilingData P T) :
    ∃ T' : Set E, (0 : E) ∈ T' ∧ IsTranslationalTilingData P T' := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty_T
  exact ⟨(-t₀) +ᵥ T, ⟨t₀, ht₀, by simp⟩, h.vadd_shifts (-t₀)⟩

/-- Local finiteness for `IsTranslationalTilingData`. -/
theorem IsTranslationalTilingData.finite_inter_bounded [FiniteDimensional ℝ E] {P T B : Set E}
    (h : IsTranslationalTilingData P T) (hB : Bornology.IsBounded B) :
    {t ∈ T | ((t +ᵥ P) ∩ B).Nonempty}.Finite :=
  finite_inter_bounded_of_disjoint_interior h.isCompact h.nonempty_interior h.countable
    h.disjoint_interior hB

/-- Finiteness of `tileBall T R` for `IsTranslationalTilingData`. -/
theorem IsTranslationalTilingData.tileBall_finite [FiniteDimensional ℝ E] {P T : Set E}
    (h : IsTranslationalTilingData P T) (R : ℝ) : (tileBall T R).Finite :=
  finite_tileBall_of_disjoint_interior h.isCompact h.nonempty_interior h.countable
    h.disjoint_interior R

/-- Upgrading an almost-everywhere additive Haar tiling by a convex compact body with nonempty
interior to exact geometric `IsTranslationalTilingData`. -/
theorem isTranslationalTilingData_of_addHaar [FiniteDimensional ℝ E]
    [MeasurableSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {P T : Set E} (hconv : Convex ℝ P) (hcomp : IsCompact P) (hint : (interior P).Nonempty)
    (hTc : T.Countable)
    (hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → μ ((t₁ +ᵥ P) ∩ (t₂ +ᵥ P)) = 0)
    (hcov : μ (Set.univ \ ⋃ t ∈ T, t +ᵥ P) = 0) :
    IsTranslationalTilingData P T := by
  have hdisj_int : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint (interior (t₁ +ᵥ P)) (interior (t₂ +ᵥ P)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Set.disjoint_iff_inter_eq_empty]
    have hopen : IsOpen (interior (t₁ +ᵥ P) ∩ interior (t₂ +ᵥ P)) :=
      isOpen_interior.inter isOpen_interior
    have hzero : μ (interior (t₁ +ᵥ P) ∩ interior (t₂ +ᵥ P)) = 0 :=
      measure_mono_null (Set.inter_subset_inter interior_subset interior_subset)
        (hdisj t₁ ht₁ t₂ ht₂ hne)
    exact (hopen.measure_eq_zero_iff μ).mp hzero
  have hclosed : IsClosed (⋃ t ∈ T, t +ᵥ P) :=
    isClosed_biUnion_vadd_of_disjoint_interior hcomp hint hTc hdisj_int
  have huniv : (⋃ t ∈ T, t +ᵥ P) = Set.univ := by
    have hopen : IsOpen (Set.univ \ ⋃ t ∈ T, t +ᵥ P) := by
      rw [← Set.compl_eq_univ_sdiff]
      exact hclosed.isOpen_compl
    have hempty : Set.univ \ ⋃ t ∈ T, t +ᵥ P = ∅ := (hopen.measure_eq_zero_iff μ).mp hcov
    rw [Set.sdiff_eq_empty] at hempty
    exact Set.Subset.antisymm (Set.subset_univ _) hempty
  exact ⟨hconv, hcomp, hint, hTc, hdisj_int, huniv⟩

end TilingData

/-! ### 3. Polytopality of Convex Translational Tiles -/

section Polytopality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **McMullen's Polytopality Theorem** (McMullen 1980, Theorem 1): every convex compact body with
nonempty interior that tiles a finite-dimensional real inner product space by a countable family of
translates is a convex polytope (`Convex.IsPolytope P`). -/
theorem IsTranslationalTilingData.isPolytope {P T : Set E}
    (h : IsTranslationalTilingData P T) : Convex.IsPolytope P := by
  classical
  obtain ⟨T', h0T', hT'⟩ := h.exists_zero_mem_shifts
  obtain ⟨RP, hRP_pos, hRP⟩ := hT'.isCompact.isBounded.exists_pos_norm_le
  let N : Set E := {t ∈ T' | t ≠ 0 ∧ ((t +ᵥ P) ∩ Metric.closedBall (0 : E) (RP + 1)).Nonempty}
  have hNfin : N.Finite :=
    (hT'.finite_inter_bounded Metric.isBounded_closedBall).subset fun _ ⟨ht, _, hne⟩ ↦ ⟨ht, hne⟩
  have hsep : ∀ t : N, ∃ (f : StrongDual ℝ E) (c : ℝ),
      (∀ x ∈ interior P, f x < c) ∧ (∀ x ∈ P, f x ≤ c) ∧ (∀ y ∈ t.1 +ᵥ P, c ≤ f y) := by
    intro t
    have hdisj : Disjoint (interior P) (interior (t.1 +ᵥ P)) := by
      simpa [zero_vadd] using hT'.disjoint_interior 0 h0T' t.1 t.2.1 t.2.2.1.symm
    have hconv_int : Convex ℝ (interior P) := hT'.convex.interior
    have hconv_int_t : Convex ℝ (interior (t.1 +ᵥ P)) := (hT'.convex.vadd t.1).interior
    obtain ⟨f, c, hlt, hge⟩ :=
      geometric_hahn_banach_open hconv_int isOpen_interior hconv_int_t hdisj
    have hcl_P : closure (interior P) = P := by
      rw [hT'.convex.closure_interior_eq_closure_of_nonempty_interior hT'.nonempty_interior,
        hT'.isCompact.isClosed.closure_eq]
    have hcl_tP : closure (interior (t.1 +ᵥ P)) = t.1 +ᵥ P := by
      have hint_t : (interior (t.1 +ᵥ P)).Nonempty := by
        rw [interior_vadd_set]
        obtain ⟨p, hp⟩ := hT'.nonempty_interior
        exact ⟨t.1 +ᵥ p, p, hp, rfl⟩
      rw [(hT'.convex.vadd t.1).closure_interior_eq_closure_of_nonempty_interior hint_t,
        (hT'.isCompact.vadd t.1).isClosed.closure_eq]
    refine ⟨f, c, hlt, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← hcl_P] at hx
      exact closure_minimal (fun z hz ↦ (hlt z hz).le)
        (isClosed_le f.continuous continuous_const) hx
    · rw [← hcl_tP] at hy
      exact closure_minimal (fun z hz ↦ hge z hz) (isClosed_le continuous_const f.continuous) hy
  choose f c hlt hle hge using hsep
  have hP_eq : P = ⋂ t : N, (f t).supportingHalfspace (c t) := by
    refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter.mpr fun t ↦ hle t x hx) ?_
    intro x hx
    by_contra hxnotP
    obtain ⟨p₀, hp₀int⟩ := hT'.nonempty_interior
    have hp₀P : p₀ ∈ P := interior_subset hp₀int
    let g : ℝ → E := fun s ↦ AffineMap.lineMap p₀ x s
    have hg_cont : Continuous g := by
      change Continuous fun s : ℝ ↦ s • (x - p₀) + p₀
      fun_prop
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' P
    have hS_cpt : IsCompact S :=
      isCompact_Icc.inter_right (hT'.isCompact.isClosed.preimage hg_cont)
    obtain ⟨s₀, hs₀S, hs₀max⟩ := hS_cpt.exists_isGreatest
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [g] using hp₀P⟩
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀S.1.2 fun h1 ↦
      hxnotP (by simpa [g, h1] using hs₀S.2)
    have hq_norm : ‖g s₀‖ ≤ RP := hRP (g s₀) hs₀S.2
    have hstep_pos : 0 < min ((1 - s₀) / 2) (1 / (‖x - p₀‖ + 1)) :=
      lt_min (half_pos (sub_pos.mpr hs₀_lt1)) (by positivity)
    let δ : ℝ := min ((1 - s₀) / 2) (1 / (‖x - p₀‖ + 1))
    let s : ℝ := s₀ + δ
    have hs_gt : s₀ < s := lt_add_of_pos_right s₀ hstep_pos
    have hs_lt1 : s < 1 := by
      have hδ1 : δ ≤ (1 - s₀) / 2 := min_le_left _ _
      linarith
    have hs_pos : 0 < s := lt_of_le_of_lt hs₀S.1.1 hs_gt
    have hz_notP : g s ∉ P := fun hzP ↦
      not_le_of_gt hs_gt (hs₀max ⟨⟨hs_pos.le, hs_lt1.le⟩, hzP⟩)
    have hz_ball : g s ∈ Metric.closedBall (0 : E) (RP + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdiff : g s - g s₀ = δ • (x - p₀) := by
        simp only [g, s, AffineMap.lineMap_apply_module]
        module
      have hdiff_norm : ‖g s - g s₀‖ ≤ 1 := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg hstep_pos.le]
        have hδ2 : δ ≤ 1 / (‖x - p₀‖ + 1) := min_le_right _ _
        calc δ * ‖x - p₀‖ ≤ (1 / (‖x - p₀‖ + 1)) * ‖x - p₀‖ :=
              mul_le_mul_of_nonneg_right hδ2 (norm_nonneg _)
          _ ≤ 1 := by
              rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖x - p₀‖ + 1)]
              linarith
      calc ‖g s‖ = ‖g s₀ + (g s - g s₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖g s₀‖ + ‖g s - g s₀‖ := norm_add_le _ _
        _ ≤ RP + 1 := add_le_add hq_norm hdiff_norm
    have hz_cov : g s ∈ ⋃ t ∈ T', t +ᵥ P := hT'.iUnion_vadd_eq_univ ▸ Set.mem_univ _
    obtain ⟨t, htT', hzt⟩ := Set.mem_iUnion₂.mp hz_cov
    have ht_ne0 : t ≠ 0 := by
      rintro rfl
      rw [zero_vadd] at hzt
      exact hz_notP hzt
    have htN : t ∈ N := ⟨htT', ht_ne0, g s, hzt, hz_ball⟩
    have hf_ge : c ⟨t, htN⟩ ≤ f ⟨t, htN⟩ (g s) := hge ⟨t, htN⟩ (g s) hzt
    have hf_p₀ : f ⟨t, htN⟩ p₀ < c ⟨t, htN⟩ := hlt ⟨t, htN⟩ p₀ hp₀int
    have hf_x : f ⟨t, htN⟩ x ≤ c ⟨t, htN⟩ := Set.mem_iInter.mp hx ⟨t, htN⟩
    have hf_gs : f ⟨t, htN⟩ (g s) = (1 - s) * f ⟨t, htN⟩ p₀ + s * f ⟨t, htN⟩ x := by
      rw [show g s = (1 - s) • p₀ + s • x from AffineMap.lineMap_apply_module p₀ x s,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt1
    have hstrict : (1 - s) * f ⟨t, htN⟩ p₀ + s * f ⟨t, htN⟩ x <
        (1 - s) * c ⟨t, htN⟩ + s * c ⟨t, htN⟩ :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hf_p₀ h1ms)
        (mul_le_mul_of_nonneg_left hf_x hs_pos.le)
    linarith
  let _ : Fintype N := hNfin.fintype
  let e : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
  have hP_fin : P = ⋂ i : Fin (Fintype.card N), (f (e i)).supportingHalfspace (c (e i)) := by
    rw [hP_eq]
    ext x
    simp only [Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
    exact ⟨fun hx i ↦ hx (e i), fun hx t ↦ by simpa using hx (e.symm t)⟩
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨hT'.nonempty, hT'.isCompact, Fintype.card N, fun i ↦ f (e i), fun i ↦ c (e i), hP_fin⟩)).2

end Polytopality

/-! ### 4. Asymptotic Ball Tile-Count Ratio -/

section AsymptoticRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two-sided volume sandwich for `tileBall T R` when `P ⊆ closedBall 0 D`. -/
theorem tileBall_ncard_bounds [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {P T : Set E} (h : IsTranslationalTilingData P T)
    {D : ℝ} (hPD : P ⊆ Metric.closedBall (0 : E) D) (R : ℝ) :
    μ (Metric.closedBall (0 : E) (R - D)) ≤ ((tileBall T R).ncard : ℝ≥0∞) * μ P ∧
      ((tileBall T R).ncard : ℝ≥0∞) * μ P ≤ μ (Metric.closedBall (0 : E) (R + D)) := by
  refine ⟨?_, ncard_tileBall_mul_addHaar_le μ h.convex h.isCompact h.nonempty_interior h.countable
    h.disjoint_interior hPD R⟩
  have hfin : (tileBall T R).Finite := h.tileBall_finite R
  let _ : Fintype (tileBall T R) := hfin.fintype
  have hcard : (tileBall T R).ncard = Fintype.card (tileBall T R) :=
    Set.ncard_eq_toFinset_card' (tileBall T R) ▸ by simp
  rw [hcard, ← h.convex.addHaar_iUnion_vadd (v := fun t : tileBall T R ↦ t.1) (by
    intro t₁ t₂ hne
    simpa only [Function.onFun, ← interior_vadd_set] using
      h.disjoint_interior t₁.1 t₁.2.1 t₂.1 t₂.2.1 (Subtype.coe_ne_coe.mpr hne))]
  refine measure_mono fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hcov : x ∈ ⋃ t ∈ T, t +ᵥ P := h.iUnion_vadd_eq_univ ▸ Set.mem_univ x
  obtain ⟨t, htT, p, hpP, htp⟩ := Set.mem_iUnion₂.mp hcov
  have hpD : ‖p‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hPD hpP
  have htR : ‖t‖ ≤ R := by
    have ht_eq : t = x - p := eq_sub_of_add_eq htp
    rw [ht_eq]
    calc ‖x - p‖ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
      _ ≤ (R - D) + D := add_le_add hx hpD
      _ = R := sub_add_cancel R D
  exact Set.mem_iUnion.mpr ⟨⟨t, htT, htR⟩, p, hpP, htp⟩

/-- For `R > D`, the ball `tileBall T R` contains at least one translation vector. -/
theorem IsTranslationalTilingData.tileBall_ncard_pos {P T : Set E}
    (h : IsTranslationalTilingData P T) {D : ℝ} (hPD : P ⊆ Metric.closedBall (0 : E) D)
    {R : ℝ} (hDR : D < R) : 0 < (tileBall T R).ncard := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have hlb := (tileBall_ncard_bounds μ h hPD R).1
  have hball_pos : 0 < μ (Metric.closedBall (0 : E) (R - D)) :=
    (measure_ball_pos μ 0 (sub_pos.mpr hDR)).trans_le (measure_mono Metric.ball_subset_closedBall)
  by_contra h0
  rw [Nat.not_lt, Nat.le_zero] at h0
  rw [h0, Nat.cast_zero, zero_mul] at hlb
  exact hball_pos.not_ge hlb

/-- **Asymptotic ball tile-count ratio**: for any translational tiling `(P, T)` and any shift
`C ≥ 0`, `(tileBall T (R + C)).ncard / (tileBall T R).ncard → 1` as `R → ∞`. -/
theorem IsTranslationalTilingData.tendsto_tileBall_ncard_div {P T : Set E}
    (h : IsTranslationalTilingData P T) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun R : ℝ ↦ ((tileBall T (R + C)).ncard : ℝ) / ((tileBall T R).ncard : ℝ))
      atTop (𝓝 1) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  obtain ⟨D, hD_pos, hD⟩ := h.isCompact.isBounded.exists_pos_norm_le
  have hPD : P ⊆ Metric.closedBall (0 : E) D := fun p hp ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hD p hp
  have hPpos : 0 < (μ P).toReal :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos μ h.nonempty_interior).trans_le
        (measure_mono interior_subset)).ne'
      h.isCompact.measure_lt_top.ne
  have hBpos : 0 < (μ (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let d : ℕ := Module.finrank ℝ E
  have hupper : Tendsto (fun R : ℝ ↦ ((R + C + D) / (R - D)) ^ d) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun R : ℝ ↦ (R + C + D) / (R - D)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℝ ↦ (1 + (C + D) / R) / (1 - D / R)) atTop (𝓝 1) := by
        have ht1 : Tendsto (fun R : ℝ ↦ (C + D) / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have ht2 : Tendsto (fun R : ℝ ↦ D / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hnum : Tendsto (fun R : ℝ ↦ 1 + (C + D) / R) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add ht1
        have hden : Tendsto (fun R : ℝ ↦ 1 - D / R) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub ht2
        have hq := hnum.div hden one_ne_zero
        simpa [Pi.div_def] using hq
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop D] with R hR
      have hR0 : R ≠ 0 := (hD_pos.trans hR).ne'
      field_simp [hR0, (sub_pos.mpr hR).ne']
      ring
    simpa using hdiv.pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop D] with R hR
    have hpos : (0 : ℝ) < ((tileBall T R).ncard : ℝ) :=
      Nat.cast_pos.mpr (h.tileBall_ncard_pos hPD hR)
    rw [one_le_div hpos]
    exact Nat.cast_le.mpr
      (Set.ncard_le_ncard (tileBall_mono (by linarith)) (h.tileBall_finite (R + C)))
  · filter_upwards [eventually_gt_atTop D] with R hR
    have hRmD_pos : 0 < R - D := sub_pos.mpr hR
    have hlb_enn := (tileBall_ncard_bounds μ h hPD R).1
    have hub_enn := (tileBall_ncard_bounds μ h hPD (R + C)).2
    rw [Measure.addHaar_closedBall μ 0 hRmD_pos.le] at hlb_enn
    rw [Measure.addHaar_closedBall μ 0 (by linarith)] at hub_enn
    have hlb : (R - D) ^ d * (μ (Metric.ball (0 : E) 1)).toReal ≤
        ((tileBall T R).ncard : ℝ) * (μ P).toReal := by
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h.isCompact.measure_lt_top.ne) hlb_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hRmD_pos.le _)] at hreal
    have hub : ((tileBall T (R + C)).ncard : ℝ) * (μ P).toReal ≤
        (R + C + D) ^ d * (μ (Metric.ball (0 : E) 1)).toReal := by
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hub_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)] at hreal
    have hpos : (0 : ℝ) < ((tileBall T R).ncard : ℝ) :=
      Nat.cast_pos.mpr (h.tileBall_ncard_pos hPD hR)
    rw [div_le_iff₀ hpos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hRmD_pos d)]
    have hmul : ((tileBall T (R + C)).ncard : ℝ) * (μ P).toReal *
          ((R - D) ^ d * (μ (Metric.ball (0 : E) 1)).toReal) ≤
        ((R + C + D) ^ d * (μ (Metric.ball (0 : E) 1)).toReal) *
          (((tileBall T R).ncard : ℝ) * (μ P).toReal) :=
      mul_le_mul hub hlb (mul_nonneg (pow_nonneg hRmD_pos.le d) hBpos.le)
        (mul_nonneg (pow_nonneg (by linarith) d) hBpos.le)
    have hfac : 0 < (μ P).toReal * (μ (Metric.ball (0 : E) 1)).toReal := mul_pos hPpos hBpos
    nlinarith

end AsymptoticRatio

end PaperLib.Geometry.Convex.Parallelohedron
