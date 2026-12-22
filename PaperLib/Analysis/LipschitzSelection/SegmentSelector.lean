module

public import PaperLib.Analysis.LipschitzSelection.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Canonical Segment Midpoint Selector, 2D Steiner Point, and Helly-Triangle Sharpness

Construction (under standard Lean axioms) of Lipschitz selectors on one-dimensional compact convex
families in
arbitrary real normed spaces and on two-dimensional compact convex families in real normed spaces
of dimension at most `2`, together with sharpness of the finiteness number `N(1, ℝ²) = 4`:

1. **Canonical 1-Lipschitz midpoint selector on `compactConvexDimLe 1 X`**: every member
   `K ∈ Metric.compactConvexDimLe 1 X` in an arbitrary real normed vector space `X` (without
   assuming completeness, strict convexity, or finite-dimensionality) is a closed line segment
   `segment ℝ a b`, unique up to swapping endpoints (`Metric.segment_eq_segment_iff`). Its midpoint
   `Metric.segmentMidpoint K` lies in `K` and is `1`-Lipschitz with respect to extended and real
   Hausdorff distance (`Metric.edist_segmentMidpoint_le_hausdorffEDist`,
   `Metric.dist_segmentMidpoint_le_hausdorffDist`), yielding unconditional standard Lean axioms
   selection
   theorems for `0`-dimensional and `1`-dimensional `γ`-cores
   (`Metric.exists_lipschitzSelection_of_isGammaCore_zero`,
   `Metric.exists_lipschitzSelection_of_isGammaCore_one`).
2. **2D Euclidean Steiner point and 2D Banach Lipschitz selector (under standard Lean axioms)**: for
   nonempty compact
   convex `K ⊆ EuclideanSpace ℝ (Fin 2)`, the circular support-function integral
   `Metric.steinerPoint2D K` lies in `K` (`Metric.steinerPoint2D_mem`, proved elementarily via
   geometric Hahn–Banach and support-function sublinearity without smooth approximation) and is
   `2`-Lipschitz in Hausdorff edistance (`Metric.edist_steinerPoint2D_le`). Combining this with
   orthonormal bases in inner product spaces and Auerbach bases (`TauCeti.exists_isAuerbach_basis`)
   in general real normed spaces of `Module.finrank ℝ X ≤ 2` yields standard Lean axioms
   `2`-Lipschitz and
   `4`-Lipschitz selectors on `Metric.compactConvexDimLe 2 X` and corresponding `γ`-core selection
   theorems (`Metric.exists_lipschitzSelection_of_isGammaCore_finrank_le_two`,
   `Metric.exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two`).
3. **Sharpness of `N(1, ℝ²) = 4`**: for every `0 < ε`, a four-point pseudometric space on `Fin 4`
   carries a segment-valued family in both `EuclideanSpace ℝ (Fin 2)` and
   `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` admitting `1`-Lipschitz selections on every `3`-point subset while
   forcing every global `γ`-Lipschitz selection to satisfy `1 / ε ≤ γ`
   (`Metric.exists_fin_four_segment_three_point_selection_euclidean`,
   `Metric.exists_fin_four_segment_three_point_selection_piLp_top`). Taking the extended
   pseudometric disjoint union over `ℕ × Fin 4` with `ε_n = (n + 1)⁻¹` produces a segment-valued
   mapping with `3`-point `1`-Lipschitz selections and no global Lipschitz selection of any finite
   constant (`Metric.exists_segment_three_point_selection_no_lipschitzSelection_euclidean`).

## Main declarations

* `Metric.exists_eq_segment_of_mem_compactConvexDimLe_one`,
  `Metric.mem_compactConvexDimLe_one_iff_exists_segment`, `Metric.segment_eq_segment_iff`.
* `Metric.segmentMidpoint`, `Metric.segmentMidpoint_def`, `Metric.segmentMidpoint_segment`,
  `Metric.segmentMidpoint_singleton`, `Metric.segmentMidpoint_of_not_mem`,
  `Metric.segmentMidpoint_mem`, `Metric.edist_segmentMidpoint_le_hausdorffEDist`,
  `Metric.dist_segmentMidpoint_le_hausdorffDist`.
* `Metric.exists_lipschitzSelection_of_isGammaCore_zero`,
  `Metric.exists_lipschitzSelection_of_isGammaCore_one`.
* `Metric.steinerPoint2D`, `Metric.steinerPoint2D_def`, `Metric.steinerPoint2D_eq_integral`,
  `Metric.steinerPoint2D_empty`, `Metric.steinerPoint2D_mem`, `Metric.steinerPoint2D_singleton`,
  `Metric.edist_steinerPoint2D_le`, `Metric.dist_steinerPoint2D_le`.
* `Metric.exists_lipschitz_selector_of_finrank_le_two`,
  `Metric.exists_lipschitz_selector_innerProductSpace_of_finrank_le_two`,
  `Metric.exists_lipschitzSelection_of_isGammaCore_finrank_le_two`,
  `Metric.exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two`,
  `Metric.exists_lipschitzSelection_of_isGammaCore_euclideanSpace_fin_two`.
* `Metric.exists_fin_four_segment_three_point_selection_euclidean`,
  `Metric.exists_fin_four_segment_three_point_selection_piLp_top`,
  `Metric.exists_segment_three_point_selection_no_lipschitzSelection_euclidean`.

## References

* Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, arXiv:2102.07609
  (2021) (source licensed under CC0 1.0).
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Metric

/-! ### 1. Canonical `1`-Lipschitz midpoint selector on `compactConvexDimLe 1 X` -/

section SegmentRepresentation

/-- Two closed real line segments coincide if and only if their endpoint pairs agree up to
swapping. -/
theorem segment_eq_segment_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {a b a' b' : X} :
    segment ℝ a b = segment ℝ a' b' ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      have ha' : a' ∈ ({a} : Set X) := by
        rw [← segment_same ℝ a, h]; exact left_mem_segment ℝ a' b'
      have hb' : b' ∈ ({a} : Set X) := by
        rw [← segment_same ℝ a, h]; exact right_mem_segment ℝ a' b'
      exact Or.inl ⟨(Set.mem_singleton_iff.mp ha').symm, (Set.mem_singleton_iff.mp hb').symm⟩
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have ha'_mem : a' ∈ segment ℝ a b := h ▸ left_mem_segment ℝ a' b'
      have hb'_mem : b' ∈ segment ℝ a b := h ▸ right_mem_segment ℝ a' b'
      have ha_mem : a ∈ segment ℝ a' b' := h ▸ left_mem_segment ℝ a b
      have hb_mem : b ∈ segment ℝ a' b' := h ▸ right_mem_segment ℝ a b
      rw [segment_eq_image'] at ha'_mem hb'_mem
      rcases ha'_mem with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      rcases hb'_mem with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [segment_eq_image] at ha_mem hb_mem
      rcases ha_mem with ⟨u, ⟨hu0, hu1⟩, hu_eq⟩
      rcases hb_mem with ⟨v, ⟨hv0, hv1⟩, hv_eq⟩
      dsimp only at hu_eq hv_eq
      have hlin : ∀ w : ℝ, (1 - w) • (a + s • (b - a)) + w • (a + t • (b - a)) =
          a + ((1 - w) * s + w * t) • (b - a) := fun w ↦ by
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
        have h1 : (1 - w) • a + w • a = a := by rw [← add_smul, sub_add_cancel, one_smul]
        calc
          (1 - w) • a + ((1 - w) * s) • (b - a) + (w • a + (w * t) • (b - a))
            = ((1 - w) • a + w • a) + (((1 - w) * s) • (b - a) + (w * t) • (b - a)) := by abel
          _ = a + (((1 - w) * s) • (b - a) + (w * t) • (b - a)) := by rw [h1]
      rw [hlin u] at hu_eq
      rw [hlin v] at hv_eq
      have hsu : (1 - u) * s + u * t = 0 := smul_left_injective ℝ hba (by
        simpa [zero_smul] using add_left_cancel (hu_eq.trans (add_zero a).symm))
      have hsv : (1 - v) * s + v * t = 1 := smul_left_injective ℝ hba (by
        have hba_eq : a + (1 : ℝ) • (b - a) = b := by simp
        exact add_left_cancel (hv_eq.trans hba_eq.symm))
      have hmin : s = 0 ∨ t = 0 := by
        by_contra! hne
        have hm : 0 < min s t :=
          lt_min (lt_of_le_of_ne hs0 (Ne.symm hne.1)) (lt_of_le_of_ne ht0 (Ne.symm hne.2))
        nlinarith [min_le_left s t, min_le_right s t]
      have hmax : s = 1 ∨ t = 1 := by
        by_contra! hne
        have hM : max s t < 1 :=
          max_lt (lt_of_le_of_ne hs1 hne.1) (lt_of_le_of_ne ht1 hne.2)
        nlinarith [le_max_left s t, le_max_right s t]
      rcases hmin with rfl | rfl <;> rcases hmax with h1 | h1
      · norm_num at h1
      · subst h1; exact Or.inl ⟨by simp, by simp⟩
      · subst h1; exact Or.inr ⟨by simp, by simp⟩
      · norm_num at h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact segment_symm ℝ a b

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every member `K ∈ compactConvexDimLe 1 X` of an arbitrary real normed vector space `X` is a
closed line segment `segment ℝ a b`. -/
theorem exists_eq_segment_of_mem_compactConvexDimLe_one {K : Set X}
    (hK : K ∈ compactConvexDimLe 1 X) : ∃ a b : X, K = segment ℝ a b := by
  rcases hK with ⟨⟨x₀, hx₀⟩, hKcomp, hKconv, hKrank⟩
  by_cases hsub : K.Subsingleton
  · refine ⟨x₀, x₀, ?_⟩
    rw [segment_same]
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ hsub hx hx₀⟩
  · rw [Set.not_subsingleton_iff] at hsub
    rcases hsub with ⟨y₁, hy₁, y₂, hy₂, hy12⟩
    obtain ⟨x₁, hx₁, hx10⟩ : ∃ x₁ ∈ K, x₁ ≠ x₀ := by
      by_cases h1 : y₁ = x₀
      · exact ⟨y₂, hy₂, h1 ▸ hy12.symm⟩
      · exact ⟨y₁, hy₁, h1⟩
    set v : X := x₁ - x₀
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hx10
    set D : Submodule ℝ X := (affineSpan ℝ K).direction
    have hvD : v ∈ D := by
      change v ∈ (affineSpan ℝ K).direction
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ hx₁ hx₀
    have hD_fin : FiniteDimensional ℝ D :=
      Module.rank_lt_aleph0_iff.mp (hKrank.trans_lt (by simp))
    have hD_finrank : Module.finrank ℝ D ≤ 1 := by
      have hcast : ((Module.finrank ℝ D : ℕ) : Cardinal) ≤ ((1 : ℕ) : Cardinal) := by
        rw [Module.finrank_eq_rank]; exact hKrank
      exact Nat.cast_le.mp hcast
    let S : Submodule ℝ D := Submodule.span ℝ ({(⟨v, hvD⟩ : D)} : Set D)
    have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le S)
      (by rw [finrank_span_singleton (fun h ↦ hv_ne (congrArg Subtype.val h))]; exact hD_finrank))
    have hK_line : ∀ x ∈ K, ∃ t : ℝ, x₀ + t • v = x := by
      intro x hx
      have hxv : x - x₀ ∈ D := by
        change x - x₀ ∈ (affineSpan ℝ K).direction
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hx hx₀
      rcases Submodule.mem_span_singleton.mp (hS_top ▸ Submodule.mem_top : (⟨x - x₀, hxv⟩ : D) ∈ S)
        with ⟨t, ht⟩
      have htv : t • v = x - x₀ := congrArg Subtype.val ht
      exact ⟨t, by rw [htv, add_sub_cancel]⟩
    let g : ℝ → X := fun t ↦ x₀ + t • v
    let I : Set ℝ := g ⁻¹' K
    have hIne : I.Nonempty := ⟨0, by simpa [I, g] using hx₀⟩
    have hIcomp : IsCompact I := by
      rcases hKcomp.isBounded.subset_closedBall x₀ with ⟨R, hR⟩
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      refine (isCompact_closedBall (0 : ℝ) (R / ‖v‖)).of_isClosed_subset
        (hKcomp.isClosed.preimage (by fun_prop)) fun t ht ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, le_div_iff₀ hv_pos]
      have hball := hR ht
      rw [Metric.mem_closedBall, dist_eq_norm] at hball
      simpa [g, norm_smul, Real.norm_eq_abs] using hball
    have hIconv : Convex ℝ I := by
      intro t₁ ht₁ t₂ ht₂ c₁ c₂ hc₁ hc₂ hc12
      change x₀ + (c₁ * t₁ + c₂ * t₂) • v ∈ K
      have heq : x₀ + (c₁ * t₁ + c₂ * t₂) • v = c₁ • g t₁ + c₂ • g t₂ := by
        dsimp only [g]
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
        have h1 : c₁ • x₀ + c₂ • x₀ = x₀ := by rw [← add_smul, hc12, one_smul]
        calc
          x₀ + ((c₁ * t₁) • v + (c₂ * t₂) • v)
            = (c₁ • x₀ + c₂ • x₀) + ((c₁ * t₁) • v + (c₂ * t₂) • v) := by rw [h1]
          _ = (c₁ • x₀ + (c₁ * t₁) • v) + (c₂ • x₀ + (c₂ * t₂) • v) := by abel
      exact heq ▸ hKconv ht₁ ht₂ hc₁ hc₂ hc12
    set α : ℝ := sInf I
    set β : ℝ := sSup I
    have hα : α ∈ I := hIcomp.sInf_mem hIne
    have hβ : β ∈ I := hIcomp.sSup_mem hIne
    have hαβ : α ≤ β := le_csSup hIcomp.bddAbove hα
    have hI_eq : I = Set.Icc α β := Set.ext fun t ↦
      ⟨fun ht ↦ ⟨csInf_le hIcomp.bddBelow ht, le_csSup hIcomp.bddAbove ht⟩,
        fun ht ↦ hIconv.ordConnected.out hα hβ ht⟩
    refine ⟨g α, g β, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · rcases hK_line x hx with ⟨t, rfl⟩
      have ht : t ∈ Set.Icc α β := hI_eq ▸ hx
      rw [← segment_eq_Icc hαβ, segment_eq_image] at ht
      rcases ht with ⟨s, hs, rfl⟩
      rw [segment_eq_image]
      refine ⟨s, hs, ?_⟩
      dsimp only [g]
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
      have h1 : (1 - s) • x₀ + s • x₀ = x₀ := by rw [← add_smul, sub_add_cancel, one_smul]
      calc
        (1 - s) • x₀ + ((1 - s) * α) • v + (s • x₀ + (s * β) • v)
          = ((1 - s) • x₀ + s • x₀) + (((1 - s) * α) • v + (s * β) • v) := by abel
        _ = x₀ + (((1 - s) * α) • v + (s * β) • v) := by rw [h1]
    · rw [segment_eq_image] at hx
      rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact hKconv hα hβ (by linarith) hs0 (by linarith)

/-- One-dimensional nonempty compact convex subsets of any real normed space are precisely the
closed line segments. -/
theorem mem_compactConvexDimLe_one_iff_exists_segment {K : Set X} :
    K ∈ compactConvexDimLe 1 X ↔ ∃ a b : X, K = segment ℝ a b :=
  ⟨exists_eq_segment_of_mem_compactConvexDimLe_one,
    fun ⟨a, b, h⟩ ↦ h ▸ segment_mem_compactConvexDimLe_one a b⟩

/-- Canonical midpoint selector on `compactConvexDimLe 1 X` in an arbitrary real normed vector
space `X`, assigning to each compact line segment `segment ℝ a b` its midpoint `midpoint ℝ a b`
and `0` outside `compactConvexDimLe 1 X`. -/
noncomputable def segmentMidpoint (K : Set X) : X :=
  have := Classical.propDecidable (K ∈ compactConvexDimLe 1 X)
  if hK : K ∈ compactConvexDimLe 1 X then
    midpoint ℝ (exists_eq_segment_of_mem_compactConvexDimLe_one hK).choose
      (exists_eq_segment_of_mem_compactConvexDimLe_one hK).choose_spec.choose
  else 0

/-- Definitional expansion of `Metric.segmentMidpoint`. -/
theorem segmentMidpoint_def (K : Set X) :
    segmentMidpoint K =
      let _ := Classical.propDecidable (K ∈ compactConvexDimLe 1 X)
      if hK : K ∈ compactConvexDimLe 1 X then
        midpoint ℝ (exists_eq_segment_of_mem_compactConvexDimLe_one hK).choose
          (exists_eq_segment_of_mem_compactConvexDimLe_one hK).choose_spec.choose
      else 0 := by
  unfold segmentMidpoint
  rfl

/-- Outside `compactConvexDimLe 1 X`, `segmentMidpoint` takes the default value `0`. -/
theorem segmentMidpoint_of_not_mem {K : Set X} (hK : K ∉ compactConvexDimLe 1 X) :
    segmentMidpoint K = 0 := by
  rw [segmentMidpoint_def]
  simp only [hK, ↓reduceDIte]

@[simp, grind =]
theorem segmentMidpoint_segment (a b : X) :
    segmentMidpoint (segment ℝ a b) = midpoint ℝ a b := by
  have hmem : segment ℝ a b ∈ compactConvexDimLe 1 X := segment_mem_compactConvexDimLe_one a b
  rw [segmentMidpoint_def]
  simp only [hmem, ↓reduceDIte]
  set h := exists_eq_segment_of_mem_compactConvexDimLe_one hmem
  have heq : segment ℝ a b = segment ℝ h.choose h.choose_spec.choose := h.choose_spec.choose_spec
  rcases segment_eq_segment_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact congrArg₂ (midpoint ℝ) ha.symm hb.symm
  · exact (congrArg₂ (midpoint ℝ) hb.symm ha.symm).trans (midpoint_comm b a)

@[simp, grind =]
theorem segmentMidpoint_singleton (a : X) : segmentMidpoint ({a} : Set X) = a := by
  rw [← segment_same ℝ a, segmentMidpoint_segment, midpoint_self]

/-- For every `K ∈ compactConvexDimLe 1 X`, `segmentMidpoint K` lies in `K`. -/
theorem segmentMidpoint_mem {K : Set X} (hK : K ∈ compactConvexDimLe 1 X) :
    segmentMidpoint K ∈ K := by
  rcases exists_eq_segment_of_mem_compactConvexDimLe_one hK with ⟨a, b, rfl⟩
  rw [segmentMidpoint_segment]
  exact midpoint_mem_segment a b

/-- The midpoint selector `segmentMidpoint` is `1`-Lipschitz with respect to extended Hausdorff
distance on `compactConvexDimLe 1 X` in every real normed vector space `X`. -/
theorem edist_segmentMidpoint_le_hausdorffEDist {K₁ K₂ : Set X}
    (hK₁ : K₁ ∈ compactConvexDimLe 1 X) (hK₂ : K₂ ∈ compactConvexDimLe 1 X) :
    edist (segmentMidpoint K₁) (segmentMidpoint K₂) ≤ hausdorffEDist K₁ K₂ := by
  rcases eq_or_ne (hausdorffEDist K₁ K₂) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  lift hausdorffEDist K₁ K₂ to ℝ≥0 using hfin with r hr
  have hinc := (hausdorffEDist_le_iff_closedThickening hK₁.1 hK₁.2.1 hK₂.1 hK₂.2.1).mp hr.symm.le
  rcases exists_eq_segment_of_mem_compactConvexDimLe_one hK₁ with ⟨a₁, b₁, rfl⟩
  rcases exists_eq_segment_of_mem_compactConvexDimLe_one hK₂ with ⟨a₂, b₂, rfl⟩
  simp only [segmentMidpoint_segment]
  set c₁ : X := midpoint ℝ a₁ b₁
  set c₂ : X := midpoint ℝ a₂ b₂
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (c₁ - c₂)
  have hφ_lip : ∀ p q : X, φ p - φ q ≤ ‖p - q‖ := fun p q ↦
    calc
      φ p - φ q = φ (p - q) := (map_sub φ p q).symm
      _ ≤ ‖φ (p - q)‖ := le_abs_self _
      _ ≤ ‖φ‖ * ‖p - q‖ := φ.le_opNorm (p - q)
      _ ≤ 1 * ‖p - q‖ := by gcongr
      _ = ‖p - q‖ := one_mul _
  have hφ_bounds : ∀ (u v q : X), q ∈ segment ℝ u v →
      min (φ u) (φ v) ≤ φ q ∧ φ q ≤ max (φ u) (φ v) := by
    intro u v q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact ⟨by nlinarith [min_le_left (φ u) (φ v), min_le_right (φ u) (φ v)],
      by nlinarith [le_max_left (φ u) (φ v), le_max_right (φ u) (φ v)]⟩
  have hclose : ∀ {A B : Set X}, A ⊆ closedThickening B (r : ℝ≥0∞) →
      ∀ p ∈ A, ∃ q ∈ B, ‖p - q‖ ≤ (r : ℝ) := by
    intro A B hAB p hp
    rcases mem_closedThickening_iff.mp (hAB hp) with ⟨q, hq, hpq⟩
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal] at hpq
    exact ⟨q, hq, (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg r)).mp hpq⟩
  have hmin_le : min (φ a₁) (φ b₁) - min (φ a₂) (φ b₂) ≤ (r : ℝ) := by
    rcases le_total (φ a₂) (φ b₂) with h2 | h2
    · rcases hclose hinc.2 a₂ (left_mem_segment ℝ a₂ b₂) with ⟨q, hq, hnorm⟩
      have hdiff := hφ_lip q a₂; rw [norm_sub_rev] at hdiff
      rw [min_eq_left h2]; linarith [(hφ_bounds a₁ b₁ q hq).1]
    · rcases hclose hinc.2 b₂ (right_mem_segment ℝ a₂ b₂) with ⟨q, hq, hnorm⟩
      have hdiff := hφ_lip q b₂; rw [norm_sub_rev] at hdiff
      rw [min_eq_right h2]; linarith [(hφ_bounds a₁ b₁ q hq).1]
  have hmax_le : max (φ a₁) (φ b₁) - max (φ a₂) (φ b₂) ≤ (r : ℝ) := by
    rcases le_total (φ a₁) (φ b₁) with h1 | h1
    · rcases hclose hinc.1 b₁ (right_mem_segment ℝ a₁ b₁) with ⟨q, hq, hnorm⟩
      rw [max_eq_right h1]; linarith [(hφ_bounds a₂ b₂ q hq).2, hφ_lip b₁ q]
    · rcases hclose hinc.1 a₁ (left_mem_segment ℝ a₁ b₁) with ⟨q, hq, hnorm⟩
      rw [max_eq_left h1]; linarith [(hφ_bounds a₂ b₂ q hq).2, hφ_lip a₁ q]
  have hmid : ∀ u v : X, φ (midpoint ℝ u v) = (min (φ u) (φ v) + max (φ u) (φ v)) / 2 := by
    intro u v
    rw [midpoint_eq_smul_add, map_smul, map_add, invOf_eq_inv, smul_eq_mul, min_add_max]; ring
  have hnorm_le : ‖c₁ - c₂‖ ≤ (r : ℝ) := by
    have hval : ‖c₁ - c₂‖ = φ c₁ - φ c₂ := by simpa [map_sub] using hφ_eq.symm
    rw [hval, hmid a₁ b₁, hmid a₂ b₂]; linarith
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hnorm_le

/-- Real-valued corollary: `segmentMidpoint` is `1`-Lipschitz with respect to `Metric.hausdorffDist`
on `compactConvexDimLe 1 X` in every real normed vector space `X`. -/
theorem dist_segmentMidpoint_le_hausdorffDist {K₁ K₂ : Set X}
    (hK₁ : K₁ ∈ compactConvexDimLe 1 X) (hK₂ : K₂ ∈ compactConvexDimLe 1 X) :
    dist (segmentMidpoint K₁) (segmentMidpoint K₂) ≤ hausdorffDist K₁ K₂ := by
  have hfin : hausdorffEDist K₁ K₂ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hK₁.1 hK₂.1 hK₁.2.1.isBounded hK₂.2.1.isBounded
  rw [dist_edist]
  exact ENNReal.toReal_mono hfin (edist_segmentMidpoint_le_hausdorffEDist hK₁ hK₂)

/-- Standard Lean axioms selection theorem for `1`-dimensional `γ`-cores in an arbitrary real normed
  vector
space `X`: composing a `γ`-core `G` with `segmentMidpoint` produces a global `γ`-Lipschitz
selection of `F`. -/
theorem exists_lipschitzSelection_of_isGammaCore_one {M : Type*} [PseudoEMetricSpace M]
    {γ : ℝ≥0} {F G : M → Set X} (hcore : IsGammaCore 1 γ F G) :
    HasLipschitzSelection F γ := by
  obtain ⟨-, hG_mem, hGF, hG_lip⟩ := hcore
  exact ⟨fun x ↦ segmentMidpoint (G x), fun x ↦ hGF x (segmentMidpoint_mem (hG_mem x)),
    fun x y ↦ (edist_segmentMidpoint_le_hausdorffEDist (hG_mem x) (hG_mem y)).trans (hG_lip x y)⟩

/-- Standard Lean axioms selection theorem for `0`-dimensional `γ`-cores in an arbitrary real normed
  vector
space `X`. -/
theorem exists_lipschitzSelection_of_isGammaCore_zero {M : Type*} [PseudoEMetricSpace M]
    {γ : ℝ≥0} {F G : M → Set X} (hcore : IsGammaCore 0 γ F G) :
    HasLipschitzSelection F γ :=
  exists_lipschitzSelection_of_isGammaCore_one (hcore.mono_dim (Nat.zero_le 1))

end SegmentRepresentation

/-! ### 2. 2D Euclidean Steiner point and 2D Banach Lipschitz selector (under standard Lean axioms)
-/

section SteinerPoint2D

private noncomputable def unitVec2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private noncomputable def supportFun2D (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u) '' K)

private lemma norm_unitVec2D (θ : ℝ) : ‖unitVec2D θ‖ = 1 := by
  have hsq : ‖unitVec2D θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [unitVec2D, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec2D θ)]

private lemma continuous_unitVec2D : Continuous unitVec2D := by
  change Continuous (fun θ : ℝ ↦ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
    ![Real.cos θ, Real.sin θ])
  refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.continuous_of_finiteDimensional.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private lemma unitVec2D_periodic : Function.Periodic unitVec2D (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i
  · exact Real.cos_add_two_pi θ
  · exact Real.sin_add_two_pi θ

private lemma inner_unitVec2D_eq (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ x (unitVec2D θ) = x 0 * Real.cos θ + x 1 * Real.sin θ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [unitVec2D, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma exists_angle_eq_unitVec2D {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ α : ℝ, unitVec2D α = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hv0_le : |v 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 1)],
    by nlinarith [sq_nonneg (v 1)]⟩
  have hcos_eq : Real.cos (Real.arccos (v 0)) = v 0 :=
    Real.cos_arccos (abs_le.mp hv0_le).1 (abs_le.mp hv0_le).2
  have hsin_eq : Real.sin (Real.arccos (v 0)) = |v 1| := by
    rw [Real.sin_arccos, show 1 - v 0 ^ 2 = v 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases h1 : 0 ≤ v 1
  · refine ⟨Real.arccos (v 0), ?_⟩
    ext i; fin_cases i
    · simpa [unitVec2D] using hcos_eq
    · simpa [unitVec2D, abs_of_nonneg h1] using hsin_eq
  · refine ⟨-Real.arccos (v 0), ?_⟩
    ext i; fin_cases i
    · simpa [unitVec2D, Real.cos_neg] using hcos_eq
    · rw [unitVec2D]; simp [Real.sin_neg, hsin_eq, abs_of_neg (not_le.mp h1)]

private lemma inner_unitVec2D_add (θ α : ℝ) :
    inner ℝ (unitVec2D (θ + α)) (unitVec2D α) = Real.cos θ := by
  rw [inner_unitVec2D_eq]
  change Real.cos (θ + α) * Real.cos α + Real.sin (θ + α) * Real.sin α = Real.cos θ
  have h := Real.cos_sub (θ + α) α
  rw [add_sub_cancel_right] at h
  linarith

private lemma unitVec2D_add_eq_reflect (θ α : ℝ) :
    unitVec2D (θ + α) = unitVec2D ((Real.pi - θ) + α) + (2 * Real.cos θ) • unitVec2D α := by
  ext i; fin_cases i
  · change Real.cos (θ + α) = Real.cos ((Real.pi - θ) + α) + (2 * Real.cos θ) * Real.cos α
    rw [Real.cos_add, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub]; ring
  · change Real.sin (θ + α) = Real.sin ((Real.pi - θ) + α) + (2 * Real.cos θ) * Real.sin α
    rw [Real.sin_add, Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub]; ring

private lemma supportFun2D_attained {K : Set (EuclideanSpace ℝ (Fin 2))} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (u : EuclideanSpace ℝ (Fin 2)) :
    ∃ x ∈ K, inner ℝ x u = supportFun2D K u := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u) :=
    (innerSL ℝ u).continuous.congr fun x ↦ by simp [real_inner_comm]
  exact (hKcomp.image hcont).sSup_mem (hKne.image _)

private lemma le_supportFun2D {K : Set (EuclideanSpace ℝ (Fin 2))} (hKcomp : IsCompact K)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K) (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x u ≤ supportFun2D K u := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ y u) :=
    (innerSL ℝ u).continuous.congr fun y ↦ by simp [real_inner_comm]
  exact le_csSup (hKcomp.image hcont).bddAbove ⟨x, hx, rfl⟩

private lemma supportFun2D_add_le {K : Set (EuclideanSpace ℝ (Fin 2))} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) (u v : EuclideanSpace ℝ (Fin 2)) :
    supportFun2D K (u + v) ≤ supportFun2D K u + supportFun2D K v := by
  refine csSup_le (hKne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [inner_add_right]
  exact add_le_add (le_supportFun2D hKcomp hx u) (le_supportFun2D hKcomp hx v)

private lemma supportFun2D_smul_le {K : Set (EuclideanSpace ℝ (Fin 2))} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin 2)) :
    supportFun2D K (c • u) ≤ c * supportFun2D K u := by
  refine csSup_le (hKne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (le_supportFun2D hKcomp hx u) hc

private lemma continuous_supportFun2D {K : Set (EuclideanSpace ℝ (Fin 2))} (hKne : K.Nonempty)
    (hKcomp : IsCompact K) : Continuous (supportFun2D K) := by
  rcases hKcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) with ⟨R, hR⟩
  set M : ℝ≥0 := ⟨max R 0, le_max_right R 0⟩
  have hlip : LipschitzWith M (supportFun2D K) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hstep : ∀ a b : EuclideanSpace ℝ (Fin 2),
        supportFun2D K a - supportFun2D K b ≤ (M : ℝ) * ‖a - b‖ := by
      intro a b
      obtain ⟨x, hxK, hxeq⟩ := supportFun2D_attained hKne hKcomp a
      have hxnorm : ‖x‖ ≤ (M : ℝ) :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK : ‖x‖ ≤ R).trans
          (le_max_left R 0)
      have hxb := le_supportFun2D hKcomp hxK b
      have hdiff : inner ℝ x a - inner ℝ x b ≤ (M : ℝ) * ‖a - b‖ :=
        calc
          inner ℝ x a - inner ℝ x b = inner ℝ x (a - b) := (inner_sub_right x a b).symm
          _ ≤ ‖inner ℝ x (a - b)‖ := le_abs_self _
          _ ≤ ‖x‖ * ‖a - b‖ := norm_inner_le_norm x (a - b)
          _ ≤ (M : ℝ) * ‖a - b‖ := by gcongr
      linarith
    rw [Real.dist_eq, abs_le, dist_eq_norm]
    exact ⟨by have h := hstep v u; rw [norm_sub_rev] at h; linarith, hstep u v⟩
  exact hlip.continuous

private lemma intervalIntegrable_supportFun_smul {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ supportFun2D K (unitVec2D θ) • unitVec2D θ) volume a b :=
  (((continuous_supportFun2D hKne hKcomp).comp continuous_unitVec2D).smul
    continuous_unitVec2D).intervalIntegrable a b

private lemma integral_two_mul_cos_sq :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), 2 * Real.cos θ ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun θ ↦ θ + Real.sin (2 * θ) / 2
  have hderiv : ∀ θ ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (2 * Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 2) (Real.cos (2 * θ) * 2 / 2) θ :=
      ((Real.hasDerivAt_sin (2 * θ)).comp θ h1).div_const 2
    refine ((hasDerivAt_id θ).add h2).congr_deriv ?_
    rw [Real.cos_two_mul]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * Real.cos θ ^ 2).intervalIntegrable _ _)]
  have hsin_pi : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hsin_neg : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  simp only [F, hsin_pi, hsin_neg]; ring

/-- The two-dimensional Euclidean Steiner point `steinerPoint2D K` of a nonempty compact convex
subset `K ⊆ EuclideanSpace ℝ (Fin 2)`, defined by the circular support-function integral
`(1 / π) • ∫_{-π}^{π} h_K(cos θ, sin θ) • (cos θ, sin θ) dθ` (and `0` outside nonempty compact
convex sets). -/
noncomputable def steinerPoint2D (K : Set (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  have := Classical.propDecidable (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K)
  if K.Nonempty ∧ IsCompact K ∧ Convex ℝ K then
    (1 / Real.pi) •
      ∫ θ in (-Real.pi)..Real.pi,
        sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          inner ℝ x (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) '' K) •
        WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  else 0

/-- Definitional expansion of `Metric.steinerPoint2D`. -/
theorem steinerPoint2D_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    steinerPoint2D K =
      let _ := Classical.propDecidable (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K)
      if K.Nonempty ∧ IsCompact K ∧ Convex ℝ K then
        (1 / Real.pi) •
          ∫ θ in (-Real.pi)..Real.pi,
            sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
              inner ℝ x (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) '' K) •
            WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
      else 0 := by
  unfold steinerPoint2D
  rfl

/-- On any nonempty compact convex subset `K ⊆ EuclideanSpace ℝ (Fin 2)`, `steinerPoint2D K` equals
its circular support-function integral. -/
theorem steinerPoint2D_eq_integral {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    steinerPoint2D K =
      (1 / Real.pi) •
        ∫ θ in (-Real.pi)..Real.pi,
          sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
            inner ℝ x (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])) '' K) •
          WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rw [steinerPoint2D_def]
  simp only [hKne, hKcomp, hKconv, and_self, ↓reduceIte]

@[simp, grind =]
theorem steinerPoint2D_empty : steinerPoint2D (∅ : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  rw [steinerPoint2D_def]
  simp only [Set.not_nonempty_empty, false_and, ↓reduceIte]

private lemma inner_steinerPoint2D_le_supportFun2D {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    inner ℝ (steinerPoint2D K) v ≤ supportFun2D K v := by
  obtain ⟨α, rfl⟩ := exists_angle_eq_unitVec2D hv
  have hst : steinerPoint2D K =
      (1 / Real.pi) • ∫ θ in (-Real.pi)..Real.pi, supportFun2D K (unitVec2D θ) • unitVec2D θ :=
    steinerPoint2D_eq_integral hKne hKcomp hKconv
  have hint_vec := intervalIntegrable_supportFun_smul hKne hKcomp (-Real.pi) Real.pi
  have hinner_eq : inner ℝ (steinerPoint2D K) (unitVec2D α) =
      (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi,
        supportFun2D K (unitVec2D θ) * inner ℝ (unitVec2D θ) (unitVec2D α) := by
    rw [hst, real_inner_smul_left]
    congr 1
    have hcomm := (innerSL ℝ (unitVec2D α)).intervalIntegral_comp_comm hint_vec
    rw [real_inner_comm]
    refine hcomm.symm.trans (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (unitVec2D α)]
  let φ : ℝ → ℝ := fun θ ↦ supportFun2D K (unitVec2D θ) * inner ℝ (unitVec2D θ) (unitVec2D α)
  let h₁ : ℝ → ℝ := fun θ ↦ supportFun2D K (unitVec2D (θ + α))
  let h₂ : ℝ → ℝ := fun θ ↦ supportFun2D K (unitVec2D ((Real.pi - θ) + α))
  have hh₁_cont : Continuous h₁ :=
    (continuous_supportFun2D hKne hKcomp).comp
      (continuous_unitVec2D.comp (continuous_id.add continuous_const))
  have hh₂_cont : Continuous h₂ :=
    (continuous_supportFun2D hKne hKcomp).comp
      (continuous_unitVec2D.comp ((continuous_const.sub continuous_id).add continuous_const))
  have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by simp only [φ, unitVec2D_periodic θ]
  have hshift : ∫ θ in (-Real.pi)..Real.pi, φ θ =
      ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), h₁ θ * Real.cos θ := by
    have hper1 : ∫ θ in (-Real.pi)..Real.pi, φ θ =
        ∫ θ in (-(Real.pi / 2) + α)..(3 * Real.pi / 2 + α), φ θ := by
      have h1 : (-Real.pi : ℝ) + 2 * Real.pi = Real.pi := by ring
      have h2 : (-(Real.pi / 2) + α) + 2 * Real.pi = 3 * Real.pi / 2 + α := by ring
      simpa only [h1, h2] using hφ_per.intervalIntegral_add_eq (-Real.pi) (-(Real.pi / 2) + α)
    rw [hper1, ← intervalIntegral.integral_comp_add_right φ α]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [φ, h₁, inner_unitVec2D_add]
  have hsplit : ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), h₁ θ * Real.cos θ =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), h₁ θ * Real.cos θ) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), h₁ θ * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hh₁_cont.mul Real.continuous_cos).intervalIntegrable _ _)
      ((hh₁_cont.mul Real.continuous_cos).intervalIntegrable _ _)).symm
  have hrefl : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), h₁ θ * Real.cos θ =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), -(h₂ θ * Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ h₁ θ * Real.cos θ) Real.pi
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      show Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 by ring] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [h₁, h₂, Real.cos_pi_sub, mul_neg]
  have hcomb : ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), h₁ θ * Real.cos θ =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (h₁ θ - h₂ θ) * Real.cos θ := by
    have hint1 : IntervalIntegrable (fun θ ↦ h₁ θ * Real.cos θ) volume
        (-(Real.pi / 2)) (Real.pi / 2) := (hh₁_cont.mul Real.continuous_cos).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ ↦ -(h₂ θ * Real.cos θ)) volume
        (-(Real.pi / 2)) (Real.pi / 2) :=
      (hh₂_cont.mul Real.continuous_cos).neg.intervalIntegrable _ _
    rw [hsplit, hrefl, ← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hmono : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (h₁ θ - h₂ θ) * Real.cos θ ≤
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        supportFun2D K (unitVec2D α) * (2 * Real.cos θ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((hh₁_cont.sub hh₂_cont).mul Real.continuous_cos).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.mul (Real.continuous_cos.pow 2))).intervalIntegrable
        _ _) fun θ hθ ↦ ?_
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have h2cos_nn : 0 ≤ 2 * Real.cos θ := by linarith
    have hsublin : h₁ θ ≤ h₂ θ + (2 * Real.cos θ) * supportFun2D K (unitVec2D α) :=
      calc
        h₁ θ = supportFun2D K (unitVec2D ((Real.pi - θ) + α) + (2 * Real.cos θ) • unitVec2D α) := by
          simp only [h₁, unitVec2D_add_eq_reflect θ α]
        _ ≤ h₂ θ + supportFun2D K ((2 * Real.cos θ) • unitVec2D α) :=
          supportFun2D_add_le hKne hKcomp _ _
        _ ≤ h₂ θ + (2 * Real.cos θ) * supportFun2D K (unitVec2D α) := by
          gcongr
          exact supportFun2D_smul_le hKne hKcomp h2cos_nn (unitVec2D α)
    have hdiff : h₁ θ - h₂ θ ≤ (2 * Real.cos θ) * supportFun2D K (unitVec2D α) := by linarith
    calc
      (h₁ θ - h₂ θ) * Real.cos θ
        ≤ ((2 * Real.cos θ) * supportFun2D K (unitVec2D α)) * Real.cos θ :=
          mul_le_mul_of_nonneg_right hdiff hcos_nn
      _ = supportFun2D K (unitVec2D α) * (2 * Real.cos θ ^ 2) := by ring
  rw [hinner_eq]
  change (1 / Real.pi) * (∫ θ in (-Real.pi)..Real.pi, φ θ) ≤ supportFun2D K (unitVec2D α)
  rw [hshift, hcomb]
  calc
    (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (h₁ θ - h₂ θ) * Real.cos θ
      ≤ (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          supportFun2D K (unitVec2D α) * (2 * Real.cos θ ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / Real.pi) * (supportFun2D K (unitVec2D α) *
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), 2 * Real.cos θ ^ 2) := by
        rw [intervalIntegral.integral_const_mul]
    _ = supportFun2D K (unitVec2D α) := by
        rw [integral_two_mul_cos_sq]; field_simp [Real.pi_pos.ne']

/-- For every nonempty compact convex subset `K ⊆ EuclideanSpace ℝ (Fin 2)`, its Steiner point
`steinerPoint2D K` belongs to `K`. -/
theorem steinerPoint2D_mem {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    steinerPoint2D K ∈ K := by
  by_contra hnot
  obtain ⟨f, u, hfK, hfp⟩ := geometric_hahn_banach_closed_point hKconv hKcomp.isClosed hnot
  set w : EuclideanSpace ℝ (Fin 2) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  have hfw : ∀ y : EuclideanSpace ℝ (Fin 2), f y = inner ℝ y w := fun y ↦ by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).symm
  have hw_ne : w ≠ 0 := by
    intro hw0
    rcases hKne with ⟨x₀, hx₀⟩
    have h1 := hfK x₀ hx₀
    rw [hfw, hw0, inner_zero_right] at h1
    rw [hfw, hw0, inner_zero_right] at hfp
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set v : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := supportFun2D_attained hKne hKcomp v
  have hlt1 : supportFun2D K v < ‖w‖⁻¹ * u := by
    rw [← hx₀_eq, real_inner_smul_right, ← hfw x₀]
    exact mul_lt_mul_of_pos_left (hfK x₀ hx₀) (inv_pos.mpr hw_pos)
  have hlt2 : ‖w‖⁻¹ * u < inner ℝ (steinerPoint2D K) v := by
    rw [real_inner_smul_right, ← hfw (steinerPoint2D K)]
    exact mul_lt_mul_of_pos_left hfp (inv_pos.mpr hw_pos)
  linarith [inner_steinerPoint2D_le_supportFun2D hKne hKcomp hKconv hv_norm]

@[simp, grind =]
theorem steinerPoint2D_singleton (a : EuclideanSpace ℝ (Fin 2)) : steinerPoint2D {a} = a :=
  Set.mem_singleton_iff.mp
    (steinerPoint2D_mem (Set.singleton_nonempty a) isCompact_singleton (convex_singleton a))

/-- The 2D Euclidean Steiner point `steinerPoint2D` is `2`-Lipschitz with respect to extended
Hausdorff distance on nonempty compact convex subsets of `EuclideanSpace ℝ (Fin 2)`. -/
theorem edist_steinerPoint2D_le {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₁ne : K₁.Nonempty) (hK₁comp : IsCompact K₁) (hK₁conv : Convex ℝ K₁)
    (hK₂ne : K₂.Nonempty) (hK₂comp : IsCompact K₂) (hK₂conv : Convex ℝ K₂) :
    edist (steinerPoint2D K₁) (steinerPoint2D K₂) ≤ 2 * hausdorffEDist K₁ K₂ := by
  rcases eq_or_ne (hausdorffEDist K₁ K₂) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  lift hausdorffEDist K₁ K₂ to ℝ≥0 using hfin with r hr
  have hinc := (hausdorffEDist_le_iff_closedThickening hK₁ne hK₁comp hK₂ne hK₂comp).mp hr.symm.le
  have hsup_diff : ∀ θ : ℝ,
      |supportFun2D K₁ (unitVec2D θ) - supportFun2D K₂ (unitVec2D θ)| ≤ r := by
    intro θ
    have hstep : ∀ {A B : Set (EuclideanSpace ℝ (Fin 2))}, A.Nonempty → IsCompact A →
        IsCompact B → A ⊆ closedThickening B (r : ℝ≥0∞) →
        supportFun2D A (unitVec2D θ) - supportFun2D B (unitVec2D θ) ≤ r := by
      intro A B hAne hAcomp hBcomp hAB
      obtain ⟨x, hxA, hxeq⟩ := supportFun2D_attained hAne hAcomp (unitVec2D θ)
      rcases mem_closedThickening_iff.mp (hAB hxA) with ⟨y, hyB, hxy⟩
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal] at hxy
      have hxy_norm : ‖x - y‖ ≤ (r : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg r)).mp hxy
      have hdiff : inner ℝ x (unitVec2D θ) - inner ℝ y (unitVec2D θ) ≤ (r : ℝ) :=
        calc
          inner ℝ x (unitVec2D θ) - inner ℝ y (unitVec2D θ)
            = inner ℝ (x - y) (unitVec2D θ) := (inner_sub_left x y _).symm
          _ ≤ ‖inner ℝ (x - y) (unitVec2D θ)‖ := le_abs_self _
          _ ≤ ‖x - y‖ * ‖unitVec2D θ‖ := norm_inner_le_norm _ _
          _ = ‖x - y‖ := by rw [norm_unitVec2D, mul_one]
          _ ≤ (r : ℝ) := hxy_norm
      linarith [le_supportFun2D hBcomp hyB (unitVec2D θ)]
    rw [abs_le]
    exact ⟨by linarith [hstep hK₂ne hK₂comp hK₁comp hinc.2],
      hstep hK₁ne hK₁comp hK₂comp hinc.1⟩
  have hsub_eq : steinerPoint2D K₁ - steinerPoint2D K₂ =
      (1 / Real.pi) • ∫ θ in (-Real.pi)..Real.pi,
        (supportFun2D K₁ (unitVec2D θ) - supportFun2D K₂ (unitVec2D θ)) • unitVec2D θ := by
    rw [steinerPoint2D_eq_integral hK₁ne hK₁comp hK₁conv,
      steinerPoint2D_eq_integral hK₂ne hK₂comp hK₂conv, ← smul_sub]
    congr 1
    change (∫ θ in (-Real.pi)..Real.pi, supportFun2D K₁ (unitVec2D θ) • unitVec2D θ) -
        (∫ θ in (-Real.pi)..Real.pi, supportFun2D K₂ (unitVec2D θ) • unitVec2D θ) = _
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_supportFun_smul hK₁ne hK₁comp (-Real.pi) Real.pi)
      (intervalIntegrable_supportFun_smul hK₂ne hK₂comp (-Real.pi) Real.pi)]
    exact intervalIntegral.integral_congr fun θ _ ↦ (sub_smul _ _ _).symm
  have hnorm_int : ‖∫ θ in (-Real.pi)..Real.pi,
      (supportFun2D K₁ (unitVec2D θ) - supportFun2D K₂ (unitVec2D θ)) • unitVec2D θ‖ ≤
      (r : ℝ) * |Real.pi - (-Real.pi)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, norm_unitVec2D, mul_one]; exact hsup_diff θ
  have habs_pi : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
  have hnorm_le : ‖steinerPoint2D K₁ - steinerPoint2D K₂‖ ≤ 2 * (r : ℝ) := by
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      1 / Real.pi * ‖∫ θ in (-Real.pi)..Real.pi,
          (supportFun2D K₁ (unitVec2D θ) - supportFun2D K₂ (unitVec2D θ)) • unitVec2D θ‖
        ≤ 1 / Real.pi * ((r : ℝ) * |Real.pi - (-Real.pi)|) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = 1 / Real.pi * ((r : ℝ) * (2 * Real.pi)) := by rw [habs_pi]
      _ = 2 * (r : ℝ) := by field_simp [Real.pi_pos.ne']
  calc
    edist (steinerPoint2D K₁) (steinerPoint2D K₂)
      = ENNReal.ofReal ‖steinerPoint2D K₁ - steinerPoint2D K₂‖ := by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (2 * (r : ℝ)) := ENNReal.ofReal_le_ofReal hnorm_le
    _ = 2 * (r : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

/-- Real-valued corollary: `steinerPoint2D` is `2`-Lipschitz with respect to `Metric.hausdorffDist`
on nonempty compact convex subsets of `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_steinerPoint2D_le {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₁ne : K₁.Nonempty) (hK₁comp : IsCompact K₁) (hK₁conv : Convex ℝ K₁)
    (hK₂ne : K₂.Nonempty) (hK₂comp : IsCompact K₂) (hK₂conv : Convex ℝ K₂) :
    dist (steinerPoint2D K₁) (steinerPoint2D K₂) ≤ 2 * hausdorffDist K₁ K₂ := by
  have hfin : hausdorffEDist K₁ K₂ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hK₁ne hK₂ne hK₁comp.isBounded hK₂comp.isBounded
  have h2fin : 2 * hausdorffEDist K₁ K₂ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hfin
  rw [dist_edist]
  calc
    (edist (steinerPoint2D K₁) (steinerPoint2D K₂)).toReal
      ≤ (2 * hausdorffEDist K₁ K₂).toReal :=
        ENNReal.toReal_mono h2fin
          (edist_steinerPoint2D_le hK₁ne hK₁comp hK₁conv hK₂ne hK₂comp hK₂conv)
    _ = 2 * hausdorffDist K₁ K₂ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]; rfl

/-- Standard Lean axioms `4`-Hausdorff-Lipschitz selector on `compactConvexDimLe 2 X` for every real
  normed
vector space `X` of dimension at most `2`, obtained via `segmentMidpoint` when `finrank ≤ 1` and
via an Auerbach-basis isomorphism to `EuclideanSpace ℝ (Fin 2)` composed with `steinerPoint2D` when
`finrank = 2`. -/
theorem exists_lipschitz_selector_of_finrank_le_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X ≤ 2) :
    ∃ st : Set X → X, (∀ K ∈ compactConvexDimLe 2 X, st K ∈ K) ∧
      ∀ K₁ ∈ compactConvexDimLe 2 X, ∀ K₂ ∈ compactConvexDimLe 2 X,
        edist (st K₁) (st K₂) ≤ 4 * hausdorffEDist K₁ K₂ := by
  by_cases hdim1 : Module.finrank ℝ X ≤ 1
  · refine ⟨segmentMidpoint, fun K hK ↦
      segmentMidpoint_mem (mem_compactConvexDimLe_of_finrank_le hdim1 hK.1 hK.2.1 hK.2.2.1),
      fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    have h1 := mem_compactConvexDimLe_of_finrank_le hdim1 hK₁.1 hK₁.2.1 hK₁.2.2.1
    have h2 := mem_compactConvexDimLe_of_finrank_le hdim1 hK₂.1 hK₂.2.1 hK₂.2.2.1
    calc
      edist (segmentMidpoint K₁) (segmentMidpoint K₂)
        ≤ 1 * hausdorffEDist K₁ K₂ := by
          rw [one_mul]; exact edist_segmentMidpoint_le_hausdorffEDist h1 h2
      _ ≤ 4 * hausdorffEDist K₁ K₂ := by gcongr; norm_num
  · have hdim2 : Module.finrank ℝ X = 2 := by omega
    obtain ⟨b₀, hb₀⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := ℝ) (E := X)
    let eFin : Fin (Module.finrank ℝ X) ≃ Fin 2 := finCongr hdim2
    let b : Module.Basis (Fin 2) ℝ X := b₀.reindex eFin
    have hb : b.IsAuerbach := by
      rw [Module.Basis.isAuerbach_iff]
      refine ⟨fun i ↦ by simpa [b, Module.Basis.reindex_apply] using hb₀.norm_apply (eFin.symm i),
        fun i ↦ ?_⟩
      have hcoord : (b.coord i).toContinuousLinearMap =
          (b₀.coord (eFin.symm i)).toContinuousLinearMap := by
        ext x; simp [b, Module.Basis.coord_apply]
      rw [hcoord]; exact hb₀.norm_coord (eFin.symm i)
    let T : X ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv
    have hT_norm : ∀ x : X, ‖T x‖ ≤ Real.sqrt 2 * ‖x‖ := fun x ↦ by
      have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
        have h0 : ‖T x 0‖ ≤ ‖x‖ := hb.norm_repr_le x 0
        have h1 : ‖T x 1‖ ≤ ‖x‖ := hb.norm_repr_le x 1
        nlinarith [norm_nonneg (T x 0), norm_nonneg (T x 1), norm_nonneg x]
      have hnn : 0 ≤ Real.sqrt 2 * ‖x‖ := by positivity
      nlinarith [norm_nonneg (T x)]
    have hTsymm_norm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖T.symm y‖ ≤ Real.sqrt 2 * ‖y‖ := fun y ↦ by
      set x : X := T.symm y
      have hrepr : ∀ i : Fin 2, b.repr x i = y i := fun i ↦
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (T.apply_symm_apply y)
      have hsum : ‖x‖ ≤ |y 0| + |y 1| := by
        have h := hb.norm_le_sum_norm_repr x
        rw [Fin.sum_univ_two] at h
        simpa [hrepr, Real.norm_eq_abs] using h
      have hsq : (|y 0| + |y 1|) ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (|y 0| - |y 1|), sq_abs (y 0), sq_abs (y 1)]
      have hnn : 0 ≤ Real.sqrt 2 * ‖y‖ := by positivity
      nlinarith [norm_nonneg x, abs_nonneg (y 0), abs_nonneg (y 1)]
    set c : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
    have hc_coe : (c : ℝ) = Real.sqrt 2 := rfl
    have hT_lip : LipschitzWith c T := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [hc_coe, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hT_norm (x₁ - x₂)
    have hTsymm_lip : LipschitzWith c T.symm := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [hc_coe, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hTsymm_norm (y₁ - y₂)
    refine ⟨fun K ↦ T.symm (steinerPoint2D (T '' K)), fun K hK ↦ ?_, fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    · dsimp only
      rcases steinerPoint2D_mem (hK.1.image T) (hK.2.1.image T.continuous)
        (hK.2.2.1.linear_image T.toLinearMap) with ⟨x, hx, hx_eq⟩
      rw [← hx_eq, T.symm_apply_apply]; exact hx
    · have hst := edist_steinerPoint2D_le (hK₁.1.image T) (hK₁.2.1.image T.continuous)
        (hK₁.2.2.1.linear_image T.toLinearMap) (hK₂.1.image T) (hK₂.2.1.image T.continuous)
        (hK₂.2.2.1.linear_image T.toLinearMap)
      have hc2' : c * c = 2 := by
        ext
        exact Real.mul_self_sqrt (by norm_num)
      have hc2 : (c : ℝ≥0∞) * (c : ℝ≥0∞) = 2 := by
        rw [← ENNReal.coe_mul, hc2']; norm_cast
      calc
        edist (T.symm (steinerPoint2D (T '' K₁))) (T.symm (steinerPoint2D (T '' K₂)))
          ≤ (c : ℝ≥0∞) * edist (steinerPoint2D (T '' K₁)) (steinerPoint2D (T '' K₂)) :=
            hTsymm_lip _ _
        _ ≤ (c : ℝ≥0∞) * (2 * hausdorffEDist (T '' K₁) (T '' K₂)) := by gcongr
        _ ≤ (c : ℝ≥0∞) * (2 * ((c : ℝ≥0∞) * hausdorffEDist K₁ K₂)) := by
            gcongr
            exact hT_lip.hausdorffEDist_image_le_of_nonempty hK₁.1 hK₂.1
        _ = (2 * ((c : ℝ≥0∞) * (c : ℝ≥0∞))) * hausdorffEDist K₁ K₂ := by ring
        _ = 4 * hausdorffEDist K₁ K₂ := by rw [hc2]; norm_num

/-- Standard Lean axioms `2`-Hausdorff-Lipschitz selector on `compactConvexDimLe 2 X` for every real
  inner
product space `X` of dimension at most `2`. -/
theorem exists_lipschitz_selector_innerProductSpace_of_finrank_le_two {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) :
    ∃ st : Set X → X, (∀ K ∈ compactConvexDimLe 2 X, st K ∈ K) ∧
      ∀ K₁ ∈ compactConvexDimLe 2 X, ∀ K₂ ∈ compactConvexDimLe 2 X,
        edist (st K₁) (st K₂) ≤ 2 * hausdorffEDist K₁ K₂ := by
  by_cases hdim1 : Module.finrank ℝ X ≤ 1
  · refine ⟨segmentMidpoint, fun K hK ↦
      segmentMidpoint_mem (mem_compactConvexDimLe_of_finrank_le hdim1 hK.1 hK.2.1 hK.2.2.1),
      fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    have h1 := mem_compactConvexDimLe_of_finrank_le hdim1 hK₁.1 hK₁.2.1 hK₁.2.2.1
    have h2 := mem_compactConvexDimLe_of_finrank_le hdim1 hK₂.1 hK₂.2.1 hK₂.2.2.1
    calc
      edist (segmentMidpoint K₁) (segmentMidpoint K₂)
        ≤ 1 * hausdorffEDist K₁ K₂ := by
          rw [one_mul]; exact edist_segmentMidpoint_le_hausdorffEDist h1 h2
      _ ≤ 2 * hausdorffEDist K₁ K₂ := by gcongr; norm_num
  · have hdim2 : Module.finrank ℝ X = 2 := by omega
    let U : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((stdOrthonormalBasis ℝ X).reindex (finCongr hdim2)).repr
    refine ⟨fun K ↦ U.symm (steinerPoint2D (U '' K)), fun K hK ↦ ?_, fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    · dsimp only
      rcases steinerPoint2D_mem (hK.1.image U) (hK.2.1.image U.continuous)
        (hK.2.2.1.linear_image U.toLinearMap) with ⟨x, hx, hx_eq⟩
      rw [← hx_eq, U.symm_apply_apply]; exact hx
    · dsimp only
      rw [U.symm.isometry.edist_eq]
      calc
        edist (steinerPoint2D (U '' K₁)) (steinerPoint2D (U '' K₂))
          ≤ 2 * hausdorffEDist (U '' K₁) (U '' K₂) :=
            edist_steinerPoint2D_le (hK₁.1.image U) (hK₁.2.1.image U.continuous)
              (hK₁.2.2.1.linear_image U.toLinearMap) (hK₂.1.image U)
              (hK₂.2.1.image U.continuous) (hK₂.2.2.1.linear_image U.toLinearMap)
        _ = 2 * hausdorffEDist K₁ K₂ := by rw [hausdorffEDist_image U.isometry]

/-- Standard Lean axioms selection theorem for `γ`-cores in any real normed vector space `X` of
  dimension at
most `2`, with quantitative Lipschitz constant `4 * γ`. -/
theorem exists_lipschitzSelection_of_isGammaCore_finrank_le_two {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {γ : ℝ≥0} {F G : M → Set X}
    (hcore : IsGammaCore 2 γ F G) : HasLipschitzSelection F (4 * γ) := by
  obtain ⟨st, hst_mem, hst_lip⟩ := exists_lipschitz_selector_of_finrank_le_two hdim
  obtain ⟨-, hG_mem, hGF, hG_lip⟩ := hcore
  refine ⟨fun x ↦ st (G x), fun x ↦ hGF x (hst_mem _ (hG_mem x)), fun x y ↦ ?_⟩
  calc
    edist (st (G x)) (st (G y))
      ≤ 4 * hausdorffEDist (G x) (G y) := hst_lip _ (hG_mem x) _ (hG_mem y)
    _ ≤ 4 * ((γ : ℝ≥0∞) * edist x y) := by gcongr; exact hG_lip x y
    _ = ((4 * γ : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; rw [mul_assoc]

/-- Standard Lean axioms selection theorem for `γ`-cores in any real inner product space `X` of
  dimension at
most `2`, with improved Euclidean Steiner Lipschitz constant `2 * γ`. -/
theorem exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {γ : ℝ≥0} {F G : M → Set X}
    (hcore : IsGammaCore 2 γ F G) : HasLipschitzSelection F (2 * γ) := by
  obtain ⟨st, hst_mem, hst_lip⟩ :=
    exists_lipschitz_selector_innerProductSpace_of_finrank_le_two hdim
  obtain ⟨-, hG_mem, hGF, hG_lip⟩ := hcore
  refine ⟨fun x ↦ st (G x), fun x ↦ hGF x (hst_mem _ (hG_mem x)), fun x y ↦ ?_⟩
  calc
    edist (st (G x)) (st (G y))
      ≤ 2 * hausdorffEDist (G x) (G y) := hst_lip _ (hG_mem x) _ (hG_mem y)
    _ ≤ 2 * ((γ : ℝ≥0∞) * edist x y) := by gcongr; exact hG_lip x y
    _ = ((2 * γ : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; rw [mul_assoc]

/-- Specialization of `exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two`
to `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_lipschitzSelection_of_isGammaCore_euclideanSpace_fin_two {M : Type*}
    [PseudoEMetricSpace M] {γ : ℝ≥0} {F G : M → Set (EuclideanSpace ℝ (Fin 2))}
    (hcore : IsGammaCore 2 γ F G) : HasLipschitzSelection F (2 * γ) :=
  exists_lipschitzSelection_of_isGammaCore_innerProductSpace_finrank_le_two
    (by rw [finrank_euclideanSpace_fin]) hcore

end SteinerPoint2D

/-! ### 3. Sharpness of the finiteness number `N(1, ℝ²) = 4` -/

section HellyTriangleSharpness

@[instance_reducible]
private noncomputable def finFourPseudoEMetric (ε : ℝ) : PseudoEMetricSpace (Fin 4) where
  edist i j := if (i.val < 2 ↔ j.val < 2) then 0 else ENNReal.ofReal ε
  edist_self i := by simp
  edist_comm i j := by simp [iff_comm]
  edist_triangle i j k := by
    by_cases hik : i.val < 2 ↔ k.val < 2
    · simp only [hik, ↓reduceIte, zero_le]
    · by_cases hij : i.val < 2 ↔ j.val < 2
      · have hjk : ¬(j.val < 2 ↔ k.val < 2) := fun h ↦ hik (hij.trans h)
        simp only [hij, hjk, ↓reduceIte, zero_add, le_rfl]
      · simp only [hik, hij, ↓reduceIte]
        exact le_self_add

private noncomputable def hellyFourMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e₀ e₁ : E) (ε : ℝ) : Fin 4 → Set E
  | ⟨0, _⟩ => segment ℝ 0 (e₀ + ε • e₁)
  | ⟨1, _⟩ => segment ℝ 0 (e₀ + (-ε) • e₁)
  | ⟨2, _⟩ => segment ℝ e₀ (ε • e₁)
  | ⟨3, _⟩ => segment ℝ e₀ ((-ε) • e₁)

private lemma hellyFour_properties {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (hli : ∀ a b : ℝ, a • e₀ + b • e₁ = 0 → a = 0 ∧ b = 0) {ε : ℝ} (hε : 0 < ε) :
    (∀ i, hellyFourMap e₀ e₁ ε i ∈ compactConvexDimLe 1 E) ∧
    @HasFinsetLipschitzSelection (Fin 4) E (finFourPseudoEMetric ε) _
      (hellyFourMap e₀ e₁ ε) 3 1 ∧
    ∀ (γ : ℝ≥0) (f : Fin 4 → E),
      @IsLipschitzSelection (Fin 4) E (finFourPseudoEMetric ε) _
        (hellyFourMap e₀ e₁ ε) γ f → (1 : ℝ) / ε ≤ (γ : ℝ) := by
  let _ : PseudoEMetricSpace (Fin 4) := finFourPseudoEMetric ε
  have hmem : ∀ i, hellyFourMap e₀ e₁ ε i ∈ compactConvexDimLe 1 E := fun i ↦ by
    fin_cases i <;> exact segment_mem_compactConvexDimLe_one _ _
  have hfin : HasFinsetLipschitzSelection (hellyFourMap e₀ e₁ ε) 3 1 := by
    intro S hS
    have hnot : ∃ k : Fin 4, k ∉ S := by
      by_contra! hall
      have hcard : S.card = 4 := by rw [Finset.eq_univ_iff_forall.mpr hall]; decide
      omega
    rcases hnot with ⟨k, hk⟩
    have htwo : ∀ (p q : E), ‖p - q‖ = ε →
        (∀ i ∈ S, (if i.val < 2 then p else q) ∈ hellyFourMap e₀ e₁ ε i) →
        ∃ f : S → E, (∀ x : S, f x ∈ hellyFourMap e₀ e₁ ε x.val) ∧ LipschitzWith 1 f := by
      intro p q hpq hsel
      refine ⟨fun s ↦ if s.val.val < 2 then p else q, fun s ↦ hsel s.val s.property, fun s t ↦ ?_⟩
      change edist (if s.val.val < 2 then p else q) (if t.val.val < 2 then p else q) ≤
        (1 : ℝ≥0∞) * (if (s.val.val < 2 ↔ t.val.val < 2) then 0 else ENNReal.ofReal ε)
      by_cases hs2 : s.val.val < 2 <;> by_cases ht2 : t.val.val < 2
      · simp only [hs2, ht2, ↓reduceIte, edist_self, mul_zero, le_rfl]
      · simp only [hs2, ht2, iff_false, not_true_eq_false, ↓reduceIte, one_mul,
          edist_dist, dist_eq_norm, hpq, le_rfl]
      · simp only [hs2, ht2, false_iff, not_true_eq_false, ↓reduceIte, one_mul,
          edist_dist, dist_eq_norm, norm_sub_rev, hpq, le_rfl]
      · simp only [hs2, ht2, ↓reduceIte, edist_self, mul_zero, le_rfl]
    have hnsmul : ∀ s : ℝ, |s| = ε → ‖s • e₁‖ = ε := fun s hs ↦ by
      rw [norm_smul, Real.norm_eq_abs, hs, he₁, mul_one]
    fin_cases k <;> dsimp only at hk
    · refine htwo (e₀ + (-ε) • e₁) e₀ (by
        rw [add_sub_cancel_left]; exact hnsmul (-ε) (by rw [abs_neg, abs_of_pos hε])) fun i hi ↦ ?_
      fin_cases i
      · exact absurd hi hk
      · simpa [hellyFourMap] using right_mem_segment ℝ 0 (e₀ + (-ε) • e₁)
      · simpa [hellyFourMap] using left_mem_segment ℝ e₀ (ε • e₁)
      · simpa [hellyFourMap] using left_mem_segment ℝ e₀ ((-ε) • e₁)
    · refine htwo (e₀ + ε • e₁) e₀ (by
        rw [add_sub_cancel_left]; exact hnsmul ε (abs_of_pos hε)) fun i hi ↦ ?_
      fin_cases i
      · simpa [hellyFourMap] using right_mem_segment ℝ 0 (e₀ + ε • e₁)
      · exact absurd hi hk
      · simpa [hellyFourMap] using left_mem_segment ℝ e₀ (ε • e₁)
      · simpa [hellyFourMap] using left_mem_segment ℝ e₀ ((-ε) • e₁)
    · refine htwo 0 ((-ε) • e₁) (by
        rw [zero_sub, neg_smul, neg_neg]; exact hnsmul ε (abs_of_pos hε)) fun i hi ↦ ?_
      fin_cases i
      · simpa [hellyFourMap] using left_mem_segment ℝ 0 (e₀ + ε • e₁)
      · simpa [hellyFourMap] using left_mem_segment ℝ 0 (e₀ + (-ε) • e₁)
      · exact absurd hi hk
      · simpa [hellyFourMap] using right_mem_segment ℝ e₀ ((-ε) • e₁)
    · refine htwo 0 (ε • e₁) (by
        rw [zero_sub, norm_neg]; exact hnsmul ε (abs_of_pos hε)) fun i hi ↦ ?_
      fin_cases i
      · simpa [hellyFourMap] using left_mem_segment ℝ 0 (e₀ + ε • e₁)
      · simpa [hellyFourMap] using left_mem_segment ℝ 0 (e₀ + (-ε) • e₁)
      · simpa [hellyFourMap] using right_mem_segment ℝ e₀ (ε • e₁)
      · exact absurd hi hk
  have hlow : ∀ (γ : ℝ≥0) (f : Fin 4 → E),
      IsLipschitzSelection (hellyFourMap e₀ e₁ ε) γ f → (1 : ℝ) / ε ≤ (γ : ℝ) := by
    intro γ f ⟨hf_mem, hf_lip⟩
    have hf01 : f 0 = f 1 := by
      have h := hf_lip 0 1
      change edist (f 0) (f 1) ≤ (γ : ℝ≥0∞) *
        (if ((0 : Fin 4).val < 2 ↔ (1 : Fin 4).val < 2) then 0 else ENNReal.ofReal ε) at h
      simpa using h
    have hf23 : f 2 = f 3 := by
      have h := hf_lip 2 3
      change edist (f 2) (f 3) ≤ (γ : ℝ≥0∞) *
        (if ((2 : Fin 4).val < 2 ↔ (3 : Fin 4).val < 2) then 0 else ENNReal.ofReal ε) at h
      simpa using h
    have hf0_eq : f 0 = 0 := by
      have h0 := hf_mem 0; have h1 := hf01 ▸ hf_mem 1
      dsimp only [hellyFourMap] at h0 h1
      rw [segment_eq_image] at h0 h1
      rcases h0 with ⟨t, ⟨ht0, _⟩, ht_eq⟩; rcases h1 with ⟨s, ⟨hs0, _⟩, hs_eq⟩
      dsimp only at ht_eq hs_eq
      have heq : (t - s) • e₀ + ((t + s) * ε) • e₁ = 0 := by
        rw [smul_zero, zero_add] at ht_eq hs_eq
        have hts : t • (e₀ + ε • e₁) - s • (e₀ + (-ε) • e₁) = 0 := by rw [ht_eq, hs_eq, sub_self]
        rw [← hts, smul_add, smul_add, smul_smul, smul_smul, sub_smul, add_mul, add_smul]
        simp only [neg_smul, mul_neg]; abel
      have hcoef := hli (t - s) ((t + s) * ε) heq
      have ht_zero : t = 0 := by nlinarith
      rw [← ht_eq, ht_zero]; simp
    have hf2_eq : f 2 = e₀ := by
      have h2 := hf_mem 2; have h3 := hf23 ▸ hf_mem 3
      dsimp only [hellyFourMap] at h2 h3
      rw [segment_eq_image] at h2 h3
      rcases h2 with ⟨t, ⟨ht0, _⟩, ht_eq⟩; rcases h3 with ⟨s, ⟨hs0, _⟩, hs_eq⟩
      dsimp only at ht_eq hs_eq
      have heq : (s - t) • e₀ + ((t + s) * ε) • e₁ = 0 := by
        have hts : ((1 - t) • e₀ + t • (ε • e₁)) - ((1 - s) • e₀ + s • ((-ε) • e₁)) = 0 := by
          rw [ht_eq, hs_eq, sub_self]
        rw [← hts, smul_smul, smul_smul, sub_smul, sub_smul, sub_smul, add_mul, add_smul]
        simp only [mul_neg, neg_smul, one_smul]; abel
      have hcoef := hli (s - t) ((t + s) * ε) heq
      have ht_zero : t = 0 := by nlinarith
      rw [← ht_eq, ht_zero]; simp
    have hlip02 := hf_lip 0 2
    change edist (f 0) (f 2) ≤ (γ : ℝ≥0∞) *
      (if ((0 : Fin 4).val < 2 ↔ (2 : Fin 4).val < 2) then 0 else ENNReal.ofReal ε) at hlip02
    simp only [Fin.val_zero, Fin.val_two, Nat.zero_lt_two, lt_self_iff_false, iff_false,
      not_true_eq_false, ↓reduceIte] at hlip02
    rw [hf0_eq, hf2_eq, edist_dist, dist_eq_norm, zero_sub, norm_neg, he₀,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg γ),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg γ) hε.le)] at hlip02
    exact (div_le_iff₀ hε).mpr hlip02
  exact ⟨hmem, hfin, hlow⟩

/-- Quantitative sharpness of `N(1, ℝ²) = 4` in `EuclideanSpace ℝ (Fin 2)`: for every `0 < ε`,
there exist a pseudometric on `Fin 4` and a segment-valued family admitting `1`-Lipschitz
selections on all `3`-point subsets while forcing every global `γ`-Lipschitz selection to satisfy
`1 / ε ≤ γ`. -/
theorem exists_fin_four_segment_three_point_selection_euclidean {ε : ℝ} (hε : 0 < ε) :
    ∃ (inst : PseudoEMetricSpace (Fin 4)) (F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, F i ∈ compactConvexDimLe 1 (EuclideanSpace ℝ (Fin 2))) ∧
      @HasFinsetLipschitzSelection (Fin 4) (EuclideanSpace ℝ (Fin 2)) inst _ F 3 1 ∧
      ∀ (γ : ℝ≥0) (f : Fin 4 → EuclideanSpace ℝ (Fin 2)),
        @IsLipschitzSelection (Fin 4) (EuclideanSpace ℝ (Fin 2)) inst _ F γ f →
        (1 : ℝ) / ε ≤ (γ : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hli : ∀ a b : ℝ, a • e₀ + b • e₁ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have h0 : a = 0 := by simpa [e₀, e₁] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab
    have h1 : b = 0 := by simpa [e₀, e₁] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hab
    exact ⟨h0, h1⟩
  exact ⟨finFourPseudoEMetric ε, hellyFourMap e₀ e₁ ε, hellyFour_properties he₀ he₁ hli hε⟩

/-- Quantitative sharpness of `N(1, ℝ²) = 4` in `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`: for every `0 < ε`,
there exist a pseudometric on `Fin 4` and a segment-valued family admitting `1`-Lipschitz
selections on all `3`-point subsets while forcing every global `γ`-Lipschitz selection to satisfy
`1 / ε ≤ γ`. -/
theorem exists_fin_four_segment_three_point_selection_piLp_top {ε : ℝ} (hε : 0 < ε) :
    ∃ (inst : PseudoEMetricSpace (Fin 4)) (F : Fin 4 → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))),
      (∀ i, F i ∈ compactConvexDimLe 1 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) ∧
      @HasFinsetLipschitzSelection (Fin 4) (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) inst _ F 3 1 ∧
      ∀ (γ : ℝ≥0) (f : Fin 4 → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
        @IsLipschitzSelection (Fin 4) (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) inst _ F γ f →
        (1 : ℝ) / ε ≤ (γ : ℝ) := by
  let e₀ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 0]
  let e₁ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![0, 1]
  have he₀ : ‖e₀‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [e₀])
      (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [e₀]))
  have he₁ : ‖e₁‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [e₁])
      (le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp [e₁]))
  have hli : ∀ a b : ℝ, a • e₀ + b • e₁ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have h0 : a = 0 := by
      simpa [e₀, e₁] using congrArg (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ z 0) hab
    have h1 : b = 0 := by
      simpa [e₀, e₁] using congrArg (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ z 1) hab
    exact ⟨h0, h1⟩
  exact ⟨finFourPseudoEMetric ε, hellyFourMap e₀ e₁ ε, hellyFour_properties he₀ he₁ hli hε⟩

@[instance_reducible]
private noncomputable def natFinFourPseudoEMetric : PseudoEMetricSpace (ℕ × Fin 4) where
  edist x y :=
    if x.1 = y.1 then
      @edist (Fin 4) (finFourPseudoEMetric ((x.1 + 1 : ℝ)⁻¹)).toEDist x.2 y.2
    else ⊤
  edist_self x := by
    simp only [↓reduceIte]
    exact (finFourPseudoEMetric ((x.1 + 1 : ℝ)⁻¹)).edist_self x.2
  edist_comm := fun ⟨n, i⟩ ⟨m, j⟩ ↦ by
    by_cases h : n = m
    · subst h
      simp only [↓reduceIte]
      exact (finFourPseudoEMetric ((n + 1 : ℝ)⁻¹)).edist_comm i j
    · have h' : m ≠ n := Ne.symm h
      simp only [h, h', ↓reduceIte]
  edist_triangle := fun ⟨n, i⟩ ⟨m, j⟩ ⟨k, l⟩ ↦ by
    by_cases hnm : n = m
    · subst hnm
      by_cases hnk : n = k
      · subst hnk
        simp only [↓reduceIte]
        exact (finFourPseudoEMetric ((n + 1 : ℝ)⁻¹)).edist_triangle i j l
      · simp only [hnk, ↓reduceIte, add_top, le_top]
    · simp only [hnm, ↓reduceIte, top_add, le_top]

/-- Qualitative sharpness of `N(1, ℝ²) = 4` in `EuclideanSpace ℝ (Fin 2)`: on the extended
pseudometric disjoint union `ℕ × Fin 4` with block scale `ε_n = (n + 1)⁻¹` and infinite inter-block
distance, there exists a segment-valued family admitting `1`-Lipschitz selections on every
`3`-point subset yet admitting no global Lipschitz selection of any finite constant `γ : ℝ≥0`. -/
theorem exists_segment_three_point_selection_no_lipschitzSelection_euclidean :
    ∃ (inst : PseudoEMetricSpace (ℕ × Fin 4))
      (F : ℕ × Fin 4 → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ x, F x ∈ compactConvexDimLe 1 (EuclideanSpace ℝ (Fin 2))) ∧
      @HasFinsetLipschitzSelection (ℕ × Fin 4) (EuclideanSpace ℝ (Fin 2)) inst _ F 3 1 ∧
      ¬ ∃ γ : ℝ≥0, @HasLipschitzSelection (ℕ × Fin 4) (EuclideanSpace ℝ (Fin 2)) inst _ F γ := by
  let _ : PseudoEMetricSpace (ℕ × Fin 4) := natFinFourPseudoEMetric
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hli : ∀ a b : ℝ, a • e₀ + b • e₁ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have h0 : a = 0 := by simpa [e₀, e₁] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hab
    have h1 : b = 0 := by simpa [e₀, e₁] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hab
    exact ⟨h0, h1⟩
  let F : ℕ × Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ hellyFourMap e₀ e₁ ((p.1 + 1 : ℝ)⁻¹) p.2
  have hprop : ∀ n : ℕ,
      (∀ i, hellyFourMap e₀ e₁ ((n + 1 : ℝ)⁻¹) i ∈
        compactConvexDimLe 1 (EuclideanSpace ℝ (Fin 2))) ∧
      @HasFinsetLipschitzSelection (Fin 4) (EuclideanSpace ℝ (Fin 2))
        (finFourPseudoEMetric ((n + 1 : ℝ)⁻¹)) _ (hellyFourMap e₀ e₁ ((n + 1 : ℝ)⁻¹)) 3 1 ∧
      ∀ (γ : ℝ≥0) (f : Fin 4 → EuclideanSpace ℝ (Fin 2)),
        @IsLipschitzSelection (Fin 4) (EuclideanSpace ℝ (Fin 2))
          (finFourPseudoEMetric ((n + 1 : ℝ)⁻¹)) _ (hellyFourMap e₀ e₁ ((n + 1 : ℝ)⁻¹)) γ f →
          (1 : ℝ) / ((n + 1 : ℝ)⁻¹) ≤ (γ : ℝ) := fun n ↦
    hellyFour_properties he₀ he₁ hli (inv_pos.mpr (by positivity))
  refine ⟨natFinFourPseudoEMetric, F, fun p ↦ (hprop p.1).1 p.2, ?_, ?_⟩
  · intro S hS
    let block : ℕ → Finset (Fin 4) := fun n ↦ (S.filter (fun p ↦ p.1 = n)).image Prod.snd
    have hcard : ∀ n : ℕ, (block n).card ≤ 3 := fun n ↦
      (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hS
    choose fn hfn_mem hfn_lip using fun n ↦ (hprop n).2.1 (block n) (hcard n)
    have hmem_block : ∀ s : S, s.val.2 ∈ block s.val.1 := fun s ↦
      Finset.mem_image.mpr ⟨s.val, Finset.mem_filter.mpr ⟨s.property, rfl⟩, rfl⟩
    refine ⟨fun s ↦ fn s.val.1 ⟨s.val.2, hmem_block s⟩,
      fun s ↦ hfn_mem s.val.1 ⟨s.val.2, hmem_block s⟩, fun s t ↦ ?_⟩
    by_cases hst : s.val.1 = t.val.1
    · rcases s with ⟨⟨n, i⟩, hs⟩; rcases t with ⟨⟨m, j⟩, ht⟩
      dsimp only at hst; subst hst
      have hstep := hfn_lip n ⟨i, hmem_block ⟨(n, i), hs⟩⟩ ⟨j, hmem_block ⟨(n, j), ht⟩⟩
      change edist (fn n ⟨i, hmem_block ⟨(n, i), hs⟩⟩) (fn n ⟨j, hmem_block ⟨(n, j), ht⟩⟩) ≤
        ((1 : ℝ≥0) : ℝ≥0∞) * (if n = n then
          @edist (Fin 4) (finFourPseudoEMetric ((n + 1 : ℝ)⁻¹)).toEDist i j else ⊤)
      simpa only [↓reduceIte, Subtype.edist_eq] using hstep
    · change edist _ _ ≤ (1 : ℝ≥0∞) * (if s.val.1 = t.val.1 then _ else ⊤)
      simp only [hst, ↓reduceIte, one_mul, le_top]
  · rintro ⟨γ, f, hf_mem, hf_lip⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (γ : ℝ)
    have hblock_sel : @IsLipschitzSelection (Fin 4) (EuclideanSpace ℝ (Fin 2))
        (finFourPseudoEMetric ((n + 1 : ℝ)⁻¹)) _
        (hellyFourMap e₀ e₁ ((n + 1 : ℝ)⁻¹)) γ (fun i ↦ f (n, i)) := by
      refine ⟨fun i ↦ hf_mem (n, i), fun i j ↦ ?_⟩
      have h := hf_lip (n, i) (n, j)
      change edist (f (n, i)) (f (n, j)) ≤ (γ : ℝ≥0∞) * (if n = n then
        @edist (Fin 4) (finFourPseudoEMetric ((n + 1 : ℝ)⁻¹)).toEDist i j else ⊤) at h
      simpa only [↓reduceIte] using h
    have hlow := (hprop n).2.2 γ (fun i ↦ f (n, i)) hblock_sel
    rw [one_div, inv_inv] at hlow
    linarith

end HellyTriangleSharpness

end Metric
