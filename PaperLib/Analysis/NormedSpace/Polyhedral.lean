module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polyhedral Normed Spaces

This module defines polyhedral real seminormed spaces via finiteness of the extreme points of the
closed unit ball, establishes positive and negative witnesses (including failure for strictly convex
spaces of dimension at least two and for `ℂ`), proves the extreme-point boundary segment
decomposition for two-dimensional real normed spaces, and computes the extreme points of the unit
square `(ℝ × ℝ, ‖·‖_∞)`.

## Main declarations

* `NormedSpace.IsPolyhedral`: predicate asserting that the closed unit ball has finitely many
  extreme points.
* `NormedSpace.isPolyhedral_def`, `NormedSpace.isPolyhedral_iff`: definitional and unfolding
  characterizations of `NormedSpace.IsPolyhedral`.
* `NormedSpace.isPolyhedral_of_subsingleton`, `LinearIsometryEquiv.isPolyhedral_iff`:
  subsingleton and linear-isometry invariance properties.
* `NormedSpace.isPolyhedral_real`, `NormedSpace.not_isPolyhedral_of_strictConvexSpace`,
  `NormedSpace.not_isPolyhedral_complex`: positive and negative witnesses separating polyhedrality
  from higher-dimensional strict convexity.
* `NormedSpace.exists_extremePoints_combo_of_finrank_eq_two`,
  `NormedSpace.exists_extremePoints_segment_of_finrank_eq_two`: representation of any non-extreme
  unit vector in a two-dimensional real normed space as a strict convex combination of two distinct
  extreme points on a unit-sphere segment.
* `NormedSpace.finrank_prod_real`, `NormedSpace.extremePoints_closedBall_prod_real`,
  `NormedSpace.isPolyhedral_prod_real`: dimension, extreme points `{ (±1, ±1) }`, and polyhedrality
  of the supremum plane `ℝ × ℝ`.
-/

public section

namespace NormedSpace

/-! ### Polyhedrality and strict-convexity obstructions -/

/-- A real seminormed space `E` is **polyhedral** if its closed unit ball `closedBall (0 : E) 1`
has finitely many extreme points. -/
def IsPolyhedral (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ((Metric.closedBall (0 : E) 1).extremePoints ℝ).Finite

/-- Definitional equality for `NormedSpace.IsPolyhedral`. -/
theorem isPolyhedral_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsPolyhedral E = ((Metric.closedBall (0 : E) 1).extremePoints ℝ).Finite := by
  rfl

/-- Unfolding characterization of `NormedSpace.IsPolyhedral`. -/
@[simp]
theorem isPolyhedral_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsPolyhedral E ↔ ((Metric.closedBall (0 : E) 1).extremePoints ℝ).Finite :=
  Iff.rfl

/-- Every subsingleton real seminormed space is polyhedral. -/
theorem isPolyhedral_of_subsingleton {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Subsingleton E] : IsPolyhedral E := by
  rw [isPolyhedral_iff]
  exact Set.toFinite _

/-- The real line `ℝ` is polyhedral. -/
theorem isPolyhedral_real : IsPolyhedral ℝ := by
  rw [isPolyhedral_iff, Real.closedBall_eq_Icc, zero_sub, zero_add,
    Set.extremePoints_Icc (by norm_num)]
  exact Set.toFinite _

private lemma sphere_infinite_of_one_lt_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hdim : 1 < Module.finrank ℝ E) : (Metric.sphere (0 : E) 1).Infinite := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hspan_ne_top : (ℝ ∙ u) ≠ ⊤ := by
    intro htop
    have hle : Module.finrank ℝ E ≤ 1 := by
      rw [← finrank_top ℝ E, ← htop]
      exact (finrank_span_singleton hu).le
    omega
  obtain ⟨v, hv⟩ : ∃ v : E, v ∉ ℝ ∙ u := by
    by_contra! hall
    exact hspan_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hne : ∀ t : ℝ, v + t • u ≠ 0 := fun t ht ↦ by
    apply hv
    refine Submodule.mem_span_singleton.mpr ⟨-t, ?_⟩
    rw [neg_smul]
    exact (eq_neg_of_add_eq_zero_left ht).symm
  let φ : ℝ → E := fun t ↦ ‖v + t • u‖⁻¹ • (v + t • u)
  have hmem : ∀ t : ℝ, φ t ∈ Metric.sphere (0 : E) 1 := fun t ↦ by
    have hnorm : ‖v + t • u‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t)
    simp only [φ, Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hnorm]
  have hinj : Function.Injective φ := fun t₁ t₂ hφ ↦ by
    set c₁ : ℝ := ‖v + t₁ • u‖⁻¹
    set c₂ : ℝ := ‖v + t₂ • u‖⁻¹
    have hc₁ : c₁ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hne t₁))
    have hcomb : (c₁ - c₂) • v = (c₂ * t₂ - c₁ * t₁) • u := by
      rw [← sub_eq_zero]
      calc
        (c₁ - c₂) • v - (c₂ * t₂ - c₁ * t₁) • u =
            c₁ • (v + t₁ • u) - c₂ • (v + t₂ • u) := by module
        _ = 0 := sub_eq_zero.mpr hφ
    have hc : c₁ = c₂ := by
      by_contra hc_ne
      apply hv
      refine Submodule.mem_span_singleton.mpr ⟨(c₁ - c₂)⁻¹ * (c₂ * t₂ - c₁ * t₁), ?_⟩
      rw [mul_smul, ← hcomb, inv_smul_smul₀ (sub_ne_zero.mpr hc_ne)]
    rw [hc, sub_self, zero_smul, ← mul_sub, eq_comm, smul_eq_zero] at hcomb
    rcases hcomb with hmul | hu0
    · have hsub : t₂ - t₁ = 0 := (mul_eq_zero.mp hmul).resolve_left (by rw [← hc]; exact hc₁)
      exact (sub_eq_zero.mp hsub).symm
    · exact absurd hu0 hu
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- No strictly convex real normed space of dimension strictly greater than one is polyhedral. -/
theorem not_isPolyhedral_of_strictConvexSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] (hdim : 1 < Module.finrank ℝ E) :
    ¬ IsPolyhedral E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [isPolyhedral_iff, StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  exact sphere_infinite_of_one_lt_finrank hdim

/-- The complex numbers `ℂ` viewed as a real normed space are not polyhedral. -/
theorem not_isPolyhedral_complex : ¬ IsPolyhedral ℂ :=
  not_isPolyhedral_of_strictConvexSpace (E := ℂ) (by rw [Complex.finrank_real_complex]; norm_num)

end NormedSpace

namespace LinearIsometryEquiv

/-- Linear isometric equivalences preserve and reflect polyhedrality. -/
theorem isPolyhedral_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.IsPolyhedral E ↔ NormedSpace.IsPolyhedral F := by
  have himage : e '' Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : F) 1 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [e.norm_map] using hx
    · simpa [e.symm.norm_map] using hy
  have himage_ext : e '' (Metric.closedBall (0 : E) 1).extremePoints ℝ =
      (Metric.closedBall (0 : F) 1).extremePoints ℝ := by
    simpa [himage] using image_extremePoints e.toLinearEquiv (Metric.closedBall (0 : E) 1)
  rw [NormedSpace.isPolyhedral_iff, NormedSpace.isPolyhedral_iff,
    ← Set.finite_image_iff e.injective.injOn, himage_ext]

end LinearIsometryEquiv

namespace NormedSpace

/-! ### Two-dimensional unit-sphere boundary segments -/

private lemma dual_apply_le_one_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hfn : ‖f‖ = 1) {z : E}
    (hz : z ∈ Metric.closedBall (0 : E) 1) : f z ≤ 1 := by
  calc
    f z ≤ ‖f z‖ := Real.le_norm_self _
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ 1 * 1 := by
      rw [hfn]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) zero_le_one
    _ = 1 := one_mul 1

private lemma eq_one_of_combo_eq_one {a b c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hcomb : (1 - c) * a + c * b = 1) : a = 1 ∧ b = 1 := by
  have h0 : (1 - c) * (1 - a) + c * (1 - b) = 0 := by linarith
  have h1 : 0 ≤ (1 - c) * (1 - a) := mul_nonneg (sub_nonneg.2 hc.2.le) (sub_nonneg.2 ha)
  have h2 : 0 ≤ c * (1 - b) := mul_nonneg hc.1.le (sub_nonneg.2 hb)
  have h1_zero : (1 - c) * (1 - a) = 0 := by linarith
  have h2_zero : c * (1 - b) = 0 := by linarith
  have ha1 : a = 1 := by
    have : 1 - a = 0 := (mul_eq_zero.mp h1_zero).resolve_left (sub_ne_zero.2 hc.2.ne')
    linarith
  have hb1 : b = 1 := by
    have : 1 - b = 0 := (mul_eq_zero.mp h2_zero).resolve_left hc.1.ne'
    linarith
  exact ⟨ha1, hb1⟩

private lemma line_point_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hfn : ‖f‖ = 1) {x v : E} (hfx : f x = 1)
    (hfv : f v = 0) (hv_ne : v ≠ 0) (hker_span : LinearMap.ker f.toLinearMap = ℝ ∙ v)
    {S : Set ℝ} (hS : S = {s : ℝ | x + s • v ∈ Metric.closedBall (0 : E) 1}) {s : ℝ}
    (hs : s ∈ S)
    (hs_ext : ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      s = (1 - c) * r₁ + c * r₂ → r₁ = s) :
    x + s • v ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨by simpa [hS] using hs, fun y hy z hz hopen ↦ ?_⟩
  rw [openSegment_eq_image] at hopen
  obtain ⟨c, hc, hcombo⟩ := hopen
  have hf_pt : f (x + s • v) = 1 := by simp [hfx, hfv]
  have hf_combo : (1 - c) * f y + c * f z = 1 := by
    simpa [← hcombo] using hf_pt
  obtain ⟨hfy, hfz⟩ := eq_one_of_combo_eq_one hc
    (dual_apply_le_one_of_norm_eq_one hfn hy)
    (dual_apply_le_one_of_norm_eq_one hfn hz) hf_combo
  have hy_ker : y - x ∈ LinearMap.ker f.toLinearMap := by
    change f (y - x) = 0
    rw [map_sub, hfy, hfx, sub_self]
  have hz_ker : z - x ∈ LinearMap.ker f.toLinearMap := by
    change f (z - x) = 0
    rw [map_sub, hfz, hfx, sub_self]
  rw [hker_span, Submodule.mem_span_singleton] at hy_ker hz_ker
  obtain ⟨r₁, hr₁_eq⟩ := hy_ker
  obtain ⟨r₂, hr₂_eq⟩ := hz_ker
  have hy_eq : y = x + r₁ • v := eq_add_of_sub_eq' hr₁_eq.symm
  have hz_eq : z = x + r₂ • v := eq_add_of_sub_eq' hr₂_eq.symm
  have hr₁ : r₁ ∈ S := by simpa [hS, ← hy_eq] using hy
  have hr₂ : r₂ ∈ S := by simpa [hS, ← hz_eq] using hz
  have hv_zero : ((1 - c) * r₁ + c * r₂ - s) • v = 0 := by
    calc
      ((1 - c) * r₁ + c * r₂ - s) • v =
          ((1 - c) • y + c • z) - (x + s • v) := by rw [hy_eq, hz_eq]; module
      _ = 0 := sub_eq_zero.mpr hcombo
  have hs_eq : s = (1 - c) * r₁ + c * r₂ := by
    rcases smul_eq_zero.mp hv_zero with hcoeff | hv0
    · linarith
    · exact absurd hv0 hv_ne
  rw [hy_eq, hs_ext r₁ hr₁ r₂ hr₂ c hc hs_eq]

/-- In any two-dimensional real normed space, every unit-sphere vector that is not an extreme
point of the closed unit ball is a strict convex combination of two distinct extreme points of the
closed unit ball. -/
theorem exists_extremePoints_combo_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hdim : Module.finrank ℝ E = 2) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1)
    (hnot : x ∉ (Metric.closedBall (0 : E) 1).extremePoints ℝ) :
    ∃ x₁ ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ,
      ∃ x₂ ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ,
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, x₁ ≠ x₂ ∧ x = t • x₁ + (1 - t) • x₂ := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx_ball : x ∈ Metric.closedBall (0 : E) 1 := Metric.sphere_subset_closedBall hx
  rw [mem_extremePoints_iff_left] at hnot
  push Not at hnot
  obtain ⟨a, ha_ball, b, hb_ball, hx_open, ha_ne_x⟩ := hnot hx_ball
  rw [openSegment_eq_image] at hx_open
  obtain ⟨θ, hθ, hx_eq⟩ := hx_open
  have hab : a ≠ b := by
    rintro rfl
    apply ha_ne_x
    simp [← hx_eq, ← add_smul]
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ x
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  rw [hx_norm] at hfx hfn
  norm_num at hfx
  have hf_combo : (1 - θ) * f a + θ * f b = 1 := by
    simpa [← hx_eq] using hfx
  obtain ⟨hfa, hfb⟩ := eq_one_of_combo_eq_one hθ
    (dual_apply_le_one_of_norm_eq_one hfn ha_ball)
    (dual_apply_le_one_of_norm_eq_one hfn hb_ball) hf_combo
  let v : E := a - b
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hab
  have hfv : f v = 0 := by simp [v, hfa, hfb]
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (R := ℝ) (by omega)
  have hf_ne : f.toLinearMap ≠ 0 := fun h0 ↦ by
    have h0x : f x = 0 := LinearMap.congr_fun h0 x
    linarith
  have hker_dim : Module.finrank ℝ (LinearMap.ker f.toLinearMap) = 1 := by
    have hadd := Module.Dual.finrank_ker_add_one_of_ne_zero hf_ne
    omega
  have hker_span : LinearMap.ker f.toLinearMap = ℝ ∙ v :=
    eq_span_singleton_of_mem_of_finrank_eq_one hker_dim hfv hv_ne
  let S : Set ℝ := {s : ℝ | x + s • v ∈ Metric.closedBall (0 : E) 1}
  have h0S : (0 : ℝ) ∈ S := by simpa [S] using hx_ball
  have ha_pt : x + θ • v = a := by
    rw [← hx_eq]
    dsimp [v]
    module
  have hb_pt : x + (-(1 - θ)) • v = b := by
    rw [← hx_eq]
    dsimp [v]
    module
  have hθS : θ ∈ S := by
    change x + θ • v ∈ Metric.closedBall (0 : E) 1
    rwa [ha_pt]
  have hnegS : -(1 - θ) ∈ S := by
    change x + (-(1 - θ)) • v ∈ Metric.closedBall (0 : E) 1
    rwa [hb_pt]
  have hS_closed : IsClosed S :=
    Metric.isClosed_closedBall.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hS_bdd : S ⊆ Set.Icc (-(2 / ‖v‖)) (2 / ‖v‖) := fun s hs ↦ by
    have hs_norm : ‖x + s • v‖ ≤ 1 := mem_closedBall_zero_iff.mp hs
    have hsv_le : ‖s • v‖ ≤ 2 := by
      calc
        ‖s • v‖ = ‖(x + s • v) - x‖ := by abel_nf
        _ ≤ ‖x + s • v‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hs_norm hx_norm.le
        _ = 2 := by norm_num
    rw [norm_smul, Real.norm_eq_abs] at hsv_le
    exact abs_le.mp ((le_div_iff₀ hv_pos).mpr hsv_le)
  have hS_bddBelow : BddBelow S := ⟨-(2 / ‖v‖), fun _ hs ↦ (hS_bdd hs).1⟩
  have hS_bddAbove : BddAbove S := ⟨2 / ‖v‖, fun _ hs ↦ (hS_bdd hs).2⟩
  let s₁ : ℝ := sInf S
  let s₂ : ℝ := sSup S
  have hs₁_mem : s₁ ∈ S := hS_closed.csInf_mem ⟨0, h0S⟩ hS_bddBelow
  have hs₂_mem : s₂ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bddAbove
  have hs₁_neg : s₁ < 0 := (csInf_le hS_bddBelow hnegS).trans_lt (by linarith [hθ.2])
  have hs₂_pos : 0 < s₂ := hθ.1.trans_le (le_csSup hS_bddAbove hθS)
  have hx₁_ext : x + s₁ • v ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
    refine line_point_mem_extremePoints hfn hfx hfv hv_ne hker_span rfl hs₁_mem ?_
    intro r₁ hr₁ r₂ hr₂ c hc hseq
    have hle₁ : s₁ ≤ r₁ := csInf_le hS_bddBelow hr₁
    have hle₂ : s₁ ≤ r₂ := csInf_le hS_bddBelow hr₂
    have hmul₁ : (1 - c) * s₁ ≤ (1 - c) * r₁ :=
      mul_le_mul_of_nonneg_left hle₁ (sub_nonneg.2 hc.2.le)
    have hmul₂ : c * s₁ ≤ c * r₂ := mul_le_mul_of_nonneg_left hle₂ hc.1.le
    have heq : (1 - c) * (r₁ - s₁) = 0 := by linarith
    have hsub0 : r₁ - s₁ = 0 := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.2 hc.2.ne')
    linarith
  have hx₂_ext : x + s₂ • v ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
    refine line_point_mem_extremePoints hfn hfx hfv hv_ne hker_span rfl hs₂_mem ?_
    intro r₁ hr₁ r₂ hr₂ c hc hseq
    have hle₁ : r₁ ≤ s₂ := le_csSup hS_bddAbove hr₁
    have hle₂ : r₂ ≤ s₂ := le_csSup hS_bddAbove hr₂
    have hmul₁ : (1 - c) * r₁ ≤ (1 - c) * s₂ :=
      mul_le_mul_of_nonneg_left hle₁ (sub_nonneg.2 hc.2.le)
    have hmul₂ : c * r₂ ≤ c * s₂ := mul_le_mul_of_nonneg_left hle₂ hc.1.le
    have heq : (1 - c) * (s₂ - r₁) = 0 := by linarith
    have hsub0 : s₂ - r₁ = 0 := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.2 hc.2.ne')
    linarith
  let t : ℝ := s₂ / (s₂ - s₁)
  have hden : 0 < s₂ - s₁ := sub_pos.mpr (hs₁_neg.trans hs₂_pos)
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs₂_pos hden, (div_lt_one hden).mpr (by linarith)⟩
  have hx₁₂_ne : x + s₁ • v ≠ x + s₂ • v := fun heq ↦ by
    have hsub : (s₁ - s₂) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel heq
    rcases smul_eq_zero.mp hsub with h0 | hv0
    · linarith
    · exact hv_ne hv0
  have hx_combo : x = t • (x + s₁ • v) + (1 - t) • (x + s₂ • v) := by
    have hcoeff : t * s₁ + (1 - t) * s₂ = 0 := by
      dsimp [t]
      field_simp [hden.ne']
      ring
    calc
      x = (t + (1 - t)) • x + (t * s₁ + (1 - t) * s₂) • v := by
        rw [add_sub_cancel, one_smul, hcoeff, zero_smul, add_zero]
      _ = t • (x + s₁ • v) + (1 - t) • (x + s₂ • v) := by module
  exact ⟨x + s₁ • v, hx₁_ext, x + s₂ • v, hx₂_ext, t, ht_mem, hx₁₂_ne, hx_combo⟩

/-- In any two-dimensional real normed space, every non-extreme unit-sphere vector lies in the
interior of a segment entirely contained in the unit sphere whose endpoints are distinct extreme
points of the closed unit ball. -/
theorem exists_extremePoints_segment_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hdim : Module.finrank ℝ E = 2) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1)
    (hnot : x ∉ (Metric.closedBall (0 : E) 1).extremePoints ℝ) :
    ∃ x₁ ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ,
      ∃ x₂ ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ,
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, x₁ ≠ x₂ ∧ x₁ ∈ Metric.sphere (0 : E) 1 ∧
          x₂ ∈ Metric.sphere (0 : E) 1 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖s • x₁ + (1 - s) • x₂‖ = 1) ∧ x = t • x₁ + (1 - t) • x₂ := by
  obtain ⟨x₁, hx₁, x₂, hx₂, t, ht, hne, hcombo⟩ :=
    exists_extremePoints_combo_of_finrank_eq_two hdim hx hnot
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hx₁_sph : x₁ ∈ Metric.sphere (0 : E) 1 := extremePoints_closedBall_subset_sphere hx₁
  have hx₂_sph : x₂ ∈ Metric.sphere (0 : E) 1 := extremePoints_closedBall_subset_sphere hx₂
  have hx₁_norm : ‖x₁‖ = 1 := mem_sphere_zero_iff_norm.mp hx₁_sph
  have hx₂_norm : ‖x₂‖ = 1 := mem_sphere_zero_iff_norm.mp hx₂_sph
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ x
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  rw [hx_norm] at hfx hfn
  norm_num at hfx
  have hf_combo : (1 - t) * f x₂ + t * f x₁ = 1 := by
    have : f (t • x₁ + (1 - t) • x₂) = 1 := by simpa [← hcombo] using hfx
    simpa [add_comm, mul_comm] using this
  obtain ⟨hfx₂, hfx₁⟩ := eq_one_of_combo_eq_one ht
    (dual_apply_le_one_of_norm_eq_one hfn (Metric.sphere_subset_closedBall hx₂_sph))
    (dual_apply_le_one_of_norm_eq_one hfn (Metric.sphere_subset_closedBall hx₁_sph)) hf_combo
  refine ⟨x₁, hx₁, x₂, hx₂, t, ht, hne, hx₁_sph, hx₂_sph, fun s hs ↦ ?_, hcombo⟩
  refine le_antisymm ?_ ?_
  · calc
      ‖s • x₁ + (1 - s) • x₂‖ ≤ ‖s • x₁‖ + ‖(1 - s) • x₂‖ := norm_add_le _ _
      _ = s * ‖x₁‖ + (1 - s) * ‖x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
          Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
      _ = 1 := by rw [hx₁_norm, hx₂_norm]; ring
  · calc
      1 = s * f x₁ + (1 - s) * f x₂ := by rw [hfx₁, hfx₂]; ring
      _ = f (s • x₁ + (1 - s) • x₂) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ ≤ ‖f (s • x₁ + (1 - s) • x₂)‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖s • x₁ + (1 - s) • x₂‖ := f.le_opNorm _
      _ = ‖s • x₁ + (1 - s) • x₂‖ := by rw [hfn, one_mul]

/-! ### The supremum plane `(ℝ × ℝ, ‖·‖_∞)` -/

/-- The real vector space `ℝ × ℝ` has dimension `2`. -/
theorem finrank_prod_real : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, CommSemiring.finrank_self]

/-- The extreme points of the closed unit ball in `(ℝ × ℝ, ‖·‖_∞)` are the four vertices
`{(1, 1), (1, -1), (-1, 1), (-1, -1)}`. -/
theorem extremePoints_closedBall_prod_real :
    (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ =
      {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  have hball : Metric.closedBall (0 : ℝ × ℝ) 1 =
      Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) 1 := by
    rw [Prod.zero_eq_mk, ← closedBall_prod_same]
  rw [hball, extremePoints_prod, Real.closedBall_eq_Icc, zero_sub, zero_add,
    Set.extremePoints_Icc (by norm_num)]
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- The supremum plane `(ℝ × ℝ, ‖·‖_∞)` is polyhedral. -/
theorem isPolyhedral_prod_real : IsPolyhedral (ℝ × ℝ) := by
  rw [isPolyhedral_iff, extremePoints_closedBall_prod_real]
  exact Set.toFinite _

end NormedSpace
