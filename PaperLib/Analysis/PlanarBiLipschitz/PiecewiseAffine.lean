module

public import PaperLib.Analysis.PlanarBiLipschitz.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Convex.Segment

/-!
# Doubly Infinite Piecewise-Affine Curve Bi-Lipschitz Criterion

This module develops quantitative symmetric bi-Lipschitz criteria for doubly infinite
piecewise-affine curves `γ : ℝ → E` in an arbitrary real inner product space under segment speed
bounds, consecutive vertex angle lower bounds, and non-adjacent segment separation.

## Main declarations

- `Metric.inner_le_cos_mul_norm_of_le_angle`: inner-product bound from an unoriented angle lower
  bound.
- `Metric.one_le_of_piecewiseAffine_speed`, `Metric.div_le_sub_of_piecewiseAffine_sep`,
  `Metric.strictMono_of_pred_lt`, `Metric.tendsto_atTop_of_sub_ge`,
  `Metric.tendsto_atBot_of_sub_ge`, `Metric.iUnion_Icc_eq_univ_of_sub_ge`: step-size lower bounds,
  divergence, and locally finite interval covers for doubly infinite parameterizations.
- `Metric.norm_sub_le_of_piecewiseAffine`: global `C₁`-Lipschitz bound.
- `Metric.symmBiLipschitzWith_piecewiseAffine_of_far`,
  `Metric.symmBiLipschitzWith_piecewiseAffine_of_nodes`: far-away and node-bi-Lipschitz branches of
  the doubly infinite piecewise-affine curve bi-Lipschitz criterion.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace

namespace Metric

section PiecewiseAffineCurve

/-- In a real inner product space, an unoriented angle lower bound `α ≤ angle u v` with `0 ≤ α`
implies the inner-product upper bound `⟪u, v⟫_ℝ ≤ cos α * ‖u‖ * ‖v‖`. -/
theorem inner_le_cos_mul_norm_of_le_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} {α : ℝ} (hα : 0 ≤ α)
    (h : α ≤ InnerProductGeometry.angle u v) :
    ⟪u, v⟫ ≤ Real.cos α * ‖u‖ * ‖v‖ := by
  have hpi : InnerProductGeometry.angle u v ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  have hcos : Real.cos (InnerProductGeometry.angle u v) ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn ⟨hα, h.trans hpi⟩
      ⟨InnerProductGeometry.angle_nonneg u v, hpi⟩ h
  calc ⟪u, v⟫ = Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) :=
        (InnerProductGeometry.cos_angle_mul_norm_mul_norm u v).symm
    _ ≤ Real.cos α * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hcos (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    _ = Real.cos α * ‖u‖ * ‖v‖ := (mul_assoc _ _ _).symm

section NormedSpaceSec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- If a curve `γ : ℝ → E` has segment speeds bounded between `C₁⁻¹` and `C₁` (`C₁ > 0`), then
`1 ≤ C₁`. -/
theorem one_le_of_piecewiseAffine_speed {t : ℤ → ℝ} {γ : ℝ → E} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hspeed : ∀ k : ℤ,
      C₁⁻¹ ≤ ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ∧
        ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ≤ C₁) :
    1 ≤ C₁ := by
  have h0 : C₁⁻¹ ≤ C₁ := (hspeed 0).1.trans (hspeed 0).2
  have hsq : 1 ≤ C₁ * C₁ := by
    calc (1 : ℝ) = C₁ * C₁⁻¹ := (mul_inv_cancel₀ hC₁.ne').symm
      _ ≤ C₁ * C₁ := mul_le_mul_of_nonneg_left h0 hC₁.le
  nlinarith

/-- Non-adjacent segment separation `C₂` combined with upper segment speed `C₁ > 0` forces every
parameter step `t k - t (k - 1)` to be at least `C₂ / C₁`. -/
theorem div_le_sub_of_piecewiseAffine_sep {t : ℤ → ℝ} {γ : ℝ → E} {C₁ C₂ : ℝ}
    (ht : ∀ k : ℤ, t (k - 1) < t k) (hC₁ : 0 < C₁)
    (hspeed : ∀ k : ℤ,
      C₁⁻¹ ≤ ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ∧
        ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ≤ C₁)
    (hsep : ∀ j k : ℤ, 2 ≤ |j - k| →
      ∀ p ∈ segment ℝ (γ (t (j - 1))) (γ (t j)),
      ∀ q ∈ segment ℝ (γ (t (k - 1))) (γ (t k)), C₂ ≤ ‖p - q‖)
    (k : ℤ) : C₂ / C₁ ≤ t k - t (k - 1) := by
  have hdt : 0 < t k - t (k - 1) := sub_pos.mpr (ht k)
  have hmem_p : γ (t (k - 1)) ∈ segment ℝ (γ (t ((k - 1) - 1))) (γ (t (k - 1))) :=
    right_mem_segment ℝ _ _
  have hmem_q : γ (t k) ∈ segment ℝ (γ (t ((k + 1) - 1))) (γ (t (k + 1))) := by
    simpa [add_sub_cancel_right] using left_mem_segment ℝ (γ (t k)) (γ (t (k + 1)))
  have hC₂_le : C₂ ≤ ‖γ (t k) - γ (t (k - 1))‖ := by
    rw [norm_sub_rev]
    have hge2 : (2 : ℤ) ≤ |(k - 1) - (k + 1)| := by
      have : (k - 1) - (k + 1) = -2 := by ring
      rw [this]
      norm_num
    exact hsep (k - 1) (k + 1) hge2 _ hmem_p _ hmem_q
  have hnorm_le : ‖γ (t k) - γ (t (k - 1))‖ ≤ C₁ * (t k - t (k - 1)) :=
    (div_le_iff₀ hdt).mp (hspeed k).2
  exact (div_le_iff₀' hC₁).mpr (hC₂_le.trans hnorm_le)

/-- Strict monotonicity of `t : ℤ → ℝ` when `t (k - 1) < t k` for every `k : ℤ`. -/
theorem strictMono_of_pred_lt {t : ℤ → ℝ} (ht : ∀ k : ℤ, t (k - 1) < t k) : StrictMono t :=
  strictMono_int_of_lt_succ fun k ↦ by simpa [add_sub_cancel_right] using ht (k + 1)

private lemma add_nat_mul_le_of_step {t : ℤ → ℝ} {δ : ℝ}
    (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) (a : ℤ) :
    ∀ n : ℕ, t a + n * δ ≤ t (a + n)
  | 0 => by simp
  | n + 1 => by
      have ih := add_nat_mul_le_of_step hstep a n
      have h1 := hstep (a + (n + 1 : ℕ))
      have heq : a + ((n + 1 : ℕ) : ℤ) - 1 = a + (n : ℤ) := by omega
      rw [heq] at h1
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      have : (↑(n + 1 : ℕ) : ℝ) * δ = ↑n * δ + δ := by rw [hcast]; ring
      linarith

private lemma add_int_mul_le_of_step {t : ℤ → ℝ} {δ : ℝ}
    (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) {a b : ℤ} (hab : a ≤ b) :
    t a + (b - a : ℤ) * δ ≤ t b := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  simpa using add_nat_mul_le_of_step hstep a n

/-- Divergence `t k → +∞` as `k → +∞` when `t k - t (k - 1) ≥ δ > 0`. -/
theorem tendsto_atTop_of_sub_ge {t : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) : Tendsto t atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 0 (⌈(B - t 0) / δ⌉ + 1), fun k hk ↦ ?_⟩
  have hk0 : 0 ≤ k := (le_max_left _ _).trans hk
  have hk1 : ⌈(B - t 0) / δ⌉ + 1 ≤ k := (le_max_right _ _).trans hk
  have hle := add_int_mul_le_of_step hstep hk0
  have hceil : (B - t 0) / δ ≤ (⌈(B - t 0) / δ⌉ : ℝ) := Int.le_ceil _
  have hk_real : ((⌈(B - t 0) / δ⌉ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hmul : B - t 0 ≤ (k : ℝ) * δ := by
    calc B - t 0 = ((B - t 0) / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
  simp only [sub_zero] at hle
  linarith

/-- Divergence `t k → -∞` as `k → -∞` when `t k - t (k - 1) ≥ δ > 0`. -/
theorem tendsto_atBot_of_sub_ge {t : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) : Tendsto t atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro B
  refine ⟨min 0 (⌊(B - t 0) / δ⌋ - 1), fun k hk ↦ ?_⟩
  have hk0 : k ≤ 0 := hk.trans (min_le_left _ _)
  have hk1 : k ≤ ⌊(B - t 0) / δ⌋ - 1 := hk.trans (min_le_right _ _)
  have hle := add_int_mul_le_of_step hstep hk0
  have hfl : ((⌊(B - t 0) / δ⌋ : ℤ) : ℝ) ≤ (B - t 0) / δ := Int.floor_le _
  have hk_real : (k : ℝ) ≤ (⌊(B - t 0) / δ⌋ : ℝ) - 1 := by exact_mod_cast hk1
  have hmul : (0 - k : ℤ) * δ ≥ t 0 - B := by
    have : -(k : ℝ) ≥ -((B - t 0) / δ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right this hδ.le
    rw [neg_mul, div_mul_cancel₀ _ hδ.ne'] at h2
    push_cast
    linarith
  linarith

private lemma exists_mem_Ico_of_sub_ge {t : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ k : ℤ, t (k - 1) < t k) (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) (s : ℝ) :
    ∃ j : ℤ, s ∈ Ico (t (j - 1)) (t j) := by
  classical
  have hmono := strictMono_of_pred_lt ht
  obtain ⟨a, ha⟩ := (tendsto_atBot_of_sub_ge hδ hstep).eventually (eventually_le_atBot s)
    |>.exists
  obtain ⟨b, hb⟩ := (tendsto_atTop_of_sub_ge hδ hstep).eventually (eventually_gt_atTop s)
    |>.exists
  have hab : a < b := hmono.lt_iff_lt.mp (ha.trans_lt hb)
  have hex : ∃ n : ℕ, s < t (a + n) :=
    ⟨(b - a).toNat, by rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]; exact hb⟩
  let n := Nat.find hex
  have hn_spec : s < t (a + n) := Nat.find_spec hex
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    simp only [h0, Nat.cast_zero, add_zero] at hn_spec
    linarith
  have hn_prev : ¬ s < t (a + (n - 1 : ℕ)) := Nat.find_min hex (Nat.sub_lt hn_pos one_pos)
  refine ⟨a + n, ⟨?_, hn_spec⟩⟩
  have heq : a + (n : ℤ) - 1 = a + ((n - 1 : ℕ) : ℤ) := by omega
  rw [heq]
  exact not_lt.mp hn_prev

private lemma exists_mem_Ioc_of_sub_ge {t : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ k : ℤ, t (k - 1) < t k) (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) (s : ℝ) :
    ∃ k : ℤ, s ∈ Ioc (t (k - 1)) (t k) := by
  classical
  have hmono := strictMono_of_pred_lt ht
  obtain ⟨a, ha⟩ := (tendsto_atBot_of_sub_ge hδ hstep).eventually (eventually_lt_atBot s)
    |>.exists
  obtain ⟨b, hb⟩ := (tendsto_atTop_of_sub_ge hδ hstep).eventually (eventually_ge_atTop s)
    |>.exists
  have hab : a < b := hmono.lt_iff_lt.mp (ha.trans_le hb)
  have hex : ∃ n : ℕ, s ≤ t (a + n) :=
    ⟨(b - a).toNat, by rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]; exact hb⟩
  let n := Nat.find hex
  have hn_spec : s ≤ t (a + n) := Nat.find_spec hex
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    simp only [h0, Nat.cast_zero, add_zero] at hn_spec
    linarith
  have hn_prev : ¬ s ≤ t (a + (n - 1 : ℕ)) := Nat.find_min hex (Nat.sub_lt hn_pos one_pos)
  refine ⟨a + n, ⟨?_, hn_spec⟩⟩
  have heq : a + (n : ℤ) - 1 = a + ((n - 1 : ℕ) : ℤ) := by omega
  rw [heq]
  exact not_le.mp hn_prev

/-- The closed intervals `[t (k - 1), t k]` cover `ℝ` whenever `t (k - 1) < t k` and
`t k - t (k - 1) ≥ δ > 0`. -/
theorem iUnion_Icc_eq_univ_of_sub_ge {t : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ k : ℤ, t (k - 1) < t k) (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) :
    (⋃ k : ℤ, Icc (t (k - 1)) (t k)) = univ := by
  refine eq_univ_of_forall fun s ↦ ?_
  obtain ⟨k, hk⟩ := exists_mem_Ioc_of_sub_ge hδ ht hstep s
  exact mem_iUnion.mpr ⟨k, Ioc_subset_Icc_self hk⟩

private lemma locallyFinite_Icc_of_sub_ge {t : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ht : ∀ k : ℤ, t (k - 1) < t k) (hstep : ∀ k : ℤ, δ ≤ t k - t (k - 1)) (p : ℝ) :
    ∃ U ∈ 𝓝 p, {k : ℤ | (U ∩ Icc (t (k - 1)) (t k)).Nonempty}.Finite := by
  have hmono := strictMono_of_pred_lt ht
  obtain ⟨a, ha⟩ := (tendsto_atBot_of_sub_ge hδ hstep).eventually (eventually_le_atBot (p - 1))
    |>.exists
  obtain ⟨b, hb⟩ := (tendsto_atTop_of_sub_ge hδ hstep).eventually (eventually_ge_atTop (p + 1))
    |>.exists
  refine ⟨Ioo (p - 1) (p + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (finite_Icc (a + 1) b).subset ?_⟩
  rintro k ⟨x, ⟨hx1, hx2⟩, hkx1, hkx2⟩
  have hak : a < k := hmono.lt_iff_lt.mp (by linarith)
  have hkb : k - 1 < b := hmono.lt_iff_lt.mp (by linarith)
  exact ⟨by omega, by omega⟩

private lemma affine_sub_eq_smul {t : ℤ → ℝ} {γ : ℝ → E}
    (hγ_aff : ∀ k : ℤ, ∀ s ∈ Icc (t (k - 1)) (t k),
      γ s = ((t k - s) / (t k - t (k - 1))) • γ (t (k - 1)) +
        ((s - t (k - 1)) / (t k - t (k - 1))) • γ (t k))
    {k : ℤ} {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (t (k - 1)) (t k))
    (hs₂ : s₂ ∈ Icc (t (k - 1)) (t k)) :
    γ s₂ - γ s₁ = ((s₂ - s₁) / (t k - t (k - 1))) • (γ (t k) - γ (t (k - 1))) := by
  rw [hγ_aff k s₁ hs₁, hγ_aff k s₂ hs₂]
  set d := (t k - t (k - 1))⁻¹
  change ((t k - s₂) * d) • γ (t (k - 1)) + ((s₂ - t (k - 1)) * d) • γ (t k) -
      (((t k - s₁) * d) • γ (t (k - 1)) + ((s₁ - t (k - 1)) * d) • γ (t k)) =
    ((s₂ - s₁) * d) • (γ (t k) - γ (t (k - 1)))
  module

private lemma affine_mem_segment {t : ℤ → ℝ} {γ : ℝ → E}
    (ht : ∀ k : ℤ, t (k - 1) < t k)
    (hγ_aff : ∀ k : ℤ, ∀ s ∈ Icc (t (k - 1)) (t k),
      γ s = ((t k - s) / (t k - t (k - 1))) • γ (t (k - 1)) +
        ((s - t (k - 1)) / (t k - t (k - 1))) • γ (t k))
    {k : ℤ} {s : ℝ} (hs : s ∈ Icc (t (k - 1)) (t k)) :
    γ s ∈ segment ℝ (γ (t (k - 1))) (γ (t k)) := by
  have hdt : 0 < t k - t (k - 1) := sub_pos.mpr (ht k)
  refine ⟨(t k - s) / (t k - t (k - 1)), (s - t (k - 1)) / (t k - t (k - 1)),
    div_nonneg (sub_nonneg.mpr hs.2) hdt.le, div_nonneg (sub_nonneg.mpr hs.1) hdt.le, ?_,
    (hγ_aff k s hs).symm⟩
  rw [← add_div, sub_add_sub_cancel, div_self hdt.ne']

/-- Global `C₁`-Lipschitz bound for a doubly infinite piecewise-affine curve satisfying the
segment speed and non-adjacent separation hypotheses. -/
theorem norm_sub_le_of_piecewiseAffine {t : ℤ → ℝ} {γ : ℝ → E} {C₁ C₂ : ℝ}
    (ht : ∀ k : ℤ, t (k - 1) < t k)
    (hγ_aff : ∀ k : ℤ, ∀ s ∈ Icc (t (k - 1)) (t k),
      γ s = ((t k - s) / (t k - t (k - 1))) • γ (t (k - 1)) +
        ((s - t (k - 1)) / (t k - t (k - 1))) • γ (t k))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hspeed : ∀ k : ℤ,
      C₁⁻¹ ≤ ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ∧
        ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ≤ C₁)
    (hsep : ∀ j k : ℤ, 2 ≤ |j - k| →
      ∀ p ∈ segment ℝ (γ (t (j - 1))) (γ (t j)),
      ∀ q ∈ segment ℝ (γ (t (k - 1))) (γ (t k)), C₂ ≤ ‖p - q‖)
    (s₁ s₂ : ℝ) : ‖γ s₂ - γ s₁‖ ≤ C₁ * |s₂ - s₁| := by
  have hstep : ∀ k : ℤ, C₂ / C₁ ≤ t k - t (k - 1) :=
    div_le_sub_of_piecewiseAffine_sep ht hC₁ hspeed hsep
  have hδ : 0 < C₂ / C₁ := div_pos hC₂ hC₁
  have hcov := iUnion_Icc_eq_univ_of_sub_ge hδ ht hstep
  have hres := dist_le_mul_of_locallyFinite_isClosed_cover_convex (S := (univ : Set ℝ))
    convex_univ (A := fun k : ℤ ↦ Icc (t (k - 1)) (t k)) (fun _ ↦ isClosed_Icc)
    (fun p _ ↦ locallyFinite_Icc_of_sub_ge hδ ht hstep p) (hcov ▸ Subset.rfl)
    (f := γ) (f_piece := fun _ ↦ γ) (L := C₁) (fun _ ↦ eqOn_refl _ _) ?_ s₂ (mem_univ _)
    s₁ (mem_univ _)
  · simpa only [dist_eq_norm, Real.norm_eq_abs] using hres
  · intro k x hx y hy
    have hdt : 0 < t k - t (k - 1) := sub_pos.mpr (ht k)
    rw [dist_eq_norm, affine_sub_eq_smul hγ_aff hy hx, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hdt, div_mul_eq_mul_div, mul_div_assoc, Real.norm_eq_abs, mul_comm C₁]
    exact mul_le_mul_of_nonneg_left (hspeed k).2 (abs_nonneg _)

end NormedSpaceSec

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positivity and growth `2 * C₁ < 4 * C₁ / √(1 - cos α)` for `C₁ > 0` and `α ∈ (0, π]`. -/
private lemma two_mul_lt_four_mul_div_sqrt_one_sub_cos {C₁ α : ℝ} (hC₁ : 0 < C₁)
    (hα : α ∈ Ioc 0 Real.pi) :
    0 < Real.sqrt (1 - Real.cos α) ∧ 2 * C₁ < 4 * C₁ / Real.sqrt (1 - Real.cos α) := by
  have hcos_lt : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2⟩ hα.1
  have h1_pos : 0 < 1 - Real.cos α := sub_pos.mpr hcos_lt
  have hsqrt_pos : 0 < Real.sqrt (1 - Real.cos α) := Real.sqrt_pos.mpr h1_pos
  have hsqrt_lt_two : Real.sqrt (1 - Real.cos α) < 2 := by
    have hle2 : 1 - Real.cos α ≤ 2 := by linarith [Real.neg_one_le_cos α]
    have hlt4 : 1 - Real.cos α < 2 ^ 2 := by linarith
    exact (Real.sqrt_lt' two_pos).mpr hlt4
  refine ⟨hsqrt_pos, (lt_div_iff₀ hsqrt_pos).mpr ?_⟩
  nlinarith

/-- Adjacent-interval (`j = k` or `k = j + 1`) lower bound for piecewise-affine curves:
`(√(1 - cos α) / (4 * C₁)) * (s₂ - s₁) ≤ ‖γ s₂ - γ s₁‖`. -/
private lemma adjacent_lower_bound_piecewiseAffine {t : ℤ → ℝ} {γ : ℝ → E} {C₁ α : ℝ}
    (ht : ∀ k : ℤ, t (k - 1) < t k)
    (hγ_aff : ∀ k : ℤ, ∀ s ∈ Icc (t (k - 1)) (t k),
      γ s = ((t k - s) / (t k - t (k - 1))) • γ (t (k - 1)) +
        ((s - t (k - 1)) / (t k - t (k - 1))) • γ (t k))
    (hC₁ : 0 < C₁) (hα : α ∈ Ioc 0 Real.pi)
    (hspeed : ∀ k : ℤ,
      C₁⁻¹ ≤ ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ∧
        ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ≤ C₁)
    (hangle : ∀ k : ℤ,
      ⟪γ (t (k - 1)) - γ (t k), γ (t (k + 1)) - γ (t k)⟫ ≤
        Real.cos α * ‖γ (t (k - 1)) - γ (t k)‖ * ‖γ (t (k + 1)) - γ (t k)‖)
    {j k : ℤ} {s₁ s₂ : ℝ} (hslt : s₁ ≤ s₂)
    (hs₁ : s₁ ∈ Icc (t (j - 1)) (t j)) (hs₂ : s₂ ∈ Icc (t (k - 1)) (t k))
    (hjk : k = j ∨ k = j + 1) :
    (Real.sqrt (1 - Real.cos α) / (4 * C₁)) * (s₂ - s₁) ≤ ‖γ s₂ - γ s₁‖ := by
  obtain ⟨hsqrt_pos, h2lt⟩ := two_mul_lt_four_mul_div_sqrt_one_sub_cos hC₁ hα
  rcases hjk with rfl | rfl
  · have hdt : 0 < t k - t (k - 1) := sub_pos.mpr (ht k)
    rw [affine_sub_eq_smul hγ_aff hs₁ hs₂, norm_smul, Real.norm_of_nonneg
      (div_nonneg (sub_nonneg.mpr hslt) hdt.le), div_mul_eq_mul_div, mul_div_assoc]
    have hcoef : Real.sqrt (1 - Real.cos α) / (4 * C₁) ≤ C₁⁻¹ := by
      have hc : C₁ ≤ 4 * C₁ / Real.sqrt (1 - Real.cos α) := by linarith
      have := inv_anti₀ hC₁ hc
      rwa [inv_div] at this
    have htarget :
        (Real.sqrt (1 - Real.cos α) / (4 * C₁)) * (s₂ - s₁) ≤
          ((s₂ - s₁) / (t k - t (k - 1))) * ‖γ (t k) - γ (t (k - 1))‖ := by
      calc (Real.sqrt (1 - Real.cos α) / (4 * C₁)) * (s₂ - s₁)
          ≤ C₁⁻¹ * (s₂ - s₁) := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hslt)
        _ = (s₂ - s₁) * C₁⁻¹ := mul_comm _ _
        _ ≤ (s₂ - s₁) * (‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1))) :=
            mul_le_mul_of_nonneg_left (hspeed k).1 (sub_nonneg.mpr hslt)
        _ = ((s₂ - s₁) / (t k - t (k - 1))) * ‖γ (t k) - γ (t (k - 1))‖ := by ring
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using htarget
  · have hdt₁ : 0 < t j - t (j - 1) := sub_pos.mpr (ht j)
    have hdt₂ : 0 < t (j + 1) - t j := by
      simpa [add_sub_cancel_right] using sub_pos.mpr (ht (j + 1))
    have htj_mem₁ : t j ∈ Icc (t (j - 1)) (t j) := ⟨(ht j).le, le_rfl⟩
    have htj_mem₂ : t j ∈ Icc (t ((j + 1) - 1)) (t (j + 1)) := by
      simp only [add_sub_cancel_right, mem_Icc, le_refl, true_and]
      linarith
    set c₁ := (t j - s₁) / (t j - t (j - 1))
    set c₂ := (s₂ - t j) / (t (j + 1) - t j)
    have hc₁ : 0 ≤ c₁ := div_nonneg (sub_nonneg.mpr hs₁.2) hdt₁.le
    have hc₂ : 0 ≤ c₂ := by
      have hs₂' : t j ≤ s₂ := by simpa [add_sub_cancel_right] using hs₂.1
      exact div_nonneg (sub_nonneg.mpr hs₂') hdt₂.le
    set V₁ := γ (t (j - 1)) - γ (t j)
    set V₂ := γ (t (j + 1)) - γ (t j)
    set u := γ s₁ - γ (t j)
    set w := γ s₂ - γ (t j)
    have hu_eq : u = c₁ • V₁ := by
      have h := affine_sub_eq_smul hγ_aff htj_mem₁ hs₁
      rw [show ((s₁ - t j) / (t j - t (j - 1))) • (γ (t j) - γ (t (j - 1))) = c₁ • V₁ by
        simp only [c₁, V₁]
        set d := (t j - t (j - 1))⁻¹
        change ((s₁ - t j) * d) • (γ (t j) - γ (t (j - 1))) =
          ((t j - s₁) * d) • (γ (t (j - 1)) - γ (t j))
        module] at h
      exact h
    have hw_eq : w = c₂ • V₂ := by
      have h := affine_sub_eq_smul hγ_aff htj_mem₂ hs₂
      simpa [w, c₂, V₂, add_sub_cancel_right] using h
    have hu_norm : C₁⁻¹ * (t j - s₁) ≤ ‖u‖ := by
      rw [hu_eq, norm_smul, Real.norm_of_nonneg hc₁, show ‖V₁‖ = ‖γ (t j) - γ (t (j - 1))‖ from
        norm_sub_rev _ _, div_mul_eq_mul_div, mul_div_assoc, mul_comm (t j - s₁)]
      exact mul_le_mul_of_nonneg_right (hspeed j).1 (sub_nonneg.mpr hs₁.2)
    have hw_norm : C₁⁻¹ * (s₂ - t j) ≤ ‖w‖ := by
      have hs₂' : t j ≤ s₂ := by simpa [add_sub_cancel_right] using hs₂.1
      have hsp := (hspeed (j + 1)).1
      simp only [add_sub_cancel_right] at hsp
      rw [hw_eq, norm_smul, Real.norm_of_nonneg hc₂, div_mul_eq_mul_div, mul_div_assoc,
        mul_comm (s₂ - t j)]
      exact mul_le_mul_of_nonneg_right hsp (sub_nonneg.mpr hs₂')
    have hinner_uw : ⟪u, w⟫ ≤ Real.cos α * ‖u‖ * ‖w‖ := by
      rw [hu_eq, hw_eq, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
      calc c₁ * (c₂ * ⟪V₁, V₂⟫)
          = (c₁ * c₂) * ⟪V₁, V₂⟫ := (mul_assoc _ _ _).symm
        _ ≤ (c₁ * c₂) * (Real.cos α * ‖V₁‖ * ‖V₂‖) :=
            mul_le_mul_of_nonneg_left (hangle j) (mul_nonneg hc₁ hc₂)
        _ = Real.cos α * (c₁ * ‖V₁‖) * (c₂ * ‖V₂‖) := by ring
    have hsub_wu : γ s₂ - γ s₁ = w - u := by simp [u, w, sub_sub_sub_cancel_right]
    have hsq_bound : ((1 - Real.cos α) / 2) * (‖u‖ + ‖w‖) ^ 2 ≤ ‖γ s₂ - γ s₁‖ ^ 2 := by
      rw [hsub_wu, norm_sub_sq_real, real_inner_comm]
      nlinarith [sq_nonneg (‖u‖ - ‖w‖), Real.neg_one_le_cos α, hinner_uw]
    have h1_pos : 0 ≤ 1 - Real.cos α := (Real.sqrt_pos.mp hsqrt_pos).le
    have hsqrt_bound :
        (Real.sqrt (1 - Real.cos α) / Real.sqrt 2) * (‖u‖ + ‖w‖) ≤ ‖γ s₂ - γ s₁‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [mul_pow, div_pow, Real.sq_sqrt h1_pos, Real.sq_sqrt zero_le_two]
      exact hsq_bound
    have hsum_uw : C₁⁻¹ * (s₂ - s₁) ≤ ‖u‖ + ‖w‖ := by linarith
    have hsqrt2_le_4 : Real.sqrt 2 ≤ 4 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    calc (Real.sqrt (1 - Real.cos α) / (4 * C₁)) * (s₂ - s₁)
        ≤ (Real.sqrt (1 - Real.cos α) / (Real.sqrt 2 * C₁)) * (s₂ - s₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hslt)
          exact div_le_div_of_nonneg_left hsqrt_pos.le
            (mul_pos (Real.sqrt_pos.mpr two_pos) hC₁)
            (mul_le_mul_of_nonneg_right hsqrt2_le_4 hC₁.le)
      _ = (Real.sqrt (1 - Real.cos α) / Real.sqrt 2) * (C₁⁻¹ * (s₂ - s₁)) := by
          field_simp [hC₁.ne']
      _ ≤ (Real.sqrt (1 - Real.cos α) / Real.sqrt 2) * (‖u‖ + ‖w‖) :=
          mul_le_mul_of_nonneg_left hsum_uw (by positivity)
      _ ≤ ‖γ s₂ - γ s₁‖ := hsqrt_bound

/-- **Doubly infinite piecewise-affine curve bi-Lipschitz criterion, far-away branch**:
if `γ : ℝ → E` is affine on each interval `[t (k - 1), t k]` with segment speeds in `[C₁⁻¹, C₁]`,
consecutive vertex angles at least `α ∈ (0, π]`, non-adjacent segment separation `C₂ > 0`, and
coarse far-away lower bound `C₄⁻¹ * |s₂ - s₁| ≤ ‖γ s₂ - γ s₁‖` whenever `|s₂ - s₁| ≥ C₃`, then `γ`
is globally symmetrically `max (4 * C₁ / √(1 - cos α)) (max C₄ (C₃ / C₂))`-bi-Lipschitz. -/
theorem symmBiLipschitzWith_piecewiseAffine_of_far {t : ℤ → ℝ} {γ : ℝ → E}
    {C₁ C₂ C₃ C₄ α : ℝ} (ht : ∀ k : ℤ, t (k - 1) < t k)
    (hγ_aff : ∀ k : ℤ, ∀ s ∈ Icc (t (k - 1)) (t k),
      γ s = ((t k - s) / (t k - t (k - 1))) • γ (t (k - 1)) +
        ((s - t (k - 1)) / (t k - t (k - 1))) • γ (t k))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hα : α ∈ Ioc 0 Real.pi)
    (hspeed : ∀ k : ℤ,
      C₁⁻¹ ≤ ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ∧
        ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ≤ C₁)
    (hangle : ∀ k : ℤ,
      ⟪γ (t (k - 1)) - γ (t k), γ (t (k + 1)) - γ (t k)⟫ ≤
        Real.cos α * ‖γ (t (k - 1)) - γ (t k)‖ * ‖γ (t (k + 1)) - γ (t k)‖)
    (hsep : ∀ j k : ℤ, 2 ≤ |j - k| →
      ∀ p ∈ segment ℝ (γ (t (j - 1))) (γ (t j)),
      ∀ q ∈ segment ℝ (γ (t (k - 1))) (γ (t k)), C₂ ≤ ‖p - q‖)
    (hC₄ : 0 < C₄)
    (hfar : ∀ s₁ s₂ : ℝ, C₃ ≤ |s₂ - s₁| → C₄⁻¹ * |s₂ - s₁| ≤ ‖γ s₂ - γ s₁‖) :
    SymmBiLipschitzWith (max (4 * C₁ / Real.sqrt (1 - Real.cos α)) (max C₄ (C₃ / C₂))) γ := by
  set L := max (4 * C₁ / Real.sqrt (1 - Real.cos α)) (max C₄ (C₃ / C₂))
  obtain ⟨hsqrt_pos, h2lt⟩ := two_mul_lt_four_mul_div_sqrt_one_sub_cos hC₁ hα
  have hC₁_le_L : C₁ ≤ L := (by linarith : C₁ ≤ 4 * C₁ / Real.sqrt (1 - Real.cos α)).trans
    (le_max_left _ _)
  have hL_pos : 0 < L := hC₁.trans_le hC₁_le_L
  have hstep : ∀ k : ℤ, C₂ / C₁ ≤ t k - t (k - 1) :=
    div_le_sub_of_piecewiseAffine_sep ht hC₁ hspeed hsep
  have hδ : 0 < C₂ / C₁ := div_pos hC₂ hC₁
  have hmono := strictMono_of_pred_lt ht
  have hlower_lt : ∀ s₁ s₂ : ℝ, s₁ < s₂ → L⁻¹ * (s₂ - s₁) ≤ ‖γ s₂ - γ s₁‖ := by
    intro s₁ s₂ hslt
    obtain ⟨j, hj⟩ := exists_mem_Ico_of_sub_ge hδ ht hstep s₁
    obtain ⟨k, hk⟩ := exists_mem_Ioc_of_sub_ge hδ ht hstep s₂
    have hjk_le : j ≤ k := by
      have : t (j - 1) < t k := hj.1.trans_lt (hslt.trans_le hk.2)
      have : j - 1 < k := hmono.lt_iff_lt.mp this
      omega
    by_cases hjk2 : k ≤ j + 1
    · have hjk_cases : k = j ∨ k = j + 1 := by omega
      have hadj := adjacent_lower_bound_piecewiseAffine ht hγ_aff hC₁ hα hspeed hangle hslt.le
        (Ico_subset_Icc_self hj) (Ioc_subset_Icc_self hk) hjk_cases
      have hinv : L⁻¹ ≤ Real.sqrt (1 - Real.cos α) / (4 * C₁) := by
        rw [← inv_div]
        exact inv_anti₀ (div_pos (by positivity) hsqrt_pos) (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right hinv (sub_pos.mpr hslt).le).trans hadj
    · have hsep_jk : 2 ≤ |j - k| := by
        rw [abs_of_neg (by omega), neg_sub]
        omega
      have hC₂_le : C₂ ≤ ‖γ s₂ - γ s₁‖ := by
        rw [norm_sub_rev]
        exact hsep j k hsep_jk _ (affine_mem_segment ht hγ_aff (Ico_subset_Icc_self hj)) _
          (affine_mem_segment ht hγ_aff (Ioc_subset_Icc_self hk))
      by_cases hge : C₃ ≤ s₂ - s₁
      · have hfar' := hfar s₁ s₂ (by rwa [abs_of_pos (sub_pos.mpr hslt)])
        rw [abs_of_pos (sub_pos.mpr hslt)] at hfar'
        have hC₄_le : C₄ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
        exact (mul_le_mul_of_nonneg_right (inv_anti₀ hC₄ hC₄_le) (sub_pos.mpr hslt).le).trans hfar'
      · push Not at hge
        have hratio_le : C₃ / C₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
        have hinv : L⁻¹ ≤ C₂ / C₃ := by
          rw [← inv_div]
          exact inv_anti₀ (div_pos hC₃ hC₂) hratio_le
        calc L⁻¹ * (s₂ - s₁)
            ≤ (C₂ / C₃) * (s₂ - s₁) :=
              mul_le_mul_of_nonneg_right hinv (sub_pos.mpr hslt).le
          _ ≤ (C₂ / C₃) * C₃ := mul_le_mul_of_nonneg_left hge.le (div_pos hC₂ hC₃).le
          _ = C₂ := div_mul_cancel₀ C₂ hC₃.ne'
          _ ≤ ‖γ s₂ - γ s₁‖ := hC₂_le
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨hL_pos, fun x y ↦ ⟨?_, ?_⟩⟩
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hxy), neg_sub, norm_sub_rev]
      exact hlower_lt x y hxy
    · simp only [sub_self, norm_zero, mul_zero, le_refl]
    · rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hyx)]
      exact hlower_lt y x hyx
  · calc ‖γ x - γ y‖ ≤ C₁ * |x - y| :=
          norm_sub_le_of_piecewiseAffine ht hγ_aff hC₁ hC₂ hspeed hsep y x
      _ ≤ L * ‖x - y‖ := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hC₁_le_L (abs_nonneg _)

/-- **Doubly infinite piecewise-affine curve bi-Lipschitz criterion, node branch**:
if `γ : ℝ → E` is affine on each interval `[t (k - 1), t k]` with segment speeds in `[C₁⁻¹, C₁]`,
consecutive vertex angles at least `α ∈ (0, π]`, non-adjacent segment separation `C₂ > 0`, is
symmetrically `C₁`-bi-Lipschitz on `range t`, and satisfies `‖γ (t k) - γ (t (k - 1))‖ ≤ C₃` for
all `k : ℤ`, then `γ` is globally symmetrically
`max (4 * C₁ / √(1 - cos α)) (10 * C₁ * C₃ / C₂)`-bi-Lipschitz. -/
theorem symmBiLipschitzWith_piecewiseAffine_of_nodes {t : ℤ → ℝ} {γ : ℝ → E}
    {C₁ C₂ C₃ α : ℝ} (ht : ∀ k : ℤ, t (k - 1) < t k)
    (hγ_aff : ∀ k : ℤ, ∀ s ∈ Icc (t (k - 1)) (t k),
      γ s = ((t k - s) / (t k - t (k - 1))) • γ (t (k - 1)) +
        ((s - t (k - 1)) / (t k - t (k - 1))) • γ (t k))
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hα : α ∈ Ioc 0 Real.pi)
    (hspeed : ∀ k : ℤ,
      C₁⁻¹ ≤ ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ∧
        ‖γ (t k) - γ (t (k - 1))‖ / (t k - t (k - 1)) ≤ C₁)
    (hangle : ∀ k : ℤ,
      ⟪γ (t (k - 1)) - γ (t k), γ (t (k + 1)) - γ (t k)⟫ ≤
        Real.cos α * ‖γ (t (k - 1)) - γ (t k)‖ * ‖γ (t (k + 1)) - γ (t k)‖)
    (hsep : ∀ j k : ℤ, 2 ≤ |j - k| →
      ∀ p ∈ segment ℝ (γ (t (j - 1))) (γ (t j)),
      ∀ q ∈ segment ℝ (γ (t (k - 1))) (γ (t k)), C₂ ≤ ‖p - q‖)
    (hnode : SymmBiLipschitzOnWith C₁ γ (range t))
    (hstep_norm : ∀ k : ℤ, ‖γ (t k) - γ (t (k - 1))‖ ≤ C₃) :
    SymmBiLipschitzWith (max (4 * C₁ / Real.sqrt (1 - Real.cos α)) (10 * C₁ * C₃ / C₂)) γ := by
  set L := max (4 * C₁ / Real.sqrt (1 - Real.cos α)) (10 * C₁ * C₃ / C₂)
  obtain ⟨hsqrt_pos, h2lt⟩ := two_mul_lt_four_mul_div_sqrt_one_sub_cos hC₁ hα
  have h2C₁_le_L : 2 * C₁ ≤ L := h2lt.le.trans (le_max_left _ _)
  have hC₁_le_L : C₁ ≤ L := (by linarith : C₁ ≤ 2 * C₁).trans h2C₁_le_L
  have hL_pos : 0 < L := hC₁.trans_le hC₁_le_L
  have hstep : ∀ k : ℤ, C₂ / C₁ ≤ t k - t (k - 1) :=
    div_le_sub_of_piecewiseAffine_sep ht hC₁ hspeed hsep
  have hδ : 0 < C₂ / C₁ := div_pos hC₂ hC₁
  have hmono := strictMono_of_pred_lt ht
  have hlower_lt : ∀ s₁ s₂ : ℝ, s₁ < s₂ → L⁻¹ * (s₂ - s₁) ≤ ‖γ s₂ - γ s₁‖ := by
    intro s₁ s₂ hslt
    obtain ⟨j, hj⟩ := exists_mem_Ico_of_sub_ge hδ ht hstep s₁
    obtain ⟨k, hk⟩ := exists_mem_Ioc_of_sub_ge hδ ht hstep s₂
    have hjk_le : j ≤ k := by
      have : t (j - 1) < t k := hj.1.trans_lt (hslt.trans_le hk.2)
      have : j - 1 < k := hmono.lt_iff_lt.mp this
      omega
    by_cases hjk2 : k ≤ j + 1
    · have hjk_cases : k = j ∨ k = j + 1 := by omega
      have hadj := adjacent_lower_bound_piecewiseAffine ht hγ_aff hC₁ hα hspeed hangle hslt.le
        (Ico_subset_Icc_self hj) (Ioc_subset_Icc_self hk) hjk_cases
      have hinv : L⁻¹ ≤ Real.sqrt (1 - Real.cos α) / (4 * C₁) := by
        rw [← inv_div]
        exact inv_anti₀ (div_pos (by positivity) hsqrt_pos) (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right hinv (sub_pos.mpr hslt).le).trans hadj
    · have hsep_jk : 2 ≤ |j - k| := by
        rw [abs_of_neg (by omega), neg_sub]
        omega
      have hC₂_le : C₂ ≤ ‖γ s₂ - γ s₁‖ := by
        rw [norm_sub_rev]
        exact hsep j k hsep_jk _ (affine_mem_segment ht hγ_aff (Ico_subset_Icc_self hj)) _
          (affine_mem_segment ht hγ_aff (Ioc_subset_Icc_self hk))
      have hdt_j : 0 < t j - t (j - 1) := sub_pos.mpr (ht j)
      have hnorm_j : ‖γ (t j) - γ s₁‖ ≤ C₃ := by
        rw [affine_sub_eq_smul hγ_aff (Ico_subset_Icc_self hj) ⟨(ht j).le, le_rfl⟩, norm_smul,
          Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hj.2.le) hdt_j.le)]
        have hfrac : (t j - s₁) / (t j - t (j - 1)) ≤ 1 :=
          (div_le_one hdt_j).mpr (by linarith [hj.1])
        calc ((t j - s₁) / (t j - t (j - 1))) * ‖γ (t j) - γ (t (j - 1))‖
            ≤ 1 * ‖γ (t j) - γ (t (j - 1))‖ :=
              mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
          _ ≤ C₃ := by simpa using hstep_norm j
      have hrem_j : t j - s₁ ≤ C₁ * C₃ := by
        have hlow_j : C₁⁻¹ * (t j - s₁) ≤ ‖γ (t j) - γ s₁‖ := by
          rw [affine_sub_eq_smul hγ_aff (Ico_subset_Icc_self hj) ⟨(ht j).le, le_rfl⟩, norm_smul,
            Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hj.2.le) hdt_j.le),
            div_mul_eq_mul_div, mul_div_assoc, mul_comm (t j - s₁)]
          exact mul_le_mul_of_nonneg_right (hspeed j).1 (sub_nonneg.mpr hj.2.le)
        calc t j - s₁ = C₁ * (C₁⁻¹ * (t j - s₁)) := by field_simp [hC₁.ne']
          _ ≤ C₁ * C₃ := mul_le_mul_of_nonneg_left (hlow_j.trans hnorm_j) hC₁.le
      have hdt_k : 0 < t k - t (k - 1) := sub_pos.mpr (ht k)
      have hnorm_k : ‖γ s₂ - γ (t (k - 1))‖ ≤ C₃ := by
        rw [affine_sub_eq_smul hγ_aff ⟨le_rfl, (ht k).le⟩ (Ioc_subset_Icc_self hk), norm_smul,
          Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hk.1.le) hdt_k.le)]
        have hfrac : (s₂ - t (k - 1)) / (t k - t (k - 1)) ≤ 1 :=
          (div_le_one hdt_k).mpr (by linarith [hk.2])
        calc ((s₂ - t (k - 1)) / (t k - t (k - 1))) * ‖γ (t k) - γ (t (k - 1))‖
            ≤ 1 * ‖γ (t k) - γ (t (k - 1))‖ :=
              mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
          _ ≤ C₃ := by simpa using hstep_norm k
      have hrem_k : s₂ - t (k - 1) ≤ C₁ * C₃ := by
        have hlow_k : C₁⁻¹ * (s₂ - t (k - 1)) ≤ ‖γ s₂ - γ (t (k - 1))‖ := by
          rw [affine_sub_eq_smul hγ_aff ⟨le_rfl, (ht k).le⟩ (Ioc_subset_Icc_self hk), norm_smul,
            Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hk.1.le) hdt_k.le),
            div_mul_eq_mul_div, mul_div_assoc, mul_comm (s₂ - t (k - 1))]
          exact mul_le_mul_of_nonneg_right (hspeed k).1 (sub_nonneg.mpr hk.1.le)
        calc s₂ - t (k - 1) = C₁ * (C₁⁻¹ * (s₂ - t (k - 1))) := by field_simp [hC₁.ne']
          _ ≤ C₁ * C₃ := mul_le_mul_of_nonneg_left (hlow_k.trans hnorm_k) hC₁.le
      by_cases hmid : t (k - 1) - t j < 8 * C₁ * C₃
      · have htot : s₂ - s₁ ≤ 10 * C₁ * C₃ := by linarith
        have hinv : L⁻¹ ≤ C₂ / (10 * C₁ * C₃) := by
          rw [← inv_div]
          exact inv_anti₀ (div_pos (by positivity) hC₂) (le_max_right _ _)
        calc L⁻¹ * (s₂ - s₁)
            ≤ (C₂ / (10 * C₁ * C₃)) * (s₂ - s₁) :=
              mul_le_mul_of_nonneg_right hinv (sub_pos.mpr hslt).le
          _ ≤ (C₂ / (10 * C₁ * C₃)) * (10 * C₁ * C₃) :=
              mul_le_mul_of_nonneg_left htot (div_pos hC₂ (by positivity)).le
          _ = C₂ := div_mul_cancel₀ C₂ (by positivity)
          _ ≤ ‖γ s₂ - γ s₁‖ := hC₂_le
      · push Not at hmid
        have htot_ge : 8 * C₁ * C₃ ≤ s₂ - s₁ := by linarith [hj.2, hk.1]
        have hmid_ge : s₂ - s₁ - 2 * C₁ * C₃ ≤ t (k - 1) - t j := by linarith
        have htj_lt_tk1 : t j < t (k - 1) := hmono (by omega)
        have hnode_dist : C₁⁻¹ * (t (k - 1) - t j) ≤ ‖γ (t (k - 1)) - γ (t j)‖ := by
          have h := hnode.inv_mul_dist_le (mem_range_self (k - 1)) (mem_range_self j)
          simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htj_lt_tk1)] using h
        have htri : ‖γ (t (k - 1)) - γ (t j)‖ ≤ ‖γ s₂ - γ s₁‖ + 2 * C₃ := by
          have h1 : γ (t (k - 1)) - γ (t j) =
              (γ (t (k - 1)) - γ s₂) + (γ s₂ - γ s₁) + (γ s₁ - γ (t j)) := by abel
          rw [h1]
          have h2 : ‖(γ (t (k - 1)) - γ s₂) + (γ s₂ - γ s₁) + (γ s₁ - γ (t j))‖ ≤
              ‖γ (t (k - 1)) - γ s₂‖ + ‖γ s₂ - γ s₁‖ + ‖γ s₁ - γ (t j)‖ :=
            norm_add₃_le
          rw [norm_sub_rev (γ (t (k - 1))) (γ s₂), norm_sub_rev (γ s₁) (γ (t j))] at h2
          linarith
        have hstep1 : C₁⁻¹ * (s₂ - s₁) - 4 * C₃ ≤ ‖γ s₂ - γ s₁‖ := by
          have hmul : C₁⁻¹ * (s₂ - s₁) - 2 * C₃ ≤ C₁⁻¹ * (t (k - 1) - t j) := by
            have := mul_le_mul_of_nonneg_left hmid_ge (inv_nonneg.mpr hC₁.le)
            have hcancel : C₁⁻¹ * (2 * C₁ * C₃) = 2 * C₃ := by field_simp [hC₁.ne']
            linarith
          linarith
        have h4C₃ : 4 * C₃ ≤ (2 * C₁)⁻¹ * (s₂ - s₁) := by
          have := mul_le_mul_of_nonneg_left htot_ge (inv_nonneg.mpr (by positivity : 0 ≤ 2 * C₁))
          have hcancel : (2 * C₁)⁻¹ * (8 * C₁ * C₃) = 4 * C₃ := by
            field_simp [hC₁.ne']
            norm_num
          linarith
        have hhalf : (2 * C₁)⁻¹ * (s₂ - s₁) ≤ C₁⁻¹ * (s₂ - s₁) - 4 * C₃ := by
          have heq : C₁⁻¹ * (s₂ - s₁) = 2 * ((2 * C₁)⁻¹ * (s₂ - s₁)) := by field_simp [hC₁.ne']
          linarith
        have hinv : L⁻¹ ≤ (2 * C₁)⁻¹ := inv_anti₀ (by positivity) h2C₁_le_L
        exact (mul_le_mul_of_nonneg_right hinv (sub_pos.mpr hslt).le).trans (hhalf.trans hstep1)
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨hL_pos, fun x y ↦ ⟨?_, ?_⟩⟩
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hxy), neg_sub, norm_sub_rev]
      exact hlower_lt x y hxy
    · simp only [sub_self, norm_zero, mul_zero, le_refl]
    · rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hyx)]
      exact hlower_lt y x hyx
  · calc ‖γ x - γ y‖ ≤ C₁ * |x - y| :=
          norm_sub_le_of_piecewiseAffine ht hγ_aff hC₁ hC₂ hspeed hsep y x
      _ ≤ L * ‖x - y‖ := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hC₁_le_L (abs_nonneg _)

end InnerProduct

end PiecewiseAffineCurve

end Metric
