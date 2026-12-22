module

public import PaperLib.Analysis.Complex.ConformalGreen
public import PaperLib.Dynamics.HolomorphicSemigroup.KoenigsClassification

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Inner and Outer Sectorial Arguments of Koenigs Domains

This module develops the sectorial geometry and inner/outer angular invariants of planar domains
starlike at infinity (Kourou–Theodosiadis–Zarvalis 2025, Section 3; Betsakos–Karamanlis 2025,
`eq:inner argument`–`eq:lower outer argument`), building directly on the canonical angular sectors
`Complex.openAngleSector`, `Complex.closedAngleSector`, `Complex.halfOpenAngleSectorLeft`, and
`Complex.halfOpenAngleSectorRight` from `PaperLib.Analysis.Complex.ConformalGreen`:

1. **PHS Inner and Outer Sectorial Arguments**:
   - `innerArg Ω := sSup ({0} ∪ {θ ∈ Ioc 0 π | ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω})`
   - `outerArg Ω := sInf {θ ∈ Ioc 0 π | ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ}`
   - Ordering `0 ≤ innerArg Ω ≤ outerArg Ω ≤ π` for domains contained in an upper half-plane
     `q₀ + openAngleSector 0 π` with `Ω.Nonempty`, existence of inscribed sectors for all
     `θ ∈ Ioo 0 (innerArg Ω)` and circumscribed sectors for all `θ ∈ Ioo (outerArg Ω) π`,
     translation invariance, monotonicity, and exact evaluation on `openAngleSector 0 α`
     (`0 < α ≤ π`).
2. **0HS Lower, Upper, and Total Sectorial Arguments**:
   - Using `Ω⁻ = Ω ∩ openAngleSector (-π) 0` and `Ω⁺ = Ω ∩ openAngleSector 0 π`:
     `lowerInnerArg Ω`, `lowerOuterArg Ω`, `upperInnerArg Ω`, `upperOuterArg Ω`,
     `totalInnerArg Ω := lowerInnerArg Ω + upperInnerArg Ω`, and
     `totalOuterArg Ω := lowerOuterArg Ω + upperOuterArg Ω`.
   - Ordering `0 ≤ lowerInnerArg Ω ≤ lowerOuterArg Ω ≤ π`,
     `0 ≤ upperInnerArg Ω ≤ upperOuterArg Ω ≤ π`,
     `0 ≤ totalInnerArg Ω ≤ totalOuterArg Ω ≤ 2 * π`,
     inscribed/circumscribed sector extraction, and exact evaluation on `openAngleSector (-α) β`
     (`0 < α ≤ π`, `0 < β ≤ π`).

## Main declarations

- `Complex.innerArg`, `Complex.outerArg`,
  `Complex.innerArg_nonneg`, `Complex.innerArg_le_pi`,
  `Complex.outerArg_nonneg`, `Complex.outerArg_le_pi`,
  `Complex.innerArg_le_outerArg`,
  `Complex.exists_translate_openAngleSector_subset_of_lt_innerArg`,
  `Complex.exists_subset_translate_openAngleSector_of_outerArg_lt`,
  `Complex.innerArg_openAngleSector`, `Complex.outerArg_openAngleSector`
- `Complex.lowerInnerArg`, `Complex.lowerOuterArg`,
  `Complex.upperInnerArg`, `Complex.upperOuterArg`,
  `Complex.totalInnerArg`, `Complex.totalOuterArg`,
  `Complex.lowerInnerArg_le_lowerOuterArg`,
  `Complex.upperInnerArg_le_upperOuterArg`,
  `Complex.totalInnerArg_le_totalOuterArg`,
  `Complex.exists_translate_openAngleSector_subset_of_lt_lowerInnerArg`,
  `Complex.exists_subset_translate_openAngleSector_of_lowerOuterArg_lt`,
  `Complex.exists_translate_openAngleSector_subset_of_lt_upperInnerArg`,
  `Complex.exists_subset_translate_openAngleSector_of_upperOuterArg_lt`,
  `Complex.lowerInnerArg_openAngleSector`, `Complex.lowerOuterArg_openAngleSector`,
  `Complex.upperInnerArg_openAngleSector`, `Complex.upperOuterArg_openAngleSector`,
  `Complex.totalInnerArg_openAngleSector`, `Complex.totalOuterArg_openAngleSector`

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Sector Geometry Helpers -/

section SectorGeometry

/-- Membership in `openAngleSector 0 π` is equivalent to `0 < w.im`. -/
theorem mem_openAngleSector_zero_pi_iff {w : ℂ} :
    w ∈ openAngleSector 0 Real.pi ↔ 0 < w.im := by
  rw [mem_openAngleSector_iff]
  constructor
  · rintro ⟨_, h0, hpi⟩
    have hsin : 0 < Real.sin w.arg := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at h0
    have him : w.im = ‖w‖ * Real.sin w.arg := by
      rw [Complex.sin_arg]; field_simp [hnorm.ne']
    rw [him]
    exact mul_pos hnorm hsin
  · intro him
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at him; exact lt_irrefl 0 him
    refine ⟨hw0, ?_, ?_⟩
    · have hnn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him.le
      rcases hnn.eq_or_lt with h0 | hpos
      · exfalso; have := (Complex.arg_eq_zero_iff.mp h0.symm).2; linarith
      · exact hpos
    · exact (Complex.arg_le_pi w).lt_of_ne fun hpi ↦ by
        have := (Complex.arg_eq_pi_iff.mp hpi).2; linarith

/-- Membership in `openAngleSector (-π) 0` is equivalent to `w.im < 0`. -/
theorem mem_openAngleSector_neg_pi_zero_iff {w : ℂ} :
    w ∈ openAngleSector (-Real.pi) 0 ↔ w.im < 0 := by
  rw [mem_openAngleSector_iff]
  constructor
  · rintro ⟨_, _, hneg⟩
    exact Complex.arg_neg_iff.mp hneg
  · intro him
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at him; exact lt_irrefl 0 him
    exact ⟨hw0, Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.mpr him⟩

/-- Scaling by a positive real preserves `openAngleSector a b`. -/
theorem ofReal_mul_mem_openAngleSector {a b r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : w ∈ openAngleSector a b) :
    (r : ℂ) * w ∈ openAngleSector a b := by
  rw [mem_openAngleSector_iff] at hw ⊢
  refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hw.1, ?_⟩
  rw [Complex.arg_ofReal_mul hr w]
  exact hw.2

/-- Monotonicity of `openAngleSector a b` in its endpoints. -/
theorem openAngleSector_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    openAngleSector a₁ b₁ ⊆ openAngleSector a₂ b₂ := fun _ hw ↦ by
  rw [mem_openAngleSector_iff] at hw ⊢
  exact ⟨hw.1, ha.trans_lt hw.2.1, hw.2.2.trans_le hb⟩

/-- Polar ray point `r * exp (θ * I)` belongs to `openAngleSector a b` whenever `r > 0` and
`-π ≤ a < θ < b ≤ π`. -/
theorem polar_mem_openAngleSector {a b r θ : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi)
    (hr : 0 < r) (hθ : θ ∈ Ioo a b) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ openAngleSector a b := by
  rw [mem_openAngleSector_iff]
  refine ⟨mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _), ?_⟩
  have hIoc : θ ∈ Ioc (-Real.pi) Real.pi := ⟨ha.trans_lt hθ.1, hθ.2.le.trans hb⟩
  have harg : ((r : ℂ) * Complex.exp ((θ : ℂ) * I)).arg = θ := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr hIoc
  rw [harg]
  exact hθ

/-- If a translated upper sector `q₁ + S(0, θ₁)` is contained in `q₂ + S(0, θ₂)` with
`0 < θ₁ ≤ π`, then `θ₁ ≤ θ₂`. -/
theorem le_of_translate_openAngleSector_zero_subset {θ₁ θ₂ : ℝ} {q₁ q₂ : ℂ}
    (hθ₁_pos : 0 < θ₁) (hθ₁_le : θ₁ ≤ Real.pi)
    (hsub : (q₁ + ·) '' openAngleSector 0 θ₁ ⊆ (q₂ + ·) '' openAngleSector 0 θ₂) :
    θ₁ ≤ θ₂ := by
  by_contra hlt
  push Not at hlt
  set φ : ℝ := (max 0 θ₂ + θ₁) / 2
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith [le_max_left 0 θ₂]
  have hφ_lt : φ < θ₁ := by dsimp [φ]; linarith [max_lt hθ₁_pos hlt]
  have hφ_gt : θ₂ < φ := by dsimp [φ]; linarith [le_max_right 0 θ₂]
  have hφ_lt_pi : φ < Real.pi := hφ_lt.trans_le hθ₁_le
  set u : ℂ := Complex.exp ((φ : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hu_arg : u.arg = φ := by
    have h := Complex.arg_cos_add_sin_mul_I (θ := φ) ⟨by linarith [Real.pi_pos], hφ_lt_pi.le⟩
    rwa [← Complex.exp_mul_I] at h
  have hlim : Tendsto (fun r : ℝ ↦ ((q₁ - q₂) / (r : ℂ) + u)) atTop (𝓝 u) := by
    have h0 : Tendsto (fun r : ℝ ↦ (q₁ - q₂) / (r : ℂ)) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun r : ℝ ↦ ‖(q₁ - q₂) / (r : ℂ)‖) atTop (𝓝 0) := by
        simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa using h0.add_const u
  have hu_slit : u ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [hu_arg]; exact hφ_lt_pi.ne, Complex.exp_ne_zero _⟩
  have harg_lim : Tendsto (fun r : ℝ ↦ ((q₁ - q₂) / (r : ℂ) + u).arg) atTop (𝓝 φ) := by
    rw [← hu_arg]
    exact (Complex.continuousAt_arg hu_slit).tendsto.comp hlim
  have hev := (harg_lim.eventually (Ioi_mem_nhds hφ_gt)).and (eventually_gt_atTop (0 : ℝ))
  obtain ⟨r, hr_arg, hr_pos⟩ := hev.exists
  have hmem1 : (r : ℂ) * u ∈ openAngleSector 0 θ₁ :=
    polar_mem_openAngleSector (by linarith [Real.pi_pos]) hθ₁_le hr_pos ⟨hφ_pos, hφ_lt⟩
  obtain ⟨w, hw, hweq⟩ := hsub ⟨(r : ℂ) * u, hmem1, rfl⟩
  have hw_eq : w = (r : ℂ) * ((q₁ - q₂) / (r : ℂ) + u) := by
    have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
    have hweq' : q₂ + w = q₁ + (r : ℂ) * u := hweq
    have h1 : w = (q₁ - q₂) + (r : ℂ) * u := by linear_combination hweq'
    rw [h1]; field_simp [hr_ne]
  have hw_arg : w.arg = ((q₁ - q₂) / (r : ℂ) + u).arg := by
    rw [hw_eq, Complex.arg_ofReal_mul hr_pos]
  have hw_lt : w.arg < θ₂ := (mem_openAngleSector_iff.mp hw).2.2
  linarith

/-- If a translated lower sector `q₁ + S(-θ₁, 0)` is contained in `q₂ + S(-θ₂, 0)` with
`0 < θ₁ ≤ π`, then `θ₁ ≤ θ₂`. -/
theorem le_of_translate_openAngleSector_neg_subset {θ₁ θ₂ : ℝ} {q₁ q₂ : ℂ}
    (hθ₁_pos : 0 < θ₁) (hθ₁_le : θ₁ ≤ Real.pi)
    (hsub : (q₁ + ·) '' openAngleSector (-θ₁) 0 ⊆ (q₂ + ·) '' openAngleSector (-θ₂) 0) :
    θ₁ ≤ θ₂ := by
  have hsub' : (starRingEnd ℂ q₁ + ·) '' openAngleSector 0 θ₁ ⊆
      (starRingEnd ℂ q₂ + ·) '' openAngleSector 0 θ₂ := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_conj : starRingEnd ℂ w ∈ openAngleSector (-θ₁) 0 := by
      rw [mem_openAngleSector_iff] at hw ⊢
      have hne_pi : w.arg ≠ Real.pi := (hw.2.2.trans_le hθ₁_le).ne
      refine ⟨(map_ne_zero (starRingEnd ℂ)).mpr hw.1, ?_, ?_⟩
      · rw [Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ (hne_pi h).elim)]; linarith [hw.2.2]
      · rw [Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ (hne_pi h).elim)]; linarith [hw.2.1]
    obtain ⟨u, hu, hueq⟩ := hsub ⟨starRingEnd ℂ w, hw_conj, rfl⟩
    refine ⟨starRingEnd ℂ u, ?_, ?_⟩
    · rw [mem_openAngleSector_iff] at hu ⊢
      have hne_pi : u.arg ≠ Real.pi := by linarith [hu.2.2, Real.pi_pos]
      refine ⟨(map_ne_zero (starRingEnd ℂ)).mpr hu.1, ?_, ?_⟩
      · rw [Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ (hne_pi h).elim)]; linarith [hu.2.2]
      · rw [Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ (hne_pi h).elim)]; linarith [hu.2.1]
    · have hc := congrArg (starRingEnd ℂ) hueq
      simpa using hc
  exact le_of_translate_openAngleSector_zero_subset hθ₁_pos hθ₁_le hsub'

/-- Any point `q ∈ ℂ` satisfies `q + S(0, θ)` intersects `S(0, π)` in a set containing a further
translate `q' + S(0, θ)`, and if `0 < θ ≤ π` and `Ω ⊆ q + S(0, θ)` then
`Ω ⊆ q + S(0, θ')` for all `θ' ∈ [θ, π]`. -/
theorem translate_openAngleSector_mono {q : ℂ} {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    (q + ·) '' openAngleSector a₁ b₁ ⊆ (q + ·) '' openAngleSector a₂ b₂ :=
  image_mono (openAngleSector_mono ha hb)

/-- For `0 < α ≤ π`, translating `S(0, α)` by a real shift `q` with `0 ≤ q.im` and `q.re` large
stays inside `S(0, α)`: specifically, for any `q ∈ S(0, α)` we have `q + S(0, α) ⊆ S(0, α)`. -/
theorem translate_openAngleSector_subset_of_mem {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi)
    {q : ℂ} (hq : q ∈ openAngleSector 0 α) :
    (q + ·) '' openAngleSector 0 α ⊆ openAngleSector 0 α := by
  have hconv : Convex ℝ (openAngleSector 0 α) := by
    intro u hu v hv a b ha hb hab
    have hu_im : 0 < u.im := mem_openAngleSector_zero_pi_iff.mp
      (openAngleSector_mono le_rfl hα_le hu)
    have hv_im : 0 < v.im := mem_openAngleSector_zero_pi_iff.mp
      (openAngleSector_mono le_rfl hα_le hv)
    set w : ℂ := a • u + b • v
    have hw_im : 0 < w.im := by
      simp only [w, add_im, Complex.real_smul, im_ofReal_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw_im; exact lt_irrefl 0 hw_im
    have hw_mem_pi := mem_openAngleSector_iff.mp (mem_openAngleSector_zero_pi_iff.mpr hw_im)
    have hw_pos : 0 < w.arg := hw_mem_pi.2.1
    rw [mem_openAngleSector_iff]
    refine ⟨hw0, hw_pos, ?_⟩
    rcases eq_or_lt_of_le hα_le with rfl | hα_lt
    · exact hw_mem_pi.2.2
    · -- For `0 < α < π`, `z ∈ S(0, α) ↔ 0 < z.im ∧ z.im * cos α < z.re * sin α`!
      have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
      have hchar : ∀ z : ℂ, 0 < z.im →
          (z.arg < α ↔ z.im * Real.cos α < z.re * Real.sin α) := fun z hz ↦ by
        have hz_mem := mem_openAngleSector_iff.mp (mem_openAngleSector_zero_pi_iff.mpr hz)
        have hz_pos : 0 < z.arg := hz_mem.2.1
        have hz_lt : z.arg < Real.pi := hz_mem.2.2
        have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ by rw [h0, zero_im] at hz; linarith
        have hre_z : z.re = ‖z‖ * Real.cos z.arg := by
          rw [Complex.cos_arg (norm_pos_iff.mp hnorm_pos)]; field_simp [hnorm_pos.ne']
        have him_z : z.im = ‖z‖ * Real.sin z.arg := by
          rw [Complex.sin_arg]; field_simp [hnorm_pos.ne']
        have hdiff : z.re * Real.sin α - z.im * Real.cos α = ‖z‖ * Real.sin (α - z.arg) := by
          rw [hre_z, him_z, Real.sin_sub]; ring
        constructor
        · intro hlt
          have hsin_sub : 0 < Real.sin (α - z.arg) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          linarith [mul_pos hnorm_pos hsin_sub]
        · intro hineq
          have hsin_sub : 0 < Real.sin (α - z.arg) :=
            pos_of_mul_pos_right (by linarith) hnorm_pos.le
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · simp at hsin_sub
          · have hpos_diff : 0 < Real.sin (z.arg - α) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            have hneg : Real.sin (α - z.arg) < 0 := by
              rw [show α - z.arg = -(z.arg - α) by ring, Real.sin_neg]
              linarith
            linarith
      have hu_in := (hchar u hu_im).mp (mem_openAngleSector_iff.mp hu).2.2
      have hv_in := (hchar v hv_im).mp (mem_openAngleSector_iff.mp hv).2.2
      rw [hchar w hw_im]
      simp only [w, add_re, add_im, Complex.real_smul, re_ofReal_mul, im_ofReal_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
  rintro _ ⟨w, hw, rfl⟩
  have hmid : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • w ∈ openAngleSector 0 α :=
    hconv hq hw (by norm_num) (by norm_num) (by norm_num)
  have hscale := ofReal_mul_mem_openAngleSector (show (0 : ℝ) < 2 by norm_num) hmid
  have heq : ((2 : ℝ) : ℂ) * ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • w) = q + w := by
    simp [Complex.real_smul]; ring
  rwa [heq] at hscale

end SectorGeometry

/-! ### Section 2: PHS Inner and Outer Sectorial Arguments -/

section PHSArguments

/-- The **inner argument** `innerArg Ω` of a planar domain `Ω ⊆ ℂ` (typically a PHS Koenigs domain
in the upper half-plane `openAngleSector 0 π`):
`sSup ({0} ∪ {θ ∈ Ioc 0 π | ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω})`. -/
@[expose] noncomputable def innerArg (Ω : Set ℂ) : ℝ :=
  sSup ({(0 : ℝ)} ∪ {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω})

/-- Definitional formula for `Complex.innerArg`. -/
theorem innerArg_def (Ω : Set ℂ) :
    innerArg Ω =
      sSup ({(0 : ℝ)} ∪
        {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω}) := rfl

/-- The **outer argument** `outerArg Ω` of a planar domain `Ω ⊆ ℂ` (typically a PHS Koenigs domain
in the upper half-plane `openAngleSector 0 π`):
`sInf {θ ∈ Ioc 0 π | ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ}`. -/
@[expose] noncomputable def outerArg (Ω : Set ℂ) : ℝ :=
  sInf {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ}

/-- Definitional formula for `Complex.outerArg`. -/
theorem outerArg_def (Ω : Set ℂ) :
    outerArg Ω =
      sInf {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ} := rfl

private lemma innerArgSet_bddAbove (Ω : Set ℂ) :
    BddAbove ({(0 : ℝ)} ∪
      {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω}) :=
  ⟨Real.pi, by
    rintro θ (rfl | ⟨hθ, _⟩)
    · exact Real.pi_pos.le
    · exact hθ.2⟩

private lemma innerArgSet_nonempty (Ω : Set ℂ) :
    ({(0 : ℝ)} ∪
      {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω}).Nonempty :=
  ⟨0, Or.inl rfl⟩

/-- `0 ≤ innerArg Ω` for every `Ω ⊆ ℂ`. -/
theorem innerArg_nonneg (Ω : Set ℂ) : 0 ≤ innerArg Ω :=
  le_csSup (innerArgSet_bddAbove Ω) (Or.inl rfl)

/-- `innerArg Ω ≤ Real.pi` for every `Ω ⊆ ℂ`. -/
theorem innerArg_le_pi (Ω : Set ℂ) : innerArg Ω ≤ Real.pi :=
  csSup_le (innerArgSet_nonempty Ω) (by
    rintro θ (rfl | ⟨hθ, _⟩)
    · exact Real.pi_pos.le
    · exact hθ.2)

/-- `0 ≤ outerArg Ω` for every `Ω ⊆ ℂ`. -/
theorem outerArg_nonneg (Ω : Set ℂ) : 0 ≤ outerArg Ω := by
  rw [outerArg_def]
  exact Real.sInf_nonneg fun θ hθ ↦ hθ.1.1.le

/-- If `Ω` is contained in some translated upper half-plane `(q₀ + ·) '' openAngleSector 0 π`,
then `outerArg Ω ≤ Real.pi`. -/
theorem outerArg_le_pi_of_subset_uhp {Ω : Set ℂ} {q₀ : ℂ}
    (hsub : Ω ⊆ (q₀ + ·) '' openAngleSector 0 Real.pi) :
    outerArg Ω ≤ Real.pi := by
  rw [outerArg_def]
  exact csInf_le ⟨0, fun θ hθ ↦ hθ.1.1.le⟩ ⟨⟨Real.pi_pos, le_rfl⟩, q₀, hsub⟩

/-- If `Ω ⊆ openAngleSector 0 π`, then `outerArg Ω ≤ Real.pi`. -/
theorem outerArg_le_pi {Ω : Set ℂ} (hsub : Ω ⊆ openAngleSector 0 Real.pi) :
    outerArg Ω ≤ Real.pi :=
  outerArg_le_pi_of_subset_uhp (q₀ := 0) (by simpa using hsub)

/-- Fundamental ordering `innerArg Ω ≤ outerArg Ω` whenever `Ω` is contained in a translated upper
half-plane `(q₀ + ·) '' openAngleSector 0 π`. -/
theorem innerArg_le_outerArg_of_subset_uhp {Ω : Set ℂ} {q₀ : ℂ}
    (hsub : Ω ⊆ (q₀ + ·) '' openAngleSector 0 Real.pi) :
    innerArg Ω ≤ outerArg Ω := by
  rw [innerArg_def, outerArg_def]
  have hne : {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ}.Nonempty :=
    ⟨Real.pi, ⟨Real.pi_pos, le_rfl⟩, q₀, hsub⟩
  refine csSup_le (innerArgSet_nonempty Ω) ?_
  rintro θ₁ (rfl | ⟨hθ₁, q₁, hq₁⟩)
  · exact Real.sInf_nonneg fun θ hθ ↦ hθ.1.1.le
  · refine le_csInf hne ?_
    rintro θ₂ ⟨hθ₂, q₂, hq₂⟩
    exact le_of_translate_openAngleSector_zero_subset hθ₁.1 hθ₁.2 (hq₁.trans hq₂)

/-- Fundamental ordering `innerArg Ω ≤ outerArg Ω` whenever `Ω ⊆ openAngleSector 0 π`. -/
theorem innerArg_le_outerArg {Ω : Set ℂ} (hsub : Ω ⊆ openAngleSector 0 Real.pi) :
    innerArg Ω ≤ outerArg Ω :=
  innerArg_le_outerArg_of_subset_uhp (q₀ := 0) (by simpa using hsub)

/-- Inscribed sector extraction: for every `θ ∈ Ioo 0 (innerArg Ω)`, there exists `q : ℂ` such
that `(q + ·) '' openAngleSector 0 θ ⊆ Ω`. -/
theorem exists_translate_openAngleSector_subset_of_lt_innerArg {Ω : Set ℂ} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < innerArg Ω) :
    ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω := by
  obtain ⟨θ', hθ'mem, hθ_lt'⟩ := (lt_csSup_iff (innerArgSet_bddAbove Ω)
    (innerArgSet_nonempty Ω)).mp hθ_lt
  rcases hθ'mem with rfl | ⟨_, q, hq⟩
  · linarith
  · exact ⟨q, (translate_openAngleSector_mono le_rfl hθ_lt'.le).trans hq⟩

/-- Circumscribed sector extraction: if `Ω ⊆ (q₀ + ·) '' openAngleSector 0 π`, then for every
`θ ∈ Ioo (outerArg Ω) π`, there exists `q : ℂ` such that `Ω ⊆ (q + ·) '' openAngleSector 0 θ`. -/
theorem exists_subset_translate_openAngleSector_of_outerArg_lt {Ω : Set ℂ} {q₀ : ℂ}
    (hsub : Ω ⊆ (q₀ + ·) '' openAngleSector 0 Real.pi) {θ : ℝ}
    (hθ_gt : outerArg Ω < θ) :
    ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ := by
  have hne : {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ}.Nonempty :=
    ⟨Real.pi, ⟨Real.pi_pos, le_rfl⟩, q₀, hsub⟩
  have hbdd : BddBelow {θ ∈ Ioc (0 : ℝ) Real.pi | ∃ q : ℂ, Ω ⊆ (q + ·) '' openAngleSector 0 θ} :=
    ⟨0, fun φ hφ ↦ hφ.1.1.le⟩
  obtain ⟨θ', ⟨_, q, hq⟩, hθ'lt⟩ := (csInf_lt_iff hbdd hne).mp hθ_gt
  exact ⟨q, hq.trans (translate_openAngleSector_mono le_rfl hθ'lt.le)⟩

/-- Translation invariance of `Complex.innerArg`. -/
theorem innerArg_translate (c : ℂ) (Ω : Set ℂ) :
    innerArg ((c + ·) '' Ω) = innerArg Ω := by
  rw [innerArg_def, innerArg_def]
  congr 2
  ext θ
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - c, fun w hw ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hw
    have hmem : q + u ∈ (c + ·) '' Ω := hq ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hvq⟩ := hmem
    have hvq' : c + v = q + u := hvq
    have hveq : q - c + u = v := by linear_combination -hvq'
    simpa only [hveq] using hv
  · rintro ⟨q, hq⟩
    refine ⟨c + q, fun w hw ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨q + u, hq ⟨u, hu, rfl⟩, by ring⟩

/-- Translation invariance of `Complex.outerArg`. -/
theorem outerArg_translate (c : ℂ) (Ω : Set ℂ) :
    outerArg ((c + ·) '' Ω) = outerArg Ω := by
  rw [outerArg_def, outerArg_def]
  congr 1
  ext θ
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - c, fun w hw ↦ ?_⟩
    obtain ⟨u, hu, hueq⟩ := hq ⟨w, hw, rfl⟩
    exact ⟨u, hu, by linear_combination hueq⟩
  · rintro ⟨q, hq⟩
    refine ⟨c + q, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hueq⟩ := hq hw
    exact ⟨u, hu, by linear_combination hueq⟩

/-- Monotonicity of `Complex.innerArg`. -/
theorem innerArg_mono {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂) : innerArg Ω₁ ≤ innerArg Ω₂ := by
  rw [innerArg_def, innerArg_def]
  refine csSup_le_csSup (innerArgSet_bddAbove Ω₂) (innerArgSet_nonempty Ω₁) ?_
  rintro θ (rfl | ⟨hθ, q, hq⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨hθ, q, hq.trans hsub⟩

/-- Monotonicity of `Complex.outerArg` on domains inside a translated upper half-plane. -/
theorem outerArg_mono {Ω₁ Ω₂ : Set ℂ} {q₀ : ℂ} (hsub : Ω₁ ⊆ Ω₂)
    (hΩ₂ : Ω₂ ⊆ (q₀ + ·) '' openAngleSector 0 Real.pi) :
    outerArg Ω₁ ≤ outerArg Ω₂ := by
  rw [outerArg_def, outerArg_def]
  refine csInf_le_csInf ⟨0, fun θ hθ ↦ hθ.1.1.le⟩
    ⟨Real.pi, ⟨Real.pi_pos, le_rfl⟩, q₀, hΩ₂⟩ ?_
  rintro θ ⟨hθ, q, hq⟩
  exact ⟨hθ, q, hsub.trans hq⟩

/-- Exact inner argument of an open angular sector `openAngleSector 0 α` (`0 < α ≤ π`). -/
@[simp]
theorem innerArg_openAngleSector {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi) :
    innerArg (openAngleSector 0 α) = α := by
  apply le_antisymm
  · rw [innerArg_def]
    refine csSup_le (innerArgSet_nonempty _) ?_
    rintro θ (rfl | ⟨hθ, q, hq⟩)
    · exact hα_pos.le
    · have hq' : (q + ·) '' openAngleSector 0 θ ⊆ (0 + ·) '' openAngleSector 0 α := by
        simpa using hq
      exact le_of_translate_openAngleSector_zero_subset hθ.1 hθ.2 hq'
  · rw [innerArg_def]
    exact le_csSup (innerArgSet_bddAbove _) (Or.inr ⟨⟨hα_pos, hα_le⟩, 0, by simp⟩)

/-- Exact outer argument of an open angular sector `openAngleSector 0 α` (`0 < α ≤ π`). -/
@[simp]
theorem outerArg_openAngleSector {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi) :
    outerArg (openAngleSector 0 α) = α := by
  apply le_antisymm
  · rw [outerArg_def]
    exact csInf_le ⟨0, fun θ hθ ↦ hθ.1.1.le⟩ ⟨⟨hα_pos, hα_le⟩, 0, by simp⟩
  · rw [outerArg_def]
    refine le_csInf ⟨α, ⟨hα_pos, hα_le⟩, 0, by simp⟩ ?_
    rintro θ ⟨hθ, q, hq⟩
    have hq' : (0 + ·) '' openAngleSector 0 α ⊆ (q + ·) '' openAngleSector 0 θ := by
      simpa using hq
    exact le_of_translate_openAngleSector_zero_subset hα_pos hα_le hq'

end PHSArguments

/-! ### Section 3: 0HS Lower, Upper, and Total Sectorial Arguments -/

section ZHSArguments

/-- The **lower inner argument** `lowerInnerArg Ω` of a planar domain `Ω ⊆ ℂ` (typically a 0HS
Koenigs domain in the slit plane `openAngleSector (-π) π`), computed on
`Ω⁻ = Ω ∩ openAngleSector (-π) 0`. -/
@[expose] noncomputable def lowerInnerArg (Ω : Set ℂ) : ℝ :=
  sSup ({(0 : ℝ)} ∪ {θ ∈ Ioc (0 : ℝ) Real.pi |
    ∃ q : ℂ, (q + ·) '' openAngleSector (-θ) 0 ⊆ Ω ∩ openAngleSector (-Real.pi) 0})

/-- Definitional formula for `Complex.lowerInnerArg`. -/
theorem lowerInnerArg_def (Ω : Set ℂ) :
    lowerInnerArg Ω =
      sSup ({(0 : ℝ)} ∪ {θ ∈ Ioc (0 : ℝ) Real.pi |
        ∃ q : ℂ, (q + ·) '' openAngleSector (-θ) 0 ⊆ Ω ∩ openAngleSector (-Real.pi) 0}) := rfl

/-- The **lower outer argument** `lowerOuterArg Ω` of a planar domain `Ω ⊆ ℂ`, computed on
`Ω⁻ = Ω ∩ openAngleSector (-π) 0`. -/
@[expose] noncomputable def lowerOuterArg (Ω : Set ℂ) : ℝ :=
  sInf {θ ∈ Ioc (0 : ℝ) Real.pi |
    ∃ q : ℂ, Ω ∩ openAngleSector (-Real.pi) 0 ⊆ (q + ·) '' openAngleSector (-θ) 0}

/-- Definitional formula for `Complex.lowerOuterArg`. -/
theorem lowerOuterArg_def (Ω : Set ℂ) :
    lowerOuterArg Ω =
      sInf {θ ∈ Ioc (0 : ℝ) Real.pi |
        ∃ q : ℂ, Ω ∩ openAngleSector (-Real.pi) 0 ⊆ (q + ·) '' openAngleSector (-θ) 0} := rfl

/-- The **upper inner argument** `upperInnerArg Ω` of a planar domain `Ω ⊆ ℂ`, defined as
`innerArg (Ω ∩ openAngleSector 0 π)`. -/
@[expose] noncomputable def upperInnerArg (Ω : Set ℂ) : ℝ :=
  innerArg (Ω ∩ openAngleSector 0 Real.pi)

/-- Definitional formula for `Complex.upperInnerArg`. -/
theorem upperInnerArg_def (Ω : Set ℂ) :
    upperInnerArg Ω = innerArg (Ω ∩ openAngleSector 0 Real.pi) := rfl

/-- The **upper outer argument** `upperOuterArg Ω` of a planar domain `Ω ⊆ ℂ`, defined as
`outerArg (Ω ∩ openAngleSector 0 π)`. -/
@[expose] noncomputable def upperOuterArg (Ω : Set ℂ) : ℝ :=
  outerArg (Ω ∩ openAngleSector 0 Real.pi)

/-- Definitional formula for `Complex.upperOuterArg`. -/
theorem upperOuterArg_def (Ω : Set ℂ) :
    upperOuterArg Ω = outerArg (Ω ∩ openAngleSector 0 Real.pi) := rfl

/-- The **total inner argument** `totalInnerArg Ω := lowerInnerArg Ω + upperInnerArg Ω` of a
planar domain `Ω ⊆ ℂ` (typically a 0HS Koenigs domain in `openAngleSector (-π) π`). -/
@[expose] noncomputable def totalInnerArg (Ω : Set ℂ) : ℝ :=
  lowerInnerArg Ω + upperInnerArg Ω

/-- Definitional formula for `Complex.totalInnerArg`. -/
theorem totalInnerArg_def (Ω : Set ℂ) :
    totalInnerArg Ω = lowerInnerArg Ω + upperInnerArg Ω := rfl

/-- The **total outer argument** `totalOuterArg Ω := lowerOuterArg Ω + upperOuterArg Ω` of a
planar domain `Ω ⊆ ℂ` (typically a 0HS Koenigs domain in `openAngleSector (-π) π`). -/
@[expose] noncomputable def totalOuterArg (Ω : Set ℂ) : ℝ :=
  lowerOuterArg Ω + upperOuterArg Ω

/-- Definitional formula for `Complex.totalOuterArg`. -/
theorem totalOuterArg_def (Ω : Set ℂ) :
    totalOuterArg Ω = lowerOuterArg Ω + upperOuterArg Ω := rfl

private lemma lowerInnerArgSet_bddAbove (Ω : Set ℂ) :
    BddAbove ({(0 : ℝ)} ∪ {θ ∈ Ioc (0 : ℝ) Real.pi |
      ∃ q : ℂ, (q + ·) '' openAngleSector (-θ) 0 ⊆ Ω ∩ openAngleSector (-Real.pi) 0}) :=
  ⟨Real.pi, by
    rintro θ (rfl | ⟨hθ, _⟩)
    · exact Real.pi_pos.le
    · exact hθ.2⟩

private lemma lowerInnerArgSet_nonempty (Ω : Set ℂ) :
    ({(0 : ℝ)} ∪ {θ ∈ Ioc (0 : ℝ) Real.pi |
      ∃ q : ℂ, (q + ·) '' openAngleSector (-θ) 0 ⊆ Ω ∩ openAngleSector (-Real.pi) 0}).Nonempty :=
  ⟨0, Or.inl rfl⟩

private lemma lowerOuterArgSet_nonempty (Ω : Set ℂ) :
    {θ ∈ Ioc (0 : ℝ) Real.pi |
      ∃ q : ℂ, Ω ∩ openAngleSector (-Real.pi) 0 ⊆ (q + ·) '' openAngleSector (-θ) 0}.Nonempty :=
  ⟨Real.pi, ⟨Real.pi_pos, le_rfl⟩, 0, by simp⟩

/-- `0 ≤ lowerInnerArg Ω`. -/
theorem lowerInnerArg_nonneg (Ω : Set ℂ) : 0 ≤ lowerInnerArg Ω :=
  le_csSup (lowerInnerArgSet_bddAbove Ω) (Or.inl rfl)

/-- `lowerInnerArg Ω ≤ Real.pi`. -/
theorem lowerInnerArg_le_pi (Ω : Set ℂ) : lowerInnerArg Ω ≤ Real.pi :=
  csSup_le (lowerInnerArgSet_nonempty Ω) (by
    rintro θ (rfl | ⟨hθ, _⟩)
    · exact Real.pi_pos.le
    · exact hθ.2)

/-- `0 ≤ lowerOuterArg Ω`. -/
theorem lowerOuterArg_nonneg (Ω : Set ℂ) : 0 ≤ lowerOuterArg Ω := by
  rw [lowerOuterArg_def]
  exact Real.sInf_nonneg fun θ hθ ↦ hθ.1.1.le

/-- `lowerOuterArg Ω ≤ Real.pi`. -/
theorem lowerOuterArg_le_pi (Ω : Set ℂ) : lowerOuterArg Ω ≤ Real.pi := by
  rw [lowerOuterArg_def]
  exact csInf_le ⟨0, fun θ hθ ↦ hθ.1.1.le⟩ ⟨⟨Real.pi_pos, le_rfl⟩, 0, by simp⟩

/-- `lowerInnerArg Ω ≤ lowerOuterArg Ω`. -/
theorem lowerInnerArg_le_lowerOuterArg (Ω : Set ℂ) : lowerInnerArg Ω ≤ lowerOuterArg Ω := by
  rw [lowerInnerArg_def, lowerOuterArg_def]
  refine csSup_le (lowerInnerArgSet_nonempty Ω) ?_
  rintro θ₁ (rfl | ⟨hθ₁, q₁, hq₁⟩)
  · exact Real.sInf_nonneg fun θ hθ ↦ hθ.1.1.le
  · refine le_csInf (lowerOuterArgSet_nonempty Ω) ?_
    rintro θ₂ ⟨hθ₂, q₂, hq₂⟩
    exact le_of_translate_openAngleSector_neg_subset hθ₁.1 hθ₁.2 (hq₁.trans hq₂)

/-- `0 ≤ upperInnerArg Ω`. -/
theorem upperInnerArg_nonneg (Ω : Set ℂ) : 0 ≤ upperInnerArg Ω :=
  innerArg_nonneg _

/-- `upperInnerArg Ω ≤ Real.pi`. -/
theorem upperInnerArg_le_pi (Ω : Set ℂ) : upperInnerArg Ω ≤ Real.pi :=
  innerArg_le_pi _

/-- `0 ≤ upperOuterArg Ω`. -/
theorem upperOuterArg_nonneg (Ω : Set ℂ) : 0 ≤ upperOuterArg Ω :=
  outerArg_nonneg _

/-- `upperOuterArg Ω ≤ Real.pi`. -/
theorem upperOuterArg_le_pi (Ω : Set ℂ) : upperOuterArg Ω ≤ Real.pi :=
  outerArg_le_pi inter_subset_right

/-- `upperInnerArg Ω ≤ upperOuterArg Ω`. -/
theorem upperInnerArg_le_upperOuterArg (Ω : Set ℂ) : upperInnerArg Ω ≤ upperOuterArg Ω :=
  innerArg_le_outerArg inter_subset_right

/-- `0 ≤ totalInnerArg Ω ≤ totalOuterArg Ω ≤ 2 * Real.pi`. -/
theorem totalInnerArg_le_totalOuterArg (Ω : Set ℂ) :
    0 ≤ totalInnerArg Ω ∧ totalInnerArg Ω ≤ totalOuterArg Ω ∧ totalOuterArg Ω ≤ 2 * Real.pi := by
  rw [totalInnerArg_def, totalOuterArg_def]
  refine ⟨add_nonneg (lowerInnerArg_nonneg Ω) (upperInnerArg_nonneg Ω),
    add_le_add (lowerInnerArg_le_lowerOuterArg Ω) (upperInnerArg_le_upperOuterArg Ω), ?_⟩
  linarith [lowerOuterArg_le_pi Ω, upperOuterArg_le_pi Ω]

/-- Inscribed lower sector extraction for any `θ ∈ Ioo 0 (lowerInnerArg Ω)`. -/
theorem exists_translate_openAngleSector_subset_of_lt_lowerInnerArg {Ω : Set ℂ} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < lowerInnerArg Ω) :
    ∃ q : ℂ, (q + ·) '' openAngleSector (-θ) 0 ⊆ Ω ∩ openAngleSector (-Real.pi) 0 := by
  obtain ⟨θ', hθ'mem, hθ_lt'⟩ := (lt_csSup_iff (lowerInnerArgSet_bddAbove Ω)
    (lowerInnerArgSet_nonempty Ω)).mp hθ_lt
  rcases hθ'mem with rfl | ⟨_, q, hq⟩
  · linarith
  · exact ⟨q, (translate_openAngleSector_mono (neg_le_neg hθ_lt'.le) le_rfl).trans hq⟩

/-- Circumscribed lower sector extraction for any `θ > lowerOuterArg Ω`. -/
theorem exists_subset_translate_openAngleSector_of_lowerOuterArg_lt {Ω : Set ℂ} {θ : ℝ}
    (hθ_gt : lowerOuterArg Ω < θ) :
    ∃ q : ℂ, Ω ∩ openAngleSector (-Real.pi) 0 ⊆ (q + ·) '' openAngleSector (-θ) 0 := by
  have hbdd : BddBelow {θ ∈ Ioc (0 : ℝ) Real.pi |
      ∃ q : ℂ, Ω ∩ openAngleSector (-Real.pi) 0 ⊆ (q + ·) '' openAngleSector (-θ) 0} :=
    ⟨0, fun φ hφ ↦ hφ.1.1.le⟩
  obtain ⟨θ', ⟨_, q, hq⟩, hθ'lt⟩ := (csInf_lt_iff hbdd (lowerOuterArgSet_nonempty Ω)).mp hθ_gt
  exact ⟨q, hq.trans (translate_openAngleSector_mono (neg_le_neg hθ'lt.le) le_rfl)⟩

/-- Inscribed upper sector extraction for any `θ ∈ Ioo 0 (upperInnerArg Ω)`. -/
theorem exists_translate_openAngleSector_subset_of_lt_upperInnerArg {Ω : Set ℂ} {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < upperInnerArg Ω) :
    ∃ q : ℂ, (q + ·) '' openAngleSector 0 θ ⊆ Ω ∩ openAngleSector 0 Real.pi :=
  exists_translate_openAngleSector_subset_of_lt_innerArg hθ_pos hθ_lt

/-- Circumscribed upper sector extraction for any `θ > upperOuterArg Ω`. -/
theorem exists_subset_translate_openAngleSector_of_upperOuterArg_lt {Ω : Set ℂ} {θ : ℝ}
    (hθ_gt : upperOuterArg Ω < θ) :
    ∃ q : ℂ, Ω ∩ openAngleSector 0 Real.pi ⊆ (q + ·) '' openAngleSector 0 θ :=
  exists_subset_translate_openAngleSector_of_outerArg_lt (q₀ := 0) (by simp) hθ_gt

/-- Exact lower inner argument of `openAngleSector (-α) β` (`0 < α ≤ π`, `0 ≤ β ≤ π`). -/
@[simp]
theorem lowerInnerArg_openAngleSector {α β : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi)
    (hβ_nn : 0 ≤ β) :
    lowerInnerArg (openAngleSector (-α) β) = α := by
  have hinter : openAngleSector (-α) β ∩ openAngleSector (-Real.pi) 0 = openAngleSector (-α) 0 := by
    ext w
    simp only [mem_inter_iff, mem_openAngleSector_iff]
    constructor
    · rintro ⟨⟨hw0, h1, _⟩, ⟨_, _, h4⟩⟩; exact ⟨hw0, h1, h4⟩
    · rintro ⟨hw0, h1, h2⟩
      exact ⟨⟨hw0, h1, h2.trans_le hβ_nn⟩, ⟨hw0, by linarith, h2⟩⟩
  rw [lowerInnerArg_def, hinter]
  apply le_antisymm
  · refine csSup_le (by exact ⟨0, Or.inl rfl⟩) ?_
    rintro θ (rfl | ⟨hθ, q, hq⟩)
    · exact hα_pos.le
    · have hq' : (q + ·) '' openAngleSector (-θ) 0 ⊆ (0 + ·) '' openAngleSector (-α) 0 := by
        simpa using hq
      exact le_of_translate_openAngleSector_neg_subset hθ.1 hθ.2 hq'
  · exact le_csSup ⟨Real.pi, by rintro θ (rfl | ⟨hθ, _⟩); exacts [Real.pi_pos.le, hθ.2]⟩
      (Or.inr ⟨⟨hα_pos, hα_le⟩, 0, by simp⟩)

/-- Exact lower outer argument of `openAngleSector (-α) β` (`0 < α ≤ π`, `0 ≤ β ≤ π`). -/
@[simp]
theorem lowerOuterArg_openAngleSector {α β : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi)
    (hβ_nn : 0 ≤ β) :
    lowerOuterArg (openAngleSector (-α) β) = α := by
  have hinter : openAngleSector (-α) β ∩ openAngleSector (-Real.pi) 0 = openAngleSector (-α) 0 := by
    ext w
    simp only [mem_inter_iff, mem_openAngleSector_iff]
    constructor
    · rintro ⟨⟨hw0, h1, _⟩, ⟨_, _, h4⟩⟩; exact ⟨hw0, h1, h4⟩
    · rintro ⟨hw0, h1, h2⟩
      exact ⟨⟨hw0, h1, h2.trans_le hβ_nn⟩, ⟨hw0, by linarith, h2⟩⟩
  rw [lowerOuterArg_def, hinter]
  apply le_antisymm
  · exact csInf_le ⟨0, fun θ hθ ↦ hθ.1.1.le⟩ ⟨⟨hα_pos, hα_le⟩, 0, by simp⟩
  · refine le_csInf ⟨α, ⟨hα_pos, hα_le⟩, 0, by simp⟩ ?_
    rintro θ ⟨hθ, q, hq⟩
    have hq' : (0 + ·) '' openAngleSector (-α) 0 ⊆ (q + ·) '' openAngleSector (-θ) 0 := by
      simpa using hq
    exact le_of_translate_openAngleSector_neg_subset hα_pos hα_le hq'

/-- Exact upper inner argument of `openAngleSector a β` (`a ≤ 0`, `0 < β ≤ π`). -/
@[simp]
theorem upperInnerArg_openAngleSector {a β : ℝ} (ha : a ≤ 0) (hβ_pos : 0 < β)
    (hβ_le : β ≤ Real.pi) :
    upperInnerArg (openAngleSector a β) = β := by
  have hinter : openAngleSector a β ∩ openAngleSector 0 Real.pi = openAngleSector 0 β := by
    ext w
    simp only [mem_inter_iff, mem_openAngleSector_iff]
    constructor
    · rintro ⟨⟨hw0, _, h2⟩, ⟨_, h3, _⟩⟩; exact ⟨hw0, h3, h2⟩
    · rintro ⟨hw0, h1, h2⟩
      exact ⟨⟨hw0, ha.trans_lt h1, h2⟩, ⟨hw0, h1, h2.trans_le hβ_le⟩⟩
  rw [upperInnerArg_def, hinter]
  exact innerArg_openAngleSector hβ_pos hβ_le

/-- Exact upper outer argument of `openAngleSector a β` (`a ≤ 0`, `0 < β ≤ π`). -/
@[simp]
theorem upperOuterArg_openAngleSector {a β : ℝ} (ha : a ≤ 0) (hβ_pos : 0 < β)
    (hβ_le : β ≤ Real.pi) :
    upperOuterArg (openAngleSector a β) = β := by
  have hinter : openAngleSector a β ∩ openAngleSector 0 Real.pi = openAngleSector 0 β := by
    ext w
    simp only [mem_inter_iff, mem_openAngleSector_iff]
    constructor
    · rintro ⟨⟨hw0, _, h2⟩, ⟨_, h3, _⟩⟩; exact ⟨hw0, h3, h2⟩
    · rintro ⟨hw0, h1, h2⟩
      exact ⟨⟨hw0, ha.trans_lt h1, h2⟩, ⟨hw0, h1, h2.trans_le hβ_le⟩⟩
  rw [upperOuterArg_def, hinter]
  exact outerArg_openAngleSector hβ_pos hβ_le

/-- Exact total inner argument of `openAngleSector (-α) β` (`0 < α ≤ π`, `0 < β ≤ π`). -/
@[simp]
theorem totalInnerArg_openAngleSector {α β : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi)
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) :
    totalInnerArg (openAngleSector (-α) β) = α + β := by
  rw [totalInnerArg_def, lowerInnerArg_openAngleSector hα_pos hα_le hβ_pos.le,
    upperInnerArg_openAngleSector (by linarith) hβ_pos hβ_le]

/-- Exact total outer argument of `openAngleSector (-α) β` (`0 < α ≤ π`, `0 < β ≤ π`). -/
@[simp]
theorem totalOuterArg_openAngleSector {α β : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi)
    (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi) :
    totalOuterArg (openAngleSector (-α) β) = α + β := by
  rw [totalOuterArg_def, lowerOuterArg_openAngleSector hα_pos hα_le hβ_pos.le,
    upperOuterArg_openAngleSector (by linarith) hβ_pos hβ_le]

end ZHSArguments

/-! ### Section 4: Concrete Witnesses -/

section Witnesses

/-- Concrete witness: the upper half-plane `openAngleSector 0 π` has `innerArg = outerArg = π`,
while the first quadrant `openAngleSector 0 (π / 2)` has `innerArg = outerArg = π / 2`. -/
theorem innerArg_and_outerArg_witnesses :
    innerArg (openAngleSector 0 Real.pi) = Real.pi ∧
      outerArg (openAngleSector 0 Real.pi) = Real.pi ∧
      innerArg (openAngleSector 0 (Real.pi / 2)) = Real.pi / 2 ∧
      outerArg (openAngleSector 0 (Real.pi / 2)) = Real.pi / 2 :=
  ⟨innerArg_openAngleSector Real.pi_pos le_rfl,
   outerArg_openAngleSector Real.pi_pos le_rfl,
   innerArg_openAngleSector (half_pos Real.pi_pos) (by linarith [Real.pi_pos]),
   outerArg_openAngleSector (half_pos Real.pi_pos) (by linarith [Real.pi_pos])⟩

/-- Concrete witness: the slit plane `openAngleSector (-π) π` has
`totalInnerArg = totalOuterArg = 2π`, while the right half-plane `openAngleSector (-π/2) (π/2)`
has `totalInnerArg = totalOuterArg = π`. -/
theorem totalArg_witnesses :
    totalInnerArg (openAngleSector (-Real.pi) Real.pi) = 2 * Real.pi ∧
      totalOuterArg (openAngleSector (-Real.pi) Real.pi) = 2 * Real.pi ∧
      totalInnerArg (openAngleSector (-(Real.pi / 2)) (Real.pi / 2)) = Real.pi ∧
      totalOuterArg (openAngleSector (-(Real.pi / 2)) (Real.pi / 2)) = Real.pi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [totalInnerArg_openAngleSector Real.pi_pos le_rfl Real.pi_pos le_rfl]; ring
  · rw [totalOuterArg_openAngleSector Real.pi_pos le_rfl Real.pi_pos le_rfl]; ring
  · rw [totalInnerArg_openAngleSector (half_pos Real.pi_pos) (by linarith [Real.pi_pos])
      (half_pos Real.pi_pos) (by linarith [Real.pi_pos])]; ring
  · rw [totalOuterArg_openAngleSector (half_pos Real.pi_pos) (by linarith [Real.pi_pos])
      (half_pos Real.pi_pos) (by linarith [Real.pi_pos])]; ring

end Witnesses

end Complex
