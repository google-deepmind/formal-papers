module

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexPolygonGeometry

import PaperLib.Topology.Path.Arc

/-!
# Möbius Lens Map and Angle-Compression Geometry

Provides affine normalization for straight-line planar drawings, the Möbius involution
`m(z) = (z + 1) / (z - 1)` mapping `[-1, 1]` to `(-∞, 0]`, ray-lens intersection and angular gap
bounds, and the angle-compression homeomorphism `lensSqueeze` mapping `ℂ \ (-1, 1)` into an open
sub-lens.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set Topology

section MobiusLensMap

variable {V : Type*}

/-! ### 1. Segment Helpers and Affine Normalization -/

lemma path_segment_image_Ioo (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, by ring, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have ht1 : t ≤ 1 := by linarith
    refine ⟨⟨t, Set.mem_Icc.mpr ⟨ht.le, ht1⟩⟩, ⟨ht, by change t < 1; linarith⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hs_eq : s = 1 - t := by linarith
    rw [hs_eq]

lemma path_segment_range (a b : ℂ) :
    Set.range (_root_.Path.segment a b) = segment ℝ a b := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.property.2, t.property.1, by ring, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have ht1 : t ≤ 1 := by linarith
    refine ⟨⟨t, Set.mem_Icc.mpr ⟨ht, ht1⟩⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hs_eq : s = 1 - t := by linarith
    rw [hs_eq]

lemma path_segment_map_conj (a b : ℂ) :
    (_root_.Path.segment a b).map Complex.conjCLE.continuous =
      _root_.Path.segment (starRingEnd ℂ a) (starRingEnd ℂ b) := by
  ext t
  change starRingEnd ℂ (_root_.Path.segment a b t) =
    _root_.Path.segment (starRingEnd ℂ a) (starRingEnd ℂ b) t
  simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul]

/-- Affine normalization: any straight-line planar drawing of `H` with `x ≠ y` can be mapped by
an ambient real-affine homeomorphism (plus optional complex conjugation) to a straight-line
drawing sending `x ↦ -1`, `y ↦ 1`, with a chosen vertex `a₀` having `0 ≤ (ν' a₀).im`. -/
lemma exists_normalized_straightLine {W : Type*} {H : SimpleGraph W}
    {ν : W → ℂ} (hD : H.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {x y a₀ : W} (hxy : x ≠ y) :
    ∃ ν' : W → ℂ,
      H.IsPlanarDrawing ν' (fun u v _ ↦ _root_.Path.segment (ν' u) (ν' v)) ∧
      ν' x = -1 ∧ ν' y = 1 ∧ 0 ≤ (ν' a₀).im := by
  have hdiff : ν y - ν x ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hxy.symm)
  let c : ℂ := 2 / (ν y - ν x)
  have hc0 : c ≠ 0 := div_ne_zero two_ne_zero hdiff
  let d : ℂ := -c * ((ν x + ν y) / 2)
  let e1 : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ c hc0).trans (Homeomorph.addRight d)
  have he1_apply : ∀ z : ℂ, e1 z = c * z + d := fun _ ↦ rfl
  have he1_seg : ∀ a b : ℂ, (_root_.Path.segment a b).map e1.continuous =
      _root_.Path.segment (e1 a) (e1 b) := fun a b ↦ by
    ext t
    change e1 (_root_.Path.segment a b t) = _
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, he1_apply, he1_apply,
      he1_apply]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hD1 : H.IsPlanarDrawing (e1 ∘ ν)
      (fun u v _ ↦ _root_.Path.segment (e1 (ν u)) (e1 (ν v))) := by
    have hraw := hD.map_homeomorph e1
    have hfun : (fun u v (_ : H.Adj u v) ↦ (_root_.Path.segment (ν u) (ν v)).map e1.continuous) =
        (fun u v _ ↦ _root_.Path.segment (e1 (ν u)) (e1 (ν v))) := by
      funext u v _; exact he1_seg (ν u) (ν v)
    rwa [← hfun]
  have hx1 : (e1 ∘ ν) x = -1 := by
    simp only [Function.comp_apply, he1_apply, c, d]
    field_simp [hdiff]; ring
  have hy1 : (e1 ∘ ν) y = 1 := by
    simp only [Function.comp_apply, he1_apply, c, d]
    field_simp [hdiff]; ring
  by_cases him : 0 ≤ ((e1 ∘ ν) a₀).im
  · exact ⟨e1 ∘ ν, hD1, hx1, hy1, him⟩
  · push Not at him
    let e2 : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
    have hD2 : H.IsPlanarDrawing (e2 ∘ (e1 ∘ ν))
        (fun u v _ ↦ _root_.Path.segment (e2 ((e1 ∘ ν) u)) (e2 ((e1 ∘ ν) v))) := by
      have hraw := hD1.map_homeomorph e2
      have hfun : (fun u v (_ : H.Adj u v) ↦
            (_root_.Path.segment ((e1 ∘ ν) u) ((e1 ∘ ν) v)).map e2.continuous) =
          (fun u v _ ↦ _root_.Path.segment (e2 ((e1 ∘ ν) u)) (e2 ((e1 ∘ ν) v))) := by
        funext u v _; exact path_segment_map_conj ((e1 ∘ ν) u) ((e1 ∘ ν) v)
      rwa [← hfun]
    refine ⟨e2 ∘ (e1 ∘ ν), hD2, ?_, ?_, ?_⟩
    · change starRingEnd ℂ ((e1 ∘ ν) x) = -1; rw [hx1, map_neg, map_one]
    · change starRingEnd ℂ ((e1 ∘ ν) y) = 1; rw [hy1, map_one]
    · change (starRingEnd ℂ ((e1 ∘ ν) a₀)).im ≥ 0; rw [Complex.conj_im]; linarith

/-! ### 2. Möbius Coordinate `m(z) = (z + 1) / (z - 1)` and Lens Boundary Formula -/

/-- The involutive Möbius transformation `z ↦ (z + 1) / (z - 1)` sending `-1 ↦ 0` and `1 ↦ ∞`. -/
noncomputable def mobius (z : ℂ) : ℂ :=
  (z + 1) / (z - 1)

lemma mobius_def (z : ℂ) : mobius z = (z + 1) / (z - 1) := by rfl

@[simp] lemma mobius_neg_one : mobius (-1) = 0 := by simp [mobius]

lemma mobius_ne_one {z : ℂ} (hz : z ≠ 1) : mobius z ≠ 1 := by
  intro h
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have h1 : z + 1 = z - 1 := by
    unfold mobius at h; exact (div_eq_one_iff_eq hsub).mp h
  have : (2 : ℂ) = 0 := by linear_combination h1
  exact two_ne_zero this

lemma mobius_invol {z : ℂ} (hz : z ≠ 1) : mobius (mobius z) = z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  unfold mobius
  have hden : (z + 1) / (z - 1) - 1 ≠ 0 := sub_ne_zero.mpr (mobius_ne_one hz)
  field_simp [hsub, hden]
  ring

private lemma mobius_conj (z : ℂ) : mobius (starRingEnd ℂ z) = starRingEnd ℂ (mobius z) := by
  unfold mobius
  simp only [map_div₀, map_add, map_sub, map_one]

private lemma mobius_re_im {z : ℂ} (_hz : z ≠ 1) :
    (mobius z).re = (z.re * z.re + z.im * z.im - 1) / Complex.normSq (z - 1) ∧
    (mobius z).im = (-2 * z.im) / Complex.normSq (z - 1) := by
  unfold mobius
  rw [Complex.div_re, Complex.div_im]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  constructor <;> ring

lemma mem_segment_neg_one_one_iff {z : ℂ} :
    z ∈ segment ℝ (-1 : ℂ) 1 ↔ z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1 := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    exact ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨him, hlo, hhi⟩
    refine ⟨(1 - z.re) / 2, (1 + z.re) / 2, by linarith, by linarith, by ring, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.neg_re,
        Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.one_im]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.neg_re,
        Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.one_im]
      linarith

lemma mobius_mem_slitPlane_iff {z : ℂ} :
    z ∉ segment ℝ (-1 : ℂ) 1 ↔ z ≠ 1 ∧ mobius z ∈ Complex.slitPlane := by
  rw [mem_segment_neg_one_one_iff, Complex.mem_slitPlane_iff]
  constructor
  · intro hnot
    have hz1 : z ≠ 1 := fun h ↦ hnot (by rw [h]; simp)
    refine ⟨hz1, ?_⟩
    obtain ⟨hre, him⟩ := mobius_re_im hz1
    have hns : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1)
    by_cases hzim : z.im = 0
    · left
      rw [hre]
      refine div_pos ?_ hns
      have hre_out : z.re < -1 ∨ 1 < z.re := by
        by_contra h
        push Not at h
        exact hnot ⟨hzim, h.1, h.2⟩
      rw [hzim]
      rcases hre_out with hlt | hgt <;> nlinarith
    · right
      rw [him]
      exact div_ne_zero (mul_ne_zero (by norm_num) hzim) hns.ne'
  · rintro ⟨hz1, hslit⟩ ⟨hzim, hlo, hhi⟩
    obtain ⟨hre, him⟩ := mobius_re_im hz1
    have hns : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1)
    rcases hslit with hpos | hne
    · rw [hre, hzim] at hpos
      have hnum : 0 < z.re * z.re + 0 * 0 - 1 := (div_pos_iff_of_pos_right hns).mp hpos
      nlinarith
    · rw [him, hzim] at hne
      simp at hne

private lemma arg_mobius_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) : (mobius z).arg < 0 := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz; simp at hz
  rw [Complex.arg_neg_iff, (mobius_re_im hz1).2]
  exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1))

lemma arg_mobius_conj {z : ℂ} (hz : z ∉ segment ℝ (-1 : ℂ) 1) :
    (mobius (starRingEnd ℂ z)).arg = -(mobius z).arg := by
  have hslit := (mobius_mem_slitPlane_iff.mp hz).2
  rw [mobius_conj, Complex.arg_conj]
  simp only [Complex.slitPlane_arg_ne_pi hslit, ↓reduceIte]

/-- Exact polynomial characterization of the lens condition `(mobius z).arg < -π + β` (and `=`, `>`)
for `0 < z.im` and `0 < β < π / 2`. -/
private lemma arg_mobius_cmp_lens {z : ℂ} (hz : 0 < z.im) {β : ℝ}
    (hβ0 : 0 < β) (hβhi : β < Real.pi / 2) :
    let F := (1 - ‖z‖ ^ 2) * Real.sin β - 2 * z.im * Real.cos β
    ((mobius z).arg < -Real.pi + β ↔ 0 < F) ∧
    ((mobius z).arg = -Real.pi + β ↔ F = 0) ∧
    (-Real.pi + β < (mobius z).arg ↔ F < 0) := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz; simp at hz
  have hns : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1)
  have hmob_ne : mobius z ≠ 0 := by
    have := (mobius_mem_slitPlane_iff.mp (fun h ↦ by
      have := (mem_segment_neg_one_one_iff.mp h).1; linarith)).2
    exact Complex.slitPlane_ne_zero this
  have hnorm_pos : 0 < ‖mobius z‖ := norm_pos_iff.mpr hmob_ne
  let uβ : ℂ := Complex.exp (((-Real.pi + β : ℝ) : ℂ) * I)
  have hcross_eq : cross2D (mobius z) uβ =
      ((1 - ‖z‖ ^ 2) * Real.sin β - 2 * z.im * Real.cos β) / Complex.normSq (z - 1) := by
    have huβ_re : uβ.re = -Real.cos β := by
      dsimp only [uβ]
      rw [Complex.exp_ofReal_mul_I_re, show -Real.pi + β = β - Real.pi by ring, Real.cos_sub_pi]
    have huβ_im : uβ.im = -Real.sin β := by
      dsimp only [uβ]
      rw [Complex.exp_ofReal_mul_I_im, show -Real.pi + β = β - Real.pi by ring, Real.sin_sub_pi]
    obtain ⟨hre, him⟩ := mobius_re_im hz1
    have hns_z : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [cross2D_def, hre, him, huβ_re, huβ_im, hns_z]
    ring
  have hcross_sin : cross2D (mobius z) uβ =
      ‖mobius z‖ * Real.sin (-Real.pi + β - (mobius z).arg) := by
    have hmz : mobius z = ‖mobius z‖ • Complex.exp (((mobius z).arg : ℂ) * I) := by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    conv_lhs => rw [hmz]
    rw [cross2D_smul_left, cross2D_exp_I]
  have harg_neg : (mobius z).arg < 0 := arg_mobius_neg_of_im_pos hz
  have harg_lo : -Real.pi < (mobius z).arg := Complex.neg_pi_lt_arg (mobius z)
  -- So δ := -π + β - arg(mobius z) lies in (-π, π)!!
  set δ := -Real.pi + β - (mobius z).arg
  have hδ_lo : -Real.pi < δ := by linarith
  have hδ_hi : δ < Real.pi := by linarith
  have hF_sign :
      (0 < (1 - ‖z‖ ^ 2) * Real.sin β - 2 * z.im * Real.cos β ↔ 0 < Real.sin δ) ∧
      ((1 - ‖z‖ ^ 2) * Real.sin β - 2 * z.im * Real.cos β = 0 ↔ Real.sin δ = 0) ∧
      ((1 - ‖z‖ ^ 2) * Real.sin β - 2 * z.im * Real.cos β < 0 ↔ Real.sin δ < 0) := by
    have h1 : 0 < cross2D (mobius z) uβ ↔ 0 < Real.sin δ := by
      rw [hcross_sin]; exact mul_pos_iff_of_pos_left hnorm_pos
    have h2 : cross2D (mobius z) uβ = 0 ↔ Real.sin δ = 0 := by
      rw [hcross_sin]; simp [hnorm_pos.ne']
    have h3 : cross2D (mobius z) uβ < 0 ↔ Real.sin δ < 0 := by
      rw [hcross_sin]
      exact ⟨fun h ↦ neg_of_mul_neg_right h hnorm_pos.le,
        fun h ↦ mul_neg_of_pos_of_neg hnorm_pos h⟩
    rw [hcross_eq, div_pos_iff_of_pos_right hns] at h1
    rw [hcross_eq, div_eq_zero_iff] at h2
    simp only [hns.ne', or_false] at h2
    rw [hcross_eq, div_neg_iff] at h3
    have h3' : (1 - ‖z‖ ^ 2) * Real.sin β - 2 * z.im * Real.cos β < 0 ↔ Real.sin δ < 0 := by
      rw [← h3]
      constructor
      · intro hlt; exact Or.inr ⟨hlt, hns⟩
      · rintro (⟨_, hneg⟩ | ⟨hlt, _⟩)
        · linarith
        · exact hlt
    exact ⟨h1, h2, h3'⟩
  -- On (-π, π), sin δ has the same sign as δ!
  have hsin_pos : 0 < Real.sin δ ↔ 0 < δ := by
    constructor
    · intro hs; by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hneg
      · rw [h0, Real.sin_zero] at hs; exact lt_irrefl 0 hs
      · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith)
        rw [Real.sin_neg] at this; linarith
    · intro hd; exact Real.sin_pos_of_pos_of_lt_pi hd hδ_hi
  have hsin_neg : Real.sin δ < 0 ↔ δ < 0 := by
    constructor
    · intro hs; by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hpos
      · rw [← h0, Real.sin_zero] at hs; exact lt_irrefl 0 hs
      · have := Real.sin_pos_of_pos_of_lt_pi hpos hδ_hi; linarith
    · intro hd
      have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hd) (by linarith)
      rw [Real.sin_neg] at this; linarith
  have hsin_zero : Real.sin δ = 0 ↔ δ = 0 := by
    constructor
    · intro hs
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hsin_neg.mpr hlt]
      · linarith [hsin_pos.mpr hgt]
    · intro h0; rw [h0, Real.sin_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hF_sign.1, hsin_pos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hF_sign.2.1, hsin_zero]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hF_sign.2.2, hsin_neg]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit quadratic intersection of the ray `t ↦ t • q` (`q.im > 0`, `(mobius q).arg > -π + β`)
with the lens boundary `(mobius ·).arg = -π + β`. -/
lemma exists_ray_lens_hit {q : ℂ} (hq : 0 < q.im) {β : ℝ}
    (hβ0 : 0 < β) (hβhi : β < Real.pi / 2)
    (hq_out : -Real.pi + β < (mobius q).arg) :
    ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1,
      (mobius (t₁ • q)).arg = -Real.pi + β ∧
      ∀ t ∈ Set.Ioc t₁ 1, -Real.pi + β < (mobius (t • q)).arg := by
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβhi⟩
  have hqne : q ≠ 0 := fun h ↦ by rw [h] at hq; simp at hq
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  let A : ℝ := ‖q‖ ^ 2 * Real.sin β
  let B : ℝ := q.im * Real.cos β
  have hA : 0 < A := mul_pos (pow_pos hqnorm 2) hsin
  have hB : 0 < B := mul_pos hq hcos
  let disc : ℝ := B ^ 2 + A * Real.sin β
  have hdisc_pos : 0 < disc := by positivity
  let t₁ : ℝ := (-B + Real.sqrt disc) / A
  have ht₁_pos : 0 < t₁ := by
    refine div_pos ?_ hA
    have hlt : B < Real.sqrt disc := by
      rw [Real.lt_sqrt hB.le]
      dsimp only [disc]; linarith [mul_pos hA hsin]
    linarith
  have hF_eval : ∀ t : ℝ, 0 < t →
      (1 - ‖t • q‖ ^ 2) * Real.sin β - 2 * (t • q).im * Real.cos β =
        -(A * t ^ 2 + 2 * B * t - Real.sin β) := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    dsimp only [A, B]; ring
  have hroot : A * t₁ ^ 2 + 2 * B * t₁ - Real.sin β = 0 := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
    dsimp only [t₁]
    field_simp [hA.ne']
    nlinarith [hsq]
  have hF1 : (1 - ‖q‖ ^ 2) * Real.sin β - 2 * q.im * Real.cos β < 0 :=
    (arg_mobius_cmp_lens hq hβ0 hβhi).2.2.mp hq_out
  have hpoly1 : 0 < A * 1 ^ 2 + 2 * B * 1 - Real.sin β := by
    dsimp only [A, B]; linarith
  have ht₁_lt1 : t₁ < 1 := by
    by_contra hge; push Not at hge
    have hsq_le : 0 ≤ A * (t₁ ^ 2 - 1) := mul_nonneg hA.le (by nlinarith)
    have hmono : A * 1 ^ 2 + 2 * B * 1 - Real.sin β ≤ A * t₁ ^ 2 + 2 * B * t₁ - Real.sin β := by
      nlinarith [hB, hsq_le]
    linarith
  refine ⟨t₁, ⟨ht₁_pos, ht₁_lt1⟩, ?_, fun t ht ↦ ?_⟩
  · have him1 : 0 < (t₁ • q).im := by
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_pos ht₁_pos hq
    rw [(arg_mobius_cmp_lens him1 hβ0 hβhi).2.1, hF_eval t₁ ht₁_pos, hroot, neg_zero]
  · have htpos : 0 < t := lt_trans ht₁_pos ht.1
    have himt : 0 < (t • q).im := by
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_pos htpos hq
    rw [(arg_mobius_cmp_lens himt hβ0 hβhi).2.2, hF_eval t htpos]
    have hsq_lt : 0 < A * (t ^ 2 - t₁ ^ 2) := mul_pos hA (by nlinarith [ht.1, ht₁_pos])
    have hlt_poly : A * t₁ ^ 2 + 2 * B * t₁ - Real.sin β < A * t ^ 2 + 2 * B * t - Real.sin β := by
      nlinarith [ht.1, hB, hsq_lt]
    linarith

/-! ### 3. Uniform Angular Gap Around `[-1, 1]` -/

/-- In any normalized straight-line planar drawing of a finite graph `H` (`ν x = -1`, `ν y = 1`,
`H.Adj x y`), the image of `H \ [-1, 1]` under `arg ∘ mobius` is bounded away from `±π`. -/
lemma exists_arg_mobius_gap {W : Type*} [Finite W] {H : SimpleGraph W}
    {ν : W → ℂ} (hD : H.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {x y : W} (hxy : H.Adj x y) (hx : ν x = -1) (hy : ν y = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 2 ∧
      (∀ w : W, w ≠ x → w ≠ y →
        ν w ∉ segment ℝ (-1 : ℂ) 1 ∧
        -Real.pi + δ ≤ (mobius (ν w)).arg ∧ (mobius (ν w)).arg ≤ Real.pi - δ) ∧
      (∀ u v : W, H.Adj u v → s(u, v) ≠ s(x, y) →
        ∀ p ∈ openSegment ℝ (ν u) (ν v),
          p ∉ segment ℝ (-1 : ℂ) 1 ∧
          -Real.pi + δ ≤ (mobius p).arg ∧ (mobius p).arg ≤ Real.pi - δ) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  -- Helper: any vertex w ≠ x, y avoids [-1, 1]
  have hv_avoid : ∀ w : W, w ≠ x → w ≠ y → ν w ∉ segment ℝ (-1 : ℂ) 1 := by
    intro w hwx hwy hmem
    rw [← path_segment_range, ← hx, ← hy] at hmem
    rcases hmem with ⟨t, ht⟩
    by_cases ht0 : t = 0
    · subst ht0; rw [_root_.Path.source] at ht; exact hwx (hD.injective_vertex ht.symm)
    · by_cases ht1 : t = 1
      · subst ht1; rw [_root_.Path.target] at ht; exact hwy (hD.injective_vertex ht.symm)
      · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
        exact hD.vertex_notMem_image_Ioo hxy w ⟨t, htioo, ht⟩
  -- Helper: any open edge point of s(u, v) ≠ s(x, y) avoids [-1, 1]
  have he_avoid : ∀ u v : W, H.Adj u v → s(u, v) ≠ s(x, y) →
      ∀ p ∈ openSegment ℝ (ν u) (ν v), p ∉ segment ℝ (-1 : ℂ) 1 := by
    intro u v huv hne p hp hmem
    have hp_ioo : p ∈ _root_.Path.segment (ν u) (ν v) '' Set.Ioo (0 : unitInterval) 1 := by
      rw [path_segment_image_Ioo]; exact hp
    rw [← path_segment_range, ← hx, ← hy] at hmem
    rcases hmem with ⟨t, ht⟩
    by_cases ht0 : t = 0
    · subst ht0; exact hD.vertex_notMem_image_Ioo huv x (by simpa [← ht] using hp_ioo)
    · by_cases ht1 : t = 1
      · subst ht1; exact hD.vertex_notMem_image_Ioo huv y (by simpa [← ht] using hp_ioo)
      · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
        exact Set.disjoint_left.mp (hD.disjoint_image_Ioo huv hxy hne) hp_ioo ⟨t, htioo, ht⟩
  -- Per-vertex gap
  have hgap_v : ∀ w : W, ∃ δ > 0, w ≠ x → w ≠ y →
      -Real.pi + δ ≤ (mobius (ν w)).arg ∧ (mobius (ν w)).arg ≤ Real.pi - δ := by
    intro w
    by_cases h : w ≠ x ∧ w ≠ y
    · have hslit := (mobius_mem_slitPlane_iff.mp (hv_avoid w h.1 h.2)).2
      have hlo : -Real.pi < (mobius (ν w)).arg := Complex.neg_pi_lt_arg _
      have hhi : (mobius (ν w)).arg < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hslit)
      refine ⟨min ((mobius (ν w)).arg + Real.pi) (Real.pi - (mobius (ν w)).arg),
        lt_min (by linarith) (by linarith), fun _ _ ↦ ⟨?_, ?_⟩⟩
      · linarith [min_le_left ((mobius (ν w)).arg + Real.pi) (Real.pi - (mobius (ν w)).arg)]
      · linarith [min_le_right ((mobius (ν w)).arg + Real.pi) (Real.pi - (mobius (ν w)).arg)]
    · exact ⟨1, zero_lt_one, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  -- Per-edge gap via continuous map f : I → slitPlane
  have hgap_e : ∀ p : W × W, ∃ δ > 0, H.Adj p.1 p.2 → s(p.1, p.2) ≠ s(x, y) →
      ∀ q ∈ openSegment ℝ (ν p.1) (ν p.2),
        -Real.pi + δ ≤ (mobius q).arg ∧ (mobius q).arg ≤ Real.pi - δ := by
    rintro ⟨u, v⟩
    by_cases hcond : H.Adj u v ∧ s(u, v) ≠ s(x, y)
    · rcases hcond with ⟨huv, hne⟩
      -- Helper: from a continuous f : I → ℂ mapping I into slitPlane that agrees in arg with
      -- mobius on (0, 1), get a uniform δ > 0 by compactness of I!
      have from_cont : ∀ f : unitInterval → ℂ, Continuous f →
          (∀ t : unitInterval, f t ∈ Complex.slitPlane) →
          (∀ t : unitInterval, t ∈ Set.Ioo (0 : unitInterval) 1 →
            (mobius (_root_.Path.segment (ν u) (ν v) t)).arg = (f t).arg) →
          ∃ δ > 0, ∀ q ∈ openSegment ℝ (ν u) (ν v),
            -Real.pi + δ ≤ (mobius q).arg ∧ (mobius q).arg ≤ Real.pi - δ := by
        intro f hf_cont hf_slit hf_arg
        let g : unitInterval → ℝ := fun t ↦ Real.pi - |(f t).arg|
        have hg_cont : Continuous g := by
          refine continuous_const.sub (continuous_abs.comp ?_)
          exact continuous_iff_continuousAt.mpr fun t ↦
            (Complex.continuousAt_arg (hf_slit t)).comp hf_cont.continuousAt
        have hg_pos : ∀ t : unitInterval, 0 < g t := fun t ↦ by
          dsimp only [g]
          have hlo : -Real.pi < (f t).arg := Complex.neg_pi_lt_arg _
          have hhi : (f t).arg < Real.pi :=
            lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi (hf_slit t))
          rw [sub_pos, abs_lt]; exact ⟨hlo, hhi⟩
        obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
        refine ⟨g t₀, hg_pos t₀, fun q hq ↦ ?_⟩
        rw [← path_segment_image_Ioo] at hq
        rcases hq with ⟨t, htioo, rfl⟩
        have hle : g t₀ ≤ g t := ht₀ (Set.mem_univ t)
        rw [hf_arg t htioo]
        have habs : |(f t).arg| ≤ Real.pi - g t₀ := by dsimp only [g] at hle ⊢; linarith
        rw [abs_le] at habs
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
      -- Case split on whether {u, v} meets {x, y}
      -- First handle u = x (then v ≠ x, y), or v = x (symmetric via segment_symm), or u = y, v = y
      have case_x_end : ∀ w : W, H.Adj x w → w ≠ y →
          ∃ δ > 0, ∀ q ∈ openSegment ℝ (ν x) (ν w),
            -Real.pi + δ ≤ (mobius q).arg ∧ (mobius q).arg ≤ Real.pi - δ := by
        intro w hxw hwy
        have hwx : w ≠ x := hxw.ne.symm
        have hne_xy : s(x, w) ≠ s(x, y) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun h' ↦ hwy h'.2) (fun h' ↦ hxy.ne h'.1)
        let f : unitInterval → ℂ := fun t ↦ (ν w + 1) / (-2 + (t : ℝ) • (ν w + 1))
        have hden_ne : ∀ t : unitInterval, -2 + (t : ℝ) • (ν w + 1) ≠ 0 := by
          intro t h0
          by_cases ht0 : (t : ℝ) = 0
          · rw [ht0, zero_smul, add_zero] at h0; exact (neg_ne_zero.mpr two_ne_zero) h0
          · have hseg_eq : _root_.Path.segment (ν x) (ν w) t = 1 := by
              rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hx]
              have hrew : (1 - (t : ℝ)) • (-1 : ℂ) + (t : ℝ) • ν w =
                  (-1 : ℂ) + (t : ℝ) • (ν w + 1) := by
                simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
              rw [hrew]; linear_combination h0
            by_cases ht1 : t = 1
            · subst ht1; simp only [_root_.Path.target] at hseg_eq
              exact hwy (hD.injective_vertex (hseg_eq.trans hy.symm))
            · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
                ⟨lt_of_le_of_ne t.property.1 (Ne.symm (fun h ↦ ht0 (congrArg Subtype.val h))),
                 lt_of_le_of_ne t.property.2 ht1⟩
              exact hD.vertex_notMem_image_Ioo hxw y ⟨t, htioo, hseg_eq.trans hy.symm⟩
        have hf_cont : Continuous f := by
          dsimp only [f]
          exact continuous_const.div (continuous_const.add
            ((continuous_subtypeVal.smul continuous_const))) hden_ne
        have hf_slit : ∀ t : unitInterval, f t ∈ Complex.slitPlane := by
          intro t
          by_cases ht0 : (t : ℝ) = 0
          · dsimp only [f]; rw [ht0, zero_smul, add_zero]
            rw [Complex.mem_slitPlane_iff]
            by_contra hnot; push Not at hnot
            -- (ν w + 1) / (-2) has re ≤ 0 and im = 0 → ν w has im = 0 and re ≥ -1!
            have him0 : (ν w).im = 0 := by
              have h := hnot.2
              simp [div_eq_mul_inv] at h; linarith
            have hre_ge : -1 ≤ (ν w).re := by
              have h := hnot.1
              simp [div_eq_mul_inv] at h; linarith
            rcases lt_or_ge (ν w).re 1 with hlt | hge
            · exact hv_avoid w hwx hwy (mem_segment_neg_one_one_iff.mpr ⟨him0, hre_ge, hlt.le⟩)
            · rcases eq_or_lt_of_le hge with h1 | hgt
              · exact hwy (hD.injective_vertex (by
                  rw [hy]; exact Complex.ext h1.symm him0))
              · -- 1 ∈ openSegment (-1) (ν w), contradicting vertex_notMem_image_Ioo hxw y!
                have h1in : (1 : ℂ) ∈ openSegment ℝ (ν x) (ν w) := by
                  rw [hx]
                  let s : ℝ := 2 / ((ν w).re + 1)
                  refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
                  · have : 2 < (ν w).re + 1 := by linarith
                    dsimp only [s]; rw [sub_pos, div_lt_one (by linarith)]; exact this
                  · exact div_pos two_pos (by linarith)
                  · apply Complex.ext
                    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.neg_re,
                        Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
                        zero_mul, sub_zero, mul_one, mul_neg]
                      dsimp only [s]; field_simp [show (ν w).re + 1 ≠ 0 by linarith]; ring
                    · simp [Complex.real_smul, him0]
                exact hD.vertex_notMem_image_Ioo hxw y (by
                  rw [path_segment_image_Ioo, hy]; exact h1in)
          · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
            have hseg_eq : mobius (_root_.Path.segment (ν x) (ν w) t) = (t : ℝ) * f t := by
              rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hx]
              unfold mobius; dsimp only [f]
              have hnum : (1 - (t : ℝ)) • (-1 : ℂ) + (t : ℝ) • ν w + 1 =
                  (t : ℝ) * (ν w + 1) := by
                simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
              have hden : (1 - (t : ℝ)) • (-1 : ℂ) + (t : ℝ) • ν w - 1 =
                  -2 + (t : ℝ) • (ν w + 1) := by
                simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
              rw [hnum, hden, mul_div_assoc]
            have hnotseg : _root_.Path.segment (ν x) (ν w) t ∉ segment ℝ (-1 : ℂ) 1 := by
              by_cases ht1 : t = 1
              · subst ht1; simp only [_root_.Path.target]; exact hv_avoid w hwx hwy
              · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
                  ⟨htpos, lt_of_le_of_ne t.property.2 ht1⟩
                exact he_avoid x w hxw hne_xy _ (by
                  rw [← path_segment_image_Ioo]; exact ⟨t, htioo, rfl⟩)
            have hslit_m := (mobius_mem_slitPlane_iff.mp hnotseg).2
            rw [hseg_eq, Complex.mem_slitPlane_iff] at hslit_m
            rw [Complex.mem_slitPlane_iff]
            simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hslit_m
            rcases hslit_m with hpos | hne0
            · exact Or.inl (pos_of_mul_pos_right hpos htpos.le)
            · exact Or.inr (right_ne_zero_of_mul hne0)
        -- Use compactness on g t = π - |(f t).arg|
        let g : unitInterval → ℝ := fun t ↦ Real.pi - |(f t).arg|
        have hg_cont : Continuous g := continuous_const.sub (continuous_abs.comp
          (continuous_iff_continuousAt.mpr fun t ↦
            (Complex.continuousAt_arg (hf_slit t)).comp hf_cont.continuousAt))
        have hg_pos : ∀ t : unitInterval, 0 < g t := fun t ↦ by
          dsimp only [g]
          rw [sub_pos, abs_lt]
          exact ⟨Complex.neg_pi_lt_arg _,
            lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi (hf_slit t))⟩
        obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
        refine ⟨g t₀, hg_pos t₀, fun q hq ↦ ?_⟩
        rw [← path_segment_image_Ioo] at hq
        rcases hq with ⟨t, htioo, rfl⟩
        have htpos : 0 < (t : ℝ) := htioo.1
        have hseg_eq : mobius (_root_.Path.segment (ν x) (ν w) t) = (t : ℝ) * f t := by
          rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hx]
          unfold mobius; dsimp only [f]
          have hnum : (1 - (t : ℝ)) • (-1 : ℂ) + (t : ℝ) • ν w + 1 = (t : ℝ) * (ν w + 1) := by
            simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          have hden : (1 - (t : ℝ)) • (-1 : ℂ) + (t : ℝ) • ν w - 1 =
              -2 + (t : ℝ) • (ν w + 1) := by
            simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          rw [hnum, hden, mul_div_assoc]
        rw [hseg_eq, Complex.arg_ofReal_mul htpos]
        have hle : g t₀ ≤ g t := ht₀ (Set.mem_univ t)
        have habs : |(f t).arg| ≤ Real.pi - g t₀ := by dsimp only [g] at hle ⊢; linarith
        rw [abs_le] at habs
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
      -- Symmetric helper for y-endpoint via z ↦ -z (swaps -1 and 1, mobius(-z) = 1/mobius(z))
      have case_y_end : ∀ w : W, H.Adj y w → w ≠ x →
          ∃ δ > 0, ∀ q ∈ openSegment ℝ (ν y) (ν w),
            -Real.pi + δ ≤ (mobius q).arg ∧ (mobius q).arg ≤ Real.pi - δ := by
        intro w hyw hwx
        have hwy : w ≠ y := hyw.ne.symm
        have hne_xy : s(y, w) ≠ s(x, y) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun h' ↦ hxy.ne h'.1.symm) (fun h' ↦ hwx h'.2)
        let f : unitInterval → ℂ := fun t ↦ (2 + (t : ℝ) • (ν w - 1)) / (ν w - 1)
        have hden_ne : ν w - 1 ≠ 0 :=
          sub_ne_zero.mpr (by rw [← hy]; exact hD.injective_vertex.ne hwy)
        have hf_cont : Continuous f := by
          dsimp only [f]
          exact (continuous_const.add (continuous_subtypeVal.smul continuous_const)).div_const _
        have hf_slit : ∀ t : unitInterval, f t ∈ Complex.slitPlane := by
          intro t
          by_cases ht0 : (t : ℝ) = 0
          · dsimp only [f]; rw [ht0, zero_smul, add_zero]
            rw [Complex.mem_slitPlane_iff]
            by_contra hnot; push Not at hnot
            have hns : 0 < Complex.normSq (ν w - 1) := Complex.normSq_pos.mpr hden_ne
            have him0 : (ν w).im = 0 := by
              have h := hnot.2
              rw [Complex.div_im] at h
              simp only [Complex.im_ofNat, Complex.re_ofNat, Complex.sub_re, Complex.sub_im,
                Complex.one_re, Complex.one_im, zero_mul, sub_zero, zero_div, zero_sub] at h
              have h0 : 2 * (ν w).im / Complex.normSq (ν w - 1) = 0 := by linarith
              have hnum := (div_eq_zero_iff.mp h0).resolve_right hns.ne'
              linarith
            have hre_le : (ν w).re ≤ 1 := by
              have h := hnot.1
              rw [Complex.div_re] at h
              simp only [Complex.im_ofNat, Complex.re_ofNat, Complex.sub_re, Complex.sub_im,
                Complex.one_re, Complex.one_im, sub_zero, him0, mul_zero, zero_div,
                add_zero] at h
              rw [div_le_iff₀ hns, zero_mul] at h
              linarith
            rcases lt_or_ge (-1) (ν w).re with hgt | hle
            · exact hv_avoid w hwx hwy (mem_segment_neg_one_one_iff.mpr ⟨him0, hgt.le, hre_le⟩)
            · rcases eq_or_lt_of_le hle with h1 | hlt
              · exact hwx (hD.injective_vertex (by
                  rw [hx]; exact Complex.ext (by simp [← h1]) (by simp [him0])))
              · have hm1in : (-1 : ℂ) ∈ openSegment ℝ (ν y) (ν w) := by
                  rw [hy]
                  let s : ℝ := 2 / (1 - (ν w).re)
                  refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
                  · dsimp only [s]; rw [sub_pos, div_lt_one (by linarith)]; linarith
                  · exact div_pos two_pos (by linarith)
                  · apply Complex.ext
                    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.neg_re,
                        Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
                        zero_mul, sub_zero, mul_one]
                      dsimp only [s]; field_simp [show 1 - (ν w).re ≠ 0 by linarith]; ring
                    · simp [Complex.real_smul, him0]
                exact hD.vertex_notMem_image_Ioo hyw x (by
                  rw [path_segment_image_Ioo, hx]; exact hm1in)
          · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
            have hseg_eq : mobius (_root_.Path.segment (ν y) (ν w) t) = ((t : ℝ)⁻¹ : ℝ) * f t := by
              rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hy]
              unfold mobius; dsimp only [f]
              have hnum : (1 - (t : ℝ)) • (1 : ℂ) + (t : ℝ) • ν w + 1 =
                  2 + (t : ℝ) • (ν w - 1) := by
                simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
              have hden : (1 - (t : ℝ)) • (1 : ℂ) + (t : ℝ) • ν w - 1 =
                  (t : ℝ) * (ν w - 1) := by
                simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
              rw [hnum, hden, Complex.ofReal_inv]
              field_simp [Complex.ofReal_ne_zero.mpr htpos.ne', hden_ne]
            have hnotseg : _root_.Path.segment (ν y) (ν w) t ∉ segment ℝ (-1 : ℂ) 1 := by
              by_cases ht1 : t = 1
              · subst ht1; simp only [_root_.Path.target]; exact hv_avoid w hwx hwy
              · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
                  ⟨htpos, lt_of_le_of_ne t.property.2 ht1⟩
                exact he_avoid y w hyw hne_xy _ (by
                  rw [← path_segment_image_Ioo]; exact ⟨t, htioo, rfl⟩)
            have hslit_m := (mobius_mem_slitPlane_iff.mp hnotseg).2
            rw [hseg_eq, Complex.mem_slitPlane_iff] at hslit_m
            rw [Complex.mem_slitPlane_iff]
            simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hslit_m
            rcases hslit_m with hpos | hne0
            · exact Or.inl (pos_of_mul_pos_right hpos (inv_pos.mpr htpos).le)
            · exact Or.inr (right_ne_zero_of_mul hne0)
        let g : unitInterval → ℝ := fun t ↦ Real.pi - |(f t).arg|
        have hg_cont : Continuous g := continuous_const.sub (continuous_abs.comp
          (continuous_iff_continuousAt.mpr fun t ↦
            (Complex.continuousAt_arg (hf_slit t)).comp hf_cont.continuousAt))
        have hg_pos : ∀ t : unitInterval, 0 < g t := fun t ↦ by
          dsimp only [g]
          rw [sub_pos, abs_lt]
          exact ⟨Complex.neg_pi_lt_arg _,
            lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi (hf_slit t))⟩
        obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
        refine ⟨g t₀, hg_pos t₀, fun q hq ↦ ?_⟩
        rw [← path_segment_image_Ioo] at hq
        rcases hq with ⟨t, htioo, rfl⟩
        have htpos : 0 < (t : ℝ) := htioo.1
        have hseg_eq : mobius (_root_.Path.segment (ν y) (ν w) t) = ((t : ℝ)⁻¹ : ℝ) * f t := by
          rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hy]
          unfold mobius; dsimp only [f]
          have hnum : (1 - (t : ℝ)) • (1 : ℂ) + (t : ℝ) • ν w + 1 =
              2 + (t : ℝ) • (ν w - 1) := by
            simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          have hden : (1 - (t : ℝ)) • (1 : ℂ) + (t : ℝ) • ν w - 1 = (t : ℝ) * (ν w - 1) := by
            simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          rw [hnum, hden, Complex.ofReal_inv]
          field_simp [Complex.ofReal_ne_zero.mpr htpos.ne', hden_ne]
        rw [hseg_eq, Complex.arg_ofReal_mul (inv_pos.mpr htpos)]
        have hle : g t₀ ≤ g t := ht₀ (Set.mem_univ t)
        have habs : |(f t).arg| ≤ Real.pi - g t₀ := by dsimp only [g] at hle ⊢; linarith
        rw [abs_le] at habs
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
      by_cases hux : u = x
      · subst hux
        have hvy : v ≠ y := fun h ↦ hne (by rw [h])
        obtain ⟨δ, hδ, hprop⟩ := case_x_end v huv hvy
        exact ⟨δ, hδ, fun _ _ ↦ hprop⟩
      · by_cases hvx : v = x
        · subst hvx
          have huy : u ≠ y := fun h ↦ hne (by rw [h, Sym2.eq_swap])
          obtain ⟨δ, hδ, hprop⟩ := case_x_end u huv.symm huy
          exact ⟨δ, hδ, fun _ _ q hq ↦ hprop q (openSegment_symm ℝ (ν u) (ν v) ▸ hq)⟩
        · by_cases huy : u = y
          · subst huy
            obtain ⟨δ, hδ, hprop⟩ := case_y_end v huv hvx
            exact ⟨δ, hδ, fun _ _ ↦ hprop⟩
          · by_cases hvy : v = y
            · subst hvy
              obtain ⟨δ, hδ, hprop⟩ := case_y_end u huv.symm hux
              exact ⟨δ, hδ, fun _ _ q hq ↦ hprop q (openSegment_symm ℝ (ν u) (ν v) ▸ hq)⟩
            · -- Neither endpoint is x or y: mobius ∘ segment is continuous into slitPlane
              let f : unitInterval → ℂ := fun t ↦ mobius (_root_.Path.segment (ν u) (ν v) t)
              have hall_avoid : ∀ t : unitInterval,
                  _root_.Path.segment (ν u) (ν v) t ∉ segment ℝ (-1 : ℂ) 1 := fun t ↦ by
                by_cases ht0 : t = 0
                · subst ht0; simp only [_root_.Path.source]; exact hv_avoid u hux huy
                · by_cases ht1 : t = 1
                  · subst ht1; simp only [_root_.Path.target]; exact hv_avoid v hvx hvy
                  · have htioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
                      ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩
                    exact he_avoid u v huv hne _ (by
                      rw [← path_segment_image_Ioo]; exact ⟨t, htioo, rfl⟩)
              have hf_cont : Continuous f := by
                dsimp only [f]; unfold mobius
                refine ((_root_.Path.segment (ν u) (ν v)).continuous.add continuous_const).div
                  ((_root_.Path.segment (ν u) (ν v)).continuous.sub continuous_const) fun t ↦ ?_
                exact sub_ne_zero.mpr (mobius_mem_slitPlane_iff.mp (hall_avoid t)).1
              obtain ⟨δ, hδ, hprop⟩ := from_cont f hf_cont
                (fun t ↦ (mobius_mem_slitPlane_iff.mp (hall_avoid t)).2) (fun _ _ ↦ rfl)
              exact ⟨δ, hδ, fun _ _ ↦ hprop⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 ↦ (hcond ⟨h1, h2⟩).elim⟩
  choose δv hδv_pos hδv_prop using hgap_v
  choose δe hδe_pos hδe_prop using hgap_e
  let δ1 : ℝ := (Finset.univ : Finset W).inf' ⟨x, Finset.mem_univ x⟩ δv
  let δ2 : ℝ := (Finset.univ : Finset (W × W)).inf' ⟨(x, y), Finset.mem_univ _⟩ δe
  let δ : ℝ := min (min δ1 δ2) (Real.pi / 4)
  have hδ1_pos : 0 < δ1 := (Finset.lt_inf'_iff _).mpr fun w _ ↦ hδv_pos w
  have hδ2_pos : 0 < δ2 := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδe_pos p
  have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos hδ2_pos) (by positivity)
  have hδ_lt : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  refine ⟨δ, hδ_pos, hδ_lt, fun w hwx hwy ↦ ?_, fun u v huv hne p hp ↦ ?_⟩
  · have hle : δ ≤ δv w := le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (Finset.inf'_le _ (Finset.mem_univ w)))
    have hpr := hδv_prop w hwx hwy
    exact ⟨hv_avoid w hwx hwy, by linarith [hpr.1], by linarith [hpr.2]⟩
  · have hle : δ ≤ δe (u, v) := le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
      (Finset.inf'_le _ (Finset.mem_univ (u, v))))
    have hpr := hδe_prop (u, v) huv hne p hp
    exact ⟨he_avoid u v huv hne p hp, by linarith [hpr.1], by linarith [hpr.2]⟩


/-! ### 4. Angle-Compression Map `Φ` and Lens Squeeze -/

/-- Affine angular compression mapping `(-π, π)` into `(-π + β/4, -π + 3β/4)`. -/
noncomputable def squeezeAngle (β : ℝ) (θ : ℝ) : ℝ :=
  -Real.pi + β / 4 + (β / (4 * Real.pi)) * (θ + Real.pi)

lemma squeezeAngle_def (β θ : ℝ) :
    squeezeAngle β θ = -Real.pi + β / 4 + (β / (4 * Real.pi)) * (θ + Real.pi) := by rfl

/-- Polar angular squeeze on the slit complex plane `ℂ \ (-∞, 0]`. -/
noncomputable def squeezeSlit (β : ℝ) (w : ℂ) : ℂ :=
  ‖w‖ * Complex.exp ((squeezeAngle β w.arg : ℂ) * I)

/-- Möbius-conjugated lens squeeze fixing `-1` and `1` and compressing `ℂ \ [-1, 1]` into a
thin crescent lens of angular width `β`. -/
noncomputable def lensSqueeze (β : ℝ) (z : ℂ) : ℂ :=
  if z = -1 then -1 else if z = 1 then 1 else mobius (squeezeSlit β (mobius z))

@[simp] lemma lensSqueeze_neg_one (β : ℝ) : lensSqueeze β (-1) = -1 := by simp [lensSqueeze]

@[simp] lemma lensSqueeze_one (β : ℝ) : lensSqueeze β 1 = 1 := by
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  simp [lensSqueeze, hne]

lemma squeezeAngle_mem_Ioo {β θ : ℝ} (hβ0 : 0 < β) (_hβhi : β < Real.pi / 4)
    (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    -Real.pi + β / 4 < squeezeAngle β θ ∧ squeezeAngle β θ < -Real.pi + 3 * β / 4 := by
  dsimp only [squeezeAngle]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < (β / (4 * Real.pi)) * (θ + Real.pi) :=
    mul_pos (div_pos hβ0 (by positivity)) (by linarith)
  have h2 : (β / (4 * Real.pi)) * (θ + Real.pi) < β / 2 := by
    have hlt : θ + Real.pi < 2 * Real.pi := by linarith
    calc (β / (4 * Real.pi)) * (θ + Real.pi)
        < (β / (4 * Real.pi)) * (2 * Real.pi) :=
          mul_lt_mul_of_pos_left hlt (div_pos hβ0 (by positivity))
      _ = β / 2 := by field_simp [hpi.ne']; ring
  exact ⟨by linarith, by linarith⟩

lemma squeezeAngle_strictMono {β : ℝ} (hβ0 : 0 < β) : StrictMono (squeezeAngle β) := by
  intro a b hab
  dsimp only [squeezeAngle]
  have hc : 0 < β / (4 * Real.pi) := div_pos hβ0 (by positivity)
  linarith [mul_lt_mul_of_pos_left (show a + Real.pi < b + Real.pi by linarith) hc]

private lemma squeezeSlit_norm {β : ℝ} (w : ℂ) : ‖squeezeSlit β w‖ = ‖w‖ := by
  dsimp only [squeezeSlit]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma squeezeSlit_arg {β : ℝ} (hβ0 : 0 < β) (hβhi : β < Real.pi / 4)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    (squeezeSlit β w).arg = squeezeAngle β w.arg := by
  dsimp only [squeezeSlit]
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hw)
  have hlo : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have hhi : w.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi hw)
  obtain ⟨h1, h2⟩ := squeezeAngle_mem_Ioo hβ0 hβhi hlo hhi
  rw [Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hwn ⟨by linarith, by linarith [Real.pi_pos]⟩

private lemma squeezeSlit_mem_slitPlane_and_ne_one {β : ℝ} (hβ0 : 0 < β) (hβhi : β < Real.pi / 4)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    squeezeSlit β w ∈ Complex.slitPlane ∧ squeezeSlit β w ≠ 1 := by
  have harg := squeezeSlit_arg hβ0 hβhi hw
  have hlo : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have hhi : w.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi hw)
  obtain ⟨h1, h2⟩ := squeezeAngle_mem_Ioo hβ0 hβhi hlo hhi
  have harg_neg : (squeezeSlit β w).arg < 0 := by linarith [Real.pi_pos]
  have hne0 : squeezeSlit β w ≠ 0 := by
    rw [← norm_pos_iff, squeezeSlit_norm]
    exact norm_pos_iff.mpr (Complex.slitPlane_ne_zero hw)
  refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [Real.pi_pos], hne0⟩, ?_⟩
  intro h1eq
  rw [h1eq, Complex.arg_one] at harg_neg
  exact lt_irrefl 0 harg_neg

lemma lensSqueeze_props {β : ℝ} (hβ0 : 0 < β) (hβhi : β < Real.pi / 4) :
    let dom : Set ℂ := {-1, 1} ∪ (segment ℝ (-1 : ℂ) 1)ᶜ
    lensSqueeze β (-1) = -1 ∧ lensSqueeze β 1 = 1 ∧
    (∀ z ∉ segment ℝ (-1 : ℂ) 1,
      lensSqueeze β z ∉ segment ℝ (-1 : ℂ) 1 ∧
      (mobius (lensSqueeze β z)).arg = squeezeAngle β (mobius z).arg) ∧
    Set.InjOn (lensSqueeze β) dom ∧
    ContinuousOn (lensSqueeze β) dom := by
  intro dom
  have hneg1 : lensSqueeze β (-1) = -1 := by simp [lensSqueeze]
  have h1 : lensSqueeze β 1 = 1 := by
    have hne : (1 : ℂ) ≠ -1 := by norm_num
    simp [lensSqueeze, hne]
  have hoff : ∀ z ∉ segment ℝ (-1 : ℂ) 1,
      lensSqueeze β z = mobius (squeezeSlit β (mobius z)) ∧
      lensSqueeze β z ∉ segment ℝ (-1 : ℂ) 1 ∧
      (mobius (lensSqueeze β z)).arg = squeezeAngle β (mobius z).arg := by
    intro z hz
    have hz_neg1 : z ≠ -1 := fun h ↦ hz (h ▸ left_mem_segment ℝ _ _)
    have hz_1 : z ≠ 1 := fun h ↦ hz (h ▸ right_mem_segment ℝ _ _)
    have heq : lensSqueeze β z = mobius (squeezeSlit β (mobius z)) := by
      dsimp only [lensSqueeze]; simp only [hz_neg1, hz_1, ↓reduceIte]
    have hslit := (mobius_mem_slitPlane_iff.mp hz).2
    obtain ⟨hsq_slit, hsq_ne1⟩ := squeezeSlit_mem_slitPlane_and_ne_one hβ0 hβhi hslit
    have hnotseg : mobius (squeezeSlit β (mobius z)) ∉ segment ℝ (-1 : ℂ) 1 := by
      rw [mobius_mem_slitPlane_iff]
      exact ⟨mobius_ne_one hsq_ne1, by rwa [mobius_invol hsq_ne1]⟩
    refine ⟨heq, heq.symm ▸ hnotseg, ?_⟩
    rw [heq, mobius_invol hsq_ne1, squeezeSlit_arg hβ0 hβhi hslit]
  -- Injectivity on dom
  have hinj : Set.InjOn (lensSqueeze β) dom := by
    intro z₁ hz₁ z₂ hz₂ heq
    rcases hz₁ with (rfl | rfl) | hz₁
    · rcases hz₂ with (rfl | rfl) | hz₂
      · rfl
      · rw [hneg1, h1] at heq; norm_num at heq
      · exfalso; rw [hneg1] at heq
        exact (hoff z₂ hz₂).2.1 (heq.symm ▸ left_mem_segment ℝ _ _)
    · rcases hz₂ with (rfl | rfl) | hz₂
      · rw [h1, hneg1] at heq; norm_num at heq
      · rfl
      · exfalso; rw [h1] at heq
        exact (hoff z₂ hz₂).2.1 (heq.symm ▸ right_mem_segment ℝ _ _)
    · rcases hz₂ with (rfl | rfl) | hz₂
      · exfalso; rw [hneg1] at heq
        exact (hoff z₁ hz₁).2.1 (heq ▸ left_mem_segment ℝ _ _)
      · exfalso; rw [h1] at heq
        exact (hoff z₁ hz₁).2.1 (heq ▸ right_mem_segment ℝ _ _)
      · have hslit1 := (mobius_mem_slitPlane_iff.mp hz₁).2
        have hslit2 := (mobius_mem_slitPlane_iff.mp hz₂).2
        have hz1_ne1 := (mobius_mem_slitPlane_iff.mp hz₁).1
        have hz2_ne1 := (mobius_mem_slitPlane_iff.mp hz₂).1
        obtain ⟨_, hsq1_ne1⟩ := squeezeSlit_mem_slitPlane_and_ne_one hβ0 hβhi hslit1
        obtain ⟨_, hsq2_ne1⟩ := squeezeSlit_mem_slitPlane_and_ne_one hβ0 hβhi hslit2
        have hsq_eq : squeezeSlit β (mobius z₁) = squeezeSlit β (mobius z₂) := by
          have := congrArg mobius heq
          rw [(hoff z₁ hz₁).1, (hoff z₂ hz₂).1,
            mobius_invol hsq1_ne1, mobius_invol hsq2_ne1] at this
          exact this
        have hnorm_eq : ‖mobius z₁‖ = ‖mobius z₂‖ := by
          have := congrArg norm hsq_eq; rwa [squeezeSlit_norm, squeezeSlit_norm] at this
        have harg_eq : (mobius z₁).arg = (mobius z₂).arg := by
          have := congrArg Complex.arg hsq_eq
          rw [squeezeSlit_arg hβ0 hβhi hslit1, squeezeSlit_arg hβ0 hβhi hslit2] at this
          exact (squeezeAngle_strictMono hβ0).injective this
        have hmob_eq : mobius z₁ = mobius z₂ := by
          rw [← Complex.norm_mul_exp_arg_mul_I (mobius z₁),
            ← Complex.norm_mul_exp_arg_mul_I (mobius z₂), hnorm_eq, harg_eq]
        have := congrArg mobius hmob_eq
        rwa [mobius_invol hz1_ne1, mobius_invol hz2_ne1] at this
  -- Continuity on dom
  have hcont : ContinuousOn (lensSqueeze β) dom := by
    intro z₀ hz₀
    rcases hz₀ with (rfl | rfl) | hz₀
    · -- Continuity at -1 via explicit norm bound
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ : ℝ := min (1 / 2) (ε / 4)
      refine ⟨δ, lt_min (by norm_num) (by linarith), fun z hz_dom hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      rw [hneg1]
      rcases hz_dom with (rfl | rfl) | hz
      · simpa [hneg1] using hε
      · exfalso
        have : ‖(1 : ℂ) - (-1)‖ = 2 := by norm_num
        rw [this] at hdist
        linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
      · rw [(hoff z hz).1]
        have hslit := (mobius_mem_slitPlane_iff.mp hz).2
        obtain ⟨_, hsq_ne1⟩ := squeezeSlit_mem_slitPlane_and_ne_one hβ0 hβhi hslit
        set w := squeezeSlit β (mobius z)
        have hw_sub : mobius w - (-1) = 2 * w / (w - 1) := by
          unfold mobius; field_simp [sub_ne_zero.mpr hsq_ne1]; ring
        have hzm1 : 1 ≤ ‖z - 1‖ := by
          have htri : ‖(-1 : ℂ) - 1‖ ≤ ‖z - (-1)‖ + ‖z - 1‖ := by
            have := norm_sub_le (z - (-1)) (z - 1)
            have h1 : (z - (-1)) - (z - 1) = (2 : ℂ) := by ring
            have h2 : (-1 : ℂ) - 1 = -(2 : ℂ) := by ring
            rw [h1] at this; rw [h2, norm_neg]; exact this
          have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
          have hd12 : δ ≤ 1 / 2 := min_le_left _ _
          linarith
        have hw_norm : ‖w‖ ≤ ‖z - (-1)‖ := by
          dsimp only [w]; rw [squeezeSlit_norm]; unfold mobius
          rw [norm_div, show z + 1 = z - (-1) by ring]
          exact div_le_self (norm_nonneg _) hzm1
        have hw_lt : ‖w‖ < 1 / 2 := lt_of_le_of_lt hw_norm (lt_of_lt_of_le hdist (min_le_left _ _))
        have hden_ge : 1 / 2 ≤ ‖w - 1‖ := by
          have := norm_sub_norm_le (1 : ℂ) w
          rw [norm_one, norm_sub_rev] at this
          linarith
        rw [hw_sub, norm_div, norm_mul, Complex.norm_ofNat]
        calc 2 * ‖w‖ / ‖w - 1‖ ≤ 2 * ‖w‖ / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
          _ = 4 * ‖w‖ := by ring
          _ ≤ 4 * ‖z - (-1)‖ := by linarith
          _ < 4 * δ := by linarith
          _ ≤ 4 * (ε / 4) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ = ε := by ring
    · -- Continuity at 1 via explicit norm bound
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ : ℝ := min (1 / 2) (ε / 4)
      refine ⟨δ, lt_min (by norm_num) (by linarith), fun z hz_dom hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      rw [h1]
      rcases hz_dom with (rfl | rfl) | hz
      · exfalso
        have : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
        rw [this] at hdist
        linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
      · simpa [h1] using hε
      · rw [(hoff z hz).1]
        have hslit := (mobius_mem_slitPlane_iff.mp hz).2
        obtain ⟨_, hsq_ne1⟩ := squeezeSlit_mem_slitPlane_and_ne_one hβ0 hβhi hslit
        set w := squeezeSlit β (mobius z)
        have hw_sub : mobius w - 1 = 2 / (w - 1) := by
          unfold mobius; field_simp [sub_ne_zero.mpr hsq_ne1]; ring
        have hzp1 : 3 / 2 ≤ ‖z + 1‖ := by
          have htri : ‖(1 : ℂ) + 1‖ ≤ ‖z + 1‖ + ‖z - 1‖ := by
            have := norm_sub_le (z + 1) (z - 1)
            have h1 : (z + 1) - (z - 1) = (2 : ℂ) := by ring
            have h2 : (1 : ℂ) + 1 = 2 := by ring
            rw [h1] at this; rw [h2]; exact this
          have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
          have hd12 : δ ≤ 1 / 2 := min_le_left _ _
          linarith
        have hz1_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr
          (sub_ne_zero.mpr (mobius_mem_slitPlane_iff.mp hz).1)
        have hw_norm_ge : 3 / (2 * ‖z - 1‖) ≤ ‖w‖ := by
          dsimp only [w]; rw [squeezeSlit_norm]; unfold mobius; rw [norm_div]
          calc 3 / (2 * ‖z - 1‖) = (3 / 2) / ‖z - 1‖ := by ring
            _ ≤ ‖z + 1‖ / ‖z - 1‖ := div_le_div_of_nonneg_right hzp1 hz1_pos.le
        have hden_ge : 1 / (2 * ‖z - 1‖) ≤ ‖w - 1‖ := by
          have htri := norm_sub_norm_le w (1 : ℂ)
          rw [norm_one] at htri
          have h1le : 1 ≤ 1 / (2 * ‖z - 1‖) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
          have h3 : 3 / (2 * ‖z - 1‖) - 1 ≥ 1 / (2 * ‖z - 1‖) := by
            have : 3 / (2 * ‖z - 1‖) = 1 / (2 * ‖z - 1‖) + 2 / (2 * ‖z - 1‖) := by ring
            have : 1 ≤ 2 / (2 * ‖z - 1‖) := by
              rw [le_div_iff₀ (by positivity)]
              linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
            linarith
          linarith
        rw [hw_sub, norm_div, Complex.norm_ofNat]
        calc 2 / ‖w - 1‖ ≤ 2 / (1 / (2 * ‖z - 1‖)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
          _ = 4 * ‖z - 1‖ := by field_simp [hz1_pos.ne']; ring
          _ < 4 * δ := by linarith
          _ ≤ 4 * (ε / 4) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ = ε := by ring
    · -- Continuity at z₀ ∉ [-1, 1] (open neighborhood avoids [-1, 1]!)
      have hopen_compl : IsOpen (segment ℝ (-1 : ℂ) 1)ᶜ := by
        rw [← path_segment_range]
        exact (isCompact_range (_root_.Path.segment (-1 : ℂ) 1).continuous).isClosed.isOpen_compl
      have hcont_at : ContinuousAt (fun z ↦ mobius (squeezeSlit β (mobius z))) z₀ := by
        have hm0 := mobius_mem_slitPlane_iff.mp hz₀
        have hcont_m0 : ContinuousAt mobius z₀ := by
          unfold mobius
          exact (continuousAt_id.add continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hm0.1)
        have hcont_sq : ContinuousAt (squeezeSlit β) (mobius z₀) := by
          unfold squeezeSlit
          have hcont_arg : ContinuousAt (fun w : ℂ ↦ squeezeAngle β w.arg) (mobius z₀) := by
            dsimp only [squeezeAngle]
            exact continuousAt_const.add (continuousAt_const.mul
              ((Complex.continuousAt_arg hm0.2).add continuousAt_const))
          exact (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).mul
            (Complex.continuous_exp.continuousAt.comp
              ((Complex.continuous_ofReal.continuousAt.comp hcont_arg).mul continuousAt_const))
        have hsq_ne1 := (squeezeSlit_mem_slitPlane_and_ne_one hβ0 hβhi hm0.2).2
        have hcont_m1 : ContinuousAt mobius (squeezeSlit β (mobius z₀)) := by
          unfold mobius
          exact (continuousAt_id.add continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hsq_ne1)
        exact ContinuousAt.comp (f := fun z ↦ squeezeSlit β (mobius z))
          hcont_m1 (hcont_sq.comp hcont_m0)
      refine (hcont_at.continuousWithinAt).congr_of_eventuallyEq ?_ (hoff z₀ hz₀).1
      filter_upwards [nhdsWithin_le_nhds (hopen_compl.mem_nhds hz₀)] with z hz
      exact (hoff z hz).1
  exact ⟨hneg1, h1, fun z hz ↦ (hoff z hz).2, hinj, hcont⟩


end MobiusLensMap

end SimpleGraph
