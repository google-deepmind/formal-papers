module

public import PaperLib.Topology.SurfaceMappingClass.TorusInnerBigon
public import PaperLib.Topology.SurfaceMappingClass.PlanarBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Torus Innermost-Bigon Elimination for Simple Meridian Curves

Using the innermost right-sided bigon from `TorusInnerBigon` and the planar bigon push from
`PlanarBigon`, this module proves bigon elimination on the two-torus $\mathbb{T}^2$:

1. **Vertical bigon elimination (`exists_ambientIsotopy_vertTorus_disjoint_vertical`)**:
   - Strong induction on `(vertTorusCrossings x₀ γ).ncard` pushes any `IsVertTorusCurve x₀ γ`
     into a single open vertical strip `{z | k₀ + x₀ - 1 < z.re < k₀ + x₀}` via an ambient isotopy
     of `Circle × Circle` and its `ℤ²`-equivariant lift on `ℂ`.
2. **Horizontal meridian elimination (`IsTorusMeridianCurve`,
   `exists_ambientIsotopy_torus_disjoint_horizontal`)**:
   - Conjugating by the `90°` rotation `z ↦ -i * z` (`(u, v) ↦ (v, u⁻¹)`) converts any simple
     `1`-quasi-periodic meridian curve transverse to `ℝ × (ℤ + y₀)` into an `IsVertTorusCurve`,
     producing an ambient isotopy of `Circle × Circle` whose `ℤ²`-equivariant lift pushes `γ` into
     a horizontal strip `{z | k₀ + y₀ - 1 < z.im < k₀ + y₀}` disjoint from `ℝ × (ℤ + y₀)`.
-/

public section

open Set Function Filter Metric Topology unitInterval TopologicalSpace
open scoped Real
open PaperLib.LowComplexityTorus

namespace TauCeti

/-! ### 1. Single-Step Bigon Push for `IsVertTorusCurve` -/

section VertBigonElimination

/-- Auxiliary real-interval reparametrization `I → ℝ` traversing `[a, b]` forward (`flip = false`)
or backward (`flip = true`). -/
private def reparamRealIcc (a b : ℝ) (flip : Bool) (s : I) : ℝ :=
  if flip then (1 - (s : ℝ)) * b + (s : ℝ) * a else (1 - (s : ℝ)) * a + (s : ℝ) * b

private lemma continuous_reparamRealIcc (a b : ℝ) (flip : Bool) :
    Continuous (reparamRealIcc a b flip) := by
  unfold reparamRealIcc; split_ifs <;> fun_prop

private lemma injective_reparamRealIcc {a b : ℝ} (hab : a < b) (flip : Bool) :
    Injective (reparamRealIcc a b flip) := by
  intro s₁ s₂ h; apply Subtype.ext; unfold reparamRealIcc at h; split_ifs at h <;> nlinarith

private lemma range_reparamRealIcc {a b : ℝ} (hab : a < b) (flip : Bool) :
    range (reparamRealIcc a b flip) = Icc a b := by
  ext t; simp only [mem_range, mem_Icc, reparamRealIcc]
  split_ifs
  · constructor
    · rintro ⟨s, rfl⟩; exact ⟨by nlinarith [s.property.1, s.property.2], by nlinarith
        [s.property.1, s.property.2]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(b - t) / (b - a), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp only; field_simp [(sub_pos.mpr hab).ne']; ring
  · constructor
    · rintro ⟨s, rfl⟩; exact ⟨by nlinarith [s.property.1, s.property.2], by nlinarith
        [s.property.1, s.property.2]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(t - a) / (b - a), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp only; field_simp [(sub_pos.mpr hab).ne']; ring

private lemma reparamRealIcc_mem_Ioo {a b : ℝ} (hab : a < b) (flip : Bool)
    {s : I} (hs : s ∈ Ioo (0 : I) 1) : reparamRealIcc a b flip s ∈ Ioo a b := by
  have h0 : (0 : ℝ) < (s : ℝ) := hs.1
  have h1 : (s : ℝ) < 1 := hs.2
  unfold reparamRealIcc; split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩

/-- Single-step innermost-bigon push for an `IsVertTorusCurve x₀ γ` with a crossing in `[0, 1)`:
produces an ambient isotopy `Φ : AmbientIsotopy (Circle × Circle)` with `ℤ²`-equivariant lift
`Ψ : AmbientIsotopy ℂ` such that `γ' := Ψ.finalHomeomorph ∘ γ` is again an `IsVertTorusCurve x₀ γ'`
with strictly fewer crossings in `[0, 1)`. -/
private lemma exists_vertTorus_bigon_step {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    (hne : (vertTorusCrossings x₀ γ).Nonempty) :
    ∃ (Φ : AmbientIsotopy (Circle × Circle)) (Ψ : AmbientIsotopy ℂ),
      (∀ t z, torusCover (Ψ.toContinuousMap (t, z)) = Φ.toContinuousMap (t, torusCover z)) ∧
      (∀ t z (m n : ℤ), Ψ.toContinuousMap (t, z + (m : ℂ) + (n : ℂ) * Complex.I) =
        Ψ.toContinuousMap (t, z) + (m : ℂ) + (n : ℂ) * Complex.I) ∧
      IsVertTorusCurve x₀ (fun t ↦ Ψ.finalHomeomorph (γ t)) ∧
      (vertTorusCrossings x₀ (fun t ↦ Ψ.finalHomeomorph (γ t))).ncard <
        (vertTorusCrossings x₀ γ).ncard := by
  classical
  obtain ⟨m₀, a₀, b₀, ha₀b₀, hb₀a₀1, ha₀_re, hb₀_re, hab₀_in,
    hJC₀, hB₀_re, hB₀_disj, hB₀_disj_lat⟩ := exists_innermost_vertTorus_bigon hγ hne
  let pa : ℂ := γ a₀ + (m₀ : ℂ); let pb : ℂ := γ b₀ + (m₀ : ℂ)
  let C₀ : Set ℂ := ((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪ segment ℝ pa pb
  let B₀ : Set ℂ := filledHull C₀
  have hpab : pa ≠ pb := fun h ↦ ha₀b₀.ne (hγ.injective (add_right_cancel h))
  have hB₀_cpt : IsCompact B₀ := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hJC₀.isClosed.isClosed_filledHull, isBounded_filledHull.mpr hJC₀.isCompact.isBounded⟩
  obtain ⟨zmax, hzmax_mem, hzmax_max⟩ :=
    hB₀_cpt.exists_isMaxOn ⟨pa, subset_filledHull (Or.inr (left_mem_segment ℝ pa pb))⟩
      Complex.continuous_re.continuousOn
  let gap : ℝ := x₀ + 1 - zmax.re
  have hgap : 0 < gap := sub_pos.mpr (hB₀_re zmax hzmax_mem).2
  obtain ⟨ra₀, hra₀p, ua, va, hua, hva, hloca₀⟩ :=
    hγ.local_segment a₀ ⟨-m₀, by push_cast; linarith⟩
  obtain ⟨rb₀, hrb₀p, ub, vb, hub, hvb, hlocb₀⟩ :=
    hγ.local_segment b₀ ⟨-m₀, by push_cast; linarith⟩
  have hloc_shrink {p u v : ℂ} {r r' : ℝ} (hrr : r' ≤ r)
      (hloc : ball p r ∩ range γ = ball p r ∩ segment ℝ u v) :
      ball p r' ∩ range γ = ball p r' ∩ segment ℝ u v := by
    ext w; have h1 := Set.ext_iff.mp hloc w; simp only [mem_inter_iff] at h1 ⊢
    exact ⟨fun ⟨hB, hR⟩ ↦ ⟨hB, (h1.mp ⟨ball_subset_ball hrr hB, hR⟩).2⟩,
      fun ⟨hB, hS⟩ ↦ ⟨hB, (h1.mpr ⟨ball_subset_ball hrr hB, hS⟩).2⟩⟩
  have hseg_re_inj {p u v : ℂ} {r : ℝ} (huv : u.re < v.re)
      (hloc : ball p r ∩ range γ = ball p r ∩ segment ℝ u v)
      {s₁ s₂ : ℝ} (h1 : γ s₁ ∈ ball p r) (h2 : γ s₂ ∈ ball p r)
      (hreq : (γ s₁).re = (γ s₂).re) : s₁ = s₂ := by
    have hS1 := ((Set.ext_iff.mp hloc (γ s₁)).mp ⟨h1, mem_range_self s₁⟩).2
    have hS2 := ((Set.ext_iff.mp hloc (γ s₂)).mp ⟨h2, mem_range_self s₂⟩).2
    rw [segment_eq_image] at hS1 hS2; rcases hS1 with ⟨t1, -, ht1⟩; rcases hS2 with ⟨t2, -, ht2⟩
    have hteq : t1 = t2 := by
      have e1 := congrArg Complex.re ht1; have e2 := congrArg Complex.re ht2
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at e1 e2; nlinarith
    exact hγ.injective (ht1.symm.trans (hteq ▸ ht2))
  let ra : ℝ := min ra₀ (dist pa pb / 4); let rb : ℝ := min rb₀ (dist pa pb / 4)
  have hrap : 0 < ra := lt_min hra₀p (div_pos (dist_pos.mpr hpab) (by norm_num))
  have hrbp : 0 < rb := lt_min hrb₀p (div_pos (dist_pos.mpr hpab) (by norm_num))
  have hloca := hloc_shrink (r' := ra) (min_le_left _ _) hloca₀
  have hlocb := hloc_shrink (r' := rb) (min_le_left _ _) hlocb₀
  obtain ⟨εa, hεap, hstuba⟩ := exists_vertTorus_left_stub_left hγ ha₀b₀ (by linarith)
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hrap hua hva hloca
  obtain ⟨εb, hεbp, hstubb⟩ := exists_vertTorus_left_stub_right hγ ha₀b₀ (by linarith)
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hrbp hub hvb hlocb
  let ε₀ : ℝ := min (min εa εb) (min 1 (gap / 4)) / 2
  have hε₀p : 0 < ε₀ := half_pos (lt_min (lt_min hεap hεbp) (lt_min zero_lt_one (by linarith)))
  have hε₀_lt_min : ε₀ < min εa εb := lt_of_lt_of_le
    (half_lt_self (lt_min (lt_min hεap hεbp) (lt_min zero_lt_one (by linarith)))) (min_le_left _ _)
  obtain ⟨a_out, _, -, ha_out_re, -, ha_out_lt, ha_out_gap, ha_out_Ico, -⟩ :=
    hstuba ε₀ ⟨hε₀p, lt_of_lt_of_le hε₀_lt_min (min_le_left _ _)⟩
  obtain ⟨b_out, _, -, hb_out_re, -, hb_out_gt, hb_out_gap, hb_out_Ioc, -⟩ :=
    hstubb ε₀ ⟨hε₀p, lt_of_lt_of_le hε₀_lt_min (min_le_right _ _)⟩
  -- Choose `δ_lat > 0` so `thickening δ_lat B₀` is disjoint from all nonzero `ℤ²`-translates.
  obtain ⟨M_B, hM_B⟩ := isBounded_iff_forall_norm_le.mp hB₀_cpt.isBounded
  let L_lat : ℕ := Nat.ceil (2 * M_B + 4)
  let nearLat : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(L_lat : ℤ)) L_lat) ×ˢ (Finset.Icc (-(L_lat : ℤ)) L_lat)).erase (0, 0)
  have hlat_gap : ∀ p ∈ nearLat, ∃ d > (0 : ℝ),
      Disjoint (thickening d B₀)
        ((fun z ↦ z + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' thickening d B₀) := by
    intro p hp
    have hp0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      have hne := (Finset.mem_erase.mp hp).1
      by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
    let Bsh : Set ℂ := (fun z ↦ z + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' B₀
    have hBsh_cl : IsClosed Bsh := (hB₀_cpt.image (by fun_prop)).isClosed
    obtain ⟨δ, hδp, hthick⟩ := hB₀_cpt.exists_thickening_subset_open hBsh_cl.isOpen_compl
      (Set.disjoint_left.mp (hB₀_disj_lat p.1 p.2 hp0))
    refine ⟨δ / 2, half_pos hδp, Set.disjoint_left.mpr fun z hz1 ⟨w, hw, hEq⟩ ↦ ?_⟩
    rcases mem_thickening_iff.mp hz1 with ⟨u, hu, hdu⟩
    rcases mem_thickening_iff.mp hw with ⟨v, hv, hdv⟩
    have hdist : dist (v + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) u < δ := by
      calc dist (v + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) u
          ≤ dist (v + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) z + dist z u := dist_triangle _ _ _
        _ = dist v w + dist z u := by
            rw [← hEq]; simp [Complex.dist_eq]
        _ < δ / 2 + δ / 2 := add_lt_add (by rwa [dist_comm]) hdu
        _ = δ := add_halves δ
    exact hthick (mem_thickening_iff.mpr ⟨u, hu, hdist⟩) ⟨v, hv, rfl⟩
  choose d_lat hd_lat_pos hd_lat_disj using hlat_gap
  let d_lat_set : Finset ℝ := insert 1 (nearLat.attach.image fun p ↦ d_lat p.val p.property)
  let δ_lat : ℝ := d_lat_set.min' (Finset.insert_nonempty _ _)
  have hδ_lat_pos : 0 < δ_lat := by
    rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hr' with ⟨⟨p, hp⟩, -, rfl⟩; exact hd_lat_pos p hp
  have hδ_lat_le1 : δ_lat ≤ 1 := Finset.min'_le _ 1 (Finset.mem_insert_self _ _)
  have hthick_lat_disj : ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      Disjoint (thickening δ_lat B₀)
        ((fun z ↦ z + (m : ℂ) + (n : ℂ) * Complex.I) '' thickening δ_lat B₀) := by
    intro m n hmn
    by_cases hnear : (m, n) ∈ nearLat
    · have hle : δ_lat ≤ d_lat (m, n) hnear := Finset.min'_le _ _
        (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨(m, n), hnear⟩, Finset.mem_attach _ _, rfl⟩))
      exact (hd_lat_disj (m, n) hnear).mono (thickening_mono hle B₀)
        (image_mono (thickening_mono hle B₀))
    · refine Set.disjoint_left.mpr fun z hz1 ⟨w, hw, hEq⟩ ↦ ?_
      rcases mem_thickening_iff.mp hz1 with ⟨u, hu, hdu⟩
      rcases mem_thickening_iff.mp hw with ⟨v, hv, hdv⟩
      have hmn_norm : ‖(m : ℂ) + (n : ℂ) * Complex.I‖ ≤ 2 * M_B + 2 := by
        have h1 : (m : ℂ) + (n : ℂ) * Complex.I = (z - u) + u - (w - v) - v := by
          linear_combination hEq
        rw [h1]
        have huM : ‖u‖ ≤ M_B := hM_B u hu; have hvM : ‖v‖ ≤ M_B := hM_B v hv
        have hzu : ‖z - u‖ < 1 := (Complex.dist_eq z u ▸ hdu).trans_le hδ_lat_le1
        have hwv : ‖w - v‖ < 1 := (Complex.dist_eq w v ▸ hdv).trans_le hδ_lat_le1
        linarith [norm_sub_le ((z - u) + u - (w - v)) v, norm_sub_le ((z - u) + u) (w - v),
          norm_add_le (z - u) u]
      have hm_le : |(m : ℝ)| ≤ 2 * M_B + 2 := by
        simpa using (Complex.abs_re_le_norm ((m : ℂ) + (n : ℂ) * Complex.I)).trans hmn_norm
      have hn_le : |(n : ℝ)| ≤ 2 * M_B + 2 := by
        simpa using (Complex.abs_im_le_norm ((m : ℂ) + (n : ℂ) * Complex.I)).trans hmn_norm
      have hL : 2 * M_B + 4 ≤ (L_lat : ℝ) := Nat.le_ceil _
      refine hnear (Finset.mem_erase.mpr ⟨fun h ↦ hmn.elim (fun h1 ↦ h1 (congrArg Prod.fst h))
        (fun h2 ↦ h2 (congrArg Prod.snd h)), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩⟩)
      · exact_mod_cast (show -(L_lat : ℝ) ≤ m by linarith [(abs_le.mp hm_le).1])
      · exact_mod_cast (show (m : ℝ) ≤ L_lat by linarith [(abs_le.mp hm_le).2])
      · exact_mod_cast (show -(L_lat : ℝ) ≤ n by linarith [(abs_le.mp hn_le).1])
      · exact_mod_cast (show (n : ℝ) ≤ L_lat by linarith [(abs_le.mp hn_le).2])
  -- Construct `U₀` avoiding all other shifts and outer curve arcs.
  obtain ⟨Mγ, hMγ⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image hγ.continuous : IsCompact (γ '' Icc (0 : ℝ) 1)).isBounded
  have hMγ_re : ∀ t : ℝ, |(γ t).re| ≤ Mγ := fun t ↦ by
    have h1 := hγ.re_periodic (Int.fract t) ⌊t⌋
    rw [show Int.fract t + (⌊t⌋ : ℝ) = t by linarith [Int.floor_add_fract t]] at h1
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans (hMγ _ ⟨Int.fract t,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩)
  let M_int : ℕ := Nat.ceil (Mγ + |x₀| + 4)
  have hshift_far (m : ℤ) (hm : M_int < m.natAbs) (t : ℝ) : 2 < |(γ t + (m : ℂ)).re - x₀| := by
    have hre_le : |(γ t).re| ≤ Mγ := hMγ_re t
    have hm_gt : Mγ + |x₀| + 4 ≤ (m.natAbs : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm.le)
    have h1 : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have htri : |(m : ℝ)| ≤ |(γ t).re + m - x₀| + |(γ t).re| + |x₀| := by
      have h2 := abs_add_le ((γ t).re + m - x₀ - (γ t).re) x₀
      rw [show (γ t).re + m - x₀ - (γ t).re + x₀ = (m : ℝ) by ring] at h2
      linarith [abs_sub ((γ t).re + m - x₀) (γ t).re]
    simp only [Complex.add_re, Complex.intCast_re]; linarith
  let T_im : ℕ := Nat.ceil (M_B + Mγ + |a₀| + |b₀| + 6)
  have hT_far (t : ℝ) (ht : (T_im : ℝ) < |t|) (m : ℤ) : M_B + 2 < |(γ t + (m : ℂ)).im| := by
    let n : ℤ := ⌊t⌋
    have him : (γ t).im = (γ (Int.fract t)).im - (n : ℝ) := by
      have h1 := hγ.im_add_int (Int.fract t) n
      rw [show Int.fract t + (n : ℝ) = t by dsimp only [n]; linarith [Int.floor_add_fract t]] at h1
      exact h1
    have hfr_im : |(γ (Int.fract t)).im| ≤ Mγ :=
      (Complex.abs_im_le_norm _).trans (hMγ _ ⟨Int.fract t,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩)
    have hT : M_B + Mγ + |a₀| + |b₀| + 6 ≤ (T_im : ℝ) := Nat.le_ceil _
    have hn_ge : M_B + Mγ + 3 < |(n : ℝ)| := by
      have hfl := Int.floor_le t; have hfl2 := Int.lt_floor_add_one t
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht
        rw [abs_of_nonneg (show (0 : ℝ) ≤ n by exact_mod_cast Int.floor_nonneg.mpr h0)]
        linarith [abs_nonneg a₀, abs_nonneg b₀]
      · rw [abs_of_neg h0] at ht
        have hn_le : (n : ℝ) ≤ 0 := by
          exact_mod_cast (Int.floor_le_iff.mpr (by norm_num; linarith) : n ≤ 0)
        rw [abs_of_nonpos hn_le]; linarith [abs_nonneg a₀, abs_nonneg b₀]
    simp only [Complex.add_im, Complex.intCast_im, add_zero, him]
    have htri : |(n : ℝ)| ≤ |(γ (Int.fract t)).im - (n : ℝ)| + |(γ (Int.fract t)).im| := by
      have h1 := abs_add_le ((γ (Int.fract t)).im - (n : ℝ)) (-(γ (Int.fract t)).im)
      rw [show (γ (Int.fract t)).im - (n : ℝ) + -(γ (Int.fract t)).im = -(n : ℝ) by ring,
        abs_neg, abs_neg] at h1; exact h1
    linarith
  let finShifts : Finset ℤ := (Finset.Icc (-(M_int : ℤ)) (M_int : ℤ)).erase m₀
  let K_far : Set ℂ :=
    (⋃ m ∈ finShifts, (fun t ↦ γ t + (m : ℂ)) '' Icc (-(T_im : ℝ)) (T_im : ℝ)) ∪
      ((fun t ↦ γ t + (m₀ : ℂ)) '' (Icc (-(T_im : ℝ)) a_out ∪ Icc b_out (T_im : ℝ)))
  have hKfar_cl : IsClosed K_far := IsClosed.union
    (finShifts.finite_toSet.isClosed_biUnion fun _ _ ↦
      (isCompact_Icc.image (hγ.continuous.add continuous_const)).isClosed)
    ((isCompact_Icc.union isCompact_Icc).image (hγ.continuous.add continuous_const)).isClosed
  let U₀ : Set ℂ :=
    (thickening δ_lat B₀ ∩ {z : ℂ | x₀ - 1 < z.re ∧ z.re < x₀ + 1 - gap / 2}) \ K_far
  have hU₀_open : IsOpen U₀ :=
    (isOpen_thickening.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))).sdiff hKfar_cl
  have hB₀_sub_U₀ : B₀ ⊆ U₀ := fun z hz ↦ by
    have hbd := hB₀_re z hz; have hzm : z.re ≤ zmax.re := hzmax_max hz
    refine ⟨⟨self_subset_thickening hδ_lat_pos B₀ hz,
      ⟨by linarith, by dsimp only [gap]; linarith⟩⟩, ?_⟩
    rintro (h1 | ⟨t, hL | hR, rfl⟩)
    · simp only [mem_iUnion, mem_image] at h1; rcases h1 with ⟨m, hm, t, -, rfl⟩
      exact hB₀_disj m t (Or.inl (Finset.mem_erase.mp hm).1) hz
    · exact hB₀_disj m₀ t (Or.inr fun h ↦ not_le_of_gt (lt_of_le_of_lt hL.2 ha_out_lt) h.1) hz
    · exact hB₀_disj m₀ t (Or.inr fun h ↦ not_le_of_gt (lt_of_lt_of_le hb_out_gt hR.1) h.2) hz
  -- Thicken `B₀` inside `U₀` via Schoenflies homeomorphism `H₀` and choose small `ε > 0`.
  obtain ⟨H₀, -, -, hH₀D⟩ := hJC₀.exists_homeomorph_image_sphere
  obtain ⟨δρ₀, hδρ₀p, hthick₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hU₀_open.preimage H₀.continuous) (fun z hz ↦ hB₀_sub_U₀ (by
      change H₀ z ∈ filledHull C₀; rw [← hH₀D]; exact ⟨z, hz, rfl⟩))
  let ρ : ℝ := 1 + δρ₀ / 2; have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hH₀ρ_sub : H₀ '' closedBall (0 : ℂ) ρ ⊆ U₀ := by
    rintro _ ⟨z, hz, rfl⟩; refine hthick₀ (mem_thickening_iff.mpr ?_)
    by_cases h1 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hδρ₀p⟩
    · push Not at h1; let u : ℂ := (‖z‖⁻¹ : ℝ) • z
      refine ⟨u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (by linarith)]), ?_⟩
      rw [Complex.dist_eq, show z - u = (1 - ‖z‖⁻¹) • z by simp only [u, sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hzle : ‖z‖ ≤ 1 + δρ₀ / 2 := mem_closedBall_zero_iff.mp hz; linarith
  obtain ⟨δ_ρ, hδ_ρp, hthick_B₀⟩ := hB₀_cpt.exists_thickening_subset_open
    (H₀.isOpenMap _ isOpen_ball) (fun z hz ↦
      (image_mono (closedBall_subset_ball hρ_gt)) (by change z ∈ filledHull C₀ at hz; rwa [hH₀D]))
  let ra' : ℝ := min ra (δ_ρ / 2); let rb' : ℝ := min rb (δ_ρ / 2)
  have hra'p : 0 < ra' := lt_min hrap (half_pos hδ_ρp)
  have hrb'p : 0 < rb' := lt_min hrbp (half_pos hδ_ρp)
  obtain ⟨εa', hεa'p, hstuba'⟩ := exists_vertTorus_left_stub_left hγ ha₀b₀ (by linarith)
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hra'p hua hva
    (hloc_shrink (r' := ra') (min_le_left _ _) hloca)
  obtain ⟨εb', hεb'p, hstubb'⟩ := exists_vertTorus_left_stub_right hγ ha₀b₀ (by linarith)
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hrb'p hub hvb
    (hloc_shrink (r' := rb') (min_le_left _ _) hlocb)
  let ε : ℝ := min (ε₀ / 2) (min (min εa' εb') (gap / 4)) / 2
  have hε2_pos : 0 < min (ε₀ / 2) (min (min εa' εb') (gap / 4)) :=
    lt_min (half_pos hε₀p) (lt_min (lt_min hεa'p hεb'p) (by linarith))
  have hε_pos : 0 < ε := half_pos hε2_pos
  have hε_lt_ε₀ : ε < ε₀ := by
    have := min_le_left (ε₀ / 2) (min (min εa' εb') (gap / 4)); dsimp only [ε]; linarith
  have hε_lt_1 : ε < 1 := by
    have := (min_le_right (min εa εb) (min (1 : ℝ) (gap / 4))).trans (min_le_left (1 : ℝ) (gap / 4))
    dsimp only [ε₀] at hε_lt_ε₀; linarith
  have hε_lt_a' : ε < εa' := lt_of_lt_of_le (half_lt_self hε2_pos)
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε_lt_b' : ε < εb' := lt_of_lt_of_le (half_lt_self hε2_pos)
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨a_ε, ra_ε, hra_εp, ha_ε_re, ha_ε_dist, ha_ε_lt, -, ha_ε_Ico, ha_ε_loc⟩ :=
    hstuba' ε ⟨hε_pos, hε_lt_a'⟩
  obtain ⟨b_ε, rb_ε, hrb_εp, hb_ε_re, hb_ε_dist, hb_ε_gt, -, hb_ε_Ioc, hb_ε_loc⟩ :=
    hstubb' ε ⟨hε_pos, hε_lt_b'⟩
  have ha_out_lt_ε : a_out < a_ε := lt_of_not_ge fun hle ↦ by
    linarith [(ha_ε_Ico a_out ⟨hle, ha_out_lt⟩).2.1, ha_out_re, hε_lt_ε₀]
  have hb_ε_lt_out : b_ε < b_out := lt_of_not_ge fun hle ↦ by
    linarith [(hb_ε_Ioc b_out ⟨hb_out_gt, hle⟩).2.1, hb_out_re, hε_lt_ε₀]
  have ha_guard_lt : ∀ s ∈ Ico a_out a_ε, (γ s + (m₀ : ℂ)).re < x₀ - ε := fun s hs ↦ by
    by_contra hge; push Not at hge
    have hlt_a0 := (ha_out_Ico s ⟨hs.1, hs.2.trans ha_ε_lt⟩).2.2
    obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc ha_ε_lt.le
      (Complex.continuous_re.comp hγ.continuous).continuousOn
      ⟨by change (γ a_ε).re ≤ (γ s).re; rw [ha_ε_re]
          simp only [Complex.add_re, Complex.intCast_re] at hge; linarith, hlt_a0.le⟩
    have hw_lt : w < a₀ := lt_of_le_of_ne hw.2 fun h ↦ hlt_a0.ne (h ▸ hwre).symm
    exact (lt_of_lt_of_le hs.2 hw.1).ne (hseg_re_inj (hua.trans hva) hloca
      (ball_subset_ball (by linarith) (ha_out_Ico s ⟨hs.1, hs.2.trans ha_ε_lt⟩).1)
      (ball_subset_ball (by linarith) (ha_out_Ico w ⟨ha_out_lt_ε.le.trans hw.1, hw_lt⟩).1)
      hwre.symm)
  have hb_guard_lt : ∀ s ∈ Ioc b_ε b_out, (γ s + (m₀ : ℂ)).re < x₀ - ε := fun s hs ↦ by
    by_contra hge; push Not at hge
    have hlt_b0 := (hb_out_Ioc s ⟨hb_ε_gt.trans hs.1, hs.2⟩).2.2
    obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc' hb_ε_gt.le
      (Complex.continuous_re.comp hγ.continuous).continuousOn
      ⟨by change (γ b_ε).re ≤ (γ s).re; rw [hb_ε_re]
          simp only [Complex.add_re, Complex.intCast_re] at hge; linarith, hlt_b0.le⟩
    have hw_gt : b₀ < w := lt_of_le_of_ne hw.1 fun h ↦ hlt_b0.ne (h ▸ hwre).symm
    exact (lt_of_le_of_lt hw.2 hs.1).ne' (hseg_re_inj (hub.trans hvb) hlocb
      (ball_subset_ball (by linarith) (hb_out_Ioc s ⟨hb_ε_gt.trans hs.1, hs.2⟩).1)
      (ball_subset_ball (by linarith) (hb_out_Ioc w ⟨hw_gt, hw.2.trans hb_ε_lt_out.le⟩).1)
      hwre.symm)
  -- Order endpoints vertically, invoke `exists_ambientIsotopy_bigon_push`, and extend to `T²`.
  let pa' : ℂ := γ a_ε + (m₀ : ℂ); let pb' : ℂ := γ b_ε + (m₀ : ℂ)
  have hpa'_re : pa'.re = x₀ - ε := by
    dsimp only [pa']; rw [Complex.add_re, Complex.intCast_re, ha_ε_re]; linarith
  have hpb'_re : pb'.re = x₀ - ε := by
    dsimp only [pb']; rw [Complex.add_re, Complex.intCast_re, hb_ε_re]; linarith
  have haε_lt_bε : a_ε < b_ε := (ha_ε_lt.trans ha₀b₀).trans hb_ε_gt
  have hpa'_dist : dist pa' pa < min (dist pa pb / 4) (δ_ρ / 4) := lt_min
    (by rw [show dist pa' pa = dist (γ a_ε) (γ a₀) by simp [pa', pa, Complex.dist_eq]]
        exact lt_of_lt_of_le ha_ε_dist
          (by linarith [(min_le_left ra (δ_ρ / 2)).trans (min_le_right _ _)]))
    (by rw [show dist pa' pa = dist (γ a_ε) (γ a₀) by simp [pa', pa, Complex.dist_eq]]
        exact lt_of_lt_of_le ha_ε_dist (by linarith [min_le_right ra (δ_ρ / 2)]))
  have hpb'_dist : dist pb' pb < min (dist pa pb / 4) (δ_ρ / 4) := lt_min
    (by rw [show dist pb' pb = dist (γ b_ε) (γ b₀) by simp [pb', pb, Complex.dist_eq]]
        exact lt_of_lt_of_le hb_ε_dist
          (by linarith [(min_le_left rb (δ_ρ / 2)).trans (min_le_right _ _)]))
    (by rw [show dist pb' pb = dist (γ b_ε) (γ b₀) by simp [pb', pb, Complex.dist_eq]]
        exact lt_of_lt_of_le hb_ε_dist (by linarith [min_le_right rb (δ_ρ / 2)]))
  have hpa'b'_ne : pa' ≠ pb' := fun h ↦ haε_lt_bε.ne (hγ.injective (add_right_cancel h))
  have him'_ne : pa'.im ≠ pb'.im := fun h ↦ hpa'b'_ne (Complex.ext (by linarith) h)
  let flip' : Bool := decide (pb'.im < pa'.im)
  let y₁' : ℝ := min pa'.im pb'.im; let y₂' : ℝ := max pa'.im pb'.im
  have hy₁₂' : y₁' < y₂' := lt_of_le_of_ne min_le_max fun h ↦ by
    dsimp only [y₁', y₂'] at h
    rcases le_total pa'.im pb'.im with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h; exact him'_ne h
    · rw [min_eq_right hle, max_eq_left hle] at h; exact him'_ne h.symm
  let β_ε : Path (⟨x₀ - ε, y₁'⟩ : ℂ) ⟨x₀ - ε, y₂'⟩ :=
    { toFun := fun s ↦ γ (reparamRealIcc a_ε b_ε flip' s) + (m₀ : ℂ)
      continuous_toFun :=
        (hγ.continuous.comp (continuous_reparamRealIcc _ _ _)).add continuous_const
      source' := by
        by_cases hf : pb'.im < pa'.im
        · rw [show flip' = true from decide_eq_true hf]
          dsimp only [reparamRealIcc]; simp only [ite_true]
          exact Complex.ext (by simpa [pa', pb'] using hpb'_re)
            (by dsimp only [y₁']; rw [min_eq_right hf.le]; simp [pb'])
        · rw [show flip' = false from decide_eq_false hf]
          dsimp only [reparamRealIcc]; simp only [Bool.false_eq_true, ite_false]
          exact Complex.ext (by simpa [pa', pb'] using hpa'_re)
            (by dsimp only [y₁']; rw [min_eq_left (not_lt.mp hf)]; simp [pa'])
      target' := by
        by_cases hf : pb'.im < pa'.im
        · rw [show flip' = true from decide_eq_true hf]
          dsimp only [reparamRealIcc]; simp only [ite_true]
          exact Complex.ext (by simpa [pa', pb'] using hpa'_re)
            (by dsimp only [y₂']; rw [max_eq_left hf.le]; simp [pa'])
        · rw [show flip' = false from decide_eq_false hf]
          dsimp only [reparamRealIcc]; simp only [Bool.false_eq_true, ite_false]
          exact Complex.ext (by simpa [pa', pb'] using hpb'_re)
            (by dsimp only [y₂']; rw [max_eq_right (not_lt.mp hf)]; simp [pb']) }
  have hβε_inj : Injective β_ε := fun s₁ s₂ h ↦
    injective_reparamRealIcc haε_lt_bε flip' (hγ.injective (add_right_cancel h))
  have hβε_range : range β_ε = (fun t ↦ γ t + (m₀ : ℂ)) '' Icc a_ε b_ε := by
    rw [← range_reparamRealIcc haε_lt_bε flip']
    ext z; simp only [mem_range, mem_image, exists_exists_eq_and]; rfl
  have hβε_right : ∀ s ∈ Ioo (0 : I) 1, x₀ - ε < (β_ε s).re := fun s hs ↦ by
    have ht := reparamRealIcc_mem_Ioo haε_lt_bε flip' hs
    set t := reparamRealIcc a_ε b_ε flip' s
    change x₀ - ε < (γ t + (m₀ : ℂ)).re
    rcases lt_or_ge t a₀ with h1 | h1
    · have hne : (γ t).re ≠ (γ a_ε).re := fun heq ↦ ht.1.ne' <|
        hseg_re_inj (hua.trans hva) hloca
          (ball_subset_ball (by linarith [min_le_left ra (δ_ρ / 2)]) (ha_ε_Ico t ⟨ht.1.le, h1⟩).1)
          (ball_subset_ball (by linarith [min_le_left ra (δ_ρ / 2)])
            (ha_ε_Ico a_ε ⟨le_rfl, ha_ε_lt⟩).1) heq
      have hgt := lt_of_le_of_ne (ha_ε_Ico t ⟨ht.1.le, h1⟩).2.1 (by rw [← ha_ε_re]; exact hne.symm)
      simp only [Complex.add_re, Complex.intCast_re]; linarith
    · rcases le_or_gt t b₀ with h2 | h2
      · rcases eq_or_lt_of_le h1 with rfl | hgt1
        · simp only [Complex.add_re, Complex.intCast_re]; linarith
        · rcases eq_or_lt_of_le h2 with rfl | hlt2
          · simp only [Complex.add_re, Complex.intCast_re]; linarith
          · simp only [Complex.add_re, Complex.intCast_re]; linarith [(hab₀_in t ⟨hgt1, hlt2⟩).1]
      · have hne : (γ t).re ≠ (γ b_ε).re := fun heq ↦ ht.2.ne <|
          hseg_re_inj (hub.trans hvb) hlocb
            (ball_subset_ball (by linarith [min_le_left rb (δ_ρ / 2)]) (hb_ε_Ioc t ⟨h2, ht.2.le⟩).1)
            (ball_subset_ball (by linarith [min_le_left rb (δ_ρ / 2)])
              (hb_ε_Ioc b_ε ⟨hb_ε_gt, le_rfl⟩).1) heq
        have hgt := lt_of_le_of_ne (hb_ε_Ioc t ⟨h2, ht.2.le⟩).2.1
          (by rw [← hb_ε_re]; exact hne.symm)
        simp only [Complex.add_re, Complex.intCast_re]; linarith
  have hBε_sub_U₀ :
      filledHull (range β_ε ∪ segment ℝ (⟨x₀ - ε, y₁'⟩ : ℂ) ⟨x₀ - ε, y₂'⟩) ⊆ U₀ := by
    refine (filledHull_subset_image_closedBall_pos H₀ (by linarith) ?_).trans hH₀ρ_sub
    refine (union_subset ?_ ?_).trans (hthick_B₀.trans (image_mono ball_subset_closedBall))
    · rw [hβε_range]; rintro _ ⟨t, ht, rfl⟩; rw [mem_thickening_iff]
      rcases lt_or_ge t a₀ with h1 | h1
      · refine ⟨pa, subset_filledHull (Or.inr (left_mem_segment ℝ pa pb)), ?_⟩
        have hdist : dist (γ t) (γ a₀) < ra' / 2 := mem_ball.mp (ha_ε_Ico t ⟨ht.1, h1⟩).1
        rw [show dist (γ t + (m₀ : ℂ)) pa = dist (γ t) (γ a₀) by simp [pa, Complex.dist_eq]]
        linarith [min_le_right ra (δ_ρ / 2)]
      · rcases le_or_gt t b₀ with h2 | h2
        · exact ⟨γ t + (m₀ : ℂ), subset_filledHull (Or.inl ⟨t, ⟨h1, h2⟩, rfl⟩),
            by simpa using hδ_ρp⟩
        · refine ⟨pb, subset_filledHull (Or.inr (right_mem_segment ℝ pa pb)), ?_⟩
          have hdist : dist (γ t) (γ b₀) < rb' / 2 := mem_ball.mp (hb_ε_Ioc t ⟨h2, ht.2⟩).1
          rw [show dist (γ t + (m₀ : ℂ)) pb = dist (γ t) (γ b₀) by simp [pb, Complex.dist_eq]]
          linarith [min_le_right rb (δ_ρ / 2)]
    · have hseg_eq : segment ℝ (⟨x₀ - ε, y₁'⟩ : ℂ) ⟨x₀ - ε, y₂'⟩ = segment ℝ pa' pb' := by
        rcases le_total pa'.im pb'.im with hle | hle
        · rw [show (⟨x₀ - ε, y₁'⟩ : ℂ) = pa' from Complex.ext hpa'_re.symm (min_eq_left hle),
              show (⟨x₀ - ε, y₂'⟩ : ℂ) = pb' from Complex.ext hpb'_re.symm (max_eq_right hle)]
        · rw [segment_symm,
              show (⟨x₀ - ε, y₁'⟩ : ℂ) = pb' from Complex.ext hpb'_re.symm (min_eq_right hle),
              show (⟨x₀ - ε, y₂'⟩ : ℂ) = pa' from Complex.ext hpa'_re.symm (max_eq_left hle)]
      rw [hseg_eq]; rintro z ⟨u, v, hu, hv, huv, rfl⟩; rw [mem_thickening_iff]
      refine ⟨u • pa + v • pb, subset_filledHull (Or.inr ⟨u, v, hu, hv, huv, rfl⟩), ?_⟩
      rw [Complex.dist_eq, show (u • pa' + v • pb') - (u • pa + v • pb) =
        u • (pa' - pa) + v • (pb' - pb) by
          simp only [Complex.real_smul]; apply Complex.ext <;> simp <;> ring]
      calc ‖u • (pa' - pa) + v • (pb' - pb)‖
          ≤ ‖u • (pa' - pa)‖ + ‖v • (pb' - pb)‖ := norm_add_le _ _
        _ = u * dist pa' pa + v * dist pb' pb := by
            simp [Real.norm_of_nonneg hu, Real.norm_of_nonneg hv, Complex.dist_eq]
        _ ≤ u * (δ_ρ / 4) + v * (δ_ρ / 4) := add_le_add
            (mul_le_mul_of_nonneg_left (lt_of_lt_of_le hpa'_dist (min_le_right _ _)).le hu)
            (mul_le_mul_of_nonneg_left (lt_of_lt_of_le hpb'_dist (min_le_right _ _)).le hv)
        _ < δ_ρ := by rw [← add_mul, huv, one_mul]; linarith
  have hshift_loc {p q : ℂ} {r : ℝ}
      (hloc : ball p r ∩ (γ '' Icc a_ε b_ε) = ball p r ∩ segment ℝ p q) :
      ball (p + (m₀ : ℂ)) r ∩ range β_ε =
        ball (p + (m₀ : ℂ)) r ∩ segment ℝ (p + (m₀ : ℂ)) (q + (m₀ : ℂ)) := by
    rw [hβε_range]; let tr : ℂ → ℂ := (· + (m₀ : ℂ))
    have h1 := congrArg (tr '' ·) hloc
    rw [image_inter (add_left_injective _), image_inter (add_left_injective _)] at h1
    have hball : tr '' ball p r = ball (p + (m₀ : ℂ)) r := by
      ext w; simp only [mem_image, mem_ball, tr]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa [Complex.dist_eq] using hz,
        fun hw ↦ ⟨w - (m₀ : ℂ), by simpa [Complex.dist_eq, sub_sub] using hw, sub_add_cancel _ _⟩⟩
    have hseg : tr '' segment ℝ p q = segment ℝ (p + (m₀ : ℂ)) (q + (m₀ : ℂ)) := by
      ext w; simp only [mem_image, segment_eq_image, tr]
      exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by simp [Complex.real_smul]; ring⟩,
        by rintro ⟨t, ht, rfl⟩; exact ⟨(1 - t) • p + t • q, ⟨t, ht, rfl⟩,
          by simp [Complex.real_smul]; ring⟩⟩
    rw [hball, hseg, image_image] at h1; exact h1
  have hloc_pa' := hshift_loc (ha_ε_loc b_ε hb_ε_gt.le)
  have hloc_pb' := hshift_loc (hb_ε_loc a_ε ha_ε_lt.le)
  have hloc_end {p p' q : ℂ} {r : ℝ} (hp : p = p')
      (h : ball p' r ∩ range β_ε = ball p' r ∩ segment ℝ p' q) :
      ball p r ∩ range β_ε = ball p r ∩ segment ℝ p q := by
    let S := range β_ε; change ball p r ∩ S = ball p r ∩ segment ℝ p q; rwa [hp]
  have hbigon_call : ∃ (J : Set ℂ) (_ : IsJordanCurve J)
      (γ_rep : Path (⟨x₀ - ε, y₁'⟩ : ℂ) ⟨x₀ - ε, y₂'⟩) (Φ_J : AmbientIsotopy (filledHull J)),
      filledHull J ⊆ U₀ ∧ (∀ z ∈ filledHull J, x₀ - ε ≤ z.re) ∧ (range β_ε ⊆ filledHull J) ∧
      (∀ s : I, ∀ u : filledHull J, (u : ℂ) ∈ J → Φ_J.toContinuousMap (s, u) = u) ∧
      (∀ t : I, ∀ ht : β_ε t ∈ filledHull J, (Φ_J.finalHomeomorph ⟨β_ε t, ht⟩ : ℂ) = γ_rep t) ∧
      (∀ t : I, x₀ - ε ≤ (γ_rep t).re ∧ (γ_rep t).re < x₀) := by
    have hpa_gt : x₀ - ε < pa.re := by simp [pa]; linarith
    have hpb_gt : x₀ - ε < pb.re := by simp [pb]; linarith
    rcases le_total pa'.im pb'.im with hle | hle
    · obtain ⟨J, hJJ, γ_rep, Φ_J, h1, h2, -, -, h5, -, -, h8, h9, h10⟩ :=
        exists_ambientIsotopy_bigon_push hε_pos hy₁₂' β_ε hβε_inj hβε_right hra_εp hrb_εp
          hpa_gt hpb_gt
          (hloc_end (Complex.ext hpa'_re.symm (min_eq_left hle)) hloc_pa')
          (hloc_end (Complex.ext hpb'_re.symm (max_eq_right hle)) hloc_pb') hU₀_open hBε_sub_U₀
      exact ⟨J, hJJ, γ_rep, Φ_J, h1, h2, h5, h8, h9, h10⟩
    · obtain ⟨J, hJJ, γ_rep, Φ_J, h1, h2, -, -, h5, -, -, h8, h9, h10⟩ :=
        exists_ambientIsotopy_bigon_push hε_pos hy₁₂' β_ε hβε_inj hβε_right hrb_εp hra_εp
          hpb_gt hpa_gt
          (hloc_end (Complex.ext hpb'_re.symm (min_eq_right hle)) hloc_pb')
          (hloc_end (Complex.ext hpa'_re.symm (max_eq_left hle)) hloc_pa') hU₀_open hBε_sub_U₀
      exact ⟨J, hJJ, γ_rep, Φ_J, h1, h2, h5, h8, h9, h10⟩
  obtain ⟨J, hJ, γ_rep, Φ_J, hJ_sub_U₀, hJ_re_ge, hβε_sub_J, hΦJ_fix, hΦJ_act, hγrep_re⟩ :=
    hbigon_call
  have hJ_disj_lat : ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      Disjoint (filledHull J) ((fun z ↦ z + (m : ℂ) + (n : ℂ) * Complex.I) '' filledHull J) :=
    fun m n hmn ↦ (hthick_lat_disj m n hmn).mono (fun z hz ↦ (hJ_sub_U₀ hz).1.1)
      (image_mono fun z hz ↦ (hJ_sub_U₀ hz).1.1)
  obtain ⟨Φ, Ψ, hΨcov, hΨ_on, hΨ_off⟩ :=
    exists_extend_filledHull_to_torus hJ hJ_disj_lat Φ_J hΦJ_fix
  obtain ⟨Ψ', hΨ'shift, hΨ'cov⟩ := exists_torus_lift_ambientIsotopy Φ
  have hΨ_eq : Ψ = Ψ' := AmbientIsotopy.ext fun p ↦
    congrFun (isCoveringMap_torusCover.eq_of_comp_eq Ψ.continuous Ψ'.continuous
      (funext fun q ↦ by rw [Function.comp_apply, Function.comp_apply, hΨcov, hΨ'cov])
      (0, 0) (by rw [Ψ.map_zero_left, Ψ'.map_zero_left])) p
  have hΨshift : ∀ (t : I) (z : ℂ) (m n : ℤ),
      Ψ.toContinuousMap (t, z + (m : ℂ) + (n : ℂ) * Complex.I) =
        Ψ.toContinuousMap (t, z) + (m : ℂ) + (n : ℂ) * Complex.I := by
    rw [hΨ_eq]; intro t z m n; simpa [latticeVec_apply, add_assoc] using hΨ'shift t m n z
  let γ' : ℝ → ℂ := fun t ↦ Ψ.finalHomeomorph (γ t)
  -- Any `γ t - m - n * i ∈ filledHull J` forces `m = -m₀` and `t + n ∈ Icc a_ε b_ε`!
  have hhit_J : ∀ (t : ℝ) (m n : ℤ),
      γ t - (m : ℂ) - (n : ℂ) * Complex.I ∈ filledHull J →
        m = -m₀ ∧ t + (n : ℝ) ∈ Icc a_ε b_ε := by
    intro t m n hJmem
    have hU := hJ_sub_U₀ hJmem
    have hge := hJ_re_ge _ hJmem
    let t' : ℝ := t + (n : ℝ)
    have ht'_eq : γ t - (m : ℂ) - (n : ℂ) * Complex.I = γ t' + ((-m : ℤ) : ℂ) := by
      have := hγ.add_int t n; dsimp only [t']; push_cast; linear_combination -this
    rw [ht'_eq] at hU hge
    have hneg_m : (-m).natAbs ≤ M_int := by
      by_contra hgt; push Not at hgt
      have hfar := hshift_far (-m) hgt t'
      rcases lt_abs.mp hfar with hpos' | hneg' <;> linarith [hU.1.2.1, hU.1.2.2]
    have ht'_T : |t'| ≤ (T_im : ℝ) := by
      by_contra hgt; push Not at hgt
      have hfar := hT_far t' hgt (-m)
      rcases mem_thickening_iff.mp hU.1.1 with ⟨u, hu, hdu⟩
      have huM : |u.im| ≤ M_B := (Complex.abs_im_le_norm u).trans (hM_B u hu)
      have hdim : |(γ t' + ((-m : ℤ) : ℂ)).im - u.im| < 1 := by
        have h1 := Complex.abs_im_le_norm (γ t' + ((-m : ℤ) : ℂ) - u)
        rw [← Complex.dist_eq] at h1; exact h1.trans_lt (hdu.trans_le hδ_lat_le1)
      have htri : |(γ t' + ((-m : ℤ) : ℂ)).im| ≤ |(γ t' + ((-m : ℤ) : ℂ)).im - u.im| + |u.im| := by
        have := abs_add_le ((γ t' + ((-m : ℤ) : ℂ)).im - u.im) u.im; simpa using this
      linarith
    have hnm : -m = m₀ := by
      by_contra hne
      refine hU.2 (Or.inl (mem_iUnion.mpr ⟨-m, mem_iUnion.mpr ⟨Finset.mem_erase.mpr
        ⟨hne, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, ⟨t', abs_le.mp ht'_T, rfl⟩⟩⟩))
      · rcases Int.natAbs_eq (-m) with h | h <;> omega
      · rcases Int.natAbs_eq (-m) with h | h <;> omega
    refine ⟨by omega, ?_⟩
    rw [hnm] at hU hge
    by_contra hnot
    have hgt_out : a_out < t' := lt_of_not_ge fun hle ↦
      hU.2 (Or.inr ⟨t', Or.inl ⟨(abs_le.mp ht'_T).1, hle⟩, rfl⟩)
    have hlt_out : t' < b_out := lt_of_not_ge fun hle ↦
      hU.2 (Or.inr ⟨t', Or.inr ⟨hle, (abs_le.mp ht'_T).2⟩, rfl⟩)
    rcases lt_or_ge t' a_ε with hL | hR
    · linarith [ha_guard_lt t' ⟨hgt_out.le, hL⟩]
    · linarith [hb_guard_lt t' ⟨lt_of_not_ge fun hle ↦ hnot ⟨hR, hle⟩, hlt_out.le⟩]
  have hγ'_on_arc (t : ℝ) (n : ℤ) (htn : t + (n : ℝ) ∈ Icc a_ε b_ε) :
      x₀ - ε ≤ (γ' t + (m₀ : ℂ)).re ∧ (γ' t + (m₀ : ℂ)).re < x₀ := by
    obtain ⟨s, hs⟩ := (range_reparamRealIcc haε_lt_bε flip').symm ▸ htn
    have hβs : β_ε s = γ (t + (n : ℝ)) + (m₀ : ℂ) := by
      change γ (reparamRealIcc a_ε b_ε flip' s) + (m₀ : ℂ) = _; rw [hs]
    have hmem : γ (t + (n : ℝ)) + (m₀ : ℂ) ∈ filledHull J := hβs ▸ hβε_sub_J (mem_range_self s)
    let u : filledHull J := ⟨γ (t + (n : ℝ)) + (m₀ : ℂ), hmem⟩
    have hγt : γ t = (u : ℂ) + ((-m₀ : ℤ) : ℂ) + (n : ℂ) * Complex.I := by
      have := hγ.add_int t n; dsimp only [u]; push_cast; linear_combination -this
    have hEq : γ' t = (Φ_J.finalHomeomorph u : ℂ) + ((-m₀ : ℤ) : ℂ) + (n : ℂ) * Complex.I := by
      dsimp only [γ']
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, hγt, hΨ_on 1 u (-m₀) n]
    have hre : (γ' t + (m₀ : ℂ)).re = (Φ_J.finalHomeomorph u : ℂ).re := by rw [hEq]; simp
    rw [hre, show u = ⟨β_ε s, hβε_sub_J (mem_range_self s)⟩ from Subtype.ext hβs.symm,
      hΦJ_act s (hβε_sub_J (mem_range_self s))]
    exact hγrep_re s
  have hγ'_cross_untouched (t : ℝ) (k : ℤ) (hk : (γ' t).re = (k : ℝ) + x₀) :
      (∀ m n : ℤ, γ t - (m : ℂ) - (n : ℂ) * Complex.I ∉ filledHull J) ∧
        (∀ n : ℤ, t + (n : ℝ) ∉ Icc a_ε b_ε) := by
    have hnot_arc : ∀ n : ℤ, t + (n : ℝ) ∉ Icc a_ε b_ε := fun n htn ↦ by
      have hb := hγ'_on_arc t n htn
      simp only [Complex.add_re, Complex.intCast_re, hk] at hb
      have h2 : ((k + m₀ : ℤ) : ℝ) < 0 := by push_cast; linarith
      have h3 : k + m₀ ≤ -1 := by
        have hlt0 : k + m₀ < 0 := by exact_mod_cast h2
        omega
      have : ((k + m₀ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h3
      push_cast at this; linarith [hε_lt_1]
    exact ⟨fun m n hJmem ↦ hnot_arc n (hhit_J t m n hJmem).2, hnot_arc⟩
  have hγ'_eq_of_cross (t : ℝ) (k : ℤ) (hk : (γ' t).re = (k : ℝ) + x₀) : γ' t = γ t := by
    dsimp only [γ']; rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    exact hΨ_off 1 (γ t) (hγ'_cross_untouched t k hk).1
  have hcross_sub : vertTorusCrossings x₀ γ' ⊆ vertTorusCrossings x₀ γ := by
    rw [vertTorusCrossings_def, vertTorusCrossings_def]
    rintro t ⟨htI, k, hk⟩
    exact ⟨htI, k, by rw [← hγ'_eq_of_cross t k hk]; exact hk⟩
  have ha₀_lost : Int.fract a₀ ∈ vertTorusCrossings x₀ γ ∧
      Int.fract a₀ ∉ vertTorusCrossings x₀ γ' := by
    have hfr_re : (γ (Int.fract a₀)).re = ((-m₀ : ℤ) : ℝ) + x₀ := by
      have h1 := hγ.re_periodic (Int.fract a₀) ⌊a₀⌋
      rw [show Int.fract a₀ + (⌊a₀⌋ : ℝ) = a₀ by linarith [Int.floor_add_fract a₀]] at h1
      rw [← h1]; push_cast; linarith
    rw [vertTorusCrossings_def, vertTorusCrossings_def]
    refine ⟨⟨⟨Int.fract_nonneg a₀, Int.fract_lt_one a₀⟩, -m₀, hfr_re⟩, fun ⟨_, k, hk⟩ ↦ ?_⟩
    exact (hγ'_cross_untouched (Int.fract a₀) k hk).2 ⌊a₀⌋ (by
      rw [show Int.fract a₀ + (⌊a₀⌋ : ℝ) = a₀ by linarith [Int.floor_add_fract a₀]]
      exact ⟨ha_ε_lt.le, (ha₀b₀.trans hb_ε_gt).le⟩)
  -- Check `IsVertTorusCurve x₀ γ'` (local segment preserved near untouched crossings).
  have hγ'_curve : IsVertTorusCurve x₀ γ' :=
    { continuous := Ψ.finalHomeomorph.continuous.comp hγ.continuous
      injective := Ψ.finalHomeomorph.injective.comp hγ.injective
      quasi_periodic := fun t ↦ by
        dsimp only [γ']; rw [hγ.quasi_periodic]
        have := hΨshift 1 (γ t) 0 (-1)
        simpa [sub_eq_add_neg, AmbientIsotopy.finalHomeomorph_apply] using this
      disjoint_shift := fun m hm s t hEq ↦ by
        dsimp only [γ'] at hEq
        have h1 : Ψ.finalHomeomorph (γ s + (m : ℂ)) = Ψ.finalHomeomorph (γ t) := by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] at hEq ⊢
          have := hΨshift 1 (γ s) m 0
          simp only [Int.cast_zero, zero_mul, add_zero] at this
          exact this.trans hEq
        exact hγ.disjoint_shift m hm s t (Ψ.finalHomeomorph.injective h1)
      finite_crossings := hγ.finite_crossings.subset (by
        simpa [vertTorusCrossings_def] using hcross_sub)
      local_segment := fun t ⟨k, hk⟩ ↦ by
        have hEq := hγ'_eq_of_cross t k hk
        have hnotJ := (hγ'_cross_untouched t k hk).1
        obtain ⟨r₀, hr₀p, u, v, hu, hv, hloc⟩ := hγ.local_segment t ⟨k, by rw [← hEq]; exact hk⟩
        have hJ_cpt : IsCompact (filledHull J) := Metric.isCompact_iff_isClosed_bounded.mpr
          ⟨hJ.isClosed.isClosed_filledHull, isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
        obtain ⟨M_J, hM_J⟩ := isBounded_iff_forall_norm_le.mp hJ_cpt.isBounded
        let N_J : ℕ := Nat.ceil (‖γ t‖ + M_J + 3)
        let boxJ : Finset (ℤ × ℤ) :=
          Finset.Icc (-(N_J : ℤ)) N_J ×ˢ Finset.Icc (-(N_J : ℤ)) N_J
        let K_J : Set ℂ :=
          ⋃ p ∈ boxJ, (fun z ↦ z + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) '' filledHull J
        have hKJ_cl : IsClosed K_J := boxJ.finite_toSet.isClosed_biUnion fun _ _ ↦
          (hJ_cpt.image (by fun_prop)).isClosed
        have hnot_KJ : γ t ∉ K_J := by
          simp only [K_J, mem_iUnion, mem_image]
          rintro ⟨p, -, z, hz, hzEq⟩
          exact hnotJ p.1 p.2 (by
            have : γ t - (p.1 : ℂ) - (p.2 : ℂ) * Complex.I = z := by linear_combination -hzEq
            rwa [this])
        obtain ⟨r₁, hr₁p, hr₁⟩ := Metric.isOpen_iff.mp hKJ_cl.isOpen_compl (γ t) hnot_KJ
        let r : ℝ := min r₀ (min r₁ 1)
        have hrp : 0 < r := lt_min hr₀p (lt_min hr₁p zero_lt_one)
        have hfix_ball : ∀ w ∈ ball (γ t) r, Ψ.finalHomeomorph w = w := fun w hw ↦ by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact hΨ_off 1 w fun m n hmem ↦ by
            have hdist1 : ‖w - γ t‖ < 1 :=
              (Complex.dist_eq w (γ t) ▸ mem_ball.mp hw).trans_le
                ((min_le_right _ _).trans (min_le_right _ _))
            have hmn_bd : ‖(m : ℂ) + (n : ℂ) * Complex.I‖ ≤ ‖γ t‖ + M_J + 1 := by
              have h1 : (m : ℂ) + (n : ℂ) * Complex.I =
                  (w - γ t) + γ t - (w - (m : ℂ) - (n : ℂ) * Complex.I) := by ring
              rw [h1]
              have h2 := hM_J _ hmem
              linarith [norm_sub_le ((w - γ t) + γ t) (w - (m : ℂ) - (n : ℂ) * Complex.I),
                norm_add_le (w - γ t) (γ t)]
            have hm_le : |(m : ℝ)| ≤ ‖γ t‖ + M_J + 1 := by
              simpa using (Complex.abs_re_le_norm ((m : ℂ) + (n : ℂ) * Complex.I)).trans hmn_bd
            have hn_le : |(n : ℝ)| ≤ ‖γ t‖ + M_J + 1 := by
              simpa using (Complex.abs_im_le_norm ((m : ℂ) + (n : ℂ) * Complex.I)).trans hmn_bd
            have hNJ : ‖γ t‖ + M_J + 3 ≤ (N_J : ℝ) := Nat.le_ceil _
            have hbox : (m, n) ∈ boxJ := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨
              by exact_mod_cast (show -(N_J : ℝ) ≤ m by linarith [(abs_le.mp hm_le).1]),
              by exact_mod_cast (show (m : ℝ) ≤ N_J by linarith [(abs_le.mp hm_le).2])⟩,
              Finset.mem_Icc.mpr ⟨
              by exact_mod_cast (show -(N_J : ℝ) ≤ n by linarith [(abs_le.mp hn_le).1]),
              by exact_mod_cast (show (n : ℝ) ≤ N_J by linarith [(abs_le.mp hn_le).2])⟩⟩
            exact hr₁ (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw)
              (mem_iUnion.mpr ⟨(m, n), mem_iUnion.mpr ⟨hbox,
                ⟨w - (m : ℂ) - (n : ℂ) * Complex.I, hmem, by ring⟩⟩⟩)
        refine ⟨r, hrp, u, v, by rwa [hEq], by rwa [hEq], ?_⟩
        rw [hEq]; ext w; simp only [mem_inter_iff]; constructor
        · rintro ⟨hwB, s, rfl⟩
          have hws : γ s = Ψ.finalHomeomorph (γ s) := by
            have := hfix_ball _ hwB; exact (Ψ.finalHomeomorph.injective this).symm
          exact ⟨hwB, ((Set.ext_iff.mp hloc (γ' s)).mp
            ⟨ball_subset_ball (min_le_left _ _) hwB, ⟨s, hws⟩⟩).2⟩
        · rintro ⟨hwB, hwS⟩
          obtain ⟨s, hs⟩ := ((Set.ext_iff.mp hloc w).mpr
            ⟨ball_subset_ball (min_le_left _ _) hwB, hwS⟩).2
          exact ⟨hwB, s, by dsimp only [γ']; rw [hs]; exact hfix_ball w hwB⟩ }
  exact ⟨Φ, Ψ, hΨcov, hΨshift, hγ'_curve,
    Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hcross_sub,
      fun hEq ↦ ha₀_lost.2 (hEq ▸ ha₀_lost.1)⟩)
      (by simpa [vertTorusCrossings_def] using hγ.finite_crossings)⟩

/-- Strong-induction vertical bigon elimination on `Circle × Circle`: pushes any
`IsVertTorusCurve x₀ γ` off all vertical lines `ℤ + x₀` into a single open vertical strip
`{z | k₀ + x₀ - 1 < z.re < k₀ + x₀}`. -/
private lemma exists_ambientIsotopy_vertTorus_disjoint_vertical {x₀ : ℝ} {γ : ℝ → ℂ}
    (hγ : IsVertTorusCurve x₀ γ) :
    ∃ (Φ : AmbientIsotopy (Circle × Circle)) (Ψ : AmbientIsotopy ℂ) (k₀ : ℤ),
      (∀ t z, torusCover (Ψ.toContinuousMap (t, z)) = Φ.toContinuousMap (t, torusCover z)) ∧
      (∀ t z (m n : ℤ), Ψ.toContinuousMap (t, z + (m : ℂ) + (n : ℂ) * Complex.I) =
        Ψ.toContinuousMap (t, z) + (m : ℂ) + (n : ℂ) * Complex.I) ∧
      (∀ t : ℝ, (k₀ : ℝ) + x₀ - 1 < (Ψ.finalHomeomorph (γ t)).re ∧
        (Ψ.finalHomeomorph (γ t)).re < (k₀ : ℝ) + x₀) := by
  have hmain : ∀ N : ℕ, ∀ (γ : ℝ → ℂ), IsVertTorusCurve x₀ γ →
      (vertTorusCrossings x₀ γ).ncard ≤ N →
      ∃ (Φ : AmbientIsotopy (Circle × Circle)) (Ψ : AmbientIsotopy ℂ) (k₀ : ℤ),
        (∀ t z, torusCover (Ψ.toContinuousMap (t, z)) = Φ.toContinuousMap (t, torusCover z)) ∧
        (∀ t z (m n : ℤ), Ψ.toContinuousMap (t, z + (m : ℂ) + (n : ℂ) * Complex.I) =
          Ψ.toContinuousMap (t, z) + (m : ℂ) + (n : ℂ) * Complex.I) ∧
        (∀ t : ℝ, (k₀ : ℝ) + x₀ - 1 < (Ψ.finalHomeomorph (γ t)).re ∧
          (Ψ.finalHomeomorph (γ t)).re < (k₀ : ℝ) + x₀) := by
    intro N; induction N with
    | zero =>
      intro γ hγ hN
      have hempty : vertTorusCrossings x₀ γ = ∅ :=
        (Set.ncard_eq_zero (by simpa [vertTorusCrossings_def] using hγ.finite_crossings)).mp
          (Nat.eq_zero_of_le_zero hN)
      have hno_cross : ∀ (t : ℝ) (k : ℤ), (γ t).re ≠ (k : ℝ) + x₀ := fun t k hk ↦ by
        have h1 := hγ.re_periodic (Int.fract t) ⌊t⌋
        rw [show Int.fract t + (⌊t⌋ : ℝ) = t by linarith [Int.floor_add_fract t]] at h1
        rw [vertTorusCrossings_def] at hempty
        exact Set.eq_empty_iff_forall_notMem.mp hempty (Int.fract t)
          ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, k, h1.symm.trans hk⟩
      let k₀ : ℤ := ⌊(γ 0).re - x₀⌋ + 1
      have h0_lo : (k₀ : ℝ) + x₀ - 1 < (γ 0).re := by
        have h1 : (k₀ : ℝ) + x₀ - 1 ≤ (γ 0).re := by
          dsimp only [k₀]; push_cast; linarith [Int.floor_le ((γ 0).re - x₀)]
        exact lt_of_le_of_ne h1 fun hEq ↦ hno_cross 0 (k₀ - 1) (by push_cast; linarith)
      have h0_hi : (γ 0).re < (k₀ : ℝ) + x₀ := by
        dsimp only [k₀]; push_cast; linarith [Int.lt_floor_add_one ((γ 0).re - x₀)]
      refine ⟨AmbientIsotopy.refl _, AmbientIsotopy.refl _, k₀,
        fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun t ↦ ?_⟩
      simp only [AmbientIsotopy.finalHomeomorph_refl, Homeomorph.refl_apply]
      constructor
      · by_contra hle; push Not at hle
        rcases le_total 0 t with ht | ht
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht
            (Complex.continuous_re.comp hγ.continuous).continuousOn ⟨hle, h0_lo.le⟩
          exact hno_cross s (k₀ - 1)
            (by dsimp only [Function.comp_apply] at hs; push_cast; linarith)
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht
            (Complex.continuous_re.comp hγ.continuous).continuousOn ⟨hle, h0_lo.le⟩
          exact hno_cross s (k₀ - 1)
            (by dsimp only [Function.comp_apply] at hs; push_cast; linarith)
      · by_contra hge; push Not at hge
        rcases le_total 0 t with ht | ht
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht
            (Complex.continuous_re.comp hγ.continuous).continuousOn ⟨h0_hi.le, hge⟩
          exact hno_cross s k₀ hs
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht
            (Complex.continuous_re.comp hγ.continuous).continuousOn ⟨h0_hi.le, hge⟩
          exact hno_cross s k₀ hs
    | succ N ih =>
      intro γ hγ hN
      by_cases hne : (vertTorusCrossings x₀ γ).Nonempty
      · obtain ⟨Φ₁, Ψ₁, hcov₁, hsh₁, hγ₁, hlt⟩ := exists_vertTorus_bigon_step hγ hne
        obtain ⟨Φ₂, Ψ₂, k₀, hcov₂, hsh₂, hstrip⟩ := ih _ hγ₁ (by omega)
        refine ⟨Φ₁.trans Φ₂, Ψ₁.trans Ψ₂, k₀, fun t z ↦ ?_, fun t z m n ↦ ?_, fun t ↦ ?_⟩
        · rw [AmbientIsotopy.trans_apply, AmbientIsotopy.trans_apply, hcov₂, hcov₁]
        · rw [AmbientIsotopy.trans_apply, AmbientIsotopy.trans_apply, hsh₁, hsh₂]
        · simpa [AmbientIsotopy.finalHomeomorph_trans] using hstrip t
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ih γ hγ (by rw [hne, Set.ncard_empty]; exact Nat.zero_le _)
  exact hmain _ γ hγ le_rfl

end VertBigonElimination

/-! ### 2. Horizontal Meridian Curve Predicate and Bigon Elimination on `T²` -/

section HorizontalMeridianElimination

/-- A simple `1`-quasi-periodic meridian curve `γ : ℝ → ℂ` (`γ (t + 1) = γ t + 1`) disjoint from
all nonzero vertical integer translates `γ + n * i` (`n ≠ 0`), having finitely many transverse
crossings per period `[0, 1)` against the horizontal lines `ℝ × (ℤ + y₀)`. -/
structure IsTorusMeridianCurve (y₀ : ℝ) (γ : ℝ → ℂ) : Prop where
  continuous : Continuous γ
  injective : Injective γ
  quasi_periodic : ∀ t : ℝ, γ (t + 1) = γ t + 1
  disjoint_shift : ∀ (n : ℤ), n ≠ 0 → ∀ s t : ℝ, γ s + (n : ℂ) * Complex.I ≠ γ t
  finite_crossings : ({t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (γ t).im = (k : ℝ) + y₀}).Finite
  local_segment : ∀ t : ℝ, (∃ k : ℤ, (γ t).im = (k : ℝ) + y₀) →
    ∃ (r : ℝ), 0 < r ∧ ∃ (u v : ℂ), u.im < (γ t).im ∧ (γ t).im < v.im ∧
      ball (γ t) r ∩ range γ = ball (γ t) r ∩ segment ℝ u v

/-- Quarter-turn rotation `z ↦ -i * z` on `ℂ`, sending `z.im ↦ re` and `-z.re ↦ im`. -/
private noncomputable def quarterRotC : ℂ ≃ₜ ℂ where
  toFun z := -Complex.I * z
  invFun w := Complex.I * w
  left_inv z := by ring_nf; simp
  right_inv w := by ring_nf; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma quarterRotC_apply (z : ℂ) : quarterRotC z = -Complex.I * z := rfl

private lemma quarterRotC_symm_apply (w : ℂ) : quarterRotC.symm w = Complex.I * w := rfl

/-- Quarter-turn homeomorphism `(u, v) ↦ (v, u⁻¹)` on `Circle × Circle`,
covered by `quarterRotC`. -/
private noncomputable def quarterRotTorus : (Circle × Circle) ≃ₜ (Circle × Circle) where
  toFun p := (p.2, p.1⁻¹)
  invFun q := (q.2⁻¹, q.1)
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma torusCover_quarterRotC (z : ℂ) :
    torusCover (quarterRotC z) = quarterRotTorus (torusCover z) := by
  rw [torusCover_apply, torusCover_apply, quarterRotC_apply]
  change (Circle.exp (2 * π * (-Complex.I * z).re), Circle.exp (2 * π * (-Complex.I * z).im)) =
    (Circle.exp (2 * π * z.im), (Circle.exp (2 * π * z.re))⁻¹)
  simp [← Circle.exp_neg, mul_neg]

/-- **Torus meridian bigon elimination**: any simple `1`-quasi-periodic meridian curve
`γ : ℝ → ℂ` transverse to `ℝ × (ℤ + y₀)` can be moved by an ambient isotopy `Φ` of
`Circle × Circle` (with `ℤ²`-equivariant lift `Ψ`) strictly inside a horizontal strip
`{z | k₀ + y₀ - 1 < z.im < k₀ + y₀}`, completely disjoint from `ℝ × (ℤ + y₀)`. -/
theorem exists_ambientIsotopy_torus_disjoint_horizontal {y₀ : ℝ} {γ : ℝ → ℂ}
    (hγ : IsTorusMeridianCurve y₀ γ) :
    ∃ (Φ : AmbientIsotopy (Circle × Circle)) (Ψ : AmbientIsotopy ℂ) (k₀ : ℤ),
      (∀ t z, torusCover (Ψ.toContinuousMap (t, z)) = Φ.toContinuousMap (t, torusCover z)) ∧
      (∀ t z (m n : ℤ), Ψ.toContinuousMap (t, z + (m : ℂ) + (n : ℂ) * Complex.I) =
        Ψ.toContinuousMap (t, z) + (m : ℂ) + (n : ℂ) * Complex.I) ∧
      (∀ t : ℝ, (k₀ : ℝ) + y₀ - 1 < (Ψ.finalHomeomorph (γ t)).im ∧
        (Ψ.finalHomeomorph (γ t)).im < (k₀ : ℝ) + y₀) := by
  let γv : ℝ → ℂ := fun t ↦ quarterRotC (γ t)
  have hrot_re (z : ℂ) : (quarterRotC z).re = z.im := by
    rw [quarterRotC_apply]; simp
  have hrot_norm (z : ℂ) : ‖quarterRotC z‖ = ‖z‖ := by
    rw [quarterRotC_apply]; simp
  have hγv : IsVertTorusCurve y₀ γv :=
    { continuous := quarterRotC.continuous.comp hγ.continuous
      injective := quarterRotC.injective.comp hγ.injective
      quasi_periodic := fun t ↦ by
        dsimp only [γv]; rw [quarterRotC_apply, quarterRotC_apply, hγ.quasi_periodic]; ring
      disjoint_shift := fun m hm s t hEq ↦ by
        refine hγ.disjoint_shift m hm s t (quarterRotC.injective ?_)
        rw [quarterRotC_apply, quarterRotC_apply]
        dsimp only [γv] at hEq; rw [quarterRotC_apply, quarterRotC_apply] at hEq
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination hEq - (m : ℂ) * hI2
      finite_crossings := by
        convert hγ.finite_crossings using 2; simp only [γv, hrot_re]
      local_segment := fun t ⟨k, hk⟩ ↦ by
        rw [hrot_re] at hk
        obtain ⟨r, hrp, u, v, hu, hv, hloc⟩ := hγ.local_segment t ⟨k, hk⟩
        refine ⟨r, hrp, quarterRotC u, quarterRotC v,
          by simpa [γv, hrot_re] using hu, by simpa [γv, hrot_re] using hv, ?_⟩
        have h1 := congrArg (quarterRotC '' ·) hloc
        rw [image_inter quarterRotC.injective, image_inter quarterRotC.injective] at h1
        have hball : quarterRotC '' ball (γ t) r = ball (γv t) r := by
          ext w; simp only [mem_image, mem_ball, Complex.dist_eq, γv]
          constructor
          · rintro ⟨z, hz, rfl⟩
            have hsub : quarterRotC z - quarterRotC (γ t) = quarterRotC (z - γ t) := by
              rw [quarterRotC_apply, quarterRotC_apply, quarterRotC_apply]; ring
            rwa [hsub, hrot_norm]
          · intro hw; refine ⟨quarterRotC.symm w, ?_, quarterRotC.apply_symm_apply w⟩
            have hsub : quarterRotC (quarterRotC.symm w - γ t) = w - quarterRotC (γ t) := by
              rw [quarterRotC_apply, quarterRotC_apply, quarterRotC_symm_apply]
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              linear_combination -w * hI2
            rwa [← hrot_norm, hsub]
        have hseg : quarterRotC '' segment ℝ u v = segment ℝ (quarterRotC u) (quarterRotC v) := by
          ext w; simp only [mem_image, segment_eq_image]; constructor
          · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
            exact ⟨c, hc, by simp [quarterRotC_apply, Complex.real_smul]; ring⟩
          · rintro ⟨c, hc, rfl⟩
            exact ⟨(1 - c) • u + c • v, ⟨c, hc, rfl⟩,
              by simp [quarterRotC_apply, Complex.real_smul]; ring⟩
        have hrng : quarterRotC '' range γ = range γv := by
          ext w; simp [mem_image, mem_range, γv]
        rw [hball, hrng, hseg] at h1; exact h1 }
  obtain ⟨Φv, Ψv, k₀, hcov, hshift, hstrip⟩ :=
    exists_ambientIsotopy_vertTorus_disjoint_vertical hγv
  refine ⟨Φv.transport quarterRotTorus.symm, Ψv.transport quarterRotC.symm, k₀,
    fun t z ↦ ?_, fun t z m n ↦ ?_, fun t ↦ ?_⟩
  · have hsymm : ∀ w : ℂ, torusCover (quarterRotC.symm w) = quarterRotTorus.symm (torusCover w) :=
      fun w ↦ by
        apply quarterRotTorus.injective
        rw [← torusCover_quarterRotC, quarterRotC.apply_symm_apply,
          quarterRotTorus.apply_symm_apply]
    simp only [AmbientIsotopy.transport_apply, Homeomorph.symm_symm, hsymm, hcov,
      torusCover_quarterRotC]
  · simp only [AmbientIsotopy.transport_apply, Homeomorph.symm_symm]
    have hrot_lat : quarterRotC (z + (m : ℂ) + (n : ℂ) * Complex.I) =
        quarterRotC z + (n : ℂ) + ((-m : ℤ) : ℂ) * Complex.I := by
      rw [quarterRotC_apply, quarterRotC_apply]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast; linear_combination -(n : ℂ) * hI2
    rw [hrot_lat, hshift, quarterRotC_symm_apply, quarterRotC_symm_apply]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast; linear_combination -(m : ℂ) * hI2
  · have hfin : (Ψv.transport quarterRotC.symm).finalHomeomorph (γ t) =
        quarterRotC.symm (Ψv.finalHomeomorph (γv t)) := by
      simp [AmbientIsotopy.finalHomeomorph_transport, γv]
    rw [hfin]
    have him : (quarterRotC.symm (Ψv.finalHomeomorph (γv t))).im =
        (Ψv.finalHomeomorph (γv t)).re := by
      rw [quarterRotC_symm_apply]; simp
    rw [him]; exact hstrip t

end HorizontalMeridianElimination

end TauCeti
