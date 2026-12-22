module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusStripCover

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Innermost-Bigon Elimination on `CompactAnnulus`

This module proves the innermost-bigon elimination theorem for simple seam arcs on
`TopologicalSpace.CompactAnnulus`:

- `TauCeti.exists_ambientIsotopy_annulus_disjoint_vertical`: given any `IsAnnulusSeamArc x₀ γ`
  with `0 < x₀ < 1`, constructs a boundary-fixing ambient isotopy
  `Φ : AmbientIsotopy CompactAnnulus` whose equivariant strip lift `Ψ` carries `γ` strictly into
  `{z : ℂ | x₀ - 1 < z.re ∧ z.re < x₀}` (eliminating all crossings with the vertical lines
  `ℤ + x₀`).

The proof proceeds by strong induction on the finite crossing count
`(verticalCrossings x₀ γ).ncard`:
1. Choose an innermost right-sided bigon `(m₀, a₀, b₀)` minimizing vertical endpoint separation
   (using horizontal reflection `horizRefl` if all crossings lie strictly to the left of `x₀`).
2. Extend the excursion slightly past `x₀` to `x₀ - ε` via `exists_left_stub_of_crossing`, keeping
   the thickened bigon inside an open neighborhood `U₀` avoiding all other translates and arcs.
3. Push the bigon across `x₀` into `[x₀ - ε, x₀)` via `exists_ambientIsotopy_bigon_push`, extend
   the resulting Jordan-disk isotopy to `CompactAnnulus` via `exists_extend_filledHull_to_annulus`,
   and observe that `verticalCrossings x₀ γ'` strictly loses `{a₀, b₀}` while preserving
   `IsAnnulusSeamArc`.
-/

public section

open Set Function Filter Metric Topology unitInterval TopologicalSpace
open scoped Real

namespace TauCeti

/-! ### 1. Innermost Right-Sided Bigon Existence -/

/-- Innermost right-sided bigon existence: whenever `γ` is an `IsAnnulusSeamArc x₀ γ` with a
crossing at some `k + x₀` (`k ≥ 0`), there exists an excursion `(m₀, a₀, b₀)` of `γ + m₀` inside
`[x₀, x₀ + 1) × (0, 1)` whose Jordan bigon `B₀` avoids all other points of `⋃ m, range (γ + m)`. -/
private lemma exists_innermost_bigon {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    {γ : Path (0 : ℂ) Complex.I} (hγ : IsAnnulusSeamArc x₀ γ)
    (hpos : ∃ t ∈ verticalCrossings x₀ γ, 0 ≤ (γ t).re - x₀) :
    ∃ (m₀ : ℤ) (a₀ b₀ : I),
      a₀ < b₀ ∧ a₀ ∈ Ioo (0 : I) 1 ∧ b₀ ∈ Ioo (0 : I) 1 ∧
      (γ a₀).re + m₀ = x₀ ∧ (γ b₀).re + m₀ = x₀ ∧
      (∀ t ∈ Ioo a₀ b₀, x₀ < (γ t).re + m₀ ∧ (γ t).re + m₀ < x₀ + 1) ∧
      let C₀ : Set ℂ := ((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪
        segment ℝ (γ a₀ + (m₀ : ℂ)) (γ b₀ + (m₀ : ℂ))
      IsJordanCurve C₀ ∧
      (∀ z ∈ filledHull C₀, x₀ ≤ z.re ∧ z.re < x₀ + 1 ∧ 0 < z.im ∧ z.im < 1) ∧
      (∀ (m : ℤ) (t : I), (m ≠ m₀ ∨ t ∉ Icc a₀ b₀) → γ t + (m : ℂ) ∉ filledHull C₀) := by
  classical
  have hγ_cont : Continuous γ := γ.continuous
  let isExc (m : ℤ) (a b : I) : Prop :=
    a < b ∧ (γ a).re + m = x₀ ∧ (γ b).re + m = x₀ ∧
      ∀ t ∈ Ioo a b, x₀ < (γ t).re + m ∧ (γ t).re + m < x₀ + 1
  have hK_fin : Set.Finite {k : ℤ | ∃ t : I, (γ t).re = (k : ℝ) + x₀} := by
    refine (hγ.finite_crossings.image fun t ↦ Int.floor ((γ t).re - x₀ + 1 / 2)).subset ?_
    rintro k ⟨t, ht⟩; refine ⟨t, (mem_verticalCrossings x₀ γ t).mpr ⟨k, ht⟩, ?_⟩
    dsimp only; rw [ht, add_sub_cancel_right]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hK_ne : ({k : ℤ | ∃ t : I, (γ t).re = (k : ℝ) + x₀}).Nonempty := by
    rcases hpos with ⟨t, ht, -⟩; rcases (mem_verticalCrossings x₀ γ t).mp ht with ⟨k, hk⟩
    exact ⟨k, t, hk⟩
  obtain ⟨k_max, hk_max_mem, hk_max⟩ :=
    hK_fin.toFinset.exists_max_image id (hK_fin.toFinset_nonempty.mpr hK_ne)
  obtain ⟨t_max, ht_max⟩ := hK_fin.mem_toFinset.mp hk_max_mem
  have hk_max' : ∀ k : ℤ, (∃ t : I, (γ t).re = (k : ℝ) + x₀) → k ≤ k_max := fun k hk ↦
    hk_max k (hK_fin.mem_toFinset.mpr hk)
  have hk_max_nn : 0 ≤ k_max := by
    rcases hpos with ⟨t₀, ht₀, hnn⟩; rcases (mem_verticalCrossings x₀ γ t₀).mp ht₀ with ⟨k₀, hk₀⟩
    have hk₀_nn : 0 ≤ k₀ := by exact_mod_cast (show (0 : ℝ) ≤ k₀ by linarith)
    exact hk₀_nn.trans (hk_max' k₀ ⟨t₀, hk₀⟩)
  have hnever : ∀ t : I, (γ t).re - k_max < x₀ + 1 := by
    intro t; by_contra hge; push Not at hge
    have h0 : (γ 0).re - k_max < x₀ + 1 := by
      rw [γ.source, Complex.zero_re]; have : (0 : ℝ) ≤ k_max := by exact_mod_cast hk_max_nn
      linarith [hx₀.1]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (0 : I) ≤ t from t.property.1)
      ((Complex.continuous_re.comp hγ_cont).sub continuous_const).continuousOn
      ⟨by change (γ 0).re - k_max ≤ x₀ + 1; exact h0.le,
       by change x₀ + 1 ≤ (γ t).re - k_max; exact hge⟩
    change (γ s).re - k_max = x₀ + 1 at hs
    have hk1 : k_max + 1 ≤ k_max := hk_max' (k_max + 1) ⟨s, by push_cast; linarith⟩
    omega
  have hexists_exc : ∃ m a b, isExc m a b := by
    obtain ⟨r, hr, u, v, -, hv, hloc⟩ :=
      hγ.local_segment t_max ((mem_verticalCrossings x₀ γ t_max).mpr ⟨k_max, ht_max⟩)
    have hvn : 0 < ‖v - γ t_max‖ := norm_pos_iff.mpr fun h ↦
      (sub_pos.mpr hv).ne' (by simpa using congrArg Complex.re h)
    let δ : ℝ := min (r / (2 * ‖v - γ t_max‖)) (1 / 2)
    have hδp : 0 < δ := lt_min (div_pos hr (mul_pos two_pos hvn)) (by norm_num)
    let z : ℂ := (1 - δ) • γ t_max + δ • v
    have hz_seg : z ∈ segment ℝ u v := (convex_segment u v)
      ((Set.ext_iff.mp hloc (γ t_max)).mp ⟨mem_ball_self hr, mem_range_self t_max⟩).2
      (right_mem_segment ℝ u v) (by linarith [min_le_right (r / (2 * ‖v - γ t_max‖)) (1 / 2)])
      hδp.le (by ring)
    have hz_ball : z ∈ ball (γ t_max) r := by
      rw [mem_ball, Complex.dist_eq, show z - γ t_max = δ • (v - γ t_max) by
        simp only [z, Complex.real_smul]; apply Complex.ext <;> simp <;> ring,
        norm_smul, Real.norm_of_nonneg hδp.le]
      have hmul : δ * ‖v - γ t_max‖ ≤ r / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hvn.le).trans (by field_simp [hvn.ne']; rfl)
      linarith
    obtain ⟨t_in, ht_in⟩ := ((Set.ext_iff.mp hloc z).mpr ⟨hz_ball, hz_seg⟩).2
    have hzre : (γ t_max).re < (γ t_in).re := by
      rw [ht_in]; simp only [z, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
    let f_re : I → ℝ := fun t ↦ (γ t).re + (-k_max : ℤ)
    have hf_cont : Continuous f_re := (Complex.continuous_re.comp hγ_cont).add continuous_const
    have hgt : x₀ < f_re t_in := by dsimp only [f_re]; push_cast; linarith
    have hk_nn_r : (0 : ℝ) ≤ k_max := by exact_mod_cast hk_max_nn
    have h0_lt : f_re 0 < x₀ := by
      dsimp only [f_re]; rw [γ.source, Complex.zero_re]; push_cast; linarith [hx₀.1]
    have h1_lt : f_re 1 < x₀ := by
      dsimp only [f_re]; rw [γ.target, Complex.I_re]; push_cast; linarith [hx₀.1]
    obtain ⟨a, haS, hamax⟩ :=
      (isCompact_Icc.inter_right (isClosed_Iic.preimage hf_cont)).exists_isMaxOn
        ⟨0, ⟨le_rfl, t_in.property.1⟩, h0_lt.le⟩ continuous_id.continuousOn
    obtain ⟨b, hbS, hbmin⟩ :=
      (isCompact_Icc.inter_right (isClosed_Iic.preimage hf_cont)).exists_isMinOn
        ⟨1, ⟨t_in.property.2, le_rfl⟩, h1_lt.le⟩ continuous_id.continuousOn
    have ha_le : f_re a ≤ x₀ := haS.2; have hb_le : f_re b ≤ x₀ := hbS.2
    have ha_lt : a < t_in := lt_of_le_of_ne haS.1.2 fun h ↦ by linarith [h ▸ ha_le]
    have hb_gt : t_in < b := lt_of_le_of_ne hbS.1.1 fun h ↦ by linarith [h ▸ hb_le]
    have hgt_ab : ∀ t ∈ Ioo a b, x₀ < f_re t := fun t ht ↦ by
      by_contra hle; push Not at hle
      rcases le_total t t_in with h1 | h2
      · exact not_le_of_gt ht.1 (hamax ⟨⟨t.property.1, h1⟩, hle⟩)
      · exact not_le_of_gt ht.2 (hbmin ⟨⟨h2, t.property.2⟩, hle⟩)
    have ha_eq : f_re a = x₀ := le_antisymm ha_le <| by
      by_contra hlt; push Not at hlt
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ha_lt.le hf_cont.continuousOn
        (show (f_re a + x₀) / 2 ∈ Icc (f_re a) (f_re t_in) from ⟨by linarith, by linarith⟩)
      have h1 : a < s := lt_of_le_of_ne hs.1 fun h ↦ by linarith [h ▸ hfs]
      have h2 : s < t_in := lt_of_le_of_ne hs.2 fun h ↦ by linarith [h ▸ hfs]
      linarith [hgt_ab s ⟨h1, h2.trans hb_gt⟩]
    have hb_eq : f_re b = x₀ := le_antisymm hb_le <| by
      by_contra hlt; push Not at hlt
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hb_gt.le hf_cont.continuousOn
        (show (f_re b + x₀) / 2 ∈ Icc (f_re b) (f_re t_in) from ⟨by linarith, by linarith⟩)
      have h1 : t_in < s := lt_of_le_of_ne hs.1 fun h ↦ by linarith [h ▸ hfs]
      have h2 : s < b := lt_of_le_of_ne hs.2 fun h ↦ by linarith [h ▸ hfs]
      linarith [hgt_ab s ⟨ha_lt.trans h1, h2⟩]
    exact ⟨-k_max, a, b, ha_lt.trans hb_gt, ha_eq, hb_eq, fun t ht ↦
      ⟨hgt_ab t ht, by have := hnever t; push_cast; linarith⟩⟩
  let ExcSet : Set (I × I) := {p | ∃ m : ℤ, isExc m p.1 p.2}
  have hExc_fin : Set.Finite ExcSet := (hγ.finite_crossings.prod hγ.finite_crossings).subset
    fun ⟨a, b⟩ ⟨m, _, ha, hb, _⟩ ↦
      ⟨(mem_verticalCrossings x₀ γ a).mpr ⟨-m, by push_cast; linarith⟩,
       (mem_verticalCrossings x₀ γ b).mpr ⟨-m, by push_cast; linarith⟩⟩
  have hExc_ne : ExcSet.Nonempty := by rcases hexists_exc with ⟨m, a, b, h⟩; exact ⟨(a, b), m, h⟩
  obtain ⟨⟨a₀, b₀⟩, hab₀_mem, hmin_span_fin⟩ :=
    hExc_fin.toFinset.exists_min_image (fun p : I × I ↦ |(γ p.2).im - (γ p.1).im|)
      (hExc_fin.toFinset_nonempty.mpr hExc_ne)
  obtain ⟨m₀, ha₀b₀, ha₀_re, hb₀_re, hab₀_in⟩ := hExc_fin.mem_toFinset.mp hab₀_mem
  have hmin_span : ∀ p ∈ ExcSet, |(γ b₀).im - (γ a₀).im| ≤ |(γ p.2).im - (γ p.1).im| :=
    fun p hp ↦ hmin_span_fin p (hExc_fin.mem_toFinset.mpr hp)
  have ha₀_vc : a₀ ∈ verticalCrossings x₀ γ :=
    (mem_verticalCrossings x₀ γ a₀).mpr ⟨-m₀, by push_cast; linarith⟩
  have hb₀_vc : b₀ ∈ verticalCrossings x₀ γ :=
    (mem_verticalCrossings x₀ γ b₀).mpr ⟨-m₀, by push_cast; linarith⟩
  have ha₀_Ioo : a₀ ∈ Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_ne a₀.property.1 (fun h ↦ (endpoints_notMem_verticalCrossings hx₀).1
        (h.symm ▸ ha₀_vc)),
     lt_of_le_of_ne a₀.property.2 (fun h ↦ (endpoints_notMem_verticalCrossings hx₀).2 (h ▸ ha₀_vc))⟩
  have hb₀_Ioo : b₀ ∈ Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_ne b₀.property.1 (fun h ↦ (endpoints_notMem_verticalCrossings hx₀).1
        (h.symm ▸ hb₀_vc)),
     lt_of_le_of_ne b₀.property.2 (fun h ↦ (endpoints_notMem_verticalCrossings hx₀).2 (h ▸ hb₀_vc))⟩
  let pa : ℂ := γ a₀ + (m₀ : ℂ); let pb : ℂ := γ b₀ + (m₀ : ℂ)
  have hpab : pa ≠ pb := fun h ↦ ha₀b₀.ne (hγ.injective (add_right_cancel h))
  let β₀ : Path pa pb :=
    { toFun := fun s ↦ γ (reparamIcc a₀ b₀ false s) + (m₀ : ℂ)
      continuous_toFun := (hγ_cont.comp (continuous_reparamIcc _ _ _)).add continuous_const
      source' := by rw [reparamIcc_zero_false]
      target' := by rw [reparamIcc_one_false] }
  have hβ₀_inj : Injective β₀ := fun s₁ s₂ h ↦
    injective_reparamIcc ha₀b₀ false (hγ.injective (add_right_cancel h))
  have hβ₀_range : range β₀ = (fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀ := by
    rw [← range_reparamIcc ha₀b₀ false]
    ext z; simp only [mem_range, mem_image, exists_exists_eq_and]; rfl
  let V₀ : Set ℂ := segment ℝ pa pb
  let C₀ : Set ℂ := range β₀ ∪ V₀
  let B₀ : Set ℂ := filledHull C₀
  have hV₀_re : ∀ z ∈ V₀, z.re = x₀ := by
    rintro z ⟨u, v, -, -, huv, rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, pa, pb, Complex.intCast_re]
    calc u * ((γ a₀).re + m₀) + v * ((γ b₀).re + m₀) = (u + v) * x₀ := by rw [ha₀_re, hb₀_re]; ring
      _ = x₀ := by rw [huv, one_mul]
  let y₁ : ℝ := min (γ a₀).im (γ b₀).im; let y₂ : ℝ := max (γ a₀).im (γ b₀).im
  have hy₁₂ : y₁ < y₂ := lt_of_le_of_ne min_le_max fun h ↦ by
    dsimp only [y₁, y₂] at h
    have him : (γ a₀).im = (γ b₀).im := by
      rcases le_total (γ a₀).im (γ b₀).im with hle | hle
      · rwa [min_eq_left hle, max_eq_right hle] at h
      · symm; rwa [min_eq_right hle, max_eq_left hle] at h
    exact hpab (Complex.ext (by simp [pa, pb, ha₀_re, hb₀_re]) (by simp [pa, pb, him]))
  have hV₀_im : ∀ z ∈ V₀, y₁ ≤ z.im ∧ z.im ≤ y₂ := by
    rintro z ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, pa, pb, Complex.intCast_im]
    have h1 : y₁ = u * y₁ + v * y₁ := by rw [← add_mul, huv, one_mul]
    have h2 : y₂ = u * y₂ + v * y₂ := by rw [← add_mul, huv, one_mul]
    exact ⟨by nlinarith [min_le_left (γ a₀).im (γ b₀).im, min_le_right (γ a₀).im (γ b₀).im],
      by nlinarith [le_max_left (γ a₀).im (γ b₀).im, le_max_right (γ a₀).im (γ b₀).im]⟩
  have hV₀_mem_of_re_im (w : ℂ) (hwre : w.re = x₀) (hwim : y₁ ≤ w.im ∧ w.im ≤ y₂) : w ∈ V₀ := by
    have hseg_mk (p q : ℂ) (hp : p = ⟨x₀, y₁⟩) (hq : q = ⟨x₀, y₂⟩) : w ∈ segment ℝ p q := by
      rw [hp, hq, show w = ⟨x₀, w.im⟩ from Complex.ext hwre rfl, segment_eq_image]
      refine ⟨(w.im - y₁) / (y₂ - y₁), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, Complex.ext ?_ ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]; field_simp [(sub_pos.mpr hy₁₂).ne']; ring
    rcases le_total (γ a₀).im (γ b₀).im with hle | hle
    · exact hseg_mk pa pb (Complex.ext (by simpa [pa] using ha₀_re)
        (by simp [pa, y₁, min_eq_left hle]))
        (Complex.ext (by simpa [pb] using hb₀_re) (by simp [pb, y₂, max_eq_right hle]))
    · rw [show V₀ = segment ℝ pb pa from segment_symm ℝ pa pb]
      exact hseg_mk pb pa (Complex.ext (by simpa [pb] using hb₀_re)
        (by simp [pb, y₁, min_eq_right hle]))
        (Complex.ext (by simpa [pa] using ha₀_re) (by simp [pa, y₂, max_eq_left hle]))
  have hstrict_im_of_V₀ {w : ℂ} (hwV : w ∈ V₀) (hne_a : w ≠ pa) (hne_b : w ≠ pb) :
      y₁ < w.im ∧ w.im < y₂ := by
    have hre := hV₀_re w hwV; have him := hV₀_im w hwV
    have hEq (p : ℂ) (hr : p.re = x₀) (hi : w.im = p.im) : w = p :=
      Complex.ext (hre.trans hr.symm) hi
    refine ⟨lt_of_le_of_ne him.1 fun h ↦ ?_, lt_of_le_of_ne him.2 fun h ↦ ?_⟩
    · rcases le_total (γ a₀).im (γ b₀).im with hle | hle
      · exact hne_a (hEq pa (by simpa [pa] using ha₀_re)
          (by simpa [pa, y₁, min_eq_left hle] using h.symm))
      · exact hne_b (hEq pb (by simpa [pb] using hb₀_re)
          (by simpa [pb, y₁, min_eq_right hle] using h.symm))
    · rcases le_total (γ a₀).im (γ b₀).im with hle | hle
      · exact hne_b (hEq pb (by simpa [pb] using hb₀_re)
          (by simpa [pb, y₂, max_eq_right hle] using h))
      · exact hne_a (hEq pa (by simpa [pa] using ha₀_re)
          (by simpa [pa, y₂, max_eq_left hle] using h))
  have hβ₀_right : ∀ s ∈ Ioo (0 : I) 1, x₀ < (β₀ s).re ∧ (β₀ s).re < x₀ + 1 := fun s hs ↦ by
    simpa [β₀] using hab₀_in _ (reparamIcc_mem_Ioo ha₀b₀ false hs)
  have hβ₀V₀_inter : range β₀ ∩ range (complexSegmentPath pa pb) = {pa, pb} := by
    rw [range_segmentPath]; refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨s, rfl⟩, hzV⟩
      rcases eq_or_lt_of_le s.property.1 with hs0 | hs0
      · left; simp [show s = 0 from Subtype.ext hs0.symm, β₀.source]
      · rcases eq_or_lt_of_le s.property.2 with hs1 | hs1
        · right; simp [show s = 1 from Subtype.ext hs1, β₀.target]
        · exfalso; linarith [(hβ₀_right s ⟨hs0, hs1⟩).1, hV₀_re _ hzV]
    · rintro z (rfl | rfl)
      · exact ⟨β₀.source_mem_range, left_mem_segment ℝ pa pb⟩
      · exact ⟨β₀.target_mem_range, right_mem_segment ℝ pa pb⟩
  have hJC₀ : IsJordanCurve C₀ := by
    have hC₀eq : C₀ = range β₀ ∪ range (complexSegmentPath pa pb) := by rw [range_segmentPath]
    exact hC₀eq ▸ (exists_homeomorph_complex_filledHull_of_two_paths β₀ (complexSegmentPath pa pb)
      hβ₀_inj (injective_segmentPath hpab) hβ₀V₀_inter).1
  have hC₀_re : ∀ z ∈ C₀, x₀ ≤ z.re ∧ z.re < x₀ + 1 := by
    rintro z (⟨s, rfl⟩ | hzV)
    · rcases eq_or_lt_of_le s.property.1 with hs0 | hs0
      · simp [show s = 0 from Subtype.ext hs0.symm, β₀.source, pa, ha₀_re]
      · rcases eq_or_lt_of_le s.property.2 with hs1 | hs1
        · simp [show s = 1 from Subtype.ext hs1, β₀.target, pb, hb₀_re]
        · exact ⟨(hβ₀_right s ⟨hs0, hs1⟩).1.le, (hβ₀_right s ⟨hs0, hs1⟩).2⟩
    · exact ⟨(hV₀_re z hzV).ge, by linarith [hV₀_re z hzV]⟩
  have hB₀_re_ge : ∀ z ∈ B₀, x₀ ≤ z.re :=
    filledHull_subset_re_ge hJC₀.isCompact fun z hz ↦ (hC₀_re z hz).1
  have hB₀_bounds : ∀ z ∈ B₀, z.re < x₀ + 1 ∧ 0 < z.im ∧ z.im < 1 := by
    obtain ⟨w_re, hw_re_C, hw_re_max⟩ := hJC₀.isCompact.exists_isMaxOn
      ⟨pa, Or.inr (left_mem_segment ℝ pa pb)⟩ Complex.continuous_re.continuousOn
    obtain ⟨w_lo, hw_lo_C, hw_lo_min⟩ := hJC₀.isCompact.exists_isMinOn
      ⟨pa, Or.inr (left_mem_segment ℝ pa pb)⟩ Complex.continuous_im.continuousOn
    obtain ⟨w_hi, hw_hi_C, hw_hi_max⟩ := hJC₀.isCompact.exists_isMaxOn
      ⟨pa, Or.inr (left_mem_segment ℝ pa pb)⟩ Complex.continuous_im.continuousOn
    have hC_re_lt : ∀ z ∈ C₀, z.re < x₀ + 1 := fun z hz ↦ (hC₀_re z hz).2
    have hC_im_in : ∀ z ∈ C₀, 0 < z.im ∧ z.im < 1 := by
      have ha_im := hγ.interior_im a₀ ha₀_Ioo; have hb_im := hγ.interior_im b₀ hb₀_Ioo
      rintro z (⟨s, rfl⟩ | hzV)
      · have hmem : reparamIcc a₀ b₀ false s ∈ Icc a₀ b₀ :=
          range_reparamIcc ha₀b₀ false ▸ mem_range_self s
        simpa [β₀] using hγ.interior_im _
          ⟨lt_of_lt_of_le ha₀_Ioo.1 hmem.1, lt_of_le_of_lt hmem.2 hb₀_Ioo.2⟩
      · have := hV₀_im z hzV; exact ⟨by linarith [lt_min ha_im.1 hb_im.1],
          by linarith [max_lt ha_im.2 hb_im.2]⟩
    have hrot (α : ℂ) (hα : α ≠ 0) (c : ℝ) (hge : ∀ z ∈ C₀, c ≤ (α * z).re) :
        ∀ z ∈ B₀, c ≤ (α * z).re := by
      let E : ℂ ≃ₜ ℂ :=
        { toFun := fun z ↦ α * z, invFun := fun z ↦ α⁻¹ * z
          left_inv := fun z ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
          right_inv := fun z ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
          continuous_toFun := continuous_const.mul continuous_id
          continuous_invFun := continuous_const.mul continuous_id }
      intro z hz
      have hzE : E z ∈ filledHull (E '' C₀) :=
        homeomorph_image_filledHull_of_jordanCurve E hJC₀ ▸ ⟨z, hz, rfl⟩
      exact filledHull_subset_re_ge (hJC₀.isCompact.image E.continuous)
        (by rintro _ ⟨w, hw, rfl⟩; exact hge w hw) (E z) hzE
    intro z hz
    have h1 := hrot (-1) (by norm_num) (-w_re.re) (fun w hw ↦ by
      simp only [neg_mul, one_mul, Complex.neg_re, neg_le_neg_iff]; exact hw_re_max hw) z hz
    have h2 := hrot (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) w_lo.im (fun w hw ↦ by
      simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]; exact hw_lo_min hw) z hz
    have h3 := hrot Complex.I Complex.I_ne_zero (-w_hi.im) (fun w hw ↦ by
      simp only [Complex.I_mul_re, neg_le_neg_iff]; exact hw_hi_max hw) z hz
    simp only [neg_mul, one_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h1 h2 h3
    exact ⟨lt_of_le_of_lt (by linarith) (hC_re_lt w_re hw_re_C),
      lt_of_lt_of_le (hC_im_in w_lo hw_lo_C).1 (by linarith),
      lt_of_le_of_lt (by linarith) (hC_im_in w_hi hw_hi_C).2⟩
  have hno_V₀ : ∀ (m : ℤ) (t : I), (m ≠ m₀ ∨ t ∉ Icc a₀ b₀) → γ t + (m : ℂ) ∉ V₀ := by
    intro m t hne hzV
    have hre : (γ t).re + m = x₀ := by simpa using hV₀_re _ hzV
    have hnot_β₀ : γ t + (m : ℂ) ∉ range β₀ := by
      rw [hβ₀_range]; rintro ⟨s, hs, hEq⟩
      rcases hne with hm | ht
      · exact hγ.disjoint_shift (m - m₀) (sub_ne_zero.mpr hm) t s
          (by push_cast; linear_combination -hEq)
      · by_cases hm : m = m₀
        · subst hm; exact ht (hγ.injective (add_right_cancel hEq) ▸ hs)
        · exact hγ.disjoint_shift (m - m₀) (sub_ne_zero.mpr hm) t s
            (by push_cast; linear_combination -hEq)
    have hzim := hstrict_im_of_V₀ hzV (fun h ↦ hnot_β₀ (h.symm ▸ β₀.source_mem_range))
      (fun h ↦ hnot_β₀ (h.symm ▸ β₀.target_mem_range))
    have hz_y1 : y₁ < (γ t).im := by simpa using hzim.1
    have hz_y2 : (γ t).im < y₂ := by simpa using hzim.2
    let q : ℂ := γ t + (m : ℂ)
    obtain ⟨rβ, hrβp, hrβ⟩ := Metric.isOpen_iff.mp
      (isCompact_range β₀.continuous).isClosed.isOpen_compl q hnot_β₀
    obtain ⟨rseg, hrsegp, u, v, -, hv, hloc⟩ :=
      hγ.local_segment t ((mem_verticalCrossings x₀ γ t).mpr ⟨-m, by push_cast; linarith⟩)
    let rq : ℝ := min (min rβ rseg) (min ((γ t).im - y₁) (y₂ - (γ t).im))
    have hrqp : 0 < rq :=
      lt_min (lt_min hrβp hrsegp) (lt_min (sub_pos.mpr hz_y1) (sub_pos.mpr hz_y2))
    have hline_C₀ : ∀ w ∈ ball q rq, w ∈ C₀ ↔ (Complex.I * (w - q)).im = 0 := fun w hw ↦ by
      have hwnβ : w ∉ range β₀ :=
        hrβ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)
      rw [show (Complex.I * (w - q)).im = 0 ↔ w.re = x₀ by
        simp [Complex.mul_im, q, hre, sub_eq_zero]]
      refine ⟨fun h ↦ h.elim (fun hβ ↦ absurd hβ hwnβ) (hV₀_re w), fun hwre ↦ Or.inr ?_⟩
      have hdw : ‖w - q‖ < rq := by simpa [Complex.dist_eq] using mem_ball.mp hw
      have habs := abs_lt.mp ((Complex.abs_im_le_norm (w - q)).trans_lt hdw)
      simp only [Complex.sub_im, q, Complex.add_im, Complex.intCast_im, add_zero] at habs
      have h1 : rq ≤ (γ t).im - y₁ := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : rq ≤ y₂ - (γ t).im := (min_le_right _ _).trans (min_le_right _ _)
      exact hV₀_mem_of_re_im w hwre ⟨by linarith, by linarith⟩
    have hvn : 0 < ‖v - γ t‖ := norm_pos_iff.mpr fun h ↦
      (sub_pos.mpr hv).ne' (by simpa using congrArg Complex.re h)
    let δ : ℝ := min (rq / (2 * ‖v - γ t‖)) (1 / 2)
    have hδp : 0 < δ := lt_min (div_pos hrqp (mul_pos two_pos hvn)) (by norm_num)
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    let z_in : ℂ := (1 - δ) • γ t + δ • v
    have hzin_dist : dist z_in (γ t) < rq := by
      rw [Complex.dist_eq, show z_in - γ t = δ • (v - γ t) by
        simp only [z_in, Complex.real_smul]; apply Complex.ext <;> simp <;> ring,
        norm_smul, Real.norm_of_nonneg hδp.le]
      have hle1 : δ ≤ rq / (2 * ‖v - γ t‖) := min_le_left _ _
      have hmul : δ * ‖v - γ t‖ ≤ rq / 2 :=
        (mul_le_mul_of_nonneg_right hle1 hvn.le).trans (by field_simp [hvn.ne']; rfl)
      linarith
    have hzin_ball : z_in ∈ ball (γ t) rseg :=
      lt_of_lt_of_le hzin_dist ((min_le_left _ _).trans (min_le_right _ _))
    have hzin_seg : z_in ∈ segment ℝ u v := by
      have hmt : γ t ∈ segment ℝ u v :=
        ((Set.ext_iff.mp hloc (γ t)).mp ⟨mem_ball_self hrsegp, mem_range_self t⟩).2
      exact (convex_segment u v) hmt (right_mem_segment ℝ u v) (by linarith) hδp.le (by ring)
    obtain ⟨t_in, ht_in_eq⟩ := ((Set.ext_iff.mp hloc z_in).mpr ⟨hzin_ball, hzin_seg⟩).2
    let q_in : ℂ := γ t_in + (m : ℂ)
    have hqin_ball : q_in ∈ ball q rq := by
      rw [mem_ball, Complex.dist_eq, show q_in - q = z_in - γ t by simp [q_in, q, ht_in_eq]]
      simpa [Complex.dist_eq] using hzin_dist
    have hqin_re : x₀ < q_in.re := by
      simp only [q_in, ht_in_eq, z_in, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.intCast_re]
      nlinarith [hre]
    have hqin_in : q_in ∈ B₀ \ C₀ := by
      let b_out : ℂ := ⟨x₀ - rq / 2, q.im⟩
      have hb_ball : b_out ∈ ball q rq := by
        rw [mem_ball, Complex.dist_eq, show b_out - q = ⟨-(rq / 2), 0⟩ from
          Complex.ext (by simp [b_out, q, hre]) (by simp [b_out]), Complex.norm_def,
          Complex.normSq_apply]
        simp [Real.sqrt_mul_self_eq_abs, abs_of_pos (half_pos hrqp)]; linarith
      have ha_im : 0 < (Complex.I * (q_in - q)).im := by simp [Complex.mul_im, q, hre]; linarith
      have hb_im : (Complex.I * (b_out - q)).im < 0 := by
        simp [Complex.mul_im, b_out, q, hre]; linarith
      have hb_not : b_out ∉ B₀ := fun h ↦ by
        have hbre : b_out.re = x₀ - rq / 2 := rfl; linarith [hB₀_re_ge b_out h]
      exact ⟨(hJC₀.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline_C₀ hqin_ball
        hb_ball ha_im hb_im).mpr hb_not, fun hC ↦ ha_im.ne' ((hline_C₀ _ hqin_ball).mp hC)⟩
    let g : I → ℂ := fun s ↦ γ s + (m : ℂ)
    have hg_cont : Continuous g := hγ_cont.add continuous_const
    have hg0_out : g 0 ∉ B₀ := fun h ↦ by
      have h0 : (g 0).im = 0 := by simp [g, γ.source]
      linarith [(hB₀_bounds _ h).2.1]
    have hg1_out : g 1 ∉ B₀ := fun h ↦ by
      have h1 : (g 1).im = 1 := by simp [g, γ.target]
      linarith [(hB₀_bounds _ h).2.2]
    have hhit_Icc {u v e : I} (he : e ∈ Icc u v) (ht : t_in ∈ Icc u v) (hout : g e ∉ B₀) :
        (Icc u v ∩ g ⁻¹' C₀).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hsub : g '' Icc u v ⊆ C₀ᶜ := by
        rintro _ ⟨s, hs, rfl⟩ hC; exact Set.eq_empty_iff_forall_notMem.mp hemp s ⟨hs, hC⟩
      exact hout ((mem_filledHull_iff_of_mem_connectedComponentIn <|
        (isPreconnected_Icc.image g hg_cont.continuousOn).subset_connectedComponentIn
          ⟨t_in, ht, rfl⟩ hsub ⟨e, he, rfl⟩).mpr hqin_in.1)
    obtain ⟨a₁, ha₁S, ha₁_max⟩ := (isCompact_Icc.inter_right
      (hJC₀.isClosed.preimage hg_cont)).exists_isMaxOn
        (hhit_Icc ⟨le_rfl, t_in.property.1⟩ ⟨t_in.property.1, le_rfl⟩ hg0_out)
            continuous_id.continuousOn
    obtain ⟨b₁, hb₁S, hb₁_min⟩ := (isCompact_Icc.inter_right
      (hJC₀.isClosed.preimage hg_cont)).exists_isMinOn
        (hhit_Icc ⟨t_in.property.2, le_rfl⟩ ⟨le_rfl, t_in.property.2⟩ hg1_out)
            continuous_id.continuousOn
    have ha₁C : g a₁ ∈ C₀ := ha₁S.2; have hb₁C : g b₁ ∈ C₀ := hb₁S.2
    have ha₁_lt : a₁ < t_in :=
      lt_of_le_of_ne ha₁S.1.2 fun h ↦ hqin_in.2 (show g t_in ∈ C₀ from h ▸ ha₁C)
    have hb₁_gt : t_in < b₁ :=
      lt_of_le_of_ne hb₁S.1.1 fun h ↦ hqin_in.2 (show g t_in ∈ C₀ from h.symm ▸ hb₁C)
    have hIoo_in : ∀ s ∈ Ioo a₁ b₁, g s ∈ B₀ \ C₀ := fun s hs ↦ by
      have hdisj : g '' Ioo a₁ b₁ ⊆ C₀ᶜ := by
        rintro _ ⟨w, hw, rfl⟩ hC
        rcases le_total w t_in with h1 | h2
        · exact not_le_of_gt hw.1 (ha₁_max ⟨⟨w.property.1, h1⟩, hC⟩)
        · exact not_le_of_gt hw.2 (hb₁_min ⟨⟨h2, w.property.2⟩, hC⟩)
      have hcc := (isPreconnected_Ioo.image g hg_cont.continuousOn).subset_connectedComponentIn
        ⟨t_in, ⟨ha₁_lt, hb₁_gt⟩, rfl⟩ hdisj ⟨s, hs, rfl⟩
      exact ⟨(mem_filledHull_iff_of_mem_connectedComponentIn hcc).mpr hqin_in.1, hdisj ⟨s, hs, rfl⟩⟩
    have hnot_β_end (s : I) (hs : s = a₁ ∨ s = b₁) : g s ∉ range β₀ := by
      rw [hβ₀_range]; rintro ⟨w, hw, hEq⟩
      by_cases hm : m = m₀
      · subst hm; have hsw : w = s := hγ.injective (add_right_cancel hEq)
        have hs_in : s ∈ Icc a₀ b₀ := hsw ▸ hw
        have ht_in_out : t_in ∉ Icc a₀ b₀ := fun h ↦ hqin_in.2 (Or.inl (hβ₀_range ▸ ⟨t_in, h, rfl⟩))
        rcases hs with rfl | rfl
        · have hb_lt : b₀ < t_in := lt_of_not_ge fun hle ↦ ht_in_out ⟨hs_in.1.trans ha₁_lt.le, hle⟩
          rcases eq_or_lt_of_le hs_in.2 with hEq_b | hlt_b
          · obtain ⟨rb₀, hrb₀p, ub, vb, hub, hvb, hlocb₀⟩ := hγ.local_segment b₀ hb₀_vc
            obtain ⟨εb, hεbp, hstubb⟩ := exists_left_stub_of_crossing hγ.injective ha₀b₀
              (by linarith) rfl (fun x hx ↦ by linarith [(hab₀_in x hx).1]) hrb₀p hub hvb hlocb₀
            obtain ⟨b_out, _, -, -, -, -, hspec⟩ :=
              hstubb (εb / 2) ⟨half_pos hεbp, half_lt_self hεbp⟩
            obtain ⟨hb_out_gt, hb_out_Ioc, -⟩ := hspec rfl
            let s' : I := min b_out t_in
            have hs'_gt : b₀ < s' := lt_min hb_out_gt (hEq_b ▸ ha₁_lt)
            have hlt_re := (hb_out_Ioc s' ⟨hs'_gt, min_le_left _ _⟩).2.2
            have hge_re := hB₀_re_ge (g s')
              (hIoo_in s' ⟨hEq_b.symm ▸ hs'_gt, (min_le_right b_out t_in).trans_lt hb₁_gt⟩).1
            simp only [g, Complex.add_re, Complex.intCast_re] at hge_re; linarith
          · exact (hIoo_in b₀ ⟨hlt_b, hb_lt.trans hb₁_gt⟩).2
              (Or.inl (hβ₀_range ▸ ⟨b₀, ⟨ha₀b₀.le, le_rfl⟩, rfl⟩))
        · have ha_gt : t_in < a₀ := lt_of_not_ge fun hle ↦ ht_in_out ⟨hle, hb₁_gt.le.trans hs_in.2⟩
          rcases eq_or_lt_of_le hs_in.1 with hEq_a | hlt_a
          · obtain ⟨ra₀, hra₀p, ua, va, hua, hva, hloca₀⟩ := hγ.local_segment a₀ ha₀_vc
            obtain ⟨εa, hεap, hstuba⟩ := exists_left_stub_of_crossing hγ.injective ha₀b₀
              rfl (by linarith) (fun x hx ↦ by linarith [(hab₀_in x hx).1]) hra₀p hua hva hloca₀
            obtain ⟨a_out, _, -, -, -, hspec, -⟩ :=
              hstuba (εa / 2) ⟨half_pos hεap, half_lt_self hεap⟩
            obtain ⟨ha_out_lt, ha_out_Ico, -⟩ := hspec rfl
            let s' : I := max a_out t_in
            have hs'_lt : s' < a₀ := max_lt ha_out_lt (hEq_a ▸ hb₁_gt)
            have hlt_re := (ha_out_Ico s' ⟨le_max_left _ _, hs'_lt⟩).2.2
            have hge_re := hB₀_re_ge (g s')
              (hIoo_in s' ⟨ha₁_lt.trans_le (le_max_right a_out t_in), hEq_a ▸ hs'_lt⟩).1
            simp only [g, Complex.add_re, Complex.intCast_re] at hge_re; linarith
          · exact (hIoo_in a₀ ⟨ha₁_lt.trans ha_gt, hlt_a⟩).2
              (Or.inl (hβ₀_range ▸ ⟨a₀, ⟨le_rfl, ha₀b₀.le⟩, rfl⟩))
      · exact hγ.disjoint_shift (m - m₀) (sub_ne_zero.mpr hm) s w
          (by push_cast; linear_combination -hEq)
    have ha₁_V : g a₁ ∈ V₀ := ha₁C.resolve_left (hnot_β_end a₁ (Or.inl rfl))
    have hb₁_V : g b₁ ∈ V₀ := hb₁C.resolve_left (hnot_β_end b₁ (Or.inr rfl))
    have hga₁_re : (γ a₁).re + m = x₀ := by simpa [g] using hV₀_re _ ha₁_V
    have hgb₁_re : (γ b₁).re + m = x₀ := by simpa [g] using hV₀_re _ hb₁_V
    have hexc₁ : isExc m a₁ b₁ := ⟨ha₁_lt.trans hb₁_gt, hga₁_re, hgb₁_re, fun s hs ↦ by
      have hgs := hIoo_in s hs; have hge := hB₀_re_ge _ hgs.1
      have hne_re : (g s).re ≠ x₀ := fun hxeq ↦ by
        obtain ⟨rs, hrsp, hrs⟩ := Metric.isOpen_iff.mp hJC₀.isClosed.isOpen_filledHull_sdiff
          (g s) hgs
        have hleft : (⟨x₀ - rs / 2, (g s).im⟩ : ℂ) ∈ B₀ := (hrs (by
          rw [mem_ball, Complex.dist_eq, show (⟨x₀ - rs / 2, (g s).im⟩ : ℂ) - g s = ⟨-(rs / 2), 0⟩
            from Complex.ext (by simp [hxeq]) (by simp), Complex.norm_def, Complex.normSq_apply]
          simp [Real.sqrt_mul_self_eq_abs, abs_of_pos (half_pos hrsp)]; linarith)).1
        have hre_l : (⟨x₀ - rs / 2, (g s).im⟩ : ℂ).re = x₀ - rs / 2 := rfl
        linarith [hB₀_re_ge _ hleft]
      exact ⟨by simpa [g] using lt_of_le_of_ne hge hne_re.symm,
        by simpa [g] using (hB₀_bounds _ hgs.1).1⟩⟩
    have hspan_le := hmin_span (a₁, b₁) ⟨m, hexc₁⟩
    have ha₁_im : y₁ < (γ a₁).im ∧ (γ a₁).im < y₂ := by
      simpa [g] using hstrict_im_of_V₀ ha₁_V
        (fun h ↦ hnot_β_end a₁ (Or.inl rfl) (h.symm ▸ β₀.source_mem_range))
        (fun h ↦ hnot_β_end a₁ (Or.inl rfl) (h.symm ▸ β₀.target_mem_range))
    have hb₁_im : y₁ < (γ b₁).im ∧ (γ b₁).im < y₂ := by
      simpa [g] using hstrict_im_of_V₀ hb₁_V
        (fun h ↦ hnot_β_end b₁ (Or.inr rfl) (h.symm ▸ β₀.source_mem_range))
        (fun h ↦ hnot_β_end b₁ (Or.inr rfl) (h.symm ▸ β₀.target_mem_range))
    have hspan_orig : |(γ b₀).im - (γ a₀).im| = y₂ - y₁ := by
      dsimp only [y₁, y₂]; rcases le_total (γ a₀).im (γ b₀).im with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (by linarith)]
      · rw [min_eq_right hle, max_eq_left hle, abs_of_nonpos (by linarith)]; ring
    have hspan_lt : |(γ b₁).im - (γ a₁).im| < y₂ - y₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hB₀_disj : ∀ (m : ℤ) (t : I), (m ≠ m₀ ∨ t ∉ Icc a₀ b₀) → γ t + (m : ℂ) ∉ B₀ := by
    intro m t hne hB; let g : I → ℂ := fun s ↦ γ s + (m : ℂ)
    have hg0_out : g 0 ∉ B₀ := fun h ↦ by
      linarith [(hB₀_bounds _ h).2.1, show (g 0).im = 0 by simp [g, γ.source]]
    have hg1_out : g 1 ∉ B₀ := fun h ↦ by
      linarith [(hB₀_bounds _ h).2.2, show (g 1).im = 1 by simp [g, γ.target]]
    have havoid_pt (s : I) (hsn : m ≠ m₀ ∨ s ∉ Icc a₀ b₀) : g s ∉ C₀ := by
      rintro (hβ | hV)
      · rw [hβ₀_range] at hβ; rcases hβ with ⟨w, hw, hEq⟩
        by_cases hm : m = m₀
        · subst hm
          exact (hsn.resolve_left (not_not.mpr rfl)) (hγ.injective (add_right_cancel hEq) ▸ hw)
        · exact hγ.disjoint_shift (m - m₀) (sub_ne_zero.mpr hm) s w
            (by push_cast; linear_combination -hEq)
      · exact hno_V₀ m s hsn hV
    have hconn {u v e : I} (he : e ∈ Icc u v) (ht : t ∈ Icc u v) (hout : g e ∉ B₀)
        (hav : ∀ s ∈ Icc u v, g s ∉ C₀) : False := by
      have hsub : g '' Icc u v ⊆ C₀ᶜ := by rintro _ ⟨s, hs, rfl⟩; exact hav s hs
      have hcc := (isPreconnected_Icc.image g (hγ_cont.add continuous_const).continuousOn)
        |>.subset_connectedComponentIn ⟨t, ht, rfl⟩ hsub ⟨e, he, rfl⟩
      exact hout ((mem_filledHull_iff_of_mem_connectedComponentIn hcc).mpr hB)
    rcases hne with hm | ht
    · exact hconn ⟨le_rfl, t.property.1⟩ ⟨t.property.1, le_rfl⟩ hg0_out fun s _ ↦ havoid_pt s
        (Or.inl hm)
    · rcases (by by_contra h; push Not at h; exact ht ⟨h.1, h.2⟩ : t < a₀ ∨ b₀ < t) with hlt | hgt
      · exact hconn ⟨le_rfl, t.property.1⟩ ⟨t.property.1, le_rfl⟩ hg0_out fun s hs ↦
          havoid_pt s (Or.inr fun h ↦ not_le_of_gt (lt_of_le_of_lt hs.2 hlt) h.1)
      · exact hconn ⟨t.property.2, le_rfl⟩ ⟨le_rfl, t.property.2⟩ hg1_out fun s hs ↦
          havoid_pt s (Or.inr fun h ↦ not_le_of_gt (lt_of_lt_of_le hgt hs.1) h.2)
  have hC₀_eq : C₀ = ((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪ segment ℝ pa pb := by
    dsimp only [C₀, V₀]; rw [hβ₀_range]
  have hB₀_eq : B₀ = filledHull (((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪ segment ℝ pa pb) :=
    congrArg filledHull hC₀_eq
  rw [hC₀_eq] at hJC₀; rw [hB₀_eq] at hB₀_re_ge hB₀_bounds hB₀_disj
  exact ⟨m₀, a₀, b₀, ha₀b₀, ha₀_Ioo, hb₀_Ioo, ha₀_re, hb₀_re, hab₀_in, hJC₀,
    fun z hz ↦ ⟨hB₀_re_ge z hz, hB₀_bounds z hz⟩, hB₀_disj⟩

/-! ### 2. Single Bigon-Push Reduction Step -/

/-- Build the thickened bigon parameters `(m₀, a₀, b₀, a_ε, b_ε, ε, ra_ε, rb_ε, U₀, H₀, ρ, δ_ρ)`
extending the innermost bigon `(m₀, a₀, b₀)` slightly past `x₀` to `x₀ - ε` inside an open
neighborhood `U₀` disjoint from all other translates and outer subarcs of `γ`. -/
private lemma exists_bigon_thickening {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    {γ : Path (0 : ℂ) Complex.I} (hγ : IsAnnulusSeamArc x₀ γ)
    (hpos : ∃ t ∈ verticalCrossings x₀ γ, 0 ≤ (γ t).re - x₀) :
    ∃ (m₀ : ℤ) (a₀ b₀ a_ε b_ε : I) (ε ra_ε rb_ε gap δ_ρ ρ : ℝ)
      (U₀ : Set ℂ) (H₀ : ℂ ≃ₜ ℂ),
      a_ε < a₀ ∧ a₀ < b₀ ∧ b₀ < b_ε ∧ 0 < ε ∧ ε < 1 ∧ 0 < ra_ε ∧ 0 < rb_ε ∧
      0 < gap ∧ ε < gap / 2 ∧ 0 < δ_ρ ∧ 1 < ρ ∧
      (γ a₀).re + m₀ = x₀ ∧ (γ b₀).re + m₀ = x₀ ∧
      (γ a_ε).re = (γ a₀).re - ε ∧ (γ b_ε).re = (γ b₀).re - ε ∧
      dist (γ a_ε) (γ a₀) < min (dist (γ a₀ + (m₀ : ℂ)) (γ b₀ + (m₀ : ℂ)) / 4) (δ_ρ / 4) ∧
      dist (γ b_ε) (γ b₀) < min (dist (γ a₀ + (m₀ : ℂ)) (γ b₀ + (m₀ : ℂ)) / 4) (δ_ρ / 4) ∧
      (∀ t ∈ Ioo a_ε b_ε, x₀ - ε < (γ t + (m₀ : ℂ)).re) ∧
      (∀ t ∈ Icc a_ε b_ε, ∃ w ∈ filledHull (((fun s ↦ γ s + (m₀ : ℂ)) '' Icc a₀ b₀) ∪
        segment ℝ (γ a₀ + (m₀ : ℂ)) (γ b₀ + (m₀ : ℂ))), dist (γ t + (m₀ : ℂ)) w < δ_ρ) ∧
      (ball (γ a_ε) ra_ε ∩ (γ '' Icc a_ε b_ε) = ball (γ a_ε) ra_ε ∩ segment ℝ (γ a_ε) (γ a₀)) ∧
      (ball (γ b_ε) rb_ε ∩ (γ '' Icc a_ε b_ε) = ball (γ b_ε) rb_ε ∩ segment ℝ (γ b_ε) (γ b₀)) ∧
      IsOpen U₀ ∧ H₀ '' closedBall (0 : ℂ) ρ ⊆ U₀ ∧
      thickening δ_ρ (filledHull (((fun s ↦ γ s + (m₀ : ℂ)) '' Icc a₀ b₀) ∪
        segment ℝ (γ a₀ + (m₀ : ℂ)) (γ b₀ + (m₀ : ℂ)))) ⊆ H₀ '' ball (0 : ℂ) ρ ∧
      (∀ z ∈ U₀, (x₀ - 1 < z.re ∧ z.re < x₀ + 1 - gap / 2) ∧ (0 < z.im ∧ z.im < 1)) ∧
      (∀ t ∉ Icc a_ε b_ε, ∀ n : ℤ, γ t - (n : ℂ) ∈ U₀ → (γ t - (n : ℂ)).re < x₀ - ε) := by
  classical
  obtain ⟨m₀, a₀, b₀, ha₀b₀, -, -, ha₀_re, hb₀_re, hab₀_in, hJC₀, hB₀_bd, hB₀_disj⟩ :=
    exists_innermost_bigon hx₀ hγ hpos
  let pa : ℂ := γ a₀ + (m₀ : ℂ); let pb : ℂ := γ b₀ + (m₀ : ℂ)
  let C₀ : Set ℂ := ((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪ segment ℝ pa pb
  let B₀ : Set ℂ := filledHull C₀
  have hB₀_cpt : IsCompact B₀ := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hJC₀.isClosed.isClosed_filledHull, isBounded_filledHull.mpr hJC₀.isCompact.isBounded⟩
  obtain ⟨zmax, hzmax_B, hzmax_max⟩ := hB₀_cpt.exists_isMaxOn
    ⟨pa, subset_filledHull (Or.inr (left_mem_segment ℝ pa pb))⟩ Complex.continuous_re.continuousOn
  let gap : ℝ := (x₀ + 1) - zmax.re
  have hgap : 0 < gap := sub_pos.mpr (hB₀_bd zmax hzmax_B).2.1
  have hpab : pa ≠ pb := fun h ↦ ha₀b₀.ne (hγ.injective (add_right_cancel h))
  obtain ⟨ra₀, hra₀p, ua, va, hua, hva, hloca₀⟩ :=
    hγ.local_segment a₀ ((mem_verticalCrossings x₀ γ a₀).mpr ⟨-m₀, by push_cast; linarith⟩)
  obtain ⟨rb₀, hrb₀p, ub, vb, hub, hvb, hlocb₀⟩ :=
    hγ.local_segment b₀ ((mem_verticalCrossings x₀ γ b₀).mpr ⟨-m₀, by push_cast; linarith⟩)
  have hloc_shrink {p u v : ℂ} {r r' : ℝ} (hrr : r' ≤ r)
      (hloc : ball p r ∩ range γ = ball p r ∩ segment ℝ u v) :
      ball p r' ∩ range γ = ball p r' ∩ segment ℝ u v := by
    ext w; have h1 := Set.ext_iff.mp hloc w; simp only [mem_inter_iff] at h1 ⊢
    exact ⟨fun ⟨hB, hR⟩ ↦ ⟨hB, (h1.mp ⟨ball_subset_ball hrr hB, hR⟩).2⟩,
      fun ⟨hB, hS⟩ ↦ ⟨hB, (h1.mpr ⟨ball_subset_ball hrr hB, hS⟩).2⟩⟩
  have hseg_re_inj {p u v : ℂ} {r : ℝ} (huv : u.re < v.re)
      (hloc : ball p r ∩ range γ = ball p r ∩ segment ℝ u v)
      {s₁ s₂ : I} (h1 : γ s₁ ∈ ball p r) (h2 : γ s₂ ∈ ball p r)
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
  obtain ⟨εa, hεap, hstuba⟩ := exists_left_stub_of_crossing hγ.injective ha₀b₀ rfl (by linarith)
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hrap hua hva hloca
  obtain ⟨εb, hεbp, hstubb⟩ := exists_left_stub_of_crossing hγ.injective ha₀b₀ (by linarith) rfl
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hrbp hub hvb hlocb
  let ε₀ : ℝ := min (min εa εb) (min 1 (gap / 4)) / 2
  have hε₀p : 0 < ε₀ := half_pos (lt_min (lt_min hεap hεbp) (lt_min zero_lt_one (by linarith)))
  have hε₀_lt_min : ε₀ < min εa εb := lt_of_lt_of_le
    (half_lt_self (lt_min (lt_min hεap hεbp) (lt_min zero_lt_one (by linarith)))) (min_le_left _ _)
  obtain ⟨a_out, _, -, ha_out_re, -, ha_out_spec, -⟩ :=
    hstuba ε₀ ⟨hε₀p, lt_of_lt_of_le hε₀_lt_min (min_le_left _ _)⟩
  obtain ⟨b_out, _, -, hb_out_re, -, -, hb_out_spec⟩ :=
    hstubb ε₀ ⟨hε₀p, lt_of_lt_of_le hε₀_lt_min (min_le_right _ _)⟩
  obtain ⟨ha_out_lt, ha_out_Ico, -⟩ := ha_out_spec rfl
  obtain ⟨hb_out_gt, hb_out_Ioc, -⟩ := hb_out_spec rfl
  obtain ⟨Mγ, hMγ⟩ := isBounded_iff_forall_norm_le.mp (isCompact_range γ.continuous).isBounded
  let M_int : ℕ := Nat.ceil (Mγ + |x₀| + 4)
  have hshift_far (m : ℤ) (hm : M_int < m.natAbs) (t : I) : 2 < |(γ t + (m : ℂ)).re - x₀| := by
    have hre_le : |(γ t).re| ≤ Mγ := (Complex.abs_re_le_norm _).trans (hMγ _ (mem_range_self t))
    have hm_gt : Mγ + |x₀| + 4 ≤ (m.natAbs : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm.le)
    have h1 : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have htri : |(m : ℝ)| ≤ |(γ t).re + m - x₀| + |(γ t).re| + |x₀| := by
      have h2 := abs_add_le ((γ t).re + m - x₀ - (γ t).re) x₀
      rw [show (γ t).re + m - x₀ - (γ t).re + x₀ = (m : ℝ) by ring] at h2
      linarith [abs_sub ((γ t).re + m - x₀) (γ t).re]
    simp only [Complex.add_re, Complex.intCast_re]; linarith
  let finShifts : Finset ℤ := (Finset.Icc (-(M_int : ℤ)) (M_int : ℤ)).erase m₀
  let K_far : Set ℂ :=
    (⋃ m ∈ finShifts, range fun t : I ↦ γ t + (m : ℂ)) ∪
      ((fun t : I ↦ γ t + (m₀ : ℂ)) '' (Icc (0 : I) a_out ∪ Icc b_out 1))
  have hKfar_cl : IsClosed K_far := IsClosed.union
    (finShifts.finite_toSet.isClosed_biUnion fun _ _ ↦
      (isCompact_range (γ.continuous.add continuous_const)).isClosed)
    ((isCompact_Icc.union isCompact_Icc).image (γ.continuous.add continuous_const)).isClosed
  let U₀ : Set ℂ :=
    {z : ℂ | (x₀ - 1 < z.re ∧ z.re < x₀ + 1 - gap / 2) ∧ (0 < z.im ∧ z.im < 1)} \ K_far
  have hU₀_open : IsOpen U₀ :=
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))).sdiff hKfar_cl
  have hB₀_sub_U₀ : B₀ ⊆ U₀ := fun z hz ↦ by
    have hbd := hB₀_bd z hz; have hzm : z.re ≤ zmax.re := hzmax_max hz
    refine ⟨⟨⟨by linarith, by dsimp only [gap]; linarith⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩, ?_⟩
    rintro (h1 | ⟨t, hL | hR, rfl⟩)
    · simp only [mem_iUnion, mem_range] at h1; rcases h1 with ⟨m, hm, t, rfl⟩
      exact hB₀_disj m t (Or.inl (Finset.mem_erase.mp hm).1) hz
    · exact hB₀_disj m₀ t (Or.inr fun h ↦ not_le_of_gt (lt_of_le_of_lt hL.2 ha_out_lt) h.1) hz
    · exact hB₀_disj m₀ t (Or.inr fun h ↦ not_le_of_gt (lt_of_lt_of_le hb_out_gt hR.1) h.2) hz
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
  obtain ⟨εa', hεa'p, hstuba'⟩ := exists_left_stub_of_crossing hγ.injective ha₀b₀ rfl (by linarith)
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hra'p hua hva
    (hloc_shrink (r' := ra') (min_le_left _ _) hloca)
  obtain ⟨εb', hεb'p, hstubb'⟩ := exists_left_stub_of_crossing hγ.injective ha₀b₀ (by linarith) rfl
    (fun t ht ↦ by linarith [(hab₀_in t ht).1]) hrb'p hub hvb
    (hloc_shrink (r' := rb') (min_le_left _ _) hlocb)
  let ε : ℝ := min (ε₀ / 2) (min (min εa' εb') (gap / 4)) / 2
  have hε2_pos : 0 < min (ε₀ / 2) (min (min εa' εb') (gap / 4)) :=
    lt_min (half_pos hε₀p) (lt_min (lt_min hεa'p hεb'p) (by linarith))
  have hε_pos : 0 < ε := half_pos hε2_pos
  have hε_lt_ε₀ : ε < ε₀ := by
    have := min_le_left (ε₀ / 2) (min (min εa' εb') (gap / 4)); dsimp only [ε]; linarith
  have hε_lt_gap : ε < gap / 2 := by
    have := (min_le_right (ε₀ / 2) (min (min εa' εb') (gap / 4))).trans
      (min_le_right (min εa' εb') (gap / 4)); dsimp only [ε]; linarith
  have hε_lt_1 : ε < 1 := by
    have := (min_le_right (min εa εb) (min (1 : ℝ) (gap / 4))).trans (min_le_left (1 : ℝ) (gap / 4))
    dsimp only [ε₀] at hε_lt_ε₀; linarith
  have hε_lt_a' : ε < εa' := lt_of_lt_of_le (half_lt_self hε2_pos)
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε_lt_b' : ε < εb' := lt_of_lt_of_le (half_lt_self hε2_pos)
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨a_ε, ra_ε, hra_εp, ha_ε_re, ha_ε_dist, ha_ε_spec, -⟩ := hstuba' ε ⟨hε_pos, hε_lt_a'⟩
  obtain ⟨b_ε, rb_ε, hrb_εp, hb_ε_re, hb_ε_dist, -, hb_ε_spec⟩ := hstubb' ε ⟨hε_pos, hε_lt_b'⟩
  obtain ⟨ha_ε_lt, ha_ε_Ico, ha_ε_loc⟩ := ha_ε_spec rfl
  obtain ⟨hb_ε_gt, hb_ε_Ioc, hb_ε_loc⟩ := hb_ε_spec rfl
  have ha_out_lt_ε : a_out < a_ε := lt_of_not_ge fun hle ↦ by
    linarith [(ha_ε_Ico a_out ⟨hle, ha_out_lt⟩).2.1, ha_out_re, hε_lt_ε₀]
  have hb_ε_lt_out : b_ε < b_out := lt_of_not_ge fun hle ↦ by
    linarith [(hb_ε_Ioc b_out ⟨hb_out_gt, hle⟩).2.1, hb_out_re, hε_lt_ε₀]
  have ha_guard_lt : ∀ s ∈ Ico a_out a_ε, (γ s + (m₀ : ℂ)).re < x₀ - ε := fun s hs ↦ by
    by_contra hge; push Not at hge
    have hlt_a0 := (ha_out_Ico s ⟨hs.1, hs.2.trans ha_ε_lt⟩).2.2
    obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc ha_ε_lt.le
      (Complex.continuous_re.comp γ.continuous).continuousOn
      ⟨by change (γ a_ε).re ≤ (γ s).re; rw [ha_ε_re]
          simp only [Complex.add_re, Complex.intCast_re] at hge; linarith, hlt_a0.le⟩
    change (γ w).re = (γ s).re at hwre
    have hw_lt : w < a₀ := lt_of_le_of_ne hw.2 fun h ↦ by linarith [h ▸ hwre]
    exact (lt_of_lt_of_le hs.2 hw.1).ne (hseg_re_inj (hua.trans hva) hloca
      (ball_subset_ball (by linarith) (ha_out_Ico s ⟨hs.1, hs.2.trans ha_ε_lt⟩).1)
      (ball_subset_ball (by linarith) (ha_out_Ico w ⟨ha_out_lt_ε.le.trans hw.1, hw_lt⟩).1)
      hwre.symm)
  have hb_guard_lt : ∀ s ∈ Ioc b_ε b_out, (γ s + (m₀ : ℂ)).re < x₀ - ε := fun s hs ↦ by
    by_contra hge; push Not at hge
    have hlt_b0 := (hb_out_Ioc s ⟨hb_ε_gt.trans hs.1, hs.2⟩).2.2
    obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc' hb_ε_gt.le
      (Complex.continuous_re.comp γ.continuous).continuousOn
      ⟨by change (γ b_ε).re ≤ (γ s).re; rw [hb_ε_re]
          simp only [Complex.add_re, Complex.intCast_re] at hge; linarith, hlt_b0.le⟩
    change (γ w).re = (γ s).re at hwre
    have hw_gt : b₀ < w := lt_of_le_of_ne hw.1 fun h ↦ by linarith [h ▸ hwre]
    exact (lt_of_le_of_lt hw.2 hs.1).ne' (hseg_re_inj (hub.trans hvb) hlocb
      (ball_subset_ball (by linarith) (hb_out_Ioc s ⟨hb_ε_gt.trans hs.1, hs.2⟩).1)
      (ball_subset_ball (by linarith) (hb_out_Ioc w ⟨hw_gt, hw.2.trans hb_ε_lt_out.le⟩).1)
      hwre.symm)
  have ha_dist_lt : dist (γ a_ε) (γ a₀) < min (dist pa pb / 4) (δ_ρ / 4) := lt_min
    (lt_of_lt_of_le ha_ε_dist (by linarith [(min_le_left ra (δ_ρ / 2)).trans (min_le_right _ _)]))
    (lt_of_lt_of_le ha_ε_dist (by linarith [min_le_right ra (δ_ρ / 2)]))
  have hb_dist_lt : dist (γ b_ε) (γ b₀) < min (dist pa pb / 4) (δ_ρ / 4) := lt_min
    (lt_of_lt_of_le hb_ε_dist (by linarith [(min_le_left rb (δ_ρ / 2)).trans (min_le_right _ _)]))
    (lt_of_lt_of_le hb_ε_dist (by linarith [min_le_right rb (δ_ρ / 2)]))
  refine ⟨m₀, a₀, b₀, a_ε, b_ε, ε, ra_ε, rb_ε, gap, δ_ρ, ρ, U₀, H₀,
    ha_ε_lt, ha₀b₀, hb_ε_gt, hε_pos, hε_lt_1, hra_εp, hrb_εp, hgap, hε_lt_gap, hδ_ρp, hρ_gt,
    ha₀_re, hb₀_re, ha_ε_re, hb_ε_re, ha_dist_lt, hb_dist_lt,
    fun t ht ↦ ?_, fun t ht ↦ ?_, ha_ε_loc b_ε hb_ε_gt.le, hb_ε_loc a_ε ha_ε_lt.le,
    hU₀_open, hH₀ρ_sub, hthick_B₀, fun z hz ↦ hz.1, fun t ht n hU ↦ ?_⟩
  · rcases lt_or_ge t a₀ with h1 | h1
    · have hne : (γ t).re ≠ (γ a_ε).re := fun heq ↦ ht.1.ne' <|
        hseg_re_inj (hua.trans hva) hloca
          (ball_subset_ball (by linarith [min_le_left ra (δ_ρ / 2)]) (ha_ε_Ico t ⟨ht.1.le, h1⟩).1)
          (ball_subset_ball (by linarith [min_le_left ra (δ_ρ / 2)])
            (ha_ε_Ico a_ε ⟨le_rfl, ha_ε_lt⟩).1) heq
      have hgt := lt_of_le_of_ne (ha_ε_Ico t ⟨ht.1.le, h1⟩).2.1 (by rw [← ha_ε_re]; exact hne.symm)
      simp; linarith
    · rcases le_or_gt t b₀ with h2 | h2
      · rcases eq_or_lt_of_le h1 with rfl | hgt1
        · simp; linarith
        · rcases eq_or_lt_of_le h2 with rfl | hlt2
          · simp; linarith
          · simp; linarith [(hab₀_in t ⟨hgt1, hlt2⟩).1]
      · have hne : (γ t).re ≠ (γ b_ε).re := fun heq ↦ ht.2.ne <|
          hseg_re_inj (hub.trans hvb) hlocb
            (ball_subset_ball (by linarith [min_le_left rb (δ_ρ / 2)]) (hb_ε_Ioc t ⟨h2, ht.2.le⟩).1)
            (ball_subset_ball (by linarith [min_le_left rb (δ_ρ / 2)])
              (hb_ε_Ioc b_ε ⟨hb_ε_gt, le_rfl⟩).1) heq
        have hgt := lt_of_le_of_ne (hb_ε_Ioc t ⟨h2, ht.2.le⟩).2.1
          (by rw [← hb_ε_re]; exact hne.symm)
        simp; linarith
  · rcases lt_or_ge t a₀ with h1 | h1
    · refine ⟨pa, subset_filledHull (Or.inr (left_mem_segment ℝ pa pb)), ?_⟩
      have hdist : dist (γ t) (γ a₀) < ra' / 2 := mem_ball.mp (ha_ε_Ico t ⟨ht.1, h1⟩).1
      rw [show dist (γ t + (m₀ : ℂ)) pa = dist (γ t) (γ a₀) by simp [pa, Complex.dist_eq]]
      linarith [min_le_right ra (δ_ρ / 2)]
    · rcases le_or_gt t b₀ with h2 | h2
      · exact ⟨γ t + (m₀ : ℂ), subset_filledHull (Or.inl ⟨t, ⟨h1, h2⟩, rfl⟩), by simpa using hδ_ρp⟩
      · refine ⟨pb, subset_filledHull (Or.inr (right_mem_segment ℝ pa pb)), ?_⟩
        have hdist : dist (γ t) (γ b₀) < rb' / 2 := mem_ball.mp (hb_ε_Ioc t ⟨h2, ht.2⟩).1
        rw [show dist (γ t + (m₀ : ℂ)) pb = dist (γ t) (γ b₀) by simp [pb, Complex.dist_eq]]
        linarith [min_le_right rb (δ_ρ / 2)]
  · have hneg_n : (-n).natAbs ≤ M_int := by
      by_contra hgt; push Not at hgt
      have hfar := hshift_far (-n) hgt t
      rw [show (γ t + ((-n : ℤ) : ℂ)).re = (γ t - (n : ℂ)).re by simp [sub_eq_add_neg]] at hfar
      rcases lt_abs.mp hfar with hpos' | hneg' <;> linarith [hU.1.1.1, hU.1.1.2]
    by_cases hnm : -n = m₀
    · rw [show γ t - (n : ℂ) = γ t + (m₀ : ℂ) by rw [← hnm]; push_cast; ring] at hU ⊢
      by_cases hL : t ≤ a_out
      · exact absurd (Or.inr ⟨t, Or.inl ⟨t.property.1, hL⟩, rfl⟩) hU.2
      · by_cases hR : b_out ≤ t
        · exact absurd (Or.inr ⟨t, Or.inr ⟨hR, t.property.2⟩, rfl⟩) hU.2
        · push Not at hL hR; rcases lt_or_ge t a_ε with h1 | h1
          · exact ha_guard_lt t ⟨hL.le, h1⟩
          · exact hb_guard_lt t ⟨lt_of_not_ge fun hle ↦ ht ⟨h1, hle⟩, hR.le⟩
    · exact absurd (show γ t - (n : ℂ) ∈ K_far from Or.inl <| mem_iUnion.mpr ⟨-n, mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hnm, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          ⟨t, by push_cast; ring⟩⟩⟩) hU.2

/-- Construct the thickened Jordan disk `filledHull J` and disk ambient isotopy `Φ_J` pushing an
innermost right-sided bigon `(m₀, a₀, b₀)` across `x₀` into `[x₀ - ε, x₀)` while avoiding all
other translates and outer subarcs of `γ`. -/
private lemma exists_bigon_push_disk {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    {γ : Path (0 : ℂ) Complex.I} (hγ : IsAnnulusSeamArc x₀ γ)
    (hpos : ∃ t ∈ verticalCrossings x₀ γ, 0 ≤ (γ t).re - x₀) :
    ∃ (m₀ : ℤ) (a₀ b₀ a_ε b_ε : I) (ε : ℝ) (J : Set ℂ) (_ : IsJordanCurve J)
      (Φ_J : AmbientIsotopy (filledHull J)),
      a_ε < a₀ ∧ a₀ < b₀ ∧ b₀ < b_ε ∧ 0 < ε ∧ ε < 1 ∧ (γ a₀).re + m₀ = x₀ ∧
      (∀ z ∈ filledHull J, x₀ - ε ≤ z.re ∧ z.re < (x₀ - ε) + 1) ∧
      (∀ z ∈ filledHull J, 0 < z.im ∧ z.im < 1) ∧
      (∀ s : I, ∀ u : filledHull J, (u : ℂ) ∈ J → Φ_J.toContinuousMap (s, u) = u) ∧
      (∀ t ∈ Icc a_ε b_ε, ∃ ht : γ t + (m₀ : ℂ) ∈ filledHull J,
        x₀ - ε ≤ (Φ_J.finalHomeomorph ⟨γ t + (m₀ : ℂ), ht⟩ : ℂ).re ∧
        (Φ_J.finalHomeomorph ⟨γ t + (m₀ : ℂ), ht⟩ : ℂ).re < x₀) ∧
      (∀ t ∉ Icc a_ε b_ε, ∀ n : ℤ, γ t - (n : ℂ) ∉ filledHull J) := by
  classical
  obtain ⟨m₀, a₀, b₀, a_ε, b_ε, ε, ra_ε, rb_ε, gap, δ_ρ, ρ, U₀, H₀,
    ha_ε_lt, ha₀b₀, hb_ε_gt, hε_pos, hε_lt_1, hra_εp, hrb_εp, hgap, hε_lt_gap, hδ_ρp, hρ_gt,
    ha₀_re, hb₀_re, ha_ε_re, hb_ε_re, ha_dist, hb_dist, hIoo_right, hIcc_close,
    ha_loc, hb_loc, hU₀_open, hH₀ρ_sub, hthick_B₀, hU₀_bd, hU₀_out⟩ :=
    exists_bigon_thickening hx₀ hγ hpos
  let pa : ℂ := γ a₀ + (m₀ : ℂ); let pb : ℂ := γ b₀ + (m₀ : ℂ)
  let pa' : ℂ := γ a_ε + (m₀ : ℂ); let pb' : ℂ := γ b_ε + (m₀ : ℂ)
  have hpab : pa ≠ pb := fun h ↦ ha₀b₀.ne (hγ.injective (add_right_cancel h))
  have hpa'_re : pa'.re = x₀ - ε := by simp [pa', ha_ε_re]; linarith
  have hpb'_re : pb'.re = x₀ - ε := by simp [pb', hb_ε_re]; linarith
  have hpa'_dist : dist pa' pa < min (dist pa pb / 4) (δ_ρ / 4) := by
    rwa [show dist pa' pa = dist (γ a_ε) (γ a₀) by simp [pa', pa, Complex.dist_eq]]
  have hpb'_dist : dist pb' pb < min (dist pa pb / 4) (δ_ρ / 4) := by
    rwa [show dist pb' pb = dist (γ b_ε) (γ b₀) by simp [pb', pb, Complex.dist_eq]]
  have hpa'b'_ne : pa' ≠ pb' := fun h ↦ by
    have t1 : dist pa pb ≤ dist pa' pa + dist pb' pb := by
      have htri := dist_triangle pa pa' pb
      rw [dist_comm pa pa'] at htri; rw [congrArg (dist · pb) h] at htri; exact htri
    linarith [lt_of_lt_of_le hpa'_dist (min_le_left _ _),
      lt_of_lt_of_le hpb'_dist (min_le_left _ _), dist_pos.mpr hpab]
  have him'_ne : pa'.im ≠ pb'.im := fun h ↦ hpa'b'_ne (Complex.ext (by linarith) h)
  let flip' : Bool := decide (pb'.im < pa'.im)
  let y₁' : ℝ := min pa'.im pb'.im; let y₂' : ℝ := max pa'.im pb'.im
  have hy₁₂' : y₁' < y₂' := lt_of_le_of_ne min_le_max fun h ↦ by
    dsimp only [y₁', y₂'] at h
    rcases le_total pa'.im pb'.im with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h; exact him'_ne h
    · rw [min_eq_right hle, max_eq_left hle] at h; exact him'_ne h.symm
  have haε_lt_bε : a_ε < b_ε := (ha_ε_lt.trans ha₀b₀).trans hb_ε_gt
  let β_ε : Path (⟨x₀ - ε, y₁'⟩ : ℂ) ⟨x₀ - ε, y₂'⟩ :=
    { toFun := fun s ↦ γ (reparamIcc a_ε b_ε flip' s) + (m₀ : ℂ)
      continuous_toFun := (γ.continuous.comp (continuous_reparamIcc _ _ _)).add continuous_const
      source' := by
        by_cases hf : pb'.im < pa'.im
        · rw [show flip' = true from decide_eq_true hf, reparamIcc_zero_true]
          exact Complex.ext hpb'_re (by dsimp only [y₁', pb']; rw [min_eq_right hf.le])
        · rw [show flip' = false from decide_eq_false hf, reparamIcc_zero_false]
          exact Complex.ext hpa'_re (by dsimp only [y₁', pa']; rw [min_eq_left (not_lt.mp hf)])
      target' := by
        by_cases hf : pb'.im < pa'.im
        · rw [show flip' = true from decide_eq_true hf, reparamIcc_one_true]
          exact Complex.ext hpa'_re (by dsimp only [y₂', pa']; rw [max_eq_left hf.le])
        · rw [show flip' = false from decide_eq_false hf, reparamIcc_one_false]
          exact Complex.ext hpb'_re (by dsimp only [y₂', pb']; rw [max_eq_right (not_lt.mp hf)]) }
  have hβε_inj : Injective β_ε := fun s₁ s₂ h ↦
    injective_reparamIcc haε_lt_bε flip' (hγ.injective (add_right_cancel h))
  have hβε_range : range β_ε = (fun t ↦ γ t + (m₀ : ℂ)) '' Icc a_ε b_ε := by
    rw [← range_reparamIcc haε_lt_bε flip']
    ext z; simp only [mem_range, mem_image, exists_exists_eq_and]; rfl
  have hβε_right : ∀ s ∈ Ioo (0 : I) 1, x₀ - ε < (β_ε s).re := fun s hs ↦
    hIoo_right _ (reparamIcc_mem_Ioo haε_lt_bε flip' hs)
  have hBε_sub_U₀ :
      filledHull (range β_ε ∪ segment ℝ (⟨x₀ - ε, y₁'⟩ : ℂ) ⟨x₀ - ε, y₂'⟩) ⊆ U₀ := by
    refine (filledHull_subset_image_closedBall_pos H₀ (by linarith) ?_).trans hH₀ρ_sub
    refine (union_subset ?_ ?_).trans (hthick_B₀.trans (image_mono ball_subset_closedBall))
    · rw [hβε_range]; rintro _ ⟨t, ht, rfl⟩; exact mem_thickening_iff.mpr (hIcc_close t ht)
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
        _ ≤ u * (δ_ρ / 4) + v * (δ_ρ / 4) := by
            nlinarith [lt_of_lt_of_le hpa'_dist (min_le_right _ _),
              lt_of_lt_of_le hpb'_dist (min_le_right _ _)]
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
  have hloc_pa' := hshift_loc ha_loc; have hloc_pb' := hshift_loc hb_loc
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
  obtain ⟨J, hJJ, γ_rep, Φ_J, hJ_sub_U₀, hJ_re_ge, hβε_sub_J, hΦJ_fix, hΦJ_act,
    hγrep_re⟩ := hbigon_call
  refine ⟨m₀, a₀, b₀, a_ε, b_ε, ε, J, hJJ, Φ_J, ha_ε_lt, ha₀b₀, hb_ε_gt, hε_pos, hε_lt_1, ha₀_re,
    fun z hz ↦ ⟨hJ_re_ge z hz, by linarith [(hU₀_bd z (hJ_sub_U₀ hz)).1.2, hε_lt_gap]⟩,
    fun z hz ↦ (hU₀_bd z (hJ_sub_U₀ hz)).2, hΦJ_fix, fun t ht ↦ ?_, fun t ht n hmem ↦ ?_⟩
  · obtain ⟨s, hs⟩ := (range_reparamIcc haε_lt_bε flip').symm ▸ ht
    have hβs : β_ε s = γ t + (m₀ : ℂ) := by
      change γ (reparamIcc a_ε b_ε flip' s) + (m₀ : ℂ) = _; rw [hs]
    have hmem : γ t + (m₀ : ℂ) ∈ filledHull J := hβs ▸ hβε_sub_J (mem_range_self s)
    refine ⟨hmem, ?_⟩
    rw [show (⟨γ t + (m₀ : ℂ), hmem⟩ : filledHull J) = ⟨β_ε s, hβε_sub_J (mem_range_self s)⟩ from
      Subtype.ext hβs.symm, hΦJ_act s (hβε_sub_J (mem_range_self s))]
    exact hγrep_re s
  · linarith [hU₀_out t ht n (hJ_sub_U₀ hmem), hJ_re_ge _ hmem]

/-- One bigon-push reduction step: if `γ` is an `IsAnnulusSeamArc x₀ γ` meeting `{k + x₀}` for
some `k ≥ 0`, then there exists a boundary-fixing ambient isotopy `Φ` of `CompactAnnulus` whose
lift `Ψ` carries `γ` to a new `IsAnnulusSeamArc x₀ γ'` with strictly fewer crossings. -/
private theorem exists_bigon_step_of_nonneg_crossing {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    {γ : Path (0 : ℂ) Complex.I} (hγ : IsAnnulusSeamArc x₀ γ)
    (hpos : ∃ t ∈ verticalCrossings x₀ γ, 0 ≤ (γ t).re - x₀) :
    ∃ (Φ : AmbientIsotopy CompactAnnulus) (Ψ : AmbientIsotopy annulusStrip)
      (γ' : Path (0 : ℂ) Complex.I),
      (∀ t : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (t, p) = p) ∧
      (∀ t z, stripToAnnulus (Ψ.toContinuousMap (t, z)) =
        Φ.toContinuousMap (t, stripToAnnulus z)) ∧
      (∀ t : I, γ' t = (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ)) ∧
      IsAnnulusSeamArc x₀ γ' ∧
      (verticalCrossings x₀ γ').ncard < (verticalCrossings x₀ γ).ncard := by
  classical
  obtain ⟨m₀, a₀, b₀, a_ε, b_ε, ε, J, hJJ, Φ_J, ha_ε_lt, ha₀b₀, hb_ε_gt, -, hε_lt_1, ha₀_re,
    hJ_re_bd, hJ_im_bd, hΦJ_fix, hΦJ_push, hout_disj⟩ := exists_bigon_push_disk hx₀ hγ hpos
  obtain ⟨Φ, Ψ, hΦbd, hΨcov, hΨin, hΨout⟩ :=
    exists_extend_filledHull_to_annulus hJJ hJ_re_bd hJ_im_bd Φ_J hΦJ_fix
  have hΨ_end (z : annulusStrip) (hz : z.val.im = 0 ∨ z.val.im = 1) : Ψ.finalHomeomorph z = z := by
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    apply hΨout 1 z; intro n hmem; have := hJ_im_bd _ hmem
    rcases hz with h | h <;> simp [h] at this
  let γ' : Path (0 : ℂ) Complex.I :=
    { toFun := fun t ↦ (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ)
      continuous_toFun := continuous_subtypeVal.comp
        (Ψ.finalHomeomorph.continuous.comp (Continuous.subtype_mk γ.continuous _))
      source' := by
        simpa [γ.source] using
          congrArg Subtype.val (hΨ_end ⟨γ 0, hγ.mem_strip 0⟩ (by simp [γ.source]))
      target' := by
        simpa [γ.target] using
          congrArg Subtype.val (hΨ_end ⟨γ 1, hγ.mem_strip 1⟩ (by simp [γ.target])) }
  have hγ'_out (t : I) (ht : t ∉ Icc a_ε b_ε) : γ' t = γ t := by
    change (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ) = γ t
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    exact congrArg Subtype.val (hΨout 1 ⟨γ t, hγ.mem_strip t⟩ (hout_disj t ht))
  have hγ'_in (t : I) (ht : t ∈ Icc a_ε b_ε) :
      x₀ - ε ≤ (γ' t + (m₀ : ℂ)).re ∧ (γ' t + (m₀ : ℂ)).re < x₀ := by
    obtain ⟨hmem, hre_lo, hre_hi⟩ := hΦJ_push t ht
    have hstrip : (γ t + (m₀ : ℂ)) + ((-m₀ : ℤ) : ℂ) ∈ annulusStrip := by
      rw [show (γ t + (m₀ : ℂ)) + ((-m₀ : ℤ) : ℂ) = γ t by push_cast; ring]; exact hγ.mem_strip t
    have hval : γ' t = (Φ_J.finalHomeomorph ⟨γ t + (m₀ : ℂ), hmem⟩ : ℂ) + ((-m₀ : ℤ) : ℂ) := by
      change (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ) = _
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        ← show (⟨(γ t + (m₀ : ℂ)) + ((-m₀ : ℤ) : ℂ), hstrip⟩ : annulusStrip) =
          ⟨γ t, hγ.mem_strip t⟩ from Subtype.ext (by push_cast; ring)]
      exact hΨin 1 ⟨γ t + (m₀ : ℂ), hmem⟩ (-m₀)
    rw [hval, show (Φ_J.finalHomeomorph ⟨γ t + (m₀ : ℂ), hmem⟩ : ℂ) + ((-m₀ : ℤ) : ℂ) + (m₀ : ℂ) =
      (Φ_J.finalHomeomorph ⟨γ t + (m₀ : ℂ), hmem⟩ : ℂ) by push_cast; ring]
    exact ⟨hre_lo, hre_hi⟩
  have hvc_out {t : I} (ht : t ∈ verticalCrossings x₀ γ') : t ∉ Icc a_ε b_ε := fun ht_in ↦ by
    rcases (mem_verticalCrossings x₀ γ' t).mp ht with ⟨k, hk⟩
    have hbd := hγ'_in t ht_in; simp only [Complex.add_re, Complex.intCast_re, hk] at hbd
    have h1 : k + m₀ < 0 := by exact_mod_cast (show (k : ℝ) + m₀ < 0 by linarith)
    have h2 : (-1 : ℤ) < k + m₀ := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) + m₀ by linarith)
    omega
  have hvc_sub : verticalCrossings x₀ γ' ⊆ verticalCrossings x₀ γ \ {a₀, b₀} := by
    intro t ht; have ht_out := hvc_out ht
    rcases (mem_verticalCrossings x₀ γ' t).mp ht with ⟨k, hk⟩
    refine ⟨(mem_verticalCrossings x₀ γ t).mpr ⟨k, hγ'_out t ht_out ▸ hk⟩, ?_⟩
    rintro (rfl | rfl)
    · exact ht_out ⟨ha_ε_lt.le, ha₀b₀.le.trans hb_ε_gt.le⟩
    · exact ht_out ⟨(ha_ε_lt.trans ha₀b₀).le, hb_ε_gt.le⟩
  have hncard_lt : (verticalCrossings x₀ γ').ncard < (verticalCrossings x₀ γ).ncard := by
    have ha₀_in : a₀ ∈ verticalCrossings x₀ γ :=
      (mem_verticalCrossings x₀ γ a₀).mpr ⟨-m₀, by push_cast; linarith⟩
    exact Set.ncard_lt_ncard (lt_of_le_of_ne (hvc_sub.trans sdiff_subset) fun hEq ↦
      (hvc_sub (hEq ▸ ha₀_in)).2 (Or.inl rfl)) hγ.finite_crossings
  have hΨ_shift (z : annulusStrip) (n : ℤ) :
      (Ψ.finalHomeomorph (stripShift n z) : ℂ) = (Ψ.finalHomeomorph z : ℂ) + (n : ℂ) := by
    have hsc : Continuous (stripShift n) := continuous_induced_rng.mpr (by
      rw [show (Subtype.val ∘ stripShift n : annulusStrip → ℂ) =
        fun w : annulusStrip ↦ (w : ℂ) + (n : ℂ) from funext fun w ↦ stripShift_coe n w]
      exact continuous_subtypeVal.add continuous_const)
    have h1 := congrFun (isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (Ψ.continuous.comp (continuous_id.prodMk continuous_const))
      (hsc.comp (Ψ.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun s ↦ by
        change stripToAnnulus (Ψ.toContinuousMap (s, stripShift n z)) =
          stripToAnnulus (stripShift n (Ψ.toContinuousMap (s, z)))
        rw [hΨcov, stripToAnnulus_stripShift, stripToAnnulus_stripShift, hΨcov]) 0
      (by change Ψ.toContinuousMap (0, stripShift n z) = stripShift n (Ψ.toContinuousMap (0, z))
          rw [Ψ.map_zero_left, Ψ.map_zero_left])) 1
    simpa [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, stripShift_coe] using
      congrArg Subtype.val h1
  have hγ'_arc : IsAnnulusSeamArc x₀ γ' := by
    refine
      { injective := fun s t h ↦ hγ.injective <|
          congrArg Subtype.val (Ψ.finalHomeomorph.injective (Subtype.ext h))
        interior_im := fun t ht ↦ by
          have him := (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩).property
          refine ⟨lt_of_le_of_ne him.1 fun h0 ↦ ?_, lt_of_le_of_ne him.2 fun h1 ↦ ?_⟩
          · have hEq := congrArg Subtype.val
              (Ψ.finalHomeomorph.injective (hΨ_end _ (Or.inl h0.symm)))
            linarith [(hγ.interior_im t ht).1, h0 ▸ congrArg Complex.im hEq]
          · have hEq := congrArg Subtype.val
              (Ψ.finalHomeomorph.injective (hΨ_end _ (Or.inr h1)))
            linarith [(hγ.interior_im t ht).2, h1 ▸ congrArg Complex.im hEq]
        disjoint_shift := fun k hk s t h ↦ by
          have h1 : Ψ.finalHomeomorph (stripShift k ⟨γ s, hγ.mem_strip s⟩) =
              Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ := Subtype.ext (by rw [hΨ_shift]; exact h)
          exact hγ.disjoint_shift k hk s t (by
            simpa [stripShift_coe] using congrArg Subtype.val (Ψ.finalHomeomorph.injective h1))
        finite_crossings := hγ.finite_crossings.subset (hvc_sub.trans sdiff_subset)
        local_segment := fun t ht ↦ ?_ }
    have ht_out := hvc_out ht; have hgt_eq : γ' t = γ t := hγ'_out t ht_out
    obtain ⟨r, hrp, u, v, hu, hv, hloc⟩ := hγ.local_segment t (hvc_sub ht).1
    obtain ⟨r₂, hr₂p, hr₂⟩ := Metric.isOpen_iff.mp
      (isCompact_Icc.image γ'.continuous).isClosed.isOpen_compl (γ t) fun ⟨s, hs, hEq⟩ ↦
        ht_out (hγ.injective (congrArg Subtype.val (Ψ.finalHomeomorph.injective
          (Subtype.ext (hEq.trans hgt_eq.symm)))) ▸ hs)
    obtain ⟨r₃, hr₃p, hr₃⟩ := Metric.isOpen_iff.mp
      (isCompact_Icc.image γ.continuous).isClosed.isOpen_compl (γ t)
      (fun ⟨s, hs, hEq⟩ ↦ ht_out (hγ.injective hEq ▸ hs))
    refine ⟨min r (min r₂ r₃), lt_min hrp (lt_min hr₂p hr₃p), u, v, hgt_eq.symm ▸ hu,
      hgt_eq.symm ▸ hv, ?_⟩
    rw [hgt_eq]; ext w; simp only [mem_inter_iff]; constructor
    · rintro ⟨hwB, ⟨s, rfl⟩⟩
      have hs_out : s ∉ Icc a_ε b_ε := fun hs ↦
        hr₂ (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hwB) ⟨s, hs, rfl⟩
      rw [hγ'_out s hs_out] at hwB ⊢
      exact ⟨hwB, ((Set.ext_iff.mp hloc (γ s)).mp
        ⟨ball_subset_ball (min_le_left _ _) hwB, mem_range_self s⟩).2⟩
    · rintro ⟨hwB, hwS⟩
      obtain ⟨s, rfl⟩ := ((Set.ext_iff.mp hloc w).mpr
        ⟨ball_subset_ball (min_le_left _ _) hwB, hwS⟩).2
      have hs_out : s ∉ Icc a_ε b_ε := fun hs ↦
        hr₃ (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hwB) ⟨s, hs, rfl⟩
      exact ⟨hwB, s, hγ'_out s hs_out⟩
  exact ⟨Φ, Ψ, γ', hΦbd, hΨcov, fun _ ↦ rfl, hγ'_arc, hncard_lt⟩

/-! ### 3. Main Theorem: Eliminating All Vertical Crossings -/

/-- **Innermost-bigon elimination on `CompactAnnulus`**: given any `IsAnnulusSeamArc x₀ γ` with
`0 < x₀ < 1`, there exists a boundary-fixing ambient isotopy `Φ : AmbientIsotopy CompactAnnulus`
whose lift `Ψ : AmbientIsotopy annulusStrip` pushes `γ` strictly into
`{z : ℂ | x₀ - 1 < z.re ∧ z.re < x₀}` (disjoint from all vertical lines `ℤ + x₀`). -/
theorem exists_ambientIsotopy_annulus_disjoint_vertical {x₀ : ℝ} (hx₀ : 0 < x₀ ∧ x₀ < 1)
    {γ : Path (0 : ℂ) Complex.I} (hγ : IsAnnulusSeamArc x₀ γ) :
    ∃ (Φ : AmbientIsotopy CompactAnnulus) (Ψ : AmbientIsotopy annulusStrip),
      (∀ t : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (t, p) = p) ∧
      (∀ t z, stripToAnnulus (Ψ.toContinuousMap (t, z)) =
        Φ.toContinuousMap (t, stripToAnnulus z)) ∧
      (∀ t : I, x₀ - 1 < (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ).re ∧
        (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ).re < x₀) := by
  classical
  suffices hInd : ∀ n : ℕ, ∀ (x₀ : ℝ), 0 < x₀ ∧ x₀ < 1 → ∀ (γ : Path (0 : ℂ) Complex.I)
      (hγ : IsAnnulusSeamArc x₀ γ), (verticalCrossings x₀ γ).ncard = n →
      ∃ (Φ : AmbientIsotopy CompactAnnulus) (Ψ : AmbientIsotopy annulusStrip),
        (∀ t : I, ∀ p ∈ annulusBoundary, Φ.toContinuousMap (t, p) = p) ∧
        (∀ t z, stripToAnnulus (Ψ.toContinuousMap (t, z)) =
          Φ.toContinuousMap (t, stripToAnnulus z)) ∧
        (∀ t : I, x₀ - 1 < (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ).re ∧
          (Ψ.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ).re < x₀) from
    hInd _ x₀ hx₀ γ hγ rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x₀ hx₀ γ hγ hn
    by_cases h0 : verticalCrossings x₀ γ = ∅
    · refine ⟨AmbientIsotopy.refl _, AmbientIsotopy.refl _,
        fun t p _ ↦ AmbientIsotopy.refl_apply (t, p),
        fun t z ↦ by rw [AmbientIsotopy.refl_apply, AmbientIsotopy.refl_apply], fun t ↦ ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_refl, Homeomorph.refl_apply]
      change x₀ - 1 < (γ t).re ∧ (γ t).re < x₀; constructor
      · by_contra hle; push Not at hle
        obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (show (0 : I) ≤ t from t.property.1)
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨hle, by change (γ 0).re ≥ _; rw [γ.source, Complex.zero_re]; linarith [hx₀.2]⟩
        change (γ s).re = x₀ - 1 at hs
        exact Set.eq_empty_iff_forall_notMem.mp h0 s
          ((mem_verticalCrossings x₀ γ s).mpr ⟨-1, by push_cast; linarith⟩)
      · by_contra hge; push Not at hge
        obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (0 : I) ≤ t from t.property.1)
          (Complex.continuous_re.comp γ.continuous).continuousOn
          ⟨by change (γ 0).re ≤ _; rw [γ.source, Complex.zero_re]; linarith [hx₀.1], hge⟩
        change (γ s).re = x₀ at hs
        exact Set.eq_empty_iff_forall_notMem.mp h0 s
          ((mem_verticalCrossings x₀ γ s).mpr ⟨0, by push_cast; linarith⟩)
    · obtain ⟨t_c, ht_c⟩ := ne_empty_iff_nonempty.mp h0
      have hstep : ∃ (Φ₁ : AmbientIsotopy CompactAnnulus) (Ψ₁ : AmbientIsotopy annulusStrip)
          (γ₁ : Path (0 : ℂ) Complex.I),
          (∀ t : I, ∀ p ∈ annulusBoundary, Φ₁.toContinuousMap (t, p) = p) ∧
          (∀ t z, stripToAnnulus (Ψ₁.toContinuousMap (t, z)) =
            Φ₁.toContinuousMap (t, stripToAnnulus z)) ∧
          (∀ t : I, γ₁ t = (Ψ₁.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ : ℂ)) ∧
          IsAnnulusSeamArc x₀ γ₁ ∧ (verticalCrossings x₀ γ₁).ncard < n := by
        by_cases hpos : ∃ t ∈ verticalCrossings x₀ γ, 0 ≤ (γ t).re - x₀
        · obtain ⟨Φ₁, Ψ₁, γ₁, h1, h2, h3, h4, h5⟩ :=
            exists_bigon_step_of_nonneg_crossing hx₀ hγ hpos
          exact ⟨Φ₁, Ψ₁, γ₁, h1, h2, h3, h4, hn ▸ h5⟩
        · push Not at hpos
          let reflPath (p : Path (0 : ℂ) Complex.I) : Path (0 : ℂ) Complex.I :=
            { toFun := fun t ↦ horizRefl (p t)
              continuous_toFun := horizRefl.continuous.comp p.continuous
              source' := by rw [p.source, horizRefl_apply]; exact Complex.ext (by simp) rfl
              target' := by rw [p.target, horizRefl_apply]; exact Complex.ext (by simp) rfl }
          let γR := reflPath γ; obtain ⟨hγR, hvcR⟩ := isAnnulusSeamArc_reflect hγ
          have hposR : ∃ t ∈ verticalCrossings (1 - x₀) γR, 0 ≤ (γR t).re - (1 - x₀) := by
            rcases (mem_verticalCrossings x₀ γ t_c).mp ht_c with ⟨k, hk⟩
            have hk_lt : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith [hpos t_c ht_c])
            have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            refine ⟨t_c, hvcR.symm ▸ ht_c, ?_⟩
            change 0 ≤ (horizRefl (γ t_c)).re - (1 - x₀); rw [horizRefl_apply]; dsimp only; linarith
          obtain ⟨ΦR, ΨR, γR', hΦRbd, hΨRcov, hγR'eq, hγR'arc, hncardR⟩ :=
            exists_bigon_step_of_nonneg_crossing
              ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ hγR hposR
          let γ₁ := reflPath γR'; obtain ⟨hγ₁_arc, hvc₁⟩ := isAnnulusSeamArc_reflect hγR'arc
          rw [show 1 - (1 - x₀) = x₀ by ring] at hγ₁_arc hvc₁
          refine ⟨ΦR.conj annulusRefl, ΨR.conj stripRefl, γ₁, fun t p hp ↦ ?_, fun t z ↦ ?_,
            fun t ↦ ?_, hγ₁_arc, by rw [hvc₁]; exact lt_of_lt_of_eq hncardR (by rw [hvcR, hn])⟩
          · rw [AmbientIsotopy.conj_apply, hΦRbd t _ (by
              rw [mem_annulusBoundary_iff] at hp ⊢; rwa [annulusRefl_symm_apply]),
              annulusRefl.apply_symm_apply]
          · rw [AmbientIsotopy.conj_apply, AmbientIsotopy.conj_apply, stripToAnnulus_stripRefl,
              hΨRcov, show stripRefl.symm z = stripRefl z from Subtype.ext (by simp),
              stripToAnnulus_stripRefl,
              ← show annulusRefl.symm (stripToAnnulus z) = annulusRefl (stripToAnnulus z) by simp]
          · rw [AmbientIsotopy.finalHomeomorph_conj]
            change γ₁ t =
              (stripRefl (ΨR.finalHomeomorph (stripRefl.symm ⟨γ t, hγ.mem_strip t⟩)) : ℂ)
            rw [stripRefl_coe, show stripRefl.symm ⟨γ t, hγ.mem_strip t⟩ = ⟨γR t, hγR.mem_strip t⟩
              from Subtype.ext (by simp [γR, reflPath]), ← hγR'eq t]; rfl
      obtain ⟨Φ₁, Ψ₁, γ₁, hΦ₁bd, hΨ₁cov, hγ₁eq, hγ₁arc, hlt_n⟩ := hstep
      obtain ⟨Φ₂, Ψ₂, hΦ₂bd, hΨ₂cov, hγ₂bd⟩ :=
        ih (verticalCrossings x₀ γ₁).ncard hlt_n x₀ hx₀ γ₁ hγ₁arc rfl
      refine ⟨Φ₁.trans Φ₂, Ψ₁.trans Ψ₂, fun t p hp ↦ ?_, fun t z ↦ ?_, fun t ↦ ?_⟩
      · rw [AmbientIsotopy.trans_apply]; dsimp only; rw [hΦ₁bd t p hp, hΦ₂bd t p hp]
      · rw [AmbientIsotopy.trans_apply, AmbientIsotopy.trans_apply]; dsimp only; rw [hΨ₂cov, hΨ₁cov]
      · rw [AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply,
          show Ψ₁.finalHomeomorph ⟨γ t, hγ.mem_strip t⟩ = ⟨γ₁ t, hγ₁arc.mem_strip t⟩ from
            Subtype.ext (hγ₁eq t).symm]
        exact hγ₂bd t

end TauCeti
