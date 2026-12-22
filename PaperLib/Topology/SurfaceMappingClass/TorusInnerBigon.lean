module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.TorusCover

import PaperLib.Topology.SurfaceMappingClass.PlanarBigon
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Topology.JordanCurve.Path

/-!
# Innermost Right-Sided Bigon Selection on the Two-Torus

Given a simple `(-I)`-quasi-periodic curve `γ : ℝ → ℂ` satisfying `IsVertTorusCurve x₀ γ` with at
least one vertical crossing in `[0, 1)`, this module selects an innermost right-sided excursion
`(m₀, a₀, b₀)` (`a₀ < b₀ < a₀ + 1`) minimizing vertical endpoint separation
`|(γ b₀).im - (γ a₀).im|`, and establishes:

- `TauCeti.exists_innermost_vertTorus_bigon`: the Jordan bigon
  `B₀ = filledHull (((γ · + m₀) '' Icc a₀ b₀) ∪ segment ℝ (γ a₀ + m₀) (γ b₀ + m₀))` lies in
  `{z | x₀ ≤ z.re < x₀ + 1}`, avoids all other curve points `γ t + m`, and is disjoint from all
  nonzero `ℤ²`-translates `B₀ + m + n * i`.
-/

public section

open Set Function Filter Metric Topology unitInterval TopologicalSpace
open scoped Real
open PaperLib.LowComplexityTorus

namespace TauCeti

/-- Normalize a right-sided excursion `(m, a, b)` by shifting `a, b` by `-⌊a⌋` into `[0, 1)`. -/
private lemma shift_excursion_to_unit {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    {m : ℤ} {a b : ℝ} (hab : a < b) (hba1 : b < a + 1)
    (ha : (γ a).re + m = x₀) (hb : (γ b).re + m = x₀)
    (hin : ∀ t ∈ Ioo a b, x₀ < (γ t).re + m ∧ (γ t).re + m < x₀ + 1) :
    let q : ℤ := ⌊a⌋
    let a' : ℝ := a - (q : ℝ)
    let b' : ℝ := b - (q : ℝ)
    a' ∈ vertTorusCrossings x₀ γ ∧
    b' ∈ ((fun t ↦ t + 1) '' vertTorusCrossings x₀ γ ∪ vertTorusCrossings x₀ γ) ∧
    a' < b' ∧ b' < a' + 1 ∧
    (γ a').re + m = x₀ ∧ (γ b').re + m = x₀ ∧
    (∀ t ∈ Ioo a' b', x₀ < (γ t).re + m ∧ (γ t).re + m < x₀ + 1) ∧
    (γ b').im - (γ a').im = (γ b).im - (γ a).im := by
  intro q a' b'
  have ha'_in : a' ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le a), by dsimp only [a', q]; linarith [Int.lt_floor_add_one a]⟩
  have ha'_re : (γ a').re + m = x₀ := by
    have h1 := hγ.re_periodic a' q; rw [show a' + (q : ℝ) = a by dsimp only [a']; ring] at h1
    rw [← h1]; exact ha
  have hb'_re : (γ b').re + m = x₀ := by
    have h1 := hγ.re_periodic b' q; rw [show b' + (q : ℝ) = b by dsimp only [b']; ring] at h1
    rw [← h1]; exact hb
  have hb'_mem : b' ∈ (fun t ↦ t + 1) '' vertTorusCrossings x₀ γ ∪ vertTorusCrossings x₀ γ := by
    rw [vertTorusCrossings_def]
    by_cases hb1 : b' < 1
    · exact Or.inr ⟨⟨by linarith [ha'_in.1, hab], hb1⟩, -m, by push_cast; linarith⟩
    · push Not at hb1
      refine Or.inl ⟨b' - 1, ⟨⟨by linarith, by linarith [ha'_in.2, hba1]⟩, -m, ?_⟩, by ring⟩
      have h1 := hγ.re_periodic (b' - 1) 1
      rw [show b' - 1 + ((1 : ℤ) : ℝ) = b' by norm_num] at h1; rw [← h1]; push_cast; linarith
  refine ⟨by rw [vertTorusCrossings_def]; exact ⟨ha'_in, -m, by push_cast; linarith⟩,
    hb'_mem, by linarith, by linarith, ha'_re, hb'_re, fun t ht ↦ ?_, ?_⟩
  · have h1 := hγ.re_periodic t q; rw [← h1]
    exact hin (t + (q : ℝ)) ⟨by dsimp only [a'] at ht; linarith [ht.1],
      by dsimp only [b'] at ht; linarith [ht.2]⟩
  · have h1 := hγ.im_add_int b' q; rw [show b' + (q : ℝ) = b by dsimp only [b']; ring] at h1
    have h2 := hγ.im_add_int a' q; rw [show a' + (q : ℝ) = a by dsimp only [a']; ring] at h2
    linarith

/-- Helper: if a continuous map `g : ℝ → ℂ` starts inside `filledHull C₀ \ C₀` and exits
`filledHull C₀` at the other endpoint of an interval `[x, y]`, it hits `C₀` on `[x, y]`. -/
private lemma exists_hit_jordan_on_Icc {C₀ : Set ℂ} (hJC₀ : IsJordanCurve C₀)
    {g : ℝ → ℂ} (hg : Continuous g) {x y : ℝ} (hxy : x ≤ y)
    (hin : g x ∈ filledHull C₀ \ C₀ ∨ g y ∈ filledHull C₀ \ C₀)
    (hout : g x ∉ filledHull C₀ ∨ g y ∉ filledHull C₀) :
    (Icc x y ∩ g ⁻¹' C₀).Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : g '' Icc x y ⊆ (filledHull C₀ \ C₀) ∪ (filledHull C₀)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases h1 : g u ∈ filledHull C₀
    · exact Or.inl ⟨h1, fun hC ↦ Set.eq_empty_iff_forall_notMem.mp hempty u ⟨hu, hC⟩⟩
    · exact Or.inr h1
  rcases (isPreconnected_Icc.image g hg.continuousOn).subset_or_subset
    hJC₀.isClosed.isOpen_filledHull_sdiff hJC₀.isClosed.isClosed_filledHull.isOpen_compl
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1) hsub with hL | hR
  · rcases hout with h | h
    · exact h (hL ⟨x, ⟨le_rfl, hxy⟩, rfl⟩).1
    · exact h (hL ⟨y, ⟨hxy, le_rfl⟩, rfl⟩).1
  · rcases hin with h | h
    · exact hR ⟨x, ⟨le_rfl, hxy⟩, rfl⟩ h.1
    · exact hR ⟨y, ⟨hxy, le_rfl⟩, rfl⟩ h.1

/-- Innermost right-sided bigon existence for an `IsVertTorusCurve x₀ γ` with at least one
vertical crossing in `[0, 1)`. Returns `(m₀, a₀, b₀)` with `a₀ < b₀ < a₀ + 1` whose Jordan bigon
`B₀` lies in `{x₀ ≤ re < x₀ + 1}`, avoids all other curve points `γ t + m`, and is disjoint from
all nonzero `ℤ²`-translates `B₀ + m + n * i`. -/
theorem exists_innermost_vertTorus_bigon {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    (hne : (vertTorusCrossings x₀ γ).Nonempty) :
    ∃ (m₀ : ℤ) (a₀ b₀ : ℝ),
      a₀ < b₀ ∧ b₀ < a₀ + 1 ∧
      (γ a₀).re + m₀ = x₀ ∧ (γ b₀).re + m₀ = x₀ ∧
      (∀ t ∈ Ioo a₀ b₀, x₀ < (γ t).re + m₀ ∧ (γ t).re + m₀ < x₀ + 1) ∧
      let C₀ : Set ℂ := ((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪
        segment ℝ (γ a₀ + (m₀ : ℂ)) (γ b₀ + (m₀ : ℂ))
      IsJordanCurve C₀ ∧
      (∀ z ∈ filledHull C₀, x₀ ≤ z.re ∧ z.re < x₀ + 1) ∧
      (∀ (m : ℤ) (t : ℝ), (m ≠ m₀ ∨ t ∉ Icc a₀ b₀) → γ t + (m : ℂ) ∉ filledHull C₀) ∧
      (∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
        Disjoint (filledHull C₀)
          ((fun z ↦ z + (m : ℂ) + (n : ℂ) * Complex.I) '' filledHull C₀)) := by
  classical
  let isExc (m : ℤ) (a b : ℝ) : Prop :=
    a < b ∧ b < a + 1 ∧ (γ a).re + m = x₀ ∧ (γ b).re + m = x₀ ∧
      ∀ t ∈ Ioo a b, x₀ < (γ t).re + m ∧ (γ t).re + m < x₀ + 1
  have hK_fin : Set.Finite {k : ℤ | ∃ t : ℝ, (γ t).re = (k : ℝ) + x₀} := by
    refine (hγ.finite_crossings.image fun t ↦ Int.floor ((γ t).re - x₀ + 1 / 2)).subset ?_
    rintro k ⟨t, ht⟩
    let tf : ℝ := Int.fract t
    have htf_re : (γ tf).re = (k : ℝ) + x₀ := by
      have h1 := hγ.re_periodic tf ⌊t⌋
      rw [show tf + (⌊t⌋ : ℝ) = t by dsimp only [tf]; linarith [Int.floor_add_fract t]] at h1
      rw [← h1, ht]
    refine ⟨tf, ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, k, htf_re⟩, ?_⟩
    dsimp only; rw [htf_re, add_sub_cancel_right]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hK_ne : ({k : ℤ | ∃ t : ℝ, (γ t).re = (k : ℝ) + x₀}).Nonempty := by
    rw [vertTorusCrossings_def] at hne; rcases hne with ⟨t, -, k, hk⟩; exact ⟨k, t, hk⟩
  obtain ⟨k_max, hk_max_mem, hk_max⟩ :=
    hK_fin.toFinset.exists_max_image id (hK_fin.toFinset_nonempty.mpr hK_ne)
  obtain ⟨t_max, ht_max⟩ := hK_fin.mem_toFinset.mp hk_max_mem
  have hk_max' : ∀ k : ℤ, (∃ t : ℝ, (γ t).re = (k : ℝ) + x₀) → k ≤ k_max := fun k hk ↦
    hk_max k (hK_fin.mem_toFinset.mpr hk)
  have hexists_exc : ∃ m a b, isExc m a b := by
    obtain ⟨r, hr, u, v, hu, hv, hloc⟩ := hγ.local_segment t_max ⟨k_max, ht_max⟩
    have hmk_pt (w : ℂ) (hw : w ∈ ({u, v} : Set ℂ)) (hwne : w ≠ γ t_max) :
        ∃ t : ℝ, (w = u → (γ t).re < (γ t_max).re) ∧ (w = v → (γ t_max).re < (γ t).re) := by
      have hwn : 0 < ‖w - γ t_max‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
      let δ : ℝ := min (r / (2 * ‖w - γ t_max‖)) (1 / 2)
      have hδp : 0 < δ := lt_min (div_pos hr (mul_pos two_pos hwn)) (by norm_num)
      let z : ℂ := (1 - δ) • γ t_max + δ • w
      have hz_seg : z ∈ segment ℝ u v := by
        have hgt_seg : γ t_max ∈ segment ℝ u v :=
          ((Set.ext_iff.mp hloc (γ t_max)).mp ⟨mem_ball_self hr, mem_range_self t_max⟩).2
        have hw_seg : w ∈ segment ℝ u v := by
          rcases hw with hw' | hw'
          · rw [hw']; exact left_mem_segment ℝ u v
          · rw [hw']; exact right_mem_segment ℝ u v
        exact (convex_segment u v) hgt_seg hw_seg
          (by linarith [min_le_right (r / (2 * ‖w - γ t_max‖)) (1 / 2)]) hδp.le (by ring)
      have hz_ball : z ∈ ball (γ t_max) r := by
        rw [mem_ball, Complex.dist_eq, show z - γ t_max = δ • (w - γ t_max) by
          simp only [z, Complex.real_smul]; apply Complex.ext <;> simp <;> ring,
          norm_smul, Real.norm_of_nonneg hδp.le]
        have hmul : δ * ‖w - γ t_max‖ ≤ r / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hwn.le).trans (by field_simp [hwn.ne']; rfl)
        linarith
      obtain ⟨t, ht⟩ := ((Set.ext_iff.mp hloc z).mpr ⟨hz_ball, hz_seg⟩).2
      refine ⟨t, fun hwu ↦ ?_, fun hwv ↦ ?_⟩
      · rw [ht]; simp only [z, hwu, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
      · rw [ht]; simp only [z, hwv, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
    obtain ⟨t_out0, htout0, -⟩ := hmk_pt u (Or.inl rfl) fun h ↦ hu.ne (congrArg Complex.re h)
    obtain ⟨t_in, -, htin⟩ := hmk_pt v (Or.inr rfl) fun h ↦ hv.ne' (congrArg Complex.re h)
    have hlt_out : (γ t_out0).re < (γ t_max).re := htout0 rfl
    have hgt_in : (γ t_max).re < (γ t_in).re := htin rfl
    let q : ℤ := ⌊t_in - t_out0⌋
    let t_out : ℝ := t_out0 + (q : ℝ)
    have ht_out_lt : t_out < t_in := lt_of_le_of_ne
      (by dsimp only [t_out, q]; linarith [Int.floor_le (t_in - t_out0)]) fun h ↦ by
        have := hγ.re_periodic t_out0 q; rw [show t_out0 + (q : ℝ) = t_in from h] at this; linarith
    have ht_in_lt : t_in < t_out + 1 := by
      dsimp only [t_out, q]; linarith [Int.lt_floor_add_one (t_in - t_out0)]
    let f_re : ℝ → ℝ := fun t ↦ (γ t).re + (-k_max : ℤ)
    have hf_cont : Continuous f_re :=
      (Complex.continuous_re.comp hγ.continuous).add continuous_const
    have hf_out : f_re t_out < x₀ := by
      dsimp only [f_re, t_out]; rw [hγ.re_periodic]; push_cast; linarith
    have hf_in : x₀ < f_re t_in := by dsimp only [f_re]; push_cast; linarith
    have hf_out1 : f_re (t_out + 1) < x₀ := by
      dsimp only [f_re]; rw [show t_out + 1 = t_out + ((1 : ℤ) : ℝ) by norm_num,
        hγ.re_periodic]; exact hf_out
    have hf_lt1 : ∀ t : ℝ, f_re t < x₀ + 1 := fun t ↦ by
      by_contra hge; push Not at hge
      have hex : ∃ s : ℝ, f_re s = x₀ + 1 := by
        rcases le_total t_out t with hle | hle
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hf_cont.continuousOn ⟨by linarith, hge⟩
          exact ⟨s, hs⟩
        · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hle hf_cont.continuousOn ⟨by linarith, hge⟩
          exact ⟨s, hs⟩
      obtain ⟨s, hs⟩ := hex
      have hk1 : k_max + 1 ≤ k_max := hk_max' (k_max + 1) ⟨s, by
        dsimp only [f_re] at hs; push_cast at hs ⊢; linarith⟩
      omega
    obtain ⟨a₀, ha₀_mem, ha₀_re⟩ := intermediate_value_Icc ht_out_lt.le hf_cont.continuousOn
      ⟨hf_out.le, hf_in.le⟩
    obtain ⟨b₀, hb₀_mem, hb₀_re⟩ := intermediate_value_Icc' ht_in_lt.le hf_cont.continuousOn
      ⟨hf_out1.le, hf_in.le⟩
    obtain ⟨a, ha_mem, ha_max⟩ :=
      (isCompact_Icc.inter_right (isClosed_eq hf_cont continuous_const)).exists_isMaxOn
        ⟨a₀, ha₀_mem, ha₀_re⟩ continuous_id.continuousOn
    obtain ⟨b, hb_mem, hb_min⟩ :=
      (isCompact_Icc.inter_right (isClosed_eq hf_cont continuous_const)).exists_isMinOn
        ⟨b₀, hb₀_mem, hb₀_re⟩ continuous_id.continuousOn
    have ha_lt_in : a < t_in := lt_of_le_of_ne ha_mem.1.2 fun h ↦ hf_in.ne' (h ▸ ha_mem.2)
    have hin_lt_b : t_in < b := lt_of_le_of_ne hb_mem.1.1 fun h ↦ hf_in.ne (h ▸ hb_mem.2.symm)
    have ha_gt_out : t_out < a := lt_of_le_of_ne ha_mem.1.1 fun h ↦ hf_out.ne (h ▸ ha_mem.2)
    have hb_lt_out1 : b < t_out + 1 := lt_of_le_of_ne hb_mem.1.2 fun h ↦ hf_out1.ne (h ▸ hb_mem.2)
    refine ⟨-k_max, a, b, ha_lt_in.trans hin_lt_b, by linarith, ha_mem.2, hb_mem.2, fun t ht ↦ ?_⟩
    refine ⟨?_, hf_lt1 t⟩
    by_contra hle; push Not at hle
    rcases le_or_gt t t_in with ht1 | ht1
    · obtain ⟨s, hs, hsre⟩ := intermediate_value_Icc ht1 hf_cont.continuousOn ⟨hle, hf_in.le⟩
      have hle_a : s ≤ a := ha_max ⟨⟨ha_mem.1.1.trans (ht.1.le.trans hs.1), hs.2⟩, hsre⟩
      linarith [ht.1, hs.1]
    · obtain ⟨s, hs, hsre⟩ := intermediate_value_Icc' ht1.le hf_cont.continuousOn ⟨hle, hf_in.le⟩
      have hge_b : b ≤ s := hb_min ⟨⟨hs.1, hs.2.trans (ht.2.le.trans hb_mem.1.2)⟩, hsre⟩
      linarith [ht.2, hs.2]
  let C_set : Set ℝ := vertTorusCrossings x₀ γ
  have hC_fin : C_set.Finite := by simpa [C_set, vertTorusCrossings_def] using hγ.finite_crossings
  let excPairs : Set (ℝ × ℝ) :=
    {p ∈ C_set ×ˢ ((fun t ↦ t + 1) '' C_set ∪ C_set) | ∃ m : ℤ, isExc m p.1 p.2}
  have hexc_fin : excPairs.Finite :=
    (hC_fin.prod ((hC_fin.image _).union hC_fin)).subset fun _ hp ↦ hp.1
  have hexc_ne : excPairs.Nonempty := by
    rcases hexists_exc with ⟨m, a, b, hab, hba1, ha, hb, hin⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := shift_excursion_to_unit hγ hab hba1 ha hb hin
    exact ⟨(a - (⌊a⌋ : ℝ), b - (⌊a⌋ : ℝ)), ⟨h1, h2⟩, m, h3, h4, h5, h6, h7⟩
  obtain ⟨⟨a₀, b₀⟩, hmin_mem, hmin⟩ := hexc_fin.toFinset.exists_min_image
    (fun p : ℝ × ℝ ↦ |(γ p.2).im - (γ p.1).im|) (hexc_fin.toFinset_nonempty.mpr hexc_ne)
  obtain ⟨-, m₀, ha₀b₀, hb₀a₀1, ha₀_re, hb₀_re, hab₀_in⟩ := hexc_fin.mem_toFinset.mp hmin_mem
  have hmin' : ∀ (m : ℤ) (a b : ℝ), isExc m a b →
      |(γ b₀).im - (γ a₀).im| ≤ |(γ b).im - (γ a).im| := by
    intro m a b hex
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, him⟩ :=
      shift_excursion_to_unit hγ hex.1 hex.2.1 hex.2.2.1 hex.2.2.2.1 hex.2.2.2.2
    have hle := hmin (a - (⌊a⌋ : ℝ), b - (⌊a⌋ : ℝ))
      (hexc_fin.mem_toFinset.mpr ⟨⟨h1, h2⟩, m, h3, h4, h5, h6, h7⟩)
    dsimp only at hle; rwa [him] at hle
  -- Construct the Jordan curve `C₀` of the minimizing bigon `(m₀, a₀, b₀)`.
  let pa : ℂ := γ a₀ + (m₀ : ℂ); let pb : ℂ := γ b₀ + (m₀ : ℂ)
  have hpab : pa ≠ pb := fun h ↦ ha₀b₀.ne (hγ.injective (add_right_cancel h))
  let arc₀ : Path pa pb :=
    { toFun := fun s ↦ γ ((1 - (s : ℝ)) * a₀ + (s : ℝ) * b₀) + (m₀ : ℂ)
      continuous_toFun := (hγ.continuous.comp (by fun_prop)).add continuous_const
      source' := by simp [pa]
      target' := by simp [pb] }
  have harc₀_range : range arc₀ = (fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀ := by
    ext z; simp only [mem_range, mem_image, mem_Icc]; constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(1 - (s : ℝ)) * a₀ + (s : ℝ) * b₀,
        ⟨by nlinarith [s.property.1, s.property.2], by nlinarith [s.property.1, s.property.2]⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨⟨(t - a₀) / (b₀ - a₀), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp only [arc₀, Path.coe_mk_mk]; congr 2; field_simp [(sub_pos.mpr ha₀b₀).ne']; ring
  have harc₀_inj : Injective arc₀ := fun s₁ s₂ h ↦ Subtype.ext <| by
    have h1 := hγ.injective (add_right_cancel h); nlinarith
  have hseg₀_re : ∀ z ∈ segment ℝ pa pb, z.re = x₀ := fun z hz ↦ by
    rw [segment_eq_image] at hz; rcases hz with ⟨w, -, rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, pa, pb, Complex.intCast_re]
    rw [ha₀_re, hb₀_re]; ring
  have hJC₀ : IsJordanCurve (((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪ segment ℝ pa pb) := by
    let segP : Path pa pb :=
      { toFun := fun s ↦ (1 - (s : ℝ)) • pa + (s : ℝ) • pb
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hsegP_range : range segP = segment ℝ pa pb := by
      rw [segment_eq_image]; ext z; simp only [mem_range, mem_image, segP, Path.coe_mk_mk]
      exact ⟨by rintro ⟨s, rfl⟩; exact ⟨(s : ℝ), s.property, rfl⟩,
        by rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩⟩
    have hsegP_inj : Injective segP := fun s₁ s₂ h ↦ Subtype.ext <| by
      have hdiff : (((s₁ : ℝ) - (s₂ : ℝ) : ℝ) : ℂ) * (pb - pa) = 0 := by
        simp only [segP, Path.coe_mk_mk, Complex.real_smul] at h
        push_cast at h ⊢; linear_combination h
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
      · exact absurd (sub_eq_zero.mp h0).symm hpab
    rw [← harc₀_range, ← hsegP_range]
    refine isJordanCurve_range_union_range_of_inter_eq_pair harc₀_inj hsegP_inj ?_
    rw [harc₀_range, hsegP_range]
    refine Subset.antisymm ?_ (pair_subset ⟨⟨a₀, ⟨le_rfl, ha₀b₀.le⟩, rfl⟩, left_mem_segment ℝ pa pb⟩
      ⟨⟨b₀, ⟨ha₀b₀.le, le_rfl⟩, rfl⟩, right_mem_segment ℝ pa pb⟩)
    rintro z ⟨⟨t, ht, rfl⟩, hzS⟩
    have hre : (γ t).re + m₀ = x₀ := by simpa [Complex.add_re] using hseg₀_re _ hzS
    by_cases hta : t = a₀
    · exact Or.inl (by subst hta; rfl)
    · by_cases htb : t = b₀
      · exact Or.inr (by subst htb; rfl)
      · exact absurd hre (hab₀_in t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),
          lt_of_le_of_ne ht.2 htb⟩).1.ne'
  set C₀ : Set ℂ := ((fun t ↦ γ t + (m₀ : ℂ)) '' Icc a₀ b₀) ∪ segment ℝ pa pb
  have hC₀_re : ∀ z ∈ C₀, x₀ ≤ z.re ∧ z.re < x₀ + 1 := by
    rintro z (⟨t, ht, rfl⟩ | hzS)
    · rcases eq_or_lt_of_le ht.1 with rfl | h1
      · simp [ha₀_re]
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · simp [hb₀_re]
        · have := hab₀_in t ⟨h1, h2⟩; simp only [Complex.add_re, Complex.intCast_re]
          exact ⟨this.1.le, this.2⟩
    · rw [hseg₀_re z hzS]; exact ⟨le_rfl, by linarith⟩
  obtain ⟨zmax, hzmax_mem, hzmax_max⟩ :=
    hJC₀.isCompact.exists_isMaxOn ⟨pa, Or.inr (left_mem_segment ℝ pa pb)⟩
      Complex.continuous_re.continuousOn
  have hB₀_re : ∀ z ∈ filledHull C₀, x₀ ≤ z.re ∧ z.re < x₀ + 1 := fun z hz ↦ by
    have hsub : filledHull C₀ ⊆ {w : ℂ | x₀ ≤ w.re ∧ w.re ≤ zmax.re} := by
      have hconv : Convex ℝ {w : ℂ | x₀ ≤ w.re ∧ w.re ≤ zmax.re} :=
        (convex_halfSpace_ge Complex.reCLM.isLinear x₀).inter
          (convex_halfSpace_le Complex.reCLM.isLinear zmax.re)
      have hCsub : C₀ ⊆ {w : ℂ | x₀ ≤ w.re ∧ w.re ≤ zmax.re} :=
        fun w hw ↦ ⟨(hC₀_re w hw).1, hzmax_max hw⟩
      refine (filledHull_subset_closedConvexHull ⟨pa, Or.inr (left_mem_segment ℝ pa pb)⟩).trans ?_
      exact closedConvexHull_min hCsub hconv
        ((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le Complex.continuous_re continuous_const))
    exact ⟨(hsub hz).1, lt_of_le_of_lt (hsub hz).2 (hC₀_re zmax hzmax_mem).2⟩
  have hB₀_open_gt : ∀ z ∈ filledHull C₀ \ C₀, x₀ < z.re := fun z hz ↦ by
    refine lt_of_le_of_ne (hB₀_re z hz.1).1 fun hEq ↦ ?_
    obtain ⟨r, hrp, hr⟩ := Metric.isOpen_iff.mp hJC₀.isClosed.isOpen_filledHull_sdiff z hz
    have hmem : z - ((r / 2 : ℝ) : ℂ) ∈ filledHull C₀ :=
      (hr (by rw [mem_ball, Complex.dist_eq]; simp [abs_of_pos hrp]; linarith)).1
    have := (hB₀_re _ hmem).1; simp at this; linarith
  have hB₀_disj : ∀ (m : ℤ) (t : ℝ), (m ≠ m₀ ∨ t ∉ Icc a₀ b₀) → γ t + (m : ℂ) ∉ filledHull C₀ := by
    intro m t hmt hmem
    have hnot_arc : ∀ s : ℝ, (m ≠ m₀ ∨ s ∉ Icc a₀ b₀) →
        γ s + (m : ℂ) ∉ (fun u ↦ γ u + (m₀ : ℂ)) '' Icc a₀ b₀ := by
      rintro s hs ⟨u, hu, hEq⟩
      by_cases hmm : m = m₀
      · subst hmm
        exact (hs.resolve_left (not_not.mpr rfl)) (hγ.injective (add_right_cancel hEq) ▸ hu)
      · refine hγ.disjoint_shift (m₀ - m) (sub_ne_zero.mpr (Ne.symm hmm)) u s ?_
        push_cast; linear_combination hEq
    have hnot_int : ∀ s : ℝ, (m ≠ m₀ ∨ s ∉ Icc a₀ b₀) → γ s + (m : ℂ) ∉ filledHull C₀ \ C₀ := by
      intro s hs hint
      obtain ⟨M_B, hM_B⟩ := isBounded_iff_forall_norm_le.mp
        (isBounded_filledHull.mpr hJC₀.isCompact.isBounded)
      let N_out : ℤ := Nat.ceil (M_B + |(γ s).im| + 2)
      have hN_ge : M_B + |(γ s).im| + 2 ≤ (N_out : ℝ) := by exact_mod_cast Nat.le_ceil _
      have hN_pos : (0 : ℝ) < (N_out : ℝ) := by
        have hMB : 0 ≤ M_B := (norm_nonneg _).trans (hM_B _ hint.1)
        linarith [abs_nonneg (γ s).im]
      have hout_pos : γ (s + (N_out : ℝ)) + (m : ℂ) ∉ filledHull C₀ := fun h ↦ by
        have hle := (Complex.abs_im_le_norm _).trans (hM_B _ h)
        simp only [Complex.add_im, Complex.intCast_im, add_zero, hγ.im_add_int] at hle
        linarith [(abs_le.mp hle).1, le_abs_self (γ s).im, neg_le_abs (γ s).im]
      have hout_neg : γ (s - (N_out : ℝ)) + (m : ℂ) ∉ filledHull C₀ := fun h ↦ by
        have hle := (Complex.abs_im_le_norm _).trans (hM_B _ h)
        have him : (γ (s - (N_out : ℝ))).im = (γ s).im + (N_out : ℝ) := by
          have := hγ.im_add_int s (-N_out)
          rw [show s + ((-N_out : ℤ) : ℝ) = s - (N_out : ℝ) by push_cast; ring] at this
          push_cast at this; linarith
        simp only [Complex.add_im, Complex.intCast_im, add_zero, him] at hle
        linarith [(abs_le.mp hle).2, le_abs_self (γ s).im, neg_le_abs (γ s).im]
      let g : ℝ → ℂ := fun u ↦ γ u + (m : ℂ)
      have hg_cont : Continuous g := hγ.continuous.add continuous_const
      have hhit_L := exists_hit_jordan_on_Icc hJC₀ hg_cont (by linarith : s - (N_out : ℝ) ≤ s)
        (Or.inr hint) (Or.inl hout_neg)
      have hhit_R := exists_hit_jordan_on_Icc hJC₀ hg_cont (by linarith : s ≤ s + (N_out : ℝ))
        (Or.inl hint) (Or.inr hout_pos)
      obtain ⟨a₁, ha₁_mem, ha₁_max⟩ :=
        (isCompact_Icc.inter_right (hJC₀.isClosed.preimage hg_cont)).exists_isMaxOn
          hhit_L continuous_id.continuousOn
      obtain ⟨b₁, hb₁_mem, hb₁_min⟩ :=
        (isCompact_Icc.inter_right (hJC₀.isClosed.preimage hg_cont)).exists_isMinOn
          hhit_R continuous_id.continuousOn
      have ha₁_lt : a₁ < s := lt_of_le_of_ne ha₁_mem.1.2 fun h ↦ hint.2 (h ▸ ha₁_mem.2)
      have hs_lt_b₁ : s < b₁ := lt_of_le_of_ne hb₁_mem.1.1 fun h ↦ hint.2 (h.symm ▸ hb₁_mem.2)
      have hIoo_in : ∀ u ∈ Ioo a₁ b₁, g u ∈ filledHull C₀ \ C₀ := fun u hu ↦ by
        have hnoC : ∀ v ∈ Ioo a₁ b₁, g v ∉ C₀ := fun v hv hvC ↦ by
          rcases le_or_gt v s with h1 | h1
          · exact not_le_of_gt hv.1 (ha₁_max ⟨⟨ha₁_mem.1.1.trans hv.1.le, h1⟩, hvC⟩)
          · exact not_le_of_gt hv.2 (hb₁_min ⟨⟨h1.le, hv.2.le.trans hb₁_mem.1.2⟩, hvC⟩)
        have hsub : g '' Ioo a₁ b₁ ⊆ (filledHull C₀ \ C₀) ∪ (filledHull C₀)ᶜ := by
          rintro _ ⟨v, hv, rfl⟩
          exact if h1 : g v ∈ filledHull C₀ then Or.inl ⟨h1, hnoC v hv⟩ else Or.inr h1
        rcases (isPreconnected_Ioo.image g hg_cont.continuousOn).subset_or_subset
          hJC₀.isClosed.isOpen_filledHull_sdiff hJC₀.isClosed.isClosed_filledHull.isOpen_compl
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1) hsub with hL | hR
        · exact hL ⟨u, hu, rfl⟩
        · exact absurd hint.1 (hR ⟨s, ⟨ha₁_lt, hs_lt_b₁⟩, rfl⟩)
      have hnot_Icc : ∀ u ∈ Icc a₁ b₁, m ≠ m₀ ∨ u ∉ Icc a₀ b₀ := fun u hu ↦ by
        by_cases hmm : m = m₀
        · right; intro hu0
          have hs_not0 : s ∉ Icc a₀ b₀ := hs.resolve_left (not_not.mpr hmm)
          have hdisj : Disjoint (Ioo a₁ b₁) (Icc a₀ b₀) := Set.disjoint_left.mpr fun v hv hv0 ↦
            (hIoo_in v hv).2 (Or.inl ⟨v, hv0, by subst hmm; rfl⟩)
          by_cases hs_lt_a0 : s < a₀
          · have hb₁_lt_a0 : b₁ < a₀ := by
              have hle : b₁ ≤ a₀ := le_of_not_gt fun hgt ↦
                Set.disjoint_left.mp hdisj ⟨ha₁_lt.trans hs_lt_a0, hgt⟩ ⟨le_rfl, ha₀b₀.le⟩
              refine lt_of_le_of_ne hle fun hEq ↦ ?_
              obtain ⟨r, hrp, u₀, v₀, hu₀, hv₀, hloc⟩ :=
                hγ.local_segment a₀ ⟨-m₀, by push_cast; linarith⟩
              obtain ⟨εs, hεsp, hstub⟩ := exists_vertTorus_left_stub_left hγ ha₀b₀ (by linarith)
                (fun w hw ↦ by linarith [(hab₀_in w hw).1]) hrp hu₀ hv₀ hloc
              obtain ⟨t_ε, -, -, -, -, ht_lt, -, ht_Ico, -⟩ :=
                hstub (εs / 2) ⟨half_pos hεsp, half_lt_self hεsp⟩
              let w : ℝ := max (a₁ + a₀) (t_ε + a₀) / 2
              have hw_mem : w ∈ Ioo a₁ b₁ := by
                rw [hEq]; dsimp only [w]
                have hlt1 : a₁ + a₀ < a₀ + a₀ := by linarith [ha₁_lt.trans hs_lt_a0]
                have hlt2 : t_ε + a₀ < a₀ + a₀ := by linarith
                exact ⟨by linarith [le_max_left (a₁ + a₀) (t_ε + a₀), ha₁_lt.trans hs_lt_a0],
                       by linarith [max_lt hlt1 hlt2]⟩
              have hw_Ico : w ∈ Ico t_ε a₀ :=
                ⟨by dsimp only [w]; linarith [le_max_right (a₁ + a₀) (t_ε + a₀), ht_lt],
                 by simpa [hEq] using hw_mem.2⟩
              have hlt := (ht_Ico w hw_Ico).2.2
              have hgt := hB₀_open_gt (g w) (hIoo_in w hw_mem)
              simp only [g, hmm, Complex.add_re, Complex.intCast_re] at hgt; linarith
            linarith [hu.2, hu0.1]
          · push Not at hs_lt_a0
            have hb0_lt_s : b₀ < s := lt_of_not_ge fun h ↦ hs_not0 ⟨hs_lt_a0, h⟩
            have hb0_lt_a₁ : b₀ < a₁ := by
              have hge : b₀ ≤ a₁ := le_of_not_gt fun hlt ↦
                Set.disjoint_left.mp hdisj ⟨hlt, hb0_lt_s.trans hs_lt_b₁⟩ ⟨ha₀b₀.le, le_rfl⟩
              refine lt_of_le_of_ne hge fun hEq ↦ ?_
              obtain ⟨r, hrp, u₀, v₀, hu₀, hv₀, hloc⟩ :=
                hγ.local_segment b₀ ⟨-m₀, by push_cast; linarith⟩
              obtain ⟨εs, hεsp, hstub⟩ := exists_vertTorus_left_stub_right hγ ha₀b₀ (by linarith)
                (fun w hw ↦ by linarith [(hab₀_in w hw).1]) hrp hu₀ hv₀ hloc
              obtain ⟨t_ε, -, -, -, -, ht_gt, -, ht_Ioc, -⟩ :=
                hstub (εs / 2) ⟨half_pos hεsp, half_lt_self hεsp⟩
              let w : ℝ := min (b₀ + b₁) (b₀ + t_ε) / 2
              have hw_mem : w ∈ Ioo a₁ b₁ := by
                rw [← hEq]; dsimp only [w]
                have hlt1 : b₀ + b₀ < b₀ + b₁ := by linarith [hb0_lt_s.trans hs_lt_b₁]
                have hlt2 : b₀ + b₀ < b₀ + t_ε := by linarith
                exact ⟨by linarith [lt_min hlt1 hlt2],
                       by linarith [min_le_left (b₀ + b₁) (b₀ + t_ε), hb0_lt_s.trans hs_lt_b₁]⟩
              have hw_Ioc : w ∈ Ioc b₀ t_ε :=
                ⟨by simpa [← hEq] using hw_mem.1,
                 by dsimp only [w]; linarith [min_le_right (b₀ + b₁) (b₀ + t_ε), ht_gt]⟩
              have hlt := (ht_Ioc w hw_Ioc).2.2
              have hgt := hB₀_open_gt (g w) (hIoo_in w hw_mem)
              simp only [g, hmm, Complex.add_re, Complex.intCast_re] at hgt; linarith
            linarith [hu.1, hu0.2]
        · exact Or.inl hmm
      have ha₁_seg : g a₁ ∈ segment ℝ pa pb :=
        ha₁_mem.2.resolve_left (hnot_arc a₁ (hnot_Icc a₁ ⟨le_rfl, (ha₁_lt.trans hs_lt_b₁).le⟩))
      have hb₁_seg : g b₁ ∈ segment ℝ pa pb :=
        hb₁_mem.2.resolve_left (hnot_arc b₁ (hnot_Icc b₁ ⟨(ha₁_lt.trans hs_lt_b₁).le, le_rfl⟩))
      have ha₁_re : (γ a₁).re + m = x₀ := by simpa [g, Complex.add_re] using hseg₀_re _ ha₁_seg
      have hb₁_re : (γ b₁).re + m = x₀ := by simpa [g, Complex.add_re] using hseg₀_re _ hb₁_seg
      have hb₁_lt_a₁1 : b₁ < a₁ + 1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with _ | hlt
        · obtain ⟨r, hrp, u, v, hu, hv, hloc⟩ := hγ.local_segment a₁ ⟨-m, by push_cast; linarith⟩
          obtain ⟨εs, hεsp, hstub⟩ := exists_vertTorus_left_stub_left hγ (ha₁_lt.trans hs_lt_b₁)
            (by linarith) (fun w hw ↦ by
              have := hB₀_open_gt (g w) (hIoo_in w hw); simp [g] at this; linarith)
            hrp hu hv hloc
          obtain ⟨t_ε, -, -, htε_re, -, htε_lt, htε_gap, -⟩ :=
            hstub (εs / 2) ⟨half_pos hεsp, half_lt_self hεsp⟩
          have hgt := hB₀_open_gt (g (t_ε + 1)) (hIoo_in (t_ε + 1) ⟨by linarith, by linarith⟩)
          have hre_sh : (γ (t_ε + 1)).re = (γ t_ε).re := by
            have := hγ.re_periodic t_ε 1; simpa using this
          simp only [g, Complex.add_re, Complex.intCast_re, hre_sh, htε_re] at hgt
          linarith [half_pos hεsp]
        · have hgt := hB₀_open_gt (g (a₁ + 1)) (hIoo_in (a₁ + 1) ⟨by linarith, hlt⟩)
          have hre_sh : (γ (a₁ + 1)).re = (γ a₁).re := by
            have := hγ.re_periodic a₁ 1; simpa using this
          simp only [g, Complex.add_re, Complex.intCast_re, hre_sh] at hgt; linarith
      have hex₁ : isExc m a₁ b₁ := ⟨ha₁_lt.trans hs_lt_b₁, hb₁_lt_a₁1, ha₁_re, hb₁_re, fun u hu ↦
        ⟨by simpa [g] using hB₀_open_gt (g u) (hIoo_in u hu),
         by simpa [g] using (hB₀_re (g u) (hIoo_in u hu).1).2⟩⟩
      have hne_end : g a₁ ≠ pa ∧ g a₁ ≠ pb ∧ g b₁ ≠ pa ∧ g b₁ ≠ pb :=
        ⟨fun h ↦ hnot_arc a₁ (hnot_Icc a₁ ⟨le_rfl, hex₁.1.le⟩) ⟨a₀, ⟨le_rfl, ha₀b₀.le⟩, h.symm⟩,
         fun h ↦ hnot_arc a₁ (hnot_Icc a₁ ⟨le_rfl, hex₁.1.le⟩) ⟨b₀, ⟨ha₀b₀.le, le_rfl⟩, h.symm⟩,
         fun h ↦ hnot_arc b₁ (hnot_Icc b₁ ⟨hex₁.1.le, le_rfl⟩) ⟨a₀, ⟨le_rfl, ha₀b₀.le⟩, h.symm⟩,
         fun h ↦ hnot_arc b₁ (hnot_Icc b₁ ⟨hex₁.1.le, le_rfl⟩) ⟨b₀, ⟨ha₀b₀.le, le_rfl⟩, h.symm⟩⟩
      have hstrict : |(γ b₁).im - (γ a₁).im| < |(γ b₀).im - (γ a₀).im| := by
        rw [segment_eq_image] at ha₁_seg hb₁_seg
        rcases ha₁_seg with ⟨wa, hwa, hwaEq⟩; rcases hb₁_seg with ⟨wb, hwb, hwbEq⟩
        have hwa_Ioo : 0 < wa ∧ wa < 1 :=
          ⟨lt_of_le_of_ne hwa.1 fun h ↦ hne_end.1 (by simpa [← h] using hwaEq.symm),
           lt_of_le_of_ne hwa.2 fun h ↦ hne_end.2.1 (by simpa [h] using hwaEq.symm)⟩
        have hwb_Ioo : 0 < wb ∧ wb < 1 :=
          ⟨lt_of_le_of_ne hwb.1 fun h ↦ hne_end.2.2.1 (by simpa [← h] using hwbEq.symm),
           lt_of_le_of_ne hwb.2 fun h ↦ hne_end.2.2.2 (by simpa [h] using hwbEq.symm)⟩
        have him_diff : (γ b₁).im - (γ a₁).im = (wb - wa) * ((γ b₀).im - (γ a₀).im) := by
          have ea := congrArg Complex.im hwaEq; have eb := congrArg Complex.im hwbEq
          simp only [g, pa, pb, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.intCast_im] at ea eb
          linarith
        have habs_lt1 : |wb - wa| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hpos_im : 0 < |(γ b₀).im - (γ a₀).im| := abs_pos.mpr fun h ↦ hpab <|
          Complex.ext (by simp [pa, pb, ha₀_re, hb₀_re]) (by simp [pa, pb]; linarith)
        rw [him_diff, abs_mul]; nlinarith
      exact not_lt_of_ge (hmin' m a₁ b₁ hex₁) hstrict
    by_cases hC : γ t + (m : ℂ) ∈ C₀
    · have hseg : γ t + (m : ℂ) ∈ segment ℝ pa pb := hC.resolve_left (hnot_arc t hmt)
      have hne_pa : γ t + (m : ℂ) ≠ pa := fun h ↦ hnot_arc t hmt ⟨a₀, ⟨le_rfl, ha₀b₀.le⟩, h.symm⟩
      have hne_pb : γ t + (m : ℂ) ≠ pb := fun h ↦ hnot_arc t hmt ⟨b₀, ⟨ha₀b₀.le, le_rfl⟩, h.symm⟩
      have hre : (γ t).re + m = x₀ := by simpa [Complex.add_re] using hseg₀_re _ hseg
      obtain ⟨r, hrp, u, v, hu, hv, hloc⟩ := hγ.local_segment t ⟨-m, by push_cast; linarith⟩
      let p : ℂ := γ t + (m : ℂ)
      have harc_cl : IsClosed ((fun u ↦ γ u + (m₀ : ℂ)) '' Icc a₀ b₀) :=
        (isCompact_Icc.image (hγ.continuous.add continuous_const)).isClosed
      obtain ⟨r₁, hr₁p, hr₁⟩ := Metric.isOpen_iff.mp harc_cl.isOpen_compl p (hnot_arc t hmt)
      let r₂ : ℝ := min (min r r₁) (min (dist p pa) (dist p pb))
      have hr₂p : 0 < r₂ := lt_min (lt_min hrp hr₁p)
        (lt_min (dist_pos.mpr hne_pa) (dist_pos.mpr hne_pb))
      have hloc_C₀ : ball p r₂ ∩ C₀ = ball p r₂ ∩ {z : ℂ | z.re = x₀} := by
        ext w; simp only [mem_inter_iff]; constructor
        · rintro ⟨hwB, hArc | hSeg⟩
          · exact absurd hArc
              (hr₁ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hwB))
          · exact ⟨hwB, hseg₀_re w hSeg⟩
        · rintro ⟨hwB, hwre⟩
          refine ⟨hwB, Or.inr ?_⟩
          have hw_im : min pa.im pb.im ≤ w.im ∧ w.im ≤ max pa.im pb.im := by
            have hda : dist w p < dist p pa :=
              lt_of_lt_of_le (mem_ball.mp hwB) ((min_le_right _ _).trans (min_le_left _ _))
            have hdb : dist w p < dist p pb :=
              lt_of_lt_of_le (mem_ball.mp hwB) ((min_le_right _ _).trans (min_le_right _ _))
            have hdist_vert (q : ℂ) (hqre : q.re = x₀) : dist p q = |p.im - q.im| := by
              rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
              have hre0 : (p - q).re = 0 := by simp [p, hre, hqre]
              rw [hre0, mul_zero, zero_add, ← sq, Real.sqrt_sq_eq_abs]; simp
            have hdpa : dist p pa = |p.im - pa.im| := hdist_vert pa (by simp [pa, ha₀_re])
            have hdpb : dist p pb = |p.im - pb.im| := hdist_vert pb (by simp [pb, hb₀_re])
            have hdw : |w.im - p.im| ≤ dist w p := by
              simpa [Complex.dist_eq] using Complex.abs_im_le_norm (w - p)
            rw [segment_eq_image] at hseg; rcases hseg with ⟨c, hc, hcEq⟩
            have hp_im : p.im = (1 - c) * pa.im + c * pb.im := by
              simpa [p, Complex.real_smul] using (congrArg Complex.im hcEq).symm
            rcases le_or_gt pa.im pb.im with hle | hlt
            · rw [min_eq_left hle, max_eq_right hle]
              rw [hdpa, abs_of_nonneg (by nlinarith only [hp_im, hc.1, hc.2, hle])] at hda
              rw [hdpb, abs_of_nonpos (by nlinarith only [hp_im, hc.1, hc.2, hle])] at hdb
              exact ⟨by linarith [(abs_le.mp hdw).1], by linarith [(abs_le.mp hdw).2]⟩
            · rw [min_eq_right hlt.le, max_eq_left hlt.le]
              rw [hdpa, abs_of_nonpos (by nlinarith only [hp_im, hc.1, hc.2, hlt])] at hda
              rw [hdpb, abs_of_nonneg (by nlinarith only [hp_im, hc.1, hc.2, hlt])] at hdb
              exact ⟨by linarith [(abs_le.mp hdw).1], by linarith [(abs_le.mp hdw).2]⟩
          rw [segment_eq_image]
          have hne_im : pb.im - pa.im ≠ 0 := fun h ↦ hpab <|
            Complex.ext (by simp [pa, pb, ha₀_re, hb₀_re]) (by linarith)
          refine ⟨(w.im - pa.im) / (pb.im - pa.im), ?_, Complex.ext ?_ ?_⟩
          · rcases le_or_gt pa.im pb.im with hle | hlt
            · rw [min_eq_left hle, max_eq_right hle] at hw_im
              have hpos_im : 0 < pb.im - pa.im := sub_pos.mpr
                (lt_of_le_of_ne hle (sub_ne_zero.mp hne_im).symm)
              exact ⟨div_nonneg (by linarith) hpos_im.le, (div_le_one hpos_im).mpr (by linarith)⟩
            · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hw_im
              have hneg_im : pb.im - pa.im < 0 := sub_neg.mpr hlt
              exact ⟨div_nonneg_of_nonpos (by linarith) hneg_im.le,
                (div_le_iff_of_neg hneg_im).mpr (by linarith)⟩
          · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, pa, pb, Complex.intCast_re, ha₀_re, hb₀_re]
            rw [hwre]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero]; field_simp [hne_im]; ring
      have hvn : 0 < ‖v - γ t‖ := norm_pos_iff.mpr fun h ↦
        (sub_pos.mpr hv).ne' (by simpa using congrArg Complex.re h)
      let δ : ℝ := min (r₂ / (2 * ‖v - γ t‖)) (1 / 2)
      have hδp : 0 < δ := lt_min (div_pos hr₂p (mul_pos two_pos hvn)) (by norm_num)
      let z_r : ℂ := (1 - δ) • γ t + δ • v
      have hzr_seg : z_r ∈ segment ℝ u v := (convex_segment u v)
        ((Set.ext_iff.mp hloc (γ t)).mp ⟨mem_ball_self hrp, mem_range_self t⟩).2
        (right_mem_segment ℝ u v) (by linarith [min_le_right (r₂ / (2 * ‖v - γ t‖)) (1 / 2)])
        hδp.le (by ring)
      have hzr_dist : dist z_r (γ t) < r₂ := by
        rw [Complex.dist_eq, show z_r - γ t = δ • (v - γ t) by
          simp only [z_r, Complex.real_smul]; apply Complex.ext <;> simp <;> ring,
          norm_smul, Real.norm_of_nonneg hδp.le]
        have hmul : δ * ‖v - γ t‖ ≤ r₂ / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hvn.le).trans (by field_simp [hvn.ne']; rfl)
        linarith
      obtain ⟨s, hs⟩ := ((Set.ext_iff.mp hloc z_r).mpr
        ⟨mem_ball.mpr (lt_of_lt_of_le hzr_dist ((min_le_left _ _).trans (min_le_left _ _))),
         hzr_seg⟩).2
      have hzr_re : x₀ < (γ s + (m : ℂ)).re := by
        rw [hs]; simp only [z_r, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.intCast_re]; nlinarith
      have hleft_out : p - ((r₂ / 2 : ℝ) : ℂ) ∉ filledHull C₀ := fun h ↦ by
        have := (hB₀_re _ h).1; simp [p, hre] at this; linarith
      have hright_in : p + ((r₂ / 2 : ℝ) : ℂ) ∈ filledHull C₀ := by
        have hsep := hJC₀.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line
          (p := p) (v := Complex.I) (a := p + ((r₂ / 2 : ℝ) : ℂ)) (b := p - ((r₂ / 2 : ℝ) : ℂ))
          (r := r₂)
          (fun z hz ↦ by
            have h1 := Set.ext_iff.mp hloc_C₀ z
            simp only [mem_inter_iff, mem_ofPred_eq, hz, true_and] at h1
            rw [h1]; simp [p, hre, sub_eq_zero])
          (by rw [mem_ball, Complex.dist_eq]; simp [abs_of_pos hr₂p]; linarith)
          (by rw [mem_ball, Complex.dist_eq]; simp [abs_of_pos hr₂p]; linarith)
          (by simp; linarith) (by simp; linarith)
        exact hsep.mpr hleft_out
      have hgs_ball : γ s + (m : ℂ) ∈ ball p r₂ := by
        rw [mem_ball, Complex.dist_eq, show γ s + (m : ℂ) - p = γ s - γ t by dsimp only [p]; ring]
        simpa [Complex.dist_eq, hs] using hzr_dist
      have hgs_in : γ s + (m : ℂ) ∈ filledHull C₀ \ C₀ := by
        have hrh_disj : Disjoint (ball p r₂ ∩ {w : ℂ | x₀ < w.re}) C₀ :=
          Set.disjoint_left.mpr fun w ⟨hwB, hwgt⟩ hwC ↦
            hwgt.ne' ((Set.ext_iff.mp hloc_C₀ w).mp ⟨hwB, hwC⟩).2
        have hrh_sub : ball p r₂ ∩ {w : ℂ | x₀ < w.re} ⊆
            (filledHull C₀ \ C₀) ∪ (filledHull C₀)ᶜ := fun w hw ↦
          if h1 : w ∈ filledHull C₀ then Or.inl ⟨h1, Set.disjoint_left.mp hrh_disj hw⟩
          else Or.inr h1
        have hrh_conn : IsPreconnected (ball p r₂ ∩ {w : ℂ | x₀ < w.re}) :=
          ((convex_ball p r₂).inter (convex_halfSpace_gt Complex.reCLM.isLinear x₀)).isPreconnected
        rcases hrh_conn.subset_or_subset
          hJC₀.isClosed.isOpen_filledHull_sdiff hJC₀.isClosed.isClosed_filledHull.isOpen_compl
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1) hrh_sub with hL | hR
        · exact hL ⟨hgs_ball, hzr_re⟩
        · exact absurd hright_in (hR ⟨by
            rw [mem_ball, Complex.dist_eq]; simp [abs_of_pos hr₂p]; linarith,
            by simp [p, hre]; linarith⟩)
      have hs_not : m ≠ m₀ ∨ s ∉ Icc a₀ b₀ := by
        by_cases hmm : m = m₀
        · right; intro hs0; exact hgs_in.2 (Or.inl ⟨s, hs0, by subst hmm; rfl⟩)
        · exact Or.inl hmm
      exact hnot_int s hs_not hgs_in
    · exact hnot_int t hmt ⟨hmem, hC⟩
  -- Deduce `|pb.im - pa.im| < 1` and disjointness of `filledHull C₀` from all nonzero `ℤ²`-shifts.
  have him_lt1 : |pb.im - pa.im| < 1 := by
    by_contra hge; push Not at hge
    have hmem_seg (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (t' : ℝ) (ht' : t' ∉ Icc a₀ b₀)
        (hre' : (γ t' + (m₀ : ℂ)).re = x₀)
        (him' : (γ t' + (m₀ : ℂ)).im = (1 - c) * pa.im + c * pb.im) : False := by
      refine hB₀_disj m₀ t' (Or.inr ht') (subset_filledHull (Or.inr ?_))
      rw [segment_eq_image]; refine ⟨c, hc, Complex.ext ?_ ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, pa, pb, Complex.intCast_re, ha₀_re, hb₀_re, hre']
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, him']
    rcases le_or_gt pa.im pb.im with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hge
      have hpos : 0 < pb.im - pa.im := by linarith
      have hEq : γ (a₀ - 1) + (m₀ : ℂ) = pa + Complex.I := by
        have := hγ.add_int a₀ (-1); push_cast at this; dsimp only [pa]; linear_combination this
      exact hmem_seg (1 / (pb.im - pa.im)) ⟨by positivity, (div_le_one hpos).mpr hge⟩ (a₀ - 1)
        (fun h ↦ by linarith [h.1]) (by rw [hEq]; simp [pa, ha₀_re])
        (by rw [hEq]; simp only [Complex.add_im, Complex.I_im]; field_simp [hpos.ne']; ring)
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hge
      have hpos : 0 < pa.im - pb.im := by linarith
      have hEq : γ (b₀ - 1) + (m₀ : ℂ) = pb + Complex.I := by
        have := hγ.add_int b₀ (-1); push_cast at this; dsimp only [pb]; linear_combination this
      exact hmem_seg (1 - 1 / (pa.im - pb.im))
        ⟨by linarith [(div_le_one hpos).mpr (by linarith : (1 : ℝ) ≤ pa.im - pb.im)],
         by linarith [div_pos zero_lt_one hpos]⟩
        (b₀ - 1) (fun h ↦ by linarith [h.1, hb₀a₀1]) (by rw [hEq]; simp [pb, hb₀_re])
        (by rw [hEq]; simp only [Complex.add_im, Complex.I_im]; field_simp [hpos.ne']; ring)
  have hB₀_disj_lat : ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      Disjoint (filledHull C₀) ((fun z ↦ z + (m : ℂ) + (n : ℂ) * Complex.I) '' filledHull C₀) := by
    intro m n hmn
    by_cases hm0 : m = 0
    · subst hm0; have hn0 : n ≠ 0 := hmn.resolve_left (not_not.mpr rfl)
      have hC_disj : ∀ (k : ℤ), k ≠ 0 → ∀ z ∈ C₀, z + (k : ℂ) * Complex.I ∉ filledHull C₀ := by
        intro k hk0
        rintro z (⟨t, ht, rfl⟩ | hzS) hmem
        · have hEq : γ t + (m₀ : ℂ) + (k : ℂ) * Complex.I = γ (t - (k : ℝ)) + (m₀ : ℂ) := by
            have := hγ.add_int t (-k); push_cast at this; linear_combination -this
          rw [hEq] at hmem
          refine hB₀_disj m₀ (t - (k : ℝ)) (Or.inr fun h ↦ ?_) hmem
          rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            linarith [ht.1, h.2, hb₀a₀1]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            linarith [ht.2, h.1, hb₀a₀1]
        · have hre : (z + (k : ℂ) * Complex.I).re = x₀ := by
            simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.I_re, mul_zero,
              Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero]; exact hseg₀_re z hzS
          have hC' : z + (k : ℂ) * Complex.I ∈ C₀ :=
            by_contra fun hnot ↦ (hB₀_open_gt _ ⟨hmem, hnot⟩).ne' hre
          have hS' : z + (k : ℂ) * Complex.I ∈ segment ℝ pa pb := by
            rcases hC' with ⟨t, ht, hEq⟩ | hS'
            · have h1 : (γ t).re + m₀ = x₀ := by
                have := congrArg Complex.re hEq; simpa [hre] using this
              rcases eq_or_lt_of_le ht.1 with rfl | hgt
              · rw [← hEq]; exact left_mem_segment ℝ pa pb
              · rcases eq_or_lt_of_le ht.2 with rfl | hlt
                · rw [← hEq]; exact right_mem_segment ℝ pa pb
                · exact absurd h1 (hab₀_in t ⟨hgt, hlt⟩).1.ne'
            · exact hS'
          rw [segment_eq_image] at hzS hS'
          rcases hzS with ⟨w₁, hw₁, rfl⟩; rcases hS' with ⟨w₂, hw₂, hEq⟩
          have him := congrArg Complex.im hEq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.intCast_re, Complex.I_im,
            Complex.intCast_im, Complex.I_re, mul_one, mul_zero, add_zero] at him
          have habs : |(k : ℝ)| ≤ |pb.im - pa.im| := by
            have h3 : (k : ℝ) = (w₂ - w₁) * (pb.im - pa.im) := by linarith
            rw [h3, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hw₁.2, hw₂.1], by linarith [hw₁.1, hw₂.2]⟩)
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          linarith
      refine Set.disjoint_left.mpr fun z hz1 ⟨w, hw, hEq⟩ ↦ ?_
      simp only [Int.cast_zero, add_zero] at hEq
      have hz_notC : z ∉ C₀ := fun hzC ↦ by
        refine hC_disj (-n) (neg_ne_zero.mpr hn0) z hzC ?_
        have : z + ((-n : ℤ) : ℂ) * Complex.I = w := by push_cast; linear_combination -hEq
        rwa [this]
      have hshift_jc : IsJordanCurve ((fun u ↦ u + (n : ℂ) * Complex.I) '' C₀) :=
        hJC₀.image_homeomorph (Homeomorph.addRight ((n : ℂ) * Complex.I))
      have hshift_fh : filledHull ((fun u ↦ u + (n : ℂ) * Complex.I) '' C₀) =
          (fun u ↦ u + (n : ℂ) * Complex.I) '' filledHull C₀ :=
        (homeomorph_image_filledHull_of_jordanCurve (Homeomorph.addRight _) hJC₀).symm
      have hsub : filledHull C₀ \ C₀ ⊆
          (filledHull ((fun u ↦ u + (n : ℂ) * Complex.I) '' C₀) \
            ((fun u ↦ u + (n : ℂ) * Complex.I) '' C₀)) ∪
          (filledHull ((fun u ↦ u + (n : ℂ) * Complex.I) '' C₀))ᶜ := fun u hu ↦
        if h : u ∈ filledHull ((fun u ↦ u + (n : ℂ) * Complex.I) '' C₀)
        then Or.inl ⟨h, fun ⟨v, hv, hvEq⟩ ↦ hC_disj n hn0 v hv (by simpa [hvEq] using hu.1)⟩
        else Or.inr h
      rcases hJC₀.isConnected_filledHull_sdiff.isPreconnected.subset_or_subset
        hshift_jc.isClosed.isOpen_filledHull_sdiff
        hshift_jc.isClosed.isClosed_filledHull.isOpen_compl
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1) hsub with hL | hR
      · have hcl : filledHull C₀ ⊆ filledHull ((fun u ↦ u + (n : ℂ) * Complex.I) '' C₀) := by
          rw [← hJC₀.closure_filledHull_sdiff]
          exact closure_minimal (hL.trans sdiff_subset) hshift_jc.isClosed.isClosed_filledHull
        rcases (hshift_fh ▸ hcl (subset_filledHull (Or.inr (left_mem_segment ℝ pa pb)))) with
          ⟨u, hu, huEq⟩
        exact hC_disj (-n) (neg_ne_zero.mpr hn0) pa (Or.inr (left_mem_segment ℝ pa pb)) <| by
          have : pa + ((-n : ℤ) : ℂ) * Complex.I = u := by push_cast; linear_combination -huEq
          rwa [this]
      · exact hR ⟨hz1, hz_notC⟩ (hshift_fh ▸ ⟨w, hw, hEq⟩)
    · refine Set.disjoint_left.mpr fun z hz1 ⟨w, hw, hEq⟩ ↦ ?_
      have h1 := hB₀_re z hz1; have h2 := hB₀_re w hw
      have hre : z.re = w.re + (m : ℝ) := by
        have := congrArg Complex.re hEq; simpa using this.symm
      rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        linarith
  exact ⟨m₀, a₀, b₀, ha₀b₀, hb₀a₀1, ha₀_re, hb₀_re, hab₀_in, hJC₀, hB₀_re, hB₀_disj, hB₀_disj_lat⟩

end TauCeti
