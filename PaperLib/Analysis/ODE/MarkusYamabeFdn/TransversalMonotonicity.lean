/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow

import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Poincaré–Bendixson Transversal Monotonicity

This module develops planar Poincaré–Bendixson transversal-segment Jordan curve separation
and monotonicity of consecutive crossings for non-periodic two-sided orbits of $C^1$ planar
vector fields, under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`):

* `isPlanarJordanCurve_orbit_segment`
* `transversal_side_dichotomy`, `transversal_endpoint_pos_side`,
  `transversal_endpoint_neg_side`
* `transversalSegment_monotone_of_isTwoSidedODESol`

## References

* Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *Extinction in Reaction
  Network Models*, arXiv:2601.08801 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold NNReal

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
open PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
open PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow

private lemma planarDot_eq (u v : ℝ × ℝ) : planarDot u v = u.1 * v.1 + u.2 * v.2 := rfl

/-- Uniform positive dot-product margin on a thickened transversal segment. -/
lemma closedBall_transversal_pos_margin {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w n : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ p ∈ Metric.closedBall w (δ * ‖n‖), 0 < planarDot (V p) (V w)) :
    ∃ r_w c_dot δ' : ℝ, 0 < r_w ∧ 0 < c_dot ∧ δ < δ' ∧
      ∀ p, (∃ q ∈ Metric.closedBall w (δ' * ‖n‖), dist p q < r_w) →
        c_dot ≤ planarDot (V p) (V w) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ planarDot (V p) (V w)
  have hf_cont : Continuous f :=
    ((continuous_fst.comp hV.continuous).mul continuous_const).add
      ((continuous_snd.comp hV.continuous).mul continuous_const)
  let K : Set (ℝ × ℝ) := Metric.closedBall w (δ * ‖n‖)
  have hK : IsCompact K := isCompact_closedBall w (δ * ‖n‖)
  have hK_ne : K.Nonempty := ⟨w, mem_closedBall_self (mul_nonneg hδ.le (norm_nonneg n))⟩
  obtain ⟨q₀, hq₀K, hq₀_min⟩ := hK.exists_isMinOn hK_ne hf_cont.continuousOn
  have hc_pos : 0 < f q₀ := hpos q₀ hq₀K
  set c_dot := f q₀ / 2
  have hc_dot : 0 < c_dot := half_pos hc_pos
  have hK_le : ∃ r > 0, ∀ q ∈ K, ∀ p ∈ Metric.ball q r, c_dot ≤ f p := by
    have hU_open : IsOpen {p : ℝ × ℝ | c_dot < f p} := isOpen_lt continuous_const hf_cont
    have hKU : K ⊆ {p : ℝ × ℝ | c_dot < f p} := fun q hq ↦
      lt_of_lt_of_le (half_lt_self hc_pos) (hq₀_min hq)
    obtain ⟨r, hr, hr_sub⟩ := hK.exists_thickening_subset_open hU_open hKU
    refine ⟨r, hr, fun q hq p hp ↦ ?_⟩
    have hp_th : p ∈ Metric.thickening r K := Metric.mem_thickening_iff.mpr ⟨q, hq, hp⟩
    exact (hr_sub hp_th).le
  obtain ⟨r_tot, hr_tot, hr_prop⟩ := hK_le
  set r_w := r_tot / 2
  have hr_w : 0 < r_w := half_pos hr_tot
  by_cases hn0 : n = 0
  · refine ⟨r_w, c_dot, δ + 1, hr_w, hc_dot, by linarith, fun p ⟨q, hq, hdp⟩ ↦ ?_⟩
    simp only [hn0, norm_zero, mul_zero, mem_closedBall, dist_le_zero] at hq
    rw [hq] at hdp
    exact hr_prop w (mem_closedBall_self (mul_nonneg hδ.le (norm_nonneg n))) p
      (hdp.trans (half_lt_self hr_tot))
  · have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
    set δ' := δ + r_tot / (4 * ‖n‖)
    have hδ' : δ < δ' := by
      have hpos_term : 0 < r_tot / (4 * ‖n‖) := by positivity
      dsimp only [δ']; linarith
    refine ⟨r_w, c_dot, δ', hr_w, hc_dot, hδ', fun p ⟨q, hq, hdp⟩ ↦ ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hq
    by_cases hqK : ‖q - w‖ ≤ δ * ‖n‖
    · exact hr_prop q (by simpa [K, dist_eq_norm] using hqK) p
        (hdp.trans (half_lt_self hr_tot))
    · have hq_gt : δ * ‖n‖ < ‖q - w‖ := lt_of_not_ge hqK
      have hqw_pos : 0 < ‖q - w‖ := (mul_nonneg hδ.le hn_pos.le).trans_lt hq_gt
      let q_proj : ℝ × ℝ := w + ((δ * ‖n‖) / ‖q - w‖) • (q - w)
      have hq_proj_K : q_proj ∈ K := by
        rw [mem_closedBall, dist_eq_norm]
        simp only [q_proj, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (div_nonneg (mul_nonneg hδ.le hn_pos.le) (norm_nonneg _))]
        rw [div_mul_cancel₀ _ hqw_pos.ne']
      have hdist_proj : dist q q_proj ≤ r_tot / 4 := by
        rw [dist_eq_norm]
        have hdiff : q - q_proj = (1 - (δ * ‖n‖) / ‖q - w‖) • (q - w) := by
          simp only [q_proj, sub_smul, one_smul]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr
          ((div_le_one hqw_pos).mpr hq_gt.le)), sub_mul, one_mul,
          div_mul_cancel₀ _ hqw_pos.ne']
        have : ‖q - w‖ ≤ δ * ‖n‖ + r_tot / 4 := by
          calc ‖q - w‖ ≤ δ' * ‖n‖ := hq
            _ = δ * ‖n‖ + r_tot / 4 := by
                dsimp only [δ']; rw [add_mul]; field_simp [hn_pos.ne']
        linarith
      have hdist_p : dist p q_proj < r_tot := by
        calc dist p q_proj ≤ dist p q + dist q q_proj := dist_triangle p q q_proj
          _ < r_tot / 2 + r_tot / 4 := add_lt_add_of_lt_of_le hdp hdist_proj
          _ < r_tot := by linarith
      exact hr_prop q_proj hq_proj_K p hdist_p

/-- Orthogonal basis decomposition of a planar vector along `v` and its 90°-rotation. -/
lemma ortho_basis_decomp (v p : ℝ × ℝ) (hv : v ≠ 0) :
    let n : ℝ × ℝ := (-v.2, v.1)
    p = (planarDot p n / (v.1 ^ 2 + v.2 ^ 2)) • n +
      (planarDot p v / (v.1 ^ 2 + v.2 ^ 2)) • v := by
  intro n
  have hden : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    intro h; apply hv
    have h1 : v.1 ^ 2 = 0 := by linarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 ^ 2 = 0 := by linarith [sq_nonneg v.1, sq_nonneg v.2]
    ext <;> exact sq_eq_zero_iff.mp (by assumption)
  ext <;> simp only [n, planarDot_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hden] <;> ring

/-- The union of an injective orbit arc `γ([t₁, t₂])` and a non-reintersecting transversal chord
`seg([0, 1])` forms a planar Jordan curve. -/
lemma isPlanarJordanCurve_orbit_segment {γ : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ < t₂) (hγ_cont : Continuous γ) (hinj : Function.Injective γ)
    {w n : ℝ × ℝ} {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≠ s₂)
    (hγ₁ : γ t₁ = w + s₁ • n) (hγ₂ : γ t₂ = w + s₂ • n)
    (hn0 : n ≠ 0)
    (hmiss : ∀ t ∈ Ioo t₁ t₂, ∀ u ∈ Icc (0 : ℝ) 1,
      γ t ≠ (1 - u) • γ t₂ + u • γ t₁) :
    _root_.ODE.IsPlanarJordanCurve
      ((γ '' Icc t₁ t₂) ∪
        ((fun u : ℝ ↦ (1 - u) • γ t₂ + u • γ t₁) '' Icc 0 1)) := by
  let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂ + u • γ t₁
  have hseg_cont : Continuous seg := by fun_prop
  have hneq : γ t₁ ≠ γ t₂ := by
    intro h; apply hs₁₂
    have hsmul : (s₁ - s₂) • n = 0 := by
      have := add_left_cancel (hγ₁.symm.trans (h.trans hγ₂))
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp hsmul with h0 | hn
    · linarith
    · exact (hn0 hn).elim
  have hseg_inj : Function.Injective seg := by
    intro u₁ u₂ hu
    have h1 : (u₁ - u₂) • (γ t₁ - γ t₂) = 0 := by
      have hsub : seg u₁ - seg u₂ = (u₁ - u₂) • (γ t₁ - γ t₂) := by dsimp [seg]; module
      rw [hu, sub_self] at hsub
      exact hsub.symm
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hneq (sub_eq_zero.mp h0)).elim
  let c : ℝ → ℂ := fun t ↦ _root_.ODE.prodComplexEquiv
    (if t ≤ t₂ then γ t else seg (t - t₂))
  have hc_cont : Continuous c := by
    refine _root_.ODE.prodComplexEquiv.continuous.comp ?_
    refine Continuous.if_le hγ_cont (hseg_cont.comp (continuous_id.sub continuous_const))
      continuous_id continuous_const fun t ht ↦ ?_
    simp [seg, ht]
  have hc_closed : c t₁ = c (t₂ + 1) := by
    have hlt : ¬ (t₂ + 1 ≤ t₂) := by linarith
    simp [c, ht₁₂.le, hlt, seg]
  have hc_inj : InjOn c (Ico t₁ (t₂ + 1)) := by
    intro a ha b hb hab
    have hab' := _root_.ODE.prodComplexEquiv.injective hab
    split_ifs at hab' with ha2 hb2 hb2
    · exact hinj hab'
    · have hb_mem : b - t₂ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (lt_of_not_ge hb2), by linarith [hb.2]⟩
      rcases eq_or_lt_of_le ha.1 with rfl | ha_gt
      · have hseg_eq : seg 1 = seg (b - t₂) := by simpa [seg] using hab'
        have := hseg_inj hseg_eq; linarith [hb.2]
      · rcases eq_or_lt_of_le ha2 with ha_eq | ha_lt
        · have hseg_eq : seg 0 = seg (b - t₂) := by simpa [seg, ha_eq] using hab'
          have := hseg_inj hseg_eq; linarith [hb_mem.1]
        · exact (hmiss a ⟨ha_gt, ha_lt⟩ (b - t₂) (Ioo_subset_Icc_self hb_mem) hab').elim
    · have ha_mem : a - t₂ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (lt_of_not_ge ha2), by linarith [ha.2]⟩
      rcases eq_or_lt_of_le hb.1 with rfl | hb_gt
      · have hseg_eq : seg (a - t₂) = seg 1 := by simpa [seg] using hab'
        have := hseg_inj hseg_eq; linarith [ha.2]
      · rcases eq_or_lt_of_le hb2 with hb_eq | hb_lt
        · have hseg_eq : seg (a - t₂) = seg 0 := by simpa [seg, hb_eq] using hab'
          have := hseg_inj hseg_eq; linarith [ha_mem.1]
        · exact (hmiss b ⟨hb_gt, hb_lt⟩ (a - t₂) (Ioo_subset_Icc_self ha_mem) hab'.symm).elim
    · have := hseg_inj hab'; linarith
  have himg : c '' Icc t₁ (t₂ + 1) =
      _root_.ODE.prodComplexEquiv '' ((γ '' Icc t₁ t₂) ∪ (seg '' Icc 0 1)) := by
    ext z
    simp only [mem_image, mem_union]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨if t ≤ t₂ then γ t else seg (t - t₂), ?_, rfl⟩
      split_ifs with ht2
      · exact Or.inl ⟨t, ⟨ht.1, ht2⟩, rfl⟩
      · exact Or.inr ⟨t - t₂, ⟨by linarith [lt_of_not_ge ht2], by linarith [ht.2]⟩, rfl⟩
    · rintro ⟨p, (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩), rfl⟩
      · exact ⟨t, ⟨ht.1, ht.2.trans (by linarith)⟩, by simp [c, ht.2]⟩
      · rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · exact ⟨t₂, ⟨ht₁₂.le, by linarith⟩, by simp [c, seg]⟩
        · exact ⟨t₂ + u, ⟨by linarith, by linarith [hu.2]⟩,
            by simp [c, not_le.mpr (by linarith : t₂ < t₂ + u)]⟩
  rw [_root_.ODE.isPlanarJordanCurve_iff, ← himg]
  exact TauCeti.isJordanCurve_image_Icc (by linarith) hc_cont.continuousOn hc_closed hc_inj

private lemma halfBall_preconnected (p₀ v : ℝ × ℝ) (r : ℝ) (c : ℝ) :
    IsPreconnected {q ∈ Metric.ball p₀ r | c < planarDot (q - p₀) v} := by
  have heq : {q ∈ Metric.ball p₀ r | c < planarDot (q - p₀) v} =
      Metric.ball p₀ r ∩ {q | c < planarDot (q - p₀) v} := by ext; simp
  rw [heq]
  have hconv : Convex ℝ (Metric.ball p₀ r ∩ {q | c < planarDot (q - p₀) v}) := by
    refine (convex_ball p₀ r).inter ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    have hlin : a • x + b • y - p₀ = a • (x - p₀) + b • (y - p₀) := by
      conv_lhs => rw [← one_smul ℝ p₀, ← hab]
      module
    rw [hlin, show planarDot (a • (x - p₀) + b • (y - p₀)) v =
      a * planarDot (x - p₀) v + b * planarDot (y - p₀) v from by
        simp only [planarDot_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring]
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [zero_add] at hab; rw [hab, one_mul, zero_mul, zero_add]; exact hy
    · have hc : a * c + b * c = c := by linear_combination c * hab
      nlinarith [hx, hy, ha, hb, hc]
  exact hconv.isPreconnected

private lemma halfBall_lt_preconnected (p₀ v : ℝ × ℝ) (r : ℝ) (c : ℝ) :
    IsPreconnected {q ∈ Metric.ball p₀ r | planarDot (q - p₀) v < c} := by
  have heq : {q ∈ Metric.ball p₀ r | planarDot (q - p₀) v < c} =
      Metric.ball p₀ r ∩ {q | planarDot (q - p₀) v < c} := by ext; simp
  rw [heq]
  have hconv : Convex ℝ (Metric.ball p₀ r ∩ {q | planarDot (q - p₀) v < c}) := by
    refine (convex_ball p₀ r).inter ?_
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq] at hx hy ⊢
    have hlin : a • x + b • y - p₀ = a • (x - p₀) + b • (y - p₀) := by
      conv_lhs => rw [← one_smul ℝ p₀, ← hab]
      module
    rw [hlin, show planarDot (a • (x - p₀) + b • (y - p₀)) v =
      a * planarDot (x - p₀) v + b * planarDot (y - p₀) v from by
        simp only [planarDot_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring]
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [zero_add] at hab; rw [hab, one_mul, zero_mul, zero_add]; exact hy
    · have hc : a * c + b * c = c := by linear_combination c * hab
      nlinarith [hx, hy, ha, hb, hc]
  exact hconv.isPreconnected

/-- Positive and negative sides along the open transversal chord lie consistently in the Jordan
inside or outside of the closed loop. -/
lemma transversal_side_dichotomy {V : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ} (hw : V w ≠ 0)
    {γ : ℝ → ℝ × ℝ} (hγ_cont : Continuous γ) (hinj : Function.Injective γ)
    {t₁ t₂ s₁ s₂ : ℝ} (ht₁₂ : t₁ < t₂) (hs₁₂ : s₁ ≠ s₂)
    (hγ₁ : γ t₁ = w + s₁ • (-(V w).2, (V w).1))
    (hγ₂ : γ t₂ = w + s₂ • (-(V w).2, (V w).1))
    (hmiss : ∀ t ∈ Ioo t₁ t₂, ∀ u ∈ Icc (0 : ℝ) 1,
      γ t ≠ (1 - u) • γ t₂ + u • γ t₁) :
    let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂ + u • γ t₁
    let C : Set (ℝ × ℝ) := (γ '' Icc t₁ t₂) ∪ (seg '' Icc 0 1)
    let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
    (∀ p ∈ seg '' Ioo 0 1, ∃ r > 0,
      {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanInside C ∧
      {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanOutside C) ∨
    (∀ p ∈ seg '' Ioo 0 1, ∃ r > 0,
      {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanInside C ∧
      {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanOutside C) := by
  intro seg C ℓ
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hv_norm : 0 < ‖V w‖ := norm_pos_iff.mpr hw
  have hv_sq : 0 < (V w).1 ^ 2 + (V w).2 ^ 2 := by
    by_contra hle; apply hw
    have h1 : (V w).1 ^ 2 = 0 := by linarith [sq_nonneg (V w).1, sq_nonneg (V w).2]
    have h2 : (V w).2 ^ 2 = 0 := by linarith [sq_nonneg (V w).1, sq_nonneg (V w).2]
    ext <;> exact sq_eq_zero_iff.mp (by assumption)
  have hC : _root_.ODE.IsPlanarJordanCurve C :=
    isPlanarJordanCurve_orbit_segment ht₁₂ hγ_cont hinj hs₁₂ hγ₁ hγ₂ hn0 hmiss
  have hC_comp : TauCeti.IsJordanCurve (_root_.ODE.prodComplexEquiv '' C) :=
    _root_.ODE.isPlanarJordanCurve_iff.mp hC
  have hℓ_seg : ∀ u : ℝ, ℓ (seg u) = 0 := fun u ↦ by
    have hseg_eq : seg u = w + ((1 - u) * s₂ + u * s₁) • n := by
      simp only [seg, hγ₁, hγ₂, n]; module
    simp only [ℓ, hseg_eq, add_sub_cancel_left, planarDot_eq, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have hℓ_diff : ∀ p q : ℝ × ℝ, ℓ p = 0 → ℓ q = planarDot (q - p) (V w) := fun p q hp ↦ by
    have : q - w = (q - p) + (p - w) := by abel
    simp only [ℓ, this, planarDot_eq, Prod.fst_add, Prod.snd_add] at hp ⊢
    linarith
  have h_local : ∀ p ∈ seg '' Ioo 0 1, ∃ r > 0,
      Disjoint (Metric.ball p r) (γ '' Icc t₁ t₂) ∧
      ({q ∈ Metric.ball p r | ℓ q = 0} ⊆ seg '' Ioo 0 1) ∧
      (({q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanInside C ∧
        {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanOutside C) ∨
       ({q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanInside C ∧
        {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanOutside C)) := by
    rintro p ⟨u, hu, rfl⟩
    have hu_cc : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    have hseg_inj : Function.Injective seg := by
      intro a b hab
      have h1 : (a - b) • (γ t₁ - γ t₂) = 0 := by
        have h := congrArg (· - seg b) hab
        simp only [seg, sub_self] at h
        rw [show (1 - a) • γ t₂ + a • γ t₁ - ((1 - b) • γ t₂ + b • γ t₁) =
          (a - b) • (γ t₁ - γ t₂) by module] at h
        exact h
      rcases smul_eq_zero.mp h1 with h0 | h0
      · linarith
      · exfalso; apply hs₁₂
        have : (s₁ - s₂) • n = 0 := by
          rw [sub_smul, add_left_cancel (hγ₁.symm.trans ((sub_eq_zero.mp h0).trans hγ₂)), sub_self]
        rcases smul_eq_zero.mp this with h2 | h2
        · linarith
        · exact (hn0 h2).elim
    have hp_not_arc : seg u ∉ γ '' Icc t₁ t₂ := by
      rintro ⟨t, ht, hteq⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · have : u = 1 := hseg_inj (hteq.symm.trans (by simp [seg])); linarith [hu.2]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
        · have : u = 0 := hseg_inj (hteq.symm.trans (by simp [seg])); linarith [hu.1]
        · exact hmiss t ⟨ht_gt, ht_lt⟩ u hu_cc hteq
    have harc_closed : IsClosed (γ '' Icc t₁ t₂) := (isCompact_Icc.image hγ_cont).isClosed
    obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.isOpen_iff.mp harc_closed.isOpen_compl (seg u) hp_not_arc
    set d₁ := min u (1 - u) * |s₁ - s₂| * ‖n‖
    have hd₁ : 0 < d₁ := by
      have : 0 < min u (1 - u) := lt_min hu.1 (sub_pos.mpr hu.2)
      have : 0 < |s₁ - s₂| := abs_pos.mpr (sub_ne_zero.mpr hs₁₂)
      positivity
    set r := min r₁ d₁
    have hr : 0 < r := lt_min hr₁ hd₁
    have hdisj_arc : Disjoint (Metric.ball (seg u) r) (γ '' Icc t₁ t₂) := by
      rw [Set.disjoint_left]
      intro q hq hqa
      exact hr₁_ball (Metric.ball_subset_ball (min_le_left _ _) hq) hqa
    have hℓ_zero : {q ∈ Metric.ball (seg u) r | ℓ q = 0} ⊆ seg '' Ioo 0 1 := by
      intro q ⟨hq_ball, hq0⟩
      have hq_decomp := ortho_basis_decomp (V w) (q - w) hw
      dsimp only [ℓ] at hq0
      have hq_eq : q = w + (planarDot (q - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)) • n := by
        have h1 : q - w = (planarDot (q - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)) • n := by
          dsimp only at hq_decomp
          rw [hq0, zero_div, zero_smul, add_zero] at hq_decomp
          exact hq_decomp
        exact eq_add_of_sub_eq' h1
      set s_q := planarDot (q - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)
      have hseg_u_eq : seg u = w + ((1 - u) * s₂ + u * s₁) • n := by
        simp only [seg, hγ₁, hγ₂, n]; module
      set s_u := (1 - u) * s₂ + u * s₁
      have hdist_s : |s_q - s_u| * ‖n‖ < d₁ := by
        have hdiff : q - seg u = (s_q - s_u) • n := by rw [hq_eq, hseg_u_eq]; module
        have hnorm : ‖q - seg u‖ < r := by simpa [dist_eq_norm] using hq_ball
        rw [hdiff, norm_smul, Real.norm_eq_abs] at hnorm
        exact hnorm.trans_le (min_le_right _ _)
      have hlt_min : |s_q - s_u| < min u (1 - u) * |s₁ - s₂| := by
        dsimp only [d₁] at hdist_s
        exact (mul_lt_mul_iff_left₀ hn_pos).mp hdist_s
      set u' := (s_q - s₂) / (s₁ - s₂)
      have hu'_eq : s_q = (1 - u') * s₂ + u' * s₁ := by
        dsimp only [u']; field_simp [sub_ne_zero.mpr hs₁₂]; ring
      have hdiff_u : |u' - u| < min u (1 - u) := by
        have h1 : (u' - u) * (s₁ - s₂) = s_q - s_u := by rw [hu'_eq]; dsimp only [s_u]; ring
        rw [← h1, abs_mul] at hlt_min
        exact (mul_lt_mul_iff_left₀ (abs_pos.mpr (sub_ne_zero.mpr hs₁₂))).mp hlt_min
      have hu'_mem : u' ∈ Ioo (0 : ℝ) 1 := by
        rw [abs_lt] at hdiff_u
        exact ⟨by linarith [hdiff_u.1, min_le_left u (1 - u)],
          by linarith [hdiff_u.2, min_le_right u (1 - u)]⟩
      refine ⟨u', hu'_mem, ?_⟩
      simp only [seg, hγ₁, hγ₂]
      rw [show (1 - u') • (w + s₂ • (-(V w).2, (V w).1)) +
        u' • (w + s₁ • (-(V w).2, (V w).1)) =
        w + ((1 - u') * s₂ + u' * s₁) • (-(V w).2, (V w).1) by module, ← hu'_eq]
      exact hq_eq.symm
    let Bp := {q ∈ Metric.ball (seg u) r | 0 < ℓ q}
    let Bm := {q ∈ Metric.ball (seg u) r | ℓ q < 0}
    have hBp_eq : Bp = {q ∈ Metric.ball (seg u) r | 0 < planarDot (q - seg u) (V w)} := by
      ext q; simp only [Bp, mem_ofPred_eq, hℓ_diff (seg u) q (hℓ_seg u)]
    have hBm_eq : Bm = {q ∈ Metric.ball (seg u) r | planarDot (q - seg u) (V w) < 0} := by
      ext q; simp only [Bm, mem_ofPred_eq, hℓ_diff (seg u) q (hℓ_seg u)]
    have hBp_conn : IsPreconnected Bp := hBp_eq ▸ halfBall_preconnected (seg u) (V w) r 0
    have hBm_conn : IsPreconnected Bm := hBm_eq ▸ halfBall_lt_preconnected (seg u) (V w) r 0
    have hBp_disj : Disjoint Bp C := by
      rw [Set.disjoint_left]
      intro q hq hqC
      rcases hqC with hqa | hqs
      · exact (Set.disjoint_left.mp hdisj_arc) hq.1 hqa
      · obtain ⟨u', _, rfl⟩ := hqs; linarith [hq.2, hℓ_seg u']
    have hBm_disj : Disjoint Bm C := by
      rw [Set.disjoint_left]
      intro q hq hqC
      rcases hqC with hqa | hqs
      · exact (Set.disjoint_left.mp hdisj_arc) hq.1 hqa
      · obtain ⟨u', _, rfl⟩ := hqs; linarith [hq.2, hℓ_seg u']
    have h_split : ∀ {s : Set (ℝ × ℝ)}, IsPreconnected s → Disjoint s C →
        s ⊆ _root_.ODE.planarJordanInside C ∨ s ⊆ _root_.ODE.planarJordanOutside C := by
      intro s hs hds
      rcases hC_comp.subset_jordanInside_or_jordanOutside
        (hs.image _ _root_.ODE.prodComplexEquiv.continuous.continuousOn)
        (disjoint_image_of_injective _root_.ODE.prodComplexEquiv.injective hds) with h1 | h2
      · left; intro q hq; rw [_root_.ODE.mem_planarJordanInside_iff]; exact h1 ⟨q, hq, rfl⟩
      · right; intro q hq; rw [_root_.ODE.mem_planarJordanOutside_iff]; exact h2 ⟨q, hq, rfl⟩
    have hp_mem_C : seg u ∈ C := Or.inr ⟨u, hu_cc, rfl⟩
    have hp_fr_in : seg u ∈ frontier (_root_.ODE.planarJordanInside C) := by
      rw [hC.frontier_planarJordanInside]; exact hp_mem_C
    have hp_fr_out : seg u ∈ frontier (_root_.ODE.planarJordanOutside C) := by
      have hc_fr : _root_.ODE.prodComplexEquiv (seg u) ∈
          frontier (TauCeti.jordanOutside (_root_.ODE.prodComplexEquiv '' C)) := by
        rw [hC_comp.frontier_jordanOutside]
        exact ⟨seg u, hp_mem_C, rfl⟩
      rw [_root_.ODE.planarJordanOutside_def]
      change seg u ∈ frontier (_root_.ODE.prodComplexEquiv.toHomeomorph ⁻¹'
        TauCeti.jordanOutside (_root_.ODE.prodComplexEquiv '' C))
      rw [← _root_.ODE.prodComplexEquiv.toHomeomorph.preimage_frontier]
      exact hc_fr
    have hball_in : (Metric.ball (seg u) r ∩ _root_.ODE.planarJordanInside C).Nonempty := by
      obtain ⟨z, hz1, hz2⟩ := Metric.mem_closure_iff.mp hp_fr_in.1 r hr
      exact ⟨z, by simpa [Metric.mem_ball, dist_comm] using hz2, hz1⟩
    have hball_out : (Metric.ball (seg u) r ∩ _root_.ODE.planarJordanOutside C).Nonempty := by
      obtain ⟨z, hz1, hz2⟩ := Metric.mem_closure_iff.mp hp_fr_out.1 r hr
      exact ⟨z, by simpa [Metric.mem_ball, dist_comm] using hz2, hz1⟩
    rcases h_split hBp_conn hBp_disj with hBp_in | hBp_out <;>
      rcases h_split hBm_conn hBm_disj with hBm_in | hBm_out
    · exfalso
      obtain ⟨z, hz_ball, hz_out⟩ := hball_out
      have hz_nC : z ∉ C := fun hzC ↦
        (Set.disjoint_left.mp (_root_.ODE.disjoint_self_planarJordanOutside C)) hzC hz_out
      have hz_n0 : ℓ z ≠ 0 := fun hz0 ↦ hz_nC (Or.inr (mem_of_subset_of_mem
        (Subset.trans hℓ_zero (image_mono Ioo_subset_Icc_self)) ⟨hz_ball, hz0⟩))
      rcases lt_or_gt_of_ne hz_n0 with hz_lt | hz_gt
      · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
          (hBm_in ⟨hz_ball, hz_lt⟩) hz_out
      · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
          (hBp_in ⟨hz_ball, hz_gt⟩) hz_out
    · exact ⟨r, hr, hdisj_arc, hℓ_zero, Or.inl ⟨hBp_in, hBm_out⟩⟩
    · exact ⟨r, hr, hdisj_arc, hℓ_zero, Or.inr ⟨hBm_in, hBp_out⟩⟩
    · exfalso
      obtain ⟨z, hz_ball, hz_in⟩ := hball_in
      have hz_nC : z ∉ C := fun hzC ↦
        (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_self C)) hz_in hzC
      have hz_n0 : ℓ z ≠ 0 := fun hz0 ↦ hz_nC (Or.inr (mem_of_subset_of_mem
        (Subset.trans hℓ_zero (image_mono Ioo_subset_Icc_self)) ⟨hz_ball, hz0⟩))
      rcases lt_or_gt_of_ne hz_n0 with hz_lt | hz_gt
      · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
          hz_in (hBm_out ⟨hz_ball, hz_lt⟩)
      · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
          hz_in (hBp_out ⟨hz_ball, hz_gt⟩)
  let S := seg '' Ioo (0 : ℝ) 1
  let Up := {p : ℝ × ℝ | ∃ r > 0,
    {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanInside C ∧
    {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanOutside C}
  let Um := {p : ℝ × ℝ | ∃ r > 0,
    {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanInside C ∧
    {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanOutside C}
  have hUp_open : IsOpen Up := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨r, hr, h1, h2⟩
    refine mem_of_superset (Metric.ball_mem_nhds p (half_pos hr)) fun p' hp' ↦
      ⟨r / 2, half_pos hr, fun q hq ↦ h1 ⟨?_, hq.2⟩, fun q hq ↦ h2 ⟨?_, hq.2⟩⟩
    all_goals exact (dist_triangle q p' p).trans_lt (by
      linarith [mem_ball.mp hq.1, mem_ball.mp hp'])
  have hUm_open : IsOpen Um := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨r, hr, h1, h2⟩
    refine mem_of_superset (Metric.ball_mem_nhds p (half_pos hr)) fun p' hp' ↦
      ⟨r / 2, half_pos hr, fun q hq ↦ h1 ⟨?_, hq.2⟩, fun q hq ↦ h2 ⟨?_, hq.2⟩⟩
    all_goals exact (dist_triangle q p' p).trans_lt (by
      linarith [mem_ball.mp hq.1, mem_ball.mp hp'])
  have hS_cov : S ⊆ Up ∪ Um := fun p hp ↦ by
    obtain ⟨r, hr, _, _, h_or⟩ := h_local p hp
    exact h_or.elim (fun h ↦ Or.inl ⟨r, hr, h⟩) (fun h ↦ Or.inr ⟨r, hr, h⟩)
  have hS_disj : Disjoint (S ∩ Up) Um := by
    rw [Set.disjoint_left]
    rintro p ⟨hpS, r₁, hr₁, h1p, _⟩ ⟨r₂, hr₂, _, h2p⟩
    have hball_ne : {q ∈ Metric.ball p (min r₁ r₂) | 0 < ℓ q}.Nonempty := by
      set t := min r₁ r₂ / (2 * ‖V w‖)
      have ht : 0 < t := by positivity
      have hp0 : ℓ p = 0 := by obtain ⟨u, _, rfl⟩ := hpS; exact hℓ_seg u
      have ht_norm : t * ‖V w‖ = min r₁ r₂ / 2 := by dsimp only [t]; field_simp [hv_norm.ne']
      refine ⟨p + t • V w, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
          ht_norm]
        exact half_lt_self (lt_min hr₁ hr₂)
      · rw [hℓ_diff p _ hp0, add_sub_cancel_left]
        simpa [planarDot_eq, smul_eq_mul] using
          (by convert mul_pos ht hv_sq using 1; ring :
            0 < t * (V w).1 * (V w).1 + t * (V w).2 * (V w).2)
    obtain ⟨q, hqb, hql⟩ := hball_ne
    exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
      (h1p ⟨Metric.ball_subset_ball (min_le_left _ _) hqb, hql⟩)
      (h2p ⟨Metric.ball_subset_ball (min_le_right _ _) hqb, hql⟩)
  have hseg_cont : Continuous seg := by fun_prop
  let U₁ := Ioo (0 : ℝ) 1 ∩ seg ⁻¹' Up
  let U₂ := Ioo (0 : ℝ) 1 ∩ seg ⁻¹' Um
  have hU₁ : IsOpen U₁ := isOpen_Ioo.inter (hUp_open.preimage hseg_cont)
  have hU₂ : IsOpen U₂ := isOpen_Ioo.inter (hUm_open.preimage hseg_cont)
  have hU_disj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun u ⟨hu, hu₁⟩ ⟨_, hu₂⟩ ↦
    (Set.disjoint_left.mp hS_disj) ⟨⟨u, hu, rfl⟩, hu₁⟩ hu₂
  have hU_cov : Ioo (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun u hu ↦ by
    rcases hS_cov ⟨u, hu, rfl⟩ with h1 | h2
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr ⟨hu, h2⟩
  rcases isPreconnected_Ioo.subset_or_subset hU₁ hU₂ hU_disj hU_cov with hL | hR
  · exact Or.inl (fun p ⟨u, hu, hp⟩ ↦ hp ▸ (hL hu).2)
  · exact Or.inr (fun p ⟨u, hu, hp⟩ ↦ hp ▸ (hR hu).2)

/-- Local side placement of the positive-half-plane near the terminal crossing `γ t₂`. -/
lemma transversal_endpoint_pos_side {V : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ} (hw : V w ≠ 0)
    {γ : ℝ → ℝ × ℝ} (hγ_cont : Continuous γ) (hinj : Function.Injective γ)
    {t₁ t₂ s₁ s₂ : ℝ} (ht₁₂ : t₁ < t₂) (hs₁₂ : s₁ ≠ s₂)
    (hγ₁ : γ t₁ = w + s₁ • (-(V w).2, (V w).1))
    (hγ₂ : γ t₂ = w + s₂ • (-(V w).2, (V w).1))
    (hmiss : ∀ t ∈ Ioo t₁ t₂, ∀ u ∈ Icc (0 : ℝ) 1,
      γ t ≠ (1 - u) • γ t₂ + u • γ t₁)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hℓ_neg : ∀ u ∈ Ico (t₂ - ε₂) t₂, planarDot (γ u - w) (V w) < 0) :
    let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂ + u • γ t₁
    let C : Set (ℝ × ℝ) := (γ '' Icc t₁ t₂) ∪ (seg '' Icc 0 1)
    let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
    ∃ r₂ > 0,
      ((∀ p ∈ seg '' Ioo 0 1, ∃ r > 0,
        {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanInside C ∧
        {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanOutside C) →
        {q ∈ Metric.ball (γ t₂) r₂ | 0 < ℓ q} ⊆ _root_.ODE.planarJordanInside C) ∧
      ((∀ p ∈ seg '' Ioo 0 1, ∃ r > 0,
        {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanInside C ∧
        {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanOutside C) →
        {q ∈ Metric.ball (γ t₂) r₂ | 0 < ℓ q} ⊆ _root_.ODE.planarJordanOutside C) := by
  intro seg C ℓ
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hC : _root_.ODE.IsPlanarJordanCurve C :=
    isPlanarJordanCurve_orbit_segment ht₁₂ hγ_cont hinj hs₁₂ hγ₁ hγ₂ hn0 hmiss
  have hC_comp : TauCeti.IsJordanCurve (_root_.ODE.prodComplexEquiv '' C) :=
    _root_.ODE.isPlanarJordanCurve_iff.mp hC
  have hv_sq : 0 < (V w).1 ^ 2 + (V w).2 ^ 2 := by
    by_contra hle; apply hw
    have h1 : (V w).1 ^ 2 = 0 := by linarith [sq_nonneg (V w).1, sq_nonneg (V w).2]
    have h2 : (V w).2 ^ 2 = 0 := by linarith [sq_nonneg (V w).1, sq_nonneg (V w).2]
    ext <;> exact sq_eq_zero_iff.mp (by assumption)
  set η₂ := min (ε₂ / 2) ((t₂ - t₁) / 2)
  have hη₂ : 0 < η₂ := lt_min (half_pos hε₂) (half_pos (sub_pos.mpr ht₁₂))
  have hη₂_le : η₂ ≤ ε₂ / 2 := min_le_left _ _
  have h_closed : IsClosed (γ '' Icc t₁ (t₂ - η₂)) := (isCompact_Icc.image hγ_cont).isClosed
  have hnot_left : γ t₂ ∉ γ '' Icc t₁ (t₂ - η₂) := by
    rintro ⟨t, ht, hteq⟩; have := hinj hteq; linarith [ht.2, hη₂]
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.isOpen_iff.mp h_closed.isOpen_compl (γ t₂) hnot_left
  have h_half_disj : Disjoint {q ∈ Metric.ball (γ t₂) r₂ | 0 < ℓ q} C := by
    rw [Set.disjoint_left]
    rintro q ⟨hqb, hql⟩ (⟨t, ht, rfl⟩ | ⟨u, _, rfl⟩)
    · by_cases htle : t ≤ t₂ - η₂
      · exact hr₂_ball hqb ⟨t, ⟨ht.1, htle⟩, rfl⟩
      · have ht_gt : t₂ - η₂ < t := lt_of_not_ge htle
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · have : ℓ (γ t₂) = 0 := by
            rw [hγ₂]
            simp only [ℓ, add_sub_cancel_left, planarDot_eq, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul]
            ring
          rw [ht_eq] at hql; linarith
        · have : ℓ (γ t) < 0 :=
            hℓ_neg t ⟨by linarith [hη₂_le, hε₂], ht_lt⟩
          linarith
    · have : ℓ (seg u) = 0 := by
        simp only [ℓ, seg, hγ₁, hγ₂, planarDot_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      linarith
  have h_half_split : {q ∈ Metric.ball (γ t₂) r₂ | 0 < ℓ q} ⊆ _root_.ODE.planarJordanInside C ∨
      {q ∈ Metric.ball (γ t₂) r₂ | 0 < ℓ q} ⊆ _root_.ODE.planarJordanOutside C := by
    have heq : {q ∈ Metric.ball (γ t₂) r₂ | 0 < ℓ q} =
        {q ∈ Metric.ball (γ t₂) r₂ | -(planarDot (γ t₂ - w) (V w)) <
          planarDot (q - γ t₂) (V w)} := by
      ext q; simp only [ℓ, mem_ofPred_eq]
      have : q - w = (q - γ t₂) + (γ t₂ - w) := by abel
      rw [this]; simp only [planarDot_eq, Prod.fst_add, Prod.snd_add]; ring_nf
      constructor <;> rintro ⟨hqb, hql⟩ <;> refine ⟨hqb, by linarith⟩
    rcases hC_comp.subset_jordanInside_or_jordanOutside
      ((heq ▸ halfBall_preconnected (γ t₂) (V w) r₂ _).image _
        _root_.ODE.prodComplexEquiv.continuous.continuousOn)
      (disjoint_image_of_injective _root_.ODE.prodComplexEquiv.injective h_half_disj) with
      h1 | h2
    · left; intro q hq; rw [_root_.ODE.mem_planarJordanInside_iff]; exact h1 ⟨q, hq, rfl⟩
    · right; intro q hq; rw [_root_.ODE.mem_planarJordanOutside_iff]; exact h2 ⟨q, hq, rfl⟩
  have h_meet_seg : ∃ u₀ ∈ Ioo (0 : ℝ) 1, seg u₀ ∈ Metric.ball (γ t₂) (r₂ / 2) := by
    have hseg_cont : Continuous seg := by fun_prop
    obtain ⟨ηu, hηu, hηu_ball⟩ := Metric.continuousAt_iff.mp hseg_cont.continuousAt
      (r₂ / 2) (half_pos hr₂)
    have hx0 : dist (min (ηu / 2) (1 / 2)) 0 < ηu := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hηu) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hηu)
    refine ⟨min (ηu / 2) (1 / 2), ⟨lt_min (half_pos hηu) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
    simpa [seg] using hηu_ball hx0
  obtain ⟨u₀, hu₀, hu₀_ball⟩ := h_meet_seg
  have hℓ_u0 : ℓ (seg u₀) = 0 := by
    simp only [ℓ, seg, hγ₁, hγ₂, planarDot_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have h_pt_of_rad : ∀ r_u > 0, ∃ q ∈ Metric.ball (seg u₀) r_u ∩ Metric.ball (γ t₂) r₂,
      0 < ℓ q := fun r_u hr_u ↦ by
    set r_m := min (r₂ / 2) r_u
    have hr_m : 0 < r_m := lt_min (half_pos hr₂) hr_u
    set t := r_m / (2 * ‖V w‖)
    have ht : 0 < t := by positivity
    have hvw_ne : ‖V w‖ ≠ 0 := (norm_pos_iff.mpr hw).ne'
    have h_t_norm : t * ‖V w‖ = r_m / 2 := by dsimp only [t]; field_simp [hvw_ne]
    refine ⟨seg u₀ + t • V w, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        h_t_norm]
      exact (half_lt_self hr_m).trans_le (min_le_right _ _)
    · refine (dist_triangle _ (seg u₀) (γ t₂)).trans_lt ?_
      have h1 : dist (seg u₀ + t • V w) (seg u₀) < r₂ / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, h_t_norm]
        exact (half_lt_self hr_m).trans_le (min_le_left _ _)
      linarith [mem_ball.mp hu₀_ball]
    · have hlin : ℓ (seg u₀ + t • V w) = ℓ (seg u₀) + t * ((V w).1 ^ 2 + (V w).2 ^ 2) := by
        simp only [ℓ, add_sub_right_comm, planarDot_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin, hℓ_u0, zero_add]; exact mul_pos ht hv_sq
  refine ⟨r₂, hr₂, ?_, ?_⟩
  · intro hUp
    obtain ⟨r_u, hr_u, hu_in, _⟩ := hUp (seg u₀) ⟨u₀, hu₀, rfl⟩
    obtain ⟨q, ⟨hq_u, hq_b⟩, hq_pos⟩ := h_pt_of_rad r_u hr_u
    rcases h_half_split with h1 | h2
    · exact h1
    · exact ((Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
        (hu_in ⟨hq_u, hq_pos⟩) (h2 ⟨hq_b, hq_pos⟩)).elim
  · intro hUm
    obtain ⟨r_u, hr_u, _, hu_out⟩ := hUm (seg u₀) ⟨u₀, hu₀, rfl⟩
    obtain ⟨q, ⟨hq_u, hq_b⟩, hq_pos⟩ := h_pt_of_rad r_u hr_u
    rcases h_half_split with h1 | h2
    · exact ((Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
        (h1 ⟨hq_b, hq_pos⟩) (hu_out ⟨hq_u, hq_pos⟩)).elim
    · exact h2

/-- Local side placement of the negative-half-plane near the initial crossing `γ t₁`. -/
lemma transversal_endpoint_neg_side {V : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ} (hw : V w ≠ 0)
    {γ : ℝ → ℝ × ℝ} (hγ_cont : Continuous γ) (hinj : Function.Injective γ)
    {t₁ t₂ s₁ s₂ : ℝ} (ht₁₂ : t₁ < t₂) (hs₁₂ : s₁ ≠ s₂)
    (hγ₁ : γ t₁ = w + s₁ • (-(V w).2, (V w).1))
    (hγ₂ : γ t₂ = w + s₂ • (-(V w).2, (V w).1))
    (hmiss : ∀ t ∈ Ioo t₁ t₂, ∀ u ∈ Icc (0 : ℝ) 1,
      γ t ≠ (1 - u) • γ t₂ + u • γ t₁)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hℓ_pos : ∀ u ∈ Ioc t₁ (t₁ + ε₁), 0 < planarDot (γ u - w) (V w)) :
    let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂ + u • γ t₁
    let C : Set (ℝ × ℝ) := (γ '' Icc t₁ t₂) ∪ (seg '' Icc 0 1)
    let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
    ∃ r₁ > 0,
      ((∀ p ∈ seg '' Ioo 0 1, ∃ r > 0,
        {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanInside C ∧
        {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanOutside C) →
        {q ∈ Metric.ball (γ t₁) r₁ | ℓ q < 0} ⊆ _root_.ODE.planarJordanOutside C) ∧
      ((∀ p ∈ seg '' Ioo 0 1, ∃ r > 0,
        {q ∈ Metric.ball p r | ℓ q < 0} ⊆ _root_.ODE.planarJordanInside C ∧
        {q ∈ Metric.ball p r | 0 < ℓ q} ⊆ _root_.ODE.planarJordanOutside C) →
        {q ∈ Metric.ball (γ t₁) r₁ | ℓ q < 0} ⊆ _root_.ODE.planarJordanInside C) := by
  intro seg C ℓ
  -- Time-reverse γ to γ_rev(t) = γ(-t) and V to -V:
  let γ_rev : ℝ → ℝ × ℝ := fun t ↦ γ (-t)
  have hw_neg : (-V) w ≠ 0 := neg_ne_zero.mpr hw
  have hγ_rev_cont : Continuous γ_rev := hγ_cont.comp continuous_neg
  have hinj_rev : Function.Injective γ_rev := fun a b h ↦ neg_inj.mp (hinj h)
  have h_ortho_neg : (-((-V) w).2, ((-V) w).1) = -(-(V w).2, (V w).1) := by
    ext <;> simp [Pi.neg_apply]
  have hγ_rev₁ : γ_rev (-t₂) = w + (-s₂) • (-((-V) w).2, ((-V) w).1) := by
    change γ (- -t₂) = w + (-s₂) • (-((-V) w).2, ((-V) w).1)
    rw [neg_neg, h_ortho_neg, smul_neg, neg_smul, neg_neg]; exact hγ₂
  have hγ_rev₂ : γ_rev (-t₁) = w + (-s₁) • (-((-V) w).2, ((-V) w).1) := by
    change γ (- -t₁) = w + (-s₁) • (-((-V) w).2, ((-V) w).1)
    rw [neg_neg, h_ortho_neg, smul_neg, neg_smul, neg_neg]; exact hγ₁
  have hmiss_rev : ∀ t ∈ Ioo (-t₂) (-t₁), ∀ u ∈ Icc (0 : ℝ) 1,
      γ_rev t ≠ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂) := by
    intro t ht u hu heq
    apply hmiss (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (1 - u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simpa [γ_rev, sub_sub_cancel, add_comm] using heq
  have hℓ_neg_rev : ∀ u ∈ Ico ((-t₁) - ε₁) (-t₁),
      planarDot (γ_rev u - w) ((-V) w) < 0 := by
    intro u hu
    have h1 := hℓ_pos (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [γ_rev, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, planarDot_eq] at *; linarith
  obtain ⟨r₁, hr₁, hpos_side, hneg_side⟩ := transversal_endpoint_pos_side hw_neg hγ_rev_cont
    hinj_rev (neg_lt_neg ht₁₂) (neg_inj.ne.mpr hs₁₂.symm) hγ_rev₁ hγ_rev₂ hmiss_rev hε₁
    hℓ_neg_rev
  dsimp only at hpos_side hneg_side
  have hC_eq : (γ_rev '' Icc (-t₂) (-t₁)) ∪
      ((fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Icc 0 1) = C := by
    ext p
    simp only [mem_union, mem_image, γ_rev, C, seg]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact Or.inl ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · refine Or.inr ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        simp [sub_sub_cancel, add_comm]
    · rintro (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact Or.inl ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
      · refine Or.inr ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        simp [sub_sub_cancel, add_comm]
  have hS_eq : (fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Ioo 0 1 =
      seg '' Ioo 0 1 := by
    ext p
    simp only [mem_image, γ_rev, seg]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp [sub_sub_cancel, add_comm]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp [sub_sub_cancel, add_comm]⟩
  have hℓ_rev : ∀ q, planarDot (q - w) ((-V) w) = -ℓ q := fun q ↦ by
    simp [ℓ, planarDot_eq]; ring
  refine ⟨r₁, hr₁, ?_, ?_⟩
  · intro hUp
    have hUm_rev : ∀ p ∈ (fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Ioo 0 1,
        ∃ r > 0,
          {q ∈ Metric.ball p r | planarDot (q - w) ((-V) w) < 0} ⊆
            _root_.ODE.planarJordanInside ((γ_rev '' Icc (-t₂) (-t₁)) ∪
              ((fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Icc 0 1)) ∧
          {q ∈ Metric.ball p r | 0 < planarDot (q - w) ((-V) w)} ⊆
            _root_.ODE.planarJordanOutside ((γ_rev '' Icc (-t₂) (-t₁)) ∪
              ((fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Icc 0 1)) := by
      intro p hp
      rw [hS_eq] at hp
      obtain ⟨r, hr, h1, h2⟩ := hUp p hp
      refine ⟨r, hr, ?_, ?_⟩ <;> rw [hC_eq]
      · intro q ⟨hqb, hql⟩; rw [hℓ_rev, neg_lt_zero] at hql; exact h1 ⟨hqb, hql⟩
      · intro q ⟨hqb, hql⟩; rw [hℓ_rev, neg_pos] at hql; exact h2 ⟨hqb, hql⟩
    have hres := hneg_side hUm_rev
    rw [hC_eq] at hres
    intro q ⟨hqb, hql⟩
    refine hres ⟨by simpa [γ_rev] using hqb, ?_⟩
    rw [hℓ_rev, neg_pos]; exact hql
  · intro hUm
    have hUp_rev : ∀ p ∈ (fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Ioo 0 1,
        ∃ r > 0,
          {q ∈ Metric.ball p r | 0 < planarDot (q - w) ((-V) w)} ⊆
            _root_.ODE.planarJordanInside ((γ_rev '' Icc (-t₂) (-t₁)) ∪
              ((fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Icc 0 1)) ∧
          {q ∈ Metric.ball p r | planarDot (q - w) ((-V) w) < 0} ⊆
            _root_.ODE.planarJordanOutside ((γ_rev '' Icc (-t₂) (-t₁)) ∪
              ((fun u : ℝ ↦ (1 - u) • γ_rev (-t₁) + u • γ_rev (-t₂)) '' Icc 0 1)) := by
      intro p hp
      rw [hS_eq] at hp
      obtain ⟨r, hr, h1, h2⟩ := hUm p hp
      refine ⟨r, hr, ?_, ?_⟩ <;> rw [hC_eq]
      · intro q ⟨hqb, hql⟩; rw [hℓ_rev, neg_pos] at hql; exact h1 ⟨hqb, hql⟩
      · intro q ⟨hqb, hql⟩; rw [hℓ_rev, neg_lt_zero] at hql; exact h2 ⟨hqb, hql⟩
    have hres := hpos_side hUp_rev
    rw [hC_eq] at hres
    intro q ⟨hqb, hql⟩
    refine hres ⟨by simpa [γ_rev] using hqb, ?_⟩
    rw [hℓ_rev, neg_pos]; exact hql

/-- Strict sign change of the transversal linear functional on a uniform neighborhood of any
crossing. -/
lemma strict_sign_near_transversal {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w : ℝ × ℝ} (_hw : V w ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ p ∈ Metric.closedBall w (δ * ‖(-(V w).2, (V w).1)‖),
      0 < planarDot (V p) (V w))
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ) :
    ∃ δ' c_dot : ℝ, δ < δ' ∧ 0 < c_dot ∧
      ∀ t : ℝ, (∃ s ∈ Icc (-δ') δ', γ t = w + s • (-(V w).2, (V w).1)) →
        ∃ ε > 0,
          (∀ u ∈ Icc (t - ε) (t + ε), c_dot ≤ planarDot (V (γ u)) (V w)) ∧
          (∀ u ∈ Ico (t - ε) t, planarDot (γ u - w) (V w) < 0) ∧
          (∀ u ∈ Ioc t (t + ε), 0 < planarDot (γ u - w) (V w)) := by
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
  obtain ⟨r_w, c_dot, δ', hr_w, hc_dot, hδ', hmargin⟩ :=
    closedBall_transversal_pos_margin hV hδ hpos
  have hℓ_deriv : ∀ t : ℝ, HasDerivAt (ℓ ∘ γ) (planarDot (V (γ t)) (V w)) t := fun t ↦ by
    have hd : HasFDerivAt ℓ
        ((V w).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (V w).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (γ t) := by
      convert (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (V w).1).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (V w).2)).comp (γ t)
        ((hasFDerivAt_id (γ t)).sub (hasFDerivAt_const w (γ t))) using 1
      · funext q; simp [ℓ, planarDot_eq]; ring
      · ext <;> simp
    convert hd.comp_hasDerivAt t (hγ.hasDerivAt t) using 1
    simp [planarDot_eq]; ring
  refine ⟨δ', c_dot, hδ', hc_dot, fun t ⟨s, hs, hγs⟩ ↦ ?_⟩
  have hmem_ball : γ t ∈ Metric.closedBall w (δ' * ‖n‖) := by
    rw [hγs, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hs) (norm_nonneg n)
  obtain ⟨ε₀, hε₀, hε_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_w hr_w
  set ε := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hsub : ∀ u ∈ Icc (t - ε) (t + ε), dist (γ u) (γ t) < r_w := fun u hu ↦
    hε_ball (by
      rw [Real.dist_eq, abs_lt]
      have hε_eq : ε = ε₀ / 2 := rfl
      exact ⟨by linarith [hu.1, hε_eq], by linarith [hu.2, hε_eq]⟩)
  have hmono : StrictMonoOn (ℓ ∘ γ) (Icc (t - ε) (t + ε)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ ↦ (hℓ_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hℓ_deriv x).deriv]
    exact lt_of_lt_of_le hc_dot (hmargin _ ⟨γ t, hmem_ball, hsub x (Ioo_subset_Icc_self hx)⟩)
  have hℓt : ℓ (γ t) = 0 := by
    rw [hγs]
    simp only [ℓ, add_sub_cancel_left, planarDot_eq, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  refine ⟨ε, hε, fun u hu ↦ hmargin _ ⟨γ t, hmem_ball, hsub u hu⟩, ?_, ?_⟩
  · intro u hu
    simpa [Function.comp_def, hℓt] using
      hmono ⟨hu.1, hu.2.le.trans (by linarith)⟩ ⟨by linarith, by linarith⟩ hu.2
  · intro u hu
    simpa [Function.comp_def, hℓt] using
      hmono ⟨by linarith, by linarith⟩ ⟨(by linarith : t - ε ≤ t).trans hu.1.le, hu.2⟩ hu.1

/-- If `γ` is a non-periodic (hence injective) two-sided orbit of a $C^1$ planar vector field `V`
crossing a small transversal segment `Σ = {w + s • (-V₂(w), V₁(w)) | s ∈ [-δ, δ]}` at times
`t₁ < t₂ < t₃` with abscissae `s₁, s₂, s₃`, then `s₁, s₂, s₃` are strictly monotone. -/
theorem transversalSegment_monotone_of_isTwoSidedODESol
    {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w : ℝ × ℝ} (hw : V w ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ p ∈ Metric.closedBall w (δ * ‖(-(V w).2, (V w).1)‖),
      0 < planarDot (V p) (V w))
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    (hinj : Function.Injective γ)
    {t₁ t₂ t₃ s₁ s₂ s₃ : ℝ} (ht₁₂ : t₁ < t₂) (ht₂₃ : t₂ < t₃)
    (hs₁ : s₁ ∈ Icc (-δ) δ) (hs₂ : s₂ ∈ Icc (-δ) δ) (hs₃ : s₃ ∈ Icc (-δ) δ)
    (hγ₁ : γ t₁ = w + s₁ • (-(V w).2, (V w).1))
    (hγ₂ : γ t₂ = w + s₂ • (-(V w).2, (V w).1))
    (hγ₃ : γ t₃ = w + s₃ • (-(V w).2, (V w).1)) :
    (s₁ < s₂ ∧ s₂ < s₃) ∨ (s₃ < s₂ ∧ s₂ < s₁) := by
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  obtain ⟨δ', _, hδ', _, hnear⟩ := strict_sign_near_transversal hV hw hδ hpos hγ
  let transSeg := {p : ℝ × ℝ | ∃ s ∈ Icc (-δ) δ, p = w + s • n}
  have hℓ_pos_near : ∀ t : ℝ, γ t ∈ transSeg → ∃ ε > 0,
      (∀ u ∈ Ico (t - ε) t, ℓ (γ u) < 0) ∧ (∀ u ∈ Ioc t (t + ε), 0 < ℓ (γ u)) := by
    rintro t ⟨s, hs, hγs⟩
    obtain ⟨ε, hε, _, h1, h2⟩ := hnear t ⟨s, ⟨(by linarith : -δ' ≤ -δ).trans hs.1,
      hs.2.trans hδ'.le⟩, hγs⟩
    exact ⟨ε, hε, h1, h2⟩
  have hconsec : ∀ a b c sa sb sc : ℝ, a < b → b < c →
      sa ∈ Icc (-δ) δ → sb ∈ Icc (-δ) δ → sc ∈ Icc (-δ) δ →
      γ a = w + sa • n → γ b = w + sb • n → γ c = w + sc • n →
      (∀ t ∈ Ioo a b, γ t ∉ transSeg) → (∀ t ∈ Ioo b c, γ t ∉ transSeg) →
      (sa < sb ∧ sb < sc) ∨ (sc < sb ∧ sb < sa) := by
    intro a b c sa sb sc hab hbc hsa hsb hsc hγa hγb hγc hmiss_ab hmiss_bc
    have hne_ab : sa ≠ sb := fun heq ↦ hab.ne (hinj (hγa.trans (by rw [heq, ← hγb])))
    have hne_bc : sb ≠ sc := fun heq ↦ hbc.ne (hinj (hγb.trans (by rw [heq, ← hγc])))
    have hne_ac : sa ≠ sc := fun heq ↦ (hab.trans hbc).ne (hinj (hγa.trans (by rw [heq, ← hγc])))
    have hmiss_seg : ∀ {x y sx sy : ℝ}, x < y → sx ∈ Icc (-δ) δ → sy ∈ Icc (-δ) δ →
        γ x = w + sx • n → γ y = w + sy • n → (∀ t ∈ Ioo x y, γ t ∉ transSeg) →
        ∀ t ∈ Ioo x y, ∀ u ∈ Icc (0 : ℝ) 1, γ t ≠ (1 - u) • γ y + u • γ x := by
      intro x y sx sy _ hsx hsy hγx hγy hmiss t ht u hu heq
      apply hmiss t ht
      refine ⟨(1 - u) * sy + u * sx, ⟨by nlinarith [hsx.1, hsy.1, hu.1, hu.2],
        by nlinarith [hsx.2, hsy.2, hu.1, hu.2]⟩, ?_⟩
      rw [heq, hγx, hγy]; module
    have h_not_between_ab : ¬ (min sa sb < sc ∧ sc < max sa sb) := by
      rintro ⟨hmin_lt, hmax_lt⟩
      let seg_ab : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ b + u • γ a
      let C_ab : Set (ℝ × ℝ) := (γ '' Icc a b) ∪ (seg_ab '' Icc 0 1)
      have hmiss1 := hmiss_seg hab hsa hsb hγa hγb hmiss_ab
      have hC_ab : _root_.ODE.IsPlanarJordanCurve C_ab :=
        isPlanarJordanCurve_orbit_segment hab hγ.continuous hinj hne_ab hγa hγb hn0 hmiss1
      have h_uc : γ c ∈ seg_ab '' Ioo (0 : ℝ) 1 := by
        refine ⟨(sc - sb) / (sa - sb), ?_, ?_⟩
        · rcases lt_or_gt_of_ne hne_ab with hlt | hgt
          · rw [min_eq_left hlt.le] at hmin_lt; rw [max_eq_right hlt.le] at hmax_lt
            exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hmax_lt) (sub_neg.mpr hlt),
              (div_lt_one_of_neg (sub_neg.mpr hlt)).mpr (by linarith)⟩
          · rw [min_eq_right hgt.le] at hmin_lt; rw [max_eq_left hgt.le] at hmax_lt
            exact ⟨div_pos (sub_pos.mpr hmin_lt) (sub_pos.mpr hgt),
              (div_lt_one (sub_pos.mpr hgt)).mpr (by linarith)⟩
        · rw [hγc]; simp only [seg_ab, hγa, hγb]
          have hden : sa - sb ≠ 0 := sub_ne_zero.mpr hne_ab
          have : (1 - (sc - sb) / (sa - sb)) * sb + (sc - sb) / (sa - sb) * sa = sc := by
            field_simp [hden]; ring
          rw [show (1 - (sc - sb) / (sa - sb)) • (w + sb • n) +
            ((sc - sb) / (sa - sb)) • (w + sa • n) =
            w + ((1 - (sc - sb) / (sa - sb)) * sb + (sc - sb) / (sa - sb) * sa) • n by module,
            this]
      obtain ⟨εb, hεb, hℓb_neg, hℓb_pos⟩ := hℓ_pos_near b ⟨sb, hsb, hγb⟩
      obtain ⟨εc, hεc, hℓc_neg, _⟩ := hℓ_pos_near c ⟨sc, hsc, hγc⟩
      obtain ⟨r_b, hr_b, hb_up, hb_um⟩ := transversal_endpoint_pos_side hw hγ.continuous hinj
        hab hne_ab hγa hγb hmiss1 hεb hℓb_neg
      have h_disj_bc : Disjoint (γ '' Ioo b c) C_ab := by
        rw [Set.disjoint_left]
        rintro p ⟨t, ht, rfl⟩ (⟨t', ht', ht'eq⟩ | ⟨u, hu, hueq⟩)
        · have := hinj ht'eq; subst this; linarith [ht.1, ht'.2]
        · apply hmiss_bc t ht
          refine ⟨(1 - u) * sb + u * sa, ⟨by nlinarith [hsa.1, hsb.1, hu.1, hu.2],
            by nlinarith [hsa.2, hsb.2, hu.1, hu.2]⟩, ?_⟩
          rw [← hueq]; simp only [seg_ab, hγa, hγb]; module
      have hC_comp : TauCeti.IsJordanCurve (_root_.ODE.prodComplexEquiv '' C_ab) :=
        _root_.ODE.isPlanarJordanCurve_iff.mp hC_ab
      have hbc_split : γ '' Ioo b c ⊆ _root_.ODE.planarJordanInside C_ab ∨
          γ '' Ioo b c ⊆ _root_.ODE.planarJordanOutside C_ab := by
        rcases hC_comp.subset_jordanInside_or_jordanOutside
          ((isPreconnected_Ioo.image γ hγ.continuous.continuousOn).image _
            _root_.ODE.prodComplexEquiv.continuous.continuousOn)
          (disjoint_image_of_injective _root_.ODE.prodComplexEquiv.injective h_disj_bc) with
          h1 | h2
        · left; intro q hq; rw [_root_.ODE.mem_planarJordanInside_iff]; exact h1 ⟨q, hq, rfl⟩
        · right; intro q hq; rw [_root_.ODE.mem_planarJordanOutside_iff]; exact h2 ⟨q, hq, rfl⟩
      rcases transversal_side_dichotomy hw hγ.continuous hinj hab hne_ab hγa hγb hmiss1 with
        hUp | hUm
      · obtain ⟨r_c, hr_c, _, hc_out⟩ := hUp (γ c) h_uc
        obtain ⟨δb, hδb, hδb_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_b hr_b
        obtain ⟨δc, hδc, hδc_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_c hr_c
        set τ := min (min (δb / 2) (εb / 2)) (min (min (δc / 2) (εc / 2)) ((c - b) / 3))
        have hτ : 0 < τ := lt_min (lt_min (half_pos hδb) (half_pos hεb))
          (lt_min (lt_min (half_pos hδc) (half_pos hεc)) (by linarith [hbc]))
        have hτ_δb : τ ≤ δb / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hτ_εb : τ ≤ εb / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hτ_δc : τ ≤ δc / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        have hτ_εc : τ ≤ εc / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        have hτ_cb : τ ≤ (c - b) / 3 := (min_le_right _ _).trans (min_le_right _ _)
        have hbτ : b + τ ∈ Ioo b c := ⟨by linarith, by linarith⟩
        have hcτ : c - τ ∈ Ioo b c := ⟨by linarith, by linarith⟩
        have h1_in : γ (b + τ) ∈ _root_.ODE.planarJordanInside C_ab := (hb_up hUp)
          ⟨hδb_ball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]; linarith [hδb]),
            hℓb_pos (b + τ) ⟨by linarith, by linarith [hεb]⟩⟩
        have h2_out : γ (c - τ) ∈ _root_.ODE.planarJordanOutside C_ab := hc_out
          ⟨hδc_ball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
                        linarith [hδc]),
            hℓc_neg (c - τ) ⟨by linarith [hεc], by linarith⟩⟩
        rcases hbc_split with h_all_in | h_all_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_ab)) (h_all_in ⟨c - τ, hcτ, rfl⟩) h2_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_ab)) h1_in (h_all_out ⟨b + τ, hbτ, rfl⟩)
      · obtain ⟨r_c, hr_c, hc_in, _⟩ := hUm (γ c) h_uc
        obtain ⟨δb, hδb, hδb_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_b hr_b
        obtain ⟨δc, hδc, hδc_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_c hr_c
        set τ := min (min (δb / 2) (εb / 2)) (min (min (δc / 2) (εc / 2)) ((c - b) / 3))
        have hτ : 0 < τ := lt_min (lt_min (half_pos hδb) (half_pos hεb))
          (lt_min (lt_min (half_pos hδc) (half_pos hεc)) (by linarith [hbc]))
        have hτ_δb : τ ≤ δb / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hτ_εb : τ ≤ εb / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hτ_δc : τ ≤ δc / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        have hτ_εc : τ ≤ εc / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        have hτ_cb : τ ≤ (c - b) / 3 := (min_le_right _ _).trans (min_le_right _ _)
        have hbτ : b + τ ∈ Ioo b c := ⟨by linarith, by linarith⟩
        have hcτ : c - τ ∈ Ioo b c := ⟨by linarith, by linarith⟩
        have h1_out : γ (b + τ) ∈ _root_.ODE.planarJordanOutside C_ab := (hb_um hUm)
          ⟨hδb_ball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]; linarith [hδb]),
            hℓb_pos (b + τ) ⟨by linarith, by linarith [hεb]⟩⟩
        have h2_in : γ (c - τ) ∈ _root_.ODE.planarJordanInside C_ab := hc_in
          ⟨hδc_ball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
                        linarith [hδc]),
            hℓc_neg (c - τ) ⟨by linarith [hεc], by linarith⟩⟩
        rcases hbc_split with h_all_in | h_all_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_ab)) (h_all_in ⟨b + τ, hbτ, rfl⟩) h1_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_ab)) h2_in (h_all_out ⟨c - τ, hcτ, rfl⟩)
    have h_not_between_bc : ¬ (min sb sc < sa ∧ sa < max sb sc) := by
      rintro ⟨hmin_lt, hmax_lt⟩
      let seg_bc : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ c + u • γ b
      let C_bc : Set (ℝ × ℝ) := (γ '' Icc b c) ∪ (seg_bc '' Icc 0 1)
      have hmiss2 := hmiss_seg hbc hsb hsc hγb hγc hmiss_bc
      have hC_bc : _root_.ODE.IsPlanarJordanCurve C_bc :=
        isPlanarJordanCurve_orbit_segment hbc hγ.continuous hinj hne_bc hγb hγc hn0 hmiss2
      have h_ua : γ a ∈ seg_bc '' Ioo (0 : ℝ) 1 := by
        refine ⟨(sa - sc) / (sb - sc), ?_, ?_⟩
        · rcases lt_or_gt_of_ne hne_bc with hlt | hgt
          · rw [min_eq_left hlt.le] at hmin_lt; rw [max_eq_right hlt.le] at hmax_lt
            exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hmax_lt) (sub_neg.mpr hlt),
              (div_lt_one_of_neg (sub_neg.mpr hlt)).mpr (by linarith)⟩
          · rw [min_eq_right hgt.le] at hmin_lt; rw [max_eq_left hgt.le] at hmax_lt
            exact ⟨div_pos (sub_pos.mpr hmin_lt) (sub_pos.mpr hgt),
              (div_lt_one (sub_pos.mpr hgt)).mpr (by linarith)⟩
        · rw [hγa]; simp only [seg_bc, hγb, hγc]
          have hden : sb - sc ≠ 0 := sub_ne_zero.mpr hne_bc
          have : (1 - (sa - sc) / (sb - sc)) * sc + (sa - sc) / (sb - sc) * sb = sa := by
            field_simp [hden]; ring
          rw [show (1 - (sa - sc) / (sb - sc)) • (w + sc • n) +
            ((sa - sc) / (sb - sc)) • (w + sb • n) =
            w + ((1 - (sa - sc) / (sb - sc)) * sc + (sa - sc) / (sb - sc) * sb) • n by module,
            this]
      obtain ⟨εa, hεa, _, hℓa_pos⟩ := hℓ_pos_near a ⟨sa, hsa, hγa⟩
      obtain ⟨εb, hεb, hℓb_neg, hℓb_pos⟩ := hℓ_pos_near b ⟨sb, hsb, hγb⟩
      obtain ⟨r_b, hr_b, hb_up, hb_um⟩ := transversal_endpoint_neg_side hw hγ.continuous hinj
        hbc hne_bc hγb hγc hmiss2 hεb hℓb_pos
      have h_disj_ab : Disjoint (γ '' Ioo a b) C_bc := by
        rw [Set.disjoint_left]
        rintro p ⟨t, ht, rfl⟩ (⟨t', ht', ht'eq⟩ | ⟨u, hu, hueq⟩)
        · have := hinj ht'eq; subst this; linarith [ht.2, ht'.1]
        · apply hmiss_ab t ht
          refine ⟨(1 - u) * sc + u * sb, ⟨by nlinarith [hsb.1, hsc.1, hu.1, hu.2],
            by nlinarith [hsb.2, hsc.2, hu.1, hu.2]⟩, ?_⟩
          rw [← hueq]; simp only [seg_bc, hγb, hγc]; module
      have hC_comp : TauCeti.IsJordanCurve (_root_.ODE.prodComplexEquiv '' C_bc) :=
        _root_.ODE.isPlanarJordanCurve_iff.mp hC_bc
      have hab_split : γ '' Ioo a b ⊆ _root_.ODE.planarJordanInside C_bc ∨
          γ '' Ioo a b ⊆ _root_.ODE.planarJordanOutside C_bc := by
        rcases hC_comp.subset_jordanInside_or_jordanOutside
          ((isPreconnected_Ioo.image γ hγ.continuous.continuousOn).image _
            _root_.ODE.prodComplexEquiv.continuous.continuousOn)
          (disjoint_image_of_injective _root_.ODE.prodComplexEquiv.injective h_disj_ab) with
          h1 | h2
        · left; intro q hq; rw [_root_.ODE.mem_planarJordanInside_iff]; exact h1 ⟨q, hq, rfl⟩
        · right; intro q hq; rw [_root_.ODE.mem_planarJordanOutside_iff]; exact h2 ⟨q, hq, rfl⟩
      rcases transversal_side_dichotomy hw hγ.continuous hinj hbc hne_bc hγb hγc hmiss2 with
        hUp | hUm
      · obtain ⟨r_a, hr_a, ha_in, _⟩ := hUp (γ a) h_ua
        obtain ⟨δa, hδa, hδa_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_a hr_a
        obtain ⟨δb, hδb, hδb_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_b hr_b
        set τ := min (min (δa / 2) (εa / 2)) (min (min (δb / 2) (εb / 2)) ((b - a) / 3))
        have hτ : 0 < τ := lt_min (lt_min (half_pos hδa) (half_pos hεa))
          (lt_min (lt_min (half_pos hδb) (half_pos hεb)) (by linarith [hab]))
        have hτ_δa : τ ≤ δa / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hτ_εa : τ ≤ εa / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hτ_δb : τ ≤ δb / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        have hτ_εb : τ ≤ εb / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        have hτ_ba : τ ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_right _ _)
        have haτ : a + τ ∈ Ioo a b := ⟨by linarith, by linarith⟩
        have hbτ : b - τ ∈ Ioo a b := ⟨by linarith, by linarith⟩
        have h1_in : γ (a + τ) ∈ _root_.ODE.planarJordanInside C_bc := ha_in
          ⟨hδa_ball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]; linarith [hδa]),
            hℓa_pos (a + τ) ⟨by linarith, by linarith [hεa]⟩⟩
        have h2_out : γ (b - τ) ∈ _root_.ODE.planarJordanOutside C_bc := (hb_up hUp)
          ⟨hδb_ball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
                        linarith [hδb]),
            hℓb_neg (b - τ) ⟨by linarith [hεb], by linarith⟩⟩
        rcases hab_split with h_all_in | h_all_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_bc)) (h_all_in ⟨b - τ, hbτ, rfl⟩) h2_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_bc)) h1_in (h_all_out ⟨a + τ, haτ, rfl⟩)
      · obtain ⟨r_a, hr_a, _, ha_out⟩ := hUm (γ a) h_ua
        obtain ⟨δa, hδa, hδa_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_a hr_a
        obtain ⟨δb, hδb, hδb_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_b hr_b
        set τ := min (min (δa / 2) (εa / 2)) (min (min (δb / 2) (εb / 2)) ((b - a) / 3))
        have hτ : 0 < τ := lt_min (lt_min (half_pos hδa) (half_pos hεa))
          (lt_min (lt_min (half_pos hδb) (half_pos hεb)) (by linarith [hab]))
        have hτ_δa : τ ≤ δa / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hτ_εa : τ ≤ εa / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hτ_δb : τ ≤ δb / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        have hτ_εb : τ ≤ εb / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        have hτ_ba : τ ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_right _ _)
        have haτ : a + τ ∈ Ioo a b := ⟨by linarith, by linarith⟩
        have hbτ : b - τ ∈ Ioo a b := ⟨by linarith, by linarith⟩
        have h1_out : γ (a + τ) ∈ _root_.ODE.planarJordanOutside C_bc := ha_out
          ⟨hδa_ball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]; linarith [hδa]),
            hℓa_pos (a + τ) ⟨by linarith, by linarith [hεa]⟩⟩
        have h2_in : γ (b - τ) ∈ _root_.ODE.planarJordanInside C_bc := (hb_um hUm)
          ⟨hδb_ball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
                        linarith [hδb]),
            hℓb_neg (b - τ) ⟨by linarith [hεb], by linarith⟩⟩
        rcases hab_split with h_all_in | h_all_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_bc)) (h_all_in ⟨a + τ, haτ, rfl⟩) h1_out
        · exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside
            C_bc)) h2_in (h_all_out ⟨b - τ, hbτ, rfl⟩)
    rcases lt_or_gt_of_ne hne_ab with hab_lt | hab_gt
    · rcases lt_or_gt_of_ne hne_bc with hbc_lt | hbc_gt
      · exact Or.inl ⟨hab_lt, hbc_lt⟩
      · exfalso
        rcases lt_or_gt_of_ne hne_ac with hac_lt | hac_gt
        · exact h_not_between_ab ⟨min_lt_iff.mpr (Or.inl hac_lt), lt_max_iff.mpr (Or.inr hbc_gt)⟩
        · exact h_not_between_bc ⟨min_lt_iff.mpr (Or.inr hac_gt), lt_max_iff.mpr (Or.inl hab_lt)⟩
    · rcases lt_or_gt_of_ne hne_bc with hbc_lt | hbc_gt
      · exfalso
        rcases lt_or_gt_of_ne hne_ac with hac_lt | hac_gt
        · exact h_not_between_bc ⟨min_lt_iff.mpr (Or.inl hab_gt), lt_max_iff.mpr (Or.inr hac_lt)⟩
        · exact h_not_between_ab ⟨min_lt_iff.mpr (Or.inr hbc_lt), lt_max_iff.mpr (Or.inl hac_gt)⟩
      · exact Or.inr ⟨hbc_gt, hab_gt⟩
  -- Finiteness of A = {t ∈ Icc t₁ t₃ | γ t ∈ transSeg} and induction via orderIsoOfFin
  let A : Set ℝ := {t ∈ Icc t₁ t₃ | γ t ∈ transSeg}
  have htransSeg_closed : IsClosed transSeg := by
    have heq : transSeg = (fun s : ℝ ↦ w + s • n) '' Icc (-δ) δ := by
      ext p; simp [transSeg, eq_comm]
    rw [heq]
    exact (isCompact_Icc.image (by fun_prop : Continuous fun s : ℝ ↦ w + s • n)).isClosed
  have hA_comp : IsCompact A :=
    isCompact_Icc.inter_right (htransSeg_closed.preimage hγ.continuous)
  have hA_fin : A.Finite := by
    have hcov : ∀ t ∈ A, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ A ∩ U ⊆ {t} := fun t ht ↦ by
      obtain ⟨ε, hε, hneg, hpos⟩ := hℓ_pos_near t ht.2
      refine ⟨Ioo (t - ε) (t + ε), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
      rintro u ⟨⟨_, ⟨su, _, hγu⟩⟩, hu⟩
      by_contra hne
      have hℓu : ℓ (γ u) = 0 := by
        rw [hγu]
        simp only [ℓ, add_sub_cancel_left, planarDot_eq, n, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hneg u ⟨hu.1.le, hlt⟩]
      · linarith [hpos u ⟨hgt, hu.2.le⟩]
    choose U hU_open hU_mem hU_sub using fun t : A ↦ hcov t.val t.property
    obtain ⟨F, hF⟩ := hA_comp.elim_finite_subcover (fun t : A ↦ U t) (fun t ↦ hU_open t)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem ⟨x, hx⟩⟩)
    refine (F.finite_toSet.image Subtype.val).subset fun x hx ↦ ?_
    obtain ⟨t, htF, hxt⟩ := mem_iUnion₂.mp (hF hx)
    have heq : x = t.val := mem_singleton_iff.mp (hU_sub t ⟨hx, hxt⟩)
    exact heq ▸ ⟨t, htF, rfl⟩
  let Sfin : Finset ℝ := hA_fin.toFinset
  let m := Sfin.card
  let e := Sfin.orderIsoOfFin rfl
  have hm_ge3 : 3 ≤ m := by
    have ht1_mem : t₁ ∈ Sfin := hA_fin.mem_toFinset.mpr ⟨⟨le_rfl, (ht₁₂.trans ht₂₃).le⟩,
      ⟨s₁, hs₁, hγ₁⟩⟩
    have ht2_mem : t₂ ∈ Sfin := hA_fin.mem_toFinset.mpr ⟨⟨ht₁₂.le, ht₂₃.le⟩, ⟨s₂, hs₂, hγ₂⟩⟩
    have ht3_mem : t₃ ∈ Sfin := hA_fin.mem_toFinset.mpr ⟨⟨(ht₁₂.trans ht₂₃).le, le_rfl⟩,
      ⟨s₃, hs₃, hγ₃⟩⟩
    have hsub : ({t₁, t₂, t₃} : Finset ℝ) ⊆ Sfin := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({t₁, t₂, t₃} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ht₂₃.ne]
      · simp [ht₁₂.ne, (ht₁₂.trans ht₂₃).ne]
    exact hcard ▸ Finset.card_le_card hsub
  have he_mem : ∀ i : Fin m, (e i : ℝ) ∈ A := fun i ↦
    hA_fin.mem_toFinset.mp (e i).property
  let σ : Fin m → ℝ := fun i ↦ Classical.choose (he_mem i).2
  have hσ_spec : ∀ i : Fin m, σ i ∈ Icc (-δ) δ ∧ γ (e i : ℝ) = w + σ i • n := fun i ↦
    Classical.choose_spec (he_mem i).2
  have hconsec_idx : ∀ k : ℕ, ∀ hk2 : k + 2 < m,
      (σ ⟨k, by omega⟩ < σ ⟨k + 1, by omega⟩ ∧ σ ⟨k + 1, by omega⟩ < σ ⟨k + 2, by omega⟩) ∨
      (σ ⟨k + 2, by omega⟩ < σ ⟨k + 1, by omega⟩ ∧ σ ⟨k + 1, by omega⟩ < σ ⟨k, by omega⟩) := by
    intro k hk2
    let i0 : Fin m := ⟨k, by omega⟩
    let i1 : Fin m := ⟨k + 1, by omega⟩
    let i2 : Fin m := ⟨k + 2, by omega⟩
    have h01 : (e i0 : ℝ) < (e i1 : ℝ) := e.strictMono (show i0 < i1 by simp [i0, i1])
    have h12 : (e i1 : ℝ) < (e i2 : ℝ) := e.strictMono (show i1 < i2 by simp [i1, i2])
    have hmiss01 : ∀ t ∈ Ioo (e i0 : ℝ) (e i1 : ℝ), γ t ∉ transSeg := fun t ht hγt ↦ by
      have htA : t ∈ Sfin := hA_fin.mem_toFinset.mpr
        ⟨⟨(he_mem i0).1.1.trans ht.1.le, ht.2.le.trans (he_mem i1).1.2⟩, hγt⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨t, htA⟩
      have h_lt0 : i0 < j :=
        e.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by simpa [hj] using ht.1))
      have h_lt1 : j < i1 :=
        e.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by simpa [hj] using ht.2))
      simp only [Fin.lt_def, i0, i1] at h_lt0 h_lt1
      omega
    have hmiss12 : ∀ t ∈ Ioo (e i1 : ℝ) (e i2 : ℝ), γ t ∉ transSeg := fun t ht hγt ↦ by
      have htA : t ∈ Sfin := hA_fin.mem_toFinset.mpr
        ⟨⟨(he_mem i1).1.1.trans ht.1.le, ht.2.le.trans (he_mem i2).1.2⟩, hγt⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨t, htA⟩
      have h_lt1 : i1 < j :=
        e.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by simpa [hj] using ht.1))
      have h_lt2 : j < i2 :=
        e.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by simpa [hj] using ht.2))
      simp only [Fin.lt_def, i1, i2] at h_lt1 h_lt2
      omega
    exact hconsec (e i0) (e i1) (e i2) (σ i0) (σ i1) (σ i2) h01 h12
      (hσ_spec i0).1 (hσ_spec i1).1 (hσ_spec i2).1
      (hσ_spec i0).2 (hσ_spec i1).2 (hσ_spec i2).2 hmiss01 hmiss12
  have hσ_ne01 : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := fun heq ↦ by
    have h1 := (hσ_spec ⟨0, by omega⟩).2.trans (by rw [heq, ← (hσ_spec ⟨1, by omega⟩).2])
    have := e.injective (Subtype.ext (hinj h1))
    simp at this
  have h_all_mono_or_anti : (∀ i j : Fin m, i < j → σ i < σ j) ∨
      (∀ i j : Fin m, i < j → σ j < σ i) := by
    have h_step : ∀ P : (∀ k : ℕ, k + 1 < m → Prop),
        (∀ k hk, P k hk) → ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b →
        ∀ (R : ℝ → ℝ → Prop), IsTrans ℝ R →
        (∀ k (hk : k + 1 < m), R (σ ⟨k, by omega⟩) (σ ⟨k + 1, by omega⟩)) →
        R (σ ⟨a, ha⟩) (σ ⟨b, hb⟩) := by
      intro _ _ a b ha hb hab R _ hR
      induction b generalizing a with
      | zero => omega
      | succ b ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
        · exact hR a hb
        · exact _root_.trans (ih a ha (by omega) hlt hR) (hR b hb)
    rcases lt_or_gt_of_ne hσ_ne01 with h01_lt | h01_gt
    · have hstep : ∀ k (hk : k + 1 < m), σ ⟨k, by omega⟩ < σ ⟨k + 1, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; exact h01_lt
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          rcases hconsec_idx k hk with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · linarith
      left
      intro i j hij
      exact h_step (fun _ _ ↦ True) (fun _ _ ↦ trivial) i.val j.val i.isLt j.isLt hij (· < ·)
        ⟨fun _ _ _ ↦ lt_trans⟩ hstep
    · have hstep : ∀ k (hk : k + 1 < m), σ ⟨k + 1, by omega⟩ < σ ⟨k, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; exact h01_gt
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          rcases hconsec_idx k hk with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith
          · exact h1
      right
      intro i j hij
      have := h_step (fun _ _ ↦ True) (fun _ _ ↦ trivial) i.val j.val i.isLt j.isLt hij (· > ·)
        ⟨fun _ _ _ a b ↦ lt_trans b a⟩ hstep
      exact this
  obtain ⟨i1, hi1⟩ := e.surjective ⟨t₁, hA_fin.mem_toFinset.mpr
    ⟨⟨le_rfl, (ht₁₂.trans ht₂₃).le⟩, ⟨s₁, hs₁, hγ₁⟩⟩⟩
  obtain ⟨i2, hi2⟩ := e.surjective ⟨t₂, hA_fin.mem_toFinset.mpr
    ⟨⟨ht₁₂.le, ht₂₃.le⟩, ⟨s₂, hs₂, hγ₂⟩⟩⟩
  obtain ⟨i3, hi3⟩ := e.surjective ⟨t₃, hA_fin.mem_toFinset.mpr
    ⟨⟨(ht₁₂.trans ht₂₃).le, le_rfl⟩, ⟨s₃, hs₃, hγ₃⟩⟩⟩
  have h12_idx : i1 < i2 := e.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
    simpa [congrArg Subtype.val hi1, congrArg Subtype.val hi2] using ht₁₂))
  have h23_idx : i2 < i3 := e.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
    simpa [congrArg Subtype.val hi2, congrArg Subtype.val hi3] using ht₂₃))
  have hσ_eq : ∀ {i : Fin m} {t s : ℝ}, (e i : ℝ) = t → γ t = w + s • n → σ i = s := by
    intro i t s heq hγt
    have hsmul : (σ i - s) • n = 0 := by
      have := add_left_cancel (((hσ_spec i).2.symm.trans (by rw [heq, hγt])))
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp hsmul with h0 | h0
    · linarith
    · exact (hn0 h0).elim
  have hσ1 := hσ_eq (congrArg Subtype.val hi1) hγ₁
  have hσ2 := hσ_eq (congrArg Subtype.val hi2) hγ₂
  have hσ3 := hσ_eq (congrArg Subtype.val hi3) hγ₃
  rcases h_all_mono_or_anti with hmono | hanti
  · left; rw [← hσ1, ← hσ2, ← hσ3]; exact ⟨hmono i1 i2 h12_idx, hmono i2 i3 h23_idx⟩
  · right; rw [← hσ1, ← hσ2, ← hσ3]; exact ⟨hanti i2 i3 h23_idx, hanti i1 i2 h12_idx⟩

end PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity
