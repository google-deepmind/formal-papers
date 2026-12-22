/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MeasureDifferential.Spectrum

import PaperLib.Analysis.Spectral.FormPerturbation
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Sturm Nodal Structure for Dirichlet MDE Eigenfunctions on `[a, b]`

Sturm nodal oscillation properties for the first two Dirichlet eigenfunctions of the measure
differential eigenvalue problem `d y• + λ y dt + y dμ = 0` on `[a, b]`
(`y(a) = y(b) = 0`, `μ : RadonSignedMeasure (Icc a b)`):

1. **Eigenvalue separation and ground-state strict sign**: `ODE.mdeEigenvalue_zero_lt_one`,
   `ODE.mde_groundState_ne_zero_on_Ioo`, `ODE.mde_groundState_pos_or_neg_on_Ioo`.
2. **Second eigenfunction unique interior node and sign change**:
   `ODE.mde_second_eigenfunction_unique_zero`.

## References

* Gang Meng, Yuzhou Tian, Bing Xie, Meirong Zhang, *Characterization of Maximizers for Sums of
  the First Two Eigenvalues of Sturm-Liouville Operators*, arXiv:2603.06019 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace ODE

section NodalStructure

variable {a b : ℝ}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma eq_zero_of_eigenfunction_eqOn_zero_Ioo (hab : a < b)
    (μ : RadonSignedMeasure (Icc a b)) (lam : ℝ)
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v = lam * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ)
    {p q : ℝ} (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b)
    (hzero : ∀ (t : ℝ) (ht : t ∈ Ioo p q),
      h10RepL hab u ⟨t, hap.trans ht.1.le, ht.2.le.trans hqb⟩ = 0) :
    u = 0 := by
  obtain ⟨z₀, dy, hsol, _, _⟩ :=
    (sturmForm_eigenvalue_iff_isMeasureDiffEqSol hab μ lam u).1 hu_eq
  let y : ℝ → ℝ := fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)
  let t₀ : ℝ := (p + q) / 2
  have ht₀_pq : t₀ ∈ Ioo p q := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have ht₀_ab : t₀ ∈ Ioo a b := ⟨hap.trans_lt ht₀_pq.1, ht₀_pq.2.trans_le hqb⟩
  have hy_t₀ : y t₀ = 0 := by
    dsimp only [y]
    rw [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self ht₀_ab)]
    exact hzero t₀ ht₀_pq
  have hd1 : HasDerivWithinAt y (dy t₀) (Ici t₀) t₀ :=
    hasDerivWithinAt_right_of_isMeasureDiffEqSol hsol ht₀_ab
  have hd2 : HasDerivWithinAt y 0 (Ici t₀) t₀ := by
    refine (hasDerivWithinAt_const t₀ (Ici t₀) (0 : ℝ)).congr_of_eventuallyEq ?_ hy_t₀
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀_pq)] with s hs
    dsimp only [y]
    rw [Set.projIcc_of_mem hab.le ⟨hap.trans hs.1.le, hs.2.le.trans hqb⟩]
    exact hzero s hs
  have hdy_t₀ : dy t₀ = 0 := (uniqueDiffWithinAt_Ici t₀).eq_deriv (Ici t₀) hd1 hd2
  obtain ⟨hy_all, _, _, _⟩ :=
    eqOn_zero_of_isMeasureDiffEqSol_zero_at hab.le hsol (Ioo_subset_Icc_self ht₀_ab) hy_t₀ hdy_t₀
  refine h10RepL_injective hab (ContinuousMap.ext fun t ↦ ?_)
  rw [map_zero, zero_apply]
  have h := hy_all t.property
  dsimp only [y, Pi.zero_apply] at h
  rwa [Set.projIcc_of_mem hab.le t.property] at h

private lemma exists_left_split_of_h10RepL (hab : a < b) {c : ℝ} (hac : a < c) (hcb : c < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huc : h10RepL hab u ⟨c, hac.le, hcb.le⟩ = 0) :
    ∃ vL : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∀ t : Icc a b, h10RepL hab vL t = if t.val ≤ c then h10RepL hab u t else 0) ∧
      (TauCeti.W1p.gradient vL.val =ᵐ[volume.restrict (Ioo a b)]
        (Ioo a c).indicator (TauCeti.W1p.gradient u.val)) := by
  let f : ℝ → ℝ := fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)
  let fL : ℝ → ℝ := fun t ↦ if t ≤ c then f t else 0
  let gL : ℝ → ℝ := (Ioo a c).indicator (TauCeti.W1p.gradient u.val)
  have hgL_mem : MemLp gL 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp (TauCeti.W1p.gradient u.val)).indicator measurableSet_Ioo.nullMeasurableSet
  have hgL_int : IntervalIntegrable gL volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hgL_mem.integrable one_le_two
  have hint_eq_fL : ∀ t ∈ Icc a b, ∫ s in a..t, gL s = fL t := by
    have hint_le_c : ∀ (t : ℝ) (ht : t ∈ Icc a b), t ≤ c →
        ∫ s in a..t, gL s = h10RepL hab u ⟨t, ht.1, ht.2⟩ := by
      intro t ht htc
      have hae_g : ∀ᵐ s ∂volume, s ∈ Ioc a t → gL s = TauCeti.W1p.gradient u.val s := by
        have hne_c : ∀ᵐ s : ℝ ∂volume, s ≠ c := ae_iff.2 (by simp)
        filter_upwards [hne_c] with s hsc hs
        have hsc_lt : s < c := lt_of_le_of_ne (hs.2.trans htc) hsc
        dsimp only [gL]
        exact Set.indicator_of_mem (s := Ioo a c) ⟨hs.1, hsc_lt⟩ _
      rw [intervalIntegral.integral_of_le ht.1, setIntegral_congr_ae measurableSet_Ioc hae_g,
        ← intervalIntegral.integral_of_le ht.1,
        TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u.val
          ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht.1, ht.2⟩,
        ← DFunLike.congr_fun (h10RepL_apply hab u) ⟨t, ht.1, ht.2⟩,
        ← DFunLike.congr_fun (h10RepL_apply hab u) ⟨a, left_mem_Icc.2 hab.le⟩,
        h10RepL_left, sub_zero]
    intro t ht
    by_cases htc : t ≤ c
    · simp only [fL, f, ite_eq_left_iff.mpr (fun hnot ↦ (hnot htc).elim),
        Set.projIcc_of_mem hab.le ht]
      exact hint_le_c t ht htc
    · have hct : c < t := not_le.1 htc
      simp only [fL, ite_eq_right_iff.mpr (fun h ↦ (htc h).elim)]
      have h1 : IntervalIntegrable gL volume a c :=
        hgL_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hab.le]; exact ⟨hac.le, hcb.le⟩))
      have h2 : IntervalIntegrable gL volume c t :=
        hgL_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hab.le]; exact ⟨hac.le, hcb.le⟩)
          (by rw [uIcc_of_le hab.le]; exact ht))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        hint_le_c c ⟨hac.le, hcb.le⟩ le_rfl, huc, zero_add, intervalIntegral.integral_of_le hct.le]
      have hg0 : Set.EqOn gL 0 (Ioc c t) := fun s hs ↦
        Set.indicator_of_notMem (s := Ioo a c) (fun h : s ∈ Ioo a c ↦ hs.1.not_gt h.2) _
      rw [setIntegral_congr_fun measurableSet_Ioc hg0]; simp
  have hfL_ac : AbsolutelyContinuousOnInterval fL a b :=
    (hgL_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr fun t ht ↦ by
      rw [uIcc_of_le hab.le] at ht
      exact hint_eq_fL t ht
  have hderiv_ae : deriv fL =ᵐ[volume.restrict (Ioo a b)] gL := by
    have hne_c : ∀ᵐ t : ℝ ∂volume, t ≠ c := ae_iff.2 (by simp)
    have hfun_f :
        (fun s ↦ TauCeti.W1p.intervalRepresentativeL hab u.val (Set.projIcc a b hab.le s)) =
          f := by
      rw [← h10RepL_apply hab u]
    filter_upwards
      [ae_restrict_of_ae (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u.val),
        ae_restrict_of_ae hne_c, ae_restrict_mem measurableSet_Ioo] with t hder htc ht_ab
    rw [hfun_f] at hder
    have hder' : HasDerivAt f (TauCeti.W1p.gradient u.val t) t :=
      hder (by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self ht_ab)
    rcases lt_or_gt_of_ne htc with hlt | hgt
    · have heq : fL =ᶠ[𝓝 t] f :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht_ab.1, hlt⟩) fun s hs ↦
          ite_eq_left_iff.mpr fun (hnot : ¬ s ≤ c) ↦ (hnot hs.2.le).elim
      rw [(hder'.congr_of_eventuallyEq heq).deriv]
      dsimp only [gL]
      exact (Set.indicator_of_mem (s := Ioo a c) ⟨ht_ab.1, hlt⟩
        (TauCeti.W1p.gradient u.val : ℝ → ℝ)).symm
    · have heq : fL =ᶠ[𝓝 t] (fun _ : ℝ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, ht_ab.2⟩) fun s hs ↦
          ite_eq_right_iff.mpr fun (hle : s ≤ c) ↦ (hle.not_gt hs.1).elim
      rw [((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq).deriv]
      dsimp only [gL]
      exact (Set.indicator_of_notMem (s := Ioo a c) (fun h : t ∈ Ioo a c ↦ hgt.not_gt h.2)
        (TauCeti.W1p.gradient u.val : ℝ → ℝ)).symm
  have hdfL_mem : MemLp (deriv fL) 2 (volume.restrict (Ioo a b)) :=
    hgL_mem.ae_eq hderiv_ae.symm
  obtain ⟨wL, hwL, _⟩ := TauCeti.W1p.existsUnique_intervalRepresentativeL_eq hab hfL_ac hdfL_mem
  have hwL_mem : wL ∈ TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hab,
      TauCeti.W1p.intervalTraceL_apply, hwL ⟨a, left_mem_Icc.2 hab.le⟩,
      hwL ⟨b, right_mem_Icc.2 hab.le⟩]
    have hfa : fL a = 0 := by
      dsimp only [fL, f]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hac.le).elim),
        Set.projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), h10RepL_left hab u]
    have hfb : fL b = 0 := by
      dsimp only [fL]
      exact ite_eq_right_iff.mpr fun (hle : b ≤ c) ↦ (hle.not_gt hcb).elim
    rw [hfa, hfb]; rfl
  let vL : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := ⟨wL, hwL_mem⟩
  refine ⟨vL, fun t ↦ ?_, ?_⟩
  · rw [h10RepL_apply, hwL t]
    simp only [fL, f, Set.projIcc_of_mem hab.le t.property]
  · have hae : TauCeti.W1p.gradient vL.val =ᵐ[volume.restrict (Ioo a b)] deriv fL := by
      filter_upwards
        [ae_restrict_of_ae (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab vL.val),
          ae_restrict_mem measurableSet_Ioo] with t hder ht_ab
      have heq :
          (fun s ↦
            TauCeti.W1p.intervalRepresentativeL hab vL.val (Set.projIcc a b hab.le s)) =ᶠ[
            𝓝 t] fL :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_ab) fun s hs ↦ by
          rw [← h10RepL_apply hab vL]
          dsimp only
          rw [h10RepL_apply, hwL]
          simp only [fL, f, Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self hs)]
      have hder_t := hder (by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self ht_ab)
      exact (hder_t.congr_of_eventuallyEq heq.symm).deriv.symm
    exact hae.trans hderiv_ae

private lemma h10RepL_eq_zero_iff_of_eq_ite_le (hab : a < b) {c : ℝ} (hac : a < c) (hcb : c < b)
    {u vL : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (huc : h10RepL hab u ⟨c, hac.le, hcb.le⟩ = 0)
    (hvL_rep : ∀ t : Icc a b, h10RepL hab vL t = if t.val ≤ c then h10RepL hab u t else 0) :
    vL = 0 ↔ ∀ (t : ℝ) (ht : t ∈ Ioo a c),
      h10RepL hab u ⟨t, ht.1.le, ht.2.le.trans hcb.le⟩ = 0 := by
  constructor
  · intro hvL0 t ht
    have h := hvL_rep ⟨t, ht.1.le, ht.2.le.trans hcb.le⟩
    rw [hvL0, (h10RepL hab).map_zero, zero_apply,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.2.le).elim] at h
    exact h.symm
  · intro hzero
    suffices h : h10RepL hab vL = 0 from
      h10RepL_injective hab (h.trans (h10RepL hab).map_zero.symm)
    ext t
    rw [hvL_rep t, zero_apply]
    split_ifs with htc
    · rcases t.property.1.eq_or_lt with hat | hat
      · rw [show t = ⟨a, left_mem_Icc.2 hab.le⟩ from Subtype.ext hat.symm, h10RepL_left]
      · rcases htc.eq_or_lt with htc_eq | htc_lt
        · rw [show t = ⟨c, hac.le, hcb.le⟩ from Subtype.ext htc_eq, huc]
        · exact hzero t.val ⟨hat, htc_lt⟩
    · rfl

private lemma h10RepL_eq_zero_iff_of_eq_ite_ge (hab : a < b) {c : ℝ} (hac : a < c) (hcb : c < b)
    {u vR : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (huc : h10RepL hab u ⟨c, hac.le, hcb.le⟩ = 0)
    (hvR_rep : ∀ t : Icc a b, h10RepL hab vR t = if c ≤ t.val then h10RepL hab u t else 0) :
    vR = 0 ↔ ∀ (t : ℝ) (ht : t ∈ Ioo c b),
      h10RepL hab u ⟨t, hac.le.trans ht.1.le, ht.2.le⟩ = 0 := by
  constructor
  · intro hvR0 t ht
    have h := hvR_rep ⟨t, hac.le.trans ht.1.le, ht.2.le⟩
    rw [hvR0, (h10RepL hab).map_zero, zero_apply,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.1.le).elim] at h
    exact h.symm
  · intro hzero
    suffices h : h10RepL hab vR = 0 from
      h10RepL_injective hab (h.trans (h10RepL hab).map_zero.symm)
    ext t
    rw [hvR_rep t, zero_apply]
    split_ifs with hct
    · rcases hct.eq_or_lt with hct_eq | hct_lt
      · rw [show t = ⟨c, hac.le, hcb.le⟩ from Subtype.ext hct_eq.symm, huc]
      · rcases t.property.2.eq_or_lt with htb | htb
        · rw [show t = ⟨b, right_mem_Icc.2 hab.le⟩ from Subtype.ext htb, h10RepL_right]
        · exact hzero t.val ⟨hct_lt, htb⟩
    · rfl

private lemma split_at_zero_of_h10RepL (hab : a < b) {c : ℝ} (hac : a < c) (hcb : c < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (huc : h10RepL hab u ⟨c, hac.le, hcb.le⟩ = 0) :
    ∃ vL vR : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      vL + vR = u ∧
      (∀ t : Icc a b, h10RepL hab vL t = if t.val ≤ c then h10RepL hab u t else 0) ∧
      (∀ t : Icc a b, h10RepL hab vR t = if c ≤ t.val then h10RepL hab u t else 0) ∧
      (TauCeti.W1p.gradient vL.val =ᵐ[volume.restrict (Ioo a b)]
        (Ioo a c).indicator (TauCeti.W1p.gradient u.val)) ∧
      (TauCeti.W1p.gradient vR.val =ᵐ[volume.restrict (Ioo a b)]
        (Ioo c b).indicator (TauCeti.W1p.gradient u.val)) ∧
      ⟪TauCeti.W1p0.valueL vL, TauCeti.W1p0.valueL vR⟫_ℝ = 0 ∧
      ⟪TauCeti.W1p.gradient vL.val, TauCeti.W1p.gradient vR.val⟫_ℝ = 0 ∧
      (∀ μ, sturmForm hab μ vL vR = 0) ∧
      (vL = 0 ↔ ∀ (t : ℝ) (ht : t ∈ Ioo a c),
        h10RepL hab u ⟨t, ht.1.le, ht.2.le.trans hcb.le⟩ = 0) ∧
      (vR = 0 ↔ ∀ (t : ℝ) (ht : t ∈ Ioo c b),
        h10RepL hab u ⟨t, hac.le.trans ht.1.le, ht.2.le⟩ = 0) := by
  obtain ⟨vL, hvL_rep, hvL_grad⟩ := exists_left_split_of_h10RepL hab hac hcb u huc
  let vR : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := u - vL
  have hvR_rep : ∀ t : Icc a b,
      h10RepL hab vR t = if c ≤ t.val then h10RepL hab u t else 0 := fun t ↦ by
    simp only [vR, map_sub, sub_apply, hvL_rep]
    rcases lt_trichotomy t.val c with hlt | heq | hgt
    · simp [hlt.le, not_le.2 hlt]
    · have ht_eq : t = ⟨c, hac.le, hcb.le⟩ := Subtype.ext heq
      rw [ht_eq, huc]; simp
    · simp [not_le.2 hgt, hgt.le]
  have hvR_grad : TauCeti.W1p.gradient vR.val =ᵐ[volume.restrict (Ioo a b)]
      (Ioo c b).indicator (TauCeti.W1p.gradient u.val) := by
    have hgrad_sub : TauCeti.W1p.gradient vR.val =
        TauCeti.W1p.gradient u.val - TauCeti.W1p.gradient vL.val :=
      map_sub TauCeti.W1p.gradient u.val vL.val
    rw [hgrad_sub]
    have hcoe := Lp.coeFn_sub (TauCeti.W1p.gradient u.val) (TauCeti.W1p.gradient vL.val)
    have hne_c : ∀ᵐ t : ℝ ∂volume, t ≠ c := ae_iff.2 (by simp)
    filter_upwards [hcoe, hvL_grad, ae_restrict_of_ae hne_c, ae_restrict_mem measurableSet_Ioo]
      with t hsub_t hvl_t htc ht_ab
    rw [hsub_t, Pi.sub_apply, hvl_t]
    rcases lt_or_gt_of_ne htc with hlt | hgt
    · have hnot : t ∉ Ioo c b := fun h ↦ hlt.not_gt h.1
      rw [Set.indicator_of_mem (s := Ioo a c) ⟨ht_ab.1, hlt⟩,
        Set.indicator_of_notMem (s := Ioo c b) hnot, sub_self]
    · have hnot : t ∉ Ioo a c := fun h ↦ hgt.not_gt h.2
      rw [Set.indicator_of_notMem (s := Ioo a c) hnot,
        Set.indicator_of_mem (s := Ioo c b) ⟨hgt, ht_ab.2⟩, sub_zero]
  have hprod_zero : ∀ s : ℝ,
      h10RepL hab vL (Set.projIcc a b hab.le s) *
        h10RepL hab vR (Set.projIcc a b hab.le s) = 0 := fun s ↦ by
    rw [hvL_rep, hvR_rep]
    let x := (Set.projIcc a b hab.le s).val
    change (if x ≤ c then h10RepL hab u _ else 0) * (if c ≤ x then h10RepL hab u _ else 0) = 0
    rcases lt_trichotomy x c with hlt | heq | hgt
    · simp [not_le.2 hlt]
    · have hpt : Set.projIcc a b hab.le s = ⟨c, hac.le, hcb.le⟩ := Subtype.ext heq
      rw [hpt, huc]; simp
    · simp [not_le.2 hgt]
  have hortho_val : ⟪TauCeti.W1p0.valueL vL, TauCeti.W1p0.valueL vR⟫_ℝ = 0 := by
    rw [inner_valueL_eq_intervalIntegral_h10RepL hab]
    exact (intervalIntegral.integral_congr fun s _ ↦ hprod_zero s).trans
      intervalIntegral.integral_zero
  have hortho_grad : ⟪TauCeti.W1p.gradient vL.val, TauCeti.W1p.gradient vR.val⟫_ℝ = 0 := by
    rw [inner_gradient_eq_intervalIntegral hab, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    have hae0 : (fun t ↦ TauCeti.W1p.gradient vL.val t * TauCeti.W1p.gradient vR.val t) =ᵐ[
        volume.restrict (Ioo a b)] 0 := by
      filter_upwards [hvL_grad, hvR_grad] with t h1 h2
      rw [Pi.zero_apply, h1, h2]
      by_cases htc : t < c
      · have hnot : t ∉ Ioo c b := fun h ↦ htc.not_gt h.1
        rw [Set.indicator_of_notMem (s := Ioo c b) hnot, mul_zero]
      · have hnot : t ∉ Ioo a c := fun h ↦ htc h.2
        rw [Set.indicator_of_notMem (s := Ioo a c) hnot, zero_mul]
    calc ∫ t in Ioo a b, TauCeti.W1p.gradient vL.val t * TauCeti.W1p.gradient vR.val t
        = ∫ _ in Ioo a b, (0 : ℝ) := integral_congr_ae (hae0.mono fun _ h ↦ h)
      _ = 0 := integral_zero (α := ℝ) (G := ℝ)
  have hortho_form : ∀ μ, sturmForm hab μ vL vR = 0 := fun μ ↦ by
    rw [sturmForm_def, hortho_grad, zero_sub, neg_eq_zero, ← mdeIntegral_zero_fun μ (Icc a b)]
    exact mdeIntegral_congr_Icc μ (fun s _ ↦ hprod_zero s) (Icc a b)
  exact ⟨vL, vR, add_sub_cancel vL u, hvL_rep, hvR_rep, hvL_grad, hvR_grad,
    hortho_val, hortho_grad, hortho_form,
    h10RepL_eq_zero_iff_of_eq_ite_le hab hac hcb huc hvL_rep,
    h10RepL_eq_zero_iff_of_eq_ite_ge hab hac hcb huc hvR_rep⟩

/-- Strict inequality between the first two Dirichlet MDE eigenvalues: `λ₀(μ) < λ₁(μ)`. -/
theorem mdeEigenvalue_zero_lt_one (hab : a < b) (μ : RadonSignedMeasure (Icc a b)) :
    mdeEigenvalue hab μ 0 < mdeEigenvalue hab μ 1 :=
  mdeEigenvalue_strictMono hab μ zero_lt_one

/-- Every nonzero ground-state eigenfunction (`m = 0`) of `d y• + λ y dt + y dμ = 0` has no
interior zeros on `(a, b)`. -/
theorem mde_groundState_ne_zero_on_Ioo (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : u ≠ 0)
    (hu_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v =
        mdeEigenvalue hab μ 0 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∀ (t : ℝ) (ht : t ∈ Ioo a b), h10RepL hab u ⟨t, Ioo_subset_Icc_self ht⟩ ≠ 0 := by
  intro c hc huc
  obtain ⟨vL, vR, hsum, hvL_rep, hvR_rep, _, _, hortho_val, _, hortho_form, hvL_zero, hvR_zero⟩ :=
    split_at_zero_of_h10RepL hab hc.1 hc.2 u huc
  have hvL_ne : vL ≠ 0 := fun h0 ↦ hu
    (eq_zero_of_eigenfunction_eqOn_zero_Ioo hab μ (mdeEigenvalue hab μ 0) hu_eq
      le_rfl hc.1 hc.2.le (hvL_zero.1 h0))
  have hvR_ne : vR ≠ 0 := fun h0 ↦ hu
    (eq_zero_of_eigenfunction_eqOn_zero_Ioo hab μ (mdeEigenvalue hab μ 0) hu_eq
      hc.1.le hc.2 le_rfl (hvR_zero.1 h0))
  let lam₀ := mdeEigenvalue hab μ 0
  have hlowL : lam₀ * ‖TauCeti.W1p0.valueL vL‖ ^ 2 ≤ sturmForm hab μ vL vL :=
    mdeEigenvalue_zero_mul_le_sturmForm hab μ vL
  have hlowR : lam₀ * ‖TauCeti.W1p0.valueL vR‖ ^ 2 ≤ sturmForm hab μ vR vR :=
    mdeEigenvalue_zero_mul_le_sturmForm hab μ vR
  have hform_sum : sturmForm hab μ u u = sturmForm hab μ vL vL + sturmForm hab μ vR vR := by
    rw [← hsum, ← sturmFormL_apply hab μ (vL + vR) (vL + vR)]
    have h2 : sturmFormL hab μ (vL + vR) (vL + vR) =
        sturmForm hab μ vL vL + sturmForm hab μ vR vL +
          (sturmForm hab μ vL vR + sturmForm hab μ vR vR) := by
      simp only [map_add, add_apply, sturmFormL_apply]
    rw [h2, sturmForm_symm hab μ vR vL, hortho_form μ]; ring
  have hnorm_sum : ‖TauCeti.W1p0.valueL u‖ ^ 2 =
      ‖TauCeti.W1p0.valueL vL‖ ^ 2 + ‖TauCeti.W1p0.valueL vR‖ ^ 2 := by
    rw [← hsum, map_add, norm_add_sq_real, hortho_val]; ring
  have hu_ray : sturmForm hab μ u u = lam₀ * ‖TauCeti.W1p0.valueL u‖ ^ 2 := by
    simpa [real_inner_self_eq_norm_sq] using hu_eq u
  have heqL : sturmForm hab μ vL vL = lam₀ * ‖TauCeti.W1p0.valueL vL‖ ^ 2 := by
    have hlin : lam₀ * ‖TauCeti.W1p0.valueL u‖ ^ 2 =
        lam₀ * ‖TauCeti.W1p0.valueL vL‖ ^ 2 + lam₀ * ‖TauCeti.W1p0.valueL vR‖ ^ 2 := by
      rw [hnorm_sum]; ring
    linarith only [hlowL, hlowR, hform_sum, hu_ray, hlin]
  have hnormL_ne : ‖TauCeti.W1p0.valueL vL‖ ≠ 0 := fun h0 ↦ hvL_ne
    (valueL_h10_injective (by rw [norm_eq_zero.1 h0, map_zero]))
  let wL : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (‖TauCeti.W1p0.valueL vL‖)⁻¹ • vL
  have hwL_norm : ‖TauCeti.W1p0.valueL wL‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ hnormL_ne]
  have hwL_form : sturmForm hab μ wL wL = lam₀ := by
    rw [← sturmFormL_apply hab μ wL wL]
    simp only [wL, map_smul, smul_apply, smul_eq_mul, sturmFormL_apply, heqL]
    field_simp [hnormL_ne]
  have hwL_eig := (sturmForm_eq_mdeEigenvalue_zero_iff hab μ hwL_norm).1 hwL_form
  have hwL_ne : wL ≠ 0 := fun h0 ↦ by simp [h0] at hwL_norm
  refine hwL_ne (eq_zero_of_eigenfunction_eqOn_zero_Ioo hab μ lam₀ hwL_eig hc.1.le hc.2 le_rfl ?_)
  intro t ht
  simp only [wL, map_smul, smul_apply, smul_eq_mul]
  rw [hvL_rep ⟨t, hc.1.le.trans ht.1.le, ht.2.le⟩,
    ite_eq_right_iff.mpr fun hle ↦ (hle.not_gt ht.1).elim, mul_zero]

private lemma no_zero_in_Ioo_pos_of_pos_at_mid (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {p q : ℝ} (hap : a ≤ p) (hpq : p < q)
    (hqb : q ≤ b)
    (hne : ∀ (t : ℝ) (ht : t ∈ Ioo p q),
      h10RepL hab u ⟨t, hap.trans ht.1.le, ht.2.le.trans hqb⟩ ≠ 0)
    (hpos₀ : 0 < h10RepL hab u
      ⟨(p + q) / 2, hap.trans (by linarith), (by linarith : (p + q) / 2 ≤ q).trans hqb⟩) :
    ∀ (t : ℝ) (ht : t ∈ Ioo p q),
      0 < h10RepL hab u ⟨t, hap.trans ht.1.le, ht.2.le.trans hqb⟩ := by
  let t₀ : ℝ := (p + q) / 2
  let f : ℝ → ℝ := fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)
  have hf_cont : Continuous f := (h10RepL hab u).continuous.comp continuous_projIcc
  intro t ht
  by_contra hnot
  have hle0 : h10RepL hab u ⟨t, hap.trans ht.1.le, ht.2.le.trans hqb⟩ ≤ 0 := not_lt.1 hnot
  rcases le_total t₀ t with hle | hle
  · obtain ⟨c, hc_sub, hfc⟩ := intermediate_value_Icc' hle hf_cont.continuousOn
      ⟨by simpa [f, Set.projIcc_of_mem hab.le ⟨hap.trans ht.1.le, ht.2.le.trans hqb⟩] using hle0,
       by simpa [f, t₀, Set.projIcc_of_mem hab.le
            ⟨hap.trans (by linarith), (by linarith : (p + q) / 2 ≤ q).trans hqb⟩] using hpos₀.le⟩
    have hc_pq : c ∈ Ioo p q := ⟨(by dsimp [t₀]; linarith : p < t₀).trans_le hc_sub.1,
      hc_sub.2.trans_lt ht.2⟩
    refine hne c hc_pq ?_
    simpa [f, Set.projIcc_of_mem hab.le ⟨hap.trans hc_pq.1.le, hc_pq.2.le.trans hqb⟩] using hfc
  · obtain ⟨c, hc_sub, hfc⟩ := intermediate_value_Icc hle hf_cont.continuousOn
      ⟨by simpa [f, Set.projIcc_of_mem hab.le ⟨hap.trans ht.1.le, ht.2.le.trans hqb⟩] using hle0,
       by simpa [f, t₀, Set.projIcc_of_mem hab.le
            ⟨hap.trans (by linarith), (by linarith : (p + q) / 2 ≤ q).trans hqb⟩] using hpos₀.le⟩
    have hc_pq : c ∈ Ioo p q := ⟨ht.1.trans_le hc_sub.1,
      hc_sub.2.trans_lt (by dsimp [t₀]; linarith : t₀ < q)⟩
    refine hne c hc_pq ?_
    simpa [f, Set.projIcc_of_mem hab.le ⟨hap.trans hc_pq.1.le, hc_pq.2.le.trans hqb⟩] using hfc

private lemma no_zero_in_Ioo_implies_pos_or_neg (hab : a < b)
    (u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {p q : ℝ} (hap : a ≤ p) (hpq : p < q)
    (hqb : q ≤ b)
    (hne : ∀ (t : ℝ) (ht : t ∈ Ioo p q),
      h10RepL hab u ⟨t, hap.trans ht.1.le, ht.2.le.trans hqb⟩ ≠ 0) :
    (∀ (t : ℝ) (ht : t ∈ Ioo p q),
      0 < h10RepL hab u ⟨t, hap.trans ht.1.le, ht.2.le.trans hqb⟩) ∨
      (∀ (t : ℝ) (ht : t ∈ Ioo p q),
        h10RepL hab u ⟨t, hap.trans ht.1.le, ht.2.le.trans hqb⟩ < 0) := by
  have ht₀ : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ ht₀) with hneg₀ | hpos₀
  · right
    have hpos_neg := no_zero_in_Ioo_pos_of_pos_at_mid hab (-u) hap hpq hqb
      (fun t ht ↦ by simp [hne t ht]) (by simp [hneg₀])
    intro t ht; simpa [neg_pos] using hpos_neg t ht
  · exact Or.inl (no_zero_in_Ioo_pos_of_pos_at_mid hab u hap hpq hqb hne hpos₀)

/-- Every nonzero ground-state eigenfunction (`m = 0`) has strict constant sign on `(a, b)`:
either `ũ(t) > 0` for all `t ∈ (a, b)` or `ũ(t) < 0` for all `t ∈ (a, b)`. -/
theorem mde_groundState_pos_or_neg_on_Ioo (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : u ≠ 0)
    (hu_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v =
        mdeEigenvalue hab μ 0 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) :
    (∀ (t : ℝ) (ht : t ∈ Ioo a b), 0 < h10RepL hab u ⟨t, Ioo_subset_Icc_self ht⟩) ∨
      (∀ (t : ℝ) (ht : t ∈ Ioo a b), h10RepL hab u ⟨t, Ioo_subset_Icc_self ht⟩ < 0) :=
  no_zero_in_Ioo_implies_pos_or_neg hab u le_rfl hab le_rfl
    (mde_groundState_ne_zero_on_Ioo hab μ hu hu_eq)

private lemma not_orthog_of_constant_sign (hab : a < b)
    {φ u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hortho : ⟪TauCeti.W1p0.valueL φ, TauCeti.W1p0.valueL u⟫_ℝ = 0)
    (hφ_sign : (∀ (t : ℝ) (ht : t ∈ Ioo a b), 0 < h10RepL hab φ ⟨t, Ioo_subset_Icc_self ht⟩) ∨
      (∀ (t : ℝ) (ht : t ∈ Ioo a b), h10RepL hab φ ⟨t, Ioo_subset_Icc_self ht⟩ < 0))
    (hu_nonneg : ∀ (t : ℝ) (ht : t ∈ Ioo a b), 0 ≤ h10RepL hab u ⟨t, Ioo_subset_Icc_self ht⟩)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (hu_t₁ : 0 < h10RepL hab u ⟨t₁, Ioo_subset_Icc_self ht₁⟩) :
    False := by
  have hint0 : ∫ t in a..b, h10RepL hab φ (Set.projIcc a b hab.le t) *
      h10RepL hab u (Set.projIcc a b hab.le t) = 0 := by
    rw [← inner_valueL_eq_intervalIntegral_h10RepL hab φ u, hortho]
  have hcont : ContinuousOn (fun t ↦ h10RepL hab φ (Set.projIcc a b hab.le t) *
      h10RepL hab u (Set.projIcc a b hab.le t)) (Icc a b) :=
    (((h10RepL hab φ).continuous.comp continuous_projIcc).mul
      ((h10RepL hab u).continuous.comp continuous_projIcc)).continuousOn
  have hrun (sφ : ℝ)
      (hφs : ∀ (t : ℝ) (ht : t ∈ Ioo a b), 0 < sφ * h10RepL hab φ ⟨t, Ioo_subset_Icc_self ht⟩) :
      False := by
    have hpos_fn : 0 < ∫ s in a..b, sφ * (h10RepL hab φ (Set.projIcc a b hab.le s) *
        h10RepL hab u (Set.projIcc a b hab.le s)) := by
      refine intervalIntegral.integral_pos hab (continuousOn_const.mul hcont)
        (fun s hs ↦ ?_) ⟨t₁, Ioo_subset_Icc_self ht₁, ?_⟩
      · rcases hs.2.eq_or_lt with hsb | hsb
        · rw [hsb, Set.projIcc_of_mem hab.le (right_mem_Icc.2 hab.le), h10RepL_right]; simp
        · have hsab : s ∈ Ioo a b := ⟨hs.1, hsb⟩
          rw [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self hsab)]
          have heq : sφ * (h10RepL hab φ ⟨s, Ioo_subset_Icc_self hsab⟩ *
              h10RepL hab u ⟨s, Ioo_subset_Icc_self hsab⟩) =
            (sφ * h10RepL hab φ ⟨s, Ioo_subset_Icc_self hsab⟩) *
              h10RepL hab u ⟨s, Ioo_subset_Icc_self hsab⟩ := by ring
          rw [heq]; exact mul_nonneg (hφs s hsab).le (hu_nonneg s hsab)
      · rw [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self ht₁)]
        have heq : sφ * (h10RepL hab φ ⟨t₁, Ioo_subset_Icc_self ht₁⟩ *
            h10RepL hab u ⟨t₁, Ioo_subset_Icc_self ht₁⟩) =
          (sφ * h10RepL hab φ ⟨t₁, Ioo_subset_Icc_self ht₁⟩) *
            h10RepL hab u ⟨t₁, Ioo_subset_Icc_self ht₁⟩ := by ring
        rw [heq]; exact mul_pos (hφs t₁ ht₁) hu_t₁
    rw [intervalIntegral.integral_const_mul, hint0, mul_zero] at hpos_fn
    exact lt_irrefl 0 hpos_fn
  rcases hφ_sign with hφ_pos | hφ_neg
  · exact hrun 1 (fun t ht ↦ by simpa using hφ_pos t ht)
  · exact hrun (-1) (fun t ht ↦ by simpa using neg_pos.2 (hφ_neg t ht))

private lemma abstract_courantFischer_two_le_of_three_ortho {V M : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (A I : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] M)
    (hA_symm : ∀ x y : V, A x y = A y x)
    (hI_apply : ∀ x y : V, I x y = ⟪J x, J y⟫_ℝ)
    (hI_pos : ∀ x : V, x ≠ 0 → 0 < I x x)
    (c_low : ℝ) (hc_low : ∀ x : V, c_low * I x x ≤ A x x)
    (w₁ w₂ w₃ : V) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0)
    (h12_I : ⟪J w₁, J w₂⟫_ℝ = 0) (h13_I : ⟪J w₁, J w₃⟫_ℝ = 0) (h23_I : ⟪J w₂, J w₃⟫_ℝ = 0)
    (h12_A : A w₁ w₂ = 0) (h13_A : A w₁ w₃ = 0) (h23_A : A w₂ w₃ = 0)
    {lam : ℝ} (heig : ∀ v : V, A (w₁ + w₂ + w₃) v = lam * ⟪J (w₁ + w₂ + w₃), J v⟫_ℝ) :
    A.toBilinForm.courantFischer I.toBilinForm ⊤ 2 ≤ lam := by
  let e : Fin 3 → V := ![w₁, w₂, w₃]
  have hene : ∀ i : Fin 3, e i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hI_posDef : I.toBilinForm.IsPosDefOn ⊤ := fun x _ hx ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply]; exact hI_pos x hx
  have hbdd : BddBelow (A.toBilinForm.courantFischerSet I.toBilinForm ⊤ 2) := by
    refine ⟨c_low, ?_⟩
    rintro _ ⟨W, ⟨_, _, hDim⟩, rfl⟩
    obtain ⟨x, hxW, hxne⟩ :=
      LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
    have hIx : 0 < I.toBilinForm x x := hI_posDef x trivial hxne
    have hle : c_low ≤ A.toBilinForm.rayleighQuotient I.toBilinForm x := by
      rw [LinearMap.BilinForm.rayleighQuotient_def, le_div_iff₀ hIx]
      exact hc_low x
    exact hle.trans
      (LinearMap.BilinForm.le_subspaceRayleighSup_of_mem (hI_posDef.mono le_top) hxW hxne)
  have hdiag_b : ∀ i j : Fin 3, i ≠ j → I.toBilinForm (e i) (e j) = 0 := by
    intro i j hij
    simp only [ContinuousLinearMap.toBilinForm_apply, hI_apply]
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact h12_I
    · exact h13_I
    · rw [real_inner_comm]; exact h12_I
    · exact h23_I
    · rw [real_inner_comm]; exact h13_I
    · rw [real_inner_comm]; exact h23_I
  have hdiag_a : ∀ i j : Fin 3, i ≠ j → A.toBilinForm (e i) (e j) = 0 := by
    intro i j hij
    simp only [ContinuousLinearMap.toBilinForm_apply]
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact h12_A
    · exact h13_A
    · rw [hA_symm]; exact h12_A
    · exact h23_A
    · rw [hA_symm]; exact h13_A
    · rw [hA_symm]; exact h23_A
  have hray_e : ∀ i : Fin 3, A.toBilinForm.rayleighQuotient I.toBilinForm (e i) = lam := by
    intro i
    have hbi_pos : 0 < I.toBilinForm (e i) (e i) := hI_posDef (e i) trivial (hene i)
    have hbi_eq : ⟪J (w₁ + w₂ + w₃), J (e i)⟫_ℝ = I.toBilinForm (e i) (e i) := by
      rw [ContinuousLinearMap.toBilinForm_apply, hI_apply, map_add, map_add,
        inner_add_left, inner_add_left]
      fin_cases i
      · have h21 : ⟪J w₂, J w₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12_I
        have h31 : ⟪J w₃, J w₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h13_I
        simp [e, h21, h31]
      · have h21 : ⟪J w₁, J w₂⟫_ℝ = 0 := h12_I
        have h32 : ⟪J w₃, J w₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact h23_I
        simp [e, h21, h32]
      · have h31 : ⟪J w₁, J w₃⟫_ℝ = 0 := h13_I
        simp [e, h31, h23_I]
    have hai_eq : A (w₁ + w₂ + w₃) (e i) = A.toBilinForm (e i) (e i) := by
      rw [ContinuousLinearMap.toBilinForm_apply]
      have hlin : A (w₁ + w₂ + w₃) (e i) = A w₁ (e i) + A w₂ (e i) + A w₃ (e i) := by
        simp only [map_add, add_apply]
      rw [hlin]
      fin_cases i
      · have h21 : A w₂ w₁ = 0 := (hA_symm _ _).trans h12_A
        have h31 : A w₃ w₁ = 0 := (hA_symm _ _).trans h13_A
        simp [e, h21, h31]
      · have h21 : A w₁ w₂ = 0 := h12_A
        have h32 : A w₃ w₂ = 0 := (hA_symm _ _).trans h23_A
        simp [e, h21, h32]
      · have h31 : A w₁ w₃ = 0 := h13_A
        simp [e, h31, h23_A]
    rw [LinearMap.BilinForm.rayleighQuotient_def, ← hai_eq, heig (e i), hbi_eq,
      mul_div_cancel_right₀ _ hbi_pos.ne']
  have hcf := LinearMap.BilinForm.courantFischer_le_of_diag e (fun _ ↦ trivial) hene
    hI_posDef hdiag_b hdiag_a hbdd
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 3 ↦ A.toBilinForm.rayleighQuotient I.toBilinForm (e i)) ≤ lam :=
    Finset.sup'_le _ _ fun i _ ↦ (hray_e i).le
  exact hcf.trans hsup_le

private lemma sturmForm_add_right (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (u v w : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    sturmForm hab μ u (v + w) = sturmForm hab μ u v + sturmForm hab μ u w := by
  rw [sturmForm_symm hab μ u (v + w), sturmForm_symm hab μ u v, sturmForm_symm hab μ u w,
    ← sturmFormL_apply hab μ (v + w) u, ← sturmFormL_apply hab μ v u,
    ← sturmFormL_apply hab μ w u]
  exact DFunLike.congr_fun ((sturmFormL hab μ).map_add v w) u

private lemma sturmFormL_coercive_lower_bound (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    (x : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (-((‖μ‖ + 1) * ‖μ‖ / 2 + 1)) * (l2FormL (a := a) (b := b)) x x ≤ sturmFormL hab μ x x := by
  have h := le_trans (by positivity) (sturmFormL_add_smul_coercive_bound hab μ le_rfl x)
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  linarith

private lemma mdeEigenvalue_two_le_of_three_ortho_pieces (hab : a < b)
    (μ : RadonSignedMeasure (Icc a b))
    {u w₁ w₂ w₃ : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_sum : w₁ + w₂ + w₃ = u)
    (hw₁_ne : w₁ ≠ 0) (hw₂_ne : w₂ ≠ 0) (hw₃_ne : w₃ ≠ 0)
    (h12_val : ⟪TauCeti.W1p0.valueL w₁, TauCeti.W1p0.valueL w₂⟫_ℝ = 0)
    (h13_val : ⟪TauCeti.W1p0.valueL w₁, TauCeti.W1p0.valueL w₃⟫_ℝ = 0)
    (h23_val : ⟪TauCeti.W1p0.valueL w₂, TauCeti.W1p0.valueL w₃⟫_ℝ = 0)
    (h12_form : sturmForm hab μ w₁ w₂ = 0)
    (h13_form : sturmForm hab μ w₁ w₃ = 0)
    (h23_form : sturmForm hab μ w₂ w₃ = 0)
    (hu_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v =
        mdeEigenvalue hab μ 1 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) :
    mdeEigenvalue hab μ 2 ≤ mdeEigenvalue hab μ 1 := by
  have hI_pos : ∀ x : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      x ≠ 0 → 0 < (l2FormL (a := a) (b := b)) x x := fun x hx ↦ by
    rw [l2FormL_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero fun h0 ↦
      hx (valueL_h10_injective ((norm_eq_zero.1 h0).trans (map_zero _).symm))
  rw [mdeEigenvalue_def hab μ 2]
  exact abstract_courantFischer_two_le_of_three_ortho
    (V := TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (M := Lp ℝ 2 (volume.restrict (Ioo a b)))
    (sturmFormL hab μ) (l2FormL (a := a) (b := b)) TauCeti.W1p0.valueL
    (fun x y ↦ (sturmFormL_apply hab μ x y).trans
      ((sturmForm_symm hab μ x y).trans (sturmFormL_apply hab μ y x).symm))
    (fun x y ↦ l2FormL_apply x y) hI_pos
    (-((‖μ‖ + 1) * ‖μ‖ / 2 + 1)) (sturmFormL_coercive_lower_bound hab μ)
    w₁ w₂ w₃ hw₁_ne hw₂_ne hw₃_ne h12_val h13_val h23_val
    ((sturmFormL_apply hab μ w₁ w₂).trans h12_form)
    ((sturmFormL_apply hab μ w₁ w₃).trans h13_form)
    ((sturmFormL_apply hab μ w₂ w₃).trans h23_form)
    (fun v ↦ by rw [hu_sum]; exact (sturmFormL_apply hab μ u v).trans (hu_eq v))

private lemma mde_second_eigenfunction_zero_unique (hab : a < b)
    (μ : RadonSignedMeasure (Icc a b))
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : u ≠ 0)
    (hu_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v =
        mdeEigenvalue hab μ 1 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hu_t₁ : h10RepL hab u ⟨t₁, Ioo_subset_Icc_self ht₁⟩ = 0)
    (hu_t₂ : h10RepL hab u ⟨t₂, Ioo_subset_Icc_self ht₂⟩ = 0) :
    t₁ = t₂ := by
  have hlt_absurd : ∀ (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Ioo a b) (hs₂ : s₂ ∈ Ioo a b), s₁ < s₂ →
      h10RepL hab u ⟨s₁, Ioo_subset_Icc_self hs₁⟩ = 0 →
      h10RepL hab u ⟨s₂, Ioo_subset_Icc_self hs₂⟩ = 0 → False := by
    intro s₁ s₂ hs₁ hs₂ h12 hu_s₁ hu_s₂
    obtain ⟨w₁, vR₁, hsum₁, hw₁_rep, hvR₁_rep, hw₁_grad, _,
      _, _, ho_form₁, hw₁_zero, _⟩ :=
      split_at_zero_of_h10RepL hab hs₁.1 hs₁.2 u hu_s₁
    have hvR₁_s₂ : h10RepL hab vR₁ ⟨s₂, hs₂.1.le, hs₂.2.le⟩ = 0 := by
      rw [hvR₁_rep, ite_eq_left_iff.mpr fun hnot ↦ (hnot h12.le).elim]; exact hu_s₂
    obtain ⟨w₂, w₃, hsum₂, hw₂_rep, hw₃_rep, _, hw₃_grad,
      ho_val₂, _, ho_form₂, hw₂_zero, hw₃_zero⟩ :=
      split_at_zero_of_h10RepL hab hs₂.1 hs₂.2 vR₁ hvR₁_s₂
    have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hu
      (eq_zero_of_eigenfunction_eqOn_zero_Ioo hab μ (mdeEigenvalue hab μ 1) hu_eq
        le_rfl hs₁.1 hs₁.2.le (hw₁_zero.1 h0))
    have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hu
      (eq_zero_of_eigenfunction_eqOn_zero_Ioo hab μ (mdeEigenvalue hab μ 1) hu_eq
        hs₁.1.le h12 hs₂.2.le fun t ht ↦ by
          have h := hw₂_zero.1 h0 t ⟨hs₁.1.trans ht.1, ht.2⟩
          rw [hvR₁_rep, ite_eq_left_iff.mpr fun hnot ↦ (hnot ht.1.le).elim] at h; exact h)
    have hw₃_ne : w₃ ≠ 0 := fun h0 ↦ hu
      (eq_zero_of_eigenfunction_eqOn_zero_Ioo hab μ (mdeEigenvalue hab μ 1) hu_eq
        hs₂.1.le hs₂.2 le_rfl fun t ht ↦ by
          have h := hw₃_zero.1 h0 t ht
          rw [hvR₁_rep,
            ite_eq_left_iff.mpr fun hnot ↦ (hnot (h12.trans ht.1).le).elim] at h; exact h)
    have h12_val : ⟪TauCeti.W1p0.valueL w₁, TauCeti.W1p0.valueL w₂⟫_ℝ = 0 := by
      rw [inner_valueL_eq_intervalIntegral_h10RepL hab]
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
      rw [hw₁_rep, hw₂_rep, hvR₁_rep]
      let x := (Set.projIcc a b hab.le s).val
      change (if x ≤ s₁ then h10RepL hab u _ else 0) *
        (if x ≤ s₂ then (if s₁ ≤ x then h10RepL hab u _ else 0) else 0) = 0
      rcases lt_trichotomy x s₁ with hlt | heq | hgt
      · simp [not_le.2 hlt]
      · rw [show Set.projIcc a b hab.le s = ⟨s₁, Ioo_subset_Icc_self hs₁⟩ from Subtype.ext heq,
          hu_s₁]; simp
      · simp [not_le.2 hgt]
    have h13_val : ⟪TauCeti.W1p0.valueL w₁, TauCeti.W1p0.valueL w₃⟫_ℝ = 0 := by
      rw [inner_valueL_eq_intervalIntegral_h10RepL hab]
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
      rw [hw₁_rep, hw₃_rep, hvR₁_rep]
      let x := (Set.projIcc a b hab.le s).val
      change (if x ≤ s₁ then h10RepL hab u _ else 0) *
        (if s₂ ≤ x then (if s₁ ≤ x then h10RepL hab u _ else 0) else 0) = 0
      by_cases hxs₁ : x ≤ s₁
      · simp [not_le.2 (hxs₁.trans_lt h12)]
      · simp [hxs₁]
    have h13_form : sturmForm hab μ w₁ w₃ = 0 := by
      rw [sturmForm_def, inner_gradient_eq_intervalIntegral hab,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      have hae0 : (fun t ↦ TauCeti.W1p.gradient w₁.val t * TauCeti.W1p.gradient w₃.val t) =ᵐ[
          volume.restrict (Ioo a b)] 0 := by
        filter_upwards [hw₁_grad, hw₃_grad, ae_restrict_mem measurableSet_Ioo]
          with t hg1 hg3 _
        rw [Pi.zero_apply, hg1, hg3]
        by_cases hxs₁ : t < s₁
        · rw [Set.indicator_of_notMem (s := Ioo s₂ b) (fun h ↦ (hxs₁.trans h12).not_gt h.1),
            mul_zero]
        · rw [Set.indicator_of_notMem (s := Ioo a s₁) (fun h ↦ hxs₁ h.2), zero_mul]
      rw [(integral_congr_ae (hae0.mono fun _ h ↦ h)).trans (integral_zero (α := ℝ) (G := ℝ)),
        zero_sub, neg_eq_zero, ← mdeIntegral_zero_fun μ (Icc a b)]
      refine mdeIntegral_congr_Icc μ (fun s _ ↦ ?_) (Icc a b)
      rw [hw₁_rep, hw₃_rep, hvR₁_rep]
      let x := (Set.projIcc a b hab.le s).val
      change (if x ≤ s₁ then h10RepL hab u _ else 0) *
        (if s₂ ≤ x then (if s₁ ≤ x then h10RepL hab u _ else 0) else 0) = 0
      by_cases hxs₁ : x ≤ s₁
      · simp [not_le.2 (hxs₁.trans_lt h12)]
      · simp [hxs₁]
    have h12_form : sturmForm hab μ w₁ w₂ = 0 := by
      have ho_form₁_μ : sturmForm hab μ w₁ (w₂ + w₃) = 0 := by
        have h := ho_form₁ μ
        rwa [← hsum₂] at h
      calc sturmForm hab μ w₁ w₂
          = sturmForm hab μ w₁ (w₂ + w₃) - sturmForm hab μ w₁ w₃ := by
            rw [sturmForm_add_right hab μ w₁ w₂ w₃]; ring
        _ = 0 := by rw [ho_form₁_μ, h13_form, sub_self]
    have hle21 := mdeEigenvalue_two_le_of_three_ortho_pieces hab μ
      (by rw [add_assoc, hsum₂, hsum₁]) hw₁_ne hw₂_ne hw₃_ne
      h12_val h13_val ho_val₂ h12_form h13_form (ho_form₂ μ) hu_eq
    exact (mdeEigenvalue_strictMono hab μ (by omega : 1 < 2)).not_ge hle21
  rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
  · exact False.elim (hlt_absurd t₁ t₂ ht₁ ht₂ h12 hu_t₁ hu_t₂)
  · rfl
  · exact False.elim (hlt_absurd t₂ t₁ ht₂ ht₁ h21 hu_t₂ hu_t₁)

/-- **Sturm nodal theorem for the second Dirichlet eigenfunction (`m = 1`)**: every nonzero
eigenfunction `u` with eigenvalue `λ₁(μ)` possesses a unique interior zero `τ ∈ (a, b)`, and
when `y'₊(a) = z₀ > 0`, satisfies `ũ > 0` on `(a, τ)` and `ũ < 0` on `(τ, b)`. -/
theorem mde_second_eigenfunction_unique_zero (hab : a < b) (μ : RadonSignedMeasure (Icc a b))
    {u : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : u ≠ 0)
    (hu_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      sturmForm hab μ u v =
        mdeEigenvalue hab μ 1 * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ) :
    (∃ (τ : ℝ) (hτ : τ ∈ Ioo a b), h10RepL hab u ⟨τ, Ioo_subset_Icc_self hτ⟩ = 0) ∧
    (∀ (t₁ : ℝ) (ht₁ : t₁ ∈ Ioo a b) (t₂ : ℝ) (ht₂ : t₂ ∈ Ioo a b),
      h10RepL hab u ⟨t₁, Ioo_subset_Icc_self ht₁⟩ = 0 →
      h10RepL hab u ⟨t₂, Ioo_subset_Icc_self ht₂⟩ = 0 → t₁ = t₂) ∧
    (∀ (τ : ℝ) (hτ : τ ∈ Ioo a b), h10RepL hab u ⟨τ, Ioo_subset_Icc_self hτ⟩ = 0 →
      ∀ {dy : ℝ → ℝ} {z₀ : ℝ},
        IsMeasureDiffEqSol a b (μ + mdeEigenvalue hab μ 1 • lebesgueIcc a b) 0
          (fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)) dy 0 z₀ →
        0 < z₀ →
        (∀ (t : ℝ) (ht : t ∈ Ioo a τ), 0 < h10RepL hab u ⟨t, ht.1.le, ht.2.le.trans hτ.2.le⟩) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo τ b), h10RepL hab u ⟨t, hτ.1.le.trans ht.1.le, ht.2.le⟩ < 0)) := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := exists_mdeEigenbasis hab μ
  let φ₀ := eigvec 0
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by
    have h0' : eigvec 0 = 0 := h0
    have hn := basis.orthonormal.1 0
    rw [← hval 0, h0', map_zero, norm_zero] at hn; norm_num at hn
  have hortho_φ₀ : ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL u⟫_ℝ = 0 := by
    have h0 : sturmForm hab μ φ₀ u =
        mdeEigenvalue hab μ 0 * ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL u⟫_ℝ := heig 0 u
    have h1 := hu_eq φ₀
    rw [sturmForm_symm hab μ u φ₀, real_inner_comm] at h1
    have hgap : mdeEigenvalue hab μ 1 - mdeEigenvalue hab μ 0 ≠ 0 :=
      sub_ne_zero.2 (mdeEigenvalue_zero_lt_one hab μ).ne'
    have hmul : (mdeEigenvalue hab μ 1 - mdeEigenvalue hab μ 0) *
        ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL u⟫_ℝ = 0 := by
      calc (mdeEigenvalue hab μ 1 - mdeEigenvalue hab μ 0) *
              ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL u⟫_ℝ
          = mdeEigenvalue hab μ 1 * ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL u⟫_ℝ -
              mdeEigenvalue hab μ 0 * ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL u⟫_ℝ := by ring
        _ = sturmForm hab μ φ₀ u - sturmForm hab μ φ₀ u := by rw [← h1, ← h0]
        _ = 0 := sub_self _
    exact (mul_eq_zero.1 hmul).resolve_left hgap
  have hφ₀_sign := mde_groundState_pos_or_neg_on_Ioo hab μ hφ₀_ne (heig 0)
  have hex : ∃ (τ : ℝ) (hτ : τ ∈ Ioo a b), h10RepL hab u ⟨τ, Ioo_subset_Icc_self hτ⟩ = 0 := by
    by_contra hno
    push Not at hno
    let tmid : ℝ := (a + b) / 2
    have htmid : tmid ∈ Ioo a b := ⟨by dsimp [tmid]; linarith, by dsimp [tmid]; linarith⟩
    rcases no_zero_in_Ioo_implies_pos_or_neg hab u le_rfl hab le_rfl hno with hu_pos | hu_neg
    · exact not_orthog_of_constant_sign hab hortho_φ₀ hφ₀_sign
        (fun t ht ↦ (hu_pos t ht).le) htmid (hu_pos tmid htmid)
    · have hortho_neg : ⟪TauCeti.W1p0.valueL φ₀, TauCeti.W1p0.valueL (-u)⟫_ℝ = 0 := by
        rw [map_neg, inner_neg_right, hortho_φ₀, neg_zero]
      exact not_orthog_of_constant_sign hab hortho_neg hφ₀_sign
        (fun t ht ↦ by
          rw [map_neg, neg_apply, Left.nonneg_neg_iff]
          exact (hu_neg t ht).le)
        htmid (by rw [map_neg, neg_apply, neg_pos]; exact hu_neg tmid htmid)
  have huniq : ∀ (t₁ : ℝ) (ht₁ : t₁ ∈ Ioo a b) (t₂ : ℝ) (ht₂ : t₂ ∈ Ioo a b),
      h10RepL hab u ⟨t₁, Ioo_subset_Icc_self ht₁⟩ = 0 →
      h10RepL hab u ⟨t₂, Ioo_subset_Icc_self ht₂⟩ = 0 → t₁ = t₂ := fun _ ht₁ _ ht₂ ↦
    mde_second_eigenfunction_zero_unique hab μ hu hu_eq ht₁ ht₂
  refine ⟨hex, huniq, ?_⟩
  intro τ hτ hu_τ dy z₀ hsol hz₀
  have hno_left : ∀ (t : ℝ) (ht : t ∈ Ioo a τ),
      h10RepL hab u ⟨t, ht.1.le, ht.2.le.trans hτ.2.le⟩ ≠ 0 := fun t ht h0 ↦
    ht.2.ne (huniq t ⟨ht.1, ht.2.trans hτ.2⟩ τ hτ h0 hu_τ)
  have hno_right : ∀ (t : ℝ) (ht : t ∈ Ioo τ b),
      h10RepL hab u ⟨t, hτ.1.le.trans ht.1.le, ht.2.le⟩ ≠ 0 := fun t ht h0 ↦
    ht.1.ne' (huniq t ⟨hτ.1.trans ht.1, ht.2⟩ τ hτ h0 hu_τ)
  have hsign_left := no_zero_in_Ioo_implies_pos_or_neg hab u le_rfl hτ.1 hτ.2.le hno_left
  have hsign_right := no_zero_in_Ioo_implies_pos_or_neg hab u hτ.1.le hτ.2 le_rfl hno_right
  let y : ℝ → ℝ := fun t ↦ h10RepL hab u (Set.projIcc a b hab.le t)
  have hya : y a = 0 := by
    dsimp only [y]
    rw [Set.projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), h10RepL_left hab u]
  have hder_a : HasDerivWithinAt y z₀ (Ici a) a := by
    have h := hasDerivWithinAt_right_at_left_of_isMeasureDiffEqSol hab hsol
    have hya' : h10RepL hab u (Set.projIcc a b hab.le a) = 0 := hya
    rw [hya', zero_mul, sub_zero] at h
    exact h
  have hev_pos : ∀ᶠ t in 𝓝[>] a, 0 < y t := by
    have ht_slope : Tendsto (fun t ↦ (t - a)⁻¹ • (y t - y a)) (𝓝[>] a) (𝓝 z₀) :=
      (hasDerivWithinAt_iff_tendsto_slope.1 hder_a).mono_left
        (nhdsWithin_mono a fun x (hx : a < x) ↦ ⟨hx.le, hx.ne'⟩)
    filter_upwards [ht_slope.eventually (Ioi_mem_nhds hz₀), self_mem_nhdsWithin] with t ht_sl hta
    rw [hya, sub_zero, smul_eq_mul] at ht_sl
    have hta_pos : 0 < t - a := sub_pos.2 hta
    exact pos_of_mul_pos_right (by linarith : 0 < (t - a)⁻¹ * y t) (inv_nonneg.2 hta_pos.le)
  obtain ⟨t₁, hy_t₁, ht₁_aτ⟩ := (hev_pos.and (Ioo_mem_nhdsGT hτ.1)).exists
  have hpos_left : ∀ (t : ℝ) (ht : t ∈ Ioo a τ),
      0 < h10RepL hab u ⟨t, ht.1.le, ht.2.le.trans hτ.2.le⟩ := by
    rcases hsign_left with hpos | hneg
    · exact hpos
    · exfalso
      have h1 := hneg t₁ ht₁_aτ
      have h2 : 0 < h10RepL hab u ⟨t₁, ht₁_aτ.1.le, ht₁_aτ.2.le.trans hτ.2.le⟩ := by
        simpa [y, Set.projIcc_of_mem hab.le ⟨ht₁_aτ.1.le, ht₁_aτ.2.le.trans hτ.2.le⟩] using hy_t₁
      linarith only [h1, h2]
  have hneg_right : ∀ (t : ℝ) (ht : t ∈ Ioo τ b),
      h10RepL hab u ⟨t, hτ.1.le.trans ht.1.le, ht.2.le⟩ < 0 := by
    rcases hsign_right with hpos | hneg
    · exfalso
      have hu_nonneg : ∀ (t : ℝ) (ht : t ∈ Ioo a b),
          0 ≤ h10RepL hab u ⟨t, Ioo_subset_Icc_self ht⟩ := fun t ht ↦ by
        rcases lt_trichotomy t τ with hlt | heq | hgt
        · exact (hpos_left t ⟨ht.1, hlt⟩).le
        · rw [show (⟨t, Ioo_subset_Icc_self ht⟩ : Icc a b) = ⟨τ, Ioo_subset_Icc_self hτ⟩ from
            Subtype.ext heq, hu_τ]
        · exact (hpos t ⟨hgt, ht.2⟩).le
      have ht₁_ab : t₁ ∈ Ioo a b := ⟨ht₁_aτ.1, ht₁_aτ.2.trans hτ.2⟩
      exact not_orthog_of_constant_sign hab hortho_φ₀ hφ₀_sign hu_nonneg ht₁_ab
        (hpos_left t₁ ht₁_aτ)
    · exact hneg
  exact ⟨hpos_left, hneg_right⟩

end NodalStructure

end ODE

end
