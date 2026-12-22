module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Walter's Upper and Lower Solution Theorems for Scalar ODEs

This module establishes Walter's comparison and global existence theorems between upper and lower
solutions `v ≤ w` for scalar differential equations `y' = α(t, y)` with a continuous right-hand
side `α`, without spatial Lipschitz hypotheses:

1. **Compact interval `[a, b]`**: `ODE.exists_hasDerivWithinAt_Icc_between_of_backward` (bounds
   `w' ≤ α(·, w)` and `α(·, v) ≤ v'`, terminal condition `yb ∈ [v(b), w(b)]`, via Cauchy–Peano
   local existence on a clamped right-hand side and an infimum/monotonicity trap) and
   `ODE.exists_hasDerivWithinAt_Icc_between_of_forward` (bounds `v' ≤ α(·, v)` and `α(·, w) ≤ w'`,
   initial condition `ya ∈ [v(a), w(a)]`, by time reversal `t ↦ a + b - t`).
2. **Global half-lines `[a, ∞)` and `(-∞, a]`**:
   `ODE.exists_hasDerivWithinAt_Ici_between_of_backward` and
   `ODE.exists_hasDerivWithinAt_Ici_between_of_forward` via Arzelà–Ascoli compactness on
   `C([a, a + k], ℝ)`, Cantor diagonal extraction, and dominated convergence in the integral
   equation, plus `ODE.exists_hasDerivWithinAt_Iic_between_of_forward` by reflection `t ↦ -t`.
3. **Witnesses and sharpness**: superlinear non-autonomous witnesses on `[0, ∞)` and a sharpness
   counterexample when a boundary differential inequality is dropped.

## Main declarations

- `ODE.exists_hasDerivWithinAt_Icc_between_of_backward`
- `ODE.exists_hasDerivWithinAt_Icc_between_of_forward`
- `ODE.exists_hasDerivWithinAt_Ici_between_of_backward`
- `ODE.exists_hasDerivWithinAt_Ici_between_of_forward`
- `ODE.exists_hasDerivWithinAt_Iic_between_of_forward`
- `ODE.exists_hasDerivWithinAt_Ici_between_of_backward_witness`
- `ODE.exists_hasDerivWithinAt_Ici_between_of_forward_witness`
- `ODE.not_exists_hasDerivAt_Ici_between_without_bound`

## References

* Martin Herdegen, Johannes Muhle-Karbe, Florian Stebegg, *Liquidity Provision with Adverse
  Selection and Inventory Costs*, arXiv:2107.12094 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace ODE

/-! ## Compact-Interval Upper and Lower Solution Theorems -/

private lemma isCompact_band_Icc {a b : ℝ} {v w : ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hvw : ∀ x ∈ Icc a b, v x ≤ w x) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1} := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, (1 - p.2) * v p.1 + p.2 * w p.1)
  have hg_cont : ContinuousOn g (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
    have hv1 : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
      hv.comp continuousOn_fst fun _ hp ↦ hp.1
    have hw1 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
      hw.comp continuousOn_fst fun _ hp ↦ hp.1
    exact continuousOn_fst.prodMk
      (((continuousOn_const.sub continuousOn_snd).mul hv1).add (continuousOn_snd.mul hw1))
  have himg : {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1} =
      g '' (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hvy, hyw⟩
      by_cases hEq : v x = w x
      · refine ⟨(x, 0), ⟨hx, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
        simp only [g, sub_zero, one_mul, zero_mul, add_zero, Prod.mk.injEq, true_and]
        linarith
      · have hpos : 0 < w x - v x := sub_pos.mpr ((hvw x hx).lt_of_ne hEq)
        refine ⟨(x, (y - v x) / (w x - v x)),
          ⟨hx, div_nonneg (sub_nonneg.mpr hvy) hpos.le,
            div_le_one_of_le₀ (sub_le_sub_right hyw _) hpos.le⟩, ?_⟩
        simp only [g, Prod.mk.injEq, true_and]
        field_simp
        ring
    · rintro ⟨⟨x', t⟩, ⟨hx, ht⟩, hgt⟩
      simp only [g, Prod.mk.injEq] at hgt
      rcases hgt with ⟨rfl, rfl⟩
      have hvwx : v x' ≤ w x' := hvw x' hx
      refine ⟨hx, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hg_cont

private lemma exists_max_norm_on_band_Icc {a b : ℝ} (hab : a ≤ b) {v w : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hvw : ∀ x ∈ Icc a b, v x ≤ w x)
    (hα : ContinuousOn (uncurry α) {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1}) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc (v x) (w x), ‖α x y‖ ≤ L := by
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1}
  have hK_ne : K.Nonempty :=
    ⟨(a, v a), left_mem_Icc.mpr hab, le_rfl, hvw a (left_mem_Icc.mpr hab)⟩
  obtain ⟨p₀, -, hp₀_max⟩ := (isCompact_band_Icc hv hw hvw).exists_isMaxOn hK_ne hα.norm
  exact ⟨‖α p₀.1 p₀.2‖, norm_nonneg _, fun x hx y hy ↦ hp₀_max (show (x, y) ∈ K from ⟨hx, hy⟩)⟩

private lemma trap_Icc_of_backward {a b : ℝ} (hab : a ≤ b) {v w v' w' : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc a b)) (hw_cont : ContinuousOn w (Icc a b))
    (hv' : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hw' : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hvw : ∀ x ∈ Icc a b, v x ≤ w x)
    (hw_sup : ∀ x ∈ Ioo a b, w' x ≤ α x (w x))
    (hv_sub : ∀ x ∈ Ioo a b, α x (v x) ≤ v' x)
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_deriv : ∀ x ∈ Icc a b,
      HasDerivWithinAt φ (α x (max (v x) (min (w x) (φ x)))) (Icc a b) x)
    (hφb : φ b ∈ Icc (v b) (w b)) :
    ∀ t ∈ Icc a b, v t ≤ φ t ∧ φ t ≤ w t := by
  intro t ht
  constructor
  · by_contra hlt
    have hlt' : φ t < v t := lt_of_not_ge hlt
    have htb : t < b := by
      rcases eq_or_lt_of_le ht.2 with rfl | h
      · linarith [hφb.1]
      · exact h
    let S : Set ℝ := Icc t b ∩ (fun u ↦ v u - φ u) ⁻¹' Iic 0
    have hbS : b ∈ S := ⟨⟨htb.le, le_rfl⟩, sub_nonpos.mpr hφb.1⟩
    have hS_closed : IsClosed S := by
      have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
      exact ((hv_cont.mono hsub).sub (hφ_cont.mono hsub)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨t, fun _ hu ↦ hu.1.1⟩
    let s : ℝ := sInf S
    have hsS : s ∈ S := hS_closed.csInf_mem ⟨b, hbS⟩ hS_bdd
    have hts : t < s := by
      refine lt_of_le_of_ne hsS.1.1 ?_
      intro hts_eq
      rw [← hts_eq] at hsS
      have : v t ≤ φ t := sub_nonpos.mp hsS.2
      linarith
    have hIoo_sub : Ioo t s ⊆ Ioo a b := fun u hu ↦ ⟨ht.1.trans_lt hu.1, hu.2.trans_le hsS.1.2⟩
    have hIcc_sub : Icc t s ⊆ Icc a b := fun u hu ↦ ⟨ht.1.trans hu.1, hu.2.trans hsS.1.2⟩
    have hderiv_diff : ∀ u ∈ Ioo t s, HasDerivAt (fun x ↦ φ x - v x) (α u (v u) - v' u) u := by
      intro u hu
      have hu_ab : u ∈ Ioo a b := hIoo_sub hu
      have hu_lt_v : φ u < v u := lt_of_not_ge fun hle ↦
        notMem_of_lt_csInf hu.2 hS_bdd ⟨⟨hu.1.le, hu.2.le.trans hsS.1.2⟩, sub_nonpos.mpr hle⟩
      have hclamp : max (v u) (min (w u) (φ u)) = v u := by
        have h1 : φ u ≤ w u := hu_lt_v.le.trans (hvw u (Ioo_subset_Icc_self hu_ab))
        rw [min_eq_right h1, max_eq_left hu_lt_v.le]
      have hφ_u : HasDerivAt φ (α u (v u)) u := by
        have hdw := (hφ_deriv u (Ioo_subset_Icc_self hu_ab)).hasDerivAt
          (Icc_mem_nhds hu_ab.1 hu_ab.2)
        rwa [hclamp] at hdw
      exact hφ_u.sub (hv' u hu_ab)
    have hanti : AntitoneOn (fun x ↦ φ x - v x) (Icc t s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t s)
        ((hφ_cont.mono hIcc_sub).sub (hv_cont.mono hIcc_sub)) ?_ ?_
      · rw [interior_Icc]
        exact fun u hu ↦ (hderiv_diff u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hderiv_diff u hu).deriv]
        exact sub_nonpos.mpr (hv_sub u (hIoo_sub hu))
    have hineq := hanti ⟨le_rfl, hts.le⟩ ⟨hts.le, le_rfl⟩ hts.le
    have hvs : v s ≤ φ s := sub_nonpos.mp hsS.2
    linarith
  · by_contra hgt
    have hgt' : w t < φ t := lt_of_not_ge hgt
    have htb : t < b := by
      rcases eq_or_lt_of_le ht.2 with rfl | h
      · linarith [hφb.2]
      · exact h
    let S : Set ℝ := Icc t b ∩ (fun u ↦ φ u - w u) ⁻¹' Iic 0
    have hbS : b ∈ S := ⟨⟨htb.le, le_rfl⟩, sub_nonpos.mpr hφb.2⟩
    have hS_closed : IsClosed S := by
      have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
      exact ((hφ_cont.mono hsub).sub (hw_cont.mono hsub)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨t, fun _ hu ↦ hu.1.1⟩
    let s : ℝ := sInf S
    have hsS : s ∈ S := hS_closed.csInf_mem ⟨b, hbS⟩ hS_bdd
    have hts : t < s := by
      refine lt_of_le_of_ne hsS.1.1 ?_
      intro hts_eq
      rw [← hts_eq] at hsS
      have : φ t ≤ w t := sub_nonpos.mp hsS.2
      linarith
    have hIoo_sub : Ioo t s ⊆ Ioo a b := fun u hu ↦ ⟨ht.1.trans_lt hu.1, hu.2.trans_le hsS.1.2⟩
    have hIcc_sub : Icc t s ⊆ Icc a b := fun u hu ↦ ⟨ht.1.trans hu.1, hu.2.trans hsS.1.2⟩
    have hderiv_diff : ∀ u ∈ Ioo t s, HasDerivAt (fun x ↦ w x - φ x) (w' u - α u (w u)) u := by
      intro u hu
      have hu_ab : u ∈ Ioo a b := hIoo_sub hu
      have hu_gt_w : w u < φ u := lt_of_not_ge fun hle ↦
        notMem_of_lt_csInf hu.2 hS_bdd ⟨⟨hu.1.le, hu.2.le.trans hsS.1.2⟩, sub_nonpos.mpr hle⟩
      have hclamp : max (v u) (min (w u) (φ u)) = w u := by
        rw [min_eq_left hu_gt_w.le, max_eq_right (hvw u (Ioo_subset_Icc_self hu_ab))]
      have hφ_u : HasDerivAt φ (α u (w u)) u := by
        have hdw := (hφ_deriv u (Ioo_subset_Icc_self hu_ab)).hasDerivAt
          (Icc_mem_nhds hu_ab.1 hu_ab.2)
        rwa [hclamp] at hdw
      exact (hw' u hu_ab).sub hφ_u
    have hanti : AntitoneOn (fun x ↦ w x - φ x) (Icc t s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t s)
        ((hw_cont.mono hIcc_sub).sub (hφ_cont.mono hIcc_sub)) ?_ ?_
      · rw [interior_Icc]
        exact fun u hu ↦ (hderiv_diff u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hderiv_diff u hu).deriv]
        exact sub_nonpos.mpr (hw_sup u (hIoo_sub hu))
    have hineq := hanti ⟨le_rfl, hts.le⟩ ⟨hts.le, le_rfl⟩ hts.le
    have hws : φ s ≤ w s := sub_nonpos.mp hsS.2
    linarith

/-- **Compact-interval backward upper/lower solution existence theorem**: if `v ≤ w` are
continuous on `[a, b]` and differentiable on `(a, b)` satisfying `w' ≤ α(·, w)` and
`α(·, v) ≤ v'` on `(a, b)`, and `α` is jointly continuous on the graph band
`{(x, y) | x ∈ [a, b] ∧ v x ≤ y ≤ w x}`, then for every terminal value `yb ∈ [v b, w b]` there
exists a solution `φ` on `[a, b]` with `φ b = yb` and `v ≤ φ ≤ w` on `[a, b]`. -/
theorem exists_hasDerivWithinAt_Icc_between_of_backward
    {a b : ℝ} (hab : a ≤ b) {v w v' w' : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {yb : ℝ}
    (hv_cont : ContinuousOn v (Icc a b)) (hw_cont : ContinuousOn w (Icc a b))
    (hv' : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hw' : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hvw : ∀ x ∈ Icc a b, v x ≤ w x)
    (hα : ContinuousOn (uncurry α)
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (hw_sup : ∀ x ∈ Ioo a b, w' x ≤ α x (w x))
    (hv_sub : ∀ x ∈ Ioo a b, α x (v x) ≤ v' x)
    (hyb : yb ∈ Icc (v b) (w b)) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a b) ∧ φ b = yb ∧
      (∀ x ∈ Icc a b, v x ≤ φ x ∧ φ x ≤ w x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt φ (α x (φ x)) (Icc a b) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt φ (α x (φ x)) x) := by
  let pProj : ℝ → ℝ := fun x ↦ (projIcc a b hab x : ℝ)
  have hpProj_cont : Continuous pProj := continuous_subtypeVal.comp continuous_projIcc
  have hpProj_mem : ∀ x, pProj x ∈ Icc a b := fun x ↦ (projIcc a b hab x).property
  have hvπ_cont : Continuous (fun x ↦ v (pProj x)) :=
    hv_cont.comp_continuous hpProj_cont hpProj_mem
  have hwπ_cont : Continuous (fun x ↦ w (pProj x)) :=
    hw_cont.comp_continuous hpProj_cont hpProj_mem
  let clamp : ℝ → ℝ → ℝ := fun x y ↦ max (v (pProj x)) (min (w (pProj x)) y)
  let αBar : ℝ → ℝ → ℝ := fun x y ↦ α (pProj x) (clamp x y)
  have hclamp_cont : Continuous (fun p : ℝ × ℝ ↦ clamp p.1 p.2) :=
    (hvπ_cont.comp continuous_fst).max ((hwπ_cont.comp continuous_fst).min continuous_snd)
  have hband : ∀ p : ℝ × ℝ,
      (pProj p.1, clamp p.1 p.2) ∈
        {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ v q.1 ≤ q.2 ∧ q.2 ≤ w q.1} := by
    intro p
    refine ⟨hpProj_mem p.1, le_max_left _ _, max_le (hvw _ (hpProj_mem p.1)) (min_le_left _ _)⟩
  have hαBar_cont : Continuous (uncurry αBar) :=
    hα.comp_continuous ((hpProj_cont.comp continuous_fst).prodMk hclamp_cont) hband
  obtain ⟨L, hL_nonneg, hL_bound⟩ :=
    exists_max_norm_on_band_Icc hab hv_cont hw_cont hvw hα
  have hαBar_bound : ∀ t ∈ Icc a b, ∀ y ∈ closedBall yb (L * (b - a) + 1), ‖αBar t y‖ ≤ L := by
    intro t _ y _
    have hm := hband (t, y)
    exact hL_bound (pProj t) hm.1 (clamp t y) ⟨hm.2.1, hm.2.2⟩
  have hr_nonneg : 0 ≤ L * (b - a) + 1 := by nlinarith [sub_nonneg.mpr hab]
  have hmul : L * max (b - b) (b - a) ≤ L * (b - a) + 1 := by
    rw [sub_self, max_eq_right (sub_nonneg.mpr hab)]
    linarith
  obtain ⟨φ, hφ_cont, hφb, -, hφ_deriv⟩ :=
    exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (right_mem_Icc.mpr hab) hr_nonneg hL_nonneg hmul hαBar_cont.continuousOn hαBar_bound
  have hφ_deriv' : ∀ x ∈ Icc a b,
      HasDerivWithinAt φ (α x (max (v x) (min (w x) (φ x)))) (Icc a b) x := by
    intro x hx
    have hpx : pProj x = x := congrArg Subtype.val (projIcc_of_mem hab hx)
    have hd := hφ_deriv x hx
    simpa only [αBar, clamp, hpx] using hd
  have hbtw : ∀ x ∈ Icc a b, v x ≤ φ x ∧ φ x ≤ w x :=
    trap_Icc_of_backward hab hv_cont hw_cont hv' hw' hvw hw_sup hv_sub
      hφ_cont.continuousOn hφ_deriv' (hφb ▸ hyb)
  have hderiv_exact : ∀ x ∈ Icc a b, HasDerivWithinAt φ (α x (φ x)) (Icc a b) x := by
    intro x hx
    have hclamp : max (v x) (min (w x) (φ x)) = φ x := by
      rw [min_eq_right (hbtw x hx).2, max_eq_right (hbtw x hx).1]
    have hd := hφ_deriv' x hx
    rwa [hclamp] at hd
  refine ⟨φ, hφ_cont.continuousOn, hφb, hbtw, hderiv_exact, fun x hx ↦ ?_⟩
  exact (hderiv_exact x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma rev_Icc_maps (a b : ℝ) :
    MapsTo (fun s ↦ a + b - s) (Icc a b) (Icc a b) ∧
    MapsTo (fun s ↦ a + b - s) (Ioo a b) (Ioo a b) ∧
    ∀ s : ℝ, HasDerivAt (fun r ↦ a + b - r) (-1) s :=
  ⟨fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
   fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
   fun s ↦ ((hasDerivAt_const s (a + b)).sub (hasDerivAt_id s)).congr_deriv (by ring)⟩

/-- **Compact-interval forward upper/lower solution existence theorem**: if `v ≤ w` are
continuous on `[a, b]` and differentiable on `(a, b)` satisfying `v' ≤ α(·, v)` and
`α(·, w) ≤ w'` on `(a, b)`, and `α` is jointly continuous on the graph band
`{(x, y) | x ∈ [a, b] ∧ v x ≤ y ≤ w x}`, then for every initial value `ya ∈ [v a, w a]` there
exists a solution `φ` on `[a, b]` with `φ a = ya` and `v ≤ φ ≤ w` on `[a, b]`. -/
theorem exists_hasDerivWithinAt_Icc_between_of_forward
    {a b : ℝ} (hab : a ≤ b) {v w v' w' : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ya : ℝ}
    (hv_cont : ContinuousOn v (Icc a b)) (hw_cont : ContinuousOn w (Icc a b))
    (hv' : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hw' : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hvw : ∀ x ∈ Icc a b, v x ≤ w x)
    (hα : ContinuousOn (uncurry α)
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (hv_sub : ∀ x ∈ Ioo a b, v' x ≤ α x (v x))
    (hw_sup : ∀ x ∈ Ioo a b, α x (w x) ≤ w' x)
    (hya : ya ∈ Icc (v a) (w a)) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a b) ∧ φ a = ya ∧
      (∀ x ∈ Icc a b, v x ≤ φ x ∧ φ x ≤ w x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt φ (α x (φ x)) (Icc a b) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt φ (α x (φ x)) x) := by
  obtain ⟨hIcc, hIoo, hrev_d⟩ := rev_Icc_maps a b
  let r : ℝ → ℝ := fun s ↦ a + b - s
  have hr_cont : Continuous r := continuous_const.sub continuous_id
  let vr : ℝ → ℝ := fun s ↦ v (r s)
  let wr : ℝ → ℝ := fun s ↦ w (r s)
  let vr' : ℝ → ℝ := fun s ↦ -v' (r s)
  let wr' : ℝ → ℝ := fun s ↦ -w' (r s)
  let αr : ℝ → ℝ → ℝ := fun s y ↦ -α (r s) y
  have hvr_cont : ContinuousOn vr (Icc a b) := hv_cont.comp hr_cont.continuousOn hIcc
  have hwr_cont : ContinuousOn wr (Icc a b) := hw_cont.comp hr_cont.continuousOn hIcc
  have hvr' : ∀ s ∈ Ioo a b, HasDerivAt vr (vr' s) s := fun s hs ↦
    ((hv' (r s) (hIoo hs)).comp s (hrev_d s)).congr_deriv (by simp [vr'])
  have hwr' : ∀ s ∈ Ioo a b, HasDerivAt wr (wr' s) s := fun s hs ↦
    ((hw' (r s) (hIoo hs)).comp s (hrev_d s)).congr_deriv (by simp [wr'])
  have hαr_cont : ContinuousOn (uncurry αr)
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ vr p.1 ≤ p.2 ∧ p.2 ≤ wr p.1} := by
    have hmap : MapsTo (fun p : ℝ × ℝ ↦ (r p.1, p.2))
        {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ vr p.1 ≤ p.2 ∧ p.2 ≤ wr p.1}
        {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1} :=
      fun _ hp ↦ ⟨hIcc hp.1, hp.2.1, hp.2.2⟩
    exact (hα.comp ((hr_cont.comp continuous_fst).prodMk continuous_snd).continuousOn hmap).neg
  have hyb : ya ∈ Icc (vr b) (wr b) := by simpa [vr, wr, r] using hya
  obtain ⟨ψ, hψ_cont, hψb, hψ_btw, hψ_deriv, -⟩ :=
    exists_hasDerivWithinAt_Icc_between_of_backward hab hvr_cont hwr_cont hvr' hwr'
      (fun s hs ↦ hvw (r s) (hIcc hs)) hαr_cont
      (fun s hs ↦ neg_le_neg (hw_sup (r s) (hIoo hs)))
      (fun s hs ↦ neg_le_neg (hv_sub (r s) (hIoo hs))) hyb
  let φ : ℝ → ℝ := fun x ↦ ψ (r x)
  have hrr : ∀ x : ℝ, r (r x) = x := fun x ↦ by simp only [r]; ring
  have hφ_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt φ (α x (φ x)) (Icc a b) x := by
    intro x hx
    have hrd : HasDerivWithinAt r (-1) (Icc a b) x := (hrev_d x).hasDerivWithinAt
    have hd := (hψ_deriv (r x) (hIcc hx)).comp x hrd hIcc
    exact hd.congr_deriv (by simp only [αr, φ, hrr]; ring)
  refine ⟨φ, hψ_cont.comp hr_cont.continuousOn hIcc, ?_, ?_, hφ_deriv, fun x hx ↦ ?_⟩
  · simpa [φ, r] using hψb
  · intro x hx
    simpa only [vr, wr, φ, hrr] using hψ_btw (r x) (hIcc hx)
  · exact (hφ_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-! ## Global Half-Line Upper and Lower Solution Theorems (Walter's Theorem) -/

private lemma exists_diagonal_subseq {E : ℕ → Type*} [∀ k, TopologicalSpace (E k)]
    {K : ∀ k, Set (E k)} (hK : ∀ k, IsSeqCompact (K k))
    (f : ∀ k, ℕ → E k) (hf : ∀ k n, f k n ∈ K k) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ k, ∃ g ∈ K k, Tendsto (fun m ↦ f k (d m)) atTop (𝓝 g) := by
  classical
  have hstep : ∀ (k : ℕ) (σ : ℕ → ℕ), ∃ τ : ℕ → ℕ,
      StrictMono τ ∧ ∃ g ∈ K k, Tendsto (fun n ↦ f k (σ (τ n))) atTop (𝓝 g) := by
    intro k σ
    obtain ⟨g, hgK, τ, hτ, hlim⟩ :=
      (hK k).subseq_of_frequently_in (Frequently.of_forall fun n ↦ hf k (σ n))
    exact ⟨τ, hτ, g, hgK, hlim⟩
  let τ : ∀ (k : ℕ) (σ : ℕ → ℕ), ℕ → ℕ := fun k σ ↦ Classical.choose (hstep k σ)
  have hτ_mono : ∀ (k : ℕ) (σ : ℕ → ℕ), StrictMono (τ k σ) :=
    fun k σ ↦ (Classical.choose_spec (hstep k σ)).1
  have hτ_lim : ∀ (k : ℕ) (σ : ℕ → ℕ),
      ∃ g ∈ K k, Tendsto (fun n ↦ f k (σ (τ k σ n))) atTop (𝓝 g) :=
    fun k σ ↦ (Classical.choose_spec (hstep k σ)).2
  let sub : ℕ → ℕ → ℕ := Nat.rec (τ 0 id) fun k s ↦ s ∘ τ (k + 1) s
  have hsub_mono : ∀ k, StrictMono (sub k) := by
    intro k
    induction k with
    | zero => exact hτ_mono 0 id
    | succ k ih => exact ih.comp (hτ_mono (k + 1) (sub k))
  have hsub_lim : ∀ k, ∃ g ∈ K k, Tendsto (fun n ↦ f k (sub k n)) atTop (𝓝 g) := by
    intro k
    cases k with
    | zero => exact hτ_lim 0 id
    | succ k => exact hτ_lim (k + 1) (sub k)
  have hsub_factor : ∀ k j, k ≤ j → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ sub j = sub k ∘ ψ := by
    intro k j hkj
    induction j with
    | zero =>
      obtain rfl : k = 0 := Nat.le_zero.mp hkj
      exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨ψ, hψ, hcomp⟩ := ih (Nat.lt_succ_iff.mp hlt)
        refine ⟨ψ ∘ τ (j + 1) (sub j), hψ.comp (hτ_mono (j + 1) (sub j)), ?_⟩
        change sub j ∘ τ (j + 1) (sub j) = sub k ∘ (ψ ∘ τ (j + 1) (sub j))
        rw [hcomp]
        rfl
  let d : ℕ → ℕ := fun m ↦ sub m m
  have hd_mono : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    change sub m m < sub m (τ (m + 1) (sub m) (m + 1))
    apply hsub_mono m
    have hle : m + 1 ≤ τ (m + 1) (sub m) (m + 1) :=
      (hτ_mono (m + 1) (sub m)).id_le (m + 1)
    omega
  refine ⟨d, hd_mono, fun k ↦ ?_⟩
  obtain ⟨g, hgK, hlim⟩ := hsub_lim k
  refine ⟨g, hgK, tendsto_atTop'.2 fun U hU ↦ ?_⟩
  obtain ⟨N, hN⟩ := tendsto_atTop'.1 hlim U hU
  refine ⟨max k N, fun m hm ↦ ?_⟩
  obtain ⟨ψ, hψ, hcomp⟩ := hsub_factor k m (le_trans (le_max_left k N) hm)
  have hm_ge_N : N ≤ ψ m :=
    (le_trans (le_max_right k N) hm).trans (hψ.id_le m)
  have hdm : d m = sub k (ψ m) := congrFun hcomp m
  rw [hdm]
  exact hN (ψ m) hm_ge_N

private lemma abs_min_sub_min_le (x y c : ℝ) : |min x c - min y c| ≤ |x - y| := by
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x - y))] using
    abs_min_sub_min_le_max x c y c

private lemma exists_global_Ici_limit_of_Icc_solutions
    {a : ℝ} {v w : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ici a)) (hw_cont : ContinuousOn w (Ici a))
    (hvw : ∀ x ∈ Ici a, v x ≤ w x)
    (hα : ContinuousOn (uncurry α) {p : ℝ × ℝ | p.1 ∈ Ici a ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (φseq : ℕ → ℝ → ℝ)
    (hφ_cont : ∀ n : ℕ, ContinuousOn (φseq n) (Icc a (a + n)))
    (hφ_btw : ∀ n : ℕ, ∀ x ∈ Icc a (a + n), v x ≤ φseq n x ∧ φseq n x ≤ w x)
    (hφ_deriv : ∀ n : ℕ, ∀ x ∈ Icc a (a + n),
      HasDerivWithinAt (φseq n) (α x (φseq n x)) (Icc a (a + n)) x)
    (hφ_deriv_oo : ∀ n : ℕ, ∀ x ∈ Ioo a (a + n),
      HasDerivAt (φseq n) (α x (φseq n x)) x) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici a) ∧
      (∀ x ∈ Ici a, v x ≤ φ x ∧ φ x ≤ w x) ∧
      (∀ x ∈ Ici a, HasDerivWithinAt φ (α x (φ x)) (Ici a) x) ∧
      (∀ x ∈ Ioi a, HasDerivAt φ (α x (φ x)) x) ∧
      (∀ y : ℝ, (∀ n, φseq n a = y) → φ a = y) := by
  let I : ℕ → Set ℝ := fun k ↦ Icc a (a + k)
  have ha_le : ∀ k : ℕ, a ≤ a + k := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  let Kband : ℕ → Set (ℝ × ℝ) := fun k ↦ {p : ℝ × ℝ | p.1 ∈ I k ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1}
  have hα_K : ∀ k : ℕ, ContinuousOn (uncurry α) (Kband k) :=
    fun k ↦ hα.mono fun _ hp ↦ ⟨hp.1.1, hp.2.1, hp.2.2⟩
  have hL_ex : ∀ k : ℕ, ∃ L : ℝ≥0, ∀ x ∈ I k, ∀ y ∈ Icc (v x) (w x), ‖α x y‖ ≤ L := fun k ↦ by
    obtain ⟨L, hL0, hLb⟩ := exists_max_norm_on_band_Icc (ha_le k)
      (hv_cont.mono fun _ hx ↦ hx.1) (hw_cont.mono fun _ hx ↦ hx.1)
      (fun x hx ↦ hvw x hx.1) (hα_K k)
    exact ⟨⟨L, hL0⟩, hLb⟩
  let L : ℕ → ℝ≥0 := fun k ↦ Classical.choose (hL_ex k)
  have hL_bound : ∀ k x, x ∈ I k → ∀ y ∈ Icc (v x) (w x), ‖α x y‖ ≤ L k :=
    fun k x hx y hy ↦ (Classical.choose_spec (hL_ex k)) x hx y hy
  have hφ_lip : ∀ n : ℕ, LipschitzOnWith (L n) (φseq n) (I n) := fun n ↦
    (convex_Icc a (a + n)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (hφ_deriv n) fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hL_bound n x hx (φseq n x) (hφ_btw n x hx)
  let φext : ℕ → ℝ → ℝ := fun n x ↦ φseq n (min x (a + n))
  have hmin_mem : ∀ n {k x}, x ∈ I k → min x (a + n) ∈ I n := fun n _ _ hx ↦
    ⟨le_min hx.1 (ha_le n), min_le_right _ _⟩
  have hφext_eq : ∀ {n k x}, k ≤ n → x ∈ I k → φext n x = φseq n x := fun hkn hx ↦ by
    dsimp only [φext]
    rw [min_eq_left (hx.2.trans (by gcongr))]
  have hφext_cont : ∀ k n : ℕ, Continuous (fun x : I k ↦ φext n x.val) := fun k n ↦
    (hφ_cont n).comp_continuous (continuous_subtypeVal.min continuous_const)
      fun x ↦ hmin_mem n x.property
  let F : ∀ k : ℕ, ℕ → C(I k, ℝ) := fun k n ↦ ⟨fun x ↦ φext n x.val, hφext_cont k n⟩
  have hEqui : ∀ k : ℕ, Equicontinuous (fun n ↦ ⇑(F k n)) := fun k ↦ by
    let Lhat : ℝ≥0 := max (L k) (Finset.sup (Finset.range k) L)
    have hLhat_ge : ∀ n : ℕ, n < k → L n ≤ Lhat :=
      fun n hn ↦ le_trans (Finset.le_sup (Finset.mem_range.mpr hn)) (le_max_right _ _)
    have hFlip : ∀ n : ℕ, LipschitzWith Lhat (⇑(F k n)) := fun n ↦
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        change |φext n x₁.val - φext n x₂.val| ≤ (Lhat : ℝ) * dist x₁ x₂
        by_cases hkn : k ≤ n
        · rw [hφext_eq hkn x₁.property, hφext_eq hkn x₂.property]
          refine ((convex_Icc a (a + k)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
            (fun x hx ↦ (hφ_deriv n x ⟨hx.1, hx.2.trans (by gcongr)⟩).mono
              (Icc_subset_Icc_right (by gcongr)))
            (fun x hx ↦ by
              rw [← NNReal.coe_le_coe, coe_nnNorm]
              exact hL_bound k x hx (φseq n x)
                (hφ_btw n x ⟨hx.1, hx.2.trans (by gcongr)⟩))).dist_le_mul
            x₁.val x₁.property x₂.val x₂.property |>.trans
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
        · calc |φseq n (min x₁.val (a + n)) - φseq n (min x₂.val (a + n))|
            _ ≤ (L n : ℝ) * |min x₁.val (a + n) - min x₂.val (a + n)| :=
              (hφ_lip n).dist_le_mul _ (hmin_mem n x₁.property) _ (hmin_mem n x₂.property)
            _ ≤ (L n : ℝ) * |x₁.val - x₂.val| :=
              mul_le_mul_of_nonneg_left (abs_min_sub_min_le x₁.val x₂.val (a + n)) (L n).coe_nonneg
            _ = (L n : ℝ) * dist x₁ x₂ := by rw [Subtype.dist_eq, Real.dist_eq]
            _ ≤ (Lhat : ℝ) * dist x₁ x₂ :=
              mul_le_mul_of_nonneg_right
                (NNReal.coe_le_coe.mpr (hLhat_ge n (Nat.lt_of_not_le hkn))) dist_nonneg
    exact (LipschitzWith.uniformEquicontinuous (fun n ↦ ⇑(F k n)) Lhat hFlip).equicontinuous
  have hPtCpt : ∀ k : ℕ, ∀ x : I k, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ n : ℕ, F k n x ∈ Q := by
    intro k x
    have hI_ne : (I k).Nonempty := ⟨a, left_mem_Icc.mpr (ha_le k)⟩
    obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMinOn hI_ne (hv_cont.mono fun _ hx ↦ hx.1)
    obtain ⟨xM, -, hxM⟩ := isCompact_Icc.exists_isMaxOn hI_ne (hw_cont.mono fun _ hx ↦ hx.1)
    refine ⟨Icc (v xm) (w xM), isCompact_Icc, fun n ↦ ?_⟩
    have hm_n : min x.val (a + n) ∈ I n := hmin_mem n x.property
    have hm_k : min x.val (a + n) ∈ I k := ⟨hm_n.1, (min_le_left _ _).trans x.property.2⟩
    exact ⟨(hxm hm_k).trans (hφ_btw n _ hm_n).1, (hφ_btw n _ hm_n).2.trans (hxM hm_k)⟩
  have hKseq : ∀ k : ℕ, IsSeqCompact (closure (range (F k))) := fun k ↦
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous (hEqui k) (hPtCpt k)).isSeqCompact
  obtain ⟨d, hd_mono, hd_lim⟩ :=
    exists_diagonal_subseq hKseq F fun k n ↦ subset_closure (mem_range_self n)
  let g : ∀ k : ℕ, C(I k, ℝ) := fun k ↦ Classical.choose (hd_lim k)
  let φ : ℝ → ℝ := fun t ↦ limUnder atTop (fun m ↦ φext (d m) t)
  have hφ_eq_g : ∀ k (t : ℝ) (ht : t ∈ I k), φ t = g k ⟨t, ht⟩ ∧
      Tendsto (fun m ↦ φext (d m) t) atTop (𝓝 (φ t)) := by
    intro k t ht
    have hlim : Tendsto (fun m ↦ φext (d m) t) atTop (𝓝 (g k ⟨t, ht⟩)) :=
      ((continuous_eval_const (⟨t, ht⟩ : I k)).continuousAt.tendsto).comp
        (Classical.choose_spec (hd_lim k)).2
    have hval : φ t = g k ⟨t, ht⟩ := hlim.limUnder_eq
    exact ⟨hval, hval ▸ hlim⟩
  have hφ_cont_I : ∀ k : ℕ, ContinuousOn φ (I k) := fun k ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (I k).domRestrict φ = ⇑(g k) := by ext ⟨t, ht⟩; exact (hφ_eq_g k t ht).1
    rw [hfun]
    exact (g k).continuous
  have hφ_btw_Ici : ∀ x ∈ Ici a, v x ≤ φ x ∧ φ x ≤ w x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge (x - a)
    have hxI : x ∈ I k := ⟨mem_Ici.mp hx, by linarith [mem_Ici.mp hx]⟩
    have hev : ∀ᶠ m in atTop, v x ≤ φext (d m) x ∧ φext (d m) x ≤ w x :=
      eventually_atTop.2 ⟨k, fun m hm ↦ by
        have hkm : k ≤ d m := hm.trans (hd_mono.id_le m)
        rw [hφext_eq hkm hxI]
        exact hφ_btw (d m) x ⟨hx, hxI.2.trans (by gcongr)⟩⟩
    exact ⟨ge_of_tendsto (hφ_eq_g k x hxI).2 (hev.mono fun _ h ↦ h.1),
      le_of_tendsto (hφ_eq_g k x hxI).2 (hev.mono fun _ h ↦ h.2)⟩
  have hφ_int : ∀ k t, t ∈ I k → φ t = φ a + ∫ s in a..t, α s (φ s) := by
    intro k t ht
    have hlim_sub : Tendsto (fun m ↦ φext (d m) t - φext (d m) a) atTop (𝓝 (φ t - φ a)) :=
      (hφ_eq_g k t ht).2.sub (hφ_eq_g k a (left_mem_Icc.mpr (ha_le k))).2
    have hlim_int : Tendsto (fun m ↦ ∫ s in a..t, α s (φext (d m) s)) atTop
        (𝓝 (∫ s in a..t, α s (φ s))) := by
      simp only [intervalIntegral.integral_of_le ht.1]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (L k : ℝ)) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · refine eventually_atTop.2 ⟨k, fun m hm ↦ ?_⟩
        have hkm : k ≤ d m := hm.trans (hd_mono.id_le m)
        have hsub_t : Ioc a t ⊆ I k := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        refine ((hα_K k).comp (continuousOn_id.prodMk
          (((hφ_cont (d m)).mono (hsub_t.trans (Icc_subset_Icc_right (by gcongr)))).congr
            fun s hs ↦ hφext_eq hkm (hsub_t hs))) fun s hs ↦ ?_).aestronglyMeasurable
          measurableSet_Ioc
        have hsI : s ∈ I k := hsub_t hs
        change (s, φext (d m) s) ∈ Kband k
        rw [hφext_eq hkm hsI]
        exact ⟨hsI, hφ_btw (d m) s ⟨hsI.1, hsI.2.trans (by gcongr)⟩⟩
      · refine eventually_atTop.2 ⟨k, fun m hm ↦
          ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_⟩
        have hkm : k ≤ d m := hm.trans (hd_mono.id_le m)
        have hsI : s ∈ I k := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [hφext_eq hkm hsI]
        exact hL_bound k s hsI (φseq (d m) s) (hφ_btw (d m) s ⟨hsI.1, hsI.2.trans (by gcongr)⟩)
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        have hsI : s ∈ I k := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hp_mem : ∀ᶠ m in atTop, (s, φext (d m) s) ∈ Kband k :=
          eventually_atTop.2 ⟨k, fun m hm ↦ by
            have hkm : k ≤ d m := hm.trans (hd_mono.id_le m)
            rw [hφext_eq hkm hsI]
            exact ⟨hsI, hφ_btw (d m) s ⟨hsI.1, hsI.2.trans (by gcongr)⟩⟩⟩
        exact ((hα_K k).continuousWithinAt ⟨hsI, hφ_btw_Ici s hsI.1⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds (hφ_eq_g k s hsI).2) hp_mem)
    have hmatch : ∀ᶠ m in atTop,
        φext (d m) t - φext (d m) a = ∫ s in a..t, α s (φext (d m) s) := by
      refine eventually_atTop.2 ⟨k, fun m hm ↦ ?_⟩
      have hkm : k ≤ d m := hm.trans (hd_mono.id_le m)
      have ht_dm : Icc a t ⊆ I (d m) :=
        (Icc_subset_Icc_right ht.2).trans (Icc_subset_Icc_right (by gcongr))
      have hint_m : IntervalIntegrable (fun s ↦ α s (φseq (d m) s)) volume a t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        exact (hα_K k).comp (continuousOn_id.prodMk ((hφ_cont (d m)).mono ht_dm))
          fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hφ_btw (d m) s (ht_dm hs)⟩
      have heq_m : ∫ s in a..t, α s (φseq (d m) s) = φseq (d m) t - φseq (d m) a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hφ_cont (d m)).mono ht_dm)
          (fun s hs ↦ hφ_deriv_oo (d m) s ⟨hs.1, hs.2.trans_le (ht.2.trans (by gcongr))⟩) hint_m
      have heq_int : ∫ s in a..t, α s (φext (d m) s) = ∫ s in a..t, α s (φseq (d m) s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs
          rw [hφext_eq hkm ⟨hs.1, hs.2.trans ht.2⟩]
      rw [heq_int, heq_m, hφext_eq hkm ht, hφext_eq hkm (left_mem_Icc.mpr (ha_le k))]
    linarith [tendsto_nhds_unique (hlim_sub.congr' hmatch) hlim_int]
  have hmem_nhds : ∀ t ∈ Ici a, ∀ k : ℕ, t - a < k → I k ∈ 𝓝[Ici a] t := fun t ht k hk ↦
    mem_nhdsWithin.mpr ⟨Iio (a + k), isOpen_Iio, mem_Iio.mpr (by linarith [mem_Ici.mp ht]),
      fun _ hu ↦ ⟨mem_Ici.mp hu.2, (mem_Iio.mp hu.1).le⟩⟩
  have hφ_cont_Ici : ContinuousOn φ (Ici a) := fun t ht ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (t - a)
    exact ((hφ_cont_I k).continuousWithinAt ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin
      (hmem_nhds t ht k hk)
  have hφ_deriv_Ici : ∀ t ∈ Ici a, HasDerivWithinAt φ (α t (φ t)) (Ici a) t := fun t ht ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (t - a)
    have htI : t ∈ I k := ⟨mem_Ici.mp ht, by linarith⟩
    have : Fact (t ∈ I k) := ⟨htI⟩
    have hcont_αφ : ContinuousOn (fun s ↦ α s (φ s)) (I k) :=
      (hα_K k).comp (continuousOn_id.prodMk (hφ_cont_I k)) fun s hs ↦ ⟨hs, hφ_btw_Ici s hs.1⟩
    have hint : IntervalIntegrable (fun s ↦ α s (φ s)) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (mem_Ici.mp ht)]
      exact hcont_αφ.mono (Icc_subset_Icc_right htI.2)
    have hd_int : HasDerivWithinAt (fun u ↦ φ a + ∫ s in a..u, α s (φ s)) (α t (φ t)) (I k) t :=
      (intervalIntegral.integral_hasDerivWithinAt_right hint
        (hcont_αφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hcont_αφ.continuousWithinAt htI)).const_add (φ a)
    have hd_I : HasDerivWithinAt φ (α t (φ t)) (I k) t :=
      hd_int.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun u hu ↦ hφ_int k u hu)
        (hφ_int k t htI)
    exact hd_I.mono_of_mem_nhdsWithin (hmem_nhds t ht k hk)
  refine ⟨φ, hφ_cont_Ici, hφ_btw_Ici, hφ_deriv_Ici, fun t ht ↦ ?_, fun y hy ↦ ?_⟩
  · exact (hφ_deriv_Ici t (mem_Ioi.mp ht).le).hasDerivAt (Ici_mem_nhds ht)
  · have haI0 : a ∈ I 0 := left_mem_Icc.mpr (ha_le 0)
    have hconst : (fun m ↦ φext (d m) a) = fun _ ↦ y := by
      ext m
      rw [hφext_eq (Nat.zero_le _) haI0]
      exact hy (d m)
    have hlim := (hφ_eq_g 0 a haI0).2
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Walter's global upper/lower solution theorem on `[a, ∞)` (backward bounds)**:
if `v ≤ w` are continuous on `[a, ∞)` and differentiable on `(a, ∞)` satisfying `w' ≤ α(·, w)`
and `α(·, v) ≤ v'` on `(a, ∞)`, and `α` is jointly continuous on the graph band
`{(x, y) | a ≤ x ∧ v x ≤ y ≤ w x}`, then there exists a global solution `φ` on `[a, ∞)`
satisfying `v x ≤ φ x ≤ w x` for every `x ≥ a`. -/
theorem exists_hasDerivWithinAt_Ici_between_of_backward
    {a : ℝ} {v w v' w' : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ici a)) (hw_cont : ContinuousOn w (Ici a))
    (hv' : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (hw' : ∀ x ∈ Ioi a, HasDerivAt w (w' x) x)
    (hvw : ∀ x ∈ Ici a, v x ≤ w x)
    (hα : ContinuousOn (uncurry α)
      {p : ℝ × ℝ | p.1 ∈ Ici a ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (hw_sup : ∀ x ∈ Ioi a, w' x ≤ α x (w x))
    (hv_sub : ∀ x ∈ Ioi a, α x (v x) ≤ v' x) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici a) ∧
      (∀ x ∈ Ici a, v x ≤ φ x ∧ φ x ≤ w x) ∧
      (∀ x ∈ Ici a, HasDerivWithinAt φ (α x (φ x)) (Ici a) x) ∧
      (∀ x ∈ Ioi a, HasDerivAt φ (α x (φ x)) x) := by
  have ha_le : ∀ n : ℕ, a ≤ a + n := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsol : ∀ n : ℕ, ∃ φn : ℝ → ℝ, ContinuousOn φn (Icc a (a + n)) ∧
      (∀ x ∈ Icc a (a + n), v x ≤ φn x ∧ φn x ≤ w x) ∧
      (∀ x ∈ Icc a (a + n), HasDerivWithinAt φn (α x (φn x)) (Icc a (a + n)) x) ∧
      (∀ x ∈ Ioo a (a + n), HasDerivAt φn (α x (φn x)) x) := fun n ↦ by
    obtain ⟨φn, h1, -, h3, h4, h5⟩ := exists_hasDerivWithinAt_Icc_between_of_backward (ha_le n)
      (hv_cont.mono fun _ hx ↦ hx.1) (hw_cont.mono fun _ hx ↦ hx.1)
      (fun x hx ↦ hv' x hx.1) (fun x hx ↦ hw' x hx.1) (fun x hx ↦ hvw x hx.1)
      (hα.mono fun _ hp ↦ ⟨hp.1.1, hp.2.1, hp.2.2⟩) (fun x hx ↦ hw_sup x hx.1)
      (fun x hx ↦ hv_sub x hx.1) ⟨le_rfl, hvw (a + n) (ha_le n)⟩
    exact ⟨φn, h1, h3, h4, h5⟩
  let φseq : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (hsol n)
  obtain ⟨φ, h1, h2, h3, h4, -⟩ :=
    exists_global_Ici_limit_of_Icc_solutions hv_cont hw_cont hvw hα φseq
      (fun n ↦ (Classical.choose_spec (hsol n)).1)
      (fun n ↦ (Classical.choose_spec (hsol n)).2.1)
      (fun n ↦ (Classical.choose_spec (hsol n)).2.2.1)
      (fun n ↦ (Classical.choose_spec (hsol n)).2.2.2)
  exact ⟨φ, h1, h2, h3, h4⟩

/-- **Walter's global upper/lower solution theorem on `[a, ∞)` (forward bounds)**:
if `v ≤ w` are continuous on `[a, ∞)` and differentiable on `(a, ∞)` satisfying `v' ≤ α(·, v)`
and `α(·, w) ≤ w'` on `(a, ∞)`, and `α` is jointly continuous on the graph band
`{(x, y) | a ≤ x ∧ v x ≤ y ≤ w x}`, then for every initial value `ya ∈ [v a, w a]` there exists
a global solution `φ` on `[a, ∞)` with `φ a = ya` and `v x ≤ φ x ≤ w x` for every `x ≥ a`. -/
theorem exists_hasDerivWithinAt_Ici_between_of_forward
    {a : ℝ} {v w v' w' : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {ya : ℝ}
    (hv_cont : ContinuousOn v (Ici a)) (hw_cont : ContinuousOn w (Ici a))
    (hv' : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (hw' : ∀ x ∈ Ioi a, HasDerivAt w (w' x) x)
    (hvw : ∀ x ∈ Ici a, v x ≤ w x)
    (hα : ContinuousOn (uncurry α)
      {p : ℝ × ℝ | p.1 ∈ Ici a ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (hv_sub : ∀ x ∈ Ioi a, v' x ≤ α x (v x))
    (hw_sup : ∀ x ∈ Ioi a, α x (w x) ≤ w' x)
    (hya : ya ∈ Icc (v a) (w a)) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici a) ∧ φ a = ya ∧
      (∀ x ∈ Ici a, v x ≤ φ x ∧ φ x ≤ w x) ∧
      (∀ x ∈ Ici a, HasDerivWithinAt φ (α x (φ x)) (Ici a) x) ∧
      (∀ x ∈ Ioi a, HasDerivAt φ (α x (φ x)) x) := by
  have ha_le : ∀ n : ℕ, a ≤ a + n := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsol : ∀ n : ℕ, ∃ φn : ℝ → ℝ, ContinuousOn φn (Icc a (a + n)) ∧ φn a = ya ∧
      (∀ x ∈ Icc a (a + n), v x ≤ φn x ∧ φn x ≤ w x) ∧
      (∀ x ∈ Icc a (a + n), HasDerivWithinAt φn (α x (φn x)) (Icc a (a + n)) x) ∧
      (∀ x ∈ Ioo a (a + n), HasDerivAt φn (α x (φn x)) x) := fun n ↦
    exists_hasDerivWithinAt_Icc_between_of_forward (ha_le n)
      (hv_cont.mono fun _ hx ↦ hx.1) (hw_cont.mono fun _ hx ↦ hx.1)
      (fun x hx ↦ hv' x hx.1) (fun x hx ↦ hw' x hx.1) (fun x hx ↦ hvw x hx.1)
      (hα.mono fun _ hp ↦ ⟨hp.1.1, hp.2.1, hp.2.2⟩) (fun x hx ↦ hv_sub x hx.1)
      (fun x hx ↦ hw_sup x hx.1) hya
  let φseq : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (hsol n)
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ :=
    exists_global_Ici_limit_of_Icc_solutions hv_cont hw_cont hvw hα φseq
      (fun n ↦ (Classical.choose_spec (hsol n)).1)
      (fun n ↦ (Classical.choose_spec (hsol n)).2.2.1)
      (fun n ↦ (Classical.choose_spec (hsol n)).2.2.2.1)
      (fun n ↦ (Classical.choose_spec (hsol n)).2.2.2.2)
  exact ⟨φ, h1, h5 ya fun n ↦ (Classical.choose_spec (hsol n)).2.1, h2, h3, h4⟩

/-- **Walter's global upper/lower solution theorem on `(-∞, a]` (forward bounds)**:
if `v ≤ w` are continuous on `(-∞, a]` and differentiable on `(-∞, a)` satisfying `v' ≤ α(·, v)`
and `α(·, w) ≤ w'` on `(-∞, a)`, and `α` is jointly continuous on the graph band
`{(x, y) | x ≤ a ∧ v x ≤ y ≤ w x}`, then there exists a global solution `φ` on `(-∞, a]`
satisfying `v x ≤ φ x ≤ w x` for every `x ≤ a`. -/
theorem exists_hasDerivWithinAt_Iic_between_of_forward
    {a : ℝ} {v w v' w' : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn v (Iic a)) (hw_cont : ContinuousOn w (Iic a))
    (hv' : ∀ x ∈ Iio a, HasDerivAt v (v' x) x)
    (hw' : ∀ x ∈ Iio a, HasDerivAt w (w' x) x)
    (hvw : ∀ x ∈ Iic a, v x ≤ w x)
    (hα : ContinuousOn (uncurry α)
      {p : ℝ × ℝ | p.1 ∈ Iic a ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1})
    (hv_sub : ∀ x ∈ Iio a, v' x ≤ α x (v x))
    (hw_sup : ∀ x ∈ Iio a, α x (w x) ≤ w' x) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Iic a) ∧
      (∀ x ∈ Iic a, v x ≤ φ x ∧ φ x ≤ w x) ∧
      (∀ x ∈ Iic a, HasDerivWithinAt φ (α x (φ x)) (Iic a) x) ∧
      (∀ x ∈ Iio a, HasDerivAt φ (α x (φ x)) x) := by
  have hmaps_Iic : MapsTo (fun s : ℝ ↦ -s) (Iic a) (Ici (-a)) :=
    fun _ hx ↦ mem_Ici.mpr (neg_le_neg (mem_Iic.mp hx))
  have hmaps_Ici : MapsTo (fun s : ℝ ↦ -s) (Ici (-a)) (Iic a) :=
    fun _ hx ↦ mem_Iic.mpr (neg_le.mp (mem_Ici.mp hx))
  have hmaps_Ioi : MapsTo (fun s : ℝ ↦ -s) (Ioi (-a)) (Iio a) :=
    fun _ hx ↦ mem_Iio.mpr (neg_lt.mp (mem_Ioi.mp hx))
  have hneg_d : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -r) (-1) s :=
    fun s ↦ (hasDerivAt_id s).neg
  let vr : ℝ → ℝ := fun s ↦ v (-s)
  let wr : ℝ → ℝ := fun s ↦ w (-s)
  let vr' : ℝ → ℝ := fun s ↦ -v' (-s)
  let wr' : ℝ → ℝ := fun s ↦ -w' (-s)
  let αr : ℝ → ℝ → ℝ := fun s y ↦ -α (-s) y
  have hvr_cont : ContinuousOn vr (Ici (-a)) := hv_cont.comp continuous_neg.continuousOn hmaps_Ici
  have hwr_cont : ContinuousOn wr (Ici (-a)) := hw_cont.comp continuous_neg.continuousOn hmaps_Ici
  have hvr' : ∀ s ∈ Ioi (-a), HasDerivAt vr (vr' s) s := fun s hs ↦
    ((hv' (-s) (hmaps_Ioi hs)).comp s (hneg_d s)).congr_deriv (by simp [vr'])
  have hwr' : ∀ s ∈ Ioi (-a), HasDerivAt wr (wr' s) s := fun s hs ↦
    ((hw' (-s) (hmaps_Ioi hs)).comp s (hneg_d s)).congr_deriv (by simp [wr'])
  have hαr_cont : ContinuousOn (uncurry αr)
      {p : ℝ × ℝ | p.1 ∈ Ici (-a) ∧ vr p.1 ≤ p.2 ∧ p.2 ≤ wr p.1} := by
    have hmap : MapsTo (fun p : ℝ × ℝ ↦ (-p.1, p.2))
        {p : ℝ × ℝ | p.1 ∈ Ici (-a) ∧ vr p.1 ≤ p.2 ∧ p.2 ≤ wr p.1}
        {p : ℝ × ℝ | p.1 ∈ Iic a ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1} :=
      fun _ hp ↦ ⟨hmaps_Ici hp.1, hp.2.1, hp.2.2⟩
    exact (hα.comp (continuous_neg.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      hmap).neg
  obtain ⟨ψ, hψ_cont, hψ_btw, hψ_deriv, -⟩ :=
    exists_hasDerivWithinAt_Ici_between_of_backward hvr_cont hwr_cont hvr' hwr'
      (fun s hs ↦ hvw (-s) (hmaps_Ici hs)) hαr_cont
      (fun s hs ↦ neg_le_neg (hw_sup (-s) (hmaps_Ioi hs)))
      (fun s hs ↦ neg_le_neg (hv_sub (-s) (hmaps_Ioi hs)))
  let φ : ℝ → ℝ := fun x ↦ ψ (-x)
  have hφ_deriv : ∀ x ∈ Iic a, HasDerivWithinAt φ (α x (φ x)) (Iic a) x := by
    intro x hx
    have hd := (hψ_deriv (-x) (hmaps_Iic hx)).comp x (hneg_d x).hasDerivWithinAt hmaps_Iic
    exact hd.congr_deriv (by simp only [αr, φ, neg_neg]; ring)
  refine ⟨φ, hψ_cont.comp continuous_neg.continuousOn hmaps_Iic, fun x hx ↦ ?_, hφ_deriv,
    fun x hx ↦ ?_⟩
  · simpa [vr, wr, φ] using hψ_btw (-x) (hmaps_Iic hx)
  · exact (hφ_deriv x (mem_Iio.mp hx).le).hasDerivAt (Iic_mem_nhds hx)

/-! ## Nontrivial Witnesses and Sharpness Counterexamples -/

/-- Positive superlinear non-autonomous witness for
`ODE.exists_hasDerivWithinAt_Ici_between_of_backward` on `[0, ∞)`: with `α(x, y) = y ^ 3 + y`,
`v(x) = -(1 + x)⁻¹`, and `w(x) = (1 + x)⁻¹`, Walter's theorem produces a global solution trapped
in `[-(1 + x)⁻¹, (1 + x)⁻¹]` for all `x ≥ 0`. -/
theorem exists_hasDerivWithinAt_Ici_between_of_backward_witness :
    let v : ℝ → ℝ := fun x ↦ -(1 + x)⁻¹
    let w : ℝ → ℝ := fun x ↦ (1 + x)⁻¹
    let α : ℝ → ℝ → ℝ := fun _ y ↦ y ^ 3 + y
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧
      (∀ x ∈ Ici (0 : ℝ), v x ≤ φ x ∧ φ x ≤ w x) ∧
      (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt φ (α x (φ x)) (Ici 0) x) ∧
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ (α x (φ x)) x) := by
  let v : ℝ → ℝ := fun x ↦ -(1 + x)⁻¹
  let w : ℝ → ℝ := fun x ↦ (1 + x)⁻¹
  let v' : ℝ → ℝ := fun x ↦ ((1 + x) ^ 2)⁻¹
  let w' : ℝ → ℝ := fun x ↦ -((1 + x) ^ 2)⁻¹
  let α : ℝ → ℝ → ℝ := fun _ y ↦ y ^ 3 + y
  have hpos : ∀ x ∈ Ici (0 : ℝ), 0 < 1 + x := fun x hx ↦ by
    have hx' : 0 ≤ x := mem_Ici.mp hx
    linarith
  have hw_cont : ContinuousOn w (Ici 0) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun x hx ↦ (hpos x hx).ne')
  have hv_cont : ContinuousOn v (Ici 0) := hw_cont.neg
  have hw' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w (w' x) x := by
    intro x hx
    have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    exact (h1.inv (hpos x hx').ne').congr_deriv (by dsimp [w']; ring)
  have hv' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := fun x hx ↦
    ((hw' x hx).neg).congr_deriv (by dsimp [v', w']; ring)
  have hvw : ∀ x ∈ Ici (0 : ℝ), v x ≤ w x := fun x hx ↦ by
    have hp : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr (hpos x hx).le
    dsimp [v, w]
    linarith
  have hα : ContinuousOn (uncurry α)
      {p : ℝ × ℝ | p.1 ∈ Ici (0 : ℝ) ∧ v p.1 ≤ p.2 ∧ p.2 ≤ w p.1} :=
    (((continuous_pow 3).add continuous_id).comp continuous_snd).continuousOn
  have hw_sup : ∀ x ∈ Ioi (0 : ℝ), w' x ≤ α x (w x) := by
    intro x hx
    have hp : 0 < 1 + x := hpos x (mem_Ioi.mp hx).le
    have h1 : w' x ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))
    have h2 : 0 ≤ α x (w x) := by
      have hi : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr hp.le
      dsimp [α, w]
      positivity
    exact h1.trans h2
  have hv_sub : ∀ x ∈ Ioi (0 : ℝ), α x (v x) ≤ v' x := by
    intro x hx
    have hp : 0 < 1 + x := hpos x (mem_Ioi.mp hx).le
    have h1 : α x (v x) ≤ 0 := by
      have hi : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr hp.le
      dsimp [α, v]
      have hcube : (-(1 + x)⁻¹) ^ 3 = -((1 + x)⁻¹ ^ 3) := by ring
      linarith [pow_nonneg hi 3]
    have h2 : 0 ≤ v' x := inv_nonneg.mpr (sq_nonneg _)
    exact h1.trans h2
  exact exists_hasDerivWithinAt_Ici_between_of_backward
    hv_cont hw_cont hv' hw' hvw hα hw_sup hv_sub

/-- Positive superlinear non-autonomous witness for
`ODE.exists_hasDerivWithinAt_Ici_between_of_forward` on `[0, ∞)`: with `v = -1`, `w = 1`,
`α(x, y) = -y ^ 3 + (1 + x)⁻¹`, and `φ(0) = 0`, Walter's theorem yields a global bounded solution
satisfying `-1 ≤ φ x ≤ 1` for all `x ≥ 0`. -/
theorem exists_hasDerivWithinAt_Ici_between_of_forward_witness :
    let α : ℝ → ℝ → ℝ := fun x y ↦ -y ^ 3 + (1 + x)⁻¹
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧ φ 0 = 0 ∧
      (∀ x ∈ Ici (0 : ℝ), (-1 : ℝ) ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt φ (α x (φ x)) (Ici 0) x) ∧
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ (α x (φ x)) x) := by
  let α : ℝ → ℝ → ℝ := fun x y ↦ -y ^ 3 + (1 + x)⁻¹
  have hpos : ∀ x ∈ Ici (0 : ℝ), 0 < 1 + x := fun x hx ↦ by
    have hx' : 0 ≤ x := mem_Ici.mp hx
    linarith
  have hα : ContinuousOn (uncurry α)
      {p : ℝ × ℝ | p.1 ∈ Ici (0 : ℝ) ∧ (-1 : ℝ) ≤ p.2 ∧ p.2 ≤ 1} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ -(p.2 ^ 3))
        {p : ℝ × ℝ | p.1 ∈ Ici (0 : ℝ) ∧ (-1 : ℝ) ≤ p.2 ∧ p.2 ≤ 1} :=
      ((continuous_pow 3).comp continuous_snd).neg.continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + p.1)⁻¹)
        {p : ℝ × ℝ | p.1 ∈ Ici (0 : ℝ) ∧ (-1 : ℝ) ≤ p.2 ∧ p.2 ≤ 1} :=
      (continuousOn_const.add continuousOn_fst).inv₀ fun p hp ↦ (hpos p.1 hp.1).ne'
    exact h1.add h2
  have hv_sub : ∀ x ∈ Ioi (0 : ℝ), (0 : ℝ) ≤ α x (-1) := fun x hx ↦ by
    have hi : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr (hpos x (mem_Ioi.mp hx).le).le
    dsimp [α]
    linarith
  have hw_sup : ∀ x ∈ Ioi (0 : ℝ), α x 1 ≤ 0 := fun x hx ↦ by
    have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
    have hge : (1 : ℝ) ≤ 1 + x := by linarith
    have hi : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    dsimp [α]
    linarith
  exact exists_hasDerivWithinAt_Ici_between_of_forward continuousOn_const continuousOn_const
    (fun x _ ↦ hasDerivAt_const x (-1 : ℝ)) (fun x _ ↦ hasDerivAt_const x (1 : ℝ))
    (fun _ _ ↦ by norm_num) hα hv_sub hw_sup (by norm_num)

/-- Sharpness counterexample: dropping the missing boundary inequality (`α(x, w) ≤ w'` in the
forward setting, or `α(x, v) ≤ v'` in the backward setting) invalidates existence between `v = 0`
and `w = 1` on `[0, ∞)` for `α(x, y) = 1`. -/
theorem not_exists_hasDerivAt_Ici_between_without_bound :
    ¬ ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧
      (∀ x ∈ Ici (0 : ℝ), (0 : ℝ) ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ 1 x) := by
  rintro ⟨φ, hφ_cont, hφ_btw, hφ_deriv⟩
  have hdiff : ∫ x in (0 : ℝ)..2, (1 : ℝ) = φ 2 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (hφ_cont.mono (Icc_subset_Ici_self))
      (fun x hx ↦ hφ_deriv x hx.1)
      intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hdiff
  have h0 := (hφ_btw 0 (mem_Ici.mpr le_rfl)).1
  have h2 := (hφ_btw 2 (by norm_num)).2
  linarith

end ODE

end
