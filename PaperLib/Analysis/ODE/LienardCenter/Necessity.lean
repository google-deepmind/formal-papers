/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.LienardCenter.Basic

import PaperLib.Analysis.ODE.LienardCenter.Polar
import PaperLib.Analysis.ODE.LienardCenter.Sufficiency
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Analytic.Sign
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Necessity of Oddness, Cherkas's Center Characterization, and Witnesses

Strict branch-equation Grönwall comparison, winding-step contradiction, Cherkas's center
characterization (`ODE.isPhaseCenter_iff_eventually_odd_of_analytic`), and active witnesses
(`ODE.isIsochronousCenter_harmonic`, `ODE.isPhaseCenter_harmonic`,
`ODE.not_isPhaseCenter_quadDamping`).

## References

* Olga S. Rozanova, *Criterion of singularity formation for radial solutions of the pressureless
  Euler-Poisson equations in exceptional dimension*, arXiv:2408.13794 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Interval NNReal

namespace ODE

section Necessity

private lemma eq_zero_of_isLienardSol_of_zero {f g y : ℝ → ℝ} {r t₀ : ℝ} {Kf Kg : ℝ≥0}
    (hsol : IsLienardSol f g y) (hr : 0 ≤ r) (hKf : LipschitzOnWith Kf f (Icc (-r) r))
    (hKg : LipschitzOnWith Kg g (Icc (-r) r)) (hg0 : g 0 = 0)
    (hbnd : ∀ t, |y t| ≤ r ∧ |deriv y t| ≤ r) (ht₀ : y t₀ = 0 ∧ deriv y t₀ = 0) :
    ∀ t, y t = 0 ∧ deriv y t = 0 := fun t ↦ by
  let x : ℝ → ℝ × ℝ := fun s ↦ (y s, deriv y s)
  let x' : ℝ → ℝ × ℝ := fun s ↦ (deriv y s, -(f (y s) * deriv y s + g (y s)))
  let Mf := |f 0| + (Kf : ℝ) * r; let K := max 1 (Mf + (Kg : ℝ))
  have h_eq := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (E := ℝ × ℝ) (f := x)
    (f' := x') (K := K) (a := min t t₀) (b := max t t₀) (c := t₀)
    (fun s _ ↦ HasDerivAt.hasDerivWithinAt
      ((hsol.hasDerivAt_deriv s).prodMk (hsol.hasDerivAt_second s)))
    (fun s _ ↦ by
      have hs1 : y s ∈ Icc (-r) r := abs_le.mp (hbnd s).1
      have hf_bd : |f (y s)| ≤ Mf := by
        have h1 := hKf.dist_le_mul (y s) hs1 0 ⟨by linarith, hr⟩
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
        linarith [abs_sub_abs_le_abs_sub (f (y s)) (f 0), h1,
          mul_le_mul_of_nonneg_left (hbnd s).1 Kf.coe_nonneg]
      have hg_bd : |g (y s)| ≤ (Kg : ℝ) * |y s| := by
        simpa [Real.dist_eq, hg0] using hKg.dist_le_mul (y s) hs1 0 ⟨by linarith, hr⟩
      have hnx : ‖x s‖ = max |y s| |deriv y s| := by simp [x, Prod.norm_def]
      have hnx' : ‖x' s‖ = max |deriv y s| |-(f (y s) * deriv y s + g (y s))| := by
        simp [x', Prod.norm_def]
      rw [hnx, hnx']
      refine max_le ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity)
        (le_max_left 1 _))) ?_
      let D := f (y s) * deriv y s + g (y s)
      have htri : |-D| ≤ Mf * |deriv y s| + (Kg : ℝ) * |y s| := by
        rw [abs_neg]
        calc |D| ≤ |f (y s)| * |deriv y s| + |g (y s)| := by
              simpa [D, abs_mul] using abs_add_le (f (y s) * deriv y s) (g (y s))
          _ ≤ Mf * |deriv y s| + (Kg : ℝ) * |y s| :=
              add_le_add (mul_le_mul_of_nonneg_right hf_bd (abs_nonneg _)) hg_bd
      calc |-D| ≤ Mf * |deriv y s| + (Kg : ℝ) * |y s| := htri
        _ ≤ Mf * max |y s| |deriv y s| + (Kg : ℝ) * max |y s| |deriv y s| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
              (mul_le_mul_of_nonneg_left (le_max_left _ _) Kg.coe_nonneg)
        _ = (Mf + (Kg : ℝ)) * max |y s| |deriv y s| := by ring
        _ ≤ K * max |y s| |deriv y s| :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
    ⟨min_le_right t t₀, le_max_right t t₀⟩ (Prod.ext ht₀.1 ht₀.2)
    t ⟨min_le_left t t₀, le_max_left t t₀⟩
  exact ⟨congrArg Prod.fst h_eq, congrArg Prod.snd h_eq⟩

private lemma strict_gronwall_pos_of_sub_deriv_gt {p q p' q' : ℝ → ℝ} {a b L : ℝ}
    (hab : a < b) (_hL : 0 ≤ L) (hp_c : ContinuousOn p (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hpa : p a = 0) (hqa : q a = 0)
    (hp' : ∀ z ∈ Ioo a b, HasDerivAt p (p' z) z) (hq' : ∀ z ∈ Ioo a b, HasDerivAt q (q' z) z)
    (hgt : ∀ z ∈ Ioo a b, -(2 * L * |p z - q z|) < p' z - q' z) : q b < p b := by
  let d : ℝ → ℝ := fun z ↦ p z - q z; have hd_c : ContinuousOn d (Icc a b) := hp_c.sub hq_c
  have hda : d a = 0 := by simp [d, hpa, hqa]
  have hd_nn : ∀ z ∈ Icc a b, 0 ≤ d z := fun z hz ↦ by
    by_contra! hneg; have haz : a < z := hz.1.lt_of_ne (fun h ↦ by subst h; linarith)
    let S : Set ℝ := Icc a z ∩ d ⁻¹' {0}; let z₀ := sSup S
    have hz₀_mem : z₀ ∈ S := ((hd_c.mono (Icc_subset_Icc_right hz.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton).csSup_mem
      ⟨a, ⟨le_rfl, haz.le⟩, Set.mem_singleton_iff.mpr hda⟩ ⟨z, fun _ hw ↦ hw.1.2⟩
    have hz₀_d : d z₀ = 0 := Set.mem_singleton_iff.mp hz₀_mem.2
    have hz₀_lt : z₀ < z := hz₀_mem.1.2.lt_of_ne (fun h ↦ by linarith [hz₀_d, h ▸ hneg])
    have hE_nn : ∀ w ∈ Icc z₀ z, 0 ≤ -d w := fun w hw ↦ by
      by_contra! hpos; have hdp : 0 < d w := by linarith
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hw.2
        (hd_c.mono (Icc_subset_Icc (hz₀_mem.1.1.trans hw.1) hz.2)) ⟨hneg.le, hdp.le⟩
      have hr_le := le_csSup (s := S) ⟨z, fun _ hx ↦ hx.1.2⟩
        ⟨⟨hz₀_mem.1.1.trans (hw.1.trans hr_mem.1), hr_mem.2⟩, Set.mem_singleton_iff.mpr hr_eq⟩
      have hrz : r = z₀ := le_antisymm hr_le (hw.1.trans hr_mem.1)
      have : w = z₀ := le_antisymm (hrz ▸ hr_mem.1) hw.1
      rw [this, hz₀_d] at hdp; linarith
    have hE_eq0 := TauCeti.eq_zero_on_interval_of_deriv_le_mul (E := fun w ↦ -d w) (C := 2 * L)
      (hd_c.neg.mono (Icc_subset_Icc hz₀_mem.1.1 hz.2))
      (fun w hw ↦ ((hp' w ⟨hz₀_mem.1.1.trans_lt hw.1, hw.2.trans_le hz.2⟩).sub
        (hq' w ⟨hz₀_mem.1.1.trans_lt hw.1, hw.2.trans_le hz.2⟩)).neg.differentiableAt)
      (by simp [hz₀_d]) hE_nn fun w hw ↦ by
        have hw' : w ∈ Ioo a b := ⟨hz₀_mem.1.1.trans_lt hw.1, hw.2.trans_le hz.2⟩
        have hdw : HasDerivAt (fun x ↦ -d x) (-(p' w - q' w)) w :=
          ((hp' w hw').sub (hq' w hw')).neg
        rw [hdw.deriv]
        have h1 := hgt w hw'
        have h2 : |d w| = -d w := abs_of_nonpos (by linarith [hE_nn w (Ioo_subset_Icc_self hw)])
        rw [show |p w - q w| = |d w| from rfl, h2] at h1; linarith
    have := hE_eq0 ⟨hz₀_lt.le, le_rfl⟩; linarith
  let g_exp : ℝ → ℝ := fun z ↦ Real.exp (2 * L * z) * d z
  have hg_mono : StrictMonoOn g_exp (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hd_c)
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      have hde : HasDerivAt (fun x ↦ Real.exp (2 * L * x)) (2 * L * Real.exp (2 * L * z)) z := by
        simpa using ((hasDerivAt_id' z).const_mul (2 * L)).exp.congr_deriv (by ring)
      exact (hde.fun_mul ((hp' z hz).sub (hq' z hz))).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      have h1 := hgt z hz; rw [abs_of_nonneg (hd_nn z (Ioo_subset_Icc_self hz))] at h1
      have h2 : 0 < 2 * L * d z + (p' z - q' z) := by linarith
      rw [show 2 * L * Real.exp (2 * L * z) * (p - q) z +
        Real.exp (2 * L * z) * (p' z - q' z) =
        Real.exp (2 * L * z) * (2 * L * d z + (p' z - q' z)) by dsimp [d]; ring]
      positivity)
  have hlt := hg_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  dsimp only [g_exp] at hlt; rw [hda, mul_zero] at hlt
  linarith [pos_of_mul_pos_right hlt (Real.exp_pos _).le]

private lemma abs_F_comp_cherkas_sub_le {f F φ : ℝ → ℝ} {u₀ r₁ Lf M_φ : ℝ}
    (hu₀ : 0 < u₀) (hLf : 0 ≤ Lf) (hM_φ : 0 ≤ M_φ) (hφ0 : φ 0 = 0)
    (hφ : ∀ w ∈ Icc (-u₀) u₀, φ w ∈ Ioo (-r₁) r₁ ∧ HasDerivAt φ (deriv φ w) w ∧ |deriv φ w| ≤ M_φ)
    (hF : ∀ y ∈ Icc (-r₁) r₁, HasDerivAt F (f y) y) (hf_bd : ∀ y ∈ Icc (-r₁) r₁, |f y| ≤ Lf * |y|)
    {a b : ℝ} (ha : a ∈ Icc 0 u₀) (hb : b ∈ Icc 0 u₀) :
    |F (φ a) - F (φ b)| ≤ (Lf * M_φ ^ 2) * |a ^ 2 - b ^ 2| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (a ^ 2)]; exact this hb ha (le_of_not_ge hab)
  have hφ_bd : ∀ w ∈ Icc 0 u₀, |φ w| ≤ M_φ * w := fun w hw ↦ by
    have hml : LipschitzOnWith (Real.toNNReal M_φ) φ (Icc 0 u₀) :=
      (convex_Icc 0 u₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x hx ↦ (hφ x ⟨by linarith [hx.1], hx.2⟩).2.1.hasDerivWithinAt) fun x hx ↦ by
          change ‖deriv φ x‖ ≤ (Real.toNNReal M_φ : ℝ); rw [Real.coe_toNNReal _ hM_φ]
          exact (hφ x ⟨by linarith [hx.1], hx.2⟩).2.2
    simpa [Real.dist_eq, hφ0, Real.coe_toNNReal _ hM_φ, abs_of_nonneg hw.1] using
      hml.dist_le_mul w hw 0 ⟨le_rfl, hu₀.le⟩
  let K : ℝ≥0 := Real.toNNReal (Lf * M_φ ^ 2 * (a + b))
  have hK_val : (K : ℝ) = Lf * M_φ ^ 2 * (a + b) :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hLf (sq_nonneg M_φ)) (add_nonneg ha.1 hb.1))
  have hlip : LipschitzOnWith K (fun w ↦ F (φ w)) (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun w ↦ f (φ w) * deriv φ w)
      (fun w hw ↦ ((hF _ (Ioo_subset_Icc_self (hφ w ⟨by linarith [ha.1, hw.1],
        hw.2.trans hb.2⟩).1)).comp w (hφ w ⟨by linarith [ha.1, hw.1],
        hw.2.trans hb.2⟩).2.1).hasDerivWithinAt)
      (fun w hw ↦ by
        have hw_u : w ∈ Icc (-u₀) u₀ := ⟨by linarith [ha.1, hw.1], hw.2.trans hb.2⟩
        change |f (φ w) * deriv φ w| ≤ (K : ℝ); rw [abs_mul, hK_val]
        calc |f (φ w)| * |deriv φ w| ≤ (Lf * |φ w|) * M_φ :=
              mul_le_mul (hf_bd _ (Ioo_subset_Icc_self (hφ w hw_u).1)) (hφ w hw_u).2.2
                (abs_nonneg _) (mul_nonneg hLf (abs_nonneg _))
          _ ≤ (Lf * (M_φ * w)) * M_φ := by
              gcongr; exact hφ_bd w ⟨ha.1.trans hw.1, hw.2.trans hb.2⟩
          _ = Lf * M_φ ^ 2 * w := by ring
          _ ≤ Lf * M_φ ^ 2 * (a + b) := by gcongr; linarith [ha.1, hw.2])
  have hdist := hlip.dist_le_mul a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, hK_val] at hdist
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul,
    abs_of_nonneg (add_nonneg ha.1 hb.1)]; linarith

private lemma cherkas_branch_sq_ode {g y y' Z u φ F : ℝ → ℝ} {a b σ r₁ u₀ : ℝ}
    (hab : a < b) (hσ : σ = 1 ∨ σ = -1)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t) (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (-g (y t)) t)
    (hZ_eq : ∀ t ∈ Icc a b, Z t = y' t + F (y t)) (hy_mem : ∀ t ∈ Icc a b, y t ∈ Icc (-r₁) r₁)
    (hu_props : ∀ x ∈ Icc (-r₁) r₁, u x * deriv u x = g x ∧ HasDerivAt u (deriv u x) x ∧
      0 < deriv u x ∧ φ (u x) = x)
    (hua : u (y a) = 0) (hub : u (y b) = 0) (hu_sign : ∀ t ∈ Ioo a b, 0 < σ * u (y t))
    (hu_bnd : ∀ t ∈ Icc a b, |u (y t)| < u₀) :
    let z_lo := min (Z a) (Z b); let z_hi := max (Z a) (Z b)
    ∃ W : ℝ → ℝ, z_lo < z_hi ∧ ContinuousOn (fun z ↦ W z ^ 2) (Icc z_lo z_hi) ∧
      W z_lo ^ 2 = 0 ∧ W z_hi ^ 2 = 0 ∧ (∀ z ∈ Ioo z_lo z_hi, W z ∈ Ioo 0 u₀ ∧
        HasDerivAt (fun x ↦ W x ^ 2) (2 * (F (φ (σ * W z)) - z)) z) := by
  intro z_lo z_hi
  have hZ_c : ContinuousOn Z (Icc a b) := fun t ht ↦ (hZ t ht).continuousAt.continuousWithinAt
  have hσZ_anti : StrictAntiOn (fun t ↦ σ * Z t) (Icc a b) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) (continuousOn_const.mul hZ_c)
      (fun t ht ↦ ((hZ t (interior_subset ht)).const_mul σ).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨hode, -, hdu, -⟩ := hu_props _ (hy_mem t (Ioo_subset_Icc_self ht))
        rw [← hode, show σ * -(u (y t) * deriv u (y t)) = -(σ * u (y t)) * deriv u (y t) by ring]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hu_sign t ht)) hdu
  have hz_lt : z_lo < z_hi := by
    have h := hσZ_anti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab; rcases hσ with rfl | rfl
    · simp only [one_mul] at h; dsimp only [z_lo, z_hi]
      rw [min_eq_right h.le, max_eq_left h.le]; exact h
    · simp only [neg_one_mul, neg_lt_neg_iff] at h; dsimp only [z_lo, z_hi]
      rw [min_eq_left h.le, max_eq_right h.le]; exact h
  have hZ_inj : InjOn Z (Icc a b) := fun _ ht₁ _ ht₂ heq ↦ hσZ_anti.injOn ht₁ ht₂ (by simp [heq])
  have hZ_maps : ∀ t ∈ Icc a b, Z t ∈ Icc z_lo z_hi := fun t ht ↦ by
    have h1 := hσZ_anti.antitoneOn ⟨le_rfl, hab.le⟩ ht ht.1
    have h2 := hσZ_anti.antitoneOn ht ⟨hab.le, le_rfl⟩ ht.2; rcases hσ with rfl | rfl
    · simp only [one_mul] at h1 h2; exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩
    · simp only [neg_one_mul, neg_le_neg_iff] at h1 h2
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  have hZ_surj : ∀ z ∈ Icc z_lo z_hi, ∃ t ∈ Icc a b, Z t = z := fun z hz ↦ by
    rcases le_total (Z a) (Z b) with hle | hle
    · have : z ∈ Icc (Z a) (Z b) := by
        dsimp only [z_lo, z_hi] at hz; rwa [min_eq_left hle, max_eq_right hle] at hz
      exact intermediate_value_Icc hab.le hZ_c this
    · have : z ∈ Icc (Z b) (Z a) := by
        dsimp only [z_lo, z_hi] at hz; rwa [min_eq_right hle, max_eq_left hle] at hz
      exact intermediate_value_Icc' hab.le hZ_c this
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let he := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun t : Icc a b ↦ ⟨Z t.val, hZ_maps t.val t.property⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hZ_inj (Subtype.coe_prop _) (Subtype.coe_prop _)
       (congrArg Subtype.val h)),
     fun z ↦ let ⟨t, ht, htz⟩ := hZ_surj z.val z.property; ⟨⟨t, ht⟩, Subtype.ext htz⟩⟩)
    ((continuousOn_iff_continuous_domRestrict.mp hZ_c).subtype_mk _)
  let t_inv : ℝ → ℝ := fun z ↦ if hz : z ∈ Icc z_lo z_hi then (he.symm ⟨z, hz⟩ : ℝ) else a
  have ht_inv_c : ContinuousOn t_inv (Icc z_lo z_hi) := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtypeVal.comp he.symm.continuous).congr fun ⟨z, hz⟩ ↦ by
      change (he.symm ⟨z, hz⟩ : ℝ) = t_inv z; dsimp [t_inv]; simp [hz])
  have ht_inv_mem : ∀ z ∈ Icc z_lo z_hi, t_inv z ∈ Icc a b := fun z hz ↦ by
    dsimp [t_inv]; simp [hz]
  have hZ_t_inv : ∀ z ∈ Icc z_lo z_hi, Z (t_inv z) = z := fun z hz ↦ by
    dsimp [t_inv]; simp only [hz, ↓reduceDIte]
    exact congrArg Subtype.val (he.apply_symm_apply ⟨z, hz⟩)
  have ht_inv_Ioo : ∀ z ∈ Ioo z_lo z_hi, t_inv z ∈ Ioo a b := fun z hz ↦ by
    have hm := ht_inv_mem z (Ioo_subset_Icc_self hz)
    refine ⟨hm.1.lt_of_ne (fun h ↦ ?_), hm.2.lt_of_ne (fun h ↦ ?_)⟩
    · have := hZ_t_inv z (Ioo_subset_Icc_self hz); rw [← h] at this; dsimp only [z_lo, z_hi] at hz
      rcases le_total (Z a) (Z b) with hle | hle <;>
        [exact hz.1.ne' (by rw [min_eq_left hle]; exact this.symm);
         exact hz.2.ne (by rw [max_eq_left hle]; exact this.symm)]
    · have := hZ_t_inv z (Ioo_subset_Icc_self hz); rw [h] at this; dsimp only [z_lo, z_hi] at hz
      rcases le_total (Z a) (Z b) with hle | hle <;>
        [exact hz.2.ne (by rw [max_eq_right hle]; exact this.symm);
         exact hz.1.ne' (by rw [min_eq_right hle]; exact this.symm)]
  let W : ℝ → ℝ := fun z ↦ σ * u (y (t_inv z))
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hW_sq : ∀ z, W z ^ 2 = u (y (t_inv z)) ^ 2 := fun z ↦ by
    dsimp [W]; rw [mul_pow, hσ_sq, one_mul]
  have hu_c : ContinuousOn u (Icc (-r₁) r₁) := fun x hx ↦
    (hu_props x hx).2.1.continuousAt.continuousWithinAt
  have hy_c : ContinuousOn y (Icc a b) := fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt
  have hW_c : ContinuousOn (fun z ↦ W z ^ 2) (Icc z_lo z_hi) :=
    ((hu_c.comp (hy_c.comp ht_inv_c ht_inv_mem) fun z hz ↦ hy_mem _ (ht_inv_mem z hz)).pow 2).congr
      fun z _ ↦ hW_sq z
  have ht_inv_end : ∀ z ∈ ({z_lo, z_hi} : Set ℝ), u (y (t_inv z)) = 0 := fun z hz ↦ by
    have hz_cc : z ∈ Icc z_lo z_hi := by
      rcases hz with rfl | rfl <;> [exact ⟨le_rfl, hz_lt.le⟩; exact ⟨hz_lt.le, le_rfl⟩]
    have hmem := ht_inv_mem z hz_cc; have hZt := hZ_t_inv z hz_cc
    rcases hz with rfl | rfl <;>
      [rcases le_total (Z a) (Z b) with hle | hle; rcases le_total (Z a) (Z b) with hle | hle]
    · rw [hZ_inj hmem ⟨le_rfl, hab.le⟩ (by simpa [z_lo, min_eq_left hle] using hZt), hua]
    · rw [hZ_inj hmem ⟨hab.le, le_rfl⟩ (by simpa [z_lo, min_eq_right hle] using hZt), hub]
    · rw [hZ_inj hmem ⟨hab.le, le_rfl⟩ (by simpa [z_hi, max_eq_right hle] using hZt), hub]
    · rw [hZ_inj hmem ⟨le_rfl, hab.le⟩ (by simpa [z_hi, max_eq_left hle] using hZt), hua]
  refine ⟨W, hz_lt, hW_c, by rw [hW_sq, ht_inv_end z_lo (Or.inl rfl), sq, mul_zero],
    by rw [hW_sq, ht_inv_end z_hi (Or.inr rfl), sq, mul_zero], fun z hz ↦ ?_⟩
  have hz_cc := Ioo_subset_Icc_self hz; have htz_oo := ht_inv_Ioo z hz
  have htz_cc := Ioo_subset_Icc_self htz_oo; have hW_pos : 0 < W z := hu_sign (t_inv z) htz_oo
  have hW_lt : W z < u₀ := by
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [← abs_of_pos hW_pos]; simpa [W, abs_mul, hσ_abs] using hu_bnd (t_inv z) htz_cc
  obtain ⟨hode, hud, hdu_pos, hφu⟩ := hu_props _ (hy_mem _ htz_cc)
  have hg_ne : -g (y (t_inv z)) ≠ 0 := by
    rw [← hode]; intro h0; have : u (y (t_inv z)) * deriv u (y (t_inv z)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · dsimp only [W] at hW_pos; rw [h1, mul_zero] at hW_pos; exact lt_irrefl 0 hW_pos
    · exact hdu_pos.ne' h1
  have ht_inv_d := (hZ (t_inv z) htz_cc).of_local_left_inverse
    (ht_inv_c.continuousAt (Icc_mem_nhds hz.1 hz.2)) hg_ne
    (Filter.eventually_of_mem (Icc_mem_nhds hz.1 hz.2) hZ_t_inv)
  have hW_sq_d : HasDerivAt (fun x ↦ u (y (t_inv x)) ^ 2) (2 * (F (φ (σ * W z)) - z)) z := by
    refine (((hud.comp (t_inv z) (hy (t_inv z) htz_cc)).comp z ht_inv_d).pow 2).congr_deriv ?_
    have h_uy : σ * W z = u (y (t_inv z)) := by dsimp [W]; rw [← mul_assoc, ← sq, hσ_sq, one_mul]
    rw [h_uy, hφu, pow_one]
    have hy'_eq : y' (t_inv z) = z - F (y (t_inv z)) := by
      have := hZ_eq (t_inv z) htz_cc; rw [hZ_t_inv z hz_cc] at this; linarith
    calc 2 * u (y (t_inv z)) * (deriv u (y (t_inv z)) * y' (t_inv z) * (-g (y (t_inv z)))⁻¹)
        = (-2 * y' (t_inv z)) * ((-g (y (t_inv z))) * (-g (y (t_inv z)))⁻¹) := by rw [← hode]; ring
      _ = 2 * (F (y (t_inv z)) - z) := by rw [mul_inv_cancel₀ hg_ne, mul_one, hy'_eq]; ring
  exact ⟨⟨hW_pos, hW_lt⟩, hW_sq_d.congr_of_eventuallyEq (.of_forall fun x ↦ hW_sq x)⟩

private lemma cherkas_winding_step {g y y' Z u φ F : ℝ → ℝ}
    {T r₁ u₀ L_c : ℝ} {j : ℕ} {t_a t_b : ℝ} {θ : ℝ → ℝ} (hL_c : 0 ≤ L_c)
    (hta_mem : t_a ∈ Icc 0 T) (htb_mem : t_b ∈ Icc 0 T)
    (hta_θ : θ t_a = π / 2 - (j : ℝ) * (2 * π))
    (htb_θ : θ t_b = π / 2 - ((j + 1 : ℕ) : ℝ) * (2 * π))
    (hθ_c : ContinuousOn θ (Icc 0 T)) (hθ_anti : StrictAntiOn θ (Icc 0 T))
    (hθ_eq : ∀ t ∈ Icc 0 T, u (y t) = √(u (y t) ^ 2 + Z t ^ 2) * Real.cos (θ t) ∧
      Z t = √(u (y t) ^ 2 + Z t ^ 2) * Real.sin (θ t))
    (hy_d : ∀ t, HasDerivAt y (y' t) t) (hZ_d : ∀ t, HasDerivAt Z (-g (y t)) t)
    (hZ_eq : ∀ t, Z t = y' t + F (y t)) (hy_mem : ∀ t, y t ∈ Icc (-r₁) r₁)
    (hU_bnd : ∀ t, |u (y t)| < u₀) (hUZ_pos : ∀ t, 0 < u (y t) ^ 2 + Z t ^ 2)
    (hu_props : ∀ x ∈ Icc (-r₁) r₁, u x * deriv u x = g x ∧ HasDerivAt u (deriv u x) x ∧
      0 < deriv u x ∧ φ (u x) = x)
    (hφ_neg : ∀ w ∈ Icc (-u₀) u₀, φ (-w) = -φ w) (hφ_pos : ∀ w ∈ Ioo 0 u₀, φ w ∈ Ioo 0 r₁)
    (h_lip_Fφ : ∀ {a b : ℝ}, a ∈ Icc 0 u₀ → b ∈ Icc 0 u₀ →
      |F (φ a) - F (φ b)| ≤ L_c * |a ^ 2 - b ^ 2|) :
    let F_odd : ℝ → ℝ := fun x ↦ (F x - F (-x)) / 2
    ((∀ x ∈ Ioo 0 r₁, 0 < F_odd x) → Z t_b < Z t_a) ∧
      ((∀ x ∈ Ioo 0 r₁, F_odd x < 0) → Z t_a < Z t_b) := by
  intro F_odd
  have htab_lt : t_a < t_b := by
    by_contra! hle; have := hθ_anti.antitoneOn htb_mem hta_mem hle
    rw [hta_θ, htb_θ] at this; push_cast at this; linarith [Real.pi_pos]
  let θ_mid := π / 2 - (2 * (j : ℝ) + 1) * π
  have h_mid_mem : θ_mid ∈ Icc (θ t_b) (θ t_a) := by
    dsimp only [θ_mid]; rw [hta_θ, htb_θ]; push_cast; constructor <;> linarith [Real.pi_pos]
  obtain ⟨s_j, hsj_mem, hsj_θ⟩ := intermediate_value_Icc' htab_lt.le
    (hθ_c.mono (Icc_subset_Icc hta_mem.1 htb_mem.2)) h_mid_mem
  have hsj_oo : s_j ∈ Ioo t_a t_b := ⟨hsj_mem.1.lt_of_ne fun h ↦ by
      rw [← h, hta_θ] at hsj_θ; dsimp only [θ_mid] at hsj_θ; linarith [Real.pi_pos],
    hsj_mem.2.lt_of_ne fun h ↦ by
      rw [h, htb_θ] at hsj_θ; dsimp only [θ_mid] at hsj_θ
      push_cast at hsj_θ; linarith [Real.pi_pos]⟩
  have hsj_Icc : s_j ∈ Icc 0 T := ⟨hta_mem.1.trans hsj_mem.1, hsj_mem.2.trans htb_mem.2⟩
  have hu_ax : ∀ t ∈ Icc 0 T, (∃ n : ℤ, θ t = π / 2 - n * π) → u (y t) = 0 := fun t ht ⟨n, hn⟩ ↦ by
    rw [(hθ_eq t ht).1, hn, Real.cos_pi_div_two_sub, Real.sin_int_mul_pi, mul_zero]
  have hua := hu_ax t_a hta_mem ⟨2 * j, by rw [hta_θ]; push_cast; ring⟩
  have hus := hu_ax s_j hsj_Icc ⟨2 * j + 1, by rw [hsj_θ]; dsimp only [θ_mid]; push_cast; ring⟩
  have hub := hu_ax t_b htb_mem ⟨2 * (j + 1), by rw [htb_θ]; push_cast; ring⟩
  have hZ_a_pos : 0 < Z t_a := by
    rw [(hθ_eq t_a hta_mem).2, hta_θ, show π / 2 - (j : ℝ) * (2 * π) =
      π / 2 + ((-j : ℤ) : ℝ) * (2 * π) by push_cast; ring, Real.sin_add_int_mul_two_pi,
      Real.sin_pi_div_two, mul_one]; exact Real.sqrt_pos.mpr (hUZ_pos t_a)
  have hZ_b_pos : 0 < Z t_b := by
    rw [(hθ_eq t_b htb_mem).2, htb_θ, show π / 2 - ((j + 1 : ℕ) : ℝ) * (2 * π) =
      π / 2 + ((-(j + 1 : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring, Real.sin_add_int_mul_two_pi,
      Real.sin_pi_div_two, mul_one]; exact Real.sqrt_pos.mpr (hUZ_pos t_b)
  have hZ_s_neg : Z s_j < 0 := by
    rw [(hθ_eq s_j hsj_Icc).2, hsj_θ]; dsimp only [θ_mid]
    rw [show π / 2 - (2 * (j : ℝ) + 1) * π = -(π / 2) + ((-j : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (hUZ_pos s_j))
  have hU_R_pos : ∀ t ∈ Ioo t_a s_j, 0 < 1 * u (y t) := fun t ht ↦ by
    have ht_cc : t ∈ Icc 0 T := ⟨hta_mem.1.trans ht.1.le, ht.2.le.trans hsj_Icc.2⟩
    have h1 := hθ_anti hta_mem ht_cc ht.1; have h2 := hθ_anti ht_cc hsj_Icc ht.2
    rw [hta_θ] at h1; rw [hsj_θ] at h2; dsimp only [θ_mid] at h2
    have hcos_mem : θ t + ((j : ℤ) : ℝ) * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) := by
      rw [Int.cast_natCast]; exact ⟨by linarith [add_lt_add_right h2 ((j : ℝ) * (2 * π))],
        by linarith [add_lt_add_right h1 ((j : ℝ) * (2 * π))]⟩
    rw [one_mul, (hθ_eq t ht_cc).1]; exact mul_pos (Real.sqrt_pos.mpr (hUZ_pos t))
      (by rw [← Real.cos_add_int_mul_two_pi (θ t) j]; exact Real.cos_pos_of_mem_Ioo hcos_mem)
  have hU_L_neg : ∀ t ∈ Ioo s_j t_b, 0 < (-1) * u (y t) := fun t ht ↦ by
    have ht_cc : t ∈ Icc 0 T := ⟨hsj_Icc.1.trans ht.1.le, ht.2.le.trans htb_mem.2⟩
    have h1 := hθ_anti hsj_Icc ht_cc ht.1; have h2 := hθ_anti ht_cc htb_mem ht.2
    rw [hsj_θ] at h1; dsimp only [θ_mid] at h1; rw [htb_θ] at h2; push_cast at h1 h2
    have hpos : 0 < Real.cos (θ t + (j : ℝ) * (2 * π) + π) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [add_lt_add_right h2 ((j : ℝ) * (2 * π) + π)],
       by linarith [add_lt_add_right h1 ((j : ℝ) * (2 * π) + π)]⟩
    rw [Real.cos_add_pi, show Real.cos (θ t + (j : ℝ) * (2 * π)) = Real.cos (θ t) by simp] at hpos
    rw [(hθ_eq t ht_cc).1]; exact mul_pos_of_neg_of_neg neg_one_lt_zero
      (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (hUZ_pos t)) (neg_pos.mp hpos))
  obtain ⟨W_R, _, hWR_c, hWR_lo, hWR_hi, hWR_d⟩ := cherkas_branch_sq_ode (g := g) (y := y)
    (y' := y') (Z := Z) (u := u) (φ := φ) (F := F) hsj_oo.1 (Or.inl rfl)
    (fun t _ ↦ hy_d t) (fun t _ ↦ hZ_d t) (fun t _ ↦ hZ_eq t) (fun t _ ↦ hy_mem t)
    hu_props hua hus hU_R_pos (fun t _ ↦ hU_bnd t)
  obtain ⟨W_L, _, hWL_c, hWL_lo, hWL_hi, hWL_d⟩ := cherkas_branch_sq_ode (g := g) (y := y)
    (y' := y') (Z := Z) (u := u) (φ := φ) (F := F) hsj_oo.2 (Or.inr rfl)
    (fun t _ ↦ hy_d t) (fun t _ ↦ hZ_d t) (fun t _ ↦ hZ_eq t) (fun t _ ↦ hy_mem t)
    hu_props hus hub hU_L_neg (fun t _ ↦ hU_bnd t)
  have hZa_ge : Z s_j ≤ Z t_a := hZ_s_neg.le.trans hZ_a_pos.le
  have hZb_ge : Z s_j ≤ Z t_b := hZ_s_neg.le.trans hZ_b_pos.le
  simp only [min_eq_right hZa_ge, max_eq_left hZa_ge] at hWR_c hWR_lo hWR_hi hWR_d
  simp only [min_eq_left hZb_ge, max_eq_right hZb_ge] at hWL_c hWL_lo hWL_hi hWL_d
  let m := min (Z t_a) (Z t_b)
  have hm_lt : Z s_j < m := lt_min (hZ_s_neg.trans hZ_a_pos) (hZ_s_neg.trans hZ_b_pos)
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hgr := strict_gronwall_pos_of_sub_deriv_gt hm_lt hL_c
      (hWR_c.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (hWL_c.mono (Icc_subset_Icc_right (min_le_right _ _))) hWR_lo hWL_lo
      (fun z hz ↦ by simpa using (hWR_d z ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).2)
      (fun z hz ↦ (hWL_d z ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩).2) fun z hz ↦ by
        have hWRm := (hWR_d z ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).1
        have hWLm := (hWL_d z ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩).1
        have hφn := hφ_neg (W_L z) ⟨by linarith [hWLm.1, hWLm.2], hWLm.2.le⟩
        have hFodd_pos := hpos _ (hφ_pos _ hWLm)
        have h_lip := h_lip_Fφ (Ioo_subset_Icc_self hWRm) (Ioo_subset_Icc_self hWLm)
        rw [show 2 * (F (φ (W_R z)) - z) - 2 * (F (φ (-1 * W_L z)) - z) =
          2 * (F (φ (W_R z)) - F (φ (W_L z))) + 4 * F_odd (φ (W_L z)) by
          simp only [neg_one_mul, hφn]; dsimp [F_odd]; ring]; linarith [(abs_le.mp h_lip).1]
    by_contra! hle; rw [show m = Z t_a from min_eq_left hle, hWR_hi] at hgr
    linarith [sq_nonneg (W_L (Z t_a))]
  · have hgr := strict_gronwall_pos_of_sub_deriv_gt hm_lt hL_c
      (hWL_c.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (hWR_c.mono (Icc_subset_Icc_right (min_le_left _ _))) hWL_lo hWR_lo
      (fun z hz ↦ (hWL_d z ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩).2)
      (fun z hz ↦ by simpa using (hWR_d z ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).2) fun z hz ↦ by
        have hWRm := (hWR_d z ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).1
        have hWLm := (hWL_d z ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩).1
        have hφn := hφ_neg (W_L z) ⟨by linarith [hWLm.1, hWLm.2], hWLm.2.le⟩
        have hFodd_neg := hneg _ (hφ_pos _ hWLm)
        have h_lip := h_lip_Fφ (Ioo_subset_Icc_self hWLm) (Ioo_subset_Icc_self hWRm)
        rw [show 2 * (F (φ (-1 * W_L z)) - z) - 2 * (F (φ (W_R z)) - z) =
          2 * (F (φ (W_L z)) - F (φ (W_R z))) - 4 * F_odd (φ (W_L z)) by
          simp only [neg_one_mul, hφn]; dsimp [F_odd]; ring]; linarith [(abs_le.mp h_lip).1]
    by_contra! hle; rw [show m = Z t_b from min_eq_right hle, hWL_hi] at hgr
    linarith [sq_nonneg (W_R (Z t_b))]

private lemma eventually_odd_of_isPhaseCenter {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0) (hc : IsPhaseCenter f g) :
    ∀ᶠ y in 𝓝 0, f (-y) = -f y := by
  by_contra hnot; let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s
  let F_odd : ℝ → ℝ := fun y ↦ (F y - F (-y)) / 2
  have hF_an : AnalyticAt ℝ F 0 := analyticAt_intervalIntegral_zero hf
  have hFodd_an : AnalyticAt ℝ F_odd 0 :=
    (hF_an.sub (hF_an.comp_of_eq analyticAt_id.neg (by simp))).div analyticAt_const two_ne_zero
  have hFodd_nz : ¬ (F_odd =ᶠ[𝓝 0] 0) := fun h0 ↦ hnot <| by
    have hF_ev : (fun x ↦ ∫ s in (0 : ℝ)..x, f s) =ᶠ[𝓝 (0 : ℝ)]
        (fun x ↦ ∫ s in (0 : ℝ)..(-x), f s) :=
      h0.mono fun y hy ↦ by dsimp [F, F_odd] at hy ⊢; linarith
    have hFd := hasDerivAt_intervalIntegral_zero
      (hf.eventually_analyticAt.mono fun _ hy ↦ hy.continuousAt)
    have hFnd : ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (fun x ↦ F (-x)) (-f (-y)) y := by
      filter_upwards [(continuousAt_neg (x := (0 : ℝ))).tendsto.eventually
        (by simpa using hFd : ∀ᶠ y in 𝓝 (-(0 : ℝ)), HasDerivAt F (f y) y)] with y hy
      exact (hy.comp y (hasDerivAt_neg y)).congr_deriv (by ring)
    filter_upwards [hFd, hFnd, hF_ev.eventuallyEq_nhds] with y hy1 hy2 hy3
    linarith [(hy1.congr_of_eventuallyEq hy3.symm).unique hy2]
  obtain ⟨a_s, b_s, h0_ab, hsign_eq⟩ := hFodd_an.exists_Ioo_sign_eq
  obtain ⟨r_s, hr_s, hball_s⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.inter_mem
    (Ioo_mem_nhds h0_ab.1 h0_ab.2) (eventually_nhdsWithin_iff.mp
      (hFodd_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left hFodd_nz)))
  obtain ⟨φ, r₁, u₀, M_φ, c₁, c₂, K_F, Kf, Kg, Lf, hr₁_pos, hr₁_le, hu₀_pos, hM_φ_nn, hc₁_pos,
    hc₁₂, hK_F_nn, _, hφ0, hdu_c, hKf, hKg, hLf, hF_d, hu_p, hu_bd, h_φ_inv⟩ :=
    exists_cherkas_box hf hg hg_odd hf0 hg0 hg'0 (half_pos hr_s)
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁₂
  have hFodd_sign : (∀ y ∈ Ioo 0 r₁, 0 < F_odd y) ∨ (∀ y ∈ Ioo 0 r₁, F_odd y < 0) := by
    have hr1_half : r₁ / 2 ∈ ball (0 : ℝ) r_s := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hr₁_pos).le]
      exact (half_lt_self hr₁_pos).trans_le (hr₁_le.trans (half_lt_self hr_s).le)
    have h_sign_aux : ∀ y ∈ Ioo 0 r₁,
        SignType.sign (F_odd y) = SignType.sign (F_odd (r₁ / 2)) := fun y hy ↦ by
      have hy_ball : y ∈ ball (0 : ℝ) r_s := by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hy.1.le]
        exact hy.2.trans_le (hr₁_le.trans (half_lt_self hr_s).le)
      exact hsign_eq y (hball_s y hy_ball).1 (r₁ / 2) (hball_s _ hr1_half).1
        (by rw [sub_zero, sub_zero, sign_pos hy.1, sign_pos (half_pos hr₁_pos)])
    rcases ((hball_s (r₁ / 2) hr1_half).2 (half_pos hr₁_pos).ne').lt_or_gt with hlt | hgt
    · exact Or.inr fun y hy ↦ sign_eq_neg_one_iff.mp ((h_sign_aux y hy).trans (sign_neg hlt))
    · exact Or.inl fun y hy ↦ sign_eq_one_iff.mp ((h_sign_aux y hy).trans (sign_pos hgt))
  let ε := min 1 (min (r₁ / 2) (min (u₀ / (2 * c₂ + 2))
    (1 / (4 * (K_F + 1) * (K_F * c₂ ^ 2 + 2)))))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hc_orb⟩ := hc ε hε_pos
  let v₀ := min (δ / 2) (ε / 2)
  have hv₀_pos : 0 < v₀ := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  obtain ⟨y, T, hT_pos, hsol, hy0, hdy0, hper, -, hbnd⟩ := hc_orb 0 v₀ (by simp [hv₀_pos.ne']) <| by
    rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg hv₀_pos.le, max_eq_right hv₀_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let y' := deriv y; let Z : ℝ → ℝ := fun t ↦ y' t + F (y t); let u := cherkasCoord g
  let U : ℝ → ℝ := fun t ↦ u (y t)
  have hy_ε : ∀ t, |y t| < ε := fun t ↦ (le_max_left |y t| |y' t|).trans_lt (hbnd t)
  have hy'_ε : ∀ t, |y' t| < ε := fun t ↦ (le_max_right |y t| |y' t|).trans_lt (hbnd t)
  have hε_r₁ : ε ≤ r₁ / 2 := (min_le_right 1 _).trans (min_le_left _ _)
  have hy_mem : ∀ t, y t ∈ Icc (-r₁) r₁ := fun t ↦ abs_lt.mp
    (lt_trans (lt_of_lt_of_le (hy_ε t) hε_r₁) (half_lt_self hr₁_pos)) |>.imp le_of_lt le_of_lt
  have hU_bnd : ∀ t, |U t| < u₀ := fun t ↦ calc |U t| ≤ c₂ * |y t| := (hu_bd (y t) (hy_mem t)).2.1
    _ ≤ c₂ * ε := mul_le_mul_of_nonneg_left (hy_ε t).le hc₂_pos.le
    _ ≤ c₂ * (u₀ / (2 * c₂ + 2)) := mul_le_mul_of_nonneg_left
        ((min_le_right 1 _).trans ((min_le_right _ _).trans (min_le_left _ _))) hc₂_pos.le
    _ < u₀ := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [hu₀_pos, hc₂_pos]
  have hY_d : ∀ t, HasDerivAt y (Z t - F (y t)) t := fun t ↦
    (hsol.hasDerivAt_deriv t).congr_deriv (by dsimp [Z]; ring)
  have hZ_d : ∀ t, HasDerivAt Z (-g (y t)) t := fun t ↦ by
    have hFy := (hF_d (y t) (hy_mem t)).comp t (hsol.hasDerivAt_deriv t)
    dsimp only [Z, y']; convert (hsol.hasDerivAt_second t).add hFy using 1
    · rfl
    · ring
  have hUZ_pos : ∀ t, 0 < U t ^ 2 + Z t ^ 2 := fun t ↦ by
    by_contra! hle
    have hu0 : u (y t) = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (U t), sq_nonneg (Z t)])
    have hz0 : Z t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (U t), sq_nonneg (Z t)])
    have hy_t0 : y t = 0 := by
      have h1 := (hu_bd (y t) (hy_mem t)).1; change c₁ * |y t| ≤ |u (y t)| at h1
      rw [hu0, abs_zero] at h1; exact abs_eq_zero.mp (by nlinarith [abs_nonneg (y t)])
    have h0 := eq_zero_of_isLienardSol_of_zero hsol hr₁_pos.le hLf hKg hg0
      (fun s ↦ ⟨abs_le.mpr (hy_mem s), (hy'_ε s).le.trans (hε_r₁.trans (half_lt_self hr₁_pos).le)⟩)
      ⟨hy_t0, by simpa [Z, y', F, hy_t0] using hz0⟩ 0
    linarith [h0.2, hdy0]
  have hKZ : ∀ t, K_F * |Z t| ≤ 1 / 2 := fun t ↦ by
    have h_sq1 : u (y t) ^ 2 ≤ (c₂ * |y t|) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (u (y t))) (hu_bd (y t) (hy_mem t)).2.1 2
      rwa [sq_abs] at h
    have hF1 : |F (y t)| ≤ K_F * c₂ ^ 2 * ε := calc |F (y t)| ≤ K_F * u (y t) ^ 2 :=
        (hu_bd (y t) (hy_mem t)).2.2
      _ ≤ K_F * (c₂ * |y t|) ^ 2 := mul_le_mul_of_nonneg_left h_sq1 hK_F_nn
      _ = K_F * c₂ ^ 2 * |y t| ^ 2 := by ring
      _ ≤ K_F * c₂ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hy_ε t).le 2) (by positivity)
      _ ≤ K_F * c₂ ^ 2 * ε := mul_le_mul_of_nonneg_left
          (by nlinarith [hε_pos, (min_le_left _ _ : ε ≤ 1)]) (by positivity)
    have hZ1 : |Z t| ≤ (K_F * c₂ ^ 2 + 2) * ε := calc |Z t| ≤ |y' t| + |F (y t)| := abs_add_le _ _
      _ ≤ ε + K_F * c₂ ^ 2 * ε := by linarith [(hy'_ε t).le]
      _ ≤ (K_F * c₂ ^ 2 + 2) * ε := by linarith [hε_pos]
    have hε_4 : ε ≤ 1 / (4 * (K_F + 1) * (K_F * c₂ ^ 2 + 2)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at hε_4
    have hK_le : K_F * ((K_F * c₂ ^ 2 + 2) * ε) ≤ 1 / 4 := by
      nlinarith [hε_4, hε_pos, sq_nonneg c₂, hK_F_nn]
    calc K_F * |Z t| ≤ K_F * ((K_F * c₂ ^ 2 + 2) * ε) := mul_le_mul_of_nonneg_left hZ1 hK_F_nn
      _ ≤ 1 / 2 := by linarith
  have hU0 : U 0 = 0 := by change cherkasCoord g (y 0) = 0; rw [hy0, cherkasCoord_zero]
  have hZ0 : Z 0 = v₀ := by simp [Z, y', hy0, hdy0, F]
  obtain ⟨θ, hθ0, hθ_c, hθ_anti, -, hθ_eq⟩ := polar_cherkas_omega_le (a := 0) (b := T) (t₀ := 0)
    (θ₀ := π / 2) le_rfl hT_pos.le hc₁_pos hK_F_nn hKg hdu_c hKf.continuousOn
    (fun x hx ↦ ⟨(hu_p x hx).2.2.1, (hu_p x hx).2.2.2.1, (hu_p x hx).2.2.2.2.1⟩)
    (fun x hx ↦ (hu_bd x hx).2.2) (fun t _ ↦ hy_mem t) (fun t _ ↦ hY_d t) (fun t _ ↦ hZ_d t)
    (fun t _ ↦ hUZ_pos t) (fun t _ ↦ hKZ t)
    (by change U 0 = _; rw [hU0, Real.cos_pi_div_two, mul_zero])
    (by change Z 0 = √(U 0 ^ 2 + Z 0 ^ 2) * Real.sin (π / 2)
        rw [hZ0, hU0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hv₀_pos.le,
          Real.sin_pi_div_two, mul_one])
  have hZT_eq : Z T = Z 0 := by
    have hyT : y T = y 0 := by simpa using hper 0
    have hdyT : y' T = y' 0 := by
      have hc1 : HasDerivAt (fun s ↦ y (s + T)) (y' T) 0 := by
        simpa [Function.comp_def] using
          (hsol.hasDerivAt_deriv (0 + T)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const T)
      exact ((hc1.congr_of_eventuallyEq (Eventually.of_forall
        fun x ↦ (hper x).symm)).deriv).symm.trans (hsol.hasDerivAt_deriv 0).deriv
    simp [Z, hyT, hdyT]
  have hUT_eq : U T = 0 := by
    change cherkasCoord g (y T) = 0
    rw [(by simpa using hper 0 : y T = y 0), hy0, cherkasCoord_zero]
  have hsinT : Real.sin (θ T) = 1 := by
    have hZ_eq := (hθ_eq T ⟨hT_pos.le, le_rfl⟩).2
    change Z T = √(U T ^ 2 + Z T ^ 2) * Real.sin (θ T) at hZ_eq
    rw [hUT_eq, hZT_eq, hZ0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hv₀_pos.le] at hZ_eq
    exact mul_left_cancel₀ hv₀_pos.ne' (by linarith)
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (π / 2 - θ T)).mp (by rw [Real.cos_pi_div_two_sub, hsinT])
  have hm_pos : 0 < m := by
    have hθT_lt : θ T < π / 2 := hθ0 ▸ hθ_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos
    exact_mod_cast pos_of_mul_pos_left (by linarith : 0 < (m : ℝ) * (2 * π)) Real.two_pi_pos.le
  let k := m.toNat; have hk_pos : 0 < k := Int.lt_toNat.mpr hm_pos
  have hθT_eq : θ T = π / 2 - (k : ℝ) * (2 * π) := by
    rw [(by exact_mod_cast Int.toNat_of_nonneg hm_pos.le : (k : ℝ) = m)]; linarith
  have h_seq : ∀ j ≤ k, ∃ t ∈ Icc 0 T, θ t = π / 2 - (j : ℝ) * (2 * π) := fun j hj ↦ by
    apply intermediate_value_Icc' hT_pos.le hθ_c; rw [hθ0, hθT_eq]
    refine ⟨?_, by simp only [tsub_le_iff_right, le_add_iff_nonneg_right]; positivity⟩
    have : (j : ℝ) ≤ k := by exact_mod_cast hj
    nlinarith [Real.two_pi_pos]
  choose t_seq ht_seq using fun j : {j : ℕ // j ≤ k} ↦ h_seq j.val j.property
  let t₀_fn : ℕ → ℝ := fun j ↦ if hj : j ≤ k then t_seq ⟨j, hj⟩ else T
  have ht_0 : t₀_fn 0 = 0 := by
    have h0 := (ht_seq ⟨0, Nat.zero_le k⟩).2
    simp only [Nat.cast_zero, zero_mul, sub_zero, ← hθ0] at h0
    have := hθ_anti.injOn (ht_seq ⟨0, Nat.zero_le k⟩).1 ⟨le_rfl, hT_pos.le⟩ h0
    dsimp only [t₀_fn]; simp [this]
  have ht_k : t₀_fn k = T := by
    have hk := (ht_seq ⟨k, le_rfl⟩).2; rw [← hθT_eq] at hk
    have := hθ_anti.injOn (ht_seq ⟨k, le_rfl⟩).1 ⟨hT_pos.le, le_rfl⟩ hk
    dsimp only [t₀_fn]; simp [this]
  let L_c : ℝ := (Lf : ℝ) * M_φ ^ 2
  have h_lip_Fφ : ∀ {a b : ℝ}, a ∈ Icc 0 u₀ → b ∈ Icc 0 u₀ →
      |F (φ a) - F (φ b)| ≤ L_c * |a ^ 2 - b ^ 2| := fun ha hb ↦
    abs_F_comp_cherkas_sub_le hu₀_pos Lf.coe_nonneg hM_φ_nn hφ0
      (fun w hw ↦ let h := h_φ_inv w hw; ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩) hF_d
      (fun x hx ↦ by
        simpa [Real.dist_eq, hf0] using hLf.dist_le_mul x hx 0 ⟨by linarith, hr₁_pos.le⟩)
      ha hb
  have hφ_pos : ∀ w ∈ Ioo 0 u₀, φ w ∈ Ioo 0 r₁ := fun w hw ↦ by
    have hmem := Ioo_subset_Icc_self hw
    have hml : StrictMonoOn φ (Icc 0 u₀) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 u₀)
      (fun x hx ↦ (h_φ_inv x ⟨by linarith [hx.1], hx.2⟩).2.2.2.1.continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact
        (h_φ_inv x ⟨by linarith [hx.1], hx.2.le⟩).2.2.2.1.hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact
        (h_φ_inv x ⟨by linarith [hx.1], hx.2.le⟩).2.2.2.2.1)
    have hlt := hml ⟨le_rfl, hu₀_pos.le⟩ hmem hw.1; rw [hφ0] at hlt
    exact ⟨hlt, (h_φ_inv w ⟨by linarith [hmem.1], hmem.2⟩).1.2⟩
  have h_step : ∀ j (hj : j < k),
      let t_a := t₀_fn j; let t_b := t₀_fn (j + 1)
      ((∀ y ∈ Ioo 0 r₁, 0 < F_odd y) → Z t_b < Z t_a) ∧
      ((∀ y ∈ Ioo 0 r₁, F_odd y < 0) → Z t_a < Z t_b) := fun j hj ↦
    cherkas_winding_step (j := j) (t_a := t₀_fn j) (t_b := t₀_fn (j + 1)) (by positivity)
      (by dsimp only [t₀_fn]; simp [hj.le, (ht_seq _).1])
      (by dsimp only [t₀_fn]; simp [hj, (ht_seq _).1])
      (by dsimp only [t₀_fn]; simp [hj.le, (ht_seq _).2])
      (by dsimp only [t₀_fn]; simp [hj, (ht_seq _).2])
      hθ_c hθ_anti hθ_eq (fun t ↦ hsol.hasDerivAt_deriv t) hZ_d (fun _ ↦ rfl) hy_mem hU_bnd
      hUZ_pos (fun x hx ↦ ⟨(hu_p x hx).2.2.1, (hu_p x hx).2.2.2.1,
        hc₁_pos.trans_le (hu_p x hx).2.2.2.2.1, (hu_p x hx).2.2.2.2.2.2⟩)
      (fun w hw ↦ (h_φ_inv w hw).2.2.1) hφ_pos h_lip_Fφ
  rcases hFodd_sign with hpos | hneg
  · have h_dec : ∀ j ≤ k, j = 0 ∨ Z (t₀_fn j) < Z (t₀_fn 0) := fun j hj ↦ by
      induction j with | zero => exact Or.inl rfl | succ j ih =>
        rcases ih (Nat.le_of_succ_le hj) with rfl | hprev
        · exact Or.inr ((h_step 0 hj).1 hpos)
        · exact Or.inr (((h_step j hj).1 hpos).trans hprev)
    rcases h_dec k le_rfl with hk0 | hlt
    · omega
    · rw [ht_0, ht_k] at hlt; linarith
  · have h_inc : ∀ j ≤ k, j = 0 ∨ Z (t₀_fn 0) < Z (t₀_fn j) := fun j hj ↦ by
      induction j with | zero => exact Or.inl rfl | succ j ih =>
        rcases ih (Nat.le_of_succ_le hj) with rfl | hprev
        · exact Or.inr ((h_step 0 hj).2 hneg)
        · exact Or.inr (hprev.trans ((h_step j hj).2 hneg))
    rcases h_inc k le_rfl with hk0 | hlt
    · omega
    · rw [ht_0, ht_k] at hlt; linarith

/-- **Cherkas's center characterization**: for real-analytic `f, g : ℝ → ℝ` at `0` with `g` odd
near `0`, `f 0 = 0`, `g 0 = 0`, and `0 < deriv g 0`, the origin `(0, 0)` is a local phase center
for `y'' + f(y) y' + g(y) = 0` if and only if `f` is odd on a neighborhood of `0`. -/
theorem isPhaseCenter_iff_eventually_odd_of_analytic {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hg_odd : ∀ᶠ y in 𝓝 0, g (-y) = -g y) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hg'0 : 0 < deriv g 0) :
    IsPhaseCenter f g ↔ ∀ᶠ y in 𝓝 0, f (-y) = -f y :=
  ⟨eventually_odd_of_isPhaseCenter hf hg hg_odd hf0 hg0 hg'0,
   fun hf_odd ↦ isPhaseCenter_of_eventually_odd hf hg hg_odd hf_odd hf0 hg0 hg'0⟩

end Necessity

/-! ### 5. Active Positive and Negative Witnesses -/

section Witnesses

/-- **Positive harmonic-oscillator witness**: `f = 0` and `g = id` (`y'' + y = 0`) has an
isochronous center of minimal period `2 * π` at the origin. -/
theorem isIsochronousCenter_harmonic : IsIsochronousCenter (0 : ℝ → ℝ) id := by
  refine ⟨2 * π, Real.two_pi_pos, fun ε hε ↦ ⟨ε / 2, half_pos hε, fun y₀ v₀ hne hnorm ↦ ?_⟩⟩
  let y : ℝ → ℝ := fun t ↦ y₀ * Real.cos t + v₀ * Real.sin t
  let y' : ℝ → ℝ := fun t ↦ -y₀ * Real.sin t + v₀ * Real.cos t
  have hy_d : ∀ t, HasDerivAt y (y' t) t := fun t ↦
    (((Real.hasDerivAt_cos t).const_mul y₀).add ((Real.hasDerivAt_sin t).const_mul v₀)).congr_deriv
      (by dsimp [y']; ring)
  have hy'_d : ∀ t, HasDerivAt y' (-(0 * y' t + id (y t))) t := fun t ↦
    (((Real.hasDerivAt_sin t).const_mul (-y₀)).add
      ((Real.hasDerivAt_cos t).const_mul v₀)).congr_deriv (by dsimp [y]; ring)
  refine ⟨y, ⟨y', hy_d, hy'_d⟩, by simp [y], by rw [(hy_d 0).deriv]; simp [y'],
    fun t ↦ by dsimp [y]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi],
    fun T' hT' hper' ↦ ?_, fun t ↦ ?_⟩
  · have h1 : y T' = y₀ := (by simpa using hper' 0 : y T' = y 0).trans (by simp [y])
    have h2 : y' T' = v₀ := by
      have hc : HasDerivAt (fun x ↦ y (x + T')) (y' (0 + T')) 0 := by
        simpa [Function.comp_def] using
          (hy_d (0 + T')).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const T')
      rw [zero_add] at hc
      rw [← (hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hper' x).symm)).deriv,
        (hy_d 0).deriv]; simp [y']
    have hcos : (y₀ ^ 2 + v₀ ^ 2) * Real.cos T' = y₀ ^ 2 + v₀ ^ 2 := by
      have hyT : y₀ * Real.cos T' + v₀ * Real.sin T' = y₀ := h1
      have hy'T : -y₀ * Real.sin T' + v₀ * Real.cos T' = v₀ := h2
      linear_combination y₀ * hyT + v₀ * hy'T
    have hpos : 0 < y₀ ^ 2 + v₀ ^ 2 := by
      by_contra! hle
      exact hne (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y₀, sq_nonneg v₀]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y₀, sq_nonneg v₀])))
    have hcos1 : Real.cos T' = 1 := mul_left_cancel₀ hpos.ne' (by simpa using hcos)
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos, hT'.1]) hT'.2] at hcos1
    linarith [hT'.1]
  · have hy_bd : |y t| ≤ |y₀| + |v₀| := by
      calc |y₀ * Real.cos t + v₀ * Real.sin t|
          ≤ |y₀ * Real.cos t| + |v₀ * Real.sin t| := abs_add_le _ _
        _ = |y₀| * |Real.cos t| + |v₀| * |Real.sin t| := by simp only [abs_mul]
        _ ≤ |y₀| * 1 + |v₀| * 1 := by
            gcongr <;> [exact Real.abs_cos_le_one t; exact Real.abs_sin_le_one t]
        _ = |y₀| + |v₀| := by ring
    have hy'_bd : |y' t| ≤ |y₀| + |v₀| := by
      calc |-y₀ * Real.sin t + v₀ * Real.cos t|
          ≤ |-y₀ * Real.sin t| + |v₀ * Real.cos t| := abs_add_le _ _
        _ = |y₀| * |Real.sin t| + |v₀| * |Real.cos t| := by simp only [abs_mul, abs_neg]
        _ ≤ |y₀| * 1 + |v₀| * 1 := by
            gcongr <;> [exact Real.abs_sin_le_one t; exact Real.abs_cos_le_one t]
        _ = |y₀| + |v₀| := by ring
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, (hy_d t).deriv]
    exact ⟨by linarith [(le_max_left _ _).trans_lt hnorm, (le_max_right _ _).trans_lt hnorm],
      by linarith [(le_max_left _ _).trans_lt hnorm, (le_max_right _ _).trans_lt hnorm]⟩

/-- **Positive phase-center witness**: the linear harmonic oscillator `y'' + y = 0`
(`f = 0, g = id`) has a local phase center at `(0, 0)`. -/
theorem isPhaseCenter_harmonic : IsPhaseCenter (0 : ℝ → ℝ) id :=
  isIsochronousCenter_harmonic.isPhaseCenter

/-- **Negative sharpness witness**: quadratic nonlinear damping `y'' + y^2 y' + y = 0` fails to be
a local phase center because `f(y) = y^2` is not odd on any neighborhood of `0`. -/
theorem not_isPhaseCenter_quadDamping : ¬ IsPhaseCenter (fun y : ℝ ↦ y ^ 2) id := by
  intro hc
  have hodd := (isPhaseCenter_iff_eventually_odd_of_analytic (analyticAt_id.pow 2) analyticAt_id
    (.of_forall fun _ ↦ rfl) (by simp) rfl (by simp)).mp hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hodd
  have hval := hball (r / 2) (by rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hr).le]
                                 exact half_lt_self hr)
  simp only [Pi.pow_apply, id_eq, neg_sq] at hval; nlinarith [sq_pos_of_pos (half_pos hr)]

end Witnesses

end ODE
