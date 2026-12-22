/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
public import PaperLib.Analysis.ODE.PlanarAttraction
public import PaperLib.Analysis.ODE.PoincareBendixson.LimitSet

import PaperLib.Analysis.ODE.MaximalFlow

/-!
# Bounded Time-Rescaled Complete Flow and Basin Topology

Bounded time-rescaling $\widetilde{F}(p) = (1 + F_1(p)^2 + F_2(p)^2)^{-1} F(p)$ for planar vector
fields $F : \mathbb{R}^2 \to \mathbb{R}^2$, establishing $C^n$ regularity, uniform boundedness,
completeness and $C^1$ regularity of flows for bounded $C^1$ planar fields, equivalence of
regions of attraction at equilibria, openness of basins of attraction at locally asymptotically
stable (and in particular Hurwitz) equilibria, non-stationarity along basin frontiers, the planar
Euclidean norm, and the $C^1$ cubic Hermite ramp.

## Main definitions

* `rescaledField`, `rescaledFlow`, `euclidNorm`, `smoothRamp`

## Main results

* `rescaledField_def`, `rescaledField_contDiff`, `norm_rescaledField_le`
* `existsUnique_isTwoSidedODESol_rescaledField`, `rescaledFlow_isTwoSidedODESol`,
  `rescaledFlow_add`, `rescaledFlow_continuous`, `rescaledFlow_contDiff`,
  `exists_complete_flow_of_bounded`
* `regionOfAttraction_eq_rescaled`,
  `isOpen_regionOfAttraction_of_isLocallyAsymptoticallyStable`,
  `isOpen_regionOfAttraction_of_hurwitz`, `frontier_regionOfAttraction_ne_zero_of_hurwitz`
* `euclidNorm_def`, `euclidNorm_eq_complex`, `prod_norm_le_euclidNorm`,
  `euclidNorm_le_two_mul_prod_norm`, `euclidNorm_pos_iff`
* `smoothRamp_def`, `smoothRamp_zero_of_nonpos`, `smoothRamp_one_of_one_le`, `smoothRamp_le_one`,
  `smoothRamp_nonneg`, `smoothRamp_contDiff`

## References

* L. Perko, *Differential Equations and Dynamical Systems*, Springer, 2001.
* F. Dumortier, J. Llibre, and J. C. Artés, *Qualitative Theory of Planar Differential Systems*,
  Springer, 2006.
* P. E. Hartman, *Ordinary Differential Equations*, SIAM, 2002.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, 2012.
* Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *Extinction in Reaction
  Network Models*, arXiv:2601.08801 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold NNReal

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson

/-- The bounded time-rescaled vector field
$\widetilde{F}(p) = (1 + F_1(p)^2 + F_2(p)^2)^{-1} F(p)$ associated to $F : \mathbb{R}^2 \to
\mathbb{R}^2$. -/
@[expose] def rescaledField (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 + (F p).1 ^ 2 + (F p).2 ^ 2)⁻¹ • F p

/-- Defining equality for `rescaledField`. -/
@[grind =] lemma rescaledField_def (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    rescaledField F p = (1 + (F p).1 ^ 2 + (F p).2 ^ 2)⁻¹ • F p :=
  rfl

private lemma rescaledDenom_pos (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    0 < 1 + (F p).1 ^ 2 + (F p).2 ^ 2 := by
  positivity

private lemma rescaledDenom_ge_one (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    1 ≤ 1 + (F p).1 ^ 2 + (F p).2 ^ 2 := by
  have h1 : 0 ≤ (F p).1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (F p).2 ^ 2 := sq_nonneg _
  linarith

/-- If `F : ℝ × ℝ → ℝ × ℝ` is $C^n$ (`n : WithTop ℕ∞`), then its time-rescaled vector field
`rescaledField F` is also $C^n$. -/
theorem rescaledField_contDiff {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (rescaledField F) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (F p).1) := contDiff_fst.comp hF
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (F p).2) := contDiff_snd.comp hF
  have hden : ContDiff ℝ n (fun p : ℝ × ℝ ↦ 1 + (F p).1 ^ 2 + (F p).2 ^ 2) :=
    ((contDiff_const.add (h1.pow 2)).add (h2.pow 2))
  exact (hden.inv fun p ↦ (rescaledDenom_pos F p).ne').smul hF

/-- The Euclidean norm of `rescaledField F p` is uniformly bounded by `1 / 2` everywhere on
`ℝ × ℝ`. -/
theorem norm_rescaledField_le (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    Real.sqrt ((rescaledField F p).1 ^ 2 + (rescaledField F p).2 ^ 2) ≤ 1 / 2 := by
  set r2 : ℝ := (F p).1 ^ 2 + (F p).2 ^ 2
  set d : ℝ := 1 + r2
  have hd : 0 < d := by positivity
  have hr2 : 0 ≤ r2 := by positivity
  have hsum : (rescaledField F p).1 ^ 2 + (rescaledField F p).2 ^ 2 = r2 / d ^ 2 := by
    simp only [rescaledField, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show 1 + (F p).1 ^ 2 + (F p).2 ^ 2 = d by ring]
    field_simp
    ring
  rw [hsum, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hd)]
  have hsq : 0 ≤ (1 - r2) ^ 2 := sq_nonneg _
  nlinarith [show d = 1 + r2 by rfl]

private lemma prod_norm_rescaledField_le (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    ‖rescaledField F p‖ ≤ 1 / 2 := by
  have hsq : ‖rescaledField F p‖ ≤
      Real.sqrt ((rescaledField F p).1 ^ 2 + (rescaledField F p).2 ^ 2) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact hsq.trans (norm_rescaledField_le F p)

private lemma locallyLipschitzOn_of_contDiff {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ 1 v) :
    LocallyLipschitzOn Set.univ v := fun x _ ↦
  let ⟨K, V, hV, hK⟩ := (hv.contDiffAt (x := x)).exists_lipschitzOnWith
  ⟨K, V, nhdsWithin_le_nhds hV, hK⟩

private lemma globalForwardODESol_of_norm_le {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ 1 v)
    (hb : ∀ p, ‖v p‖ ≤ 1 / 2) (p : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, _root_.ODE.IsGlobalForwardODESol v Set.univ p x ∧
      ∀ y : ℝ → ℝ × ℝ, _root_.ODE.IsGlobalForwardODESol v Set.univ p y → EqOn y x (Ici 0) := by
  have hlip := locallyLipschitzOn_of_contDiff hv
  rcases _root_.ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (mem_univ p) with
    hglob | ⟨Tmax, hTmax, x, -, hxIco, -, hexit⟩
  · exact hglob
  · exfalso
    let K : Set (ℝ × ℝ) := closedBall p (Tmax / 2 + 1)
    have hK : IsCompact K := isCompact_closedBall p (Tmax / 2 + 1)
    obtain ⟨t₀, ht₀, hno⟩ := hexit K hK (subset_univ K)
    have ht₀_lt : t₀ < Tmax := ht₀.2
    have hxt₀ : x t₀ ∉ K := hno t₀ ⟨le_rfl, ht₀_lt⟩
    have hmv : ‖x t₀ - x 0‖ ≤ (1 / 2 : ℝ) * ‖t₀ - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun t ↦ v (x t))
        (fun t ht ↦ ?_) (fun t _ ↦ hb (x t)) (convex_Icc 0 t₀) (left_mem_Icc.mpr ht₀.1)
        (right_mem_Icc.mpr ht₀.1)
      have ht_ico : t ∈ Ico 0 Tmax := ⟨ht.1, ht.2.trans_lt ht₀_lt⟩
      exact (hxIco.hasDerivWithinAt ht_ico).mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₀_lt⟩
    have hx0 : x 0 = p := hxIco.apply_zero
    rw [hx0, sub_zero, Real.norm_of_nonneg ht₀.1] at hmv
    have hmem : x t₀ ∈ K := by
      rw [mem_closedBall, dist_eq_norm]
      have : (1 / 2 : ℝ) * t₀ ≤ Tmax / 2 + 1 := by linarith [ht₀.1, ht₀_lt]
      exact hmv.trans this
    exact hxt₀ hmem

/-- For every initial point `p : ℝ × ℝ`, `rescaledField F` admits a unique two-sided solution on
`ℝ`. -/
theorem existsUnique_isTwoSidedODESol_rescaledField {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (p : ℝ × ℝ) :
    ∃! γ : ℝ → ℝ × ℝ, PaperLib.ODE.IsTwoSidedODESol (rescaledField F) Set.univ p γ := by
  have hv := rescaledField_contDiff hF
  have hb := prod_norm_rescaledField_le F
  obtain ⟨xf, hxf, -⟩ := globalForwardODESol_of_norm_le hv hb p
  obtain ⟨xb, hxb, -⟩ := globalForwardODESol_of_norm_le hv.neg
    (fun q ↦ by simpa using hb q) p
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then xf t else xb (-t)
  have hγ0 : γ 0 = p := by simp [γ, hxf.apply_zero]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (rescaledField F (γ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hmem : -t ∈ Ioi (0 : ℝ) := neg_pos.mpr ht_neg
      have hd_b : HasDerivAt xb (-rescaledField F (xb (-t))) (-t) :=
        (hxb.hasDerivWithinAt (mem_Ioi.mpr hmem).le).hasDerivAt (Ici_mem_nhds hmem)
      have hcomp : HasDerivAt (fun s ↦ xb (-s)) (rescaledField F (xb (-t))) t := by
        simpa [Function.comp_def] using hd_b.scomp t (hasDerivAt_neg t)
      have hev : (fun s ↦ xb (-s)) =ᶠ[𝓝 t] γ := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        simp [γ, not_le.mpr hs]
      have hres := hcomp.congr_of_eventuallyEq hev.symm
      simpa [γ, not_le.mpr ht_neg] using hres
    · have hd_f : HasDerivWithinAt xf (rescaledField F p) (Ici 0) 0 := by
        simpa [hxf.apply_zero] using hxf.hasDerivWithinAt le_rfl
      have hd_b : HasDerivWithinAt (fun s ↦ xb (-s)) (rescaledField F p) (Iic 0) 0 := by
        have h1 : HasDerivWithinAt xb (-rescaledField F p) (Ici 0) ((-id : ℝ → ℝ) 0) := by
          simpa [hxb.apply_zero] using hxb.hasDerivWithinAt le_rfl
        have h2 := h1.scomp (0 : ℝ) (hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg
          (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
        simpa [Function.comp_def] using h2
      have hd_f' : HasDerivWithinAt γ (rescaledField F p) (Ici 0) 0 :=
        hd_f.congr (fun s hs ↦ by simp [γ, mem_Ici.mp hs]) (by simp [γ, hxf.apply_zero])
      have hd_b' : HasDerivWithinAt γ (rescaledField F p) (Iic 0) 0 :=
        hd_b.congr (fun s hs ↦ by
          rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hs_neg
          · simp [γ, hxf.apply_zero, hxb.apply_zero]
          · simp [γ, not_le.mpr hs_neg]) (by
            have hpb : p = xb 0 := hxb.apply_zero.symm
            simp [γ, hxf.apply_zero, hpb])
      simpa [hγ0] using hd_b'.union hd_f'
    · have hd_f : HasDerivAt xf (rescaledField F (xf t)) t :=
        (hxf.hasDerivWithinAt ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      have hev : xf =ᶠ[𝓝 t] γ := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [γ, (mem_Ioi.mp hs).le]
      simpa [γ, ht_pos.le] using hd_f.congr_of_eventuallyEq hev.symm
  refine ⟨γ, ⟨hγ0, fun _ ↦ mem_univ _, hγ_deriv⟩, fun η hη ↦ ?_⟩
  funext t
  exact PaperLib.ODE.eqOn_univ_of_isTwoSidedODESol (locallyLipschitzOn_of_contDiff hv) hη
    ⟨hγ0, fun _ ↦ mem_univ _, hγ_deriv⟩ (mem_univ t)

/-- The global two-sided flow map $\Phi_F(t, p)$ of the time-rescaled field `rescaledField F`. -/
def rescaledFlow (F : ℝ × ℝ → ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  TauCeti.flowOf (I := 𝓘(ℝ, ℝ × ℝ)) (rescaledField F) t p

private lemma isComplete_rescaledField {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) :
    TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) (rescaledField F) := by
  refine TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ?_
  obtain ⟨γ, hγ, -⟩ := existsUnique_isTwoSidedODESol_rescaledField hF x
  exact ⟨γ, hγ.apply_zero, fun t ↦ (hγ.hasDerivAt t).hasFDerivAt.hasMFDerivAt⟩

/-- Each trajectory `t ↦ rescaledFlow F t p` is the two-sided solution of `rescaledField F`
starting at `p`. -/
lemma rescaledFlow_isTwoSidedODESol {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) (p : ℝ × ℝ) :
    PaperLib.ODE.IsTwoSidedODESol (rescaledField F) Set.univ p (fun t ↦ rescaledFlow F t p) := by
  have hc := isComplete_rescaledField hF
  have hv := rescaledField_contDiff hF
  refine ⟨TauCeti.flowOf_zero _ p, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
  exact _root_.ODE.hasDerivAt_flowOf hv (hc.mem_flowDomain t p)

/-- Semigroup property for the global time-rescaled flow `rescaledFlow F`. -/
lemma rescaledFlow_add {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) (s t : ℝ) (p : ℝ × ℝ) :
    rescaledFlow F (s + t) p = rescaledFlow F s (rescaledFlow F t p) := by
  have hc := isComplete_rescaledField hF
  have hv_m : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun y : ℝ × ℝ ↦ (⟨y, rescaledField F y⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (rescaledField_contDiff hF)
  rw [add_comm s t]
  exact (TauCeti.flowOf_add hv_m (hc.mem_flowDomain t p)
    (hc.mem_flowDomain s (rescaledFlow F t p))).2.symm

/-- The global two-sided flow `(t, p) ↦ rescaledFlow F t p` is jointly continuous on
`ℝ × (ℝ × ℝ)`. -/
theorem rescaledFlow_continuous {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ rescaledFlow F q.1 q.2) := by
  have hc := isComplete_rescaledField hF
  have hv_m : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun y : ℝ × ℝ ↦ (⟨y, rescaledField F y⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (rescaledField_contDiff hF)
  have hcontOn := (TauCeti.contMDiffOn_flowOf le_rfl hv_m).continuousOn
  exact continuousOn_univ.mp (hcontOn.mono fun q _ ↦ hc.mem_flowDomain q.1 q.2)

private lemma exists_reparam_inverse {φ φ' : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ_deriv : ∀ u ≥ 0, HasDerivWithinAt φ (φ' u) (Ici 0) u)
    (hφ'_pos : ∀ u ≥ 0, 0 < φ' u)
    (hφ_tend : Tendsto φ atTop atTop) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ (∀ t ≥ 0, 0 ≤ ψ t ∧ φ (ψ t) = t) ∧
      Tendsto ψ atTop atTop ∧
      ∀ t ≥ 0, HasDerivWithinAt ψ (φ' (ψ t))⁻¹ (Ici 0) t := by
  have hφ_cont : ContinuousOn φ (Ici 0) := fun u hu ↦ (hφ_deriv u hu).continuousWithinAt
  have hφ_smono : StrictMonoOn φ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hφ_cont fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hd : HasDerivAt φ (φ' u) u := (hφ_deriv u hu.le).hasDerivAt (Ici_mem_nhds hu)
    rw [hd.deriv]
    exact hφ'_pos u hu.le
  have hex : ∀ t ≥ 0, ∃ u ≥ 0, φ u = t := by
    intro t ht
    obtain ⟨B, hB⟩ := (tendsto_atTop.mp hφ_tend t).exists_forall_of_atTop
    set B₀ := max B 0
    have hB0 : 0 ≤ B₀ := le_max_right B 0
    have hφB : t ≤ φ B₀ := hB B₀ (le_max_left B 0)
    have hiv : t ∈ Icc (φ 0) (φ B₀) := ⟨hφ0.symm ▸ ht, hφB⟩
    obtain ⟨u, huIcc, hu⟩ := intermediate_value_Icc hB0
      (hφ_cont.mono fun x hx ↦ mem_Ici.mpr hx.1) hiv
    exact ⟨u, huIcc.1, hu⟩
  let ψ : ℝ → ℝ := fun t ↦ if h : 0 ≤ t then Classical.choose (hex t h) else 0
  have hψ_spec : ∀ t ≥ 0, 0 ≤ ψ t ∧ φ (ψ t) = t := by
    intro t ht
    dsimp only [ψ]
    split_ifs with h_nonneg
    · exact Classical.choose_spec (hex t h_nonneg)
    · exact (h_nonneg ht).elim
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨h0_nonneg, h0_eq⟩ := hψ_spec 0 le_rfl
    exact hφ_smono.injOn (mem_Ici.mpr h0_nonneg) (mem_Ici.mpr le_rfl) (h0_eq.trans hφ0.symm)
  have hψ_smono : StrictMonoOn ψ (Ici 0) := by
    intro a ha b hb hab
    rcases le_or_gt (ψ b) (ψ a) with hle | hlt
    · have : φ (ψ b) ≤ φ (ψ a) := hφ_smono.monotoneOn (hψ_spec b hb).1 (hψ_spec a ha).1 hle
      rw [(hψ_spec a ha).2, (hψ_spec b hb).2] at this
      linarith
    · exact hlt
  have hψ_tend : Tendsto ψ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨φ (max M 0), fun t ht ↦ ?_⟩
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have ht0 : 0 ≤ t := by
      have : φ 0 ≤ φ (max M 0) := hφ_smono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hM0) hM0
      linarith
    have hlt : max M 0 ≤ ψ t := by
      by_contra hnot
      have h1 : ψ t < max M 0 := lt_of_not_ge hnot
      have h2 := hφ_smono (hψ_spec t ht0).1 hM0 h1
      rw [(hψ_spec t ht0).2] at h2
      linarith
    exact (le_max_left M 0).trans hlt
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hδ : 0 < φ ε := by
        rw [← hφ0]
        exact hφ_smono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hε.le) hε
      refine ⟨φ ε, hδ, fun s hs_mem hs_dist ↦ ?_⟩
      rw [hψ0, Real.dist_eq, sub_zero, abs_of_nonneg (hψ_spec s hs_mem).1]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mem_Ici.mp hs_mem)] at hs_dist
      by_contra hnot
      have h1 : ε ≤ ψ s := le_of_not_gt hnot
      have h2 := hφ_smono.monotoneOn (mem_Ici.mpr hε.le) (hψ_spec s hs_mem).1 h1
      rw [(hψ_spec s hs_mem).2] at h2
      linarith
    · set u₀ := ψ t
      have hu₀ : 0 ≤ u₀ := (hψ_spec t ht).1
      have hu₀_pos : 0 < u₀ := by
        rw [← hψ0]
        exact hψ_smono (mem_Ici.mpr le_rfl) ht ht_pos
      set ε' := min (ε / 2) (u₀ / 2)
      have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hu₀_pos)
      have hlo_nonneg : 0 ≤ u₀ - ε' := by linarith [min_le_right (ε / 2) (u₀ / 2)]
      set δ1 := t - φ (u₀ - ε')
      set δ2 := φ (u₀ + ε') - t
      have hδ1 : 0 < δ1 := by
        dsimp only [δ1]
        rw [← (hψ_spec t ht).2]
        exact sub_pos.mpr (hφ_smono hlo_nonneg hu₀ (by linarith [hε']))
      have hδ2 : 0 < δ2 := by
        dsimp only [δ2]
        rw [← (hψ_spec t ht).2]
        exact sub_pos.mpr
          (hφ_smono hu₀ (mem_Ici.mpr (by linarith [hu₀, hε'])) (by linarith [hε']))
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs_mem hs_dist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hs_dist
      have hlt_lo : u₀ - ε' < ψ s := by
        by_contra hnot
        have h1 : ψ s ≤ u₀ - ε' := le_of_not_gt hnot
        have h2 := hφ_smono.monotoneOn (hψ_spec s hs_mem).1 hlo_nonneg h1
        rw [(hψ_spec s hs_mem).2] at h2
        linarith [hs_dist.1, min_le_left δ1 δ2]
      have hlt_hi : ψ s < u₀ + ε' := by
        by_contra hnot
        have h1 : u₀ + ε' ≤ ψ s := le_of_not_gt hnot
        have h2 := hφ_smono.monotoneOn (mem_Ici.mpr (by linarith [hu₀, hε']))
          (hψ_spec s hs_mem).1 h1
        rw [(hψ_spec s hs_mem).2] at h2
        linarith [hs_dist.2, min_le_right δ1 δ2]
      rw [Real.dist_eq, abs_lt]
      refine ⟨by linarith [min_le_left (ε / 2) (u₀ / 2)],
        by linarith [min_le_left (ε / 2) (u₀ / 2)]⟩
  refine ⟨ψ, hψ0, hψ_spec, hψ_tend, fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hφ_slope : Tendsto (slope φ (ψ t)) (𝓝[Ici 0 \ {ψ t}] (ψ t)) (𝓝 (φ' (ψ t))) := by
    have hd := hφ_deriv (ψ t) (hψ_spec t ht).1
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    exact hd
  have hψ_tend_nhds : Tendsto ψ (𝓝[Ici 0 \ {t}] t) (𝓝[Ici 0 \ {ψ t}] (ψ t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hψ_cont t ht).mono_left
      (nhdsWithin_mono t sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine ⟨(hψ_spec s hs.1).1, fun h_eq ↦ hs.2 ?_⟩
    have h1 := congrArg φ h_eq
    rw [(hψ_spec s hs.1).2, (hψ_spec t ht).2] at h1
    exact h1
  have hinv : Tendsto (fun s ↦ (slope φ (ψ t) (ψ s))⁻¹) (𝓝[Ici 0 \ {t}] t)
      (𝓝 (φ' (ψ t))⁻¹) :=
    ((hφ_slope.comp hψ_tend_nhds).inv₀ (hφ'_pos (ψ t) (hψ_spec t ht).1).ne')
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : ψ s ≠ ψ t := fun h_eq ↦ hs.2 (by
    have h1 := congrArg φ h_eq
    rw [(hψ_spec s hs.1).2, (hψ_spec t ht).2] at h1
    exact h1)
  rw [slope_def_field, slope_def_field, (hψ_spec s hs.1).2, (hψ_spec t ht).2]
  field_simp [sub_ne_zero.mpr hs.2, sub_ne_zero.mpr hne]

/-- The region of attraction of an equilibrium `p₀` (`F p₀ = 0`) for a $C^1$ planar vector field
`F` coincides with the basin of attraction of `p₀` for the bounded time-rescaled flow
`rescaledFlow F`. -/
theorem regionOfAttraction_eq_rescaled {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) :
    _root_.ODE.regionOfAttraction F p₀ =
      {p : ℝ × ℝ | Tendsto (fun t : ℝ ↦ rescaledFlow F t p) atTop (𝓝 p₀)} := by
  ext p
  rw [_root_.ODE.mem_regionOfAttraction_iff]
  let d : ℝ × ℝ → ℝ := fun q ↦ 1 + (F q).1 ^ 2 + (F q).2 ^ 2
  have hd_pos : ∀ q, 0 < d q := rescaledDenom_pos F
  have hd_ge : ∀ q, 1 ≤ d q := rescaledDenom_ge_one F
  have hd_cont : Continuous d := by
    have hFc := hF.continuous
    exact (continuous_const.add ((continuous_fst.comp hFc).pow 2)).add
      ((continuous_snd.comp hFc).pow 2)
  constructor
  · rintro ⟨⟨x, hx_sol⟩, hx_tend⟩
    have hx_lim : Tendsto x atTop (𝓝 p₀) := hx_tend x hx_sol
    have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦
      (hx_sol.hasDerivWithinAt ht).continuousWithinAt
    let xe : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then x t else x 0
    have hxe_cont : Continuous xe := by
      rw [continuous_iff_continuousAt]
      intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact (continuousAt_const (y := x 0)).congr (by
          filter_upwards [Iio_mem_nhds ht] with s hs
          simp [xe, not_le.mpr hs])
      · have h1 : ContinuousWithinAt xe (Ici 0) 0 :=
          (hx_cont 0 le_rfl).congr (fun s hs ↦ by simp [xe, mem_Ici.mp hs]) (by simp [xe])
        have h2 : ContinuousWithinAt xe (Iic 0) 0 :=
          ((continuous_const (y := x 0)).continuousWithinAt (s := Iic (0 : ℝ))
            (x := (0 : ℝ))).congr (fun s hs ↦ by
            rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hneg
            · simp [xe]
            · simp [xe, not_le.mpr hneg]) (by simp [xe])
        have hu := h2.union h1
        rw [Iic_union_Ici] at hu
        exact hu.continuousAt Filter.univ_mem
      · exact ((hx_cont t ht.le).continuousAt (Ici_mem_nhds ht)).congr (by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          simp [xe, (mem_Ioi.mp hs).le])
    let σ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, d (xe u)
    have hσ0 : σ 0 = 0 := intervalIntegral.integral_same
    have hσ_deriv : ∀ t : ℝ, HasDerivAt σ (d (xe t)) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hd_cont.comp hxe_cont).intervalIntegrable 0 t)
        ((hd_cont.comp hxe_cont).stronglyMeasurableAtFilter volume (𝓝 t))
        (hd_cont.comp hxe_cont).continuousAt
    have hσ_ge : ∀ t ≥ 0, t ≤ σ t := fun t ht ↦ by
      have h1 : (∫ _ in (0 : ℝ)..t, (1 : ℝ)) ≤ ∫ u in (0 : ℝ)..t, d (xe u) :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const
          ((hd_cont.comp hxe_cont).intervalIntegrable 0 t) fun u _ ↦ hd_ge (xe u)
      simpa [σ] using h1
    have hσ_tend : Tendsto σ atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun t ht ↦ hσ_ge t ht) tendsto_id
    obtain ⟨β, hβ0, hβ_spec, hβ_tend, hβ_deriv⟩ := exists_reparam_inverse hσ0
      (fun u _ ↦ (hσ_deriv u).hasDerivWithinAt) (fun u _ ↦ hd_pos (xe u)) hσ_tend
    let η : ℝ → ℝ × ℝ := fun s ↦ x (β s)
    have hη_sol : _root_.ODE.IsGlobalForwardODESol (rescaledField F) Set.univ p η := by
      refine ⟨?_, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      · simpa [η, hβ0] using hx_sol.apply_zero
      · have hβs := (hβ_spec s hs).1
        have hx_d : HasDerivWithinAt x (F (x (β s))) (Ici 0) (β s) := hx_sol.hasDerivWithinAt hβs
        have hcomp := hx_d.scomp s (hβ_deriv s hs) (fun u hu ↦ mem_Ici.mpr (hβ_spec u hu).1)
        have hxe_eq : xe (β s) = x (β s) := by dsimp [xe]; split_ifs; rfl
        rw [hxe_eq] at hcomp
        simpa [η, Function.comp_def, rescaledField, d, smul_smul] using hcomp
    have hflow_sol : _root_.ODE.IsGlobalForwardODESol (rescaledField F) Set.univ p
        (fun s ↦ rescaledFlow F s p) :=
      (rescaledFlow_isTwoSidedODESol hF p).to_isGlobalForwardODESol
    have heq : EqOn (fun s ↦ rescaledFlow F s p) η (Ici 0) :=
      _root_.ODE.eqOn_Ici_of_locallyLipschitzOn
        (locallyLipschitzOn_of_contDiff (rescaledField_contDiff hF)) hflow_sol hη_sol
    have h_tend_η : Tendsto η atTop (𝓝 p₀) := hx_lim.comp hβ_tend
    exact h_tend_η.congr' (eventually_ge_atTop 0 |>.mono fun s hs ↦ (heq hs).symm)
  · intro h_tend
    let γ : ℝ → ℝ × ℝ := fun s ↦ rescaledFlow F s p
    have hγ_sol := rescaledFlow_isTwoSidedODESol hF p
    have hγ_cont : Continuous γ := hγ_sol.continuous
    let τ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (d (γ u))⁻¹
    have hdinv_cont : Continuous (fun u ↦ (d (γ u))⁻¹) :=
      (hd_cont.comp hγ_cont).inv₀ fun u ↦ (hd_pos (γ u)).ne'
    have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
    have hτ_deriv : ∀ s : ℝ, HasDerivAt τ (d (γ s))⁻¹ s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hdinv_cont.intervalIntegrable 0 s)
        (hdinv_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hdinv_cont.continuousAt
    have hτ_lim : Tendsto (fun u ↦ (d (γ u))⁻¹) atTop (𝓝 1) := by
      have h_d0 : d p₀ = 1 := by simp [d, h0]
      have h1 : Tendsto (fun u ↦ d (γ u)) atTop (𝓝 1) := by
        simpa [γ, Function.comp_def, h_d0] using (hd_cont.continuousAt.tendsto).comp h_tend
      simpa using h1.inv₀ one_ne_zero
    have h_ev_ge : ∀ᶠ u in atTop, (1 / 2 : ℝ) ≤ (d (γ u))⁻¹ :=
      (hτ_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    obtain ⟨S₀, hS₀⟩ := h_ev_ge.exists_forall_of_atTop
    have hτ_tend : Tendsto τ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨max S₀ (S₀ + 2 * (M - τ S₀)), fun s hs ↦ ?_⟩
      have hsS0 : S₀ ≤ s := (le_max_left _ _).trans hs
      have h_int : (∫ _ in S₀..s, (1 / 2 : ℝ)) ≤ ∫ u in S₀..s, (d (γ u))⁻¹ :=
        intervalIntegral.integral_mono_on hsS0 intervalIntegrable_const
          (hdinv_cont.intervalIntegrable S₀ s) fun u hu ↦ hS₀ u hu.1
      have h_eq : τ s - τ S₀ = ∫ u in S₀..s, (d (γ u))⁻¹ := by
        dsimp only [τ]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hdinv_cont.intervalIntegrable 0 S₀) (hdinv_cont.intervalIntegrable S₀ s)]
        ring
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h_int
      have : M ≤ τ S₀ + (1 / 2 : ℝ) * (s - S₀) := by
        linarith [le_max_right S₀ (S₀ + 2 * (M - τ S₀)) |>.trans hs]
      linarith
    obtain ⟨α, hα0, hα_spec, hα_tend, hα_deriv⟩ := exists_reparam_inverse hτ0
      (fun u _ ↦ (hτ_deriv u).hasDerivWithinAt)
      (fun u _ ↦ inv_pos.mpr (hd_pos (γ u))) hτ_tend
    let x : ℝ → ℝ × ℝ := fun t ↦ γ (α t)
    have hx_sol : _root_.ODE.IsGlobalForwardODESol F Set.univ p x := by
      refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      · simpa [x, hα0] using hγ_sol.apply_zero
      · have hγ_d : HasDerivWithinAt γ (rescaledField F (γ (α t))) (Ici 0) (α t) :=
          (hγ_sol.hasDerivAt (α t)).hasDerivWithinAt
        have hcomp := hγ_d.scomp t (hα_deriv t ht) (fun u hu ↦ mem_Ici.mpr (hα_spec u hu).1)
        have hdne : d (γ (α t)) ≠ 0 := (hd_pos _).ne'
        simpa [x, Function.comp_def, rescaledField, d, smul_smul, inv_inv, hdne] using hcomp
    refine ⟨⟨x, hx_sol⟩, fun y hy_sol ↦ ?_⟩
    have heq := _root_.ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_of_contDiff hF)
      hy_sol hx_sol
    exact (h_tend.comp hα_tend).congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦ (heq ht).symm)

/-- For a $C^1$ planar vector field `F`, the region of attraction `ODE.regionOfAttraction F p₀`
of a locally asymptotically stable equilibrium `p₀` is open in `ℝ × ℝ`. -/
theorem isOpen_regionOfAttraction_of_isLocallyAsymptoticallyStable {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) {p₀ : ℝ × ℝ}
    (hstab : _root_.ODE.IsLocallyAsymptoticallyStable F p₀) :
    IsOpen (_root_.ODE.regionOfAttraction F p₀) := by
  have h0 : F p₀ = 0 := hstab.apply_eq_zero
  obtain ⟨δ₁, hδ₁, h_attr⟩ := hstab.2
  obtain ⟨δ₂, hδ₂, h_stay⟩ := hstab.1.2 1 one_pos
  set r₀ : ℝ := min δ₁ δ₂
  have hr₀ : 0 < r₀ := lt_min hδ₁ hδ₂
  have hball_sub : Metric.ball p₀ r₀ ⊆ _root_.ODE.regionOfAttraction F p₀ := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hq₁ : ‖q - p₀‖ < δ₁ := hq.trans_le (min_le_left _ _)
    have hq₂ : ‖q - p₀‖ < δ₂ := hq.trans_le (min_le_right _ _)
    have hq_ball1 : q ∈ closedBall p₀ 1 := by
      have h := h_stay 0 le_rfl (fun _ ↦ q)
        (_root_.ODE.IsLocalForwardODESol.of_zero rfl (mem_univ q)) hq₂ 0 ⟨le_rfl, le_rfl⟩
      exact mem_closedBall.mpr (by simpa [dist_eq_norm] using h.le)
    rw [_root_.ODE.mem_regionOfAttraction_iff]
    refine ⟨?_, fun x hx ↦ h_attr x (by simpa [hx.apply_zero] using hx)
      (by simpa [hx.apply_zero] using hq₁)⟩
    obtain ⟨x, hx, -⟩ := _root_.ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
      (locallyLipschitzOn_of_contDiff hF) (isCompact_closedBall p₀ 1) (subset_univ _) hq_ball1
      fun T hT x hx t ht ↦ by
        have hx0 : ‖x 0 - p₀‖ < δ₂ := by simpa [hx.apply_zero] using hq₂
        have hx' : _root_.ODE.IsLocalForwardODESol F Set.univ (x 0) T x := by
          simpa [hx.apply_zero] using hx
        exact mem_closedBall.mpr (by simpa [dist_eq_norm] using (h_stay T hT x hx' hx0 t ht).le)
    exact ⟨x, hx⟩
  rw [regionOfAttraction_eq_rescaled hF h0, isOpen_iff_mem_nhds]
  intro p hp
  change Tendsto (fun t : ℝ ↦ rescaledFlow F t p) atTop (𝓝 p₀) at hp
  obtain ⟨T, hT⟩ := (hp.eventually (ball_mem_nhds p₀ hr₀)).exists
  let φT : ℝ × ℝ → ℝ × ℝ := fun q ↦ rescaledFlow F T q
  have hφT_cont : Continuous φT :=
    (rescaledFlow_continuous hF).comp (continuous_const.prodMk continuous_id)
  have hU_open : IsOpen (φT ⁻¹' ball p₀ r₀) := isOpen_ball.preimage hφT_cont
  refine mem_of_superset (hU_open.mem_nhds hT) fun q hq ↦ ?_
  have hφT_mem : φT q ∈ _root_.ODE.regionOfAttraction F p₀ := hball_sub hq
  rw [regionOfAttraction_eq_rescaled hF h0] at hφT_mem
  have hq_tend : Tendsto (fun t : ℝ ↦ rescaledFlow F t (φT q)) atTop (𝓝 p₀) := hφT_mem
  have hshift : Tendsto (fun t : ℝ ↦ rescaledFlow F (t + T) q) atTop (𝓝 p₀) := by
    simpa [φT, rescaledFlow_add hF] using hq_tend
  have h_sub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-T) tendsto_id
  exact (hshift.comp h_sub).congr fun t ↦ by simp

/-- For a $C^1$ planar vector field `F` with a Hurwitz equilibrium `p₀` (`F p₀ = 0` and
`IsHurwitz2 (planarJac F p₀)`), its region of attraction `ODE.regionOfAttraction F p₀` is open
in `ℝ × ℝ`. -/
theorem isOpen_regionOfAttraction_of_hurwitz {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : IsHurwitz2 (planarJac F p₀)) :
    IsOpen (_root_.ODE.regionOfAttraction F p₀) := by
  have hF_diff : DifferentiableAt ℝ F p₀ := hF.differentiable one_ne_zero p₀
  have hfd_F : HasFDerivAt F (_root_.ODE.prodMatrixCLM (planarJac F p₀)) p₀ := by
    have hclm : _root_.ODE.prodMatrixCLM (planarJac F p₀) = fderiv ℝ F p₀ :=
      ContinuousLinearMap.ext fun v ↦ by
        rw [_root_.ODE.prodMatrixCLM_apply, planarJac_mulVec_eq_fderiv F p₀ hF_diff v]
    rw [hclm]
    exact hF_diff.hasFDerivAt
  exact isOpen_regionOfAttraction_of_isLocallyAsymptoticallyStable hF
    (_root_.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz h0 hfd_F hH.1 hH.2)

/-- Every point `q` in the topological frontier of `ODE.regionOfAttraction F p₀` of a $C^1$
planar vector field whose equilibria are all Hurwitz is non-stationary (`F q ≠ 0`). -/
theorem frontier_regionOfAttraction_ne_zero_of_hurwitz {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : ∀ q, F q = 0 → IsHurwitz2 (planarJac F q)) :
    ∀ q ∈ frontier (_root_.ODE.regionOfAttraction F p₀), F q ≠ 0 := by
  intro q hq hq0
  have hA_open := isOpen_regionOfAttraction_of_hurwitz hF h0 (hH p₀ h0)
  rcases eq_or_ne q p₀ with rfl | hne
  · exact hq.2 (hA_open.interior_eq.symm ▸ _root_.ODE.mem_regionOfAttraction_self h0 (fun x hx ↦
      _root_.ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_of_contDiff hF) hx
        ⟨rfl, fun _ _ ↦ mem_univ _, fun _ _ ↦ by
          simpa [h0] using hasDerivWithinAt_const _ _ q⟩))
  · have hAq_open := isOpen_regionOfAttraction_of_hurwitz hF hq0 (hH q hq0)
    have hq_mem : q ∈ _root_.ODE.regionOfAttraction F q :=
      _root_.ODE.mem_regionOfAttraction_self hq0 fun x hx ↦
        _root_.ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_of_contDiff hF) hx
          ⟨rfl, fun _ _ ↦ mem_univ _, fun _ _ ↦ by
            simpa [hq0] using hasDerivWithinAt_const _ _ q⟩
    have hdisj : Disjoint (_root_.ODE.regionOfAttraction F q)
        (_root_.ODE.regionOfAttraction F p₀) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [regionOfAttraction_eq_rescaled hF hq0] at hz1
      rw [regionOfAttraction_eq_rescaled hF h0] at hz2
      exact hne (tendsto_nhds_unique hz1 hz2)
    have hnot : q ∉ closure (_root_.ODE.regionOfAttraction F p₀) := by
      rw [mem_closure_iff_nhds]
      push Not
      exact ⟨_root_.ODE.regionOfAttraction F q, hAq_open.mem_nhds hq_mem,
        hdisj.inter_eq⟩
    exact hnot hq.1

/-- Euclidean norm `√(v₁² + v₂²)` on `ℝ × ℝ`. -/
@[expose] def euclidNorm (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- Defining equality for `euclidNorm`. -/
@[grind =] lemma euclidNorm_def (v : ℝ × ℝ) : euclidNorm v = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := rfl

/-- `euclidNorm v` equals the norm of `_root_.ODE.prodComplexEquiv v` in `ℂ`. -/
lemma euclidNorm_eq_complex (v : ℝ × ℝ) :
    euclidNorm v = ‖_root_.ODE.prodComplexEquiv v‖ := by
  rw [euclidNorm, Complex.norm_eq_sqrt_sq_add_sq]
  simp [_root_.ODE.prodComplexEquiv_apply]

/-- The sup-norm on `ℝ × ℝ` is bounded by `euclidNorm`. -/
lemma prod_norm_le_euclidNorm (v : ℝ × ℝ) : ‖v‖ ≤ euclidNorm v := by
  rw [Prod.norm_def, max_le_iff, euclidNorm]
  constructor
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v.2))
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg v.1))

/-- `euclidNorm` is bounded by `2 * ‖v‖`. -/
lemma euclidNorm_le_two_mul_prod_norm (v : ℝ × ℝ) : euclidNorm v ≤ 2 * ‖v‖ := by
  have h1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg v.1) (norm_fst_le v) 2
  have h2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg v.2) (norm_snd_le v) 2
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- Positivity characterization of `euclidNorm`. -/
lemma euclidNorm_pos_iff (v : ℝ × ℝ) : 0 < euclidNorm v ↔ v ≠ 0 := by
  rw [euclidNorm_eq_complex, norm_pos_iff, ne_eq]
  exact not_iff_not.mpr ⟨fun h ↦ _root_.ODE.prodComplexEquiv.injective (by rw [h, map_zero]),
    fun h ↦ by rw [h, map_zero]⟩

/-- Standard $C^1$ cubic Hermite ramp equal to `0` on `(-∞, 0]`, `3 u^2 - 2 u^3` on `[0, 1]`, and
`1` on `[1, ∞)`. -/
def smoothRamp (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then 3 * u ^ 2 - 2 * u ^ 3 else 1

/-- Defining equality for `smoothRamp`. -/
lemma smoothRamp_def (u : ℝ) :
    smoothRamp u = if u ≤ 0 then 0 else if u ≤ 1 then 3 * u ^ 2 - 2 * u ^ 3 else 1 := by
  unfold smoothRamp; rfl

/-- `smoothRamp` vanishes on `(-∞, 0]`. -/
lemma smoothRamp_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : smoothRamp u = 0 := by
  simp [smoothRamp, hu]

/-- `smoothRamp` equals `1` on `[1, ∞)`. -/
lemma smoothRamp_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothRamp u = 1 := by
  rcases eq_or_lt_of_le hu with rfl | hu_gt
  · norm_num [smoothRamp]
  · simp [smoothRamp, not_le.mpr (by linarith : 0 < u), not_le.mpr hu_gt]

/-- `smoothRamp` is bounded above by `1`. -/
lemma smoothRamp_le_one (u : ℝ) : smoothRamp u ≤ 1 := by
  unfold smoothRamp
  split_ifs with h0 h1
  · norm_num
  · have : 0 ≤ u := (not_le.mp h0).le
    nlinarith [sq_nonneg (u - 1), mul_nonneg this (by linarith : 0 ≤ 1 - u)]
  · exact le_rfl

/-- `smoothRamp` is nonnegative everywhere. -/
lemma smoothRamp_nonneg (u : ℝ) : 0 ≤ smoothRamp u := by
  unfold smoothRamp
  split_ifs with h0 h1
  · exact le_rfl
  · have : 0 ≤ u := (not_le.mp h0).le
    nlinarith [sq_nonneg u, (by linarith : 0 ≤ 1 - u)]
  · norm_num

/-- `smoothRamp` is continuously differentiable ($C^1$) on `ℝ`. -/
theorem smoothRamp_contDiff : ContDiff ℝ 1 smoothRamp := by
  let g : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else if u ≤ 1 then 6 * u * (1 - u) else 0
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro u
    rcases lt_trichotomy u 0 with h0 | rfl | h0
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) u).congr (by
        filter_upwards [Iio_mem_nhds h0] with x hx
        simp [g, (mem_Iio.mp hx).le])
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 12), lt_min (by norm_num) (by positivity), fun x hx ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hx
      have hg0 : g 0 = 0 := by simp [g]
      rw [Real.dist_eq, hg0, sub_zero]
      have h1 : x ≤ 1 := by linarith [(abs_lt.mp (hx.trans_le (min_le_left _ _))).2]
      have h2 : |x| < ε / 12 := hx.trans_le (min_le_right _ _)
      dsimp only [g]
      split_ifs with hx0
      · simpa using hε
      · have hpos : 0 < x := not_le.mp hx0
        have : |6 * x * (1 - x)| ≤ 6 * |x| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
          nlinarith [abs_nonneg x]
        linarith
    · rcases lt_trichotomy u 1 with h1 | rfl | h1
      · have hd : ContinuousAt (fun x : ℝ ↦ 6 * x * (1 - x)) u := by fun_prop
        refine hd.congr ?_
        filter_upwards [Ioo_mem_nhds h0 h1] with x hx
        simp [g, not_le.mpr hx.1, hx.2.le]
      · rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (1 / 2) (ε / 12), lt_min (by norm_num) (by positivity), fun x hx ↦ ?_⟩
        rw [Real.dist_eq] at hx
        have h0x : 0 < x := by linarith [(abs_lt.mp (hx.trans_le (min_le_left _ _))).1]
        have hx_le2 : x ≤ 2 := by linarith [(abs_lt.mp (hx.trans_le (min_le_left _ _))).2]
        have h2 : |1 - x| < ε / 12 := by
          simpa [abs_sub_comm] using hx.trans_le (min_le_right _ _)
        have hg1 : g 1 = 0 := by norm_num [g]
        rw [Real.dist_eq, hg1, sub_zero]
        dsimp only [g]
        split_ifs with hx0 hx1
        · exact False.elim (hx0.not_gt h0x)
        · have : |6 * x * (1 - x)| ≤ 12 * |1 - x| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos h0x]
            nlinarith [abs_nonneg (1 - x)]
          linarith
        · simpa using hε
      · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) u).congr (by
          filter_upwards [Ioi_mem_nhds h1] with x hx
          have hx1 : (1 : ℝ) < x := mem_Ioi.mp hx
          have hx0 : (0 : ℝ) < x := by linarith
          simp [g, not_le.mpr hx0, not_le.mpr hx1])
  have hIcc_eq : ∀ x ∈ Icc (0 : ℝ) 1, smoothRamp x = 3 * x ^ 2 - 2 * x ^ 3 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · norm_num [smoothRamp]
    · simp [smoothRamp, not_le.mpr hx0, hx.2]
  have hderiv : ∀ u : ℝ, HasDerivAt smoothRamp (g u) u := by
    intro u
    have hpoly : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x :=
      fun x ↦ by
        convert ((hasDerivAt_pow 2 x).const_mul 3).fun_sub ((hasDerivAt_pow 3 x).const_mul 2)
          using 1
        ring
    rcases lt_trichotomy u 0 with h0 | rfl | h0
    · have : g u = 0 := by simp [g, h0.le]
      rw [this]
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h0] with x hx
      simp [smoothRamp, (mem_Iio.mp hx).le]
    · have hg0 : g 0 = 0 := by simp [g]
      rw [hg0]
      have hleft : HasDerivWithinAt smoothRamp 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const 0 (Iic 0) 0).congr
          (fun x hx ↦ smoothRamp_zero_of_nonpos (mem_Iic.mp hx)) (by simp [smoothRamp])
      have hright : HasDerivWithinAt smoothRamp 0 (Ici 0) 0 := by
        have hp : HasDerivWithinAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) 0 (Ici 0) 0 := by
          simpa using (hpoly 0).hasDerivWithinAt
        refine hp.congr_of_eventuallyEq
          (Eventually.mono (Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1))
            fun x hx ↦ hIcc_eq x ⟨hx.1, hx.2.le⟩)
          (by norm_num [smoothRamp])
      simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rcases lt_trichotomy u 1 with h1 | rfl | h1
      · have hgu : g u = 6 * u * (1 - u) := by simp [g, not_le.mpr h0, h1.le]
        rw [hgu]
        refine (hpoly u).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h0 h1] with x hx
        exact hIcc_eq x ⟨hx.1.le, hx.2.le⟩
      · have hg1 : g 1 = 0 := by norm_num [g]
        rw [hg1]
        have hleft : HasDerivWithinAt smoothRamp 0 (Iic 1) 1 := by
          have hp : HasDerivWithinAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) 0 (Iic 1) 1 := by
            convert (hpoly 1).hasDerivWithinAt using 1; ring
          refine hp.congr_of_eventuallyEq
            (Eventually.mono (Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1))
              fun x hx ↦ hIcc_eq x ⟨hx.1.le, hx.2⟩)
            (by norm_num [smoothRamp])
        have hright : HasDerivWithinAt smoothRamp 0 (Ici 1) 1 :=
          (hasDerivWithinAt_const 1 (Ici 1) 1).congr
            (fun x hx ↦ smoothRamp_one_of_one_le (mem_Ici.mp hx)) (by norm_num [smoothRamp])
        simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
      · have hgu : g u = 0 := by simp [g, not_le.mpr (by linarith : 0 < u), not_le.mpr h1]
        rw [hgu]
        refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h1] with x hx
        exact smoothRamp_one_of_one_le (mem_Ioi.mp hx).le
  exact contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hderiv u).differentiableAt,
    by simpa only [funext fun u ↦ (hderiv u).deriv] using hg_cont⟩

private lemma globalForwardODESol_of_bounded {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {M : ℝ} (hM : 0 < M) (hb : ∀ p, ‖V p‖ ≤ M) (p : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, _root_.ODE.IsGlobalForwardODESol V Set.univ p x ∧
      ∀ y : ℝ → ℝ × ℝ, _root_.ODE.IsGlobalForwardODESol V Set.univ p y → EqOn y x (Ici 0) := by
  have hlip := locallyLipschitzOn_of_contDiff hV
  rcases _root_.ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (mem_univ p) with
    hglob | ⟨Tmax, hTmax, x, -, hxIco, -, hexit⟩
  · exact hglob
  · exfalso
    let K : Set (ℝ × ℝ) := closedBall p (M * Tmax + 1)
    have hK : IsCompact K := isCompact_closedBall p (M * Tmax + 1)
    obtain ⟨t₀, ht₀, hno⟩ := hexit K hK (subset_univ K)
    have hxt₀ : x t₀ ∉ K := hno t₀ ⟨le_rfl, ht₀.2⟩
    have hmv : ‖x t₀ - x 0‖ ≤ M * ‖t₀ - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 t₀)
        (f' := fun t ↦ V (x t))
        (fun t ht ↦ (hxIco.hasDerivWithinAt ⟨ht.1, ht.2.trans_lt ht₀.2⟩).mono
          fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₀.2⟩)
        (fun t _ ↦ hb (x t)) (convex_Icc 0 t₀) (left_mem_Icc.mpr ht₀.1)
        (right_mem_Icc.mpr ht₀.1)
    rw [hxIco.apply_zero, sub_zero, Real.norm_of_nonneg ht₀.1] at hmv
    exact hxt₀ (mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact hmv.trans (by nlinarith [ht₀.1, ht₀.2])))

private lemma existsUnique_isTwoSidedODESol_of_bounded {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {M : ℝ} (hM : 0 < M) (hb : ∀ p, ‖V p‖ ≤ M) (p : ℝ × ℝ) :
    ∃! γ : ℝ → ℝ × ℝ, PaperLib.ODE.IsTwoSidedODESol V Set.univ p γ := by
  have hlip := locallyLipschitzOn_of_contDiff hV
  obtain ⟨xf, hxf, -⟩ := globalForwardODESol_of_bounded hV hM hb p
  obtain ⟨xb, hxb, -⟩ := globalForwardODESol_of_bounded hV.neg hM
    (fun q ↦ by simpa using hb q) p
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then xf t else xb (-t)
  have hγ0 : γ 0 = p := by simp [γ, hxf.apply_zero]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hmem : -t ∈ Ioi (0 : ℝ) := neg_pos.mpr ht_neg
      have hd_b : HasDerivAt xb (-V (xb (-t))) (-t) :=
        (hxb.hasDerivWithinAt (mem_Ioi.mpr hmem).le).hasDerivAt (Ici_mem_nhds hmem)
      have hcomp : HasDerivAt (fun s ↦ xb (-s)) (V (xb (-t))) t := by
        simpa [Function.comp_def] using hd_b.scomp t (hasDerivAt_neg t)
      have hev : (fun s ↦ xb (-s)) =ᶠ[𝓝 t] γ := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        simp [γ, not_le.mpr hs]
      simpa [γ, not_le.mpr ht_neg] using hcomp.congr_of_eventuallyEq hev.symm
    · have hd_f : HasDerivWithinAt xf (V p) (Ici 0) 0 := by
        simpa [hxf.apply_zero] using hxf.hasDerivWithinAt le_rfl
      have hd_b : HasDerivWithinAt (fun s ↦ xb (-s)) (V p) (Iic 0) 0 := by
        have h1 : HasDerivWithinAt xb (-V p) (Ici 0) ((-id : ℝ → ℝ) 0) := by
          simpa [hxb.apply_zero] using hxb.hasDerivWithinAt le_rfl
        simpa [Function.comp_def] using
          h1.scomp (0 : ℝ) (hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg
            (fun s hs ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs)))
      have hd_f' : HasDerivWithinAt γ (V p) (Ici 0) 0 :=
        hd_f.congr (fun s hs ↦ by simp [γ, mem_Ici.mp hs]) (by simp [γ, hxf.apply_zero])
      have hd_b' : HasDerivWithinAt γ (V p) (Iic 0) 0 :=
        hd_b.congr (fun s hs ↦ by
          rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hs_neg
          · simp [γ, hxf.apply_zero, hxb.apply_zero]
          · simp [γ, not_le.mpr hs_neg])
          (by have hpb : p = xb 0 := hxb.apply_zero.symm; simp [γ, hxf.apply_zero, hpb])
      simpa [hγ0] using hd_b'.union hd_f'
    · have hd_f : HasDerivAt xf (V (xf t)) t :=
        (hxf.hasDerivWithinAt ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      have hev : xf =ᶠ[𝓝 t] γ := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        simp [γ, (mem_Ioi.mp hs).le]
      simpa [γ, ht_pos.le] using hd_f.congr_of_eventuallyEq hev.symm
  refine ⟨γ, ⟨hγ0, fun _ ↦ mem_univ _, hγ_deriv⟩, fun η hη ↦ ?_⟩
  funext t
  exact PaperLib.ODE.eqOn_univ_of_isTwoSidedODESol hlip hη ⟨hγ0, fun _ ↦ mem_univ _, hγ_deriv⟩
    (mem_univ t)

/-- Every bounded $C^1$ planar vector field admits a global $C^1$ two-sided flow
`Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)` satisfying the group property. -/
theorem exists_complete_flow_of_bounded {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {M : ℝ} (hM : 0 < M) (hb : ∀ p, ‖V p‖ ≤ M) :
    ∃ Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ),
      (∀ p, PaperLib.ODE.IsTwoSidedODESol V Set.univ p (fun t ↦ Φ t p)) ∧
      (∀ s t p, Φ (s + t) p = Φ s (Φ t p)) ∧
      ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2) := by
  let Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := TauCeti.flowOf (I := 𝓘(ℝ, ℝ × ℝ)) V
  have hc : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) V := by
    refine TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ?_
    obtain ⟨γ, hγ, -⟩ := existsUnique_isTwoSidedODESol_of_bounded hV hM hb x
    exact ⟨γ, hγ.apply_zero, fun t ↦ (hγ.hasDerivAt t).hasFDerivAt.hasMFDerivAt⟩
  have hv_m : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun y : ℝ × ℝ ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hV
  refine ⟨Φ, fun p ↦ ⟨TauCeti.flowOf_zero _ p, fun _ ↦ mem_univ _,
    fun t ↦ _root_.ODE.hasDerivAt_flowOf hV (hc.mem_flowDomain t p)⟩, fun s t p ↦ ?_, ?_⟩
  · rw [add_comm s t]
    exact (TauCeti.flowOf_add hv_m (hc.mem_flowDomain t p)
      (hc.mem_flowDomain s (Φ t p))).2.symm
  · have hcmd := TauCeti.contMDiffOn_flowOf le_rfl hv_m
    have huniv : TauCeti.flowDomain (I := 𝓘(ℝ, ℝ × ℝ)) V = Set.univ :=
      eq_univ_iff_forall.mpr fun q ↦ hc.mem_flowDomain q.1 q.2
    rw [huniv] at hcmd
    rw [contDiff_iff_contDiffAt]
    intro x
    have hx := (hcmd x (mem_univ x)).contMDiffAt (by simp)
    rw [contMDiffAt_iff] at hx
    simpa [contDiffWithinAt_univ] using hx.2

/-- The global time-rescaled flow `(t, p) ↦ rescaledFlow F t p` is jointly $C^1$ on
`ℝ × (ℝ × ℝ)`. -/
theorem rescaledFlow_contDiff {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ rescaledFlow F q.1 q.2) := by
  have hc := isComplete_rescaledField hF
  have hv_m : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun y : ℝ × ℝ ↦ (⟨y, rescaledField F y⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (rescaledField_contDiff hF)
  have hcmd := TauCeti.contMDiffOn_flowOf le_rfl hv_m
  have huniv : TauCeti.flowDomain (I := 𝓘(ℝ, ℝ × ℝ)) (rescaledField F) = Set.univ :=
    eq_univ_iff_forall.mpr fun q ↦ hc.mem_flowDomain q.1 q.2
  rw [huniv] at hcmd
  rw [contDiff_iff_contDiffAt]
  intro x
  have hx := (hcmd x (mem_univ x)).contMDiffAt (by simp)
  rw [contMDiffAt_iff] at hx
  simpa [rescaledFlow, contDiffWithinAt_univ] using hx.2

end PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow
