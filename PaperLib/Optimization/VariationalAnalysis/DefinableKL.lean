/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
public import PaperLib.Optimization.VariationalAnalysis.DefinableEReal

import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import PaperLib.Analysis.AnalyticOMinimality.PowerFieldQE
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational

/-!
# O-Minimal Definable Kurdyka–Łojasiewicz Theorem

This module proves the nonsmooth o-minimal Kurdyka–Łojasiewicz (`KL`) inequalities under standard
Lean axioms for functionals `φ : (Fin n → ℝ) → EReal` definable in an arbitrary geometric
o-minimal structure `D : Real.OMinimalStructure`
(`VariationalAnalysis.OMinimalDefinable.IsDefinableEReal`):

1. **General Nonsmooth O-Minimal Kurdyka–Łojasiewicz Theorem** (Bolte–Daniilidis–Lewis–Shiota
   2007) for **every** `D : Real.OMinimalStructure` — including non-polynomially-bounded
   expansions of `Real.expFunctionFamily` such as $\mathbb{R}_{\exp}$ and
   $\mathbb{R}_{\mathrm{an},\exp}$ — via piecewise `C¹` / strict monotonicity regularity of
   definable Skolem curves and an arc-length integral desingularizer.
2. **Polynomially Bounded Power-Profile KL Theorem**: for any polynomially bounded
   `D : Real.OMinimalStructure` (`D.IsPolynomiallyBounded`, e.g. $\mathbb{R}_{\mathrm{alg}}$,
   $\mathbb{R}_{\mathrm{an}}$, or $\mathbb{R}_{\mathrm{an}}^K$), every `IsDefinableEReal D`
   functional satisfies the local subdifferential KL inequality with a power desingularizing profile
   `TauCeti.lojasiewiczProfile c θ` (`c > 0`, `θ ∈ [0, 1)`).
3. **Non-vacuity and sharpness witnesses**: compact-box logarithmic definability in
   $\mathbb{R}_{\mathrm{an}}$, an irrational-exponent non-semialgebraic witness in
   $\mathbb{R}_{\mathrm{an}}^{\mathbb{R}}$, general exponential/logarithmic separation in any
   o-minimal expansion of `Real.expFunctionFamily`, and failure of `IsDefinableEReal D` for
   `charIndicator ℤ` in every o-minimal structure.

## Main declarations

Inside `VariationalAnalysis.OMinimalDefinable`:

- `exists_subdiffKL_of_isDefinableEReal`, `hasLocalSubdiffKLAt_of_isDefinableEReal`,
  `isSubdiffKLFun_of_isDefinableEReal`, `isSubdiffKLFun_of_isDefinableEReal_comp`.
- `exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal`,
  `exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal_comp`.
- `exists_nontrivial_isDefinableEReal_log_compactBox`,
  `exists_nontrivial_isDefinableEReal_analyticPower_not_semialgebraic`,
  `isDefinableEReal_exp_and_log_of_isExpansion_exp`, `exists_nontrivial_not_isDefinableEReal`.

## References

* Fatih Selim Aktas, Christian Kroer, *Strongly Convex Maximization via the Frank-Wolfe
  Algorithm with the Kurdyka-Łojasiewicz Inequality*, arXiv:2505.00221 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set MvPolynomial Real.OMinimalStructure FirstOrder.Language VariationalAnalysis
open scoped Topology NNReal

namespace VariationalAnalysis.OMinimalDefinable

/-! ### 1D O-Minimal Regularity, Desingularizers, and Asymptotics Helpers -/

section OMinimalHelpers

private lemma definableFun_lang_of_fin_one {D : Real.OMinimalStructure} {U : Set (Fin 1 → ℝ)}
    {f : ℝ → ℝ} (hf : D.IsDefinableFun U (fun x ↦ f (x 0))) :
    (Set.univ : Set ℝ).DefinableFun D.lang
      (fun x : Fin 1 → ℝ ↦ by classical exact if x ∈ U then f (x 0) else 0) := by
  classical
  have hdef : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ if x ∈ U then f (x 0) else 0) := by
    have hUc : D.IsDefinable Uᶜ := hf.definable_domain.compl
    have hUeq : U ∪ Uᶜ = Set.univ := union_compl_self U
    rw [← hUeq]
    exact IsDefinableFun.glue hf (IsDefinableFun.const hUc 0)
      (fun x hx ↦ by simp [hx]) (fun x hx ↦ by simp [hx.2])
  rw [Set.DefinableFun]
  have hlang : (Set.univ : Set ℝ).Definable D.lang
      {z : Fin 2 → ℝ | z (Fin.last 1) = if Fin.init z ∈ U then f (Fin.init z 0) else 0} :=
    definable_lang_iff.mpr (hdef.of_eq (by ext z; simp))
  let σ : Fin 2 → Option (Fin 1) := ![some 0, none]
  convert hlang.preimage_comp σ using 1
  ext w
  have h0 : (fun i : Fin 1 ↦ w (σ i.castSucc)) = (fun i ↦ w (some i)) := by
    ext i; fin_cases i; rfl
  change ((if (fun i ↦ w (some i)) ∈ U then f (w (some 0)) else 0) = w none) ↔
    (w (σ (Fin.last 1)) = if Fin.init (w ∘ σ) ∈ U then f (Fin.init (w ∘ σ) 0) else 0)
  have hinit : Fin.init (w ∘ σ) = fun i ↦ w (some i) := h0
  rw [hinit]
  change ((if (fun i ↦ w (some i)) ∈ U then f (w (some 0)) else 0) = w none) ↔
    (w none = if (fun i ↦ w (some i)) ∈ U then f (w (some 0)) else 0)
  exact eq_comm

private lemma exists_contDiffAt_one_strictMonoRegime_Ioo {D : Real.OMinimalStructure}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    ∃ δ ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Ioo 0 δ, ContDiffAt ℝ 1 f t) ∧
      Set.HasStrictMonotonicityRegimeOn f (Set.Ioo 0 δ) := by
  classical
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  have hE_fin : {t : ℝ | ![t] ∈ U₀ ∧ ¬ ContDiffAt ℝ 1 f t}.Finite :=
    finite_not_contDiffAt_one_of_isDefinableFun hU₀_open hf
  let g : ℝ → ℝ := fun t ↦ if ![t] ∈ U₀ then f t else 0
  have hg_lang : D.lang.IsDefinable₁On Set.univ g (Set.Ioo 0 δ₀) := by
    have hmap : D.lang.IsDefinable₁Map Set.univ g :=
      isDefinable₁Map_iff_definableFun_fin_one.mpr <| by
        convert definableFun_lang_of_fin_one hf using 1
        ext x
        have hx : ![x 0] = x := by ext i; fin_cases i; rfl
        simp only [g, U₀, mem_ofPred_eq, hx]
        split_ifs <;> simp
    exact (isDefinable₁On_univ.mpr hmap).mono (definable₁_Ioo (mem_univ 0) (mem_univ δ₀))
      (subset_univ _)
  obtain ⟨k, c, hc_mono, hc0, hclast, _, hcells⟩ :=
    exists_strictMono_partition_Ioo_of_isDefinable₁On hδ₀ hg_lang
  let c₁ : ℝ := c (Fin.succ 0)
  have hc₁_pos : 0 < c₁ := by
    have hlt := hc_mono (Fin.castSucc_lt_succ (i := (0 : Fin (k + 1))))
    rwa [Fin.castSucc_zero, hc0] at hlt
  have hc₁_le : c₁ ≤ δ₀ := hclast ▸ hc_mono.monotone (Fin.le_last (Fin.succ 0))
  have hg_reg : Set.HasStrictMonotonicityRegimeOn f (Set.Ioo 0 c₁) := by
    have hr := (hcells 0).2
    rw [Fin.castSucc_zero, hc0] at hr
    exact hr.congr fun t ht ↦ ite_eq_left ⟨ht.1, ht.2.trans_le hc₁_le⟩
  let E_set : Finset ℝ := hE_fin.toFinset
  let δ : ℝ := if h : E_set.Nonempty then min (c₁ / 2) (E_set.min' h) else c₁ / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with h
    · exact lt_min (half_pos hc₁_pos) (hE_fin.mem_toFinset.1 (E_set.min'_mem h)).1.1
    · exact half_pos hc₁_pos
  have hδ_lt_c₁ : δ < c₁ := by
    dsimp [δ]; split_ifs
    · exact (min_le_left _ _).trans_lt (half_lt_self hc₁_pos)
    · exact half_lt_self hc₁_pos
  refine ⟨δ, ⟨hδ_pos, hδ_lt_c₁.trans_le hc₁_le⟩, fun t ht ↦ ?_,
    hg_reg.mono (Ioo_subset_Ioo_right hδ_lt_c₁.le)⟩
  by_contra hnc
  have htE : t ∈ E_set := hE_fin.mem_toFinset.2 ⟨⟨ht.1, ht.2.trans (hδ_lt_c₁.trans_le hc₁_le)⟩, hnc⟩
  have hne : E_set.Nonempty := ⟨t, htE⟩
  have hle : δ ≤ t := by
    simp only [δ, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (E_set.min'_le t htE)
  linarith [ht.2]

private lemma deriv_nonneg_of_strictMonoOn {f : ℝ → ℝ} {a b t : ℝ}
    (hmono : StrictMonoOn f (Set.Ioo a b)) (ht : t ∈ Set.Ioo a b)
    (hd : DifferentiableAt ℝ f t) : 0 ≤ deriv f t := by
  have hlim : Tendsto (slope f t) (𝓝[>] t) (𝓝 (deriv f t)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).mono_left
      (nhdsWithin_mono t fun s (hs : t < s) ↦ ne_of_gt hs)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmono ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1).le) (sub_pos.2 hs.1).le

private lemma deriv_nonpos_of_strictAntiOn {f : ℝ → ℝ} {a b t : ℝ}
    (hanti : StrictAntiOn f (Set.Ioo a b)) (ht : t ∈ Set.Ioo a b)
    (hd : DifferentiableAt ℝ f t) : deriv f t ≤ 0 := by
  have hlim : Tendsto (slope f t) (𝓝[>] t) (𝓝 (deriv f t)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).mono_left
      (nhdsWithin_mono t fun s (hs : t < s) ↦ ne_of_gt hs)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hanti ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1).le) (sub_pos.2 hs.1).le

private lemma isEventuallyDefinableFun_inv {D : Real.OMinimalStructure} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    D.IsEventuallyDefinableFun (fun u ↦ f u⁻¹) := by
  let U : Set (Fin 1 → ℝ) := {u | δ₀⁻¹ < u 0}
  have hU : D.IsDefinable U := IsDefinable.const_lt_coord D δ₀⁻¹ 0
  have hinv : D.IsDefinableMap U (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
    ⟨hU, fun i ↦ by
      fin_cases i
      exact (IsDefinableFun.proj hU 0).inv fun _ hu ↦ ((inv_pos.2 hδ₀).trans hu).ne'⟩
  refine ⟨δ₀⁻¹, hf.comp_map hinv fun _ hu ↦ ?_⟩
  have hpos : (0 : ℝ) < _ := (inv_pos.2 hδ₀).trans hu
  exact ⟨inv_pos.2 hpos, (inv_lt_comm₀ hpos hδ₀).2 hu⟩

private lemma eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f) :
    (∀ᶠ u in atTop, f u = 0) ∨ (∀ᶠ u in atTop, f u ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {t | 0 < t 0 ∧ t 0 < M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hinv_map : D.IsDefinableMap U (fun t : Fin 1 → ℝ ↦ ![(t 0)⁻¹]) :=
    ⟨hU, fun i ↦ by fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne'⟩
  have hf_inv : D.IsDefinableFun U (fun t ↦ f (t 0)⁻¹) :=
    ha.comp_map hinv_map fun _ ht ↦ haM.trans ((lt_inv_comm₀ ht.1 hM).mp ht.2)
  have hZ : D.IsDefinable {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0} :=
    IsDefinable.eq_fun hf_inv (IsDefinableFun.const hU 0)
  obtain ⟨δ, hδ, hsub | hdisj⟩ :=
    hZ.isFiniteUnionOfPointsAndIntervals_fin_one.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  · left
    refine (eventually_gt_atTop δ⁻¹).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := (inv_pos.2 hδ.1).trans hu
    have hmem := hsub ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ.1).2 hu⟩
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, inv_inv] using hmem.2
  · right
    refine (eventually_gt_atTop (max M δ⁻¹)).mono fun u hu h0 ↦ ?_
    have huM : M < u := (le_max_left _ _).trans_lt hu
    have huδ : δ⁻¹ < u := (le_max_right _ _).trans_lt hu
    have hu_pos : 0 < u := hM.trans huM
    exact Set.disjoint_left.1 hdisj ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ.1).2 huδ⟩ (by
      simp only [mem_ofPred_eq, U, Matrix.cons_val_zero, inv_inv]
      exact ⟨⟨inv_pos.2 hu_pos, inv_strictAnti₀ hM huM⟩, h0⟩)

private lemma tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded)
    {f : ℝ → ℝ} (hf : D.IsEventuallyDefinableFun f)
    (hbdd : ∃ M : ℝ, ∀ᶠ u in atTop, |f u| ≤ M) :
    ∃ a > (0 : ℝ), (∀ u > a, DifferentiableAt ℝ f u) ∧
      Tendsto (fun u ↦ u * deriv f u) atTop (𝓝 0) := by
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hf with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hzero
    let a : ℝ := max a₀ 0 + 1
    have hda : ∀ u > a, HasDerivAt f 0 u := fun u hu ↦ by
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact ha₀ v (by rw [mem_Ioi] at hv; dsimp [a] at hv; linarith [le_max_left a₀ 0])
    refine ⟨a, by positivity, fun u hu ↦ (hda u hu).differentiableAt,
      tendsto_const_nhds.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hda u hu).deriv, mul_zero])⟩
  · obtain ⟨a, ha_pos, f', _, hf'_deriv, e, ⟨c, ⟨_, hc_ne, hpow, _, hlog⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hpoly hf hne
    have he_le : e ≤ 0 := by
      by_contra! he_pos
      obtain ⟨M, hM⟩ := hbdd
      have hc_half : 0 < |c| / 2 := half_pos (abs_pos.2 hc_ne)
      have hev1 : ∀ᶠ u in atTop, |c| / 2 < |f u * u ^ (-e)| :=
        hpow.abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.2 hc_ne)))
      have hev2 : ∀ᶠ u in atTop, (|M| + 1) / (|c| / 2) < u ^ e :=
        (tendsto_rpow_atTop he_pos).eventually (eventually_gt_atTop _)
      obtain ⟨u, hu_pos, h1, h2, h3⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (hev1.and (hev2.and hM))).exists
      have hfu : |f u| = |f u * u ^ (-e)| * u ^ e := by
        rw [abs_mul, mul_assoc, abs_of_pos (Real.rpow_pos_of_pos hu_pos (-e)),
          ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hgt : |M| + 1 < |f u| := by
        rw [hfu]
        have hmul := mul_lt_mul'' h1 h2 hc_half.le (by positivity)
        rwa [mul_div_cancel₀ _ hc_half.ne'] at hmul
      linarith [le_abs_self M]
    have hlim_u : Tendsto (fun u ↦ u * f' u) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le he_le with rfl | he_neg
      · have hmul := hlog.mul (by simpa using hpow : Tendsto f atTop (𝓝 c))
        rw [zero_mul] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
      · have hrpow0 : Tendsto (fun u : ℝ ↦ u ^ e) atTop (𝓝 0) := by
          simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 he_neg)
        have hf_lim : Tendsto f atTop (𝓝 0) := by
          have hprod := hpow.mul hrpow0
          rw [mul_zero] at hprod
          refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
          rw [mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, mul_one]
        have hmul := hlog.mul hf_lim
        rw [mul_zero] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
    refine ⟨a, ha_pos, fun u hu ↦ (hf'_deriv u hu).differentiableAt,
      hlim_u.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hf'_deriv u hu).deriv])⟩

private lemma tendsto_mul_deriv_nhdsGT_zero_of_bounded {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {γ : ℝ → ℝ}
    (hγ_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0)))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 δ₀, |γ t| ≤ M) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, (∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨a, ha_pos, hdiff_f, hlim_f⟩ :=
    tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun hpoly
      (isEventuallyDefinableFun_inv hδ₀ hγ_def)
      ⟨M, (eventually_gt_atTop δ₀⁻¹).mono fun u hu ↦
        hM u⁻¹ ⟨inv_pos.2 ((inv_pos.2 hδ₀).trans hu),
          (inv_lt_comm₀ ((inv_pos.2 hδ₀).trans hu) hδ₀).2 hu⟩⟩
  let δ₁ : ℝ := min (δ₀ / 2) (a⁻¹ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos (inv_pos.2 ha_pos))
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_inv : δ₁ < a⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 ha_pos))
  have hchain : ∀ t ∈ Set.Ioo 0 δ₁,
      HasDerivAt γ (deriv (fun u ↦ γ u⁻¹) t⁻¹ * (-(t ^ 2)⁻¹)) t := fun t ht ↦ by
    have hta : a < t⁻¹ := (lt_inv_comm₀ ha_pos ht.1).2 (ht.2.trans hδ₁_inv)
    have h1 : HasDerivAt (fun u ↦ γ u⁻¹) (deriv (fun u ↦ γ u⁻¹) t⁻¹) t⁻¹ :=
      (hdiff_f t⁻¹ hta).hasDerivAt
    have h2 : HasDerivAt Inv.inv (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.1.ne'
    simpa only [Function.comp_def, inv_inv] using h1.comp t h2
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun t ht ↦ (hchain t ht).differentiableAt, ?_⟩
  have hlim_neg : Tendsto (fun t ↦ -(t⁻¹ * deriv (fun u ↦ γ u⁻¹) t⁻¹)) (𝓝[>] 0) (𝓝 (-0)) :=
    (hlim_f.comp tendsto_inv_nhdsGT_zero).neg
  rw [neg_zero] at hlim_neg
  refine hlim_neg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
  rw [(hchain t ht).deriv]
  field_simp [ht.1.ne']

private lemma tendsto_nhdsGT_of_antitoneOn_bddAbove {η₀ : ℝ} (hη₀ : 0 < η₀) {I : ℝ → ℝ}
    (hanti : AntitoneOn I (Set.Ioo 0 η₀)) (hbdd : BddAbove (I '' Set.Ioo 0 η₀)) :
    Tendsto I (𝓝[>] 0) (𝓝 (sSup (I '' Set.Ioo 0 η₀))) := by
  have hne : (I '' Set.Ioo 0 η₀).Nonempty :=
    ⟨I (η₀ / 2), η₀ / 2, ⟨half_pos hη₀, half_lt_self hη₀⟩, rfl⟩
  refine tendsto_order.2 ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩
  · have hnot : m ∉ upperBounds (I '' Set.Ioo 0 η₀) :=
      fun hub ↦ lt_irrefl _ (hm.trans_le (csSup_le hne hub))
    simp only [upperBounds, mem_ofPred_eq, not_forall, mem_image] at hnot
    rcases hnot with ⟨_, ⟨t₀, ht₀, rfl⟩, hnotle⟩
    filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
    exact (lt_of_not_ge hnotle).trans_le (hanti ⟨ht.1, ht.2.trans ht₀.2⟩ ht₀ ht.2.le)
  · filter_upwards [Ioo_mem_nhdsGT hη₀] with t ht
    exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hu

end OMinimalHelpers

/-! ### General and Polynomially Bounded O-Minimal KL Theorems -/

section MainTheorems

private lemma shift_satisfiesSubdiffKLOn_iff {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {U : Set (Fin n → ℝ)} {c_star η : ℝ} {ψ : ℝ → ℝ} :
    SatisfiesSubdiffKLOn (fun x ↦ φ x + ((-c_star : ℝ) : EReal)) U 0 η ψ ↔
      SatisfiesSubdiffKLOn φ U c_star η ψ := by
  have hsubdiff (x : Fin n → ℝ) :
      limitingSubdiff (fun y ↦ φ y + ((-c_star : ℝ) : EReal)) x = limitingSubdiff φ x := by
    ext ξ; rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
      fderiv_const_apply, sub_zero]
  have hbot_iff (x : Fin n → ℝ) : φ x + ((-c_star : ℝ) : EReal) ≠ ⊥ ↔ φ x ≠ ⊥ := by
    induction φ x <;> simp
  have htop_iff (x : Fin n → ℝ) : φ x + ((-c_star : ℝ) : EReal) ≠ ⊤ ↔ φ x ≠ ⊤ := by
    induction φ x <;> simp
  have htoReal (x : Fin n → ℝ) (hb : φ x ≠ ⊥) (ht : φ x ≠ ⊤) :
      (φ x + ((-c_star : ℝ) : EReal)).toReal = (φ x).toReal - c_star := by
    conv_lhs => rw [← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.toReal_coe]
    ring
  simp only [satisfiesSubdiffKLOn_iff, hsubdiff, hbot_iff, htop_iff, zero_add, sub_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    forall_congr' fun hb ↦ forall_congr' fun ht ↦ ?_
  rw [htoReal x hb ht, show ((φ x).toReal - c_star ∈ Set.Ioo 0 η) ↔
    (φ x).toReal ∈ Set.Ioo c_star (c_star + η) from
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]

private lemma frechet_curve_deriv_lower_bound {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {δ₀ : ℝ} {g : ℝ → ℝ} {γ : ℝ → Fin n → ℝ} {v : ℝ → (Fin n → ℝ) →L[ℝ] ℝ}
    (hφγ : ∀ r ∈ Set.Ioo 0 δ₀, φ (γ r) = (r : EReal))
    (hξ_mem : ∀ r ∈ Set.Ioo 0 δ₀, v r ∈ frechetSubdiff φ (γ r))
    (hnorm_le : ∀ r ∈ Set.Ioo 0 δ₀, ‖v r‖ ≤ 2 * g r + r)
    {t : ℝ} (ht₀ : t ∈ Set.Ioo 0 δ₀) (hγ_diff : DifferentiableAt ℝ γ t) :
    1 ≤ (2 * g t + t) * ‖deriv γ t‖ := by
  have h1_le : 1 ≤ v t (deriv γ t) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ξ := v t
    let ε' : ℝ := ε / (‖deriv γ t‖ + 1)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    have hev1 : ∀ᶠ r in 𝓝 t,
        (((t + ξ (γ r - γ t) - ε' * ‖γ r - γ t‖ : ℝ) : EReal) ≤ φ (γ r)) := by
      have hsub' := (hξ_mem t ht₀).2.2 ε' hε'
      rw [hφγ t ht₀, EReal.toReal_coe] at hsub'
      exact hγ_diff.continuousAt.eventually hsub'
    have hev2 : ∀ᶠ r in 𝓝[<] t, 1 ≤ ξ (slope γ t r) + ε' * ‖slope γ t r‖ := by
      filter_upwards [nhdsWithin_le_nhds hev1,
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀),
        self_mem_nhdsWithin] with r hr1 hr2 hrt
      rw [hφγ r hr2, EReal.coe_le_coe_iff] at hr1
      have htr : 0 < t - r := sub_pos.2 hrt
      have hsub_ineq : t - r ≤ ξ (γ t - γ r) + ε' * ‖γ t - γ r‖ := by
        have hneg : ξ (γ r - γ t) = -ξ (γ t - γ r) := by rw [← map_neg, neg_sub]
        rw [hneg, norm_sub_rev] at hr1; linarith
      have hdiv := div_le_div_of_nonneg_right hsub_ineq htr.le
      rw [div_self htr.ne', add_div] at hdiv
      have hsl : slope γ t r = (t - r)⁻¹ • (γ t - γ r) := by
        rw [slope_def_module, ← neg_sub t r, inv_neg, neg_smul, ← smul_neg, neg_sub]
      have h1 : ξ (γ t - γ r) / (t - r) = ξ (slope γ t r) := by
        rw [hsl, map_smul, smul_eq_mul, div_eq_inv_mul]
      have h2 : ε' * ‖γ t - γ r‖ / (t - r) = ε' * ‖slope γ t r‖ := by
        rw [hsl, norm_smul, Real.norm_of_nonneg (inv_pos.2 htr).le]; ring
      rwa [h1, h2] at hdiv
    have hslope_lim : Tendsto (slope γ t) (𝓝[<] t) (𝓝 (deriv γ t)) :=
      (hasDerivAt_iff_tendsto_slope.1 hγ_diff.hasDerivAt).mono_left
        (nhdsWithin_mono t fun r (hr : r < t) ↦ ne_of_lt hr)
    have hlim_le : 1 ≤ ξ (deriv γ t) + ε' * ‖deriv γ t‖ :=
      ge_of_tendsto (((ξ.continuous.tendsto _).comp hslope_lim).add
        (tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp hslope_lim))) hev2
    have hε'_bound : ε' * ‖deriv γ t‖ ≤ ε := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (deriv γ t)]
    linarith
  calc 1 ≤ v t (deriv γ t) := h1_le
    _ ≤ ‖v t (deriv γ t)‖ := Real.le_norm_self _
    _ ≤ ‖v t‖ * ‖deriv γ t‖ := (v t).le_opNorm _
    _ ≤ (2 * g t + t) * ‖deriv γ t‖ := mul_le_mul_of_nonneg_right (hnorm_le t ht₀) (norm_nonneg _)

private lemma integral_abs_deriv_le_two_of_monotoneRegime {f : ℝ → ℝ} {a b ε η₀ x₀i : ℝ}
    (hε0 : a < ε) (hεη : ε ≤ η₀) (hηb : η₀ < b)
    (hc1 : ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 1 f t)
    (hreg : Set.HasStrictMonotonicityRegimeOn f (Set.Ioo a b))
    (hbdd : ∀ t ∈ Set.Ioo a b, |f t - x₀i| ≤ 1) :
    ∫ t in ε..η₀, |deriv f t| ≤ 2 := by
  have hsub : Set.Icc ε η₀ ⊆ Set.Ioo a b := fun t ht ↦ ⟨hε0.trans_le ht.1, ht.2.trans_lt hηb⟩
  have hdiff : ∀ t ∈ Set.Icc ε η₀, DifferentiableAt ℝ f t := fun t ht ↦
    (hc1 t (hsub ht)).differentiableAt one_ne_zero
  have hcont_deriv : ContinuousOn (deriv f) (Set.Icc ε η₀) :=
    (ContDiffOn.continuousOn_deriv_of_isOpen (fun t ht ↦ (hc1 t ht).contDiffWithinAt)
      isOpen_Ioo le_rfl).mono hsub
  have hint_deriv : IntervalIntegrable (deriv f) MeasureTheory.volume ε η₀ :=
    hcont_deriv.intervalIntegrable_of_Icc hεη
  have hftc : ∫ t in ε..η₀, deriv f t = f η₀ - f ε :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hdiff t (by simpa [hεη] using ht)).hasDerivAt) hint_deriv
  have hdiff_bound : |f η₀ - f ε| ≤ 2 := by
    have h1 := hbdd η₀ ⟨hε0.trans_le hεη, hηb⟩
    have h2 := hbdd ε ⟨hε0, hεη.trans_lt hηb⟩
    linarith [abs_sub_le (f η₀) x₀i (f ε), abs_sub_comm x₀i (f ε)]
  rcases hreg with ⟨c, hc⟩ | hmono | hanti
  · have hzero : ∀ t ∈ Set.Icc ε η₀, |deriv f t| = 0 := fun t ht ↦ by
      have h0 : deriv f t = 0 := by
        refine HasDerivAt.deriv ((hasDerivAt_const t c).congr_of_eventuallyEq ?_)
        filter_upwards [isOpen_Ioo.mem_nhds (hsub ht)] with s hs using hc s hs
      simp [h0]
    rw [intervalIntegral.integral_congr (fun t ht ↦ hzero t (by simpa [hεη] using ht))]
    simp
  · have hcongr : Set.EqOn (fun t ↦ |deriv f t|) (deriv f) (Set.Icc ε η₀) := fun t ht ↦
      abs_of_nonneg (deriv_nonneg_of_strictMonoOn hmono (hsub ht) (hdiff t ht))
    rw [intervalIntegral.integral_congr (fun t ht ↦ hcongr (by simpa [hεη] using ht)), hftc]
    exact (le_abs_self _).trans hdiff_bound
  · have hcongr : Set.EqOn (fun t ↦ |deriv f t|) (fun t ↦ -deriv f t) (Set.Icc ε η₀) := fun t ht ↦
      abs_of_nonpos (deriv_nonpos_of_strictAntiOn hanti (hsub ht) (hdiff t ht))
    rw [intervalIntegral.integral_congr (fun t ht ↦ hcongr (by simpa [hεη] using ht)),
      intervalIntegral.integral_neg, hftc]
    linarith [neg_le_abs (f η₀ - f ε)]

private lemma exists_subdiff_kl_of_zero_general {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ ψ : ℝ → ℝ, SatisfiesSubdiffKLOn φ U 0 η ψ := by
  rcases exists_skolem_subdiff_curve_of_isDefinableEReal hφ x₀ with
    ⟨η, _, hsat⟩ | ⟨δ₀, g, γ, v, hδ₀, hg_def, hγ_def, hcurve_prop, hlim_approx⟩
  · exact ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
      η, hsat.1.eta_pos, TauCeti.lojasiewiczProfile 1 0, hsat⟩
  · obtain ⟨δg, hδg_mem, hg_c1, hg_reg⟩ := exists_contDiffAt_one_strictMonoRegime_Ioo hδ₀ hg_def
    have hγ_coord : ∀ i : Fin n, ∃ δi ∈ Set.Ioo 0 δ₀,
        (∀ t ∈ Set.Ioo 0 δi, ContDiffAt ℝ 1 (fun r ↦ γ r i) t) ∧
        Set.HasStrictMonotonicityRegimeOn (fun r ↦ γ r i) (Set.Ioo 0 δi) :=
      fun i ↦ exists_contDiffAt_one_strictMonoRegime_Ioo hδ₀ (hγ_def i)
    choose δc hδc_mem hδc_c1 hδc_reg using hγ_coord
    let δ₁ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
      then min δg (Finset.univ.inf' h δc) else δg
    have hδ₁_pos : 0 < δ₁ := by
      dsimp [δ₁]; split_ifs with h
      · exact lt_min hδg_mem.1 ((Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1)
      · exact hδg_mem.1
    have hδ₁_le_g : δ₁ ≤ δg := by
      dsimp [δ₁]; split_ifs with h <;> [exact min_le_left _ _; exact le_rfl]
    have hδ₁_le_c : ∀ i : Fin n, δ₁ ≤ δc i := fun i ↦ by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [δ₁, hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le δc (Finset.mem_univ i))
    have hδ₁_lt : δ₁ < δ₀ := hδ₁_le_g.trans_lt hδg_mem.2
    have hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₁,
        1 ≤ (2 * g t + t) * (∑ i : Fin n, |deriv (fun r ↦ γ r i) t|) := fun t ht ↦ by
      have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₁_lt⟩
      have hγ_diff : DifferentiableAt ℝ γ t := differentiableAt_pi.2 fun i ↦
        (hδc_c1 i t ⟨ht.1, ht.2.trans_le (hδ₁_le_c i)⟩).differentiableAt one_ne_zero
      have hlb := frechet_curve_deriv_lower_bound
        (fun r hr ↦ (hcurve_prop r hr).2.2.1) (fun r hr ↦ (hcurve_prop r hr).2.2.2.1)
        (fun r hr ↦ (hcurve_prop r hr).2.2.2.2) ht₀ hγ_diff
      have hnorm_sum : ‖deriv γ t‖ ≤ ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := by
        have hpi : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
          (hasDerivAt_pi.2 fun i ↦
            (hδc_c1 i t ⟨ht.1, ht.2.trans_le (hδ₁_le_c i)⟩).differentiableAt one_ne_zero
              |>.hasDerivAt).deriv
        rw [hpi]
        exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun i ↦
          by simpa [Real.norm_eq_abs] using
            Finset.single_le_sum (f := fun j ↦ |deriv (fun r ↦ γ r j) t|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact hlb.trans
        (mul_le_mul_of_nonneg_left hnorm_sum (by linarith [(hcurve_prop t ht₀).1, ht.1]))
    have hint_γ_i : ∀ (ε η₀ : ℝ), 0 < ε → ε ≤ η₀ → η₀ < δ₁ → ∀ i : Fin n,
        IntervalIntegrable (fun t ↦ |deriv (fun r ↦ γ r i) t|) MeasureTheory.volume ε η₀ :=
      fun ε η₀ hε0 hεη hη₁ i ↦ by
        have hcont_i : ContinuousOn (deriv (fun r ↦ γ r i)) (Set.Ioo 0 (δc i)) :=
          ContDiffOn.continuousOn_deriv_of_isOpen (fun t ht ↦ (hδc_c1 i t ht).contDiffWithinAt)
            isOpen_Ioo le_rfl
        have hsub_i : Set.Icc ε η₀ ⊆ Set.Ioo 0 (δc i) := fun t ht ↦
          ⟨hε0.trans_le ht.1, ht.2.trans_lt (hη₁.trans_le (hδ₁_le_c i))⟩
        exact (hcont_i.abs.mono hsub_i).intervalIntegrable_of_Icc hεη
    have hint_γ_sum : ∀ ε η₀ : ℝ, 0 < ε → ε ≤ η₀ → η₀ < δ₁ →
        ∫ t in ε..η₀, (∑ i : Fin n, |deriv (fun r ↦ γ r i) t|) ≤ 2 * (n : ℝ) := by
      intro ε η₀ hε0 hεη hη₁
      have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          IntervalIntegrable (fun t ↦ |deriv (fun r ↦ γ r i) t|) MeasureTheory.volume ε η₀ :=
        fun i _ ↦ hint_γ_i ε η₀ hε0 hεη hη₁ i
      rw [intervalIntegral.integral_finsetSum hint_i]
      calc ∑ i : Fin n, ∫ t in ε..η₀, |deriv (fun r ↦ γ r i) t|
          ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦
              integral_abs_deriv_le_two_of_monotoneRegime hε0 hεη
                (hη₁.trans_le (hδ₁_le_c i)) (hδc_c1 i) (hδc_reg i) fun t ht ↦ by
                  have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans (hδc_mem i).2⟩
                  simpa [Real.dist_eq] using
                    (dist_pi_le_iff zero_le_one).1 (hcurve_prop t ht₀).2.1 i
        _ = 2 * (n : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    let U₁ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₁}
    have hU₁ : D.IsDefinable U₁ :=
      (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₁)
    have hSle : D.IsDefinable {u : Fin 1 → ℝ | u ∈ U₁ ∧ g (u 0) ≤ u 0} :=
      IsDefinable.le_fun (hg_def.mono hU₁ fun _ hu ↦ ⟨hu.1, hu.2.trans hδ₁_lt⟩)
        (IsDefinableFun.proj hU₁ 0)
    obtain ⟨δ₂, hδ₂, hSle_sub | hSle_disj⟩ :=
      hSle.isFiniteUnionOfPointsAndIntervals_fin_one.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
    · exfalso
      have hδ₂_pos : 0 < δ₂ := hδ₂.1
      let η₀ : ℝ := min δ₁ δ₂ / 2
      have hη₀_pos : 0 < η₀ := half_pos (lt_min hδ₁_pos hδ₂_pos)
      have hη₀_lt₁ : η₀ < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
      have hη₀_lt₂ : η₀ < δ₂ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
      let ε : ℝ := η₀ * Real.exp (-(3 * (2 * (n : ℝ) + 1)))
      have hε_pos : 0 < ε := mul_pos hη₀_pos (Real.exp_pos _)
      have hε_lt : ε < η₀ := mul_lt_of_lt_one_right hη₀_pos
        (Real.exp_lt_one_iff.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      have hle_id : ∀ t ∈ Set.Icc ε η₀, g t ≤ t := fun t ht ↦
        (hSle_sub ⟨hε_pos.trans_le ht.1, ht.2.trans_lt hη₀_lt₂⟩).2
      have hi_inv : IntervalIntegrable (fun t ↦ (3 : ℝ)⁻¹ * t⁻¹) MeasureTheory.volume ε η₀ :=
        (continuousOn_const.mul (continuousOn_id.inv₀ fun t (ht : t ∈ Set.Icc ε η₀) ↦
          (hε_pos.trans_le ht.1).ne')).intervalIntegrable_of_Icc hε_lt.le
      have hi_sum : IntervalIntegrable (fun t ↦ ∑ i : Fin n, |deriv (fun r ↦ γ r i) t|)
          MeasureTheory.volume ε η₀ := by
        have hsum_int : IntervalIntegrable (∑ i : Fin n, fun t ↦ |deriv (fun r ↦ γ r i) t|)
            MeasureTheory.volume ε η₀ :=
          IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_γ_i ε η₀ hε_pos hε_lt.le hη₀_lt₁ i
        convert hsum_int using 1
        ext t; rw [Finset.sum_apply]
      have hmono_int : ∫ t in ε..η₀, (3 : ℝ)⁻¹ * t⁻¹ ≤
          ∫ t in ε..η₀, ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := by
        refine intervalIntegral.integral_mono_on hε_lt.le hi_inv hi_sum fun t ht ↦ ?_
        have ht_pos : 0 < t := hε_pos.trans_le ht.1
        have ht₁ : t ∈ Set.Ioo 0 δ₁ := ⟨ht_pos, ht.2.trans_lt hη₀_lt₁⟩
        have h1 := hcurve_ineq t ht₁
        have h3t : 2 * g t + t ≤ 3 * t := by linarith [hle_id t ht]
        have h2 : 1 ≤ (3 * t) * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| :=
          h1.trans (mul_le_mul_of_nonneg_right h3t (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        calc (3 : ℝ)⁻¹ * t⁻¹ = (3 * t)⁻¹ * 1 := by ring
          _ ≤ (3 * t)⁻¹ * ((3 * t) * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t|) :=
              mul_le_mul_of_nonneg_left h2 (inv_pos.2 (mul_pos three_pos ht_pos)).le
          _ = ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := by field_simp [ht_pos.ne']
      have hlog_calc : ∫ t in ε..η₀, (3 : ℝ)⁻¹ * t⁻¹ = 2 * (n : ℝ) + 1 := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε_pos hη₀_pos,
          Real.log_div hη₀_pos.ne' hε_pos.ne']
        have hlog_eq : Real.log η₀ - Real.log ε = 3 * (2 * (n : ℝ) + 1) := by
          dsimp [ε]
          rw [Real.log_mul hη₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        rw [hlog_eq]; ring
      linarith [hint_γ_sum ε η₀ hε_pos hε_lt.le hη₀_lt₁]
    · have hδ₂_pos : 0 < δ₂ := hδ₂.1
      let δ₃ : ℝ := min δ₁ δ₂
      have hδ₃_pos : 0 < δ₃ := lt_min hδ₁_pos hδ₂_pos
      have hδ₃_le₁ : δ₃ ≤ δ₁ := min_le_left _ _
      have hgt_id : ∀ t ∈ Set.Ioo 0 δ₃, t < g t := fun t ht ↦ by
        by_contra! hle
        exact Set.disjoint_left.1 hSle_disj ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
          ⟨⟨ht.1, ht.2.trans_le hδ₃_le₁⟩, hle⟩
      let η₀ : ℝ := δ₃ / 2
      have hη₀_pos : 0 < η₀ := half_pos hδ₃_pos
      have hη₀_lt : η₀ < δ₁ := (half_lt_self hδ₃_pos).trans_le hδ₃_le₁
      have hg_reg₃ : Set.HasStrictMonotonicityRegimeOn g (Set.Ioo 0 δ₃) :=
        hg_reg.mono (Ioo_subset_Ioo_right (hδ₃_le₁.trans hδ₁_le_g))
      have h_of_lower : ∀ c₀ > (0 : ℝ), (∀ t ∈ Set.Ioo 0 η₀, c₀ ≤ g t) →
          ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ ψ : ℝ → ℝ, SatisfiesSubdiffKLOn φ U 0 η ψ := by
        intro c₀ hc₀_pos hc₀_lb
        refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity), η₀, hη₀_pos,
          TauCeti.lojasiewiczProfile c₀⁻¹ 0,
          TauCeti.isDesingularizingOn_lojasiewiczProfile hη₀_pos (inv_pos.2 hc₀_pos)
            ⟨le_rfl, zero_lt_one⟩,
          fun x hx hbot htop hval ξ hξ ↦ ?_⟩
        rw [zero_add] at hval
        obtain ⟨u, η_seq, _, hφu, hη_lim, hseq⟩ :=
          hlim_approx x hx hbot htop ⟨hval.1, hval.2.trans (hη₀_lt.trans hδ₁_lt)⟩ ξ hξ
        have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 η₀ :=
          hφu.eventually (isOpen_Ioo.mem_nhds hval)
        have hseq_le : ∀ᶠ k in atTop, c₀ ≤ ‖η_seq k‖ := by
          filter_upwards [hseq, hval_ev] with k hk hk_val
          exact (hc₀_lb _ hk_val).trans hk.2
        have hξ_lb : c₀ ≤ ‖ξ‖ :=
          ge_of_tendsto ((continuous_norm.tendsto ξ).comp hη_lim) hseq_le
        rw [sub_zero, TauCeti.deriv_lojasiewiczProfile zero_lt_one hval.1, neg_zero,
          Real.rpow_zero, mul_one]
        calc (1 : ℝ) = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀_pos.ne').symm
          _ ≤ c₀⁻¹ * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ_lb (inv_pos.2 hc₀_pos).le
      rcases hg_reg₃ with ⟨c, hc⟩ | hg_mono | hg_anti
      · have ht₀ : η₀ ∈ Set.Ioo 0 δ₃ := ⟨hη₀_pos, half_lt_self hδ₃_pos⟩
        have hc_pos : 0 < c := (hη₀_pos.trans (hgt_id η₀ ht₀)).trans_eq (hc η₀ ht₀)
        exact h_of_lower c hc_pos fun t ht ↦ (hc t ⟨ht.1, ht.2.trans (half_lt_self hδ₃_pos)⟩).ge
      · let I : ℝ → ℝ := fun s ↦ ∫ t in s..η₀, (g t)⁻¹
        have hg_pos : ∀ t ∈ Set.Ioo 0 δ₃, 0 < g t := fun t ht ↦ ht.1.trans (hgt_id t ht)
        have hg_cont : ContinuousOn (fun t ↦ (g t)⁻¹) (Set.Ioo 0 δ₃) := fun t ht ↦
          (((hg_c1 t ⟨ht.1, ht.2.trans_le (hδ₃_le₁.trans hδ₁_le_g)⟩).continuousAt).inv₀
            (hg_pos t ht).ne').continuousWithinAt
        have hI_anti : AntitoneOn I (Set.Ioo 0 η₀) := fun ε₁ hε₁ ε₂ hε₂ hle ↦ by
          dsimp [I]
          have hsub₁₂ : Set.Icc ε₁ ε₂ ⊆ Set.Ioo 0 δ₃ := fun t ht ↦
            ⟨hε₁.1.trans_le ht.1, ht.2.trans_lt (hε₂.2.trans (half_lt_self hδ₃_pos))⟩
          have hsub₂η : Set.Icc ε₂ η₀ ⊆ Set.Ioo 0 δ₃ := fun t ht ↦
            ⟨hε₂.1.trans_le ht.1, ht.2.trans_lt (half_lt_self hδ₃_pos)⟩
          have hi₁₂ : IntervalIntegrable (fun t ↦ (g t)⁻¹) MeasureTheory.volume ε₁ ε₂ :=
            (hg_cont.mono hsub₁₂).intervalIntegrable_of_Icc hle
          have hi₂η : IntervalIntegrable (fun t ↦ (g t)⁻¹) MeasureTheory.volume ε₂ η₀ :=
            (hg_cont.mono hsub₂η).intervalIntegrable_of_Icc hε₂.2.le
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁₂ hi₂η
          have hnn : 0 ≤ ∫ t in ε₁..ε₂, (g t)⁻¹ :=
            intervalIntegral.integral_nonneg hle fun t ht ↦
              (inv_pos.2 (hg_pos t (hsub₁₂ ht))).le
          linarith
        have hI_bdd : BddAbove (I '' Set.Ioo 0 η₀) := by
          refine ⟨6 * (n : ℝ), ?_⟩
          rintro _ ⟨ε, hε, rfl⟩
          have hsub_εη : Set.Icc ε η₀ ⊆ Set.Ioo 0 δ₃ := fun t ht ↦
            ⟨hε.1.trans_le ht.1, ht.2.trans_lt (half_lt_self hδ₃_pos)⟩
          have hi_inv : IntervalIntegrable (fun t ↦ (g t)⁻¹) MeasureTheory.volume ε η₀ :=
            (hg_cont.mono hsub_εη).intervalIntegrable_of_Icc hε.2.le
          have hi_sum : IntervalIntegrable (fun t ↦ 3 * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t|)
              MeasureTheory.volume ε η₀ := by
            have hsum_int : IntervalIntegrable (fun t ↦ ∑ i : Fin n, |deriv (fun r ↦ γ r i) t|)
                MeasureTheory.volume ε η₀ := by
              have hsum' := IntervalIntegrable.sum Finset.univ fun i _ ↦
                hint_γ_i ε η₀ hε.1 hε.2.le hη₀_lt i
              convert hsum' using 1
              ext t; rw [Finset.sum_apply]
            exact hsum_int.const_mul 3
          have hmono_int : I ε ≤ ∫ t in ε..η₀, 3 * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := by
            refine intervalIntegral.integral_mono_on hε.2.le hi_inv hi_sum fun t ht ↦ ?_
            have ht₃ := hsub_εη ht
            have ht₁ : t ∈ Set.Ioo 0 δ₁ := ⟨ht₃.1, ht₃.2.trans_le hδ₃_le₁⟩
            have h3gt : 2 * g t + t ≤ 3 * g t := by linarith [hgt_id t ht₃]
            have h1 := hcurve_ineq t ht₁
            have h2 : 1 ≤ (3 * g t) * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| :=
              h1.trans (mul_le_mul_of_nonneg_right h3gt
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            calc (g t)⁻¹ = (g t)⁻¹ * 1 := (mul_one _).symm
              _ ≤ (g t)⁻¹ * ((3 * g t) * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t|) :=
                  mul_le_mul_of_nonneg_left h2 (inv_pos.2 (hg_pos t ht₃)).le
              _ = 3 * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| := by
                  field_simp [(hg_pos t ht₃).ne']
          have hmul_int : ∫ t in ε..η₀, 3 * ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| =
              3 * ∫ t in ε..η₀, ∑ i : Fin n, |deriv (fun r ↦ γ r i) t| :=
            intervalIntegral.integral_const_mul 3 _
          linarith [hint_γ_sum ε η₀ hε.1 hε.2.le hη₀_lt]
        let L : ℝ := sSup (I '' Set.Ioo 0 η₀)
        have hI_lim : Tendsto I (𝓝[>] 0) (𝓝 L) :=
          tendsto_nhdsGT_of_antitoneOn_bddAbove hη₀_pos hI_anti hI_bdd
        let ψ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else 3 * (L - I s)
        have hψ0 : ψ 0 = 0 := ite_eq_left le_rfl
        have hψ_deriv : ∀ r ∈ Set.Ioo 0 η₀, HasDerivAt ψ (3 * (g r)⁻¹) r := fun r hr ↦ by
          have hr₃ : r ∈ Set.Ioo 0 δ₃ := ⟨hr.1, hr.2.trans (half_lt_self hδ₃_pos)⟩
          have hsub_rη : Set.Icc r η₀ ⊆ Set.Ioo 0 δ₃ := fun t ht ↦
            ⟨hr.1.trans_le ht.1, ht.2.trans_lt (half_lt_self hδ₃_pos)⟩
          have hi_r : IntervalIntegrable (fun t ↦ (g t)⁻¹) MeasureTheory.volume r η₀ :=
            (hg_cont.mono hsub_rη).intervalIntegrable_of_Icc hr.2.le
          have hmeas : StronglyMeasurableAtFilter (fun t ↦ (g t)⁻¹) (𝓝 r) :=
            hg_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr₃
          have hcont_at : ContinuousAt (fun t ↦ (g t)⁻¹) r :=
            (hg_cont r hr₃).continuousAt (isOpen_Ioo.mem_nhds hr₃)
          have hId : HasDerivAt I (-(g r)⁻¹) r :=
            intervalIntegral.integral_hasDerivAt_left hi_r hmeas hcont_at
          have hraw : HasDerivAt (fun s ↦ 3 * (L - I s)) (3 * (g r)⁻¹) r := by
            convert ((hasDerivAt_const r L).sub hId).const_mul 3 using 1; ring
          refine hraw.congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hr.1] with s hs
          exact ite_eq_right hs.not_ge
        have hψ_cont : ContinuousOn ψ (Set.Ico 0 η₀) := by
          intro r hr
          rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
          · rw [Metric.continuousWithinAt_iff]
            intro ε hε
            have hlim_zero : Tendsto (fun s ↦ 3 * (L - I s)) (𝓝[>] 0) (𝓝 0) := by
              simpa [sub_self, mul_zero] using
                ((tendsto_const_nhds (x := L)).sub hI_lim).const_mul 3
            obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim_zero ε hε
            refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
            rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
            · simpa [dist_self] using hε
            · have hdist' : dist (3 * (L - I s)) 0 < ε := hδ_bound hs_pos hdist
              simpa [ψ, hs_pos.not_ge, hψ0] using hdist'
          · exact (hψ_deriv r ⟨hr_pos, hr.2⟩).continuousAt.continuousWithinAt
        have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Ico 0 η₀)) := by
          rw [interior_Ico]
          exact fun r hr ↦ (hψ_deriv r hr).differentiableAt.differentiableWithinAt
        have hψ_anti : AntitoneOn (deriv ψ) (interior (Set.Ico 0 η₀)) := by
          rw [interior_Ico]
          intro r₁ hr₁ r₂ hr₂ hle
          rw [(hψ_deriv r₁ hr₁).deriv, (hψ_deriv r₂ hr₂).deriv]
          have hr₁₃ : r₁ ∈ Set.Ioo 0 δ₃ := ⟨hr₁.1, hr₁.2.trans (half_lt_self hδ₃_pos)⟩
          have hr₂₃ : r₂ ∈ Set.Ioo 0 δ₃ := ⟨hr₂.1, hr₂.2.trans (half_lt_self hδ₃_pos)⟩
          have hgle : g r₁ ≤ g r₂ := hg_mono.monotoneOn hr₁₃ hr₂₃ hle
          exact mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (hg_pos r₂ hr₂₃) (hg_pos r₁ hr₁₃)).2 hgle) three_pos.le
        have hψ_conc : ConcaveOn ℝ (Set.Ico 0 η₀) ψ :=
          AntitoneOn.concaveOn_of_deriv (convex_Ico 0 η₀) hψ_cont hψ_diff hψ_anti
        have hdes : TauCeti.IsDesingularizingOn η₀ ψ :=
          ⟨hη₀_pos, hψ0, hψ_cont, hψ_conc, fun r hr ↦
            ⟨(hψ_deriv r hr).differentiableAt,
              (hψ_deriv r hr).deriv.symm ▸
                mul_pos three_pos (inv_pos.2 (hg_pos r ⟨hr.1, hr.2.trans (half_lt_self hδ₃_pos)⟩))⟩⟩
        refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity), η₀, hη₀_pos, ψ,
          hdes, fun x hx hbot htop hval ξ hξ ↦ ?_⟩
        rw [zero_add] at hval
        obtain ⟨u, η_seq, _, hφu, hη_lim, hseq⟩ :=
          hlim_approx x hx hbot htop ⟨hval.1, hval.2.trans (hη₀_lt.trans hδ₁_lt)⟩ ξ hξ
        have hval_ev : ∀ᶠ k in atTop, g (φ (u k)).toReal ≤ ‖η_seq k‖ :=
          hseq.mono fun k hk ↦ hk.2
        have hg_cont_at : ContinuousAt g (φ x).toReal :=
          (hg_c1 (φ x).toReal ⟨hval.1, hval.2.trans_le (hη₀_lt.le.trans hδ₁_le_g)⟩).continuousAt
        have hξ_lb : g (φ x).toReal ≤ ‖ξ‖ :=
          le_of_tendsto_of_tendsto (hg_cont_at.tendsto.comp hφu)
            ((continuous_norm.tendsto ξ).comp hη_lim) hval_ev
        have hgx_pos : 0 < g (φ x).toReal :=
          hg_pos _ ⟨hval.1, hval.2.trans (half_lt_self hδ₃_pos)⟩
        rw [sub_zero, (hψ_deriv (φ x).toReal hval).deriv]
        calc (1 : ℝ) = (g (φ x).toReal)⁻¹ * g (φ x).toReal := (inv_mul_cancel₀ hgx_pos.ne').symm
          _ ≤ 3 * (g (φ x).toReal)⁻¹ * ‖ξ‖ := by
              have hle1 : (g (φ x).toReal)⁻¹ * g (φ x).toReal ≤
                  3 * (g (φ x).toReal)⁻¹ * g (φ x).toReal := by
                nlinarith [inv_pos.2 hgx_pos]
              exact hle1.trans (mul_le_mul_of_nonneg_left hξ_lb
                (mul_pos three_pos (inv_pos.2 hgx_pos)).le)
      · have hη₀₃ : η₀ ∈ Set.Ioo 0 δ₃ := ⟨hη₀_pos, half_lt_self hδ₃_pos⟩
        exact h_of_lower (g η₀) (hη₀_pos.trans (hgt_id η₀ hη₀₃)) fun t ht ↦
          (hg_anti.antitoneOn ⟨ht.1, ht.2.trans (half_lt_self hδ₃_pos)⟩ hη₀₃ ht.2.le)

/-- **General Nonsmooth O-Minimal Kurdyka–Łojasiewicz Theorem** (Bolte–Daniilidis–Lewis–Shiota
2007): every `IsDefinableEReal D` functional `φ : (Fin n → ℝ) → EReal` in an arbitrary geometric
o-minimal structure `D` satisfies the local subdifferential KL inequality near every point `x₀` at
level `(φ x₀).toReal`. -/
theorem exists_subdiffKL_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ ψ : ℝ → ℝ,
      SatisfiesSubdiffKLOn φ U (φ x₀).toReal η ψ := by
  have hshift : IsDefinableEReal D (fun x ↦ φ x + ((-(φ x₀).toReal : ℝ) : EReal)) :=
    isDefinableEReal_add hφ (isDefinableEReal_const D (-(φ x₀).toReal))
  obtain ⟨U, hU, η, hη, ψ, hkl⟩ := exists_subdiff_kl_of_zero_general hshift x₀
  exact ⟨U, hU, η, hη, ψ, shift_satisfiesSubdiffKLOn_iff.1 hkl⟩

/-- Every `IsDefinableEReal D` functional `φ : (Fin n → ℝ) → EReal` satisfies
`HasLocalSubdiffKLAt φ x₀` at every finite point `x₀` (`φ x₀ ≠ ⊤`). -/
theorem hasLocalSubdiffKLAt_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ)
    {x₀ : Fin n → ℝ} (htop : φ x₀ ≠ ⊤) :
    HasLocalSubdiffKLAt φ x₀ := by
  obtain ⟨U, hU, η, _, ψ, hkl⟩ := exists_subdiffKL_of_isDefinableEReal hφ x₀
  exact ⟨hφ.1 x₀, htop, U, hU, η, ψ, hkl⟩

/-- **O-Minimal Subdifferential KL Function Theorem**: every `IsDefinableEReal D` functional
`φ : (Fin n → ℝ) → EReal` is a subdifferential KL function (`IsSubdiffKLFun φ`). -/
theorem isSubdiffKLFun_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) :
    IsSubdiffKLFun φ :=
  fun _ ⟨_, hξ⟩ ↦ hasLocalSubdiffKLAt_of_isDefinableEReal hφ hξ.2.1

/-- Coordinate-free finite-dimensional o-minimal KL theorem: if `φ : E → EReal` on a real normed
space `E` pulls back to an `IsDefinableEReal D` functional along a continuous linear equivalence
`e : (Fin n → ℝ) ≃L[ℝ] E`, then `IsSubdiffKLFun φ`. -/
theorem isSubdiffKLFun_of_isDefinableEReal_comp {D : Real.OMinimalStructure} {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E) (hφ : IsDefinableEReal D (φ ∘ e)) :
    IsSubdiffKLFun φ :=
  (isSubdiffKLFun_comp_continuousLinearEquiv e).1 (isSubdiffKLFun_of_isDefinableEReal hφ)

private lemma exists_lojasiewiczProfile_subdiffKL_of_zero {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      SatisfiesSubdiffKLOn φ U 0 η (TauCeti.lojasiewiczProfile c θ) := by
  rcases exists_skolem_subdiff_curve_of_isDefinableEReal hφ x₀ with
    ⟨η, _, hsat⟩ | ⟨δ₀, g, γ, v, hδ₀, hg_def, hγ_def, hcurve_prop, hlim_approx⟩
  · exact ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
      η, 1, 0, one_pos, ⟨le_rfl, zero_lt_one⟩, hsat⟩
  · have hγ_coord : ∀ i : Fin n, ∃ δi ∈ Set.Ioo 0 δ₀,
        (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
        Tendsto (fun t ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
      refine tendsto_mul_deriv_nhdsGT_zero_of_bounded hpoly hδ₀ (hγ_def i)
        ⟨|x₀ i| + 1, fun t ht ↦ ?_⟩
      have hi : |γ t i - x₀ i| ≤ 1 := by
        simpa [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1 (hcurve_prop t ht).2.1 i
      linarith [abs_sub_abs_le_abs_sub (γ t i) (x₀ i)]
    choose δc hδc_mem hδc_diff hδc_lim using hγ_coord
    let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
      then Finset.univ.inf' h δc else δ₀ / 2
    have hδ₂_pos : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1
      · exact half_pos hδ₀
    have hδ₂_le : ∀ i : Fin n, δ₂ ≤ δc i := fun i ↦ by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [δ₂, hne, ↓reduceDIte]
      exact Finset.inf'_le δc (Finset.mem_univ i)
    have hδ₂_lt : δ₂ < δ₀ := by
      dsimp [δ₂]; split_ifs with h
      · obtain ⟨i, hi⟩ := h; exact (Finset.inf'_le δc hi).trans_lt (hδc_mem i).2
      · exact half_lt_self hδ₀
    have hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * g t + t) * ‖deriv γ t‖ := fun t ht ↦ by
      have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₂_lt⟩
      have hγ_diff : DifferentiableAt ℝ γ t := differentiableAt_pi.2 fun i ↦
        hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩
      exact frechet_curve_deriv_lower_bound
        (fun r hr ↦ (hcurve_prop r hr).2.2.1) (fun r hr ↦ (hcurve_prop r hr).2.2.2.1)
        (fun r hr ↦ (hcurve_prop r hr).2.2.2.2) ht₀ hγ_diff
    have ht_deriv_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0) := by
      have hpi : Tendsto (fun t ↦ fun i : Fin n ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_pi_nhds.2 fun i ↦ by simpa using hδc_lim i
      have hnorm := (continuous_norm.tendsto (0 : Fin n → ℝ)).comp hpi
      rw [norm_zero] at hnorm
      refine hnorm.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₂_pos] with t ht
      have hderiv_pi : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
        (hasDerivAt_pi.2 fun i ↦
          (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt).deriv
      change ‖t • (fun i ↦ deriv (fun r ↦ γ r i) t)‖ = t * ‖deriv γ t‖
      rw [hderiv_pi, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hG_def : D.IsEventuallyDefinableFun (fun u ↦ g u⁻¹) :=
      isEventuallyDefinableFun_inv hδ₀ hg_def
    rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hG_def with hG0 | hGne
    · exfalso
      have hg0_nhds : ∀ᶠ t in 𝓝[>] 0, g t = 0 :=
        (tendsto_inv_nhdsGT_zero.eventually hG0).mono fun t ht ↦ by simpa using ht
      have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ t * ‖deriv γ t‖ := by
        filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hg0_nhds] with t ht hgt0
        have h1 := hcurve_ineq t ht; rwa [hgt0, mul_zero, zero_add] at h1
      have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht_deriv_lim hge1
      norm_num at h10
    · obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, hpow, _, _⟩, _⟩, _⟩ :=
        exists_unique_power_asymptotics_of_isPolynomiallyBounded hpoly hG_def hGne
      have hg_lim : Tendsto (fun t : ℝ ↦ g t * t ^ e) (𝓝[>] 0) (𝓝 c) := by
        refine (hpow.comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        dsimp only [Function.comp_apply]
        rw [inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
      have hc_pos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hg_lim <| by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
        exact mul_nonneg (hcurve_prop t ht).1 (Real.rpow_pos_of_pos ht.1 e).le) (Ne.symm hc_ne)
      let θ : ℝ := -e
      have hθ_lt : θ < 1 := by
        by_contra! hθ_ge
        have hgt_bdd : ∀ᶠ t in 𝓝[>] 0, g t ≤ (c + 1) * t := by
          filter_upwards [hg_lim.eventually (Iio_mem_nhds (lt_add_one c)),
            Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)] with t hlt ht
          have hexp : t ^ (θ - 1) ≤ 1 :=
            Real.rpow_le_one ht.1.le (ht.2.trans_le (min_le_right _ _)).le (sub_nonneg.2 hθ_ge)
          have hdiv : g t / t ≤ c + 1 := by
            rw [show g t / t = (g t * t ^ e) * t ^ (θ - 1) by
              rw [mul_assoc, ← Real.rpow_add ht.1,
                show e + (θ - 1) = -1 by dsimp [θ]; ring, Real.rpow_neg_one, div_eq_mul_inv]]
            calc (g t * t ^ e) * t ^ (θ - 1)
                ≤ (g t * t ^ e) * 1 := mul_le_mul_of_nonneg_left hexp
                  (mul_nonneg (hcurve_prop t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).1
                    (Real.rpow_pos_of_pos ht.1 e).le)
              _ ≤ c + 1 := by linarith
          rwa [div_le_iff₀ ht.1] at hdiv
        have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by
          filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hgt_bdd] with t ht hgt
          calc (1 : ℝ) ≤ (2 * g t + t) * ‖deriv γ t‖ := hcurve_ineq t ht
            _ ≤ ((2 * (c + 1) + 1) * t) * ‖deriv γ t‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ = (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by ring
        have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto
          (by simpa using ht_deriv_lim.const_mul (2 * (c + 1) + 1)) hge1
        norm_num at h10
      let θ₀ : ℝ := max θ 0
      have hθ₀_mem : θ₀ ∈ Set.Ico 0 1 := ⟨le_max_right _ _, max_lt hθ_lt zero_lt_one⟩
      obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ := Metric.mem_nhdsWithin_iff.1
        ((hg_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and
          (Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)))
      have hlb_all : ∀ t ∈ Set.Ioo 0 η₁, t < δ₀ ∧ (c / 2) * t ^ θ₀ ≤ g t := fun t ht ↦ by
        have hspec := hη₁_bound
          ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
        have hrpow_le : t ^ θ₀ ≤ t ^ θ :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 (hspec.2.2.trans_le (min_le_right _ _)).le
            (le_max_left θ 0)
        have hmul := mul_le_mul_of_nonneg_right hspec.1.le (Real.rpow_pos_of_pos ht.1 θ).le
        rw [mul_assoc, ← Real.rpow_add ht.1, show e + θ = 0 by dsimp [θ]; ring,
          Real.rpow_zero, mul_one] at hmul
        exact ⟨hspec.2.2.trans_le (min_le_left _ _),
          (mul_le_mul_of_nonneg_left hrpow_le (half_pos hc_pos).le).trans hmul⟩
      let η₂ : ℝ := η₁ / 2
      have hη₂_pos : 0 < η₂ := half_pos hη₁_pos
      have hc'_pos : 0 < 2 / c := div_pos two_pos hc_pos
      refine ⟨Metric.ball x₀ (1 / 2), Metric.ball_mem_nhds x₀ (by positivity),
        η₂, 2 / c, θ₀, hc'_pos, hθ₀_mem,
        TauCeti.isDesingularizingOn_lojasiewiczProfile hη₂_pos hc'_pos hθ₀_mem,
        fun x hx hbot htop hval ξ hξ ↦ ?_⟩
      rw [zero_add] at hval
      have hx_in₁ : (φ x).toReal ∈ Set.Ioo 0 η₁ := ⟨hval.1, hval.2.trans (half_lt_self hη₁_pos)⟩
      obtain ⟨u, η_seq, _, hφu, hη_lim, hseq⟩ :=
        hlim_approx x hx hbot htop ⟨hval.1, (hlb_all _ hx_in₁).1⟩ ξ hξ
      have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 η₁ :=
        hφu.eventually (isOpen_Ioo.mem_nhds hx_in₁)
      have hseq_le : ∀ᶠ k in atTop, (c / 2) * (φ (u k)).toReal ^ θ₀ ≤ ‖η_seq k‖ := by
        filter_upwards [hseq, hval_ev] with k hk hk_val
        exact (hlb_all _ hk_val).2.trans hk.2
      have hlhs_lim : Tendsto (fun k ↦ (c / 2) * (φ (u k)).toReal ^ θ₀) atTop
          (𝓝 ((c / 2) * (φ x).toReal ^ θ₀)) :=
        tendsto_const_nhds.mul
          (((Real.hasDerivAt_rpow_const (Or.inl hval.1.ne')).continuousAt.tendsto).comp hφu)
      have hξ_lb : (c / 2) * (φ x).toReal ^ θ₀ ≤ ‖ξ‖ :=
        le_of_tendsto_of_tendsto hlhs_lim ((continuous_norm.tendsto ξ).comp hη_lim) hseq_le
      rw [sub_zero, TauCeti.deriv_lojasiewiczProfile hθ₀_mem.2 hval.1]
      have hmul := mul_le_mul_of_nonneg_left hξ_lb
        (mul_pos hc'_pos (Real.rpow_pos_of_pos hval.1 (-θ₀))).le
      have hcancel : (2 / c) * (φ x).toReal ^ (-θ₀) * ((c / 2) * (φ x).toReal ^ θ₀) = 1 := by
        calc (2 / c) * (φ x).toReal ^ (-θ₀) * ((c / 2) * (φ x).toReal ^ θ₀)
            = ((2 / c) * (c / 2)) * ((φ x).toReal ^ (-θ₀) * (φ x).toReal ^ θ₀) := by ring
          _ = 1 * 1 := by
              rw [← Real.rpow_add hval.1, neg_add_cancel, Real.rpow_zero]
              field_simp [hc_pos.ne']
          _ = 1 := mul_one 1
      rwa [hcancel] at hmul

/-- **Polynomially Bounded O-Minimal Power-Profile KL Theorem**: for every polynomially bounded
geometric o-minimal structure `D` (`D.IsPolynomiallyBounded`), every `IsDefinableEReal D`
functional `φ : (Fin n → ℝ) → EReal` satisfies the subdifferential KL inequality near every point
`x₀` at level `(φ x₀).toReal` with a power desingularizing profile
`TauCeti.lojasiewiczProfile c θ` (`0 < c`, `θ ∈ Set.Ico 0 1`). -/
theorem exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      SatisfiesSubdiffKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ) := by
  have hshift : IsDefinableEReal D (fun x ↦ φ x + ((-(φ x₀).toReal : ℝ) : EReal)) :=
    isDefinableEReal_add hφ (isDefinableEReal_const D (-(φ x₀).toReal))
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl⟩ :=
    exists_lojasiewiczProfile_subdiffKL_of_zero hpoly hshift x₀
  exact ⟨U, hU, η, c, θ, hc, hθ, shift_satisfiesSubdiffKLOn_iff.1 hkl⟩

/-- Coordinate-free finite-dimensional polynomially bounded o-minimal power-profile KL theorem: if
`φ : E → EReal` on a real normed space `E` pulls back to an `IsDefinableEReal D` functional along
a continuous linear equivalence `e : (Fin n → ℝ) ≃L[ℝ] E` with `D.IsPolynomiallyBounded`, then
`φ` satisfies the local subdifferential KL inequality at `x₀` with a power profile
`TauCeti.lojasiewiczProfile c θ` (`0 < c`, `θ ∈ Set.Ico 0 1`). -/
theorem exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal_comp {D : Real.OMinimalStructure}
    (hpoly : D.IsPolynomiallyBounded) {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E) (hφ : IsDefinableEReal D (φ ∘ e)) (x₀ : E) :
    ∃ U ∈ 𝓝 x₀, ∃ η c θ : ℝ, 0 < c ∧ θ ∈ Set.Ico 0 1 ∧
      SatisfiesSubdiffKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ) := by
  obtain ⟨U', hU', η, c, θ, hc, hθ, hdes, hkl⟩ :=
    exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal hpoly hφ (e.symm x₀)
  let C : ℝ := ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨e.symm ⁻¹' U', e.symm.continuous.continuousAt.preimage_mem_nhds hU', η, C * c, θ,
    mul_pos hC hc, hθ,
    TauCeti.isDesingularizingOn_lojasiewiczProfile hdes.eta_pos (mul_pos hC hc) hθ,
    fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
  have hlim : ξ.comp (e : (Fin n → ℝ) →L[ℝ] E) ∈ limitingSubdiff (φ ∘ e) (e.symm y) :=
    (mem_limitingSubdiff_comp_continuousLinearEquiv e).2 (by simpa using hξ)
  have hx₀' : (φ (e (e.symm x₀))).toReal = (φ x₀).toReal := by simp
  have hbase := hkl (e.symm y) hy (by simpa using hybot) (by simpa using hytop)
    (by simpa [Function.comp_apply, hx₀'] using hyval) (ξ.comp (e : (Fin n → ℝ) →L[ℝ] E)) hlim
  have hnorm : ‖ξ.comp (e : (Fin n → ℝ) →L[ℝ] E)‖ ≤ C * ‖ξ‖ := by
    calc ‖ξ.comp (e : (Fin n → ℝ) →L[ℝ] E)‖
        ≤ ‖ξ‖ * ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ := ξ.opNorm_comp_le (e : (Fin n → ℝ) →L[ℝ] E)
      _ = ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ * ‖ξ‖ := mul_comm _ _
      _ ≤ C * ‖ξ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
  have ht_pos : 0 < (φ y).toReal - (φ x₀).toReal := sub_pos.2 hyval.1
  dsimp only [Function.comp_apply] at hbase
  rw [hx₀', ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos] at hbase
  rw [TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos]
  calc (1 : ℝ) ≤ c * ((φ y).toReal - (φ x₀).toReal) ^ (-θ) * ‖ξ.comp (e : (Fin n → ℝ) →L[ℝ] E)‖ :=
        hbase
    _ ≤ c * ((φ y).toReal - (φ x₀).toReal) ^ (-θ) * (C * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hnorm (mul_pos hc (Real.rpow_pos_of_pos ht_pos (-θ))).le
    _ = C * c * ((φ y).toReal - (φ x₀).toReal) ^ (-θ) * ‖ξ‖ := by ring

end MainTheorems

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` compact-box logarithmic witness in $\mathbb{R}_{\mathrm{an}}$ (under standard
Lean axioms): `x ↦ if 0 ≤ x 0 ∧ x 0 ≤ 1 then Real.log (1 + x 0) else ⊤` is definable in a
polynomially bounded o-minimal structure and is `IsSubdiffKLFun`. -/
theorem exists_nontrivial_isDefinableEReal_log_compactBox :
    ∃ (D : Real.OMinimalStructure), D.IsPolynomiallyBounded ∧
      let φ : (Fin 1 → ℝ) → EReal :=
        fun x ↦ if 0 ≤ x 0 ∧ x 0 ≤ 1 then (Real.log (1 + x 0) : EReal) else ⊤
      IsDefinableEReal D φ ∧ IsSubdiffKLFun φ := by
  classical
  let D : Real.OMinimalStructure :=
    toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hpoly : D.IsPolynomiallyBounded := Real.isPolynomiallyBounded_restrictedAnalytic
  let U : Set (Fin 1 → ℝ) := {x | -1 / 2 < x 0}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hBox : Real.compactBox ![0] ![1] ⊆ U := fun x hx ↦ by
    have h0 := ((Real.mem_compactBox_iff.1 hx) 0).1
    simp only [Matrix.cons_val_zero] at h0
    dsimp [U]
    linarith
  have han : AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ ↦ Real.log (1 + x 0)) U := fun x hx ↦ by
    have hpos : 0 < 1 + x 0 := by dsimp [U] at hx; linarith
    have haff : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ (1 : ℝ) + y 0) x :=
      analyticAt_const.add
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt x)
    exact (analyticAt_log hpos).comp_of_eq haff rfl
  have hf_def : D.IsDefinableFun (Real.compactBox ![0] ![1])
      (fun x : Fin 1 → ℝ ↦ Real.log (1 + x 0)) :=
    isDefinableFun_compactBox_of_analyticOnNhd hExp
      (fun i ↦ by fin_cases i; norm_num) hU hBox han
  have hdef : IsDefinableEReal D
      (fun x : Fin 1 → ℝ ↦ if 0 ≤ x 0 ∧ x 0 ≤ 1 then (Real.log (1 + x 0) : EReal) else ⊤) := by
    convert isDefinableEReal_coeOn hf_def using 2 with x
    have hbox_iff : x ∈ Real.compactBox ![0] ![1] ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
      rw [Real.mem_compactBox_iff]
      exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
    simp only [hbox_iff]
  exact ⟨D, hpoly, hdef, isSubdiffKLFun_of_isDefinableEReal hdef⟩

/-- `[Nontrivial]` non-semialgebraic polynomially bounded witness (under standard Lean axioms): in
Miller's o-minimal analytic power-field expansion `ℝ_{an}^ℝ`, `x ↦ (x 0) ^ √2` on `(0, +∞)`
is `IsDefinableEReal D`, is `IsSubdiffKLFun`, and is not `IsSemialgebraicEReal`. -/
theorem exists_nontrivial_isDefinableEReal_analyticPower_not_semialgebraic :
    ∃ (D : Real.OMinimalStructure) (φ : (Fin 1 → ℝ) → EReal),
      D.IsPolynomiallyBounded ∧ IsDefinableEReal D φ ∧ IsSubdiffKLFun φ ∧
      ¬ IsSemialgebraicEReal φ := by
  classical
  obtain ⟨_, _, hOmin, hpoly, hexp⟩ :=
    Real.miller_analyticPowerField_oMinimal_proof (⊤ : Subfield ℝ)
  let D : Real.OMinimalStructure := toOMinimalStructureOfRealExpansion hOmin
  let s : ℝ := Real.sqrt 2
  have hs_def : s ∈ D.definableExponents := by
    rw [hexp]; exact Subfield.mem_top s
  have hf_def : D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ (x 0) ^ s) :=
    isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents hs_def
  let φ : (Fin 1 → ℝ) → EReal := fun x ↦ if 0 < x 0 then (((x 0) ^ s : ℝ) : EReal) else ⊤
  have hφ : IsDefinableEReal D φ := by
    simpa only [φ, mem_ofPred_eq] using isDefinableEReal_coeOn hf_def
  have hnot_sa : ¬ IsSemialgebraicEReal φ := fun hsa ↦ by
    have hG := (isSemialgebraicEReal_iff_isDefinableEReal.1 hsa).2
    have hfun : Real.semialgebraicOMinimalStructure.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0}
        (fun x ↦ (x 0) ^ s) := by
      rw [Real.OMinimalStructure.isDefinableFun_iff]
      refine ((IsDefinable.const_lt_coord Real.semialgebraicOMinimalStructure 0
        (0 : Fin 2)).inter hG).of_eq (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, Fin.init]
      change (0 < z 0 ∧ φ (fun i ↦ z i.castSucc) = (z (Fin.last 1) : EReal)) ↔
        (0 < z 0 ∧ z (Fin.last 1) = (z 0) ^ s)
      refine and_congr_right fun hz0 ↦ ?_
      have hz0' : (0 : ℝ) < (fun i : Fin 1 ↦ z i.castSucc) 0 := hz0
      simp only [φ, ite_eq_left hz0', EReal.coe_eq_coe_iff, Fin.castSucc_zero, eq_comm]
    have hmem : s ∈ Real.semialgebraicOMinimalStructure.definableExponents := ⟨0, hfun⟩
    rw [Real.definableExponents_semialgebraicOMinimalStructure] at hmem
    exact irrational_sqrt_two hmem
  exact ⟨D, φ, hpoly, hφ, isSubdiffKLFun_of_isDefinableEReal hφ, hnot_sa⟩

/-- Exponential and logarithmic non-semialgebraic KL separation for any o-minimal expansion `D` of
`Real.expFunctionFamily`: `D` is not polynomially bounded, and both `exp` and `(0, +∞)`-restricted
`log` are `IsDefinableEReal D`, `IsSubdiffKLFun`, and not `IsSemialgebraicEReal`. -/
theorem isDefinableEReal_exp_and_log_of_isExpansion_exp {D : Real.OMinimalStructure}
    (hExp : D.IsExpansion Real.expFunctionFamily) :
    ¬ D.IsPolynomiallyBounded ∧
      (let φexp : (Fin 1 → ℝ) → EReal := fun x ↦ (Real.exp (x 0) : EReal)
       IsDefinableEReal D φexp ∧ IsSubdiffKLFun φexp ∧ ¬ IsSemialgebraicEReal φexp) ∧
      (let φlog : (Fin 1 → ℝ) → EReal := fun x ↦ if 0 < x 0 then (Real.log (x 0) : EReal) else ⊤
       IsDefinableEReal D φlog ∧ IsSubdiffKLFun φlog ∧ ¬ IsSemialgebraicEReal φlog) := by
  classical
  have hnot_poly : ¬ D.IsPolynomiallyBounded := fun hpoly ↦
    not_isExpansion_exp_of_isPolynomiallyBounded hpoly hExp
  have hexp_fun : D.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) :=
    (hExp Real.expUnaryFun_mem_expFunctionFamily).congr fun x _ ↦ Real.expUnaryFun_apply x
  have hexp_def : IsDefinableEReal D (fun x : Fin 1 → ℝ ↦ (Real.exp (x 0) : EReal)) :=
    isDefinableEReal_coe hexp_fun
  have hlog_fun : D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0} (fun x ↦ Real.log (x 0)) :=
    isDefinableFun_log_Ioi_of_isExpansion_exp hExp
  have hlog_def : IsDefinableEReal D
      (fun x : Fin 1 → ℝ ↦ if 0 < x 0 then (Real.log (x 0) : EReal) else ⊤) := by
    simpa only [mem_ofPred_eq] using isDefinableEReal_coeOn hlog_fun
  have hexp_not_sa : ¬ IsSemialgebraicEReal (fun x : Fin 1 → ℝ ↦ (Real.exp (x 0) : EReal)) :=
    fun hsa ↦ by
      have hG := (isSemialgebraicEReal_iff_isDefinableEReal.1 hsa).2
      have hEv : Real.semialgebraicOMinimalStructure.IsEventuallyDefinableFun Real.exp := by
        refine ⟨0, ?_⟩
        rw [Real.OMinimalStructure.isDefinableFun_iff]
        refine ((IsDefinable.const_lt_coord Real.semialgebraicOMinimalStructure 0
          (0 : Fin 2)).inter hG).of_eq (Set.ext fun z ↦ ?_)
        simp only [mem_ofPred_eq, mem_inter_iff, EReal.coe_eq_coe_iff, Fin.init]
        exact and_congr_right fun _ ↦ eq_comm
      exact not_isPolynomiallyBounded_of_eventuallyDefinable_exp hEv
        Real.isPolynomiallyBounded_semialgebraicOMinimalStructure
  have hlog_not_sa : ¬ IsSemialgebraicEReal
      (fun x : Fin 1 → ℝ ↦ if 0 < x 0 then (Real.log (x 0) : EReal) else ⊤) := fun hsa ↦ by
    have hG := (isSemialgebraicEReal_iff_isDefinableEReal.1 hsa).2
    have hExpFun : Real.semialgebraicOMinimalStructure.IsEventuallyDefinableFun Real.exp := by
      refine ⟨0, ?_⟩
      rw [Real.OMinimalStructure.isDefinableFun_iff]
      refine ((IsDefinable.const_lt_coord Real.semialgebraicOMinimalStructure 0
        (0 : Fin 2)).inter (hG.preimage_coord ![(1 : Fin 2), 0])).of_eq (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff]
      refine and_congr_right fun _ ↦ ?_
      split_ifs with hz1
      · simp only [Function.comp_apply, Fin.init, Fin.castSucc_zero,
          show (Fin.last 1 : Fin 2) = 1 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, EReal.coe_eq_coe_iff] at hz1 ⊢
        exact ⟨fun h ↦ by rw [← h, Real.exp_log hz1], fun h ↦ by rw [h, Real.log_exp]⟩
      · simp only [Function.comp_apply, Fin.init, Fin.castSucc_zero,
          show (Fin.last 1 : Fin 2) = 1 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hz1 ⊢
        exact ⟨fun h ↦ False.elim (EReal.coe_ne_top (z 0) h.symm),
          fun h ↦ False.elim (hz1 (h ▸ Real.exp_pos (z 0)))⟩
    exact not_isPolynomiallyBounded_of_eventuallyDefinable_exp hExpFun
      Real.isPolynomiallyBounded_semialgebraicOMinimalStructure
  refine ⟨hnot_poly, ⟨hexp_def, isSubdiffKLFun_of_isDefinableEReal hexp_def, hexp_not_sa⟩,
    ⟨hlog_def, isSubdiffKLFun_of_isDefinableEReal hlog_def, hlog_not_sa⟩⟩

/-- `[Nontrivial]` negative witness: for every geometric o-minimal structure `D`, the
characteristic indicator of `ℤ` in `Fin 1 → ℝ` avoids `⊥` yet fails `IsDefinableEReal D`. -/
theorem exists_nontrivial_not_isDefinableEReal (D : Real.OMinimalStructure) :
    ∃ φ : (Fin 1 → ℝ) → EReal, (∀ x, φ x ≠ ⊥) ∧ ¬ IsDefinableEReal D φ := by
  let Z : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.range (Int.cast : ℤ → ℝ)}
  refine ⟨charIndicator Z, fun x ↦ charIndicator_ne_bot Z x, fun h ↦ ?_⟩
  have hZ_def : D.IsDefinable Z := by
    refine h.2.exists_snoc.of_eq (Set.ext fun x ↦ ?_)
    simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    by_cases hx : x ∈ Z
    · simp only [charIndicator_of_mem hx, hx, iff_true]; exact ⟨0, rfl⟩
    · simp only [charIndicator_of_notMem hx, hx, iff_false, not_exists]
      intro t ht; exact EReal.coe_ne_top t ht.symm
  exact D.not_isDefinable_intCast hZ_def

end Witnesses

end VariationalAnalysis.OMinimalDefinable
