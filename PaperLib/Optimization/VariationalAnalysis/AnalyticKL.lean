/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real-Analytic Kurdyka–Łojasiewicz Theorem

This module proves the **Real-Analytic Kurdyka–Łojasiewicz Theorem** (both the Łojasiewicz
gradient inequality with exponent $\beta \in (1, 2]$ and the two-sided and one-sided
subdifferential Kurdyka–Łojasiewicz properties with exponent $\theta \in [1/2, 1)$) in Lean with
standard axioms via the o-minimality and polynomial boundedness of $\mathbb{R}_{\mathrm{an}}$
(`FirstOrder.Language.isOMinimal_restrictedAnalytic_real`,
`Real.isPolynomiallyBounded_restrictedAnalytic`) and Miller's power-law valuation theorem
(`Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded`).

## Main declarations

- `VariationalAnalysis.hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv`,
  `VariationalAnalysis.hasTwoSidedLojasiewiczAt_of_analyticAt_pi`: linear-homeomorphism invariance
  of `HasTwoSidedLojasiewiczAt` and the coordinate-space real-analytic Łojasiewicz theorem on
  `Fin n → ℝ`.
- `VariationalAnalysis.hasTwoSidedLojasiewiczAt_of_analyticAt`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_of_analyticAt`,
  `VariationalAnalysis.hasLocalTwoSidedKLAt_of_analyticAt`,
  `VariationalAnalysis.hasLocalSubdiffKLAt_of_analyticAt`,
  `VariationalAnalysis.isTwoSidedKLFun_of_analyticOnNhd`,
  `VariationalAnalysis.isSubdiffKLFun_of_analyticOnNhd`,
  `VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt`: pointwise and global
  real-analytic KL and Łojasiewicz gradient inequalities on arbitrary finite-dimensional real
  inner product spaces.
- `VariationalAnalysis.exists_uniform_twoSidedLojasiewicz_analytic_of_isCompact`,
  `VariationalAnalysis.exists_uniform_lojasiewicz_gradient_ineq_of_isCompact`: uniformized
  two-sided KL and gradient Łojasiewicz inequalities on tubular neighborhoods of nonempty compact
  level sets.
- `VariationalAnalysis.exists_nontrivial_analytic_lojasiewicz_sinSq`,
  `VariationalAnalysis.not_isDefinableFun_semialgebraic_sinSq`,
  `VariationalAnalysis.exists_nontrivial_smooth_not_lojasiewicz`: non-semialgebraic analytic witness
  `x ↦ sin x ^ 2` and smooth non-analytic counterexample `x ↦ exp (-x⁻²)`.

## References

* Eitan Tadmor, Anil Zenginoglu, *Swarm-based optimization with random descent*,
  arXiv:2307.12441 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Real.OMinimalStructure FirstOrder.Language
open scoped Topology ContDiff

namespace VariationalAnalysis

/-! ### Coordinate Dual Representation and O-Minimal Calculus Helpers -/

section Helpers

private lemma norm_clm_pi_eq_sum_abs {n : ℕ} (ξ : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖ξ‖ = ∑ i : Fin n, |ξ (Pi.single i 1)| := by
  have happly (y : Fin n → ℝ) : ξ y = ∑ i : Fin n, ξ (Pi.single i 1) * y i := by
    have hdecomp : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun y ↦ ?_
    rw [happly, Real.norm_eq_abs, Finset.sum_mul]
    calc |∑ i : Fin n, ξ (Pi.single i 1) * y i|
        ≤ ∑ i : Fin n, |ξ (Pi.single i 1) * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |ξ (Pi.single i 1)| * |y i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, |ξ (Pi.single i 1)| * ‖y‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
            (abs_nonneg _)
  · let y : Fin n → ℝ := fun i ↦ if 0 ≤ ξ (Pi.single i 1) then 1 else -1
    have hy_norm : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      dsimp [y]; split_ifs <;> simp
    have hval : ξ y = ∑ i : Fin n, |ξ (Pi.single i 1)| := by
      rw [happly]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [y]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    calc ∑ i : Fin n, |ξ (Pi.single i 1)|
        = ‖ξ y‖ := by
          rw [hval, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      _ ≤ ‖ξ‖ * ‖y‖ := ξ.le_opNorm y
      _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ = ‖ξ‖ := mul_one _

private lemma isDefinableFun_sum_abs {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) {f : Fin n → (Fin n → ℝ) → ℝ}
    (hf : ∀ i, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i : Fin n, |f i x|) := by
  have hsum : ∀ s : Finset (Fin n),
      D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, |f i x|) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using IsDefinableFun.const hU 0
    | insert a s ha ih =>
      exact ((hf a).abs.add ih).congr fun x _ ↦ by simp [Finset.sum_insert ha]
  exact hsum Finset.univ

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
    (hZ.isFiniteUnionOfPointsAndIntervals_fin_one).exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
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
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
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
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hPoly hf hne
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

private lemma tendsto_mul_deriv_nhdsGT_zero_of_bounded
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {γ : ℝ → ℝ}
    (hγ_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0)))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Ioo 0 δ₀, |γ t| ≤ M) :
    ∃ δ₁ ∈ Set.Ioo 0 δ₀, (∀ t ∈ Set.Ioo 0 δ₁, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨a, ha_pos, hdiff_f, hlim_f⟩ :=
    tendsto_mul_deriv_zero_of_bounded_isEventuallyDefinableFun hPoly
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
    refine (((hdiff_f t⁻¹ hta).hasDerivAt).comp t
      (hasDerivAt_inv ht.1.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with r hr; simp [Function.comp_apply]
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun t ht ↦ (hchain t ht).differentiableAt, ?_⟩
  have hneg :
      Tendsto (fun t : ℝ ↦ -(t⁻¹ * deriv (fun u ↦ γ u⁻¹) t⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (hlim_f.comp tendsto_inv_nhdsGT_zero).neg
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
  rw [(hchain t ht).deriv]; field_simp [ht.1.ne']

private lemma isDefinableFun_fiber_sInf_pi {D : Real.OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + n) → ℝ)} {B : Set (Fin n → ℝ)} {gNorm : (Fin n → ℝ) → ℝ}
    (hA : D.IsDefinable A) (hB : D.IsDefinable B)
    (hAB : ∀ w ∈ A, splitRight w ∈ B)
    (hgNorm : D.IsDefinableFun B gNorm)
    (hgNorm_nn : ∀ x ∈ B, 0 ≤ gNorm x)
    (hsub : ∀ t ∈ Set.Ioo 0 δ₀, ∃ x : Fin n → ℝ, Fin.append ![t] x ∈ A) :
    D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀}
      (fun u ↦ sInf {r : ℝ | ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ r = gNorm x}) := by
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  let σA₁ : Fin (1 + n) → Fin (2 + n) :=
    Fin.addCases (fun _ ↦ Fin.castAdd n 0) (fun j ↦ Fin.natAdd 2 j)
  have hlb : D.IsDefinable {u : Fin 2 → ℝ | ∀ x : Fin n → ℝ,
      Fin.append ![u 0] x ∈ A → u 1 ≤ gNorm x} := by
    let W₂ : Set (Fin (2 + n) → ℝ) := {w | splitRight w ∈ B}
    have hW₂ : D.IsDefinable W₂ := hB.preimage_splitRight
    have hg_W₂ : D.IsDefinableFun W₂ (fun w ↦ gNorm (splitRight w)) :=
      hgNorm.comp_map ⟨hW₂, fun j ↦ IsDefinableFun.proj hW₂ (Fin.natAdd 2 j)⟩ (fun _ hw ↦ hw)
    have hle_set : D.IsDefinable {w : Fin (2 + n) → ℝ |
        w ∈ W₂ ∧ w (Fin.castAdd n 1) ≤ gNorm (splitRight w)} :=
      IsDefinable.le_fun (IsDefinableFun.proj hW₂ (Fin.castAdd n 1)) hg_W₂
    refine (((hA.preimage_coord σA₁).compl).union hle_set).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.append_left, splitRight_append, W₂]
    refine forall_congr' fun x ↦ ?_
    have hσeq : Fin.append u x ∘ σA₁ = Fin.append ![u 0] x := by
      ext k; refine Fin.addCases (fun i ↦ by fin_cases i; simp [σA₁, Fin.append_left])
        (fun j ↦ by simp [σA₁, Fin.append_right]) k
    rw [hσeq]
    constructor
    · intro h hxA
      rcases h with hnot | ⟨_, hle⟩
      · exact False.elim (hnot hxA)
      · exact hle
    · intro h
      by_cases hxA : Fin.append ![u 0] x ∈ A
      · right; exact ⟨by simpa [splitRight_append] using hAB _ hxA, h hxA⟩
      · left; exact hxA
  let σA₂ : Fin (1 + n) → Fin (3 + n) :=
    Fin.addCases (fun _ ↦ Fin.castAdd n 0) (fun j ↦ Fin.natAdd 3 j)
  have hub : D.IsDefinable {u : Fin 2 → ℝ | ∀ ε > (0 : ℝ), ∃ x : Fin n → ℝ,
      Fin.append ![u 0] x ∈ A ∧ gNorm x < u 1 + ε} := by
    let W₃ : Set (Fin (3 + n) → ℝ) := {w | splitRight w ∈ B}
    have hW₃ : D.IsDefinable W₃ := hB.preimage_splitRight
    have hg_W₃ : D.IsDefinableFun W₃ (fun w ↦ gNorm (splitRight w)) :=
      hgNorm.comp_map ⟨hW₃, fun j ↦ IsDefinableFun.proj hW₃ (Fin.natAdd 3 j)⟩ (fun _ hw ↦ hw)
    have hsum_W₃ : D.IsDefinableFun W₃ (fun w ↦
        w (Fin.castAdd n 1) + w (Fin.castAdd n (Fin.last 2))) :=
      (IsDefinableFun.proj hW₃ (Fin.castAdd n 1)).add
        (IsDefinableFun.proj hW₃ (Fin.castAdd n (Fin.last 2)))
    have hlt_set : D.IsDefinable {w : Fin (3 + n) → ℝ |
        w ∈ W₃ ∧ gNorm (splitRight w) <
          w (Fin.castAdd n 1) + w (Fin.castAdd n (Fin.last 2))} :=
      IsDefinable.lt_fun hg_W₃ hsum_W₃
    have hex_x := ((hA.preimage_coord σA₂).inter hlt_set).exists_append
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last 2)).compl.union hex_x).forall_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last, W₃]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ x : Fin n → ℝ, Fin.append (Fin.snoc u ε) x ∘ σA₂ ∈ A ∧
        splitRight (Fin.append (Fin.snoc u ε) x) ∈ B ∧
        gNorm (splitRight (Fin.append (Fin.snoc u ε) x)) <
          Fin.append (Fin.snoc u ε) x (Fin.castAdd n 1) +
          Fin.append (Fin.snoc u ε) x (Fin.castAdd n (Fin.last 2))) ↔
      (∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ gNorm x < u 1 + ε) := by
      refine exists_congr fun x ↦ ?_
      have hσeq : Fin.append (Fin.snoc u ε) x ∘ σA₂ = Fin.append ![u 0] x := by
        ext k; refine Fin.addCases (fun i ↦ by
          fin_cases i; change Fin.append (Fin.snoc u ε) x (Fin.castAdd n 0) = u 0
          rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 0)
          (fun j ↦ by simp [σA₂, Fin.append_right]) k
      have h1 : Fin.append (Fin.snoc u ε) x (Fin.castAdd n 1) = u 1 := by
        rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 1
      have h2 : Fin.append (Fin.snoc u ε) x (Fin.castAdd n (Fin.last 2)) = ε := by
        rw [Fin.append_left]; exact Fin.snoc_last (α := fun _ ↦ ℝ) ε u
      rw [hσeq, h1, h2, splitRight_append]
      exact ⟨fun ⟨hxA, _, hlt⟩ ↦ ⟨hxA, hlt⟩,
        fun ⟨hxA, hlt⟩ ↦ ⟨hxA, by simpa [splitRight_append] using hAB _ hxA, hlt⟩⟩
    rw [hiff]; tauto
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  change (Fin.init u ∈ U₀ ∧
      (∀ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A → u 1 ≤ gNorm x) ∧
      (∀ ε > (0 : ℝ), ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ gNorm x < u 1 + ε)) ↔
    (Fin.init u ∈ U₀ ∧ u 1 = sInf {r : ℝ | ∃ x : Fin n → ℝ,
      Fin.append ![u 0] x ∈ A ∧ r = gNorm x})
  refine and_congr_right fun hu0 ↦ ?_
  have hne : ({r : ℝ | ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ r = gNorm x}).Nonempty := by
    obtain ⟨x, hx⟩ := hsub (u 0) hu0; exact ⟨gNorm x, x, hx, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ x : Fin n → ℝ, Fin.append ![u 0] x ∈ A ∧ r = gNorm x} :=
    ⟨0, by rintro _ ⟨x, hxA, rfl⟩; exact hgNorm_nn x (by simpa [splitRight_append] using hAB _ hxA)⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨x, hx, hlt⟩ := h2 ε hε
    exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans hlt.le
  · intro heq; rw [heq]
    refine ⟨fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact ⟨x, hx, hlt⟩

private lemma exists_skolem_curve_of_fiber_sInf_pi {D : Real.OMinimalStructure} {n : ℕ}
    {δ₀ : ℝ} {A : Set (Fin (1 + n) → ℝ)} {B : Set (Fin n → ℝ)}
    {gNorm : (Fin n → ℝ) → ℝ} {m : ℝ → ℝ}
    (hA : D.IsDefinable A) (hB : D.IsDefinable B)
    (hAB : ∀ w ∈ A, splitRight w ∈ B)
    (hgNorm : D.IsDefinableFun B gNorm)
    (hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)))
    (hex : ∀ t ∈ Set.Ioo 0 δ₀, ∃ x : Fin n → ℝ,
      Fin.append ![t] x ∈ A ∧ gNorm x ≤ 2 * m t + t) :
    ∃ s : (Fin 1 → ℝ) → (Fin n → ℝ), D.IsDefinableMap Set.univ s ∧
      ∀ t ∈ Set.Ioo 0 δ₀,
        Fin.append ![t] (s ![t]) ∈ A ∧ gNorm (s ![t]) ≤ 2 * m t + t := by
  let W : Set (Fin (1 + n) → ℝ) := {w | 0 < w 0 ∧ w 0 < δ₀ ∧ splitRight w ∈ B}
  have hW : D.IsDefinable W :=
    (((IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)).inter
      hB.preimage_splitRight).of_eq (by ext w; simp [W, and_assoc])
  have hg_W : D.IsDefinableFun W (fun w ↦ gNorm (splitRight w)) :=
    hgNorm.comp_map ⟨hW, fun j ↦ IsDefinableFun.proj hW (Fin.natAdd 1 j)⟩ (fun _ hw ↦ hw.2.2)
  have hm_W : D.IsDefinableFun W (fun w ↦ m (w 0)) :=
    hm_def.comp_map (f := fun w : Fin (1 + n) → ℝ ↦ ![w 0])
      ⟨hW, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hW 0⟩ (fun _ hw ↦ ⟨hw.1, hw.2.1⟩)
  have hrhs_W : D.IsDefinableFun W (fun w ↦ 2 * m (w 0) + w 0) :=
    ((IsDefinableFun.const hW 2).mul hm_W).add (IsDefinableFun.proj hW 0)
  have hS : D.IsDefinable {w : Fin (1 + n) → ℝ |
      w 0 ∈ Set.Ioo 0 δ₀ ∧ w ∈ A ∧ gNorm (splitRight w) ≤ 2 * m (w 0) + w 0} :=
    (hA.inter (IsDefinable.le_fun hg_W hrhs_W)).of_eq (Set.ext fun w ↦ by
      simp only [W, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨hwA, ⟨hw0, hwδ, _⟩, hle⟩ ↦ ⟨⟨hw0, hwδ⟩, hwA, hle⟩,
        fun ⟨⟨hw0, hwδ⟩, hwA, hle⟩ ↦ ⟨hwA, ⟨hw0, hwδ, hAB w hwA⟩, hle⟩⟩)
  obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem hS
  refine ⟨s, hs_map, fun t ht ↦ ?_⟩
  have h0 (x : Fin n → ℝ) : Fin.append ![t] x 0 = t := rfl
  obtain ⟨x, hxA, hxle⟩ := hex t ht
  have hsel := hs_sel ![t] ⟨x, ht, hxA, by rw [h0 x, splitRight_append]; exact hxle⟩
  exact ⟨hsel.2.1, by have h2 := hsel.2.2; rw [h0, splitRight_append] at h2; exact h2⟩

end Helpers

/-! ### Core Real-Analytic Łojasiewicz Theorem on `Fin n → ℝ` -/

section PiSpaceKL

private lemma closedBall_eq_compactBox_pi {n : ℕ} (x₀ : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.closedBall x₀ δ = Real.compactBox (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ) := by
  ext x
  rw [Metric.mem_closedBall, dist_pi_le_iff hδ, Real.mem_compactBox_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma exists_curve_deriv_ineq_of_analytic_fiber_pi {n : ℕ}
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ} {U B B' : Set (Fin n → ℝ)}
    {A : Set (Fin (1 + n) → ℝ)} {gNorm : (Fin n → ℝ) → ℝ} {m : ℝ → ℝ}
    {δ' δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hBU : B ⊆ U) (hB'B : B' ⊆ B)
    (hfU : AnalyticOnNhd ℝ f U)
    (hB'_box : B' = Real.compactBox (fun i ↦ x₀ i - δ') (fun i ↦ x₀ i + δ'))
    (hA_def : D.IsDefinable A) (hB_def : D.IsDefinable B)
    (hAB : ∀ w ∈ A, splitRight w ∈ B) (hgNorm_B : D.IsDefinableFun B gNorm)
    (hgNorm_eq : ∀ x : Fin n → ℝ, gNorm x = ‖fderiv ℝ f x‖)
    (hA_mem : ∀ t ∈ Set.Ioo 0 δ₀, ∀ x : Fin n → ℝ,
      Fin.append ![t] x ∈ A → x ∈ B' ∧ f x - f x₀ = t)
    (hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)))
    (hm_lt : ∀ t ∈ Set.Ioo 0 δ₀, ∃ x : Fin n → ℝ,
      Fin.append ![t] x ∈ A ∧ gNorm x ≤ 2 * m t + t) :
    ∃ (γ : ℝ → Fin n → ℝ) (δ₂ : ℝ), 0 < δ₂ ∧ δ₂ < δ₀ ∧
      (∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * m t + t) * ‖deriv γ t‖) ∧
      Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s, hs_map, hs_sel⟩ :=
    exists_skolem_curve_of_fiber_sInf_pi hA_def hB_def hAB hgNorm_B hm_def hm_lt
  let γ : ℝ → Fin n → ℝ := fun t ↦ s ![t]
  have hγ_spec : ∀ t ∈ Set.Ioo 0 δ₀,
      γ t ∈ B' ∧ f (γ t) - f x₀ = t ∧ gNorm (γ t) ≤ 2 * m t + t := fun t ht ↦ by
    have hsel := hs_sel t ht
    have hmem := hA_mem t ht (γ t) hsel.1
    exact ⟨hmem.1, hmem.2, hsel.2⟩
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  have hγ_coord : ∀ i : Fin n, ∃ δi ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
      Tendsto (fun t ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have hdef_i : D.IsDefinableFun U₀ (fun u ↦ γ (u 0) i) :=
      ((hs_map.2 i).mono hU₀ (subset_univ _)).congr fun u _ ↦ by
        have hu : ![u 0] = u := by ext j; fin_cases j; rfl
        dsimp only [γ]; rw [hu]
    refine tendsto_mul_deriv_nhdsGT_zero_of_bounded hPoly hδ₀ hdef_i ⟨|x₀ i| + δ', fun t ht ↦ ?_⟩
    have hmemB' : γ t ∈ Real.compactBox (fun i ↦ x₀ i - δ') (fun i ↦ x₀ i + δ') :=
      hB'_box ▸ (hγ_spec t ht).1
    have hi := (Real.mem_compactBox_iff.1 hmemB') i
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (x₀ i)], by linarith [le_abs_self (x₀ i)]⟩
  choose δc hδc_mem hδc_diff hδc_lim using hγ_coord
  let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
    then Finset.univ.inf' h δc else δ₀ / 2
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1
    · exact half_pos hδ₀
  have hδ₂_le : ∀ i : Fin n, δ₂ ≤ δc i := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [δ₂, hne, ↓reduceDIte]; exact Finset.inf'_le δc (Finset.mem_univ i)
  have hδ₂_lt : δ₂ < δ₀ := by
    dsimp [δ₂]; split_ifs with h
    · obtain ⟨i, hi⟩ := h; exact (Finset.inf'_le δc hi).trans_lt (hδc_mem i).2
    · exact half_lt_self hδ₀
  refine ⟨γ, δ₂, hδ₂_pos, hδ₂_lt, fun t ht ↦ ?_, ?_⟩
  · have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₂_lt⟩
    have hγ_at : HasDerivAt γ (deriv γ t) t := by
      have hpi := hasDerivAt_pi.2 fun i ↦
        (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt
      rw [hpi.deriv]; exact hpi
    have hf_at : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hfU (γ t) (hBU (hB'B (hγ_spec t ht₀).1))).differentiableAt.hasFDerivAt
    have hcomp := hf_at.comp_hasDerivAt t hγ_at
    have hconst_deriv : HasDerivAt (fun r : ℝ ↦ f x₀ + r) 1 t := by
      simpa using (hasDerivAt_id t).const_add (f x₀)
    have hfg_deriv : HasDerivAt (f ∘ γ) 1 t := hconst_deriv.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with r hr
      dsimp only [Function.comp_apply]; linarith [(hγ_spec r hr).2.1])
    have hderiv_one : fderiv ℝ f (γ t) (deriv γ t) = 1 := hcomp.unique hfg_deriv
    calc (1 : ℝ) = ‖fderiv ℝ f (γ t) (deriv γ t)‖ := by rw [hderiv_one, norm_one]
      _ ≤ ‖fderiv ℝ f (γ t)‖ * ‖deriv γ t‖ := (fderiv ℝ f (γ t)).le_opNorm _
      _ = gNorm (γ t) * ‖deriv γ t‖ := by rw [hgNorm_eq]
      _ ≤ (2 * m t + t) * ‖deriv γ t‖ :=
          mul_le_mul_of_nonneg_right (hγ_spec t ht₀).2.2 (norm_nonneg _)
  · have hpi : Tendsto (fun t ↦ fun i : Fin n ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) :=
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

private lemma exists_rpow_lb_of_curve_ineq {n : ℕ}
    {D : Real.OMinimalStructure} (hPoly : D.IsPolynomiallyBounded)
    {δ₀ δ₂ : ℝ} (hδ₀ : 0 < δ₀) (hδ₂_pos : 0 < δ₂)
    {m : ℝ → ℝ} {γ : ℝ → Fin n → ℝ}
    (hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)))
    (hm_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ m t)
    (hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * m t + t) * ‖deriv γ t‖)
    (ht_deriv_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0)) :
    ∃ η₁ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ₀ ∈ Set.Ico (0 : ℝ) 1,
      ∀ t ∈ Set.Ioo 0 η₁, c * t ^ θ₀ ≤ m t := by
  have hM_def : D.IsEventuallyDefinableFun (fun u ↦ m u⁻¹) :=
    isEventuallyDefinableFun_inv hδ₀ hm_def
  rcases eventually_eq_zero_or_ne_zero_atTop_of_isEventuallyDefinableFun hM_def with hM0 | hMne
  · exfalso
    have hm0_nhds : ∀ᶠ t in 𝓝[>] 0, m t = 0 :=
      (tendsto_inv_nhdsGT_zero.eventually hM0).mono fun t ht ↦ by simpa using ht
    have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ t * ‖deriv γ t‖ := by
      filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hm0_nhds] with t ht hmt0
      have h1 := hcurve_ineq t ht; rwa [hmt0, mul_zero, zero_add] at h1
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht_deriv_lim hge1
    norm_num at h10
  · obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, hpow, _, _⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded hPoly hM_def hMne
    have hm_lim : Tendsto (fun t : ℝ ↦ m t * t ^ e) (𝓝[>] 0) (𝓝 c) := by
      refine (hpow.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      rw [inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    have hc_pos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hm_lim <| by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
      exact mul_nonneg (hm_nonneg t ht) (Real.rpow_pos_of_pos ht.1 e).le) (Ne.symm hc_ne)
    let θ : ℝ := -e
    have hθ_lt : θ < 1 := by
      by_contra! hθ_ge
      have hm_bdd' : ∀ᶠ t in 𝓝[>] 0, m t ≤ (c + 1) * t := by
        filter_upwards [hm_lim.eventually (Iio_mem_nhds (lt_add_one c)),
          Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)] with t hlt ht
        have hexp : t ^ (θ - 1) ≤ 1 :=
          Real.rpow_le_one ht.1.le (ht.2.trans_le (min_le_right _ _)).le (sub_nonneg.2 hθ_ge)
        have hdiv : m t / t ≤ c + 1 := by
          rw [show m t / t = (m t * t ^ e) * t ^ (θ - 1) by
            rw [mul_assoc, ← Real.rpow_add ht.1,
              show e + (θ - 1) = -1 by dsimp [θ]; ring, Real.rpow_neg_one, div_eq_mul_inv]]
          calc (m t * t ^ e) * t ^ (θ - 1)
              ≤ (m t * t ^ e) * 1 := mul_le_mul_of_nonneg_left hexp
                (mul_nonneg (hm_nonneg t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
                  (Real.rpow_pos_of_pos ht.1 e).le)
            _ ≤ c + 1 := by linarith
        rwa [div_le_iff₀ ht.1] at hdiv
      have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by
        filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hm_bdd'] with t ht hmt
        calc (1 : ℝ) ≤ (2 * m t + t) * ‖deriv γ t‖ := hcurve_ineq t ht
          _ ≤ ((2 * (c + 1) + 1) * t) * ‖deriv γ t‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ = (2 * (c + 1) + 1) * (t * ‖deriv γ t‖) := by ring
      have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto
        (by simpa using ht_deriv_lim.const_mul (2 * (c + 1) + 1)) hge1
      norm_num at h10
    let θ₀ : ℝ := max θ 0
    have hθ₀_mem : θ₀ ∈ Set.Ico 0 1 := ⟨le_max_right _ _, max_lt hθ_lt zero_lt_one⟩
    obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ := Metric.mem_nhdsWithin_iff.1
      ((hm_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and
        (Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)))
    refine ⟨η₁, hη₁_pos, c / 2, half_pos hc_pos, θ₀, hθ₀_mem, fun t ht ↦ ?_⟩
    have hspec := hη₁_bound
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
    have hrpow_le : t ^ θ₀ ≤ t ^ θ :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (hspec.2.2.trans_le (min_le_right _ _)).le
        (le_max_left θ 0)
    have hmul := mul_le_mul_of_nonneg_right hspec.1.le (Real.rpow_pos_of_pos ht.1 θ).le
    rw [mul_assoc, ← Real.rpow_add ht.1, show e + θ = 0 by dsimp [θ]; ring,
      Real.rpow_zero, mul_one] at hmul
    exact (mul_le_mul_of_nonneg_left hrpow_le (half_pos hc_pos).le).trans hmul

private lemma exists_one_sided_lojasiewicz_of_analyticAt_pi {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x ∈ Metric.ball x₀ δ, 0 < f x - f x₀ → f x - f x₀ < η →
        c * (f x - f x₀) ^ θ ≤ ‖fderiv ℝ f x‖ := by
  let D : Real.OMinimalStructure :=
    toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hPoly : D.IsPolynomiallyBounded := Real.isPolynomiallyBounded_restrictedAnalytic
  obtain ⟨V, hV_mem, hfV⟩ := hf.exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hV_mem
  let U : Set (Fin n → ℝ) := Metric.ball x₀ r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hfU : AnalyticOnNhd ℝ f U := hfV.mono hr_sub
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let a : Fin n → ℝ := fun i ↦ x₀ i - δ
  let b : Fin n → ℝ := fun i ↦ x₀ i + δ
  have hab : ∀ i : Fin n, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  let B : Set (Fin n → ℝ) := Real.compactBox a b
  have hB_eq : B = Metric.closedBall x₀ δ := (closedBall_eq_compactBox_pi x₀ hδ_pos.le).symm
  have hBU : B ⊆ U := hB_eq ▸ Metric.closedBall_subset_ball (half_lt_self hr_pos)
  have hB_def : D.IsDefinable B := by
    rw [show B = Real.compactBox a b from rfl, Real.compactBox_def]
    exact isDefinable_pi_Icc D a b
  have hf_B : D.IsDefinableFun B f :=
    isDefinableFun_compactBox_of_analyticOnNhd hExp hab hU_open hBU hfU
  let df : Fin n → (Fin n → ℝ) → ℝ := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ f
  have hdf_B : ∀ i : Fin n, D.IsDefinableFun B (df i) := fun i ↦
    isDefinableFun_compactBox_of_analyticOnNhd hExp hab hU_open hBU
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp_analyticOnNhd hfU.fderiv)
  let gNorm : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, |df i x|
  have hgNorm_B : D.IsDefinableFun B gNorm := isDefinableFun_sum_abs hB_def hdf_B
  have hgNorm_eq : ∀ x : Fin n → ℝ, gNorm x = ‖fderiv ℝ f x‖ := fun x ↦
    (norm_clm_pi_eq_sum_abs (fderiv ℝ f x)).symm
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  let B' : Set (Fin n → ℝ) := Real.compactBox (fun i ↦ x₀ i - δ') (fun i ↦ x₀ i + δ')
  have hB'_eq : B' = Metric.closedBall x₀ δ' := (closedBall_eq_compactBox_pi x₀ hδ'_pos.le).symm
  have hB'B : B' ⊆ B := by
    rw [hB'_eq, hB_eq]
    exact Metric.closedBall_subset_closedBall (half_le_self hδ_pos.le)
  have hB'_def : D.IsDefinable B' := by
    rw [show B' = Real.compactBox (fun i ↦ x₀ i - δ') (fun i ↦ x₀ i + δ') from rfl,
      Real.compactBox_def]
    exact isDefinable_pi_Icc D _ _
  let W : Set (Fin (1 + n) → ℝ) := {w | splitRight w ∈ B'}
  have hW_def : D.IsDefinable W := hB'_def.preimage_splitRight
  have hsplitRight_map : D.IsDefinableMap W splitRight :=
    ⟨hW_def, fun j ↦ IsDefinableFun.proj hW_def (Fin.natAdd 1 j)⟩
  have hf_W : D.IsDefinableFun W (fun w ↦ f (splitRight w) - f x₀) :=
    ((hf_B.mono hB'_def hB'B).comp_map hsplitRight_map (fun _ hw ↦ hw)).sub
      (IsDefinableFun.const hW_def (f x₀))
  let A : Set (Fin (1 + n) → ℝ) :=
    {w | 0 < w 0 ∧ splitRight w ∈ B' ∧ f (splitRight w) - f x₀ = w 0}
  have hA_def : D.IsDefinable A :=
    ((IsDefinable.const_lt_coord D 0 0).inter
      (IsDefinable.eq_fun hf_W (IsDefinableFun.proj hW_def 0))).of_eq (by
        ext w; simp only [mem_inter_iff, mem_ofPred_eq, W, A])
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ x : Fin n → ℝ, Fin.append u x ∈ A}
  have hT_fupi := hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
  obtain ⟨δ₀, hδ₀_mem, hsub | hdisj⟩ := hT_fupi.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  swap
  · refine ⟨δ', hδ'_pos, δ₀, hδ₀_mem.1, 1, one_pos, 0, ⟨le_rfl, zero_lt_one⟩,
      fun x hx hpos hlt ↦ ?_⟩
    have hxB' : x ∈ B' := hB'_eq ▸ Metric.ball_subset_closedBall hx
    have hmemT : f x - f x₀ ∈ {t : ℝ | ![t] ∈ Tset} := ⟨x, by
      have h0 : Fin.append ![f x - f x₀] x 0 = f x - f x₀ := rfl
      exact ⟨by rw [h0]; exact hpos, by simpa [splitRight_append] using hxB',
        by rw [h0, splitRight_append]⟩⟩
    exact False.elim (Set.disjoint_left.1 hdisj ⟨hpos, hlt⟩ hmemT)
  have hδ₀ : 0 < δ₀ := hδ₀_mem.1
  let m : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ x : Fin n → ℝ,
    Fin.append ![t] x ∈ A ∧ r = gNorm x}
  have hm_ne : ∀ t ∈ Set.Ioo 0 δ₀, ({r : ℝ | ∃ x : Fin n → ℝ,
      Fin.append ![t] x ∈ A ∧ r = gNorm x}).Nonempty := fun t ht ↦ by
    obtain ⟨x, hx⟩ := hsub ht; exact ⟨gNorm x, x, hx, rfl⟩
  have hm_bdd : ∀ t : ℝ, BddBelow {r : ℝ | ∃ x : Fin n → ℝ,
      Fin.append ![t] x ∈ A ∧ r = gNorm x} := fun _ ↦ ⟨0, by
    rintro _ ⟨x, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  have hm_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ m t := fun t ht ↦
    le_csInf (hm_ne t ht) (by
      rintro _ ⟨x, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hm_le : ∀ (t : ℝ) (x : Fin n → ℝ),
      Fin.append ![t] x ∈ A → m t ≤ gNorm x := fun t x hx ↦ csInf_le (hm_bdd t) ⟨x, hx, rfl⟩
  have hm_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ m (u 0)) :=
    isDefinableFun_fiber_sInf_pi hA_def hB_def (fun _ hw ↦ hB'B hw.2.1) hgNorm_B
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsub
  obtain ⟨γ, δ₂, hδ₂_pos, _, hcurve_ineq, ht_deriv_lim⟩ :=
    exists_curve_deriv_ineq_of_analytic_fiber_pi hPoly hδ₀ hBU hB'B hfU rfl
      hA_def hB_def (fun _ hw ↦ hB'B hw.2.1) hgNorm_B hgNorm_eq
      (fun t _ x hx ↦ ⟨by simpa only [splitRight_append] using hx.2.1,
        by have h := hx.2.2; rw [splitRight_append] at h; exact h⟩)
      hm_def fun t ht ↦ by
        obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hm_ne t ht)
          (lt_add_of_pos_right (m t) ht.1)
        exact ⟨x, hx, by linarith [hm_nonneg t ht]⟩
  obtain ⟨η₁, hη₁_pos, c₁, hc₁_pos, θ₀, hθ₀_mem, hlb_all⟩ :=
    exists_rpow_lb_of_curve_ineq hPoly hδ₀ hδ₂_pos hm_def hm_nonneg hcurve_ineq ht_deriv_lim
  refine ⟨δ', hδ'_pos, η₁, hη₁_pos, c₁, hc₁_pos, θ₀, hθ₀_mem, fun x hx hpos hlt ↦ ?_⟩
  have hxB' : x ∈ B' := hB'_eq ▸ Metric.ball_subset_closedBall hx
  have hmemA : Fin.append ![f x - f x₀] x ∈ A :=
    ⟨hpos, by simpa [splitRight_append] using hxB', by rw [splitRight_append]; rfl⟩
  exact (hlb_all _ ⟨hpos, hlt⟩).trans ((hm_le _ x hmemA).trans (hgNorm_eq x).le)

/-- **Coordinate-space Real-Analytic Kurdyka–Łojasiewicz Theorem**: if `f : (Fin n → ℝ) → ℝ` is
real-analytic at `x₀`, then `(fun x ↦ (f x : EReal))` satisfies `HasTwoSidedLojasiewiczAt` at
`x₀` for some Łojasiewicz exponent `θ ∈ Set.Ico (1 / 2) 1`. -/
theorem hasTwoSidedLojasiewiczAt_of_analyticAt_pi {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x₀ : Fin n → ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      HasTwoSidedLojasiewiczAt (fun x ↦ (f x : EReal)) x₀ θ := by
  obtain ⟨V₀, hV₀, hfV₀⟩ := hf.exists_mem_nhds_analyticOnNhd
  obtain ⟨δ₁, hδ₁, η₁, hη₁, c₁, hc₁, θ₁, hθ₁, hpos_bound⟩ :=
    exists_one_sided_lojasiewicz_of_analyticAt_pi hf
  obtain ⟨δ₂, hδ₂, η₂, hη₂, c₂, hc₂, θ₂, hθ₂, hneg_bound⟩ :=
    exists_one_sided_lojasiewicz_of_analyticAt_pi hf.neg
  let θ : ℝ := max (max θ₁ θ₂) (1 / 2)
  have hθ_half : θ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨le_max_right _ _, max_lt (max_lt hθ₁.2 hθ₂.2) (by norm_num)⟩
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hθ_half.1, hθ_half.2⟩
  let η : ℝ := min (min η₁ η₂) 1
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) one_pos
  let c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨θ, hθ_half, hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm.2
    ⟨hθ_mem, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      V₀ ∩ Metric.ball x₀ (min δ₁ δ₂),
      Filter.inter_mem hV₀ (Metric.ball_mem_nhds x₀ (lt_min hδ₁ hδ₂)),
      η, hη, c, hc, fun y hy _ _ hpos hlt ξ hξ ↦ ?_⟩⟩
  have hy_cd : ContDiffAt ℝ 1 f y := (hfV₀ y hy.1).contDiffAt
  have hξ_eq : ξ = fderiv ℝ f y := by
    rwa [limitingSubdiff_coe_eq_singleton_of_contDiffAt hy_cd, Set.mem_singleton_iff] at hξ
  rw [hξ_eq]
  rw [EReal.toReal_coe, EReal.toReal_coe] at hpos hlt ⊢
  have hy₁ : y ∈ Metric.ball x₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hy.2
  have hy₂ : y ∈ Metric.ball x₀ δ₂ := Metric.ball_subset_ball (min_le_right _ _) hy.2
  have hle1 : |f y - f x₀| ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
  rcases lt_or_gt_of_ne (abs_pos.1 hpos) with hneg | hpos'
  · have hsub_pos : 0 < (-f) y - (-f) x₀ := by change 0 < -f y - -f x₀; linarith
    have habs : |f y - f x₀| = (-f) y - (-f) x₀ := by
      rw [abs_of_neg hneg]; change -(f y - f x₀) = -f y - -f x₀; ring
    have hsub_lt : (-f) y - (-f) x₀ < η₂ :=
      habs ▸ hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hnorm_neg : ‖fderiv ℝ (-f) y‖ = ‖fderiv ℝ f y‖ := by
      rw [show (-f : (Fin n → ℝ) → ℝ) = fun z ↦ -f z from rfl, fderiv_fun_neg, norm_neg]
    have hbound := hnorm_neg ▸ hneg_bound y hy₂ hsub_pos hsub_lt
    have hrpow : ((-f) y - (-f) x₀) ^ θ ≤ ((-f) y - (-f) x₀) ^ θ₂ :=
      Real.rpow_le_rpow_of_exponent_ge hsub_pos (habs ▸ hle1)
        ((le_max_right θ₁ θ₂).trans (le_max_left _ _))
    rw [habs]
    calc c * ((-f) y - (-f) x₀) ^ θ
        ≤ c₂ * ((-f) y - (-f) x₀) ^ θ₂ :=
          mul_le_mul (min_le_right c₁ c₂) hrpow (Real.rpow_nonneg hsub_pos.le _) hc₂.le
      _ ≤ ‖fderiv ℝ f y‖ := hbound
  · have hsub_pos : 0 < f y - f x₀ := hpos'
    have hsub_lt : f y - f x₀ < η₁ := by
      rw [abs_of_pos hsub_pos] at hlt
      exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hbound := hpos_bound y hy₁ hsub_pos hsub_lt
    have hrpow : (f y - f x₀) ^ θ ≤ (f y - f x₀) ^ θ₁ :=
      Real.rpow_le_rpow_of_exponent_ge hsub_pos (by rwa [abs_of_pos hsub_pos] at hle1)
        ((le_max_left θ₁ θ₂).trans (le_max_left _ _))
    rw [abs_of_pos hsub_pos]
    calc c * (f y - f x₀) ^ θ
        ≤ c₁ * (f y - f x₀) ^ θ₁ :=
          mul_le_mul (min_le_left c₁ c₂) hrpow (Real.rpow_nonneg hsub_pos.le _) hc₁.le
      _ ≤ ‖fderiv ℝ f y‖ := hbound

end PiSpaceKL

/-! ### Arbitrary Finite-Dimensional Real Inner Product Spaces -/

section FiniteDimensionalInnerProduct

private lemma hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv_of {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (e : A ≃L[ℝ] B) {a : A} {θ : ℝ}
    (h : HasTwoSidedLojasiewiczAt ψ (e a) θ) :
    HasTwoSidedLojasiewiczAt (ψ ∘ e) a θ := by
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at h ⊢
  rcases h with ⟨hθ, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
  let C : ℝ := ‖(e.symm : B →L[ℝ] A)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨hθ, hbot, htop, e ⁻¹' U, (e.continuous.continuousAt (x := a)).preimage_mem_nhds hU,
    η, hη, c / C, div_pos hc hC_pos, fun y hy hybot hytop hpos hlt ζ hζ ↦ ?_⟩
  dsimp only [Function.comp_apply] at hybot hytop hpos hlt ⊢
  set ξ : B →L[ℝ] ℝ := ζ.comp (e.symm : B →L[ℝ] A)
  have hξ_comp : ξ.comp (e : A →L[ℝ] B) = ζ := by ext v; simp [ξ]
  have hξ_mem : ξ ∈ limitingSubdiff ψ (e y) :=
    (mem_limitingSubdiff_comp_continuousLinearEquiv e).1 (by rwa [hξ_comp])
  have h1 := hkl (e y) hy hybot hytop hpos hlt ξ hξ_mem
  have hnorm : ‖ξ‖ ≤ C * ‖ζ‖ := by
    calc ‖ξ‖ ≤ ‖ζ‖ * ‖(e.symm : B →L[ℝ] A)‖ := ζ.opNorm_comp_le (e.symm : B →L[ℝ] A)
      _ = ‖(e.symm : B →L[ℝ] A)‖ * ‖ζ‖ := mul_comm _ _
      _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg ζ)
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos, mul_comm ‖ζ‖ C]
  exact h1.trans hnorm

/-- Linear-homeomorphism invariance of `VariationalAnalysis.HasTwoSidedLojasiewiczAt`. -/
theorem hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} {θ : ℝ} :
    HasTwoSidedLojasiewiczAt (φ ∘ e) x θ ↔ HasTwoSidedLojasiewiczAt φ (e x) θ := by
  refine ⟨fun h ↦ ?_, hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv_of e⟩
  have hback := hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv_of (ψ := φ ∘ e) e.symm
    (a := e x) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  rwa [hcomp_eq] at hback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Real-Analytic Two-Sided Łojasiewicz Theorem**: if `f : E → ℝ` is real-analytic at `x₀` on a
finite-dimensional real inner product space `E`, then `(fun x ↦ (f x : EReal))` satisfies
`HasTwoSidedLojasiewiczAt` at `x₀` for some exponent `θ ∈ Set.Ico (1 / 2) 1`. -/
theorem hasTwoSidedLojasiewiczAt_of_analyticAt {f : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      HasTwoSidedLojasiewiczAt (fun x ↦ (f x : EReal)) x₀ θ := by
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    ((b.repr.toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ)).symm
  have hf_at : AnalyticAt ℝ f (e (e.symm x₀)) := by simpa using hf
  have hf' : AnalyticAt ℝ (f ∘ (e : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)) (e.symm x₀) :=
    AnalyticAt.compContinuousLinearMap hf_at
  obtain ⟨θ, hθ, hpi⟩ := hasTwoSidedLojasiewiczAt_of_analyticAt_pi hf'
  refine ⟨θ, hθ, ?_⟩
  have h1 := (hasTwoSidedLojasiewiczAt_comp_continuousLinearEquiv
    (φ := fun x ↦ (f x : EReal)) e).1 hpi
  rwa [e.apply_symm_apply] at h1

/-- **Real-Analytic Subdifferential Łojasiewicz Theorem**: if `f : E → ℝ` is real-analytic at `x₀`
on a finite-dimensional real inner product space `E`, then `(fun x ↦ (f x : EReal))` satisfies
`HasSubdiffLojasiewiczAt` at `x₀` for some exponent `θ ∈ Set.Ico (1 / 2) 1`. -/
theorem hasSubdiffLojasiewiczAt_of_analyticAt {f : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal)) x₀ θ := by
  obtain ⟨θ, hθ, h⟩ := hasTwoSidedLojasiewiczAt_of_analyticAt hf
  exact ⟨θ, hθ, h.hasSubdiffLojasiewiczAt (lt_of_lt_of_le (by norm_num) hθ.1)⟩

/-- Every real-analytic function `f : E → ℝ` at `x₀` satisfies `HasLocalTwoSidedKLAt` at `x₀`. -/
theorem hasLocalTwoSidedKLAt_of_analyticAt {f : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) :
    HasLocalTwoSidedKLAt (fun x ↦ (f x : EReal)) x₀ := by
  obtain ⟨θ, _, h⟩ := hasTwoSidedLojasiewiczAt_of_analyticAt hf
  exact h.hasLocalTwoSidedKLAt

/-- Every real-analytic function `f : E → ℝ` at `x₀` satisfies `HasLocalSubdiffKLAt` at `x₀`. -/
theorem hasLocalSubdiffKLAt_of_analyticAt {f : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) :
    HasLocalSubdiffKLAt (fun x ↦ (f x : EReal)) x₀ :=
  (hasLocalTwoSidedKLAt_of_analyticAt hf).hasLocalSubdiffKLAt

/-- Every globally real-analytic function `f : E → ℝ` on a finite-dimensional real inner product
space satisfies `IsTwoSidedKLFun`. -/
theorem isTwoSidedKLFun_of_analyticOnNhd {f : E → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    IsTwoSidedKLFun (fun x ↦ (f x : EReal)) :=
  fun x _ ↦ hasLocalTwoSidedKLAt_of_analyticAt (hf x (Set.mem_univ x))

/-- Every globally real-analytic function `f : E → ℝ` on a finite-dimensional real inner product
space satisfies `IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_of_analyticOnNhd {f : E → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    IsSubdiffKLFun (fun x ↦ (f x : EReal)) :=
  (isTwoSidedKLFun_of_analyticOnNhd hf).isSubdiffKLFun

private lemma rpow_gradient_ineq_of_twoSided {f : E → ℝ} {c_star θ c : ℝ}
    (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) (hc : 0 < c) {x : E}
    (hcd : ContDiffAt ℝ 1 f x)
    (hkl : 0 < |f x - c_star| →
      ∀ ξ ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x, c * |f x - c_star| ^ θ ≤ ‖ξ‖) :
    c ^ θ⁻¹ * |f x - c_star| ≤ ‖gradient f x‖ ^ θ⁻¹ := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  have hβ_pos : 0 < θ⁻¹ := inv_pos.2 hθ_pos
  by_cases hfx : f x = c_star
  · rw [hfx, sub_self, abs_zero, mul_zero]
    exact Real.rpow_nonneg (norm_nonneg _) θ⁻¹
  · have hpos : 0 < |f x - c_star| := abs_pos.2 (sub_ne_zero.2 hfx)
    have hfderiv_mem : fderiv ℝ f x ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x := by
      rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd, Set.mem_singleton_iff]
    have hgrad_norm : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
      rw [← toDual_gradient (𝕜 := ℝ) (f := f) (x := x), LinearIsometryEquiv.norm_map]
    have h1 : c * |f x - c_star| ^ θ ≤ ‖gradient f x‖ :=
      hgrad_norm ▸ hkl hpos (fderiv ℝ f x) hfderiv_mem
    have hpow := Real.rpow_le_rpow
      (mul_nonneg hc.le (Real.rpow_nonneg hpos.le θ)) h1 hβ_pos.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hpos.le θ),
      ← Real.rpow_mul hpos.le, mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one] at hpow
    exact hpow

/-- **Łojasiewicz Gradient Inequality**: if `f : E → ℝ` is real-analytic at `x₀` on a
finite-dimensional real inner product space `E`, then there exist a neighborhood `U ∈ 𝓝 x₀`,
`μ > 0`, and `β ∈ Set.Ioc 1 2` such that `μ * |f x - f x₀| ≤ ‖gradient f x‖ ^ β` for all
`x ∈ U`. -/
theorem exists_lojasiewicz_gradient_ineq_of_analyticAt {f : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ μ > (0 : ℝ), ∃ β ∈ Set.Ioc (1 : ℝ) 2,
      ∀ x ∈ U, μ * |f x - f x₀| ≤ ‖gradient f x‖ ^ β := by
  obtain ⟨θ, hθ, hloj⟩ := hasTwoSidedLojasiewiczAt_of_analyticAt hf
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at hloj
  rcases hloj with ⟨_, _, _, U₁, hU₁, η, hη, c, hc, hkl⟩
  obtain ⟨V₀, hV₀, hfV₀⟩ := hf.exists_mem_nhds_analyticOnNhd
  have hW₀ : {x : E | |f x - f x₀| < η} ∈ 𝓝 x₀ :=
    hf.continuousAt.eventually (Metric.ball_mem_nhds (f x₀) hη)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  let β : ℝ := θ⁻¹
  have hβ_mem : β ∈ Set.Ioc (1 : ℝ) 2 :=
    ⟨(one_lt_inv₀ hθ_pos).2 hθ.2, by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hθ.1⟩
  refine ⟨U₁ ∩ V₀ ∩ {x : E | |f x - f x₀| < η},
    Filter.inter_mem (Filter.inter_mem hU₁ hV₀) hW₀,
    c ^ β, Real.rpow_pos_of_pos hc β, β, hβ_mem, fun x hx ↦ ?_⟩
  dsimp only [β]
  exact rpow_gradient_ineq_of_twoSided hθ hc (hfV₀ x hx.1.2).contDiffAt
    (fun hpos ξ hξ ↦ by
      simpa only [EReal.toReal_coe] using hkl x hx.1.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        hpos hx.2 ξ hξ)

end FiniteDimensionalInnerProduct

/-! ### Uniform Compact Level-Set Łojasiewicz Theorems -/

section CompactUniformKL

private lemma exists_tube_subcover_analytic {E : Type*} [SeminormedAddCommGroup E]
    {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {r : Ω → ℝ} (hr : ∀ x : Ω, 0 < r x) :
    ∃ (s : Finset Ω) (hs : s.Nonempty),
      0 < s.inf' hs (fun x ↦ r x / 2) ∧
      ∀ y, Metric.infDist y Ω < s.inf' hs (fun x ↦ r x / 2) →
        ∃ x ∈ s, y ∈ Metric.ball x.val (r x) := by
  have hcover : Ω ⊆ ⋃ x : Ω, Metric.ball x.val (r x / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.val (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw)
    exact ⟨x, hx⟩
  refine ⟨s, hs_ne, (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr x), fun y hy ↦ ?_⟩
  obtain ⟨w, hwΩ, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs_cover hwΩ)
  refine ⟨x, hxs, ?_⟩
  rw [Metric.mem_ball] at hwx ⊢
  have hε_le : s.inf' hs_ne (fun z ↦ r z / 2) ≤ r x / 2 :=
    Finset.inf'_le (f := fun z ↦ r z / 2) hxs
  have htri : dist y x.val ≤ dist y w + dist w x.val := dist_triangle y w x.val
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform Real-Analytic Two-Sided Kurdyka–Łojasiewicz Theorem**: if `K` is a nonempty compact
subset of a finite-dimensional real inner product space `E` on which `f : E → ℝ` takes the constant
value `c_star` and is real-analytic at every point of `K`, then there exist `ε > 0`, `η > 0`,
`c > 0`, and a uniform exponent `θ ∈ Set.Ico (1 / 2) 1` such that `SatisfiesTwoSidedKLOn` holds
on `{x | Metric.infDist x K < ε}` with profile `TauCeti.lojasiewiczProfile c θ`. -/
theorem exists_uniform_twoSidedLojasiewicz_analytic_of_isCompact {f : E → ℝ} {K : Set E}
    {c_star : ℝ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hconst : ∀ x ∈ K, f x = c_star) (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      SatisfiesTwoSidedKLOn (fun x ↦ (f x : EReal)) {x | Metric.infDist x K < ε} c_star η
        (TauCeti.lojasiewiczProfile c θ) := by
  have hex : ∀ x : K, ∃ (r η c θ : ℝ),
      0 < r ∧ 0 < c ∧ θ ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
        SatisfiesTwoSidedKLOn (fun y ↦ (f y : EReal)) (Metric.ball x.val r) c_star η
          (TauCeti.lojasiewiczProfile c θ) := fun x ↦ by
    obtain ⟨θ, hθ, _, _, _, U, hU, η, c, hc, hsat⟩ :=
      hasTwoSidedLojasiewiczAt_of_analyticAt (hf x.val x.property)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    have htr : ((f x.val : EReal)).toReal = c_star := by
        rw [EReal.toReal_coe, hconst x.val x.property]
    rw [htr] at hsat
    exact ⟨r, η, c, θ, hr, hc, hθ, hsat.mono_set hball⟩
  choose r η c θ hr_pos hc_pos hθ_mem hsat using hex
  obtain ⟨s, hs, hε_pos, htube⟩ := exists_tube_subcover_analytic hK_comp hK_ne hr_pos
  let η₀ : ℝ := min (s.inf' hs fun x ↦ η x) 1
  let c₀ : ℝ := s.sup' hs fun x ↦ c x
  let θ₀ : ℝ := s.sup' hs fun x ↦ θ x
  have hη₀_pos : 0 < η₀ :=
    lt_min ((Finset.lt_inf'_iff hs).2 fun x _ ↦ (hsat x).1.eta_pos) one_pos
  have ⟨x₀, hx₀⟩ := hs
  have hc₀_pos : 0 < c₀ := (hc_pos x₀).trans_le (Finset.le_sup' (f := c) hx₀)
  have hθ₀_half : θ₀ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨(hθ_mem x₀).1.trans (Finset.le_sup' (f := θ) hx₀),
      (Finset.sup'_lt_iff (H := hs)).2 fun x _ ↦ (hθ_mem x).2⟩
  have hθ₀_mem : θ₀ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hθ₀_half.1, hθ₀_half.2⟩
  refine ⟨s.inf' hs (fun x ↦ r x / 2), hε_pos, η₀, hη₀_pos, c₀, hc₀_pos, θ₀, hθ₀_half,
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη₀_pos hc₀_pos hθ₀_mem,
    fun y hy hbot htop hpos hlt ξ hξ ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := htube y hy
  have hη_le : η₀ ≤ η x := (min_le_left _ _).trans (Finset.inf'_le (f := fun z ↦ η z) hxs)
  have h1_le : |(f y : EReal).toReal - c_star| ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
  have hc_le : c x ≤ c₀ := Finset.le_sup' (f := c) hxs
  have hθ_le : θ x ≤ θ₀ := Finset.le_sup' (f := θ) hxs
  have h1 := (hsat x).2 y hyx hbot htop hpos (hlt.trans_le hη_le) ξ hξ
  rw [TauCeti.deriv_lojasiewiczProfile (hθ_mem x).2 hpos] at h1
  rw [TauCeti.deriv_lojasiewiczProfile hθ₀_mem.2 hpos]
  set t : ℝ := |(f y : EReal).toReal - c_star|
  have hrpow : t ^ (-θ x) ≤ t ^ (-θ₀) :=
    Real.rpow_le_rpow_of_exponent_ge hpos h1_le (neg_le_neg hθ_le)
  have hle : c x * t ^ (-θ x) ≤ c₀ * t ^ (-θ₀) :=
    mul_le_mul hc_le hrpow (Real.rpow_pos_of_pos hpos _).le hc₀_pos.le
  exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg ξ))

/-- **Uniform Real-Analytic Łojasiewicz Gradient Inequality**: if `K` is a nonempty compact subset
of a finite-dimensional real inner product space `E` on which `f : E → ℝ` takes the constant value
`c_star` and is real-analytic at every point of `K`, then there exist `ε > 0`, `μ > 0`, and
`β ∈ Set.Ioc 1 2` such that `μ * |f x - c_star| ≤ ‖gradient f x‖ ^ β` whenever
`Metric.infDist x K < ε`. -/
theorem exists_uniform_lojasiewicz_gradient_ineq_of_isCompact {f : E → ℝ} {K : Set E}
    {c_star : ℝ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hconst : ∀ x ∈ K, f x = c_star) (hf : ∀ x ∈ K, AnalyticAt ℝ f x) :
    ∃ ε > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ β ∈ Set.Ioc (1 : ℝ) 2,
      ∀ x, Metric.infDist x K < ε → μ * |f x - c_star| ≤ ‖gradient f x‖ ^ β := by
  obtain ⟨ε₁, hε₁, η, hη, c, hc, θ, hθ, hdes, hkl⟩ :=
    exists_uniform_twoSidedLojasiewicz_analytic_of_isCompact hK_comp hK_ne hconst hf
  have hex : ∀ x : K, ∃ r > (0 : ℝ),
      AnalyticOnNhd ℝ f (Metric.ball x.val r) ∧ ∀ y ∈ Metric.ball x.val r, |f y - c_star| < η := by
    intro x
    obtain ⟨V, hV, hfV⟩ := (hf x.val x.property).exists_mem_nhds_analyticOnNhd
    have hW : {y : E | |f y - c_star| < η} ∈ 𝓝 x.val := by
      rw [← hconst x.val x.property]
      exact (hf x.val x.property).continuousAt.eventually (Metric.ball_mem_nhds (f x.val) hη)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hV hW)
    exact ⟨r, hr, hfV.mono (fun _ hy ↦ (hball hy).1), fun _ hy ↦ (hball hy).2⟩
  choose r hr_pos hr_an hr_val using hex
  obtain ⟨s, hs, hε₂_pos, htube⟩ := exists_tube_subcover_analytic hK_comp hK_ne hr_pos
  let ε : ℝ := min ε₁ (s.inf' hs fun x ↦ r x / 2)
  have hε : 0 < ε := lt_min hε₁ hε₂_pos
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  let β : ℝ := θ⁻¹
  have hβ_mem : β ∈ Set.Ioc (1 : ℝ) 2 :=
    ⟨(one_lt_inv₀ hθ_pos).2 hθ.2, by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hθ.1⟩
  refine ⟨ε, hε, (c⁻¹) ^ β, Real.rpow_pos_of_pos (inv_pos.2 hc) β, β, hβ_mem, fun y hy ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := htube y (hy.trans_le (min_le_right _ _))
  dsimp only [β]
  exact rpow_gradient_ineq_of_twoSided hθ (inv_pos.2 hc) (hr_an x y hyx).contDiffAt
    (fun hpos ξ hξ ↦ by
      have h1 := hkl y (hy.trans_le (min_le_left _ _)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hpos)
        (by simpa only [EReal.toReal_coe] using hr_val x y hyx) ξ hξ
      rw [EReal.toReal_coe, TauCeti.deriv_lojasiewiczProfile hθ.2 hpos,
        Real.rpow_neg hpos.le] at h1
      set t : ℝ := |f y - c_star|
      have htθ_pos : 0 < t ^ θ := Real.rpow_pos_of_pos hpos θ
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.2 hc) htθ_pos).le
      have hlhs : c⁻¹ * t ^ θ * (c * (t ^ θ)⁻¹ * ‖ξ‖) = ‖ξ‖ := by
        field_simp [hc.ne', htθ_pos.ne']
      rw [mul_one, hlhs] at hmul
      exact hmul)

end CompactUniformKL

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` non-semialgebraic real-analytic witness: `x ↦ Real.sin x ^ 2` is globally
real-analytic on `ℝ`, satisfies `HasTwoSidedLojasiewiczAt` at `0` for some `θ ∈ [1 / 2, 1)`,
satisfies `IsTwoSidedKLFun`, and obeys the Łojasiewicz gradient inequality near `0`. -/
theorem exists_nontrivial_analytic_lojasiewicz_sinSq :
    let f : ℝ → ℝ := fun x ↦ Real.sin x ^ 2
    AnalyticOnNhd ℝ f Set.univ ∧
      (∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
        HasTwoSidedLojasiewiczAt (fun x ↦ (f x : EReal)) 0 θ) ∧
      IsTwoSidedKLFun (fun x ↦ (f x : EReal)) ∧
      (∃ U ∈ 𝓝 (0 : ℝ), ∃ μ > (0 : ℝ), ∃ β ∈ Set.Ioc (1 : ℝ) 2,
        ∀ x ∈ U, μ * |f x - f 0| ≤ ‖gradient f x‖ ^ β) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin x ^ 2
  have hf : AnalyticOnNhd ℝ f Set.univ := fun x _ ↦ Real.analyticAt_sin.pow 2
  exact ⟨hf,
    hasTwoSidedLojasiewiczAt_of_analyticAt (hf 0 (Set.mem_univ 0)),
    isTwoSidedKLFun_of_analyticOnNhd hf,
    exists_lojasiewicz_gradient_ineq_of_analyticAt (hf 0 (Set.mem_univ 0))⟩

/-- `x ↦ Real.sin x ^ 2` is not globally definable in `Real.semialgebraicOMinimalStructure`
(witnessing that `AnalyticKL` strictly extends `SemialgebraicKL`). -/
theorem not_isDefinableFun_semialgebraic_sinSq :
    ¬ Real.OMinimalStructure.IsDefinableFun Real.semialgebraicOMinimalStructure Set.univ
      (fun x : Fin 1 → ℝ ↦ Real.sin (x 0) ^ 2) := by
  intro h
  have hzero : Real.OMinimalStructure.IsDefinable Real.semialgebraicOMinimalStructure
      {x : Fin 1 → ℝ | x ∈ Set.univ ∧ Real.sin (x 0) ^ 2 = 0} :=
    IsDefinable.eq_fun h (IsDefinableFun.const (IsDefinable.univ _ 1) 0)
  have hfupi := hzero.isFiniteUnionOfPointsAndIntervals_fin_one
  refine Real.isSemianalytic_and_not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero.2 ?_
  convert hfupi using 1
  ext t
  simp

/-- `[Nontrivial]` smooth sharpness witness: the `C^∞` non-analytic flat function
`f x := if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)` fails the Łojasiewicz gradient inequality at
`0` for every `μ > 0` and `β ∈ Set.Ioc 1 2`, and fails `HasTwoSidedLojasiewiczAt` at `0` for
every `θ ∈ Set.Ico 0 1`. -/
theorem exists_nontrivial_smooth_not_lojasiewicz :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)
    ContDiff ℝ ∞ f ∧
      (∀ U ∈ 𝓝 (0 : ℝ), ∀ μ > (0 : ℝ), ∀ β ∈ Set.Ioc (1 : ℝ) 2,
        ∃ x ∈ U, ‖gradient f x‖ ^ β < μ * |f x - f 0|) ∧
      ∀ θ ∈ Set.Ico (0 : ℝ) 1, ¬ HasTwoSidedLojasiewiczAt (fun x ↦ (f x : EReal)) 0 θ := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else Real.exp (-(x ^ 2)⁻¹)
  have hfeq : f = fun x ↦ expNegInvGlue (x ^ 2) := funext fun x ↦ by
    by_cases hx : x = 0
    · simp [f, hx]
    · have hx2 : ¬ (x ^ 2 ≤ 0) := not_le.2 (sq_pos_of_ne_zero hx)
      simp [f, hx, expNegInvGlue, hx2]
  have hsmooth : ContDiff ℝ ∞ f := by
    rw [hfeq]
    exact expNegInvGlue.contDiff.comp (contDiff_id.pow 2)
  have hgrad_fail : ∀ U ∈ 𝓝 (0 : ℝ), ∀ μ > (0 : ℝ), ∀ β ∈ Set.Ioc (1 : ℝ) 2,
      ∃ x ∈ U, ‖gradient f x‖ ^ β < μ * |f x - f 0| := by
    intro U hU μ hμ β hβ
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
    have hβ1 : 0 < β - 1 := sub_pos.2 hβ.1
    let C : ℝ := 96 / (β - 1) ^ 4
    have hC_pos : 0 < C := div_pos (by norm_num) (pow_pos hβ1 4)
    let x : ℝ := min (min (r / 2) (1 / 2)) (Real.sqrt (μ / (2 * C)))
    have hx_pos : 0 < x :=
      lt_min (lt_min (half_pos hr_pos) (by norm_num)) (Real.sqrt_pos.2 (div_pos hμ (by positivity)))
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hx_lt_one : x < 1 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    have hxU : x ∈ U := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_pos))
    have hfx_pos : 0 < f x := by simp [f, hx_ne, Real.exp_pos]
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv_at : HasDerivAt f ((2 / x ^ 3) * f x) x := by
      have hd_inv : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 / x ^ 3) x := by
        have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hd_neg := (hd_sq.inv (pow_ne_zero 2 hx_ne)).neg
        convert hd_neg using 1
        field_simp [hx_ne]
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2)⁻¹))
          (Real.exp (-(x ^ 2)⁻¹) * (2 / x ^ 3)) x := hd_inv.exp
      refine HasDerivAt.congr_of_eventuallyEq (by simpa [f, hx_ne, mul_comm] using hd_exp) ?_
      filter_upwards [Ioi_mem_nhds hx_pos] with t (ht : 0 < t)
      simp [f, ht.ne']
    have hgrad_norm : ‖gradient f x‖ = (2 / x ^ 3) * f x := by
      rw [gradient_eq_deriv', hderiv_at.deriv, Real.norm_eq_abs,
        abs_of_pos (mul_pos (div_pos two_pos (pow_pos hx_pos 3)) hfx_pos)]
    have hbase_ge1 : 1 ≤ 2 / x ^ 3 := by
      have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx_pos.le hx_lt_one.le
      rw [one_le_div (pow_pos hx_pos 3)]
      linarith
    have hpow_le : (2 / x ^ 3) ^ β ≤ 4 / x ^ 6 := by
      have h2 := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hβ.2
      rw [show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast, div_pow] at h2
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul] using h2
    have hexp_bound : f x ^ (β - 1) ≤ 24 * x ^ 8 / (β - 1) ^ 4 := by
      have harg_nn : 0 ≤ (β - 1) / x ^ 2 := div_nonneg hβ1.le (sq_nonneg x)
      have hfact := Real.pow_div_factorial_le_exp _ harg_nn 4
      have h4fact : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4fact, div_pow, ← pow_mul] at hfact
      have hexp_pos : 0 < Real.exp ((β - 1) / x ^ 2) := Real.exp_pos _
      have hfx_eq : f x ^ (β - 1) = (Real.exp ((β - 1) / x ^ 2))⁻¹ := by
        simp only [f, hx_ne, ↓reduceIte, ← Real.exp_mul, ← Real.exp_neg]
        congr 1; field_simp [hx_ne]
      rw [hfx_eq, inv_le_comm₀ hexp_pos (by positivity)]
      calc (24 * x ^ 8 / (β - 1) ^ 4)⁻¹ = ((β - 1) ^ 4 / x ^ 8) / 24 := by rw [inv_div]; ring
        _ ≤ Real.exp ((β - 1) / x ^ 2) := hfact
    have hratio_lt : (2 / x ^ 3) ^ β * f x ^ (β - 1) < μ := by
      have hx_sq : x ^ 2 ≤ μ / (2 * C) := by
        have hle := (min_le_right _ _ : x ≤ Real.sqrt (μ / (2 * C)))
        calc x ^ 2 ≤ (Real.sqrt (μ / (2 * C))) ^ 2 :=
              sq_le_sq' (by linarith [hx_pos]) hle
          _ = μ / (2 * C) := Real.sq_sqrt (div_pos hμ (by positivity)).le
      have hprod : (2 / x ^ 3) ^ β * f x ^ (β - 1) ≤ C * x ^ 2 := by
        calc (2 / x ^ 3) ^ β * f x ^ (β - 1)
            ≤ (4 / x ^ 6) * (24 * x ^ 8 / (β - 1) ^ 4) :=
              mul_le_mul hpow_le hexp_bound (Real.rpow_nonneg hfx_pos.le _) (by positivity)
          _ = C * x ^ 2 := by dsimp [C]; field_simp [hx_ne, hβ1.ne']; ring
      have hCx2 : C * x ^ 2 ≤ μ / 2 := by
        calc C * x ^ 2 ≤ C * (μ / (2 * C)) := mul_le_mul_of_nonneg_left hx_sq hC_pos.le
          _ = μ / 2 := by field_simp [hC_pos.ne']
      linarith
    refine ⟨x, hxU, ?_⟩
    rw [hgrad_norm, Real.mul_rpow (div_pos two_pos (pow_pos hx_pos 3)).le hfx_pos.le,
      hf0, sub_zero, abs_of_pos hfx_pos]
    have hfx_split : f x ^ β = f x ^ (β - 1) * f x := by
      rw [← Real.rpow_add_one hfx_pos.ne', sub_add_cancel]
    rw [hfx_split, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hratio_lt hfx_pos
  refine ⟨hsmooth, hgrad_fail, fun θ hθ hloj ↦ ?_⟩
  let θ' : ℝ := max θ (1 / 2)
  have hθ' : θ' ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_max_right _ _, max_lt hθ.2 (by norm_num)⟩
  have hloj' : HasTwoSidedLojasiewiczAt (fun x ↦ (f x : EReal)) 0 θ' :=
    hloj.mono_exponent (le_max_left _ _) hθ'.2
  rw [hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at hloj'
  rcases hloj' with ⟨_, _, _, U, hU, η, hη, c, hc, hkl⟩
  have hW : {x : ℝ | |f x - f 0| < η} ∈ 𝓝 (0 : ℝ) :=
    hsmooth.continuous.continuousAt.eventually (Metric.ball_mem_nhds (f 0) hη)
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by norm_num) hθ'.1
  let β : ℝ := θ'⁻¹
  have hβ_mem : β ∈ Set.Ioc (1 : ℝ) 2 :=
    ⟨(one_lt_inv₀ hθ'_pos).2 hθ'.2, by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hθ'.1⟩
  obtain ⟨x, hx, hlt⟩ := hgrad_fail (U ∩ {x : ℝ | |f x - f 0| < η})
    (Filter.inter_mem hU hW) (c ^ β) (Real.rpow_pos_of_pos hc β) β hβ_mem
  have hcd1 : ContDiffAt ℝ 1 f x := (hsmooth.of_le (by simp)).contDiffAt
  have hle := rpow_gradient_ineq_of_twoSided (f := f) (c_star := f 0) (x := x) hθ' hc hcd1
    (fun hpos ξ hξ ↦ by
      simpa only [EReal.toReal_coe] using hkl x hx.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (by simpa only [EReal.toReal_coe] using hpos)
        (by simpa only [EReal.toReal_coe] using (show |f x - f 0| < η from hx.2)) ξ hξ)
  dsimp only [β] at hlt
  linarith

end Witnesses

end VariationalAnalysis
