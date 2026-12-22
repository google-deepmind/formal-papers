module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder Approximation and Operator Stability for Piecewise Linear Interpolation

This module develops quantitative Hölder approximation and operator-stability estimates for the
piecewise linear interpolant `IntervalSubdivision.piecewiseLinear` on compact real intervals
`Set.Icc a b` (`a < b`) with values in real normed and Banach spaces `E`.

## Main declarations

- `IntervalSubdivision.mesh_pos_of_lt`, `IntervalSubdivision.uniform_cell_length`,
  `IntervalSubdivision.piecewiseLinear_sub_apply_sub_eq`: positivity of `P.mesh` for `a < b`,
  exact uniform cell length `(b - a) / N`, and the fundamental cell error difference identity.
- `IntervalSubdivision.norm_piecewiseLinear_sub_le_of_holderOnWith`,
  `IntervalSubdivision.norm_piecewiseLinear_sub_le_of_hasDerivWithinAt_holderOnWith`: uniform
  ($L^\infty$) error bounds `2 ^ (-γ) * K * P.mesh ^ γ` for `γ`-Hölder functions and
  `2 ^ (-2) * K * P.mesh ^ (1 + γ)` for functions with `γ`-Hölder derivative.
- `IntervalSubdivision.holderOnWith_piecewiseLinear_sub_of_holderOnWith`,
  `IntervalSubdivision.holderOnWith_piecewiseLinear_sub_of_hasDerivWithinAt_holderOnWith`:
  `γ`-Hölder seminorm error bounds `2 ^ (2 - γ) * K * P.mesh ^ (β - γ)` (`0 < γ ≤ β ≤ 1`) and
  `2 ^ (1 - γ) * K * P.mesh ^ (1 + β - γ)` (`0 < β`, `0 < γ ≤ 1`).
- `IntervalSubdivision.holderOnWith_piecewiseLinear`,
  `IntervalSubdivision.holderOnWith_uniform_piecewiseLinear`,
  `IntervalSubdivision.uniformPiecewiseLinearCLM`,
  `IntervalSubdivision.uniformPiecewiseLinearCLM_def`,
  `IntervalSubdivision.uniformPiecewiseLinearCLM_apply`,
  `IntervalSubdivision.uniformPiecewiseLinearCLM_apply_node`,
  `IntervalSubdivision.uniformPiecewiseLinearCLM_comp_self`,
  `IntervalSubdivision.norm_toBoundedContinuousFunction_uniformPiecewiseLinearCLM_le`,
  `IntervalSubdivision.nnHolderNorm_uniformPiecewiseLinearCLM_le`,
  `IntervalSubdivision.norm_uniformPiecewiseLinearCLM_le`: `HolderOnWith` stability and the
  bounded linear projection `uniformPiecewiseLinearCLM` on `TauCeti.HolderSpace γ (Set.Icc a b) E`
  with operator norm bound `1 + 2 ^ (1 - γ)`.
- `IntervalSubdivision.uniformPiecewiseLinearCLM_const`,
  `IntervalSubdivision.piecewiseLinear_affine_eqOn`,
  `IntervalSubdivision.uniformPiecewiseLinearCLM_affine`,
  `IntervalSubdivision.holderOnWith_sub_left_rpow`, `IntervalSubdivision.cuspHolder`,
  `IntervalSubdivision.norm_piecewiseLinear_cusp_two_midpoint`,
  `IntervalSubdivision.uniformPiecewiseLinearCLM_cusp_two_midpoint`,
  `IntervalSubdivision.norm_piecewiseLinear_sub_cusp_sharp`,
  `IntervalSubdivision.norm_piecewiseLinear_sub_half_sq_two_midpoint`: constant/affine
  reproduction and non-vacuity/sharpness witnesses on `N = 2` uniform grids.

## References

* Josefa Caballero, Hanna Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani,
  *Functional equation arising in behavioral sciences: solvability and collocation scheme in
  Hölder spaces*, arXiv:2502.15324 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal Topology Interval

namespace IntervalSubdivision

/-! ### Private scalar, cell-splitting, and calculus helpers -/

private lemma concave_rpow_symm_le {x γ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) : (1 - x) * x ^ γ + x * (1 - x) ^ γ ≤ (2 : ℝ) ^ (-γ) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hconc := (Real.concaveOn_rpow hγ0 hγ1).2
    (mem_Ici.mpr hx0) (mem_Ici.mpr hx1) hx1 hx0 (by ring)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 - x) * x + x * (1 - x) ≤ (2 : ℝ)⁻¹ := by
    nlinarith [sq_nonneg (x - 2⁻¹)]
  have hle : ((1 - x) * x + x * (1 - x)) ^ γ ≤ ((2 : ℝ)⁻¹) ^ γ :=
    Real.rpow_le_rpow (by positivity) hmid hγ0
  rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at hle
  exact hconc.trans hle

private lemma rpow_add_rpow_le {A B C γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hABC : A + B ≤ C)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : A ^ γ + B ^ γ ≤ (2 : ℝ) ^ (1 - γ) * C ^ γ := by
  have hconc := (Real.concaveOn_rpow hγ0 hγ1).2 (mem_Ici.mpr hA) (mem_Ici.mpr hB)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hsum : A ^ γ + B ^ γ ≤ 2 * (2⁻¹ * (A + B)) ^ γ := by
    have hmul : 2⁻¹ * A + 2⁻¹ * B = 2⁻¹ * (A + B) := by ring
    rw [hmul] at hconc
    linarith
  have hC : 0 ≤ C := (add_nonneg hA hB).trans hABC
  have hle : (2⁻¹ * (A + B)) ^ γ ≤ (2⁻¹ * C) ^ γ :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hABC (by norm_num)) hγ0
  have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ ^ γ = (2 : ℝ) ^ (1 - γ) := by
    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), sub_eq_add_neg,
      Real.rpow_add (by norm_num), Real.rpow_one]
  calc
    A ^ γ + B ^ γ ≤ 2 * (2⁻¹ * C) ^ γ := hsum.trans (by gcongr)
    _ = 2 * ((2 : ℝ)⁻¹ ^ γ * C ^ γ) := by rw [Real.mul_rpow (by norm_num) hC]
    _ = (2 : ℝ) ^ (1 - γ) * C ^ γ := by rw [← mul_assoc, h2]

private lemma div_mul_rpow_le_rpow {u v Δ β : ℝ} (hu0 : 0 ≤ u) (huΔ : u ≤ Δ)
    (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ) (hΔ : 0 < Δ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (u / Δ) * v ^ β ≤ u ^ β := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [zero_div, zero_mul]
    exact Real.rpow_nonneg le_rfl β
  · have h1 : v ^ β ≤ Δ ^ β := Real.rpow_le_rpow hv0 hvΔ hβ0
    have h2 : (u / Δ) * Δ ^ β = u * Δ ^ (β - 1) := by
      rw [div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← Real.rpow_neg_one Δ, ← Real.rpow_add hΔ, neg_add_eq_sub]
    have h3 : Δ ^ (β - 1) ≤ u ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hu_pos huΔ (sub_nonpos.mpr hβ1)
    have h4 : u * u ^ (β - 1) = u ^ β := by
      calc
        u * u ^ (β - 1) = u ^ (1 : ℝ) * u ^ (β - 1) := by rw [Real.rpow_one]
        _ = u ^ (1 + (β - 1)) := (Real.rpow_add hu_pos _ _).symm
        _ = u ^ β := by ring_nf
    calc
      (u / Δ) * v ^ β ≤ (u / Δ) * Δ ^ β := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = u * Δ ^ (β - 1) := h2
      _ ≤ u * u ^ (β - 1) := mul_le_mul_of_nonneg_left h3 hu0
      _ = u ^ β := h4

private lemma rpow_le_rpow_mul_rpow {d m β γ : ℝ} (hd0 : 0 ≤ d) (hdm : d ≤ m)
    (hγ0 : 0 < γ) (hγβ : γ ≤ β) : d ^ β ≤ m ^ (β - γ) * d ^ γ := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · have hβ0 : β ≠ 0 := (hγ0.trans_le hγβ).ne'
    simp [Real.zero_rpow hβ0, Real.zero_rpow hγ0.ne']
  · have hsub : d ^ (β - γ) ≤ m ^ (β - γ) :=
      Real.rpow_le_rpow hd0 hdm (sub_nonneg.mpr hγβ)
    calc
      d ^ β = d ^ ((β - γ) + γ) := by rw [sub_add_cancel]
      _ = d ^ (β - γ) * d ^ γ := Real.rpow_add hd_pos _ _
      _ ≤ m ^ (β - γ) * d ^ γ := mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hd0 γ)

private lemma holderOnWith_Icc_of_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {C γ : ℝ≥0} {f : ℝ → E}
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖f t - f s‖ ≤ C * (t - s) ^ (γ : ℝ)) :
    HolderOnWith C γ f (Icc a b) := by
  refine HolderOnWith.of_dist_le fun s hs t ht ↦ ?_
  rcases le_total s t with hst | hts
  · rw [dist_comm (f s) (f t), dist_eq_norm, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h s hs t ht hst
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h t ht s hs hts

private lemma exists_cells_ordered {a b : ℝ} (P : IntervalSubdivision a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∃ i : Fin P.n, s ∈ Icc (P.pts i.castSucc) (P.pts i.succ) ∧
        t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) ∨
      (∃ i j : Fin P.n, i < j ∧ s ∈ Icc (P.pts i.castSucc) (P.pts i.succ) ∧
        t ∈ Icc (P.pts j.castSucc) (P.pts j.succ)) := by
  obtain ⟨i, hi⟩ := P.exists_mem_Icc hs
  obtain ⟨j, hj⟩ := P.exists_mem_Icc ht
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inr ⟨i, j, hij, hi, hj⟩
  · exact Or.inl ⟨i, hi, hj⟩
  · have hpts : P.pts j.succ ≤ P.pts i.castSucc := P.monotone (Fin.succ_le_castSucc_iff.mpr hji)
    have hts : t ≤ s := hj.2.trans (hpts.trans hi.1)
    rcases le_antisymm hst hts with rfl
    exact Or.inl ⟨i, hi, hi⟩

private lemma norm_piecewiseLinear_sub_le_combo {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : IntervalSubdivision a b) (u : ℝ → E) (i : Fin P.n) {t : ℝ}
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    let x := (t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)
    ‖P.piecewiseLinear u t - u t‖ ≤
      (1 - x) * ‖u (P.pts i.castSucc) - u t‖ + x * ‖u (P.pts i.succ) - u t‖ := by
  intro x
  have hx : x ∈ Icc (0 : ℝ) 1 := P.subintervalRatio_mem_Icc i ht
  rw [P.piecewiseLinear_eq_lineMap u i ht, AffineMap.lineMap_apply_module]
  have hsum : u t = (1 - x) • u t + x • u t := by
    rw [← add_smul, sub_add_cancel, one_smul]
  conv_lhs =>
    rw [hsum, sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ← smul_sub, ← smul_sub]
  calc
    ‖(1 - x) • (u (P.pts i.castSucc) - u t) + x • (u (P.pts i.succ) - u t)‖
        ≤ ‖(1 - x) • (u (P.pts i.castSucc) - u t)‖ + ‖x • (u (P.pts i.succ) - u t)‖ :=
      norm_add_le _ _
    _ = (1 - x) * ‖u (P.pts i.castSucc) - u t‖ + x * ‖u (P.pts i.succ) - u t‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hx.2),
        Real.norm_of_nonneg hx.1]

private lemma norm_piecewiseLinear_sub_le_endpoints {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : IntervalSubdivision a b) {K β : ℝ≥0} (hβ1 : β ≤ 1)
    {u : ℝ → E} (hu : HolderOnWith K β u (Icc a b)) (i : Fin P.n) {t : ℝ}
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    ‖P.piecewiseLinear u t - u t‖ ≤ 2 * K * (t - P.pts i.castSucc) ^ (β : ℝ) ∧
      ‖P.piecewiseLinear u t - u t‖ ≤ 2 * K * (P.pts i.succ - t) ^ (β : ℝ) := by
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ ht.2) ht.1
    rw [hteq, P.piecewiseLinear_pts, sub_self, norm_zero, sub_self, ← heq, sub_self]
    have hr0 : (0 : ℝ) ≤ (0 : ℝ) ^ (β : ℝ) := Real.rpow_nonneg le_rfl _
    exact ⟨mul_nonneg (by positivity) hr0, mul_nonneg (by positivity) hr0⟩
  · have hΔ : 0 < P.pts i.succ - P.pts i.castSucc := sub_pos.mpr hlt
    have htIcc : t ∈ Icc a b :=
      ⟨(P.pts_mem_Icc i.castSucc).1.trans ht.1, ht.2.trans (P.pts_mem_Icc i.succ).2⟩
    have h0 : ‖u (P.pts i.castSucc) - u t‖ ≤ K * (t - P.pts i.castSucc) ^ (β : ℝ) := by
      simpa only [← dist_eq_norm, Real.dist_eq, abs_sub_comm (P.pts i.castSucc) t,
        abs_of_nonneg (sub_nonneg.mpr ht.1)] using
        hu.dist_le (P.pts_mem_Icc i.castSucc) htIcc
    have h1 : ‖u (P.pts i.succ) - u t‖ ≤ K * (P.pts i.succ - t) ^ (β : ℝ) := by
      simpa only [← dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
        hu.dist_le (P.pts_mem_Icc i.succ) htIcc
    set x := (t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)
    have hx : x ∈ Icc (0 : ℝ) 1 := P.subintervalRatio_mem_Icc i ht
    have hcombo := P.norm_piecewiseLinear_sub_le_combo u i ht
    have hbase : ‖P.piecewiseLinear u t - u t‖ ≤
        (1 - x) * (K * (t - P.pts i.castSucc) ^ (β : ℝ)) +
          x * (K * (P.pts i.succ - t) ^ (β : ℝ)) :=
      hcombo.trans (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hx.2))
        (mul_le_mul_of_nonneg_left h1 hx.1))
    have h1mx : 1 - x = (P.pts i.succ - t) / (P.pts i.succ - P.pts i.castSucc) := by
      dsimp only [x]; field_simp [hΔ.ne']; ring
    have hleft_div : x * (P.pts i.succ - t) ^ (β : ℝ) ≤ (t - P.pts i.castSucc) ^ (β : ℝ) :=
      div_mul_rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _)
        (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 _) hΔ β.coe_nonneg hβ1
    have hright_div : (1 - x) * (t - P.pts i.castSucc) ^ (β : ℝ) ≤
        (P.pts i.succ - t) ^ (β : ℝ) := by
      rw [h1mx]
      exact div_mul_rpow_le_rpow (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 _)
        (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _) hΔ β.coe_nonneg hβ1
    have h1mx_le : (1 - x) * (t - P.pts i.castSucc) ^ (β : ℝ) ≤
        (t - P.pts i.castSucc) ^ (β : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hx.1)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
    have hx_le : x * (P.pts i.succ - t) ^ (β : ℝ) ≤ (P.pts i.succ - t) ^ (β : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
    constructor
    · calc
        ‖P.piecewiseLinear u t - u t‖ ≤ K * ((1 - x) * (t - P.pts i.castSucc) ^ (β : ℝ) +
            x * (P.pts i.succ - t) ^ (β : ℝ)) := by
          refine hbase.trans_eq ?_; ring
        _ ≤ K * ((t - P.pts i.castSucc) ^ (β : ℝ) + (t - P.pts i.castSucc) ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1mx_le hleft_div) K.coe_nonneg
        _ = 2 * K * (t - P.pts i.castSucc) ^ (β : ℝ) := by ring
    · calc
        ‖P.piecewiseLinear u t - u t‖ ≤ K * ((1 - x) * (t - P.pts i.castSucc) ^ (β : ℝ) +
            x * (P.pts i.succ - t) ^ (β : ℝ)) := by
          refine hbase.trans_eq ?_; ring
        _ ≤ K * ((P.pts i.succ - t) ^ (β : ℝ) + (P.pts i.succ - t) ^ (β : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hright_div hx_le) K.coe_nonneg
        _ = 2 * K * (P.pts i.succ - t) ^ (β : ℝ) := by ring

private lemma intervalIntegrable_comp_affine_unit {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u' : ℝ → E} (hu' : ContinuousOn u' (Icc a b))
    {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
    IntervalIntegrable (fun ξ : ℝ ↦ u' (p + (q - p) * ξ)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  refine hu'.comp (by fun_prop) fun ξ hξ ↦ ?_
  have hq_p : 0 ≤ q - p := sub_nonneg.mpr hpq
  exact ⟨hp.1.trans (le_add_of_nonneg_right (mul_nonneg hq_p hξ.1)),
    (add_le_add_right (mul_le_of_le_one_right hq_p hξ.2) p).trans (by linarith [hq.2])⟩

private lemma sub_eq_smul_integral_unit {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u u' : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : ContinuousOn u' (Icc a b))
    {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
    u q - u p = (q - p) • ∫ ξ in (0 : ℝ)..1, u' (p + (q - p) * ξ) := by
  have hcont_u : ContinuousOn u (Icc p q) := fun x hx ↦
    (hu x (Icc_subset_Icc hp.1 hq.2 hx)).continuousWithinAt.mono (Icc_subset_Icc hp.1 hq.2)
  have hderiv : ∀ x ∈ Ioo p q, HasDerivAt u (u' x) x := fun x hx ↦
    (hu x ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩).hasDerivAt
      (Icc_mem_nhds (hp.1.trans_lt hx.1) (hx.2.trans_le hq.2))
  have hint : IntervalIntegrable u' volume p q :=
    (hu'.mono (Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc hpq
  have hftc : ∫ y in p..q, u' y = u q - u p :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hcont_u hderiv hint
  have hsub : (q - p) • ∫ ξ in (0 : ℝ)..1, u' (p + (q - p) * ξ) = ∫ y in p..q, u' y := by
    simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
      intervalIntegral.smul_integral_comp_add_mul u' (q - p) p (a := 0) (b := 1)
  exact (hsub.trans hftc).symm

/-! ### Mesh positivity, uniform cell length, and cell error difference identity -/

section GridHelpers

/-- Every finite subdivision `P` of a nondegenerate interval `[a, b]` (`a < b`) has strictly
positive mesh `0 < P.mesh`. -/
theorem mesh_pos_of_lt {a b : ℝ} (hab : a < b) (P : IntervalSubdivision a b) : 0 < P.mesh := by
  by_contra! hle
  have hsum : (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ (P.sub_le_mesh i).trans hle
  have htel : (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) = b - a :=
    Order.sum_sub_apply_of_endpoints id P.pts_zero P.pts_last
  linarith

/-- Every cell of the uniform `N`-cell subdivision of `[a, b]` has length `(b - a) / N`. -/
theorem uniform_cell_length {a b : ℝ} (hab : a ≤ b) (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (uniform hab N hN).pts i.succ - (uniform hab N hN).pts i.castSucc = (b - a) / N := by
  simp only [uniform_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Fundamental cell error difference identity on `[P.pts i.castSucc, P.pts i.succ]` (when
`P.pts i.castSucc < P.pts i.succ`): for `e := P.piecewiseLinear u - u`,
`e t - e s = Δ⁻¹ • ((t - s) • (u t₁ - u t₀) - Δ • (u t - u s))`. -/
theorem piecewiseLinear_sub_apply_sub_eq {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : IntervalSubdivision a b) (u : ℝ → E) (i : Fin P.n)
    (hlt : P.pts i.castSucc < P.pts i.succ)
    {t s : ℝ} (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ))
    (hs : s ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    (P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s =
      (P.pts i.succ - P.pts i.castSucc)⁻¹ •
        ((t - s) • (u (P.pts i.succ) - u (P.pts i.castSucc)) -
          (P.pts i.succ - P.pts i.castSucc) • (u t - u s)) := by
  set Δ := P.pts i.succ - P.pts i.castSucc
  have hΔ : Δ ≠ 0 := (sub_pos.mpr hlt).ne'
  have hPL : P.piecewiseLinear u t - P.piecewiseLinear u s =
      ((t - s) / Δ) • (u (P.pts i.succ) - u (P.pts i.castSucc)) := by
    rw [P.piecewiseLinear_eq_lineMap u i ht, P.piecewiseLinear_eq_lineMap u i hs,
      AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
      add_sub_add_right_eq_sub, ← sub_smul]
    congr 1
    dsimp only [Δ]
    field_simp [hΔ]
    ring
  have hu_eq : u t - u s = Δ⁻¹ • (Δ • (u t - u s)) := by
    rw [smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  calc
    (P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s
        = (P.piecewiseLinear u t - P.piecewiseLinear u s) - (u t - u s) := by
      simp only [Pi.sub_apply]; abel
    _ = Δ⁻¹ • ((t - s) • (u (P.pts i.succ) - u (P.pts i.castSucc))) -
          Δ⁻¹ • (Δ • (u t - u s)) := by
      rw [hPL, div_eq_inv_mul, ← smul_smul, ← hu_eq]
    _ = Δ⁻¹ • ((t - s) • (u (P.pts i.succ) - u (P.pts i.castSucc)) - Δ • (u t - u s)) :=
      (smul_sub _ _ _).symm

end GridHelpers

/-! ### Uniform ($L^\infty$) interpolation error bounds -/

section UniformBounds

/-- Uniform ($L^\infty$) error bound for piecewise linear interpolation of a `γ`-Hölder map on
`Set.Icc a b` (`a < b`, `0 < γ ≤ 1`):
`‖P.piecewiseLinear u t - u t‖ ≤ 2 ^ (-γ) * K * P.mesh ^ γ`. -/
theorem norm_piecewiseLinear_sub_le_of_holderOnWith {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (P : IntervalSubdivision a b) {K γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {u : ℝ → E} (hu : HolderOnWith K γ u (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖P.piecewiseLinear u t - u t‖ ≤ (2 : ℝ) ^ (-(γ : ℝ)) * K * P.mesh ^ (γ : ℝ) := by
  have hm_pos : 0 < P.mesh := P.mesh_pos_of_lt hab
  obtain ⟨i, hti⟩ := P.exists_mem_Icc ht
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ hti.2) hti.1
    rw [hteq, P.piecewiseLinear_pts, sub_self, norm_zero]
    positivity
  · have hΔ : 0 < P.pts i.succ - P.pts i.castSucc := sub_pos.mpr hlt
    set Δ := P.pts i.succ - P.pts i.castSucc
    set x := (t - P.pts i.castSucc) / Δ
    have hx : x ∈ Icc (0 : ℝ) 1 := P.subintervalRatio_mem_Icc i hti
    have h0 : ‖u (P.pts i.castSucc) - u t‖ ≤ K * Δ ^ (γ : ℝ) * x ^ (γ : ℝ) := by
      have hd := hu.dist_le (P.pts_mem_Icc i.castSucc) ht
      rw [dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hti.1)] at hd
      have htx : t - P.pts i.castSucc = Δ * x := by
        dsimp only [x]; field_simp [hΔ.ne']
      rw [htx, Real.mul_rpow hΔ.le hx.1] at hd
      linarith
    have h1 : ‖u (P.pts i.succ) - u t‖ ≤ K * Δ ^ (γ : ℝ) * (1 - x) ^ (γ : ℝ) := by
      have hd := hu.dist_le (P.pts_mem_Icc i.succ) ht
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hti.2)] at hd
      have htx : P.pts i.succ - t = Δ * (1 - x) := by
        dsimp only [x]; field_simp [hΔ.ne']; ring
      rw [htx, Real.mul_rpow hΔ.le (sub_nonneg.mpr hx.2)] at hd
      linarith
    have hcombo := P.norm_piecewiseLinear_sub_le_combo u i hti
    have hconc := concave_rpow_symm_le hx hγ0.le hγ1
    have hmesh : Δ ^ (γ : ℝ) ≤ P.mesh ^ (γ : ℝ) :=
      Real.rpow_le_rpow hΔ.le (P.sub_le_mesh i) γ.coe_nonneg
    calc
      ‖P.piecewiseLinear u t - u t‖
          ≤ (1 - x) * (K * Δ ^ (γ : ℝ) * x ^ (γ : ℝ)) +
              x * (K * Δ ^ (γ : ℝ) * (1 - x) ^ (γ : ℝ)) :=
        hcombo.trans (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hx.2))
          (mul_le_mul_of_nonneg_left h1 hx.1))
      _ = K * Δ ^ (γ : ℝ) * ((1 - x) * x ^ (γ : ℝ) + x * (1 - x) ^ (γ : ℝ)) := by ring
      _ ≤ K * Δ ^ (γ : ℝ) * (2 : ℝ) ^ (-(γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hconc (by positivity)
      _ = (2 : ℝ) ^ (-(γ : ℝ)) * K * Δ ^ (γ : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (-(γ : ℝ)) * K * P.mesh ^ (γ : ℝ) :=
        mul_le_mul_of_nonneg_left hmesh (by positivity)

/-- Uniform ($L^\infty$) error bound for piecewise linear interpolation of a `C^{1,γ}` map into a
real Banach space `E` on `Set.Icc a b` (`a < b`, `0 < γ`):
`‖P.piecewiseLinear u t - u t‖ ≤ 2 ^ (-2 : ℝ) * K * P.mesh ^ (1 + γ)`. -/
theorem norm_piecewiseLinear_sub_le_of_hasDerivWithinAt_holderOnWith {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hab : a < b) (P : IntervalSubdivision a b) {K γ : ℝ≥0}
    (hγ0 : 0 < γ) {u u' : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : HolderOnWith K γ u' (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖P.piecewiseLinear u t - u t‖ ≤ (2 : ℝ) ^ (-2 : ℝ) * K * P.mesh ^ (1 + (γ : ℝ)) := by
  have hm_pos : 0 < P.mesh := P.mesh_pos_of_lt hab
  obtain ⟨i, hti⟩ := P.exists_mem_Icc ht
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ hti.2) hti.1
    rw [hteq, P.piecewiseLinear_pts, sub_self, norm_zero]
    positivity
  · set t₀ := P.pts i.castSucc
    set t₁ := P.pts i.succ
    set Δ := t₁ - t₀
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hu'_cont : ContinuousOn u' (Icc a b) := hu'.continuousOn hγ0
    have ht₀ : t₀ ∈ Icc a b := P.pts_mem_Icc i.castSucc
    have ht₁ : t₁ ∈ Icc a b := P.pts_mem_Icc i.succ
    have hftc_l : u t - u t₀ = (t - t₀) • ∫ ξ in (0 : ℝ)..1, u' (t₀ + (t - t₀) * ξ) :=
      sub_eq_smul_integral_unit hu hu'_cont ht₀ ht hti.1
    have hftc_r : u t₁ - u t = (t₁ - t) • ∫ ξ in (0 : ℝ)..1, u' (t + (t₁ - t) * ξ) :=
      sub_eq_smul_integral_unit hu hu'_cont ht ht₁ hti.2
    set x := (t - t₀) / Δ
    have h1mx : 1 - x = (t₁ - t) / Δ := by dsimp only [x]; field_simp [hΔ.ne']; ring
    set c := (t - t₀) * (t₁ - t) / Δ
    have hc_l : (1 - x) * (t - t₀) = c := by rw [h1mx]; dsimp only [c]; ring
    have hc_r : x * (t₁ - t) = c := by dsimp only [x, c]; ring
    have hint_l : IntervalIntegrable (fun ξ : ℝ ↦ u' (t₀ + (t - t₀) * ξ)) volume 0 1 :=
      intervalIntegrable_comp_affine_unit hu'_cont ht₀ ht hti.1
    have hint_r : IntervalIntegrable (fun ξ : ℝ ↦ u' (t + (t₁ - t) * ξ)) volume 0 1 :=
      intervalIntegrable_comp_affine_unit hu'_cont ht ht₁ hti.2
    have herr : P.piecewiseLinear u t - u t =
        c • ∫ ξ in (0 : ℝ)..1, (u' (t + (t₁ - t) * ξ) - u' (t₀ + (t - t₀) * ξ)) := by
      rw [P.piecewiseLinear_eq_lineMap u i hti, AffineMap.lineMap_apply_module]
      have hsum : u t = (1 - x) • u t + x • u t := by rw [← add_smul, sub_add_cancel, one_smul]
      conv_lhs =>
        rw [hsum, sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg,
          ← smul_sub, ← smul_sub, ← neg_sub (u t) (u t₀), smul_neg, hftc_l, hftc_r,
          smul_smul, smul_smul, hc_l, hc_r, ← smul_neg, ← smul_add, add_comm, ← sub_eq_add_neg,
          ← intervalIntegral.integral_sub hint_r hint_l]
    have hbd : ∀ ξ ∈ Ι (0 : ℝ) 1,
        ‖u' (t + (t₁ - t) * ξ) - u' (t₀ + (t - t₀) * ξ)‖ ≤ K * Δ ^ (γ : ℝ) := by
      intro ξ hξ
      rw [uIoc_of_le zero_le_one] at hξ
      have hξ_Icc : ξ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hξ
      have hp1 : t + (t₁ - t) * ξ ∈ Icc a b :=
        ⟨ht.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hti.2) hξ_Icc.1)),
          (add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr hti.2) hξ_Icc.2) t).trans
            (by linarith [ht₁.2])⟩
      have hp2 : t₀ + (t - t₀) * ξ ∈ Icc a b :=
        ⟨ht₀.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hti.1) hξ_Icc.1)),
          (add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr hti.1) hξ_Icc.2) t₀).trans
            (by linarith [ht.2])⟩
      have hdiff_nonneg : 0 ≤ (t + (t₁ - t) * ξ) - (t₀ + (t - t₀) * ξ) := by
        nlinarith [hξ_Icc.1, hξ_Icc.2, sub_nonneg.mpr hti.1, sub_nonneg.mpr hti.2]
      have hdiff_le : (t + (t₁ - t) * ξ) - (t₀ + (t - t₀) * ξ) ≤ Δ := by
        nlinarith [hξ_Icc.1, hξ_Icc.2, sub_nonneg.mpr hti.1, sub_nonneg.mpr hti.2]
      have hdist := hu'.dist_le hp1 hp2
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg hdiff_nonneg] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hdiff_nonneg hdiff_le γ.coe_nonneg) K.coe_nonneg)
    have hint_norm : ‖∫ ξ in (0 : ℝ)..1,
        (u' (t + (t₁ - t) * ξ) - u' (t₀ + (t - t₀) * ξ))‖ ≤ K * Δ ^ (γ : ℝ) := by
      simpa only [sub_zero, abs_one, mul_one] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg (sub_nonneg.mpr hti.1)
      (sub_nonneg.mpr hti.2)) hΔ.le
    have hc_le : c ≤ (2 : ℝ) ^ (-2 : ℝ) * Δ := by
      have h4 : 4 * ((t - t₀) * (t₁ - t)) ≤ Δ ^ 2 := by
        nlinarith [sq_nonneg ((t - t₀) - (t₁ - t))]
      have h22 : ((2 : ℝ) ^ (-2 : ℝ)) = 4⁻¹ := by norm_num
      rw [h22]
      dsimp only [c]
      rw [div_le_iff₀ hΔ]
      nlinarith [hΔ]
    have hpow_eq : Δ * Δ ^ (γ : ℝ) = Δ ^ (1 + (γ : ℝ)) := by
      calc
        Δ * Δ ^ (γ : ℝ) = Δ ^ (1 : ℝ) * Δ ^ (γ : ℝ) := by rw [Real.rpow_one]
        _ = Δ ^ (1 + (γ : ℝ)) := (Real.rpow_add hΔ _ _).symm
    have hmesh : Δ ^ (1 + (γ : ℝ)) ≤ P.mesh ^ (1 + (γ : ℝ)) :=
      Real.rpow_le_rpow hΔ.le (P.sub_le_mesh i) (by positivity)
    calc
      ‖P.piecewiseLinear u t - u t‖
          = c * ‖∫ ξ in (0 : ℝ)..1, (u' (t + (t₁ - t) * ξ) - u' (t₀ + (t - t₀) * ξ))‖ := by
        rw [herr, norm_smul, Real.norm_of_nonneg hc_nonneg]
      _ ≤ ((2 : ℝ) ^ (-2 : ℝ) * Δ) * (K * Δ ^ (γ : ℝ)) :=
        mul_le_mul hc_le hint_norm (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-2 : ℝ) * K * (Δ * Δ ^ (γ : ℝ)) := by ring
      _ = (2 : ℝ) ^ (-2 : ℝ) * K * Δ ^ (1 + (γ : ℝ)) := by rw [hpow_eq]
      _ ≤ (2 : ℝ) ^ (-2 : ℝ) * K * P.mesh ^ (1 + (γ : ℝ)) := by gcongr

end UniformBounds

/-! ### Hölder-seminorm error bounds -/

section HolderErrorBounds

private lemma norm_piecewiseLinear_sub_cell_diff_le_of_holderOnWith {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : IntervalSubdivision a b) {K β : ℝ≥0}
    (hβ1 : β ≤ 1) {u : ℝ → E} (hu : HolderOnWith K β u (Icc a b)) (i : Fin P.n)
    {s t : ℝ} (hs : s ∈ Icc (P.pts i.castSucc) (P.pts i.succ))
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) (hst : s ≤ t) :
    ‖(P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s‖ ≤ 2 * K * (t - s) ^ (β : ℝ) := by
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hseq : s = P.pts i.castSucc := le_antisymm (heq ▸ hs.2) hs.1
    have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ ht.2) ht.1
    rw [hseq, hteq, sub_self, norm_zero, sub_self]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  · set Δ := P.pts i.succ - P.pts i.castSucc
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hsIcc : s ∈ Icc a b :=
      ⟨(P.pts_mem_Icc i.castSucc).1.trans hs.1, hs.2.trans (P.pts_mem_Icc i.succ).2⟩
    have htIcc : t ∈ Icc a b :=
      ⟨(P.pts_mem_Icc i.castSucc).1.trans ht.1, ht.2.trans (P.pts_mem_Icc i.succ).2⟩
    have hnodes : ‖u (P.pts i.succ) - u (P.pts i.castSucc)‖ ≤ K * Δ ^ (β : ℝ) := by
      have hd := hu.dist_le (P.pts_mem_Icc i.succ) (P.pts_mem_Icc i.castSucc)
      rwa [dist_eq_norm, Real.dist_eq, abs_of_nonneg hΔ.le] at hd
    have hst_u : ‖u t - u s‖ ≤ K * (t - s) ^ (β : ℝ) := by
      have hd := hu.dist_le htIcc hsIcc
      rwa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at hd
    have hdiv : ((t - s) / Δ) * Δ ^ (β : ℝ) ≤ (t - s) ^ (β : ℝ) :=
      div_mul_rpow_le_rpow (sub_nonneg.mpr hst) (sub_le_sub ht.2 hs.1) hΔ.le le_rfl hΔ
        β.coe_nonneg hβ1
    rw [P.piecewiseLinear_sub_apply_sub_eq u i hlt ht hs, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hΔ.le)]
    calc
      Δ⁻¹ * ‖(t - s) • (u (P.pts i.succ) - u (P.pts i.castSucc)) - Δ • (u t - u s)‖
          ≤ Δ⁻¹ * (‖(t - s) • (u (P.pts i.succ) - u (P.pts i.castSucc))‖ +
              ‖Δ • (u t - u s)‖) := by gcongr; exact norm_sub_le _ _
      _ = Δ⁻¹ * ((t - s) * ‖u (P.pts i.succ) - u (P.pts i.castSucc)‖ + Δ * ‖u t - u s‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst),
          Real.norm_of_nonneg hΔ.le]
      _ ≤ Δ⁻¹ * ((t - s) * (K * Δ ^ (β : ℝ)) + Δ * (K * (t - s) ^ (β : ℝ))) := by gcongr
      _ = K * (((t - s) / Δ) * Δ ^ (β : ℝ) + (t - s) ^ (β : ℝ)) := by
        field_simp [hΔ.ne']
      _ ≤ K * ((t - s) ^ (β : ℝ) + (t - s) ^ (β : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) K.coe_nonneg
      _ = 2 * K * (t - s) ^ (β : ℝ) := by ring

private lemma norm_piecewiseLinear_sub_cell_diff_le_of_hasDerivWithinAt {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : IntervalSubdivision a b) {K β : ℝ≥0} (hβ0 : 0 < β)
    {u u' : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : HolderOnWith K β u' (Icc a b)) (i : Fin P.n)
    {s t : ℝ} (hs : s ∈ Icc (P.pts i.castSucc) (P.pts i.succ))
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) (hst : s ≤ t) :
    ‖(P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s‖ ≤
      (t - s) * K * P.mesh ^ (β : ℝ) := by
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hseq : s = P.pts i.castSucc := le_antisymm (heq ▸ hs.2) hs.1
    have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ ht.2) ht.1
    simp [hseq, hteq]
  · set t₀ := P.pts i.castSucc
    set t₁ := P.pts i.succ
    set Δ := t₁ - t₀
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hu'_cont : ContinuousOn u' (Icc a b) := hu'.continuousOn hβ0
    have ht₀ : t₀ ∈ Icc a b := P.pts_mem_Icc i.castSucc
    have ht₁ : t₁ ∈ Icc a b := P.pts_mem_Icc i.succ
    have hsIcc : s ∈ Icc a b := ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩
    have htIcc : t ∈ Icc a b := ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩
    have hftc_cell : u t₁ - u t₀ = Δ • ∫ ξ in (0 : ℝ)..1, u' (t₀ + Δ * ξ) :=
      sub_eq_smul_integral_unit hu hu'_cont ht₀ ht₁ hlt.le
    have hftc_st : u t - u s = (t - s) • ∫ ξ in (0 : ℝ)..1, u' (s + (t - s) * ξ) :=
      sub_eq_smul_integral_unit hu hu'_cont hsIcc htIcc hst
    have hint_cell : IntervalIntegrable (fun ξ : ℝ ↦ u' (t₀ + Δ * ξ)) volume 0 1 :=
      intervalIntegrable_comp_affine_unit hu'_cont ht₀ ht₁ hlt.le
    have hint_st : IntervalIntegrable (fun ξ : ℝ ↦ u' (s + (t - s) * ξ)) volume 0 1 :=
      intervalIntegrable_comp_affine_unit hu'_cont hsIcc htIcc hst
    have hcancel : (P.pts i.succ - P.pts i.castSucc)⁻¹ * ((t - s) * Δ) = t - s := by
      rw [mul_comm (P.pts i.succ - P.pts i.castSucc)⁻¹ _, mul_assoc,
        mul_inv_cancel₀ (sub_pos.mpr hlt).ne', mul_one]
    have hdiff_eq : (P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s =
        (t - s) • ∫ ξ in (0 : ℝ)..1, (u' (t₀ + Δ * ξ) - u' (s + (t - s) * ξ)) := by
      rw [P.piecewiseLinear_sub_apply_sub_eq u i hlt ht hs, hftc_cell, hftc_st,
        smul_smul, smul_smul, mul_comm Δ (t - s), ← smul_sub, smul_smul, hcancel,
        ← intervalIntegral.integral_sub hint_cell hint_st]
    have hbd : ∀ ξ ∈ Ι (0 : ℝ) 1,
        ‖u' (t₀ + Δ * ξ) - u' (s + (t - s) * ξ)‖ ≤ K * Δ ^ (β : ℝ) := by
      intro ξ hξ
      rw [uIoc_of_le zero_le_one] at hξ
      have hξ_Icc : ξ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hξ
      have hp1 : t₀ + Δ * ξ ∈ Icc a b :=
        ⟨ht₀.1.trans (le_add_of_nonneg_right (mul_nonneg hΔ.le hξ_Icc.1)),
          (add_le_add_right (mul_le_of_le_one_right hΔ.le hξ_Icc.2) t₀).trans
            (by linarith [ht₁.2])⟩
      have hp2 : s + (t - s) * ξ ∈ Icc a b :=
        ⟨hsIcc.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst) hξ_Icc.1)),
          (add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr hst) hξ_Icc.2) s).trans
            (by linarith [htIcc.2])⟩
      have h1in : t₀ + Δ * ξ ∈ Icc t₀ t₁ :=
        ⟨le_add_of_nonneg_right (mul_nonneg hΔ.le hξ_Icc.1),
          (add_le_add_right (mul_le_of_le_one_right hΔ.le hξ_Icc.2) t₀).trans (by linarith)⟩
      have h2in : s + (t - s) * ξ ∈ Icc t₀ t₁ :=
        ⟨hs.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst) hξ_Icc.1)),
          (add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr hst) hξ_Icc.2) s).trans
            (by linarith [ht.2])⟩
      have hdist_le : |(t₀ + Δ * ξ) - (s + (t - s) * ξ)| ≤ Δ :=
        abs_sub_le_iff.mpr ⟨by linarith [h1in.2, h2in.1], by linarith [h1in.1, h2in.2]⟩
      have hdist := hu'.dist_le hp1 hp2
      rw [dist_eq_norm, Real.dist_eq] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hdist_le β.coe_nonneg) K.coe_nonneg)
    have hint_norm : ‖∫ ξ in (0 : ℝ)..1, (u' (t₀ + Δ * ξ) - u' (s + (t - s) * ξ))‖ ≤
        K * Δ ^ (β : ℝ) := by
      simpa only [sub_zero, abs_one, mul_one] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hmesh : Δ ^ (β : ℝ) ≤ P.mesh ^ (β : ℝ) :=
      Real.rpow_le_rpow hΔ.le (P.sub_le_mesh i) β.coe_nonneg
    calc
      ‖(P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s‖
          = (t - s) * ‖∫ ξ in (0 : ℝ)..1, (u' (t₀ + Δ * ξ) - u' (s + (t - s) * ξ))‖ := by
        rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst)]
      _ ≤ (t - s) * (K * Δ ^ (β : ℝ)) := mul_le_mul_of_nonneg_left hint_norm (sub_nonneg.mpr hst)
      _ ≤ (t - s) * K * P.mesh ^ (β : ℝ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmesh K.coe_nonneg) (sub_nonneg.mpr hst)

/-- `γ`-Hölder seminorm error bound for piecewise linear interpolation of a `β`-Hölder map on
`Set.Icc a b` (`a < b`, `0 < γ ≤ β ≤ 1`):
`P.piecewiseLinear u - u` is `γ`-Hölder on `Set.Icc a b` with constant
`2 ^ (2 - γ) * K * P.mesh ^ (β - γ)`. -/
theorem holderOnWith_piecewiseLinear_sub_of_holderOnWith {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (P : IntervalSubdivision a b) {K β γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγβ : γ ≤ β) (hβ1 : β ≤ 1) {u : ℝ → E}
    (hu : HolderOnWith K β u (Icc a b)) :
    HolderOnWith
      (⟨2 ^ (2 - (γ : ℝ)), by positivity⟩ * K *
        ⟨P.mesh ^ ((β : ℝ) - γ), Real.rpow_nonneg P.mesh_nonneg _⟩)
      γ (P.piecewiseLinear u - u) (Icc a b) := by
  refine holderOnWith_Icc_of_le fun s hs t ht hst ↦ ?_
  have hm0 : 0 ≤ P.mesh := (P.mesh_pos_of_lt hab).le
  have hγ1 : (γ : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (hγβ.trans hβ1)
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 - (γ : ℝ)) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (2 - (γ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  let C₁ : ℝ≥0 := ⟨2 ^ (2 - (γ : ℝ)), by positivity⟩
  let C₂ : ℝ≥0 := ⟨P.mesh ^ ((β : ℝ) - γ), Real.rpow_nonneg hm0 _⟩
  have hC : ((C₁ * K * C₂ : ℝ≥0) : ℝ) = (2 : ℝ) ^ (2 - (γ : ℝ)) * K * P.mesh ^ ((β : ℝ) - γ) := by
    rw [NNReal.coe_mul, NNReal.coe_mul]
    rfl
  change _ ≤ ((C₁ * K * C₂ : ℝ≥0) : ℝ) * (t - s) ^ (γ : ℝ)
  rw [hC]
  rcases exists_cells_ordered P hs ht hst with ⟨i, hsi, hti⟩ | ⟨i, j, hij, hsi, htj⟩
  · have hcell := norm_piecewiseLinear_sub_cell_diff_le_of_holderOnWith P hβ1 hu i hsi hti hst
    have hts_le : t - s ≤ P.mesh := (sub_le_sub hti.2 hsi.1).trans (P.sub_le_mesh i)
    have hrpow := rpow_le_rpow_mul_rpow (sub_nonneg.mpr hst) hts_le hγ0 hγβ
    calc
      ‖(P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s‖
          ≤ 2 * K * (t - s) ^ (β : ℝ) := hcell
      _ ≤ 2 * K * (P.mesh ^ ((β : ℝ) - γ) * (t - s) ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = 2 * (K * P.mesh ^ ((β : ℝ) - γ) * (t - s) ^ (γ : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (2 - (γ : ℝ)) * (K * P.mesh ^ ((β : ℝ) - γ) * (t - s) ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_right h2pow (mul_nonneg (mul_nonneg K.coe_nonneg
          (Real.rpow_nonneg hm0 _)) (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
      _ = ((2 : ℝ) ^ (2 - (γ : ℝ)) * K * P.mesh ^ ((β : ℝ) - γ)) * (t - s) ^ (γ : ℝ) := by ring
  · have hpts : P.pts i.succ ≤ P.pts j.castSucc := P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    set A := t - P.pts j.castSucc
    set B := P.pts i.succ - s
    have hA0 : 0 ≤ A := sub_nonneg.mpr htj.1
    have hB0 : 0 ≤ B := sub_nonneg.mpr hsi.2
    have hAm : A ≤ P.mesh := (sub_le_sub_right htj.2 _).trans (P.sub_le_mesh j)
    have hBm : B ≤ P.mesh := (sub_le_sub_left hsi.1 _).trans (P.sub_le_mesh i)
    have hAB : A + B ≤ t - s := by dsimp only [A, B]; linarith
    have ht_bd : ‖(P.piecewiseLinear u - u) t‖ ≤ 2 * K * A ^ (β : ℝ) :=
      (P.norm_piecewiseLinear_sub_le_endpoints hβ1 hu j htj).1
    have hs_bd : ‖(P.piecewiseLinear u - u) s‖ ≤ 2 * K * B ^ (β : ℝ) :=
      (P.norm_piecewiseLinear_sub_le_endpoints hβ1 hu i hsi).2
    have hAr := rpow_le_rpow_mul_rpow hA0 hAm hγ0 hγβ
    have hBr := rpow_le_rpow_mul_rpow hB0 hBm hγ0 hγβ
    have hsum := rpow_add_rpow_le hA0 hB0 hAB γ.coe_nonneg hγ1
    have h2eq : (2 : ℝ) * (2 : ℝ) ^ (1 - (γ : ℝ)) = (2 : ℝ) ^ (2 - (γ : ℝ)) := by
      calc
        (2 : ℝ) * (2 : ℝ) ^ (1 - (γ : ℝ))
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - (γ : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (1 - (γ : ℝ))) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (2 - (γ : ℝ)) := by ring_nf
    calc
      ‖(P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s‖
          ≤ ‖(P.piecewiseLinear u - u) t‖ + ‖(P.piecewiseLinear u - u) s‖ := norm_sub_le _ _
      _ ≤ 2 * K * A ^ (β : ℝ) + 2 * K * B ^ (β : ℝ) := add_le_add ht_bd hs_bd
      _ ≤ 2 * K * (P.mesh ^ ((β : ℝ) - γ) * A ^ (γ : ℝ)) +
            2 * K * (P.mesh ^ ((β : ℝ) - γ) * B ^ (γ : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hAr (by positivity))
          (mul_le_mul_of_nonneg_left hBr (by positivity))
      _ = 2 * K * P.mesh ^ ((β : ℝ) - γ) * (A ^ (γ : ℝ) + B ^ (γ : ℝ)) := by ring
      _ ≤ 2 * K * P.mesh ^ ((β : ℝ) - γ) * ((2 : ℝ) ^ (1 - (γ : ℝ)) * (t - s) ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (by positivity) (Real.rpow_nonneg hm0 _))
      _ = (2 * (2 : ℝ) ^ (1 - (γ : ℝ))) * K * P.mesh ^ ((β : ℝ) - γ) * (t - s) ^ (γ : ℝ) := by
        ring
      _ = (2 : ℝ) ^ (2 - (γ : ℝ)) * K * P.mesh ^ ((β : ℝ) - γ) * (t - s) ^ (γ : ℝ) := by
        rw [h2eq]

/-- `γ`-Hölder seminorm error bound for piecewise linear interpolation of a `C^{1,β}` map into a
real Banach space `E` on `Set.Icc a b` (`a < b`, `0 < β`, `0 < γ ≤ 1`):
`P.piecewiseLinear u - u` is `γ`-Hölder on `Set.Icc a b` with constant
`2 ^ (1 - γ) * K * P.mesh ^ (1 + β - γ)`. -/
theorem holderOnWith_piecewiseLinear_sub_of_hasDerivWithinAt_holderOnWith {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hab : a < b) (P : IntervalSubdivision a b) {K β γ : ℝ≥0}
    (hβ0 : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {u u' : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : HolderOnWith K β u' (Icc a b)) :
    HolderOnWith
      (⟨2 ^ (1 - (γ : ℝ)), by positivity⟩ * K *
        ⟨P.mesh ^ (1 + (β : ℝ) - γ), Real.rpow_nonneg P.mesh_nonneg _⟩)
      γ (P.piecewiseLinear u - u) (Icc a b) := by
  refine holderOnWith_Icc_of_le fun s hs t ht hst ↦ ?_
  have hm_pos : 0 < P.mesh := P.mesh_pos_of_lt hab
  have hm0 : 0 ≤ P.mesh := hm_pos.le
  have hγ1' : (γ : ℝ) ≤ 1 := hγ1
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - (γ : ℝ)) :=
    Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hγ1')
  have hexp_eq : P.mesh ^ (β : ℝ) * P.mesh ^ (1 - (γ : ℝ)) = P.mesh ^ (1 + (β : ℝ) - γ) := by
    rw [← Real.rpow_add hm_pos]
    ring_nf
  have hsub_le_pow : ∀ {d : ℝ}, 0 ≤ d → d ≤ P.mesh →
      d * K * P.mesh ^ (β : ℝ) ≤ K * P.mesh ^ (1 + (β : ℝ) - γ) * d ^ (γ : ℝ) := by
    intro d hd0 hdm
    have hd_rpow : d ≤ P.mesh ^ (1 - (γ : ℝ)) * d ^ (γ : ℝ) := by
      simpa only [Real.rpow_one, NNReal.coe_one] using
        rpow_le_rpow_mul_rpow hd0 hdm (NNReal.coe_pos.mpr hγ0) (NNReal.coe_le_coe.mpr hγ1)
    calc
      d * K * P.mesh ^ (β : ℝ)
          ≤ (P.mesh ^ (1 - (γ : ℝ)) * d ^ (γ : ℝ)) * K * P.mesh ^ (β : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_rpow K.coe_nonneg)
          (Real.rpow_nonneg hm0 _)
      _ = K * (P.mesh ^ (β : ℝ) * P.mesh ^ (1 - (γ : ℝ))) * d ^ (γ : ℝ) := by ring
      _ = K * P.mesh ^ (1 + (β : ℝ) - γ) * d ^ (γ : ℝ) := by rw [hexp_eq]
  let C₁ : ℝ≥0 := ⟨2 ^ (1 - (γ : ℝ)), by positivity⟩
  let C₂ : ℝ≥0 := ⟨P.mesh ^ (1 + (β : ℝ) - γ), Real.rpow_nonneg hm0 _⟩
  have hC : ((C₁ * K * C₂ : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ (1 - (γ : ℝ)) * K * P.mesh ^ (1 + (β : ℝ) - γ) := by
    rw [NNReal.coe_mul, NNReal.coe_mul]
    rfl
  change _ ≤ ((C₁ * K * C₂ : ℝ≥0) : ℝ) * (t - s) ^ (γ : ℝ)
  rw [hC]
  rcases exists_cells_ordered P hs ht hst with ⟨i, hsi, hti⟩ | ⟨i, j, hij, hsi, htj⟩
  · have hcell := norm_piecewiseLinear_sub_cell_diff_le_of_hasDerivWithinAt P hβ0 hu hu' i
      hsi hti hst
    have hts_le : t - s ≤ P.mesh := (sub_le_sub hti.2 hsi.1).trans (P.sub_le_mesh i)
    calc
      ‖(P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s‖
          ≤ (t - s) * K * P.mesh ^ (β : ℝ) := hcell
      _ ≤ K * P.mesh ^ (1 + (β : ℝ) - γ) * (t - s) ^ (γ : ℝ) :=
        hsub_le_pow (sub_nonneg.mpr hst) hts_le
      _ = 1 * (K * P.mesh ^ (1 + (β : ℝ) - γ) * (t - s) ^ (γ : ℝ)) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ (1 - (γ : ℝ)) * (K * P.mesh ^ (1 + (β : ℝ) - γ) * (t - s) ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_right h1le (mul_nonneg (mul_nonneg K.coe_nonneg
          (Real.rpow_nonneg hm0 _)) (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
      _ = ((2 : ℝ) ^ (1 - (γ : ℝ)) * K * P.mesh ^ (1 + (β : ℝ) - γ)) * (t - s) ^ (γ : ℝ) := by
        ring
  · have hpts : P.pts i.succ ≤ P.pts j.castSucc := P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    set A := t - P.pts j.castSucc
    set B := P.pts i.succ - s
    have hA0 : 0 ≤ A := sub_nonneg.mpr htj.1
    have hB0 : 0 ≤ B := sub_nonneg.mpr hsi.2
    have hAm : A ≤ P.mesh := (sub_le_sub_right htj.2 _).trans (P.sub_le_mesh j)
    have hBm : B ≤ P.mesh := (sub_le_sub_left hsi.1 _).trans (P.sub_le_mesh i)
    have hAB : A + B ≤ t - s := by dsimp only [A, B]; linarith
    have ht_zero : (P.piecewiseLinear u - u) (P.pts j.castSucc) = 0 := by
      simp [Pi.sub_apply, P.piecewiseLinear_pts]
    have hs_zero : (P.piecewiseLinear u - u) (P.pts i.succ) = 0 := by
      simp [Pi.sub_apply, P.piecewiseLinear_pts]
    have ht_bd : ‖(P.piecewiseLinear u - u) t‖ ≤ A * K * P.mesh ^ (β : ℝ) := by
      simpa only [ht_zero, sub_zero] using
        norm_piecewiseLinear_sub_cell_diff_le_of_hasDerivWithinAt P hβ0 hu hu' j
          ⟨le_rfl, P.pts_castSucc_le_succ j⟩ htj htj.1
    have hs_bd : ‖(P.piecewiseLinear u - u) s‖ ≤ B * K * P.mesh ^ (β : ℝ) := by
      simpa only [hs_zero, zero_sub, norm_neg] using
        norm_piecewiseLinear_sub_cell_diff_le_of_hasDerivWithinAt P hβ0 hu hu' i
          hsi ⟨P.pts_castSucc_le_succ i, le_rfl⟩ hsi.2
    have hAr := hsub_le_pow hA0 hAm
    have hBr := hsub_le_pow hB0 hBm
    have hsum := rpow_add_rpow_le hA0 hB0 hAB γ.coe_nonneg hγ1'
    calc
      ‖(P.piecewiseLinear u - u) t - (P.piecewiseLinear u - u) s‖
          ≤ ‖(P.piecewiseLinear u - u) t‖ + ‖(P.piecewiseLinear u - u) s‖ := norm_sub_le _ _
      _ ≤ A * K * P.mesh ^ (β : ℝ) + B * K * P.mesh ^ (β : ℝ) := add_le_add ht_bd hs_bd
      _ ≤ K * P.mesh ^ (1 + (β : ℝ) - γ) * A ^ (γ : ℝ) +
            K * P.mesh ^ (1 + (β : ℝ) - γ) * B ^ (γ : ℝ) := add_le_add hAr hBr
      _ = K * P.mesh ^ (1 + (β : ℝ) - γ) * (A ^ (γ : ℝ) + B ^ (γ : ℝ)) := by ring
      _ ≤ K * P.mesh ^ (1 + (β : ℝ) - γ) * ((2 : ℝ) ^ (1 - (γ : ℝ)) * (t - s) ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg K.coe_nonneg (Real.rpow_nonneg hm0 _))
      _ = ((2 : ℝ) ^ (1 - (γ : ℝ)) * K * P.mesh ^ (1 + (β : ℝ) - γ)) * (t - s) ^ (γ : ℝ) := by
        ring

end HolderErrorBounds

/-! ### Stability and bounded projection operator on `TauCeti.HolderSpace` -/

section HolderStability

private lemma norm_piecewiseLinear_cell_diff_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : IntervalSubdivision a b) {K γ : ℝ≥0} (hγ1 : γ ≤ 1)
    {u : ℝ → E} (hu : HolderOnWith K γ u (Icc a b)) (i : Fin P.n)
    {s t : ℝ} (hs : s ∈ Icc (P.pts i.castSucc) (P.pts i.succ))
    (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) (hst : s ≤ t) :
    ‖P.piecewiseLinear u t - P.piecewiseLinear u s‖ ≤ K * (t - s) ^ (γ : ℝ) := by
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hseq : s = P.pts i.castSucc := le_antisymm (heq ▸ hs.2) hs.1
    have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ ht.2) ht.1
    rw [hseq, hteq, sub_self, norm_zero, sub_self]
    exact mul_nonneg K.coe_nonneg (Real.rpow_nonneg le_rfl _)
  · set Δ := P.pts i.succ - P.pts i.castSucc
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hlin : P.piecewiseLinear u t - P.piecewiseLinear u s =
        ((t - s) / Δ) • (u (P.pts i.succ) - u (P.pts i.castSucc)) := by
      simp only [P.piecewiseLinear_eq_lineMap u i ht, P.piecewiseLinear_eq_lineMap u i hs,
        AffineMap.lineMap_apply_module']
      rw [add_sub_add_right_eq_sub, ← sub_smul, div_sub_div_same, sub_sub_sub_cancel_right]
    have hnodes : ‖u (P.pts i.succ) - u (P.pts i.castSucc)‖ ≤ K * Δ ^ (γ : ℝ) := by
      have hd := hu.dist_le (P.pts_mem_Icc i.succ) (P.pts_mem_Icc i.castSucc)
      rwa [dist_eq_norm, Real.dist_eq, abs_of_nonneg hΔ.le] at hd
    have hdiv : ((t - s) / Δ) * Δ ^ (γ : ℝ) ≤ (t - s) ^ (γ : ℝ) :=
      div_mul_rpow_le_rpow (sub_nonneg.mpr hst) (sub_le_sub ht.2 hs.1) hΔ.le le_rfl hΔ
        γ.coe_nonneg hγ1
    calc
      ‖P.piecewiseLinear u t - P.piecewiseLinear u s‖
          = ((t - s) / Δ) * ‖u (P.pts i.succ) - u (P.pts i.castSucc)‖ := by
        rw [hlin, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hst) hΔ.le)]
      _ ≤ ((t - s) / Δ) * (K * Δ ^ (γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hnodes (div_nonneg (sub_nonneg.mpr hst) hΔ.le)
      _ = K * (((t - s) / Δ) * Δ ^ (γ : ℝ)) := by ring
      _ ≤ K * (t - s) ^ (γ : ℝ) := mul_le_mul_of_nonneg_left hdiv K.coe_nonneg

/-- For any finite subdivision `P` of `[a, b]` and `γ ≤ 1`, piecewise linear interpolation
preserves `HolderOnWith · γ · (Set.Icc a b)` with constant amplification at most
`1 + 2 ^ (1 - γ)`. -/
theorem holderOnWith_piecewiseLinear {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : IntervalSubdivision a b) {K γ : ℝ≥0} (hγ1 : γ ≤ 1)
    {u : ℝ → E} (hu : HolderOnWith K γ u (Icc a b)) :
    HolderOnWith ((1 + ⟨2 ^ (1 - (γ : ℝ)), by positivity⟩) * K) γ
      (P.piecewiseLinear u) (Icc a b) := by
  refine holderOnWith_Icc_of_le fun s hs t ht hst ↦ ?_
  have h1le : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := le_add_of_nonneg_right (by positivity)
  rcases exists_cells_ordered P hs ht hst with ⟨i, hsi, hti⟩ | ⟨i, j, hij, hsi, htj⟩
  · have hcell := norm_piecewiseLinear_cell_diff_le P hγ1 hu i hsi hti hst
    calc
      ‖P.piecewiseLinear u t - P.piecewiseLinear u s‖ ≤ K * (t - s) ^ (γ : ℝ) := hcell
      _ = 1 * (K * (t - s) ^ (γ : ℝ)) := (one_mul _).symm
      _ ≤ (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (K * (t - s) ^ (γ : ℝ)) := by gcongr
      _ = ((1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * K) * (t - s) ^ (γ : ℝ) := by ring
  · have hpts : P.pts i.succ ≤ P.pts j.castSucc := P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    set A := t - P.pts j.castSucc
    set B := P.pts i.succ - s
    have hA0 : 0 ≤ A := sub_nonneg.mpr htj.1
    have hB0 : 0 ≤ B := sub_nonneg.mpr hsi.2
    have hAB : A + B ≤ t - s := by dsimp only [A, B]; linarith
    have hsplit : P.piecewiseLinear u t - P.piecewiseLinear u s =
        (P.piecewiseLinear u t - P.piecewiseLinear u (P.pts j.castSucc)) +
          (u (P.pts j.castSucc) - u (P.pts i.succ)) +
          (P.piecewiseLinear u (P.pts i.succ) - P.piecewiseLinear u s) := by
      simp only [P.piecewiseLinear_pts]
      abel
    have h1 : ‖P.piecewiseLinear u t - P.piecewiseLinear u (P.pts j.castSucc)‖ ≤
        K * A ^ (γ : ℝ) :=
      norm_piecewiseLinear_cell_diff_le P hγ1 hu j ⟨le_rfl, P.pts_castSucc_le_succ j⟩ htj htj.1
    have h2 : ‖u (P.pts j.castSucc) - u (P.pts i.succ)‖ ≤ K * (t - s) ^ (γ : ℝ) := by
      have hd := hu.dist_le (P.pts_mem_Icc j.castSucc) (P.pts_mem_Icc i.succ)
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpts)] at hd
      refine hd.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      exact Real.rpow_le_rpow (sub_nonneg.mpr hpts) (by linarith [htj.1, hsi.2]) γ.coe_nonneg
    have h3 : ‖P.piecewiseLinear u (P.pts i.succ) - P.piecewiseLinear u s‖ ≤
        K * B ^ (γ : ℝ) :=
      norm_piecewiseLinear_cell_diff_le P hγ1 hu i hsi ⟨P.pts_castSucc_le_succ i, le_rfl⟩ hsi.2
    have hsum := rpow_add_rpow_le hA0 hB0 hAB γ.coe_nonneg hγ1
    calc
      ‖P.piecewiseLinear u t - P.piecewiseLinear u s‖
          ≤ ‖(P.piecewiseLinear u t - P.piecewiseLinear u (P.pts j.castSucc)) +
                (u (P.pts j.castSucc) - u (P.pts i.succ))‖ +
              ‖P.piecewiseLinear u (P.pts i.succ) - P.piecewiseLinear u s‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ (‖P.piecewiseLinear u t - P.piecewiseLinear u (P.pts j.castSucc)‖ +
              ‖u (P.pts j.castSucc) - u (P.pts i.succ)‖) +
            ‖P.piecewiseLinear u (P.pts i.succ) - P.piecewiseLinear u s‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (K * A ^ (γ : ℝ) + K * (t - s) ^ (γ : ℝ)) + K * B ^ (γ : ℝ) :=
        add_le_add (add_le_add h1 h2) h3
      _ = K * (t - s) ^ (γ : ℝ) + K * (A ^ (γ : ℝ) + B ^ (γ : ℝ)) := by ring
      _ ≤ K * (t - s) ^ (γ : ℝ) + K * ((2 : ℝ) ^ (1 - (γ : ℝ)) * (t - s) ^ (γ : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum K.coe_nonneg)
      _ = ((1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * K) * (t - s) ^ (γ : ℝ) := by ring

/-- Uniform-grid piecewise linear interpolation preserves `HolderOnWith · γ · (Set.Icc a b)` with
constant amplification at most `1 + 2 ^ (1 - γ)`. -/
theorem holderOnWith_uniform_piecewiseLinear {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {K γ : ℝ≥0} (hγ1 : γ ≤ 1)
    {u : ℝ → E} (hu : HolderOnWith K γ u (Icc a b)) :
    HolderOnWith ((1 + ⟨2 ^ (1 - (γ : ℝ)), by positivity⟩) * K) γ
      ((uniform hab.le N hN).piecewiseLinear u) (Icc a b) :=
  holderOnWith_piecewiseLinear (uniform hab.le N hN) hγ1 hu

private lemma piecewiseLinear_comp_projIcc_norm_le {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0}
    (f : TauCeti.HolderSpace γ (Icc a b) E) (x : Icc a b) :
    ‖(uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) x‖ ≤
      ‖f.toBoundedContinuousFunction‖ := by
  have hmaps : MapsTo (fun t ↦ f (projIcc a b hab.le t)) (Icc a b)
      (Metric.closedBall (0 : E) ‖f.toBoundedContinuousFunction‖) := fun t _ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      f.toBoundedContinuousFunction.norm_coe_le_norm (projIcc a b hab.le t)
  have hmem := (uniform hab.le N hN).mapsTo_piecewiseLinear_of_convex
    (convex_closedBall (0 : E) ‖f.toBoundedContinuousFunction‖) hmaps x.property
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Uniform-grid piecewise linear interpolation as a bounded linear projection on the Hölder
Banach space `TauCeti.HolderSpace γ (Set.Icc a b) E` (`a < b`, `γ ≤ 1`). -/
noncomputable def uniformPiecewiseLinearCLM {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    TauCeti.HolderSpace γ (Icc a b) E →L[ℝ] TauCeti.HolderSpace γ (Icc a b) E :=
  let hproj : ∀ f : TauCeti.HolderSpace γ (Icc a b) E,
      HolderOnWith (nnHolderNorm γ (f : Icc a b → E)) γ
        (fun t ↦ f (projIcc a b hab.le t)) (Icc a b) := fun f ↦ by
    exact HolderOnWith.of_dist_le fun s hs t ht ↦ by
      rw [projIcc_of_mem hab.le hs, projIcc_of_mem hab.le ht]
      exact f.holderWith.dist_le ⟨s, hs⟩ ⟨t, ht⟩
  let mkBCF : TauCeti.HolderSpace γ (Icc a b) E → BoundedContinuousFunction (Icc a b) E :=
    fun f ↦ BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc a b ↦
        (uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) x,
        ((uniform hab.le N hN).continuous_piecewiseLinear _).comp continuous_subtypeVal⟩
  let mkHold : ∀ f : TauCeti.HolderSpace γ (Icc a b) E,
      HolderWith ((1 + ⟨2 ^ (1 - (γ : ℝ)), by positivity⟩) *
        nnHolderNorm γ (f : Icc a b → E)) γ (mkBCF f : Icc a b → E) := fun f x y ↦ by
    have h := (holderOnWith_uniform_piecewiseLinear hab N hN hγ1 (hproj f)).holderWith x y
    simpa only [mkBCF, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      Set.domRestrict_apply] using h
  let mkFun : TauCeti.HolderSpace γ (Icc a b) E → TauCeti.HolderSpace γ (Icc a b) E := fun f ↦
    TauCeti.HolderSpace.ofBoundedContinuousFunction (mkBCF f) (mkHold f).memHolder
  LinearMap.mkContinuous
    { toFun := mkFun
      map_add' := fun f g ↦ by
        ext x
        rw [TauCeti.HolderSpace.add_apply]
        have hadd := congrFun ((uniform hab.le N hN).piecewiseLinear_add
          (fun t ↦ f (projIcc a b hab.le t)) (fun t ↦ g (projIcc a b hab.le t))) (x : ℝ)
        have h1 : mkFun (f + g) x = (uniform hab.le N hN).piecewiseLinear
            (fun t ↦ (f + g) (projIcc a b hab.le t)) x :=
          TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
        have h2 : mkFun f x = (uniform hab.le N hN).piecewiseLinear
            (fun t ↦ f (projIcc a b hab.le t)) x :=
          TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
        have h3 : mkFun g x = (uniform hab.le N hN).piecewiseLinear
            (fun t ↦ g (projIcc a b hab.le t)) x :=
          TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
        rw [h1, h2, h3]
        simp only [TauCeti.HolderSpace.add_apply]
        change (uniform hab.le N hN).piecewiseLinear
          ((fun t ↦ f (projIcc a b hab.le t)) + (fun t ↦ g (projIcc a b hab.le t))) (x : ℝ) =
          (uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) (x : ℝ) +
            (uniform hab.le N hN).piecewiseLinear (fun t ↦ g (projIcc a b hab.le t)) (x : ℝ)
        exact hadd
      map_smul' := fun c f ↦ by
        ext x
        rw [RingHom.id_apply, TauCeti.HolderSpace.smul_apply]
        have hsmul := congrFun ((uniform hab.le N hN).piecewiseLinear_smul c
          (fun t ↦ f (projIcc a b hab.le t))) (x : ℝ)
        have h1 : mkFun (c • f) x = (uniform hab.le N hN).piecewiseLinear
            (fun t ↦ (c • f) (projIcc a b hab.le t)) x :=
          TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
        have h2 : mkFun f x = (uniform hab.le N hN).piecewiseLinear
            (fun t ↦ f (projIcc a b hab.le t)) x :=
          TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
        rw [h1, h2]
        simp only [TauCeti.HolderSpace.smul_apply]
        change (uniform hab.le N hN).piecewiseLinear
          (c • fun t ↦ f (projIcc a b hab.le t)) (x : ℝ) =
          c • (uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) (x : ℝ)
        exact hsmul }
    (1 + 2 ^ (1 - (γ : ℝ))) fun f ↦ by
      have hmaps : ∀ x : Icc a b,
          ‖(uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) x‖ ≤
            ‖f.toBoundedContinuousFunction‖ := fun x ↦ by
        have hm : MapsTo (fun t ↦ f (projIcc a b hab.le t)) (Icc a b)
            (Metric.closedBall (0 : E) ‖f.toBoundedContinuousFunction‖) := fun t _ ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            f.toBoundedContinuousFunction.norm_coe_le_norm (projIcc a b hab.le t)
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (uniform hab.le N hN).mapsTo_piecewiseLinear_of_convex
            (convex_closedBall (0 : E) ‖f.toBoundedContinuousFunction‖) hm x.property
      have hsup : ‖(mkFun f).toBoundedContinuousFunction‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
        dsimp only [mkFun]
        rw [TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
        exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ hmaps x
      have hhold : nnHolderNorm γ (mkFun f : Icc a b → E) ≤
          (1 + ⟨2 ^ (1 - (γ : ℝ)), by positivity⟩) * nnHolderNorm γ (f : Icc a b → E) := by
        have heq : (mkFun f : Icc a b → E) = (mkBCF f : Icc a b → E) := funext fun x ↦
          TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
        rw [heq]
        exact (mkHold f).nnholderNorm_le
      have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := le_add_of_nonneg_right (by positivity)
      rw [LinearMap.coe_mk, AddHom.coe_mk, TauCeti.HolderSpace.norm_def,
        TauCeti.HolderSpace.norm_def f, TauCeti.HolderSpace.coe_toBoundedContinuousFunction,
        TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
      have hhold' : (nnHolderNorm γ (mkFun f : Icc a b → E) : ℝ) ≤
          (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (nnHolderNorm γ (f : Icc a b → E) : ℝ) := by
        exact_mod_cast hhold
      nlinarith [norm_nonneg f.toBoundedContinuousFunction]

/-- Definitional formula for `IntervalSubdivision.uniformPiecewiseLinearCLM` as a function on
`Set.Icc a b`. -/
theorem uniformPiecewiseLinearCLM_def {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : TauCeti.HolderSpace γ (Icc a b) E) :
    (uniformPiecewiseLinearCLM hab N hN hγ1 f : Icc a b → E) =
      fun x : Icc a b ↦
        (uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) x := by
  ext x
  rw [uniformPiecewiseLinearCLM, LinearMap.mkContinuous_apply]
  exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

@[simp, grind =]
theorem uniformPiecewiseLinearCLM_apply {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : TauCeti.HolderSpace γ (Icc a b) E) (x : Icc a b) :
    uniformPiecewiseLinearCLM hab N hN hγ1 f x =
      (uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) x :=
  congrFun (uniformPiecewiseLinearCLM_def hab N hN hγ1 f) x

/-- `IntervalSubdivision.uniformPiecewiseLinearCLM` agrees with `f` at every grid node of
`uniform hab.le N hN`. -/
theorem uniformPiecewiseLinearCLM_apply_node {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : TauCeti.HolderSpace γ (Icc a b) E) (j : Fin (N + 1)) :
    uniformPiecewiseLinearCLM hab N hN hγ1 f
        ⟨(uniform hab.le N hN).pts j, (uniform hab.le N hN).pts_mem_Icc j⟩ =
      f ⟨(uniform hab.le N hN).pts j, (uniform hab.le N hN).pts_mem_Icc j⟩ := by
  rw [uniformPiecewiseLinearCLM_apply]
  let j' : Fin ((uniform hab.le N hN).n + 1) := j
  have hpts := (uniform hab.le N hN).piecewiseLinear_pts (fun t ↦ f (projIcc a b hab.le t)) j'
  change (uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t))
    ((uniform hab.le N hN).pts j') = _
  rw [hpts, projIcc_of_mem hab.le ((uniform hab.le N hN).pts_mem_Icc j')]

private lemma piecewiseLinear_congr_pts {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : IntervalSubdivision a b) {u₁ u₂ : ℝ → E}
    (h : ∀ j : Fin (P.n + 1), u₁ (P.pts j) = u₂ (P.pts j)) :
    P.piecewiseLinear u₁ = P.piecewiseLinear u₂ := by
  funext t
  rw [P.piecewiseLinear_def, P.piecewiseLinear_def]
  have h0 : u₁ a = u₂ a := by simpa only [P.pts_zero] using h 0
  have hlast : u₁ b = u₂ b := by simpa only [P.pts_last] using h (Fin.last P.n)
  split_ifs
  · exact h0
  · exact hlast
  · dsimp only
    rw [h (P.cellIdx t).castSucc, h (P.cellIdx t).succ]

/-- `IntervalSubdivision.uniformPiecewiseLinearCLM` is an idempotent projection on
`TauCeti.HolderSpace γ (Set.Icc a b) E`. -/
theorem uniformPiecewiseLinearCLM_comp_self {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    (uniformPiecewiseLinearCLM (E := E) hab N hN hγ1).comp
        (uniformPiecewiseLinearCLM hab N hN hγ1) =
      uniformPiecewiseLinearCLM hab N hN hγ1 := by
  ext f x
  rw [ContinuousLinearMap.comp_apply, uniformPiecewiseLinearCLM_apply,
    uniformPiecewiseLinearCLM_apply]
  refine congrFun (piecewiseLinear_congr_pts (uniform hab.le N hN) fun j ↦ ?_) x
  let j₀ : Fin (N + 1) := j
  rw [projIcc_of_mem hab.le ((uniform hab.le N hN).pts_mem_Icc j)]
  exact uniformPiecewiseLinearCLM_apply_node hab N hN hγ1 f j₀

/-- Uniform ($L^\infty$) contraction of `IntervalSubdivision.uniformPiecewiseLinearCLM`. -/
theorem norm_toBoundedContinuousFunction_uniformPiecewiseLinearCLM_le {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : TauCeti.HolderSpace γ (Icc a b) E) :
    ‖(uniformPiecewiseLinearCLM hab N hN hγ1 f).toBoundedContinuousFunction‖ ≤
      ‖f.toBoundedContinuousFunction‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
    simpa [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
      uniformPiecewiseLinearCLM_apply] using
      piecewiseLinear_comp_projIcc_norm_le hab N hN f x

/-- Hölder-seminorm stability of `IntervalSubdivision.uniformPiecewiseLinearCLM`. -/
theorem nnHolderNorm_uniformPiecewiseLinearCLM_le {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (f : TauCeti.HolderSpace γ (Icc a b) E) :
    nnHolderNorm γ (uniformPiecewiseLinearCLM hab N hN hγ1 f : Icc a b → E) ≤
      (1 + ⟨2 ^ (1 - (γ : ℝ)), by positivity⟩) * nnHolderNorm γ (f : Icc a b → E) := by
  have hproj : HolderOnWith (nnHolderNorm γ (f : Icc a b → E)) γ
      (fun t ↦ f (projIcc a b hab.le t)) (Icc a b) :=
    HolderOnWith.of_dist_le fun s hs t ht ↦ by
      rw [projIcc_of_mem hab.le hs, projIcc_of_mem hab.le ht]
      exact f.holderWith.dist_le ⟨s, hs⟩ ⟨t, ht⟩
  have h := (holderOnWith_uniform_piecewiseLinear hab N hN hγ1 hproj).holderWith.nnholderNorm_le
  have heq : (Icc a b).domRestrict
      ((uniform hab.le N hN).piecewiseLinear fun t ↦ f (projIcc a b hab.le t)) =
      (uniformPiecewiseLinearCLM hab N hN hγ1 f : Icc a b → E) :=
    funext fun x ↦ (uniformPiecewiseLinearCLM_apply hab N hN hγ1 f x).symm
  rwa [heq] at h

/-- Operator-norm bound `‖uniformPiecewiseLinearCLM‖ ≤ 1 + 2 ^ (1 - γ)` in `TauCeti.HolderSpace`. -/
theorem norm_uniformPiecewiseLinearCLM_le {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    ‖uniformPiecewiseLinearCLM (E := E) hab N hN hγ1‖ ≤ 1 + 2 ^ (1 - (γ : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hsup := norm_toBoundedContinuousFunction_uniformPiecewiseLinearCLM_le hab N hN hγ1 f
  have hhold : (nnHolderNorm γ
      (uniformPiecewiseLinearCLM hab N hN hγ1 f : Icc a b → E) : ℝ) ≤
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (nnHolderNorm γ (f : Icc a b → E) : ℝ) := by
    exact_mod_cast nnHolderNorm_uniformPiecewiseLinearCLM_le hab N hN hγ1 f
  have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := le_add_of_nonneg_right (by positivity)
  rw [TauCeti.HolderSpace.norm_def, TauCeti.HolderSpace.norm_def f,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
  nlinarith [norm_nonneg f.toBoundedContinuousFunction]

end HolderStability

/-! ### Reproduction, non-vacuity, and sharpness witnesses -/

section Witnesses

/-- `IntervalSubdivision.uniformPiecewiseLinearCLM` reproduces constant functions. -/
@[simp]
theorem uniformPiecewiseLinearCLM_const {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1) (v : E) :
    uniformPiecewiseLinearCLM hab N hN hγ1 (TauCeti.HolderSpace.const v) =
      TauCeti.HolderSpace.const v := by
  ext x
  simp

/-- Piecewise linear interpolation over any subdivision `P` of `[a, b]` reproduces every affine
map `t ↦ v₀ + (t - a) • v₁` on `Set.Icc a b`. -/
theorem piecewiseLinear_affine_eqOn {a b : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : IntervalSubdivision a b) (v₀ v₁ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    P.piecewiseLinear (fun s ↦ v₀ + (s - a) • v₁) t = v₀ + (t - a) • v₁ := by
  obtain ⟨i, hti⟩ := P.exists_mem_Icc ht
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ hti.2) hti.1
    rw [hteq, P.piecewiseLinear_pts]
  · set Δ := P.pts i.succ - P.pts i.castSucc
    have hΔ : Δ ≠ 0 := (sub_pos.mpr hlt).ne'
    rw [P.piecewiseLinear_eq_lineMap _ i hti, AffineMap.lineMap_apply_module']
    have hcoeff : ((t - P.pts i.castSucc) / Δ) *
        ((P.pts i.succ - a) - (P.pts i.castSucc - a)) + (P.pts i.castSucc - a) = t - a := by
      dsimp only [Δ]; field_simp [hΔ]; ring
    calc
      ((t - P.pts i.castSucc) / Δ) •
            ((v₀ + (P.pts i.succ - a) • v₁) - (v₀ + (P.pts i.castSucc - a) • v₁)) +
          (v₀ + (P.pts i.castSucc - a) • v₁)
          = v₀ + (((t - P.pts i.castSucc) / Δ) *
              ((P.pts i.succ - a) - (P.pts i.castSucc - a)) + (P.pts i.castSucc - a)) • v₁ := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, add_smul]
        abel
      _ = v₀ + (t - a) • v₁ := by rw [hcoeff]

/-- `IntervalSubdivision.uniformPiecewiseLinearCLM` reproduces every affine element of
`TauCeti.HolderSpace γ (Set.Icc a b) E`. -/
theorem uniformPiecewiseLinearCLM_affine {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a < b) (N : ℕ) (hN : 0 < N) {γ : ℝ≥0} (hγ1 : γ ≤ 1)
    (v₀ v₁ : E) (f : TauCeti.HolderSpace γ (Icc a b) E)
    (hf : ∀ x : Icc a b, f x = v₀ + ((x : ℝ) - a) • v₁) :
    uniformPiecewiseLinearCLM hab N hN hγ1 f = f := by
  ext x
  rw [uniformPiecewiseLinearCLM_apply]
  have hcongr : (uniform hab.le N hN).piecewiseLinear (fun t ↦ f (projIcc a b hab.le t)) =
      (uniform hab.le N hN).piecewiseLinear (fun t ↦ v₀ + (t - a) • v₁) := by
    refine piecewiseLinear_congr_pts (uniform hab.le N hN) fun j ↦ ?_
    rw [projIcc_of_mem hab.le ((uniform hab.le N hN).pts_mem_Icc j), hf]
  rw [hcongr, (uniform hab.le N hN).piecewiseLinear_affine_eqOn v₀ v₁ x.property, hf]

/-- The cusp `t ↦ (t - a) ^ γ` (`γ ≤ 1`) is `γ`-Hölder with constant `1` on `Set.Icc a b`. -/
theorem holderOnWith_sub_left_rpow (a b : ℝ) {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    HolderOnWith 1 γ (fun t : ℝ ↦ (t - a) ^ (γ : ℝ)) (Icc a b) := by
  have hc : HolderWith 1 γ (fun x : ℝ ↦ |x| ^ (γ : ℝ)) := by
    simpa only [Real.norm_eq_abs] using TauCeti.holderWith_norm_rpow (E := ℝ) hγ1
  refine HolderOnWith.of_dist_le fun s hs t ht ↦ ?_
  have hs0 : 0 ≤ s - a := sub_nonneg.mpr hs.1
  have ht0 : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hd := hc.dist_le (s - a) (t - a)
  simpa only [abs_of_nonneg hs0, abs_of_nonneg ht0, Real.dist_eq, sub_sub_sub_cancel_right,
    NNReal.coe_one, one_mul] using hd

/-- Concrete `γ`-Hölder cusp element `x ↦ (x - a) ^ γ` in
`TauCeti.HolderSpace γ (Set.Icc a b) ℝ`. -/
noncomputable def cuspHolder (a b : ℝ) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    TauCeti.HolderSpace γ (Icc a b) ℝ :=
  let g : BoundedContinuousFunction (Icc a b) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : Icc a b ↦ ((x : ℝ) - a) ^ (γ : ℝ),
      (continuous_subtypeVal.sub continuous_const).rpow_const
        fun _ ↦ Or.inr (NNReal.coe_pos.mpr hγ0).le⟩
  TauCeti.HolderSpace.ofBoundedContinuousFunction g (by
    have h := (holderOnWith_sub_left_rpow a b hγ1).holderWith
    have h' : HolderWith 1 γ (g : Icc a b → ℝ) := fun x y ↦ by
      simpa only [g, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        Set.domRestrict_apply] using h x y
    exact h'.memHolder)

@[simp]
theorem cuspHolder_apply (a b : ℝ) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x : Icc a b) : cuspHolder a b hγ0 hγ1 x = ((x : ℝ) - a) ^ (γ : ℝ) := by
  rw [cuspHolder, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

private lemma uniform_two_pts_zero {a b : ℝ} (hab : a < b) :
    (uniform hab.le 2 (by decide)).pts 0 = a :=
  (uniform hab.le 2 (by decide)).pts_zero

private lemma uniform_two_pts_one {a b : ℝ} (hab : a < b) :
    (uniform hab.le 2 (by decide)).pts 1 = a + (b - a) / 2 :=
  (uniform_pts hab.le 2 (by decide) 1).trans (by simp)

private lemma uniform_two_midpoint_mem {a b : ℝ} (hab : a < b) :
    let P := uniform hab.le 2 (by decide)
    a + (b - a) / 4 ∈ Icc (P.pts (⟨0, P.hn⟩ : Fin P.n).castSucc)
      (P.pts (⟨0, P.hn⟩ : Fin P.n).succ) := by
  intro P
  change a + (b - a) / 4 ∈ Icc (P.pts 0) (P.pts 1)
  rw [uniform_two_pts_zero hab, uniform_two_pts_one hab]
  constructor <;> linarith

private lemma uniform_two_midpoint_ratio {a b : ℝ} (hab : a < b) :
    let P := uniform hab.le 2 (by decide)
    (a + (b - a) / 4 - P.pts (⟨0, P.hn⟩ : Fin P.n).castSucc) /
      (P.pts (⟨0, P.hn⟩ : Fin P.n).succ - P.pts (⟨0, P.hn⟩ : Fin P.n).castSucc) = (2⁻¹ : ℝ) := by
  intro P
  change (a + (b - a) / 4 - P.pts 0) / (P.pts 1 - P.pts 0) = 2⁻¹
  rw [uniform_two_pts_zero hab, uniform_two_pts_one hab]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hba]
  ring

/-- Concrete `N = 2` witness on `t ↦ (t - a) ^ γ`: at the first-cell midpoint
`m = a + (b - a) / 4`, the uniform interpolation error equals `(2 ^ (-γ) - 2⁻¹) * P.mesh ^ γ`
(strictly positive whenever `γ < 1`). -/
theorem norm_piecewiseLinear_cusp_two_midpoint {a b : ℝ} (hab : a < b) {γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let P := uniform hab.le 2 (by decide)
    let m := a + (b - a) / 4
    ‖P.piecewiseLinear (fun t : ℝ ↦ (t - a) ^ (γ : ℝ)) m - (m - a) ^ (γ : ℝ)‖ =
      ((2 : ℝ) ^ (-(γ : ℝ)) - 2⁻¹) * P.mesh ^ (γ : ℝ) := by
  intro P m
  have hm_pos : 0 < P.mesh := P.mesh_pos_of_lt hab
  have hm_eq : P.mesh = (b - a) / 2 := mesh_uniform hab.le 2 (by decide)
  have h0 : P.pts 0 = a := uniform_two_pts_zero hab
  have h1 : P.pts 1 = a + (b - a) / 2 := uniform_two_pts_one hab
  have hPL : P.piecewiseLinear (fun t : ℝ ↦ (t - a) ^ (γ : ℝ)) m = 2⁻¹ * P.mesh ^ (γ : ℝ) := by
    rw [P.piecewiseLinear_eq_lineMap _ ⟨0, P.hn⟩ (uniform_two_midpoint_mem hab),
      uniform_two_midpoint_ratio hab]
    change AffineMap.lineMap ((P.pts 0 - a) ^ (γ : ℝ)) ((P.pts 1 - a) ^ (γ : ℝ)) 2⁻¹ =
      2⁻¹ * P.mesh ^ (γ : ℝ)
    rw [h0, h1, sub_self, Real.zero_rpow (NNReal.coe_pos.mpr hγ0).ne',
      AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      add_sub_cancel_left, ← hm_eq]
  have hu_m : (m - a) ^ (γ : ℝ) = (2 : ℝ) ^ (-(γ : ℝ)) * P.mesh ^ (γ : ℝ) := by
    have hma : m - a = 2⁻¹ * P.mesh := by dsimp only [m]; rw [hm_eq]; ring
    rw [hma, Real.mul_rpow (by norm_num) hm_pos.le, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hle : (2⁻¹ : ℝ) ≤ (2 : ℝ) ^ (-(γ : ℝ)) := by
    rw [← Real.rpow_neg_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hγ1))
  rw [hPL, hu_m, Real.norm_eq_abs,
    abs_of_nonpos (by nlinarith [Real.rpow_pos_of_pos hm_pos (γ : ℝ)])]
  ring

/-- Action of `uniformPiecewiseLinearCLM` on `cuspHolder a b hγ0 hγ1` with `N = 2` at the
first-cell midpoint `a + (b - a) / 4`. -/
theorem uniformPiecewiseLinearCLM_cusp_two_midpoint {a b : ℝ} (hab : a < b) {γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let m := a + (b - a) / 4
    have hm : m ∈ Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    ‖uniformPiecewiseLinearCLM hab 2 (by decide) hγ1 (cuspHolder a b hγ0 hγ1) ⟨m, hm⟩ -
        cuspHolder a b hγ0 hγ1 ⟨m, hm⟩‖ =
      ((2 : ℝ) ^ (-(γ : ℝ)) - 2⁻¹) * ((b - a) / 2) ^ (γ : ℝ) := by
  intro m hm
  have hcongr : (uniform hab.le 2 (by decide)).piecewiseLinear
      (fun t ↦ cuspHolder a b hγ0 hγ1 (projIcc a b hab.le t)) =
      (uniform hab.le 2 (by decide)).piecewiseLinear (fun t : ℝ ↦ (t - a) ^ (γ : ℝ)) :=
    piecewiseLinear_congr_pts (uniform hab.le 2 (by decide)) fun j ↦ by
      rw [projIcc_of_mem hab.le ((uniform hab.le 2 (by decide)).pts_mem_Icc j), cuspHolder_apply]
  rw [uniformPiecewiseLinearCLM_apply, hcongr, cuspHolder_apply]
  simpa only [mesh_uniform, Nat.cast_ofNat] using
    norm_piecewiseLinear_cusp_two_midpoint hab hγ0 hγ1

/-- **Sharpness witness** for `norm_piecewiseLinear_sub_le_of_holderOnWith`: on the `N = 2`
uniform grid, `u t = |t - (a + (b - a) / 4)| ^ γ` has `HolderOnWith 1 γ u (Set.Icc a b)` and
attains exact equality `2 ^ (-γ) * 1 * P.mesh ^ γ` at `m = a + (b - a) / 4`. -/
theorem norm_piecewiseLinear_sub_cusp_sharp {a b : ℝ} (hab : a < b) {γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let P := uniform hab.le 2 (by decide)
    let m := a + (b - a) / 4
    let u : ℝ → ℝ := fun t ↦ |t - m| ^ (γ : ℝ)
    HolderOnWith 1 γ u (Icc a b) ∧
      ‖P.piecewiseLinear u m - u m‖ = (2 : ℝ) ^ (-(γ : ℝ)) * (1 : ℝ≥0) * P.mesh ^ (γ : ℝ) := by
  intro P m u
  have hm_pos : 0 < P.mesh := P.mesh_pos_of_lt hab
  have hm_eq : P.mesh = (b - a) / 2 := mesh_uniform hab.le 2 (by decide)
  have hholder : HolderOnWith 1 γ u (Icc a b) := by
    have hc : HolderWith 1 γ (fun x : ℝ ↦ |x| ^ (γ : ℝ)) := by
      simpa only [Real.norm_eq_abs] using TauCeti.holderWith_norm_rpow (E := ℝ) hγ1
    refine HolderOnWith.of_dist_le fun s _ t _ ↦ ?_
    simpa only [u, Real.dist_eq, sub_sub_sub_cancel_right] using hc.dist_le (s - m) (t - m)
  refine ⟨hholder, ?_⟩
  have h0 : P.pts 0 = a := uniform_two_pts_zero hab
  have h1 : P.pts 1 = a + (b - a) / 2 := uniform_two_pts_one hab
  have hu0 : u (P.pts 0) = (2 : ℝ) ^ (-(γ : ℝ)) * P.mesh ^ (γ : ℝ) := by
    have hdist : |P.pts 0 - m| = 2⁻¹ * P.mesh := by
      rw [h0]; dsimp only [m]; rw [hm_eq, abs_of_nonpos (by linarith)]; ring
    dsimp only [u]
    rw [hdist, Real.mul_rpow (by norm_num) hm_pos.le, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hu1 : u (P.pts 1) = (2 : ℝ) ^ (-(γ : ℝ)) * P.mesh ^ (γ : ℝ) := by
    have hdist : |P.pts 1 - m| = 2⁻¹ * P.mesh := by
      rw [h1]; dsimp only [m]; rw [hm_eq, abs_of_nonneg (by linarith)]; ring
    dsimp only [u]
    rw [hdist, Real.mul_rpow (by norm_num) hm_pos.le, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
  have hum : u m = 0 := by
    dsimp only [u]; rw [sub_self, abs_zero, Real.zero_rpow (NNReal.coe_pos.mpr hγ0).ne']
  have hPL : P.piecewiseLinear u m = (2 : ℝ) ^ (-(γ : ℝ)) * P.mesh ^ (γ : ℝ) := by
    rw [P.piecewiseLinear_eq_lineMap u ⟨0, P.hn⟩ (uniform_two_midpoint_mem hab),
      uniform_two_midpoint_ratio hab]
    change AffineMap.lineMap (u (P.pts 0)) (u (P.pts 1)) 2⁻¹ = _
    rw [hu0, hu1, AffineMap.lineMap_same, AffineMap.const_apply]
  rw [hPL, hum, sub_zero, NNReal.coe_one, mul_one, Real.norm_of_nonneg (by positivity)]

/-- Smooth `C^{1,1}` non-vacuity witness for
`norm_piecewiseLinear_sub_le_of_hasDerivWithinAt_holderOnWith`: for `u t = (t - a)^2 / 2`
(`u' t = t - a`, `K = 1`, `γ = 1`), the `N = 2` first-cell midpoint error equals `8⁻¹ * P.mesh ^ 2`
(strictly inside `2 ^ (-2) * 1 * P.mesh ^ (1 + 1)`). -/
theorem norm_piecewiseLinear_sub_half_sq_two_midpoint {a b : ℝ} (hab : a < b) :
    let P := uniform hab.le 2 (by decide)
    let m := a + (b - a) / 4
    let u : ℝ → ℝ := fun t ↦ (t - a) ^ 2 / 2
    (∀ t ∈ Icc a b, HasDerivWithinAt u (t - a) (Icc a b) t) ∧
      HolderOnWith 1 1 (fun t : ℝ ↦ t - a) (Icc a b) ∧
      ‖P.piecewiseLinear u m - u m‖ = 8⁻¹ * P.mesh ^ 2 := by
  intro P m u
  refine ⟨fun t _ ↦ ?_, ?_, ?_⟩
  · have hsub : HasDerivAt (fun x : ℝ ↦ x - a) 1 t := (hasDerivAt_id t).sub_const a
    have hmul : HasDerivAt (fun x : ℝ ↦ ((x - a) * (x - a)) / 2) (t - a) t := by
      convert (hsub.mul hsub).div_const 2 using 1
      ring
    have heq : u = fun x : ℝ ↦ ((x - a) * (x - a)) / 2 := by
      funext x; dsimp only [u]; rw [sq]
    rw [heq]
    exact hmul.hasDerivWithinAt
  · refine HolderOnWith.of_dist_le fun s _ t _ ↦ ?_
    simp [Real.dist_eq]
  · have h0 : P.pts 0 = a := uniform_two_pts_zero hab
    have h1 : P.pts 1 = a + (b - a) / 2 := uniform_two_pts_one hab
    have hm_eq : P.mesh = (b - a) / 2 := mesh_uniform hab.le 2 (by decide)
    have hPL : P.piecewiseLinear u m = (b - a) ^ 2 / 16 := by
      rw [P.piecewiseLinear_eq_lineMap u ⟨0, P.hn⟩ (uniform_two_midpoint_mem hab),
        uniform_two_midpoint_ratio hab]
      change AffineMap.lineMap (u (P.pts 0)) (u (P.pts 1)) 2⁻¹ = _
      rw [h0, h1]
      dsimp only [u]
      rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      ring
    have hum : u m = (b - a) ^ 2 / 32 := by
      dsimp only [u, m]; ring
    have hnn : 0 ≤ (b - a) ^ 2 / 16 - (b - a) ^ 2 / 32 := by
      have hsq : 0 ≤ (b - a) ^ 2 := sq_nonneg _
      linarith
    rw [hPL, hum, hm_eq, Real.norm_of_nonneg hnn]
    ring

end Witnesses

end IntervalSubdivision

end
