module

public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto
public import PaperLib.InformationTheory.RateDistortion.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Extended Rate-Distortion, Hahn–Banach Strong Duality, and Blahut–Arimoto Convergence

Extended-real base-$2$ discrete rate-distortion $R_2(p, d, D) \in [0, \infty]$ (`erateDistortion`),
its bridge to the natural-base rate-distortion function `rateDistortion`, compact simplex
attainment, convexity on feasible distortions, Hahn–Banach strong Lagrangian duality
$R(p, d, D) = \sup_{\beta \ge 0} (g(p, d, \beta) - \beta D)$, the global $O(1/N)$ suboptimality
bound and convergence of `blahutArimotoIter` to $g(p, d, \beta)$, and Shannon's binary symmetric
source rate-distortion benchmark on `Bool`.

## Main declarations

- `InformationTheory.erateDistortion`, `InformationTheory.erateDistortion_def`,
  `InformationTheory.erateDistortion_antitone`,
  `InformationTheory.erateDistortion_le_of_mem_rdFeasibleChannels`,
  `InformationTheory.le_erateDistortion`, `InformationTheory.erateDistortion_eq_top_iff`,
  `InformationTheory.erateDistortion_eq_zero_of_const_le`,
  `InformationTheory.erateDistortion_le_pmfEntropyBase_two`,
  `InformationTheory.erateDistortion_le_logb_card_left`,
  `InformationTheory.erateDistortion_le_logb_card_right`,
  `InformationTheory.erateDistortion_eq_ofReal_rateDistortion_div_log_two`,
  `InformationTheory.toReal_erateDistortion_eq_rateDistortion_div_log_two`,
  `InformationTheory.rateDistortion_attained`, `InformationTheory.erateDistortion_attained`,
  `InformationTheory.erateDistortion_convex`.
- `InformationTheory.rdLagrangian_mul_log_two_div_log_two`, `InformationTheory.rdDualInf`,
  `InformationTheory.rdDualInf_def`, `InformationTheory.bddBelow_range_rdLagrangian`,
  `InformationTheory.rdDualInf_le`, `InformationTheory.rdDualInf_attained`,
  `InformationTheory.rateDistortion_eq_iSup_dual`,
  `InformationTheory.toReal_erateDistortion_eq_iSup_dual`.
- `InformationTheory.klDiv_output_le_conditional`,
  `InformationTheory.blahutArimoto_lagrangian_bound`,
  `InformationTheory.blahutArimoto_lagrangian_bound_base_two`,
  `InformationTheory.tendsto_rdLagrangian_blahutArimotoIter`.
- `InformationTheory.erateDistortion_uniformBool_hammingDistortion`,
  `InformationTheory.rateDistortion_uniformBool_hammingDistortion`,
  `InformationTheory.erateDistortion_uniformBool_hammingDistortion_zero`,
  `InformationTheory.erateDistortion_uniformBool_hammingDistortion_half`,
  `InformationTheory.exists_bool_erateDistortion_strict_separation`,
  `InformationTheory.tendsto_rdLagrangian_blahutArimotoIter_uniformBool_hammingDistortion`.

## References

* Jianfeng Xu, *Closure-Preserving Rate-Distortion for Reversible Logging*, arXiv:2606.16592
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

/-! ### Extended base-2 rate-distortion and compact simplex attainment -/

section ExtendedRateDistortion

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos_duality : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma channelMutualInfo_const_pure_duality (p : PMF X) (y₀ : Y) :
    channelMutualInfo p (fun _ : X ↦ PMF.pure y₀) = 0 := by
  have hout : channelOutputPMF p (fun _ : X ↦ PMF.pure y₀) = PMF.pure y₀ := by
    ext y; rw [channelOutputPMF_apply_fintype]; classical
    by_cases hy : y = y₀
    · subst hy
      have h1 : ∑ x : X, p x = 1 := (tsum_fintype fun x ↦ p x).symm.trans p.tsum_coe
      simp [PMF.pure_apply, h1]
    · simp [PMF.pure_apply, hy]
  rw [channelMutualInfo_def, hout, pmfShannonEntropyReal_pure]; simp

omit [Fintype X] in
private lemma channelPolytope_isCompact_duality :
    IsCompact {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} := by
  have hK_eq : {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} =
      (⋂ x : X, ⋂ y : Y, {w : X → Y → ℝ | 0 ≤ w x y}) ∩
        (⋂ x : X, {w : X → Y → ℝ | ∑ y : Y, w x y = 1}) := by ext w; simp
  have hK_closed :
      IsClosed {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} := by
    rw [hK_eq]
    exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hK_closed fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun x y ↦ (Finset.single_le_sum (fun y' _ ↦ hw0 x y') (Finset.mem_univ y)).trans_eq
      (hw1 x)⟩

omit [Fintype X] in
private lemma channel_of_polytope_duality {w : X → Y → ℝ} (hw0 : ∀ x y, 0 ≤ w x y)
    (hw1 : ∀ x, ∑ y : Y, w x y = 1) :
    ∃ W : DiscreteChannel X Y, ∀ x y, (W x y).toReal = w x y :=
  ⟨fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (w x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw0 x y, hw1 x, ENNReal.ofReal_one]),
    fun x y ↦ by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 x y)]⟩

private def polyDistDuality (p : PMF X) (d : X → Y → ℝ) (w : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * w x y * d x y

private def polyMutualInfoNatDuality (p : PMF X) (w : X → Y → ℝ) : ℝ :=
  (∑ y : Y, Real.negMulLog (∑ x : X, (p x).toReal * w x y)) -
    ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (w x y)

private lemma continuous_polyDistDuality (p : PMF X) (d : X → Y → ℝ) :
    Continuous (polyDistDuality p d) := by unfold polyDistDuality; fun_prop

private lemma continuous_polyMutualInfoNatDuality (p : PMF X) :
    Continuous (polyMutualInfoNatDuality (Y := Y) p) := by unfold polyMutualInfoNatDuality; fun_prop

private lemma polyMutualInfoNatDuality_channel (p : PMF X) (W : DiscreteChannel X Y) :
    polyMutualInfoNatDuality (Y := Y) p (fun x y ↦ (W x y).toReal) = channelMutualInfoNat p W := by
  unfold polyMutualInfoNatDuality
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
  simp_rw [← toReal_channelOutputPMF_apply, pmfShannonEntropyReal_def]

/-- Extended-real base-$2$ **rate-distortion function**
$R_2(p, d, D) = \inf \{ \mathrm{ENNReal.ofReal}(I(p, W)) : W \in \mathcal{W}(p, d, D) \}
\in [0, \infty]$. Returns `⊤` when `rdFeasibleChannels p d D` is empty. -/
def erateDistortion (p : PMF X) (d : X → Y → ℝ) (D : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ W ∈ rdFeasibleChannels p d D, r = ENNReal.ofReal (channelMutualInfo p W)}

/-- Definitional unfolding of `erateDistortion`. -/
lemma erateDistortion_def (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    erateDistortion p d D =
      sInf {r : ℝ≥0∞ | ∃ W ∈ rdFeasibleChannels p d D,
        r = ENNReal.ofReal (channelMutualInfo p W)} := rfl

/-- `erateDistortion p d` is antitone in the distortion threshold `D`:
`D₁ ≤ D₂ → erateDistortion p d D₂ ≤ erateDistortion p d D₁`. -/
theorem erateDistortion_antitone (p : PMF X) (d : X → Y → ℝ) :
    Antitone (erateDistortion p d) := fun _ _ hD ↦
  sInf_le_sInf fun _ ⟨W, hW, hr⟩ ↦ ⟨W, rdFeasibleChannels_mono p d hD hW, hr⟩

/-- Any feasible test channel `W ∈ rdFeasibleChannels p d D` upper-bounds
`erateDistortion p d D`. -/
theorem erateDistortion_le_of_mem_rdFeasibleChannels {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    {W : DiscreteChannel X Y} (hW : W ∈ rdFeasibleChannels p d D) :
    erateDistortion p d D ≤ ENNReal.ofReal (channelMutualInfo p W) :=
  sInf_le ⟨W, hW, rfl⟩

/-- Lower-bound criterion for `erateDistortion p d D`. -/
theorem le_erateDistortion {p : PMF X} {d : X → Y → ℝ} {D : ℝ} {r : ℝ≥0∞}
    (hr : ∀ W ∈ rdFeasibleChannels p d D, r ≤ ENNReal.ofReal (channelMutualInfo p W)) :
    r ≤ erateDistortion p d D :=
  le_sInf fun _ ⟨W, hW, h⟩ ↦ h ▸ hr W hW

/-- `erateDistortion p d D = ⊤` if and only if no channel achieves expected distortion `≤ D`. -/
theorem erateDistortion_eq_top_iff (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    erateDistortion p d D = ⊤ ↔ ∀ W : DiscreteChannel X Y, D < expectedDistortion p W d := by
  refine ⟨fun htop W ↦ by_contra fun hW ↦ (lt_irrefl ⊤)
    (htop ▸ (erateDistortion_le_of_mem_rdFeasibleChannels (not_lt.mp hW)).trans_lt
      ENNReal.ofReal_lt_top), fun hinf ↦ ?_⟩
  rw [erateDistortion_def,
    show {r : ℝ≥0∞ | ∃ W ∈ rdFeasibleChannels p d D,
        r = ENNReal.ofReal (channelMutualInfo p W)} = ∅ by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun W hW _ ↦ (hinf W).not_ge hW, sInf_empty]

/-- If a constant deterministic channel `fun _ ↦ PMF.pure y₀` achieves distortion `≤ D`, then
`erateDistortion p d D = 0`. -/
theorem erateDistortion_eq_zero_of_const_le {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (h : ∃ y₀ : Y, expectedDistortion p (fun _ ↦ PMF.pure y₀) d ≤ D) :
    erateDistortion p d D = 0 := by
  obtain ⟨y₀, hy₀⟩ := h
  exact le_antisymm ((erateDistortion_le_of_mem_rdFeasibleChannels hy₀).trans_eq <| by
    rw [channelMutualInfo_const_pure_duality, ENNReal.ofReal_zero]) bot_le

/-- Whenever `D` is feasible, `erateDistortion p d D ≤ ENNReal.ofReal (pmfEntropyBase 2 p)`. -/
theorem erateDistortion_le_pmfEntropyBase_two {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    erateDistortion p d D ≤ ENNReal.ofReal (pmfEntropyBase 2 p) :=
  let ⟨W, hW⟩ := hfeas
  (erateDistortion_le_of_mem_rdFeasibleChannels hW).trans
    (ENNReal.ofReal_le_ofReal (channelMutualInfo_le_pmfEntropyBase_two p W))

/-- Whenever `D` is feasible,
`erateDistortion p d D ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card X))`. -/
theorem erateDistortion_le_logb_card_left {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    erateDistortion p d D ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card X)) :=
  let ⟨W, hW⟩ := hfeas
  (erateDistortion_le_of_mem_rdFeasibleChannels hW).trans
    (ENNReal.ofReal_le_ofReal (channelMutualInfo_le_logb_card_left p W))

/-- Whenever `D` is feasible,
`erateDistortion p d D ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card Y))`. -/
theorem erateDistortion_le_logb_card_right {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    erateDistortion p d D ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card Y)) :=
  let ⟨W, hW⟩ := hfeas
  (erateDistortion_le_of_mem_rdFeasibleChannels hW).trans
    (ENNReal.ofReal_le_ofReal (channelMutualInfo_le_logb_card_right p W))

/-- **Compact simplex attainment of `rateDistortion`**: whenever `rdFeasibleChannels p d D` is
nonempty, there exists a feasible channel `W₀` attaining
`channelMutualInfoNat p W₀ = rateDistortion p d D`. -/
theorem rateDistortion_attained {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    ∃ W ∈ rdFeasibleChannels p d D, channelMutualInfoNat p W = rateDistortion p d D := by
  let KD : Set (X → Y → ℝ) :=
    {w | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1} ∩ {w | polyDistDuality p d w ≤ D}
  have hKD_compact : IsCompact KD :=
    channelPolytope_isCompact_duality.of_isClosed_subset
      (channelPolytope_isCompact_duality.isClosed.inter
        (isClosed_le (continuous_polyDistDuality p d) continuous_const)) Set.inter_subset_left
  obtain ⟨W₁, hW₁⟩ := hfeas
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hKD_compact.exists_isMinOn
    ⟨fun x y ↦ (W₁ x y).toReal,
      ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W₁ x).sum_toReal_eq_one⟩, hW₁⟩
    (continuous_polyMutualInfoNatDuality (Y := Y) p).continuousOn
  obtain ⟨W₀, hW₀⟩ := channel_of_polytope_duality hw₀_mem.1.1 hw₀_mem.1.2
  have hw₀_eq : (fun x y ↦ (W₀ x y).toReal) = w₀ := funext fun x ↦ funext (hW₀ x)
  have hW₀_dist : W₀ ∈ rdFeasibleChannels p d D := by
    change polyDistDuality p d (fun x y ↦ (W₀ x y).toReal) ≤ D; exact hw₀_eq ▸ hw₀_mem.2
  refine ⟨W₀, hW₀_dist, le_antisymm ?_ (rateDistortion_le_of_mem_rdFeasibleChannels hW₀_dist)⟩
  refine le_csInf ⟨channelMutualInfoNat p W₀, W₀, hW₀_dist, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩
  rw [← polyMutualInfoNatDuality_channel p W₀, ← polyMutualInfoNatDuality_channel p W, hw₀_eq]
  exact hw₀_min ⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩, hW⟩

/-- Bridge relating extended-real base-$2$ `erateDistortion` and natural-base `rateDistortion` on
feasible distortion thresholds. -/
theorem erateDistortion_eq_ofReal_rateDistortion_div_log_two {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    erateDistortion p d D = ENNReal.ofReal (rateDistortion p d D / Real.log 2) := by
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := rateDistortion_attained hfeas
  have hlog2 := log_two_pos_duality
  refine le_antisymm ?_ (le_erateDistortion fun W hW ↦ ENNReal.ofReal_le_ofReal ?_)
  · exact (erateDistortion_le_of_mem_rdFeasibleChannels hW₀_feas).trans_eq <| by
      rw [← hW₀_eq, channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
        mul_div_cancel_left₀ _ hlog2.ne']
  · rw [div_le_iff₀ hlog2, mul_comm, ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
    exact rateDistortion_le_of_mem_rdFeasibleChannels hW

/-- Real-valued bridge `(erateDistortion p d D).toReal = rateDistortion p d D / Real.log 2` on
feasible distortion thresholds. -/
theorem toReal_erateDistortion_eq_rateDistortion_div_log_two {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    (erateDistortion p d D).toReal = rateDistortion p d D / Real.log 2 := by
  rw [erateDistortion_eq_ofReal_rateDistortion_div_log_two hfeas,
    ENNReal.toReal_ofReal (div_nonneg (rateDistortion_nonneg hfeas) log_two_pos_duality.le)]

/-- **Compact simplex attainment of `erateDistortion`**: whenever `rdFeasibleChannels p d D` is
nonempty, there exists a feasible channel `W₀` attaining
`ENNReal.ofReal (channelMutualInfo p W₀) = erateDistortion p d D`. -/
theorem erateDistortion_attained {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    ∃ W ∈ rdFeasibleChannels p d D,
      ENNReal.ofReal (channelMutualInfo p W) = erateDistortion p d D := by
  obtain ⟨W₀, hW₀_feas, hW₀_eq⟩ := rateDistortion_attained hfeas
  exact ⟨W₀, hW₀_feas, by
    rw [erateDistortion_eq_ofReal_rateDistortion_div_log_two hfeas, ← hW₀_eq,
      channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      mul_div_cancel_left₀ _ log_two_pos_duality.ne']⟩

/-- **Convexity of `erateDistortion`** on feasible distortions: for feasible `D₁, D₂` and
nonnegative weights `a + b = 1`,
`(erateDistortion p d (a * D₁ + b * D₂)).toReal ≤
  a * (erateDistortion p d D₁).toReal + b * (erateDistortion p d D₂).toReal`. -/
theorem erateDistortion_convex {p : PMF X} {d : X → Y → ℝ} {D₁ D₂ a b : ℝ}
    (h₁ : erateDistortion p d D₁ ≠ ⊤) (h₂ : erateDistortion p d D₂ ≠ ⊤)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (erateDistortion p d (a * D₁ + b * D₂)).toReal ≤
      a * (erateDistortion p d D₁).toReal + b * (erateDistortion p d D₂).toReal := by
  have feas_of (D : ℝ) (h : erateDistortion p d D ≠ ⊤) : (rdFeasibleChannels p d D).Nonempty :=
    by_contra fun hemp ↦ h ((erateDistortion_eq_top_iff p d D).mpr fun W ↦
      not_le.mp fun hle ↦ hemp ⟨W, hle⟩)
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Nonneg.ext hab
  obtain ⟨W₁, hW₁⟩ := feas_of D₁ h₁; obtain ⟨W₂, hW₂⟩ := feas_of D₂ h₂
  have hfeas₁₂ : (rdFeasibleChannels p d (a * D₁ + b * D₂)).Nonempty :=
    ⟨channelMix hab' W₁ W₂, channelMix_mem_rdFeasibleChannels hab' hW₁ hW₂⟩
  rw [toReal_erateDistortion_eq_rateDistortion_div_log_two hfeas₁₂,
    toReal_erateDistortion_eq_rateDistortion_div_log_two ⟨W₁, hW₁⟩,
    toReal_erateDistortion_eq_rateDistortion_div_log_two ⟨W₂, hW₂⟩,
    div_le_iff₀ log_two_pos_duality]
  have hlog2 := log_two_pos_duality
  calc rateDistortion p d ((a' : ℝ) * D₁ + (b' : ℝ) * D₂)
      ≤ (a' : ℝ) * rateDistortion p d D₁ + (b' : ℝ) * rateDistortion p d D₂ :=
        rateDistortion_mix_le p d ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ hab'
    _ = (a * (rateDistortion p d D₁ / Real.log 2) +
          b * (rateDistortion p d D₂ / Real.log 2)) * Real.log 2 := by
        change a * rateDistortion p d D₁ + b * rateDistortion p d D₂ = _; field_simp [hlog2.ne']

end ExtendedRateDistortion

/-! ### Lagrangian dual infimum and Hahn–Banach strong duality -/

section LagrangianDuality

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Scaling identity relating `rdLagrangian` (in nats) at slope `β * Real.log 2` to base-$2$
channel mutual information plus `β * expectedDistortion`. -/
theorem rdLagrangian_mul_log_two_div_log_two (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (W : DiscreteChannel X Y) :
    rdLagrangian p d (β * Real.log 2) W / Real.log 2 =
      channelMutualInfo p W + β * expectedDistortion p W d := by
  have hlog2 := log_two_pos_duality.ne'
  rw [rdLagrangian_def, channelMutualInfoNat_eq_log_two_mul_channelMutualInfo, add_div,
    mul_div_cancel_left₀ _ hlog2]
  congr 1; field_simp [hlog2]

/-- Rate-distortion Lagrangian dual function
$g(p, d, \beta) = \inf_{W} (I_{\mathrm{nat}}(p, W) + \beta\, D(p, W, d))$. -/
def rdDualInf (p : PMF X) (d : X → Y → ℝ) (β : ℝ) : ℝ :=
  sInf (Set.range (rdLagrangian p d β))

/-- Definitional unfolding of `rdDualInf`. -/
lemma rdDualInf_def (p : PMF X) (d : X → Y → ℝ) (β : ℝ) :
    rdDualInf p d β = sInf (Set.range (rdLagrangian p d β)) := rfl

/-- `Set.range (rdLagrangian p d β)` is always bounded below. -/
theorem bddBelow_range_rdLagrangian (p : PMF X) (d : X → Y → ℝ) (β : ℝ) :
    BddBelow (Set.range (rdLagrangian p d β)) := by
  let M : ℝ := ∑ x : X, ∑ y : Y, |d x y|
  have hM (x : X) (y : Y) : |d x y| ≤ M :=
    (Finset.single_le_sum (f := fun y' ↦ |d x y'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ y)).trans (Finset.single_le_sum (f := fun x' ↦ ∑ y' : Y, |d x' y'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
  refine ⟨-|β| * M, ?_⟩; rintro _ ⟨W, rfl⟩
  have hdist_lo : -M ≤ expectedDistortion p W d := by
    have hup := expectedDistortion_le_const p W (d := fun x y ↦ -d x y) (M := M)
      fun x y ↦ by linarith [(abs_le.mp (hM x y)).1]
    rw [expectedDistortion_def] at hup ⊢
    simp_rw [mul_neg, Finset.sum_neg_distrib] at hup; linarith
  have hdist_hi : expectedDistortion p W d ≤ M :=
    expectedDistortion_le_const p W fun x y ↦ (abs_le.mp (hM x y)).2
  have hβd : -|β| * M ≤ β * expectedDistortion p W d := by
    by_cases hβ : 0 ≤ β
    · rw [abs_of_nonneg hβ]; nlinarith
    · push Not at hβ; rw [abs_of_neg hβ]; nlinarith
  rw [rdLagrangian_def]; linarith [channelMutualInfoNat_nonneg p W]

/-- Every discrete channel `W` satisfies `rdDualInf p d β ≤ rdLagrangian p d β W`. -/
theorem rdDualInf_le (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (W : DiscreteChannel X Y) :
    rdDualInf p d β ≤ rdLagrangian p d β W :=
  csInf_le (bddBelow_range_rdLagrangian p d β) ⟨W, rfl⟩

/-- On a nonempty finite output alphabet `Y`, `rdDualInf p d β` is attained by an optimal
discrete channel `W₀`. -/
theorem rdDualInf_attained [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) (β : ℝ) :
    ∃ W : DiscreteChannel X Y, rdLagrangian p d β W = rdDualInf p d β := by
  let W_unif : DiscreteChannel X Y := fun _ ↦ PMF.uniformFintype Y
  have hcont : Continuous (fun w ↦ polyMutualInfoNatDuality (Y := Y) p w +
      β * polyDistDuality p d w) :=
    (continuous_polyMutualInfoNatDuality (Y := Y) p).add
      (continuous_const.mul (continuous_polyDistDuality p d))
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := channelPolytope_isCompact_duality.exists_isMinOn
    ⟨fun x y ↦ (W_unif x y).toReal, fun _ _ ↦ ENNReal.toReal_nonneg,
      fun x ↦ (W_unif x).sum_toReal_eq_one⟩ hcont.continuousOn
  obtain ⟨W₀, hW₀⟩ := channel_of_polytope_duality hw₀_mem.1 hw₀_mem.2
  have hw₀_eq : (fun x y ↦ (W₀ x y).toReal) = w₀ := funext fun x ↦ funext (hW₀ x)
  refine ⟨W₀, le_antisymm ?_ (rdDualInf_le p d β W₀)⟩
  refine le_csInf ⟨rdLagrangian p d β W₀, ⟨W₀, rfl⟩⟩ ?_
  rintro _ ⟨W, rfl⟩
  rw [rdLagrangian_def, rdLagrangian_def, ← polyMutualInfoNatDuality_channel p W₀,
    ← polyMutualInfoNatDuality_channel p W]
  change polyMutualInfoNatDuality (Y := Y) p (fun x y ↦ (W₀ x y).toReal) +
    β * polyDistDuality p d (fun x y ↦ (W₀ x y).toReal) ≤ _
  rw [hw₀_eq]
  exact hw₀_min ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩

/-- **Lagrangian strong duality for finite-alphabet rate-distortion**: for every feasible
distortion threshold `D`,
`rateDistortion p d D = sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualInf p d β - β * D}`. -/
theorem rateDistortion_eq_iSup_dual {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    rateDistortion p d D =
      sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualInf p d β - β * D} := by
  let S_dual : Set ℝ := {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualInf p d β - β * D}
  obtain ⟨W₀, hW₀_d, hW₀_r⟩ := rateDistortion_attained hfeas
  have hW₀_dist : expectedDistortion p W₀ d ≤ D := hW₀_d
  have hweak : ∀ v ∈ S_dual, v ≤ rateDistortion p d D := by
    rintro v ⟨β, hβ0, rfl⟩; rw [← hW₀_r]
    have hle := rdDualInf_le p d β W₀; rw [rdLagrangian_def] at hle; nlinarith
  refine le_antisymm ?_ (csSup_le ⟨rdDualInf p d 0 - 0 * D, 0, le_rfl, rfl⟩ hweak)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let epi : Set (ℝ × ℝ) :=
    {z | ∃ W : DiscreteChannel X Y, expectedDistortion p W d ≤ z.1 ∧ channelMutualInfoNat p W ≤ z.2}
  have hepi_convex : Convex ℝ epi := by
    rintro ⟨δ₁, r₁⟩ ⟨W₁, hW₁d, hW₁r⟩ ⟨δ₂, r₂⟩ ⟨W₂, hW₂d, hW₂r⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Nonneg.ext hab
    refine ⟨channelMix hab' W₁ W₂, ?_, (channelMutualInfoNat_channelMix_le hab' p W₁ W₂).trans
      (add_le_add (mul_le_mul_of_nonneg_left hW₁r ha) (mul_le_mul_of_nonneg_left hW₂r hb))⟩
    rw [expectedDistortion_channelMix hab' p W₁ W₂ d]
    exact add_le_add (mul_le_mul_of_nonneg_left hW₁d ha) (mul_le_mul_of_nonneg_left hW₂d hb)
  have hepi_closed : IsClosed epi := by
    let img : Set (ℝ × ℝ) :=
      (fun w ↦ (polyDistDuality p d w, polyMutualInfoNatDuality (Y := Y) p w)) ''
        {w : X → Y → ℝ | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1}
    have himg_compact : IsCompact img := channelPolytope_isCompact_duality.image
      ((continuous_polyDistDuality p d).prodMk (continuous_polyMutualInfoNatDuality (Y := Y) p))
    refine IsSeqClosed.isClosed fun u z hu huz ↦ ?_
    have hs (n : ℕ) : ∃ s ∈ img, s.1 ≤ (u n).1 ∧ s.2 ≤ (u n).2 := by
      obtain ⟨Wn, hWnd, hWnr⟩ := hu n
      exact ⟨(polyDistDuality p d (fun x y ↦ (Wn x y).toReal),
          polyMutualInfoNatDuality (Y := Y) p (fun x y ↦ (Wn x y).toReal)),
        ⟨_, ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (Wn x).sum_toReal_eq_one⟩, rfl⟩,
        hWnd, by rwa [polyMutualInfoNatDuality_channel]⟩
    choose s hs_mem hs_le using hs
    obtain ⟨_, ⟨w, ⟨hw0, hw1⟩, rfl⟩, φ, hφ_mono, hφ_lim⟩ := himg_compact.tendsto_subseq hs_mem
    have hu_lim : Tendsto (u ∘ φ) atTop (nhds z) := huz.comp hφ_mono.tendsto_atTop
    have h1 : polyDistDuality p d w ≤ z.1 := le_of_tendsto_of_tendsto'
      (continuous_fst.continuousAt.tendsto.comp hφ_lim)
      (continuous_fst.continuousAt.tendsto.comp hu_lim) fun n ↦ (hs_le (φ n)).1
    have h2 : polyMutualInfoNatDuality (Y := Y) p w ≤ z.2 := le_of_tendsto_of_tendsto'
      (continuous_snd.continuousAt.tendsto.comp hφ_lim)
      (continuous_snd.continuousAt.tendsto.comp hu_lim) fun n ↦ (hs_le (φ n)).2
    obtain ⟨W, hW⟩ := channel_of_polytope_duality hw0 hw1
    have hw_eq : (fun x y ↦ (W x y).toReal) = w := funext fun x ↦ funext (hW x)
    exact ⟨W, by change polyDistDuality p d (fun x y ↦ (W x y).toReal) ≤ z.1; rwa [hw_eq],
      by rwa [← polyMutualInfoNatDuality_channel, hw_eq]⟩
  let t : ℝ := rateDistortion p d D - ε / 2
  have hnot : (D, t) ∉ epi := by
    rintro ⟨W, hWd, hWr⟩
    have := rateDistortion_le_of_mem_rdFeasibleChannels (W := W) hWd
    dsimp only [t] at hWr; linarith
  obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed hepi_convex hepi_closed hnot
  let α : ℝ := f (1, 0); let γ : ℝ := f (0, 1)
  have hf_eq (δ r : ℝ) : f (δ, r) = α * δ + γ * r := by
    have hdec : (δ, r) = δ • ((1 : ℝ), (0 : ℝ)) + r • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm δ α, mul_comm r γ]
  have hα_nn : 0 ≤ α := by
    by_contra! hα_neg
    let M : ℝ := max 0 ((u - γ * channelMutualInfoNat p W₀) / α - expectedDistortion p W₀ d + 1)
    have hM0 : 0 ≤ M := le_max_left _ _
    have hsep := hfb (expectedDistortion p W₀ d + M, channelMutualInfoNat p W₀)
      ⟨W₀, by linarith, le_rfl⟩
    rw [hf_eq] at hsep
    have hmul := mul_le_mul_of_nonpos_left (le_max_right 0
      ((u - γ * channelMutualInfoNat p W₀) / α - expectedDistortion p W₀ d + 1)) hα_neg.le
    have hdiv := mul_div_cancel₀ (u - γ * channelMutualInfoNat p W₀) hα_neg.ne; nlinarith
  have hγ_nn : 0 ≤ γ := by
    by_contra! hγ_neg
    let M : ℝ := max 0 ((u - α * expectedDistortion p W₀ d) / γ - channelMutualInfoNat p W₀ + 1)
    have hM0 : 0 ≤ M := le_max_left _ _
    have hsep := hfb (expectedDistortion p W₀ d, channelMutualInfoNat p W₀ + M)
      ⟨W₀, le_rfl, by linarith⟩
    rw [hf_eq] at hsep
    have hmul := mul_le_mul_of_nonpos_left (le_max_right 0
      ((u - α * expectedDistortion p W₀ d) / γ - channelMutualInfoNat p W₀ + 1)) hγ_neg.le
    have hdiv := mul_div_cancel₀ (u - α * expectedDistortion p W₀ d) hγ_neg.ne; nlinarith
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nn fun hγ0 ↦ by
    have h1 := hfx; have h2 := hfb (D, channelMutualInfoNat p W₀) ⟨W₀, hW₀_dist, le_rfl⟩
    rw [hf_eq, ← hγ0] at h1 h2; linarith
  let β : ℝ := α / γ
  have hinf_bound : t + β * D ≤ rdDualInf p d β :=
    le_csInf ⟨rdLagrangian p d β W₀, ⟨W₀, rfl⟩⟩ fun _ ⟨W, hW⟩ ↦ hW ▸ (by
      have h1 := hfx
      have h2 := hfb (expectedDistortion p W d, channelMutualInfoNat p W) ⟨W, le_rfl, le_rfl⟩
      rw [hf_eq] at h1 h2
      rw [rdLagrangian_def]; refine (lt_of_mul_lt_mul_left ?_ hγ_pos.le).le
      calc γ * (t + β * D) = α * D + γ * t := by dsimp [β]; field_simp [hγ_pos.ne']; ring
        _ < α * expectedDistortion p W d + γ * channelMutualInfoNat p W := h1.trans h2
        _ = γ * (channelMutualInfoNat p W + β * expectedDistortion p W d) := by
            dsimp [β]; field_simp [hγ_pos.ne']; ring)
  have hle_sup := le_csSup ⟨rateDistortion p d D, hweak⟩ ⟨β, div_nonneg hα_nn hγ_nn, rfl⟩
  dsimp only [t] at hinf_bound; linarith

/-- Base-$2$ strong Lagrangian duality corollary for `erateDistortion`:
`(erateDistortion p d D).toReal` equals the supremum over `β ≥ 0` of
`(rdDualInf p d (β * Real.log 2) - (β * Real.log 2) * D) / Real.log 2`. -/
theorem toReal_erateDistortion_eq_iSup_dual {p : PMF X} {d : X → Y → ℝ} {D : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) :
    (erateDistortion p d D).toReal =
      sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧
        v = (rdDualInf p d (β * Real.log 2) - (β * Real.log 2) * D) / Real.log 2} := by
  have hlog2 := log_two_pos_duality
  let S₁ : Set ℝ := {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualInf p d β - β * D}
  let S₂ : Set ℝ := {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧
    v = (rdDualInf p d (β * Real.log 2) - (β * Real.log 2) * D) / Real.log 2}
  have hweak : ∀ v ∈ S₂, v ≤ rateDistortion p d D / Real.log 2 := by
    rintro v ⟨β, hβ, rfl⟩
    refine div_le_div_of_nonneg_right ?_ hlog2.le; rw [rateDistortion_eq_iSup_dual hfeas]
    obtain ⟨W₀, hW₀⟩ := hfeas
    refine le_csSup ⟨channelMutualInfoNat p W₀, ?_⟩ ⟨β * Real.log 2, mul_nonneg hβ hlog2.le, rfl⟩
    rintro w ⟨γ, hγ, rfl⟩
    have hle := (rdDualInf_le p d γ W₀).trans_eq (rdLagrangian_def p d γ W₀)
    have hdist : expectedDistortion p W₀ d ≤ D := hW₀; nlinarith
  have hS₂_ne : S₂.Nonempty :=
    ⟨(rdDualInf p d (0 * Real.log 2) - (0 * Real.log 2) * D) / Real.log 2, 0, le_rfl, rfl⟩
  rw [toReal_erateDistortion_eq_rateDistortion_div_log_two hfeas]
  refine le_antisymm ?_ (csSup_le hS₂_ne hweak)
  rw [div_le_iff₀ hlog2, rateDistortion_eq_iSup_dual hfeas]
  refine csSup_le ⟨rdDualInf p d 0 - 0 * D, 0, le_rfl, rfl⟩ ?_
  rintro w ⟨γ, hγ, rfl⟩; rw [← div_le_iff₀ hlog2]
  exact le_csSup ⟨rateDistortion p d D / Real.log 2, hweak⟩
    ⟨γ / Real.log 2, div_nonneg hγ hlog2.le, by rw [div_mul_cancel₀ _ hlog2.ne']⟩

end LagrangianDuality

/-! ### Global $O(1/N)$ convergence of Blahut–Arimoto -/

section BlahutArimotoConvergence

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Output-marginal contraction of conditional KL divergence**:
$D_{\mathrm{KL}}(p W_1 \Vert p W_2) \le
\sum_{x \in X} p(x)\, D_{\mathrm{KL}}(W_1(\cdot \mid x) \Vert W_2(\cdot \mid x))$
whenever $W_2$ dominates $W_1$ on $\mathrm{supp}(p)$. -/
theorem klDiv_output_le_conditional (p : PMF X) {W₁ W₂ : DiscreteChannel X Y}
    (hdom : ∀ x y, W₂ x y = 0 → p x = 0 ∨ W₁ x y = 0) :
    discreteKLDiv (fun y ↦ (channelOutputPMF p W₁ y).toReal)
        (fun y ↦ (channelOutputPMF p W₂ y).toReal) ≤
      ∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (W₁ x y).toReal) (fun y ↦ (W₂ x y).toReal) := by
  classical
  rw [discreteKLDiv_eq_sum]; simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  let a : X → ℝ := fun x ↦ (p x).toReal * (W₁ x y).toReal
  let b : X → ℝ := fun x ↦ (p x).toReal * (W₂ x y).toReal
  let s : Finset X := Finset.univ.filter fun x ↦ 0 < b x
  have ha_nn (x : X) : 0 ≤ a x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hb_nn (x : X) : 0 ≤ b x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have ha_zero (x : X) (hbx : b x = 0) : a x = 0 := by
    rcases mul_eq_zero.mp hbx with hpx | hw2
    · simp [a, hpx]
    · rcases hdom x y (((ENNReal.toReal_eq_zero_iff (W₂ x y)).mp hw2).resolve_right
        ((W₂ x).apply_ne_top y)) with hpx | hw1
      · simp [a, hpx]
      · simp [a, hw1]
  have ha_sum : ∑ x : X, a x = ∑ x ∈ s, a x := by
    symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx; · rfl
    · exact (ha_zero x (le_antisymm (not_lt.mp hx) (hb_nn x))).symm
  have hb_sum : ∑ x : X, b x = ∑ x ∈ s, b x := by
    symm; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx; · rfl
    · exact (le_antisymm (not_lt.mp hx) (hb_nn x)).symm
  have hrhs_eq : (∑ x : X, (p x).toReal * ((W₁ x y).toReal *
      Real.log ((W₁ x y).toReal / (W₂ x y).toReal))) = ∑ x ∈ s, a x * Real.log (a x / b x) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · have hpx_pos : 0 < (p x).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by simp [b, ← h] at hx
      rw [show a x / b x = (W₁ x y).toReal / (W₂ x y).toReal from
        mul_div_mul_left _ _ hpx_pos.ne']; dsimp [a]; ring
    · have hax := ha_zero x (le_antisymm (not_lt.mp hx) (hb_nn x))
      rw [← mul_assoc]; change a x * _ = 0; simp [hax]
  rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply]
  change (∑ x : X, a x) * Real.log ((∑ x : X, a x) / ∑ x : X, b x) ≤ _
  rw [ha_sum, hb_sum, hrhs_eq]
  rcases s.eq_empty_or_nonempty with hs_empty | hs_ne
  · simp [hs_empty]
  · exact sum_mul_log_div_le hs_ne (fun x _ ↦ ha_nn x) fun x hx ↦ (Finset.mem_filter.mp hx).2

private lemma discreteKLDiv_pmf_nonneg_duality (r q : PMF Y) (hq : ∀ y, q y ≠ 0) :
    0 ≤ discreteKLDiv (fun y ↦ (r y).toReal) (fun y ↦ (q y).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    r.sum_toReal_eq_one q.sum_toReal_eq_one fun y hy ↦ False.elim (hq y
      (((ENNReal.toReal_eq_zero_iff (q y)).mp hy).resolve_right (q.apply_ne_top y)))

private lemma discreteKLDiv_uniformFintype_le_log [Nonempty Y] (r : PMF Y) :
    discreteKLDiv (fun y ↦ (r y).toReal) (fun y ↦ (PMF.uniformFintype Y y).toReal) ≤
      Real.log (Fintype.card Y) := by
  have hterm (y : Y) :
      (r y).toReal * Real.log ((r y).toReal / (PMF.uniformFintype Y y).toReal) =
        -Real.negMulLog (r y).toReal + (r y).toReal * Real.log (Fintype.card Y) := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := r y)) with hr0 | hr_pos
    · simp [← hr0]
    · have hc_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_inv_eq_mul,
        Real.log_mul hr_pos.ne' hc_pos.ne', Real.negMulLog_def]; ring
  rw [discreteKLDiv_eq_sum]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    r.sum_toReal_eq_one, one_mul, ← pmfShannonEntropyReal_def]
  linarith [pmfShannonEntropyReal_nonneg r]

private lemma baMarginalStep_uniform_iter_ne_zero [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    (β : ℝ) :
    ∀ n : ℕ, ∀ y : Y,
      baMarginalStep p (blahutArimotoIter p d β (fun _ ↦ PMF.uniformFintype Y) n) y ≠ 0
  | 0, y => by
    rw [blahutArimotoIter_zero, baMarginalStep_eq_channelOutputPMF, channelOutputPMF_def,
      PMF.bind_const, PMF.uniformFintype_apply, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  | n + 1, y => by
    rw [blahutArimotoIter_succ, baMarginalStep_eq_channelOutputPMF, ← PMF.mem_support_iff,
      support_channelOutputPMF_baChannelStep, PMF.mem_support_iff]
    exact baMarginalStep_uniform_iter_ne_zero p d β n y

/-- **Global $O(1/N)$ Lagrangian convergence rate for `blahutArimotoIter`**: initialized at the
uniform channel `W_unif := fun _ ↦ PMF.uniformFintype Y`, for every `N : ℕ` the `(N + 1)`-th
Blahut–Arimoto iterate `W := blahutArimotoIter p d β (fun _ ↦ PMF.uniformFintype Y) (N + 1)`
satisfies
`0 ≤ rdLagrangian p d β W - rdDualInf p d β ≤ Real.log (Fintype.card Y) / ((N : ℝ) + 1)`. -/
theorem blahutArimoto_lagrangian_bound [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) (β : ℝ)
    (N : ℕ) :
    let W := blahutArimotoIter p d β (fun _ ↦ PMF.uniformFintype Y) (N + 1)
    0 ≤ rdLagrangian p d β W - rdDualInf p d β ∧
      rdLagrangian p d β W - rdDualInf p d β ≤
        Real.log (Fintype.card Y) / ((N : ℝ) + 1) := by
  dsimp only
  let W_unif : DiscreteChannel X Y := fun _ ↦ PMF.uniformFintype Y
  let W_seq := blahutArimotoIter p d β W_unif
  let q_seq (n : ℕ) : PMF Y := baMarginalStep p (W_seq n)
  refine ⟨sub_nonneg.mpr (rdDualInf_le p d β (W_seq (N + 1))), ?_⟩
  obtain ⟨W_star, hW_star⟩ := rdDualInf_attained p d β
  let q_star : PMF Y := channelOutputPMF p W_star
  have hqn_ne := baMarginalStep_uniform_iter_ne_zero p d β
  have hWn1_ne (n : ℕ) (x : X) (y : Y) : W_seq (n + 1) x y ≠ 0 := by
    rw [← PMF.mem_support_iff]; change y ∈ (baChannelStep d β (q_seq n) x).support
    rw [support_baChannelStep_eq_support, PMF.mem_support_iff]; exact hqn_ne n y
  have hstep_n (n : ℕ) : rdLagrangian p d β (W_seq (n + 1)) - rdDualInf p d β ≤
      discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q_seq n y).toReal) -
        discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q_seq (n + 1) y).toReal) := by
    have h1 := baObjective_sub_rdLagrangian_eq_discreteKLDiv p d β W_star (q_seq n)
      (fun y _ ↦ hqn_ne n y)
    have h2 := baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv p d β W_star
      (q_seq n) (fun x y _ _ ↦ hqn_ne n y)
    have h3 := rdLagrangian_le_baObjective p d β (baChannelStep d β (q_seq n)) (q_seq n)
      (fun y _ ↦ hqn_ne n y)
    have hcontr : discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q_seq (n + 1) y).toReal) ≤
        ∑ x : X, (p x).toReal *
          discreteKLDiv (fun y ↦ (W_star x y).toReal) (fun y ↦ (W_seq (n + 1) x y).toReal) :=
      klDiv_output_le_conditional p fun x y hw ↦ False.elim (hWn1_ne n x y hw)
    rw [hW_star] at h1; rw [← blahutArimotoIter_succ p d β W_unif n] at h2 h3
    change baObjective p d β W_star (q_seq n) - rdDualInf p d β = _ at h1; linarith
  have hsum_le : ∑ n ∈ Finset.range (N + 1),
      (rdLagrangian p d β (W_seq (n + 1)) - rdDualInf p d β) ≤ Real.log (Fintype.card Y) := by
    let φ : ℕ → ℝ := fun n ↦
      discreteKLDiv (fun y ↦ (q_star y).toReal) (fun y ↦ (q_seq n y).toReal)
    have hsum1 := (Finset.sum_le_sum fun n _ ↦ hstep_n n).trans_eq
      (by simpa using Finset.sum_range_sub' φ (N + 1))
    have hφ_last : 0 ≤ φ (N + 1) :=
      discreteKLDiv_pmf_nonneg_duality q_star (q_seq (N + 1)) (hqn_ne (N + 1))
    have hφ_zero : φ 0 ≤ Real.log (Fintype.card Y) := by
      have hq0 : q_seq 0 = PMF.uniformFintype Y := by
        dsimp [q_seq, W_seq, W_unif]; rw [channelOutputPMF_def, PMF.bind_const]
      dsimp [φ]; rw [hq0]; exact discreteKLDiv_uniformFintype_le_log q_star
    linarith
  have hanti := antitone_rdLagrangian_blahutArimotoIter p d β W_unif
  have hmul : ((N : ℝ) + 1) * (rdLagrangian p d β (W_seq (N + 1)) - rdDualInf p d β) ≤
      ∑ n ∈ Finset.range (N + 1), (rdLagrangian p d β (W_seq (n + 1)) - rdDualInf p d β) :=
    calc ((N : ℝ) + 1) * (rdLagrangian p d β (W_seq (N + 1)) - rdDualInf p d β)
        = ∑ _n ∈ Finset.range (N + 1), (rdLagrangian p d β (W_seq (N + 1)) - rdDualInf p d β) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun n hn ↦ sub_le_sub_right
          (hanti (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))) _
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]; linarith

/-- Base-$2$ scaled $O(1/N)$ Lagrangian convergence bound for `blahutArimotoIter`:
`(rdLagrangian p d β W - rdDualInf p d β) / Real.log 2` lies in
`[0, Real.logb 2 (Fintype.card Y) / ((N : ℝ) + 1)]`. -/
theorem blahutArimoto_lagrangian_bound_base_two [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    (β : ℝ) (N : ℕ) :
    let W := blahutArimotoIter p d β (fun _ ↦ PMF.uniformFintype Y) (N + 1)
    0 ≤ (rdLagrangian p d β W - rdDualInf p d β) / Real.log 2 ∧
      (rdLagrangian p d β W - rdDualInf p d β) / Real.log 2 ≤
        Real.logb 2 (Fintype.card Y) / ((N : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := blahutArimoto_lagrangian_bound p d β N
  refine ⟨div_nonneg h1 log_two_pos_duality.le, ?_⟩
  rw [Real.logb]
  exact (div_le_div_of_nonneg_right h2 log_two_pos_duality.le).trans_eq (div_right_comm _ _ _)

/-- **Convergence of `blahutArimotoIter` to the Lagrangian dual infimum**:
`rdLagrangian p d β (blahutArimotoIter p d β (fun _ ↦ PMF.uniformFintype Y) N) → rdDualInf p d β`
as `N → ∞`. -/
theorem tendsto_rdLagrangian_blahutArimotoIter [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    (β : ℝ) :
    Filter.Tendsto
      (fun N ↦ rdLagrangian p d β (blahutArimotoIter p d β (fun _ ↦ PMF.uniformFintype Y) N))
      Filter.atTop (nhds (rdDualInf p d β)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hsub : Filter.Tendsto
      (fun N ↦ rdLagrangian p d β
        (blahutArimotoIter p d β (fun _ ↦ PMF.uniformFintype Y) (N + 1)) - rdDualInf p d β)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun N ↦ (blahutArimoto_lagrangian_bound p d β N).1)
      (fun N ↦ (blahutArimoto_lagrangian_bound p d β N).2) <| by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log (Fintype.card Y))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  simpa using hsub.add_const (rdDualInf p d β)

end BlahutArimotoConvergence

/-! ### Shannon's binary symmetric source rate-distortion benchmark on `Bool` -/

section BoolBenchmark

private lemma expectedDistortion_uniformBool_hammingDistortion_eq (W : DiscreteChannel Bool Bool) :
    expectedDistortion (PMF.uniformFintype Bool) W (hammingDistortion Bool) =
      (2⁻¹ : ℝ) * (W true false).toReal + (2⁻¹ : ℝ) * (W false true).toReal := by
  rw [expectedDistortion_def]
  simp only [Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, hammingDistortion_def]
  norm_num

private lemma bool_cond_joint_sub_output_duality (p : PMF Bool) (W : DiscreteChannel Bool Bool) :
    let q := channelOutputPMF p W
    let α : Bool → ℝ := fun y ↦ ((p (!y)).toReal * (W (!y) y).toReal) / (q y).toReal
    pmfShannonEntropyReal (channelJointPMF p W) - pmfShannonEntropyReal q =
      ∑ y : Bool, (q y).toReal * Real.binEntropy (α y) := by
  intro q α
  have hjoint : pmfShannonEntropyReal (channelJointPMF p W) =
      ∑ y : Bool, (Real.negMulLog ((p y).toReal * (W y y).toReal) +
        Real.negMulLog ((p (!y)).toReal * (W (!y) y).toReal)) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul]; cases y <;> simp [add_comm]
  have hterm (y : Bool) : Real.negMulLog ((p y).toReal * (W y y).toReal) +
      Real.negMulLog ((p (!y)).toReal * (W (!y) y).toReal) =
      Real.negMulLog (q y).toReal + (q y).toReal * Real.binEntropy (α y) := by
    have hqy : (q y).toReal = (p y).toReal * (W y y).toReal + (p (!y)).toReal * (W (!y) y).toReal :=
      by rw [toReal_channelOutputPMF_apply]; cases y <;> simp [add_comm]
    have h1 : 0 ≤ (p y).toReal * (W y y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have h2 : 0 ≤ (p (!y)).toReal * (W (!y) y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q y)) with hq0 | hq_pos
    · have ha0 : (p y).toReal * (W y y).toReal = 0 := by linarith
      have hb0 : (p (!y)).toReal * (W (!y) y).toReal = 0 := by linarith
      simp [← hq0, ha0, hb0]
    · have ha_eq : (p (!y)).toReal * (W (!y) y).toReal = (q y).toReal * α y :=
        (mul_div_cancel₀ _ hq_pos.ne').symm
      rw [show (p y).toReal * (W y y).toReal = (q y).toReal * (1 - α y) by linarith, ha_eq,
        Real.negMulLog_mul, Real.negMulLog_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
  rw [hjoint, pmfShannonEntropyReal_def]; simp_rw [hterm, Finset.sum_add_distrib]; ring

/-- **Shannon's binary symmetric source rate-distortion formula (in bits)**: for `0 ≤ D ≤ 1 / 2`,
`erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) D =
  ENNReal.ofReal (1 - Real.qaryEntropyBase 2 D)`. -/
theorem erateDistortion_uniformBool_hammingDistortion {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2) :
    erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) D =
      ENNReal.ofReal (1 - Real.qaryEntropyBase 2 D) := by
  have hD_le1 : D ≤ 1 := hD1.trans (by norm_num)
  refine le_antisymm ((erateDistortion_le_of_mem_rdFeasibleChannels (W := binarySymmetricChannel D
      hD0 hD_le1) (by rw [mem_rdFeasibleChannels_iff,
        expectedDistortion_binarySymmetricChannel_hamming])).trans_eq <| by
      rw [channelMutualInfo_uniformFintype_binarySymmetricChannel D hD0 hD_le1])
    (le_erateDistortion fun W hW ↦ ENNReal.ofReal_le_ofReal ?_)
  have hlog2 := log_two_pos_duality
  let u₂ : PMF Bool := PMF.uniformFintype Bool; let q := channelOutputPMF u₂ W
  let α : Bool → ℝ := fun y ↦ ((u₂ (!y)).toReal * (W (!y) y).toReal) / (q y).toReal
  have hqy (y : Bool) : (q y).toReal =
      (u₂ y).toReal * (W y y).toReal + (u₂ (!y)).toReal * (W (!y) y).toReal := by
    rw [toReal_channelOutputPMF_apply]; cases y <;> simp [add_comm]
  have hα_mem (y : Bool) : α y ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : 0 ≤ (u₂ (!y)).toReal * (W (!y) y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have h2 : 0 ≤ (u₂ y).toReal * (W y y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    exact ⟨div_nonneg h1 ENNReal.toReal_nonneg,
      div_le_one_of_le₀ (by linarith [hqy y]) ENNReal.toReal_nonneg⟩
  let δ : ℝ := ∑ y : Bool, (q y).toReal * α y
  have hδ_eq : δ = expectedDistortion u₂ W (hammingDistortion Bool) := by
    have hmul (y : Bool) : (q y).toReal * α y = (u₂ (!y)).toReal * (W (!y) y).toReal := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q y)) with hq0 | hq_pos
      · have h1 : 0 ≤ (u₂ (!y)).toReal * (W (!y) y).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have h2 : 0 ≤ (u₂ y).toReal * (W y y).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        simp [← hq0, show (u₂ (!y)).toReal * (W (!y) y).toReal = 0 by linarith [hqy y]]
      · exact mul_div_cancel₀ _ hq_pos.ne'
    dsimp only [δ]; simp_rw [hmul]
    rw [Fintype.sum_bool, expectedDistortion_uniformBool_hammingDistortion_eq]; simp [u₂]; ring
  have hδ_le_D : δ ≤ D := hδ_eq ▸ hW
  have hδ_nn : 0 ≤ δ :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hα_mem y).1
  have hconc : (∑ y : Bool, (q y).toReal * Real.binEntropy (α y)) ≤ Real.binEntropy δ := by
    have hsum_q := q.sum_toReal_eq_one; rw [Fintype.sum_bool] at hsum_q
    simpa [smul_eq_mul, δ, Fintype.sum_bool] using Real.strictConcave_binEntropy.concaveOn.2
      (hα_mem true) (hα_mem false) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum_q
  have hcond_xy : pmfShannonEntropyReal (channelJointPMF u₂ W) - pmfShannonEntropyReal q ≤
      Real.binEntropy D := (bool_cond_joint_sub_output_duality u₂ W).symm ▸
    hconc.trans (Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hδ_nn, hδ_le_D.trans (by linarith)⟩ ⟨hD0, by linarith⟩ hδ_le_D)
  have hu₂_ent : pmfShannonEntropyReal u₂ = Real.log 2 := by
    simpa [Fintype.card_bool] using (pmfShannonEntropyReal_eq_log_card_iff u₂).mpr rfl
  have hmi_eq : Real.log 2 * channelMutualInfo u₂ W =
      pmfShannonEntropyReal u₂ + pmfShannonEntropyReal q -
        pmfShannonEntropyReal (channelJointPMF u₂ W) := by
    rw [channelMutualInfo_def, mul_div_cancel₀ _ hlog2.ne', pmfShannonEntropyReal_channelJointPMF]
    ring
  have hmi : (Real.log 2 - Real.binEntropy D) / Real.log 2 ≤ channelMutualInfo u₂ W := by
    rw [div_le_iff₀ hlog2, mul_comm _ (Real.log 2), hmi_eq, hu₂_ent]; linarith
  have hqary : 1 - Real.qaryEntropyBase 2 D = (Real.log 2 - Real.binEntropy D) / Real.log 2 := by
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two, sub_div, div_self hlog2.ne']
  linarith

/-- **Shannon's binary symmetric source rate-distortion formula (in nats)**: for `0 ≤ D ≤ 1 / 2`,
`rateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) D =
  Real.log 2 * (1 - Real.qaryEntropyBase 2 D)`. -/
theorem rateDistortion_uniformBool_hammingDistortion {D : ℝ} (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2) :
    rateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) D =
      Real.log 2 * (1 - Real.qaryEntropyBase 2 D) := by
  have hfeas : (rdFeasibleChannels (PMF.uniformFintype Bool) (hammingDistortion Bool) D).Nonempty :=
    ⟨binarySymmetricChannel D hD0 (hD1.trans (by norm_num)), by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_binarySymmetricChannel_hamming]⟩
  have h1 := toReal_erateDistortion_eq_rateDistortion_div_log_two hfeas
  rw [erateDistortion_uniformBool_hammingDistortion hD0 hD1] at h1
  have hnn : 0 ≤ 1 - Real.qaryEntropyBase 2 D := by
    have hle1 : Real.qaryEntropyBase 2 D ≤ 1 := by
      rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
      exact (div_le_one log_two_pos_duality).mpr
        (by simpa using Real.binEntropy_le_log_two (p := D))
    linarith
  rw [ENNReal.toReal_ofReal hnn] at h1
  exact ((div_eq_iff log_two_pos_duality.ne').mp h1.symm).trans (mul_comm _ _)

/-- At zero Hamming distortion `D = 0`, uniform `Bool` has extended rate-distortion `1` bit. -/
theorem erateDistortion_uniformBool_hammingDistortion_zero :
    erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) 0 = ENNReal.ofReal 1 := by
  simpa using erateDistortion_uniformBool_hammingDistortion (D := 0) le_rfl (by norm_num)

/-- At Hamming distortion `D = 1 / 2`, uniform `Bool` has extended rate-distortion `0`. -/
theorem erateDistortion_uniformBool_hammingDistortion_half :
    erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) (1 / 2) = 0 := by
  have h := erateDistortion_uniformBool_hammingDistortion (D := 1 / 2) (by norm_num) le_rfl
  rwa [Real.qaryEntropyBase_two_half, sub_self, ENNReal.ofReal_zero] at h

/-- Strict interior rate-distortion separation on `Bool`: at `D = 1 / 4`,
`0 < erateDistortion u₂ d_Ham (1 / 4) < ENNReal.ofReal 1 = erateDistortion u₂ d_Ham 0`. -/
theorem exists_bool_erateDistortion_strict_separation :
    0 < erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) (1 / 4) ∧
      erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) (1 / 4) <
        erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool) 0 := by
  rw [erateDistortion_uniformBool_hammingDistortion (D := 1 / 4) (by norm_num) (by norm_num),
    erateDistortion_uniformBool_hammingDistortion_zero]
  have hlt1 : Real.qaryEntropyBase 2 (1 / 4) < 1 :=
    Real.qaryEntropyBase_lt_one (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < Real.qaryEntropyBase 2 (1 / 4) :=
    Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
  exact ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt1),
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)⟩

/-- Blahut–Arimoto convergence witness on the uniform `Bool` source with Hamming distortion. -/
theorem tendsto_rdLagrangian_blahutArimotoIter_uniformBool_hammingDistortion (β : ℝ) :
    Filter.Tendsto
      (fun N ↦ rdLagrangian (PMF.uniformFintype Bool) (hammingDistortion Bool) β
        (blahutArimotoIter (PMF.uniformFintype Bool) (hammingDistortion Bool) β
          (fun _ ↦ PMF.uniformFintype Bool) N))
      Filter.atTop
      (nhds (rdDualInf (PMF.uniformFintype Bool) (hammingDistortion Bool) β)) :=
  tendsto_rdLagrangian_blahutArimotoIter (PMF.uniformFintype Bool) (hammingDistortion Bool) β

end BoolBenchmark

end InformationTheory

end
