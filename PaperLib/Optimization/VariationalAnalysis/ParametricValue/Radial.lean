module

public import PaperLib.Optimization.VariationalAnalysis.ParametricValue.Continuity

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hahn–Khalil Radial Comparison Functions

Specialization of the parametric value functions `PaperLib.VariationalAnalysis.infFg` and
`PaperLib.VariationalAnalysis.supFg` to $g(x) = \|x\|$, yielding the classical Hahn–Khalil radial
comparison envelopes
$$\underline{\alpha}^f(s) = \inf_{s \le \|y\|} f(y) \qquad \text{and} \qquad
  \overline{\alpha}^f(s) = \sup_{\|y\| \le s} f(y)$$
for $s \ge 0$:

1. **Definitions and order properties (`alphaInf`, `alphaSup`)**: sandwich inequality
   $\underline{\alpha}^f(\|x\|) \le f(x) \le \overline{\alpha}^f(\|x\|)$ and global monotonicity.
2. **Positive definiteness (`isPosDefNonneg_alphaSup`, `isPosDefNonneg_alphaInf`)**: on nontrivial
   normed spaces, positive definiteness of $f$ implies `IsPosDefNonneg (alphaSup f)`, while on
   proper normed spaces, lower semicontinuity, positive definiteness, and level-boundedness of $f$
   imply `IsPosDefNonneg (alphaInf f)`.
3. **Radial density, continuity, and coercivity on $[0, \infty)$**: radial scaling establishes
   norm sublevel density (`sublevel_norm_subset_closure_Iio`) and superlevel density on nontrivial
   spaces (`superlevel_norm_subset_closure_Ioi`), yielding finite-valuedness, attainment,
   continuity on $[0, \infty)$ (both in `EReal` and as `.toReal` maps), and asymptotic coercivity
   at $+\infty$ when $f$ is continuous and level-bounded on a nontrivial proper real normed space.
4. **Witnesses on `EuclideanSpace ℝ (Fin 1)`**: positive verification on $x \mapsto \|x\|^2$ and
   sharpness counterexample $x \mapsto \|x\|^2 / (1 + \|x\|^4)$ showing necessity of
   level-boundedness for `isPosDefNonneg_alphaInf`.

## Main declarations

- `PaperLib.VariationalAnalysis.alphaInf`, `PaperLib.VariationalAnalysis.alphaSup`,
  `PaperLib.VariationalAnalysis.alphaInf_eq_infFg`,
  `PaperLib.VariationalAnalysis.alphaSup_eq_supFg`,
  `PaperLib.VariationalAnalysis.alphaInf_apply`, `PaperLib.VariationalAnalysis.alphaSup_apply`,
  `PaperLib.VariationalAnalysis.alphaInf_le_apply_le_alphaSup`,
  `PaperLib.VariationalAnalysis.monotone_alphaInf`,
  `PaperLib.VariationalAnalysis.monotone_alphaSup`.
- `PaperLib.VariationalAnalysis.isPosDefNonneg_alphaSup`,
  `PaperLib.VariationalAnalysis.isPosDefNonneg_alphaInf`.
- `PaperLib.VariationalAnalysis.sublevel_norm_subset_closure_Iio`,
  `PaperLib.VariationalAnalysis.superlevel_norm_subset_closure_Ioi`.
- `PaperLib.VariationalAnalysis.alphaSup_ne_bot_and_ne_top`,
  `PaperLib.VariationalAnalysis.continuousOn_alphaSup_Ici`,
  `PaperLib.VariationalAnalysis.tendsto_alphaSup_atTop`,
  `PaperLib.VariationalAnalysis.alphaInf_ne_bot_and_ne_top`,
  `PaperLib.VariationalAnalysis.lowerSemicontinuous_alphaInf`,
  `PaperLib.VariationalAnalysis.continuousOn_alphaInf_Ici`,
  `PaperLib.VariationalAnalysis.tendsto_alphaInf_atTop`,
  `PaperLib.VariationalAnalysis.continuousOn_toReal_alphaSup_Ici`,
  `PaperLib.VariationalAnalysis.continuousOn_toReal_alphaInf_Ici`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_toReal_alphaSup_Ici`,
  `PaperLib.VariationalAnalysis.isLevelBoundedOn_toReal_alphaInf_Ici`.

## References

- C. M. Kellett, *A compendium of comparison function results*, Mathematics of Control, Signals,
  and Systems **26** (2014), no. 3, 339–374, doi:10.1007/s00498-014-0128-8.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics **140**, American Mathematical Society, 2012, doi:10.1090/gsm/140.
- S. Sastry, *Nonlinear Systems: Analysis, Stability, and Control*, Interdisciplinary Applied
  Mathematics **10**, Springer, 1999, doi:10.1007/978-1-4757-3108-8.
* Assalé Adjé, *A Parametric Optimization Point-Of-View of Comparison Functions*,
  arXiv:2408.14440 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology

namespace PaperLib.VariationalAnalysis

section RadialDefinitions

variable {E : Type*} [Norm E]

/-- Lower Hahn–Khalil radial comparison function $\underline{\alpha}^f(s) = \inf_{s \le \|y\|} f(y)$
in `EReal`. -/
@[expose] noncomputable def alphaInf (f : E → ℝ) (s : ℝ) : EReal :=
  infFg f norm s

/-- Upper Hahn–Khalil radial comparison function $\overline{\alpha}^f(s) = \sup_{\|y\| \le s} f(y)$
in `EReal`. -/
@[expose] noncomputable def alphaSup (f : E → ℝ) (s : ℝ) : EReal :=
  supFg f norm s

lemma alphaInf_eq_infFg (f : E → ℝ) (s : ℝ) : alphaInf f s = infFg f norm s := rfl

lemma alphaSup_eq_supFg (f : E → ℝ) (s : ℝ) : alphaSup f s = supFg f norm s := rfl

lemma alphaInf_def (f : E → ℝ) :
    alphaInf f = fun s ↦ sInf ((fun x ↦ (f x : EReal)) '' {x : E | s ≤ ‖x‖}) := by
  ext s; exact infFg_apply f norm s

@[grind =]
lemma alphaInf_apply (f : E → ℝ) (s : ℝ) :
    alphaInf f s = sInf ((fun x ↦ (f x : EReal)) '' {x : E | s ≤ ‖x‖}) :=
  infFg_apply f norm s

lemma alphaSup_def (f : E → ℝ) :
    alphaSup f = fun s ↦ sSup ((fun x ↦ (f x : EReal)) '' {x : E | ‖x‖ ≤ s}) := by
  ext s; exact supFg_apply f norm s

@[grind =]
lemma alphaSup_apply (f : E → ℝ) (s : ℝ) :
    alphaSup f s = sSup ((fun x ↦ (f x : EReal)) '' {x : E | ‖x‖ ≤ s}) :=
  supFg_apply f norm s

/-- Sandwich bound $\underline{\alpha}^f(\|x\|) \le f(x) \le \overline{\alpha}^f(\|x\|)$. -/
theorem alphaInf_le_apply_le_alphaSup (f : E → ℝ) (x : E) :
    alphaInf f ‖x‖ ≤ (f x : EReal) ∧ (f x : EReal) ≤ alphaSup f ‖x‖ :=
  ⟨infFg_le (f := f) (g := norm) le_rfl, le_supFg (f := f) (g := norm) le_rfl⟩

/-- Monotonicity of $\underline{\alpha}^f$. -/
theorem monotone_alphaInf (f : E → ℝ) : Monotone (alphaInf f) :=
  monotone_infFg f norm

/-- Monotonicity of $\overline{\alpha}^f$. -/
theorem monotone_alphaSup (f : E → ℝ) : Monotone (alphaSup f) :=
  monotone_supFg f norm

end RadialDefinitions

section RadialPositiveDefinite

/-- On a nontrivial real normed space, if $f$ is positive definite then $\overline{\alpha}^f$
satisfies `IsPosDefNonneg`. -/
theorem isPosDefNonneg_alphaSup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {f : E → ℝ} (hf : IsPosDef f) : IsPosDefNonneg (alphaSup f) := by
  change IsPosDefNonneg (supFg f norm)
  rw [isPosDefNonneg_supFg_iff_of_isPosDef hf norm]
  refine ⟨fun s hs heq ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let x : E := (s / ‖v‖) • v
    have hxnorm : ‖x‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.le hvpos.le)]
      exact div_mul_cancel₀ s hvpos.ne'
    have hx_mem : x ∈ {y : E | ‖y‖ ≤ s} := by simp [hxnorm]
    rw [heq, mem_singleton_iff] at hx_mem
    rw [hx_mem, norm_zero] at hxnorm
    exact hs.ne hxnorm
  · ext x; simp

/-- On a proper normed space, if $f$ is lower semicontinuous, positive definite, and level-bounded,
then $\underline{\alpha}^f$ satisfies `IsPosDefNonneg`. -/
theorem isPosDefNonneg_alphaInf {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : E → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_pd : IsPosDef f) (hf_lb : IsLevelBounded f) :
    IsPosDefNonneg (alphaInf f) :=
  isPosDefNonneg_infFg_of_isLevelBounded hf_lsc hf_pd hf_lb
    continuous_norm.upperSemicontinuous isPosDef_norm

end RadialPositiveDefinite

section RadialDensityAndContinuity

/-- Radial sublevel density of the norm: for every $s > 0$ in a real normed space,
$\{x \mid \|x\| \le s\} \subseteq \overline{\{x \mid \|x\| < s\}}$. -/
theorem sublevel_norm_subset_closure_Iio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) :
    {x : E | ‖x‖ ≤ s} ⊆ closure {x : E | ‖x‖ < s} := by
  intro x hx
  rcases eq_or_lt_of_le (show ‖x‖ ≤ s from hx) with heq | hlt
  · have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [sub_zero, one_smul] using h1.smul_const x
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hnonneg : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hlt1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 :=
      sub_lt_self 1 (div_pos one_pos (by positivity))
    change ‖(1 - 1 / ((n : ℝ) + 2)) • x‖ < s
    rw [norm_smul, Real.norm_of_nonneg hnonneg, heq]
    exact mul_lt_of_lt_one_left hs hlt1
  · exact subset_closure hlt

/-- Radial superlevel density of the norm: on a nontrivial real normed space, for every $s \in
\mathbb{R}$, $\{x \mid s \le \|x\|\} \subseteq \overline{\{x \mid s < \|x\|\}}$. -/
theorem superlevel_norm_subset_closure_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (s : ℝ) :
    {x : E | s ≤ ‖x‖} ⊆ closure {x : E | s < ‖x‖} := by
  intro x hx
  rcases eq_or_lt_of_le (show s ≤ ‖x‖ from hx) with heq | hlt
  · by_cases hx0 : x = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hs0 : s = 0 := by rw [heq, hx0, norm_zero]
      have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 (0 : E)) := by
        simpa only [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
      rw [hx0]
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      change s < ‖(1 / ((n : ℝ) + 1)) • v‖
      rw [hs0, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_pos (div_pos one_pos (by positivity)) hv_pos
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlim : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa only [add_zero, one_smul] using h1.smul_const x
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      change s < ‖(1 + 1 / ((n : ℝ) + 1)) • x‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity), heq]
      exact lt_mul_of_one_lt_left hx_pos (lt_add_of_pos_right 1 (div_pos one_pos (by positivity)))
  · exact subset_closure hlt

/-- For every $s \ge 0$, if $f$ is upper semicontinuous on a proper normed space, then
$\overline{\alpha}^f(s)$ is finite and attained on $\{x \mid \|x\| \le s\}$. -/
theorem alphaSup_ne_bot_and_ne_top {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf_usc : UpperSemicontinuous f) {s : ℝ} (hs : 0 ≤ s) :
    alphaSup f s ≠ ⊥ ∧ alphaSup f s ≠ ⊤ ∧
      ∃ x₀ : E, ‖x₀‖ ≤ s ∧ (f x₀ : EReal) = alphaSup f s := by
  have hinf : (⨅ x : E, (‖x‖ : EReal)) ≤ s :=
    (iInf_le (fun x : E ↦ (‖x‖ : EReal)) 0).trans (by simp [hs])
  exact exists_isMax_supFg_of_iInf_le continuous_norm.lowerSemicontinuous
    isLevelBounded_norm hf_usc hinf

/-- For a continuous function $f$ on a proper real normed space, $\overline{\alpha}^f$ is
continuous on $[0, \infty)$. -/
theorem continuousOn_alphaSup_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} (hf_cont : Continuous f) :
    ContinuousOn (alphaSup f) (Set.Ici 0) := by
  have hinf : (⨅ x : E, (‖x‖ : EReal)) = 0 := le_antisymm
    ((iInf_le (fun x : E ↦ (‖x‖ : EReal)) 0).trans_eq (by simp))
    (le_iInf fun x ↦ EReal.coe_nonneg.mpr (norm_nonneg x))
  have hcont := continuousOn_supFg hf_cont continuous_norm.lowerSemicontinuous
    isLevelBounded_norm fun s hs ↦ sublevel_norm_subset_closure_Iio
      (by rw [hinf, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hs; exact hs)
  have hsub : Set.Ici (0 : ℝ) ⊆ {s : ℝ | (⨅ x : E, (‖x‖ : EReal)) ≤ s} := fun s hs ↦ by
    change (⨅ x : E, (‖x‖ : EReal)) ≤ s; rw [hinf]; exact EReal.coe_nonneg.mpr hs
  exact hcont.mono hsub

/-- On a nontrivial real normed space, if $f$ is level-bounded then
$\lim_{s \to +\infty} \overline{\alpha}^f(s) = +\infty$. -/
theorem tendsto_alphaSup_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {f : E → ℝ} (hf_lb : IsLevelBounded f) :
    Tendsto (alphaSup f) atTop (𝓝 (⊤ : EReal)) :=
  tendsto_supFg_atTop hf_lb not_isBounded_univ_of_nontrivial norm

/-- For every $s \ge 0$ on a nontrivial proper real normed space, if $f$ is lower semicontinuous and
level-bounded, then $\underline{\alpha}^f(s)$ is finite and attained on $\{x \mid s \le \|x\|\}$. -/
theorem alphaInf_ne_bot_and_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_lb : IsLevelBounded f) {s : ℝ} (hs : 0 ≤ s) :
    alphaInf f s ≠ ⊥ ∧ alphaInf f s ≠ ⊤ ∧
      ∃ x₀ : E, s ≤ ‖x₀‖ ∧ (f x₀ : EReal) = alphaInf f s := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y : E := (s / ‖v‖) • v
  have hynorm : s ≤ ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs hvpos.le), div_mul_cancel₀ _ hvpos.ne']
  have hK : IsCompact ({x : E | s ≤ ‖x‖} ∩ {x : E | f x ≤ f y}) :=
    (hf_lb.isCompact_sublevel hf_lsc (f y)).inter_left
      (continuous_norm.upperSemicontinuous.isClosed_preimage s)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨y, by simp [hynorm]⟩ hK
  have heq : (f x₀ : EReal) = alphaInf f s := by
    refine le_antisymm (le_infFg_iff.mpr fun z hz ↦ ?_) (infFg_le (f := f) (g := norm) hx₀_mem.1)
    by_cases hfz : f z ≤ f y
    · exact EReal.coe_le_coe_iff.mpr (hx₀_min ⟨hz, hfz⟩)
    · exact EReal.coe_le_coe_iff.mpr ((hx₀_min ⟨hynorm, by simp⟩).trans (not_le.mp hfz).le)
  refine ⟨?_, ?_, x₀, hx₀_mem.1, heq⟩ <;> rw [← heq]
  · exact EReal.coe_ne_bot _
  · exact EReal.coe_ne_top _

/-- On a nontrivial proper real normed space, if $f$ is lower semicontinuous and level-bounded then
$\underline{\alpha}^f$ is globally lower semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_alphaInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_lb : IsLevelBounded f) :
    LowerSemicontinuous (alphaInf f) := by
  have hsup : (⨆ x : E, (‖x‖ : EReal)) = ⊤ := isLevelBounded_norm.iSup_eq_top_of_nontrivial
  have hmax : (⨆ x : E, (‖x‖ : EReal)) < ⊤ →
      ∃ x : E, (‖x‖ : EReal) = ⨆ y : E, (‖y‖ : EReal) :=
    fun h ↦ absurd (hsup ▸ h) (lt_irrefl _)
  obtain ⟨C, hC_comp, hC_eq⟩ := exists_compact_inter_infFg_of_isLevelBounded hmax hf_lb hf_lsc
  exact lowerSemicontinuous_infFg_of_compact_inter continuous_norm.upperSemicontinuous hmax
    hC_comp (fun s t _ hst ht ↦ hC_eq s t hst ht) hf_lsc

/-- On a nontrivial proper real normed space, if $f$ is continuous and level-bounded, then
$\underline{\alpha}^f$ is continuous on $[0, \infty)$ (in fact globally on $\mathbb{R}$). -/
theorem continuousOn_alphaInf_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_lb : IsLevelBounded f) :
    ContinuousOn (alphaInf f) (Set.Ici 0) := by
  have hlsc : LowerSemicontinuousOn (alphaInf f) (Set.Ici 0) :=
    (lowerSemicontinuous_alphaInf hf_cont.lowerSemicontinuous hf_lb).lowerSemicontinuousOn _
  have husc : UpperSemicontinuousOn (alphaInf f) (Set.Ici 0) := by
    have hsup : (⨆ x : E, (‖x‖ : EReal)) = ⊤ := isLevelBounded_norm.iSup_eq_top_of_nontrivial
    have hu := upperSemicontinuousOn_infFg (g := norm) hf_cont.upperSemicontinuous
      fun s _ ↦ superlevel_norm_subset_closure_Ioi s
    exact hu.mono fun s _ ↦ by change (s : EReal) ≤ ⨆ x : E, (‖x‖ : EReal); rw [hsup]; exact le_top
  exact continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨hlsc, husc⟩

/-- If $f$ is level-bounded on a seminormed space, then
$\lim_{s \to +\infty} \underline{\alpha}^f(s) = +\infty$. -/
theorem tendsto_alphaInf_atTop {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf_lb : IsLevelBounded f) :
    Tendsto (alphaInf f) atTop (𝓝 (⊤ : EReal)) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨M, hM⟩ := EReal.mem_nhds_top_iff.mp hU
  obtain ⟨r, _, hr⟩ := isLevelBounded_iff_forall_exists_pos.mp hf_lb (M + 1)
  filter_upwards [eventually_gt_atTop r] with s hs
  refine hM ((EReal.coe_lt_coe_iff.mpr (lt_add_one M)).trans_le ?_)
  exact le_infFg_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hr x (hs.trans_le hx)).le

/-- Real-valued continuity of `s ↦ (alphaSup f s).toReal` on `[0, ∞)` when `f` is continuous on
a proper real normed space. -/
theorem continuousOn_toReal_alphaSup_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} (hf_cont : Continuous f) :
    ContinuousOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) := fun s hs ↦
  (EReal.tendsto_toReal (alphaSup_ne_bot_and_ne_top hf_cont.upperSemicontinuous hs).2.1
    (alphaSup_ne_bot_and_ne_top hf_cont.upperSemicontinuous hs).1).comp
    (continuousOn_alphaSup_Ici hf_cont s hs)

/-- Real-valued continuity of `s ↦ (alphaInf f s).toReal` on `[0, ∞)` when `f` is continuous and
level-bounded on a nontrivial proper real normed space. -/
theorem continuousOn_toReal_alphaInf_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_lb : IsLevelBounded f) :
    ContinuousOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) := fun s hs ↦
  (EReal.tendsto_toReal (alphaInf_ne_bot_and_ne_top hf_cont.lowerSemicontinuous hf_lb hs).2.1
    (alphaInf_ne_bot_and_ne_top hf_cont.lowerSemicontinuous hf_lb hs).1).comp
    (continuousOn_alphaInf_Ici hf_cont hf_lb s hs)

/-- Real-valued coercivity $\lim_{s \to +\infty} (\overline{\alpha}^f(s)).\mathrm{toReal} =
+\infty$ when $f$ is upper semicontinuous and level-bounded on a nontrivial proper real normed
space. -/
theorem tendsto_toReal_alphaSup_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_lb : IsLevelBounded f) :
    Tendsto (fun s ↦ (alphaSup f s).toReal) atTop atTop := by
  refine EReal.tendsto_toReal_atTop.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_alphaSup_atTop hf_lb) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (alphaSup_ne_bot_and_ne_top hf_usc hs).2.1

/-- Real-valued coercivity $\lim_{s \to +\infty} (\underline{\alpha}^f(s)).\mathrm{toReal} =
+\infty$ when $f$ is lower semicontinuous and level-bounded on a nontrivial proper real normed
space. -/
theorem tendsto_toReal_alphaInf_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_lb : IsLevelBounded f) :
    Tendsto (fun s ↦ (alphaInf f s).toReal) atTop atTop := by
  refine EReal.tendsto_toReal_atTop.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_alphaInf_atTop hf_lb) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (alphaInf_ne_bot_and_ne_top hf_lsc hf_lb hs).2.1

/-- Real-valued level-boundedness of `s ↦ (alphaSup f s).toReal` on `[0, ∞)` when `f` is upper
semicontinuous and level-bounded on a nontrivial proper real normed space. -/
theorem isLevelBoundedOn_toReal_alphaSup_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_lb : IsLevelBounded f) :
    IsLevelBoundedOn (fun s ↦ (alphaSup f s).toReal) (Set.Ici 0) :=
  isLevelBoundedOn_Ici_of_tendsto_atTop (tendsto_toReal_alphaSup_atTop hf_usc hf_lb) 0

/-- Real-valued level-boundedness of `s ↦ (alphaInf f s).toReal` on `[0, ∞)` when `f` is lower
semicontinuous and level-bounded on a nontrivial proper real normed space. -/
theorem isLevelBoundedOn_toReal_alphaInf_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_lb : IsLevelBounded f) :
    IsLevelBoundedOn (fun s ↦ (alphaInf f s).toReal) (Set.Ici 0) :=
  isLevelBoundedOn_Ici_of_tendsto_atTop (tendsto_toReal_alphaInf_atTop hf_lsc hf_lb) 0

end RadialDensityAndContinuity

section Witnesses

private theorem alphaInf_and_alphaSup_norm_sq_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    IsPosDefNonneg (alphaInf f) ∧ IsPosDefNonneg (alphaSup f) ∧
      ContinuousOn (alphaInf f) (Set.Ici 0) ∧ ContinuousOn (alphaSup f) (Set.Ici 0) ∧
      Tendsto (alphaInf f) atTop (𝓝 (⊤ : EReal)) ∧
      Tendsto (alphaSup f) atTop (𝓝 (⊤ : EReal)) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_cont : Continuous f := continuous_norm.pow 2
  have hf_pd : IsPosDef f := ⟨fun _ ↦ sq_nonneg _, fun _ ↦ by simp [f]⟩
  exact ⟨isPosDefNonneg_alphaInf hf_cont.lowerSemicontinuous hf_pd isLevelBounded_norm_sq,
    isPosDefNonneg_alphaSup hf_pd,
    continuousOn_alphaInf_Ici hf_cont isLevelBounded_norm_sq,
    continuousOn_alphaSup_Ici hf_cont,
    tendsto_alphaInf_atTop isLevelBounded_norm_sq,
    tendsto_alphaSup_atTop isLevelBounded_norm_sq⟩

private theorem not_isPosDefNonneg_alphaInf_rational_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)
    Continuous f ∧ IsPosDef f ∧ ¬ IsPosDefNonneg (alphaInf f) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 4)
  refine ⟨(continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 4))
      fun x ↦ by positivity,
    ⟨fun x ↦ by positivity, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩⟩, fun hpd ↦ ?_⟩
  · have hnum : ‖x‖ ^ 2 = 0 := (div_eq_zero_iff.mp hx).resolve_right (by positivity)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnum)
  · have hpd_inf : IsPosDefNonneg (infFg f norm) := hpd
    obtain ⟨b, hb, hsub⟩ := (isPosDefNonneg_infFg_iff f norm).mp hpd_inf |>.1 1 one_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / b) 1)
    let x : EuclideanSpace ℝ (Fin 1) := (N : ℝ) • EuclideanSpace.single 0 1
    have hnorm : ‖x‖ = N := by
      rw [show x = (N : ℝ) • PiLp.single 2 (0 : Fin 1) (1 : ℝ) from rfl,
        norm_smul, PiLp.norm_single, Real.norm_natCast, norm_one, mul_one]
    have hN1 : (1 : ℝ) ≤ ‖x‖ := by rw [hnorm]; exact le_trans (le_max_right _ _) hN.le
    have hbx : b ≤ f x := hsub hN1
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have hfx_lt : f x < b := by
      have h1 : f x < 1 / (N : ℝ) ^ 2 := by
        dsimp only [f]; rw [hnorm]
        exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      have h2 : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hNpos (by nlinarith [show (1 : ℝ) ≤ N from hnorm ▸ hN1])
      have hlt : 1 / b < (N : ℝ) := (le_max_left (1 / b) 1).trans_lt hN
      have hmul : 1 < b * (N : ℝ) := by
        have := (div_lt_iff₀ hb).mp hlt
        linarith
      have h3 : 1 / (N : ℝ) < b := (div_lt_iff₀ hNpos).mpr hmul
      linarith
    linarith

end Witnesses

end PaperLib.VariationalAnalysis
