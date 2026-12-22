module

public import PaperLib.Probability.Independence.HoffmannJorgensen
public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Ledoux–Talagrand Exponential Orlicz Inequalities for Independent Sums and Empirical Suprema

Unconditional, centering-free Ledoux–Talagrand $\psi_\alpha$ Orlicz quasi-norm inequalities
($0 < \alpha \le 1$) for maximal partial sums and full sums of mutually independent random vectors
in second-countable Borel-measurable real seminormed spaces, together with their monotone
finite-subfamily transfers to countable empirical suprema.

## Main declarations

- `ProbabilityTheory.eOrliczPsiNorm_le_mul_eOrliczPsiNorm_one`,
  `ProbabilityTheory.psiOrliczNorm_le_mul_psiOrliczNorm_one`: comparison of $\psi_\alpha$
  ($0 < \alpha \le 1$) with $\psi_1$ on probability spaces.
- `ProbabilityTheory.measureReal_maxPartialNorm_gt_mul_le_pow`: iterated $q$-step
  Hoffmann–Jørgensen tail inequality for mutually independent bounded-summand random vectors.
- `ProbabilityTheory.exists_psiOrliczNorm_maxPartialNorm_le`,
  `ProbabilityTheory.exists_psiOrliczNorm_norm_sum_le`: Ledoux–Talagrand $\psi_\alpha$ Orlicz
  inequalities for maximal partial-sum norms and full-sum norms of mutually independent random
  vectors without centering assumptions.
- `ProbabilityTheory.partialSup_eq_iSup_abs_sum`,
  `ProbabilityTheory.maxSingleSup_eq_iSup_iSup_abs`,
  `ProbabilityTheory.exists_psiOrliczNorm_maxPartialSup_le`,
  `ProbabilityTheory.exists_psiOrliczNorm_partialSup_le`,
  `ProbabilityTheory.exists_psiOrliczNorm_iSup_abs_sum_le`: Ledoux–Talagrand $\psi_\alpha$ Orlicz
  inequalities for countable-class empirical suprema.
- `ProbabilityTheory.exists_nontrivial_talagrandOrlicz_witness`: nontrivial Rademacher witness
  realizing both the vector-valued and empirical-supremum hypotheses with strictly positive
  $\psi_\alpha$ norm.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### Comparison of $\psi_\alpha$ with $\psi_1$ and monotone convergence -/

section OrliczComparison

variable {Ω : Type*} [MeasurableSpace Ω]
private lemma psiOrlicz_div_le_half_add_half_psiOrlicz_one {α u : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hu : 0 ≤ u) :
    psiOrlicz α (u / (2 / Real.log (3 / 2)) ^ (1 / α)) ≤ 1 / 2 + 1 / 2 * psiOrlicz 1 u := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (3 / 2) ≤ 1 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
  set d : ℝ := (2 / Real.log (3 / 2)) ^ (1 / α)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos (div_pos two_pos hlog) _
  have hd_pow : d ^ α = 2 / Real.log (3 / 2) := by
    rw [← Real.rpow_mul (div_pos two_pos hlog).le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  by_cases hu1 : u ≤ 1
  · have hdiv : (u / d) ^ α ≤ Real.log (3 / 2) := by
      rw [Real.div_rpow hu hd_pos.le, hd_pow, div_div_eq_mul_div]
      nlinarith [Real.rpow_le_one hu hu1 hα0.le]
    have hexp := (Real.exp_le_exp.mpr hdiv).trans_eq (Real.exp_log (by norm_num))
    rw [psiOrlicz_def]; linarith [psiOrlicz_nonneg 1 hu]
  · push Not at hu1
    have hdiv : (u / d) ^ α ≤ u / 2 := by
      rw [Real.div_rpow hu hd_pos.le, hd_pow, div_div_eq_mul_div]
      have hpow : u ^ α ≤ u := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1.le hα1
      linarith [mul_le_mul hpow (by linarith : Real.log (3 / 2) ≤ 1) hlog.le hu]
    have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    rw [psiOrlicz_def, psiOrlicz_def, Real.rpow_one]
    nlinarith [Real.exp_le_exp.mpr hdiv, Real.one_le_exp (show 0 ≤ u / 2 by linarith)]

/-- For $0 < \alpha \le 1$, the extended $\psi_\alpha$ Orlicz quasi-norm on a probability space is
controlled by the $\psi_1$ Luxemburg norm up to $(2 / \log(3/2))^{1/\alpha}$. -/
theorem eOrliczPsiNorm_le_mul_eOrliczPsiNorm_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    eOrliczPsiNorm α X μ ≤
      ENNReal.ofReal ((2 / Real.log (3 / 2)) ^ (1 / α)) * eOrliczPsiNorm 1 X μ := by
  set d : ℝ := (2 / Real.log (3 / 2)) ^ (1 / α)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos (div_pos two_pos (Real.log_pos (by norm_num))) _
  set dNN : ℝ≥0 := ⟨d, hd_pos.le⟩
  have hdNN_pos : 0 < dNN := NNReal.coe_pos.mp hd_pos
  rw [show ENNReal.ofReal d = (dNN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := dNN),
    ← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hdNN_pos.ne') ENNReal.coe_ne_top,
    eOrliczPsiNorm_def 1 X μ]
  refine le_iInf₂ fun (c : ℝ≥0) (hc : 0 < c) ↦ le_iInf fun hint ↦ ?_
  rw [ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hdNN_pos.ne') ENNReal.coe_ne_top,
    ← ENNReal.coe_mul, eOrliczPsiNorm_def]
  have hpt (ω : Ω) : ENNReal.ofReal (psiOrlicz α (|X ω| / ((dNN * c : ℝ≥0) : ℝ))) ≤
      ENNReal.ofReal (1 / 2 : ℝ) +
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (psiOrlicz 1 (|X ω| / (c : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (mul_nonneg
      (by norm_num) (psiOrlicz_nonneg 1 (div_nonneg (abs_nonneg _) c.coe_nonneg)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show |X ω| / ((dNN * c : ℝ≥0) : ℝ) = (|X ω| / (c : ℝ)) / d by
      change |X ω| / (d * (c : ℝ)) = _; rw [mul_comm d, div_div]]
    exact psiOrlicz_div_le_half_add_half_psiOrlicz_one hα0 hα1 (by positivity)
  refine iInf₂_le_of_le (dNN * c) (mul_pos hdNN_pos hc) (iInf_le _ ((lintegral_mono hpt).trans ?_))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint zero_le)).trans_eq (by
    rw [mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- For $0 < \alpha \le 1$, any variable in $L^{\psi_1}(\mu)$ on a probability space belongs to
$L^{\psi_\alpha}(\mu)$ with
$\|X\|_{\psi_\alpha} \le (2 / \log(3/2))^{1/\alpha} \|X\|_{\psi_1}$. -/
theorem psiOrliczNorm_le_mul_psiOrliczNorm_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hmem : MemOrliczPsi 1 X μ) :
    MemOrliczPsi α X μ ∧
      psiOrliczNorm α X μ ≤ (2 / Real.log (3 / 2)) ^ (1 / α) * psiOrliczNorm 1 X μ := by
  have hle := eOrliczPsiNorm_le_mul_eOrliczPsiNorm_one hα0 hα1 X μ
  have htop : ENNReal.ofReal ((2 / Real.log (3 / 2)) ^ (1 / α)) * eOrliczPsiNorm 1 X μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem
  refine ⟨ne_top_of_le_ne_top htop hle, ?_⟩
  have hto := ENNReal.toReal_mono htop hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg
    (div_nonneg zero_le_two (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).le) _)] at hto

private lemma eOrliczPsiNorm_le_of_monotone_tendsto {α B : ℝ} (hα0 : 0 < α) (hB : 0 ≤ B)
    {g : ℕ → Ω → ℝ} {g_lim : Ω → ℝ} {μ : Measure Ω}
    (hg : ∀ m, AEStronglyMeasurable (g m) μ) (hglim : AEStronglyMeasurable g_lim μ)
    (hae : ∀ᵐ ω ∂μ, (∀ m, 0 ≤ g m ω) ∧ Monotone (fun m ↦ g m ω) ∧
      Tendsto (fun m ↦ g m ω) atTop (𝓝 (g_lim ω)))
    (hbound : ∀ m, eOrliczPsiNorm α (g m) μ ≤ ENNReal.ofReal B) :
    eOrliczPsiNorm α g_lim μ ≤ ENNReal.ofReal B := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set c : ℝ≥0 := ⟨B + (ε : ℝ), add_nonneg hB ε.coe_nonneg⟩
  have hc_pos : 0 < c := NNReal.coe_pos.mp (add_pos_of_nonneg_of_pos hB hε)
  let F (m : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (psiOrlicz α (|g m ω| / (c : ℝ)))
  have hF_meas (m : ℕ) : AEMeasurable (F m) μ :=
    (((hg m).norm.aemeasurable.div_const (c : ℝ)).pow_const α).exp.sub_const 1 |>.ennreal_ofReal
  have hF_mono : ∀ᵐ ω ∂μ, Monotone (fun m ↦ F m ω) := hae.mono fun ω ⟨hnn, hmono, _⟩ m₁ m₂ h₁₂ ↦
    ENNReal.ofReal_le_ofReal (psiOrlicz_mono hα0 (by positivity) (by
      rw [abs_of_nonneg (hnn m₁), abs_of_nonneg (hnn m₂)]
      exact div_le_div_of_nonneg_right (hmono h₁₂) c.coe_nonneg))
  have hF_eq : (fun ω ↦ ENNReal.ofReal (psiOrlicz α (|g_lim ω| / (c : ℝ)))) =ᵐ[μ]
      fun ω ↦ ⨆ m, F m ω := by
    filter_upwards [hae, hF_mono] with ω ⟨hnn, _, hlim⟩ hFm
    have hdiv : Tendsto (fun m ↦ |g m ω| / (c : ℝ)) atTop (𝓝 (|g_lim ω| / (c : ℝ))) := by
      simp_rw [fun m ↦ abs_of_nonneg (hnn m), abs_of_nonneg (ge_of_tendsto' hlim hnn)]
      exact hlim.div_const (c : ℝ)
    exact tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp <|
      ((continuousOn_psiOrlicz hα0).continuousWithinAt
        (div_nonneg (abs_nonneg _) c.coe_nonneg)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv
          (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) c.coe_nonneg)))
      (tendsto_atTop_iSup hFm)
  refine ((eOrliczPsiNorm_le_coe_iff hα0 hglim hc_pos).mpr ?_).trans_eq ?_
  · rw [lintegral_congr_ae hF_eq, lintegral_iSup' hF_meas hF_mono]
    exact iSup_le fun m ↦ (eOrliczPsiNorm_le_coe_iff hα0 (hg m) hc_pos).mp ((hbound m).trans (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ε.coe_nonneg)))
  · rw [← ENNReal.ofReal_coe_nnreal, show (c : ℝ) = B + (ε : ℝ) from rfl,
      ENNReal.ofReal_add hB ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end OrliczComparison

/-! ### Iterated $q$-step Hoffmann–Jørgensen inequality for bounded summands -/
section IteratedHoffmannJorgensen
private lemma sum_fin_split_block {n : ℕ} {E : Type*} [AddCommGroup E] (g : Fin n → E)
    {k m : ℕ} (hkm : k ≤ m) :
    (∑ i : Fin n with i.val < m, g i) =
      (∑ i : Fin n with i.val < k, g i) + (∑ i : Fin n with k ≤ i.val ∧ i.val < m, g i) := by
  have hsub : Finset.univ.filter (fun i : Fin n ↦ i.val < k) ⊆
      Finset.univ.filter (fun i : Fin n ↦ i.val < m) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  rw [← Finset.sum_sdiff hsub, add_comm]; congr 2; ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma sum_fin_prefix_succ {n : ℕ} {E : Type*} [AddCommGroup E] (g : Fin n → E) (i : Fin n) :
    (∑ j : Fin n with j.val < i.val + 1, g j) = (∑ j : Fin n with j.val < i.val, g j) + g i := by
  rw [sum_fin_split_block g (Nat.le_succ i.val),
    show Finset.univ.filter (fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < i.val + 1) = {i} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩, Finset.sum_singleton]

private lemma sum_fin_shift_block {n j j' m' : ℕ} {E : Type*} [AddCommGroup E] (g : Fin n → E) :
    (∑ i : Fin (n - j) with j' ≤ i.val ∧ i.val < m', g ⟨j + i.val, by omega⟩) =
      ∑ i : Fin n with j + j' ≤ i.val ∧ i.val < j + m', g i :=
  Finset.sum_nbij (fun i : Fin (n - j) ↦ (⟨j + i.val, by omega⟩ : Fin n))
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - j, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩) (fun _ _ ↦ rfl)

private lemma continuous_filtered_blockSum {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (p : Fin n → Prop) [DecidablePred p] (q : Fin n → Prop) [DecidablePred q] :
    Continuous fun y : Finset.univ.filter p → E ↦
      ∑ i : Finset.univ.filter p, if q i.val then y i else 0 :=
  continuous_finsetSum _ fun i _ ↦ by
    by_cases h : q i.val <;> [simpa [h] using continuous_apply i; simpa [h] using continuous_const]

private lemma sum_filter_ite_lt {n : ℕ} {E : Type*} [AddCommGroup E] (p : Fin n → Prop)
    [DecidablePred p] (m : ℕ) (g : Fin n → E) :
    (∑ i : Finset.univ.filter p, if i.val.val < m then g i.val else 0) =
      ∑ i : Fin n with p i ∧ i.val < m, g i := by
  rw [Finset.sum_coe_sort (Finset.univ.filter p) (fun i ↦ if i.val < m then g i else 0),
    ← Finset.sum_filter]
  exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

private lemma exists_measurable_ae_eq_bounded {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    {a : ℝ} (ha : 0 ≤ a) (hbdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ a) :
    ∃ X' : Fin n → Ω → E, (∀ i, Measurable (X' i)) ∧ (∀ i, ∀ ω, ‖X' i ω‖ ≤ a) ∧
      (∀ᵐ ω ∂μ, ∀ i, X' i ω = X i ω) ∧ iIndepFun X' μ := by
  let φ (x : E) : E := if ‖x‖ ≤ a then x else 0
  have hφ : Measurable φ := Measurable.ite
    (isClosed_le continuous_norm continuous_const).measurableSet measurable_id measurable_const
  refine ⟨fun i ↦ φ ∘ (hX i).mk (X i), fun i ↦ hφ.comp (hX i).measurable_mk,
    fun i ω ↦ by dsimp [φ]; split_ifs with h; exacts [h, by simpa using ha],
    ae_all_iff.mpr fun i ↦ ?_,
    (hind.congr fun i ↦ (hX i).ae_eq_mk).comp (fun _ ↦ φ) (fun _ ↦ hφ)⟩
  filter_upwards [(hX i).ae_eq_mk, hbdd i] with ω hmk hle
  simp only [Function.comp_apply, φ, ← hmk, hle, ↓reduceIte]

private lemma measureReal_maxPartialNorm_gt_mul_le_block_pow {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∀ (q n : ℕ) (X : Fin n → Ω → E), (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i ω, ‖X i ω‖ ≤ a) →
      μ.real {ω : Ω | (q : ℝ) * (2 * t + a) < maxPartialNorm X ω} ≤
        (μ.real {ω : Ω | ∃ j m, j ≤ m ∧ m ≤ n ∧
          2 * t < ‖∑ i : Fin n with j ≤ i.val ∧ i.val < m, X i ω‖}) ^ q := by
  classical
  intro q; induction q with
  | zero =>
    intro n X _ hind _; have := hind.isProbabilityMeasure; rw [pow_zero]; exact measureReal_le_one
  | succ q ih =>
    intro n X hX hind hbdd; have := hind.isProbabilityMeasure
    let Eblk (m : ℕ) (Z : Fin m → Ω → E) : Set Ω :=
      {ω | ∃ j k, j ≤ k ∧ k ≤ m ∧ 2 * t < ‖∑ i : Fin m with j ≤ i.val ∧ i.val < k, Z i ω‖}
    let A (j : ℕ) : Set Ω := {ω | (∀ m < j, ‖∑ i : Fin n with i.val < m, X i ω‖ ≤ 2 * t) ∧
      2 * t < ‖∑ i : Fin n with i.val < j, X i ω‖}
    let Y (j : ℕ) : Fin (n - j) → Ω → E := fun i ω ↦ X ⟨j + i.val, by omega⟩ ω
    let B (j : ℕ) : Set Ω := {ω | (q : ℝ) * (2 * t + a) < maxPartialNorm (Y j) ω}
    let bSum {p : Fin n → Prop} [DecidablePred p] (m : ℕ) (y : Finset.univ.filter p → E) : E :=
      ∑ i : Finset.univ.filter p, if i.val.val < m then y i else 0
    have hb_cont (p : Fin n → Prop) [DecidablePred p] (m : ℕ) : Continuous (bSum (p := p) m) :=
      continuous_filtered_blockSum p (fun i ↦ i.val < m)
    have hA_factor (j : ℕ) : ∃ SA : Set (Finset.univ.filter (fun i : Fin n ↦ i.val < j) → E),
        MeasurableSet SA ∧
        A j = (fun ω (i : Finset.univ.filter fun i : Fin n ↦ i.val < j) ↦ X i.val ω) ⁻¹' SA := by
      refine ⟨(⋂ m ∈ Finset.range j, {y | ‖bSum m y‖ ≤ 2 * t}) ∩ {y | 2 * t < ‖bSum j y‖},
        (Finset.measurableSet_biInter _ fun m _ ↦
          (isClosed_le (continuous_norm.comp (hb_cont _ m)) continuous_const).measurableSet).inter
          (isOpen_lt continuous_const (continuous_norm.comp (hb_cont _ j))).measurableSet, ?_⟩
      ext ω; simp only [A, mem_preimage, mem_inter_iff, mem_iInter, Finset.mem_range, mem_ofPred_eq]
      have hb (m : ℕ) (hm : m ≤ j) :
          bSum m (fun i : Finset.univ.filter (fun i : Fin n ↦ i.val < j) ↦ X i.val ω) =
            ∑ i : Fin n with i.val < m, X i ω := by
        dsimp only [bSum]; rw [sum_filter_ite_lt (fun i : Fin n ↦ i.val < j) m (fun i ↦ X i ω)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hm, h⟩⟩
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun m hm ↦ by rw [hb m hm.le]; exact h1 m hm,
          by rw [hb j le_rfl]; exact h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun m hm ↦ by rw [← hb m hm.le]; exact h1 m hm,
          by rw [← hb j le_rfl]; exact h2⟩⟩
    have hB_factor (j : ℕ) : ∃ SB : Set (Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < j) → E),
        MeasurableSet SB ∧
        B j = (fun ω (i : Finset.univ.filter fun i : Fin n ↦ ¬ i.val < j) ↦ X i.val ω) ⁻¹' SB := by
      refine ⟨⋃ k ∈ Finset.range (n - j + 1), {y | (q : ℝ) * (2 * t + a) < ‖bSum (j + k) y‖},
        Finset.measurableSet_biUnion _ fun k _ ↦
          (isOpen_lt continuous_const (continuous_norm.comp (hb_cont _ (j + k)))).measurableSet,
        ?_⟩
      ext ω; simp only [B, lt_maxPartialNorm_iff, mem_preimage, mem_iUnion, Finset.mem_range,
        Nat.lt_succ_iff, Set.mem_ofPred_eq, exists_prop]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      rw [show bSum (j + k) (fun i : Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < j) ↦ X i.val ω) =
          ∑ i : Fin (n - j) with i.val < k, Y j i ω by
        dsimp only [bSum, Y]
        rw [sum_filter_ite_lt (fun i : Fin n ↦ ¬ i.val < j) (j + k) (fun i ↦ X i ω)]
        have hsh := sum_fin_shift_block (n := n) (j := j) (j' := 0) (m' := k) (fun i ↦ X i ω)
        simp only [Nat.zero_le, true_and, add_zero] at hsh
        exact (Finset.sum_congr (by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          fun _ _ ↦ rfl).trans hsh.symm]
    have hsub : {ω : Ω | ((q + 1 : ℕ) : ℝ) * (2 * t + a) < maxPartialNorm X ω} ⊆
        ⋃ j ∈ Finset.range (n + 1), A j ∩ B j := fun ω hω ↦ by
      obtain ⟨k, hkn, hkgt⟩ := lt_maxPartialNorm_iff.mp hω
      have hex : ∃ m, m ≤ n ∧ 2 * t < ‖∑ i : Fin n with i.val < m, X i ω‖ :=
        ⟨k, hkn, lt_of_le_of_lt (by push_cast; nlinarith) hkgt⟩
      set j : ℕ := Nat.find hex; have hj_spec := Nat.find_spec hex
      have hj_min : ∀ m < j, ‖∑ i : Fin n with i.val < m, X i ω‖ ≤ 2 * t := fun m hm ↦ by
        have h := Nat.find_min hex hm; push Not at h; exact h (hm.le.trans hj_spec.1)
      have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ by
        have h := hj_spec.2; change 2 * t < ‖∑ i : Fin n with i.val < j, X i ω‖ at h
        rw [hj0] at h; simp at h; linarith
      let i₀ : Fin n := ⟨j - 1, by omega⟩
      have hi₀ : i₀.val = j - 1 := rfl
      have hSj_le : ‖∑ i : Fin n with i.val < j, X i ω‖ ≤ 2 * t + a := by
        rw [show j = i₀.val + 1 by omega, sum_fin_prefix_succ (fun i ↦ X i ω) i₀]
        exact (norm_add_le _ _).trans (add_le_add (hj_min i₀.val (by omega)) (hbdd i₀ ω))
      have hjk : j < k := lt_of_not_ge fun hkj ↦ by
        rcases lt_or_eq_of_le hkj with hlt | rfl
        · have := hj_min k hlt; push_cast at hkgt; nlinarith
        · push_cast at hkgt; nlinarith
      refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_spec.1),
        ⟨hj_min, hj_spec.2⟩, lt_maxPartialNorm_iff.mpr ⟨k - j, by omega, ?_⟩⟩
      have hsh := sum_fin_shift_block (n := n) (j := j) (j' := 0) (m' := k - j) (fun i ↦ X i ω)
      simp only [Nat.zero_le, true_and, add_zero, show j + (k - j) = k by omega] at hsh
      have htri := norm_add_le ((∑ i : Fin n with i.val < k, X i ω) -
        ∑ i : Fin n with i.val < j, X i ω) (∑ i : Fin n with i.val < j, X i ω)
      rw [sub_add_cancel] at htri
      rw [show (∑ i : Fin (n - j) with i.val < k - j, Y j i ω) =
          (∑ i : Fin n with i.val < k, X i ω) - ∑ i : Fin n with i.val < j, X i ω by
        rw [hsh, sum_fin_split_block (fun i ↦ X i ω) hjk.le]; abel]
      push_cast at hkgt; linarith
    have hB_le (j : ℕ) (hj : j ≤ n) : μ.real (B j) ≤ (μ.real (Eblk n X)) ^ q := by
      let sh : Fin (n - j) → Fin n := fun i ↦ ⟨j + i.val, by omega⟩
      have hindY : iIndepFun (Y j) μ := hind.precomp (g := sh) fun _ _ h ↦ Fin.ext <| by
        have hv := congrArg Fin.val h; dsimp only [sh] at hv; omega
      refine (ih (n - j) (Y j) (fun i ↦ hX _) hindY (fun i ω ↦ hbdd _ ω)).trans
        (pow_le_pow_left₀ measureReal_nonneg (measureReal_mono fun ω hω ↦ by
          rcases hω with ⟨j', m', hj'm', hm', hgt⟩
          exact ⟨j + j', j + m', by omega, by omega, by
            rwa [← sum_fin_shift_block (n := n) (j := j) (fun i ↦ X i ω)]⟩) q)
    have hA_meas (j : ℕ) : MeasurableSet (A j) := by
      obtain ⟨SA, hSA_m, hSA_eq⟩ := hA_factor j
      rw [hSA_eq]; exact hSA_m.preimage (Measurable.of_eval fun i ↦ hX i.val)
    calc μ.real {ω : Ω | ((q + 1 : ℕ) : ℝ) * (2 * t + a) < maxPartialNorm X ω}
        ≤ μ.real (⋃ j ∈ Finset.range (n + 1), A j ∩ B j) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ j ∈ Finset.range (n + 1), μ.real (A j) * μ.real (B j) :=
          (measureReal_biUnion_finset_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
            obtain ⟨SA, hSA_m, hSA_eq⟩ := hA_factor j; obtain ⟨SB, hSB_m, hSB_eq⟩ := hB_factor j
            rw [hSA_eq, hSB_eq, measureReal_def, measureReal_def, measureReal_def,
              indepFun_iff_measure_inter_preimage_eq_mul.mp
                (hind.indepFun_finset _ _ (Finset.disjoint_filter_filter_not _ _ _) hX)
                _ _ hSA_m hSB_m, ENNReal.toReal_mul]
      _ ≤ (∑ j ∈ Finset.range (n + 1), μ.real (A j)) * (μ.real (Eblk n X)) ^ q := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (hB_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) measureReal_nonneg
      _ ≤ μ.real (Eblk n X) * (μ.real (Eblk n X)) ^ q := by
          have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂) := fun j₁ j₂ hne ↦
            Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
              rcases lt_or_gt_of_ne hne with h | h
              exacts [not_lt_of_ge (h₂.1 j₁ h) h₁.2, not_lt_of_ge (h₁.1 j₂ h) h₂.2]
          rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne) (fun j _ ↦ hA_meas j)]
          refine mul_le_mul_of_nonneg_right (measureReal_mono fun ω hω ↦ ?_)
            (pow_nonneg measureReal_nonneg _)
          obtain ⟨j, hj, _, hgt⟩ := mem_iUnion₂.mp hω
          exact ⟨0, j, Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), by
            simpa [Nat.zero_le] using hgt⟩
      _ = (μ.real (Eblk n X)) ^ (q + 1) := by rw [pow_succ']

/-- **Iterated $q$-step Hoffmann–Jørgensen Tail Inequality** for bounded-summand independent
random vectors: if $\|X_i\| \le a$ a.e. for all $i < n$, then for all $t \ge 0$ and
$q \in \mathbb{N}$, $\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > q(2t + a)\}) \le
\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > t\})^q$. -/
theorem measureReal_maxPartialNorm_gt_mul_le_pow {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    {a : ℝ} (ha : 0 ≤ a) (hbdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ a) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) :
    μ.real {ω : Ω | (q : ℝ) * (2 * t + a) < maxPartialNorm X ω} ≤
      (μ.real {ω : Ω | t < maxPartialNorm X ω}) ^ q := by
  have := hind.isProbabilityMeasure
  obtain ⟨X', hX'_meas, hX'_bdd, h_all, hind'⟩ := exists_measurable_ae_eq_bounded hX hind ha hbdd
  have heq_M (u : ℝ) : μ.real {ω : Ω | u < maxPartialNorm X ω} =
      μ.real {ω : Ω | u < maxPartialNorm X' ω} := measureReal_congr (by
    filter_upwards [h_all] with ω hω; simp only [lt_maxPartialNorm_iff, hω])
  rw [heq_M ((q : ℝ) * (2 * t + a)), heq_M t]
  refine (measureReal_maxPartialNorm_gt_mul_le_block_pow ha ht q n X' hX'_meas hind' hX'_bdd).trans
    (pow_le_pow_left₀ measureReal_nonneg (measureReal_mono fun ω hω ↦ ?_) q)
  obtain ⟨j, m, hjm, hmn, hgt⟩ := mem_ofPred.mp hω
  rw [show ∑ i : Fin n with j ≤ i.val ∧ i.val < m, X' i ω =
      (∑ i : Fin n with i.val < m, X' i ω) - ∑ i : Fin n with i.val < j, X' i ω by
    rw [sum_fin_split_block (fun i ↦ X' i ω) hjm]; abel] at hgt
  have hm1 := norm_sum_lt_le_maxPartialNorm X' ω hmn
  have hm2 := norm_sum_lt_le_maxPartialNorm X' ω (hjm.trans hmn)
  have htri := norm_sub_le (∑ i : Fin n with i.val < m, X' i ω) (∑ i : Fin n with i.val < j, X' i ω)
  exact show t < maxPartialNorm X' ω by linarith

private noncomputable def boundedOrliczConst : ℝ :=
  6 * Real.exp 1 *
    (2 * max ((Real.log (3 / 2)) ^ (-(1 / 1 : ℝ))) ((2 * Real.exp 1 + 2) ^ (1 / 1 : ℝ)))

private lemma boundedOrliczConst_pos : 0 < boundedOrliczConst := by
  have : 0 < max ((Real.log (3 / 2)) ^ (-(1 / 1 : ℝ))) ((2 * Real.exp 1 + 2) ^ (1 / 1 : ℝ)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _) (le_max_left _ _)
  dsimp [boundedOrliczConst]; positivity

private lemma integrable_maxSingleNorm_of_bdd {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ)
    {a : ℝ} (ha : 0 ≤ a) (hbdd : ∀ i ω, ‖X i ω‖ ≤ a) :
    Integrable (maxSingleNorm X) μ :=
  (integrable_const a).mono' (aemeasurable_maxSingleNorm hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (maxSingleNorm_nonneg X ω)]
      exact maxSingleNorm_le_iff.mpr ⟨ha, fun i ↦ hbdd i ω⟩)

private lemma bounded_maxPartialNorm_psiOrliczNorm_one_le {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {V : Fin n → Ω → E}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V μ)
    {a : ℝ} (ha : 0 ≤ a) (hbdd : ∀ i ω, ‖V i ω‖ ≤ a) :
    MemOrliczPsi 1 (maxPartialNorm V) μ ∧
      psiOrliczNorm 1 (maxPartialNorm V) μ ≤
        boundedOrliczConst * (∫ ω, maxPartialNorm V ω ∂μ + a) := by
  have := hind.isProbabilityMeasure
  have hV_ae : ∀ i, AEMeasurable (V i) μ := fun i ↦ (hV i).aemeasurable
  have hM_meas := (aemeasurable_maxPartialNorm hV_ae).aestronglyMeasurable
  have hM_int := integrable_maxPartialNorm_of_integrable_maxSingleNorm hV_ae
    (integrable_maxSingleNorm_of_bdd hV_ae ha hbdd)
  set I : ℝ := ∫ ω, maxPartialNorm V ω ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun ω ↦ maxPartialNorm_nonneg V ω
  set t : ℝ := Real.exp 1 * I + a
  rcases eq_or_lt_of_le (show 0 ≤ t by positivity) with ht0 | ht_pos
  · have ha0 : a = 0 := by nlinarith [Real.exp_pos (1 : ℝ)]
    have hM0 : maxPartialNorm V = 0 := funext fun ω ↦ show maxPartialNorm V ω = 0 from le_antisymm
      ((maxPartialNorm_le_mul_maxSingleNorm V ω).trans (by
        rw [le_antisymm (maxSingleNorm_le_iff.mpr ⟨le_rfl, fun i ↦ ha0 ▸ hbdd i ω⟩)
          (maxSingleNorm_nonneg V ω), mul_zero])) (maxPartialNorm_nonneg V ω)
    rw [hM0]
    exact ⟨by simp [memOrliczPsi_iff, eOrliczPsiNorm_zero zero_lt_one], by
      rw [psiOrliczNorm_zero zero_lt_one]; exact mul_nonneg boundedOrliczConst_pos.le (by linarith)⟩
  · have hmarkov : μ.real {ω | t < maxPartialNorm V ω} ≤ Real.exp (-1) := by
      have h1 : t * μ.real {ω | t ≤ maxPartialNorm V ω} ≤ I := by
        simpa [measureReal_def] using mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall (maxPartialNorm_nonneg V)) hM_int t
      have hmono : μ.real {ω | t < maxPartialNorm V ω} ≤ μ.real {ω | t ≤ maxPartialNorm V ω} :=
        measureReal_mono fun _ hω ↦ le_of_lt (mem_ofPred.mp hω)
      have h2 : I ≤ Real.exp (-1) * t := by
        rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]; dsimp [t]; linarith
      exact le_of_mul_le_mul_left
        ((mul_le_mul_of_nonneg_left hmono ht_pos.le).trans (h1.trans (h2.trans_eq (mul_comm _ _))))
        ht_pos
    have htail (u : ℝ) (hu : 0 ≤ u) :
        μ.real {ω | 3 * t + u ≤ |maxPartialNorm V ω|} ≤
          Real.exp 1 * Real.exp (-((u / (3 * t)) ^ (1 : ℝ))) := by
      set q : ℕ := ⌊u / (3 * t)⌋₊
      have hq_le : (q : ℝ) * (3 * t) ≤ u :=
        (le_div_iff₀ (by linarith : 0 < 3 * t)).mp (Nat.floor_le (by positivity))
      have hq_gt : u / (3 * t) - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one (u / (3 * t))]
      have h2ta : (q : ℝ) * (2 * t + a) ≤ (q : ℝ) * (3 * t) := mul_le_mul_of_nonneg_left
        (by dsimp [t]; nlinarith [Real.exp_pos (1 : ℝ)]) (Nat.cast_nonneg q)
      have hsub : {ω | 3 * t + u ≤ |maxPartialNorm V ω|} ⊆
          {ω | (q : ℝ) * (2 * t + a) < maxPartialNorm V ω} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, abs_of_nonneg (maxPartialNorm_nonneg V ω)] at hω ⊢; linarith
      calc μ.real {ω | 3 * t + u ≤ |maxPartialNorm V ω|}
          ≤ (μ.real {ω | t < maxPartialNorm V ω}) ^ q :=
            (measureReal_mono hsub).trans (measureReal_maxPartialNorm_gt_mul_le_pow hV_ae hind ha
              (fun i ↦ Eventually.of_forall (hbdd i)) ht_pos.le q)
        _ ≤ (Real.exp (-1)) ^ q := pow_le_pow_left₀ measureReal_nonneg hmarkov q
        _ = Real.exp (-(q : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (1 - u / (3 * t)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (-((u / (3 * t)) ^ (1 : ℝ))) := by
            rw [Real.rpow_one, ← Real.exp_add, sub_eq_add_neg]
    refine ⟨memOrliczPsi_of_subWeibull_tail zero_lt_one (Real.exp_pos 1).le (by linarith)
      (by linarith) hM_meas htail, ?_⟩
    have hnorm := psiOrliczNorm_le_of_subWeibull_tail zero_lt_one (Real.exp_pos 1).le (by linarith)
      (by linarith) hM_meas htail
    have ht_le : t ≤ Real.exp 1 * (I + a) := by
      have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      dsimp [t]; nlinarith
    have hC0_nn : 0 ≤ 2 * max ((Real.log (3 / 2)) ^ (-(1 / 1 : ℝ)))
        ((2 * Real.exp 1 + 2) ^ (1 / 1 : ℝ)) :=
      mul_nonneg zero_le_two ((Real.rpow_nonneg (Real.log_pos
        (by norm_num : (1 : ℝ) < 3 / 2)).le _).trans (le_max_left _ _))
    exact hnorm.trans (by
      calc _ ≤ (2 * max ((Real.log (3 / 2)) ^ (-(1 / 1 : ℝ)))
            ((2 * Real.exp 1 + 2) ^ (1 / 1 : ℝ))) * (3 * t + 3 * t) :=
            mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (1 : ℝ)]) hC0_nn
        _ ≤ boundedOrliczConst * (I + a) := by
            dsimp only [boundedOrliczConst]; nlinarith [Real.exp_pos (1 : ℝ)])

end IteratedHoffmannJorgensen

/-! ### Truncated tail-sum $\psi_\alpha$ bound via $\alpha$-subadditivity -/

section TruncatedTailSum
private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ α ≤ ∑ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hα0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hα0.le hα1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma psiOrlicz_scale_le {α θ u : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp (θ * u ^ α) - 1 ≤ θ * psiOrlicz α u := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (u ^ α))
    (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [psiOrlicz_def]; linarith

private lemma psiOrlicz_gt_iff {α lam x y : ℝ} (hα0 : 0 < α) (hlam : 0 < lam)
    (hx : 0 ≤ x) (hy : 0 < y) :
    y < psiOrlicz α (x / lam) ↔ lam * (Real.log (1 + y)) ^ (1 / α) < x := by
  have hlogy : 0 < Real.log (1 + y) := Real.log_pos (by linarith)
  rw [psiOrlicz_def, lt_sub_iff_add_lt', ← Real.log_lt_iff_lt_exp (by linarith : 0 < 1 + y),
    ← Real.rpow_lt_rpow_iff hlogy.le (Real.rpow_nonneg (div_nonneg hx hlam.le) α)
      (one_div_pos.mpr hα0),
    ← Real.rpow_mul (div_nonneg hx hlam.le), mul_one_div_cancel hα0.ne', Real.rpow_one,
    lt_div_iff₀ hlam, mul_comm]

private lemma ofReal_exp_rpow_eq_one_add {α x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (x ^ α)) = 1 + ENNReal.ofReal (psiOrlicz α x) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (psiOrlicz_nonneg α hx),
    psiOrlicz_def, add_sub_cancel]

private lemma sum_lintegral_psiOrlicz_tail_le {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα0 : 0 < α) {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmem : MemOrliczPsi α (maxSingleNorm X) μ) (hpos : 0 < psiOrliczNorm α (maxSingleNorm X) μ) :
    let s := psiOrliczNorm α (maxSingleNorm X) μ
    let a := (Real.log 8) ^ (1 / α) * s
    let lam := (2 / Real.log 2) ^ (1 / α) * s
    let W : Fin n → Ω → ℝ := fun i ω ↦ if a < ‖X i ω‖ then ‖X i ω‖ else 0
    ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W i ω / lam)) ∂μ ≤
      ENNReal.ofReal (Real.log 2) := by
  have := hind.isProbabilityMeasure; intro s a lam W
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have ha_pos : 0 < a := mul_pos (Real.rpow_pos_of_pos hlog8 _) hpos
  have hc_pos : 0 < (2 / Real.log 2) ^ (1 / α) := Real.rpow_pos_of_pos (div_pos two_pos hlog2) _
  have hlam_pos : 0 < lam := mul_pos hc_pos hpos
  have hX_ae : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX i).aemeasurable
  have hM_meas := (aemeasurable_maxSingleNorm hX_ae).aestronglyMeasurable
  have hM_tail_a : μ.real {ω | a < maxSingleNorm X ω} ≤ 1 / 4 := by
    have ha_pow : (a / s) ^ α = Real.log 8 := by
      dsimp [a]; rw [mul_div_cancel_right₀ _ hpos.ne', ← Real.rpow_mul hlog8.le,
        one_div_mul_cancel hα0.ne', Real.rpow_one]
    refine (measureReal_mono fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, abs_of_nonneg (maxSingleNorm_nonneg X ω)]; exact le_of_lt hω).trans
      ((measureReal_abs_ge_le_of_memOrliczPsi hα0 hM_meas hmem hpos ha_pos.le).trans ?_)
    rw [show psiOrliczNorm α (maxSingleNorm X) μ = s from rfl, ha_pow, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 8)]; norm_num
  have hsum_meas_le (u : ℝ) (hu : a ≤ u) :
      ∑ i : Fin n, μ {ω | u < ‖X i ω‖} ≤ 2 * μ {ω | u < maxSingleNorm X ω} := by
    have hMu := (measureReal_mono (show {ω | u < maxSingleNorm X ω} ⊆ {ω | a < maxSingleNorm X ω}
      from fun _ hω ↦ lt_of_le_of_lt hu hω)).trans hM_tail_a
    have hlow := half_min_sum_le_measureReal_maxSingleNorm_gt hX_ae hind u
    have hlt : ∑ i : Fin n, μ.real {ω | u < ‖X i ω‖} < 1 := by
      by_contra hge; push Not at hge; rw [min_eq_right hge] at hlow; linarith
    rw [min_eq_left hlt.le] at hlow
    rw [show ∑ i : Fin n, μ {ω | u < ‖X i ω‖} =
          ENNReal.ofReal (∑ i : Fin n, μ.real {ω | u < ‖X i ω‖}) by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
        exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm,
      ← ENNReal.ofReal_toReal (measure_ne_top μ {ω | u < maxSingleNorm X ω}), ← measureReal_def,
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlayer_W (i : Fin n) : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W i ω / lam)) ∂μ =
      ∫⁻ y in Ioi (0 : ℝ), μ {ω | max a (lam * (Real.log (1 + y)) ^ (1 / α)) < ‖X i ω‖} := by
    have hW_meas : Measurable (W i) := (Measurable.ite (isOpen_lt continuous_const
      continuous_norm).measurableSet continuous_norm.measurable measurable_const).comp (hX i)
    rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun ω ↦
        psiOrlicz_nonneg α (div_nonneg (by dsimp [W]; split_ifs <;> positivity) hlam_pos.le))
      ((((hW_meas.div_const lam).pow_const α).exp.sub_const 1).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, max_lt_iff]; dsimp only [W]
      split_ifs with hgt
      · rw [psiOrlicz_gt_iff hα0 hlam_pos (norm_nonneg _) hy]; exact ⟨fun h ↦ ⟨hgt, h⟩, fun h ↦ h.2⟩
      · rw [zero_div, psiOrlicz_zero hα0]
        exact ⟨fun h ↦ absurd h (not_lt.mpr hy.le), fun h ↦ absurd h.1 hgt⟩
  have hlayer_M : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (maxSingleNorm X ω / lam)) ∂μ =
      ∫⁻ y in Ioi (0 : ℝ), μ {ω | lam * (Real.log (1 + y)) ^ (1 / α) < maxSingleNorm X ω} := by
    rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun ω ↦
        psiOrlicz_nonneg α (div_nonneg (maxSingleNorm_nonneg X ω) hlam_pos.le))
      ((((aemeasurable_maxSingleNorm hX_ae).div_const lam).pow_const α).exp.sub_const 1)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      congr 1; ext ω; exact psiOrlicz_gt_iff hα0 hlam_pos (maxSingleNorm_nonneg X ω) hy
  have hM_scaled : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (maxSingleNorm X ω / lam)) ∂μ ≤
      ENNReal.ofReal (Real.log 2 / 2) := by
    have hc_pow : ((2 / Real.log 2) ^ (1 / α)) ^ α = 2 / Real.log 2 := by
      rw [← Real.rpow_mul (div_pos two_pos hlog2).le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    refine (lintegral_mono fun ω ↦ ?_).trans <| by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_of_nonneg_left
        (lintegral_psiOrlicz_div_psiOrliczNorm_le_one hα0 hM_meas hmem hpos) zero_le).trans_eq
        (mul_one _)
    rw [abs_of_nonneg (maxSingleNorm_nonneg X ω),
      ← ENNReal.ofReal_mul (div_nonneg hlog2.le zero_le_two)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv : (maxSingleNorm X ω / lam) ^ α = (Real.log 2 / 2) * (maxSingleNorm X ω / s) ^ α := by
      rw [show maxSingleNorm X ω / lam = (maxSingleNorm X ω / s) / ((2 / Real.log 2) ^ (1 / α)) by
        dsimp [lam]; rw [mul_comm _ s, div_div],
        Real.div_rpow (div_nonneg (maxSingleNorm_nonneg X ω) hpos.le) hc_pos.le, hc_pow]
      field_simp [hlog2.ne']; rfl
    rw [psiOrlicz_def, hdiv]
    exact psiOrlicz_scale_le (div_nonneg hlog2.le zero_le_two)
      (by linarith [Real.log_le_sub_one_of_pos two_pos])
  have hmeas_slice (i : Fin n) :
      Measurable (fun y : ℝ ↦ μ {ω | max a (lam * (Real.log (1 + y)) ^ (1 / α)) < ‖X i ω‖}) :=
    (show Antitone (fun u : ℝ ↦ μ {ω | u < ‖X i ω‖}) from
      fun _ _ h12 ↦ measure_mono fun _ hω ↦ lt_of_le_of_lt h12 (mem_ofPred.mp hω)).measurable.comp
      (measurable_const.max (measurable_const.mul
        (((measurable_const.add measurable_id).log).pow_const (1 / α))))
  calc ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W i ω / lam)) ∂μ
      = ∫⁻ y in Ioi (0 : ℝ), ∑ i : Fin n,
          μ {ω | max a (lam * (Real.log (1 + y)) ^ (1 / α)) < ‖X i ω‖} := by
        rw [lintegral_finsetSum _ fun i _ ↦ hmeas_slice i]
        exact Finset.sum_congr rfl fun i _ ↦ hlayer_W i
    _ ≤ ∫⁻ y in Ioi (0 : ℝ),
          2 * μ {ω | lam * (Real.log (1 + y)) ^ (1 / α) < maxSingleNorm X ω} :=
        setLIntegral_mono' measurableSet_Ioi fun y _ ↦ (hsum_meas_le _ (le_max_left _ _)).trans
          (mul_le_mul_of_nonneg_left (measure_mono fun _ hω ↦
            lt_of_le_of_lt (le_max_right _ _) (mem_ofPred.mp hω)) zero_le)
    _ = 2 * ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (maxSingleNorm X ω / lam)) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, hlayer_M]
    _ ≤ 2 * ENNReal.ofReal (Real.log 2 / 2) := mul_le_mul_of_nonneg_left hM_scaled zero_le
    _ = ENNReal.ofReal (Real.log 2) := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring

private lemma sum_tail_eOrliczPsiNorm_le {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X : Fin n → Ω → E} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hmem : MemOrliczPsi α (maxSingleNorm X) μ)
    (hpos : 0 < psiOrliczNorm α (maxSingleNorm X) μ) :
    let s := psiOrliczNorm α (maxSingleNorm X) μ
    let a := (Real.log 8) ^ (1 / α) * s
    let W : Fin n → Ω → ℝ := fun i ω ↦ if a < ‖X i ω‖ then ‖X i ω‖ else 0
    eOrliczPsiNorm α (fun ω ↦ ∑ i : Fin n, W i ω) μ ≤
      ENNReal.ofReal ((2 / Real.log 2) ^ (1 / α) * s) := by
  have := hind.isProbabilityMeasure; intro s a W
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set lam := (2 / Real.log 2) ^ (1 / α) * s
  have hlam_pos : 0 < lam := mul_pos (Real.rpow_pos_of_pos (div_pos two_pos hlog2) _) hpos
  have hsum_lint_le := sum_lintegral_psiOrlicz_tail_le hα0 hX hind hmem hpos
  have hW_meas (i : Fin n) : Measurable (W i) := (Measurable.ite (isOpen_lt continuous_const
    continuous_norm).measurableSet continuous_norm.measurable measurable_const).comp (hX i)
  have hW_nn (i : Fin n) (ω : Ω) : 0 ≤ W i ω := by dsimp [W]; split_ifs <;> positivity
  let H (i : Fin n) (ω : Ω) := ENNReal.ofReal (Real.exp ((W i ω / lam) ^ α))
  have hH_meas (i : Fin n) : Measurable (H i) :=
    (((hW_meas i).div_const lam).pow_const α).exp.ennreal_ofReal
  have hH_indep : iIndepFun H μ :=
    hind.comp (fun _ x ↦ ENNReal.ofReal (Real.exp (((if a < ‖x‖ then ‖x‖ else 0) / lam) ^ α)))
      fun _ ↦ (((Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
        continuous_norm.measurable measurable_const).div_const lam).pow_const α).exp.ennreal_ofReal
  have hfin (i : Fin n) : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W i ω / lam)) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum
      (f := fun j ↦ ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W j ω / lam)) ∂μ)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans hsum_lint_le)
  have hterm_le (i : Fin n) : ∫⁻ ω, H i ω ∂μ ≤
      ENNReal.ofReal (Real.exp (∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W i ω / lam)) ∂μ).toReal) := by
    set e := (∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W i ω / lam)) ∂μ).toReal
    simp_rw [show ∀ ω, H i ω = 1 + ENNReal.ofReal (psiOrlicz α (W i ω / lam)) from
      fun ω ↦ ofReal_exp_rpow_eq_one_add (div_nonneg (hW_nn i ω) hlam_pos.le)]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ← ENNReal.ofReal_toReal (hfin i), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp e])
  have hprod_le_two :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((|∑ i : Fin n, W i ω| / lam) ^ α)) ∂μ ≤ 2 := by
    have hpt (ω : Ω) : ENNReal.ofReal (Real.exp ((|∑ i : Fin n, W i ω| / lam) ^ α)) ≤
        ∏ i : Fin n, H i ω := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hW_nn i ω),
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _, ← Real.exp_sum, Finset.sum_div]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (rpow_finset_sum_le_sum_rpow hα0 hα1
        Finset.univ fun i _ ↦ div_nonneg (hW_nn i ω) hlam_pos.le))
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((|∑ i : Fin n, W i ω| / lam) ^ α)) ∂μ
        ≤ ∏ i : Fin n, ∫⁻ ω, H i ω ∂μ := (lintegral_mono hpt).trans_eq
            (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ H hH_indep hH_meas)
      _ ≤ ENNReal.ofReal (Real.exp (∑ i : Fin n,
            (∫⁻ ω, ENNReal.ofReal (psiOrlicz α (W i ω / lam)) ∂μ).toReal)) := by
          rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
          exact Finset.prod_le_prod fun i _ ↦ hterm_le i
      _ ≤ 2 := by
          rw [← ENNReal.ofReal_ofNat (n := 2), ← Real.exp_log two_pos]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          rw [← ENNReal.toReal_sum fun i _ ↦ hfin i]
          exact ENNReal.toReal_le_of_le_ofReal hlog2.le hsum_lint_le
  have hmod_le_one : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|∑ i : Fin n, W i ω| / lam)) ∂μ ≤ 1 := by
    refine (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by
      rw [one_add_one_eq_two]
      simpa only [ofReal_exp_rpow_eq_one_add (div_nonneg (abs_nonneg _) hlam_pos.le),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        using hprod_le_two)
  set lamNN : ℝ≥0 := ⟨lam, hlam_pos.le⟩
  rw [eOrliczPsiNorm_def,
    show ENNReal.ofReal lam = (lamNN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := lamNN)]
  exact iInf₂_le_of_le lamNN (NNReal.coe_pos.2 hlam_pos) (iInf_le _ hmod_le_one)

end TruncatedTailSum

/-! ### Symmetrization and slice desymmetrization for bounded full sums -/

section SymmetrizationDesymmetrization
private lemma iIndepFun_prod_sub {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {V : Fin n → Ω → E} (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V μ) :
    iIndepFun (fun i (p : Ω × Ω) ↦ V i p.1 - V i p.2) (μ.prod μ) := by
  have := hind.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s t ht
  let t' (i : Fin n) := if i ∈ s then t i else Set.univ
  have ht' (i : Fin n) : MeasurableSet (t' i) := by
    dsimp [t']; split_ifs with hi; exacts [ht i hi, MeasurableSet.univ]
  have hUi (i : Fin n) (hi : i ∈ s) :
      MeasurableSet ((fun p : Ω × Ω ↦ V i p.1 - V i p.2) ⁻¹' t i) :=
    (ht i hi).preimage (((hV i).comp measurable_fst).sub ((hV i).comp measurable_snd))
  let U := ⋂ i ∈ s, (fun p : Ω × Ω ↦ V i p.1 - V i p.2) ⁻¹' t i
  let g (i : Fin n) (y : E) := μ ((fun ω₁ ↦ (ω₁, y)) ⁻¹' {q : Ω × E | V i q.1 - q.2 ∈ t' i})
  have hg_meas (i : Fin n) : Measurable (g i) := measurable_measure_prodMk_right
    ((ht' i).preimage (((hV i).comp measurable_fst).sub measurable_snd))
  have hslice (ω₂ : Ω) : μ ((fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' U) = ∏ i ∈ s, g i (V i ω₂) := by
    rw [show (fun ω₁ ↦ (ω₁, ω₂)) ⁻¹' U = ⋂ i ∈ s, V i ⁻¹' ((fun x ↦ x - V i ω₂) ⁻¹' t i) by
        ext ω₁; simp [U],
      hind.measure_inter_preimage_eq_mul s (sets := fun i ↦ (fun x ↦ x - V i ω₂) ⁻¹' t i)
        (fun i hi ↦ (ht i hi).preimage (measurable_id.sub measurable_const))]
    exact Finset.prod_congr rfl fun i hi ↦ by dsimp only [g]; congr 1; ext ω₁; simp [t', hi]
  rw [show (⋂ i ∈ s, (fun p : Ω × Ω ↦ V i p.1 - V i p.2) ⁻¹' t i) = U from rfl,
    Measure.prod_apply_symm (Finset.measurableSet_biInter s hUi), lintegral_congr hslice,
    lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i ω₂ ↦ g i (V i ω₂))
      (hind.comp g hg_meas) (fun i ↦ (hg_meas i).comp (hV i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.prod_apply_symm (hUi i hi)]
  exact lintegral_congr fun ω₂ ↦ by dsimp only [g]; congr 1; ext ω₁; simp [t', hi]

private lemma exists_good_desymmetrization_slice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {Ss : Ω × Ω → ℝ} {c : ℝ}
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z μ) (hSs_meas : Measurable Ss)
    (hmod : ∫⁻ p, ENNReal.ofReal (psiOrlicz 1 (|Ss p| / c)) ∂(μ.prod μ) ≤ 1) :
    ∃ ω₂ : Ω, (∫⁻ ω₁, ENNReal.ofReal (psiOrlicz 1 (|Ss (ω₁, ω₂)| / c)) ∂μ ≤ 3) ∧
      Z ω₂ ≤ 2 * ∫ ω, Z ω ∂μ := by
  set I := ∫ ω, Z ω ∂μ
  let Φ (ω₂ : Ω) := ∫⁻ ω₁, ENNReal.ofReal (psiOrlicz 1 (|Ss (ω₁, ω₂)| / c)) ∂μ
  have hF_meas : Measurable (fun p : Ω × Ω ↦ ENNReal.ofReal (psiOrlicz 1 (|Ss p| / c))) :=
    ((((continuous_abs.measurable.comp hSs_meas).div_const c).pow_const (1 : ℝ)).exp.sub_const
      1).ennreal_ofReal
  have hinv2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  have hinv3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have hB1 : μ {ω₂ | 3 < Φ ω₂} ≤ (3 : ℝ≥0∞)⁻¹ := by
    have hsub : {ω₂ | (3 : ℝ≥0∞) < Φ ω₂} ⊆ {ω₂ | (3 : ℝ≥0∞) ≤ Φ ω₂} :=
      fun _ h ↦ show (3 : ℝ≥0∞) ≤ Φ _ from le_of_lt h
    refine (measure_mono hsub).trans ?_
    rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm]
    exact (mul_meas_ge_le_lintegral₀ hF_meas.lintegral_prod_left'.aemeasurable 3).trans
      (by rw [← lintegral_prod_symm _ hF_meas.aemeasurable]; exact hmod)
  have hB2 : μ {ω₂ | 2 * I < Z ω₂} ≤ (2 : ℝ≥0∞)⁻¹ := by
    rcases eq_or_lt_of_le (integral_nonneg hZ_nn : 0 ≤ I) with hI0 | hI_pos
    · rw [measure_mono_null (t := {ω₂ | Z ω₂ ≠ 0}) (fun ω₂ hω h0 ↦ by
        simp only [Set.mem_ofPred_eq, h0] at hω; exact absurd hω (not_lt.mpr (by linarith)))
        (ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall hZ_nn) hZ_int).mp hI0.symm))]; exact zero_le
    · have h1 : (2 * I) * μ.real {ω₂ | 2 * I ≤ Z ω₂} ≤ I := by
        simpa [measureReal_def] using
          mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hZ_nn) hZ_int (2 * I)
      have hmono : μ.real {ω₂ | 2 * I < Z ω₂} ≤ μ.real {ω₂ | 2 * I ≤ Z ω₂} :=
        measureReal_mono fun _ h ↦ le_of_lt (mem_ofPred.mp h)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω₂ | 2 * I < Z ω₂}), hinv2, ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hunion_lt : μ ({ω₂ | 3 < Φ ω₂} ∪ {ω₂ | 2 * I < Z ω₂}) < μ univ := by
    refine ((measure_union_le _ _).trans (add_le_add hB1 hB2)).trans_lt ?_
    rw [measure_univ, hinv3, hinv2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  obtain ⟨ω₂, hω₂⟩ : (({ω₂ | 3 < Φ ω₂} ∪ {ω₂ | 2 * I < Z ω₂})ᶜ : Set Ω).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact lt_irrefl _ (h ▸ hunion_lt)
  simp only [mem_compl_iff, mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hω₂; exact ⟨ω₂, hω₂⟩

private noncomputable def symmBoundedOrliczConst : ℝ := 12 * boundedOrliczConst + 2 / Real.log 2

private lemma symmBoundedOrliczConst_pos : 0 < symmBoundedOrliczConst := by
  have := boundedOrliczConst_pos; have := Real.log_pos one_lt_two
  dsimp [symmBoundedOrliczConst]; positivity

private lemma integrableOn_measureReal_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ) (hnn : 0 ≤ᵐ[μ] g) :
    IntegrableOn (fun u : ℝ ↦ μ.real {ω | u < g ω}) (Ioi (0 : ℝ)) volume := by
  refine ⟨(show Antitone (fun u : ℝ ↦ μ.real {ω | u < g ω}) from fun _ _ h ↦
    measureReal_mono fun _ hω ↦
      lt_of_le_of_lt h (mem_ofPred.mp hω)).measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)],
    ← lintegral_eq_lintegral_meas_lt μ hnn hg.aemeasurable]
  exact hg.lintegral_lt_top

private lemma integral_maxPartialNorm_symm_le {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {V : Fin n → Ω → E}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V μ) {a : ℝ} (ha : 0 ≤ a)
    (hbdd : ∀ i ω, ‖V i ω‖ ≤ a) :
    ∫ p, maxPartialNorm (fun i (p : Ω × Ω) ↦ V i p.1 - V i p.2) p ∂(μ.prod μ) ≤
      4 * ∫ ω, ‖∑ i : Fin n, V i ω‖ ∂μ := by
  let P := μ.prod μ; let Vs (i : Fin n) (p : Ω × Ω) := V i p.1 - V i p.2
  let Ss (p : Ω × Ω) := ‖∑ i : Fin n, Vs i p‖; let Z (ω : Ω) := ‖∑ i : Fin n, V i ω‖
  have hVs_m (i : Fin n) : Measurable (Vs i) :=
    ((hV i).comp measurable_fst).sub ((hV i).comp measurable_snd)
  have hVs_s (i : Fin n) : P.map (Vs i) = P.map (-Vs i) := by
    rw [show -Vs i = Vs i ∘ Prod.swap by ext ⟨_, _⟩; simp [Vs],
      ← Measure.map_map (hVs_m i) measurable_swap, Measure.prod_swap]
  have hMs_int : Integrable (maxPartialNorm Vs) P :=
    integrable_maxPartialNorm_of_integrable_maxSingleNorm (fun i ↦ (hVs_m i).aemeasurable)
      (integrable_maxSingleNorm_of_bdd (fun i ↦ (hVs_m i).aemeasurable) (a := 2 * a)
        (by linarith) fun i p ↦ (norm_sub_le _ _).trans (by linarith [hbdd i p.1, hbdd i p.2]))
  have hSs_int : Integrable Ss P := hMs_int.mono'
    (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hVs_m i)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_le_maxPartialNorm Vs p)
  have hlevy : ∫ p, maxPartialNorm Vs p ∂P ≤ 2 * ∫ p, Ss p ∂P := by
    rw [hMs_int.integral_eq_integral_meas_lt (Eventually.of_forall (maxPartialNorm_nonneg Vs)),
      hSs_int.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_measureReal_gt hMs_int (Eventually.of_forall (maxPartialNorm_nonneg Vs)))
      ((integrableOn_measureReal_gt hSs_int (Eventually.of_forall fun _ ↦ norm_nonneg _)).const_mul
        2) measurableSet_Ioi fun u _ ↦ measureReal_maxPartialNorm_gt_le_two_mul
          (fun i ↦ (hVs_m i).aemeasurable) (iIndepFun_prod_sub hV hind) hVs_s u
  have hZ_int : Integrable Z μ := (integrable_const ((n : ℝ) * a)).mono'
    (continuous_norm.measurable.comp (Finset.measurable_sum _ fun i _ ↦ hV i)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hbdd i ω).trans_eq (by simp)))
  have hZ1 := hZ_int.comp_fst μ; have hZ2 := hZ_int.comp_snd μ
  have hSs_le : ∫ p, Ss p ∂P ≤ (∫ p, Z p.1 ∂P) + ∫ p, Z p.2 ∂P :=
    (integral_mono hSs_int (hZ1.add hZ2) fun p ↦ by
      dsimp [Ss, Vs, Z]; rw [Finset.sum_sub_distrib]; exact norm_sub_le _ _).trans_eq
      (integral_add hZ1 hZ2)
  rw [integral_prod _ hZ1, integral_prod _ hZ2] at hSs_le; simp at hSs_le; linarith

private lemma bounded_norm_sum_psiOrliczNorm_one_le {n : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {V : Fin n → Ω → E}
    (hV : ∀ i, Measurable (V i)) (hind : iIndepFun V μ)
    {a : ℝ} (ha : 0 ≤ a) (hbdd : ∀ i ω, ‖V i ω‖ ≤ a) :
    MemOrliczPsi 1 (fun ω ↦ ‖∑ i : Fin n, V i ω‖) μ ∧
      psiOrliczNorm 1 (fun ω ↦ ‖∑ i : Fin n, V i ω‖) μ ≤
        symmBoundedOrliczConst * (∫ ω, ‖∑ i : Fin n, V i ω‖ ∂μ + a) := by
  have := hind.isProbabilityMeasure; let Z (ω : Ω) := ‖∑ i : Fin n, V i ω‖
  have hZ_le (ω : Ω) : Z ω ≤ (n : ℝ) * a :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hbdd i ω).trans_eq (by simp))
  have hZ_int : Integrable Z μ := (integrable_const ((n : ℝ) * a)).mono'
    (continuous_norm.measurable.comp (Finset.measurable_sum _ fun i _ ↦ hV i)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hZ_le ω)
  set I := ∫ ω, Z ω ∂μ; have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_lt_of_le (add_nonneg hI_nn ha) with hIa0 | hIa_pos
  · have hZ0 : Z = 0 := funext fun ω ↦ show Z ω = 0 from
      le_antisymm ((hZ_le ω).trans (by rw [show a = 0 by linarith, mul_zero])) (norm_nonneg _)
    change MemOrliczPsi 1 Z μ ∧ psiOrliczNorm 1 Z μ ≤ symmBoundedOrliczConst * (I + a)
    rw [hZ0]; exact ⟨by simp [memOrliczPsi_iff, eOrliczPsiNorm_zero zero_lt_one], by
      rw [psiOrliczNorm_zero zero_lt_one]
      exact mul_nonneg symmBoundedOrliczConst_pos.le (by linarith)⟩
  · let P := μ.prod μ; let Vs (i : Fin n) (p : Ω × Ω) := V i p.1 - V i p.2
    have hVs_meas (i : Fin n) : Measurable (Vs i) :=
      ((hV i).comp measurable_fst).sub ((hV i).comp measurable_snd)
    let Ss (p : Ω × Ω) := ‖∑ i : Fin n, Vs i p‖
    have hSs_meas : Measurable Ss :=
      continuous_norm.measurable.comp (Finset.measurable_sum _ fun i _ ↦ hVs_meas i)
    have hMs_int_le := integral_maxPartialNorm_symm_le hV hind ha hbdd
    have ⟨hMs_mem, hMs_norm⟩ := bounded_maxPartialNorm_psiOrliczNorm_one_le hVs_meas
      (iIndepFun_prod_sub hV hind) (a := 2 * a) (by linarith) fun i p ↦
      (norm_sub_le _ _).trans (by linarith [hbdd i p.1, hbdd i p.2])
    set c := 4 * boundedOrliczConst * (I + a)
    have hc_pos : 0 < c := by have := boundedOrliczConst_pos; positivity
    set cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
    have hmod_prod : ∫⁻ p, ENNReal.ofReal (psiOrlicz 1 (|Ss p| / c)) ∂P ≤ 1 := by
      refine (eOrliczPsiNorm_le_coe_iff (c := cNN) zero_lt_one hSs_meas.aestronglyMeasurable
        (NNReal.coe_pos.mp hc_pos)).mp <| (eOrliczPsiNorm_mono_ae (Y := maxPartialNorm Vs)
          zero_lt_one (Eventually.of_forall fun p ↦ by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (maxPartialNorm_nonneg Vs p)]
            exact norm_sum_le_maxPartialNorm Vs p)).trans ?_
      rw [← ENNReal.ofReal_toReal hMs_mem, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hMs_norm.trans (by
        have := boundedOrliczConst_pos
        change _ ≤ 4 * boundedOrliczConst * (I + a); nlinarith))
    obtain ⟨ω₂, hΦ_le3, hZω₂_le⟩ :=
      exists_good_desymmetrization_slice (fun _ ↦ norm_nonneg _) hZ_int hSs_meas hmod_prod
    have hslice_norm : eOrliczPsiNorm 1 (fun ω₁ ↦ Ss (ω₁, ω₂)) μ ≤ ENNReal.ofReal (3 * c) := by
      set c3 : ℝ≥0 := ⟨3 * c, by linarith⟩
      rw [show ENNReal.ofReal (3 * c) = (c3 : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := c3)]
      refine (eOrliczPsiNorm_le_coe_iff (c := c3) zero_lt_one
        (hSs_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (NNReal.coe_pos.mp (show (0 : ℝ) < 3 * c by linarith))).mpr <|
        (lintegral_mono fun ω₁ ↦ ?_).trans (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact (mul_le_mul_of_nonneg_left hΦ_le3 zero_le).trans_eq (by
            rw [← ENNReal.ofReal_ofNat (n := 3),
              ← ENNReal.ofReal_mul (p := (1 / 3 : ℝ)) (by norm_num)]; norm_num))
      rw [← ENNReal.ofReal_mul (by norm_num)]; refine ENNReal.ofReal_le_ofReal ?_
      rw [psiOrlicz_def, Real.rpow_one]
      have hsc := psiOrlicz_scale_le (α := 1) (θ := 1 / 3) (u := |Ss (ω₁, ω₂)| / c)
        (by norm_num) (by norm_num)
      rw [Real.rpow_one] at hsc; dsimp only [Function.comp_apply, id_eq]
      rwa [show |Ss (ω₁, ω₂)| / (c3 : ℝ) = 1 / 3 * (|Ss (ω₁, ω₂)| / c) from by
        rw [show (c3 : ℝ) = 3 * c from rfl, one_div, inv_mul_eq_div, div_div, mul_comm c 3]]
    have hZ_enorm : eOrliczPsiNorm 1 Z μ ≤ ENNReal.ofReal (symmBoundedOrliczConst * (I + a)) := by
      have hconst_norm :
          eOrliczPsiNorm 1 (fun _ : Ω ↦ Z ω₂) μ ≤ ENNReal.ofReal (2 * I / Real.log 2) := by
        rw [eOrliczPsiNorm_const zero_lt_one, div_self one_ne_zero, Real.rpow_one,
          abs_of_nonneg (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hZω₂_le hlog2.le)
      calc eOrliczPsiNorm 1 Z μ
          ≤ eOrliczPsiNorm 1 ((fun ω₁ ↦ Ss (ω₁, ω₂)) + (fun _ ↦ Z ω₂)) μ :=
            eOrliczPsiNorm_mono_ae zero_lt_one (Eventually.of_forall fun ω₁ ↦ by
              change |Z ω₁| ≤ |Ss (ω₁, ω₂) + Z ω₂|
              rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              dsimp [Z, Ss, Vs]; rw [Finset.sum_sub_distrib]
              simpa [sub_add_cancel] using norm_add_le
                ((∑ i : Fin n, V i ω₁) - ∑ i : Fin n, V i ω₂) (∑ i : Fin n, V i ω₂))
        _ ≤ ENNReal.ofReal (2 ^ (1 / (1 : ℝ) - 1)) *
              (eOrliczPsiNorm 1 (fun ω₁ ↦ Ss (ω₁, ω₂)) μ + eOrliczPsiNorm 1 (fun _ ↦ Z ω₂) μ) :=
            eOrliczPsiNorm_add_le zero_lt_one le_rfl
              (hSs_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
              aestronglyMeasurable_const
        _ ≤ ENNReal.ofReal (3 * c + 2 * I / Real.log 2) := by
            rw [div_self one_ne_zero, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
              ENNReal.ofReal_add (by linarith) (div_nonneg (by linarith) hlog2.le)]
            exact add_le_add hslice_norm hconst_norm
        _ ≤ ENNReal.ofReal (symmBoundedOrliczConst * (I + a)) := ENNReal.ofReal_le_ofReal (by
            have : 2 * I / Real.log 2 ≤ 2 / Real.log 2 * (I + a) :=
              (show 2 * I / Real.log 2 = 2 / Real.log 2 * I by ring) ▸
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            dsimp [c, symmBoundedOrliczConst]; linarith)
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ_enorm,
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg symmBoundedOrliczConst_pos.le (by linarith))
        hZ_enorm⟩

end SymmetrizationDesymmetrization

/-! ### Ledoux–Talagrand $\psi_\alpha$ inequalities in real seminormed spaces -/

section TalagrandOrliczBanach
private noncomputable def talagrandConst (α K₁ C_int : ℝ) : ℝ :=
  2 ^ (1 / α - 1) * ((2 / Real.log (3 / 2)) ^ (1 / α) * K₁ *
    (1 + C_int * (2 / Real.log 2) ^ (1 / α) + (Real.log 8) ^ (1 / α)) +
    (2 / Real.log 2) ^ (1 / α))

private lemma talagrandConst_pos {α K₁ C_int : ℝ} (hK₁ : 0 < K₁) (hC : 0 < C_int) :
    0 < talagrandConst α K₁ C_int := by
  have := Real.rpow_pos_of_pos (div_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)))
    (1 / α)
  have := Real.rpow_pos_of_pos (div_pos two_pos (Real.log_pos one_lt_two)) (1 / α)
  have := Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 8)) (1 / α)
  dsimp [talagrandConst]; positivity

private lemma split_orlicz_combine {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {α K₁ C_int : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK₁ : 0 < K₁) (hC_int_pos : 0 < C_int)
    (hC_int : ∀ Y : Ω → ℝ, AEStronglyMeasurable Y μ → MemOrliczPsi α Y μ →
      ∫ ω, |Y ω| ∂μ ≤ C_int * psiOrliczNorm α Y μ)
    {X : Fin n → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hmem : MemOrliczPsi α (maxSingleNorm X) μ) {F : (Fin n → Ω → E) → Ω → ℝ}
    (hF_ae : ∀ Y₁ Y₂ : Fin n → Ω → E, (∀ᵐ ω ∂μ, ∀ i, Y₁ i ω = Y₂ i ω) → F Y₁ =ᵐ[μ] F Y₂)
    (hF_meas : ∀ Y : Fin n → Ω → E, (∀ i, Measurable (Y i)) → AEStronglyMeasurable (F Y) μ)
    (hF_nn : ∀ Y : Fin n → Ω → E, ∀ ω, 0 ≤ F Y ω)
    (hF_sub : ∀ Y₁ Y₂ : Fin n → Ω → E, ∀ ω,
      F (fun i ω' ↦ Y₁ i ω' + Y₂ i ω') ω ≤ F Y₁ ω + F Y₂ ω)
    (hF_le_sum : ∀ Y : Fin n → Ω → E, ∀ ω, F Y ω ≤ ∑ i : Fin n, ‖Y i ω‖)
    (hF_int : ∀ Y : Fin n → Ω → E, (∀ i, Measurable (Y i)) →
      Integrable (maxSingleNorm Y) μ → Integrable (F Y) μ)
    (hF_bdd : ∀ (V : Fin n → Ω → E) (a : ℝ), (∀ i, Measurable (V i)) → iIndepFun V μ →
      0 ≤ a → (∀ i ω, ‖V i ω‖ ≤ a) →
      MemOrliczPsi 1 (F V) μ ∧ psiOrliczNorm 1 (F V) μ ≤ K₁ * (∫ ω, F V ω ∂μ + a)) :
    MemOrliczPsi α (F X) μ ∧
      psiOrliczNorm α (F X) μ ≤
        talagrandConst α K₁ C_int * (∫ ω, F X ω ∂μ + psiOrliczNorm α (maxSingleNorm X) μ) := by
  have := hind.isProbabilityMeasure
  set C_cmp := (2 / Real.log (3 / 2)) ^ (1 / α); set C_tail := (2 / Real.log 2) ^ (1 / α)
  set C_a := (Real.log 8) ^ (1 / α)
  have hC_cmp_pos : 0 < C_cmp :=
    Real.rpow_pos_of_pos (div_pos two_pos (Real.log_pos (by norm_num))) _
  have hC_tail_pos : 0 < C_tail :=
    Real.rpow_pos_of_pos (div_pos two_pos (Real.log_pos one_lt_two)) _
  have hC_a_pos : 0 < C_a := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  let X' (i : Fin n) := (hX i).mk (X i)
  have hX'_meas (i : Fin n) : Measurable (X' i) := (hX i).measurable_mk
  have h_all : ∀ᵐ ω ∂μ, ∀ i, X' i ω = X i ω := ae_all_iff.mpr fun i ↦ (hX i).ae_eq_mk.symm
  have hind' := hind.congr fun i ↦ (hX i).ae_eq_mk
  have hFX_ae := hF_ae X' X h_all
  have hM_ae : maxSingleNorm X' =ᵐ[μ] maxSingleNorm X :=
    h_all.mono fun ω hω ↦ by simp only [maxSingleNorm_def, hω]
  have hM'_mem : MemOrliczPsi α (maxSingleNorm X') μ := by
    rwa [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hM_ae]
  rw [show MemOrliczPsi α (F X) μ ↔ MemOrliczPsi α (F X') μ by
      simp only [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hFX_ae],
    psiOrliczNorm_congr_ae hFX_ae.symm, ← integral_congr_ae hFX_ae, ← psiOrliczNorm_congr_ae hM_ae]
  set s := psiOrliczNorm α (maxSingleNorm X') μ
  have hI_nn : 0 ≤ ∫ ω, F X' ω ∂μ := integral_nonneg (hF_nn X')
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg α (maxSingleNorm X') μ) with hs0 | hs_pos
  · have hFX'0 : F X' =ᵐ[μ] 0 := ((eOrliczPsiNorm_eq_zero_iff hα0 (aemeasurable_maxSingleNorm
      fun i ↦ (hX'_meas i).aemeasurable).aestronglyMeasurable).mp ((ENNReal.toReal_eq_zero_iff
      _).mp hs0.symm |>.resolve_right hM'_mem)).mono fun ω hω ↦ le_antisymm ((hF_le_sum X' ω).trans
      (by simp [fun i ↦ le_antisymm ((norm_le_maxSingleNorm X' ω i).trans (by simp [hω]))
        (norm_nonneg _)])) (hF_nn X' ω)
    exact ⟨by rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hFX'0, eOrliczPsiNorm_zero hα0]
              exact ENNReal.zero_ne_top, by
      rw [psiOrliczNorm_congr_ae hFX'0, psiOrliczNorm_zero hα0]
      exact mul_nonneg (talagrandConst_pos hK₁ hC_int_pos).le (by linarith)⟩
  · set a := C_a * s; have ha_pos : 0 < a := mul_pos hC_a_pos hs_pos
    let φ₁ (x : E) := if ‖x‖ ≤ a then x else 0
    have hφ₁ : Measurable φ₁ := Measurable.ite
      (isClosed_le continuous_norm continuous_const).measurableSet measurable_id measurable_const
    let V (i : Fin n) (ω : Ω) := φ₁ (X' i ω)
    let Wv (i : Fin n) (ω : Ω) := if a < ‖X' i ω‖ then X' i ω else 0
    let W (i : Fin n) (ω : Ω) := if a < ‖X' i ω‖ then ‖X' i ω‖ else 0
    have hV_meas (i : Fin n) : Measurable (V i) := hφ₁.comp (hX'_meas i)
    have hV_bdd (i : Fin n) (ω : Ω) : ‖V i ω‖ ≤ a := by
      dsimp [V, φ₁]; split_ifs with h; exacts [h, by simpa using ha_pos.le]
    have hW_eq (i : Fin n) (ω : Ω) : ‖Wv i ω‖ = W i ω := by dsimp [Wv, W]; split_ifs <;> simp
    have hX'_eq (i : Fin n) (ω : Ω) : X' i ω = V i ω + Wv i ω := by
      dsimp [V, Wv, φ₁]; by_cases h : ‖X' i ω‖ ≤ a <;>
        [simp [h, not_lt.mpr h]; simp [h, lt_of_not_ge h]]
    have hW_sum_meas : Measurable (fun ω ↦ ∑ i : Fin n, W i ω) := Finset.measurable_sum _ fun i _ ↦
      (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
        continuous_norm.measurable measurable_const).comp (hX'_meas i)
    have hW_enorm := sum_tail_eOrliczPsiNorm_le hα0 hα1 hX'_meas hind' hM'_mem hs_pos
    have hW_mem : MemOrliczPsi α (fun ω ↦ ∑ i : Fin n, W i ω) μ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_enorm
    have hW_norm : psiOrliczNorm α (fun ω ↦ ∑ i : Fin n, W i ω) μ ≤ C_tail * s :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hW_enorm
    have hW_int := hW_mem.integrable hα0 hW_sum_meas.aestronglyMeasurable
    have hW_int_le : ∫ ω, (∑ i : Fin n, W i ω) ∂μ ≤ C_int * (C_tail * s) := by
      rw [show (fun ω ↦ ∑ i : Fin n, W i ω) = fun ω ↦ |∑ i : Fin n, W i ω| from funext fun ω ↦
        (abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ by dsimp [W]; split_ifs <;> positivity)).symm]
      exact (hC_int _ hW_sum_meas.aestronglyMeasurable hW_mem).trans
        (mul_le_mul_of_nonneg_left hW_norm hC_int_pos.le)
    have hFV_int : Integrable (F V) μ := hF_int V hV_meas
      (integrable_maxSingleNorm_of_bdd (fun i ↦ (hV_meas i).aemeasurable) ha_pos.le hV_bdd)
    have hFX'_int : Integrable (F X') μ := hF_int X' hX'_meas (hM'_mem.integrable hα0
      (aemeasurable_maxSingleNorm fun i ↦ (hX'_meas i).aemeasurable).aestronglyMeasurable)
    have hFV_int_le : ∫ ω, F V ω ∂μ ≤ (∫ ω, F X' ω ∂μ) + C_int * (C_tail * s) := by
      have h1 := integral_mono hFV_int (hFX'_int.add hW_int) fun ω ↦ calc
        F V ω = F (fun i ω' ↦ X' i ω' + (-Wv i ω')) ω := by
          congr 2; ext i ω'; rw [hX'_eq i ω']; abel
        _ ≤ F X' ω + ∑ i : Fin n, W i ω := by
            simpa [norm_neg, hW_eq] using
              (hF_sub X' (fun i ω' ↦ -Wv i ω') ω).trans (add_le_add le_rfl (hF_le_sum _ ω))
      change ∫ ω, F V ω ∂μ ≤ ∫ ω, F X' ω + ∑ i : Fin n, W i ω ∂μ at h1
      rw [integral_add hFX'_int hW_int] at h1; exact h1.trans (add_le_add le_rfl hW_int_le)
    have ⟨hFV_mem1, hFV_norm1⟩ :=
      hF_bdd V a hV_meas (hind'.comp (fun _ ↦ φ₁) (fun _ ↦ hφ₁)) ha_pos.le hV_bdd
    have ⟨hFV_mem, hFV_norm⟩ := psiOrliczNorm_le_mul_psiOrliczNorm_one hα0 hα1 hFV_mem1
    have hFX'_le (ω : Ω) : |F X' ω| ≤ |F V ω + ∑ i : Fin n, W i ω| := by
      rw [abs_of_nonneg (hF_nn X' ω), abs_of_nonneg (add_nonneg (hF_nn V ω)
        (Finset.sum_nonneg fun i _ ↦ by dsimp [W]; split_ifs <;> positivity))]
      exact (congrArg (fun Y ↦ F Y ω) (funext fun i ↦ funext fun ω' ↦ hX'_eq i ω')).trans_le
        (by simpa [hW_eq] using (hF_sub V Wv ω).trans (add_le_add le_rfl (hF_le_sum Wv ω)))
    have hsum_mem : MemOrliczPsi α (F V + fun ω ↦ ∑ i : Fin n, W i ω) μ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hFV_mem, hW_mem⟩))
        (eOrliczPsiNorm_add_le hα0 hα1 (hF_meas V hV_meas) hW_sum_meas.aestronglyMeasurable)
    refine ⟨ne_top_of_le_ne_top hsum_mem
      (eOrliczPsiNorm_mono_ae hα0 (Eventually.of_forall hFX'_le)), ?_⟩
    have hFV_b := hFV_norm.trans (mul_le_mul_of_nonneg_left (hFV_norm1.trans
      (mul_le_mul_of_nonneg_left
        (by dsimp [a]; linarith : ∫ ω, F V ω ∂μ + a ≤
          (∫ ω, F X' ω ∂μ) + (C_int * C_tail + C_a) * s) hK₁.le)) hC_cmp_pos.le)
    have hsum_bound :
        psiOrliczNorm α (F V) μ + psiOrliczNorm α (fun ω ↦ ∑ i : Fin n, W i ω) μ ≤
          (C_cmp * K₁ * (1 + C_int * C_tail + C_a) + C_tail) * ((∫ ω, F X' ω ∂μ) + s) := by
      have : 0 ≤ C_cmp * K₁ * (C_int * C_tail + C_a) * (∫ ω, F X' ω ∂μ) := by positivity
      have : 0 ≤ C_tail * (∫ ω, F X' ω ∂μ) := by positivity
      have : 0 ≤ C_cmp * K₁ * s := by positivity
      linarith [add_le_add hFV_b hW_norm]
    exact ((psiOrliczNorm_mono_ae hα0 hsum_mem (Eventually.of_forall hFX'_le)).trans
      (psiOrliczNorm_add_le hα0 hα1 (hF_meas V hV_meas) hW_sum_meas.aestronglyMeasurable
        hFV_mem hW_mem)).trans ((mul_le_mul_of_nonneg_left hsum_bound (by positivity)).trans_eq
      (by dsimp only [talagrandConst, C_cmp, C_tail, C_a]; ring))

/-- **Ledoux–Talagrand $\psi_\alpha$ Inequality for Maximal Partial-Sum Norms**: for every
$\alpha \in (0, 1]$, there exists $K_\alpha > 0$ depending only on $\alpha$ such that for all
mutually independent a.e.-measurable random vectors $X : \mathrm{Fin}\,n \to \Omega \to E$ in a
second-countable Borel-measurable seminormed additive commutative group with
$\max_{i < n} \|X_i\| \in L^{\psi_\alpha}(\mu)$ (without any centering hypothesis),
$\max_{k \le n} \|\sum_{i < k} X_i\| \in L^{\psi_\alpha}(\mu)$ and
$\|\max_{k \le n} \|\sum_{i < k} X_i\|\|_{\psi_\alpha} \le
K_\alpha (\int \max_{k \le n} \|\sum_{i < k} X_i\|\,\mathrm{d}\mu +
\|\max_{i < n} \|X_i\|\|_{\psi_\alpha})$. -/
theorem exists_psiOrliczNorm_maxPartialNorm_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
        {n : ℕ} {X : Fin n → Ω → E},
        (∀ i, AEMeasurable (X i) μ) → iIndepFun X μ → MemOrliczPsi α (maxSingleNorm X) μ →
        MemOrliczPsi α (maxPartialNorm X) μ ∧
          psiOrliczNorm α (maxPartialNorm X) μ ≤
            K * (∫ ω, maxPartialNorm X ω ∂μ + psiOrliczNorm α (maxSingleNorm X) μ) := by
  obtain ⟨C_int, hC_int_pos, hC_int⟩ := exists_integral_abs_le_mul_psiOrliczNorm hα0
  refine ⟨talagrandConst α boundedOrliczConst C_int,
    talagrandConst_pos boundedOrliczConst_pos hC_int_pos,
    fun {Ω E} _ {μ} _ _ _ _ {n X} hX hind hmem ↦ ?_⟩
  have := hind.isProbabilityMeasure
  exact split_orlicz_combine hα0 hα1 boundedOrliczConst_pos hC_int_pos
    (fun _ hY hm ↦ hC_int hY hm) hX hind hmem (F := maxPartialNorm)
    (fun _ _ h ↦ h.mono fun ω hω ↦ by simp only [maxPartialNorm_def, hω])
    (fun _ hY ↦ (aemeasurable_maxPartialNorm fun i ↦ (hY i).aemeasurable).aestronglyMeasurable)
    maxPartialNorm_nonneg (fun Y₁ Y₂ ω ↦ maxPartialNorm_le_iff.mpr fun k hk ↦ by
      rw [Finset.sum_add_distrib]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_lt_le_maxPartialNorm Y₁ ω hk)
        (norm_sum_lt_le_maxPartialNorm Y₂ ω hk)))
    (fun _ _ ↦ maxPartialNorm_le_iff.mpr fun _ _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _))
    (fun _ hY hInt ↦ integrable_maxPartialNorm_of_integrable_maxSingleNorm
      (fun i ↦ (hY i).aemeasurable) hInt)
    (fun _ _ hV hVi ha hVb ↦ bounded_maxPartialNorm_psiOrliczNorm_one_le hV hVi ha hVb)

/-- **Ledoux–Talagrand $\psi_\alpha$ Inequality for Independent Random Vector Sums**: for every
$\alpha \in (0, 1]$, there exists $K_\alpha > 0$ depending only on $\alpha$ such that for all
mutually independent a.e.-measurable random vectors $X : \mathrm{Fin}\,n \to \Omega \to E$ in a
second-countable Borel-measurable real seminormed space with
$\max_{i < n} \|X_i\| \in L^{\psi_\alpha}(\mu)$ (without any centering hypothesis),
$\|\sum_{i < n} X_i\| \in L^{\psi_\alpha}(\mu)$ and
$\|\|\sum_{i < n} X_i\|\|_{\psi_\alpha} \le
K_\alpha (\int \|\sum_{i < n} X_i\|\,\mathrm{d}\mu +
\|\max_{i < n} \|X_i\|\|_{\psi_\alpha})$. -/
theorem exists_psiOrliczNorm_norm_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
        [MeasurableSpace E] [BorelSpace E] {n : ℕ} {X : Fin n → Ω → E},
        (∀ i, AEMeasurable (X i) μ) → iIndepFun X μ → MemOrliczPsi α (maxSingleNorm X) μ →
        MemOrliczPsi α (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ ∧
          psiOrliczNorm α (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ ≤
            K * (∫ ω, ‖∑ i : Fin n, X i ω‖ ∂μ + psiOrliczNorm α (maxSingleNorm X) μ) := by
  obtain ⟨C_int, hC_int_pos, hC_int⟩ := exists_integral_abs_le_mul_psiOrliczNorm hα0
  refine ⟨talagrandConst α symmBoundedOrliczConst C_int,
    talagrandConst_pos symmBoundedOrliczConst_pos hC_int_pos,
    fun {Ω E} _ {μ} _ _ _ _ _ {n X} hX hind hmem ↦ ?_⟩
  have := hind.isProbabilityMeasure
  exact split_orlicz_combine hα0 hα1 symmBoundedOrliczConst_pos hC_int_pos
    (fun _ hY hm ↦ hC_int hY hm) hX hind hmem (F := fun Y ω ↦ ‖∑ i : Fin n, Y i ω‖)
    (fun _ _ h ↦ h.mono fun _ hω ↦ by simp only [hω])
    (fun _ hY ↦ (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hY i)).aestronglyMeasurable)
    (fun _ _ ↦ norm_nonneg _)
    (fun _ _ _ ↦ by rw [Finset.sum_add_distrib]; exact norm_add_le _ _)
    (fun _ _ ↦ norm_sum_le _ _)
    (fun Y hY hInt ↦ (integrable_maxPartialNorm_of_integrable_maxSingleNorm
      (fun i ↦ (hY i).aemeasurable) hInt).mono' (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hY i)).aestronglyMeasurable (Eventually.of_forall fun ω ↦
      by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_le_maxPartialNorm Y ω))
    (fun _ _ hV hVi ha hVb ↦ bounded_norm_sum_psiOrliczNorm_one_le hV hVi ha hVb)

end TalagrandOrliczBanach

/-! ### Ledoux–Talagrand $\psi_\alpha$ inequalities for countable empirical suprema -/

section TalagrandOrliczEmpirical

/-- At full horizon $k = n$, `partialSup f X n ω` equals
$\sup_{j \in \iota} |\sum_{i < n} f_j(X_i(\omega))|$. -/
theorem partialSup_eq_iSup_abs_sum {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) :
    partialSup f X n ω = ⨆ j : ι, |∑ i : Fin n, f j (X i ω)| := by
  rw [partialSup_def]
  exact congrArg iSup (funext fun j ↦ by rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt])

/-- `maxSingleSup f X ω` equals $\sup_{i < n} \sup_{j \in \iota} |f_j(X_i(\omega))|$ for every
$n \in \mathbb{N}$. -/
theorem maxSingleSup_eq_iSup_iSup_abs {n : ℕ} {ι Ω S : Type*}
    (f : ι → S → ℝ) (X : Fin n → Ω → S) (ω : Ω) :
    maxSingleSup f X ω = ⨆ i : Fin n, ⨆ j : ι, |f j (X i ω)| := by
  cases n with
  | zero =>
    exact le_antisymm (maxSingleSup_le_iff.mpr ⟨by simp, fun i ↦ Fin.elim0 i⟩)
      (by simp [maxSingleSup_nonneg])
  | succ m =>
    exact le_antisymm
      (maxSingleSup_le_iff.mpr ⟨Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _,
        fun i ↦ le_ciSup (f := fun i : Fin (m + 1) ↦ ⨆ j : ι, |f j (X i ω)|)
          (Set.finite_range _).bddAbove i⟩)
      (Real.iSup_le (fun i ↦ (maxSingleSup_le_iff.mp le_rfl).2 i) (maxSingleSup_nonneg f X ω))

private lemma norm_pi_finset_eq_iSup_abs {α : Type*} (v : α → ℝ) [Fintype α] :
    ‖v‖ = ⨆ j : α, |v j| := by
  rw [Pi.norm_def]; cases isEmpty_or_nonempty α with
  | inl _ => simp
  | inr _ =>
    refine le_antisymm ?_ (Real.iSup_le (fun j ↦ by
      simpa [coe_nnNorm, Real.norm_eq_abs] using
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : α ↦ ‖v k‖₊) (Finset.mem_univ j)))
      (NNReal.coe_nonneg _))
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j : α ↦ ‖v j‖₊)
    rw [hj₀, coe_nnNorm, Real.norm_eq_abs]
    exact le_ciSup (f := fun j : α ↦ |v j|) (Set.finite_range _).bddAbove j₀

private lemma exists_empirical_exhaustion {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → S → ℝ} {X : Fin n → Ω → S}
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) :
    ∃ s : ℕ → Finset ι,
      let Y (m : ℕ) : Fin n → Ω → (s m → ℝ) := fun i ω j ↦ f j.val (X i ω)
      ∀ᵐ ω ∂μ, (∀ m, maxPartialNorm (Y m) ω ≤ maxPartialSup f X ω) ∧
        (∀ m, ‖∑ i : Fin n, Y m i ω‖ ≤ partialSup f X n ω) ∧
        (∀ m, maxSingleNorm (Y m) ω ≤ maxSingleSup f X ω) ∧
        Monotone (fun m ↦ maxPartialNorm (Y m) ω) ∧ Monotone (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) ∧
        Tendsto (fun m ↦ maxPartialNorm (Y m) ω) atTop (𝓝 (maxPartialSup f X ω)) ∧
        Tendsto (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) atTop (𝓝 (partialSup f X n ω)) := by
  classical
  obtain ⟨s, hs_mono, hs_cov⟩ :
      ∃ s : ℕ → Finset ι, Monotone s ∧ (⋃ m, (s m : Set ι)) = Set.univ := by
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨fun _ ↦ ∅, monotone_const, Set.eq_univ_of_forall isEmptyElim⟩
    | inr _ =>
      obtain ⟨e, he⟩ := exists_surjective_nat ι
      refine ⟨fun m ↦ (Finset.range (m + 1)).image e,
        fun _ _ h ↦ Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right h 1)),
        Set.eq_univ_of_forall fun j ↦ by
          obtain ⟨m, rfl⟩ := he j
          exact mem_iUnion.mpr ⟨m, Finset.mem_coe.mpr
            (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self m)))⟩⟩
  refine ⟨s, ?_⟩; intro Y
  have hcsup {g : ι → ℝ} (hg_nn : ∀ j, 0 ≤ g j) (hbg : BddAbove (range g)) :
      (∀ m, (⨆ j : s m, g j.val) ≤ ⨆ j : ι, g j) ∧ Monotone (fun m ↦ ⨆ j : s m, g j.val) ∧
        Tendsto (fun m ↦ ⨆ j : s m, g j.val) atTop (𝓝 (⨆ j : ι, g j)) := by
    have hb (m : ℕ) : BddAbove (range fun j : s m ↦ g j.val) :=
      hbg.imp fun C hC _ ⟨j, hj⟩ ↦ hj ▸ hC ⟨j.val, rfl⟩
    have hle (m : ℕ) : (⨆ j : s m, g j.val) ≤ ⨆ j : ι, g j :=
      Real.iSup_le (fun j ↦ le_ciSup hbg j.val) (Real.iSup_nonneg hg_nn)
    have hm : Monotone (fun m ↦ ⨆ j : s m, g j.val) := fun _ _ h₁₂ ↦ Real.iSup_le
      (fun j ↦ le_ciSup (hb _) ⟨j.val, hs_mono h₁₂ j.property⟩)
          (Real.iSup_nonneg fun j ↦ hg_nn j.val)
    refine ⟨hle, hm, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨0, fun m _ ↦ by
        have : IsEmpty (s m) := ⟨fun j ↦ isEmptyElim j.val⟩; simp [hε]⟩
    | inr _ =>
      obtain ⟨_, ⟨j₀, rfl⟩, hj₀⟩ := exists_lt_of_lt_csSup (range_nonempty g) (sub_lt_self _ hε)
      obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hs_cov.symm ▸ mem_univ j₀)
      refine ⟨m₀, fun m hm_ge ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle m))]
      have hj_le := (le_ciSup (hb m₀) ⟨j₀, Finset.mem_coe.mp hm₀⟩).trans (hm hm_ge)
      have : ⨆ j : ι, g j = sSup (range g) := rfl; linarith
  filter_upwards [ae_all_iff.mpr hbdd] with ω hω
  have hnorm_pref (m k : ℕ) : ‖∑ i : Fin n with i.val < k, Y m i ω‖ =
      ⨆ j : s m, |∑ i : Fin n with i.val < k, f j.val (X i ω)| := by
    rw [norm_pi_finset_eq_iSup_abs]
    exact congrArg iSup (funext fun j ↦ by simp [Y, Finset.sum_apply])
  have hpart (k : ℕ) := hcsup (fun _ ↦ abs_nonneg _) (by
    choose C hC using fun i : Fin n ↦ hω i
    exact ⟨∑ i : Fin n with i.val < k, C i, fun _ ⟨j, hj⟩ ↦ hj ▸
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨j, rfl⟩)⟩)
  have hfull : (∀ m, ‖∑ i : Fin n, Y m i ω‖ ≤ partialSup f X n ω) ∧
      Monotone (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) ∧
      Tendsto (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) atTop (𝓝 (partialSup f X n ω)) := by
    simp_rw [show ∀ m, ‖∑ i : Fin n, Y m i ω‖ = ‖∑ i : Fin n with i.val < n, Y m i ω‖ from
      fun m ↦ by rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt], hnorm_pref, partialSup_def]
    exact hpart n
  have hmax_le (m : ℕ) : maxPartialNorm (Y m) ω ≤ maxPartialSup f X ω :=
    maxPartialNorm_le_iff.mpr fun k hk ↦ (hnorm_pref m k).trans_le (((hpart k).1 m).trans (by
      rw [← partialSup_def f X k ω]; exact partialSup_le_maxPartialSup f X ω hk))
  refine ⟨hmax_le, hfull.1, fun m ↦ maxSingleNorm_le_iff.mpr ⟨maxSingleSup_nonneg f X ω, fun i ↦ by
      rw [norm_pi_finset_eq_iSup_abs]
      exact ((hcsup (fun _ ↦ abs_nonneg _) (hω i)).1 m).trans
        ((maxSingleSup_le_iff.mp le_rfl).2 i)⟩,
    fun _ _ h₁₂ ↦ maxPartialNorm_le_iff.mpr fun k hk ↦ le_trans (by
      rw [hnorm_pref, hnorm_pref]; exact (hpart k).2.1 h₁₂)
      (norm_sum_lt_le_maxPartialNorm (Y _) ω hk), hfull.2.1, ?_, hfull.2.2⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨k₀, hk₀, heq⟩ :=
    Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one fun k ↦ partialSup f X k ω
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp
    (by simpa [hnorm_pref, partialSup_def] using (hpart k₀).2.2) ε hε
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hge : ‖∑ i : Fin n with i.val < k₀, Y m i ω‖ ≤ maxPartialNorm (Y m) ω :=
    norm_sum_lt_le_maxPartialNorm (Y m) ω (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀))
  have h2 := hm₀ m hm; rw [Real.dist_eq, abs_lt] at h2; rw [hnorm_pref] at hge
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmax_le m)), maxPartialSup_def, heq,
    partialSup_def]; linarith [h2.1]

private lemma empirical_transfer_orlicz {α K : ℝ} {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hα0 : 0 < α) (hK_pos : 0 < K) {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|))
    (hmem : MemOrliczPsi α (maxSingleSup f X) μ)
    {G : Ω → ℝ} (hG_meas : AEStronglyMeasurable G μ) (hG_nn : ∀ ω, 0 ≤ G ω)
    (hG_le : ∀ᵐ ω ∂μ, G ω ≤ (n : ℝ) * maxSingleSup f X ω)
    (hGm : ∀ s : Finset ι, (Fin n → Ω → (s → ℝ)) → Ω → ℝ)
    (hGm_meas : ∀ s : Finset ι, ∀ Y : Fin n → Ω → (s → ℝ),
      (∀ i, AEMeasurable (Y i) μ) → AEStronglyMeasurable (hGm s Y) μ)
    (hGm_nn : ∀ s : Finset ι, ∀ Y : Fin n → Ω → (s → ℝ), ∀ ω, 0 ≤ hGm s Y ω)
    (hGm_mono : ∀ (s : ℕ → Finset ι) (Y : ∀ m, Fin n → Ω → (s m → ℝ)),
      (∀ᵐ ω ∂μ, (∀ m, maxPartialNorm (Y m) ω ≤ maxPartialSup f X ω) ∧
        (∀ m, ‖∑ i : Fin n, Y m i ω‖ ≤ partialSup f X n ω) ∧
        Monotone (fun m ↦ maxPartialNorm (Y m) ω) ∧ Monotone (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) ∧
        Tendsto (fun m ↦ maxPartialNorm (Y m) ω) atTop (𝓝 (maxPartialSup f X ω)) ∧
        Tendsto (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) atTop (𝓝 (partialSup f X n ω))) →
      ∀ᵐ ω ∂μ, (∀ m, hGm (s m) (Y m) ω ≤ G ω) ∧ Monotone (fun m ↦ hGm (s m) (Y m) ω) ∧
        Tendsto (fun m ↦ hGm (s m) (Y m) ω) atTop (𝓝 (G ω)))
    (hGm_orlicz : ∀ s : Finset ι, ∀ Y : Fin n → Ω → (s → ℝ),
      (∀ i, AEMeasurable (Y i) μ) → iIndepFun Y μ → MemOrliczPsi α (maxSingleNorm Y) μ →
      MemOrliczPsi α (hGm s Y) μ ∧
        psiOrliczNorm α (hGm s Y) μ ≤ K * (∫ ω, hGm s Y ω ∂μ + psiOrliczNorm α (maxSingleNorm Y) μ))
    (hind : iIndepFun X μ) :
    MemOrliczPsi α G μ ∧
      psiOrliczNorm α G μ ≤ K * (∫ ω, G ω ∂μ + psiOrliczNorm α (maxSingleSup f X) μ) := by
  obtain ⟨s, hae⟩ := exists_empirical_exhaustion (f := f) (X := X) hbdd
  have hG_int : Integrable G μ := ((hmem.integrable hα0 (aemeasurable_maxSingleSup hf
    hX).aestronglyMeasurable).const_mul (n : ℝ)).mono' hG_meas (hG_le.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (hG_nn ω)]; exact hω)
  let Y (m : ℕ) : Fin n → Ω → (s m → ℝ) := fun i ω j ↦ f j.val (X i ω)
  have hprop := hGm_mono s Y
    (hae.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
  have hφ (m : ℕ) : Measurable (fun (x : S) (j : s m) ↦ f j.val x) :=
    Measurable.of_eval fun j ↦ hf j.val
  have hY_ae (m : ℕ) (i : Fin n) : AEMeasurable (Y m i) μ := (hφ m).comp_aemeasurable (hX i)
  set B : ℝ := K * (∫ ω, G ω ∂μ + psiOrliczNorm α (maxSingleSup f X) μ)
  have hB_nn : 0 ≤ B :=
    mul_nonneg hK_pos.le (add_nonneg (integral_nonneg hG_nn) (psiOrliczNorm_nonneg _ _ _))
  have hen := eOrliczPsiNorm_le_of_monotone_tendsto hα0 hB_nn
    (fun m ↦ hGm_meas (s m) (Y m) (hY_ae m)) hG_meas
    (hprop.mono fun ω hω ↦ ⟨fun m ↦ hGm_nn (s m) (Y m) ω, hω.2.1, hω.2.2⟩) fun m ↦ by
      have hsing_le : ∀ᵐ ω ∂μ, |maxSingleNorm (Y m) ω| ≤ |maxSingleSup f X ω| :=
        hae.mono fun ω hω ↦ by
          rw [abs_of_nonneg (maxSingleNorm_nonneg _ ω), abs_of_nonneg (maxSingleSup_nonneg f X ω)]
          exact hω.2.2.1 m
      have hGm_int : Integrable (hGm (s m) (Y m)) μ := hG_int.mono' (hGm_meas (s m) (Y m) (hY_ae m))
        (hprop.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (hGm_nn (s m) (Y m) ω)]; exact hω.1 m)
      have ⟨hmem_m, hnorm_m⟩ := hGm_orlicz (s m) (Y m) (hY_ae m)
        (hind.comp (fun (_ : Fin n) (x : S) (j : s m) ↦ f j.val x) fun _ ↦ hφ m)
        (ne_top_of_le_ne_top hmem (eOrliczPsiNorm_mono_ae hα0 hsing_le))
      rw [← ENNReal.ofReal_toReal hmem_m]
      exact ENNReal.ofReal_le_ofReal (hnorm_m.trans (mul_le_mul_of_nonneg_left (add_le_add
        (integral_mono_ae hGm_int hG_int (hprop.mono fun _ hω ↦ hω.1 m))
        (psiOrliczNorm_mono_ae hα0 hmem hsing_le)) hK_pos.le))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hen, ENNReal.toReal_le_of_le_ofReal hB_nn hen⟩

/-- **Ledoux–Talagrand $\psi_\alpha$ Inequality for Maximal Empirical Partial-Sum Suprema**:
for every $\alpha \in (0, 1]$, there exists $K_\alpha > 0$ depending only on $\alpha$ such that for
any mutually independent a.e.-measurable observations $X : \mathrm{Fin}\,n \to \Omega \to S$ and any
countable class $f : \iota \to S \to \mathbb{R}$ of measurable functions with a.e.-bounded
coordinate envelopes and $\max_{i < n} \sup_{j \in \iota} |f_j(X_i)| \in L^{\psi_\alpha}(\mu)$,
`maxPartialSup f X` belongs to $L^{\psi_\alpha}(\mu)$ with
$\|\mathrm{maxPartialSup}\,f\,X\|_{\psi_\alpha} \le
K_\alpha (\int \mathrm{maxPartialSup}\,f\,X\,\mathrm{d}\mu +
\|\mathrm{maxSingleSup}\,f\,X\|_{\psi_\alpha})$. -/
theorem exists_psiOrliczNorm_maxPartialSup_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace S]
        {μ : Measure Ω} {f : ι → S → ℝ}, (∀ j, Measurable (f j)) →
        ∀ {X : Fin n → Ω → S}, (∀ i, AEMeasurable (X i) μ) → iIndepFun X μ →
        (∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) →
        MemOrliczPsi α (maxSingleSup f X) μ →
        MemOrliczPsi α (maxPartialSup f X) μ ∧
          psiOrliczNorm α (maxPartialSup f X) μ ≤
            K * (∫ ω, maxPartialSup f X ω ∂μ + psiOrliczNorm α (maxSingleSup f X) μ) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_psiOrliczNorm_maxPartialNorm_le hα0 hα1
  refine ⟨K, hK_pos, fun {n ι Ω S} _ _ _ {μ f} hf {X} hX hind hbdd hmem ↦ ?_⟩
  have := hind.isProbabilityMeasure
  exact empirical_transfer_orlicz hα0 hK_pos hf hX hbdd hmem
    (aemeasurable_maxPartialSup hf hX).aestronglyMeasurable (maxPartialSup_nonneg f X)
    ((ae_all_iff.mpr hbdd).mono fun _ hω ↦ maxPartialSup_le_mul_maxSingleSup hω)
    (fun _ Y ↦ maxPartialNorm Y)
    (fun _ _ hY ↦ (aemeasurable_maxPartialNorm hY).aestronglyMeasurable)
    (fun _ ↦ maxPartialNorm_nonneg)
    (fun _ _ hae ↦ hae.mono fun _ hω ↦ ⟨hω.1, hω.2.2.1, hω.2.2.2.2.1⟩)
    (fun _ _ hY hYi hm ↦ hK hY hYi hm) hind

/-- **Ledoux–Talagrand $\psi_\alpha$ Inequality for Countable Empirical Suprema**: for every
$\alpha \in (0, 1]$, there exists $K_\alpha > 0$ depending only on $\alpha$ such that for any
mutually independent a.e.-measurable observations $X : \mathrm{Fin}\,n \to \Omega \to S$ and any
countable class $f : \iota \to S \to \mathbb{R}$ of measurable functions with a.e.-bounded
coordinate envelopes and `MemOrliczPsi α (maxSingleSup f X) μ` (without any centering hypothesis),
`partialSup f X n` belongs to $L^{\psi_\alpha}(\mu)$ with
$\|\mathrm{partialSup}\,f\,X\,n\|_{\psi_\alpha} \le
K_\alpha (\int \mathrm{partialSup}\,f\,X\,n\,\mathrm{d}\mu +
\|\mathrm{maxSingleSup}\,f\,X\|_{\psi_\alpha})$. -/
theorem exists_psiOrliczNorm_partialSup_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace S]
        {μ : Measure Ω} {f : ι → S → ℝ}, (∀ j, Measurable (f j)) →
        ∀ {X : Fin n → Ω → S}, (∀ i, AEMeasurable (X i) μ) → iIndepFun X μ →
        (∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) →
        MemOrliczPsi α (maxSingleSup f X) μ →
        MemOrliczPsi α (partialSup f X n) μ ∧
          psiOrliczNorm α (partialSup f X n) μ ≤
            K * (∫ ω, partialSup f X n ω ∂μ + psiOrliczNorm α (maxSingleSup f X) μ) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_psiOrliczNorm_norm_sum_le hα0 hα1
  refine ⟨K, hK_pos, fun {n ι Ω S} _ _ _ {μ f} hf {X} hX hind hbdd hmem ↦ ?_⟩
  have := hind.isProbabilityMeasure
  exact empirical_transfer_orlicz hα0 hK_pos hf hX hbdd hmem
    (aemeasurable_partialSup hf hX n).aestronglyMeasurable (partialSup_nonneg f X n)
    ((ae_all_iff.mpr hbdd).mono fun ω hω ↦
      (partialSup_le_maxPartialSup f X ω le_rfl).trans (maxPartialSup_le_mul_maxSingleSup hω))
    (fun _ Y ω ↦ ‖∑ i : Fin n, Y i ω‖)
    (fun _ _ hY ↦ (continuous_norm.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hY i)).aestronglyMeasurable)
    (fun _ _ _ ↦ norm_nonneg _)
    (fun _ _ hae ↦ hae.mono fun _ hω ↦ ⟨hω.2.1, hω.2.2.2.1, hω.2.2.2.2.2⟩)
    (fun _ _ hY hYi hm ↦ hK hY hYi hm) hind

/-- Direct supremum-notation formulation of **Ledoux–Talagrand's $\psi_\alpha$ Inequality**
for countable empirical processes: for every $\alpha \in (0, 1]$, there exists $K_\alpha > 0$ such
that for independent a.e.-measurable $X : \mathrm{Fin}\,n \to \Omega \to S$ and a countable family
$f : \iota \to S \to \mathbb{R}$ of measurable functions with a.e.-bounded coordinate envelopes and
$\sup_{i < n} \sup_{j \in \iota} |f_j(X_i)| \in L^{\psi_\alpha}(\mu)$,
$Z(\omega) = \sup_{j \in \iota} |\sum_{i < n} f_j(X_i(\omega))|$ satisfies $Z \in L^{\psi_\alpha}$
and $\|Z\|_{\psi_\alpha} \le K_\alpha (\int Z\,\mathrm{d}\mu +
\|\sup_{i < n} \sup_{j \in \iota} |f_j(X_i)|\|_{\psi_\alpha})$. -/
theorem exists_psiOrliczNorm_iSup_abs_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {ι Ω S : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace S]
        {μ : Measure Ω} {f : ι → S → ℝ}, (∀ j, Measurable (f j)) →
        ∀ {X : Fin n → Ω → S}, (∀ i, AEMeasurable (X i) μ) → iIndepFun X μ →
        (∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) →
        MemOrliczPsi α (fun ω ↦ ⨆ i : Fin n, ⨆ j : ι, |f j (X i ω)|) μ →
        MemOrliczPsi α (fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|) μ ∧
          psiOrliczNorm α (fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|) μ ≤
            K * ((∫ ω, (⨆ j : ι, |∑ i : Fin n, f j (X i ω)|) ∂μ) +
              psiOrliczNorm α (fun ω ↦ ⨆ i : Fin n, ⨆ j : ι, |f j (X i ω)|) μ) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_psiOrliczNorm_partialSup_le hα0 hα1
  refine ⟨K, hK_pos, fun {n ι Ω S} _ _ _ {μ f} hf {X} hX hind hbdd hmem ↦ ?_⟩
  have hZ : (fun ω ↦ ⨆ j : ι, |∑ i : Fin n, f j (X i ω)|) = partialSup f X n :=
    funext fun ω ↦ (partialSup_eq_iSup_abs_sum f X ω).symm
  have hM : (fun ω ↦ ⨆ i : Fin n, ⨆ j : ι, |f j (X i ω)|) = maxSingleSup f X :=
    funext fun ω ↦ (maxSingleSup_eq_iSup_iSup_abs f X ω).symm
  rw [hM] at hmem ⊢; rw [hZ]; exact hK hf hX hind hbdd hmem

end TalagrandOrliczEmpirical

/-! ### Nontrivial Rademacher witness -/

section Witnesses

open TauCeti.Probability

/-- **Nontrivial Rademacher witness** for Ledoux–Talagrand's $\psi_\alpha$ inequalities: on the
product space $(\mathrm{Fin}\,2 \to \mathbb{R}, \mu_{\mathrm{Rad}}^{\otimes 2})$ with coordinate
projections $X_i(\omega) = \omega_i$ and the two-function class $f = (\mathrm{id}, -\mathrm{id})$,
all hypotheses of both the vector-sum and empirical-supremum theorems hold for every
$\alpha \in (0, 1]$, and the resulting $\psi_\alpha$ norms are strictly positive. -/
theorem exists_nontrivial_talagrandOrlicz_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin 2 → Ω → ℝ) (f : Fin 2 → ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ j, Measurable (f j)) ∧
      (∀ i, ∀ᵐ ω ∂μ, BddAbove (range fun j : Fin 2 ↦ |f j (X i ω)|)) ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        MemOrliczPsi α (maxSingleNorm X) μ ∧ MemOrliczPsi α (maxSingleSup f X) μ ∧
        0 < psiOrliczNorm α (fun ω ↦ ‖∑ i : Fin 2, X i ω‖) μ ∧
        0 < psiOrliczNorm α (partialSup f X 2) μ := by
  let μ := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
  let X (i : Fin 2) (ω : Fin 2 → ℝ) : ℝ := ω i
  let f : Fin 2 → ℝ → ℝ := ![id, fun x ↦ -x]
  have hX_meas (i : Fin 2) : Measurable (X i) := measurable_pi_apply i
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hsupp : ∀ᵐ ω ∂μ, ∀ i : Fin 2, ω i = 1 ∨ ω i = -1 := ae_all_iff.mpr fun i ↦
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).map_eq)
  have hM_ae : maxSingleNorm X =ᵐ[μ] fun _ ↦ (1 : ℝ) := hsupp.mono fun ω hω ↦ le_antisymm
    (maxSingleNorm_le_iff.mpr ⟨zero_le_one, fun i ↦ by rcases hω i with h | h <;> simp [X, h]⟩)
    ((le_maxSingleNorm_iff zero_lt_one).mpr ⟨0, by rcases hω 0 with h | h <;> simp [X, h]⟩)
  have hMS_ae : maxSingleSup f X =ᵐ[μ] fun _ ↦ (1 : ℝ) := hsupp.mono fun ω hω ↦ by
    have h1 (i : Fin 2) : (⨆ j : Fin 2, |f j (X i ω)|) = 1 := by
      simp [show ∀ j : Fin 2, |f j (X i ω)| = 1 from fun j ↦ by
        fin_cases j <;> rcases hω i with h | h <;> simp [f, X, h]]
    rw [maxSingleSup_eq_iSup_iSup_abs]; simp [h1]
  have hpart_eq : partialSup f X 2 = fun ω ↦ ‖∑ i : Fin 2, X i ω‖ := funext fun ω ↦ by
    rw [partialSup_eq_iSup_abs_sum, show (fun j : Fin 2 ↦ |∑ i : Fin 2, f j (X i ω)|) =
      fun _ ↦ ‖∑ i : Fin 2, X i ω‖ from funext fun j ↦ by
        fin_cases j
        · simp [f, Real.norm_eq_abs]
        · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Finset.sum_neg_distrib, abs_neg, Real.norm_eq_abs]]; simp
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, μ, inferInstance, X, f, hX_meas, hind,
    fun j ↦ by fin_cases j; exacts [measurable_id, continuous_neg.measurable],
    fun _ ↦ Eventually.of_forall fun _ ↦ (Set.finite_range _).bddAbove, fun α hα0 hα1 ↦ ?_⟩
  have hmem_one {g : (Fin 2 → ℝ) → ℝ} (hg : g =ᵐ[μ] fun _ ↦ (1 : ℝ)) : MemOrliczPsi α g μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hg, eOrliczPsiNorm_const hα0]
    exact ENNReal.ofReal_ne_top
  obtain ⟨_, _, hsum_fn⟩ := exists_psiOrliczNorm_norm_sum_le hα0 hα1
  have hsum_mem := (hsum_fn (fun i ↦ (hX_meas i).aemeasurable) hind (hmem_one hM_ae)).1
  have hsum_pos : 0 < psiOrliczNorm α (fun ω ↦ ‖∑ i : Fin 2, X i ω‖) μ :=
    lt_of_le_of_ne (psiOrliczNorm_nonneg _ _ _) fun h0 ↦ by
      have hae0 : (fun ω ↦ ‖∑ i : Fin 2, X i ω‖) =ᵐ[μ] 0 :=
        (eOrliczPsiNorm_eq_zero_iff hα0 (continuous_norm.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦ hX_meas i)).aestronglyMeasurable).mp
          ((ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right hsum_mem)
      have hhalf : μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} = 1 / 2 :=
        exists_rademacher_levy_tight.2.2.2.2.2
      have hnull : μ {ω | (1 : ℝ) ≤ ‖∑ i : Fin 2, X i ω‖} = 0 :=
        measure_mono_null (t := {ω | ‖∑ i : Fin 2, X i ω‖ ≠ 0})
          (fun ω hω h0' ↦ by simp only [Set.mem_ofPred_eq, h0'] at hω; linarith) (ae_iff.mp hae0)
      rw [measureReal_def, hnull, ENNReal.toReal_zero] at hhalf; norm_num at hhalf
  exact ⟨hmem_one hM_ae, hmem_one hMS_ae, hsum_pos, by rwa [hpart_eq]⟩
end Witnesses
end ProbabilityTheory
