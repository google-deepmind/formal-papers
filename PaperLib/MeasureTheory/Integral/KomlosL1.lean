module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import PaperLib.MeasureTheory.Integral.Komlos

/-!
# Vitali's $L^1$ Convergence Theorem, Truncation Compactness, and Finite Conditional Expectations

Develops Vitali's $L^1(\mu)$ almost-everywhere integral convergence theorem, exponential-moment
uniform integrability of positive parts, two-sided symmetric truncation operators with quadratic
layer-cake bounds, diagonal weak-$L^2$ and pointwise almost-everywhere subsequence extraction for
truncations of $L^1$-bounded sequences, and the explicit fiber-average formula for conditional
expectations with respect to finite measurable partitions.

## Main declarations

- `MeasureTheory.tendsto_integral_of_uniformIntegrable_tendsto_ae`: Vitali convergence theorem
  for $L^1(\mu)$ uniformly integrable, almost-everywhere convergent sequences on finite measure
  spaces.
- `MeasureTheory.uniformIntegrable_posPart_of_exp_integral_le`: uniform exponential-moment bounds
  imply $L^1(\mu)$ uniform integrability of positive parts.
- `MeasureTheory.trunc`: two-sided symmetric truncation of real numbers to $[-s, s]$.
- `MeasureTheory.integrable_trunc`, `MeasureTheory.memLp_trunc`,
  `MeasureTheory.sq_trunc_le_sum_Ico`: integrability, $L^2(\mu)$-membership, and quadratic
  layer-cake bounds for truncations.
- `MeasureTheory.exists_trunc_limit_of_weak_subseq`: diagonal extraction of a subsequence whose
  level-$s$ truncations converge weakly in $L^2(\mu)$ to limits $g_s$ that converge $\mu$-almost
  everywhere and dominatedly to an integrable function $g$.
- `MeasureTheory.condExp_comap_fintype_ae_eq`: explicit almost-everywhere formula for conditional
  expectation given a finite-valued measurable map.

## References

* Jan Fischer, Jobst Ziebell, *Tikhonov Well-Posedness and Differentiability on Asymmetrically
  Normed Spaces*, arXiv:2504.00675 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Vitali convergence and exponential-moment uniform integrability -/

section VitaliAndExpUI

/-- **Vitali's convergence theorem** for $L^1(\mu)$ almost-everywhere convergence on a finite
measure space: if $(f_n)$ is uniformly integrable in $L^1(\mu)$ and converges $\mu$-almost
everywhere to $g$, then $g$ is $\mu$-integrable and $\int f_n \, d\mu \to \int g \, d\mu$. -/
theorem tendsto_integral_of_uniformIntegrable_tendsto_ae
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Ω → E} {g : Ω → E}
    (hui : UniformIntegrable f 1 μ)
    (hfg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Integrable g μ ∧ Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hf : ∀ n, AEStronglyMeasurable (f n) μ := hui.aestronglyMeasurable
  have hg_asm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hfg
  have hg_elp : eLpNorm g 1 μ ≤ ⨆ n, eLpNorm (f n) 1 μ :=
    Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall fun n ↦ le_iSup (fun m ↦ eLpNorm (f m) 1 μ) n) hf hg_asm hfg
  have hg_mem : MemLp g 1 μ :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr (hg_elp.trans_lt hui.iSup_eLpNorm_lt)
  have hg_int : Integrable g μ := memLp_one_iff_integrable.mp hg_mem
  have hLp : Tendsto (fun n ↦ eLpNorm (f n - g) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf hg_mem hui.unifIntegrable hfg
  have hfi : ∀ᶠ n in atTop, Integrable (f n) μ :=
    Eventually.of_forall fun n ↦ memLp_one_iff_integrable.mp (hui.memLp one_ne_zero n)
  exact ⟨hg_int, tendsto_integral_of_L1' g hfi hLp⟩

private lemma real_le_four_div_mul_exp {R u : ℝ} (hR : 0 < R) (hRu : R ≤ u) :
    u ≤ (4 / R) * Real.exp u := by
  have hu0 : 0 ≤ u := le_trans hR.le hRu
  have hexp_half : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp_half 2
  have hexp_sq : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h4 : u ^ 2 ≤ 4 * Real.exp u := by linarith [hsq, hexp_sq]
  have hRu2 : R * u ≤ u ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hRu hu0
  have hR_le : R * u ≤ 4 * Real.exp u := le_trans hRu2 h4
  calc u = R⁻¹ * (R * u) := by field_simp
    _ ≤ R⁻¹ * (4 * Real.exp u) := mul_le_mul_of_nonneg_left hR_le (by positivity)
    _ = (4 / R) * Real.exp u := by ring

/-- **Exponential-moment uniform integrability**: on a finite measure space, a uniform bound on the
integrals of $\exp(\max(f_i, 0))$ implies that the positive parts $\omega \mapsto \max(f_i(\omega),
0)$ are uniformly integrable in $L^1(\mu)$. -/
theorem uniformIntegrable_posPart_of_exp_integral_le
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ι → Ω → ℝ} {C : ℝ}
    (hint : ∀ i, Integrable (fun ω ↦ Real.exp (max (f i ω) 0)) μ)
    (hC : ∀ i, ∫ ω, Real.exp (max (f i ω) 0) ∂μ ≤ C) :
    UniformIntegrable (fun i ω ↦ max (f i ω) 0) 1 μ := by
  by_cases hι : IsEmpty ι
  · exact ⟨unifIntegrable_of_isEmpty, by simp⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨i₀⟩ := hι
  have hC0 : 0 ≤ C :=
    le_trans (integral_nonneg fun ω ↦ (Real.exp_pos _).le) (hC i₀)
  have hpos_asm : ∀ i, AEStronglyMeasurable (fun ω ↦ max (f i ω) 0) μ := by
    intro i
    have heq : (fun ω ↦ max (f i ω) 0) = fun ω ↦ Real.log (Real.exp (max (f i ω) 0)) := by
      ext ω
      exact (Real.log_exp _).symm
    rw [heq]
    exact (Real.measurable_log.comp_aemeasurable
      (hint i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hpos_int : ∀ i, Integrable (fun ω ↦ max (f i ω) 0) μ := by
    intro i
    refine (hint i).mono' (hpos_asm i) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    linarith [Real.add_one_le_exp (max (f i ω) 0)]
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hpos_asm fun ε hε ↦ ?_
  by_cases hε_top : ε = ⊤
  · subst hε_top
    exact ⟨0, fun _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let R : ℝ≥0 := ⟨4 * (C + 1) / ε.toReal, by positivity⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    change 0 < 4 * (C + 1) / ε.toReal
    positivity
  refine ⟨R, fun i ↦ ?_⟩
  let s : Set Ω := {ω | R ≤ ‖max (f i ω) 0‖₊}
  have hs_meas : NullMeasurableSet s μ :=
    nullMeasurableSet_le aemeasurable_const (hpos_asm i).nnNorm.aemeasurable
  have hind_int : Integrable (s.indicator fun ω ↦ max (f i ω) 0) μ :=
    (hpos_int i).indicator₀ hs_meas
  rw [eLpNorm_one_eq_lintegral_eNorm hind_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hind_int, ← ENNReal.ofReal_toReal hε_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnorm_eq : (fun ω ↦ ‖s.indicator (fun ω' ↦ max (f i ω') 0) ω‖) =
      s.indicator (fun ω ↦ max (f i ω) 0) := by
    ext ω
    by_cases hω : ω ∈ s
    · simp [hω, Real.norm_of_nonneg (le_max_right _ _)]
    · simp [hω]
  rw [hnorm_eq]
  have hpt : ∀ ω, s.indicator (fun ω' ↦ max (f i ω') 0) ω ≤
      (4 / (R : ℝ)) * Real.exp (max (f i ω) 0) := by
    intro ω
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      have hRu : (R : ℝ) ≤ max (f i ω) 0 := by
        have h' : (R : ℝ) ≤ (‖max (f i ω) 0‖₊ : ℝ) := NNReal.coe_le_coe.mpr hω
        simpa [Real.norm_of_nonneg (le_max_right _ _)] using h'
      exact real_le_four_div_mul_exp hR_pos hRu
    · rw [Set.indicator_of_notMem hω]
      positivity
  calc ∫ ω, s.indicator (fun ω' ↦ max (f i ω') 0) ω ∂μ
      ≤ ∫ ω, (4 / (R : ℝ)) * Real.exp (max (f i ω) 0) ∂μ :=
        integral_mono hind_int ((hint i).const_mul _) hpt
    _ = (4 / (R : ℝ)) * ∫ ω, Real.exp (max (f i ω) 0) ∂μ := integral_const_mul _ _
    _ ≤ (4 / (R : ℝ)) * C := mul_le_mul_of_nonneg_left (hC i) (by positivity)
    _ ≤ (4 / (R : ℝ)) * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε.toReal := by
        change 4 / (4 * (C + 1) / ε.toReal) * (C + 1) = ε.toReal
        have hC1 : C + 1 ≠ 0 := by linarith
        field_simp

end VitaliAndExpUI

/-! ### 2. Truncation operators and quadratic layer-cake bounds -/

section Truncation

/-- Two-sided symmetric truncation of $x \in \mathbb{R}$ to $[-s, s]$ for $s \in \mathbb{N}$. -/
@[expose] def trunc (s : ℕ) (x : ℝ) : ℝ := max (-(s : ℝ)) (min x (s : ℝ))

theorem trunc_def : trunc = fun (s : ℕ) (x : ℝ) ↦ max (-(s : ℝ)) (min x (s : ℝ)) := rfl

@[simp] theorem trunc_apply (s : ℕ) (x : ℝ) : trunc s x = max (-(s : ℝ)) (min x (s : ℝ)) := rfl

theorem trunc_zero (x : ℝ) : trunc 0 x = 0 := by
  simp [trunc]

/-- The level-$s$ truncation of any real number is bounded in absolute value by $s$. -/
theorem abs_trunc_le (s : ℕ) (x : ℝ) : |trunc s x| ≤ s := by
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) s]) (min_le_right _ _)⟩

/-- Truncation is contractive in absolute value: $|\mathrm{trunc}_s(x)| \le |x|$. -/
theorem abs_trunc_le_abs (s : ℕ) (x : ℝ) : |trunc s x| ≤ |x| := by
  rw [abs_le]
  constructor
  · exact le_max_of_le_right
      (le_min (neg_abs_le x) (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) s]))
  · exact max_le (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) s])
      (le_trans (min_le_left _ _) (le_abs_self x))

/-- Truncation fixes all real numbers with $|x| \le s$. -/
theorem trunc_eq_of_abs_le {s : ℕ} {x : ℝ} (hx : |x| ≤ s) : trunc s x = x := by
  rw [abs_le] at hx
  simp only [trunc, min_eq_left hx.2, max_eq_right hx.1]

/-- For each $s \in \mathbb{N}$, the truncation map $\mathrm{trunc}_s \colon \mathbb{R} \to
\mathbb{R}$ is Borel measurable. -/
theorem measurable_trunc (s : ℕ) : Measurable (trunc s) :=
  measurable_const.max (measurable_id.min measurable_const)

private lemma abs_trunc_succ_sub_le (s : ℕ) (x : ℝ) :
    |trunc (s + 1) x - trunc s x| ≤ if (s : ℝ) < |x| then 1 else 0 := by
  split_ifs with hlt
  · rw [abs_le]
    by_cases hx : 0 ≤ x
    · have hsx : (s : ℝ) < x := by simpa [abs_of_nonneg hx] using hlt
      have hts : trunc s x = s := by
        simp only [trunc, min_eq_right hsx.le]
        exact max_eq_right (by linarith)
      have hts1 : trunc (s + 1) x = min x (s + 1 : ℕ) := by
        simp only [trunc]
        exact max_eq_right (le_min (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (s + 1)]))
      rw [hts, hts1]
      constructor
      · linarith [le_min hsx.le (by exact_mod_cast Nat.le_succ s : (s : ℝ) ≤ (s + 1 : ℕ))]
      · have hmin : min x (s + 1 : ℕ) ≤ (s : ℝ) + 1 :=
          le_trans (min_le_right _ _) (by push_cast; rfl)
        linarith
    · push Not at hx
      have hsx : x < -(s : ℝ) := by
        have h : (s : ℝ) < -x := by simpa [abs_of_neg hx] using hlt
        linarith
      have hts : trunc s x = -(s : ℝ) := by
        have hmin : min x (s : ℝ) = x := min_eq_left (by linarith)
        simp only [trunc, hmin]
        exact max_eq_left hsx.le
      have hmin1 : min x ((s + 1 : ℕ) : ℝ) = x := min_eq_left (by push_cast; linarith)
      have hts1 : trunc (s + 1) x = max (-((s + 1 : ℕ) : ℝ)) x := by
        simp only [trunc, hmin1]
      rw [hts, hts1]
      constructor
      · have : -((s + 1 : ℕ) : ℝ) ≤ max (-((s + 1 : ℕ) : ℝ)) x := le_max_left _ _
        push_cast at this ⊢
        linarith
      · have : max (-((s + 1 : ℕ) : ℝ)) x ≤ -(s : ℝ) :=
          max_le (by push_cast; linarith) hsx.le
        linarith
  · push Not at hlt
    have heq1 : trunc (s + 1) x = x :=
      trunc_eq_of_abs_le (le_trans hlt (by exact_mod_cast Nat.le_succ s))
    have heq0 : trunc s x = x := trunc_eq_of_abs_le hlt
    rw [heq1, heq0, sub_self, abs_zero]

private lemma sum_Ico_tail_indicator_le (K : ℕ) (x : ℝ) :
    ∑ s ∈ Finset.Ico 1 K, (if (s : ℝ) < |x| then (1 : ℝ) else 0) ≤ |x| := by
  let S : Finset ℕ := (Finset.Ico 1 K).filter (fun s ↦ (s : ℝ) < |x|)
  have hsum : ∑ s ∈ Finset.Ico 1 K, (if (s : ℝ) < |x| then (1 : ℝ) else 0) = (S.card : ℝ) := by
    simp [S]
  rw [hsum]
  have hsub : S ⊆ Finset.Ico 1 (Nat.floor |x| + 1) := by
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
    exact ⟨hs.1.1, Nat.lt_succ_of_le (Nat.le_floor hs.2.le)⟩
  calc (S.card : ℝ) ≤ ((Finset.Ico 1 (Nat.floor |x| + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (Nat.floor |x| : ℝ) := by
        rw [Nat.card_Ico, Nat.add_sub_cancel]
    _ ≤ |x| := Nat.floor_le (abs_nonneg x)

private lemma sum_Ico_two_mul_add_one (m : ℕ) (hm : 1 ≤ m) :
    1 + ∑ s ∈ Finset.Ico 1 m, (2 * (s : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ← add_assoc, ih]
    push_cast
    ring

/-- **Quadratic layer-cake bound for truncations**: for every $j \in \mathbb{N}$ and
$x \in \mathbb{R}$,
$\mathrm{trunc}_j(x)^2 \le \mathbf{1}_{j \ne 0} + \sum_{s=1}^{j-1} (2s + 1)\mathbf{1}_{|x| > s}$. -/
theorem sq_trunc_le_sum_Ico (j : ℕ) (x : ℝ) :
    (trunc j x) ^ 2 ≤ (if j = 0 then (0 : ℝ) else 1) +
      ∑ s ∈ Finset.Ico 1 j, (2 * (s : ℝ) + 1) * (if (s : ℝ) < |x| then 1 else 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · simp only [hj.ne', ↓reduceIte]
    let m : ℕ := min j (Nat.ceil |x|)
    have hsq_m : (trunc j x) ^ 2 ≤ (m : ℝ) ^ 2 := by
      by_cases hle : |x| ≤ j
      · have hm_eq : m = Nat.ceil |x| := min_eq_right (Nat.ceil_le.mpr hle)
        rw [hm_eq]
        have h1 : |trunc j x| ≤ (Nat.ceil |x| : ℝ) :=
          le_trans (abs_trunc_le_abs j x) (Nat.le_ceil |x|)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      · push Not at hle
        have hm_eq : m = j := min_eq_left (Nat.le_of_lt (Nat.lt_ceil.mpr hle))
        rw [hm_eq]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_trunc_le j x) 2
    refine le_trans hsq_m ?_
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · rw [hm0]
      norm_num
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun s _ ↦ by positivity)
    · rw [← sum_Ico_two_mul_add_one m hm1]
      gcongr
      have hsub : Finset.Ico 1 m ⊆ Finset.Ico 1 j := Finset.Ico_subset_Ico_right (min_le_left _ _)
      calc ∑ s ∈ Finset.Ico 1 m, (2 * (s : ℝ) + 1)
          = ∑ s ∈ Finset.Ico 1 m, (2 * (s : ℝ) + 1) * (if (s : ℝ) < |x| then 1 else 0) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hsm : s < m := (Finset.mem_Ico.mp hs).2
            have hsx : (s : ℝ) < |x| := Nat.lt_ceil.mp (lt_of_lt_of_le hsm (min_le_right _ _))
            simp [hsx]
        _ ≤ ∑ s ∈ Finset.Ico 1 j, (2 * (s : ℝ) + 1) * (if (s : ℝ) < |x| then 1 else 0) := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by positivity

/-- On a finite measure space, the level-$s$ truncation $\omega \mapsto \mathrm{trunc}_s(h(\omega))$
of any measurable function $h \colon \Omega \to \mathbb{R}$ belongs to $L^2(\mu)$. -/
theorem memLp_trunc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : ℕ) {h : Ω → ℝ} (hh : Measurable h) :
    MemLp (fun ω ↦ trunc s (h ω)) 2 μ :=
  MemLp.of_bound ((measurable_trunc s).comp hh).aestronglyMeasurable (s : ℝ)
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_trunc_le s (h ω))

/-- On a finite measure space, the level-$s$ truncation $\omega \mapsto \mathrm{trunc}_s(h(\omega))$
of any measurable function $h \colon \Omega \to \mathbb{R}$ is $\mu$-integrable. -/
theorem integrable_trunc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : ℕ) {h : Ω → ℝ} (hh : Measurable h) :
    Integrable (fun ω ↦ trunc s (h ω)) μ :=
  memLp_one_iff_integrable.mp ((memLp_trunc μ s hh).mono_exponent one_le_two)

end Truncation

/-! ### 3. Diagonal weak $L^2$ extraction and $L^1$/a.e. limit of truncations -/

section DiagonalTrunc

private lemma exists_diag_weak_trunc_subseq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} (hf' : ∀ n, Measurable (f' n)) (hf'_int : ∀ n, Integrable (f' n) μ)
    {M : ℝ} (hM : ∀ n, ∫ ω, |f' n ω| ∂μ ≤ M) :
    ∃ (φ₀ : ℕ → ℕ) (gLp : ℕ → Lp ℝ 2 μ) (F : ℕ → ℝ),
      StrictMono φ₀ ∧ (∀ s, 0 ≤ F s) ∧ (∀ K, ∑ s ∈ Finset.Ico 1 K, F s ≤ M) ∧
        (∀ (s : ℕ) (y : Lp ℝ 2 μ),
          Tendsto (fun k ↦ ⟪y, (memLp_trunc μ s (hf' (φ₀ k))).toLp
            (fun ω ↦ trunc s (f' (φ₀ k) ω))⟫_ℝ) atTop (𝓝 ⟪y, gLp s⟫_ℝ)) ∧
        (∀ s : ℕ, Tendsto (fun k ↦ μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|}) atTop (𝓝 (F s))) := by
  have hstep : ∀ (s : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (σ : ℕ → ℕ) (gs : Lp ℝ 2 μ) (Fs : ℝ), StrictMono σ ∧ 0 ≤ Fs ∧
        (∀ y : Lp ℝ 2 μ,
          Tendsto (fun k ↦ ⟪y, (memLp_trunc μ s (hf' (τ (σ k)))).toLp
            (fun ω ↦ trunc s (f' (τ (σ k)) ω))⟫_ℝ) atTop (𝓝 ⟪y, gs⟫_ℝ)) ∧
        Tendsto (fun k ↦ μ.real {ω | (s : ℝ) < |f' (τ (σ k)) ω|}) atTop (𝓝 Fs) := by
    intro s τ _
    let C : ℝ := (s : ℝ) * Real.sqrt (μ.real Set.univ)
    have hx_norm : ∀ k, ‖(memLp_trunc μ s (hf' (τ k))).toLp
        (fun ω ↦ trunc s (f' (τ k) ω))‖ ≤ C := by
      intro k
      rw [Lp.norm_toLp (fun ω ↦ trunc s (f' (τ k) ω)) (memLp_trunc μ s (hf' (τ k)))]
      have hle : eLpNorm (fun ω ↦ trunc s (f' (τ k) ω)) 2 μ ≤
          μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (s : ℝ) :=
        eLpNorm_le_of_ae_bound ((measurable_trunc s).comp (hf' (τ k))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            simpa [Real.norm_eq_abs] using abs_trunc_le s (f' (τ k) ω))
      have htoReal : (μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (s : ℝ)).toReal = C := by
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        dsimp only [C]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg s),
          ← ENNReal.toReal_rpow, h2, ← measureReal_def, Real.sqrt_eq_rpow,
          one_div, mul_comm]
      rw [← htoReal]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (measure_ne_top _ _)) ENNReal.ofReal_ne_top) hle
    obtain ⟨gs, σ₁, _, hσ₁, hweak⟩ := exists_weak_tendsto_subseq_of_norm_le hx_norm
    have hbdd : ∀ k : ℕ, μ.real {ω | (s : ℝ) < |f' (τ (σ₁ k)) ω|} ∈ Icc 0 (μ.real Set.univ) :=
      fun k ↦ ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
    obtain ⟨Fs, hFs_mem, σ₂, hσ₂, hlim⟩ := isCompact_Icc.tendsto_subseq hbdd
    refine ⟨σ₁ ∘ σ₂, gs, Fs, hσ₁.comp hσ₂, hFs_mem.1, fun y ↦ ?_, hlim⟩
    exact (hweak y).comp hσ₂.tendsto_atTop
  choose σ gs Fs hσ_mono hFs_nonneg hσ_weak hσ_lim using
    fun (p : Σ _ : ℕ, {τ : ℕ → ℕ // StrictMono τ}) ↦ hstep p.1 p.2.val p.2.property
  let chain : ℕ → {τ : ℕ → ℕ // StrictMono τ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun s prev ↦
      ⟨prev.val ∘ σ ⟨s, prev⟩, prev.property.comp (hσ_mono ⟨s, prev⟩)⟩
  have hchain_succ : ∀ s k, (chain (s + 1)).val k = (chain s).val (σ ⟨s, chain s⟩ k) :=
    fun _ _ ↦ rfl
  have hchain_le : ∀ s d : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ k, (chain (s + d)).val k = (chain s).val (ρ k) := by
    intro s d
    induction d with
    | zero => exact ⟨id, strictMono_id, fun _ ↦ rfl⟩
    | succ d ih =>
      obtain ⟨ρ, hρ, heq⟩ := ih
      refine ⟨ρ ∘ σ ⟨s + d, chain (s + d)⟩, hρ.comp (hσ_mono ⟨s + d, chain (s + d)⟩), fun k ↦ ?_⟩
      rw [← Nat.add_assoc, hchain_succ, heq]
      rfl
  let φ₀ : ℕ → ℕ := fun k ↦ (chain (k + 1)).val k
  have hφ₀_mono : StrictMono φ₀ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp only [φ₀]
    rw [hchain_succ (k + 1) (k + 1)]
    have hlt : k < σ ⟨k + 1, chain (k + 1)⟩ (k + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self k) ((hσ_mono ⟨k + 1, chain (k + 1)⟩).id_le (k + 1))
    exact (chain (k + 1)).property hlt
  have hdiag_sub : ∀ s : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ k : ℕ, φ₀ (k + s) = (chain (s + 1)).val (r k) := by
    intro s
    have hsub : ∀ k : ℕ, ∃ r : ℕ, (chain (k + s + 1)).val (k + s) = (chain (s + 1)).val r := by
      intro k
      have heq_idx : k + s + 1 = (s + 1) + k := by omega
      obtain ⟨ρ, _, hρ_eq⟩ := hchain_le (s + 1) k
      exact ⟨ρ (k + s), by rw [heq_idx, hρ_eq]⟩
    choose r hr_eq using hsub
    refine ⟨r, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ hr_eq k⟩
    have hlt : (chain (k + s + 1)).val (k + s) < (chain (k + 1 + s + 1)).val (k + 1 + s) := by
      have hk1 : k + 1 + s + 1 = k + s + 1 + 1 := by omega
      rw [hk1, hchain_succ (k + s + 1)]
      apply (chain (k + s + 1)).property
      have hk_lt : k + s < k + 1 + s := by omega
      exact lt_of_lt_of_le hk_lt
        ((hσ_mono ⟨k + s + 1, chain (k + s + 1)⟩).id_le (k + 1 + s))
    rw [hr_eq k, hr_eq (k + 1)] at hlt
    exact (chain (s + 1)).property.lt_iff_lt.mp hlt
  let gLp : ℕ → Lp ℝ 2 μ := fun s ↦ gs ⟨s, chain s⟩
  let F : ℕ → ℝ := fun s ↦ Fs ⟨s, chain s⟩
  have hF_nonneg : ∀ s, 0 ≤ F s := fun s ↦ hFs_nonneg ⟨s, chain s⟩
  have hweak_all : ∀ (s : ℕ) (y : Lp ℝ 2 μ),
      Tendsto (fun k ↦ ⟪y, (memLp_trunc μ s (hf' (φ₀ k))).toLp
        (fun ω ↦ trunc s (f' (φ₀ k) ω))⟫_ℝ) atTop (𝓝 ⟪y, gLp s⟫_ℝ) := by
    intro s y
    obtain ⟨r, hr_mono, hr_eq⟩ := hdiag_sub s
    rw [← tendsto_add_atTop_iff_nat s]
    have hcomp := (hσ_weak ⟨s, chain s⟩ y).comp hr_mono.tendsto_atTop
    convert hcomp using 1
    ext k
    simp [Function.comp, hr_eq k, hchain_succ]
  have hF_all : ∀ s : ℕ, Tendsto (fun k ↦ μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|})
      atTop (𝓝 (F s)) := by
    intro s
    obtain ⟨r, hr_mono, hr_eq⟩ := hdiag_sub s
    rw [← tendsto_add_atTop_iff_nat s]
    have hcomp := (hσ_lim ⟨s, chain s⟩).comp hr_mono.tendsto_atTop
    convert hcomp using 1
    ext k
    simp [Function.comp, hr_eq k, hchain_succ]
  have hF_sum : ∀ K : ℕ, ∑ s ∈ Finset.Ico 1 K, F s ≤ M := by
    intro K
    have hlim_sum : Tendsto
        (fun k ↦ ∑ s ∈ Finset.Ico 1 K, μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|})
        atTop (𝓝 (∑ s ∈ Finset.Ico 1 K, F s)) :=
      tendsto_finsetSum _ fun s _ ↦ hF_all s
    refine le_of_tendsto hlim_sum (Eventually.of_forall fun k ↦ ?_)
    have hind : ∀ s : ℕ, μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|} =
        ∫ ω, (if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) ∂μ := by
      intro s
      have hm_set : MeasurableSet {ω | (s : ℝ) < |f' (φ₀ k) ω|} :=
        measurableSet_lt measurable_const (hf' (φ₀ k)).norm
      have heq : (fun ω ↦ if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) =
          {ω | (s : ℝ) < |f' (φ₀ k) ω|}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator]
      rw [heq, integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one]
    have hint_ind : ∀ s : ℕ,
        Integrable (fun ω ↦ if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) μ := by
      intro s
      have hm_set : MeasurableSet {ω | (s : ℝ) < |f' (φ₀ k) ω|} :=
        measurableSet_lt measurable_const (hf' (φ₀ k)).norm
      have heq : (fun ω ↦ if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) =
          {ω | (s : ℝ) < |f' (φ₀ k) ω|}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator]
      rw [heq]
      exact (integrable_const (1 : ℝ)).indicator hm_set
    have hint_f : Integrable (fun ω ↦ |f' (φ₀ k) ω|) μ := Integrable.abs (hf'_int (φ₀ k))
    have hint_sum : Integrable
        (fun ω ↦ ∑ s ∈ Finset.Ico 1 K, if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) μ := by
      convert integrable_finsetSum' (Finset.Ico 1 K) (fun s _ ↦ hint_ind s) using 1
      ext ω; simp
    calc ∑ s ∈ Finset.Ico 1 K, μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|}
        = ∑ s ∈ Finset.Ico 1 K,
            ∫ ω, (if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) ∂μ :=
          Finset.sum_congr rfl fun s _ ↦ hind s
      _ = ∫ ω, ∑ s ∈ Finset.Ico 1 K,
            (if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) ∂μ := by
          rw [← integral_finsetSum _ fun s _ ↦ hint_ind s]
      _ ≤ ∫ ω, |f' (φ₀ k) ω| ∂μ :=
          integral_mono hint_sum hint_f fun ω ↦ sum_Ico_tail_indicator_le K (f' (φ₀ k) ω)
      _ ≤ M := hM (φ₀ k)
  exact ⟨φ₀, gLp, F, hφ₀_mono, hF_nonneg, hF_sum, hweak_all, hF_all⟩

private lemma ae_le_const_of_forall_setIntegral_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h : Ω → ℝ} (hm : Measurable h) (hi : Integrable h μ) (c : ℝ)
    (hc : ∀ A : Set Ω, MeasurableSet A → ∫ ω in A, h ω ∂μ ≤ c * μ.real A) :
    ∀ᵐ ω ∂μ, h ω ≤ c := by
  let A : Set Ω := {ω | c < h ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  have hA_zero : μ A = 0 := by
    by_contra hne
    have hsub_int : IntegrableOn (fun ω ↦ h ω - c) A μ :=
      hi.integrableOn.sub (integrable_const c).integrableOn
    have hsub_pos : ∀ᵐ ω ∂(μ.restrict A), 0 < h ω - c := by
      filter_upwards [ae_restrict_mem hA] with ω hω
      exact sub_pos.mpr hω
    have hsupp_pos : 0 < (μ.restrict A) (Function.support fun ω ↦ h ω - c) := by
      refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) ?_
      rw [← Measure.restrict_apply_self]
      exact measure_mono fun ω hω ↦ sub_ne_zero.mpr (ne_of_gt hω)
    have hpos : 0 < ∫ ω in A, (h ω - c) ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (hsub_pos.mono fun _ hω ↦ hω.le)
        hsub_int).mpr hsupp_pos
    have hle : ∫ ω in A, (h ω - c) ∂μ ≤ 0 := by
      rw [integral_sub hi.integrableOn (integrable_const c).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm]
      linarith [hc A hA]
    linarith
  rw [ae_iff]
  exact measure_mono_null (fun ω hω ↦ lt_of_not_ge hω) hA_zero

/-- **Diagonal weak-$L^2$ and pointwise limit extraction for truncations**: on a finite measure
space, any $L^1(\mu)$-bounded sequence $(f'_n)$ of measurable real-valued functions admits a
strictly increasing subsequence $\varphi_0$, weak-$L^2$ truncation limits
$(g_s)_{s \in \mathbb{N}}$, tail probabilities $(F_s)_{s \in \mathbb{N}}$ with
$\sum_{s \ge 1} F_s \le M$, an integrable pointwise limit $g$ of $(g_s)$ as $s \to \infty$, and an
integrable envelope $g^*$ dominating all $|g_s|$ almost everywhere. -/
theorem exists_trunc_limit_of_weak_subseq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} (hf' : ∀ n, Measurable (f' n)) (hf'_int : ∀ n, Integrable (f' n) μ)
    {M : ℝ} (hM : ∀ n, ∫ ω, |f' n ω| ∂μ ≤ M) :
    ∃ (φ₀ : ℕ → ℕ) (gLp : ℕ → Lp ℝ 2 μ) (g gStar : Ω → ℝ) (F : ℕ → ℝ),
      StrictMono φ₀ ∧ (∀ s, 0 ≤ F s) ∧ (∀ K, ∑ s ∈ Finset.Ico 1 K, F s ≤ M) ∧
        Integrable g μ ∧ Integrable gStar μ ∧ (0 ≤ gStar) ∧
        ((gLp 0 : Ω → ℝ) =ᵐ[μ] 0) ∧
        (∀ s : ℕ, ∀ᵐ ω ∂μ, |(gLp s : Ω → ℝ) ω| ≤ s) ∧
        (∀ᵐ ω ∂μ, ∀ s : ℕ, |(gLp s : Ω → ℝ) ω| ≤ gStar ω) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun s ↦ (gLp s : Ω → ℝ) ω) atTop (𝓝 (g ω))) ∧
        (∀ (s : ℕ) (y : Lp ℝ 2 μ),
          Tendsto (fun k ↦ ⟪y, (memLp_trunc μ s (hf' (φ₀ k))).toLp
            (fun ω ↦ trunc s (f' (φ₀ k) ω))⟫_ℝ) atTop (𝓝 ⟪y, gLp s⟫_ℝ)) ∧
        (∀ s : ℕ, Tendsto (fun k ↦ μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|}) atTop (𝓝 (F s))) := by
  obtain ⟨φ₀, gLp, F, hφ₀, hF_nonneg, hF_sum, hweak, hF_lim⟩ :=
    exists_diag_weak_trunc_subseq μ hf' hf'_int hM
  have hg0 : gLp 0 = 0 := by
    have h0 := hweak 0 (gLp 0)
    have hconst : (fun k ↦ ⟪gLp 0, (memLp_trunc μ 0 (hf' (φ₀ k))).toLp
        (fun ω ↦ trunc 0 (f' (φ₀ k) ω))⟫_ℝ) = fun _ ↦ 0 := by
      ext k
      have htr : (memLp_trunc μ 0 (hf' (φ₀ k))).toLp (fun ω ↦ trunc 0 (f' (φ₀ k) ω)) = 0 := by
        ext1
        refine (MemLp.coeFn_toLp _).trans ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
        rw [hω, Pi.zero_apply, trunc_zero]
      rw [htr, inner_zero_right]
    rw [hconst] at h0
    have hinner : ⟪gLp 0, gLp 0⟫_ℝ = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
    exact inner_self_eq_zero.mp hinner
  have hg0_ae : (gLp 0 : Ω → ℝ) =ᵐ[μ] 0 := by
    rw [hg0]
    exact Lp.coeFn_zero ℝ 2 μ
  have hg_bdd : ∀ s : ℕ, ∀ᵐ ω ∂μ, |(gLp s : Ω → ℝ) ω| ≤ s := by
    intro s
    have hsm : Measurable (gLp s : Ω → ℝ) := (Lp.stronglyMeasurable (gLp s)).measurable
    have hint_g : Integrable (gLp s : Ω → ℝ) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp (gLp s)).mono_exponent one_le_two)
    have hset_abs : ∀ A : Set Ω, MeasurableSet A →
        |∫ ω in A, (gLp s : Ω → ℝ) ω ∂μ| ≤ (s : ℝ) * μ.real A := by
      intro A hA
      let y : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
      have hlim := (hweak s y).abs
      rw [L2.inner_indicatorConstLp_one hA (measure_ne_top μ A) (gLp s)] at hlim
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      rw [L2.inner_indicatorConstLp_one hA (measure_ne_top μ A)]
      have heq : ∫ ω in A, ((memLp_trunc μ s (hf' (φ₀ k))).toLp
            (fun ω' ↦ trunc s (f' (φ₀ k) ω')) : Ω → ℝ) ω ∂μ =
          ∫ ω in A, trunc s (f' (φ₀ k) ω) ∂μ :=
        setIntegral_congr_ae hA ((MemLp.coeFn_toLp _).mono fun ω hω _ ↦ hω)
      rw [heq]
      have htr_int : IntegrableOn (fun ω ↦ trunc s (f' (φ₀ k) ω)) A μ :=
        (memLp_one_iff_integrable.mp ((memLp_trunc μ s (hf' (φ₀ k))).mono_exponent
          one_le_two)).integrableOn
      calc |∫ ω in A, trunc s (f' (φ₀ k) ω) ∂μ|
          ≤ ∫ ω in A, |trunc s (f' (φ₀ k) ω)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω in A, (s : ℝ) ∂μ :=
            setIntegral_mono htr_int.abs (integrable_const (s : ℝ)).integrableOn
              fun ω ↦ abs_trunc_le s (f' (φ₀ k) ω)
        _ = (s : ℝ) * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hupper : ∀ᵐ ω ∂μ, (gLp s : Ω → ℝ) ω ≤ s :=
      ae_le_const_of_forall_setIntegral_le hsm hint_g s fun A hA ↦ (abs_le.mp (hset_abs A hA)).2
    have hlower : ∀ᵐ ω ∂μ, -(s : ℝ) ≤ (gLp s : Ω → ℝ) ω := by
      have hneg := ae_le_const_of_forall_setIntegral_le hsm.neg hint_g.neg s fun A hA ↦ by
        simp only [Pi.neg_apply, integral_neg]
        linarith [(abs_le.mp (hset_abs A hA)).1]
      filter_upwards [hneg] with ω hω
      simp only [Pi.neg_apply] at hω
      linarith
    filter_upwards [hupper, hlower] with ω h1 h2
    exact abs_le.mpr ⟨h2, h1⟩
  have hdiff_le : ∀ s : ℕ, ∫ ω, |(gLp (s + 1) : Ω → ℝ) ω - (gLp s : Ω → ℝ) ω| ∂μ ≤ F s := by
    intro s
    let Δ : Ω → ℝ := fun ω ↦ (gLp (s + 1) : Ω → ℝ) ω - (gLp s : Ω → ℝ) ω
    let sgn : Ω → ℝ := fun ω ↦ if 0 ≤ Δ ω then 1 else -1
    have hsgn_meas : Measurable sgn := by
      have hΔ_meas : Measurable Δ :=
        (Lp.stronglyMeasurable (gLp (s + 1))).measurable.sub
          (Lp.stronglyMeasurable (gLp s)).measurable
      exact Measurable.ite (measurableSet_le measurable_const hΔ_meas) measurable_const
        measurable_const
    have hsgn_mem : MemLp sgn 2 μ :=
      MemLp.of_bound hsgn_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        dsimp only [sgn]; split_ifs <;> norm_num)
    let y : Lp ℝ 2 μ := hsgn_mem.toLp sgn
    have hinner_lim : Tendsto (fun k ↦
        ⟪y, (memLp_trunc μ (s + 1) (hf' (φ₀ k))).toLp (fun ω ↦ trunc (s + 1) (f' (φ₀ k) ω)) -
            (memLp_trunc μ s (hf' (φ₀ k))).toLp (fun ω ↦ trunc s (f' (φ₀ k) ω))⟫_ℝ)
        atTop (𝓝 ⟪y, gLp (s + 1) - gLp s⟫_ℝ) := by
      simp_rw [inner_sub_right]
      exact (hweak (s + 1) y).sub (hweak s y)
    have hinner_lhs : ⟪y, gLp (s + 1) - gLp s⟫_ℝ = ∫ ω, |Δ ω| ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsgn_mem.coeFn_toLp, Lp.coeFn_sub (gLp (s + 1)) (gLp s)] with ω hω1 hω2
      rw [hω1, hω2, Pi.sub_apply, Real.inner_apply]
      dsimp only [sgn, Δ]
      split_ifs with h0
      · simp [abs_of_nonneg h0]
      · push Not at h0
        simp [abs_of_neg h0]
    have hinner_k : ∀ k : ℕ,
        ⟪y, (memLp_trunc μ (s + 1) (hf' (φ₀ k))).toLp (fun ω ↦ trunc (s + 1) (f' (φ₀ k) ω)) -
            (memLp_trunc μ s (hf' (φ₀ k))).toLp (fun ω ↦ trunc s (f' (φ₀ k) ω))⟫_ℝ ≤
          μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|} := by
      intro k
      rw [L2.inner_def]
      have hint_lhs : Integrable (fun ω ↦ ⟪(y : Ω → ℝ) ω,
          (((memLp_trunc μ (s + 1) (hf' (φ₀ k))).toLp (fun ω' ↦ trunc (s + 1) (f' (φ₀ k) ω')) -
            (memLp_trunc μ s (hf' (φ₀ k))).toLp (fun ω' ↦ trunc s (f' (φ₀ k) ω')) : Lp ℝ 2 μ) :
            Ω → ℝ) ω⟫_ℝ) μ := L2.integrable_inner _ _
      have hm_set : MeasurableSet {ω | (s : ℝ) < |f' (φ₀ k) ω|} :=
        measurableSet_lt measurable_const (hf' (φ₀ k)).norm
      have hint_ind : Integrable (fun ω ↦ if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) μ := by
        have heq : (fun ω ↦ if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) =
            {ω | (s : ℝ) < |f' (φ₀ k) ω|}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [Set.indicator]
        rw [heq]
        exact (integrable_const (1 : ℝ)).indicator hm_set
      have hind_eq : μ.real {ω | (s : ℝ) < |f' (φ₀ k) ω|} =
          ∫ ω, (if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) ∂μ := by
        have heq : (fun ω ↦ if (s : ℝ) < |f' (φ₀ k) ω| then (1 : ℝ) else 0) =
            {ω | (s : ℝ) < |f' (φ₀ k) ω|}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [Set.indicator]
        rw [heq, integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one]
      rw [hind_eq]
      refine integral_mono_ae hint_lhs hint_ind ?_
      filter_upwards [hsgn_mem.coeFn_toLp,
        Lp.coeFn_sub
          ((memLp_trunc μ (s + 1) (hf' (φ₀ k))).toLp (fun ω' ↦ trunc (s + 1) (f' (φ₀ k) ω')))
          ((memLp_trunc μ s (hf' (φ₀ k))).toLp (fun ω' ↦ trunc s (f' (φ₀ k) ω'))),
        (memLp_trunc μ (s + 1) (hf' (φ₀ k))).coeFn_toLp,
        (memLp_trunc μ s (hf' (φ₀ k))).coeFn_toLp] with ω hω1 hω2 hω3 hω4
      rw [hω1, hω2, Pi.sub_apply, hω3, hω4, Real.inner_apply]
      have hsgn_abs : |sgn ω| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      calc sgn ω * (trunc (s + 1) (f' (φ₀ k) ω) - trunc s (f' (φ₀ k) ω))
          ≤ |sgn ω * (trunc (s + 1) (f' (φ₀ k) ω) - trunc s (f' (φ₀ k) ω))| := le_abs_self _
        _ = |trunc (s + 1) (f' (φ₀ k) ω) - trunc s (f' (φ₀ k) ω)| := by
            rw [abs_mul, hsgn_abs, one_mul]
        _ ≤ if (s : ℝ) < |f' (φ₀ k) ω| then 1 else 0 :=
            abs_trunc_succ_sub_le s (f' (φ₀ k) ω)
    rw [← hinner_lhs]
    exact le_of_tendsto_of_tendsto hinner_lim (hF_lim s) (Eventually.of_forall hinner_k)
  have hdiff0 : ∫ ω, |(gLp 1 : Ω → ℝ) ω - (gLp 0 : Ω → ℝ) ω| ∂μ ≤ μ.real Set.univ := by
    have hint1 : Integrable (fun ω ↦ |(gLp 1 : Ω → ℝ) ω - (gLp 0 : Ω → ℝ) ω|) μ :=
      Integrable.abs (Integrable.congr
        (memLp_one_iff_integrable.mp ((Lp.memLp (gLp 1 - gLp 0)).mono_exponent one_le_two))
        (Lp.coeFn_sub (gLp 1) (gLp 0)))
    calc ∫ ω, |(gLp 1 : Ω → ℝ) ω - (gLp 0 : Ω → ℝ) ω| ∂μ
        ≤ ∫ _ω, (1 : ℝ) ∂μ := by
          refine integral_mono_ae hint1 (integrable_const (1 : ℝ)) ?_
          filter_upwards [hg_bdd 1, hg0_ae] with ω h1 h0
          simpa [h0] using h1
      _ = μ.real Set.univ := by simp
  have hsum_diff :
      Summable (fun s : ℕ ↦ ∫ ω, |(gLp (s + 1) : Ω → ℝ) ω - (gLp s : Ω → ℝ) ω| ∂μ) := by
    refine summable_of_sum_range_le (c := μ.real Set.univ + M)
      (fun s ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.range_zero, Finset.sum_empty]
      have h0 : (0 : ℝ) ≤ μ.real Set.univ := measureReal_nonneg
      have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ ↦ abs_nonneg _) (hM 0)
      linarith
    · obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range N',
          ∫ ω, |(gLp (k + 1 + 1) : Ω → ℝ) ω - (gLp (k + 1) : Ω → ℝ) ω| ∂μ ≤ M := by
        calc ∑ k ∈ Finset.range N',
              ∫ ω, |(gLp (k + 1 + 1) : Ω → ℝ) ω - (gLp (k + 1) : Ω → ℝ) ω| ∂μ
            ≤ ∑ k ∈ Finset.range N', F (k + 1) :=
              Finset.sum_le_sum fun k _ ↦ hdiff_le (k + 1)
          _ = ∑ s ∈ Finset.Ico 1 (N' + 1), F s := by
              clear hN
              induction N' with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega), ih]
          _ ≤ M := hF_sum (N' + 1)
      linarith [hdiff0, htail]
  let dg : ℕ → Ω → ℝ := fun s ω ↦ |(gLp (s + 1) : Ω → ℝ) ω - (gLp s : Ω → ℝ) ω|
  have hdg_meas : ∀ s, Measurable (dg s) := fun s ↦
    ((Lp.stronglyMeasurable (gLp (s + 1))).measurable.sub
      (Lp.stronglyMeasurable (gLp s)).measurable).norm
  have hdg_int : ∀ s, Integrable (dg s) μ := fun s ↦
    ((memLp_one_iff_integrable.mp ((Lp.memLp (gLp (s + 1))).mono_exponent one_le_two)).sub
      (memLp_one_iff_integrable.mp ((Lp.memLp (gLp s)).mono_exponent one_le_two))).abs
  have hlint_tsum : ∫⁻ ω, ∑' s : ℕ, ‖dg s ω‖ₑ ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun s ↦ (hdg_meas s).eNorm.aemeasurable]
    have heq : (fun s : ℕ ↦ ∫⁻ ω, ‖dg s ω‖ₑ ∂μ) =
        fun s ↦ ENNReal.ofReal (∫ ω, dg s ω ∂μ) := by
      ext s
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hdg_int s)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact Real.norm_of_nonneg (abs_nonneg _)
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      hsum_diff]
    exact ENNReal.ofReal_ne_top
  have hae_summable : ∀ᵐ ω ∂μ, Summable (fun s ↦ dg s ω) := by
    have htsum_meas : Measurable (fun ω ↦ ∑' s : ℕ, ‖dg s ω‖ₑ) := by
      simp_rw [tsum_eq_iSup_sum]
      exact Measurable.iSup fun s ↦ Finset.measurable_sum _ fun a _ ↦ (hdg_meas a).eNorm
    filter_upwards [ae_lt_top htsum_meas hlint_tsum] with ω hω
    have hne_top : (∑' s : ℕ, ((dg s ω).toNNReal : ℝ≥0∞)) ≠ ∞ := by
      have hcongr : (∑' s : ℕ, ((dg s ω).toNNReal : ℝ≥0∞)) = ∑' s : ℕ, ‖dg s ω‖ₑ := by
        refine tsum_congr fun s ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (abs_nonneg _)]
        rfl
      rw [hcongr]
      exact hω.ne
    have hnn : Summable (fun s ↦ (dg s ω).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
    refine (NNReal.summable_coe.mpr hnn).congr fun s ↦ ?_
    exact Real.coe_toNNReal _ (abs_nonneg _)
  let gStar : Ω → ℝ := fun ω ↦ ∑' s : ℕ, dg s ω
  let g : Ω → ℝ := fun ω ↦ ∑' s : ℕ, ((gLp (s + 1) : Ω → ℝ) ω - (gLp s : Ω → ℝ) ω)
  have hgStar_nonneg : 0 ≤ gStar := fun ω ↦ tsum_nonneg fun s ↦ abs_nonneg _
  have hgStar_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ ∑ s ∈ Finset.range N, dg s ω) atTop
      (𝓝 (gStar ω)) := by
    filter_upwards [hae_summable] with ω hω
    exact hω.hasSum.tendsto_sum_nat
  have hg_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun s ↦ (gLp s : Ω → ℝ) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hae_summable, hg0_ae] with ω hω h0
    have hsum_diff_ω : Summable (fun s ↦ (gLp (s + 1) : Ω → ℝ) ω - (gLp s : Ω → ℝ) ω) :=
      Summable.of_abs hω
    have hteles : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((gLp (s + 1) : Ω → ℝ) ω - (gLp s : Ω → ℝ) ω) =
        (gLp N : Ω → ℝ) ω - (gLp 0 : Ω → ℝ) ω :=
      fun N ↦ Finset.sum_range_sub (fun s ↦ (gLp s : Ω → ℝ) ω) N
    have hlim := hsum_diff_ω.hasSum.tendsto_sum_nat
    simp_rw [hteles, h0, Pi.zero_apply, sub_zero] at hlim
    exact hlim
  have hgStar_asm : AEStronglyMeasurable gStar μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (Finset.measurable_sum _ fun s _ ↦ hdg_meas s).aestronglyMeasurable) hgStar_tendsto
  have hg_asm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun s ↦ (Lp.stronglyMeasurable (gLp s)).aestronglyMeasurable) hg_tendsto
  have hgStar_int : Integrable gStar μ := by
    refine ⟨hgStar_asm, ?_⟩
    rw [HasFiniteIntegral]
    have hae_enorm : (fun ω ↦ ‖gStar ω‖ₑ) =ᵐ[μ] fun ω ↦ ∑' s : ℕ, ‖dg s ω‖ₑ := by
      filter_upwards [hae_summable] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgStar_nonneg ω),
        ENNReal.ofReal_tsum_of_nonneg (fun s ↦ abs_nonneg _) hω]
      refine tsum_congr fun s ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (abs_nonneg _)]
    rw [lintegral_congr_ae hae_enorm]
    exact lt_top_iff_ne_top.mpr hlint_tsum
  have hgLp_le_gStar : ∀ᵐ ω ∂μ, ∀ s : ℕ, |(gLp s : Ω → ℝ) ω| ≤ gStar ω := by
    filter_upwards [hae_summable, hg0_ae] with ω hω h0 s
    have hteles : (gLp s : Ω → ℝ) ω =
        ∑ r ∈ Finset.range s, ((gLp (r + 1) : Ω → ℝ) ω - (gLp r : Ω → ℝ) ω) := by
      rw [Finset.sum_range_sub (fun r ↦ (gLp r : Ω → ℝ) ω) s, h0, Pi.zero_apply, sub_zero]
    rw [hteles]
    calc |∑ r ∈ Finset.range s, ((gLp (r + 1) : Ω → ℝ) ω - (gLp r : Ω → ℝ) ω)|
        ≤ ∑ r ∈ Finset.range s, dg r ω := Finset.abs_sum_le_sum_abs _ _
      _ ≤ gStar ω := hω.sum_le_tsum (Finset.range s) fun r _ ↦ abs_nonneg _
  have hg_int : Integrable g μ := by
    refine Integrable.mono' hgStar_int hg_asm ?_
    filter_upwards [hgLp_le_gStar, hg_tendsto] with ω hbdd hlim
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hlim.abs (Eventually.of_forall hbdd)
  exact ⟨φ₀, gLp, g, gStar, F, hφ₀, hF_nonneg, hF_sum, hg_int, hgStar_int, hgStar_nonneg,
    hg0_ae, hg_bdd, hgLp_le_gStar, hg_tendsto, hweak, hF_lim⟩

end DiagonalTrunc

/-! ### 4. Finite-partition conditional expectation formula -/

section CondExpFintype

private lemma measurable_comap_top_le {Ω α : Type*} [mΩ : MeasurableSpace Ω] {π : Ω → α}
    (hπ : Measurable[mΩ, ⊤] π) : MeasurableSpace.comap π ⊤ ≤ mΩ := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := hs
  exact hπ trivial

private lemma stronglyMeasurable_comp_of_finite {Ω α : Type*} (π : Ω → α) (c : α → ℝ) :
    StronglyMeasurable[MeasurableSpace.comap π ⊤] (fun ω ↦ c (π ω)) := by
  have hm : Measurable[MeasurableSpace.comap π ⊤] (fun ω ↦ c (π ω)) :=
    fun s _ ↦ ⟨c ⁻¹' s, trivial, rfl⟩
  exact hm.stronglyMeasurable

/-- Finite additivity of set integrals over disjoint fibers $\pi^{-1}(\{a\})$ indexed by
$a \in T$. -/
theorem setIntegral_biUnion_fiber {Ω α : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {π : Ω → α} (hπ : Measurable[mΩ, ⊤] π)
    (T : Finset α) {φ : Ω → ℝ} (hφ : ∀ a ∈ T, IntegrableOn φ (π ⁻¹' {a}) μ) :
    ∫ ω in ⋃ a ∈ T, π ⁻¹' {a}, φ ω ∂μ = ∑ a ∈ T, ∫ ω in π ⁻¹' {a}, φ ω ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hdisj : Disjoint (π ⁻¹' {a}) (⋃ b ∈ T, π ⁻¹' {b}) := by
      rw [Set.disjoint_left]
      intro ω hω1 hω2
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion] at hω1 hω2
      obtain ⟨b, hb, hωb⟩ := hω2
      exact ha (hω1 ▸ hωb ▸ hb)
    have hmeas_union : MeasurableSet (⋃ b ∈ T, π ⁻¹' {b}) :=
      MeasurableSet.biUnion (Finset.countable_toSet T) fun b _ ↦ hπ trivial
    have hint_union : IntegrableOn φ (⋃ b ∈ T, π ⁻¹' {b}) μ := by
      suffices hgen : ∀ S : Finset α, (∀ x ∈ S, IntegrableOn φ (π ⁻¹' {x}) μ) →
          IntegrableOn φ (⋃ x ∈ S, π ⁻¹' {x}) μ from
        hgen T fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx)
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert b T' hb ih' =>
        rw [Finset.set_biUnion_insert]
        exact (hS b (Finset.mem_insert_self b T')).union
          (ih' fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      setIntegral_union hdisj hmeas_union (hφ a (Finset.mem_insert_self a T)) hint_union,
      ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb)]

/-- **Explicit conditional expectation on a finite partition**: if $\pi \colon \Omega \to \alpha$
is measurable into a finite discrete type $\alpha$ and $h \in L^1(\mu)$, then $\mu[h \mid
\pi^{-1}(\top)]$ agrees $\mu$-almost everywhere with the fiberwise average of $h$ on
$\pi^{-1}(\{\pi(\omega)\})$ (taking value $0$ on null fibers). -/
theorem condExp_comap_fintype_ae_eq
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [Finite α] {π : Ω → α} (hπ : Measurable[mΩ, ⊤] π)
    {h : Ω → ℝ} (hh : Integrable h μ) :
    μ[h | MeasurableSpace.comap π ⊤] =ᵐ[μ]
      fun ω ↦ if μ (π ⁻¹' {π ω}) = 0 then 0
        else (μ.real (π ⁻¹' {π ω}))⁻¹ * ∫ x in π ⁻¹' {π ω}, h x ∂μ := by
  classical
  cases nonempty_fintype α
  have hm : MeasurableSpace.comap π ⊤ ≤ mΩ := measurable_comap_top_le hπ
  let c : α → ℝ := fun a ↦
    if μ (π ⁻¹' {a}) = 0 then 0 else (μ.real (π ⁻¹' {a}))⁻¹ * ∫ x in π ⁻¹' {a}, h x ∂μ
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hh ?_ ?_
    (stronglyMeasurable_comp_of_finite π c).aestronglyMeasurable).symm
  · intro s _ _
    refine ((integrable_const (∑ a : α, |c a|)).mono'
      ((stronglyMeasurable_comp_of_finite π c).mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)).integrableOn
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun a _ ↦ abs_nonneg (c a)) (Finset.mem_univ (π ω))
  · intro s hs _
    obtain ⟨t, _, rfl⟩ := hs
    let T : Finset α := Finset.univ.filter (· ∈ t)
    have hunion : (⋃ a ∈ T, π ⁻¹' {a}) = π ⁻¹' t := by
      ext ω; simp [T]
    have hma : ∀ a : α, MeasurableSet (π ⁻¹' {a}) := fun _ ↦ hπ trivial
    have hint_c : ∀ a : α, IntegrableOn (fun ω ↦ c (π ω)) (π ⁻¹' {a}) μ := fun a ↦
      (integrableOn_const (hs := measure_ne_top μ (π ⁻¹' {a}))).congr_fun
        (fun ω hω ↦ by rw [Set.mem_singleton_iff.mp (Set.mem_preimage.mp hω)]) (hma a)
    have ha_eq : ∀ a : α, ∫ ω in π ⁻¹' {a}, c (π ω) ∂μ = ∫ ω in π ⁻¹' {a}, h ω ∂μ := by
      intro a
      have hcongr : ∫ ω in π ⁻¹' {a}, c (π ω) ∂μ = ∫ _ω in π ⁻¹' {a}, c a ∂μ :=
        setIntegral_congr_fun (hma a) fun ω hω ↦ by
          rw [Set.mem_singleton_iff.mp (Set.mem_preimage.mp hω)]
      rw [hcongr, setIntegral_const, smul_eq_mul]
      by_cases hμa : μ (π ⁻¹' {a}) = 0
      · have hr0 : μ.real (π ⁻¹' {a}) = 0 := by simp [Measure.real_def, hμa]
        simp [c, hμa, hr0, setIntegral_measure_zero _ hμa]
      · have hr_ne : μ.real (π ⁻¹' {a}) ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨hμa, measure_ne_top _ _⟩
        dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h0 ↦ (hμa h0).elim]
        field_simp
    rw [← hunion, setIntegral_biUnion_fiber μ hπ T fun a _ ↦ hint_c a,
      setIntegral_biUnion_fiber μ hπ T fun a _ ↦ hh.integrableOn]
    exact Finset.sum_congr rfl fun a _ ↦ ha_eq a

end CondExpFintype

end MeasureTheory
