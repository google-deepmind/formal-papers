/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Function.OrliczSpace

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Young–Orlicz Functions and Stieltjes Tail Comparison

This module defines generalized Young–Orlicz functions (without requiring convexity, unlike
classical convex $N$-functions in Rao–Ren), the Chebyshev–Markov tail bound for non-decreasing
functions, the Stieltjes tail measure $\nu_T$ associated to an antitone right-continuous tail
profile $T : (0, \infty) \to [0, \infty)$, the monotone Stieltjes tail comparison inequality,
and the bridge to canonical Orlicz space membership `MemOrlicz`.

## Main definitions

* `PaperLib.MeasureTheory.IsYoungOrlicz`: continuity, strict monotonicity, vanishing at $0$, and
  superlinear growth $\lim_{u \to 0^+} N(u)/u = 0$, $\lim_{u \to \infty} N(u)/u = \infty$.
* `PaperLib.MeasureTheory.tailStieltjesMeasure`: the positive Borel measure $\nu_T$ on
  $(0, \infty)$ associated to an antitone right-continuous tail profile $T$.

## Main results

* `PaperLib.MeasureTheory.mul_tailMeasure_le_lintegral`,
  `PaperLib.MeasureTheory.mul_tailMeasure_le_lintegral_of_monotoneOn`: Chebyshev–Markov tail
  bound $G^+(t)\,T[f](t) \le \int_X G^+(|f|)\,d\mu$ for monotone $G$ on $[0, \infty)$.
* `PaperLib.MeasureTheory.memOrlicz_ofReal_of_lintegral_div_lt_top`: finiteness of
  $\int_X N(|f|/K)\,d\mu$ for some $K > 0$ implies `MemOrlicz` membership.
* `PaperLib.MeasureTheory.tailStieltjesMeasure_Iic_zero`,
  `PaperLib.MeasureTheory.tailStieltjesMeasure_Ioi`: $\nu_T((-\infty, 0]) = 0$ and
  $\nu_T((t, \infty)) = T(t)$ for all $t > 0$.
* `PaperLib.MeasureTheory.lintegral_comp_abs_le_lintegral_tailStieltjes`,
  `PaperLib.MeasureTheory.lintegral_comp_abs_le_lintegral_tailStieltjes_of_monotoneOn`:
  Stieltjes comparison inequality $\int_X H(|f|)\,d\mu \le \int_{(0,\infty)} H(t)\,d\nu_T(t)$
  whenever $T[f](t) \le T(t)$ for all $t > 0$ and $H$ is monotone on $(0, \infty)$ with
  $H(0) = \lim_{t \to 0^+} H(t) = 0$.

## References

* V. I. Bogachev, *Measure Theory* (2007), Springer-Verlag, Berlin,
  DOI: `10.1007/978-3-540-34514-5`, ISBN: `978-3-540-34513-8`.
* O. Kallenberg, *Foundations of Modern Probability* (2021), 3rd edition, Springer Nature
  Switzerland, DOI: `10.1007/978-3-030-61871-1`, ISBN: `978-3-030-61871-1`.
* M. M. Rao and Z. D. Ren, *Theory of Orlicz Spaces* (1991), Marcel Dekker, New York.
* M. R. Formica, E. Ostrovsky, L. Sirota, *Tail estimations for functions belonging to Grand
  Lebesgue Spaces builded on the set with infinite measure*, arXiv:2110.02761 (2021) (source
  licensed under CC0 1.0).

## Tags

young-orlicz function, stieltjes measure, tail comparison, orlicz space
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section YoungOrlicz

variable {α : Type*} [MeasurableSpace α]

/-- Predicate for a generalized Young–Orlicz function $N : [0, \infty) \to [0, \infty)$:
$N(0) = 0$, $N$ is continuous and strictly increasing on $[0, \infty)$,
$\lim_{u \to 0^+} N(u)/u = 0$, and $\lim_{u \to \infty} N(u)/u = \infty$.
Unlike classical convex $N$-functions (e.g., in Rao–Ren), convexity is not assumed. -/
@[expose] def IsYoungOrlicz (N : ℝ → ℝ) : Prop :=
  N 0 = 0 ∧ ContinuousOn N (Ici 0) ∧ StrictMonoOn N (Ici 0) ∧
    Tendsto (fun u ↦ N u / u) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun u ↦ N u / u) atTop atTop

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsYoungOrlicz`. -/
theorem isYoungOrlicz_iff {N : ℝ → ℝ} :
    IsYoungOrlicz N ↔ N 0 = 0 ∧ ContinuousOn N (Ici 0) ∧ StrictMonoOn N (Ici 0) ∧
      Tendsto (fun u ↦ N u / u) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun u ↦ N u / u) atTop atTop := Iff.rfl

/-- A Young–Orlicz function vanishes at `0`. -/
theorem IsYoungOrlicz.map_zero {N : ℝ → ℝ} (hN : IsYoungOrlicz N) : N 0 = 0 := hN.1

/-- A Young–Orlicz function is continuous on `[0, ∞)`. -/
theorem IsYoungOrlicz.continuousOn {N : ℝ → ℝ} (hN : IsYoungOrlicz N) :
    ContinuousOn N (Ici 0) := hN.2.1

/-- A Young–Orlicz function is strictly increasing on `[0, ∞)`. -/
theorem IsYoungOrlicz.strictMonoOn {N : ℝ → ℝ} (hN : IsYoungOrlicz N) :
    StrictMonoOn N (Ici 0) := hN.2.2.1

/-- A Young–Orlicz function satisfies $\lim_{u \to 0^+} N(u)/u = 0$. -/
theorem IsYoungOrlicz.tendsto_div_nhdsGT_zero {N : ℝ → ℝ} (hN : IsYoungOrlicz N) :
    Tendsto (fun u ↦ N u / u) (𝓝[>] 0) (𝓝 0) := hN.2.2.2.1

/-- A Young–Orlicz function satisfies $\lim_{u \to \infty} N(u)/u = \infty$. -/
theorem IsYoungOrlicz.tendsto_div_atTop {N : ℝ → ℝ} (hN : IsYoungOrlicz N) :
    Tendsto (fun u ↦ N u / u) atTop atTop := hN.2.2.2.2

/-- A Young–Orlicz function is non-negative on `[0, ∞)`. -/
theorem IsYoungOrlicz.nonneg {N : ℝ → ℝ} (hN : IsYoungOrlicz N) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ N u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [hN.map_zero]
  · rw [← hN.map_zero]
    exact (hN.strictMonoOn le_rfl hu hpos).le

/-- A Young–Orlicz function is strictly positive on `(0, ∞)`. -/
theorem IsYoungOrlicz.pos_of_pos {N : ℝ → ℝ} (hN : IsYoungOrlicz N) {u : ℝ} (hu : 0 < u) :
    0 < N u := by
  rw [← hN.map_zero]
  exact hN.strictMonoOn le_rfl hu.le hu

/-- A Young–Orlicz function is monotone on `[0, ∞)`. -/
theorem IsYoungOrlicz.monoOn {N : ℝ → ℝ} (hN : IsYoungOrlicz N) :
    MonotoneOn N (Ici 0) :=
  hN.strictMonoOn.monotoneOn

/-- Chebyshev–Markov tail inequality for a measurable function $G : \mathbb{R} \to \mathbb{R}$
that is non-decreasing on $[0, \infty)$:
$G^+(t)\,T[f](t) \le \int_X G^+(|f|)\,d\mu$ for all $t \ge 0$, where $G^+$ denotes the positive
part (`ENNReal.ofReal`). -/
theorem mul_tailMeasure_le_lintegral (μ : Measure α) {G : ℝ → ℝ}
    (hG_mono : MonotoneOn G (Ici 0)) (hG_meas : Measurable G)
    {f : α → ℝ} (hf : AEMeasurable f μ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (G t) * tailMeasure μ f t ≤ ∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ := by
  have hsub : {x : α | t < |f x|} ⊆
      {x : α | ENNReal.ofReal (G t) ≤ ENNReal.ofReal (G (|f x|))} := by
    intro x hx
    rw [mem_ofPred_eq] at hx ⊢
    exact ENNReal.ofReal_le_ofReal (hG_mono ht (le_trans ht hx.le) hx.le)
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (G (|f x|))) μ :=
    (ENNReal.measurable_ofReal.comp hG_meas).comp_aemeasurable hf.norm
  calc
    ENNReal.ofReal (G t) * tailMeasure μ f t
      ≤ ENNReal.ofReal (G t) * μ {x | ENNReal.ofReal (G t) ≤ ENNReal.ofReal (G (|f x|))} := by
        rw [tailMeasure_def]
        gcongr
    _ ≤ ∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ :=
        mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (G t))

/-- Chebyshev–Markov tail inequality for any function $G : \mathbb{R} \to \mathbb{R}$ that is
non-decreasing on $[0, \infty)$, with no measurability hypothesis on $(-\infty, 0)$:
$G^+(t)\,T[f](t) \le \int_X G^+(|f|)\,d\mu$ for all $t \ge 0$. -/
theorem mul_tailMeasure_le_lintegral_of_monotoneOn (μ : Measure α) {G : ℝ → ℝ}
    (hG_mono : MonotoneOn G (Ici 0)) {f : α → ℝ} (hf : AEMeasurable f μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (G t) * tailMeasure μ f t ≤ ∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ := by
  let G' : ℝ → ℝ := fun u ↦ G (max u 0)
  have hG'_mono : Monotone G' := fun a b hab ↦
    hG_mono (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hG't : G' t = G t := by simp only [G', max_eq_left ht]
  have hG'abs : ∀ x : α, G' (|f x|) = G (|f x|) := fun x ↦ by
    simp only [G', max_eq_left (abs_nonneg (f x))]
  simpa only [hG't, hG'abs] using
    mul_tailMeasure_le_lintegral μ (hG'_mono.monotoneOn _) hG'_mono.measurable hf ht

/-- If $N : [0, \infty) \to [0, \infty)$ is continuous and monotone on $[0, \infty)$ with $N(0) = 0$
and $\int_X N(|f(x)| / K)\,\mu(dx) < \infty$ for some $K > 0$, then $f$ belongs to the Orlicz
space `MemOrlicz (fun u : ℝ≥0 ↦ ENNReal.ofReal (N u)) f μ`. -/
theorem memOrlicz_ofReal_of_lintegral_div_lt_top {μ : Measure α} {N : ℝ → ℝ}
    (hN0 : N 0 = 0) (hN_cont : ContinuousOn N (Ici 0)) (hN_mono : MonotoneOn N (Ici 0))
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {K : ℝ} (hK : 0 < K)
    (hint : ∫⁻ x, ENNReal.ofReal (N (|f x| / K)) ∂μ < ⊤) :
    MemOrlicz (fun u : ℝ≥0 ↦ ENNReal.ofReal (N u)) f μ := by
  rw [memOrlicz_iff]
  refine ⟨hf, ?_⟩
  let Φ : ℝ≥0 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (N u)
  let K₀ : ℝ≥0 := Real.toNNReal K
  let c : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1) * K₀
  let g : ℕ → α → ℝ≥0∞ := fun n x ↦ Φ (‖f x‖₊ / c n)
  have hK₀_coe : (K₀ : ℝ) = K := Real.coe_toNNReal K hK.le
  -- Step 1: establish continuity and measurability of `Φ` and `g n`.
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun x : ℝ ↦ N (max x 0)) :=
      hN_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
    have h2 : (fun u : ℝ≥0 ↦ N (u : ℝ)) = fun u : ℝ≥0 ↦ N (max (u : ℝ) 0) := by
      ext u
      rw [max_eq_left u.coe_nonneg]
    exact ENNReal.continuous_ofReal.comp (h2 ▸ h1.comp NNReal.continuous_coe)
  have hg_meas : ∀ n : ℕ, AEMeasurable (g n) μ := fun n ↦
    hΦ_cont.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const (c n))
  -- Step 2: `g n` decreases pointwise to `0` with finite initial integral `∫⁻ g 0 < ⊤`.
  have hg_anti : ∀ᵐ x ∂μ, Antitone (fun n ↦ g n x) := by
    refine Eventually.of_forall fun x m n hmn ↦ ?_
    dsimp only [g, Φ]
    refine ENNReal.ofReal_le_ofReal (hN_mono (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) ?_)
    have hle : c m ≤ c n := by
      dsimp only [c]
      gcongr
    have hc_pos : (0 : ℝ) < c m := by
      dsimp only [c]
      push_cast
      rw [hK₀_coe]
      positivity
    exact NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_left zero_le hc_pos hle)
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
    refine Eventually.of_forall fun x ↦ ?_
    have h_div_lim : Tendsto (fun n : ℕ ↦ ((‖f x‖₊ / c n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ ((‖f x‖₊ / c n : ℝ≥0) : ℝ)) =
          fun n : ℕ ↦ (|f x| / K) * (1 / ((n : ℝ) + 1)) := by
        ext n
        dsimp only [c]
        push_cast
        rw [hK₀_coe, Real.norm_eq_abs]
        field_simp
      rw [h1]
      have h2 := tendsto_const_nhds (x := |f x| / K).mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h2
    have h_within : Tendsto (fun n : ℕ ↦ ((‖f x‖₊ / c n : ℝ≥0) : ℝ)) atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_div_lim
        (Eventually.of_forall fun n ↦ (‖f x‖₊ / c n).coe_nonneg)
    have hN_lim : Tendsto (fun n ↦ N ((‖f x‖₊ / c n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      rw [← hN0]
      exact (hN_cont 0 (mem_Ici.mpr le_rfl)).tendsto.comp h_within
    simpa [g, Φ] using ENNReal.tendsto_ofReal hN_lim
  have hg0_fin : ∫⁻ x, g 0 x ∂μ ≠ ⊤ := by
    have heq : g 0 = fun x ↦ ENNReal.ofReal (N (|f x| / K)) := by
      ext x
      dsimp only [g, Φ, c]
      push_cast
      rw [hK₀_coe, Real.norm_eq_abs, zero_add, one_mul]
    rw [heq]
    exact hint.ne
  -- Step 3: antitone dominated convergence gives `∫⁻ g N₀ ≤ 1`, bounding `eLuxemburgNorm ≤ c N₀`.
  have h_tendsto_int := lintegral_tendsto_of_tendsto_of_antitone hg_meas hg_anti hg0_fin hg_lim
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.1 h_tendsto_int).2 1 (by simp)).exists
  have hc_pos : 0 < c N₀ := by
    dsimp only [c, K₀]
    exact mul_pos (by positivity) (Real.toNNReal_pos.mpr hK)
  rw [eLuxemburgNorm_def]
  have h_le : (⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1), (c : ℝ≥0∞)) ≤
      c N₀ :=
    iInf₂_le_of_le (c N₀) hc_pos (iInf_le _ hN₀.le)
  exact lt_of_le_of_lt h_le ENNReal.coe_lt_top

end YoungOrlicz

section StieltjesComparison

private noncomputable def truncNegTail (T : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -T (max x (1 / ((n : ℝ) + 2)))

private lemma truncNegTail_mono {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0)) (n : ℕ) :
    Monotone (truncNegTail T n) := by
  intro x y hxy
  have ha : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hx : max x (1 / ((n : ℝ) + 2)) ∈ Ioi 0 := lt_of_lt_of_le ha (le_max_right _ _)
  have hy : max y (1 / ((n : ℝ) + 2)) ∈ Ioi 0 := lt_of_lt_of_le ha (le_max_right _ _)
  exact neg_le_neg (hT_anti hx hy (max_le_max_right _ hxy))

private lemma truncNegTail_right_continuous {T : ℝ → ℝ}
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) (n : ℕ) (x : ℝ) :
    ContinuousWithinAt (truncNegTail T n) (Ici x) x := by
  set a : ℝ := 1 / ((n : ℝ) + 2)
  have ha : 0 < a := by positivity
  rcases lt_or_ge x a with hxa | hax
  · have hev : truncNegTail T n =ᶠ[𝓝[Ici x] x] fun _ ↦ -T a := by
      filter_upwards [Ico_mem_nhdsGE hxa] with y hy
      dsimp only [truncNegTail]
      rw [max_eq_right hy.2.le]
    have hval : truncNegTail T n x = -T a := by
      dsimp only [truncNegTail]
      rw [max_eq_right hxa.le]
    rw [ContinuousWithinAt, hval]
    exact tendsto_const_nhds.congr' hev.symm
  · have hx_pos : 0 < x := lt_of_lt_of_le ha hax
    have hev : truncNegTail T n =ᶠ[𝓝[Ici x] x] fun y ↦ -T y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      dsimp only [truncNegTail]
      rw [max_eq_left (le_trans hax hy)]
    have hval : truncNegTail T n x = -T x := by
      dsimp only [truncNegTail]
      rw [max_eq_left hax]
    rw [ContinuousWithinAt, hval]
    exact (hT_rc x hx_pos).neg.tendsto.congr' hev.symm

private noncomputable def stieltjesNegTail (T : ℝ → ℝ) (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) (n : ℕ) : StieltjesFunction ℝ where
  toFun := truncNegTail T n
  mono' := truncNegTail_mono hT_anti n
  right_continuous' := truncNegTail_right_continuous hT_rc n

private lemma stieltjesNegTail_measure_Ioc {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) (n : ℕ) {u v : ℝ}
    (hu : 1 / ((n : ℝ) + 2) ≤ u) (huv : u ≤ v) :
    (stieltjesNegTail T hT_anti hT_rc n).measure (Ioc u v) = ENNReal.ofReal (T u - T v) := by
  rw [StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (truncNegTail T n v - truncNegTail T n u) = _
  dsimp only [truncNegTail]
  rw [max_eq_left hu, max_eq_left (le_trans hu huv)]
  ring_nf

private lemma stieltjesNegTail_measure_Ioi {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) (hT_zero : Tendsto T atTop (𝓝 0))
    (n : ℕ) {t : ℝ} (ht : 1 / ((n : ℝ) + 2) ≤ t) :
    (stieltjesNegTail T hT_anti hT_rc n).measure (Ioi t) = ENNReal.ofReal (T t) := by
  have hlim : Tendsto (stieltjesNegTail T hT_anti hT_rc n) atTop (𝓝 0) := by
    have hev : (stieltjesNegTail T hT_anti hT_rc n : ℝ → ℝ) =ᶠ[atTop] fun x ↦ -T x := by
      filter_upwards [eventually_ge_atTop (1 / ((n : ℝ) + 2))] with x hx
      change truncNegTail T n x = -T x
      dsimp only [truncNegTail]
      rw [max_eq_left hx]
    simpa using hT_zero.neg.congr' hev.symm
  rw [(stieltjesNegTail T hT_anti hT_rc n).measure_Ioi hlim t]
  change ENNReal.ofReal (0 - truncNegTail T n t) = _
  dsimp only [truncNegTail]
  rw [max_eq_left ht, zero_sub, neg_neg]

private lemma sum_ofReal_tail_diff {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0)) (K : ℕ) :
    ∑ n ∈ Finset.range K,
      ENNReal.ofReal (T (1 / ((n : ℝ) + 2)) - T (1 / ((n : ℝ) + 1))) =
      ENNReal.ofReal (T (1 / ((K : ℝ) + 1)) - T 1) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 0 ≤ T (1 / ((m : ℝ) + 1)) - T 1 := by
      refine sub_nonneg.mpr (hT_anti (div_pos zero_lt_one (by positivity)) zero_lt_one ?_)
      rw [div_le_one (by positivity)]; linarith
    have h2 : 0 ≤ T (1 / ((m : ℝ) + 2)) - T (1 / ((m : ℝ) + 1)) := by
      refine sub_nonneg.mpr
        (hT_anti (div_pos zero_lt_one (by positivity)) (div_pos zero_lt_one (by positivity)) ?_)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [← ENNReal.ofReal_add h1 h2]
    congr 1
    push_cast
    ring_nf

/-- The positive Stieltjes measure $\nu_T$ on $(0, \infty)$ associated to an antitone,
right-continuous tail function $T : (0, \infty) \to [0, \infty)$ vanishing at $\infty$,
characterized by $\nu_T((t, \infty)) = T(t)$ for all $t > 0$. -/
noncomputable def tailStieltjesMeasure (T : ℝ → ℝ) (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) : Measure ℝ :=
  Measure.sum (fun n : ℕ ↦
    (stieltjesNegTail T hT_anti hT_rc n).measure.restrict
      (Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)))) +
    (stieltjesNegTail T hT_anti hT_rc 0).measure.restrict (Ioi 1)

/-- The Stieltjes tail measure $\nu_T$ assigns measure zero to $(-\infty, 0]$. -/
theorem tailStieltjesMeasure_Iic_zero {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) :
    tailStieltjesMeasure T hT_anti hT_rc (Iic 0) = 0 := by
  rw [tailStieltjesMeasure, add_apply, Measure.sum_apply _ measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  have h1 : (∑' n : ℕ, ((stieltjesNegTail T hT_anti hT_rc n).measure.restrict
      (Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)))) (Iic 0)) = 0 := by
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    rw [Measure.restrict_apply measurableSet_Iic]
    have hdisj : Iic 0 ∩ Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro hx0 hlo _
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [hdisj, measure_empty]
  have h2 : Iic (0 : ℝ) ∩ Ioi 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro hx0 hx1
    linarith
  rw [h1, zero_add, h2, measure_empty]

/-- For every $t > 0$, $\nu_T((t, \infty)) = T(t)$. -/
theorem tailStieltjesMeasure_Ioi {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t)
    (hT_nonneg : ∀ t > 0, 0 ≤ T t) (hT_zero : Tendsto T atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    tailStieltjesMeasure T hT_anti hT_rc (Ioi t) = ENNReal.ofReal (T t) := by
  rcases le_or_gt 1 t with h1t | ht1
  -- Case 1: `t ≥ 1`, where only the `(1, ∞)` Stieltjes piece contributes.
  · have hsum0 : Measure.sum (fun n : ℕ ↦
        (stieltjesNegTail T hT_anti hT_rc n).measure.restrict
          (Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)))) (Ioi t) = 0 := by
      rw [Measure.sum_apply _ measurableSet_Ioi]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      rw [Measure.restrict_apply measurableSet_Ioi]
      have hdisj : Ioi t ∩ Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro htx _ hxn
        have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
      rw [hdisj, measure_empty]
    rw [tailStieltjesMeasure, add_apply, hsum0, zero_add,
      Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi h1t)]
    exact stieltjesNegTail_measure_Ioi hT_anti hT_rc hT_zero 0 (by linarith)
  -- Case 2: `0 < t < 1`, decomposing `(t, ∞)` across the reciprocal partition.
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
    have hN_pos : (1 : ℝ) / ((N : ℝ) + 1) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (N : ℝ) * t := (div_lt_iff₀ ht).mp hN
      linarith
    clear hN
    have hex : ∃ K : ℕ, 1 / ((K : ℝ) + 2) ≤ t ∧ t < 1 / ((K : ℝ) + 1) := by
      induction N with
      | zero =>
        simp only [Nat.cast_zero, zero_add, div_one] at hN_pos
        linarith
      | succ m ih =>
        by_cases hm : 1 / ((m : ℝ) + 1) ≤ t
        · exact ih hm
        · push Not at hm
          have hlo : 1 / ((m : ℝ) + 2) ≤ t := by
            have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
            rwa [hcast] at hN_pos
          exact ⟨m, hlo, hm⟩
    rcases hex with ⟨K, hK_lo, hK_hi⟩
    rw [tailStieltjesMeasure, add_apply, Measure.sum_apply _ measurableSet_Ioi]
    have h_gt : ∀ n : ℕ, K < n →
        (stieltjesNegTail T hT_anti hT_rc n).measure.restrict
          (Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) (Ioi t) = 0 := by
      intro n hn
      rw [Measure.restrict_apply measurableSet_Ioi]
      have hdisj : Ioi t ∩ Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        intro htx _ hxn
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 2) := by
          have hk_le : (K : ℝ) + 2 ≤ (n : ℝ) + 1 := by
            have : K + 2 ≤ n + 1 := by omega
            exact_mod_cast this
          exact one_div_le_one_div_of_le (by positivity) hk_le
        linarith
      rw [hdisj, measure_empty]
    rw [tsum_eq_sum (s := Finset.range (K + 1)) (fun n hn ↦ h_gt n (by simp at hn; omega))]
    rw [Finset.sum_range_succ]
    have h_lt : ∀ n ∈ Finset.range K,
        (stieltjesNegTail T hT_anti hT_rc n).measure.restrict
          (Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) (Ioi t) =
          ENNReal.ofReal (T (1 / ((n : ℝ) + 2)) - T (1 / ((n : ℝ) + 1))) := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [Measure.restrict_apply measurableSet_Ioi]
      have hsub : Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) ⊆ Ioi t := by
        intro x hx
        simp only [mem_Ioc, mem_Ioi] at hx ⊢
        have hle : 1 / ((K : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) := by
          have hk_le : (n : ℝ) + 2 ≤ (K : ℝ) + 1 := by
            have : n + 2 ≤ K + 1 := by omega
            exact_mod_cast this
          exact one_div_le_one_div_of_le (by positivity) hk_le
        linarith
      rw [inter_eq_right.mpr hsub]
      refine stieltjesNegTail_measure_Ioc hT_anti hT_rc n le_rfl ?_
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Finset.sum_congr rfl h_lt]
    have h_K : (stieltjesNegTail T hT_anti hT_rc K).measure.restrict
        (Ioc (1 / ((K : ℝ) + 2)) (1 / ((K : ℝ) + 1))) (Ioi t) =
        ENNReal.ofReal (T t - T (1 / ((K : ℝ) + 1))) := by
      rw [Measure.restrict_apply measurableSet_Ioi]
      have hinter : Ioi t ∩ Ioc (1 / ((K : ℝ) + 2)) (1 / ((K : ℝ) + 1)) =
          Ioc t (1 / ((K : ℝ) + 1)) := by
        ext x
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        constructor
        · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨hx1, lt_of_le_of_lt hK_lo hx1, hx2⟩
      rw [hinter]
      exact stieltjesNegTail_measure_Ioc hT_anti hT_rc K hK_lo hK_hi.le
    rw [h_K]
    have h_top : (stieltjesNegTail T hT_anti hT_rc 0).measure.restrict (Ioi 1) (Ioi t) =
        ENNReal.ofReal (T 1) := by
      rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ht1.le)]
      exact stieltjesNegTail_measure_Ioi hT_anti hT_rc hT_zero 0 (by norm_num)
    rw [h_top, sum_ofReal_tail_diff hT_anti K]
    have ha : 0 ≤ T (1 / ((K : ℝ) + 1)) - T 1 := by
      refine sub_nonneg.mpr (hT_anti (div_pos zero_lt_one (by positivity)) zero_lt_one ?_)
      rw [div_le_one (by positivity)]; linarith
    have hb : 0 ≤ T t - T (1 / ((K : ℝ) + 1)) :=
      sub_nonneg.mpr (hT_anti ht (div_pos zero_lt_one (by positivity)) hK_hi.le)
    have hc : 0 ≤ T 1 := hT_nonneg 1 zero_lt_one
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc]
    congr 1
    ring

private lemma setLIntegral_Ioi_ofReal_eq_lintegral_measure {ν : Measure ℝ} {H : ℝ → ℝ}
    (hH_nonneg : ∀ t > 0, 0 ≤ H t) (hH_meas : Measurable H) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (H t) ∂ν =
      ∫⁻ s in Ioi 0, ν (Ioi 0 ∩ {t | s < H t}) ∂volume := by
  have h_nn : (0 : ℝ → ℝ) ≤ᵐ[ν.restrict (Ioi 0)] H :=
    ae_restrict_of_forall_mem measurableSet_Ioi hH_nonneg
  rw [lintegral_eq_lintegral_meas_lt (ν.restrict (Ioi 0)) h_nn hH_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hH_meas), inter_comm]

/-- Monotone Stieltjes tail comparison inequality: if $T[f](t) \le T(t)$ for all $t > 0$ and
$H : [0, \infty) \to [0, \infty)$ is measurable, non-decreasing on $(0, \infty)$, and vanishes at
$0$ with $\lim_{t \to 0^+} H(t) = 0$, then
$\int_X H(|f(x)|)\,\mu(dx) \le \int_{(0,\infty)} H(t)\,d\nu_T(t)$. -/
theorem lintegral_comp_abs_le_lintegral_tailStieltjes {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEMeasurable f μ)
    {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t)
    (hT_nonneg : ∀ t > 0, 0 ≤ T t) (hT_zero : Tendsto T atTop (𝓝 0))
    (htail : ∀ t > 0, tailMeasure μ f t ≤ ENNReal.ofReal (T t))
    {H : ℝ → ℝ} (hH0 : H 0 = 0) (hH_nonneg : ∀ t > 0, 0 ≤ H t)
    (hH_mono : MonotoneOn H (Ioi 0)) (hH_meas : Measurable H)
    (hH_lim : Tendsto H (𝓝[>] 0) (𝓝 0)) :
    ∫⁻ x, ENNReal.ofReal (H (|f x|)) ∂μ ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (H t) ∂(tailStieltjesMeasure T hT_anti hT_rc) := by
  let νf : Measure ℝ := (μ.restrict {x | 0 < ‖f x‖}).map (fun x ↦ ‖f x‖)
  let νT : Measure ℝ := tailStieltjesMeasure T hT_anti hT_rc
  -- Step 1: pushforward `μ|_{|f| > 0}` along `|f|` to `νf` on `(0, ∞)`.
  have h_push : ∫⁻ x, ENNReal.ofReal (H (|f x|)) ∂μ =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (H t) ∂νf := by
    have hsplit : ∫⁻ x, ENNReal.ofReal (H (|f x|)) ∂μ =
        ∫⁻ x in {x | 0 < ‖f x‖}, ENNReal.ofReal (H (‖f x‖)) ∂μ := by
      have hnull : NullMeasurableSet {x : α | 0 < ‖f x‖} μ :=
        nullMeasurableSet_lt aemeasurable_const hf.norm
      rw [← lintegral_add_compl₀ _ hnull]
      have hcompl : ∫⁻ x in {x | 0 < ‖f x‖}ᶜ, ENNReal.ofReal (H (|f x|)) ∂μ = 0 := by
        have hzero : EqOn (fun x ↦ ENNReal.ofReal (H (|f x|))) (fun _ ↦ 0)
            {x : α | 0 < ‖f x‖}ᶜ := by
          intro x hx
          simp only [mem_compl_iff, mem_ofPred_eq, not_lt, Real.norm_eq_abs] at hx
          have habs0 : |f x| = 0 := le_antisymm hx (abs_nonneg _)
          simp [habs0, hH0]
        rw [setLIntegral_congr_fun₀ hnull.compl hzero, lintegral_zero]
      rw [hcompl, add_zero]
      rfl
    have h_full : ∫⁻ x in {x | 0 < ‖f x‖}, ENNReal.ofReal (H (‖f x‖)) ∂μ =
        ∫⁻ t, ENNReal.ofReal (H t) ∂νf := by
      dsimp only [νf]
      rw [lintegral_map' (f := fun t ↦ ENNReal.ofReal (H t))
        (ENNReal.measurable_ofReal.comp hH_meas).aemeasurable hf.norm.restrict]
    have h_compl_zero : νf (Ioi (0 : ℝ))ᶜ = 0 := by
      dsimp only [νf]
      rw [Measure.map_apply_of_aemeasurable hf.norm.restrict measurableSet_Ioi.compl,
        Measure.restrict_apply₀' (nullMeasurableSet_lt aemeasurable_const hf.norm)]
      have hemp : (fun x ↦ ‖f x‖) ⁻¹' (Ioi (0 : ℝ))ᶜ ∩ {x | 0 < ‖f x‖} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_Ioi, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_and]
        exact fun h1 h2 ↦ h1 h2
      rw [hemp, measure_empty]
    rw [hsplit, h_full, ← lintegral_add_compl _ measurableSet_Ioi,
      setLIntegral_measure_zero _ _ h_compl_zero, add_zero]
  have h_νf_Ioi : ∀ r > 0, νf (Ioi r) = tailMeasure μ f r := by
    intro r hr
    dsimp only [νf]
    rw [Measure.map_apply_of_aemeasurable hf.norm.restrict measurableSet_Ioi,
      Measure.restrict_apply₀' (nullMeasurableSet_lt aemeasurable_const hf.norm)]
    rw [tailMeasure_def]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, Real.norm_eq_abs]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_trans hr h⟩⟩
  -- Step 2: apply the layer-cake identity on `(0, ∞)` to both `νf` and `νT`.
  rw [h_push, setLIntegral_Ioi_ofReal_eq_lintegral_measure hH_nonneg hH_meas,
    setLIntegral_Ioi_ofReal_eq_lintegral_measure hH_nonneg hH_meas]
  -- Step 3: compare superlevel set measures `{t > 0 | s < H t}` pointwise for `s > 0`.
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  rw [mem_Ioi] at hs
  set E : Set ℝ := Ioi 0 ∩ {t | s < H t}
  rcases E.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.le⟩
    set u : ℝ := sInf E
    have hu_pos : 0 < u := by
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hH_lim s hs
      refine lt_of_lt_of_le (half_pos hδ_pos) (le_csInf hne fun t ht ↦ ?_)
      by_contra hlt
      push Not at hlt
      have hdist : dist (H t) 0 < s := hδ ht.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hH_nonneg t ht.1)] at hdist
      linarith [show s < H t from ht.2]
    have h_Ioi_sub : Ioi u ⊆ E := by
      intro t ht
      rw [mem_Ioi] at ht
      obtain ⟨t₀, ht₀E, ht₀t⟩ := exists_lt_of_csInf_lt hne ht
      have ht_pos : 0 < t := lt_trans hu_pos ht
      refine ⟨ht_pos, lt_of_lt_of_le ht₀E.2 (hH_mono ht₀E.1 ht_pos ht₀t.le)⟩
    have h_sub_Ici : E ⊆ Ici u := fun t ht ↦ csInf_le hE_bdd ht
    by_cases hu_mem : u ∈ E
    · have hE_eq : E = Ici u := Subset.antisymm h_sub_Ici fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact hu_mem
        · exact h_Ioi_sub hlt
      rw [hE_eq]
      let r : ℕ → ℝ := fun n ↦ u * (1 - 1 / ((n : ℝ) + 2))
      have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
        dsimp only [r]
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith
      have hr_lt : ∀ n : ℕ, r n < u := fun n ↦ by
        dsimp only [r]
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      have hr_mono : Monotone r := fun m n hmn ↦ by
        dsimp only [r]
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by gcongr
        nlinarith
      have hr_lim : Tendsto r atTop (𝓝 u) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
              (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
            ext n
            simp [Function.comp_apply, Nat.cast_add]
            ring
          rw [h2]
          exact h1.comp (tendsto_add_atTop_nat 1)
        have hmul : Tendsto (fun n : ℕ ↦ u * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (u * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
        simpa [r] using hmul
      have hinter_eq : (⋂ n : ℕ, Ioi (r n)) = Ici u := by
        ext t
        simp only [mem_iInter, mem_Ioi, mem_Ici]
        exact ⟨fun h ↦ le_of_tendsto' hr_lim fun n ↦ (h n).le,
               fun h n ↦ lt_of_lt_of_le (hr_lt n) h⟩
      have h_tendsto_T : Tendsto (fun n : ℕ ↦ νT (Ioi (r n))) atTop (𝓝 (νT (Ici u))) := by
        rw [← hinter_eq]
        refine tendsto_measure_iInter_atTop (fun _ ↦ nullMeasurableSet_Ioi)
          (fun m n hmn ↦ Ioi_subset_Ioi (hr_mono hmn)) ⟨0, ?_⟩
        dsimp only [νT]
        rw [tailStieltjesMeasure_Ioi hT_anti hT_rc hT_nonneg hT_zero (hr_pos 0)]
        exact ENNReal.ofReal_ne_top
      refine ge_of_tendsto' h_tendsto_T fun n ↦ ?_
      calc
        νf (Ici u) ≤ νf (Ioi (r n)) := measure_mono (Ici_subset_Ioi.mpr (hr_lt n))
        _ = tailMeasure μ f (r n) := h_νf_Ioi (r n) (hr_pos n)
        _ ≤ ENNReal.ofReal (T (r n)) := htail (r n) (hr_pos n)
        _ = νT (Ioi (r n)) :=
          (tailStieltjesMeasure_Ioi hT_anti hT_rc hT_nonneg hT_zero (hr_pos n)).symm
    · have hE_eq : E = Ioi u := by
        refine Subset.antisymm (fun t ht ↦ ?_) h_Ioi_sub
        rcases eq_or_lt_of_le (h_sub_Ici ht) with rfl | hlt
        · exact absurd ht hu_mem
        · exact hlt
      rw [hE_eq, h_νf_Ioi u hu_pos]
      rw [tailStieltjesMeasure_Ioi hT_anti hT_rc hT_nonneg hT_zero hu_pos]
      exact htail u hu_pos

/-- Monotone Stieltjes tail comparison inequality assuming only monotonicity of `H` on `(0, ∞)`
(which yields Borel measurability on `(0, ∞)` without constraining `(-∞, 0)`) and deriving
non-negativity of `T` and `H` from `hT_anti`/`hT_zero` and `hH_mono`/`hH_lim`. -/
theorem lintegral_comp_abs_le_lintegral_tailStieltjes_of_monotoneOn {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : AEMeasurable f μ)
    {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) (hT_zero : Tendsto T atTop (𝓝 0))
    (htail : ∀ t > 0, tailMeasure μ f t ≤ ENNReal.ofReal (T t))
    {H : ℝ → ℝ} (hH0 : H 0 = 0) (hH_mono : MonotoneOn H (Ioi 0))
    (hH_lim : Tendsto H (𝓝[>] 0) (𝓝 0)) :
    ∫⁻ x, ENNReal.ofReal (H (|f x|)) ∂μ ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (H t) ∂(tailStieltjesMeasure T hT_anti hT_rc) := by
  have hT_nonneg : ∀ t > 0, 0 ≤ T t := fun t ht ↦
    le_of_tendsto hT_zero (mem_of_superset (eventually_ge_atTop t) fun s hs ↦
      hT_anti (mem_Ioi.mpr ht) (mem_Ioi.mpr (lt_of_lt_of_le ht hs)) hs)
  have hH_nonneg : ∀ t > 0, 0 ≤ H t := fun t ht ↦
    le_of_tendsto hH_lim (mem_of_superset (Ioo_mem_nhdsGT ht) fun s hs ↦
      hH_mono (mem_Ioi.mpr hs.1) (mem_Ioi.mpr ht) hs.2.le)
  let H' : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else H t
  have hH'_mono_all : Monotone H' := by
    intro a b hab
    dsimp only [H']
    split_ifs with ha hb hb
    · exact le_rfl
    · exact hH_nonneg b (not_le.mp hb)
    · exact absurd (hab.trans hb) ha
    · exact hH_mono (mem_Ioi.mpr (not_le.mp ha)) (mem_Ioi.mpr (not_le.mp hb)) hab
  have hH'_lim : Tendsto H' (𝓝[>] 0) (𝓝 0) := by
    refine hH_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [H', not_le.mpr ht, ↓reduceIte]
  have hH'_cmp := lintegral_comp_abs_le_lintegral_tailStieltjes hf hT_anti hT_rc hT_nonneg
    hT_zero htail (by simp [H']) (fun t ht ↦ by simp [H', not_le.mpr ht, hH_nonneg t ht])
    (hH'_mono_all.monotoneOn _) hH'_mono_all.measurable hH'_lim
  have hlhs : (fun x ↦ ENNReal.ofReal (H' |f x|)) = fun x ↦ ENNReal.ofReal (H |f x|) := by
    ext x
    dsimp only [H']
    split_ifs with hfx
    · have habs : |f x| = 0 := le_antisymm hfx (abs_nonneg _)
      rw [habs, hH0]
    · rfl
  have hrhs : EqOn (fun t ↦ ENNReal.ofReal (H' t)) (fun t ↦ ENNReal.ofReal (H t)) (Ioi 0) := by
    intro t ht
    simp only [H', not_le.mpr (mem_Ioi.mp ht), ↓reduceIte]
  rw [hlhs, setLIntegral_congr_fun measurableSet_Ioi hrhs] at hH'_cmp
  exact hH'_cmp

-- `lintegral_comp_abs_le_lintegral_tailStieltjes_of_monotoneOn` applies directly to any
-- `IsYoungOrlicz N` without extra measurability assumptions.
example {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : AEMeasurable f μ)
    {T : ℝ → ℝ} (hT_anti : AntitoneOn T (Ioi 0))
    (hT_rc : ∀ t > 0, ContinuousWithinAt T (Ici t) t) (hT_zero : Tendsto T atTop (𝓝 0))
    (htail : ∀ t > 0, tailMeasure μ f t ≤ ENNReal.ofReal (T t))
    {N : ℝ → ℝ} (hN : IsYoungOrlicz N) :
    ∫⁻ x, ENNReal.ofReal (N (|f x|)) ∂μ ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (N t) ∂(tailStieltjesMeasure T hT_anti hT_rc) := by
  have hN_lim : Tendsto N (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hN.continuousOn 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    rwa [hN.map_zero] at h0
  exact lintegral_comp_abs_le_lintegral_tailStieltjes_of_monotoneOn hf hT_anti hT_rc hT_zero
    htail hN.map_zero (hN.monoOn.mono Ioi_subset_Ici_self) hN_lim

-- The quadratic profile `N u = u ^ 2` satisfies `IsYoungOrlicz`.
example : IsYoungOrlicz (fun u : ℝ ↦ u ^ 2) := by
  refine ⟨by norm_num, (continuous_id.pow 2).continuousOn, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only
    nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
  · have heq : (fun u : ℝ ↦ u ^ 2 / u) =ᶠ[𝓝[>] (0 : ℝ)] id := by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp only [id]
      field_simp [hu.ne']
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' heq.symm
  · have heq : (fun u : ℝ ↦ u ^ 2 / u) =ᶠ[atTop] id := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      dsimp only [id]
      field_simp [hu.ne']
    exact tendsto_id.congr' heq.symm

-- Example of `memOrlicz_ofReal_of_lintegral_div_lt_top` on `Measure.dirac 0`.
example : MemOrlicz (fun u : ℝ≥0 ↦ ENNReal.ofReal ((u : ℝ) ^ 2)) (fun _ : ℝ ↦ (1 : ℝ))
    (Measure.dirac (0 : ℝ)) := by
  refine memOrlicz_ofReal_of_lintegral_div_lt_top (by norm_num)
    (continuous_id.pow 2).continuousOn
    (fun a ha b _ hab ↦ pow_le_pow_left₀ (mem_Ici.mp ha) hab 2)
    aestronglyMeasurable_const (K := 1) zero_lt_one ?_
  rw [lintegral_dirac' _ measurable_const]
  exact ENNReal.ofReal_lt_top

-- Exponential tail profile `T t = Real.exp (1 - t)` gives Stieltjes tail comparison on
-- `Measure.dirac 0` for `f _ = 1` and `H t = t ^ 2`.
example :
    ∫⁻ x : ℝ, ENNReal.ofReal ((fun _ : ℝ ↦ (1 : ℝ)) x ^ 2) ∂(Measure.dirac (0 : ℝ)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2)
        ∂(tailStieltjesMeasure (fun t : ℝ ↦ Real.exp (1 - t))
          (fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (sub_le_sub_left hab 1))
          (fun _ _ ↦ (Real.continuous_exp.comp (continuous_const.sub continuous_id))
            |>.continuousWithinAt)) := by
  have hf : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (Measure.dirac (0 : ℝ)) := aemeasurable_const
  have hT_anti : AntitoneOn (fun t : ℝ ↦ Real.exp (1 - t)) (Ioi 0) := fun _ _ _ _ hab ↦
    Real.exp_le_exp.mpr (sub_le_sub_left hab 1)
  have hT_rc : ∀ t > 0, ContinuousWithinAt (fun t : ℝ ↦ Real.exp (1 - t)) (Ici t) t :=
    fun _ _ ↦ (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousWithinAt
  have hT_nonneg : ∀ t > 0, 0 ≤ Real.exp (1 - t) := fun t _ ↦ (Real.exp_pos _).le
  have hT_zero : Tendsto (fun t : ℝ ↦ Real.exp (1 - t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ 1 tendsto_neg_atTop_atBot)
  have htail : ∀ t > 0,
      tailMeasure (Measure.dirac (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t ≤
        ENNReal.ofReal (Real.exp (1 - t)) := by
    intro t _
    rw [tailMeasure_def,
      Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_const)]
    by_cases ht1 : t < |(1 : ℝ)|
    · rw [Set.indicator_of_mem (show (0 : ℝ) ∈ {_x : ℝ | t < |(1 : ℝ)|} from ht1), Pi.one_apply]
      rw [abs_one] at ht1
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by linarith))
    · rw [Set.indicator_of_notMem (show (0 : ℝ) ∉ {_x : ℝ | t < |(1 : ℝ)|} from ht1)]
      exact zero_le
  have hH_mono : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Ioi 0) := fun a ha b _ hab ↦
    pow_le_pow_left₀ (le_of_lt (mem_Ioi.mp ha)) hab 2
  have hH_lim : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ t ^ 2) 0 := (continuous_id.pow 2).continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hcmp := lintegral_comp_abs_le_lintegral_tailStieltjes hf hT_anti hT_rc hT_nonneg hT_zero
    htail (by norm_num) (fun t _ ↦ sq_nonneg t) hH_mono (continuous_id.pow 2).measurable hH_lim
  simpa [abs_one] using hcmp

-- `IsYoungOrlicz` does not require convexity, as shown by the piecewise non-convex profile
-- `N(u) = 3 u^2` (`u ≤ 1`), `u + 2` (`1 < u ≤ 2`), `u^2` (`2 < u`).
example :
    let N : ℝ → ℝ := fun u ↦ if u ≤ 1 then 3 * u ^ 2 else if u ≤ 2 then u + 2 else u ^ 2
    IsYoungOrlicz N ∧ ¬ ConvexOn ℝ (Ici 0) N := by
  dsimp only
  set N : ℝ → ℝ := fun u ↦ if u ≤ 1 then 3 * u ^ 2 else if u ≤ 2 then u + 2 else u ^ 2
  refine ⟨⟨by simp [N], ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hcont2 : Continuous (fun u : ℝ ↦ if u ≤ 2 then u + 2 else u ^ 2) :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ by
        rw [hx]; norm_num
    have hcont : Continuous N := by
      refine Continuous.if_le (by fun_prop) hcont2 continuous_id continuous_const fun x hx ↦ ?_
      have hx1 : x = 1 := hx
      rw [hx1]
      norm_num
    exact hcont.continuousOn
  · intro a ha b _ hab
    have ha0 : 0 ≤ a := mem_Ici.mp ha
    dsimp only [N]
    split_ifs <;> nlinarith
  · have heq : (fun u : ℝ ↦ N u / u) =ᶠ[𝓝[>] (0 : ℝ)] fun u ↦ 3 * u := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with u hu
      have hu1 : u ≤ 1 := hu.2.le
      simp only [N, hu1, ↓reduceIte]
      field_simp [hu.1.ne']
    have hlim : Tendsto (fun u : ℝ ↦ 3 * u) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ (3 : ℝ) * u) := continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' heq.symm
  · have heq : (fun u : ℝ ↦ N u / u) =ᶠ[atTop] id := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with u hu
      have hu1 : ¬ u ≤ 1 := not_le.mpr (by linarith)
      have hu2 : ¬ u ≤ 2 := not_le.mpr hu
      simp only [N, hu1, hu2, ↓reduceIte, id]
      field_simp [(by linarith : (0 : ℝ) < u).ne']
    exact tendsto_id.congr' heq.symm
  · intro hconv
    have hc := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc
    norm_num [N] at hc

end StieltjesComparison

end PaperLib.MeasureTheory
