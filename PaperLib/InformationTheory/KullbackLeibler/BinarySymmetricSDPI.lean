module

public import PaperLib.InformationTheory.KullbackLeibler.PostSDPI

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Post-Processing Strong Data-Processing Inequality for Binary Symmetric Channels

This module proves the universal input-free post-processing strong data-processing inequality and
exact contraction-coefficient evaluation for the binary symmetric channel $\mathrm{BSC}(\delta)$
with crossover probability $\delta \in [0, 1]$ (Polyanskiy and Wu 2025, *Information Theory: From
Coding to Learning*, Cambridge University Press):

1. **Serial composition**: the cascade of $\mathrm{BSC}(\delta)$ and $\mathrm{BSC}(\varepsilon)$ is
   $\mathrm{BSC}(\delta(1 - \varepsilon) + (1 - \delta)\varepsilon)$.
2. **Universal post-processing SDPI**: for every $\delta \in [0, 1]$, input distribution
   $p : \mathrm{PMF}\,\mathrm{Bool}$, and post-processing channel $V : \mathrm{DiscreteChannel}\,
   \mathrm{Bool}\,U$ into any finite alphabet $U$,
   $$I(p, \mathrm{BSC}(\delta) \circ V) \le (1 - 2\delta)^2\, I(p\,\mathrm{BSC}(\delta), V),$$
   together with its finite-mixture (conditional) form and $\delta = 1/4$ specializations with
   contraction factor $1/4$.
3. **Exact contraction coefficients**: on every finite nontrivial auxiliary alphabet $U$,
   $$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta); U) = (1 - 2\delta)^2,$$
   and taking the supremum over all finite auxiliary alphabets yields
   $$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta)) = (1 - 2\delta)^2,$$
   with $\delta = 1/4$ specializations equal to $1/4$.

All results are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.channelComp_binarySymmetricChannel`.
* `InformationTheory.channelMutualInfo_channelComp_binarySymmetricChannel_le`,
  `InformationTheory.channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le`,
  `InformationTheory.sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_le`,
  `InformationTheory.sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le`.
* `InformationTheory.postSDPICoeff_binarySymmetricChannel_le`,
  `InformationTheory.postSDPICoeff_binarySymmetricChannel`,
  `InformationTheory.postSDPICoeffSup_binarySymmetricChannel`,
  `InformationTheory.postSDPICoeff_binarySymmetricChannel_quarter`,
  `InformationTheory.postSDPICoeffSup_binarySymmetricChannel_quarter`.

## Formalization notes

None.

## References

* Chun Hei Michael Shiu, *Counterexample to a Proposed Capacity Characterization of the Relay
  Channel*, arXiv:2609.18727 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Composition of binary symmetric channels and binary posterior entropy expansion -/

section BinaryChannelCalculus

/-- Serial composition of `binarySymmetricChannel δ hδ0 hδ1` and
`binarySymmetricChannel ε hε0 hε1` is a binary symmetric channel with effective crossover
probability `δ * (1 - ε) + (1 - δ) * ε`. -/
theorem channelComp_binarySymmetricChannel (δ ε : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelComp (binarySymmetricChannel δ hδ0 hδ1) (binarySymmetricChannel ε hε0 hε1) =
      binarySymmetricChannel (δ * (1 - ε) + (1 - δ) * ε)
        (by nlinarith) (by nlinarith) := by
  funext x; ext z
  apply (ENNReal.toReal_eq_toReal_iff'
    ((channelComp _ _ x).apply_ne_top z) ((binarySymmetricChannel _ _ _ x).apply_ne_top z)).mp
  rw [toReal_channelComp_apply, toReal_binarySymmetricChannel_apply]
  simp_rw [toReal_binarySymmetricChannel_apply]
  cases x <;> cases z <;> simp <;> ring

private lemma toReal_bool_false (q : PMF Bool) :
    (q false).toReal = 1 - (q true).toReal := by
  have h := q.sum_toReal_eq_one; rw [Fintype.sum_bool] at h; linarith

private lemma toReal_bool_mem_Icc (q : PMF Bool) (b : Bool) :
    (q b).toReal ∈ Icc (0 : ℝ) 1 := by
  have h := q.sum_toReal_eq_one; rw [Fintype.sum_bool] at h
  have ht : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
  have hf : 0 ≤ (q false).toReal := ENNReal.toReal_nonneg
  cases b <;> constructor <;> linarith

private lemma pmfShannonEntropyReal_bool (q : PMF Bool) :
    pmfShannonEntropyReal q = Real.binEntropy (q true).toReal := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, toReal_bool_false,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma negMulLog_add_negMulLog_sub_add {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    Real.negMulLog w₁ + Real.negMulLog w₂ - Real.negMulLog (w₁ + w₂) =
      (w₁ + w₂) * Real.binEntropy (w₁ / (w₁ + w₂)) := by
  rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with h0 | hpos
  · have hw₁0 : w₁ = 0 := by linarith
    have hw₂0 : w₂ = 0 := by linarith
    simp [hw₁0, hw₂0]
  · have h1 : w₁ = (w₁ + w₂) * (w₁ / (w₁ + w₂)) := (mul_div_cancel₀ w₁ hpos.ne').symm
    have h2 : w₂ = (w₁ + w₂) * (1 - w₁ / (w₁ + w₂)) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ w₁ hpos.ne']; ring
    have h1' := Real.negMulLog_mul (w₁ + w₂) (w₁ / (w₁ + w₂))
    have h2' := Real.negMulLog_mul (w₁ + w₂) (1 - w₁ / (w₁ + w₂))
    rw [← h1] at h1'; rw [← h2] at h2'
    rw [h1', h2', Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; ring

/-- Posterior binary-entropy decomposition of `Real.log 2 * channelMutualInfo q K` for a binary
input distribution `q : PMF Bool` and a discrete channel `K : DiscreteChannel Bool U`. -/
private lemma log_two_mul_channelMutualInfo_bool {U : Type*} [Fintype U]
    (q : PMF Bool) (K : DiscreteChannel Bool U) :
    Real.log 2 * channelMutualInfo q K =
      Real.binEntropy (q true).toReal -
        ∑ u : U, (channelOutputPMF q K u).toReal *
          Real.binEntropy ((q true).toReal * (K true u).toReal /
            (channelOutputPMF q K u).toReal) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [channelMutualInfo_def, mul_div_cancel₀ _ hlog2]
  have hout_u : ∀ u : U, (channelOutputPMF q K u).toReal =
      (q true).toReal * (K true u).toReal + (q false).toReal * (K false u).toReal := fun u ↦ by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
  have hterm : ∀ u : U,
      (channelOutputPMF q K u).toReal *
          Real.binEntropy ((q true).toReal * (K true u).toReal /
            (channelOutputPMF q K u).toReal) =
        Real.negMulLog ((q true).toReal * (K true u).toReal) +
          Real.negMulLog ((q false).toReal * (K false u).toReal) -
          Real.negMulLog (channelOutputPMF q K u).toReal := fun u ↦ by
    rw [hout_u u, ← negMulLog_add_negMulLog_sub_add
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hrow : ∀ x : Bool,
      (∑ u : U, Real.negMulLog ((q x).toReal * (K x u).toReal)) =
        Real.negMulLog (q x).toReal + (q x).toReal * pmfShannonEntropyReal (K x) := fun x ↦ by
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      (K x).sum_toReal_eq_one, one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  rw [hrow true, hrow false, ← pmfShannonEntropyReal_def (channelOutputPMF q K),
    Fintype.sum_bool, ← pmfShannonEntropyReal_bool q, pmfShannonEntropyReal_def q,
    Fintype.sum_bool]
  ring

end BinaryChannelCalculus

/-! ### Pointwise convexity inequality for the binary post-processing kernel -/

section PointwisePostSDPI

/-- Pointwise supporting-line inequality for binary entropy under the Bayesian posterior transform
$q \mapsto a q + b (1 - q)$ of $\mathrm{BSC}(\delta)$, where
$y_0 = p_1 (1 - \delta) + (1 - p_1) \delta$, $a = p_1 (1 - \delta) / y_0$, and
$b = p_1 \delta / (1 - y_0)$. -/
private lemma binEntropy_postSDPI_pointwise {p₁ δ : ℝ}
    (hp0 : 0 < p₁) (hp1 : p₁ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let y₀ := p₁ * (1 - δ) + (1 - p₁) * δ
    let a := p₁ * (1 - δ) / y₀
    let b := p₁ * δ / (1 - y₀)
    let c := (a - b) * (Real.log (1 - p₁) - Real.log p₁) -
      (1 - 2 * δ) ^ 2 * (Real.log (1 - y₀) - Real.log y₀)
    ∀ q ∈ Icc (0 : ℝ) 1,
      Real.binEntropy p₁ - Real.binEntropy (a * q + b * (1 - q)) ≤
        (1 - 2 * δ) ^ 2 * (Real.binEntropy y₀ - Real.binEntropy q) - c * (q - y₀) := by
  intro y₀ a b c
  have hy₀_pos : 0 < y₀ := by dsimp [y₀]; nlinarith
  have hy₀_lt : y₀ < 1 := by
    have : 1 - y₀ = p₁ * δ + (1 - p₁) * (1 - δ) := by dsimp [y₀]; ring
    linarith [show 0 < p₁ * δ + (1 - p₁) * (1 - δ) by nlinarith]
  have h1y₀_pos : 0 < 1 - y₀ := sub_pos.mpr hy₀_lt
  have ha_pos : 0 < a := div_pos (by nlinarith) hy₀_pos
  have ha_lt : a < 1 := (div_lt_one hy₀_pos).mpr (by dsimp [y₀]; nlinarith)
  have hb_pos : 0 < b := div_pos (by nlinarith) h1y₀_pos
  have hb_lt : b < 1 := (div_lt_one h1y₀_pos).mpr (by dsimp [y₀]; nlinarith)
  let L : ℝ → ℝ := fun q ↦ a * q + b * (1 - q)
  have hL_pos : ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) 1 → 0 < L q := fun {q} hq ↦ by
    dsimp [L]
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · linarith
    · linarith [mul_pos ha_pos hq_pos, mul_nonneg hb_pos.le (sub_nonneg.mpr hq.2)]
  have hL_lt : ∀ {q : ℝ}, q ∈ Icc (0 : ℝ) 1 → L q < 1 := fun {q} hq ↦ by
    dsimp [L]
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · linarith
    · linarith [mul_pos (sub_pos.mpr ha_lt) hq_pos,
        mul_nonneg (sub_pos.mpr hb_lt).le (sub_nonneg.mpr hq.2)]
  have hLy₀ : L y₀ = p₁ := by
    dsimp [L, a, b]
    rw [div_mul_cancel₀ _ hy₀_pos.ne', div_mul_cancel₀ _ h1y₀_pos.ne']
    ring
  let Φ : ℝ → ℝ := fun q ↦
    Real.binEntropy (L q) - (1 - 2 * δ) ^ 2 * Real.binEntropy q -
      (Real.binEntropy p₁ - (1 - 2 * δ) ^ 2 * Real.binEntropy y₀ + c * (q - y₀))
  let ψ : ℝ → ℝ := fun q ↦
    (a - b) * (Real.log (1 - L q) - Real.log (L q)) -
      (1 - 2 * δ) ^ 2 * (Real.log (1 - q) - Real.log q) - c
  have hΦ_y₀ : Φ y₀ = 0 := by dsimp [Φ]; rw [hLy₀]; ring
  have hψ_y₀ : ψ y₀ = 0 := by dsimp [ψ, c]; rw [hLy₀]; ring
  have hΦ_cont : Continuous Φ := by dsimp [Φ, L]; fun_prop
  have hL_deriv : ∀ q : ℝ, HasDerivAt L (a - b) q := fun q ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ a * x) (a * 1) q := (hasDerivAt_id q).const_mul a
    have h2 : HasDerivAt (fun x : ℝ ↦ b * (1 - x)) (b * (0 - 1)) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).const_mul b
    exact (h1.add h2).congr_deriv (by ring)
  have hΦ_deriv : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (ψ q) q := fun q hq ↦ by
    have hq_icc : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
    have hLq0 : L q ≠ 0 := (hL_pos hq_icc).ne'
    have hLq1 : L q ≠ 1 := (hL_lt hq_icc).ne
    have h1 : HasDerivAt (fun x ↦ Real.binEntropy (L x))
        ((Real.log (1 - L q) - Real.log (L q)) * (a - b)) q :=
      (Real.hasDerivAt_binEntropy hLq0 hLq1).comp q (hL_deriv q)
    have h2 : HasDerivAt (fun x ↦ (1 - 2 * δ) ^ 2 * Real.binEntropy x)
        ((1 - 2 * δ) ^ 2 * (Real.log (1 - q) - Real.log q)) q :=
      (Real.hasDerivAt_binEntropy hq.1.ne' hq.2.ne).const_mul ((1 - 2 * δ) ^ 2)
    have h3 : HasDerivAt
        (fun x ↦ Real.binEntropy p₁ - (1 - 2 * δ) ^ 2 * Real.binEntropy y₀ + c * (x - y₀))
        (0 + c * (1 - 0)) q :=
      (hasDerivAt_const q _).add (((hasDerivAt_id q).sub (hasDerivAt_const q y₀)).const_mul c)
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp [ψ]; ring)
  have hψ_deriv : ∀ q ∈ Ioo (0 : ℝ) 1,
      HasDerivAt ψ ((1 - 2 * δ) ^ 2 / (q * (1 - q)) - (a - b) ^ 2 / (L q * (1 - L q))) q :=
    fun q hq ↦ by
      have hq_icc : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
      have hLq_pos : 0 < L q := hL_pos hq_icc
      have h1Lq_pos : 0 < 1 - L q := sub_pos.mpr (hL_lt hq_icc)
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
      have hd_log1L : HasDerivAt (fun x ↦ Real.log (1 - L x)) ((0 - (a - b)) / (1 - L q)) q :=
        ((hasDerivAt_const q (1 : ℝ)).sub (hL_deriv q)).log h1Lq_pos.ne'
      have hd_logL : HasDerivAt (fun x ↦ Real.log (L x)) ((a - b) / L q) q :=
        (hL_deriv q).log hLq_pos.ne'
      have hd_log1q : HasDerivAt (fun x ↦ Real.log (1 - x)) ((0 - 1) / (1 - q)) q :=
        ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).log h1q_pos.ne'
      have hd_logq : HasDerivAt (fun x ↦ Real.log x) (1 / q) q :=
        (hasDerivAt_id q).log hq.1.ne'
      have h1 := ((hd_log1L.sub hd_logL).const_mul (a - b)).sub
        ((hd_log1q.sub hd_logq).const_mul ((1 - 2 * δ) ^ 2))
      refine (h1.sub (hasDerivAt_const q c)).congr_deriv ?_
      have hq_ne : q ≠ 0 := hq.1.ne'
      have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
      have hLq_ne : L q ≠ 0 := hLq_pos.ne'
      have h1Lq_ne : 1 - L q ≠ 0 := h1Lq_pos.ne'
      field_simp; ring
  have hψ_deriv_nonneg : ∀ q ∈ Ioo (0 : ℝ) 1,
      0 ≤ (1 - 2 * δ) ^ 2 / (q * (1 - q)) - (a - b) ^ 2 / (L q * (1 - L q)) := fun q hq ↦ by
    have hq_icc : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
    have hLq_pos : 0 < L q := hL_pos hq_icc
    have h1Lq_pos : 0 < 1 - L q := sub_pos.mpr (hL_lt hq_icc)
    have hq_pos : 0 < q := hq.1
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
    have hq1q : 0 < q * (1 - q) := mul_pos hq_pos h1q_pos
    have hL1L : 0 < L q * (1 - L q) := mul_pos hLq_pos h1Lq_pos
    rw [div_sub_div _ _ hq1q.ne' hL1L.ne']
    refine div_nonneg ?_ (mul_pos hq1q hL1L).le
    have hident : (1 - 2 * δ) ^ 2 * (L q * (1 - L q)) - q * (1 - q) * (a - b) ^ 2 =
        (1 - 2 * δ) ^ 2 * p₁ * (1 - p₁) * δ * (1 - δ) *
          ((1 - 2 * p₁) ^ 2 * q * (1 - q) + (q - y₀) ^ 2) /
          (y₀ ^ 2 * (1 - y₀) ^ 2) := by
      dsimp [L, a, b]
      have hy0_ne : y₀ ≠ 0 := hy₀_pos.ne'
      have h1y0_ne : 1 - y₀ ≠ 0 := h1y₀_pos.ne'
      field_simp; dsimp [y₀]; ring
    rw [hident]
    have h1p : 0 < 1 - p₁ := sub_pos.mpr hp1
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hnum1 : 0 ≤ (1 - 2 * δ) ^ 2 * p₁ * (1 - p₁) * δ * (1 - δ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hp0.le) h1p.le) hδ0.le) h1δ.le
    have hnum2 : 0 ≤ (1 - 2 * p₁) ^ 2 * q * (1 - q) + (q - y₀) ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hq_pos.le) h1q_pos.le) (sq_nonneg _)
    have hden : 0 < y₀ ^ 2 * (1 - y₀) ^ 2 :=
      mul_pos (sq_pos_of_pos hy₀_pos) (sq_pos_of_pos h1y₀_pos)
    exact div_nonneg (mul_nonneg hnum1 hnum2) hden.le
  have hψ_mono : MonotoneOn ψ (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun q hq ↦ (hψ_deriv q hq).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun q hq ↦ (hψ_deriv q hq).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro q hq; rw [(hψ_deriv q hq).deriv]; exact hψ_deriv_nonneg q hq
  have hΦ_nonneg : ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ Φ q := fun q hq ↦ by
    have hy₀_ioo : y₀ ∈ Ioo (0 : ℝ) 1 := ⟨hy₀_pos, hy₀_lt⟩
    rcases le_total q y₀ with hqy₀ | hy₀q
    · have hanti : AntitoneOn Φ (Icc 0 y₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 y₀) hΦ_cont.continuousOn ?_ ?_
        · rw [interior_Icc]
          exact fun x hx ↦
            (hΦ_deriv x ⟨hx.1, hx.2.trans hy₀_lt⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro x hx
          have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hy₀_lt⟩
          rw [(hΦ_deriv x hx_ioo).deriv, ← hψ_y₀]; exact hψ_mono hx_ioo hy₀_ioo hx.2.le
      rw [← hΦ_y₀]; exact hanti ⟨hq.1, hqy₀⟩ ⟨hy₀_pos.le, le_rfl⟩ hqy₀
    · have hmono : MonotoneOn Φ (Icc y₀ 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc y₀ 1) hΦ_cont.continuousOn ?_ ?_
        · rw [interior_Icc]
          exact fun x hx ↦
            (hΦ_deriv x ⟨hy₀_pos.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro x hx
          have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hy₀_pos.trans hx.1, hx.2⟩
          rw [(hΦ_deriv x hx_ioo).deriv, ← hψ_y₀]; exact hψ_mono hy₀_ioo hx_ioo hx.1.le
      rw [← hΦ_y₀]; exact hmono ⟨le_rfl, hy₀_lt.le⟩ ⟨hy₀q, hq.2⟩ hy₀q
  intro q hq; have h := hΦ_nonneg q hq; dsimp [Φ, L] at h; linarith

end PointwisePostSDPI

/-! ### Post-processing strong data-processing inequality for $\mathrm{BSC}(\delta)$ -/

section PostSDPITheorem

/-- **Post-processing strong data-processing inequality for $\mathrm{BSC}(\delta)$**
(Polyanskiy and Wu 2025, *Information Theory: From Coding to Learning*): for every crossover
probability $\delta \in [0, 1]$, input distribution `p : PMF Bool`, and post-processing channel
`V : DiscreteChannel Bool U` into any finite alphabet `U`,
$$I(p, \mathrm{BSC}(\delta) \circ V) \le
  (1 - 2\delta)^2\, I(p\,\mathrm{BSC}(\delta), V).$$ -/
theorem channelMutualInfo_channelComp_binarySymmetricChannel_le
    {U : Type*} [Fintype U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p : PMF Bool) (V : DiscreteChannel Bool U) :
    channelMutualInfo p (channelComp (binarySymmetricChannel δ hδ0 hδ1) V) ≤
      (1 - 2 * δ) ^ 2 *
        channelMutualInfo (channelOutputPMF p (binarySymmetricChannel δ hδ0 hδ1)) V := by
  set W := binarySymmetricChannel δ hδ0 hδ1
  set pY := channelOutputPMF p W
  have hpWV : channelOutputPMF p (channelComp W V) = channelOutputPMF pY V :=
    channelOutputPMF_channelComp p W V
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [← mul_le_mul_iff_right₀ hlog2, mul_left_comm (Real.log 2),
    log_two_mul_channelMutualInfo_bool p (channelComp W V),
    log_two_mul_channelMutualInfo_bool pY V]
  simp_rw [hpWV]
  set p₁ : ℝ := (p true).toReal
  set y₀ : ℝ := (pY true).toReal
  have hp₁_mem : p₁ ∈ Icc (0 : ℝ) 1 := toReal_bool_mem_Icc p true
  have hp_false : (p false).toReal = 1 - p₁ := toReal_bool_false p
  have hy₀_eq : y₀ = p₁ * (1 - δ) + (1 - p₁) * δ := by
    dsimp [y₀, p₁, pY, W]
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool,
      toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply, hp_false]
    simp [p₁]
  have hpY_false : (pY false).toReal = 1 - y₀ := toReal_bool_false pY
  have hWV_true : ∀ u : U, (channelComp W V true u).toReal =
      (1 - δ) * (V true u).toReal + δ * (V false u).toReal := fun u ↦ by
    rw [toReal_channelComp_apply, Fintype.sum_bool,
      toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
    simp
  have hs_eq : ∀ u : U, (channelOutputPMF pY V u).toReal =
      y₀ * (V true u).toReal + (1 - y₀) * (V false u).toReal := fun u ↦ by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool, hpY_false]
  rcases eq_or_lt_of_le hp₁_mem.1 with hp0 | hp0
  · have hlhs : Real.binEntropy p₁ -
        ∑ u : U, (channelOutputPMF pY V u).toReal *
          Real.binEntropy (p₁ * (channelComp W V true u).toReal /
            (channelOutputPMF pY V u).toReal) = 0 := by simp [← hp0]
    rw [hlhs]
    have hrhs := mul_nonneg hlog2.le (channelMutualInfo_nonneg pY V)
    rw [log_two_mul_channelMutualInfo_bool pY V] at hrhs
    exact mul_nonneg (sq_nonneg _) hrhs
  rcases eq_or_lt_of_le hp₁_mem.2 with hp1 | hp1
  · have hp_false0 : (p false).toReal = 0 := by linarith
    have hs_true : ∀ u : U, (channelOutputPMF pY V u).toReal =
        (channelComp W V true u).toReal := fun u ↦ by
      rw [← hpWV, toReal_channelOutputPMF_apply, Fintype.sum_bool, hp_false0]
      change p₁ * (channelComp W V true u).toReal + 0 * (channelComp W V false u).toReal = _
      rw [hp1]; ring
    have hlhs : Real.binEntropy p₁ -
        ∑ u : U, (channelOutputPMF pY V u).toReal *
          Real.binEntropy (p₁ * (channelComp W V true u).toReal /
            (channelOutputPMF pY V u).toReal) = 0 := by
      rw [hp1, Real.binEntropy_one, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rcases eq_or_ne (channelOutputPMF pY V u).toReal 0 with h0 | hne
      · simp [h0]
      · rw [one_mul, ← hs_true u, div_self hne, Real.binEntropy_one, mul_zero]
    rw [hlhs]
    have hrhs := mul_nonneg hlog2.le (channelMutualInfo_nonneg pY V)
    rw [log_two_mul_channelMutualInfo_bool pY V] at hrhs
    exact mul_nonneg (sq_nonneg _) hrhs
  rcases eq_or_lt_of_le hδ0 with rfl | hδ0_pos
  · have hy₀_p₁ : y₀ = p₁ := by rw [hy₀_eq]; ring
    have hWV0 : ∀ u : U, (channelComp W V true u).toReal = (V true u).toReal := fun u ↦ by
      rw [hWV_true u]; ring
    simp_rw [hy₀_p₁, hWV0]; norm_num
  rcases eq_or_lt_of_le hδ1 with rfl | hδ1_lt
  · have hy₀_1p : y₀ = 1 - p₁ := by rw [hy₀_eq]; ring
    have hterm_eq : ∀ u : U,
        (channelOutputPMF pY V u).toReal *
          Real.binEntropy (p₁ * (channelComp W V true u).toReal /
            (channelOutputPMF pY V u).toReal) =
        (channelOutputPMF pY V u).toReal *
          Real.binEntropy (y₀ * (V true u).toReal /
            (channelOutputPMF pY V u).toReal) := fun u ↦ by
      rcases eq_or_ne (channelOutputPMF pY V u).toReal 0 with h0 | hne
      · simp [h0]
      · congr 1
        have hnum : p₁ * (channelComp W V true u).toReal =
            (channelOutputPMF pY V u).toReal - y₀ * (V true u).toReal := by
          rw [hWV_true u, hs_eq u, hy₀_1p]; ring
        have hsum : p₁ * (channelComp W V true u).toReal / (channelOutputPMF pY V u).toReal =
            1 - y₀ * (V true u).toReal / (channelOutputPMF pY V u).toReal := by
          rw [hnum, sub_div, div_self hne]
        rw [hsum, Real.binEntropy_one_sub]
    simp_rw [hterm_eq, hy₀_1p, Real.binEntropy_one_sub]; norm_num
  -- Interior regime: `p₁ ∈ (0, 1)` and `δ ∈ (0, 1)`.
  have hy₀_pos : 0 < y₀ := by rw [hy₀_eq]; nlinarith
  have hy₀_lt : y₀ < 1 := by
    have : 1 - y₀ = p₁ * δ + (1 - p₁) * (1 - δ) := by rw [hy₀_eq]; ring
    linarith [show 0 < p₁ * δ + (1 - p₁) * (1 - δ) by nlinarith]
  have h1y₀_pos : 0 < 1 - y₀ := sub_pos.mpr hy₀_lt
  let a : ℝ := p₁ * (1 - δ) / y₀
  let b : ℝ := p₁ * δ / (1 - y₀)
  let c : ℝ := (a - b) * (Real.log (1 - p₁) - Real.log p₁) -
    (1 - 2 * δ) ^ 2 * (Real.log (1 - y₀) - Real.log y₀)
  let q : U → ℝ := fun u ↦ y₀ * (V true u).toReal / (channelOutputPMF pY V u).toReal
  have hq_mem : ∀ u : U, q u ∈ Icc (0 : ℝ) 1 := fun u ↦ by
    dsimp [q]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF pY V u)) with h0 | hpos
    · simp [← h0]
    · refine ⟨div_nonneg (mul_nonneg hy₀_pos.le ENNReal.toReal_nonneg) hpos.le,
        (div_le_one hpos).mpr ?_⟩
      rw [hs_eq u]; linarith [mul_nonneg h1y₀_pos.le (ENNReal.toReal_nonneg (a := V false u))]
  have hsq : ∀ u : U, (channelOutputPMF pY V u).toReal * q u = y₀ * (V true u).toReal :=
    fun u ↦ by
      dsimp [q]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := channelOutputPMF pY V u)) with h0 | hpos
      · rw [← h0, zero_mul]
        have hs0 := hs_eq u
        rw [← h0] at hs0
        have hv1 : 0 ≤ y₀ * (V true u).toReal := mul_nonneg hy₀_pos.le ENNReal.toReal_nonneg
        have hv2 : 0 ≤ (1 - y₀) * (V false u).toReal :=
          mul_nonneg h1y₀_pos.le ENNReal.toReal_nonneg
        linarith
      · exact mul_div_cancel₀ _ hpos.ne'
  have hr_eq : ∀ u : U,
      (channelOutputPMF pY V u).toReal *
        Real.binEntropy (p₁ * (channelComp W V true u).toReal /
          (channelOutputPMF pY V u).toReal) =
      (channelOutputPMF pY V u).toReal *
        Real.binEntropy (a * q u + b * (1 - q u)) := fun u ↦ by
    rcases eq_or_ne (channelOutputPMF pY V u).toReal 0 with h0 | hne
    · simp [h0]
    · congr 2; dsimp only [a, b, q]; rw [hWV_true u]
      have hfalse : (1 - y₀) * (V false u).toReal =
          (channelOutputPMF pY V u).toReal - y₀ * (V true u).toReal := by linarith [hs_eq u]
      have hy0_ne : y₀ ≠ 0 := hy₀_pos.ne'
      have h1y0_ne : 1 - y₀ ≠ 0 := h1y₀_pos.ne'
      field_simp
      calc ((1 - δ) * (V true u).toReal + δ * (V false u).toReal) * (1 - y₀)
          = (1 - δ) * (V true u).toReal * (1 - y₀) +
              δ * ((1 - y₀) * (V false u).toReal) := by ring
        _ = (1 - δ) * (V true u).toReal * (1 - y₀) +
              δ * ((channelOutputPMF pY V u).toReal - y₀ * (V true u).toReal) := by rw [hfalse]
        _ = _ := by ring
  simp_rw [hr_eq]
  have hpt : ∀ u : U,
      (channelOutputPMF pY V u).toReal *
        (Real.binEntropy p₁ - Real.binEntropy (a * q u + b * (1 - q u))) ≤
      (channelOutputPMF pY V u).toReal *
        ((1 - 2 * δ) ^ 2 * (Real.binEntropy y₀ - Real.binEntropy (q u)) - c * (q u - y₀)) :=
    fun u ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have h := binEntropy_postSDPI_pointwise hp0 hp1 hδ0_pos hδ1_lt
      dsimp only at h; rw [← hy₀_eq] at h; exact h (q u) (hq_mem u)
  have hsum_le := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hpt u
  have hsum_s : ∑ u : U, (channelOutputPMF pY V u).toReal = 1 :=
    (channelOutputPMF pY V).sum_toReal_eq_one
  have hsum_sq : ∑ u : U, (channelOutputPMF pY V u).toReal * q u = y₀ := by
    simp_rw [hsq, ← Finset.mul_sum, (V true).sum_toReal_eq_one, mul_one]
  have hlhs_id : (∑ u : U, (channelOutputPMF pY V u).toReal *
      (Real.binEntropy p₁ - Real.binEntropy (a * q u + b * (1 - q u)))) =
      Real.binEntropy p₁ -
        ∑ u : U, (channelOutputPMF pY V u).toReal *
          Real.binEntropy (a * q u + b * (1 - q u)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_s, one_mul]
  have hrhs_id : (∑ u : U, (channelOutputPMF pY V u).toReal *
      ((1 - 2 * δ) ^ 2 * (Real.binEntropy y₀ - Real.binEntropy (q u)) - c * (q u - y₀))) =
      (1 - 2 * δ) ^ 2 *
        (Real.binEntropy y₀ -
          ∑ u : U, (channelOutputPMF pY V u).toReal * Real.binEntropy (q u)) := by
    have h1 : (fun u : U ↦ (channelOutputPMF pY V u).toReal *
        ((1 - 2 * δ) ^ 2 * (Real.binEntropy y₀ - Real.binEntropy (q u)) - c * (q u - y₀))) =
        fun u : U ↦ (channelOutputPMF pY V u).toReal * ((1 - 2 * δ) ^ 2 * Real.binEntropy y₀) -
          (1 - 2 * δ) ^ 2 * ((channelOutputPMF pY V u).toReal * Real.binEntropy (q u)) -
          (c * ((channelOutputPMF pY V u).toReal * q u) -
            (channelOutputPMF pY V u).toReal * (c * y₀)) := funext fun u ↦ by ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hsum_s, hsum_sq]
    ring
  linarith

/-- **Specialization of the post-processing SDPI at $\delta = 1/4$**:
$$I(p, \mathrm{BSC}(1/4) \circ V) \le \frac{1}{4}\, I(p\,\mathrm{BSC}(1/4), V).$$ -/
theorem channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le
    {U : Type*} [Fintype U] (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1)
    (p : PMF Bool) (V : DiscreteChannel Bool U) :
    channelMutualInfo p (channelComp (binarySymmetricChannel (1 / 4) h0 h1) V) ≤
      (1 / 4 : ℝ) *
        channelMutualInfo (channelOutputPMF p (binarySymmetricChannel (1 / 4) h0 h1)) V := by
  have h := channelMutualInfo_channelComp_binarySymmetricChannel_le (1 / 4) h0 h1 p V
  linarith [show (1 - 2 * (1 / 4 : ℝ)) ^ 2 = 1 / 4 by norm_num]

/-- **Averaged (conditional) post-processing SDPI for $\mathrm{BSC}(\delta)$**: averaging over any
finite conditioning index type `Θ` with nonnegative weights `w : Θ → ℝ` preserves the
$(1 - 2\delta)^2$ contraction bound. -/
theorem sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_le
    {Θ U : Type*} [Fintype Θ] [Fintype U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (p : Θ → PMF Bool) (V : Θ → DiscreteChannel Bool U) :
    (∑ θ : Θ, w θ *
      channelMutualInfo (p θ) (channelComp (binarySymmetricChannel δ hδ0 hδ1) (V θ))) ≤
      (1 - 2 * δ) ^ 2 * ∑ θ : Θ, w θ *
        channelMutualInfo (channelOutputPMF (p θ) (binarySymmetricChannel δ hδ0 hδ1)) (V θ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ ↦ ?_
  rw [← mul_left_comm (w θ)]
  exact mul_le_mul_of_nonneg_left
    (channelMutualInfo_channelComp_binarySymmetricChannel_le δ hδ0 hδ1 (p θ) (V θ)) (hw θ)

/-- **Averaged (conditional) post-processing SDPI for $\mathrm{BSC}(1/4)$**: averaging over any
finite conditioning index type `Θ` with nonnegative weights `w : Θ → ℝ` preserves the contraction
factor $1/4$. -/
theorem sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le
    {Θ U : Type*} [Fintype Θ] [Fintype U] (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1)
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (p : Θ → PMF Bool) (V : Θ → DiscreteChannel Bool U) :
    (∑ θ : Θ, w θ *
      channelMutualInfo (p θ) (channelComp (binarySymmetricChannel (1 / 4) h0 h1) (V θ))) ≤
      (1 / 4 : ℝ) * ∑ θ : Θ, w θ *
        channelMutualInfo
          (channelOutputPMF (p θ) (binarySymmetricChannel (1 / 4) h0 h1)) (V θ) := by
  have h := sum_mul_channelMutualInfo_channelComp_binarySymmetricChannel_le (1 / 4) h0 h1 w hw p V
  linarith [show (1 - 2 * (1 / 4 : ℝ)) ^ 2 = 1 / 4 by norm_num]

/-! ### Exact evaluation of the post-processing contraction coefficient -/

/-- Upper bound $\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta); U) \le (1 - 2\delta)^2$ on any
finite auxiliary alphabet `U`. -/
theorem postSDPICoeff_binarySymmetricChannel_le
    {U : Type*} [Fintype U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    postSDPICoeff (binarySymmetricChannel δ hδ0 hδ1) U ≤ (1 - 2 * δ) ^ 2 := by
  rw [postSDPICoeff_def]
  set S : Set ℝ := {r : ℝ | ∃ (p : PMF Bool) (V : DiscreteChannel Bool U),
    0 < channelMutualInfo (channelOutputPMF p (binarySymmetricChannel δ hδ0 hδ1)) V ∧
      r = channelMutualInfo p (channelComp (binarySymmetricChannel δ hδ0 hδ1) V) /
        channelMutualInfo (channelOutputPMF p (binarySymmetricChannel δ hδ0 hδ1)) V}
  rcases S.eq_empty_or_nonempty with hEmp | hNe
  · rw [hEmp, Real.sSup_empty]; exact sq_nonneg _
  · refine csSup_le hNe ?_
    rintro r ⟨p, V, hpos, rfl⟩
    rw [div_le_iff₀ hpos]
    exact channelMutualInfo_channelComp_binarySymmetricChannel_le δ hδ0 hδ1 p V

/-- Quadratic lower bound `2 * s ^ 2 ≤ Real.log 2 - Real.binEntropy (1 / 2 - s)` for
`s ∈ Ioo (-1 / 2) (1 / 2)`. -/
private lemma two_mul_sq_le_log_two_sub_binEntropy {s : ℝ}
    (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    2 * s ^ 2 ≤ Real.log 2 - Real.binEntropy (1 / 2 - s) := by
  let f : ℝ → ℝ := fun x ↦ Real.log 2 - Real.binEntropy (1 / 2 - x) - 2 * x ^ 2
  let f' : ℝ → ℝ := fun x ↦ Real.log (1 / 2 + x) - Real.log (1 / 2 - x) - 4 * x
  have hf0 : f 0 = 0 := by dsimp [f]; rw [sub_zero, one_div, Real.binEntropy_two_inv]; ring
  have hf'0 : f' 0 = 0 := by simp [f']
  have hf_deriv : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx0 : 1 / 2 - x ≠ 0 := by linarith [hx.2]
    have hx1 : 1 / 2 - x ≠ 1 := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 / 2 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)
    have h2 := (Real.hasDerivAt_binEntropy hx0 hx1).comp x h1
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (2 * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul 2
    refine (((hasDerivAt_const x (Real.log 2)).sub h2).sub h3).congr_deriv ?_
    dsimp [f']; rw [show 1 - (1 / 2 - x) = 1 / 2 + x by ring]; ring
  have hf'_deriv : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt f' (1 / (1 / 2 + x) + 1 / (1 / 2 - x) - 4) x := fun x hx ↦ by
    have hpos1 : 0 < 1 / 2 + x := by linarith [hx.1]
    have hpos2 : 0 < 1 / 2 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 / 2 + y)) ((0 + 1) / (1 / 2 + x)) x :=
      ((hasDerivAt_const x (1 / 2 : ℝ)).add (hasDerivAt_id x)).log hpos1.ne'
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 / 2 - y)) ((0 - 1) / (1 / 2 - x)) x :=
      ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)).log hpos2.ne'
    have h3 : HasDerivAt (fun y : ℝ ↦ 4 * y) (4 * 1) x := (hasDerivAt_id x).const_mul 4
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hf'_deriv_nonneg : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      0 ≤ 1 / (1 / 2 + x) + 1 / (1 / 2 - x) - 4 := fun x hx ↦ by
    have hpos1 : 0 < 1 / 2 + x := by linarith [hx.1]
    have hpos2 : 0 < 1 / 2 - x := by linarith [hx.2]
    have hident : 1 / (1 / 2 + x) + 1 / (1 / 2 - x) - 4 =
        4 * x ^ 2 / ((1 / 2 + x) * (1 / 2 - x)) := by
      rw [div_add_div _ _ hpos1.ne' hpos2.ne', div_sub' (mul_pos hpos1 hpos2).ne']
      congr 1; ring
    rw [hident]; positivity
  have hf'_mono : MonotoneOn f' (Ioo (-1 / 2) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1 / 2) (1 / 2)) ?_ ?_ ?_
    · exact fun x hx ↦ (hf'_deriv x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun x hx ↦ (hf'_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro x hx; rw [(hf'_deriv x hx).deriv]; exact hf'_deriv_nonneg x hx
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hfs : 0 ≤ f s := by
    rcases le_total s 0 with hs0 | hs0
    · have hanti : AntitoneOn f (Icc s 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s 0) ?_ ?_ ?_
        · exact fun x hx ↦
            (hf_deriv x ⟨lt_of_lt_of_le hs.1 hx.1,
              lt_of_le_of_lt hx.2 h0_mem.2⟩).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          exact fun x hx ↦
            (hf_deriv x ⟨hs.1.trans hx.1,
              hx.2.trans h0_mem.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro x hx
          have hx_ioo : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨hs.1.trans hx.1, hx.2.trans h0_mem.2⟩
          rw [(hf_deriv x hx_ioo).deriv, ← hf'0]; exact hf'_mono hx_ioo h0_mem hx.2.le
      rw [← hf0]; exact hanti ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    · have hmono : MonotoneOn f (Icc 0 s) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
        · exact fun x hx ↦
            (hf_deriv x ⟨lt_of_lt_of_le h0_mem.1 hx.1,
              lt_of_le_of_lt hx.2 hs.2⟩).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          exact fun x hx ↦
            (hf_deriv x ⟨h0_mem.1.trans hx.1,
              hx.2.trans hs.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro x hx
          have hx_ioo : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨h0_mem.1.trans hx.1, hx.2.trans hs.2⟩
          rw [(hf_deriv x hx_ioo).deriv, ← hf'0]; exact hf'_mono h0_mem hx_ioo hx.1.le
      rw [← hf0]; exact hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  dsimp [f] at hfs; linarith

/-- Quadratic upper bound `Real.log 2 - Real.binEntropy (1 / 2 - t) ≤ 2 * t ^ 2 / (1 - 4 * t ^ 2)`
for `t ∈ Ioo 0 (1 / 2)`. -/
private lemma log_two_sub_binEntropy_le_two_mul_sq_div {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    Real.log 2 - Real.binEntropy (1 / 2 - t) ≤ 2 * t ^ 2 / (1 - 4 * t ^ 2) := by
  have h1t : 0 < 1 - 4 * t ^ 2 := by nlinarith [ht.1, ht.2]
  let c : ℝ := 2 / (1 - 4 * t ^ 2)
  let g : ℝ → ℝ := fun x ↦ c * x ^ 2 - (Real.log 2 - Real.binEntropy (1 / 2 - x))
  let g' : ℝ → ℝ := fun x ↦ 2 * c * x - (Real.log (1 / 2 + x) - Real.log (1 / 2 - x))
  have hg0 : g 0 = 0 := by dsimp [g]; rw [sub_zero, one_div, Real.binEntropy_two_inv]; ring
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) t, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : 1 / 2 - x ≠ 0 := by linarith [hx.2, ht.2]
    have hx1 : 1 / 2 - x ≠ 1 := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ c * y ^ 2) (c * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul c
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 / 2 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)
    have h3 := (Real.hasDerivAt_binEntropy hx0 hx1).comp x h2
    refine (h1.sub ((hasDerivAt_const x (Real.log 2)).sub h3)).congr_deriv ?_
    dsimp [g']; rw [show 1 - (1 / 2 - x) = 1 / 2 + x by ring]; ring
  have hg'_deriv : ∀ x ∈ Icc (0 : ℝ) t,
      HasDerivAt g' (2 * c - (1 / (1 / 2 + x) + 1 / (1 / 2 - x))) x := fun x hx ↦ by
    have hpos1 : 0 < 1 / 2 + x := by linarith [hx.1]
    have hpos2 : 0 < 1 / 2 - x := by linarith [hx.2, ht.2]
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * c * y) (2 * c * 1) x :=
      (hasDerivAt_id x).const_mul (2 * c)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 / 2 + y)) ((0 + 1) / (1 / 2 + x)) x :=
      ((hasDerivAt_const x (1 / 2 : ℝ)).add (hasDerivAt_id x)).log hpos1.ne'
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.log (1 / 2 - y)) ((0 - 1) / (1 / 2 - x)) x :=
      ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)).log hpos2.ne'
    exact (h1.sub (h2.sub h3)).congr_deriv (by ring)
  have hg'_deriv_nonneg : ∀ x ∈ Icc (0 : ℝ) t,
      0 ≤ 2 * c - (1 / (1 / 2 + x) + 1 / (1 / 2 - x)) := fun x hx ↦ by
    have hpos1 : 0 < 1 / 2 + x := by linarith [hx.1]
    have hpos2 : 0 < 1 / 2 - x := by linarith [hx.2, ht.2]
    have hident : 2 * c - (1 / (1 / 2 + x) + 1 / (1 / 2 - x)) =
        4 * (t - x) * (t + x) / ((1 - 4 * t ^ 2) * ((1 / 2 + x) * (1 / 2 - x))) := by
      dsimp [c]
      rw [mul_div_assoc', div_add_div _ _ hpos1.ne' hpos2.ne',
        div_sub_div _ _ h1t.ne' (mul_pos hpos1 hpos2).ne']
      congr 1; ring
    rw [hident]
    have htx : 0 ≤ t - x := sub_nonneg.mpr hx.2
    have htx_add : 0 ≤ t + x := add_nonneg ht.1.le hx.1
    positivity
  have hg'_mono : MonotoneOn g' (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx ↦ (hg'_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      rw [(hg'_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]; exact hg'_deriv_nonneg x ⟨hx.1.le, hx.2.le⟩
  have hg_mono : MonotoneOn g (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx ↦ (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv, ← hg'0]
      exact hg'_mono ⟨le_rfl, ht.1.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
  have hgt : 0 ≤ g t := by rw [← hg0]; exact hg_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
  dsimp [g, c] at hgt
  linarith [show 2 / (1 - 4 * t ^ 2) * t ^ 2 = 2 * t ^ 2 / (1 - 4 * t ^ 2) by ring]

/-- **Exact input-free post-processing contraction coefficient of $\mathrm{BSC}(\delta)$**
(Polyanskiy and Wu 2025, *Information Theory: From Coding to Learning*): for every crossover
probability $\delta \in [0, 1]$ and every finite nontrivial auxiliary alphabet `U`,
$$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta); U) = (1 - 2\delta)^2.$$ -/
theorem postSDPICoeff_binarySymmetricChannel
    {U : Type*} [Fintype U] [Nontrivial U] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    postSDPICoeff (binarySymmetricChannel δ hδ0 hδ1) U = (1 - 2 * δ) ^ 2 := by
  refine le_antisymm (postSDPICoeff_binarySymmetricChannel_le δ hδ0 hδ1) ?_
  set W := binarySymmetricChannel δ hδ0 hδ1
  set S : Set ℝ := {r : ℝ | ∃ (p : PMF Bool) (V : DiscreteChannel Bool U),
    0 < channelMutualInfo (channelOutputPMF p W) V ∧
      r = channelMutualInfo p (channelComp W V) /
        channelMutualInfo (channelOutputPMF p W) V}
  have hS_eq : postSDPICoeff W U = sSup S := postSDPICoeff_def W U
  have hS_bdd : BddAbove S := ⟨(1 - 2 * δ) ^ 2, by
    rintro r ⟨p, V, hpos, rfl⟩
    rw [div_le_iff₀ hpos]
    exact channelMutualInfo_channelComp_binarySymmetricChannel_le δ hδ0 hδ1 p V⟩
  rcases eq_or_ne (1 - 2 * δ) 0 with hhalf | hne_half
  · rw [hhalf, zero_pow two_ne_zero, hS_eq]
    rcases S.eq_empty_or_nonempty with hEmp | ⟨r₀, hr₀⟩
    · rw [hEmp, Real.sSup_empty]
    · refine le_trans ?_ (le_csSup hS_bdd hr₀)
      rcases hr₀ with ⟨p, V, hpos, rfl⟩
      exact div_nonneg (channelMutualInfo_nonneg _ _) hpos.le
  obtain ⟨u₁, u₂, hu⟩ := exists_pair_ne U
  let f : Bool → U := fun b ↦ if b then u₁ else u₂
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hfb
    cases b₁ <;> cases b₂ <;> [rfl; exact False.elim (hu hfb.symm); exact False.elim (hu hfb); rfl]
  have happrox : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      (1 - 2 * δ) ^ 2 * (1 - 4 * t ^ 2) ≤ postSDPICoeff W U := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have hε0 : 0 ≤ 1 / 2 - t := by linarith [ht.2]
    have hε1 : 1 / 2 - t ≤ 1 := by linarith [ht.1]
    set V₀ : DiscreteChannel Bool Bool := binarySymmetricChannel (1 / 2 - t) hε0 hε1
    let V : DiscreteChannel Bool U := fun y ↦ (V₀ y).map f
    let p : PMF Bool := PMF.uniformFintype Bool
    have hpW : channelOutputPMF p W = p := by
      ext y
      apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p W).apply_ne_top y)
        (p.apply_ne_top y)).mp
      dsimp [p, W]; rw [toReal_channelOutputPMF_apply]
      simp_rw [toReal_binarySymmetricChannel_apply]; cases y <;> simp <;> ring
    have hcomp_map : channelComp W V = fun x ↦ (channelComp W V₀ x).map f :=
      channelComp_map_right W V₀ f
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hmi_eq : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1),
        channelMutualInfo p (binarySymmetricChannel γ hγ0 hγ1) =
          (Real.log 2 - Real.binEntropy γ) / Real.log 2 := fun γ hγ0 hγ1 ↦ by
      rw [channelMutualInfo_uniformFintype_binarySymmetricChannel, Real.qaryEntropyBase_def,
        Nat.cast_ofNat, Real.qaryEntropy_two, sub_div, div_self hlog2.ne']
    have hden_eq : channelMutualInfo (channelOutputPMF p W) V =
        (Real.log 2 - Real.binEntropy (1 / 2 - t)) / Real.log 2 := by
      rw [hpW, channelMutualInfo_map_of_injective p V₀ hf_inj, hmi_eq (1 / 2 - t) hε0 hε1]
    have hγ_eq : δ * (1 - (1 / 2 - t)) + (1 - δ) * (1 / 2 - t) = 1 / 2 - (1 - 2 * δ) * t := by
      ring
    have hnum_eq : channelMutualInfo p (channelComp W V) =
        (Real.log 2 - Real.binEntropy (1 / 2 - (1 - 2 * δ) * t)) / Real.log 2 := by
      rw [hcomp_map, channelMutualInfo_map_of_injective p (channelComp W V₀) hf_inj,
        channelComp_binarySymmetricChannel δ (1 / 2 - t) hδ0 hδ1 hε0 hε1, hmi_eq, hγ_eq]
    have hden_lb : 2 * t ^ 2 ≤ Real.log 2 - Real.binEntropy (1 / 2 - t) :=
      two_mul_sq_le_log_two_sub_binEntropy ⟨by linarith [ht.1], ht.2⟩
    have hden_ub : Real.log 2 - Real.binEntropy (1 / 2 - t) ≤ 2 * t ^ 2 / (1 - 4 * t ^ 2) :=
      log_two_sub_binEntropy_le_two_mul_sq_div ht
    have hs_mem : (1 - 2 * δ) * t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      constructor <;> nlinarith [ht.1, ht.2, hδ0, hδ1]
    have hnum_lb : 2 * ((1 - 2 * δ) * t) ^ 2 ≤
        Real.log 2 - Real.binEntropy (1 / 2 - (1 - 2 * δ) * t) :=
      two_mul_sq_le_log_two_sub_binEntropy hs_mem
    have h2t : 0 < 2 * t ^ 2 := by positivity
    have hden_pos : 0 < channelMutualInfo (channelOutputPMF p W) V := by
      rw [hden_eq]; exact div_pos (lt_of_lt_of_le h2t hden_lb) hlog2
    have hmem : channelMutualInfo p (channelComp W V) /
        channelMutualInfo (channelOutputPMF p W) V ∈ S := ⟨p, V, hden_pos, rfl⟩
    rw [hS_eq]; refine le_trans ?_ (le_csSup hS_bdd hmem)
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hlog2.ne']
    have h1t : 0 < 1 - 4 * t ^ 2 := by nlinarith [ht.1, ht.2]
    have hden_pos' : 0 < Real.log 2 - Real.binEntropy (1 / 2 - t) := lt_of_lt_of_le h2t hden_lb
    calc (1 - 2 * δ) ^ 2 * (1 - 4 * t ^ 2)
        = 2 * ((1 - 2 * δ) * t) ^ 2 / (2 * t ^ 2 / (1 - 4 * t ^ 2)) := by
            field_simp [ht_pos.ne', h1t.ne']
      _ ≤ (Real.log 2 - Real.binEntropy (1 / 2 - (1 - 2 * δ) * t)) /
            (2 * t ^ 2 / (1 - 4 * t ^ 2)) :=
          div_le_div_of_nonneg_right hnum_lb (by positivity)
      _ ≤ (Real.log 2 - Real.binEntropy (1 / 2 - (1 - 2 * δ) * t)) /
            (Real.log 2 - Real.binEntropy (1 / 2 - t)) :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hnum_lb) hden_pos' hden_ub
  by_contra! hlt
  set A : ℝ := (1 - 2 * δ) ^ 2
  set M : ℝ := postSDPICoeff W U
  have hA_pos : 0 < A := sq_pos_of_ne_zero hne_half
  let t : ℝ := min (1 / 4) ((A - M) / (2 * A))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
  have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_le_div : t ≤ (A - M) / (2 * A) := min_le_right _ _
  have ht_mem : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht_pos, by linarith⟩
  have h1 := happrox t ht_mem
  have h2 : 4 * t ^ 2 ≤ t := by nlinarith
  have h3 : t * (2 * A) ≤ A - M := (le_div_iff₀ (by positivity)).mp ht_le_div
  nlinarith

/-- **Alphabet-independent post-processing contraction coefficient of $\mathrm{BSC}(\delta)$**
(Polyanskiy and Wu 2025, *Information Theory: From Coding to Learning*):
$$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(\delta)) = (1 - 2\delta)^2.$$ -/
theorem postSDPICoeffSup_binarySymmetricChannel (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    postSDPICoeffSup (binarySymmetricChannel δ hδ0 hδ1) = (1 - 2 * δ) ^ 2 := by
  have hub : ∀ k : ℕ, postSDPICoeff (binarySymmetricChannel δ hδ0 hδ1) (Fin k) ≤ (1 - 2 * δ) ^ 2 :=
    fun _ ↦ postSDPICoeff_binarySymmetricChannel_le δ hδ0 hδ1
  have hbdd : BddAbove
      (Set.range fun k : ℕ ↦ postSDPICoeff (binarySymmetricChannel δ hδ0 hδ1) (Fin k)) :=
    ⟨(1 - 2 * δ) ^ 2, by rintro _ ⟨k, rfl⟩; exact hub k⟩
  refine le_antisymm ?_ ?_
  · rw [postSDPICoeffSup_def]
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hub k)
  · rw [← postSDPICoeff_binarySymmetricChannel (U := Fin 2) δ hδ0 hδ1]
    exact postSDPICoeff_le_postSDPICoeffSup (binarySymmetricChannel δ hδ0 hδ1) hbdd

/-- **Post-processing contraction coefficient of $\mathrm{BSC}(1/4)$**:
$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(1/4); U) = 1/4$ on any finite nontrivial auxiliary alphabet
`U`. -/
theorem postSDPICoeff_binarySymmetricChannel_quarter
    {U : Type*} [Fintype U] [Nontrivial U] (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    postSDPICoeff (binarySymmetricChannel (1 / 4) h0 h1) U = 1 / 4 := by
  rw [postSDPICoeff_binarySymmetricChannel (1 / 4) h0 h1]; norm_num

/-- **Alphabet-independent post-processing contraction coefficient of $\mathrm{BSC}(1/4)$**:
$\eta_{\mathrm{KL}}^{(p)}(\mathrm{BSC}(1/4)) = 1/4$. -/
theorem postSDPICoeffSup_binarySymmetricChannel_quarter
    (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    postSDPICoeffSup (binarySymmetricChannel (1 / 4) h0 h1) = 1 / 4 := by
  rw [postSDPICoeffSup_binarySymmetricChannel (1 / 4) h0 h1]; norm_num

end PostSDPITheorem

end InformationTheory

end
