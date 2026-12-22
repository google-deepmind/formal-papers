module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Rellich–Kondrachov Compactness, Hilbert-Scale Interpolation, Odd Powers, and Volterra Grönwall

This module extends the periodic box Sobolev space infrastructure (`PeriodicBox.Basic`,
`PeriodicBox.Embedding`, `PeriodicBox.Schrodinger`) with four general analytical tools:

1. **Rellich–Kondrachov compactness**: finite-rank spectral projections
   `projToLowerCLM L h N : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L r` (`r ≤ s`) are
   compact operators converging in operator norm to `inclusion h` as `N → ∞` whenever `r < s`,
   making `inclusion h` a compact operator whose closed ball images are closed (for all `r ≤ s`)
   and compact (for `r < s`).
2. **Sharp Hilbert-scale operator interpolation**: via Hadamard's three-lines theorem on
   finite-mode truncations `modeBox d N` and strong convergence `proj L s N u → u`, any bounded
   linear operator `T₀` on `H^{s₀}` preserving `H^{s₁}` (`s₀ ≤ s₁`) with bounds `M₀` and `M₁`
   interpolates uniquely to `interpCLM` on `H^s` (`s = (1 - θ) s₀ + θ s₁`, `θ ∈ [0, 1]`) with
   sharp norm bound `M₀ ^ (1 - θ) * M₁ ^ θ`.
3. **Arbitrary odd-power nonlinearities**: recursive construction of `oddPower hs p u = |u|^{2p} u`
   in the supercritical algebra `PeriodicBoxSobolev L s` (`s > d / 2`), with pointwise evaluation,
   growth and local Lipschitz estimates, phase homogeneity, continuity, inclusion compatibility,
   `L²` identification, and skew-adjoint pairing `Re ⟪u, i |u|^{2p} u⟫_{H⁰} = 0`.
4. **`L¹`-weighted Volterra Grönwall inequality**: for continuous nonnegative `g` satisfying
   `g t ≤ C + ∫₀ᵗ a τ * g τ dτ` with nonnegative `a ∈ L¹([0, T])`, we obtain
   `g t ≤ C * exp (∫₀ᵗ a τ dτ)` by continuous `L¹` approximation and differential Grönwall.

## Main declarations

* Rellich–Kondrachov compactness: `PeriodicBox.projToLowerCLM`,
  `PeriodicBox.isCompactOperator_projToLowerCLM`, `PeriodicBox.isCompactOperator_inclusion`,
  `PeriodicBox.isClosed_image_inclusion_closedBall`,
  `PeriodicBox.isCompact_image_inclusion_closedBall`.
* Hilbert-scale interpolation: `PeriodicBox.interpCLM`, `PeriodicBox.inclusion_interpCLM`,
  `PeriodicBox.norm_interpCLM_le`, `PeriodicBox.opNorm_interpCLM_le`,
  `PeriodicBox.interpCLMOfCLM`, `PeriodicBox.inclusion_interpCLMOfCLM`,
  `PeriodicBox.norm_interpCLMOfCLM_le`, `PeriodicBox.opNorm_interpCLMOfCLM_le`.
* Arbitrary odd-power nonlinearities: `PeriodicBox.oddPower`, `PeriodicBox.oddPower_zero`,
  `PeriodicBox.oddPower_succ`, `PeriodicBox.oddPower_one_eq_cubic`,
  `PeriodicBox.eval_oddPower`, `PeriodicBox.norm_oddPower_le`,
  `PeriodicBox.norm_oddPower_sub_le`, `PeriodicBox.oddPower_smul`,
  `PeriodicBox.continuous_oddPower`, `PeriodicBox.inclusion_oddPower`,
  `PeriodicBox.toL2_inclusion_oddPower_ae_eq`, `PeriodicBox.re_inner_I_oddPower_eq_zero`.
* `L¹`-weighted Volterra Grönwall: `PeriodicBox.norm_le_exp_integral_of_volterra_ineq`.

## References

* Alessandro Duca, Vahagn Nersesyan, *Bilinear control and growth of Sobolev norms for the
  nonlinear Schr\"odinger equation*, arXiv:2101.12103 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace PeriodicBox

/-! ### 1. Rellich–Kondrachov Compactness on `PeriodicBoxSobolev L s` -/

section RellichCompactness

variable {d : ℕ}

/-- Finite-mode spectral projection followed by Sobolev inclusion `Hˢ → Hʳ` (`r ≤ s`). -/
def projToLowerCLM (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (N : ℕ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L r :=
  (inclusion h).comp (proj L s N)

theorem projToLowerCLM_def (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (N : ℕ) :
    projToLowerCLM L h N = (inclusion h).comp (proj L s N) := by rfl

@[simp] theorem projToLowerCLM_apply (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (N : ℕ)
    (u : PeriodicBoxSobolev L s) :
    projToLowerCLM L h N u = inclusion h (proj L s N u) := by rfl

theorem projToLowerCLM_coeff (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (N : ℕ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (projToLowerCLM L h N u).coeff k = if k ∈ modeBox d N then u.coeff k else 0 := by
  simp

/-- Representation of `projToLowerCLM` as a finite sum of single-mode projections. -/
theorem projToLowerCLM_eq_sum_single (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (N : ℕ)
    (u : PeriodicBoxSobolev L s) :
    projToLowerCLM L h N u = ∑ k ∈ modeBox d N, single L r k (u.coeff k) := by
  ext m; simp [sum_coeff]

/-- Every output of `projToLowerCLM L h N` lies in the finite-dimensional span of
`{single L r k 1 | k ∈ modeBox d N}`. -/
theorem projToLowerCLM_mem_span (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (N : ℕ)
    (u : PeriodicBoxSobolev L s) :
    projToLowerCLM L h N u ∈
      Submodule.span ℂ ((fun k ↦ single L r k 1) '' (modeBox d N : Set (Fin d → ℤ))) := by
  rw [projToLowerCLM_eq_sum_single]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hsingle : single L r k (u.coeff k) = u.coeff k • single L r k 1 := by
    ext m; simp only [single_coeff, smul_coeff]; split_ifs <;> simp
  rw [hsingle]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- Each finite-mode projection-inclusion `projToLowerCLM L h N` is a compact operator. -/
theorem isCompactOperator_projToLowerCLM (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (N : ℕ) :
    IsCompactOperator (projToLowerCLM L h N) := by
  have heq : (projToLowerCLM L h N : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L r) =
      ∑ k ∈ modeBox d N,
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (single L r k 1)).comp (coeffCLM L s k) := by
    ext1 u
    rw [projToLowerCLM_eq_sum_single, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext m
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, coeffCLM_apply, smul_coeff, single_coeff]
    split_ifs <;> simp
  rw [heq]
  refine Finset.sum_induction _
    (fun G : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L r ↦ IsCompactOperator G)
    (fun _ _ hG hG' ↦ hG.add hG') (by simpa using isCompactOperator_zero) fun k _ ↦ ?_
  rw [ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_of_locallyCompactSpace_dom (coeffCLM L s k)).clm_comp _

/-- Operator-norm approximation error for `projToLowerCLM L h N` against `inclusion h`. -/
theorem norm_projToLowerCLM_sub_inclusion_le (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) {N : ℕ}
    (hN : 1 ≤ N) :
    ‖projToLowerCLM L h N - inclusion h‖ ≤
      (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r)) := by
  have hC : 0 ≤ (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r)) := by
    have := maxLen_nonneg L; have := Real.pi_pos; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  rw [sub_apply, projToLowerCLM_apply, norm_sub_rev, ← map_sub]
  exact norm_inclusion_sub_proj_le h hN u

/-- **Rellich–Kondrachov compactness**: on any periodic box, the Sobolev inclusion
`inclusion h.le : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L r` is a compact operator
whenever `r < s`. -/
theorem isCompactOperator_inclusion (L : Fin d → ℝ) {r s : ℝ} (h : r < s) :
    IsCompactOperator (inclusion (L := L) h.le) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := projToLowerCLM L h.le) ?_
    (Eventually.of_forall (isCompactOperator_projToLowerCLM L h.le))
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(s - r))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 h)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ ↦ (maxLen L / Real.pi) ^ (s - r) * (N : ℝ) ^ (-(s - r)))
      atTop (𝓝 0) := by
    simpa using hpow.const_mul ((maxLen L / Real.pi) ^ (s - r))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact norm_projToLowerCLM_sub_inclusion_le L h.le hN

/-- For every `r ≤ s` and `M : ℝ`, the image of the closed ball `Metric.closedBall 0 M` in
`PeriodicBoxSobolev L s` under `inclusion h` is closed in `PeriodicBoxSobolev L r`. -/
theorem isClosed_image_inclusion_closedBall (L : Fin d → ℝ) {r s : ℝ} (h : r ≤ s) (M : ℝ) :
    IsClosed ((inclusion (L := L) h) '' Metric.closedBall (0 : PeriodicBoxSobolev L s) M) := by
  by_cases hM : M < 0
  · have he : Metric.closedBall (0 : PeriodicBoxSobolev L s) M = ∅ :=
      Metric.closedBall_eq_empty.2 hM
    rw [he, Set.image_empty]
    exact isClosed_empty
  have hM0 : 0 ≤ M := not_lt.1 hM
  refine isSeqClosed_iff_isClosed.1 fun f y hf hfy ↦ ?_
  choose u hu_mem hu_eq using hf
  have hsum_fin (F : Finset (Fin d → ℤ)) :
      ∑ k ∈ F, (normWeight L s k * ‖y.coeff k‖) ^ 2 ≤ M ^ 2 := by
    have hlim : Tendsto (fun n ↦ ∑ k ∈ F, (normWeight L s k * ‖(u n).coeff k‖) ^ 2)
        atTop (𝓝 (∑ k ∈ F, (normWeight L s k * ‖y.coeff k‖) ^ 2)) := by
      refine tendsto_finsetSum F fun k _ ↦ ?_
      have hc : Tendsto (fun n ↦ (u n).coeff k) atTop (𝓝 (y.coeff k)) := by
        simpa only [Function.comp_def, ← hu_eq, inclusion_coeff, coeffCLM_apply] using
          ((coeffCLM L r k).continuous.tendsto y).comp hfy
      exact (hc.norm.const_mul (normWeight L s k)).pow 2
    have hle : ∀ n, ∑ k ∈ F, (normWeight L s k * ‖(u n).coeff k‖) ^ 2 ≤ M ^ 2 := fun n ↦ by
      have hsub : ∑ k ∈ F, (normWeight L s k * ‖(u n).coeff k‖) ^ 2 ≤ ‖u n‖ ^ 2 := by
        have hhas : HasSum (fun k ↦ (normWeight L s k * ‖(u n).coeff k‖) ^ 2) (‖u n‖ ^ 2) := by
          convert hasSum_norm_sq (u n) using 2 with k
          rw [mul_pow, normWeight_sq]
        exact hhas.summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _) |>.trans_eq hhas.tsum_eq
      have hun : ‖u n‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_mem n
      exact hsub.trans (pow_le_pow_left₀ (norm_nonneg _) hun 2)
    exact le_of_tendsto hlim (Eventually.of_forall hle)
  have hsummable : Summable fun k ↦ (normWeight L s k * ‖y.coeff k‖) ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_fin
  let uy : PeriodicBoxSobolev L s :=
    { coeff := y.coeff
      memℓp := by
        rw [memℓp_gen_iff (by norm_num)]
        convert hsummable using 1
        ext k
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg
          (normWeight_nonneg L s k)] }
  have huy_norm : ‖uy‖ ≤ M := by
    have hhas : HasSum (fun k ↦ (normWeight L s k * ‖y.coeff k‖) ^ 2) (‖uy‖ ^ 2) := by
      convert hasSum_norm_sq uy using 2 with k
      rw [mul_pow, normWeight_sq]
    have hsq : ‖uy‖ ^ 2 ≤ M ^ 2 := hhas.tsum_eq ▸ hsummable.tsum_le_of_sum_le hsum_fin
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM0 two_ne_zero).1 hsq
  refine ⟨uy, ?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using huy_norm
  · ext k; simp [uy]

/-- **Rellich–Kondrachov closed-ball compactness**: for `r < s` and any `M : ℝ`, the image of
`Metric.closedBall 0 M` in `PeriodicBoxSobolev L s` under `inclusion h.le` is compact in
`PeriodicBoxSobolev L r`. -/
theorem isCompact_image_inclusion_closedBall (L : Fin d → ℝ) {r s : ℝ} (h : r < s) (M : ℝ) :
    IsCompact ((inclusion (L := L) h.le) '' Metric.closedBall (0 : PeriodicBoxSobolev L s) M) := by
  have hcl := (isClosed_image_inclusion_closedBall L h.le M).closure_eq
  have hc := (isCompactOperator_inclusion L h).isCompact_closure_image_closedBall M
  simpa only [ContinuousLinearMap.coe_coe, hcl] using hc

end RellichCompactness

/-! ### 2. Sharp Hilbert-Scale Operator Interpolation on `PeriodicBoxSobolev` -/

section HilbertScaleInterpolation

variable {d : ℕ}

private theorem le_interp_of_mem_Icc {s₀ s₁ θ : ℝ} (hs : s₀ ≤ s₁) (hθ : θ ∈ Set.Icc 0 1) :
    s₀ ≤ (1 - θ) * s₀ + θ * s₁ := by nlinarith [hθ.1, hθ.2]

private theorem interp_le_of_mem_Icc {s₀ s₁ θ : ℝ} (hs : s₀ ≤ s₁) (hθ : θ ∈ Set.Icc 0 1) :
    (1 - θ) * s₀ + θ * s₁ ≤ s₁ := by nlinarith [hθ.1, hθ.2]

private theorem mul_rpow_interp {a b c θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hθ : θ ∈ Set.Icc 0 1) :
    (a * b) ^ (1 - θ) * (a * c) ^ θ = a * (b ^ (1 - θ) * c ^ θ) := by
  rw [Real.mul_rpow ha hb, Real.mul_rpow ha hc]
  have ha_pow : a ^ (1 - θ) * a ^ θ = a := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · by_cases h0 : θ = 0
      · subst h0; simp
      · by_cases h1 : θ = 1
        · subst h1; simp
        · simp [Real.zero_rpow (sub_ne_zero.2 (Ne.symm h1))]
    · rw [← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_one]
  calc a ^ (1 - θ) * b ^ (1 - θ) * (a ^ θ * c ^ θ)
      = (a ^ (1 - θ) * a ^ θ) * (b ^ (1 - θ) * c ^ θ) := by ring
    _ = a * (b ^ (1 - θ) * c ^ θ) := by rw [ha_pow]

private theorem finset_sum_norm_sq_le {L : Fin d → ℝ} {r : ℝ} (F : Finset (Fin d → ℤ))
    (u : PeriodicBoxSobolev L r) :
    ∑ k ∈ F, (normWeight L r k * ‖u.coeff k‖) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hhas : HasSum (fun k ↦ (normWeight L r k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k
    rw [mul_pow, normWeight_sq]
  exact (hhas.summable.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans_eq hhas.tsum_eq

private theorem norm_finset_bilinear_le {L : Fin d → ℝ} {r₁ r₂ : ℝ} (F : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℝ) (b : PeriodicBoxSobolev L r₁) (c : PeriodicBoxSobolev L r₂)
    (hbound : ∀ k ∈ F, a k ≤ normWeight L r₁ k * ‖b.coeff k‖ * (normWeight L r₂ k * ‖c.coeff k‖)) :
    ∑ k ∈ F, a k ≤ ‖b‖ * ‖c‖ := by
  have h1 : ∑ k ∈ F, a k ≤
      ∑ k ∈ F, (normWeight L r₁ k * ‖b.coeff k‖) * (normWeight L r₂ k * ‖c.coeff k‖) :=
    Finset.sum_le_sum hbound
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun k ↦ normWeight L r₁ k * ‖b.coeff k‖) (fun k ↦ normWeight L r₂ k * ‖c.coeff k‖)
  have hsq : (∑ k ∈ F, (normWeight L r₁ k * ‖b.coeff k‖) *
      (normWeight L r₂ k * ‖c.coeff k‖)) ^ 2 ≤ (‖b‖ * ‖c‖) ^ 2 := by
    refine hcs.trans ?_
    rw [mul_pow]
    exact mul_le_mul (finset_sum_norm_sq_le F b) (finset_sum_norm_sq_le F c)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  exact h1.trans <| (pow_le_pow_iff_left₀
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (normWeight_nonneg _ _ _) (norm_nonneg _))
      (mul_nonneg (normWeight_nonneg _ _ _) (norm_nonneg _)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).1 hsq

private noncomputable def hadamardAlpha (L : Fin d → ℝ) (s₀ s₁ θ : ℝ) (k : Fin d → ℤ) (z : ℂ) :
    ℂ :=
  ((1 + freqSq L k : ℝ) : ℂ) ^ (-((z - (θ : ℂ)) * (((s₁ - s₀ : ℝ) / 2 : ℝ) : ℂ)))

private noncomputable def hadamardBeta (L : Fin d → ℝ) (s₀ s₁ s : ℝ) (m : Fin d → ℤ) (z : ℂ) :
    ℂ :=
  ((1 + freqSq L m : ℝ) : ℂ) ^ ((((s + s₀) / 2 : ℝ) : ℂ) + (((s₁ - s₀) / 2 : ℝ) : ℂ) * z)

private theorem norm_hadamardAlpha (L : Fin d → ℝ) (s₀ s₁ θ : ℝ) (k : Fin d → ℤ) (z : ℂ) :
    ‖hadamardAlpha L s₀ s₁ θ k z‖ = (1 + freqSq L k) ^ (-(z.re - θ) * ((s₁ - s₀) / 2)) := by
  have hpos : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
  rw [hadamardAlpha, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  congr 1
  simp only [neg_re, mul_re, sub_re, ofReal_re, ofReal_im, sub_im, sub_zero]
  ring

private theorem norm_hadamardBeta (L : Fin d → ℝ) (s₀ s₁ s : ℝ) (m : Fin d → ℤ) (z : ℂ) :
    ‖hadamardBeta L s₀ s₁ s m z‖ = (1 + freqSq L m) ^ ((s + s₀) / 2 + ((s₁ - s₀) / 2) * z.re) := by
  have hpos : 0 < 1 + freqSq L m := by linarith [freqSq_nonneg L m]
  rw [hadamardBeta, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  congr 1
  simp only [add_re, ofReal_re, mul_re, ofReal_im]
  ring

private theorem hadamard_U_norm (L : Fin d → ℝ) (s₀ s₁ s θ r : ℝ)
    (N : ℕ) (u : PeriodicBoxSobolev L s) (U : ℂ → PeriodicBoxSobolev L r)
    (hU_coeff : ∀ z k, (U z).coeff k =
      if k ∈ modeBox d N then hadamardAlpha L s₀ s₁ θ k z * u.coeff k else 0)
    (z : ℂ) (hr : r + 2 * (-(z.re - θ) * ((s₁ - s₀) / 2)) = s) :
    ‖U z‖ = ‖proj L s N u‖ := by
  have hhas : HasSum (fun k ↦ boxVol L * (1 + freqSq L k) ^ r * ‖(U z).coeff k‖ ^ 2)
      (‖proj L s N u‖ ^ 2) := by
    convert hasSum_norm_sq (proj L s N u) using 2 with k
    rw [hU_coeff, proj_coeff]
    split_ifs
    · have hpos : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
      rw [norm_mul, norm_hadamardAlpha, mul_pow, ← Real.rpow_two ((1 + freqSq L k) ^ _),
        ← Real.rpow_mul hpos.le, ← _root_.mul_assoc, mul_right_comm (boxVol L),
        _root_.mul_assoc (boxVol L), ← Real.rpow_add hpos]
      have hexp : -(z.re - θ) * ((s₁ - s₀) / 2) * 2 + r = s := by linarith
      rw [hexp]
    · simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((hasSum_norm_sq (U z)).unique hhas)

private theorem hadamard_bddAbove {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ}
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    (N M : ℕ) (u v : PeriodicBoxSobolev L s) (V : ℂ → PeriodicBoxSobolev L s₀)
    (hV_coeff : ∀ z m, (V z).coeff m =
      ∑ k ∈ modeBox d N,
        hadamardAlpha L s₀ s₁ θ k z * u.coeff k * (T₀ (single L s₀ k 1)).coeff m) :
    BddAbove ((norm ∘ fun z ↦ (boxVol L : ℂ) * ∑ m ∈ modeBox d M,
      hadamardBeta L s₀ s₁ s m z * starRingEnd ℂ (v.coeff m) * (V z).coeff m) ''
      HadamardThreeLines.verticalClosedStrip 0 1) := by
  let Cα : (Fin d → ℤ) → ℝ := fun k ↦
    max ((1 + freqSq L k) ^ (θ * ((s₁ - s₀) / 2)))
        ((1 + freqSq L k) ^ (-(1 - θ) * ((s₁ - s₀) / 2)))
  let Cβ : (Fin d → ℤ) → ℝ := fun m ↦
    max ((1 + freqSq L m) ^ ((s + s₀) / 2))
        ((1 + freqSq L m) ^ ((s + s₀) / 2 + (s₁ - s₀) / 2))
  let B : ℝ := boxVol L * ∑ m ∈ modeBox d M, Cβ m * ‖v.coeff m‖ *
    ∑ k ∈ modeBox d N, Cα k * ‖u.coeff k‖ * ‖(T₀ (single L s₀ k 1)).coeff m‖
  refine ⟨B, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simp only [HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc] at hz
  have hge (q : Fin d → ℤ) : 1 ≤ 1 + freqSq L q := le_add_of_nonneg_right (freqSq_nonneg L q)
  have hα_le (k : Fin d → ℤ) : ‖hadamardAlpha L s₀ s₁ θ k z‖ ≤ Cα k := by
    rw [norm_hadamardAlpha]
    rcases le_or_gt 0 ((s₁ - s₀) / 2) with hpos | hneg
    · exact (Real.rpow_le_rpow_of_exponent_le (hge k) (by nlinarith [hz.1])).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le (hge k) (by nlinarith [hz.2])).trans
        (le_max_right _ _)
  have hβ_le (m : Fin d → ℤ) : ‖hadamardBeta L s₀ s₁ s m z‖ ≤ Cβ m := by
    rw [norm_hadamardBeta]
    rcases le_or_gt 0 ((s₁ - s₀) / 2) with hpos | hneg
    · exact (Real.rpow_le_rpow_of_exponent_le (hge m) (by nlinarith [hz.2])).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le (hge m) (by nlinarith [hz.1])).trans
        (le_max_left _ _)
  dsimp only [Function.comp_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boxVol_pos L).le]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
    (boxVol_pos L).le
  rw [norm_mul, norm_mul, Complex.norm_conj, hV_coeff]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (hβ_le m) (norm_nonneg _))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)) (norm_nonneg _)
    (mul_nonneg ((Real.rpow_nonneg (by linarith [freqSq_nonneg L m]) _).trans (le_max_left _ _))
      (norm_nonneg _))
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hα_le k) (norm_nonneg _))
    (norm_nonneg _)

private theorem hadamard_finite_mode_bound {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ u, ‖T₀ u‖ ≤ M₀ * ‖u‖)
    (h₁ : ∀ u : PeriodicBoxSobolev L s₁, ∃ v : PeriodicBoxSobolev L s₁,
      inclusion hs v = T₀ (inclusion hs u) ∧ ‖v‖ ≤ M₁ * ‖u‖)
    (N : ℕ) (u : PeriodicBoxSobolev L s) :
    ∃ v : PeriodicBoxSobolev L s,
      inclusion (hs_eq ▸ le_interp_of_mem_Icc hs hθ) v =
        T₀ (inclusion (hs_eq ▸ le_interp_of_mem_Icc hs hθ) (proj L s N u)) ∧
      ‖v‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖proj L s N u‖ := by
  have hs₀ : s₀ ≤ s := hs_eq ▸ le_interp_of_mem_Icc hs hθ
  have hs₁ : s ≤ s₁ := hs_eq ▸ interp_le_of_mem_Icc hs hθ
  let u₁ : PeriodicBoxSobolev L s₁ := projLift L s s₁ N u
  obtain ⟨v₁, hv₁_eq, _⟩ := h₁ u₁
  let v : PeriodicBoxSobolev L s := inclusion hs₁ v₁
  have hv_eq : inclusion hs₀ v = T₀ (inclusion hs₀ (proj L s N u)) := by
    calc inclusion hs₀ v = inclusion hs v₁ := inclusion_comp hs₀ hs₁ v₁
      _ = T₀ (inclusion hs u₁) := hv₁_eq
      _ = T₀ (inclusion hs₀ (proj L s N u)) := by congr 1; ext k; simp [u₁]
  refine ⟨v, hv_eq, ?_⟩
  have hM_bound (M : ℕ) :
      ‖proj L s M v‖ ^ 2 ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖proj L s N u‖ * ‖v‖ := by
    let α := hadamardAlpha L s₀ s₁ θ
    let β := hadamardBeta L s₀ s₁ s
    let U (z : ℂ) : PeriodicBoxSobolev L s₁ :=
      ∑ k ∈ modeBox d N, (α k z * u.coeff k) • single L s₁ k 1
    let V (z : ℂ) : PeriodicBoxSobolev L s₀ := T₀ (inclusion hs (U z))
    let f : ℂ → ℂ := fun z ↦
      (boxVol L : ℂ) * ∑ m ∈ modeBox d M, β m z * starRingEnd ℂ (v.coeff m) * (V z).coeff m
    have hbase_pos (k : Fin d → ℤ) : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
    have hbase_ne (k : Fin d → ℤ) : ((1 + freqSq L k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (hbase_pos k).ne'
    have hV_coeff (z : ℂ) (m : Fin d → ℤ) : (V z).coeff m =
        ∑ k ∈ modeBox d N, (α k z * u.coeff k) * (T₀ (single L s₀ k 1)).coeff m := by
      have hU_incl : inclusion hs (U z) =
          ∑ k ∈ modeBox d N, (α k z * u.coeff k) • single L s₀ k 1 := by
        ext q
        simp only [U, inclusion_coeff, map_sum, map_smul, sum_coeff, smul_coeff, single_coeff]
      simp only [V, hU_incl, map_sum, map_smul, sum_coeff, smul_coeff]
    have hf_diff : Differentiable ℂ f := by
      refine Differentiable.const_mul (Differentiable.fun_sum fun m _ ↦ ?_) _
      have hβ_diff : Differentiable ℂ (β m) :=
        (((differentiable_id.const_mul _).const_add _)).const_cpow (Or.inl (hbase_ne m))
      have hV_diff : Differentiable ℂ (fun z ↦ (V z).coeff m) := by
        simp_rw [hV_coeff]
        refine Differentiable.fun_sum fun k _ ↦ ?_
        have hα_diff : Differentiable ℂ (α k) :=
          (((differentiable_id.sub_const _).mul_const _).neg).const_cpow (Or.inl (hbase_ne k))
        exact (hα_diff.mul_const _).mul_const _
      exact (hβ_diff.mul_const _).mul hV_diff
    have hU_coeff (z : ℂ) (k : Fin d → ℤ) :
        (U z).coeff k = if k ∈ modeBox d N then α k z * u.coeff k else 0 := by
      simp [U, sum_coeff, smul_coeff, single_coeff]
    have hU_norm0 (z : ℂ) (hz : z.re = 0) : ‖inclusion hs (U z)‖ = ‖proj L s N u‖ :=
      hadamard_U_norm L s₀ s₁ s θ s₀ N u (fun z ↦ inclusion hs (U z))
        (fun z k ↦ by simp [hU_coeff, α]) z (by rw [hz]; linarith)
    have hU_norm1 (z : ℂ) (hz : z.re = 1) : ‖U z‖ = ‖proj L s N u‖ :=
      hadamard_U_norm L s₀ s₁ s θ s₁ N u U hU_coeff z (by rw [hz]; linarith)
    have hedge (z : ℂ) {r : ℝ} (hr_exp : (s + s₀) / 2 + ((s₁ - s₀) / 2) * z.re = (s + r) / 2)
        (w : PeriodicBoxSobolev L r) (hw_coeff : ∀ m, (V z).coeff m = w.coeff m) :
        ‖f z‖ ≤ ‖v‖ * ‖w‖ := by
      have hf_eq : ‖f z‖ ≤ ∑ m ∈ modeBox d M,
          (normWeight L s m * ‖v.coeff m‖) * (normWeight L r m * ‖w.coeff m‖) := by
        dsimp only [f]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boxVol_pos L).le]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (boxVol_pos L).le).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul, norm_mul, norm_hadamardBeta, hr_exp, Complex.norm_conj, hw_coeff]
        have hsqrt : boxVol L = Real.sqrt (boxVol L) * Real.sqrt (boxVol L) :=
          (Real.mul_self_sqrt (boxVol_pos L).le).symm
        have hrpow : (1 + freqSq L m) ^ ((s + r) / 2) =
            sobolevWeight L s m * sobolevWeight L r m := by
          rw [sobolevWeight_def, sobolevWeight_def, ← Real.rpow_add (hbase_pos m), ← add_div]
        rw [hsqrt, hrpow, normWeight_def, normWeight_def]
        exact le_of_eq (by ring)
      exact hf_eq.trans <| norm_finset_bilinear_le (modeBox d M) _ v w (fun _ _ ↦ le_rfl)
    have hf_edge0 : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖f z‖ ≤ ‖v‖ * (M₀ * ‖proj L s N u‖) := by
      rintro z (hz : z.re = 0)
      have hbd := hedge z (r := s₀) (by rw [hz]; ring) (V z) (fun _ ↦ rfl)
      have hVz : ‖V z‖ ≤ M₀ * ‖proj L s N u‖ :=
        (h₀ (inclusion hs (U z))).trans_eq (by rw [hU_norm0 z hz])
      exact hbd.trans (mul_le_mul_of_nonneg_left hVz (norm_nonneg v))
    have hf_edge1 : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖f z‖ ≤ ‖v‖ * (M₁ * ‖proj L s N u‖) := by
      rintro z (hz : z.re = 1)
      obtain ⟨w₁, hw₁_eq, hw₁_norm⟩ := h₁ (U z)
      have hbd := hedge z (r := s₁) (by rw [hz]; ring) w₁ fun m ↦ by
        change (T₀ (inclusion hs (U z))).coeff m = w₁.coeff m
        rw [← hw₁_eq, inclusion_coeff]
      exact hbd.trans (mul_le_mul_of_nonneg_left (hw₁_norm.trans_eq (by rw [hU_norm1 z hz]))
        (norm_nonneg v))
    have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      zero_lt_one (z := (θ : ℂ))
      (by simp [HadamardThreeLines.verticalClosedStrip, hθ.1, hθ.2])
      hf_diff.diffContOnCl (hadamard_bddAbove T₀ N M u v V hV_coeff) hf_edge0 hf_edge1
    simp only [Complex.ofReal_re, sub_zero, div_one] at hhad
    have hf_theta : f (θ : ℂ) = ((‖proj L s M v‖ ^ 2 : ℝ) : ℂ) := by
      have hU_th : U (θ : ℂ) = u₁ := by
        ext k
        simp only [U, u₁, projLift_coeff, sum_coeff, smul_coeff, single_coeff]
        split_ifs with hk <;> simp [α, hadamardAlpha, hk]
      have hV_th : ∀ m, (V (θ : ℂ)).coeff m = v.coeff m := fun m ↦ by
        change (T₀ (inclusion hs (U (θ : ℂ)))).coeff m = v.coeff m
        rw [hU_th, ← hv₁_eq, inclusion_coeff]; simp [v]
      have hβ_th (m : Fin d → ℤ) : β m (θ : ℂ) = (((1 + freqSq L m) ^ s : ℝ) : ℂ) := by
        have hexp : (((s + s₀) / 2 : ℝ) : ℂ) + (((s₁ - s₀) / 2 : ℝ) : ℂ) * (θ : ℂ) = (s : ℂ) := by
          norm_cast; linarith
        simp only [β, hadamardBeta]; rw [hexp, Complex.ofReal_cpow (hbase_pos m).le]
      have hsum_eq : ∑ m ∈ modeBox d M, boxVol L * (1 + freqSq L m) ^ s * ‖v.coeff m‖ ^ 2 =
          ‖proj L s M v‖ ^ 2 := by
        rw [← (hasSum_norm_sq (proj L s M v)).tsum_eq, tsum_eq_sum (s := modeBox d M)]
        · exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
        · intro m hm; simp [hm]
      dsimp only [f]
      rw [← hsum_eq, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hβ_th, hV_th, _root_.mul_assoc,
        _root_.mul_comm ((starRingEnd ℂ) (v.coeff m)) (v.coeff m),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hf_theta, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      mul_rpow_interp (norm_nonneg v) (mul_nonneg hM₀ (norm_nonneg _))
        (mul_nonneg hM₁ (norm_nonneg _)) hθ,
      _root_.mul_comm M₀, _root_.mul_comm M₁,
      mul_rpow_interp (norm_nonneg (proj L s N u)) hM₀ hM₁ hθ] at hhad
    linarith
  have hsq : ‖v‖ ^ 2 ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖proj L s N u‖ * ‖v‖ :=
    le_of_tendsto (((tendsto_proj L s v).norm).pow 2) (Eventually.of_forall hM_bound)
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
  · calc ‖v‖ = 0 := hv0.symm
      _ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖proj L s N u‖ := by positivity
  · rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hv_pos

private theorem exists_interp_value {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ u, ‖T₀ u‖ ≤ M₀ * ‖u‖)
    (h₁ : ∀ u : PeriodicBoxSobolev L s₁, ∃ v : PeriodicBoxSobolev L s₁,
      inclusion hs v = T₀ (inclusion hs u) ∧ ‖v‖ ≤ M₁ * ‖u‖)
    (u : PeriodicBoxSobolev L s) :
    ∃ y : PeriodicBoxSobolev L s,
      inclusion (hs_eq ▸ le_interp_of_mem_Icc hs hθ) y =
        T₀ (inclusion (hs_eq ▸ le_interp_of_mem_Icc hs hθ) u) ∧
      ‖y‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ := by
  have hs₀ : s₀ ≤ s := hs_eq ▸ le_interp_of_mem_Icc hs hθ
  let C : ℝ := M₀ ^ (1 - θ) * M₁ ^ θ
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _)
  have hN (N : ℕ) := hadamard_finite_mode_bound hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ N u
  choose v hv_eq hv_norm using hN
  have hdiff (N K : ℕ) : ‖v N - v K‖ ≤ C * ‖proj L s N u - proj L s K u‖ := by
    let M := max N K
    have hproj_eq : proj L s M (proj L s N u - proj L s K u) = proj L s N u - proj L s K u := by
      ext k
      rw [proj_coeff, sub_coeff, proj_coeff, proj_coeff]
      by_cases hkN : k ∈ modeBox d N <;> by_cases hkK : k ∈ modeBox d K
      · have hkM : k ∈ modeBox d M := modeBox_mono (le_max_left N K) hkN
        simp [hkN, hkK, hkM]
      · have hkM : k ∈ modeBox d M := modeBox_mono (le_max_left N K) hkN
        simp [hkN, hkK, hkM]
      · have hkM : k ∈ modeBox d M := modeBox_mono (le_max_right N K) hkK
        simp [hkN, hkK, hkM]
      · simp [hkN, hkK]
    obtain ⟨w, hw_eq, hw_norm⟩ :=
      hadamard_finite_mode_bound hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ M (proj L s N u - proj L s K u)
    have hvw : v N - v K = w := by
      apply inclusion_injective hs₀
      rw [map_sub, hv_eq N, hv_eq K, hw_eq, hproj_eq, map_sub, map_sub]
    rw [hvw, ← hproj_eq]
    exact hw_norm
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcauchy_u : CauchySeq (fun N ↦ proj L s N u) := (tendsto_proj L s u).cauchySeq
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 hcauchy_u (ε / (C + 1)) (by positivity)
    refine ⟨N₀, fun N hN K hK ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖v N - v K‖ ≤ C * ‖proj L s N u - proj L s K u‖ := hdiff N K
      _ < (C + 1) * (ε / (C + 1)) := by
          have hlt := hN₀ N hN K hK
          rw [dist_eq_norm] at hlt
          nlinarith [norm_nonneg (proj L s N u - proj L s K u)]
      _ = ε := by field_simp [(by positivity : (0 : ℝ) < C + 1).ne']
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, ?_, ?_⟩
  · have hlhs : Tendsto (fun N ↦ inclusion hs₀ (v N)) atTop (𝓝 (inclusion hs₀ y)) :=
      ((inclusion hs₀).continuous.tendsto y).comp hy
    have hrhs : Tendsto (fun N ↦ T₀ (inclusion hs₀ (proj L s N u))) atTop
        (𝓝 (T₀ (inclusion hs₀ u))) :=
      ((T₀.comp (inclusion hs₀)).continuous.tendsto u).comp (tendsto_proj L s u)
    have hveq : (fun N ↦ inclusion hs₀ (v N)) = fun N ↦ T₀ (inclusion hs₀ (proj L s N u)) :=
      funext hv_eq
    rw [hveq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  · refine le_of_tendsto hy.norm (Eventually.of_forall fun N ↦ ?_)
    exact (hv_norm N).trans (mul_le_mul_of_nonneg_left (norm_proj_le L s N u) hC)

/-- **Sharp Hilbert-scale operator interpolation**: given `s₀ ≤ s₁`, `θ ∈ [0, 1]`,
`s = (1 - θ) * s₀ + θ * s₁`, and a bounded linear operator `T₀` on `H^{s₀}` with bound `M₀`
whose restriction to `H^{s₁}` maps into `H^{s₁}` with bound `M₁`, `T₀` restricts to a continuous
linear operator `interpCLM` on `H^s` with norm at most `M₀ ^ (1 - θ) * M₁ ^ θ`. -/
def interpCLM {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁) (hθ : θ ∈ Set.Icc 0 1)
    (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ u, ‖T₀ u‖ ≤ M₀ * ‖u‖)
    (h₁ : ∀ u : PeriodicBoxSobolev L s₁, ∃ v : PeriodicBoxSobolev L s₁,
      inclusion hs v = T₀ (inclusion hs u) ∧ ‖v‖ ≤ M₁ * ‖u‖) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  let hs₀ : s₀ ≤ s := hs_eq ▸ le_interp_of_mem_Icc hs hθ
  let val : PeriodicBoxSobolev L s → PeriodicBoxSobolev L s := fun u ↦
    (exists_interp_value hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u).choose
  have hval_eq (u : PeriodicBoxSobolev L s) : inclusion hs₀ (val u) = T₀ (inclusion hs₀ u) :=
    (exists_interp_value hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u).choose_spec.1
  have hval_norm (u : PeriodicBoxSobolev L s) :
      ‖val u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ :=
    (exists_interp_value hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u).choose_spec.2
  LinearMap.mkContinuous
    { toFun := val
      map_add' := fun u v ↦ inclusion_injective hs₀ <| by
        rw [hval_eq, map_add, map_add, map_add, hval_eq, hval_eq]
      map_smul' := fun c u ↦ inclusion_injective hs₀ <| by
        rw [hval_eq, map_smul, map_smul, map_smul, hval_eq, RingHom.id_apply] }
    (M₀ ^ (1 - θ) * M₁ ^ θ) hval_norm

/-- Compatibility of `interpCLM` with `T₀` under the Sobolev inclusion `H^s ↪ H^{s₀}`. -/
@[simp] theorem inclusion_interpCLM {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ u, ‖T₀ u‖ ≤ M₀ * ‖u‖)
    (h₁ : ∀ u : PeriodicBoxSobolev L s₁, ∃ v : PeriodicBoxSobolev L s₁,
      inclusion hs v = T₀ (inclusion hs u) ∧ ‖v‖ ≤ M₁ * ‖u‖)
    (hs₀ : s₀ ≤ s) (u : PeriodicBoxSobolev L s) :
    inclusion hs₀ (interpCLM hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u) = T₀ (inclusion hs₀ u) :=
  (exists_interp_value hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u).choose_spec.1

theorem interpCLM_def {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁) (hθ : θ ∈ Set.Icc 0 1)
    (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ u, ‖T₀ u‖ ≤ M₀ * ‖u‖)
    (h₁ : ∀ u : PeriodicBoxSobolev L s₁, ∃ v : PeriodicBoxSobolev L s₁,
      inclusion hs v = T₀ (inclusion hs u) ∧ ‖v‖ ≤ M₁ * ‖u‖)
    (hs₀ : s₀ ≤ s) (u : PeriodicBoxSobolev L s) :
    (interpCLM hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u).coeff = (T₀ (inclusion hs₀ u)).coeff := by
  ext k
  rw [← inclusion_coeff hs₀, inclusion_interpCLM]

/-- Pointwise sharp Hilbert-scale norm bound for `interpCLM`. -/
theorem norm_interpCLM_le {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ u, ‖T₀ u‖ ≤ M₀ * ‖u‖)
    (h₁ : ∀ u : PeriodicBoxSobolev L s₁, ∃ v : PeriodicBoxSobolev L s₁,
      inclusion hs v = T₀ (inclusion hs u) ∧ ‖v‖ ≤ M₁ * ‖u‖)
    (u : PeriodicBoxSobolev L s) :
    ‖interpCLM hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ :=
  (exists_interp_value hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁ u).choose_spec.2

/-- Sharp operator-norm bound `‖interpCLM‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem opNorm_interpCLM_le {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ u, ‖T₀ u‖ ≤ M₀ * ‖u‖)
    (h₁ : ∀ u : PeriodicBoxSobolev L s₁, ∃ v : PeriodicBoxSobolev L s₁,
      inclusion hs v = T₀ (inclusion hs u) ∧ ‖v‖ ≤ M₁ * ‖u‖) :
    ‖interpCLM hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.rpow_nonneg hM₀ _) (Real.rpow_nonneg hM₁ _))
    (norm_interpCLM_le hs hθ hs_eq T₀ hM₀ hM₁ h₀ h₁)

/-- Convenience Hilbert-scale interpolation when `T₁ : H^{s₁} →L[ℂ] H^{s₁}` is given directly
and agrees with `T₀` under `inclusion hs`. -/
def interpCLMOfCLM {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁) (hθ : θ ∈ Set.Icc 0 1)
    (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    (T₁ : PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₁)
    (hT : ∀ u, inclusion hs (T₁ u) = T₀ (inclusion hs u)) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  interpCLM hs hθ hs_eq T₀ (norm_nonneg T₀) (norm_nonneg T₁) T₀.le_opNorm
    fun u ↦ ⟨T₁ u, hT u, T₁.le_opNorm u⟩

theorem interpCLMOfCLM_def {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁) (hθ : θ ∈ Set.Icc 0 1)
    (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    (T₁ : PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₁)
    (hT : ∀ u, inclusion hs (T₁ u) = T₀ (inclusion hs u)) :
    interpCLMOfCLM hs hθ hs_eq T₀ T₁ hT =
      interpCLM hs hθ hs_eq T₀ (norm_nonneg T₀) (norm_nonneg T₁) T₀.le_opNorm
        fun u ↦ ⟨T₁ u, hT u, T₁.le_opNorm u⟩ := by rfl

@[simp] theorem inclusion_interpCLMOfCLM {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    (T₁ : PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₁)
    (hT : ∀ u, inclusion hs (T₁ u) = T₀ (inclusion hs u)) (hs₀ : s₀ ≤ s)
    (u : PeriodicBoxSobolev L s) :
    inclusion hs₀ (interpCLMOfCLM hs hθ hs_eq T₀ T₁ hT u) = T₀ (inclusion hs₀ u) :=
  inclusion_interpCLM hs hθ hs_eq T₀ (norm_nonneg T₀) (norm_nonneg T₁) T₀.le_opNorm _ hs₀ u

theorem interpCLMOfCLM_inclusion {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    (T₁ : PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₁)
    (hT : ∀ u, inclusion hs (T₁ u) = T₀ (inclusion hs u)) (hs₁ : s ≤ s₁)
    (u : PeriodicBoxSobolev L s₁) :
    interpCLMOfCLM hs hθ hs_eq T₀ T₁ hT (inclusion hs₁ u) = inclusion hs₁ (T₁ u) := by
  have hs₀ : s₀ ≤ s := hs_eq ▸ le_interp_of_mem_Icc hs hθ
  apply inclusion_injective hs₀
  rw [inclusion_interpCLMOfCLM, inclusion_comp, inclusion_comp, hT]

theorem norm_interpCLMOfCLM_le {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    (T₁ : PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₁)
    (hT : ∀ u, inclusion hs (T₁ u) = T₀ (inclusion hs u)) (u : PeriodicBoxSobolev L s) :
    ‖interpCLMOfCLM hs hθ hs_eq T₀ T₁ hT u‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖u‖ :=
  norm_interpCLM_le hs hθ hs_eq T₀ (norm_nonneg T₀) (norm_nonneg T₁) T₀.le_opNorm _ u

theorem opNorm_interpCLMOfCLM_le {L : Fin d → ℝ} {s₀ s₁ s θ : ℝ} (hs : s₀ ≤ s₁)
    (hθ : θ ∈ Set.Icc 0 1) (hs_eq : s = (1 - θ) * s₀ + θ * s₁)
    (T₀ : PeriodicBoxSobolev L s₀ →L[ℂ] PeriodicBoxSobolev L s₀)
    (T₁ : PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₁)
    (hT : ∀ u, inclusion hs (T₁ u) = T₀ (inclusion hs u)) :
    ‖interpCLMOfCLM hs hθ hs_eq T₀ T₁ hT‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  opNorm_interpCLM_le hs hθ hs_eq T₀ (norm_nonneg T₀) (norm_nonneg T₁) T₀.le_opNorm _

end HilbertScaleInterpolation

/-! ### 3. Arbitrary Odd-Power Nonlinearity `|u|^{2p} u` (`s > d / 2`) -/

section OddPower

variable {d : ℕ}

/-- The odd-power nonlinearity `|u|^{2p} u` on `PeriodicBoxSobolev L s` (`s > d / 2`), defined
recursively by `oddPower hs 0 u = u` and `oddPower hs (p + 1) u = (u * conj u) * oddPower hs p u`.
-/
def oddPower {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    ℕ → PeriodicBoxSobolev L s → PeriodicBoxSobolev L s
  | 0, u => u
  | p + 1, u => mul hs (mul hs u (conj u)) (oddPower hs p u)

@[simp] theorem oddPower_zero {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : oddPower hs 0 u = u := by rfl

theorem oddPower_succ {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ)
    (u : PeriodicBoxSobolev L s) :
    oddPower hs (p + 1) u = mul hs (mul hs u (conj u)) (oddPower hs p u) := by rfl

theorem oddPower_one_eq_cubic {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBoxSobolev L s) : oddPower hs 1 u = cubic hs u := by
  rw [oddPower_succ, oddPower_zero, cubic_def]

@[simp] theorem oddPower_zero_apply {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ) :
    oddPower hs p (0 : PeriodicBoxSobolev L s) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [oddPower_succ, ih, mul_zero]

/-- Pointwise evaluation of `oddPower hs p u`:
`eval a b (oddPower hs p u) x = |eval a b u x| ^ (2p) * eval a b u x`. -/
theorem eval_oddPower (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (oddPower hs p u) x = ((‖eval a b u x‖ ^ (2 * p) : ℝ) : ℂ) * eval a b u x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [oddPower_succ, eval_mul a b hs, eval_mul a b hs, eval_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ih]
    push_cast
    rw [show 2 * (p + 1) = 2 + 2 * p by omega, pow_add]
    ring

/-- Polynomial norm bound for `oddPower`:
`‖oddPower hs p u‖ ≤ (algConst L s) ^ (2 * p) * ‖u‖ ^ (2 * p + 1)`. -/
theorem norm_oddPower_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ)
    (u : PeriodicBoxSobolev L s) :
    ‖oddPower hs p u‖ ≤ algConst L s ^ (2 * p) * ‖u‖ ^ (2 * p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hC := algConst_nonneg L s
    have h2 : ‖mul hs u (conj u)‖ ≤ algConst L s * ‖u‖ ^ 2 := by
      have h := norm_mul_le hs u (conj u)
      rw [norm_conj] at h
      exact h.trans_eq (by ring)
    rw [oddPower_succ]
    refine (norm_mul_le hs _ _).trans ?_
    calc algConst L s * ‖mul hs u (conj u)‖ * ‖oddPower hs p u‖
        ≤ algConst L s * (algConst L s * ‖u‖ ^ 2) *
            (algConst L s ^ (2 * p) * ‖u‖ ^ (2 * p + 1)) := by
          gcongr
      _ = algConst L s ^ (2 * (p + 1)) * ‖u‖ ^ (2 * (p + 1) + 1) := by
          rw [show 2 * (p + 1) + 1 = 2 + (2 * p + 1) by omega,
            show 2 * (p + 1) = 2 + 2 * p by omega, pow_add, pow_add]
          ring

/-- Local Lipschitz bound for `oddPower` in `PeriodicBoxSobolev L s`:
`‖oddPower hs p u - oddPower hs p v‖ ≤ (2p + 1) * algConst^(2p) * max ‖u‖ ‖v‖^(2p) * ‖u - v‖`.
-/
theorem norm_oddPower_sub_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ)
    (u v : PeriodicBoxSobolev L s) :
    ‖oddPower hs p u - oddPower hs p v‖ ≤
      ((2 * p + 1 : ℕ) : ℝ) * algConst L s ^ (2 * p) * (max ‖u‖ ‖v‖) ^ (2 * p) * ‖u - v‖ := by
  set M : ℝ := max ‖u‖ ‖v‖
  set C : ℝ := algConst L s
  have hC : 0 ≤ C := algConst_nonneg L s
  have huM : ‖u‖ ≤ M := le_max_left _ _
  have hvM : ‖v‖ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (norm_nonneg u).trans huM
  induction p with
  | zero => simp
  | succ p ih =>
    have hsplit : oddPower hs (p + 1) u - oddPower hs (p + 1) v =
        mul hs (mul hs (u - v) (conj u)) (oddPower hs p u) +
          mul hs (mul hs v (conj (u - v))) (oddPower hs p u) +
          mul hs (mul hs v (conj v)) (oddPower hs p u - oddPower hs p v) := by
      have hcs : conj (u - v) = conj u - conj v := by ext k; simp
      rw [oddPower_succ, oddPower_succ, sub_mul, sub_mul, mul_sub, hcs, mul_sub, sub_mul]
      abel
    have hterm (a b c : PeriodicBoxSobolev L s) :
        ‖mul hs (mul hs a b) c‖ ≤ C ^ 2 * ‖a‖ * ‖b‖ * ‖c‖ :=
      (norm_mul_le hs _ _).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_mul_le hs a b) hC)
          (norm_nonneg c)).trans_eq (by ring)
    have ht1 : ‖mul hs (mul hs (u - v) (conj u)) (oddPower hs p u)‖ ≤
        C ^ (2 * (p + 1)) * M ^ (2 * (p + 1)) * ‖u - v‖ := by
      refine (hterm (u - v) (conj u) (oddPower hs p u)).trans ?_
      rw [norm_conj]
      calc C ^ 2 * ‖u - v‖ * ‖u‖ * ‖oddPower hs p u‖
          ≤ C ^ 2 * ‖u - v‖ * M * (C ^ (2 * p) * M ^ (2 * p + 1)) := by
            gcongr; exact (norm_oddPower_le hs p u).trans (by gcongr)
        _ = C ^ (2 * (p + 1)) * M ^ (2 * (p + 1)) * ‖u - v‖ := by
            rw [show 2 * (p + 1) = 2 + 2 * p by omega, pow_add,
              show 2 + 2 * p = 1 + (2 * p + 1) by omega, pow_add]
            ring
    have ht2 : ‖mul hs (mul hs v (conj (u - v))) (oddPower hs p u)‖ ≤
        C ^ (2 * (p + 1)) * M ^ (2 * (p + 1)) * ‖u - v‖ := by
      refine (hterm v (conj (u - v)) (oddPower hs p u)).trans ?_
      rw [norm_conj]
      calc C ^ 2 * ‖v‖ * ‖u - v‖ * ‖oddPower hs p u‖
          ≤ C ^ 2 * M * ‖u - v‖ * (C ^ (2 * p) * M ^ (2 * p + 1)) := by
            gcongr; exact (norm_oddPower_le hs p u).trans (by gcongr)
        _ = C ^ (2 * (p + 1)) * M ^ (2 * (p + 1)) * ‖u - v‖ := by
            rw [show 2 * (p + 1) = 2 + 2 * p by omega, pow_add,
              show 2 + 2 * p = 1 + (2 * p + 1) by omega, pow_add]
            ring
    have ht3 : ‖mul hs (mul hs v (conj v)) (oddPower hs p u - oddPower hs p v)‖ ≤
        ((2 * p + 1 : ℕ) : ℝ) * C ^ (2 * (p + 1)) * M ^ (2 * (p + 1)) * ‖u - v‖ := by
      refine (hterm v (conj v) (oddPower hs p u - oddPower hs p v)).trans ?_
      rw [norm_conj]
      calc C ^ 2 * ‖v‖ * ‖v‖ * ‖oddPower hs p u - oddPower hs p v‖
          ≤ C ^ 2 * M * M * (((2 * p + 1 : ℕ) : ℝ) * C ^ (2 * p) * M ^ (2 * p) * ‖u - v‖) := by
            gcongr
        _ = ((2 * p + 1 : ℕ) : ℝ) * C ^ (2 * (p + 1)) * M ^ (2 * (p + 1)) * ‖u - v‖ := by
            rw [show 2 * (p + 1) = 2 + 2 * p by omega, pow_add, pow_add]; ring
    rw [hsplit]
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    have hsum := add_le_add (add_le_add ht1 ht2) ht3
    refine hsum.trans_eq ?_
    push_cast; ring

/-- Scalar homogeneity of `oddPower`:
`oddPower hs p (c • u) = ((‖c‖ ^ (2 * p) : ℝ) * c) • oddPower hs p u`. -/
theorem oddPower_smul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ) (c : ℂ)
    (u : PeriodicBoxSobolev L s) :
    oddPower hs p (c • u) = (((‖c‖ ^ (2 * p) : ℝ) : ℂ) * c) • oddPower hs p u := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc oddPower hs (p + 1) (c • u)
        = mul hs ((c * starRingEnd ℂ c) • mul hs u (conj u))
            ((((‖c‖ ^ (2 * p) : ℝ) : ℂ) * c) • oddPower hs p u) := by
          rw [oddPower_succ, conj_smul, smul_mul, mul_smul, smul_smul, ih]
      _ = (((‖c‖ ^ (2 * (p + 1)) : ℝ) : ℂ) * c) • oddPower hs (p + 1) u := by
          rw [smul_mul, mul_smul, smul_smul, oddPower_succ]
          congr 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
            show 2 * (p + 1) = 2 + 2 * p by omega, pow_add]
          push_cast; ring

/-- Continuity of `oddPower hs p : PeriodicBoxSobolev L s → PeriodicBoxSobolev L s`. -/
theorem continuous_oddPower {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ) :
    Continuous (oddPower (L := L) hs p) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let M : ℝ := ‖v‖ + 1
  let K : ℝ := ((2 * p + 1 : ℕ) : ℝ) * algConst L s ^ (2 * p) * M ^ (2 * p) + 1
  have hK : 0 < K := by have := algConst_nonneg L s; positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - v‖ < 1 := hu.trans_le (min_le_left _ _)
  have huK : ‖u - v‖ < ε / K := hu.trans_le (min_le_right _ _)
  have hu_le : ‖u‖ ≤ M := by
    calc ‖u‖ = ‖(u - v) + v‖ := by congr 1; abel
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ M := by linarith
  have hmax : max ‖u‖ ‖v‖ ≤ M := max_le hu_le (by linarith)
  have hC := algConst_nonneg L s
  have hM : 0 ≤ M := by positivity
  calc ‖oddPower hs p u - oddPower hs p v‖
      ≤ ((2 * p + 1 : ℕ) : ℝ) * algConst L s ^ (2 * p) * (max ‖u‖ ‖v‖) ^ (2 * p) * ‖u - v‖ :=
        norm_oddPower_sub_le hs p u v
    _ ≤ ((2 * p + 1 : ℕ) : ℝ) * algConst L s ^ (2 * p) * M ^ (2 * p) * ‖u - v‖ := by gcongr
    _ ≤ K * ‖u - v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp only [K]; linarith
    _ < K * (ε / K) := by gcongr
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Compatibility of `mul` with Sobolev inclusions `Hˢ ↪ Hʳ` (`d / 2 < r ≤ s`). -/
theorem inclusion_mul {L : Fin d → ℝ} {r s : ℝ} (hr : (d : ℝ) / 2 < r) (hsr : r ≤ s)
    (u v : PeriodicBoxSobolev L s) :
    inclusion hsr (mul (hr.trans_le hsr) u v) = mul hr (inclusion hsr u) (inclusion hsr v) := by
  ext k; simp

/-- Compatibility of `oddPower` with Sobolev inclusions `Hˢ ↪ Hʳ` (`d / 2 < r ≤ s`). -/
theorem inclusion_oddPower {L : Fin d → ℝ} {r s : ℝ} (hr : (d : ℝ) / 2 < r) (hsr : r ≤ s)
    (p : ℕ) (u : PeriodicBoxSobolev L s) :
    inclusion hsr (oddPower (hr.trans_le hsr) p u) = oddPower hr p (inclusion hsr u) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hconj : inclusion hsr (conj u) = conj (inclusion hsr u) := by ext k; simp
    rw [oddPower_succ, inclusion_mul hr hsr, inclusion_mul hr hsr, hconj, ih, oddPower_succ]

/-- `L²(boxDomain a b)` identification of `oddPower hs p u`. -/
theorem toL2_inclusion_oddPower_ae_eq (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (p : ℕ) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) (oddPower hs p u)) :
        (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain a b)]
      fun x ↦
        ((‖(toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u)) x‖ ^ (2 * p) : ℝ) : ℂ) *
          (toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u)) x := by
  filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs (oddPower hs p u),
    toL2_inclusion_ae_eq_eval a b hab hs u] with x h1 h2
  rw [h1, h2, eval_oddPower]

private theorem hasSum_inner_eq_of_safeLen {L : Fin d → ℝ} {r : ℝ}
    (u v : PeriodicBoxSobolev L r) (u' v' : PeriodicBoxSobolev (fun j ↦ safeLen (L j) - 0) r)
    (hu : ∀ k, u'.coeff k = u.coeff k) (hv : ∀ k, v'.coeff k = v.coeff k) :
    ⟪u, v⟫_ℂ = ⟪u', v'⟫_ℂ := by
  have hlen : (fun j ↦ safeLen (L j) - 0) = fun j ↦ safeLen (L j) := funext fun j ↦ sub_zero _
  have hfreq (k : Fin d → ℤ) : freq (fun j ↦ safeLen (L j) - 0) k = freq L k := by
    ext j; rw [hlen, freq_def, freq_def, safeLen_of_pos (safeLen_pos (L j))]
  have hfreqSq (k : Fin d → ℤ) : freqSq (fun j ↦ safeLen (L j) - 0) k = freqSq L k := by
    simp only [freqSq_def, hfreq]
  have hvol : boxVol (fun j ↦ safeLen (L j) - 0) = boxVol L := by
    rw [hlen, boxVol_eq_prod fun j ↦ safeLen_pos (L j), boxVol_def]
  refine (hasSum_inner u v).unique ?_
  convert hasSum_inner u' v' using 2 with k
  rw [hvol, hfreqSq, hu k, hv k]

/-- For every `u ∈ Hˢ` (`s > d / 2`) and `p : ℕ`, `⟪u, |u|^{2p} u⟫_{H⁰}` has zero imaginary part.
-/
theorem im_inner_oddPower_eq_zero {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ)
    (u : PeriodicBoxSobolev L s) :
    (⟪inclusion (nonneg_of_div_two_lt hs) u,
        inclusion (nonneg_of_div_two_lt hs) (oddPower hs p u)⟫_ℂ).im = 0 := by
  let a : Fin d → ℝ := 0
  let b : Fin d → ℝ := fun j ↦ safeLen (L j)
  have hab : ∀ j, a j < b j := fun j ↦ safeLen_pos (L j)
  have hL : (fun j ↦ b j - a j) = fun j ↦ safeLen (L j) := funext fun j ↦ sub_zero _
  have hnw (r : ℝ) (k : Fin d → ℤ) : normWeight (fun j ↦ b j - a j) r k = normWeight L r k := by
    rw [hL, normWeight_def, normWeight_def, boxVol_eq_prod (fun j ↦ safeLen_pos (L j)),
      ← boxVol_def, sobolevWeight_def, sobolevWeight_def]
    simp only [freqSq_def, freq_def, safeLen_of_pos (safeLen_pos _)]
  let u' : PeriodicBoxSobolev (fun j ↦ b j - a j) s :=
    { coeff := u.coeff
      memℓp := by convert u.memℓp using 1; ext k; rw [hnw s k] }
  have hu'_coeff (k : Fin d → ℤ) : u'.coeff k = u.coeff k := rfl
  have hodd_coeff (q : ℕ) : ∀ k, (oddPower hs q u').coeff k = (oddPower hs q u).coeff k := by
    induction q with
    | zero => exact hu'_coeff
    | succ q ih =>
      have hmul_coeff (x y : PeriodicBoxSobolev (fun j ↦ b j - a j) s)
          (x₀ y₀ : PeriodicBoxSobolev L s) (hx : ∀ k, x.coeff k = x₀.coeff k)
          (hy : ∀ k, y.coeff k = y₀.coeff k) (k : Fin d → ℤ) :
          (mul hs x y).coeff k = (mul hs x₀ y₀).coeff k := by
        simp only [mul_coeff, hx, hy]
      intro k
      rw [oddPower_succ, oddPower_succ]
      exact hmul_coeff _ _ _ _
        (fun m ↦ hmul_coeff _ _ _ _ hu'_coeff (fun m' ↦ by simp [hu'_coeff]) m) ih k
  have h0s : 0 ≤ s := nonneg_of_div_two_lt hs
  have hinner : ⟪inclusion h0s u, inclusion h0s (oddPower hs p u)⟫_ℂ =
      ⟪inclusion h0s u', inclusion h0s (oddPower hs p u')⟫_ℂ :=
    hasSum_inner_eq_of_safeLen _ _ _ _ (fun k ↦ by simp only [inclusion_coeff]; rfl) fun k ↦ by
      simpa only [inclusion_coeff] using hodd_coeff p k
  rw [hinner, ← inner_toL2 a b hab]
  let f : (Fin d → ℝ) → ℂ := toL2 a b hab (inclusion h0s u')
  have hint : (⟪toL2 a b hab (inclusion h0s u'),
      toL2 a b hab (inclusion h0s (oddPower hs p u'))⟫_ℂ) =
      ∫ x in boxDomain a b, ((‖f x‖ ^ (2 * p + 2) : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toL2_inclusion_oddPower_ae_eq a b hab hs p u'] with x hx
    rw [hx, RCLike.inner_apply]
    dsimp only [f]
    rw [_root_.mul_assoc, Complex.mul_conj']
    push_cast
    rw [pow_add]
  rw [hint, integral_complex_ofReal, Complex.ofReal_im]

/-- Skew-adjointness pairing identity: `Re ⟪u, i * |u|^{2p} u⟫_{H⁰} = 0` for `u ∈ Hˢ`
(`s > d / 2`). -/
theorem re_inner_I_oddPower_eq_zero {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (p : ℕ)
    (u : PeriodicBoxSobolev L s) :
    (⟪inclusion (nonneg_of_div_two_lt hs) u,
        Complex.I • inclusion (nonneg_of_div_two_lt hs) (oddPower hs p u)⟫_ℂ).re = 0 := by
  rw [inner_smul_right, Complex.mul_re]
  simp [im_inner_oddPower_eq_zero hs p u]

end OddPower

/-! ### 4. `L¹`-Weighted Volterra Grönwall Inequality -/

section L1VolterraGronwall

private theorem le_exp_integral_of_continuous_volterra {T C : ℝ} (hT : 0 ≤ T)
    {b g : ℝ → ℝ} (hb_cont : ContinuousOn b (Set.Icc 0 T)) (hb_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ b t)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hineq : ∀ t ∈ Set.Icc 0 T, g t ≤ C + ∫ τ in (0 : ℝ)..t, b τ * g τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    g t ≤ C * Real.exp (∫ τ in (0 : ℝ)..t, b τ) := by
  have hb_uIcc : ContinuousOn b (Set.uIcc 0 T) := by rwa [Set.uIcc_of_le hT]
  have hbg_uIcc : ContinuousOn (fun τ ↦ b τ * g τ) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]; exact hb_cont.mul hg_cont
  let A : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, b τ
  let I : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, b τ * g τ
  let w : ℝ → ℝ := fun r ↦ Real.exp (-A r) * (C + I r)
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval
      (hb_uIcc.integrableOn_compact isCompact_uIcc)
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval
      (hbg_uIcc.integrableOn_compact isCompact_uIcc)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    (ContinuousOn.rexp hA_cont.neg).mul (continuousOn_const.add hI_cont)
  have hw_deriv : ∀ r ∈ interior (Set.Icc 0 T),
      HasDerivAt w (Real.exp (-A r) * b r * (g r - (C + I r))) r := fun r hr ↦ by
    rw [interior_Icc] at hr
    have hsub : Set.uIcc 0 r ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le hr.1.le]; exact Set.Icc_subset_Icc_right hr.2.le
    have hA_der : HasDerivAt A (b r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hb_cont.mono hsub).intervalIntegrable)
        (((hb_cont.mono Ioo_subset_Icc_self)).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hb_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hI_der : HasDerivAt I (b r * g r) r :=
      intervalIntegral.integral_hasDerivAt_right
        (((hb_cont.mul hg_cont).mono hsub).intervalIntegrable)
        ((((hb_cont.mul hg_cont).mono Ioo_subset_Icc_self)).stronglyMeasurableAtFilter
          isOpen_Ioo r hr)
        ((hb_cont.mul hg_cont).continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hexp_der : HasDerivAt (fun x ↦ Real.exp (-A x)) (-b r * Real.exp (-A r)) r := by
      simpa [_root_.mul_comm] using hA_der.neg.exp
    exact (hexp_der.mul ((hasDerivAt_const r C).add hI_der)).congr_deriv
      (by dsimp only [Pi.add_apply]; ring)
  have hw_anti : AntitoneOn w (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hw_cont
      (fun r hr ↦ (hw_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hw_deriv r hr).deriv]; rw [interior_Icc] at hr
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le (hb_nn r ⟨hr.1.le, hr.2.le⟩))
          (sub_nonpos.2 (hineq r ⟨hr.1.le, hr.2.le⟩)))
  have hw_le : w t ≤ C := by simpa [w, A, I] using hw_anti ⟨le_rfl, hT⟩ ht ht.1
  have h1 : C + I t ≤ C * Real.exp (A t) := by
    have hexp : Real.exp (-A t) * Real.exp (A t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc C + I t = w t * Real.exp (A t) := by
            dsimp only [w]; rw [mul_right_comm, hexp, one_mul]
      _ ≤ C * Real.exp (A t) := mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le
  exact (hineq t ht).trans h1

/-- **`L¹`-weighted Volterra Grönwall inequality**: if `T ≥ 0`, `C ≥ 0`, `a` is nonnegative and
interval-integrable on `[0, T]`, and `g` is continuous and nonnegative on `[0, T]` satisfying
`g t ≤ C + ∫ τ in 0..t, a τ * g τ` for all `t ∈ [0, T]`, then
`g t ≤ C * Real.exp (∫ τ in 0..t, a τ)` for all `t ∈ [0, T]`. -/
theorem norm_le_exp_integral_of_volterra_ineq {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {a g : ℝ → ℝ} (ha_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ a t)
    (ha_int : IntervalIntegrable a volume 0 T)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hineq : ∀ t ∈ Set.Icc 0 T, g t ≤ C + ∫ τ in (0 : ℝ)..t, a τ * g τ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    g t ≤ C * Real.exp (∫ τ in (0 : ℝ)..t, a τ) := by
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let G : ℝ := max G₀ 0
  have hG_nn : 0 ≤ G := le_max_right _ _
  have hg_le_G : ∀ τ ∈ Set.Icc 0 T, g τ ≤ G := fun τ hτ ↦
    (le_abs_self (g τ)).trans ((hG₀ τ hτ).trans (le_max_left _ _))
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hμ_weak : μ.WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have ha_μ : Integrable a μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 ha_int
  have happrox : ∀ k : ℕ,
      g t ≤ (C + G * (1 / ((k : ℝ) + 1))) *
        Real.exp ((∫ τ in (0 : ℝ)..t, a τ) + 1 / ((k : ℝ) + 1)) := by
    intro k
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨b₀, hb₀_le, hb₀_int⟩ := ha_μ.exists_boundedContinuous_integral_sub_le hδ
    let b : ℝ → ℝ := fun τ ↦ max (b₀ τ) 0
    have hb_cont : Continuous b := b₀.continuous.max continuous_const
    have hb_nn : ∀ τ, 0 ≤ b τ := fun τ ↦ le_max_right _ _
    have hdiff_le : ∀ τ ∈ Set.Ioc 0 T, |a τ - b τ| ≤ |a τ - b₀ τ| := fun τ hτ ↦ by
      have haτ : 0 ≤ a τ := ha_nn τ ⟨hτ.1.le, hτ.2⟩
      simp only [b]
      rcases le_or_gt (b₀ τ) 0 with hb0 | hb0
      · rw [max_eq_right hb0, sub_zero, abs_of_nonneg haτ, abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hb0.le]
    have hdiff_int : IntervalIntegrable (fun τ ↦ |a τ - b τ|) volume 0 T :=
      (ha_int.sub (hb_cont.intervalIntegrable 0 T)).abs
    have hdiff_bd : ∫ τ in (0 : ℝ)..T, |a τ - b τ| ≤ δ := by
      rw [intervalIntegral.integral_of_le hT]
      have hint1 : Integrable (fun τ ↦ |a τ - b τ|) μ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hdiff_int
      have hint2 : Integrable (fun τ ↦ ‖a τ - b₀ τ‖) μ := (ha_μ.sub hb₀_int).norm
      calc ∫ τ in Set.Ioc 0 T, |a τ - b τ|
          ≤ ∫ τ in Set.Ioc 0 T, ‖a τ - b₀ τ‖ :=
            setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun τ hτ ↦ by
              simpa [Real.norm_eq_abs] using hdiff_le τ hτ
        _ ≤ δ := hb₀_le
    have hdiff_r (r : ℝ) (hr : r ∈ Set.Icc 0 T) : ∫ τ in (0 : ℝ)..r, |a τ - b τ| ≤ δ := by
      have hle := intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun τ ↦ abs_nonneg _) hdiff_int
      exact hle.trans hdiff_bd
    have hsub_int (r : ℝ) (hr : r ∈ Set.Icc 0 T) : Set.uIcc 0 r ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le hr.1]; exact Set.Icc_subset_Icc_right hr.2
    have ha_r (r : ℝ) (hr : r ∈ Set.Icc 0 T) : IntervalIntegrable a volume 0 r :=
      ha_int.mono_set (by
        rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right hr.2)
    have hdiff_r_int (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
        IntervalIntegrable (fun τ ↦ |a τ - b τ|) volume 0 r :=
      hdiff_int.mono_set (by
        rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right hr.2)
    have hb_le_int : ∫ τ in (0 : ℝ)..t, b τ ≤ (∫ τ in (0 : ℝ)..t, a τ) + δ := by
      have hmono := intervalIntegral.integral_mono ht.1 (hb_cont.intervalIntegrable 0 t)
        ((ha_r t ht).add (hdiff_r_int t ht)) fun τ ↦ by
          have : b τ - a τ ≤ |a τ - b τ| := by rw [abs_sub_comm]; exact le_abs_self _
          linarith
      rw [intervalIntegral.integral_add (ha_r t ht) (hdiff_r_int t ht)] at hmono
      linarith [hdiff_r t ht]
    have hineq_b : ∀ r ∈ Set.Icc 0 T, g r ≤ (C + G * δ) + ∫ τ in (0 : ℝ)..r, b τ * g τ := by
      intro r hr
      have hag_r : IntervalIntegrable (fun τ ↦ a τ * g τ) volume 0 r :=
        (ha_r r hr).mul_continuousOn (hg_cont.mono (hsub_int r hr))
      have hbg_r : IntervalIntegrable (fun τ ↦ b τ * g τ) volume 0 r :=
        (hb_cont.intervalIntegrable 0 r).mul_continuousOn (hg_cont.mono (hsub_int r hr))
      have hGdiff_r : IntervalIntegrable (fun τ ↦ G * |a τ - b τ|) volume 0 r :=
        (hdiff_r_int r hr).const_mul G
      have hmono : ∫ τ in (0 : ℝ)..r, a τ * g τ ≤
          ∫ τ in (0 : ℝ)..r, (b τ * g τ + G * |a τ - b τ|) := by
        refine intervalIntegral.integral_mono_on hr.1 hag_r (hbg_r.add hGdiff_r) fun τ hτ ↦ ?_
        have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hr.2⟩
        have h1 : (a τ - b τ) * g τ ≤ |a τ - b τ| * G :=
          mul_le_mul (le_abs_self _) (hg_le_G τ hτT) (hg_nn τ hτT) (abs_nonneg _)
        linarith
      rw [intervalIntegral.integral_add hbg_r hGdiff_r,
        intervalIntegral.integral_const_mul] at hmono
      have hGd : G * ∫ τ in (0 : ℝ)..r, |a τ - b τ| ≤ G * δ :=
        mul_le_mul_of_nonneg_left (hdiff_r r hr) hG_nn
      linarith [hineq r hr]
    have hgron := le_exp_integral_of_continuous_volterra hT hb_cont.continuousOn
      (fun τ _ ↦ hb_nn τ) hg_cont hineq_b ht
    have hexp_le : Real.exp (∫ τ in (0 : ℝ)..t, b τ) ≤
        Real.exp ((∫ τ in (0 : ℝ)..t, a τ) + δ) := Real.exp_le_exp.2 hb_le_int
    have hCbd : 0 ≤ C + G * δ := add_nonneg hC (mul_nonneg hG_nn hδ.le)
    exact hgron.trans (mul_le_mul_of_nonneg_left hexp_le hCbd)
  have htend_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_rhs : Tendsto (fun k : ℕ ↦ (C + G * (1 / ((k : ℝ) + 1))) *
      Real.exp ((∫ τ in (0 : ℝ)..t, a τ) + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (C * Real.exp (∫ τ in (0 : ℝ)..t, a τ))) := by
    have h1 : Tendsto (fun k : ℕ ↦ C + G * (1 / ((k : ℝ) + 1))) atTop (𝓝 C) := by
      simpa using (htend_inv.const_mul G).const_add C
    have h2 : Tendsto (fun k : ℕ ↦ Real.exp ((∫ τ in (0 : ℝ)..t, a τ) + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (Real.exp (∫ τ in (0 : ℝ)..t, a τ))) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
        (htend_inv.const_add (∫ τ in (0 : ℝ)..t, a τ))
    exact h1.mul h2
  exact ge_of_tendsto htend_rhs (Eventually.of_forall happrox)

end L1VolterraGronwall

end PeriodicBox
