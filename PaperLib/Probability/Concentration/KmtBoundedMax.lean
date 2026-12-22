module

public import PaperLib.Probability.Concentration.KmtTreePath
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Stage 1 Bounded Tree Coupling: Prefix-Max Exponential Moment Bound

This module establishes the deterministic `x`-pointwise bridge induction and the full i.i.d.
polynomial-in-`n` prefix-max exponential-moment bound for `boundedTreeKernel ν n`:

* `boundedTreeBridgeKernel_prefix_exp_moment_pointwise`: strong induction on `n ≥ 1` combining
  `rad_pointwise_exp_moment_le` and `perm_bilinear_sq_exp_moment` along `treeBlocks n r`.
* `boundedTreeKernel_max_exp_moment` and `boundedTreeKernel_exp_moments`: disjoint-interval
  factorization and `lintegral_exp_sq_div_card_of_abs_le` yielding uniform endpoint and
  polynomial-in-`n` prefix-max exponential moments across all `n ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- Measurability of a finite nonempty supremum of measurable real-valued functions. -/
lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a : α ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert i t hit ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun a : α ↦ (insert i t).sup' hs (fun j ↦ f j a)) =
          fun a ↦ max (f i a) (t.sup' ht (fun j ↦ f j a)) := by
        ext a; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf i (Finset.mem_insert_self i t)).max
        (ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun a : α ↦ Finset.sup' (insert i (∅ : Finset ι)) hs (fun j ↦ f j a)) = f i := by
        ext a; exact Finset.sup'_singleton (f := fun j ↦ f j a)
      rw [heq]
      exact hf i (Finset.mem_singleton_self i)

/-- Measurability of `a ↦ ∫⁻ b, F (a, b) ∂(κ a)` for a measurable probability-measure kernel `κ`. -/
lemma measurable_lintegral_measure_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {κ : α → Measure β} (hκ : Measurable κ) [∀ a, IsProbabilityMeasure (κ a)]
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun a : α ↦ ∫⁻ b : β, F (a, b) ∂(κ a)) := by
  let K : Kernel α β := ⟨κ, hκ⟩
  have hK : IsFiniteKernel K :=
    ⟨1, ENNReal.one_lt_top, fun a ↦ by change κ a Set.univ ≤ 1; simp [measure_univ]⟩
  exact @Measurable.lintegral_kernel_prod_right' _ _ _ _ K
    (@Kernel.IsFiniteKernel.isSFiniteKernel _ _ _ _ K hK) F hF

/-! ### Section 3: Deterministic Pointwise Bridge Induction -/

section PointwiseInduction

private lemma abs_div_le_one_add_sq_div {a m : ℝ} (hm : 1 ≤ m) :
    |a| / m ≤ 1 + a ^ 2 / m := by
  have hm_pos : 0 < m := by linarith
  have h1 : |a| ≤ 1 + a ^ 2 := by
    have hsq : 0 ≤ (|a| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs a]
  calc |a| / m ≤ (1 + a ^ 2) / m := div_le_div_of_nonneg_right h1 hm_pos.le
    _ = 1 / m + a ^ 2 / m := add_div _ _ _
    _ ≤ 1 + a ^ 2 / m := by
        gcongr
        exact div_le_one_of_le₀ hm hm_pos.le

/-- Gaussian exponential moment bound `∫ exp(lam * |ζ|) dN(0, v) ≤ 2 * exp(v * lam^2 / 2)`. -/
private lemma lintegral_exp_mul_abs_gaussianReal {v : ℝ≥0} {lam : ℝ} :
    ∫⁻ ζ : ℝ, ENNReal.ofReal (Real.exp (lam * |ζ|)) ∂(gaussianReal 0 v) ≤
      ENNReal.ofReal (2 * Real.exp ((v : ℝ) * lam ^ 2 / 2)) := by
  have hpt (ζ : ℝ) : ENNReal.ofReal (Real.exp (lam * |ζ|)) ≤
      ENNReal.ofReal (Real.exp (lam * ζ)) + ENNReal.ofReal (Real.exp ((-lam) * ζ)) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total 0 ζ with hζ | hζ
    · rw [abs_of_nonneg hζ]; linarith [Real.exp_pos ((-lam) * ζ)]
    · rw [abs_of_nonpos hζ, mul_neg, ← neg_mul]; linarith [Real.exp_pos (lam * ζ)]
  have hmgf (t : ℝ) : ∫⁻ ζ : ℝ, ENNReal.ofReal (Real.exp (t * ζ)) ∂(gaussianReal 0 v) =
      ENNReal.ofReal (Real.exp ((v : ℝ) * t ^ 2 / 2)) := by
    have hint : Integrable (fun ζ : ℝ ↦ Real.exp (t * ζ)) (gaussianReal 0 v) := by
      simpa [mul_comm] using integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) t
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v)) t
    simp only [mgf, id_eq, zero_mul, zero_add] at h
    simpa [mul_comm, mul_div_assoc] using h
  calc ∫⁻ ζ, ENNReal.ofReal (Real.exp (lam * |ζ|)) ∂(gaussianReal 0 v)
      ≤ ∫⁻ ζ, (ENNReal.ofReal (Real.exp (lam * ζ)) + ENNReal.ofReal (Real.exp ((-lam) * ζ)))
          ∂(gaussianReal 0 v) := lintegral_mono hpt
    _ = (∫⁻ ζ, ENNReal.ofReal (Real.exp (lam * ζ)) ∂(gaussianReal 0 v)) +
        (∫⁻ ζ, ENNReal.ofReal (Real.exp ((-lam) * ζ)) ∂(gaussianReal 0 v)) :=
        lintegral_add_left (by fun_prop) _
    _ = ENNReal.ofReal (Real.exp ((v : ℝ) * lam ^ 2 / 2)) +
        ENNReal.ofReal (Real.exp ((v : ℝ) * (-lam) ^ 2 / 2)) := by rw [hmgf, hmgf]
    _ = ENNReal.ofReal (2 * Real.exp ((v : ℝ) * lam ^ 2 / 2)) := by
        rw [neg_sq, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

private lemma measurable_combineEven' (k : ℕ) : Measurable (combineEven k) := by
  have h : combineEven k = fun q ↦ combineEvenCLM k q := funext fun _ ↦ rfl
  rw [h]; exact (combineEvenCLM k).continuous.measurable

private lemma measurable_combineOdd' (k : ℕ) : Measurable (combineOdd k) := by
  have h : combineOdd k = fun q ↦ combineOddCLM k q := funext fun _ ↦ rfl
  rw [h]; exact (combineOddCLM k).continuous.measurable

private lemma measurable_addRootVec' (n : ℕ) : Measurable (addRootVec n) := by
  have h : addRootVec n = fun p ↦ addRootVecCLM n p := funext fun _ ↦ rfl
  rw [h]; exact (addRootVecCLM n).continuous.measurable

private lemma measurable_exp_bridgePrefixDev (n r : ℕ) (x : Fin n → ℝ) (lam : ℝ) :
    Measurable (fun z : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r x z|))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_abs.measurable.comp
      (measurable_bridgePrefixDev_snd n r x))))

/-- Algebraic decomposition of the paired squared difference `∑ (xL j - xR (τ j))^2 - 2k`. -/
private lemma paired_sq_sub_eq {k : ℕ} (hk : 1 ≤ k) (xL xR : Fin k → ℝ) (τ : Equiv.Perm (Fin k)) :
    (∑ j : Fin k, (xL j - xR (τ j)) ^ 2) - 2 * (k : ℝ) =
      (∑ j : Fin k, (xL j ^ 2 - 1)) + (∑ j : Fin k, (xR j ^ 2 - 1)) -
        2 * ((∑ j : Fin k, xL j) * (∑ j : Fin k, xR j) / (k : ℝ)) -
        2 * ∑ j : Fin k,
          (xL j - (∑ i : Fin k, xL i) / (k : ℝ)) *
          (xR (τ j) - (∑ i : Fin k, xR i) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set SL : ℝ := ∑ i : Fin k, xL i
  set SR : ℝ := ∑ i : Fin k, xR i
  have hR2 : ∑ j : Fin k, xR (τ j) ^ 2 = ∑ j : Fin k, xR j ^ 2 :=
    Equiv.sum_comp τ (fun j ↦ xR j ^ 2)
  have hR1 : ∑ j : Fin k, xR (τ j) = SR := Equiv.sum_comp τ xR
  have hcross : ∑ j : Fin k, (xL j - SL / (k : ℝ)) * (xR (τ j) - SR / (k : ℝ)) =
      (∑ j : Fin k, xL j * xR (τ j)) - SL * SR / (k : ℝ) := by
    have hpt (j : Fin k) :
        (xL j - SL / (k : ℝ)) * (xR (τ j) - SR / (k : ℝ)) =
          xL j * xR (τ j) - (SR / (k : ℝ)) * xL j - (SL / (k : ℝ)) * xR (τ j) +
            (SL / (k : ℝ)) * (SR / (k : ℝ)) := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR1]
    simp only [SL, SR]
    field_simp [hk_ne]
    ring
  have hsq : ∑ j : Fin k, (xL j - xR (τ j)) ^ 2 =
      (∑ j : Fin k, xL j ^ 2) + (∑ j : Fin k, xR j ^ 2) - 2 * ∑ j : Fin k, xL j * xR (τ j) := by
    have hpt (j : Fin k) : (xL j - xR (τ j)) ^ 2 =
        xL j ^ 2 + xR (τ j) ^ 2 - 2 * (xL j * xR (τ j)) := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hR2]
  have hQL : ∑ j : Fin k, (xL j ^ 2 - 1) = (∑ j : Fin k, xL j ^ 2) - (k : ℝ) := by
    simp [Finset.sum_sub_distrib]
  have hQR : ∑ j : Fin k, (xR j ^ 2 - 1) = (∑ j : Fin k, xR j ^ 2) - (k : ℝ) := by
    simp [Finset.sum_sub_distrib]
  rw [hsq, hQL, hQR, hcross]
  ring

/-- Single even-node exponential-moment bound for `evenDiffLaw k xL xR` on `B`-bounded vectors. -/
private lemma evenDiffLaw_exp_moment_le {B C₂ : ℝ} (hB : 1 ≤ B) (hC₂ : 1 ≤ C₂)
    (hrad : ∀ {k : ℕ}, 1 ≤ k → ∀ {d : Fin k → ℝ}, (∀ j : Fin k, |d j| ≤ 2 * B) →
      ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ 1 / 4 →
        ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (lam *
              |(∑ j : Fin k, d j) -
                randGaussianQuantile (radSumLaw k d) (2 * k : ℕ) (∑ j : Fin k, d j) u|))
            ∂volume ≤
          ENNReal.ofReal (C₂ * Real.exp (C₂ * lam *
            ((∑ j : Fin k, d j) ^ 2 + ((∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)) ^ 2) / (k : ℝ))))
    {k : ℕ} (hk : 1 ≤ k) {xL xR : Fin k → ℝ}
    (hxL : ∀ j, |xL j| ≤ B) (hxR : ∀ j, |xR j| ≤ B)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4)
    (hlam2 : 4096 * B ^ 4 * C₂ * lam ≤ 1) :
    ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (lam *
        |((∑ j : Fin k, xL j) - (∑ j : Fin k, xR j)) - v|)) ∂(evenDiffLaw k xL xR) ≤
      ENNReal.ofReal (2 * C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam *
        ((∑ j : Fin k, xL j) ^ 2 / (k : ℝ) + (∑ j : Fin k, xR j) ^ 2 / (k : ℝ) +
         (∑ j : Fin k, (xL j ^ 2 - 1)) ^ 2 / (k : ℝ) +
         (∑ j : Fin k, (xR j ^ 2 - 1)) ^ 2 / (k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set SL : ℝ := ∑ j : Fin k, xL j
  set SR : ℝ := ∑ j : Fin k, xR j
  set QL : ℝ := ∑ j : Fin k, (xL j ^ 2 - 1)
  set QR : ℝ := ∑ j : Fin k, (xR j ^ 2 - 1)
  let a : Fin k → ℝ := fun j ↦ xL j - SL / (k : ℝ)
  let b : Fin k → ℝ := fun j ↦ xR j - SR / (k : ℝ)
  set P : ℝ := SL ^ 2 / (k : ℝ) + SR ^ 2 / (k : ℝ) + QL ^ 2 / (k : ℝ) + QR ^ 2 / (k : ℝ)
  have hSR_le : |SR| ≤ (k : ℝ) * B := by
    calc |∑ j : Fin k, xR j| ≤ ∑ j : Fin k, |xR j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, B := Finset.sum_le_sum fun j _ ↦ hxR j
      _ = (k : ℝ) * B := by simp
  have hSR_sq : (SL * SR / (k : ℝ)) ^ 2 ≤ B ^ 2 * SL ^ 2 := by
    have h1 : (SR / (k : ℝ)) ^ 2 ≤ B ^ 2 := by
      have habs : |SR / (k : ℝ)| ≤ B := by
        rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]; linarith
      rw [← sq_abs (SR / (k : ℝ))]
      nlinarith [abs_nonneg (SR / (k : ℝ))]
    have h2 : (SL * SR / (k : ℝ)) ^ 2 = SL ^ 2 * (SR / (k : ℝ)) ^ 2 := by ring
    rw [h2]; nlinarith [sq_nonneg SL]
  have hquad4 : ∀ p q r s : ℝ, (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
    intro p q r s
    nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s),
      sq_nonneg (q - r), sq_nonneg (q - s), sq_nonneg (r - s)]
  have hper_tau (τ : Equiv.Perm (Fin k)) :
      ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam *
            |(SL - SR) - randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
              (∑ j : Fin k, (xL j - xR (τ j))) u|)) ∂volume ≤
        ENNReal.ofReal (C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam * P) *
          Real.exp ((16 * C₂ * lam) * (∑ j : Fin k, a j * b (τ j)) ^ 2 / (k : ℝ))) := by
    let d : Fin k → ℝ := fun j ↦ xL j - xR (τ j)
    have hd_sum : ∑ j : Fin k, d j = SL - SR := by
      simp only [d, Finset.sum_sub_distrib, SL, SR, Equiv.sum_comp τ xR]
    have hd_bdd (j : Fin k) : |d j| ≤ 2 * B := by
      calc |xL j - xR (τ j)| ≤ |xL j| + |xR (τ j)| := abs_sub _ _
        _ ≤ B + B := add_le_add (hxL j) (hxR (τ j))
        _ = 2 * B := by ring
    have hstep :
        ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam *
            |(SL - SR) - randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
              (∑ j : Fin k, (xL j - xR (τ j))) u|)) ∂volume ≤
        ENNReal.ofReal (C₂ * Real.exp (C₂ * lam *
          ((SL - SR) ^ 2 + ((∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)) ^ 2) / (k : ℝ))) := by
      simpa only [d, hd_sum] using hrad hk hd_bdd hlam0 hlam1
    refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    conv_rhs => rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    set T : ℝ := ∑ j : Fin k, a j * b (τ j)
    have hdecomp : (∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ) =
        QL + QR + (-(2 * (SL * SR / (k : ℝ)))) + (-(2 * T)) := by
      have := paired_sq_sub_eq hk xL xR τ
      simpa only [d, SL, SR, QL, QR, a, b, T, sub_eq_add_neg, add_assoc] using this
    have hsq1 : (SL - SR) ^ 2 ≤ 2 * SL ^ 2 + 2 * SR ^ 2 := by nlinarith [sq_nonneg (SL + SR)]
    have hsq2 : ((∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)) ^ 2 ≤
        4 * (QL ^ 2 + QR ^ 2 + 4 * B ^ 2 * SL ^ 2 + 4 * T ^ 2) := by
      rw [hdecomp]
      have h4 := hquad4 QL QR (-(2 * (SL * SR / (k : ℝ)))) (-(2 * T))
      have hneg1 : (-(2 * (SL * SR / (k : ℝ)))) ^ 2 = 4 * (SL * SR / (k : ℝ)) ^ 2 := by ring
      have hneg2 : (-(2 * T)) ^ 2 = 4 * T ^ 2 := by ring
      rw [hneg1, hneg2] at h4
      nlinarith
    have hnum : (SL - SR) ^ 2 + ((∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)) ^ 2 ≤
        (2 + 16 * B ^ 2) * (SL ^ 2 + SR ^ 2 + QL ^ 2 + QR ^ 2) + 16 * T ^ 2 := by
      have hB2 : 4 ≤ 2 + 16 * B ^ 2 := by nlinarith
      nlinarith [sq_nonneg SL, sq_nonneg SR, sq_nonneg QL, sq_nonneg QR]
    have hdiv : ((SL - SR) ^ 2 + ((∑ j : Fin k, d j ^ 2) - 2 * (k : ℝ)) ^ 2) / (k : ℝ) ≤
        (2 + 16 * B ^ 2) * P + 16 * T ^ 2 / (k : ℝ) := by
      have hP : (2 + 16 * B ^ 2) * (SL ^ 2 + SR ^ 2 + QL ^ 2 + QR ^ 2) / (k : ℝ) =
          (2 + 16 * B ^ 2) * P := by simp only [P]; ring
      calc ((SL - SR) ^ 2 + ((∑ j, d j ^ 2) - 2 * (k : ℝ)) ^ 2) / (k : ℝ)
          ≤ ((2 + 16 * B ^ 2) * (SL ^ 2 + SR ^ 2 + QL ^ 2 + QR ^ 2) + 16 * T ^ 2) / (k : ℝ) :=
            div_le_div_of_nonneg_right hnum hk_pos.le
        _ = (2 + 16 * B ^ 2) * P + 16 * T ^ 2 / (k : ℝ) := by rw [add_div, hP]
    have hC2lam : 0 ≤ C₂ * lam := by positivity
    calc C₂ * lam * ((SL - SR) ^ 2 + ((∑ j, d j ^ 2) - 2 * (k : ℝ)) ^ 2) / (k : ℝ)
        = C₂ * lam * (((SL - SR) ^ 2 + ((∑ j, d j ^ 2) - 2 * (k : ℝ)) ^ 2) / (k : ℝ)) := by ring
      _ ≤ C₂ * lam * ((2 + 16 * B ^ 2) * P + 16 * T ^ 2 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv hC2lam
      _ = ((2 + 16 * B ^ 2) * C₂) * lam * P + (16 * C₂ * lam) * T ^ 2 / (k : ℝ) := by ring
  have hperm : ((Nat.factorial k : ℝ)⁻¹) * ∑ τ : Equiv.Perm (Fin k),
      Real.exp ((16 * C₂ * lam) * (∑ j : Fin k, a j * b (τ j)) ^ 2 / (k : ℝ)) ≤ 2 := by
    have hsa : ∑ j : Fin k, a j = 0 := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, SL]
      field_simp [hk_pos.ne']
      ring
    have hsb : ∑ j : Fin k, b j = 0 := by
      simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, SR]
      field_simp [hk_pos.ne']
      ring
    have hoa (i j : Fin k) : |a i - a j| ≤ 2 * B := by
      have hsub : a i - a j = xL i - xL j := by simp [a]
      rw [hsub]
      calc |xL i - xL j| ≤ |xL i| + |xL j| := abs_sub _ _
        _ ≤ B + B := add_le_add (hxL i) (hxL j)
        _ = 2 * B := by ring
    have hob (i j : Fin k) : |b i - b j| ≤ 2 * B := by
      have hsub : b i - b j = xR i - xR j := by simp [b]
      rw [hsub]
      calc |xR i - xR j| ≤ |xR i| + |xR j| := abs_sub _ _
        _ ≤ B + B := add_le_add (hxR i) (hxR j)
        _ = 2 * B := by ring
    exact perm_bilinear_sq_exp_moment hk a b (by linarith) (by linarith) hsa hsb hoa hob
      (by positivity) (by nlinarith)
  rw [lintegral_evenDiffLaw k xL xR (by fun_prop)]
  calc ((Nat.factorial k : ℝ≥0∞)⁻¹) * ∑ τ : Equiv.Perm (Fin k),
        ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam *
            |(SL - SR) - randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
              (∑ j : Fin k, (xL j - xR (τ j))) u|)) ∂volume
      ≤ ((Nat.factorial k : ℝ≥0∞)⁻¹) * ∑ τ : Equiv.Perm (Fin k),
          ENNReal.ofReal (C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam * P) *
            Real.exp ((16 * C₂ * lam) * (∑ j : Fin k, a j * b (τ j)) ^ 2 / (k : ℝ))) := by
        gcongr with τ
        exact hper_tau τ
    _ = ENNReal.ofReal (((Nat.factorial k : ℝ)⁻¹) * ∑ τ : Equiv.Perm (Fin k),
          C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam * P) *
            Real.exp ((16 * C₂ * lam) * (∑ j : Fin k, a j * b (τ j)) ^ 2 / (k : ℝ))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ by positivity),
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam * P)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have hfac : ((Nat.factorial k : ℝ)⁻¹) *
            (C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam * P) *
              ∑ τ : Equiv.Perm (Fin k),
                Real.exp ((16 * C₂ * lam) * (∑ j : Fin k, a j * b (τ j)) ^ 2 / (k : ℝ))) =
            C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam * P) *
              (((Nat.factorial k : ℝ)⁻¹) * ∑ τ : Equiv.Perm (Fin k),
                Real.exp ((16 * C₂ * lam) * (∑ j : Fin k, a j * b (τ j)) ^ 2 / (k : ℝ))) := by
          ring
        rw [hfac]
        have hpos : 0 ≤ C₂ * Real.exp (((2 + 16 * B ^ 2) * C₂) * lam * P) := by positivity
        nlinarith

/-- **Deterministic `x`-pointwise bridge prefix exponential-moment bound** across all `n ≥ 1`
and `r ≤ n`, with zero compounding across tree levels. -/
theorem boundedTreeBridgeKernel_prefix_exp_moment_pointwise {B : ℝ} (hB : 1 ≤ B) :
    ∃ (C_step C_q lam_max : ℝ), 1 ≤ C_step ∧ 1 ≤ C_q ∧ 0 < lam_max ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {r : ℕ}, r ≤ n →
        ∀ {x : Fin n → ℝ}, (∀ i : Fin n, |x i| ≤ B) →
          ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ lam_max →
            ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev n r x z|))
                ∂(boundedTreeBridgeKernel n x) ≤
              ENNReal.ofReal (C_step ^ (treeBlocks n r).length *
                Real.exp (C_q * lam * treeQuadPot n x (treeBlocks n r))) := by
  obtain ⟨C₂, hC₂, hrad⟩ :=
    PaperLib.ProbabilityTheory.rad_pointwise_exp_moment_le (M := 2 * B) (by linarith)
  set C_q : ℝ := (2 + 16 * B ^ 2) * C₂
  set C_step : ℝ := max (2 * C₂) (2 * Real.exp (2 + B))
  set lam_max : ℝ := min (1 / 4) (1 / (4096 * B ^ 4 * C₂))
  have hC_q : 1 ≤ C_q := by simp only [C_q]; nlinarith
  have hC_step : 1 ≤ C_step := le_trans (by linarith) (le_max_left _ _)
  have hlam_max : 0 < lam_max := lt_min (by positivity) (by positivity)
  refine ⟨C_step, C_q, lam_max, hC_step, hC_q, hlam_max, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn r hr x hx lam hlam0 hlam_le
    have hlam1 : lam ≤ 1 / 4 := le_trans hlam_le (min_le_left _ _)
    have hlam2 : 4096 * B ^ 4 * C₂ * lam ≤ 1 := by
      have h := le_trans hlam_le (min_le_right _ _)
      have hpos : 0 < 4096 * B ^ 4 * C₂ := by positivity
      rwa [le_div_iff₀' hpos] at h
    by_cases hn1 : n = 1
    · subst hn1
      rw [boundedTreeBridgeKernel_one,
        lintegral_dirac' _ (measurable_exp_bridgePrefixDev 1 r x lam),
        bridgePrefixDev_zero_left (le_refl 1) hr x, abs_zero, mul_zero, Real.exp_zero,
        treeBlocks_one, List.length_singleton, pow_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpot := treeQuadPot_nonneg 1 x [(0, 1)]
      have hexp : 1 ≤ Real.exp (C_q * lam * treeQuadPot 1 x [(0, 1)]) :=
        Real.one_le_exp (by positivity)
      nlinarith
    · by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        have hxL : ∀ j, |leftVec k x j| ≤ B := fun j ↦ hx _
        have hxR : ∀ j, |rightVec k x j| ≤ B := fun j ↦ hx _
        set SL : ℝ := ∑ j : Fin k, leftVec k x j
        set SR : ℝ := ∑ j : Fin k, rightVec k x j
        set QL : ℝ := ∑ j : Fin k, (leftVec k x j ^ 2 - 1)
        set QR : ℝ := ∑ j : Fin k, (rightVec k x j ^ 2 - 1)
        set P : ℝ := SL ^ 2 / (k : ℝ) + SR ^ 2 / (k : ℝ) + QL ^ 2 / (k : ℝ) + QR ^ 2 / (k : ℝ)
        have heven_V :
            ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (lam * |(SL - SR) - v|))
              ∂(evenDiffLaw k (leftVec k x) (rightVec k x)) ≤
            ENNReal.ofReal (C_step * Real.exp (C_q * lam * P)) := by
          refine (evenDiffLaw_exp_moment_le hB hC₂ hrad hk hxL hxR hlam0 hlam1 hlam2).trans ?_
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        rw [boundedTreeBridgeKernel_even hk,
          lintegral_map (measurable_exp_bridgePrefixDev (2 * k) r x lam)
            (measurable_combineEven' k)]
        by_cases hrl : r ≤ k
        · -- Left half `r ≤ k`
          have hpt (q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) :
              ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k) r x (combineEven k q)|)) ≤
                ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r (leftVec k x) q.1.1|)) *
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - q.2|)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (bridgePrefixDev_even_le_left hk hrl x q.1.1 q.1.2 q.2)
                hlam0))
          have hfac :
              ∫⁻ q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ,
                ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r (leftVec k x) q.1.1|)) *
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - q.2|))
                ∂(((boundedTreeBridgeKernel k (leftVec k x)).prod
                    (boundedTreeBridgeKernel k (rightVec k x))).prod
                  (evenDiffLaw k (leftVec k x) (rightVec k x))) =
              (∫⁻ zL : Fin k → ℝ,
                  ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r (leftVec k x) zL|))
                  ∂(boundedTreeBridgeKernel k (leftVec k x))) *
              (∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (lam * |(SL - SR) - v|))
                  ∂(evenDiffLaw k (leftVec k x) (rightVec k x))) := by
            have hmL := measurable_exp_bridgePrefixDev k r (leftVec k x) lam
            have hmV : Measurable (fun v : ℝ ↦
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - v|))) := by fun_prop
            have hmq : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
                ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r (leftVec k x) q.1.1|)) *
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - q.2|))) :=
              (hmL.comp (measurable_fst.comp measurable_fst)).mul (hmV.comp measurable_snd)
            have hmp : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
                ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev k r (leftVec k x) p.1|))) :=
              hmL.comp measurable_fst
            rw [lintegral_prod _ hmq.aemeasurable]
            simp_rw [lintegral_const_mul _ hmV]
            rw [lintegral_mul_const _ hmp]
            congr 1
            rw [lintegral_prod _ hmp.aemeasurable]
            simp [lintegral_const, measure_univ]
          have hih := ih k (by omega) hk hrl hxL hlam0 hlam_le
          have hpot_eq : treeQuadPot (2 * k) x (treeBlocks (2 * k) r) =
              P + treeQuadPot k (leftVec k x) (treeBlocks k r) :=
            treeQuadPot_even_le_eq hk hrl x
          calc _ ≤ _ := lintegral_mono hpt
            _ = _ := hfac
            _ ≤ ENNReal.ofReal (C_step ^ (treeBlocks k r).length *
                  Real.exp (C_q * lam * treeQuadPot k (leftVec k x) (treeBlocks k r))) *
                ENNReal.ofReal (C_step * Real.exp (C_q * lam * P)) :=
                mul_le_mul' hih heven_V
            _ = ENNReal.ofReal (C_step ^ (treeBlocks (2 * k) r).length *
                  Real.exp (C_q * lam * treeQuadPot (2 * k) x (treeBlocks (2 * k) r))) := by
                rw [← ENNReal.ofReal_mul (by positivity), hpot_eq, treeBlocks_even_le hk hrl,
                  List.length_cons, pow_succ C_step]
                congr 1; conv_rhs => rw [mul_add, Real.exp_add]
                ring
        · -- Right half `k < r ≤ 2 * k`
          have hr_gt : k < r := by omega
          have hae : ∀ᵐ q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ
              ∂(((boundedTreeBridgeKernel k (leftVec k x)).prod
                  (boundedTreeBridgeKernel k (rightVec k x))).prod
                (evenDiffLaw k (leftVec k x) (rightVec k x))),
              ∑ j : Fin k, q.1.1 j = 0 := by
            have hzL := boundedTreeBridgeKernel_sum_zero_ae k (leftVec k x)
            have hm1 : MeasurableSet {p : (Fin k → ℝ) × (Fin k → ℝ) | ∑ j, p.1 j = 0} :=
              measurableSet_eq_fun
                (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
                measurable_const
            have hLR : ∀ᵐ p : (Fin k → ℝ) × (Fin k → ℝ)
                ∂((boundedTreeBridgeKernel k (leftVec k x)).prod
                  (boundedTreeBridgeKernel k (rightVec k x))), ∑ j, p.1 j = 0 :=
              (Measure.ae_prod_iff_ae_ae hm1).mpr
                (by filter_upwards [hzL] with zL hz; exact ae_of_all _ fun _ ↦ hz)
            have hm2 : MeasurableSet {q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ | ∑ j, q.1.1 j = 0} :=
              measurable_fst hm1
            exact (Measure.ae_prod_iff_ae_ae hm2).mpr
              (by filter_upwards [hLR] with p hp; exact ae_of_all _ fun _ ↦ hp)
          have hpt : ∀ᵐ q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ
              ∂(((boundedTreeBridgeKernel k (leftVec k x)).prod
                  (boundedTreeBridgeKernel k (rightVec k x))).prod
                (evenDiffLaw k (leftVec k x) (rightVec k x))),
              ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k) r x (combineEven k q)|)) ≤
                ENNReal.ofReal (Real.exp (lam *
                  |bridgePrefixDev k (r - k) (rightVec k x) q.1.2|)) *
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - q.2|)) := by
            filter_upwards [hae] with q hq
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left
                (bridgePrefixDev_even_le_right hk (by omega) hr x q.1.1 q.1.2 hq q.2) hlam0))
          have hfac :
              ∫⁻ q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ,
                ENNReal.ofReal (Real.exp (lam *
                  |bridgePrefixDev k (r - k) (rightVec k x) q.1.2|)) *
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - q.2|))
                ∂(((boundedTreeBridgeKernel k (leftVec k x)).prod
                    (boundedTreeBridgeKernel k (rightVec k x))).prod
                  (evenDiffLaw k (leftVec k x) (rightVec k x))) =
              (∫⁻ zR : Fin k → ℝ,
                  ENNReal.ofReal (Real.exp (lam *
                    |bridgePrefixDev k (r - k) (rightVec k x) zR|))
                  ∂(boundedTreeBridgeKernel k (rightVec k x))) *
              (∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (lam * |(SL - SR) - v|))
                  ∂(evenDiffLaw k (leftVec k x) (rightVec k x))) := by
            have hmR := measurable_exp_bridgePrefixDev k (r - k) (rightVec k x) lam
            have hmV : Measurable (fun v : ℝ ↦
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - v|))) := by fun_prop
            have hmq : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
                ENNReal.ofReal (Real.exp (lam *
                  |bridgePrefixDev k (r - k) (rightVec k x) q.1.2|)) *
                ENNReal.ofReal (Real.exp (lam * |(SL - SR) - q.2|))) :=
              (hmR.comp (measurable_snd.comp measurable_fst)).mul (hmV.comp measurable_snd)
            have hmp : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
                ENNReal.ofReal (Real.exp (lam *
                  |bridgePrefixDev k (r - k) (rightVec k x) p.2|))) :=
              hmR.comp measurable_snd
            rw [lintegral_prod _ hmq.aemeasurable]
            simp_rw [lintegral_const_mul _ hmV]
            rw [lintegral_mul_const _ hmp]
            congr 1
            rw [lintegral_prod _ hmp.aemeasurable]
            simp [lintegral_const, measure_univ]
          have hih := ih k (by omega) hk (by omega : r - k ≤ k) hxR hlam0 hlam_le
          have hpot_eq : treeQuadPot (2 * k) x (treeBlocks (2 * k) r) =
              P + treeQuadPot k (rightVec k x) (treeBlocks k (r - k)) :=
            treeQuadPot_even_gt_eq hk hr_gt x
          calc _ ≤ _ := lintegral_mono_ae hpt
            _ = _ := hfac
            _ ≤ ENNReal.ofReal (C_step ^ (treeBlocks k (r - k)).length *
                  Real.exp (C_q * lam * treeQuadPot k (rightVec k x) (treeBlocks k (r - k)))) *
                ENNReal.ofReal (C_step * Real.exp (C_q * lam * P)) :=
                mul_le_mul' hih heven_V
            _ = ENNReal.ofReal (C_step ^ (treeBlocks (2 * k) r).length *
                  Real.exp (C_q * lam * treeQuadPot (2 * k) x (treeBlocks (2 * k) r))) := by
                rw [← ENNReal.ofReal_mul (by positivity), hpot_eq, treeBlocks_even_gt hk hr_gt,
                  List.length_cons, List.length_map, pow_succ C_step]
                congr 1; conv_rhs => rw [mul_add, Real.exp_add]
                ring
      · -- Odd case `n = 2 * k + 1`, `k ≥ 1`
        obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        by_cases hfull : r = 2 * k + 1
        · subst hfull
          have hae := boundedTreeBridgeKernel_sum_zero_ae (2 * k + 1) x
          have hcongr : ∀ᵐ z ∂(boundedTreeBridgeKernel (2 * k + 1) x),
              ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k + 1) (2 * k + 1) x z|)) =
                1 := by
            filter_upwards [hae] with z hz
            rw [bridgePrefixDev_full (by omega) x z hz, abs_zero, mul_zero, Real.exp_zero,
              ENNReal.ofReal_one]
          rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
          have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          rw [h1]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : 1 ≤ C_step ^ (treeBlocks (2 * k + 1) (2 * k + 1)).length :=
            one_le_pow₀ hC_step
          have hexp : 1 ≤ Real.exp (C_q * lam *
              treeQuadPot (2 * k + 1) x (treeBlocks (2 * k + 1) (2 * k + 1))) :=
            Real.one_le_exp (mul_nonneg (by positivity) (treeQuadPot_nonneg _ _ _))
          nlinarith
        · have hr2k : r ≤ 2 * k := by omega
          have hxI : ∀ j : Fin (2 * k), |initVec k x j| ≤ B := fun j ↦ hx _
          set SI : ℝ := ∑ i : Fin (2 * k), initVec k x i
          rw [boundedTreeBridgeKernel_odd hk,
            lintegral_map (measurable_exp_bridgePrefixDev (2 * k + 1) r x lam)
              (measurable_combineOdd' k)]
          have hSI_le : |SI| / (2 * k + 1 : ℝ) ≤ 1 + SI ^ 2 / (2 * k : ℝ) := by
            have h1 : |SI| / (2 * k + 1 : ℝ) ≤ |SI| / (2 * k : ℝ) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
            have h2 := abs_div_le_one_add_sq_div (a := SI) (m := (2 * k : ℝ))
              (by exact_mod_cast (show 1 ≤ 2 * k by omega))
            linarith
          have hxlast : |x (Fin.last (2 * k))| ≤ B := hx _
          have hpt (q : (Fin (2 * k) → ℝ) × ℝ) :
              ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k + 1) r x (combineOdd k q)|)) ≤
                ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k) r (initVec k x) q.1|)) *
                ENNReal.ofReal (Real.exp (lam * (1 + B + SI ^ 2 / (2 * k : ℝ))) *
                  Real.exp (lam * |q.2|)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
              ← mul_add, ← mul_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left ?_ hlam0))
            have hstep := bridgePrefixDev_odd_le hk hr2k x q.1 q.2
            linarith
          have hfac :
              ∫⁻ q : (Fin (2 * k) → ℝ) × ℝ,
                ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k) r (initVec k x) q.1|)) *
                ENNReal.ofReal (Real.exp (lam * (1 + B + SI ^ 2 / (2 * k : ℝ))) *
                  Real.exp (lam * |q.2|))
                ∂((boundedTreeBridgeKernel (2 * k) (initVec k x)).prod
                  (gaussianReal 0 (oddBridgeVar k))) =
              (∫⁻ zI : Fin (2 * k) → ℝ,
                  ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k) r (initVec k x) zI|))
                  ∂(boundedTreeBridgeKernel (2 * k) (initVec k x))) *
              (ENNReal.ofReal (Real.exp (lam * (1 + B + SI ^ 2 / (2 * k : ℝ)))) *
                ∫⁻ ζ : ℝ, ENNReal.ofReal (Real.exp (lam * |ζ|))
                  ∂(gaussianReal 0 (oddBridgeVar k))) := by
            have hmI := measurable_exp_bridgePrefixDev (2 * k) r (initVec k x) lam
            have hmG : Measurable (fun ζ : ℝ ↦
                ENNReal.ofReal (Real.exp (lam * (1 + B + SI ^ 2 / (2 * k : ℝ))) *
                  Real.exp (lam * |ζ|))) := by fun_prop
            have hmq : Measurable (fun q : (Fin (2 * k) → ℝ) × ℝ ↦
                ENNReal.ofReal (Real.exp (lam * |bridgePrefixDev (2 * k) r (initVec k x) q.1|)) *
                ENNReal.ofReal (Real.exp (lam * (1 + B + SI ^ 2 / (2 * k : ℝ))) *
                  Real.exp (lam * |q.2|))) :=
              (hmI.comp measurable_fst).mul (hmG.comp measurable_snd)
            rw [lintegral_prod _ hmq.aemeasurable]
            simp_rw [lintegral_const_mul _ hmG]
            rw [lintegral_mul_const _ hmI]
            congr 1
            simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact lintegral_const_mul _ (by fun_prop)
          have hgauss :
              ENNReal.ofReal (Real.exp (lam * (1 + B + SI ^ 2 / (2 * k : ℝ)))) *
                ∫⁻ ζ : ℝ, ENNReal.ofReal (Real.exp (lam * |ζ|))
                  ∂(gaussianReal 0 (oddBridgeVar k)) ≤
              ENNReal.ofReal (C_step * Real.exp (C_q * lam * (SI ^ 2 / (2 * k : ℝ)))) := by
            have hv_le : (oddBridgeVar k : ℝ) ≤ 1 := by
              rw [coe_oddBridgeVar, div_le_one (by positivity)]; linarith
            calc _ ≤ ENNReal.ofReal (Real.exp (lam * (1 + B + SI ^ 2 / (2 * k : ℝ)))) *
                  ENNReal.ofReal (2 * Real.exp ((oddBridgeVar k : ℝ) * lam ^ 2 / 2)) := by
                  gcongr; exact lintegral_exp_mul_abs_gaussianReal
              _ = ENNReal.ofReal (2 * Real.exp (lam * (1 + B) +
                    (oddBridgeVar k : ℝ) * lam ^ 2 / 2) *
                    Real.exp (lam * (SI ^ 2 / (2 * k : ℝ)))) := by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                  congr 1
                  rw [mul_left_comm, ← Real.exp_add]
                  conv_rhs => rw [mul_assoc, ← Real.exp_add]
                  congr 2; ring
              _ ≤ ENNReal.ofReal (C_step * Real.exp (C_q * lam * (SI ^ 2 / (2 * k : ℝ)))) := by
                  refine ENNReal.ofReal_le_ofReal
                    (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by linarith))
                  · refine le_trans ?_ (le_max_right (2 * C₂) (2 * Real.exp (2 + B)))
                    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                    have h1 : lam * (1 + B) ≤ 1 + B := by nlinarith
                    have h2 : (oddBridgeVar k : ℝ) * lam ^ 2 / 2 ≤ 1 := by nlinarith
                    linarith
                  · refine Real.exp_le_exp.mpr ?_
                    have hsq_nn : 0 ≤ lam * (SI ^ 2 / (2 * k : ℝ)) := by positivity
                    have hle := le_mul_of_one_le_left hsq_nn hC_q
                    linarith
          have hih := ih (2 * k) (by omega) (by omega) hr2k hxI hlam0 hlam_le
          have hmin : min r (2 * k) = r := Nat.min_eq_left hr2k
          have hpot_le : SI ^ 2 / (2 * k : ℝ) +
                treeQuadPot (2 * k) (initVec k x) (treeBlocks (2 * k) r) ≤
              treeQuadPot (2 * k + 1) x (treeBlocks (2 * k + 1) r) :=
            treeQuadPot_odd_ge hk hr2k x
          calc _ ≤ _ := lintegral_mono hpt
            _ = _ := hfac
            _ ≤ ENNReal.ofReal (C_step ^ (treeBlocks (2 * k) r).length *
                  Real.exp (C_q * lam *
                    treeQuadPot (2 * k) (initVec k x) (treeBlocks (2 * k) r))) *
                ENNReal.ofReal (C_step * Real.exp (C_q * lam * (SI ^ 2 / (2 * k : ℝ)))) :=
                mul_le_mul' hih hgauss
            _ ≤ ENNReal.ofReal (C_step ^ (treeBlocks (2 * k + 1) r).length *
                  Real.exp (C_q * lam * treeQuadPot (2 * k + 1) x (treeBlocks (2 * k + 1) r))) := by
                rw [← ENNReal.ofReal_mul (by positivity), treeBlocks_odd hk, hmin,
                  List.length_cons, pow_succ C_step]
                refine ENNReal.ofReal_le_ofReal ?_
                have hlhs : C_step ^ (treeBlocks (2 * k) r).length *
                    Real.exp (C_q * lam *
                      treeQuadPot (2 * k) (initVec k x) (treeBlocks (2 * k) r)) *
                    (C_step * Real.exp (C_q * lam * (SI ^ 2 / (2 * k : ℝ)))) =
                    (C_step ^ (treeBlocks (2 * k) r).length * C_step) *
                    Real.exp (C_q * lam * (SI ^ 2 / (2 * k : ℝ) +
                      treeQuadPot (2 * k) (initVec k x) (treeBlocks (2 * k) r))) := by
                  rw [mul_add, Real.exp_add]; ring
                rw [hlhs]
                have hpot_le' : SI ^ 2 / (2 * k : ℝ) +
                      treeQuadPot (2 * k) (initVec k x) (treeBlocks (2 * k) r) ≤
                    treeQuadPot (2 * k + 1) x ((2 * k, 2 * k + 1) :: treeBlocks (2 * k) r) := by
                  simpa only [treeBlocks_odd hk, hmin] using hpot_le
                exact mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpot_le' (by positivity)))
                  (by positivity)

end PointwiseInduction

/-! ### Section 4: Disjoint-Interval Factorization and Polynomial-in-`n` Max Moment -/

section MaxMoment

/-- Splitting a product `Measure.pi` integral into a coordinate predicate `P` and its complement. -/
private lemma lintegral_pi_mul_of_pred {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (P : Fin n → Prop) [DecidablePred P]
    {f : ({i : Fin n // P i} → ℝ) → ℝ≥0∞} {g : ({i : Fin n // ¬ P i} → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : Fin n → ℝ, f (fun i ↦ x i.val) * g (fun i ↦ x i.val) ∂(Measure.pi fun _ : Fin n ↦ ν) =
      (∫⁻ y : {i : Fin n // P i} → ℝ, f y ∂(Measure.pi fun _ ↦ ν)) *
      (∫⁻ z : {i : Fin n // ¬ P i} → ℝ, g z ∂(Measure.pi fun _ ↦ ν)) := by
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ν) P
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) P
  have hm : Measurable (fun q : ({i : Fin n // P i} → ℝ) × ({i : Fin n // ¬ P i} → ℝ) ↦
      f q.1 * g q.2) := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hmap : ∫⁻ q : ({i : Fin n // P i} → ℝ) × ({i : Fin n // ¬ P i} → ℝ),
      f q.1 * g q.2 ∂((Measure.pi fun _ : {i : Fin n // P i} ↦ ν).prod
        (Measure.pi fun _ : {i : Fin n // ¬ P i} ↦ ν)) =
      ∫⁻ x : Fin n → ℝ, f (fun i ↦ x i.val) * g (fun i ↦ x i.val)
        ∂(Measure.pi fun _ : Fin n ↦ ν) := by
    rw [← hmp.map_eq, lintegral_map hm e.measurable]
    rfl
  rw [← hmap, lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const_mul _ hg]
  exact lintegral_mul_const _ hf

/-- Re-indexing a single interval `[p.1, p.2)` to `Fin (p.2 - p.1)` under `Measure.pi`. -/
private lemma lintegral_pi_Ico_eq_fin {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p : ℕ × ℕ} (hp : p.1 < p.2 ∧ p.2 ≤ n)
    {h : (Fin (p.2 - p.1) → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : {i : Fin n // p.1 ≤ i.val ∧ i.val < p.2} → ℝ,
        h (fun j : Fin (p.2 - p.1) ↦ y ⟨⟨p.1 + j.val, by omega⟩, by dsimp; omega⟩)
        ∂(Measure.pi fun _ ↦ ν) =
      ∫⁻ w : Fin (p.2 - p.1) → ℝ, h w ∂(Measure.pi fun _ ↦ ν) := by
  let e : {i : Fin n // p.1 ≤ i.val ∧ i.val < p.2} ≃ Fin (p.2 - p.1) :=
    { toFun := fun i ↦ ⟨i.val.val - p.1, by omega⟩
      invFun := fun j ↦ ⟨⟨p.1 + j.val, by omega⟩, by dsimp; omega⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (p.2 - p.1) ↦ ν) e
  have hmap := lintegral_map (μ :=
      Measure.pi fun _ : {i : Fin n // p.1 ≤ i.val ∧ i.val < p.2} ↦ ν) hh
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p.2 - p.1) ↦ ℝ) e).measurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine lintegral_congr fun y ↦ ?_
  congr 1
  ext j
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]

/-- Factorization of a `Measure.pi` integral of a product of interval functions over pairwise
disjoint valid intervals `L`. -/
private lemma lintegral_pi_prod_disjoint_Ico {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞) (hh : ∀ m, Measurable (h m)) :
    ∀ (L : List (ℕ × ℕ)),
      (∀ p ∈ L, p.1 < p.2 ∧ p.2 ≤ n) →
      L.Pairwise (fun p q ↦ Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) →
      ∫⁻ x : Fin n → ℝ,
          (L.map fun p ↦
            if hp : p.2 ≤ n then
              h (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
            else 1).prod
          ∂(Measure.pi fun _ : Fin n ↦ ν) =
        (L.map fun p ↦
          ∫⁻ w : Fin (p.2 - p.1) → ℝ, h (p.2 - p.1) w ∂(Measure.pi fun _ ↦ ν)).prod := by
  intro L
  induction L with
  | nil => intro _ _; simp [lintegral_const, measure_univ]
  | cons p rest ih =>
    intro hval hpw
    have hp : p.1 < p.2 ∧ p.2 ≤ n := hval p (List.mem_cons_self ..)
    have hrest_val : ∀ q ∈ rest, q.1 < q.2 ∧ q.2 ≤ n :=
      fun q hq ↦ hval q (List.mem_cons_of_mem _ hq)
    rw [List.pairwise_cons] at hpw
    let P : Fin n → Prop := fun i ↦ p.1 ≤ i.val ∧ i.val < p.2
    let f : ({i : Fin n // P i} → ℝ) → ℝ≥0∞ := fun y ↦
      h (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ y ⟨⟨p.1 + j.val, by omega⟩, by dsimp [P]; omega⟩)
    let g : ({i : Fin n // ¬ P i} → ℝ) → ℝ≥0∞ := fun z ↦
      (rest.map fun q ↦
        if hq : q.1 < q.2 ∧ q.2 ≤ n ∧ Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2) then
          h (q.2 - q.1) (fun j : Fin (q.2 - q.1) ↦
            z ⟨⟨q.1 + j.val, by omega⟩, fun hP ↦ by
              have hd := Finset.disjoint_left.mp hq.2.2
              have hj := j.isLt
              dsimp [P] at hP
              exact hd (Finset.mem_Ico.mpr hP) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩)
        else 1).prod
    have hf_meas : Measurable f :=
      (hh (p.2 - p.1)).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
    have hg_meas : Measurable g := by
      have hprod_meas : ∀ (L' : List (ℕ × ℕ)),
          Measurable (fun z : {i : Fin n // ¬ P i} → ℝ ↦
            (L'.map fun q ↦
              if hq : q.1 < q.2 ∧ q.2 ≤ n ∧ Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2) then
                h (q.2 - q.1) (fun j : Fin (q.2 - q.1) ↦
                  z ⟨⟨q.1 + j.val, by omega⟩, fun hP ↦ by
                    have hd := Finset.disjoint_left.mp hq.2.2
                    have hj := j.isLt
                    dsimp [P] at hP
                    exact hd (Finset.mem_Ico.mpr hP) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩)
              else 1).prod) := by
        intro L'
        induction L' with
        | nil => exact measurable_const
        | cons q t iht =>
          simp only [List.map_cons, List.prod_cons]
          refine Measurable.mul ?_ iht
          by_cases hq : q.1 < q.2 ∧ q.2 ≤ n ∧ Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)
          · simp only [hq]
            exact (hh (q.2 - q.1)).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
          · simp only [hq, dite_false]; exact measurable_const
      exact hprod_meas rest
    have hrest_eq (x : Fin n → ℝ) :
        (rest.map fun q ↦
          if hq : q.2 ≤ n then
            h (q.2 - q.1) (fun j : Fin (q.2 - q.1) ↦ x ⟨q.1 + j.val, by omega⟩)
          else 1).prod = g (fun i ↦ x i.val) := by
      dsimp only [g]
      congr 1
      refine List.map_congr_left fun q hq ↦ ?_
      have hq0 := (hrest_val q hq).1
      have hq1 := (hrest_val q hq).2
      have hq2 := hpw.1 q hq
      simp only [hq0, hq1, hq2, and_self, ↓reduceDIte]
    have hsplit_main :
        ∫⁻ x : Fin n → ℝ,
          ((p :: rest).map fun q ↦
            if hq : q.2 ≤ n then
              h (q.2 - q.1) (fun j : Fin (q.2 - q.1) ↦ x ⟨q.1 + j.val, by omega⟩)
            else 1).prod
          ∂(Measure.pi fun _ : Fin n ↦ ν) =
        (∫⁻ y : {i : Fin n // P i} → ℝ, f y ∂(Measure.pi fun _ ↦ ν)) *
        (∫⁻ z : {i : Fin n // ¬ P i} → ℝ, g z ∂(Measure.pi fun _ ↦ ν)) := by
      have hcongr : ∀ x : Fin n → ℝ,
          ((p :: rest).map fun q ↦
            if hq : q.2 ≤ n then
              h (q.2 - q.1) (fun j : Fin (q.2 - q.1) ↦ x ⟨q.1 + j.val, by omega⟩)
            else 1).prod = f (fun i ↦ x i.val) * g (fun i ↦ x i.val) := fun x ↦ by
        simp only [List.map_cons, List.prod_cons, hp.2, dite_true, hrest_eq x, f]
      simp_rw [hcongr]
      exact lintegral_pi_mul_of_pred P hf_meas hg_meas
    have hsplit_rest :
        ∫⁻ z : {i : Fin n // ¬ P i} → ℝ, g z ∂(Measure.pi fun _ ↦ ν) =
        ∫⁻ x : Fin n → ℝ,
          (rest.map fun q ↦
            if hq : q.2 ≤ n then
              h (q.2 - q.1) (fun j : Fin (q.2 - q.1) ↦ x ⟨q.1 + j.val, by omega⟩)
            else 1).prod
          ∂(Measure.pi fun _ : Fin n ↦ ν) := by
      have h1 := lintegral_pi_mul_of_pred (n := n) (ν := ν) P (f := fun _ ↦ (1 : ℝ≥0∞))
        measurable_const hg_meas
      simp only [lintegral_const, measure_univ, one_mul] at h1
      rw [← h1]
      exact lintegral_congr fun x ↦ (hrest_eq x).symm
    rw [hsplit_main, hsplit_rest, ih hrest_val hpw.2,
      lintegral_pi_Ico_eq_fin hp (hh (p.2 - p.1)), List.map_cons, List.prod_cons]

private lemma exp_add_le_exp_two_add {a b : ℝ} :
    Real.exp (a + b) ≤ Real.exp (2 * a) + Real.exp (2 * b) := by
  have h1 : Real.exp (a + b) = Real.exp a * Real.exp b := Real.exp_add a b
  have h2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [two_mul, Real.exp_add]
  have h3 : Real.exp (2 * b) = Real.exp b * Real.exp b := by rw [two_mul, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b)]

private lemma list_prod_ofReal_exp_eq_ofReal_exp_sum :
    ∀ L : List ℝ, (L.map fun a ↦ ENNReal.ofReal (Real.exp a)).prod =
      ENNReal.ofReal (Real.exp L.sum)
  | [] => by simp
  | a :: rest => by
      simp only [List.map_cons, List.prod_cons, List.sum_cons,
        list_prod_ofReal_exp_eq_ofReal_exp_sum rest, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        Real.exp_add]

private lemma list_prod_le_ofReal_two_pow {α : Type*} (L : List α) (f : α → ℝ≥0∞)
    (hf : ∀ a ∈ L, f a ≤ ENNReal.ofReal 2) :
    (L.map f).prod ≤ ENNReal.ofReal ((2 : ℝ) ^ L.length) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul' (hf a (List.mem_cons_self ..))
      (ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb))

private lemma list_sum_mul_const (c : ℝ) :
    ∀ L : List ℝ, c * L.sum = (L.map fun a ↦ c * a).sum
  | [] => by simp
  | a :: rest => by simp [mul_add, list_sum_mul_const c rest]

/-- Fixed-`r` expectation bound for the bridge prefix exponential moment under `Measure.pi ν`. -/
private lemma boundedTreeBridgeKernel_fixed_r_exp_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B C_step C_q lam_b : ℝ} {m₀ : ℕ}
    (hB : 1 ≤ B) (hC_step : 1 ≤ C_step) (hC_q : 1 ≤ C_q) (hlam_b : 0 < lam_b)
    (hm₀ : C_step ≤ (2 : ℝ) ^ m₀)
    (hα_le : 130 * C_q * lam_b ≤ (4 * (B ^ 2 + 1) ^ 2)⁻¹)
    (hsupp : ∀ᵐ x ∂ν, |x| ≤ B) (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {n r : ℕ} (hn : 1 ≤ n) (_hr : r ≤ n)
    (hbridge : ∀ {x : Fin n → ℝ}, (∀ i : Fin n, |x i| ≤ B) →
      ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x z|))
        ∂(boundedTreeBridgeKernel n x) ≤
      ENNReal.ofReal (C_step ^ (treeBlocks n r).length *
        Real.exp (C_q * lam_b * treeQuadPot n x (treeBlocks n r)))) :
    ∫⁻ x : Fin n → ℝ,
      (∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x z|))
        ∂(boundedTreeBridgeKernel n x))
      ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
    ENNReal.ofReal (4 * C_step * (n : ℝ) ^ (2 * m₀ + 2)) := by
  set Bq : ℝ := B ^ 2 + 1
  have hBq_pos : 0 < Bq := by positivity
  let qMap : ℝ → ℝ := fun t ↦ t ^ 2 - 1
  have hqMap_meas : Measurable qMap := by fun_prop
  let νQ : Measure ℝ := ν.map qMap
  have hνQ_prob : IsProbabilityMeasure νQ :=
    (Measure.isProbabilityMeasure_map_iff hqMap_meas.aemeasurable).mpr inferInstance
  have hsupp_Bq : ∀ᵐ x ∂ν, |x| ≤ Bq := by
    filter_upwards [hsupp] with x hx
    exact le_trans hx (by simp only [Bq]; nlinarith)
  have hsuppQ : ∀ᵐ y ∂νQ, |y| ≤ Bq := by
    refine (ae_map_iff hqMap_meas.aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr ?_
    filter_upwards [hsupp] with x hx
    simp only [qMap, Bq]
    have hx2 : x ^ 2 ≤ B ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hmeanQ : ∫ y, y ∂νQ = 0 := by
    change ∫ y, id y ∂(ν.map qMap) = 0
    rw [integral_map hqMap_meas.aemeasurable measurable_id.aestronglyMeasurable]
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν := by
      refine Integrable.of_bound (by fun_prop) (B ^ 2) ?_
      filter_upwards [hsupp] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), ← sq_abs x]
      nlinarith [abs_nonneg x]
    simp only [qMap, id_eq]
    rw [integral_sub hint2 (integrable_const 1), hvar, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  set L : List (ℕ × ℕ) := treeBlocks n r
  obtain ⟨hval, _, hne, hpw, hhalve, hlen⟩ := treeBlocks_valid hn r
  have hlog_pow : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hpow_C : C_step ^ L.length ≤ C_step * (n : ℝ) ^ (2 * m₀) := by
    calc C_step ^ L.length ≤ C_step ^ (2 * Nat.log 2 n + 1) :=
          pow_le_pow_right₀ hC_step hlen
      _ = C_step * (C_step ^ 2) ^ Nat.log 2 n := by rw [pow_succ, pow_mul, mul_comm]
      _ ≤ C_step * (((2 : ℝ) ^ m₀) ^ 2) ^ Nat.log 2 n := by gcongr
      _ = C_step * ((2 : ℝ) ^ Nat.log 2 n) ^ (2 * m₀) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
      _ ≤ C_step * (n : ℝ) ^ (2 * m₀) := by gcongr
  have hpow_2 : (2 : ℝ) ^ L.length ≤ 2 * (n : ℝ) ^ 2 := by
    calc (2 : ℝ) ^ L.length ≤ (2 : ℝ) ^ (2 * Nat.log 2 n + 1) :=
          pow_le_pow_right₀ (by norm_num) hlen
      _ = 2 * ((2 : ℝ) ^ Nat.log 2 n) ^ 2 := by rw [pow_succ, mul_comm 2, pow_mul, mul_comm]
      _ ≤ 2 * (n : ℝ) ^ 2 := by gcongr
  let hS : (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞ := fun m w ↦
    ENNReal.ofReal (Real.exp ((130 * C_q * lam_b) * (∑ j : Fin m, w j) ^ 2 / (m : ℝ)))
  let hQ : (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞ := fun m w ↦
    ENNReal.ofReal (Real.exp ((130 * C_q * lam_b) *
      (∑ j : Fin m, (w j ^ 2 - 1)) ^ 2 / (m : ℝ)))
  have hhS : ∀ m, Measurable (hS m) := fun m ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).pow_const
        2)).div_const _))
  have hhQ : ∀ m, Measurable (hQ m) := fun m ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul ((Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).pow_const 2).sub measurable_const).pow_const 2)).div_const _))
  have hprod_S :
      ∫⁻ x : Fin n → ℝ,
        (L.map fun p ↦
          if hp : p.2 ≤ n then
            hS (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
          else 1).prod
        ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
    rw [lintegral_pi_prod_disjoint_Ico hS hhS L hval hpw]
    refine (list_prod_le_ofReal_two_pow L _ fun p hp ↦ ?_).trans (ENNReal.ofReal_le_ofReal hpow_2)
    have hlt := (hval p hp).1
    exact lintegral_exp_sq_div_card_of_abs_le hBq_pos hsupp_Bq hmean (by omega : 1 ≤ p.2 - p.1)
      (by positivity) hα_le
  have hprod_Q :
      ∫⁻ x : Fin n → ℝ,
        (L.map fun p ↦
          if hp : p.2 ≤ n then
            hQ (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
          else 1).prod
        ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
    rw [lintegral_pi_prod_disjoint_Ico hQ hhQ L hval hpw]
    refine (list_prod_le_ofReal_two_pow L _ fun p hp ↦ ?_).trans (ENNReal.ofReal_le_ofReal hpow_2)
    have hlt := (hval p hp).1
    have hq_pi : Measurable (fun w : Fin (p.2 - p.1) → ℝ ↦ fun j ↦ qMap (w j)) :=
      measurable_pi_iff.mpr fun j ↦ hqMap_meas.comp (measurable_pi_apply j)
    have hmp_pi : MeasurePreserving (fun w : Fin (p.2 - p.1) → ℝ ↦ fun j ↦ qMap (w j))
        (Measure.pi fun _ : Fin (p.2 - p.1) ↦ ν)
        (Measure.pi fun _ : Fin (p.2 - p.1) ↦ νQ) :=
      MeasureTheory.measurePreserving_pi _ _ (fun _ ↦ ⟨hqMap_meas, rfl⟩)
    have heq_Q : ∫⁻ w : Fin (p.2 - p.1) → ℝ, hQ (p.2 - p.1) w ∂(Measure.pi fun _ ↦ ν) =
        ∫⁻ u : Fin (p.2 - p.1) → ℝ, hS (p.2 - p.1) u ∂(Measure.pi fun _ ↦ νQ) := by
      rw [← hmp_pi.map_eq, lintegral_map (hhS (p.2 - p.1)) hq_pi]
    rw [heq_Q]
    exact @lintegral_exp_sq_div_card_of_abs_le νQ hνQ_prob Bq hBq_pos hsuppQ hmeanQ
      (p.2 - p.1) (by omega) (130 * C_q * lam_b) (by positivity) hα_le
  have hae_x : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ ν), ∀ i : Fin n, |x i| ≤ B := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ν) i
    have hm_set : MeasurableSet {t : ℝ | |t| ≤ B} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have h1 : ∀ᵐ t ∂((Measure.pi fun _ : Fin n ↦ ν).map (Function.eval i)), |t| ≤ B := by
      rwa [hmp.map_eq]
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable hm_set).mp h1
  have hpt_x : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ ν),
      (∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x z|))
        ∂(boundedTreeBridgeKernel n x)) ≤
      ENNReal.ofReal (C_step * (n : ℝ) ^ (2 * m₀)) *
        ((L.map fun p ↦
            if hp : p.2 ≤ n then
              hS (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
            else 1).prod +
         (L.map fun p ↦
            if hp : p.2 ≤ n then
              hQ (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
            else 1).prod) := by
    filter_upwards [hae_x] with x hx
    refine (hbridge hx).trans ?_
    have hpars := treeQuadPot_le_parseval x hne (fun p hp ↦ (hval p hp).1) hhalve
    have hprodS_eq :
        (L.map fun p ↦
          if hp : p.2 ≤ n then
            hS (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
          else 1).prod =
        ENNReal.ofReal (Real.exp (130 * C_q * lam_b *
          (L.map fun p ↦ blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum)) := by
      rw [list_sum_mul_const, ← list_prod_ofReal_exp_eq_ofReal_exp_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      have hp2 := (hval p hp).2
      simp only [hp2, dite_true, Function.comp_apply, hS, blkSum_eq_fin_sum x hp2]
      congr 2; ring
    have hprodQ_eq :
        (L.map fun p ↦
          if hp : p.2 ≤ n then
            hQ (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
          else 1).prod =
        ENNReal.ofReal (Real.exp (130 * C_q * lam_b *
          (L.map fun p ↦ blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum)) := by
      rw [list_sum_mul_const, ← list_prod_ofReal_exp_eq_ofReal_exp_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      have hp2 := (hval p hp).2
      simp only [hp2, dite_true, Function.comp_apply, hQ, blkQSum_eq_fin_sum x hp2]
      congr 2; ring
    rw [hprodS_eq, hprodQ_eq, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul hpow_C ?_ (Real.exp_pos _).le (by positivity))
    have hsum_split : (L.map fun p ↦
          blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ) +
          blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum =
        (L.map fun p ↦ blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum +
        (L.map fun p ↦ blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum := by
      clear hpars hprodS_eq hprodQ_eq
      induction L with | nil => simp | cons p t iht => simp [iht]; ring
    refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpars (by positivity))) ?_
    rw [hsum_split]
    set sS : ℝ := (L.map fun p ↦ blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum
    set sQ : ℝ := (L.map fun p ↦ blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum
    have hrewrite : C_q * lam_b * (65 * (sS + sQ)) =
        (65 * C_q * lam_b * sS) + (65 * C_q * lam_b * sQ) := by ring
    rw [hrewrite]
    have h2 := exp_add_le_exp_two_add (a := 65 * C_q * lam_b * sS) (b := 65 * C_q * lam_b * sQ)
    simpa [show 2 * (65 * C_q * lam_b * sS) = 130 * C_q * lam_b * sS by ring,
      show 2 * (65 * C_q * lam_b * sQ) = 130 * C_q * lam_b * sQ by ring] using h2
  have hm_prod : ∀ (h : (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞), (∀ m, Measurable (h m)) →
      ∀ L' : List (ℕ × ℕ), Measurable (fun x : Fin n → ℝ ↦
        (L'.map fun p ↦
          if hp : p.2 ≤ n then
            h (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩)
          else 1).prod) := by
    intro h hh L'
    induction L' with
    | nil => exact measurable_const
    | cons p t iht =>
      simp only [List.map_cons, List.prod_cons]
      refine Measurable.mul ?_ iht
      by_cases hp : p.2 ≤ n
      · simp only [hp, dite_true]
        exact (hh (p.2 - p.1)).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
      · simp only [hp, dite_false]; exact measurable_const
  have hm_prodS := hm_prod hS hhS L
  have hm_prodQ := hm_prod hQ hhQ L
  have hm_add : Measurable (fun x : Fin n → ℝ ↦
      (L.map fun p ↦ if hp : p.2 ≤ n then
        hS (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩) else 1).prod +
      (L.map fun p ↦ if hp : p.2 ≤ n then
        hQ (p.2 - p.1) (fun j : Fin (p.2 - p.1) ↦ x ⟨p.1 + j.val, by omega⟩) else 1).prod) :=
    hm_prodS.add hm_prodQ
  refine (lintegral_mono_ae hpt_x).trans ?_
  rw [lintegral_const_mul _ hm_add, lintegral_add_left hm_prodS]
  refine (mul_le_mul_of_nonneg_left (add_le_add hprod_S hprod_Q) (by positivity)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [pow_add]; linarith

/-- Splitting the inner `boundedTreeKernel` prefix-max exponential moment into bridge + root. -/
private lemma boundedTreeKernel_max_inner_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {lam₁ lam_b lam₀ : ℝ} (hlam₁ : 0 < lam₁) (h2b : 2 * lam₁ ≤ lam_b) (h20 : 2 * lam₁ ≤ lam₀)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∫⁻ w : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (lam₁ *
          Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum n r x - prefixSum n r w|)))
        ∂(boundedTreeKernel ν n x) ≤
      (∑ r ∈ Finset.range (n + 1),
        ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x z|))
          ∂(boundedTreeBridgeKernel n x)) +
      (∫⁻ w : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))
        ∂(boundedTreeKernel ν n x)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_w : Measurable (fun w : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (lam₁ *
        Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
          (fun r ↦ |prefixSum n r x - prefixSum n r w|)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_finset_sup' _ _ fun r _ ↦
        continuous_abs.measurable.comp (measurable_const.sub (measurable_prefixSum n r)))))
  rw [boundedTreeKernel_def, lintegral_map hf_w (measurable_addRootVec' n)]
  have hpt_p (p : (Fin n → ℝ) × ℝ) :
      ENNReal.ofReal (Real.exp (lam₁ *
        Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
          (fun r ↦ |prefixSum n r x - prefixSum n r (addRootVec n p)|))) ≤
      (∑ r ∈ Finset.range (n + 1),
        ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x p.1|))) +
      ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - p.2|)) := by
    have hsup_le : Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
          (fun r ↦ |prefixSum n r x - prefixSum n r (addRootVec n p)|) ≤
        Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
          (fun r ↦ |bridgePrefixDev n r x p.1|) + |(∑ i : Fin n, x i) - p.2| := by
      refine Finset.sup'_le _ _ fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact le_trans (abs_prefixSum_sub_addRootVec_le hn hrn x p.1 p.2)
        (add_le_add (Finset.le_sup' (fun s ↦ |bridgePrefixDev n s x p.1|) hr) le_rfl)
    have hsum_exp :
        Real.exp (2 * lam₁ * Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
            (fun r ↦ |bridgePrefixDev n r x p.1|)) ≤
          ∑ r ∈ Finset.range (n + 1), Real.exp (lam_b * |bridgePrefixDev n r x p.1|) := by
      obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun r ↦ |bridgePrefixDev n r x p.1|)
      rw [hmax]
      calc Real.exp (2 * lam₁ * |bridgePrefixDev n r₀ x p.1|)
          ≤ Real.exp (lam_b * |bridgePrefixDev n r₀ x p.1|) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2b (abs_nonneg _))
        _ ≤ ∑ r ∈ Finset.range (n + 1), Real.exp (lam_b * |bridgePrefixDev n r x p.1|) :=
            Finset.single_le_sum (f := fun r ↦ Real.exp (lam_b * |bridgePrefixDev n r x p.1|))
              (fun r _ ↦ (Real.exp_pos _).le) hr₀
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun r _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (lam₁ * Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
            (fun r ↦ |prefixSum n r x - prefixSum n r (addRootVec n p)|))
        ≤ Real.exp (lam₁ * (Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
              (fun r ↦ |bridgePrefixDev n r x p.1|) + |(∑ i, x i) - p.2|)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup_le hlam₁.le)
      _ = Real.exp (lam₁ * Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
              (fun r ↦ |bridgePrefixDev n r x p.1|) + lam₁ * |(∑ i, x i) - p.2|) := by
          rw [mul_add]
      _ ≤ Real.exp (2 * (lam₁ * Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
              (fun r ↦ |bridgePrefixDev n r x p.1|))) +
          Real.exp (2 * (lam₁ * |(∑ i, x i) - p.2|)) := exp_add_le_exp_two_add
      _ ≤ (∑ r ∈ Finset.range (n + 1), Real.exp (lam_b * |bridgePrefixDev n r x p.1|)) +
          Real.exp (lam₀ * |(∑ i, x i) - p.2|) := by
          refine add_le_add ?_ ?_
          · simpa [mul_assoc] using hsum_exp
          · refine Real.exp_le_exp.mpr ?_
            have : 2 * (lam₁ * |(∑ i, x i) - p.2|) = (2 * lam₁) * |(∑ i, x i) - p.2| := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right h20 (abs_nonneg _)
  have hroot_eq :
      ∫⁻ p : (Fin n → ℝ) × ℝ,
        ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - p.2|))
        ∂((boundedTreeBridgeKernel n x).prod (rootQuantileLaw ν n x)) =
      ∫⁻ w : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))
        ∂(boundedTreeKernel ν n x) := by
    have hf_end : Measurable (fun w : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp
          (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))))
    rw [boundedTreeKernel_def, lintegral_map hf_end (measurable_addRootVec' n)]
    have hae : ∀ᵐ p : (Fin n → ℝ) × ℝ
        ∂((boundedTreeBridgeKernel n x).prod (rootQuantileLaw ν n x)),
        ∑ i : Fin n, p.1 i = 0 := by
      have hz0 := boundedTreeBridgeKernel_sum_zero_ae n x
      have hm : MeasurableSet {p : (Fin n → ℝ) × ℝ | ∑ i, p.1 i = 0} :=
        measurableSet_eq_fun
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
          measurable_const
      exact (Measure.ae_prod_iff_ae_ae hm).mpr
        (by filter_upwards [hz0] with z hz; exact ae_of_all _ fun _ ↦ hz)
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with p hp
    have hsum_add : ∑ i : Fin n, addRootVec n p i = p.2 := by
      simp only [addRootVec_apply, Finset.sum_add_distrib, hp, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hsum_add]
  have hm_sum_p : Measurable (fun p : (Fin n → ℝ) × ℝ ↦
      ∑ r ∈ Finset.range (n + 1),
        ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x p.1|))) :=
    Finset.measurable_sum _ fun r _ ↦
      (measurable_exp_bridgePrefixDev n r x lam_b).comp measurable_fst
  refine (lintegral_mono hpt_p).trans ?_
  rw [lintegral_add_left hm_sum_p, hroot_eq]
  refine add_le_add ?_ le_rfl
  rw [lintegral_prod _ hm_sum_p.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  exact le_of_eq (lintegral_finsetSum' _ fun r _ ↦
    (measurable_exp_bridgePrefixDev n r x lam_b).aemeasurable)

/-- Polynomial-in-`n` prefix-max exponential-moment bound for `boundedTreeKernel ν n` when `ν` is
bounded (`|x| ≤ B` a.s.), mean `0`, and variance `1`. -/
theorem boundedTreeKernel_max_exp_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 1 ≤ B) (hsupp : ∀ᵐ x ∂ν, |x| ≤ B)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (lam₁ K₁ : ℝ) (A₁ : ℕ), 0 < lam₁ ∧ 1 ≤ K₁ ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∫⁻ x : Fin n → ℝ,
          (∫⁻ w : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (lam₁ *
              Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum n r x - prefixSum n r w|)))
            ∂(boundedTreeKernel ν n x))
          ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal (K₁ * (n : ℝ) ^ A₁) := by
  have hexp1 : Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) ν := by
    refine Integrable.of_bound (by fun_prop) (Real.exp B) ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr hx
  obtain ⟨lam₀, C₁, hlam₀, hC₁, hend⟩ :=
    boundedTreeKernel_end_exp_moment hmean hvar (t₀ := 1) one_pos hexp1
  obtain ⟨C_step, C_q, lam_max, hC_step, hC_q, hlam_max, hbridge⟩ :=
    boundedTreeBridgeKernel_prefix_exp_moment_pointwise hB
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, C_step ≤ (2 : ℝ) ^ m₀ := by
    obtain ⟨m, hm⟩ := exists_nat_gt C_step
    refine ⟨m, le_trans hm.le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  set Bq : ℝ := B ^ 2 + 1
  set lam_b : ℝ := min lam_max ((520 * C_q * Bq ^ 2)⁻¹)
  have hlam_b_pos : 0 < lam_b := lt_min hlam_max (by positivity)
  have hlam_b_le_max : lam_b ≤ lam_max := min_le_left _ _
  have hα_le : 130 * C_q * lam_b ≤ (4 * Bq ^ 2)⁻¹ := by
    have h1 : lam_b ≤ (520 * C_q * Bq ^ 2)⁻¹ := min_le_right _ _
    have hpos : 0 < 520 * C_q * Bq ^ 2 := by positivity
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc 130 * C_q * lam_b * (4 * Bq ^ 2)
        = (520 * C_q * Bq ^ 2) * lam_b := by ring
      _ ≤ (520 * C_q * Bq ^ 2) * (520 * C_q * Bq ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  set lam₁ : ℝ := min (lam_b / 2) (lam₀ / 2)
  have hlam₁_pos : 0 < lam₁ := lt_min (by positivity) (by positivity)
  have h2lam₁_b : 2 * lam₁ ≤ lam_b := by linarith [min_le_left (lam_b / 2) (lam₀ / 2)]
  have h2lam₁_0 : 2 * lam₁ ≤ lam₀ := by linarith [min_le_right (lam_b / 2) (lam₀ / 2)]
  set K₁ : ℝ := 8 * C_step + C₁
  set A₁ : ℕ := 2 * m₀ + 3
  refine ⟨lam₁, K₁, A₁, hlam₁_pos, by linarith, fun {n} hn ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_bridge_r (r : ℕ) : Measurable (fun x : Fin n → ℝ ↦
      ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x z|))
        ∂(boundedTreeBridgeKernel n x)) := by
    let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r q.1 q.2|))
    have hF : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp
          ((((measurable_prefixSum n r).comp measurable_fst).sub
            (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
              (measurable_pi_apply i).comp measurable_fst))).sub
            ((measurable_prefixSum n r).comp measurable_snd)))))
    exact measurable_lintegral_measure_kernel (measurable_boundedTreeBridgeKernel n) hF
  refine (lintegral_mono fun x ↦
    boundedTreeKernel_max_inner_le hlam₁_pos h2lam₁_b h2lam₁_0 hn x).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ fun r _ ↦ hm_bridge_r r),
    lintegral_finsetSum' _ fun r _ ↦ (hm_bridge_r r).aemeasurable]
  calc (∑ r ∈ Finset.range (n + 1),
          ∫⁻ x : Fin n → ℝ,
            ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (lam_b * |bridgePrefixDev n r x z|))
              ∂(boundedTreeBridgeKernel n x) ∂(Measure.pi fun _ : Fin n ↦ ν)) +
        (∫⁻ x : Fin n → ℝ,
          ∫⁻ w : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))
            ∂(boundedTreeKernel ν n x) ∂(Measure.pi fun _ : Fin n ↦ ν))
      ≤ (∑ _r ∈ Finset.range (n + 1),
          ENNReal.ofReal (4 * C_step * (n : ℝ) ^ (2 * m₀ + 2))) + ENNReal.ofReal C₁ := by
        refine add_le_add (Finset.sum_le_sum fun r hr ↦ ?_) (hend hn)
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact boundedTreeBridgeKernel_fixed_r_exp_moment hB hC_step hC_q hlam_b_pos hm₀ hα_le hsupp
          hmean hvar hn hrn (fun hx ↦ hbridge hn hrn hx hlam_b_pos.le hlam_b_le_max)
    _ ≤ ENNReal.ofReal (K₁ * (n : ℝ) ^ A₁) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnp1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
        have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ A₁ := one_le_pow₀ hn_ge1
        have hterm1 : ((n + 1 : ℕ) : ℝ) * (4 * C_step * (n : ℝ) ^ (2 * m₀ + 2)) ≤
            8 * C_step * (n : ℝ) ^ A₁ := by
          calc ((n + 1 : ℕ) : ℝ) * (4 * C_step * (n : ℝ) ^ (2 * m₀ + 2))
              ≤ (2 * (n : ℝ)) * (4 * C_step * (n : ℝ) ^ (2 * m₀ + 2)) := by gcongr
            _ = 8 * C_step * (n : ℝ) ^ A₁ := by simp only [A₁, pow_succ]; ring
        have hterm2 : C₁ ≤ C₁ * (n : ℝ) ^ A₁ := by nlinarith
        simp only [K₁]
        linarith

/-- Combined Stage 1 bounded-distribution package: single `lam > 0` yielding BOTH uniform
endpoint exponential moment `≤ C₁` and polynomial-in-`n` prefix-max exponential moment
`≤ K₁ * n ^ A₁` across all `n ≥ 1`. -/
theorem boundedTreeKernel_exp_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 1 ≤ B) (hsupp : ∀ᵐ x ∂ν, |x| ≤ B)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (lam C₁ K₁ : ℝ) (A₁ : ℕ), 0 < lam ∧ 1 ≤ C₁ ∧ 1 ≤ K₁ ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ∫⁻ x : Fin n → ℝ,
          (∫⁻ w : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (lam * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))
            ∂(boundedTreeKernel ν n x))
          ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal C₁) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ∫⁻ x : Fin n → ℝ,
          (∫⁻ w : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (lam *
              Finset.sup' (Finset.range (n + 1)) ⟨0, by simp⟩
                (fun r ↦ |prefixSum n r x - prefixSum n r w|)))
            ∂(boundedTreeKernel ν n x))
          ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal (K₁ * (n : ℝ) ^ A₁)) := by
  have hexp1 : Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) ν := by
    refine Integrable.of_bound (by fun_prop) (Real.exp B) ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr hx
  obtain ⟨lam₀, C₁, hlam₀, hC₁, hend⟩ :=
    boundedTreeKernel_end_exp_moment hmean hvar (t₀ := 1) one_pos hexp1
  obtain ⟨lam₁, K₁, A₁, hlam₁, hK₁, hmax⟩ :=
    boundedTreeKernel_max_exp_moment hB hsupp hmean hvar
  set lam : ℝ := min lam₀ lam₁
  have hlam : 0 < lam := lt_min hlam₀ hlam₁
  refine ⟨lam, C₁, K₁, A₁, hlam, hC₁, hK₁, fun {n} hn ↦ ?_, fun {n} hn ↦ ?_⟩
  · refine le_trans ?_ (hend hn)
    refine lintegral_mono fun x ↦ lintegral_mono fun w ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)))
  · refine le_trans ?_ (hmax hn)
    refine lintegral_mono fun x ↦ lintegral_mono fun w ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (le_trans (abs_nonneg _)
            (Finset.le_sup' (fun r ↦ |prefixSum n r x - prefixSum n r w|)
              (Finset.mem_range.mpr (Nat.zero_lt_succ n))))))

end MaxMoment

end ProbabilityTheory
