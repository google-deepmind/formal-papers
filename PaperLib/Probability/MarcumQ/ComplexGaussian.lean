module

public import PaperLib.Probability.MarcumQ.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice

import TauCeti.Probability.Distributions.NoncentralChi.Basic

/-!
# Proper Complex Gaussian Detection Tails via Marcum $Q_1$

Upper-tail probability identities in Lean with standard Lean axioms for coordinates of proper
complex Gaussian random vectors $Z \sim \mathcal{CN}(m, C)$ with positive coordinate variance
$\mathrm{Re}(C_{ii}) > 0$, expressing both modulus tails $\mathbb{P}(\|Z_i\| > t)$ and
squared-modulus tails $\mathbb{P}(\|Z_i\|^2 > T)$ in terms of `ProbabilityTheory.marcumQ1`.

## Main declarations

* `ProbabilityTheory.HasLaw.norm_eval_properComplexGaussian_tail`:
  upper-tail probability $\mathbb{P}(\|Z_i\| > t) =
  Q_1(\|m_i\| / \sqrt{\mathrm{Re}(C_{ii}) / 2},\, t / \sqrt{\mathrm{Re}(C_{ii}) / 2})$ for
  $t \ge 0$.
* `ProbabilityTheory.HasLaw.normSq_eval_properComplexGaussian_tail`:
  squared-modulus tail probability $\mathbb{P}(\|Z_i\|^2 > T) =
  Q_1(\sqrt{2 \|m_i\|^2 / \mathrm{Re}(C_{ii})},\, \sqrt{2 T / \mathrm{Re}(C_{ii})})$ for
  $T \ge 0$.
* `ProbabilityTheory.HasLaw.normSq_eval_properComplexGaussian_tail_centered`:
  centered exponential specialization $\mathbb{P}(\|Z_i\|^2 > T) = \exp(-T / \mathrm{Re}(C_{ii}))$
  when $m_i = 0$ and $T \ge 0$.
* `ProbabilityTheory.HasLaw.normSq_eval_properComplexGaussian_tail_lt_of_norm_lt`:
  strict monotonicity of squared-modulus tail probabilities in the coordinate mean modulus
  $\|m_i\|$ for $T > 0$ and $\mathrm{Re}(C_{ii}) > 0$.
* `ProbabilityTheory.properComplexGaussian_finTwo_tail_witness`:
  concrete two-dimensional proper complex Gaussian witness evaluating the tail probability at
  $Q_1(\sqrt{2}, 1)$ and verifying the strict lower bound $\exp(-1 / 2) < Q_1(\sqrt{2}, 1)$.

## References

* Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, Zhiwei Xu, *CFAR based NOMP for Line Spectral
  Estimation and Detection*, arXiv:2210.10302 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal ComplexOrder

namespace ProbabilityTheory

open TauCeti.Probability

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}

/-- For a proper complex Gaussian random vector $Z \sim \mathcal{CN}(m, C)$ with positive
coordinate variance $\mathrm{Re}(C_{ii}) > 0$ and any threshold $t \ge 0$, the upper-tail
probability of $\|Z_i\|$ equals
$$\mathbb{P}(\|Z_i\| > t) =
  Q_1\!\left(\frac{\|m_i\|}{\sqrt{\mathrm{Re}(C_{ii}) / 2}},\,
    \frac{t}{\sqrt{\mathrm{Re}(C_{ii}) / 2}}\right).$$ -/
theorem HasLaw.norm_eval_properComplexGaussian_tail
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i : ι)
    (hi : 0 < (C i i).re) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < ‖Z ω i‖} =
      marcumQ1 (‖m i‖ / Real.sqrt ((C i i).re / 2)) (t / Real.sqrt ((C i i).re / 2)) := by
  let s : ℝ := Real.sqrt ((C i i).re / 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  let δ : ℝ≥0 := ‖m i‖₊ / s.toNNReal
  have hnorm : HasLaw (fun ω ↦ ‖Z ω i‖) (noncentralChiMeasure 2 δ s) P :=
    hZ.norm_eval_properComplexGaussianMeasure hC i hi
  have hprob : IsProbabilityMeasure (noncentralChiMeasure 2 δ s) :=
    isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs
  have hδ : Real.toNNReal ((‖m i‖ / s) ^ 2) = δ ^ 2 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    push_cast [δ]
    rw [Real.coe_toNNReal s hs.le]
  rw [hnorm.measureReal_eq (p := fun x : ℝ ↦ t < x) measurableSet_Ioi]
  change (noncentralChiMeasure 2 δ s).real (Set.Ioi t) = _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
    cdf_noncentralChiMeasure_eq hs t, ite_eq_right (not_lt.mpr ht),
    marcumQ1_of_nonneg (div_nonneg ht hs.le), hδ]
  simp [measureReal_def]

/-- For a proper complex Gaussian random vector $Z \sim \mathcal{CN}(m, C)$ with positive
coordinate variance $\mathrm{Re}(C_{ii}) > 0$ and any threshold $T \ge 0$, the squared-modulus
upper-tail probability of $Z_i$ equals
$$\mathbb{P}(\|Z_i\|^2 > T) =
  Q_1\!\left(\sqrt{\frac{2\|m_i\|^2}{\mathrm{Re}(C_{ii})}},\,
    \sqrt{\frac{2T}{\mathrm{Re}(C_{ii})}}\right).$$ -/
theorem HasLaw.normSq_eval_properComplexGaussian_tail
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i : ι)
    (hi : 0 < (C i i).re) {T : ℝ} (hT : 0 ≤ T) :
    P.real {ω | T < ‖Z ω i‖ ^ 2} =
      marcumQ1 (Real.sqrt (2 * ‖m i‖ ^ 2 / (C i i).re))
        (Real.sqrt (2 * T / (C i i).re)) := by
  have hset : {ω | T < ‖Z ω i‖ ^ 2} = {ω | Real.sqrt T < ‖Z ω i‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [Real.sqrt_sq (norm_nonneg (Z ω i))] using Real.sqrt_lt_sqrt hT h
    · have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg T) two_ne_zero
      rwa [Real.sq_sqrt hT] at hsq
  have ha : ‖m i‖ / Real.sqrt ((C i i).re / 2) =
      Real.sqrt (2 * ‖m i‖ ^ 2 / (C i i).re) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (m i))]
    rw [← Real.sqrt_div (sq_nonneg _), div_div_eq_mul_div, mul_comm (‖m i‖ ^ 2) 2]
  have hb : Real.sqrt T / Real.sqrt ((C i i).re / 2) =
      Real.sqrt (2 * T / (C i i).re) := by
    rw [← Real.sqrt_div hT, div_div_eq_mul_div, mul_comm T 2]
  rw [hset, hZ.norm_eval_properComplexGaussian_tail hC i hi (Real.sqrt_nonneg T), ha, hb]

/-- When a positive-variance coordinate $Z_i$ of a proper complex Gaussian random vector
$Z \sim \mathcal{CN}(m, C)$ has zero mean ($m_i = 0$), its squared-modulus tail probability
reduces to the exponential survival function
$\mathbb{P}(\|Z_i\|^2 > T) = \exp(-T / \mathrm{Re}(C_{ii}))$ for all $T \ge 0$. -/
theorem HasLaw.normSq_eval_properComplexGaussian_tail_centered
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i : ι)
    (hi : 0 < (C i i).re) (hm : m i = 0) {T : ℝ} (hT : 0 ≤ T) :
    P.real {ω | T < ‖Z ω i‖ ^ 2} = Real.exp (-(T / (C i i).re)) := by
  rw [hZ.normSq_eval_properComplexGaussian_tail hC i hi hT, hm]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, Real.sqrt_zero]
  rw [marcumQ1_zero_left (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  congr 1
  ring

/-- For any positive threshold $T > 0$ and positive coordinate variance $\mathrm{Re}(C_{ii}) > 0$,
the squared-modulus tail probability $\mathbb{P}(\|Z_i\|^2 > T)$ is strictly increasing in the
coordinate mean modulus $\|m_i\|$. -/
theorem HasLaw.normSq_eval_properComplexGaussian_tail_lt_of_norm_lt
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Z₁ : Ω₁ → ι → ℂ} {Z₂ : Ω₂ → ι → ℂ}
    {m₁ m₂ : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ₁ : HasLaw Z₁ (properComplexGaussianMeasure m₁ C) P₁)
    (hZ₂ : HasLaw Z₂ (properComplexGaussianMeasure m₂ C) P₂)
    (hC : C.PosSemidef) (i : ι) (hi : 0 < (C i i).re) {T : ℝ} (hT : 0 < T)
    (hm : ‖m₁ i‖ < ‖m₂ i‖) :
    P₁.real {ω | T < ‖Z₁ ω i‖ ^ 2} < P₂.real {ω | T < ‖Z₂ ω i‖ ^ 2} := by
  rw [hZ₁.normSq_eval_properComplexGaussian_tail hC i hi hT.le,
    hZ₂.normSq_eval_properComplexGaussian_tail hC i hi hT.le]
  have hb : 0 < Real.sqrt (2 * T / (C i i).re) := Real.sqrt_pos.2 (by positivity)
  have hsq : 2 * ‖m₁ i‖ ^ 2 / (C i i).re < 2 * ‖m₂ i‖ ^ 2 / (C i i).re := by
    have hpow : ‖m₁ i‖ ^ 2 < ‖m₂ i‖ ^ 2 :=
      pow_lt_pow_left₀ hm (norm_nonneg (m₁ i)) two_ne_zero
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpow two_pos) hi
  have ha : Real.sqrt (2 * ‖m₁ i‖ ^ 2 / (C i i).re) <
      Real.sqrt (2 * ‖m₂ i‖ ^ 2 / (C i i).re) :=
    Real.sqrt_lt_sqrt (by positivity) hsq
  exact strictMonoOn_marcumQ1_left hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ha

/-- Concrete two-dimensional proper complex Gaussian witness with mean $(1 + i, 0)$ and
covariance $2 I_2$: the first coordinate squared-modulus tail above $1$ equals $Q_1(\sqrt{2}, 1)$
and strictly exceeds the centered Rayleigh tail $\exp(-1 / 2)$. -/
theorem properComplexGaussian_finTwo_tail_witness :
    ((TauCeti.Probability.properComplexGaussianMeasure ![1 + Complex.I, 0]
        ((2 : ℂ) • 1)).real {z | 1 < ‖z 0‖ ^ 2}) = marcumQ1 (Real.sqrt 2) 1 ∧
      Real.exp (-(1 / 2)) < marcumQ1 (Real.sqrt 2) 1 := by
  let m : Fin 2 → ℂ := ![1 + Complex.I, 0]
  let C : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hC : C.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℂ) ≤ 2)
  have hC00 : (C 0 0).re = 2 := by
    simp [C]
  have hi : 0 < (C 0 0).re := by
    rw [hC00]
    exact two_pos
  have hm0 : ‖m 0‖ ^ 2 = 2 := by
    dsimp only [m]
    rw [Matrix.cons_val_zero, Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_I]
    norm_num
  have hZ : HasLaw (fun z : Fin 2 → ℂ ↦ z) (properComplexGaussianMeasure m C)
      (properComplexGaussianMeasure m C) :=
    HasLaw.id
  refine ⟨?_, ?_⟩
  · have htail := hZ.normSq_eval_properComplexGaussian_tail hC 0 hi zero_le_one
    rw [hm0, hC00] at htail
    simpa [m, C] using htail
  · simpa using exp_neg_sq_div_two_lt_marcumQ1 (Real.sqrt_pos.2 zero_lt_two) zero_lt_one

end ProbabilityTheory

end
