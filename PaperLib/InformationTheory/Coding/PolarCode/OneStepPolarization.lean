module

public import PaperLib.InformationTheory.Coding.PolarCode.ChannelUpgrading

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# One-Step Binary Channel Polarization and Potential Contraction

This module develops the one-step binary channel polarization framework: the variational
polarization parameter $T(V)$, the polarization potential $\Psi(V) = \sqrt{T(V) Z(V)}$ built from
the canonical Bhattacharyya coefficient `InformationTheory.bhattacharyyaCoeff V 0 1`, sharp
inequalities relating symmetric capacity $I(V)$, $T(V)$, $Z(V)$, and $\Psi(V)$, Arıkan's one-step
polarized channels `(polarizeMinus V, polarizePlus V)`, exact and sharp Bhattacharyya and
variational evolution bounds (including Arıkan's $Z(V^-) \le 2 Z(V) - Z(V)^2$ and the
supermartingale inequality $\frac{1}{2}(Z(V^-) + Z(V^+)) \le Z(V)$), and the one-step geometric
potential contraction $\frac{1}{2}(\Psi(V^-) + \Psi(V^+)) \le \frac{1999}{2000}\Psi(V)$.

All theorems are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.tvPolarParam`, `InformationTheory.tvPolarParam_def`,
  `InformationTheory.tvPolarParam_eq_half_pmfL1Dist`, `InformationTheory.tvPolarParam_nonneg`,
  `InformationTheory.tvPolarParam_le_one`, `InformationTheory.tvPolarParam_congr`,
  `InformationTheory.bhattacharyyaCoeff_congr`, `InformationTheory.polarPotential`,
  `InformationTheory.polarPotential_def`, `InformationTheory.polarPotential_nonneg`,
  `InformationTheory.polarPotential_le_one`, `InformationTheory.polarPotential_congr`:
  variational polarization parameter $T(V)$, polarization potential $\Psi(V)$, and output-alphabet
  invariance.
* `InformationTheory.binary_symCapacity_eq_sum`, `InformationTheory.symCapacity_le_tvPolarParam`,
  `InformationTheory.one_sub_symCapacity_le_bhattacharyyaCoeff`,
  `InformationTheory.tvPolarParam_sq_add_bhattacharyyaCoeff_sq_le_one`,
  `InformationTheory.symCapacity_sq_add_bhattacharyyaCoeff_sq_le_one`,
  `InformationTheory.bhattacharyyaCoeff_le_sqrt_two_mul_one_sub_symCapacity`,
  `InformationTheory.symCapacity_mul_one_sub_le_polarPotential_sq`,
  `InformationTheory.symCapacity_mul_one_sub_le_polarPotential`:
  capacity, variational, Bhattacharyya, and potential inequalities for binary-input channels.
* `InformationTheory.polarizeMinus`, `InformationTheory.polarizeMinus_def`,
  `InformationTheory.toReal_polarizeMinus_apply`,
  `InformationTheory.toReal_polarizeMinus_apply_pair`,
  `InformationTheory.polarizePlus`, `InformationTheory.polarizePlus_def`,
  `InformationTheory.toReal_polarizePlus_apply`:
  one-step polarized channels $V^-$ and $V^+$ and their transition probability formulas.
* `InformationTheory.tvPolarParam_polarizeMinus`,
  `InformationTheory.tvPolarParam_polarizePlus_le`,
  `InformationTheory.bhattacharyyaCoeff_polarizePlus_eq_sq`,
  `InformationTheory.bhattacharyyaCoeff_polarizeMinus_le`,
  `InformationTheory.bhattacharyyaCoeff_one_step_mean_le`,
  `InformationTheory.bhattacharyyaCoeff_polarizeMinus_le_two_mul`,
  `InformationTheory.polarPotential_one_step_contraction`:
  one-step evolution bounds and geometric potential contraction.
* `InformationTheory.exists_binarySymmetricChannel_oneStepPolarization_witness`:
  concrete non-trivial witness on the binary symmetric channel with crossover probability $1/4$.

## References

* Jincheng Dai, Jinnan Piao, Kai Niu, *Progressive Rate-Filling: A Framework for Agile
  Construction of Multilevel Polar-Coded Modulation*, arXiv:2011.10308 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### Variational polarization parameter and potential -/

section PolarizationParameters

variable {Z : Type*} [Fintype Z]

/-- Variational polarization parameter
$T(V) = \frac{1}{2} \sum_{z \in Z} |V(z \mid 0) - V(z \mid 1)| \in [0, 1]$
of a binary-input discrete memoryless channel $V$. -/
def tvPolarParam (V : DiscreteChannel (ZMod 2) Z) : ℝ :=
  (1 / 2 : ℝ) * ∑ z : Z, |(V 0 z).toReal - (V 1 z).toReal|

/-- Definitional unfolding of `InformationTheory.tvPolarParam`. -/
theorem tvPolarParam_def (V : DiscreteChannel (ZMod 2) Z) :
    tvPolarParam V = (1 / 2 : ℝ) * ∑ z : Z, |(V 0 z).toReal - (V 1 z).toReal| := (rfl)

/-- `tvPolarParam V` equals `(1 / 2) * pmfL1Dist (V 0) (V 1)`. -/
theorem tvPolarParam_eq_half_pmfL1Dist (V : DiscreteChannel (ZMod 2) Z) :
    tvPolarParam V = (1 / 2 : ℝ) * pmfL1Dist (V 0) (V 1) := by
  rw [tvPolarParam_def, pmfL1Dist_def]

/-- `tvPolarParam V` is nonnegative. -/
theorem tvPolarParam_nonneg (V : DiscreteChannel (ZMod 2) Z) : 0 ≤ tvPolarParam V :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `tvPolarParam V ≤ 1`. -/
theorem tvPolarParam_le_one (V : DiscreteChannel (ZMod 2) Z) : tvPolarParam V ≤ 1 := by
  rw [tvPolarParam_eq_half_pmfL1Dist]
  linarith [pmfL1Dist_le_two (V 0) (V 1)]

/-- Output alphabet equivalence invariance of `tvPolarParam`. -/
theorem tvPolarParam_congr {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (V₁ : DiscreteChannel (ZMod 2) Z₁) (V₂ : DiscreteChannel (ZMod 2) Z₂) (e : Z₁ ≃ Z₂)
    (h : ∀ u z₁, (V₁ u z₁).toReal = (V₂ u (e z₁)).toReal) :
    tvPolarParam V₁ = tvPolarParam V₂ := by
  rw [tvPolarParam_def, tvPolarParam_def, ← e.sum_comp]
  simp_rw [h]

/-- Output alphabet equivalence invariance of `bhattacharyyaCoeff`. -/
theorem bhattacharyyaCoeff_congr {X Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (V₁ : DiscreteChannel X Z₁) (V₂ : DiscreteChannel X Z₂) (e : Z₁ ≃ Z₂)
    (h : ∀ u z₁, (V₁ u z₁).toReal = (V₂ u (e z₁)).toReal) (x₀ x₁ : X) :
    bhattacharyyaCoeff V₁ x₀ x₁ = bhattacharyyaCoeff V₂ x₀ x₁ := by
  rw [bhattacharyyaCoeff_def, bhattacharyyaCoeff_def, ← e.sum_comp]
  simp_rw [h]

/-- Polarization potential $\Psi(V) = \sqrt{T(V)\, Z(V)} \in [0, 1]$, where $Z(V)$ is the
canonical Bhattacharyya coefficient `bhattacharyyaCoeff V 0 1`. -/
def polarPotential (V : DiscreteChannel (ZMod 2) Z) : ℝ :=
  Real.sqrt (tvPolarParam V * bhattacharyyaCoeff V 0 1)

/-- Definitional unfolding of `InformationTheory.polarPotential`. -/
theorem polarPotential_def (V : DiscreteChannel (ZMod 2) Z) :
    polarPotential V = Real.sqrt (tvPolarParam V * bhattacharyyaCoeff V 0 1) := (rfl)

/-- `polarPotential V` is nonnegative. -/
theorem polarPotential_nonneg (V : DiscreteChannel (ZMod 2) Z) : 0 ≤ polarPotential V :=
  Real.sqrt_nonneg _

/-- `polarPotential V ≤ 1`. -/
theorem polarPotential_le_one (V : DiscreteChannel (ZMod 2) Z) : polarPotential V ≤ 1 := by
  rw [polarPotential_def, ← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  calc
    tvPolarParam V * bhattacharyyaCoeff V 0 1 ≤ 1 * 1 :=
      mul_le_mul (tvPolarParam_le_one V) (bhattacharyyaCoeff_le_one V 0 1)
        (bhattacharyyaCoeff_nonneg V 0 1) zero_le_one
    _ = 1 := one_mul 1

/-- Output alphabet equivalence invariance of `polarPotential`. -/
theorem polarPotential_congr {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (V₁ : DiscreteChannel (ZMod 2) Z₁) (V₂ : DiscreteChannel (ZMod 2) Z₂) (e : Z₁ ≃ Z₂)
    (h : ∀ u z₁, (V₁ u z₁).toReal = (V₂ u (e z₁)).toReal) :
    polarPotential V₁ = polarPotential V₂ := by
  rw [polarPotential_def, polarPotential_def, tvPolarParam_congr V₁ V₂ e h,
    bhattacharyyaCoeff_congr V₁ V₂ e h 0 1]

end PolarizationParameters

/-! ### Capacity, variational, and Bhattacharyya inequalities -/

section CapacityInequalities

variable {Z : Type*} [Fintype Z]

/-- Explicit single-sum representation of `symCapacity V` for a binary-input channel `V`:
$I(V) = \sum_{z \in Z}
\bigl(\frac{1}{2} V(z \mid 0) \log_2 \frac{2 V(z \mid 0)}{V(z \mid 0) + V(z \mid 1)} +
\frac{1}{2} V(z \mid 1) \log_2 \frac{2 V(z \mid 1)}{V(z \mid 0) + V(z \mid 1)}\bigr)$. -/
theorem binary_symCapacity_eq_sum (V : DiscreteChannel (ZMod 2) Z) :
    symCapacity V =
      ∑ z : Z,
        ((1 / 2 : ℝ) * (V 0 z).toReal *
            Real.logb 2 ((2 * (V 0 z).toReal) / ((V 0 z).toReal + (V 1 z).toReal)) +
          (1 / 2 : ℝ) * (V 1 z).toReal *
            Real.logb 2 ((2 * (V 1 z).toReal) / ((V 0 z).toReal + (V 1 z).toReal))) := by
  rw [symCapacity_eq_sum, Finset.sum_comm, ZMod.card 2, Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, Finset.sum_pair hne]
  have hdenom :
      (∑ x' ∈ ({0, 1} : Finset (ZMod 2)), (1 / 2 : ℝ) * (V x' z).toReal) =
        ((V 0 z).toReal + (V 1 z).toReal) / 2 := by
    rw [Finset.sum_pair hne]; ring
  rw [hdenom, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm _ (2 : ℝ),
    mul_comm ((V 1 z).toReal) (2 : ℝ)]

private lemma binary_info_term_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / 2 : ℝ) * a * Real.logb 2 ((2 * a) / (a + b)) +
      (1 / 2 : ℝ) * b * Real.logb 2 ((2 * b) / (a + b)) ≤ (1 / 2 : ℝ) * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [add_comm ((1 / 2 : ℝ) * a * _), add_comm a b, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb0 : b = 0 := le_antisymm hab hb
    subst hb0; simp
  have hab_pos : 0 < a + b := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.logb 2 ((2 * a) / (a + b)) ≤ 1 := by
    rw [Real.logb, div_le_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by positivity) ((div_le_iff₀ hab_pos).mpr (by linarith))
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [mul_zero, zero_div, Real.logb_zero, add_zero, sub_zero]
    rw [mul_div_cancel_right₀ _ ha_pos.ne', Real.logb_self_eq_one one_lt_two]
    linarith
  have h4ab : (2 * a / (a + b)) * (2 * b / (a + b)) ≤ 1 := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hab_pos hab_pos)]
    have : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    linarith
  have hlog_prod : Real.logb 2 (2 * a / (a + b)) + Real.logb 2 (2 * b / (a + b)) ≤ 0 := by
    rw [← Real.logb_mul (by positivity) (by positivity), Real.logb, div_nonpos_iff]
    exact Or.inr ⟨Real.log_nonpos (by positivity) h4ab, hlog2.le⟩
  have hrew :
      (1 / 2 : ℝ) * a * Real.logb 2 (2 * a / (a + b)) +
        (1 / 2 : ℝ) * b * Real.logb 2 (2 * b / (a + b)) =
      (1 / 2 : ℝ) * (a - b) * Real.logb 2 (2 * a / (a + b)) +
        (1 / 2 : ℝ) * b * (Real.logb 2 (2 * a / (a + b)) + Real.logb 2 (2 * b / (a + b))) := by
    ring
  rw [hrew]
  have hterm1 : (1 / 2 : ℝ) * (a - b) * Real.logb 2 (2 * a / (a + b)) ≤ (1 / 2 : ℝ) * (a - b) := by
    nlinarith [sub_nonneg.mpr hab]
  have hterm2 :
      (1 / 2 : ℝ) * b * (Real.logb 2 (2 * a / (a + b)) + Real.logb 2 (2 * b / (a + b))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_prod
  linarith

/-- **Variational Upper Bound on Symmetric Capacity**: for any binary-input discrete memoryless
channel $V$, $I(V) \le T(V)$. -/
theorem symCapacity_le_tvPolarParam (V : DiscreteChannel (ZMod 2) Z) :
    symCapacity V ≤ tvPolarParam V := by
  rw [binary_symCapacity_eq_sum, tvPolarParam_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ ↦
    binary_info_term_le_abs ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma mul_log_add_div_le_two_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * Real.log ((a + b) / a) ≤ 2 * Real.sqrt (a * b) := by
  have hab_div : (a + b) / a = 1 + b / a := by rw [add_div, div_self ha.ne']
  have hba_nonneg : 0 ≤ b / a := div_nonneg hb ha.le
  have hs_pos : 0 < Real.sqrt (1 + b / a) := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log ((a + b) / a) ≤ 2 * (Real.sqrt (1 + b / a) - 1) := by
    have hpow : (a + b) / a = (Real.sqrt (1 + b / a)) ^ 2 := by
      rw [hab_div, Real.sq_sqrt (by linarith)]
    rw [hpow, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hsqrt_le : Real.sqrt (1 + b / a) - 1 ≤ Real.sqrt (b / a) := by
    have hsq : 1 + b / a ≤ (1 + Real.sqrt (b / a)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hba_nonneg]
      linarith [Real.sqrt_nonneg (b / a)]
    linarith [(Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))]
  have hmul : a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
    have ha_eq : a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
    calc
      a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by nth_rw 1 [ha_eq]
      _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) (b / a)).symm
      _ = Real.sqrt (a * b) := by rw [sq, mul_assoc, mul_div_cancel₀ _ ha.ne']
  calc
    a * Real.log ((a + b) / a) ≤ a * (2 * (Real.sqrt (1 + b / a) - 1)) :=
      mul_le_mul_of_nonneg_left hlog ha.le
    _ ≤ a * (2 * Real.sqrt (b / a)) := by nlinarith
    _ = 2 * (a * Real.sqrt (b / a)) := by ring
    _ = 2 * Real.sqrt (a * b) := by rw [hmul]

private lemma one_sub_binary_info_term_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 -
      ((1 / 2 : ℝ) * a * Real.logb 2 ((2 * a) / (a + b)) +
        (1 / 2 : ℝ) * b * Real.logb 2 ((2 * b) / (a + b))) ≤
      (2 / Real.log 2) * Real.sqrt (a * b) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · simp only [zero_add, mul_zero, zero_mul, zero_div, Real.logb_zero, Real.sqrt_zero]
      rw [mul_div_cancel_right₀ _ hb_pos.ne', Real.logb_self_eq_one one_lt_two]
      linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero, mul_zero, zero_div, Real.logb_zero, Real.sqrt_zero]
    rw [mul_div_cancel_right₀ _ ha_pos.ne', Real.logb_self_eq_one one_lt_two]
    linarith
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hrew :
      (a + b) / 2 -
        ((1 / 2 : ℝ) * a * Real.logb 2 ((2 * a) / (a + b)) +
          (1 / 2 : ℝ) * b * Real.logb 2 ((2 * b) / (a + b))) =
        (a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b)) / (2 * Real.log 2) := by
    rw [Real.logb, Real.logb, Real.log_div (by positivity) hab_pos.ne',
      Real.log_div (by positivity) hab_pos.ne', Real.log_mul (by norm_num) ha_pos.ne',
      Real.log_mul (by norm_num) hb_pos.ne', Real.log_div hab_pos.ne' ha_pos.ne',
      Real.log_div hab_pos.ne' hb_pos.ne']
    field_simp [hlog2.ne']
    ring
  rw [hrew, div_le_iff₀ (by positivity)]
  have h1 := mul_log_add_div_le_two_sqrt ha_pos hb
  have h2 := mul_log_add_div_le_two_sqrt hb_pos ha
  rw [add_comm b a, mul_comm b a] at h2
  have hcancel : (2 / Real.log 2) * Real.sqrt (a * b) * (2 * Real.log 2) =
      4 * Real.sqrt (a * b) := by
    field_simp [hlog2.ne']
    ring
  linarith

/-- **Bhattacharyya Lower Bound on Symmetric Capacity**: for any binary-input discrete memoryless
channel $V$, $1 - I(V) \le \frac{2}{\log 2} Z(V)$. -/
theorem one_sub_symCapacity_le_bhattacharyyaCoeff (V : DiscreteChannel (ZMod 2) Z) :
    1 - symCapacity V ≤ (2 / Real.log 2) * bhattacharyyaCoeff V 0 1 := by
  have h1 : (1 : ℝ) = ∑ z : Z, ((V 0 z).toReal + (V 1 z).toReal) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, PMF.sum_toReal_eq_one (V 0),
      PMF.sum_toReal_eq_one (V 1)]
    norm_num
  rw [h1, binary_symCapacity_eq_sum, ← Finset.sum_sub_distrib, bhattacharyyaCoeff_def,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ ↦
    one_sub_binary_info_term_le_sqrt ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Quadratic Circle Bound between $T(V)$ and $Z(V)$**: for any binary-input discrete memoryless
channel $V$, $T(V)^2 + Z(V)^2 \le 1$. -/
theorem tvPolarParam_sq_add_bhattacharyyaCoeff_sq_le_one (V : DiscreteChannel (ZMod 2) Z) :
    tvPolarParam V ^ 2 + bhattacharyyaCoeff V 0 1 ^ 2 ≤ 1 := by
  let f : Z → ℝ := fun z ↦ |Real.sqrt (V 0 z).toReal - Real.sqrt (V 1 z).toReal|
  let g : Z → ℝ := fun z ↦ Real.sqrt (V 0 z).toReal + Real.sqrt (V 1 z).toReal
  have hfg : ∀ z : Z, f z * g z = |(V 0 z).toReal - (V 1 z).toReal| := fun z ↦ by
    dsimp [f, g]
    have hg_nonneg : 0 ≤ Real.sqrt (V 0 z).toReal + Real.sqrt (V 1 z).toReal := by positivity
    rw [← abs_of_nonneg hg_nonneg, ← abs_mul]
    have hmul :
        (Real.sqrt (V 0 z).toReal - Real.sqrt (V 1 z).toReal) *
            (Real.sqrt (V 0 z).toReal + Real.sqrt (V 1 z).toReal) =
          (V 0 z).toReal - (V 1 z).toReal := by
      have hsq :
          (Real.sqrt (V 0 z).toReal - Real.sqrt (V 1 z).toReal) *
              (Real.sqrt (V 0 z).toReal + Real.sqrt (V 1 z).toReal) =
            (Real.sqrt (V 0 z).toReal) ^ 2 - (Real.sqrt (V 1 z).toReal) ^ 2 := by ring
      rw [hsq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hmul]
  have hf_sq : (∑ z : Z, f z ^ 2) = 2 - 2 * bhattacharyyaCoeff V 0 1 := by
    have hpt : ∀ z : Z, f z ^ 2 =
        (V 0 z).toReal + (V 1 z).toReal - 2 * Real.sqrt ((V 0 z).toReal * (V 1 z).toReal) :=
      fun z ↦ by
        dsimp [f]
        rw [sq_abs, sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
          Real.sq_sqrt ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [PMF.sum_toReal_eq_one (V 0), PMF.sum_toReal_eq_one (V 1), ← Finset.mul_sum,
      ← bhattacharyyaCoeff_def]
    ring
  have hg_sq : (∑ z : Z, g z ^ 2) = 2 + 2 * bhattacharyyaCoeff V 0 1 := by
    have hpt : ∀ z : Z, g z ^ 2 =
        (V 0 z).toReal + (V 1 z).toReal + 2 * Real.sqrt ((V 0 z).toReal * (V 1 z).toReal) :=
      fun z ↦ by
        dsimp [g]
        rw [add_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
          Real.sq_sqrt ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
        ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [PMF.sum_toReal_eq_one (V 0), PMF.sum_toReal_eq_one (V 1), ← Finset.mul_sum,
      ← bhattacharyyaCoeff_def]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Z) f g
  simp_rw [hfg] at hcs
  rw [hf_sq, hg_sq] at hcs
  have htv : (∑ z : Z, |(V 0 z).toReal - (V 1 z).toReal|) = 2 * tvPolarParam V := by
    rw [tvPolarParam_def]; ring
  rw [htv] at hcs
  linarith

/-- **Quadratic Circle Bound between $I(V)$ and $Z(V)$**: for any binary-input discrete memoryless
channel $V$, $I(V)^2 + Z(V)^2 \le 1$. -/
theorem symCapacity_sq_add_bhattacharyyaCoeff_sq_le_one (V : DiscreteChannel (ZMod 2) Z) :
    symCapacity V ^ 2 + bhattacharyyaCoeff V 0 1 ^ 2 ≤ 1 := by
  have hI_sq : symCapacity V ^ 2 ≤ tvPolarParam V ^ 2 :=
    sq_le_sq' (by linarith [symCapacity_nonneg V, tvPolarParam_nonneg V])
      (symCapacity_le_tvPolarParam V)
  linarith [tvPolarParam_sq_add_bhattacharyyaCoeff_sq_le_one V]

/-- **Upper Bound on $Z(V)$ via Symmetric Capacity**: for any binary-input discrete memoryless
channel $V$, $Z(V) \le \sqrt{2(1 - I(V))}$. -/
theorem bhattacharyyaCoeff_le_sqrt_two_mul_one_sub_symCapacity (V : DiscreteChannel (ZMod 2) Z) :
    bhattacharyyaCoeff V 0 1 ≤ Real.sqrt (2 * (1 - symCapacity V)) := by
  have hI0 : 0 ≤ symCapacity V := symCapacity_nonneg V
  have hI1 : symCapacity V ≤ 1 := symCapacity_le_one V
  have hsq : bhattacharyyaCoeff V 0 1 ^ 2 ≤ 2 * (1 - symCapacity V) := by
    have hcirc := symCapacity_sq_add_bhattacharyyaCoeff_sq_le_one V
    nlinarith
  exact (Real.sqrt_sq (bhattacharyyaCoeff_nonneg V 0 1)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- **Quadratic Potential Bound on $I(V)(1 - I(V))$**: for any binary-input discrete memoryless
channel $V$, $I(V)(1 - I(V)) \le \frac{2}{\log 2} \Psi(V)^2$. -/
theorem symCapacity_mul_one_sub_le_polarPotential_sq (V : DiscreteChannel (ZMod 2) Z) :
    symCapacity V * (1 - symCapacity V) ≤ (2 / Real.log 2) * polarPotential V ^ 2 := by
  have hI1 : 0 ≤ 1 - symCapacity V := sub_nonneg.mpr (symCapacity_le_one V)
  have hT := symCapacity_le_tvPolarParam V
  have hZ := one_sub_symCapacity_le_bhattacharyyaCoeff V
  have hprod :
      symCapacity V * (1 - symCapacity V) ≤
        (2 / Real.log 2) * (tvPolarParam V * bhattacharyyaCoeff V 0 1) := by
    calc
      symCapacity V * (1 - symCapacity V) ≤
          tvPolarParam V * ((2 / Real.log 2) * bhattacharyyaCoeff V 0 1) :=
        mul_le_mul hT hZ hI1 (tvPolarParam_nonneg V)
      _ = (2 / Real.log 2) * (tvPolarParam V * bhattacharyyaCoeff V 0 1) := by ring
  have hsq : tvPolarParam V * bhattacharyyaCoeff V 0 1 = polarPotential V ^ 2 :=
    (Real.sq_sqrt (mul_nonneg (tvPolarParam_nonneg V) (bhattacharyyaCoeff_nonneg V 0 1))).symm
  rwa [hsq] at hprod

/-- **Polarization Potential Bound on $I(V)(1 - I(V))$**: for any binary-input discrete memoryless
channel $V$, $I(V)(1 - I(V)) \le \frac{2}{\log 2} \Psi(V)$. -/
theorem symCapacity_mul_one_sub_le_polarPotential (V : DiscreteChannel (ZMod 2) Z) :
    symCapacity V * (1 - symCapacity V) ≤ (2 / Real.log 2) * polarPotential V := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : polarPotential V ^ 2 ≤ polarPotential V := by
    rw [sq]
    exact mul_le_of_le_one_right (polarPotential_nonneg V) (polarPotential_le_one V)
  exact (symCapacity_mul_one_sub_le_polarPotential_sq V).trans
    (mul_le_mul_of_nonneg_left hle (by positivity))

end CapacityInequalities

/-! ### One-step Arıkan polarization $(V^-, V^+)$ and potential contraction -/

section OneStepPolarization

variable {Z : Type*}

/-- Arıkan's 1-step **minus** (worse) polarized channel $V^- : \mathrm{ZMod}\,2 \to
\mathcal{P}(Z \times Z)$, with transition probabilities
$V^-(z_0, z_1 \mid u_0) = \frac{1}{2} \sum_{u_1 \in \mathrm{ZMod}\,2}
V(z_0 \mid u_0 + u_1)\, V(z_1 \mid u_1)$. -/
def polarizeMinus (V : DiscreteChannel (ZMod 2) Z) : DiscreteChannel (ZMod 2) (Z × Z) :=
  fun u0 ↦ (PMF.uniformFintype (ZMod 2)).bind fun u1 ↦
    (V (u0 + u1)).bind fun z0 ↦ (V u1).map fun z1 ↦ (z0, z1)

/-- Definitional unfolding of `InformationTheory.polarizeMinus`. -/
theorem polarizeMinus_def (V : DiscreteChannel (ZMod 2) Z) (u0 : ZMod 2) :
    polarizeMinus V u0 =
      (PMF.uniformFintype (ZMod 2)).bind fun u1 ↦
        (V (u0 + u1)).bind fun z0 ↦ (V u1).map fun z1 ↦ (z0, z1) := (rfl)

/-- Arıkan's 1-step **plus** (better) polarized channel $V^+ : \mathrm{ZMod}\,2 \to
\mathcal{P}((Z \times Z) \times \mathrm{ZMod}\,2)$, with transition probabilities
$V^+((z_0, z_1), u_0 \mid u_1) = \frac{1}{2} V(z_0 \mid u_0 + u_1)\, V(z_1 \mid u_1)$. -/
def polarizePlus (V : DiscreteChannel (ZMod 2) Z) :
    DiscreteChannel (ZMod 2) ((Z × Z) × ZMod 2) :=
  fun u1 ↦ (PMF.uniformFintype (ZMod 2)).bind fun u0 ↦
    (V (u0 + u1)).bind fun z0 ↦ (V u1).map fun z1 ↦ ((z0, z1), u0)

/-- Definitional unfolding of `InformationTheory.polarizePlus`. -/
theorem polarizePlus_def (V : DiscreteChannel (ZMod 2) Z) (u1 : ZMod 2) :
    polarizePlus V u1 =
      (PMF.uniformFintype (ZMod 2)).bind fun u0 ↦
        (V (u0 + u1)).bind fun z0 ↦ (V u1).map fun z1 ↦ ((z0, z1), u0) := (rfl)

/-- Transition probability formula for `polarizeMinus V`:
$V^-(z_0, z_1 \mid u_0) = \frac{1}{2} \sum_{u_1 \in \mathrm{ZMod}\,2}
V(z_0 \mid u_0 + u_1)\, V(z_1 \mid u_1)$. -/
theorem toReal_polarizeMinus_apply (V : DiscreteChannel (ZMod 2) Z)
    (u0 : ZMod 2) (z0 z1 : Z) :
    (polarizeMinus V u0 (z0, z1)).toReal =
      (1 / 2 : ℝ) *
        ∑ u1 : ZMod 2, (V (u0 + u1) z0).toReal * (V u1 z1).toReal := by
  classical
  have hpmf : polarizeMinus V u0 (z0, z1) =
      (2 : ℝ≥0∞)⁻¹ * ∑ u1 : ZMod 2, V (u0 + u1) z0 * V u1 z1 := by
    rw [polarizeMinus_def, PMF.bind_apply, tsum_fintype]
    simp_rw [PMF.uniformFintype_apply, ZMod.card 2, Nat.cast_ofNat, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u1 _ ↦ ?_
    rw [PMF.bind_apply, tsum_eq_single z0]
    · rw [PMF.map_apply, tsum_eq_single z1]
      · simp
      · intro z1' hz1'; simp [hz1'.symm]
    · intro z0' hz0'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z1' ↦ by simp [hz0'.symm], mul_zero]
  rw [hpmf, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div,
    ENNReal.toReal_sum fun u1 _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  congr 1
  exact Finset.sum_congr rfl fun u1 _ ↦ ENNReal.toReal_mul

/-- Explicit two-term expansion of `toReal_polarizeMinus_apply`. -/
theorem toReal_polarizeMinus_apply_pair (V : DiscreteChannel (ZMod 2) Z)
    (u0 : ZMod 2) (z0 z1 : Z) :
    (polarizeMinus V u0 (z0, z1)).toReal =
      (1 / 2 : ℝ) *
        ((V u0 z0).toReal * (V 0 z1).toReal +
          (V (u0 + 1) z0).toReal * (V 1 z1).toReal) := by
  rw [toReal_polarizeMinus_apply]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  rw [huniv, Finset.sum_pair hne, add_zero]

/-- Transition probability formula for `polarizePlus V`:
$V^+((z_0, z_1), u_0 \mid u_1) = \frac{1}{2} V(z_0 \mid u_0 + u_1)\, V(z_1 \mid u_1)$. -/
theorem toReal_polarizePlus_apply (V : DiscreteChannel (ZMod 2) Z)
    (u1 : ZMod 2) (z0 z1 : Z) (u0 : ZMod 2) :
    (polarizePlus V u1 ((z0, z1), u0)).toReal =
      (1 / 2 : ℝ) * ((V (u0 + u1) z0).toReal * (V u1 z1).toReal) := by
  classical
  have hpmf : polarizePlus V u1 ((z0, z1), u0) =
      (2 : ℝ≥0∞)⁻¹ * (V (u0 + u1) z0 * V u1 z1) := by
    rw [polarizePlus_def, PMF.bind_apply, tsum_eq_single u0]
    · rw [PMF.uniformFintype_apply, ZMod.card 2, Nat.cast_ofNat, PMF.bind_apply, tsum_eq_single z0]
      · rw [PMF.map_apply, tsum_eq_single z1]
        · simp
        · intro z1' hz1'; simp [hz1'.symm]
      · intro z0' hz0'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z1' ↦ by simp [hz0'.symm], mul_zero]
    · intro u0' hu0'
      rw [PMF.bind_apply,
        tsum_eq_zero_iff.mpr fun z0' ↦ by
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z1' ↦ by simp [hu0'.symm], mul_zero],
        mul_zero]
  rw [hpmf, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    one_div]

variable [Fintype Z]

/-- **Exact Variational Squaring Identity on $V^-$**:
$T(V^-) = T(V)^2$ for every binary-input discrete memoryless channel $V$. -/
@[simp]
theorem tvPolarParam_polarizeMinus (V : DiscreteChannel (ZMod 2) Z) :
    tvPolarParam (polarizeMinus V) = tvPolarParam V ^ 2 := by
  rw [tvPolarParam_def, Fintype.sum_prod_type]
  have h1 : (0 : ZMod 2) + 1 = 1 := rfl
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  have hterm : ∀ z0 z1 : Z,
      |(polarizeMinus V 0 (z0, z1)).toReal - (polarizeMinus V 1 (z0, z1)).toReal| =
        (1 / 2 : ℝ) *
          (|(V 0 z0).toReal - (V 1 z0).toReal| * |(V 0 z1).toReal - (V 1 z1).toReal|) :=
    fun z0 z1 ↦ by
      rw [toReal_polarizeMinus_apply_pair, toReal_polarizeMinus_apply_pair, h1, h2]
      have hfac :
          (1 / 2 : ℝ) * ((V 0 z0).toReal * (V 0 z1).toReal + (V 1 z0).toReal * (V 1 z1).toReal) -
            (1 / 2 : ℝ) * ((V 1 z0).toReal * (V 0 z1).toReal + (V 0 z0).toReal * (V 1 z1).toReal) =
          (1 / 2 : ℝ) * (((V 0 z0).toReal - (V 1 z0).toReal) *
            ((V 0 z1).toReal - (V 1 z1).toReal)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [tvPolarParam_def, ← Finset.sum_mul, ← mul_assoc, sq]
  ring

private lemma abs_add_abs_le_two_sub_mul {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) :
    |a0 * b0 - a1 * b1| + |a1 * b0 - a0 * b1| ≤
      (a0 + a1) * |b0 - b1| + (b0 + b1) * |a0 - a1| - |a0 - a1| * |b0 - b1| := by
  have hmain : ∀ {u0 u1 v0 v1 : ℝ}, 0 ≤ u0 → 0 ≤ u1 → 0 ≤ v0 → 0 ≤ v1 →
      u1 ≤ u0 → v1 ≤ v0 →
      |u0 * v0 - u1 * v1| + |u1 * v0 - u0 * v1| ≤
        (u0 + u1) * |v0 - v1| + (v0 + v1) * |u0 - u1| - |u0 - u1| * |v0 - v1| := by
    intro u0 u1 v0 v1 _ hu1 _ hv1 hu hv
    rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg (sub_nonneg.mpr hv),
      abs_of_nonneg (by nlinarith : 0 ≤ u0 * v0 - u1 * v1)]
    rcases le_total (u0 * v1) (u1 * v0) with h2 | h2
    · rw [abs_of_nonneg (sub_nonneg.mpr h2)]; nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h2)]; nlinarith
  rcases le_total a1 a0 with ha | ha <;> rcases le_total b1 b0 with hb | hb
  · exact hmain ha0 ha1 hb0 hb1 ha hb
  · have h := hmain ha0 ha1 hb1 hb0 ha hb
    rwa [abs_sub_comm (a0 * b1) (a1 * b0), abs_sub_comm (a1 * b1) (a0 * b0),
      add_comm |a1 * b0 - a0 * b1|, add_comm b1 b0, abs_sub_comm b1 b0] at h
  · have h := hmain ha1 ha0 hb0 hb1 ha hb
    rwa [add_comm |a1 * b0 - a0 * b1|, add_comm a1 a0, abs_sub_comm a1 a0] at h
  · have h := hmain ha1 ha0 hb1 hb0 ha hb
    rwa [abs_sub_comm (a1 * b1) (a0 * b0), abs_sub_comm (a0 * b1) (a1 * b0),
      add_comm a1 a0, add_comm b1 b0, abs_sub_comm a1 a0, abs_sub_comm b1 b0] at h

/-- **Variational Upper Bound on $V^+$**:
$T(V^+) \le 2 T(V) - T(V)^2$ for every binary-input discrete memoryless channel $V$. -/
theorem tvPolarParam_polarizePlus_le (V : DiscreteChannel (ZMod 2) Z) :
    tvPolarParam (polarizePlus V) ≤ 2 * tvPolarParam V - tvPolarParam V ^ 2 := by
  rw [tvPolarParam_def, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have h00 : (0 : ZMod 2) + 0 = 0 := rfl
  have h01 : (0 : ZMod 2) + 1 = 1 := rfl
  have h10 : (1 : ZMod 2) + 0 = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hrow : ∀ p : Z × Z,
      (∑ u0 : ZMod 2, |(polarizePlus V 0 (p, u0)).toReal - (polarizePlus V 1 (p, u0)).toReal|) ≤
        (1 / 2 : ℝ) *
          (((V 0 p.1).toReal + (V 1 p.1).toReal) * |(V 0 p.2).toReal - (V 1 p.2).toReal| +
            ((V 0 p.2).toReal + (V 1 p.2).toReal) * |(V 0 p.1).toReal - (V 1 p.1).toReal| -
            |(V 0 p.1).toReal - (V 1 p.1).toReal| * |(V 0 p.2).toReal - (V 1 p.2).toReal|) :=
    fun ⟨z0, z1⟩ ↦ by
      rw [huniv, Finset.sum_pair hne, toReal_polarizePlus_apply, toReal_polarizePlus_apply,
        toReal_polarizePlus_apply, toReal_polarizePlus_apply, h00, h01, h10, h11, ← mul_sub,
        ← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (abs_add_abs_le_two_sub_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity)
  have hsum_le :
      (∑ p : Z × Z, ∑ u0 : ZMod 2,
        |(polarizePlus V 0 (p, u0)).toReal - (polarizePlus V 1 (p, u0)).toReal|) ≤
        4 * tvPolarParam V - 2 * tvPolarParam V ^ 2 := by
    refine (Finset.sum_le_sum fun p _ ↦ hrow p).trans_eq ?_
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 :
        (∑ z0 : Z, ∑ z1 : Z,
          ((V 0 z0).toReal + (V 1 z0).toReal) * |(V 0 z1).toReal - (V 1 z1).toReal|) =
          (∑ z0 : Z, ((V 0 z0).toReal + (V 1 z0).toReal)) *
            (∑ z1 : Z, |(V 0 z1).toReal - (V 1 z1).toReal|) :=
      (Finset.sum_mul_sum Finset.univ Finset.univ
        (fun z0 ↦ (V 0 z0).toReal + (V 1 z0).toReal)
        (fun z1 ↦ |(V 0 z1).toReal - (V 1 z1).toReal|)).symm
    have hs2 :
        (∑ z0 : Z, ∑ z1 : Z,
          ((V 0 z1).toReal + (V 1 z1).toReal) * |(V 0 z0).toReal - (V 1 z0).toReal|) =
          (∑ z0 : Z, |(V 0 z0).toReal - (V 1 z0).toReal|) *
            (∑ z1 : Z, ((V 0 z1).toReal + (V 1 z1).toReal)) := by
      simp_rw [mul_comm (((V 0 _).toReal + (V 1 _).toReal)) _]
      exact (Finset.sum_mul_sum Finset.univ Finset.univ
        (fun z0 ↦ |(V 0 z0).toReal - (V 1 z0).toReal|)
        (fun z1 ↦ (V 0 z1).toReal + (V 1 z1).toReal)).symm
    have hs3 :
        (∑ z0 : Z, ∑ z1 : Z,
          |(V 0 z0).toReal - (V 1 z0).toReal| * |(V 0 z1).toReal - (V 1 z1).toReal|) =
          (∑ z0 : Z, |(V 0 z0).toReal - (V 1 z0).toReal|) *
            (∑ z1 : Z, |(V 0 z1).toReal - (V 1 z1).toReal|) :=
      (Finset.sum_mul_sum Finset.univ Finset.univ
        (fun z0 ↦ |(V 0 z0).toReal - (V 1 z0).toReal|)
        (fun z1 ↦ |(V 0 z1).toReal - (V 1 z1).toReal|)).symm
    rw [hs1, hs2, hs3, Finset.sum_add_distrib, PMF.sum_toReal_eq_one (V 0),
      PMF.sum_toReal_eq_one (V 1), tvPolarParam_def]
    ring
  linarith

/-- **Exact Bhattacharyya Squaring Identity on $V^+$**:
$Z(V^+) = Z(V)^2$ for every binary-input discrete memoryless channel $V$. -/
@[simp]
theorem bhattacharyyaCoeff_polarizePlus_eq_sq (V : DiscreteChannel (ZMod 2) Z) :
    bhattacharyyaCoeff (polarizePlus V) 0 1 = bhattacharyyaCoeff V 0 1 ^ 2 := by
  rw [bhattacharyyaCoeff_def, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have h00 : (0 : ZMod 2) + 0 = 0 := rfl
  have h01 : (0 : ZMod 2) + 1 = 1 := rfl
  have h10 : (1 : ZMod 2) + 0 = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hrow : ∀ p : Z × Z,
      (∑ u0 : ZMod 2,
        Real.sqrt ((polarizePlus V 0 (p, u0)).toReal * (polarizePlus V 1 (p, u0)).toReal)) =
        Real.sqrt ((V 0 p.1).toReal * (V 1 p.1).toReal) *
          Real.sqrt ((V 0 p.2).toReal * (V 1 p.2).toReal) :=
    fun ⟨z0, z1⟩ ↦ by
      rw [huniv, Finset.sum_pair hne, toReal_polarizePlus_apply, toReal_polarizePlus_apply,
        toReal_polarizePlus_apply, toReal_polarizePlus_apply, h00, h01, h10, h11]
      have hprod1 :
          (1 / 2 : ℝ) * ((V 0 z0).toReal * (V 0 z1).toReal) *
            ((1 / 2 : ℝ) * ((V 1 z0).toReal * (V 1 z1).toReal)) =
            ((1 / 2 : ℝ) ^ 2) * (((V 0 z0).toReal * (V 1 z0).toReal) *
              ((V 0 z1).toReal * (V 1 z1).toReal)) := by ring
      have hprod2 :
          (1 / 2 : ℝ) * ((V 1 z0).toReal * (V 0 z1).toReal) *
            ((1 / 2 : ℝ) * ((V 0 z0).toReal * (V 1 z1).toReal)) =
            ((1 / 2 : ℝ) ^ 2) * (((V 0 z0).toReal * (V 1 z0).toReal) *
              ((V 0 z1).toReal * (V 1 z1).toReal)) := by ring
      rw [hprod1, hprod2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      ring
  simp_rw [hrow, Fintype.sum_prod_type, ← Finset.sum_mul_sum, bhattacharyyaCoeff_def]
  ring

private lemma sqrt_polarizeMinus_bound {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) :
    Real.sqrt (((1 / 2 : ℝ) * (a0 * b0 + a1 * b1)) * ((1 / 2 : ℝ) * (a1 * b0 + a0 * b1))) ≤
      (1 / 2 : ℝ) *
        (Real.sqrt (a0 * a1) * (b0 + b1) + Real.sqrt (b0 * b1) * (a0 + a1) -
          2 * Real.sqrt (a0 * a1) * Real.sqrt (b0 * b1)) := by
  let u0 := Real.sqrt a0
  let u1 := Real.sqrt a1
  let v0 := Real.sqrt b0
  let v1 := Real.sqrt b1
  have hu0 : u0 ^ 2 = a0 := Real.sq_sqrt ha0
  have hu1 : u1 ^ 2 = a1 := Real.sq_sqrt ha1
  have hv0 : v0 ^ 2 = b0 := Real.sq_sqrt hb0
  have hv1 : v1 ^ 2 = b1 := Real.sq_sqrt hb1
  have hmul_a : Real.sqrt (a0 * a1) = u0 * u1 := Real.sqrt_mul ha0 a1
  have hmul_b : Real.sqrt (b0 * b1) = v0 * v1 := Real.sqrt_mul hb0 b1
  rw [hmul_a, hmul_b, ← hu0, ← hu1, ← hv0, ← hv1]
  have hu0' : 0 ≤ u0 := Real.sqrt_nonneg a0
  have hu1' : 0 ≤ u1 := Real.sqrt_nonneg a1
  have hv0' : 0 ≤ v0 := Real.sqrt_nonneg b0
  have hv1' : 0 ≤ v1 := Real.sqrt_nonneg b1
  have hrhs_nonneg :
      0 ≤ (1 / 2 : ℝ) *
        (u0 * u1 * (v0 ^ 2 + v1 ^ 2) + v0 * v1 * (u0 ^ 2 + u1 ^ 2) -
          2 * (u0 * u1) * (v0 * v1)) := by
    have hrew :
        (1 / 2 : ℝ) *
          (u0 * u1 * (v0 ^ 2 + v1 ^ 2) + v0 * v1 * (u0 ^ 2 + u1 ^ 2) -
            2 * (u0 * u1) * (v0 * v1)) =
        (1 / 2 : ℝ) * (u0 * u1 * (v0 - v1) ^ 2 + v0 * v1 * (u0 ^ 2 + u1 ^ 2)) := by ring
    rw [hrew]
    positivity
  have hsq :
      ((1 / 2 : ℝ) * (u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2)) *
        ((1 / 2 : ℝ) * (u1 ^ 2 * v0 ^ 2 + u0 ^ 2 * v1 ^ 2)) ≤
      ((1 / 2 : ℝ) *
        (u0 * u1 * (v0 ^ 2 + v1 ^ 2) + v0 * v1 * (u0 ^ 2 + u1 ^ 2) -
          2 * (u0 * u1) * (v0 * v1))) ^ 2 := by
    have hdiff :
        ((1 / 2 : ℝ) *
          (u0 * u1 * (v0 ^ 2 + v1 ^ 2) + v0 * v1 * (u0 ^ 2 + u1 ^ 2) -
            2 * (u0 * u1) * (v0 * v1))) ^ 2 -
        ((1 / 2 : ℝ) * (u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2)) *
          ((1 / 2 : ℝ) * (u1 ^ 2 * v0 ^ 2 + u0 ^ 2 * v1 ^ 2)) =
        (1 / 2 : ℝ) * (u0 * u1 * v0 * v1 * (u0 - u1) ^ 2 * (v0 - v1) ^ 2) := by ring
    have hpos : 0 ≤ (1 / 2 : ℝ) * (u0 * u1 * v0 * v1 * (u0 - u1) ^ 2 * (v0 - v1) ^ 2) := by
      positivity
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nonneg)

/-- **Arıkan's Exact Bhattacharyya Upper Bound on $V^-$**:
$Z(V^-) \le 2 Z(V) - Z(V)^2$ for every binary-input discrete memoryless channel $V$. -/
theorem bhattacharyyaCoeff_polarizeMinus_le (V : DiscreteChannel (ZMod 2) Z) :
    bhattacharyyaCoeff (polarizeMinus V) 0 1 ≤
      2 * bhattacharyyaCoeff V 0 1 - bhattacharyyaCoeff V 0 1 ^ 2 := by
  rw [bhattacharyyaCoeff_def, Fintype.sum_prod_type]
  have h1 : (0 : ZMod 2) + 1 = 1 := rfl
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  have hpt : ∀ z0 z1 : Z,
      Real.sqrt ((polarizeMinus V 0 (z0, z1)).toReal * (polarizeMinus V 1 (z0, z1)).toReal) ≤
        (1 / 2 : ℝ) *
          (Real.sqrt ((V 0 z0).toReal * (V 1 z0).toReal) *
              ((V 0 z1).toReal + (V 1 z1).toReal) +
            Real.sqrt ((V 0 z1).toReal * (V 1 z1).toReal) *
              ((V 0 z0).toReal + (V 1 z0).toReal) -
            2 * Real.sqrt ((V 0 z0).toReal * (V 1 z0).toReal) *
              Real.sqrt ((V 0 z1).toReal * (V 1 z1).toReal)) := fun z0 z1 ↦ by
    rw [toReal_polarizeMinus_apply_pair, toReal_polarizeMinus_apply_pair, h1, h2]
    exact sqrt_polarizeMinus_bound ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum fun z0 _ ↦ Finset.sum_le_sum fun z1 _ ↦ hpt z0 z1).trans_eq ?_
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 :
      (∑ z0 : Z, ∑ z1 : Z,
        Real.sqrt ((V 0 z0).toReal * (V 1 z0).toReal) * ((V 0 z1).toReal + (V 1 z1).toReal)) =
        (∑ z0 : Z, Real.sqrt ((V 0 z0).toReal * (V 1 z0).toReal)) *
          (∑ z1 : Z, ((V 0 z1).toReal + (V 1 z1).toReal)) :=
    (Finset.sum_mul_sum Finset.univ Finset.univ
      (fun z0 ↦ Real.sqrt ((V 0 z0).toReal * (V 1 z0).toReal))
      (fun z1 ↦ (V 0 z1).toReal + (V 1 z1).toReal)).symm
  have hs2 :
      (∑ z0 : Z, ∑ z1 : Z,
        Real.sqrt ((V 0 z1).toReal * (V 1 z1).toReal) * ((V 0 z0).toReal + (V 1 z0).toReal)) =
        (∑ z0 : Z, ((V 0 z0).toReal + (V 1 z0).toReal)) *
          (∑ z1 : Z, Real.sqrt ((V 0 z1).toReal * (V 1 z1).toReal)) := by
    simp_rw [mul_comm (Real.sqrt _) _]
    exact (Finset.sum_mul_sum Finset.univ Finset.univ
      (fun z0 ↦ (V 0 z0).toReal + (V 1 z0).toReal)
      (fun z1 ↦ Real.sqrt ((V 0 z1).toReal * (V 1 z1).toReal))).symm
  have hs3 :
      (∑ z0 : Z, ∑ z1 : Z,
        2 * Real.sqrt ((V 0 z0).toReal * (V 1 z0).toReal) *
          Real.sqrt ((V 0 z1).toReal * (V 1 z1).toReal)) =
        2 * ((∑ z0 : Z, Real.sqrt ((V 0 z0).toReal * (V 1 z0).toReal)) *
          (∑ z1 : Z, Real.sqrt ((V 0 z1).toReal * (V 1 z1).toReal))) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hs1, hs2, hs3, Finset.sum_add_distrib, PMF.sum_toReal_eq_one (V 0),
    PMF.sum_toReal_eq_one (V 1), bhattacharyyaCoeff_def]
  ring

/-- **One-Step Bhattacharyya Supermartingale Inequality**: for every binary-input discrete
memoryless channel $V$, $\frac{1}{2}(Z(V^-) + Z(V^+)) \le Z(V)$. -/
theorem bhattacharyyaCoeff_one_step_mean_le (V : DiscreteChannel (ZMod 2) Z) :
    (bhattacharyyaCoeff (polarizeMinus V) 0 1 + bhattacharyyaCoeff (polarizePlus V) 0 1) / 2 ≤
      bhattacharyyaCoeff V 0 1 := by
  linarith [bhattacharyyaCoeff_polarizeMinus_le V, bhattacharyyaCoeff_polarizePlus_eq_sq V]

/-- **Coarse Bhattacharyya Doubling Bound on $V^-$**:
$Z(V^-) \le 2 Z(V)$ for every binary-input discrete memoryless channel $V$. -/
theorem bhattacharyyaCoeff_polarizeMinus_le_two_mul (V : DiscreteChannel (ZMod 2) Z) :
    bhattacharyyaCoeff (polarizeMinus V) 0 1 ≤ 2 * bhattacharyyaCoeff V 0 1 := by
  linarith [bhattacharyyaCoeff_polarizeMinus_le V, sq_nonneg (bhattacharyyaCoeff V 0 1)]

private lemma half_sqrt_contraction_factor {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hcircle : t ^ 2 + z ^ 2 ≤ 1) :
    (Real.sqrt (t * (2 - z)) + Real.sqrt (z * (2 - t))) / 2 ≤ 1999 / 2000 := by
  have h2z : 0 ≤ 2 - z := by linarith
  have h2t : 0 ≤ 2 - t := by linarith
  have hsum_sq : (t + z) ^ 2 ≤ 1 + 2 * (t * z) := by
    calc
      (t + z) ^ 2 = t ^ 2 + z ^ 2 + 2 * (t * z) := by ring
      _ ≤ 1 + 2 * (t * z) := by linarith
  have hsq_goal :
      ((Real.sqrt (t * (2 - z)) + Real.sqrt (z * (2 - t))) / 2) ^ 2 ≤ (1999 / 2000 : ℝ) ^ 2 := by
    by_cases htz : t * z ≤ 1 / 16
    · have hsum_le : t + z ≤ 11 / 10 := by
        have h1 : (t + z) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by linarith
        exact ((Real.sqrt_sq (by positivity : 0 ≤ t + z)).symm.trans_le
          (Real.sqrt_le_sqrt h1)).trans_eq (Real.sqrt_sq (by norm_num))
      have hsqrt_tz : Real.sqrt (t * z) ≤ 1 / 4 := by
        have h1 : Real.sqrt (t * z) ≤ Real.sqrt (1 / 16 : ℝ) := Real.sqrt_le_sqrt htz
        have h2 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          norm_num
        linarith
      have hprod_le :
          Real.sqrt (t * (2 - z)) * Real.sqrt (z * (2 - t)) ≤ 2 * Real.sqrt (t * z) := by
        rw [← Real.sqrt_mul (by positivity)]
        have h4 : t * (2 - z) * (z * (2 - t)) ≤ (2 : ℝ) ^ 2 * (t * z) := by
          have : (2 - z) * (2 - t) ≤ 4 := by nlinarith
          calc
            t * (2 - z) * (z * (2 - t)) = (t * z) * ((2 - z) * (2 - t)) := by ring
            _ ≤ (t * z) * 4 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (2 : ℝ) ^ 2 * (t * z) := by ring
        exact (Real.sqrt_le_sqrt h4).trans_eq
          (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
      have hexp :
          ((Real.sqrt (t * (2 - z)) + Real.sqrt (z * (2 - t))) / 2) ^ 2 =
            (t * (2 - z) + z * (2 - t) +
              2 * (Real.sqrt (t * (2 - z)) * Real.sqrt (z * (2 - t)))) / 4 := by
        rw [div_pow, add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      rw [hexp]
      nlinarith
    · push Not at htz
      have hcs :
          ((Real.sqrt (t * (2 - z)) + Real.sqrt (z * (2 - t))) / 2) ^ 2 ≤ t + z - t * z := by
        have hdiff :
            t + z - t * z - ((Real.sqrt (t * (2 - z)) + Real.sqrt (z * (2 - t))) / 2) ^ 2 =
              ((Real.sqrt (t * (2 - z)) - Real.sqrt (z * (2 - t))) / 2) ^ 2 := by
          rw [div_pow, div_pow, add_sq, sub_sq, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          ring
        linarith [sq_nonneg ((Real.sqrt (t * (2 - z)) - Real.sqrt (z * (2 - t))) / 2)]
      have hsum_bound : (t + z) ^ 2 ≤ (t * z + 999 / 1000) ^ 2 := by
        have : 1 + 2 * (t * z) ≤ (t * z + 999 / 1000) ^ 2 := by nlinarith
        linarith
      have hsum_le : t + z ≤ t * z + 999 / 1000 :=
        ((Real.sqrt_sq (by positivity : 0 ≤ t + z)).symm.trans_le
          (Real.sqrt_le_sqrt hsum_bound)).trans_eq (Real.sqrt_sq (by positivity))
      nlinarith
  exact ((Real.sqrt_sq (by positivity)).symm.trans_le
    (Real.sqrt_le_sqrt hsq_goal)).trans_eq (Real.sqrt_sq (by norm_num))

/-- **One-Step Geometric Potential Contraction**: for every binary-input discrete memoryless
channel $V$,
$\frac{1}{2}\bigl(\Psi(V^-) + \Psi(V^+)\bigr) \le \frac{1999}{2000} \Psi(V)$. -/
theorem polarPotential_one_step_contraction (V : DiscreteChannel (ZMod 2) Z) :
    (polarPotential (polarizeMinus V) + polarPotential (polarizePlus V)) / 2 ≤
      (1999 / 2000 : ℝ) * polarPotential V := by
  let t := tvPolarParam V
  let z := bhattacharyyaCoeff V 0 1
  have ht0 : 0 ≤ t := tvPolarParam_nonneg V
  have ht1 : t ≤ 1 := tvPolarParam_le_one V
  have hz0 : 0 ≤ z := bhattacharyyaCoeff_nonneg V 0 1
  have hz1 : z ≤ 1 := bhattacharyyaCoeff_le_one V 0 1
  have hminus : polarPotential (polarizeMinus V) ≤ polarPotential V * Real.sqrt (t * (2 - z)) := by
    rw [polarPotential_def, tvPolarParam_polarizeMinus, polarPotential_def,
      ← Real.sqrt_mul (mul_nonneg ht0 hz0)]
    refine Real.sqrt_le_sqrt ?_
    have hZ := bhattacharyyaCoeff_polarizeMinus_le V
    calc
      t ^ 2 * bhattacharyyaCoeff (polarizeMinus V) 0 1 ≤ t ^ 2 * (2 * z - z ^ 2) :=
        mul_le_mul_of_nonneg_left hZ (sq_nonneg t)
      _ = t * z * (t * (2 - z)) := by ring
  have hplus : polarPotential (polarizePlus V) ≤ polarPotential V * Real.sqrt (z * (2 - t)) := by
    rw [polarPotential_def, bhattacharyyaCoeff_polarizePlus_eq_sq, polarPotential_def,
      ← Real.sqrt_mul (mul_nonneg ht0 hz0)]
    refine Real.sqrt_le_sqrt ?_
    have hT := tvPolarParam_polarizePlus_le V
    calc
      tvPolarParam (polarizePlus V) * z ^ 2 ≤ (2 * t - t ^ 2) * z ^ 2 :=
        mul_le_mul_of_nonneg_right hT (sq_nonneg z)
      _ = t * z * (z * (2 - t)) := by ring
  have hfac := half_sqrt_contraction_factor ht0 ht1 hz0 hz1
    (tvPolarParam_sq_add_bhattacharyyaCoeff_sq_le_one V)
  calc
    (polarPotential (polarizeMinus V) + polarPotential (polarizePlus V)) / 2 ≤
        polarPotential V * ((Real.sqrt (t * (2 - z)) + Real.sqrt (z * (2 - t))) / 2) := by
      linarith
    _ ≤ polarPotential V * (1999 / 2000 : ℝ) :=
      mul_le_mul_of_nonneg_left hfac (polarPotential_nonneg V)
    _ = (1999 / 2000 : ℝ) * polarPotential V := mul_comm _ _

end OneStepPolarization

/-! ### Concrete witness on `BSC(1/4)` -/

section OneStepBSCWitness

/-- Concrete non-trivial witness of one-step channel polarization on `BSC(1/4)` (transported to
input alphabet `ZMod 2`): witnessing $T(V) = 1/2$, $Z(V) = \sqrt{3}/2$, exact squaring
$Z(V^+) = Z(V)^2 = 3/4$, Arıkan's bound $Z(V^-) \le 2 Z(V) - Z(V)^2$, positive potential
$0 < \Psi(V)$, and strict one-step potential contraction
$\frac{1}{2}(\Psi(V^-) + \Psi(V^+)) < \Psi(V)$. -/
theorem exists_binarySymmetricChannel_oneStepPolarization_witness :
    ∃ V : DiscreteChannel (ZMod 2) Bool,
      tvPolarParam V = 1 / 2 ∧
      bhattacharyyaCoeff V 0 1 = Real.sqrt 3 / 2 ∧
      bhattacharyyaCoeff (polarizePlus V) 0 1 = bhattacharyyaCoeff V 0 1 ^ 2 ∧
      bhattacharyyaCoeff (polarizePlus V) 0 1 = 3 / 4 ∧
      bhattacharyyaCoeff (polarizeMinus V) 0 1 ≤
        2 * bhattacharyyaCoeff V 0 1 - bhattacharyyaCoeff V 0 1 ^ 2 ∧
      0 < polarPotential V ∧
      (polarPotential (polarizeMinus V) + polarPotential (polarizePlus V)) / 2 <
        polarPotential V := by
  let e : ZMod 2 ≃ Bool :=
    { toFun := fun b ↦ b.val == 1
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun b ↦ by fin_cases b <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  let W := binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let V : DiscreteChannel (ZMod 2) Bool := fun b ↦ W (e b)
  have hT : tvPolarParam V = 1 / 2 := by
    rw [tvPolarParam_def, Fintype.sum_bool]
    change (1 / 2 : ℝ) *
      (|(W false true).toReal - (W true true).toReal| +
        |(W false false).toReal - (W true false).toReal|) = 1 / 2
    dsimp only [W]
    simp_rw [toReal_binarySymmetricChannel_apply]
    norm_num
  have hZ : bhattacharyyaCoeff V 0 1 = Real.sqrt 3 / 2 := by
    change bhattacharyyaCoeff W false true = Real.sqrt 3 / 2
    rw [bhattacharyyaCoeff_binarySymmetricChannel]
    rw [show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 4 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hZplus : bhattacharyyaCoeff (polarizePlus V) 0 1 = bhattacharyyaCoeff V 0 1 ^ 2 :=
    bhattacharyyaCoeff_polarizePlus_eq_sq V
  have hZplus_val : bhattacharyyaCoeff (polarizePlus V) 0 1 = 3 / 4 := by
    rw [hZplus, hZ, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hPsi_pos : 0 < polarPotential V := by
    rw [polarPotential_def, hT, hZ]
    exact Real.sqrt_pos.mpr (by positivity)
  have hstrict :
      (polarPotential (polarizeMinus V) + polarPotential (polarizePlus V)) / 2 <
        polarPotential V := by
    linarith [polarPotential_one_step_contraction V]
  exact ⟨V, hT, hZ, hZplus, hZplus_val, bhattacharyyaCoeff_polarizeMinus_le V, hPsi_pos, hstrict⟩

end OneStepBSCWitness

end InformationTheory
