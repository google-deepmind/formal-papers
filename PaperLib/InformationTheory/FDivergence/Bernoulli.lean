module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Binary and Bernoulli $f$-Divergences

This module develops scalar binary Csiszár / Ali–Silvey $f$-divergences
`InformationTheory.binaryFDiv` on `unitInterval`, establishing boundary and symmetry identities,
bridges to `InformationTheory.binaryKL` and `InformationTheory.chiSqDiv`, Markov-kernel
monotonicity, lower semicontinuity, and closedness of sublevel sets, closed sublevel interval
endpoints `InformationTheory.binaryFDivSublevelInf` and `InformationTheory.binaryFDivSublevelSup`,
threshold divergence `InformationTheory.thresholdFDiv` and one-sided inversion, binary Pinsker
sublevel bounds, and closed-form Pearson $\chi^2$ sublevel endpoint formulas.

## Main declarations

* `InformationTheory.binaryFDiv`, `InformationTheory.binaryFDiv_def`,
  `InformationTheory.binaryFDiv_self`, `InformationTheory.binaryFDiv_symm`,
  `InformationTheory.binaryFDiv_zero_right`, `InformationTheory.binaryFDiv_one_right`,
  `InformationTheory.binaryFDiv_mul_log`, `InformationTheory.binaryFDiv_sub_one_sq`,
  `InformationTheory.binaryFDiv_sub_one_sq_of_pos_of_lt_one`,
  `InformationTheory.binaryFDiv_of_pos_of_lt_one`: binary $f$-divergence on `unitInterval`,
  symmetry, boundary evaluations, interior decomposition, and KL / $\chi^2$ specializations.
* `InformationTheory.binaryFDiv_le_of_le_of_le`, `InformationTheory.binaryFDiv_le_of_le_of_le'`,
  `InformationTheory.monotoneOn_binaryFDiv_Ici`, `InformationTheory.antitoneOn_binaryFDiv_Iic`:
  Bernoulli monotonicity on `[q, 1]` and antitonicity on `[0, q]`.
* `InformationTheory.lowerSemicontinuous_binaryFDiv`,
  `InformationTheory.isClosed_binaryFDiv_sublevel`, `InformationTheory.binaryFDivSublevelInf`,
  `InformationTheory.binaryFDivSublevelSup`, `InformationTheory.binaryFDivSublevelInf_def`,
  `InformationTheory.binaryFDivSublevelSup_def`, `InformationTheory.binaryFDivSublevelInf_mem_Icc`,
  `InformationTheory.binaryFDivSublevelSup_mem_Icc`,
  `InformationTheory.binaryFDivSublevelInf_le_self`,
  `InformationTheory.self_le_binaryFDivSublevelSup`,
  `InformationTheory.binaryFDivSublevelInf_le_of_le`,
  `InformationTheory.le_binaryFDivSublevelSup_of_le`,
  `InformationTheory.binaryFDiv_binaryFDivSublevelInf_le`,
  `InformationTheory.binaryFDiv_binaryFDivSublevelSup_le`,
  `InformationTheory.mem_Icc_binaryFDivSublevel_iff`: lower semicontinuity and exact closed
  sublevel interval characterization.
* `InformationTheory.thresholdFDiv`, `InformationTheory.thresholdFDiv_def`,
  `InformationTheory.thresholdFDiv_of_le`, `InformationTheory.thresholdFDiv_of_gt`,
  `InformationTheory.le_of_binaryFDiv_le_of_lt_thresholdFDiv`: threshold divergence and one-sided
  inversion.
* `InformationTheory.abs_sub_le_sqrt_of_binaryFDiv_mul_log_le`,
  `InformationTheory.sub_sqrt_le_binaryFDivSublevelInf_mul_log`: binary Pinsker sublevel bounds.
* `InformationTheory.binaryFDivSublevelInf_sub_one_sq_quarter_half`,
  `InformationTheory.binaryFDivSublevelSup_sub_one_sq_quarter_half`: closed-form Pearson $\chi^2$
  sublevel endpoint witnesses.

## References

* Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund, *Generalizing the Fano inequality
  further*, arXiv:2601.12027 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### Binary $f$-divergence on `unitInterval` -/

section BinaryFDiv

/-- The binary $f$-divergence between parameters `p, q : unitInterval`, defined as the Csiszár
$f$-divergence `fDiv f` between the corresponding Bernoulli measures on `Bool`. -/
noncomputable def binaryFDiv (f : ℝ → ℝ) (p q : unitInterval) : ℝ≥0∞ :=
  fDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q)

/-- Definitional unfolding of `binaryFDiv` in terms of `fDiv` and `bernoulliMeasure`. -/
theorem binaryFDiv_def (f : ℝ → ℝ) (p q : unitInterval) :
    binaryFDiv f p q =
      fDiv f (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by rfl

private lemma bernoulliMeasure_true_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulliMeasure_true_singleton (p : unitInterval) :
    bernoulliMeasure true false p {true} = (unitInterval.toNNReal p : ℝ≥0∞) :=
  bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_singleton (p : unitInterval) :
    bernoulliMeasure true false p {false} =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) :=
  bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulliMeasure_map_not (p : unitInterval) :
    (bernoulliMeasure true false p).map not =
      bernoulliMeasure true false (unitInterval.symm p) := by
  rw [map_bernoulliMeasure true false not p]
  simp only [Bool.not_true, Bool.not_false, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

private lemma bernoulliMeasure_singleton_ne_zero {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (x : Bool) :
    bernoulliMeasure true false q {x} ≠ 0 := by
  cases x
  · rw [bernoulliMeasure_false_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
    change (1 - (q : ℝ)) ≠ 0; linarith
  · rw [bernoulliMeasure_true_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
    exact hq0.ne'

private lemma rnDeriv_bernoulliMeasure_toReal (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (x : Bool) :
    ((bernoulliMeasure true false p).rnDeriv (bernoulliMeasure true false q) x).toReal =
      (bernoulliMeasure true false p).real {x} / (bernoulliMeasure true false q).real {x} := by
  rw [Measure.rnDeriv_eq_measure_singleton_div (bernoulliMeasure_singleton_ne_zero hq0 hq1 x)
    (measure_ne_top (bernoulliMeasure true false q) _), ENNReal.toReal_div]
  rfl

/-- The binary $f$-divergence from any parameter `p` to itself vanishes when `f 1 = 0`. -/
@[simp, grind =]
theorem binaryFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (p : unitInterval) :
    binaryFDiv f p p = 0 := by
  rw [binaryFDiv_def, fDiv_self hf1]

/-- Reflection symmetry of binary $f$-divergence under `p ↦ 1 - p` when `f` is convex on `(0, ∞)`
with `f 1 = 0`. -/
theorem binaryFDiv_symm {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p q : unitInterval) :
    binaryFDiv f (unitInterval.symm p) (unitInterval.symm q) = binaryFDiv f p q := by
  have hnot : Measurable (not : Bool → Bool) := fun _ _ ↦ trivial
  have hle (a b : unitInterval) :
      binaryFDiv f (unitInterval.symm a) (unitInterval.symm b) ≤ binaryFDiv f a b := by
    rw [binaryFDiv_def, binaryFDiv_def, ← bernoulliMeasure_map_not a,
      ← bernoulliMeasure_map_not b]
    exact fDiv_map_le hf hf1 _ _ hnot
  refine le_antisymm (hle p q) ?_
  simpa only [unitInterval.symm_symm] using hle (unitInterval.symm p) (unitInterval.symm q)

/-- Boundary evaluation of `binaryFDiv f p 0` when `f 1 = 0`: zero at `p = 0` and `∞` for
`p ≠ 0`. -/
theorem binaryFDiv_zero_right {f : ℝ → ℝ} (hf1 : f 1 = 0) (p : unitInterval) :
    binaryFDiv f p 0 = if p = 0 then 0 else ∞ := by
  split_ifs with hp
  · subst hp; exact binaryFDiv_self hf1 0
  · rw [binaryFDiv_def]
    refine fDiv_of_not_ac f fun hac ↦ ?_
    have hp0 : bernoulliMeasure true false p {true} = 0 := hac (by simp)
    rw [bernoulliMeasure_true_singleton, ENNReal.coe_eq_zero] at hp0
    exact hp (Subtype.ext (congrArg NNReal.toReal hp0))

/-- Boundary evaluation of `binaryFDiv f p 1` when `f` is convex on `(0, ∞)` with `f 1 = 0`: zero
at `p = 1` and `∞` for `p ≠ 1`. -/
theorem binaryFDiv_one_right {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (p : unitInterval) :
    binaryFDiv f p 1 = if p = 1 then 0 else ∞ := by
  rw [← binaryFDiv_symm hf hf1 p 1, unitInterval.symm_one, binaryFDiv_zero_right hf1]
  simp [unitInterval.symm_eq_zero]

/-- Interior decomposition of `binaryFDiv f p q` for `0 < q < 1` in terms of `fDivIntegrand`. -/
theorem binaryFDiv_of_pos_of_lt_one (f : ℝ → ℝ) (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryFDiv f p q =
      (unitInterval.toNNReal q : ℝ≥0∞) * fDivIntegrand f ((p : ℝ) / q) +
        (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) *
          fDivIntegrand f ((1 - (p : ℝ)) / (1 - q)) := by
  have hac : bernoulliMeasure true false p ≪ bernoulliMeasure true false q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      (bernoulliMeasure_singleton_ne_zero hq0 hq1)
  rw [binaryFDiv_def, fDiv_of_ac f hac, lintegral_fintype, Fintype.sum_bool,
    rnDeriv_bernoulliMeasure_toReal p hq0 hq1 true,
    rnDeriv_bernoulliMeasure_toReal p hq0 hq1 false,
    bernoulliMeasure_true_real_singleton, bernoulliMeasure_false_real_singleton,
    bernoulliMeasure_true_real_singleton, bernoulliMeasure_false_real_singleton,
    bernoulliMeasure_true_singleton, bernoulliMeasure_false_singleton,
    mul_comm (fDivIntegrand f _), mul_comm (fDivIntegrand f _)]

/-- **Kullback–Leibler specialization**: `binaryFDiv (fun t ↦ t * Real.log t) p q` coincides
unconditionally with `binaryKL p q`. -/
@[simp, grind =]
theorem binaryFDiv_mul_log (p q : unitInterval) :
    binaryFDiv (fun t ↦ t * Real.log t) p q = binaryKL p q := by
  rw [binaryFDiv_def, fDiv_mul_log, binaryKL_def]

/-- **Pearson `χ²` specialization**: `binaryFDiv (fun t ↦ (t - 1) ^ 2) p q` coincides
unconditionally with `chiSqDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)`. -/
theorem binaryFDiv_sub_one_sq (p q : unitInterval) :
    binaryFDiv (fun t ↦ (t - 1) ^ 2) p q =
      chiSqDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by
  rw [binaryFDiv_def, fDiv_sub_one_sq]

/-- Closed-form Pearson `χ²` binary $f$-divergence for `0 < q < 1`:
`binaryFDiv (fun t ↦ (t - 1) ^ 2) p q = ENNReal.ofReal (((p : ℝ) - q) ^ 2 / (q * (1 - q)))`. -/
theorem binaryFDiv_sub_one_sq_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryFDiv (fun t ↦ (t - 1) ^ 2) p q =
      ENNReal.ofReal (((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q))) := by
  set μ := bernoulliMeasure true false p
  set ν := bernoulliMeasure true false q
  have hac : μ ≪ ν :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      (bernoulliMeasure_singleton_ne_zero hq0 hq1)
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hcont : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := by fun_prop
  rw [binaryFDiv_def, fDiv_eq_lintegral_of_nonneg hcvx (by simp) (fun _ _ ↦ sq_nonneg _)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hac,
    lintegral_fintype, Fintype.sum_bool,
    rnDeriv_bernoulliMeasure_toReal p hq0 hq1 true,
    rnDeriv_bernoulliMeasure_toReal p hq0 hq1 false,
    bernoulliMeasure_true_real_singleton, bernoulliMeasure_false_real_singleton,
    bernoulliMeasure_true_real_singleton, bernoulliMeasure_false_real_singleton]
  have hq1_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hνt : ν {true} = ENNReal.ofReal (q : ℝ) := by
    rw [bernoulliMeasure_true_singleton, ENNReal.ofReal_eq_coe_nnreal hq0.le]
    rfl
  have hνf : ν {false} = ENNReal.ofReal (1 - (q : ℝ)) := by
    rw [bernoulliMeasure_false_singleton, ENNReal.ofReal_eq_coe_nnreal hq1_pos.le]
    rfl
  rw [hνt, hνf, mul_comm _ (ENNReal.ofReal (q : ℝ)),
    mul_comm _ (ENNReal.ofReal (1 - (q : ℝ))), ← ENNReal.ofReal_mul hq0.le,
    ← ENNReal.ofReal_mul hq1_pos.le, ← ENNReal.ofReal_add (mul_nonneg hq0.le (sq_nonneg _))
      (mul_nonneg hq1_pos.le (sq_nonneg _))]
  congr 1
  field_simp [hq0.ne', hq1_pos.ne']
  ring

end BinaryFDiv

/-! ### Bernoulli monotonicity -/

section Monotonicity

private lemma boolKernel_bernoulliMeasure_comp (a₀ a₁ r y : unitInterval)
    (hy : (y : ℝ) = (r : ℝ) * (a₁ : ℝ) + (1 - (r : ℝ)) * (a₀ : ℝ)) :
    Kernel.boolKernel (bernoulliMeasure true false a₀) (bernoulliMeasure true false a₁) ∘ₘ
        bernoulliMeasure true false r =
      bernoulliMeasure true false y := by
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_ <;> intro s hs htrue hfalse
  · rw [boolKernel_comp_measure]
    simp only [add_apply, smul_apply, smul_eq_mul,
      bernoulliMeasure_apply_of_mem_of_mem _ hs htrue hfalse, mul_one,
      bernoulliMeasure_true_singleton, bernoulliMeasure_false_singleton, ← ENNReal.coe_add,
      unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]
  · rw [boolKernel_comp_measure]
    simp only [add_apply, smul_apply, smul_eq_mul,
      bernoulliMeasure_apply_of_mem_of_notMem _ hs htrue hfalse,
      bernoulliMeasure_true_singleton, bernoulliMeasure_false_singleton,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
    ext
    simpa [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] using hy.symm
  · rw [boolKernel_comp_measure]
    simp only [add_apply, smul_apply, smul_eq_mul,
      bernoulliMeasure_apply_of_notMem_of_mem _ hs htrue hfalse,
      bernoulliMeasure_true_singleton, bernoulliMeasure_false_singleton,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj]
    ext
    push_cast
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    linarith
  · rw [boolKernel_comp_measure]
    simp [bernoulliMeasure_apply_of_notMem_of_notMem _ hs htrue hfalse]

/-- **Bernoulli monotonicity on `[q, 1]`**: for `f` convex on `(0, ∞)` with `f 1 = 0`, if
`q ≤ p₁ ≤ p₂`, then `binaryFDiv f p₁ q ≤ binaryFDiv f p₂ q`. -/
theorem binaryFDiv_le_of_le_of_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p₁ p₂ q : unitInterval} (hq : q ≤ p₁) (hp : p₁ ≤ p₂) :
    binaryFDiv f p₁ q ≤ binaryFDiv f p₂ q := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · exact le_rfl
  have hq_le : (q : ℝ) ≤ (p₁ : ℝ) := hq
  have hp_lt' : (p₁ : ℝ) < (p₂ : ℝ) := hp_lt
  have hden : 0 < (p₂ : ℝ) - (q : ℝ) := sub_pos.mpr (hq_le.trans_lt hp_lt')
  let θ : ℝ := ((p₁ : ℝ) - q) / ((p₂ : ℝ) - q)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hq_le) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hp_lt'.le (q : ℝ))
  have ha₀_mem : (1 - θ) * (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr hθ1) q.property.1,
      (mul_le_of_le_one_right (sub_nonneg.mpr hθ1) q.property.2).trans (sub_le_self 1 hθ0)⟩
  have ha₁_mem : (1 - θ) * (q : ℝ) + θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) q.property.1) hθ0,
      by nlinarith [q.property.2]⟩
  let a₀ : unitInterval := ⟨(1 - θ) * (q : ℝ), ha₀_mem⟩
  let a₁ : unitInterval := ⟨(1 - θ) * (q : ℝ) + θ, ha₁_mem⟩
  let κ : Kernel Bool Bool :=
    Kernel.boolKernel (bernoulliMeasure true false a₀) (bernoulliMeasure true false a₁)
  have hκq : κ ∘ₘ bernoulliMeasure true false q = bernoulliMeasure true false q := by
    refine boolKernel_bernoulliMeasure_comp a₀ a₁ q q ?_
    dsimp [a₀, a₁]; ring
  have hκp₂ : κ ∘ₘ bernoulliMeasure true false p₂ = bernoulliMeasure true false p₁ := by
    refine boolKernel_bernoulliMeasure_comp a₀ a₁ p₂ p₁ ?_
    dsimp [a₀, a₁, θ]
    field_simp [hden.ne']
    ring
  rw [binaryFDiv_def, binaryFDiv_def]
  conv_lhs => rw [← hκp₂, ← hκq]
  exact fDiv_comp_right_le hf hf1 (bernoulliMeasure true false p₂) (bernoulliMeasure true false q) κ

/-- **Bernoulli antitonicity on `[0, q]`**: for `f` convex on `(0, ∞)` with `f 1 = 0`, if
`p₁ ≤ p₂ ≤ q`, then `binaryFDiv f p₂ q ≤ binaryFDiv f p₁ q`. -/
theorem binaryFDiv_le_of_le_of_le' {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {p₁ p₂ q : unitInterval} (hp : p₁ ≤ p₂) (hq : p₂ ≤ q) :
    binaryFDiv f p₂ q ≤ binaryFDiv f p₁ q := by
  rw [← binaryFDiv_symm hf hf1 p₂ q, ← binaryFDiv_symm hf hf1 p₁ q]
  exact binaryFDiv_le_of_le_of_le hf hf1 (unitInterval.symm_le_symm.mpr hq)
    (unitInterval.symm_le_symm.mpr hp)

/-- For `f` convex on `(0, ∞)` with `f 1 = 0` and fixed `q : unitInterval`, `p ↦ binaryFDiv f p q`
is monotone on `Set.Ici q`. -/
theorem monotoneOn_binaryFDiv_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (q : unitInterval) :
    MonotoneOn (fun p ↦ binaryFDiv f p q) (Set.Ici q) :=
  fun _ hp₁ _ _ hp ↦ binaryFDiv_le_of_le_of_le hf hf1 hp₁ hp

/-- For `f` convex on `(0, ∞)` with `f 1 = 0` and fixed `q : unitInterval`, `p ↦ binaryFDiv f p q`
is antitone on `Set.Iic q`. -/
theorem antitoneOn_binaryFDiv_Iic {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (q : unitInterval) :
    AntitoneOn (fun p ↦ binaryFDiv f p q) (Set.Iic q) :=
  fun _ _ _ hp₂ hp ↦ binaryFDiv_le_of_le_of_le' hf hf1 hp hp₂

end Monotonicity

/-! ### Lower semicontinuity and closed sublevel intervals -/

section Sublevel

private lemma lowerSemicontinuous_ite_eq_zero_top (p₀ : unitInterval) :
    LowerSemicontinuous (fun p : unitInterval ↦ if p = p₀ then (0 : ℝ≥0∞) else ∞) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  change IsClosed {p : unitInterval | (if p = p₀ then (0 : ℝ≥0∞) else ∞) ≤ y}
  rcases eq_or_ne y ⊤ with rfl | hy
  · have huniv : {p : unitInterval | (if p = p₀ then (0 : ℝ≥0∞) else ∞) ≤ ⊤} = Set.univ := by
      ext p; simp
    rw [huniv]
    exact isClosed_univ
  · have hsing : {p : unitInterval | (if p = p₀ then (0 : ℝ≥0∞) else ∞) ≤ y} = {p₀} := by
      ext p
      by_cases hp : p = p₀
      · simp [hp]
      · simp [hp, hy]
    rw [hsing]
    exact isClosed_singleton

private lemma lowerSemicontinuous_comp_Ici {α : Type*} [TopologicalSpace α]
    {h : ℝ → ℝ≥0∞} (hh : LowerSemicontinuousOn h (Set.Ici 0))
    {g : α → ℝ} (hg : Continuous g) (hg0 : ∀ a, 0 ≤ g a) :
    LowerSemicontinuous (fun a ↦ h (g a)) := by
  intro a y hy
  exact (hh (g a) (hg0 a) y hy).filter_mono
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg.continuousAt.tendsto
      (Eventually.of_forall hg0))

/-- For `f` convex on `(0, ∞)` with `f 1 = 0` and fixed `q : unitInterval`, `p ↦ binaryFDiv f p q`
is lower semicontinuous on `unitInterval`. -/
theorem lowerSemicontinuous_binaryFDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (q : unitInterval) :
    LowerSemicontinuous (fun p ↦ binaryFDiv f p q) := by
  by_cases hq0 : q = 0
  · subst hq0
    simpa only [binaryFDiv_zero_right hf1] using lowerSemicontinuous_ite_eq_zero_top 0
  by_cases hq1 : q = 1
  · subst hq1
    simpa only [binaryFDiv_one_right hf hf1] using lowerSemicontinuous_ite_eq_zero_top 1
  have hq0' : 0 < (q : ℝ) := lt_of_le_of_ne q.property.1 (Subtype.coe_ne_coe.mpr hq0).symm
  have hq1' : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2 (Subtype.coe_ne_coe.mpr hq1)
  have hlsc_int : LowerSemicontinuousOn (fDivIntegrand f) (Set.Ici 0) := by
    rw [show fDivIntegrand f = fDivShifted f (fDivSubgrad f) from funext (fDivIntegrand_def f)]
    exact lowerSemicontinuousOn_fDivShifted hf hf1 (fun _ ht ↦ fDivSubgrad_spec hf hf1 ht)
  have hlsc₁ : LowerSemicontinuous (fun p : unitInterval ↦ fDivIntegrand f ((p : ℝ) / q)) :=
    lowerSemicontinuous_comp_Ici hlsc_int (continuous_subtypeVal.div_const _)
      (fun p ↦ div_nonneg p.property.1 hq0'.le)
  have hlsc₂ :
      LowerSemicontinuous (fun p : unitInterval ↦ fDivIntegrand f ((1 - (p : ℝ)) / (1 - q))) :=
    lowerSemicontinuous_comp_Ici hlsc_int
      ((continuous_const.sub continuous_subtypeVal).div_const _)
      (fun p ↦ div_nonneg (sub_nonneg.mpr p.property.2) (sub_pos.mpr hq1').le)
  have hmul₁ : LowerSemicontinuous
      (fun p : unitInterval ↦ (unitInterval.toNNReal q : ℝ≥0∞) * fDivIntegrand f ((p : ℝ) / q)) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous hlsc₁
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h bot_le)
  have hmul₂ : LowerSemicontinuous
      (fun p : unitInterval ↦
        (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) *
          fDivIntegrand f ((1 - (p : ℝ)) / (1 - q))) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous hlsc₂
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h bot_le)
  have hfn : (fun p : unitInterval ↦ binaryFDiv f p q) =
      fun p : unitInterval ↦
        (unitInterval.toNNReal q : ℝ≥0∞) * fDivIntegrand f ((p : ℝ) / q) +
          (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) *
            fDivIntegrand f ((1 - (p : ℝ)) / (1 - q)) :=
    funext fun p ↦ binaryFDiv_of_pos_of_lt_one f p hq0' hq1'
  rw [hfn]
  exact hmul₁.add hmul₂

/-- Sublevel sets `{p : unitInterval | binaryFDiv f p q ≤ B}` are closed for `f` convex on
`(0, ∞)` with `f 1 = 0`. -/
theorem isClosed_binaryFDiv_sublevel {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (B : ℝ≥0∞) (q : unitInterval) :
    IsClosed {p : unitInterval | binaryFDiv f p q ≤ B} :=
  (lowerSemicontinuous_binaryFDiv hf hf1 q).isClosed_preimage B

/-- Lower endpoint of the `B`-sublevel interval of `p ↦ binaryFDiv f p q` in `[0, 1]`. -/
noncomputable def binaryFDivSublevelInf (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) : ℝ :=
  sInf {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B}

/-- Upper endpoint of the `B`-sublevel interval of `p ↦ binaryFDiv f p q` in `[0, 1]`. -/
noncomputable def binaryFDivSublevelSup (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) : ℝ :=
  sSup {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B}

/-- Definitional unfolding of `binaryFDivSublevelInf`. -/
theorem binaryFDivSublevelInf_def (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    binaryFDivSublevelInf f B q =
      sInf {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B} := by rfl

/-- Definitional unfolding of `binaryFDivSublevelSup`. -/
theorem binaryFDivSublevelSup_def (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    binaryFDivSublevelSup f B q =
      sSup {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B} := by rfl

private lemma mem_Icc_of_mem_sublevel {f : ℝ → ℝ} {B : ℝ≥0∞} {q : unitInterval} {a : ℝ}
    (ha : a ∈ {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B}) :
    a ∈ Set.Icc (0 : ℝ) 1 :=
  ha.1

/-- The sublevel infimum `binaryFDivSublevelInf f B q` always lies in `[0, 1]`. -/
theorem binaryFDivSublevelInf_mem_Icc (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    binaryFDivSublevelInf f B q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryFDivSublevelInf_def]
  set S : Set ℝ := {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B}
  rcases S.eq_empty_or_nonempty with hS | ⟨a₀, ha₀⟩
  · simp [hS]
  · refine ⟨le_csInf ⟨a₀, ha₀⟩ fun a ha ↦ (mem_Icc_of_mem_sublevel ha).1, ?_⟩
    exact (csInf_le ⟨0, fun a ha ↦ (mem_Icc_of_mem_sublevel ha).1⟩ ha₀).trans
      (mem_Icc_of_mem_sublevel ha₀).2

/-- The sublevel supremum `binaryFDivSublevelSup f B q` always lies in `[0, 1]`. -/
theorem binaryFDivSublevelSup_mem_Icc (f : ℝ → ℝ) (B : ℝ≥0∞) (q : unitInterval) :
    binaryFDivSublevelSup f B q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryFDivSublevelSup_def]
  set S : Set ℝ := {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B}
  rcases S.eq_empty_or_nonempty with hS | ⟨a₀, ha₀⟩
  · simp [hS]
  · exact ⟨(mem_Icc_of_mem_sublevel ha₀).1.trans
        (le_csSup ⟨1, fun a ha ↦ (mem_Icc_of_mem_sublevel ha).2⟩ ha₀),
      csSup_le ⟨a₀, ha₀⟩ fun a ha ↦ (mem_Icc_of_mem_sublevel ha).2⟩

/-- Any parameter `p` satisfying `binaryFDiv f p q ≤ B` bounds `binaryFDivSublevelInf f B q` from
above. -/
theorem binaryFDivSublevelInf_le_of_le (f : ℝ → ℝ) (B : ℝ≥0∞) {p q : unitInterval}
    (hp : binaryFDiv f p q ≤ B) :
    binaryFDivSublevelInf f B q ≤ (p : ℝ) := by
  rw [binaryFDivSublevelInf_def]
  exact csInf_le ⟨0, fun a ha ↦ (mem_Icc_of_mem_sublevel ha).1⟩ ⟨p.property, hp⟩

/-- Any parameter `p` satisfying `binaryFDiv f p q ≤ B` bounds `binaryFDivSublevelSup f B q` from
below. -/
theorem le_binaryFDivSublevelSup_of_le (f : ℝ → ℝ) (B : ℝ≥0∞) {p q : unitInterval}
    (hp : binaryFDiv f p q ≤ B) :
    (p : ℝ) ≤ binaryFDivSublevelSup f B q := by
  rw [binaryFDivSublevelSup_def]
  exact le_csSup ⟨1, fun a ha ↦ (mem_Icc_of_mem_sublevel ha).2⟩ ⟨p.property, hp⟩

/-- When `f 1 = 0`, `binaryFDivSublevelInf f B q ≤ q`. -/
theorem binaryFDivSublevelInf_le_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞)
    (q : unitInterval) :
    binaryFDivSublevelInf f B q ≤ (q : ℝ) :=
  binaryFDivSublevelInf_le_of_le f B (by simp [hf1])

/-- When `f 1 = 0`, `q ≤ binaryFDivSublevelSup f B q`. -/
theorem self_le_binaryFDivSublevelSup {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞)
    (q : unitInterval) :
    (q : ℝ) ≤ binaryFDivSublevelSup f B q :=
  le_binaryFDivSublevelSup_of_le f B (by simp [hf1])

private lemma isClosed_sublevel_image {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (B : ℝ≥0∞) (q : unitInterval) :
    IsClosed {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B} := by
  have himg : {a : ℝ | ∃ ha : a ∈ Set.Icc (0 : ℝ) 1, binaryFDiv f ⟨a, ha⟩ q ≤ B} =
      Subtype.val '' {p : unitInterval | binaryFDiv f p q ≤ B} := by
    ext a
    refine ⟨fun ⟨ha, hle⟩ ↦ ⟨⟨a, ha⟩, hle, rfl⟩, fun ⟨p, hle, hp⟩ ↦ ?_⟩
    subst hp
    exact ⟨p.property, hle⟩
  rw [himg]
  exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
    (isClosed_binaryFDiv_sublevel hf hf1 B q)

/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, the sublevel infimum attains the divergence bound
`B`. -/
theorem binaryFDiv_binaryFDivSublevelInf_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (B : ℝ≥0∞) (q : unitInterval) :
    binaryFDiv f ⟨binaryFDivSublevelInf f B q, binaryFDivSublevelInf_mem_Icc f B q⟩ q ≤ B := by
  obtain ⟨_, hle⟩ := (isClosed_sublevel_image hf hf1 B q).csInf_mem
    ⟨(q : ℝ), q.property, by simp [hf1]⟩ ⟨0, fun a ha ↦ (mem_Icc_of_mem_sublevel ha).1⟩
  exact hle

/-- For `f` convex on `(0, ∞)` with `f 1 = 0`, the sublevel supremum attains the divergence bound
`B`. -/
theorem binaryFDiv_binaryFDivSublevelSup_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (B : ℝ≥0∞) (q : unitInterval) :
    binaryFDiv f ⟨binaryFDivSublevelSup f B q, binaryFDivSublevelSup_mem_Icc f B q⟩ q ≤ B := by
  obtain ⟨_, hle⟩ := (isClosed_sublevel_image hf hf1 B q).csSup_mem
    ⟨(q : ℝ), q.property, by simp [hf1]⟩ ⟨1, fun a ha ↦ (mem_Icc_of_mem_sublevel ha).2⟩
  exact hle

/-- **Closed sublevel interval characterization**: for `f` convex on `(0, ∞)` with `f 1 = 0`,
`binaryFDiv f p q ≤ B` if and only if `(p : ℝ)` lies in the closed interval
`[binaryFDivSublevelInf f B q, binaryFDivSublevelSup f B q]`. -/
theorem mem_Icc_binaryFDivSublevel_iff {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (B : ℝ≥0∞) (p q : unitInterval) :
    (p : ℝ) ∈ Set.Icc (binaryFDivSublevelInf f B q) (binaryFDivSublevelSup f B q) ↔
      binaryFDiv f p q ≤ B := by
  refine ⟨fun ⟨hinf, hsup⟩ ↦ ?_, fun hp ↦
    ⟨binaryFDivSublevelInf_le_of_le f B hp, le_binaryFDivSublevelSup_of_le f B hp⟩⟩
  rcases le_total p q with hpq | hqp
  · exact (binaryFDiv_le_of_le_of_le' hf hf1 hinf hpq).trans
      (binaryFDiv_binaryFDivSublevelInf_le hf hf1 B q)
  · exact (binaryFDiv_le_of_le_of_le hf hf1 hqp hsup).trans
      (binaryFDiv_binaryFDivSublevelSup_le hf hf1 B q)

end Sublevel

/-! ### Threshold divergence and one-sided inversion -/

section Threshold

/-- One-sided threshold binary $f$-divergence `thresholdFDiv f θ p`, equal to `binaryFDiv f θ p`
when `p ≤ θ` and `0` otherwise. -/
noncomputable def thresholdFDiv (f : ℝ → ℝ) (θ p : unitInterval) : ℝ≥0∞ :=
  if p ≤ θ then binaryFDiv f θ p else 0

/-- Definitional unfolding of `thresholdFDiv`. -/
theorem thresholdFDiv_def (f : ℝ → ℝ) (θ p : unitInterval) :
    thresholdFDiv f θ p = if p ≤ θ then binaryFDiv f θ p else 0 := by rfl

/-- Evaluation of `thresholdFDiv f θ p` when `p ≤ θ`. -/
theorem thresholdFDiv_of_le (f : ℝ → ℝ) {θ p : unitInterval} (hp : p ≤ θ) :
    thresholdFDiv f θ p = binaryFDiv f θ p := by
  rw [thresholdFDiv_def, ite_eq_left hp]

/-- Evaluation of `thresholdFDiv f θ p` when `θ < p`. -/
theorem thresholdFDiv_of_gt (f : ℝ → ℝ) {θ p : unitInterval} (hp : θ < p) :
    thresholdFDiv f θ p = 0 := by
  rw [thresholdFDiv_def, ite_eq_right (not_le.mpr hp)]

/-- **One-sided threshold inversion**: for `f` convex on `(0, ∞)` with `f 1 = 0`, if
`binaryFDiv f p q ≤ B` and `B < thresholdFDiv f θ q`, then `p ≤ θ`. -/
theorem le_of_binaryFDiv_le_of_lt_thresholdFDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p q θ : unitInterval} {B : ℝ≥0∞}
    (hpq : binaryFDiv f p q ≤ B) (hB : B < thresholdFDiv f θ q) : p ≤ θ := by
  have hpos : 0 < thresholdFDiv f θ q := bot_le.trans_lt hB
  have hqθ : q ≤ θ := by
    by_contra hnot
    rw [thresholdFDiv_of_gt f (lt_of_not_ge hnot)] at hpos
    exact lt_irrefl 0 hpos
  have hlt : binaryFDiv f p q < binaryFDiv f θ q := by
    rw [thresholdFDiv_of_le f hqθ] at hB
    exact hpq.trans_lt hB
  by_contra hpθ
  exact (hlt.trans_le (binaryFDiv_le_of_le_of_le hf hf1 hqθ (le_of_not_ge hpθ))).false

end Threshold

/-! ### Binary Pinsker sublevel bounds -/

section Pinsker

/-- **Binary Pinsker deviation bound**: if
`binaryFDiv (fun t ↦ t * Real.log t) p q ≤ ENNReal.ofReal B` with `0 ≤ B`, then
`|(p : ℝ) - q| ≤ √(B / 2)`. -/
theorem abs_sub_le_sqrt_of_binaryFDiv_mul_log_le {p q : unitInterval} {B : ℝ}
    (hpq : binaryFDiv (fun t ↦ t * Real.log t) p q ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    |(p : ℝ) - q| ≤ √(B / 2) := by
  have hkl : ENNReal.ofReal (2 * ((p : ℝ) - q) ^ 2) ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal (2 * ((p : ℝ) - q) ^ 2)
        ≤ binaryKL p q := by
          simpa only [bernoulliMeasure_true_real_singleton, binaryKL_def] using
            TauCeti.two_mul_sq_measureReal_sub_le_klDiv
              (μ := bernoulliMeasure true false p) (ν := bernoulliMeasure true false q)
              (measurableSet_singleton true)
      _ = binaryFDiv (fun t ↦ t * Real.log t) p q := (binaryFDiv_mul_log p q).symm
      _ ≤ ENNReal.ofReal B := hpq
  have hsq : ((p : ℝ) - q) ^ 2 ≤ B / 2 := by
    linarith [(ENNReal.ofReal_le_ofReal_iff hB).mp hkl]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- **Explicit KL sublevel infimum lower bound**: for `B : ℝ` and `q : unitInterval`,
`max 0 ((q : ℝ) - √(B / 2))` bounds
`binaryFDivSublevelInf (fun t ↦ t * Real.log t) (ENNReal.ofReal B) q` from below. -/
theorem sub_sqrt_le_binaryFDivSublevelInf_mul_log (B : ℝ) (q : unitInterval) :
    max 0 ((q : ℝ) - √(B / 2)) ≤
      binaryFDivSublevelInf (fun t ↦ t * Real.log t) (ENNReal.ofReal B) q := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  let pInf : unitInterval :=
    ⟨binaryFDivSublevelInf f (ENNReal.ofReal B) q,
      binaryFDivSublevelInf_mem_Icc f (ENNReal.ofReal B) q⟩
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  have hpInf : binaryFDiv f pInf q ≤ ENNReal.ofReal B :=
    binaryFDiv_binaryFDivSublevelInf_le hcvx hf1 (ENNReal.ofReal B) q
  by_cases hB : 0 ≤ B
  · have habs := abs_sub_le_sqrt_of_binaryFDiv_mul_log_le hpInf hB
    have hsub : (q : ℝ) - √(B / 2) ≤ (pInf : ℝ) := by
      linarith [(abs_le.mp habs).1]
    exact max_le pInf.property.1 hsub
  · have hB_le : B ≤ 0 := le_of_not_ge hB
    have hsqrt0 : √(B / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [ENNReal.ofReal_of_nonpos hB_le, binaryFDiv_mul_log, nonpos_iff_eq_zero,
      binaryKL_eq_zero_iff] at hpInf
    have hp_eq : (pInf : ℝ) = (q : ℝ) := congrArg Subtype.val hpInf
    change max 0 ((q : ℝ) - √(B / 2)) ≤ (pInf : ℝ)
    rw [hsqrt0, sub_zero, hp_eq]
    exact max_le q.property.1 le_rfl

end Pinsker

/-! ### Non-vacuity and closed-form Pearson `χ²` sublevel witnesses -/

section Witnesses

private lemma binaryFDiv_sub_one_sq_half_eq (p : unitInterval) :
    binaryFDiv (fun t ↦ (t - 1) ^ 2) p ⟨1 / 2, by norm_num, by norm_num⟩ =
      ENNReal.ofReal (4 * ((p : ℝ) - 1 / 2) ^ 2) := by
  rw [binaryFDiv_sub_one_sq_of_pos_of_lt_one p (by norm_num) (by norm_num)]
  congr 1
  norm_num
  ring

/-- Closed-form lower endpoint of the `(1 / 4)`-sublevel interval around `1 / 2` for the Pearson
`χ²` generator `t ↦ (t - 1) ^ 2`. -/
theorem binaryFDivSublevelInf_sub_one_sq_quarter_half :
    binaryFDivSublevelInf (fun t ↦ (t - 1) ^ 2) (1 / 4) ⟨1 / 2, by norm_num, by norm_num⟩ =
      1 / 4 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₀ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hB : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have hp₀ : binaryFDiv (fun t ↦ (t - 1) ^ 2) p₀ q ≤ (1 / 4 : ℝ≥0∞) := by
    rw [binaryFDiv_sub_one_sq_half_eq p₀, hB]
    exact ENNReal.ofReal_le_ofReal (by norm_num [p₀])
  refine le_antisymm (binaryFDivSublevelInf_le_of_le _ _ hp₀) ?_
  rw [binaryFDivSublevelInf_def]
  refine le_csInf ⟨1 / 4, p₀.property, hp₀⟩ fun a ⟨ha, hle⟩ ↦ ?_
  rw [binaryFDiv_sub_one_sq_half_eq ⟨a, ha⟩, hB,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  nlinarith

/-- Closed-form upper endpoint of the `(1 / 4)`-sublevel interval around `1 / 2` for the Pearson
`χ²` generator `t ↦ (t - 1) ^ 2`. -/
theorem binaryFDivSublevelSup_sub_one_sq_quarter_half :
    binaryFDivSublevelSup (fun t ↦ (t - 1) ^ 2) (1 / 4) ⟨1 / 2, by norm_num, by norm_num⟩ =
      3 / 4 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hB : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have hp₁ : binaryFDiv (fun t ↦ (t - 1) ^ 2) p₁ q ≤ (1 / 4 : ℝ≥0∞) := by
    rw [binaryFDiv_sub_one_sq_half_eq p₁, hB]
    exact ENNReal.ofReal_le_ofReal (by norm_num [p₁])
  refine le_antisymm ?_ (le_binaryFDivSublevelSup_of_le _ _ hp₁)
  rw [binaryFDivSublevelSup_def]
  refine csSup_le ⟨3 / 4, p₁.property, hp₁⟩ fun a ⟨ha, hle⟩ ↦ ?_
  rw [binaryFDiv_sub_one_sq_half_eq ⟨a, ha⟩, hB,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  nlinarith

end Witnesses

end InformationTheory
