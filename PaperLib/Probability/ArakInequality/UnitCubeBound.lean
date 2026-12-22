module

public import PaperLib.Probability.ArakInequality.Concentration
public import PaperLib.Probability.ArakInequality.Progressions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Arak's Unit-Cube GAP Structural Bound for Compound Poisson Distributions

Proves Arak's unit-cube generalized arithmetic progression (GAP) structural bound for
one-dimensional compound Poisson distributions unconditionally under standard Lean axioms.

Given any compound Poisson law $\Pi(\alpha, W)$ on $\mathbb{R}$ and scale $\delta \ge 0$, if
$L = |\log Q(\Pi(\alpha, W), \delta)| + 1$, then there exist a rank $1 \le r \le 30 L$ and
generators $g : \mathrm{Fin}\,r \to \mathbb{R}$ whose unit-cube GAP
$\mathrm{Image}(\mathrm{unitCube}(g)) = \{\sum_{j=1}^r m_j g_j : m_j \in \{-1, 0, 1\}\}$
captures almost all of the Lévy measure $\alpha W$ up to $\delta$-neighborhoods:
$\alpha W(\mathbb{R} \setminus [\mathrm{Image}(\mathrm{unitCube}(g))]_\delta) \le 30 L^3$.

The proof combines concentration symmetrization, convex splitting of symmetrized compound Poisson
laws, first-jump extraction outside the $\delta$-neighborhood of the current unit cube, and a
measure-theoretic backward induction reducing to separated Rademacher convolutions.

## Main declarations

* `ProbabilityTheory.concFunc_sq_le_symm`: symmetrization lower bound
  $Q(F, \delta)^2 \le Q(F \ast F^-, 2\delta)$ for any probability measure $F$ on $\mathbb{R}$.
* `ProbabilityTheory.exists_unitCube_compoundPoisson_bound`: Arak's unconditional unit-cube GAP
  structural bound for 1D compound Poisson distributions (with explicit constant $C = 30$).

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Symmetrization of the Concentration Function -/

/-- Symmetrization inequality for 1D Lévy concentration functions:
$Q(F, \delta)^2 \le Q(F \ast F^-, 2 \delta)$ for every probability measure `F` on `ℝ` and
`δ : ℝ`. -/
theorem concFunc_sq_le_symm (F : Measure ℝ) [IsProbabilityMeasure F] (δ : ℝ) :
    (concFunc F δ) ^ 2 ≤ concFunc (F ∗ F.map (fun x ↦ -x)) (2 * δ) := by
  have hFneg : IsProbabilityMeasure (F.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hconv_prob : IsProbabilityMeasure (F ∗ F.map (fun x : ℝ ↦ -x)) := inferInstance
  have hsqrt : concFunc F δ ≤ Real.sqrt (concFunc (F ∗ F.map (fun x ↦ -x)) (2 * δ)) := by
    refine concFunc_le_of_forall fun x ↦ ?_
    let B : Set ℝ := Metric.closedBall x (δ / 2)
    let B' : Set ℝ := Metric.closedBall (-x) (δ / 2)
    have hB'_pre : (fun y : ℝ ↦ -y) ⁻¹' B' = B := by
      ext y
      simp only [Set.mem_preimage, B, B', Metric.mem_closedBall, Real.dist_eq]
      rw [show -y - -x = -(y - x) by ring, abs_neg]
    have hneg_meas : (F.map (fun y : ℝ ↦ -y)) B' = F B := by
      rw [Measure.map_apply measurable_neg Metric.isClosed_closedBall.measurableSet, hB'_pre]
    have hsub : B ×ˢ B' ⊆ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Metric.closedBall 0 ((2 * δ) / 2) := by
      rintro ⟨u, w⟩ ⟨hu, hw⟩
      simp only [Set.mem_preimage, B, B', Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu hw ⊢
      have h1 : |u + w| ≤ |u - x| + |w - -x| := by
        simpa [show (u - x) + (w - -x) = u + w by ring] using abs_add_le (u - x) (w - -x)
      linarith
    have hmeas_ball : MeasurableSet (Metric.closedBall (0 : ℝ) ((2 * δ) / 2)) :=
      Metric.isClosed_closedBall.measurableSet
    have hle_enn : F B * F B ≤
        (F ∗ F.map (fun y : ℝ ↦ -y)) (Metric.closedBall 0 ((2 * δ) / 2)) := by
      calc F B * F B
          = F B * (F.map (fun y : ℝ ↦ -y)) B' := by rw [hneg_meas]
        _ = (F.prod (F.map (fun y : ℝ ↦ -y))) (B ×ˢ B') := (Measure.prod_prod B B').symm
        _ ≤ (F.prod (F.map (fun y : ℝ ↦ -y)))
              ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Metric.closedBall 0 ((2 * δ) / 2)) :=
            measure_mono hsub
        _ = (F ∗ F.map (fun y : ℝ ↦ -y)) (Metric.closedBall 0 ((2 * δ) / 2)) := by
            rw [Measure.conv, Measure.map_apply measurable_add hmeas_ball]
    have hsq : (F.real B) ^ 2 ≤ concFunc (F ∗ F.map (fun y : ℝ ↦ -y)) (2 * δ) := by
      have h1 : (F.real B) ^ 2 ≤
          (F ∗ F.map (fun y : ℝ ↦ -y)).real (Metric.closedBall 0 ((2 * δ) / 2)) := by
        rw [sq, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
      exact h1.trans (measureReal_closedBall_le_concFunc _ 0 (2 * δ))
    have hle_sqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq measureReal_nonneg] at hle_sqrt
  have hsq := pow_le_pow_left₀ (concFunc_nonneg F δ) hsqrt 2
  rwa [Real.sq_sqrt (concFunc_nonneg _ _)] at hsq

/-! ### 2. Compound Poisson Convex Splitting and First-Jump Extraction -/

private lemma charFun_smul_add_smul {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    charFun (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) t =
      (a : ℂ) * charFun μ₁ t + (b : ℂ) * charFun μ₂ t := by
  have hint : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ν := fun ν _ ↦
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have h1 : IsFiniteMeasure (ENNReal.ofReal a • μ₁) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ Set.univ)]⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal b • μ₂) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ Set.univ)]⟩
  rw [charFun_apply_real, integral_add_measure (hint _) (hint _),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, Complex.real_smul, Complex.real_smul,
    ← charFun_apply_real, ← charFun_apply_real]

private lemma compoundPoissonMeasure_convex_split {a b : ℝ≥0} (hab : 0 < a + b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    let p₁ : ℝ := (a : ℝ) / ((a : ℝ) + (b : ℝ))
    let p₂ : ℝ := (b : ℝ) / ((a : ℝ) + (b : ℝ))
    let μ : Measure ℝ := ENNReal.ofReal p₁ • μ₁ + ENNReal.ofReal p₂ • μ₂
    IsProbabilityMeasure μ ∧
      TauCeti.Probability.compoundPoissonMeasure a μ₁ ∗
          TauCeti.Probability.compoundPoissonMeasure b μ₂ =
        TauCeti.Probability.compoundPoissonMeasure (a + b) μ := by
  intro p₁ p₂ μ
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast hab
  have hp₁ : 0 ≤ p₁ := div_nonneg a.coe_nonneg hab_pos.le
  have hp₂ : 0 ≤ p₂ := div_nonneg b.coe_nonneg hab_pos.le
  have hsum_p : p₁ + p₂ = 1 := by
    dsimp only [p₁, p₂]
    rw [← add_div, div_self hab_pos.ne']
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ← ENNReal.ofReal_add hp₁ hp₂, hsum_p,
      ENNReal.ofReal_one]⟩
  refine ⟨hprob, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_conv, TauCeti.Probability.charFun_compoundPoissonMeasure,
    TauCeti.Probability.charFun_compoundPoissonMeasure,
    TauCeti.Probability.charFun_compoundPoissonMeasure,
    charFun_smul_add_smul hp₁ hp₂, ← Complex.exp_add]
  congr 1
  have hab_ne : ((a : ℂ) + (b : ℂ)) ≠ 0 := by exact_mod_cast hab_pos.ne'
  have hcast : (((a + b : ℝ≥0) : ℝ) : ℂ) = (a : ℂ) + (b : ℂ) := by push_cast; rfl
  rw [hcast]
  dsimp only [p₁, p₂]
  push_cast
  field_simp [hab_ne]
  ring

private def symmJump (W : Measure ℝ) : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • (W + W.map (fun x ↦ -x))

private lemma isProbabilityMeasure_symmJump (W : Measure ℝ) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (symmJump W) := by
  have hneg : IsProbabilityMeasure (W.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  refine ⟨?_⟩
  simp only [symmJump, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, measure_univ]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma symmJump_map_neg (W : Measure ℝ) :
    (symmJump W).map (fun x ↦ -x) = symmJump W := by
  dsimp only [symmJump]
  rw [Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_add _ _ measurable_neg,
    Measure.map_map measurable_neg measurable_neg]
  have hid : ((fun x : ℝ ↦ -x) ∘ fun x : ℝ ↦ -x) = id := by ext x; simp
  rw [hid, Measure.map_id, add_comm]

private lemma symmJump_real_compl_eq (W : Measure ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hS_symm : ∀ x : ℝ, -x ∈ S ↔ x ∈ S) :
    (symmJump W).real Sᶜ = W.real Sᶜ := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Sᶜ = Sᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, hS_symm]
  have hmap : (W.map (fun x : ℝ ↦ -x)) Sᶜ = W Sᶜ := by
    rw [Measure.map_apply measurable_neg hS.compl, hpre]
  have hmeas : (symmJump W) Sᶜ = W Sᶜ := by
    simp only [symmJump, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, hmap]
    rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [measureReal_def, measureReal_def, hmeas]

private lemma compoundPoissonMeasure_symmLaw (α : ℝ≥0) (W : Measure ℝ) [IsProbabilityMeasure W] :
    TauCeti.Probability.compoundPoissonMeasure α W ∗
        (TauCeti.Probability.compoundPoissonMeasure α W).map (fun x ↦ -x) =
      TauCeti.Probability.compoundPoissonMeasure (2 * α) (symmJump W) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [TauCeti.Probability.compoundPoissonMeasure_zero]
  · have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα
    have hneg : IsProbabilityMeasure (W.map (fun x : ℝ ↦ -x)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    rw [TauCeti.Probability.map_neg_compoundPoissonMeasure]
    have hsplit := (compoundPoissonMeasure_convex_split (a := α) (b := α)
      (add_pos hα_pos hα_pos) W (W.map (fun x ↦ -x))).2
    have hhalf : (α : ℝ) / ((α : ℝ) + (α : ℝ)) = (2 : ℝ)⁻¹ := by
      have hα_ne : (α : ℝ) ≠ 0 := by exact_mod_cast hα
      field_simp [hα_ne]
      ring
    have henn : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    have hμ : ENNReal.ofReal ((α : ℝ) / ((α : ℝ) + (α : ℝ))) • W +
        ENNReal.ofReal ((α : ℝ) / ((α : ℝ) + (α : ℝ))) • W.map (fun x ↦ -x) = symmJump W := by
      rw [hhalf, henn, symmJump, smul_add]
    rw [hμ, ← two_mul] at hsplit
    exact hsplit

private lemma compoundPoissonMeasure_convolutionPower (γ : ℝ≥0) (U : Measure ℝ) [SFinite U] :
    ∀ m : ℕ, (TauCeti.Probability.compoundPoissonMeasure γ U).convolutionPower m =
      TauCeti.Probability.compoundPoissonMeasure ((m : ℝ≥0) * γ) U
  | 0 => by simp [Measure.convolutionPower_zero, TauCeti.Probability.compoundPoissonMeasure_zero]
  | m + 1 => by
      rw [Measure.convolutionPower_succ, compoundPoissonMeasure_convolutionPower γ U m,
        TauCeti.Probability.compoundPoissonMeasure_conv_compoundPoissonMeasure]
      congr 1
      push_cast
      ring

private lemma compoundPoissonMeasure_first_jump {r : ℝ≥0} (hr : 0 < r) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    ∃ rem : Measure ℝ, IsProbabilityMeasure rem ∧
      TauCeti.Probability.compoundPoissonMeasure r μ =
        ENNReal.ofReal (Real.exp (-(r : ℝ))) • Measure.dirac 0 +
          ENNReal.ofReal (1 - Real.exp (-(r : ℝ))) • (μ ∗ rem) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hexp_lt : Real.exp (-(r : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-(r : ℝ)) := by linarith
  let q : ℕ → ℝ := fun n ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have hq_nonneg : ∀ n, 0 ≤ q n := fun n ↦ by dsimp only [q]; positivity
  have hq_sum : HasSum q 1 := by
    have h := TauCeti.Probability.hasSum_compoundPoissonMeasure_real_apply r μ Set.univ
    simpa [q, probReal_univ] using h
  have hq_shift : HasSum (fun n ↦ q (n + 1)) (1 - Real.exp (-(r : ℝ))) := by
    have h := (hasSum_nat_add_iff' 1 (f := q)).mpr hq_sum
    simpa [q, Finset.sum_range_one] using h
  let w : ℕ → ℝ := fun n ↦ q (n + 1) / (1 - Real.exp (-(r : ℝ)))
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ div_nonneg (hq_nonneg (n + 1)) hden_pos.le
  have hw_sum : HasSum w 1 := by
    have h := hq_shift.div_const (1 - Real.exp (-(r : ℝ)))
    rwa [div_self hden_pos.ne'] at h
  let rem : Measure ℝ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • μ.convolutionPower n
  have hrem_prob : IsProbabilityMeasure rem := by
    refine ⟨?_⟩
    simp only [rem, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum.summable, hw_sum.tsum_eq,
      ENNReal.ofReal_one]
  refine ⟨rem, hrem_prob, Measure.ext fun A hA ↦ ?_⟩
  have hconv_rem : μ ∗ rem =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • μ.convolutionPower (n + 1) := by
    rw [show rem = Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (w n) • μ.convolutionPower n) from rfl,
      Measure.conv_sum]
    congr 1
    ext n
    rw [Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm,
      ← Measure.convolutionPower_succ']
  rw [TauCeti.Probability.compoundPoissonMeasure_apply_eq_tsum,
    tsum_eq_zero_add' CompleteLattice.summable]
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hconv_rem,
    Measure.sum_apply _ hA, ← ENNReal.tsum_mul_left]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  · simp [Measure.convolutionPower_zero]
  · refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hden_pos.le]
    congr 1
    congr 1
    dsimp only [w, q]
    rw [mul_div_cancel₀ _ hden_pos.ne']

private lemma compoundPoissonMeasure_split_compl {γ : ℝ≥0} (hγ : 0 < γ)
    (U : Measure ℝ) [IsProbabilityMeasure U] (hU_symm : U.map (fun x ↦ -x) = U)
    {S : Set ℝ} (hS : MeasurableSet S) (hS_symm : ∀ x : ℝ, -x ∈ S ↔ x ∈ S)
    (hp : 0 < U.real Sᶜ) :
    ∃ (ν₀ σ U_out : Measure ℝ),
      IsProbabilityMeasure ν₀ ∧ IsProbabilityMeasure σ ∧ IsProbabilityMeasure U_out ∧
      U_out.map (fun x ↦ -x) = U_out ∧ U_out S = 0 ∧
      TauCeti.Probability.compoundPoissonMeasure γ U =
        ENNReal.ofReal (Real.exp (-((γ : ℝ) * U.real Sᶜ))) • ν₀ +
          ENNReal.ofReal (1 - Real.exp (-((γ : ℝ) * U.real Sᶜ))) • (U_out ∗ σ) := by
  set p : ℝ := U.real Sᶜ
  have hp_le : p ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hUSc : U Sᶜ = ENNReal.ofReal p := by
    rw [show p = U.real Sᶜ from rfl, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top U _)]
  have hp_enn_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  let U_out : Measure ℝ := (ENNReal.ofReal p)⁻¹ • U.restrict Sᶜ
  have hU_out_prob : IsProbabilityMeasure U_out := ⟨by
    simp only [U_out, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, hUSc]
    exact ENNReal.inv_mul_cancel hp_enn_ne0 ENNReal.ofReal_ne_top⟩
  have hU_out_symm : U_out.map (fun x ↦ -x) = U_out := by
    refine Measure.ext fun A hA ↦ ?_
    have hpreS : (fun x : ℝ ↦ -x) ⁻¹' Sᶜ = Sᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, hS_symm]
    rw [Measure.map_apply measurable_neg hA]
    simp only [U_out, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hA.preimage measurable_neg), Measure.restrict_apply hA]
    congr 1
    rw [← hpreS, ← Set.preimage_inter, ← Measure.map_apply measurable_neg (hA.inter hS.compl),
      hU_symm, hpreS]
  have hU_out_S : U_out S = 0 := by
    simp [U_out, Measure.restrict_apply hS]
  rcases eq_or_lt_of_le hp_le with hp1 | hp_lt
  · have hUS0 : U S = 0 := by
      have hsum := measure_add_measure_compl (μ := U) hS
      rw [measure_univ, hUSc, hp1, ENNReal.ofReal_one] at hsum
      have hle : U S + 1 ≤ 0 + 1 := by simpa using hsum.le
      exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hle) bot_le
    have hU_eq : U = U_out := by
      refine Measure.ext fun A hA ↦ ?_
      simp only [U_out, hp1, ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_apply hA]
      have hpart := (measure_inter_add_sdiff (μ := U) A hS).symm
      have hzero : U (A ∩ S) = 0 :=
        le_antisymm ((measure_mono Set.inter_subset_right).trans_eq hUS0) bot_le
      rw [hzero, zero_add, Set.sdiff_eq] at hpart
      exact hpart
    obtain ⟨rem, hrem_prob, hfj⟩ := compoundPoissonMeasure_first_jump hγ U_out
    refine ⟨Measure.dirac 0, rem, U_out, inferInstance, hrem_prob, hU_out_prob,
      hU_out_symm, hU_out_S, ?_⟩
    rw [hU_eq, hp1, mul_one]
    exact hfj
  · have h1p_pos : 0 < 1 - p := by linarith
    have hUS : U S = ENNReal.ofReal (1 - p) := by
      have hreal : U.real S = 1 - p := by
        have h := measureReal_add_measureReal_compl (μ := U) hS
        rw [probReal_univ] at h
        linarith
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top U _)]
    let U_in : Measure ℝ := (ENNReal.ofReal (1 - p))⁻¹ • U.restrict S
    have hU_in_prob : IsProbabilityMeasure U_in := ⟨by
      simp only [U_in, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ, hUS]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1p_pos).ne' ENNReal.ofReal_ne_top⟩
    let γ_in : ℝ≥0 := γ * ⟨1 - p, h1p_pos.le⟩
    let γ_out : ℝ≥0 := γ * ⟨p, hp.le⟩
    have hγ_sum : γ_in + γ_out = γ := by
      apply NNReal.eq
      change (γ : ℝ) * (1 - p) + (γ : ℝ) * p = (γ : ℝ)
      ring
    have hγ_out_pos : 0 < γ_out := mul_pos hγ (by exact_mod_cast hp)
    have hU_decomp : ENNReal.ofReal ((γ_in : ℝ) / ((γ_in : ℝ) + (γ_out : ℝ))) • U_in +
        ENNReal.ofReal ((γ_out : ℝ) / ((γ_in : ℝ) + (γ_out : ℝ))) • U_out = U := by
      have hγ_ne : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
      have h1 : (γ_in : ℝ) / ((γ_in : ℝ) + (γ_out : ℝ)) = 1 - p := by
        have hs : (γ_in : ℝ) + (γ_out : ℝ) = (γ : ℝ) := by
          exact_mod_cast congrArg NNReal.toReal hγ_sum
        rw [hs]
        dsimp only [γ_in]
        exact mul_div_cancel_left₀ (1 - p) hγ_ne
      have h2 : (γ_out : ℝ) / ((γ_in : ℝ) + (γ_out : ℝ)) = p := by
        have hs : (γ_in : ℝ) + (γ_out : ℝ) = (γ : ℝ) := by
          exact_mod_cast congrArg NNReal.toReal hγ_sum
        rw [hs]
        dsimp only [γ_out]
        exact mul_div_cancel_left₀ p hγ_ne
      rw [h1, h2]
      dsimp only [U_in, U_out]
      rw [smul_smul, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1p_pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.mul_inv_cancel hp_enn_ne0 ENNReal.ofReal_ne_top, one_smul, one_smul,
        Measure.restrict_add_restrict_compl hS]
    have hsplit : TauCeti.Probability.compoundPoissonMeasure γ U =
        TauCeti.Probability.compoundPoissonMeasure γ_in U_in ∗
          TauCeti.Probability.compoundPoissonMeasure γ_out U_out := by
      have h := (compoundPoissonMeasure_convex_split (a := γ_in) (b := γ_out)
        (hγ_sum.symm ▸ hγ) U_in U_out).2
      rw [hγ_sum, hU_decomp] at h
      exact h.symm
    obtain ⟨rem, hrem_prob, hfj⟩ := compoundPoissonMeasure_first_jump hγ_out_pos U_out
    let P_in : Measure ℝ := TauCeti.Probability.compoundPoissonMeasure γ_in U_in
    refine ⟨P_in, P_in ∗ rem, U_out, inferInstance, inferInstance, hU_out_prob,
      hU_out_symm, hU_out_S, ?_⟩
    rw [hsplit, hfj, Measure.conv_add, Measure.conv_comm P_in (ENNReal.ofReal _ • Measure.dirac 0),
      Measure.conv_smul_left, Measure.dirac_zero_conv,
      Measure.conv_comm P_in (ENNReal.ofReal _ • (U_out ∗ rem)), Measure.conv_smul_left,
      Measure.conv_comm (U_out ∗ rem) P_in, Measure.conv_comm P_in (U_out ∗ rem),
      Measure.conv_assoc U_out rem P_in, Measure.conv_comm rem P_in]
    have hγout_coe : (γ_out : ℝ) = (γ : ℝ) * U.real Sᶜ := rfl
    rw [hγout_coe]

/-! ### 3. Convex Combination, Averaging, and Separated Rademacher Convolutions -/

private def twoPoint (y : ℝ) : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac y + Measure.dirac (-y))

private lemma isProbabilityMeasure_twoPoint (y : ℝ) : IsProbabilityMeasure (twoPoint y) := ⟨by
  simp only [twoPoint, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, measure_univ]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private lemma concFunc_convex_le {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (τ : ℝ) :
    concFunc (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) τ ≤ a + concFunc P₂ τ := by
  refine concFunc_le_of_forall fun x ↦ ?_
  have h1 : (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂).real (Metric.closedBall x (τ / 2)) =
      a * P₁.real (Metric.closedBall x (τ / 2)) + b * P₂.real (Metric.closedBall x (τ / 2)) := by
    simp only [measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₂ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb0]
  rw [h1]
  have hP₁ : P₁.real (Metric.closedBall x (τ / 2)) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hP₂ : P₂.real (Metric.closedBall x (τ / 2)) ≤ concFunc P₂ τ :=
    measureReal_closedBall_le_concFunc P₂ x τ
  have hQ₂ : 0 ≤ concFunc P₂ τ := concFunc_nonneg P₂ τ
  nlinarith

private lemma conv_apply_eq_lintegral (ν G : Measure ℝ) [SFinite ν] [SFinite G]
    {A : Set ℝ} (hA : MeasurableSet A) :
    (ν ∗ G) A = ∫⁻ y, ν ((· + y) ⁻¹' A) ∂G := by
  rw [← lintegral_indicator_one hA, Measure.lintegral_conv (measurable_one.indicator hA)]
  have hm : Measurable (Function.uncurry fun z y : ℝ ↦
      A.indicator (1 : ℝ → ℝ≥0∞) (z + y)) :=
    (measurable_one.indicator hA).comp measurable_add
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [← lintegral_indicator_one (hA.preimage (measurable_add_const y))]
  refine lintegral_congr fun z ↦ ?_
  rfl

private lemma concFunc_conv_avg_le (ν U_out : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure U_out] (hU_symm : U_out.map (fun x ↦ -x) = U_out)
    {S : Set ℝ} (hUS : U_out S = 0) {τ B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y ∈ Sᶜ, concFunc (ν ∗ twoPoint y) τ ≤ B) :
    concFunc (ν ∗ U_out) τ ≤ B := by
  refine concFunc_le_of_forall fun x ↦ ?_
  let A : Set ℝ := Metric.closedBall x (τ / 2)
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  let f : ℝ → ℝ≥0∞ := fun y ↦ ν ((· + y) ⁻¹' A)
  have hf_meas : Measurable f := by
    have heq : f = fun y ↦ ∫⁻ z, A.indicator (1 : ℝ → ℝ≥0∞) (z + y) ∂ν := by
      ext y
      dsimp only [f]
      rw [← lintegral_indicator_one (hA.preimage (measurable_add_const y))]
      exact lintegral_congr fun _ ↦ rfl
    rw [heq]
    have hm : Measurable (Function.uncurry fun z y : ℝ ↦
        A.indicator (1 : ℝ → ℝ≥0∞) (z + y)) :=
      (measurable_one.indicator hA).comp measurable_add
    exact hm.lintegral_prod_left
  have htwo : ∀ y : ℝ, (ν ∗ twoPoint y) A = ((2 : ℝ≥0∞)⁻¹) * (f y + f (-y)) := fun y ↦ by
    have := isProbabilityMeasure_twoPoint y
    rw [conv_apply_eq_lintegral ν (twoPoint y) hA]
    simp only [twoPoint, lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _ hf_meas, smul_eq_mul, f]
  have hsymm_int : ∫⁻ y, f (-y) ∂U_out = ∫⁻ y, f y ∂U_out := by
    have h := lintegral_map hf_meas measurable_neg (μ := U_out)
    rw [hU_symm] at h
    exact h.symm
  have hconv_eq : (ν ∗ U_out) A = ∫⁻ y, (ν ∗ twoPoint y) A ∂U_out := by
    rw [conv_apply_eq_lintegral ν U_out hA]
    have hsum_meas : Measurable (fun y : ℝ ↦ f y + f (-y)) :=
      hf_meas.add (hf_meas.comp measurable_neg)
    calc ∫⁻ y, f y ∂U_out
        = ((2 : ℝ≥0∞)⁻¹) * (∫⁻ y, f y ∂U_out + ∫⁻ y, f (-y) ∂U_out) := by
          rw [hsymm_int, ← two_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = ∫⁻ y, ((2 : ℝ≥0∞)⁻¹) * (f y + f (-y)) ∂U_out := by
          rw [← lintegral_add_left hf_meas, ← lintegral_const_mul _ hsum_meas]
      _ = ∫⁻ y, (ν ∗ twoPoint y) A ∂U_out := lintegral_congr fun y ↦ (htwo y).symm
  have hae : ∀ᵐ y ∂U_out, (ν ∗ twoPoint y) A ≤ ENNReal.ofReal B := by
    have hcompl : ∀ᵐ y ∂U_out, y ∈ Sᶜ := ae_iff.mpr (by simpa using hUS)
    filter_upwards [hcompl] with y hy
    have := isProbabilityMeasure_twoPoint y
    have h1 : (ν ∗ twoPoint y).real A ≤ B :=
      (measureReal_closedBall_le_concFunc (ν ∗ twoPoint y) x τ).trans (hbound y hy)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν ∗ twoPoint y) A)]
    exact ENNReal.ofReal_le_ofReal h1
  have hle : (ν ∗ U_out) A ≤ ENNReal.ofReal B := by
    rw [hconv_eq]
    calc ∫⁻ y, (ν ∗ twoPoint y) A ∂U_out
        ≤ ∫⁻ _y, ENNReal.ofReal B ∂U_out := lintegral_mono_ae hae
      _ = ENNReal.ofReal B := by simp
  rw [measureReal_def, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private def radConv : ∀ {k : ℕ}, (Fin k → ℝ) → Measure ℝ
  | 0, _ => Measure.dirac 0
  | _ + 1, g => radConv (Fin.init g) ∗ twoPoint (g (Fin.last _))

private lemma isProbabilityMeasure_radConv :
    ∀ {k : ℕ} (g : Fin k → ℝ), IsProbabilityMeasure (radConv g)
  | 0, _ => by dsimp only [radConv]; infer_instance
  | _ + 1, g => by
      have := isProbabilityMeasure_radConv (Fin.init g)
      have := isProbabilityMeasure_twoPoint (g (Fin.last _))
      dsimp only [radConv]
      infer_instance

private lemma radConv_snoc {k : ℕ} (g : Fin k → ℝ) (y : ℝ) :
    radConv (Fin.snoc g y) = radConv g ∗ twoPoint y := by
  simp [radConv]

private lemma sFinite_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ)
    [∀ i, SFinite (f i)] : SFinite (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      infer_instance
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      infer_instance

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ)
    (A : Set ℝ) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma finset_sum_conv {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ)
    [∀ i, SFinite (f i)] (ν : Measure ℝ) [SFinite ν] :
    (∑ i ∈ s, f i) ∗ ν = ∑ i ∈ s, (f i ∗ ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.zero_conv]
  | insert a s ha ih =>
      have := sFinite_finset_sum s f
      rw [Finset.sum_insert ha, Measure.add_conv, ih, Finset.sum_insert ha]

private lemma radConv_eq_avg :
    ∀ {k : ℕ} (g : Fin k → ℝ),
      radConv g = (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) •
        ∑ ε : Fin k → Bool, Measure.dirac (∑ j : Fin k, if ε j then g j else -g j)
  | 0, g => by
      simp [radConv]
  | k + 1, g => by
      have := isProbabilityMeasure_radConv (Fin.init g)
      have := isProbabilityMeasure_twoPoint (g (Fin.last k))
      dsimp only [radConv]
      rw [radConv_eq_avg (Fin.init g)]
      dsimp only [twoPoint]
      rw [Measure.conv_smul_left, Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm,
        smul_smul, finset_sum_conv]
      have hcoeff : (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹) =
          (((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹) := by
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num))
          (Or.inl (by norm_num))]
      rw [hcoeff]
      congr 1
      let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun ε ↦ (Fin.init ε, ε (Fin.last k))
          left_inv := fun ⟨ε, b⟩ ↦ by simp
          right_inv := fun ε ↦ Fin.snoc_init_self ε }
      symm
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Fintype.sum_bool, Measure.conv_add, Measure.dirac_conv_dirac, Measure.dirac_conv_dirac]
      congr 1 <;>
      · congr 1
        rw [Fin.sum_univ_castSucc]
        simp [e, Fin.init]

private def isUnitCubeSep (δ : ℝ) {k : ℕ} (g : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, g j ∉ closedNhbd
    (SymmGAP.unitCube (fun i : Fin j.val ↦ g ⟨i.val, lt_trans i.isLt j.isLt⟩)).image δ

private lemma isUnitCubeSep_zero (δ : ℝ) : isUnitCubeSep δ (Fin.elim0 : Fin 0 → ℝ) :=
  fun j ↦ j.elim0

private lemma isUnitCubeSep_snoc {δ : ℝ} {k : ℕ} {g : Fin k → ℝ} (hg : isUnitCubeSep δ g)
    {y : ℝ} (hy : y ∉ closedNhbd (SymmGAP.unitCube g).image δ) :
    isUnitCubeSep δ (Fin.snoc (α := fun _ ↦ ℝ) g y) := by
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hfn : (fun i : Fin k ↦
        Fin.snoc (α := fun _ ↦ ℝ) g y ⟨i.val, lt_trans i.isLt (Fin.last k).isLt⟩) = g := by
      ext i
      exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) y g i
    simpa [Fin.snoc_last, hfn] using hy
  · have hfn :
        (fun l : Fin (Fin.castSucc i).val ↦
          Fin.snoc (α := fun _ ↦ ℝ) g y ⟨l.val, lt_trans l.isLt (Fin.castSucc i).isLt⟩) =
        fun l : Fin i.val ↦ g ⟨l.val, lt_trans l.isLt i.isLt⟩ := by
      ext l
      exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) y g ⟨l.val, lt_trans l.isLt i.isLt⟩
    rw [Fin.snoc_castSucc, hfn]
    exact hg i

private lemma radSum_sep_of_isUnitCubeSep {δ : ℝ} {k : ℕ} {g : Fin k → ℝ}
    (hg : isUnitCubeSep δ g) {ε₁ ε₂ : Fin k → Bool} (hne : ε₁ ≠ ε₂) :
    2 * δ < |(∑ j : Fin k, if ε₁ j then g j else -g j) -
      (∑ j : Fin k, if ε₂ j then g j else -g j)| := by
  let D : Finset (Fin k) := Finset.univ.filter fun j ↦ ε₁ j ≠ ε₂ j
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext j
    have hj : j ∉ D := h ▸ Finset.notMem_empty j
    simpa [D] using hj
  set j₀ : Fin k := D.max' hD_ne
  have hj₀_mem : j₀ ∈ D := Finset.max'_mem D hD_ne
  have hj₀_ne : ε₁ j₀ ≠ ε₂ j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hgt_eq : ∀ j : Fin k, j₀ < j → ε₁ j = ε₂ j := fun j hj ↦ by
    by_contra hne'
    have hmem : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
    exact not_lt.mpr (Finset.le_max' D j hmem) hj
  let d : Fin k → ℝ := fun j ↦ (if ε₁ j then g j else -g j) - (if ε₂ j then g j else -g j)
  have hdiff : (∑ j : Fin k, if ε₁ j then g j else -g j) -
      (∑ j : Fin k, if ε₂ j then g j else -g j) = ∑ j : Fin k, d j := by
    rw [← Finset.sum_sub_distrib]
  have hsplit : ∑ j : Fin k, d j =
      d j₀ + ∑ i : Fin j₀.val, d ⟨i.val, lt_trans i.isLt j₀.isLt⟩ := by
    have hzero : ∀ j : Fin k, j₀ < j → d j = 0 := fun j hj ↦ by
      simp [d, hgt_eq j hj]
    have h1 : ∑ j : Fin k, d j =
        ∑ n ∈ Finset.range k, if hn : n < k then d ⟨n, hn⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ if hn : n < k then d ⟨n, hn⟩ else 0) k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.isLt]
    rw [h1]
    have hsub : Finset.range (j₀.val + 1) ⊆ Finset.range k :=
      Finset.range_mono (Nat.succ_le_of_lt j₀.isLt)
    rw [← Finset.sum_subset hsub (fun n hn hn' ↦ by
      rw [Finset.mem_range] at hn hn'
      have hj₀_lt : j₀.val < n := Nat.lt_of_succ_le (not_lt.mp hn')
      have hgt : j₀ < ⟨n, hn⟩ := Fin.mk_lt_mk.mpr hj₀_lt
      simp [hn, hzero ⟨n, hn⟩ hgt])]
    rw [Finset.sum_range_succ, add_comm]
    simp only [j₀.isLt, ↓reduceDIte, Fin.eta]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lt_trans i.isLt j₀.isLt]
  let m : Fin j₀.val → ℤ := fun i ↦
    let idx : Fin k := ⟨i.val, lt_trans i.isLt j₀.isLt⟩
    if ε₁ idx = ε₂ idx then 0 else if ε₁ idx then 1 else -1
  have hm_mem : ∀ i : Fin j₀.val, m i ∈ ({-1, 0, 1} : Set ℤ) := fun i ↦ by
    dsimp only [m]
    split_ifs <;> simp
  have hd_i : ∀ i : Fin j₀.val,
      d ⟨i.val, lt_trans i.isLt j₀.isLt⟩ = 2 * (m i • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩) :=
    fun i ↦ by
      dsimp only [d, m]
      cases h1 : ε₁ ⟨i.val, lt_trans i.isLt j₀.isLt⟩ <;>
        cases h2 : ε₂ ⟨i.val, lt_trans i.isLt j₀.isLt⟩ <;> simp <;> ring
  have htail : ∑ i : Fin j₀.val, d ⟨i.val, lt_trans i.isLt j₀.isLt⟩ =
      2 * ∑ i : Fin j₀.val, m i • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩ := by
    simp_rw [hd_i, ← Finset.mul_sum]
  rw [hdiff, hsplit, htail]
  have hnot := hg j₀
  rw [mem_closedNhbd_iff] at hnot
  push Not at hnot
  cases h1 : ε₁ j₀ <;> cases h2 : ε₂ j₀
  · exact (hj₀_ne (h1.trans h2.symm)).elim
  · have hd0 : d j₀ = -2 * g j₀ := by simp [d, h1, h2]; ring
    have hy : ∑ i : Fin j₀.val, m i • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩ ∈
        (SymmGAP.unitCube (fun i : Fin j₀.val ↦ g ⟨i.val, lt_trans i.isLt j₀.isLt⟩)).image :=
      (SymmGAP.mem_image_unitCube_iff _ _).mpr ⟨m, hm_mem, rfl⟩
    have hgt := hnot _ hy
    rw [hd0, show -2 * g j₀ + 2 * ∑ i : Fin j₀.val, m i • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩ =
        -(2 * (g j₀ - ∑ i : Fin j₀.val, m i • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩)) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have hd0 : d j₀ = 2 * g j₀ := by simp [d, h1, h2]; ring
    have hy : ∑ i : Fin j₀.val, (-m i) • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩ ∈
        (SymmGAP.unitCube (fun i : Fin j₀.val ↦ g ⟨i.val, lt_trans i.isLt j₀.isLt⟩)).image :=
      (SymmGAP.mem_image_unitCube_iff _ _).mpr ⟨fun i ↦ -m i, fun i ↦ by
        have hi := hm_mem i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
        rcases hi with h | h | h <;> simp [h], rfl⟩
    have hgt := hnot _ hy
    rw [hd0]
    have hrew : 2 * g j₀ + 2 * ∑ i : Fin j₀.val, m i • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩ =
        2 * (g j₀ - ∑ i : Fin j₀.val, (-m i) • g ⟨i.val, lt_trans i.isLt j₀.isLt⟩) := by
      simp only [neg_zsmul, Finset.sum_neg_distrib]
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · exact (hj₀_ne (h1.trans h2.symm)).elim

private lemma concFunc_radConv_le_of_isUnitCubeSep {δ : ℝ} {k : ℕ} {g : Fin k → ℝ}
    (hg : isUnitCubeSep δ g) :
    concFunc (radConv g) (2 * δ) ≤ (2 : ℝ)⁻¹ ^ k := by
  classical
  refine concFunc_le_of_forall fun x ↦ ?_
  let A : Set ℝ := Metric.closedBall x ((2 * δ) / 2)
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  let S : (Fin k → Bool) → ℝ := fun ε ↦ ∑ j : Fin k, if ε j then g j else -g j
  let T : Finset (Fin k → Bool) := Finset.univ.filter fun ε ↦ S ε ∈ A
  have hT_card : T.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun ε₁ h₁ ε₂ h₂ ↦ ?_
    by_contra hne
    have hsep := radSum_sep_of_isUnitCubeSep hg hne
    have h1' : |S ε₁ - x| ≤ δ := by
      have hmem := (Finset.mem_filter.mp h₁).2
      simpa [A, Metric.mem_closedBall, Real.dist_eq] using hmem
    have h2' : |S ε₂ - x| ≤ δ := by
      have hmem := (Finset.mem_filter.mp h₂).2
      simpa [A, Metric.mem_closedBall, Real.dist_eq] using hmem
    have htri : |S ε₁ - S ε₂| ≤ |S ε₁ - x| + |S ε₂ - x| := by
      simpa [abs_sub_comm (S ε₂) x, show (S ε₁ - x) + (x - S ε₂) = S ε₁ - S ε₂ by ring] using
        abs_add_le (S ε₁ - x) (x - S ε₂)
    linarith
  have hmeas : (radConv g) A ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [radConv_eq_avg, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, finset_sum_measure_apply]
    have hsum : ∑ ε : Fin k → Bool, Measure.dirac (S ε) A = (T.card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Measure.dirac_apply' _ hA]
      by_cases h : S ε ∈ A <;> simp [h]
    change (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) * ∑ ε : Fin k → Bool, Measure.dirac (S ε) A ≤ _
    rw [hsum]
    calc (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) * (T.card : ℝ≥0∞)
        ≤ (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) * 1 := by
          gcongr
          exact_mod_cast hT_card
      _ = (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) := mul_one _
  have hne_top : (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by positivity)
  rw [measureReal_def]
  have hreal := ENNReal.toReal_mono hne_top hmeas
  change ((radConv g) A).toReal ≤ _
  simpa [ENNReal.toReal_inv, inv_pow] using hreal

/-! ### 4. Measure-Theoretic Backward Induction and Main Theorem -/

private lemma concFunc_radConv_conv_pow_le {R : ℕ} {γ : ℝ≥0} (hγ : 0 < γ)
    {W : Measure ℝ} [IsProbabilityMeasure W] {δ lam : ℝ} (hlam : 0 < lam)
    (hW : ∀ k < R, ∀ g : Fin k → ℝ,
      lam < (γ : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ) :
    ∀ m k : ℕ, k + m = R → ∀ g : Fin k → ℝ, isUnitCubeSep δ g →
      concFunc (radConv g ∗
          (TauCeti.Probability.compoundPoissonMeasure γ (symmJump W)).convolutionPower m)
        (2 * δ) ≤ (m : ℝ) * Real.exp (-lam) + (2 : ℝ)⁻¹ ^ R := by
  have := isProbabilityMeasure_symmJump W
  set μ : Measure ℝ := TauCeti.Probability.compoundPoissonMeasure γ (symmJump W)
  intro m
  induction m with
  | zero =>
      intro k hk g hg
      have hkR : k = R := by omega
      subst hkR
      have := isProbabilityMeasure_radConv g
      simpa [Measure.convolutionPower_zero, Measure.conv_comm (radConv g), Measure.dirac_zero_conv]
        using concFunc_radConv_le_of_isUnitCubeSep hg
  | succ m ih =>
      intro k hk g hg
      have hkR : k < R := by omega
      have := isProbabilityMeasure_radConv g
      let S : Set ℝ := closedNhbd (SymmGAP.unitCube g).image δ
      have hS_meas : MeasurableSet S :=
        measurableSet_closedNhbd_of_finite (SymmGAP.unitCube g).finite_image δ
      have hS_symm : ∀ x : ℝ, -x ∈ S ↔ x ∈ S :=
        neg_mem_closedNhbd_iff (fun _ hy ↦ SymmGAP.neg_mem_image hy) δ
      have hU_real : (symmJump W).real Sᶜ = W.real Sᶜ :=
        symmJump_real_compl_eq W hS_meas hS_symm
      have hlam_lt : lam < (γ : ℝ) * (symmJump W).real Sᶜ := by
        rw [hU_real]
        exact hW k hkR g
      have hp_pos : 0 < (symmJump W).real Sᶜ := by
        have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
        nlinarith
      obtain ⟨ν₀, σ, U_out, hν₀, hσ, hU_out, hU_symm, hU_S, hμ_eq⟩ :=
        compoundPoissonMeasure_split_compl hγ (symmJump W) (symmJump_map_neg W)
          hS_meas hS_symm hp_pos
      let ν : Measure ℝ := radConv g ∗ μ.convolutionPower m
      have hν_prob : IsProbabilityMeasure ν := inferInstance
      set a : ℝ := Real.exp (-((γ : ℝ) * (symmJump W).real Sᶜ))
      have ha_nonneg : 0 ≤ a := (Real.exp_pos _).le
      have ha_le_one : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have ha_le_exp : a ≤ Real.exp (-lam) := Real.exp_le_exp.mpr (by linarith)
      have hrew : radConv g ∗ μ.convolutionPower (m + 1) =
          ENNReal.ofReal a • (ν ∗ ν₀) + ENNReal.ofReal (1 - a) • ((ν ∗ U_out) ∗ σ) := by
        rw [Measure.convolutionPower_succ, ← Measure.conv_assoc]
        change ν ∗ TauCeti.Probability.compoundPoissonMeasure γ (symmJump W) = _
        rw [hμ_eq, Measure.conv_add, Measure.conv_comm ν (ENNReal.ofReal a • ν₀),
          Measure.conv_smul_left, Measure.conv_comm ν₀ ν,
          Measure.conv_comm ν (ENNReal.ofReal (1 - a) • (U_out ∗ σ)), Measure.conv_smul_left,
          Measure.conv_comm (U_out ∗ σ) ν, ← Measure.conv_assoc]
      have h1 : concFunc (radConv g ∗ μ.convolutionPower (m + 1)) (2 * δ) ≤
          a + concFunc ((ν ∗ U_out) ∗ σ) (2 * δ) := by
        rw [hrew]
        exact concFunc_convex_le ha_nonneg (by linarith) (by linarith) (ν ∗ ν₀) ((ν ∗ U_out) ∗ σ) _
      have h2 : concFunc ((ν ∗ U_out) ∗ σ) (2 * δ) ≤ concFunc (ν ∗ U_out) (2 * δ) :=
        concFunc_conv_le_left (ν ∗ U_out) σ (2 * δ)
      have h3 : concFunc (ν ∗ U_out) (2 * δ) ≤ (m : ℝ) * Real.exp (-lam) + (2 : ℝ)⁻¹ ^ R := by
        refine concFunc_conv_avg_le ν U_out hU_symm hU_S (by positivity) fun y hy ↦ ?_
        have := isProbabilityMeasure_twoPoint y
        have hstep : ν ∗ twoPoint y = radConv (Fin.snoc g y) ∗ μ.convolutionPower m := by
          dsimp only [ν]
          rw [radConv_snoc, Measure.conv_assoc,
            Measure.conv_comm (μ.convolutionPower m) (twoPoint y), ← Measure.conv_assoc]
        rw [hstep]
        exact ih (k + 1) (by omega) (Fin.snoc g y) (isUnitCubeSep_snoc hg hy)
      have hcast : ((m + 1 : ℕ) : ℝ) * Real.exp (-lam) =
          Real.exp (-lam) + (m : ℝ) * Real.exp (-lam) := by push_cast; ring
      linarith

/-- Arak's unit-cube GAP structural bound for one-dimensional compound Poisson distributions
(proved unconditionally under standard Lean axioms, with explicit constant `C = 30`):
for any rate `α : ℝ≥0`, probability measure `W` on `ℝ`, and scale `δ ≥ 0`, letting
$L = |\log Q(\Pi(\alpha, W), \delta)| + 1$, there exist a rank $1 \le r \le C L$ and generators
$g : \mathrm{Fin}\,r \to \mathbb{R}$ such that
$\alpha W(\mathbb{R} \setminus [\mathrm{Image}(\mathrm{unitCube}(g))]_\delta) \le C L^3$. -/
theorem exists_unitCube_compoundPoisson_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (α : ℝ≥0) (W : Measure ℝ) [IsProbabilityMeasure W] {δ : ℝ}, 0 ≤ δ →
        ∃ (r : ℕ) (g : Fin r → ℝ),
          1 ≤ r ∧
          (r : ℝ) ≤
            C * (|Real.log (concFunc (TauCeti.Probability.compoundPoissonMeasure α W) δ)| + 1) ∧
          (α : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ ≤
            C * (|Real.log (concFunc (TauCeti.Probability.compoundPoissonMeasure α W) δ)| + 1) ^ 3
    := by
  refine ⟨30, by norm_num, fun α W _ δ hδ ↦ ?_⟩
  set F : Measure ℝ := TauCeti.Probability.compoundPoissonMeasure α W
  set Q : ℝ := concFunc F δ
  set L : ℝ := |Real.log Q| + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [abs_nonneg (Real.log Q)]
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun _ ↦ 0, le_rfl, ?_, ?_⟩
    · norm_num; linarith
    · simp only [NNReal.coe_zero, zero_mul]
      positivity
  · have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα
    have hQ_pos : 0 < Q := by
      have h0 : 0 < Real.exp (-(α : ℝ)) := Real.exp_pos _
      have h1 : Real.exp (-(α : ℝ)) ≤ F.real {0} :=
        TauCeti.Probability.exp_neg_le_compoundPoissonMeasure_real_singleton_zero α W
      have h2 : F.real {0} ≤ F.real (Metric.closedBall 0 (δ / 2)) :=
        measureReal_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by linarith)))
      exact h0.trans_le (h1.trans (h2.trans (measureReal_closedBall_le_concFunc F 0 δ)))
    have hQ_le : Q ≤ 1 := concFunc_le_one F δ
    have hlog_nonpos : Real.log Q ≤ 0 := Real.log_nonpos hQ_pos.le hQ_le
    have hL_eq : L = 1 - Real.log Q := by
      dsimp only [L]
      rw [abs_of_nonpos hlog_nonpos]
      ring
    have hQ_eq : Q = Real.exp (1 - L) := by
      rw [show 1 - L = Real.log Q by linarith, Real.exp_log hQ_pos]
    set R : ℕ := Nat.ceil (4 * L)
    have hR_ge : 4 * L ≤ (R : ℝ) := Nat.le_ceil (4 * L)
    have hR_lt : (R : ℝ) < 4 * L + 1 := Nat.ceil_lt_add_one (by linarith)
    have hR_le : (R : ℝ) ≤ 5 * L := by linarith
    have hR_pos_real : (0 : ℝ) < (R : ℝ) := by linarith
    have hR_pos : 0 < R := by exact_mod_cast hR_pos_real
    set γ : ℝ≥0 := (2 * α) / (R : ℝ≥0)
    have hγ_pos : 0 < γ := div_pos (mul_pos two_pos hα_pos) (by exact_mod_cast hR_pos)
    set M : ℝ := 30 * L ^ 3
    set lam : ℝ := 2 * M / (R : ℝ)
    have hlam_pos : 0 < lam := by positivity
    have hex : ∃ r₀ < R, ∃ g₀ : Fin r₀ → ℝ,
        (α : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g₀).image δ)ᶜ ≤ M := by
      by_contra hno
      push Not at hno
      have hW_all : ∀ k < R, ∀ g : Fin k → ℝ,
          lam < (γ : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ := fun k hk g ↦ by
        have hgt := hno k hk g
        have hγ_eq : (γ : ℝ) = 2 * (α : ℝ) / (R : ℝ) := by
          simp [γ]
        rw [hγ_eq, show 2 * (α : ℝ) / (R : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ =
            (2 / (R : ℝ)) * ((α : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ) by ring,
          show lam = (2 / (R : ℝ)) * M by dsimp only [lam]; ring]
        exact mul_lt_mul_of_pos_left hgt (by positivity)
      have hind := concFunc_radConv_conv_pow_le hγ_pos hlam_pos hW_all R 0 (zero_add R)
        Fin.elim0 (isUnitCubeSep_zero δ)
      have hpow_eq :
          (TauCeti.Probability.compoundPoissonMeasure γ (symmJump W)).convolutionPower R =
            F ∗ F.map (fun x ↦ -x) := by
        have := isProbabilityMeasure_symmJump W
        rw [compoundPoissonMeasure_convolutionPower, compoundPoissonMeasure_symmLaw]
        congr 1
        dsimp only [γ]
        exact mul_div_cancel₀ (2 * α) (by exact_mod_cast hR_pos.ne')
      have hQsq_le : Q ^ 2 ≤ (R : ℝ) * Real.exp (-lam) + (2 : ℝ)⁻¹ ^ R := by
        have hsymm := concFunc_sq_le_symm F δ
        have hrad0 : radConv (Fin.elim0 : Fin 0 → ℝ) ∗
            (TauCeti.Probability.compoundPoissonMeasure γ (symmJump W)).convolutionPower R =
            F ∗ F.map (fun x ↦ -x) := by
          rw [hpow_eq]
          simp [radConv, Measure.dirac_zero_conv]
        rw [hrad0] at hind
        exact hsymm.trans hind
      have hQsq_eq : Q ^ 2 = Real.exp (2 - 2 * L) := by
        rw [hQ_eq, ← exp_natCast_mul]
        congr 1
        ring
      have hrhs_exp : (1 / 2) * Q ^ 2 = Real.exp (2 - 2 * L - Real.log 2) := by
        rw [Real.exp_sub (2 - 2 * L) (Real.log 2), ← hQsq_eq,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      have hterm1 : (2 : ℝ)⁻¹ ^ R < (1 / 2) * Q ^ 2 := by
        have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hpow_exp : (2 : ℝ)⁻¹ ^ R = Real.exp (-((R : ℝ) * Real.log 2)) := by
          rw [inv_pow, Real.exp_neg, mul_comm, Real.exp_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        rw [hpow_exp, hrhs_exp, Real.exp_lt_exp]
        nlinarith
      have hterm2 : (R : ℝ) * Real.exp (-lam) < (1 / 2) * Q ^ 2 := by
        have hlam_ge : 12 * L ^ 2 ≤ lam := by
          dsimp only [lam, M]
          rw [le_div_iff₀ hR_pos_real]
          nlinarith
        have hlogR : Real.log (R : ℝ) ≤ (R : ℝ) - 1 := Real.log_le_sub_one_of_pos hR_pos_real
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlhs_exp : (R : ℝ) * Real.exp (-lam) = Real.exp (Real.log (R : ℝ) - lam) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hR_pos_real]
        rw [hlhs_exp, hrhs_exp, Real.exp_lt_exp]
        nlinarith
      linarith
    obtain ⟨r₀, hr₀_lt, g₀, hg₀⟩ := hex
    rcases eq_or_ne r₀ 0 with rfl | hr₀
    · refine ⟨1, fun _ ↦ 0, le_rfl, by norm_num; linarith, ?_⟩
      have hsub : (SymmGAP.unitCube g₀).image ⊆
          (SymmGAP.unitCube (fun _ : Fin 1 ↦ (0 : ℝ))).image := by
        rintro x ⟨m, _, rfl⟩
        exact ⟨0, (SymmGAP.unitCube _).zero_mem_box, by simp⟩
      have hcompl : (closedNhbd (SymmGAP.unitCube (fun _ : Fin 1 ↦ (0 : ℝ))).image δ)ᶜ ⊆
          (closedNhbd (SymmGAP.unitCube g₀).image δ)ᶜ :=
        Set.compl_subset_compl.mpr (closedNhbd_mono_set hsub δ)
      have hmono : W.real (closedNhbd (SymmGAP.unitCube (fun _ : Fin 1 ↦ (0 : ℝ))).image δ)ᶜ ≤
          W.real (closedNhbd (SymmGAP.unitCube g₀).image δ)ᶜ :=
        measureReal_mono hcompl
      exact (mul_le_mul_of_nonneg_left hmono α.coe_nonneg).trans hg₀
    · refine ⟨r₀, g₀, Nat.one_le_iff_ne_zero.mpr hr₀, ?_, hg₀⟩
      have hr₀_real : (r₀ : ℝ) < (R : ℝ) := by exact_mod_cast hr₀_lt
      linarith

end ProbabilityTheory
