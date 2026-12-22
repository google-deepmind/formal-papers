/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.InformationTheory.Divergence.AlphaDivergence.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Bernoulli Hellinger Inversion, Randomized Channels, and Composition-Product Disintegration

Squared Hellinger dominance by Kullback–Leibler divergence on finite measures, exact Hellinger
affinity and squared Hellinger distance formulas for Bernoulli laws on `Bool`, sharp quadratic
lower inversion of Bernoulli means under squared Hellinger budgets, expectation contraction via
randomized Bernoulli Markov kernels across squared Hellinger, Kullback–Leibler, and Csiszár
$f$-divergences, and conditional disintegration of Hellinger affinity and squared Hellinger
distance over shared-base composition products $\mu \otimes \kappa$ and $\mu \otimes \eta$. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `InformationTheory.bernoulliHellingerLower`: truncated quadratic lower-inversion function
  $\max(\sqrt{b} - \sqrt{2B}, 0)^2$ bounding a target Bernoulli success probability from below
  under a squared Hellinger budget.
* `InformationTheory.bernoulliResponseKernel`,
  `InformationTheory.instIsMarkovKernelBernoulliResponseKernel`: randomized `[0, 1]`-valued
  Bernoulli Markov kernel $\omega \mapsto \mathrm{Ber}(\varphi(\omega))$ on `Bool`.

## Main results

* `InformationTheory.ehellingerSq_le_half_klDiv`, `InformationTheory.ehellingerSq_le_klDiv`,
  `InformationTheory.toReal_ehellingerSq_le_toReal_klDiv`: squared Hellinger distance bounded by
  half (and all) of Kullback–Leibler divergence for finite measures.
* `InformationTheory.ehellingerAffinity_bernoulliMeasure`,
  `InformationTheory.toReal_ehellingerAffinity_bernoulliMeasure`,
  `InformationTheory.ehellingerSq_bernoulliMeasure`,
  `InformationTheory.toReal_ehellingerSq_bernoulliMeasure`,
  `InformationTheory.toReal_ehellingerSq_bernoulliMeasure_eq_half_sum_sq`: closed-form Hellinger
  affinity and squared Hellinger distance between Bernoulli probability measures.
* `InformationTheory.bernoulliHellingerLower_nonneg`,
  `InformationTheory.bernoulliHellingerLower_zero_right`,
  `InformationTheory.bernoulliHellingerLower_zero_left`,
  `InformationTheory.bernoulliHellingerLower_mono_right`,
  `InformationTheory.bernoulliHellingerLower_antitone_left`,
  `InformationTheory.bernoulli_hellinger_inversion`,
  `InformationTheory.bernoulliHellingerLower_le`: boundary, monotonicity/antitonicity, and lower
  inversion inequalities on Bernoulli means under squared Hellinger bounds.
* `InformationTheory.integral_coe_unitInterval_mem`,
  `InformationTheory.bernoulliResponseKernel_comp_measure`,
  `InformationTheory.toReal_ehellingerSq_comp_right_le`,
  `InformationTheory.ehellingerSq_comp_right_le`,
  `InformationTheory.toReal_ehellingerSq_bernoulli_integral_le`,
  `InformationTheory.ehellingerSq_bernoulli_integral_le`,
  `InformationTheory.klDiv_bernoulli_integral_le`,
  `InformationTheory.fDiv_bernoulli_integral_le`: marginal mixture identity for
  `bernoulliResponseKernel` and unconditional expectation contraction across squared Hellinger,
  Kullback–Leibler, and Csiszár $f$-divergences.
* `InformationTheory.ehellingerAffinity_compProd_right`,
  `InformationTheory.ehellingerSq_compProd_right`,
  `InformationTheory.toReal_ehellingerSq_compProd_right`,
  `InformationTheory.toReal_ehellingerSq_compProd_prod`: conditional disintegration of Hellinger
  affinity and squared Hellinger distance on shared-marginal composition products.

## References

* Friedrich Liese and Igor Vajda, *On Divergences and Informations in Statistics and Information
  Theory*, IEEE Transactions on Information Theory **52** (2006), no. 10, 4394–4412,
  doi:10.1109/tit.2006.881731.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities*, Oxford
  University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund, *Instantiating Bayesian CVaR lower
  bounds in Interactive Decision Making Problems*, arXiv:2604.12519 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

/-! ### Squared Hellinger vs. Kullback–Leibler bounds on finite measures -/

section HellingerKLBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- For finite measures $\mu$ and $\nu$, the normalized squared Hellinger distance satisfies
$H^2(\mu, \nu) \le \frac{1}{2} D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem ehellingerSq_le_half_klDiv : ehellingerSq μ ν ≤ 2⁻¹ * klDiv μ ν := by
  have h2 : 2 * ehellingerSq μ ν ≤ klDiv μ ν :=
    two_mul_ehellingerSq_eq_ofReal_hellingerSq.trans_le (ofReal_hellingerSq_le_klDiv μ ν)
  calc
    ehellingerSq μ ν = 2⁻¹ * (2 * ehellingerSq μ ν) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * klDiv μ ν := mul_le_mul_of_nonneg_left h2 zero_le

/-- For finite measures $\mu$ and $\nu$, the normalized squared Hellinger distance satisfies
$H^2(\mu, \nu) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem ehellingerSq_le_klDiv : ehellingerSq μ ν ≤ klDiv μ ν := by
  have hinv : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 one_le_two
  exact ehellingerSq_le_half_klDiv.trans
    ((mul_le_mul_of_nonneg_right hinv zero_le).trans_eq (one_mul _))

/-- When $D_{\mathrm{KL}}(\mu \Vert \nu) < \infty$ for finite measures $\mu$ and $\nu$, the
real-valued squared Hellinger distance is at most the real-valued Kullback–Leibler divergence. -/
theorem toReal_ehellingerSq_le_toReal_klDiv (hkl : klDiv μ ν ≠ ∞) :
    (ehellingerSq μ ν).toReal ≤ (klDiv μ ν).toReal :=
  ENNReal.toReal_mono hkl ehellingerSq_le_klDiv

end HellingerKLBounds

/-! ### Exact Bernoulli Hellinger formulas and quadratic lower inversion -/

section BernoulliHellinger

private lemma ehellingerAffinity_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ehellingerAffinity μ ν ≤ 1 := by
  rw [ehellingerAffinity_def]
  exact hellingerIntegral_le_one (by norm_num)

private lemma ehellingerSq_eq_one_sub_ehellingerAffinity {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ehellingerSq μ ν = 1 - ehellingerAffinity μ ν :=
  ENNReal.eq_sub_of_add_eq
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ehellingerAffinity_le_one μ ν))
    ehellingerSq_add_ehellingerAffinity

private lemma bernoulliMeasure_true_eq_ofReal (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
    ENNReal.ofReal_eq_coe_nnreal p.property.1]
  rfl

private lemma bernoulliMeasure_false_eq_ofReal (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 p.property.2)]
  rfl

private lemma ofReal_rpow_half_mul_ofReal_rpow_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) * ENNReal.ofReal b ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (a * b)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hb (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg a), ← Real.sqrt_mul ha]

/-- Exact Hellinger affinity between Bernoulli probability measures on `Bool`:
$H_{1/2}(\mathrm{Ber}(p) \Vert \mathrm{Ber}(q)) = \sqrt{pq} + \sqrt{(1 - p)(1 - q)}$. -/
theorem ehellingerAffinity_bernoulliMeasure (p q : unitInterval) :
    ehellingerAffinity (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (Real.sqrt ((p : ℝ) * q) + Real.sqrt ((1 - (p : ℝ)) * (1 - q))) := by
  rw [ehellingerAffinity_def,
    hellingerIntegral_fintype (bernoulliMeasure true false p) (by norm_num) (by norm_num),
    Fintype.sum_bool]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12, bernoulliMeasure_true_eq_ofReal, bernoulliMeasure_true_eq_ofReal,
    bernoulliMeasure_false_eq_ofReal, bernoulliMeasure_false_eq_ofReal,
    ofReal_rpow_half_mul_ofReal_rpow_half p.property.1 q.property.1,
    ofReal_rpow_half_mul_ofReal_rpow_half (sub_nonneg.2 p.property.2) (sub_nonneg.2 q.property.2),
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

/-- Real-valued Hellinger affinity between Bernoulli probability measures on `Bool`. -/
theorem toReal_ehellingerAffinity_bernoulliMeasure (p q : unitInterval) :
    (ehellingerAffinity (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal =
      Real.sqrt ((p : ℝ) * q) + Real.sqrt ((1 - (p : ℝ)) * (1 - q)) := by
  rw [ehellingerAffinity_bernoulliMeasure,
    ENNReal.toReal_ofReal (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

/-- Extended squared Hellinger distance between Bernoulli probability measures on `Bool`:
$H^2(\mathrm{Ber}(p), \mathrm{Ber}(q)) = 1 - \sqrt{pq} - \sqrt{(1 - p)(1 - q)}$. -/
theorem ehellingerSq_bernoulliMeasure (p q : unitInterval) :
    ehellingerSq (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (1 - Real.sqrt ((p : ℝ) * q) - Real.sqrt ((1 - (p : ℝ)) * (1 - q))) := by
  let P := bernoulliMeasure true false p
  let Q := bernoulliMeasure true false q
  rw [show ehellingerSq (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ehellingerSq P Q from rfl,
    ehellingerSq_eq_one_sub_ehellingerAffinity P Q, ehellingerAffinity_bernoulliMeasure]
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [h1, ← ENNReal.ofReal_sub _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  congr 1; ring

/-- Real-valued squared Hellinger distance between Bernoulli probability measures on `Bool` in
complement-affinity form $1 - \sqrt{pq} - \sqrt{(1 - p)(1 - q)}$. -/
theorem toReal_ehellingerSq_bernoulliMeasure (p q : unitInterval) :
    (ehellingerSq (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal =
      1 - Real.sqrt ((p : ℝ) * q) - Real.sqrt ((1 - (p : ℝ)) * (1 - q)) := by
  let P := bernoulliMeasure true false p
  let Q := bernoulliMeasure true false q
  rw [show ehellingerSq (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ehellingerSq P Q from rfl,
    ehellingerSq_eq_one_sub_ehellingerAffinity P Q,
    ENNReal.toReal_sub_of_le (ehellingerAffinity_le_one P Q) ENNReal.one_ne_top,
    ENNReal.toReal_one, toReal_ehellingerAffinity_bernoulliMeasure]
  ring

/-- Real-valued squared Hellinger distance between Bernoulli probability measures on `Bool` as
half the sum of squared root-probability differences
$\frac{1}{2}((\sqrt{p} - \sqrt{q})^2 + (\sqrt{1 - p} - \sqrt{1 - q})^2)$. -/
theorem toReal_ehellingerSq_bernoulliMeasure_eq_half_sum_sq (p q : unitInterval) :
    (ehellingerSq (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal =
      ((Real.sqrt (p : ℝ) - Real.sqrt (q : ℝ)) ^ 2 +
        (Real.sqrt (1 - (p : ℝ)) - Real.sqrt (1 - (q : ℝ))) ^ 2) / 2 := by
  rw [toReal_ehellingerSq_bernoulliMeasure, Real.sqrt_mul p.property.1,
    Real.sqrt_mul (sub_nonneg.2 p.property.2)]
  have hp := Real.sq_sqrt p.property.1
  have hq := Real.sq_sqrt q.property.1
  have hp1 := Real.sq_sqrt (sub_nonneg.2 p.property.2)
  have hq1 := Real.sq_sqrt (sub_nonneg.2 q.property.2)
  nlinarith

/-- Truncated quadratic lower-inversion function
$\underline{\mathrm{bh}}(B, b) = \max(\sqrt{b} - \sqrt{2B}, 0)^2$ bounding a target Bernoulli
parameter $a$ from below given reference parameter $b$ and squared Hellinger budget $B$. -/
noncomputable def bernoulliHellingerLower (B b : ℝ) : ℝ :=
  (max (Real.sqrt b - Real.sqrt (2 * B)) 0) ^ 2

/-- Definitional unfolding of `bernoulliHellingerLower`. -/
theorem bernoulliHellingerLower_def (B b : ℝ) :
    bernoulliHellingerLower B b = (max (Real.sqrt b - Real.sqrt (2 * B)) 0) ^ 2 := by rfl

/-- `bernoulliHellingerLower` is everywhere nonnegative. -/
theorem bernoulliHellingerLower_nonneg (B b : ℝ) : 0 ≤ bernoulliHellingerLower B b :=
  sq_nonneg _

/-- At reference parameter $b = 0$, `bernoulliHellingerLower B 0` vanishes for every $B$. -/
@[simp, grind =]
theorem bernoulliHellingerLower_zero_right (B : ℝ) : bernoulliHellingerLower B 0 = 0 := by
  rw [bernoulliHellingerLower_def, Real.sqrt_zero, zero_sub,
    max_eq_right (neg_nonpos.2 (Real.sqrt_nonneg _)), zero_pow two_ne_zero]

/-- At zero divergence budget $B = 0$, `bernoulliHellingerLower 0 b = b` for all $b \ge 0$. -/
@[simp, grind =]
theorem bernoulliHellingerLower_zero_left {b : ℝ} (hb : 0 ≤ b) :
    bernoulliHellingerLower 0 b = b := by
  rw [bernoulliHellingerLower_def, mul_zero, Real.sqrt_zero, sub_zero,
    max_eq_left (Real.sqrt_nonneg b), Real.sq_sqrt hb]

/-- For fixed budget $B \in \mathbb{R}$, `bernoulliHellingerLower B` is monotone in the reference
parameter $b$. -/
theorem bernoulliHellingerLower_mono_right (B : ℝ) : Monotone (bernoulliHellingerLower B) := by
  intro b₁ b₂ hb
  rw [bernoulliHellingerLower_def, bernoulliHellingerLower_def]
  have hmax : max (Real.sqrt b₁ - Real.sqrt (2 * B)) 0 ≤
      max (Real.sqrt b₂ - Real.sqrt (2 * B)) 0 :=
    max_le_max_right 0 (sub_le_sub_right (Real.sqrt_le_sqrt hb) _)
  exact pow_le_pow_left₀ (le_max_right _ _) hmax 2

/-- For fixed reference parameter $b \in \mathbb{R}$, `B ↦ bernoulliHellingerLower B b` is
antitone in the divergence budget $B$. -/
theorem bernoulliHellingerLower_antitone_left (b : ℝ) :
    Antitone (fun B ↦ bernoulliHellingerLower B b) := by
  intro B₁ B₂ hB
  dsimp only
  rw [bernoulliHellingerLower_def, bernoulliHellingerLower_def]
  have h2B : 2 * B₁ ≤ 2 * B₂ := mul_le_mul_of_nonneg_left hB zero_le_two
  have hmax : max (Real.sqrt b - Real.sqrt (2 * B₂)) 0 ≤
      max (Real.sqrt b - Real.sqrt (2 * B₁)) 0 :=
    max_le_max_right 0 (sub_le_sub_left (Real.sqrt_le_sqrt h2B) _)
  exact pow_le_pow_left₀ (le_max_right _ _) hmax 2

/-- **Scalar Bernoulli Hellinger lower inversion**: if $a \ge 0$, $B \ge 0$, and
$\frac{1}{2}((\sqrt{a} - \sqrt{b})^2 + (\sqrt{1 - a} - \sqrt{1 - b})^2) \le B$, then
$\max(\sqrt{b} - \sqrt{2B}, 0)^2 \le a$. -/
theorem bernoulli_hellinger_inversion {a b B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hle : ((Real.sqrt a - Real.sqrt b) ^ 2 +
      (Real.sqrt (1 - a) - Real.sqrt (1 - b)) ^ 2) / 2 ≤ B) :
    bernoulliHellingerLower B b ≤ a := by
  have h2B : 0 ≤ 2 * B := mul_nonneg zero_le_two hB
  have hsq : (Real.sqrt b - Real.sqrt a) ^ 2 ≤ Real.sqrt (2 * B) ^ 2 := by
    rw [Real.sq_sqrt h2B]
    have h1 : 0 ≤ (Real.sqrt (1 - a) - Real.sqrt (1 - b)) ^ 2 := sq_nonneg _
    linarith
  have hsub : Real.sqrt b - Real.sqrt a ≤ Real.sqrt (2 * B) :=
    (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg (2 * B))).2
  have hmax : max (Real.sqrt b - Real.sqrt (2 * B)) 0 ≤ Real.sqrt a :=
    max_le (by linarith) (Real.sqrt_nonneg a)
  rw [bernoulliHellingerLower_def, ← Real.sq_sqrt ha]
  exact pow_le_pow_left₀ (le_max_right _ _) hmax 2

/-- **Measure-level Bernoulli Hellinger lower inversion**: if $B \ge 0$ bounds the squared
Hellinger distance $H^2(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le B$ between Bernoulli probability
measures on `Bool`, then $\underline{\mathrm{bh}}(B, q) \le p$. -/
theorem bernoulliHellingerLower_le {p q : unitInterval} {B : ℝ} (hB : 0 ≤ B)
    (hle : (ehellingerSq (bernoulliMeasure true false p)
      (bernoulliMeasure true false q)).toReal ≤ B) :
    bernoulliHellingerLower B (q : ℝ) ≤ (p : ℝ) := by
  rw [toReal_ehellingerSq_bernoulliMeasure_eq_half_sum_sq] at hle
  exact bernoulli_hellinger_inversion p.property.1 hB hle

end BernoulliHellinger

/-! ### Randomized Bernoulli Markov kernels and expectation contraction -/

section BernoulliKernel

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_coe_unitInterval {φ : Ω → unitInterval} (hφ : Measurable φ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    Integrable (fun ω ↦ (φ ω : ℝ)) P := by
  refine Integrable.of_mem_Icc 0 1 (measurable_subtypeVal.comp hφ).aemeasurable ?_
  exact Filter.Eventually.of_forall fun ω ↦ (φ ω).property

/-- For any measurable map $\varphi : \Omega \to [0, 1]$ and probability measure $P$ on $\Omega$,
the expectation $\int \varphi(\omega) \, dP(\omega)$ lies in the unit interval $[0, 1]$. -/
theorem integral_coe_unitInterval_mem (φ : Ω → unitInterval) (hφ : Measurable φ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (∫ ω, (φ ω : ℝ) ∂P) ∈ unitInterval := by
  refine ⟨integral_nonneg fun ω ↦ (φ ω).property.1, ?_⟩
  calc
    ∫ ω, (φ ω : ℝ) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
      integral_mono_ae (integrable_coe_unitInterval hφ P) (integrable_const 1)
        (Filter.Eventually.of_forall fun ω ↦ (φ ω).property.2)
    _ = 1 := by simp

/-- The **randomized Bernoulli Markov kernel** associated with a measurable response function
$\varphi : \Omega \to [0, 1]$, sending each state $\omega \in \Omega$ to the Bernoulli measure
$\mathrm{Ber}(\varphi(\omega))$ on `Bool`. -/
noncomputable def bernoulliResponseKernel (φ : Ω → unitInterval) (hφ : Measurable φ) :
    Kernel Ω Bool where
  toFun ω := bernoulliMeasure true false (φ ω)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hfun : (fun ω ↦ bernoulliMeasure true false (φ ω) s) =
        fun ω ↦ ENNReal.ofReal (φ ω : ℝ) * Measure.dirac true s +
          ENNReal.ofReal (1 - (φ ω : ℝ)) * Measure.dirac false s := by
      ext ω
      rw [bernoulliMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def, ENNReal.smul_def,
        smul_eq_mul, smul_eq_mul, ENNReal.ofReal_eq_coe_nnreal (φ ω).property.1,
        ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 (φ ω).property.2)]
      rfl
    rw [hfun]
    have hm : Measurable fun ω ↦ (φ ω : ℝ) := measurable_subtypeVal.comp hφ
    exact ((ENNReal.measurable_ofReal.comp hm).mul_const _).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hm)).mul_const _)

/-- Function coercion of `bernoulliResponseKernel`. -/
theorem coe_bernoulliResponseKernel (φ : Ω → unitInterval) (hφ : Measurable φ) :
    ⇑(bernoulliResponseKernel φ hφ) = fun ω ↦ bernoulliMeasure true false (φ ω) := by rfl

/-- Pointwise evaluation of `bernoulliResponseKernel` at $\omega \in \Omega$. -/
@[simp, grind =]
theorem bernoulliResponseKernel_apply (φ : Ω → unitInterval) (hφ : Measurable φ) (ω : Ω) :
    bernoulliResponseKernel φ hφ ω = bernoulliMeasure true false (φ ω) := by rfl

/-- `bernoulliResponseKernel φ hφ` is a Markov kernel on `Ω → Bool`. -/
instance instIsMarkovKernelBernoulliResponseKernel (φ : Ω → unitInterval) (hφ : Measurable φ) :
    IsMarkovKernel (bernoulliResponseKernel φ hφ) :=
  ⟨fun ω ↦ by rw [bernoulliResponseKernel_apply]; infer_instance⟩

/-- **Marginal mixture identity for `bernoulliResponseKernel`**: pushing a probability measure $P$
through the randomized Bernoulli kernel $\omega \mapsto \mathrm{Ber}(\varphi(\omega))$ produces the
Bernoulli law $\mathrm{Ber}(\int \varphi \, dP)$. -/
theorem bernoulliResponseKernel_comp_measure (φ : Ω → unitInterval) (hφ : Measurable φ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (bernoulliResponseKernel φ hφ) ∘ₘ P =
      bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂P, integral_coe_unitInterval_mem φ hφ P⟩ := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton b)
    (bernoulliResponseKernel φ hφ).aemeasurable]
  have hint : Integrable (fun ω ↦ (φ ω : ℝ)) P := integrable_coe_unitInterval hφ P
  cases b
  · simp only [bernoulliResponseKernel_apply, bernoulliMeasure_false_eq_ofReal]
    have hint1 : Integrable (fun ω ↦ 1 - (φ ω : ℝ)) P := (integrable_const (1 : ℝ)).sub hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint1
      (Filter.Eventually.of_forall fun ω ↦ sub_nonneg.2 (φ ω).property.2),
      integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul]
  · simp only [bernoulliResponseKernel_apply, bernoulliMeasure_true_eq_ofReal]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ (φ ω).property.1)]

private lemma ehellingerSq_lt_top {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ehellingerSq P Q < ∞ :=
  (le_self_add.trans_eq (ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q))).trans_lt
    ENNReal.one_lt_top

/-- **Data-processing inequality for real-valued squared Hellinger distance**: for probability
measures $P, Q$ and any Markov kernel $\kappa$, $H^2(\kappa \circ P, \kappa \circ Q) \le
H^2(P, Q)$ without any absolute continuity assumption. -/
theorem toReal_ehellingerSq_comp_right_le {Ω' : Type*} [MeasurableSpace Ω']
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    (ehellingerSq (κ ∘ₘ P) (κ ∘ₘ Q)).toReal ≤ (ehellingerSq P Q).toReal := by
  have h := PaperLib.InformationTheory.deltaDiv_comp_right_le
    (δ := 1 / 2) ⟨by norm_num, by norm_num⟩ P Q κ
  rw [PaperLib.InformationTheory.deltaDiv_half_eq_four_mul_toReal_ehellingerSq,
    PaperLib.InformationTheory.deltaDiv_half_eq_four_mul_toReal_ehellingerSq] at h
  linarith

/-- **Data-processing inequality for extended squared Hellinger distance**: for probability
measures $P, Q$ and any Markov kernel $\kappa$, $H^2(\kappa \circ P, \kappa \circ Q) \le
H^2(P, Q)$ in $[0, \infty]$. -/
theorem ehellingerSq_comp_right_le {Ω' : Type*} [MeasurableSpace Ω']
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    ehellingerSq (κ ∘ₘ P) (κ ∘ₘ Q) ≤ ehellingerSq P Q := by
  rw [← ENNReal.ofReal_toReal (ehellingerSq_lt_top (κ ∘ₘ P) (κ ∘ₘ Q)).ne,
    ← ENNReal.ofReal_toReal (ehellingerSq_lt_top P Q).ne]
  exact ENNReal.ofReal_le_ofReal (toReal_ehellingerSq_comp_right_le P Q κ)

/-- **Bernoulli expectation contraction for real-valued squared Hellinger distance**: for any
measurable $\varphi : \Omega \to [0, 1]$ and probability measures $P, Q$ on $\Omega$ (with no
$P \ll Q$ requirement),
$H^2(\mathrm{Ber}(\int \varphi \, dP), \mathrm{Ber}(\int \varphi \, dQ)) \le H^2(P, Q)$. -/
theorem toReal_ehellingerSq_bernoulli_integral_le (φ : Ω → unitInterval) (hφ : Measurable φ)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (ehellingerSq
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂P, integral_coe_unitInterval_mem φ hφ P⟩)
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂Q,
        integral_coe_unitInterval_mem φ hφ Q⟩)).toReal ≤
      (ehellingerSq P Q).toReal := by
  rw [← bernoulliResponseKernel_comp_measure φ hφ P,
    ← bernoulliResponseKernel_comp_measure φ hφ Q]
  exact toReal_ehellingerSq_comp_right_le P Q (bernoulliResponseKernel φ hφ)

/-- **Bernoulli expectation contraction for extended squared Hellinger distance**: for any
measurable $\varphi : \Omega \to [0, 1]$ and probability measures $P, Q$ on $\Omega$,
$H^2(\mathrm{Ber}(\int \varphi \, dP), \mathrm{Ber}(\int \varphi \, dQ)) \le H^2(P, Q)$. -/
theorem ehellingerSq_bernoulli_integral_le (φ : Ω → unitInterval) (hφ : Measurable φ)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ehellingerSq
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂P, integral_coe_unitInterval_mem φ hφ P⟩)
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂Q,
        integral_coe_unitInterval_mem φ hφ Q⟩) ≤
      ehellingerSq P Q := by
  rw [← bernoulliResponseKernel_comp_measure φ hφ P,
    ← bernoulliResponseKernel_comp_measure φ hφ Q]
  exact ehellingerSq_comp_right_le P Q (bernoulliResponseKernel φ hφ)

/-- **Bernoulli expectation contraction for Kullback–Leibler divergence**: for any measurable
$\varphi : \Omega \to [0, 1]$ and probability measures $P, Q$ on $\Omega$,
$D_{\mathrm{KL}}(\mathrm{Ber}(\int \varphi \, dP) \Vert \mathrm{Ber}(\int \varphi \, dQ)) \le
D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem klDiv_bernoulli_integral_le (φ : Ω → unitInterval) (hφ : Measurable φ)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂P, integral_coe_unitInterval_mem φ hφ P⟩)
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂Q,
        integral_coe_unitInterval_mem φ hφ Q⟩) ≤
      klDiv P Q := by
  rw [← bernoulliResponseKernel_comp_measure φ hφ P,
    ← bernoulliResponseKernel_comp_measure φ hφ Q]
  exact klDiv_comp_right_le P Q (bernoulliResponseKernel φ hφ)

/-- **Bernoulli expectation contraction for Csiszár $f$-divergences**: for any convex generator
$f$ on $(0, \infty)$ normalized by $f(1) = 0$, measurable $\varphi : \Omega \to [0, 1]$, and
probability measures $P, Q$ on $\Omega$,
$D_f(\mathrm{Ber}(\int \varphi \, dP) \Vert \mathrm{Ber}(\int \varphi \, dQ)) \le D_f(P \Vert Q)$.
-/
theorem fDiv_bernoulli_integral_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (φ : Ω → unitInterval) (hφ : Measurable φ)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    fDiv f
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂P, integral_coe_unitInterval_mem φ hφ P⟩)
      (bernoulliMeasure true false ⟨∫ ω, (φ ω : ℝ) ∂Q,
        integral_coe_unitInterval_mem φ hφ Q⟩) ≤
      fDiv f P Q := by
  rw [← bernoulliResponseKernel_comp_measure φ hφ P,
    ← bernoulliResponseKernel_comp_measure φ hφ Q]
  exact fDiv_comp_right_le hf hf1 P Q (bernoulliResponseKernel φ hφ)

end BernoulliKernel

/-! ### Conditional disintegration of Hellinger affinity and distance on composition products -/

section CompProdDisintegration

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace.CountableOrCountablyGenerated α β]

private lemma ehellingerAffinity_kernel_eq_lintegral_rnDeriv
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] (a : α) :
    ehellingerAffinity (κ a) (η a) = ∫⁻ b, (κ.rnDeriv η a b) ^ (1 / 2 : ℝ) ∂(η a) := by
  rw [ehellingerAffinity_def, hellingerIntegral_of_pos_of_le_one (by norm_num) (by norm_num)]
  refine lintegral_congr_ae ?_
  filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := a)] with b hb
  rw [hb]

private lemma measurable_ehellingerAffinity_kernel
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a ↦ ehellingerAffinity (κ a) (η a) := by
  have hfun : (fun a ↦ ehellingerAffinity (κ a) (η a)) =
      fun a ↦ ∫⁻ b, (κ.rnDeriv η a b) ^ (1 / 2 : ℝ) ∂(η a) :=
    funext (ehellingerAffinity_kernel_eq_lintegral_rnDeriv κ η)
  rw [hfun]
  exact ((Kernel.measurable_rnDeriv κ η).pow_const (1 / 2 : ℝ)).lintegral_kernel_prod_right

private lemma measurable_ehellingerSq_kernel
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable fun a ↦ ehellingerSq (κ a) (η a) := by
  have hsq_eq : (fun a ↦ ehellingerSq (κ a) (η a)) =
      fun a ↦ 1 - ehellingerAffinity (κ a) (η a) :=
    funext fun a ↦ ehellingerSq_eq_one_sub_ehellingerAffinity (κ a) (η a)
  rw [hsq_eq]
  exact measurable_const.sub (measurable_ehellingerAffinity_kernel κ η)

/-- **Conditional disintegration of Hellinger affinity on composition products**: for a probability
measure $\mu$ on $\alpha$ and Markov kernels $\kappa, \eta : \mathrm{Kernel}\,\alpha\,\beta$ under
`CountableOrCountablyGenerated α β`,
$H_{1/2}(\mu \otimes \kappa \Vert \mu \otimes \eta) =
\int H_{1/2}(\kappa(a) \Vert \eta(a)) \, d\mu(a)$. -/
theorem ehellingerAffinity_compProd_right (μ : Measure α) [IsProbabilityMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ehellingerAffinity (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, ehellingerAffinity (κ a) (η a) ∂μ := by
  have hm : Measurable fun p : α × β ↦ (κ.rnDeriv η p.1 p.2) ^ (1 / 2 : ℝ) :=
    (Kernel.measurable_rnDeriv κ η).pow_const (1 / 2 : ℝ)
  rw [ehellingerAffinity_def, hellingerIntegral_of_pos_of_le_one (by norm_num) (by norm_num)]
  have hcongr : (∫⁻ p, ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p) ^ (1 / 2 : ℝ) ∂(μ ⊗ₘ η)) =
      ∫⁻ p, (κ.rnDeriv η p.1 p.2) ^ (1 / 2 : ℝ) ∂(μ ⊗ₘ η) := by
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
    rw [hp]
  rw [hcongr, Measure.lintegral_compProd hm]
  exact lintegral_congr fun a ↦ (ehellingerAffinity_kernel_eq_lintegral_rnDeriv κ η a).symm

/-- **Conditional disintegration of extended squared Hellinger distance on composition products**:
$H^2(\mu \otimes \kappa, \mu \otimes \eta) = \int H^2(\kappa(a), \eta(a)) \, d\mu(a)$. -/
theorem ehellingerSq_compProd_right (μ : Measure α) [IsProbabilityMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ehellingerSq (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, ehellingerSq (κ a) (η a) ∂μ := by
  have hm_sq : Measurable fun a ↦ ehellingerSq (κ a) (η a) :=
    measurable_ehellingerSq_kernel κ η
  have hsum : (∫⁻ a, ehellingerSq (κ a) (η a) ∂μ) +
      ehellingerAffinity (μ ⊗ₘ κ) (μ ⊗ₘ η) = 1 := by
    rw [ehellingerAffinity_compProd_right, ← lintegral_add_left hm_sq]
    have h1 : (fun a ↦ ehellingerSq (κ a) (η a) + ehellingerAffinity (κ a) (η a)) =
        fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun _ ↦ ehellingerSq_add_ehellingerAffinity
    rw [h1, lintegral_const, measure_univ, mul_one]
  have haff_ne_top : ehellingerAffinity (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (ehellingerAffinity_le_one (μ ⊗ₘ κ) (μ ⊗ₘ η))
  exact (ENNReal.add_left_inj haff_ne_top).1 (ehellingerSq_add_ehellingerAffinity.trans hsum.symm)

/-- **Conditional disintegration of real-valued squared Hellinger distance on composition
products**: $H^2(\mu \otimes \kappa, \mu \otimes \eta) =
\int H^2(\kappa(a), \eta(a)) \, d\mu(a)$ as a Bochner integral. -/
theorem toReal_ehellingerSq_compProd_right (μ : Measure α) [IsProbabilityMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (ehellingerSq (μ ⊗ₘ κ) (μ ⊗ₘ η)).toReal = ∫ a, (ehellingerSq (κ a) (η a)).toReal ∂μ := by
  have hm_sq : Measurable fun a ↦ ehellingerSq (κ a) (η a) :=
    measurable_ehellingerSq_kernel κ η
  have hlt_top : ∀ᵐ a ∂μ, ehellingerSq (κ a) (η a) < ∞ :=
    Filter.Eventually.of_forall fun a ↦ ehellingerSq_lt_top (κ a) (η a)
  rw [ehellingerSq_compProd_right, ← integral_toReal hm_sq.aemeasurable hlt_top]

/-- **Product-reference disintegration of real-valued squared Hellinger distance**: for a
probability measure $\mu$ on $\alpha$, Markov kernel $\kappa : \mathrm{Kernel}\,\alpha\,\beta$, and
probability measure $Q$ on $\beta$,
$H^2(\mu \otimes \kappa, \mu \times Q) = \int H^2(\kappa(a), Q) \, d\mu(a)$. -/
theorem toReal_ehellingerSq_compProd_prod (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (Q : Measure β) [IsProbabilityMeasure Q] :
    (ehellingerSq (μ ⊗ₘ κ) (μ.prod Q)).toReal = ∫ a, (ehellingerSq (κ a) Q).toReal ∂μ := by
  rw [← Measure.compProd_const, toReal_ehellingerSq_compProd_right]
  simp

end CompProdDisintegration

end InformationTheory
