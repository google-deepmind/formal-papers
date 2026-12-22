/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Analysis.BanachIdeal.Asplund
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.One
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# $p$-Integral Linear Operators ($1 \le p \le \infty$)

For $1 \le p \le \infty$, a bounded linear operator $T : E \to F$ between complex Banach spaces is
*$p$-integral* ($T \in \mathcal{I}_p(E, F)$) if $\kappa_F \circ T$ factors through the formal
identity $I^\mu_{\infty, p} : L_\infty(\mu) \to L_p(\mu)$ of a probability measure space
$(\Omega, \Sigma, \mu)$ as $\kappa_F \circ T = A \circ I^\mu_{\infty, p} \circ B$, normed by
$\iota_p(T) = \inf \{ \|A\| \|B\| \}$.

## Main declarations

* `MeasureTheory.Lp.inclusionCLM`: canonical inclusion $I^\mu_{q, p} : L_q(\mu) \to L_p(\mu)$ for
  $1 \le p \le q \le \infty$, a norm-one contraction for probability measures.
* `ContinuousLinearMap.IsPIntegralOperator`, `ContinuousLinearMap.pIntegralNorm`: $p$-integral
  operators and the $p$-integral norm $\iota_p$, plus arbitrary-universe pushforward
  `IsPIntegralOperator.of_probabilityMeasure` via `E → ℂ`.
* `ContinuousLinearMap.IsPIntegralOperator.tsum`, `ContinuousLinearMap.pIntegralNorm_tsum_le`:
  weight-balanced `Measure.sum` gluing on sigma probability spaces, triangle inequality, and Banach
  completeness.
* `ContinuousLinearMap.IsPIntegralOperator.mono_exponent`,
  `ContinuousLinearMap.pIntegralNorm_mono_exponent`,
  `ContinuousLinearMap.IsPIntegralOperator.isWeaklyCompact`: monotonicity in $p$ and weak
  compactness for $1 \le p < \infty$.
* `ContinuousLinearMap.pIntegralIdeal`, `ContinuousLinearMap.pIntegralNormedIdeal`,
  `ContinuousLinearMap.pIntegralBanachIdeal`: the Banach operator ideal $(\mathcal{I}_p, \iota_p)$,
  together with self-duality $(\mathcal{I}_1, \iota_1)^{\mathrm{dual}} = (\mathcal{I}_1, \iota_1)$
  and positive/negative witnesses on `ℂ` and `ℓ¹(ℕ, ℂ)`.

## References

* J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators*, Cambridge Univ. Press,
  1995, §§5.1, 5.5, 5.15.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u v w

namespace MeasureTheory.Lp

section InclusionCLM

variable {α : Type*} (𝕜 : Type*) [RCLike 𝕜] {mα : MeasurableSpace α} (μ : Measure α)
  [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private lemma inv_toReal_sub_nonneg (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  rw [sub_nonneg]
  rcases eq_or_ne q ∞ with rfl | hq
  · simp [one_div]
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' (ne_top_of_le_ne_top hq hpq)
    exact one_div_le_one_div_of_le hp0 (ENNReal.toReal_mono hq hpq)

/-- Canonical formal inclusion $I^\mu_{q, p} : L_q(\mu) \to L_p(\mu)$ for $1 \le p \le q \le \infty$
on a finite measure space. -/
def inclusionCLM (hpq : p ≤ q) : Lp 𝕜 q μ →L[𝕜] Lp 𝕜 p μ :=
  LinearMap.mkContinuous
    { toFun f := ((Lp.memLp f).mono_exponent hpq).toLp f
      map_add' f g := by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        filter_upwards [((Lp.memLp f).mono_exponent hpq).coeFn_toLp,
          ((Lp.memLp g).mono_exponent hpq).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent hpq).toLp f)
            (((Lp.memLp g).mono_exponent hpq).toLp g),
          Lp.coeFn_add f g] with ω hf hg hadd hfg
        rw [hadd, Pi.add_apply, hf, hg, hfg, Pi.add_apply]
      map_smul' c f := by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        filter_upwards [((Lp.memLp f).mono_exponent hpq).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hpq).toLp f),
          Lp.coeFn_smul c f] with ω hf hsm hcf
        rw [RingHom.id_apply, hsm, Pi.smul_apply, hf, hcf, Pi.smul_apply] }
    ((μ Set.univ).toReal ^ (1 / p.toReal - 1 / q.toReal)) fun f ↦ by
      have hexp := inv_toReal_sub_nonneg (p := p) (q := q) hpq
      have hfin : (μ Set.univ) ^ (1 / p.toReal - 1 / q.toReal) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ Set.univ)
      have hbound : eLpNorm (f : α → 𝕜) p μ ≤
          eLpNorm (f : α → 𝕜) q μ * (μ Set.univ) ^ (1 / p.toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f)
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      calc ENNReal.toReal (eLpNorm (f : α → 𝕜) p μ)
          ≤ ENNReal.toReal
              (eLpNorm (f : α → 𝕜) q μ * (μ Set.univ) ^ (1 / p.toReal - 1 / q.toReal)) :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfin) hbound
        _ = (μ Set.univ).toReal ^ (1 / p.toReal - 1 / q.toReal) *
              ENNReal.toReal (eLpNorm (f : α → 𝕜) q μ) := by
            simp only [ENNReal.toReal_mul, ENNReal.toReal_rpow]; ring

variable {𝕜 μ}

/-- Representative of `inclusionCLM`. -/
theorem inclusionCLM_coeFn (hpq : p ≤ q) (f : Lp 𝕜 q μ) :
    (inclusionCLM 𝕜 μ hpq f : α → 𝕜) =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq)

/-- Reflexive inclusion is the identity on `Lp`. -/
@[simp]
theorem inclusionCLM_refl :
    inclusionCLM 𝕜 μ (le_refl p) = ContinuousLinearMap.id 𝕜 (Lp 𝕜 p μ) := by
  ext1 f; exact Lp.ext (inclusionCLM_coeFn (le_refl p) f)

/-- Composition of `Lp` inclusions. -/
@[simp]
theorem inclusionCLM_comp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpq : p ≤ q) (hqr : q ≤ r) :
    (inclusionCLM 𝕜 μ hpq).comp (inclusionCLM 𝕜 μ hqr) = inclusionCLM 𝕜 μ (hpq.trans hqr) := by
  ext1 f
  exact Lp.ext (((inclusionCLM_coeFn hpq _).trans (inclusionCLM_coeFn hqr f)).trans
    (inclusionCLM_coeFn (hpq.trans hqr) f).symm)

/-- Operator norm bound for `inclusionCLM` on any finite measure space. -/
theorem norm_inclusionCLM_le_finite (hpq : p ≤ q) :
    ‖inclusionCLM 𝕜 μ hpq‖ ≤ (μ Set.univ).toReal ^ (1 / p.toReal - 1 / q.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg ENNReal.toReal_nonneg _) _

/-- On a probability space, `inclusionCLM` has operator norm at most `1`. -/
theorem norm_inclusionCLM_le [IsProbabilityMeasure μ] (hpq : p ≤ q) :
    ‖inclusionCLM 𝕜 μ hpq‖ ≤ 1 := by
  have h := norm_inclusionCLM_le_finite (𝕜 := 𝕜) (μ := μ) hpq
  simpa [measure_univ] using h

/-- On a probability space, `inclusionCLM` has operator norm equal to `1`. -/
@[simp]
theorem norm_inclusionCLM [IsProbabilityMeasure μ] (hpq : p ≤ q) :
    ‖inclusionCLM 𝕜 μ hpq‖ = 1 := by
  refine le_antisymm (norm_inclusionCLM_le hpq) ?_
  have : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have h1q : ‖Lp.const q μ (1 : 𝕜)‖ = 1 := by
    rw [Lp.norm_const q μ (1 : 𝕜) hq0, norm_one, measureReal_def, measure_univ, ENNReal.toReal_one,
      Real.one_rpow, one_mul]
  have h1p : ‖Lp.const p μ (1 : 𝕜)‖ = 1 := by
    rw [Lp.norm_const p μ (1 : 𝕜) hp0, norm_one, measureReal_def, measure_univ, ENNReal.toReal_one,
      Real.one_rpow, one_mul]
  have himg : inclusionCLM 𝕜 μ hpq (Lp.const q μ (1 : 𝕜)) = Lp.const p μ (1 : 𝕜) :=
    Lp.ext ((inclusionCLM_coeFn hpq _).trans
      ((Lp.coeFn_const q μ (1 : 𝕜)).trans (Lp.coeFn_const p μ (1 : 𝕜)).symm))
  calc (1 : ℝ) = ‖inclusionCLM 𝕜 μ hpq (Lp.const q μ (1 : 𝕜))‖ := by rw [himg, h1p]
    _ ≤ ‖inclusionCLM 𝕜 μ hpq‖ * ‖Lp.const q μ (1 : 𝕜)‖ := (inclusionCLM 𝕜 μ hpq).le_opNorm _
    _ = ‖inclusionCLM 𝕜 μ hpq‖ := by rw [h1q, mul_one]

/-- On a probability space, `inclusionCLM` does not increase the norm. -/
theorem norm_inclusionCLM_apply_le [IsProbabilityMeasure μ] (hpq : p ≤ q) (f : Lp 𝕜 q μ) :
    ‖inclusionCLM 𝕜 μ hpq f‖ ≤ ‖f‖ :=
  ((inclusionCLM 𝕜 μ hpq).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_inclusionCLM_le hpq))

end InclusionCLM

end MeasureTheory.Lp

namespace ContinuousLinearMap

section PIntegralDef

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous linear map `T : E →L[ℂ] F` is **$p$-integral** ($1 \le p \le \infty$) if
$\kappa_F \circ T$ factors as $A \circ I^\mu_{\infty, p} \circ B$ for some probability space
$(\Omega, \Sigma, \mu)$, $B : E \toL[\mathbb{C}] L_\infty(\mu)$, and
$A : L_p(\mu) \toL[\mathbb{C}] F^{**}$. -/
def IsPIntegralOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
    (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B)

/-- Unfolding characterization of `ContinuousLinearMap.IsPIntegralOperator`. -/
theorem isPIntegralOperator_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    T.IsPIntegralOperator p ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
        (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
          A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) :=
  Iff.rfl

/-- The **$p$-integral norm** $\iota_p(T) = \inf \{ \|A\| \|B\| \}$ over all $p$-integral
factorizations $\kappa_F \circ T = A \circ I^\mu_{\infty, p} \circ B$ (returning `0` when `T` is
not $p$-integral). -/
def pIntegralNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) : ℝ :=
  sInf {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
    (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖A‖ * ‖B‖}

/-- Unfolding characterization of `ContinuousLinearMap.pIntegralNorm`. -/
theorem pIntegralNorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    T.pIntegralNorm p =
      sInf {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ)
        (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
        (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
          A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖A‖ * ‖B‖} :=
  rfl

private lemma bddBelow_pIntegralSet (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    BddBelow {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
      (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
        A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖A‖ * ‖B‖} :=
  ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; positivity⟩

/-- Every $p$-integral norm is nonnegative. -/
theorem pIntegralNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E →L[ℂ] F) :
    0 ≤ T.pIntegralNorm p := by
  by_cases hT : T.IsPIntegralOperator p
  · obtain ⟨Ω, mΩ, μ, hμ, A, B, h⟩ := hT
    exact le_csInf ⟨_, Ω, mΩ, μ, hμ, A, B, h, rfl⟩
      (by rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; positivity)
  · have hemp : {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ)
        (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
        (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
          A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖A‖ * ‖B‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨Ω, mΩ, μ, hμ, A, B, h, -⟩
      exact hT ⟨Ω, mΩ, μ, hμ, A, B, h⟩
    rw [pIntegralNorm_def, hemp, Real.sInf_empty]

/-- Any $p$-integral factorization on `Ω : Type u` gives an upper bound on `pIntegralNorm`. -/
theorem pIntegralNorm_le_of_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [hμ : IsProbabilityMeasure μ]
    (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ)
    (h : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B)) :
    T.pIntegralNorm p ≤ ‖A‖ * ‖B‖ := by
  rw [pIntegralNorm_def]
  exact csInf_le (bddBelow_pIntegralSet p T) ⟨Ω, mΩ, μ, hμ, A, B, h, rfl⟩

/-- The operator norm is dominated by the $p$-integral norm for any $p$-integral operator. -/
theorem norm_le_pIntegralNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPIntegralOperator p) : ‖T‖ ≤ T.pIntegralNorm p := by
  obtain ⟨Ω, mΩ, μ, hμ, A, B, h⟩ := hT
  refine le_csInf ⟨_, Ω, mΩ, μ, hμ, A, B, h, rfl⟩ ?_
  rintro _ ⟨Ω', mΩ', μ', hμ', A', B', h', rfl⟩
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hnorm : ‖T x‖ = ‖(NormedSpace.inclusionInDoubleDual ℂ F).comp T x‖ :=
    ((NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).norm_map (T x)).symm
  rw [hnorm, h', comp_apply, comp_apply]
  calc ‖A' (Lp.inclusionCLM ℂ μ' le_top (B' x))‖
      ≤ ‖A'‖ * ‖Lp.inclusionCLM ℂ μ' le_top (B' x)‖ := A'.le_opNorm _
    _ ≤ ‖A'‖ * ‖B' x‖ :=
        mul_le_mul_of_nonneg_left (Lp.norm_inclusionCLM_apply_le le_top (B' x)) (norm_nonneg _)
    _ ≤ ‖A'‖ * (‖B'‖ * ‖x‖) := mul_le_mul_of_nonneg_left (B'.le_opNorm x) (norm_nonneg _)
    _ = (‖A'‖ * ‖B'‖) * ‖x‖ := by ring

private lemma exists_pushforward_pIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    {Ω' : Type w} [mΩ' : MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (A' : Lp ℂ p μ' →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B' : E →L[ℂ] Lp ℂ ∞ μ')
    (h : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A'.comp ((Lp.inclusionCLM ℂ μ' le_top).comp B')) :
    ∃ (ν : Measure (E → ℂ)) (_ : IsProbabilityMeasure ν)
      (A : Lp ℂ p ν →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ ν),
      (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
        A.comp ((Lp.inclusionCLM ℂ ν le_top).comp B) ∧ ‖A‖ * ‖B‖ ≤ ‖A'‖ * ‖B'‖ := by
  let rep (x : E) : Ω' → ℂ := (Lp.aestronglyMeasurable (B' x)).mk (B' x)
  let Φ : Ω' → (E → ℂ) := fun ω x ↦ rep x ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.2 fun x ↦
    (Lp.aestronglyMeasurable (B' x)).stronglyMeasurable_mk.measurable
  let ν : Measure (E → ℂ) := μ'.map Φ
  have hΦ_mp : MeasurePreserving Φ μ' ν := ⟨hΦ_meas, rfl⟩
  let coord (x : E) : (E → ℂ) → ℂ := fun g ↦ g x
  have hcoord_mem (x : E) : MemLp (coord x) ∞ ν :=
    (memLp_map_measure_iff (measurable_pi_apply x).stronglyMeasurable.aestronglyMeasurable
      hΦ_meas.aemeasurable).2
      ((Lp.memLp (B' x)).ae_eq (Lp.aestronglyMeasurable (B' x)).ae_eq_mk)
  let B_fun (x : E) : Lp ℂ ∞ ν := (hcoord_mem x).toLp (coord x)
  have hB_pull (x : E) : Lp.compMeasurePreserving Φ hΦ_mp (B_fun x) = B' x := by
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving (B_fun x) hΦ_mp).trans ?_
    refine (hΦ_mp.quasiMeasurePreserving.ae_eq_comp (hcoord_mem x).coeFn_toLp).trans ?_
    exact (Lp.aestronglyMeasurable (B' x)).ae_eq_mk.symm
  have hB_norm (x : E) : ‖B_fun x‖ = ‖B' x‖ := by
    rw [← Lp.norm_compMeasurePreserving (B_fun x) hΦ_mp, hB_pull x]
  let B : E →L[ℂ] Lp ℂ ∞ ν :=
    LinearMap.mkContinuous
      { toFun := B_fun
        map_add' x y := by
          refine (Lp.isometry_compMeasurePreserving (E := ℂ) (p := ∞) hΦ_mp).injective ?_
          rw [map_add, hB_pull, hB_pull, hB_pull, map_add]
        map_smul' c x := by
          refine (Lp.isometry_compMeasurePreserving (E := ℂ) (p := ∞) hΦ_mp).injective ?_
          rw [RingHom.id_apply]
          have hsm : Lp.compMeasurePreserving Φ hΦ_mp (c • B_fun x) =
              c • Lp.compMeasurePreserving Φ hΦ_mp (B_fun x) :=
            (Lp.compMeasurePreservingₗ ℂ Φ hΦ_mp).map_smul c (B_fun x)
          rw [hsm, hB_pull, hB_pull, map_smul] }
      ‖B'‖ fun x ↦ by
        change ‖B_fun x‖ ≤ ‖B'‖ * ‖x‖
        rw [hB_norm x]; exact B'.le_opNorm x
  have hB_le : ‖B‖ ≤ ‖B'‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  let Jp : Lp ℂ p ν →L[ℂ] Lp ℂ p μ' := (Lp.compMeasurePreservingₗᵢ ℂ Φ hΦ_mp).toContinuousLinearMap
  let A : Lp ℂ p ν →L[ℂ] StrongDual ℂ (StrongDual ℂ F) := A'.comp Jp
  have hA_le : ‖A‖ ≤ ‖A'‖ := by
    refine opNorm_le_bound _ (norm_nonneg A') fun g ↦ ?_
    calc ‖A g‖ = ‖A' (Jp g)‖ := rfl
      _ ≤ ‖A'‖ * ‖Jp g‖ := A'.le_opNorm _
      _ = ‖A'‖ * ‖g‖ := by
          congr 1; exact (Lp.compMeasurePreservingₗᵢ ℂ Φ hΦ_mp).norm_map g
  have hfac : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A.comp ((Lp.inclusionCLM ℂ ν le_top).comp B) := by
    ext1 x
    rw [h, comp_apply, comp_apply, comp_apply, comp_apply]
    change A' (Lp.inclusionCLM ℂ μ' le_top (B' x)) =
      A' (Lp.compMeasurePreserving Φ hΦ_mp (Lp.inclusionCLM ℂ ν le_top (B_fun x)))
    congr 1
    refine Lp.ext ?_
    have h1 : (Lp.inclusionCLM ℂ μ' (le_top : p ≤ ∞) (B' x) : Ω' → ℂ) =ᵐ[μ'] B' x :=
      Lp.inclusionCLM_coeFn (p := p) le_top (B' x)
    have h2 : (B' x : Ω' → ℂ) =ᵐ[μ'] fun ω ↦ B_fun x (Φ ω) :=
      hB_pull x ▸ Lp.coeFn_compMeasurePreserving (B_fun x) hΦ_mp
    have h3 : (fun ω ↦ B_fun x (Φ ω)) =ᵐ[μ']
        fun ω ↦ (Lp.inclusionCLM ℂ ν (le_top : p ≤ ∞) (B_fun x)) (Φ ω) :=
      (hΦ_mp.quasiMeasurePreserving.ae_eq_comp
        (Lp.inclusionCLM_coeFn (p := p) le_top (B_fun x))).symm
    have h4 : (fun ω ↦ (Lp.inclusionCLM ℂ ν (le_top : p ≤ ∞) (B_fun x)) (Φ ω)) =ᵐ[μ']
        Lp.compMeasurePreserving Φ hΦ_mp (Lp.inclusionCLM ℂ ν (le_top : p ≤ ∞) (B_fun x)) :=
      (Lp.coeFn_compMeasurePreserving (Lp.inclusionCLM ℂ ν (le_top : p ≤ ∞) (B_fun x)) hΦ_mp).symm
    exact h1.trans (h2.trans (h3.trans h4))
  exact ⟨ν, inferInstance, A, B, hfac, mul_le_mul hA_le hB_le (norm_nonneg _) (norm_nonneg _)⟩

/-- **Universe pushforward** for $p$-integral operators: a $p$-integral factorization over a
probability space in any universe `w` establishes `IsPIntegralOperator p`. -/
theorem IsPIntegralOperator.of_probabilityMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    {Ω' : Type w} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (A' : Lp ℂ p μ' →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B' : E →L[ℂ] Lp ℂ ∞ μ')
    (h : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A'.comp ((Lp.inclusionCLM ℂ μ' le_top).comp B')) :
    T.IsPIntegralOperator p := by
  obtain ⟨ν, hν, A, B, hfac, -⟩ := exists_pushforward_pIntegral μ' A' B' h
  exact ⟨E → ℂ, inferInstance, ν, hν, A, B, hfac⟩

/-- **Universe pushforward** bound on `pIntegralNorm` for an arbitrary probability space. -/
theorem pIntegralNorm_le_of_probabilityMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    {Ω' : Type w} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (A' : Lp ℂ p μ' →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B' : E →L[ℂ] Lp ℂ ∞ μ')
    (h : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A'.comp ((Lp.inclusionCLM ℂ μ' le_top).comp B')) :
    T.pIntegralNorm p ≤ ‖A'‖ * ‖B'‖ := by
  obtain ⟨ν, _, A, B, hfac, hle⟩ := exists_pushforward_pIntegral μ' A' B' h
  exact (pIntegralNorm_le_of_eq ν A B hfac).trans hle

/-- The zero operator is $p$-integral. -/
@[simp]
theorem isPIntegralOperator_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : E →L[ℂ] F).IsPIntegralOperator p :=
  IsPIntegralOperator.of_probabilityMeasure (Measure.dirac PUnit.unit.{1}) 0 0 (by simp)

/-- The zero operator has $p$-integral norm zero. -/
@[simp]
theorem pIntegralNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : E →L[ℂ] F).pIntegralNorm p = 0 := by
  refine le_antisymm ?_ (pIntegralNorm_nonneg p 0)
  have h := pIntegralNorm_le_of_probabilityMeasure (Measure.dirac PUnit.unit.{1})
    (T := (0 : E →L[ℂ] F)) (p := p) 0 0 (by simp)
  simpa using h

/-- Scalar multiples of $p$-integral operators are $p$-integral. -/
theorem IsPIntegralOperator.smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {T : E →L[ℂ] F}
    (hT : T.IsPIntegralOperator p) : (c • T).IsPIntegralOperator p := by
  obtain ⟨Ω, mΩ, μ, hμ, A, B, h⟩ := hT
  exact ⟨Ω, mΩ, μ, hμ, c • A, B, by ext1 x; simp [DFunLike.congr_fun h x]⟩

/-- Absolute homogeneity of the $p$-integral norm. -/
theorem pIntegralNorm_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {T : E →L[ℂ] F}
    (hT : T.IsPIntegralOperator p) : (c • T).pIntegralNorm p = ‖c‖ * T.pIntegralNorm p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' (norm_pos_iff.2 hc)]
    obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT
    refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩ ?_
    rintro _ ⟨Ω, mΩ, μ, hμ, A, B, hfac, rfl⟩
    rw [div_le_iff₀' (norm_pos_iff.2 hc)]
    calc (c • T).pIntegralNorm p ≤ ‖c • A‖ * ‖B‖ :=
          pIntegralNorm_le_of_eq μ (c • A) B (by ext1 x; simp [DFunLike.congr_fun hfac x])
      _ = ‖c‖ * (‖A‖ * ‖B‖) := by rw [norm_smul]; ring
  · have hcinv : c⁻¹ • (c • T) = T := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT.smul c
    calc ‖c‖ * T.pIntegralNorm p = ‖c‖ * (c⁻¹ • (c • T)).pIntegralNorm p := by rw [hcinv]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * (c • T).pIntegralNorm p) := by
          gcongr
          rw [← div_le_iff₀' (norm_pos_iff.2 (inv_ne_zero hc))]
          refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩ ?_
          rintro _ ⟨Ω, mΩ, μ, hμ, A, B, hfac, rfl⟩
          rw [div_le_iff₀' (norm_pos_iff.2 (inv_ne_zero hc))]
          calc (c⁻¹ • (c • T)).pIntegralNorm p ≤ ‖c⁻¹ • A‖ * ‖B‖ :=
                pIntegralNorm_le_of_eq μ (c⁻¹ • A) B (by
                  ext1 x
                  have hx := DFunLike.congr_fun hfac x
                  simp only [comp_apply, smul_apply, map_smul] at hx ⊢
                  rw [hx])
            _ = ‖c⁻¹‖ * (‖A‖ * ‖B‖) := by rw [norm_smul]; ring
      _ = (c • T).pIntegralNorm p := by
          rw [← mul_assoc, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_mul]

/-- Precomposing a $p$-integral operator with a bounded linear operator preserves $p$-integrality.
-/
theorem IsPIntegralOperator.comp_clm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p)
    (R : D →L[ℂ] E) : (T.comp R).IsPIntegralOperator p := by
  obtain ⟨Ω, mΩ, μ, hμ, A, B, h⟩ := hT
  exact IsPIntegralOperator.of_probabilityMeasure μ A (B.comp R) (by
    ext1 x; simpa only [comp_apply] using DFunLike.congr_fun h (R x))

/-- Postcomposing a $p$-integral operator with a bounded linear operator preserves $p$-integrality.
-/
theorem IsPIntegralOperator.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p)
    (S : F →L[ℂ] G) : (S.comp T).IsPIntegralOperator p := by
  obtain ⟨Ω, mΩ, μ, hμ, A, B, h⟩ := hT
  let S2 : StrongDual ℂ (StrongDual ℂ F) →L[ℂ] StrongDual ℂ (StrongDual ℂ G) :=
    precomp ℂ (precomp ℂ S : StrongDual ℂ G →L[ℂ] StrongDual ℂ F)
  refine ⟨Ω, mΩ, μ, hμ, S2.comp A, B, ?_⟩
  ext x g
  have hx := DFunLike.congr_fun h x
  have hxg := DFunLike.congr_fun hx (g.comp S)
  simpa only [S2, comp_apply, precomp_apply, NormedSpace.dual_def] using hxg

/-- Ideal norm bound for two-sided composition of a $p$-integral operator. -/
theorem pIntegralNorm_comp_le {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : F →L[ℂ] G) {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p) (R : D →L[ℂ] E) :
    (S.comp (T.comp R)).pIntegralNorm p ≤ ‖S‖ * T.pIntegralNorm p * ‖R‖ := by
  rcases eq_or_ne ‖S‖ 0 with hS | hS
  · have hS0 : S = 0 := norm_eq_zero.1 hS; simp [hS0]
  rcases eq_or_ne ‖R‖ 0 with hR | hR
  · have hR0 : R = 0 := norm_eq_zero.1 hR; simp [hR0]
  have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS)
  have hRpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg R) (Ne.symm hR)
  rw [mul_assoc, ← div_le_iff₀' hSpos, ← div_le_iff₀ hRpos]
  obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT
  refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩ ?_
  rintro _ ⟨Ω, mΩ, μ, hμ, A, B, hfac, rfl⟩
  rw [div_le_iff₀ hRpos, div_le_iff₀' hSpos]
  let S2 : StrongDual ℂ (StrongDual ℂ F) →L[ℂ] StrongDual ℂ (StrongDual ℂ G) :=
    precomp ℂ (precomp ℂ S : StrongDual ℂ G →L[ℂ] StrongDual ℂ F)
  have hS2 : ‖S2‖ ≤ ‖S‖ := (norm_precomp _).le.trans (norm_precomp _).le
  have hcomp : (NormedSpace.inclusionInDoubleDual ℂ G).comp (S.comp (T.comp R)) =
      (S2.comp A).comp ((Lp.inclusionCLM ℂ μ le_top).comp (B.comp R)) := by
    ext x g
    have hx := DFunLike.congr_fun hfac (R x)
    have hxg := DFunLike.congr_fun hx (g.comp S)
    simpa only [S2, comp_apply, precomp_apply, NormedSpace.dual_def] using hxg
  calc (S.comp (T.comp R)).pIntegralNorm p
      ≤ ‖S2.comp A‖ * ‖B.comp R‖ := pIntegralNorm_le_of_probabilityMeasure μ (S2.comp A)
          (B.comp R) hcomp
    _ ≤ (‖S2‖ * ‖A‖) * (‖B‖ * ‖R‖) := by gcongr <;> exact opNorm_comp_le _ _
    _ ≤ (‖S‖ * ‖A‖) * (‖B‖ * ‖R‖) := by gcongr
    _ = ‖S‖ * ((‖A‖ * ‖B‖) * ‖R‖) := by ring

private lemma smulRight_pIntegralFactorization (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : StrongDual ℂ E) (y : F) :
    ∃ (A : Lp ℂ p (Measure.dirac PUnit.unit.{1}) →L[ℂ] StrongDual ℂ (StrongDual ℂ F))
      (B : E →L[ℂ] Lp ℂ ∞ (Measure.dirac PUnit.unit.{1})),
      (NormedSpace.inclusionInDoubleDual ℂ F).comp (f.smulRight y) =
        A.comp ((Lp.inclusionCLM ℂ (Measure.dirac PUnit.unit.{1}) le_top).comp B) ∧
        ‖A‖ ≤ ‖y‖ ∧ ‖B‖ ≤ ‖f‖ := by
  let μ : Measure PUnit.{1} := Measure.dirac PUnit.unit.{1}
  let B : E →L[ℂ] Lp ℂ ∞ μ :=
    LinearMap.mkContinuous
      { toFun x := (memLp_top_const (f x)).toLp (fun _ ↦ f x)
        map_add' x₁ x₂ := Lp.ext ((MemLp.coeFn_toLp _).trans <| by
          filter_upwards [Lp.coeFn_add ((memLp_top_const (f x₁)).toLp _)
            ((memLp_top_const (f x₂)).toLp _), MemLp.coeFn_toLp (memLp_top_const (f x₁)),
            MemLp.coeFn_toLp (memLp_top_const (f x₂))] with ω hadd h1 h2
          rw [hadd, Pi.add_apply, h1, h2, map_add])
        map_smul' c x := Lp.ext ((MemLp.coeFn_toLp _).trans <| by
          filter_upwards [Lp.coeFn_smul c ((memLp_top_const (f x)).toLp _),
            MemLp.coeFn_toLp (memLp_top_const (f x))] with ω hsmul hx
          rw [RingHom.id_apply, hsmul, Pi.smul_apply, hx, map_smul]) }
      ‖f‖ fun x ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk]
        refine Lp.norm_le_of_ae_bound_top (mul_nonneg (norm_nonneg f) (norm_nonneg x)) ?_
        filter_upwards [(memLp_top_const (f x)).coeFn_toLp] with _ h
        rw [h]; exact f.le_opNorm x
  let A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F) :=
    LinearMap.mkContinuous
      { toFun g := (∫ ω, g ω ∂μ) • NormedSpace.inclusionInDoubleDual ℂ F y
        map_add' g₁ g₂ := by
          have hint (g : Lp ℂ p μ) : Integrable g μ := (Lp.memLp g).integrable Fact.out
          rw [← add_smul, ← integral_add (hint g₁) (hint g₂)]
          exact congrArg (· • _) (integral_congr_ae (Lp.coeFn_add g₁ g₂))
        map_smul' c g := by
          have hsm : ∫ ω, (c • g) ω ∂μ = c * ∫ ω, g ω ∂μ := by
            rw [integral_congr_ae (Lp.coeFn_smul c g)]
            exact (integral_smul c (fun ω ↦ g ω)).trans (smul_eq_mul _ _)
          rw [RingHom.id_apply, hsm, mul_smul] }
      ‖y‖ fun g ↦ by
        have hy : ‖NormedSpace.inclusionInDoubleDual ℂ F y‖ = ‖y‖ :=
          (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).norm_map y
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, hy]
        have hle : ‖∫ ω, g ω ∂μ‖ ≤ ‖g‖ := by
          calc ‖∫ ω, g ω ∂μ‖ ≤ ∫ ω, ‖g ω‖ ∂μ := norm_integral_le_integral_norm _
            _ ≤ ‖g‖ := by
                let g₁ : Lp ℂ 1 μ := Lp.inclusionCLM ℂ μ Fact.out g
                have h1 : ∫ ω, ‖g ω‖ ∂μ = ∫ ω, ‖g₁ ω‖ ∂μ :=
                  integral_congr_ae ((Lp.inclusionCLM_coeFn (Fact.out : 1 ≤ p) g).mono fun _ h ↦
                    congrArg norm h.symm)
                rw [h1, ← L1.norm_eq_integral_norm]
                exact Lp.norm_inclusionCLM_apply_le Fact.out g
        exact (mul_le_mul_of_nonneg_right hle (norm_nonneg y)).trans_eq (mul_comm _ _)
  refine ⟨A, B, ?_, LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _,
    LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _⟩
  ext1 x
  simp only [comp_apply, smulRight_apply, map_smul, A, B, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have h1 : (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)
      ((memLp_top_const (f x)).toLp fun _ ↦ f x) : PUnit.{1} → ℂ) =ᵐ[μ] fun _ ↦ f x :=
    (Lp.inclusionCLM_coeFn (p := p) le_top _).trans (MemLp.coeFn_toLp _)
  have h2 : ∫ ω, (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)
      ((memLp_top_const (f x)).toLp fun _ ↦ f x)) ω ∂μ = f x := by
    rw [integral_congr_ae h1, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
  exact h2.symm

/-- Every rank-one operator is $p$-integral. -/
theorem isPIntegralOperator_smulRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual ℂ E) (y : F) :
    (f.smulRight y).IsPIntegralOperator p := by
  obtain ⟨A, B, hfac, -, -⟩ := smulRight_pIntegralFactorization p f y
  exact IsPIntegralOperator.of_probabilityMeasure (Measure.dirac PUnit.unit.{1}) A B hfac

/-- The $p$-integral norm of a rank-one operator equals the product of the norms. -/
@[simp]
theorem pIntegralNorm_smulRight (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : StrongDual ℂ E) (y : F) :
    (f.smulRight y).pIntegralNorm p = ‖f‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, B, hfac, hA, hB⟩ := smulRight_pIntegralFactorization p f y
    calc (f.smulRight y).pIntegralNorm p
        ≤ ‖A‖ * ‖B‖ := pIntegralNorm_le_of_probabilityMeasure (Measure.dirac PUnit.unit.{1})
            A B hfac
      _ ≤ ‖y‖ * ‖f‖ := mul_le_mul hA hB (norm_nonneg _) (norm_nonneg y)
      _ = ‖f‖ * ‖y‖ := mul_comm _ _
  · simpa [norm_smulRight_apply] using norm_le_pIntegralNorm (isPIntegralOperator_smulRight p f y)

end PIntegralDef

section CountableGluingAndBanach

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma exists_balanced_pIntegralFactorization {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p) {b : ℝ} (hb : T.pIntegralNorm p < b) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
      (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
        A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ ‖B‖ ≤ 1 ∧ ‖A‖ ≤ b := by
  have hb0 : 0 < b := (pIntegralNorm_nonneg p T).trans_lt hb
  obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT
  obtain ⟨_, ⟨Ω, mΩ, μ, hμ, A, B, hfac, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (bddBelow_pIntegralSet p T) ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩).1 hb
  by_cases hzero : ‖A‖ = 0 ∨ ‖B‖ = 0
  · have hT0 : (NormedSpace.inclusionInDoubleDual ℂ F).comp T = 0 := by
      rcases hzero with hA | hB
      · rw [hfac, norm_eq_zero.1 hA, zero_comp]
      · rw [hfac, norm_eq_zero.1 hB, comp_zero, comp_zero]
    exact ⟨PUnit.{u + 1}, inferInstance, Measure.dirac PUnit.unit, inferInstance, 0, 0,
      by simp [hT0], by simp, by simp [hb0.le]⟩
  · push Not at hzero
    obtain ⟨hA0, hB0⟩ := hzero
    have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB0)
    let B' : E →L[ℂ] Lp ℂ ∞ μ := ((‖B‖⁻¹ : ℝ) : ℂ) • B
    let A' : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F) := ((‖B‖ : ℝ) : ℂ) • A
    refine ⟨Ω, mΩ, μ, hμ, A', B', ?_, ?_, ?_⟩
    · rw [hfac]
      ext1 x
      simp only [A', B', comp_apply, smul_apply, map_smul, smul_smul]
      have h1 : ((‖B‖⁻¹ : ℝ) : ℂ) * ((‖B‖ : ℝ) : ℂ) = 1 := by
        norm_cast; exact inv_mul_cancel₀ hBpos.ne'
      rw [h1, one_smul]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hBpos.le),
        inv_mul_cancel₀ hBpos.ne']
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hBpos.le, mul_comm ‖B‖ ‖A‖]
      exact hlt.le

private lemma pIntegralNorm_tsum_le_of_bound [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℕ → E →L[ℂ] F} (hT : ∀ k, (T k).IsPIntegralOperator p)
    {b : ℕ → ℝ} (hb_sum : Summable b) (hTb : ∀ k, (T k).pIntegralNorm p < b k) :
    Summable T ∧ (∑' k, T k).IsPIntegralOperator p ∧ (∑' k, T k).pIntegralNorm p ≤ ∑' k, b k := by
  classical
  have hb_pos (k : ℕ) : 0 < b k := (pIntegralNorm_nonneg p (T k)).trans_lt (hTb k)
  let S : ℝ := ∑' k, b k
  have hS_pos : 0 < S := lt_of_lt_of_le (hb_pos 0) (hb_sum.le_tsum 0 fun k _ ↦ (hb_pos k).le)
  have hT_norm (k : ℕ) : ‖T k‖ ≤ b k := (norm_le_pIntegralNorm (hT k)).trans (hTb k).le
  have hT_summable : Summable T := Summable.of_norm_bounded hb_sum hT_norm
  let w (k : ℕ) : ℝ := b k / S
  have hw_pos (k : ℕ) : 0 < w k := div_pos (hb_pos k) hS_pos
  have hw_sum : Summable w := hb_sum.mul_right S⁻¹
  have hw_tsum : ∑' k, w k = 1 := by
    simp only [w, div_eq_mul_inv, tsum_mul_right, S]
    exact mul_inv_cancel₀ hS_pos.ne'
  choose Ω mΩ μ hμ A B hfac hB hA using
    fun k ↦ exists_balanced_pIntegralFactorization (hT k) (hTb k)
  let Ωs := Σ k : ℕ, Ω k
  let ν (k : ℕ) : Measure Ωs := (ENNReal.ofReal (w k)) • (μ k).map (Sigma.mk k)
  let μs : Measure Ωs := Measure.sum ν
  have hmk_meas (k : ℕ) : Measurable (Sigma.mk k : Ω k → Ωs) :=
    Measurable.of_le_map (iInf_le (fun a ↦ (mΩ a).map (Sigma.mk a)) k)
  have hμs_prob : IsProbabilityMeasure μs := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have huniv (k : ℕ) : ν k Set.univ = ENNReal.ofReal (w k) := by
      simp [ν, measure_univ]
    simp_rw [huniv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hw_pos k).le) hw_sum, hw_tsum, ENNReal.ofReal_one]
  have hae_slice {P : Ωs → Prop} (hPm : MeasurableSet {q | P q})
      (hP : ∀ k, ∀ᵐ ω ∂μ k, P ⟨k, ω⟩) : ∀ᵐ q ∂μs, P q := by
    rw [Measure.ae_sum_iff]
    intro k
    rw [Measure.ae_ennreal_smul_measure_iff (by simp [hw_pos k])]
    exact (ae_map_iff (hmk_meas k).aemeasurable hPm).2 (hP k)
  have hslice_ae {P : Ωs → Prop} (hP : ∀ᵐ q ∂μs, P q) (k : ℕ) : ∀ᵐ ω ∂μ k, P ⟨k, ω⟩ := by
    rw [Measure.ae_sum_iff] at hP
    have hk := hP k
    rw [Measure.ae_ennreal_smul_measure_iff (by simp [hw_pos k])] at hk
    exact (MeasurePreserving.mk (hmk_meas k) rfl).quasiMeasurePreserving.ae hk
  let rep (k : ℕ) (x : E) : Ω k → ℂ := (Lp.aestronglyMeasurable (B k x)).mk (B k x)
  let B_fun (x : E) : Ωs → ℂ := fun q ↦ rep q.1 x q.2
  have hB_sm (x : E) : StronglyMeasurable (B_fun x) :=
    Measurable.stronglyMeasurable <| Measurable.of_comap_le <| le_iInf fun k ↦
      MeasurableSpace.comap_le_iff_le_map.2
        (Lp.aestronglyMeasurable (B k x)).stronglyMeasurable_mk.measurable
  have hB_ae_le (x : E) : ∀ᵐ q ∂μs, ‖B_fun x q‖ ≤ ‖x‖ := by
    refine hae_slice (measurableSet_le (hB_sm x).measurable.norm measurable_const) fun k ↦ ?_
    filter_upwards [(Lp.aestronglyMeasurable (B k x)).ae_eq_mk,
      Lp.ae_norm_le_norm_top (B k x)] with ω hmk hnorm
    dsimp only [B_fun, rep]
    rw [← hmk]
    exact hnorm.trans ((B k).le_opNorm x |>.trans (mul_le_of_le_one_left (norm_nonneg x) (hB k)))
  have hB_mem (x : E) : MemLp (B_fun x) ∞ μs :=
    memLp_top_of_bound (hB_sm x).aestronglyMeasurable ‖x‖ (hB_ae_le x)
  let B_glued : E →L[ℂ] Lp ℂ ∞ μs :=
    LinearMap.mkContinuous
      { toFun x := (hB_mem x).toLp (B_fun x)
        map_add' x y := by
          refine Lp.ext ((hB_mem (x + y)).coeFn_toLp.trans ?_)
          have hae_add : ∀ᵐ q ∂μs, B_fun (x + y) q = B_fun x q + B_fun y q := by
            refine hae_slice (measurableSet_eq_fun (hB_sm (x + y)).measurable
              ((hB_sm x).measurable.add (hB_sm y).measurable)) fun k ↦ ?_
            filter_upwards [(Lp.aestronglyMeasurable (B k (x + y))).ae_eq_mk,
              (Lp.aestronglyMeasurable (B k x)).ae_eq_mk,
              (Lp.aestronglyMeasurable (B k y)).ae_eq_mk,
              Lp.coeFn_add (B k x) (B k y)] with ω hxy hx hy hadd
            dsimp only [B_fun, rep]
            rw [← hxy, ← hx, ← hy, map_add, hadd, Pi.add_apply]
          filter_upwards [Lp.coeFn_add ((hB_mem x).toLp _) ((hB_mem y).toLp _),
            (hB_mem x).coeFn_toLp, (hB_mem y).coeFn_toLp, hae_add] with q hadd hx hy heq
          rw [hadd, Pi.add_apply, hx, hy, heq]
        map_smul' c x := by
          refine Lp.ext ((hB_mem (c • x)).coeFn_toLp.trans ?_)
          have hae_smul : ∀ᵐ q ∂μs, B_fun (c • x) q = c • B_fun x q := by
            refine hae_slice (measurableSet_eq_fun (hB_sm (c • x)).measurable
              ((hB_sm x).measurable.const_smul c)) fun k ↦ ?_
            filter_upwards [(Lp.aestronglyMeasurable (B k (c • x))).ae_eq_mk,
              (Lp.aestronglyMeasurable (B k x)).ae_eq_mk,
              Lp.coeFn_smul c (B k x)] with ω hcx hx hsm
            dsimp only [B_fun, rep]
            rw [← hcx, ← hx, map_smul, hsm, Pi.smul_apply]
          filter_upwards [Lp.coeFn_smul c ((hB_mem x).toLp _),
            (hB_mem x).coeFn_toLp, hae_smul] with q hsm hx heq
          rw [RingHom.id_apply, hsm, Pi.smul_apply, hx, heq] }
      1 fun x ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
        refine Lp.norm_le_of_ae_bound_top (norm_nonneg x) ?_
        filter_upwards [(hB_mem x).coeFn_toLp, hB_ae_le x] with q hq hbd
        rwa [hq]
  have hB_glued_norm : ‖B_glued‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hν_inv (k : ℕ) : (μ k).map (Sigma.mk k) = (ENNReal.ofReal (w k))⁻¹ • ν k := by
    dsimp only [ν]
    rw [smul_smul, ENNReal.inv_mul_cancel (by simp [hw_pos k]) ENNReal.ofReal_ne_top, one_smul]
  have hslice_mem (k : ℕ) (g : Lp ℂ p μs) : MemLp (fun ω ↦ g ⟨k, ω⟩) p (μ k) := by
    have hmem_ν : MemLp g p (ν k) := (Lp.memLp g).mono_measure (Measure.le_sum ν k)
    have hmem_map : MemLp g p ((μ k).map (Sigma.mk k)) := by
      rw [hν_inv k]
      exact hmem_ν.smul_measure (ENNReal.inv_ne_top.2 (by simp [hw_pos k]))
    exact (memLp_map_measure_iff hmem_map.aestronglyMeasurable (hmk_meas k).aemeasurable).1 hmem_map
  let slice_fun (k : ℕ) (g : Lp ℂ p μs) : Lp ℂ p (μ k) :=
    (hslice_mem k g).toLp (fun ω ↦ g ⟨k, ω⟩)
  have hslice_add (k : ℕ) (g₁ g₂ : Lp ℂ p μs) :
      slice_fun k (g₁ + g₂) = slice_fun k g₁ + slice_fun k g₂ := by
    refine Lp.ext ((hslice_mem k (g₁ + g₂)).coeFn_toLp.trans ?_)
    filter_upwards [Lp.coeFn_add (slice_fun k g₁) (slice_fun k g₂),
      (hslice_mem k g₁).coeFn_toLp, (hslice_mem k g₂).coeFn_toLp,
      hslice_ae (Lp.coeFn_add g₁ g₂) k] with ω hadd h1 h2 hg
    rw [hadd, Pi.add_apply, h1, h2, hg, Pi.add_apply]
  have hslice_smul (k : ℕ) (c : ℂ) (g : Lp ℂ p μs) :
      slice_fun k (c • g) = c • slice_fun k g := by
    refine Lp.ext ((hslice_mem k (c • g)).coeFn_toLp.trans ?_)
    filter_upwards [Lp.coeFn_smul c (slice_fun k g), (hslice_mem k g).coeFn_toLp,
      hslice_ae (Lp.coeFn_smul c g) k] with ω hsm h1 hg
    rw [hsm, Pi.smul_apply, h1, hg, Pi.smul_apply]
  have hA_term_sum (g : Lp ℂ p μs) (K : Finset ℕ) :
      ∑ k ∈ K, ‖A k (slice_fun k g)‖ ≤ S * ‖g‖ := by
    rcases eq_or_ne p ∞ with rfl | hp
    · have hle_k (k : ℕ) : ‖slice_fun k g‖ ≤ ‖g‖ := by
        refine Lp.norm_le_of_ae_bound_top (norm_nonneg g) ?_
        filter_upwards [(hslice_mem k g).coeFn_toLp,
          hslice_ae (Lp.ae_norm_le_norm_top g) k] with ω h1 h2
        rwa [h1]
      calc ∑ k ∈ K, ‖A k (slice_fun k g)‖
          ≤ ∑ k ∈ K, b k * ‖g‖ := Finset.sum_le_sum fun k _ ↦
            ((A k).le_opNorm _).trans (mul_le_mul (hA k) (hle_k k) (norm_nonneg _) (hb_pos k).le)
        _ = (∑ k ∈ K, b k) * ‖g‖ := (Finset.sum_mul K b ‖g‖).symm
        _ ≤ S * ‖g‖ := mul_le_mul_of_nonneg_right
            (hb_sum.sum_le_tsum K fun k _ ↦ (hb_pos k).le) (norm_nonneg g)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      have hp0_r : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      have hint_s : Integrable (fun q ↦ ‖g q‖ ^ p.toReal) μs :=
        (Lp.memLp g).integrable_norm_rpow hp0 hp
      have hterm_eq (k : ℕ) :
          ∫ q, ‖g q‖ ^ p.toReal ∂(ν k) = w k * ‖slice_fun k g‖ ^ p.toReal := by
        have hint_map : Integrable (fun q ↦ ‖g q‖ ^ p.toReal) ((μ k).map (Sigma.mk k)) := by
          rw [hν_inv k]
          exact (hint_s.mono_measure (Measure.le_sum ν k)).smul_measure
            (ENNReal.inv_ne_top.2 (by simp [hw_pos k]))
        have hg_sm : AEStronglyMeasurable (fun q ↦ ‖g q‖ ^ p.toReal) ((μ k).map (Sigma.mk k)) :=
          hint_map.aestronglyMeasurable
        dsimp only [ν]
        rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_pos k).le, smul_eq_mul]
        congr 1
        rw [integral_map (hmk_meas k).aemeasurable hg_sm]
        have hcongr : ∫ ω, ‖g ⟨k, ω⟩‖ ^ p.toReal ∂μ k =
            ∫ ω, ‖slice_fun k g ω‖ ^ p.toReal ∂μ k :=
          integral_congr_ae ((hslice_mem k g).coeFn_toLp.mono fun ω h ↦ by
            dsimp only [slice_fun]; rw [h])
        rw [hcongr, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
      have hsum_norm : ∑ k ∈ K, w k * ‖slice_fun k g‖ ^ p.toReal ≤ ‖g‖ ^ p.toReal := by
        have hs_eq : (∑ k ∈ K, w k * ‖slice_fun k g‖ ^ p.toReal) =
            ∑ k ∈ K, ∫ q, ‖g q‖ ^ p.toReal ∂(ν k) :=
          Finset.sum_congr rfl fun k _ ↦ (hterm_eq k).symm
        rw [hs_eq, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp g, integral_sum_measure hint_s]
        refine (hasSum_integral_measure hint_s).summable.sum_le_tsum K fun k _ ↦ ?_
        rw [hterm_eq k]
        exact mul_nonneg (hw_pos k).le (Real.rpow_nonneg (norm_nonneg _) _)
      calc ∑ k ∈ K, ‖A k (slice_fun k g)‖
          ≤ ∑ k ∈ K, S * (w k * ‖slice_fun k g‖) := Finset.sum_le_sum fun k _ ↦
            ((A k).le_opNorm _).trans <|
              (mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _)).trans_eq <| by
                dsimp only [w]; field_simp
        _ = S * ∑ k ∈ K, w k ^ (1 - 1 / p.toReal) * (w k ^ (1 / p.toReal) * ‖slice_fun k g‖) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hw1 : w k ^ (1 - 1 / p.toReal) * w k ^ (1 / p.toReal) = w k := by
              rw [← Real.rpow_add (hw_pos k), sub_add_cancel, Real.rpow_one]
            calc S * (w k * ‖slice_fun k g‖)
                = S * (w k ^ (1 - 1 / p.toReal) * w k ^ (1 / p.toReal) * ‖slice_fun k g‖) := by
                  rw [hw1]
              _ = _ := by ring
        _ ≤ S * ‖g‖ := by
            gcongr
            rcases eq_or_lt_of_le hp1 with hp1_eq | hp1_lt
            · rw [← hp1_eq]
              simpa [← hp1_eq] using hsum_norm
            · let q : ℝ := (1 - 1 / p.toReal)⁻¹
              have h1p : 0 < 1 - 1 / p.toReal := sub_pos.2 ((div_lt_one hp0_r).2 hp1_lt)
              have hconj : Real.HolderConjugate q p.toReal := by
                rw [Real.holderConjugate_iff]
                exact ⟨by rw [one_lt_inv₀ h1p, sub_lt_self_iff]; exact div_pos one_pos hp0_r,
                  by dsimp only [q]; rw [inv_inv, one_div, sub_add_cancel]⟩
              calc ∑ k ∈ K, w k ^ (1 - 1 / p.toReal) * (w k ^ (1 / p.toReal) * ‖slice_fun k g‖)
                  ≤ (∑ k ∈ K, (w k ^ (1 - 1 / p.toReal)) ^ q) ^ (1 / q) *
                      (∑ k ∈ K, (w k ^ (1 / p.toReal) * ‖slice_fun k g‖) ^ p.toReal) ^
                        (1 / p.toReal) :=
                    Real.inner_le_Lp_mul_Lq_of_nonneg K hconj
                      (fun k _ ↦ Real.rpow_nonneg (hw_pos k).le _)
                      (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hw_pos k).le _) (norm_nonneg _))
                _ = (∑ k ∈ K, w k) ^ (1 - 1 / p.toReal) *
                      (∑ k ∈ K, w k * ‖slice_fun k g‖ ^ p.toReal) ^ (1 / p.toReal) := by
                    have hq_eq : (1 - 1 / p.toReal) * q = 1 := mul_inv_cancel₀ h1p.ne'
                    have h1 : ∑ k ∈ K, (w k ^ (1 - 1 / p.toReal)) ^ q = ∑ k ∈ K, w k :=
                      Finset.sum_congr rfl fun k _ ↦ by
                        rw [← Real.rpow_mul (hw_pos k).le, hq_eq, Real.rpow_one]
                    have h2 : ∑ k ∈ K, (w k ^ (1 / p.toReal) * ‖slice_fun k g‖) ^ p.toReal =
                        ∑ k ∈ K, w k * ‖slice_fun k g‖ ^ p.toReal :=
                      Finset.sum_congr rfl fun k _ ↦ by
                        rw [Real.mul_rpow (Real.rpow_nonneg (hw_pos k).le _) (norm_nonneg _),
                          ← Real.rpow_mul (hw_pos k).le,
                          one_div_mul_cancel hp0_r.ne', Real.rpow_one]
                    have hqinv : 1 / q = 1 - 1 / p.toReal := by dsimp only [q]; simp [one_div]
                    rw [h1, h2, hqinv]
                _ ≤ 1 ^ (1 - 1 / p.toReal) * (‖g‖ ^ p.toReal) ^ (1 / p.toReal) :=
                    mul_le_mul
                      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ (hw_pos _).le)
                        (hw_tsum ▸ hw_sum.sum_le_tsum K fun k _ ↦ (hw_pos k).le) h1p.le)
                      (Real.rpow_le_rpow
                        (Finset.sum_nonneg fun k _ ↦
                          mul_nonneg (hw_pos k).le (Real.rpow_nonneg (norm_nonneg _) _))
                        hsum_norm (by positivity))
                      (Real.rpow_nonneg
                        (Finset.sum_nonneg fun k _ ↦
                          mul_nonneg (hw_pos k).le (Real.rpow_nonneg (norm_nonneg _) _)) _)
                      (Real.rpow_nonneg zero_le_one _)
                _ = ‖g‖ := by
                    rw [Real.one_rpow, one_mul, ← Real.rpow_mul (norm_nonneg _),
                      mul_one_div_cancel hp0_r.ne', Real.rpow_one]
  have hA_summable (g : Lp ℂ p μs) : Summable fun k ↦ A k (slice_fun k g) :=
    Summable.of_norm_bounded (summable_of_sum_le (fun _ ↦ norm_nonneg _) (hA_term_sum g))
      fun _ ↦ le_rfl
  let A_glued : Lp ℂ p μs →L[ℂ] StrongDual ℂ (StrongDual ℂ F) :=
    LinearMap.mkContinuous
      { toFun g := ∑' k, A k (slice_fun k g)
        map_add' g₁ g₂ := by
          simp only [hslice_add, map_add]
          exact (hA_summable g₁).tsum_add (hA_summable g₂)
        map_smul' c g := by
          simp only [RingHom.id_apply, hslice_smul, map_smul]
          exact (hA_summable g).tsum_const_smul c }
      S fun g ↦ (norm_tsum_le_tsum_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _)
        (hA_term_sum g))).trans (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
          (fun K ↦ hA_term_sum g K))
  have hA_glued_norm : ‖A_glued‖ ≤ S := LinearMap.mkContinuous_norm_le _ hS_pos.le _
  have hfac_glued : (NormedSpace.inclusionInDoubleDual ℂ F).comp (∑' k, T k) =
      A_glued.comp ((Lp.inclusionCLM ℂ μs le_top).comp B_glued) := by
    ext1 x
    have hsum_κ : HasSum (fun k ↦ (NormedSpace.inclusionInDoubleDual ℂ F) (T k x))
        ((NormedSpace.inclusionInDoubleDual ℂ F) ((∑' k, T k) x)) :=
      (hasSum_apply hT_summable.hasSum x).map (NormedSpace.inclusionInDoubleDual ℂ F)
        (NormedSpace.inclusionInDoubleDual ℂ F).continuous
    rw [comp_apply, ← hsum_κ.tsum_eq, comp_apply, comp_apply]
    change ∑' k, (NormedSpace.inclusionInDoubleDual ℂ F).comp (T k) x =
      ∑' k, A k (slice_fun k (Lp.inclusionCLM ℂ μs le_top (B_glued x)))
    refine tsum_congr fun k ↦ ?_
    have hslice_inc : slice_fun k (Lp.inclusionCLM ℂ μs (le_top : p ≤ ∞) (B_glued x)) =
        Lp.inclusionCLM ℂ (μ k) (le_top : p ≤ ∞) (B k x) := by
      refine Lp.ext ((hslice_mem k _).coeFn_toLp.trans ?_)
      filter_upwards [hslice_ae ((Lp.inclusionCLM_coeFn (p := p) le_top (B_glued x)).trans
        (hB_mem x).coeFn_toLp) k,
        (Lp.aestronglyMeasurable (B k x)).ae_eq_mk,
        Lp.inclusionCLM_coeFn (p := p) (μ := μ k) le_top (B k x)] with ω h1 h2 h3
      exact h1.trans (h2.symm.trans h3.symm)
    rw [hslice_inc, hfac k, comp_apply, comp_apply]
  refine ⟨hT_summable, ⟨Ωs, inferInstance, μs, hμs_prob, A_glued, B_glued, hfac_glued⟩, ?_⟩
  calc (∑' k, T k).pIntegralNorm p
      ≤ ‖A_glued‖ * ‖B_glued‖ := pIntegralNorm_le_of_eq μs A_glued B_glued hfac_glued
    _ ≤ S * 1 := mul_le_mul hA_glued_norm hB_glued_norm (norm_nonneg _) hS_pos.le
    _ = ∑' k, b k := mul_one _

/-- Countable subadditivity and summability of $p$-integral operators in $\mathcal{I}_p(E, F)$. -/
theorem IsPIntegralOperator.tsum [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℕ → E →L[ℂ] F} (hT : ∀ k, (T k).IsPIntegralOperator p)
    (hs : Summable fun k ↦ (T k).pIntegralNorm p) :
    Summable T ∧ (∑' k, T k).IsPIntegralOperator p := by
  have h := pIntegralNorm_tsum_le_of_bound hT
    (hs.add (summable_geometric_two.mul_left (1 / 2 : ℝ))) fun k ↦ by
      have hk : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
      linarith
  exact ⟨h.1, h.2.1⟩

/-- Countable triangle inequality for the $p$-integral norm. -/
theorem pIntegralNorm_tsum_le [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ℕ → E →L[ℂ] F} (hT : ∀ k, (T k).IsPIntegralOperator p)
    (hs : Summable fun k ↦ (T k).pIntegralNorm p) :
    (∑' k, T k).pIntegralNorm p ≤ ∑' k, (T k).pIntegralNorm p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ (k : ℕ) : ℝ := ε * (1 / 2 : ℝ) ^ (k + 1)
  have hδ : Summable δ := (summable_geometric_two.comp_injective Nat.succ_injective).mul_left ε
  have hδ_sum : ∑' k, δ k = ε := by
    simp only [δ, pow_succ', tsum_mul_left]
    rw [tsum_geometric_two]; ring
  have h := pIntegralNorm_tsum_le_of_bound hT (hs.add hδ) fun k ↦ by
    have hk : 0 < δ k := by positivity
    linarith
  calc (∑' k, T k).pIntegralNorm p ≤ ∑' k, ((T k).pIntegralNorm p + δ k) := h.2.2
    _ = (∑' k, (T k).pIntegralNorm p) + ∑' k, δ k := hs.tsum_add hδ
    _ = (∑' k, (T k).pIntegralNorm p) + ε := by rw [hδ_sum]

/-- The sum of two $p$-integral operators into a Banach space is $p$-integral. -/
theorem IsPIntegralOperator.add [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S T : E →L[ℂ] F} (hS : S.IsPIntegralOperator p) (hT : T.IsPIntegralOperator p) :
    (S + T).IsPIntegralOperator p := by
  let U : ℕ → E →L[ℂ] F | 0 => S | 1 => T | _ + 2 => 0
  have hU (k : ℕ) : (U k).IsPIntegralOperator p := by rcases k with _ | _ | _ <;> simp [U, hS, hT]
  have hs : Summable fun k ↦ (U k).pIntegralNorm p :=
    summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ by
      rcases k with _ | _ | k <;> simp_all [U]
  have htsum : ∑' k, U k = S + T := by
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rcases k with _ | _ | k <;> simp_all [U])]
    simp [U]
  rw [← htsum]
  exact (IsPIntegralOperator.tsum hU hs).2

/-- Triangle inequality for the $p$-integral norm. -/
theorem pIntegralNorm_add_le [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S T : E →L[ℂ] F} (hS : S.IsPIntegralOperator p) (hT : T.IsPIntegralOperator p) :
    (S + T).pIntegralNorm p ≤ S.pIntegralNorm p + T.pIntegralNorm p := by
  let U : ℕ → E →L[ℂ] F | 0 => S | 1 => T | _ + 2 => 0
  have hU (k : ℕ) : (U k).IsPIntegralOperator p := by rcases k with _ | _ | _ <;> simp [U, hS, hT]
  have hs : Summable fun k ↦ (U k).pIntegralNorm p :=
    summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ by
      rcases k with _ | _ | k <;> simp_all [U]
  have htsum : ∑' k, U k = S + T := by
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rcases k with _ | _ | k <;> simp_all [U])]
    simp [U]
  have hsum_norm : ∑' k, (U k).pIntegralNorm p = S.pIntegralNorm p + T.pIntegralNorm p := by
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rcases k with _ | _ | k <;> simp_all [U])]
    simp [U]
  rw [← htsum, ← hsum_norm]
  exact pIntegralNorm_tsum_le hU hs

/-- Negating a $p$-integral operator preserves $p$-integrality. -/
theorem IsPIntegralOperator.neg {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPIntegralOperator p) : (-T).IsPIntegralOperator p := by
  simpa using hT.smul (-1)

/-- Negating a $p$-integral operator preserves its $p$-integral norm. -/
theorem pIntegralNorm_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℂ] F}
    (hT : T.IsPIntegralOperator p) : (-T).pIntegralNorm p = T.pIntegralNorm p := by
  simpa using pIntegralNorm_smul (-1) hT

/-- The difference of two $p$-integral operators into a Banach space is $p$-integral. -/
theorem IsPIntegralOperator.sub [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S T : E →L[ℂ] F} (hS : S.IsPIntegralOperator p) (hT : T.IsPIntegralOperator p) :
    (S - T).IsPIntegralOperator p := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

end CountableGluingAndBanach

section MonotonicityAndWeakCompact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Monotonicity of $p$-integral operators in the exponent $1 \le p \le q \le \infty$
(`DisJarTon-95, Prop. 5.1`). -/
theorem IsPIntegralOperator.mono_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p) :
    T.IsPIntegralOperator q := by
  obtain ⟨Ω, mΩ, μ, hμ, A, B, hfac⟩ := hT
  refine ⟨Ω, mΩ, μ, hμ, A.comp (Lp.inclusionCLM ℂ μ hpq), B, ?_⟩
  rw [hfac]
  ext1 x
  simp only [comp_apply]
  rw [← Lp.inclusionCLM_comp hpq le_top, comp_apply]

/-- Norm monotonicity of the $p$-integral norm: $\iota_q(T) \le \iota_p(T)$ for
$1 \le p \le q \le \infty$ (`DisJarTon-95, Prop. 5.1`). -/
theorem pIntegralNorm_mono_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p) :
    T.pIntegralNorm q ≤ T.pIntegralNorm p := by
  obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT
  refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩ ?_
  rintro _ ⟨Ω, mΩ, μ, hμ, A, B, hfac, rfl⟩
  have hfac' : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      (A.comp (Lp.inclusionCLM ℂ μ hpq)).comp ((Lp.inclusionCLM ℂ μ le_top).comp B) := by
    rw [hfac]
    ext1 x
    simp only [comp_apply]
    rw [← Lp.inclusionCLM_comp hpq le_top, comp_apply]
  calc T.pIntegralNorm q ≤ ‖A.comp (Lp.inclusionCLM ℂ μ hpq)‖ * ‖B‖ :=
        pIntegralNorm_le_of_eq μ (A.comp (Lp.inclusionCLM ℂ μ hpq)) B hfac'
    _ ≤ (‖A‖ * ‖Lp.inclusionCLM ℂ μ hpq‖) * ‖B‖ := by gcongr; exact opNorm_comp_le _ _
    _ ≤ (‖A‖ * 1) * ‖B‖ := by
        gcongr; exact Lp.norm_inclusionCLM_le hpq
    _ = ‖A‖ * ‖B‖ := by rw [mul_one]

/-- For a probability space $\mu$ and $1 \le p < \infty$, the formal inclusion
$I^\mu_{\infty, p} : L_\infty(\mu) \to L_p(\mu)$ is weakly compact. -/
theorem _root_.MeasureTheory.Lp.isWeaklyCompact_inclusionCLM {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).IsWeaklyCompact := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · have h2 : (Lp.inclusionCLM ℂ μ (le_top : (2 : ℝ≥0∞) ≤ ∞)).IsWeaklyCompact := by
      have hrefl : (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)).IsWeaklyCompact :=
        isWeaklyCompact_id_iff.2 (Lp.surjective_inclusionInDoubleDual (by norm_num) (by simp))
      have hwc := hrefl.comp_clm (Lp.inclusionCLM ℂ μ (le_top : (2 : ℝ≥0∞) ≤ ∞))
      rwa [id_comp] at hwc
    have hcomp : Lp.inclusionCLM ℂ μ (le_top : (1 : ℝ≥0∞) ≤ ∞) =
        (Lp.inclusionCLM ℂ μ (by norm_num : (1 : ℝ≥0∞) ≤ 2)).comp
          (Lp.inclusionCLM ℂ μ (le_top : (2 : ℝ≥0∞) ≤ ∞)) :=
      (Lp.inclusionCLM_comp (by norm_num : (1 : ℝ≥0∞) ≤ 2) le_top).symm
    rw [hcomp]
    exact h2.clm_comp _
  · have hrefl : (ContinuousLinearMap.id ℂ (Lp ℂ p μ)).IsWeaklyCompact :=
      isWeaklyCompact_id_iff.2 (Lp.surjective_inclusionInDoubleDual hp1 hp)
    have hwc := hrefl.comp_clm (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞))
    rwa [id_comp] at hwc

/-- Every $p$-integral operator ($1 \le p < \infty$) into a complex Banach space is weakly compact
(`DisJarTon-95, Prop. 5.5, Thm. 2.17`). -/
theorem IsPIntegralOperator.isWeaklyCompact [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p) : T.IsWeaklyCompact := by
  obtain ⟨Ω, mΩ, μ, hμ, A, B, hfac⟩ := hT
  have hwc : ((NormedSpace.inclusionInDoubleDual ℂ F).comp T).IsWeaklyCompact := by
    rw [hfac]
    exact ((Lp.isWeaklyCompact_inclusionCLM μ hp).comp_clm B).clm_comp A
  rw [isWeaklyCompact_iff_range_subset] at hwc ⊢
  rintro _ ⟨Φ, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := hwc ⟨Φ, rfl⟩
  have hΨ_mem : Ψ ∈ (NormedSpace.inclusionInDoubleDual ℂ F).range := by
    by_contra hnot
    have hclosed : IsClosed (Set.range (NormedSpace.inclusionInDoubleDual ℂ F)) :=
      (NormedSpace.inclusionInDoubleDualLi ℂ
        (E := F)).isometry.isUniformInducing.isComplete_range.isClosed
    obtain ⟨g, hg0, hg1⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hclosed hnot
    have h1 := DFunLike.congr_fun hΨ g
    have hcomp_g : g.comp ((NormedSpace.inclusionInDoubleDual ℂ F).comp T) = 0 :=
      ContinuousLinearMap.ext fun x ↦ hg0 _ ⟨T x, rfl⟩
    have h0 : precomp ℂ (precomp ℂ ((NormedSpace.inclusionInDoubleDual ℂ F).comp T) :
        StrongDual ℂ (StrongDual ℂ (StrongDual ℂ F)) →L[ℂ] StrongDual ℂ E) Φ g = 0 := by
      simp only [precomp_apply, comp_apply, hcomp_g, map_zero]
    exact one_ne_zero (hg1.symm.trans (h1.trans h0))
  obtain ⟨y, rfl⟩ := hΨ_mem
  refine ⟨y, ContinuousLinearMap.ext fun g ↦ ?_⟩
  have h := DFunLike.congr_fun hΨ (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) g)
  have hcomp :
      (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) g).comp
        ((NormedSpace.inclusionInDoubleDual ℂ F).comp T) = g.comp T :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  change NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ (StrongDual ℂ F))
      (NormedSpace.inclusionInDoubleDual ℂ F y)
      (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) g) =
    Φ ((NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) g).comp
      ((NormedSpace.inclusionInDoubleDual ℂ F).comp T)) at h
  rw [hcomp] at h
  change NormedSpace.inclusionInDoubleDual ℂ F y g =
    precomp ℂ (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) Φ g
  exact h

end MonotonicityAndWeakCompact

section IdealAndSelfDuality

/-- The operator ideal $\mathcal{I}_p$ of $p$-integral operators ($1 \le p \le \infty$). -/
def pIntegralIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] : OperatorIdeal.{u} where
  component E F :=
    { carrier := {T : E →L[ℂ] F | T.IsPIntegralOperator p}
      zero_mem' := isPIntegralOperator_zero p
      add_mem' := fun hS hT ↦ hS.add hT
      smul_mem' := fun c _ hT ↦ hT.smul c }
  smulRight_mem f y := isPIntegralOperator_smulRight p f y
  comp_mem S _ R hT := (hT.comp_clm R).clm_comp S

@[simp, grind =]
theorem mem_pIntegralIdeal_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {T : E →L[ℂ] F} :
    T ∈ (pIntegralIdeal.{u} p).component E F ↔ T.IsPIntegralOperator p :=
  Iff.rfl

/-- Inclusion of $p$-integral ideals for $1 \le p \le q \le \infty$. -/
theorem pIntegralIdeal_mono {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    pIntegralIdeal.{u} p ≤ pIntegralIdeal.{u} q :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.mono_exponent hpq

/-- Every $p$-integral operator ($1 \le p < \infty$) is weakly compact:
$\mathcal{I}_p \le \mathcal{W}$. -/
theorem pIntegralIdeal_le_weaklyCompactIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pIntegralIdeal.{u} p ≤ weaklyCompactIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.isWeaklyCompact hp

/-- The normed operator ideal $(\mathcal{I}_p, \iota_p)$ ($1 \le p \le \infty$). -/
def pIntegralNormedIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] : NormedOperatorIdeal.{u} where
  toOperatorIdeal := pIntegralIdeal.{u} p
  opNorm T := T.val.pIntegralNorm p
  opNorm_add_le S T := pIntegralNorm_add_le S.property T.property
  opNorm_smul c T := pIntegralNorm_smul c T.property
  norm_le_opNorm T := norm_le_pIntegralNorm T.property
  opNorm_smulRight f y := pIntegralNorm_smulRight p f y
  opNorm_comp_le S T R := pIntegralNorm_comp_le S T.property R

@[simp]
theorem pIntegralNormedIdeal_toOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (pIntegralNormedIdeal.{u} p).toOperatorIdeal = pIntegralIdeal.{u} p := rfl

@[simp]
theorem pIntegralNormedIdeal_opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (pIntegralIdeal.{u} p).component E F) :
    (pIntegralNormedIdeal.{u} p).opNorm T = T.val.pIntegralNorm p := rfl

/-- The Banach operator ideal $(\mathcal{I}_p, \iota_p)$ ($1 \le p \le \infty$). -/
def pIntegralBanachIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] : BanachOperatorIdeal.{u} where
  toNormedOperatorIdeal := pIntegralNormedIdeal.{u} p
  completeSpace E F := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hsub_ex : ∀ k : ℕ, ∃ n : ℕ, ∀ m ≥ n, ∀ r ≥ n, dist (u m) (u r) < (1 / 2 : ℝ) ^ k :=
      fun k ↦ Metric.cauchySeq_iff.1 hu ((1 / 2 : ℝ) ^ k) (by positivity)
    choose m₀ hm₀ using hsub_ex
    let φ : ℕ → ℕ := Nat.rec (m₀ 0) fun k prev ↦ max (prev + 1) (m₀ (k + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      change φ k < max (φ k + 1) (m₀ (k + 1))
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hφ_ge (k : ℕ) : m₀ k ≤ φ k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    let d (k : ℕ) : E →L[ℂ] F :=
      (u (φ (k + 1))).toContinuousLinearMap - (u (φ k)).toContinuousLinearMap
    have hd_mem (k : ℕ) : d k ∈ (pIntegralIdeal.{u} p).component E F :=
      (pIntegralIdeal.{u} p).sub_mem (u (φ (k + 1))).mem_component (u (φ k)).mem_component
    have hd_norm (k : ℕ) : (d k).pIntegralNorm p < (1 / 2 : ℝ) ^ k := by
      have hdist := hm₀ k (φ (k + 1)) ((hφ_ge k).trans (hφ_strict.monotone (Nat.le_succ k)))
        (φ k) (hφ_ge k)
      rw [dist_eq_norm] at hdist
      change (d k).pIntegralNorm p < (1 / 2 : ℝ) ^ k at hdist
      exact hdist
    have hd_sum : Summable fun k ↦ (d k).pIntegralNorm p :=
      Summable.of_nonneg_of_le (fun _ ↦ pIntegralNorm_nonneg p _) (fun k ↦ (hd_norm k).le)
        summable_geometric_two
    obtain ⟨hd_op_sum, hd_tsum_mem⟩ := IsPIntegralOperator.tsum hd_mem hd_sum
    let Tlim : E →L[ℂ] F := (u (φ 0)).toContinuousLinearMap + ∑' k, d k
    have hTlim_mem : Tlim ∈ (pIntegralIdeal.{u} p).component E F :=
      (pIntegralIdeal.{u} p).add_mem (u (φ 0)).mem_component hd_tsum_mem
    refine ⟨⟨Tlim, hTlim_mem⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail_lim : Tendsto (fun j ↦ ∑' k, (d (k + j)).pIntegralNorm p) atTop (𝓝 0) := by
      have htsum_eq (j : ℕ) :
          ∑' k, (d (k + j)).pIntegralNorm p =
            (∑' k, (d k).pIntegralNorm p) - ∑ k ∈ Finset.range j, (d k).pIntegralNorm p :=
        eq_sub_of_add_eq' (hd_sum.sum_add_tsum_nat_add j)
      simp_rw [htsum_eq]
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' k, (d k).pIntegralNorm p)).sub
          hd_sum.hasSum.tendsto_sum_nat
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 htail_lim ε hε
    refine ⟨J, fun j hj ↦ ?_⟩
    have hdiff_eq : (u (φ j)).toContinuousLinearMap - Tlim = -∑' k, d (k + j) := by
      have hsplit : ∑' k, d k = (∑ k ∈ Finset.range j, d k) + ∑' k, d (k + j) :=
        (hd_op_sum.sum_add_tsum_nat_add j).symm
      have htele : ∑ k ∈ Finset.range j, d k =
          (u (φ j)).toContinuousLinearMap - (u (φ 0)).toContinuousLinearMap :=
        Finset.sum_range_sub (fun k ↦ (u (φ k)).toContinuousLinearMap) j
      rw [show Tlim = (u (φ 0)).toContinuousLinearMap + ∑' k, d k from rfl, hsplit, htele]
      abel
    have htail_mem (k : ℕ) : d (k + j) ∈ (pIntegralIdeal.{u} p).component E F := hd_mem (k + j)
    have htail_sum : Summable fun k ↦ (d (k + j)).pIntegralNorm p :=
      (summable_nat_add_iff j).2 hd_sum
    have hnorm_le : ‖u (φ j) - ⟨Tlim, hTlim_mem⟩‖ ≤ ∑' k, (d (k + j)).pIntegralNorm p := by
      change ((u (φ j)).toContinuousLinearMap - Tlim).pIntegralNorm p ≤
        ∑' k, (d (k + j)).pIntegralNorm p
      rw [hdiff_eq, pIntegralNorm_neg (IsPIntegralOperator.tsum htail_mem htail_sum).2]
      exact pIntegralNorm_tsum_le htail_mem htail_sum
    have hJt := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ pIntegralNorm_nonneg p _)] at hJt
    rw [dist_eq_norm]
    exact hnorm_le.trans_lt hJt

@[simp]
theorem pIntegralBanachIdeal_toOperatorIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (pIntegralBanachIdeal.{u} p).toOperatorIdeal = pIntegralIdeal.{u} p := rfl

@[simp]
theorem pIntegralBanachIdeal_opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : (pIntegralIdeal.{u} p).component E F) :
    (pIntegralBanachIdeal.{u} p).opNorm T = T.val.pIntegralNorm p := rfl

private lemma isPIntegralOperator_one_precomp {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator 1) :
    (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).IsPIntegralOperator 1 ∧
      (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).pIntegralNorm 1 ≤ T.pIntegralNorm 1 := by
  obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT
  have hfac_fwd {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Lp ℂ 1 μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ)
      (h : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
        A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B)) :
      (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).IsPIntegralOperator 1 ∧
        (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).pIntegralNorm 1 ≤ ‖A‖ * ‖B‖ := by
    let B' : StrongDual ℂ F →L[ℂ] Lp ℂ ∞ μ :=
      ((Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).symm.toLinearIsometry.toContinuousLinearMap).comp
        ((precomp ℂ A).comp (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F)))
    let A' : Lp ℂ 1 μ →L[ℂ] StrongDual ℂ (StrongDual ℂ (StrongDual ℂ E)) :=
      (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ E)).comp
        ((precomp ℂ B).comp (Lp.toDual ℂ μ 1 ∞).toContinuousLinearMap)
    have hfac' : (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ E)).comp
        (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) =
        A'.comp ((Lp.inclusionCLM ℂ μ le_top).comp B') := by
      ext1 yStar
      simp only [comp_apply, A']
      congr 1
      ext1 x
      simp only [precomp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        Lp.toDual_apply]
      have hcongr : ∫ ω, (Lp.inclusionCLM ℂ μ (le_top : (1 : ℝ≥0∞) ≤ ∞) (B' yStar)) ω * B x ω ∂μ =
          ∫ ω, B' yStar ω * (Lp.inclusionCLM ℂ μ (le_top : (1 : ℝ≥0∞) ≤ ∞) (B x)) ω ∂μ :=
        integral_congr_ae (by
          filter_upwards [Lp.inclusionCLM_coeFn (p := 1) le_top (B' yStar),
            Lp.inclusionCLM_coeFn (p := 1) le_top (B x)] with ω h1 h2
          rw [h1, h2])
      rw [hcongr, ← Lp.toDual_apply (q := ∞) (q' := 1)]
      have heq : (Lp.toDual ℂ μ ∞ 1 (B' yStar))
          (Lp.inclusionCLM ℂ μ (le_top : (1 : ℝ≥0∞) ≤ ∞) (B x)) =
          A (Lp.inclusionCLM ℂ μ (le_top : (1 : ℝ≥0∞) ≤ ∞) (B x)) yStar := by
        have hdual : Lp.toDual ℂ μ ∞ 1 (B' yStar) =
            (precomp ℂ A) (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) yStar) := by
          dsimp only [B', comp_apply]
          rw [← Lp.coe_dualEquiv (𝕜 := ℂ) (μ := μ) (p := ∞) (q := 1) ENNReal.one_ne_top]
          exact (Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).apply_symm_apply _
        exact DFunLike.congr_fun hdual (Lp.inclusionCLM ℂ μ (le_top : (1 : ℝ≥0∞) ≤ ∞) (B x))
      have hxy := DFunLike.congr_fun (DFunLike.congr_fun h x) yStar
      exact (heq.trans hxy.symm).symm
    have hB' : ‖B'‖ ≤ ‖A‖ := by
      calc ‖B'‖ ≤
            ‖(Lp.dualEquiv ℂ μ ∞ 1
              ENNReal.one_ne_top).symm.toLinearIsometry.toContinuousLinearMap‖ *
            ‖(precomp ℂ A).comp (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F))‖ :=
          opNorm_comp_le _ _
        _ ≤ 1 * (‖(precomp ℂ A : _ →L[ℂ] StrongDual ℂ (Lp ℂ 1 μ))‖ *
            ‖NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F)‖) := by
          gcongr
          · exact (Lp.dualEquiv ℂ μ ∞ 1
              ENNReal.one_ne_top).symm.toLinearIsometry.norm_toContinuousLinearMap_le
          · exact opNorm_comp_le _ _
        _ ≤ 1 * (‖A‖ * 1) := by
          gcongr
          · exact (norm_precomp A).le
          · exact NormedSpace.inclusionInDoubleDual_norm_le ℂ (StrongDual ℂ F)
        _ = ‖A‖ := by ring
    have hA' : ‖A'‖ ≤ ‖B‖ := by
      calc ‖A'‖ ≤ ‖NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ E)‖ *
            ‖(precomp ℂ B).comp (Lp.toDual ℂ μ 1 ∞).toContinuousLinearMap‖ :=
          opNorm_comp_le _ _
        _ ≤ 1 * (‖(precomp ℂ B : _ →L[ℂ] StrongDual ℂ E)‖ *
            ‖(Lp.toDual ℂ μ 1 ∞).toContinuousLinearMap‖) := by
          gcongr
          · exact NormedSpace.inclusionInDoubleDual_norm_le ℂ (StrongDual ℂ E)
          · exact opNorm_comp_le _ _
        _ ≤ 1 * (‖B‖ * 1) := by
          gcongr
          · exact (norm_precomp B).le
          · exact (Lp.toDual ℂ μ 1 ∞).norm_toContinuousLinearMap_le
        _ = ‖B‖ := by ring
    refine ⟨IsPIntegralOperator.of_probabilityMeasure μ A' B' hfac', ?_⟩
    calc (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).pIntegralNorm 1
        ≤ ‖A'‖ * ‖B'‖ := pIntegralNorm_le_of_probabilityMeasure μ A' B' hfac'
      _ ≤ ‖B‖ * ‖A‖ := mul_le_mul hA' hB' (norm_nonneg _) (norm_nonneg _)
      _ = ‖A‖ * ‖B‖ := mul_comm _ _
  refine ⟨(hfac_fwd μ₀ A₀ B₀ h₀).1, le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩ ?_⟩
  rintro _ ⟨Ω, mΩ, μ, hμ, A, B, hfac, rfl⟩
  exact (hfac_fwd μ A B hfac).2

/-- Characterization of $1$-integral operators via their adjoints (`DisJarTon-95, Thm. 5.15`).
-/
theorem isPIntegralOperator_one_precomp_iff {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) :
    (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).IsPIntegralOperator 1 ↔
      T.IsPIntegralOperator 1 := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ (isPIntegralOperator_one_precomp hT).1⟩
  obtain ⟨hT2, -⟩ := isPIntegralOperator_one_precomp hT
  obtain ⟨Ω, mΩ, μ, hμ, A'', B'', hfac''⟩ := hT2
  let rF : StrongDual ℂ (StrongDual ℂ (StrongDual ℂ (StrongDual ℂ F))) →L[ℂ]
      StrongDual ℂ (StrongDual ℂ F) :=
    precomp ℂ (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F))
  let A : Lp ℂ 1 μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F) := rF.comp A''
  let B : E →L[ℂ] Lp ℂ ∞ μ := B''.comp (NormedSpace.inclusionInDoubleDual ℂ E)
  refine IsPIntegralOperator.of_probabilityMeasure μ A B ?_
  ext x g
  have hx := DFunLike.congr_fun hfac'' (NormedSpace.inclusionInDoubleDual ℂ E x)
  have hxg := DFunLike.congr_fun hx (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) g)
  simpa only [A, B, rF, comp_apply, precomp_apply, NormedSpace.dual_def] using hxg

/-- Isometric equality of the $1$-integral norm under adjoints: $\iota_1(T^*) = \iota_1(T)$
(`DisJarTon-95, Thm. 5.15`). -/
theorem pIntegralNorm_one_precomp {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) :
    (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).pIntegralNorm 1 = T.pIntegralNorm 1 := by
  by_cases hT : T.IsPIntegralOperator 1
  · refine le_antisymm (isPIntegralOperator_one_precomp hT).2 ?_
    have hTstar : (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).IsPIntegralOperator 1 :=
      (isPIntegralOperator_one_precomp hT).1
    obtain ⟨hT2, hnorm2⟩ := isPIntegralOperator_one_precomp hTstar
    refine hnorm2.trans' ?_
    obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT2
    refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩ ?_
    rintro _ ⟨Ω, mΩ, μ, hμ, A'', B'', hfac'', rfl⟩
    let rF : StrongDual ℂ (StrongDual ℂ (StrongDual ℂ (StrongDual ℂ F))) →L[ℂ]
        StrongDual ℂ (StrongDual ℂ F) :=
      precomp ℂ (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F))
    let A : Lp ℂ 1 μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F) := rF.comp A''
    let B : E →L[ℂ] Lp ℂ ∞ μ := B''.comp (NormedSpace.inclusionInDoubleDual ℂ E)
    have hfac : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
        A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) := by
      ext x g
      have hx := DFunLike.congr_fun hfac'' (NormedSpace.inclusionInDoubleDual ℂ E x)
      have hxg := DFunLike.congr_fun hx (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) g)
      simpa only [A, B, rF, comp_apply, precomp_apply, NormedSpace.dual_def] using hxg
    have hA : ‖A‖ ≤ ‖A''‖ := by
      refine opNorm_le_bound _ (norm_nonneg A'') fun g ↦ ?_
      refine opNorm_le_bound _ (mul_nonneg (norm_nonneg A'') (norm_nonneg g)) fun fStar ↦ ?_
      calc ‖A g fStar‖
          = ‖A'' g (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) fStar)‖ := rfl
        _ ≤ ‖A'' g‖ * ‖NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ F) fStar‖ :=
            (A'' g).le_opNorm _
        _ ≤ (‖A''‖ * ‖g‖) * ‖fStar‖ := by
            gcongr
            · exact A''.le_opNorm g
            · exact (NormedSpace.inclusionInDoubleDualLi ℂ
                (E := StrongDual ℂ F)).norm_map fStar |>.le
    have hιE : ‖NormedSpace.inclusionInDoubleDual ℂ E‖ ≤ 1 :=
      NormedSpace.inclusionInDoubleDual_norm_le ℂ E
    have hB : ‖B‖ ≤ ‖B''‖ :=
      (opNorm_comp_le B'' (NormedSpace.inclusionInDoubleDual ℂ E)).trans
        (mul_le_of_le_one_right (norm_nonneg B'') hιE)
    calc T.pIntegralNorm 1 ≤ ‖A‖ * ‖B‖ := pIntegralNorm_le_of_probabilityMeasure μ A B hfac
      _ ≤ ‖A''‖ * ‖B''‖ := mul_le_mul hA hB (norm_nonneg _) (norm_nonneg _)
  · have hns : ¬ (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).IsPIntegralOperator 1 :=
      mt (isPIntegralOperator_one_precomp_iff T).1 hT
    have h0 (U : E →L[ℂ] F) (hU : ¬ U.IsPIntegralOperator 1) : U.pIntegralNorm 1 = 0 := by
      have hemp : {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ)
          (A : Lp ℂ 1 μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F)) (B : E →L[ℂ] Lp ℂ ∞ μ),
          (NormedSpace.inclusionInDoubleDual ℂ F).comp U =
            A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖A‖ * ‖B‖} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨Ω, mΩ, μ, hμ, A, B, h, -⟩; exact hU ⟨Ω, mΩ, μ, hμ, A, B, h⟩
      rw [pIntegralNorm_def, hemp, Real.sInf_empty]
    have h0' : (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E).pIntegralNorm 1 = 0 := by
      have hemp : {r : ℝ | ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ)
          (A : Lp ℂ 1 μ →L[ℂ] StrongDual ℂ (StrongDual ℂ (StrongDual ℂ E)))
          (B : StrongDual ℂ F →L[ℂ] Lp ℂ ∞ μ),
          (NormedSpace.inclusionInDoubleDual ℂ (StrongDual ℂ E)).comp (precomp ℂ T) =
            A.comp ((Lp.inclusionCLM ℂ μ le_top).comp B) ∧ r = ‖A‖ * ‖B‖} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨Ω, mΩ, μ, hμ, A, B, h, -⟩; exact hns ⟨Ω, mΩ, μ, hμ, A, B, h⟩
      rw [pIntegralNorm_def, hemp, Real.sInf_empty]
    rw [h0 T hT, h0']

/-- Self-duality of the $1$-integral operator ideal (`DisJarTon-95, Thm. 5.15`):
$\mathcal{I}_1^{\mathrm{dual}} = \mathcal{I}_1$. -/
@[simp]
theorem pIntegralIdeal_one_dual : (pIntegralIdeal.{u} 1).dual = pIntegralIdeal.{u} 1 :=
  OperatorIdeal.ext fun T ↦ isPIntegralOperator_one_precomp_iff T

/-- Isometric self-duality of the $1$-integral Banach ideal (`DisJarTon-95, Thm. 5.15`):
$(\mathcal{I}_1, \iota_1)^{\mathrm{dual}} = (\mathcal{I}_1, \iota_1)$. -/
@[simp]
theorem pIntegralBanachIdeal_one_dual :
    (pIntegralBanachIdeal.{u} 1).dual = pIntegralBanachIdeal.{u} 1 := by
  refine BanachOperatorIdeal.ext (NormedOperatorIdeal.ext (fun T ↦ ?_) (fun T _ _ ↦ ?_))
  · rw [BanachOperatorIdeal.dual_toOperatorIdeal, pIntegralBanachIdeal_toOperatorIdeal]
    exact isPIntegralOperator_one_precomp_iff T
  · exact pIntegralNorm_one_precomp T

end IdealAndSelfDuality

section Witnesses

/-- Positive witness: the identity operator on `ℂ` is $p$-integral with
$\iota_p(\mathrm{id}_{\mathbb{C}}) = 1$. -/
theorem id_complex_isPIntegralOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ContinuousLinearMap.id ℂ ℂ).IsPIntegralOperator p := by
  have hid : ContinuousLinearMap.id ℂ ℂ = (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ) :=
    ContinuousLinearMap.ext fun z ↦ by simp
  rw [hid]
  exact isPIntegralOperator_smulRight p (ContinuousLinearMap.id ℂ ℂ) 1

/-- Exact $p$-integral norm of the identity on `ℂ`. -/
theorem pIntegralNorm_id_complex (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ContinuousLinearMap.id ℂ ℂ).pIntegralNorm p = 1 := by
  have hid : ContinuousLinearMap.id ℂ ℂ = (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : ℂ) :=
    ContinuousLinearMap.ext fun z ↦ by simp
  rw [hid, pIntegralNorm_smulRight, ContinuousLinearMap.norm_id, norm_one, mul_one]

/-- Negative witness: the identity operator on `ℓ¹(ℕ, ℂ)` is not $p$-integral for
$1 \le p < \infty$. -/
theorem not_isPIntegralOperator_id_lp_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 1)).IsPIntegralOperator p := fun h ↦
  not_isAsplundOperator_id_lp_one (h.isWeaklyCompact hp).isAsplundOperator

end Witnesses

end ContinuousLinearMap

end
