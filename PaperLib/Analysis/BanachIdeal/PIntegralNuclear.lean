/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.PIntegral
public import PaperLib.Analysis.BanachIdeal.PNuclear

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Relations Between $p$-Integral and $p$-Nuclear Operators ($1 \le p < \infty$)

Establishes the standard inclusion, factorization, and finite-dimensional coincidence theorems
between $p$-nuclear and $p$-integral operators (`DisJarTon-95, §§5.24, 5.26, 5.27`) for
$1 \le p < \infty$:

## Main declarations

* `ContinuousLinearMap.IsPNuclearOperator.isPIntegralOperator`,
  `ContinuousLinearMap.pIntegralNorm_le_pNuclearNorm`,
  `ContinuousLinearMap.pNuclearIdeal_le_pIntegralIdeal`: every $p$-nuclear operator is
  $p$-integral with $\iota_p(T) \le \nu_p(T)$ (`DisJarTon-95, Cor. 5.24 (c)`).
* `ContinuousLinearMap.IsPIntegralOperator.clm_comp_isCompactOperator`,
  `ContinuousLinearMap.isPNuclearOperator_iff_exists_compact_isPIntegralOperator`: a bounded
  linear operator into a complex Banach space is $p$-nuclear iff it factors as $K \circ S$ with
  $S \in \mathcal{I}_p(E, G)$ and $K \in \mathcal{K}(G, F)$ (`DisJarTon-95, Thm. 5.27`).
* `ContinuousLinearMap.IsPIntegralOperator.isPNuclearOperator_of_finiteDimensional`,
  `ContinuousLinearMap.pNuclearNorm_eq_pIntegralNorm_of_finiteDimensional`: on finite-dimensional
  targets, $\mathcal{N}_p(E, F) = \mathcal{I}_p(E, F)$ isometrically with $\nu_p = \iota_p$
  (`DisJarTon-95, Thm. 5.26`).

## References

* J. Diestel, H. Jarchow, and A. Tonge, *Absolutely Summing Operators*, Cambridge Univ. Press,
  1995, §§5.24, 5.26, 5.27.
* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u v

namespace ContinuousLinearMap

section PNuclearLePIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma pIntegral_of_pNuclearFactorization {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : E →L[ℂ] F} (lam : lp (fun _ : ℕ ↦ ℂ) p) (A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] F)
    (B : E →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞) (hfac : T = A.comp ((lp.diagInftyToLp p lam).comp B)) :
    T.IsPIntegralOperator p ∧ T.pIntegralNorm p ≤ ‖A‖ * ‖lam‖ * ‖B‖ := by
  by_cases hlam0 : ‖lam‖ = 0
  · have hlam_eq : lam = 0 := norm_eq_zero.1 hlam0
    have hT0 : T = 0 := by rw [hfac, hlam_eq]; simp
    refine ⟨hT0 ▸ isPIntegralOperator_zero p, ?_⟩
    rw [hT0, pIntegralNorm_zero, hlam0, mul_zero, zero_mul]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp0_r : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hlam_pos : 0 < ‖lam‖ := lt_of_le_of_ne (norm_nonneg lam) (Ne.symm hlam0)
  let w (n : ℕ) : ℝ := ‖lam n‖ ^ p.toReal / ‖lam‖ ^ p.toReal
  have hw_nonneg (n : ℕ) : 0 ≤ w n := by positivity
  have hw_sum : Summable w := ((lp.memℓp lam).summable hp0_r).mul_right _
  have hw_tsum : ∑' n, w n = 1 := by
    simp only [w, div_eq_mul_inv, tsum_mul_right, ← lp.norm_rpow_eq_tsum hp0_r lam]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam_pos p.toReal).ne'
  let μ : Measure ℕ := Measure.sum fun n ↦ ENNReal.ofReal (w n) • Measure.dirac n
  have hμ_sing (n : ℕ) : μ {n} = ENNReal.ofReal (w n) := by
    rw [Measure.sum_apply _ (measurableSet_singleton n)]
    rw [tsum_eq_single n (fun k hk ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton n),
      hk.symm])]
    simp [Measure.dirac_apply' _ (measurableSet_singleton n)]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have huniv (n : ℕ) :
        (ENNReal.ofReal (w n) • Measure.dirac n) Set.univ = ENNReal.ofReal (w n) := by
      simp
    simp_rw [huniv]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum, hw_tsum, ENNReal.ofReal_one]
  have hB_mem (x : E) : MemLp (fun n : ℕ ↦ B x n) ∞ μ :=
    memLp_top_of_bound (Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable)
      (‖B‖ * ‖x‖) (ae_of_all _ fun n ↦
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (B x) n).trans (B.le_opNorm x))
  let B' : E →L[ℂ] Lp ℂ ∞ μ :=
    LinearMap.mkContinuous
      { toFun x := (hB_mem x).toLp (fun n ↦ B x n)
        map_add' x y := Lp.ext ((hB_mem (x + y)).coeFn_toLp.trans <| by
          filter_upwards [(hB_mem x).coeFn_toLp, (hB_mem y).coeFn_toLp,
            Lp.coeFn_add ((hB_mem x).toLp _) ((hB_mem y).toLp _)] with n hx hy hadd
          rw [hadd, Pi.add_apply, hx, hy, map_add, FunLike.coe_add, Pi.add_apply])
        map_smul' c x := Lp.ext ((hB_mem (c • x)).coeFn_toLp.trans <| by
          filter_upwards [(hB_mem x).coeFn_toLp,
            Lp.coeFn_smul c ((hB_mem x).toLp _)] with n hx hsm
          rw [RingHom.id_apply, hsm, Pi.smul_apply, hx, map_smul,
            FunLike.coe_smul, Pi.smul_apply]) }
      ‖B‖ fun x ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk]
        refine Lp.norm_le_of_ae_bound_top (mul_nonneg (norm_nonneg B) (norm_nonneg x)) ?_
        filter_upwards [(hB_mem x).coeFn_toLp] with n hn
        rw [hn]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (B x) n).trans (B.le_opNorm x)
  have hB'_norm : ‖B'‖ ≤ ‖B‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _
  have hint_sing (f : ℕ → ℂ) (hf : Integrable f μ) (n : ℕ) :
      ∫ ω in {n}, f ω ∂μ = w n * f n := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, hμ_sing n,
      ENNReal.toReal_ofReal (hw_nonneg n), Complex.real_smul]
  have hint_sing_real (f : ℕ → ℝ) (hf : Integrable f μ) (n : ℕ) :
      ∫ ω in {n}, f ω ∂μ = w n * f n := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, hμ_sing n,
      ENNReal.toReal_ofReal (hw_nonneg n), smul_eq_mul]
  let coeff (n : ℕ) : ℂ := if lam n = 0 then 0 else (lam n / (‖lam‖ : ℂ)) / (w n : ℂ)
  let J_val (g : Lp ℂ p μ) (n : ℕ) : ℂ := coeff n * ∫ ω in {n}, g ω ∂μ
  have hJ_val_eq (g : Lp ℂ p μ) (n : ℕ) :
      J_val g n = if lam n = 0 then 0 else (lam n / (‖lam‖ : ℂ)) * g n := by
    have hg_int : Integrable (g : ℕ → ℂ) μ := (Lp.memLp g).integrable Fact.out
    rw [show J_val g n = coeff n * ∫ ω in {n}, g ω ∂μ from rfl, hint_sing g hg_int n]
    by_cases hn : lam n = 0
    · simp [coeff, hn]
    · have hwn_pos : 0 < w n :=
        div_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hn) _)
          (Real.rpow_pos_of_pos hlam_pos _)
      have hwnc : (w n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwn_pos.ne'
      simp only [coeff, hn, ↓reduceIte]
      field_simp [hwnc]
  have hJ_norm_rpow (g : Lp ℂ p μ) (n : ℕ) :
      ‖J_val g n‖ ^ p.toReal = w n * ‖g n‖ ^ p.toReal := by
    rw [hJ_val_eq]
    by_cases hn : lam n = 0
    · simp [hn, w, Real.zero_rpow hp0_r.ne']
    · have hnorm_coeff : ‖lam n / (‖lam‖ : ℂ)‖ = ‖lam n‖ / ‖lam‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      simp only [hn, ↓reduceIte]
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hnorm_coeff,
        Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  have hJ_sum (g : Lp ℂ p μ) (s : Finset ℕ) :
      ∑ n ∈ s, ‖J_val g n‖ ^ p.toReal ≤ ‖g‖ ^ p.toReal := by
    have hrpow_int : Integrable (fun ω ↦ ‖g ω‖ ^ p.toReal) μ :=
      (Lp.memLp g).integrable_norm_rpow hp0 hp
    have hdisj : (s : Set ℕ).Pairwise fun i j ↦ Disjoint ({i} : Set ℕ) ({j} : Set ℕ) :=
      fun i _ j _ hij ↦ Set.disjoint_singleton.2 hij
    calc ∑ n ∈ s, ‖J_val g n‖ ^ p.toReal
        = ∑ n ∈ s, w n * ‖g n‖ ^ p.toReal := Finset.sum_congr rfl fun n _ ↦ hJ_norm_rpow g n
      _ = ∑ n ∈ s, ∫ ω in {n}, ‖g ω‖ ^ p.toReal ∂μ :=
          Finset.sum_congr rfl fun n _ ↦ (hint_sing_real _ hrpow_int n).symm
      _ = ∫ ω in ⋃ n ∈ s, ({n} : Set ℕ), ‖g ω‖ ^ p.toReal ∂μ :=
          (integral_biUnion_finset s (fun n _ ↦ measurableSet_singleton n) hdisj
            (fun _ _ ↦ hrpow_int.integrableOn)).symm
      _ ≤ ∫ ω, ‖g ω‖ ^ p.toReal ∂μ :=
          setIntegral_le_integral hrpow_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖g‖ ^ p.toReal := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp g
  let J : Lp ℂ p μ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
    LinearMap.mkContinuous
      { toFun g := ⟨J_val g, memℓp_gen' (hJ_sum g)⟩
        map_add' g₁ g₂ := by
          have hg_int (g : Lp ℂ p μ) : Integrable (g : ℕ → ℂ) μ := (Lp.memLp g).integrable Fact.out
          ext n
          change J_val (g₁ + g₂) n = J_val g₁ n + J_val g₂ n
          dsimp only [J_val]
          have heq : ∫ ω in {n}, (g₁ + g₂ : Lp ℂ p μ) ω ∂μ =
              (∫ ω in {n}, g₁ ω ∂μ) + ∫ ω in {n}, g₂ ω ∂μ := by
            rw [← integral_add (hg_int g₁).integrableOn (hg_int g₂).integrableOn]
            exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add g₁ g₂))
          rw [heq, mul_add]
        map_smul' c g := by
          ext n
          change J_val (c • g) n = c * J_val g n
          dsimp only [J_val]
          have heq : ∫ ω in {n}, (c • g : Lp ℂ p μ) ω ∂μ = c * ∫ ω in {n}, g ω ∂μ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c g))
          rw [heq]; ring }
      1 fun g ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_sum_le hp0_r (norm_nonneg g) (hJ_sum g)
  have hJ_norm : ‖J‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let A' : Lp ℂ p μ →L[ℂ] StrongDual ℂ (StrongDual ℂ F) :=
    (NormedSpace.inclusionInDoubleDual ℂ F).comp ((((‖lam‖ : ℝ) : ℂ) • A).comp J)
  have hA'_norm : ‖A'‖ ≤ ‖A‖ * ‖lam‖ := by
    refine opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg lam)) fun g ↦ ?_
    have hnorm_map :=
      (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).norm_map ((((‖lam‖ : ℝ) : ℂ) • A) (J g))
    change ‖NormedSpace.inclusionInDoubleDual ℂ F ((((‖lam‖ : ℝ) : ℂ) • A) (J g))‖ =
      ‖(((‖lam‖ : ℝ) : ℂ) • A) (J g)‖ at hnorm_map
    calc ‖A' g‖ = ‖A (((‖lam‖ : ℝ) : ℂ) • J g)‖ := by
          rw [comp_apply, comp_apply, hnorm_map, smul_apply, ← map_smul]
      _ ≤ ‖A‖ * ‖((‖lam‖ : ℝ) : ℂ) • J g‖ := A.le_opNorm _
      _ = ‖A‖ * (‖lam‖ * ‖J g‖) := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam)]
      _ ≤ ‖A‖ * (‖lam‖ * ‖g‖) := by
          gcongr; exact (J.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) hJ_norm)
      _ = (‖A‖ * ‖lam‖) * ‖g‖ := by ring
  have hfac' : (NormedSpace.inclusionInDoubleDual ℂ F).comp T =
      A'.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B') := by
    ext1 x
    rw [hfac]
    simp only [comp_apply, A']
    congr 1
    rw [smul_apply, ← map_smul]
    congr 1
    ext n
    simp only [lp.diagInftyToLp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    symm
    change ((‖lam‖ : ℝ) : ℂ) * J_val (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) (B' x)) n =
      lam n * B x n
    have hae : (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) (B' x) : ℕ → ℂ) =ᵐ[μ] fun k ↦ B x k :=
      (Lp.inclusionCLM_coeFn (p := p) le_top (B' x)).trans (hB_mem x).coeFn_toLp
    have hBx_int : Integrable (fun k ↦ B x k) μ :=
      (hB_mem x |>.mono_exponent (p := p) le_top).integrable Fact.out
    have hint_eq : ∫ ω in {n}, (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) (B' x)) ω ∂μ =
        w n * B x n := by
      rw [integral_congr_ae (ae_restrict_of_ae hae)]
      exact hint_sing _ hBx_int n
    dsimp only [J_val]
    rw [hint_eq]
    by_cases hn : lam n = 0
    · simp [coeff, hn]
    · have hwn_pos : 0 < w n :=
        div_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hn) _)
          (Real.rpow_pos_of_pos hlam_pos _)
      have hwnc : (w n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwn_pos.ne'
      have hlamc : ((‖lam‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
      simp only [coeff, hn, ↓reduceIte]
      field_simp [hwnc, hlamc]
  refine ⟨IsPIntegralOperator.of_probabilityMeasure μ A' B' hfac', ?_⟩
  calc T.pIntegralNorm p ≤ ‖A'‖ * ‖B'‖ := pIntegralNorm_le_of_probabilityMeasure μ A' B' hfac'
    _ ≤ (‖A‖ * ‖lam‖) * ‖B‖ := mul_le_mul hA'_norm hB'_norm (norm_nonneg _) (by positivity)
    _ = ‖A‖ * ‖lam‖ * ‖B‖ := rfl

/-- Every $p$-nuclear operator ($1 \le p < \infty$) is $p$-integral
(`DisJarTon-95, Cor. 5.24 (c)`). -/
theorem IsPNuclearOperator.isPIntegralOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) : T.IsPIntegralOperator p := by
  obtain ⟨lam, A, B, hfac⟩ := hT
  exact (pIntegral_of_pNuclearFactorization hp lam A B hfac).1

/-- For $1 \le p < \infty$, the $p$-integral norm is dominated by the $p$-nuclear norm:
$\iota_p(T) \le \nu_p(T)$ (`DisJarTon-95, Cor. 5.24 (c)`). -/
theorem pIntegralNorm_le_pNuclearNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) :
    T.pIntegralNorm p ≤ T.pNuclearNorm p := by
  obtain ⟨l₀, A₀, B₀, h₀⟩ := hT
  refine le_csInf ⟨_, l₀, A₀, B₀, h₀, rfl⟩ ?_
  rintro _ ⟨lam, A, B, hfac, rfl⟩
  rw [lp.norm_diagInftyToLp_eq]
  exact (pIntegral_of_pNuclearFactorization hp lam A B hfac).2

/-- Inclusion of ideals: $\mathcal{N}_p \le \mathcal{I}_p$ for $1 \le p < \infty$. -/
theorem pNuclearIdeal_le_pIntegralIdeal (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    pNuclearIdeal.{u} p hp ≤ pIntegralIdeal.{u} p :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.isPIntegralOperator hp

end PNuclearLePIntegral

section FinitePartitionExpectation

private lemma simpleFunc_mul_lp_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : SimpleFunc Ω ℂ) (f : Lp ℂ p μ) :
    Integrable (fun ω ↦ s ω * f ω) μ := by
  let q : ℝ≥0∞ := p.conjExponent
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  exact ((s.memLp_top μ).mono_exponent le_top : MemLp (s : Ω → ℂ) q μ).integrable_mul
    (Lp.memLp f)

private lemma exists_simpleFunc_approx_dual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (Λ : StrongDual ℂ (Lp ℂ p μ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFunc Ω ℂ, ∀ f : Lp ℂ p μ, ‖Λ f - ∫ ω, s ω * f ω ∂μ‖ ≤ ε * ‖f‖ := by
  have hbound_of_approx {q' : ℝ≥0∞} [Fact (1 ≤ q')] [q'.HolderConjugate p]
      {g : Lp ℂ q' μ} (hg : ∀ f : Lp ℂ p μ, Λ f = ∫ ω, g ω * f ω ∂μ)
      {s : SimpleFunc Ω ℂ} (hs : eLpNorm ((g : Ω → ℂ) - ⇑s) q' μ ≤ ENNReal.ofReal ε) :
      ∀ f : Lp ℂ p μ, ‖Λ f - ∫ ω, s ω * f ω ∂μ‖ ≤ ε * ‖f‖ := by
    intro f
    have hint₁ : Integrable (fun ω ↦ g ω * f ω) μ := (Lp.memLp g).integrable_mul (Lp.memLp f)
    have hint₂ : Integrable (fun ω ↦ s ω * f ω) μ := simpleFunc_mul_lp_integrable μ s f
    have heq : Λ f - ∫ ω, s ω * f ω ∂μ = ∫ ω, (g ω - s ω) * f ω ∂μ := by
      rw [hg f, ← integral_sub hint₁ hint₂]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    rw [heq, ← toReal_eNorm, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε.le (norm_nonneg f))]
    rw [ENNReal.ofReal_toReal (eNorm_ne_top)]
    calc ‖∫ ω, (g ω - s ω) * f ω ∂μ‖ₑ
        ≤ eLpNorm ((g : Ω → ℂ) - ⇑s) q' μ * eLpNorm (f : Ω → ℂ) p μ := TauCeti.enorm_integral_mul_le
      _ ≤ ENNReal.ofReal ε * ‖f‖ₑ := by
          gcongr
          rw [← MeasureTheory.Lp.eNorm_def]
      _ = ENNReal.ofReal (ε * ‖f‖) := by
          rw [← ofReal_norm, ENNReal.ofReal_mul hε.le]
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · have : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
    let g : Lp ℂ ∞ μ := (Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).symm Λ
    have hg (f : Lp ℂ 1 μ) : Λ f = ∫ ω, g ω * f ω ∂μ :=
      (DFunLike.congr_fun
        ((Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).apply_symm_apply Λ) f).symm.trans
        (Lp.dualEquiv_apply ENNReal.one_ne_top g f)
    let C : ℝ := ‖g‖
    let f' : Ω → ℂ := (Lp.aestronglyMeasurable g).mk g
    let f₀ : Ω → ℂ := fun ω ↦ if ‖f' ω‖ ≤ C then f' ω else 0
    have hf'_meas : Measurable f' := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
    have hf₀_meas : Measurable f₀ :=
      Measurable.ite (measurableSet_le hf'_meas.norm measurable_const) hf'_meas measurable_const
    have hf₀_ae : (g : Ω → ℂ) =ᵐ[μ] f₀ := by
      filter_upwards [(Lp.aestronglyMeasurable g).ae_eq_mk, Lp.ae_norm_le_norm_top g] with ω hmk hbd
      change (g : Ω → ℂ) ω = if ‖f' ω‖ ≤ C then f' ω else 0
      split_ifs with h
      · exact hmk
      · have hle : ‖f' ω‖ ≤ C := by dsimp only [f']; rw [← hmk]; exact hbd
        exact absurd hle h
    have hf₀C (ω : Ω) : f₀ ω ∈ closedBall (0 : ℂ) C := by
      rw [mem_closedBall_zero_iff]
      dsimp only [f₀]
      split_ifs with h
      · exact h
      · rw [norm_zero]; exact norm_nonneg g
    have hunif := SimpleFunc.tendstoUniformly_approxOn hf₀_meas
      (mem_closedBall_self (norm_nonneg g)) (isCompact_closedBall (0 : ℂ) C).totallyBounded
      fun ω ↦ subset_closure (hf₀C ω)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif ε hε)
    let s : SimpleFunc Ω ℂ := SimpleFunc.approxOn f₀ hf₀_meas (closedBall 0 C) 0
      (mem_closedBall_self (norm_nonneg g)) N
    refine ⟨s, hbound_of_approx hg ?_⟩
    rw [eLpNorm_congr_ae (hf₀_ae.sub EventuallyEq.rfl), eLpNorm_exponent_top
      (hf₀_meas.stronglyMeasurable.aestronglyMeasurable.sub s.aestronglyMeasurable)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ω ↦ ?_)
    have hdist : ‖f₀ ω - s ω‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hN N le_rfl ω).le
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le]
    exact hdist
  · let q : ℝ≥0∞ := p.conjExponent
    have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
    have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hp_conj_ne_top : q ≠ ∞ := by
      dsimp only [q, ENNReal.conjExponent]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (tsub_pos_of_lt hp1).ne'⟩
    let g : Lp ℂ q μ := (Lp.dualEquiv ℂ μ q p hp).symm Λ
    have hg (f : Lp ℂ p μ) : Λ f = ∫ ω, g ω * f ω ∂μ :=
      (Lp.integral_dualEquiv_symm_mul hp Λ f).symm
    obtain ⟨s, hs, _⟩ := (Lp.memLp g).exists_simpleFunc_eLpNorm_sub_lt hp_conj_ne_top
      (ENNReal.ofReal_pos.2 hε).ne'
    exact ⟨s, hbound_of_approx hg hs.le⟩

private def partitionPieceCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (c : Ω → Fin m) (j : Fin m) {p : ℝ≥0∞} (f : Lp ℂ p μ) : ℂ :=
  if μ (c ⁻¹' {j}) = 0 then 0 else
    ((μ.real (c ⁻¹' {j}))⁻¹ : ℂ) * ∫ ω in c ⁻¹' {j}, f ω ∂μ

private lemma memLp_partitionPieceCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {c : Ω → Fin m} (hc : Measurable c)
    (p : ℝ≥0∞) (f : Lp ℂ p μ) :
    MemLp (fun ω ↦ partitionPieceCoeff μ c (c ω) f) p μ :=
  MemLp.of_bound
    ((Measurable.of_discrete (f := fun j ↦ partitionPieceCoeff μ c j f)).comp
      hc).stronglyMeasurable.aestronglyMeasurable
    (Finset.univ.sum fun j : Fin m ↦ ‖partitionPieceCoeff μ c j f‖)
    (ae_of_all _ fun ω ↦ Finset.single_le_sum
      (f := fun j ↦ ‖partitionPieceCoeff μ c j f‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ (c ω)))

private lemma norm_partitionPieceCoeff_toLp_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {c : Ω → Fin m} (hc : Measurable c)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    ‖(memLp_partitionPieceCoeff μ hc p f).toLp
        (fun ω ↦ partitionPieceCoeff μ c (c ω) f)‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp0_r : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin m)) fun j ↦ c ⁻¹' {j} :=
    fun i _ j _ hij ↦ Set.disjoint_iff.2 fun ω ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin m)), c ⁻¹' {j}) = Set.univ := by
    ext ω; simp
  have hpiece_rpow (j : Fin m) :
      ∫ ω in c ⁻¹' {j}, ‖partitionPieceCoeff μ c (c ω) f‖ ^ p.toReal ∂μ ≤
        ∫ ω in c ⁻¹' {j}, ‖f ω‖ ^ p.toReal ∂μ := by
    by_cases hμj : μ (c ⁻¹' {j}) = 0
    · rw [setIntegral_measure_zero _ hμj]
      exact setIntegral_nonneg (hc (measurableSet_singleton j))
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    · have hpos : 0 < μ.real (c ⁻¹' {j}) :=
        ENNReal.toReal_pos hμj (measure_ne_top μ _)
      have hconst : ∫ ω in c ⁻¹' {j}, ‖partitionPieceCoeff μ c (c ω) f‖ ^ p.toReal ∂μ =
          μ.real (c ⁻¹' {j}) * ‖partitionPieceCoeff μ c j f‖ ^ p.toReal := by
        have hcongr : ∫ ω in c ⁻¹' {j}, ‖partitionPieceCoeff μ c (c ω) f‖ ^ p.toReal ∂μ =
            ∫ _ in c ⁻¹' {j}, ‖partitionPieceCoeff μ c j f‖ ^ p.toReal ∂μ :=
          setIntegral_congr_fun (hc (measurableSet_singleton j)) fun ω hω ↦ by
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
            rw [hω]
        rw [hcongr, setIntegral_const, smul_eq_mul]
      rw [hconst]
      simp only [partitionPieceCoeff, hμj, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, Real.mul_rpow (inv_nonneg.2 hpos.le) (norm_nonneg _),
        Real.inv_rpow hpos.le]
      have h_abs : ‖∫ ω in c ⁻¹' {j}, f ω ∂μ‖ ≤
          (μ (c ⁻¹' {j}) ^ (1 - 1 / p.toReal)).toReal *
            (eLpNorm (f : Ω → ℂ) p (μ.restrict (c ⁻¹' {j}))).toReal := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmem_res : MemLp (f : Ω → ℂ) p (μ.restrict (c ⁻¹' {j})) := (Lp.memLp f).restrict _
        simpa using hmem_res.integral_norm_le_mul_eLpNorm Fact.out
      have hrpow_le := Real.rpow_le_rpow (norm_nonneg _) h_abs hp0_r.le
      rw [Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.toReal_rpow, ← measureReal_def,
        ← Real.rpow_mul measureReal_nonneg, sub_mul, one_mul,
        div_mul_cancel₀ _ hp0_r.ne'] at hrpow_le
      have hpow_int : (eLpNorm (f : Ω → ℂ) p (μ.restrict (c ⁻¹' {j}))).toReal ^ p.toReal =
          ∫ ω in c ⁻¹' {j}, ‖f ω‖ ^ p.toReal ∂μ := by
        have hmem_res : MemLp (f : Ω → ℂ) p (μ.restrict (c ⁻¹' {j})) := (Lp.memLp f).restrict _
        have heq := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (hmem_res.toLp f)
        rw [Lp.norm_toLp] at heq
        rw [← heq]
        exact integral_congr_ae (hmem_res.coeFn_toLp.mono fun _ hω ↦
          congrArg (‖·‖ ^ p.toReal) hω)
      rw [hpow_int] at hrpow_le
      calc μ.real (c ⁻¹' {j}) * ((μ.real (c ⁻¹' {j}) ^ p.toReal)⁻¹ *
            ‖∫ ω in c ⁻¹' {j}, f ω ∂μ‖ ^ p.toReal)
          ≤ μ.real (c ⁻¹' {j}) * ((μ.real (c ⁻¹' {j}) ^ p.toReal)⁻¹ *
              (μ.real (c ⁻¹' {j}) ^ (p.toReal - 1) *
                ∫ ω in c ⁻¹' {j}, ‖f ω‖ ^ p.toReal ∂μ)) := by
            gcongr
        _ = (μ.real (c ⁻¹' {j}) ^ (1 : ℝ) * (μ.real (c ⁻¹' {j}) ^ p.toReal)⁻¹ *
              μ.real (c ⁻¹' {j}) ^ (p.toReal - 1)) * ∫ ω in c ⁻¹' {j}, ‖f ω‖ ^ p.toReal ∂μ := by
            rw [Real.rpow_one]; ring
        _ = ∫ ω in c ⁻¹' {j}, ‖f ω‖ ^ p.toReal ∂μ := by
            rw [← Real.rpow_neg hpos.le, mul_assoc (μ.real (c ⁻¹' {j}) ^ (1 : ℝ)),
              ← Real.rpow_add hpos, ← Real.rpow_add hpos]
            have hexp : (1 : ℝ) + (-p.toReal + (p.toReal - 1)) = 0 := by ring
            rw [hexp, Real.rpow_zero, one_mul]
  have hsum_eq (φ : Ω → ℝ) (hφ : Integrable φ μ) :
      ∫ ω, φ ω ∂μ = ∑ j : Fin m, ∫ ω in c ⁻¹' {j}, φ ω ∂μ := by
    rw [← setIntegral_univ, ← hunion]
    exact integral_biUnion_finset Finset.univ
      (fun j _ ↦ hc (measurableSet_singleton j)) hdisj (fun _ _ ↦ hφ.integrableOn)
  have hP_int : Integrable (fun ω ↦ ‖partitionPieceCoeff μ c (c ω) f‖ ^ p.toReal) μ :=
    (memLp_partitionPieceCoeff μ hc p f).integrable_norm_rpow hp0 hp
  have hf_int : Integrable (fun ω ↦ ‖f ω‖ ^ p.toReal) μ :=
    (Lp.memLp f).integrable_norm_rpow hp0 hp
  have hrpow_norm :
      ‖(memLp_partitionPieceCoeff μ hc p f).toLp
          (fun ω ↦ partitionPieceCoeff μ c (c ω) f)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
    have hl : ‖(memLp_partitionPieceCoeff μ hc p f).toLp
          (fun ω ↦ partitionPieceCoeff μ c (c ω) f)‖ ^ p.toReal =
        ∫ ω, ‖partitionPieceCoeff μ c (c ω) f‖ ^ p.toReal ∂μ := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp
        ((memLp_partitionPieceCoeff μ hc p f).toLp _)]
      exact integral_congr_ae ((memLp_partitionPieceCoeff μ hc p f).coeFn_toLp.mono fun _ h ↦
        congrArg (‖·‖ ^ p.toReal) h)
    rw [hl, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp f, hsum_eq _ hP_int, hsum_eq _ hf_int]
    exact Finset.sum_le_sum fun j _ ↦ hpiece_rpow j
  calc ‖(memLp_partitionPieceCoeff μ hc p f).toLp (fun ω ↦ partitionPieceCoeff μ c (c ω) f)‖
      = (‖(memLp_partitionPieceCoeff μ hc p f).toLp
          (fun ω ↦ partitionPieceCoeff μ c (c ω) f)‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0_r.ne', Real.rpow_one]
    _ ≤ (‖f‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrpow_norm (by positivity)
    _ = ‖f‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0_r.ne', Real.rpow_one]

private def partitionProj {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {c : Ω → Fin m} (hc : Measurable c)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_partitionPieceCoeff μ hc p f).toLp
        (fun ω ↦ partitionPieceCoeff μ c (c ω) f)
      map_add' f₁ f₂ := by
        have hint (g : Lp ℂ p μ) : Integrable (g : Ω → ℂ) μ := (Lp.memLp g).integrable Fact.out
        refine Lp.ext ((memLp_partitionPieceCoeff μ hc p (f₁ + f₂)).coeFn_toLp.trans ?_)
        filter_upwards [(memLp_partitionPieceCoeff μ hc p f₁).coeFn_toLp,
          (memLp_partitionPieceCoeff μ hc p f₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_partitionPieceCoeff μ hc p f₁).toLp _)
            ((memLp_partitionPieceCoeff μ hc p f₂).toLp _)] with ω h1 h2 hadd
        rw [hadd, Pi.add_apply, h1, h2]
        dsimp only [partitionPieceCoeff]
        split_ifs with hμ
        · simp
        · have heq : ∫ x in c ⁻¹' {c ω}, (f₁ + f₂ : Lp ℂ p μ) x ∂μ =
              (∫ x in c ⁻¹' {c ω}, f₁ x ∂μ) + ∫ x in c ⁻¹' {c ω}, f₂ x ∂μ := by
            rw [← integral_add (hint f₁).integrableOn (hint f₂).integrableOn]
            exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f₁ f₂))
          rw [heq, mul_add]
      map_smul' a f := by
        refine Lp.ext ((memLp_partitionPieceCoeff μ hc p (a • f)).coeFn_toLp.trans ?_)
        filter_upwards [(memLp_partitionPieceCoeff μ hc p f).coeFn_toLp,
          Lp.coeFn_smul a ((memLp_partitionPieceCoeff μ hc p f).toLp _)] with ω h1 hsm
        rw [RingHom.id_apply, hsm, Pi.smul_apply, h1]
        dsimp only [partitionPieceCoeff]
        split_ifs with hμ
        · simp
        · have heq : ∫ x in c ⁻¹' {c ω}, (a • f : Lp ℂ p μ) x ∂μ =
              a * ∫ x in c ⁻¹' {c ω}, f x ∂μ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a f))
          rw [heq, smul_eq_mul]; ring }
    1 (fun f ↦ by simpa using norm_partitionPieceCoeff_toLp_le μ hc p hp f)

private lemma norm_partitionProj_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {c : Ω → Fin m} (hc : Measurable c)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ‖partitionProj μ hc p hp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma partitionProj_apply_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {c : Ω → Fin m} (hc : Measurable c)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    (partitionProj μ hc p hp f : Ω → ℂ) =ᵐ[μ] fun ω ↦ partitionPieceCoeff μ c (c ω) f :=
  (memLp_partitionPieceCoeff μ hc p f).coeFn_toLp

private lemma pNuclear_comp_partitionProj {Ω F : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {m : ℕ} {c : Ω → Fin m} (hc : Measurable c) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (W : Lp ℂ p μ →L[ℂ] F) :
    ((W.comp (partitionProj μ hc p hp)).comp
        (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞))).IsPNuclearOperator p ∧
      ((W.comp (partitionProj μ hc p hp)).comp
        (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞))).pNuclearNorm p ≤ ‖W‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp0_r : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin m)) fun j ↦ c ⁻¹' {j} :=
    fun i _ j _ hij ↦ Set.disjoint_iff.2 fun ω ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
  have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin m)), c ⁻¹' {j}) = Set.univ := by
    ext ω; simp
  have hsum_meas : ∑ j : Fin m, μ (c ⁻¹' {j}) = 1 := by
    rw [← measure_biUnion_finset hdisj (fun j _ ↦ hc (measurableSet_singleton j)), huniv,
      measure_univ]
  have hsum_real : ∑ j : Fin m, μ.real (c ⁻¹' {j}) = 1 := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _), hsum_meas, ENNReal.toReal_one]
  let lam_val (n : ℕ) : ℂ :=
    if hlt : n < m then ((μ.real (c ⁻¹' {⟨n, hlt⟩}) ^ (1 / p.toReal) : ℝ) : ℂ) else 0
  have hlam_sum (s : Finset ℕ) : ∑ n ∈ s, ‖lam_val n‖ ^ p.toReal ≤ 1 := by
    have hle_range : ∑ n ∈ s, ‖lam_val n‖ ^ p.toReal ≤
        ∑ n ∈ Finset.range m, ‖lam_val n‖ ^ p.toReal := by
      calc ∑ n ∈ s, ‖lam_val n‖ ^ p.toReal
          = ∑ n ∈ s ∩ Finset.range m, ‖lam_val n‖ ^ p.toReal := by
            refine (Finset.sum_subset Finset.inter_subset_left fun n hns hn ↦ ?_).symm
            have hge : ¬ n < m :=
              fun hlt ↦ hn (Finset.mem_inter_of_mem hns (Finset.mem_range.2 hlt))
            simp [lam_val, hge, Real.zero_rpow hp0_r.ne']
        _ ≤ ∑ n ∈ Finset.range m, ‖lam_val n‖ ^ p.toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    refine hle_range.trans_eq ?_
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ ‖lam_val n‖ ^ p.toReal)]
    calc ∑ j : Fin m, ‖lam_val j.val‖ ^ p.toReal
        = ∑ j : Fin m, μ.real (c ⁻¹' {j}) := Finset.sum_congr rfl fun j _ ↦ by
          simp only [lam_val, j.isLt, ↓reduceDIte, Fin.eta, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg measureReal_nonneg _),
            ← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hp0_r.ne', Real.rpow_one]
      _ = 1 := hsum_real
  let lam : lp (fun _ : ℕ ↦ ℂ) p := ⟨lam_val, memℓp_gen' hlam_sum⟩
  have hlam_norm : ‖lam‖ ≤ 1 := by
    refine lp.norm_le_of_forall_sum_le hp0_r zero_le_one fun s ↦ ?_
    simpa only [Real.one_rpow, lam, lp.coe_mk] using hlam_sum s
  have hB_bound (h : Lp ℂ ∞ μ) (n : ℕ) :
      ‖if hlt : n < m then partitionPieceCoeff μ c ⟨n, hlt⟩
          (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h) else 0‖ ≤ ‖h‖ := by
    split_ifs with hlt
    · dsimp only [partitionPieceCoeff]
      split_ifs with hμ
      · rw [norm_zero]; exact norm_nonneg h
      · have hpos : 0 < μ.real (c ⁻¹' {⟨n, hlt⟩}) :=
          ENNReal.toReal_pos hμ (measure_ne_top μ _)
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        have hae : (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h : Ω → ℂ) =ᵐ[μ] h :=
          Lp.inclusionCLM_coeFn (p := p) le_top h
        have hint_le : ‖∫ ω in c ⁻¹' {⟨n, hlt⟩},
            (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h) ω ∂μ‖ ≤
            μ.real (c ⁻¹' {⟨n, hlt⟩}) * ‖h‖ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have hcongr : ∫ ω in c ⁻¹' {⟨n, hlt⟩},
              ‖(Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h) ω‖ ∂μ =
              ∫ ω in c ⁻¹' {⟨n, hlt⟩}, ‖h ω‖ ∂μ :=
            integral_congr_ae (ae_restrict_of_ae (hae.mono fun _ hω ↦ congrArg norm hω))
          rw [hcongr]
          have hle_set : ∫ ω in c ⁻¹' {⟨n, hlt⟩}, ‖h ω‖ ∂μ ≤
              ∫ _ in c ⁻¹' {⟨n, hlt⟩}, ‖h‖ ∂μ :=
            setIntegral_mono_ae_restrict ((Lp.memLp h).integrable Fact.out).norm.integrableOn
              (integrableOn_const (measure_lt_top μ _).ne)
              (ae_restrict_of_ae (Lp.ae_norm_le_norm_top h))
          simpa [setIntegral_const, smul_eq_mul] using hle_set
        calc (μ.real (c ⁻¹' {⟨n, hlt⟩}))⁻¹ *
              ‖∫ ω in c ⁻¹' {⟨n, hlt⟩}, (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h) ω ∂μ‖
            ≤ (μ.real (c ⁻¹' {⟨n, hlt⟩}))⁻¹ * (μ.real (c ⁻¹' {⟨n, hlt⟩}) * ‖h‖) := by gcongr
          _ = ‖h‖ := by field_simp
    · simp [norm_nonneg h]
  let B₀ : Lp ℂ ∞ μ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞ :=
    LinearMap.mkContinuous
      { toFun h := ⟨fun n ↦ if hlt : n < m then partitionPieceCoeff μ c ⟨n, hlt⟩
            (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h) else 0,
          memℓp_infty ⟨‖h‖, by rintro _ ⟨n, rfl⟩; exact hB_bound h n⟩⟩
        map_add' h₁ h₂ := by
          have hint (g : Lp ℂ p μ) : Integrable (g : Ω → ℂ) μ := (Lp.memLp g).integrable Fact.out
          ext n
          simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk]
          split_ifs with hlt
          · dsimp only [partitionPieceCoeff]
            split_ifs with hμ
            · simp
            · rw [map_add]
              have heq : ∫ x in c ⁻¹' {⟨n, hlt⟩},
                  (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h₁ +
                    Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h₂ : Lp ℂ p μ) x ∂μ =
                  (∫ x in c ⁻¹' {⟨n, hlt⟩},
                    (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h₁) x ∂μ) +
                  ∫ x in c ⁻¹' {⟨n, hlt⟩},
                    (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h₂) x ∂μ := by
                rw [← integral_add (hint _).integrableOn (hint _).integrableOn]
                exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add _ _))
              rw [heq, mul_add]
          · simp
        map_smul' a h := by
          ext n
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, lp.coe_mk]
          split_ifs with hlt
          · dsimp only [partitionPieceCoeff]
            split_ifs with hμ
            · simp
            · rw [map_smul]
              have heq : ∫ x in c ⁻¹' {⟨n, hlt⟩},
                  (a • Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h : Lp ℂ p μ) x ∂μ =
                  a * ∫ x in c ⁻¹' {⟨n, hlt⟩},
                    (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h) x ∂μ := by
                rw [← integral_const_mul]
                exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul _ _))
              rw [heq]; ring
          · simp }
      1 fun h ↦ by
        rw [one_mul]
        exact lp.norm_le_of_forall_le (norm_nonneg h) fun n ↦ hB_bound h n
  have hB₀_norm : ‖B₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let A_fun (z : lp (fun _ : ℕ ↦ ℂ) p) (ω : Ω) : ℂ :=
    if μ (c ⁻¹' {c ω}) = 0 then 0 else
      ((μ.real (c ⁻¹' {c ω}) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * z (c ω).val
  have hA_mem (z : lp (fun _ : ℕ ↦ ℂ) p) : MemLp (A_fun z) p μ :=
    MemLp.of_bound
      ((Measurable.of_discrete (f := fun j : Fin m ↦ if μ (c ⁻¹' {j}) = 0 then 0 else
        ((μ.real (c ⁻¹' {j}) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * z j.val)).comp
        hc).stronglyMeasurable.aestronglyMeasurable
      (Finset.univ.sum fun j : Fin m ↦
        ‖if μ (c ⁻¹' {j}) = 0 then 0 else
          ((μ.real (c ⁻¹' {j}) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * z j.val‖)
      (ae_of_all _ fun ω ↦ Finset.single_le_sum
        (f := fun j : Fin m ↦ ‖if μ (c ⁻¹' {j}) = 0 then 0 else
          ((μ.real (c ⁻¹' {j}) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * z j.val‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (c ω)))
  have hA_norm_le (z : lp (fun _ : ℕ ↦ ℂ) p) : ‖(hA_mem z).toLp (A_fun z)‖ ≤ ‖z‖ := by
    have hA_int : Integrable (fun ω ↦ ‖A_fun z ω‖ ^ p.toReal) μ :=
      (hA_mem z).integrable_norm_rpow hp0 hp
    have hpiece (j : Fin m) :
        ∫ ω in c ⁻¹' {j}, ‖A_fun z ω‖ ^ p.toReal ∂μ ≤ ‖z j.val‖ ^ p.toReal := by
      by_cases hμj : μ (c ⁻¹' {j}) = 0
      · rw [setIntegral_measure_zero _ hμj]
        exact Real.rpow_nonneg (norm_nonneg _) _
      · have hpos : 0 < μ.real (c ⁻¹' {j}) := ENNReal.toReal_pos hμj (measure_ne_top μ _)
        have hcongr : ∫ ω in c ⁻¹' {j}, ‖A_fun z ω‖ ^ p.toReal ∂μ =
            ∫ _ in c ⁻¹' {j},
              ‖((μ.real (c ⁻¹' {j}) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * z j.val‖ ^ p.toReal ∂μ :=
          setIntegral_congr_fun (hc (measurableSet_singleton j)) fun ω hω ↦ by
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
            simp [A_fun, hω, hμj]
        rw [hcongr, setIntegral_const, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg measureReal_nonneg _),
          Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _) (norm_nonneg _),
          ← Real.rpow_mul measureReal_nonneg, neg_mul, one_div_mul_cancel hp0_r.ne',
          ← mul_assoc]
        nth_rw 1 [← Real.rpow_one (μ.real (c ⁻¹' {j}))]
        rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hsum_A : ‖(hA_mem z).toLp (A_fun z)‖ ^ p.toReal ≤ ‖z‖ ^ p.toReal := by
      have hl : ‖(hA_mem z).toLp (A_fun z)‖ ^ p.toReal = ∫ ω, ‖A_fun z ω‖ ^ p.toReal ∂μ := by
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp ((hA_mem z).toLp _)]
        exact integral_congr_ae ((hA_mem z).coeFn_toLp.mono fun _ h ↦
          congrArg (‖·‖ ^ p.toReal) h)
      rw [hl, ← setIntegral_univ, ← huniv,
        integral_biUnion_finset Finset.univ (fun j _ ↦ hc (measurableSet_singleton j))
          hdisj (fun _ _ ↦ hA_int.integrableOn)]
      calc ∑ j : Fin m, ∫ ω in c ⁻¹' {j}, ‖A_fun z ω‖ ^ p.toReal ∂μ
          ≤ ∑ j : Fin m, ‖z j.val‖ ^ p.toReal := Finset.sum_le_sum fun j _ ↦ hpiece j
        _ = ∑ n ∈ (Finset.univ : Finset (Fin m)).image Fin.val, ‖z n‖ ^ p.toReal :=
            (Finset.sum_image (f := fun n : ℕ ↦ ‖z n‖ ^ p.toReal)
              (fun _ _ _ _ h ↦ Fin.ext h)).symm
        _ ≤ ‖z‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp0_r z _
    calc ‖(hA_mem z).toLp (A_fun z)‖
        = (‖(hA_mem z).toLp (A_fun z)‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0_r.ne', Real.rpow_one]
      _ ≤ (‖z‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hsum_A (by positivity)
      _ = ‖z‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0_r.ne', Real.rpow_one]
  let A₀ : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] Lp ℂ p μ :=
    LinearMap.mkContinuous
      { toFun z := (hA_mem z).toLp (A_fun z)
        map_add' z₁ z₂ := Lp.ext ((hA_mem (z₁ + z₂)).coeFn_toLp.trans <| by
          filter_upwards [(hA_mem z₁).coeFn_toLp, (hA_mem z₂).coeFn_toLp,
            Lp.coeFn_add ((hA_mem z₁).toLp _) ((hA_mem z₂).toLp _)] with ω h1 h2 hadd
          rw [hadd, Pi.add_apply, h1, h2]
          dsimp only [A_fun]
          split_ifs with hμ
          · simp
          · simp [mul_add])
        map_smul' a z := Lp.ext ((hA_mem (a • z)).coeFn_toLp.trans <| by
          filter_upwards [(hA_mem z).coeFn_toLp,
            Lp.coeFn_smul a ((hA_mem z).toLp _)] with ω h1 hsm
          rw [RingHom.id_apply, hsm, Pi.smul_apply, h1]
          dsimp only [A_fun]
          split_ifs with hμ
          · simp
          · simp; ring) }
      1 fun z ↦ by rw [one_mul]; exact hA_norm_le z
  have hA₀_norm : ‖A₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hfac : (W.comp (partitionProj μ hc p hp)).comp (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)) =
      (W.comp A₀).comp ((lp.diagInftyToLp p lam).comp B₀) := by
    ext1 h
    simp only [comp_apply]
    congr 1
    refine Lp.ext
      ((partitionProj_apply_ae μ hc p hp _).trans ((hA_mem _).coeFn_toLp.trans ?_).symm)
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only [A_fun]
    split_ifs with hμ
    · simp [partitionPieceCoeff, hμ]
    · have hpos : 0 < μ.real (c ⁻¹' {c ω}) := ENNReal.toReal_pos hμ (measure_ne_top μ _)
      have hlam_eq : lam (c ω).val = ((μ.real (c ⁻¹' {c ω}) ^ (1 / p.toReal) : ℝ) : ℂ) := by
        simp [lam, lam_val, (c ω).isLt]
      have hB_eq : (B₀ h) (c ω).val =
          partitionPieceCoeff μ c (c ω) (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞) h) := by
        simp [B₀, (c ω).isLt]
      rw [lp.diagInftyToLp_apply, hlam_eq, hB_eq, ← mul_assoc]
      have h1 : ((μ.real (c ⁻¹' {c ω}) ^ (-(1 / p.toReal)) : ℝ) : ℂ) *
          ((μ.real (c ⁻¹' {c ω}) ^ (1 / p.toReal) : ℝ) : ℂ) = 1 := by
        norm_cast
        rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
      rw [h1, one_mul]
  have hWA₀ : ‖W.comp A₀‖ ≤ ‖W‖ :=
    (opNorm_comp_le W A₀).trans (mul_le_of_le_one_right (norm_nonneg W) hA₀_norm)
  refine ⟨⟨lam, W.comp A₀, B₀, hfac⟩, ?_⟩
  calc ((W.comp (partitionProj μ hc p hp)).comp
          (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞))).pNuclearNorm p
      ≤ ‖W.comp A₀‖ * ‖lam‖ * ‖B₀‖ := pNuclearNorm_le_of_eq lam (W.comp A₀) B₀ hfac
    _ ≤ ‖W‖ * 1 * 1 := by gcongr
    _ = ‖W‖ := by ring

private lemma partitionProj_comp_of_refines {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m₁ m₂ : ℕ} {c₁ : Ω → Fin m₁} {c₂ : Ω → Fin m₂}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) {φ : Fin m₂ → Fin m₁}
    (hφ : c₁ = φ ∘ c₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (partitionProj μ hc₁ p hp).comp (partitionProj μ hc₂ p hp) = partitionProj μ hc₁ p hp := by
  ext1 f
  refine Lp.ext ((partitionProj_apply_ae μ hc₁ p hp _).trans
    ((partitionProj_apply_ae μ hc₁ p hp f).trans ?_).symm)
  refine ae_of_all _ fun ω ↦ ?_
  dsimp only [partitionPieceCoeff]
  split_ifs with hμ
  · rfl
  · congr 1
    let S : Finset (Fin m₂) := Finset.univ.filter fun i ↦ φ i = c₁ ω
    have hS_eq : c₁ ⁻¹' {c₁ ω} = ⋃ i ∈ S, c₂ ⁻¹' {i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      refine ⟨fun hx ↦ ⟨c₂ x, ?_, rfl⟩, fun ⟨i, hi, hx⟩ ↦ ?_⟩
      · rw [← Function.comp_apply (f := φ) (g := c₂), ← hφ, hx]
      · conv_lhs => rw [hφ, Function.comp_apply, hx, hi]
    have hdisj : PairwiseDisjoint (S : Set (Fin m₂)) fun i ↦ c₂ ⁻¹' {i} :=
      fun i _ j _ hij ↦ Set.disjoint_iff.2 fun x ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
    have hP₂_int : Integrable (partitionProj μ hc₂ p hp f : Ω → ℂ) μ :=
      (Lp.memLp _).integrable Fact.out
    have hf_int : Integrable (f : Ω → ℂ) μ := (Lp.memLp _).integrable Fact.out
    have hpiece_eq (i : Fin m₂) :
        ∫ x in c₂ ⁻¹' {i}, (partitionProj μ hc₂ p hp f : Ω → ℂ) x ∂μ =
          ∫ x in c₂ ⁻¹' {i}, f x ∂μ := by
      have hae : ∫ x in c₂ ⁻¹' {i}, (partitionProj μ hc₂ p hp f : Ω → ℂ) x ∂μ =
          ∫ x in c₂ ⁻¹' {i}, partitionPieceCoeff μ c₂ (c₂ x) f ∂μ :=
        integral_congr_ae (ae_restrict_of_ae (partitionProj_apply_ae μ hc₂ p hp f))
      rw [hae]
      by_cases hμi : μ (c₂ ⁻¹' {i}) = 0
      · rw [setIntegral_measure_zero _ hμi, setIntegral_measure_zero _ hμi]
      · have hpos : 0 < μ.real (c₂ ⁻¹' {i}) := ENNReal.toReal_pos hμi (measure_ne_top μ _)
        have hconst : ∫ x in c₂ ⁻¹' {i}, partitionPieceCoeff μ c₂ (c₂ x) f ∂μ =
            ∫ _ in c₂ ⁻¹' {i}, partitionPieceCoeff μ c₂ i f ∂μ :=
          setIntegral_congr_fun (hc₂ (measurableSet_singleton i)) fun x hx ↦ by
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
            rw [hx]
        rw [hconst, setIntegral_const, Complex.real_smul]
        simp only [partitionPieceCoeff, hμi, ↓reduceIte]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
    have hL : ∫ x in c₁ ⁻¹' {c₁ ω}, (partitionProj μ hc₂ p hp f : Ω → ℂ) x ∂μ =
        ∑ i ∈ S, ∫ x in c₂ ⁻¹' {i}, (partitionProj μ hc₂ p hp f : Ω → ℂ) x ∂μ := by
      rw [hS_eq]
      exact integral_biUnion_finset S (fun i _ ↦ hc₂ (measurableSet_singleton i)) hdisj
        fun _ _ ↦ hP₂_int.integrableOn
    have hR : ∫ x in c₁ ⁻¹' {c₁ ω}, f x ∂μ = ∑ i ∈ S, ∫ x in c₂ ⁻¹' {i}, f x ∂μ := by
      rw [hS_eq]
      exact integral_biUnion_finset S (fun i _ ↦ hc₂ (measurableSet_singleton i)) hdisj
        fun _ _ ↦ hf_int.integrableOn
    refine hR.trans ((Finset.sum_congr rfl fun i _ ↦ (hpiece_eq i).symm).trans ?_)
    convert hL.symm

private lemma exists_partition_norm_sub_le {Ω F : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {V : Lp ℂ p μ →L[ℂ] F} (hV : IsCompactOperator V)
    {m₀ : ℕ} {c₀ : Ω → Fin m₀} (hc₀ : Measurable c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Ω → Fin m) (hc : Measurable c) (φ : Fin m → Fin m₀),
      c₀ = φ ∘ c ∧ ‖V - V.comp (partitionProj μ hc p hp)‖ ≤ ε := by
  classical
  have hpre : IsCompactOperator (precomp ℂ V : StrongDual ℂ F →L[ℂ] StrongDual ℂ (Lp ℂ p μ)) :=
    hV.precomp
  obtain ⟨t, ht, hcover⟩ := totallyBounded_iff.1
    (hpre.totallyBounded_image_closedBall (σ₁₂ := RingHom.id ℂ) 1) (ε / 4) (by positivity)
  have : Finite t := ht.to_subtype
  have : Fintype t := Fintype.ofFinite t
  choose s hs using fun Λ : t ↦
    exists_simpleFunc_approx_dual μ hp Λ.val (ε := ε / 4) (by positivity)
  let ι := Fin m₀ × Π Λ : t, ↥((s Λ).range)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let c : Ω → Fin (Fintype.card ι) :=
    fun ω ↦ e (c₀ ω, fun Λ ↦ ⟨s Λ ω, (s Λ).mem_range_self ω⟩)
  have hc : Measurable c := by
    refine Measurable.comp Measurable.of_discrete ?_
    refine hc₀.prodMk (measurable_pi_iff.2 fun Λ ↦ ?_)
    exact (s Λ).measurable.subtype_mk
  let φ : Fin (Fintype.card ι) → Fin m₀ := fun k ↦ (e.symm k).1
  have hφ : c₀ = φ ∘ c := funext fun ω ↦ by
    dsimp only [φ, c, Function.comp_apply]
    rw [e.symm_apply_apply]
  have hs_int (Λ : t) (f : Lp ℂ p μ) :
      ∫ ω, s Λ ω * (partitionProj μ hc p hp f : Ω → ℂ) ω ∂μ =
        ∫ ω, s Λ ω * f ω ∂μ := by
    let u (k : Fin (Fintype.card ι)) : ℂ := ((e.symm k).2 Λ : ℂ)
    have hsu (ω : Ω) : s Λ ω = u (c ω) := by
      dsimp only [u, c]; rw [e.symm_apply_apply]
    have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin (Fintype.card ι)))
        fun k ↦ c ⁻¹' {k} :=
      fun i _ j _ hij ↦ Set.disjoint_iff.2 fun x ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
    have huniv : (⋃ k ∈ (Finset.univ : Finset (Fin (Fintype.card ι))), c ⁻¹' {k}) = Set.univ := by
      ext ω; simp
    have hsP_int : Integrable (fun ω ↦ s Λ ω * (partitionProj μ hc p hp f : Ω → ℂ) ω) μ :=
      simpleFunc_mul_lp_integrable μ (s Λ) _
    have hsf_int : Integrable (fun ω ↦ s Λ ω * f ω) μ :=
      simpleFunc_mul_lp_integrable μ (s Λ) f
    have hLHS : ∫ ω, s Λ ω * (partitionProj μ hc p hp f : Ω → ℂ) ω ∂μ =
        ∑ k, ∫ ω in c ⁻¹' {k}, s Λ ω * (partitionProj μ hc p hp f : Ω → ℂ) ω ∂μ := by
      rw [← setIntegral_univ, ← huniv]
      exact integral_biUnion_finset Finset.univ (fun k _ ↦ hc (measurableSet_singleton k))
        hdisj (fun _ _ ↦ hsP_int.integrableOn)
    have hRHS : ∫ ω, s Λ ω * f ω ∂μ = ∑ k, ∫ ω in c ⁻¹' {k}, s Λ ω * f ω ∂μ := by
      rw [← setIntegral_univ, ← huniv]
      exact integral_biUnion_finset Finset.univ (fun k _ ↦ hc (measurableSet_singleton k))
        hdisj (fun _ _ ↦ hsf_int.integrableOn)
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ∫ ω in c ⁻¹' {k}, s Λ ω * (partitionProj μ hc p hp f : Ω → ℂ) ω ∂μ =
        u k * ∫ ω in c ⁻¹' {k}, (partitionProj μ hc p hp f : Ω → ℂ) ω ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hc (measurableSet_singleton k)) fun ω hω ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      rw [hsu ω, hω]
    have h2 : ∫ ω in c ⁻¹' {k}, s Λ ω * f ω ∂μ = u k * ∫ ω in c ⁻¹' {k}, f ω ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hc (measurableSet_singleton k)) fun ω hω ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      rw [hsu ω, hω]
    rw [h1, h2]
    congr 1
    have hae : ∫ ω in c ⁻¹' {k}, (partitionProj μ hc p hp f : Ω → ℂ) ω ∂μ =
        ∫ ω in c ⁻¹' {k}, partitionPieceCoeff μ c (c ω) f ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (partitionProj_apply_ae μ hc p hp f))
    rw [hae]
    by_cases hμk : μ (c ⁻¹' {k}) = 0
    · rw [setIntegral_measure_zero _ hμk, setIntegral_measure_zero _ hμk]
    · have hpos : 0 < μ.real (c ⁻¹' {k}) := ENNReal.toReal_pos hμk (measure_ne_top μ _)
      have hconst : ∫ ω in c ⁻¹' {k}, partitionPieceCoeff μ c (c ω) f ∂μ =
          ∫ _ in c ⁻¹' {k}, partitionPieceCoeff μ c k f ∂μ :=
        setIntegral_congr_fun (hc (measurableSet_singleton k)) fun ω hω ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
          rw [hω]
      rw [hconst, setIntegral_const, Complex.real_smul]
      simp only [partitionPieceCoeff, hμk, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
  refine ⟨Fintype.card ι, c, hc, φ, hφ, ?_⟩
  refine opNorm_le_bound _ hε.le fun f ↦ ?_
  refine NormedSpace.norm_le_dual_bound ℂ _ (mul_nonneg hε.le (norm_nonneg f)) fun yStar ↦ ?_
  by_cases hy0 : ‖yStar‖ = 0
  · have hy_eq : yStar = 0 := norm_eq_zero.1 hy0
    simp [hy_eq]
  have hy_pos : 0 < ‖yStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
  let y₀ : StrongDual ℂ F := ((‖yStar‖⁻¹ : ℝ) : ℂ) • yStar
  have hy₀_mem : precomp ℂ V y₀ ∈
      (precomp ℂ V : StrongDual ℂ F →L[ℂ] StrongDual ℂ (Lp ℂ p μ)) '' closedBall 0 1 := by
    refine ⟨y₀, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  obtain ⟨Λ, hΛt, hΛball⟩ := mem_iUnion₂.1 (hcover hy₀_mem)
  rw [mem_ball, dist_eq_norm] at hΛball
  let fdiff : Lp ℂ p μ := f - partitionProj μ hc p hp f
  have hfdiff_norm : ‖fdiff‖ ≤ 2 * ‖f‖ := by
    calc ‖f - partitionProj μ hc p hp f‖ ≤ ‖f‖ + ‖partitionProj μ hc p hp f‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖partitionProj μ hc p hp‖ * ‖f‖ := by
          gcongr; exact (partitionProj μ hc p hp).le_opNorm f
      _ ≤ ‖f‖ + 1 * ‖f‖ := by gcongr; exact norm_partitionProj_le μ hc p hp
      _ = 2 * ‖f‖ := by ring
  have hunit : ‖(precomp ℂ V y₀) fdiff‖ ≤ ε * ‖f‖ := by
    have hdiff_eq : (precomp ℂ V y₀) fdiff =
        ((precomp ℂ V y₀ - Λ) fdiff) + (Λ fdiff - ∫ ω, s ⟨Λ, hΛt⟩ ω * fdiff ω ∂μ) +
          ∫ ω, s ⟨Λ, hΛt⟩ ω * fdiff ω ∂μ := by
      simp only [sub_apply]; ring
    have hint_diff : ∫ ω, s ⟨Λ, hΛt⟩ ω * fdiff ω ∂μ = 0 := by
      have hs₁ : Integrable (fun ω ↦ s ⟨Λ, hΛt⟩ ω * f ω) μ :=
        simpleFunc_mul_lp_integrable μ (s ⟨Λ, hΛt⟩) f
      have hs₂ : Integrable (fun ω ↦ s ⟨Λ, hΛt⟩ ω * (partitionProj μ hc p hp f : Ω → ℂ) ω) μ :=
        simpleFunc_mul_lp_integrable μ (s ⟨Λ, hΛt⟩) _
      have hcongr : ∫ ω, s ⟨Λ, hΛt⟩ ω * fdiff ω ∂μ =
          ∫ ω, s ⟨Λ, hΛt⟩ ω * f ω ∂μ -
            ∫ ω, s ⟨Λ, hΛt⟩ ω * (partitionProj μ hc p hp f : Ω → ℂ) ω ∂μ := by
        rw [← integral_sub hs₁ hs₂]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f (partitionProj μ hc p hp f)] with ω hω
        rw [hω, Pi.sub_apply, mul_sub]
      rw [hcongr, hs_int ⟨Λ, hΛt⟩ f, sub_self]
    rw [hdiff_eq, hint_diff, add_zero, sub_zero]
    calc ‖(precomp ℂ V y₀ - Λ) fdiff + Λ fdiff‖
        ≤ ‖(precomp ℂ V y₀ - Λ) fdiff‖ + ‖Λ fdiff‖ := norm_add_le _ _
      _ ≤ ‖precomp ℂ V y₀ - Λ‖ * ‖fdiff‖ + (ε / 4) * ‖fdiff‖ := by
          gcongr
          · exact (precomp ℂ V y₀ - Λ).le_opNorm fdiff
          · have hs_le := hs ⟨Λ, hΛt⟩ fdiff
            rwa [hint_diff, sub_zero] at hs_le
      _ ≤ (ε / 4) * (2 * ‖f‖) + (ε / 4) * (2 * ‖f‖) :=
          add_le_add (mul_le_mul hΛball.le hfdiff_norm (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hfdiff_norm (by positivity))
      _ = ε * ‖f‖ := by ring
  have hscale : yStar ((V - V.comp (partitionProj μ hc p hp)) f) =
      ((‖yStar‖ : ℝ) : ℂ) * (precomp ℂ V y₀) fdiff := by
    simp only [y₀, precomp_apply, smul_apply, smul_eq_mul, fdiff, sub_apply, comp_apply,
      map_sub, mul_sub]
    rw [← mul_assoc, ← mul_assoc]
    have hinv : ((‖yStar‖ : ℝ) : ℂ) * ((‖yStar‖⁻¹ : ℝ) : ℂ) = 1 := by
      norm_cast; exact mul_inv_cancel₀ hy_pos.ne'
    simp only [hinv, one_mul]
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg yStar)]
  calc ‖yStar‖ * ‖(precomp ℂ V y₀) fdiff‖ ≤ ‖yStar‖ * (ε * ‖f‖) :=
        mul_le_mul_of_nonneg_left hunit (norm_nonneg _)
    _ = ε * ‖f‖ * ‖yStar‖ := by ring

private lemma pNuclear_of_compact_comp_inclusionCLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (V : Lp ℂ p μ →L[ℂ] F) (hV : IsCompactOperator V)
    (B : E →L[ℂ] Lp ℂ ∞ μ) :
    (V.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B)).IsPNuclearOperator p ∧
      (V.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B)).pNuclearNorm p ≤ ‖V‖ * ‖B‖ := by
  let T : E →L[ℂ] F := V.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B)
  have hbound : ∀ ε > 0, T.IsPNuclearOperator p ∧ T.pNuclearNorm p ≤ ‖V‖ * ‖B‖ + ε := by
    intro ε hε
    let δ : ℝ := ε / (2 * (‖B‖ + 1))
    have hδ : 0 < δ := by positivity
    let step (n : ℕ) (S : Σ m : ℕ, {c : Ω → Fin m // Measurable c}) :
        Σ m : ℕ, {c : Ω → Fin m // Measurable c} :=
      let ex := exists_partition_norm_sub_le μ hp hV S.2.property (ε := δ * (1 / 2 : ℝ) ^ (n + 1))
        (by positivity)
      ⟨ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose⟩
    let c₀ : Ω → Fin 1 := fun _ ↦ 0
    have hc₀ : Measurable c₀ := measurable_const
    let P0 := exists_partition_norm_sub_le μ hp hV hc₀ (ε := δ * (1 / 2 : ℝ)) (by positivity)
    let seq : ℕ → Σ m : ℕ, {c : Ω → Fin m // Measurable c} :=
      Nat.rec ⟨P0.choose, P0.choose_spec.choose, P0.choose_spec.choose_spec.choose⟩
        fun n prev ↦ step (n + 1) prev
    have hseq_err (n : ℕ) :
        ‖V - V.comp (partitionProj μ (seq n).2.property p hp)‖ ≤ δ * (1 / 2 : ℝ) ^ (n + 1) := by
      cases n with
      | zero =>
        simpa only [zero_add, pow_one] using P0.choose_spec.choose_spec.choose_spec.choose_spec.2
      | succ n =>
        exact (exists_partition_norm_sub_le μ hp hV (seq n).2.property
          (ε := δ * (1 / 2 : ℝ) ^ (n + 2))
          (by positivity)).choose_spec.choose_spec.choose_spec.choose_spec.2
    have hseq_ref (n : ℕ) :
        ∃ φ : Fin (seq (n + 1)).1 → Fin (seq n).1, (seq n).2.val = φ ∘ (seq (n + 1)).2.val :=
      ⟨_, (exists_partition_norm_sub_le μ hp hV (seq n).2.property
        (ε := δ * (1 / 2 : ℝ) ^ (n + 2))
        (by positivity)).choose_spec.choose_spec.choose_spec.choose_spec.1⟩
    let Q (n : ℕ) : E →L[ℂ] F :=
      (V.comp (partitionProj μ (seq n).2.property p hp)).comp
        ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B)
    let D : ℕ → E →L[ℂ] F | 0 => Q 0 | n + 1 => Q (n + 1) - Q n
    have hQ0 : (Q 0).IsPNuclearOperator p ∧ (Q 0).pNuclearNorm p ≤ ‖V‖ * ‖B‖ := by
      obtain ⟨hQn, hQnorm⟩ := pNuclear_comp_partitionProj μ (seq 0).2.property p hp V
      refine ⟨hQn.comp_clm B, ?_⟩
      have hle := pNuclearNorm_comp_le (ContinuousLinearMap.id ℂ F) hQn B
      simp only [id_comp] at hle
      exact (hle.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul ContinuousLinearMap.norm_id_le hQnorm (pNuclearNorm_nonneg p _) zero_le_one)
        (norm_nonneg B))).trans_eq (by rw [one_mul])
    have hDn (n : ℕ) :
        (D (n + 1)).IsPNuclearOperator p ∧
          (D (n + 1)).pNuclearNorm p ≤ (δ * (1 / 2 : ℝ) ^ (n + 1)) * ‖B‖ := by
      obtain ⟨φ, hφ⟩ := hseq_ref n
      have hcomp := partitionProj_comp_of_refines μ (seq n).2.property (seq (n + 1)).2.property
        hφ p hp
      have hdiff_fac : D (n + 1) =
          (((V - V.comp (partitionProj μ (seq n).2.property p hp)).comp
            (partitionProj μ (seq (n + 1)).2.property p hp)).comp
            (Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞))).comp B := by
        ext1 x
        have heq := DFunLike.congr_fun hcomp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)) (B x))
        simp only [comp_apply] at heq
        simp only [D, Q, comp_apply, sub_apply, heq]
      obtain ⟨hWn, hWnorm⟩ := pNuclear_comp_partitionProj μ (seq (n + 1)).2.property p hp
        (V - V.comp (partitionProj μ (seq n).2.property p hp))
      refine ⟨hdiff_fac ▸ hWn.comp_clm B, ?_⟩
      rw [hdiff_fac]
      have hle := pNuclearNorm_comp_le (ContinuousLinearMap.id ℂ F) hWn B
      simp only [id_comp] at hle
      exact (hle.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul ContinuousLinearMap.norm_id_le (hWnorm.trans (hseq_err n))
          (pNuclearNorm_nonneg p _) zero_le_one)
        (norm_nonneg B))).trans_eq (by rw [one_mul])
    have hD_mem (n : ℕ) : (D n).IsPNuclearOperator p := by
      cases n with
      | zero => exact hQ0.1
      | succ n => exact (hDn n).1
    let b : ℕ → ℝ | 0 => ‖V‖ * ‖B‖ | k + 1 => (δ * (1 / 2 : ℝ) ^ (k + 1)) * ‖B‖
    have hD_norm (n : ℕ) : (D n).pNuclearNorm p ≤ b n := by
      cases n with
      | zero => exact hQ0.2
      | succ n => exact (hDn n).2
    have htail_sum : Summable fun k : ℕ ↦ (δ * (1 / 2 : ℝ) ^ (k + 1)) * ‖B‖ := by
      have hg : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) :=
        summable_geometric_two.comp_injective Nat.succ_injective
      simpa only [mul_assoc, mul_comm δ] using (hg.mul_left δ).mul_right ‖B‖
    have hD_bound_sum : Summable b := (summable_nat_add_iff 1).1 htail_sum
    have hD_sum : Summable fun n ↦ (D n).pNuclearNorm p :=
      Summable.of_nonneg_of_le (fun _ ↦ pNuclearNorm_nonneg p _) hD_norm hD_bound_sum
    obtain ⟨hD_op_sum, hD_tsum_mem⟩ := IsPNuclearOperator.tsum hp hD_mem hD_sum
    have hQ_lim : Tendsto Q atTop (𝓝 T) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul (δ * (1 / 2 : ℝ) * ‖B‖))
      rw [norm_sub_rev]
      have hdiff_Q : T - Q n =
          (V - V.comp (partitionProj μ (seq n).2.property p hp)).comp
            ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B) := by
        ext1 x; simp [T, Q]
      rw [hdiff_Q]
      calc ‖(V - V.comp (partitionProj μ (seq n).2.property p hp)).comp
              ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B)‖
          ≤ ‖V - V.comp (partitionProj μ (seq n).2.property p hp)‖ *
              ‖(Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B‖ := opNorm_comp_le _ _
        _ ≤ (δ * (1 / 2 : ℝ) ^ (n + 1)) *
              (‖Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)‖ * ‖B‖) :=
            mul_le_mul (hseq_err n) (opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (δ * (1 / 2 : ℝ) ^ (n + 1)) * (1 * ‖B‖) := by
            gcongr; exact Lp.norm_inclusionCLM_le le_top
        _ = δ * (1 / 2 : ℝ) * ‖B‖ * (1 / 2 : ℝ) ^ n := by rw [pow_succ']; ring
    have hpart_lim : Tendsto (fun N ↦ ∑ n ∈ Finset.range (N + 1), D n) atTop (𝓝 (∑' n, D n)) :=
      hD_op_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hpart_eq (N : ℕ) : ∑ n ∈ Finset.range (N + 1), D n = Q N := by
      induction N with
      | zero => simp [D]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        change Q N + (Q (N + 1) - Q N) = Q (N + 1)
        abel
    simp_rw [hpart_eq] at hpart_lim
    have hT_eq : T = ∑' n, D n := tendsto_nhds_unique hQ_lim hpart_lim
    refine ⟨hT_eq ▸ hD_tsum_mem, ?_⟩
    rw [hT_eq]
    calc (∑' n, D n).pNuclearNorm p ≤ ∑' n, (D n).pNuclearNorm p :=
          pNuclearNorm_tsum_le hp hD_mem hD_sum
      _ ≤ ∑' n, b n := hD_sum.tsum_le_tsum hD_norm hD_bound_sum
      _ = b 0 + ∑' k : ℕ, b (k + 1) := hD_bound_sum.tsum_eq_zero_add
      _ = ‖V‖ * ‖B‖ + δ * ‖B‖ := by
          congr 1
          change ∑' k : ℕ, (δ * (1 / 2 : ℝ) ^ (k + 1)) * ‖B‖ = δ * ‖B‖
          simp_rw [pow_succ', mul_assoc, tsum_mul_left, tsum_mul_right, tsum_geometric_two]
          ring
      _ ≤ ‖V‖ * ‖B‖ + ε := by
          gcongr
          dsimp only [δ]
          have hB1 : ‖B‖ ≤ ‖B‖ + 1 := by linarith
          calc (ε / (2 * (‖B‖ + 1))) * ‖B‖ ≤ (ε / (2 * (‖B‖ + 1))) * (‖B‖ + 1) := by gcongr
            _ = ε / 2 := by field_simp
            _ ≤ ε := by linarith
  refine ⟨(hbound 1 one_pos).1, le_of_forall_pos_le_add fun ε hε ↦ (hbound ε hε).2⟩

end FinitePartitionExpectation

section CompactPIntegralCharacterization

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Lifting a compact operator after a $p$-integral operator ($1 \le p < \infty$) into a Banach
space gives a $p$-nuclear operator (`DisJarTon-95, Thm. 5.27`, reverse direction). -/
theorem IsPIntegralOperator.clm_comp_isCompactOperator {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {K : G →L[ℂ] F} (hK : IsCompactOperator K)
    {S : E →L[ℂ] G} (hS : S.IsPIntegralOperator p) :
    (K.comp S).IsPNuclearOperator p := by
  classical
  obtain ⟨Ω, mΩ, μ, hμ, A, B, hfac⟩ := hS
  have hKwc : K.IsWeaklyCompact := hK.isWeaklyCompact
  have hrange : ∀ Φ : StrongDual ℂ (StrongDual ℂ G), ∃ y : F,
      NormedSpace.inclusionInDoubleDual ℂ F y =
        precomp ℂ (precomp ℂ K : StrongDual ℂ F →L[ℂ] StrongDual ℂ G) Φ := fun Φ ↦
    hKwc.range_precomp_precomp_subset ⟨Φ, rfl⟩
  let K2 : StrongDual ℂ (StrongDual ℂ G) →L[ℂ] StrongDual ℂ (StrongDual ℂ F) :=
    precomp ℂ (precomp ℂ K : StrongDual ℂ F →L[ℂ] StrongDual ℂ G)
  have hK2_comp : IsCompactOperator K2 := hK.precomp.precomp
  let V_fun (g : Lp ℂ p μ) : F := (hrange (A g)).choose
  have hV_eq (g : Lp ℂ p μ) : NormedSpace.inclusionInDoubleDual ℂ F (V_fun g) = K2 (A g) :=
    (hrange (A g)).choose_spec
  let V : Lp ℂ p μ →L[ℂ] F :=
    LinearMap.mkContinuous
      { toFun := V_fun
        map_add' g₁ g₂ := (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).injective (by
          rw [map_add]
          change NormedSpace.inclusionInDoubleDual ℂ F (V_fun (g₁ + g₂)) =
            NormedSpace.inclusionInDoubleDual ℂ F (V_fun g₁) +
              NormedSpace.inclusionInDoubleDual ℂ F (V_fun g₂)
          rw [hV_eq, hV_eq, hV_eq, map_add, map_add])
        map_smul' c g := (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).injective (by
          rw [RingHom.id_apply, map_smul]
          change NormedSpace.inclusionInDoubleDual ℂ F (V_fun (c • g)) =
            c • NormedSpace.inclusionInDoubleDual ℂ F (V_fun g)
          rw [hV_eq, hV_eq, map_smul, map_smul]) }
      (‖K2‖ * ‖A‖) fun g ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk,
          ← (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).norm_map (V_fun g)]
        change ‖NormedSpace.inclusionInDoubleDual ℂ F (V_fun g)‖ ≤ (‖K2‖ * ‖A‖) * ‖g‖
        rw [hV_eq g]
        calc ‖K2 (A g)‖ ≤ ‖K2‖ * ‖A g‖ := K2.le_opNorm _
          _ ≤ ‖K2‖ * (‖A‖ * ‖g‖) := mul_le_mul_of_nonneg_left (A.le_opNorm g) (norm_nonneg K2)
          _ = (‖K2‖ * ‖A‖) * ‖g‖ := by ring
  have hV_comp : IsCompactOperator V := by
    have hcomp_eq : (NormedSpace.inclusionInDoubleDual ℂ F).comp V = K2.comp A := by
      ext1 g; exact hV_eq g
    have htb :
        TotallyBounded (((NormedSpace.inclusionInDoubleDual ℂ F).comp V) '' closedBall 0 1) :=
      hcomp_eq ▸ (hK2_comp.comp_clm A).totallyBounded_image_closedBall 1
    have htb_pre : TotallyBounded (V '' closedBall 0 1) := by
      refine (totallyBounded_preimage
        (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).isometry.isUniformInducing htb).subset ?_
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    exact (isCompactOperator_iff_totallyBounded_image_closedBall (V : Lp ℂ p μ →ₗ[ℂ] F)
      one_pos).2 htb_pre
  have hKS_eq : K.comp S = V.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B) := by
    ext1 x
    refine (NormedSpace.inclusionInDoubleDualLi ℂ (E := F)).injective ?_
    have hV_app := hV_eq ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)) (B x))
    change NormedSpace.inclusionInDoubleDual ℂ F (K (S x)) =
      NormedSpace.inclusionInDoubleDual ℂ F (V ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)) (B x)))
    change NormedSpace.inclusionInDoubleDual ℂ F (K (S x)) =
      NormedSpace.inclusionInDoubleDual ℂ F (V_fun ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)) (B x)))
    rw [hV_app]
    have hSx := DFunLike.congr_fun hfac x
    ext1 yStar
    have hSy := DFunLike.congr_fun hSx (yStar.comp K)
    simpa [K2, precomp_apply, comp_apply, NormedSpace.dual_def] using hSy
  rw [hKS_eq]
  exact (pNuclear_of_compact_comp_inclusionCLM μ hp V hV_comp B).1

private lemma isPNuclearOperator_exists_compact_pIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {T : E →L[ℂ] F} (hT : T.IsPNuclearOperator p) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G) (_ : CompleteSpace G)
      (K : G →L[ℂ] F) (S : E →L[ℂ] G),
      IsCompactOperator K ∧ S.IsPIntegralOperator p ∧ T = K.comp S := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp0_r : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let G := lp (fun _ : ULift.{u} ℕ ↦ ℂ) p
  let e_lift : lp (fun _ : ℕ ↦ ℂ) p ≃ₗᵢ[ℂ] G :=
    { toLinearEquiv :=
        { toFun z := ⟨fun (i : ULift.{u} ℕ) ↦ z i.down, by
            have hz := (lp.memℓp z).summable hp0_r
            exact (memℓp_gen_iff hp0_r).2 ((Equiv.ulift.summable_iff).2 hz)⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          invFun w := ⟨fun n ↦ w ⟨n⟩, by
            have hw := (lp.memℓp w).summable hp0_r
            exact (memℓp_gen_iff hp0_r).2 ((Equiv.ulift.symm.summable_iff).2 hw)⟩
          left_inv _ := by ext; rfl
          right_inv _ := by ext; rfl }
      norm_map' z := by
        rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0_r.ne',
          lp.norm_rpow_eq_tsum hp0_r, lp.norm_rpow_eq_tsum hp0_r]
        exact Equiv.tsum_eq (Equiv.ulift : ULift.{u} ℕ ≃ ℕ) fun n ↦ ‖z n‖ ^ p.toReal }
  obtain ⟨lam, A, B, rfl⟩ := hT
  let r (n : ℕ) : ℝ := ∑' k : ℕ, ‖lam (n + k)‖ ^ p.toReal
  have hlam_sum : Summable fun k : ℕ ↦ ‖lam k‖ ^ p.toReal := (lp.memℓp lam).summable hp0_r
  have hr_sum (n : ℕ) : Summable fun k : ℕ ↦ ‖lam (n + k)‖ ^ p.toReal := by
    simpa only [add_comm] using (summable_nat_add_iff n).2 hlam_sum
  have hr_nonneg (n : ℕ) : 0 ≤ r n := tsum_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hr_sub (n : ℕ) : r n - r (n + 1) = ‖lam n‖ ^ p.toReal := by
    have hsplit : r n = ‖lam n‖ ^ p.toReal + r (n + 1) := by
      rw [show r n = ∑' k : ℕ, ‖lam (n + k)‖ ^ p.toReal from rfl,
        (hr_sum n).tsum_eq_zero_add, add_zero]
      congr 1
      exact tsum_congr fun k ↦ congrArg (fun m ↦ ‖lam m‖ ^ p.toReal) (by ring)
    linarith
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun n ↦ by
    have h := hr_sub n; have hnn : 0 ≤ ‖lam n‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg _) _
    linarith
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have h_eq (n : ℕ) :
        r n = (∑' k, ‖lam k‖ ^ p.toReal) - ∑ k ∈ Finset.range n, ‖lam k‖ ^ p.toReal :=
      eq_sub_of_add_eq' <| by
        have hts : (∑' i, ‖lam (i + n)‖ ^ p.toReal) = r n :=
          tsum_congr fun i ↦ by rw [add_comm]
        rw [← hts]
        exact hlam_sum.sum_add_tsum_nat_add n
    change Tendsto (fun n ↦ r n) atTop (𝓝 0)
    simp_rw [h_eq]
    rw [← sub_self (∑' k, ‖lam k‖ ^ p.toReal)]
    exact tendsto_const_nhds.sub hlam_sum.hasSum.tendsto_sum_nat
  let σ_r (n : ℕ) : ℝ := (r n) ^ (1 / (2 * p.toReal))
  have hpos_exp : (0 : ℝ) < 1 / (2 * p.toReal) := by positivity
  have hσ_lim : Tendsto σ_r atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / (2 * p.toReal))
      (Or.inr hpos_exp.le)).tendsto.comp hr_zero
    simpa only [Function.comp_def, σ_r, Real.zero_rpow hpos_exp.ne'] using h
  let σ : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨fun n ↦ (σ_r n : ℂ), memℓp_infty ⟨σ_r 0, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hr_nonneg n) _)]
    exact Real.rpow_le_rpow (hr_nonneg n) (hr_anti n.zero_le) hpos_exp.le⟩⟩
  have hσ_cof : Tendsto (fun n ↦ ‖σ n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine hσ_lim.congr fun n ↦ ?_
    change σ_r n = ‖(σ_r n : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hr_nonneg n) _)]
  let D_σ : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := lp.diagonalCLM (p := p) σ
  have hD_σ : IsCompactOperator D_σ := lp.isCompactOperator_diagonalCLM σ hσ_cof
  let μ_val (n : ℕ) : ℂ := if r n = 0 then 0 else lam n / (σ_r n : ℂ)
  have hμ_rpow (n : ℕ) : ‖μ_val n‖ ^ p.toReal ≤ 2 * (Real.sqrt (r n) - Real.sqrt (r (n + 1))) := by
    by_cases hr0 : r n = 0
    · have h0 : Real.sqrt (r (n + 1)) = 0 := by
        have h1 := hr_anti (Nat.le_succ n)
        have h2 := hr_nonneg (n + 1)
        have h3 : r (n + 1) = 0 := le_antisymm (h1.trans hr0.le) h2
        simp [h3]
      simp [μ_val, hr0, Real.zero_rpow hp0_r.ne', h0]
    · have hr_pos : 0 < r n := lt_of_le_of_ne (hr_nonneg n) (Ne.symm hr0)
      have hσ_pos : 0 < σ_r n := Real.rpow_pos_of_pos hr_pos _
      have hdiff : r n - r (n + 1) = (Real.sqrt (r n) - Real.sqrt (r (n + 1))) *
          (Real.sqrt (r n) + Real.sqrt (r (n + 1))) := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hr_nonneg n), Real.sq_sqrt (hr_nonneg (n + 1))]
      have hσp : σ_r n ^ p.toReal = Real.sqrt (r n) := by
        dsimp only [σ_r]
        rw [← Real.rpow_mul (hr_nonneg n), show 1 / (2 * p.toReal) * p.toReal = 1 / 2 by field_simp,
          Real.sqrt_eq_rpow]
      have hbd : Real.sqrt (r n) + Real.sqrt (r (n + 1)) ≤ 2 * Real.sqrt (r n) := by
        have := Real.sqrt_le_sqrt (hr_anti (Nat.le_succ n)); linarith
      have hsub_nn : 0 ≤ Real.sqrt (r n) - Real.sqrt (r (n + 1)) :=
        sub_nonneg.2 (Real.sqrt_le_sqrt (hr_anti (Nat.le_succ n)))
      simp only [μ_val, hr0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le,
        Real.div_rpow (norm_nonneg _) hσ_pos.le, hσp, ← hr_sub n, hdiff]
      calc (Real.sqrt (r n) - Real.sqrt (r (n + 1))) * (Real.sqrt (r n) + Real.sqrt (r (n + 1))) /
            Real.sqrt (r n)
          ≤ (Real.sqrt (r n) - Real.sqrt (r (n + 1))) *
              (2 * Real.sqrt (r n)) / Real.sqrt (r n) := by gcongr
        _ = 2 * (Real.sqrt (r n) - Real.sqrt (r (n + 1))) := by
            have hs_pos : 0 < Real.sqrt (r n) := Real.sqrt_pos.2 hr_pos
            field_simp
  have hμ_mem : Memℓp μ_val p := by
    refine (memℓp_gen_iff hp0_r).2
      (summable_of_sum_le (c := 2 * Real.sqrt (r 0))
        (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_)
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    calc ∑ n ∈ s, ‖μ_val n‖ ^ p.toReal ≤ ∑ n ∈ Finset.range N, ‖μ_val n‖ ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ n ∈ Finset.range N, 2 * (Real.sqrt (r n) - Real.sqrt (r (n + 1))) :=
          Finset.sum_le_sum fun n _ ↦ hμ_rpow n
      _ = 2 * (Real.sqrt (r 0) - Real.sqrt (r N)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ Real.sqrt (r k)) N]
      _ ≤ 2 * Real.sqrt (r 0) := by
          have := Real.sqrt_nonneg (r N); linarith
  let μ_seq : lp (fun _ : ℕ ↦ ℂ) p := ⟨μ_val, hμ_mem⟩
  let K : G →L[ℂ] F := (A.comp D_σ).comp e_lift.symm.toLinearIsometry.toContinuousLinearMap
  let S : E →L[ℂ] G :=
    e_lift.toLinearIsometry.toContinuousLinearMap.comp ((lp.diagInftyToLp p μ_seq).comp B)
  refine ⟨G, inferInstance, inferInstance, inferInstance, K, S,
    (hD_σ.clm_comp A).comp_clm _, ?_, ?_⟩
  · have hS_nuc : S.IsPNuclearOperator p :=
      ⟨μ_seq, e_lift.toLinearIsometry.toContinuousLinearMap, B, rfl⟩
    exact hS_nuc.isPIntegralOperator hp
  · ext1 x
    simp only [comp_apply, K, S]
    congr 1
    have hcancel :
        e_lift.symm.toLinearIsometry.toContinuousLinearMap
            (e_lift.toLinearIsometry.toContinuousLinearMap ((lp.diagInftyToLp p μ_seq) (B x))) =
          (lp.diagInftyToLp p μ_seq) (B x) :=
      e_lift.symm_apply_apply _
    rw [hcancel]
    ext n
    simp only [D_σ, lp.diagonalCLM_apply, lp.diagInftyToLp_apply]
    symm
    change (σ_r n : ℂ) * (μ_val n * B x n) = lam n * B x n
    by_cases hr0 : r n = 0
    · have h0 : ‖lam n‖ ^ p.toReal = 0 := by
        have hle := hr_sub n
        have hnn1 : 0 ≤ ‖lam n‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg _) _
        have hnn2 := hr_nonneg (n + 1)
        linarith
      have hlam0 : lam n = 0 := norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hp0_r.ne').1 h0)
      simp [μ_val, hr0, hlam0]
    · have hr_pos : 0 < r n := lt_of_le_of_ne (hr_nonneg n) (Ne.symm hr0)
      have hσ_pos : 0 < σ_r n := Real.rpow_pos_of_pos hr_pos _
      have hσc : (σ_r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
      simp only [μ_val, hr0, ↓reduceIte]
      rw [← mul_assoc, mul_div_cancel₀ _ hσc]

/-- Characterization of $p$-nuclear operators ($1 \le p < \infty$) into a Banach space via compact
left factorizations through $p$-integral operators (`DisJarTon-95, Thm. 5.27`):
$T \in \mathcal{N}_p(E, F)$ iff $T = K \circ S$ for some complex Banach space $G$,
$K \in \mathcal{K}(G, F)$, and $S \in \mathcal{I}_p(E, G)$. -/
theorem isPNuclearOperator_iff_exists_compact_isPIntegralOperator [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (T : E →L[ℂ] F) :
    T.IsPNuclearOperator p ↔
      ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G) (_ : CompleteSpace G)
        (K : G →L[ℂ] F) (S : E →L[ℂ] G),
        IsCompactOperator K ∧ S.IsPIntegralOperator p ∧ T = K.comp S :=
  ⟨isPNuclearOperator_exists_compact_pIntegral hp, fun ⟨_, _, _, _, _, _, hK, hS, hT⟩ ↦
    hT ▸ hS.clm_comp_isCompactOperator hp hK⟩

end CompactPIntegralCharacterization

section FiniteDimensionalCoincidence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every $p$-integral operator ($1 \le p < \infty$) into a finite-dimensional complex normed space
is $p$-nuclear (`DisJarTon-95, Thm. 5.26`). -/
theorem IsPIntegralOperator.isPNuclearOperator_of_finiteDimensional [FiniteDimensional ℂ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p) :
    T.IsPNuclearOperator p := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨Ω, mΩ, μ, hμ, A, B, hfac⟩ := hT
  let κEquiv : F ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ F) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ (E := F))
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  let V : Lp ℂ p μ →L[ℂ] F := κEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp A
  have hV_comp : IsCompactOperator V := LinearMap.HasFiniteRange.isCompactOperator
    (LinearMap.HasFiniteRange.of_isNoetherian_rng)
  have hT_eq : T = V.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B) := by
    ext1 x
    have hx' : κEquiv (T x) = A ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)) (B x)) :=
      DFunLike.congr_fun hfac x
    simpa [V, comp_apply] using congrArg κEquiv.symm hx'
  rw [hT_eq]
  exact (pNuclear_of_compact_comp_inclusionCLM μ hp V hV_comp B).1

/-- Isometric equality $\nu_p(T) = \iota_p(T)$ for operators into a finite-dimensional complex
normed space ($1 \le p < \infty$, `DisJarTon-95, Thm. 5.26`). -/
theorem pNuclearNorm_eq_pIntegralNorm_of_finiteDimensional [FiniteDimensional ℂ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : E →L[ℂ] F} (hT : T.IsPIntegralOperator p) :
    T.pNuclearNorm p = T.pIntegralNorm p := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  refine le_antisymm ?_
    (pIntegralNorm_le_pNuclearNorm hp (hT.isPNuclearOperator_of_finiteDimensional hp))
  let κEquiv : F ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ F) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ (E := F))
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  obtain ⟨Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀⟩ := hT
  refine le_csInf ⟨_, Ω₀, mΩ₀, μ₀, hμ₀, A₀, B₀, h₀, rfl⟩ ?_
  rintro _ ⟨Ω, mΩ, μ, hμ, A, B, hfac, rfl⟩
  let V : Lp ℂ p μ →L[ℂ] F := κEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp A
  have hV_comp : IsCompactOperator V := LinearMap.HasFiniteRange.isCompactOperator
    (LinearMap.HasFiniteRange.of_isNoetherian_rng)
  have hV_norm : ‖V‖ ≤ ‖A‖ := by
    refine opNorm_le_bound _ (norm_nonneg A) fun g ↦ ?_
    change ‖κEquiv.symm (A g)‖ ≤ ‖A‖ * ‖g‖
    rw [κEquiv.symm.norm_map]
    exact A.le_opNorm g
  have hT_eq : T = V.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B) := by
    ext1 x
    have hx' : κEquiv (T x) = A ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)) (B x)) :=
      DFunLike.congr_fun hfac x
    simpa [V, comp_apply] using congrArg κEquiv.symm hx'
  calc T.pNuclearNorm p
      = (V.comp ((Lp.inclusionCLM ℂ μ (le_top : p ≤ ∞)).comp B)).pNuclearNorm p := by
        rw [← hT_eq]
    _ ≤ ‖V‖ * ‖B‖ := (pNuclear_of_compact_comp_inclusionCLM μ hp V hV_comp B).2
    _ ≤ ‖A‖ * ‖B‖ := mul_le_mul_of_nonneg_right hV_norm (norm_nonneg B)

end FiniteDimensionalCoincidence

end ContinuousLinearMap

end
