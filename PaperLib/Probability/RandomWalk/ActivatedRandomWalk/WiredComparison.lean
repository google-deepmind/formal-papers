/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.WiredChain
public import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.MassConservation
public import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.PoissonComparison

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Rolla–Tournier Wired-to-Infinite-Volume Threshold Comparison in All Dimensions

Unconditional proof under standard Lean axioms that in every dimension `d ≥ 1` (`[NeZero d]`) and
for every real sleep parameter `lam : ℝ`, the infinite-volume critical density
`arwCriticalDensity d lam` is bounded above by the uniformly driven wired-chain threshold density
`wiredThresholdDensity d lam` on `[1, L]^d ⊆ ℤ^d`.

## Main results

- `PaperLib.ProbabilityTheory.integral_totalSleepingCount_poissonLatticeLaw`: Poisson-multinomial
  thinning identity equating the expected finite-cube sleeping count under
  `poissonLatticeLaw d r ⊗ ℙ_λ` on `posLatticeBox d L` (`1 ≤ L`) to the `Po(r * L^d)` mixture of
  `wiredExpectedSleepingCount d lam L`.
- `PaperLib.ProbabilityTheory.wiredExpectedSleepingCount_add_le`: upper `1`-Lipschitz step bound
  `wiredExpectedSleepingCount d lam L (k + m) ≤ wiredExpectedSleepingCount d lam L k + m`.
- `PaperLib.ProbabilityTheory.arwCriticalDensity_le_of_limsup_wiredDensityRatio_lt_all_dim`: if
  `0 < t` and `Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t`, then
  `arwCriticalDensity d lam ≤ t`.
- `PaperLib.ProbabilityTheory.arwCriticalDensity_le_wiredThresholdDensity_all_dim`:
  `arwCriticalDensity d lam ≤ wiredThresholdDensity d lam` in all dimensions `d ≥ 1`.

## References

* L. T. Rolla and L. Tournier, *Non-fixation for biased activated random walks*, Ann. Inst. Henri
  Poincaré Probab. Stat. 54 (2018), 938–951, Proposition 3.
* L. T. Rolla, V. Sidoravicius, and O. Zindy, *Universality and sharpness in activated random
  walks*, Ann. Henri Poincaré 20 (2019), 1823–1835, Theorem 1.
* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open Convexity MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Poisson–Multinomial Thinning Identity for Wired Expected Sleeping Counts -/

section PoissonThinning

private def extendPosBoxCfg {d L : ℕ} (k : ↥(posLatticeBox d L) → ℕ) : (Fin d → ℤ) → ℕ :=
  fun z ↦ if hz : z ∈ posLatticeBox d L then k ⟨z, hz⟩ else 0

private def countTuple {d L n : ℕ}
    (u : Fin n → ↥(posLatticeBox d L)) : ↥(posLatticeBox d L) → ℕ :=
  fun i ↦ (Finset.univ.filter fun j : Fin n ↦ u j = i).card

private def finSuccEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private noncomputable def uniformPosBoxSimplex (d L : ℕ) (hL : 1 ≤ L) :
    StdSimplex ℝ≥0 ↥(posLatticeBox d L) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((L ^ d : ℕ) : ℝ≥0)⁻¹
  nonneg _ := bot_le
  total := by
    have hpos : (0 : ℝ≥0) < ((L ^ d : ℕ) : ℝ≥0) := by positivity
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, card_posLatticeBox, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'

private lemma uniformPosBoxSimplex_weights {d L : ℕ} (hL : 1 ≤ L) (i : ↥(posLatticeBox d L)) :
    (uniformPosBoxSimplex d L hL).weights i = ((L ^ d : ℕ) : ℝ≥0)⁻¹ := by
  simp [uniformPosBoxSimplex]

private lemma wiredConfigCount_terminalBoolConfig_eq {V : Type*} [DecidableEq V]
    {Λ : Finset V} {η : V → ℕ} {ω : ARWStack V} (hstab : StabilizesOn Λ ω (initConfig η)) :
    wiredConfigCount (terminalBoolConfig Λ (initConfig η) ω) = totalSleepingCount Λ η ω := by
  rcases (stabilizesOn_iff Λ ω (initConfig η)).mp hstab with ⟨β, hβ⟩
  rw [wiredConfigCount_def, Finset.card_filter, totalSleepingCount_def, ← Finset.sum_attach Λ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [terminalBoolConfig_apply, terminalStateConfig_initConfig,
    terminalConfig_eq_of_isStabilizingSeq hβ, sleepField_eq_of_isStabilizingSeq hβ x.val]
  have hna := hβ.2 x.val x.property
  cases hs : toppleOn Λ ω (initConfig η) β x.val with
  | zero => rfl
  | sleepy => rfl
  | active n => exact (hna (hs ▸ ARWState.isActive_active_prop n)).elim

private lemma empirical_terminalBoolConfig_avg {d L : ℕ} [NeZero d] (hL : 1 ≤ L) (lam : ℝ)
    (n : ℕ) (w' : ↥(posLatticeBox d L) → Bool) :
    let p := uniformPosBoxSimplex d L hL
    ∫ u : Fin n → ↥(posLatticeBox d L),
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | terminalBoolConfig (posLatticeBox d L)
          (initConfig (extendPosBoxCfg (countTuple u))) ω = w'}
      ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) =
      wiredUniformChainVec d lam L n w' := by
  intro p
  let Q_L := posLatticeBox d L
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have hadj := latticeNeighbors_nonempty d
  have hEsc := hasEscapePaths_posLatticeBox d L
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have hpi_real : ∀ (m : ℕ) (u : Fin m → ↥Q_L),
      (Measure.pi fun _ : Fin m ↦ categoricalMeasure p).real {u} = ((L ^ d : ℝ)⁻¹) ^ m :=
    fun m u ↦ by
      rw [measureReal_def, Measure.pi_singleton]
      dsimp only [p]
      simp only [categoricalMeasure_singleton, uniformPosBoxSimplex_weights hL, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, Nat.cast_pow]
  induction n generalizing w' with
  | zero =>
    rw [integral_fintype Integrable.of_finite]
    have hu0 : ∀ u : Fin 0 → ↥Q_L, extendPosBoxCfg (countTuple u) = 0 := fun u ↦ by
      ext z; simp [extendPosBoxCfg, countTuple]
    have hterm0 : ∀ ω : ARWStack (Fin d → ℤ),
        terminalBoolConfig Q_L (initConfig 0) ω = fun _ ↦ false := fun ω ↦ by
      have hβ : IsStabilizingSeq Q_L ω (initConfig 0) [] :=
        ⟨trivial, fun x hx ↦ by simp [toppleOn_nil, restrictConfig_apply, hx]⟩
      ext x
      rw [terminalBoolConfig_apply, terminalStateConfig_eq_of_isStabilizingSeq hβ]
      simp [toppleOn_nil, restrictConfig_apply, x.property]
    let u₀ : Fin 0 → ↥Q_L := Fin.elim0
    have huniv0 : (Finset.univ : Finset (Fin 0 → ↥Q_L)) = {u₀} := by
      ext u; rw [Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun j ↦ j.elim0, fun _ ↦ Finset.mem_univ u⟩
    rw [huniv0, Finset.sum_singleton, hpi_real 0 u₀, pow_zero, hu0, smul_eq_mul, one_mul,
      wiredUniformChainVec_def, pow_zero, Matrix.vecMul_one]
    dsimp only [Q_L] at hterm0 ⊢
    by_cases hw : w' = fun _ ↦ false
    · subst hw
      have hset : {ω : ARWStack (Fin d → ℤ) |
          terminalBoolConfig (posLatticeBox d L) (initConfig 0) ω = fun _ ↦ false} = Set.univ :=
        Set.eq_univ_iff_forall.mpr hterm0
      rw [hset, probReal_univ, ite_eq_left rfl]
    · have hemp : {ω : ARWStack (Fin d → ℤ) |
          terminalBoolConfig (posLatticeBox d L) (initConfig 0) ω = w'} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
          have hω' : terminalBoolConfig (posLatticeBox d L) (initConfig 0) ω = w' := hω
          exact hw (hω'.symm.trans (hterm0 ω))
      rw [hemp, measureReal_empty, ite_eq_right hw]
  | succ n ih =>
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hpi_real (n + 1), smul_eq_mul]
    rw [Fintype.sum_equiv (finSuccEquiv ↥Q_L n) _
      (fun q : ↥Q_L × (Fin n → ↥Q_L) ↦ ((L ^ d : ℝ)⁻¹) ^ (n + 1) *
        μ.real {ω | terminalBoolConfig Q_L
          (initConfig (extendPosBoxCfg (countTuple ((finSuccEquiv ↥Q_L n).symm q)))) ω = w'})
      (fun f ↦ by rw [Equiv.symm_apply_apply]),
      Fintype.sum_prod_type]
    have hstep_cfg : ∀ (v : ↥Q_L) (u : Fin n → ↥Q_L),
        initConfig (extendPosBoxCfg (countTuple ((finSuccEquiv ↥Q_L n).symm (v, u)))) =
          Function.update (initConfig (extendPosBoxCfg (countTuple u))) v.val
            ((initConfig (extendPosBoxCfg (countTuple u)) v.val).addActive) := fun v u ↦ by
      have hcnt : ∀ i : ↥Q_L, countTuple ((finSuccEquiv ↥Q_L n).symm (v, u)) i =
          (if v = i then 1 else 0) + countTuple u i := fun i ↦ by
        simp only [countTuple, Finset.card_filter]
        rw [Fin.sum_univ_succ]; rfl
      ext z; by_cases hz : z ∈ Q_L
      · by_cases hzv : z = v.val
        · subst hzv
          have hveq : (⟨v.val, hz⟩ : ↥Q_L) = v := rfl
          rw [Function.update_self, initConfig_apply, initConfig_apply, extendPosBoxCfg,
            dite_eq_left hz, extendPosBoxCfg, dite_eq_left hz, hveq, hcnt v, ite_eq_left rfl,
            Nat.add_comm 1]
          cases countTuple u v <;> rfl
        · rw [Function.update_of_ne hzv, initConfig_apply, initConfig_apply, extendPosBoxCfg,
            dite_eq_left hz, extendPosBoxCfg, dite_eq_left hz, hcnt ⟨z, hz⟩,
            ite_eq_right (fun hv ↦ hzv (congrArg Subtype.val hv.symm)), zero_add]
      · have hzv : z ≠ v.val := fun h ↦ hz (h ▸ v.property)
        rw [Function.update_of_ne hzv, initConfig_apply, initConfig_apply,
          extendPosBoxCfg, dite_eq_right hz, extendPosBoxCfg, dite_eq_right hz]
    have hinner : ∀ (v : ↥Q_L) (u : Fin n → ↥Q_L),
        μ.real {ω | terminalBoolConfig Q_L
          (initConfig (extendPosBoxCfg (countTuple ((finSuccEquiv ↥Q_L n).symm (v, u))))) ω = w'} =
        ∑ w : ↥Q_L → Bool,
          μ.real {ω | terminalBoolConfig Q_L (initConfig (extendPosBoxCfg (countTuple u))) ω = w} *
            wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v.val w w' := fun v u ↦ by
      rw [hstep_cfg v u, measureReal_terminalBoolConfig_update_addActive hadj hEsc lam _
          v.property w']
      rfl
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ u : Fin n → ↥Q_L, ∑ v : ↥Q_L, ∑ w : ↥Q_L → Bool,
        ((L ^ d : ℝ)⁻¹) ^ (n + 1) *
          (μ.real {ω | terminalBoolConfig Q_L
              (initConfig (extendPosBoxCfg (countTuple u))) ω = w} *
            wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v.val w w') =
        ∑ w : ↥Q_L → Bool,
          (∑ u : Fin n → ↥Q_L, ((L ^ d : ℝ)⁻¹) ^ n *
            μ.real {ω | terminalBoolConfig Q_L
              (initConfig (extendPosBoxCfg (countTuple u))) ω = w}) *
          ((L ^ d : ℝ)⁻¹ * ∑ v ∈ Q_L,
            wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v w w') := by
      calc ∑ u : Fin n → ↥Q_L, ∑ v : ↥Q_L, ∑ w : ↥Q_L → Bool,
              ((L ^ d : ℝ)⁻¹) ^ (n + 1) *
                (μ.real {ω | terminalBoolConfig Q_L
                    (initConfig (extendPosBoxCfg (countTuple u))) ω = w} *
                  wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v.val w w')
          = ∑ u : Fin n → ↥Q_L, ∑ w : ↥Q_L → Bool, ∑ v : ↥Q_L,
              (((L ^ d : ℝ)⁻¹) ^ n *
                μ.real {ω | terminalBoolConfig Q_L
                  (initConfig (extendPosBoxCfg (countTuple u))) ω = w}) *
              ((L ^ d : ℝ)⁻¹ * wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v.val w w') :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by
                rw [pow_succ]; ring
        _ = ∑ w : ↥Q_L → Bool,
              (∑ u : Fin n → ↥Q_L, ((L ^ d : ℝ)⁻¹) ^ n *
                μ.real {ω | terminalBoolConfig Q_L
                  (initConfig (extendPosBoxCfg (countTuple u))) ω = w}) *
              ((L ^ d : ℝ)⁻¹ * ∑ v ∈ Q_L,
                wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v w w') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hsum_v : ∑ v ∈ Q_L, wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v w w' =
                ∑ v : ↥Q_L, wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v.val w w' := by
              rw [← Finset.sum_attach Q_L (fun v ↦
                wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v w w'), Finset.attach_eq_univ]
            rw [hsum_v, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum Finset.univ _ _).symm
    rw [hswap]
    have hunif_mat : ∀ w : ↥Q_L → Bool,
        (L ^ d : ℝ)⁻¹ * ∑ v ∈ Q_L, wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v w w' =
          wiredUniformMatrix Q_L (latticeNeighbors d) lam w w' := fun w ↦ by
      rw [wiredUniformMatrix_apply_of_nonempty (posLatticeBox_nonempty d hL), card_posLatticeBox,
        Nat.cast_pow]
    have hih_sum : ∀ w : ↥Q_L → Bool,
        ∑ u : Fin n → ↥Q_L, ((L ^ d : ℝ)⁻¹) ^ n *
          μ.real {ω | terminalBoolConfig Q_L
            (initConfig (extendPosBoxCfg (countTuple u))) ω = w} =
        wiredUniformChainVec d lam L n w := fun w ↦ by
      rw [← ih w, integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun u _ ↦ by rw [hpi_real n u, smul_eq_mul]
    simp_rw [hunif_mat, hih_sum]
    rw [wiredUniformChainVec_def, wiredUniformChainVec_def, pow_succ, ← Matrix.vecMul_vecMul,
      Matrix.vecMul, dotProduct]

private lemma integral_multinomial_totalSleepingCount {d L : ℕ} [NeZero d] (hL : 1 ≤ L)
    (lam : ℝ) (n : ℕ) :
    let p := uniformPosBoxSimplex d L hL
    ∫ k : ↥(posLatticeBox d L) → ℕ,
      (∫ ω, (totalSleepingCount (posLatticeBox d L) (extendPosBoxCfg k) ω : ℝ)
        ∂arwStackMeasure (latticeNeighbors d) lam)
      ∂multinomialMeasure n p =
      wiredExpectedSleepingCount d lam L n := by
  intro p
  let Q_L := posLatticeBox d L
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have hadj := latticeNeighbors_nonempty d
  have hEsc := hasEscapePaths_posLatticeBox d L
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  let g : (↥Q_L → ℕ) → ℝ := fun k ↦ ∫ ω, (totalSleepingCount Q_L (extendPosBoxCfg k) ω : ℝ) ∂μ
  have hg_eq : ∀ k : ↥Q_L → ℕ, g k = ∑ w : ↥Q_L → Bool,
      μ.real {ω | terminalBoolConfig Q_L (initConfig (extendPosBoxCfg k)) ω = w} *
        (wiredConfigCount w : ℝ) := fun k ↦ by
    have hstab_ae := ae_stabilizesOn_arwStackMeasure hadj hEsc lam (extendPosBoxCfg k)
    have hae : ∀ᵐ ω ∂μ, (totalSleepingCount Q_L (extendPosBoxCfg k) ω : ℝ) =
        (wiredConfigCount (terminalBoolConfig Q_L (initConfig (extendPosBoxCfg k)) ω) : ℝ) :=
      hstab_ae.mono fun ω hst ↦ by rw [wiredConfigCount_terminalBoolConfig_eq hst]
    dsimp only [g]
    rw [integral_congr_ae hae]
    let f_wc : (↥Q_L → Bool) → ℝ := fun w ↦ (wiredConfigCount w : ℝ)
    change ∫ a, f_wc (terminalBoolConfig Q_L (initConfig (extendPosBoxCfg k)) a) ∂μ = _
    rw [← integral_map (measurable_terminalBoolConfig Q_L _).aemeasurable
        (Measurable.of_discrete (f := f_wc)).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_measureReal_apply (measurable_terminalBoolConfig Q_L _) (measurableSet_singleton w),
      smul_eq_mul]
    rfl
  have hmap : (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map countTuple =
      multinomialMeasure n p := by
    have h1 := TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin n) p
    rw [Fintype.card_fin] at h1
    exact h1
  rw [← hmap, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  change ∫ u : Fin n → ↥Q_L, g (countTuple u) ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) = _
  simp_rw [hg_eq]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, wiredExpectedSleepingCount_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_mul_const, empirical_terminalBoolConfig_avg hL lam n w]

private lemma map_restrict_poissonLatticeLaw (d L : ℕ) (r : ℝ≥0) :
    (poissonLatticeLaw d r).map (posLatticeBox d L).restrict =
      Measure.pi (fun _ : ↥(posLatticeBox d L) ↦ poissonMeasure r) := by
  let Q_L := posLatticeBox d L
  have hind : iIndepFun (fun (i : ↥Q_L) (η : (Fin d → ℤ) → ℕ) ↦ η i.val)
      (poissonLatticeLaw d r) := by
    rw [poissonLatticeLaw_def]
    exact (iIndepFun_infinitePi (P := fun _ : Fin d → ℤ ↦ poissonMeasure r)
      (X := fun _ ↦ id) fun _ ↦ measurable_id).precomp Subtype.val_injective
  have hmeas : ∀ i : ↥Q_L, AEMeasurable (fun η : (Fin d → ℤ) → ℕ ↦ η i.val)
      (poissonLatticeLaw d r) := fun i ↦ (measurable_pi_apply i.val).aemeasurable
  have hmarg : ∀ i : ↥Q_L, (poissonLatticeLaw d r).map (fun η ↦ η i.val) = poissonMeasure r :=
    fun i ↦ by rw [poissonLatticeLaw_def]; exact Measure.infinitePi_map_eval _ i.val
  change (poissonLatticeLaw d r).map (fun η (i : ↥Q_L) ↦ η i.val) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind]
  congr 1; funext i; exact hmarg i

/-- **Poisson–multinomial thinning identity on `posLatticeBox d L` (`1 ≤ L`)**: the expected
sleeping count under `poissonLatticeLaw d r ⊗ ℙ_λ` equals the `Po(r * L^d)` expectation of
`wiredExpectedSleepingCount d lam L`. -/
theorem integral_totalSleepingCount_poissonLatticeLaw (d : ℕ) [NeZero d] (lam : ℝ)
    {L : ℕ} (hL : 1 ≤ L) (r : ℝ≥0) :
    ∫ q, (totalSleepingCount (posLatticeBox d L) q.1 q.2 : ℝ)
        ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam) =
      ∫ n : ℕ, wiredExpectedSleepingCount d lam L n
        ∂poissonMeasure (r * ((L ^ d : ℕ) : ℝ≥0)) := by
  let Q_L := posLatticeBox d L
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let p := uniformPosBoxSimplex d L hL
  let R : ℝ≥0 := r * ((L ^ d : ℕ) : ℝ≥0)
  have _ (n : ℕ) : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  have hrate : ∀ i : ↥Q_L, R * p.weights i = r := fun i ↦ by
    have hpos : ((L ^ d : ℕ) : ℝ≥0) ≠ 0 := by positivity
    dsimp only [R]; rw [uniformPosBoxSimplex_weights hL i, mul_assoc, mul_inv_cancel₀ hpos, mul_one]
  have hbind : (poissonMeasure R).bind (fun n ↦ multinomialMeasure n p) =
      Measure.pi (fun _ : ↥Q_L ↦ poissonMeasure r) := by
    rw [TauCeti.Probability.bind_poissonMeasure_multinomialMeasure R p]
    congr 1; funext i; rw [hrate i]
  have _ : IsProbabilityMeasure ((poissonMeasure R).bind fun n ↦ multinomialMeasure n p) := by
    rw [hbind]; infer_instance
  let g : (↥Q_L → ℕ) → ℝ := fun k ↦ ∫ ω, (totalSleepingCount Q_L (extendPosBoxCfg k) ω : ℝ) ∂μ
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hg_bd : ∀ k, g k ≤ (L ^ d : ℝ) := fun k ↦ by
    have hint : Integrable (fun ω ↦ (totalSleepingCount Q_L (extendPosBoxCfg k) ω : ℝ)) μ :=
      (integrable_const ((Q_L.card : ℕ) : ℝ)).mono'
        (Measurable.of_discrete.comp (measurable_totalSleepingCount Q_L _)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast totalSleepingCount_le_card Q_L _ ω)
    calc g k ≤ ∫ _ω, ((Q_L.card : ℕ) : ℝ) ∂μ :=
          integral_mono hint (integrable_const _) fun ω ↦ by
            exact_mod_cast totalSleepingCount_le_card Q_L _ ω
      _ = (L ^ d : ℝ) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul, card_posLatticeBox, Nat.cast_pow]
  have hS_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (totalSleepingCount Q_L q.1 q.2 : ℝ)) ((poissonLatticeLaw d r).prod μ) :=
    (integrable_const ((Q_L.card : ℕ) : ℝ)).mono'
      (Measurable.of_discrete.comp (measurable_totalSleepingCount_prod Q_L)).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast totalSleepingCount_le_card Q_L q.1 q.2)
  have hcfg_eq : ∀ (η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)),
      totalSleepingCount Q_L η ω = totalSleepingCount Q_L (extendPosBoxCfg (Q_L.restrict η)) ω :=
    fun η ω ↦ by
      have hrestr : restrictConfig Q_L (initConfig η) =
          restrictConfig Q_L (initConfig (extendPosBoxCfg (Q_L.restrict η))) := by
        ext z; dsimp only [Q_L]
        by_cases hz : z ∈ posLatticeBox d L <;>
          simp [restrictConfig_apply, extendPosBoxCfg, Finset.restrict, hz]
      have hleg : ∀ α, IsLegalSeq Q_L ω (initConfig η) α ↔
          IsLegalSeq Q_L ω (initConfig (extendPosBoxCfg (Q_L.restrict η))) α := fun α ↦ by
        rw [← isLegalSeq_restrictConfig Q_L ω (initConfig η) α, hrestr, isLegalSeq_restrictConfig]
      have htop : ∀ α, toppleOn Q_L ω (initConfig η) α =
          toppleOn Q_L ω (initConfig (extendPosBoxCfg (Q_L.restrict η))) α := fun α ↦ by
        rw [← toppleOn_restrictConfig Q_L ω (initConfig η) α, hrestr, toppleOn_restrictConfig]
      have hst : StabilizesOn Q_L ω (initConfig η) ↔
          StabilizesOn Q_L ω (initConfig (extendPosBoxCfg (Q_L.restrict η))) := by
        simp only [stabilizesOn_iff, isStabilizingSeq_iff, hleg, htop]
      rw [totalSleepingCount_def, totalSleepingCount_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hs : StabilizesOn Q_L ω (initConfig η)
      · rcases (stabilizesOn_iff _ _ _).mp hs with ⟨β, hβ⟩
        have hβ' : IsStabilizingSeq Q_L ω (initConfig (extendPosBoxCfg (Q_L.restrict η))) β :=
          ⟨(hleg β).mp hβ.1, by rw [← htop β]; exact hβ.2⟩
        rw [sleepField_eq_of_isStabilizingSeq hβ x, sleepField_eq_of_isStabilizingSeq hβ' x,
          htop β]
      · rw [sleepField_of_not_stabilizesOn hs x,
          sleepField_of_not_stabilizesOn (mt hst.mpr hs) x]
  have hLHS : ∫ q, (totalSleepingCount Q_L q.1 q.2 : ℝ) ∂(poissonLatticeLaw d r).prod μ =
      ∫ k, g k ∂(poissonMeasure R).bind (fun n ↦ multinomialMeasure n p) := by
    rw [integral_prod _ hS_int, hbind, ← map_restrict_poissonLatticeLaw d L r,
      integral_map (Finset.measurable_restrict Q_L).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun η ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hcfg_eq η ω]))
  rw [hLHS]
  have hg_bind_int : Integrable g ((poissonMeasure R).bind fun n ↦ multinomialMeasure n p) :=
    Integrable.of_mem_Icc 0 (L ^ d : ℝ) Measurable.of_discrete.aemeasurable
      (Eventually.of_forall fun k ↦ ⟨hg_nn k, hg_bd k⟩)
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hg_bind_int]
  exact integral_congr_ae (Eventually.of_forall fun n ↦
    integral_multinomial_totalSleepingCount hL lam n)

end PoissonThinning

/-! ### 2. Step-Lipschitz Bound, Cube Translation, and Critical-Density Comparison -/

section WiredThresholdComparison

private lemma wiredUniformMatrix_eq_zero_of_count_gt {d L : ℕ} [NeZero d] (hL : 1 ≤ L)
    (lam : ℝ) {w w' : ↥(posLatticeBox d L) → Bool}
    (hgt : wiredConfigCount w + 1 < wiredConfigCount w') :
    wiredUniformMatrix (posLatticeBox d L) (latticeNeighbors d) lam w w' = 0 := by
  let Q_L := posLatticeBox d L
  have hadj := latticeNeighbors_nonempty d
  have hEsc := hasEscapePaths_posLatticeBox d L
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have hpc_bool : ∀ u : ↥Q_L → Bool,
      ∑ z ∈ Q_L, (boolToARWConfig Q_L u z).particleCount = wiredConfigCount u := fun u ↦ by
    rw [wiredConfigCount_def, Finset.card_filter, ← Finset.sum_attach Q_L]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [boolToARWConfig_apply, x.property, ↓reduceDIte]; cases u x <;> rfl
  rw [wiredUniformMatrix_apply_of_nonempty (posLatticeBox_nonempty d hL)]
  suffices ∀ v ∈ Q_L, wiredSingleSiteMatrix Q_L (latticeNeighbors d) lam v w w' = 0 by
    rw [Finset.sum_eq_zero this, mul_zero]
  intro v hv
  rw [wiredSingleSiteMatrix_apply, measureReal_def]
  suffices h0 : arwStackMeasure (latticeNeighbors d) lam
      {ω | terminalBoolConfig Q_L (wiredAddActive Q_L v w) ω = w'} = 0 by simp [h0]
  refine measure_mono_null (t := {ω | ¬ StabilizesOn Q_L ω (wiredAddActive Q_L v w)}) ?_
    (ae_iff.mp (ae_stabilizesOn_arwState hadj hEsc lam (wiredAddActive Q_L v w)))
  intro ω hω hstab
  rcases (stabilizesOn_iff _ _ _).mp hstab with ⟨β, hβ⟩
  have hpc_le := sum_particleCount_toppleOn_le hβ.1
  have hpc_w' : wiredConfigCount w' =
      ∑ z ∈ Q_L, (toppleOn Q_L ω (wiredAddActive Q_L v w) β z).particleCount := by
    rw [← hpc_bool w', ← hω, boolToARWConfig_terminalBoolConfig hstab,
      terminalStateConfig_eq_of_isStabilizingSeq hβ]
  have hpc_init : ∑ z ∈ Q_L, (wiredAddActive Q_L v w z).particleCount ≤ wiredConfigCount w + 1 := by
    rw [← hpc_bool w]
    have her : ∑ z ∈ Q_L.erase v, (wiredAddActive Q_L v w z).particleCount =
        ∑ z ∈ Q_L.erase v, (boolToARWConfig Q_L w z).particleCount :=
      Finset.sum_congr rfl fun z hz ↦ by
        simp [wiredAddActive_apply, Function.update_of_ne (Finset.mem_erase.mp hz).1]
    rw [← Finset.add_sum_erase Q_L (fun z ↦ (wiredAddActive Q_L v w z).particleCount) hv,
      ← Finset.add_sum_erase Q_L (fun z ↦ (boolToARWConfig Q_L w z).particleCount) hv,
      wiredAddActive_apply, Function.update_self, ARWState.particleCount_addActive, her]
    omega
  omega

/-- Upper `1`-Lipschitz step bound on `wiredExpectedSleepingCount`. -/
theorem wiredExpectedSleepingCount_add_le (d : ℕ) [NeZero d] (lam : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (k m : ℕ) :
    wiredExpectedSleepingCount d lam L (k + m) ≤
      wiredExpectedSleepingCount d lam L k + (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : wiredExpectedSleepingCount d lam L ((k + m) + 1) ≤
        wiredExpectedSleepingCount d lam L (k + m) + 1 := by
      let Q_L := posLatticeBox d L
      let P := wiredUniformMatrix Q_L (latticeNeighbors d) lam
      have hstoch := isStochasticMatrix_wiredUniformMatrix Q_L (latticeNeighbors_nonempty d) lam
      have hpd := isProbDist_wiredUniformChainVec d lam L (k + m)
      have hvec : ∀ w' : ↥Q_L → Bool, wiredUniformChainVec d lam L (k + m + 1) w' =
          ∑ w : ↥Q_L → Bool, wiredUniformChainVec d lam L (k + m) w * P w w' := fun w' ↦ by
        rw [wiredUniformChainVec_def, pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
        simp_rw [wiredUniformChainVec_def]; rfl
      rw [wiredExpectedSleepingCount_def]
      simp_rw [hvec, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ w : ↥Q_L → Bool, ∑ w' : ↥Q_L → Bool,
              wiredUniformChainVec d lam L (k + m) w * P w w' * (wiredConfigCount w' : ℝ)
          ≤ ∑ w : ↥Q_L → Bool, wiredUniformChainVec d lam L (k + m) w *
              ((wiredConfigCount w : ℝ) + 1) := Finset.sum_le_sum fun w _ ↦ by
            have hrow : ∑ w' : ↥Q_L → Bool, P w w' * (wiredConfigCount w' : ℝ) ≤
                (wiredConfigCount w : ℝ) + 1 := by
              calc ∑ w' : ↥Q_L → Bool, P w w' * (wiredConfigCount w' : ℝ)
                  ≤ ∑ w' : ↥Q_L → Bool, P w w' * ((wiredConfigCount w : ℝ) + 1) :=
                    Finset.sum_le_sum fun w' _ ↦ by
                      by_cases hgt : wiredConfigCount w + 1 < wiredConfigCount w'
                      · dsimp only [P]
                        rw [wiredUniformMatrix_eq_zero_of_count_gt hL lam hgt, zero_mul, zero_mul]
                      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast not_lt.mp hgt)
                          (hstoch.1 w w')
                _ = (∑ w' : ↥Q_L → Bool, P w w') * ((wiredConfigCount w : ℝ) + 1) :=
                    (Finset.sum_mul ..).symm
                _ = (wiredConfigCount w : ℝ) + 1 := by rw [hstoch.2 w, one_mul]
            calc ∑ w' : ↥Q_L → Bool,
                    wiredUniformChainVec d lam L (k + m) w * P w w' * (wiredConfigCount w' : ℝ)
                = wiredUniformChainVec d lam L (k + m) w *
                    ∑ w' : ↥Q_L → Bool, P w w' * (wiredConfigCount w' : ℝ) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ wiredUniformChainVec d lam L (k + m) w * ((wiredConfigCount w : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left hrow (hpd.nonneg w)
        _ = wiredExpectedSleepingCount d lam L (k + m) + 1 := by
            simp_rw [mul_add, mul_one]
            rw [Finset.sum_add_distrib, ← wiredExpectedSleepingCount_def, hpd.sum_eq_one]
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    linarith

private lemma toppleOn_and_isLegalSeq_shift_aux {d : ℕ} (h : Fin d → ℤ)
    (Λ : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → ARWState) (ω : ARWStack (Fin d → ℤ))
    (α : List (Fin d → ℤ)) :
    (∀ z, toppleOn Λ (arwLatticeShift h ω) (latticeShift h η) α z =
      toppleOn (Λ.image (· + h)) ω η (α.map (· + h)) (z + h)) ∧
    (IsLegalSeq Λ (arwLatticeShift h ω) (latticeShift h η) α ↔
      IsLegalSeq (Λ.image (· + h)) ω η (α.map (· + h))) := by
  have hmem (z : Fin d → ℤ) : z + h ∈ Λ.image (· + h) ↔ z ∈ Λ :=
    ⟨fun hz ↦ by rcases Finset.mem_image.mp hz with ⟨u, hu, e⟩; exact (add_right_cancel e) ▸ hu,
     fun hz ↦ Finset.mem_image_of_mem _ hz⟩
  have hwod : ∀ (β : List (Fin d → ℤ)) (x : Fin d → ℤ),
      wordOdom (β.map (· + h)) (x + h) = wordOdom β x := fun β x ↦ by
    induction β with
    | nil => simp [wordOdom_nil]
    | cons y γ ih =>
      simp only [List.map_cons, wordOdom_cons, ih]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, show y + h ≠ x + h from fun heq ↦ hyx (add_right_cancel heq)]
  induction α with
  | nil =>
    refine ⟨fun z ↦ ?_, by simp⟩
    simp only [List.map_nil, toppleOn_nil, restrictConfig_apply, latticeShift_apply]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left hz, ite_eq_left ((hmem z).mpr hz)]
    · rw [ite_eq_right hz, ite_eq_right (mt (hmem z).mp hz)]
  | cons x β ih =>
    rcases ih with ⟨htop, hleg⟩
    have hs : (arwLatticeShift h ω).sleep x = ω.sleep (x + h) := funext fun _ ↦ rfl
    refine ⟨fun z ↦ ?_, by simp only [List.map_cons, isLegalSeq_cons, hleg, hmem, htop x]⟩
    simp only [List.map_cons, toppleOn_cons, restrictConfig_apply, hwod]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left hz, ite_eq_left ((hmem z).mpr hz)]
      cases h0 : flatInstr (ω.move (x + h)) (ω.sleep (x + h)) (wordOdom β x) with
      | sleep =>
        have hfs : flatInstr ((arwLatticeShift h ω).move x) ((arwLatticeShift h ω).sleep x)
            (wordOdom β x) = .sleep := by
          rw [flatInstr_eq_sleep_iff, hs]; exact (flatInstr_eq_sleep_iff _ _ _).mp h0
        rw [hfs, applyInstr_sleep, applyInstr_sleep, sleepTrans_apply, sleepTrans_apply]
        by_cases hzx : z = x
        · subst hzx; simp [htop z]
        · simp [hzx, show z + h ≠ x + h from fun e ↦ hzx (add_right_cancel e), htop z]
      | move y =>
        have hfm : flatInstr ((arwLatticeShift h ω).move x) ((arwLatticeShift h ω).sleep x)
            (wordOdom β x) = .move (y - h) := by
          rcases (flatInstr_eq_move_iff _ _ _ _).mp h0 with ⟨hge, hy⟩
          rw [flatInstr_eq_move_iff, hs]; exact ⟨hge, by simp [arwLatticeShift_move, hy]⟩
        rw [hfm, applyInstr_move, applyInstr_move, moveTrans_apply, moveTrans_apply]
        have hzx_iff : z = x ↔ z + h = x + h := ⟨fun e ↦ e ▸ rfl, add_right_cancel⟩
        have hzy_iff : z = y - h ↔ z + h = y := ⟨fun e ↦ by simp [e], eq_sub_of_add_eq⟩
        have h1 : (if z = x then (toppleOn Λ (arwLatticeShift h ω) (latticeShift h η) β x).subActive
            else toppleOn Λ (arwLatticeShift h ω) (latticeShift h η) β z) =
            if z + h = x + h then
              (toppleOn (Λ.image (· + h)) ω η (β.map (· + h)) (x + h)).subActive
            else toppleOn (Λ.image (· + h)) ω η (β.map (· + h)) (z + h) := by
          by_cases e : z = x
          · rw [ite_eq_left e, ite_eq_left (hzx_iff.mp e), htop x]
          · rw [ite_eq_right e, ite_eq_right (mt hzx_iff.mpr e), htop z]
        by_cases e2 : z = y - h
        · rw [ite_eq_left e2, ite_eq_left (hzy_iff.mp e2)]; rw [e2, sub_add_cancel] at h1
          exact congrArg ARWState.addActive h1
        · rw [ite_eq_right e2, ite_eq_right (mt hzy_iff.mpr e2), h1]
    · rw [ite_eq_right hz, ite_eq_right (mt (hmem z).mp hz)]

private lemma totalSleepingCount_shift {d : ℕ} (h : Fin d → ℤ) (Λ : Finset (Fin d → ℤ))
    (η : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    totalSleepingCount Λ (latticeShift h η) (arwLatticeShift h ω) =
      totalSleepingCount (Λ.image (· + h)) η ω := by
  have hinit : initConfig (latticeShift h η) = latticeShift h (initConfig η) := rfl
  have hstab_iff : StabilizesOn Λ (arwLatticeShift h ω) (initConfig (latticeShift h η)) ↔
      StabilizesOn (Λ.image (· + h)) ω (initConfig η) := by
    rw [stabilizesOn_iff, stabilizesOn_iff, hinit]
    refine ⟨fun ⟨α, hleg, hst⟩ ↦ ⟨α.map (· + h),
      (toppleOn_and_isLegalSeq_shift_aux h Λ (initConfig η) ω α).2.mp hleg, fun z hz ↦ ?_⟩,
      fun ⟨β, hleg, hst⟩ ↦ ?_⟩
    · rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [← (toppleOn_and_isLegalSeq_shift_aux h Λ (initConfig η) ω α).1 x]
      exact hst x hx
    · let α := β.map (· - h)
      have hmap : α.map (· + h) = β := by simp [α, List.map_map, Function.comp_def]
      refine ⟨α, (toppleOn_and_isLegalSeq_shift_aux h Λ (initConfig η) ω α).2.mpr (hmap ▸ hleg),
        fun x hx ↦ ?_⟩
      rw [(toppleOn_and_isLegalSeq_shift_aux h Λ (initConfig η) ω α).1 x, hmap]
      exact hst (x + h) (Finset.mem_image_of_mem _ hx)
  rw [totalSleepingCount_def, totalSleepingCount_def,
    Finset.sum_image (fun _ _ _ _ heq ↦ add_right_cancel heq)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hs : StabilizesOn Λ (arwLatticeShift h ω) (initConfig (latticeShift h η))
  · rcases (stabilizesOn_iff _ _ _).mp hs with ⟨α, hα⟩
    have hα' : IsStabilizingSeq (Λ.image (· + h)) ω (initConfig η) (α.map (· + h)) := by
      refine ⟨(toppleOn_and_isLegalSeq_shift_aux h Λ (initConfig η) ω α).2.mp hα.1, fun z hz ↦ ?_⟩
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      rw [← (toppleOn_and_isLegalSeq_shift_aux h Λ (initConfig η) ω α).1 u]
      exact hα.2 u hu
    rw [sleepField_eq_of_isStabilizingSeq hα x, sleepField_eq_of_isStabilizingSeq hα' (x + h),
      hinit, (toppleOn_and_isLegalSeq_shift_aux h Λ (initConfig η) ω α).1 x]
  · rw [sleepField_of_not_stabilizesOn hs x,
      sleepField_of_not_stabilizesOn (mt hstab_iff.mpr hs) (x + h)]

private lemma image_posLatticeBox_eq_latticeBox (d N : ℕ) :
    (posLatticeBox d (2 * N + 1)).image (· + fun _ : Fin d ↦ -((N + 1 : ℕ) : ℤ)) =
      latticeBox d N := by
  ext z; simp only [Finset.mem_image, mem_posLatticeBox, mem_latticeBox_iff, siteInfNorm_le_iff]
  refine ⟨?_, fun hz ↦ ⟨z - fun _ ↦ -((N + 1 : ℕ) : ℤ), fun i ↦ ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ i
    have hxi := hx i
    dsimp only [Pi.add_apply]; omega
  · have hzi := hz i
    dsimp only [Pi.sub_apply]; omega
  · ext i; dsimp only [Pi.add_apply, Pi.sub_apply]; omega

private lemma tendsto_box_boundary_ratio_aux (d K : ℕ) :
    Tendsto (fun N : ℕ ↦ ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
      ((latticeBox d N).card : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((2 * (K + 1) : ℕ) : ℝ) / (2 * (N : ℝ) + 1))
      atTop (𝓝 1) := by
    have hden : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have hrat : Tendsto (fun N : ℕ ↦ (2 * ((N - K - 1 : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1))
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      ((eventually_ge_atTop (K + 1)).mono fun N hN ↦ by
        have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
        rw [one_sub_div hpos.ne', div_le_div_iff_of_pos_right hpos]
        have hsub : ((N - K - 1 : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) - 1 := by
          have : N - K - 1 + (K + 1) = N := by omega
          have hc := congrArg (Nat.cast (R := ℝ)) this; push_cast at hc; linarith
        rw [hsub]; push_cast; linarith)
      (Eventually.of_forall fun N ↦ (div_le_one (by positivity)).mpr <| by
        have : ((N - K - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        linarith)
  have hpow : Tendsto (fun N : ℕ ↦ ((2 * ((N - K - 1 : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ d)
      atTop (𝓝 1) := by simpa using hrat.pow d
  have h0 : Tendsto (fun N : ℕ ↦
      (1 : ℝ) - ((2 * ((N - K - 1 : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)) ^ d) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  refine h0.congr' ((eventually_ge_atTop (K + 1)).mono fun N hN ↦ ?_)
  dsimp only
  have hsub : latticeBox d (N - K - 1) ⊆ latticeBox d N := latticeBox_mono (by omega)
  have hcard_pos : (0 : ℝ) < ((latticeBox d N).card : ℝ) :=
    Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div,
    div_self hcard_pos.ne', card_latticeBox, card_latticeBox]
  push_cast; rw [div_pow]

private lemma integral_terminalSleepInd_le_of_eventually_totalSleepingCount {d : ℕ} [NeZero d]
    (lam : ℝ) {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2)
    {c : ℝ}
    (hexp : ∀ᶠ N : ℕ in atTop,
      ∫ q, (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ)
        ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) ≤ c * ((latticeBox d N).card : ℝ)) :
    ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ)
      ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) ≤ c := by
  have _ := hν.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  have hω_ae : ∀ᵐ q ∂P, ∀ z k, q.2.move z k ∈ latticeNeighbors d z :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
  have hts_int (x : Fin d → ℤ) : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (terminalSleepInd d q.1 q.2 x : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono'
      (Measurable.of_discrete.comp (measurable_terminalSleepInd x)).aestronglyMeasurable
      (by filter_upwards [hω_ae, hfix] with q hω hfq
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq x)
  have hts_eval (x : Fin d → ℤ) :
      ∫ q, (terminalSleepInd d q.1 q.2 x : ℝ) ∂P = ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P := by
    have hmp := measurePreserving_arwProdShift hν.1.isLatticeShiftInvariant lam x
    have h1 := integral_map_of_stronglyMeasurable (μ := P) hmp.measurable
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_terminalSleepInd 0)).stronglyMeasurable
    change ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P.map (arwProdShift x) =
      ∫ q, (terminalSleepInd d (arwProdShift x q).1 (arwProdShift x q).2 0 : ℝ) ∂P at h1
    rw [hmp.map_eq] at h1; rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun ⟨η, ω⟩ ↦ by
      dsimp only; rw [arwProdShift_apply, terminalSleepInd_shift, zero_add])
  have hts_le1 : ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤ 1 := by
    calc ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P
        ≤ ∫ _q, (1 : ℝ) ∂P := integral_mono_ae (hts_int 0) (integrable_const 1)
          (by filter_upwards [hω_ae, hfix] with q hω hfq
              exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq 0)
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  let Ebad (K : ℕ) : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
    {q | leastActionFlatOdometer (latticeBox d K) (initConfig q.1) q.2 0 ≠
      infiniteFlatOdometer d q.1 q.2 0}
  have hEbad_meas (K : ℕ) : MeasurableSet (Ebad K) := by
    change MeasurableSet ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      (leastActionFlatOdometer (latticeBox d K) (initConfig q.1) q.2 0,
        infiniteFlatOdometer d q.1 q.2 0)) ⁻¹' {p : ℕ∞ × ℕ∞ | p.1 ≠ p.2})
    exact ((measurable_leastActionFlatOdometer_prod (latticeBox d K) 0).prodMk
      (measurable_infiniteFlatOdometer 0)) MeasurableSet.of_discrete
  have hEbad_anti : Antitone Ebad := fun K₁ K₂ hK q hq hEq ↦ hq <| le_antisymm
    (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig q.1) q.2 0) K₂)
    (hEq ▸ leastActionFlatOdometer_mono (latticeBox_mono hK)
      (restrictConfig_mono (latticeBox_mono hK) le_rfl) q.2 0)
  have hEbad_inter : P (⋂ K, Ebad K) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hfix] with q hfq hmem
    rcases exists_leastActionFlatOdometer_eq_of_lt_top
      ((infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top q.1 q.2 0).mp (hfq 0))
      with ⟨K₀, hK₀⟩
    exact Set.mem_iInter.mp hmem K₀ (hK₀ K₀ le_rfl)
  have hEbad_lim : Tendsto (fun K : ℕ ↦ P.real (Ebad K)) atTop (𝓝 0) := by
    have ht_enn : Tendsto (fun K ↦ P (Ebad K)) atTop (𝓝 0) := by
      rw [← hEbad_inter]
      exact tendsto_measure_iInter_atTop (fun K ↦ (hEbad_meas K).nullMeasurableSet)
        hEbad_anti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← measureReal_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht_enn
  have hbound_K (K : ℕ) : ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
      c + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K) := by
    have hN_ev : ∀ᶠ N : ℕ in atTop, ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
        c + (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
          ((latticeBox d N).card : ℝ)) + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K) := by
      filter_upwards [hexp, eventually_ge_atTop (K + 1)] with N hexpN hNK
      have hcard_pos : (0 : ℝ) < ((latticeBox d N).card : ℝ) :=
        Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos
      let EbadAt (y : Fin d → ℤ) : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
        {q | leastActionFlatOdometer (latticeBox d N) (initConfig q.1) q.2 y ≠
          infiniteFlatOdometer d q.1 q.2 y}
      have hEbadAt_meas (y : Fin d → ℤ) : MeasurableSet (EbadAt y) := by
        change MeasurableSet ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
          (leastActionFlatOdometer (latticeBox d N) (initConfig q.1) q.2 y,
            infiniteFlatOdometer d q.1 q.2 y)) ⁻¹' {p : ℕ∞ × ℕ∞ | p.1 ≠ p.2})
        exact ((measurable_leastActionFlatOdometer_prod (latticeBox d N) y).prodMk
          (measurable_infiniteFlatOdometer y)) MeasurableSet.of_discrete
      have hstabN_ae : ∀ᵐ q ∂P, StabilizesOn (latticeBox d N) q.2 (initConfig q.1) := by
        filter_upwards [hω_ae, QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd
          (μ := ν)) (ae_forall_tendsto_stepCount_latticeNeighbors d lam)] with q hω htend
        exact stabilizesOn_of_tendsto_stepCount (hasEscapePaths_latticeBox d N) q.1
          (fun x _ k ↦ hω x k) (fun x _ y hy ↦ htend x y hy)
      have hinner_cmp : ∀ᵐ q ∂P,
          ∑ x ∈ latticeBox d (N - K - 1), (terminalSleepInd d q.1 q.2 x : ℝ) ≤
          (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ) +
          ∑ x ∈ latticeBox d (N - K - 1),
            ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q := by
        filter_upwards [hω_ae, hfix, hstabN_ae] with q hω hfq hst
        have hsubN : latticeBox d (N - K - 1) ⊆ latticeBox d N := latticeBox_mono (by omega)
        rw [totalSleepingCount_def, Nat.cast_sum]
        refine le_trans ?_ (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsubN
          fun _ _ _ ↦ Nat.cast_nonneg _) le_rfl)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        by_cases hgood : ∀ y ∈ insert x (latticeNeighbors d x), q ∉ EbadAt y
        · rw [terminalSleepInd_eq_sleepField_of_box_odometer_eq hω hfq hst (hsubN hx)
            (fun y hy ↦ by
              rw [mem_latticeBox_iff] at hx ⊢
              have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy; omega)
            (not_not.mp (hgood x (Finset.mem_insert_self _ _)))
            (fun y hy ↦ not_not.mp (hgood y (Finset.mem_insert_of_mem hy)))]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q)
        · push Not at hgood; rcases hgood with ⟨y₀, hy₀, hbad⟩
          have h1 : (1 : ℝ) ≤ ∑ y ∈ insert x (latticeNeighbors d x),
              (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q := by
            calc (1 : ℝ) = (EbadAt y₀).indicator (fun _ ↦ (1 : ℝ)) q := by
                  rw [Set.indicator_of_mem hbad]
              _ ≤ ∑ y ∈ insert x (latticeNeighbors d x),
                    (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q :=
                  Finset.single_le_sum (f := fun y ↦ (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q)
                    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) q) hy₀
          have hts1 : (terminalSleepInd d q.1 q.2 x : ℝ) ≤ 1 := by
            exact_mod_cast terminalSleepInd_le_one_of_fixatesLocally hω hfq x
          have hsf0 : (0 : ℝ) ≤ (sleepField (latticeBox d N) q.1 q.2 x : ℝ) := Nat.cast_nonneg _
          linarith
      have hS_int : Integrable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
          (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ)) P :=
        (integrable_const ((latticeBox d N).card : ℝ)).mono'
          (Measurable.of_discrete.comp (measurable_totalSleepingCount_prod _)).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast totalSleepingCount_le_card _ _ _)
      have hind_sum_int : Integrable (fun q ↦ ∑ x ∈ latticeBox d (N - K - 1),
          ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) P :=
        integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun y _ ↦
          (integrable_const (1 : ℝ)).indicator (hEbadAt_meas y)
      have hEbadAt_le (y : Fin d → ℤ) (hy : y ∈ latticeBox d (N - K)) :
          P.real (EbadAt y) ≤ P.real (Ebad K) := by
        have hsub : EbadAt y ⊆ arwProdShift y ⁻¹' Ebad K := fun ⟨η, ω⟩ hq hEq ↦ by
          apply hq
          have hEq' : leastActionFlatOdometer ((latticeBox d K).image (· + y)) (initConfig η) ω y =
              infiniteFlatOdometer d η ω y := by
            simpa only [Ebad, Set.mem_preimage, Set.mem_ofPred_eq, arwProdShift_apply,
              leastActionFlatOdometer_shift, infiniteFlatOdometer_shift, zero_add, not_not]
              using hEq
          have hbox_sub : (latticeBox d K).image (· + y) ⊆ latticeBox d N := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
            rw [mem_latticeBox_iff, siteInfNorm_le_iff] at hu hy ⊢; intro i
            have := hu i; have := hy i; have := Int.natAbs_add_le (u i) (y i)
            dsimp only [Pi.add_apply]; omega
          exact le_antisymm
            (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig η) ω y) N)
            (hEq' ▸ leastActionFlatOdometer_mono hbox_sub (restrictConfig_mono hbox_sub le_rfl) ω y)
        have hmp := measurePreserving_arwProdShift hν.1.isLatticeShiftInvariant lam y
        calc P.real (EbadAt y) ≤ P.real (arwProdShift y ⁻¹' Ebad K) := measureReal_mono hsub
          _ = P.real (Ebad K) := by
              rw [measureReal_def, hmp.measure_preimage (hEbad_meas K).nullMeasurableSet,
                measureReal_def]
      have hsum_bad : ∫ q, (∑ x ∈ latticeBox d (N - K - 1),
          ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) ∂P ≤
          ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)) := by
        rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun y _ ↦
          (integrable_const (1 : ℝ)).indicator (hEbadAt_meas y)]
        have hterm (x : Fin d → ℤ) (hx : x ∈ latticeBox d (N - K - 1)) :
            ∫ q, (∑ y ∈ insert x (latticeNeighbors d x),
                (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) ∂P ≤
              ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K) := by
          rw [integral_finsetSum _ fun y _ ↦ (integrable_const (1 : ℝ)).indicator (hEbadAt_meas y)]
          calc ∑ y ∈ insert x (latticeNeighbors d x),
                  ∫ q, (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q ∂P
              = ∑ y ∈ insert x (latticeNeighbors d x), P.real (EbadAt y) :=
                Finset.sum_congr rfl fun y _ ↦ integral_indicator_one (hEbadAt_meas y)
            _ ≤ ∑ _y ∈ insert x (latticeNeighbors d x), P.real (Ebad K) :=
                Finset.sum_le_sum fun y hy ↦ hEbadAt_le y (by
                  rcases Finset.mem_insert.mp hy with rfl | hnb
                  · exact latticeBox_mono (by omega) hx
                  · rw [mem_latticeBox_iff] at hx ⊢
                    have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hnb; omega)
            _ = ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K) := by
                rw [Finset.sum_const, nsmul_eq_mul,
                  Finset.card_insert_of_notMem (self_not_mem_latticeNeighbors x),
                  card_latticeNeighbors]
        calc ∑ x ∈ latticeBox d (N - K - 1),
                ∫ q, (∑ y ∈ insert x (latticeNeighbors d x),
                  (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) ∂P
            ≤ ((latticeBox d (N - K - 1)).card : ℝ) *
                (((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
          _ ≤ ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)) :=
              mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card (latticeBox_mono (by omega))))
                (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      have hmain : ((latticeBox d (N - K - 1)).card : ℝ) *
            ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
          (∫ q, (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ) ∂P) +
          ∫ q, (∑ x ∈ latticeBox d (N - K - 1),
            ∑ y ∈ insert x (latticeNeighbors d x), (EbadAt y).indicator (fun _ ↦ (1 : ℝ)) q) ∂P :=
        by
          have hLHS_eq :
              ∫ q, (∑ x ∈ latticeBox d (N - K - 1), (terminalSleepInd d q.1 q.2 x : ℝ)) ∂P =
              ((latticeBox d (N - K - 1)).card : ℝ) *
                ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P := by
            rw [integral_finsetSum _ fun x _ ↦ hts_int x]; simp [hts_eval]
          rw [← hLHS_eq, ← integral_add hS_int hind_sum_int]
          exact integral_mono_ae (integrable_finsetSum _ fun x _ ↦ hts_int x)
            (hS_int.add hind_sum_int) hinner_cmp
      have hcard_diff : ((latticeBox d N).card : ℝ) = ((latticeBox d (N - K - 1)).card : ℝ) +
          ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) := by
        have hsub : latticeBox d (N - K - 1) ⊆ latticeBox d N := latticeBox_mono (by omega)
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]; ring
      have hbd_out : ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) *
          ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
          ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hts_le1 (Nat.cast_nonneg _)
      have hmul : ((latticeBox d N).card : ℝ) * ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P ≤
          c * ((latticeBox d N).card : ℝ) +
          ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) +
          ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)) := by
        calc ((latticeBox d N).card : ℝ) * ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P
            = ((latticeBox d (N - K - 1)).card : ℝ) * ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P +
              ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) *
                ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P := by rw [hcard_diff, add_mul]
          _ ≤ c * ((latticeBox d N).card : ℝ) +
              ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) +
              ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)) := by
              linarith
      calc ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ) ∂P
          ≤ (c * ((latticeBox d N).card : ℝ) +
              ((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) +
              ((latticeBox d N).card : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K))) /
            ((latticeBox d N).card : ℝ) := (le_div_iff₀' hcard_pos).mpr hmul
        _ = c + (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
              ((latticeBox d N).card : ℝ)) + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K) := by
            field_simp [hcard_pos.ne']
    have hrhs_lim : Tendsto (fun N : ℕ ↦
        c + (((latticeBox d N \ latticeBox d (N - K - 1)).card : ℝ) /
          ((latticeBox d N).card : ℝ)) + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K))
        atTop (𝓝 (c + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K))) := by
      have h1 := (tendsto_const_nhds (x := c)).add (tendsto_box_boundary_ratio_aux d K)
      simpa [add_zero] using h1.add
        (tendsto_const_nhds (x := ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)))
    exact ge_of_tendsto hrhs_lim hN_ev
  have hlim_K : Tendsto (fun K : ℕ ↦ c + ((2 * d + 1 : ℕ) : ℝ) * P.real (Ebad K)) atTop (𝓝 c) := by
    simpa [mul_zero, add_zero] using
      (tendsto_const_nhds (x := c)).add (hEbad_lim.const_mul ((2 * d + 1 : ℕ) : ℝ))
  exact ge_of_tendsto hlim_K (Eventually.of_forall hbound_K)

/-- **Pointwise Rolla–Tournier critical-density bound in all dimensions (`d ≥ 1`)**: if `0 < t` and
`Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t`, then
`arwCriticalDensity d lam ≤ t`. -/
theorem arwCriticalDensity_le_of_limsup_wiredDensityRatio_lt_all_dim (d : ℕ) [NeZero d]
    (lam : ℝ) {t : ℝ} (ht0 : 0 < t)
    (hlt : Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t) :
    arwCriticalDensity d lam ≤ t := by
  have hls_nn : 0 ≤ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop :=
    Filter.le_limsup_of_frequently_le
      (Filter.Eventually.frequently (Filter.Eventually.of_forall
        fun L ↦ wiredDensityRatio_nonneg d lam t L))
      (isBoundedUnder_wiredDensityRatio d lam t)
  let δ : ℝ := (t - Filter.limsup (wiredDensityRatio d lam t) Filter.atTop) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hls_lt : Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t - 2 * δ := by
    dsimp only [δ]; linarith
  have hev_L : ∀ᶠ L : ℕ in atTop, wiredDensityRatio d lam t L < t - 2 * δ :=
    Filter.eventually_lt_of_limsup_lt hls_lt (isBoundedUnder_wiredDensityRatio d lam t)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev_L
  refine le_of_forall_pos_le_add fun η_eps hη_eps ↦ ?_
  let ε : ℝ := min η_eps (δ / 2)
  have hε_pos : 0 < ε := lt_min hη_eps (by linarith)
  have hε_le : ε ≤ δ / 2 := min_le_right _ _
  let r : ℝ≥0 := ⟨t + ε, by positivity⟩
  have hr_val : (r : ℝ) = t + ε := rfl
  have hcrit_le_r : arwCriticalDensity d lam ≤ (r : ℝ) := by
    refine arwCriticalDensity_le_of_forall_staysActive d lam r.val_nonneg fun ν ζ hν hζ ↦ ?_
    by_contra hnot_act
    have hfix_ν : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
        FixatesLocally d q.1 q.2 :=
      (staysActive_ae_or_fixatesLocally_ae hν.1 lam).resolve_left hnot_act
    have hfix_r : ∀ᵐ q ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam),
        FixatesLocally d q.1 q.2 :=
      fixatesLocally_poissonLatticeLaw_of_lt d lam hν hfix_ν hζ
    have hlower : (r : ℝ) ≤ ∫ q, (terminalSleepInd d q.1 q.2 0 : ℝ)
        ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam) :=
      integral_terminalSleepInd_ge_density_of_fixatesLocally_all_dim d lam
        (isErgodicInitialLawOfDensity_poissonLatticeLaw d r) hfix_r
    let C_err : ℝ := 1 + (t + 1) * (r : ℝ) / ε ^ 2
    have hC_pos : 0 < C_err := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_err / δ)
    have hexp_box : ∀ᶠ N : ℕ in atTop,
        ∫ q, (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ)
          ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam) ≤
        ((r : ℝ) - δ) * ((latticeBox d N).card : ℝ) := by
      filter_upwards [eventually_ge_atTop (max L₀ N₁)] with N hN
      let L : ℕ := 2 * N + 1
      have hL1 : 1 ≤ L := by omega
      have hLL₀ : L₀ ≤ L := le_trans (le_max_left L₀ N₁) (by omega)
      let V : ℝ := (L ^ d : ℝ)
      have hV_pos : 0 < V := by dsimp only [V]; positivity
      have hV_ge_L : (L : ℝ) ≤ V := by
        dsimp only [V]
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
        exact_mod_cast Nat.le_self_pow (NeZero.ne d) L
      have hV_ge : C_err / δ ≤ V := by
        have hN_gt : C_err / δ < (N : ℝ) := lt_of_lt_of_le hN₁
          (Nat.cast_le.mpr (le_trans (le_max_right L₀ N₁) hN))
        have hNL : (N : ℝ) ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
        linarith
      let h_N : Fin d → ℤ := fun _ ↦ -((N + 1 : ℕ) : ℤ)
      have hshift_box : ∫ q, (totalSleepingCount (latticeBox d N) q.1 q.2 : ℝ)
            ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam) =
          ∫ q, (totalSleepingCount (posLatticeBox d L) q.1 q.2 : ℝ)
            ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam) := by
        have hmp := measurePreserving_arwProdShift
          (isLatticeShiftInvariant_poissonLatticeLaw d r) lam h_N
        have h1 := integral_map_of_stronglyMeasurable
          (μ := (poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam))
          hmp.measurable
          ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
            (measurable_totalSleepingCount_prod (posLatticeBox d L))).stronglyMeasurable
        change ∫ q, (totalSleepingCount (posLatticeBox d L) q.1 q.2 : ℝ)
          ∂((poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam)).map
            (arwProdShift h_N) = _ at h1
        rw [hmp.map_eq] at h1; rw [h1]
        refine integral_congr_ae (Eventually.of_forall fun ⟨η, ω⟩ ↦ ?_)
        dsimp only [Function.comp_apply, arwProdShift_apply, L, h_N]
        rw [totalSleepingCount_shift, image_posLatticeBox_eq_latticeBox]
      have hcard_eq : ((latticeBox d N).card : ℝ) = V := by
        rw [card_latticeBox]; dsimp only [V, L]; push_cast; rfl
      rw [hshift_box, hcard_eq, integral_totalSleepingCount_poissonLatticeLaw d lam hL1 r]
      let R : ℝ≥0 := r * ((L ^ d : ℕ) : ℝ≥0)
      have hR_val : (R : ℝ) = (r : ℝ) * V := by
        dsimp only [R, V]; rw [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_pow]
      let k : ℕ := ⌊t * V⌋₊
      have hk_le : (k : ℝ) ≤ t * V := Nat.floor_le (by positivity)
      have hlt_k1 : t * V - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one (t * V); linarith
      have hEk_le : wiredExpectedSleepingCount d lam L k ≤ (t - 2 * δ) * V := by
        have hrat_lt := hL₀ L hLL₀
        rw [wiredDensityRatio_def, ite_eq_right (by omega : ¬ L = 0), div_lt_iff₀ hV_pos] at hrat_lt
        exact hrat_lt.le
      have hpt_n : ∀ n : ℕ, wiredExpectedSleepingCount d lam L n ≤
          wiredExpectedSleepingCount d lam L k + ((n : ℝ) - (k : ℝ)) +
          (((t + 1) * V) / ((ε * V) ^ 2)) * ((n : ℝ) - (R : ℝ)) ^ 2 := fun n ↦ by
        have hc_nn : 0 ≤ (((t + 1) * V) / ((ε * V) ^ 2)) * ((n : ℝ) - (R : ℝ)) ^ 2 :=
          by positivity
        rcases le_or_gt k n with hkn | hnk
        · have hadd := wiredExpectedSleepingCount_add_le d lam hL1 k (n - k)
          rw [Nat.add_sub_of_le hkn, Nat.cast_sub hkn] at hadd
          linarith
        · have hEn_le : wiredExpectedSleepingCount d lam L n ≤ V :=
            wiredExpectedSleepingCount_le_volume d lam L n
          have hEk_nn := wiredExpectedSleepingCount_nonneg d lam L k
          have hn_lt_tV : (n : ℝ) < t * V := lt_of_lt_of_le (Nat.cast_lt.mpr hnk) hk_le
          have hdiff_ge : ε * V ≤ (R : ℝ) - (n : ℝ) := by
            rw [hR_val, hr_val]; nlinarith
          have hsq_ge : (ε * V) ^ 2 ≤ ((n : ℝ) - (R : ℝ)) ^ 2 := by
            have hpos_eV : 0 < ε * V := by positivity
            nlinarith
          have h1_le : 1 ≤ ((n : ℝ) - (R : ℝ)) ^ 2 / ((ε * V) ^ 2) :=
            (one_le_div (by positivity)).mpr hsq_ge
          have hterm_ge : (t + 1) * V ≤
              (((t + 1) * V) / ((ε * V) ^ 2)) * ((n : ℝ) - (R : ℝ)) ^ 2 := by
            calc (t + 1) * V = ((t + 1) * V) * 1 := (mul_one _).symm
              _ ≤ ((t + 1) * V) * (((n : ℝ) - (R : ℝ)) ^ 2 / ((ε * V) ^ 2)) :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
              _ = (((t + 1) * V) / ((ε * V) ^ 2)) * ((n : ℝ) - (R : ℝ)) ^ 2 := by ring
          linarith
      have hw_int : Integrable (fun n : ℕ ↦ wiredExpectedSleepingCount d lam L n)
          (poissonMeasure R) :=
        Integrable.of_mem_Icc 0 V Measurable.of_discrete.aemeasurable
          (Eventually.of_forall fun n ↦ ⟨wiredExpectedSleepingCount_nonneg d lam L n,
            wiredExpectedSleepingCount_le_volume d lam L n⟩)
      have hn_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure R) := by
        simpa only [Real.rpow_one] using
          TauCeti.Probability.integrable_natCast_rpow_poissonMeasure R 1
      have hn2_int : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure R) := by
        simpa only [Real.rpow_two] using
          TauCeti.Probability.integrable_natCast_rpow_poissonMeasure R 2
      have hsq_int : Integrable (fun n : ℕ ↦ ((n : ℝ) - (R : ℝ)) ^ 2) (poissonMeasure R) := by
        have hexp_sq : (fun n : ℕ ↦ ((n : ℝ) - (R : ℝ)) ^ 2) =
            fun n : ℕ ↦ (n : ℝ) ^ 2 - 2 * (R : ℝ) * (n : ℝ) + (R : ℝ) ^ 2 := by
          ext n; ring
        rw [hexp_sq]
        exact ((hn2_int.sub (hn_int.const_mul _)).add (integrable_const _))
      have hint_sub_sq : ∫ n : ℕ, ((n : ℝ) - (R : ℝ)) ^ 2 ∂poissonMeasure R = (R : ℝ) := by
        have hlaw : HasLaw (fun n : ℕ ↦ (n : ℝ)) ((poissonMeasure R).map (Nat.cast : ℕ → ℝ))
            (poissonMeasure R) := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
        exact ProbabilityTheory.HasLaw.integral_sub_sq_map_cast_poissonMeasure hlaw
      have hrhs_int : Integrable (fun n : ℕ ↦
          wiredExpectedSleepingCount d lam L k + ((n : ℝ) - (k : ℝ)) +
          (((t + 1) * V) / ((ε * V) ^ 2)) * ((n : ℝ) - (R : ℝ)) ^ 2) (poissonMeasure R) :=
        ((integrable_const _).add (hn_int.sub (integrable_const _))).add (hsq_int.const_mul _)
      have hrhs_eval : ∫ n : ℕ, (wiredExpectedSleepingCount d lam L k + ((n : ℝ) - (k : ℝ)) +
          (((t + 1) * V) / ((ε * V) ^ 2)) * ((n : ℝ) - (R : ℝ)) ^ 2) ∂poissonMeasure R =
          wiredExpectedSleepingCount d lam L k + ((R : ℝ) - (k : ℝ)) +
          (((t + 1) * V) / ((ε * V) ^ 2)) * (R : ℝ) := by
        have ha1 := integral_add (μ := poissonMeasure R)
          (f := fun n : ℕ ↦ wiredExpectedSleepingCount d lam L k + ((n : ℝ) - (k : ℝ)))
          (g := fun n : ℕ ↦ (((t + 1) * V) / ((ε * V) ^ 2)) * ((n : ℝ) - (R : ℝ)) ^ 2)
          ((integrable_const _).add (hn_int.sub (integrable_const _))) (hsq_int.const_mul _)
        have ha2 := integral_add (μ := poissonMeasure R)
          (f := fun _ : ℕ ↦ wiredExpectedSleepingCount d lam L k)
          (g := fun n : ℕ ↦ (n : ℝ) - (k : ℝ))
          (integrable_const _) (hn_int.sub (integrable_const _))
        have ha3 := integral_sub (μ := poissonMeasure R)
          (f := fun n : ℕ ↦ (n : ℝ)) (g := fun _ : ℕ ↦ (k : ℝ))
          hn_int (integrable_const _)
        rw [ha1, ha2, ha3, integral_const_mul, hint_sub_sq,
          TauCeti.Probability.integral_natCast_poissonMeasure R]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hint_le : ∫ n : ℕ, wiredExpectedSleepingCount d lam L n ∂poissonMeasure R ≤
          wiredExpectedSleepingCount d lam L k + ((R : ℝ) - (k : ℝ)) +
          (((t + 1) * V) / ((ε * V) ^ 2)) * (R : ℝ) :=
        (integral_mono hw_int hrhs_int hpt_n).trans_eq hrhs_eval
      have halg : (((t + 1) * V) / ((ε * V) ^ 2)) * (R : ℝ) =
          (t + 1) * (r : ℝ) / ε ^ 2 := by
        rw [hR_val]
        field_simp [hV_pos.ne', hε_pos.ne']
      rw [halg, hR_val] at hint_le
      dsimp only [R] at hint_le
      have hC_le_δV : C_err ≤ δ * V := by
        have := (div_le_iff₀ hδ).mp hV_ge; linarith
      dsimp only [C_err] at hC_le_δV
      have hlin : (t - 2 * δ) * V + ((r : ℝ) * V - (t * V - 1)) +
          ((t + 1) * (r : ℝ) / ε ^ 2) + (δ * V - (1 + (t + 1) * (r : ℝ) / ε ^ 2)) =
          ((r : ℝ) - δ) * V := by
        rw [hr_val]; ring
      linarith
    have hupper := integral_terminalSleepInd_le_of_eventually_totalSleepingCount lam
      (isErgodicInitialLawOfDensity_poissonLatticeLaw d r) hfix_r hexp_box
    linarith
  have hε_η : ε ≤ η_eps := min_le_left _ _
  linarith

/-- **Rolla–Tournier wired non-fixation inequality across all dimensions `d ≥ 1`**: for every real
sleep parameter `lam : ℝ`, `arwCriticalDensity d lam ≤ wiredThresholdDensity d lam`. -/
theorem arwCriticalDensity_le_wiredThresholdDensity_all_dim (d : ℕ) [NeZero d] (lam : ℝ) :
    arwCriticalDensity d lam ≤ wiredThresholdDensity d lam := by
  rw [wiredThresholdDensity_def]
  have hne : ({t : ℝ | 0 < t ∧ Filter.limsup (wiredDensityRatio d lam t) Filter.atTop < t} :
      Set ℝ).Nonempty := by
    refine ⟨2, by norm_num, ?_⟩
    exact (Filter.limsup_le_of_le (isCoboundedUnder_wiredDensityRatio d lam 2)
      (Filter.Eventually.of_forall fun L ↦ wiredDensityRatio_le_one d lam 2 L)).trans_lt one_lt_two
  exact le_csInf hne fun t ⟨ht0, hlt⟩ ↦
    arwCriticalDensity_le_of_limsup_wiredDensityRatio_lt_all_dim d lam ht0 hlt

end WiredThresholdComparison

end PaperLib.ProbabilityTheory
