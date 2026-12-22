module

public import PaperLib.Algebra.ContinuedFractions.ConsecutiveProductUpper

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-!
# Sparse Cantor Subset and Frostman Measure for Consecutive Partial-Quotient Products

This module constructs sparse continued-fraction Cantor subsets and establishes Frostman
Hausdorff-dimension lower bounds for cofinal limsup sets of consecutive partial-quotient products.

Given `1 ≤ m`, `2 ≤ M`, `1 < B`, `s ∈ (1 / 2, 1)`, `ε ∈ (0, s)`, finite-alphabet level partition
sums `1 < hwxLevelSum m (Icc 1 M) B s N` for all sufficiently large `N` (or equivalently
`s < hwxCritDim m (Icc 1 M) B`), and a cofinal index set `S ⊆ ℕ`, we construct a rapidly growing
stage schedule `(n_k)` in `S` and an embedded compact Cantor subset `K ⊆ [0, 1)` supporting a
Frostman measure of exponent `s - ε`.

## Main declarations

- `PaperLib.GenContFract.exists_compact_cofinal_consecutiveProd_dimH_ge`: existence of a compact
  Cantor subset `K ⊆ [0, 1)` inside the cofinal exceedance set with
  `ENNReal.ofReal (s - ε) ≤ dimH K`.
- `PaperLib.GenContFract.le_dimH_cofinal_consecutiveProdSet_of_eventually_one_lt_hwxLevelSum`:
  cofinal Hausdorff-dimension lower bound from eventual `1 < hwxLevelSum m (Icc 1 M) B s N`.
- `PaperLib.GenContFract.le_dimH_cofinal_consecutiveProdSet_of_lt_hwxCritDim`: cofinal
  Hausdorff-dimension lower bound for `s < hwxCritDim m (Icc 1 M) B`.

## Axioms

All declarations rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *Metrical properties of the product of partial
  quotients with geometric mean in continued fractions*, arXiv:2309.00353 (2023) (source
  licensed under CC BY 4.0). -/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology
open GenContFract

namespace PaperLib.GenContFract

private def prodStageStart (m : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0 | k + 1 => n k + m
private structure ProdLowerCfg where
  (m : ℕ) (hm : 1 ≤ m) (M : ℕ) (hM : 2 ≤ M) (N : ℕ) (hN : 2 ≤ N) (B : ℝ) (hB : 1 < B)
  (s : ℝ) (hs_half : 1 / 2 < s) (hs1 : s < 1) (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < s)
  (hZ : 1 < hwxLevelSum m (Icc 1 M) B s N)
  (h4B : (4 : ℝ) ^ s ≤ B ^ ((hwxFactor m s - (2 * s - 1)) / 4 * (N : ℝ)))
  (h4two : (4 : ℝ) ^ s ≤ (2 : ℝ) ^ ((ε / 2) * (N : ℝ)))
  (n : ℕ → ℕ) (hn_ge : ∀ k, prodStageStart m n k + N ≤ n k)
  (hn_stage_B : ∀ k, (9 : ℝ) ^ N * (32 : ℝ) ^ m *
    B ^ (((prodStageStart m n k + N : ℕ) : ℝ) * hwxFactor m s) ≤
    B ^ ((hwxFactor m s - (2 * s - 1)) / 4 * (n k : ℝ)))
  (hn_stage_two : ∀ k, (9 : ℝ) ^ N * (32 : ℝ) ^ m * 2 *
    B ^ (((prodStageStart m n k + N : ℕ) : ℝ) * hwxFactor m s) ≤
    (2 : ℝ) ^ ((ε / 2) * (n k : ℝ)))
private abbrev st (cfg : ProdLowerCfg) (k : ℕ) : ℕ := prodStageStart cfg.m cfg.n k
private noncomputable abbrev cF (cfg : ProdLowerCfg) : ℝ := hwxFactor cfg.m cfg.s
private noncomputable abbrev cB (cfg : ProdLowerCfg) (j : ℕ) : ℝ := hwxBeta cfg.m cfg.s j
private noncomputable abbrev cD (cfg : ProdLowerCfg) (j : ℕ) : ℝ := hwxDelta cfg.m cfg.s j
private lemma ProdLowerCfg.hs0 (cfg : ProdLowerCfg) : 0 < cfg.s := by linarith [cfg.hs_half]
private lemma ProdLowerCfg.hB_pos (cfg : ProdLowerCfg) : 0 < cfg.B := zero_lt_one.trans cfg.hB
private lemma ProdLowerCfg.hgamma_pos (cfg : ProdLowerCfg) : 0 < cF cfg - (2 * cfg.s - 1) :=
  sub_pos.mpr (two_mul_sub_one_lt_hwxFactor cfg.hm cfg.hs_half cfg.hs1)
private lemma ProdLowerCfg.h4B_factor (cfg : ProdLowerCfg) :
    (4 : ℝ) ^ cfg.s * cfg.B ^ (-cF cfg * (cfg.N : ℝ)) ≤ 1 := by
  have hle : (cF cfg - (2 * cfg.s - 1)) / 4 * (cfg.N : ℝ) ≤ cF cfg * (cfg.N : ℝ) := by
    have : 0 < 2 * cfg.s - 1 := by linarith [cfg.hs_half]
    have : (0 : ℝ) ≤ cfg.N := Nat.cast_nonneg _
    nlinarith [hwxFactor_pos cfg.hm cfg.hs0]
  have h1 := cfg.h4B.trans (Real.rpow_le_rpow_of_exponent_le cfg.hB.le hle)
  exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg cfg.hB_pos.le _)).trans_eq
    (by rw [← Real.rpow_add cfg.hB_pos]; simp)

private def stageR (cfg : ProdLowerCfg) (k : ℕ) : ℕ := (cfg.n k - st cfg k) / cfg.N
private lemma one_le_stageR (cfg : ProdLowerCfg) (k : ℕ) : 1 ≤ stageR cfg k :=
  Nat.div_pos (by have := cfg.hn_ge k; dsimp only [st]; omega) (by have := cfg.hN; omega)
private lemma stageR_mul_le (cfg : ProdLowerCfg) (k : ℕ) :
    st cfg k + stageR cfg k * cfg.N ≤ cfg.n k := by
  have := cfg.hn_ge k; have := Nat.div_mul_le_self (cfg.n k - st cfg k) cfg.N
  dsimp only [stageR, st] at *; omega
private lemma stageR_mul_ge (cfg : ProdLowerCfg) (k : ℕ) :
    cfg.n k ≤ st cfg k + stageR cfg k * cfg.N + cfg.N := by
  have hdm := Nat.div_add_mod (cfg.n k - st cfg k) cfg.N
  have hml : (cfg.n k - st cfg k) % cfg.N < cfg.N := Nat.mod_lt _ (by have := cfg.hN; omega)
  have hn := cfg.hn_ge k; dsimp only [stageR, st] at *; rw [mul_comm] at hdm; omega
private lemma prodStageStart_strictMono (cfg : ProdLowerCfg) : StrictMono (st cfg) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    change st cfg k < cfg.n k + cfg.m
    have := cfg.hn_ge k; have := cfg.hN; have := cfg.hm; dsimp only [st] at *; omega
private lemma le_prodStageStart (cfg : ProdLowerCfg) (k : ℕ) : k ≤ st cfg k :=
  (prodStageStart_strictMono cfg).id_le k
private lemma n_strictMono (cfg : ProdLowerCfg) : StrictMono cfg.n :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := cfg.hn_ge (k + 1); change cfg.n k + cfg.m + cfg.N ≤ cfg.n (k + 1) at h1
    have := cfg.hm; have := cfg.hN; omega
private lemma two_le_n (cfg : ProdLowerCfg) (k : ℕ) : 2 ≤ cfg.n k := by
  have := cfg.hn_ge k; have := cfg.hN; omega
private def cumSteps (cfg : ProdLowerCfg) : ℕ → ℕ
  | 0 => 0 | k + 1 => cumSteps cfg k + (stageR cfg k + cfg.m)
private lemma cumSteps_strictMono (cfg : ProdLowerCfg) : StrictMono (cumSteps cfg) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have := one_le_stageR cfg k; have := cfg.hm; change cumSteps cfg k < cumSteps cfg k + _; omega
private lemma le_cumSteps (cfg : ProdLowerCfg) (k : ℕ) : k ≤ cumSteps cfg k :=
  (cumSteps_strictMono cfg).id_le k

private noncomputable def stepStage (cfg : ProdLowerCfg) (t : ℕ) : ℕ :=
  Nat.find (⟨t, lt_of_lt_of_le (by omega) (le_cumSteps cfg (t + 1))⟩ :
    ∃ k, t < cumSteps cfg (k + 1))
private lemma stepStage_spec (cfg : ProdLowerCfg) (t : ℕ) :
    cumSteps cfg (stepStage cfg t) ≤ t ∧ t < cumSteps cfg (stepStage cfg t + 1) := by
  have hex : ∃ k, t < cumSteps cfg (k + 1) :=
    ⟨t, lt_of_lt_of_le (by omega) (le_cumSteps cfg (t + 1))⟩
  refine ⟨?_, Nat.find_spec hex⟩
  cases hk : stepStage cfg t with
  | zero => simp [cumSteps]
  | succ k => have := Nat.find_min hex (by rw [hk]; omega : k < stepStage cfg t); omega
private lemma stepStage_eq_iff (cfg : ProdLowerCfg) {t k : ℕ} :
    stepStage cfg t = k ↔ cumSteps cfg k ≤ t ∧ t < cumSteps cfg (k + 1) := by
  refine ⟨fun h ↦ h ▸ stepStage_spec cfg t, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := stepStage_spec cfg t; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (cumSteps_strictMono cfg).monotone (by omega : stepStage cfg t + 1 ≤ k); omega
  · have := (cumSteps_strictMono cfg).monotone (by omega : k + 1 ≤ stepStage cfg t); omega
private lemma stepDecomp (cfg : ProdLowerCfg) (t : ℕ) :
    (∃ k u, u < stageR cfg k ∧ t = cumSteps cfg k + u) ∨
      (∃ k, ∃ j : Fin cfg.m, t = cumSteps cfg k + stageR cfg k + j.val) := by
  obtain ⟨hlo, hhi⟩ := stepStage_spec cfg t
  change t < cumSteps cfg (stepStage cfg t) + (stageR cfg (stepStage cfg t) + cfg.m) at hhi
  by_cases hu : t - cumSteps cfg (stepStage cfg t) < stageR cfg (stepStage cfg t)
  · exact Or.inl ⟨stepStage cfg t, t - cumSteps cfg (stepStage cfg t), hu, by omega⟩
  · exact Or.inr ⟨stepStage cfg t,
      ⟨t - cumSteps cfg (stepStage cfg t) - stageR cfg (stepStage cfg t), by omega⟩,
      by dsimp only; omega⟩

private inductive StepKind (m : ℕ) | block | large (k : ℕ) (j : Fin m)
private noncomputable def stepKind (cfg : ProdLowerCfg) (t : ℕ) : StepKind cfg.m :=
  if h : t - cumSteps cfg (stepStage cfg t) < stageR cfg (stepStage cfg t) then .block
  else .large (stepStage cfg t) ⟨t - cumSteps cfg (stepStage cfg t) - stageR cfg (stepStage cfg t),
    by have := stepStage_spec cfg t; change _ ∧ t < cumSteps cfg _ + (_ + cfg.m) at this; omega⟩
private noncomputable def stepIdx (cfg : ProdLowerCfg) (t : ℕ) : ℕ :=
  if t - cumSteps cfg (stepStage cfg t) < stageR cfg (stepStage cfg t) then
    st cfg (stepStage cfg t) + (t - cumSteps cfg (stepStage cfg t)) * cfg.N
  else cfg.n (stepStage cfg t) + (t - cumSteps cfg (stepStage cfg t) - stageR cfg (stepStage cfg t))
private lemma stepStage_block (cfg : ProdLowerCfg) {k u : ℕ} (hu : u < stageR cfg k) :
    stepStage cfg (cumSteps cfg k + u) = k :=
  (stepStage_eq_iff cfg).mpr ⟨Nat.le_add_right _ _, by simp only [cumSteps]; omega⟩
private lemma stepStage_large (cfg : ProdLowerCfg) (k : ℕ) (j : Fin cfg.m) :
    stepStage cfg (cumSteps cfg k + stageR cfg k + j.val) = k :=
  (stepStage_eq_iff cfg).mpr ⟨by omega, by simp only [cumSteps]; omega⟩
private lemma stepKind_block (cfg : ProdLowerCfg) {k u : ℕ} (hu : u < stageR cfg k) :
    stepKind cfg (cumSteps cfg k + u) = .block := by
  simp only [stepKind, stepStage_block cfg hu, Nat.add_sub_cancel_left, hu, ↓reduceDIte]
private lemma stepKind_large (cfg : ProdLowerCfg) (k : ℕ) (j : Fin cfg.m) :
    stepKind cfg (cumSteps cfg k + stageR cfg k + j.val) = .large k j := by
  have hnot : ¬ (cumSteps cfg k + stageR cfg k + j.val - cumSteps cfg k < stageR cfg k) := by omega
  simp only [stepKind, stepStage_large cfg k j, hnot, ↓reduceDIte]
  congr 1; exact Fin.ext (by dsimp only; omega)
private lemma stepIdx_block (cfg : ProdLowerCfg) {k u : ℕ} (hu : u < stageR cfg k) :
    stepIdx cfg (cumSteps cfg k + u) = st cfg k + u * cfg.N := by
  simp only [stepIdx, stepStage_block cfg hu, Nat.add_sub_cancel_left, hu, ↓reduceIte]
private lemma stepIdx_cumSteps (cfg : ProdLowerCfg) (k : ℕ) :
    stepIdx cfg (cumSteps cfg k) = st cfg k := by
  simpa using stepIdx_block cfg (u := 0) (one_le_stageR cfg k)
private lemma stepIdx_large (cfg : ProdLowerCfg) (k : ℕ) (j : Fin cfg.m) :
    stepIdx cfg (cumSteps cfg k + stageR cfg k + j.val) = cfg.n k + j.val := by
  have hnot : ¬ (cumSteps cfg k + stageR cfg k + j.val - cumSteps cfg k < stageR cfg k) := by omega
  simp only [stepIdx, stepStage_large cfg k j, hnot, ↓reduceIte]; omega
private lemma stepIdx_zero (cfg : ProdLowerCfg) : stepIdx cfg 0 = 0 := by
  simpa [cumSteps, st, prodStageStart] using stepIdx_cumSteps cfg 0
private lemma stepIdx_strictMono (cfg : ProdLowerCfg) : StrictMono (stepIdx cfg) :=
  strictMono_nat_of_lt_succ fun t ↦ by
    rcases stepDecomp cfg t with ⟨k, u, hu, rfl⟩ | ⟨k, j, rfl⟩
    · rw [stepIdx_block cfg hu]
      by_cases hu1 : u + 1 < stageR cfg k
      · rw [show cumSteps cfg k + u + 1 = cumSteps cfg k + (u + 1) by omega, stepIdx_block cfg hu1]
        have : (u + 1) * cfg.N = u * cfg.N + cfg.N := by ring
        have := cfg.hN; omega
      · rw [show cumSteps cfg k + u + 1 = cumSteps cfg k + stageR cfg k +
          (⟨0, cfg.hm⟩ : Fin cfg.m).val by dsimp only; omega, stepIdx_large cfg k ⟨0, cfg.hm⟩]
        have := stageR_mul_le cfg k; have := cfg.hN
        have : stageR cfg k * cfg.N = u * cfg.N + cfg.N := by
          rw [show stageR cfg k = u + 1 by omega]; ring
        dsimp only; omega
    · rw [stepIdx_large cfg k j]
      by_cases hj1 : j.val + 1 < cfg.m
      · rw [show cumSteps cfg k + stageR cfg k + j.val + 1 = cumSteps cfg k + stageR cfg k +
          (⟨j.val + 1, hj1⟩ : Fin cfg.m).val from rfl, stepIdx_large cfg k ⟨j.val + 1, hj1⟩]
        dsimp only; omega
      · rw [show cumSteps cfg k + stageR cfg k + j.val + 1 = cumSteps cfg (k + 1) by
          simp only [cumSteps]; omega, stepIdx_cumSteps]; simp only [st, prodStageStart]; omega
private lemma le_stepIdx (cfg : ProdLowerCfg) (t : ℕ) : t ≤ stepIdx cfg t :=
  (stepIdx_strictMono cfg).id_le t

/-! ### Large-Digit Scales, Step Outcomes, and Product Measure -/

private noncomputable def largeL (cfg : ProdLowerCfg) (k : ℕ) (j : Fin cfg.m) : ℕ :=
  Nat.ceil (cfg.B ^ ((cfg.n k : ℝ) * cD cfg (j.val + 1)))
private lemma two_le_largeL (cfg : ProdLowerCfg) (k : ℕ) (j : Fin cfg.m) : 2 ≤ largeL cfg k j := by
  have hδ : 0 < cD cfg (j.val + 1) := hwxDelta_pos cfg.hm cfg.hs0 cfg.hs1 (by omega)
  have hn : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_n cfg k))
  exact Nat.succ_le_of_lt (by
    exact_mod_cast (Real.one_lt_rpow cfg.hB (mul_pos hn hδ)).trans_le (Nat.le_ceil _))
private lemma pow_le_largeL (cfg : ProdLowerCfg) (k : ℕ) (j : Fin cfg.m) :
    cfg.B ^ ((cfg.n k : ℝ) * cD cfg (j.val + 1)) ≤ (largeL cfg k j : ℝ) := Nat.le_ceil _
private lemma largeL_le_two_mul_pow (cfg : ProdLowerCfg) (k : ℕ) (j : Fin cfg.m) :
    (largeL cfg k j : ℝ) ≤ 2 * cfg.B ^ ((cfg.n k : ℝ) * cD cfg (j.val + 1)) := by
  have hδ := hwxDelta_pos cfg.hm cfg.hs0 cfg.hs1 (k := j.val + 1) (by omega)
  have hge1 := Real.one_le_rpow cfg.hB.le (mul_nonneg (Nat.cast_nonneg (cfg.n k)) hδ.le)
  have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hge1); dsimp only [largeL]; linarith

private def StepOutcomeKind (cfg : ProdLowerCfg) : StepKind cfg.m → Type
  | .block => Fin cfg.N → Icc (1 : ℕ) cfg.M
  | .large k j => Fin (largeL cfg k j)
private abbrev StepOutcome (cfg : ProdLowerCfg) (t : ℕ) : Type :=
    StepOutcomeKind cfg (stepKind cfg t)
private noncomputable instance instFintypeStepOutcomeKind (cfg : ProdLowerCfg) :
    ∀ kind : StepKind cfg.m, Fintype (StepOutcomeKind cfg kind)
  | .block => inferInstanceAs (Fintype (Fin cfg.N → Icc (1 : ℕ) cfg.M))
  | .large k j => inferInstanceAs (Fintype (Fin (largeL cfg k j)))
private noncomputable instance instMeasStepOutcomeKind (cfg : ProdLowerCfg) (k : StepKind cfg.m) :
    MeasurableSpace (StepOutcomeKind cfg k) := ⊤
private noncomputable instance instDiscMeasStepOutcomeKind (cfg : ProdLowerCfg)
    (k : StepKind cfg.m) : DiscreteMeasurableSpace (StepOutcomeKind cfg k) := ⟨fun _ ↦ trivial⟩
private noncomputable instance instTopStepOutcomeKind (cfg : ProdLowerCfg) (k : StepKind cfg.m) :
    TopologicalSpace (StepOutcomeKind cfg k) := ⊥
private noncomputable instance instDiscTopStepOutcomeKind (cfg : ProdLowerCfg)
    (k : StepKind cfg.m) : DiscreteTopology (StepOutcomeKind cfg k) := ⟨rfl⟩

private def blockDen (cfg : ProdLowerCfg) (w : Fin cfg.N → Icc (1 : ℕ) cfg.M) : ℕ :=
  cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ cfg.N then (w ⟨j - 1, by omega⟩).val else 1) cfg.N
private lemma blockDen_pos (cfg : ProdLowerCfg) (w : Fin cfg.N → Icc (1 : ℕ) cfg.M) :
    0 < blockDen cfg w :=
  cfDenSeq_pos fun _ hj1 hjN ↦ by
    simp only [hj1, hjN, and_self, ↓reduceDIte]; exact (w _).property.1
private noncomputable def blockWeight (cfg : ProdLowerCfg)
    (w : Fin cfg.N → Icc (1 : ℕ) cfg.M) : ℝ :=
  (blockDen cfg w : ℝ) ^ (-2 * cfg.s) * cfg.B ^ (-hwxFactor cfg.m cfg.s * (cfg.N : ℝ))
private lemma blockWeight_pos (cfg : ProdLowerCfg) (w : Fin cfg.N → Icc (1 : ℕ) cfg.M) :
    0 < blockWeight cfg w := by
  have : (0 : ℝ) < blockDen cfg w := Nat.cast_pos.mpr (blockDen_pos cfg w)
  have := cfg.hB_pos; dsimp only [blockWeight]; positivity
private noncomputable def blockZ (cfg : ProdLowerCfg) : ℝ :=
  ∑ w : Fin cfg.N → Icc (1 : ℕ) cfg.M, blockWeight cfg w
private lemma one_lt_blockZ (cfg : ProdLowerCfg) : 1 < blockZ cfg := by
  have h := cfg.hZ; rw [hwxLevelSum_def, tsum_fintype, ← ENNReal.ofReal_one] at h
  change ENNReal.ofReal 1 < ∑ w : Fin cfg.N → Icc (1 : ℕ) cfg.M,
    ENNReal.ofReal (blockWeight cfg w) at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ (blockWeight_pos cfg w).le] at h
  exact (ENNReal.ofReal_lt_ofReal_iff (Finset.sum_pos (fun w _ ↦ blockWeight_pos cfg w)
    ⟨fun _ ↦ ⟨1, le_rfl, by have := cfg.hM; omega⟩, Finset.mem_univ _⟩)).mp h

private noncomputable def stepProbRealKind (cfg : ProdLowerCfg) :
    ∀ kind : StepKind cfg.m, StepOutcomeKind cfg kind → ℝ
  | .block, w => blockWeight cfg w / blockZ cfg
  | .large k j, _ => (largeL cfg k j : ℝ)⁻¹
private lemma stepProbRealKind_pos (cfg : ProdLowerCfg) (kind : StepKind cfg.m)
    (v : StepOutcomeKind cfg kind) : 0 < stepProbRealKind cfg kind v := by
  cases kind with
  | block => exact div_pos (blockWeight_pos cfg v) (zero_lt_one.trans (one_lt_blockZ cfg))
  | large k j =>
    exact inv_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_largeL cfg k j)))
private lemma sum_stepProbRealKind (cfg : ProdLowerCfg) (kind : StepKind cfg.m) :
    ∑ v : StepOutcomeKind cfg kind, stepProbRealKind cfg kind v = 1 := by
  cases kind with
  | block =>
    change ∑ w : Fin cfg.N → Icc (1 : ℕ) cfg.M, blockWeight cfg w / blockZ cfg = 1
    rw [← Finset.sum_div, ← blockZ, div_self (zero_lt_one.trans (one_lt_blockZ cfg)).ne']
  | large k j =>
    have hpos : (0 : ℝ) < largeL cfg k j :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_largeL cfg k j))
    change ∑ _ : Fin (largeL cfg k j), (largeL cfg k j : ℝ)⁻¹ = 1
    simpa using mul_inv_cancel₀ hpos.ne'
private noncomputable def stepPMFKind (cfg : ProdLowerCfg) (kind : StepKind cfg.m) :
    PMF (StepOutcomeKind cfg kind) :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (stepProbRealKind cfg kind v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ (stepProbRealKind_pos cfg kind v).le,
      sum_stepProbRealKind, ENNReal.ofReal_one])
private noncomputable def stepProbReal (cfg : ProdLowerCfg) (t : ℕ) (v : StepOutcome cfg t) : ℝ :=
  stepProbRealKind cfg (stepKind cfg t) v
private noncomputable def cantorProdMeas (cfg : ProdLowerCfg) :
    Measure (∀ t : ℕ, StepOutcome cfg t) :=
  Measure.infinitePi fun t : ℕ ↦ (stepPMFKind cfg (stepKind cfg t)).toMeasure
private noncomputable instance instIsProbCantorProdMeas (cfg : ProdLowerCfg) :
    IsProbabilityMeasure (cantorProdMeas cfg) := by dsimp only [cantorProdMeas]; infer_instance
private lemma cantorProdMeas_prefix (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ) :
    cantorProdMeas cfg {β | ∀ u < t, β u = α u} =
      ENNReal.ofReal (∏ u ∈ Finset.range t, stepProbReal cfg u (α u)) := by
  have heq : {β : ∀ u, StepOutcome cfg u | ∀ u < t, β u = α u} =
      Set.pi (Finset.range t) fun u ↦ ({α u} : Set (StepOutcome cfg u)) := by ext β; simp
  rw [heq, cantorProdMeas, Measure.infinitePi_pi _ fun u _ ↦ MeasurableSet.singleton _]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), stepPMFKind,
    PMF.ofFintype_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg fun u _ ↦ (stepProbRealKind_pos cfg _ _).le]; rfl
private lemma cantorProdMeas_prefix_succ (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ)
    (v : StepOutcome cfg t) : cantorProdMeas cfg {β | (∀ u < t, β u = α u) ∧ β t = v} =
      ENNReal.ofReal ((∏ u ∈ Finset.range t, stepProbReal cfg u (α u)) * stepProbReal cfg t v) := by
  let α' : ∀ u, StepOutcome cfg u := Function.update α t v
  have heq : {β : ∀ u, StepOutcome cfg u | (∀ u < t, β u = α u) ∧ β t = v} =
      {β | ∀ u < t + 1, β u = α' u} := by
    ext β; simp only [mem_ofPred_eq, α']
    refine ⟨fun ⟨hpre, hv⟩ u hu ↦ ?_, fun hall ↦ ⟨fun u hu ↦ ?_, by simpa using hall t (by omega)⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      exacts [by simpa [Function.update_of_ne hlt.ne] using hpre u hlt, by simpa using hv]
    · simpa [Function.update_of_ne hu.ne] using hall u (by omega)
  rw [heq, cantorProdMeas_prefix cfg α' (t + 1), Finset.prod_range_succ]
  congr 1; congr 1
  · exact Finset.prod_congr rfl fun u hu ↦ by
      simp only [α', Function.update_of_ne (Finset.mem_range.mp hu).ne]
  · simp only [α', Function.update_self]

/-! ### Decoding Digits, Embedding, and Separation -/

private noncomputable def digitStage (cfg : ProdLowerCfg) (j : ℕ) : ℕ :=
  Nat.find (⟨j, le_trans (by omega) (le_prodStageStart cfg (j + 1))⟩ : ∃ k, j ≤ st cfg (k + 1))
private lemma digitStage_spec (cfg : ProdLowerCfg) {j : ℕ} (hj : 1 ≤ j) :
    st cfg (digitStage cfg j) < j ∧ j ≤ st cfg (digitStage cfg j + 1) := by
  have hex : ∃ k, j ≤ st cfg (k + 1) := ⟨j, le_trans (by omega) (le_prodStageStart cfg (j + 1))⟩
  refine ⟨?_, by dsimp only [digitStage]; exact Nat.find_spec hex⟩
  cases hk : digitStage cfg j with
  | zero => simp only [st, prodStageStart]; omega
  | succ k => have hmin := Nat.find_min hex (by rw [hk]; omega : k < digitStage cfg j); omega
private lemma digitStage_eq_iff (cfg : ProdLowerCfg) {j k : ℕ} (hj : 1 ≤ j) :
    digitStage cfg j = k ↔ st cfg k < j ∧ j ≤ st cfg (k + 1) := by
  refine ⟨fun h ↦ h ▸ digitStage_spec cfg hj, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := digitStage_spec cfg hj; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (prodStageStart_strictMono cfg).monotone (by omega : digitStage cfg j + 1 ≤ k); omega
  · have := (prodStageStart_strictMono cfg).monotone (by omega : k + 1 ≤ digitStage cfg j); omega

private noncomputable def castOutcome {cfg : ProdLowerCfg} {t : ℕ} {kind : StepKind cfg.m}
    (hk : stepKind cfg t = kind) (v : StepOutcome cfg t) : StepOutcomeKind cfg kind :=
  cast (congrArg (StepOutcomeKind cfg) hk) v
private lemma castOutcome_injective {cfg : ProdLowerCfg} {t : ℕ} {kind : StepKind cfg.m}
    (hk : stepKind cfg t = kind) : Injective (castOutcome hk) := fun _ _ h ↦ by
  dsimp only [castOutcome] at h
  simpa using congrArg (cast (congrArg (StepOutcomeKind cfg) hk).symm) h
private lemma stepProbReal_eq_castOutcome {cfg : ProdLowerCfg} {t : ℕ} {kind : StepKind cfg.m}
    (hk : stepKind cfg t = kind) (v : StepOutcome cfg t) :
    stepProbReal cfg t v = stepProbRealKind cfg kind (castOutcome hk v) :=
  (fun (k : StepKind cfg.m) (hk' : k = kind) (w : StepOutcomeKind cfg k) ↦
    show stepProbRealKind cfg k w =
      stepProbRealKind cfg kind (cast (congrArg (StepOutcomeKind cfg) hk') w) by
    cases hk'; rfl) (stepKind cfg t) hk v
private noncomputable def readBlock (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    (k u : ℕ) (hu : u < stageR cfg k) : Fin cfg.N → Icc (1 : ℕ) cfg.M :=
  castOutcome (stepKind_block cfg hu) (α (cumSteps cfg k + u))
private noncomputable def readLarge (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    (k : ℕ) (j : Fin cfg.m) : Fin (largeL cfg k j) :=
  castOutcome (stepKind_large cfg k j) (α (cumSteps cfg k + stageR cfg k + j.val))

private noncomputable def cantorSeq (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (j : ℕ) : ℕ :=
  if hj : 1 ≤ j then
    if h1 : j ≤ st cfg (digitStage cfg j) + stageR cfg (digitStage cfg j) * cfg.N then
      have hu : (j - st cfg (digitStage cfg j) - 1) / cfg.N < stageR cfg (digitStage cfg j) :=
        Nat.div_lt_of_lt_mul (by have := (digitStage_spec cfg hj).1; rw [mul_comm]; omega)
      have hi : (j - st cfg (digitStage cfg j) - 1) % cfg.N < cfg.N :=
        Nat.mod_lt _ (by have := cfg.hN; omega)
      (readBlock cfg α (digitStage cfg j) ((j - st cfg (digitStage cfg j) - 1) / cfg.N) hu
        ⟨(j - st cfg (digitStage cfg j) - 1) % cfg.N, hi⟩).val
    else if h2 : j ≤ cfg.n (digitStage cfg j) then 2
    else
      have hjm : j - cfg.n (digitStage cfg j) - 1 < cfg.m := by
        have hhi : j ≤ cfg.n (digitStage cfg j) + cfg.m := (digitStage_spec cfg hj).2; omega
      2 * largeL cfg (digitStage cfg j) ⟨j - cfg.n (digitStage cfg j) - 1, hjm⟩ +
        2 * (readLarge cfg α (digitStage cfg j) ⟨j - cfg.n (digitStage cfg j) - 1, hjm⟩).val
  else 0
private lemma cantorSeq_block (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    {k u : ℕ} (hu : u < stageR cfg k) (i : Fin cfg.N) :
    cantorSeq cfg α (st cfg k + u * cfg.N + i.val + 1) = (readBlock cfg α k u hu i).val := by
  set j := st cfg k + u * cfg.N + i.val + 1; have hj1 : 1 ≤ j := by omega
  have hrm := stageR_mul_le cfg k
  have hmul : (u + 1) * cfg.N ≤ stageR cfg k * cfg.N := Nat.mul_le_mul_right cfg.N (by omega)
  have hring : (u + 1) * cfg.N = u * cfg.N + cfg.N := by ring
  have hle_blk : j ≤ st cfg k + stageR cfg k * cfg.N := by omega
  have hds : digitStage cfg j = k :=
    (digitStage_eq_iff cfg hj1).mpr ⟨by omega, by change j ≤ cfg.n k + cfg.m; omega⟩
  have hoff : j - st cfg k - 1 = i.val + cfg.N * u := by
    have : u * cfg.N = cfg.N * u := mul_comm _ _; omega
  have hdiv : (j - st cfg k - 1) / cfg.N = u := by
    rw [hoff, Nat.add_mul_div_left _ _ (by have := cfg.hN; omega), Nat.div_eq_of_lt i.isLt,
      zero_add]
  have hmod : (j - st cfg k - 1) % cfg.N = i.val := by
    rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hfn : ∀ (k' : ℕ) (_ : k' = k) (u' : ℕ) (hu' : u' < stageR cfg k') (_ : u' = u)
      (i' : Fin cfg.N) (_ : i' = i), (readBlock cfg α k' u' hu' i').val =
      (readBlock cfg α k u hu i).val := by rintro _ rfl _ _ rfl _ rfl; rfl
  simp only [cantorSeq, hj1, ↓reduceDIte]; split_ifs with h1 h2
  · exact hfn _ hds _ _ (by rw [hds, hdiv]) _ (Fin.ext (by dsimp only; rw [hds, hmod]))
  · exact absurd (hds ▸ hle_blk) h1
  · exact absurd (hds ▸ hle_blk) h1
private lemma cantorSeq_block_le (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    {k u j : ℕ} (hu : u < stageR cfg k)
    (hlo : st cfg k + u * cfg.N < j) (hhi : j ≤ st cfg k + u * cfg.N + cfg.N) :
    cantorSeq cfg α j ≤ cfg.M := by
  have hjeq : j = st cfg k + u * cfg.N +
      (⟨j - (st cfg k + u * cfg.N) - 1, by omega⟩ : Fin cfg.N).val + 1 := by dsimp only; omega
  rw [hjeq, cantorSeq_block cfg α hu]; exact (readBlock cfg α k u hu _).property.2
private lemma cantorSeq_pad (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) {k j : ℕ}
    (hlo : st cfg k + stageR cfg k * cfg.N < j) (hhi : j ≤ cfg.n k) :
    cantorSeq cfg α j = 2 := by
  have hj1 : 1 ≤ j := by omega
  have hds : digitStage cfg j = k :=
    (digitStage_eq_iff cfg hj1).mpr ⟨by omega, by change j ≤ cfg.n k + cfg.m; omega⟩
  have hnot : ¬ (j ≤ st cfg k + stageR cfg k * cfg.N) := by omega
  simp only [cantorSeq, hj1, hds, hnot, hhi, ↓reduceDIte]
private lemma cantorSeq_large (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    (k : ℕ) (i : Fin cfg.m) :
    cantorSeq cfg α (cfg.n k + i.val + 1) = 2 * largeL cfg k i + 2 * (readLarge cfg α k i).val := by
  set j := cfg.n k + i.val + 1; have hj1 : 1 ≤ j := by omega
  have hrm := stageR_mul_le cfg k
  have hds : digitStage cfg j = k :=
    (digitStage_eq_iff cfg hj1).mpr ⟨by omega, by change j ≤ cfg.n k + cfg.m; omega⟩
  have hnot1 : ¬ (j ≤ st cfg k + stageR cfg k * cfg.N) := by omega
  have hnot2 : ¬ (j ≤ cfg.n k) := by omega
  have hfn : ∀ (k' : ℕ) (_ : k' = k) (i' : Fin cfg.m) (_ : i' = i),
      2 * largeL cfg k' i' + 2 * (readLarge cfg α k' i').val =
        2 * largeL cfg k i + 2 * (readLarge cfg α k i).val := by rintro _ rfl _ rfl; rfl
  simp only [cantorSeq, hj1, ↓reduceDIte]; split_ifs with h1 h2
  · exact absurd (hds ▸ h1) hnot1
  · exact absurd (hds ▸ h2) hnot2
  · exact hfn _ hds _ (Fin.ext (by simp only [hds, j]; omega))
private lemma one_le_cantorSeq (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    {j : ℕ} (hj : 1 ≤ j) : 1 ≤ cantorSeq cfg α j := by
  simp only [cantorSeq, hj, ↓reduceDIte]; split_ifs with h1 h2
  · exact (readBlock cfg α _ _ _ _).property.1
  · norm_num
  · have := two_le_largeL cfg (digitStage cfg j) ⟨j - cfg.n (digitStage cfg j) - 1, by
      have hhi : j ≤ cfg.n (digitStage cfg j) + cfg.m := (digitStage_spec cfg hj).2; omega⟩; omega
private lemma cantorSeq_dichotomy (cfg : ProdLowerCfg) {j : ℕ} (hj : 1 ≤ j) :
    (∀ α, cantorSeq cfg α j ≤ cfg.M) ∨ (∀ α, 2 ≤ cantorSeq cfg α j) := by
  by_cases h1 : j ≤ st cfg (digitStage cfg j) + stageR cfg (digitStage cfg j) * cfg.N
  · left; intro α; simp only [cantorSeq, hj, h1, ↓reduceDIte]
    exact (readBlock cfg α _ _ _ _).property.2
  · by_cases h2 : j ≤ cfg.n (digitStage cfg j)
    · left; intro α; rw [cantorSeq_pad cfg α (by omega) h2]; exact cfg.hM
    · right; intro α
      have hhi : j ≤ cfg.n (digitStage cfg j) + cfg.m := (digitStage_spec cfg hj).2
      have hjm : j - cfg.n (digitStage cfg j) - 1 < cfg.m := by omega
      have hjeq : j = cfg.n (digitStage cfg j) +
          (⟨j - cfg.n (digitStage cfg j) - 1, hjm⟩ : Fin cfg.m).val + 1 := by dsimp only; omega
      rw [hjeq, cantorSeq_large cfg α (digitStage cfg j)]
      have := two_le_largeL cfg (digitStage cfg j) ⟨j - cfg.n (digitStage cfg j) - 1, hjm⟩; omega
private lemma cantorSeq_eq_of_prefix (cfg : ProdLowerCfg) {α β : ∀ t, StepOutcome cfg t}
    {t : ℕ} (hpre : ∀ u < t, α u = β u) {j : ℕ} (hj1 : 1 ≤ j) (hjle : j ≤ stepIdx cfg t) :
    cantorSeq cfg α j = cantorSeq cfg β j := by
  have hds := digitStage_spec cfg hj1; simp only [cantorSeq, hj1, ↓reduceDIte]; split_ifs with h1 h2
  · have hu : (j - st cfg (digitStage cfg j) - 1) / cfg.N < stageR cfg (digitStage cfg j) :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hmul : (j - st cfg (digitStage cfg j) - 1) / cfg.N * cfg.N ≤
        j - st cfg (digitStage cfg j) - 1 := Nat.div_mul_le_self _ _
    have hstep_lt : cumSteps cfg (digitStage cfg j) +
        (j - st cfg (digitStage cfg j) - 1) / cfg.N < t :=
      (stepIdx_strictMono cfg).lt_iff_lt.mp (by rw [stepIdx_block cfg hu]; omega)
    dsimp only [readBlock, castOutcome]; rw [hpre _ hstep_lt]
  · rfl
  · have hjm : j - cfg.n (digitStage cfg j) - 1 < cfg.m := by
      have hhi : j ≤ cfg.n (digitStage cfg j) + cfg.m := hds.2; omega
    have hstep_lt : cumSteps cfg (digitStage cfg j) + stageR cfg (digitStage cfg j) +
        (j - cfg.n (digitStage cfg j) - 1) < t := (stepIdx_strictMono cfg).lt_iff_lt.mp
      (by rw [stepIdx_large cfg (digitStage cfg j) ⟨_, hjm⟩]; dsimp only; omega)
    dsimp only [readLarge, castOutcome]; rw [hpre _ hstep_lt]

private noncomputable def cantorEmbed (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) : ℝ :=
  infEvalInt 0 (cantorSeq cfg α)
private lemma continuous_cantorEmbed (cfg : ProdLowerCfg) : Continuous (cantorEmbed cfg) := by
  rw [continuous_iff_continuousAt]; intro α; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨t, ht⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).eventually (gt_mem_nhds hε)).exists
  let t' := t + 2
  refine Filter.mem_of_superset (set_pi_mem_nhds (s := fun u ↦ ({α u} : Set (StepOutcome cfg u)))
    (Finset.finite_toSet (Finset.range t')) fun _ _ ↦ mem_nhds_discrete.mpr rfl)
    fun β hβ ↦ lt_of_le_of_lt ?_ ht
  have hdig : ∀ j, 1 ≤ j → j ≤ stepIdx cfg t' → cantorSeq cfg β j = cantorSeq cfg α j :=
    fun j hj1 hjle ↦ cantorSeq_eq_of_prefix cfg
      (fun u hu ↦ Set.mem_singleton_iff.mp (hβ u (Finset.mem_coe.mpr (Finset.mem_range.mpr hu))))
      hj1 hjle
  have hmemα := infEvalInt_zero_mem_closedCylinder (fun _ hi ↦ one_le_cantorSeq cfg α hi)
    (stepIdx cfg t')
  have hmemβ : cantorEmbed cfg β ∈ closedCylinder (cantorSeq cfg α) (stepIdx cfg t') := by
    rw [← closedCylinder_congr hdig]
    exact infEvalInt_zero_mem_closedCylinder (fun _ hi ↦ one_le_cantorSeq cfg β hi) _
  have hdiam := (Metric.dist_le_diam_of_mem
      (isCompact_closedCylinder (cantorSeq cfg α) _).isBounded hmemβ hmemα).trans
    (diam_closedCylinder_le_one_div_sq (a := cantorSeq cfg α) (n := stepIdx cfg t')
      fun _ hj _ ↦ one_le_cantorSeq cfg α hj)
  have hq : (2 : ℝ) ^ ((stepIdx cfg t' - 1) / 2) ≤
      (cfDenSeq (cantorSeq cfg α) (stepIdx cfg t') : ℝ) := by
    exact_mod_cast two_pow_div_two_le_cfDenSeq fun _ hj _ ↦ one_le_cantorSeq cfg α hj
  have hidx_ge : t + 2 ≤ stepIdx cfg t' := le_stepIdx cfg t'
  have hpow_ge : (2 : ℝ) ^ t ≤ (cfDenSeq (cantorSeq cfg α) (stepIdx cfg t') : ℝ) ^ 2 :=
    (pow_le_pow_right₀ (by norm_num) (by omega : t ≤ 2 * ((stepIdx cfg t' - 1) / 2))).trans
      (by rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hq 2)
  exact hdiam.trans ((one_div_le_one_div_of_le (by positivity) hpow_ge).trans_eq
    (one_div_pow (2 : ℝ) t).symm)
private lemma abs_sub_infEvalInt_ge {a b : ℕ → ℕ} {p : ℕ}
    (ha1 : ∀ i, 1 ≤ i → 1 ≤ a i) (hb1 : ∀ i, 1 ≤ i → 1 ≤ b i)
    (hpre : ∀ j, 1 ≤ j → j ≤ p → a j = b j) {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : δ ≤ infEvalInt 0 (fun i ↦ a (p + i)) - infEvalInt 0 (fun i ↦ b (p + i))) :
    δ / (4 * (cfDenSeq a p : ℝ) ^ 2) ≤ |infEvalInt 0 a - infEvalInt 0 b| := by
  let t₁ := infEvalInt 0 fun i ↦ a (p + i); let t₂ := infEvalInt 0 fun i ↦ b (p + i)
  have ht₁_pos : 0 < t₁ := infEvalInt_zero_pos fun _ hi ↦ ha1 _ (by omega)
  have ht₁_lt1 : t₁ < 1 := infEvalInt_zero_lt_one fun _ hi ↦ ha1 _ (by omega)
  have ht₂_pos : 0 < t₂ := infEvalInt_zero_pos fun _ hi ↦ hb1 _ (by omega)
  have ht₂_lt1 : t₂ < 1 := infEvalInt_zero_lt_one fun _ hi ↦ hb1 _ (by omega)
  have he1 : infEvalInt 0 a = cylinderParamEval a p t₁ := by
    rw [infEvalInt_zero_eq_foldr ha1 p,
      cylinderParamEval_eq_foldr (fun j hj _ ↦ ha1 j hj) ht₁_pos.le]
  have he2 : infEvalInt 0 b = cylinderParamEval a p t₂ := by
    rw [infEvalInt_zero_eq_foldr hb1 p,
      ← cylinderParamEval_eq_foldr (fun j hj _ ↦ hb1 j hj) ht₂_pos.le]
    exact (cylinderParamEval_congr hpre t₂).symm
  rw [he1, he2, cylinderParamEval_sub (fun j hj _ ↦ ha1 j hj) ht₂_pos.le ht₁_pos.le,
    abs_div, abs_mul, abs_neg_one_pow, one_mul]
  have hq_pos : (0 : ℝ) < cfDenSeq a p := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ ha1 j hj)
  have hqp_le : (cfDenPrev a p : ℝ) ≤ cfDenSeq a p := by
    exact_mod_cast cfDenPrev_le_cfDenSeq fun j hj _ ↦ ha1 j hj
  have hqp_nn : (0 : ℝ) ≤ cfDenPrev a p := Nat.cast_nonneg _
  set D := ((cfDenSeq a p : ℝ) + t₁ * (cfDenPrev a p : ℝ)) *
    ((cfDenSeq a p : ℝ) + t₂ * (cfDenPrev a p : ℝ))
  have hden_pos : 0 < D := by positivity
  have hden_le : |D| ≤ 4 * (cfDenSeq a p : ℝ) ^ 2 := by
    rw [abs_of_pos hden_pos]; nlinarith [mul_le_mul (by nlinarith : (cfDenSeq a p : ℝ) +
      t₁ * (cfDenPrev a p : ℝ) ≤ 2 * (cfDenSeq a p : ℝ)) (by nlinarith : (cfDenSeq a p : ℝ) +
      t₂ * (cfDenPrev a p : ℝ) ≤ 2 * (cfDenSeq a p : ℝ)) (by positivity) (by positivity)]
  exact (div_le_div_of_nonneg_left hδ (abs_pos.mpr hden_pos.ne') hden_le).trans
    (div_le_div_of_nonneg_right (ht.trans (le_abs_self _)) (by positivity))
private lemma cantorEmbed_sep_digit (cfg : ProdLowerCfg) {α β : ∀ t, StepOutcome cfg t} {p : ℕ}
    (hpre : ∀ j, 1 ≤ j → j ≤ p → cantorSeq cfg α j = cantorSeq cfg β j)
    (hlt : cantorSeq cfg α (p + 1) < cantorSeq cfg β (p + 1)) :
    (1 / ((cfg.M : ℝ) + 1) : ℝ) / (4 * ((cantorSeq cfg α (p + 1) : ℝ) + 1) *
        ((cantorSeq cfg β (p + 1) : ℝ) + 1) * (cfDenSeq (cantorSeq cfg α) p : ℝ) ^ 2) ≤
      |cantorEmbed cfg α - cantorEmbed cfg β| := by
  let a := cantorSeq cfg α; let b := cantorSeq cfg β
  have ha1 : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ hi ↦ one_le_cantorSeq cfg α hi
  have hb1 : ∀ i, 1 ≤ i → 1 ≤ b i := fun _ hi ↦ one_le_cantorSeq cfg β hi
  let u₁ := infEvalInt 0 fun i ↦ a (p + 1 + i); let u₂ := infEvalInt 0 fun i ↦ b (p + 1 + i)
  have hu₁_pos : 0 < u₁ := infEvalInt_zero_pos fun _ hi ↦ ha1 _ (by omega)
  have hu₁_lt1 : u₁ < 1 := infEvalInt_zero_lt_one fun _ hi ↦ ha1 _ (by omega)
  have hu₂_pos : 0 < u₂ := infEvalInt_zero_pos fun _ hi ↦ hb1 _ (by omega)
  have hu₂_lt1 : u₂ < 1 := infEvalInt_zero_lt_one fun _ hi ↦ hb1 _ (by omega)
  have ht_eq : ∀ (c : ℕ → ℕ), (∀ i, 1 ≤ i → 1 ≤ c i) → infEvalInt 0 (fun i ↦ c (p + i)) =
      ((c (p + 1) : ℝ) + infEvalInt 0 fun i ↦ c (p + 1 + i))⁻¹ := fun c hc ↦ by
    rw [infEvalInt_zero_eq_gaussBranch fun _ hi ↦ hc _ (by omega), gaussBranch_eq_inv,
      show (fun i ↦ c (p + (i + 1))) = (fun i ↦ c (p + 1 + i)) from
        funext fun i ↦ congrArg c (by omega)]
  have hgap_num : 1 / ((cfg.M : ℝ) + 1) ≤ ((b (p + 1) : ℝ) + u₂) - ((a (p + 1) : ℝ) + u₁) := by
    have hba : (a (p + 1) : ℝ) + 1 ≤ (b (p + 1) : ℝ) := by exact_mod_cast hlt
    rcases cantorSeq_dichotomy cfg (by omega : 1 ≤ p + 2) with hleM | hge2
    · have hb2_le : (b (p + 2) : ℝ) ≤ cfg.M := by exact_mod_cast hleM β
      have hu₂_lo := inv_add_one_lt_infEvalInt_zero (a := fun i ↦ b (p + 1 + i))
        fun _ hi ↦ hb1 _ (by omega)
      have : 1 / ((cfg.M : ℝ) + 1) ≤ ((b (p + 2) : ℝ) + 1)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
      linarith
    · have ha2_ge : (2 : ℝ) ≤ a (p + 2) := by exact_mod_cast hge2 α
      have hu₁_hi := infEvalInt_zero_lt_inv (a := fun i ↦ a (p + 1 + i)) fun _ hi ↦ ha1 _ (by omega)
      have : (a (p + 2) : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) ha2_ge
      have hM2 : (2 : ℝ) ≤ cfg.M := by exact_mod_cast cfg.hM
      have : 1 / ((cfg.M : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  have hd1_pos : 0 < (a (p + 1) : ℝ) + u₁ := by positivity
  have hd2_pos : 0 < (b (p + 1) : ℝ) + u₂ := by positivity
  have ht_diff : (1 / ((cfg.M : ℝ) + 1)) / (((a (p + 1) : ℝ) + 1) * ((b (p + 1) : ℝ) + 1)) ≤
      infEvalInt 0 (fun i ↦ a (p + i)) - infEvalInt 0 (fun i ↦ b (p + i)) := by
    rw [ht_eq a ha1, ht_eq b hb1, show ((a (p + 1) : ℝ) + u₁)⁻¹ - ((b (p + 1) : ℝ) + u₂)⁻¹ =
      (((b (p + 1) : ℝ) + u₂) - ((a (p + 1) : ℝ) + u₁)) /
        (((a (p + 1) : ℝ) + u₁) * ((b (p + 1) : ℝ) + u₂)) by field_simp [hd1_pos.ne', hd2_pos.ne']]
    exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hd1_pos hd2_pos)
      (mul_le_mul (by linarith) (by linarith) hd2_pos.le (by positivity))).trans
      (div_le_div_of_nonneg_right hgap_num (mul_pos hd1_pos hd2_pos).le)
  exact (le_of_eq (by rw [div_div, div_div, div_div]; congr 1; ring)).trans
    (abs_sub_infEvalInt_ge ha1 hb1 hpre (by positivity) ht_diff)

private lemma cantorEmbed_sep_large (cfg : ProdLowerCfg) {α β : ∀ t, StepOutcome cfg t}
    {k : ℕ} {j : Fin cfg.m} (hpre : ∀ u < cumSteps cfg k + stageR cfg k + j.val, α u = β u)
    (hlt : (readLarge cfg α k j).val < (readLarge cfg β k j).val) :
    (((readLarge cfg β k j).val : ℝ) - (readLarge cfg α k j).val) /
        (64 * (largeL cfg k j : ℝ) ^ 2 * (cfDenSeq (cantorSeq cfg α) (cfg.n k + j.val) : ℝ) ^ 2) ≤
      |cantorEmbed cfg α - cantorEmbed cfg β| := by
  let p := cfg.n k + j.val; let a := cantorSeq cfg α; let b := cantorSeq cfg β
  have ha1 : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ hi ↦ one_le_cantorSeq cfg α hi
  have hb1 : ∀ i, 1 ≤ i → 1 ≤ b i := fun _ hi ↦ one_le_cantorSeq cfg β hi
  have ha_eq : ∀ i, 1 ≤ i → i ≤ p → a i = b i := fun _ hi1 hip ↦
    cantorSeq_eq_of_prefix cfg hpre hi1 (by simpa [stepIdx_large cfg k j] using hip)
  have ht₁_lo := inv_add_one_lt_infEvalInt_zero (a := fun i ↦ a (p + i)) fun _ hi ↦ ha1 _ (by omega)
  have ht₂_hi := infEvalInt_zero_lt_inv (a := fun i ↦ b (p + i)) fun _ hi ↦ hb1 _ (by omega)
  have ha_val : a (p + 1) = 2 * largeL cfg k j + 2 * (readLarge cfg α k j).val := cantorSeq_large ..
  have hb_val : b (p + 1) = 2 * largeL cfg k j + 2 * (readLarge cfg β k j).val := cantorSeq_large ..
  have ha_bd : (a (p + 1) : ℝ) + 1 ≤ 4 * (largeL cfg k j : ℝ) := by
    have := (readLarge cfg α k j).isLt
    exact_mod_cast (by omega : a (p + 1) + 1 ≤ 4 * largeL cfg k j)
  have hb_bd : (b (p + 1) : ℝ) ≤ 4 * (largeL cfg k j : ℝ) := by
    have := (readLarge cfg β k j).isLt; exact_mod_cast (by omega : b (p + 1) ≤ 4 * largeL cfg k j)
  have hd_ge1 : (1 : ℝ) ≤ ((readLarge cfg β k j).val : ℝ) - (readLarge cfg α k j).val := by
    have : (1 : ℝ) ≤ (((readLarge cfg β k j).val - (readLarge cfg α k j).val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ _)
    rwa [Nat.cast_sub hlt.le] at this
  have hnum_ge : ((readLarge cfg β k j).val : ℝ) - (readLarge cfg α k j).val ≤
      (b (p + 1) : ℝ) - ((a (p + 1) : ℝ) + 1) := by
    have : (b (p + 1) : ℝ) - (a (p + 1) : ℝ) =
        2 * (((readLarge cfg β k j).val : ℝ) - (readLarge cfg α k j).val) := by
      rw [ha_val, hb_val]; push_cast; ring
    linarith
  have ha_p : (0 : ℝ) < (a (p + 1) : ℝ) + 1 := by positivity
  have hb_p : (0 : ℝ) < (b (p + 1) : ℝ) := Nat.cast_pos.mpr (hb1 _ (by omega))
  have ht_diff : (((readLarge cfg β k j).val : ℝ) - (readLarge cfg α k j).val) /
      (16 * (largeL cfg k j : ℝ) ^ 2) ≤
      infEvalInt 0 (fun i ↦ a (p + i)) - infEvalInt 0 (fun i ↦ b (p + i)) := by
    have h1 := (div_le_div_of_nonneg_left (by linarith) (mul_pos ha_p hb_p) (by nlinarith :
      ((a (p + 1) : ℝ) + 1) * (b (p + 1) : ℝ) ≤ 16 * (largeL cfg k j : ℝ) ^ 2)).trans
      (div_le_div_of_nonneg_right hnum_ge (by positivity))
    have h2 : ((b (p + 1) : ℝ) - ((a (p + 1) : ℝ) + 1)) /
        (((a (p + 1) : ℝ) + 1) * (b (p + 1) : ℝ)) = ((a (p + 1) : ℝ) + 1)⁻¹ - (b (p + 1) : ℝ)⁻¹ :=
      by field_simp [ha_p.ne', hb_p.ne']
    linarith
  exact (le_of_eq (by rw [div_div]; congr 1; ring)).trans
    (abs_sub_infEvalInt_ge ha1 hb1 ha_eq (by positivity) ht_diff)

/-! ### Denominator Growth, Step Gaps, and Potential Contraction -/

private lemma cfDenSeq_succ_le_mul (a : ℕ → ℕ) (p : ℕ) (ha : ∀ j, 1 ≤ j → j ≤ p → 1 ≤ a j) :
    cfDenSeq a (p + 1) ≤ (a (p + 1) + 1) * cfDenSeq a p := by
  rw [cfDenSeq_succ_eq_mul_add_prev]; have := cfDenPrev_le_cfDenSeq ha; nlinarith

private lemma cfDenSeq_add_le_pow (a : ℕ → ℕ) (p r D : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ p + r → 1 ≤ a j)
    (hbd : ∀ j, p + 1 ≤ j → j ≤ p + r → a j ≤ D) :
    cfDenSeq a (p + r) ≤ (D + 1) ^ r * cfDenSeq a p := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := cfDenSeq_succ_le_mul a (p + r) fun j hj1 hjp ↦ ha j hj1 (by omega)
    have h2 : a (p + r + 1) ≤ D := hbd (p + r + 1) (by omega) (by omega)
    have h3 := ih (fun j hj1 hjp ↦ ha j hj1 (by omega)) (fun j hj1 hjp ↦ hbd j hj1 (by omega))
    calc cfDenSeq a (p + (r + 1)) = cfDenSeq a (p + r + 1) := by ring_nf
      _ ≤ (D + 1) * ((D + 1) ^ r * cfDenSeq a p) := h1.trans (Nat.mul_le_mul (by omega) h3)
      _ = (D + 1) ^ (r + 1) * cfDenSeq a p := by rw [pow_succ']; ring

private noncomputable abbrev denR (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (p : ℕ) : ℝ :=
  (cfDenSeq (cantorSeq cfg α) p : ℝ)
private lemma denR_pos (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (p : ℕ) :
    0 < denR cfg α p := Nat.cast_pos.mpr (cfDenSeq_pos fun _ hj _ ↦ one_le_cantorSeq cfg α hj)

private noncomputable def stepGap (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ) : ℝ :=
  match stepKind cfg t with
  | .block => 1 / (4 * ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3) * denR cfg α (stepIdx cfg t) ^ 2)
  | .large k j => 1 / (64 * (largeL cfg k j : ℝ) ^ 2 * denR cfg α (stepIdx cfg t) ^ 2)

private lemma stepGap_pos (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ) :
    0 < stepGap cfg α t := by
  have hq := denR_pos cfg α (stepIdx cfg t); dsimp only [stepGap]
  cases stepKind cfg t with
  | block => positivity
  | large k j =>
    have : (0 : ℝ) < largeL cfg k j :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_largeL cfg k j)); positivity

private lemma stepGap_le_inv_sq (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ) :
    stepGap cfg α t ≤ 1 / denR cfg α (stepIdx cfg t) ^ 2 := by
  have hq := denR_pos cfg α (stepIdx cfg t); dsimp only [stepGap]
  cases stepKind cfg t with
  | block =>
    have : (1 : ℝ) ≤ ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3) := one_le_pow₀ (by linarith)
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [sq_nonneg (denR cfg α (stepIdx cfg t))])
  | large k j =>
    have : (1 : ℝ) ≤ (largeL cfg k j : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) (two_le_largeL cfg k j))
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [sq_nonneg (denR cfg α (stepIdx cfg t))])

private lemma stepGap_tendsto_zero (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) :
    Tendsto (stepGap cfg α) atTop (𝓝 0) := by
  have hle : ∀ t : ℕ, stepGap cfg α t ≤ (1 / 2 : ℝ) ^ (t - 1) * 2 := fun t ↦ by
    refine (stepGap_le_inv_sq cfg α t).trans ?_
    have hq : (2 : ℝ) ^ ((stepIdx cfg t - 1) / 2) ≤ denR cfg α (stepIdx cfg t) := by
      exact_mod_cast two_pow_div_two_le_cfDenSeq fun j hj _ ↦ one_le_cantorSeq cfg α hj
    have hidx := le_stepIdx cfg t; have hq_pos := denR_pos cfg α (stepIdx cfg t)
    have hsq : (2 : ℝ) ^ (2 * ((stepIdx cfg t - 1) / 2)) ≤ denR cfg α (stepIdx cfg t) ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hq 2
    have hpow_le : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ (2 * ((stepIdx cfg t - 1) / 2) + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ'] at hpow_le
    rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact squeeze_zero (fun t ↦ (stepGap_pos cfg α t).le) hle (by
    simpa [Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).comp (tendsto_sub_atTop_nat 1)).mul_const (2 : ℝ))

private lemma stepGap_sep_ne (cfg : ProdLowerCfg) {α β : ∀ t, StepOutcome cfg t} {t : ℕ}
    (hpre : ∀ u < t, α u = β u) (hne : α t ≠ β t) :
    stepGap cfg α t ≤ dist (cantorEmbed cfg α) (cantorEmbed cfg β) := by
  rcases stepDecomp cfg t with ⟨k, u, hu, rfl⟩ | ⟨k, j, rfl⟩
  · set t₁ := cumSteps cfg k + u
    have hex_i : ∃ i : ℕ, ∃ hi : i < cfg.N,
        (readBlock cfg α k u hu ⟨i, hi⟩).val ≠ (readBlock cfg β k u hu ⟨i, hi⟩).val := by
      by_contra hno; push Not at hno
      exact hne (castOutcome_injective (stepKind_block cfg hu)
        (funext fun i ↦ Subtype.ext (hno i.val i.isLt)))
    let i₀ : ℕ := Nat.find hex_i; have hi₀_lt : i₀ < cfg.N := (Nat.find_spec hex_i).1
    let p := st cfg k + u * cfg.N + i₀
    have hp_eq : ∀ j, 1 ≤ j → j ≤ p → cantorSeq cfg α j = cantorSeq cfg β j := fun j hj1 hjp ↦ by
      by_cases hjle : j ≤ stepIdx cfg t₁
      · exact cantorSeq_eq_of_prefix cfg hpre hj1 hjle
      · rw [stepIdx_block cfg hu] at hjle
        have hmin := Nat.find_min hex_i (by omega : j - (st cfg k + u * cfg.N) - 1 < i₀)
        push Not at hmin
        have hjeq : j = st cfg k + u * cfg.N +
            (⟨j - (st cfg k + u * cfg.N) - 1, by omega⟩ : Fin cfg.N).val + 1 := by dsimp only; omega
        rw [hjeq, cantorSeq_block cfg α hu, cantorSeq_block cfg β hu]; exact hmin (by omega)
    have hq_le : cfDenSeq (cantorSeq cfg α) p ≤
        (cfg.M + 1) ^ cfg.N * cfDenSeq (cantorSeq cfg α) (stepIdx cfg t₁) := by
      rw [stepIdx_block cfg hu]
      exact (cfDenSeq_add_le_pow (cantorSeq cfg α) (st cfg k + u * cfg.N) i₀ cfg.M
        (fun j hj1 _ ↦ one_le_cantorSeq cfg α hj1)
        fun _ hjlo hjhi ↦ cantorSeq_block_le cfg α hu (by omega) (by omega)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi₀_lt.le))
    have ha_r : (cantorSeq cfg α (p + 1) : ℝ) + 1 ≤ (cfg.M : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (cantorSeq_block_le cfg α hu (by omega) (by omega)) 1
    have hb_r : (cantorSeq cfg β (p + 1) : ℝ) + 1 ≤ (cfg.M : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (cantorSeq_block_le cfg β hu (by omega) (by omega)) 1
    have hsep_p : stepGap cfg α t₁ ≤ (1 / ((cfg.M : ℝ) + 1)) / (4 * ((cantorSeq cfg α (p + 1) : ℝ)
        + 1) * ((cantorSeq cfg β (p + 1) : ℝ) + 1) * denR cfg α p ^ 2) := by
      dsimp only [stepGap]; rw [stepKind_block cfg hu, div_div]
      refine one_div_le_one_div_of_le (by have := denR_pos cfg α p; positivity) ?_
      have hq_sq : denR cfg α p ^ 2 ≤
          ((cfg.M : ℝ) + 1) ^ (2 * cfg.N) * denR cfg α (stepIdx cfg t₁) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hq_le :
          denR cfg α p ≤ ((cfg.M : ℝ) + 1) ^ cfg.N * denR cfg α (stepIdx cfg t₁)) 2
        rwa [mul_pow, ← pow_mul, mul_comm cfg.N 2] at hsq
      calc ((cfg.M : ℝ) + 1) * (4 * ((cantorSeq cfg α (p + 1) : ℝ) + 1) *
            ((cantorSeq cfg β (p + 1) : ℝ) + 1) * denR cfg α p ^ 2)
          ≤ ((cfg.M : ℝ) + 1) * (4 * ((cfg.M : ℝ) + 1) * ((cfg.M : ℝ) + 1) *
            (((cfg.M : ℝ) + 1) ^ (2 * cfg.N) * denR cfg α (stepIdx cfg t₁) ^ 2)) := by gcongr
        _ = 4 * ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3) * denR cfg α (stepIdx cfg t₁) ^ 2 := by ring
    have hne_p : cantorSeq cfg α (p + 1) ≠ cantorSeq cfg β (p + 1) := by
      rw [show p + 1 = st cfg k + u * cfg.N + (⟨i₀, hi₀_lt⟩ : Fin cfg.N).val + 1 from rfl,
        cantorSeq_block cfg α hu, cantorSeq_block cfg β hu]; exact (Nat.find_spec hex_i).2
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hne_p with hlt | hgt
    · exact hsep_p.trans (cantorEmbed_sep_digit cfg hp_eq hlt)
    · have hsep_sym := cantorEmbed_sep_digit cfg (fun j hj1 hjp ↦ (hp_eq j hj1 hjp).symm) hgt
      rw [cfDenSeq_congr fun j hj1 hjp ↦ (hp_eq j hj1 hjp).symm] at hsep_sym
      rw [abs_sub_comm]; exact hsep_p.trans ((le_of_eq (by ring)).trans hsep_sym)
  · have hlg_ne : (readLarge cfg α k j).val ≠ (readLarge cfg β k j).val := fun h ↦
      hne (castOutcome_injective (stepKind_large cfg k j) (Fin.ext h))
    dsimp only [stepGap]; rw [stepKind_large cfg k j, stepIdx_large cfg k j, Real.dist_eq]
    have hq_eq : denR cfg β (cfg.n k + j.val) = denR cfg α (cfg.n k + j.val) := by
      exact_mod_cast cfDenSeq_congr fun i hi1 hip ↦
        (cantorSeq_eq_of_prefix cfg hpre hi1 (by simpa [stepIdx_large cfg k j] using hip)).symm
    wlog hlt : (readLarge cfg α k j).val < (readLarge cfg β k j).val generalizing α β
    · rw [abs_sub_comm, ← hq_eq]
      exact this (fun v hv ↦ (hpre v hv).symm) hne.symm hlg_ne.symm hq_eq.symm (by omega)
    have h1 : (1 : ℝ) ≤ ((readLarge cfg β k j).val : ℝ) - (readLarge cfg α k j).val := by
      have : (1 : ℝ) ≤ (((readLarge cfg β k j).val - (readLarge cfg α k j).val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ _)
      rwa [Nat.cast_sub hlt.le] at this
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (cantorEmbed_sep_large cfg hpre hlt)

private lemma stepGap_prev_le (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ) :
    stepGap cfg α t ≤ ((cfg.M : ℝ) + 1) ^ (4 * cfg.N) / denR cfg α (stepIdx cfg (t + 1)) ^ 2 := by
  have hq_pos := denR_pos cfg α (stepIdx cfg (t + 1))
  have hqt_pos := denR_pos cfg α (stepIdx cfg t)
  rcases stepDecomp cfg t with ⟨k, u, hu, rfl⟩ | ⟨k, j, rfl⟩
  · set t₁ := cumSteps cfg k + u; have hidx_t := stepIdx_block cfg hu
    have hidx_diff : stepIdx cfg (t₁ + 1) - stepIdx cfg t₁ ≤ 2 * cfg.N ∧
        ∀ j, stepIdx cfg t₁ + 1 ≤ j → j ≤ stepIdx cfg (t₁ + 1) → cantorSeq cfg α j ≤ cfg.M := by
      by_cases hu1 : u + 1 < stageR cfg k
      · have hidx_s : stepIdx cfg (t₁ + 1) = st cfg k + (u + 1) * cfg.N := by
          rw [show t₁ + 1 = cumSteps cfg k + (u + 1) by omega]; exact stepIdx_block cfg hu1
        have hring : (u + 1) * cfg.N = u * cfg.N + cfg.N := by ring
        refine ⟨by rw [hidx_t, hidx_s]; omega, fun j hj1 hj2 ↦ ?_⟩
        rw [hidx_t] at hj1; rw [hidx_s] at hj2
        exact cantorSeq_block_le cfg α hu (by omega) (by omega)
      · have hu_eq : u + 1 = stageR cfg k := by omega
        have hidx_s : stepIdx cfg (t₁ + 1) = cfg.n k := by
          rw [show t₁ + 1 = cumSteps cfg k + stageR cfg k + (⟨0, cfg.hm⟩ : Fin cfg.m).val by
            dsimp only; omega]; simpa using stepIdx_large cfg k ⟨0, cfg.hm⟩
        have hge := stageR_mul_ge cfg k
        have hring : stageR cfg k * cfg.N = u * cfg.N + cfg.N := by rw [← hu_eq]; ring
        refine ⟨by rw [hidx_t, hidx_s]; omega, fun j hj1 hj2 ↦ ?_⟩
        rw [hidx_t] at hj1; rw [hidx_s] at hj2
        by_cases hjb : j ≤ st cfg k + stageR cfg k * cfg.N
        · exact cantorSeq_block_le cfg α hu (by omega) (by omega)
        · rw [cantorSeq_pad cfg α (by omega) hj2]; exact cfg.hM
    have hadd := cfDenSeq_add_le_pow (cantorSeq cfg α) (stepIdx cfg t₁)
      (stepIdx cfg (t₁ + 1) - stepIdx cfg t₁) cfg.M (fun j hj1 _ ↦ one_le_cantorSeq cfg α hj1)
      fun j hj1 hj2 ↦ hidx_diff.2 j hj1 (by omega)
    rw [Nat.add_sub_cancel' (stepIdx_strictMono cfg (Nat.lt_succ_self t₁)).le] at hadd
    have hq_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast hadd.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hidx_diff.1)) :
      denR cfg α (stepIdx cfg (t₁ + 1)) ≤
        ((cfg.M : ℝ) + 1) ^ (2 * cfg.N) * denR cfg α (stepIdx cfg t₁)) 2
    rw [mul_pow, ← pow_mul, show 2 * cfg.N * 2 = 4 * cfg.N by ring] at hq_sq
    refine (stepGap_le_inv_sq cfg α t₁).trans ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos hqt_pos) (sq_pos_of_pos hq_pos), one_mul]; exact hq_sq
  · set t₁ := cumSteps cfg k + stageR cfg k + j.val
    have hidx_s : stepIdx cfg (t₁ + 1) = cfg.n k + j.val + 1 := by
      by_cases hj1 : j.val + 1 < cfg.m
      · rw [show t₁ + 1 = cumSteps cfg k + stageR cfg k +
            (⟨j.val + 1, hj1⟩ : Fin cfg.m).val from rfl,
          stepIdx_large cfg k ⟨j.val + 1, hj1⟩]; dsimp only; omega
      · rw [show t₁ + 1 = cumSteps cfg (k + 1) by simp only [t₁, cumSteps]; omega,
          stepIdx_cumSteps]; simp only [st, prodStageStart]; omega
    have hq_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      have ha : cantorSeq cfg α (cfg.n k + j.val + 1) + 1 ≤ 4 * largeL cfg k j := by
        rw [cantorSeq_large cfg α k j]; have := (readLarge cfg α k j).isLt; omega
      exact_mod_cast (by
        rw [hidx_s, stepIdx_large cfg k j]
        exact (cfDenSeq_succ_le_mul (cantorSeq cfg α) (cfg.n k + j.val)
          fun _ hi _ ↦ one_le_cantorSeq cfg α hi).trans (Nat.mul_le_mul_right _ ha) :
        cfDenSeq (cantorSeq cfg α) (stepIdx cfg (t₁ + 1)) ≤
          4 * largeL cfg k j * cfDenSeq (cantorSeq cfg α) (stepIdx cfg t₁)) :
      denR cfg α (stepIdx cfg (t₁ + 1)) ≤
        4 * (largeL cfg k j : ℝ) * denR cfg α (stepIdx cfg t₁)) 2
    dsimp only [stepGap]; rw [stepKind_large cfg k j]
    have hM1 : (1 : ℝ) ≤ ((cfg.M : ℝ) + 1) ^ (4 * cfg.N) := one_le_pow₀ (by linarith)
    have hL_pos : (0 : ℝ) < largeL cfg k j :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_largeL cfg k j))
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hq_pos), one_mul]
    have h64 : denR cfg α (stepIdx cfg (t₁ + 1)) ^ 2 ≤
        64 * (largeL cfg k j : ℝ) ^ 2 * denR cfg α (stepIdx cfg t₁) ^ 2 := by
      nlinarith [sq_nonneg (largeL cfg k j : ℝ), sq_nonneg (denR cfg α (stepIdx cfg t₁))]
    exact h64.trans (le_mul_of_one_le_left (by positivity) hM1)

/-! ### Stage-by-Stage Potential Bounds -/

private noncomputable def stagePhi (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ) : ℝ :=
  (∏ u ∈ Finset.range t, stepProbReal cfg u (α u)) * denR cfg α (stepIdx cfg t) ^ (2 * cfg.s)
private lemma stagePhi_nonneg (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (t : ℕ) :
    0 ≤ stagePhi cfg α t :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (stepProbRealKind_pos cfg _ _).le) (by positivity)

private lemma block_chain_bound (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (k : ℕ) :
    ∀ u ≤ stageR cfg k, (∏ v ∈ Finset.range u, stepProbReal cfg (cumSteps cfg k + v)
        (α (cumSteps cfg k + v))) * denR cfg α (st cfg k + u * cfg.N) ^ (2 * cfg.s) ≤
      ((4 : ℝ) ^ cfg.s * cfg.B ^ (-cF cfg * cfg.N)) ^ u * denR cfg α (st cfg k) ^ (2 * cfg.s) := by
  set F := (4 : ℝ) ^ cfg.s * cfg.B ^ (-cF cfg * cfg.N)
  have hB_nn := Real.rpow_nonneg cfg.hB_pos.le (-cF cfg * cfg.N)
  intro u; induction u with
  | zero => intro _; simp
  | succ u ih =>
    intro hu; have hu_lt : u < stageR cfg k := by omega
    have hih := ih hu_lt.le
    set P := ∏ v ∈ Finset.range u, stepProbReal cfg (cumSteps cfg k + v) (α (cumSteps cfg k + v))
    set q₀ := denR cfg α (st cfg k + u * cfg.N); set q₁ := denR cfg α (st cfg k + (u + 1) * cfg.N)
    set d := (blockDen cfg (readBlock cfg α k u hu_lt) : ℝ)
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ (stepProbRealKind_pos cfg _ _).le
    have hd_pos : 0 < d := Nat.cast_pos.mpr (blockDen_pos cfg _)
    have hq_rpow : q₁ ^ (2 * cfg.s) ≤ (4 : ℝ) ^ cfg.s * q₀ ^ (2 * cfg.s) * d ^ (2 * cfg.s) := by
      have hq_add : cfDenSeq (cantorSeq cfg α) (st cfg k + (u + 1) * cfg.N) ≤
          2 * (cfDenSeq (cantorSeq cfg α) (st cfg k + u * cfg.N) *
            blockDen cfg (readBlock cfg α k u hu_lt)) := by
        rw [show st cfg k + (u + 1) * cfg.N = (st cfg k + u * cfg.N) + cfg.N by ring]
        have h1 := cfDenSeq_add_le_two_mul (a := cantorSeq cfg α) (m := st cfg k + u * cfg.N)
          (n := cfg.N) fun _ hj1 _ ↦ one_le_cantorSeq cfg α hj1
        have hcongr : cfDenSeq (fun i ↦ cantorSeq cfg α (st cfg k + u * cfg.N + i)) cfg.N =
            blockDen cfg (readBlock cfg α k u hu_lt) := cfDenSeq_congr fun j hj1 hjN ↦ by
          simp only [hj1, hjN, and_self, ↓reduceDIte]
          rw [show st cfg k + u * cfg.N + j =
              st cfg k + u * cfg.N + (⟨j - 1, by omega⟩ : Fin cfg.N).val + 1 by dsimp only; omega,
            cantorSeq_block cfg α hu_lt]
        rwa [hcongr] at h1
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp only [q₁, q₀, d]; exact_mod_cast
        hq_add : q₁ ≤ 2 * (q₀ * d)) (by linarith [cfg.hs0] : 0 ≤ 2 * cfg.s)
      have h24 : (2 : ℝ) ^ (2 * cfg.s) = (4 : ℝ) ^ cfg.s := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; congr 1
      rwa [Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (Nat.cast_nonneg _) hd_pos.le, h24, ← mul_assoc] at h1
    have hprob : stepProbReal cfg (cumSteps cfg k + u) (α (cumSteps cfg k + u)) ≤
        d ^ (-2 * cfg.s) * cfg.B ^ (-cF cfg * cfg.N) := by
      rw [stepProbReal_eq_castOutcome (stepKind_block cfg hu_lt)]
      exact div_le_self (blockWeight_pos cfg _).le (one_lt_blockZ cfg).le
    have hcancel : d ^ (-2 * cfg.s) * d ^ (2 * cfg.s) = 1 := by rw [← Real.rpow_add hd_pos]; simp
    rw [Finset.prod_range_succ, pow_succ]
    change P * stepProbReal cfg (cumSteps cfg k + u) (α (cumSteps cfg k + u)) * q₁ ^ (2 * cfg.s) ≤ _
    calc P * stepProbReal cfg (cumSteps cfg k + u) (α (cumSteps cfg k + u)) * q₁ ^ (2 * cfg.s)
        ≤ P * (d ^ (-2 * cfg.s) * cfg.B ^ (-cF cfg * cfg.N)) *
            ((4 : ℝ) ^ cfg.s * q₀ ^ (2 * cfg.s) * d ^ (2 * cfg.s)) := by gcongr
      _ = F * (P * q₀ ^ (2 * cfg.s)) := by linear_combination F * (P * q₀ ^ (2 * cfg.s)) * hcancel
      _ ≤ F * (F ^ u * denR cfg α (st cfg k) ^ (2 * cfg.s)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = _ := by ring

private lemma large_chain_bound (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (k : ℕ) :
    ∀ j ≤ cfg.m, (∏ i ∈ Finset.range j, stepProbReal cfg (cumSteps cfg k + stageR cfg k + i)
        (α (cumSteps cfg k + stageR cfg k + i))) * denR cfg α (cfg.n k + j) ^ (2 * cfg.s) ≤
      (32 : ℝ) ^ j * cfg.B ^ ((2 * cfg.s - 1) * (cfg.n k : ℝ) * cB cfg j) *
        denR cfg α (cfg.n k) ^ (2 * cfg.s) := by
  set E := (2 * cfg.s - 1) * (cfg.n k : ℝ)
  intro j; induction j with
  | zero => intro _; simp [cB, hwxBeta_zero]
  | succ j ih =>
    intro hj; have hj_lt : j < cfg.m := by omega
    have hih := ih hj_lt.le; let jf : Fin cfg.m := ⟨j, hj_lt⟩
    set P := ∏ i ∈ Finset.range j,
      stepProbReal cfg (cumSteps cfg k + stageR cfg k + i) (α (cumSteps cfg k + stageR cfg k + i))
    set L := (largeL cfg k jf : ℝ)
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ (stepProbRealKind_pos cfg _ _).le
    have hL_pos : 0 < L := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_largeL cfg k jf))
    have hprob_eq : stepProbReal cfg (cumSteps cfg k + stageR cfg k + j)
        (α (cumSteps cfg k + stageR cfg k + j)) = L⁻¹ :=
      stepProbReal_eq_castOutcome (stepKind_large cfg k jf) _
    have hL_pow : L⁻¹ * (4 * L) ^ (2 * cfg.s) ≤ 32 * cfg.B ^ (E * cD cfg (j + 1)) := by
      have h4_le : (4 : ℝ) ^ (2 * cfg.s) ≤ 16 := (Real.rpow_le_rpow_of_exponent_le (x := (4 : ℝ))
        (z := (2 : ℝ)) (by norm_num) (by linarith [cfg.hs1])).trans_eq (by norm_num)
      rw [Real.mul_rpow (by norm_num) hL_pos.le, ← mul_assoc, mul_comm L⁻¹, mul_assoc,
        ← Real.rpow_neg_one L, ← Real.rpow_add hL_pos, show -1 + 2 * cfg.s = 2 * cfg.s - 1 by ring]
      have hL2 := Real.rpow_le_rpow hL_pos.le (largeL_le_two_mul_pow cfg k jf)
        (by linarith [cfg.hs_half] : 0 ≤ 2 * cfg.s - 1)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg cfg.hB_pos.le _),
        ← Real.rpow_mul cfg.hB_pos.le] at hL2
      have h2_le : (2 : ℝ) ^ (2 * cfg.s - 1) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ))
        (z := (1 : ℝ)) (by norm_num) (by linarith [cfg.hs1])).trans_eq (by norm_num)
      have hB_nn := Real.rpow_nonneg cfg.hB_pos.le
        ((cfg.n k : ℝ) * cD cfg (j + 1) * (2 * cfg.s - 1))
      calc (4 : ℝ) ^ (2 * cfg.s) * L ^ (2 * cfg.s - 1)
          ≤ 16 * (2 * cfg.B ^ ((cfg.n k : ℝ) * cD cfg (j + 1) * (2 * cfg.s - 1))) :=
            mul_le_mul h4_le (hL2.trans (by gcongr)) (by positivity) (by norm_num)
        _ = 32 * cfg.B ^ (E * cD cfg (j + 1)) := by rw [← mul_assoc]; norm_num; congr 1; ring
    have hq_rpow : denR cfg α (cfg.n k + (j + 1)) ^ (2 * cfg.s) ≤
        (4 * L) ^ (2 * cfg.s) * denR cfg α (cfg.n k + j) ^ (2 * cfg.s) := by
      have ha : cantorSeq cfg α (cfg.n k + j + 1) + 1 ≤ 4 * largeL cfg k jf := by
        rw [cantorSeq_large cfg α k jf]; have := (readLarge cfg α k jf).isLt; omega
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (by
        dsimp only [L]; rw [show cfg.n k + (j + 1) = cfg.n k + j + 1 by omega]
        exact_mod_cast (cfDenSeq_succ_le_mul (cantorSeq cfg α) (cfg.n k + j)
          fun _ hi _ ↦ one_le_cantorSeq cfg α hi).trans (Nat.mul_le_mul_right _ ha) :
        denR cfg α (cfg.n k + (j + 1)) ≤ 4 * L * denR cfg α (cfg.n k + j))
        (by linarith [cfg.hs0] : 0 ≤ 2 * cfg.s)
      rwa [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at h1
    have hβ_add : cB cfg j + cD cfg (j + 1) = cB cfg (j + 1) := by
      dsimp only [cB, cD]; rw [hwxDelta_def, Nat.add_sub_cancel]; ring
    have hB_nn2 := Real.rpow_nonneg cfg.hB_pos.le (E * cD cfg (j + 1))
    rw [Finset.prod_range_succ, hprob_eq, pow_succ]
    change P * L⁻¹ * denR cfg α (cfg.n k + (j + 1)) ^ (2 * cfg.s) ≤ _
    calc P * L⁻¹ * denR cfg α (cfg.n k + (j + 1)) ^ (2 * cfg.s)
        ≤ (L⁻¹ * (4 * L) ^ (2 * cfg.s)) * (P * denR cfg α (cfg.n k + j) ^ (2 * cfg.s)) := by
          rw [show (L⁻¹ * (4 * L) ^ (2 * cfg.s)) * (P * denR cfg α (cfg.n k + j) ^ (2 * cfg.s)) =
            P * L⁻¹ * ((4 * L) ^ (2 * cfg.s) * denR cfg α (cfg.n k + j) ^ (2 * cfg.s)) by ring]
          gcongr
      _ ≤ (32 * cfg.B ^ (E * cD cfg (j + 1))) *
            ((32 : ℝ) ^ j * cfg.B ^ (E * cB cfg j) * denR cfg α (cfg.n k) ^ (2 * cfg.s)) :=
          mul_le_mul hL_pow hih (by positivity) (by positivity)
      _ = _ := by
          rw [show (32 * cfg.B ^ (E * cD cfg (j + 1))) * ((32 : ℝ) ^ j * cfg.B ^ (E * cB cfg j) *
              denR cfg α (cfg.n k) ^ (2 * cfg.s)) = (32 : ℝ) ^ j * 32 * (cfg.B ^ (E * cB cfg j) *
              cfg.B ^ (E * cD cfg (j + 1))) * denR cfg α (cfg.n k) ^ (2 * cfg.s) by ring,
            ← Real.rpow_add cfg.hB_pos,
            show E * cB cfg j + E * cD cfg (j + 1) = E * cB cfg (j + 1) by rw [← hβ_add]; ring]

private lemma pad_den_bound (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (k : ℕ) :
    denR cfg α (cfg.n k) ^ (2 * cfg.s) ≤
      (9 : ℝ) ^ cfg.N * denR cfg α (st cfg k + stageR cfg k * cfg.N) ^ (2 * cfg.s) := by
  have hrm := stageR_mul_le cfg k; have hge := stageR_mul_ge cfg k
  have hnat := cfDenSeq_add_le_pow (cantorSeq cfg α) (st cfg k + stageR cfg k * cfg.N)
    (cfg.n k - (st cfg k + stageR cfg k * cfg.N)) 2 (fun _ hj1 _ ↦ one_le_cantorSeq cfg α hj1)
    fun _ hj1 hj2 ↦ (cantorSeq_pad cfg α (k := k) (by omega) (by omega)).le
  rw [Nat.add_sub_cancel' hrm] at hnat
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (by
    exact_mod_cast hnat.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
      (by omega))) : denR cfg α (cfg.n k) ≤ (3 : ℝ) ^ cfg.N *
        denR cfg α (st cfg k + stageR cfg k * cfg.N)) (by linarith [cfg.hs0] : 0 ≤ 2 * cfg.s)
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at h1
  have h3 : ((3 : ℝ) ^ cfg.N) ^ (2 * cfg.s) ≤ (9 : ℝ) ^ cfg.N := by
    rw [← Real.rpow_natCast (3 : ℝ) cfg.N, ← Real.rpow_mul (by norm_num)]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
      (by linarith [cfg.hs1] : 2 * cfg.s ≤ 2) (Nat.cast_nonneg _))).trans_eq ?_
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))

private lemma stagePhi_large_rel (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    (k j : ℕ) (hj : j ≤ cfg.m) :
    (∏ u ∈ Finset.range (cumSteps cfg k + stageR cfg k + j), stepProbReal cfg u (α u)) *
        denR cfg α (cfg.n k + j) ^ (2 * cfg.s) ≤
      stagePhi cfg α (cumSteps cfg k) * (((4 : ℝ) ^ cfg.s) ^ stageR cfg k * (9 : ℝ) ^ cfg.N *
        (32 : ℝ) ^ cfg.m * cfg.B ^ (((st cfg k + cfg.N : ℕ) : ℝ) * cF cfg) *
        cfg.B ^ (((2 * cfg.s - 1) * cB cfg j - cF cfg) * (cfg.n k : ℝ))) := by
  set P₀ := ∏ u ∈ Finset.range (cumSteps cfg k), stepProbReal cfg u (α u)
  set P₁ := ∏ v ∈ Finset.range (stageR cfg k),
    stepProbReal cfg (cumSteps cfg k + v) (α (cumSteps cfg k + v))
  set P₂ := ∏ i ∈ Finset.range j,
    stepProbReal cfg (cumSteps cfg k + stageR cfg k + i) (α (cumSteps cfg k + stageR cfg k + i))
  set Bj := cfg.B ^ ((2 * cfg.s - 1) * (cfg.n k : ℝ) * cB cfg j)
  have hP₀_nn : 0 ≤ P₀ := Finset.prod_nonneg fun _ _ ↦ (stepProbRealKind_pos cfg _ _).le
  have hP₁_nn : 0 ≤ P₁ := Finset.prod_nonneg fun _ _ ↦ (stepProbRealKind_pos cfg _ _).le
  have hlg := large_chain_bound cfg α k j hj; have hpad := pad_den_bound cfg α k
  have hblk := block_chain_bound cfg α k (stageR cfg k) le_rfl
  have h32 : (32 : ℝ) ^ j ≤ (32 : ℝ) ^ cfg.m := pow_le_pow_right₀ (by norm_num) hj
  have hB_exp : (cfg.B ^ (-cF cfg * cfg.N)) ^ stageR cfg k * Bj ≤
      cfg.B ^ (((st cfg k + cfg.N : ℕ) : ℝ) * cF cfg) *
        cfg.B ^ (((2 * cfg.s - 1) * cB cfg j - cF cfg) * (cfg.n k : ℝ)) := by
    rw [← Real.rpow_natCast (cfg.B ^ _), ← Real.rpow_mul cfg.hB_pos.le,
      ← Real.rpow_add cfg.hB_pos, ← Real.rpow_add cfg.hB_pos]
    refine Real.rpow_le_rpow_of_exponent_le cfg.hB.le ?_
    have hge_r : (cfg.n k : ℝ) ≤ ((st cfg k + cfg.N : ℕ) : ℝ) + (stageR cfg k : ℝ) * cfg.N := by
      have := stageR_mul_ge cfg k
      exact_mod_cast (by omega : cfg.n k ≤ st cfg k + cfg.N + stageR cfg k * cfg.N)
    have := (hwxFactor_pos cfg.hm cfg.hs0).le; nlinarith
  have hB_nn1 : 0 ≤ Bj := Real.rpow_nonneg cfg.hB_pos.le _
  have hB_nn2 := pow_nonneg (Real.rpow_nonneg cfg.hB_pos.le (-cF cfg * cfg.N)) (stageR cfg k)
  rw [Finset.prod_range_add, Finset.prod_range_add, stagePhi, stepIdx_cumSteps]
  change P₀ * P₁ * P₂ * denR cfg α (cfg.n k + j) ^ (2 * cfg.s) ≤ _
  calc P₀ * P₁ * P₂ * denR cfg α (cfg.n k + j) ^ (2 * cfg.s)
      = P₀ * P₁ * (P₂ * denR cfg α (cfg.n k + j) ^ (2 * cfg.s)) := by ring
    _ ≤ P₀ * P₁ * ((32 : ℝ) ^ j * Bj * ((9 : ℝ) ^ cfg.N *
          denR cfg α (st cfg k + stageR cfg k * cfg.N) ^ (2 * cfg.s))) :=
        mul_le_mul_of_nonneg_left (hlg.trans (by gcongr)) (by positivity)
    _ = P₀ * (9 : ℝ) ^ cfg.N * (32 : ℝ) ^ j * Bj *
          (P₁ * denR cfg α (st cfg k + stageR cfg k * cfg.N) ^ (2 * cfg.s)) := by ring
    _ ≤ P₀ * (9 : ℝ) ^ cfg.N * (32 : ℝ) ^ j * Bj * (((4 : ℝ) ^ cfg.s *
          cfg.B ^ (-cF cfg * cfg.N)) ^ stageR cfg k * denR cfg α (st cfg k) ^ (2 * cfg.s)) := by
        gcongr
    _ = (P₀ * denR cfg α (st cfg k) ^ (2 * cfg.s)) * (((4 : ℝ) ^ cfg.s) ^ stageR cfg k *
          (9 : ℝ) ^ cfg.N * (32 : ℝ) ^ j * ((cfg.B ^ (-cF cfg * cfg.N)) ^ stageR cfg k * Bj)) := by
        rw [mul_pow]; ring
    _ ≤ (P₀ * denR cfg α (st cfg k) ^ (2 * cfg.s)) * (((4 : ℝ) ^ cfg.s) ^ stageR cfg k *
          (9 : ℝ) ^ cfg.N * (32 : ℝ) ^ cfg.m * (cfg.B ^ (((st cfg k + cfg.N : ℕ) : ℝ) * cF cfg) *
            cfg.B ^ (((2 * cfg.s - 1) * cB cfg j - cF cfg) * (cfg.n k : ℝ)))) := by gcongr
    _ = _ := by ring

private lemma stagePhi_cumSteps_le_one (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t) (k : ℕ) :
    stagePhi cfg α (cumSteps cfg k) ≤ 1 := by
  induction k with
  | zero => simp [stagePhi, cumSteps, stepIdx_zero, denR, cfDenSeq_zero]
  | succ k ih =>
    have hrel := stagePhi_large_rel cfg α k cfg.m le_rfl
    rw [← show cumSteps cfg (k + 1) = cumSteps cfg k + stageR cfg k + cfg.m by
        simp only [cumSteps]; omega, show cfg.n k + cfg.m = st cfg (k + 1) from rfl,
      ← stepIdx_cumSteps cfg (k + 1)] at hrel
    have hB_nn1 := Real.rpow_nonneg cfg.hB_pos.le (((st cfg k + cfg.N : ℕ) : ℝ) * cF cfg)
    have hB_nn2 :=
      Real.rpow_nonneg cfg.hB_pos.le (((2 * cfg.s - 1) * cB cfg cfg.m - cF cfg) * cfg.n k)
    have hrel' := hrel.trans (mul_le_mul_of_nonneg_right ih (by positivity))
    dsimp only [cB] at hrel'; rw [one_mul, hwxBeta_self cfg.hm cfg.hs0, mul_one] at hrel'
    set γ := cF cfg - (2 * cfg.s - 1); have hγ : 0 < γ := cfg.hgamma_pos
    have h4pow : ((4 : ℝ) ^ cfg.s) ^ stageR cfg k ≤ cfg.B ^ (γ / 4 * (cfg.n k : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) cfg.h4B (stageR cfg k)
      rw [← Real.rpow_natCast (cfg.B ^ _), ← Real.rpow_mul cfg.hB_pos.le] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le cfg.hB.le ?_)
      have : (stageR cfg k : ℝ) * cfg.N ≤ cfg.n k := by
        have := stageR_mul_le cfg k; exact_mod_cast (by omega : stageR cfg k * cfg.N ≤ cfg.n k)
      nlinarith
    have hstB := cfg.hn_stage_B k
    have hB_nn3 := Real.rpow_nonneg cfg.hB_pos.le (-γ * (cfg.n k : ℝ))
    have hB_nn4 := Real.rpow_nonneg cfg.hB_pos.le (γ / 4 * (cfg.n k : ℝ))
    calc stagePhi cfg α (cumSteps cfg (k + 1))
        ≤ ((4 : ℝ) ^ cfg.s) ^ stageR cfg k * ((9 : ℝ) ^ cfg.N * (32 : ℝ) ^ cfg.m *
            cfg.B ^ (((st cfg k + cfg.N : ℕ) : ℝ) * cF cfg)) * cfg.B ^ (-γ * (cfg.n k : ℝ)) := by
          rw [show -γ = 2 * cfg.s - 1 - cF cfg by dsimp only [γ]; ring]
          exact hrel'.trans_eq (by ring)
      _ ≤ cfg.B ^ (γ / 4 * (cfg.n k : ℝ)) * cfg.B ^ (γ / 4 * (cfg.n k : ℝ)) *
          cfg.B ^ (-γ * (cfg.n k : ℝ)) := by gcongr
      _ = cfg.B ^ (-(γ / 2) * (cfg.n k : ℝ)) := by
          rw [← Real.rpow_add cfg.hB_pos, ← Real.rpow_add cfg.hB_pos]; congr 1; ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos cfg.hB.le (by nlinarith)

private lemma stagePhi_block_le_one (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    {k u : ℕ} (hu : u < stageR cfg k) : stagePhi cfg α (cumSteps cfg k + u) ≤ 1 := by
  dsimp only [stagePhi]; rw [Finset.prod_range_add, stepIdx_block cfg hu, mul_assoc]
  have hP0_nn : 0 ≤ ∏ v ∈ Finset.range (cumSteps cfg k), stepProbReal cfg v (α v) :=
    Finset.prod_nonneg fun _ _ ↦ (stepProbRealKind_pos cfg _ _).le
  have h4B_nn : 0 ≤ (4 : ℝ) ^ cfg.s * cfg.B ^ (-cF cfg * cfg.N) := by
    have := Real.rpow_nonneg cfg.hB_pos.le (-cF cfg * cfg.N); positivity
  refine (mul_le_mul_of_nonneg_left (block_chain_bound cfg α k u hu.le) hP0_nn).trans ?_
  rw [show (∏ v ∈ Finset.range (cumSteps cfg k), stepProbReal cfg v (α v)) *
      (((4 : ℝ) ^ cfg.s * cfg.B ^ (-cF cfg * cfg.N)) ^ u * denR cfg α (st cfg k) ^ (2 * cfg.s)) =
      ((4 : ℝ) ^ cfg.s * cfg.B ^ (-cF cfg * cfg.N)) ^ u * stagePhi cfg α (cumSteps cfg k) by
        dsimp only [stagePhi]; rw [stepIdx_cumSteps]; ring]
  exact (mul_le_mul (pow_le_one₀ h4B_nn cfg.h4B_factor) (stagePhi_cumSteps_le_one cfg α k)
    (stagePhi_nonneg cfg α _) zero_le_one).trans_eq (one_mul 1)

private lemma stagePhi_large_mul_le (cfg : ProdLowerCfg) (α : ∀ t, StepOutcome cfg t)
    (k : ℕ) (j : Fin cfg.m) :
    stagePhi cfg α (cumSteps cfg k + stageR cfg k + j.val) * (largeL cfg k j : ℝ) ^ cfg.s ≤
      4 * denR cfg α (stepIdx cfg (cumSteps cfg k + stageR cfg k + j.val)) ^ (2 * cfg.ε) := by
  set t₁ := cumSteps cfg k + stageR cfg k + j.val
  set E₁ := ((2 * cfg.s - 1) * cB cfg j.val - cF cfg) * (cfg.n k : ℝ)
  set E₂ := cfg.s * cD cfg (j.val + 1) * (cfg.n k : ℝ)
  set K := (9 : ℝ) ^ cfg.N * (32 : ℝ) ^ cfg.m * cfg.B ^ (((st cfg k + cfg.N : ℕ) : ℝ) * cF cfg)
  have hrel := stagePhi_large_rel cfg α k j.val j.isLt.le; rw [← stepIdx_large cfg k j] at hrel
  have hB_nn1 := Real.rpow_nonneg cfg.hB_pos.le (((st cfg k + cfg.N : ℕ) : ℝ) * cF cfg)
  have hB_nn2 := Real.rpow_nonneg cfg.hB_pos.le E₁
  have hrel' : stagePhi cfg α t₁ ≤ ((4 : ℝ) ^ cfg.s) ^ stageR cfg k * K * cfg.B ^ E₁ := by
    have h1 := hrel.trans (mul_le_mul_of_nonneg_right (stagePhi_cumSteps_le_one cfg α k)
      (by positivity))
    dsimp only [stagePhi, K]; simpa only [one_mul, mul_assoc] using h1
  have hLs : (largeL cfg k j : ℝ) ^ cfg.s ≤ 2 * cfg.B ^ E₂ := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (largeL_le_two_mul_pow cfg k j) cfg.hs0.le
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg cfg.hB_pos.le _), ← Real.rpow_mul
      cfg.hB_pos.le, show (cfg.n k : ℝ) * cD cfg (j.val + 1) * cfg.s = E₂ by dsimp only [E₂]; ring]
      at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ))
      (z := (1 : ℝ)) (by norm_num) cfg.hs1.le).trans_eq (by norm_num))
      (Real.rpow_nonneg cfg.hB_pos.le _))
  have hexp0 : E₁ + E₂ = 0 := by
    have hbal := hwxBeta_balance cfg.m cfg.hs0.ne' (by omega : 1 ≤ j.val + 1)
    simp only [Nat.add_sub_cancel] at hbal
    dsimp only [E₁, E₂, cB, cD, cF]; rw [hwxDelta_def, Nat.add_sub_cancel]
    linear_combination (cfg.n k : ℝ) * hbal
  have h4two_pow : ((4 : ℝ) ^ cfg.s) ^ stageR cfg k ≤ (2 : ℝ) ^ (cfg.ε / 2 * (cfg.n k : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) cfg.h4two (stageR cfg k)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : (stageR cfg k : ℝ) * cfg.N ≤ cfg.n k := by
      have := stageR_mul_le cfg k; exact_mod_cast (by omega : stageR cfg k * cfg.N ≤ cfg.n k)
    nlinarith [cfg.hε]
  have h2n_le : (2 : ℝ) ^ (cfg.ε * (cfg.n k : ℝ)) ≤
      4 * denR cfg α (stepIdx cfg t₁) ^ (2 * cfg.ε) := by
    rw [stepIdx_large cfg k j]
    have hq_ge : (2 : ℝ) ^ ((cfg.n k + j.val - 1) / 2) ≤ denR cfg α (cfg.n k + j.val) := by
      exact_mod_cast two_pow_div_two_le_cfDenSeq fun _ hi _ ↦ one_le_cantorSeq cfg α hi
    have hpow := Real.rpow_le_rpow (by positivity) hq_ge (by linarith [cfg.hε] : 0 ≤ 2 * cfg.ε)
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)] at hpow
    have : (cfg.n k : ℝ) ≤ 2 * (((cfg.n k + j.val - 1) / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : cfg.n k ≤ 2 * ((cfg.n k + j.val - 1) / 2) + 2)
    calc (2 : ℝ) ^ (cfg.ε * (cfg.n k : ℝ))
        ≤ (2 : ℝ) ^ (2 + (((cfg.n k + j.val - 1) / 2 : ℕ) : ℝ) * (2 * cfg.ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [cfg.hε, cfg.hε_lt, cfg.hs1])
      _ = 4 * (2 : ℝ) ^ ((((cfg.n k + j.val - 1) / 2 : ℕ) : ℝ) * (2 * cfg.ε)) := by
          rw [Real.rpow_add (by norm_num)]; norm_num
      _ ≤ 4 * denR cfg α (cfg.n k + j.val) ^ (2 * cfg.ε) := by gcongr
  have hB_cancel : cfg.B ^ E₁ * cfg.B ^ E₂ = 1 := by
    rw [← Real.rpow_add cfg.hB_pos, hexp0, Real.rpow_zero]
  have hK2 : 2 * K ≤ (2 : ℝ) ^ (cfg.ε / 2 * (cfg.n k : ℝ)) := by
    simpa [K, mul_comm, mul_left_comm, mul_assoc] using cfg.hn_stage_two k
  calc stagePhi cfg α t₁ * (largeL cfg k j : ℝ) ^ cfg.s
      ≤ (((4 : ℝ) ^ cfg.s) ^ stageR cfg k * K * cfg.B ^ E₁) * (2 * cfg.B ^ E₂) :=
        mul_le_mul hrel' hLs (by positivity) (by positivity)
    _ = ((4 : ℝ) ^ cfg.s) ^ stageR cfg k * (2 * K) := by
        linear_combination ((4 : ℝ) ^ cfg.s) ^ stageR cfg k * (2 * K) * hB_cancel
    _ ≤ (2 : ℝ) ^ (cfg.ε / 2 * (cfg.n k : ℝ)) * (2 : ℝ) ^ (cfg.ε / 2 * (cfg.n k : ℝ)) :=
        mul_le_mul h4two_pow hK2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (cfg.ε * (cfg.n k : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ _ := h2n_le

/-! ### Frostman Measure Bound on Arbitrary Closed Balls -/

private lemma min_le_rpow_mul_rpow {X Y s : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : min X Y ≤ X ^ (1 - s) * Y ^ s := by
  rcases eq_or_lt_of_le hX with rfl | hXp
  · rw [min_eq_left hY]; positivity
  rcases eq_or_lt_of_le hY with rfl | hYp
  · rw [min_eq_right hXp.le]; positivity
  rcases le_total X Y with hXY | hYX
  · rw [min_eq_left hXY]
    conv_lhs => rw [show X = X ^ (1 - s) * X ^ s by rw [← Real.rpow_add hXp]; simp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hXp.le hXY hs0) (by positivity)
  · rw [min_eq_right hYX]
    conv_lhs => rw [show Y = Y ^ (1 - s) * Y ^ s by rw [← Real.rpow_add hYp]; simp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hYp.le hYX (by linarith)) (by positivity)

private lemma cantor_frostman_dimH (cfg : ProdLowerCfg) :
    ENNReal.ofReal (cfg.s - cfg.ε) ≤ dimH (Set.range (cantorEmbed cfg)) := by
  classical
  let ν := cantorProdMeas cfg; let μ := ν.map (cantorEmbed cfg)
  have hcont := continuous_cantorEmbed cfg
  have hμ_ne : μ (Set.range (cantorEmbed cfg)) ≠ 0 := by
    rw [Measure.map_apply hcont.measurable (isCompact_range hcont).isClosed.measurableSet,
      Set.preimage_range, measure_univ]; exact one_ne_zero
  let gap0 : ℝ := 1 / (4 * ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3))
  have hgap0_pos : 0 < gap0 := by dsimp only [gap0]; positivity
  have hgap0_lt1 : gap0 < 1 := by
    have : (1 : ℝ) ≤ ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3) := one_le_pow₀ (by linarith)
    dsimp only [gap0]; rw [div_lt_one (by positivity)]; linarith
  let r₀ : ℝ≥0 := Real.toNNReal (gap0 / 4)
  have hr₀_pos : 0 < r₀ := Real.toNNReal_pos.mpr (by linarith)
  have hr₀_val : (r₀ : ℝ) = gap0 / 4 := Real.coe_toNNReal _ (by linarith)
  let C_real : ℝ := max ((8 * ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3)) ^ cfg.s)
    (2048 * ((cfg.M : ℝ) + 1) ^ (4 * cfg.N * cfg.ε))
  have hC_nn : 0 ≤ C_real := le_trans (by positivity) (le_max_left _ _)
  have hpos : ∀ x : ℝ, ∀ r : ℝ≥0, 0 < r → r ≤ r₀ →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal C_real * (r : ℝ≥0∞) ^ (cfg.s - cfg.ε) := by
    intro x r hr0 hr
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr0
    have hrr : (r : ℝ) ≤ r₀ := hr; have hr_le1 : (r : ℝ) ≤ 1 := by linarith
    have h2r_lt_gap0 : 2 * (r : ℝ) < gap0 := by linarith
    rw [Measure.map_apply hcont.measurable Metric.isClosed_closedBall.measurableSet]
    rcases Set.eq_empty_or_nonempty (cantorEmbed cfg ⁻¹' Metric.closedBall x r) with
      hemp | ⟨α₀, hα₀⟩
    · rw [hemp, measure_empty]; exact zero_le
    set B₂ := cantorEmbed cfg ⁻¹' Metric.closedBall (cantorEmbed cfg α₀) (2 * (r : ℝ))
    have hsub_ball : cantorEmbed cfg ⁻¹' Metric.closedBall x r ⊆ B₂ := fun β hβ ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall] at hβ hα₀ ⊢
      have := dist_triangle (cantorEmbed cfg β) x (cantorEmbed cfg α₀)
      rw [dist_comm x (cantorEmbed cfg α₀)] at this; linarith
    have hex_t : ∃ t : ℕ, stepGap cfg α₀ t ≤ 2 * (r : ℝ) :=
      ((stepGap_tendsto_zero cfg α₀).eventually
        (gt_mem_nhds (by positivity : 0 < 2 * (r : ℝ)))).exists.imp fun _ ht ↦ ht.le
    let t : ℕ := Nat.find hex_t; have ht_le : stepGap cfg α₀ t ≤ 2 * (r : ℝ) := Nat.find_spec hex_t
    have ht_pos : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by omega
      have hk0 : stepKind cfg 0 = .block := by
        simpa [cumSteps] using stepKind_block cfg (u := 0) (one_le_stageR cfg 0)
      rw [ht0] at ht_le
      simp only [stepGap, hk0, denR, stepIdx_zero, cfDenSeq_zero, Nat.cast_one, one_pow,
        mul_one] at ht_le
      dsimp only [gap0] at h2r_lt_gap0; linarith
    have hagree : ∀ β ∈ B₂, ∀ u < t, β u = α₀ u := fun β hβ u hut ↦ by
      by_contra hne; have hex_d : ∃ v < t, β v ≠ α₀ v := ⟨u, hut, hne⟩
      let v : ℕ := Nat.find hex_d; have hv_lt : v < t := (Nat.find_spec hex_d).1
      have hpre_v : ∀ w < v, β w = α₀ w := fun w hwv ↦
        by_contra fun hne' ↦ Nat.find_min hex_d hwv ⟨hwv.trans hv_lt, hne'⟩
      have hsep := stepGap_sep_ne cfg hpre_v (Nat.find_spec hex_d).2
      have hmin := lt_of_not_ge (Nat.find_min hex_t hv_lt)
      have hdist : dist (cantorEmbed cfg β) (cantorEmbed cfg α₀) ≤ 2 * (r : ℝ) :=
        Metric.mem_closedBall.mp hβ
      have hgap_eq : stepGap cfg β v = stepGap cfg α₀ v := by
        dsimp only [stepGap, denR]
        have hq_eq := cfDenSeq_congr fun j hj1 hjle ↦ cantorSeq_eq_of_prefix cfg hpre_v hj1 hjle
        cases stepKind cfg v <;> rw [hq_eq]
      rw [hgap_eq] at hsep; linarith
    have hprev_r : (r : ℝ) ≤ ((cfg.M : ℝ) + 1) ^ (4 * cfg.N) / denR cfg α₀ (stepIdx cfg t) ^ 2 := by
      have hmin : 2 * (r : ℝ) < stepGap cfg α₀ (t - 1) :=
        lt_of_not_ge (Nat.find_min hex_t (by omega))
      have hp := stepGap_prev_le cfg α₀ (t - 1); rw [Nat.sub_add_cancel ht_pos] at hp; linarith
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hr_pos, ← ENNReal.ofReal_mul hC_nn]
    generalize ht_def : t = t₀ at ht_le ht_pos hagree hprev_r
    have hq_pos := denR_pos cfg α₀ (stepIdx cfg t₀)
    rcases stepDecomp cfg t₀ with ⟨k, u, hu, rfl⟩ | ⟨k, j, rfl⟩
    · set t₁ := cumSteps cfg k + u; set Q := denR cfg α₀ (stepIdx cfg t₁)
      have hsub2 : B₂ ⊆ {β | ∀ v < t₁, β v = α₀ v} := fun β hβ ↦ hagree β hβ
      refine ((measure_mono hsub_ball).trans (measure_mono hsub2)).trans ?_
      rw [cantorProdMeas_prefix cfg α₀ t₁]; refine ENNReal.ofReal_le_ofReal ?_
      have hgap_eq : stepGap cfg α₀ t₁ = 1 / (4 * ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3) * Q ^ 2) :=
        by dsimp only [stepGap]; rw [stepKind_block cfg hu]
      rw [hgap_eq, div_le_iff₀ (by positivity)] at ht_le
      have hq_inv : Q ^ (-2 * cfg.s) ≤
          (8 * ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3)) ^ cfg.s * (r : ℝ) ^ cfg.s := by
        have h2 := Real.rpow_le_rpow (by positivity)
          (by rw [div_le_iff₀ (by positivity)]; linarith :
            1 / Q ^ 2 ≤ 8 * ((cfg.M : ℝ) + 1) ^ (2 * cfg.N + 3) * (r : ℝ)) cfg.hs0.le
        rw [Real.mul_rpow (by positivity) hr_pos.le, one_div, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le, ← Real.rpow_neg hq_pos.le] at h2
        simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul] using h2
      have hprod_le : ∏ v ∈ Finset.range t₁, stepProbReal cfg v (α₀ v) ≤ Q ^ (-2 * cfg.s) := by
        have h1 := mul_le_mul_of_nonneg_right (stagePhi_block_le_one cfg α₀ hu)
          (Real.rpow_nonneg hq_pos.le (-2 * cfg.s))
        dsimp only [stagePhi] at h1
        rwa [mul_assoc, ← Real.rpow_add hq_pos, show 2 * cfg.s + -2 * cfg.s = 0 by ring,
          Real.rpow_zero, mul_one, one_mul] at h1
      have hr_pow : (r : ℝ) ^ cfg.s ≤ (r : ℝ) ^ (cfg.s - cfg.ε) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith [cfg.hε])
      exact (hprod_le.trans hq_inv).trans ((mul_le_mul_of_nonneg_left hr_pow (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · set t₁ := cumSteps cfg k + stageR cfg k + j.val
      let J : Finset (StepOutcome cfg t₁) := Finset.univ.filter fun v ↦ ∃ β ∈ B₂, β t₁ = v
      have hcov : B₂ ⊆ ⋃ v ∈ J, {β | (∀ w < t₁, β w = α₀ w) ∧ β t₁ = v} := fun β hβ ↦
        Set.mem_iUnion₂.mpr ⟨β t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β, hβ, rfl⟩,
          ⟨hagree β hβ, rfl⟩⟩
      have hmeas_le : cantorProdMeas cfg (cantorEmbed cfg ⁻¹' Metric.closedBall x r) ≤
          ENNReal.ofReal ((J.card : ℝ) * (largeL cfg k j : ℝ)⁻¹ *
            ∏ w ∈ Finset.range t₁, stepProbReal cfg w (α₀ w)) := by
        refine ((measure_mono hsub_ball).trans (measure_mono hcov)).trans
          ((measure_biUnion_finset_le _ _).trans_eq ?_)
        have hterm : ∀ v : StepOutcome cfg t₁,
            cantorProdMeas cfg {β | (∀ w < t₁, β w = α₀ w) ∧ β t₁ = v} = ENNReal.ofReal
              ((largeL cfg k j : ℝ)⁻¹ * ∏ w ∈ Finset.range t₁, stepProbReal cfg w (α₀ w)) :=
          fun v ↦ by rw [cantorProdMeas_prefix_succ cfg α₀ t₁ v,
            stepProbReal_eq_castOutcome (stepKind_large cfg k j) v, mul_comm]; rfl
        rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
      refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
      set L := (largeL cfg k j : ℝ); set Q := denR cfg α₀ (stepIdx cfg t₁)
      have hL_pos : 0 < L := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_largeL cfg k j))
      have hJ_le_L : (J.card : ℝ) ≤ L := by
        have hcard : Fintype.card (StepOutcome cfg t₁) = largeL cfg k j := by
          dsimp [StepOutcome]; rw [stepKind_large cfg k j]; exact Fintype.card_fin _
        dsimp only [L]; exact_mod_cast (J.card_le_univ).trans_eq hcard
      have hJ_le_r : (J.card : ℝ) ≤ 512 * L ^ 2 * Q ^ 2 * (r : ℝ) := by
        have hJ_ne : J.Nonempty := ⟨α₀ t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α₀,
          by rw [Set.mem_preimage, Metric.mem_closedBall, dist_self]; positivity, rfl⟩⟩
        let toVal : StepOutcome cfg t₁ → ℕ := fun v ↦ (castOutcome (stepKind_large cfg k j) v).val
        have htoVal_inj : Injective toVal := fun _ _ h ↦
          castOutcome_injective (stepKind_large cfg k j) (Fin.ext h)
        let S := J.image toVal; have hS_ne : S.Nonempty := hJ_ne.image _
        have hmin_le : S.min' hS_ne ≤ S.max' hS_ne := Finset.min'_le S _ (Finset.max'_mem S hS_ne)
        have hS_card : S.card ≤ S.max' hS_ne - S.min' hS_ne + 1 := by
          have h1 := Finset.card_le_card (fun v hv ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S v hv,
            Finset.le_max' S v hv⟩ : S ⊆ Finset.Icc (S.min' hS_ne) (S.max' hS_ne))
          rw [Nat.card_Icc] at h1; omega
        obtain ⟨v₁, hv₁J, hv₁s⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        obtain ⟨v₂, hv₂J, hv₂s⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
        obtain ⟨β₁, hβ₁, hβ₁t⟩ := (Finset.mem_filter.mp hv₁J).2
        obtain ⟨β₂, hβ₂, hβ₂t⟩ := (Finset.mem_filter.mp hv₂J).2
        have hgap : ((S.max' hS_ne - S.min' hS_ne : ℕ) : ℝ) ≤ 256 * L ^ 2 * Q ^ 2 * (r : ℝ) := by
          rcases eq_or_lt_of_le hmin_le with heq | hlt
          · rw [heq, Nat.sub_self, Nat.cast_zero]; positivity
          · have hpre12 : ∀ w < t₁, β₁ w = β₂ w := fun w hw ↦
              (hagree β₁ hβ₁ w hw).trans (hagree β₂ hβ₂ w hw).symm
            have hrl1 : (readLarge cfg β₁ k j).val = S.min' hS_ne := by rw [← hv₁s, ← hβ₁t]; rfl
            have hrl2 : (readLarge cfg β₂ k j).val = S.max' hS_ne := by rw [← hv₂s, ← hβ₂t]; rfl
            have hsep := cantorEmbed_sep_large cfg hpre12 (by rw [hrl1, hrl2]; exact hlt)
            have hq_eq : cfDenSeq (cantorSeq cfg β₁) (cfg.n k + j.val) =
                cfDenSeq (cantorSeq cfg α₀) (stepIdx cfg t₁) := by
              rw [stepIdx_large cfg k j]
              exact cfDenSeq_congr fun i hi1 hip ↦ cantorSeq_eq_of_prefix cfg (hagree β₁ hβ₁)
                hi1 (by rw [stepIdx_large cfg k j]; exact hip)
            have htri : |cantorEmbed cfg β₁ - cantorEmbed cfg β₂| ≤ 4 * (r : ℝ) := by
              have hd1 := Metric.mem_closedBall.mp hβ₁
              have hd2 : dist (cantorEmbed cfg α₀) (cantorEmbed cfg β₂) ≤ 2 * (r : ℝ) := by
                rw [dist_comm]; exact Metric.mem_closedBall.mp hβ₂
              simpa [Real.dist_eq] using
                ((dist_triangle _ _ _).trans (add_le_add hd1 hd2)).trans_eq (by ring)
            rw [hrl1, hrl2, hq_eq, ← Nat.cast_sub hmin_le] at hsep
            have hle_div := hsep.trans htri; rw [div_le_iff₀ (by positivity)] at hle_div; linarith
        have h1_le : 1 ≤ 256 * L ^ 2 * Q ^ 2 * (r : ℝ) := by
          dsimp only [stepGap] at ht_le
          rw [stepKind_large cfg k j, div_le_iff₀ (by positivity)] at ht_le; linarith
        have hc1 : (J.card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast (Finset.card_image_of_injective J htoVal_inj).symm
        have hc2 : (S.card : ℝ) ≤ ((S.max' hS_ne - S.min' hS_ne : ℕ) : ℝ) + 1 := by
          exact_mod_cast hS_card
        linarith
      have hJ_min := (le_min hJ_le_L hJ_le_r).trans
        (min_le_rpow_mul_rpow hL_pos.le (by positivity) cfg.hs0.le cfg.hs1.le)
      have h512_rpow : (512 * L ^ 2 * Q ^ 2 * (r : ℝ)) ^ cfg.s =
          (512 : ℝ) ^ cfg.s * L ^ (2 * cfg.s) * Q ^ (2 * cfg.s) * (r : ℝ) ^ cfg.s := by
        rw [Real.mul_rpow (by positivity) hr_pos.le, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast L 2,
          ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast Q 2, ← Real.rpow_mul hq_pos.le]; ring_nf
      have hL_exp : L ^ (1 - cfg.s) * L ^ (2 * cfg.s) * L⁻¹ = L ^ cfg.s := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_neg_one L, ← Real.rpow_add hL_pos]; congr 1; ring
      have hr_eps : (r : ℝ) ^ cfg.s ≤ ((cfg.M : ℝ) + 1) ^ (4 * cfg.N * cfg.ε) *
          Q ^ (-2 * cfg.ε) * (r : ℝ) ^ (cfg.s - cfg.ε) := by
        have h1 := Real.rpow_le_rpow hr_pos.le hprev_r cfg.hε.le
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((cfg.M : ℝ) + 1)
          (4 * cfg.N), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast Q 2,
          ← Real.rpow_mul hq_pos.le, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le] at h1
        rw [show (r : ℝ) ^ cfg.s = (r : ℝ) ^ cfg.ε * (r : ℝ) ^ (cfg.s - cfg.ε) by
          rw [← Real.rpow_add hr_pos]; congr 1; ring]
        simpa [Nat.cast_mul, mul_assoc, neg_mul] using
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le (cfg.s - cfg.ε))
      have hphi_L := stagePhi_large_mul_le cfg α₀ k j
      have hphi_L_nn := mul_nonneg (stagePhi_nonneg cfg α₀ t₁) (by positivity : 0 ≤ L ^ cfg.s)
      have h512_le : (512 : ℝ) ^ cfg.s ≤ 512 := (Real.rpow_le_rpow_of_exponent_le (x := (512 : ℝ))
        (z := (1 : ℝ)) (by norm_num) cfg.hs1.le).trans_eq (by norm_num)
      have hq_c : Q ^ (2 * cfg.ε) * Q ^ (-2 * cfg.ε) = 1 := by rw [← Real.rpow_add hq_pos]; simp
      have hprod_nn : 0 ≤ ∏ w ∈ Finset.range t₁, stepProbReal cfg w (α₀ w) :=
        Finset.prod_nonneg fun _ _ ↦ (stepProbRealKind_pos cfg _ _).le
      calc (J.card : ℝ) * L⁻¹ * ∏ w ∈ Finset.range t₁, stepProbReal cfg w (α₀ w)
          ≤ (L ^ (1 - cfg.s) * (512 * L ^ 2 * Q ^ 2 * (r : ℝ)) ^ cfg.s) * L⁻¹ *
              ∏ w ∈ Finset.range t₁, stepProbReal cfg w (α₀ w) := by gcongr
        _ = (512 : ℝ) ^ cfg.s * (stagePhi cfg α₀ t₁ * L ^ cfg.s) * (r : ℝ) ^ cfg.s := by
            rw [h512_rpow]; dsimp only [stagePhi]
            linear_combination (512 : ℝ) ^ cfg.s * ((∏ w ∈ Finset.range t₁,
              stepProbReal cfg w (α₀ w)) * Q ^ (2 * cfg.s)) * (r : ℝ) ^ cfg.s * hL_exp
        _ ≤ 512 * (4 * Q ^ (2 * cfg.ε)) * (((cfg.M : ℝ) + 1) ^ (4 * cfg.N * cfg.ε) *
              Q ^ (-2 * cfg.ε) * (r : ℝ) ^ (cfg.s - cfg.ε)) := by gcongr
        _ = 2048 * ((cfg.M : ℝ) + 1) ^ (4 * cfg.N * cfg.ε) * (r : ℝ) ^ (cfg.s - cfg.ε) := by
            linear_combination 2048 * ((cfg.M : ℝ) + 1) ^ (4 * cfg.N * cfg.ε) *
              (r : ℝ) ^ (cfg.s - cfg.ε) * hq_c
        _ ≤ C_real * (r : ℝ) ^ (cfg.s - cfg.ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hfrost : IsFrostmanMeasure μ (cfg.s - cfg.ε) (ENNReal.ofReal C_real) r₀ := by
    refine isFrostmanMeasure_of_closedBall_le hr₀_pos ENNReal.ofReal_ne_top fun x r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr_ne
    · have hse : 0 < cfg.s - cfg.ε := sub_pos.mpr cfg.hε_lt
      have h0 : Tendsto (fun n : ℕ ↦ (r₀ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ C_real * ((r₀ : ℝ) / ((n : ℝ) + 1)) ^ (cfg.s - cfg.ε))
          atTop (𝓝 0) := by
        simpa [Real.zero_rpow hse.ne'] using (h0.rpow_const (Or.inr hse.le)).const_mul C_real
      have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
          (C_real * ((r₀ : ℝ) / ((n : ℝ) + 1)) ^ (cfg.s - cfg.ε))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
      refine (ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)).trans _root_.zero_le
      let rn : ℝ≥0 := r₀ / ((n : ℝ≥0) + 1)
      have hrn_pos : 0 < rn := div_pos hr₀_pos (by positivity)
      have hrn_le : rn ≤ r₀ := div_le_self (by positivity) (by simp)
      have h2 := (measure_mono (Metric.closedBall_subset_closedBall (NNReal.coe_nonneg rn))).trans
        (hpos x rn hrn_pos hrn_le)
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.mpr hrn_pos),
        ← ENNReal.ofReal_mul hC_nn] at h2
    · exact hpos x r (pos_iff_ne_zero.mpr hr_ne) hr
  exact hfrost.ofReal_le_dimH hμ_ne

private lemma cantorEmbed_subset (cfg : ProdLowerCfg) {S : Set ℕ} (hnS : ∀ k, cfg.n k ∈ S) :
    Set.range (cantorEmbed cfg) ⊆ {x ∈ Ico (0 : ℝ) 1 |
      ∃ᶠ n in atTop, n ∈ S ∧ cfg.B ^ n ≤ ∏ i ∈ Finset.Icc 1 cfg.m, (cfDigit x (n + i) : ℝ)} := by
  rintro _ ⟨α, rfl⟩
  have hpos : ∀ j, 1 ≤ j → 1 ≤ cantorSeq cfg α j := fun j hj ↦ one_le_cantorSeq cfg α hj
  refine ⟨⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩, ?_⟩
  rw [frequently_atTop]; intro N₀; refine ⟨cfg.n N₀, (n_strictMono cfg).id_le N₀, hnS N₀, ?_⟩
  rw [show cfg.B ^ cfg.n N₀ = ∏ i ∈ Finset.Icc 1 cfg.m, cfg.B ^ ((cfg.n N₀ : ℝ) * cD cfg i) by
    rw [← Real.rpow_sum_of_pos cfg.hB_pos, ← Finset.mul_sum, sum_hwxDelta cfg.hm cfg.hs0,
      mul_one, Real.rpow_natCast]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg cfg.hB_pos.le _) fun i hi ↦ ?_
  have hi1 := (Finset.mem_Icc.mp hi).1; have him := (Finset.mem_Icc.mp hi).2
  dsimp only [cantorEmbed]; rw [cfDigit_infEvalInt_zero hpos (by omega)]
  let jf : Fin cfg.m := ⟨i - 1, by omega⟩
  rw [show cfg.n N₀ + i = cfg.n N₀ + jf.val + 1 by dsimp only [jf]; omega, cantorSeq_large]
  have h1 := pow_le_largeL cfg N₀ jf; rw [show jf.val + 1 = i by dsimp only [jf]; omega] at h1
  exact h1.trans (by exact_mod_cast (by omega : largeL cfg N₀ jf ≤
    2 * largeL cfg N₀ jf + 2 * (readLarge cfg α N₀ jf).val))

private lemma tendsto_rpow_linear_atTop {b c : ℝ} (hb : 1 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ b ^ (c * (n : ℝ))) atTop atTop :=
  (Real.tendsto_exp_atTop.comp ((Tendsto.const_mul_atTop (mul_pos (Real.log_pos hb) hc)
    tendsto_natCast_atTop_atTop).congr fun n ↦ by ring)).congr fun n ↦
    (Real.rpow_def_of_pos (zero_lt_one.trans hb) _).symm

private noncomputable def buildSchedule (m : ℕ) (step : ℕ → ℕ) : ℕ → ℕ
  | 0 => step 0 | k + 1 => step (buildSchedule m step k + m)

private lemma exists_lowerCfg_of_eventually_one_lt_hwxLevelSum {m M : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M)
    {B s ε : ℝ} (hB : 1 < B) (hs_half : 1 / 2 < s) (hs1 : s < 1) (hε : 0 < ε) (hε_lt : ε < s)
    (hZ_ev : ∀ᶠ N in atTop, 1 < hwxLevelSum m (Icc 1 M) B s N)
    {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S) :
    ∃ cfg : ProdLowerCfg, cfg.m = m ∧ cfg.B = B ∧ cfg.s = s ∧ cfg.ε = ε ∧ ∀ k, cfg.n k ∈ S := by
  have hγ : 0 < hwxFactor m s - (2 * s - 1) :=
    sub_pos.mpr (two_mul_sub_one_lt_hwxFactor hm hs_half hs1)
  obtain ⟨N, hN2, hZ, h4B, h4two⟩ := ((eventually_ge_atTop 2).and (hZ_ev.and
    (((tendsto_rpow_linear_atTop hB (div_pos hγ (by norm_num : (0 : ℝ) < 4))).eventually
      (eventually_ge_atTop ((4 : ℝ) ^ s))).and
      ((tendsto_rpow_linear_atTop (by norm_num : (1 : ℝ) < 2) (half_pos hε)).eventually
        (eventually_ge_atTop ((4 : ℝ) ^ s)))))).exists
  have hex_next : ∀ prev : ℕ, ∃ n ∈ S, prev + N ≤ n ∧
      (9 : ℝ) ^ N * (32 : ℝ) ^ m * B ^ (((prev + N : ℕ) : ℝ) * hwxFactor m s) ≤
        B ^ ((hwxFactor m s - (2 * s - 1)) / 4 * (n : ℝ)) ∧
      (9 : ℝ) ^ N * (32 : ℝ) ^ m * 2 * B ^ (((prev + N : ℕ) : ℝ) * hwxFactor m s) ≤
        (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := fun prev ↦
    (hS.and_eventually ((eventually_ge_atTop (prev + N)).and (((tendsto_rpow_linear_atTop hB
      (by positivity)).eventually (eventually_ge_atTop _)).and ((tendsto_rpow_linear_atTop
      (by norm_num : (1 : ℝ) < 2) (by positivity)).eventually (eventually_ge_atTop _))))).exists
  let step : ℕ → ℕ := fun prev ↦ Classical.choose (hex_next prev)
  let seq : ℕ → ℕ := buildSchedule m step
  have hseq_spec : ∀ k, seq k ∈ S ∧ prodStageStart m seq k + N ≤ seq k ∧
      (9 : ℝ) ^ N * (32 : ℝ) ^ m * B ^ (((prodStageStart m seq k + N : ℕ) : ℝ) * hwxFactor m s) ≤
        B ^ ((hwxFactor m s - (2 * s - 1)) / 4 * (seq k : ℝ)) ∧
      (9 : ℝ) ^ N * (32 : ℝ) ^ m * 2 * B ^ (((prodStageStart m seq k + N : ℕ) : ℝ) *
        hwxFactor m s) ≤ (2 : ℝ) ^ ((ε / 2) * (seq k : ℝ)) := fun k ↦ by
    cases k with
    | zero =>
      simpa [seq, buildSchedule, step, prodStageStart] using Classical.choose_spec (hex_next 0)
    | succ k => simpa [seq, buildSchedule, step, prodStageStart] using
        Classical.choose_spec (hex_next (buildSchedule m step k + m))
  exact ⟨⟨m, hm, M, hM, N, hN2, B, hB, s, hs_half, hs1, ε, hε, hε_lt, hZ, h4B, h4two, seq,
    fun k ↦ (hseq_spec k).2.1, fun k ↦ (hseq_spec k).2.2.1, fun k ↦ (hseq_spec k).2.2.2⟩,
    rfl, rfl, rfl, rfl, fun k ↦ (hseq_spec k).1⟩

/-- **Sparse Cantor subset with Frostman lower bound for cofinal consecutive-product sets**:
for `1 ≤ m`, `2 ≤ M`, `1 < B`, `s ∈ (1 / 2, 1)`, `ε ∈ (0, s)`, eventual
`1 < hwxLevelSum m (Icc 1 M) B s N`, and cofinal `S ⊆ ℕ`, there exists a compact subset `K ⊆ [0, 1)`
with `ENNReal.ofReal (s - ε) ≤ dimH K` inside the cofinal consecutive-product exceedance set. -/
theorem exists_compact_cofinal_consecutiveProd_dimH_ge {m M : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M)
    {B s ε : ℝ} (hB : 1 < B) (hs_half : 1 / 2 < s) (hs1 : s < 1) (hε : 0 < ε) (hε_lt : ε < s)
    (hZ : ∀ᶠ N in atTop, 1 < hwxLevelSum m (Icc 1 M) B s N)
    {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, n ∈ S ∧
        B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} ∧
      ENNReal.ofReal (s - ε) ≤ dimH K := by
  obtain ⟨cfg, rfl, rfl, rfl, rfl, hnS⟩ :=
    exists_lowerCfg_of_eventually_one_lt_hwxLevelSum hm hM hB hs_half hs1 hε hε_lt hZ hS
  exact ⟨Set.range (cantorEmbed cfg), isCompact_range (continuous_cantorEmbed cfg),
    cantorEmbed_subset cfg hnS, cantor_frostman_dimH cfg⟩

/-- **Cofinal Frostman dimension lower bound from level partition sums**: under eventual
`1 < hwxLevelSum m (Icc 1 M) B s N`, the cofinal consecutive-product limsup set has Hausdorff
dimension at least `ENNReal.ofReal (s - ε)`. -/
theorem le_dimH_cofinal_consecutiveProdSet_of_eventually_one_lt_hwxLevelSum
    {m M : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M) {B s ε : ℝ} (hB : 1 < B)
    (hs_half : 1 / 2 < s) (hs1 : s < 1) (hε : 0 < ε) (hε_lt : ε < s)
    (hZ : ∀ᶠ N in atTop, 1 < hwxLevelSum m (Icc 1 M) B s N)
    {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S) :
    ENNReal.ofReal (s - ε) ≤ dimH {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, n ∈ S ∧
        B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} :=
  let ⟨_, _, hsub, hdim⟩ :=
    exists_compact_cofinal_consecutiveProd_dimH_ge hm hM hB hs_half hs1 hε hε_lt hZ hS
  hdim.trans (dimH_mono hsub)

/-- **Cofinal Frostman dimension lower bound below the finite-alphabet critical dimension**:
for `1 ≤ m`, `2 ≤ M`, `1 < B`, `1 / 2 < s < hwxCritDim m (Icc 1 M) B` with `s < 1`,
`0 < ε < s`, and a cofinal set `S ⊆ ℕ`, the cofinal consecutive-product limsup set has
Hausdorff dimension at least `ENNReal.ofReal (s - ε)`. -/
theorem le_dimH_cofinal_consecutiveProdSet_of_lt_hwxCritDim
    {m M : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M) {B s ε : ℝ} (hB : 1 < B)
    (hs_half : 1 / 2 < s) (hs_lt : s < hwxCritDim m (Icc 1 M) B) (hs1 : s < 1)
    (hε : 0 < ε) (hε_lt : ε < s) {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S) :
    ENNReal.ofReal (s - ε) ≤ dimH {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, n ∈ S ∧
        B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} :=
  le_dimH_cofinal_consecutiveProdSet_of_eventually_one_lt_hwxLevelSum hm hM hB hs_half hs1 hε hε_lt
    (((eventually_ge_atTop 1).and ((tendsto_hwxLevelDim_Icc hm hM hB).eventually
      (Ioi_mem_nhds hs_lt))).mono fun _ ⟨hN1, hN_dim⟩ ↦
      one_lt_hwxLevelSum_of_lt_hwxLevelDim hm hM hN1 hB (by linarith) hN_dim) hS

end PaperLib.GenContFract
