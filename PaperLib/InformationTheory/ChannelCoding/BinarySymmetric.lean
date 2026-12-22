module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Binary Symmetric Channel Undetected Error Probability and Base-2 KL Tail Bounds

This module develops word, shell, and upper-tail error probabilities for the memoryless binary
symmetric channel $\mathrm{BSC}(\varepsilon)$, undetected error events and probabilities for
bounded-distance decoding of binary linear codes, base-2 binary entropy $H_2$ and base-2 binary
Kullback--Leibler divergence $D_2$ with their Bregman identity and interval monotonicity, the
Chernoff--Sanov binomial tail inequality $T_{\mathrm{BSC}}(n, \varepsilon; k) \le
2^{-n D_2(p \Vert \varepsilon)}$, and `[Nontrivial]` witnesses on `Fin 3 → ZMod 2`.

## Main declarations

* `InformationTheory.bscWordProb`, `InformationTheory.bscShellProb`,
  `InformationTheory.bscTailProb`, `InformationTheory.sum_filter_hammingNorm_bscWordProb`,
  `InformationTheory.sum_bscShellProb_eq_one`, `InformationTheory.sum_bscWordProb_eq_one`,
  `InformationTheory.bscTailProb_le_one`, `InformationTheory.bscTailProb_antitone`:
  channel error word probability, Hamming-weight shell probability, upper-tail probability,
  binomial partition of unity, and antitonicity in the weight threshold.
* `InformationTheory.undetectedErrorEvent`, `InformationTheory.undetectedErrorProb`,
  `InformationTheory.mem_undetectedErrorEvent_iff`,
  `InformationTheory.undetectedErrorProb_eq_sum_balls`,
  `InformationTheory.undetectedErrorProb_le_bscTailProb`: undetected error event and probability
  for binary linear codes under bounded-distance decoding of radius `t`, disjoint-ball
  decomposition when `2 * t + 1 ≤ C.hammingMinDist`, and upper bound by `bscTailProb n ε (t + 1)`.
* `InformationTheory.binEntropy2`, `InformationTheory.binKL2`,
  `InformationTheory.binEntropy2_eq_logb`, `InformationTheory.binKL2_eq_logb`,
  `InformationTheory.hasDerivAt_binEntropy2`, `InformationTheory.binKL2_eq_bregman`,
  `InformationTheory.binKL2_nonneg`, `InformationTheory.binKL2_self`,
  `InformationTheory.binKL2_eq_zero_iff`, `InformationTheory.binKL2_strictMonoOn_right`,
  `InformationTheory.binKL2_strictAntiOn_left`: base-2 binary entropy and KL divergence, derivative
  and Bregman divergence representation, Gibbs nonnegativity and equality characterization, and
  strict monotonicity on `[q, 1)` and strict antitonicity on `(0, q]`.
* `InformationTheory.two_pow_neg_mul_binKL2_eq`,
  `InformationTheory.bscTailProb_le_two_pow_neg_mul_binKL2`: base-2 exponential KL identity and
  the Chernoff--Sanov binomial upper-tail inequality.
* `InformationTheory.undetectedErrorProb_repetitionCode_fin_three`,
  `InformationTheory.exists_repetitionCode_fin_three_undetectedError_witness`,
  `InformationTheory.exists_singleParityCheckCode_fin_three_sharpness_witness`: active
  `[Nontrivial]` witnesses on `TauCeti.repetitionCode (ZMod 2) (Fin 3)` and
  `TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)` at decoding radius `t = 1`.

## References

* Hong-fu Chou, *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault
  Probability*, arXiv:2306.08533 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace InformationTheory

open scoped BigOperators
open Finset Filter Function Real Set

/-! ### BSC word, shell, and tail probabilities -/

section BSCProbabilities

/-- The channel error word probability $P_{\mathrm{BSC}}(n, \varepsilon; x) = \varepsilon^{w}
(1 - \varepsilon)^{n - w}$ of receiving error vector `x : Fin n → ZMod 2` of Hamming weight
`w = hammingNorm x` across `n` uses of a binary symmetric channel with crossover probability `ε`. -/
noncomputable def bscWordProb (n : ℕ) (ε : ℝ) (x : Fin n → ZMod 2) : ℝ :=
  ε ^ hammingNorm x * (1 - ε) ^ (n - hammingNorm x)

/-- Definitional expansion of `InformationTheory.bscWordProb`. -/
theorem bscWordProb_def (n : ℕ) (ε : ℝ) (x : Fin n → ZMod 2) :
    bscWordProb n ε x = ε ^ hammingNorm x * (1 - ε) ^ (n - hammingNorm x) :=
  rfl

/-- Evaluation of `InformationTheory.bscWordProb` at the zero word `0 : Fin n → ZMod 2`. -/
@[simp, grind =]
theorem bscWordProb_zero (n : ℕ) (ε : ℝ) : bscWordProb n ε 0 = (1 - ε) ^ n := by
  simp [bscWordProb_def]

/-- Nonnegativity of `bscWordProb n ε x` when `0 ≤ ε ≤ 1`. -/
theorem bscWordProb_nonneg {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Fin n → ZMod 2) :
    0 ≤ bscWordProb n ε x := by
  rw [bscWordProb_def]
  have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  positivity

/-- The weight-`w` Hamming shell probability
$P_{\mathrm{shell}}(n, \varepsilon; w) = \binom{n}{w}\varepsilon^{w}(1 - \varepsilon)^{n - w}$
for a binary symmetric channel of block length `n` and crossover probability `ε`. -/
noncomputable def bscShellProb (n : ℕ) (ε : ℝ) (w : ℕ) : ℝ :=
  (n.choose w : ℝ) * ε ^ w * (1 - ε) ^ (n - w)

/-- Definitional expansion of `InformationTheory.bscShellProb`. -/
theorem bscShellProb_def (n : ℕ) (ε : ℝ) (w : ℕ) :
    bscShellProb n ε w = (n.choose w : ℝ) * ε ^ w * (1 - ε) ^ (n - w) :=
  rfl

/-- Evaluation of `InformationTheory.bscShellProb` at weight `w = 0`. -/
@[simp, grind =]
theorem bscShellProb_zero (n : ℕ) (ε : ℝ) : bscShellProb n ε 0 = (1 - ε) ^ n := by
  simp [bscShellProb_def]

/-- Evaluation of `InformationTheory.bscShellProb` at full weight `w = n`. -/
@[simp, grind =]
theorem bscShellProb_self (n : ℕ) (ε : ℝ) : bscShellProb n ε n = ε ^ n := by
  simp [bscShellProb_def]

/-- Nonnegativity of `bscShellProb n ε w` when `0 ≤ ε ≤ 1`. -/
theorem bscShellProb_nonneg {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (w : ℕ) :
    0 ≤ bscShellProb n ε w := by
  rw [bscShellProb_def]
  have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  positivity

/-- The upper-tail Hamming weight probability
$T_{\mathrm{BSC}}(n, \varepsilon; k) = \sum_{h = k}^{n} P_{\mathrm{shell}}(n, \varepsilon; h)$
for a binary symmetric channel of block length `n` and crossover probability `ε`. -/
noncomputable def bscTailProb (n : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc k n, bscShellProb n ε h

/-- Definitional expansion of `InformationTheory.bscTailProb`. -/
theorem bscTailProb_def (n : ℕ) (ε : ℝ) (k : ℕ) :
    bscTailProb n ε k = ∑ h ∈ Finset.Icc k n, bscShellProb n ε h :=
  rfl

/-- Evaluation of `InformationTheory.bscTailProb` at full weight threshold `k = n`. -/
@[simp, grind =]
theorem bscTailProb_self (n : ℕ) (ε : ℝ) : bscTailProb n ε n = ε ^ n := by
  simp [bscTailProb_def]

/-- Nonnegativity of `bscTailProb n ε k` when `0 ≤ ε ≤ 1`. -/
theorem bscTailProb_nonneg {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) :
    0 ≤ bscTailProb n ε k := by
  rw [bscTailProb_def]
  exact Finset.sum_nonneg fun h _ ↦ bscShellProb_nonneg hε0 hε1 h

/-- Antitonicity of `bscTailProb n ε` in the weight threshold `k` when `0 ≤ ε ≤ 1`. -/
theorem bscTailProb_antitone {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Antitone (bscTailProb n ε) := fun k₁ k₂ hk ↦ by
  rw [bscTailProb_def, bscTailProb_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hk)
    fun h _ _ ↦ bscShellProb_nonneg hε0 hε1 h

/-- Summing `bscWordProb n ε x` over words `x : Fin n → ZMod 2` of Hamming weight `w` yields
`bscShellProb n ε w`. -/
theorem sum_filter_hammingNorm_bscWordProb (n : ℕ) (ε : ℝ) (w : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ hammingNorm x = w),
      bscWordProb n ε x = bscShellProb n ε w := by
  have hfilter :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ hammingNorm x = w)) =
        TauCeti.hammingSphere (0 : Fin n → ZMod 2) w := by
    ext x
    rw [Finset.mem_filter, TauCeti.mem_hammingSphere, hammingDist_zero_left]
    simp
  rw [hfilter]
  have hcongr :
      ∑ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) w, bscWordProb n ε x =
        ∑ _x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) w,
          ε ^ w * (1 - ε) ^ (n - w) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hwt : hammingNorm x = w := by
      simpa [hammingDist_zero_left] using TauCeti.mem_hammingSphere.mp hx
    rw [bscWordProb_def, hwt]
  rw [hcongr, Finset.sum_const, TauCeti.card_hammingSphere,
    TauCeti.hammingSphereVolume_def, ZMod.card, Fintype.card_fin]
  simp [bscShellProb_def, mul_assoc]

/-- Binomial partition of unity across Hamming shells: the sum of `bscShellProb n ε w` over
`0 ≤ w ≤ n` equals `1`. -/
theorem sum_bscShellProb_eq_one (n : ℕ) (ε : ℝ) :
    ∑ w ∈ Finset.range (n + 1), bscShellProb n ε w = 1 := by
  have hpow := add_pow ε (1 - ε) n
  rw [add_sub_cancel, one_pow] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [bscShellProb_def]
  ring

/-- Evaluation of `InformationTheory.bscTailProb` at threshold `k = 0`: the total mass across all
weights is `1`. -/
@[simp, grind =]
theorem bscTailProb_zero (n : ℕ) (ε : ℝ) : bscTailProb n ε 0 = 1 := by
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext h
    simp
  rw [bscTailProb_def, hIcc]
  exact sum_bscShellProb_eq_one n ε

/-- Partition of unity across all binary words: the sum of `bscWordProb n ε x` over
`x : Fin n → ZMod 2` equals `1`. -/
theorem sum_bscWordProb_eq_one (n : ℕ) (ε : ℝ) :
    ∑ x : Fin n → ZMod 2, bscWordProb n ε x = 1 := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
      hammingNorm x ∈ Finset.range (n + 1) := fun x _ ↦
    Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  simp_rw [sum_filter_hammingNorm_bscWordProb, sum_bscShellProb_eq_one]

/-- Every BSC upper-tail probability `bscTailProb n ε k` is at most `1` when `0 ≤ ε ≤ 1`. -/
theorem bscTailProb_le_one {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) :
    bscTailProb n ε k ≤ 1 := by
  rw [bscTailProb_def, ← sum_bscShellProb_eq_one n ε]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_)
    fun h _ _ ↦ bscShellProb_nonneg hε0 hε1 h
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hh).2)

end BSCProbabilities

/-! ### Undetected error event and probability for binary linear codes -/

section UndetectedError

/-- The **undetected error event**
$\mathcal{E}_{\mathrm{ud}}(C, t) = \{x \in (\mathbb{Z}/2\mathbb{Z})^n :
\exists c \in C \setminus \{0\},\; d_{\mathrm{H}}(x, c) \le t\}$
for bounded-distance decoding of radius `t` on a binary linear code `C`. -/
noncomputable def undetectedErrorEvent {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (t : ℕ) : Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun x ↦ ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c ≤ t

/-- Definitional expansion of `InformationTheory.undetectedErrorEvent`. -/
theorem undetectedErrorEvent_def {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (t : ℕ) :
    undetectedErrorEvent C t = by
      classical
      exact Finset.univ.filter fun x ↦ ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c ≤ t :=
  rfl

/-- Membership characterization of `undetectedErrorEvent C t`. -/
@[simp, grind =]
theorem mem_undetectedErrorEvent_iff {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (t : ℕ) (x : Fin n → ZMod 2) :
    x ∈ undetectedErrorEvent C t ↔ ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c ≤ t := by
  rw [undetectedErrorEvent_def]
  simp

/-- The **undetected error probability**
$P_{\mathrm{ud}}(C, t, \varepsilon) = \sum_{x \in \mathcal{E}_{\mathrm{ud}}(C, t)}
P_{\mathrm{BSC}}(n, \varepsilon; x)$ for a binary linear code `C` at decoding radius `t` and BSC
crossover probability `ε`. -/
noncomputable def undetectedErrorProb {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (t : ℕ) (ε : ℝ) : ℝ :=
  ∑ x ∈ undetectedErrorEvent C t, bscWordProb n ε x

/-- Definitional expansion of `InformationTheory.undetectedErrorProb`. -/
theorem undetectedErrorProb_def {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (t : ℕ) (ε : ℝ) :
    undetectedErrorProb C t ε = ∑ x ∈ undetectedErrorEvent C t, bscWordProb n ε x :=
  rfl

/-- The undetected error probability of the zero code `⊥` vanishes identically. -/
@[simp, grind =]
theorem undetectedErrorProb_bot (n t : ℕ) (ε : ℝ) :
    undetectedErrorProb (⊥ : TauCeti.LinearCode (ZMod 2) (Fin n)) t ε = 0 := by
  have hempty : undetectedErrorEvent (⊥ : TauCeti.LinearCode (ZMod 2) (Fin n)) t = ∅ := by
    ext x
    simp
  simp [undetectedErrorProb_def, hempty]

/-- Nonnegativity of `undetectedErrorProb C t ε` when `0 ≤ ε ≤ 1`. -/
theorem undetectedErrorProb_nonneg {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (t : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ undetectedErrorProb C t ε := by
  rw [undetectedErrorProb_def]
  exact Finset.sum_nonneg fun x _ ↦ bscWordProb_nonneg hε0 hε1 x

/-- **Disjoint-ball undetected error decomposition**: when `2 * t + 1 ≤ C.hammingMinDist`,
the radius-`t` Hamming balls centered at nonzero codewords of `C` are pairwise disjoint, so
`undetectedErrorProb C t ε` equals the double sum over `c ∈ C \ {0}` and `d_H(x, c) ≤ t`. -/
theorem undetectedErrorProb_eq_sum_balls {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) {t : ℕ}
    (ht : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist) (ε : ℝ) :
    undetectedErrorProb C t ε =
      ∑ c ∈ (by classical exact Finset.univ.filter (fun c ↦ c ∈ C ∧ c ≠ 0)),
        ∑ x ∈ Finset.univ.filter (fun x ↦ hammingDist x c ≤ t), bscWordProb n ε x := by
  classical
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun c ↦ c ∈ C ∧ c ≠ 0)
  have hS_eq :
      (by classical exact Finset.univ.filter (fun c ↦ c ∈ C ∧ c ≠ 0)) = S := by
    ext c
    simp [S]
  rw [hS_eq]
  let B : (Fin n → ZMod 2) → Finset (Fin n → ZMod 2) :=
    fun c ↦ Finset.univ.filter (fun x ↦ hammingDist x c ≤ t)
  have hB_eq : ∀ c, B c = TauCeti.hammingBall c t := fun c ↦ by
    ext x
    rw [Finset.mem_filter, TauCeti.mem_hammingBall, hammingDist_comm]
    simp
  have hevent : undetectedErrorEvent C t = S.biUnion B := by
    ext x
    rw [mem_undetectedErrorEvent_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hc0, hxc⟩
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hc0⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxc⟩⟩
    · rintro ⟨c, hcS, hxB⟩
      obtain ⟨-, hc, hc0⟩ := Finset.mem_filter.mp hcS
      exact ⟨c, hc, hc0, (Finset.mem_filter.mp hxB).2⟩
  have hdisj : (S : Set (Fin n → ZMod 2)).PairwiseDisjoint B := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hc₁' : c₁ ∈ C := ((Finset.mem_filter.mp hc₁).2).1
    have hc₂' : c₂ ∈ C := ((Finset.mem_filter.mp hc₂).2).1
    have hC_nontriv : (C : Set (Fin n → ZMod 2)).Nontrivial := ⟨c₁, hc₁', c₂, hc₂', hne⟩
    have hball_disj :=
      (TauCeti.two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hC_nontriv t).mp
        ht hc₁' hc₂' hne
    change Disjoint (B c₁) (B c₂)
    rw [hB_eq c₁, hB_eq c₂]
    exact hball_disj
  rw [undetectedErrorProb_def, hevent, Finset.sum_biUnion hdisj]

/-- **Disjoint-ball undetected error decomposition (`TauCeti.hammingBall` form)**: when
`2 * t + 1 ≤ C.hammingMinDist`, `undetectedErrorProb C t ε` equals the double sum of
`bscWordProb n ε x` over nonzero codewords `c ∈ C` and `x ∈ TauCeti.hammingBall c t`. -/
theorem undetectedErrorProb_eq_sum_hammingBall {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) {t : ℕ}
    (ht : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist) (ε : ℝ) :
    undetectedErrorProb C t ε =
      ∑ c ∈ (by classical exact Finset.univ.filter (fun c ↦ c ∈ C ∧ c ≠ 0)),
        ∑ x ∈ TauCeti.hammingBall c t, bscWordProb n ε x := by
  rw [undetectedErrorProb_eq_sum_balls C ht ε]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  rw [Finset.mem_filter, TauCeti.mem_hammingBall, hammingDist_comm]
  simp

/-- **Tail upper bound on undetected error probability**: whenever `2 * t + 1 ≤ C.hammingMinDist`
and `0 ≤ ε ≤ 1`, every undetected error vector has Hamming weight at least `t + 1`, yielding
`undetectedErrorProb C t ε ≤ bscTailProb n ε (t + 1)`. -/
theorem undetectedErrorProb_le_bscTailProb {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) {t : ℕ}
    (ht : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    undetectedErrorProb C t ε ≤ bscTailProb n ε (t + 1) := by
  let tailSet : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ t + 1 ≤ hammingNorm x)
  have hsub : undetectedErrorEvent C t ⊆ tailSet := by
    intro x hx
    obtain ⟨c, hc, hc0, hxc⟩ := (mem_undetectedErrorEvent_iff C t x).mp hx
    have hmin_c : 2 * t + 1 ≤ hammingNorm c :=
      ht.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0)
    have htri : hammingNorm c ≤ hammingDist x c + hammingNorm x := by
      simpa only [hammingDist_zero_right] using hammingDist_triangle_left c 0 x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
  have hle_tailSet : undetectedErrorProb C t ε ≤ ∑ x ∈ tailSet, bscWordProb n ε x := by
    rw [undetectedErrorProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ bscWordProb_nonneg hε0 hε1 x
  have hmaps : ∀ x ∈ tailSet, hammingNorm x ∈ Finset.Icc (t + 1) n := fun x hx ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2,
      hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin n)⟩
  have htail_eq : ∑ x ∈ tailSet, bscWordProb n ε x = bscTailProb n ε (t + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, bscTailProb_def]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hfilter_eq :
        tailSet.filter (fun x ↦ hammingNorm x = w) =
          Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ hammingNorm x = w) := by
      ext x
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_Icc.mp hw).1, h⟩⟩
    rw [hfilter_eq, sum_filter_hammingNorm_bscWordProb]
  exact hle_tailSet.trans_eq htail_eq

end UndetectedError

/-! ### Base-2 binary entropy, base-2 binary KL divergence, and Bregman identity -/

section Base2EntropyAndKL

/-- The **base-2 binary entropy function** $H_2(p) = \frac{1}{\ln 2} H(p) = -p \log_2 p -
(1 - p)\log_2(1 - p)$ for `p : ℝ`. -/
noncomputable def binEntropy2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definitional expansion of `InformationTheory.binEntropy2`. -/
theorem binEntropy2_def (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 :=
  rfl

/-- Evaluation of `binEntropy2` at `p = 0`. -/
@[simp, grind =]
theorem binEntropy2_zero : binEntropy2 0 = 0 := by
  simp [binEntropy2_def]

/-- Evaluation of `binEntropy2` at `p = 1`. -/
@[simp, grind =]
theorem binEntropy2_one : binEntropy2 1 = 0 := by
  simp [binEntropy2_def]

/-- Evaluation of `binEntropy2` at `p = 1 / 2`. -/
@[simp, grind =]
theorem binEntropy2_two_inv : binEntropy2 2⁻¹ = 1 := by
  rw [binEntropy2_def, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

/-- Complement symmetry `binEntropy2 (1 - p) = binEntropy2 p`. -/
@[simp, grind =]
theorem binEntropy2_one_sub (p : ℝ) : binEntropy2 (1 - p) = binEntropy2 p := by
  simp [binEntropy2_def]

/-- Explicit base-2 logarithm formula for `binEntropy2`:
`binEntropy2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)`. -/
theorem binEntropy2_eq_logb (p : ℝ) :
    binEntropy2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

/-- Derivative of `binEntropy2` at any `p ≠ 0, 1`:
`HasDerivAt binEntropy2 (Real.logb 2 ((1 - p) / p)) p`. -/
theorem hasDerivAt_binEntropy2 {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt binEntropy2 (Real.logb 2 ((1 - p) / p)) p := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hderiv : HasDerivAt binEntropy2 ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
    convert (Real.hasDerivAt_binEntropy hp0 hp1).div_const (Real.log 2) using 1
    rfl
  rwa [← Real.log_div h1p hp0, ← Real.logb] at hderiv

/-- The **base-2 binary Kullback--Leibler divergence**
$D_2(p \,\Vert\, q) = \frac{1}{\ln 2} D_{\mathrm{KL}}(p \,\Vert\, q) =
p \log_2\frac{p}{q} + (1 - p)\log_2\frac{1 - p}{1 - q}$ for `p, q : ℝ`. -/
noncomputable def binKL2 (p q : ℝ) : ℝ :=
  binaryKLDiv p q / Real.log 2

/-- Definitional expansion of `InformationTheory.binKL2`. -/
theorem binKL2_def (p q : ℝ) : binKL2 p q = binaryKLDiv p q / Real.log 2 :=
  rfl

/-- Diagonal vanishing `binKL2 q q = 0` for all `q : ℝ`. -/
@[simp, grind =]
theorem binKL2_self (q : ℝ) : binKL2 q q = 0 := by
  simp [binKL2_def]

/-- Evaluation of `binKL2` at `p = 0`. -/
@[simp, grind =]
theorem binKL2_zero_left (q : ℝ) : binKL2 0 q = -Real.logb 2 (1 - q) := by
  simp [binKL2_def, Real.logb, neg_div]

/-- Evaluation of `binKL2` at `p = 1`. -/
@[simp, grind =]
theorem binKL2_one_left (q : ℝ) : binKL2 1 q = -Real.logb 2 q := by
  simp [binKL2_def, Real.logb, neg_div]

/-- Complement symmetry `binKL2 (1 - p) (1 - q) = binKL2 p q`. -/
theorem binKL2_one_sub (p q : ℝ) : binKL2 (1 - p) (1 - q) = binKL2 p q := by
  simp [binKL2_def, binaryKLDiv_one_sub]

/-- Explicit base-2 logarithm formula for `binKL2`:
`binKL2 p q = p * Real.logb 2 (p / q) + (1 - p) * Real.logb 2 ((1 - p) / (1 - q))`. -/
theorem binKL2_eq_logb (p q : ℝ) :
    binKL2 p q = p * Real.logb 2 (p / q) + (1 - p) * Real.logb 2 ((1 - p) / (1 - q)) := by
  rw [binKL2_def, binaryKLDiv_def, Real.logb, Real.logb]
  ring

private lemma mul_log_div_eq_sub_aux {x y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_div hx hy]
    ring

/-- **Bregman divergence representation of `binKL2`**: for all `p : ℝ` and `q ≠ 0, 1`,
`binKL2 p q = binEntropy2 q + (p - q) * Real.logb 2 ((1 - q) / q) - binEntropy2 p`. -/
theorem binKL2_eq_bregman (p : ℝ) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    binKL2 p q = binEntropy2 q + (p - q) * Real.logb 2 ((1 - q) / q) - binEntropy2 p := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rw [binKL2_def, binaryKLDiv_def, mul_log_div_eq_sub_aux hq0, mul_log_div_eq_sub_aux h1q,
    binEntropy2_def, binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.log_div h1q hq0]
  ring

/-- Nonnegativity of `binKL2 p q` for `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`. -/
theorem binKL2_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ binKL2 p q :=
  div_nonneg (binaryKLDiv_nonneg hp hq) (Real.log_pos (by norm_num)).le

/-- Equality characterization for `binKL2`: on `p ∈ Set.Icc 0 1` and `q ∈ Set.Ioo 0 1`,
`binKL2 p q = 0` if and only if `p = q`. -/
theorem binKL2_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    binKL2 p q = 0 ↔ p = q := by
  rw [binKL2_def, div_eq_zero_iff, or_iff_left (Real.log_pos (by norm_num)).ne',
    binaryKLDiv_eq_zero_iff hp hq]

private lemma continuous_binKL2_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Continuous (fun p ↦ binKL2 p q) := by
  have hfun : (fun p ↦ binKL2 p q) =
      fun p ↦ binEntropy2 q + (p - q) * Real.logb 2 ((1 - q) / q) - binEntropy2 p :=
    funext fun p ↦ binKL2_eq_bregman p hq0.ne' hq1.ne
  rw [hfun]
  unfold binEntropy2
  fun_prop

private lemma hasDerivAt_binKL2_left {p q : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    HasDerivAt (fun x ↦ binKL2 x q)
      (Real.logb 2 ((1 - q) / q) - Real.logb 2 ((1 - p) / p)) p := by
  have hfun : (fun x ↦ binKL2 x q) =
      fun x ↦ binEntropy2 q + (x - q) * Real.logb 2 ((1 - q) / q) - binEntropy2 x :=
    funext fun x ↦ binKL2_eq_bregman x hq0 hq1
  rw [hfun]
  have hlin : HasDerivAt (fun x ↦ binEntropy2 q + (x - q) * Real.logb 2 ((1 - q) / q))
      (Real.logb 2 ((1 - q) / q)) p := by
    simpa using ((hasDerivAt_id p).sub_const q).mul_const (Real.logb 2 ((1 - q) / q))
  convert hlin.sub (hasDerivAt_binEntropy2 hp0 hp1) using 1

/-- Strict monotonicity of `p ↦ binKL2 p q` on `[q, 1)` when `0 < q < 1`. -/
theorem binKL2_strictMonoOn_right {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (fun p ↦ binKL2 p q) (Set.Ico q 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico q 1)
    (continuous_binKL2_left hq0 hq1).continuousOn fun p hp ↦ ?_
  rw [interior_Ico] at hp
  have hp0 : 0 < p := hq0.trans hp.1
  have hp1 : p < 1 := hp.2
  rw [(hasDerivAt_binKL2_left hp0.ne' hp1.ne hq0.ne' hq1.ne).deriv, Real.logb, Real.logb,
    ← sub_div]
  refine div_pos (sub_pos.mpr (Real.log_lt_log (div_pos (sub_pos.mpr hp1) hp0) ?_))
    (Real.log_pos (by norm_num))
  rw [div_lt_div_iff₀ hp0 hq0]
  nlinarith [hp.1]

/-- Strict antitonicity of `p ↦ binKL2 p q` on `(0, q]` when `0 < q < 1`. -/
theorem binKL2_strictAntiOn_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (fun p ↦ binKL2 p q) (Set.Ioc 0 q) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 q)
    (continuous_binKL2_left hq0 hq1).continuousOn fun p hp ↦ ?_
  rw [interior_Ioc] at hp
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2.trans hq1
  rw [(hasDerivAt_binKL2_left hp0.ne' hp1.ne hq0.ne' hq1.ne).deriv, Real.logb, Real.logb,
    ← sub_div]
  refine div_neg_of_neg_of_pos
    (sub_neg.mpr (Real.log_lt_log (div_pos (sub_pos.mpr hq1) hq0) ?_))
    (Real.log_pos (by norm_num))
  rw [div_lt_div_iff₀ hq0 hp0]
  nlinarith [hp.2]

end Base2EntropyAndKL

/-! ### Chernoff--Sanov binomial tail bound -/

section ChernoffSanov

/-- Exponential identity expressing `2 ^ (-n * binKL2 p ε)` in likelihood-ratio product form for
`0 < p < 1` and `0 < ε < 1`. -/
theorem two_pow_neg_mul_binKL2_eq {n : ℕ} {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ (-(n : ℝ) * binKL2 p ε) =
      (ε / p) ^ ((n : ℝ) * p) * ((1 - ε) / (1 - p)) ^ ((n : ℝ) * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (div_pos hε0 hp0),
    Real.rpow_def_of_pos (div_pos h1ε h1p), ← Real.exp_add]
  congr 1
  have harg : -(n : ℝ) * binKL2 p ε = (-(n : ℝ) * binaryKLDiv p ε) / Real.log 2 := by
    rw [binKL2_def]
    ring
  rw [harg, mul_div_cancel₀ _ hlog2, binaryKLDiv_def,
    show p / ε = (ε / p)⁻¹ by rw [inv_div],
    show (1 - p) / (1 - ε) = ((1 - ε) / (1 - p))⁻¹ by rw [inv_div],
    Real.log_inv, Real.log_inv]
  ring

/-- **Chernoff--Sanov binomial upper-tail inequality**: for all `n, k : ℕ` and
`0 < ε ≤ p < 1` with `(n : ℝ) * p ≤ (k : ℝ)`,
`bscTailProb n ε k ≤ (2 : ℝ) ^ (-(n : ℝ) * binKL2 p ε)`. -/
theorem bscTailProb_le_two_pow_neg_mul_binKL2 {n k : ℕ} {p ε : ℝ}
    (hε0 : 0 < ε) (hεp : ε ≤ p) (hp1 : p < 1) (hnk : (n : ℝ) * p ≤ (k : ℝ)) :
    bscTailProb n ε k ≤ (2 : ℝ) ^ (-(n : ℝ) * binKL2 p ε) := by
  have hp0 : 0 < p := hε0.trans_le hεp
  have hε1 : ε < 1 := hεp.trans_lt hp1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let α : ℝ := (p * (1 - ε)) / (ε * (1 - p))
  have hα_pos : 0 < α := div_pos (mul_pos hp0 h1ε) (mul_pos hε0 h1p)
  have hα_one : 1 ≤ α := by
    rw [one_le_div (mul_pos hε0 h1p)]
    nlinarith
  have hterm : ∀ h ∈ Finset.Icc k n,
      bscShellProb n ε h ≤
        α ^ (-(n : ℝ) * p) * ((n.choose h : ℝ) * (ε * α) ^ h * (1 - ε) ^ (n - h)) := by
    intro h hh
    have hkh : (k : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hh).1
    have hexp_nn : 0 ≤ (h : ℝ) - (n : ℝ) * p := sub_nonneg.mpr (hnk.trans hkh)
    have h1_le : 1 ≤ α ^ (-(n : ℝ) * p) * α ^ h := by
      rw [← Real.rpow_natCast α h, ← Real.rpow_add hα_pos,
        show -(n : ℝ) * p + (h : ℝ) = (h : ℝ) - (n : ℝ) * p by ring]
      exact Real.one_le_rpow hα_one hexp_nn
    have hshell_nn : 0 ≤ bscShellProb n ε h := bscShellProb_nonneg hε0.le hε1.le h
    calc
      bscShellProb n ε h
          = bscShellProb n ε h * 1 := (mul_one _).symm
      _ ≤ bscShellProb n ε h * (α ^ (-(n : ℝ) * p) * α ^ h) :=
          mul_le_mul_of_nonneg_left h1_le hshell_nn
      _ = α ^ (-(n : ℝ) * p) * ((n.choose h : ℝ) * (ε * α) ^ h * (1 - ε) ^ (n - h)) := by
          rw [bscShellProb_def, mul_pow]
          ring
  have hsum_le :
      bscTailProb n ε k ≤
        α ^ (-(n : ℝ) * p) *
          ∑ h ∈ Finset.range (n + 1),
            (n.choose h : ℝ) * (ε * α) ^ h * (1 - ε) ^ (n - h) := by
    calc
      bscTailProb n ε k
          = ∑ h ∈ Finset.Icc k n, bscShellProb n ε h := bscTailProb_def n ε k
      _ ≤ ∑ h ∈ Finset.Icc k n,
            α ^ (-(n : ℝ) * p) * ((n.choose h : ℝ) * (ε * α) ^ h * (1 - ε) ^ (n - h)) :=
          Finset.sum_le_sum hterm
      _ = α ^ (-(n : ℝ) * p) *
            ∑ h ∈ Finset.Icc k n,
              (n.choose h : ℝ) * (ε * α) ^ h * (1 - ε) ^ (n - h) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ α ^ (-(n : ℝ) * p) *
            ∑ h ∈ Finset.range (n + 1),
              (n.choose h : ℝ) * (ε * α) ^ h * (1 - ε) ^ (n - h) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun h hh ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hh).2))
              fun h _ _ ↦ by positivity)
            (Real.rpow_nonneg hα_pos.le _)
  have hbinom :
      (∑ h ∈ Finset.range (n + 1), (n.choose h : ℝ) * (ε * α) ^ h * (1 - ε) ^ (n - h)) =
        ((1 - ε) / (1 - p)) ^ n := by
    have hpow := add_pow (ε * α) (1 - ε) n
    have hbase : ε * α + (1 - ε) = (1 - ε) / (1 - p) := by
      dsimp [α]
      field_simp [hε0.ne', h1p.ne']
      ring
    rw [hbase] at hpow
    rw [hpow]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  rw [hbinom] at hsum_le
  have hrhs_eq :
      α ^ (-(n : ℝ) * p) * ((1 - ε) / (1 - p)) ^ n = (2 : ℝ) ^ (-(n : ℝ) * binKL2 p ε) := by
    rw [two_pow_neg_mul_binKL2_eq hp0 hp1 hε0 hε1]
    have hα_inv : α⁻¹ = (ε / p) * ((1 - p) / (1 - ε)) := by
      dsimp [α]
      field_simp [hp0.ne', hε0.ne', h1p.ne', h1ε.ne']
    rw [show -(n : ℝ) * p = -((n : ℝ) * p) by ring,
      Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le, hα_inv,
      Real.mul_rpow (div_nonneg hε0.le hp0.le) (div_nonneg h1p.le h1ε.le),
      ← Real.rpow_natCast ((1 - ε) / (1 - p)) n,
      show (1 - p) / (1 - ε) = ((1 - ε) / (1 - p))⁻¹ by rw [inv_div],
      Real.inv_rpow (div_nonneg h1ε.le h1p.le), ← Real.rpow_neg (div_nonneg h1ε.le h1p.le),
      mul_assoc, ← Real.rpow_add (div_pos h1ε h1p)]
    congr 2
    ring
  exact hsum_le.trans_eq hrhs_eq

end ChernoffSanov

/-! ### Active `[Nontrivial]` witnesses on binary codes of length `3` -/

section Witnesses

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact undetected error probability of the binary length-`3` repetition code
`TauCeti.repetitionCode (ZMod 2) (Fin 3)` at decoding radius `t = 1`, equal to
`3 * ε ^ 2 * (1 - ε) + ε ^ 3`. -/
theorem undetectedErrorProb_repetitionCode_fin_three (ε : ℝ) :
    undetectedErrorProb (TauCeti.repetitionCode (ZMod 2) (Fin 3)) 1 ε =
      3 * ε ^ 2 * (1 - ε) + ε ^ 3 := by
  let C := TauCeti.repetitionCode (ZMod 2) (Fin 3)
  let c₁ : Fin 3 → ZMod 2 := Function.const (Fin 3) 1
  have hc₁_mem : c₁ ∈ C := (TauCeti.mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by simpa [c₁] using congr_fun h 0
  have hcode_eq : ∀ c : Fin 3 → ZMod 2, (c ∈ C ∧ c ≠ 0) ↔ c = c₁ := fun c ↦ by
    refine ⟨?_, fun h ↦ h ▸ ⟨hc₁_mem, hc₁_ne⟩⟩
    rintro ⟨hc, hc0⟩
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 2) (Fin 3)).mp hc
    rcases zmod_two_cases a with rfl | rfl
    · exact absurd rfl hc0
    · rfl
  have hwt_add : ∀ x : Fin 3 → ZMod 2, hammingNorm x + hammingDist x c₁ = 3 := fun x ↦ by
    rw [hammingNorm, hammingDist, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    have hcoord : ∀ i : Fin 3,
        (if x i ≠ 0 then 1 else 0) + (if x i ≠ c₁ i then 1 else 0) = 1 := fun i ↦ by
      rcases zmod_two_cases (x i) with h | h <;> simp [c₁, h]
    simp_rw [hcoord]
    simp
  have hevent :
      undetectedErrorEvent C 1 =
        Finset.univ.filter (fun x : Fin 3 → ZMod 2 ↦ 2 ≤ hammingNorm x) := by
    ext x
    rw [mem_undetectedErrorEvent_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hadd := hwt_add x
    constructor
    · rintro ⟨c, hc, hc0, hxc⟩
      obtain rfl := (hcode_eq c).mp ⟨hc, hc0⟩
      omega
    · intro hx2
      exact ⟨c₁, hc₁_mem, hc₁_ne, by omega⟩
  have hmaps2 :
      ∀ x ∈ Finset.univ.filter (fun x : Fin 3 → ZMod 2 ↦ 2 ≤ hammingNorm x),
        hammingNorm x ∈ Finset.Icc 2 3 := fun x hx ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2,
      hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin 3)⟩
  rw [undetectedErrorProb_def, hevent, ← Finset.sum_fiberwise_of_maps_to hmaps2]
  have htail :
      (∑ w ∈ Finset.Icc 2 3,
        ∑ x ∈ (Finset.univ.filter (fun x : Fin 3 → ZMod 2 ↦ 2 ≤ hammingNorm x)).filter
          (fun x ↦ hammingNorm x = w), bscWordProb 3 ε x) =
        bscTailProb 3 ε 2 := by
    rw [bscTailProb_def]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hfilt :
        (Finset.univ.filter (fun x : Fin 3 → ZMod 2 ↦ 2 ≤ hammingNorm x)).filter
          (fun x ↦ hammingNorm x = w) =
          Finset.univ.filter (fun x : Fin 3 → ZMod 2 ↦ hammingNorm x = w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_Icc.mp hw).1, h⟩⟩
    rw [hfilt, sum_filter_hammingNorm_bscWordProb]
  rw [htail, bscTailProb_def, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide), bscShellProb_def, bscShellProb_def]
  norm_num

/-- **Positive `[Nontrivial]` witness on `TauCeti.repetitionCode (ZMod 2) (Fin 3)` at `t = 1`**:
the binary triple-repetition code `C` is nontrivial with minimum distance `3 ≥ 2 * 1 + 1`, attains
equality `undetectedErrorProb C 1 (1 / 3) = bscTailProb 3 (1 / 3) 2 = 7 / 27`, and strictly
satisfies the Chernoff--Sanov bound
`7 / 27 < 1 / 2 = (2 : ℝ) ^ (-(3 : ℝ) * binKL2 (2 / 3) (1 / 3))`. -/
theorem exists_repetitionCode_fin_three_undetectedError_witness :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    (C : Set (Fin 3 → ZMod 2)).Nontrivial ∧
      2 * 1 + 1 ≤ (C : Set (Fin 3 → ZMod 2)).hammingMinDist ∧
      undetectedErrorProb C 1 (1 / 3) = 7 / 27 ∧
      bscTailProb 3 (1 / 3) 2 = 7 / 27 ∧
      binKL2 (2 / 3) (1 / 3) = 1 / 3 ∧
      (2 : ℝ) ^ (-(3 : ℝ) * binKL2 (2 / 3) (1 / 3)) = 1 / 2 ∧
      undetectedErrorProb C 1 (1 / 3) ≤ bscTailProb 3 (1 / 3) 2 ∧
      bscTailProb 3 (1 / 3) 2 < (2 : ℝ) ^ (-(3 : ℝ) * binKL2 (2 / 3) (1 / 3)) := by
  dsimp only
  let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
  have hC_nontriv : (C : Set (Fin 3 → ZMod 2)).Nontrivial :=
    ⟨0, C.zero_mem, Function.const (Fin 3) 1,
      (TauCeti.mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩,
      fun h ↦ by simpa using congr_fun h 0⟩
  have hmin : 2 * 1 + 1 ≤ (C : Set (Fin 3 → ZMod 2)).hammingMinDist := by
    simp [C, TauCeti.hammingMinDist_repetitionCode]
  have hud : undetectedErrorProb C 1 (1 / 3) = 7 / 27 := by
    rw [undetectedErrorProb_repetitionCode_fin_three]
    norm_num
  have htail : bscTailProb 3 (1 / 3) 2 = 7 / 27 := by
    rw [bscTailProb_def, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.sum_pair (by decide), bscShellProb_def, bscShellProb_def]
    norm_num
  have hkl : binKL2 (2 / 3) (1 / 3) = 1 / 3 := by
    rw [binKL2_eq_logb]
    have hdiv1 : (2 / 3 : ℝ) / (1 / 3 : ℝ) = 2 := by norm_num
    have hdiv2 : (1 - (2 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2⁻¹ := by norm_num
    rw [hdiv1, hdiv2, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    ring
  have hpow : (2 : ℝ) ^ (-(3 : ℝ) * binKL2 (2 / 3) (1 / 3)) = 1 / 2 := by
    rw [hkl]
    norm_num
  refine ⟨hC_nontriv, hmin, hud, htail, hkl, hpow, ?_, ?_⟩
  · rw [hud, htail]
  · rw [htail, hpow]
    norm_num

/-- **Hypothesis-sharpness witness on `TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)` at `t = 1`**:
for the binary length-`3` single-parity-check code `C'`, `C'` is nontrivial with minimum distance
`2 < 2 * 1 + 1`, and at `ε = 1 / 3` its undetected error probability equals
`19 / 27 > 7 / 27 = bscTailProb 3 (1 / 3) 2`, showing that `2 * t + 1 ≤ C.hammingMinDist` cannot
be omitted from `undetectedErrorProb_le_bscTailProb`. -/
theorem exists_singleParityCheckCode_fin_three_sharpness_witness :
    let C' : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
    (C' : Set (Fin 3 → ZMod 2)).Nontrivial ∧
      (C' : Set (Fin 3 → ZMod 2)).hammingMinDist < 2 * 1 + 1 ∧
      undetectedErrorProb C' 1 (1 / 3) = 19 / 27 ∧
      bscTailProb 3 (1 / 3) 2 < undetectedErrorProb C' 1 (1 / 3) := by
  dsimp only
  let C' : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
  let c011 : Fin 3 → ZMod 2 := ![0, 1, 1]
  have hc011_mem : c011 ∈ C' := by
    rw [TauCeti.mem_singleParityCheckCode]
    decide
  have hc011_ne : c011 ≠ 0 := by decide
  have hC'_nontriv : (C' : Set (Fin 3 → ZMod 2)).Nontrivial :=
    ⟨0, C'.zero_mem, c011, hc011_mem, hc011_ne.symm⟩
  have hmin_lt : (C' : Set (Fin 3 → ZMod 2)).hammingMinDist < 2 * 1 + 1 := by
    have hle : (C' : Set (Fin 3 → ZMod 2)).hammingMinDist ≤ hammingNorm c011 :=
      Set.hammingMinDist_le_hammingNorm C'.zero_mem hc011_mem hc011_ne
    have hnorm : hammingNorm c011 = 2 := by decide
    omega
  have hevent : undetectedErrorEvent C' 1 = Finset.univ.erase 0 := by
    ext x
    rw [mem_undetectedErrorEvent_iff, Finset.mem_erase, and_iff_left (Finset.mem_univ x)]
    constructor
    · rintro ⟨c, hc, hc0, hxc⟩ rfl
      rw [hammingDist_zero_left] at hxc
      have hsum : ∑ i : Fin 3, c i = 0 := (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin 3)).mp hc
      have hc_eq : c = ![c 0, c 1, c 2] := by
        ext i
        fin_cases i <;> rfl
      rcases zmod_two_cases (c 0) with h0 | h0 <;>
        rcases zmod_two_cases (c 1) with h1 | h1 <;>
        rcases zmod_two_cases (c 2) with h2 | h2
      · apply hc0
        rw [hc_eq, h0, h1, h2]
        decide
      · rw [hc_eq, h0, h1, h2] at hsum
        exact absurd hsum (by decide)
      · rw [hc_eq, h0, h1, h2] at hsum
        exact absurd hsum (by decide)
      · rw [hc_eq, h0, h1, h2] at hxc
        exact absurd hxc (by decide)
      · rw [hc_eq, h0, h1, h2] at hsum
        exact absurd hsum (by decide)
      · rw [hc_eq, h0, h1, h2] at hxc
        exact absurd hxc (by decide)
      · rw [hc_eq, h0, h1, h2] at hxc
        exact absurd hxc (by decide)
      · rw [hc_eq, h0, h1, h2] at hsum
        exact absurd hsum (by decide)
    · intro hx0
      have hx_eq : x = ![x 0, x 1, x 2] := by
        ext i
        fin_cases i <;> rfl
      rcases zmod_two_cases (x 0) with h0 | h0 <;>
        rcases zmod_two_cases (x 1) with h1 | h1 <;>
        rcases zmod_two_cases (x 2) with h2 | h2
      · exfalso
        apply hx0
        rw [hx_eq, h0, h1, h2]
        decide
      · exact ⟨![0, 1, 1], by rw [TauCeti.mem_singleParityCheckCode]; decide,
          by decide, by rw [hx_eq, h0, h1, h2]; decide⟩
      · exact ⟨![0, 1, 1], by rw [TauCeti.mem_singleParityCheckCode]; decide,
          by decide, by rw [hx_eq, h0, h1, h2]; decide⟩
      · exact ⟨![0, 1, 1], by rw [TauCeti.mem_singleParityCheckCode]; decide,
          by decide, by rw [hx_eq, h0, h1, h2]; decide⟩
      · exact ⟨![1, 1, 0], by rw [TauCeti.mem_singleParityCheckCode]; decide,
          by decide, by rw [hx_eq, h0, h1, h2]; decide⟩
      · exact ⟨![1, 0, 1], by rw [TauCeti.mem_singleParityCheckCode]; decide,
          by decide, by rw [hx_eq, h0, h1, h2]; decide⟩
      · exact ⟨![1, 1, 0], by rw [TauCeti.mem_singleParityCheckCode]; decide,
          by decide, by rw [hx_eq, h0, h1, h2]; decide⟩
      · exact ⟨![0, 1, 1], by rw [TauCeti.mem_singleParityCheckCode]; decide,
          by decide, by rw [hx_eq, h0, h1, h2]; decide⟩
  have hud : undetectedErrorProb C' 1 (1 / 3) = 19 / 27 := by
    rw [undetectedErrorProb_def, hevent,
      Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3 → ZMod 2)),
      sum_bscWordProb_eq_one, bscWordProb_zero]
    norm_num
  have htail : bscTailProb 3 (1 / 3) 2 = 7 / 27 := by
    rw [bscTailProb_def, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.sum_pair (by decide), bscShellProb_def, bscShellProb_def]
    norm_num
  refine ⟨hC'_nontriv, hmin_lt, hud, ?_⟩
  rw [hud, htail]
  norm_num

end Witnesses

end InformationTheory
