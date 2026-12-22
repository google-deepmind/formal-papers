module

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channel Transformations: Erasure Concatenation, Receiver State, and Binary Asymmetric Channels

Structural channel transformations and closed-form capacity/mutual-information laws on discrete
memoryless channels:

- **Output-erasure concatenation and input-dependent erasures**: `erasureChannel` concatenates a
  discrete channel $W : X \to \mathrm{PMF}\,Y$ with an independent erasure channel of probability
  $\varepsilon \in [0, 1]$, scaling conditional mutual information, information capacity, and
  operational capacities by $1 - \varepsilon$; `inputDepErasureChannel` allows input-dependent
  erasure probabilities $\varepsilon(x) \le \bar{\varepsilon} \le 1$ and satisfies the worst-case
  lower bounds $(1 - \bar{\varepsilon}) I(p, W) \le I(p, W_{\varepsilon(\cdot)})$ and
  $(1 - \bar{\varepsilon}) C(W) \le C(W_{\varepsilon(\cdot)})$.
- **Receiver side information / channel state**: `stateAwareChannel` pairs channel outputs with a
  random state $S \sim p_S$ observed at the receiver, yielding
  $I(p, W_{\mathrm{SI}}) = \sum_{s \in S} p_S(s)\, I(p, W_s)$, whereas `marginalStateChannel`
  averages out the unobserved state and satisfies $I(p, \overline{W}) \le I(p, W_{\mathrm{SI}})$
  and $C(\overline{W}) \le C(W_{\mathrm{SI}})$.
- **Binary asymmetric channels and state-varying BSC mixtures**: binary convolution `bitXorProb`,
  the binary asymmetric channel `binaryAsymmetricChannel`, closed-form mutual information for
  `binaryAsymmetricChannel` and `binarySymmetricChannel`, and the two-step folded-crossover
  inequality `channelMutualInfo_marginalStateChannel_bsc_le` for state-varying binary symmetric
  channels.

## Main declarations

- `InformationTheory.erasureChannel`, `InformationTheory.erasureChannel_apply_some`,
  `InformationTheory.erasureChannel_apply_none`,
  `InformationTheory.channelOutputPMF_erasureChannel`,
  `InformationTheory.pmfShannonEntropyReal_erasureChannel_apply`,
  `InformationTheory.channelMutualInfo_erasureChannel`,
  `InformationTheory.infoCapacity_erasureChannel`,
  `InformationTheory.infoCapacity_erasureChannel_lt`,
  `InformationTheory.operationalMaxCapacity_erasureChannel`,
  `InformationTheory.operationalAvgCapacity_erasureChannel`,
  `InformationTheory.infoCapacity_erasureChannel_pure`,
  `InformationTheory.operationalMaxCapacity_erasureChannel_pure`.
- `InformationTheory.inputDepErasureChannel`, `InformationTheory.inputDepErasureChannel_apply_some`,
  `InformationTheory.inputDepErasureChannel_apply_none`,
  `InformationTheory.erasureChannel_eq_inputDepErasureChannel`,
  `InformationTheory.mul_channelMutualInfo_le_inputDepErasureChannel`,
  `InformationTheory.mul_infoCapacity_le_inputDepErasureChannel`.
- `InformationTheory.stateAwareChannel`, `InformationTheory.stateAwareChannel_apply`,
  `InformationTheory.marginalStateChannel`, `InformationTheory.marginalStateChannel_apply_fintype`,
  `InformationTheory.map_fst_stateAwareChannel`,
  `InformationTheory.channelMutualInfo_stateAwareChannel`,
  `InformationTheory.channelMutualInfo_marginalStateChannel_le`,
  `InformationTheory.infoCapacity_marginalStateChannel_le`,
  `InformationTheory.infoCapacity_stateAwareChannel_le`.
- `InformationTheory.bitXorProb`, `InformationTheory.bitXorProb_comm`,
  `InformationTheory.bitXorProb_one_sub_right`, `InformationTheory.bitXorProb_nonneg`,
  `InformationTheory.bitXorProb_le_one`, `InformationTheory.qaryEntropyBase_two_one_sub`,
  `InformationTheory.binaryAsymmetricChannel`, `InformationTheory.binaryAsymmetricChannel_apply`,
  `InformationTheory.toReal_binaryAsymmetricChannel_apply`,
  `InformationTheory.binaryAsymmetricChannel_diag`,
  `InformationTheory.channelMutualInfo_binaryAsymmetricChannel`,
  `InformationTheory.channelMutualInfo_binarySymmetricChannel`,
  `InformationTheory.channelMutualInfo_marginalStateChannel_bsc_le`.

## References

* Sarah Bahanshal, Ahmad Abdel-Qader, Anas Chaaban, *Binary Modelling and Capacity-Approaching
  Coding for the IM/DD Channel*, arXiv:2303.09696 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set

namespace InformationTheory

/-! ### Output-erasure concatenation and input-dependent erasures -/

section ErasureChannel

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma qaryEntropyBase_two_eq_binEntropy_div (x : ℝ) :
    Real.qaryEntropyBase 2 x = Real.binEntropy x / Real.log 2 := by
  rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]

private lemma pmfShannonEntropyReal_bool (q : PMF Bool) :
    pmfShannonEntropyReal q = Real.binEntropy (q false).toReal := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hsum : (q true).toReal + (q false).toReal = 1 := by
    simpa [Fintype.sum_bool] using q.sum_toReal_eq_one
  rw [show 1 - (q false).toReal = (q true).toReal by linarith, add_comm]

private lemma infoCapacity_eq_zero_of_isEmpty {X Y : Type*} [Fintype X] [Fintype Y] [IsEmpty X]
    (W : DiscreteChannel X Y) : infoCapacity W = 0 := by
  have hemp : (Set.range fun p : PMF X ↦ channelMutualInfo p W) = ∅ := by
    ext r; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro p; exact isEmptyElim p.support_nonempty.some
  rw [infoCapacity_def, hemp, Real.sSup_empty]

/-- Post-composition of a discrete channel `W : DiscreteChannel X Y` with an independent erasure
mechanism of erasure probability `ε ∈ [0, 1]`, outputting `some y` with probability `(1 - ε) W(y|x)`
and `none` (erasure symbol) with probability `ε`. -/
def erasureChannel {X Y : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (W : DiscreteChannel X Y) : DiscreteChannel X (Option Y) :=
  fun x ↦ (PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - ε else ε))
    (by simp [← ENNReal.ofReal_add, hε0, sub_nonneg.mpr hε1])).bind
    fun b ↦ if b then (W x).map Option.some else PMF.pure none

/-- Definitional unfolding of `erasureChannel`. -/
lemma erasureChannel_def {X Y : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (W : DiscreteChannel X Y) :
    erasureChannel ε hε0 hε1 W =
      fun x ↦ (PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - ε else ε))
        (by simp [← ENNReal.ofReal_add, hε0, sub_nonneg.mpr hε1])).bind
        fun b ↦ if b then (W x).map Option.some else PMF.pure none := rfl

/-- Evaluating `erasureChannel ε hε0 hε1 W x` at a non-erased symbol `some y`. -/
@[simp, grind =]
theorem erasureChannel_apply_some {X Y : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (W : DiscreteChannel X Y) (x : X) (y : Y) :
    erasureChannel ε hε0 hε1 W x (some y) = ENNReal.ofReal (1 - ε) * W x y := by
  classical
  rw [erasureChannel_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply,
    Option.some_ne_none, mul_zero, add_zero]
  rw [PMF.map_apply, tsum_eq_single y]
  · simp
  · intro y' hy'; simp [hy'.symm]

/-- Evaluating `erasureChannel ε hε0 hε1 W x` at the erasure symbol `none`. -/
@[simp, grind =]
theorem erasureChannel_apply_none {X Y : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (W : DiscreteChannel X Y) (x : X) :
    erasureChannel ε hε0 hε1 W x none = ENNReal.ofReal ε := by
  rw [erasureChannel_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply]

/-- The output law of `erasureChannel ε hε0 hε1 W` under input `p` is the single-row erasure of
`channelOutputPMF p W`. -/
theorem channelOutputPMF_erasureChannel {X Y : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelOutputPMF p (erasureChannel ε hε0 hε1 W) =
      erasureChannel ε hε0 hε1 (fun _ : Unit ↦ channelOutputPMF p W) () := by
  ext o
  cases o with
  | none =>
    simp only [channelOutputPMF_def, PMF.bind_apply, erasureChannel_apply_none,
      ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  | some y =>
    simp only [channelOutputPMF_def, PMF.bind_apply, erasureChannel_apply_some,
      mul_comm (p _), mul_assoc, ENNReal.tsum_mul_left]

private lemma map_isSome_erasureRow {Y : Type*} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (q : PMF Y) :
    (erasureChannel ε hε0 hε1 (fun _ : Unit ↦ q) ()).map Option.isSome =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - ε else ε))
        (by simp [← ENNReal.ofReal_add, hε0, sub_nonneg.mpr hε1]) := by
  rw [erasureChannel_def, PMF.map_bind]
  have hrow : (fun b : Bool ↦
      (if b then q.map Option.some else PMF.pure none).map Option.isSome) = PMF.pure :=
    funext fun b ↦ by
      cases b
      · simp [PMF.pure_map]
      · simp only [↓reduceIte, PMF.map_comp]
        exact q.map_const true
  rw [hrow, PMF.bind_pure]

private lemma pmfShannonEntropyReal_option_isSome {Y : Type*} [Fintype Y]
    (q : PMF (Option Y)) (u : PMF Y)
    (hrow : ∀ y : Y, q (some y) = q.map Option.isSome true * u y) :
    pmfShannonEntropyReal q =
      pmfShannonEntropyReal (q.map Option.isSome) +
        (q.map Option.isSome true).toReal * pmfShannonEntropyReal u := by
  classical
  have hgrp := pmfShannonEntropyReal_grouping q Option.isSome
  have hfalse : ∀ hf : q.map Option.isSome false ≠ 0,
      pmfShannonEntropyReal (q.fiberCond Option.isSome false hf) = 0 := fun hf ↦ by
    have hpure : q.fiberCond Option.isSome false hf = PMF.pure none := by
      ext o
      cases o with
      | some y =>
        rw [PMF.fiberCond_apply, Set.indicator_of_notMem (by simp), zero_mul,
          PMF.pure_apply, ite_eq_right (Option.some_ne_none y)]
      | none =>
        have hnone_eq : q.map Option.isSome false = q none := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_option]; simp
        rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simp), hnone_eq, PMF.pure_apply_self]
        exact ENNReal.mul_inv_cancel (hnone_eq ▸ hf) (q.apply_ne_top none)
    rw [hpure, pmfShannonEntropyReal_pure]
  have htrue : (if ht : q.map Option.isSome true ≠ 0 then
      (q.map Option.isSome true).toReal * pmfShannonEntropyReal (q.fiberCond Option.isSome true ht)
      else 0) = (q.map Option.isSome true).toReal * pmfShannonEntropyReal u := by
    split_ifs with ht
    · have hfib : q.fiberCond Option.isSome true ht = u.map Option.some := by
        ext o
        cases o with
        | none =>
          rw [PMF.fiberCond_apply, Set.indicator_of_notMem (by simp), zero_mul, PMF.map_apply,
            tsum_eq_zero_iff.mpr fun y ↦ by simp]
        | some y =>
          have hmap_some : (u.map Option.some) (some y) = u y := by
            rw [PMF.map_apply, tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
          rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simp), hrow y, hmap_some, mul_comm,
            ← mul_assoc, ENNReal.inv_mul_cancel ht ((q.map Option.isSome).apply_ne_top true),
            one_mul]
      rw [hfib, pmfShannonEntropyReal_map_of_injective u (Option.some_injective Y)]
    · rw [not_not.mp ht, ENNReal.toReal_zero, zero_mul]
  rw [hgrp, Fintype.sum_bool, htrue]
  split_ifs with hf
  · rw [hfalse hf, mul_zero, add_zero, add_comm]
  · rw [add_zero, add_comm]

private lemma pmfShannonEntropyReal_erasureRow {Y : Type*} [Fintype Y] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (q : PMF Y) :
    pmfShannonEntropyReal (erasureChannel ε hε0 hε1 (fun _ : Unit ↦ q) ()) =
      (1 - ε) * pmfShannonEntropyReal q + Real.log 2 * Real.qaryEntropyBase 2 ε := by
  set r : PMF (Option Y) := erasureChannel ε hε0 hε1 (fun _ : Unit ↦ q) ()
  have hmap : r.map Option.isSome =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - ε else ε))
        (by simp [← ENNReal.ofReal_add, hε0, sub_nonneg.mpr hε1]) :=
    map_isSome_erasureRow ε hε0 hε1 q
  have htrue_val : r.map Option.isSome true = ENNReal.ofReal (1 - ε) := by rw [hmap]; simp
  have hfalse_val : r.map Option.isSome false = ENNReal.ofReal ε := by rw [hmap]; simp
  have hrow : ∀ y : Y, r (some y) = r.map Option.isSome true * q y := fun y ↦ by
    dsimp only [r]; rw [erasureChannel_apply_some, htrue_val]
  rw [pmfShannonEntropyReal_option_isSome r q hrow, pmfShannonEntropyReal_bool, hfalse_val,
    ENNReal.toReal_ofReal hε0, qaryEntropyBase_two_eq_binEntropy_div,
    mul_div_cancel₀ _ log_two_pos.ne', htrue_val, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    add_comm]

/-- Conditional output Shannon entropy of `erasureChannel ε hε0 hε1 W` at input `x` decomposes as
$(1 - \varepsilon) H_{\mathbb{R}}(W(\cdot \mid x)) + (\log 2)\, H_2(\varepsilon)$. -/
theorem pmfShannonEntropyReal_erasureChannel_apply {X Y : Type*} [Fintype Y] (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (W : DiscreteChannel X Y) (x : X) :
    pmfShannonEntropyReal (erasureChannel ε hε0 hε1 W x) =
      (1 - ε) * pmfShannonEntropyReal (W x) + Real.log 2 * Real.qaryEntropyBase 2 ε := by
  have heq : erasureChannel ε hε0 hε1 W x =
      erasureChannel ε hε0 hε1 (fun _ : Unit ↦ W x) () := by
    ext o; cases o <;> simp
  rw [heq]
  exact pmfShannonEntropyReal_erasureRow ε hε0 hε1 (W x)

/-- Output-erasure concatenation scales base-$2$ channel mutual information by $1 - \varepsilon$:
$I(p, W_\varepsilon) = (1 - \varepsilon)\, I(p, W)$. -/
theorem channelMutualInfo_erasureChannel {X Y : Type*} [Fintype X] [Fintype Y] (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p (erasureChannel ε hε0 hε1 W) = (1 - ε) * channelMutualInfo p W := by
  have hout : pmfShannonEntropyReal (channelOutputPMF p (erasureChannel ε hε0 hε1 W)) =
      (1 - ε) * pmfShannonEntropyReal (channelOutputPMF p W) +
        Real.log 2 * Real.qaryEntropyBase 2 ε := by
    rw [channelOutputPMF_erasureChannel]
    exact pmfShannonEntropyReal_erasureRow ε hε0 hε1 (channelOutputPMF p W)
  have hcond : (∑ x : X, (p x).toReal * pmfShannonEntropyReal (erasureChannel ε hε0 hε1 W x)) =
      (1 - ε) * (∑ x : X, (p x).toReal * pmfShannonEntropyReal (W x)) +
        Real.log 2 * Real.qaryEntropyBase 2 ε := by
    simp_rw [pmfShannonEntropyReal_erasureChannel_apply, mul_add, Finset.sum_add_distrib,
      ← mul_assoc, mul_comm (p _).toReal (1 - ε), mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  rw [channelMutualInfo_def, channelMutualInfo_def, hout, hcond]
  ring

/-- Output-erasure concatenation scales single-letter information capacity by $1 - \varepsilon$:
$C(W_\varepsilon) = (1 - \varepsilon)\, C(W)$ (including on empty input alphabets where both sides
vanish). -/
theorem infoCapacity_erasureChannel {X Y : Type*} [Fintype X] [Fintype Y] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (W : DiscreteChannel X Y) :
    infoCapacity (erasureChannel ε hε0 hε1 W) = (1 - ε) * infoCapacity W := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [infoCapacity_eq_zero_of_isEmpty]
  · obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty W
    rw [mem_optimalInputSet_iff] at hp₀
    have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
    have hgreat : IsGreatest
        (Set.range fun p : PMF X ↦ channelMutualInfo p (erasureChannel ε hε0 hε1 W))
        ((1 - ε) * infoCapacity W) := by
      refine ⟨⟨p₀, ?_⟩, ?_⟩
      · dsimp only; rw [channelMutualInfo_erasureChannel, hp₀]
      · rintro _ ⟨p, rfl⟩
        dsimp only
        rw [channelMutualInfo_erasureChannel]
        exact mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p W) h1m
    rw [infoCapacity_def, hgreat.csSup_eq]

/-- Strictly positive erasure probability `0 < ε` strictly degrades positive information capacity.
-/
theorem infoCapacity_erasureChannel_lt {X Y : Type*} [Fintype X] [Fintype Y] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (W : DiscreteChannel X Y) (hε_pos : 0 < ε) (hW_pos : 0 < infoCapacity W) :
    infoCapacity (erasureChannel ε hε0 hε1 W) < infoCapacity W := by
  rw [infoCapacity_erasureChannel]
  nlinarith

/-- Output-erasure concatenation scales operational maximum-error capacity by $1 - \varepsilon$:
$C_{\max}(W_\varepsilon) = (1 - \varepsilon)\, C_{\max}(W)$. -/
theorem operationalMaxCapacity_erasureChannel {X Y : Type*} [Finite X] [Nonempty X] [Fintype Y]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (W : DiscreteChannel X Y) :
    operationalMaxCapacity (erasureChannel ε hε0 hε1 W) =
      (1 - ε) * operationalMaxCapacity W := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [operationalMaxCapacity_eq_infoCapacity, operationalMaxCapacity_eq_infoCapacity,
    infoCapacity_erasureChannel]

/-- Output-erasure concatenation scales operational average-error capacity by $1 - \varepsilon$:
$C_{\mathrm{avg}}(W_\varepsilon) = (1 - \varepsilon)\, C_{\mathrm{avg}}(W)$. -/
theorem operationalAvgCapacity_erasureChannel {X Y : Type*} [Finite X] [Nonempty X] [Fintype Y]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (W : DiscreteChannel X Y) :
    operationalAvgCapacity (erasureChannel ε hε0 hε1 W) =
      (1 - ε) * operationalAvgCapacity W := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [operationalAvgCapacity_eq_infoCapacity, operationalAvgCapacity_eq_infoCapacity,
    infoCapacity_erasureChannel]

/-- Information capacity of the binary erasure channel $\mathrm{BEC}(\varepsilon)$ (erasure
concatenation of the noiseless binary channel `PMF.pure`) equals $1 - \varepsilon$. -/
theorem infoCapacity_erasureChannel_pure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    infoCapacity (erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel Bool Bool)) = 1 - ε := by
  have hpure : (PMF.pure : DiscreteChannel Bool Bool) =
      binarySymmetricChannel 0 le_rfl zero_le_one := by
    ext x y
    rw [binarySymmetricChannel_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [PMF.pure_apply, hyx]
  rw [infoCapacity_erasureChannel, hpure, infoCapacity_binarySymmetricChannel,
    Real.qaryEntropyBase_zero, sub_zero, mul_one]

/-- Operational maximum-error capacity of the binary erasure channel $\mathrm{BEC}(\varepsilon)$
equals $1 - \varepsilon$. -/
theorem operationalMaxCapacity_erasureChannel_pure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    operationalMaxCapacity (erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel Bool Bool)) =
      1 - ε := by
  rw [operationalMaxCapacity_eq_infoCapacity, infoCapacity_erasureChannel_pure]

/-- Input-dependent output-erasure channel erasing the output of `W x` with input-dependent
probability `ε x ∈ [0, 1]`. -/
def inputDepErasureChannel {X Y : Type*} (ε : X → ℝ) (hε0 : ∀ x, 0 ≤ ε x)
    (hε1 : ∀ x, ε x ≤ 1) (W : DiscreteChannel X Y) : DiscreteChannel X (Option Y) :=
  fun x ↦ (PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - ε x else ε x))
    (by simp [← ENNReal.ofReal_add, hε0 x, sub_nonneg.mpr (hε1 x)])).bind
    fun b ↦ if b then (W x).map Option.some else PMF.pure none

/-- Definitional unfolding of `inputDepErasureChannel`. -/
lemma inputDepErasureChannel_def {X Y : Type*} (ε : X → ℝ) (hε0 : ∀ x, 0 ≤ ε x)
    (hε1 : ∀ x, ε x ≤ 1) (W : DiscreteChannel X Y) :
    inputDepErasureChannel ε hε0 hε1 W =
      fun x ↦ (PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - ε x else ε x))
        (by simp [← ENNReal.ofReal_add, hε0 x, sub_nonneg.mpr (hε1 x)])).bind
        fun b ↦ if b then (W x).map Option.some else PMF.pure none := rfl

/-- Evaluating `inputDepErasureChannel ε hε0 hε1 W x` at a non-erased symbol `some y`. -/
@[simp, grind =]
theorem inputDepErasureChannel_apply_some {X Y : Type*} (ε : X → ℝ) (hε0 : ∀ x, 0 ≤ ε x)
    (hε1 : ∀ x, ε x ≤ 1) (W : DiscreteChannel X Y) (x : X) (y : Y) :
    inputDepErasureChannel ε hε0 hε1 W x (some y) = ENNReal.ofReal (1 - ε x) * W x y :=
  erasureChannel_apply_some (ε x) (hε0 x) (hε1 x) W x y

/-- Evaluating `inputDepErasureChannel ε hε0 hε1 W x` at the erasure symbol `none`. -/
@[simp, grind =]
theorem inputDepErasureChannel_apply_none {X Y : Type*} (ε : X → ℝ) (hε0 : ∀ x, 0 ≤ ε x)
    (hε1 : ∀ x, ε x ≤ 1) (W : DiscreteChannel X Y) (x : X) :
    inputDepErasureChannel ε hε0 hε1 W x none = ENNReal.ofReal (ε x) :=
  erasureChannel_apply_none (ε x) (hε0 x) (hε1 x) W x

/-- Constant-rate specialization: `erasureChannel ε hε0 hε1 W` coincides with
`inputDepErasureChannel (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) W`. -/
theorem erasureChannel_eq_inputDepErasureChannel {X Y : Type*} (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (W : DiscreteChannel X Y) :
    erasureChannel ε hε0 hε1 W =
      inputDepErasureChannel (fun _ ↦ ε) (fun _ ↦ hε0) (fun _ ↦ hε1) W := rfl

/-- **Input-dependent erasure mutual-information lower bound**: whenever `ε x ≤ ε_bar ≤ 1` for
all `x : X`, $(1 - \bar{\varepsilon})\, I(p, W) \le I(p, W_{\varepsilon(\cdot)})$. -/
theorem mul_channelMutualInfo_le_inputDepErasureChannel {X Y : Type*} [Fintype X] [Fintype Y]
    (ε : X → ℝ) (hε0 : ∀ x, 0 ≤ ε x) (hε1 : ∀ x, ε x ≤ 1) (p : PMF X)
    (W : DiscreteChannel X Y) {ε_bar : ℝ} (hε_le : ∀ x, ε x ≤ ε_bar) (hε_bar1 : ε_bar ≤ 1) :
    (1 - ε_bar) * channelMutualInfo p W ≤
      channelMutualInfo p (inputDepErasureChannel ε hε0 hε1 W) := by
  classical
  set W' : DiscreteChannel X (Option Y) := inputDepErasureChannel ε hε0 hε1 W
  set ε_tilde : ℝ := ∑ x : X, (p x).toReal * ε x
  have hε_tilde_le : ε_tilde ≤ ε_bar := by
    calc ∑ x : X, (p x).toReal * ε x
        ≤ ∑ x : X, (p x).toReal * ε_bar :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hε_le x) ENNReal.toReal_nonneg
      _ = ε_bar := by rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  rcases eq_or_lt_of_le (hε_tilde_le.trans hε_bar1) with h1 | hlt1
  · have hbar1 : ε_bar = 1 := le_antisymm hε_bar1 (h1 ▸ hε_tilde_le)
    rw [hbar1, sub_self, zero_mul]
    exact channelMutualInfo_nonneg p W'
  · have h1m_pos : 0 < 1 - ε_tilde := sub_pos.mpr hlt1
    have h1m_sum : ∑ x : X, (p x).toReal * (1 - ε x) = 1 - ε_tilde := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, p.sum_toReal_eq_one]; rfl
    let E : DiscreteChannel X Bool := fun x ↦ (W' x).map Option.isSome
    have hE_row : ∀ x : X, E x =
        PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - ε x else ε x))
          (by simp [← ENNReal.ofReal_add, hε0 x, sub_nonneg.mpr (hε1 x)]) := fun x ↦
      map_isSome_erasureRow (ε x) (hε0 x) (hε1 x) (W x)
    have hmap_out : (channelOutputPMF p W').map Option.isSome = channelOutputPMF p E := by
      rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
    have hE_out_true : channelOutputPMF p E true = ENNReal.ofReal (1 - ε_tilde) := by
      apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p E).apply_ne_top true)
        ENNReal.ofReal_ne_top).mp
      rw [toReal_channelOutputPMF_apply, ENNReal.toReal_ofReal h1m_pos.le, ← h1m_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hE_row x, PMF.ofFintype_apply, ite_eq_left rfl,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hε1 x))]
    let u : PMF X := PMF.ofFintype
      (fun x : X ↦ ENNReal.ofReal ((p x).toReal * (1 - ε x) / (1 - ε_tilde)))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
            div_nonneg (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hε1 x))) h1m_pos.le,
          ← Finset.sum_div, h1m_sum, div_self h1m_pos.ne', ENNReal.ofReal_one])
    have hu_toReal : ∀ x : X, (u x).toReal = (p x).toReal * (1 - ε x) / (1 - ε_tilde) := fun x ↦
      ENNReal.toReal_ofReal (div_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hε1 x))) h1m_pos.le)
    have hout_eq : pmfShannonEntropyReal (channelOutputPMF p W') =
        pmfShannonEntropyReal (channelOutputPMF p E) +
          (1 - ε_tilde) * pmfShannonEntropyReal (channelOutputPMF u W) := by
      have hrow_out : ∀ y : Y, channelOutputPMF p W' (some y) =
          (channelOutputPMF p W').map Option.isSome true * channelOutputPMF u W y := fun y ↦ by
        rw [hmap_out, hE_out_true]
        apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p W').apply_ne_top (some y))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((channelOutputPMF u W).apply_ne_top y))).mp
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1m_pos.le, toReal_channelOutputPMF_apply,
          toReal_channelOutputPMF_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hW'y : (W' x (some y)).toReal = (1 - ε x) * (W x y).toReal := by
          dsimp only [W']
          rw [inputDepErasureChannel_apply_some, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (hε1 x))]
        rw [hu_toReal x, hW'y, ← mul_assoc (1 - ε_tilde), mul_div_cancel₀ _ h1m_pos.ne',
          mul_assoc]
      rw [pmfShannonEntropyReal_option_isSome _ _ hrow_out, hmap_out, hE_out_true,
        ENNReal.toReal_ofReal h1m_pos.le]
    have hcond_eq : (∑ x : X, (p x).toReal * pmfShannonEntropyReal (W' x)) =
        (∑ x : X, (p x).toReal * pmfShannonEntropyReal (E x)) +
          (1 - ε_tilde) * (∑ x : X, (u x).toReal * pmfShannonEntropyReal (W x)) := by
      have hrow_ent : ∀ x : X, pmfShannonEntropyReal (W' x) =
          pmfShannonEntropyReal (E x) + (1 - ε x) * pmfShannonEntropyReal (W x) := fun x ↦ by
        have hW'x : W' x = erasureChannel (ε x) (hε0 x) (hε1 x) W x := rfl
        have hEx : pmfShannonEntropyReal (E x) = Real.log 2 * Real.qaryEntropyBase 2 (ε x) := by
          rw [pmfShannonEntropyReal_bool, hE_row x, PMF.ofFintype_apply,
            ite_eq_right Bool.false_ne_true, ENNReal.toReal_ofReal (hε0 x),
            qaryEntropyBase_two_eq_binEntropy_div, mul_div_cancel₀ _ log_two_pos.ne']
        rw [hW'x, pmfShannonEntropyReal_erasureChannel_apply, hEx, add_comm]
      simp_rw [hrow_ent, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hu_toReal x]
      field_simp [h1m_pos.ne']
    have hchain : channelMutualInfo p W' =
        channelMutualInfo p E + (1 - ε_tilde) * channelMutualInfo u W := by
      rw [channelMutualInfo_def, channelMutualInfo_def, channelMutualInfo_def, hout_eq, hcond_eq]
      field_simp [log_two_pos.ne']
      ring
    have hconc : (1 - ε_bar) * channelMutualInfo p W ≤ (1 - ε_tilde) * channelMutualInfo u W := by
      set β : ℝ := ε_bar - ε_tilde
      have hβ_nn : 0 ≤ β := sub_nonneg.mpr hε_tilde_le
      rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
      · have hdiff_zero : ∀ x : X, (p x).toReal * (ε_bar - ε x) = 0 := by
          have hsum_zero : ∑ x : X, (p x).toReal * (ε_bar - ε x) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one,
              one_mul]
            linarith [show ε_tilde = ∑ x : X, (p x).toReal * ε x from rfl]
          exact fun x ↦ (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
            mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hε_le x'))).mp hsum_zero x
            (Finset.mem_univ x)
        have hup : u = p := by
          ext x
          apply (ENNReal.toReal_eq_toReal_iff' (u.apply_ne_top x) (p.apply_ne_top x)).mp
          have h1m_eq : 1 - ε_tilde = 1 - ε_bar := by linarith
          have hnum : (p x).toReal * (1 - ε x) = (p x).toReal * (1 - ε_bar) := by
            linarith [hdiff_zero x]
          rw [hu_toReal x, hnum, h1m_eq, mul_div_cancel_right₀ _ (h1m_eq ▸ h1m_pos.ne')]
        rw [hup, show 1 - ε_tilde = 1 - ε_bar by linarith]
      · have hnum : ∑ x : X, (p x).toReal * (ε_bar - ε x) = β := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
          rfl
        let r : PMF X := PMF.ofFintype
          (fun x : X ↦ ENNReal.ofReal ((p x).toReal * (ε_bar - ε x) / β))
          (by
            rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
                div_nonneg (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hε_le x)))
                  hβ_pos.le,
              ← Finset.sum_div, hnum, div_self hβ_pos.ne', ENNReal.ofReal_one])
        let a : ℝ≥0 := ⟨(1 - ε_bar) / (1 - ε_tilde),
          div_nonneg (sub_nonneg.mpr hε_bar1) h1m_pos.le⟩
        let b : ℝ≥0 := ⟨β / (1 - ε_tilde), div_nonneg hβ_pos.le h1m_pos.le⟩
        have ha_coe : (a : ℝ) = (1 - ε_bar) / (1 - ε_tilde) := rfl
        have hb_coe : (b : ℝ) = β / (1 - ε_tilde) := rfl
        have hab : a + b = 1 := by
          ext
          rw [NNReal.coe_add, NNReal.coe_one, ha_coe, hb_coe, ← add_div,
            show (1 - ε_bar) + β = 1 - ε_tilde by dsimp [β]; ring, div_self h1m_pos.ne']
        have hmix : p.mix hab r = u := by
          ext x
          apply (ENNReal.toReal_eq_toReal_iff' ((p.mix hab r).apply_ne_top x)
            (u.apply_ne_top x)).mp
          have hr_apply : (r x).toReal = (p x).toReal * (ε_bar - ε x) / β :=
            ENNReal.toReal_ofReal (div_nonneg
              (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hε_le x))) hβ_pos.le)
          rw [PMF.mix_apply,
            ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (r.apply_ne_top x)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
            ha_coe, hb_coe, hu_toReal x, hr_apply]
          field_simp [h1m_pos.ne', hβ_pos.ne']
          ring
        have hmi_mix := add_mul_channelMutualInfo_le_mix hab p r W
        rw [hmix] at hmi_mix
        have hmul := mul_le_mul_of_nonneg_left hmi_mix h1m_pos.le
        rw [mul_add, ← mul_assoc, ← mul_assoc, ha_coe, hb_coe,
          mul_div_cancel₀ _ h1m_pos.ne', mul_div_cancel₀ _ h1m_pos.ne'] at hmul
        linarith [mul_nonneg hβ_pos.le (channelMutualInfo_nonneg r W)]
    linarith [channelMutualInfo_nonneg p E]

/-- **Input-dependent erasure capacity lower bound**: whenever `ε x ≤ ε_bar ≤ 1` for all `x : X`,
$(1 - \bar{\varepsilon})\, C(W) \le C(W_{\varepsilon(\cdot)})$. -/
theorem mul_infoCapacity_le_inputDepErasureChannel {X Y : Type*} [Fintype X] [Fintype Y]
    (ε : X → ℝ) (hε0 : ∀ x, 0 ≤ ε x) (hε1 : ∀ x, ε x ≤ 1) (W : DiscreteChannel X Y)
    {ε_bar : ℝ} (hε_le : ∀ x, ε x ≤ ε_bar) (hε_bar1 : ε_bar ≤ 1) :
    (1 - ε_bar) * infoCapacity W ≤
      infoCapacity (inputDepErasureChannel ε hε0 hε1 W) := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [infoCapacity_eq_zero_of_isEmpty]
  · obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty W
    rw [mem_optimalInputSet_iff] at hp₀
    rw [← hp₀]
    exact (mul_channelMutualInfo_le_inputDepErasureChannel ε hε0 hε1 p₀ W hε_le hε_bar1).trans
      (channelMutualInfo_le_infoCapacity p₀ (inputDepErasureChannel ε hε0 hε1 W))

end ErasureChannel

/-! ### Discrete channels with receiver side information / channel state -/

section StateChannels

/-- State-aware discrete channel $W_{\mathrm{SI}} : X \to \mathrm{PMF}(Y \times S)$ pairing the
channel output with a random state $S \sim p_S$ observed at the receiver. -/
def stateAwareChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    DiscreteChannel X (Y × S) :=
  fun x ↦ pS.bind fun s ↦ (W s x).map fun y ↦ (y, s)

/-- Definitional unfolding of `stateAwareChannel`. -/
lemma stateAwareChannel_def {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    stateAwareChannel pS W = fun x ↦ pS.bind fun s ↦ (W s x).map fun y ↦ (y, s) := rfl

/-- Pointwise evaluation of `stateAwareChannel pS W x` at `(y, s)` equals `pS s * W s x y`. -/
@[simp, grind =]
theorem stateAwareChannel_apply {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y)
    (x : X) (y : Y) (s : S) :
    stateAwareChannel pS W x (y, s) = pS s * W s x y := by
  classical
  rw [stateAwareChannel_def, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single y] <;> [simp; (intro y' hy'; simp [hy'.symm])]
  · intro s' hs'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero]

/-- State-averaged (marginal) discrete channel $\overline{W}(x) = \sum_{s} p_S(s) W_s(x)$ when the
channel state $S \sim p_S$ is unobserved at both transmitter and receiver. -/
def marginalStateChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    DiscreteChannel X Y := fun x ↦ pS.bind fun s ↦ W s x

/-- Definitional unfolding of `marginalStateChannel`. -/
lemma marginalStateChannel_def {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y) :
    marginalStateChannel pS W = fun x ↦ pS.bind fun s ↦ W s x := rfl

/-- Finite-sum formula for `marginalStateChannel pS W x y` on a finite state space `S`. -/
theorem marginalStateChannel_apply_fintype {X Y S : Type*} [Fintype S] (pS : PMF S)
    (W : S → DiscreteChannel X Y) (x : X) (y : Y) :
    marginalStateChannel pS W x y = ∑ s : S, pS s * W s x y := by
  rw [marginalStateChannel_def, PMF.bind_apply, tsum_fintype]

/-- Projecting out the receiver state from `stateAwareChannel pS W x` recovers
`marginalStateChannel pS W x`. -/
@[simp, grind =]
theorem map_fst_stateAwareChannel {X Y S : Type*} (pS : PMF S) (W : S → DiscreteChannel X Y)
    (x : X) : (stateAwareChannel pS W x).map Prod.fst = marginalStateChannel pS W x := by
  rw [stateAwareChannel_def, marginalStateChannel_def, PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_comp, show Prod.fst ∘ (fun y : Y ↦ (y, s)) = (id : Y → Y) from rfl, PMF.map_id]

private lemma pmfShannonEntropyReal_statePair {Y S : Type*} [Fintype Y] [Fintype S] (pS : PMF S)
    (q : S → PMF Y) (μ : PMF (Y × S)) (hμ : ∀ y s, μ (y, s) = pS s * q s y) :
    pmfShannonEntropyReal μ =
      pmfShannonEntropyReal pS + ∑ s : S, (pS s).toReal * pmfShannonEntropyReal (q s) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ s : S,
      (∑ y : Y, Real.negMulLog (μ (y, s)).toReal) =
        Real.negMulLog (pS s).toReal + (pS s).toReal * pmfShannonEntropyReal (q s) := fun s ↦ by
    have hterm : ∀ y : Y, Real.negMulLog (μ (y, s)).toReal =
        (q s y).toReal * Real.negMulLog (pS s).toReal +
          (pS s).toReal * Real.negMulLog (q s y).toReal := fun y ↦ by
      rw [hμ y s, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (q s).sum_toReal_eq_one, one_mul,
      ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]

/-- **Mutual information with receiver side information**:
$I(p, W_{\mathrm{SI}}) = \sum_{s \in S} p_S(s)\, I(p, W_s)$. -/
theorem channelMutualInfo_stateAwareChannel {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (p : PMF X) (pS : PMF S) (W : S → DiscreteChannel X Y) :
    channelMutualInfo p (stateAwareChannel pS W) =
      ∑ s : S, (pS s).toReal * channelMutualInfo p (W s) := by
  have hout : pmfShannonEntropyReal (channelOutputPMF p (stateAwareChannel pS W)) =
      pmfShannonEntropyReal pS +
        ∑ s : S, (pS s).toReal * pmfShannonEntropyReal (channelOutputPMF p (W s)) :=
    pmfShannonEntropyReal_statePair pS (fun s ↦ channelOutputPMF p (W s)) _ fun y s ↦ by
      rw [channelOutputPMF_apply_fintype, channelOutputPMF_apply_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [stateAwareChannel_apply]; ring
  have hcond : (∑ x : X, (p x).toReal * pmfShannonEntropyReal (stateAwareChannel pS W x)) =
      pmfShannonEntropyReal pS +
        ∑ s : S, (pS s).toReal * ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W s x) := by
    have hrow : ∀ x : X, pmfShannonEntropyReal (stateAwareChannel pS W x) =
        pmfShannonEntropyReal pS + ∑ s : S, (pS s).toReal * pmfShannonEntropyReal (W s x) :=
      fun x ↦ pmfShannonEntropyReal_statePair pS (fun s ↦ W s x) _ (stateAwareChannel_apply pS W x)
    simp_rw [hrow, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [channelMutualInfo_def, hout, hcond]
  have hsum : (∑ s : S, (pS s).toReal * channelMutualInfo p (W s)) =
      ((∑ s : S, (pS s).toReal * pmfShannonEntropyReal (channelOutputPMF p (W s))) -
        ∑ s : S, (pS s).toReal * ∑ x : X, (p x).toReal * pmfShannonEntropyReal (W s x)) /
        Real.log 2 := by
    simp_rw [channelMutualInfo_def, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
      Finset.sum_sub_distrib]
  rw [hsum]; ring

/-- **Receiver side-information data-processing inequality**: availability of the channel state $S$
at the receiver cannot decrease mutual information:
$I(p, \overline{W}) \le I(p, W_{\mathrm{SI}})$. -/
theorem channelMutualInfo_marginalStateChannel_le {X Y S : Type*} [Fintype X] [Fintype Y]
    [Fintype S] (p : PMF X) (pS : PMF S) (W : S → DiscreteChannel X Y) :
    channelMutualInfo p (marginalStateChannel pS W) ≤
      channelMutualInfo p (stateAwareChannel pS W) := by
  have heq : marginalStateChannel pS W = fun x ↦ (stateAwareChannel pS W x).map Prod.fst :=
    funext fun x ↦ (map_fst_stateAwareChannel pS W x).symm
  rw [heq]; exact channelMutualInfo_map_le p (stateAwareChannel pS W) Prod.fst

/-- Availability of the channel state $S$ at the receiver cannot decrease information capacity:
$C(\overline{W}) \le C(W_{\mathrm{SI}})$. -/
theorem infoCapacity_marginalStateChannel_le {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) :
    infoCapacity (marginalStateChannel pS W) ≤ infoCapacity (stateAwareChannel pS W) := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [infoCapacity_eq_zero_of_isEmpty]
  · obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty (marginalStateChannel pS W)
    rw [mem_optimalInputSet_iff] at hp₀; rw [← hp₀]
    exact (channelMutualInfo_marginalStateChannel_le p₀ pS W).trans
      (channelMutualInfo_le_infoCapacity p₀ (stateAwareChannel pS W))

/-- State-aware information capacity is bounded above by the state-averaged capacity:
$C(W_{\mathrm{SI}}) \le \sum_{s \in S} p_S(s)\, C(W_s)$. -/
theorem infoCapacity_stateAwareChannel_le {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (pS : PMF S) (W : S → DiscreteChannel X Y) :
    infoCapacity (stateAwareChannel pS W) ≤ ∑ s : S, (pS s).toReal * infoCapacity (W s) := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [infoCapacity_eq_zero_of_isEmpty]
  · obtain ⟨p₀, hp₀⟩ := optimalInputSet_nonempty (stateAwareChannel pS W)
    rw [mem_optimalInputSet_iff] at hp₀; rw [← hp₀, channelMutualInfo_stateAwareChannel]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p₀ (W s)) ENNReal.toReal_nonneg

end StateChannels

/-! ### Binary asymmetric channels, binary convolution, and state-varying BSC mixtures -/

section BinaryAsymmetricAndStateBSC

/-- Binary convolution $p \star \alpha = p(1 - \alpha) + (1 - p)\alpha$ of Bernoulli parameters
`p` and `α`. -/
def bitXorProb (p α : ℝ) : ℝ := p * (1 - α) + (1 - p) * α

/-- Definitional unfolding of `bitXorProb`. -/
lemma bitXorProb_def (p α : ℝ) : bitXorProb p α = p * (1 - α) + (1 - p) * α := rfl

/-- Commutativity of binary convolution: `bitXorProb p α = bitXorProb α p`. -/
theorem bitXorProb_comm (p α : ℝ) : bitXorProb p α = bitXorProb α p := by
  simp only [bitXorProb_def]; ring

/-- Complement reflection in the second argument: `bitXorProb p (1 - α) = 1 - bitXorProb p α`. -/
theorem bitXorProb_one_sub_right (p α : ℝ) : bitXorProb p (1 - α) = 1 - bitXorProb p α := by
  simp only [bitXorProb_def]; ring

/-- Nonnegativity of `bitXorProb p α` for `p, α ∈ [0, 1]`. -/
theorem bitXorProb_nonneg {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ bitXorProb p α := by rw [bitXorProb_def]; nlinarith

/-- Unit upper bound `bitXorProb p α ≤ 1` for `p, α ∈ [0, 1]`. -/
theorem bitXorProb_le_one {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    bitXorProb p α ≤ 1 := by rw [bitXorProb_def]; nlinarith

/-- Complement symmetry of base-$2$ binary entropy:
`Real.qaryEntropyBase 2 (1 - x) = Real.qaryEntropyBase 2 x`. -/
theorem qaryEntropyBase_two_one_sub (x : ℝ) :
    Real.qaryEntropyBase 2 (1 - x) = Real.qaryEntropyBase 2 x := by
  rw [Real.qaryEntropyBase_def, Real.qaryEntropyBase_def, Nat.cast_ofNat,
    Real.qaryEntropy_two, Real.binEntropy_one_sub]

/-- Binary asymmetric channel $\mathrm{BAC}(\alpha_0, \alpha_1)$ on `Bool` with crossover
probabilities $\alpha_0, \alpha_1 \in [0, 1]$, sending `false` to `Bern(α₀)` (`true` with
probability `α₀`, `false` with `1 - α₀`) and `true` to `Bern(1 - α₁)` (`false` with probability
`α₁`, `true` with `1 - α₁`). -/
def binaryAsymmetricChannel (α₀ α₁ : ℝ) (h0 : 0 ≤ α₀) (h0' : α₀ ≤ 1)
    (h1 : 0 ≤ α₁) (h1' : α₁ ≤ 1) : DiscreteChannel Bool Bool :=
  fun x ↦ PMF.ofFintype
    (fun y : Bool ↦ ENNReal.ofReal (if x then (if y then 1 - α₁ else α₁)
      else (if y then α₀ else 1 - α₀)))
    (by cases x <;> simp [← ENNReal.ofReal_add, h0, sub_nonneg.mpr h0', h1, sub_nonneg.mpr h1'])

/-- Definitional unfolding of `binaryAsymmetricChannel`. -/
lemma binaryAsymmetricChannel_def (α₀ α₁ : ℝ) (h0 : 0 ≤ α₀) (h0' : α₀ ≤ 1)
    (h1 : 0 ≤ α₁) (h1' : α₁ ≤ 1) :
    binaryAsymmetricChannel α₀ α₁ h0 h0' h1 h1' =
      fun x ↦ PMF.ofFintype
        (fun y : Bool ↦ ENNReal.ofReal (if x then (if y then 1 - α₁ else α₁)
          else (if y then α₀ else 1 - α₀)))
        (by cases x <;> simp [← ENNReal.ofReal_add, h0, sub_nonneg.mpr h0', h1,
          sub_nonneg.mpr h1']) := rfl

/-- Pointwise evaluation of `binaryAsymmetricChannel α₀ α₁ h0 h0' h1 h1' x y`. -/
@[simp, grind =]
theorem binaryAsymmetricChannel_apply (α₀ α₁ : ℝ) (h0 : 0 ≤ α₀) (h0' : α₀ ≤ 1)
    (h1 : 0 ≤ α₁) (h1' : α₁ ≤ 1) (x y : Bool) :
    binaryAsymmetricChannel α₀ α₁ h0 h0' h1 h1' x y =
      ENNReal.ofReal (if x then (if y then 1 - α₁ else α₁)
        else (if y then α₀ else 1 - α₀)) := rfl

/-- Real-valued pointwise transition probability of `binaryAsymmetricChannel`. -/
theorem toReal_binaryAsymmetricChannel_apply (α₀ α₁ : ℝ) (h0 : 0 ≤ α₀) (h0' : α₀ ≤ 1)
    (h1 : 0 ≤ α₁) (h1' : α₁ ≤ 1) (x y : Bool) :
    (binaryAsymmetricChannel α₀ α₁ h0 h0' h1 h1' x y).toReal =
      if x then (if y then 1 - α₁ else α₁) else (if y then α₀ else 1 - α₀) := by
  rw [binaryAsymmetricChannel_apply, ENNReal.toReal_ofReal]
  cases x <;> cases y <;> simp <;> linarith

/-- Diagonal specialization: when `α₀ = α` and `α₁ = α`, `binaryAsymmetricChannel` reduces to
`binarySymmetricChannel α h0 h1`. -/
theorem binaryAsymmetricChannel_diag (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    binaryAsymmetricChannel α α h0 h1 h0 h1 = binarySymmetricChannel α h0 h1 := by
  ext x y; rw [binaryAsymmetricChannel_apply, binarySymmetricChannel_apply]
  cases x <;> cases y <;> simp

/-- Closed-form mutual information of $\mathrm{BAC}(\alpha_0, \alpha_1)$ at input distribution
`p : PMF Bool` with $p_1 = p(\mathrm{true})$:
$I(p, \mathrm{BAC}(\alpha_0, \alpha_1)) = H_2((1 - p_1)\alpha_0 + p_1(1 - \alpha_1)) -
(1 - p_1) H_2(\alpha_0) - p_1 H_2(\alpha_1)$. -/
theorem channelMutualInfo_binaryAsymmetricChannel (α₀ α₁ : ℝ) (h0 : 0 ≤ α₀) (h0' : α₀ ≤ 1)
    (h1 : 0 ≤ α₁) (h1' : α₁ ≤ 1) (p : PMF Bool) :
    channelMutualInfo p (binaryAsymmetricChannel α₀ α₁ h0 h0' h1 h1') =
      Real.qaryEntropyBase 2 ((1 - (p true).toReal) * α₀ + (p true).toReal * (1 - α₁)) -
        (1 - (p true).toReal) * Real.qaryEntropyBase 2 α₀ -
        (p true).toReal * Real.qaryEntropyBase 2 α₁ := by
  set W := binaryAsymmetricChannel α₀ α₁ h0 h0' h1 h1'
  have hp_sum : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
  have hp_false : (p false).toReal = 1 - (p true).toReal := by linarith
  have hq_true : (channelOutputPMF p W true).toReal =
      (1 - (p true).toReal) * α₀ + (p true).toReal * (1 - α₁) := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
    simp only [W, toReal_binaryAsymmetricChannel_apply, ↓reduceIte, Bool.false_eq_true, hp_false]
    ring
  have hq_false : (channelOutputPMF p W false).toReal = 1 - (channelOutputPMF p W true).toReal := by
    have hq_sum : (channelOutputPMF p W true).toReal + (channelOutputPMF p W false).toReal = 1 := by
      simpa [Fintype.sum_bool] using (channelOutputPMF p W).sum_toReal_eq_one
    linarith
  have hout : pmfShannonEntropyReal (channelOutputPMF p W) =
      Real.log 2 *
        Real.qaryEntropyBase 2 ((1 - (p true).toReal) * α₀ + (p true).toReal * (1 - α₁)) := by
    rw [pmfShannonEntropyReal_bool, hq_false, Real.binEntropy_one_sub, hq_true,
      qaryEntropyBase_two_eq_binEntropy_div, mul_div_cancel₀ _ log_two_pos.ne']
  have hent_false : pmfShannonEntropyReal (W false) = Real.log 2 * Real.qaryEntropyBase 2 α₀ := by
    rw [pmfShannonEntropyReal_bool]
    simp only [W, toReal_binaryAsymmetricChannel_apply, Bool.false_eq_true, ↓reduceIte]
    rw [Real.binEntropy_one_sub, qaryEntropyBase_two_eq_binEntropy_div,
      mul_div_cancel₀ _ log_two_pos.ne']
  have hent_true : pmfShannonEntropyReal (W true) = Real.log 2 * Real.qaryEntropyBase 2 α₁ := by
    rw [pmfShannonEntropyReal_bool]
    simp only [W, toReal_binaryAsymmetricChannel_apply, ↓reduceIte, Bool.false_eq_true]
    rw [qaryEntropyBase_two_eq_binEntropy_div, mul_div_cancel₀ _ log_two_pos.ne']
  rw [channelMutualInfo_def, hout, Fintype.sum_bool, hent_true, hent_false, hp_false]
  field_simp [log_two_pos.ne']; ring

/-- Closed-form mutual information of the binary symmetric channel $\mathrm{BSC}(\alpha)$ at input
distribution `p : PMF Bool`:
$I(p, \mathrm{BSC}(\alpha)) = H_2(p(\mathrm{true}) \star \alpha) - H_2(\alpha)$. -/
theorem channelMutualInfo_binarySymmetricChannel (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF Bool) :
    channelMutualInfo p (binarySymmetricChannel α hα0 hα1) =
      Real.qaryEntropyBase 2 (bitXorProb (p true).toReal α) - Real.qaryEntropyBase 2 α := by
  have harg : (1 - (p true).toReal) * α + (p true).toReal * (1 - α) =
      bitXorProb (p true).toReal α := by rw [bitXorProb_def]; ring
  rw [← binaryAsymmetricChannel_diag α hα0 hα1, channelMutualInfo_binaryAsymmetricChannel, harg]
  ring

private lemma bsc_channelMix {a b : ℝ≥0} (hab : a + b = 1) {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁)
    (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (ht0 : 0 ≤ (a : ℝ) * t₁ + (b : ℝ) * t₂) (ht1 : (a : ℝ) * t₁ + (b : ℝ) * t₂ ≤ 1) :
    binarySymmetricChannel ((a : ℝ) * t₁ + (b : ℝ) * t₂) ht0 ht1 =
      channelMix hab (binarySymmetricChannel t₁ ht₁0 ht₁1)
        (binarySymmetricChannel t₂ ht₂0 ht₂1) := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  ext x y
  rw [binarySymmetricChannel_apply, channelMix_apply, PMF.mix_apply,
    binarySymmetricChannel_apply, binarySymmetricChannel_apply]
  have htoReal : (ENNReal.ofReal (if y = x then 1 - ((a : ℝ) * t₁ + (b : ℝ) * t₂)
        else (a : ℝ) * t₁ + (b : ℝ) * t₂)).toReal =
      ((a : ℝ≥0∞) * ENNReal.ofReal (if y = x then 1 - t₁ else t₁) +
        (b : ℝ≥0∞) * ENNReal.ofReal (if y = x then 1 - t₂ else t₂)).toReal := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by split_ifs <;> linarith),
      ENNReal.toReal_ofReal (by split_ifs <;> linarith),
      ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
    split_ifs <;> linarith
  exact (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩)).mp htoReal

private lemma bscMutualInfo_one_sub (p₁ t : ℝ) :
    (Real.qaryEntropyBase 2 (bitXorProb p₁ (1 - t)) - Real.qaryEntropyBase 2 (1 - t)) =
      Real.qaryEntropyBase 2 (bitXorProb p₁ t) - Real.qaryEntropyBase 2 t := by
  rw [bitXorProb_one_sub_right, qaryEntropyBase_two_one_sub, qaryEntropyBase_two_one_sub]

private lemma bscMutualInfo_antitone_half (p : PMF Bool) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy_half : y ≤ 1 / 2) :
    Real.qaryEntropyBase 2 (bitXorProb (p true).toReal y) - Real.qaryEntropyBase 2 y ≤
      Real.qaryEntropyBase 2 (bitXorProb (p true).toReal x) - Real.qaryEntropyBase 2 x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hden_pos : 0 < 1 - 2 * x := by linarith
    let a : ℝ≥0 := ⟨(1 - x - y) / (1 - 2 * x), div_nonneg (by linarith) hden_pos.le⟩
    let b : ℝ≥0 := ⟨(y - x) / (1 - 2 * x), div_nonneg (by linarith) hden_pos.le⟩
    have ha_coe : (a : ℝ) = (1 - x - y) / (1 - 2 * x) := rfl
    have hb_coe : (b : ℝ) = (y - x) / (1 - 2 * x) := rfl
    have hab : a + b = 1 := by
      ext
      rw [NNReal.coe_add, NNReal.coe_one, ha_coe, hb_coe, ← add_div,
        show (1 - x - y) + (y - x) = 1 - 2 * x by ring, div_self hden_pos.ne']
    have hcomb : (a : ℝ) * x + (b : ℝ) * (1 - x) = y := by
      rw [ha_coe, hb_coe, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show (1 - x - y) * x + (y - x) * (1 - x) = y * (1 - 2 * x) by ring,
        mul_div_cancel_right₀ y hden_pos.ne']
    have hx1 : x ≤ 1 := by linarith
    have h1x0 : 0 ≤ 1 - x := by linarith
    have h1x1 : 1 - x ≤ 1 := by linarith
    have hy0 : 0 ≤ y := hx0.trans hxy
    have hy1 : y ≤ 1 := by linarith
    have hmix_eq : binarySymmetricChannel y hy0 hy1 =
        channelMix hab (binarySymmetricChannel x hx0 hx1)
          (binarySymmetricChannel (1 - x) h1x0 h1x1) := by
      rw [← bsc_channelMix hab hx0 hx1 h1x0 h1x1 (hcomb.symm ▸ hy0) (hcomb.symm ▸ hy1)]
      congr 1
      exact hcomb.symm
    have hconv := channelMutualInfo_channelMix_le hab p
      (binarySymmetricChannel x hx0 hx1) (binarySymmetricChannel (1 - x) h1x0 h1x1)
    rw [← hmix_eq, channelMutualInfo_binarySymmetricChannel,
      channelMutualInfo_binarySymmetricChannel, channelMutualInfo_binarySymmetricChannel,
      bscMutualInfo_one_sub] at hconv
    have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    linarith [show (a : ℝ) * (Real.qaryEntropyBase 2 (bitXorProb (p true).toReal x) -
          Real.qaryEntropyBase 2 x) +
        (b : ℝ) * (Real.qaryEntropyBase 2 (bitXorProb (p true).toReal x) -
          Real.qaryEntropyBase 2 x) =
      Real.qaryEntropyBase 2 (bitXorProb (p true).toReal x) - Real.qaryEntropyBase 2 x by
        rw [← add_mul, hab_r, one_mul]]

private lemma marginalStateChannel_bsc_eq {S : Type*} [Fintype S] (pS : PMF S) (β : S → ℝ)
    (hβ : ∀ s, 0 ≤ β s ∧ β s ≤ 1) (havg0 : 0 ≤ ∑ s : S, (pS s).toReal * β s)
    (havg1 : ∑ s : S, (pS s).toReal * β s ≤ 1) :
    marginalStateChannel pS (fun s ↦ binarySymmetricChannel (β s) (hβ s).1 (hβ s).2) =
      binarySymmetricChannel (∑ s : S, (pS s).toReal * β s) havg0 havg1 := by
  ext x y
  apply (ENNReal.toReal_eq_toReal_iff' ((marginalStateChannel _ _ x).apply_ne_top y)
    ((binarySymmetricChannel _ _ _ x).apply_ne_top y)).mp
  rw [marginalStateChannel_apply_fintype,
    ENNReal.toReal_sum fun s _ ↦
      ENNReal.mul_ne_top (pS.apply_ne_top s) ((binarySymmetricChannel _ _ _ x).apply_ne_top y),
    toReal_binarySymmetricChannel_apply]
  simp_rw [ENNReal.toReal_mul, toReal_binarySymmetricChannel_apply]
  by_cases hyx : y = x
  · simp only [hyx, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib, pS.sum_toReal_eq_one]
  · simp only [hyx, ↓reduceIte]

/-- **Two-step folded-crossover inequality for state-varying binary symmetric channels**:
for `p : PMF Bool`, state distribution `pS : PMF S`, and crossover profile `α : S → ℝ` in `[0, 1]`,
letting $\bar{\alpha} = \sum_s p_S(s)\,\alpha(s)$ and
$\tilde{\alpha}_{\mathrm{avg}} = \sum_s p_S(s)\,\min(\alpha(s), 1 - \alpha(s))$,
\[
  I(p, \mathrm{BSC}(\bar{\alpha}))
  \le I(p, \mathrm{BSC}(\tilde{\alpha}_{\mathrm{avg}}))
  \le \sum_{s \in S} p_S(s)\, I(p, \mathrm{BSC}(\alpha(s))).
\] -/
theorem channelMutualInfo_marginalStateChannel_bsc_le {S : Type*} [Fintype S]
    (p : PMF Bool) (pS : PMF S) (α : S → ℝ) (hα : ∀ s, 0 ≤ α s ∧ α s ≤ 1) :
    let α_avg := ∑ s, (pS s).toReal * α s
    let α_min_avg := ∑ s, (pS s).toReal * min (α s) (1 - α s)
    (Real.qaryEntropyBase 2 (bitXorProb (p true).toReal α_avg) -
        Real.qaryEntropyBase 2 α_avg ≤
      Real.qaryEntropyBase 2 (bitXorProb (p true).toReal α_min_avg) -
        Real.qaryEntropyBase 2 α_min_avg) ∧
    (Real.qaryEntropyBase 2 (bitXorProb (p true).toReal α_min_avg) -
        Real.qaryEntropyBase 2 α_min_avg ≤
      ∑ s, (pS s).toReal *
        (Real.qaryEntropyBase 2 (bitXorProb (p true).toReal (α s)) -
          Real.qaryEntropyBase 2 (α s))) := by
  dsimp only
  set α_avg : ℝ := ∑ s : S, (pS s).toReal * α s
  set α_min_avg : ℝ := ∑ s : S, (pS s).toReal * min (α s) (1 - α s)
  have hmin_bounds : ∀ s : S, 0 ≤ min (α s) (1 - α s) ∧ min (α s) (1 - α s) ≤ 1 := fun s ↦
    ⟨le_min (hα s).1 (sub_nonneg.mpr (hα s).2), (min_le_left _ _).trans (hα s).2⟩
  have hmin_avg_nn : 0 ≤ α_min_avg :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (hmin_bounds s).1
  have hmin_avg_le_one : α_min_avg ≤ 1 := by
    calc ∑ s : S, (pS s).toReal * min (α s) (1 - α s)
        ≤ ∑ s : S, (pS s).toReal * 1 :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hmin_bounds s).2
            ENNReal.toReal_nonneg
      _ = 1 := by simp [pS.sum_toReal_eq_one]
  refine ⟨?_, ?_⟩
  · have hle_avg : α_min_avg ≤ α_avg :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg
    have hle_one_sub : α_min_avg ≤ 1 - α_avg := by
      have h1 : α_min_avg ≤ ∑ s : S, (pS s).toReal * (1 - α s) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
      have h2 : ∑ s : S, (pS s).toReal * (1 - α s) = 1 - α_avg := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, pS.sum_toReal_eq_one]; rfl
      linarith
    have hy_half : min α_avg (1 - α_avg) ≤ 1 / 2 := by
      linarith [min_le_left α_avg (1 - α_avg), min_le_right α_avg (1 - α_avg)]
    have hanti := bscMutualInfo_antitone_half p hmin_avg_nn (le_min hle_avg hle_one_sub) hy_half
    have hsym_min : ∀ t : ℝ,
        Real.qaryEntropyBase 2 (bitXorProb (p true).toReal (min t (1 - t))) -
          Real.qaryEntropyBase 2 (min t (1 - t)) =
        Real.qaryEntropyBase 2 (bitXorProb (p true).toReal t) -
          Real.qaryEntropyBase 2 t := fun t ↦ by
      rcases le_total t (1 - t) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, bscMutualInfo_one_sub]
    rwa [hsym_min α_avg] at hanti
  · let Wmin : S → DiscreteChannel Bool Bool :=
      fun s ↦ binarySymmetricChannel (min (α s) (1 - α s)) (hmin_bounds s).1 (hmin_bounds s).2
    have hmarg : marginalStateChannel pS Wmin =
        binarySymmetricChannel α_min_avg hmin_avg_nn hmin_avg_le_one :=
      marginalStateChannel_bsc_eq pS (fun s ↦ min (α s) (1 - α s)) hmin_bounds
        hmin_avg_nn hmin_avg_le_one
    have hdpi := channelMutualInfo_marginalStateChannel_le p pS Wmin
    rw [hmarg, channelMutualInfo_binarySymmetricChannel, channelMutualInfo_stateAwareChannel]
      at hdpi
    refine hdpi.trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
    dsimp [Wmin]
    rw [channelMutualInfo_binarySymmetricChannel]
    congr 1
    rcases le_total (α s) (1 - α s) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, bscMutualInfo_one_sub]

end BinaryAsymmetricAndStateBSC

end InformationTheory

end
