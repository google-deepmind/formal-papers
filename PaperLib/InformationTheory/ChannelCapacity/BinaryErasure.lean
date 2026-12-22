module

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import Mathlib.Probability.Distributions.Bernoulli

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Erasure Channel Capacity and Memoryless Erasure Noise

The binary erasure channel $\mathrm{BEC}(\varepsilon)$ with erasure probability
$\varepsilon \in [0, 1]$ (`Bool → PMF (Option Bool)`), exact closed-form single-letter mutual
information $I(p, \mathrm{BEC}(\varepsilon)) = (1 - \varepsilon)\, H_2(p(\mathrm{true}))$ valid
across all boundary parameters $\varepsilon \in \{0, 1\}$ and $p(\mathrm{true}) \in \{0, 1\}$,
single-letter information capacity $C(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon$, operational
maximum-error and average-error capacities $C_{\max}(\mathrm{BEC}(\varepsilon)) =
C_{\mathrm{avg}}(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon$, optimality (and strict-sub-unit
uniqueness) of the uniform input distribution, and the $n$-letter i.i.d.\ Bernoulli($\varepsilon$)
erasure-mask process `becNoisePMF` with its pushforward coupling to `binaryErasureChannel` and
`dmcExtend`.

## Main declarations

- `InformationTheory.binaryErasureChannel`, `InformationTheory.binaryErasureChannel_def`,
  `InformationTheory.binaryErasureChannel_eq_erasureChannel`,
  `InformationTheory.binaryErasureChannel_apply_none`,
  `InformationTheory.binaryErasureChannel_apply_some`,
  `InformationTheory.toReal_binaryErasureChannel_apply_none`,
  `InformationTheory.toReal_binaryErasureChannel_apply_some`.
- `InformationTheory.channelMutualInfo_binaryErasureChannel`,
  `InformationTheory.channelMutualInfo_binaryErasureChannel_le`,
  `InformationTheory.channelMutualInfo_uniformFintype_binaryErasureChannel`,
  `InformationTheory.infoCapacity_binaryErasureChannel`,
  `InformationTheory.operationalMaxCapacity_binaryErasureChannel`,
  `InformationTheory.operationalAvgCapacity_binaryErasureChannel`,
  `InformationTheory.uniformFintype_mem_optimalInputSet_binaryErasureChannel`,
  `InformationTheory.eq_uniformFintype_of_mem_optimalInputSet_binaryErasureChannel`.
- `InformationTheory.becNoisePMF`, `InformationTheory.becNoisePMF_def`,
  `InformationTheory.becNoisePMF_apply`, `InformationTheory.toReal_becNoisePMF_apply`,
  `InformationTheory.map_erasure_bernoulli`, `InformationTheory.map_erasureVec_becNoisePMF`.

## References

* Mudit Aggarwal, Manuj Mukherjee, *Improved bounds on the interactive capacity via error
  pattern analysis*, arXiv:2401.15355 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### Binary erasure channel definition and pointwise transition laws -/

section BinaryErasureChannel

/-- Binary erasure channel $\mathrm{BEC}(\varepsilon)$ on `Bool` into `Option Bool` for erasure
probability $\varepsilon \in [0, 1]$, erasing every input bit `x` to `none` with probability
$\varepsilon$ and delivering `some x` faithfully with probability $1 - \varepsilon$. -/
@[expose] def binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel Bool (Option Bool) :=
  erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel Bool Bool)

/-- Characterization of `binaryErasureChannel` as `erasureChannel` applied to `PMF.pure`. -/
theorem binaryErasureChannel_eq_erasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binaryErasureChannel ε hε0 hε1 =
      erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel Bool Bool) := rfl

/-- Definitional unfolding of `binaryErasureChannel`. -/
lemma binaryErasureChannel_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binaryErasureChannel ε hε0 hε1 = fun x ↦ PMF.ofFintype
      (fun y : Option Bool ↦ match y with
        | none => ENNReal.ofReal ε
        | some b => ENNReal.ofReal (if b = x then 1 - ε else 0))
      (by
        rw [Fintype.sum_option, Fintype.sum_bool]
        cases x <;> simp [← ENNReal.ofReal_add, hε0, sub_nonneg.mpr hε1]) := by
  funext x; ext y
  cases y with
  | none =>
    rw [binaryErasureChannel_eq_erasureChannel, erasureChannel_apply_none, PMF.ofFintype_apply]
  | some b =>
    rw [binaryErasureChannel_eq_erasureChannel, erasureChannel_apply_some, PMF.pure_apply,
      PMF.ofFintype_apply]
    by_cases hbx : b = x <;> simp [hbx]

/-- Pointwise erasure probability `binaryErasureChannel ε hε0 hε1 x none = ENNReal.ofReal ε`. -/
@[simp, grind =]
theorem binaryErasureChannel_apply_none (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Bool) :
    binaryErasureChannel ε hε0 hε1 x none = ENNReal.ofReal ε :=
  erasureChannel_apply_none ε hε0 hε1 (PMF.pure : DiscreteChannel Bool Bool) x

/-- Pointwise non-erasure transition probability
`binaryErasureChannel ε hε0 hε1 x (some y) = ENNReal.ofReal (if y = x then 1 - ε else 0)`. -/
@[simp, grind =]
theorem binaryErasureChannel_apply_some (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Bool) :
    binaryErasureChannel ε hε0 hε1 x (some y) =
      ENNReal.ofReal (if y = x then 1 - ε else 0) := by
  rw [binaryErasureChannel_eq_erasureChannel, erasureChannel_apply_some, PMF.pure_apply]
  by_cases hyx : y = x <;> simp [hyx]

/-- Real-valued erasure probability `(binaryErasureChannel ε hε0 hε1 x none).toReal = ε`. -/
theorem toReal_binaryErasureChannel_apply_none (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Bool) :
    (binaryErasureChannel ε hε0 hε1 x none).toReal = ε := by
  rw [binaryErasureChannel_apply_none, ENNReal.toReal_ofReal hε0]

/-- Real-valued non-erasure transition probability
`(binaryErasureChannel ε hε0 hε1 x (some y)).toReal = if y = x then 1 - ε else 0`. -/
theorem toReal_binaryErasureChannel_apply_some (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x y : Bool) :
    (binaryErasureChannel ε hε0 hε1 x (some y)).toReal = if y = x then 1 - ε else 0 := by
  rw [binaryErasureChannel_apply_some, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- At erasure probability `ε = 0`, `binaryErasureChannel` reduces to the noiseless embedding
`PMF.pure (some x)`. -/
theorem binaryErasureChannel_zero (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) ≤ 1) (x : Bool) :
    binaryErasureChannel 0 h0 h1 x = PMF.pure (some x) := by
  ext y
  cases y with
  | none => simp [PMF.pure_apply]
  | some b =>
    by_cases hbx : b = x
    · subst hbx; simp [PMF.pure_apply]
    · simp [PMF.pure_apply, hbx]

/-- At erasure probability `ε = 1`, `binaryErasureChannel` erases every input to `PMF.pure none`.
-/
theorem binaryErasureChannel_one (h0 : (0 : ℝ) ≤ 1) (h1 : (1 : ℝ) ≤ 1) (x : Bool) :
    binaryErasureChannel 1 h0 h1 x = PMF.pure none := by
  ext y
  cases y with
  | none => simp [PMF.pure_apply]
  | some b => simp [PMF.pure_apply]

end BinaryErasureChannel

/-! ### Mutual information, information capacity, operational capacity, and optimal inputs -/

section Capacity

/-- Exact base-$2$ mutual information across `binaryErasureChannel ε hε0 hε1` for every input
distribution `p : PMF Bool` and every $\varepsilon \in [0, 1]$ (including boundary cases
$\varepsilon \in \{0, 1\}$ and $p(\mathrm{true}) \in \{0, 1\}$):
$I(p, \mathrm{BEC}(\varepsilon)) = (1 - \varepsilon)\, H_2(p(\mathrm{true}))$. -/
theorem channelMutualInfo_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p : PMF Bool) :
    channelMutualInfo p (binaryErasureChannel ε hε0 hε1) =
      (1 - ε) * Real.qaryEntropyBase 2 (p true).toReal := by
  rw [binaryErasureChannel_eq_erasureChannel, channelMutualInfo_erasureChannel]
  congr 1
  have hout : channelOutputPMF p (PMF.pure : DiscreteChannel Bool Bool) = p := by
    rw [channelOutputPMF_def, PMF.bind_pure]
  have hcond : (∑ x : Bool, (p x).toReal * pmfShannonEntropyReal (PMF.pure x)) = 0 := by
    simp [pmfShannonEntropyReal_pure]
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
  have hpfalse : (p false).toReal = 1 - (p true).toReal := by linarith
  rw [channelMutualInfo_def, hout, hcond, sub_zero, pmfShannonEntropyReal_def,
    Fintype.sum_bool, hpfalse, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Upper bound `channelMutualInfo p (binaryErasureChannel ε hε0 hε1) ≤ 1 - ε` for every input
distribution `p : PMF Bool` and every $\varepsilon \in [0, 1]$. -/
theorem channelMutualInfo_binaryErasureChannel_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p : PMF Bool) :
    channelMutualInfo p (binaryErasureChannel ε hε0 hε1) ≤ 1 - ε := by
  rw [channelMutualInfo_binaryErasureChannel]
  have hq0 : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
  have hq1 : (p true).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one true)
  exact mul_le_of_le_one_right (sub_nonneg.mpr hε1)
    (Real.qaryEntropyBase_le_one (by decide) hq0 hq1)

/-- Uniform input `PMF.uniformFintype Bool` achieves mutual information `1 - ε` across
`binaryErasureChannel ε hε0 hε1`. -/
theorem channelMutualInfo_uniformFintype_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    channelMutualInfo (PMF.uniformFintype Bool) (binaryErasureChannel ε hε0 hε1) = 1 - ε := by
  rw [channelMutualInfo_binaryErasureChannel]
  have hunif : (PMF.uniformFintype Bool true).toReal = 1 / 2 := by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  rw [hunif, Real.qaryEntropyBase_two_half, mul_one]

/-- **Information capacity of the binary erasure channel**:
$C(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon$ for every $\varepsilon \in [0, 1]$. -/
theorem infoCapacity_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    infoCapacity (binaryErasureChannel ε hε0 hε1) = 1 - ε :=
  infoCapacity_erasureChannel_pure ε hε0 hε1

/-- **Operational maximum-error capacity of the binary erasure channel**:
$C_{\max}(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon$ for every $\varepsilon \in [0, 1]$. -/
theorem operationalMaxCapacity_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    operationalMaxCapacity (binaryErasureChannel ε hε0 hε1) = 1 - ε :=
  operationalMaxCapacity_erasureChannel_pure ε hε0 hε1

/-- **Operational average-error capacity of the binary erasure channel**:
$C_{\mathrm{avg}}(\mathrm{BEC}(\varepsilon)) = 1 - \varepsilon$ for every $\varepsilon \in [0, 1]$.
-/
theorem operationalAvgCapacity_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    operationalAvgCapacity (binaryErasureChannel ε hε0 hε1) = 1 - ε :=
  (operationalAvgCapacity_eq_infoCapacity _).trans
    (infoCapacity_binaryErasureChannel ε hε0 hε1)

/-- Every rate `0 ≤ R < 1 - ε` is achievable under maximum block error on
`binaryErasureChannel ε hε0 hε1`. -/
theorem isAchievableMaxRate_binaryErasureChannel_of_lt {ε R : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR0 : 0 ≤ R) (hR : R < 1 - ε) :
    IsAchievableMaxRate (binaryErasureChannel ε hε0 hε1) R :=
  isAchievableMaxRate_of_lt_infoCapacity hR0
    ((infoCapacity_binaryErasureChannel ε hε0 hε1).symm ▸ hR)

/-- Every rate `0 ≤ R < 1 - ε` is achievable under average block error on
`binaryErasureChannel ε hε0 hε1`. -/
theorem isAchievableAvgRate_binaryErasureChannel_of_lt {ε R : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR0 : 0 ≤ R) (hR : R < 1 - ε) :
    IsAchievableAvgRate (binaryErasureChannel ε hε0 hε1) R :=
  (isAchievableMaxRate_binaryErasureChannel_of_lt hε0 hε1 hR0 hR).isAchievableAvgRate

/-- Concrete positive-rate maximum-error achievability witness on $\mathrm{BEC}(1/2)$ at rate
$R = 1/4 < 1 - 1/2$. -/
theorem isAchievableMaxRate_binaryErasureChannel_quarter (h0 : (0 : ℝ) ≤ 1 / 2)
    (h1 : (1 / 2 : ℝ) ≤ 1) :
    IsAchievableMaxRate (binaryErasureChannel (1 / 2) h0 h1) (1 / 4) :=
  isAchievableMaxRate_binaryErasureChannel_of_lt h0 h1 (by norm_num) (by norm_num)

/-- Concrete positive-rate average-error achievability witness on $\mathrm{BEC}(1/2)$ at rate
$R = 1/4 < 1 - 1/2$. -/
theorem isAchievableAvgRate_binaryErasureChannel_quarter (h0 : (0 : ℝ) ≤ 1 / 2)
    (h1 : (1 / 2 : ℝ) ≤ 1) :
    IsAchievableAvgRate (binaryErasureChannel (1 / 2) h0 h1) (1 / 4) :=
  (isAchievableMaxRate_binaryErasureChannel_quarter h0 h1).isAchievableAvgRate

/-- `PMF.uniformFintype Bool` is a capacity-achieving input distribution for
`binaryErasureChannel ε hε0 hε1`. -/
theorem uniformFintype_mem_optimalInputSet_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    PMF.uniformFintype Bool ∈ optimalInputSet (binaryErasureChannel ε hε0 hε1) := by
  rw [mem_optimalInputSet_iff, channelMutualInfo_uniformFintype_binaryErasureChannel,
    infoCapacity_binaryErasureChannel]

/-- For every non-degenerate erasure probability `ε < 1`, `PMF.uniformFintype Bool` is the unique
capacity-achieving input distribution for `binaryErasureChannel`. -/
theorem eq_uniformFintype_of_mem_optimalInputSet_binaryErasureChannel {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {p : PMF Bool}
    (hp : p ∈ optimalInputSet (binaryErasureChannel ε hε0 hε1.le)) :
    p = PMF.uniformFintype Bool := by
  rw [mem_optimalInputSet_iff, channelMutualInfo_binaryErasureChannel,
    infoCapacity_binaryErasureChannel] at hp
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.ne'
  have hent : Real.qaryEntropyBase 2 (p true).toReal = 1 :=
    mul_left_cancel₀ h1ε (by simpa using hp)
  have hq0 : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
  have hq1 : (p true).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one true)
  have htrue : (p true).toReal = 1 / 2 := by
    by_contra hne
    have hlt : Real.qaryEntropyBase 2 (p true).toReal < 1 :=
      Real.qaryEntropyBase_lt_one (by decide) hq0 hq1 (by norm_num [hne])
    linarith
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
  have hfalse : (p false).toReal = 1 / 2 := by linarith
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x)
    ((PMF.uniformFintype Bool).apply_ne_top x)).mp
  cases x <;> simp [htrue, hfalse]

end Capacity

/-! ### Memoryless erasure noise process and pushforward coupling -/

section ErasureNoise

private lemma toPMF_bernoulliMeasure_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false
        ⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩).toPMF b =
      ENNReal.ofReal (if b then ε else 1 - ε) := by
  rw [MeasureTheory.Measure.toPMF_apply]
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem
      (⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩ : unitInterval) (measurableSet_singleton false)
      (by decide) rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hε1)]
    rfl
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem
      (⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩ : unitInterval) (measurableSet_singleton true)
      rfl (by decide)]
    simp only [↓reduceIte, ENNReal.ofReal_eq_coe_nnreal hε0]
    rfl

/-- Independent identically distributed Bernoulli($\varepsilon$) erasure-mask probability mass
function on `Fin n → Bool`, where `e i = true` indicates that channel use `i` is erased
(with probability $\varepsilon$) and `e i = false` indicates uncorrupted transmission (with
probability $1 - \varepsilon$). -/
@[expose] def becNoisePMF (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Fin n → Bool) :=
  PMF.pi fun _ : Fin n ↦
    (ProbabilityTheory.bernoulliMeasure true false
      ⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩).toPMF

/-- Definitional unfolding of `becNoisePMF`. -/
lemma becNoisePMF_def (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    becNoisePMF n ε hε0 hε1 =
      PMF.pi fun _ : Fin n ↦
        (ProbabilityTheory.bernoulliMeasure true false
          ⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩).toPMF := rfl

/-- Pointwise evaluation of `becNoisePMF n ε hε0 hε1` at erasure pattern `e : Fin n → Bool`. -/
@[simp, grind =]
theorem becNoisePMF_apply (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (e : Fin n → Bool) :
    becNoisePMF n ε hε0 hε1 e =
      ∏ i : Fin n, ENNReal.ofReal (if e i then ε else 1 - ε) := by
  rw [becNoisePMF_def, PMF.pi_apply]
  exact Finset.prod_congr rfl fun i _ ↦ toPMF_bernoulliMeasure_apply ε hε0 hε1 (e i)

/-- Real-valued pointwise probability of erasure pattern `e : Fin n → Bool` under
`becNoisePMF n ε hε0 hε1`. -/
theorem toReal_becNoisePMF_apply (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (e : Fin n → Bool) :
    (becNoisePMF n ε hε0 hε1 e).toReal = ∏ i : Fin n, if e i then ε else 1 - ε := by
  rw [becNoisePMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- At erasure probability `ε = 0`, `becNoisePMF` concentrates on the all-`false`
(no-erasure) mask. -/
theorem becNoisePMF_zero (n : ℕ) (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) ≤ 1) :
    becNoisePMF n 0 h0 h1 = PMF.pure (fun _ : Fin n ↦ false) := by
  ext e
  by_cases he : e = fun _ : Fin n ↦ false
  · subst he; simp [PMF.pure_apply]
  · have hex : ∃ i : Fin n, e i ≠ false := by
      by_contra hall
      push Not at hall
      exact he (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_true : e i₀ = true := Bool.eq_true_of_ne_false hi₀
    rw [becNoisePMF_apply, PMF.pure_apply, ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀_true])

/-- At erasure probability `ε = 1`, `becNoisePMF` concentrates on the all-`true`
(full-erasure) mask. -/
theorem becNoisePMF_one (n : ℕ) (h0 : (0 : ℝ) ≤ 1) (h1 : (1 : ℝ) ≤ 1) :
    becNoisePMF n 1 h0 h1 = PMF.pure (fun _ : Fin n ↦ true) := by
  ext e
  by_cases he : e = fun _ : Fin n ↦ true
  · subst he; simp [PMF.pure_apply]
  · have hex : ∃ i : Fin n, e i ≠ true := by
      by_contra hall
      push Not at hall
      exact he (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_false : e i₀ = false := Bool.eq_false_of_ne_true hi₀
    rw [becNoisePMF_apply, PMF.pure_apply, ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀_false])

/-- Pushing forward a single Bernoulli($\varepsilon$) erasure indicator along
`fun b ↦ if b then none else some x` recovers `binaryErasureChannel ε hε0 hε1 x`. -/
theorem map_erasure_bernoulli (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false
        ⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩).toPMF.map
        (fun b : Bool ↦ if b then (none : Option Bool) else some x) =
      binaryErasureChannel ε hε0 hε1 x := by
  ext y
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    toPMF_bernoulliMeasure_apply ε hε0 hε1 true, toPMF_bernoulliMeasure_apply ε hε0 hε1 false]
  cases y with
  | none => simp
  | some b =>
    by_cases hbx : b = x
    · subst hbx; simp
    · simp [hbx]

private lemma map_pi_coord {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi p).map (fun x i ↦ f i (x i)) = PMF.pi fun i ↦ (p i).map (f i) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  have hrhs : (∏ i : ι, ((p i).map (f i)) (y i)) =
      ∑ x : ∀ i, α i, ∏ i : ι, if y i = f i (x i) then p i (x i) else 0 := by
    have hcoord : ∀ i : ι, ((p i).map (f i)) (y i) =
        ∑ a : α i, if y i = f i a then p i a else 0 := fun i ↦ by
      rw [PMF.map_apply, tsum_fintype]
    simp_rw [hcoord]
    exact Fintype.prod_sum fun i (a : α i) ↦ if y i = f i a then p i a else 0
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hy : y = fun i ↦ f i (x i)
  · subst hy; simp [PMF.pi_apply]
  · have hex : ∃ i : ι, y i ≠ f i (x i) := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : (if y i₀ = f i₀ (x i₀) then p i₀ (x i₀) else (0 : ℝ≥0∞)) = 0 :=
      ite_eq_right hi₀
    have hprod0 : (∏ i : ι, if y i = f i (x i) then p i (x i) else (0 : ℝ≥0∞)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    rw [ite_eq_right hy, hprod0]

/-- Pushing forward the $n$-fold memoryless erasure noise `becNoisePMF n ε hε0 hε1` along the
coordinatewise erasure map `fun e i ↦ if e i then none else some (x i)` recovers the $n$-fold
memoryless channel extension `dmcExtend n (binaryErasureChannel ε hε0 hε1) x`. -/
theorem map_erasureVec_becNoisePMF (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin n → Bool) :
    (becNoisePMF n ε hε0 hε1).map
        (fun e i ↦ if e i then (none : Option Bool) else some (x i)) =
      dmcExtend n (binaryErasureChannel ε hε0 hε1) x := by
  rw [becNoisePMF_def]
  refine (map_pi_coord (fun _ : Fin n ↦
    (ProbabilityTheory.bernoulliMeasure true false
      ⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩).toPMF)
    (fun i (b : Bool) ↦ if b then (none : Option Bool) else some (x i))).trans ?_
  rw [dmcExtend_def]
  exact congrArg PMF.pi (funext fun i ↦ map_erasure_bernoulli ε hε0 hε1 (x i))

/-- Marginal distribution of coordinate `i : Fin n` under `becNoisePMF n ε hε0 hε1`. -/
theorem map_eval_becNoisePMF (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin n) :
    (becNoisePMF n ε hε0 hε1).map (fun e ↦ e i) =
      (ProbabilityTheory.bernoulliMeasure true false
        ⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩).toPMF := by
  classical
  ext a
  rw [becNoisePMF_def, PMF.map_apply, tsum_fintype]
  let eqv : (Bool × ∀ j : {j // j ≠ i}, Bool) ≃ (Fin n → Bool) :=
    (Equiv.piSplitAt i fun _ ↦ Bool).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  set q := (ProbabilityTheory.bernoulliMeasure true false
    ⟨ε, (⟨hε0, hε1⟩ : ε ∈ unitInterval)⟩).toPMF
  have hprod : ∀ (b : Bool) (g : ∀ j : {j // j ≠ i}, Bool),
      PMF.pi (fun _ : Fin n ↦ q) (eqv (b, g)) =
        q b * PMF.pi (fun _ : {j // j ≠ i} ↦ q) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
        invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.val = g j := by simp [eqv, j.property]
    change q (eqv (b, g) j.val) = q (g j)
    rw [hj]
  have hpi_sum : (∑ g : ∀ j : {j // j ≠ i}, Bool, PMF.pi (fun _ : {j // j ≠ i} ↦ q) g) = 1 :=
    (tsum_fintype _).symm.trans (PMF.pi fun _ : {j // j ≠ i} ↦ q).tsum_coe
  have hi : ∀ (b : Bool) (g : ∀ j : {j // j ≠ i}, Bool), eqv (b, g) i = b := fun b g ↦ by
    simp [eqv]
  have hrow : ∀ b : Bool,
      (∑ g : ∀ j : {j // j ≠ i}, Bool,
        @ite ℝ≥0∞ (a = eqv (b, g) i) (Classical.propDecidable _)
          (PMF.pi (fun _ : Fin n ↦ q) (eqv (b, g))) 0) =
        if a = b then q b else 0 := fun b ↦ by
    by_cases hab : a = b
    · refine (Finset.sum_congr rfl fun g _ ↦
        (ite_eq_left (hab.trans (hi b g).symm)).trans (hprod b g)).trans ?_
      rw [← Finset.mul_sum, hpi_sum, mul_one]
      exact (ite_eq_left (α := ℝ≥0∞) hab).symm
    · refine (Finset.sum_congr rfl fun g _ ↦
        ite_eq_right ((hi b g).symm ▸ hab)).trans ?_
      rw [Finset.sum_const_zero]
      exact (ite_eq_right (α := ℝ≥0∞) hab).symm
  refine (Finset.sum_congr rfl fun b _ ↦ hrow b).trans ?_
  rw [Finset.sum_eq_single a]
  · exact ite_eq_left (α := ℝ≥0∞) rfl
  · intro b _ hb; exact ite_eq_right (α := ℝ≥0∞) hb.symm
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

end ErasureNoise

end InformationTheory

end
