module

public import PaperLib.Probability.Ergodic.MarkovErgodic
public import TauCeti.Probability.Kernel.PMF

import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Markov Dynamics and Joint Stationary Law of Bufferless $Ber/Geo/1/1$ Updating

Two-dimensional state space, transition kernel, counting-measure irreducibility, cancellation-free
joint stationary distribution, and uniqueness of the invariant probability measure for a
discrete-time bufferless status updating system ($Ber/Geo/1/1$) with Bernoulli arrival rate $p$ and
geometric service rate $\gamma$:

- `ProbabilityTheory.DiscreteAoIState`, `ProbabilityTheory.discreteAoIStateEquiv`,
  `ProbabilityTheory.discreteAoIStateSigmaEquiv`, `ProbabilityTheory.DiscreteAoIState.mkEmpty`,
  `ProbabilityTheory.DiscreteAoIState.mkBusy`: two-dimensional age state vector $(n, m)$ with
  $n > m \ge 0$.
- `ProbabilityTheory.berGeo11Transition`, `ProbabilityTheory.hasSum_berGeo11Transition`,
  `ProbabilityTheory.berGeo11PMF`, `ProbabilityTheory.berGeo11Kernel`,
  `ProbabilityTheory.berGeo11PathLaw`, `ProbabilityTheory.isIrreducible_berGeo11Kernel`:
  bufferless $Ber/Geo/1/1$ transition dynamics and irreducibility across the full open unit
  square $0 < p < 1$, $0 < \gamma < 1$.
- `ProbabilityTheory.berGeo11Stationary`, `ProbabilityTheory.sub_mul_sum_range_one_sub_pow`,
  `ProbabilityTheory.hasSum_berGeo11Stationary`, `ProbabilityTheory.berGeo11StationaryPMF`,
  `ProbabilityTheory.berGeo11StationaryMeasure`, `ProbabilityTheory.invariant_berGeo11Kernel`,
  `ProbabilityTheory.eq_berGeo11StationaryMeasure_of_invariant`: cancellation-free joint stationary
  distribution (including along the diagonal $p = \gamma$), kernel invariance, and uniqueness.

## References

* Jixiang Zhang, Yinfei Xu, *On Discrete Age of Information of Infinite Size Status Updating
  System*, arXiv:2204.11532 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section StateSpace

/-- Two-dimensional state vector `(n, m)` of a bufferless status updating system, where `n` is the
receiver's current Age of Information (`n ≥ 1`) and `m` is the age of the packet currently in
service (`0 ≤ m < n`, with `m = 0` denoting an idle server). -/
@[ext]
structure DiscreteAoIState where
  /-- Current Age of Information `n ≥ 1` at the receiver. -/
  aoi : ℕ
  /-- Current age `m` of the packet in service (`0` when the server is idle). -/
  serviceAge : ℕ
  /-- Strict invariant `m < n` ensuring the packet in service is strictly fresher than the last
  delivered packet. -/
  serviceAge_lt_aoi : serviceAge < aoi
  deriving DecidableEq

/-- Canonical equivalence between `DiscreteAoIState` and `{ x : ℕ × ℕ // x.2 < x.1 }`. -/
def discreteAoIStateEquiv : DiscreteAoIState ≃ { x : ℕ × ℕ // x.2 < x.1 } where
  toFun s := ⟨(s.aoi, s.serviceAge), s.serviceAge_lt_aoi⟩
  invFun x := ⟨x.val.1, x.val.2, x.property⟩
  left_inv s := by cases s; rfl
  right_inv x := by rcases x with ⟨⟨a, b⟩, h⟩; rfl

/-- Forward evaluation of `discreteAoIStateEquiv`. -/
@[simp, grind =]
lemma discreteAoIStateEquiv_apply (s : DiscreteAoIState) :
    discreteAoIStateEquiv s = ⟨(s.aoi, s.serviceAge), s.serviceAge_lt_aoi⟩ := rfl

/-- Inverse evaluation of `discreteAoIStateEquiv`. -/
@[simp, grind =]
lemma discreteAoIStateEquiv_symm_apply (x : { x : ℕ × ℕ // x.2 < x.1 }) :
    discreteAoIStateEquiv.symm x = ⟨x.val.1, x.val.2, x.property⟩ := rfl

/-- Canonical equivalence decomposing `DiscreteAoIState` into column index `m : ℕ` and vertical
offset `k : ℕ` (`n = k + m + 1`). -/
def discreteAoIStateSigmaEquiv : DiscreteAoIState ≃ Σ _ : ℕ, ℕ where
  toFun x := ⟨x.serviceAge, x.aoi - x.serviceAge - 1⟩
  invFun p := ⟨p.2 + p.1 + 1, p.1, by omega⟩
  left_inv x := by
    rcases x with ⟨xa, _, hxm⟩
    exact DiscreteAoIState.ext (by dsimp only; omega) rfl
  right_inv p := by
    rcases p with ⟨_, k⟩
    dsimp only
    congr 1
    omega

/-- Forward evaluation of `discreteAoIStateSigmaEquiv`. -/
@[simp, grind =]
lemma discreteAoIStateSigmaEquiv_apply (x : DiscreteAoIState) :
    discreteAoIStateSigmaEquiv x = ⟨x.serviceAge, x.aoi - x.serviceAge - 1⟩ := rfl

/-- Inverse evaluation of `discreteAoIStateSigmaEquiv` on `⟨m, k⟩`. -/
@[simp, grind =]
lemma discreteAoIStateSigmaEquiv_symm_mk (m k : ℕ) :
    discreteAoIStateSigmaEquiv.symm ⟨m, k⟩ = ⟨k + m + 1, m, by omega⟩ := rfl

/-- `DiscreteAoIState` is countable via `discreteAoIStateEquiv`. -/
instance instCountableDiscreteAoIState : Countable DiscreteAoIState :=
  Countable.of_equiv _ discreteAoIStateEquiv.symm

/-- Discrete measurable space structure on `DiscreteAoIState`. -/
instance instMeasurableSpaceDiscreteAoIState : MeasurableSpace DiscreteAoIState := ⊤

/-- Every singleton in `DiscreteAoIState` is measurable. -/
instance instMeasurableSingletonClassDiscreteAoIState :
    MeasurableSingletonClass DiscreteAoIState :=
  ⟨fun _ ↦ trivial⟩

namespace DiscreteAoIState

/-- Every `DiscreteAoIState` satisfies `1 ≤ x.aoi`. -/
lemma one_le_aoi (x : DiscreteAoIState) : 1 ≤ x.aoi :=
  lt_of_le_of_lt (Nat.zero_le _) x.serviceAge_lt_aoi

/-- Idle-server state `(n, 0)` with current AoI `n ≥ 1`. -/
def mkEmpty (n : ℕ) (hn : 1 ≤ n) : DiscreteAoIState :=
  ⟨n, 0, hn⟩

/-- Definitional equation for `DiscreteAoIState.mkEmpty`. -/
lemma mkEmpty_def (n : ℕ) (hn : 1 ≤ n) : mkEmpty n hn = ⟨n, 0, hn⟩ := rfl

/-- AoI coordinate of `DiscreteAoIState.mkEmpty`. -/
@[simp, grind =]
lemma mkEmpty_aoi (n : ℕ) (hn : 1 ≤ n) : (mkEmpty n hn).aoi = n := rfl

/-- Service-age coordinate of `DiscreteAoIState.mkEmpty`. -/
@[simp, grind =]
lemma mkEmpty_serviceAge (n : ℕ) (hn : 1 ≤ n) : (mkEmpty n hn).serviceAge = 0 := rfl

/-- Busy-server state `(n, m)` with AoI `n` and packet-in-service age `m` (`m < n`). -/
def mkBusy (n m : ℕ) (hmn : m < n) : DiscreteAoIState :=
  ⟨n, m, hmn⟩

/-- Definitional equation for `DiscreteAoIState.mkBusy`. -/
lemma mkBusy_def (n m : ℕ) (hmn : m < n) : mkBusy n m hmn = ⟨n, m, hmn⟩ := rfl

/-- AoI coordinate of `DiscreteAoIState.mkBusy`. -/
@[simp, grind =]
lemma mkBusy_aoi (n m : ℕ) (hmn : m < n) : (mkBusy n m hmn).aoi = n := rfl

/-- Service-age coordinate of `DiscreteAoIState.mkBusy`. -/
@[simp, grind =]
lemma mkBusy_serviceAge (n m : ℕ) (hmn : m < n) : (mkBusy n m hmn).serviceAge = m := rfl

end DiscreteAoIState

end StateSpace

section TransitionKernel

/-- One-step transition probabilities `P((n, m) → (n', m'))` of the bufferless $Ber/Geo/1/1$ age
process with Bernoulli arrival rate `p` and geometric service rate `γ`. When `m ≠ 0`, any new
arrival is blocked and dropped. -/
noncomputable def berGeo11Transition (p γ : ℝ) (x y : DiscreteAoIState) : ℝ :=
  if x.serviceAge = 0 then
    if y.aoi = x.aoi + 1 ∧ y.serviceAge = 0 then 1 - p
    else if y.aoi = x.aoi + 1 ∧ y.serviceAge = 1 then p * (1 - γ)
    else if y.aoi = 1 ∧ y.serviceAge = 0 then p * γ
    else 0
  else
    if y.aoi = x.aoi + 1 ∧ y.serviceAge = x.serviceAge + 1 then 1 - γ
    else if y.aoi = x.serviceAge + 1 ∧ y.serviceAge = 0 then γ
    else 0

/-- Definitional equation for `berGeo11Transition`. -/
lemma berGeo11Transition_def (p γ : ℝ) (x y : DiscreteAoIState) :
    berGeo11Transition p γ x y =
      if x.serviceAge = 0 then
        if y.aoi = x.aoi + 1 ∧ y.serviceAge = 0 then 1 - p
        else if y.aoi = x.aoi + 1 ∧ y.serviceAge = 1 then p * (1 - γ)
        else if y.aoi = 1 ∧ y.serviceAge = 0 then p * γ
        else 0
      else
        if y.aoi = x.aoi + 1 ∧ y.serviceAge = x.serviceAge + 1 then 1 - γ
        else if y.aoi = x.serviceAge + 1 ∧ y.serviceAge = 0 then γ
        else 0 := rfl

/-- Coordinatewise evaluation of `berGeo11Transition` on explicit constructor states. -/
lemma berGeo11Transition_mk (p γ : ℝ) (xa xm : ℕ) (hxm : xm < xa) (ya ym : ℕ) (hym : ym < ya) :
    berGeo11Transition p γ ⟨xa, xm, hxm⟩ ⟨ya, ym, hym⟩ =
      if xm = 0 then
        if ya = xa + 1 ∧ ym = 0 then 1 - p
        else if ya = xa + 1 ∧ ym = 1 then p * (1 - γ)
        else if ya = 1 ∧ ym = 0 then p * γ
        else 0
      else
        if ya = xa + 1 ∧ ym = xm + 1 then 1 - γ
        else if ya = xm + 1 ∧ ym = 0 then γ
        else 0 := rfl

/-- Transition from an idle state `(n, 0)` when no packet arrives (`(n, 0) → (n + 1, 0)`). -/
@[simp, grind =]
lemma berGeo11Transition_empty_idle (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    berGeo11Transition p γ ⟨n, 0, hn⟩ ⟨n + 1, 0, by omega⟩ = 1 - p := by
  simp [berGeo11Transition_def]

/-- Transition from an idle state `(n, 0)` when a packet arrives and stays in service
(`(n, 0) → (n + 1, 1)`). -/
@[simp, grind =]
lemma berGeo11Transition_empty_arrive_stay (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    berGeo11Transition p γ ⟨n, 0, hn⟩ ⟨n + 1, 1, by omega⟩ = p * (1 - γ) := by
  simp [berGeo11Transition_def]

/-- Transition from an idle state `(n, 0)` when a packet arrives and finishes service in one slot
(`(n, 0) → (1, 0)`). -/
@[simp, grind =]
lemma berGeo11Transition_empty_arrive_serve (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    berGeo11Transition p γ ⟨n, 0, hn⟩ ⟨1, 0, by omega⟩ = p * γ := by
  rw [berGeo11Transition_def]
  simp only [↓reduceIte, show (1 : ℕ) ≠ n + 1 by omega, false_and, and_self]

/-- Transition from a busy state `(n, m)` (`1 ≤ m < n`) when service does not complete
(`(n, m) → (n + 1, m + 1)`). -/
@[simp, grind =]
lemma berGeo11Transition_busy_stay (p γ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    berGeo11Transition p γ ⟨n, m, hmn⟩ ⟨n + 1, m + 1, by omega⟩ = 1 - γ := by
  rw [berGeo11Transition_def]
  simp only [show m ≠ 0 by omega, ↓reduceIte, and_self]

/-- Transition from a busy state `(n, m)` (`1 ≤ m < n`) when service completes and the server
becomes idle (`(n, m) → (m + 1, 0)`). -/
@[simp, grind =]
lemma berGeo11Transition_busy_serve (p γ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    berGeo11Transition p γ ⟨n, m, hmn⟩ ⟨m + 1, 0, by omega⟩ = γ := by
  rw [berGeo11Transition_def]
  simp [show m ≠ 0 by omega]

/-- Nonnegativity of `berGeo11Transition` when `p, γ ∈ [0, 1]`. -/
theorem berGeo11Transition_nonneg {p γ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : γ ∈ Set.Icc (0 : ℝ) 1) (x y : DiscreteAoIState) :
    0 ≤ berGeo11Transition p γ x y := by
  rcases hp with ⟨hp0, hp1⟩
  rcases hq with ⟨hq0, hq1⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1q : 0 ≤ 1 - γ := sub_nonneg.mpr hq1
  rw [berGeo11Transition_def]
  split_ifs <;> positivity

private lemma berGeo11Transition_empty_eq_zero {p γ : ℝ} {x y : DiscreteAoIState}
    (hx : x.serviceAge = 0)
    (hy1 : y ≠ ⟨x.aoi + 1, 0, Nat.succ_pos x.aoi⟩)
    (hy2 : y ≠ ⟨x.aoi + 1, 1, Nat.succ_lt_succ x.one_le_aoi⟩)
    (hy3 : y ≠ ⟨1, 0, Nat.one_pos⟩) :
    berGeo11Transition p γ x y = 0 := by
  rw [berGeo11Transition_def]
  simp only [hx, ↓reduceIte]
  have h1 : ¬ (y.aoi = x.aoi + 1 ∧ y.serviceAge = 0) := fun ⟨ha, hs⟩ ↦
    hy1 (DiscreteAoIState.ext ha hs)
  have h2 : ¬ (y.aoi = x.aoi + 1 ∧ y.serviceAge = 1) := fun ⟨ha, hs⟩ ↦
    hy2 (DiscreteAoIState.ext ha hs)
  have h3 : ¬ (y.aoi = 1 ∧ y.serviceAge = 0) := fun ⟨ha, hs⟩ ↦
    hy3 (DiscreteAoIState.ext ha hs)
  simp [h1, h2, h3]

private lemma berGeo11Transition_busy_eq_zero {p γ : ℝ} {x y : DiscreteAoIState}
    (hx : x.serviceAge ≠ 0)
    (hy1 : y ≠ ⟨x.aoi + 1, x.serviceAge + 1, Nat.succ_lt_succ x.serviceAge_lt_aoi⟩)
    (hy2 : y ≠ ⟨x.serviceAge + 1, 0, Nat.succ_pos x.serviceAge⟩) :
    berGeo11Transition p γ x y = 0 := by
  rw [berGeo11Transition_def]
  simp only [hx, ↓reduceIte]
  have h1 : ¬ (y.aoi = x.aoi + 1 ∧ y.serviceAge = x.serviceAge + 1) := fun ⟨ha, hs⟩ ↦
    hy1 (DiscreteAoIState.ext ha hs)
  have h2 : ¬ (y.aoi = x.serviceAge + 1 ∧ y.serviceAge = 0) := fun ⟨ha, hs⟩ ↦
    hy2 (DiscreteAoIState.ext ha hs)
  simp [h1, h2]

/-- Every row of `berGeo11Transition` sums to `1`. -/
theorem hasSum_berGeo11Transition (p γ : ℝ) (x : DiscreteAoIState) :
    HasSum (berGeo11Transition p γ x) 1 := by
  rcases x with ⟨n, m, hmn⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · let y1 : DiscreteAoIState := ⟨n + 1, 0, by omega⟩
    let y2 : DiscreteAoIState := ⟨n + 1, 1, by omega⟩
    let y3 : DiscreteAoIState := ⟨1, 0, by omega⟩
    have hn1 : 1 ≤ n := hmn
    have h12 : y1 ≠ y2 := by
      intro h; have hs := congrArg DiscreteAoIState.serviceAge h; dsimp only [y1, y2] at hs; omega
    have h13 : y1 ≠ y3 := by
      intro h; have ha := congrArg DiscreteAoIState.aoi h; dsimp only [y1, y3] at ha; omega
    have h23 : y2 ≠ y3 := by
      intro h; have ha := congrArg DiscreteAoIState.aoi h; dsimp only [y2, y3] at ha; omega
    have hsum : (∑ y ∈ ({y1, y2, y3} : Finset DiscreteAoIState),
        berGeo11Transition p γ ⟨n, 0, hmn⟩ y) = 1 := by
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp only [y1, y2, y3, berGeo11Transition_empty_idle, berGeo11Transition_empty_arrive_stay,
        berGeo11Transition_empty_arrive_serve]
      ring
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact berGeo11Transition_empty_eq_zero rfl hy.1 hy.2.1 hy.2.2
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let y1 : DiscreteAoIState := ⟨n + 1, m + 1, by omega⟩
    let y2 : DiscreteAoIState := ⟨m + 1, 0, by omega⟩
    have h12 : y1 ≠ y2 := by
      intro h; have hs := congrArg DiscreteAoIState.serviceAge h; dsimp only [y1, y2] at hs; omega
    have hsum : (∑ y ∈ ({y1, y2} : Finset DiscreteAoIState),
        berGeo11Transition p γ ⟨n, m, hmn⟩ y) = 1 := by
      rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      simp only [y1, y2, berGeo11Transition_busy_stay p γ hm1 hmn,
        berGeo11Transition_busy_serve p γ hm1 hmn]
      ring
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact berGeo11Transition_busy_eq_zero hm0 hy.1 hy.2

/-- Each row of `berGeo11Transition` has `tsum` equal to `1`. -/
@[simp]
theorem tsum_berGeo11Transition (p γ : ℝ) (x : DiscreteAoIState) :
    (∑' y : DiscreteAoIState, berGeo11Transition p γ x y) = 1 :=
  (hasSum_berGeo11Transition p γ x).tsum_eq

/-- Row `PMF DiscreteAoIState` of the bufferless $Ber/Geo/1/1$ age process at state `x`. -/
noncomputable def berGeo11PMF (p γ : unitInterval) (x : DiscreteAoIState) :
    PMF DiscreteAoIState :=
  ⟨fun y ↦ ENNReal.ofReal (berGeo11Transition p γ x y),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (berGeo11Transition_nonneg p.property γ.property x)
        (hasSum_berGeo11Transition p γ x).summable,
        tsum_berGeo11Transition, ENNReal.ofReal_one])⟩

/-- Underlying function of `berGeo11PMF`. -/
lemma berGeo11PMF_def (p γ : unitInterval) (x : DiscreteAoIState) :
    (berGeo11PMF p γ x : DiscreteAoIState → ℝ≥0∞) =
      fun y ↦ ENNReal.ofReal (berGeo11Transition p γ x y) := rfl

/-- Pointwise evaluation of `berGeo11PMF`. -/
@[simp, grind =]
lemma berGeo11PMF_apply (p γ : unitInterval) (x y : DiscreteAoIState) :
    berGeo11PMF p γ x y = ENNReal.ofReal (berGeo11Transition p γ x y) := rfl

/-- Canonical Markov transition kernel `Kernel DiscreteAoIState DiscreteAoIState` of the
bufferless $Ber/Geo/1/1$ two-dimensional age process. -/
noncomputable def berGeo11Kernel (p γ : unitInterval) :
    Kernel DiscreteAoIState DiscreteAoIState :=
  Kernel.ofPMF (berGeo11PMF p γ)

/-- Definitional equation for `berGeo11Kernel`. -/
lemma berGeo11Kernel_def (p γ : unitInterval) :
    berGeo11Kernel p γ = Kernel.ofPMF (berGeo11PMF p γ) := rfl

/-- `berGeo11Kernel p γ` is a Markov kernel. -/
instance instIsMarkovKernelBerGeo11Kernel (p γ : unitInterval) :
    IsMarkovKernel (berGeo11Kernel p γ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton extended-real mass of `berGeo11Kernel` at `(x, {y})`. -/
@[simp, grind =]
theorem berGeo11Kernel_apply_singleton (p γ : unitInterval) (x y : DiscreteAoIState) :
    berGeo11Kernel p γ x {y} = ENNReal.ofReal (berGeo11Transition p γ x y) := by
  rw [berGeo11Kernel_def, Kernel.ofPMF_apply_singleton, berGeo11PMF_apply]

/-- Singleton real mass of `berGeo11Kernel` at `(x, {y})`. -/
@[simp, grind =]
theorem berGeo11Kernel_real_singleton (p γ : unitInterval) (x y : DiscreteAoIState) :
    (berGeo11Kernel p γ x).real {y} = berGeo11Transition p γ x y := by
  rw [measureReal_def, berGeo11Kernel_apply_singleton,
    ENNReal.toReal_ofReal (berGeo11Transition_nonneg p.property γ.property x y)]

/-- Path law of the bufferless $Ber/Geo/1/1$ two-dimensional age process started from initial
distribution `ν`. -/
noncomputable def berGeo11PathLaw (ν : Measure DiscreteAoIState) (p γ : unitInterval) :
    Measure (ℕ → DiscreteAoIState) :=
  markovChainLaw ν (berGeo11Kernel p γ)

/-- Definitional equation for `berGeo11PathLaw`. -/
lemma berGeo11PathLaw_def (ν : Measure DiscreteAoIState) (p γ : unitInterval) :
    berGeo11PathLaw ν p γ = markovChainLaw ν (berGeo11Kernel p γ) := rfl

private lemma reaches_berGeo11_empty_to_base {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hq0 : 0 < (γ : ℝ)) (n : ℕ) (hn : 1 ≤ n) :
    (berGeo11Kernel p γ).Reaches ⟨n, 0, hn⟩ ⟨1, 0, by omega⟩ := by
  refine Kernel.reaches_of_pos ?_
  rw [berGeo11Kernel_apply_singleton, ENNReal.ofReal_pos, berGeo11Transition_empty_arrive_serve]
  exact mul_pos hp0 hq0

private lemma reaches_berGeo11_to_base {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hq0 : 0 < (γ : ℝ)) (x : DiscreteAoIState) :
    (berGeo11Kernel p γ).Reaches x ⟨1, 0, by omega⟩ := by
  rcases x with ⟨n, m, hmn⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact reaches_berGeo11_empty_to_base hp0 hq0 n hmn
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    refine Kernel.Reaches.trans (Kernel.reaches_of_pos ?_)
      (reaches_berGeo11_empty_to_base hp0 hq0 (m + 1) (by omega))
    rw [berGeo11Kernel_apply_singleton, ENNReal.ofReal_pos,
      berGeo11Transition_busy_serve p γ hm1 hmn]
    exact hq0

private lemma reaches_berGeo11_base_to_empty {p γ : unitInterval} (hp1 : (p : ℝ) < 1) :
    ∀ k : ℕ, (berGeo11Kernel p γ).Reaches ⟨1, 0, by omega⟩ ⟨k + 1, 0, by omega⟩
  | 0 => Kernel.Reaches.refl _
  | k + 1 => by
    refine (reaches_berGeo11_base_to_empty hp1 k).trans (Kernel.reaches_of_pos ?_)
    rw [berGeo11Kernel_apply_singleton, ENNReal.ofReal_pos, berGeo11Transition_empty_idle]
    exact sub_pos.mpr hp1

private lemma reaches_berGeo11_empty_to_busy {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hq1 : (γ : ℝ) < 1) :
    ∀ m k : ℕ, (berGeo11Kernel p γ).Reaches ⟨k + 1, 0, by omega⟩ ⟨k + m + 1, m, by omega⟩
  | 0, k => Kernel.Reaches.refl _
  | 1, k => by
    refine Kernel.reaches_of_pos ?_
    rw [berGeo11Kernel_apply_singleton, ENNReal.ofReal_pos]
    simpa using mul_pos hp0 (sub_pos.mpr hq1)
  | m + 2, k => by
    refine (reaches_berGeo11_empty_to_busy hp0 hq1 (m + 1) k).trans (Kernel.reaches_of_pos ?_)
    rw [berGeo11Kernel_apply_singleton, ENNReal.ofReal_pos]
    have h1 := berGeo11Transition_busy_stay (p : ℝ) (γ : ℝ) (n := k + (m + 1) + 1) (m := m + 1)
      (by omega) (by omega)
    have heq : (⟨k + (m + 1) + 1 + 1, m + 1 + 1, by omega⟩ : DiscreteAoIState) =
        ⟨k + (m + 2) + 1, m + 2, by omega⟩ := DiscreteAoIState.ext (by dsimp only; omega) rfl
    rw [heq] at h1
    rw [h1]
    exact sub_pos.mpr hq1

/-- Counting-measure irreducibility of `berGeo11Kernel` whenever `0 < p < 1` and `0 < γ < 1`. -/
theorem isIrreducible_berGeo11Kernel {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    Kernel.IsIrreducible Measure.count (berGeo11Kernel p γ) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  have h1 := reaches_berGeo11_to_base hp0 hq0 x
  rcases y with ⟨n, m, hmn⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show m + 1 ≤ n by omega)
  have h2 := (reaches_berGeo11_base_to_empty hp1 k).trans
    (reaches_berGeo11_empty_to_busy hp0 hq1 m k)
  have hy : (⟨k + m + 1, m, by omega⟩ : DiscreteAoIState) = ⟨n, m, hmn⟩ :=
    DiscreteAoIState.ext (by dsimp only; omega) rfl
  rw [hy] at h2
  exact h1.trans h2

end TransitionKernel

section StationaryDistribution

/-- Cancellation-free joint stationary weight `π(n, m)` (`n > m ≥ 0`) of the bufferless
$Ber/Geo/1/1$ age process, valid across all `0 < p < 1`, `0 < γ < 1` (including `p = γ`). -/
noncomputable def berGeo11Stationary (p γ : ℝ) (x : DiscreteAoIState) : ℝ :=
  let c := p * γ ^ 2 / (p + γ - p * γ)
  let conv := ∑ j ∈ Finset.range (x.aoi - x.serviceAge),
    (1 - p) ^ j * (1 - γ) ^ (x.aoi - x.serviceAge - 1 - j)
  if x.serviceAge = 0 then c * conv else c * conv * (p * (1 - γ) ^ x.serviceAge)

/-- Definitional equation for `berGeo11Stationary`. -/
lemma berGeo11Stationary_def (p γ : ℝ) (x : DiscreteAoIState) :
    berGeo11Stationary p γ x =
      let c := p * γ ^ 2 / (p + γ - p * γ)
      let conv := ∑ j ∈ Finset.range (x.aoi - x.serviceAge),
        (1 - p) ^ j * (1 - γ) ^ (x.aoi - x.serviceAge - 1 - j)
      if x.serviceAge = 0 then c * conv else c * conv * (p * (1 - γ) ^ x.serviceAge) := rfl

/-- Evaluation of `berGeo11Stationary` at an idle state `(n, 0)` (`n ≥ 1`). -/
@[simp, grind =]
lemma berGeo11Stationary_empty (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    berGeo11Stationary p γ ⟨n, 0, hn⟩ =
      (p * γ ^ 2 / (p + γ - p * γ)) *
        ∑ j ∈ Finset.range n, (1 - p) ^ j * (1 - γ) ^ (n - 1 - j) := by
  simp [berGeo11Stationary_def]

/-- Evaluation of `berGeo11Stationary` at a busy state `(n, m)` (`1 ≤ m < n`). -/
@[simp, grind =]
lemma berGeo11Stationary_busy (p γ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    berGeo11Stationary p γ ⟨n, m, hmn⟩ =
      (p * γ ^ 2 / (p + γ - p * γ)) *
        (∑ j ∈ Finset.range (n - m), (1 - p) ^ j * (1 - γ) ^ (n - m - 1 - j)) *
        (p * (1 - γ) ^ m) := by
  rw [berGeo11Stationary_def]
  simp [show m ≠ 0 by omega]

/-- Factorization `π(n, m) = π(n - m, 0) * p * (1 - γ) ^ m` for busy states `1 ≤ m < n`. -/
lemma berGeo11Stationary_busy_eq_empty_mul (p γ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    berGeo11Stationary p γ ⟨n, m, hmn⟩ =
      berGeo11Stationary p γ ⟨n - m, 0, by omega⟩ * p * (1 - γ) ^ m := by
  rw [berGeo11Stationary_busy p γ hm hmn, berGeo11Stationary_empty p γ (n - m) (by omega)]
  ring

/-- Polynomial difference identity
`(γ - p) * ∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - 1 - j) = (1 - p) ^ k - (1 - γ) ^ k`.
-/
theorem sub_mul_sum_range_one_sub_pow (p γ : ℝ) (k : ℕ) :
    (γ - p) * ∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - 1 - j) =
      (1 - p) ^ k - (1 - γ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift : (∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - j)) =
        (1 - γ) * ∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [hshift]
    linear_combination (1 - γ) * ih

/-- Closed-form idle-state stationary probability `π(n, 0)` when `γ ≠ p`. -/
theorem berGeo11Stationary_empty_eq_of_ne {p γ : ℝ} (hgp : γ ≠ p) (n : ℕ) (hn : 1 ≤ n) :
    berGeo11Stationary p γ ⟨n, 0, hn⟩ =
      p * γ ^ 2 * ((1 - p) ^ n - (1 - γ) ^ n) / ((p + γ - p * γ) * (γ - p)) := by
  rw [berGeo11Stationary_empty]
  have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
  have hid := sub_mul_sum_range_one_sub_pow p γ n
  have hsum : (∑ j ∈ Finset.range n, (1 - p) ^ j * (1 - γ) ^ (n - 1 - j)) =
      ((1 - p) ^ n - (1 - γ) ^ n) / (γ - p) := by
    rw [eq_div_iff hgp', mul_comm]
    exact hid
  rw [hsum, div_mul_div_comm]

/-- Closed-form busy-state stationary probability `π(n, m)` (`1 ≤ m < n`) when `γ ≠ p`. -/
theorem berGeo11Stationary_busy_eq_of_ne {p γ : ℝ} (hgp : γ ≠ p) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    berGeo11Stationary p γ ⟨n, m, hmn⟩ =
      (p * γ) ^ 2 * (1 - γ) ^ m * ((1 - p) ^ (n - m) - (1 - γ) ^ (n - m)) /
        ((p + γ - p * γ) * (γ - p)) := by
  rw [berGeo11Stationary_busy_eq_empty_mul p γ hm hmn,
    berGeo11Stationary_empty_eq_of_ne hgp (n - m) (by omega)]
  ring

private lemma add_sub_mul_pos {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) :
    0 < p + γ - p * γ := by
  nlinarith

/-- Strict positivity of `berGeo11Stationary p γ x` for all `0 < p < 1` and `0 < γ < 1`. -/
theorem berGeo11Stationary_pos {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1)
    (x : DiscreteAoIState) :
    0 < berGeo11Stationary p γ x := by
  have hden : 0 < p + γ - p * γ := add_sub_mul_pos hp0 hp1 hq0
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - γ := sub_pos.mpr hq1
  have hconv : ∀ k : ℕ, 1 ≤ k →
      0 < ∑ j ∈ Finset.range k, (1 - p) ^ j * (1 - γ) ^ (k - 1 - j) := by
    intro k hk
    refine Finset.sum_pos (fun j _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rcases x with ⟨n, m, hmn⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [berGeo11Stationary_empty]
    exact mul_pos (by positivity) (hconv n hmn)
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [berGeo11Stationary_busy p γ hm1 hmn]
    exact mul_pos (mul_pos (by positivity) (hconv (n - m) (by omega))) (by positivity)

/-- Nonnegativity of `berGeo11Stationary p γ x` for `0 < p < 1` and `0 < γ < 1`. -/
theorem berGeo11Stationary_nonneg {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1)
    (x : DiscreteAoIState) :
    0 ≤ berGeo11Stationary p γ x :=
  (berGeo11Stationary_pos hp0 hp1 hq0 hq1 x).le

private def antidiagSigmaEquiv : (ℕ × ℕ) ≃ Σ k : ℕ, Fin (k + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun s := ⟨s.2.val, s.1 - s.2.val⟩
  left_inv := by
    rintro ⟨j, i⟩
    exact Prod.ext rfl (by dsimp only; omega)
  right_inv := by
    rintro ⟨k, ⟨j, hj⟩⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hj)
    dsimp only
    rw [Nat.add_sub_cancel_left]

private lemma hasSum_prod_geom {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun p : ℕ × ℕ ↦ a ^ p.1 * b ^ p.2) ((1 - a)⁻¹ * (1 - b)⁻¹) :=
  (hasSum_geometric_of_lt_one ha0 ha1).mul (hasSum_geometric_of_lt_one hb0 hb1)
    ((summable_geometric_of_lt_one ha0 ha1).mul_of_nonneg
      (summable_geometric_of_lt_one hb0 hb1) (fun _ ↦ pow_nonneg ha0 _)
      (fun _ ↦ pow_nonneg hb0 _))

/-- Cauchy-product geometric convolution sum
`∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * (1 - γ) ^ (k - j) = 1 / (p * γ)`
for all `0 < p < 1` and `0 < γ < 1`. -/
theorem hasSum_conv_one_sub_pow {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * (1 - γ) ^ (k - j))
      (1 / (p * γ)) := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have h1p1 : 1 - p < 1 := sub_lt_self 1 hp0
  have h1q0 : 0 ≤ 1 - γ := sub_nonneg.mpr hq1.le
  have h1q1 : 1 - γ < 1 := sub_lt_self 1 hq0
  have hprod := hasSum_prod_geom h1p0 h1p1 h1q0 h1q1
  have hval : (1 - (1 - p))⁻¹ * (1 - (1 - γ))⁻¹ = 1 / (p * γ) := by
    rw [sub_sub_cancel, sub_sub_cancel]
    field_simp [hp0.ne', hq0.ne']
  rw [hval] at hprod
  have hprod' : HasSum
      ((fun s : Σ k : ℕ, Fin (k + 1) ↦ (1 - p) ^ s.2.val * (1 - γ) ^ (s.1 - s.2.val)) ∘
        antidiagSigmaEquiv)
      (1 / (p * γ)) := by
    refine hprod.congr_fun fun ⟨j, i⟩ ↦ ?_
    change (1 - p) ^ j * (1 - γ) ^ (j + i - j) = (1 - p) ^ j * (1 - γ) ^ i
    rw [Nat.add_sub_cancel_left]
  rw [antidiagSigmaEquiv.hasSum_iff] at hprod'
  have hsigma := hprod'.sigma fun k ↦ hasSum_fintype _
  refine hsigma.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← Fin.sum_univ_eq_sum_range]

private lemma hasSum_berGeo11Stationary_col {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ berGeo11Stationary p γ ⟨k + m + 1, m, by omega⟩)
      (if m = 0 then γ / (p + γ - p * γ)
       else p * γ * (1 - γ) ^ m / (p + γ - p * γ)) := by
  have hden : p + γ - p * γ ≠ 0 := (add_sub_mul_pos hp0 hp1 hq0).ne'
  have hconv := hasSum_conv_one_sub_pow hp0 hp1 hq0 hq1
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte]
    have hmul := hconv.mul_left (p * γ ^ 2 / (p + γ - p * γ))
    have hval : (p * γ ^ 2 / (p + γ - p * γ)) * (1 / (p * γ)) = γ / (p + γ - p * γ) := by
      field_simp [hp0.ne', hq0.ne', hden]
    rw [hval] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    have hst : (⟨k + 0 + 1, 0, by omega⟩ : DiscreteAoIState) = ⟨k + 1, 0, by omega⟩ :=
      DiscreteAoIState.ext (show k + 0 + 1 = k + 1 by omega) rfl
    rw [hst, berGeo11Stationary_empty]
    simp only [Nat.add_sub_cancel]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    simp only [hm0, ↓reduceIte]
    have hmul := hconv.mul_left (p * γ ^ 2 / (p + γ - p * γ) * (p * (1 - γ) ^ m))
    have hval : (p * γ ^ 2 / (p + γ - p * γ) * (p * (1 - γ) ^ m)) * (1 / (p * γ)) =
        p * γ * (1 - γ) ^ m / (p + γ - p * γ) := by
      field_simp [hp0.ne', hq0.ne', hden]
    rw [hval] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [berGeo11Stationary_busy p γ hm1 (by omega)]
    have hexp2 : k + m + 1 - m - 1 = k := by omega
    have hexp1 : k + m + 1 - m = k + 1 := by omega
    rw [hexp2, hexp1]
    ring

/-- Total probability mass of `berGeo11Stationary` over all states `(n, m)` with `n > m ≥ 0`
equals `1` (`HasSum` form). -/
theorem hasSum_berGeo11Stationary {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    HasSum (berGeo11Stationary p γ) 1 := by
  have hden : p + γ - p * γ ≠ 0 := (add_sub_mul_pos hp0 hp1 hq0).ne'
  rw [← discreteAoIStateSigmaEquiv.symm.hasSum_iff]
  let colSum : ℕ → ℝ := fun m ↦
    if m = 0 then γ / (p + γ - p * γ) else p * γ * (1 - γ) ^ m / (p + γ - p * γ)
  have hcol_has : ∀ m : ℕ,
      HasSum (fun k : ℕ ↦ (berGeo11Stationary p γ ∘ discreteAoIStateSigmaEquiv.symm) ⟨m, k⟩)
        (colSum m) := fun m ↦ by
    simpa [Function.comp_def, colSum] using hasSum_berGeo11Stationary_col hp0 hp1 hq0 hq1 m
  have hgeom : HasSum (fun m : ℕ ↦ (1 - γ) ^ m) (1 / γ) := by
    simpa [one_div, sub_sub_cancel] using
      hasSum_geometric_of_lt_one (sub_nonneg.mpr hq1.le) (sub_lt_self 1 hq0)
  have houter : HasSum colSum 1 := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have h0 : colSum 0 = γ / (p + γ - p * γ) := by simp [colSum]
    rw [h0]
    have hshift : HasSum (fun m : ℕ ↦ colSum (m + 1))
        (p * γ * (1 - γ) / (p + γ - p * γ) * (1 / γ)) := by
      have h := hgeom.mul_left (p * γ * (1 - γ) / (p + γ - p * γ))
      have hfn : (fun m : ℕ ↦ p * γ * (1 - γ) / (p + γ - p * γ) * (1 - γ) ^ m) =
          fun m : ℕ ↦ colSum (m + 1) := by
        ext m
        dsimp only [colSum]
        simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ', div_eq_mul_inv]
        ring
      rwa [hfn] at h
    have hval : 1 - γ / (p + γ - p * γ) = p * γ * (1 - γ) / (p + γ - p * γ) * (1 / γ) := by
      rw [one_sub_div hden, div_mul_div_comm, div_eq_div_iff hden (mul_ne_zero hden hq0.ne')]
      ring
    rwa [← hval] at hshift
  have hcol_tsum :
      (fun m : ℕ ↦
        ∑' k : ℕ, (berGeo11Stationary p γ ∘ discreteAoIStateSigmaEquiv.symm) ⟨m, k⟩) =
        colSum :=
    funext fun m ↦ (hcol_has m).tsum_eq
  have hsumm : Summable (berGeo11Stationary p γ ∘ discreteAoIStateSigmaEquiv.symm) :=
    (summable_sigma_of_nonneg (fun _ ↦ berGeo11Stationary_nonneg hp0 hp1 hq0 hq1 _)).mpr
      ⟨fun m ↦ (hcol_has m).summable, hcol_tsum ▸ houter.summable⟩
  exact houter.sigma_of_hasSum hcol_has hsumm

/-- Total probability mass of `berGeo11Stationary` equals `1` (`tsum` form). -/
theorem tsum_berGeo11Stationary {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    (∑' x : DiscreteAoIState, berGeo11Stationary p γ x) = 1 :=
  (hasSum_berGeo11Stationary hp0 hp1 hq0 hq1).tsum_eq

/-- Canonical stationary `PMF DiscreteAoIState` of the bufferless $Ber/Geo/1/1$ age process for
`0 < p < 1` and `0 < γ < 1`. -/
noncomputable def berGeo11StationaryPMF {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    PMF DiscreteAoIState :=
  ⟨fun x ↦ ENNReal.ofReal (berGeo11Stationary p γ x),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (berGeo11Stationary_nonneg hp0 hp1 hq0 hq1)
        (hasSum_berGeo11Stationary hp0 hp1 hq0 hq1).summable,
        tsum_berGeo11Stationary hp0 hp1 hq0 hq1, ENNReal.ofReal_one])⟩

/-- Underlying function of `berGeo11StationaryPMF`. -/
lemma berGeo11StationaryPMF_def {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    (berGeo11StationaryPMF hp0 hp1 hq0 hq1 : DiscreteAoIState → ℝ≥0∞) =
      fun x ↦ ENNReal.ofReal (berGeo11Stationary p γ x) := rfl

/-- Pointwise evaluation of `berGeo11StationaryPMF`. -/
@[simp, grind =]
lemma berGeo11StationaryPMF_apply {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (x : DiscreteAoIState) :
    berGeo11StationaryPMF hp0 hp1 hq0 hq1 x = ENNReal.ofReal (berGeo11Stationary p γ x) := rfl

/-- Canonical stationary probability `Measure DiscreteAoIState` of the bufferless $Ber/Geo/1/1$
age process for `0 < p < 1` and `0 < γ < 1`. -/
noncomputable def berGeo11StationaryMeasure {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    Measure DiscreteAoIState :=
  (berGeo11StationaryPMF hp0 hp1 hq0 hq1).toMeasure

/-- Definitional equation for `berGeo11StationaryMeasure`. -/
lemma berGeo11StationaryMeasure_def {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    berGeo11StationaryMeasure hp0 hp1 hq0 hq1 =
      (berGeo11StationaryPMF hp0 hp1 hq0 hq1).toMeasure := rfl

/-- `berGeo11StationaryMeasure` is a probability measure on `DiscreteAoIState`. -/
instance instIsProbabilityMeasureBerGeo11StationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) :
    IsProbabilityMeasure (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Singleton extended-real mass of `berGeo11StationaryMeasure`. -/
@[simp, grind =]
theorem berGeo11StationaryMeasure_apply_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (x : DiscreteAoIState) :
    berGeo11StationaryMeasure hp0 hp1 hq0 hq1 {x} =
      ENNReal.ofReal (berGeo11Stationary p γ x) := by
  rw [berGeo11StationaryMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    berGeo11StationaryPMF_apply]

/-- Singleton real mass of `berGeo11StationaryMeasure`. -/
@[simp, grind =]
theorem berGeo11StationaryMeasure_real_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (x : DiscreteAoIState) :
    (berGeo11StationaryMeasure hp0 hp1 hq0 hq1).real {x} = berGeo11Stationary p γ x := by
  rw [measureReal_def, berGeo11StationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (berGeo11Stationary_nonneg hp0 hp1 hq0 hq1 x)]

private lemma berGeo11Transition_le_one {p γ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : γ ∈ Set.Icc (0 : ℝ) 1) (x y : DiscreteAoIState) :
    berGeo11Transition p γ x y ≤ 1 := by
  rcases hp with ⟨hp0, hp1⟩
  rcases hq with ⟨hq0, hq1⟩
  rw [berGeo11Transition_def]
  split_ifs <;> nlinarith

private lemma tsum_mul_berGeo11Transition_empty_one {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) :
    (∑' x : DiscreteAoIState, berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨1, 0,
      by omega⟩) =
      berGeo11Stationary p γ ⟨1, 0, by omega⟩ := by
  let g : ℕ → DiscreteAoIState := fun k ↦ ⟨k + 1, 0, by omega⟩
  have hg_inj : Function.Injective g := fun k1 k2 h ↦ by
    have ha := congrArg DiscreteAoIState.aoi h; dsimp only [g] at ha; omega
  have htsum : (∑' x : DiscreteAoIState,
        berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨1, 0, by omega⟩) =
      ∑' k : ℕ, berGeo11Stationary p γ (g k) * berGeo11Transition p γ (g k) ⟨1, 0, by omega⟩ := by
    refine (hg_inj.tsum_eq
      (f := fun x : DiscreteAoIState ↦
        berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨1, 0, by omega⟩) fun x hx ↦ ?_).symm
    by_contra hnot
    rcases x with ⟨xa, xm, hxm⟩
    suffices berGeo11Transition p γ ⟨xa, xm, hxm⟩ ⟨1, 0, by omega⟩ = 0 by simp [this] at hx
    rw [berGeo11Transition_mk]
    rcases eq_or_ne xm 0 with rfl | hxm0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ xa by omega)
      exact False.elim (hnot ⟨k, DiscreteAoIState.ext (show k + 1 = xa by omega) rfl⟩)
    · simp [hxm0]
  rw [htsum]
  have hfn : (fun k : ℕ ↦
        berGeo11Stationary p γ (g k) * berGeo11Transition p γ (g k) ⟨1, 0, by omega⟩) =
      fun k : ℕ ↦ berGeo11Stationary p γ ⟨k + 0 + 1, 0, by omega⟩ * (p * γ) := by
    ext k
    dsimp only [g]
    rw [berGeo11Transition_empty_arrive_serve]
  rw [hfn, tsum_mul_right, (hasSum_berGeo11Stationary_col hp0 hp1 hq0 hq1 0).tsum_eq]
  simp only [↓reduceIte, berGeo11Stationary_empty, Finset.range_one, Finset.sum_singleton,
    pow_zero, Nat.sub_self, mul_one]
  ring

private lemma tsum_mul_berGeo11Transition_empty_ge2 {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) {n : ℕ} (hn2 : 2 ≤ n) :
    (∑' x : DiscreteAoIState, berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨n, 0,
      by omega⟩) =
      berGeo11Stationary p γ ⟨n, 0, by omega⟩ := by
  have hden : p + γ - p * γ ≠ 0 := (add_sub_mul_pos hp0 hp1 hq0).ne'
  let x₀ : DiscreteAoIState := ⟨n - 1, 0, by omega⟩
  let g : ℕ → DiscreteAoIState := fun k ↦ ⟨k + n, n - 1, by omega⟩
  have hg_inj : Function.Injective g := fun k1 k2 h ↦ by
    have ha := congrArg DiscreteAoIState.aoi h; dsimp only [g] at ha; omega
  have hdisj : ∀ k : ℕ, g k ≠ x₀ := fun k h ↦ by
    have ha := congrArg DiscreteAoIState.aoi h; dsimp only [g, x₀] at ha; omega
  have hsupp : ∀ x : DiscreteAoIState, x ≠ x₀ → (∀ k : ℕ, x ≠ g k) →
      berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨n, 0, by omega⟩ = 0 := by
    rintro ⟨xa, xm, hxm⟩ hx0 hgk
    suffices berGeo11Transition p γ ⟨xa, xm, hxm⟩ ⟨n, 0, by omega⟩ = 0 by simp [this]
    rw [berGeo11Transition_mk]
    rcases eq_or_ne xm 0 with rfl | hxm0
    · have h1 : n ≠ xa + 1 := fun h ↦
        hx0 (DiscreteAoIState.ext (show xa = n - 1 by omega) rfl)
      have h3 : n ≠ 1 := by omega
      simp [h1, h3]
    · have h2 : n ≠ xm + 1 := fun hna ↦ by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show n ≤ xa by omega)
        exact hgk k (DiscreteAoIState.ext (show xa = k + n by omega) (show xm = n - 1 by omega))
      simp [hxm0, h2]
  have hsumm : Summable
      (fun x : DiscreteAoIState ↦
        berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨n, 0, by omega⟩) :=
    Summable.of_norm_bounded (g := fun x ↦ (1 : ℝ) * ‖berGeo11Stationary p γ x‖)
      ((hasSum_berGeo11Stationary hp0 hp1 hq0 hq1).summable.norm.mul_left 1) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, one_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right
        ((abs_of_nonneg (berGeo11Transition_nonneg ⟨hp0.le, hp1.le⟩ ⟨hq0.le, hq1.le⟩ x _)).trans_le
          (berGeo11Transition_le_one ⟨hp0.le, hp1.le⟩ ⟨hq0.le, hq1.le⟩ x _))
        (abs_nonneg _)).trans_eq (one_mul _)
  rw [hsumm.tsum_eq_add_tsum_ite x₀]
  have htail_eq :
      (∑' x : DiscreteAoIState,
        if x = x₀ then 0
        else berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨n, 0, by omega⟩) =
      ∑' k : ℕ, berGeo11Stationary p γ (g k) *
        berGeo11Transition p γ (g k) ⟨n, 0, by omega⟩ := by
    symm
    have hfg : (fun k : ℕ ↦
          berGeo11Stationary p γ (g k) * berGeo11Transition p γ (g k) ⟨n, 0, by omega⟩) =
        fun k : ℕ ↦ if g k = x₀ then 0
          else berGeo11Stationary p γ (g k) * berGeo11Transition p γ (g k) ⟨n, 0, by omega⟩ := by
      ext k; simp [hdisj k]
    rw [hfg]
    refine hg_inj.tsum_eq
      (f := fun x : DiscreteAoIState ↦
        if x = x₀ then 0
        else berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨n, 0, by omega⟩) fun x hx ↦ ?_
    rw [Function.mem_support, ne_eq, ite_eq_left_iff] at hx
    push Not at hx
    by_contra hnot
    exact hx.2 (hsupp x hx.1 fun k hk ↦ hnot ⟨k, hk.symm⟩)
  rw [htail_eq]
  have hx0_val : berGeo11Transition p γ x₀ ⟨n, 0, by omega⟩ = 1 - p := by
    have h := berGeo11Transition_empty_idle p γ (n - 1) (by omega)
    have hy_eq : (⟨n - 1 + 1, 0, by omega⟩ : DiscreteAoIState) = ⟨n, 0, by omega⟩ :=
      DiscreteAoIState.ext (by dsimp only; omega) rfl
    simpa [x₀, hy_eq] using h
  have hcol_fn : (fun k : ℕ ↦
        berGeo11Stationary p γ (g k) * berGeo11Transition p γ (g k) ⟨n, 0, by omega⟩) =
      fun k : ℕ ↦ berGeo11Stationary p γ ⟨k + (n - 1) + 1, n - 1, by omega⟩ * γ := by
    ext k
    have h := berGeo11Transition_busy_serve p γ (n := k + n) (m := n - 1) (by omega) (by omega)
    have hy_eq : (⟨n - 1 + 1, 0, by omega⟩ : DiscreteAoIState) = ⟨n, 0, by omega⟩ :=
      DiscreteAoIState.ext (by dsimp only; omega) rfl
    rw [hy_eq] at h
    dsimp only [g]
    rw [h]
    congr 1
    exact congrArg (berGeo11Stationary p γ)
      (DiscreteAoIState.ext (show k + n = k + (n - 1) + 1 by omega) rfl)
  rw [hx0_val, hcol_fn, tsum_mul_right,
    (hasSum_berGeo11Stationary_col hp0 hp1 hq0 hq1 (n - 1)).tsum_eq]
  dsimp only [x₀]
  simp only [show n - 1 ≠ 0 by omega, ↓reduceIte, berGeo11Stationary_empty]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have hk1 : k + 2 - 1 = k + 1 := by omega
  rw [hk1, Finset.sum_range_succ' _ (k + 1), pow_zero, Nat.sub_zero, one_mul]
  have hshift : (∑ j ∈ Finset.range (k + 1), (1 - p) ^ (j + 1) * (1 - γ) ^ (k + 1 - (j + 1))) =
      (1 - p) * ∑ j ∈ Finset.range (k + 1), (1 - p) ^ j * (1 - γ) ^ (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k + 1 - (j + 1) = k - j by omega, pow_succ']
    ring
  rw [hshift]
  field_simp [hden]
  have hsum_eq : (∑ x ∈ Finset.range (k + 1), (1 - p) ^ x * (1 - γ) ^ (k + 1 - 1 - x)) =
      ∑ x ∈ Finset.range (k + 1), (1 - p) ^ x * (1 - γ) ^ (k - x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [show k + 1 - 1 - x = k - x by omega]
  rw [hsum_eq]

private lemma tsum_mul_berGeo11Transition_busy (p γ : ℝ) {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    (∑' x : DiscreteAoIState, berGeo11Stationary p γ x * berGeo11Transition p γ x ⟨n, m, hmn⟩) =
      berGeo11Stationary p γ ⟨n, m, hmn⟩ := by
  let x₀ : DiscreteAoIState := ⟨n - 1, m - 1, by omega⟩
  rw [tsum_eq_single x₀]
  · have hst_y : (⟨n - 1 + 1, m - 1 + 1, by omega⟩ : DiscreteAoIState) = ⟨n, m, hmn⟩ :=
      DiscreteAoIState.ext (by dsimp only; omega) (by dsimp only; omega)
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · have hx0_eq : x₀ = ⟨n - 1, 0, by omega⟩ := rfl
      have htr := berGeo11Transition_empty_arrive_stay p γ (n - 1) (by omega)
      have hst1 : (⟨n - 1 + 1, 1, by omega⟩ : DiscreteAoIState) = ⟨n, 1, hmn⟩ :=
        DiscreteAoIState.ext (by dsimp only; omega) rfl
      rw [hst1] at htr
      rw [hx0_eq, htr, berGeo11Stationary_empty p γ (n - 1) (by omega),
        berGeo11Stationary_busy p γ le_rfl hmn]
      ring
    · have htr := berGeo11Transition_busy_stay p γ (n := n - 1) (m := m - 1)
        (by omega) (by omega)
      rw [hst_y] at htr
      dsimp only [x₀]
      rw [htr, berGeo11Stationary_busy p γ (by omega) (by omega),
        berGeo11Stationary_busy p γ hm1 hmn]
      have hsub1 : n - 1 - (m - 1) = n - m := by omega
      have hq_pow : (1 - γ) ^ m = (1 - γ) ^ (m - 1) * (1 - γ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hsub1, hq_pow]
      ring
  · rintro ⟨xa, xm, hxm⟩ hne
    suffices berGeo11Transition p γ ⟨xa, xm, hxm⟩ ⟨n, m, hmn⟩ = 0 by simp [this]
    rw [berGeo11Transition_mk]
    rcases eq_or_ne xm 0 with rfl | hxm0
    · have h1 : ¬ (n = xa + 1 ∧ m = 0) := by omega
      have h2 : ¬ (n = xa + 1 ∧ m = 1) := fun ⟨ha, hm_eq⟩ ↦
        hne (DiscreteAoIState.ext (show xa = n - 1 by omega) (show 0 = m - 1 by omega))
      have h3 : ¬ (n = 1 ∧ m = 0) := by omega
      simp [h1, h2, h3]
    · have h1 : ¬ (n = xa + 1 ∧ m = xm + 1) := fun ⟨ha, hs⟩ ↦
        hne (DiscreteAoIState.ext (show xa = n - 1 by omega) (show xm = m - 1 by omega))
      have h2 : ¬ (n = xm + 1 ∧ m = 0) := by omega
      simp [hxm0, h1, h2]

private lemma tsum_mul_berGeo11Transition_balance {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (y : DiscreteAoIState) :
    (∑' x : DiscreteAoIState, berGeo11Stationary p γ x * berGeo11Transition p γ x y) =
      berGeo11Stationary p γ y := by
  rcases y with ⟨n, m, hmn⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
    · exact tsum_mul_berGeo11Transition_empty_one hp0 hp1 hq0 hq1
    · exact tsum_mul_berGeo11Transition_empty_ge2 hp0 hp1 hq0 hq1 hn2
  · exact tsum_mul_berGeo11Transition_busy p γ (Nat.pos_of_ne_zero hm0) hmn

/-- For `p, γ ∈ unitInterval` with `0 < p < 1` and `0 < γ < 1`,
`berGeo11StationaryMeasure hp0 hp1 hq0 hq1` is invariant under `berGeo11Kernel p γ`. -/
theorem invariant_berGeo11Kernel {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    (berGeo11Kernel p γ).Invariant (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  have hsumm : Summable
      (fun x : DiscreteAoIState ↦ berGeo11Stationary p γ x * berGeo11Transition p γ x y) :=
    Summable.of_norm_bounded (g := fun x ↦ (1 : ℝ) * ‖berGeo11Stationary p γ x‖)
      ((hasSum_berGeo11Stationary hp0 hp1 hq0 hq1).summable.norm.mul_left 1) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, one_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right
        ((abs_of_nonneg (berGeo11Transition_nonneg p.property γ.property x y)).trans_le
          (berGeo11Transition_le_one p.property γ.property x y))
            (abs_nonneg _)).trans_eq (one_mul _)
  have hnn : ∀ x : DiscreteAoIState,
      0 ≤ berGeo11Stationary p γ x * berGeo11Transition p γ x y := fun x ↦
    mul_nonneg (berGeo11Stationary_nonneg hp0 hp1 hq0 hq1 x)
      (berGeo11Transition_nonneg p.property γ.property x y)
  have hterm : (fun x : DiscreteAoIState ↦
        berGeo11StationaryMeasure hp0 hp1 hq0 hq1 {x} * berGeo11Kernel p γ x {y}) =
      fun x : DiscreteAoIState ↦
        ENNReal.ofReal (berGeo11Stationary p γ x * berGeo11Transition p γ x y) := by
    ext x
    rw [berGeo11StationaryMeasure_apply_singleton, berGeo11Kernel_apply_singleton,
      ENNReal.ofReal_mul (berGeo11Stationary_nonneg hp0 hp1 hq0 hq1 x)]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hsumm,
    tsum_mul_berGeo11Transition_balance hp0 hp1 hq0 hq1 y,
    berGeo11StationaryMeasure_apply_singleton]

/-- Uniqueness of the stationary probability measure of `berGeo11Kernel p γ` for `0 < p < 1` and
`0 < γ < 1`, proved via counting-measure irreducibility. -/
theorem eq_berGeo11StationaryMeasure_of_invariant {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1)
    (μ : Measure DiscreteAoIState) [IsProbabilityMeasure μ]
    (hinv : (berGeo11Kernel p γ).Invariant μ) :
    μ = berGeo11StationaryMeasure hp0 hp1 hq0 hq1 := by
  have _ : (berGeo11Kernel p γ).IsIrreducible Measure.count :=
    isIrreducible_berGeo11Kernel hp0 hp1 hq0 hq1
  exact (invariant_berGeo11Kernel hp0 hp1 hq0 hq1).eq_of_isIrreducible μ hinv

end StationaryDistribution

end ProbabilityTheory
