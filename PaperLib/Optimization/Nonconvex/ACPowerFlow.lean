module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Single-Phase AC Power Flow, Virtual-Terminal Coupling, and Weighted Least Squares

Domain-agnostic optimization infrastructure for single-phase balanced AC power networks:

1. **Network, branch power flow, and Tellegen conservation**:
   `PaperLib.Optimization.ACPowerFlow.ACNetwork`, branch currents `branchCurrent`, sending-end
   complex, active, and reactive powers `branchComplexPower`, `branchActivePower`,
   `branchReactivePower`, series admittance `seriesAdmittance`, nodal outgoing sums
   `nodalOutCurrent`, `nodalOutComplexPower`, `nodalOutActivePower`, `nodalOutReactivePower`,
   predicates `IsCurrentKCL` and `IsPowerBalance`, global Tellegen conservation
   (`sum_nodalOutCurrent_eq_zero`, `sum_nodalOutComplexPower_eq_sum_branchLoss`,
   `sum_nodalOutActivePower_nonneg`, `slackOutComplexPower_eq_sum_nonSlack_add_loss`), and
   current/power equivalence under nonzero nodal voltages (`isCurrentKCL_iff_isPowerBalance`).
2. **Virtual-terminal coupling and contraction solvability**: `coupledBranchCurrent`,
   `coupledTerminalKCL`, power-transfer and voltage-separation identities
   (`coupledTerminalKCL_iff_voltageDrop`, `coupledTerminal_complexPower_eq`,
   `coupledPhysical_complexPower_eq`, `norm_sub_coupledTerminal_eq`,
   `tendsto_sub_coupledTerminal_zero`), and local Banach fixed-point existence and uniqueness on
   `Metric.closedBall vPhys (‖vPhys‖ / 2)` (`existsUnique_coupledTerminalKCL_closedBall`).
3. **Weighted least-squares objective and witnesses**: `wlsObjective`, `wlsObjective_nonneg`,
   `wlsObjective_eq_zero_iff`, plus private concrete two-bus resistive-inductive positive-loss
   and sharpness counterexample witnesses for negative conductance and zero nodal voltage.

## Main declarations

- `PaperLib.Optimization.ACPowerFlow.ACNetwork`
- `PaperLib.Optimization.ACPowerFlow.branchCurrent`,
  `PaperLib.Optimization.ACPowerFlow.branchComplexPower`,
  `PaperLib.Optimization.ACPowerFlow.branchActivePower`,
  `PaperLib.Optimization.ACPowerFlow.branchReactivePower`,
  `PaperLib.Optimization.ACPowerFlow.seriesAdmittance`
- `PaperLib.Optimization.ACPowerFlow.nodalOutCurrent`,
  `PaperLib.Optimization.ACPowerFlow.nodalOutComplexPower`,
  `PaperLib.Optimization.ACPowerFlow.nodalOutActivePower`,
  `PaperLib.Optimization.ACPowerFlow.nodalOutReactivePower`
- `PaperLib.Optimization.ACPowerFlow.IsCurrentKCL`,
  `PaperLib.Optimization.ACPowerFlow.IsPowerBalance`,
  `PaperLib.Optimization.ACPowerFlow.isCurrentKCL_iff_isPowerBalance`
- `PaperLib.Optimization.ACPowerFlow.sum_nodalOutCurrent_eq_zero`,
  `PaperLib.Optimization.ACPowerFlow.sum_nodalOutComplexPower_eq_sum_branchLoss`,
  `PaperLib.Optimization.ACPowerFlow.sum_nodalOutActivePower_nonneg`,
  `PaperLib.Optimization.ACPowerFlow.slackOutComplexPower_eq_sum_nonSlack_add_loss`
- `PaperLib.Optimization.ACPowerFlow.coupledBranchCurrent`,
  `PaperLib.Optimization.ACPowerFlow.coupledTerminalKCL`,
  `PaperLib.Optimization.ACPowerFlow.coupledTerminalKCL_iff_voltageDrop`,
  `PaperLib.Optimization.ACPowerFlow.coupledTerminal_complexPower_eq`,
  `PaperLib.Optimization.ACPowerFlow.coupledPhysical_complexPower_eq`,
  `PaperLib.Optimization.ACPowerFlow.norm_sub_coupledTerminal_eq`,
  `PaperLib.Optimization.ACPowerFlow.tendsto_sub_coupledTerminal_zero`,
  `PaperLib.Optimization.ACPowerFlow.coupledMap`,
  `PaperLib.Optimization.ACPowerFlow.existsUnique_coupledTerminalKCL_closedBall`
- `PaperLib.Optimization.ACPowerFlow.wlsObjective`,
  `PaperLib.Optimization.ACPowerFlow.wlsObjective_nonneg`,
  `PaperLib.Optimization.ACPowerFlow.wlsObjective_eq_zero_iff`

## References

* Diana Vieira Fernandes, Carlos Santos Silva, Soummya Kar, *Circuit-Embedded Feeder-State
  Reconstruction for Low-Voltage Distribution Networks under Extreme Measurement Sparsity*,
  arXiv:2609.10229 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.ACPowerFlow

/-! ### Network Structure and Branch Power Flow -/

section BranchAndNodal

/-- A single-phase AC network on bus type `N` and directed branch type `E`, specifying branch
endpoints `src` and `dst`, complex branch admittances `admittance`, and a designated slack bus
`slack`. -/
@[ext]
structure ACNetwork (N E : Type*) where
  /-- Sending endpoint bus of each branch. -/
  src : E → N
  /-- Receiving endpoint bus of each branch. -/
  dst : E → N
  /-- Complex branch admittance `y_e = g_e + i b_e` of each branch. -/
  admittance : E → ℂ
  /-- Designated slack (reference) bus. -/
  slack : N

/-- Branch current `y * (u - v)` flowing from a bus at voltage `u` to a bus at voltage `v`
across complex admittance `y`. -/
@[expose]
def branchCurrent (y u v : ℂ) : ℂ := y * (u - v)

lemma branchCurrent_def (y u v : ℂ) : branchCurrent y u v = y * (u - v) := rfl

@[simp, grind =]
lemma branchCurrent_apply (y u v : ℂ) : branchCurrent y u v = y * (u - v) := rfl

lemma branchCurrent_self (y u : ℂ) : branchCurrent y u u = 0 := by simp

/-- Branch current is antisymmetric with respect to endpoint reversal. -/
theorem branchCurrent_swap (y u v : ℂ) : branchCurrent y v u = -branchCurrent y u v := by
  rw [branchCurrent_def, branchCurrent_def]
  ring

/-- Sending-end complex power `u * star (branchCurrent y u v)` flowing from `u` to `v`. -/
@[expose]
def branchComplexPower (y u v : ℂ) : ℂ := u * star (branchCurrent y u v)

lemma branchComplexPower_def (y u v : ℂ) :
    branchComplexPower y u v = u * star (branchCurrent y u v) := rfl

@[simp, grind =]
lemma branchComplexPower_apply (y u v : ℂ) :
    branchComplexPower y u v = u * star (branchCurrent y u v) := rfl

lemma branchComplexPower_self (y u : ℂ) : branchComplexPower y u u = 0 := by simp

/-- Sending-end active power `Re (branchComplexPower y u v)` flowing from `u` to `v`. -/
@[expose]
def branchActivePower (y u v : ℂ) : ℝ := (branchComplexPower y u v).re

lemma branchActivePower_def (y u v : ℂ) :
    branchActivePower y u v = (branchComplexPower y u v).re := rfl

@[simp, grind =]
lemma branchActivePower_apply (y u v : ℂ) :
    branchActivePower y u v = (branchComplexPower y u v).re := rfl

/-- Sending-end reactive power `Im (branchComplexPower y u v)` flowing from `u` to `v`. -/
@[expose]
def branchReactivePower (y u v : ℂ) : ℝ := (branchComplexPower y u v).im

lemma branchReactivePower_def (y u v : ℂ) :
    branchReactivePower y u v = (branchComplexPower y u v).im := rfl

@[simp, grind =]
lemma branchReactivePower_apply (y u v : ℂ) :
    branchReactivePower y u v = (branchComplexPower y u v).im := rfl

/-- Complex series admittance `z⁻¹` associated with a complex branch impedance `z` (totalized to
`0` at `z = 0`). -/
@[expose]
noncomputable def seriesAdmittance (z : ℂ) : ℂ := z⁻¹

lemma seriesAdmittance_def (z : ℂ) : seriesAdmittance z = z⁻¹ := rfl

@[simp, grind =]
lemma seriesAdmittance_apply (z : ℂ) : seriesAdmittance z = z⁻¹ := rfl

/-- Series-impedance branch current `(u - v) / z` expressed via `seriesAdmittance`. -/
theorem branchCurrent_seriesAdmittance (z u v : ℂ) :
    branchCurrent (seriesAdmittance z) u v = (u - v) / z := by
  rw [branchCurrent_apply, seriesAdmittance_apply, inv_mul_eq_div]

/-- Complex branch loss identity: the sum of opposite-direction complex branch powers equals
`star y * (‖u - v‖ : ℂ) ^ 2`. -/
theorem branchComplexPower_add_swap (y u v : ℂ) :
    branchComplexPower y u v + branchComplexPower y v u = star y * (‖u - v‖ : ℂ) ^ 2 := by
  calc
    branchComplexPower y u v + branchComplexPower y v u
      = u * star (y * (u - v)) + v * star (y * (v - u)) := rfl
    _ = star y * ((u - v) * star (u - v)) := by
          simp only [star_mul, star_sub]
          ring
    _ = star y * (‖u - v‖ : ℂ) ^ 2 := by
          rw [show star (u - v) = starRingEnd ℂ (u - v) from rfl, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Active branch loss identity: the sum of opposite-direction active branch powers equals
`y.re * ‖u - v‖ ^ 2`. -/
theorem re_branchComplexPower_add_swap (y u v : ℂ) :
    branchActivePower y u v + branchActivePower y v u = y.re * ‖u - v‖ ^ 2 := by
  rw [branchActivePower_apply, branchActivePower_apply, ← Complex.add_re,
    branchComplexPower_add_swap]
  have hnorm : ((‖u - v‖ : ℂ) ^ 2) = (((‖u - v‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hnorm, Complex.re_mul_ofReal, Complex.star_def, Complex.conj_re]

/-- Active branch loss is nonnegative whenever branch conductance `y.re` is nonnegative. -/
theorem re_branchComplexPower_add_swap_nonneg {y : ℂ} (hy : 0 ≤ y.re) (u v : ℂ) :
    0 ≤ branchActivePower y u v + branchActivePower y v u := by
  rw [re_branchComplexPower_add_swap]
  exact mul_nonneg hy (sq_nonneg _)

/-- Conductance formula for a series impedance: `(seriesAdmittance z).re = z.re / ‖z‖ ^ 2`. -/
theorem re_seriesAdmittance_eq (z : ℂ) :
    (seriesAdmittance z).re = z.re / ‖z‖ ^ 2 := by
  rw [seriesAdmittance_apply, Complex.inv_re, Complex.normSq_eq_norm_sq]

/-- Nonnegative resistance `0 ≤ z.re` implies nonnegative series conductance
`0 ≤ (seriesAdmittance z).re`. -/
theorem re_seriesAdmittance_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (seriesAdmittance z).re := by
  rw [re_seriesAdmittance_eq]
  exact div_nonneg hz (sq_nonneg _)

/-- Total outgoing current from bus `i` into all incident branches under nodal voltage vector
`V`. -/
@[expose]
def nodalOutCurrent {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) : ℂ :=
  ∑ e : E,
    ((if net.src e = i then branchCurrent (net.admittance e) (V (net.src e)) (V (net.dst e))
      else 0) +
     (if net.dst e = i then branchCurrent (net.admittance e) (V (net.dst e)) (V (net.src e))
      else 0))

lemma nodalOutCurrent_def {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutCurrent net V i =
      ∑ e : E,
        ((if net.src e = i then branchCurrent (net.admittance e) (V (net.src e)) (V (net.dst e))
          else 0) +
         (if net.dst e = i then branchCurrent (net.admittance e) (V (net.dst e)) (V (net.src e))
          else 0)) := rfl

@[simp, grind =]
lemma nodalOutCurrent_apply {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutCurrent net V i =
      ∑ e : E,
        ((if net.src e = i then branchCurrent (net.admittance e) (V (net.src e)) (V (net.dst e))
          else 0) +
         (if net.dst e = i then branchCurrent (net.admittance e) (V (net.dst e)) (V (net.src e))
          else 0)) := rfl

/-- Total outgoing complex power from bus `i` into all incident branches under nodal voltage
vector `V`. -/
@[expose]
def nodalOutComplexPower {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) : ℂ :=
  ∑ e : E,
    ((if net.src e = i then branchComplexPower (net.admittance e) (V (net.src e)) (V (net.dst e))
      else 0) +
     (if net.dst e = i then branchComplexPower (net.admittance e) (V (net.dst e)) (V (net.src e))
      else 0))

lemma nodalOutComplexPower_def {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutComplexPower net V i =
      ∑ e : E,
        ((if net.src e = i then
            branchComplexPower (net.admittance e) (V (net.src e)) (V (net.dst e))
          else 0) +
         (if net.dst e = i then
            branchComplexPower (net.admittance e) (V (net.dst e)) (V (net.src e))
          else 0)) := rfl

@[simp, grind =]
lemma nodalOutComplexPower_apply {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutComplexPower net V i =
      ∑ e : E,
        ((if net.src e = i then
            branchComplexPower (net.admittance e) (V (net.src e)) (V (net.dst e))
          else 0) +
         (if net.dst e = i then
            branchComplexPower (net.admittance e) (V (net.dst e)) (V (net.src e))
          else 0)) := rfl

/-- Total outgoing active power from bus `i` under nodal voltage vector `V`. -/
@[expose]
def nodalOutActivePower {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) : ℝ :=
  (nodalOutComplexPower net V i).re

lemma nodalOutActivePower_def {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutActivePower net V i = (nodalOutComplexPower net V i).re := rfl

@[simp, grind =]
lemma nodalOutActivePower_apply {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutActivePower net V i = (nodalOutComplexPower net V i).re := rfl

/-- Total outgoing reactive power from bus `i` under nodal voltage vector `V`. -/
@[expose]
def nodalOutReactivePower {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) : ℝ :=
  (nodalOutComplexPower net V i).im

lemma nodalOutReactivePower_def {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutReactivePower net V i = (nodalOutComplexPower net V i).im := rfl

@[simp, grind =]
lemma nodalOutReactivePower_apply {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutReactivePower net V i = (nodalOutComplexPower net V i).im := rfl

/-- Nodal Kirchhoff current law (KCL): at every bus `i`, outgoing branch current equals the
specified nodal current injection `iInj i`. -/
@[expose]
def IsCurrentKCL {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V iInj : N → ℂ) : Prop :=
  ∀ i : N, nodalOutCurrent net V i = iInj i

lemma isCurrentKCL_def {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V iInj : N → ℂ) :
    IsCurrentKCL net V iInj = (∀ i : N, nodalOutCurrent net V i = iInj i) := rfl

@[grind =]
lemma isCurrentKCL_iff {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V iInj : N → ℂ) :
    IsCurrentKCL net V iInj ↔ ∀ i : N, nodalOutCurrent net V i = iInj i := Iff.rfl

/-- Nodal complex power balance: at every bus `i`, outgoing complex power equals the specified
nodal complex power injection `sInj i`. -/
@[expose]
def IsPowerBalance {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V sInj : N → ℂ) : Prop :=
  ∀ i : N, nodalOutComplexPower net V i = sInj i

lemma isPowerBalance_def {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V sInj : N → ℂ) :
    IsPowerBalance net V sInj = (∀ i : N, nodalOutComplexPower net V i = sInj i) := rfl

@[grind =]
lemma isPowerBalance_iff {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V sInj : N → ℂ) :
    IsPowerBalance net V sInj ↔ ∀ i : N, nodalOutComplexPower net V i = sInj i := Iff.rfl

/-- At every bus `i`, outgoing complex power equals `V i * star (nodalOutCurrent net V i)`. -/
theorem nodalOutComplexPower_eq_mul_star_nodalOutCurrent {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) (i : N) :
    nodalOutComplexPower net V i = V i * star (nodalOutCurrent net V i) := by
  rw [nodalOutComplexPower_apply, nodalOutCurrent_apply,
    show star (∑ e : E, _) = starRingEnd ℂ (∑ e : E, _) from rfl, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hs : net.src e = i <;> by_cases hd : net.dst e = i <;>
    simp [hs, hd, branchComplexPower_apply]

/-- Global Kirchhoff current conservation: the sum of nodal outgoing currents over all buses
vanishes identically. -/
theorem sum_nodalOutCurrent_eq_zero {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V : N → ℂ) :
    ∑ i : N, nodalOutCurrent net V i = 0 := by
  simp only [nodalOutCurrent_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq_of_mem Finset.univ (net.src e) _ (Finset.mem_univ _),
    Finset.sum_ite_eq_of_mem Finset.univ (net.dst e) _ (Finset.mem_univ _), branchCurrent_swap,
    neg_add_cancel]

/-- Global Tellegen complex power conservation: the sum of nodal outgoing complex powers equals the
sum of branch losses `star (net.admittance e) * ‖V (net.src e) - V (net.dst e)‖ ^ 2`. -/
theorem sum_nodalOutComplexPower_eq_sum_branchLoss {N E : Type*}
    [Fintype N] [Fintype E] [DecidableEq N] (net : ACNetwork N E) (V : N → ℂ) :
    ∑ i : N, nodalOutComplexPower net V i =
      ∑ e : E, star (net.admittance e) * (‖V (net.src e) - V (net.dst e)‖ : ℂ) ^ 2 := by
  simp only [nodalOutComplexPower_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq_of_mem Finset.univ (net.src e) _ (Finset.mem_univ _),
    Finset.sum_ite_eq_of_mem Finset.univ (net.dst e) _ (Finset.mem_univ _),
    branchComplexPower_add_swap]

/-- Global active power loss identity: the sum of nodal outgoing active powers equals the sum of
branch conductance losses `(net.admittance e).re * ‖V (net.src e) - V (net.dst e)‖ ^ 2`. -/
theorem sum_nodalOutActivePower_eq_sum_re_admittance_mul_norm_sq {N E : Type*}
    [Fintype N] [Fintype E] [DecidableEq N] (net : ACNetwork N E) (V : N → ℂ) :
    ∑ i : N, nodalOutActivePower net V i =
      ∑ e : E, (net.admittance e).re * ‖V (net.src e) - V (net.dst e)‖ ^ 2 := by
  have hsum := congrArg Complex.re (sum_nodalOutComplexPower_eq_sum_branchLoss net V)
  rw [Complex.re_sum, Complex.re_sum] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun e _ ↦ ?_)
  have hnorm : ((‖V (net.src e) - V (net.dst e)‖ : ℂ) ^ 2) =
      (((‖V (net.src e) - V (net.dst e)‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hnorm, Complex.re_mul_ofReal, Complex.star_def, Complex.conj_re]

/-- Whenever every branch has nonnegative conductance `0 ≤ (net.admittance e).re`, total nodal
outgoing active power is nonnegative. -/
theorem sum_nodalOutActivePower_nonneg {N E : Type*} [Fintype N] [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (hG : ∀ e : E, 0 ≤ (net.admittance e).re) (V : N → ℂ) :
    0 ≤ ∑ i : N, nodalOutActivePower net V i := by
  rw [sum_nodalOutActivePower_eq_sum_re_admittance_mul_norm_sq]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hG e) (sq_nonneg _)

/-- Under nonzero nodal voltages `V i ≠ 0` and compatible current/power injections
`V i * star (iInj i) = sInj i`, nodal current KCL is equivalent to nodal complex power balance. -/
theorem isCurrentKCL_iff_isPowerBalance {N E : Type*} [Fintype E] [DecidableEq N]
    (net : ACNetwork N E) (V iInj sInj : N → ℂ) (hV : ∀ i : N, V i ≠ 0)
    (hcompat : ∀ i : N, V i * star (iInj i) = sInj i) :
    IsCurrentKCL net V iInj ↔ IsPowerBalance net V sInj := by
  rw [isCurrentKCL_iff, isPowerBalance_iff]
  refine forall_congr' fun i ↦ ?_
  rw [nodalOutComplexPower_eq_mul_star_nodalOutCurrent, ← hcompat i]
  constructor
  · intro hi
    rw [hi]
  · intro hs
    have hmul : star (nodalOutCurrent net V i) = star (iInj i) :=
      mul_left_cancel₀ (hV i) hs
    exact star_injective hmul

/-- Slack-bus outgoing complex power equals minus the sum of non-slack nodal injections plus total
complex branch losses whenever every non-slack bus satisfies complex power balance. -/
theorem slackOutComplexPower_eq_sum_nonSlack_add_loss {N E : Type*}
    [Fintype N] [Fintype E] [DecidableEq N] (net : ACNetwork N E) (V sInj : N → ℂ)
    (hbal : ∀ i : N, i ≠ net.slack → nodalOutComplexPower net V i = sInj i) :
    nodalOutComplexPower net V net.slack =
      -(∑ i ∈ Finset.univ.erase net.slack, sInj i) +
        ∑ e : E, star (net.admittance e) * (‖V (net.src e) - V (net.dst e)‖ : ℂ) ^ 2 := by
  have hsplit : ∑ i : N, nodalOutComplexPower net V i =
      (∑ i ∈ Finset.univ.erase net.slack, nodalOutComplexPower net V i) +
        nodalOutComplexPower net V net.slack := by
    rw [add_comm]
    exact (Finset.add_sum_erase Finset.univ (nodalOutComplexPower net V) (Finset.mem_univ _)).symm
  have herase : ∑ i ∈ Finset.univ.erase net.slack, nodalOutComplexPower net V i =
      ∑ i ∈ Finset.univ.erase net.slack, sInj i :=
    Finset.sum_congr rfl fun i hi ↦ hbal i (Finset.ne_of_mem_erase hi)
  have htot := sum_nodalOutComplexPower_eq_sum_branchLoss net V
  rw [hsplit, herase] at htot
  exact eq_neg_add_of_add_eq htot

/-- Slack-bus outgoing current equals minus the sum of non-slack current injections whenever
every non-slack bus satisfies current KCL. -/
theorem slackOutCurrent_eq_neg_sum_nonSlack {N E : Type*}
    [Fintype N] [Fintype E] [DecidableEq N] (net : ACNetwork N E) (V iInj : N → ℂ)
    (hkcl : ∀ i : N, i ≠ net.slack → nodalOutCurrent net V i = iInj i) :
    nodalOutCurrent net V net.slack = -(∑ i ∈ Finset.univ.erase net.slack, iInj i) := by
  have hsplit : ∑ i : N, nodalOutCurrent net V i =
      (∑ i ∈ Finset.univ.erase net.slack, nodalOutCurrent net V i) +
        nodalOutCurrent net V net.slack := by
    rw [add_comm]
    exact (Finset.add_sum_erase Finset.univ (nodalOutCurrent net V) (Finset.mem_univ _)).symm
  have herase : ∑ i ∈ Finset.univ.erase net.slack, nodalOutCurrent net V i =
      ∑ i ∈ Finset.univ.erase net.slack, iInj i :=
    Finset.sum_congr rfl fun i hi ↦ hkcl i (Finset.ne_of_mem_erase hi)
  have htot := sum_nodalOutCurrent_eq_zero net V
  rw [hsplit, herase] at htot
  exact eq_neg_of_add_eq_zero_right htot

end BranchAndNodal

/-! ### Virtual-Terminal Coupling and Banach Solvability -/

section VirtualCoupling

/-- Coupling branch current `(vVirt - vPhys) / z` flowing from a virtual prior bus at voltage
`vVirt` toward its attached physical bus at voltage `vPhys` across impedance `z`. -/
@[expose]
noncomputable def coupledBranchCurrent (z vPhys vVirt : ℂ) : ℂ := (vVirt - vPhys) / z

lemma coupledBranchCurrent_def (z vPhys vVirt : ℂ) :
    coupledBranchCurrent z vPhys vVirt = (vVirt - vPhys) / z := rfl

@[simp, grind =]
lemma coupledBranchCurrent_apply (z vPhys vVirt : ℂ) :
    coupledBranchCurrent z vPhys vVirt = (vVirt - vPhys) / z := rfl

/-- Virtual-terminal KCL equation `(vVirt - vPhys) / z + star S / star vVirt = 0` enforcing
constant complex withdrawal power `S` at the virtual bus. -/
@[expose]
def coupledTerminalKCL (z vPhys vVirt S : ℂ) : Prop :=
  coupledBranchCurrent z vPhys vVirt + star S / star vVirt = 0

lemma coupledTerminalKCL_def (z vPhys vVirt S : ℂ) :
    coupledTerminalKCL z vPhys vVirt S =
      (coupledBranchCurrent z vPhys vVirt + star S / star vVirt = 0) := rfl

@[simp, grind =]
lemma coupledTerminalKCL_iff (z vPhys vVirt S : ℂ) :
    coupledTerminalKCL z vPhys vVirt S ↔
      coupledBranchCurrent z vPhys vVirt + star S / star vVirt = 0 := Iff.rfl

/-- For nonzero coupling impedance `z ≠ 0`, coupled virtual-terminal KCL is equivalent to
`vVirt - vPhys = -z * star S / star vVirt`. -/
theorem coupledTerminalKCL_iff_voltageDrop {z : ℂ} (hz : z ≠ 0) (vPhys vVirt S : ℂ) :
    coupledTerminalKCL z vPhys vVirt S ↔ vVirt - vPhys = -z * star S / star vVirt := by
  rw [coupledTerminalKCL_iff, coupledBranchCurrent_apply, add_eq_zero_iff_eq_neg, div_eq_iff hz]
  constructor <;> intro h <;> rw [h] <;> ring

/-- At a coupled virtual-terminal solution with `vVirt ≠ 0`, the complex power leaving the
virtual bus into the coupling branch equals `-S`. -/
theorem coupledTerminal_complexPower_eq {z vPhys vVirt S : ℂ} (hv : vVirt ≠ 0)
    (hkcl : coupledTerminalKCL z vPhys vVirt S) :
    vVirt * star (coupledBranchCurrent z vPhys vVirt) = -S := by
  have hcur : coupledBranchCurrent z vPhys vVirt = -(star S / star vVirt) :=
    eq_neg_of_add_eq_zero_left ((coupledTerminalKCL_iff z vPhys vVirt S).mp hkcl)
  rw [hcur, star_neg, star_div₀, star_star, star_star, mul_neg, mul_div_cancel₀ _ hv]

/-- At a coupled virtual-terminal solution with `z ≠ 0` and `vVirt ≠ 0`, the complex power leaving
the physical bus into the coupling branch equals
`S + z * (‖coupledBranchCurrent z vPhys vVirt‖ : ℂ) ^ 2`. -/
theorem coupledPhysical_complexPower_eq {z vPhys vVirt S : ℂ} (hz : z ≠ 0) (hv : vVirt ≠ 0)
    (hkcl : coupledTerminalKCL z vPhys vVirt S) :
    vPhys * star (-coupledBranchCurrent z vPhys vVirt) =
      S + z * (‖coupledBranchCurrent z vPhys vVirt‖ : ℂ) ^ 2 := by
  have hvirt := coupledTerminal_complexPower_eq hv hkcl
  have hdrop : vPhys = vVirt - z * coupledBranchCurrent z vPhys vVirt := by
    rw [coupledBranchCurrent_apply, mul_div_cancel₀ _ hz]
    ring
  calc
    vPhys * star (-coupledBranchCurrent z vPhys vVirt)
      = (vVirt - z * coupledBranchCurrent z vPhys vVirt) *
          (-star (coupledBranchCurrent z vPhys vVirt)) := by
          nth_rw 1 [hdrop]
          rw [star_neg]
    _ = -(vVirt * star (coupledBranchCurrent z vPhys vVirt)) +
          z * (coupledBranchCurrent z vPhys vVirt *
            star (coupledBranchCurrent z vPhys vVirt)) := by
          ring
    _ = S + z * (‖coupledBranchCurrent z vPhys vVirt‖ : ℂ) ^ 2 := by
          rw [hvirt, neg_neg,
            show star (coupledBranchCurrent z vPhys vVirt) =
              starRingEnd ℂ (coupledBranchCurrent z vPhys vVirt) from rfl,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Voltage-separation identity: for nonzero impedance `z ≠ 0`,
`‖vVirt - vPhys‖ = ‖z‖ * ‖coupledBranchCurrent z vPhys vVirt‖`. -/
theorem norm_sub_coupledTerminal_eq {z : ℂ} (hz : z ≠ 0) (vPhys vVirt : ℂ) :
    ‖vVirt - vPhys‖ = ‖z‖ * ‖coupledBranchCurrent z vPhys vVirt‖ := by
  have hdiff : vVirt - vPhys = z * coupledBranchCurrent z vPhys vVirt := by
    rw [coupledBranchCurrent_apply, mul_div_cancel₀ _ hz]
  rw [hdiff, norm_mul]

/-- Direct-prior limit: for any family of impedances tending to `0` along filter `l` with
uniformly bounded coupling currents, the virtual-to-physical voltage separation tends to `0`. -/
theorem tendsto_sub_coupledTerminal_zero {ι : Type*} {l : Filter ι}
    (z vPhys vVirt : ι → ℂ) (M : ℝ) (hz_ne : ∀ᶠ k in l, z k ≠ 0)
    (hcur : ∀ᶠ k in l, ‖coupledBranchCurrent (z k) (vPhys k) (vVirt k)‖ ≤ M)
    (hz0 : Filter.Tendsto z l (nhds 0)) :
    Filter.Tendsto (fun k ↦ vVirt k - vPhys k) l (nhds 0) := by
  have hnorm0 : Filter.Tendsto (fun k ↦ ‖z k‖ * M) l (nhds 0) := by
    simpa using (hz0.norm.mul_const M)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm0
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hz_ne, hcur] with k hzk hck
  rw [norm_sub_coupledTerminal_eq hzk]
  exact mul_le_mul_of_nonneg_left hck (norm_nonneg _)

/-- Fixed-point operator `w ↦ vPhys - z * star S / star w` for the coupled virtual-terminal
equation. -/
@[expose]
noncomputable def coupledMap (z vPhys S w : ℂ) : ℂ := vPhys - z * star S / star w

lemma coupledMap_def (z vPhys S w : ℂ) :
    coupledMap z vPhys S w = vPhys - z * star S / star w := rfl

@[simp, grind =]
lemma coupledMap_apply (z vPhys S w : ℂ) :
    coupledMap z vPhys S w = vPhys - z * star S / star w := rfl

/-- Local existence and uniqueness for the coupled virtual-terminal equation via Banach's
contraction theorem: when `z ≠ 0`, `vPhys ≠ 0`, and `4 * ‖z‖ * ‖S‖ < ‖vPhys‖ ^ 2`, there is a
unique solution `vVirt` in `Metric.closedBall vPhys (‖vPhys‖ / 2)`. -/
theorem existsUnique_coupledTerminalKCL_closedBall {z vPhys S : ℂ} (hz : z ≠ 0) (hv : vPhys ≠ 0)
    (hsmall : 4 * ‖z‖ * ‖S‖ < ‖vPhys‖ ^ 2) :
    ∃! vVirt : ℂ, vVirt ∈ Metric.closedBall vPhys (‖vPhys‖ / 2) ∧
      coupledTerminalKCL z vPhys vVirt S := by
  let r : ℝ := ‖vPhys‖ / 2
  have hv_pos : 0 < ‖vPhys‖ := norm_pos_iff.mpr hv
  have hr_pos : 0 < r := half_pos hv_pos
  have hball_lb : ∀ w ∈ Metric.closedBall vPhys r, r ≤ ‖w‖ := by
    intro w hw
    have hdist : ‖w - vPhys‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have htri : ‖vPhys‖ - ‖w‖ ≤ ‖vPhys - w‖ := norm_sub_norm_le vPhys w
    rw [norm_sub_rev] at htri
    dsimp [r] at hdist ⊢
    linarith
  have hball_ne : ∀ w ∈ Metric.closedBall vPhys r, w ≠ 0 := fun w hw ↦
    norm_pos_iff.mp (lt_of_lt_of_le hr_pos (hball_lb w hw))
  let B : Set ℂ := Metric.closedBall vPhys r
  have hmaps : Set.MapsTo (coupledMap z vPhys S) B B := by
    intro w hw
    have hw_lb : r ≤ ‖w‖ := hball_lb w hw
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr_pos hw_lb
    rw [Metric.mem_closedBall, dist_eq_norm, coupledMap_apply, sub_sub_cancel_left, norm_neg,
      norm_div, norm_mul, norm_star, norm_star, div_le_iff₀ hw_pos]
    have hmul : ‖z‖ * ‖S‖ < r * r := by
      dsimp [r]
      nlinarith
    exact hmul.le.trans (mul_le_mul_of_nonneg_left hw_lb hr_pos.le)
  let kReal : ℝ := 4 * ‖z‖ * ‖S‖ / ‖vPhys‖ ^ 2
  have hk_nn : 0 ≤ kReal := by positivity
  have hk_lt : kReal < 1 := (div_lt_one (pow_pos hv_pos 2)).mpr hsmall
  let K : NNReal := ⟨kReal, hk_nn⟩
  have hK_lt : K < 1 := hk_lt
  have hcontract : ContractingWith K (hmaps.restrict (coupledMap z vPhys S) B B) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    have hw₁_lb : r ≤ ‖w₁.val‖ := hball_lb w₁.val w₁.property
    have hw₂_lb : r ≤ ‖w₂.val‖ := hball_lb w₂.val w₂.property
    have hw₁_ne : star w₁.val ≠ 0 := star_ne_zero.mpr (hball_ne w₁.val w₁.property)
    have hw₂_ne : star w₂.val ≠ 0 := star_ne_zero.mpr (hball_ne w₂.val w₂.property)
    have hdiff : coupledMap z vPhys S w₁.val - coupledMap z vPhys S w₂.val =
        z * star S * (star w₁.val - star w₂.val) / (star w₁.val * star w₂.val) := by
      rw [coupledMap_apply, coupledMap_apply]
      field_simp [hw₁_ne, hw₂_ne]
      ring
    change dist (coupledMap z vPhys S w₁.val) (coupledMap z vPhys S w₂.val) ≤
      (K : ℝ) * dist w₁.val w₂.val
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_div, norm_mul, norm_mul, norm_mul,
      norm_star, norm_star, norm_star, ← star_sub, norm_star]
    have hprod_ge : ‖vPhys‖ ^ 2 / 4 ≤ ‖w₁.val‖ * ‖w₂.val‖ := by
      have hr2 : ‖vPhys‖ ^ 2 / 4 = r * r := by dsimp [r]; ring
      rw [hr2]
      exact mul_le_mul hw₁_lb hw₂_lb hr_pos.le (norm_nonneg _)
    have hinv : (‖w₁.val‖ * ‖w₂.val‖)⁻¹ ≤ (‖vPhys‖ ^ 2 / 4)⁻¹ :=
      inv_anti₀ (by positivity) hprod_ge
    calc
      ‖z‖ * ‖S‖ * ‖w₁.val - w₂.val‖ / (‖w₁.val‖ * ‖w₂.val‖)
        = (‖z‖ * ‖S‖ * ‖w₁.val - w₂.val‖) * (‖w₁.val‖ * ‖w₂.val‖)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (‖z‖ * ‖S‖ * ‖w₁.val - w₂.val‖) * (‖vPhys‖ ^ 2 / 4)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (K : ℝ) * ‖w₁.val - w₂.val‖ := by
          change _ = kReal * ‖w₁.val - w₂.val‖
          dsimp [kReal]
          ring
  obtain ⟨vFix, hvFix_mem, hvFix_fp, -, -⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self hr_pos.le)
    (edist_ne_top _ _)
  have hequiv : ∀ w : ℂ, w ∈ B → (coupledTerminalKCL z vPhys w S ↔ coupledMap z vPhys S w = w) := by
    intro w hw
    rw [coupledTerminalKCL_iff_voltageDrop hz, coupledMap_apply]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  refine ⟨vFix, ⟨hvFix_mem, (hequiv vFix hvFix_mem).mpr hvFix_fp.eq⟩, ?_⟩
  rintro w ⟨hw_ball, hw_kcl⟩
  have hw_fp : coupledMap z vPhys S w = w := (hequiv w hw_ball).mp hw_kcl
  have hdist : dist (⟨w, hw_ball⟩ : B) ⟨vFix, hvFix_mem⟩ ≤
      (K : ℝ) * dist (⟨w, hw_ball⟩ : B) ⟨vFix, hvFix_mem⟩ := by
    have hlip := hcontract.2.dist_le_mul ⟨w, hw_ball⟩ ⟨vFix, hvFix_mem⟩
    have hw_sub : hmaps.restrict (coupledMap z vPhys S) B B ⟨w, hw_ball⟩ = ⟨w, hw_ball⟩ :=
      Subtype.ext hw_fp
    have hv_sub :
        hmaps.restrict (coupledMap z vPhys S) B B ⟨vFix, hvFix_mem⟩ = ⟨vFix, hvFix_mem⟩ :=
      Subtype.ext hvFix_fp.eq
    rwa [hw_sub, hv_sub] at hlip
  have hK : (K : ℝ) < 1 := hK_lt
  have hzero : dist (⟨w, hw_ball⟩ : B) ⟨vFix, hvFix_mem⟩ = 0 := by
    nlinarith [dist_nonneg (x := (⟨w, hw_ball⟩ : B)) (y := ⟨vFix, hvFix_mem⟩)]
  exact congrArg Subtype.val (dist_eq_zero.mp hzero)

/-- A posteriori voltage-separation bound for any coupled virtual-terminal solution inside
`Metric.closedBall vPhys (‖vPhys‖ / 2)`: `‖vVirt - vPhys‖ ≤ 2 * ‖z‖ * ‖S‖ / ‖vPhys‖`. -/
theorem norm_sub_le_of_coupledTerminalKCL_mem_closedBall {z vPhys vVirt S : ℂ}
    (hz : z ≠ 0) (hv : vPhys ≠ 0) (hmem : vVirt ∈ Metric.closedBall vPhys (‖vPhys‖ / 2))
    (hkcl : coupledTerminalKCL z vPhys vVirt S) :
    ‖vVirt - vPhys‖ ≤ 2 * ‖z‖ * ‖S‖ / ‖vPhys‖ := by
  have hv_pos : 0 < ‖vPhys‖ := norm_pos_iff.mpr hv
  have hdist : ‖vVirt - vPhys‖ ≤ ‖vPhys‖ / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  have htri : ‖vPhys‖ - ‖vVirt‖ ≤ ‖vPhys - vVirt‖ := norm_sub_norm_le vPhys vVirt
  rw [norm_sub_rev] at htri
  have hvirt_lb : ‖vPhys‖ / 2 ≤ ‖vVirt‖ := by linarith
  have hdrop := (coupledTerminalKCL_iff_voltageDrop hz vPhys vVirt S).mp hkcl
  rw [hdrop, norm_div, norm_mul, norm_neg, norm_star, norm_star]
  calc
    ‖z‖ * ‖S‖ / ‖vVirt‖ ≤ ‖z‖ * ‖S‖ / (‖vPhys‖ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hv_pos) hvirt_lb
    _ = 2 * ‖z‖ * ‖S‖ / ‖vPhys‖ := by ring

end VirtualCoupling

/-! ### Weighted Least-Squares Objective -/

section WLSObjective

/-- Weighted least-squares (WLS) state-estimation objective
`∑ m ∈ s, ((z m - h m x) / σ m) ^ 2` over a finite measurement set `s`. -/
@[expose]
noncomputable def wlsObjective {M X : Type*} (s : Finset M) (z : M → ℝ) (h : M → X → ℝ)
    (σ : M → ℝ) (x : X) : ℝ :=
  ∑ m ∈ s, ((z m - h m x) / σ m) ^ 2

lemma wlsObjective_def {M X : Type*} (s : Finset M) (z : M → ℝ) (h : M → X → ℝ)
    (σ : M → ℝ) (x : X) :
    wlsObjective s z h σ x = ∑ m ∈ s, ((z m - h m x) / σ m) ^ 2 := rfl

@[simp, grind =]
lemma wlsObjective_apply {M X : Type*} (s : Finset M) (z : M → ℝ) (h : M → X → ℝ)
    (σ : M → ℝ) (x : X) :
    wlsObjective s z h σ x = ∑ m ∈ s, ((z m - h m x) / σ m) ^ 2 := rfl

/-- Nonnegativity of `wlsObjective`. -/
theorem wlsObjective_nonneg {M X : Type*} (s : Finset M) (z : M → ℝ) (h : M → X → ℝ)
    (σ : M → ℝ) (x : X) : 0 ≤ wlsObjective s z h σ x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under nonzero measurement standard deviations `σ m ≠ 0` on `s`, `wlsObjective` vanishes iff
every measurement residual `h m x = z m` vanishes on `s`. -/
theorem wlsObjective_eq_zero_iff {M X : Type*} (s : Finset M) (z : M → ℝ) (h : M → X → ℝ)
    (σ : M → ℝ) (hσ : ∀ m ∈ s, σ m ≠ 0) (x : X) :
    wlsObjective s z h σ x = 0 ↔ ∀ m ∈ s, h m x = z m := by
  rw [wlsObjective_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun m hm ↦ ?_
  rw [sq_eq_zero_iff, div_eq_zero_iff, or_iff_left (hσ m hm), sub_eq_zero, eq_comm]

end WLSObjective

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete two-bus resistive-inductive non-vacuity witness: with admittance `y = 4 - 3i` and
voltages `V 0 = 1.02`, `V 1 = 0.98 - 0.04i`, total active branch loss is strictly positive
(`0.0128 > 0`). -/
private theorem twoBusNetwork_activeLoss_witness :
    let net : ACNetwork (Fin 2) (Fin 1) :=
      { src := fun _ ↦ 0
        dst := fun _ ↦ 1
        admittance := fun _ ↦ ⟨4, -3⟩
        slack := 0 }
    let V : Fin 2 → ℂ := ![⟨1.02, 0⟩, ⟨0.98, -0.04⟩]
    ∑ i : Fin 2, nodalOutActivePower net V i = (0.0128 : ℝ) ∧
      0 < ∑ i : Fin 2, nodalOutActivePower net V i := by
  intro net V
  have hsum : ∑ i : Fin 2, nodalOutActivePower net V i =
      (net.admittance 0).re * ‖V 0 - V 1‖ ^ 2 := by
    rw [sum_nodalOutActivePower_eq_sum_re_admittance_mul_norm_sq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
  have hnorm : ‖V 0 - V 1‖ ^ 2 = (0.0032 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [V]
  rw [hsum, hnorm]
  norm_num [net]

/-- Sharpness witness for nonnegative branch conductance in `sum_nodalOutActivePower_nonneg`:
when `y = -1` (`y.re = -1 < 0`), total nodal outgoing active power is strictly negative
(`-1 < 0`). -/
private theorem negativeConductance_negativeLoss_witness :
    let net : ACNetwork (Fin 2) (Fin 1) :=
      { src := fun _ ↦ 0
        dst := fun _ ↦ 1
        admittance := fun _ ↦ -1
        slack := 0 }
    let V : Fin 2 → ℂ := ![1, 0]
    (net.admittance 0).re < 0 ∧ ∑ i : Fin 2, nodalOutActivePower net V i < 0 := by
  intro net V
  refine ⟨by norm_num [net], ?_⟩
  rw [sum_nodalOutActivePower_eq_sum_re_admittance_mul_norm_sq, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  have hnorm : ‖V 0 - V 1‖ ^ 2 = (1 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [V]
  rw [hnorm]
  norm_num [net]

/-- Sharpness witness for `V i ≠ 0` in `isCurrentKCL_iff_isPowerBalance`: at `V = 0`, power
balance holds for `sInj = 0` and `iInj = ![1, -1]` satisfies `V i * star (iInj i) = sInj i`,
whereas current KCL fails (`nodalOutCurrent net V 0 = 0 ≠ 1`). -/
private theorem zeroVoltage_currentKCL_not_powerBalance_witness :
    let net : ACNetwork (Fin 2) (Fin 1) :=
      { src := fun _ ↦ 0
        dst := fun _ ↦ 1
        admittance := fun _ ↦ 1
        slack := 0 }
    let V : Fin 2 → ℂ := 0
    let iInj : Fin 2 → ℂ := ![1, -1]
    let sInj : Fin 2 → ℂ := 0
    (∀ i : Fin 2, V i * star (iInj i) = sInj i) ∧
      IsPowerBalance net V sInj ∧ ¬ IsCurrentKCL net V iInj := by
  intro net V iInj sInj
  refine ⟨fun i ↦ by simp [V, sInj], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [net, V, sInj, nodalOutComplexPower_apply, branchComplexPower_apply]
  · intro hkcl
    have h0 := (isCurrentKCL_iff net V iInj).mp hkcl 0
    simp [net, V, iInj, nodalOutCurrent_apply, branchCurrent_apply] at h0

end Witnesses

end PaperLib.Optimization.ACPowerFlow
