module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Capacity Saturation Responses and Proportional Flow Rationing

This module develops domain-agnostic scalar capacity-inhibition responses and proportional
flow-rationing operators for discrete- and continuous-time compartmental dynamical systems:

1. **Beverton–Holt rational inhibition (`PaperLib.Dynamics.Compartmental.bevertonHolt`)**: the
   smooth saturating transition rate $r / (1 + \alpha x / K)$, its boundary values at zero state,
   zero baseline rate, and zero competition intensity, nonnegativity, positivity, upper bound by
   the baseline rate $r$, monotonicity and strict monotonicity in state, competition intensity,
   baseline rate, and capacity scale, and asymptotic decay to zero as $x \to +\infty$.
2. **Piecewise-linear capacity truncation (`PaperLib.Dynamics.Compartmental.linearCap`)**: the
   hard-cap rate $r \max(1 - x / K, 0)$, its exact piecewise regimes below and above capacity $K$,
   nonnegativity, upper bound by $r$, and monotonicity in state, baseline rate, and capacity scale.
3. **Mutual domination and total recruitment flux ceilings**: pointwise domination of `linearCap`
   by unit-crowding `bevertonHolt` on $[0, \infty)$ with equality at zero state, together with
   nonnegativity and uniform global upper bounds $r K / \alpha$ and $r K / 4$ on the density-scaled
   recruitment fluxes $x \mapsto x s(x)$.
4. **Proportional capacity rationing (`PaperLib.Dynamics.Compartmental.cappedTotal`,
   `PaperLib.Dynamics.Compartmental.rationedFlow`, `PaperLib.Dynamics.Compartmental.cappedTotal₂`,
   `PaperLib.Dynamics.Compartmental.rationedShare₂`)**: aggregate flow truncation
   $\min(V, \sum_{j \in s} c_j)$ and proportional allocation
   $\min(V, \sum_{j \in s} c_j) \cdot (c_i / \sum_{j \in s} c_j)$ across a finite index set $s$ of
   competing demands, together with conservation of realized total flow, capacity saturation,
   individual demand bounds, exact fulfillment in the unsaturated regime, strict rationing in the
   oversubscribed regime, preservation of relative demand shares, and binary two-pool
   specializations.

## Main declarations

- `PaperLib.Dynamics.Compartmental.bevertonHolt`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_def`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_zero_state`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_zero_rate`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_zero_competition`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_mul_rate`: Beverton–Holt rational saturation
  response $r / (1 + \alpha x / K)$ and boundary/scaling identities.
- `PaperLib.Dynamics.Compartmental.bevertonHolt_nonneg`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_pos`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_le_max`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_antitoneOn_state`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_strictAntiOn_state`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_antitoneOn_competition`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_strictAntiOn_competition`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_monotone_rate`,
  `PaperLib.Dynamics.Compartmental.bevertonHolt_monotoneOn_capacity`,
  `PaperLib.Dynamics.Compartmental.tendsto_bevertonHolt_atTop`: positivity, bounds, monotonicity,
  strict monotonicity, and large-state asymptotics of `bevertonHolt`.
- `PaperLib.Dynamics.Compartmental.linearCap`,
  `PaperLib.Dynamics.Compartmental.linearCap_def`,
  `PaperLib.Dynamics.Compartmental.linearCap_zero_state`,
  `PaperLib.Dynamics.Compartmental.linearCap_zero_rate`,
  `PaperLib.Dynamics.Compartmental.linearCap_mul_rate`,
  `PaperLib.Dynamics.Compartmental.linearCap_eq_of_le`,
  `PaperLib.Dynamics.Compartmental.linearCap_pos_of_lt`: piecewise-linear capacity truncation
  response $r \max(1 - x / K, 0)$ and regime identities.
- `PaperLib.Dynamics.Compartmental.linearCap_nonneg`,
  `PaperLib.Dynamics.Compartmental.linearCap_le_max`,
  `PaperLib.Dynamics.Compartmental.linearCap_eq_zero_of_ge`,
  `PaperLib.Dynamics.Compartmental.linearCap_antitone_state`,
  `PaperLib.Dynamics.Compartmental.linearCap_monotone_rate`,
  `PaperLib.Dynamics.Compartmental.linearCap_monotoneOn_capacity`: bounds, saturation cutoff, and
  monotonicity of `linearCap`.
- `PaperLib.Dynamics.Compartmental.linearCap_le_bevertonHolt_one`,
  `PaperLib.Dynamics.Compartmental.linearCap_zero_eq_bevertonHolt_one_zero`,
  `PaperLib.Dynamics.Compartmental.mul_bevertonHolt_nonneg`,
  `PaperLib.Dynamics.Compartmental.mul_bevertonHolt_le`,
  `PaperLib.Dynamics.Compartmental.mul_linearCap_nonneg`,
  `PaperLib.Dynamics.Compartmental.mul_linearCap_le`: mutual domination between `linearCap` and
  `bevertonHolt` at unit crowding, and uniform recruitment flux ceilings $r K / \alpha$ and
  $r K / 4$.
- `PaperLib.Dynamics.Compartmental.cappedTotal`,
  `PaperLib.Dynamics.Compartmental.cappedTotal_def`,
  `PaperLib.Dynamics.Compartmental.rationedFlow`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_def`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_zero_demand`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_eq_zero_of_eq_zero`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_def`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_comm`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_def`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_zero_right`,
  `PaperLib.Dynamics.Compartmental.cappedTotal_univ_fin_two`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_univ_fin_two_one`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_univ_fin_two_zero`: aggregate capped flow and
  proportional capacity rationing across finite pools and two-pool systems.
- `PaperLib.Dynamics.Compartmental.cappedTotal_nonneg`,
  `PaperLib.Dynamics.Compartmental.cappedTotal_pos`,
  `PaperLib.Dynamics.Compartmental.cappedTotal_le_cap`,
  `PaperLib.Dynamics.Compartmental.cappedTotal_le_sum`,
  `PaperLib.Dynamics.Compartmental.cappedTotal_eq_sum_of_sum_le`,
  `PaperLib.Dynamics.Compartmental.cappedTotal_eq_cap_of_le_sum`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_nonneg`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_pos`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_le_demand`,
  `PaperLib.Dynamics.Compartmental.sum_rationedFlow_eq_cappedTotal`,
  `PaperLib.Dynamics.Compartmental.sum_rationedFlow_eq_cap_of_le_sum`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_eq_demand_of_sum_le`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_lt_demand_of_lt_sum`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_div_cappedTotal_of_ne_zero`,
  `PaperLib.Dynamics.Compartmental.rationedFlow_div_cappedTotal`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_nonneg`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_pos`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_le_cap`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_le_add`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_eq_add_of_add_le`,
  `PaperLib.Dynamics.Compartmental.cappedTotal₂_eq_cap_of_le_add`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_nonneg`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_pos`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_le_right`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_add_swap_eq_cappedTotal₂`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_add_swap_eq_cap_of_le_add`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_eq_right_of_add_le`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_lt_right_of_lt_add`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_div_cappedTotal₂_of_ne_zero`,
  `PaperLib.Dynamics.Compartmental.rationedShare₂_div_cappedTotal₂`: conservation, capacity
  saturation, demand bounds, unsaturated/oversubscribed regimes, and relative-share invariance
  under proportional rationing.

## References

- F. Brauer and C. Castillo-Chavez, *Mathematical Models in Population Biology and Epidemiology*,
  2nd ed., Texts in Applied Mathematics 40, Springer, New York, 2012,
  DOI `10.1007/978-1-4614-1686-9`, ISBN `978-1-4614-1685-2`.
- J. A. Jacquez and C. P. Simon, *Qualitative Theory of Compartmental Systems*, SIAM Review, 1993,
  DOI `10.1137/1035003`.
- W. M. Haddad and V. Chellaboina, *Stability theory for nonnegative and compartmental dynamical
  systems with time delay*, Systems & Control Letters, 2003,
  DOI `10.1016/j.sysconle.2003.09.006`.
* Oluwatosin Babasola, Olayemi Adeyemi, Ron Buckmire, Daozhou Gao, Maila Hallare, et al., *A
  Discrete-Time Model of the Academic Pipeline in Mathematical Sciences with Constrained Hiring
  in the United States*, arXiv:2602.12188 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics.Compartmental

/-! ### Beverton–Holt rational saturation -/

section BevertonHolt

/-- The Beverton–Holt rational saturation response $r / (1 + \alpha x / K)$ with baseline rate $r$,
competition intensity $\alpha$, capacity scale $K$, and state $x$. -/
noncomputable def bevertonHolt (r α K x : ℝ) : ℝ :=
  r / (1 + α * x / K)

/-- Unfolding equation for `bevertonHolt`. -/
theorem bevertonHolt_def (r α K x : ℝ) :
    bevertonHolt r α K x = r / (1 + α * x / K) := by rfl

/-- At zero state $x = 0$, `bevertonHolt` equals the uninhibited baseline rate $r$. -/
@[simp, grind =]
theorem bevertonHolt_zero_state (r α K : ℝ) :
    bevertonHolt r α K 0 = r := by
  simp [bevertonHolt]

/-- At zero baseline rate $r = 0$, `bevertonHolt` vanishes identically. -/
@[simp, grind =]
theorem bevertonHolt_zero_rate (α K x : ℝ) :
    bevertonHolt 0 α K x = 0 := by
  simp [bevertonHolt]

/-- At zero competition intensity $\alpha = 0$, `bevertonHolt` equals the baseline rate $r$. -/
@[simp, grind =]
theorem bevertonHolt_zero_competition (r K x : ℝ) :
    bevertonHolt r 0 K x = r := by
  simp [bevertonHolt]

/-- Linear scaling of `bevertonHolt` with respect to the baseline rate parameter. -/
theorem bevertonHolt_mul_rate (c r α K x : ℝ) :
    bevertonHolt (c * r) α K x = c * bevertonHolt r α K x :=
  mul_div_assoc c r (1 + α * x / K)

/-- For $r \ge 0$, $\alpha \ge 0$, $K > 0$, and $x \ge 0$, `bevertonHolt r α K x` is nonnegative. -/
theorem bevertonHolt_nonneg {r α K x : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hK : 0 < K) (hx : 0 ≤ x) :
    0 ≤ bevertonHolt r α K x :=
  div_nonneg hr (add_nonneg zero_le_one (div_nonneg (mul_nonneg hα hx) hK.le))

/-- For $r > 0$, $\alpha \ge 0$, $K > 0$, and $x \ge 0$, `bevertonHolt r α K x` is strictly
positive. -/
theorem bevertonHolt_pos {r α K x : ℝ}
    (hr : 0 < r) (hα : 0 ≤ α) (hK : 0 < K) (hx : 0 ≤ x) :
    0 < bevertonHolt r α K x :=
  div_pos hr (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hα hx) hK.le))

/-- For $r \ge 0$, $\alpha \ge 0$, $K > 0$, and $x \ge 0$, `bevertonHolt r α K x` does not exceed
the baseline rate $r$. -/
theorem bevertonHolt_le_max {r α K x : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hK : 0 < K) (hx : 0 ≤ x) :
    bevertonHolt r α K x ≤ r :=
  div_le_self hr (le_add_of_nonneg_right (div_nonneg (mul_nonneg hα hx) hK.le))

/-- For $r \ge 0$, $\alpha \ge 0$, and $K > 0$, `bevertonHolt r α K` is antitone on $[0, \infty)$.
-/
theorem bevertonHolt_antitoneOn_state {r α K : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hK : 0 < K) :
    AntitoneOn (bevertonHolt r α K) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hden_pos : 0 < 1 + α * x / K :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hα hx) hK.le)
  have hden_le : 1 + α * x / K ≤ 1 + α * y / K :=
    add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hα) hK.le) 1
  exact div_le_div_of_nonneg_left hr hden_pos hden_le

/-- For $r > 0$, $\alpha > 0$, and $K > 0$, `bevertonHolt r α K` is strictly antitone on
$[0, \infty)$. -/
theorem bevertonHolt_strictAntiOn_state {r α K : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hK : 0 < K) :
    StrictAntiOn (bevertonHolt r α K) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hden_pos : 0 < 1 + α * x / K :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hα.le hx) hK.le)
  have hden_lt : 1 + α * x / K < 1 + α * y / K :=
    add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hα) hK) 1
  exact div_lt_div_of_pos_left hr hden_pos hden_lt

/-- For $r \ge 0$, $K > 0$, and $x \ge 0$, `fun α ↦ bevertonHolt r α K x` is antitone on
$[0, \infty)$. -/
theorem bevertonHolt_antitoneOn_competition {r K x : ℝ}
    (hr : 0 ≤ r) (hK : 0 < K) (hx : 0 ≤ x) :
    AntitoneOn (fun α ↦ bevertonHolt r α K x) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ _ hα
  have hden_pos : 0 < 1 + α₁ * x / K :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hα₁ hx) hK.le)
  have hden_le : 1 + α₁ * x / K ≤ 1 + α₂ * x / K :=
    add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα hx) hK.le) 1
  exact div_le_div_of_nonneg_left hr hden_pos hden_le

/-- For $r > 0$, $K > 0$, and $x > 0$, `fun α ↦ bevertonHolt r α K x` is strictly antitone on
$[0, \infty)$. -/
theorem bevertonHolt_strictAntiOn_competition {r K x : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hx : 0 < x) :
    StrictAntiOn (fun α ↦ bevertonHolt r α K x) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ _ hα
  have hden_pos : 0 < 1 + α₁ * x / K :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hα₁ hx.le) hK.le)
  have hden_lt : 1 + α₁ * x / K < 1 + α₂ * x / K :=
    add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hα hx) hK) 1
  exact div_lt_div_of_pos_left hr hden_pos hden_lt

/-- For $\alpha \ge 0$, $K > 0$, and $x \ge 0$, `fun r ↦ bevertonHolt r α K x` is monotone on
$\mathbb{R}$. -/
theorem bevertonHolt_monotone_rate {α K x : ℝ}
    (hα : 0 ≤ α) (hK : 0 < K) (hx : 0 ≤ x) :
    Monotone (fun r ↦ bevertonHolt r α K x) := by
  intro r₁ r₂ hr
  exact div_le_div_of_nonneg_right hr
    (add_nonneg zero_le_one (div_nonneg (mul_nonneg hα hx) hK.le))

/-- For $r \ge 0$, $\alpha \ge 0$, and $x \ge 0$, `fun K ↦ bevertonHolt r α K x` is monotone on
$(0, \infty)$. -/
theorem bevertonHolt_monotoneOn_capacity {r α x : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hx : 0 ≤ x) :
    MonotoneOn (fun K ↦ bevertonHolt r α K x) (Set.Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ hK
  have hnum : 0 ≤ α * x := mul_nonneg hα hx
  have hden_pos : 0 < 1 + α * x / K₂ :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hnum (Set.mem_Ioi.mp hK₂).le)
  have hden_le : 1 + α * x / K₂ ≤ 1 + α * x / K₁ :=
    add_le_add_right (div_le_div_of_nonneg_left hnum hK₁ hK) 1
  exact div_le_div_of_nonneg_left hr hden_pos hden_le

/-- For any baseline rate $r \in \mathbb{R}$, $\alpha > 0$, and $K > 0$, the Beverton–Holt response
`bevertonHolt r α K x` tends to $0$ as $x \to +\infty$. -/
theorem tendsto_bevertonHolt_atTop {α K : ℝ} (r : ℝ) (hα : 0 < α) (hK : 0 < K) :
    Filter.Tendsto (bevertonHolt r α K) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun x : ℝ ↦ α * x / K) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id).atTop_div_const hK
  have hden : Filter.Tendsto (fun x : ℝ ↦ 1 + α * x / K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop 1 hlin
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 + α * x / K)⁻¹) Filter.atTop (nhds 0) :=
    hden.inv_tendsto_atTop
  change Filter.Tendsto (fun x ↦ r / (1 + α * x / K)) Filter.atTop (nhds 0)
  simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul r

end BevertonHolt

/-! ### Piecewise-linear capacity truncation -/

section LinearCap

/-- The piecewise-linear capacity truncation response $r \max(1 - x / K, 0)$ with baseline rate
$r$, capacity threshold $K$, and state $x$. -/
noncomputable def linearCap (r K x : ℝ) : ℝ :=
  r * max (1 - x / K) 0

/-- Unfolding equation for `linearCap`. -/
theorem linearCap_def (r K x : ℝ) :
    linearCap r K x = r * max (1 - x / K) 0 := by rfl

/-- At zero state $x = 0$, `linearCap` equals the baseline rate $r$. -/
@[simp, grind =]
theorem linearCap_zero_state (r K : ℝ) :
    linearCap r K 0 = r := by
  simp [linearCap]

/-- At zero baseline rate $r = 0$, `linearCap` vanishes identically. -/
@[simp, grind =]
theorem linearCap_zero_rate (K x : ℝ) :
    linearCap 0 K x = 0 := by
  simp [linearCap]

/-- Linear scaling of `linearCap` with respect to the baseline rate parameter. -/
theorem linearCap_mul_rate (c r K x : ℝ) :
    linearCap (c * r) K x = c * linearCap r K x :=
  mul_assoc c r (max (1 - x / K) 0)

/-- For $r \ge 0$ and arbitrary $K, x \in \mathbb{R}$, `linearCap r K x` is nonnegative. -/
theorem linearCap_nonneg {r : ℝ} (hr : 0 ≤ r) (K x : ℝ) :
    0 ≤ linearCap r K x :=
  mul_nonneg hr (le_max_right (1 - x / K) 0)

/-- For $r \ge 0$, $K > 0$, and $x \ge 0$, `linearCap r K x` does not exceed $r$. -/
theorem linearCap_le_max {r K x : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hx : 0 ≤ x) :
    linearCap r K x ≤ r :=
  mul_le_of_le_one_right hr (max_le (sub_le_self 1 (div_nonneg hx hK.le)) zero_le_one)

/-- Below capacity ($0 < K$ and $x \le K$), `linearCap r K x` equals the affine rate
$r (1 - x / K)$. -/
theorem linearCap_eq_of_le {K x : ℝ} (r : ℝ) (hK : 0 < K) (hx : x ≤ K) :
    linearCap r K x = r * (1 - x / K) := by
  rw [linearCap_def, max_eq_left (sub_nonneg.mpr ((div_le_one hK).mpr hx))]

/-- Strictly below capacity ($r > 0$, $K > 0$, and $x < K$), `linearCap r K x` is strictly
positive. -/
theorem linearCap_pos_of_lt {r K x : ℝ} (hr : 0 < r) (hK : 0 < K) (hx : x < K) :
    0 < linearCap r K x :=
  mul_pos hr (lt_max_of_lt_left (sub_pos.mpr ((div_lt_one hK).mpr hx)))

/-- At or above capacity ($0 < K \le x$), `linearCap r K x` vanishes. -/
theorem linearCap_eq_zero_of_ge {K x : ℝ} (r : ℝ) (hK : 0 < K) (hx : K ≤ x) :
    linearCap r K x = 0 := by
  rw [linearCap_def, max_eq_right (sub_nonpos.mpr ((one_le_div hK).mpr hx)), mul_zero]

/-- For $r \ge 0$ and $K > 0$, `linearCap r K` is antitone on $\mathbb{R}$. -/
theorem linearCap_antitone_state {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) :
    Antitone (linearCap r K) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left
    (max_le_max_right 0 (sub_le_sub_left (div_le_div_of_nonneg_right hxy hK.le) 1)) hr

/-- For any $K, x \in \mathbb{R}$, `fun r ↦ linearCap r K x` is monotone. -/
theorem linearCap_monotone_rate (K x : ℝ) :
    Monotone (fun r ↦ linearCap r K x) := by
  intro r₁ r₂ hr
  exact mul_le_mul_of_nonneg_right hr (le_max_right (1 - x / K) 0)

/-- For $r \ge 0$ and $x \ge 0$, `fun K ↦ linearCap r K x` is monotone on $(0, \infty)$. -/
theorem linearCap_monotoneOn_capacity {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    MonotoneOn (fun K ↦ linearCap r K x) (Set.Ioi 0) := by
  intro K₁ hK₁ K₂ _ hK
  exact mul_le_mul_of_nonneg_left
    (max_le_max_right 0 (sub_le_sub_left (div_le_div_of_nonneg_left hx hK₁ hK) 1)) hr

end LinearCap

/-! ### Mutual domination and total recruitment flux ceilings -/

section FluxBounds

/-- For $r \ge 0$, $K > 0$, and $x \ge 0$, the piecewise-linear truncation `linearCap r K x` is
dominated by the unit-crowding Beverton–Holt response `bevertonHolt r 1 K x`. -/
theorem linearCap_le_bevertonHolt_one {r K x : ℝ}
    (hr : 0 ≤ r) (hK : 0 < K) (hx : 0 ≤ x) :
    linearCap r K x ≤ bevertonHolt r 1 K x := by
  rcases le_total K x with hKx | hxK
  · rw [linearCap_eq_zero_of_ge r hK hKx]
    exact bevertonHolt_nonneg hr zero_le_one hK hx
  · rw [linearCap_eq_of_le r hK hxK, bevertonHolt_def, one_mul]
    have hden : 0 < 1 + x / K := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx hK.le)
    rw [le_div_iff₀ hden, mul_assoc]
    refine mul_le_of_le_one_right hr ?_
    nlinarith [sq_nonneg (x / K)]

/-- At zero state $x = 0$, `linearCap r K 0` and `bevertonHolt r 1 K 0` coincide for all
$r, K \in \mathbb{R}$. -/
theorem linearCap_zero_eq_bevertonHolt_one_zero (r K : ℝ) :
    linearCap r K 0 = bevertonHolt r 1 K 0 := by
  rw [linearCap_zero_state, bevertonHolt_zero_state]

/-- For $r \ge 0$, $\alpha \ge 0$, $K > 0$, and $x \ge 0$, the Beverton–Holt recruitment flux
`x * bevertonHolt r α K x` is nonnegative. -/
theorem mul_bevertonHolt_nonneg {r α K x : ℝ}
    (hr : 0 ≤ r) (hα : 0 ≤ α) (hK : 0 < K) (hx : 0 ≤ x) :
    0 ≤ x * bevertonHolt r α K x :=
  mul_nonneg hx (bevertonHolt_nonneg hr hα hK hx)

/-- For $r \ge 0$, $\alpha > 0$, $K > 0$, and $x \ge 0$, the Beverton–Holt recruitment flux
`x * bevertonHolt r α K x` is bounded above by $r K / \alpha$. -/
theorem mul_bevertonHolt_le {r α K x : ℝ}
    (hr : 0 ≤ r) (hα : 0 < α) (hK : 0 < K) (hx : 0 ≤ x) :
    x * bevertonHolt r α K x ≤ r * K / α := by
  rw [bevertonHolt_def, ← mul_div_assoc]
  have hden : 0 < 1 + α * x / K :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hα.le hx) hK.le)
  rw [div_le_div_iff₀ hden hα]
  have hK_cancel : r * K * (1 + α * x / K) = r * K + x * r * α := by
    calc
      r * K * (1 + α * x / K) = r * K + r * (K * (α * x / K)) := by ring
      _ = r * K + r * (α * x) := by rw [mul_div_cancel₀ _ hK.ne']
      _ = r * K + x * r * α := by ring
  rw [hK_cancel]
  exact le_add_of_nonneg_left (mul_nonneg hr hK.le)

/-- For $r \ge 0$, arbitrary $K \in \mathbb{R}$, and $x \ge 0$, the truncated-cap recruitment flux
`x * linearCap r K x` is nonnegative. -/
theorem mul_linearCap_nonneg {r : ℝ} (hr : 0 ≤ r) (K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * linearCap r K x :=
  mul_nonneg hx (linearCap_nonneg hr K x)

/-- For $r \ge 0$, $K > 0$, and all $x \in \mathbb{R}$, the truncated-cap recruitment flux
`x * linearCap r K x` is bounded above by $r K / 4$. -/
theorem mul_linearCap_le {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (x : ℝ) :
    x * linearCap r K x ≤ r * K / 4 := by
  rcases le_total K x with hKx | hxK
  · rw [linearCap_eq_zero_of_ge r hK hKx, mul_zero]
    exact div_nonneg (mul_nonneg hr hK.le) (by norm_num)
  · rw [linearCap_eq_of_le r hK hxK]
    have hquad : x / K * (1 - x / K) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (x / K - 1 / 2)]
    have hrew : x * (r * (1 - x / K)) = r * K * (x / K * (1 - x / K)) := by
      calc
        x * (r * (1 - x / K)) = x / K * K * (r * (1 - x / K)) := by
          rw [div_mul_cancel₀ x hK.ne']
        _ = r * K * (x / K * (1 - x / K)) := by ring
    rw [hrew, div_eq_mul_inv, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hquad (mul_nonneg hr hK.le)

end FluxBounds

/-! ### Proportional capacity rationing across finite pools -/

section ProportionalRationing

/-- The realized aggregate flow $\min(V, \sum_{j \in s} c_j)$ across a finite index set $s$ of
demands $c_j$ subject to total capacity $V$. -/
def cappedTotal {ι : Type*} (s : Finset ι) (V : ℝ) (c : ι → ℝ) : ℝ :=
  min V (∑ j ∈ s, c j)

/-- Unfolding equation for `cappedTotal`. -/
theorem cappedTotal_def {ι : Type*} (s : Finset ι) (V : ℝ) (c : ι → ℝ) :
    cappedTotal s V c = min V (∑ j ∈ s, c j) := by rfl

/-- When capacity $V \ge 0$ and all demands on $s$ are nonnegative, `cappedTotal s V c` is
nonnegative. -/
theorem cappedTotal_nonneg {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hV : 0 ≤ V) (hc : ∀ j ∈ s, 0 ≤ c j) :
    0 ≤ cappedTotal s V c :=
  le_min hV (Finset.sum_nonneg hc)

/-- When capacity $V > 0$ and aggregate demand on $s$ is strictly positive, `cappedTotal s V c` is
strictly positive. -/
theorem cappedTotal_pos {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hV : 0 < V) (hsum : 0 < ∑ j ∈ s, c j) :
    0 < cappedTotal s V c :=
  lt_min hV hsum

/-- The realized aggregate flow `cappedTotal s V c` never exceeds the capacity bound $V$. -/
theorem cappedTotal_le_cap {ι : Type*} (s : Finset ι) (V : ℝ) (c : ι → ℝ) :
    cappedTotal s V c ≤ V :=
  min_le_left V (∑ j ∈ s, c j)

/-- The realized aggregate flow `cappedTotal s V c` never exceeds the aggregate demand
$\sum_{j \in s} c_j$. -/
theorem cappedTotal_le_sum {ι : Type*} (s : Finset ι) (V : ℝ) (c : ι → ℝ) :
    cappedTotal s V c ≤ ∑ j ∈ s, c j :=
  min_le_right V (∑ j ∈ s, c j)

/-- In the unsaturated regime $\sum_{j \in s} c_j \le V$, `cappedTotal s V c` equals the aggregate
demand $\sum_{j \in s} c_j$. -/
theorem cappedTotal_eq_sum_of_sum_le {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hcap : ∑ j ∈ s, c j ≤ V) :
    cappedTotal s V c = ∑ j ∈ s, c j :=
  min_eq_right hcap

/-- In the saturated regime $V \le \sum_{j \in s} c_j$, `cappedTotal s V c` saturates at $V$. -/
theorem cappedTotal_eq_cap_of_le_sum {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hcap : V ≤ ∑ j ∈ s, c j) :
    cappedTotal s V c = V :=
  min_eq_left hcap

/-- The proportionally rationed flow $\min(V, \sum_{j \in s} c_j) \cdot (c_i / \sum_{j \in s} c_j)$
allocated to pool $i$ under aggregate capacity $V$ and demand profile $c$ on $s$. -/
noncomputable def rationedFlow {ι : Type*} (s : Finset ι) (V : ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  cappedTotal s V c * (c i / ∑ j ∈ s, c j)

/-- Unfolding equation for `rationedFlow`. -/
theorem rationedFlow_def {ι : Type*} (s : Finset ι) (V : ℝ) (c : ι → ℝ) (i : ι) :
    rationedFlow s V c i = cappedTotal s V c * (c i / ∑ j ∈ s, c j) := by rfl

/-- Under identically zero demand, `rationedFlow` vanishes for every pool. -/
@[simp, grind =]
theorem rationedFlow_zero_demand {ι : Type*} (s : Finset ι) (V : ℝ) (i : ι) :
    rationedFlow s V 0 i = 0 := by
  simp [rationedFlow]

/-- Any pool $i$ with zero demand $c_i = 0$ receives zero rationed flow. -/
theorem rationedFlow_eq_zero_of_eq_zero {ι : Type*} (s : Finset ι) (V : ℝ) {c : ι → ℝ} {i : ι}
    (hi : c i = 0) :
    rationedFlow s V c i = 0 := by
  simp [rationedFlow, hi]

/-- For $V \ge 0$, nonnegative demands on $s$, and $i \in s$, `rationedFlow s V c i` is
nonnegative. -/
theorem rationedFlow_nonneg {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hV : 0 ≤ V) (hc : ∀ j ∈ s, 0 ≤ c j) {i : ι} (hi : i ∈ s) :
    0 ≤ rationedFlow s V c i :=
  mul_nonneg (cappedTotal_nonneg hV hc) (div_nonneg (hc i hi) (Finset.sum_nonneg hc))

/-- For $V > 0$, nonnegative demands on $s$, and $i \in s$ with $c_i > 0$, `rationedFlow s V c i`
is strictly positive. -/
theorem rationedFlow_pos {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hV : 0 < V) (hc : ∀ j ∈ s, 0 ≤ c j) {i : ι} (hi : i ∈ s) (hci : 0 < c i) :
    0 < rationedFlow s V c i := by
  have hsum : 0 < ∑ j ∈ s, c j := lt_of_lt_of_le hci (Finset.single_le_sum hc hi)
  exact mul_pos (cappedTotal_pos hV hsum) (div_pos hci hsum)

/-- For any $V \in \mathbb{R}$, nonnegative demands on $s$, and $i \in s$, the rationed flow to
pool $i$ never exceeds its demand $c_i$. -/
theorem rationedFlow_le_demand {ι : Type*} {s : Finset ι} (V : ℝ) {c : ι → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) {i : ι} (hi : i ∈ s) :
    rationedFlow s V c i ≤ c i := by
  have hci : 0 ≤ c i := hc i hi
  have hsum : 0 ≤ ∑ j ∈ s, c j := Finset.sum_nonneg hc
  have hstep : rationedFlow s V c i ≤ (∑ j ∈ s, c j) * (c i / ∑ j ∈ s, c j) :=
    mul_le_mul_of_nonneg_right (cappedTotal_le_sum s V c) (div_nonneg hci hsum)
  refine hstep.trans ?_
  by_cases hS : ∑ j ∈ s, c j = 0
  · simp [hS, hci]
  · exact le_of_eq (mul_div_cancel₀ (c i) hS)

/-- Conservation of realized flow: for $V \ge 0$, summing `rationedFlow s V c i` over $i \in s$
recovers `cappedTotal s V c`. -/
theorem sum_rationedFlow_eq_cappedTotal {ι : Type*} (s : Finset ι) {V : ℝ} (hV : 0 ≤ V)
    (c : ι → ℝ) :
    ∑ i ∈ s, rationedFlow s V c i = cappedTotal s V c := by
  simp only [rationedFlow_def, ← Finset.mul_sum, ← Finset.sum_div]
  by_cases hS : ∑ j ∈ s, c j = 0
  · rw [hS, div_zero, mul_zero, cappedTotal_def, hS, min_eq_right hV]
  · rw [div_self hS, mul_one]

/-- Capacity saturation of realized flow: for $0 \le V \le \sum_{j \in s} c_j$, summing
`rationedFlow s V c i` over $i \in s$ equals the capacity ceiling $V$. -/
theorem sum_rationedFlow_eq_cap_of_le_sum {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hV : 0 ≤ V) (hcap : V ≤ ∑ j ∈ s, c j) :
    ∑ i ∈ s, rationedFlow s V c i = V := by
  rw [sum_rationedFlow_eq_cappedTotal s hV c, cappedTotal_eq_cap_of_le_sum hcap]

/-- In the unsaturated regime $\sum_{j \in s} c_j \le V$ with nonnegative demands on $s$, every
pool $i \in s$ receives its full demand $c_i$. -/
theorem rationedFlow_eq_demand_of_sum_le {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) {i : ι} (hi : i ∈ s) (hcap : ∑ j ∈ s, c j ≤ V) :
    rationedFlow s V c i = c i := by
  rw [rationedFlow_def, cappedTotal_eq_sum_of_sum_le hcap]
  by_cases hS : ∑ j ∈ s, c j = 0
  · have hci : c i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hc).mp hS i hi
    simp [hci]
  · exact mul_div_cancel₀ (c i) hS

/-- In the oversubscribed regime $V < \sum_{j \in s} c_j$ with nonnegative demands on $s$, any pool
$i \in s$ with strictly positive demand $c_i > 0$ receives strictly less than $c_i$. -/
theorem rationedFlow_lt_demand_of_lt_sum {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) {i : ι} (hi : i ∈ s) (hci : 0 < c i) (hcap : V < ∑ j ∈ s, c j) :
    rationedFlow s V c i < c i := by
  have hsum : 0 < ∑ j ∈ s, c j := lt_of_lt_of_le hci (Finset.single_le_sum hc hi)
  calc
    rationedFlow s V c i = V * (c i / ∑ j ∈ s, c j) := by
      rw [rationedFlow_def, cappedTotal_eq_cap_of_le_sum hcap.le]
    _ < (∑ j ∈ s, c j) * (c i / ∑ j ∈ s, c j) :=
      mul_lt_mul_of_pos_right hcap (div_pos hci hsum)
    _ = c i := mul_div_cancel₀ (c i) hsum.ne'

/-- Whenever the realized aggregate flow `cappedTotal s V c` is nonzero, the realized share
`rationedFlow s V c i / cappedTotal s V c` equals the demand share $c_i / \sum_{j \in s} c_j$. -/
theorem rationedFlow_div_cappedTotal_of_ne_zero {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hH : cappedTotal s V c ≠ 0) (i : ι) :
    rationedFlow s V c i / cappedTotal s V c = c i / ∑ j ∈ s, c j :=
  mul_div_cancel_left₀ (c i / ∑ j ∈ s, c j) hH

/-- When capacity $V > 0$ and aggregate demand $\sum_{j \in s} c_j > 0$ are positive, the realized
share `rationedFlow s V c i / cappedTotal s V c` equals the demand share
$c_i / \sum_{j \in s} c_j$. -/
theorem rationedFlow_div_cappedTotal {ι : Type*} {s : Finset ι} {V : ℝ} {c : ι → ℝ}
    (hV : 0 < V) (hsum : 0 < ∑ j ∈ s, c j) (i : ι) :
    rationedFlow s V c i / cappedTotal s V c = c i / ∑ j ∈ s, c j :=
  rationedFlow_div_cappedTotal_of_ne_zero (cappedTotal_pos hV hsum).ne' i

/-! ### Binary two-pool specialization -/

/-- The realized aggregate flow $\min(V, c_1 + c_2)$ for a binary two-pool system with demands
$c_1, c_2$ and capacity $V$. -/
def cappedTotal₂ (V c₁ c₂ : ℝ) : ℝ :=
  min V (c₁ + c₂)

/-- Unfolding equation for `cappedTotal₂`. -/
theorem cappedTotal₂_def (V c₁ c₂ : ℝ) :
    cappedTotal₂ V c₁ c₂ = min V (c₁ + c₂) := by rfl

/-- Symmetry of `cappedTotal₂` in the two pool demands $c_1$ and $c_2$. -/
theorem cappedTotal₂_comm (V c₁ c₂ : ℝ) :
    cappedTotal₂ V c₁ c₂ = cappedTotal₂ V c₂ c₁ := by
  rw [cappedTotal₂_def, cappedTotal₂_def, add_comm]

/-- For $V \ge 0$, $c_1 \ge 0$, and $c_2 \ge 0$, `cappedTotal₂ V c₁ c₂` is nonnegative. -/
theorem cappedTotal₂_nonneg {V c₁ c₂ : ℝ} (hV : 0 ≤ V) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    0 ≤ cappedTotal₂ V c₁ c₂ :=
  le_min hV (add_nonneg hc₁ hc₂)

/-- For $V > 0$ and $c_1 + c_2 > 0$, `cappedTotal₂ V c₁ c₂` is strictly positive. -/
theorem cappedTotal₂_pos {V c₁ c₂ : ℝ} (hV : 0 < V) (hsum : 0 < c₁ + c₂) :
    0 < cappedTotal₂ V c₁ c₂ :=
  lt_min hV hsum

/-- `cappedTotal₂ V c₁ c₂` never exceeds the capacity bound $V$. -/
theorem cappedTotal₂_le_cap (V c₁ c₂ : ℝ) :
    cappedTotal₂ V c₁ c₂ ≤ V :=
  min_le_left V (c₁ + c₂)

/-- `cappedTotal₂ V c₁ c₂` never exceeds the combined demand $c_1 + c_2$. -/
theorem cappedTotal₂_le_add (V c₁ c₂ : ℝ) :
    cappedTotal₂ V c₁ c₂ ≤ c₁ + c₂ :=
  min_le_right V (c₁ + c₂)

/-- In the unsaturated regime $c_1 + c_2 \le V$, `cappedTotal₂ V c₁ c₂` equals $c_1 + c_2$. -/
theorem cappedTotal₂_eq_add_of_add_le {V c₁ c₂ : ℝ} (hcap : c₁ + c₂ ≤ V) :
    cappedTotal₂ V c₁ c₂ = c₁ + c₂ :=
  min_eq_right hcap

/-- In the saturated regime $V \le c_1 + c_2$, `cappedTotal₂ V c₁ c₂` saturates at $V$. -/
theorem cappedTotal₂_eq_cap_of_le_add {V c₁ c₂ : ℝ} (hcap : V ≤ c₁ + c₂) :
    cappedTotal₂ V c₁ c₂ = V :=
  min_eq_left hcap

/-- The proportionally rationed flow $\min(V, c_1 + c_2) \cdot (c_2 / (c_1 + c_2))$ allocated to
the second pool in a binary two-pool system with demands $c_1, c_2$ and capacity $V$. -/
noncomputable def rationedShare₂ (V c₁ c₂ : ℝ) : ℝ :=
  cappedTotal₂ V c₁ c₂ * (c₂ / (c₁ + c₂))

/-- Unfolding equation for `rationedShare₂`. -/
theorem rationedShare₂_def (V c₁ c₂ : ℝ) :
    rationedShare₂ V c₁ c₂ = cappedTotal₂ V c₁ c₂ * (c₂ / (c₁ + c₂)) := by rfl

/-- When the second pool has zero demand $c_2 = 0$, its rationed flow vanishes. -/
@[simp, grind =]
theorem rationedShare₂_zero_right (V c₁ : ℝ) :
    rationedShare₂ V c₁ 0 = 0 := by
  simp [rationedShare₂]

/-- Equivalence between `cappedTotal` over `Fin 2` and `cappedTotal₂`. -/
theorem cappedTotal_univ_fin_two (V : ℝ) (c : Fin 2 → ℝ) :
    cappedTotal Finset.univ V c = cappedTotal₂ V (c 0) (c 1) := by
  rw [cappedTotal_def, Fin.sum_univ_two, cappedTotal₂_def]

/-- Equivalence between `rationedFlow` at index `1 : Fin 2` and `rationedShare₂`. -/
theorem rationedFlow_univ_fin_two_one (V : ℝ) (c : Fin 2 → ℝ) :
    rationedFlow Finset.univ V c 1 = rationedShare₂ V (c 0) (c 1) := by
  rw [rationedFlow_def, cappedTotal_univ_fin_two, Fin.sum_univ_two, rationedShare₂_def]

/-- Equivalence between `rationedFlow` at index `0 : Fin 2` and `rationedShare₂` with swapped
demands. -/
theorem rationedFlow_univ_fin_two_zero (V : ℝ) (c : Fin 2 → ℝ) :
    rationedFlow Finset.univ V c 0 = rationedShare₂ V (c 1) (c 0) := by
  rw [rationedFlow_def, cappedTotal_univ_fin_two, cappedTotal₂_comm, Fin.sum_univ_two,
    add_comm (c 0) (c 1), rationedShare₂_def]

/-- For $V \ge 0$, $c_1 \ge 0$, and $c_2 \ge 0$, `rationedShare₂ V c₁ c₂` is nonnegative. -/
theorem rationedShare₂_nonneg {V c₁ c₂ : ℝ} (hV : 0 ≤ V) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    0 ≤ rationedShare₂ V c₁ c₂ :=
  mul_nonneg (cappedTotal₂_nonneg hV hc₁ hc₂) (div_nonneg hc₂ (add_nonneg hc₁ hc₂))

/-- For $V > 0$, $c_1 \ge 0$, and $c_2 > 0$, `rationedShare₂ V c₁ c₂` is strictly positive. -/
theorem rationedShare₂_pos {V c₁ c₂ : ℝ} (hV : 0 < V) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) :
    0 < rationedShare₂ V c₁ c₂ := by
  have hsum : 0 < c₁ + c₂ := add_pos_of_nonneg_of_pos hc₁ hc₂
  exact mul_pos (cappedTotal₂_pos hV hsum) (div_pos hc₂ hsum)

/-- For any $V \in \mathbb{R}$, $c_1 \ge 0$, and $c_2 \ge 0$, `rationedShare₂ V c₁ c₂` never
exceeds the second pool's demand $c_2$. -/
theorem rationedShare₂_le_right (V : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    rationedShare₂ V c₁ c₂ ≤ c₂ := by
  have hsum : 0 ≤ c₁ + c₂ := add_nonneg hc₁ hc₂
  have hstep : rationedShare₂ V c₁ c₂ ≤ (c₁ + c₂) * (c₂ / (c₁ + c₂)) :=
    mul_le_mul_of_nonneg_right (cappedTotal₂_le_add V c₁ c₂) (div_nonneg hc₂ hsum)
  refine hstep.trans ?_
  by_cases hS : c₁ + c₂ = 0
  · simp [hS, hc₂]
  · exact le_of_eq (mul_div_cancel₀ c₂ hS)

/-- Conservation of realized flow across two pools: for $V \ge 0$, the sum of the two pools'
rationed allocations equals `cappedTotal₂ V c₁ c₂`. -/
theorem rationedShare₂_add_swap_eq_cappedTotal₂ {V : ℝ} (hV : 0 ≤ V) (c₁ c₂ : ℝ) :
    rationedShare₂ V c₁ c₂ + rationedShare₂ V c₂ c₁ = cappedTotal₂ V c₁ c₂ := by
  rw [rationedShare₂_def, rationedShare₂_def, cappedTotal₂_comm V c₂ c₁,
    add_comm c₂ c₁, ← mul_add, ← add_div, add_comm c₂ c₁]
  by_cases hS : c₁ + c₂ = 0
  · rw [hS, div_zero, mul_zero, cappedTotal₂_def, hS, min_eq_right hV]
  · rw [div_self hS, mul_one]

/-- Capacity saturation across two pools: for $0 \le V \le c_1 + c_2$, the sum of the two pools'
rationed allocations equals the capacity ceiling $V$. -/
theorem rationedShare₂_add_swap_eq_cap_of_le_add {V c₁ c₂ : ℝ}
    (hV : 0 ≤ V) (hcap : V ≤ c₁ + c₂) :
    rationedShare₂ V c₁ c₂ + rationedShare₂ V c₂ c₁ = V := by
  rw [rationedShare₂_add_swap_eq_cappedTotal₂ hV c₁ c₂, cappedTotal₂_eq_cap_of_le_add hcap]

/-- In the unsaturated regime $c_1 + c_2 \le V$ with $c_1 \ge 0$ and $c_2 \ge 0$, the second pool
receives its full demand $c_2$. -/
theorem rationedShare₂_eq_right_of_add_le {V c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hcap : c₁ + c₂ ≤ V) :
    rationedShare₂ V c₁ c₂ = c₂ := by
  rw [rationedShare₂_def, cappedTotal₂_eq_add_of_add_le hcap]
  by_cases hS : c₁ + c₂ = 0
  · have hc₂_zero : c₂ = 0 := le_antisymm (by linarith) hc₂
    simp [hc₂_zero]
  · exact mul_div_cancel₀ c₂ hS

/-- In the oversubscribed regime $V < c_1 + c_2$ with $c_1 \ge 0$ and $c_2 > 0$, the second pool
receives strictly less than its demand $c_2$. -/
theorem rationedShare₂_lt_right_of_lt_add {V c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hcap : V < c₁ + c₂) :
    rationedShare₂ V c₁ c₂ < c₂ := by
  have hsum : 0 < c₁ + c₂ := add_pos_of_nonneg_of_pos hc₁ hc₂
  calc
    rationedShare₂ V c₁ c₂ = V * (c₂ / (c₁ + c₂)) := by
      rw [rationedShare₂_def, cappedTotal₂_eq_cap_of_le_add hcap.le]
    _ < (c₁ + c₂) * (c₂ / (c₁ + c₂)) :=
      mul_lt_mul_of_pos_right hcap (div_pos hc₂ hsum)
    _ = c₂ := mul_div_cancel₀ c₂ hsum.ne'

/-- Whenever the realized aggregate flow `cappedTotal₂ V c₁ c₂` is nonzero, the realized share
`rationedShare₂ V c₁ c₂ / cappedTotal₂ V c₁ c₂` equals the demand share $c_2 / (c_1 + c_2)$. -/
theorem rationedShare₂_div_cappedTotal₂_of_ne_zero {V c₁ c₂ : ℝ}
    (hH : cappedTotal₂ V c₁ c₂ ≠ 0) :
    rationedShare₂ V c₁ c₂ / cappedTotal₂ V c₁ c₂ = c₂ / (c₁ + c₂) :=
  mul_div_cancel_left₀ (c₂ / (c₁ + c₂)) hH

/-- When capacity $V > 0$ and combined demand $c_1 + c_2 > 0$ are positive, the realized share
`rationedShare₂ V c₁ c₂ / cappedTotal₂ V c₁ c₂` equals the demand share $c_2 / (c_1 + c_2)$. -/
theorem rationedShare₂_div_cappedTotal₂ {V c₁ c₂ : ℝ}
    (hV : 0 < V) (hsum : 0 < c₁ + c₂) :
    rationedShare₂ V c₁ c₂ / cappedTotal₂ V c₁ c₂ = c₂ / (c₁ + c₂) :=
  rationedShare₂_div_cappedTotal₂_of_ne_zero (cappedTotal₂_pos hV hsum).ne'

end ProportionalRationing

end PaperLib.Dynamics.Compartmental
