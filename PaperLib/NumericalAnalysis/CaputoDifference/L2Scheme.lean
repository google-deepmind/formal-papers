module

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme

/-!
# Modified L2 Finite-Difference Discretization for Caputo Diffusion-Wave Derivatives

Develops the modified $L_2$ finite-difference scheme for left-sided Caputo fractional derivatives
${}^C D_{0^+}^{2, \beta} v$ in the diffusion-wave regime $\beta \in (1, 2)$ on a uniform grid
$t_k = k \tau$: guarded weights $b_k^{(\beta)}$, the modified $L_2$ operator $\Delta_t^\beta v^n$
and initial-velocity approximation, and the sharp $O(\tau)$ truncation error bound under
$C^2[0, t_n] \cap C^3(0, t_n]$ with $|v'''| \in L^1(0, t_n)$, quadratic exactness, and cubic
non-vanishing witness.

## Main declarations

- `NumericalAnalysis.caputoL2Weight`, `caputoL2Weight_pos`, `caputoL2Weight_strictAnti`,
  `sum_caputoL2Weight`, `integral_sub_rpow_eq_caputoL2Weight`,
  `caputoL2Weight_eq_caputoL1Weight`: modified $L_2$ weights and $L_1$ order-shift duality.
- `NumericalAnalysis.secondCentralDiff`, `initialSecondDiff`, `caputoL2Diff`, `caputoL2Approx`,
  `caputoL2Approx_eq_sum_secondCentralDiff`, `caputoL2Diff_two_of_two_le`, `caputoL2Diff_two_one`:
  modified $L_2$ operator, second-difference decomposition, and $\beta = 2$ recovery.
- `NumericalAnalysis.caputoL2Residual`, `abs_caputoL2Residual_le`, `abs_caputoL2Residual_le_of_Ioo`,
  `caputoL2Residual_quadratic_eq_zero`, `caputoL2Residual_cube_ne_zero`: truncation error theory.

## References

* Binghang Lu, Zhaopeng Hao, Christian Moya, Guang Lin, *fPINN-DeepONet: A Physics-Informed
  Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations*,
  arXiv:2605.16594 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NumericalAnalysis

/-! ### Modified L2 Convolution Weights and Second-Difference Quotients -/

/-- Modified $L_2$ convolution weights $b_k^{(\beta)}$, guarded at $k = 0$ so $\beta = 2$ avoids
$0^0 = 1$. -/
noncomputable def caputoL2Weight (β : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.Gamma (3 - β)
  | k + 1 => (((k + 2 : ℕ) : ℝ) ^ (2 - β) - ((k + 1 : ℕ) : ℝ) ^ (2 - β)) / Real.Gamma (3 - β)

/-- Definitional unfolding of `NumericalAnalysis.caputoL2Weight`. -/
lemma caputoL2Weight_def (β : ℝ) (k : ℕ) : caputoL2Weight β k = match k with
    | 0 => 1 / Real.Gamma (3 - β)
    | m + 1 =>
      (((m + 2 : ℕ) : ℝ) ^ (2 - β) - ((m + 1 : ℕ) : ℝ) ^ (2 - β)) / Real.Gamma (3 - β) := by
  cases k <;> rw [caputoL2Weight]

/-- Initial modified $L_2$ weight $b_0^{(\beta)} = 1 / \Gamma(3 - \beta)$. -/
@[simp, grind =] theorem caputoL2Weight_zero (β : ℝ) :
    caputoL2Weight β 0 = 1 / Real.Gamma (3 - β) := by rw [caputoL2Weight]

/-- Successor weight $b_{k + 1}^{(\beta)} = ((k + 2)^{2 - \beta} - (k + 1)^{2 - \beta}) /
\Gamma(3 - \beta)$. -/
@[simp, grind =] theorem caputoL2Weight_succ (β : ℝ) (k : ℕ) : caputoL2Weight β (k + 1) =
    (((k + 2 : ℕ) : ℝ) ^ (2 - β) - ((k + 1 : ℕ) : ℝ) ^ (2 - β)) / Real.Gamma (3 - β) := by
  rw [caputoL2Weight]

/-- At the integer boundary $\beta = 2$, the leading weight collapses to $b_0^{(2)} = 1$. -/
theorem caputoL2Weight_two_zero : caputoL2Weight 2 0 = 1 := by
  rw [caputoL2Weight_zero, show (3 : ℝ) - 2 = 1 by ring, Real.Gamma_one, div_one]

/-- At the integer boundary $\beta = 2$, all higher weights vanish: $b_{k + 1}^{(2)} = 0$. -/
theorem caputoL2Weight_two_succ (k : ℕ) : caputoL2Weight 2 (k + 1) = 0 := by
  rw [caputoL2Weight_succ, show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, Real.rpow_zero, sub_self,
    zero_div]

/-- For $\beta < 2$, $b_k^{(\beta)} = ((k + 1)^{2 - \beta} - k^{2 - \beta}) / \Gamma(3 - \beta)$
for all $k \in \mathbb{N}$. -/
theorem caputoL2Weight_eq_sub {β : ℝ} (hβ : β < 2) (k : ℕ) : caputoL2Weight β k =
    (((k + 1 : ℕ) : ℝ) ^ (2 - β) - (k : ℝ) ^ (2 - β)) / Real.Gamma (3 - β) := by
  cases k with
  | zero => simp [Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hβ))]
  | succ m => rw [caputoL2Weight_succ]

/-- For $\beta < 2$ (in particular $1 < \beta < 2$), all modified $L_2$ weights are positive. -/
theorem caputoL2Weight_pos {β : ℝ} (hβ : β < 2) (k : ℕ) : 0 < caputoL2Weight β k := by
  have hG : 0 < Real.Gamma (3 - β) := Real.Gamma_pos_of_pos (by linarith)
  cases k with
  | zero => rw [caputoL2Weight_zero]; positivity
  | succ m =>
    rw [caputoL2Weight_succ]; exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.lt_succ_self (m + 1)) (by linarith))) hG

/-- For $\beta \le 2$, all modified $L_2$ weights $b_k^{(\beta)}$ are nonnegative. -/
theorem caputoL2Weight_nonneg {β : ℝ} (hβ : β ≤ 2) (k : ℕ) : 0 ≤ caputoL2Weight β k := by
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · cases k with
    | zero => rw [caputoL2Weight_two_zero]; exact zero_le_one
    | succ m => rw [caputoL2Weight_two_succ]
  · exact (caputoL2Weight_pos hlt k).le

/-- For $1 < \beta < 2$, the modified $L_2$ weight sequence $k \mapsto b_k^{(\beta)}$ is strictly
decreasing. -/
theorem caputoL2Weight_strictAnti {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    StrictAnti (caputoL2Weight β) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [caputoL2Weight_eq_sub hβ2 (k + 1), caputoL2Weight_eq_sub hβ2 k]
  have hp0 : 0 < 2 - β := by linarith
  have hcont : Continuous fun x : ℝ ↦ x ^ (2 - β) := Real.continuous_rpow_const hp0.le
  have hmvt : ∀ m : ℕ, ∃ c ∈ Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      (2 - β) * c ^ (2 - β - 1) = ((m + 1 : ℕ) : ℝ) ^ (2 - β) - (m : ℝ) ^ (2 - β) := fun m ↦ by
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (2 - β))
      (fun x : ℝ ↦ (2 - β) * x ^ (2 - β - 1)) hlt hcont.continuousOn fun x hx ↦
        Real.hasDerivAt_rpow_const (p := 2 - β)
          (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg m) hx.1).ne')
    rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one] at hslope
    exact ⟨c, hc, hslope⟩
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := hmvt k
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := hmvt (k + 1)
  have hrpow : c₂ ^ (2 - β - 1) < c₁ ^ (2 - β - 1) :=
    Real.rpow_lt_rpow_of_neg (lt_of_le_of_lt (Nat.cast_nonneg k) hc₁.1) (hc₁.2.trans hc₂.1)
      (by linarith)
  exact div_lt_div_of_pos_right
    (hc₂_eq ▸ hc₁_eq ▸ mul_lt_mul_of_pos_left hrpow hp0) (Real.Gamma_pos_of_pos (by linarith))

/-- Telescoping sum $\sum_{k = 0}^{n - 1} b_k^{(\beta)} = n^{2 - \beta} / \Gamma(3 - \beta)$ for
$n \ge 1$. -/
theorem sum_caputoL2Weight (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, caputoL2Weight β k = (n : ℝ) ^ (2 - β) / Real.Gamma (3 - β) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.succ_pos m), caputoL2Weight_succ, ← add_div]; congr 1; ring

/-- Cellwise kernel-integral representation of $b_{n - 1 - j}^{(\beta)}$ for $\beta < 2$,
$\tau > 0$, and $j < n$. -/
theorem integral_sub_rpow_eq_caputoL2Weight {β τ : ℝ} (hβ : β < 2) (hτ : 0 < τ)
    {n j : ℕ} (hj : j < n) :
    (∫ s in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ),
        (((n : ℝ) * τ - s) ^ (1 - β) / Real.Gamma (2 - β))) =
      caputoL2Weight β (n - 1 - j) * τ ^ (2 - β) := by
  have hp : 0 < 2 - β := sub_pos.mpr hβ
  have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos hp
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 - β) / Real.Gamma (2 - β))
    ((n : ℝ) * τ), intervalIntegral.integral_div,
    integral_rpow (Or.inl (by linarith : -1 < 1 - β))]
  have hleft : (n : ℝ) * τ - ((j + 1 : ℕ) : ℝ) * τ = ((n - 1 - j : ℕ) : ℝ) * τ := by
    have hcast : ((n - 1 - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (show n - 1 - j + (j + 1) = n by omega)
    rw [← hcast]; ring
  have hright : (n : ℝ) * τ - (j : ℝ) * τ = ((n - 1 - j + 1 : ℕ) : ℝ) * τ := by
    have hcast : ((n - 1 - j + 1 : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
      exact_mod_cast (show n - 1 - j + 1 + j = n by omega)
    rw [← hcast]; ring
  rw [show 1 - β + 1 = 2 - β by ring, hleft, hright, Real.mul_rpow (Nat.cast_nonneg _) hτ.le,
    Real.mul_rpow (Nat.cast_nonneg _) hτ.le, caputoL2Weight_eq_sub hβ (n - 1 - j),
    show (3 : ℝ) - β = (2 - β) + 1 by ring, Real.Gamma_add_one hp.ne']
  field_simp [hp.ne', hG2.ne']

/-- Second-order central difference quotient $\delta_t^2 v^m = (v_{m + 1} - 2 v_m + v_{m - 1}) /
\tau^2$. -/
noncomputable def secondCentralDiff (τ : ℝ) (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  (v (m + 1) - 2 * v m + v (m - 1)) / τ ^ 2

/-- Definitional unfolding of `NumericalAnalysis.secondCentralDiff`. -/
lemma secondCentralDiff_def (τ : ℝ) (v : ℕ → ℝ) (m : ℕ) :
    secondCentralDiff τ v m = (v (m + 1) - 2 * v m + v (m - 1)) / τ ^ 2 := by rw [secondCentralDiff]

/-- Simp evaluation formula for `NumericalAnalysis.secondCentralDiff`. -/
@[simp, grind =] theorem secondCentralDiff_apply (τ : ℝ) (v : ℕ → ℝ) (m : ℕ) :
    secondCentralDiff τ v m = (v (m + 1) - 2 * v m + v (m - 1)) / τ ^ 2 := by rw [secondCentralDiff]

/-- For $k \ge 2$, `secondCentralDiff τ v (k - 1)` equals
$(v_k - 2 v_{k - 1} + v_{k - 2}) / \tau^2$. -/
theorem secondCentralDiff_sub_one (τ : ℝ) (v : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    secondCentralDiff τ v (k - 1) = (v k - 2 * v (k - 1) + v (k - 2)) / τ ^ 2 := by
  rw [secondCentralDiff_def, Nat.sub_add_cancel (by omega), Nat.sub_sub]

/-- Initial-step second-difference quotient
$\Delta_t^2 v^0 = 2 (v_1 - v_0 - \tau v'_0) / \tau^2$. -/
noncomputable def initialSecondDiff (τ : ℝ) (v : ℕ → ℝ) (vDeriv0 : ℝ) : ℝ :=
  2 * (v 1 - v 0 - τ * vDeriv0) / τ ^ 2

/-- Definitional unfolding of `NumericalAnalysis.initialSecondDiff`. -/
lemma initialSecondDiff_def (τ : ℝ) (v : ℕ → ℝ) (vDeriv0 : ℝ) :
    initialSecondDiff τ v vDeriv0 = 2 * (v 1 - v 0 - τ * vDeriv0) / τ ^ 2 := by
  rw [initialSecondDiff]

/-- Simp evaluation formula for `NumericalAnalysis.initialSecondDiff`. -/
@[simp, grind =] theorem initialSecondDiff_apply (τ : ℝ) (v : ℕ → ℝ) (vDeriv0 : ℝ) :
    initialSecondDiff τ v vDeriv0 = 2 * (v 1 - v 0 - τ * vDeriv0) / τ ^ 2 := by
  rw [initialSecondDiff]

/-! ### Modified L2 Operator and Initial-Velocity Caputo Approximation -/

/-- Modified $L_2$ finite-difference operator
$\Delta_t^\beta v^n = \tau^{-\beta} \bigl(\sum_{k = 2}^n b_{n - k}^{(\beta)}
(v_k - 2 v_{k - 1} + v_{k - 2}) + 2 b_{n - 1}^{(\beta)} (v_1 - v_0)\bigr)$. -/
noncomputable def caputoL2Diff (β τ : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * (v k - 2 * v (k - 1) + v (k - 2))) +
    2 * caputoL2Weight β (n - 1) * (v 1 - v 0)) / τ ^ β

/-- Definitional unfolding of `NumericalAnalysis.caputoL2Diff`. -/
lemma caputoL2Diff_def (β τ : ℝ) (v : ℕ → ℝ) (n : ℕ) : caputoL2Diff β τ v n =
    ((∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * (v k - 2 * v (k - 1) + v (k - 2))) +
      2 * caputoL2Weight β (n - 1) * (v 1 - v 0)) / τ ^ β := by rw [caputoL2Diff]

/-- At the first step $n = 1$, $\Delta_t^\beta v^1 = 2 b_0^{(\beta)} (v_1 - v_0) / \tau^\beta$. -/
@[simp, grind =] theorem caputoL2Diff_one (β τ : ℝ) (v : ℕ → ℝ) :
    caputoL2Diff β τ v 1 = 2 * caputoL2Weight β 0 * (v 1 - v 0) / τ ^ β := by
  simp [caputoL2Diff_def]

/-- Additivity of `caputoL2Diff` in the grid function. -/
theorem caputoL2Diff_add (β τ : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    caputoL2Diff β τ (u + v) n = caputoL2Diff β τ u n + caputoL2Diff β τ v n := by
  simp only [caputoL2Diff_def, Pi.add_apply]
  have hsum : (∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) *
        (u k + v k - 2 * (u (k - 1) + v (k - 1)) + (u (k - 2) + v (k - 2)))) =
      (∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * (u k - 2 * u (k - 1) + u (k - 2))) +
        (∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * (v k - 2 * v (k - 1) + v (k - 2))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← add_div]; congr 1; ring

/-- Homogeneous scaling of `caputoL2Diff` by a real constant. -/
theorem caputoL2Diff_const_mul (β τ c : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    caputoL2Diff β τ (fun k ↦ c * v k) n = c * caputoL2Diff β τ v n := by
  simp only [caputoL2Diff_def]
  have hsum : (∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) *
        (c * v k - 2 * (c * v (k - 1)) + c * v (k - 2))) =
      c * ∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * (v k - 2 * v (k - 1) + v (k - 2)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, mul_div_assoc']; congr 1; ring

/-- Negation equivariance of `caputoL2Diff`. -/
@[simp, grind =] theorem caputoL2Diff_neg (β τ : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    caputoL2Diff β τ (-v) n = -caputoL2Diff β τ v n := by
  change caputoL2Diff β τ (fun k ↦ -v k) n = -caputoL2Diff β τ v n
  simpa [neg_one_mul] using caputoL2Diff_const_mul β τ (-1) v n

/-- Subtractivity of `caputoL2Diff` in the grid function. -/
theorem caputoL2Diff_sub (β τ : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    caputoL2Diff β τ (u - v) n = caputoL2Diff β τ u n - caputoL2Diff β τ v n := by
  rw [sub_eq_add_neg, caputoL2Diff_add, caputoL2Diff_neg, sub_eq_add_neg]

/-- `caputoL2Diff` vanishes on any constant grid function. -/
@[simp] theorem caputoL2Diff_const (β τ c : ℝ) (n : ℕ) : caputoL2Diff β τ (fun _ ↦ c) n = 0 := by
  simp [caputoL2Diff_def, show c - 2 * c + c = 0 by ring]

/-- `caputoL2Diff` maps the zero grid function to `0`. -/
@[simp, grind =] theorem caputoL2Diff_zero (β τ : ℝ) (n : ℕ) : caputoL2Diff β τ 0 n = 0 :=
  caputoL2Diff_const β τ 0 n

/-- Combined modified $L_2$ Caputo-$\beta$ approximation
$\Delta_t^\beta v^n - \frac{2 b_{n - 1}^{(\beta)}}{\tau^{\beta - 1}} v'_0$. -/
noncomputable def caputoL2Approx (β τ : ℝ) (v : ℕ → ℝ) (vDeriv0 : ℝ) (n : ℕ) : ℝ :=
  caputoL2Diff β τ v n - 2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * vDeriv0

/-- Definitional unfolding of `NumericalAnalysis.caputoL2Approx`. -/
lemma caputoL2Approx_def (β τ : ℝ) (v : ℕ → ℝ) (vDeriv0 : ℝ) (n : ℕ) :
    caputoL2Approx β τ v vDeriv0 n =
      caputoL2Diff β τ v n - 2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * vDeriv0 := by
  rw [caputoL2Approx]

/-- Additivity of `caputoL2Approx` jointly in `(v, vDeriv0)`. -/
theorem caputoL2Approx_add (β τ : ℝ) (u v : ℕ → ℝ) (du dv : ℝ) (n : ℕ) :
    caputoL2Approx β τ (u + v) (du + dv) n =
      caputoL2Approx β τ u du n + caputoL2Approx β τ v dv n := by
  rw [caputoL2Approx_def, caputoL2Approx_def, caputoL2Approx_def, caputoL2Diff_add]; ring

/-- Homogeneous scaling of `caputoL2Approx` jointly in `(v, vDeriv0)`. -/
theorem caputoL2Approx_const_mul (β τ c : ℝ) (v : ℕ → ℝ) (vDeriv0 : ℝ) (n : ℕ) :
    caputoL2Approx β τ (fun k ↦ c * v k) (c * vDeriv0) n =
      c * caputoL2Approx β τ v vDeriv0 n := by
  rw [caputoL2Approx_def, caputoL2Approx_def, caputoL2Diff_const_mul]; ring

/-- Subtractivity of `caputoL2Approx` jointly in `(v, vDeriv0)`. -/
theorem caputoL2Approx_sub (β τ : ℝ) (u v : ℕ → ℝ) (du dv : ℝ) (n : ℕ) :
    caputoL2Approx β τ (u - v) (du - dv) n =
      caputoL2Approx β τ u du n - caputoL2Approx β τ v dv n := by
  rw [caputoL2Approx_def, caputoL2Approx_def, caputoL2Approx_def, caputoL2Diff_sub]; ring

/-- `caputoL2Approx` vanishes on any constant grid function with zero initial velocity. -/
@[simp] theorem caputoL2Approx_const (β τ c : ℝ) (n : ℕ) :
    caputoL2Approx β τ (fun _ ↦ c) 0 n = 0 := by simp [caputoL2Approx_def]

/-- Decomposition of `caputoL2Approx` into weighted central and initial second-difference quotients
for $\tau > 0$. -/
theorem caputoL2Approx_eq_sum_secondCentralDiff {β τ : ℝ} (hτ : 0 < τ) (v : ℕ → ℝ)
    (vDeriv0 : ℝ) (n : ℕ) :
    caputoL2Approx β τ v vDeriv0 n =
      (∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * secondCentralDiff τ v (k - 1)) *
        τ ^ (2 - β) +
      caputoL2Weight β (n - 1) * initialSecondDiff τ v vDeriv0 * τ ^ (2 - β) := by
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
  have hτβ : τ ^ β ≠ 0 := (Real.rpow_pos_of_pos hτ β).ne'
  have hrpow1 : τ ^ (2 - β) = τ ^ 2 / τ ^ β := by
    rw [← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ]; push_cast; ring_nf
  have hrpow2 : τ / τ ^ β = 1 / τ ^ (β - 1) := by
    rw [one_div, ← Real.rpow_neg hτ.le, show -(β - 1) = 1 - β by ring, Real.rpow_sub hτ,
      Real.rpow_one]
  have hsum : (∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * secondCentralDiff τ v (k - 1)) *
        τ ^ (2 - β) =
      (∑ k ∈ Finset.Icc 2 n, caputoL2Weight β (n - k) * (v k - 2 * v (k - 1) + v (k - 2))) /
        τ ^ β := by
    rw [hrpow1, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [secondCentralDiff_sub_one τ v (Finset.mem_Icc.mp hk).1]; field_simp [hτ2, hτβ]
  have hinit : caputoL2Weight β (n - 1) * initialSecondDiff τ v vDeriv0 * τ ^ (2 - β) =
      2 * caputoL2Weight β (n - 1) * (v 1 - v 0) / τ ^ β -
        2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * vDeriv0 := by
    rw [initialSecondDiff_def, hrpow1]
    have hmul : caputoL2Weight β (n - 1) * (2 * (v 1 - v 0 - τ * vDeriv0) / τ ^ 2) *
          (τ ^ 2 / τ ^ β) =
        2 * caputoL2Weight β (n - 1) * (v 1 - v 0) / τ ^ β -
          2 * caputoL2Weight β (n - 1) * (τ / τ ^ β) * vDeriv0 := by field_simp [hτ2, hτβ]
    rw [hmul, hrpow2]; ring
  rw [caputoL2Approx_def, caputoL2Diff_def, hsum, hinit]; ring

/-- At $\beta = 2$ and for $n \ge 2$, `caputoL2Diff 2 τ v n` collapses to
$(v_n - 2 v_{n - 1} + v_{n - 2}) / \tau^2$. -/
theorem caputoL2Diff_two_of_two_le {τ : ℝ} {n : ℕ} (hn : 2 ≤ n) (v : ℕ → ℝ) :
    caputoL2Diff 2 τ v n = (v n - 2 * v (n - 1) + v (n - 2)) / τ ^ 2 := by
  rw [caputoL2Diff_def, Real.rpow_two]
  have hn1 : caputoL2Weight 2 (n - 1) = 0 := by
    rw [show n - 1 = (n - 2) + 1 by omega, caputoL2Weight_two_succ]
  have hsum : ∑ k ∈ Finset.Icc 2 n, caputoL2Weight 2 (n - k) * (v k - 2 * v (k - 1) + v (k - 2)) =
      v n - 2 * v (n - 1) + v (n - 2) := by
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, caputoL2Weight_two_zero, one_mul]
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn
      rw [show n - k = (n - k - 1) + 1 by omega, caputoL2Weight_two_succ, zero_mul]
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot
  rw [hsum, hn1]; ring

/-- At $\beta = 2$ and for $n \ge 2$, `caputoL2Approx 2 τ v vDeriv0 n` collapses to
$(v_n - 2 v_{n - 1} + v_{n - 2}) / \tau^2$. -/
theorem caputoL2Approx_two_of_two_le {τ : ℝ} {n : ℕ} (hn : 2 ≤ n) (v : ℕ → ℝ) (vDeriv0 : ℝ) :
    caputoL2Approx 2 τ v vDeriv0 n = (v n - 2 * v (n - 1) + v (n - 2)) / τ ^ 2 := by
  rw [caputoL2Approx_def, caputoL2Diff_two_of_two_le hn,
    show n - 1 = (n - 2) + 1 by omega, caputoL2Weight_two_succ]; ring

/-- At $\beta = 2$ and $n = 1$ with $\tau > 0$, subtracting the initial-velocity correction from
`caputoL2Diff 2 τ v 1` recovers $2 (v_1 - v_0 - \tau v'_0) / \tau^2$. -/
theorem caputoL2Diff_two_one {τ : ℝ} (hτ : 0 < τ) (v : ℕ → ℝ) (vDeriv0 : ℝ) :
    caputoL2Diff 2 τ v 1 - 2 * caputoL2Weight 2 0 / τ ^ ((2 : ℝ) - 1) * vDeriv0 =
      2 * (v 1 - v 0 - τ * vDeriv0) / τ ^ 2 := by
  rw [caputoL2Diff_one, caputoL2Weight_two_zero, Real.rpow_two, show (2 : ℝ) - 1 = 1 by ring,
    Real.rpow_one]; field_simp [hτ.ne']

/-- At $\beta = 2$ and $n = 1$ with $\tau > 0$, `caputoL2Approx 2 τ v vDeriv0 1` recovers
`initialSecondDiff τ v vDeriv0`. -/
theorem caputoL2Approx_two_one {τ : ℝ} (hτ : 0 < τ) (v : ℕ → ℝ) (vDeriv0 : ℝ) :
    caputoL2Approx 2 τ v vDeriv0 1 = 2 * (v 1 - v 0 - τ * vDeriv0) / τ ^ 2 := by
  rw [caputoL2Approx_def]; exact caputoL2Diff_two_one hτ v vDeriv0

/-! ### Truncation Residual, Sharp $O(\tau)$ Error Bound, and Quadratic Exactness -/

/-- Truncation residual
$R_2[v(t_n)] = ({}^C D_{0^+}^{2, \beta} v)(n \tau) -
\bigl(\Delta_t^\beta v^n - \frac{2 b_{n - 1}^{(\beta)}}{\tau^{\beta - 1}} v'(0^+)\bigr)$ using
`derivWithin v (Set.Ici 0) 0`. -/
noncomputable def caputoL2Residual (β τ : ℝ) (v : ℝ → ℝ) (n : ℕ) : ℝ :=
  caputoDerivOrder 2 β 0 v ((n : ℝ) * τ) -
    (caputoL2Diff β τ (fun k ↦ v ((k : ℝ) * τ)) n -
      2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * derivWithin v (Ici 0) 0)

/-- Definitional unfolding of `NumericalAnalysis.caputoL2Residual`. -/
lemma caputoL2Residual_def (β τ : ℝ) (v : ℝ → ℝ) (n : ℕ) : caputoL2Residual β τ v n =
    caputoDerivOrder 2 β 0 v ((n : ℝ) * τ) -
      (caputoL2Diff β τ (fun k ↦ v ((k : ℝ) * τ)) n -
        2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * derivWithin v (Ici 0) 0) := by
  rw [caputoL2Residual]

/-- Whenever `v` is differentiable at `0` in `ℝ`, `derivWithin v (Set.Ici 0) 0 = deriv v 0` in
`caputoL2Residual`. -/
theorem caputoL2Residual_eq_of_differentiableAt (β τ : ℝ) {v : ℝ → ℝ}
    (hv : DifferentiableAt ℝ v 0) (n : ℕ) :
    caputoL2Residual β τ v n = caputoDerivOrder 2 β 0 v ((n : ℝ) * τ) -
      (caputoL2Diff β τ (fun k ↦ v ((k : ℝ) * τ)) n -
        2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * deriv v 0) := by
  rw [caputoL2Residual_def, hv.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]

/-- Additive decomposition of `caputoDerivOrder 2 β 0 v (n * τ)` into the modified $L_2$ scheme
plus `caputoL2Residual`. -/
theorem caputoDerivOrder_eq_caputoL2Diff_add_residual (β τ : ℝ) (v : ℝ → ℝ) (n : ℕ) :
    caputoDerivOrder 2 β 0 v ((n : ℝ) * τ) = caputoL2Diff β τ (fun k ↦ v ((k : ℝ) * τ)) n -
      2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) * derivWithin v (Ici 0) 0 +
      caputoL2Residual β τ v n := by rw [caputoL2Residual_def]; ring

private lemma integral_linear_mul_iteratedDerivWithin_two {v : ℝ → ℝ} {T a b α γ : ℝ}
    (hT : 0 < T) (hv2 : ContDiffOn ℝ 2 v (Icc 0 T)) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ t in a..b, (α * t + γ) * iteratedDerivWithin 2 v (Icc 0 T) t) =
      ((α * b + γ) * derivWithin v (Icc 0 T) b - α * v b) -
        ((α * a + γ) * derivWithin v (Icc 0 T) a - α * v a) := by
  have hS_uniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
  have hg1_cont : ContinuousOn (derivWithin v (Icc 0 T)) (Icc 0 T) := by
    rw [← iteratedDerivWithin_one]; exact hv2.continuousOn_iteratedDerivWithin (by norm_num) hS_uniq
  have hg2_cont : ContinuousOn (iteratedDerivWithin 2 v (Icc 0 T)) (Icc 0 T) :=
    hv2.continuousOn_iteratedDerivWithin (by norm_num) hS_uniq
  let F : ℝ → ℝ := fun t ↦ (α * t + γ) * derivWithin v (Icc 0 T) t - α * v t
  have hF_cont : ContinuousOn F (Icc a b) :=
    (((continuousOn_const.mul continuousOn_id).add continuousOn_const).mul (hg1_cont.mono hsub)).sub
      (continuousOn_const.mul (hv2.continuousOn.mono hsub))
  have hF_deriv :
      ∀ t ∈ Ioo a b, HasDerivAt F ((α * t + γ) * iteratedDerivWithin 2 v (Icc 0 T) t) t := by
    intro t ht
    have ht_oo : t ∈ Ioo 0 T := ⟨lt_of_le_of_lt ha0 ht.1, lt_of_lt_of_le ht.2 hbT⟩
    have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht_oo.1 ht_oo.2
    have hv_d : DifferentiableWithinAt ℝ v (Icc 0 T) t := by
      simpa using hv2.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) hS_uniq t
        (Ioo_subset_Icc_self ht_oo)
    have hg1_d : DifferentiableWithinAt ℝ (derivWithin v (Icc 0 T)) (Icc 0 T) t := by
      simpa using hv2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hS_uniq t
        (Ioo_subset_Icc_self ht_oo)
    have hda2 : HasDerivAt (derivWithin v (Icc 0 T)) (iteratedDerivWithin 2 v (Icc 0 T) t) t := by
      have hsucc : derivWithin (derivWithin v (Icc 0 T)) (Icc 0 T) t =
          iteratedDerivWithin 2 v (Icc 0 T) t := by
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [← hsucc]; exact hg1_d.hasDerivWithinAt.hasDerivAt hnhds
    convert ((((hasDerivAt_id' t).const_mul α).add_const γ).mul hda2).sub
      ((hv_d.hasDerivWithinAt.hasDerivAt hnhds).const_mul α) using 1; ring
  have hint : IntervalIntegrable (fun t ↦ (α * t + γ) * iteratedDerivWithin 2 v (Icc 0 T) t)
      volume a b := (((continuousOn_const.mul continuousOn_id).add continuousOn_const).mul
    (hg2_cont.mono hsub)).intervalIntegrable_of_Icc hab
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv hint

private lemma abs_sub_weighted_integral_le {w g : ℝ → ℝ} {a b W c B : ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t) (hw_int : (∫ t in a..b, w t) = W)
    (hB : ∀ t ∈ Icc a b, |c - g t| ≤ B) : |W * c - ∫ t in a..b, w t * g t| ≤ W * B := by
  have hwc : IntervalIntegrable (fun t ↦ w t * c) volume a b :=
    (hw.mul continuousOn_const).intervalIntegrable_of_Icc hab
  have hwg : IntervalIntegrable (fun t ↦ w t * g t) volume a b :=
    (hw.mul hg).intervalIntegrable_of_Icc hab
  have habs : IntervalIntegrable (fun t ↦ |w t * (c - g t)|) volume a b :=
    (hw.mul (continuousOn_const.sub hg)).abs.intervalIntegrable_of_Icc hab
  have hdom : IntervalIntegrable (fun t ↦ w t * B) volume a b :=
    (hw.mul continuousOn_const).intervalIntegrable_of_Icc hab
  have heq : W * c - (∫ t in a..b, w t * g t) = ∫ t in a..b, w t * (c - g t) := by
    rw [← hw_int, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hwc hwg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [heq]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab habs hdom fun t ht ↦ ?_).trans
      (by rw [intervalIntegral.integral_mul_const, hw_int]))
  rw [abs_mul, abs_of_nonneg (hw_nn t ht)]
  exact mul_le_mul_of_nonneg_left (hB t ht) (hw_nn t ht)

private lemma integral_hat_halves (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in a..(a + τ), (a + τ - t) / τ ^ 2) = 1 / 2 ∧
      (∫ t in a..(a + τ), (t - a) / τ ^ 2) = 1 / 2 := by
  have hl : (∫ t in a..(a + τ), (t - a) / τ ^ 2) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (t - a) ^ 2 / (2 * τ ^ 2)) (f' := fun t : ℝ ↦ (t - a) / τ ^ 2)
      (fun t _ ↦ by
        convert ((((hasDerivAt_id' t).sub_const a).pow 2).div_const (2 * τ ^ 2)) using 1
        field_simp [hτ.ne']; ring)
      (Continuous.intervalIntegrable (by fun_prop) a (a + τ))]
    field_simp [hτ.ne']; ring
  refine ⟨?_, hl⟩
  have hr := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u / τ ^ 2) (a + τ)
    (a := a) (b := a + τ)
  have hl' := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u / τ ^ 2) a
    (a := a) (b := a + τ)
  simp only [sub_self, add_sub_cancel_left] at hr hl'
  rw [hr, ← hl', hl]

private lemma abs_iteratedDerivWithin_two_sub_le_setIntegral {v : ℝ → ℝ} {T a b x y : ℝ}
    (hT : 0 < T) (hv2 : ContDiffOn ℝ 2 v (Icc 0 T)) (hv3 : ContDiffOn ℝ 3 v (Ioo 0 T))
    (hint : IntegrableOn (fun t ↦ |iteratedDeriv 3 v t|) (Ioo 0 T))
    (ha0 : 0 ≤ a) (hbT : b ≤ T) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |iteratedDerivWithin 2 v (Icc 0 T) y - iteratedDerivWithin 2 v (Icc 0 T) x| ≤
      ∫ r in Ioo a b, |iteratedDeriv 3 v r| := by
  have hS_uniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hg2_cont : ContinuousOn (iteratedDerivWithin 2 v (Icc 0 T)) (Icc 0 T) :=
    hv2.continuousOn_iteratedDerivWithin (by norm_num) hS_uniq
  have hv3_cont : ContinuousOn (iteratedDeriv 3 v) (Ioo 0 T) :=
    (hv3.continuousOn_iteratedDerivWithin (m := 3) le_rfl isOpen_Ioo.uniqueDiffOn).congr fun r hr ↦
      (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
        (hv3.contDiffAt (Ioo_mem_nhds hr.1 hr.2)) hr).symm
  have hint3 : IntegrableOn (iteratedDeriv 3 v) (Ioo 0 T) :=
    hint.mono' (hv3_cont.aestronglyMeasurable measurableSet_Ioo)
      (Eventually.of_forall fun _ ↦ le_rfl)
  have hle_case : ∀ u w : ℝ, u ∈ Icc a b → w ∈ Icc a b → u ≤ w →
      |iteratedDerivWithin 2 v (Icc 0 T) w - iteratedDerivWithin 2 v (Icc 0 T) u| ≤
        ∫ r in Ioo a b, |iteratedDeriv 3 v r| := by
    intro u w hu hw huw
    have hu0 : 0 ≤ u := ha0.trans hu.1
    have hwT : w ≤ T := hw.2.trans hbT
    have hderiv : ∀ r ∈ Ioo u w,
        HasDerivAt (iteratedDerivWithin 2 v (Icc 0 T)) (iteratedDeriv 3 v r) r := by
      intro r hr
      have hr_oo : r ∈ Ioo 0 T := ⟨lt_of_le_of_lt hu0 hr.1, lt_of_lt_of_le hr.2 hwT⟩
      have hd1 := (hv3.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
        isOpen_Ioo.uniqueDiffOn r hr_oo).hasDerivWithinAt.hasDerivAt (Ioo_mem_nhds hr_oo.1 hr_oo.2)
      have hval : deriv (iteratedDerivWithin 2 v (Ioo 0 T)) r = iteratedDeriv 3 v r := by
        rw [← derivWithin_of_isOpen isOpen_Ioo hr_oo, ← iteratedDerivWithin_succ]
        exact iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          (hv3.contDiffAt (Ioo_mem_nhds hr_oo.1 hr_oo.2)) hr_oo
      rw [← hd1.deriv, hval] at hd1
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr_oo.1 hr_oo.2] with z hz
      have hcd2 : ContDiffAt ℝ 2 v z := hv2.contDiffAt (Icc_mem_nhds hz.1 hz.2)
      rw [iteratedDerivWithin_eq_iteratedDeriv hS_uniq hcd2 (Ioo_subset_Icc_self hz),
        iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hcd2 hz]
    have hint_uw : IntervalIntegrable (iteratedDeriv 3 v) volume u w :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le huw).mpr
        (hint3.mono_set (Ioo_subset_Ioo hu0 hwT))
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huw
      (hg2_cont.mono (Icc_subset_Icc hu0 hwT)) hderiv hint_uw]
    refine (intervalIntegral.abs_integral_le_integral_abs huw).trans ?_
    rw [intervalIntegral.integral_of_le huw, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set (hint.mono_set (Ioo_subset_Ioo ha0 hbT))
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (Ioo_subset_Ioo hu.1 hw.2))
  rcases le_total x y with hxy | hyx
  · exact hle_case x y hx hy hxy
  · rw [abs_sub_comm]; exact hle_case y x hy hx hyx

private lemma setIntegral_abs_iteratedDeriv_cell_eq {v : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (∫ r in Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ), |iteratedDeriv 3 v r|) =
      (∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)|) * τ := by
  let f : ℝ → ℝ := fun r ↦ |iteratedDeriv 3 v r|
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ.le)]
  have hmul := intervalIntegral.integral_comp_mul_right
    (fun u : ℝ ↦ f ((k : ℝ) * τ + u)) (a := (0 : ℝ)) (b := 1) hτ.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at hmul
  have hadd := intervalIntegral.integral_comp_add_left f ((k : ℝ) * τ) (a := (0 : ℝ)) (b := τ)
  rw [add_zero, show (k : ℝ) * τ + τ = ((k + 1 : ℕ) : ℝ) * τ by push_cast; ring] at hadd
  rw [hmul, hadd]; dsimp only [f]; field_simp [hτ.ne']

private lemma intervalIntegrable_caputoKernel_mul {β τ : ℝ} {g : ℝ → ℝ} {n j : ℕ}
    (hβ : β < 2) (hτ : 0 < τ) (hj : j < n) (hg : ContinuousOn g (Icc 0 ((n : ℝ) * τ))) :
    IntervalIntegrable (fun s ↦ (((n : ℝ) * τ - s) ^ (1 - β) / Real.Gamma (2 - β)) * g s)
      volume ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) := by
  have hrl := (riemannLiouvilleIntegrable_iff).mp
    (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hβ) hg)
  have hint : IntegrableOn (fun s ↦ (((n : ℝ) * τ - s) ^ (1 - β) / Real.Gamma (2 - β)) * g s)
      (Ioo 0 ((n : ℝ) * τ)) := by simpa [smul_eq_mul, show 2 - β - 1 = 1 - β by ring] using hrl
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hτ.le)).mpr
    (hint.mono_set (Ioo_subset_Ioo (mul_nonneg (Nat.cast_nonneg j) hτ.le) ?_))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hτ.le

private lemma abs_secondDeriv_sub_cellApprox_le {τ M : ℝ} {v : ℝ → ℝ} {n j : ℕ}
    (hτ : 0 < τ) (hj : j < n) (hM_nn : 0 ≤ M) (hv2 : ContDiffOn ℝ 2 v (Icc 0 ((n : ℝ) * τ)))
    (hv3 : ContDiffOn ℝ 3 v (Ioo 0 ((n : ℝ) * τ)))
    (hint : IntegrableOn (fun t ↦ |iteratedDeriv 3 v t|) (Ioo 0 ((n : ℝ) * τ)))
    (hcell_le : ∀ k < n,
      (∫ r in Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ), |iteratedDeriv 3 v r|) ≤ M * τ) :
    ∀ s ∈ Icc ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ),
      |iteratedDerivWithin 2 v (Icc 0 ((n : ℝ) * τ)) s -
        (if j = 0 then initialSecondDiff τ (fun i ↦ v ((i : ℝ) * τ)) (derivWithin v (Ici 0) 0)
          else secondCentralDiff τ (fun i ↦ v ((i : ℝ) * τ)) j)| ≤ 9 * M * τ := by
  let T : ℝ := (n : ℝ) * τ
  have hT : 0 < T := mul_pos (by exact_mod_cast (show 0 < n by omega)) hτ
  have hS_uniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  let g2 : ℝ → ℝ := iteratedDerivWithin 2 v (Icc 0 T)
  have hg2_cont : ContinuousOn g2 (Icc 0 T) :=
    hv2.continuousOn_iteratedDerivWithin (by norm_num) hS_uniq
  intro s hs
  cases j with
  | zero =>
    simp only [↓reduceIte]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hs
    have hτ_le_T : τ ≤ T := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      dsimp only [T]; nlinarith
    have hg1_zero : derivWithin v (Ici 0) 0 = derivWithin v (Icc 0 T) 0 := by
      have hd : DifferentiableWithinAt ℝ v (Icc 0 T) 0 := by
        simpa using hv2.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) hS_uniq 0
          ⟨le_rfl, hT.le⟩
      exact (hd.hasDerivWithinAt.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    have hinit_eq : initialSecondDiff τ (fun i ↦ v ((i : ℝ) * τ)) (derivWithin v (Ici 0) 0) =
        ∫ t in (0 : ℝ)..τ, (2 * ((τ - t) / τ ^ 2)) * g2 t := by
      rw [initialSecondDiff_def, hg1_zero]
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul]
      have hp : (∫ t in (0 : ℝ)..τ, (2 * ((τ - t) / τ ^ 2)) * g2 t) =
          (2 / τ ^ 2) * ∫ t in (0 : ℝ)..τ, (-1 * t + τ) * g2 t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hp, integral_linear_mul_iteratedDerivWithin_two hT hv2 le_rfl hτ.le hτ_le_T]; ring
    have hw_int : (∫ t in (0 : ℝ)..τ, 2 * ((τ - t) / τ ^ 2)) = 1 := by
      have h0 := (integral_hat_halves 0 hτ).1
      rw [zero_add] at h0; rw [intervalIntegral.integral_const_mul, h0]; ring
    rw [hinit_eq]
    change |g2 s - ∫ t in (0 : ℝ)..τ, (2 * ((τ - t) / τ ^ 2)) * g2 t| ≤ 9 * M * τ
    rw [← one_mul (g2 s)]
    simpa only [one_mul] using abs_sub_weighted_integral_le (w := fun t ↦ 2 * ((τ - t) / τ ^ 2))
      hτ.le (by fun_prop) (hg2_cont.mono (Icc_subset_Icc le_rfl hτ_le_T))
      (fun t ht ↦ mul_nonneg zero_le_two (div_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg τ))) hw_int
      fun t ht ↦ by
        have hst := abs_iteratedDerivWithin_two_sub_le_setIntegral hT hv2 hv3 hint le_rfl hτ_le_T
          ht hs
        have hc0 := hcell_le 0 (by omega)
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hc0
        linarith [mul_nonneg hM_nn hτ.le]
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    let t0 : ℝ := (i : ℝ) * τ; let t1 : ℝ := ((i + 1 : ℕ) : ℝ) * τ
    let t2 : ℝ := ((i + 1 + 1 : ℕ) : ℝ) * τ
    have ht0_nn : 0 ≤ t0 := mul_nonneg (Nat.cast_nonneg _) hτ.le
    have ht01 : t0 + τ = t1 := by dsimp only [t0, t1]; push_cast; ring
    have ht12 : t1 + τ = t2 := by dsimp only [t1, t2]; push_cast; ring
    have ht0_le_t1 : t0 ≤ t1 := by linarith
    have ht1_le_t2 : t1 ≤ t2 := by linarith
    have ht2_le_T : t2 ≤ T := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hτ.le
    have hcent_eq : secondCentralDiff τ (fun m ↦ v ((m : ℝ) * τ)) (i + 1) =
        (∫ t in t1..t2, ((t2 - t) / τ ^ 2) * g2 t) +
          (∫ t in t0..t1, ((t - t0) / τ ^ 2) * g2 t) := by
      rw [secondCentralDiff_def, Nat.add_sub_cancel]
      have hp_r : (∫ t in t1..t2, ((t2 - t) / τ ^ 2) * g2 t) =
          (1 / τ ^ 2) * ∫ t in t1..t2, (-1 * t + t2) * g2 t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hp_l : (∫ t in t0..t1, ((t - t0) / τ ^ 2) * g2 t) =
          (1 / τ ^ 2) * ∫ t in t0..t1, (1 * t + -t0) * g2 t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hp_r, hp_l, integral_linear_mul_iteratedDerivWithin_two hT hv2 (ht0_nn.trans ht0_le_t1)
        ht1_le_t2 ht2_le_T, integral_linear_mul_iteratedDerivWithin_two hT hv2 ht0_nn ht0_le_t1
        (ht1_le_t2.trans ht2_le_T), show -1 * t1 + t2 = τ by linarith,
        show 1 * t1 + -t0 = τ by linarith]; dsimp only [t0, t1, t2]; ring
    have hdisj : Disjoint (Ioo t0 t1) (Ico t1 t2) :=
      disjoint_left.mpr fun _ hr1 hr2 ↦ not_lt_of_ge hr2.1 hr1.2
    have htwo_cell : (∫ r in Ioo t0 t2, |iteratedDeriv 3 v r|) ≤ 9 * M * τ := by
      rw [(Ioo_union_Ico_eq_Ioo (by linarith : t0 < t1) ht1_le_t2).symm,
        setIntegral_union hdisj measurableSet_Ico
          (hint.mono_set (Ioo_subset_Ioo ht0_nn (ht1_le_t2.trans ht2_le_T)))
          (hint.mono_set ((Ico_subset_Ioo_left (by linarith : 0 < t1)).trans
            (Ioo_subset_Ioo_right ht2_le_T))), integral_Ico_eq_integral_Ioo]
      linarith [hcell_le i (by omega), hcell_le (i + 1) hj, mul_nonneg hM_nn hτ.le]
    have hs_02 : s ∈ Icc t0 t2 := ⟨ht0_le_t1.trans hs.1, hs.2⟩
    have hb_r : |1 / 2 * g2 s - ∫ t in t1..t2, ((t2 - t) / τ ^ 2) * g2 t| ≤ 1 / 2 * (9 * M * τ) :=
      abs_sub_weighted_integral_le (w := fun t ↦ (t2 - t) / τ ^ 2) ht1_le_t2 (by fun_prop)
        (hg2_cont.mono (Icc_subset_Icc (ht0_nn.trans ht0_le_t1) ht2_le_T))
        (fun t ht ↦ div_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg τ))
        (by simpa only [ht12] using (integral_hat_halves t1 hτ).1)
        fun t ht ↦ (abs_iteratedDerivWithin_two_sub_le_setIntegral hT hv2 hv3 hint ht0_nn ht2_le_T
          ⟨ht0_le_t1.trans ht.1, ht.2⟩ hs_02).trans htwo_cell
    have hb_l : |1 / 2 * g2 s - ∫ t in t0..t1, ((t - t0) / τ ^ 2) * g2 t| ≤ 1 / 2 * (9 * M * τ) :=
      abs_sub_weighted_integral_le (w := fun t ↦ (t - t0) / τ ^ 2) ht0_le_t1 (by fun_prop)
        (hg2_cont.mono (Icc_subset_Icc ht0_nn (ht1_le_t2.trans ht2_le_T)))
        (fun t ht ↦ div_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg τ))
        (by simpa only [ht01] using (integral_hat_halves t0 hτ).2)
        fun t ht ↦ (abs_iteratedDerivWithin_two_sub_le_setIntegral hT hv2 hv3 hint ht0_nn ht2_le_T
          ⟨ht.1, ht.2.trans ht1_le_t2⟩ hs_02).trans htwo_cell
    change |g2 s - _| ≤ _
    rw [hcent_eq, show g2 s - ((∫ t in t1..t2, ((t2 - t) / τ ^ 2) * g2 t) +
        (∫ t in t0..t1, ((t - t0) / τ ^ 2) * g2 t)) =
      (1 / 2 * g2 s - ∫ t in t1..t2, ((t2 - t) / τ ^ 2) * g2 t) +
        (1 / 2 * g2 s - ∫ t in t0..t1, ((t - t0) / τ ^ 2) * g2 t) by ring]
    linarith [abs_add_le (1 / 2 * g2 s - ∫ t in t1..t2, ((t2 - t) / τ ^ 2) * g2 t)
      (1 / 2 * g2 s - ∫ t in t0..t1, ((t - t0) / τ ^ 2) * g2 t)]

/-- **First-order truncation error bound for the modified $L_2$ Caputo scheme (interior $C^3$
regularity)**: for $\beta < 2$ (in particular $1 < \beta < 2$), $\tau > 0$, $n \ge 1$,
$v \in C^2[0, n \tau] \cap C^3(0, n \tau)$, and $|v'''| \in L^1(0, n \tau)$,
$$|R_2[v(n \tau)]| \le \frac{9 (n \tau)^{2 - \beta}}{\Gamma(3 - \beta)}
\max_{0 \le k \le n - 1} \int_0^1 |v'''(k \tau + \theta \tau)|\,\mathrm{d}\theta \cdot \tau.$$ -/
theorem abs_caputoL2Residual_le_of_Ioo {β τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hβ : β < 2) (hτ : 0 < τ) (hn : 1 ≤ n) (hv2 : ContDiffOn ℝ 2 v (Icc 0 ((n : ℝ) * τ)))
    (hv3 : ContDiffOn ℝ 3 v (Ioo 0 ((n : ℝ) * τ)))
    (hint : IntegrableOn (fun t ↦ |iteratedDeriv 3 v t|) (Ioo 0 ((n : ℝ) * τ))) :
    |caputoL2Residual β τ v n| ≤ 9 * ((n : ℝ) * τ) ^ (2 - β) / Real.Gamma (3 - β) *
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)|) * τ := by
  let T : ℝ := (n : ℝ) * τ
  have hT : 0 < T := mul_pos (by exact_mod_cast (show 0 < n by omega)) hτ
  have hS_uniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  let g2 : ℝ → ℝ := iteratedDerivWithin 2 v (Icc 0 T)
  have hg2_cont : ContinuousOn g2 (Icc 0 T) :=
    hv2.continuousOn_iteratedDerivWithin (by norm_num) hS_uniq
  let cellAvg : ℕ → ℝ := fun k ↦ ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)|
  let M : ℝ := (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega)) cellAvg
  have hM_nn : 0 ≤ M := (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' cellAvg (Finset.mem_range.mpr (by omega : 0 < n)))
  have hcell_le : ∀ k < n,
      (∫ r in Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ), |iteratedDeriv 3 v r|) ≤ M * τ := by
    intro k hk; rw [setIntegral_abs_iteratedDeriv_cell_eq hτ k]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' cellAvg (Finset.mem_range.mpr hk)) hτ.le
  let K : ℝ → ℝ := fun s ↦ (T - s) ^ (1 - β) / Real.Gamma (2 - β)
  have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ)
  have hKg2_cell : ∀ j < n,
      IntervalIntegrable (fun s ↦ K s * g2 s) volume ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) :=
    fun j hj ↦ intervalIntegrable_caputoKernel_mul hβ hτ hj hg2_cont
  have hK_cell : ∀ j < n,
      IntervalIntegrable K volume ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) := fun j hj ↦ by
    simpa [K] using intervalIntegrable_caputoKernel_mul hβ hτ hj
      (continuousOn_const (c := (1 : ℝ)) (s := Icc 0 T))
  have hcap_eq : caputoDerivOrder 2 β 0 v T =
      ∑ j ∈ Finset.range n, ∫ s in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), K s * g2 s := by
    rw [caputoDerivOrder_def, Nat.cast_ofNat, riemannLiouvilleIntegral_def]
    have hcongr : (∫ s in Ioo 0 T, ((T - s) ^ ((2 : ℝ) - β - 1) / Real.Gamma (2 - β)) •
          iteratedDeriv 2 v s) = ∫ s in Ioo 0 T, K s * g2 s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [smul_eq_mul, ← iteratedDerivWithin_eq_iteratedDeriv hS_uniq
          (hv2.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Ioo_subset_Icc_self hs),
          show (2 : ℝ) - β - 1 = 1 - β by ring]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    simpa [T] using (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ ↦ (j : ℝ) * τ) (n := n) (f := fun s ↦ K s * g2 s) hKg2_cell).symm
  let cApprox : ℕ → ℝ := fun j ↦
    if j = 0 then initialSecondDiff τ (fun i ↦ v ((i : ℝ) * τ)) (derivWithin v (Ici 0) 0)
    else secondCentralDiff τ (fun i ↦ v ((i : ℝ) * τ)) j
  have happrox_sum : caputoL2Approx β τ (fun i ↦ v ((i : ℝ) * τ)) (derivWithin v (Ici 0) 0) n =
      ∑ j ∈ Finset.range n, ∫ s in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), K s * cApprox j := by
    have hrhs : (∑ j ∈ Finset.range n,
          ∫ s in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), K s * cApprox j) =
        ∑ j ∈ Finset.range n, caputoL2Weight β (n - 1 - j) * cApprox j * τ ^ (2 - β) :=
      Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [K, T]
        rw [intervalIntegral.integral_mul_const,
          integral_sub_rpow_eq_caputoL2Weight hβ hτ (Finset.mem_range.mp hj)]; ring
    rw [hrhs, caputoL2Approx_eq_sum_secondCentralDiff hτ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ', Finset.sum_mul, show caputoL2Weight β (m + 1 - 1 - 0) * cApprox 0 *
      τ ^ (2 - β) = caputoL2Weight β (m + 1 - 1) * initialSecondDiff τ (fun i ↦ v ((i : ℝ) * τ))
      (derivWithin v (Ici 0) 0) * τ ^ (2 - β) by simp [cApprox]]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) ?_ fun k hk ↦ ?_
    · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega
    · intro j hj; have := Finset.mem_range.mp hj
      exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · have := Finset.mem_Icc.mp hk; dsimp only [cApprox]
      rw [ite_eq_right_iff.mpr fun _ ↦ by omega,
        show (m + 1) - 1 - (k - 2 + 1) = m + 1 - k by omega, show k - 2 + 1 = k - 1 by omega]
  have hres_sum : caputoL2Residual β τ v n = ∑ j ∈ Finset.range n,
      ∫ s in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), K s * (g2 s - cApprox j) := by
    rw [caputoL2Residual_def, ← caputoL2Approx_def, hcap_eq, happrox_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj_lt := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub (hKg2_cell j hj_lt)
      ((hK_cell j hj_lt).mul_const (cApprox j))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hcell_bound : ∀ j ∈ Finset.range n,
      |∫ s in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), K s * (g2 s - cApprox j)| ≤
        caputoL2Weight β (n - 1 - j) * τ ^ (2 - β) * (9 * M * τ) := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hle : (j : ℝ) * τ ≤ ((j + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hτ.le
    have hdom : IntegrableOn (fun s ↦ K s * (9 * M * τ))
        (Ioo ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ)) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp (hK_cell j hj_lt)).mul_const _
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_lt_T : s < T :=
        lt_of_lt_of_le hs.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt) hτ.le)
      have hK_pos : 0 < K s := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs_lt_T) _) hG2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hK_pos]
      exact mul_le_mul_of_nonneg_left
        (abs_secondDeriv_sub_cellApprox_le hτ hj_lt hM_nn hv2 hv3 hint hcell_le s
          (Ioo_subset_Icc_self hs)) hK_pos.le
    · dsimp only [K, T]
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
        integral_sub_rpow_eq_caputoL2Weight hβ hτ hj_lt]
  rw [hres_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell_bound).trans ?_)
  have hpull : (∑ j ∈ Finset.range n, caputoL2Weight β (n - 1 - j) * τ ^ (2 - β) * (9 * M * τ)) =
      (∑ j ∈ Finset.range n, caputoL2Weight β (n - 1 - j)) * (τ ^ (2 - β) * (9 * M * τ)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, Finset.sum_range_reflect, sum_caputoL2Weight β hn,
    Real.mul_rpow (Nat.cast_nonneg n) hτ.le]
  exact le_of_eq (by ring)

/-- **First-order truncation error bound for the modified $L_2$ Caputo scheme**: for $\beta < 2$
(in particular $1 < \beta < 2$), $\tau > 0$, $n \ge 1$,
$v \in C^2[0, n \tau] \cap C^3(0, n \tau]$, and $|v'''| \in L^1(0, n \tau)$,
$$|R_2[v(n \tau)]| \le \frac{9 (n \tau)^{2 - \beta}}{\Gamma(3 - \beta)}
\max_{0 \le k \le n - 1} \int_0^1 |v'''(k \tau + \theta \tau)|\,\mathrm{d}\theta \cdot \tau.$$ -/
theorem abs_caputoL2Residual_le {β τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hβ : β < 2) (hτ : 0 < τ) (hn : 1 ≤ n) (hv2 : ContDiffOn ℝ 2 v (Icc 0 ((n : ℝ) * τ)))
    (hv3 : ContDiffOn ℝ 3 v (Ioc 0 ((n : ℝ) * τ)))
    (hint : IntegrableOn (fun t ↦ |iteratedDeriv 3 v t|) (Ioo 0 ((n : ℝ) * τ))) :
    |caputoL2Residual β τ v n| ≤ 9 * ((n : ℝ) * τ) ^ (2 - β) / Real.Gamma (3 - β) *
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)|) * τ :=
  abs_caputoL2Residual_le_of_Ioo hβ hτ hn hv2 (hv3.mono Ioo_subset_Ioc_self) hint

/-- **Quadratic polynomial exactness of the modified $L_2$ Caputo scheme**: for $\beta < 2$,
$\tau > 0$, $n \ge 1$, and $v(t) = c_0 + c_1 t + c_2 t^2$, `caputoL2Residual β τ v n = 0`. -/
theorem caputoL2Residual_quadratic_eq_zero {β τ : ℝ} (hβ : β < 2) (hτ : 0 < τ)
    {n : ℕ} (hn : 1 ≤ n) (c₀ c₁ c₂ : ℝ) :
    caputoL2Residual β τ (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) n = 0 := by
  let v : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2
  have hv_smooth : ContDiff ℝ 3 v := by fun_prop
  have hd1 : deriv v = fun s ↦ c₁ + 2 * c₂ * s := funext fun s ↦ by
    have h := (((hasDerivAt_const s c₀).add ((hasDerivAt_id' s).const_mul c₁)).add
      ((hasDerivAt_pow 2 s).const_mul c₂))
    convert h.deriv using 1; push_cast; ring
  have hd2 : deriv (fun s : ℝ ↦ c₁ + 2 * c₂ * s) = fun _ ↦ 2 * c₂ := funext fun s ↦ by
    convert ((hasDerivAt_const s c₁).add ((hasDerivAt_id' s).const_mul (2 * c₂))).deriv using 1
    ring
  have hiter3 : iteratedDeriv 3 v = fun _ ↦ 0 := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, deriv_const]
  have hle := abs_caputoL2Residual_le_of_Ioo hβ hτ hn
    ((hv_smooth.of_le (by norm_num)).contDiffOn) hv_smooth.contDiffOn (by simp [hiter3])
  simp only [hiter3, abs_zero, intervalIntegral.integral_zero, Finset.sup'_const, mul_zero,
    zero_mul] at hle; exact abs_nonpos_iff.mp hle

/-- Exact evaluation of `caputoDerivOrder 2 β 0` on quadratic polynomials via `caputoL2Diff`. -/
theorem caputoDerivOrder_quadratic_eq_caputoL2Diff {β τ : ℝ} (hβ : β < 2) (hτ : 0 < τ)
    {n : ℕ} (hn : 1 ≤ n) (c₀ c₁ c₂ : ℝ) :
    caputoDerivOrder 2 β 0 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) ((n : ℝ) * τ) =
      caputoL2Diff β τ (fun k ↦ c₀ + c₁ * ((k : ℝ) * τ) + c₂ * ((k : ℝ) * τ) ^ 2) n -
        2 * caputoL2Weight β (n - 1) / τ ^ (β - 1) *
          deriv (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) 0 := by
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) 0 := by fun_prop
  have h0 := caputoL2Residual_quadratic_eq_zero hβ hτ hn c₀ c₁ c₂
  rw [caputoL2Residual_eq_of_differentiableAt β τ hd n] at h0; exact sub_eq_zero.mp h0

/-! ### Explicit Cubic Polynomial Sharpness and Non-Vanishing Witness -/

/-- Exact positive evaluation of `caputoL2Residual` on $v(t) = t^3$ at $\beta = 3 / 2$, $\tau = 1$,
and $n = 1$. -/
theorem caputoL2Residual_cube_eq :
    caputoL2Residual (3 / 2) 1 (fun t ↦ t ^ 3) 1 = 2 / Real.Gamma (3 / 2) := by
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 3) 0 := by fun_prop
  have hd0 : deriv (fun t : ℝ ↦ t ^ 3) 0 = 0 := by simp [(hasDerivAt_pow 3 (0 : ℝ)).deriv]
  have hiter2 : EqOn (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3))
      ((6 : ℝ) • fun t : ℝ ↦ (t - 0) ^ (1 : ℝ)) (Ioo 0 1) := fun t _ ↦ by
    rw [iteratedDeriv_pow, Pi.smul_apply, smul_eq_mul, sub_zero, Real.rpow_one]; norm_num
  have hcap : caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 3) 1 = 4 / Real.Gamma (3 / 2) := by
    rw [caputoDerivOrder_def, Nat.cast_ofNat, show (2 : ℝ) - 3 / 2 = 1 / 2 by ring,
      riemannLiouvilleIntegral_congr hiter2, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) zero_lt_one,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one,
      show (1 : ℝ) / 2 + 1 + 1 = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      sub_zero, Real.one_rpow]
    have hG32 : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG32]; ring
  rw [caputoL2Residual_eq_of_differentiableAt (3 / 2) 1 hdiff 1, Nat.cast_one, one_mul, hcap,
    hd0, mul_zero, sub_zero, caputoL2Diff_one, caputoL2Weight_zero,
    show (3 : ℝ) - 3 / 2 = 3 / 2 by ring]
  simp only [Nat.cast_one, mul_one, one_pow, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, Real.one_rpow, div_one]; ring

/-- Strict positivity of `caputoL2Residual` on $v(t) = t^3$ at $\beta = 3 / 2$, $\tau = 1$, and
$n = 1$. -/
theorem caputoL2Residual_cube_pos : 0 < caputoL2Residual (3 / 2) 1 (fun t ↦ t ^ 3) 1 := by
  rw [caputoL2Residual_cube_eq]; exact div_pos zero_lt_two (Real.Gamma_pos_of_pos (by norm_num))

/-- Strict sharpness witness: the modified $L_2$ Caputo scheme has nonzero truncation residual on
$v(t) = t^3$ at $\beta = 3 / 2$, $\tau = 1$, and $n = 1$. -/
theorem caputoL2Residual_cube_ne_zero : caputoL2Residual (3 / 2) 1 (fun t ↦ t ^ 3) 1 ≠ 0 :=
  caputoL2Residual_cube_pos.ne'

/-- Order-shift duality $b_k^{(\beta)} = a_k^{(\beta - 1)}$ between the modified $L_2$ Caputo
weights of order $\beta$ and the $L_1$ Caputo weights of order $\beta - 1$ for every
$\beta \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem caputoL2Weight_eq_caputoL1Weight (β : ℝ) (k : ℕ) :
    caputoL2Weight β k = caputoL1Weight (β - 1) k := by
  cases k with
  | zero =>
    rw [caputoL2Weight_zero, caputoL1Weight_zero]
    congr 2
    ring
  | succ m =>
    rw [caputoL2Weight_succ, caputoL1Weight_succ]
    have h1 : 2 - β = 1 - (β - 1) := by ring
    have h2 : 3 - β = 2 - (β - 1) := by ring
    rw [h1, h2]

end NumericalAnalysis
