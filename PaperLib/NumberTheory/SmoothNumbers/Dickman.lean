module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Combinatorics.Analytic.SaddlePoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Dickman--de Bruijn Function, Delay Differential Equation, and Super-Exponential Decay

This module formalizes the recursive stage functions $\rho_k : \mathbb{R} \to \mathbb{R}$ and the
Dickman--de Bruijn function $\rho : \mathbb{R} \to \mathbb{R}$, establishing its global continuity,
integral representations, delay differential equation, strict positivity, monotonicity, and
super-exponential factorial and exponential decay bounds, following:
* recursive stage functions $\rho_k : \mathbb{R} \to \mathbb{R}$ (`dickmanStage`) and the
  Dickman--de Bruijn function $\rho : \mathbb{R} \to \mathbb{R}$ (`dickmanRho`), equal to $1$ on
  $(-\infty, 1]$ and agreeing with $\rho_k$ on $(-\infty, k + 1]$;
* global continuity of $\rho_k$ and $\rho$ on $\mathbb{R}$, the integral formula
  $\rho(u) = 1 - \int_1^u \frac{\rho(t - 1)}{t}\,\mathrm{d}t$ for $u \ge 1$, and the closed form
  $\rho(u) = 1 - \log u$ on $[1, 2]$;
* differentiability on $(1, \infty)$ with delay differential equation
  $u \rho'(u) = -\rho(u - 1)$ for $u > 1$, and the integral recurrence
  $u \rho(u) = \int_{u - 1}^u \rho(t)\,\mathrm{d}t$ for $u \ge 1$;
* strict positivity $\rho(u) > 0$ on $\mathbb{R}$, strict antitonicity on $[1, \infty)$, global
  antitonicity on $\mathbb{R}$, and $\rho(u) < 1$ for $u > 1$;
* the factorial upper bound $\rho(u) \le (\lfloor u \rfloor_+ !)^{-1}$, the integer bound
  $\rho(n) \le (e / n)^n$ for $n \ge 1$ (reusing `PowerSeries.div_exp_pow_le_factorial` from
  `PaperLib.Combinatorics.Analytic.SaddlePoint`), and the super-exponential decay estimate
  $\rho(u) \le \exp(-u \log u + 2 u)$ for $u \ge 1$.

## Main declarations

- `dickmanStage`: recursive stage functions $\rho_k : \mathbb{R} \to \mathbb{R}$ constructing the
  Dickman--de Bruijn function on $(-\infty, k + 1]$
- `dickmanRho`: the Dickman--de Bruijn function $\rho : \mathbb{R} \to \mathbb{R}$
- `continuous_dickmanRho`, `dickmanRho_eq_one_sub_integral`, `dickmanRho_eq_one_sub_log`:
  continuity of $\rho$ on $\mathbb{R}$, integral representation on $[1, \infty)$, and closed form
  $1 - \log u$ on $[1, 2]$
- `hasDerivAt_dickmanRho`, `mul_deriv_dickmanRho`, `mul_dickmanRho_eq_integral`: delay differential
  equation $u \rho'(u) = -\rho(u - 1)$ on $(1, \infty)$ and integral recurrence
  $u \rho(u) = \int_{u - 1}^u \rho(t)\,\mathrm{d}t$ on $[1, \infty)$
- `dickmanRho_pos`, `strictAntiOn_dickmanRho`, `antitone_dickmanRho`: strict positivity on
  $\mathbb{R}$, strict antitonicity on $[1, \infty)$, and global antitonicity on $\mathbb{R}$
- `dickmanRho_le_inv_factorial_floor`, `dickmanRho_natCast_le_exp_div_pow`,
  `dickmanRho_le_exp_neg_mul_log_add_two_mul`: factorial and super-exponential decay bounds on
  $\rho$

## References

* Yuchen Ding, *On a conjecture on shifted primes with large prime factors*, arXiv:2208.11316
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Construction, Continuity, and Delay Differential Equation -/

section DickmanFunction

open MeasureTheory Set intervalIntegral
open scoped Topology

/-- Recursive stage functions $\rho_k : \mathbb{R} \to \mathbb{R}$ ($k \in \mathbb{N}$) used to
construct the Dickman--de Bruijn function on $(-\infty, k + 1]$. -/
noncomputable def dickmanStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, u =>
      if u ≤ (k + 1 : ℝ) then dickmanStage k u
      else dickmanStage k (k + 1) - ∫ t in (k + 1 : ℝ)..u, dickmanStage k (t - 1) / t

/-- Unfolding characterization of `dickmanStage` by cases on the stage index $k \in \mathbb{N}$. -/
theorem dickmanStage_def (k : ℕ) (u : ℝ) :
    dickmanStage k u =
      match k with
      | 0 => 1
      | k + 1 =>
          if u ≤ (k + 1 : ℝ) then dickmanStage k u
          else dickmanStage k (k + 1) - ∫ t in (k + 1 : ℝ)..u, dickmanStage k (t - 1) / t := by
  cases k <;> rfl

/-- Zero-stage evaluation $\rho_0(u) = 1$ for every $u \in \mathbb{R}$. -/
@[simp, grind =]
theorem dickmanStage_zero (u : ℝ) : dickmanStage 0 u = 1 :=
  rfl

/-- Successor-stage recurrence of `dickmanStage`. -/
theorem dickmanStage_succ (k : ℕ) (u : ℝ) :
    dickmanStage (k + 1) u =
      if u ≤ (k + 1 : ℝ) then dickmanStage k u
      else dickmanStage k (k + 1) - ∫ t in (k + 1 : ℝ)..u, dickmanStage k (t - 1) / t :=
  rfl

private lemma dickmanStage_succ_of_le (k : ℕ) {u : ℝ} (hu : u ≤ (k + 1 : ℝ)) :
    dickmanStage (k + 1) u = dickmanStage k u := by
  simp [dickmanStage_succ, hu]

/-- Stage stabilization: for $k \le m$ and $u \le k + 1$, $\rho_m(u) = \rho_k(u)$. -/
theorem dickmanStage_of_le {k m : ℕ} (hkm : k ≤ m) {u : ℝ} (hu : u ≤ (k + 1 : ℝ)) :
    dickmanStage m u = dickmanStage k u := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hu' : u ≤ (m + 1 : ℝ) := hu.trans (by exact_mod_cast Nat.add_le_add_right hkm 1)
    rw [dickmanStage_succ_of_le m hu', ih]

/-- The Dickman--de Bruijn function $\rho : \mathbb{R} \to \mathbb{R}$, equal to $1$ on
$(-\infty, 1]$ and satisfying $u \rho'(u) = -\rho(u - 1)$ for $u > 1$. -/
noncomputable def dickmanRho (u : ℝ) : ℝ :=
  if u ≤ 1 then 1 else dickmanStage ⌊u⌋₊ u

/-- Unfolding definition of `dickmanRho`. -/
theorem dickmanRho_def (u : ℝ) :
    dickmanRho u = if u ≤ 1 then 1 else dickmanStage ⌊u⌋₊ u :=
  rfl

/-- Initial condition: for every $u \le 1$, $\rho(u) = 1$. -/
theorem dickmanRho_of_le_one {u : ℝ} (hu : u ≤ 1) : dickmanRho u = 1 := by
  simp [dickmanRho_def, hu]

/-- At $u = 1$, $\rho(1) = 1$. -/
@[simp, grind =]
theorem dickmanRho_one : dickmanRho 1 = 1 :=
  dickmanRho_of_le_one le_rfl

/-- At $u = 0$, $\rho(0) = 1$. -/
@[simp]
theorem dickmanRho_zero : dickmanRho 0 = 1 :=
  dickmanRho_of_le_one zero_le_one

/-- For every $k \in \mathbb{N}$ and $u \le k + 1$, $\rho(u) = \rho_k(u)$. -/
theorem dickmanRho_eq_dickmanStage (k : ℕ) {u : ℝ} (hu : u ≤ (k + 1 : ℝ)) :
    dickmanRho u = dickmanStage k u := by
  by_cases hu1 : u ≤ 1
  · have h0 := dickmanStage_of_le (Nat.zero_le k) (by simpa using hu1)
    rw [dickmanRho_of_le_one hu1, h0, dickmanStage_zero]
  · simp only [dickmanRho_def, hu1, ↓reduceIte]
    have h_lt : u ≤ (⌊u⌋₊ + 1 : ℝ) := (Nat.lt_floor_add_one u).le
    rcases le_total ⌊u⌋₊ k with hle | hge
    · exact (dickmanStage_of_le hle h_lt).symm
    · exact dickmanStage_of_le hge hu

private lemma hasDerivAt_primitive_of_continuousOn_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f u) u := by
  have hsub : uIcc a u ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hu) ht.1
  have hint : IntervalIntegrable f volume a u := (hf.mono hsub).intervalIntegrable
  have hcont : ContinuousAt f u := hf.continuousAt (Ioi_mem_nhds hu)
  exact integral_hasDerivAt_right hint (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu) hcont

/-- Every stage function $\rho_k$ is continuous on $\mathbb{R}$. -/
theorem continuous_dickmanStage (k : ℕ) : Continuous (dickmanStage k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hf_cont : ContinuousOn (fun t : ℝ ↦ dickmanStage k (t - 1) / t) (Ioi 0) :=
      (ih.comp (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
        fun _ ht ↦ ne_of_gt ht
    have hk_pos : 0 < (k + 1 : ℝ) := by positivity
    let g : ℝ → ℝ := fun u ↦
      dickmanStage k (k + 1) -
        ∫ t in (k + 1 : ℝ)..max u (k + 1 : ℝ), dickmanStage k (t - 1) / t
    have h_prim_cont : ContinuousOn
        (fun x : ℝ ↦ ∫ t in (k + 1 : ℝ)..x, dickmanStage k (t - 1) / t) (Ioi 0) :=
      fun _ hx ↦ (hasDerivAt_primitive_of_continuousOn_Ioi hf_cont hk_pos hx).continuousAt
        |>.continuousWithinAt
    have hg_cont : Continuous g := by
      refine continuous_const.sub (h_prim_cont.comp_continuous
        (continuous_id.max continuous_const) fun u ↦ ?_)
      exact lt_of_lt_of_le hk_pos (le_max_right u (k + 1 : ℝ))
    have h_eq : dickmanStage (k + 1) = fun u ↦
        if u ≤ (k + 1 : ℝ) then dickmanStage k u else g u := by
      ext u
      rw [dickmanStage_succ]
      split_ifs with h
      · rfl
      · have hge : (k + 1 : ℝ) ≤ u := le_of_not_ge h
        simp [g, max_eq_left hge]
    rw [h_eq]
    refine Continuous.if_le ih hg_cont continuous_id continuous_const fun u hu ↦ ?_
    simp [g, hu]

/-- The Dickman--de Bruijn function $\rho$ is continuous on $\mathbb{R}$. -/
theorem continuous_dickmanRho : Continuous dickmanRho := by
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℕ := ⌊|x|⌋₊ + 1
  have hx_lt : x < (k + 1 : ℝ) := by
    have h1 : x ≤ |x| := le_abs_self x
    have h2 : |x| < (⌊|x|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |x|
    dsimp [k]
    push_cast
    linarith
  have h_eq : dickmanRho =ᶠ[𝓝 x] dickmanStage k := by
    filter_upwards [Iio_mem_nhds hx_lt] with u hu
    exact dickmanRho_eq_dickmanStage k (le_of_lt hu)
  exact (continuous_dickmanStage k).continuousAt.congr h_eq.symm

/-- The shifted integrand $t \mapsto \rho(t - 1) / t$ is continuous on $(0, \infty)$. -/
theorem continuousOn_dickmanRho_sub_one_div :
    ContinuousOn (fun t : ℝ ↦ dickmanRho (t - 1) / t) (Ioi 0) :=
  (continuous_dickmanRho.comp (continuous_id.sub continuous_const)).continuousOn.div
    continuousOn_id fun _ ht ↦ ne_of_gt ht

/-- For any $a, b > 0$, the shifted integrand $t \mapsto \rho(t - 1) / t$ is interval-integrable
over the unordered interval between $a$ and $b$. -/
theorem intervalIntegrable_dickmanRho_sub_one_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ ↦ dickmanRho (t - 1) / t) volume a b := by
  have hsub : uIcc a b ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hb) ht.1
  exact (continuousOn_dickmanRho_sub_one_div.mono hsub).intervalIntegrable

/-- Stage integral representation: for $1 \le u \le k + 1$,
$\rho_k(u) = 1 - \int_1^u \frac{\rho(t - 1)}{t}\,\mathrm{d}t$. -/
theorem dickmanStage_eq_one_sub_integral (k : ℕ) {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ (k + 1 : ℝ)) :
    dickmanStage k u = 1 - ∫ t in (1 : ℝ)..u, dickmanRho (t - 1) / t := by
  induction k generalizing u with
  | zero =>
    have hu_eq : u = 1 := le_antisymm (by simpa using hu2) hu1
    simp [hu_eq]
  | succ k ih =>
    by_cases hle : u ≤ (k + 1 : ℝ)
    · rw [dickmanStage_succ_of_le k hle, ih hu1 hle]
    · have hge : (k + 1 : ℝ) ≤ u := le_of_not_ge hle
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      simp only [dickmanStage_succ, hle, ↓reduceIte, ih hk1 le_rfl]
      have h_congr : (∫ t in (k + 1 : ℝ)..u, dickmanStage k (t - 1) / t) =
          ∫ t in (k + 1 : ℝ)..u, dickmanRho (t - 1) / t := by
        refine integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hge] at ht
        have ht_le : t - 1 ≤ (k + 1 : ℝ) := by
          push_cast at hu2
          linarith [ht.2]
        rw [dickmanRho_eq_dickmanStage k ht_le]
      rw [h_congr, sub_sub]
      have hint1 := intervalIntegrable_dickmanRho_sub_one_div zero_lt_one
        (zero_lt_one.trans_le hk1)
      have hint2 := intervalIntegrable_dickmanRho_sub_one_div (zero_lt_one.trans_le hk1)
        (zero_lt_one.trans_le hu1)
      rw [integral_add_adjacent_intervals hint1 hint2]

/-- Global integral representation on $[1, \infty)$: for all $u \ge 1$,
$\rho(u) = 1 - \int_1^u \frac{\rho(t - 1)}{t}\,\mathrm{d}t$. -/
theorem dickmanRho_eq_one_sub_integral {u : ℝ} (hu : 1 ≤ u) :
    dickmanRho u = 1 - ∫ t in (1 : ℝ)..u, dickmanRho (t - 1) / t := by
  have hu_le : u ≤ (⌊u⌋₊ + 1 : ℝ) := (Nat.lt_floor_add_one u).le
  rw [dickmanRho_eq_dickmanStage ⌊u⌋₊ hu_le, dickmanStage_eq_one_sub_integral ⌊u⌋₊ hu hu_le]

/-- Closed form of the Dickman--de Bruijn function on $[1, 2]$: for $1 \le u \le 2$,
$\rho(u) = 1 - \log u$. -/
theorem dickmanRho_eq_one_sub_log {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    dickmanRho u = 1 - Real.log u := by
  rw [dickmanRho_eq_one_sub_integral hu1]
  have h_congr : (∫ t in (1 : ℝ)..u, dickmanRho (t - 1) / t) = ∫ t in (1 : ℝ)..u, t⁻¹ := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hu1] at ht
    have ht_le : t - 1 ≤ 1 := by linarith [ht.2]
    rw [dickmanRho_of_le_one ht_le, one_div]
  have h0 : (0 : ℝ) ∉ uIcc 1 u := by
    rw [uIcc_of_le hu1]
    intro hmem
    linarith [hmem.1]
  rw [h_congr, integral_inv h0, div_one]

/-- At $u = 2$, $\rho(2) = 1 - \log 2$. -/
@[simp]
theorem dickmanRho_two : dickmanRho 2 = 1 - Real.log 2 :=
  dickmanRho_eq_one_sub_log (by norm_num) le_rfl

private lemma hasDerivAt_one_sub_integral_dickmanRho {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x ↦ 1 - ∫ t in (1 : ℝ)..x, dickmanRho (t - 1) / t)
      (-dickmanRho (u - 1) / u) u := by
  have h := (hasDerivAt_primitive_of_continuousOn_Ioi continuousOn_dickmanRho_sub_one_div
    zero_lt_one hu).const_sub 1
  simpa [neg_div] using h

/-- Delay differential equation for the Dickman--de Bruijn function: for every $u > 1$, $\rho$ has
derivative $-\rho(u - 1) / u$ at $u$. -/
theorem hasDerivAt_dickmanRho {u : ℝ} (hu : 1 < u) :
    HasDerivAt dickmanRho (-dickmanRho (u - 1) / u) u := by
  have h_eq : dickmanRho =ᶠ[𝓝 u] fun x ↦ 1 - ∫ t in (1 : ℝ)..x, dickmanRho (t - 1) / t := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact dickmanRho_eq_one_sub_integral (le_of_lt hx)
  exact (hasDerivAt_one_sub_integral_dickmanRho (zero_lt_one.trans hu)).congr_of_eventuallyEq h_eq

/-- For every $u > 1$, $\rho'(u) = -\rho(u - 1) / u$. -/
theorem deriv_dickmanRho {u : ℝ} (hu : 1 < u) :
    deriv dickmanRho u = -dickmanRho (u - 1) / u :=
  (hasDerivAt_dickmanRho hu).deriv

/-- For every $u > 1$, the Dickman--de Bruijn function $\rho$ is differentiable at $u$. -/
theorem differentiableAt_dickmanRho {u : ℝ} (hu : 1 < u) :
    DifferentiableAt ℝ dickmanRho u :=
  (hasDerivAt_dickmanRho hu).differentiableAt

/-- Delay differential equation in multiplicative form: for all $u > 1$,
$u \rho'(u) = -\rho(u - 1)$. -/
theorem mul_deriv_dickmanRho {u : ℝ} (hu : 1 < u) :
    u * deriv dickmanRho u = -dickmanRho (u - 1) := by
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu).ne'
  rw [deriv_dickmanRho hu, mul_div_cancel₀ _ hu0]

/-- Integral recurrence for the Dickman--de Bruijn function: for all $u \ge 1$,
$u \rho(u) = \int_{u - 1}^u \rho(t)\,\mathrm{d}t$. -/
theorem mul_dickmanRho_eq_integral {u : ℝ} (hu : 1 ≤ u) :
    u * dickmanRho u = ∫ t in (u - 1)..u, dickmanRho t := by
  have h_ftc : (∫ t in (1 : ℝ)..u, (dickmanRho t - dickmanRho (t - 1))) =
      u * (1 - ∫ t in (1 : ℝ)..u, dickmanRho (t - 1) / t) -
        1 * (1 - ∫ t in (1 : ℝ)..(1 : ℝ), dickmanRho (t - 1) / t) := by
    refine integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ x * (1 - ∫ t in (1 : ℝ)..x, dickmanRho (t - 1) / t))
      (f' := fun t ↦ dickmanRho t - dickmanRho (t - 1)) (fun x hx ↦ ?_) ?_
    · rw [uIcc_of_le hu] at hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      have h1 := (hasDerivAt_id' x).mul (hasDerivAt_one_sub_integral_dickmanRho hx0)
      convert h1 using 1
      have hx_ne : x ≠ 0 := hx0.ne'
      rw [dickmanRho_eq_one_sub_integral hx.1]
      field_simp [hx_ne]
      ring
    · exact (continuous_dickmanRho.sub
        (continuous_dickmanRho.comp (continuous_id.sub continuous_const))).intervalIntegrable 1 u
  rw [← dickmanRho_eq_one_sub_integral hu, integral_same, sub_zero, mul_one] at h_ftc
  have hint_rho : ∀ a b : ℝ, IntervalIntegrable dickmanRho volume a b :=
    fun a b ↦ continuous_dickmanRho.intervalIntegrable a b
  have hint_shift : IntervalIntegrable (fun t ↦ dickmanRho (t - 1)) volume 1 u :=
    (continuous_dickmanRho.comp (continuous_id.sub continuous_const)).intervalIntegrable 1 u
  rw [integral_sub (hint_rho 1 u) hint_shift, integral_comp_sub_right dickmanRho 1,
    sub_self] at h_ftc
  have h_01 : ∫ t in (0 : ℝ)..1, dickmanRho t = 1 := by
    have h_c : (∫ t in (0 : ℝ)..1, dickmanRho t) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact dickmanRho_of_le_one ht.2
    simp [h_c]
  have h_adj1 := integral_add_adjacent_intervals (hint_rho 0 1) (hint_rho 1 u)
  have h_adj2 := integral_add_adjacent_intervals (hint_rho 0 (u - 1)) (hint_rho (u - 1) u)
  linarith

end DickmanFunction

/-! ### Strict Positivity, Monotonicity, and Super-Exponential Decay -/

section DickmanSuperExponentialDecay

open MeasureTheory Set intervalIntegral

/-- The Dickman--de Bruijn function $\rho$ is strictly positive at every real number $u$. -/
theorem dickmanRho_pos (u : ℝ) : 0 < dickmanRho u := by
  by_contra! hle
  have hu1 : 1 < u := by
    by_contra! h1
    linarith [dickmanRho_of_le_one h1]
  let Z : Set ℝ := Icc 1 u ∩ dickmanRho ⁻¹' {0}
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage continuous_dickmanRho)
  have hZ_ne : Z.Nonempty := by
    have hmem : (0 : ℝ) ∈ Icc (dickmanRho u) (dickmanRho 1) := by
      rw [dickmanRho_one]
      exact ⟨hle, zero_le_one⟩
    rcases intermediate_value_Icc' hu1.le continuous_dickmanRho.continuousOn hmem with ⟨z, hz, hz0⟩
    exact ⟨z, hz, hz0⟩
  rcases hZ_comp.exists_isLeast hZ_ne with ⟨u₀, ⟨hu₀_Icc, hu₀_zero⟩, hu₀_min⟩
  have hu₀_eq : dickmanRho u₀ = 0 := mem_singleton_iff.mp hu₀_zero
  have hu₀_gt1 : 1 < u₀ := lt_of_le_of_ne hu₀_Icc.1 fun h ↦ by
    have : dickmanRho u₀ = 1 := h ▸ dickmanRho_one
    linarith [hu₀_eq]
  have h_nonneg : ∀ t ≤ u₀, 0 ≤ dickmanRho t := by
    intro t ht
    by_contra! hneg
    have ht1 : 1 < t := by
      by_contra! ht1
      linarith [dickmanRho_of_le_one ht1]
    have hmem : (0 : ℝ) ∈ Icc (dickmanRho t) (dickmanRho 1) := by
      rw [dickmanRho_one]
      exact ⟨hneg.le, zero_le_one⟩
    rcases intermediate_value_Icc' ht1.le continuous_dickmanRho.continuousOn hmem with ⟨z, hz, hz0⟩
    have hlt : z < u₀ := lt_of_le_of_ne (hz.2.trans ht) fun heq ↦ by
      have : z = t := le_antisymm hz.2 (heq ▸ ht)
      linarith [this ▸ hz0]
    exact hlt.not_ge (hu₀_min ⟨⟨hz.1, hz.2.trans (ht.trans hu₀_Icc.2)⟩, hz0⟩)
  have hc_pos : 0 < dickmanRho (u₀ - 1) := by
    by_cases hc1 : u₀ - 1 ≤ 1
    · rw [dickmanRho_of_le_one hc1]
      exact zero_lt_one
    · push Not at hc1
      have hne : dickmanRho (u₀ - 1) ≠ 0 := fun hz0 ↦
        (by linarith : ¬ u₀ ≤ u₀ - 1)
          (hu₀_min ⟨⟨hc1.le, (by linarith : u₀ - 1 ≤ u₀).trans hu₀_Icc.2⟩, hz0⟩)
      exact lt_of_le_of_ne (h_nonneg (u₀ - 1) (by linarith)) hne.symm
  have hint_pos : 0 < ∫ t in (u₀ - 1)..u₀, dickmanRho t :=
    intervalIntegral.integral_pos (by linarith) continuous_dickmanRho.continuousOn
      (fun t ht ↦ h_nonneg t ht.2) ⟨u₀ - 1, ⟨le_rfl, by linarith⟩, hc_pos⟩
  have hrec := mul_dickmanRho_eq_integral hu₀_Icc.1
  rw [hu₀_eq, mul_zero] at hrec
  linarith

/-- For every $u \in \mathbb{R}$, $\rho(u) \ge 0$. -/
theorem dickmanRho_nonneg (u : ℝ) : 0 ≤ dickmanRho u :=
  (dickmanRho_pos u).le

/-- The Dickman--de Bruijn function $\rho$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_dickmanRho : StrictAntiOn dickmanRho (Ici 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  rw [dickmanRho_eq_one_sub_integral ha, dickmanRho_eq_one_sub_integral hb]
  have hint1 := intervalIntegrable_dickmanRho_sub_one_div zero_lt_one ha0
  have hint2 := intervalIntegrable_dickmanRho_sub_one_div ha0 hb0
  have hadj := integral_add_adjacent_intervals hint1 hint2
  have hcont : ContinuousOn (fun t : ℝ ↦ dickmanRho (t - 1) / t) (Icc a b) :=
    continuousOn_dickmanRho_sub_one_div.mono fun _ ht ↦ lt_of_lt_of_le ha0 ht.1
  have hpos : 0 < ∫ t in a..b, dickmanRho (t - 1) / t :=
    intervalIntegral.integral_pos hab hcont
      (fun _ ht ↦ div_nonneg (dickmanRho_nonneg _) (ha0.trans ht.1).le)
      ⟨a, ⟨le_rfl, hab.le⟩, div_pos (dickmanRho_pos (a - 1)) ha0⟩
  linarith

/-- The Dickman--de Bruijn function $\rho$ is antitone (nonincreasing) on $\mathbb{R}$. -/
theorem antitone_dickmanRho : Antitone dickmanRho := by
  intro a b hab
  by_cases ha1 : a ≤ 1
  · rw [dickmanRho_of_le_one ha1]
    by_cases hb1 : b ≤ 1
    · rw [dickmanRho_of_le_one hb1]
    · push Not at hb1
      rw [← dickmanRho_one]
      exact (strictAntiOn_dickmanRho (le_rfl : (1 : ℝ) ∈ Ici 1) hb1.le hb1).le
  · push Not at ha1
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_dickmanRho ha1.le (ha1.trans hlt).le hlt).le

/-- For every $u \in \mathbb{R}$, $\rho(u) \le 1$. -/
theorem dickmanRho_le_one (u : ℝ) : dickmanRho u ≤ 1 := by
  by_cases hu : u ≤ 1
  · rw [dickmanRho_of_le_one hu]
  · rw [← dickmanRho_one]
    exact antitone_dickmanRho (le_of_not_ge hu)

/-- For every $u > 1$, $\rho(u) < 1$. -/
theorem dickmanRho_lt_one_of_one_lt {u : ℝ} (hu : 1 < u) : dickmanRho u < 1 := by
  rw [← dickmanRho_one]
  exact strictAntiOn_dickmanRho (le_rfl : (1 : ℝ) ∈ Ici 1) hu.le hu

/-- For every natural number $k \in \mathbb{N}$ and real $u \ge k$, $\rho(u) \le (k!)^{-1}$. -/
theorem dickmanRho_le_inv_factorial_of_natCast_le (k : ℕ) {u : ℝ} (hu : (k : ℝ) ≤ u) :
    dickmanRho u ≤ (k.factorial : ℝ)⁻¹ := by
  induction k generalizing u with
  | zero =>
    simpa using dickmanRho_le_one u
  | succ k ih =>
    push_cast at hu
    have hu1 : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hint_le : ∫ s in (u - 1)..u, dickmanRho s ≤ (k.factorial : ℝ)⁻¹ := by
      calc
        ∫ s in (u - 1)..u, dickmanRho s
          ≤ ∫ _s in (u - 1)..u, (k.factorial : ℝ)⁻¹ :=
            integral_mono_on (by linarith) (continuous_dickmanRho.intervalIntegrable _ _)
              intervalIntegrable_const fun s hs ↦ ih (by linarith [hs.1])
        _ = (k.factorial : ℝ)⁻¹ := by simp
    have hmul : ((k : ℝ) + 1) * dickmanRho u ≤ (k.factorial : ℝ)⁻¹ := by
      calc
        ((k : ℝ) + 1) * dickmanRho u ≤ u * dickmanRho u :=
          mul_le_mul_of_nonneg_right hu (dickmanRho_nonneg u)
        _ = ∫ s in (u - 1)..u, dickmanRho s := mul_dickmanRho_eq_integral hu1
        _ ≤ (k.factorial : ℝ)⁻¹ := hint_le
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
    exact (le_inv_mul_iff₀ hk_pos).mpr hmul

/-- Factorial upper bound on the Dickman--de Bruijn function: for every real $u \in \mathbb{R}$,
$\rho(u) \le (\lfloor u \rfloor_+ !)^{-1}$. -/
theorem dickmanRho_le_inv_factorial_floor (u : ℝ) :
    dickmanRho u ≤ (Nat.factorial ⌊u⌋₊ : ℝ)⁻¹ := by
  by_cases hu : 0 ≤ u
  · exact dickmanRho_le_inv_factorial_of_natCast_le ⌊u⌋₊ (Nat.floor_le hu)
  · rw [Nat.floor_of_nonpos (le_of_not_ge hu)]
    simpa using dickmanRho_le_one u

/-- For every integer $n \ge 1$, the Dickman--de Bruijn function satisfies
$\rho(n) \le (e / n)^n$. -/
theorem dickmanRho_natCast_le_exp_div_pow {n : ℕ} (hn : 1 ≤ n) :
    dickmanRho (n : ℝ) ≤ (Real.exp 1 / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    dickmanRho (n : ℝ) ≤ (n.factorial : ℝ)⁻¹ :=
      dickmanRho_le_inv_factorial_of_natCast_le n le_rfl
    _ ≤ (((n : ℝ) / Real.exp 1) ^ n)⁻¹ :=
      inv_anti₀ (pow_pos (div_pos hn_pos (Real.exp_pos 1)) n)
        (PowerSeries.div_exp_pow_le_factorial n)
    _ = (Real.exp 1 / (n : ℝ)) ^ n := by rw [← inv_pow, inv_div]

/-- Super-exponential decay of the Dickman--de Bruijn function on $[1, \infty)$: for every real
$u \ge 1$, $\rho(u) \le \exp(-u \log u + 2 u)$. -/
theorem dickmanRho_le_exp_neg_mul_log_add_two_mul {u : ℝ} (hu : 1 ≤ u) :
    dickmanRho u ≤ Real.exp (-u * Real.log u + 2 * u) := by
  let n : ℕ := ⌊u⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff u).mpr hu
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hnu : (n : ℝ) ≤ u := Nat.floor_le (zero_le_one.trans hu)
  have hun1 : u - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  have hpow_exp :
      (Real.exp 1 / (n : ℝ)) ^ n = Real.exp ((n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) := by
    have hdiv : Real.exp 1 / (n : ℝ) = Real.exp (1 - Real.log (n : ℝ)) := by
      rw [Real.exp_sub, Real.exp_log hn_pos]
    rw [hdiv, ← Real.exp_natCast_mul]
    ring_nf
  have h1 : (u - (n : ℝ)) * Real.log u ≤ u - 1 :=
    (mul_le_of_le_one_left (Real.log_nonneg hu) hun1).trans (Real.log_le_sub_one_of_pos hu_pos)
  have h2 : (n : ℝ) * (Real.log u - Real.log (n : ℝ)) ≤ u - (n : ℝ) := by
    rw [← Real.log_div hu_pos.ne' hn_pos.ne']
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hu_pos hn_pos)) hn_pos.le
    have hrhs : (n : ℝ) * (u / (n : ℝ) - 1) = u - (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  calc
    dickmanRho u ≤ dickmanRho (n : ℝ) := antitone_dickmanRho hnu
    _ ≤ (Real.exp 1 / (n : ℝ)) ^ n := dickmanRho_natCast_le_exp_div_pow hn1
    _ = Real.exp ((n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) := hpow_exp
    _ ≤ Real.exp (-u * Real.log u + 2 * u) := by
      apply Real.exp_le_exp.mpr
      have hid : u * Real.log u - (n : ℝ) * Real.log (n : ℝ) =
          (u - (n : ℝ)) * Real.log u + (n : ℝ) * (Real.log u - Real.log (n : ℝ)) := by ring
      linarith

/-- Existential form of the super-exponential decay of `dickmanRho`: there exists a constant
$C > 0$ such that $\rho(u) \le \exp(-u \log u + C u)$ for all $u \ge 1$. -/
theorem exists_dickmanRho_le_exp_neg_mul_log_add_mul :
    ∃ C > 0, ∀ u : ℝ, 1 ≤ u → dickmanRho u ≤ Real.exp (-u * Real.log u + C * u) :=
  ⟨2, two_pos, fun _ hu ↦ dickmanRho_le_exp_neg_mul_log_add_two_mul hu⟩

end DickmanSuperExponentialDecay
