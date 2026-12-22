module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.IteratedDeriv

/-!
# Pólya–Trench Factored Disconjugate Operators and Iterated-Integral Chebyshev Bases

Pólya–Trench factored disconjugate differential operators (`PaperLib.ODE.polyaTrunc`) and
iterated-integral ECT bases (`PaperLib.ODE.polyaBasis`, `PaperLib.ODE.polyaBasisTuple`) on open
intervals of `ℝ`: locality, shift laws, linearity, `ContDiffOn`/`AnalyticOnNhd`, joint parametric
analyticity on fibered domains, duality, vanishing order, Wronskian product formula, ECT property,
kernel expansion, Karlin–Studden bounds, Pólya's analytic zero-multiplicity theorem, converse
Wronskian factorization (`PaperLib.ODE.polyaWeightOfECT`), and trigonometric obstruction.

## Main declarations
* `PaperLib.ODE.polyaTrunc`, `PaperLib.ODE.polyaTrunc_one_add`,
  `PaperLib.ODE.polyaTrunc_succ_add`, `PaperLib.ODE.polyaTrunc_add_eqOn`,
  `PaperLib.ODE.polyaTrunc_const_mul`, `PaperLib.ODE.polyaTrunc_add`,
  `PaperLib.ODE.polyaTrunc_sub`, `PaperLib.ODE.polyaTrunc_sum`,
  `PaperLib.ODE.contDiffOn_polyaTrunc`, `PaperLib.ODE.analyticOnNhd_polyaTrunc`,
  `PaperLib.ODE.eventuallyEq_polyaTrunc_eq`
* `PaperLib.ODE.polyaBasis`, `PaperLib.ODE.polyaBasisTuple`,
  `PaperLib.ODE.continuousOn_polyaBasis`, `PaperLib.ODE.contDiffOn_polyaBasis`,
  `PaperLib.ODE.analyticOnNhd_polyaBasis`, `PaperLib.ODE.analyticOnNhd_polyaBasis_parametric`,
  `PaperLib.ODE.analyticOnNhd_polyaTrunc_parametric`
* `PaperLib.ODE.polyaTrunc_polyaBasis_self`, `PaperLib.ODE.polyaTrunc_polyaBasis_of_lt`,
  `PaperLib.ODE.polyaTrunc_polyaBasis_eval_base`, `PaperLib.ODE.iteratedDeriv_polyaBasis_base_self`,
  `PaperLib.ODE.analyticOrderAt_polyaBasis_base`,
  `PaperLib.ODE.quotientDerivSystem_polyaBasisTuple`,
  `PaperLib.ODE.smoothWronskian_polyaBasisTuple`, `PaperLib.ODE.isECTSystemOn_polyaBasisTuple`
* `PaperLib.ODE.polyaTrunc_sub_Ico_eq_const`,
  `PaperLib.ODE.eq_sum_polyaBasis_of_polyaTrunc_eq_zero`,
  `PaperLib.ODE.eq_polyaTrunc_of_eq_sum_polyaBasis`,
  `PaperLib.ODE.sum_zero_multiplicity_le_of_convex`,
  `PaperLib.ODE.sum_analyticOrderNatAt_le_of_polyaTrunc_eq_zero`, `PaperLib.ODE.polyaWeightOfECT`,
  `PaperLib.ODE.polyaWeightOfECT_pos`, `PaperLib.ODE.contDiffOn_polyaWeightOfECT`,
  `PaperLib.ODE.polyaTrunc_polyaWeightOfECT_eq_zero`, `PaperLib.ODE.polyaBasis_const_one`,
  `PaperLib.ODE.not_exists_polyaFactorization_sin_cos`

## References

* Daniel Panazzolo, *Solutions of the equation $a_n + (a_{n-1} + \cdots (a_2 + (a_1 +
  x^{r_1})^{r_2}\cdots )^{r_{n}} = b\, x$*, arXiv:2405.03179 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace PaperLib.ODE

open _root_.Real

/-! ### 1. Truncated Pólya Quasi-Derivative Operators -/

section PolyaTrunc

/-- The `k`-th truncated Pólya quasi-derivative operator with weights `ρ : ℕ → ℝ → ℝ`. -/
@[expose] noncomputable def polyaTrunc (ρ : ℕ → ℝ → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, u, x => u x / ρ 0 x
  | k + 1, u, x => deriv (polyaTrunc ρ k u) x / ρ (k + 1) x

theorem polyaTrunc_def (ρ : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ → ℝ) (x : ℝ) : polyaTrunc ρ k u x =
    match k with | 0 => u x / ρ 0 x | k + 1 => deriv (polyaTrunc ρ k u) x / ρ (k + 1) x := by
  cases k <;> rfl

@[simp, grind =] theorem polyaTrunc_zero (ρ : ℕ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    polyaTrunc ρ 0 u x = u x / ρ 0 x := rfl

@[simp, grind =] theorem polyaTrunc_succ (ρ : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    polyaTrunc ρ (k + 1) u x = deriv (polyaTrunc ρ k u) x / ρ (k + 1) x := rfl

/-- Germ locality of `PaperLib.ODE.polyaTrunc` in both `u` and the weights `ρ j` (`j ≤ k`). -/
theorem polyaTrunc_congr_nhds {ρ₁ ρ₂ : ℕ → ℝ → ℝ} {u v : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (huv : u =ᶠ[𝓝 x] v) (hρ : ∀ j ≤ k, ρ₁ j =ᶠ[𝓝 x] ρ₂ j) :
    polyaTrunc ρ₁ k u =ᶠ[𝓝 x] polyaTrunc ρ₂ k v := by
  induction k generalizing x with
  | zero => filter_upwards [huv, hρ 0 le_rfl] with t ht hρt; simp [ht, hρt]
  | succ k ih =>
    have hρ' : ∀ j ∈ Finset.range (k + 1), ∀ᶠ y in 𝓝 x, ρ₁ j =ᶠ[𝓝 y] ρ₂ j := fun j hj ↦
      (hρ j (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).eventually_nhds
    rw [← Filter.eventually_all_finset] at hρ'
    have hp : ∀ᶠ y in 𝓝 x, polyaTrunc ρ₁ k u =ᶠ[𝓝 y] polyaTrunc ρ₂ k v := by
      filter_upwards [huv.eventually_nhds, hρ'] with y hy hρy
      exact ih hy fun j hj ↦ hρy j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    filter_upwards [hp, hρ (k + 1) le_rfl] with y hy hρy
    simp only [polyaTrunc_succ, hy.deriv_eq, hρy]

/-- Germ locality of `PaperLib.ODE.polyaTrunc` in `u` for fixed weights `ρ`. -/
theorem eventuallyEq_polyaTrunc_eq {ρ : ℕ → ℝ → ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (huv : u =ᶠ[𝓝 x] v) (k : ℕ) : polyaTrunc ρ k u =ᶠ[𝓝 x] polyaTrunc ρ k v :=
  polyaTrunc_congr_nhds huv fun _ _ ↦ EventuallyEq.rfl

/-- Agreement of `PaperLib.ODE.polyaTrunc` on open `I` from `EqOn` of `u` and `ρ j` (`j ≤ k`). -/
theorem polyaTrunc_eqOn_of_isOpen {I : Set ℝ} (hI : IsOpen I) {ρ₁ ρ₂ : ℕ → ℝ → ℝ} {u v : ℝ → ℝ}
    {k : ℕ} (huv : EqOn u v I) (hρ : ∀ j ≤ k, EqOn (ρ₁ j) (ρ₂ j) I) :
    EqOn (polyaTrunc ρ₁ k u) (polyaTrunc ρ₂ k v) I := fun _ hx ↦
  (polyaTrunc_congr_nhds (eventuallyEq_of_mem (hI.mem_nhds hx) huv)
    fun j hj ↦ eventuallyEq_of_mem (hI.mem_nhds hx) (hρ j hj)).eq_of_nhds

/-- One-step shift composition for `PaperLib.ODE.polyaTrunc`. -/
theorem polyaTrunc_one_add (ρ : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ → ℝ) :
    polyaTrunc ρ (k + 1) u = polyaTrunc (fun i ↦ ρ (i + 1)) k (deriv (polyaTrunc ρ 0 u)) := by
  induction k with | zero => ext x; rfl | succ k ih => ext x; simp only [polyaTrunc_succ, ih]

/-- General shift composition law from `deriv (polyaTrunc ρ j u)`. -/
theorem polyaTrunc_succ_add (ρ : ℕ → ℝ → ℝ) (j k : ℕ) (u : ℝ → ℝ) : polyaTrunc ρ (j + 1 + k) u =
    polyaTrunc (fun i ↦ ρ (i + (j + 1))) k (deriv (polyaTrunc ρ j u)) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x; rw [show j + 1 + (k + 1) = (j + 1 + k) + 1 by omega, polyaTrunc_succ, ih]
    rw [polyaTrunc_succ]; congr 2; omega

/-- Shift composition on open `I` where `ρ j` is nonvanishing, canceling the outer division. -/
theorem polyaTrunc_add_eqOn {I : Set ℝ} (hI : IsOpen I) {ρ : ℕ → ℝ → ℝ} {j : ℕ}
    (hρj : ∀ x ∈ I, ρ j x ≠ 0) (k : ℕ) (u : ℝ → ℝ) : EqOn (polyaTrunc ρ (j + k) u)
      (polyaTrunc (fun i ↦ ρ (i + j)) k (fun t ↦ ρ j t * polyaTrunc ρ j u t)) I := by
  rcases j with _ | j
  · intro x hx; rw [Nat.zero_add]; exact polyaTrunc_eqOn_of_isOpen hI
      (fun y hy ↦ by simp [mul_div_cancel₀ _ (hρj y hy)]) (fun _ _ _ _ ↦ rfl) hx
  · intro x hx; rw [polyaTrunc_succ_add]; exact polyaTrunc_eqOn_of_isOpen hI
      (fun y hy ↦ by simp [mul_div_cancel₀ _ (hρj y hy)]) (fun _ _ _ _ ↦ rfl) hx

/-- Sharp `ContDiffOn` regularity of `PaperLib.ODE.polyaTrunc`
(`u ∈ C^{k + r}`, `ρ j ∈ C^{k - j + r}`). -/
theorem contDiffOn_polyaTrunc {I : Set ℝ} {ρ : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {k r : ℕ}
    (hu : ContDiffOn ℝ (k + r : ℕ) u I) (hI : IsOpen I)
    (hρ_cd : ∀ j ≤ k, ContDiffOn ℝ (k - j + r : ℕ) (ρ j) I)
    (hρ_ne : ∀ j ≤ k, ∀ x ∈ I, ρ j x ≠ 0) : ContDiffOn ℝ r (polyaTrunc ρ k u) I := by
  induction k generalizing r with
  | zero => exact (hu.of_le (by simp)).div (by simpa using hρ_cd 0 le_rfl) (hρ_ne 0 le_rfl)
  | succ k ih =>
    have hp := ih (r := r + 1) (hu.of_le (Nat.cast_le.mpr (by omega)))
      (fun j hj ↦ (hρ_cd j (Nat.le_succ_of_le hj)).of_le (Nat.cast_le.mpr (by omega)))
      fun j hj ↦ hρ_ne j (Nat.le_succ_of_le hj)
    exact (hp.deriv_of_isOpen hI (by norm_cast)).div
      ((hρ_cd (k + 1) le_rfl).of_le (by simp)) (hρ_ne (k + 1) le_rfl)

/-- Unconditional constant scalar multiplication for `PaperLib.ODE.polyaTrunc`. -/
theorem polyaTrunc_const_mul (ρ : ℕ → ℝ → ℝ) (k : ℕ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    polyaTrunc ρ k (fun t ↦ c * u t) x = c * polyaTrunc ρ k u x := by
  induction k generalizing x with
  | zero => simp [mul_div_assoc]
  | succ k ih => simp [polyaTrunc_succ, show polyaTrunc ρ k (fun t ↦ c * u t) = fun t ↦
      c * polyaTrunc ρ k u t from funext ih, deriv_const_mul_field, mul_div_assoc]

/-- Unconditional negation for `PaperLib.ODE.polyaTrunc`. -/
theorem polyaTrunc_neg (ρ : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    polyaTrunc ρ k (-u) x = -polyaTrunc ρ k u x := by
  rw [show (-u : ℝ → ℝ) = fun t ↦ (-1 : ℝ) * u t by ext t; simp, polyaTrunc_const_mul]; ring

/-- Additivity of `PaperLib.ODE.polyaTrunc` on open `I` under `C^k` inputs and
`C^{k - j}` weights. -/
theorem polyaTrunc_add {I : Set ℝ} (hI : IsOpen I) {ρ : ℕ → ℝ → ℝ} {u v : ℝ → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ k u I) (hv : ContDiffOn ℝ k v I)
    (hρ_cd : ∀ j < k, ContDiffOn ℝ (k - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j < k, ∀ y ∈ I, ρ j y ≠ 0) {x : ℝ} (hx : x ∈ I) :
    polyaTrunc ρ k (u + v) x = polyaTrunc ρ k u x + polyaTrunc ρ k v x := by
  induction k generalizing x with
  | zero => simp [add_div]
  | succ k ih =>
    have hρ' : ∀ j ≤ k, ContDiffOn ℝ (k - j + 1 : ℕ) (ρ j) I := fun j hj ↦
      (hρ_cd j (Nat.lt_succ_of_le hj)).of_le (Nat.cast_le.mpr (by omega))
    have hne' : ∀ j ≤ k, ∀ y ∈ I, ρ j y ≠ 0 := fun j hj ↦ hρ_ne j (Nat.lt_succ_of_le hj)
    have hdu := ((contDiffOn_polyaTrunc (r := 1) hu hI hρ' hne').differentiableOn
      one_ne_zero).differentiableAt (hI.mem_nhds hx)
    have hdv := ((contDiffOn_polyaTrunc (r := 1) hv hI hρ' hne').differentiableOn
      one_ne_zero).differentiableAt (hI.mem_nhds hx)
    have hev : polyaTrunc ρ k (u + v) =ᶠ[𝓝 x] fun t ↦ polyaTrunc ρ k u t + polyaTrunc ρ k v t :=
      eventuallyEq_of_mem (hI.mem_nhds hx) fun y hy ↦ ih (hu.of_le (Nat.cast_le.mpr k.le_succ))
        (hv.of_le (Nat.cast_le.mpr k.le_succ))
        (fun j hj ↦ (hρ' j hj.le).of_le (Nat.cast_le.mpr (by omega)))
        (fun j hj ↦ hne' j hj.le) hy
    rw [polyaTrunc_succ, hev.deriv_eq, deriv_fun_add hdu hdv, add_div]; rfl

/-- Subtractivity of `PaperLib.ODE.polyaTrunc` on an open set `I`. -/
theorem polyaTrunc_sub {I : Set ℝ} (hI : IsOpen I) {ρ : ℕ → ℝ → ℝ} {u v : ℝ → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ k u I) (hv : ContDiffOn ℝ k v I)
    (hρ_cd : ∀ j < k, ContDiffOn ℝ (k - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j < k, ∀ y ∈ I, ρ j y ≠ 0) {x : ℝ} (hx : x ∈ I) :
    polyaTrunc ρ k (u - v) x = polyaTrunc ρ k u x - polyaTrunc ρ k v x := by
  rw [sub_eq_add_neg, polyaTrunc_add hI hu (by simpa [show (-v : ℝ → ℝ) = fun t ↦ -v t from rfl]
    using hv.neg) hρ_cd hρ_ne hx, polyaTrunc_neg, sub_eq_add_neg]

/-- Finite-sum additivity of `PaperLib.ODE.polyaTrunc` on an open set `I`. -/
theorem polyaTrunc_sum {ι : Type*} (s : Finset ι) {I : Set ℝ} (hI : IsOpen I)
    {ρ : ℕ → ℝ → ℝ} {u : ι → ℝ → ℝ} {k : ℕ} (hu : ∀ i ∈ s, ContDiffOn ℝ k (u i) I)
    (hρ_cd : ∀ j < k, ContDiffOn ℝ (k - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j < k, ∀ y ∈ I, ρ j y ≠ 0) {x : ℝ} (hx : x ∈ I) :
    polyaTrunc ρ k (∑ i ∈ s, u i) x = ∑ i ∈ s, polyaTrunc ρ k (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl] using
      polyaTrunc_const_mul ρ k 0 (fun _ ↦ 0) x
  | insert i s hi ih =>
    have hs : ContDiffOn ℝ k (∑ j ∈ s, u j) I := (ContDiffOn.sum fun j hj ↦
      hu j (Finset.mem_insert_of_mem hj)).congr fun t _ ↦ by simp [Finset.sum_apply]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, polyaTrunc_add hI
      (hu i (Finset.mem_insert_self i s)) hs hρ_cd hρ_ne hx,
      ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)]

/-- Pointwise real-analyticity preservation for `PaperLib.ODE.polyaTrunc`. -/
theorem analyticAt_polyaTrunc {ρ : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ} (k : ℕ)
    (hu : AnalyticAt ℝ u x) (hρ : ∀ j ≤ k, AnalyticAt ℝ (ρ j) x)
    (hρ_ne : ∀ j ≤ k, ρ j x ≠ 0) : AnalyticAt ℝ (polyaTrunc ρ k u) x := by
  induction k with
  | zero => exact (hu.div (hρ 0 le_rfl) (hρ_ne 0 le_rfl)).congr (.of_forall fun _ ↦ rfl)
  | succ k ih => exact ((ih (fun j hj ↦ hρ j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hρ_ne j (Nat.le_succ_of_le hj))).deriv.div
        (hρ (k + 1) le_rfl) (hρ_ne (k + 1) le_rfl)).congr (.of_forall fun _ ↦ rfl)

/-- Domain real-analyticity preservation for `PaperLib.ODE.polyaTrunc`. -/
theorem analyticOnNhd_polyaTrunc {S : Set ℝ} {ρ : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (k : ℕ)
    (hu : AnalyticOnNhd ℝ u S) (hρ : ∀ j ≤ k, AnalyticOnNhd ℝ (ρ j) S)
    (hρ_ne : ∀ j ≤ k, ∀ x ∈ S, ρ j x ≠ 0) : AnalyticOnNhd ℝ (polyaTrunc ρ k u) S :=
  fun x hx ↦ analyticAt_polyaTrunc k (hu x hx) (fun j hj ↦ hρ j hj x hx)
    (fun j hj ↦ hρ_ne j hj x hx)

end PolyaTrunc

/-! ### 2. Trench–Frobenius Iterated-Integral Basis and Parametric Real-Analyticity -/

section PolyaBasis

/-- The `k`-th Trench–Frobenius iterated-integral basis function (`ρ`, base point `x₀`). -/
@[expose] noncomputable def polyaBasis (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, x => ρ 0 x
  | k + 1, x => ρ 0 x * ∫ t in x₀..x, polyaBasis (fun j ↦ ρ (j + 1)) x₀ k t

theorem polyaBasis_def (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) (k : ℕ) (x : ℝ) :
    polyaBasis ρ x₀ k x = match k with
      | 0 => ρ 0 x | k + 1 => ρ 0 x * ∫ t in x₀..x, polyaBasis (fun j ↦ ρ (j + 1)) x₀ k t := by
  cases k <;> rfl

@[simp, grind =] theorem polyaBasis_zero (ρ : ℕ → ℝ → ℝ) (x₀ x : ℝ) :
    polyaBasis ρ x₀ 0 x = ρ 0 x := rfl

@[simp, grind =] theorem polyaBasis_succ (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) (k : ℕ) (x : ℝ) :
    polyaBasis ρ x₀ (k + 1) x = ρ 0 x * ∫ t in x₀..x, polyaBasis (fun j ↦ ρ (j + 1)) x₀ k t := rfl

/-- At the base point `x₀`, the zeroth Trench–Frobenius basis function equals `ρ 0 x₀`. -/
@[grind =] theorem polyaBasis_eval_base_zero (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) :
    polyaBasis ρ x₀ 0 x₀ = ρ 0 x₀ := rfl

/-- At the base point `x₀`, every higher Trench–Frobenius basis function (`k + 1`) vanishes. -/
@[grind =] theorem polyaBasis_eval_base_succ (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    polyaBasis ρ x₀ (k + 1) x₀ = 0 := by simp

/-- The `m`-tuple `(polyaBasis ρ x₀ 0, ..., polyaBasis ρ x₀ (m - 1))`. -/
@[expose] noncomputable def polyaBasisTuple (m : ℕ) (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) : Fin m → ℝ → ℝ :=
  fun k ↦ polyaBasis ρ x₀ k.val

theorem polyaBasisTuple_def (m : ℕ) (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) :
    polyaBasisTuple m ρ x₀ = fun k ↦ polyaBasis ρ x₀ k.val := rfl

@[simp, grind =] theorem polyaBasisTuple_apply (m : ℕ) (ρ : ℕ → ℝ → ℝ) (x₀ : ℝ) (k : Fin m)
    (x : ℝ) : polyaBasisTuple m ρ x₀ k x = polyaBasis ρ x₀ k.val x := rfl

/-- On convex `I` with `x₀ ∈ I`, `PaperLib.ODE.polyaBasis ρ x₀ k` depends only on `ρ j` (`j ≤ k`)
on `I`. -/
theorem polyaBasis_eqOn_of_convex {I : Set ℝ} (hI_cvx : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    {ρ₁ ρ₂ : ℕ → ℝ → ℝ} {k : ℕ} (hρ : ∀ j ≤ k, EqOn (ρ₁ j) (ρ₂ j) I) :
    EqOn (polyaBasis ρ₁ x₀ k) (polyaBasis ρ₂ x₀ k) I := by
  induction k generalizing ρ₁ ρ₂ with
  | zero => exact hρ 0 le_rfl
  | succ k ih =>
    intro x hx; simp only [polyaBasis_succ, hρ 0 (Nat.zero_le _) hx]
    rw [intervalIntegral.integral_congr ((ih fun j hj ↦ hρ (j + 1) (Nat.succ_le_succ hj)).mono
      (hI_cvx.ordConnected.uIcc_subset hx₀ hx))]

private lemma hasDerivAt_integral_of_continuousOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_cvx : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    {x : ℝ} (hx : x ∈ I) : HasDerivAt (fun u ↦ ∫ t in x₀..u, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (hI_cvx.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hI_open x hx) (hg.continuousAt (hI_open.mem_nhds hx))

/-- Continuity of `PaperLib.ODE.polyaBasis` on an open convex set `I` containing `x₀`. -/
theorem continuousOn_polyaBasis {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ρ : ℕ → ℝ → ℝ} {k : ℕ}
    (hρ_cont : ∀ j ≤ k, ContinuousOn (ρ j) I) : ContinuousOn (polyaBasis ρ x₀ k) I := by
  induction k generalizing ρ with
  | zero => exact hρ_cont 0 le_rfl
  | succ k ih =>
    exact (hρ_cont 0 (Nat.zero_le _)).mul fun x hx ↦ (hasDerivAt_integral_of_continuousOn hI_open
      hI_cvx hx₀ (ih fun j hj ↦ hρ_cont (j + 1) (Nat.succ_le_succ hj))
      hx).continuousAt.continuousWithinAt

private lemma integral_eq_sub_mul_unit {f : ℝ → ℝ} (d y : ℝ) :
    ∫ t in d..y, f t = (y - d) * ∫ s in (0 : ℝ)..1, f (d + (y - d) * s) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (y - d) d
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at h; exact h.symm

private theorem analyticAt_integral_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {w₀ : E} {y₀ : ℝ} (hg : AnalyticAt ℝ g (w₀, y₀)) : AnalyticAt ℝ (fun p : E × ℝ ↦
      (p.2 - y₀) * ∫ s in (0 : ℝ)..1, g (p.1, y₀ + (p.2 - y₀) * s)) (w₀, y₀) := by
  let L : ℝ → (E × ℝ) →L[ℝ] (E × ℝ) := fun s ↦ (ContinuousLinearMap.fst ℝ E ℝ).prod 0 +
    s • (0 : (E × ℝ) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E ℝ)
  have hL1 : ∀ᵐ s, s ∈ Ι (0 : ℝ) 1 → ‖L s‖ ≤ 1 := by
    filter_upwards with s hs; rw [uIoc_of_le zero_le_one, mem_Ioc] at hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa [L, Prod.norm_def, Real.norm_eq_abs, abs_mul] using max_le (norm_fst_le v)
      ((mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
        (norm_nonneg v.2)).trans (by simpa using norm_snd_le v))
  have hc := hg.intervalIntegral_comp (L := L) (a := 0) (b := 1)
    (continuous_const.add (continuous_id.smul continuous_const)).aestronglyMeasurable hL1
  rw [show (fun z : E × ℝ ↦ ∫ s in (0 : ℝ)..1, g ((w₀, y₀) + L s (z - (w₀, y₀)))) =
      fun z : E × ℝ ↦ ∫ s in (0 : ℝ)..1, g (z.1, y₀ + (z.2 - y₀) * s) from by
    ext z; congr 1; ext s; congr 1; ext <;> simp [L]; ring] at hc
  exact (analyticAt_snd.sub analyticAt_const).mul hc

private theorem analyticAt_integral_fixed_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {w₀ : E} {a b : ℝ} (hab : a ≤ b) (hg : ∀ t ∈ Icc a b, AnalyticAt ℝ g (w₀, t)) :
    AnalyticAt ℝ (fun w : E ↦ ∫ t in a..b, g (w, t)) w₀ := by
  choose δ₀ hδ₀p hδ₀ using fun t₀ : Icc a b ↦
    Metric.isOpen_iff.1 (isOpen_analyticAt ℝ g) (w₀, t₀.val) (hg t₀.val t₀.property)
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t₀ : Icc a b ↦ Metric.ball t₀.val
    (δ₀ t₀)) (fun _ ↦ Metric.isOpen_ball) fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩,
      Metric.mem_ball_self (hδ₀p ⟨t, ht⟩)⟩
  have hW₀ : (⋂ t₀ ∈ F, Metric.ball w₀ (δ₀ t₀)) ∈ 𝓝 w₀ := (isOpen_biInter_finset fun _ _ ↦
    Metric.isOpen_ball).mem_nhds (mem_iInter₂.mpr fun t₀ _ ↦ Metric.mem_ball_self (hδ₀p t₀))
  have hWc : ∀ w ∈ ⋂ t₀ ∈ F, Metric.ball w₀ (δ₀ t₀), ContinuousOn (fun t ↦ g (w, t)) (Icc a b) :=
    fun w hw t ht ↦ by
      obtain ⟨t₀, ht₀F, htt₀⟩ := mem_iUnion₂.mp (hF ht)
      have hball : (w, t) ∈ Metric.ball (w₀, t₀.val) (δ₀ t₀) := Metric.mem_ball.mpr (by
        rw [Prod.dist_eq]
        exact max_lt (Metric.mem_ball.mp (mem_iInter₂.mp hw t₀ ht₀F)) (Metric.mem_ball.mp htt₀))
      exact (hδ₀ t₀ hball).continuousAt.comp_continuousWithinAt
        (continuous_const.prodMk continuous_id).continuousWithinAt
  let S : Set ℝ := {x ∈ Icc a b | AnalyticAt ℝ (fun w : E ↦ ∫ t in a..x, g (w, t)) w₀}
  have ha : a ∈ S := ⟨⟨le_rfl, hab⟩, by simpa using analyticAt_const⟩
  have hstep : ∀ y ∈ Icc a b, ∃ δ > 0, ∀ x ∈ S, |x - y| < δ → ∀ z ∈ Icc a b, |z - y| < δ →
      z ∈ S := fun y hy ↦ by
    obtain ⟨r₁, hr₁, hG₁⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℝ _) (w₀, y)
      (analyticAt_integral_snd (hg y hy))
    refine ⟨r₁, hr₁, fun x hxS hxy z hz hzy ↦ ⟨hz, ?_⟩⟩
    have hG : ∀ t, |t - y| < r₁ → AnalyticAt ℝ (fun w ↦ (t - y) * ∫ s in (0 : ℝ)..1,
        g (w, y + (t - y) * s)) w₀ := fun t ht ↦ (hG₁ (a := (w₀, t)) (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq]; exact max_lt (by simpa using hr₁) (by simpa [Real.dist_eq] using ht))))
      |>.curry_left
    refine ((hxS.2.add (hG z hzy)).sub (hG x hxy)).congr (eventuallyEq_of_mem hW₀ fun w hw ↦ ?_)
    have hint : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, IntervalIntegrable (fun t ↦ g (w, t)) volume u v :=
      fun u hu v hv ↦ ((hWc w hw).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
    dsimp; rw [← intervalIntegral.integral_add_adjacent_intervals (hint a ⟨le_rfl, hab⟩ x hxS.1)
        (hint x hxS.1 z hz), ← intervalIntegral.integral_add_adjacent_intervals (hint x hxS.1 y hy)
        (hint y hy z hz), intervalIntegral.integral_symm y x,
      integral_eq_sub_mul_unit (f := fun t ↦ g (w, t)) y x,
      integral_eq_sub_mul_unit (f := fun t ↦ g (w, t)) y z]; ring
  let c := sSup S; have hSbdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  have hc_mem : c ∈ Icc a b := ⟨le_csSup hSbdd ha, csSup_le ⟨a, ha⟩ fun _ hx ↦ hx.1.2⟩
  obtain ⟨δ, hδ, hδs⟩ := hstep c hc_mem
  obtain ⟨x₀, hx₀S, hxc⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ (sub_lt_self c hδ)
  have hxa : |x₀ - c| < δ := abs_lt.mpr ⟨by linarith, by linarith [le_csSup hSbdd hx₀S]⟩
  have hcb : c = b := by
    by_contra hne; have hlt : c < b := lt_of_le_of_ne hc_mem.2 hne
    exact not_lt_of_ge (le_csSup hSbdd (hδs x₀ hx₀S hxa (min b (c + δ / 2))
      ⟨hc_mem.1.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩ (abs_lt.mpr
        ⟨by linarith [le_min hlt.le (by linarith : c ≤ c + δ / 2)],
          by linarith [min_le_right b (c + δ / 2)]⟩))) (lt_min hlt (by linarith))
  exact (hδs x₀ hx₀S hxa b ⟨hab, le_rfl⟩ (by rw [hcb, sub_self, abs_zero]; exact hδ)).2

private theorem analyticAt_integral_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {w₀ : E} {a b : ℝ} (hg : ∀ t ∈ uIcc a b, AnalyticAt ℝ g (w₀, t)) :
    AnalyticAt ℝ (fun w : E ↦ ∫ t in a..b, g (w, t)) w₀ := by
  rcases le_total a b with hab | hba
  · exact analyticAt_integral_fixed_of_le hab fun t ht ↦ hg t (by rwa [uIcc_of_le hab])
  · exact (analyticAt_integral_fixed_of_le hba fun t ht ↦ hg t (by rwa [uIcc_of_ge hba])).neg.congr
      (.of_forall fun w ↦ by dsimp; rw [← intervalIntegral.integral_symm b a])

/-- **Joint parametric real-analyticity of `PaperLib.ODE.polyaBasis` on open fibered domains**. -/
theorem analyticOnNhd_polyaBasis_parametric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {V : Set (E × ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hVU : ∀ p ∈ V, p.1 ∈ U)
    (hV_cvx : ∀ w ∈ U, Convex ℝ {x : ℝ | (w, x) ∈ V}) {x₀ : E → ℝ} (hx₀ : AnalyticOnNhd ℝ x₀ U)
    (hx₀V : ∀ w ∈ U, (w, x₀ w) ∈ V) {ρ : ℕ → E × ℝ → ℝ} {k : ℕ}
    (hρ : ∀ j ≤ k, AnalyticOnNhd ℝ (ρ j) V) :
    AnalyticOnNhd ℝ (fun p : E × ℝ ↦ polyaBasis (fun j x ↦ ρ j (p.1, x)) (x₀ p.1) k p.2) V := by
  induction k generalizing ρ with
  | zero => exact hρ 0 le_rfl
  | succ k ih =>
    let g : E × ℝ → ℝ := fun q ↦ polyaBasis (fun j x ↦ ρ (j + 1) (q.1, x)) (x₀ q.1) k q.2
    have hg : AnalyticOnNhd ℝ g V := ih fun j hj ↦ hρ (j + 1) (Nat.succ_le_succ hj)
    rintro ⟨w₀, xBar⟩ hp₀; have hw₀U := hVU (w₀, xBar) hp₀; let y₀ := x₀ w₀
    have hy₀V := hx₀V w₀ hw₀U; have hx₀a := hx₀ w₀ hw₀U
    have hsplit : (fun p : E × ℝ ↦ ∫ t in (x₀ p.1)..p.2, g (p.1, t)) =ᶠ[𝓝 (w₀, xBar)]
        fun p : E × ℝ ↦ ((p.2 - xBar) * (∫ s in (0 : ℝ)..1, g (p.1, xBar + (p.2 - xBar) * s))) +
          (∫ t in y₀..xBar, g (p.1, t)) - ((x₀ p.1 - y₀) * ∫ s in (0 : ℝ)..1,
            g (p.1, y₀ + (x₀ p.1 - y₀) * s)) := by
      filter_upwards [hV.mem_nhds hp₀, continuous_fst.continuousAt.preimage_mem_nhds
        (hU.mem_nhds hw₀U), ((continuousAt_fst.prodMk (hx₀a.continuousAt.comp
          continuousAt_fst)).tendsto) (hV.mem_nhds hy₀V), ((continuousAt_fst.prodMk
            continuousAt_const).tendsto) (hV.mem_nhds hy₀V), ((continuousAt_fst.prodMk
              continuousAt_const).tendsto) (hV.mem_nhds hp₀)] with p hpV hpU hpx₀ hpy₀ hpxB
      have hseg : ∀ a b, (p.1, a) ∈ V → (p.1, b) ∈ V → IntervalIntegrable
          (fun t ↦ g (p.1, t)) volume a b := fun a b ha hb ↦ ContinuousOn.intervalIntegrable
        fun t ht ↦ (hg (p.1, t) ((hV_cvx p.1 hpU).ordConnected.uIcc_subset ha hb ht)).continuousAt
          |>.comp_continuousWithinAt (continuous_const.prodMk continuous_id).continuousWithinAt
      have h1 := hseg (x₀ p.1) y₀ hpx₀ hpy₀; have h2 := hseg y₀ xBar hpy₀ hpxB
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2)
          (hseg xBar p.2 hpxB hpV), ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        intervalIntegral.integral_symm y₀ (x₀ p.1),
        integral_eq_sub_mul_unit (f := fun t ↦ g (p.1, t)) y₀ (x₀ p.1),
        integral_eq_sub_mul_unit (f := fun t ↦ g (p.1, t)) xBar p.2]; ring
    have h2 : AnalyticAt ℝ (fun p : E × ℝ ↦ ∫ t in y₀..xBar, g (p.1, t)) (w₀, xBar) :=
      AnalyticAt.comp (g := fun w : E ↦ ∫ t in y₀..xBar, g (w, t)) (f := fun p : E × ℝ ↦ p.1)
        (analyticAt_integral_fixed (E := E) (w₀ := w₀) (a := y₀) (b := xBar) fun t ht ↦
          hg (w₀, t) ((hV_cvx w₀ hw₀U).ordConnected.uIcc_subset hy₀V hp₀ ht))
        (analyticAt_fst (p := (w₀, xBar)))
    have h3 : AnalyticAt ℝ (fun p : E × ℝ ↦ (x₀ p.1 - y₀) * ∫ s in (0 : ℝ)..1,
        g (p.1, y₀ + (x₀ p.1 - y₀) * s)) (w₀, xBar) :=
      AnalyticAt.comp (g := fun q : E × ℝ ↦ (q.2 - y₀) * ∫ s in (0 : ℝ)..1,
          g (q.1, y₀ + (q.2 - y₀) * s)) (f := fun p : E × ℝ ↦ (p.1, x₀ p.1))
        (analyticAt_integral_snd (hg (w₀, y₀) hy₀V))
        (analyticAt_fst.prod (hx₀a.comp (analyticAt_fst (p := (w₀, xBar)))))
    exact ((hρ 0 (Nat.zero_le _) (w₀, xBar) hp₀).mul
      ((((analyticAt_integral_snd (hg (w₀, xBar) hp₀)).add h2).sub h3).congr
        hsplit.symm)).congr (.of_forall fun _ ↦ rfl)

/-- **Joint parametric real-analyticity of `PaperLib.ODE.polyaTrunc`** on `V ⊆ E × ℝ`. -/
theorem analyticOnNhd_polyaTrunc_parametric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set (E × ℝ)} {u : E × ℝ → ℝ} {ρ : ℕ → E × ℝ → ℝ} {k : ℕ}
    (hu : AnalyticOnNhd ℝ u V) (hρ : ∀ j ≤ k, AnalyticOnNhd ℝ (ρ j) V)
    (hρ_ne : ∀ j ≤ k, ∀ p ∈ V, ρ j p ≠ 0) : AnalyticOnNhd ℝ (fun p : E × ℝ ↦
      polyaTrunc (fun j x ↦ ρ j (p.1, x)) k (fun x ↦ u (p.1, x)) p.2) V := by
  induction k with
  | zero => exact fun p hp ↦ ((hu p hp).div (hρ 0 le_rfl p hp)
      (hρ_ne 0 le_rfl p hp)).congr (.of_forall fun _ ↦ rfl)
  | succ k ih =>
    intro p hp; have hd := (ih (fun j hj ↦ hρ j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hρ_ne j (Nat.le_succ_of_le hj)) p hp).iteratedDeriv_snd 1
    simp only [iteratedDeriv_one] at hd
    exact (hd.div (hρ (k + 1) le_rfl p hp) (hρ_ne (k + 1) le_rfl p hp)).congr
      (.of_forall fun _ ↦ rfl)

/-- Real-analyticity of `PaperLib.ODE.polyaBasis ρ x₀ k` on an open convex set `I`
containing `x₀`. -/
theorem analyticOnNhd_polyaBasis {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ρ : ℕ → ℝ → ℝ} {k : ℕ}
    (hρ : ∀ j ≤ k, AnalyticOnNhd ℝ (ρ j) I) : AnalyticOnNhd ℝ (polyaBasis ρ x₀ k) I :=
  fun x hx ↦ ((analyticOnNhd_polyaBasis_parametric (E := ℝ) (U := Set.univ)
    (V := Set.univ ×ˢ I) isOpen_univ (isOpen_univ.prod hI_open) (fun _ _ ↦ trivial)
    (fun _ _ ↦ by simpa using hI_cvx) (x₀ := fun _ ↦ x₀) (fun _ _ ↦ analyticAt_const)
    (fun _ _ ↦ ⟨trivial, hx₀⟩) (ρ := fun j p ↦ ρ j p.2)
    fun j hj p hp ↦ (hρ j hj p.2 hp.2).comp analyticAt_snd) (0, x) ⟨trivial, hx⟩).comp
    (analyticAt_const.prod analyticAt_id)

/-- Sharp `ContDiffOn` regularity of `PaperLib.ODE.polyaBasis`: `ρ j ∈ C^{r - j}` gives `C^r`. -/
theorem contDiffOn_polyaBasis_sub {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ρ : ℕ → ℝ → ℝ} {k r : ℕ}
    (hρ_cd : ∀ j ≤ k, ContDiffOn ℝ (r - j : ℕ) (ρ j) I) : ContDiffOn ℝ r (polyaBasis ρ x₀ k) I := by
  induction k generalizing ρ r with
  | zero => exact (hρ_cd 0 le_rfl).congr fun _ _ ↦ rfl
  | succ k ih =>
    rcases r with _ | r
    · exact contDiffOn_zero.mpr (continuousOn_polyaBasis hI_open hI_cvx hx₀ fun j hj ↦
        (hρ_cd j hj).continuousOn)
    · have hg := ih (r := r) fun j hj ↦ by
        convert hρ_cd (j + 1) (Nat.succ_le_succ hj) using 2; omega
      have hFd : ∀ x ∈ I, HasDerivAt (fun u ↦ ∫ t in x₀..u, polyaBasis
          (fun j ↦ ρ (j + 1)) x₀ k t) (polyaBasis (fun j ↦ ρ (j + 1)) x₀ k x) x :=
        fun x hx ↦ hasDerivAt_integral_of_continuousOn hI_open hI_cvx hx₀ hg.continuousOn hx
      exact (hρ_cd 0 (Nat.zero_le _)).mul ((contDiffOn_succ_iff_deriv_of_isOpen hI_open).mpr
        ⟨fun x hx ↦ (hFd x hx).differentiableAt.differentiableWithinAt,
          fun hω ↦ by simp at hω, hg.congr fun x hx ↦ (hFd x hx).deriv⟩)

/-- General `ContDiffOn ℝ r` regularity (including `r = ∞` and `r = ω`) for
`PaperLib.ODE.polyaBasis`. -/
theorem contDiffOn_polyaBasis {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ρ : ℕ → ℝ → ℝ} {k : ℕ} {r : ℕ∞ω}
    (hρ_cd : ∀ j ≤ k, ContDiffOn ℝ r (ρ j) I) : ContDiffOn ℝ r (polyaBasis ρ x₀ k) I := by
  cases r with
  | top => exact (analyticOnNhd_polyaBasis hI_open hI_cvx hx₀ fun j hj ↦
      (hI_open.analyticOn_iff_analyticOnNhd).mp (hρ_cd j hj).analyticOn).contDiffOn_of_completeSpace
  | coe r' =>
    cases r' with
    | top =>
      rw [contDiffOn_infty]; intro n
      exact contDiffOn_polyaBasis_sub hI_open hI_cvx hx₀
        fun j hj ↦ (hρ_cd j hj).of_le (WithTop.coe_le_coe.mpr le_top)
    | coe n =>
      exact contDiffOn_polyaBasis_sub hI_open hI_cvx hx₀
        fun j hj ↦ (hρ_cd j hj).of_le (Nat.cast_le.mpr (Nat.sub_le n j))

end PolyaBasis

/-! ### 3. Quasi-Derivative Duality, Base-Point Order, Wronskians, and ECT Property -/

section DualityAndECT

private lemma smoothWronskian_congr_nhds {m : ℕ} {u v : Fin m → ℝ → ℝ} {x : ℝ}
    (huv : ∀ i, u i =ᶠ[𝓝 x] v i) : smoothWronskian u x = smoothWronskian v x := by
  simp only [smoothWronskian_def]; congr 1; ext i j
  simp only [smoothWronskianMatrix_apply]; exact (huv j).iteratedDeriv_eq i.val

section OpenConvexBase
variable {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
include hI_open hI_cvx hx₀

private lemma deriv_polyaTrunc_zero_polyaBasis {ρ : ℕ → ℝ → ℝ} {k : ℕ}
    (hρ_cont : ∀ j, 1 ≤ j → j ≤ k + 1 → ContinuousOn (ρ j) I)
    (hρ0 : ∀ y ∈ I, ρ 0 y ≠ 0) {x : ℝ} (hx : x ∈ I) : deriv (polyaTrunc ρ 0
      (polyaBasis ρ x₀ (k + 1))) x = polyaBasis (fun j ↦ ρ (j + 1)) x₀ k x := by
  have hg := continuousOn_polyaBasis hI_open hI_cvx hx₀ fun j hj ↦
    hρ_cont (j + 1) (Nat.le_add_left 1 j) (Nat.succ_le_succ hj)
  have hev : polyaTrunc ρ 0 (polyaBasis ρ x₀ (k + 1)) =ᶠ[𝓝 x]
      fun t ↦ ∫ s in x₀..t, polyaBasis (fun j ↦ ρ (j + 1)) x₀ k s :=
    eventuallyEq_of_mem (hI_open.mem_nhds hx) fun t ht ↦ by
      rw [polyaTrunc_zero, polyaBasis_succ, mul_div_cancel_left₀ _ (hρ0 t ht)]
  rw [hev.deriv_eq, (hasDerivAt_integral_of_continuousOn hI_open hI_cvx hx₀ hg hx).deriv]

private lemma polyaTrunc_polyaBasis_of_le {ρ : ℕ → ℝ → ℝ} {j k : ℕ} (hjk : j ≤ k)
    (hρ_cont : ∀ i ≤ j, ContinuousOn (ρ i) I) (hρ_ne : ∀ i ≤ j, ∀ y ∈ I, ρ i y ≠ 0)
    {x : ℝ} (hx : x ∈ I) : polyaTrunc ρ k (polyaBasis ρ x₀ j) x = if j = k then 1 else 0 := by
  induction j generalizing ρ k x with
  | zero =>
    rcases eq_or_lt_of_le hjk with rfl | hpos
    · simp [polyaTrunc_zero, polyaBasis_zero, div_self (hρ_ne 0 le_rfl x hx)]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hpos)
      have hdrv : EqOn (deriv (polyaTrunc ρ 0 (polyaBasis ρ x₀ 0))) (0 : ℝ → ℝ) I := fun t ht ↦ by
        rw [(eventuallyEq_of_mem (hI_open.mem_nhds ht) fun s hs ↦ by
          simp [polyaTrunc_zero, div_self (hρ_ne 0 le_rfl s hs)] :
          polyaTrunc ρ 0 (polyaBasis ρ x₀ 0) =ᶠ[𝓝 t] fun _ ↦ 1).deriv_eq, deriv_const]; rfl
      have h0t : ∀ (m : ℕ) (σ : ℕ → ℝ → ℝ) (t : ℝ), polyaTrunc σ m (0 : ℝ → ℝ) t = 0 := fun m σ t ↦
        by induction m generalizing t with | zero => simp | succ m ihm => simp [funext ihm]
      rw [ite_eq_right_iff.mpr fun h ↦ (hpos.ne h).elim, polyaTrunc_one_add,
        polyaTrunc_eqOn_of_isOpen hI_open hdrv (fun _ _ _ _ ↦ rfl) hx, h0t]
  | succ j ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have heq : EqOn (deriv (polyaTrunc ρ 0 (polyaBasis ρ x₀ (j + 1))))
        (polyaBasis (fun i ↦ ρ (i + 1)) x₀ j) I := fun t ht ↦
      deriv_polyaTrunc_zero_polyaBasis hI_open hI_cvx hx₀ (fun i _ hi2 ↦ hρ_cont i hi2)
        (hρ_ne 0 (Nat.zero_le _)) ht
    rw [polyaTrunc_one_add, polyaTrunc_eqOn_of_isOpen hI_open heq (fun _ _ _ _ ↦ rfl) hx,
      ih (Nat.succ_le_succ_iff.mp hjk) (fun i hi ↦ hρ_cont (i + 1) (Nat.succ_le_succ hi))
        (fun i hi ↦ hρ_ne (i + 1) (Nat.succ_le_succ hi)) hx]; simp

/-- **Duality self-evaluation**: `polyaTrunc ρ k (polyaBasis ρ x₀ k) x = 1` for `x ∈ I`. -/
theorem polyaTrunc_polyaBasis_self {ρ : ℕ → ℝ → ℝ} {k : ℕ} (hρ_c : ∀ j ≤ k, ContinuousOn (ρ j) I)
    (hρ_n : ∀ j ≤ k, ∀ y ∈ I, ρ j y ≠ 0) {x : ℝ} (hx : x ∈ I) :
    polyaTrunc ρ k (polyaBasis ρ x₀ k) x = 1 := by
  simpa using polyaTrunc_polyaBasis_of_le hI_open hI_cvx hx₀ le_rfl hρ_c hρ_n hx

/-- **Duality vanishing**: `polyaTrunc ρ k (polyaBasis ρ x₀ j) x = 0` for `j < k`, `x ∈ I`. -/
theorem polyaTrunc_polyaBasis_of_lt {ρ : ℕ → ℝ → ℝ} {j k : ℕ} (hjk : j < k)
    (hρ_c : ∀ i ≤ j, ContinuousOn (ρ i) I) (hρ_n : ∀ i ≤ j, ∀ y ∈ I, ρ i y ≠ 0)
    {x : ℝ} (hx : x ∈ I) : polyaTrunc ρ k (polyaBasis ρ x₀ j) x = 0 := by
  simpa [hjk.ne] using polyaTrunc_polyaBasis_of_le hI_open hI_cvx hx₀ hjk.le hρ_c hρ_n hx

/-- **Biorthogonal evaluation at `x₀`**:
`polyaTrunc ρ k (polyaBasis ρ x₀ j) x₀ = if j = k then 1 else 0`. -/
theorem polyaTrunc_polyaBasis_eval_base {ρ : ℕ → ℝ → ℝ} (j k : ℕ)
    (hρ_c : ∀ i ≤ max j k, ContinuousOn (ρ i) I) (hρ_n : ∀ i ≤ max j k, ∀ y ∈ I, ρ i y ≠ 0) :
    polyaTrunc ρ k (polyaBasis ρ x₀ j) x₀ = if j = k then 1 else 0 := by
  rcases le_or_gt j k with hjk | hkj
  · exact polyaTrunc_polyaBasis_of_le hI_open hI_cvx hx₀ hjk
      (fun i hi ↦ hρ_c i (hi.trans (le_max_left _ _)))
      (fun i hi ↦ hρ_n i (hi.trans (le_max_left _ _))) hx₀
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkj.ne' h).elim]
    suffices ∀ {k j : ℕ} {ρ : ℕ → ℝ → ℝ}, k < j → (∀ i ≤ max j k, ContinuousOn (ρ i) I) →
        (∀ i ≤ max j k, ∀ y ∈ I, ρ i y ≠ 0) → polyaTrunc ρ k (polyaBasis ρ x₀ j) x₀ = 0 from
      this hkj hρ_c hρ_n
    intro k; induction k with
    | zero =>
      intro j ρ hkj _ _; obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_zero_of_lt hkj); simp
    | succ k ih =>
      intro j ρ hkj hρc hρn
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hkj)
      rw [polyaTrunc_one_add, polyaTrunc_eqOn_of_isOpen hI_open (fun t ht ↦
        deriv_polyaTrunc_zero_polyaBasis hI_open hI_cvx hx₀ (fun i _ hi2 ↦ hρc i
          (hi2.trans (le_max_left _ _))) (hρn 0 (Nat.zero_le _)) ht) (fun _ _ _ _ ↦ rfl) hx₀]
      exact ih (Nat.succ_lt_succ_iff.mp hkj) (fun i hi ↦ hρc (i + 1) (by omega))
        (fun i hi ↦ hρn (i + 1) (by omega))

private lemma iteratedDeriv_polyaBasis_base_aux {ρ : ℕ → ℝ → ℝ} :
    ∀ (k : ℕ), (∀ j ≤ k, ContDiffOn ℝ k (ρ j) I) →
      (∀ i < k, iteratedDeriv i (polyaBasis ρ x₀ k) x₀ = 0) ∧
      iteratedDeriv k (polyaBasis ρ x₀ k) x₀ = ∏ j ∈ Finset.range (k + 1), ρ j x₀
  | 0, _ => by simp
  | k + 1, hρ_cd => by
    let g := polyaBasis (fun j ↦ ρ (j + 1)) x₀ k; let F : ℝ → ℝ := fun x ↦ ∫ t in x₀..x, g t
    have hgc : ContDiffOn ℝ k g I := contDiffOn_polyaBasis hI_open hI_cvx hx₀ fun j hj ↦
      (hρ_cd (j + 1) (Nat.succ_le_succ hj)).of_le (Nat.cast_le.mpr k.le_succ)
    have hFd : ∀ x ∈ I, HasDerivAt F (g x) x := fun x hx ↦
      hasDerivAt_integral_of_continuousOn hI_open hI_cvx hx₀ hgc.continuousOn hx
    have hFc : ContDiffOn ℝ (k + 1 : ℕ) F I := (contDiffOn_succ_iff_deriv_of_isOpen hI_open).mpr
      ⟨fun x hx ↦ (hFd x hx).differentiableAt.differentiableWithinAt, fun hω ↦ by simp at hω,
        hgc.congr fun x hx ↦ (hFd x hx).deriv⟩
    have hFit : ∀ m, 1 ≤ m → iteratedDeriv m F x₀ = iteratedDeriv (m - 1) g x₀ := fun m hm ↦ by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [iteratedDeriv_succ', (eventuallyEq_of_mem (hI_open.mem_nhds hx₀)
        fun x hx ↦ (hFd x hx).deriv).iteratedDeriv_eq m', Nat.add_sub_cancel]
    have ih := iteratedDeriv_polyaBasis_base_aux (ρ := fun j ↦ ρ (j + 1)) k fun j hj ↦
      (hρ_cd (j + 1) (Nat.succ_le_succ hj)).of_le (Nat.cast_le.mpr k.le_succ)
    have hρ0 := (hρ_cd 0 (Nat.zero_le _)).contDiffAt (hI_open.mem_nhds hx₀)
    have hFa := hFc.contDiffAt (hI_open.mem_nhds hx₀)
    have hmul : polyaBasis ρ x₀ (k + 1) = ρ 0 * F := funext fun _ ↦ rfl
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [hmul, iteratedDeriv_mul (hρ0.of_le (Nat.cast_le.mpr hi.le))
        (hFa.of_le (Nat.cast_le.mpr hi.le))]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases him : i - m = 0
      · simp [him, F]
      · rw [hFit (i - m) (Nat.pos_of_ne_zero him), ih.1 (i - m - 1) (by omega), mul_zero]
    · rw [hmul, iteratedDeriv_mul hρ0 hFa, Finset.sum_range_succ', Finset.sum_eq_zero fun m hm ↦ by
        have hmk := Finset.mem_range.mp hm; by_cases hmk' : m = k
        · simp [hmk', F]
        · rw [hFit (k + 1 - (m + 1)) (by omega), ih.1 (k + 1 - (m + 1) - 1) (by omega), mul_zero],
        zero_add, Nat.sub_zero, hFit (k + 1) (Nat.succ_pos k), Nat.add_sub_cancel, ih.2]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero]
      rw [Finset.prod_range_succ' (fun j ↦ ρ j x₀) (k + 1)]; ring

/-- Vanishing of the first `k` iterated derivatives of `polyaBasis ρ x₀ k` at `x₀`. -/
theorem iteratedDeriv_polyaBasis_base_of_lt {ρ : ℕ → ℝ → ℝ} {k i : ℕ}
    (hρ_cd : ∀ j ≤ k, ContDiffOn ℝ k (ρ j) I) (hik : i < k) :
    iteratedDeriv i (polyaBasis ρ x₀ k) x₀ = 0 :=
  (iteratedDeriv_polyaBasis_base_aux hI_open hI_cvx hx₀ k hρ_cd).1 i hik

/-- Exact `k`-th iterated derivative of `polyaBasis ρ x₀ k` at `x₀`. -/
theorem iteratedDeriv_polyaBasis_base_self {ρ : ℕ → ℝ → ℝ} {k : ℕ}
    (hρ_cd : ∀ j ≤ k, ContDiffOn ℝ k (ρ j) I) :
    iteratedDeriv k (polyaBasis ρ x₀ k) x₀ = ∏ j ∈ Finset.range (k + 1), ρ j x₀ :=
  (iteratedDeriv_polyaBasis_base_aux hI_open hI_cvx hx₀ k hρ_cd).2

/-- Under analyticity and nonvanishing weights at `x₀`,
`analyticOrderAt (polyaBasis ρ x₀ k) x₀ = k`. -/
theorem analyticOrderAt_polyaBasis_base {ρ : ℕ → ℝ → ℝ} {k : ℕ}
    (hρ : ∀ j ≤ k, AnalyticOnNhd ℝ (ρ j) I) (hρ_ne : ∀ j ≤ k, ρ j x₀ ≠ 0) :
    analyticOrderAt (polyaBasis ρ x₀ k) x₀ = k := by
  have hcd : ∀ j ≤ k, ContDiffOn ℝ k (ρ j) I := fun j hj ↦
    ((hρ j hj).contDiffOn_of_completeSpace).of_le le_top
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (analyticOnNhd_polyaBasis hI_open hI_cvx hx₀ hρ x₀ hx₀)]
  refine ⟨fun i hi ↦ iteratedDeriv_polyaBasis_base_of_lt hI_open hI_cvx hx₀ hcd hi, ?_⟩
  rw [iteratedDeriv_polyaBasis_base_self hI_open hI_cvx hx₀ hcd]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hρ_ne j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Natural analytic vanishing order of `polyaBasis ρ x₀ k` at `x₀`. -/
theorem analyticOrderNatAt_polyaBasis_base {ρ : ℕ → ℝ → ℝ} {k : ℕ}
    (hρ : ∀ j ≤ k, AnalyticOnNhd ℝ (ρ j) I) (hρ_ne : ∀ j ≤ k, ρ j x₀ ≠ 0) :
    analyticOrderNatAt (polyaBasis ρ x₀ k) x₀ = k := by
  rw [analyticOrderNatAt, analyticOrderAt_polyaBasis_base hI_open hI_cvx hx₀ hρ hρ_ne]; rfl

/-- Quotient-derivative reduction shifts `PaperLib.ODE.polyaBasisTuple` by one index on `I`. -/
theorem quotientDerivSystem_polyaBasisTuple {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cont : ∀ j ≤ m, ContinuousOn (ρ j) I) (hρ0 : ∀ x ∈ I, ρ 0 x ≠ 0)
    (j : Fin m) {x : ℝ} (hx : x ∈ I) : quotientDerivSystem
      (polyaBasisTuple (m + 1) ρ x₀) j x = polyaBasisTuple m (fun i ↦ ρ (i + 1)) x₀ j x := by
  simp only [quotientDerivSystem_apply, polyaBasisTuple_apply, Fin.val_succ, Fin.val_zero,
    polyaBasis_zero]
  exact deriv_polyaTrunc_zero_polyaBasis hI_open hI_cvx hx₀
    (fun i _ hi2 ↦ hρ_cont i (by have := j.isLt; omega)) hρ0 hx

/-- **Explicit Wronskian product formula** for `polyaBasisTuple m ρ x₀` under sharp `C^{m-1-j}`
regularity: `smoothWronskian (polyaBasisTuple m ρ x₀) x = ∏ j : Fin m, (ρ j.1 x) ^ (m - j.1)`. -/
theorem smoothWronskian_polyaBasisTuple {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - 1 - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j < m, ∀ y ∈ I, ρ j y ≠ 0) {x : ℝ} (hx : x ∈ I) :
    smoothWronskian (polyaBasisTuple m ρ x₀) x = ∏ j : Fin m, (ρ j.val x) ^ (m - j.val) := by
  induction m generalizing ρ with
  | zero => simp
  | succ m ih =>
    have hu_cd : ∀ i : Fin (m + 1), ContDiffAt ℝ m (polyaBasisTuple (m + 1) ρ x₀ i) x := fun i ↦
      (contDiffOn_polyaBasis_sub hI_open hI_cvx hx₀ fun j hj ↦ by
        convert hρ_cd j (lt_of_le_of_lt hj i.isLt) using 2; omega).contDiffAt (hI_open.mem_nhds hx)
    rw [smoothWronskian_eq_pow_mul_quotientDeriv (polyaBasisTuple (m + 1) ρ x₀) hu_cd
      (hρ_ne 0 (Nat.succ_pos m) x hx), smoothWronskian_congr_nhds fun j ↦ eventuallyEq_of_mem
        (hI_open.mem_nhds hx) fun y hy ↦ quotientDerivSystem_polyaBasisTuple hI_open hI_cvx hx₀
          (fun i hi ↦ (hρ_cd i (Nat.lt_succ_of_le hi)).continuousOn)
          (hρ_ne 0 (Nat.succ_pos m)) j hy,
      ih (fun j hj ↦ (hρ_cd (j + 1) (Nat.succ_lt_succ hj)).of_le (Nat.cast_le.mpr (by omega)))
        (fun j hj ↦ hρ_ne (j + 1) (Nat.succ_lt_succ hj)), Fin.prod_univ_succ]
    simp [polyaBasisTuple_apply, Nat.succ_sub_succ]

/-- `polyaBasisTuple m ρ x₀` has nonvanishing leading principal Wronskians on `I`. -/
theorem hasNonvanishingWronskiansOn_polyaBasisTuple {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - 1 - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j < m, ∀ x ∈ I, ρ j x ≠ 0) :
    HasNonvanishingWronskiansOn (polyaBasisTuple m ρ x₀) I := by
  refine ⟨fun i x hx ↦ (contDiffOn_polyaBasis_sub hI_open hI_cvx hx₀ fun j hj ↦ by
      convert hρ_cd j (lt_of_le_of_lt hj i.isLt) using 2).contDiffAt (hI_open.mem_nhds hx),
    fun k hk x hx ↦ ?_⟩
  change smoothWronskian (polyaBasisTuple k ρ x₀) x ≠ 0
  rw [smoothWronskian_polyaBasisTuple hI_open hI_cvx hx₀ (fun j hj ↦ (hρ_cd j
    (lt_of_lt_of_le hj hk)).of_le (Nat.cast_le.mpr (by omega)))
    (fun j hj ↦ hρ_ne j (lt_of_lt_of_le hj hk)) hx]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hρ_ne j.val
      (lt_of_lt_of_le j.isLt hk) x hx)

/-- **Extended Complete Chebyshev property** of `polyaBasisTuple m ρ x₀` on `I`. -/
theorem isECTSystemOn_polyaBasisTuple {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - 1 - j : ℕ) (ρ j) I)
    (hρ_pos : ∀ j < m, ∀ x ∈ I, 0 < ρ j x) : IsECTSystemOn (polyaBasisTuple m ρ x₀) I := by
  refine ⟨(hasNonvanishingWronskiansOn_polyaBasisTuple hI_open hI_cvx hx₀ hρ_cd
    fun j hj x hx ↦ (hρ_pos j hj x hx).ne').1, fun k hk x hx ↦ ?_⟩
  change 0 < smoothWronskian (polyaBasisTuple k ρ x₀) x
  rw [smoothWronskian_polyaBasisTuple hI_open hI_cvx hx₀ (fun j hj ↦ (hρ_cd j
    (lt_of_lt_of_le hj hk)).of_le (Nat.cast_le.mpr (by omega)))
    (fun j hj x hx ↦ (hρ_pos j (lt_of_lt_of_le hj hk) x hx).ne') hx]
  exact Finset.prod_pos fun j _ ↦ pow_pos (hρ_pos j.val (lt_of_lt_of_le j.isLt hk) x hx) _

end OpenConvexBase

end DualityAndECT

/-! ### 4. Kernel Expansion, Pólya's Disconjugacy Theorem, Converse, and Witnesses -/

section KernelAndDisconjugacy

private lemma exists_Ioo_subset_of_convex {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I)
    {Z : Finset ℝ} (hZ_ne : Z.Nonempty) (hZ : ↑Z ⊆ I) : ∃ a b : ℝ, ↑Z ⊆ Ioo a b ∧ Ioo a b ⊆ I := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hI_open _ (hZ (Finset.min'_mem Z hZ_ne))
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hI_open _ (hZ (Finset.max'_mem Z hZ_ne))
  exact ⟨Z.min' hZ_ne - r₁ / 2, Z.max' hZ_ne + r₂ / 2,
    fun x hx ↦ ⟨by linarith [Z.min'_le x hx], by linarith [Z.le_max' x hx]⟩,
    Ioo_subset_Icc_self.trans (hI_cvx.ordConnected.out
      (hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      (hb₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)))⟩

/-- Karlin–Studden zero-multiplicity bound on an arbitrary open convex set `I : Set ℝ`. -/
theorem sum_zero_multiplicity_le_of_convex {n : ℕ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_cvx : Convex ℝ I) {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u I) {c : Fin n → ℝ} (hc : c ≠ 0) {Z : Finset ℝ}
    (hZ : ↑Z ⊆ I) (m : ℝ → ℕ)
    (hm : ∀ x ∈ Z, ∀ j < m x, iteratedDeriv j (fun t ↦ ∑ i, c i * u i t) x = 0) :
    ∑ x ∈ Z, m x ≤ n - 1 := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  · obtain ⟨a, b, hZ_ab, hab_I⟩ := exists_Ioo_subset_of_convex hI_open hI_cvx hZ_ne hZ
    exact (hu.mono hab_I).sum_zero_multiplicity_le hc hZ_ab m hm

/-- Karlin–Studden zero-count bound on an arbitrary open convex set `I : Set ℝ`. -/
theorem card_zeros_lt_of_convex {n : ℕ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_cvx : Convex ℝ I) {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u I) {c : Fin n → ℝ} (hc : c ≠ 0) {Z : Finset ℝ}
    (hZ : ↑Z ⊆ I) (hzero : ∀ x ∈ Z, (∑ i, c i * u i x) = 0) : Z.card < n := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · rcases n with _ | n
    · exact (hc (funext fun i ↦ Fin.elim0 i)).elim
    · exact Nat.succ_pos n
  · obtain ⟨a, b, hZ_ab, hab_I⟩ := exists_Ioo_subset_of_convex hI_open hI_cvx hZ_ne hZ
    exact (hu.mono hab_I).card_zeros_lt hc hZ_ab hzero

section OpenConvexKernel
variable {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I)
include hI_open hI_cvx

/-- **Downward constant-function recursion** for solutions of `polyaTrunc ρ m u = 0` on `I`. -/
theorem polyaTrunc_sub_Ico_eq_const {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I)
    (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {x : ℝ} (hx : x ∈ I) : polyaTrunc ρ (k - 1)
      (fun t ↦ u t - ∑ j ∈ Finset.Ico k m, polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j t) x =
      polyaTrunc ρ (k - 1) u x₀ := by
  have hbc : ∀ j < m, ContDiffOn ℝ m (polyaBasis ρ x₀ j) I := fun j hj ↦
    contDiffOn_polyaBasis_sub hI_open hI_cvx hx₀ fun i hi ↦ hρ_cd i (lt_of_le_of_lt hi hj)
  have hRc : ∀ l : ℕ, ContDiffOn ℝ m (fun t ↦ u t - ∑ j ∈ Finset.Ico l m,
      polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j t) I := fun l ↦ hu_cd.sub
    (ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul (hbc j (Finset.mem_Ico.mp hj).2))
  have hct : ∀ {l : ℕ} {f : ℝ → ℝ}, l < m → ContDiffOn ℝ m f I → (∀ t ∈ I,
      polyaTrunc ρ (l + 1) f t = 0) → ∀ t ∈ I, polyaTrunc ρ l f t = polyaTrunc ρ l f x₀ :=
    fun {l} {f} hlm hfc hfz t ht ↦ hI_open.is_const_of_deriv_eq_zero hI_cvx.isPreconnected
      ((contDiffOn_polyaTrunc (r := m - l) (hfc.of_le (Nat.cast_le.mpr (by omega))) hI_open
        (fun j hj ↦ (hρ_cd j (lt_of_le_of_lt hj hlm)).of_le (Nat.cast_le.mpr (by omega)))
        (fun j hj ↦ hρ_ne j (hj.trans hlm.le))).of_le (Nat.cast_le.mpr (by omega))
        |>.differentiableOn one_ne_zero)
      (fun y hy ↦ by have h := hfz y hy; rw [polyaTrunc_succ, div_eq_zero_iff] at h
                     exact h.resolve_right (hρ_ne (l + 1) hlm y hy)) ht hx₀
  suffices h : ∀ d ≤ m - k, ∀ t ∈ I, polyaTrunc ρ (m - d - 1) (fun s ↦ u s -
      ∑ j ∈ Finset.Ico (m - d) m, polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) t =
      polyaTrunc ρ (m - d - 1) u x₀ by simpa [Nat.sub_sub_self hkm] using h (m - k) le_rfl x hx
  intro d hd; induction d with
  | zero =>
    intro t ht; simpa [Finset.Ico_self] using hct (l := m - 1) (by omega) (hRc m)
      (fun y hy ↦ by simpa [Finset.Ico_self, show m - 1 + 1 = m by omega] using hu_sol y hy) t ht
  | succ d ih =>
    intro t ht; let l := m - (d + 1); have hlt : l < m := by omega
    have hstep : ∀ y ∈ I, polyaTrunc ρ l (fun s ↦ u s - ∑ j ∈ Finset.Ico l m,
        polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) y = 0 := fun y hy ↦ by
      have hico : Finset.Ico l m = insert l (Finset.Ico (l + 1) m) := by
        ext j; simp [Finset.mem_Ico]; omega
      rw [show (fun s ↦ u s - ∑ j ∈ Finset.Ico l m, polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) =
          (fun s ↦ u s - ∑ j ∈ Finset.Ico (l + 1) m, polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) -
            (fun s ↦ polyaTrunc ρ l u x₀ * polyaBasis ρ x₀ l s) from funext fun s ↦ by
          simp only [Pi.sub_apply]; rw [hico, Finset.sum_insert (by simp)]; ring,
        polyaTrunc_sub hI_open ((hRc (l + 1)).of_le (Nat.cast_le.mpr (by omega)))
          (contDiffOn_const.mul ((hbc l hlt).of_le (Nat.cast_le.mpr (by omega))))
          (fun i hi ↦ (hρ_cd i (lt_trans hi hlt)).of_le (Nat.cast_le.mpr (by omega)))
          (fun i hi ↦ hρ_ne i (le_trans hi.le hlt.le)) hy, polyaTrunc_const_mul,
        polyaTrunc_polyaBasis_self hI_open hI_cvx hx₀
          (fun i hi ↦ (hρ_cd i (lt_of_le_of_lt hi hlt)).continuousOn)
          (fun i hi ↦ hρ_ne i (le_trans hi hlt.le)) hy]
      have hp := ih (Nat.le_of_succ_le hd) y hy
      rw [show m - d - 1 = l by omega, show m - d = l + 1 by omega] at hp; linarith [hp]
    have hsc : ContDiffOn ℝ (l - 1 : ℕ) (∑ j ∈ Finset.Ico l m,
        fun s ↦ polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) I := by
      rw [show (∑ j ∈ Finset.Ico l m, fun s ↦ polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) =
          fun s ↦ ∑ j ∈ Finset.Ico l m, polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s from
        funext fun s ↦ Finset.sum_apply _ _ _]
      exact ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul
        ((hbc j (Finset.mem_Ico.mp hj).2).of_le (Nat.cast_le.mpr (by omega)))
    rw [show m - (d + 1) = l from rfl, hct (l := l - 1) (by omega) (hRc l)
        (fun y hy ↦ by simpa [show l - 1 + 1 = l by omega] using hstep y hy) t ht,
      show (fun s ↦ u s - ∑ j ∈ Finset.Ico l m, polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) =
        u - ∑ j ∈ Finset.Ico l m, (fun s ↦ polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j s) from
        funext fun s ↦ by simp [Finset.sum_apply],
      polyaTrunc_sub hI_open (hu_cd.of_le (Nat.cast_le.mpr (by omega))) hsc
        (fun i hi ↦ (hρ_cd i (by omega)).of_le (Nat.cast_le.mpr (by omega)))
        (fun i hi ↦ hρ_ne i (by omega)) hx₀,
      polyaTrunc_sum (Finset.Ico l m) hI_open (fun j hj ↦ contDiffOn_const.mul
        ((hbc j (Finset.mem_Ico.mp hj).2).of_le (Nat.cast_le.mpr (by omega))))
        (fun i hi ↦ (hρ_cd i (by omega)).of_le (Nat.cast_le.mpr (by omega)))
        (fun i hi ↦ hρ_ne i (by omega)) hx₀,
      Finset.sum_eq_zero fun j hj ↦ by
        have hlj := (Finset.mem_Ico.mp hj).1; have hjm := (Finset.mem_Ico.mp hj).2
        rw [polyaTrunc_const_mul, polyaTrunc_polyaBasis_eval_base hI_open hI_cvx hx₀ j (l - 1)
          (fun i hi ↦ (hρ_cd i (by omega)).continuousOn) (fun i hi ↦ hρ_ne i (by omega)),
          ite_eq_right_iff.mpr (by omega), mul_zero], sub_zero]

/-- **Kernel expansion theorem**: every `C^m` solution of `polyaTrunc ρ m u = 0` on open convex
`I` expands in the Trench–Frobenius basis anchored at `x₀ ∈ I`. -/
theorem eq_sum_polyaBasis_of_polyaTrunc_eq_zero {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I)
    (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0) {x : ℝ} (hx : x ∈ I) :
    u x = ∑ k : Fin m, polyaTrunc ρ k.val u x₀ * polyaBasis ρ x₀ k.val x := by
  cases m with
  | zero =>
    have h0 := hu_sol x hx; rw [polyaTrunc_zero, div_eq_zero_iff] at h0
    simpa using h0.resolve_right (hρ_ne 0 le_rfl x hx)
  | succ m =>
    have hk1 := polyaTrunc_sub_Ico_eq_const hI_open hI_cvx hx₀ hρ_cd hρ_ne hu_cd hu_sol
      (k := 1) le_rfl (Nat.succ_pos m) hx
    simp only [Nat.sub_self, polyaTrunc_zero] at hk1
    have hmul := congrArg (ρ 0 x * ·) hk1
    rw [mul_div_cancel₀ _ (hρ_ne 0 (Nat.zero_le _) x hx)] at hmul
    have htail : ∑ k : Fin m, polyaTrunc ρ k.succ.val u x₀ * polyaBasis ρ x₀ k.succ.val x =
        ∑ j ∈ Finset.Ico 1 (m + 1), polyaTrunc ρ j u x₀ * polyaBasis ρ x₀ j x := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Nat.add_comm]
    rw [Fin.sum_univ_succ, Fin.val_zero, polyaBasis_zero, polyaTrunc_zero, htail]; linarith

/-- **Uniqueness of kernel expansion coefficients** via `polyaTrunc` evaluation at `x₀`. -/
theorem eq_polyaTrunc_of_eq_sum_polyaBasis {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - 1 : ℕ) (ρ j) I)
    (hρ_ne : ∀ j < m, ∀ x ∈ I, ρ j x ≠ 0) {u : ℝ → ℝ} {c : Fin m → ℝ}
    (hu_eq : ∀ x ∈ I, u x = ∑ k : Fin m, c k * polyaBasis ρ x₀ k.val x) (k : Fin m) :
    c k = polyaTrunc ρ k.val u x₀ := by
  have hbc : ∀ j : Fin m, ContDiffOn ℝ k.val (polyaBasis ρ x₀ j.val) I := fun j ↦
    (contDiffOn_polyaBasis hI_open hI_cvx hx₀ fun i hi ↦
      hρ_cd i (lt_of_le_of_lt hi j.isLt)).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt k.isLt))
  rw [polyaTrunc_eqOn_of_isOpen hI_open hu_eq (fun _ _ _ _ ↦ rfl) hx₀,
    show (fun t ↦ ∑ j : Fin m, c j * polyaBasis ρ x₀ j.val t) =
      ∑ j : Fin m, (fun t ↦ c j * polyaBasis ρ x₀ j.val t) by ext t; simp,
    polyaTrunc_sum Finset.univ hI_open (fun j _ ↦ contDiffOn_const.mul (hbc j))
      (fun i hi ↦ (hρ_cd i (lt_trans hi k.isLt)).of_le (Nat.cast_le.mpr (by omega)))
      (fun i hi ↦ hρ_ne i (lt_trans hi k.isLt)) hx₀, Finset.sum_eq_single k]
  · rw [polyaTrunc_const_mul, polyaTrunc_polyaBasis_eval_base hI_open hI_cvx hx₀ k.val k.val
      (fun i hi ↦ (hρ_cd i (by omega)).continuousOn) (fun i hi ↦ hρ_ne i (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
  · intro j _ hjk
    rw [polyaTrunc_const_mul, polyaTrunc_polyaBasis_eval_base hI_open hI_cvx hx₀ j.val k.val
      (fun i hi ↦ (hρ_cd i (by omega)).continuousOn) (fun i hi ↦ hρ_ne i (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ (Fin.val_ne_of_ne hjk h).elim), mul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Every `C^m` solution of `polyaTrunc ρ m u = 0` on open convex `I` with analytic nonvanishing
weights is real-analytic on `I`. -/
theorem analyticOnNhd_of_polyaTrunc_eq_zero {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ : ∀ j < m, AnalyticOnNhd ℝ (ρ j) I) (hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0)
    {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I) (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0) :
    AnalyticOnNhd ℝ u I := fun x₀ hx₀ ↦ by
  have hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I := fun j hj ↦
    ((hρ j hj).contDiffOn_of_completeSpace).of_le le_top
  exact (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ analyticAt_const.mul
    (analyticOnNhd_polyaBasis hI_open hI_cvx hx₀
      (fun j hj ↦ hρ j (lt_of_le_of_lt hj k.isLt)) x₀ hx₀)).congr
    (eventuallyEq_of_mem (hI_open.mem_nhds hx₀) fun t ht ↦
      eq_sum_polyaBasis_of_polyaTrunc_eq_zero hI_open hI_cvx hx₀ hρ_cd hρ_ne hu_cd hu_sol ht).symm

private lemma polyaTrunc_sol_coeff_ne_zero {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I)
    (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hux₀ : u x₀ ≠ 0) :
    (fun k : Fin m ↦ polyaTrunc ρ k.val u x₀) ≠ 0 := fun hc ↦ hux₀ (by
  rw [eq_sum_polyaBasis_of_polyaTrunc_eq_zero hI_open hI_cvx hx₀ hρ_cd hρ_ne hu_cd hu_sol hx₀]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [congrFun hc k])

private lemma polyaTrunc_sol_card_lt {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I)
    (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hux₀ : u x₀ ≠ 0)
    {Z : Finset ℝ} (hZ : ↑Z ⊆ {x ∈ I | u x = 0}) : Z.card < m :=
  card_zeros_lt_of_convex hI_open hI_cvx
    (hasNonvanishingWronskiansOn_polyaBasisTuple hI_open hI_cvx hx₀
      (fun j hj ↦ (hρ_cd j hj).of_le (Nat.cast_le.mpr (by omega)))
      (fun j hj ↦ hρ_ne j hj.le))
    (polyaTrunc_sol_coeff_ne_zero hI_open hI_cvx hρ_cd hρ_ne hu_cd hu_sol hx₀ hux₀)
    (hZ.trans fun _ hx ↦ hx.1) fun x hx ↦ by
      rw [show (∑ i : Fin m, polyaTrunc ρ i.val u x₀ * polyaBasisTuple m ρ x₀ i x) =
        ∑ k : Fin m, polyaTrunc ρ k.val u x₀ * polyaBasis ρ x₀ k.val x from rfl,
        ← eq_sum_polyaBasis_of_polyaTrunc_eq_zero hI_open hI_cvx hx₀ hρ_cd hρ_ne hu_cd hu_sol
          (hZ hx).1]; exact (hZ hx).2

/-- A nontrivial `C^m` solution of `polyaTrunc ρ m u = 0` on open convex `I` has finitely many
zeros in `I`. -/
theorem finite_zeroSet_of_polyaTrunc_eq_zero {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I)
    (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0) (hu_ne : ∃ x ∈ I, u x ≠ 0) :
    {x ∈ I | u x = 0}.Finite := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hu_ne; by_contra hinf
  obtain ⟨Z, hZ_sub, _⟩ := Set.Infinite.exists_subset_card_eq hinf m
  have := polyaTrunc_sol_card_lt hI_open hI_cvx hρ_cd hρ_ne hu_cd hu_sol hx₀ hux₀ hZ_sub; omega

/-- A nontrivial `C^m` solution of `polyaTrunc ρ m u = 0` on open convex `I` has at most `m - 1`
zeros in `I`. -/
theorem ncard_zeroSet_le_of_polyaTrunc_eq_zero {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I)
    (hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I)
    (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0) (hu_ne : ∃ x ∈ I, u x ≠ 0) :
    {x ∈ I | u x = 0}.ncard ≤ m - 1 := by
  have hfin := finite_zeroSet_of_polyaTrunc_eq_zero hI_open hI_cvx hρ_cd hρ_ne hu_cd hu_sol hu_ne
  obtain ⟨x₀, hx₀, hux₀⟩ := hu_ne
  have hlt := polyaTrunc_sol_card_lt hI_open hI_cvx hρ_cd hρ_ne hu_cd hu_sol hx₀ hux₀
    (Z := hfin.toFinset) fun x hx ↦ hfin.mem_toFinset.mp hx
  rw [Set.ncard_def, hfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]; omega

/-- **Pólya's analytic zero-multiplicity bound**: for nontrivial `u` solving `polyaTrunc ρ m u = 0`
on open convex `I` with analytic positive `ρ j`, `∑ x ∈ Z, analyticOrderNatAt u x ≤ m - 1`. -/
theorem sum_analyticOrderNatAt_le_of_polyaTrunc_eq_zero {ρ : ℕ → ℝ → ℝ} {m : ℕ}
    (hρ : ∀ j ≤ m, AnalyticOnNhd ℝ (ρ j) I) (hρ_pos : ∀ j ≤ m, ∀ x ∈ I, 0 < ρ j x)
    {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ m u I) (hu_sol : ∀ x ∈ I, polyaTrunc ρ m u x = 0)
    (hu_ne : ∃ x ∈ I, u x ≠ 0) {Z : Finset ℝ} (hZ : ↑Z ⊆ I) :
    ∑ x ∈ Z, analyticOrderNatAt u x ≤ m - 1 := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hu_ne
  have hρ_ne : ∀ j ≤ m, ∀ x ∈ I, ρ j x ≠ 0 := fun j hj x hx ↦ (hρ_pos j hj x hx).ne'
  have hρ_cd : ∀ j < m, ContDiffOn ℝ (m - j : ℕ) (ρ j) I := fun j hj ↦
    ((hρ j hj.le).contDiffOn_of_completeSpace).of_le le_top
  have hu_an := analyticOnNhd_of_polyaTrunc_eq_zero hI_open hI_cvx (fun j hj ↦ hρ j hj.le)
    hρ_ne hu_cd hu_sol
  refine sum_zero_multiplicity_le_of_convex hI_open hI_cvx
    (isECTSystemOn_polyaBasisTuple hI_open hI_cvx hx₀
      (fun j hj ↦ (hρ_cd j hj).of_le (Nat.cast_le.mpr (by omega)))
      (fun j hj ↦ hρ_pos j hj.le)).hasNonvanishingWronskiansOn
    (polyaTrunc_sol_coeff_ne_zero hI_open hI_cvx hρ_cd hρ_ne hu_cd hu_sol hx₀ hux₀) hZ
    (fun x ↦ analyticOrderNatAt u x) fun x hx j hj ↦ ?_
  have hxI : x ∈ I := hZ hx
  have htop : analyticOrderAt u x ≠ ⊤ := hu_an.analyticOrderAt_ne_top_of_isPreconnected
    hI_cvx.isPreconnected hx₀ hxI
    ((hu_an x₀ hx₀).analyticOrderAt_eq_zero.mpr hux₀ |>.symm ▸ by simp)
  have hu_van : iteratedDeriv j u x = 0 := ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (hu_an x hxI)).mp (Order.add_one_le_of_lt (lt_of_lt_of_eq (Nat.cast_lt.mpr hj)
      (Nat.cast_analyticOrderNatAt htop)))) j (Nat.lt_succ_self j)
  simpa [polyaBasisTuple_apply] using ((eventuallyEq_of_mem (hI_open.mem_nhds hxI) fun t ht ↦
    eq_sum_polyaBasis_of_polyaTrunc_eq_zero hI_open hI_cvx hx₀ hρ_cd hρ_ne hu_cd hu_sol
      ht).iteratedDeriv_eq j).symm.trans hu_van

end OpenConvexKernel

/-- Pólya's Wronskian weight sequence `W_{k + 1} * W_{k - 1} / W_k ^ 2` (`k < m`), `1` (`k ≥ m`). -/
@[expose] noncomputable def polyaWeightOfECT {m : ℕ} (v : Fin m → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if hk : k < m then
    smoothWronskian (fun i : Fin (k + 1) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) x *
      smoothWronskian (fun i : Fin (k - 1) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) x /
      (smoothWronskian (fun i : Fin k ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hk.le⟩) x) ^ 2
  else 1

theorem polyaWeightOfECT_def {m : ℕ} (v : Fin m → ℝ → ℝ) (k : ℕ) (x : ℝ) :
    polyaWeightOfECT v k x = if hk : k < m then
      smoothWronskian (fun i : Fin (k + 1) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) x *
        smoothWronskian (fun i : Fin (k - 1) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) x /
        (smoothWronskian (fun i : Fin k ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hk.le⟩) x) ^ 2
    else 1 := rfl

@[simp, grind =] theorem polyaWeightOfECT_of_ge {m : ℕ} (v : Fin m → ℝ → ℝ) {k : ℕ} (hk : m ≤ k)
    (x : ℝ) : polyaWeightOfECT v k x = 1 := dite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hk h).elim

/-- Strict positivity of `PaperLib.ODE.polyaWeightOfECT v` on `I` for an ECT system `v`. -/
theorem polyaWeightOfECT_pos {m : ℕ} {v : Fin m → ℝ → ℝ} {I : Set ℝ} (hv : IsECTSystemOn v I)
    (k : ℕ) {x : ℝ} (hx : x ∈ I) : 0 < polyaWeightOfECT v k x := by
  by_cases hk : k < m
  · simp only [polyaWeightOfECT_def, hk, ↓reduceDIte]
    exact div_pos (mul_pos (hv.2 (k + 1) hk x hx) (hv.2 (k - 1) (by omega) x hx))
      (sq_pos_of_pos (hv.2 k hk.le x hx))
  · rw [polyaWeightOfECT_of_ge v (not_lt.mp hk) x]; exact one_pos

private theorem contDiffOn_iteratedDeriv_of_isOpen {k r : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ (k + r : ℕ) f I) : ContDiffOn ℝ r (iteratedDeriv k f) I := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    simp_rw [iteratedDeriv_succ']
    exact ih (hf.deriv_of_isOpen hI (by norm_cast; omega))

private theorem contDiffOn_smoothWronskian {n r : ℕ} {w : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hw : ∀ i, ContDiffOn ℝ (n - 1 + r : ℕ) (w i) I) :
    ContDiffOn ℝ r (smoothWronskian w) I := by
  rw [show smoothWronskian w = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, iteratedDeriv (σ i : ℕ) (w i) x by
    ext x; simp [smoothWronskian_def, smoothWronskianMatrix_def, Matrix.det_apply'] ]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ ?_)
  have hle := Nat.le_pred_of_lt (σ i).isLt
  exact contDiffOn_iteratedDeriv_of_isOpen hI ((hw i).of_le (Nat.cast_le.mpr (by omega)))

/-- Sharp `C^{m - k}` regularity of `PaperLib.ODE.polyaWeightOfECT v k` on open `I`
(`v` a `C^m` ECT). -/
theorem contDiffOn_polyaWeightOfECT {m : ℕ} {v : Fin m → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hv : IsECTSystemOn v I) (hv_cd : ∀ i, ContDiffOn ℝ m (v i) I) (k : ℕ) :
    ContDiffOn ℝ (m - k : ℕ) (polyaWeightOfECT v k) I := by
  by_cases hk : k < m
  · have hW : ∀ (r : ℕ) (hr : r ≤ k + 1), ContDiffOn ℝ (m - k : ℕ)
        (smoothWronskian (fun i : Fin r ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)) I :=
      fun r hr ↦ contDiffOn_smoothWronskian hI fun i ↦ (hv_cd _).of_le (Nat.cast_le.mpr (by omega))
    exact (((hW (k + 1) le_rfl).mul (hW (k - 1) (by omega))).div ((hW k (by omega)).pow 2)
      fun x hx ↦ pow_ne_zero 2 (hv.2 k hk.le x hx).ne').congr fun x _ ↦ by
        simp [polyaWeightOfECT_def, hk]
  · exact contDiffOn_const.congr fun x _ ↦ polyaWeightOfECT_of_ge v (not_lt.mp hk) x

private lemma polyaWeightOfECT_shift {m : ℕ} {v : Fin (m + 1) → ℝ → ℝ} {I : Set ℝ}
    (hv : IsECTSystemOn v I) (j : ℕ) (hj : j < m) {x : ℝ} (hx : x ∈ I) :
    polyaWeightOfECT (quotientDerivSystem v) j x = polyaWeightOfECT v (j + 1) x := by
  simp only [polyaWeightOfECT_def, hj, Nat.succ_lt_succ hj, ↓reduceDIte]
  have hv0 : v 0 x ≠ 0 := (by simpa using hv.2 1 (Nat.succ_pos m) x hx : 0 < v 0 x).ne'
  have hprefix : ∀ (r : ℕ) (hr : r ≤ m), smoothWronskian
      (fun i : Fin (r + 1) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr)⟩) x =
      (v 0 x) ^ (r + 1) * smoothWronskian
        (fun i : Fin r ↦ quotientDerivSystem v ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) x := fun r hr ↦
    (smoothWronskian_eq_pow_mul_quotientDeriv
      (fun i : Fin (r + 1) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr)⟩)
      (fun i ↦ (hv.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr)⟩ x hx).of_le
        (Nat.cast_le.mpr hr)) hv0).trans
      (congrArg (_ * ·) (smoothWronskian_congr_nhds fun _ ↦ .of_forall fun _ ↦ rfl))
  have h0 : smoothWronskian (fun i : Fin (j + 1 - 1) ↦
      v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) x = (v 0 x) ^ j * smoothWronskian
        (fun i : Fin (j -
            1) ↦ quotientDerivSystem v ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩) x := by
    cases j with | zero => simp | succ j' => simpa using hprefix j' (by omega)
  rw [hprefix (j + 1) hj, hprefix j hj.le, h0]; field_simp [hv0]
  rw [mul_assoc _ (v 0 x ^ (j + 1 + 1)) (v 0 x ^ j), ← pow_add, ← pow_mul,
    show j + 1 + 1 + j = (j + 1) * 2 by omega]

private lemma polyaWeightOfECT_zero {m : ℕ} (v : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    polyaWeightOfECT v 0 x = v 0 x := by
  simp [polyaWeightOfECT_def, smoothWronskian_one, smoothWronskian_zero]

private lemma polyaTrunc_polyaWeightOfECT_eq_div :
    ∀ (m : ℕ) {I : Set ℝ} (_hI : IsOpen I) {v : Fin m → ℝ → ℝ} (_hv : IsECTSystemOn v I)
      {k : ℕ} (hk : k < m) {f : ℝ → ℝ} {x : ℝ} (_hx : x ∈ I) (_hf : ContDiffAt ℝ k f x),
      polyaTrunc (polyaWeightOfECT v) k f x =
        smoothWronskian (Fin.snoc (fun i : Fin k ↦ v ⟨i.val, lt_trans i.isLt hk⟩) f) x /
          smoothWronskian (fun i : Fin (k + 1) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) x
  | 0, _, _, _, _, _, hk, _, _, _, _ => (Nat.not_lt_zero _ hk).elim
  | m + 1, _, _, _, _, 0, hk, f, x, _, _ => by
    have h0_last : (0 : Fin 1) = Fin.last 0 := rfl
    rw [polyaTrunc_zero, polyaWeightOfECT_zero, smoothWronskian_one, smoothWronskian_one,
      h0_last, Fin.snoc_last]; rfl
  | m + 1, I, hI, v, hv, k + 1, hk, f, x, hx, hf => by
    have h0_ne : ∀ y ∈ I, v 0 y ≠ 0 := fun y hy ↦
      (by simpa using hv.2 1 (Nat.succ_pos m) y hy : 0 < v 0 y).ne'
    have hderiv_eq : deriv (polyaTrunc (polyaWeightOfECT v) 0 f) =ᶠ[𝓝 x]
        fun t ↦ deriv (fun s ↦ f s / v 0 s) t :=
      (.of_forall fun s ↦ by rw [polyaTrunc_zero, polyaWeightOfECT_zero] :
        polyaTrunc (polyaWeightOfECT v) 0 f =ᶠ[𝓝 x] fun s ↦ f s / v 0 s).eventually_nhds.mono
          fun t (ht : _ =ᶠ[𝓝 t] _) ↦ ht.deriv_eq
    have htrunc_eq := (polyaTrunc_eqOn_of_isOpen hI (u := deriv (fun s ↦ f s / v 0 s))
      (v := deriv (fun s ↦ f s / v 0 s)) (fun _ _ ↦ rfl) (fun j hj t ht ↦
        (polyaWeightOfECT_shift hv j (lt_of_le_of_lt hj
          (Nat.lt_of_succ_lt_succ hk)) ht).symm) hx).symm
    have hkm : k + 1 ≤ m := Nat.lt_succ_iff.mp hk
    have hf_div : ContDiffAt ℝ k (deriv (fun s ↦ f s / v 0 s)) x := by
      have hd : ContDiffAt ℝ k (deriv (f / v 0)) x := by
        simpa using (hf.div ((hv.1 0 x hx).of_le (Nat.cast_le.mpr hkm))
          (h0_ne x hx)).derivWithin (m := (k : ℕ)) (by norm_cast)
      rwa [show deriv (f / v 0) = deriv (fun s ↦ f s / v 0 s) from
        congrArg deriv (funext fun _ ↦ rfl)] at hd
    rw [polyaTrunc_one_add, (eventuallyEq_polyaTrunc_eq hderiv_eq k).eq_of_nhds, ← htrunc_eq,
      polyaTrunc_polyaWeightOfECT_eq_div m hI hv.quotientDerivSystem
        (Nat.lt_of_succ_lt_succ hk) hx hf_div]
    have h0_cs : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
    have hnum := smoothWronskian_eq_pow_mul_quotientDeriv
      (Fin.snoc (fun i : Fin (k + 1) ↦ v ⟨i.val, lt_trans i.isLt hk⟩) f)
      (Fin.lastCases (by simpa using hf) fun j ↦ by
        simpa using (hv.1 ⟨j.val, lt_trans j.isLt hk⟩ x hx).of_le (Nat.cast_le.mpr hkm))
      (by rw [h0_cs, Fin.snoc_castSucc]; exact h0_ne x hx)
    have hden := smoothWronskian_eq_pow_mul_quotientDeriv
      (fun i : Fin (k + 2) ↦ v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
      (fun i ↦ (hv.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ x hx).of_le (Nat.cast_le.mpr hkm))
      (h0_ne x hx)
    have hnum_q : smoothWronskian (quotientDerivSystem
        (Fin.snoc (fun i : Fin (k + 1) ↦ v ⟨i.val, lt_trans i.isLt hk⟩) f)) x =
        smoothWronskian (Fin.snoc (fun i : Fin k ↦ quotientDerivSystem v ⟨i.val, lt_trans i.isLt
          (Nat.lt_of_succ_lt_succ hk)⟩) (deriv (fun s ↦ f s / v 0 s))) x :=
      smoothWronskian_congr_nhds (Fin.lastCases (.of_forall fun _ ↦ by
          rw [quotientDerivSystem_apply, Fin.snoc_last, Fin.succ_last, Fin.snoc_last,
            h0_cs, Fin.snoc_castSucc]; rfl) fun j ↦ .of_forall fun _ ↦ by
          rw [quotientDerivSystem_apply, Fin.snoc_castSucc, quotientDerivSystem_apply,
            ← Fin.castSucc_succ, Fin.snoc_castSucc, h0_cs, Fin.snoc_castSucc]; rfl)
    have hden_q : smoothWronskian (quotientDerivSystem (fun i : Fin (k + 2) ↦
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) x = smoothWronskian (fun i : Fin (k + 1) ↦
          quotientDerivSystem v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.lt_of_succ_lt_succ hk)⟩) x :=
      smoothWronskian_congr_nhds fun _ ↦ .of_forall fun _ ↦ rfl
    rw [hnum, hden, hnum_q, hden_q, show Fin.snoc (α := fun _ : Fin (k + 2) ↦ ℝ → ℝ)
        (fun i : Fin (k + 1) ↦ v ⟨i.val, lt_trans i.isLt hk⟩) f (0 : Fin (k + 2)) x = v 0 x by
          rw [h0_cs, Fin.snoc_castSucc]; rfl,
      show v ⟨(0 : Fin (k + 2)).val, Nat.lt_of_lt_of_le (Fin.isLt 0) hk⟩ x = v 0 x from rfl]
    exact (mul_div_mul_left _ _ (pow_ne_zero (k + 2) (h0_ne x hx))).symm

/-- **Pólya's converse Wronskian factorization**: if `v : Fin m → ℝ → ℝ` is an ECT system on an
open set `I`, then `polyaTrunc (polyaWeightOfECT v) m (v i) x = 0` for all `i : Fin m`, `x ∈ I`. -/
theorem polyaTrunc_polyaWeightOfECT_eq_zero {m : ℕ} {v : Fin m → ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hv : IsECTSystemOn v I) (i : Fin m) {x : ℝ} (hx : x ∈ I) :
    polyaTrunc (polyaWeightOfECT v) m (v i) x = 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hconst : EqOn (polyaTrunc (polyaWeightOfECT v) m (v i))
        (fun _ ↦ if i.val = m then 1 else 0) I := fun t ht ↦ by
      rw [polyaTrunc_polyaWeightOfECT_eq_div (m + 1) hI hv (Nat.lt_succ_self m) ht (hv.1 i t ht)]
      by_cases him : i.val = m
      · have hsnoc : Fin.snoc (fun j : Fin m ↦ v ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self m)⟩)
            (v i) = v := by
          ext j s; refine Fin.lastCases ?_ (fun k ↦ by rw [Fin.snoc_castSucc]; rfl) j
          rw [Fin.snoc_last, show i = Fin.last m from Fin.ext him]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h him).elim), hsnoc,
          div_self (hv.2 (m + 1) le_rfl t ht).ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ (him h).elim)]
        have him' : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him
        have hzero : smoothWronskian (Fin.snoc (fun j : Fin m ↦ v ⟨j.val, lt_trans j.isLt
            (Nat.lt_succ_self m)⟩) (v i)) t = 0 := by
          rw [smoothWronskian_def]; exact Matrix.det_zero_of_column_eq
            (i := ⟨i.val, Nat.lt_succ_of_lt him'⟩) (j := Fin.last m)
            (Fin.ne_of_lt (Fin.mk_lt_mk.mpr him')) fun r ↦ by
              simp only [smoothWronskianMatrix_apply]
              rw [show (⟨i.val, Nat.lt_succ_of_lt him'⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.val, him'⟩
                from rfl, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hzero, zero_div]
    rw [polyaTrunc_succ, (eventuallyEq_of_mem (hI.mem_nhds hx) hconst).deriv_eq, deriv_const,
      zero_div]

/-- Unit-weight Taylor benchmark: `polyaBasis (fun _ _ ↦ 1) x₀ k x = (x - x₀) ^ k / k!`. -/
theorem polyaBasis_const_one (x₀ : ℝ) (k : ℕ) (x : ℝ) :
    polyaBasis (fun _ _ ↦ (1 : ℝ)) x₀ k x = (x - x₀) ^ k / (k.factorial : ℝ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [polyaBasis_succ, one_mul, show (∫ t in x₀..x, polyaBasis (fun j ↦ (fun (_ : ℕ)
        (_ : ℝ) ↦ (1 : ℝ)) (j + 1)) x₀ k t) = ∫ t in x₀..x, (t - x₀) ^ k / (k.factorial : ℝ)
        from intervalIntegral.integral_congr fun t _ ↦ ih t, intervalIntegral.integral_div,
      show (∫ t in x₀..x, (t - x₀) ^ k) = ∫ t in x₀..x, (fun s : ℝ ↦ s ^ k) (t - x₀) from rfl,
      intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ k) x₀, integral_pow, sub_self,
      zero_pow (Nat.succ_ne_zero k), sub_zero, div_div, Nat.factorial_succ]; push_cast; ring

/-- Unit-weight quasi-derivatives recover `iteratedDeriv`. -/
theorem polyaTrunc_const_one (k : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    polyaTrunc (fun _ _ ↦ (1 : ℝ)) k u x = iteratedDeriv k u x := by
  induction k generalizing x with
  | zero => rw [polyaTrunc_zero, iteratedDeriv_zero, div_one]
  | succ k ih => rw [polyaTrunc_succ, funext ih, ← iteratedDeriv_succ, div_one]

/-- Unit-weight Trench–Frobenius bases form an ECT system on `Set.univ`. -/
theorem isECTSystemOn_polyaBasisTuple_const_one (m : ℕ) (x₀ : ℝ) :
    IsECTSystemOn (polyaBasisTuple m (fun _ _ ↦ (1 : ℝ)) x₀) Set.univ :=
  isECTSystemOn_polyaBasisTuple isOpen_univ convex_univ (mem_univ x₀)
    (fun _ _ ↦ contDiffOn_const) fun _ _ _ _ ↦ one_pos

/-- Oscillatory sharpness witness `x ↦ Real.sin (x - π / 4)` solving `u'' + u = 0`. -/
@[expose] noncomputable def disconjugacyOscWitness (x : ℝ) : ℝ := Real.sin (x - Real.pi / 4)

theorem disconjugacyOscWitness_def (x : ℝ) :
    disconjugacyOscWitness x = Real.sin (x - Real.pi / 4) := rfl

@[simp, grind =] theorem disconjugacyOscWitness_apply (x : ℝ) :
    disconjugacyOscWitness x = Real.sin (x - Real.pi / 4) := rfl

/-- Sharpness witness: no positive `C^2` Pólya factorization of order `2` annihilates
`disconjugacyOscWitness` on `Ioo 0 (2 * Real.pi)`. -/
theorem not_exists_polyaFactorization_sin_sub :
    ¬ ∃ ρ : ℕ → ℝ → ℝ, (∀ j ≤ 2, ContDiffOn ℝ 2 (ρ j) (Ioo 0 (2 * Real.pi))) ∧
        (∀ j ≤ 2, ∀ x ∈ Ioo 0 (2 * Real.pi), 0 < ρ j x) ∧
        (∀ x ∈ Ioo 0 (2 * Real.pi), polyaTrunc ρ 2 disconjugacyOscWitness x = 0) := by
  rintro ⟨ρ, hρ_cd, hρ_pos, hsol⟩
  have hcd : ∀ j < 2, ContDiffOn ℝ (2 - j : ℕ) (ρ j) (Ioo 0 (2 * Real.pi)) := fun j hj ↦
    (hρ_cd j hj.le).of_le (Nat.cast_le.mpr (Nat.sub_le 2 j))
  have hne : ∃ x ∈ Ioo 0 (2 * Real.pi), disconjugacyOscWitness x ≠ 0 :=
    ⟨3 * Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, by
      simp [show 3 * Real.pi / 4 - Real.pi / 4 = Real.pi / 2 by ring]⟩
  have hfin := finite_zeroSet_of_polyaTrunc_eq_zero isOpen_Ioo (convex_Ioo 0 (2 * Real.pi)) hcd
    (fun j hj x hx ↦ (hρ_pos j hj x hx).ne') ((contDiff_id.sub contDiff_const).sin).contDiffOn
    hsol hne
  have hle := ncard_zeroSet_le_of_polyaTrunc_eq_zero isOpen_Ioo (convex_Ioo 0 (2 * Real.pi)) hcd
    (fun j hj x hx ↦ (hρ_pos j hj x hx).ne') ((contDiff_id.sub contDiff_const).sin).contDiffOn
    hsol hne
  have hcard_le := Set.ncard_le_ncard (s := {Real.pi / 4, 5 * Real.pi / 4}) (fun x hx ↦ by
    rcases hx with rfl | rfl
    · exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
    · exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, by
        simp [show 5 * Real.pi / 4 - Real.pi / 4 = Real.pi by ring]⟩) hfin
  rw [Set.ncard_pair (by linarith [Real.pi_pos])] at hcard_le; omega

/-- No positive `C^2` Pólya factorization of order `2` annihilates both `Real.sin` and `Real.cos`
on `Ioo 0 (2 * Real.pi)`. -/
theorem not_exists_polyaFactorization_sin_cos :
    ¬ ∃ ρ : ℕ → ℝ → ℝ, (∀ j ≤ 2, ContDiffOn ℝ 2 (ρ j) (Ioo 0 (2 * Real.pi))) ∧
        (∀ j ≤ 2, ∀ x ∈ Ioo 0 (2 * Real.pi), 0 < ρ j x) ∧
        (∀ x ∈ Ioo 0 (2 * Real.pi), polyaTrunc ρ 2 Real.sin x = 0) ∧
        (∀ x ∈ Ioo 0 (2 * Real.pi), polyaTrunc ρ 2 Real.cos x = 0) := by
  rintro ⟨ρ, hρ_cd, hρ_pos, hsin, hcos⟩
  refine not_exists_polyaFactorization_sin_sub ⟨ρ, hρ_cd, hρ_pos, fun x hx ↦ ?_⟩
  rw [show disconjugacyOscWitness = (fun t ↦ Real.cos (Real.pi / 4) * Real.sin t) -
      (fun t ↦ Real.sin (Real.pi / 4) * Real.cos t) by
        ext t; simp [disconjugacyOscWitness, Real.sin_sub]; ring,
    polyaTrunc_sub isOpen_Ioo (contDiffOn_const.mul Real.contDiff_sin.contDiffOn)
      (contDiffOn_const.mul Real.contDiff_cos.contDiffOn)
      (fun j hj ↦ (hρ_cd j hj.le).of_le (Nat.cast_le.mpr (Nat.sub_le 2 j)))
      (fun j hj y hy ↦ (hρ_pos j hj.le y hy).ne') hx,
    polyaTrunc_const_mul, polyaTrunc_const_mul, hsin x hx, hcos x hx]; ring

end KernelAndDisconjugacy

end PaperLib.ODE
