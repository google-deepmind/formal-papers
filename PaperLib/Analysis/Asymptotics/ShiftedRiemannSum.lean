module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Shifted Riemann Sums and First-Order Euler–Maclaurin Asymptotics

Building on `bernoulliFun` (`Mathlib.NumberTheory.ZetaValues`) and `Asymptotics.periodicBernoulli`
(`PaperLib.Analysis.Asymptotics.EulerMaclaurin`), this module develops shifted Riemann sums on
$[0, 1]$ with offset $\beta \in \mathbb{R}$, exact affine and quadratic summation formulas, the
first-order shifted Euler–Maclaurin identity and $C^1([0, 1])$ asymptotics, and the
pointwise-topology continuity dichotomy and Banach–Steinhaus non-convergence counterexamples on
$C([0, 1], \mathbb{R})$.

## Main declarations

* `Asymptotics.shiftedRiemannSum`, `Asymptotics.shiftedRiemannSum_def`,
  `Asymptotics.shiftedRiemannSum_apply`, `Asymptotics.shiftedRiemannSum_zero_nat`,
  `Asymptotics.shiftedRiemannSum_zero`, `Asymptotics.shiftedRiemannSum_add`,
  `Asymptotics.shiftedRiemannSum_neg`, `Asymptotics.shiftedRiemannSum_sub`,
  `Asymptotics.shiftedRiemannSum_smul`, `Asymptotics.shiftedRiemannSum_const`,
  `Asymptotics.shiftedNode_mem_Icc`, `Asymptotics.shiftedRiemannSum_congr_Icc`:
  shifted Riemann sums $\sum_{k=0}^{n-1} \varphi((k + \beta)/n)$ and their algebraic API.
* `Asymptotics.shiftedRiemannSum_affine`, `Asymptotics.shiftedRiemannSum_sq`,
  `Asymptotics.shiftedRiemannSum_sq_ne_first_order`,
  `Asymptotics.shiftedRiemannSum_sq_ne_first_order_half`: exact polynomial identities in terms of
  `bernoulliFun 1`, `bernoulliFun 2` and sharp counterexamples on $\varphi(x) = x^2$.
* `Asymptotics.shiftedRiemannSum_sub_integral_eq_of_hasDerivAt`,
  `Asymptotics.shiftedRiemannSum_sub_integral_eq_of_contDiffOn`,
  `Asymptotics.tendsto_shiftedRiemannSum_sub_integral_of_hasDerivAt`,
  `Asymptotics.tendsto_shiftedRiemannSum_sub_integral_of_contDiffOn`: exact shifted
  Euler–Maclaurin formula with kernel $\tilde{B}_1(n x - \beta)$ and $C^1([0, 1])$ asymptotics.
* `Asymptotics.continuous_shiftedRiemannSum_pi`,
  `Asymptotics.continuous_shiftedRiemannSum_continuousMap_pointwise`,
  `Asymptotics.continuous_boundaryEval_continuousMap_pointwise`,
  `Asymptotics.not_continuous_intervalIntegral_continuousMap_pointwise`,
  `Asymptotics.not_continuous_intervalIntegral_pi`,
  `Asymptotics.not_continuous_intervalIntegral_real_pi`,
  `Asymptotics.exists_continuousMap_not_convergent_shiftedRiemannSum_sub_integral`,
  `Asymptotics.exists_continuousMap_not_tendsto_shiftedRiemannSum_sub_integral`: pointwise-topology
  continuity vs. integral discontinuity and Banach–Steinhaus $C([0, 1], \mathbb{R})$ witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Asymptotics

/-! ### 1. Shifted Riemann Sums and Node Localization -/

/-- The shifted Riemann sum $\sum_{k=0}^{n-1} \varphi\bigl(\frac{k + \beta}{n}\bigr)$ with step
parameter $n \in \mathbb{N}$ and shift $\beta \in \mathbb{R}$. At $n = 0$, the empty range sum
vanishes cleanly. -/
noncomputable def shiftedRiemannSum {E : Type*} [AddCommMonoid E]
    (n : ℕ) (β : ℝ) (φ : ℝ → E) : E :=
  ∑ k ∈ Finset.range n, φ (((k : ℝ) + β) / (n : ℝ))

/-- Definitional unfolding of `shiftedRiemannSum n β` as a function of $\varphi$. -/
lemma shiftedRiemannSum_def {E : Type*} [AddCommMonoid E] (n : ℕ) (β : ℝ) :
    shiftedRiemannSum (E := E) n β = fun φ ↦ ∑ k ∈ Finset.range n, φ (((k : ℝ) + β) / (n : ℝ)) :=
  rfl

/-- Evaluation formula for `shiftedRiemannSum n β φ`. -/
@[simp, grind =]
lemma shiftedRiemannSum_apply {E : Type*} [AddCommMonoid E]
    (n : ℕ) (β : ℝ) (φ : ℝ → E) :
    shiftedRiemannSum n β φ = ∑ k ∈ Finset.range n, φ (((k : ℝ) + β) / (n : ℝ)) :=
  rfl

/-- At $n = 0$, `shiftedRiemannSum 0 β φ` vanishes. -/
lemma shiftedRiemannSum_zero_nat {E : Type*} [AddCommMonoid E] (β : ℝ) (φ : ℝ → E) :
    shiftedRiemannSum 0 β φ = 0 := by simp [shiftedRiemannSum_apply]

/-- The shifted Riemann sum of the zero function vanishes. -/
lemma shiftedRiemannSum_zero {E : Type*} [AddCommMonoid E] (n : ℕ) (β : ℝ) :
    shiftedRiemannSum n β (0 : ℝ → E) = 0 := by simp [shiftedRiemannSum_apply]

/-- Additivity of `shiftedRiemannSum n β` in the integrand. -/
lemma shiftedRiemannSum_add {E : Type*} [AddCommMonoid E] (n : ℕ) (β : ℝ) (φ ψ : ℝ → E) :
    shiftedRiemannSum n β (φ + ψ) = shiftedRiemannSum n β φ + shiftedRiemannSum n β ψ := by
  simp only [shiftedRiemannSum_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- Negation compatibility of `shiftedRiemannSum n β`. -/
lemma shiftedRiemannSum_neg {E : Type*} [AddCommGroup E] (n : ℕ) (β : ℝ) (φ : ℝ → E) :
    shiftedRiemannSum n β (-φ) = -shiftedRiemannSum n β φ := by
  simp only [shiftedRiemannSum_apply, Pi.neg_apply, Finset.sum_neg_distrib]

/-- Subtraction compatibility of `shiftedRiemannSum n β`. -/
lemma shiftedRiemannSum_sub {E : Type*} [AddCommGroup E] (n : ℕ) (β : ℝ) (φ ψ : ℝ → E) :
    shiftedRiemannSum n β (φ - ψ) = shiftedRiemannSum n β φ - shiftedRiemannSum n β ψ := by
  simp only [shiftedRiemannSum_apply, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Scalar-multiplication compatibility of `shiftedRiemannSum n β`. -/
lemma shiftedRiemannSum_smul {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (n : ℕ) (β : ℝ) (c : R) (φ : ℝ → E) :
    shiftedRiemannSum n β (c • φ) = c • shiftedRiemannSum n β φ := by
  simp only [shiftedRiemannSum_apply, Pi.smul_apply, Finset.smul_sum]

/-- Evaluation of `shiftedRiemannSum n β` on a constant function. -/
lemma shiftedRiemannSum_const {E : Type*} [AddCommMonoid E] (n : ℕ) (β : ℝ) (c : E) :
    shiftedRiemannSum n β (fun _ ↦ c) = n • c := by
  simp only [shiftedRiemannSum_apply, Finset.sum_const, Finset.card_range]

/-- Every shifted Riemann node $\frac{k + \beta}{n}$ ($0 \le k < n$, $\beta \in [0, 1]$) lies in
$[0, 1]$. -/
lemma shiftedNode_mem_Icc {n k : ℕ} {β : ℝ} (hk : k < n) (hβ : β ∈ Icc (0 : ℝ) 1) :
    ((k : ℝ) + β) / (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg k) hβ.1) hn_pos.le, ?_⟩
  rw [div_le_one hn_pos]
  have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  linarith [hβ.2]

/-- If $\varphi$ and $\psi$ agree on $[0, 1]$ and $\beta \in [0, 1]$, then their shifted Riemann
sums coincide for all $n \in \mathbb{N}$. -/
lemma shiftedRiemannSum_congr_Icc {E : Type*} [AddCommMonoid E] {n : ℕ} {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) {φ ψ : ℝ → E} (h : EqOn φ ψ (Icc 0 1)) :
    shiftedRiemannSum n β φ = shiftedRiemannSum n β ψ := by
  rw [shiftedRiemannSum_apply, shiftedRiemannSum_apply]
  exact Finset.sum_congr rfl fun k hk ↦ h (shiftedNode_mem_Icc (Finset.mem_range.mp hk) hβ)

/-! ### 2. Exact Affine and Quadratic Identities and Remainder Counterexample -/

private lemma sum_range_cast_nat (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_nat_sq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Exact first-order shifted Euler–Maclaurin formula for affine functions**: for every
$n \ge 1$ and $\beta, a, b \in \mathbb{R}$,
$\sum_{k=0}^{n-1} \bigl(a \frac{k + \beta}{n} + b\bigr) = n\bigl(\frac{a}{2} + b\bigr) +
B_1(\beta) a$. -/
theorem shiftedRiemannSum_affine {n : ℕ} (hn : 1 ≤ n) (β a b : ℝ) :
    shiftedRiemannSum n β (fun x ↦ a * x + b) =
      (n : ℝ) * (a / 2 + b) + bernoulliFun 1 β * a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [shiftedRiemannSum_apply, bernoulliFun_one]
  have hterm : ∀ k ∈ Finset.range n,
      a * (((k : ℝ) + β) / (n : ℝ)) + b =
        (a / (n : ℝ)) * (k : ℝ) + (a * β / (n : ℝ) + b) := fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_range_cast_nat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]
  ring

/-- **Exact second-order shifted Euler–Maclaurin formula for $x^2$**: for every $n \ge 1$ and
$\beta \in \mathbb{R}$,
$\sum_{k=0}^{n-1} \bigl(\frac{k + \beta}{n}\bigr)^2 = \frac{n}{3} + B_1(\beta) +
\frac{B_2(\beta)}{n}$. -/
theorem shiftedRiemannSum_sq {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    shiftedRiemannSum n β (fun x ↦ x ^ 2) =
      (n : ℝ) / 3 + bernoulliFun 1 β + bernoulliFun 2 β / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [shiftedRiemannSum_apply, bernoulliFun_one, bernoulliFun_two]
  have hterm : ∀ k ∈ Finset.range n,
      (((k : ℝ) + β) / (n : ℝ)) ^ 2 =
        ((k : ℝ) ^ 2 + 2 * β * (k : ℝ) + β ^ 2) / (n : ℝ) ^ 2 := fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast_nat_sq,
    sum_range_cast_nat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]
  ring

/-- **Sharpness counterexample against omitting the $+ o(1)$ remainder**: for every $n \ge 1$ and
every shift $\beta \in \mathbb{R}$ with $B_2(\beta) \ne 0$, the exact remainderless identity
$\sum_{k=0}^{n-1} \bigl(\frac{k+\beta}{n}\bigr)^2 = n \int_0^1 x^2\,dx + B_1(\beta)(1^2 - 0^2)$
fails by $B_2(\beta) / n \ne 0$. -/
theorem shiftedRiemannSum_sq_ne_first_order {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : bernoulliFun 2 β ≠ 0) :
    shiftedRiemannSum n β (fun x ↦ x ^ 2) ≠
      (n : ℝ) * (∫ x in (0 : ℝ)..1, x ^ 2) +
        bernoulliFun 1 β * ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) := by
  rw [shiftedRiemannSum_sq hn β]
  have hint : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
      fun x _ ↦ by
        convert (hasDerivAt_pow 3 x).div_const (3 : ℝ) using 1
        ring
    rw [integral_eq_sub_of_hasDerivAt hd ((continuous_pow 2).intervalIntegrable 0 1)]
    norm_num
  rw [hint]
  intro heq
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hrem : bernoulliFun 2 β / (n : ℝ) = 0 := by linarith
  exact hβ ((div_eq_zero_iff.mp hrem).resolve_right hn0)

/-- Concrete midpoint counterexample ($\beta = 1 / 2$, where $B_2(1 / 2) = -1 / 12 \ne 0$) showing
the first-order remainderless shifted Euler–Maclaurin identity fails on $\varphi(x) = x^2$ for
every $n \ge 1$. -/
theorem shiftedRiemannSum_sq_ne_first_order_half {n : ℕ} (hn : 1 ≤ n) :
    shiftedRiemannSum n (1 / 2) (fun x ↦ x ^ 2) ≠
      (n : ℝ) * (∫ x in (0 : ℝ)..1, x ^ 2) +
        bernoulliFun 1 (1 / 2) * ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) :=
  shiftedRiemannSum_sq_ne_first_order hn (by rw [bernoulliFun_two]; norm_num)

/-! ### 3. First-Order Shifted Euler–Maclaurin Identity and $C^1([0, 1])$ Convergence -/

private lemma periodicBernoulli_one_sub_eq_left {β t : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo 0 β) :
    periodicBernoulli 1 (t - β) = t - bernoulliFun 1 β := by
  have hmem : t - β ∈ Ico ((-1 : ℤ) : ℝ) ((-1 : ℤ) + 1) := by
    push_cast
    exact ⟨by linarith [ht.1, hβ.2], by linarith [ht.2]⟩
  rw [periodicBernoulli_eq_of_mem_Ico 1 hmem, bernoulliFun_one, bernoulliFun_one]
  push_cast
  ring

private lemma periodicBernoulli_one_sub_eq_right {β t : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo β 1) :
    periodicBernoulli 1 (t - β) = t - 1 - bernoulliFun 1 β := by
  have hmem : t - β ∈ Ico ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := by
    push_cast
    exact ⟨by linarith [ht.1], by linarith [ht.2, hβ.1]⟩
  rw [periodicBernoulli_eq_of_mem_Ico 1 hmem, bernoulliFun_one, bernoulliFun_one]
  push_cast
  ring

private lemma intervalIntegrable_periodicBernoulli_one_sub_mul {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1)) :
    IntervalIntegrable (fun t ↦ periodicBernoulli 1 (t - β) * ψ t) volume 0 1 := by
  have hL : IntervalIntegrable (fun t ↦ periodicBernoulli 1 (t - β) * ψ t) volume 0 β := by
    have hcont : ContinuousOn (fun t ↦ (t - bernoulliFun 1 β) * ψ t) (Icc 0 β) :=
      (continuousOn_id.sub continuousOn_const).mul (hψ.mono (Icc_subset_Icc_right hβ.2))
    refine (hcont.intervalIntegrable_of_Icc hβ.1).congr_ae ?_
    rw [uIoc_of_le hβ.1, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [periodicBernoulli_one_sub_eq_left hβ ht]
  have hR : IntervalIntegrable (fun t ↦ periodicBernoulli 1 (t - β) * ψ t) volume β 1 := by
    have hcont : ContinuousOn (fun t ↦ (t - 1 - bernoulliFun 1 β) * ψ t) (Icc β 1) :=
      ((continuousOn_id.sub continuousOn_const).sub continuousOn_const).mul
        (hψ.mono (Icc_subset_Icc_left hβ.1))
    refine (hcont.intervalIntegrable_of_Icc hβ.2).congr_ae ?_
    rw [uIoc_of_le hβ.2, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [periodicBernoulli_one_sub_eq_right hβ ht]
  exact hL.trans hR

private lemma integral_periodicBernoulli_one_sub_mul {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * ψ t =
      (∫ t in (0 : ℝ)..β, (t - bernoulliFun 1 β) * ψ t) +
      (∫ t in β..1, (t - 1 - bernoulliFun 1 β) * ψ t) := by
  have hint := intervalIntegrable_periodicBernoulli_one_sub_mul hβ hψ
  have hL : IntervalIntegrable (fun t ↦ periodicBernoulli 1 (t - β) * ψ t) volume 0 β :=
    hint.mono_set
      (uIcc_of_le hβ.1 ▸ uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Icc_subset_Icc_right hβ.2)
  have hR : IntervalIntegrable (fun t ↦ periodicBernoulli 1 (t - β) * ψ t) volume β 1 :=
    hint.mono_set
      (uIcc_of_le hβ.2 ▸ uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Icc_subset_Icc_left hβ.1)
  rw [← integral_add_adjacent_intervals hL hR,
    integral_congr_Ioo_of_le hβ.1 fun t ht ↦
      congrArg (· * ψ t) (periodicBernoulli_one_sub_eq_left hβ ht),
    integral_congr_Ioo_of_le hβ.2 fun t ht ↦
      congrArg (· * ψ t) (periodicBernoulli_one_sub_eq_right hβ ht)]

private lemma integral_periodicBernoulli_one_sub {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) = 0 := by
  have h1 := integral_periodicBernoulli_one_sub_mul hβ
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1))
  simp only [mul_one] at h1
  have hI (c a b : ℝ) : ∫ t in a..b, (t - c) = ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - c * y) (t - c) t :=
      fun t _ ↦ by
        convert ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id' t).const_mul c) using 1
        ring
    rw [integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable a b)]
    ring
  have hL : ∫ t in (0 : ℝ)..β, (t - bernoulliFun 1 β) =
      ((β - bernoulliFun 1 β) ^ 2 - (0 - bernoulliFun 1 β) ^ 2) / 2 := hI (bernoulliFun 1 β) 0 β
  have hR : ∫ t in β..1, (t - 1 - bernoulliFun 1 β) =
      ((1 - (1 + bernoulliFun 1 β)) ^ 2 - (β - (1 + bernoulliFun 1 β)) ^ 2) / 2 := by
    have hcongr : ∫ t in β..1, (t - 1 - bernoulliFun 1 β) =
        ∫ t in β..1, (t - (1 + bernoulliFun 1 β)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, hI]
  rw [h1, hL, hR, bernoulliFun_one]
  ring

private lemma cell_point_mem_Ioo {n k : ℕ} (hk : k < n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((k : ℝ) + t) / (n : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  refine ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ht.1) hn_pos, ?_⟩
  rw [div_lt_one hn_pos]
  have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  linarith [ht.2]

private lemma shiftedRiemannSum_cell_eq {φ φ' : ℝ → ℝ} {n k : ℕ} (hk : k < n) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hφ_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc 0 1)) :
    φ (((k : ℝ) + β) / (n : ℝ)) -
        bernoulliFun 1 β * (φ (((k + 1 : ℕ) : ℝ) / (n : ℝ)) - φ ((k : ℝ) / (n : ℝ))) -
        (n : ℝ) * ∫ x in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), φ x =
      (1 / (n : ℝ)) *
        ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * φ' (((k : ℝ) + t) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let aff : ℝ → ℝ := fun t ↦ ((k : ℝ) + t) / (n : ℝ)
  have haff_cont : Continuous aff := (continuous_const.add continuous_id).div_const (n : ℝ)
  have haff_deriv (t : ℝ) : HasDerivAt aff (1 / (n : ℝ)) t := by
    simpa only [aff, zero_add] using ((hasDerivAt_id' t).const_add (k : ℝ)).div_const (n : ℝ)
  have hg_cont : ContinuousOn (φ ∘ aff) (Icc 0 1) :=
    hφ_cont.comp haff_cont.continuousOn fun t ht ↦ shiftedNode_mem_Icc hk ht
  have hg'_cont : ContinuousOn (fun t ↦ φ' (aff t)) (Icc 0 1) :=
    hφ'_cont.comp haff_cont.continuousOn fun t ht ↦ shiftedNode_mem_Icc hk ht
  have hg_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt (φ ∘ aff) (φ' (aff t) / (n : ℝ)) t :=
    fun t ht ↦ by
      simpa only [mul_one_div] using
        (hφ_deriv (aff t) (cell_point_mem_Ioo hk ht)).comp t (haff_deriv t)
  have hftc_piece (a b c : ℝ) (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
      (∫ t in a..b, φ (aff t)) + (∫ t in a..b, (t - c) * (φ' (aff t) / (n : ℝ))) =
        (b - c) * φ (aff b) - (a - c) * φ (aff a) := by
    have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha0 hb1
    have hsub_oo : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha0 hb1
    have hint₁ : IntervalIntegrable (fun t ↦ φ (aff t)) volume a b :=
      (hg_cont.mono hsub).intervalIntegrable_of_Icc hab
    have hint₂ : IntervalIntegrable (fun t ↦ (t - c) * (φ' (aff t) / (n : ℝ))) volume a b :=
      ((continuousOn_id.sub continuousOn_const).mul
        ((hg'_cont.mono hsub).div_const (n : ℝ))).intervalIntegrable_of_Icc hab
    have hprod_cont : ContinuousOn (fun t ↦ (t - c) * φ (aff t)) (Icc a b) :=
      (continuousOn_id.sub continuousOn_const).mul (hg_cont.mono hsub)
    have hprod_deriv : ∀ t ∈ Ioo a b,
        HasDerivAt (fun y ↦ (y - c) * φ (aff y)) (φ (aff t) + (t - c) * (φ' (aff t) / (n : ℝ)))
          t := fun t ht ↦ by
      have hd₁ : HasDerivAt (fun y : ℝ ↦ y - c) 1 t := (hasDerivAt_id' t).sub_const c
      simpa only [one_mul, Function.comp_def] using hd₁.fun_mul (hg_deriv t (hsub_oo ht))
    rw [← integral_add hint₁ hint₂]
    exact integral_eq_sub_of_hasDerivAt_of_le hab hprod_cont hprod_deriv (hint₁.add hint₂)
  have hL := hftc_piece 0 β (bernoulliFun 1 β) hβ.1 le_rfl hβ.2
  have hR := hftc_piece β 1 (1 + bernoulliFun 1 β) hβ.2 hβ.1 le_rfl
  have hint_g0 : IntervalIntegrable (fun t ↦ φ (aff t)) volume 0 β :=
    (hg_cont.mono (Icc_subset_Icc_right hβ.2)).intervalIntegrable_of_Icc hβ.1
  have hint_g1 : IntervalIntegrable (fun t ↦ φ (aff t)) volume β 1 :=
    (hg_cont.mono (Icc_subset_Icc_left hβ.1)).intervalIntegrable_of_Icc hβ.2
  have hsum_g : (∫ t in (0 : ℝ)..β, φ (aff t)) + (∫ t in β..1, φ (aff t)) =
      (n : ℝ) * ∫ x in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), φ x := by
    rw [integral_add_adjacent_intervals hint_g0 hint_g1]
    have hsub : (fun t : ℝ ↦ φ (aff t)) = fun t : ℝ ↦ φ ((k : ℝ) / (n : ℝ) + t / (n : ℝ)) := by
      ext t; simp only [aff, add_div]
    rw [hsub, intervalIntegral.integral_comp_add_div φ hn0 ((k : ℝ) / (n : ℝ)), smul_eq_mul,
      show (k : ℝ) / (n : ℝ) + 0 / (n : ℝ) = (k : ℝ) / (n : ℝ) by ring,
      show (k : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((k + 1 : ℕ) : ℝ) / (n : ℝ) by push_cast; ring]
  have hR_eq : ∫ t in β..1, (t - (1 + bernoulliFun 1 β)) * (φ' (aff t) / (n : ℝ)) =
      ∫ t in β..1, (t - 1 - bernoulliFun 1 β) * (φ' (aff t) / (n : ℝ)) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hrem := integral_periodicBernoulli_one_sub_mul hβ (hg'_cont.div_const (n : ℝ))
  have hrem_pull :
      ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * (φ' (aff t) / (n : ℝ)) =
        (1 / (n : ℝ)) * ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * φ' (aff t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h01 : aff 0 = (k : ℝ) / (n : ℝ) := by simp [aff]
  have h11 : aff 1 = ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by simp only [aff]; push_cast; ring
  have hβ1 : aff β = ((k : ℝ) + β) / (n : ℝ) := rfl
  rw [hR_eq, h11, hβ1] at hR
  rw [h01, hβ1] at hL
  rw [← hrem_pull, hrem]
  linarith

private lemma cell_periodicBernoulli_integral_eq {φ' : ℝ → ℝ} {n k : ℕ} (hk : k < n) (β : ℝ) :
    (1 / (n : ℝ)) *
        ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * φ' (((k : ℝ) + t) / (n : ℝ)) =
      ∫ x in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
        periodicBernoulli 1 ((n : ℝ) * x - β) * φ' x := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)).ne'
  have hintegrand :
      (fun t : ℝ ↦ periodicBernoulli 1 (t - β) * φ' (((k : ℝ) + t) / (n : ℝ))) =
        fun t : ℝ ↦
          periodicBernoulli 1 ((n : ℝ) * ((k : ℝ) / (n : ℝ) + t / (n : ℝ)) - β) *
            φ' ((k : ℝ) / (n : ℝ) + t / (n : ℝ)) := by
    ext t
    have hshift :
        (n : ℝ) * ((k : ℝ) / (n : ℝ) + t / (n : ℝ)) - β = (t - β) + ((k : ℤ) : ℝ) := by
      push_cast; field_simp [hn0]; ring
    rw [hshift, periodicBernoulli_add_intCast, ← add_div]
  let F : ℝ → ℝ := fun x ↦ periodicBernoulli 1 ((n : ℝ) * x - β) * φ' x
  change (1 / (n : ℝ)) * ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) *
      φ' (((k : ℝ) + t) / (n : ℝ)) =
    ∫ x in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), F x
  rw [hintegrand, intervalIntegral.integral_comp_add_div F hn0 ((k : ℝ) / (n : ℝ)), smul_eq_mul,
    show (k : ℝ) / (n : ℝ) + 0 / (n : ℝ) = (k : ℝ) / (n : ℝ) by ring,
    show (k : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((k + 1 : ℕ) : ℝ) / (n : ℝ) by push_cast; ring,
    ← mul_assoc, one_div_mul_cancel hn0, one_mul]

private lemma intervalIntegrable_periodicBernoulli_cell {φ' : ℝ → ℝ} {n k : ℕ} (hk : k < n)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hφ'_cont : ContinuousOn φ' (Icc 0 1)) :
    IntervalIntegrable (fun x ↦ periodicBernoulli 1 ((n : ℝ) * x - β) * φ' x) volume
      ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have haff_cont : Continuous (fun t : ℝ ↦ ((k : ℝ) + t) / (n : ℝ)) :=
    (continuous_const.add continuous_id).div_const (n : ℝ)
  have hg'_cont : ContinuousOn (fun t ↦ φ' (((k : ℝ) + t) / (n : ℝ))) (Icc 0 1) :=
    hφ'_cont.comp haff_cont.continuousOn fun t ht ↦ shiftedNode_mem_Icc hk ht
  have hint01 := intervalIntegrable_periodicBernoulli_one_sub_mul hβ hg'_cont
  have hint1 : IntervalIntegrable (fun t ↦ periodicBernoulli 1 (t - β) * φ' (t / (n : ℝ)))
      volume (0 - (-(k : ℝ))) (1 - (-(k : ℝ))) := by
    refine (hint01.comp_add_right (-(k : ℝ))).congr_ae ?_
    filter_upwards with t
    have hshift : t + (-(k : ℝ)) - β = (t - β) + ((-k : ℤ) : ℝ) := by push_cast; ring
    rw [hshift, periodicBernoulli_add_intCast, show (k : ℝ) + (t + -(k : ℝ)) = t by ring]
  have hint2 := hint1.comp_mul_left (c := (n : ℝ))
  have ha0 : (0 - (-(k : ℝ))) / (n : ℝ) = (k : ℝ) / (n : ℝ) := by ring
  have hb1 : (1 - (-(k : ℝ))) / (n : ℝ) = ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
  rw [ha0, hb1] at hint2
  refine hint2.congr_ae ?_
  filter_upwards with x
  rw [mul_div_cancel_left₀ x hn0]

private lemma shiftedRiemannSum_sub_integral_eq_cell_sum {φ φ' : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hφ_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc 0 1)) :
    shiftedRiemannSum n β φ - (n : ℝ) * (∫ x in (0 : ℝ)..1, φ x) -
        bernoulliFun 1 β * (φ 1 - φ 0) =
      ∑ k ∈ Finset.range n, (1 / (n : ℝ)) *
        ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * φ' (((k : ℝ) + t) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hcells :
      ∑ k ∈ Finset.range n,
          (φ (((k : ℝ) + β) / (n : ℝ)) -
            bernoulliFun 1 β * (φ (((k + 1 : ℕ) : ℝ) / (n : ℝ)) - φ ((k : ℝ) / (n : ℝ))) -
            (n : ℝ) * ∫ x in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), φ x) =
        ∑ k ∈ Finset.range n, (1 / (n : ℝ)) *
          ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * φ' (((k : ℝ) + t) / (n : ℝ)) :=
    Finset.sum_congr rfl fun k hk ↦
      shiftedRiemannSum_cell_eq (Finset.mem_range.mp hk) hβ hφ_cont hφ_deriv hφ'_cont
  have htel :
      ∑ k ∈ Finset.range n, (φ (((k + 1 : ℕ) : ℝ) / (n : ℝ)) - φ ((k : ℝ) / (n : ℝ))) =
        φ 1 - φ 0 := by
    rw [Finset.sum_range_sub (fun k : ℕ ↦ φ ((k : ℝ) / (n : ℝ)))]
    simp [div_self hn0]
  have hint_phi :
      ∑ k ∈ Finset.range n,
          ∫ x in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), φ x =
        ∫ x in (0 : ℝ)..1, φ x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) (n := n) (f := φ) (μ := volume)
      fun k hk ↦ by
        refine (hφ_cont.mono ?_).intervalIntegrable_of_Icc
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg n))
        intro x hx
        exact ⟨(div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)).trans hx.1,
          hx.2.trans ((div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk))).mpr
            (by exact_mod_cast Nat.succ_le_of_lt hk))⟩
    simpa [div_self hn0] using h
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    htel, hint_phi] at hcells
  rw [shiftedRiemannSum_apply]
  linarith

private lemma contDiffOn_one_hasDerivAt_Ioo {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (derivWithin φ (Icc (0 : ℝ) 1) x) x := by
  intro x hx
  have hd : DifferentiableAt ℝ φ x :=
    ((hφ x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hd.hasDerivAt

/-- **Exact first-order shifted Euler–Maclaurin formula on $[0, 1]$** (derivative form): for
$n \ge 1$, $\beta \in [0, 1]$, $\varphi \in C([0, 1], \mathbb{R})$ differentiable on $(0, 1)$ with
derivative $\varphi'$ continuous on $[0, 1]$,
$\sum_{k=0}^{n-1} \varphi\bigl(\frac{k+\beta}{n}\bigr) - n \int_0^1 \varphi(x)\,dx -
B_1(\beta)(\varphi(1) - \varphi(0)) = \int_0^1 \tilde{B}_1(n x - \beta) \varphi'(x)\,dx$. -/
theorem shiftedRiemannSum_sub_integral_eq_of_hasDerivAt {φ φ' : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hφ_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc 0 1)) :
    shiftedRiemannSum n β φ - (n : ℝ) * (∫ x in (0 : ℝ)..1, φ x) -
        bernoulliFun 1 β * (φ 1 - φ 0) =
      ∫ x in (0 : ℝ)..1, periodicBernoulli 1 ((n : ℝ) * x - β) * φ' x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [shiftedRiemannSum_sub_integral_eq_cell_sum hn hβ hφ_cont hφ_deriv hφ'_cont,
    Finset.sum_congr rfl fun k hk ↦
      cell_periodicBernoulli_integral_eq (Finset.mem_range.mp hk) β]
  have hint_rem := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) (n := n)
    (f := fun x ↦ periodicBernoulli 1 ((n : ℝ) * x - β) * φ' x) (μ := volume)
    fun k hk ↦ intervalIntegrable_periodicBernoulli_cell hk hβ hφ'_cont
  simpa [div_self hn0] using hint_rem

/-- **Exact first-order shifted Euler–Maclaurin formula on $[0, 1]$** for $C^1([0, 1])$ functions:
for $\varphi \in C^1([0, 1], \mathbb{R})$, $n \ge 1$, and $\beta \in [0, 1]$,
$\sum_{k=0}^{n-1} \varphi\bigl(\frac{k+\beta}{n}\bigr) - n \int_0^1 \varphi(x)\,dx -
B_1(\beta)(\varphi(1) - \varphi(0)) =
\int_0^1 \tilde{B}_1(n x - \beta) \, \varphi'_{|[0,1]}(x)\,dx$. -/
theorem shiftedRiemannSum_sub_integral_eq_of_contDiffOn {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1)) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    shiftedRiemannSum n β φ - (n : ℝ) * (∫ x in (0 : ℝ)..1, φ x) -
        bernoulliFun 1 β * (φ 1 - φ 0) =
      ∫ x in (0 : ℝ)..1, periodicBernoulli 1 ((n : ℝ) * x - β) *
        derivWithin φ (Icc (0 : ℝ) 1) x :=
  shiftedRiemannSum_sub_integral_eq_of_hasDerivAt hn hβ hφ.continuousOn
    (contDiffOn_one_hasDerivAt_Ioo hφ)
    (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)

/-- **First-order shifted Euler–Maclaurin convergence theorem** (derivative form): for
$\beta \in [0, 1]$, $\varphi \in C([0, 1], \mathbb{R})$ differentiable on $(0, 1)$ with derivative
$\varphi'$ continuous on $[0, 1]$,
$\lim_{n \to \infty} \bigl(\sum_{k=0}^{n-1} \varphi\bigl(\frac{k+\beta}{n}\bigr) -
n \int_0^1 \varphi(x)\,dx\bigr) = B_1(\beta)(\varphi(1) - \varphi(0))$. -/
theorem tendsto_shiftedRiemannSum_sub_integral_of_hasDerivAt {φ φ' : ℝ → ℝ} {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hφ_cont : ContinuousOn φ (Icc 0 1))
    (hφ_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc 0 1)) :
    Tendsto
      (fun n : ℕ ↦ shiftedRiemannSum n β φ - (n : ℝ) * ∫ x in (0 : ℝ)..1, φ x)
      atTop
      (𝓝 (bernoulliFun 1 β * (φ 1 - φ 0))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn φ' (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ'_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le N)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1div_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    calc (1 : ℝ) / (n : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hN1 hle
      _ = 1 / ((N : ℝ) + 1) := by push_cast; rfl
      _ < δ := hN
  have hsum_cells :
      shiftedRiemannSum n β φ - (n : ℝ) * (∫ x in (0 : ℝ)..1, φ x) -
          bernoulliFun 1 β * (φ 1 - φ 0) =
        ∑ k ∈ Finset.range n, (1 / (n : ℝ)) *
          ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) *
            (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ))) := by
    rw [shiftedRiemannSum_sub_integral_eq_cell_sum hn1 hβ hφ_cont hφ_deriv hφ'_cont]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    congr 1
    have haff_cont : Continuous (fun t : ℝ ↦ ((k : ℝ) + t) / (n : ℝ)) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    have hint₁ : IntervalIntegrable
        (fun t : ℝ ↦ periodicBernoulli 1 (t - β) * φ' (((k : ℝ) + t) / (n : ℝ))) volume 0 1 :=
      intervalIntegrable_periodicBernoulli_one_sub_mul hβ
        (hφ'_cont.comp haff_cont.continuousOn fun t ht ↦ shiftedNode_mem_Icc hk_lt ht)
    have hint₂ := intervalIntegrable_periodicBernoulli_one_sub_mul hβ
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ φ' ((k : ℝ) / (n : ℝ))) (Icc 0 1))
    have hzero :
        ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) * φ' ((k : ℝ) / (n : ℝ)) = 0 := by
      rw [intervalIntegral.integral_mul_const, integral_periodicBernoulli_one_sub hβ, zero_mul]
    have hsub_fn :
        (fun t : ℝ ↦ periodicBernoulli 1 (t - β) *
            (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ)))) =
          fun t : ℝ ↦ periodicBernoulli 1 (t - β) * φ' (((k : ℝ) + t) / (n : ℝ)) -
            periodicBernoulli 1 (t - β) * φ' ((k : ℝ) / (n : ℝ)) := by ext t; ring
    rw [hsub_fn, intervalIntegral.integral_sub hint₁ hint₂, hzero, sub_zero]
  have hcell_bound : ∀ k ∈ Finset.range n,
      |(1 / (n : ℝ)) *
          ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) *
            (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ)))| ≤
        (1 / (n : ℝ)) * ((1 / 2) * ε) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have haff_cont : Continuous (fun t : ℝ ↦ ((k : ℝ) + t) / (n : ℝ)) :=
      (continuous_const.add continuous_id).div_const (n : ℝ)
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ periodicBernoulli 1 (t - β) *
          (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ)))) volume 0 1 :=
      intervalIntegrable_periodicBernoulli_one_sub_mul hβ
        ((hφ'_cont.comp haff_cont.continuousOn fun t ht ↦ shiftedNode_mem_Icc hk_lt ht).sub
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ φ' ((k : ℝ) / (n : ℝ))) (Icc 0 1)))
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        |periodicBernoulli 1 (t - β) *
            (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ)))| ≤
          (1 / 2) * ε := fun t ht ↦ by
      have hk_mem : ((k : ℝ) / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := by
        simpa using shiftedNode_mem_Icc hk_lt ⟨le_rfl, zero_le_one⟩
      have hdist : dist (((k : ℝ) + t) / (n : ℝ)) ((k : ℝ) / (n : ℝ)) < δ := by
        rw [Real.dist_eq, show (((k : ℝ) + t) / (n : ℝ) - (k : ℝ) / (n : ℝ)) = t / (n : ℝ) by ring,
          abs_of_nonneg (div_nonneg ht.1 hn_pos.le)]
        exact (div_le_div_of_nonneg_right ht.2 hn_pos.le).trans_lt h1div_lt
      rw [abs_mul]
      exact mul_le_mul (abs_periodicBernoulli_one_le _)
        (hδ _ (shiftedNode_mem_Icc hk_lt ht) _ hk_mem hdist).le (abs_nonneg _) (by positivity)
    have hint_norm : |∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) *
        (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ)))| ≤ (1 / 2) * ε := by
      simpa using (abs_integral_le_integral_abs zero_le_one).trans
        (integral_mono_on zero_le_one hint.norm intervalIntegrable_const hpt)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left hint_norm (by positivity)
  rw [Real.dist_eq, hsum_cells]
  calc |∑ k ∈ Finset.range n, (1 / (n : ℝ)) *
        ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) *
          (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ)))|
      ≤ ∑ k ∈ Finset.range n, |(1 / (n : ℝ)) *
          ∫ t in (0 : ℝ)..1, periodicBernoulli 1 (t - β) *
            (φ' (((k : ℝ) + t) / (n : ℝ)) - φ' ((k : ℝ) / (n : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (1 / (n : ℝ)) * ((1 / 2) * ε) := Finset.sum_le_sum hcell_bound
    _ = (1 / 2) * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          mul_one_div_cancel hn0, one_mul]
    _ < ε := by linarith

/-- **First-order shifted Euler–Maclaurin convergence theorem** for $C^1([0, 1])$ functions: for
every $\varphi : \mathbb{R} \to \mathbb{R}$ with `ContDiffOn ℝ 1 φ (Set.Icc 0 1)` and every
$\beta \in [0, 1]$,
$\lim_{n \to \infty} \bigl(\sum_{k=0}^{n-1} \varphi\bigl(\frac{k+\beta}{n}\bigr) -
n \int_0^1 \varphi(x)\,dx\bigr) = B_1(\beta)(\varphi(1) - \varphi(0))$. -/
theorem tendsto_shiftedRiemannSum_sub_integral_of_contDiffOn {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1)) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ ↦ shiftedRiemannSum n β φ - (n : ℝ) * ∫ x in (0 : ℝ)..1, φ x)
      atTop
      (𝓝 (bernoulliFun 1 β * (φ 1 - φ 0))) :=
  tendsto_shiftedRiemannSum_sub_integral_of_hasDerivAt hβ hφ.continuousOn
    (contDiffOn_one_hasDerivAt_Ioo hφ)
    (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)

/-! ### 4. Pointwise-Topology Dichotomy and Continuous Non-Convergence -/

/-- For every $n \in \mathbb{N}$ and $\beta \in \mathbb{R}$, the shifted Riemann sum functional on
$\mathrm{Icc}\;0\;1 \to \mathbb{R}$ is continuous in the product (pointwise convergence) topology
`Pi.topologicalSpace`. -/
theorem continuous_shiftedRiemannSum_pi (n : ℕ) (β : ℝ) :
    Continuous (fun φ : Icc (0 : ℝ) 1 → ℝ ↦
      shiftedRiemannSum n β (fun x ↦ φ (Set.projIcc 0 1 zero_le_one x))) := by
  simp_rw [shiftedRiemannSum_apply]
  exact continuous_finsetSum (Finset.range n) fun k _ ↦
    continuous_apply (Set.projIcc 0 1 zero_le_one (((k : ℝ) + β) / (n : ℝ)))

private lemma continuous_continuousMap_pointwise_comp {f : (Icc (0 : ℝ) 1 → ℝ) → ℝ}
    (hf : Continuous f) :
    @Continuous C(Icc (0 : ℝ) 1, ℝ) ℝ
      (TopologicalSpace.induced
        (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ)
        Pi.topologicalSpace)
      _ (fun φ ↦ f φ) :=
  @Continuous.comp C(Icc (0 : ℝ) 1, ℝ) (Icc (0 : ℝ) 1 → ℝ) ℝ
    (TopologicalSpace.induced
      (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ)
      Pi.topologicalSpace)
    Pi.topologicalSpace inferInstance
    (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ) f hf continuous_induced_dom

/-- For every $n \in \mathbb{N}$ and $\beta \in \mathbb{R}$, the shifted Riemann sum functional on
$C([0, 1], \mathbb{R})$ is continuous in the topology of pointwise convergence on $[0, 1]$
(`TopologicalSpace.induced DFunLike.coe Pi.topologicalSpace`). -/
theorem continuous_shiftedRiemannSum_continuousMap_pointwise (n : ℕ) (β : ℝ) :
    @Continuous C(Icc (0 : ℝ) 1, ℝ) ℝ
        (TopologicalSpace.induced
          (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ)
          Pi.topologicalSpace)
        _
        (fun φ ↦ shiftedRiemannSum n β (fun x ↦ φ (Set.projIcc 0 1 zero_le_one x))) :=
  continuous_continuousMap_pointwise_comp (continuous_shiftedRiemannSum_pi n β)

private lemma continuous_boundaryEval_pi (β : ℝ) :
    Continuous (fun φ : Icc (0 : ℝ) 1 → ℝ ↦
      bernoulliFun 1 β *
        (φ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ - φ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)) :=
  continuous_const.mul
    ((continuous_apply (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Icc (0 : ℝ) 1)).sub
      (continuous_apply (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1)))

/-- For every $\beta \in \mathbb{R}$, the shifted Euler–Maclaurin limit functional
$\varphi \mapsto B_1(\beta)(\varphi(1) - \varphi(0))$ on $C([0, 1], \mathbb{R})$ is continuous in
the topology of pointwise convergence on $[0, 1]$. -/
theorem continuous_boundaryEval_continuousMap_pointwise (β : ℝ) :
    @Continuous C(Icc (0 : ℝ) 1, ℝ) ℝ
        (TopologicalSpace.induced
          (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ)
          Pi.topologicalSpace)
        _
        (fun φ ↦ bernoulliFun 1 β *
          (φ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ - φ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)) :=
  continuous_continuousMap_pointwise_comp (continuous_boundaryEval_pi β)

private def tentProfile (u : ℝ) : ℝ := max 0 (1 - |u|)

private lemma continuous_tentProfile : Continuous tentProfile := by
  unfold tentProfile; fun_prop

private lemma integral_tentProfile_eq_one (n : ℕ) :
    ∫ u in (-1 : ℝ)..((n : ℝ) + 1), tentProfile u = 1 := by
  have h₁ : IntervalIntegrable tentProfile volume (-1) 0 :=
    continuous_tentProfile.intervalIntegrable (-1) 0
  have h₂ : IntervalIntegrable tentProfile volume 0 1 :=
    continuous_tentProfile.intervalIntegrable 0 1
  have h₃ : IntervalIntegrable tentProfile volume 1 ((n : ℝ) + 1) :=
    continuous_tentProfile.intervalIntegrable 1 ((n : ℝ) + 1)
  rw [← integral_add_adjacent_intervals (h₁.trans h₂) h₃, ← integral_add_adjacent_intervals h₁ h₂]
  have hI₁ : ∫ u in (-1 : ℝ)..0, tentProfile u = 1 / 2 := by
    have hcongr : ∫ u in (-1 : ℝ)..0, tentProfile u = ∫ u in (-1 : ℝ)..0, (1 + u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
        simp only [tentProfile, abs_of_nonpos hu.2, sub_neg_eq_add]
        exact max_eq_right (by linarith [hu.1])
    have hd : ∀ u ∈ uIcc (-1 : ℝ) 0, HasDerivAt (fun y : ℝ ↦ y + y ^ 2 / 2) (1 + u) u :=
      fun u _ ↦ by convert (hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
    rw [hcongr, integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable (-1) 0)]
    norm_num
  have hI₂ : ∫ u in (0 : ℝ)..1, tentProfile u = 1 / 2 := by
    have hcongr : ∫ u in (0 : ℝ)..1, tentProfile u = ∫ u in (0 : ℝ)..1, (1 - u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        simp only [tentProfile, abs_of_nonneg hu.1]
        exact max_eq_right (by linarith [hu.2])
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - u) u :=
      fun u _ ↦ by convert (hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
    rw [hcongr, integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  have hI₃ : ∫ u in (1 : ℝ)..((n : ℝ) + 1), tentProfile u = 0 := by
    have hcongr : ∫ u in (1 : ℝ)..((n : ℝ) + 1), tentProfile u =
        ∫ _ in (1 : ℝ)..((n : ℝ) + 1), (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)] at hu
        simp only [tentProfile, abs_of_nonneg (zero_le_one.trans hu.1)]
        exact max_eq_left (by linarith [hu.1])
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hI₁, hI₂, hI₃]
  norm_num

/-- **Discontinuity of the definite integral on $C([0, 1], \mathbb{R})$ in the pointwise topology**:
the integral functional $\varphi \mapsto \int_0^1 \varphi(x)\,dx$ is not continuous on
$C([0, 1], \mathbb{R})$ equipped with the topology of pointwise convergence on $[0, 1]$ induced from
`Pi.topologicalSpace`. -/
theorem not_continuous_intervalIntegral_continuousMap_pointwise :
    ¬ @Continuous C(Icc (0 : ℝ) 1, ℝ) ℝ
        (TopologicalSpace.induced
          (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ)
          Pi.topologicalSpace)
        _
        (fun φ ↦ ∫ x in (0 : ℝ)..1, φ (Set.projIcc 0 1 zero_le_one x)) := by
  intro hcont
  let tent : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun n ↦
    ⟨fun x ↦ ((n : ℝ) + 2) * tentProfile (((n : ℝ) + 2) * (x : ℝ) - 1),
      continuous_const.mul
        (continuous_tentProfile.comp ((continuous_const.mul continuous_subtypeVal).sub
          continuous_const))⟩
  have hpt : ∀ x : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ tent n x) atTop (𝓝 0) := by
    intro x
    rcases (x.property.1).eq_or_lt with hx0 | hxpos
    · have hzero : ∀ n : ℕ, tent n x = 0 := fun n ↦ by
        simp only [tent, ContinuousMap.coe_mk, ← hx0, mul_zero, zero_sub, tentProfile, abs_neg,
          abs_one, sub_self, max_self, mul_zero]
      simp_rw [hzero]
      exact tendsto_const_nhds
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 / (x : ℝ))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn_cast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hgt : 2 < ((n : ℝ) + 2) * (x : ℝ) :=
        (div_lt_iff₀ hxpos).mp (lt_of_lt_of_le hN (by linarith))
      have habs : |((n : ℝ) + 2) * (x : ℝ) - 1| = ((n : ℝ) + 2) * (x : ℝ) - 1 :=
        abs_of_pos (by linarith)
      simp only [tent, ContinuousMap.coe_mk, tentProfile, habs]
      rw [max_eq_left (by linarith), mul_zero]
  have hconv : @Tendsto ℕ C(Icc (0 : ℝ) 1, ℝ) tent atTop
      (@nhds C(Icc (0 : ℝ) 1, ℝ)
        (TopologicalSpace.induced
          (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ)
          Pi.topologicalSpace) 0) := by
    rw [@nhds_induced (Icc (0 : ℝ) 1 → ℝ) C(Icc (0 : ℝ) 1, ℝ)
      Pi.topologicalSpace DFunLike.coe 0, Filter.tendsto_comap_iff]
    exact tendsto_pi_nhds.mpr fun x ↦ by simpa using hpt x
  have hint_eq : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, tent n (Set.projIcc 0 1 zero_le_one x)) = 1 := by
    intro n
    have hcongr :
        ∫ x in (0 : ℝ)..1, tent n (Set.projIcc 0 1 zero_le_one x) =
          ((n : ℝ) + 2) * ∫ x in (0 : ℝ)..1, tentProfile (((n : ℝ) + 2) * x - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [tent, ContinuousMap.coe_mk, Set.coe_projIcc, min_eq_right hx.2, max_eq_right hx.1]
    have hm : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [hcongr, intervalIntegral.integral_comp_mul_sub tentProfile hm 1, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hm, one_mul, mul_zero, zero_sub, mul_one,
      show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring]
    exact integral_tentProfile_eq_one n
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, tent n (Set.projIcc 0 1 zero_le_one x))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, (0 : C(Icc (0 : ℝ) 1, ℝ)) (Set.projIcc 0 1 zero_le_one x))) :=
    (@Continuous.tendsto _ _
      (TopologicalSpace.induced
        (DFunLike.coe : C(Icc (0 : ℝ) 1, ℝ) → Icc (0 : ℝ) 1 → ℝ)
        Pi.topologicalSpace)
      _ _ hcont 0).comp hconv
  simp_rw [hint_eq, zero_apply, intervalIntegral.integral_zero] at hlim
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at heq

/-- **Discontinuity of the definite integral on $\mathrm{Icc}\;0\;1 \to \mathbb{R}$ in the
pointwise topology**: $\varphi \mapsto \int_0^1 \varphi(\mathrm{projIcc}_{[0,1]}(x))\,dx$ is not
continuous with respect to `Pi.topologicalSpace`. -/
theorem not_continuous_intervalIntegral_pi :
    ¬ Continuous (fun φ : Icc (0 : ℝ) 1 → ℝ ↦
      ∫ x in (0 : ℝ)..1, φ (Set.projIcc 0 1 zero_le_one x)) := by
  intro hcont
  exact not_continuous_intervalIntegral_continuousMap_pointwise
    (continuous_continuousMap_pointwise_comp hcont)

/-- **Discontinuity of the definite integral on $\mathbb{R} \to \mathbb{R}$ in the pointwise
topology**: $\varphi \mapsto \int_0^1 \varphi(x)\,dx$ is not continuous with respect to
`Pi.topologicalSpace`. -/
theorem not_continuous_intervalIntegral_real_pi :
    ¬ Continuous (fun φ : ℝ → ℝ ↦ ∫ x in (0 : ℝ)..1, φ x) := by
  intro hcont
  have hlift : Continuous (fun (ψ : Icc (0 : ℝ) 1 → ℝ) (x : ℝ) ↦
      ψ (Set.projIcc 0 1 zero_le_one x)) :=
    continuous_pi fun x ↦ continuous_apply (Set.projIcc 0 1 zero_le_one x)
  exact not_continuous_intervalIntegral_pi (hcont.comp hlift)

private lemma integral_zero_one_cos_two_pi_nat_sub (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((N : ℝ) * x - β)) = 0 := by
  have hc : (2 * Real.pi * (N : ℝ)) ≠ 0 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦ Real.sin (2 * Real.pi * ((N : ℝ) * t - β)) / (2 * Real.pi * (N : ℝ)))
        (Real.cos (2 * Real.pi * ((N : ℝ) * x - β))) x := fun x _ ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t - β) (N : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (N : ℝ)).sub_const β
    convert (hsub.const_mul (2 * Real.pi)).sin.div_const (2 * Real.pi * (N : ℝ)) using 1
    exact (mul_div_cancel_right₀ _ hc).symm
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((N : ℝ) * x - β)))
      volume 0 1 :=
    (Real.continuous_cos.comp
      (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const))
      ).intervalIntegrable 0 1
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin1 :
      Real.sin (2 * Real.pi * ((N : ℝ) * 1 - β)) =
        Real.sin (2 * Real.pi * ((N : ℝ) * 0 - β)) := by
    rw [show 2 * Real.pi * ((N : ℝ) * 1 - β) =
      2 * Real.pi * ((N : ℝ) * 0 - β) + (N : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]
  rw [hsin1, sub_self]

private lemma shiftedRiemannSum_cos_two_pi_nat_sub {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    shiftedRiemannSum N β (fun x ↦ Real.cos (2 * Real.pi * ((N : ℝ) * x - β))) = (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  rw [shiftedRiemannSum_apply]
  have hterm : ∀ k ∈ Finset.range N,
      Real.cos (2 * Real.pi * ((N : ℝ) * (((k : ℝ) + β) / (N : ℝ)) - β)) = 1 := fun k _ ↦ by
    rw [show 2 * Real.pi * ((N : ℝ) * (((k : ℝ) + β) / (N : ℝ)) - β) =
      0 + (k : ℝ) * (2 * Real.pi) by field_simp [hN0]; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private noncomputable def shiftedRiemannErrorCLM (n : ℕ) (β : ℝ) :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  (∑ k ∈ Finset.range n,
      ContinuousMap.evalCLM ℝ (Set.projIcc 0 1 zero_le_one (((k : ℝ) + β) / (n : ℝ)))) -
    (n : ℝ) •
      LinearMap.mkContinuous
        { toFun := fun φ ↦ ∫ x in (0 : ℝ)..1, φ (Set.projIcc 0 1 zero_le_one x)
          map_add' := fun φ ψ ↦ intervalIntegral.integral_add
            ((φ.continuous.comp continuous_projIcc).intervalIntegrable 0 1)
            ((ψ.continuous.comp continuous_projIcc).intervalIntegrable 0 1)
          map_smul' := fun c φ ↦ by simp [intervalIntegral.integral_const_mul] }
        1
        (fun φ ↦ by
          simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
            fun x _ ↦ ContinuousMap.norm_coe_le_norm φ (Set.projIcc 0 1 zero_le_one x))

private lemma shiftedRiemannErrorCLM_apply (n : ℕ) (β : ℝ) (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    shiftedRiemannErrorCLM n β φ =
      shiftedRiemannSum n β (fun x ↦ φ (Set.projIcc 0 1 zero_le_one x)) -
        (n : ℝ) * ∫ x in (0 : ℝ)..1, φ (Set.projIcc 0 1 zero_le_one x) := by
  simp [shiftedRiemannErrorCLM, shiftedRiemannSum_apply]

/-- **Banach–Steinhaus non-convergence witness on $C([0, 1], \mathbb{R})$**: for every shift
$\beta \in [0, 1]$, there exists a continuous function $\varphi \in C([0, 1], \mathbb{R})$ such that
the shifted Riemann sum remainder $\sum_{k=0}^{n-1} \varphi\bigl(\frac{k+\beta}{n}\bigr) -
n \int_0^1 \varphi(x)\,dx$ fails to converge to any finite real limit as $n \to \infty$. -/
theorem exists_continuousMap_not_convergent_shiftedRiemannSum_sub_integral {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∃ φ : C(Icc (0 : ℝ) 1, ℝ),
      ∀ L : ℝ,
        ¬ Tendsto
            (fun n : ℕ ↦
              shiftedRiemannSum n β (fun x ↦ φ (Set.projIcc 0 1 zero_le_one x)) -
                (n : ℝ) * ∫ x in (0 : ℝ)..1, φ (Set.projIcc 0 1 zero_le_one x))
            atTop (𝓝 L) := by
  by_contra! hall
  have hpt : ∀ φ : C(Icc (0 : ℝ) 1, ℝ), ∃ C : ℝ, ∀ n : ℕ, ‖shiftedRiemannErrorCLM n β φ‖ ≤ C := by
    intro φ
    obtain ⟨L, hL⟩ := hall φ
    have ht : Tendsto (fun n : ℕ ↦ ‖shiftedRiemannErrorCLM n β φ‖) atTop (𝓝 ‖L‖) := by
      simpa only [shiftedRiemannErrorCLM_apply] using hL.norm
    obtain ⟨C, hC⟩ := ht.bddAbove_range
    exact ⟨C, fun n ↦ hC (Set.mem_range_self n)⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  obtain ⟨N, hN⟩ := exists_nat_gt (max C' 1)
  have hN1 : 1 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_right C' 1) hN).le
  let ψ : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ Real.cos (2 * Real.pi * ((N : ℝ) * (x : ℝ) - β)),
      Real.continuous_cos.comp
        (continuous_const.mul ((continuous_const.mul continuous_subtypeVal).sub continuous_const))⟩
  have hψ_norm : ‖ψ‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ Real.abs_cos_le_one _
  have hψ_proj : EqOn (fun x : ℝ ↦ ψ (Set.projIcc 0 1 zero_le_one x))
      (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((N : ℝ) * x - β))) (Icc 0 1) := fun x hx ↦ by
    simp only [ψ, ContinuousMap.coe_mk, Set.coe_projIcc, min_eq_right hx.2, max_eq_right hx.1]
  have hψ_sum : shiftedRiemannSum N β (fun x ↦ ψ (Set.projIcc 0 1 zero_le_one x)) = (N : ℝ) := by
    rw [shiftedRiemannSum_congr_Icc hβ hψ_proj]
    exact shiftedRiemannSum_cos_two_pi_nat_sub hN1 β
  have hψ_int : ∫ x in (0 : ℝ)..1, ψ (Set.projIcc 0 1 zero_le_one x) = 0 := by
    rw [intervalIntegral.integral_congr
      fun x hx ↦ hψ_proj (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]
    exact integral_zero_one_cos_two_pi_nat_sub N hN1 β
  have hval : ‖shiftedRiemannErrorCLM N β ψ‖ = (N : ℝ) := by
    rw [shiftedRiemannErrorCLM_apply, hψ_sum, hψ_int, mul_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg N)]
  have hle : (N : ℝ) ≤ C' := calc
    (N : ℝ) = ‖shiftedRiemannErrorCLM N β ψ‖ := hval.symm
    _ ≤ ‖shiftedRiemannErrorCLM N β‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖shiftedRiemannErrorCLM N β‖ * 1 := mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
    _ ≤ C' := by simpa using hC' N
  linarith [lt_of_le_of_lt (le_max_left C' 1) hN]

/-- **Counterexample to first-order Euler–Maclaurin convergence on $C([0, 1], \mathbb{R})$**: for
every shift $\beta \in [0, 1]$, there exists $\varphi \in C([0, 1], \mathbb{R})$ such that
$\sum_{k=0}^{n-1} \varphi\bigl(\frac{k+\beta}{n}\bigr) - n \int_0^1 \varphi(x)\,dx$ does not
converge to $B_1(\beta)(\varphi(1) - \varphi(0))$ as $n \to \infty$. -/
theorem exists_continuousMap_not_tendsto_shiftedRiemannSum_sub_integral {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∃ φ : C(Icc (0 : ℝ) 1, ℝ),
      ¬ Tendsto
          (fun n : ℕ ↦
            shiftedRiemannSum n β (fun x ↦ φ (Set.projIcc 0 1 zero_le_one x)) -
              (n : ℝ) * ∫ x in (0 : ℝ)..1, φ (Set.projIcc 0 1 zero_le_one x))
          atTop
          (𝓝 (bernoulliFun 1 β *
            (φ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ - φ ⟨0, ⟨le_rfl, zero_le_one⟩⟩))) := by
  obtain ⟨φ, hφ⟩ := exists_continuousMap_not_convergent_shiftedRiemannSum_sub_integral hβ
  exact ⟨φ, hφ _⟩

end Asymptotics
