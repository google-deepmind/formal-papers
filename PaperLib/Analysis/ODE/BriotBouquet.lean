module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Briot–Bouquet Singular Analytic ODEs and Real-Analytic First-Order Cauchy Problems

The real-analytic Briot–Bouquet existence and uniqueness theorem (Hille, *Ordinary Differential
Equations in the Complex Domain*, Theorem 11.1) for singular first-order ODEs
$$
  t\,w'(t) = \lambda\,w(t) + f(t, w(t)), \qquad w(0) = 0,
$$
where $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is real-analytic at $(0, 0)$ with
$f(0, 0) = 0$, $\partial_w f(0, 0) = 0$, and $\lambda \notin \mathbb{N}_{>0}$. Bivariate Taylor
coefficients are extracted by multilinearity, the formal solution is built recursively, and
convergence follows by Cauchy majorants via `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff`.
Setting $\lambda = 0$ and $f(t, w) = t\,g(x_0 + t, y_0 + w)$ yields the real-analytic first-order
Cauchy theorem for $y'(x) = g(x, y(x))$, $y(x_0) = y_0$.

## Main declarations

- `ODE.IsBriotBouquetRHS` (`isBriotBouquetRHS_def`, `isBriotBouquetRHS_iff`, `.analyticAt`,
  `.eval_zero`, `.deriv_snd_zero`, `.congr_of_eventuallyEq`, `isBriotBouquetRHS_mul_fst`), with
  witnesses `isBriotBouquetRHS_fst_add_snd_sq`, `not_isBriotBouquetRHS_const_one`,
  `not_isBriotBouquetRHS_snd`.
- `ODE.IsBriotBouquetSol` (`isBriotBouquetSol_def`, `isBriotBouquetSol_iff`, `.analyticAt`,
  `.eval_zero`, `.eventually_eq`, `.congr_of_eventuallyEq`, `.congr_rhs`), with witnesses
  `isBriotBouquetSol_zero_fst_id`, `not_isBriotBouquetSol_zero_fst_zero`, and resonance
  obstruction `not_exists_isBriotBouquetSol_one_fst`.
- `ODE.eventuallyEq_of_isBriotBouquetSol`, `ODE.exists_unique_isBriotBouquetSol`.
- `ODE.eventuallyEq_of_analyticAt_firstOrderCauchy`,
  `ODE.exists_unique_analyticAt_firstOrderCauchy`,
  `ODE.eventuallyEq_exp_of_analyticAt_firstOrderCauchy`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace ODE

/-! ### 1. Briot–Bouquet Predicates, API, and Witnesses -/

/-- A function `f : ℝ × ℝ → ℝ` is an admissible Briot–Bouquet right-hand side at `(0, 0)` if it is
real-analytic at `(0, 0)` with `f (0, 0) = 0` and partial derivative `∂_w f (0, 0) = 0`. -/
def IsBriotBouquetRHS (f : ℝ × ℝ → ℝ) : Prop :=
  AnalyticAt ℝ f (0, 0) ∧ f (0, 0) = 0 ∧ deriv (fun w ↦ f (0, w)) 0 = 0

theorem isBriotBouquetRHS_def (f : ℝ × ℝ → ℝ) :
    IsBriotBouquetRHS f = (AnalyticAt ℝ f (0, 0) ∧ f (0, 0) = 0 ∧ deriv (fun w ↦ f (0, w)) 0 = 0) :=
  rfl

@[grind =]
theorem isBriotBouquetRHS_iff {f : ℝ × ℝ → ℝ} :
    IsBriotBouquetRHS f ↔ AnalyticAt ℝ f (0, 0) ∧ f (0, 0) = 0 ∧ deriv (fun w ↦ f (0, w)) 0 = 0 :=
  Iff.rfl

theorem IsBriotBouquetRHS.analyticAt {f : ℝ × ℝ → ℝ} (hf : IsBriotBouquetRHS f) :
    AnalyticAt ℝ f (0, 0) := hf.1

theorem IsBriotBouquetRHS.eval_zero {f : ℝ × ℝ → ℝ} (hf : IsBriotBouquetRHS f) :
    f (0, 0) = 0 := hf.2.1

theorem IsBriotBouquetRHS.deriv_snd_zero {f : ℝ × ℝ → ℝ} (hf : IsBriotBouquetRHS f) :
    deriv (fun w ↦ f (0, w)) 0 = 0 := hf.2.2

/-- Admissibility as a Briot–Bouquet right-hand side depends only on the germ of `f` at `(0, 0)`. -/
theorem IsBriotBouquetRHS.congr_of_eventuallyEq {f g : ℝ × ℝ → ℝ} (hf : IsBriotBouquetRHS f)
    (hfg : g =ᶠ[𝓝 (0, 0)] f) : IsBriotBouquetRHS g :=
  ⟨hf.analyticAt.congr hfg.symm, hfg.eq_of_nhds.trans hf.eval_zero,
    (hfg.comp_tendsto (by simpa using (continuous_const.prodMk continuous_id).tendsto (0 : ℝ) :
      Tendsto (fun w : ℝ ↦ ((0 : ℝ), w)) (𝓝 0) (𝓝 (0, 0)))).deriv.eq_of_nhds.trans
      hf.deriv_snd_zero⟩

/-- Multiplying any bivariate function analytic at `(x₀, y₀)` (recentered to `(0, 0)`) by the first
coordinate yields an admissible Briot–Bouquet right-hand side. -/
theorem isBriotBouquetRHS_mul_fst {x₀ y₀ : ℝ} {g : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ g (x₀, y₀)) :
    IsBriotBouquetRHS (fun p : ℝ × ℝ ↦ p.1 * g (x₀ + p.1, y₀ + p.2)) :=
  ⟨analyticAt_fst.mul (hg.comp_of_eq
    ((analyticAt_const.add analyticAt_fst).prod (analyticAt_const.add analyticAt_snd)) (by simp)),
    by simp, by simp⟩

/-- A function `w : ℝ → ℝ` is a real-analytic Briot–Bouquet solution for parameter `lam` and
right-hand side `f` if `w` is real-analytic at `0`, `w 0 = 0`, and
`t * deriv w t = lam * w t + f (t, w t)` holds on a neighborhood of `0`. -/
def IsBriotBouquetSol (lam : ℝ) (f : ℝ × ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ w 0 ∧ w 0 = 0 ∧ ∀ᶠ t in 𝓝 0, t * deriv w t = lam * w t + f (t, w t)

theorem isBriotBouquetSol_def (lam : ℝ) (f : ℝ × ℝ → ℝ) (w : ℝ → ℝ) :
    IsBriotBouquetSol lam f w =
      (AnalyticAt ℝ w 0 ∧ w 0 = 0 ∧ ∀ᶠ t in 𝓝 0, t * deriv w t = lam * w t + f (t, w t)) := rfl

@[grind =]
theorem isBriotBouquetSol_iff {lam : ℝ} {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ} :
    IsBriotBouquetSol lam f w ↔
      AnalyticAt ℝ w 0 ∧ w 0 = 0 ∧ ∀ᶠ t in 𝓝 0, t * deriv w t = lam * w t + f (t, w t) := Iff.rfl

theorem IsBriotBouquetSol.analyticAt {lam : ℝ} {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hw : IsBriotBouquetSol lam f w) : AnalyticAt ℝ w 0 := hw.1

theorem IsBriotBouquetSol.eval_zero {lam : ℝ} {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hw : IsBriotBouquetSol lam f w) : w 0 = 0 := hw.2.1

theorem IsBriotBouquetSol.eventually_eq {lam : ℝ} {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hw : IsBriotBouquetSol lam f w) :
    ∀ᶠ t in 𝓝 0, t * deriv w t = lam * w t + f (t, w t) := hw.2.2

/-- Being a Briot–Bouquet solution depends only on the germ of `w` at `0`. -/
theorem IsBriotBouquetSol.congr_of_eventuallyEq {lam : ℝ} {f : ℝ × ℝ → ℝ} {w w' : ℝ → ℝ}
    (hw : IsBriotBouquetSol lam f w) (hww' : w' =ᶠ[𝓝 0] w) : IsBriotBouquetSol lam f w' := by
  refine ⟨hw.analyticAt.congr hww'.symm, hww'.eq_of_nhds.trans hw.eval_zero, ?_⟩
  filter_upwards [hw.eventually_eq, hww', hww'.deriv] with t ht hwt hdt; rw [hdt, hwt, ht]

/-- Being a Briot–Bouquet solution depends only on the germ of `f` at `(0, 0)`. -/
theorem IsBriotBouquetSol.congr_rhs {lam : ℝ} {f f' : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hw : IsBriotBouquetSol lam f w) (hff' : f' =ᶠ[𝓝 (0, 0)] f) : IsBriotBouquetSol lam f' w := by
  refine ⟨hw.analyticAt, hw.eval_zero, ?_⟩
  filter_upwards [hw.eventually_eq,
    (by simpa [hw.eval_zero] using (continuousAt_id.prodMk hw.analyticAt.continuousAt).tendsto :
      Tendsto (fun t : ℝ ↦ (t, w t)) (𝓝 0) (𝓝 (0, 0))).eventually hff'] with t ht hft
  rw [ht, hft]

/-- Positive witness for `IsBriotBouquetRHS`: `(t, w) ↦ t + w ^ 2`. -/
theorem isBriotBouquetRHS_fst_add_snd_sq :
    IsBriotBouquetRHS (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) :=
  ⟨analyticAt_fst.add (analyticAt_snd.pow 2), by simp, by
    rw [(by simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (0 : ℝ) :
      HasDerivAt (fun w : ℝ ↦ (0 : ℝ) + w ^ 2) ((2 : ℕ) * (0 : ℝ) ^ 1) 0).deriv]; simp⟩

/-- Negative witness for `IsBriotBouquetRHS`: the constant `1` violates `f (0, 0) = 0`. -/
theorem not_isBriotBouquetRHS_const_one : ¬ IsBriotBouquetRHS (fun _ : ℝ × ℝ ↦ (1 : ℝ)) :=
  fun h ↦ by have h0 := h.eval_zero; norm_num at h0

/-- Negative witness for `IsBriotBouquetRHS`: `(t, w) ↦ w` violates `∂_w f (0, 0) = 0`. -/
theorem not_isBriotBouquetRHS_snd : ¬ IsBriotBouquetRHS (fun p : ℝ × ℝ ↦ p.2) :=
  fun h ↦ by have hd := h.deriv_snd_zero; simp at hd

/-- Positive witness for `IsBriotBouquetSol`: `w(t) = t` solves `t w'(t) = 0 * w(t) + t`. -/
theorem isBriotBouquetSol_zero_fst_id : IsBriotBouquetSol 0 (fun p : ℝ × ℝ ↦ p.1) id :=
  ⟨analyticAt_id, rfl, Eventually.of_forall fun t ↦ by simp⟩

/-- Negative witness for `IsBriotBouquetSol`: `w ≡ 0` fails to solve `t w'(t) = 0 * w(t) + t`. -/
theorem not_isBriotBouquetSol_zero_fst_zero :
    ¬ IsBriotBouquetSol 0 (fun p : ℝ × ℝ ↦ p.1) (fun _ ↦ 0) := by
  intro h; obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h.eventually_eq
  have h1 := hball (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  simp only [deriv_const', mul_zero, zero_add] at h1; linarith

/-- Resonance obstruction witness at `lam = 1`: `t w'(t) = w(t) + t` admits no real-analytic
solution at `0` with `w(0) = 0`, showing sharpness of `∀ k ≥ 1, (k : ℝ) ≠ lam`. -/
theorem not_exists_isBriotBouquetSol_one_fst :
    ¬ ∃ w : ℝ → ℝ, IsBriotBouquetSol 1 (fun p : ℝ × ℝ ↦ p.1) w := by
  rintro ⟨w, hw⟩
  have hfeq : (fun t : ℝ ↦ t * deriv w t) =ᶠ[𝓝 0] (fun t : ℝ ↦ 1 * w t + t) := hw.eventually_eq
  have hderiv_eq := hfeq.deriv.eq_of_nhds
  rw [((hasDerivAt_id' (0 : ℝ)).fun_mul (hw.analyticAt.deriv.differentiableAt.hasDerivAt)).deriv,
    (((hw.analyticAt.differentiableAt.hasDerivAt).const_mul 1).fun_add
      (hasDerivAt_id' (0 : ℝ))).deriv] at hderiv_eq
  linarith

/-! ### 2. Formal Cauchy Powers, Scalar Series, and Bivariate Extraction -/

section FormalHelpers

private lemma exists_nnreal_pos_lt {R : ℝ≥0∞} (hR : 0 < R) :
    ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < R := by
  obtain ⟨x, hx0, hxR⟩ := exists_between hR
  exact ⟨x.toNNReal, ENNReal.toNNReal_pos hx0.ne' (ne_top_of_lt hxR),
    by rwa [ENNReal.coe_toNNReal (ne_top_of_lt hxR)]⟩

private lemma geometric_prod_summable {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) : Summable (fun q : ℕ × ℕ ↦ x ^ q.1 * y ^ q.2) :=
  Summable.mul_of_nonneg (summable_geometric_of_lt_one hx0 hx1)
    (summable_geometric_of_lt_one hy0 hy1) (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- The `k`-th coefficient of the `s`-th Cauchy power of a real formal power series `α`. -/
private def powCoeff (α : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | s + 1, k => ∑ j ∈ Finset.range (k + 1), powCoeff α s j * α (k - j)

private lemma powCoeff_eq_zero_of_lt {α : ℕ → ℝ} (h0 : α 0 = 0) :
    ∀ {s k : ℕ}, k < s → powCoeff α s k = 0
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | s + 1, k, hk => Finset.sum_eq_zero fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjs : j < s
    · rw [powCoeff_eq_zero_of_lt h0 hjs, zero_mul]
    · rw [show k - j = 0 by omega, h0, mul_zero]

private lemma powCoeff_congr {α β : ℕ → ℝ} :
    ∀ {s k : ℕ}, (∀ m ≤ k, α m = β m) → powCoeff α s k = powCoeff β s k
  | 0, 0, _ | 0, _ + 1, _ => rfl
  | s + 1, k, h => Finset.sum_congr rfl fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [powCoeff_congr (fun m hm ↦ h m (hm.trans hjk)), h (k - j) (Nat.sub_le k j)]

private lemma powCoeff_congr_lt {α β : ℕ → ℝ} (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    {s k : ℕ} (hs : 2 ≤ s) (h : ∀ m < k, α m = β m) : powCoeff α s k = powCoeff β s k := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [powCoeff_eq_zero_of_lt hα0 (by omega), powCoeff_eq_zero_of_lt hβ0 (by omega)]; simp
  · rcases eq_or_ne j k with rfl | hjk'
    · rw [Nat.sub_self, hα0, hβ0]; simp
    · rw [powCoeff_congr (fun m hm ↦ h m (by omega)), h (k - j) (by omega)]

private lemma powCoeff_nonneg {β : ℕ → ℝ} :
    ∀ {s k : ℕ}, (∀ m ≤ k, 0 ≤ β m) → 0 ≤ powCoeff β s k
  | 0, 0, _ | 0, _ + 1, _ => by simp [powCoeff]
  | s + 1, k, hβ => Finset.sum_nonneg fun j hj ↦
      mul_nonneg (powCoeff_nonneg fun m hm ↦ hβ m (hm.trans (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hj)))) (hβ (k - j) (Nat.sub_le k j))

private lemma powCoeff_nonneg_lt {β : ℕ → ℝ} (hβ0 : β 0 = 0) {s k : ℕ} (hs : 2 ≤ s)
    (h : ∀ m < k, 0 ≤ β m) : 0 ≤ powCoeff β s k := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [powCoeff_eq_zero_of_lt hβ0 (by omega), zero_mul]
  · rcases eq_or_ne j k with rfl | hjk'
    · rw [Nat.sub_self, hβ0, mul_zero]
    · exact mul_nonneg (powCoeff_nonneg fun m hm ↦ h m (by omega)) (h (k - j) (by omega))

private lemma abs_powCoeff_le {α β : ℕ → ℝ} (hβ : ∀ m, 0 ≤ β m) :
    ∀ {s k : ℕ}, (∀ m ≤ k, |α m| ≤ β m) → |powCoeff α s k| ≤ powCoeff β s k
  | 0, 0, _ | 0, _ + 1, _ => by simp [powCoeff]
  | s + 1, k, h => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_powCoeff_le hβ fun m hm ↦ h m (hm.trans (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj)))) (h (k - j) (Nat.sub_le k j)) (abs_nonneg _)
      (powCoeff_nonneg fun m _ ↦ hβ m))

private lemma abs_powCoeff_le_lt {α β : ℕ → ℝ} (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (hβ : ∀ m, 0 ≤ β m) {s k : ℕ} (hs : 2 ≤ s) (h : ∀ m < k, |α m| ≤ β m) :
    |powCoeff α s k| ≤ powCoeff β s k := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [powCoeff_eq_zero_of_lt hα0 (by omega), powCoeff_eq_zero_of_lt hβ0 (by omega)]; simp
  · rcases eq_or_ne j k with rfl | hjk'
    · rw [Nat.sub_self, hα0, hβ0]; simp
    · rw [abs_mul]; exact mul_le_mul (abs_powCoeff_le hβ fun m hm ↦ h m (by omega))
        (h (k - j) (by omega)) (abs_nonneg _) (powCoeff_nonneg fun m _ ↦ hβ m)

private lemma bbSum_congr {c : ℕ → ℕ → ℝ} (hc00 : c 0 0 = 0) (hc01 : c 0 1 = 0)
    {α β : ℕ → ℝ} (hα0 : α 0 = 0) (hβ0 : β 0 = 0) {n : ℕ} (h : ∀ m < n, α m = β m) :
    ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1), c r s * powCoeff α s (n - r) =
    ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1), c r s * powCoeff β s (n - r) :=
  Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s _ ↦ by
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases eq_or_ne r 0 with rfl | hr0
    · by_cases hs : s ≤ 1
      · interval_cases s <;> simp [hc00, hc01]
      · exact congrArg (c 0 s * ·) (powCoeff_congr_lt hα0 hβ0 (by omega) h)
    · exact congrArg (c r s * ·) (powCoeff_congr fun k hk ↦ h k (by omega))

private lemma formalMultilinearSeries_eq_ofScalars (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    p = FormalMultilinearSeries.ofScalars ℝ (fun n ↦ p.coeff n) := by
  ext n; rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    FormalMultilinearSeries.coeff]; rfl

private lemma eventuallyEq_of_hasFPowerSeriesAt_eq {f g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g p 0) : f =ᶠ[𝓝 0] g := by
  obtain ⟨r₁, hf₁⟩ := hf; obtain ⟨r₂, hg₂⟩ := hg
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) (lt_min hf₁.r_pos hg₂.r_pos)] with t ht
  have h1 := hf₁.hasSum (Metric.eball_subset_eball (min_le_left _ _) ht)
  have h2 := hg₂.hasSum (Metric.eball_subset_eball (min_le_right _ _) ht)
  rw [zero_add] at h1 h2; exact h1.unique h2

private lemma hasFPowerSeriesAt_mul_deriv {w : ℝ → ℝ} {α : ℕ → ℝ}
    (hw : HasFPowerSeriesAt w (FormalMultilinearSeries.ofScalars ℝ α) 0) :
    HasFPowerSeriesAt (fun t ↦ t * deriv w t)
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (k : ℝ) * α k) 0 := by
  obtain ⟨r, hwr⟩ := hw
  let q := FormalMultilinearSeries.ofScalars ℝ (fun k ↦ (k : ℝ) * α k)
  have hrad : r ≤ q.radius := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
    obtain ⟨ρ₁, hρ_lt, hρ₁_lt⟩ := exists_between hρ
    obtain ⟨r₁, rfl⟩ : ∃ r₁ : ℝ≥0, (r₁ : ℝ≥0∞) = ρ₁ :=
      ⟨ρ₁.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt hρ₁_lt)⟩
    have hr₁_pos : (0 : ℝ) < r₁ := by
      exact_mod_cast lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ ρ) (ENNReal.coe_lt_coe.mp hρ_lt)
    obtain ⟨C₁, _, hC₁⟩ := (FormalMultilinearSeries.ofScalars ℝ α).norm_mul_pow_le_of_lt_radius
      (hρ₁_lt.trans_le hwr.r_le)
    obtain ⟨C₂, hC₂⟩ := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg ρ.val_nonneg hr₁_pos.le)
      ((div_lt_one hr₁_pos).mpr (by exact_mod_cast ENNReal.coe_lt_coe.mp hρ_lt))).bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound _ (C₂ * C₁) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg k)]
    have hk₁ : |α k| * (r₁ : ℝ) ^ k ≤ C₁ := by
      simpa [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hC₁ k
    calc (k : ℝ) * |α k| * (ρ : ℝ) ^ k
        = ((k : ℝ) * ((ρ : ℝ) / (r₁ : ℝ)) ^ k) * (|α k| * (r₁ : ℝ) ^ k) := by
          rw [div_pow]; field_simp [hr₁_pos.ne']
      _ ≤ C₂ * C₁ := mul_le_mul (hC₂ ⟨k, rfl⟩) hk₁ (by positivity) (by simpa using hC₂ ⟨0, rfl⟩)
  refine ⟨r, hrad, hwr.r_pos, fun {y} hy ↦ ?_⟩
  have hy' : ‖y‖ₑ < r := by simpa [Metric.mem_eball, edist_zero_right] using hy
  have hd : deriv w y = ∑' k : ℕ, (k : ℝ) * α k * y ^ (k - 1) := by
    simpa [iteratedDeriv_one, Nat.descFactorial_one] using
      hwr.iteratedDeriv_eq_tsum_descFactorial_mul_pow hy' 1
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) * α k) * y ^ k) := Summable.of_norm (by
    simpa [q, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      q.summable_norm_mul_pow (r := ‖y‖₊) (by simpa [eNorm_eq_nnNorm] using hy'.trans_le hrad))
  rw [zero_add, hd, ← tsum_mul_left, show (∑' k : ℕ, y * ((k : ℝ) * α k * y ^ (k - 1))) =
      ∑' k : ℕ, ((k : ℝ) * α k) * y ^ k from
    tsum_congr fun k ↦ by cases k with | zero => simp | succ m => simp [pow_succ]; ring]
  simpa only [q, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum.hasSum

private def bivCoeff (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (r s : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (r + s))).powersetCard r,
    p (r + s) (fun i ↦ if i ∈ S then ((1 : ℝ), (0 : ℝ)) else (0, 1))

private lemma apply_eq_sum_bivCoeff (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (n : ℕ) (t w : ℝ) :
    p n (fun _ ↦ (t, w)) =
      ∑ r ∈ Finset.range (n + 1), bivCoeff p r (n - r) * t ^ r * w ^ (n - r) := by
  let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  rw [show (fun _ : Fin n ↦ (t, w)) = (fun _ ↦ t • e₁) + (fun _ ↦ w • e₂) by
    funext i; ext <;> simp [e₁, e₂], ContinuousMultilinearMap.map_add_univ]
  have hterm (S : Finset (Fin n)) : p n (S.piecewise (fun _ ↦ t • e₁) (fun _ ↦ w • e₂)) =
      t ^ S.card * w ^ (n - S.card) * p n (fun i ↦ if i ∈ S then e₁ else e₂) := by
    rw [show S.piecewise (fun _ ↦ t • e₁) (fun _ ↦ w • e₂) =
        fun i : Fin n ↦ (if i ∈ S then t else w) • (if i ∈ S then e₁ else e₂) by
      funext i; by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi],
      ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, show (Finset.univ.filter (fun i : Fin n ↦ i ∈ S)).card = S.card by
        congr 1; ext i; simp,
      show (Finset.univ.filter (fun i : Fin n ↦ i ∉ S)).card = n - S.card by
        rw [show Finset.univ.filter (fun i : Fin n ↦ i ∉ S) = Finset.univ \ S by ext i; simp,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [show Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = r) =
      (Finset.univ : Finset (Fin n)).powersetCard r by ext S; simp [Finset.mem_powersetCard]]
  trans (t ^ r * w ^ (n - r)) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      p n (fun i ↦ if i ∈ S then e₁ else e₂)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr_le
    rw [Nat.add_sub_cancel_left]; simp only [bivCoeff, e₁, e₂]; ring

private def tripleDegreeEquiv : (Σ n : ℕ, Fin (n + 1) × ℕ) ≃ (ℕ × ℕ) × ℕ where
  toFun y := ((y.2.1.val, y.2.2), y.1 - y.2.1.val)
  invFun x := ⟨x.1.1 + x.2, ⟨⟨x.1.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩, x.1.2⟩⟩
  left_inv := fun ⟨n, ⟨⟨r, hr⟩, s⟩⟩ ↦ by
    suffices ∀ m : ℕ, n = m → ∀ hm : r < m + 1,
        (⟨m, ⟨⟨r, hm⟩, s⟩⟩ : Σ k, Fin (k + 1) × ℕ) = ⟨n, ⟨⟨r, hr⟩, s⟩⟩ from
      this (r + (n - r)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hr)).symm
        (Nat.lt_succ_of_le (Nat.le_add_right _ _))
    rintro _ rfl _; rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp

private def pairDegreeEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun y := (y.2.val, y.1 - y.2.val)
  invFun x := ⟨x.1 + x.2, ⟨x.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦ by
    suffices ∀ m : ℕ, n = m → ∀ hm : r < m + 1,
        (⟨m, ⟨r, hm⟩⟩ : Σ k, Fin (k + 1)) = ⟨n, ⟨r, hr⟩⟩ from
      this (r + (n - r)) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hr)).symm
        (Nat.lt_succ_of_le (Nat.le_add_right _ _))
    rintro _ rfl _; rfl
  right_inv := fun ⟨_, _⟩ ↦ by simp

/-- Extracting a bivariate power series representation with geometric coefficient bounds from
`IsBriotBouquetRHS f`. -/
private lemma exists_bivariate_of_isBriotBouquetRHS {f : ℝ × ℝ → ℝ} (hf : IsBriotBouquetRHS f) :
    ∃ (c : ℕ → ℕ → ℝ) (a M : ℝ), 0 < a ∧ 0 < M ∧
      c 0 0 = 0 ∧ c 0 1 = 0 ∧ (∀ r s, |c r s| ≤ M / (a ^ r * a ^ s)) ∧
      (∀ t w : ℝ, |t| < a → |w| < a →
        HasSum (fun q : ℕ × ℕ ↦ c q.1 q.2 * t ^ q.1 * w ^ q.2) (f (t, w))) := by
  obtain ⟨p, R, hfp⟩ := hf.analyticAt
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := exists_nnreal_pos_lt hfp.r_pos
  obtain ⟨C, hC_pos, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρ_lt.trans_le hfp.r_le)
  obtain ⟨a, ha_eq, ha⟩ : ∃ a : ℝ, a = (ρ : ℝ) / 2 ∧ 0 < a :=
    ⟨(ρ : ℝ) / 2, rfl, half_pos (by exact_mod_cast hρ_pos)⟩
  let c : ℕ → ℕ → ℝ := bivCoeff p
  have hc_bound : ∀ r s, |c r s| ≤ C / (a ^ r * a ^ s) := fun r s ↦ by
    have hsum_le : |c r s| ≤ ((r + s).choose r : ℝ) * ‖p (r + s)‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖p (r + s)‖) fun S _ ↦
        by
          rw [← Real.norm_eq_abs]; refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
          have h1 : ∀ i : Fin (r + s), ‖if i ∈ S then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 :=
            fun i ↦ by split_ifs <;> simp [Prod.norm_def]
          simp [h1]).trans_eq (by simp [Finset.card_powersetCard, Fintype.card_fin]))
    have hchoose : ((r + s).choose r : ℝ) ≤ (2 : ℝ) ^ (r + s) := by
      exact_mod_cast Nat.choose_le_two_pow (r + s) r
    rw [show a ^ r * a ^ s = (ρ : ℝ) ^ (r + s) / (2 : ℝ) ^ (r + s) by
        rw [← pow_add, ha_eq, div_pow],
      div_div_eq_mul_div, le_div_iff₀ (pow_pos (by exact_mod_cast hρ_pos) (r + s)), mul_comm C]
    refine (mul_le_mul_of_nonneg_right hsum_le (by positivity)).trans ?_
    rw [mul_assoc]; exact mul_le_mul hchoose (hC (r + s)) (by positivity) (by positivity)
  have hhasSum : ∀ t w : ℝ, |t| < a → |w| < a →
      HasSum (fun q : ℕ × ℕ ↦ c q.1 q.2 * t ^ q.1 * w ^ q.2) (f (t, w)) := fun t w ht hw ↦ by
    have hmem : (t, w) ∈ Metric.eball (0 : ℝ × ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      have ha_lt : a < (ρ : ℝ) := ha_eq ▸ half_lt_self (by exact_mod_cast hρ_pos)
      have htw_lt : ‖(t, w)‖ < (ρ : ℝ) := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_lt (ht.trans ha_lt) (hw.trans ha_lt)
      exact ((ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ_pos)).mpr htw_lt).trans_eq
        ENNReal.ofReal_coe_nnreal |>.trans hρ_lt
    have hf_sum : HasSum (fun n ↦ p n (fun _ ↦ (t, w))) (f (t, w)) := by
      simpa [zero_add] using hfp.hasSum hmem
    have hq_summ : Summable (fun q : ℕ × ℕ ↦ c q.1 q.2 * t ^ q.1 * w ^ q.2) :=
      Summable.of_norm (((geometric_prod_summable (div_nonneg (abs_nonneg t) ha.le)
        ((div_lt_one ha).mpr ht) (div_nonneg (abs_nonneg w) ha.le)
        ((div_lt_one ha).mpr hw)).mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_bound q.1 q.2)
            (by positivity)) (by positivity)).trans_eq ?_
          rw [div_pow, div_pow]; field_simp [ha.ne'])
    have hsigma : HasSum (fun n ↦ p n (fun _ ↦ (t, w)))
        (∑' q : ℕ × ℕ, c q.1 q.2 * t ^ q.1 * w ^ q.2) :=
      (pairDegreeEquiv.hasSum_iff.mpr hq_summ.hasSum).sigma fun n ↦ by
        rw [apply_eq_sum_bivCoeff, ← Fin.sum_univ_eq_sum_range]
        exact hasSum_fintype (fun r : Fin (n +
          1) ↦ c r.val (n - r.val) * t ^ r.val * w ^ (n - r.val))
    exact (hf_sum.unique hsigma).symm ▸ hq_summ.hasSum
  have hc00 : c 0 0 = 0 := by
    rw [show c 0 0 = p 0 (fun _ ↦ (0 : ℝ × ℝ)) by
      simp only [c, bivCoeff, Nat.add_zero, Finset.powersetCard_zero, Finset.sum_singleton]
      congr 1; funext i; exact Fin.elim0 i,
      show p 0 (fun _ ↦ (0 : ℝ × ℝ)) = f (0, 0) by simpa using hfp.coeff_zero (fun _ ↦ (0 : ℝ × ℝ)),
      hf.eval_zero]
  have hc01 : c 0 1 = 0 := by
    have h1 : deriv (f ∘ Prod.mk 0) 0 = p 1 ![(0, 1)] := by
      simpa using (hfp.hasFPowerSeriesAt.hasFDerivAt.comp (0 : ℝ)
        (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℝ))).hasDerivAt.deriv
    rw [show c 0 1 = p 1 (fun _ ↦ ((0 : ℝ), (1 : ℝ))) by simp [c, bivCoeff],
      show p 1 (fun _ ↦ ((0 : ℝ), (1 : ℝ))) = p 1 ![(0, 1)] by congr 1; funext i; fin_cases i; rfl,
      ← h1, show (f ∘ Prod.mk 0) = fun w : ℝ ↦ f (0, w) from rfl, hf.deriv_snd_zero]
  exact ⟨c, a, C, ha, hC_pos, hc00, hc01, hc_bound, hhasSum⟩

/-! ### 3. Double-Series Rearrangement and Bivariate-Univariate Composition -/

private lemma powCoeff_abs_sum_le {α : ℕ → ℝ} {t : ℝ}
    (hsum : Summable (fun k ↦ |α k| * |t| ^ k)) (s : ℕ) :
    Summable (fun k ↦ |powCoeff α s k| * |t| ^ k) ∧
      (∑' k, |powCoeff α s k| * |t| ^ k) ≤ (∑' k, |α k| * |t| ^ k) ^ s := by
  induction s with
  | zero =>
    rw [show (fun k ↦ |powCoeff α 0 k| * |t| ^ k) =
        fun k ↦ if k = 0 then (1 : ℝ) else 0 by ext k; cases k <;> simp [powCoeff]]
    exact ⟨summable_of_ne_finset_zero (s := {0}) (by simp), by simp [tsum_ite_eq]⟩
  | succ s ih =>
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (ih.1.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hsum.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)
    have hle_term : ∀ k, |powCoeff α (s + 1) k| * |t| ^ k ≤ ∑ j ∈ Finset.range (k + 1),
        (|powCoeff α s j| * |t| ^ j) * (|α (k - j)| * |t| ^ (k - j)) := fun k ↦
      (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq (by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [abs_mul, show |t| ^ k = |t| ^ j * |t| ^ (k - j) by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring)
    have hsum_succ := hprod.summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term
    refine ⟨hsum_succ, (hsum_succ.tsum_le_tsum hle_term hprod.summable).trans ?_⟩
    rw [hprod.tsum_eq, pow_succ]
    exact mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg fun _ ↦ by positivity)

private lemma hasSum_powCoeff_real {α : ℕ → ℝ} {t : ℝ}
    (hsum : Summable (fun k ↦ |α k| * |t| ^ k)) (s : ℕ) :
    HasSum (fun k ↦ powCoeff α s k * t ^ k) ((∑' k, α k * t ^ k) ^ s) := by
  induction s with
  | zero =>
    rw [show (fun k ↦ powCoeff α 0 k * t ^ k) = fun k ↦ if k = 0 then (1 : ℝ) else 0 by
      ext k; cases k <;> simp [powCoeff], pow_zero]
    exact hasSum_ite_eq 0 1
  | succ s ih =>
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (f := fun k ↦ powCoeff α s k * t ^ k) (g := fun k ↦ α k * t ^ k)
      (by simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using (powCoeff_abs_sum_le hsum s).1)
      (by simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using hsum)
    rw [ih.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun k ↦ ?_
    simp only [powCoeff, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show t ^ k = t ^ j * t ^ (k - j) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring

private lemma hasSum_double_powerSeries_comp_real {a M : ℝ} (ha : 0 < a)
    {c : ℕ → ℕ → ℝ} (hc : ∀ r s, |c r s| ≤ M / (a ^ r * a ^ s)) {α : ℕ → ℝ} (hα0 : α 0 = 0)
    {t : ℝ} (ht : |t| < a) (hsum : Summable (fun k ↦ |α k| * |t| ^ k))
    (hlt : (∑' k, |α k| * |t| ^ k) < a) :
    HasSum (fun n : ℕ ↦ (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff α s (n - r)) * t ^ n)
      (∑' q : ℕ × ℕ, c q.1 q.2 * t ^ q.1 * (∑' k, α k * t ^ k) ^ q.2) := by
  let U : ℝ := ∑' k, |α k| * |t| ^ k
  let F : (ℕ × ℕ) × ℕ → ℝ := fun x ↦ c x.1.1 x.1.2 * powCoeff α x.1.2 x.2 * t ^ (x.1.1 + x.2)
  have hF_sum : Summable F := by
    refine ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun q ↦ ?_, ?_⟩).of_norm
    · refine ((powCoeff_abs_sum_le hsum q.2).1.mul_left (|c q.1 q.2| * |t| ^ q.1)).congr fun k ↦ ?_
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, pow_add]; ring
    · refine ((geometric_prod_summable (div_nonneg (abs_nonneg t) ha.le) ((div_lt_one ha).mpr ht)
        (div_nonneg (tsum_nonneg fun _ ↦ by positivity) ha.le) ((div_lt_one ha).mpr hlt)).mul_left
        M).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun q ↦ ?_
      rw [show (fun k ↦ ‖F (q, k)‖) = fun k ↦ (|c q.1 q.2| * |t| ^ q.1) *
            (|powCoeff α q.2 k| * |t| ^ k) by
            ext k; simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, pow_add]; ring, tsum_mul_left]
      calc (|c q.1 q.2| * |t| ^ q.1) * (∑' k, |powCoeff α q.2 k| * |t| ^ k)
          ≤ ((M / (a ^ q.1 * a ^ q.2)) * |t| ^ q.1) * U ^ q.2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hc q.1 q.2) (by positivity))
              (powCoeff_abs_sum_le hsum q.2).2 (tsum_nonneg fun _ ↦ by positivity)
              (mul_nonneg (abs_nonneg (c q.1 q.2) |>.trans (hc q.1 q.2)) (by positivity))
        _ = M * ((|t| / a) ^ q.1 * (U / a) ^ q.2) := by rw [div_pow, div_pow]; field_simp [ha.ne']
  have hway1 : HasSum (fun q : ℕ × ℕ ↦ c q.1 q.2 * t ^ q.1 * (∑' k, α k * t ^ k) ^ q.2)
      (∑' x, F x) :=
    hF_sum.hasSum.prod_fiberwise fun q ↦
      ((hasSum_powCoeff_real hsum q.2).mul_left (c q.1 q.2 * t ^ q.1)).congr_fun fun k ↦ by
        simp only [F, pow_add]; ring
  have hway2 : HasSum (fun n : ℕ ↦ (∑ r ∈ Finset.range (n + 1),
      ∑ s ∈ Finset.range (n - r + 1), c r s * powCoeff α s (n - r)) * t ^ n) (∑' x, F x) := by
    refine (tripleDegreeEquiv.hasSum_iff.mpr hF_sum.hasSum).sigma fun n ↦ ?_
    have hfin : HasSum (fun q : Fin (n + 1) × ℕ ↦ (F ∘ tripleDegreeEquiv) ⟨n, q⟩)
        (∑ q ∈ Finset.univ ×ˢ Finset.range (n + 1), (F ∘ tripleDegreeEquiv) ⟨n, q⟩) :=
      hasSum_sum_of_ne_finset_zero fun ⟨⟨r, _⟩, s⟩ hq ↦ by
        have hs : n + 1 ≤ s := by simpa using hq
        simp [tripleDegreeEquiv, F, powCoeff_eq_zero_of_lt hα0 (by omega : n - r < s)]
    convert hfin using 1
    rw [Finset.sum_product]; simp only [Function.comp_apply, tripleDegreeEquiv, Equiv.coe_fn_mk, F]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ∑ s ∈ Finset.range (n + 1),
      c r s * powCoeff α s (n - r) * t ^ (r + (n - r))), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), Finset.sum_mul]
    exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.sub_le n r) 1))
      fun s _ hs ↦ by
        simp only [Finset.mem_range, not_lt] at hs
        simp [powCoeff_eq_zero_of_lt hα0 (by omega : n - r < s)]
  rwa [hway1.tsum_eq]

private lemma hasFPowerSeriesAt_comp_bivariate {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    {c : ℕ → ℕ → ℝ} (hc : ∀ r s, |c r s| ≤ M / (a ^ r * a ^ s)) {f : ℝ × ℝ → ℝ}
    (hf : ∀ t w : ℝ, |t| < a → |w| < a →
      HasSum (fun q : ℕ × ℕ ↦ c q.1 q.2 * t ^ q.1 * w ^ q.2) (f (t, w)))
    {w : ℝ → ℝ} {α : ℕ → ℝ}
    (hw : HasFPowerSeriesAt w (FormalMultilinearSeries.ofScalars ℝ α) 0) (hα0 : α 0 = 0) :
    HasFPowerSeriesAt (fun t ↦ f (t, w t)) (FormalMultilinearSeries.ofScalars ℝ fun n ↦
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff α s (n - r)) 0 := by
  obtain ⟨R, hwR⟩ := hw
  obtain ⟨R₁, hR₁_pos, hR₁_lt⟩ := exists_nnreal_pos_lt hwR.r_pos
  have hsum_R₁ : Summable (fun k ↦ |α k| * (R₁ : ℝ) ^ k) := by
    simpa [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using
      (FormalMultilinearSeries.ofScalars ℝ α).summable_norm_mul_pow (hR₁_lt.trans_le hwR.r_le)
  let S : ℝ := ∑' k, |α k| * (R₁ : ℝ) ^ k
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hR₁_posR : (0 : ℝ) < R₁ := by exact_mod_cast hR₁_pos
  let δ : ℝ := min (min (R₁ : ℝ) (a / 2)) (a * (R₁ : ℝ) / (2 * (S + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hR₁_posR (half_pos ha)) (by positivity)
  have hδ_le_R₁ : δ ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_a : δ < a := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ha)
  have hδ_lt_a' : δ * S / R₁ < a := by
    refine (show δ * S / R₁ ≤ (a * (R₁ : ℝ) / (2 * (S + 1))) * S / R₁ by
      gcongr; exact min_le_right _ _).trans_lt ?_
    rw [show (a * (R₁ : ℝ) / (2 * (S + 1))) * S / R₁ = a * (S / (2 * (S + 1))) by
      field_simp [hR₁_posR.ne']]
    nlinarith [(div_lt_one (by positivity : 0 < 2 * (S + 1))).mpr (by linarith : S < 2 * (S + 1))]
  let γ : ℕ → ℝ := fun n ↦ ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
    c r s * powCoeff α s (n - r)
  have hbound : ∀ t : ℝ, |t| ≤ δ →
      Summable (fun k ↦ |α k| * |t| ^ k) ∧ (∑' k, |α k| * |t| ^ k) < a := fun t ht ↦ by
    have hsum_t : Summable (fun k ↦ |α k| * |t| ^ k) :=
      hsum_R₁.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by gcongr; exact ht.trans hδ_le_R₁
    refine ⟨hsum_t, (hsum_t.tsum_le_tsum (fun k ↦ ?_) (hsum_R₁.mul_left (δ / R₁))).trans_lt
      (by rw [tsum_mul_left]; linarith [show δ / R₁ * S = δ * S / R₁ by ring])⟩
    rcases k with _ | m
    · simp [hα0]
    · have h1 : |t| ^ (m + 1) ≤ (δ / R₁) * (R₁ : ℝ) ^ (m + 1) := by
        rw [pow_succ |t| m, pow_succ (R₁ : ℝ) m]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) (ht.trans hδ_le_R₁) m) ht
          (abs_nonneg t) (by positivity)).trans_eq (by field_simp [hR₁_posR.ne'])
      nlinarith [abs_nonneg (α (m + 1))]
  have hrad : ENNReal.ofReal δ ≤ (FormalMultilinearSeries.ofScalars ℝ γ).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hδ_pos.le]
    obtain ⟨hsum_δ, hlt_δ⟩ := hbound δ (by rw [abs_of_pos hδ_pos])
    refine FormalMultilinearSeries.le_radius_of_summable _ ((hasSum_double_powerSeries_comp_real
      (c := fun r s ↦ M / (a ^ r * a ^ s)) (α := fun k ↦ |α k|) ha
      (fun r s ↦ by rw [abs_of_nonneg (by positivity)]) (by simp [hα0]) (t := δ)
      (by rw [abs_of_pos hδ_pos]; exact hδ_lt_a) (by simpa [abs_of_pos hδ_pos] using hsum_δ)
      (by simpa [abs_of_pos hδ_pos] using hlt_δ)).summable.of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun r _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun s _ ↦ ?_))) (pow_nonneg hδ_pos.le n)
    rw [abs_mul]
    exact mul_le_mul (hc r s) (abs_powCoeff_le (fun _ ↦ abs_nonneg _) fun _ _ ↦ le_rfl)
      (abs_nonneg _) (by positivity)
  refine ⟨ENNReal.ofReal δ, hrad, ENNReal.ofReal_pos.mpr hδ_pos, fun {t} ht ↦ ?_⟩
  have ht_lt : |t| < δ := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff hδ_pos, Real.norm_eq_abs] at ht; exact ht
  obtain ⟨hsum_t, hlt_t⟩ := hbound t ht_lt.le
  have ht_R : t ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR₁_posR).mpr (ht_lt.trans_le hδ_le_R₁)).trans_eq
      ENNReal.ofReal_coe_nnreal |>.trans hR₁_lt
  have hwt : (∑' k, α k * t ^ k) = w t := by
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      (hwR.hasSum ht_R).tsum_eq
  have hwt_lt : |w t| < a := by
    rw [← hwt]
    have hns : Summable fun k ↦ ‖α k * t ^ k‖ := by
      simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hsum_t
    exact (by simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using
      norm_tsum_le_tsum_norm hns : |∑' k, α k * t ^ k| ≤ ∑' k, |α k| * |t| ^ k).trans_lt hlt_t
  have hcomp := hasSum_double_powerSeries_comp_real ha hc hα0 (ht_lt.trans hδ_lt_a) hsum_t hlt_t
  rw [(show HasSum (fun q : ℕ × ℕ ↦ c q.1 q.2 * t ^ q.1 * (∑' k, α k * t ^ k) ^ q.2) (f (t, w t))
    by simpa only [hwt] using hf t (w t) (ht_lt.trans hδ_lt_a) hwt_lt).tsum_eq] at hcomp
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, γ] using hcomp

private lemma hasFPowerSeriesAt_lin_add_comp {a M lam : ℝ} (ha : 0 < a) (hM : 0 < M)
    {c : ℕ → ℕ → ℝ} (hc : ∀ r s, |c r s| ≤ M / (a ^ r * a ^ s)) {f : ℝ × ℝ → ℝ}
    (hf : ∀ t w : ℝ, |t| < a → |w| < a →
      HasSum (fun q : ℕ × ℕ ↦ c q.1 q.2 * t ^ q.1 * w ^ q.2) (f (t, w)))
    {w : ℝ → ℝ} {α : ℕ → ℝ}
    (hw : HasFPowerSeriesAt w (FormalMultilinearSeries.ofScalars ℝ α) 0) (hα0 : α 0 = 0) :
    HasFPowerSeriesAt (fun t ↦ lam * w t + f (t, w t)) (FormalMultilinearSeries.ofScalars ℝ fun n ↦
      lam * α n + ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff α s (n - r)) 0 := by
  simpa only [← FormalMultilinearSeries.ofScalars_add, Pi.add_def] using
    (by simpa only [← FormalMultilinearSeries.ofScalars_smul, Pi.smul_def, smul_eq_mul] using
      hw.const_smul (c := lam) : HasFPowerSeriesAt (fun t ↦ lam * w t)
        (FormalMultilinearSeries.ofScalars ℝ fun n ↦ lam * α n) 0).add
      (hasFPowerSeriesAt_comp_bivariate ha hM hc hf hw hα0)

/-! ### 4. Formal Briot–Bouquet Recurrence and Cauchy Majorant Convergence -/

private noncomputable def bbPrefix (lam : ℝ) (c : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev := bbPrefix lam c n
    fun k ↦ if k = n + 1 then
      (∑ r ∈ Finset.range (n + 2), ∑ s ∈ Finset.range (n + 1 - r + 1),
        c r s * powCoeff prev s (n + 1 - r)) / (((n + 1 : ℕ) : ℝ) - lam)
    else prev k

private noncomputable def bbCoeff (lam : ℝ) (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := bbPrefix lam c n n

private lemma bbPrefix_eq_of_le (lam : ℝ) (c : ℕ → ℕ → ℝ) :
    ∀ {n k : ℕ}, k ≤ n → bbPrefix lam c n k = bbCoeff lam c k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [bbPrefix, hkn, ↓reduceIte]
      exact bbPrefix_eq_of_le lam c (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn))

private lemma bbCoeff_zero (lam : ℝ) (c : ℕ → ℕ → ℝ) : bbCoeff lam c 0 = 0 := rfl

private lemma bbCoeff_succ {lam : ℝ} {c : ℕ → ℕ → ℝ} (hc00 : c 0 0 = 0) (hc01 : c 0 1 = 0)
    (n : ℕ) : bbCoeff lam c (n + 1) =
      (∑ r ∈ Finset.range (n + 2), ∑ s ∈ Finset.range (n + 1 - r + 1),
        c r s * powCoeff (bbCoeff lam c) s (n + 1 - r)) / (((n + 1 : ℕ) : ℝ) - lam) := by
  simp only [bbCoeff, bbPrefix, ↓reduceIte]
  exact congrArg (· / (((n + 1 : ℕ) : ℝ) - lam))
    (bbSum_congr hc00 hc01 (bbPrefix_eq_of_le lam c (Nat.zero_le n)) rfl
      fun m hm ↦ bbPrefix_eq_of_le lam c (Nat.lt_succ_iff.mp hm))

private lemma exists_pos_le_abs_nat_sub {lam : ℝ} (hlam : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠ lam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k : ℕ, 1 ≤ k → c₀ ≤ |(k : ℝ) - lam| := by
  let N : ℕ := Nat.ceil (max 0 lam) + 1
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image (Finset.Icc 1 N)
    (fun k : ℕ ↦ |(k : ℝ) - lam|) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨min 1 |(k₀ : ℝ) - lam|,
    lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr (hlam k₀ (Finset.mem_Icc.mp hk₀_mem).1))),
    fun k hk ↦ ?_⟩
  by_cases hkN : k ≤ N
  · exact (min_le_right _ _).trans (hk₀_min k (Finset.mem_Icc.mpr ⟨hk, hkN⟩))
  · refine (min_le_left _ _).trans ?_
    have hlam_le : lam ≤ (Nat.ceil (max 0 lam) : ℝ) := (le_max_right 0 lam).trans (Nat.le_ceil _)
    have hk_ge : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k)
    have hN : (N : ℝ) = (Nat.ceil (max 0 lam) : ℝ) + 1 := by exact_mod_cast rfl
    exact (show (1 : ℝ) ≤ (k : ℝ) - lam by linarith).trans (le_abs_self _)

private lemma hasSum_majorant_bivariate {a M : ℝ} (ha : 0 < a) {t u : ℝ} (ht : |t| < a)
    (hu : |u| < a) : HasSum (fun q : ℕ × ℕ ↦
        (if q.1 = 0 ∧ q.2 ≤ 1 then (0 : ℝ) else M / (a ^ q.1 * a ^ q.2)) * t ^ q.1 * u ^ q.2)
      (M * (1 / ((1 - t / a) * (1 - u / a)) - 1 - u / a)) := by
  have hta1 : ‖t / a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ha]; exact (div_lt_one ha).mpr ht
  have hua1 : ‖u / a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ha]; exact (div_lt_one ha).mpr hu
  have hprod := (hasSum_geometric_of_norm_lt_one hta1).mul (hasSum_geometric_of_norm_lt_one hua1)
    (Summable.of_norm ((geometric_prod_summable (norm_nonneg _) hta1 (norm_nonneg _) hua1).congr
      fun q ↦ by simp [norm_mul, norm_pow]))
  have hfull : HasSum (fun q : ℕ × ℕ ↦ (M / (a ^ q.1 * a ^ q.2)) * t ^ q.1 * u ^ q.2)
      (M * (1 / ((1 - t / a) * (1 - u / a)))) := by
    convert hprod.mul_left M using 1
    · ext ⟨r, s⟩; rw [div_pow, div_pow]; field_simp [ha.ne']
    · rw [one_div, mul_inv]
  convert (hfull.sub (hasSum_ite_eq ((0 : ℕ), (0 : ℕ)) M)).sub
      (hasSum_ite_eq ((0 : ℕ), (1 : ℕ)) (M / a * u)) using 1
  · ext ⟨r, s⟩
    by_cases h00 : (r, s) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h00; simp
    · by_cases h01 : (r, s) = (0, 1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h01; simp
      · have hnot : ¬ (r = 0 ∧ s ≤ 1) := by
          rintro ⟨rfl, hs⟩; interval_cases s <;> [exact h00 rfl; exact h01 rfl]
        simp [h00, h01, hnot]
  · ring

private lemma exists_majorant_series {a M c₀ : ℝ} (ha : 0 < a) (hM : 0 < M) (hc₀ : 0 < c₀) :
    ∃ β : ℕ → ℝ, 0 < (FormalMultilinearSeries.ofScalars ℝ β).radius ∧ β 0 = 0 ∧
      ∀ n : ℕ, c₀ * β n = ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        (if r = 0 ∧ s ≤ 1 then (0 : ℝ) else M / (a ^ r * a ^ s)) * powCoeff β s (n - r) := by
  let gmaj : ℝ × ℝ → ℝ := fun p ↦ M * (1 / ((1 - p.1 / a) * (1 - p.2 / a)) - 1 - p.2 / a)
  let P : ℝ × ℝ → ℝ := fun p ↦ c₀ * p.2 - gmaj p
  have hP_an : AnalyticAt ℝ P (0, 0) :=
    (analyticAt_const.mul analyticAt_snd).sub (analyticAt_const.mul
      (((analyticAt_const.div ((analyticAt_const.sub
          (analyticAt_fst.div analyticAt_const ha.ne')).mul
        (analyticAt_const.sub (analyticAt_snd.div analyticAt_const ha.ne')))
        (by norm_num)).sub analyticAt_const).sub (analyticAt_snd.div analyticAt_const ha.ne')))
  have hPd : deriv (fun W : ℝ ↦ P (0, W)) 0 = c₀ := by
    have hd_inv : HasDerivAt (fun W : ℝ ↦ (1 - W / a)⁻¹) (-(-(1 / a)) / (1 - 0 / a) ^ 2) 0 :=
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).div_const a).const_sub 1 :
        HasDerivAt (fun W : ℝ ↦ 1 - W / a) (-(1 / a)) 0).inv (by norm_num)
    have hd_g : HasDerivAt (fun W : ℝ ↦ gmaj (0, W))
        (M * (-(-(1 / a)) / (1 - 0 / a) ^ 2 - 1 / a)) 0 := by
      rw [show (fun W : ℝ ↦ gmaj (0, W)) = fun W : ℝ ↦ M * ((1 - W / a)⁻¹ - 1 - W / a) by
        ext W; simp [gmaj]]
      exact ((hd_inv.sub_const 1).fun_sub ((hasDerivAt_id' (0 : ℝ)).div_const a)).const_mul M
    rw [(((hasDerivAt_id' (0 : ℝ)).const_mul c₀).fun_sub hd_g).deriv]; ring
  obtain ⟨W, hW_an, hW0, hW_eq, -⟩ :=
    hP_an.exists_analyticAt_eventually_eq_zero_iff (by simp [P, gmaj]) (by rw [hPd]; exact hc₀.ne')
  obtain ⟨pW, hpW⟩ := hW_an
  let β : ℕ → ℝ := fun n ↦ pW.coeff n
  have hW_fps : HasFPowerSeriesAt W (FormalMultilinearSeries.ofScalars ℝ β) 0 := by
    rwa [formalMultilinearSeries_eq_ofScalars pW] at hpW
  have hβ0 : β 0 = 0 := by
    simpa [FormalMultilinearSeries.ofScalars, hW0] using hW_fps.coeff_zero (fun _ ↦ (1 : ℝ))
  have hcomp_W := hasFPowerSeriesAt_comp_bivariate (f := gmaj) ha hM
    (c := fun r s ↦ if r = 0 ∧ s ≤ 1 then (0 : ℝ) else M / (a ^ r * a ^ s))
    (fun r s ↦ by
      split_ifs <;> [simp only [abs_zero]; rw [abs_of_nonneg (by positivity)]]; positivity)
    (fun t u ht hu ↦ hasSum_majorant_bivariate ha ht hu) hW_fps hβ0
  have hlhs_W : HasFPowerSeriesAt (fun t ↦ c₀ * W t)
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ c₀ * β n)) 0 := by
    simpa only [← FormalMultilinearSeries.ofScalars_smul, Pi.smul_def, smul_eq_mul] using
      hW_fps.const_smul (c := c₀)
  obtain ⟨rW, hrW⟩ := hW_fps
  refine ⟨β, hrW.r_pos.trans_le hrW.r_le, hβ0, fun n ↦ ?_⟩
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hlhs_W hcomp_W
      (hW_eq.mono fun _ ht ↦ sub_eq_zero.mp ht))) n

private lemma radius_bbCoeff_pos {lam : ℝ} (hlam : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠ lam)
    {c : ℕ → ℕ → ℝ} {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hc00 : c 0 0 = 0) (hc01 : c 0 1 = 0) (hc : ∀ r s, |c r s| ≤ M / (a ^ r * a ^ s)) :
    0 < (FormalMultilinearSeries.ofScalars ℝ (bbCoeff lam c)).radius := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_le_abs_nat_sub hlam
  obtain ⟨β, hβ_rad, hβ0, hβ_rec⟩ := exists_majorant_series ha hM hc₀_pos
  let Cmaj : ℕ → ℕ → ℝ := fun r s ↦ if r = 0 ∧ s ≤ 1 then 0 else M / (a ^ r * a ^ s)
  have hCmaj_nn : ∀ r s, 0 ≤ Cmaj r s := fun r s ↦ by dsimp [Cmaj]; split_ifs <;> positivity
  have hβ_nn : ∀ n : ℕ, 0 ≤ β n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · simp [hβ0]
      · refine nonneg_of_mul_nonneg_right (hβ_rec (m + 1) ▸ Finset.sum_nonneg fun r hr ↦
          Finset.sum_nonneg fun s _ ↦ ?_) hc₀_pos
        have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rcases eq_or_ne r 0 with rfl | hr0
        · by_cases hs : s ≤ 1
          · simp [hs]
          · exact mul_nonneg (hCmaj_nn 0 s) (powCoeff_nonneg_lt hβ0 (by omega) ih)
        · exact mul_nonneg (hCmaj_nn r s) (powCoeff_nonneg fun k hk ↦ ih k (by omega))
  have hmaj : ∀ n : ℕ, |bbCoeff lam c n| ≤ β n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · simp [bbCoeff_zero, hβ0]
      · rw [bbCoeff_succ hc00 hc01, abs_div]
        refine (div_le_div₀ (mul_nonneg hc₀_pos.le (hβ_nn (m + 1))) (hβ_rec (m + 1) ▸
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_))) hc₀_pos
          (hc₀_le (m + 1) (Nat.succ_pos m))).trans_eq (mul_div_cancel_left₀ _ hc₀_pos.ne')
        have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rcases eq_or_ne r 0 with rfl | hr0
        · by_cases hs : s ≤ 1
          · interval_cases s <;> simp [hc00, hc01]
          · rw [abs_mul]; exact mul_le_mul (by simpa [Cmaj, hs] using hc 0 s)
              (abs_powCoeff_le_lt (bbCoeff_zero lam c) hβ0 hβ_nn (by omega) ih)
              (abs_nonneg _) (hCmaj_nn 0 s)
        · rw [abs_mul]; exact mul_le_mul (by simpa [Cmaj, hr0] using hc r s)
            (abs_powCoeff_le hβ_nn fun k hk ↦ ih k (by omega)) (abs_nonneg _) (hCmaj_nn r s)
  have hbigO : (fun n ↦ ‖(FormalMultilinearSeries.ofScalars ℝ (bbCoeff lam c)) n‖) =O[atTop]
      fun n ↦ ((1 : ℝ≥0) : ℝ) ^ n * ‖(FormalMultilinearSeries.ofScalars ℝ β) n‖ :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ by
      simpa [abs_of_nonneg (hβ_nn n)] using hmaj n)
  exact hβ_rad.trans_le (by simpa using FormalMultilinearSeries.div_le_radius_of_isBigO hbigO)

end FormalHelpers

/-! ### 5. General Real-Analytic Briot–Bouquet Theorem -/

/-- **Germ uniqueness for the real-analytic Briot–Bouquet equation.**
If `lam ∉ ℕ_{>0}` and `f` is an admissible Briot–Bouquet right-hand side at `(0, 0)`, then any
two real-analytic solutions `w₁, w₂` of `t w'(t) = lam * w(t) + f(t, w(t))` with `w₁(0) = w₂(0) = 0`
agree on a neighborhood of `0`. -/
theorem eventuallyEq_of_isBriotBouquetSol {lam : ℝ} (hlam : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠ lam)
    {f : ℝ × ℝ → ℝ} (hf : IsBriotBouquetRHS f) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : IsBriotBouquetSol lam f w₁) (hw₂ : IsBriotBouquetSol lam f w₂) :
    w₁ =ᶠ[𝓝 0] w₂ := by
  obtain ⟨c, a, M, ha, hM, hc00, hc01, hc_bd, hf_sum⟩ := exists_bivariate_of_isBriotBouquetRHS hf
  have hident : ∀ {w : ℝ → ℝ}, IsBriotBouquetSol lam f w →
      HasFPowerSeriesAt w (FormalMultilinearSeries.ofScalars ℝ (bbCoeff lam c)) 0 :=
    fun {w} hw ↦ by
    obtain ⟨p, hp⟩ := hw.analyticAt
    let α : ℕ → ℝ := fun n ↦ p.coeff n
    have hfps : HasFPowerSeriesAt w (FormalMultilinearSeries.ofScalars ℝ α) 0 := by
      rwa [formalMultilinearSeries_eq_ofScalars p] at hp
    have hα0 : α 0 = 0 := by
      simpa [FormalMultilinearSeries.ofScalars, hw.eval_zero] using
        hfps.coeff_zero (fun _ ↦ (1 : ℝ))
    have hcoeff_eq : ∀ n : ℕ, (n : ℝ) * α n =
        lam * α n + ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
          c r s * powCoeff α s (n - r) := fun n ↦
      congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
        (HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
          (hasFPowerSeriesAt_mul_deriv hfps)
          (hasFPowerSeriesAt_lin_add_comp (lam := lam) ha hM hc_bd hf_sum hfps hα0)
          hw.eventually_eq)) n
    have hα_eq : α = bbCoeff lam c := funext fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases n with _ | m
        · rw [hα0, bbCoeff_zero]
        · rw [bbCoeff_succ hc00 hc01, eq_div_iff (sub_ne_zero.mpr (hlam (m + 1) (Nat.succ_pos m)))]
          have hrec := hcoeff_eq (m + 1)
          rw [bbSum_congr hc00 hc01 hα0 (bbCoeff_zero lam c) ih] at hrec; linarith
    rwa [← hα_eq]
  exact eventuallyEq_of_hasFPowerSeriesAt_eq (hident hw₁) (hident hw₂)

/-- **General real-analytic Briot–Bouquet existence and uniqueness theorem.**
If `lam ∉ ℕ_{>0}` and `f : ℝ × ℝ → ℝ` is real-analytic at `(0, 0)` with `f (0, 0) = 0` and
`∂_w f (0, 0) = 0`, then there exists a real-analytic solution `w` at `0` of
`t w'(t) = lam * w(t) + f(t, w(t))` with `w(0) = 0`, unique up to equality of germs at `0`. -/
theorem exists_unique_isBriotBouquetSol {lam : ℝ} (hlam : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠ lam)
    {f : ℝ × ℝ → ℝ} (hf : IsBriotBouquetRHS f) :
    ∃ w : ℝ → ℝ, IsBriotBouquetSol lam f w ∧
      ∀ w' : ℝ → ℝ, IsBriotBouquetSol lam f w' → w' =ᶠ[𝓝 0] w := by
  obtain ⟨c, a, M, ha, hM, hc00, hc01, hc_bd, hf_sum⟩ := exists_bivariate_of_isBriotBouquetRHS hf
  let w : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (bbCoeff lam c)
  have hw_fps : HasFPowerSeriesAt w (FormalMultilinearSeries.ofScalars ℝ (bbCoeff lam c)) 0 :=
    ((FormalMultilinearSeries.ofScalars ℝ (bbCoeff lam c)).hasFPowerSeriesOnBall
      (radius_bbCoeff_pos hlam ha hM hc00 hc01 hc_bd)).hasFPowerSeriesAt
  have hser_eq : (fun n : ℕ ↦ (n : ℝ) * bbCoeff lam c n) = fun n ↦ lam * bbCoeff lam c n +
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff (bbCoeff lam c) s (n - r) := funext fun n ↦ by
    rcases n with _ | m
    · simp [bbCoeff_zero, hc00, powCoeff]
    · have hmul := (eq_div_iff (sub_ne_zero.mpr (hlam (m + 1) (Nat.succ_pos m)))).mp
        (bbCoeff_succ (lam := lam) hc00 hc01 m)
      linarith
  have hw_sol : IsBriotBouquetSol lam f w :=
    ⟨hw_fps.analyticAt, by simp [w, bbCoeff_zero], eventuallyEq_of_hasFPowerSeriesAt_eq
      (hasFPowerSeriesAt_mul_deriv hw_fps)
      (hser_eq ▸ hasFPowerSeriesAt_lin_add_comp (lam := lam) ha hM hc_bd hf_sum hw_fps
        (bbCoeff_zero lam c))⟩
  exact ⟨w, hw_sol, fun w' hw' ↦ eventuallyEq_of_isBriotBouquetSol hlam hf hw' hw_sol⟩

/-! ### 6. General Real-Analytic First-Order Cauchy Problem -/

/-- **Germ uniqueness for the general real-analytic first-order Cauchy problem.**
If `g : ℝ × ℝ → ℝ` is real-analytic at `(x₀, y₀)`, then any two real-analytic solutions `y₁, y₂`
of `y'(x) = g(x, y(x))` with `y₁(x₀) = y₂(x₀) = y₀` agree on a neighborhood of `x₀`. -/
theorem eventuallyEq_of_analyticAt_firstOrderCauchy {x₀ y₀ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : AnalyticAt ℝ g (x₀, y₀)) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : AnalyticAt ℝ y₁ x₀) (hy₁0 : y₁ x₀ = y₀)
    (hsol₁ : ∀ᶠ x in 𝓝 x₀, deriv y₁ x = g (x, y₁ x))
    (hy₂ : AnalyticAt ℝ y₂ x₀) (hy₂0 : y₂ x₀ = y₀)
    (hsol₂ : ∀ᶠ x in 𝓝 x₀, deriv y₂ x = g (x, y₂ x)) : y₁ =ᶠ[𝓝 x₀] y₂ := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * g (x₀ + p.1, y₀ + p.2)
  have mkSol : ∀ {y : ℝ → ℝ}, AnalyticAt ℝ y x₀ → y x₀ = y₀ →
      (∀ᶠ x in 𝓝 x₀, deriv y x = g (x, y x)) →
      IsBriotBouquetSol 0 f (fun t ↦ y (x₀ + t) - y₀) := fun {y} hy hy0 hsol ↦ by
    refine ⟨(hy.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).sub analyticAt_const,
      by simp [hy0], ?_⟩
    filter_upwards [(by simpa using (continuous_const_add x₀).tendsto (0 : ℝ) :
      Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝 0) (𝓝 x₀)).eventually hsol] with t ht_eq
    simp [f, deriv_sub_const, deriv_comp_const_add, ht_eq]
  have hw_eq := eventuallyEq_of_isBriotBouquetSol
    (fun k hk ↦ Nat.cast_ne_zero.mpr (by omega)) (isBriotBouquetRHS_mul_fst hg)
    (mkSol hy₁ hy₁0 hsol₁) (mkSol hy₂ hy₂0 hsol₂)
  filter_upwards [(by simpa using (continuous_sub_right x₀).tendsto x₀ :
    Tendsto (fun x : ℝ ↦ x - x₀) (𝓝 x₀) (𝓝 0)).eventually hw_eq] with x hx
  have hx' : y₁ x - y₀ = y₂ x - y₀ := by simpa [add_sub_cancel] using hx
  linarith

/-- **General real-analytic first-order Cauchy existence and uniqueness theorem.**
If `g : ℝ × ℝ → ℝ` is real-analytic at `(x₀, y₀)`, then there exists a real-analytic function `y`
at `x₀` with `y x₀ = y₀` and `∀ᶠ x in 𝓝 x₀, deriv y x = g (x, y x)`, unique up to equality of
germs at `x₀`. -/
theorem exists_unique_analyticAt_firstOrderCauchy {x₀ y₀ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : AnalyticAt ℝ g (x₀, y₀)) :
    ∃ y : ℝ → ℝ, AnalyticAt ℝ y x₀ ∧ y x₀ = y₀ ∧
      (∀ᶠ x in 𝓝 x₀, deriv y x = g (x, y x)) ∧
      ∀ y' : ℝ → ℝ, AnalyticAt ℝ y' x₀ → y' x₀ = y₀ →
        (∀ᶠ x in 𝓝 x₀, deriv y' x = g (x, y' x)) → y' =ᶠ[𝓝 x₀] y := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * g (x₀ + p.1, y₀ + p.2)
  obtain ⟨w, hw, -⟩ := exists_unique_isBriotBouquetSol
    (fun k hk ↦ Nat.cast_ne_zero.mpr (by omega)) (isBriotBouquetRHS_mul_fst hg)
  let y : ℝ → ℝ := fun x ↦ y₀ + w (x - x₀)
  have hy_an : AnalyticAt ℝ y x₀ :=
    analyticAt_const.add (hw.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp))
  have hy0 : y x₀ = y₀ := by simp [y, hw.eval_zero]
  have hcont_rhs : ContinuousAt (fun x ↦ g (x, y x)) x₀ :=
    ContinuousAt.comp (g := g) (f := fun x ↦ (x, y x)) (by simpa [hy0] using hg.continuousAt)
      (continuousAt_id.prodMk hy_an.continuousAt)
  have hne_eq : ∀ᶠ x in 𝓝[≠] x₀, deriv y x = g (x, y x) := by
    filter_upwards [nhdsWithin_le_nhds ((by simpa using (continuous_sub_right x₀).tendsto x₀ :
      Tendsto (fun x : ℝ ↦ x - x₀) (𝓝 x₀) (𝓝 0)).eventually hw.eventually_eq),
      self_mem_nhdsWithin] with x hx hne
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne)
      (by simpa [f, y, deriv_const_add', deriv_comp_sub_const, add_sub_cancel] using hx)
  have hat_x₀ : deriv y x₀ = g (x₀, y x₀) :=
    tendsto_nhds_unique (hy_an.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' (hne_eq.mono fun _ h ↦ h.symm))
  have hsol : ∀ᶠ x in 𝓝 x₀, deriv y x = g (x, y x) := by
    filter_upwards [eventually_nhdsWithin_iff.mp hne_eq] with x hx
    rcases eq_or_ne x x₀ with rfl | hne <;> [exact hat_x₀; exact hx hne]
  exact ⟨y, hy_an, hy0, hsol, fun y' hy' hy'0 hsol' ↦
    eventuallyEq_of_analyticAt_firstOrderCauchy hg hy' hy'0 hsol' hy_an hy0 hsol⟩

/-- Concrete witness for the real-analytic first-order Cauchy theorem: `Real.exp` solves
`y' = y`, `y(0) = 1`, and any real-analytic solution agrees with `Real.exp` near `0`. -/
theorem eventuallyEq_exp_of_analyticAt_firstOrderCauchy {y : ℝ → ℝ}
    (hy : AnalyticAt ℝ y 0) (hy0 : y 0 = 1) (hsol : ∀ᶠ x in 𝓝 0, deriv y x = y x) :
    y =ᶠ[𝓝 0] Real.exp :=
  eventuallyEq_of_analyticAt_firstOrderCauchy (g := fun p : ℝ × ℝ ↦ p.2) analyticAt_snd
    hy hy0 hsol (analyticAt_rexp (x := 0)) Real.exp_zero
    (Eventually.of_forall fun x ↦ congrFun Real.deriv_exp x)

end ODE

end
