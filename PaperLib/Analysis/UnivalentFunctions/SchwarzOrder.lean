module

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz

/-!
# Higher-Order Vanishing Schwarz Maps on the Unit Disc

This module develops the higher-order vanishing Schwarz predicates and the generalized Schwarz lemma
on the open unit disc `Metric.ball (0 : ℂ) 1` (`B(0, 1)`):

1. **Vanishing-order Schwarz maps (`Complex.IsSchwarzMapVanishingOrder`)**: Schwarz maps
   `ω ∈ Ω` (`Complex.IsSchwarzMap ω`) whose Taylor derivatives `iteratedDeriv k ω 0` vanish for
   all `k < n`.
2. **Exact-order Schwarz class $\mathcal{B}_n$ (`Complex.IsSchwarzMapOfOrder`)**: Schwarz maps
   with `1 ≤ n` whose derivatives at `0` vanish for all `k < n` and satisfy
   `iteratedDeriv n ω 0 ≠ 0`, together with uniqueness of order, monomial witnesses `z ↦ z ^ n`,
   and obstructions at order `0` and for the zero map.
3. **Higher-order Schwarz lemma (`Complex.IsSchwarzMapVanishingOrder.norm_le_norm_pow`,
   `Complex.IsSchwarzMapOfOrder.norm_le_norm_pow`)**: the sharp bound `‖ω z‖ ≤ ‖z‖ ^ n` for all
   `z ∈ Metric.ball (0 : ℂ) 1`, proved by local Taylor factorization at `0` and
   `Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO`.

## Main declarations

- `Complex.IsSchwarzMapVanishingOrder`, `Complex.isSchwarzMapVanishingOrder_iff`,
  `Complex.isSchwarzMapVanishingOrder_one_iff`, `Complex.isSchwarzMapVanishingOrder_pow`:
  vanishing-order predicate, characterizations, and monomial examples.
- `Complex.IsSchwarzMapOfOrder`, `Complex.isSchwarzMapOfOrder_iff`,
  `Complex.IsSchwarzMapOfOrder.order_eq`, `Complex.isSchwarzMapOfOrder_one_iff`,
  `Complex.isSchwarzMapOfOrder_pow`, `Complex.isSchwarzMapOfOrder_id`,
  `Complex.not_isSchwarzMapOfOrder_zero`, `Complex.not_isSchwarzMapOfOrder_zero_fun`,
  `Complex.exists_isSchwarzMapOfOrder`, `Complex.exists_not_isSchwarzMapOfOrder`:
  exact-order Schwarz class $\mathcal{B}_n$ and non-vacuity witnesses.
- `Complex.IsSchwarzMapVanishingOrder.norm_le_norm_pow`,
  `Complex.IsSchwarzMapOfOrder.norm_le_norm_pow`: higher-order Schwarz lemma `‖ω z‖ ≤ ‖z‖ ^ n`.

## References

* Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed, *Differential Operators, Multiple Schwarz
  Functions, and the Bohr Radius of Stable Harmonic Maps*, arXiv:2511.11064 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Topology

namespace Complex

/-! ### Schwarz maps of vanishing order at least `n` -/

section VanishingOrder

/-- A map `ω : ℂ → ℂ` belongs to `Complex.IsSchwarzMapVanishingOrder n` if it is a Schwarz map
(`Complex.IsSchwarzMap ω`) whose iterated derivatives at `0` vanish for all `k < n`. -/
def IsSchwarzMapVanishingOrder (n : ℕ) (ω : ℂ → ℂ) : Prop :=
  IsSchwarzMap ω ∧ ∀ k < n, iteratedDeriv k ω 0 = 0

/-- Definitional characterization of `Complex.IsSchwarzMapVanishingOrder`. -/
@[simp, grind =]
theorem isSchwarzMapVanishingOrder_iff {n : ℕ} {ω : ℂ → ℂ} :
    IsSchwarzMapVanishingOrder n ω ↔ IsSchwarzMap ω ∧ ∀ k < n, iteratedDeriv k ω 0 = 0 :=
  Iff.rfl

/-- Every map in `Complex.IsSchwarzMapVanishingOrder n` is a Schwarz map. -/
theorem IsSchwarzMapVanishingOrder.isSchwarzMap {n : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapVanishingOrder n ω) : IsSchwarzMap ω :=
  hω.1

/-- Every map in `Complex.IsSchwarzMapVanishingOrder n` satisfies `iteratedDeriv k ω 0 = 0` for
all `k < n`. -/
theorem IsSchwarzMapVanishingOrder.iteratedDeriv_eq_zero {n : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapVanishingOrder n ω) {k : ℕ} (hk : k < n) : iteratedDeriv k ω 0 = 0 :=
  hω.2 k hk

/-- Decreasing the vanishing order preserves `Complex.IsSchwarzMapVanishingOrder`. -/
theorem IsSchwarzMapVanishingOrder.mono {m n : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapVanishingOrder n ω) (hmn : m ≤ n) : IsSchwarzMapVanishingOrder m ω :=
  ⟨hω.isSchwarzMap, fun _ hk ↦ hω.iteratedDeriv_eq_zero (lt_of_lt_of_le hk hmn)⟩

/-- Membership in `Complex.IsSchwarzMapVanishingOrder n` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMapVanishingOrder.congr {n : ℕ} {ω₁ ω₂ : ℂ → ℂ}
    (hω : IsSchwarzMapVanishingOrder n ω₁) (heq : Set.EqOn ω₁ ω₂ (Metric.ball 0 1)) :
    IsSchwarzMapVanishingOrder n ω₂ := by
  refine ⟨hω.isSchwarzMap.congr heq, fun k hk ↦ ?_⟩
  have hev : ω₁ =ᶠ[𝓝 (0 : ℂ)] ω₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [← hev.iteratedDeriv_eq k]
  exact hω.iteratedDeriv_eq_zero hk

/-- At order `0`, `Complex.IsSchwarzMapVanishingOrder 0 ω` reduces to `Complex.IsSchwarzMap ω`. -/
theorem isSchwarzMapVanishingOrder_zero_iff {ω : ℂ → ℂ} :
    IsSchwarzMapVanishingOrder 0 ω ↔ IsSchwarzMap ω :=
  ⟨fun hω ↦ hω.isSchwarzMap, fun hω ↦ ⟨hω, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩⟩

/-- At order `1`, `Complex.IsSchwarzMapVanishingOrder 1 ω` reduces to `Complex.IsSchwarzMap ω`
because every Schwarz map satisfies `ω 0 = 0`. -/
theorem isSchwarzMapVanishingOrder_one_iff {ω : ℂ → ℂ} :
    IsSchwarzMapVanishingOrder 1 ω ↔ IsSchwarzMap ω := by
  refine ⟨fun hω ↦ hω.isSchwarzMap, fun hω ↦ ⟨hω, fun k hk ↦ ?_⟩⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  simpa only [iteratedDeriv_zero] using hω.map_zero

/-- For every `1 ≤ n`, the monomial `z ↦ z ^ n` belongs to
`Complex.IsSchwarzMapVanishingOrder n`. -/
theorem isSchwarzMapVanishingOrder_pow {n : ℕ} (hn : 1 ≤ n) :
    IsSchwarzMapVanishingOrder n (fun z : ℂ ↦ z ^ n) := by
  refine ⟨isSchwarzMap_iff.mpr ⟨(differentiable_pow n).differentiableOn, fun z hz ↦ ?_,
    zero_pow (by omega)⟩, fun k hk ↦ ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne, Nat.cast_zero]

/-- The identity map belongs to `Complex.IsSchwarzMapVanishingOrder 1`. -/
theorem isSchwarzMapVanishingOrder_id : IsSchwarzMapVanishingOrder 1 id :=
  isSchwarzMapVanishingOrder_one_iff.mpr isSchwarzMap_id

/-- The constant zero map belongs to `Complex.IsSchwarzMapVanishingOrder n` for every `n : ℕ`. -/
theorem isSchwarzMapVanishingOrder_zero_fun (n : ℕ) :
    IsSchwarzMapVanishingOrder n (fun _ ↦ 0) :=
  ⟨isSchwarzMap_zero, fun _ _ ↦ by simp⟩

/-- Negative witness: the constant map `1` does not belong to
`Complex.IsSchwarzMapVanishingOrder n`. -/
theorem not_isSchwarzMapVanishingOrder_const_one (n : ℕ) :
    ¬ IsSchwarzMapVanishingOrder n (fun _ ↦ 1) :=
  fun hω ↦ not_isSchwarzMap_const_one hω.isSchwarzMap

/-- Positive non-vacuity witness for `Complex.IsSchwarzMapVanishingOrder`. -/
theorem exists_isSchwarzMapVanishingOrder (n : ℕ) :
    ∃ ω : ℂ → ℂ, IsSchwarzMapVanishingOrder n ω :=
  ⟨fun _ ↦ 0, isSchwarzMapVanishingOrder_zero_fun n⟩

/-- Negative non-tautology witness for `Complex.IsSchwarzMapVanishingOrder`. -/
theorem exists_not_isSchwarzMapVanishingOrder (n : ℕ) :
    ∃ ω : ℂ → ℂ, ¬ IsSchwarzMapVanishingOrder n ω :=
  ⟨fun _ ↦ 1, not_isSchwarzMapVanishingOrder_const_one n⟩

/-- **Higher-order Schwarz lemma (vanishing-order form).** If `ω` is a Schwarz map on
`Metric.ball (0 : ℂ) 1` whose iterated derivatives at `0` vanish for all `k < n`, then
`‖ω z‖ ≤ ‖z‖ ^ n` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMapVanishingOrder.norm_le_norm_pow {n : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapVanishingOrder n ω) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ω z‖ ≤ ‖z‖ ^ n := by
  cases n with
  | zero =>
    rw [pow_zero]
    exact (mem_ball_zero_iff.mp (hω.isSchwarzMap.mapsTo hz)).le
  | succ m =>
    have hω_an : AnalyticAt ℂ ω 0 :=
      hω.isSchwarzMap.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    obtain ⟨F, hF_an, hF_ev⟩ := hω_an.exists_eventuallyEq_sum_add_pow_mul (m + 1)
    have hω_ev : (fun w ↦ ω w - ω 0) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ w ^ m * (w * F w) := by
      filter_upwards [hF_ev] with w hw
      have hsum : (∑ i ∈ Finset.range (m + 1),
          (w ^ i / i.factorial) • iteratedDeriv i ω 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hω.iteratedDeriv_eq_zero (Finset.mem_range.mp hi), smul_zero]
      rw [hw, hsum, zero_add, hω.isSchwarzMap.map_zero, sub_zero, smul_eq_mul, pow_succ, mul_assoc]
    have hO : (fun w : ℂ ↦ w ^ m) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ ‖w - 0‖ ^ m := by
      simpa only [sub_zero, norm_pow] using
        (Asymptotics.isBigO_refl (fun w : ℂ ↦ w ^ m) (𝓝 (0 : ℂ))).norm_right
    have ho : (fun w : ℂ ↦ w * F w) =o[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have ht : Tendsto (fun w : ℂ ↦ w * F w) (𝓝 0) (𝓝 (0 * F 0)) :=
        (continuousAt_id.mul hF_an.continuousAt).tendsto
      simpa only [zero_mul] using ht
    have hlittle : (fun w ↦ ω w - ω 0) =o[𝓝 (0 : ℂ)] fun w ↦ ‖w - 0‖ ^ m := by
      have hmul := (hO.mul_isLittleO ho).congr_right fun w ↦ mul_one (‖w - 0‖ ^ m)
      exact hmul.congr' hω_ev.symm EventuallyEq.rfl
    have hmaps : Set.MapsTo ω (Metric.ball 0 1) (Metric.closedBall (ω 0) 1) := by
      rw [hω.isSchwarzMap.map_zero]
      exact hω.isSchwarzMap.mapsTo.mono_right ball_subset_closedBall
    have hdist := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      hω.isSchwarzMap.differentiableOn hmaps hlittle hz
    simpa only [hω.isSchwarzMap.map_zero, dist_zero_right, div_one, one_mul] using hdist

end VanishingOrder

/-! ### Higher-order Schwarz class $\mathcal{B}_n$ ($n \ge 1$) -/

section OfOrder

/-- The higher-order Schwarz class $\mathcal{B}_n$ ($n \ge 1$) on `Metric.ball (0 : ℂ) 1`:
Schwarz maps `ω` (`Complex.IsSchwarzMap ω`) with `1 ≤ n` whose iterated derivatives at `0`
vanish for all `k < n` and satisfy `iteratedDeriv n ω 0 ≠ 0`. -/
def IsSchwarzMapOfOrder (n : ℕ) (ω : ℂ → ℂ) : Prop :=
  IsSchwarzMap ω ∧ 1 ≤ n ∧ (∀ k < n, iteratedDeriv k ω 0 = 0) ∧ iteratedDeriv n ω 0 ≠ 0

/-- Definitional characterization of `Complex.IsSchwarzMapOfOrder`. -/
@[simp, grind =]
theorem isSchwarzMapOfOrder_iff {n : ℕ} {ω : ℂ → ℂ} :
    IsSchwarzMapOfOrder n ω ↔
      IsSchwarzMap ω ∧ 1 ≤ n ∧ (∀ k < n, iteratedDeriv k ω 0 = 0) ∧ iteratedDeriv n ω 0 ≠ 0 :=
  Iff.rfl

/-- Every map in `Complex.IsSchwarzMapOfOrder n` is a Schwarz map. -/
theorem IsSchwarzMapOfOrder.isSchwarzMap {n : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzMapOfOrder n ω) :
    IsSchwarzMap ω :=
  hω.1

/-- Any order `n` witnessing `Complex.IsSchwarzMapOfOrder n ω` satisfies `1 ≤ n`. -/
theorem IsSchwarzMapOfOrder.one_le {n : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzMapOfOrder n ω) :
    1 ≤ n :=
  hω.2.1

/-- Every map in `Complex.IsSchwarzMapOfOrder n` belongs to
`Complex.IsSchwarzMapVanishingOrder n`. -/
theorem IsSchwarzMapOfOrder.isSchwarzMapVanishingOrder {n : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapOfOrder n ω) : IsSchwarzMapVanishingOrder n ω :=
  ⟨hω.1, hω.2.2.1⟩

/-- Every map in `Complex.IsSchwarzMapOfOrder n` satisfies `iteratedDeriv k ω 0 = 0` for all
`k < n`. -/
theorem IsSchwarzMapOfOrder.iteratedDeriv_eq_zero {n : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapOfOrder n ω) {k : ℕ} (hk : k < n) : iteratedDeriv k ω 0 = 0 :=
  hω.2.2.1 k hk

/-- Every map in `Complex.IsSchwarzMapOfOrder n` has nonvanishing `n`-th derivative at `0`. -/
theorem IsSchwarzMapOfOrder.iteratedDeriv_ne_zero {n : ℕ} {ω : ℂ → ℂ}
    (hω : IsSchwarzMapOfOrder n ω) : iteratedDeriv n ω 0 ≠ 0 :=
  hω.2.2.2

/-- Membership in `Complex.IsSchwarzMapOfOrder n` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMapOfOrder.congr {n : ℕ} {ω₁ ω₂ : ℂ → ℂ} (hω : IsSchwarzMapOfOrder n ω₁)
    (heq : Set.EqOn ω₁ ω₂ (Metric.ball 0 1)) : IsSchwarzMapOfOrder n ω₂ := by
  have hvan := hω.isSchwarzMapVanishingOrder.congr heq
  have hev : ω₁ =ᶠ[𝓝 (0 : ℂ)] ω₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  refine ⟨hvan.isSchwarzMap, hω.one_le, fun _ hk ↦ hvan.iteratedDeriv_eq_zero hk, ?_⟩
  rw [← hev.iteratedDeriv_eq n]
  exact hω.iteratedDeriv_ne_zero

/-- The order `n` in `Complex.IsSchwarzMapOfOrder n ω` is unique whenever it exists. -/
theorem IsSchwarzMapOfOrder.order_eq {n₁ n₂ : ℕ} {ω : ℂ → ℂ} (h₁ : IsSchwarzMapOfOrder n₁ ω)
    (h₂ : IsSchwarzMapOfOrder n₂ ω) : n₁ = n₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h₁.iteratedDeriv_ne_zero (h₂.iteratedDeriv_eq_zero hlt)
  · exact h₂.iteratedDeriv_ne_zero (h₁.iteratedDeriv_eq_zero hlt)

/-- A function `ω` belongs to `Complex.IsSchwarzMapOfOrder 1` if and only if `ω` is a Schwarz map
with `deriv ω 0 ≠ 0`. -/
theorem isSchwarzMapOfOrder_one_iff {ω : ℂ → ℂ} :
    IsSchwarzMapOfOrder 1 ω ↔ IsSchwarzMap ω ∧ deriv ω 0 ≠ 0 := by
  refine ⟨fun hω ↦ ⟨hω.isSchwarzMap, by
    simpa only [iteratedDeriv_one] using hω.iteratedDeriv_ne_zero⟩,
    fun ⟨hω, hd⟩ ↦ ⟨hω, le_rfl, (isSchwarzMapVanishingOrder_one_iff.mpr hω).2, by
      simpa only [iteratedDeriv_one] using hd⟩⟩

/-- **Higher-order Schwarz lemma (exact-order form).** Every map `ω` in
`Complex.IsSchwarzMapOfOrder n` satisfies `‖ω z‖ ≤ ‖z‖ ^ n` for every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMapOfOrder.norm_le_norm_pow {n : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzMapOfOrder n ω)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖ω z‖ ≤ ‖z‖ ^ n :=
  hω.isSchwarzMapVanishingOrder.norm_le_norm_pow hz

/-- For every `1 ≤ n`, the monomial `z ↦ z ^ n` belongs to `Complex.IsSchwarzMapOfOrder n`. -/
theorem isSchwarzMapOfOrder_pow {n : ℕ} (hn : 1 ≤ n) :
    IsSchwarzMapOfOrder n (fun z : ℂ ↦ z ^ n) := by
  have hvan := isSchwarzMapVanishingOrder_pow hn
  refine ⟨hvan.isSchwarzMap, hn, fun _ hk ↦ hvan.iteratedDeriv_eq_zero hk, ?_⟩
  rw [iteratedDeriv_fun_pow_zero]
  simp [Nat.factorial_ne_zero]

/-- The identity map belongs to `Complex.IsSchwarzMapOfOrder 1`. -/
theorem isSchwarzMapOfOrder_id : IsSchwarzMapOfOrder 1 id :=
  isSchwarzMapOfOrder_one_iff.mpr ⟨isSchwarzMap_id, by rw [deriv_id]; exact one_ne_zero⟩

/-- Negative witness: no map belongs to `Complex.IsSchwarzMapOfOrder 0`. -/
theorem not_isSchwarzMapOfOrder_zero (ω : ℂ → ℂ) : ¬ IsSchwarzMapOfOrder 0 ω := fun hω ↦
  Nat.not_succ_le_zero 0 hω.one_le

/-- Negative witness: the constant zero map does not belong to `Complex.IsSchwarzMapOfOrder n`
for any `n : ℕ`. -/
theorem not_isSchwarzMapOfOrder_zero_fun (n : ℕ) : ¬ IsSchwarzMapOfOrder n (fun _ ↦ 0) :=
  fun hω ↦ hω.iteratedDeriv_ne_zero (by simp)

/-- Positive non-vacuity witness for `Complex.IsSchwarzMapOfOrder` at every order `1 ≤ n`. -/
theorem exists_isSchwarzMapOfOrder {n : ℕ} (hn : 1 ≤ n) :
    ∃ ω : ℂ → ℂ, IsSchwarzMapOfOrder n ω :=
  ⟨fun z ↦ z ^ n, isSchwarzMapOfOrder_pow hn⟩

/-- Negative non-tautology witness for `Complex.IsSchwarzMapOfOrder` at every `n : ℕ`. -/
theorem exists_not_isSchwarzMapOfOrder (n : ℕ) :
    ∃ ω : ℂ → ℂ, ¬ IsSchwarzMapOfOrder n ω :=
  ⟨fun _ ↦ 0, not_isSchwarzMapOfOrder_zero_fun n⟩

end OfOrder

end Complex
