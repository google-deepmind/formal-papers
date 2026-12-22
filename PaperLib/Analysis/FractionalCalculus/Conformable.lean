module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Khalil Conformable Fractional Derivatives and Traveling-Wave Calculus

Formalizes the local conformable fractional derivative of Khalil, Al Horani, Yousef, and Sababheh
(*J. Comput. Appl. Math.* 264, 2014, 65–70) and Abdeljawad (*J. Comput. Appl. Math.* 279, 2015,
57–66) for functions `f : ℝ → E` valued in a real normed space `E`, establishes the positive-ray
bridge to ordinary differentiation, proves the algebraic calculus, power, product, quotient, and
chain rules, exhibits boundary degeneracy at $t = 0$ and failure of the fractional semigroup law,
and develops the traveling-wave coordinate reduction through second sequential order.

## Main declarations

* `conformableDiffQuot`, `HasConformableDerivAt`, `ConformableDifferentiableAt`,
  `conformableDeriv`, `iteratedConformableDeriv`:
  the conformable difference quotient $\varepsilon^{-1} (f(t + \varepsilon t^{1 - \alpha}) - f(t))$,
  punctured-limit differentiability predicate, totalized conformable derivative operator with
  fallback `0`, and $n$-fold sequential conformable derivative.
* `hasConformableDerivAt_iff_hasDerivAt`, `HasDerivAt.hasConformableDerivAt`,
  `conformableDifferentiableAt_iff_differentiableAt`, `conformableDeriv_eq_smul_deriv`,
  `HasConformableDerivAt.congr_of_eventuallyEq`, `conformableDeriv_congr_of_eventuallyEq`,
  `iteratedConformableDeriv_one_eq_iteratedDeriv`:
  positive-ray equivalence ($0 < t$), local germ invariance, and order-$1$ agreement with ordinary
  iterated derivatives on $(0, \infty)$.
* `hasConformableDerivAt_indicator_Ioi_zero`,
  `exists_conformableDifferentiableAt_zero_not_differentiableAt`,
  `iteratedConformableDeriv_two_ne_conformableDeriv_two_mul`:
  boundary degeneracy of $\mathbf{1}_{(0, \infty)}$ at $t = 0$ for $0 < \alpha < 1$, and
  non-semigroup sharpness ${}_t D^{2, 1/2}(\mathrm{id})(1) = 1/2 \ne 1 = {}_t D^1(\mathrm{id})(1)$.
* `hasConformableDerivAt_const`, `HasConformableDerivAt.add`, `HasConformableDerivAt.sub`,
  `HasConformableDerivAt.neg`, `HasConformableDerivAt.const_smul`,
  `HasConformableDerivAt.const_mul`, `conformableDeriv_linear_comb`, `hasConformableDerivAt_rpow`,
  `HasConformableDerivAt.mul`, `HasConformableDerivAt.div`, `HasConformableDerivAt.comp_hasDerivAt`,
  `conformableDeriv_comp_of_pos`:
  constant, linearity, real power, product, quotient, and chain rules.
* `conformableWaveCoord`, `hasConformableDerivAt_conformableWaveCoord`,
  `conformableDeriv_comp_conformableWaveCoord`,
  `iteratedConformableDeriv_two_comp_conformableWaveCoord`,
  `iteratedDeriv_comp_conformableWaveCoord_space`:
  conformable traveling-wave coordinate $\xi_{k, \alpha}(x, t) = x + k t^\alpha / \alpha$,
  first- and second-order sequential time reductions, and spatial translation invariance.

## References

* Erdogan Mehmet Ozkan, *On exact solutions of some important nonlinear conformable
  time-fractional differential equations*, arXiv:2104.14499 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Conformable Difference Quotient and Core Operators -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The conformable difference quotient `ε⁻¹ • (f (t + ε * t ^ (1 - α)) - f t)` of order `α`
for `f : ℝ → E` at `t` with step `ε`. At `ε = 0`, totalized scalar inversion gives `0`. -/
@[expose]
noncomputable def conformableDiffQuot (α : ℝ) (f : ℝ → E) (t ε : ℝ) : E :=
  ε⁻¹ • (f (t + ε * t ^ (1 - α)) - f t)

/-- Definitional unfolding formula for `conformableDiffQuot`. -/
theorem conformableDiffQuot_def (α : ℝ) (f : ℝ → E) (t ε : ℝ) :
    conformableDiffQuot α f t ε = ε⁻¹ • (f (t + ε * t ^ (1 - α)) - f t) := rfl

/-- Pointwise evaluation formula for `conformableDiffQuot`. -/
@[simp, grind =]
theorem conformableDiffQuot_apply (α : ℝ) (f : ℝ → E) (t ε : ℝ) :
    conformableDiffQuot α f t ε = ε⁻¹ • (f (t + ε * t ^ (1 - α)) - f t) := rfl

/-- At step `ε = 0`, the conformable difference quotient vanishes. -/
@[simp high]
theorem conformableDiffQuot_zero (α : ℝ) (f : ℝ → E) (t : ℝ) :
    conformableDiffQuot α f t 0 = 0 := by
  simp [conformableDiffQuot_apply]

/-- Scalar division form of `conformableDiffQuot` for real-valued functions. -/
theorem conformableDiffQuot_real_apply (α : ℝ) (f : ℝ → ℝ) (t ε : ℝ) :
    conformableDiffQuot α f t ε = (f (t + ε * t ^ (1 - α)) - f t) / ε := by
  rw [conformableDiffQuot_apply, smul_eq_mul, div_eq_inv_mul]

/-- `f : ℝ → E` has conformable derivative `f'` of order `α` at `t` if the conformable difference
quotient `conformableDiffQuot α f t ε` tends to `f'` as `ε → 0` with `ε ≠ 0`. -/
@[expose]
def HasConformableDerivAt (α : ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  Filter.Tendsto (conformableDiffQuot α f t) (nhdsWithin 0 {0}ᶜ) (nhds f')

/-- Definitional characterization of `HasConformableDerivAt`. -/
theorem hasConformableDerivAt_def {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasConformableDerivAt α f f' t ↔
      Filter.Tendsto (conformableDiffQuot α f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Simp characterization of `HasConformableDerivAt`. -/
@[simp, grind =]
theorem hasConformableDerivAt_iff {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} :
    HasConformableDerivAt α f f' t ↔
      Filter.Tendsto (conformableDiffQuot α f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Scalar difference-quotient characterization of `HasConformableDerivAt` for `f : ℝ → ℝ`. -/
theorem hasConformableDerivAt_real_iff {α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasConformableDerivAt α f f' t ↔
      Filter.Tendsto (fun ε : ℝ ↦ (f (t + ε * t ^ (1 - α)) - f t) / ε) (𝓝[≠] 0) (𝓝 f') := by
  simp only [hasConformableDerivAt_iff, ← conformableDiffQuot_real_apply]

/-- Uniqueness of the conformable derivative at `t`. -/
theorem HasConformableDerivAt.unique {α : ℝ} {f : ℝ → E} {f₁' f₂' : E} {t : ℝ}
    (h₁ : HasConformableDerivAt α f f₁' t) (h₂ : HasConformableDerivAt α f f₂' t) : f₁' = f₂' :=
  tendsto_nhds_unique h₁ h₂

/-- `f : ℝ → E` is `α`-conformably differentiable at `t` if it admits a conformable derivative
of order `α` at `t`. -/
@[expose]
def ConformableDifferentiableAt (α : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f' : E, HasConformableDerivAt α f f' t

/-- Definitional characterization of `ConformableDifferentiableAt`. -/
theorem conformableDifferentiableAt_def {α : ℝ} {f : ℝ → E} {t : ℝ} :
    ConformableDifferentiableAt α f t ↔ ∃ f' : E, HasConformableDerivAt α f f' t := Iff.rfl

/-- Equational characterization of `ConformableDifferentiableAt` for `grind`. -/
@[grind =]
theorem conformableDifferentiableAt_iff {α : ℝ} {f : ℝ → E} {t : ℝ} :
    ConformableDifferentiableAt α f t ↔ ∃ f' : E, HasConformableDerivAt α f f' t := Iff.rfl

/-- Conformable differentiability witness from `HasConformableDerivAt`. -/
theorem HasConformableDerivAt.conformableDifferentiableAt {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasConformableDerivAt α f f' t) : ConformableDifferentiableAt α f t :=
  ⟨f', h⟩

/-- The order-`α` conformable derivative of `f : ℝ → E` at `t`, or `0` if `f` is not
`α`-conformably differentiable at `t`. -/
@[expose]
noncomputable def conformableDeriv (α : ℝ) (f : ℝ → E) (t : ℝ) : E := by
  classical exact if h : ConformableDifferentiableAt α f t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `conformableDeriv`. -/
theorem conformableDeriv_def (α : ℝ) (f : ℝ → E) (t : ℝ)
    [Decidable (ConformableDifferentiableAt α f t)] :
    conformableDeriv α f t = if h : ConformableDifferentiableAt α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `conformableDeriv α f t` is the order-`α` conformable derivative of `f` at `t` whenever
`ConformableDifferentiableAt α f t` holds. -/
theorem ConformableDifferentiableAt.hasConformableDerivAt {α : ℝ} {f : ℝ → E} {t : ℝ}
    (h : ConformableDifferentiableAt α f t) :
    HasConformableDerivAt α f (conformableDeriv α f t) t := by
  classical
  rw [conformableDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any order-`α` conformable derivative `f'` of `f` at `t` equals `conformableDeriv α f t`. -/
theorem HasConformableDerivAt.conformableDeriv {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (h : HasConformableDerivAt α f f' t) : conformableDeriv α f t = f' :=
  h.conformableDifferentiableAt.hasConformableDerivAt.unique h

/-- Totalized fallback: `conformableDeriv α f t = 0` when `f` is not `α`-conformably
differentiable at `t`. -/
theorem conformableDeriv_zero_of_not_conformableDifferentiableAt {α : ℝ} {f : ℝ → E} {t : ℝ}
    (h : ¬ ConformableDifferentiableAt α f t) : conformableDeriv α f t = 0 := by
  classical
  rw [conformableDeriv_def, dite_eq_right h]

/-- The `n`-fold sequential conformable derivative of order `α` of `f : ℝ → E`. -/
@[expose]
noncomputable def iteratedConformableDeriv : ℕ → ℝ → (ℝ → E) → ℝ → E
  | 0, _, f => f
  | n + 1, α, f => conformableDeriv α (iteratedConformableDeriv n α f)

/-- Iteration characterization of `iteratedConformableDeriv`. -/
theorem iteratedConformableDeriv_def (n : ℕ) (α : ℝ) (f : ℝ → E) :
    iteratedConformableDeriv n α f = (conformableDeriv α)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedConformableDeriv, Function.iterate_succ_apply', ih]

/-- The `0`-th sequential conformable derivative of `f` is `f`. -/
@[simp, grind =]
theorem iteratedConformableDeriv_zero (α : ℝ) (f : ℝ → E) :
    iteratedConformableDeriv 0 α f = f := rfl

/-- The `1`-st sequential conformable derivative of `f` is `conformableDeriv α f`. -/
@[simp, grind =]
theorem iteratedConformableDeriv_one (α : ℝ) (f : ℝ → E) :
    iteratedConformableDeriv 1 α f = conformableDeriv α f := rfl

/-- Step recurrence for `iteratedConformableDeriv`. -/
theorem iteratedConformableDeriv_succ (n : ℕ) (α : ℝ) (f : ℝ → E) :
    iteratedConformableDeriv (n + 1) α f =
      conformableDeriv α (iteratedConformableDeriv n α f) := rfl

/-- Second sequential conformable derivative formula. -/
theorem iteratedConformableDeriv_two (α : ℝ) (f : ℝ → E) :
    iteratedConformableDeriv 2 α f = conformableDeriv α (conformableDeriv α f) := rfl

end Defs

/-! ### 2. Positive-Ray Bridge, Order-1 Agreement, and Sharpness Counterexamples -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Positive-ray equivalence**: for `0 < t`, `f : ℝ → E` has order-`α` conformable derivative
`f'` at `t` if and only if `f` has ordinary derivative `t ^ (α - 1) • f'` at `t`. -/
theorem hasConformableDerivAt_iff_hasDerivAt {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ} (ht : 0 < t) :
    HasConformableDerivAt α f f' t ↔ HasDerivAt f (t ^ (α - 1) • f') t := by
  have hc_pos : 0 < t ^ (1 - α) := Real.rpow_pos_of_pos ht (1 - α)
  have hc_inv : (t ^ (1 - α))⁻¹ = t ^ (α - 1) := by
    rw [← Real.rpow_neg ht.le, neg_sub]
  have hmul : t ^ (1 - α) * t ^ (α - 1) = 1 := by
    rw [← hc_inv, mul_inv_cancel₀ hc_pos.ne']
  have hmul' : t ^ (α - 1) * t ^ (1 - α) = 1 := by
    rw [mul_comm, hmul]
  rw [hasConformableDerivAt_iff, hasDerivAt_iff_tendsto_slope_zero]
  constructor
  · intro h
    have hscale : Filter.Tendsto (fun u : ℝ ↦ u * t ^ (α - 1)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun u : ℝ ↦ u * t ^ (α - 1)) :=
          continuous_id.mul continuous_const
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_ne_zero hu (Real.rpow_pos_of_pos ht (α - 1)).ne'
    have hcomp := ((continuous_const_smul (t ^ (α - 1))).tendsto f').comp (h.comp hscale)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [Function.comp_def, conformableDiffQuot_apply]
    rw [mul_assoc, hmul', mul_one, mul_inv_rev, ← hc_inv, inv_inv, smul_smul,
      inv_mul_cancel_left₀ hc_pos.ne']
  · intro h
    have hscale : Filter.Tendsto (fun ε : ℝ ↦ ε * t ^ (1 - α)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ ε * t ^ (1 - α)) :=
          continuous_id.mul continuous_const
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_ne_zero hε hc_pos.ne'
    have hcomp := ((continuous_const_smul (t ^ (1 - α))).tendsto (t ^ (α - 1) • f')).comp
      (h.comp hscale)
    rw [smul_smul, hmul, one_smul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [Function.comp_def, conformableDiffQuot_apply]
    rw [mul_inv_rev, smul_smul, mul_inv_cancel_left₀ hc_pos.ne']

/-- If `f : ℝ → E` has ordinary derivative `d` at `t > 0`, then `f` has order-`α` conformable
derivative `t ^ (1 - α) • d` at `t`. -/
theorem HasDerivAt.hasConformableDerivAt {f : ℝ → E} {d : E} {t : ℝ}
    (hf : HasDerivAt f d t) (α : ℝ) (ht : 0 < t) :
    HasConformableDerivAt α f (t ^ (1 - α) • d) t := by
  refine (hasConformableDerivAt_iff_hasDerivAt ht).mpr ?_
  rwa [smul_smul, ← Real.rpow_add ht, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, one_smul]

/-- Scalar specialization of `HasDerivAt.hasConformableDerivAt` for `f : ℝ → ℝ`. -/
theorem HasDerivAt.hasConformableDerivAt_real {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivAt f d t) (α : ℝ) (ht : 0 < t) :
    HasConformableDerivAt α f (t ^ (1 - α) * d) t := by
  simpa [smul_eq_mul] using hf.hasConformableDerivAt α ht

/-- On `(0, ∞)`, `α`-conformable differentiability coincides with ordinary differentiability. -/
theorem conformableDifferentiableAt_iff_differentiableAt {α : ℝ} {f : ℝ → E} {t : ℝ} (ht : 0 < t) :
    ConformableDifferentiableAt α f t ↔ DifferentiableAt ℝ f t := by
  constructor
  · rintro ⟨f', hf'⟩
    exact ((hasConformableDerivAt_iff_hasDerivAt ht).mp hf').differentiableAt
  · intro hf
    exact (hf.hasDerivAt.hasConformableDerivAt α ht).conformableDifferentiableAt

/-- For every `t > 0` and every `f : ℝ → E` (including non-differentiable `f` under the
`0`-fallback convention), `conformableDeriv α f t = t ^ (1 - α) • deriv f t`. -/
theorem conformableDeriv_eq_smul_deriv (α : ℝ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    conformableDeriv α f t = t ^ (1 - α) • deriv f t := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hf.hasDerivAt.hasConformableDerivAt α ht).conformableDeriv
  · have hnc : ¬ ConformableDifferentiableAt α f t :=
      fun hc ↦ hf ((conformableDifferentiableAt_iff_differentiableAt ht).mp hc)
    rw [conformableDeriv_zero_of_not_conformableDifferentiableAt hnc,
      deriv_zero_of_not_differentiableAt hf, smul_zero]

/-- Scalar positive-ray formula `conformableDeriv α f t = t ^ (1 - α) * deriv f t` (`0 < t`). -/
theorem conformableDeriv_eq_mul_deriv (α : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    conformableDeriv α f t = t ^ (1 - α) * deriv f t := by
  simpa [smul_eq_mul] using conformableDeriv_eq_smul_deriv α f ht

/-- Local germ invariance of `HasConformableDerivAt` near `t > 0`. -/
theorem HasConformableDerivAt.congr_of_eventuallyEq {α : ℝ} {f₁ f₂ : ℝ → E} {f' : E} {t : ℝ}
    (hf : f₁ =ᶠ[𝓝 t] f₂) (ht : 0 < t) (h : HasConformableDerivAt α f₁ f' t) :
    HasConformableDerivAt α f₂ f' t :=
  (hasConformableDerivAt_iff_hasDerivAt ht).mpr
    (((hasConformableDerivAt_iff_hasDerivAt ht).mp h).congr_of_eventuallyEq hf.symm)

/-- Local germ invariance of `conformableDeriv` near `t > 0`. -/
theorem conformableDeriv_congr_of_eventuallyEq {α : ℝ} {f₁ f₂ : ℝ → E} {t : ℝ}
    (hf : f₁ =ᶠ[𝓝 t] f₂) (ht : 0 < t) :
    conformableDeriv α f₁ t = conformableDeriv α f₂ t := by
  rw [conformableDeriv_eq_smul_deriv α f₁ ht, conformableDeriv_eq_smul_deriv α f₂ ht, hf.deriv_eq]

/-- At order `α = 1` and `t > 0`, `HasConformableDerivAt` coincides with `HasDerivAt`. -/
theorem hasConformableDerivAt_one_iff {f : ℝ → E} {f' : E} {t : ℝ} (ht : 0 < t) :
    HasConformableDerivAt 1 f f' t ↔ HasDerivAt f f' t := by
  simpa [sub_self, Real.rpow_zero, one_smul] using
    (hasConformableDerivAt_iff_hasDerivAt (α := 1) (f := f) (f' := f') ht)

/-- At order `α = 1` and `t > 0`, `conformableDeriv 1 f t = deriv f t`. -/
theorem conformableDeriv_one_eq_deriv (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    conformableDeriv 1 f t = deriv f t := by
  rw [conformableDeriv_eq_smul_deriv 1 f ht, sub_self, Real.rpow_zero, one_smul]

/-- For every `n : ℕ` and every `t > 0`, the `n`-fold sequential conformable derivative of order
`1` agrees with `iteratedDeriv n f t`. -/
theorem iteratedConformableDeriv_one_eq_iteratedDeriv (n : ℕ) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    iteratedConformableDeriv n 1 f t = iteratedDeriv n f t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedConformableDeriv_succ, conformableDeriv_one_eq_deriv _ ht, iteratedDeriv_succ]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ih hs

/-- **Sharpness counterexample 1 (boundary degeneracy at `t = 0`)**: for `0 < α < 1`, the step
indicator `Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)` has conformable derivative `0` of order
`α` at `t = 0`. -/
theorem hasConformableDerivAt_indicator_Ioi_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasConformableDerivAt α (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) 0 0 := by
  have h_bd : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩
  rw [hasConformableDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp [conformableDiffQuot_apply, Real.zero_rpow h_bd.1.ne']

/-- For `0 < α < 1`, there exists `f : ℝ → ℝ` that is `α`-conformably differentiable at `0` yet
fails to be ordinarily differentiable at `0`. -/
theorem exists_conformableDifferentiableAt_zero_not_differentiableAt {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ f : ℝ → ℝ, ConformableDifferentiableAt α f 0 ∧ ¬ DifferentiableAt ℝ f 0 := by
  refine ⟨Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ),
    (hasConformableDerivAt_indicator_Ioi_zero hα0 hα1).conformableDifferentiableAt, ?_⟩
  intro hdiff
  have hcont : ContinuousAt (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) 0 :=
    hdiff.continuousAt
  have ht0 : Filter.Tendsto (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Set.indicator_of_notMem] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Filter.Tendsto (Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [Set.indicator_of_mem (mem_Ioi.mpr hs)]
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

/-- **Sharpness counterexample 2 (failure of the semigroup law)**: at `α = 1 / 2`, sequential
iteration gives `iteratedConformableDeriv 2 (1 / 2) id 1 = 1 / 2`, whereas
`conformableDeriv (2 * (1 / 2)) id 1 = 1`. -/
theorem iteratedConformableDeriv_two_ne_conformableDeriv_two_mul :
    iteratedConformableDeriv 2 (1 / 2) (id : ℝ → ℝ) 1 ≠
      conformableDeriv (2 * (1 / 2)) (id : ℝ → ℝ) 1 := by
  have heq : conformableDeriv (1 / 2) (id : ℝ → ℝ) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ s ^ (1 / 2 : ℝ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    rw [conformableDeriv_eq_mul_deriv (1 / 2) id hs, deriv_id, mul_one]
    norm_num
  have hlhs : iteratedConformableDeriv 2 (1 / 2) (id : ℝ → ℝ) 1 = 1 / 2 := by
    rw [iteratedConformableDeriv_two, conformableDeriv_congr_of_eventuallyEq heq zero_lt_one,
      conformableDeriv_eq_mul_deriv (1 / 2) _ zero_lt_one, Real.deriv_rpow_const]
    norm_num
  have hrhs : conformableDeriv (2 * (1 / 2)) (id : ℝ → ℝ) 1 = 1 := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, conformableDeriv_one_eq_deriv id zero_lt_one,
      deriv_id]
  rw [hlhs, hrhs]
  norm_num

end Bridge

/-! ### 3. Conformable Algebraic Calculus, Power Law, and Chain Rule -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant functions have conformable derivative `0` at every `t : ℝ`. -/
theorem hasConformableDerivAt_const (α : ℝ) (c : E) (t : ℝ) :
    HasConformableDerivAt α (fun _ ↦ c) 0 t := by
  rw [hasConformableDerivAt_iff]
  refine tendsto_const_nhds.congr (fun ε ↦ ?_)
  simp [conformableDiffQuot_apply]

/-- Constant functions are `α`-conformably differentiable at every `t : ℝ`. -/
theorem conformableDifferentiableAt_const (α : ℝ) (c : E) (t : ℝ) :
    ConformableDifferentiableAt α (fun _ ↦ c) t :=
  (hasConformableDerivAt_const α c t).conformableDifferentiableAt

/-- The conformable derivative of a constant function is `0`. -/
@[simp]
theorem conformableDeriv_const (α : ℝ) (c : E) (t : ℝ) :
    conformableDeriv α (fun _ ↦ c) t = 0 :=
  (hasConformableDerivAt_const α c t).conformableDeriv

/-- Pointwise addition rule for `HasConformableDerivAt` (valid at all `t : ℝ`). -/
theorem HasConformableDerivAt.add {α : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasConformableDerivAt α f f' t) (hg : HasConformableDerivAt α g g' t) :
    HasConformableDerivAt α (fun s ↦ f s + g s) (f' + g') t := by
  refine (Filter.Tendsto.add hf hg).congr fun ε ↦ ?_
  simp only [conformableDiffQuot_apply, ← smul_add]
  congr 1
  abel

/-- Pointwise subtraction rule for `HasConformableDerivAt` (valid at all `t : ℝ`). -/
theorem HasConformableDerivAt.sub {α : ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}
    (hf : HasConformableDerivAt α f f' t) (hg : HasConformableDerivAt α g g' t) :
    HasConformableDerivAt α (fun s ↦ f s - g s) (f' - g') t := by
  refine (Filter.Tendsto.sub hf hg).congr fun ε ↦ ?_
  simp only [conformableDiffQuot_apply, ← smul_sub]
  congr 1
  abel

/-- Pointwise negation rule for `HasConformableDerivAt` (valid at all `t : ℝ`). -/
theorem HasConformableDerivAt.neg {α : ℝ} {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasConformableDerivAt α f f' t) :
    HasConformableDerivAt α (fun s ↦ -f s) (-f') t := by
  refine (Filter.Tendsto.neg hf).congr fun ε ↦ ?_
  simp only [conformableDiffQuot_apply, ← smul_neg]
  congr 1
  abel

/-- Left scalar multiplication rule for `HasConformableDerivAt` (valid at all `t : ℝ`). -/
theorem HasConformableDerivAt.const_smul {α : ℝ} (c : ℝ) {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasConformableDerivAt α f f' t) :
    HasConformableDerivAt α (fun s ↦ c • f s) (c • f') t := by
  refine (Filter.Tendsto.const_smul hf c).congr fun ε ↦ ?_
  simp only [conformableDiffQuot_apply, ← smul_sub, smul_comm c]

/-- Left scalar multiplication rule for `HasConformableDerivAt` on `ℝ → ℝ` (valid at all `t`). -/
theorem HasConformableDerivAt.const_mul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasConformableDerivAt α f f' t) :
    HasConformableDerivAt α (fun s ↦ c * f s) (c * f') t := by
  simpa [smul_eq_mul] using hf.const_smul c

/-- Addition preserves `ConformableDifferentiableAt`. -/
theorem ConformableDifferentiableAt.add {α : ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    ConformableDifferentiableAt α (fun s ↦ f s + g s) t :=
  (hf.hasConformableDerivAt.add hg.hasConformableDerivAt).conformableDifferentiableAt

/-- Subtraction preserves `ConformableDifferentiableAt`. -/
theorem ConformableDifferentiableAt.sub {α : ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    ConformableDifferentiableAt α (fun s ↦ f s - g s) t :=
  (hf.hasConformableDerivAt.sub hg.hasConformableDerivAt).conformableDifferentiableAt

/-- Negation preserves `ConformableDifferentiableAt`. -/
theorem ConformableDifferentiableAt.neg {α : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) :
    ConformableDifferentiableAt α (fun s ↦ -f s) t :=
  hf.hasConformableDerivAt.neg.conformableDifferentiableAt

/-- Scalar multiplication preserves `ConformableDifferentiableAt`. -/
theorem ConformableDifferentiableAt.const_smul {α : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) (c : ℝ) :
    ConformableDifferentiableAt α (fun s ↦ c • f s) t :=
  (hf.hasConformableDerivAt.const_smul c).conformableDifferentiableAt

/-- Multiplication by a constant preserves `ConformableDifferentiableAt` on `ℝ → ℝ`. -/
theorem ConformableDifferentiableAt.const_mul {α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) (c : ℝ) :
    ConformableDifferentiableAt α (fun s ↦ c * f s) t :=
  (hf.hasConformableDerivAt.const_mul c).conformableDifferentiableAt

/-- Sum rule for `conformableDeriv`. -/
theorem conformableDeriv_add {α : ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ f s + g s) t =
      conformableDeriv α f t + conformableDeriv α g t :=
  (hf.hasConformableDerivAt.add hg.hasConformableDerivAt).conformableDeriv

/-- Difference rule for `conformableDeriv`. -/
theorem conformableDeriv_sub {α : ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ f s - g s) t =
      conformableDeriv α f t - conformableDeriv α g t :=
  (hf.hasConformableDerivAt.sub hg.hasConformableDerivAt).conformableDeriv

/-- Scalar multiplication rule for `conformableDeriv`. -/
theorem conformableDeriv_const_smul {α : ℝ} (c : ℝ) {f : ℝ → E} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) :
    conformableDeriv α (fun s ↦ c • f s) t = c • conformableDeriv α f t :=
  (hf.hasConformableDerivAt.const_smul c).conformableDeriv

/-- Left constant multiplication rule for `conformableDeriv` on `ℝ → ℝ`. -/
theorem conformableDeriv_const_mul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : ConformableDifferentiableAt α f t) :
    conformableDeriv α (fun s ↦ c * f s) t = c * conformableDeriv α f t :=
  (hf.hasConformableDerivAt.const_mul c).conformableDeriv

/-- `ℝ`-linearity of `conformableDeriv` on linear combinations `a * f s + b * g s`. -/
theorem conformableDeriv_linear_comb {α a b t : ℝ} {f g : ℝ → ℝ}
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ a * f s + b * g s) t =
      a * conformableDeriv α f t + b * conformableDeriv α g t :=
  ((hf.hasConformableDerivAt.const_mul a).add
    (hg.hasConformableDerivAt.const_mul b)).conformableDeriv

/-- **Real power law**: for every `p : ℝ` and `t > 0`, `s ↦ s ^ p` has order-`α` conformable
derivative `p * t ^ (p - α)` at `t`. -/
theorem hasConformableDerivAt_rpow (α p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasConformableDerivAt α (fun s : ℝ ↦ s ^ p) (p * t ^ (p - α)) t := by
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).hasConformableDerivAt_real α ht
  convert hd using 1
  rw [← mul_assoc, mul_comm (t ^ (1 - α)) p, mul_assoc, ← Real.rpow_add ht]
  congr 2
  ring

/-- For every `p : ℝ` and `t > 0`, `s ↦ s ^ p` is `α`-conformably differentiable at `t`. -/
theorem conformableDifferentiableAt_rpow (α p : ℝ) {t : ℝ} (ht : 0 < t) :
    ConformableDifferentiableAt α (fun s : ℝ ↦ s ^ p) t :=
  (hasConformableDerivAt_rpow α p ht).conformableDifferentiableAt

/-- For every `p : ℝ` and `t > 0`, `conformableDeriv α (fun s ↦ s ^ p) t = p * t ^ (p - α)`. -/
theorem conformableDeriv_rpow (α p : ℝ) {t : ℝ} (ht : 0 < t) :
    conformableDeriv α (fun s : ℝ ↦ s ^ p) t = p * t ^ (p - α) :=
  (hasConformableDerivAt_rpow α p ht).conformableDeriv

/-- **Leibniz product rule** for `HasConformableDerivAt` at `t > 0`. -/
theorem HasConformableDerivAt.mul {α : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ} (ht : 0 < t)
    (hf : HasConformableDerivAt α f df t) (hg : HasConformableDerivAt α g dg t) :
    HasConformableDerivAt α (fun s ↦ f s * g s) (f t * dg + g t * df) t := by
  have hf' := (hasConformableDerivAt_iff_hasDerivAt ht).mp hf
  have hg' := (hasConformableDerivAt_iff_hasDerivAt ht).mp hg
  refine (hasConformableDerivAt_iff_hasDerivAt ht).mpr ?_
  convert hf'.mul hg' using 1
  simp only [smul_eq_mul]
  ring

/-- Product preserves `ConformableDifferentiableAt` at `t > 0`. -/
theorem ConformableDifferentiableAt.mul {α : ℝ} {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    ConformableDifferentiableAt α (fun s ↦ f s * g s) t :=
  (hf.hasConformableDerivAt.mul ht hg.hasConformableDerivAt).conformableDifferentiableAt

/-- **Leibniz product rule** for `conformableDeriv` at `t > 0`. -/
theorem conformableDeriv_mul {α : ℝ} {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ f s * g s) t =
      f t * conformableDeriv α g t + g t * conformableDeriv α f t :=
  (hf.hasConformableDerivAt.mul ht hg.hasConformableDerivAt).conformableDeriv

/-- **Quotient rule** for `HasConformableDerivAt` at `t > 0` when `g t ≠ 0`. -/
theorem HasConformableDerivAt.div {α : ℝ} {f g : ℝ → ℝ} {df dg t : ℝ} (ht : 0 < t)
    (hf : HasConformableDerivAt α f df t) (hg : HasConformableDerivAt α g dg t)
    (hg0 : g t ≠ 0) :
    HasConformableDerivAt α (fun s ↦ f s / g s) ((g t * df - f t * dg) / (g t) ^ 2) t := by
  have hf' := (hasConformableDerivAt_iff_hasDerivAt ht).mp hf
  have hg' := (hasConformableDerivAt_iff_hasDerivAt ht).mp hg
  refine (hasConformableDerivAt_iff_hasDerivAt ht).mpr ?_
  convert hf'.div hg' hg0 using 1
  simp only [smul_eq_mul]
  ring

/-- Quotient preserves `ConformableDifferentiableAt` at `t > 0` when `g t ≠ 0`. -/
theorem ConformableDifferentiableAt.div {α : ℝ} {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t)
    (hg0 : g t ≠ 0) :
    ConformableDifferentiableAt α (fun s ↦ f s / g s) t :=
  (hf.hasConformableDerivAt.div ht hg.hasConformableDerivAt hg0).conformableDifferentiableAt

/-- **Quotient rule** for `conformableDeriv` at `t > 0` when `g t ≠ 0`. -/
theorem conformableDeriv_div {α : ℝ} {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ConformableDifferentiableAt α f t) (hg : ConformableDifferentiableAt α g t)
    (hg0 : g t ≠ 0) :
    conformableDeriv α (fun s ↦ f s / g s) t =
      (g t * conformableDeriv α f t - f t * conformableDeriv α g t) / (g t) ^ 2 :=
  (hf.hasConformableDerivAt.div ht hg.hasConformableDerivAt hg0).conformableDeriv

/-- **Conformable chain rule** for `HasConformableDerivAt`: for `t > 0`, if `g` has conformable
derivative `dg` at `t` and `f` has ordinary derivative `df` at `g t`, then `f ∘ g` has
conformable derivative `dg * df` at `t`. -/
theorem HasConformableDerivAt.comp_hasDerivAt {α t dg df : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hg : HasConformableDerivAt α g dg t) (hf : HasDerivAt f df (g t)) :
    HasConformableDerivAt α (f ∘ g) (dg * df) t := by
  have hg' := (hasConformableDerivAt_iff_hasDerivAt ht).mp hg
  refine (hasConformableDerivAt_iff_hasDerivAt ht).mpr ?_
  convert hf.comp t hg' using 1
  simp only [smul_eq_mul]
  ring

/-- Composition of an `α`-conformably differentiable inner map at `t > 0` with an ordinarily
differentiable outer map at `g t` is `α`-conformably differentiable at `t`. -/
theorem conformableDifferentiableAt_comp_of_differentiableAt {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hg : ConformableDifferentiableAt α g t) (hf : DifferentiableAt ℝ f (g t)) :
    ConformableDifferentiableAt α (f ∘ g) t :=
  (hg.hasConformableDerivAt.comp_hasDerivAt ht hf.hasDerivAt).conformableDifferentiableAt

/-- Chain rule formula `conformableDeriv α (f ∘ g) t = t ^ (1 - α) * deriv g t * deriv f (g t)`
under ordinary differentiability of `f` at `g t`. -/
theorem conformableDeriv_comp_of_differentiableAt {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hg : ConformableDifferentiableAt α g t) (hf : DifferentiableAt ℝ f (g t)) :
    conformableDeriv α (f ∘ g) t = t ^ (1 - α) * deriv g t * deriv f (g t) := by
  rw [(hg.hasConformableDerivAt.comp_hasDerivAt ht hf.hasDerivAt).conformableDeriv,
    conformableDeriv_eq_mul_deriv α g ht]

/-- When `g t > 0` and `f` is `α`-conformably differentiable at `g t`, `f ∘ g` is `α`-conformably
differentiable at `t > 0`. -/
theorem conformableDifferentiableAt_comp_of_pos {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hgt : 0 < g t) (hg : ConformableDifferentiableAt α g t)
    (hf : ConformableDifferentiableAt α f (g t)) :
    ConformableDifferentiableAt α (f ∘ g) t :=
  conformableDifferentiableAt_comp_of_differentiableAt ht hg
    ((conformableDifferentiableAt_iff_differentiableAt hgt).mp hf)

/-- Abdeljawad's chain rule formula when `g t > 0` and `f` is `α`-conformably differentiable at
`g t`. -/
theorem conformableDeriv_comp_of_pos {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t) (hgt : 0 < g t)
    (hg : ConformableDifferentiableAt α g t) (hf : ConformableDifferentiableAt α f (g t)) :
    conformableDeriv α (f ∘ g) t = t ^ (1 - α) * deriv g t * deriv f (g t) :=
  conformableDeriv_comp_of_differentiableAt ht hg
    ((conformableDifferentiableAt_iff_differentiableAt hgt).mp hf)

end Calculus

/-! ### 4. Conformable Traveling-Wave Coordinate and Second-Order Reduction -/

section TravelingWave

/-- The conformable traveling-wave coordinate `ξ_{k, α}(x, t) = x + k * (t ^ α / α)`. -/
@[expose]
noncomputable def conformableWaveCoord (k α x t : ℝ) : ℝ :=
  x + k * (t ^ α / α)

/-- Definitional unfolding of `conformableWaveCoord`. -/
theorem conformableWaveCoord_def (k α x t : ℝ) :
    conformableWaveCoord k α x t = x + k * (t ^ α / α) := rfl

/-- Pointwise evaluation formula for `conformableWaveCoord`. -/
@[simp, grind =]
theorem conformableWaveCoord_apply (k α x t : ℝ) :
    conformableWaveCoord k α x t = x + k * (t ^ α / α) := rfl

/-- Time continuity of the conformable traveling-wave coordinate at `t > 0`. -/
theorem continuousAt_conformableWaveCoord_time {k α x t : ℝ} (ht : 0 < t) :
    ContinuousAt (conformableWaveCoord k α x) t := by
  rw [funext (conformableWaveCoord_apply k α x)]
  exact ((continuousAt_id.rpow_const (Or.inl ht.ne')).div_const α).const_mul k |>.const_add x

/-- Ordinary time derivative of the conformable traveling-wave coordinate at `t > 0` (`α ≠ 0`). -/
theorem hasDerivAt_conformableWaveCoord_time (k : ℝ) {α : ℝ} (hα : α ≠ 0) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (conformableWaveCoord k α x) (k * t ^ (α - 1)) t := by
  rw [funext (conformableWaveCoord_apply k α x)]
  have hd := (((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α).const_mul
    k).const_add x
  rwa [mul_div_cancel_left₀ _ hα] at hd

/-- Conformable time derivative of `conformableWaveCoord k α x` at `t > 0` (`α ≠ 0`) equals
the wave speed `k`. -/
theorem hasConformableDerivAt_conformableWaveCoord (k : ℝ) {α : ℝ} (hα : α ≠ 0) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasConformableDerivAt α (conformableWaveCoord k α x) k t := by
  have hd := (hasDerivAt_conformableWaveCoord_time k hα x ht).hasConformableDerivAt_real α ht
  convert hd using 1
  rw [← mul_assoc, mul_comm (t ^ (1 - α)) k, mul_assoc, ← Real.rpow_add ht]
  simp

/-- Evaluated conformable derivative `conformableDeriv α (conformableWaveCoord k α x) t = k`. -/
theorem conformableDeriv_conformableWaveCoord (k : ℝ) {α : ℝ} (hα : α ≠ 0) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    conformableDeriv α (conformableWaveCoord k α x) t = k :=
  (hasConformableDerivAt_conformableWaveCoord k hα x ht).conformableDeriv

/-- First-order conformable wave reduction in `HasConformableDerivAt` form. -/
theorem hasConformableDerivAt_comp_conformableWaveCoord {k α x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {U : ℝ → ℝ} {U' : ℝ} (hU : HasDerivAt U U' (conformableWaveCoord k α x t)) :
    HasConformableDerivAt α (fun s ↦ U (conformableWaveCoord k α x s)) (k * U') t :=
  (hasConformableDerivAt_conformableWaveCoord k hα x ht).comp_hasDerivAt ht hU

/-- A wave profile `U` differentiable at `conformableWaveCoord k α x t` yields an
`α`-conformably differentiable time profile at `t > 0` (`α ≠ 0`). -/
theorem conformableDifferentiableAt_comp_conformableWaveCoord {k α x t : ℝ} (hα : α ≠ 0)
    (ht : 0 < t) {U : ℝ → ℝ} (hU : DifferentiableAt ℝ U (conformableWaveCoord k α x t)) :
    ConformableDifferentiableAt α (fun s ↦ U (conformableWaveCoord k α x s)) t :=
  (hasConformableDerivAt_comp_conformableWaveCoord hα ht hU.hasDerivAt).conformableDifferentiableAt

/-- **First-order traveling-wave reduction**:
`conformableDeriv α (fun s ↦ U (conformableWaveCoord k α x s)) t = k * deriv U (...)`. -/
theorem conformableDeriv_comp_conformableWaveCoord {k α x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    {U : ℝ → ℝ} (hU : DifferentiableAt ℝ U (conformableWaveCoord k α x t)) :
    conformableDeriv α (fun s ↦ U (conformableWaveCoord k α x s)) t =
      k * deriv U (conformableWaveCoord k α x t) :=
  (hasConformableDerivAt_comp_conformableWaveCoord hα ht hU.hasDerivAt).conformableDeriv

/-- When `U` is $C^2$ at `conformableWaveCoord k α x t`, the traveling-wave profile is
`α`-conformably differentiable in time on a neighborhood of `t > 0`. -/
theorem eventually_conformableDifferentiableAt_comp_conformableWaveCoord {k α x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) {U : ℝ → ℝ}
    (hU : ContDiffAt ℝ 2 U (conformableWaveCoord k α x t)) :
    ∀ᶠ s in 𝓝 t, ConformableDifferentiableAt α (fun τ ↦ U (conformableWaveCoord k α x τ)) s := by
  have hevU : ∀ᶠ y in 𝓝 (conformableWaveCoord k α x t), ContDiffAt ℝ 2 U y :=
    hU.eventually (by simp)
  have hevs : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 U (conformableWaveCoord k α x s) :=
    (continuousAt_conformableWaveCoord_time ht).tendsto.eventually hevU
  filter_upwards [Ioi_mem_nhds ht, hevs] with s hs hUs
  exact conformableDifferentiableAt_comp_conformableWaveCoord hα hs
    (hUs.differentiableAt (by norm_num))

private lemma hasConformableDerivAt_conformableDeriv_comp_wave {k α x t : ℝ} (hα : α ≠ 0)
    (ht : 0 < t) {U : ℝ → ℝ} (hU : ContDiffAt ℝ 2 U (conformableWaveCoord k α x t)) :
    HasConformableDerivAt α
      (conformableDeriv α (fun τ ↦ U (conformableWaveCoord k α x τ)))
      (k ^ 2 * iteratedDeriv 2 U (conformableWaveCoord k α x t)) t := by
  have hevU : ∀ᶠ y in 𝓝 (conformableWaveCoord k α x t), ContDiffAt ℝ 2 U y :=
    hU.eventually (by simp)
  have hevs : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 U (conformableWaveCoord k α x s) :=
    (continuousAt_conformableWaveCoord_time ht).tendsto.eventually hevU
  have hev_eq : (fun s ↦ k * deriv U (conformableWaveCoord k α x s)) =ᶠ[𝓝 t]
      conformableDeriv α (fun τ ↦ U (conformableWaveCoord k α x τ)) := by
    filter_upwards [Ioi_mem_nhds ht, hevs] with s hs hUs
    exact (conformableDeriv_comp_conformableWaveCoord hα hs
      (hUs.differentiableAt (by norm_num))).symm
  have hdU' : HasDerivAt (deriv U) (iteratedDeriv 2 U (conformableWaveCoord k α x t))
      (conformableWaveCoord k α x t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hU.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hcomp : HasConformableDerivAt α
      (fun s ↦ k * deriv U (conformableWaveCoord k α x s))
      (k ^ 2 * iteratedDeriv 2 U (conformableWaveCoord k α x t)) t := by
    have h1 := (hasConformableDerivAt_comp_conformableWaveCoord hα ht hdU').const_mul k
    convert h1 using 1
    ring
  exact hcomp.congr_of_eventuallyEq hev_eq ht

/-- When `U` is $C^2$ at `conformableWaveCoord k α x t`, the first conformable time derivative
is itself `α`-conformably differentiable at `t > 0`. -/
theorem conformableDifferentiableAt_conformableDeriv_comp_conformableWaveCoord {k α x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) {U : ℝ → ℝ}
    (hU : ContDiffAt ℝ 2 U (conformableWaveCoord k α x t)) :
    ConformableDifferentiableAt α
      (conformableDeriv α (fun τ ↦ U (conformableWaveCoord k α x τ))) t :=
  (hasConformableDerivAt_conformableDeriv_comp_wave hα ht hU).conformableDifferentiableAt

/-- **Second-order sequential traveling-wave reduction**:
for `α ≠ 0`, `t > 0`, and `U` of class $C^2$ at `conformableWaveCoord k α x t`,
`iteratedConformableDeriv 2 α (fun τ ↦ U (conformableWaveCoord k α x τ)) t = k ^ 2 * U''(...)`. -/
theorem iteratedConformableDeriv_two_comp_conformableWaveCoord {k α x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) {U : ℝ → ℝ}
    (hU : ContDiffAt ℝ 2 U (conformableWaveCoord k α x t)) :
    iteratedConformableDeriv 2 α (fun τ ↦ U (conformableWaveCoord k α x τ)) t =
      k ^ 2 * iteratedDeriv 2 U (conformableWaveCoord k α x t) := by
  rw [iteratedConformableDeriv_two]
  exact (hasConformableDerivAt_conformableDeriv_comp_wave hα ht hU).conformableDeriv

/-- Spatial translation preserves `ContDiffAt` regularity of `U ∘ conformableWaveCoord`. -/
theorem contDiffAt_comp_conformableWaveCoord_space {n : WithTop ℕ∞} {k α t x : ℝ} {U : ℝ → ℝ}
    (hU : ContDiffAt ℝ n U (conformableWaveCoord k α x t)) :
    ContDiffAt ℝ n (fun y ↦ U (conformableWaveCoord k α y t)) x := by
  simpa only [conformableWaveCoord_apply, Function.comp_def] using
    hU.comp x (contDiffAt_fun_id.add contDiffAt_const)

/-- Spatial first-derivative translation identity for `U ∘ conformableWaveCoord`. -/
theorem deriv_comp_conformableWaveCoord_space (k α t : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ U (conformableWaveCoord k α y t)) x =
      deriv U (conformableWaveCoord k α x t) := by
  simpa only [conformableWaveCoord_apply] using deriv_comp_add_const U (k * (t ^ α / α)) x

/-- Spatial `n`-th iterated-derivative translation identity for `U ∘ conformableWaveCoord`. -/
theorem iteratedDeriv_comp_conformableWaveCoord_space (n : ℕ) (k α t : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ U (conformableWaveCoord k α y t)) x =
      iteratedDeriv n U (conformableWaveCoord k α x t) := by
  simpa only [conformableWaveCoord_apply] using
    congrFun (iteratedDeriv_comp_add_const (n := n) (f := U) (k * (t ^ α / α))) x

end TravelingWave
