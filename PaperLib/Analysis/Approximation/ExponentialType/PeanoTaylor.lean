module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pointwise Iterated Differentiability and Peano's Taylor Theorem on Intervals

Single-point classical iterated differentiability on subsets of `ℝ`, pointwise linearity and
Leibniz product formulas without neighborhood continuity of the top derivative, shifted-power
product evaluation at the expansion center, Peano's Taylor theorem with `=o[𝓝[I] x]` remainder on
convex sets, and an explicit oscillatory witness separating pointwise second-order
differentiability from `ContDiffAt ℝ 2`.

## Main declarations

* `HasIteratedDerivOrderWithinAt`, `HasIteratedDerivOrderAt`: predicates expressing that
  `f : ℝ → ℝ` possesses a classical iterated derivative of order `s` at `x` within `I` (or on
  `ℝ`), together with neighborhood congruence, interior/closure bridges, order monotonicity,
  order-splitting (`HasIteratedDerivOrderWithinAt.iteratedDerivWithin`), and `ContDiff` bridges.
* `HasIteratedDerivOrderWithinAt.add`, `HasIteratedDerivOrderWithinAt.sub`,
  `HasIteratedDerivOrderWithinAt.finset_sum`, `HasIteratedDerivOrderWithinAt.mul`,
  `iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt`,
  `iteratedDerivWithin_sub_of_hasIteratedDerivOrderWithinAt`,
  `iteratedDerivWithin_finset_sum_of_hasIteratedDerivOrderWithinAt`,
  `iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt`,
  `iteratedDerivWithin_id_mul_of_hasIteratedDerivOrderWithinAt`: single-point linearity and
  Leibniz product rule for `iteratedDerivWithin` under `HasIteratedDerivOrderWithinAt`.
* `Real.centerShift`, `iteratedDerivWithin_centerShift_pow_mul`,
  `iteratedDerivWithin_centerShift_mul`: the centered shift `t ↦ t - x` and exact evaluation of
  `iteratedDerivWithin s (fun t ↦ (t - x) ^ m * f t) I x` at the center `x`.
* `peano_taylor_zero_isLittleO`, `peano_taylor_isLittleO`: Peano's Taylor theorem at a single
  point of a convex set `I ⊆ ℝ`.
* `Real.quarticOscillation`, `Real.hasIteratedDerivOrderAt_two_quarticOscillation`,
  `Real.iteratedDeriv_two_quarticOscillation`, `Real.not_contDiffAt_two_quarticOscillation`:
  the benchmark function `t ↦ t ^ 4 * Real.sin (1 / t)` possessing a classical second derivative
  at `0` while failing to be `C^2` at `0`.

## References

* Ulrich Abel, *Simultaneous approximation by operators of exponential type*, arXiv:2309.09099
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Nat Topology

/-! ### 1. Pointwise Iterated Differentiability Predicates -/

/-- `HasIteratedDerivOrderWithinAt s f I x` expresses that `f : ℝ → ℝ` possesses a classical
derivative of order `s` at `x` within `I`: trivially for `s = 0`, `DifferentiableWithinAt ℝ f I x`
for `s = 1`, and for `s = k + 2` that `f` is differentiable within `I` on a `𝓝[I] x`-neighborhood
and `derivWithin f I` possesses a derivative of order `k + 1` at `x` within `I`. -/
def HasIteratedDerivOrderWithinAt : ℕ → (ℝ → ℝ) → Set ℝ → ℝ → Prop
  | 0, _, _, _ => True
  | 1, f, I, x => DifferentiableWithinAt ℝ f I x
  | k + 2, f, I, x =>
      (∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ f I y) ∧
        HasIteratedDerivOrderWithinAt (k + 1) (derivWithin f I) I x

/-- Whole-line specialization of `HasIteratedDerivOrderWithinAt` (`I = Set.univ`). -/
def HasIteratedDerivOrderAt (s : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  HasIteratedDerivOrderWithinAt s f Set.univ x

/-- Explicit unfolding of `HasIteratedDerivOrderWithinAt` by order cases. -/
theorem hasIteratedDerivOrderWithinAt_def (s : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    HasIteratedDerivOrderWithinAt s f I x ↔
      match s with
      | 0 => True
      | 1 => DifferentiableWithinAt ℝ f I x
      | k + 2 =>
          (∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ f I y) ∧
            HasIteratedDerivOrderWithinAt (k + 1) (derivWithin f I) I x := by
  cases s with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =] theorem hasIteratedDerivOrderWithinAt_zero (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    HasIteratedDerivOrderWithinAt 0 f I x ↔ True := Iff.rfl

@[simp, grind =] theorem hasIteratedDerivOrderWithinAt_one (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    HasIteratedDerivOrderWithinAt 1 f I x ↔ DifferentiableWithinAt ℝ f I x := Iff.rfl

@[simp, grind =] theorem hasIteratedDerivOrderWithinAt_succ_succ (k : ℕ) (f : ℝ → ℝ) (I : Set ℝ)
    (x : ℝ) : HasIteratedDerivOrderWithinAt (k + 2) f I x ↔
      (∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ f I y) ∧
        HasIteratedDerivOrderWithinAt (k + 1) (derivWithin f I) I x := Iff.rfl

/-- Explicit unfolding of `HasIteratedDerivOrderAt`. -/
theorem hasIteratedDerivOrderAt_def (s : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivOrderAt s f x = HasIteratedDerivOrderWithinAt s f Set.univ x := rfl

@[simp, grind =] theorem hasIteratedDerivOrderAt_iff (s : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivOrderAt s f x ↔ HasIteratedDerivOrderWithinAt s f Set.univ x := Iff.rfl

@[simp high, grind =] theorem hasIteratedDerivOrderAt_zero (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivOrderAt 0 f x ↔ True := Iff.rfl

@[simp high, grind =] theorem hasIteratedDerivOrderAt_one (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivOrderAt 1 f x ↔ DifferentiableAt ℝ f x := differentiableWithinAt_univ

/-- Recursive unfolding of `HasIteratedDerivOrderAt` at order `k + 2`. -/
theorem hasIteratedDerivOrderAt_succ_succ (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    HasIteratedDerivOrderAt (k + 2) f x ↔
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ HasIteratedDerivOrderAt (k + 1) (deriv f) x := by
  simp [HasIteratedDerivOrderAt, nhdsWithin_univ, differentiableWithinAt_univ]

/-! ### 2. Congruence, Neighborhood Reduction, Monotonicity, Splitting, and `ContDiff` Bridges -/

/-- Pointwise iterated differentiability within `I` at `x` depends only on the `𝓝[I] x`-germ and
value at `x`. -/
theorem Filter.EventuallyEq.hasIteratedDerivOrderWithinAt_iff {s : ℕ} {f g : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hfg : f =ᶠ[𝓝[I] x] g) (hx : f x = g x) :
    HasIteratedDerivOrderWithinAt s f I x ↔ HasIteratedDerivOrderWithinAt s g I x := by
  induction s using Nat.strong_induction_on generalizing f g with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => exact hfg.differentiableWithinAt_iff hx
    | k + 2 =>
      obtain ⟨U, hU_open, hxU, hU_eq⟩ := mem_nhdsWithin.mp hfg
      have hdiff : (∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ f I y) ↔
          ∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ g I y := by
        refine eventually_congr ?_
        filter_upwards [inter_mem_nhdsWithin I (hU_open.mem_nhds hxU)] with y hy
        have hy_ev : f =ᶠ[𝓝[I] y] g := by
          filter_upwards [inter_mem_nhdsWithin I (hU_open.mem_nhds hy.2)] with z hz
          exact hU_eq ⟨hz.2, hz.1⟩
        exact hy_ev.differentiableWithinAt_iff (hU_eq ⟨hy.2, hy.1⟩)
      have hderiv_ev : derivWithin f I =ᶠ[𝓝[I] x] derivWithin g I := by
        simpa only [iteratedDerivWithin_one] using hfg.iteratedDerivWithin 1
      have hderiv_x : derivWithin f I x = derivWithin g I x := by
        simpa only [iteratedDerivWithin_one] using hfg.iteratedDerivWithin_eq hx (n := 1)
      simp only [hasIteratedDerivOrderWithinAt_succ_succ]
      exact and_congr hdiff (ih (k + 1) (Nat.lt_succ_self (k + 1)) hderiv_ev hderiv_x)

/-- Two functions agreeing on `I` have identical iterated differentiability within `I` at any
point `x ∈ I`. -/
theorem HasIteratedDerivOrderWithinAt.congr_of_eqOn {s : ℕ} {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (h : Set.EqOn f g I) (hx : x ∈ I) :
    HasIteratedDerivOrderWithinAt s f I x ↔ HasIteratedDerivOrderWithinAt s g I x :=
  h.eventuallyEq_nhdsWithin.hasIteratedDerivOrderWithinAt_iff (h hx)

/-- When `I` is a neighborhood of `x`, iterated differentiability within `I` at `x` coincides
with whole-line iterated differentiability at `x`. -/
theorem hasIteratedDerivOrderWithinAt_iff_hasIteratedDerivOrderAt {s : ℕ} {f : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hI : I ∈ 𝓝 x) :
    HasIteratedDerivOrderWithinAt s f I x ↔ HasIteratedDerivOrderAt s f x := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 =>
      simp only [hasIteratedDerivOrderWithinAt_one, hasIteratedDerivOrderAt_one]
      exact ⟨fun h ↦ h.differentiableAt hI, fun h ↦ h.differentiableWithinAt⟩
    | k + 2 =>
      rw [hasIteratedDerivOrderWithinAt_succ_succ, hasIteratedDerivOrderAt_succ_succ,
        nhdsWithin_eq_nhds.mpr hI]
      have hnhds : ∀ᶠ y in 𝓝 x, I ∈ 𝓝 y := eventually_mem_nhds_iff.mpr hI
      have hdiff :
          (∀ᶠ y in 𝓝 x, DifferentiableWithinAt ℝ f I y) ↔
            ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
        refine eventually_congr (hnhds.mono fun y hy ↦ ?_)
        exact ⟨fun h ↦ h.differentiableAt hy, fun h ↦ h.differentiableWithinAt⟩
      have hderiv_ev : derivWithin f I =ᶠ[𝓝[I] x] deriv f := by
        rw [nhdsWithin_eq_nhds.mpr hI]
        exact hnhds.mono fun y hy ↦ derivWithin_of_mem_nhds hy
      have hderiv_x : derivWithin f I x = deriv f x := derivWithin_of_mem_nhds hI
      refine and_congr hdiff ?_
      exact (hderiv_ev.hasIteratedDerivOrderWithinAt_iff hderiv_x).trans
        (ih (k + 1) (Nat.lt_succ_self (k + 1)))

/-- When `I` is a neighborhood of `x`, `iteratedDerivWithin s f I x` equals `iteratedDeriv s f x`
without any global smoothness hypothesis. -/
theorem iteratedDerivWithin_eq_iteratedDeriv_of_mem_nhds (s : ℕ) (f : ℝ → ℝ)
    {I : Set ℝ} {x : ℝ} (hI : I ∈ 𝓝 x) :
    iteratedDerivWithin s f I x = iteratedDeriv s f x := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    rw [iteratedDerivWithin_succ', ih (derivWithin f I), iteratedDeriv_succ']
    refine Filter.EventuallyEq.iteratedDeriv_eq s ?_
    exact (eventually_mem_nhds_iff.mpr hI).mono fun y hy ↦ derivWithin_of_mem_nhds hy

/-- At a point `x` of an open set `I`, iterated differentiability within `closure I` is
equivalent to whole-line iterated differentiability at `x`. -/
theorem hasIteratedDerivOrderWithinAt_closure_iff {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hopen : IsOpen I) (hx : x ∈ I) :
    HasIteratedDerivOrderWithinAt s f (closure I) x ↔ HasIteratedDerivOrderAt s f x :=
  hasIteratedDerivOrderWithinAt_iff_hasIteratedDerivOrderAt
    (mem_of_superset (hopen.mem_nhds hx) subset_closure)

/-- Positive-order iterated differentiability within `I` at `x ∈ I` implies differentiability
within `I` at `x`. -/
theorem HasIteratedDerivOrderWithinAt.differentiableWithinAt {s : ℕ} {f : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hs : 1 ≤ s) (hx : x ∈ I) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    DifferentiableWithinAt ℝ f I x := by
  match s with
  | 0 => omega
  | 1 => exact hf
  | _ + 2 => exact hf.1.self_of_nhdsWithin hx

/-- Positive-order iterated differentiability within `I` at `x ∈ I` implies continuity within `I`
at `x`. -/
theorem HasIteratedDerivOrderWithinAt.continuousWithinAt {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hs : 1 ≤ s) (hx : x ∈ I) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    ContinuousWithinAt f I x := (hf.differentiableWithinAt hs hx).continuousWithinAt

/-- Monotonicity of `HasIteratedDerivOrderWithinAt` in the differentiation order at `x ∈ I`. -/
theorem HasIteratedDerivOrderWithinAt.mono_order {m s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hms : m ≤ s) (hx : x ∈ I) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    HasIteratedDerivOrderWithinAt m f I x := by
  induction m using Nat.strong_induction_on generalizing s f with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => exact hf.differentiableWithinAt (Nat.one_le_of_lt hms) hx
    | k + 2 =>
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
      exact ⟨hf.1, ih (k + 1) (Nat.lt_succ_self (k + 1)) (by omega) hf.2⟩

/-- Positive-order whole-line iterated differentiability at `x` implies `DifferentiableAt ℝ f x`. -/
theorem HasIteratedDerivOrderAt.differentiableAt {s : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hs : 1 ≤ s) (hf : HasIteratedDerivOrderAt s f x) : DifferentiableAt ℝ f x :=
  differentiableWithinAt_univ.mp (hf.differentiableWithinAt hs (mem_univ x))

/-- Positive-order whole-line iterated differentiability at `x` implies `ContinuousAt f x`. -/
theorem HasIteratedDerivOrderAt.continuousAt {s : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hs : 1 ≤ s) (hf : HasIteratedDerivOrderAt s f x) : ContinuousAt f x :=
  (hf.differentiableAt hs).continuousAt

/-- Monotonicity of `HasIteratedDerivOrderAt` in the differentiation order. -/
theorem HasIteratedDerivOrderAt.mono_order {m s : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hms : m ≤ s) (hf : HasIteratedDerivOrderAt s f x) : HasIteratedDerivOrderAt m f x :=
  HasIteratedDerivOrderWithinAt.mono_order hms (mem_univ x) hf

/-- Composition law for `iteratedDerivWithin`: taking the `a`-th derivative within `I` of the
`b`-th derivative within `I` produces the `(a + b)`-th derivative within `I`. -/
theorem iteratedDerivWithin_iteratedDerivWithin (a b : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    iteratedDerivWithin a (iteratedDerivWithin b f I) I x = iteratedDerivWithin (a + b) f I x := by
  induction b generalizing f with
  | zero => simp
  | succ b ih =>
    rw [iteratedDerivWithin_succ', ih (derivWithin f I), Nat.add_succ, iteratedDerivWithin_succ']

/-- Order-splitting for `HasIteratedDerivOrderWithinAt`: if `f` has an iterated derivative of
order `a + b` within `I` at `x`, then `iteratedDerivWithin b f I` has an iterated derivative of
order `a` within `I` at `x`. -/
theorem HasIteratedDerivOrderWithinAt.iteratedDerivWithin {a b : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    {x : ℝ} (hf : HasIteratedDerivOrderWithinAt (a + b) f I x) :
    HasIteratedDerivOrderWithinAt a (iteratedDerivWithin b f I) I x := by
  induction b generalizing a f with
  | zero => simpa using hf
  | succ b ih =>
    cases a with
    | zero => simp
    | succ a =>
      rw [show a + 1 + (b + 1) = (a + b) + 2 by omega,
        hasIteratedDerivOrderWithinAt_succ_succ] at hf
      rw [iteratedDerivWithin_succ']
      exact ih (by simpa [Nat.add_right_comm a 1 b] using hf.2)

/-- Bridge from `ContDiffWithinAt ℝ s f I x` to `HasIteratedDerivOrderWithinAt s f I x` on sets
with unique derivatives. -/
theorem HasIteratedDerivOrderWithinAt.of_contDiffWithinAt {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) (hf : ContDiffWithinAt ℝ s f I x) :
    HasIteratedDerivOrderWithinAt s f I x := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => exact hf.differentiableWithinAt one_ne_zero
    | k + 2 =>
      rw [hasIteratedDerivOrderWithinAt_succ_succ]
      have hne : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp [-Nat.cast_add]
      have hev := hf.eventually hne
      rw [insert_eq_of_mem hx] at hev
      have hle1 : (1 : WithTop ℕ∞) ≤ (k + 2 : ℕ) := by norm_cast; omega
      have hle2 : ((k + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (k + 2 : ℕ) := by norm_cast
      exact ⟨hev.mono fun y hy ↦ (hy.of_le hle1).differentiableWithinAt one_ne_zero,
        ih (k + 1) (Nat.lt_succ_self (k + 1)) (hf.derivWithin hu hle2 hx)⟩

/-- Bridge from `ContDiffOn ℝ s f I` to `HasIteratedDerivOrderWithinAt s f I x` at `x ∈ I`. -/
theorem HasIteratedDerivOrderWithinAt.of_contDiffOn {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) (hf : ContDiffOn ℝ s f I) :
    HasIteratedDerivOrderWithinAt s f I x :=
  HasIteratedDerivOrderWithinAt.of_contDiffWithinAt hu hx (hf x hx)

/-- Bridge from `ContDiffAt ℝ s f x` to `HasIteratedDerivOrderAt s f x`. -/
theorem HasIteratedDerivOrderAt.of_contDiffAt {s : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ s f x) : HasIteratedDerivOrderAt s f x :=
  HasIteratedDerivOrderWithinAt.of_contDiffWithinAt uniqueDiffOn_univ (mem_univ x)
    hf.contDiffWithinAt

/-- Bridge from `ContDiff ℝ s f` to `HasIteratedDerivOrderAt s f x`. -/
theorem HasIteratedDerivOrderAt.of_contDiff {s : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ s f) : HasIteratedDerivOrderAt s f x :=
  HasIteratedDerivOrderAt.of_contDiffAt hf.contDiffAt

/-! ### 3. Pointwise Linearity and Leibniz Product Rule -/

/-- Constant functions possess iterated derivatives of every order within any set. -/
theorem hasIteratedDerivOrderWithinAt_const {s : ℕ} {I : Set ℝ} {x : ℝ} (c : ℝ) :
    HasIteratedDerivOrderWithinAt s (fun _ ↦ c) I x := by
  induction s using Nat.strong_induction_on generalizing c with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => exact differentiableWithinAt_const c
    | k + 2 =>
      refine ⟨Eventually.of_forall fun _ ↦ differentiableWithinAt_const c, ?_⟩
      rw [show derivWithin (fun _ : ℝ ↦ c) I = fun _ ↦ 0 from funext fun _ ↦ by simp]
      exact ih (k + 1) (Nat.lt_succ_self (k + 1)) 0

/-- The identity map possesses iterated derivatives of every order within `I` at `x ∈ I` when `I`
has unique derivatives. -/
theorem hasIteratedDerivOrderWithinAt_id {s : ℕ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) : HasIteratedDerivOrderWithinAt s (fun y ↦ y) I x :=
  HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx contDiffOn_id

/-- Monomials `y ↦ y ^ m` possess iterated derivatives of every order within `I` at `x ∈ I` when
`I` has unique derivatives. -/
theorem hasIteratedDerivOrderWithinAt_pow {s : ℕ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) (m : ℕ) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ y ^ m) I x :=
  HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (contDiffOn_id.pow m)

/-- Negation preserves `HasIteratedDerivOrderWithinAt`. -/
theorem HasIteratedDerivOrderWithinAt.neg {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hf : HasIteratedDerivOrderWithinAt s f I x) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ -f y) I x := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => exact DifferentiableWithinAt.neg hf
    | k + 2 =>
      refine ⟨hf.1.mono fun _ hy ↦ hy.neg, ?_⟩
      rw [show derivWithin (fun y ↦ -f y) I = fun y ↦ -derivWithin f I y from
        funext fun _ ↦ derivWithin.neg]
      exact ih (k + 1) (Nat.lt_succ_self (k + 1)) hf.2

/-- Left multiplication by a constant preserves `HasIteratedDerivOrderWithinAt`. -/
theorem HasIteratedDerivOrderWithinAt.const_mul {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (c : ℝ) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ c * f y) I x := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => exact DifferentiableWithinAt.const_mul hf c
    | k + 2 =>
      refine ⟨hf.1.mono fun _ hy ↦ hy.const_mul c, ?_⟩
      rw [show derivWithin (fun y ↦ c * f y) I = fun y ↦ c * derivWithin f I y from
        funext fun _ ↦ derivWithin_const_mul_field c]
      exact ih (k + 1) (Nat.lt_succ_self (k + 1)) hf.2

/-- Right multiplication by a constant preserves `HasIteratedDerivOrderWithinAt`. -/
theorem HasIteratedDerivOrderWithinAt.mul_const {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hf : HasIteratedDerivOrderWithinAt s f I x) (c : ℝ) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ f y * c) I x := by
  simpa only [mul_comm c] using hf.const_mul c

/-- Division by a constant preserves `HasIteratedDerivOrderWithinAt`. -/
theorem HasIteratedDerivOrderWithinAt.div_const {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hf : HasIteratedDerivOrderWithinAt s f I x) (c : ℝ) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ f y / c) I x := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private theorem derivWithin_fun_add_germ {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : ∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ f I y)
    (hg : ∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ g I y) :
    (derivWithin (fun y ↦ f y + g y) I =ᶠ[𝓝[I] x] fun y ↦ derivWithin f I y + derivWithin g I y) ∧
      derivWithin (fun y ↦ f y + g y) I x = derivWithin f I x + derivWithin g I x :=
  ⟨by filter_upwards [eventually_mem_nhdsWithin, hf, hg] with y hy hfy hgy
      exact (hfy.hasDerivWithinAt.add hgy.hasDerivWithinAt).derivWithin (hu y hy),
   ((hf.self_of_nhdsWithin hx).hasDerivWithinAt.add
     (hg.self_of_nhdsWithin hx).hasDerivWithinAt).derivWithin (hu x hx)⟩

private theorem derivWithin_fun_mul_germ {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : ∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ f I y)
    (hg : ∀ᶠ y in 𝓝[I] x, DifferentiableWithinAt ℝ g I y) :
    (derivWithin (fun y ↦ f y * g y) I =ᶠ[𝓝[I] x]
        fun y ↦ derivWithin f I y * g y + f y * derivWithin g I y) ∧
      derivWithin (fun y ↦ f y * g y) I x =
        derivWithin f I x * g x + f x * derivWithin g I x :=
  ⟨by filter_upwards [eventually_mem_nhdsWithin, hf, hg] with y hy hfy hgy
      exact (hfy.hasDerivWithinAt.mul hgy.hasDerivWithinAt).derivWithin (hu y hy),
   ((hf.self_of_nhdsWithin hx).hasDerivWithinAt.mul
     (hg.self_of_nhdsWithin hx).hasDerivWithinAt).derivWithin (hu x hx)⟩

/-- Addition preserves `HasIteratedDerivOrderWithinAt` at `x ∈ I` under `UniqueDiffOn ℝ I`. -/
theorem HasIteratedDerivOrderWithinAt.add {s : ℕ} {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : HasIteratedDerivOrderWithinAt s f I x) (hg : HasIteratedDerivOrderWithinAt s g I x) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ f y + g y) I x := by
  induction s using Nat.strong_induction_on generalizing f g with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => exact DifferentiableWithinAt.add hf hg
    | k + 2 =>
      obtain ⟨hev, hxeq⟩ := derivWithin_fun_add_germ hu hx hf.1 hg.1
      exact ⟨(hf.1.and hg.1).mono fun _ hy ↦ hy.1.add hy.2,
        (hev.hasIteratedDerivOrderWithinAt_iff hxeq).mpr
          (ih (k + 1) (Nat.lt_succ_self (k + 1)) hf.2 hg.2)⟩

/-- Subtraction preserves `HasIteratedDerivOrderWithinAt` at `x ∈ I` under `UniqueDiffOn ℝ I`. -/
theorem HasIteratedDerivOrderWithinAt.sub {s : ℕ} {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : HasIteratedDerivOrderWithinAt s f I x) (hg : HasIteratedDerivOrderWithinAt s g I x) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ f y - g y) I x := by
  simpa only [sub_eq_add_neg] using hf.add hu hx hg.neg

/-- Finite sums preserve `HasIteratedDerivOrderWithinAt` at `x ∈ I` under `UniqueDiffOn ℝ I`. -/
theorem HasIteratedDerivOrderWithinAt.finset_sum {ι : Type*} {s : ℕ} {A : Finset ι}
    {f : ι → ℝ → ℝ} {I : Set ℝ} {x : ℝ} (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : ∀ i ∈ A, HasIteratedDerivOrderWithinAt s (f i) I x) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ ∑ i ∈ A, f i y) I x := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hasIteratedDerivOrderWithinAt_const (s := s) (I := I) (x := x) 0
  | insert a B ha ih =>
    rw [Finset.forall_mem_insert] at hf
    simpa only [Finset.sum_insert ha] using hf.1.add hu hx (ih hf.2)

/-- Single-point additivity of `iteratedDerivWithin` under `HasIteratedDerivOrderWithinAt`. -/
theorem iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt {s : ℕ} {f g : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : HasIteratedDerivOrderWithinAt s f I x) (hg : HasIteratedDerivOrderWithinAt s g I x) :
    iteratedDerivWithin s (fun y ↦ f y + g y) I x =
      iteratedDerivWithin s f I x + iteratedDerivWithin s g I x := by
  induction s using Nat.strong_induction_on generalizing f g with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 =>
      simpa only [iteratedDerivWithin_one] using
        (hf.hasDerivWithinAt.fun_add hg.hasDerivWithinAt).derivWithin (hu x hx)
    | k + 2 =>
      obtain ⟨hev, hxeq⟩ := derivWithin_fun_add_germ hu hx hf.1 hg.1
      rw [iteratedDerivWithin_succ', hev.iteratedDerivWithin_eq hxeq,
        ih (k + 1) (Nat.lt_succ_self (k + 1)) hf.2 hg.2,
        ← iteratedDerivWithin_succ', ← iteratedDerivWithin_succ']

/-- Single-point subtractivity of `iteratedDerivWithin` under `HasIteratedDerivOrderWithinAt`. -/
theorem iteratedDerivWithin_sub_of_hasIteratedDerivOrderWithinAt {s : ℕ} {f g : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : HasIteratedDerivOrderWithinAt s f I x) (hg : HasIteratedDerivOrderWithinAt s g I x) :
    iteratedDerivWithin s (fun y ↦ f y - g y) I x =
      iteratedDerivWithin s f I x - iteratedDerivWithin s g I x := by
  simp only [sub_eq_add_neg]
  rw [iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt hu hx hf hg.neg,
    iteratedDerivWithin_fun_neg]

/-- Single-point linearity of `iteratedDerivWithin` over finite sums under
`HasIteratedDerivOrderWithinAt`. -/
theorem iteratedDerivWithin_finset_sum_of_hasIteratedDerivOrderWithinAt {ι : Type*} {s : ℕ}
    {A : Finset ι} {f : ι → ℝ → ℝ} {I : Set ℝ} {x : ℝ} (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : ∀ i ∈ A, HasIteratedDerivOrderWithinAt s (f i) I x) :
    iteratedDerivWithin s (fun y ↦ ∑ i ∈ A, f i y) I x =
      ∑ i ∈ A, iteratedDerivWithin s (f i) I x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert ha]
    rw [iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt hu hx hf.1
      (HasIteratedDerivOrderWithinAt.finset_sum hu hx hf.2), ih hf.2]

/-- Pointwise multiplication preserves `HasIteratedDerivOrderWithinAt` at `x ∈ I` under
`UniqueDiffOn ℝ I`. -/
theorem HasIteratedDerivOrderWithinAt.mul {s : ℕ} {f g : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : HasIteratedDerivOrderWithinAt s f I x) (hg : HasIteratedDerivOrderWithinAt s g I x) :
    HasIteratedDerivOrderWithinAt s (fun y ↦ f y * g y) I x := by
  induction s using Nat.strong_induction_on generalizing f g with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 => exact DifferentiableWithinAt.mul hf hg
    | k + 2 =>
      obtain ⟨hev, hxeq⟩ := derivWithin_fun_mul_germ hu hx hf.1 hg.1
      have h1 := ih (k + 1) (Nat.lt_succ_self (k + 1)) hf.2 (hg.mono_order (Nat.le_succ _) hx)
      have h2 := ih (k + 1) (Nat.lt_succ_self (k + 1)) (hf.mono_order (Nat.le_succ _) hx) hg.2
      exact ⟨(hf.1.and hg.1).mono fun _ hy ↦ hy.1.mul hy.2,
        (hev.hasIteratedDerivOrderWithinAt_iff hxeq).mpr (h1.add hu hx h2)⟩

/-- Single-point Leibniz product rule for `iteratedDerivWithin` under
`HasIteratedDerivOrderWithinAt`, without assuming continuous differentiability. -/
theorem iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt {s : ℕ} {f g : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hf : HasIteratedDerivOrderWithinAt s f I x) (hg : HasIteratedDerivOrderWithinAt s g I x) :
    iteratedDerivWithin s (fun y ↦ f y * g y) I x =
      ∑ i ∈ Finset.range (s + 1),
        (s.choose i : ℝ) * iteratedDerivWithin i f I x * iteratedDerivWithin (s - i) g I x := by
  induction s using Nat.strong_induction_on generalizing f g with
  | ind s ih =>
    match s with
    | 0 => simp
    | 1 =>
      simp only [iteratedDerivWithin_one, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.sub_self, iteratedDerivWithin_zero]
      rw [(hf.hasDerivWithinAt.fun_mul hg.hasDerivWithinAt).derivWithin (hu x hx)]
      ring
    | n + 2 =>
      have hm_lt : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
      obtain ⟨hev, hxeq⟩ := derivWithin_fun_mul_germ hu hx hf.1 hg.1
      have hg' := hg.mono_order (Nat.le_succ (n + 1)) hx
      have hf' := hf.mono_order (Nat.le_succ (n + 1)) hx
      rw [show n + 2 = (n + 1) + 1 from rfl, iteratedDerivWithin_succ',
        hev.iteratedDerivWithin_eq hxeq,
        iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt hu hx
          (hf.2.mul hu hx hg') (hf'.mul hu hx hg.2),
        ih (n + 1) hm_lt hf.2 hg', ih (n + 1) hm_lt hf' hg.2]
      have hsum1 :
          (∑ i ∈ Finset.range (n + 2),
              ((n + 1).choose i : ℝ) * iteratedDerivWithin i (derivWithin f I) I x *
                iteratedDerivWithin (n + 1 - i) g I x) =
            (∑ i ∈ Finset.range (n + 1),
                ((n + 1).choose i : ℝ) * iteratedDerivWithin (i + 1) f I x *
                  iteratedDerivWithin (n + 1 - i) g I x) +
              iteratedDerivWithin (n + 2) f I x * g x := by
        rw [Finset.sum_range_succ]
        simp only [← iteratedDerivWithin_succ', Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_self, iteratedDerivWithin_zero]
      have hsum2 :
          (∑ i ∈ Finset.range (n + 2),
              ((n + 1).choose i : ℝ) * iteratedDerivWithin i f I x *
                iteratedDerivWithin (n + 1 - i) (derivWithin g I) I x) =
            f x * iteratedDerivWithin (n + 2) g I x +
              ∑ i ∈ Finset.range (n + 1),
                ((n + 1).choose (i + 1) : ℝ) * iteratedDerivWithin (i + 1) f I x *
                  iteratedDerivWithin (n + 1 - i) g I x := by
        rw [Finset.sum_range_succ']
        simp only [← iteratedDerivWithin_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
          Nat.sub_zero, iteratedDerivWithin_zero, add_comm]
        rw [show 1 + (n + 1) = n + 2 by omega]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [show 1 + (n + 1 - (i + 1)) = n + 1 - i by have := Finset.mem_range.mp hi; omega]
      rw [hsum1, hsum2]
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.sub_self, iteratedDerivWithin_zero]
      have hmid :
          (∑ i ∈ Finset.range (n + 1),
              ((n + 1).choose i : ℝ) * iteratedDerivWithin (i + 1) f I x *
                iteratedDerivWithin (n + 1 - i) g I x) +
            (∑ i ∈ Finset.range (n + 1),
              ((n + 1).choose (i + 1) : ℝ) * iteratedDerivWithin (i + 1) f I x *
                iteratedDerivWithin (n + 1 - i) g I x) =
            ∑ i ∈ Finset.range (n + 1),
              ((n + 2).choose (i + 1) : ℝ) * iteratedDerivWithin (i + 1) f I x *
                iteratedDerivWithin (n + 2 - (i + 1)) g I x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ (n + 1) i, Nat.cast_add]; ring
      linarith [hmid]

/-- Identity-multiplier Leibniz formula for `y ↦ y * g y` at `x ∈ I`, valid for all `s : ℕ`
(including `s = 0`). -/
theorem iteratedDerivWithin_id_mul_of_hasIteratedDerivOrderWithinAt {s : ℕ} {g : ℝ → ℝ}
    {I : Set ℝ} {x : ℝ} (hu : UniqueDiffOn ℝ I) (hx : x ∈ I)
    (hg : HasIteratedDerivOrderWithinAt s g I x) :
    iteratedDerivWithin s (fun y ↦ y * g y) I x =
      x * iteratedDerivWithin s g I x + (s : ℝ) * iteratedDerivWithin (s - 1) g I x := by
  cases s with
  | zero => simp
  | succ k =>
    rw [iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx
      (hasIteratedDerivOrderWithinAt_id hu hx) hg]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail :
        ∑ i ∈ Finset.range k,
          ((k + 1).choose (i + 2) : ℝ) * iteratedDerivWithin (i + 2) (fun y ↦ y) I x *
            iteratedDerivWithin (k + 1 - (i + 2)) g I x = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [iteratedDerivWithin_fun_id hx hu]
      simp
    have hid0 : iteratedDerivWithin 0 (fun y ↦ y) I x = x := by simp
    have hid1 : iteratedDerivWithin 1 (fun y ↦ y) I x = 1 := by
      rw [iteratedDerivWithin_fun_id hx hu]; simp
    rw [htail, hid0, hid1]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one,
      Nat.sub_zero, Nat.add_sub_cancel, zero_add]
    ring

/-! ### 4. Shifted Power Function `Real.centerShift` and Shifted-Product Evaluation -/

namespace Real

/-- The centered shift map `ψ_x(t) = t - x` around `x ∈ ℝ`. -/
def centerShift (x : ℝ) : ℝ → ℝ := fun t ↦ t - x

/-- Explicit function-level formula for `Real.centerShift`. -/
theorem centerShift_def (x : ℝ) : centerShift x = fun t ↦ t - x := rfl

@[simp, grind =] theorem centerShift_apply (x t : ℝ) : centerShift x t = t - x := rfl

@[simp high, grind =] theorem centerShift_self (x : ℝ) : centerShift x x = 0 := sub_self x

/-- `Real.centerShift x` is smooth (`C^∞`) of arbitrary regularity order `n`. -/
theorem contDiff_centerShift {n : WithTop ℕ∞} (x : ℝ) : ContDiff ℝ n (centerShift x) :=
  contDiff_id.sub contDiff_const

end Real

/-- Exact evaluation of the `s`-th iterated derivative within `I` of `(t - x) ^ m * f t` at the
expansion center `x`, assuming only single-point `s`-th order differentiability of `f` at `x`. -/
theorem iteratedDerivWithin_centerShift_pow_mul {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) (m : ℕ) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    iteratedDerivWithin s (fun t ↦ Real.centerShift x t ^ m * f t) I x =
      (s.choose m : ℝ) * (m.factorial : ℝ) * iteratedDerivWithin (s - m) f I x := by
  have hshift : HasIteratedDerivOrderWithinAt s (fun t ↦ Real.centerShift x t ^ m) I x :=
    HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
      (((Real.contDiff_centerShift x).pow m).contDiffOn)
  rw [iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx hshift hf]
  have heval : ∀ i : ℕ, iteratedDerivWithin i (fun t ↦ Real.centerShift x t ^ m) I x =
      if i = m then (m.factorial : ℝ) else 0 := fun i ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      (((Real.contDiff_centerShift x).pow m).contDiffAt) hx]
    change iteratedDeriv i (fun t ↦ (fun z : ℝ ↦ z ^ m) (t - x)) x = _
    rw [iteratedDeriv_comp_sub_const i (fun z : ℝ ↦ z ^ m) x]
    dsimp only; rw [sub_self, iteratedDeriv_fun_pow_zero]; split_ifs <;> simp
  simp_rw [heval]
  by_cases hms : m ≤ s
  · rw [Finset.sum_eq_single m]
    · simp
    · exact fun i _ him ↦ by simp [him]
    · exact fun hm_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hms)) hm_not
  · have hlt : s < m := Nat.lt_of_not_ge hms
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hlt)]

/-- Linear shift specialization (`m = 1`): the `s`-th iterated derivative within `I` of
`(t - x) * f t` at `x` equals `s * iteratedDerivWithin (s - 1) f I x`. -/
theorem iteratedDerivWithin_centerShift_mul {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hu : UniqueDiffOn ℝ I) (hx : x ∈ I) (hf : HasIteratedDerivOrderWithinAt s f I x) :
    iteratedDerivWithin s (fun t ↦ Real.centerShift x t * f t) I x =
      (s : ℝ) * iteratedDerivWithin (s - 1) f I x := by
  simpa only [pow_one, Nat.choose_one_right, Nat.factorial_one, Nat.cast_one, mul_one] using
    iteratedDerivWithin_centerShift_pow_mul hu hx 1 hf

/-! ### 5. Single-Point Peano Taylor Theorem -/

/-- Zeroth-order Peano Taylor relation at `x` within `I` under `ContinuousWithinAt f I x`. -/
theorem peano_taylor_zero_isLittleO {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hf : ContinuousWithinAt f I x) :
    (fun t ↦ f t - taylorWithinEval f 0 I x t) =o[𝓝[I] x] fun t ↦ (t - x) ^ 0 := by
  simp only [taylor_within_zero_eval, pow_zero, Asymptotics.isLittleO_one_iff]
  rwa [tendsto_sub_nhds_zero_iff]

/-- **Single-point Peano Taylor theorem** on a convex subset `I ⊆ ℝ`: if `f` possesses a classical
iterated derivative of order `s ≥ 1` within `I` at `x ∈ I`, then
`f t - taylorWithinEval f s I x t = o((t - x) ^ s)` as `t → x` within `I`. -/
theorem peano_taylor_isLittleO {s : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hconv : Convex ℝ I) (hx : x ∈ I) (hs : 1 ≤ s)
    (hf : HasIteratedDerivOrderWithinAt s f I x) :
    (fun t ↦ f t - taylorWithinEval f s I x t) =o[𝓝[I] x] fun t ↦ (t - x) ^ s := by
  induction s using Nat.strong_induction_on generalizing f with
  | ind s ih =>
    match s with
    | 0 => omega
    | 1 =>
      have hderiv := hasDerivWithinAt_iff_isLittleO.mp hf.hasDerivWithinAt
      refine hderiv.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ by simp)
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, zero_add, Nat.cast_zero,
        Nat.factorial_zero, Nat.cast_one, one_mul, inv_one, pow_one, iteratedDerivWithin_one,
        smul_eq_mul]; ring
    | k + 2 =>
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hf.1
      let J : Set ℝ := Metric.ball x r ∩ I
      have hxJ : x ∈ J := ⟨Metric.mem_ball_self hr, hx⟩
      have hnhdsJ : 𝓝[J] x = 𝓝[I] x :=
        nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hxJ.1))
      have hih :
          (fun t ↦ derivWithin f I t - taylorWithinEval (derivWithin f I) (k + 1) I x t) =o[𝓝[J] x]
            fun t ↦ (t - x) ^ (k + 1) := by
        rw [hnhdsJ]; exact ih (k + 1) (Nat.lt_succ_self (k + 1)) (Nat.succ_pos k) hf.2
      have hstep := Convex.isLittleO_pow_succ_real ((convex_ball x r).inter hconv) hxJ
        (f := fun t ↦ f t - taylorWithinEval f (k + 2) I x t)
        (f' := fun t ↦ derivWithin f I t - taylorWithinEval (derivWithin f I) (k + 1) I x t)
        (fun _ hy ↦ HasDerivWithinAt.sub ((hball hy).hasDerivWithinAt.mono inter_subset_right)
          (hasDerivAt_taylorWithinEval_succ f (k + 1)).hasDerivWithinAt) hih
      rw [hnhdsJ] at hstep
      simpa only [taylorWithinEval_self, sub_self, sub_zero] using hstep

/-- Whole-line specialization of Peano's Taylor theorem under `HasIteratedDerivOrderAt s f x`. -/
theorem HasIteratedDerivOrderAt.taylor_isLittleO {s : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hs : 1 ≤ s) (hf : HasIteratedDerivOrderAt s f x) :
    (fun t ↦ f t - taylorWithinEval f s Set.univ x t) =o[𝓝 x] fun t ↦ (t - x) ^ s := by
  simpa only [nhdsWithin_univ] using peano_taylor_isLittleO convex_univ (mem_univ x) hs hf

/-! ### 6. Non-`C^2` Oscillatory Separation Witness -/

namespace Real

/-- The quartic oscillatory function `t ↦ t ^ 4 * sin (1 / t)` (taking value `0` at `t = 0`),
which possesses a classical second derivative at `0` while failing to be `C^2` at `0`. -/
noncomputable def quarticOscillation (t : ℝ) : ℝ := t ^ 4 * Real.sin (1 / t)

/-- Explicit formula for `Real.quarticOscillation`. -/
theorem quarticOscillation_def : quarticOscillation = fun t ↦ t ^ 4 * Real.sin (1 / t) := rfl

@[simp, grind =] theorem quarticOscillation_apply (t : ℝ) :
    quarticOscillation t = t ^ 4 * Real.sin (1 / t) := rfl

@[simp high, grind =] theorem quarticOscillation_zero : quarticOscillation 0 = 0 := by
  simp [quarticOscillation]

private theorem hasDerivAt_quarticOscillation_zero : HasDerivAt quarticOscillation 0 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
  have htc : |t| ≤ c := le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
  rw [quarticOscillation_zero]
  simp only [sub_zero, smul_zero, quarticOscillation_apply, Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |t| ^ 4 * |Real.sin (1 / t)| ≤ |t| ^ 4 * 1 := by gcongr; exact Real.abs_sin_le_one _
    _ = |t| ^ 2 * |t| * |t| := by ring
    _ ≤ 1 ^ 2 * c * |t| := by gcongr
    _ = c * |t| := by ring

private theorem hasDerivAt_quarticOscillation_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt quarticOscillation (4 * t ^ 3 * Real.sin (1 / t) - t ^ 2 * Real.cos (1 / t)) t := by
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-1 / t ^ 2) t := by
    simpa only [one_div, neg_div] using hasDerivAt_inv ht
  have hsin : HasDerivAt (fun y ↦ Real.sin (1 / y)) (Real.cos (1 / t) * (-1 / t ^ 2)) t :=
    (Real.hasDerivAt_sin (1 / t)).comp t hinv
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  exact (hpow.fun_mul hsin).congr_deriv (by field_simp; ring)

private theorem differentiableAt_quarticOscillation (t : ℝ) :
    DifferentiableAt ℝ quarticOscillation t := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact hasDerivAt_quarticOscillation_zero.differentiableAt
  · exact (hasDerivAt_quarticOscillation_of_ne_zero ht).differentiableAt

private theorem deriv_quarticOscillation_zero : deriv quarticOscillation 0 = 0 :=
  hasDerivAt_quarticOscillation_zero.deriv

private theorem deriv_quarticOscillation_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    deriv quarticOscillation t = 4 * t ^ 3 * Real.sin (1 / t) - t ^ 2 * Real.cos (1 / t) :=
  (hasDerivAt_quarticOscillation_of_ne_zero ht).deriv

private theorem hasDerivAt_deriv_quarticOscillation_zero :
    HasDerivAt (deriv quarticOscillation) 0 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ : 0 < min 1 (c / 5) := lt_min zero_lt_one (div_pos hc (by norm_num))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
  have htc : |t| ≤ c / 5 := le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
  simp only [deriv_quarticOscillation_zero, sub_zero, smul_zero, Real.norm_eq_abs]
  rcases eq_or_ne t 0 with rfl | h0
  · simp [deriv_quarticOscillation_zero]
  · rw [deriv_quarticOscillation_of_ne_zero h0]
    calc
      |4 * t ^ 3 * Real.sin (1 / t) - t ^ 2 * Real.cos (1 / t)|
          ≤ |4 * t ^ 3 * Real.sin (1 / t)| + |t ^ 2 * Real.cos (1 / t)| := abs_sub _ _
      _ = 4 * |t| ^ 3 * |Real.sin (1 / t)| + |t| ^ 2 * |Real.cos (1 / t)| := by
          simp [abs_mul, abs_pow]
      _ ≤ 4 * |t| ^ 3 * 1 + |t| ^ 2 * 1 := by
          gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
      _ = (4 * |t| + 1) * |t| * |t| := by ring
      _ ≤ (4 * 1 + 1) * (c / 5) * |t| := by gcongr
      _ = c * |t| := by ring

/-- `Real.quarticOscillation` possesses a classical second derivative at `0`. -/
theorem hasIteratedDerivOrderAt_two_quarticOscillation :
    HasIteratedDerivOrderAt 2 quarticOscillation 0 := by
  rw [hasIteratedDerivOrderAt_succ_succ, hasIteratedDerivOrderAt_one]
  exact ⟨Eventually.of_forall differentiableAt_quarticOscillation,
    hasDerivAt_deriv_quarticOscillation_zero.differentiableAt⟩

/-- The classical second derivative of `Real.quarticOscillation` at `0` vanishes. -/
theorem iteratedDeriv_two_quarticOscillation :
    iteratedDeriv 2 quarticOscillation 0 = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hasDerivAt_deriv_quarticOscillation_zero.deriv

private theorem hasDerivAt_deriv_quarticOscillation_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (deriv quarticOscillation)
      ((12 * t ^ 2 - 1) * Real.sin (1 / t) - 6 * t * Real.cos (1 / t)) t := by
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-1 / t ^ 2) t := by
    simpa only [one_div, neg_div] using hasDerivAt_inv ht
  have hsin : HasDerivAt (fun y ↦ Real.sin (1 / y)) (Real.cos (1 / t) * (-1 / t ^ 2)) t :=
    (Real.hasDerivAt_sin (1 / t)).comp t hinv
  have hcos : HasDerivAt (fun y ↦ Real.cos (1 / y)) (-Real.sin (1 / t) * (-1 / t ^ 2)) t :=
    (Real.hasDerivAt_cos (1 / t)).comp t hinv
  have hpow3 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3) (12 * t ^ 2) t :=
    ((hasDerivAt_pow 3 t).const_mul 4).congr_deriv (by ring)
  have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hformula : HasDerivAt (fun y ↦ 4 * y ^ 3 * Real.sin (1 / y) - y ^ 2 * Real.cos (1 / y))
      ((12 * t ^ 2 - 1) * Real.sin (1 / t) - 6 * t * Real.cos (1 / t)) t :=
    ((hpow3.fun_mul hsin).sub (hpow2.fun_mul hcos)).congr_deriv (by field_simp; ring)
  refine hformula.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with y hy using deriv_quarticOscillation_of_ne_zero hy

/-- `Real.quarticOscillation` is not `C^2` at `0`, separating `HasIteratedDerivOrderAt 2` from
`ContDiffAt ℝ 2`. -/
theorem not_contDiffAt_two_quarticOscillation :
    ¬ ContDiffAt ℝ 2 quarticOscillation 0 := by
  intro hcont
  have hcont2 : ContinuousAt (deriv (deriv quarticOscillation)) 0 := by
    have h1 := hcont.contDiffWithinAt.derivWithin uniqueDiffOn_univ (m := 1) (by norm_num)
      (mem_univ 0)
    have h0 := h1.derivWithin uniqueDiffOn_univ (m := 0) (by norm_num) (mem_univ 0)
    simpa only [derivWithin_univ, continuousWithinAt_univ] using h0.continuousWithinAt
  let u : ℕ → ℝ := fun k ↦ (Real.pi / 2 + (k : ℝ) * (2 * Real.pi))⁻¹
  have hu_pos : ∀ k : ℕ, 0 < Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := fun _ ↦ by positivity
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k ↦ inv_ne_zero (hu_pos k).ne'
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (Real.pi / 2)
      (Tendsto.atTop_mul_const (by positivity : 0 < 2 * Real.pi) tendsto_natCast_atTop_atTop))
  have hlim0 : Tendsto (fun k ↦ deriv (deriv quarticOscillation) (u k)) atTop (𝓝 0) := by
    have hcomp := hcont2.tendsto.comp hu_tendsto
    rwa [hasDerivAt_deriv_quarticOscillation_zero.deriv] at hcomp
  have heval : ∀ k : ℕ, deriv (deriv quarticOscillation) (u k) = 12 * (u k) ^ 2 - 1 := fun k ↦ by
    rw [(hasDerivAt_deriv_quarticOscillation_of_ne_zero (hu_ne k)).deriv]
    rw [show 1 / u k = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by simp [u],
      Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_two,
      Real.cos_pi_div_two]; ring
  have hlim_neg1 : Tendsto (fun k ↦ deriv (deriv quarticOscillation) (u k)) atTop (𝓝 (-1)) := by
    simp_rw [heval]
    simpa using (((hu_tendsto.pow 2).const_mul 12).sub_const 1)
  have h0_eq : (0 : ℝ) = -1 := tendsto_nhds_unique hlim0 hlim_neg1
  norm_num at h0_eq

end Real
