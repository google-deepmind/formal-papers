/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.OmegaLimitCompact

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Backward Uniqueness, Periodic Extension, Continuous Dependence, and Orbit-Closure Invariance

Local-to-global qualitative theory for autonomous ordinary differential equations $\dot{x} = v(x)$
of a locally Lipschitz vector field `v : E → E` on a subset `Ω : Set E` (or open domain `U`) of a
real normed or Banach space `E`:

1. **Two-sided solution predicates & periodic extension**:
   `ODE.IsLocalODESolIcc` on `[a, b]` and `ODE.IsGlobalODESol` on `ℝ`, with `_def`/`_iff` APIs,
   continuity, interior `HasDerivAt`, right-derivative, domain-monotonicity, congruence,
   restriction, time-shift, time-reversal, and
   `ODE.IsGlobalForwardODESol.exists_periodic_isGlobalODESol` extending any `T`-periodic global
   forward solution (`0 < T`) via `t ↦ x (Int.fract (t / T) * T)`.
2. **Backward uniqueness & periodic-vs-injective dichotomy**:
   without completeness of `E` or openness of `Ω`, trajectories of a locally Lipschitz vector field
   coincide on `[a, b]` whenever they agree at the left endpoint, right endpoint, or any point in
   `[a, b]`, and global two-sided solutions agree on `ℝ` whenever they share `x₀`
   (`ODE.eqOn_Icc_of_locallyLipschitzOn_left`, `ODE.eqOn_Icc_of_locallyLipschitzOn_right`,
   `ODE.eqOn_Icc_of_locallyLipschitzOn_mem`, `ODE.eqOn_univ_of_locallyLipschitzOn`). Any global
   forward solution returning to an earlier state becomes periodic from `t = 0`
   (`ODE.IsGlobalForwardODESol.periodic_of_apply_eq`), yielding the dichotomy between global
   forward injectivity and existence of a minimal positive period whenever `v x₀ ≠ 0`
   (`ODE.IsGlobalForwardODESol.injOn_or_exists_minimalPeriod`).
3. **Continuous dependence & orbit-closure / ω-limit invariance**:
   uniform Lipschitz constant on a `ρ`-thickening of any compact subset `K ⊆ Ω` in open `Ω`
   (`LocallyLipschitzOn.exists_lipschitzOnWith_thickening_of_isCompact`), quantitative exponential
   continuous dependence on compact intervals `Icc 0 T`
   (`ODE.exists_delta_dist_le_exp_of_isLocalForwardODESol`), uniform convergence under converging
   initial data (`ODE.tendsto_uniformlyOn_Icc_of_locallyLipschitzOn`), Banach-space nearby-solution
   existence (`ODE.exists_isLocalForwardODESol_dist_le_exp`), forward invariance of tail closures
   `closure (x '' Ici s)` (`ODE.isForwardInvariant_closure_tail_of_locallyLipschitzOn`,
   `ODE.isForwardInvariant_closure_tail_of_isGlobalODESol`), two-sided invariance of
   `ODE.omegaLimitSet x` (`ODE.isTwoSidedInvariant_omegaLimitSet_of_locallyLipschitzOn`), and the
   Banach-space compact-trap theorem yielding a nonempty compact two-sidedly invariant ω-limit set
   (`ODE.exists_isGlobalODESol_omegaLimitSet_of_isCompact`).
4. **Active & sharpness witnesses**:
   active exponential flow `v(z) = -z` on `ℝ` (`ODE.isGlobalODESol_neg_id`,
   `ODE.neg_id_uniqueness_and_omegaLimit_witness`), explicit `2π`-periodic planar rotation orbit on
   `EuclideanSpace ℝ (Fin 2)` (`ODE.isGlobalODESol_planarRotation`,
   `ODE.planarRotation_minimalPeriod_witness`), and non-Lipschitz Peano non-uniqueness
   (`ODE.peano_rpow_nonuniqueness_witness`).

## Main declarations

* `ODE.IsLocalODESolIcc`, `ODE.IsGlobalODESol`, `ODE.IsLocalODESolIcc.timeReverse`,
  `ODE.IsLocalODESolIcc.to_isLocalForwardODESol_shift`,
  `ODE.IsGlobalForwardODESol.exists_periodic_isGlobalODESol`
* `ODE.eqOn_Icc_of_locallyLipschitzOn_left`, `ODE.eqOn_Icc_of_locallyLipschitzOn_right`,
  `ODE.eqOn_Icc_of_locallyLipschitzOn_mem`, `ODE.eqOn_univ_of_locallyLipschitzOn`,
  `ODE.IsGlobalForwardODESol.periodic_of_apply_eq`,
  `ODE.IsGlobalForwardODESol.injOn_or_exists_minimalPeriod`
* `LocallyLipschitzOn.exists_lipschitzOnWith_thickening_of_isCompact`,
  `ODE.exists_delta_dist_le_exp_of_isLocalForwardODESol`,
  `ODE.tendsto_uniformlyOn_Icc_of_locallyLipschitzOn`,
  `ODE.exists_isLocalForwardODESol_dist_le_exp`,
  `ODE.isForwardInvariant_closure_tail_of_locallyLipschitzOn`,
  `ODE.isForwardInvariant_closure_tail_of_isGlobalODESol`,
  `ODE.isTwoSidedInvariant_omegaLimitSet_of_locallyLipschitzOn`,
  `ODE.exists_isGlobalODESol_omegaLimitSet_of_isCompact_closure`,
  `ODE.exists_isGlobalODESol_omegaLimitSet_of_isCompact`
* `ODE.isGlobalODESol_neg_id`, `ODE.neg_id_uniqueness_and_omegaLimit_witness`,
  `ODE.isGlobalODESol_planarRotation`, `ODE.planarRotation_minimalPeriod_witness`,
  `ODE.peano_rpow_nonuniqueness_witness`

## References

* Ido Bright, *A Short Proof that Minimal Sets of Planar Ordinary Differential Equations are
  Trivial*, arXiv:1309.3294 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace ODE

private lemma icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma hasDerivWithinAt_shift_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {d : E} {I J : Set ℝ} {s t : ℝ} (hmaps : MapsTo (fun u : ℝ ↦ u + s) I J)
    (hd : HasDerivWithinAt x d J (t + s)) : HasDerivWithinAt (fun u ↦ x (u + s)) d I t := by
  simpa only [one_smul, Function.comp_def] using
    hd.scomp t ((hasDerivAt_id' t).add_const s).hasDerivWithinAt hmaps

/-! ## 1. Two-Sided Solution Predicates and Periodic Extension -/

section SolutionPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **local two-sided ODE solution** of $\dot{x} = v(x)$ on `[a, b]`
inside `Ω` if `a ≤ b`, `x t ∈ Ω`, and `HasDerivWithinAt x (v (x t)) (Set.Icc a b) t` for every
`t ∈ [a, b]`. -/
def IsLocalODESolIcc (v : E → E) (Ω : Set E) (a b : ℝ) (x : ℝ → E) : Prop :=
  a ≤ b ∧ (∀ t ∈ Icc a b, x t ∈ Ω) ∧ ∀ t ∈ Icc a b, HasDerivWithinAt x (v (x t)) (Icc a b) t

/-- Defining equality for `ODE.IsLocalODESolIcc`. -/
theorem isLocalODESolIcc_def (v : E → E) (Ω : Set E) (a b : ℝ) (x : ℝ → E) :
    IsLocalODESolIcc v Ω a b x = (a ≤ b ∧ (∀ t ∈ Icc a b, x t ∈ Ω) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt x (v (x t)) (Icc a b) t) := rfl

@[simp, grind =]
theorem isLocalODESolIcc_iff {v : E → E} {Ω : Set E} {a b : ℝ} {x : ℝ → E} :
    IsLocalODESolIcc v Ω a b x ↔ a ≤ b ∧ (∀ t ∈ Icc a b, x t ∈ Ω) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt x (v (x t)) (Icc a b) t := Iff.rfl

/-- A curve `x : ℝ → E` is a **global two-sided ODE solution** of $\dot{x} = v(x)$ on `ℝ` inside
`Ω` with initial state `x₀` at `t = 0` if `x 0 = x₀`, `x t ∈ Ω`, and
`HasDerivAt x (v (x t)) t` for all `t : ℝ`. -/
def IsGlobalODESol (v : E → E) (Ω : Set E) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ (∀ t : ℝ, x t ∈ Ω) ∧ ∀ t : ℝ, HasDerivAt x (v (x t)) t

/-- Defining equality for `ODE.IsGlobalODESol`. -/
theorem isGlobalODESol_def (v : E → E) (Ω : Set E) (x₀ : E) (x : ℝ → E) :
    IsGlobalODESol v Ω x₀ x =
      (x 0 = x₀ ∧ (∀ t : ℝ, x t ∈ Ω) ∧ ∀ t : ℝ, HasDerivAt x (v (x t)) t) := rfl

@[simp, grind =]
theorem isGlobalODESol_iff {v : E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E} :
    IsGlobalODESol v Ω x₀ x ↔
      x 0 = x₀ ∧ (∀ t : ℝ, x t ∈ Ω) ∧ ∀ t : ℝ, HasDerivAt x (v (x t)) t := Iff.rfl

variable {v : E → E} {Ω Ω' : Set E} {a b a' b' T : ℝ} {x₀' : E} {x y : ℝ → E}

namespace IsLocalODESolIcc
/-- The interval endpoints of an `ODE.IsLocalODESolIcc` satisfy `a ≤ b`. -/
theorem le (hx : IsLocalODESolIcc v Ω a b x) : a ≤ b := hx.1

/-- An `ODE.IsLocalODESolIcc` maps `[a, b]` into `Ω`. -/
theorem mem_domain (hx : IsLocalODESolIcc v Ω a b x) {t : ℝ} (ht : t ∈ Icc a b) :
    x t ∈ Ω := hx.2.1 t ht

/-- Derivative of an `ODE.IsLocalODESolIcc` within `[a, b]`. -/
theorem hasDerivWithinAt (hx : IsLocalODESolIcc v Ω a b x) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt x (v (x t)) (Icc a b) t := hx.2.2 t ht

/-- Every `ODE.IsLocalODESolIcc` is continuous on `[a, b]`. -/
theorem continuousOn (hx : IsLocalODESolIcc v Ω a b x) : ContinuousOn x (Icc a b) :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

/-- Right-derivative of an `ODE.IsLocalODESolIcc` within `[t, ∞)` for `t ∈ [a, b)`. -/
theorem hasDerivWithinAt_Ici (hx : IsLocalODESolIcc v Ω a b x) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt x (v (x t)) (Ici t) t :=
  ((hx.hasDerivWithinAt (Ico_subset_Icc_self ht)).mono
    (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici ht.2)

/-- Two-sided derivative of an `ODE.IsLocalODESolIcc` on the open interior `(a, b)`. -/
theorem hasDerivAt (hx : IsLocalODESolIcc v Ω a b x) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt x (v (x t)) t :=
  (hx.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Enlarging the state-space subset `Ω ⊆ Ω'` preserves `ODE.IsLocalODESolIcc`. -/
theorem mono_domain (hx : IsLocalODESolIcc v Ω a b x) (hsub : Ω ⊆ Ω') :
    IsLocalODESolIcc v Ω' a b x :=
  ⟨hx.le, fun _ ht ↦ hsub (hx.mem_domain ht), hx.2.2⟩

/-- Pointwise equality on `[a, b]` preserves `ODE.IsLocalODESolIcc`. -/
theorem congr (hx : IsLocalODESolIcc v Ω a b x) (hxy : EqOn y x (Icc a b)) :
    IsLocalODESolIcc v Ω a b y :=
  ⟨hx.le, fun _ ht ↦ hxy ht ▸ hx.mem_domain ht,
    fun _ ht ↦ by rw [hxy ht]; exact (hx.hasDerivWithinAt ht).congr hxy (hxy ht)⟩

/-- Restricting `[a, b]` to a subinterval `[a', b']` (`a ≤ a' ≤ b' ≤ b`) preserves
`ODE.IsLocalODESolIcc`. -/
theorem restrict_Icc (hx : IsLocalODESolIcc v Ω a b x)
    (ha' : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ b) :
    IsLocalODESolIcc v Ω a' b' x :=
  ⟨hab', fun _ ht ↦ hx.mem_domain ⟨ha'.trans ht.1, ht.2.trans hb'⟩,
    fun _ ht ↦ (hx.hasDerivWithinAt ⟨ha'.trans ht.1, ht.2.trans hb'⟩).mono
      (Icc_subset_Icc ha' hb')⟩

/-- Reversing time turns a local ODE solution for `v` on `[a, b]` into a local ODE solution for
`-v` on `[-b, -a]`. -/
theorem timeReverse (hx : IsLocalODESolIcc v Ω a b x) :
    IsLocalODESolIcc (-v) Ω (-b) (-a) (fun t ↦ x (-t)) := by
  have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc (-b) (-a)) (Icc a b) :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨neg_le_neg hx.le, fun _ ht ↦ hx.mem_domain (hmaps ht), fun t ht ↦ ?_⟩
  simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using
    (hx.hasDerivWithinAt (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps

/-- Shifting `[a, b]` to `[0, b - a]` converts a local two-sided solution into a local forward
solution anchored at `x a`. -/
theorem to_isLocalForwardODESol_shift (hx : IsLocalODESolIcc v Ω a b x) :
    IsLocalForwardODESol v Ω (x a) (b - a) (fun t ↦ x (t + a)) := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + a) (Icc 0 (b - a)) (Icc a b) :=
    fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact ⟨sub_nonneg.mpr hx.le, by simp, fun _ ht ↦ hx.mem_domain (hmaps ht),
    fun _ ht ↦ hasDerivWithinAt_shift_add hmaps (hx.hasDerivWithinAt (hmaps ht))⟩
end IsLocalODESolIcc

/-- Every `ODE.IsLocalForwardODESol` on `[0, T]` is an `ODE.IsLocalODESolIcc` on `[0, T]`. -/
theorem IsLocalForwardODESol.to_isLocalODESolIcc {x₀ : E}
    (hx : IsLocalForwardODESol v Ω x₀ T x) : IsLocalODESolIcc v Ω 0 T x :=
  ⟨hx.nonneg, hx.2.2.1, hx.2.2.2⟩

namespace IsGlobalODESol
/-- Initial-value identity `x 0 = x₀'` for an `ODE.IsGlobalODESol`. -/
theorem apply_zero (hx : IsGlobalODESol v Ω x₀' x) : x 0 = x₀' := hx.1

/-- An `ODE.IsGlobalODESol` stays in `Ω` for all `t : ℝ`. -/
theorem mem_domain (hx : IsGlobalODESol v Ω x₀' x) (t : ℝ) : x t ∈ Ω := hx.2.1 t

/-- Global derivative of an `ODE.IsGlobalODESol` at `t : ℝ`. -/
theorem hasDerivAt (hx : IsGlobalODESol v Ω x₀' x) (t : ℝ) :
    HasDerivAt x (v (x t)) t := hx.2.2 t

/-- Every `ODE.IsGlobalODESol` is globally continuous on `ℝ`. -/
theorem continuous (hx : IsGlobalODESol v Ω x₀' x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hx.hasDerivAt t).continuousAt

/-- Enlarging the state-space subset `Ω ⊆ Ω'` preserves `ODE.IsGlobalODESol`. -/
theorem mono_domain (hx : IsGlobalODESol v Ω x₀' x) (hsub : Ω ⊆ Ω') :
    IsGlobalODESol v Ω' x₀' x :=
  ⟨hx.apply_zero, fun t ↦ hsub (hx.mem_domain t), hx.2.2⟩

/-- Pointwise equality on `ℝ` preserves `ODE.IsGlobalODESol`. -/
theorem congr (hx : IsGlobalODESol v Ω x₀' x) (hxy : ∀ t : ℝ, y t = x t) :
    IsGlobalODESol v Ω x₀' y := by
  obtain rfl : y = x := funext hxy
  exact hx

/-- Time-shifting an `ODE.IsGlobalODESol` by `s : ℝ` produces a global solution starting at
`x s`. -/
theorem shift (hx : IsGlobalODESol v Ω x₀' x) (s : ℝ) :
    IsGlobalODESol v Ω (x s) (fun t ↦ x (t + s)) :=
  ⟨by simp, fun t ↦ hx.mem_domain (t + s), fun t ↦ by
    simpa only [Function.comp_def, one_smul] using
      (hx.hasDerivAt (t + s)).scomp t ((hasDerivAt_id' t).add_const s)⟩

/-- Time-reversing an `ODE.IsGlobalODESol` for `v` produces a global solution for `-v`. -/
theorem neg (hx : IsGlobalODESol v Ω x₀' x) :
    IsGlobalODESol (-v) Ω x₀' (fun t ↦ x (-t)) :=
  ⟨by simpa using hx.apply_zero, fun t ↦ hx.mem_domain (-t), fun t ↦ by
    simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using
      (hx.hasDerivAt (-t)).scomp t (hasDerivAt_neg t)⟩

/-- Every global two-sided solution restricts to a global forward solution on `[0, ∞)`. -/
theorem to_isGlobalForwardODESol (hx : IsGlobalODESol v Ω x₀' x) :
    IsGlobalForwardODESol v Ω x₀' x :=
  ⟨hx.apply_zero, fun t _ ↦ hx.mem_domain t, fun t _ ↦ (hx.hasDerivAt t).hasDerivWithinAt⟩

/-- Every global two-sided solution restricts to a local two-sided solution on `[a, b]` whenever
`a ≤ b`. -/
theorem restrict_Icc (hx : IsGlobalODESol v Ω x₀' x) (hab : a ≤ b) :
    IsLocalODESolIcc v Ω a b x :=
  ⟨hab, fun t _ ↦ hx.mem_domain t, fun t _ ↦ (hx.hasDerivAt t).hasDerivWithinAt⟩
end IsGlobalODESol

private lemma eq_add_nat_mul_of_periodic_Ici {E : Type*} {x : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hper : ∀ t ≥ 0, x (t + T) = x t) :
    ∀ (n : ℕ) (s : ℝ), 0 ≤ s → x (s + (n : ℝ) * T) = x s := by
  intro n
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hnonneg : 0 ≤ s + (n : ℝ) * T := add_nonneg hs (mul_nonneg (Nat.cast_nonneg n) hT.le)
      calc x (s + ((n + 1 : ℕ) : ℝ) * T)
        _ = x ((s + (n : ℝ) * T) + T) := by push_cast; ring_nf
        _ = x (s + (n : ℝ) * T) := hper _ hnonneg
        _ = x s := ih s hs

/-- **Periodic extension of a global forward ODE solution**: if `x` is a global forward solution on
`[0, ∞)` in `Ω` with `x (t + T) = x t` for all `t ≥ 0` (`0 < T`), then the canonical extension
`x_ext t = x (Int.fract (t / T) * T)` is a `T`-periodic global two-sided solution in `Ω` sharing the
image `x '' Ici 0 = x '' Icc 0 T` and agreeing with `x` on `[0, ∞)`. -/
theorem IsGlobalForwardODESol.exists_periodic_isGlobalODESol {x₀ : E}
    (hx : IsGlobalForwardODESol v Ω x₀ x) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t ≥ 0, x (t + T) = x t) :
    ∃ x_ext : ℝ → E,
      IsGlobalODESol v Ω x₀ x_ext ∧
      (∀ t : ℝ, x_ext (t + T) = x_ext t) ∧
      Set.range x_ext = x '' Ici 0 ∧
      Set.range x_ext = x '' Icc 0 T ∧
      EqOn x_ext x (Ici 0) := by
  let x_ext : ℝ → E := fun t ↦ x (Int.fract (t / T) * T)
  have hxT : x T = x 0 := by simpa only [zero_add] using hper 0 le_rfl
  have hpiece : ∀ k : ℤ, EqOn x_ext (fun t ↦ x (t - (k : ℝ) * T))
      (Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) := by
    intro k t ht
    dsimp only [x_ext]
    rcases ht.2.eq_or_lt with h_eq | h_lt
    · subst h_eq
      have hdiv : (((k : ℝ) + 1) * T) / T = ((k + 1 : ℤ) : ℝ) := by
        push_cast; field_simp [hT.ne']
      rw [hdiv, Int.fract_intCast, zero_mul, ← hxT]
      congr 1; ring
    · have hfl : ⌊t / T⌋ = k :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hT).mpr ht.1, (div_lt_iff₀ hT).mpr h_lt⟩
      have hfr : Int.fract (t / T) * T = t - (k : ℝ) * T := by
        rw [Int.fract, hfl, sub_mul, div_mul_cancel₀ _ hT.ne']
      rw [hfr]
  have hx_sol_Icc : IsLocalForwardODESol v Ω x₀ T x := hx.restrict_Icc hT.le
  have hd_piece : ∀ (k : ℤ) {t : ℝ}, t ∈ Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T) →
      HasDerivWithinAt x_ext (v (x_ext t)) (Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) t := by
    intro k t ht
    have hmaps : MapsTo (fun u : ℝ ↦ u - (k : ℝ) * T)
        (Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) (Icc 0 T) :=
      fun u hu ↦ ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩
    have hd_sub : HasDerivWithinAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1
        (Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) t :=
      ((hasDerivAt_id' t).sub_const ((k : ℝ) * T)).hasDerivWithinAt
    have hd_comp : HasDerivWithinAt (fun u : ℝ ↦ x (u - (k : ℝ) * T))
        (v (x (t - (k : ℝ) * T))) (Icc ((k : ℝ) * T) (((k : ℝ) + 1) * T)) t := by
      simpa only [Function.comp_def, one_smul] using
        (hx_sol_Icc.hasDerivWithinAt (hmaps ht)).scomp t hd_sub hmaps
    rw [hpiece k ht]
    exact hd_comp.congr (hpiece k) (hpiece k ht)
  have hderiv : ∀ t : ℝ, HasDerivAt x_ext (v (x_ext t)) t := fun t ↦ by
    set k : ℤ := ⌊t / T⌋
    have hk1 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    have hk2 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
    rcases hk1.eq_or_lt with h_eq | h_lt
    · have hright : HasDerivWithinAt x_ext (v (x_ext t)) (Ici t) t :=
        (hd_piece k ⟨hk1, hk2.le⟩).mono_of_mem_nhdsWithin <|
          Filter.mem_of_superset (Ico_mem_nhdsGE hk2) fun u hu ↦ ⟨hk1.trans hu.1, hu.2.le⟩
      have ht_end : t = (((k - 1 : ℤ) : ℝ) + 1) * T := by push_cast; linarith
      have ht_lo : ((k - 1 : ℤ) : ℝ) * T < t := by push_cast; linarith
      have hleft : HasDerivWithinAt x_ext (v (x_ext t)) (Iic t) t :=
        (hd_piece (k - 1) ⟨ht_lo.le, ht_end.le⟩).mono_of_mem_nhdsWithin <|
          Filter.mem_of_superset (Ioc_mem_nhdsLE ht_lo) fun u hu ↦ ⟨hu.1.le, hu.2.trans ht_end.le⟩
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · exact (hd_piece k ⟨hk1, hk2.le⟩).hasDerivAt (Icc_mem_nhds h_lt hk2)
  have hper_ext : ∀ t : ℝ, x_ext (t + T) = x_ext t := fun t ↦ by
    dsimp only [x_ext]
    rw [add_div, div_self hT.ne', Int.fract_add_one]
  have heq_Ici : EqOn x_ext x (Ici 0) := fun t ht ↦ by
    dsimp only [x_ext]
    have hfl_nn : 0 ≤ ⌊t / T⌋ := Int.floor_nonneg.mpr (div_nonneg ht hT.le)
    let n : ℕ := ⌊t / T⌋.toNat
    have hn : (n : ℝ) = (⌊t / T⌋ : ℝ) := by
      rw [← Int.cast_natCast n, Int.toNat_of_nonneg hfl_nn]
    have hdecomp : Int.fract (t / T) * T + (n : ℝ) * T = t := by
      rw [hn, Int.fract, sub_mul, div_mul_cancel₀ _ hT.ne', sub_add_cancel]
    have hfr_nn : 0 ≤ Int.fract (t / T) * T := mul_nonneg (Int.fract_nonneg _) hT.le
    conv_rhs => rw [← hdecomp]
    exact (eq_add_nat_mul_of_periodic_Ici hT hper n _ hfr_nn).symm
  have hsub1 : Set.range x_ext ⊆ x '' Icc 0 T := by
    rintro _ ⟨t, rfl⟩
    exact ⟨Int.fract (t / T) * T,
      ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
        mul_le_of_le_one_left hT.le (Int.fract_lt_one _).le⟩,
      rfl⟩
  have hsub2 : x '' Icc 0 T ⊆ x '' Ici 0 := image_mono Icc_subset_Ici_self
  have hsub3 : x '' Ici 0 ⊆ Set.range x_ext := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, heq_Ici ht⟩
  exact ⟨x_ext, ⟨by simp [x_ext, hx.apply_zero],
    fun t ↦ hx.mem_domain (mul_nonneg (Int.fract_nonneg _) hT.le), hderiv⟩,
    hper_ext, Subset.antisymm (hsub1.trans hsub2) hsub3, Subset.antisymm hsub1 (hsub2.trans hsub3),
    heq_Ici⟩

end SolutionPredicates

/-! ## 2. Backward Uniqueness and Periodic-vs-Injective Dichotomy -/

section UniquenessAndPeriodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Left-endpoint compact-interval uniqueness**: if `v` is locally Lipschitz on `Ω`, two local
solutions on `[a, b]` in `Ω` agreeing at `a` coincide on `[a, b]`. -/
theorem eqOn_Icc_of_locallyLipschitzOn_left {v : E → E} {Ω : Set E} {a b : ℝ} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : IsLocalODESolIcc v Ω a b x) (hy : IsLocalODESolIcc v Ω a b y)
    (ha : x a = y a) : EqOn x y (Icc a b) := by
  have heq := eqOn_Icc_of_locallyLipschitzOn hv hx.to_isLocalForwardODESol_shift
    (ha ▸ hy.to_isLocalForwardODESol_shift)
  intro t ht
  have hs : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  simpa only [sub_add_cancel] using heq hs

/-- **Right-endpoint (backward) compact-interval uniqueness**: if `v` is locally Lipschitz on `Ω`,
two local solutions on `[a, b]` in `Ω` agreeing at `b` coincide on `[a, b]`. -/
theorem eqOn_Icc_of_locallyLipschitzOn_right {v : E → E} {Ω : Set E} {a b : ℝ} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : IsLocalODESolIcc v Ω a b x) (hy : IsLocalODESolIcc v Ω a b y)
    (hb : x b = y b) : EqOn x y (Icc a b) := by
  have heq := eqOn_Icc_of_locallyLipschitzOn_left hv.neg hx.timeReverse hy.timeReverse
    (by simpa only [neg_neg] using hb)
  intro t ht
  have hnt : -t ∈ Icc (-b) (-a) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  simpa only [neg_neg] using heq hnt

/-- **Pointwise two-sided compact-interval uniqueness**: if `v` is locally Lipschitz on `Ω`, two
local solutions on `[a, b]` in `Ω` agreeing at any `t₀ ∈ [a, b]` coincide on `[a, b]`. -/
theorem eqOn_Icc_of_locallyLipschitzOn_mem {v : E → E} {Ω : Set E} {a b t₀ : ℝ} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : IsLocalODESolIcc v Ω a b x) (hy : IsLocalODESolIcc v Ω a b y)
    (ht₀ : t₀ ∈ Icc a b) (heq : x t₀ = y t₀) : EqOn x y (Icc a b) := by
  intro t ht
  rcases le_total t t₀ with hle | hle
  · exact eqOn_Icc_of_locallyLipschitzOn_right hv
      (hx.restrict_Icc le_rfl ht₀.1 ht₀.2) (hy.restrict_Icc le_rfl ht₀.1 ht₀.2) heq ⟨ht.1, hle⟩
  · exact eqOn_Icc_of_locallyLipschitzOn_left hv
      (hx.restrict_Icc ht₀.1 ht₀.2 le_rfl) (hy.restrict_Icc ht₀.1 ht₀.2 le_rfl) heq ⟨hle, ht.2⟩

/-- **Global two-sided uniqueness**: if `v` is locally Lipschitz on `Ω`, any two global two-sided
solutions in `Ω` with the same value at `t = 0` coincide everywhere on `ℝ`. -/
theorem eqOn_univ_of_locallyLipschitzOn {v : E → E} {Ω : Set E} {x₀ : E} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : IsGlobalODESol v Ω x₀ x) (hy : IsGlobalODESol v Ω x₀ y) :
    EqOn x y univ := fun t _ ↦
  eqOn_Icc_of_locallyLipschitzOn_mem hv (hx.restrict_Icc min_le_max) (hy.restrict_Icc min_le_max)
    ⟨min_le_right t 0, le_max_right t 0⟩ (hx.apply_zero.trans hy.apply_zero.symm)
    ⟨min_le_left t 0, le_max_left t 0⟩

/-- **Backward propagation of self-intersection (periodicity)**: if `v` is locally Lipschitz on `Ω`
and a global forward solution `x` on `[0, ∞)` satisfies `x t₁ = x t₂` with `0 ≤ t₁ < t₂`, then
`x (t + (t₂ - t₁)) = x t` for all `t ≥ 0`. -/
theorem IsGlobalForwardODESol.periodic_of_apply_eq {v : E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E}
    (hv : LocallyLipschitzOn Ω v) (hx : IsGlobalForwardODESol v Ω x₀ x)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (heq : x t₁ = x t₂) :
    ∀ t ≥ (0 : ℝ), x (t + (t₂ - t₁)) = x t := by
  let T : ℝ := t₂ - t₁
  have hT_nn : 0 ≤ T := sub_nonneg.mpr ht₁₂.le
  have h_right : ∀ s ≥ (0 : ℝ), x (s + t₂) = x (s + t₁) := fun s hs ↦
    eqOn_Ici_of_locallyLipschitzOn hv
      (hx.shift (ht₁.trans ht₁₂.le)) (heq ▸ hx.shift ht₁) hs
  have h_left : EqOn (fun u ↦ x (u + T)) x (Icc 0 t₁) := by
    refine eqOn_Icc_of_locallyLipschitzOn_right hv
      (((hx.shift hT_nn).restrict_Icc ht₁).to_isLocalODESolIcc)
      ((hx.restrict_Icc ht₁).to_isLocalODESolIcc) ?_
    simpa [T] using heq.symm
  intro t ht
  rcases le_total t t₁ with hle | hge
  · exact h_left ⟨ht, hle⟩
  · have hs : 0 ≤ t - t₁ := sub_nonneg.mpr hge
    simpa only [T, show t - t₁ + t₂ = t + (t₂ - t₁) by ring, sub_add_cancel] using
      h_right (t - t₁) hs

/-- **Periodic-vs-injective dichotomy**: for a locally Lipschitz vector field `v` on `Ω` and a
global forward solution `x` starting at `x₀` with `v x₀ ≠ 0`, either `x` is injective on `[0, ∞)`,
or `x` admits a minimal positive period `T > 0` such that `x (t + T) = x t` for all `t ≥ 0`,
`x s ≠ x 0` for all `s ∈ (0, T)`, and `x` is injective on `[0, T)`. -/
theorem IsGlobalForwardODESol.injOn_or_exists_minimalPeriod {v : E → E} {Ω : Set E} {x₀ : E}
    {x : ℝ → E} (hv : LocallyLipschitzOn Ω v) (hx : IsGlobalForwardODESol v Ω x₀ x)
    (hv0 : v x₀ ≠ 0) :
    InjOn x (Ici 0) ∨
      ∃ T > (0 : ℝ), (∀ t ≥ (0 : ℝ), x (t + T) = x t) ∧
        (∀ s ∈ Ioo 0 T, x s ≠ x 0) ∧ InjOn x (Ico 0 T) := by
  by_cases hinj : InjOn x (Ici 0)
  · exact Or.inl hinj
  · right
    simp only [InjOn, mem_Ici, not_forall] at hinj
    obtain ⟨t₁, ht₁, t₂, ht₂, heq, hne⟩ := hinj
    have hper₀ : ∃ P₀ > (0 : ℝ), x P₀ = x 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨t₂ - t₁, sub_pos.mpr hlt, ?_⟩
        simpa only [zero_add] using hx.periodic_of_apply_eq hv ht₁ hlt heq 0 le_rfl
      · refine ⟨t₁ - t₂, sub_pos.mpr hgt, ?_⟩
        simpa only [zero_add] using hx.periodic_of_apply_eq hv ht₂ hgt heq.symm 0 le_rfl
    have hslope : Tendsto (slope x 0) (𝓝[>] 0) (𝓝 (v x₀)) := by
      have hd : HasDerivWithinAt x (v x₀) (Ici 0) 0 := by
        simpa only [hx.apply_zero] using hx.hasDerivWithinAt le_rfl
      have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext; simp [lt_iff_le_and_ne, eq_comm]
      simpa only [hdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hev_ne : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope x 0 s ≠ 0 :=
      hslope.eventually (isOpen_compl_singleton.mem_nhds hv0)
    obtain ⟨δ, hδ, hδ_ne⟩ := Metric.mem_nhdsWithin_iff.mp hev_ne
    have hno_hit : ∀ s ∈ Ioo (0 : ℝ) δ, x s ≠ x 0 := fun s hs hxs ↦ by
      have hs_mem : s ∈ ball (0 : ℝ) δ ∩ Ioi 0 :=
        ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2, hs.1⟩
      have hsl0 : slope x 0 s = 0 := by rw [slope, vsub_eq_sub, hxs, sub_self, smul_zero]
      exact hδ_ne hs_mem hsl0
    let S : Set ℝ := {t : ℝ | 0 < t ∧ x t = x 0}
    have hS_eq : S = {t ∈ Ici δ | x t = x 0} := by
      ext t
      refine ⟨fun ⟨ht0, hxt⟩ ↦ ⟨?_, hxt⟩, fun ⟨htδ, hxt⟩ ↦ ⟨hδ.trans_le htδ, hxt⟩⟩
      by_contra hlt
      exact hno_hit t ⟨ht0, not_le.mp hlt⟩ hxt
    have hS_closed : IsClosed S := by
      rw [hS_eq]
      exact (hx.continuousOn.mono (Ici_subset_Ici.mpr hδ.le)).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_singleton
    obtain ⟨P₀, hP₀, hxP₀⟩ := hper₀
    have hS_ne : S.Nonempty := ⟨P₀, hP₀, hxP₀⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
    let T : ℝ := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hT_pos : 0 < T := hT_mem.1
    have hT_per : ∀ t ≥ (0 : ℝ), x (t + T) = x t := by
      simpa only [sub_zero] using hx.periodic_of_apply_eq hv le_rfl hT_pos hT_mem.2.symm
    have hT_min : ∀ s ∈ Ioo 0 T, x s ≠ x 0 := fun s hs hxs ↦
      (not_le_of_gt hs.2) (csInf_le hS_bdd ⟨hs.1, hxs⟩)
    refine ⟨T, hT_pos, hT_per, hT_min, fun s₁ hs₁ s₂ hs₂ hxs ↦ ?_⟩
    by_contra hs_ne
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hp := hx.periodic_of_apply_eq hv hs₁.1 hlt hxs 0 le_rfl
      rw [zero_add] at hp
      exact hT_min (s₂ - s₁) ⟨sub_pos.mpr hlt, by linarith [hs₁.1, hs₂.2]⟩ hp
    · have hp := hx.periodic_of_apply_eq hv hs₂.1 hgt hxs.symm 0 le_rfl
      rw [zero_add] at hp
      exact hT_min (s₁ - s₂) ⟨sub_pos.mpr hgt, by linarith [hs₂.1, hs₁.2]⟩ hp

end UniquenessAndPeriodicity

end ODE

/-! ## 3. Compact-Thickening Lipschitz Bound, Continuous Dependence, and Invariance -/

namespace LocallyLipschitzOn

/-- **Compact-thickening Lipschitz lemma**: if `Ω` is open in a pseudometric space, `v` is locally
Lipschitz on `Ω`, and `K ⊆ Ω` is compact, then there exist `ρ > 0` and `L : ℝ≥0` such that
`Metric.thickening ρ K ⊆ Ω` and `v` is globally `L`-Lipschitz on `Metric.thickening ρ K`. -/
theorem exists_lipschitzOnWith_thickening_of_isCompact {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {Ω K : Set α} {v : α → β}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ρ > (0 : ℝ), ∃ L : ℝ≥0, thickening ρ K ⊆ Ω ∧ LipschitzOnWith L v (thickening ρ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, zero_lt_one, 0, by simp, by simp⟩
  have hloc : ∀ z : K, ∃ r > (0 : ℝ), ∃ L : ℝ≥0,
      ball z.val (2 * r) ⊆ Ω ∧ LipschitzOnWith L v (ball z.val (2 * r)) := fun z ↦ by
    obtain ⟨L, t, ht, hL⟩ := hv (hKΩ z.property)
    rw [hΩ.nhdsWithin_eq (hKΩ z.property)] at ht
    obtain ⟨s, hs, hs_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hΩ.mem_nhds (hKΩ z.property)))
    refine ⟨s / 2, half_pos hs, L, ?_, ?_⟩
    · rw [mul_div_cancel₀ s two_ne_zero]; exact hs_sub.trans inter_subset_right
    · rw [mul_div_cancel₀ s two_ne_zero]; exact hL.mono (hs_sub.trans inter_subset_left)
  choose r hr L hsub hL using hloc
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.val (r z))
    (fun _ ↦ isOpen_ball) (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hF_cov hy₀)
    exact ⟨z, hz⟩
  let r₀ : ℝ := F.inf' hF_ne r
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ hr z
  let ρ : ℝ := r₀ / 2
  have hρ_pos : 0 < ρ := half_pos hr₀_pos
  have h_ball : ∀ x ∈ thickening ρ K, ∃ z ∈ F, x ∈ ball z.val (2 * r z) := fun x hx ↦ by
    obtain ⟨w, hwK, hxw⟩ := mem_thickening_iff.mp hx
    obtain ⟨z, hzF, hwz⟩ := mem_iUnion₂.mp (hF_cov hwK)
    refine ⟨z, hzF, ?_⟩
    rw [mem_ball] at hwz ⊢
    have hrz : r₀ ≤ r z := Finset.inf'_le r hzF
    calc dist x z.val ≤ dist x w + dist w z.val := dist_triangle x w z.val
      _ < ρ + r z := add_lt_add hxw hwz
      _ ≤ 2 * r z := by dsimp [ρ]; linarith
  have h_thick_sub : thickening ρ K ⊆ Ω := fun x hx ↦ by
    obtain ⟨z, hzF, hxz⟩ := h_ball x hx
    exact hsub z hxz
  let L₀ : ℝ≥0 := F.sup L
  let M : ℝ := F.sup' hF_ne fun z ↦ (L z : ℝ) * (2 * r z) + dist (v z.val) (v y₀)
  have hM_nn : 0 ≤ M := by
    obtain ⟨z, hzF⟩ := hF_ne
    have h1 : 0 ≤ (L z : ℝ) * (2 * r z) + dist (v z.val) (v y₀) :=
      add_nonneg (mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg zero_le_two (hr z).le)) dist_nonneg
    exact h1.trans (Finset.le_sup' (fun z ↦ (L z : ℝ) * (2 * r z) + dist (v z.val) (v y₀)) hzF)
  have h_bound : ∀ x ∈ thickening ρ K, dist (v x) (v y₀) ≤ M := fun x hx ↦ by
    obtain ⟨z, hzF, hxz⟩ := h_ball x hx
    have hdz : dist (v x) (v z.val) ≤ (L z : ℝ) * dist x z.val :=
      (hL z).dist_le_mul x hxz z.val (mem_ball_self (mul_pos two_pos (hr z)))
    calc dist (v x) (v y₀) ≤ dist (v x) (v z.val) + dist (v z.val) (v y₀) := dist_triangle _ _ _
      _ ≤ (L z : ℝ) * dist x z.val + dist (v z.val) (v y₀) := add_le_add hdz le_rfl
      _ ≤ (L z : ℝ) * (2 * r z) + dist (v z.val) (v y₀) := by
          gcongr; exact (mem_ball.mp hxz).le
      _ ≤ M := Finset.le_sup' (fun z ↦ (L z : ℝ) * (2 * r z) + dist (v z.val) (v y₀)) hzF
  let L_res : ℝ≥0 := max L₀ ⟨2 * M / ρ, div_nonneg (mul_nonneg zero_le_two hM_nn) hρ_pos.le⟩
  refine ⟨ρ, hρ_pos, L_res, h_thick_sub, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  by_cases hxy : dist x y < ρ
  · obtain ⟨w, hwK, hxw⟩ := mem_thickening_iff.mp hx
    obtain ⟨z, hzF, hwz⟩ := mem_iUnion₂.mp (hF_cov hwK)
    have hrz : r₀ ≤ r z := Finset.inf'_le r hzF
    have hxz : x ∈ ball z.val (2 * r z) := by
      rw [mem_ball] at hwz ⊢
      calc dist x z.val ≤ dist x w + dist w z.val := dist_triangle x w z.val
        _ < ρ + r z := add_lt_add hxw hwz
        _ ≤ 2 * r z := by dsimp [ρ]; linarith
    have hyz : y ∈ ball z.val (2 * r z) := by
      rw [mem_ball] at hwz ⊢
      calc dist y z.val ≤ dist y x + dist x w + dist w z.val := by
            linarith [dist_triangle y x z.val, dist_triangle x w z.val]
        _ < ρ + ρ + r z := add_lt_add (add_lt_add (by rwa [dist_comm]) hxw) hwz
        _ ≤ 2 * r z := by dsimp [ρ]; linarith
    have hdl := (hL z).dist_le_mul x hxz y hyz
    have hle : (L z : ℝ) ≤ (L_res : ℝ) :=
      NNReal.coe_le_coe.mpr ((Finset.le_sup hzF).trans (le_max_left _ _))
    exact hdl.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)
  · have hge : ρ ≤ dist x y := not_lt.mp hxy
    have h2M : dist (v x) (v y) ≤ 2 * M := by
      calc dist (v x) (v y) ≤ dist (v x) (v y₀) + dist (v y) (v y₀) := dist_triangle_right _ _ _
        _ ≤ M + M := add_le_add (h_bound x hx) (h_bound y hy)
        _ = 2 * M := by ring
    have hdiv : 2 * M / ρ ≤ (L_res : ℝ) := le_max_right _ _
    calc dist (v x) (v y) ≤ 2 * M := h2M
      _ = (2 * M / ρ) * ρ := by field_simp [hρ_pos.ne']
      _ ≤ (2 * M / ρ) * dist x y := mul_le_mul_of_nonneg_left hge (by positivity)
      _ ≤ (L_res : ℝ) * dist x y := mul_le_mul_of_nonneg_right hdiv dist_nonneg

end LocallyLipschitzOn

namespace ODE

section ContinuousDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dist_le_exp_of_lipschitzOnWith_thickening {v : E → E} {Ω : Set E}
    {x₀ y₀ : E} {T T' ρ r : ℝ} {L : ℝ≥0} {x y : ℝ → E}
    (hρ : 0 < ρ) (hr : r ≤ ρ) (hL : LipschitzOnWith L v (thickening ρ (x '' Icc 0 T)))
    (hx : IsLocalForwardODESol v Ω x₀ T x) (hT' : T' ≤ T)
    (hy : IsLocalForwardODESol v Ω y₀ T' y) (hr_lt : dist y₀ x₀ * Real.exp ((L : ℝ) * T') < r) :
    ∀ t ∈ Icc 0 T', dist (y t) (x t) ≤ dist y₀ x₀ * Real.exp ((L : ℝ) * t) ∧
      dist (y t) (x t) < r := by
  have hx' : IsLocalForwardODESol v Ω x₀ T' x := hx.restrict_Icc hy.nonneg hT'
  let S : Set ℝ := {s ∈ Icc 0 T' | r ≤ dist (y s) (x s)}
  have hS_empty : S = ∅ := by
    by_contra hne
    obtain ⟨s', hs'⟩ := ne_empty_iff_nonempty.mp hne
    have hS_closed : IsClosed S :=
      (continuous_dist.comp_continuousOn
        (hy.continuousOn.prodMk hx'.continuousOn)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
    let sstar : ℝ := sInf S
    have hsstar_mem : sstar ∈ S := hS_closed.csInf_mem ⟨s', hs'⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hsub_sstar : Icc 0 sstar ⊆ Icc 0 T' := Icc_subset_Icc_right hsstar_mem.1.2
    have h_gron := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ v)
      (s := fun _ ↦ thickening ρ (x '' Icc 0 T)) (a := 0) (b := sstar) (K := L)
      (f := y) (g := x) (δ := dist y₀ x₀) (fun _ _ ↦ hL)
      (hy.continuousOn.mono hsub_sstar)
      (fun s hs ↦ hy.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le hsstar_mem.1.2⟩)
      (fun s hs ↦ by
        have hs_mem : s ∈ Icc 0 T' := ⟨hs.1, hs.2.le.trans hsstar_mem.1.2⟩
        have hlt : dist (y s) (x s) < r := by
          by_contra hge
          exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hs_mem, not_lt.mp hge⟩)
        exact mem_thickening_iff.mpr
          ⟨x s, ⟨s, ⟨hs_mem.1, hs_mem.2.trans hT'⟩, rfl⟩, hlt.trans_le hr⟩)
      (hx'.continuousOn.mono hsub_sstar)
      (fun s hs ↦ hx'.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le hsstar_mem.1.2⟩)
      (fun s hs ↦ self_subset_thickening hρ _
        ⟨s, ⟨hs.1, hs.2.le.trans (hsstar_mem.1.2.trans hT')⟩, rfl⟩)
      (by rw [hy.apply_zero, hx'.apply_zero])
      sstar ⟨hsstar_mem.1.1, le_rfl⟩
    have hbound : dist (y sstar) (x sstar) ≤ dist y₀ x₀ * Real.exp ((L : ℝ) * T') := by
      refine h_gron.trans ?_; rw [sub_zero]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsstar_mem.1.2 L.coe_nonneg)) dist_nonneg
    linarith [hsstar_mem.2, hr_lt]
  have h_all_lt : ∀ s ∈ Icc 0 T', dist (y s) (x s) < r := fun s hs ↦ by
    by_contra hge
    have hmem : s ∈ S := ⟨hs, not_lt.mp hge⟩
    rw [hS_empty] at hmem
    exact hmem
  have h_gron := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ v)
    (s := fun _ ↦ thickening ρ (x '' Icc 0 T)) (a := 0) (b := T') (K := L)
    (f := y) (g := x) (δ := dist y₀ x₀) (fun _ _ ↦ hL) hy.continuousOn
    (fun s hs ↦ hy.hasDerivWithinAt_Ici hs)
    (fun s hs ↦ mem_thickening_iff.mpr
      ⟨x s, ⟨s, ⟨hs.1, hs.2.le.trans hT'⟩, rfl⟩,
        (h_all_lt s (Ico_subset_Icc_self hs)).trans_le hr⟩)
    hx'.continuousOn (fun s hs ↦ hx'.hasDerivWithinAt_Ici hs)
    (fun s hs ↦ self_subset_thickening hρ _ ⟨s, ⟨hs.1, hs.2.le.trans hT'⟩, rfl⟩)
    (by rw [hy.apply_zero, hx'.apply_zero])
  intro t ht
  exact ⟨by simpa only [sub_zero] using h_gron t ht, h_all_lt t ht⟩

/-- **Quantitative continuous dependence on compact intervals**: given open `Ω`,
`LocallyLipschitzOn` `v` on `Ω`, a local forward solution `x` on `[0, T]` starting at `x₀`, and
`ε > 0`, there exist `δ > 0` and `L : ℝ≥0` such that any local forward solution `y` on `[0, T]` in
`Ω` with `dist y₀ x₀ < δ` satisfies `dist (y t) (x t) ≤ dist y₀ x₀ * exp (L * t)` and
`dist (y t) (x t) < ε` for all `t ∈ [0, T]`. -/
theorem exists_delta_dist_le_exp_of_isLocalForwardODESol {v : E → E} {Ω : Set E} {x₀ : E}
    {T : ℝ} {x : ℝ → E} (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hx : IsLocalForwardODESol v Ω x₀ T x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ L : ℝ≥0, ∀ (y₀ : E) (y : ℝ → E),
      IsLocalForwardODESol v Ω y₀ T y → dist y₀ x₀ < δ →
      ∀ t ∈ Icc 0 T, dist (y t) (x t) ≤ dist y₀ x₀ * Real.exp ((L : ℝ) * t) ∧
        dist (y t) (x t) < ε := by
  have hK_comp : IsCompact (x '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hx.continuousOn
  have hK_sub : x '' Icc 0 T ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩; exact hx.mem_domain ht
  obtain ⟨ρ, hρ, L, _, hL⟩ := hv.exists_lipschitzOnWith_thickening_of_isCompact hΩ hK_comp hK_sub
  let r : ℝ := min ε ρ
  have hr_pos : 0 < r := lt_min hε hρ
  let δ : ℝ := r * Real.exp (-((L : ℝ) * T))
  have hδ_pos : 0 < δ := mul_pos hr_pos (Real.exp_pos _)
  refine ⟨δ, hδ_pos, L, fun y₀ y hy hy₀ t ht ↦ ?_⟩
  have hr_lt : dist y₀ x₀ * Real.exp ((L : ℝ) * T) < r := by
    calc dist y₀ x₀ * Real.exp ((L : ℝ) * T)
      _ < δ * Real.exp ((L : ℝ) * T) := mul_lt_mul_of_pos_right hy₀ (Real.exp_pos _)
      _ = r := by
          dsimp [δ]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h := dist_le_exp_of_lipschitzOnWith_thickening hρ (min_le_right _ _) hL hx le_rfl hy hr_lt
    t ht
  exact ⟨h.1, h.2.trans_le (min_le_left _ _)⟩

/-- **Uniform convergence on compact intervals**: for open `Ω` and locally Lipschitz `v` on `Ω`,
if initial states `y₀ i` converge to `x₀` along a filter `p` and local forward solutions `y i` on
`[0, T]` exist eventually along `p`, then `y i` converges uniformly on `[0, T]` to the solution
`x` starting at `x₀`. -/
theorem tendsto_uniformlyOn_Icc_of_locallyLipschitzOn {ι : Type*} {p : Filter ι}
    {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} {x : ℝ → E} {y₀ : ι → E} {y : ι → ℝ → E}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v) (hx : IsLocalForwardODESol v Ω x₀ T x)
    (hy : ∀ᶠ i in p, IsLocalForwardODESol v Ω (y₀ i) T (y i)) (hy₀ : Tendsto y₀ p (𝓝 x₀)) :
    TendstoUniformlyOn y x p (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, _, hdep⟩ := exists_delta_dist_le_exp_of_isLocalForwardODESol hΩ hv hx hε
  filter_upwards [hy, Metric.tendsto_nhds.mp hy₀ δ hδ] with i hyi hdy t ht
  rw [dist_comm]
  exact (hdep (y₀ i) (y i) hyi hdy t ht).2

/-- **Banach-space nearby-solution existence and continuous dependence**: on a real Banach space
`E` with open `Ω` and locally Lipschitz `v` on `Ω`, if `x` is a local forward solution on `[0, T]`
starting at `x₀`, then for every `ε > 0` there exist `δ > 0` and `L : ℝ≥0` such that every
`y₀` with `dist y₀ x₀ < δ` admits a local forward solution `y` on `[0, T]` in `Ω` satisfying the
exponential Grönwall bound and `dist (y t) (x t) < ε` on `[0, T]`. -/
theorem exists_isLocalForwardODESol_dist_le_exp [CompleteSpace E] {v : E → E} {Ω : Set E}
    {x₀ : E} {T : ℝ} {x : ℝ → E} (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hx : IsLocalForwardODESol v Ω x₀ T x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ L : ℝ≥0, ∀ y₀ : E, dist y₀ x₀ < δ →
      ∃ y : ℝ → E, IsLocalForwardODESol v Ω y₀ T y ∧
        ∀ t ∈ Icc 0 T, dist (y t) (x t) ≤ dist y₀ x₀ * Real.exp ((L : ℝ) * t) ∧
          dist (y t) (x t) < ε := by
  have hK_comp : IsCompact (x '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hx.continuousOn
  have hK_sub : x '' Icc 0 T ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩; exact hx.mem_domain ht
  obtain ⟨ρ, hρ, L, hthick_sub, hL⟩ :=
    hv.exists_lipschitzOnWith_thickening_of_isCompact hΩ hK_comp hK_sub
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.image_of_continuousOn
      ((hv.mono hK_sub).continuousOn.comp hx.continuousOn
        (fun t ht ↦ ⟨t, ht, rfl⟩))).isBounded.subset_closedBall 0
  let M : ℝ := max C 0 + (L : ℝ) * ρ
  have hM_nn : 0 ≤ M := by positivity
  have hv_bdd : ∀ w ∈ thickening ρ (x '' Icc 0 T), ‖v w‖ ≤ M := fun w hw ↦ by
    obtain ⟨_, ⟨t, ht, rfl⟩, hwxt⟩ := mem_thickening_iff.mp hw
    have hvt_norm : ‖v (x t)‖ ≤ max C 0 := by
      have hm := hC ⟨t, ht, rfl⟩
      rw [mem_closedBall_zero_iff] at hm
      exact hm.trans (le_max_left _ _)
    have hdiff : ‖v w - v (x t)‖ ≤ (L : ℝ) * ρ := by
      have hxt_mem : x t ∈ thickening ρ (x '' Icc 0 T) :=
        self_subset_thickening hρ _ ⟨t, ht, rfl⟩
      simpa only [dist_eq_norm] using
        (hL.dist_le_mul w hw (x t) hxt_mem).trans
          (mul_le_mul_of_nonneg_left hwxt.le L.coe_nonneg)
    calc ‖v w‖ ≤ ‖v w - v (x t)‖ + ‖v (x t)‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ρ + max C 0 := add_le_add hdiff hvt_norm
      _ = M := add_comm _ _
  let r : ℝ := min ε (ρ / 2)
  have hr_pos : 0 < r := lt_min hε (half_pos hρ)
  let δ : ℝ := r * Real.exp (-((L : ℝ) * T))
  have hδ_pos : 0 < δ := mul_pos hr_pos (Real.exp_pos _)
  refine ⟨δ, hδ_pos, L, fun y₀ hy₀ ↦ ?_⟩
  have hy₀_mem : y₀ ∈ Ω := hthick_sub <| mem_thickening_iff.mpr ⟨x 0, ⟨0, ⟨le_rfl, hx.nonneg⟩,
    rfl⟩, by
      rw [hx.apply_zero]
      have hδ_le_r : δ ≤ r := mul_le_of_le_one_right hr_pos.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg L.coe_nonneg hx.nonneg)))
      exact hy₀.trans_le (hδ_le_r.trans ((min_le_right _ _).trans (half_le_self hρ.le)))⟩
  have h_bound_sol : ∀ {T' : ℝ} {y : ℝ → E}, T' ≤ T → IsLocalForwardODESol v Ω y₀ T' y →
      ∀ t ∈ Icc 0 T', dist (y t) (x t) ≤ dist y₀ x₀ * Real.exp ((L : ℝ) * t) ∧
        dist (y t) (x t) < r := fun {T' y} hT' hy ↦ by
    have hr_lt : dist y₀ x₀ * Real.exp ((L : ℝ) * T') < r := by
      have h1 : Real.exp ((L : ℝ) * T') ≤ Real.exp ((L : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT' L.coe_nonneg)
      calc dist y₀ x₀ * Real.exp ((L : ℝ) * T')
        _ ≤ dist y₀ x₀ * Real.exp ((L : ℝ) * T) := mul_le_mul_of_nonneg_left h1 dist_nonneg
        _ < δ * Real.exp ((L : ℝ) * T) := mul_lt_mul_of_pos_right hy₀ (Real.exp_pos _)
        _ = r := by
            dsimp [δ]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact dist_le_exp_of_lipschitzOnWith_thickening hρ
      ((min_le_right _ _).trans (half_le_self hρ.le)) hL hx hT' hy hr_lt
  rcases exists_globalForwardODESol_or_compact_exit hΩ hv hy₀_mem with
    ⟨y, hy_glob, _⟩ | ⟨T_max, hT_pos, y, hS_eq, hy_ico, _⟩
  · refine ⟨y, hy_glob.restrict_Icc hx.nonneg, fun t ht ↦ ?_⟩
    have h := h_bound_sol le_rfl (hy_glob.restrict_Icc hx.nonneg) t ht
    exact ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
  · have hT_gt : T < T_max := by
      by_contra hle
      have hT_le : T_max ≤ T := not_lt.mp hle
      have hy_thick : ∀ t ∈ Ico 0 T_max, y t ∈ thickening ρ (x '' Icc 0 T) := fun t ht ↦ by
        have hlt := (h_bound_sol (ht.2.le.trans hT_le) (hy_ico.restrict_Icc ht.1 ht.2) t
          ⟨ht.1, le_rfl⟩).2
        exact mem_thickening_iff.mpr ⟨x t, ⟨t, ⟨ht.1, ht.2.le.trans hT_le⟩, rfl⟩,
          hlt.trans_le ((min_le_right _ _).trans (half_le_self hρ.le))⟩
      have hy_lip : ∀ {s t : ℝ}, s ∈ Ico 0 T_max → t ∈ Ico 0 T_max →
          dist (y s) (y t) ≤ M * dist s t := fun {s t} hs ht ↦ by
        rcases le_total s t with hst | hts
        · have hsub : Icc s t ⊆ Ico 0 T_max := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans_lt ht.2⟩
          have hnorm := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun u hu ↦ ((hy_ico.hasDerivWithinAt (hsub hu)).mono hsub))
            (fun u hu ↦ hv_bdd (y u) (hy_thick u (hsub hu)))
            ⟨hst, le_rfl⟩ ⟨le_rfl, hst⟩
          simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst),
            dist_comm (y s) (y t), dist_comm s t] using hnorm
        · have hsub : Icc t s ⊆ Ico 0 T_max := fun u hu ↦ ⟨ht.1.trans hu.1, hu.2.trans_lt hs.2⟩
          have hnorm := (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun u hu ↦ ((hy_ico.hasDerivWithinAt (hsub hu)).mono hsub))
            (fun u hu ↦ hv_bdd (y u) (hy_thick u (hsub hu)))
            ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩
          simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts)] using
            hnorm
      let u : ℕ → ℝ := fun n ↦ T_max - T_max / ((n : ℝ) + 2)
      have hu_mem : ∀ n : ℕ, u n ∈ Ico 0 T_max := fun n ↦ by
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < T_max / ((n : ℝ) + 2) := div_pos hT_pos (by linarith)
        have hlt : T_max / ((n : ℝ) + 2) < T_max := div_lt_self hT_pos hn2
        exact ⟨sub_nonneg.mpr hlt.le, sub_lt_self T_max hpos⟩
      have hu_lim : Tendsto u atTop (𝓝 T_max) := by
        have hzero : Tendsto (fun n : ℕ ↦ T_max / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero] using tendsto_const_nhds.sub hzero
      have hy_cauchy : CauchySeq (y ∘ u) := by
        rw [Metric.cauchySeq_iff]
        intro η hη
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq
          (η / (M + 1)) (div_pos hη (by linarith))
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        calc dist (y (u m)) (y (u n)) ≤ M * dist (u m) (u n) := hy_lip (hu_mem m) (hu_mem n)
          _ ≤ (M + 1) * dist (u m) (u n) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ < (M + 1) * (η / (M + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
          _ = η := by field_simp
      obtain ⟨y_lim, hy_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
      have hx_lim : Tendsto (x ∘ u) atTop (𝓝 (x T_max)) :=
        (hx.continuousOn.continuousWithinAt ⟨hT_pos.le, hT_le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
            (Eventually.of_forall fun n ↦ ⟨(hu_mem n).1, (hu_mem n).2.le.trans hT_le⟩))
      have hdist_lim : dist y_lim (x T_max) ≤ r := by
        refine le_of_tendsto (hy_lim.dist hx_lim) (Eventually.of_forall fun n ↦ ?_)
        exact (h_bound_sol ((hu_mem n).2.le.trans hT_le)
          (hy_ico.restrict_Icc (hu_mem n).1 (hu_mem n).2) (u n) ⟨(hu_mem n).1, le_rfl⟩).2.le
      have hy_lim_mem : y_lim ∈ Ω := hthick_sub <| mem_thickening_iff.mpr
        ⟨x T_max, ⟨T_max, ⟨hT_pos.le, hT_le⟩, rfl⟩,
          hdist_lim.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ))⟩
      obtain ⟨r', hr', δ', hδ', hsub', hex'⟩ := exists_ball_localForwardODESol hΩ hv hy_lim_mem
      obtain ⟨N, hN_ball, hN_time⟩ := ((hy_lim.eventually (Metric.ball_mem_nhds y_lim hr')).and
        (hu_lim.eventually (Metric.ball_mem_nhds T_max (half_pos hδ')))).exists
      have hyu_ball : y (u N) ∈ closedBall y_lim r' := hN_ball.le
      obtain ⟨z, hz⟩ := hex' (y (u N)) hyu_ball
      have hmem : u N + δ' ∈ forwardExistenceSet v Ω y₀ := ⟨glueForward (u N) y z,
        (hy_ico.restrict_Icc (hu_mem N).1 (hu_mem N).2).glue (hz.mono_domain hsub')⟩
      rw [hS_eq] at hmem
      have h_abs : |u N - T_max| < δ' / 2 := by simpa only [Real.dist_eq] using hN_time
      linarith [(abs_lt.mp h_abs).1, hmem.2]
    refine ⟨y, hy_ico.restrict_Icc hx.nonneg hT_gt, fun t ht ↦ ?_⟩
    have h := h_bound_sol le_rfl (hy_ico.restrict_Icc hx.nonneg hT_gt) t ht
    exact ⟨h.1, h.2.trans_le (min_le_left _ _)⟩

end ContinuousDependence

/-! ## 4. Invariance of Tail Closures and ω-Limit Sets -/

section Invariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Forward invariance of tail closures (forward solution)**: if `U` is open, `v` is locally
Lipschitz on `U`, `x` is a global forward solution in `Ω ⊆ U`, `0 ≤ s`, and a global forward
solution `y` in `U` starts at `z ∈ closure (x '' Ici s)`, then `y t ∈ closure (x '' Ici s)` for
all `t ≥ 0`. -/
theorem isForwardInvariant_closure_tail_of_locallyLipschitzOn {v : E → E} {U Ω : Set E}
    {x₀ z : E} {x y : ℝ → E} {s : ℝ}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) (hΩU : Ω ⊆ U)
    (hx : IsGlobalForwardODESol v Ω x₀ x) (hs : 0 ≤ s)
    (hz : z ∈ closure (x '' Ici s)) (hy : IsGlobalForwardODESol v U z y) :
    ∀ t ≥ (0 : ℝ), y t ∈ closure (x '' Ici s) := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, _, hdep⟩ :=
    exists_delta_dist_le_exp_of_isLocalForwardODESol hU hv (hy.restrict_Icc ht) hε
  obtain ⟨w₀, ⟨τ, hτ, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hz δ hδ
  have hτ_nn : 0 ≤ τ := hs.trans hτ
  have hw_sol : IsLocalForwardODESol v U (x τ) t (fun u ↦ x (u + τ)) :=
    ((hx.shift hτ_nn).mono_domain hΩU).restrict_Icc ht
  have hdist : dist (x (t + τ)) (y t) < ε :=
    (hdep (x τ) (fun u ↦ x (u + τ)) hw_sol (by rwa [dist_comm]) t ⟨ht, le_rfl⟩).2
  exact ⟨x (t + τ), ⟨t + τ, (mem_Ici.mp hτ).trans (le_add_of_nonneg_left ht), rfl⟩,
    by rwa [dist_comm]⟩

/-- **Forward invariance of tail closures (two-sided global solution)**: if `x` is a global
two-sided solution in `Ω ⊆ U` (`U` open, `v` locally Lipschitz on `U`), then for every `s : ℝ`
(without sign restriction), `closure (x '' Ici s)` is forward-invariant under global forward
solutions in `U`. -/
theorem isForwardInvariant_closure_tail_of_isGlobalODESol {v : E → E} {U Ω : Set E}
    {x₀ z : E} {x y : ℝ → E} (s : ℝ)
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) (hΩU : Ω ⊆ U)
    (hx : IsGlobalODESol v Ω x₀ x)
    (hz : z ∈ closure (x '' Ici s)) (hy : IsGlobalForwardODESol v U z y) :
    ∀ t ≥ (0 : ℝ), y t ∈ closure (x '' Ici s) := by
  have hx_shift : IsGlobalForwardODESol v Ω (x s) (fun u ↦ x (u + s)) :=
    (hx.shift s).to_isGlobalForwardODESol
  have himg : x '' Ici s = (fun u ↦ x (u + s)) '' Ici 0 := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ - s, sub_nonneg.mpr hτ, by simp⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u + s, le_add_of_nonneg_left (mem_Ici.mp hu), rfl⟩
  rw [himg] at hz ⊢
  exact isForwardInvariant_closure_tail_of_locallyLipschitzOn hU hv hΩU hx_shift le_rfl hz hy

private lemma isLocalForwardODESol_timeReverse_shift {v : E → E} {U : Set E} {x₀ : E}
    {x : ℝ → E} (hx : IsGlobalForwardODESol v U x₀ x) {τ T : ℝ} (hT : 0 ≤ T) (hTτ : T ≤ τ) :
    IsLocalForwardODESol (-v) U (x τ) T (fun u ↦ x (τ - u)) := by
  have hτ_nn : 0 ≤ τ := hT.trans hTτ
  have h1 : IsLocalODESolIcc v U (τ - T) τ x :=
    (hx.restrict_Icc hτ_nn).to_isLocalODESolIcc.restrict_Icc (sub_nonneg.mpr hTτ)
      (sub_le_self τ hT) le_rfl
  have h2 := h1.timeReverse.to_isLocalForwardODESol_shift
  have hT_eq : -(τ - T) - -τ = T := by ring
  have hfn_eq : (fun u : ℝ ↦ x (-(u + -τ))) = fun u ↦ x (τ - u) := by
    funext u; congr 1; ring
  simpa only [neg_neg, hT_eq, hfn_eq] using h2

/-- **Two-sided invariance of the ω-limit set**: if `U` is open, `v` is locally Lipschitz on `U`,
`x` is a global forward solution in `U`, and `y` is a global two-sided solution in `U` starting at
`z ∈ ODE.omegaLimitSet x`, then `y t ∈ ODE.omegaLimitSet x` for all `t : ℝ`. -/
theorem isTwoSidedInvariant_omegaLimitSet_of_locallyLipschitzOn {v : E → E} {U : Set E}
    {x₀ z : E} {x y : ℝ → E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v)
    (hx : IsGlobalForwardODESol v U x₀ x)
    (hz : z ∈ omegaLimitSet x) (hy : IsGlobalODESol v U z y) :
    ∀ t : ℝ, y t ∈ omegaLimitSet x := by
  intro t
  rw [omegaLimitSet_eq_iInter_closure, mem_iInter]
  intro s
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases le_total 0 t with ht | ht
  · have hmem : z ∈ closure (x '' Ici (max s 0)) := by
      rw [omegaLimitSet_eq_iInter_closure, mem_iInter] at hz; exact hz _
    obtain ⟨δ, hδ, _, hdep⟩ := exists_delta_dist_le_exp_of_isLocalForwardODESol hU hv
      (hy.to_isGlobalForwardODESol.restrict_Icc ht) hε
    obtain ⟨w₀, ⟨τ, hτ, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    have hw_sol : IsLocalForwardODESol v U (x τ) t (fun u ↦ x (u + τ)) :=
      (hx.shift ((le_max_right s 0).trans hτ)).restrict_Icc ht
    have hdist := (hdep (x τ) (fun u ↦ x (u + τ)) hw_sol (by rwa [dist_comm]) t ⟨ht, le_rfl⟩).2
    exact ⟨x (t + τ), ⟨t + τ, ((le_max_left s 0).trans hτ).trans (le_add_of_nonneg_left ht), rfl⟩,
      by rwa [dist_comm]⟩
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hmem : z ∈ closure (x '' Ici (max s 0 + (-t))) := by
      rw [omegaLimitSet_eq_iInter_closure, mem_iInter] at hz; exact hz _
    obtain ⟨δ, hδ, _, hdep⟩ := exists_delta_dist_le_exp_of_isLocalForwardODESol hU hv.neg
      (hy.neg.to_isGlobalForwardODESol.restrict_Icc hnt) hε
    obtain ⟨w₀, ⟨τ, hτ, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    have hTτ : -t ≤ τ := le_trans (by linarith [le_max_right s 0]) hτ
    have hw_sol : IsLocalForwardODESol (-v) U (x τ) (-t) (fun u ↦ x (τ - u)) :=
      isLocalForwardODESol_timeReverse_shift hx hnt hTτ
    have hdist := (hdep (x τ) (fun u ↦ x (τ - u)) hw_sol (by rwa [dist_comm]) (-t)
      ⟨hnt, le_rfl⟩).2
    have hsub_ge : s ≤ τ - (-t) := by linarith [le_max_left s 0, mem_Ici.mp hτ]
    exact ⟨x (τ - (-t)), ⟨τ - (-t), hsub_ge, rfl⟩, by simpa only [neg_neg, dist_comm] using hdist⟩

/-- **Precompact-orbit ω-limit invariance in Banach spaces**: if `E` is a real Banach space, `U`
is open, `v` is locally Lipschitz on `U`, and `x` is a global forward solution in `U` whose forward
orbit closure `C := closure (x '' Ici 0)` is compact and contained in `U`, then
`ODE.omegaLimitSet x` is nonempty, compact, connected, contained in `C`, and every
`z ∈ ODE.omegaLimitSet x` admits a global two-sided solution staying in `ODE.omegaLimitSet x`. -/
theorem exists_isGlobalODESol_omegaLimitSet_of_isCompact_closure [CompleteSpace E]
    {v : E → E} {U : Set E} {x₀ : E} {x : ℝ → E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v)
    (hx : IsGlobalForwardODESol v U x₀ x)
    (hcomp : IsCompact (closure (x '' Ici 0))) (hsub : closure (x '' Ici 0) ⊆ U) :
    omegaLimitSet x ⊆ closure (x '' Ici 0) ∧
      (omegaLimitSet x).Nonempty ∧
      IsCompact (omegaLimitSet x) ∧
      IsConnected (omegaLimitSet x) ∧
      ∀ z ∈ omegaLimitSet x, ∃ y : ℝ → E, IsGlobalODESol v (omegaLimitSet x) z y := by
  let C : Set E := closure (x '' Ici 0)
  have hω_sub : omegaLimitSet x ⊆ C := (omegaLimitSet_eq_iInter_closure x).symm ▸ iInter_subset _ 0
  have hω_ne : (omegaLimitSet x).Nonempty := nonempty_omegaLimitSet_of_isCompact_closure hcomp
  have hω_comp : IsCompact (omegaLimitSet x) := isCompact_omegaLimitSet_of_isCompact_closure hcomp
  have hω_conn : IsConnected (omegaLimitSet x) :=
    isConnected_omegaLimitSet_of_isCompact_closure hx.continuousOn hcomp
  refine ⟨hω_sub, hω_ne, hω_comp, hω_conn, fun z hz ↦ ?_⟩
  have hzC : z ∈ C := hω_sub hz
  have htrap_fwd : ∀ T ≥ (0 : ℝ), ∀ y : ℝ → E, IsLocalForwardODESol v U z T y →
      ∀ t ∈ Icc 0 T, y t ∈ C := fun T _ y hy t ht ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, _, hdep⟩ := exists_delta_dist_le_exp_of_isLocalForwardODESol hU hv hy hε
    obtain ⟨w₀, ⟨τ, hτ, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hzC δ hδ
    have hw_sol : IsLocalForwardODESol v U (x τ) T (fun u ↦ x (u + τ)) :=
      (hx.shift hτ).restrict_Icc hy.nonneg
    have hdist := (hdep (x τ) (fun u ↦ x (u + τ)) hw_sol (by rwa [dist_comm]) t ht).2
    exact ⟨x (t + τ), ⟨t + τ, add_nonneg ht.1 hτ, rfl⟩, by rwa [dist_comm]⟩
  have htrap_bwd : ∀ T ≥ (0 : ℝ), ∀ y : ℝ → E, IsLocalForwardODESol (-v) U z T y →
      ∀ t ∈ Icc 0 T, y t ∈ C := fun T hT y hy t ht ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, _, hdep⟩ :=
      exists_delta_dist_le_exp_of_isLocalForwardODESol hU hv.neg hy hε
    have hzT : z ∈ closure (x '' Ici T) := by
      rw [omegaLimitSet_eq_iInter_closure, mem_iInter] at hz; exact hz T
    obtain ⟨w₀, ⟨τ, hτ, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hzT δ hδ
    have hw_sol : IsLocalForwardODESol (-v) U (x τ) T (fun u ↦ x (τ - u)) :=
      isLocalForwardODESol_timeReverse_shift hx hT hτ
    have hdist := (hdep (x τ) (fun u ↦ x (τ - u)) hw_sol (by rwa [dist_comm]) t ht).2
    exact ⟨x (τ - t), ⟨τ - t, sub_nonneg.mpr (ht.2.trans hτ), rfl⟩, by rwa [dist_comm]⟩
  obtain ⟨y_fwd, hy_fwd, _⟩ :=
    exists_globalForwardODESol_of_compact_trap hU hv hcomp hsub hzC htrap_fwd
  obtain ⟨y_bwd, hy_bwd, _⟩ :=
    exists_globalForwardODESol_of_compact_trap hU hv.neg hcomp hsub hzC htrap_bwd
  let y : ℝ → E := fun t ↦ if 0 ≤ t then y_fwd t else y_bwd (-t)
  have hy_eq_fwd : EqOn y y_fwd (Ici 0) := fun _ ht ↦ ite_eq_left ht
  have hy_eq_bwd : EqOn y (fun s ↦ y_bwd (-s)) (Iic 0) := fun t ht ↦ by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact ite_eq_right (not_le_of_gt hlt)
    · simp only [y, le_rfl, ↓reduceIte, neg_zero, hy_fwd.apply_zero, hy_bwd.apply_zero]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (v (y t)) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hnb : Iio (0 : ℝ) ∈ 𝓝 t := Iio_mem_nhds hlt
      have hd_bwd : HasDerivAt (fun s ↦ y_bwd (-s)) (v (y_bwd (-t))) t := by
        have h1 := (hy_bwd.hasDerivAt (neg_pos.mpr hlt)).scomp t (hasDerivAt_neg t)
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply, neg_neg] using h1
      have hev : (fun s ↦ y_bwd (-s)) =ᶠ[𝓝 t] y :=
        mem_of_superset hnb fun s hs ↦ (hy_eq_bwd (le_of_lt hs)).symm
      rw [hy_eq_bwd hlt.le]
      exact hd_bwd.congr_of_eventuallyEq hev.symm
    · have hright : HasDerivWithinAt y (v (y 0)) (Ici 0) 0 := by
        rw [hy_eq_fwd le_rfl]
        exact (hy_fwd.hasDerivWithinAt le_rfl).congr hy_eq_fwd (hy_eq_fwd le_rfl)
      have hleft : HasDerivWithinAt y (v (y 0)) (Iic 0) 0 := by
        have hmaps : MapsTo (fun s : ℝ ↦ -s) (Iic 0) (Ici 0) := fun _ hs ↦ neg_nonneg.mpr hs
        have h0 : HasDerivWithinAt y_bwd ((-v) (y_bwd (-0))) (Ici 0) (-0) := by
          simpa only [neg_zero] using hy_bwd.hasDerivWithinAt le_rfl
        have hd_bwd0 : HasDerivWithinAt (fun s ↦ y_bwd (-s))
            (v ((fun s ↦ y_bwd (-s)) 0)) (Iic 0) 0 := by
          have h1 := h0.scomp 0 (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmaps
          simpa only [Function.comp_def, neg_zero, neg_one_smul, Pi.neg_apply, neg_neg] using h1
        have hy0 : y 0 = (fun s ↦ y_bwd (-s)) 0 := hy_eq_bwd le_rfl
        rw [hy0]
        exact hd_bwd0.congr hy_eq_bwd hy0
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have hnb : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hgt
      have hd_fwd : HasDerivAt y_fwd (v (y_fwd t)) t := hy_fwd.hasDerivAt hgt
      have hev : y_fwd =ᶠ[𝓝 t] y := mem_of_superset hnb fun s hs ↦ (hy_eq_fwd (le_of_lt hs)).symm
      rw [hy_eq_fwd hgt.le]
      exact hd_fwd.congr_of_eventuallyEq hev.symm
  have hy_glob : IsGlobalODESol v U z y := ⟨by simp [y, hy_fwd.apply_zero], fun t ↦ by
    by_cases ht : 0 ≤ t
    · rw [hy_eq_fwd ht]; exact hy_fwd.mem_domain ht
    · rw [hy_eq_bwd (not_le.mp ht).le]; exact hy_bwd.mem_domain (neg_nonneg.mpr (not_le.mp ht).le),
    hy_deriv⟩
  exact ⟨y, hy_glob.apply_zero,
    isTwoSidedInvariant_omegaLimitSet_of_locallyLipschitzOn hU hv hx hz hy_glob, hy_glob.2.2⟩

/-- **Compact-trap ω-limit invariance in Banach spaces**: if `E` is a real Banach space, `U` is
open, `v` is locally Lipschitz on `U`, `K ⊆ U` is compact, and `x` is a global forward solution in
`K`, then `ODE.omegaLimitSet x` is a nonempty compact subset of `K` and every
`z ∈ ODE.omegaLimitSet x` admits a global two-sided solution staying in `ODE.omegaLimitSet x`. -/
theorem exists_isGlobalODESol_omegaLimitSet_of_isCompact [CompleteSpace E]
    {v : E → E} {U K : Set E} {x₀ : E} {x : ℝ → E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v)
    (hK : IsCompact K) (hKU : K ⊆ U) (hx : IsGlobalForwardODESol v K x₀ x) :
    omegaLimitSet x ⊆ K ∧
      (omegaLimitSet x).Nonempty ∧
      IsCompact (omegaLimitSet x) ∧
      ∀ z ∈ omegaLimitSet x, ∃ y : ℝ → E, IsGlobalODESol v (omegaLimitSet x) z y := by
  have hsub_K : closure (x '' Ici 0) ⊆ K :=
    closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hx.mem_domain ht) hK.isClosed
  have hcomp : IsCompact (closure (x '' Ici 0)) := hK.of_isClosed_subset isClosed_closure hsub_K
  obtain ⟨hωC, hω_ne, hω_comp, _, hex⟩ := exists_isGlobalODESol_omegaLimitSet_of_isCompact_closure
    hU hv (hx.mono_domain hKU) hcomp (hsub_K.trans hKU)
  exact ⟨hωC.trans hsub_K, hω_ne, hω_comp, hex⟩

end Invariance

/-! ## 5. Active and Sharpness Witnesses -/

section Witnesses

/-- **Active exponential flow witness**: `t ↦ x₀ * Real.exp (-t)` is a global two-sided solution
of $\dot{x} = -x$ on `ℝ`. -/
theorem isGlobalODESol_neg_id (x₀ : ℝ) :
    IsGlobalODESol (fun z : ℝ ↦ -z) univ x₀ (fun t ↦ x₀ * Real.exp (-t)) := by
  refine ⟨by simp, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (-s)) (x₀ * (Real.exp (-t) * (-1))) t :=
    ((hasDerivAt_id' t).neg.exp).const_mul x₀
  exact h1.congr_deriv (by ring)

/-- **Active exponential uniqueness and ω-limit invariance witness**: for `v(z) = -z` on `ℝ`, any
global two-sided solution starting at `x₀` equals `t ↦ x₀ * Real.exp (-t)` everywhere on `ℝ`, and
its ω-limit set `{0}` carries the equilibrium solution `t ↦ 0`. -/
theorem neg_id_uniqueness_and_omegaLimit_witness (x₀ : ℝ) :
    (∀ y : ℝ → ℝ, IsGlobalODESol (fun z : ℝ ↦ -z) univ x₀ y →
      EqOn y (fun t ↦ x₀ * Real.exp (-t)) univ) ∧
    omegaLimitSet (fun t ↦ x₀ * Real.exp (-t)) = {0} ∧
    IsGlobalODESol (fun z : ℝ ↦ -z) {0} 0 (fun _ ↦ 0) := by
  have hv : LocallyLipschitzOn univ (fun z : ℝ ↦ -z) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simp [Real.dist_eq]).locallyLipschitz.locallyLipschitzOn
  have hlim : Tendsto (fun t : ℝ ↦ x₀ * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul x₀
  refine ⟨fun y hy ↦ eqOn_univ_of_locallyLipschitzOn hv hy (isGlobalODESol_neg_id x₀),
    omegaLimitSet_eq_singleton_of_tendsto hlim,
    ⟨rfl, fun _ ↦ mem_singleton _, fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩⟩

/-- **Active periodic orbit witness on `EuclideanSpace ℝ (Fin 2)`**: the planar rotation curve
`t ↦ (cos t, sin t)` is a global two-sided solution of `v(x, y) = (-y, x)` starting at `(1, 0)`. -/
theorem isGlobalODESol_planarRotation :
    IsGlobalODESol (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (![-z 1, z 0])) univ
      (WithLp.toLp 2 (![1, 0]))
      (fun t ↦ WithLp.toLp 2 (![Real.cos t, Real.sin t])) := by
  refine ⟨by ext i; fin_cases i <;> simp, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
  have hf : HasDerivAt (fun s : ℝ ↦ (![Real.cos s, Real.sin s] : Fin 2 → ℝ))
      ![-Real.sin t, Real.cos t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
  have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hf
  refine hcomp.congr_deriv ?_
  ext i
  fin_cases i <;> simp

/-- **Minimal period and ω-limit orbit witness on `EuclideanSpace ℝ (Fin 2)`**: the planar
rotation vector field `v(x, y) = (-y, x)` is globally `1`-Lipschitz, its global solution
`γ t = (cos t, sin t)` satisfies `v (γ 0) ≠ 0`, fails forward injectivity, has minimal positive
period `2π`, and has ω-limit set equal to the entire periodic orbit `γ '' [0, 2π]`. -/
theorem planarRotation_minimalPeriod_witness :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 (![-z 1, z 0])
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 (![Real.cos t, Real.sin t])
    LocallyLipschitzOn univ v ∧
      IsGlobalForwardODESol v univ (WithLp.toLp 2 (![1, 0])) γ ∧
      v (WithLp.toLp 2 (![1, 0])) ≠ 0 ∧
      ¬ InjOn γ (Ici 0) ∧
      (∀ t : ℝ, γ (t + 2 * Real.pi) = γ t) ∧
      (∀ s ∈ Ioo 0 (2 * Real.pi), γ s ≠ γ 0) ∧
      InjOn γ (Ico 0 (2 * Real.pi)) ∧
      omegaLimitSet γ = γ '' Icc 0 (2 * Real.pi) := by
  intro v γ
  have hv_lip : LocallyLipschitzOn univ v := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).locallyLipschitz.locallyLipschitzOn
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, EuclideanSpace.norm_eq]
    refine le_of_eq (congrArg Real.sqrt ?_)
    simp only [Fin.sum_univ_two, PiLp.sub_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hγ_glob : IsGlobalODESol v univ (WithLp.toLp 2 (![1, 0])) γ := isGlobalODESol_planarRotation
  have hv0 : v (WithLp.toLp 2 (![1, 0])) ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simp [v] at h1
  have hper : ∀ t : ℝ, γ (t + 2 * Real.pi) = γ t := fun t ↦ by
    ext i; fin_cases i <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hnot_inj : ¬ InjOn γ (Ici 0) := fun hinj ↦ by
    have heq := hinj (le_rfl : (0 : ℝ) ∈ Ici 0)
      (mul_nonneg zero_le_two Real.pi_pos.le : 2 * Real.pi ∈ Ici 0) (by simpa using (hper 0).symm)
    linarith [Real.pi_pos]
  have hmin : ∀ s ∈ Ioo 0 (2 * Real.pi), γ s ≠ γ 0 := fun s hs hgs ↦ by
    have hcos : Real.cos s = 1 := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hgs
      simpa [γ] using h0
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff s).mp hcos
    have hpi : 0 < (k : ℝ) ∧ (k : ℝ) < 1 := by
      constructor
      · by_contra hle
        have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by positivity)
        linarith [hs.1]
      · by_contra hge
        have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) :=
          le_mul_of_one_le_left (by positivity) (not_lt.mp hge)
        linarith [hs.2]
    have hk_int : (0 : ℤ) < k ∧ k < 1 := by exact_mod_cast hpi
    omega
  have hinj_ico : InjOn γ (Ico 0 (2 * Real.pi)) := fun s₁ hs₁ s₂ hs₂ hgs ↦ by
    by_contra hs_ne
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hp := hγ_glob.to_isGlobalForwardODESol.periodic_of_apply_eq hv_lip hs₁.1 hlt hgs 0 le_rfl
      rw [zero_add] at hp
      exact hmin (s₂ - s₁) ⟨sub_pos.mpr hlt, by linarith [hs₁.1, hs₂.2]⟩ hp
    · have hp := hγ_glob.to_isGlobalForwardODESol.periodic_of_apply_eq hv_lip hs₂.1 hgt hgs.symm 0
        le_rfl
      rw [zero_add] at hp
      exact hmin (s₁ - s₂) ⟨sub_pos.mpr hgt, by linarith [hs₂.1, hs₁.2]⟩ hp
  have hω_eq : omegaLimitSet γ = γ '' Icc 0 (2 * Real.pi) := by
    have hK_comp : IsCompact (γ '' Icc 0 (2 * Real.pi)) :=
      isCompact_Icc.image_of_continuousOn hγ_glob.continuous.continuousOn
    ext z
    refine ⟨fun hz ↦ ?_, fun ⟨s, hs, hzs⟩ ↦ ?_⟩
    · rw [omegaLimitSet_eq_iInter_closure, mem_iInter] at hz
      have hsub : γ '' Ici 0 ⊆ γ '' Icc 0 (2 * Real.pi) := by
        rintro _ ⟨t, ht, rfl⟩
        have hfr : Int.fract (t / (2 * Real.pi)) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
          ⟨mul_nonneg (Int.fract_nonneg _) (by positivity),
            mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le⟩
        refine ⟨Int.fract (t / (2 * Real.pi)) * (2 * Real.pi), hfr, ?_⟩
        have hfl_nn : 0 ≤ ⌊t / (2 * Real.pi)⌋ :=
          Int.floor_nonneg.mpr (div_nonneg ht (by positivity))
        let n : ℕ := ⌊t / (2 * Real.pi)⌋.toNat
        have hn : (n : ℝ) = (⌊t / (2 * Real.pi)⌋ : ℝ) := by
          rw [← Int.cast_natCast n, Int.toNat_of_nonneg hfl_nn]
        have hdecomp : Int.fract (t / (2 * Real.pi)) * (2 * Real.pi) +
            (n : ℝ) * (2 * Real.pi) = t := by
          rw [hn, Int.fract, sub_mul, div_mul_cancel₀ _ (by positivity), sub_add_cancel]
        have heq := eq_add_nat_mul_of_periodic_Ici (by positivity) (fun u _ ↦ hper u) n
          (Int.fract (t / (2 * Real.pi)) * (2 * Real.pi))
          (mul_nonneg (Int.fract_nonneg _) (by positivity))
        conv_rhs => rw [← hdecomp]
        exact heq.symm
      exact hK_comp.isClosed.closure_subset (closure_mono hsub (hz 0))
    · rw [← hzs, mem_omegaLimitSet_iff_exists_seq]
      refine ⟨fun k : ℕ ↦ s + (k : ℝ) * (2 * Real.pi),
        tendsto_atTop_add_const_left atTop s
          (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)), ?_⟩
      have hconst : (γ ∘ fun k : ℕ ↦ s + (k : ℝ) * (2 * Real.pi)) = fun _ ↦ γ s := by
        funext k
        exact eq_add_nat_mul_of_periodic_Ici (by positivity) (fun u _ ↦ hper u) k s hs.1
      rw [hconst]
      exact tendsto_const_nhds
  exact ⟨hv_lip, hγ_glob.to_isGlobalForwardODESol, hv0, hnot_inj, hper, hmin, hinj_ico, hω_eq⟩

/-- **Peano non-uniqueness sharpness witness**: for the non-locally-Lipschitz continuous vector
field `v(z) = 3 * |z| ^ (2 / 3)` on `ℝ`, both `t ↦ 0` and `t ↦ t ^ 3` are global two-sided
solutions starting at `0`, failing uniqueness both forward (`t = 1`) and backward (`t = -1`). -/
theorem peano_rpow_nonuniqueness_witness :
    let v : ℝ → ℝ := fun z ↦ 3 * |z| ^ (2 / 3 : ℝ)
    ¬ LocallyLipschitzOn univ v ∧
      IsGlobalODESol v univ 0 (fun _ ↦ 0) ∧
      IsGlobalODESol v univ 0 (fun t ↦ t ^ 3) ∧
      (0 : ℝ) ≠ (1 : ℝ) ^ 3 ∧
      (0 : ℝ) ≠ (-1 : ℝ) ^ 3 := by
  intro v
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro hv
    obtain ⟨K, s, hs, hL⟩ := hv (mem_univ (0 : ℝ))
    rw [nhdsWithin_univ] at hs
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
    let z : ℝ := min (r / 2) ((3 / ((K : ℝ) + 1)) ^ 3)
    have hz_pos : 0 < z := lt_min (half_pos hr) (pow_pos (div_pos (by norm_num) (by positivity)) 3)
    have hz_mem : z ∈ s := hr_sub (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr))
    have h0_mem : (0 : ℝ) ∈ s := hr_sub (mem_ball_self hr)
    have hdist : dist (v z) (v 0) ≤ (K : ℝ) * dist z 0 := hL.dist_le_mul z hz_mem 0 h0_mem
    have hv0 : v 0 = 0 := by simp [v]
    have hvz_nn : 0 ≤ v z := by dsimp [v]; positivity
    rw [hv0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hvz_nn,
      abs_of_pos hz_pos] at hdist
    have hzr : z = (z ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast (z ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hz_pos.le]
      norm_num
    have hzp23 : |z| ^ (2 / 3 : ℝ) = (z ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [abs_of_pos hz_pos, ← Real.rpow_natCast (z ^ (1 / 3 : ℝ)) 2,
        ← Real.rpow_mul hz_pos.le]
      norm_num
    have h_ineq : 3 * (z ^ (1 / 3 : ℝ)) ^ 2 ≤ (K : ℝ) * (z ^ (1 / 3 : ℝ)) ^ 3 := by
      calc 3 * (z ^ (1 / 3 : ℝ)) ^ 2 = v z := by dsimp [v]; rw [hzp23]
        _ ≤ (K : ℝ) * z := hdist
        _ = (K : ℝ) * (z ^ (1 / 3 : ℝ)) ^ 3 := by rw [← hzr]
    have hcube : z ^ (1 / 3 : ℝ) ≤ 3 / ((K : ℝ) + 1) := by
      have hle : z ≤ (3 / ((K : ℝ) + 1)) ^ 3 := min_le_right _ _
      have h1 : (z ^ (1 / 3 : ℝ)) ^ 3 ≤ (3 / ((K : ℝ) + 1)) ^ 3 := by rwa [← hzr]
      exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hz_pos.le _)
        (div_nonneg (by norm_num) (by positivity)) (by norm_num)).mp h1
    have hz13_pos : 0 < z ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hz_pos _
    have h3 : 3 ≤ (K : ℝ) * z ^ (1 / 3 : ℝ) := by nlinarith [sq_pos_of_pos hz13_pos]
    have hK_lt : (K : ℝ) * (3 / ((K : ℝ) + 1)) < 3 := by
      have hK1 : 0 < (K : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hK1]
      linarith
    have h_mul : (K : ℝ) * z ^ (1 / 3 : ℝ) ≤ (K : ℝ) * (3 / ((K : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hcube K.coe_nonneg
    linarith
  · refine ⟨rfl, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
    simpa [v] using hasDerivAt_const t (0 : ℝ)
  · refine ⟨by norm_num, fun _ ↦ mem_univ _, fun t ↦ ?_⟩
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    refine hpow.congr_deriv ?_
    dsimp [v]
    congr 1
    rw [abs_pow, ← Real.rpow_natCast |t| 3, ← Real.rpow_mul (abs_nonneg t)]
    norm_num

end Witnesses

end ODE
