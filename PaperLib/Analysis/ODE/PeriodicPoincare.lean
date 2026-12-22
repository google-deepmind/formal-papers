module

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Nonautonomous Periodic ODEs, Poincaré Return Maps, and Closed-Ball Orbits

This module develops periodic-orbit existence theory for nonautonomous ordinary differential
equations `x'(t) = f(t, x(t))` in real Banach, finite-dimensional, and inner product spaces via
Poincaré return maps, Brouwer's fixed-point theorem, and radial projection retractions:

1. **Nonautonomous and periodic ODE solutions**: we define `ODE.IsNonautODESolOn` (differentiable
   solutions within a time set `S`) and `ODE.IsNonautPeriodicODESol` (globally differentiable
   `ω`-periodic solutions on `ℝ`), establish `C¹` regularity under joint continuity of `f`, and
   prove the periodic gluing theorem `ODE.exists_isNonautPeriodicODESol_of_eq_endpoint` extending
   any closed-interval solution with matching endpoints `x(t₀ + ω) = x(t₀)` to a globally
   differentiable `ω`-periodic solution.
2. **Lipschitz Poincaré return map and Brouwer periodic-orbit theorem**: using global existence
   and uniqueness on compact intervals (`ODE.existsUnique_sol_on_Icc_of_lipschitz`) and perturbed
   Grönwall stability (`ODE.norm_sol_sub_le_of_perturbed`), we construct the period-`ω` return map
   `ODE.poincareReturnMap`, prove its exponential Lipschitz bound
   `ODE.lipschitzWith_poincareReturnMap` and continuity `ODE.continuous_poincareReturnMap`, and
   combine it with Brouwer's fixed-point theorem
   (`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`) to prove
   `ODE.exists_isNonautPeriodicODESol_of_compactConvex` for forward-invariant nonempty compact
   convex sets in finite-dimensional real normed spaces.
3. **Radial projection retraction and inward-pointing closed-ball periodic orbits**: on real
   normed and inner product spaces, we define the radial projection `ODE.radialProj` onto
   `Metric.closedBall c R`, prove its variational inequality and `1`-Lipschitz property
   `ODE.lipschitzWith_one_radialProj`, and prove
   `ODE.exists_isNonautPeriodicODESol_closedBall_of_inner_nonpos`: every `ω`-periodic locally
   continuous and spatially Lipschitz vector field on `closedBall c R` pointing inward on the
   boundary sphere (`⟪x - c, f t x⟫_ℝ ≤ 0` for `‖x - c‖ = R`) admits an `ω`-periodic solution
   staying in `closedBall c R`.
4. **Non-vacuity and sharpness witnesses**: on `EuclideanSpace ℝ (Fin 2)`, we exhibit a forced
   damped oscillator admitting a `2π`-periodic orbit in `closedBall 0 2`
   (`ODE.exists_isNonautPeriodicODESol_forcedDampedOscillator`) and a constant drift field
   admitting no `ω`-periodic solution for any `0 < ω`
   (`ODE.not_exists_isNonautPeriodicODESol_constDrift`).

## Main declarations

- `ODE.IsNonautODESolOn`, `ODE.IsNonautPeriodicODESol`: solution predicates for nonautonomous ODEs
  on a time set and globally periodic nonautonomous ODEs, with `ODE.isNonautODESolOn_iff`,
  `ODE.isNonautPeriodicODESol_iff`, and `ODE.IsNonautPeriodicODESol.contDiff_one`.
- `ODE.exists_isNonautPeriodicODESol_of_eq_endpoint`: periodic gluing of a closed-interval
  solution with matching endpoints `x (t₀ + ω) = x t₀` into a global `ω`-periodic ODE solution.
- `ODE.poincareReturnMap`, `ODE.poincareReturnMap_spec`, `ODE.lipschitzWith_poincareReturnMap`,
  `ODE.continuous_poincareReturnMap`: period-`ω` Poincaré return map for uniformly Lipschitz
  nonautonomous ODEs on Banach spaces.
- `ODE.exists_isNonautPeriodicODESol_of_compactConvex`: Brouwer fixed-point existence of an
  `ω`-periodic orbit inside any forward-invariant nonempty compact convex set.
- `ODE.radialProj`, `ODE.radialProj_eq_self`, `ODE.radialProj_mem_closedBall`,
  `ODE.norm_radialProj_sub_eq`, `ODE.lipschitzWith_one_radialProj`: `1`-Lipschitz radial
  projection retraction onto a closed ball in a real inner product space.
- `ODE.exists_isNonautPeriodicODESol_closedBall_of_inner_nonpos`: existence of an `ω`-periodic
  orbit in `closedBall c R` under the boundary inward-pointing inner-product condition.
- `ODE.exists_isNonautPeriodicODESol_forcedDampedOscillator`,
  `ODE.not_exists_isNonautPeriodicODESol_constDrift`: active and sharpness witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal InnerProductSpace

namespace ODE

/-! ## Nonautonomous ODE Solutions and Periodic Gluing -/

section NonautPeriodicPredicates

private lemma floor_sub_div_eq_of_mem_Ico {t₀ ω t : ℝ} (hω : 0 < ω) {k : ℤ}
    (ht : t ∈ Ico (t₀ + (k : ℝ) * ω) (t₀ + ((k : ℝ) + 1) * ω)) :
    ⌊(t - t₀) / ω⌋ = k := by
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hω).mpr (by linarith [ht.1]), (div_lt_iff₀ hω).mpr (by linarith [ht.2])⟩

private lemma periodic_shift_f {α : Type*} {f : ℝ → α → α} {ω : ℝ}
    (hf_per : ∀ t y, f (t + ω) y = f t y) (t : ℝ) (k : ℤ) (y : α) :
    f (t + (k : ℝ) * ω) y = f t y :=
  Function.Periodic.int_mul (f := fun s ↦ f s y) (fun s ↦ hf_per s y) k t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **nonautonomous ODE solution** of `x'(t) = f t (x t)` on a set
`S : Set ℝ` if `HasDerivWithinAt x (f t (x t)) S t` holds for every `t ∈ S`. -/
def IsNonautODESolOn (f : ℝ → E → E) (x : ℝ → E) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt x (f t (x t)) S t

/-- Defining equality for `ODE.IsNonautODESolOn`. -/
theorem isNonautODESolOn_def (f : ℝ → E → E) (x : ℝ → E) (S : Set ℝ) :
    IsNonautODESolOn f x S = ∀ t ∈ S, HasDerivWithinAt x (f t (x t)) S t := rfl

@[simp, grind =]
theorem isNonautODESolOn_iff {f : ℝ → E → E} {x : ℝ → E} {S : Set ℝ} :
    IsNonautODESolOn f x S ↔ ∀ t ∈ S, HasDerivWithinAt x (f t (x t)) S t := Iff.rfl

/-- Every solution of `ODE.IsNonautODESolOn f x S` is continuous on `S`. -/
theorem IsNonautODESolOn.continuousOn {f : ℝ → E → E} {x : ℝ → E} {S : Set ℝ}
    (hx : IsNonautODESolOn f x S) : ContinuousOn x S :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- Restricting a solution `ODE.IsNonautODESolOn f x S` to a subset `T ⊆ S`. -/
theorem IsNonautODESolOn.mono {f : ℝ → E → E} {x : ℝ → E} {S T : Set ℝ}
    (hx : IsNonautODESolOn f x S) (hTS : T ⊆ S) : IsNonautODESolOn f x T :=
  fun t ht ↦ (hx t (hTS ht)).mono hTS

/-- At any interior point of `S`, a solution `ODE.IsNonautODESolOn f x S` has a full derivative
`HasDerivAt x (f t (x t)) t`. -/
theorem IsNonautODESolOn.hasDerivAt_of_mem_interior {f : ℝ → E → E} {x : ℝ → E} {S : Set ℝ}
    (hx : IsNonautODESolOn f x S) {t : ℝ} (ht : t ∈ interior S) :
    HasDerivAt x (f t (x t)) t :=
  (hx t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

/-- A curve `x : ℝ → E` is a **global `ω`-periodic nonautonomous ODE solution** of
`x'(t) = f t (x t)` if `x` is `ω`-periodic and satisfies `HasDerivAt x (f t (x t)) t` for every
`t : ℝ`. -/
def IsNonautPeriodicODESol (ω : ℝ) (f : ℝ → E → E) (x : ℝ → E) : Prop :=
  Function.Periodic x ω ∧ ∀ t : ℝ, HasDerivAt x (f t (x t)) t

/-- Defining equality for `ODE.IsNonautPeriodicODESol`. -/
theorem isNonautPeriodicODESol_def (ω : ℝ) (f : ℝ → E → E) (x : ℝ → E) :
    IsNonautPeriodicODESol ω f x =
      (Function.Periodic x ω ∧ ∀ t : ℝ, HasDerivAt x (f t (x t)) t) := rfl

@[simp, grind =]
theorem isNonautPeriodicODESol_iff {ω : ℝ} {f : ℝ → E → E} {x : ℝ → E} :
    IsNonautPeriodicODESol ω f x ↔
      Function.Periodic x ω ∧ ∀ t : ℝ, HasDerivAt x (f t (x t)) t := Iff.rfl

/-- Every global periodic ODE solution is continuous on `ℝ`. -/
theorem IsNonautPeriodicODESol.continuous {ω : ℝ} {f : ℝ → E → E} {x : ℝ → E}
    (hx : IsNonautPeriodicODESol ω f x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ (hx.2 t).continuousAt

/-- Every global periodic ODE solution restricts to an `ODE.IsNonautODESolOn` solution on any
set `S : Set ℝ`. -/
theorem IsNonautPeriodicODESol.isNonautODESolOn {ω : ℝ} {f : ℝ → E → E} {x : ℝ → E}
    (hx : IsNonautPeriodicODESol ω f x) (S : Set ℝ) : IsNonautODESolOn f x S :=
  fun t _ ↦ (hx.2 t).hasDerivWithinAt

/-- Every global periodic ODE solution of a vector field `f` jointly continuous on `univ ×ˢ K`
and staying in `K` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem IsNonautPeriodicODESol.contDiff_one_of_continuousOn {ω : ℝ} {f : ℝ → E → E} {x : ℝ → E}
    {K : Set E} (hx : IsNonautPeriodicODESol ω f x)
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ K)) (hxK : ∀ t, x t ∈ K) :
    ContDiff ℝ 1 x := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hx.2 t).differentiableAt, ?_⟩
  have hderiv : deriv x = fun t ↦ Function.uncurry f (t, x t) :=
    funext fun t ↦ (hx.2 t).deriv
  rw [hderiv]
  exact hf.comp_continuous (continuous_id.prodMk hx.continuous) fun t ↦ ⟨mem_univ t, hxK t⟩

/-- Every global periodic ODE solution of a jointly continuous vector field `f` is continuously
differentiable (`ContDiff ℝ 1`). -/
theorem IsNonautPeriodicODESol.contDiff_one {ω : ℝ} {f : ℝ → E → E} {x : ℝ → E}
    (hx : IsNonautPeriodicODESol ω f x) (hf : Continuous (Function.uncurry f)) :
    ContDiff ℝ 1 x :=
  hx.contDiff_one_of_continuousOn hf.continuousOn fun _ ↦ mem_univ _

/-- **Periodic gluing theorem**: if `0 < ω`, `f` is `ω`-periodic in time, and `x` solves
`x'(t) = f t (x t)` on `Icc t₀ (t₀ + ω)` while staying in `K` with matching endpoints
`x (t₀ + ω) = x t₀`, then `x` extends to a global `ω`-periodic solution `y` of
`ODE.IsNonautPeriodicODESol ω f y` agreeing with `x` on `Icc t₀ (t₀ + ω)` and staying in `K`. -/
theorem exists_isNonautPeriodicODESol_of_eq_endpoint {f : ℝ → E → E} {x : ℝ → E} {K : Set E}
    {t₀ ω : ℝ} (hω : 0 < ω) (hf_per : ∀ t y, f (t + ω) y = f t y)
    (hx_mem : ∀ t ∈ Icc t₀ (t₀ + ω), x t ∈ K) (hx_sol : IsNonautODESolOn f x (Icc t₀ (t₀ + ω)))
    (hx_eq : x (t₀ + ω) = x t₀) :
    ∃ y : ℝ → E,
      IsNonautPeriodicODESol ω f y ∧ EqOn y x (Icc t₀ (t₀ + ω)) ∧ ∀ t, y t ∈ K := by
  let y : ℝ → E := fun t ↦ x (t - (⌊(t - t₀) / ω⌋ : ℝ) * ω)
  have hy_shift (k : ℤ) {s : ℝ} (hs : s ∈ Ico (t₀ + (k : ℝ) * ω) (t₀ + ((k : ℝ) + 1) * ω)) :
      y s = x (s - (k : ℝ) * ω) := by
    dsimp only [y]
    rw [floor_sub_div_eq_of_mem_Ico hω hs]
  have hy_shift_Icc (k : ℤ) {s : ℝ} (hs : s ∈ Icc (t₀ + (k : ℝ) * ω) (t₀ + ((k : ℝ) + 1) * ω)) :
      y s = x (s - (k : ℝ) * ω) := by
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hk1 : t₀ + ((k : ℝ) + 1) * ω = t₀ + ((k + 1 : ℤ) : ℝ) * ω := by push_cast; ring
      have hmem : t₀ + ((k : ℝ) + 1) * ω ∈
          Ico (t₀ + ((k + 1 : ℤ) : ℝ) * ω) (t₀ + (((k + 1 : ℤ) : ℝ) + 1) * ω) :=
        ⟨hk1.ge, by rw [hk1]; linarith⟩
      rw [hy_shift (k + 1) hmem]
      have h1 : t₀ + ((k : ℝ) + 1) * ω - ((k + 1 : ℤ) : ℝ) * ω = t₀ := by push_cast; ring
      have h2 : t₀ + ((k : ℝ) + 1) * ω - (k : ℝ) * ω = t₀ + ω := by ring
      rw [h1, h2, hx_eq]
    · exact hy_shift k ⟨hs.1, hlt⟩
  have hy_per : Function.Periodic y ω := fun t ↦ by
    dsimp only [y]
    have hdiv : (t + ω - t₀) / ω = (t - t₀) / ω + 1 := by field_simp [hω.ne']; ring
    rw [hdiv, Int.floor_add_one]
    push_cast
    congr 1
    ring
  have hy_eqOn : EqOn y x (Icc t₀ (t₀ + ω)) := fun t ht ↦ by
    have h0 : t ∈ Icc (t₀ + ((0 : ℤ) : ℝ) * ω) (t₀ + (((0 : ℤ) : ℝ) + 1) * ω) := by
      simpa using ht
    simpa using hy_shift_Icc 0 h0
  have hy_mem : ∀ t, y t ∈ K := fun t ↦ by
    dsimp only [y]
    apply hx_mem
    have hfl := Int.floor_le ((t - t₀) / ω)
    have hlt := Int.lt_floor_add_one ((t - t₀) / ω)
    rw [le_div_iff₀ hω] at hfl
    rw [div_lt_iff₀ hω] at hlt
    exact ⟨by linarith, by linarith⟩
  have hy_dIcc (m : ℤ) {t : ℝ}
      (ht : t ∈ Icc (t₀ + (m : ℝ) * ω) (t₀ + ((m : ℝ) + 1) * ω)) :
      HasDerivWithinAt y (f t (y t)) (Icc (t₀ + (m : ℝ) * ω) (t₀ + ((m : ℝ) + 1) * ω)) t := by
    have hr_mem : t - (m : ℝ) * ω ∈ Icc t₀ (t₀ + ω) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hf_eq : f (t - (m : ℝ) * ω) (x (t - (m : ℝ) * ω)) = f t (y t) := by
      rw [hy_shift_Icc m ht]
      have hper := periodic_shift_f hf_per (t - (m : ℝ) * ω) m (x (t - (m : ℝ) * ω))
      rw [sub_add_cancel] at hper
      exact hper.symm
    have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ s - (m : ℝ) * ω) 1
        (Icc (t₀ + (m : ℝ) * ω) (t₀ + ((m : ℝ) + 1) * ω)) t :=
      ((hasDerivAt_id' t).sub_const ((m : ℝ) * ω)).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ s - (m : ℝ) * ω)
        (Icc (t₀ + (m : ℝ) * ω) (t₀ + ((m : ℝ) + 1) * ω)) (Icc t₀ (t₀ + ω)) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd_comp : HasDerivWithinAt (fun s : ℝ ↦ x (s - (m : ℝ) * ω)) (f t (y t))
        (Icc (t₀ + (m : ℝ) * ω) (t₀ + ((m : ℝ) + 1) * ω)) t := by
      simpa only [Function.comp_def, one_smul, hf_eq] using
        (hx_sol (t - (m : ℝ) * ω) hr_mem).scomp t hd_sub hmaps
    exact hd_comp.congr (fun s hs ↦ hy_shift_Icc m hs) (hy_shift_Icc m ht)
  have hy_deriv : ∀ t, HasDerivAt y (f t (y t)) t := fun t ↦ by
    set k : ℤ := ⌊(t - t₀) / ω⌋
    have hfl : (k : ℝ) ≤ (t - t₀) / ω := Int.floor_le _
    have hlt : (t - t₀) / ω < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hω] at hfl
    rw [div_lt_iff₀ hω] at hlt
    have ht_Ico : t ∈ Ico (t₀ + (k : ℝ) * ω) (t₀ + ((k : ℝ) + 1) * ω) := ⟨by linarith, by linarith⟩
    rcases ht_Ico.1.eq_or_lt with hteq | htlt
    · have hright : HasDerivWithinAt y (f t (y t)) (Ici t) t :=
        (hy_dIcc k ⟨ht_Ico.1, ht_Ico.2.le⟩).mono_of_mem_nhdsWithin <|
          Filter.mem_of_superset (Ico_mem_nhdsGE ht_Ico.2) fun s hs ↦ ⟨ht_Ico.1.trans hs.1, hs.2.le⟩
      have ht_end : t = t₀ + (((k - 1 : ℤ) : ℝ) + 1) * ω := by push_cast; linarith
      have hlt' : t₀ + ((k - 1 : ℤ) : ℝ) * ω < t := by push_cast; linarith
      have hleft : HasDerivWithinAt y (f t (y t)) (Iic t) t :=
        (hy_dIcc (k - 1) ⟨hlt'.le, ht_end.le⟩).mono_of_mem_nhdsWithin <|
          Filter.mem_of_superset (Ioc_mem_nhdsLE hlt') fun s hs ↦ ⟨hs.1.le, hs.2.trans ht_end.le⟩
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · exact (hy_dIcc k ⟨ht_Ico.1, ht_Ico.2.le⟩).hasDerivAt (Icc_mem_nhds htlt ht_Ico.2)
  exact ⟨y, ⟨hy_per, hy_deriv⟩, hy_eqOn, hy_mem⟩

end NonautPeriodicPredicates

/-! ## Lipschitz Poincaré Return Map and Brouwer Periodic-Orbit Theorem -/

section PoincareReturnMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **period-`ω` Poincaré return map** of a nonautonomous vector field `f : ℝ → E → E`
anchored at initial time `t₀`: when `0 ≤ ω` and `f` is continuous in time and uniformly Lipschitz
in space on `Icc t₀ (t₀ + ω)`, `poincareReturnMap f t₀ ω x₀` equals `x (t₀ + ω)` for the unique
solution `x` on `Icc t₀ (t₀ + ω)` starting at `x t₀ = x₀` given by
`ODE.existsUnique_sol_on_Icc_of_lipschitz`; otherwise it defaults to `x₀`. -/
noncomputable def poincareReturnMap [CompleteSpace E] (f : ℝ → E → E) (t₀ ω : ℝ) (x₀ : E) : E := by
  classical
  exact if h : 0 ≤ ω ∧ (∀ x, ContinuousOn (fun t ↦ f t x) (Icc t₀ (t₀ + ω))) ∧
      ∃ L : ℝ≥0, ∀ t ∈ Icc t₀ (t₀ + ω), LipschitzWith L (f t) then
    (existsUnique_sol_on_Icc_of_lipschitz (by linarith [h.1]) h.2.1 h.2.2.choose_spec x₀).choose
      (t₀ + ω)
  else x₀

@[simp, grind =]
theorem poincareReturnMap_zero [CompleteSpace E] (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) :
    poincareReturnMap f t₀ 0 x₀ = x₀ := by
  classical
  dsimp only [poincareReturnMap]
  split_ifs with h
  · have hspec := (existsUnique_sol_on_Icc_of_lipschitz (by linarith [h.1]) h.2.1
      h.2.2.choose_spec x₀).choose_spec
    simpa only [add_zero] using hspec.2.1
  · rfl

/-- Specification of `ODE.poincareReturnMap`: for `0 ≤ ω` and a vector field `f` continuous in
time and uniformly `L`-Lipschitz in space on `Icc t₀ (t₀ + ω)`, there exists a unique solution `x`
on `Icc t₀ (t₀ + ω)` starting at `x₀` whose terminal value `x (t₀ + ω)` equals
`poincareReturnMap f t₀ ω x₀`. -/
theorem poincareReturnMap_spec [CompleteSpace E] {f : ℝ → E → E} {t₀ ω : ℝ} {L : ℝ≥0}
    (hω : 0 ≤ ω) (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc t₀ (t₀ + ω)))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + ω), LipschitzWith L (f t)) (x₀ : E) :
    ∃ x : ℝ → E,
      ContinuousOn x (Icc t₀ (t₀ + ω)) ∧ x t₀ = x₀ ∧
      IsNonautODESolOn f x (Icc t₀ (t₀ + ω)) ∧
      x (t₀ + ω) = poincareReturnMap f t₀ ω x₀ ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc t₀ (t₀ + ω)) → y t₀ = x₀ →
        (∀ t ∈ Ioo t₀ (t₀ + ω), HasDerivAt y (f t (y t)) t) → EqOn y x (Icc t₀ (t₀ + ω)) := by
  classical
  have hcond : 0 ≤ ω ∧ (∀ x, ContinuousOn (fun t ↦ f t x) (Icc t₀ (t₀ + ω))) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc t₀ (t₀ + ω), LipschitzWith L' (f t) := ⟨hω, hf_cont, L, hf_lip⟩
  have hval : poincareReturnMap f t₀ ω x₀ =
      (existsUnique_sol_on_Icc_of_lipschitz (by linarith) hcond.2.1 hcond.2.2.choose_spec
        x₀).choose (t₀ + ω) := by
    dsimp only [poincareReturnMap]; split_ifs; rfl
  have hspec := (existsUnique_sol_on_Icc_of_lipschitz (by linarith) hcond.2.1
    hcond.2.2.choose_spec x₀).choose_spec
  refine ⟨_, hspec.1, hspec.2.1, hspec.2.2.1, hval.symm, hspec.2.2.2.2.2⟩

/-- Evaluation of `ODE.poincareReturnMap` along any continuous solution on `Icc t₀ (t₀ + ω)`
differentiable on `Ioo t₀ (t₀ + ω)`. -/
theorem poincareReturnMap_eq_of_sol [CompleteSpace E] {f : ℝ → E → E} {t₀ ω : ℝ} {L : ℝ≥0}
    (hω : 0 ≤ ω) (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc t₀ (t₀ + ω)))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + ω), LipschitzWith L (f t)) {y : ℝ → E}
    (hy_cont : ContinuousOn y (Icc t₀ (t₀ + ω)))
    (hy_deriv : ∀ t ∈ Ioo t₀ (t₀ + ω), HasDerivAt y (f t (y t)) t) :
    poincareReturnMap f t₀ ω (y t₀) = y (t₀ + ω) := by
  obtain ⟨x, -, -, -, hx_end, hx_uniq⟩ := poincareReturnMap_spec hω hf_cont hf_lip (y t₀)
  rw [← hx_end]
  exact (hx_uniq y hy_cont rfl hy_deriv (right_mem_Icc.mpr (by linarith))).symm

/-- **Exponential Lipschitz bound for the Poincaré return map**: under a uniform spatial Lipschitz
constant `L` on `Icc t₀ (t₀ + ω)` (`0 ≤ ω`), `ODE.poincareReturnMap f t₀ ω` is
`exp (L * ω)`-Lipschitz on `E`. -/
theorem lipschitzWith_poincareReturnMap [CompleteSpace E] {f : ℝ → E → E} {t₀ ω : ℝ} {L : ℝ≥0}
    (hω : 0 ≤ ω) (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc t₀ (t₀ + ω)))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + ω), LipschitzWith L (f t)) :
    LipschitzWith (Real.exp ((L : ℝ) * ω)).toNNReal (poincareReturnMap f t₀ ω) := by
  refine LipschitzWith.of_dist_le_mul fun x₀ y₀ ↦ ?_
  obtain ⟨x, hx_cont, hx₀, hx_sol, hx_end, -⟩ := poincareReturnMap_spec hω hf_cont hf_lip x₀
  obtain ⟨y, hy_cont, hy₀, hy_sol, hy_end, -⟩ := poincareReturnMap_spec hω hf_cont hf_lip y₀
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, dist_eq_norm, dist_eq_norm, ← hx_end, ← hy_end]
  have hgr := norm_sol_sub_le_of_perturbed (v₁ := f) (v₂ := f) (s := fun _ ↦ univ)
    (a := t₀) (b := t₀ + ω) (L := L) (δ := 0) hx_cont
    (fun t ht ↦ hx_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc])) (fun _ _ ↦ mem_univ _)
    hy_cont (fun t ht ↦ hy_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
    (fun _ _ ↦ mem_univ _)
    (fun t ht u _ w _ ↦ (hf_lip t (Ioo_subset_Icc_self ht)).norm_sub_le u w)
    (fun _ _ ↦ by simp) (t₀ + ω) (right_mem_Icc.mpr (by linarith))
  simpa only [hx₀, hy₀, add_sub_cancel_left, gronwallBound_ε0, mul_comm] using hgr

/-- Continuity of `ODE.poincareReturnMap f t₀ ω` for uniformly spatially Lipschitz vector fields
continuous in time on `Icc t₀ (t₀ + ω)`. -/
theorem continuous_poincareReturnMap [CompleteSpace E] {f : ℝ → E → E} {t₀ ω : ℝ} {L : ℝ≥0}
    (hω : 0 ≤ ω) (hf_cont : ∀ x, ContinuousOn (fun t ↦ f t x) (Icc t₀ (t₀ + ω)))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + ω), LipschitzWith L (f t)) :
    Continuous (poincareReturnMap f t₀ ω) :=
  (lipschitzWith_poincareReturnMap hω hf_cont hf_lip).continuous

/-- **Brouwer periodic-orbit theorem on compact convex invariant sets**: if `E` is a
finite-dimensional real normed space, `0 < ω`, `f` is `ω`-periodic in time, jointly continuous,
and uniformly `L`-Lipschitz in space on `Icc t₀ (t₀ + ω)`, and `K : Set E` is nonempty, compact,
convex, and forward-invariant for solutions of `x' = f t (x t)` on `Icc t₀ (t₀ + ω)`, then there
exists an `ω`-periodic solution `x` staying in `K` for all `t : ℝ`. -/
theorem exists_isNonautPeriodicODESol_of_compactConvex [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {t₀ ω : ℝ} {L : ℝ≥0} {K : Set E} (hω : 0 < ω)
    (hf_per : ∀ t y, f (t + ω) y = f t y) (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t ∈ Icc t₀ (t₀ + ω), LipschitzWith L (f t))
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_inv : ∀ x : ℝ → E, ContinuousOn x (Icc t₀ (t₀ + ω)) → x t₀ ∈ K →
      IsNonautODESolOn f x (Icc t₀ (t₀ + ω)) → ∀ t ∈ Icc t₀ (t₀ + ω), x t ∈ K) :
    ∃ x : ℝ → E, IsNonautPeriodicODESol ω f x ∧ ∀ t, x t ∈ K := by
  have hf_t : ∀ z, ContinuousOn (fun t ↦ f t z) (Icc t₀ (t₀ + ω)) := fun z ↦
    (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hmaps : MapsTo (poincareReturnMap f t₀ ω) K K := fun x₀ hx₀ ↦ by
    obtain ⟨x, hx_cont, hx_init, hx_sol, hx_end, -⟩ := poincareReturnMap_spec hω.le hf_t hf_lip x₀
    rw [← hx_end]
    exact hK_inv x hx_cont (hx_init ▸ hx₀) hx_sol (t₀ + ω) (right_mem_Icc.mpr (by linarith))
  obtain ⟨x₀, hx₀_mem, hx₀_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    hK_comp hK_conv hK_ne (continuous_poincareReturnMap hω.le hf_t hf_lip).continuousOn hmaps
  obtain ⟨x, hx_cont, hx_init, hx_sol, hx_end, -⟩ := poincareReturnMap_spec hω.le hf_t hf_lip x₀
  have hx_eq : x (t₀ + ω) = x t₀ := by rw [hx_end, hx₀_fix, hx_init]
  have hx_K : ∀ t ∈ Icc t₀ (t₀ + ω), x t ∈ K := hK_inv x hx_cont (hx_init ▸ hx₀_mem) hx_sol
  obtain ⟨y, hy_per, -, hy_K⟩ :=
    exists_isNonautPeriodicODESol_of_eq_endpoint hω hf_per hx_K hx_sol hx_eq
  exact ⟨y, hy_per, hy_K⟩

end PoincareReturnMap

/-! ## Radial Projection Retraction and Closed-Ball Periodic Orbits -/

section RadialProjAndClosedBall

section NormedRadialProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Radial projection retraction** onto `Metric.closedBall c R`: fixes points with `‖x - c‖ ≤ R`
and projects points outside radially onto the sphere of radius `R` centered at `c`. -/
noncomputable def radialProj (c : E) (R : ℝ) (x : E) : E :=
  if ‖x - c‖ ≤ R then x else c + (R / ‖x - c‖) • (x - c)

/-- Defining equality for `ODE.radialProj`. -/
theorem radialProj_def (c : E) (R : ℝ) (x : E) :
    radialProj c R x = if ‖x - c‖ ≤ R then x else c + (R / ‖x - c‖) • (x - c) := rfl

/-- `ODE.radialProj c R` fixes every point of `closedBall c R`. -/
@[simp, grind =]
theorem radialProj_eq_self {c x : E} {R : ℝ} (hx : x ∈ closedBall c R) :
    radialProj c R x = x := by
  have hle : ‖x - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hx
  simp only [radialProj_def, hle, ↓reduceIte]

/-- Outside `closedBall c R`, `ODE.radialProj c R x` equals `c + (R / ‖x - c‖) • (x - c)`. -/
theorem radialProj_eq_of_lt {c x : E} {R : ℝ} (hx : R < ‖x - c‖) :
    radialProj c R x = c + (R / ‖x - c‖) • (x - c) := by
  simp only [radialProj_def, not_le_of_gt hx, ↓reduceIte]

/-- For `0 ≤ R`, `ODE.radialProj c R` maps every point into `closedBall c R`. -/
theorem radialProj_mem_closedBall {c : E} {R : ℝ} (hR : 0 ≤ R) (x : E) :
    radialProj c R x ∈ closedBall c R := by
  rw [mem_closedBall, dist_eq_norm]
  by_cases h : ‖x - c‖ ≤ R
  · simp only [radialProj_def, h, ↓reduceIte]
  · have hlt : R < ‖x - c‖ := lt_of_not_ge h
    have hpos : 0 < ‖x - c‖ := lt_of_le_of_lt hR hlt
    rw [radialProj_eq_of_lt hlt, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Whenever `0 ≤ R ≤ ‖x - c‖`, the radial projection `ODE.radialProj c R x` lies on the sphere
`‖radialProj c R x - c‖ = R`. -/
theorem norm_radialProj_sub_eq {c x : E} {R : ℝ} (hR : 0 ≤ R) (hx : R ≤ ‖x - c‖) :
    ‖radialProj c R x - c‖ = R := by
  rcases hx.eq_or_lt with hEq | hlt
  · rw [radialProj_eq_self (by rw [mem_closedBall, dist_eq_norm, hEq]), hEq]
  · have hpos : 0 < ‖x - c‖ := lt_of_le_of_lt hR hlt
    rw [radialProj_eq_of_lt hlt, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

end NormedRadialProj

section InnerRadialProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational characterization of the radial projection onto a closed ball in a real inner
product space: `⟪x - radialProj c R x, z - radialProj c R x⟫_ℝ ≤ 0` for every
`z ∈ closedBall c R` (`0 ≤ R`). -/
theorem inner_sub_radialProj_nonpos {c x z : E} {R : ℝ} (hR : 0 ≤ R) (hz : z ∈ closedBall c R) :
    ⟪x - radialProj c R x, z - radialProj c R x⟫_ℝ ≤ 0 := by
  by_cases h : ‖x - c‖ ≤ R
  · simp only [radialProj_def, h, ↓reduceIte, sub_self, inner_zero_left, le_rfl]
  · have hlt : R < ‖x - c‖ := lt_of_not_ge h
    have hpos : 0 < ‖x - c‖ := lt_of_le_of_lt hR hlt
    have hz_norm : ‖z - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
    set u : E := x - c
    set α : ℝ := R / ‖u‖
    have hα_le : α ≤ 1 := (div_le_one hpos).mpr hlt.le
    have hxp : x - radialProj c R x = (1 - α) • u := by
      rw [radialProj_eq_of_lt hlt, sub_smul, one_smul]
      dsimp only [u, α]
      abel
    have hzp : z - radialProj c R x = (z - c) - α • u := by
      rw [radialProj_eq_of_lt hlt]
      dsimp only [u, α]
      abel
    rw [hxp, hzp, inner_smul_left, RCLike.conj_to_real]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα_le) ?_
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hαu : α * ‖u‖ ^ 2 = R * ‖u‖ := by
      dsimp only [α]
      field_simp [hpos.ne']
    have hcs : ⟪u, z - c⟫_ℝ ≤ ‖u‖ * R :=
      (real_inner_le_norm u (z - c)).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg u))
    linarith

/-- On a real inner product space, the radial projection `ODE.radialProj c R` (`0 ≤ R`) is
`1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_radialProj (c : E) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialProj c R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set px := radialProj c R x
  set py := radialProj c R y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 :=
    inner_sub_radialProj_nonpos hR (radialProj_mem_closedBall hR y)
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 :=
    inner_sub_radialProj_nonpos hR (radialProj_mem_closedBall hR x)
  have hsum : ⟪px - py, px - py⟫_ℝ ≤ ⟪x - y, px - py⟫_ℝ := by
    have heq : ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ =
        ⟪px - py, px - py⟫_ℝ - ⟪x - y, px - py⟫_ℝ := by
      rw [show py - px = -(px - py) by abel, inner_neg_right, ← inner_neg_left,
        ← inner_add_left]
      have hvec : -(x - px) + (y - py) = (px - py) - (x - y) := by abel
      rw [hvec, inner_sub_left]
    linarith
  rw [real_inner_self_eq_norm_sq] at hsum
  have hbound : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
    hsum.trans (real_inner_le_norm (x - y) (px - py))
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Continuity of `ODE.radialProj c R` (`0 ≤ R`) on a real inner product space. -/
theorem continuous_radialProj (c : E) {R : ℝ} (hR : 0 ≤ R) : Continuous (radialProj c R) :=
  (lipschitzWith_one_radialProj c hR).continuous

/-- Forward invariance of `closedBall c R` on `Icc 0 ω` for the radially extended vector field
`t y ↦ f t (radialProj c R y)` under the inward-pointing boundary condition. -/
private lemma mem_closedBall_of_radialProj_inner_nonpos {f : ℝ → E → E} {c : E} {R ω : ℝ}
    (hR : 0 < R) (hf_inward : ∀ t, ∀ x, ‖x - c‖ = R → ⟪x - c, f t x⟫_ℝ ≤ 0)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Icc 0 ω)) (hx0 : x 0 ∈ closedBall c R)
    (hx_sol : IsNonautODESolOn (fun t y ↦ f t (radialProj c R y)) x (Icc 0 ω)) :
    ∀ t ∈ Icc 0 ω, x t ∈ closedBall c R := by
  intro t ht
  by_contra hnot
  have hgt_norm : R < ‖x t - c‖ := by
    rw [mem_closedBall, dist_eq_norm] at hnot
    exact lt_of_not_ge hnot
  let g : ℝ → ℝ := fun s ↦ ‖x s - c‖ ^ 2 - R ^ 2
  have hg_cont : ContinuousOn g (Icc 0 ω) :=
    (((hx_cont.sub continuousOn_const).norm).pow 2).sub continuousOn_const
  have hg0 : g 0 ≤ 0 := by
    have h0 : ‖x 0 - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hx0
    dsimp only [g]; nlinarith [norm_nonneg (x 0 - c)]
  have hgt : 0 < g t := by dsimp only [g]; nlinarith [norm_nonneg (x t - c)]
  let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ 0}
  have hS_closed : IsClosed S :=
    (hg_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  set tStar : ℝ := sSup S
  have hmem : tStar ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hg0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have htStar_lt : tStar < t := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hg_pos : ∀ s ∈ Ioc tStar t, 0 < g s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hg_tStar_ge : 0 ≤ g tStar := by
    have hcont_r : ContinuousWithinAt g (Ioc tStar t) tStar :=
      (hg_cont tStar ⟨hmem.1.1, hmem.1.2.trans ht.2⟩).mono fun s hs ↦
        ⟨hmem.1.1.trans hs.1.le, hs.2.trans ht.2⟩
    have hne : (𝓝[Ioc tStar t] tStar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT htStar_lt]; infer_instance
    exact ge_of_tendsto hcont_r (eventually_nhdsWithin_of_forall fun s hs ↦ (hg_pos s hs).le)
  have hg_tStar : g tStar = 0 := le_antisymm hmem.2 hg_tStar_ge
  have hg_deriv : ∀ s ∈ interior (Icc tStar t),
      HasDerivWithinAt g (2 * ⟪x s - c, f s (radialProj c R (x s))⟫_ℝ) (interior (Icc tStar t))
        s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_int : s ∈ interior (Icc 0 ω) := by
      rw [interior_Icc]; exact ⟨hmem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
    have hxd : HasDerivAt (fun u ↦ x u - c) (f s (radialProj c R (x s))) s :=
      (hx_sol.hasDerivAt_of_mem_interior hs_int).sub_const c
    have hsq : HasDerivAt (fun u ↦ ‖x u - c‖ ^ 2)
        (2 * ⟪x s - c, f s (radialProj c R (x s))⟫_ℝ) s := by
      have hin := hxd.inner ℝ hxd
      simp only [real_inner_self_eq_norm_sq] at hin
      exact hin.congr_deriv
        (by rw [real_inner_comm (f s (radialProj c R (x s))) (x s - c), two_mul])
    exact (hsq.sub_const (R ^ 2)).hasDerivWithinAt
  have hg_nonpos : ∀ s ∈ interior (Icc tStar t),
      2 * ⟪x s - c, f s (radialProj c R (x s))⟫_ℝ ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_pos : 0 < g s := hg_pos s ⟨hs.1, hs.2.le⟩
    have hs_norm : R < ‖x s - c‖ := by
      have hsq_lt : R ^ 2 < ‖x s - c‖ ^ 2 := by dsimp only [g] at hs_pos; linarith
      nlinarith [norm_nonneg (x s - c)]
    set p : E := radialProj c R (x s)
    have hp_norm : ‖p - c‖ = R := norm_radialProj_sub_eq hR.le hs_norm.le
    have hx_smul : x s - c = (‖x s - c‖ / R) • (p - c) := by
      have hp_eq : p - c = (R / ‖x s - c‖) • (x s - c) := by
        rw [show p = c + (R / ‖x s - c‖) • (x s - c) from radialProj_eq_of_lt hs_norm,
          add_sub_cancel_left]
      rw [hp_eq, smul_smul]
      have hne : ‖x s - c‖ ≠ 0 := (lt_trans hR hs_norm).ne'
      rw [show ‖x s - c‖ / R * (R / ‖x s - c‖) = 1 by field_simp [hR.ne', hne], one_smul]
    rw [hx_smul, inner_smul_left, RCLike.conj_to_real]
    have hpos_fac : 0 ≤ 2 * (‖x s - c‖ / R) := by positivity
    have hin : ⟪p - c, f s p⟫_ℝ ≤ 0 := hf_inward s p hp_norm
    nlinarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc tStar t)
    (hg_cont.mono fun s hs ↦ ⟨hmem.1.1.trans hs.1, hs.2.trans ht.2⟩) hg_deriv hg_nonpos
  have hle : g t ≤ g tStar := hanti (left_mem_Icc.mpr htStar_lt.le)
    (right_mem_Icc.mpr htStar_lt.le) htStar_lt.le
  linarith

/-- **Closed-ball periodic-orbit theorem under inward-pointing boundary condition**: on a
finite-dimensional real inner product space `E`, if `0 < R`, `0 < ω`, and `f : ℝ → E → E` is
`ω`-periodic in time, jointly continuous on `univ ×ˢ closedBall c R`, uniformly `L`-Lipschitz in
space on `closedBall c R`, and inward-pointing on the boundary sphere
(`‖x - c‖ = R → ⟪x - c, f t x⟫_ℝ ≤ 0`), then there exists an `ω`-periodic solution `x` of
`x'(t) = f t (x t)` satisfying `x t ∈ closedBall c R` for all `t : ℝ`. -/
theorem exists_isNonautPeriodicODESol_closedBall_of_inner_nonpos [FiniteDimensional ℝ E]
    {c : E} {R ω : ℝ} {L : ℝ≥0} {f : ℝ → E → E} (hR : 0 < R) (hω : 0 < ω)
    (hf_per : ∀ t y, f (t + ω) y = f t y)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ closedBall c R))
    (hf_lip : ∀ t, LipschitzOnWith L (f t) (closedBall c R))
    (hf_inward : ∀ t, ∀ x, ‖x - c‖ = R → ⟪x - c, f t x⟫_ℝ ≤ 0) :
    ∃ x : ℝ → E, IsNonautPeriodicODESol ω f x ∧ ∀ t, x t ∈ closedBall c R := by
  let fExt : ℝ → E → E := fun t y ↦ f t (radialProj c R y)
  have hfExt_per : ∀ t y, fExt (t + ω) y = fExt t y := fun t y ↦ hf_per t (radialProj c R y)
  have hfExt_cont : Continuous (Function.uncurry fExt) :=
    hf_cont.comp_continuous
      (continuous_fst.prodMk ((continuous_radialProj c hR.le).comp continuous_snd))
      fun p ↦ ⟨mem_univ p.1, radialProj_mem_closedBall hR.le p.2⟩
  have hfExt_lip : ∀ t ∈ Icc (0 : ℝ) ω, LipschitzWith L (fExt t) := fun t _ ↦
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      have h1 := (hf_lip t).dist_le_mul (radialProj c R y) (radialProj_mem_closedBall hR.le y)
        (radialProj c R z) (radialProj_mem_closedBall hR.le z)
      have h2 := (lipschitzWith_one_radialProj c hR.le).dist_le_mul y z
      simp only [NNReal.coe_one, one_mul] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 L.val_nonneg)
  have hK_inv : ∀ x : ℝ → E, ContinuousOn x (Icc 0 ω) → x 0 ∈ closedBall c R →
      IsNonautODESolOn fExt x (Icc 0 ω) → ∀ t ∈ Icc 0 ω, x t ∈ closedBall c R :=
    fun x hx_cont hx0 hx_sol ↦
      mem_closedBall_of_radialProj_inner_nonpos hR hf_inward hx_cont hx0 hx_sol
  obtain ⟨x, hx_per, hx_ball⟩ := exists_isNonautPeriodicODESol_of_compactConvex
    (t₀ := 0) (K := closedBall c R) hω hfExt_per hfExt_cont
    (by simpa only [zero_add] using hfExt_lip) (nonempty_closedBall.mpr hR.le)
    (isCompact_closedBall c R) (convex_closedBall c R)
    (by simpa only [zero_add] using hK_inv)
  refine ⟨x, ⟨hx_per.1, fun t ↦ ?_⟩, hx_ball⟩
  have heq : fExt t (x t) = f t (x t) := by
    dsimp only [fExt]
    rw [radialProj_eq_self (hx_ball t)]
  exact heq ▸ hx_per.2 t

end InnerRadialProj

end RadialProjAndClosedBall

/-! ## Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Non-vacuity witness**: the planar forced damped oscillator
`x'(t) = -x(t) + (cos t, sin t)` satisfies all hypotheses of
`ODE.exists_isNonautPeriodicODESol_closedBall_of_inner_nonpos` on `closedBall 0 2` and therefore
admits a `2π`-periodic solution staying in `closedBall 0 2`. -/
theorem exists_isNonautPeriodicODESol_forcedDampedOscillator :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsNonautPeriodicODESol (2 * Real.pi)
        (fun t y ↦ -y + WithLp.toLp 2 ![Real.cos t, Real.sin t]) x ∧
      ∀ t, x t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t y ↦ -y + u t
  have hu_cont : Continuous u := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hu_norm : ∀ t, ‖u t‖ = 1 := fun t ↦ by
    have hsq : ‖u t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [u]
    nlinarith [norm_nonneg (u t)]
  have hf_per : ∀ t y, f (t + 2 * Real.pi) y = f t y := fun t y ↦ by
    dsimp only [f, u]
    congr 1
    ext i
    fin_cases i
    · simp
    · simp
  have hf_cont : ContinuousOn (Function.uncurry f)
      (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    (continuous_snd.neg.add (hu_cont.comp continuous_fst)).continuousOn
  have hf_lip : ∀ t, LipschitzOnWith 1 (f t) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    fun t ↦ (LipschitzWith.of_dist_le_mul fun y z ↦ by
      simp only [f, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_right_eq_sub,
        neg_sub_neg, norm_sub_rev, le_rfl]).lipschitzOnWith
  have hf_inward : ∀ t, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - 0‖ = 2 → ⟪x - 0, f t x⟫_ℝ ≤ 0 := by
    intro t x hx
    rw [sub_zero] at hx ⊢
    dsimp only [f]
    rw [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, hx]
    have hcs : ⟪x, u t⟫_ℝ ≤ ‖x‖ * ‖u t‖ := real_inner_le_norm x (u t)
    rw [hx, hu_norm t] at hcs
    linarith
  exact exists_isNonautPeriodicODESol_closedBall_of_inner_nonpos (c := 0) (R := 2)
    (ω := 2 * Real.pi) (L := 1) (by norm_num) (by positivity) hf_per hf_cont hf_lip hf_inward

/-- **Sharpness witness**: the constant drift field `f _ _ = (1, 0)` on `EuclideanSpace ℝ (Fin 2)`
is periodic, smooth, and `0`-Lipschitz, but violates the inward-pointing boundary condition and
admits no `ω`-periodic solution for any `0 < ω`. -/
theorem not_exists_isNonautPeriodicODESol_constDrift {ω : ℝ} (hω : 0 < ω) :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsNonautPeriodicODESol ω (fun _ _ ↦ WithLp.toLp 2 ![1, 0]) x := by
  rintro ⟨x, hx_per, hx_deriv⟩
  let g : ℝ → ℝ := fun t ↦ x t 0 - t
  have hg_deriv : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have hcoord : HasDerivAt (fun s ↦ x s 0) 1 t := by
      have hproj : HasDerivAt (EuclideanSpace.proj (0 : Fin 2) ∘ x)
          (EuclideanSpace.proj (0 : Fin 2) (WithLp.toLp 2 ![1, 0])) t :=
        (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hx_deriv t)
      exact hproj.congr_deriv (by simp)
    exact (hcoord.fun_sub (hasDerivAt_id' t)).congr_deriv (sub_self 1)
  have hconst : g ω = g 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hg_deriv t).differentiableAt) (fun t ↦ (hg_deriv t).deriv) ω 0
  have hper0 : x ω 0 = x 0 0 := by
    have h := hx_per 0
    rw [zero_add] at h
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  dsimp only [g] at hconst
  linarith

end Witnesses

end ODE
