module

public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Order.ProjIcc

/-!
# Bivariate Copulas, Fréchet–Hoeffding Bounds, Lipschitz Continuity, and Duality

This module develops bivariate copulas on `unitInterval × unitInterval` (`[0, 1]²`), their
concordance order and Fréchet–Hoeffding bounds, canonical copula families (`indep`,
`frechetUpper`, `frechetLower`, `fgm`), `ℓ¹` `1`-Lipschitz continuity and clamped `ℝ × ℝ`
extensions, convex mixtures, and transpose and survival order automorphisms.

## Main declarations

* `ProbabilityTheory.IsCopula`, `ProbabilityTheory.Copula`, `ProbabilityTheory.Copula.rectVol`:
  bivariate copula predicate, bundled structure, and planar rectangle volume.
* `ProbabilityTheory.Copula.indep`, `ProbabilityTheory.Copula.frechetUpper`,
  `ProbabilityTheory.Copula.frechetLower`, `ProbabilityTheory.Copula.fgm`: canonical copulas.
* `ProbabilityTheory.Copula.frechetLower_le`, `ProbabilityTheory.Copula.le_frechetUpper`,
  `ProbabilityTheory.Copula.instBoundedOrder`: Fréchet–Hoeffding bounds and bounded poset.
* `ProbabilityTheory.Copula.abs_sub_le`, `ProbabilityTheory.Copula.continuous_uncurry`,
  `ProbabilityTheory.Copula.cdf`: `ℓ¹` `1`-Lipschitz bound, joint continuity, and `ℝ × ℝ` extension.
* `ProbabilityTheory.Copula.mix`, `ProbabilityTheory.Copula.swapOrderIso`,
  `ProbabilityTheory.Copula.survivalOrderIso`: convex mixtures and transpose/survival automorphisms.

## References

* Michał Boczek, Ondrej Hutník, Marek Kaluszka, *Choquet-Sugeno-like operator based on relation
  and conditional aggregation operators*, arXiv:2102.00064 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Function Set

namespace ProbabilityTheory

/-! ### Bivariate Copulas, Fréchet–Hoeffding Bounds, Lipschitz Continuity, and Duality -/

/-- Predicate asserting that `C : unitInterval → unitInterval → ℝ` is a bivariate copula:
grounded at `0` in each coordinate, having uniform margins at `1` in each coordinate, and
2-increasing (nonnegative planar volume on every axis-aligned subrectangle). -/
def IsCopula (C : unitInterval → unitInterval → ℝ) : Prop :=
  (∀ u, C u 0 = 0) ∧ (∀ v, C 0 v = 0) ∧ (∀ u, C u 1 = u) ∧ (∀ v, C 1 v = v) ∧
    (∀ ⦃u₁ u₂ v₁ v₂⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → 0 ≤ C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁)

/-- Characterization of `ProbabilityTheory.IsCopula` by groundedness, uniform margins, and
2-increasingness. -/
@[simp, grind =] theorem isCopula_iff {C : unitInterval → unitInterval → ℝ} :
    IsCopula C ↔ (∀ u, C u 0 = 0) ∧ (∀ v, C 0 v = 0) ∧ (∀ u, C u 1 = u) ∧ (∀ v, C 1 v = v) ∧
      (∀ ⦃u₁ u₂ v₁ v₂⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → 0 ≤ C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁) := Iff.rfl

/-- A bundled **bivariate copula** on `unitInterval × unitInterval`, i.e., a grounded,
2-increasing function with uniform one-dimensional margins. -/
structure Copula where
  /-- The underlying two-variable function `unitInterval → unitInterval → ℝ`. -/
  toFun : unitInterval → unitInterval → ℝ
  /-- Groundedness along `v = 0`. -/
  zero_right' : ∀ u, toFun u 0 = 0
  /-- Groundedness along `u = 0`. -/
  zero_left' : ∀ v, toFun 0 v = 0
  /-- Uniform first marginal along `v = 1`. -/
  one_right' : ∀ u, toFun u 1 = u
  /-- Uniform second marginal along `u = 1`. -/
  one_left' : ∀ v, toFun 1 v = v
  /-- Two-increasingness on axis-aligned subrectangles `[u₁, u₂] × [v₁, v₂]`. -/
  rectVol_nonneg' : ∀ ⦃u₁ u₂ v₁ v₂⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
    0 ≤ toFun u₂ v₂ - toFun u₂ v₁ - toFun u₁ v₂ + toFun u₁ v₁

namespace Copula

/-- Underlying function projection of a bundled copula for coercion. -/
@[coe] def coeFn (C : Copula) : unitInterval → unitInterval → ℝ := C.toFun

/-- Coercion of a bundled copula to `unitInterval → unitInterval → ℝ`. -/
instance instCoeFun : CoeFun Copula (fun _ ↦ unitInterval → unitInterval → ℝ) := ⟨Copula.coeFn⟩

/-- The underlying function field `C.toFun` agrees with the function coercion of `C`. -/
@[simp, grind =] theorem toFun_eq_coe (C : Copula) : C.toFun = C := (rfl)

/-- Two bivariate copulas are equal iff they agree pointwise on `unitInterval`. -/
@[ext] theorem ext {C₁ C₂ : Copula} (h : ∀ u v, C₁ u v = C₂ u v) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; ext u v; exact h u v

/-- Every bundled `Copula` satisfies `IsCopula`. -/
theorem isCopula (C : Copula) : IsCopula C :=
  ⟨C.zero_right', C.zero_left', C.one_right', C.one_left', C.rectVol_nonneg'⟩

/-- Construct a bundled `Copula` from a function satisfying `IsCopula`. -/
def ofIsCopula (C : unitInterval → unitInterval → ℝ) (hC : IsCopula C) : Copula :=
  ⟨C, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩

/-- Pointwise evaluation of `Copula.ofIsCopula`. -/
@[simp, grind =] theorem ofIsCopula_apply (C : unitInterval → unitInterval → ℝ) (hC : IsCopula C)
    (u v : unitInterval) : ofIsCopula C hC u v = C u v := (rfl)

/-- Groundedness along the lower boundary `v = 0`. -/
@[simp, grind =] theorem zero_right (C : Copula) (u : unitInterval) : C u 0 = 0 := C.zero_right' u

/-- Groundedness along the left boundary `u = 0`. -/
@[simp, grind =] theorem zero_left (C : Copula) (v : unitInterval) : C 0 v = 0 := C.zero_left' v

/-- Uniform first marginal along the upper boundary `v = 1`. -/
@[simp, grind =] theorem one_right (C : Copula) (u : unitInterval) : C u 1 = u := C.one_right' u

/-- Uniform second marginal along the right boundary `u = 1`. -/
@[simp, grind =] theorem one_left (C : Copula) (v : unitInterval) : C 1 v = v := C.one_left' v

/-- Value of any bivariate copula at the upper-right corner `(1, 1)`. -/
@[grind =] theorem one_one (C : Copula) : C 1 1 = 1 := by simp

/-- Planar `C`-volume `C(u₂, v₂) - C(u₂, v₁) - C(u₁, v₂) + C(u₁, v₁)` of `[u₁, u₂] × [v₁, v₂]`. -/
def rectVol (C : Copula) (u₁ u₂ v₁ v₂ : unitInterval) : ℝ := C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁

/-- Definitional unfolding of `Copula.rectVol`. -/
theorem rectVol_def (C : Copula) (u₁ u₂ v₁ v₂ : unitInterval) :
    C.rectVol u₁ u₂ v₁ v₂ = C u₂ v₂ - C u₂ v₁ - C u₁ v₂ + C u₁ v₁ := (rfl)

/-- Every axis-aligned subrectangle `[u₁, u₂] × [v₁, v₂]` with `u₁ ≤ u₂` and `v₁ ≤ v₂` has
nonnegative `C`-volume. -/
theorem rectVol_nonneg (C : Copula) {u₁ u₂ v₁ v₂ : unitInterval}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : 0 ≤ C.rectVol u₁ u₂ v₁ v₂ := C.rectVol_nonneg' hu hv

/-- A bivariate copula is nondecreasing in its first coordinate. -/
theorem mono_left (C : Copula) {u₁ u₂ : unitInterval} (hu : u₁ ≤ u₂) (v : unitInterval) :
    C u₁ v ≤ C u₂ v := by
  have h := C.rectVol_nonneg hu (unitInterval.nonneg' (t := v))
  rw [rectVol_def, zero_right, zero_right] at h; linarith

/-- A bivariate copula is nondecreasing in its second coordinate. -/
theorem mono_right (C : Copula) (u : unitInterval) {v₁ v₂ : unitInterval} (hv : v₁ ≤ v₂) :
    C u v₁ ≤ C u v₂ := by
  have h := C.rectVol_nonneg (unitInterval.nonneg' (t := u)) hv
  rw [rectVol_def, zero_left, zero_left] at h; linarith

/-- Joint coordinatewise monotonicity of a bivariate copula. -/
theorem mono (C : Copula) {u₁ u₂ v₁ v₂ : unitInterval} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    C u₁ v₁ ≤ C u₂ v₂ := (C.mono_left hu v₁).trans (C.mono_right u₂ hv)

/-- Every bivariate copula is nonnegative on `unitInterval × unitInterval`. -/
theorem nonneg (C : Copula) (u v : unitInterval) : 0 ≤ C u v := by
  simpa using C.mono_left (unitInterval.nonneg' (t := u)) v

/-- Upper bound `C(u, v) ≤ u` from monotonicity and the right marginal `C(u, 1) = u`. -/
theorem le_left (C : Copula) (u v : unitInterval) : C u v ≤ u := by
  simpa using C.mono_right u (unitInterval.le_one' (t := v))

/-- Upper bound `C(u, v) ≤ v` from monotonicity and the top marginal `C(1, v) = v`. -/
theorem le_right (C : Copula) (u v : unitInterval) : C u v ≤ v := by
  simpa using C.mono_left (unitInterval.le_one' (t := u)) v

/-- Every bivariate copula is bounded above by `1`. -/
theorem le_one (C : Copula) (u v : unitInterval) : C u v ≤ 1 :=
  (C.le_left u v).trans (unitInterval.le_one u)

/-- Every bivariate copula maps `unitInterval × unitInterval` into `Set.Icc 0 1`. -/
theorem mem_Icc (C : Copula) (u v : unitInterval) : C u v ∈ Set.Icc 0 1 :=
  ⟨C.nonneg u v, C.le_one u v⟩

/-- **Fréchet–Hoeffding lower bound for copulas**: `max(u + v - 1, 0) ≤ C(u, v)`. -/
theorem frechetLower_le (C : Copula) (u v : unitInterval) : max ((u : ℝ) + v - 1) 0 ≤ C u v := by
  refine max_le ?_ (C.nonneg u v)
  have h := C.rectVol_nonneg (unitInterval.le_one' (t := u)) (unitInterval.le_one' (t := v))
  rw [rectVol_def, one_one, one_left, one_right] at h; linarith

/-- **Fréchet–Hoeffding upper bound for copulas**: `C(u, v) ≤ min(u, v)`. -/
theorem le_frechetUpper (C : Copula) (u v : unitInterval) : C u v ≤ min (u : ℝ) v :=
  le_min (C.le_left u v) (C.le_right u v)

/-- The **independence (product) copula** `Π(u, v) = u v`. -/
def indep : Copula where
  toFun u v := (u : ℝ) * v
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp
  one_left' v := by simp
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hfac : (u₂ : ℝ) * v₂ - (u₂ : ℝ) * v₁ - (u₁ : ℝ) * v₂ + (u₁ : ℝ) * v₁ =
        ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) := by ring
    rw [hfac]; exact mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)

/-- Pointwise evaluation of the independence copula `Copula.indep`. -/
@[simp, grind =] theorem indep_apply (u v : unitInterval) : indep u v = (u : ℝ) * v := (rfl)

/-- The **Fréchet–Hoeffding upper-bound (comonotonicity) copula** `M(u, v) = min(u, v)`. -/
def frechetUpper : Copula where
  toFun u v := min (u : ℝ) v
  zero_right' u := by simp [unitInterval.nonneg u]
  zero_left' v := by simp [unitInterval.nonneg v]
  one_right' u := by simp [unitInterval.le_one u]
  one_left' v := by simp [unitInterval.le_one v]
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hu' : (u₁ : ℝ) ≤ u₂ := hu; have hv' : (v₁ : ℝ) ≤ v₂ := hv
    rcases le_total (u₁ : ℝ) v₁ with h11 | h11 <;> rcases le_total (u₁ : ℝ) v₂ with h12 | h12 <;>
      rcases le_total (u₂ : ℝ) v₁ with h21 | h21 <;> rcases le_total (u₂ : ℝ) v₂ with h22 | h22 <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith

/-- Pointwise evaluation of the Fréchet–Hoeffding upper-bound copula `Copula.frechetUpper`. -/
@[simp, grind =]
theorem frechetUpper_apply (u v : unitInterval) : frechetUpper u v = min (u : ℝ) v := (rfl)

/-- The **Fréchet–Hoeffding lower-bound (countermonotonicity) copula**
`W(u, v) = max(u + v - 1, 0)`. -/
def frechetLower : Copula where
  toFun u v := max ((u : ℝ) + v - 1) 0
  zero_right' u := by simp [sub_nonpos.mpr (unitInterval.le_one u)]
  zero_left' v := by simp [sub_nonpos.mpr (unitInterval.le_one v)]
  one_right' u := by simp [unitInterval.nonneg u]
  one_left' v := by
    simp only [Icc.coe_one, add_comm (1 : ℝ), add_sub_cancel_right, max_eq_left_iff]
    exact unitInterval.nonneg v
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hu' : (u₁ : ℝ) ≤ u₂ := hu; have hv' : (v₁ : ℝ) ≤ v₂ := hv
    rcases le_total ((u₁ : ℝ) + v₁ - 1) 0 with h11 | h11 <;>
      rcases le_total ((u₁ : ℝ) + v₂ - 1) 0 with h12 | h12 <;>
      rcases le_total ((u₂ : ℝ) + v₁ - 1) 0 with h21 | h21 <;>
      rcases le_total ((u₂ : ℝ) + v₂ - 1) 0 with h22 | h22 <;>
      simp only [max_eq_left, max_eq_right, *] <;> linarith

/-- Pointwise evaluation of the Fréchet–Hoeffding lower-bound copula `Copula.frechetLower`. -/
@[simp, grind =]
theorem frechetLower_apply (u v : unitInterval) : frechetLower u v = max ((u : ℝ) + v - 1) 0 :=
  (rfl)

/-- The **Farlie–Gumbel–Morgenstern (FGM) copula**
`C_θ(u, v) = u v + θ u v (1 - u)(1 - v)` for `θ ∈ [-1, 1]`. -/
def fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : Copula where
  toFun u v := (u : ℝ) * v + θ * u * v * (1 - u) * (1 - v)
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp
  one_left' v := by simp
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hfactor :
        ((u₂ : ℝ) * v₂ + θ * u₂ * v₂ * (1 - u₂) * (1 - v₂)) -
          ((u₂ : ℝ) * v₁ + θ * u₂ * v₁ * (1 - u₂) * (1 - v₁)) -
          ((u₁ : ℝ) * v₂ + θ * u₁ * v₂ * (1 - u₁) * (1 - v₂)) +
          ((u₁ : ℝ) * v₁ + θ * u₁ * v₁ * (1 - u₁) * (1 - v₁)) =
        ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) *
          (1 + θ * (1 - (u₁ : ℝ) - u₂) * (1 - (v₁ : ℝ) - v₂)) := by ring
    rw [hfactor]
    have habs_u : |1 - (u₁ : ℝ) - u₂| ≤ 1 := abs_le.mpr
      ⟨by linarith [unitInterval.le_one u₁, unitInterval.le_one u₂],
       by linarith [unitInterval.nonneg u₁, unitInterval.nonneg u₂]⟩
    have habs_v : |1 - (v₁ : ℝ) - v₂| ≤ 1 := abs_le.mpr
      ⟨by linarith [unitInterval.le_one v₁, unitInterval.le_one v₂],
       by linarith [unitInterval.nonneg v₁, unitInterval.nonneg v₂]⟩
    have hprod_abs : |θ * (1 - (u₁ : ℝ) - u₂) * (1 - (v₁ : ℝ) - v₂)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      calc |θ| * |1 - (u₁ : ℝ) - u₂| * |1 - (v₁ : ℝ) - v₂|
          ≤ 1 * 1 * 1 := by gcongr; exact abs_le.mpr hθ
        _ = 1 := by norm_num
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
      (by linarith [(abs_le.mp hprod_abs).1])

/-- Pointwise evaluation of the Farlie–Gumbel–Morgenstern copula `Copula.fgm`. -/
@[simp, grind =] theorem fgm_apply (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    fgm θ hθ u v = (u : ℝ) * v + θ * u * v * (1 - u) * (1 - v) := (rfl)

/-- Non-vacuity witness: there exists a function on `unitInterval × unitInterval` satisfying
`ProbabilityTheory.IsCopula`. -/
theorem exists_isCopula : ∃ f : unitInterval → unitInterval → ℝ, IsCopula f :=
  ⟨indep, indep.isCopula⟩

/-- Non-tautology witness: there exists a `[0, 1]`-valued function on `unitInterval × unitInterval`
that is not a bivariate copula. -/
theorem exists_not_isCopula :
    ∃ f : unitInterval → unitInterval → ℝ, (∀ u v, f u v ∈ Set.Icc 0 1) ∧ ¬ IsCopula f :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun h ↦ one_ne_zero (h.1 0)⟩

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Axiom-independence witness: there exists a `[0, 1]`-valued, grounded, 2-increasing function on
`unitInterval × unitInterval` (namely `(u, v) ↦ u² v²`) that fails uniform margins and hence is
not a bivariate copula. -/
theorem exists_grounded_twoIncreasing_not_isCopula :
    ∃ f : unitInterval → unitInterval → ℝ,
      (∀ u v, f u v ∈ Set.Icc 0 1) ∧
      (∀ u, f u 0 = 0) ∧ (∀ v, f 0 v = 0) ∧
      (∀ ⦃u₁ u₂ v₁ v₂⦄, u₁ ≤ u₂ → v₁ ≤ v₂ → 0 ≤ f u₂ v₂ - f u₂ v₁ - f u₁ v₂ + f u₁ v₁) ∧
      ¬ IsCopula f := by
  refine ⟨fun u v ↦ (u : ℝ) ^ 2 * (v : ℝ) ^ 2,
    fun u v ↦ ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩,
    fun _ ↦ by simp, fun _ ↦ by simp, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_, fun hf ↦ ?_⟩
  · have hu2 : (u : ℝ) ^ 2 ≤ 1 := by nlinarith [unitInterval.nonneg u, unitInterval.le_one u]
    have hv2 : (v : ℝ) ^ 2 ≤ 1 := by nlinarith [unitInterval.nonneg v, unitInterval.le_one v]
    nlinarith [sq_nonneg (u : ℝ), sq_nonneg (v : ℝ)]
  · have hfac : (u₂ : ℝ) ^ 2 * (v₂ : ℝ) ^ 2 - (u₂ : ℝ) ^ 2 * (v₁ : ℝ) ^ 2 -
        (u₁ : ℝ) ^ 2 * (v₂ : ℝ) ^ 2 + (u₁ : ℝ) ^ 2 * (v₁ : ℝ) ^ 2 =
        ((u₂ : ℝ) - u₁) * ((u₂ : ℝ) + u₁) * ((v₂ : ℝ) - v₁) * ((v₂ : ℝ) + v₁) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu)
      (add_nonneg (unitInterval.nonneg u₂) (unitInterval.nonneg u₁))) (sub_nonneg.mpr hv))
      (add_nonneg (unitInterval.nonneg v₂) (unitInterval.nonneg v₁))
  · have hval := hf.2.2.1 halfUnit
    simp only [halfUnit, Icc.coe_one] at hval
    norm_num at hval

/-- Axiom-independence witness: there exists a `[0, 1]`-valued, grounded function on
`unitInterval × unitInterval` with uniform margins (namely `(u, v) ↦ u v + 2 u v (1 - u)(1 - v)`)
that fails 2-increasingness and hence is not a bivariate copula. -/
theorem exists_grounded_uniformMarginals_not_isCopula :
    ∃ f : unitInterval → unitInterval → ℝ,
      (∀ u v, f u v ∈ Set.Icc 0 1) ∧
      (∀ u, f u 0 = 0) ∧ (∀ v, f 0 v = 0) ∧
      (∀ u, f u 1 = u) ∧ (∀ v, f 1 v = v) ∧
      ¬ IsCopula f := by
  refine ⟨fun u v ↦ (u : ℝ) * v + 2 * u * v * (1 - u) * (1 - v), fun u v ↦ ⟨?_, ?_⟩,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun hf ↦ ?_⟩
  · exact add_nonneg (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (unitInterval.nonneg u))
        (unitInterval.nonneg v)) (unitInterval.one_sub_nonneg u)) (unitInterval.one_sub_nonneg v))
  · have hu0 := unitInterval.nonneg u; have hu1 := unitInterval.le_one u
    have hv0 := unitInterval.nonneg v; have hv1 := unitInterval.le_one v
    have ha0 : 0 ≤ (u : ℝ) * (1 - v) := mul_nonneg hu0 (unitInterval.one_sub_nonneg v)
    have ha1 : (u : ℝ) * (1 - v) ≤ 1 := by nlinarith
    have hb0 : 0 ≤ (1 - (u : ℝ)) * v := mul_nonneg (unitInterval.one_sub_nonneg u) hv0
    have hb1 : (1 - (u : ℝ)) * v ≤ 1 := by nlinarith
    have hid : 1 - ((u : ℝ) * v + 2 * u * v * (1 - u) * (1 - v)) =
        (u : ℝ) * (1 - v) * (1 - u * (1 - v)) + (1 - (u : ℝ)) * v * (1 - (1 - u) * v) +
          ((u : ℝ) - v) ^ 2 + (1 - (u : ℝ)) * (1 - v) := by ring
    have hnonneg : 0 ≤ 1 - ((u : ℝ) * v + 2 * u * v * (1 - u) * (1 - v)) := by
      rw [hid]
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1))
        (mul_nonneg hb0 (sub_nonneg.mpr hb1))) (sq_nonneg _))
        (mul_nonneg (unitInterval.one_sub_nonneg u) (unitInterval.one_sub_nonneg v))
    linarith
  · let u₂ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let v₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    have hrect := hf.2.2.2.2 (unitInterval.nonneg' (t := u₂)) (unitInterval.le_one' (t := v₁))
    simp only [u₂, v₁, Icc.coe_zero, Icc.coe_one] at hrect
    norm_num at hrect

/-- The **concordance partial order** on bivariate copulas: `C₁ ≤ C₂` iff `C₁ u v ≤ C₂ u v`
pointwise on `unitInterval`. -/
instance instPartialOrder : PartialOrder Copula where
  le C₁ C₂ := ∀ u v, C₁ u v ≤ C₂ u v
  le_refl C u v := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ u v := (h₁₂ u v).trans (h₂₃ u v)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun u v ↦ le_antisymm (h₁₂ u v) (h₂₁ u v)

/-- Pointwise characterization of the concordance partial order on `Copula`. -/
@[simp, grind =] theorem le_def {C₁ C₂ : Copula} : C₁ ≤ C₂ ↔ ∀ u v, C₁ u v ≤ C₂ u v := Iff.rfl

/-- Bivariate copulas form a `BoundedOrder` under concordance with `⊥ = frechetLower` and
`⊤ = frechetUpper`. -/
instance instBoundedOrder : BoundedOrder Copula where
  top := frechetUpper
  le_top C u v := by simpa only [frechetUpper_apply] using C.le_frechetUpper u v
  bot := frechetLower
  bot_le C u v := by simpa only [frechetLower_apply] using C.frechetLower_le u v

/-- The bottom element of the concordance order on `Copula` is `Copula.frechetLower`. -/
@[simp] theorem bot_eq_frechetLower : (⊥ : Copula) = frechetLower := (rfl)

/-- The top element of the concordance order on `Copula` is `Copula.frechetUpper`. -/
@[simp] theorem top_eq_frechetUpper : (⊤ : Copula) = frechetUpper := (rfl)

/-- Strict concordance separation: `Copula.frechetLower < Copula.indep`. -/
theorem frechetLower_lt_indep : frechetLower < indep :=
  lt_of_le_of_ne bot_le fun h ↦ by
    have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) h
    simp only [frechetLower_apply, indep_apply, halfUnit] at hval; norm_num at hval

/-- Strict concordance separation: `Copula.indep < Copula.frechetUpper`. -/
theorem indep_lt_frechetUpper : indep < frechetUpper :=
  lt_of_le_of_ne le_top fun h ↦ by
    have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) h
    simp only [indep_apply, frechetUpper_apply, halfUnit] at hval; norm_num at hval

/-- The space of bivariate copulas is nontrivial (`frechetLower ≠ indep`). -/
instance instNontrivial : Nontrivial Copula := ⟨⟨frechetLower, indep, frechetLower_lt_indep.ne⟩⟩

/-- First-coordinate increment bound: `C(u₂, v) - C(u₁, v) ≤ u₂ - u₁` whenever `u₁ ≤ u₂`. -/
theorem sub_le_left (C : Copula) {u₁ u₂ : unitInterval} (hu : u₁ ≤ u₂) (v : unitInterval) :
    C u₂ v - C u₁ v ≤ (u₂ : ℝ) - u₁ := by
  have h := C.rectVol_nonneg hu (unitInterval.le_one' (t := v))
  rw [rectVol_def, one_right, one_right] at h; linarith

/-- `1`-Lipschitz continuity of a bivariate copula in its first argument. -/
theorem abs_sub_left (C : Copula) (u₁ u₂ v : unitInterval) :
    |C u₂ v - C u₁ v| ≤ |(u₂ : ℝ) - u₁| := by
  rcases le_total u₁ u₂ with hu | hu
  · have hu' : (0 : ℝ) ≤ (u₂ : ℝ) - u₁ := sub_nonneg.mpr hu
    rw [abs_of_nonneg (sub_nonneg.mpr (C.mono_left hu v)), abs_of_nonneg hu']
    exact C.sub_le_left hu v
  · have hu' : (0 : ℝ) ≤ (u₁ : ℝ) - u₂ := sub_nonneg.mpr hu
    rw [abs_sub_comm (C u₂ v), abs_sub_comm (u₂ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (C.mono_left hu v)), abs_of_nonneg hu']
    exact C.sub_le_left hu v

/-- `1`-Lipschitz continuity of a bivariate copula in its second argument. -/
theorem abs_sub_right (C : Copula) (u v₁ v₂ : unitInterval) :
    |C u v₂ - C u v₁| ≤ |(v₂ : ℝ) - v₁| := by
  have hle {a b : unitInterval} (hab : a ≤ b) : C u b - C u a ≤ (b : ℝ) - a := by
    have h := C.rectVol_nonneg (unitInterval.le_one' (t := u)) hab
    rw [rectVol_def, one_left, one_left] at h; linarith
  rcases le_total v₁ v₂ with hv | hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (C.mono_right u hv)),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))]; exact hle hv
  · rw [abs_sub_comm (C u v₂), abs_sub_comm (v₂ : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (C.mono_right u hv)),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))]; exact hle hv

/-- **Joint `1`-Lipschitz continuity of bivariate copulas** in the `ℓ¹` metric:
`|C(u₂, v₂) - C(u₁, v₁)| ≤ |u₂ - u₁| + |v₂ - v₁|`. -/
theorem abs_sub_le (C : Copula) (u₁ u₂ v₁ v₂ : unitInterval) :
    |C u₂ v₂ - C u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| :=
  calc
    |C u₂ v₂ - C u₁ v₁| = |(C u₂ v₂ - C u₁ v₂) + (C u₁ v₂ - C u₁ v₁)| := by ring_nf
    _ ≤ |C u₂ v₂ - C u₁ v₂| + |C u₁ v₂ - C u₁ v₁| := abs_add_le _ _
    _ ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| :=
      add_le_add (C.abs_sub_left u₁ u₂ v₂) (C.abs_sub_right u₁ v₁ v₂)

/-- Every bivariate copula is jointly continuous on `unitInterval × unitInterval`. -/
theorem continuous_uncurry (C : Copula) : Continuous (Function.uncurry C) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 : dist (q.1 : ℝ) (p.1 : ℝ) < ε / 2 := hq.1
  have h2 : dist (q.2 : ℝ) (p.2 : ℝ) < ε / 2 := hq.2
  rw [Real.dist_eq] at h1 h2 ⊢
  exact (C.abs_sub_le p.1 q.1 p.2 q.2).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Clamped extension of a bivariate copula `C` to a joint distribution function on `ℝ × ℝ` via
`Set.projIcc 0 1 zero_le_one`. -/
def cdf (C : Copula) (x y : ℝ) : ℝ :=
  C (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y)

/-- Definitional unfolding of `Copula.cdf`. -/
theorem cdf_def (C : Copula) (x y : ℝ) :
    C.cdf x y = C (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y) := (rfl)

/-- On coerced points of `unitInterval`, `C.cdf` agrees with `C`. -/
@[simp, grind =] theorem cdf_coe (C : Copula) (u v : unitInterval) : C.cdf u v = C u v := by
  rw [cdf_def, projIcc_val, projIcc_val]

/-- On `Set.Icc 0 1 ×ˢ Set.Icc 0 1`, `C.cdf` agrees with `C`. -/
theorem cdf_of_mem_Icc (C : Copula) {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    C.cdf x y = C ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [cdf_def, projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy]

/-- Groundedness of `C.cdf` for `x ≤ 0`. -/
theorem cdf_of_nonpos_left (C : Copula) {x : ℝ} (hx : x ≤ 0) (y : ℝ) : C.cdf x y = 0 := by
  rw [cdf_def, projIcc_of_le_left zero_le_one hx]; exact C.zero_left _

/-- Groundedness of `C.cdf` for `y ≤ 0`. -/
theorem cdf_of_nonpos_right (C : Copula) (x : ℝ) {y : ℝ} (hy : y ≤ 0) : C.cdf x y = 0 := by
  rw [cdf_def, projIcc_of_le_left zero_le_one hy]; exact C.zero_right _

/-- Second uniform marginal of `C.cdf` when `1 ≤ x`. -/
theorem cdf_of_one_le_left (C : Copula) {x : ℝ} (hx : 1 ≤ x) (y : ℝ) :
    C.cdf x y = Set.projIcc 0 1 zero_le_one y := by
  rw [cdf_def, projIcc_of_right_le zero_le_one hx]; exact C.one_left _

/-- First uniform marginal of `C.cdf` when `1 ≤ y`. -/
theorem cdf_of_one_le_right (C : Copula) (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    C.cdf x y = Set.projIcc 0 1 zero_le_one x := by
  rw [cdf_def, projIcc_of_right_le zero_le_one hy]; exact C.one_right _

/-- The clamped extension `C.cdf` is `1`-Lipschitz in the `ℓ¹` metric on `ℝ × ℝ`. -/
theorem abs_sub_cdf_le (C : Copula) (x₁ x₂ y₁ y₂ : ℝ) :
    |C.cdf x₂ y₂ - C.cdf x₁ y₁| ≤ |x₂ - x₁| + |y₂ - y₁| := by
  rw [cdf_def, cdf_def]
  exact (C.abs_sub_le _ _ _ _).trans (add_le_add (Set.abs_projIcc_sub_projIcc zero_le_one)
    (Set.abs_projIcc_sub_projIcc zero_le_one))

/-- The clamped extension `C.cdf` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_uncurry_cdf (C : Copula) : Continuous (Function.uncurry C.cdf) := by
  have hcomp : Function.uncurry C.cdf = Function.uncurry C ∘
      Prod.map (Set.projIcc 0 1 zero_le_one) (Set.projIcc 0 1 zero_le_one) := by
    ext ⟨x, y⟩; exact C.cdf_def x y
  rw [hcomp]
  exact C.continuous_uncurry.comp (continuous_projIcc.prodMap continuous_projIcc)

/-- Convex mixture `(1 - t) C₁ + t C₂` of two bivariate copulas for `t ∈ unitInterval`. -/
def mix (t : unitInterval) (C₁ C₂ : Copula) : Copula where
  toFun u v := (1 - (t : ℝ)) * C₁ u v + (t : ℝ) * C₂ u v
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp; ring
  one_left' v := by simp; ring
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have h₁ := C₁.rectVol_nonneg hu hv
    have h₂ := C₂.rectVol_nonneg hu hv
    rw [rectVol_def] at h₁ h₂
    have hlin :
        ((1 - (t : ℝ)) * C₁ u₂ v₂ + (t : ℝ) * C₂ u₂ v₂) -
          ((1 - (t : ℝ)) * C₁ u₂ v₁ + (t : ℝ) * C₂ u₂ v₁) -
          ((1 - (t : ℝ)) * C₁ u₁ v₂ + (t : ℝ) * C₂ u₁ v₂) +
          ((1 - (t : ℝ)) * C₁ u₁ v₁ + (t : ℝ) * C₂ u₁ v₁) =
        (1 - (t : ℝ)) * (C₁ u₂ v₂ - C₁ u₂ v₁ - C₁ u₁ v₂ + C₁ u₁ v₁) +
          (t : ℝ) * (C₂ u₂ v₂ - C₂ u₂ v₁ - C₂ u₁ v₂ + C₂ u₁ v₁) := by ring
    rw [hlin]
    exact add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) h₁)
      (mul_nonneg (unitInterval.nonneg t) h₂)

/-- Pointwise evaluation of the convex mixture `Copula.mix`. -/
@[simp, grind =] theorem mix_apply (t : unitInterval) (C₁ C₂ : Copula) (u v : unitInterval) :
    mix t C₁ C₂ u v = (1 - (t : ℝ)) * C₁ u v + (t : ℝ) * C₂ u v := (rfl)

/-- The **coordinate transpose** `C^⊤(u, v) = C(v, u)` of a bivariate copula. -/
def swap (C : Copula) : Copula where
  toFun u v := C v u
  zero_right' u := C.zero_left u
  zero_left' v := C.zero_right v
  one_right' u := C.one_left u
  one_left' v := C.one_right v
  rectVol_nonneg' _ _ _ _ hu hv := by
    have h := C.rectVol_nonneg hv hu; rw [rectVol_def] at h; linarith

/-- Pointwise evaluation of the transposed copula `Copula.swap`. -/
@[simp, grind =] theorem swap_apply (C : Copula) (u v : unitInterval) : C.swap u v = C v u := (rfl)

/-- Coordinate transposition of bivariate copulas is an involution. -/
@[simp] theorem swap_swap (C : Copula) : C.swap.swap = C := ext fun _ _ ↦ rfl

/-- The independence copula is invariant under coordinate transposition. -/
@[simp] theorem swap_indep : indep.swap = indep := by ext u v; simp [mul_comm]

/-- The Fréchet–Hoeffding upper-bound copula is invariant under coordinate transposition. -/
@[simp] theorem swap_frechetUpper : frechetUpper.swap = frechetUpper := by ext u v; simp [min_comm]

/-- The Fréchet–Hoeffding lower-bound copula is invariant under coordinate transposition. -/
@[simp] theorem swap_frechetLower : frechetLower.swap = frechetLower := by ext u v; simp [add_comm]

/-- Coordinate transposition `C ↦ C.swap` as an involutive order automorphism
(`Copula ≃o Copula`). -/
def swapOrderIso : Copula ≃o Copula where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, le_def, swap_apply]
    exact ⟨fun h u v ↦ h v u, fun h u v ↦ h v u⟩

/-- Evaluation of `Copula.swapOrderIso` agrees with `Copula.swap`. -/
@[simp] theorem swapOrderIso_apply (C : Copula) : swapOrderIso C = C.swap := (rfl)

/-- `Copula.swapOrderIso` is self-inverse. -/
@[simp] theorem swapOrderIso_symm : swapOrderIso.symm = swapOrderIso := by ext : 1; rfl

/-- The **survival copula** `Ĉ(u, v) = u + v - 1 + C(1 - u, 1 - v)`. -/
def survival (C : Copula) : Copula where
  toFun u v := (u : ℝ) + v - 1 + C (unitInterval.symm u) (unitInterval.symm v)
  zero_right' u := by simp [unitInterval.coe_symm_eq]
  zero_left' v := by simp [unitInterval.coe_symm_eq]
  one_right' u := by simp
  one_left' v := by simp
  rectVol_nonneg' _ _ _ _ hu hv := by
    have h := C.rectVol_nonneg (unitInterval.symm_le_symm.mpr hu)
      (unitInterval.symm_le_symm.mpr hv)
    rw [rectVol_def] at h; linarith

/-- Pointwise evaluation of the survival copula `Copula.survival`. -/
@[simp, grind =] theorem survival_apply (C : Copula) (u v : unitInterval) :
    C.survival u v = (u : ℝ) + v - 1 + C (unitInterval.symm u) (unitInterval.symm v) := (rfl)

/-- Survival duality on bivariate copulas is an involution. -/
@[simp] theorem survival_survival (C : Copula) : C.survival.survival = C := by
  ext u v; simp only [survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]; ring

/-- Transpose and survival duality commute: `(C.survival).swap = (C.swap).survival`. -/
theorem swap_survival (C : Copula) : C.survival.swap = C.swap.survival := by
  ext u v; simp [survival_apply]; ring

/-- The survival copula of the independence copula is the independence copula. -/
@[simp] theorem survival_indep : indep.survival = indep := by
  ext u v; simp only [survival_apply, indep_apply, unitInterval.coe_symm_eq]; ring

/-- The survival copula of the Fréchet–Hoeffding upper-bound copula is itself. -/
@[simp] theorem survival_frechetUpper : frechetUpper.survival = frechetUpper := by
  ext u v; simp only [survival_apply, frechetUpper_apply, unitInterval.coe_symm_eq]
  rcases le_total (u : ℝ) v with huv | huv
  · rw [min_eq_right (by linarith), min_eq_left huv]; ring
  · rw [min_eq_left (by linarith), min_eq_right huv]; ring

/-- The survival copula of the Fréchet–Hoeffding lower-bound copula is itself. -/
@[simp] theorem survival_frechetLower : frechetLower.survival = frechetLower := by
  ext u v; simp only [survival_apply, frechetLower_apply, unitInterval.coe_symm_eq]
  rcases le_total ((u : ℝ) + v - 1) 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

/-- Survival duality `C ↦ C.survival` as an involutive order automorphism (`Copula ≃o Copula`). -/
def survivalOrderIso : Copula ≃o Copula where
  toFun := survival
  invFun := survival
  left_inv := survival_survival
  right_inv := survival_survival
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, le_def, survival_apply]
    refine ⟨fun h u v ↦ ?_, fun h u v ↦ by linarith [h (unitInterval.symm u) (unitInterval.symm v)]⟩
    have h' := h (unitInterval.symm u) (unitInterval.symm v)
    simp only [unitInterval.symm_symm] at h'; linarith

/-- Evaluation of `Copula.survivalOrderIso` agrees with `Copula.survival`. -/
@[simp] theorem survivalOrderIso_apply (C : Copula) : survivalOrderIso C = C.survival := (rfl)

/-- `Copula.survivalOrderIso` is self-inverse. -/
@[simp] theorem survivalOrderIso_symm : survivalOrderIso.symm = survivalOrderIso := by ext : 1; rfl

end Copula

end ProbabilityTheory
