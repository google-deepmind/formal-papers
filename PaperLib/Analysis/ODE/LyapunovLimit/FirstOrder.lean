module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# First- and Second-Order Lie Derivatives and Strict Lyapunov Exclusion of Limit Points

Let `E` be a real normed vector space, `U ⊆ E` an open subset, `F : E → E` an autonomous vector
field, and `V : E → ℝ` a scalar observable. Classical Lyapunov and LaSalle arguments typically
require `U` to be forward invariant and `V` to be bounded below on `U`. When one instead wants to
rule out interior `ω`-limit points so that bounded trajectories in `U` are driven toward `∂U`,
neither forward invariance of `U` nor sign definiteness or lower boundedness of `V` is needed:

1. **Lie derivative calculus (`ODE.orbitalDeriv`, `ODE.secondOrbitalDeriv`,
   `ODE.IsForwardTrajectoryOn`)**: orbital Fréchet derivatives `V̇_F(x) = DV(x)(F(x))` and
   `V̈_F(x) = D(V̇_F)(x)(F(x))`, chain-rule differentiation along forward trajectories on `[a, ∞)`,
   `C¹` regularity of `V̇_F` when `F` is `C¹` and `V` is `C²`, and coordinate expansion on
   `Fin d → ℝ`.
2. **Local Lipschitz flow agreement (`ODE.exists_localFlow_agreement`)**: cutting off a `C¹` vector
   field `F` around `xStar ∈ U` via `TauCeti.centeredRadialRetraction` yields a globally Lipschitz
   flow `Φ` (`ODE.globalSolution`) that solves `z' = F(z)` near `(xStar, 0)` and agrees on
   `[-δ, δ]` with every forward trajectory passing near `xStar` at times `t₀ ≥ a + δ`.
3. **First-order strict Lyapunov exclusion (`ODE.not_mapClusterPt_atTop_of_orbitalDeriv_lt_zero`)**:
   if `V̇_F < 0` (or `V̇_F > 0`) on `U`, no forward trajectory in `U` admits an `ω`-limit point in
   `U`; compactly trapped tails accumulate nonempty `ω`-limit sets inside `K \ U`, and upper-bounded
   trajectories in the open positive orthant `{x : Fin d → ℝ | ∀ i, 0 < x i}` satisfy
   `lim_{t → ∞} min_i γ_i(t) = 0`.

## Main declarations

- `ODE.orbitalDeriv`, `ODE.secondOrbitalDeriv`, `ODE.IsForwardTrajectoryOn`.
- `ODE.orbitalDeriv_pi_eq_sum`, `ODE.orbitalDeriv_real`, `ODE.contDiffOn_orbitalDeriv`,
  `ODE.IsForwardTrajectoryOn.hasDerivWithinAt_comp_orbitalDeriv`,
  `ODE.IsForwardTrajectoryOn.hasDerivAt_comp_orbitalDeriv`,
  `ODE.IsForwardTrajectoryOn.hasDerivAt_comp_secondOrbitalDeriv`.
- `ODE.exists_localFlow_agreement`.
- `ODE.not_mapClusterPt_atTop_of_antitoneOn_of_orbitalDeriv_lt_zero`,
  `ODE.not_mapClusterPt_atTop_of_orbitalDeriv_lt_zero`,
  `ODE.not_mapClusterPt_atTop_of_orbitalDeriv_gt_zero`,
  `ODE.exists_mapClusterPt_sdiff_of_orbitalDeriv_lt_zero`,
  `ODE.exists_mapClusterPt_sdiff_of_orbitalDeriv_gt_zero`.
- `ODE.tendsto_inf_atTop_zero_of_not_mapClusterPt_posOrthant`,
  `ODE.tendsto_inf_atTop_zero_of_orbitalDeriv_lt_zero`,
  `ODE.tendsto_inf_atTop_zero_of_orbitalDeriv_gt_zero`.

## References

* Naghmeh Akhavan, James A. Yorke, *Extinction of multiple populations and a team of Die-out
  Lyapunov functions*, arXiv:2203.01432 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Filter NNReal Topology

namespace ODE

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First Lie (orbital) derivative of a scalar function `V : E → ℝ` along a vector field
`F : E → E` at `x : E`, given by `fderiv ℝ V x (F x)` (taking the value `0` if `V` is not Fréchet
differentiable at `x`). -/
noncomputable def orbitalDeriv (V : E → ℝ) (F : E → E) (x : E) : ℝ :=
  fderiv ℝ V x (F x)

/-- Defining formula for `ODE.orbitalDeriv`. -/
theorem orbitalDeriv_def (V : E → ℝ) (F : E → E) (x : E) :
    orbitalDeriv V F x = fderiv ℝ V x (F x) := by
  rfl

@[simp, grind =]
theorem orbitalDeriv_zero_left (F : E → E) (x : E) :
    orbitalDeriv (0 : E → ℝ) F x = 0 := by
  simp [orbitalDeriv_def]

@[simp, grind =]
theorem orbitalDeriv_zero_right (V : E → ℝ) (x : E) :
    orbitalDeriv V (0 : E → E) x = 0 := by
  simp [orbitalDeriv_def]

@[simp]
theorem orbitalDeriv_const (c : ℝ) (F : E → E) (x : E) :
    orbitalDeriv (fun _ ↦ c) F x = 0 := by
  simp [orbitalDeriv_def]

/-- Negating the scalar observable negates its first Lie derivative everywhere. -/
@[simp, grind =]
theorem orbitalDeriv_neg (V : E → ℝ) (F : E → E) (x : E) :
    orbitalDeriv (-V) F x = -orbitalDeriv V F x := by
  simp [orbitalDeriv_def, fderiv_neg]

@[simp]
theorem orbitalDeriv_fun_neg (V : E → ℝ) (F : E → E) (x : E) :
    orbitalDeriv (fun y ↦ -V y) F x = -orbitalDeriv V F x := by
  simp [orbitalDeriv_def]

/-- Scaling a scalar observable by `c : ℝ` scales its first Lie derivative by `c` everywhere. -/
@[simp, grind =]
theorem orbitalDeriv_smul (c : ℝ) (V : E → ℝ) (F : E → E) (x : E) :
    orbitalDeriv (c • V) F x = c * orbitalDeriv V F x := by
  have h := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := V) c) x
  simp [orbitalDeriv_def, h]

/-- Multiplying a scalar observable pointwise by a constant `c : ℝ` multiplies its first Lie
derivative by `c` everywhere. -/
@[simp, grind =_]
theorem orbitalDeriv_const_mul (c : ℝ) (V : E → ℝ) (F : E → E) (x : E) :
    orbitalDeriv (fun y ↦ c * V y) F x = c * orbitalDeriv V F x :=
  orbitalDeriv_smul c V F x

/-- At a point `x` where both `V` and `W` are Fréchet differentiable, the first Lie derivative of
`V + W` equals the sum of their first Lie derivatives. -/
theorem orbitalDeriv_add {V W : E → ℝ} (F : E → E) {x : E}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    orbitalDeriv (V + W) F x = orbitalDeriv V F x + orbitalDeriv W F x := by
  simp [orbitalDeriv_def, fderiv_add hV hW]

/-- At a point `x` where both `V` and `W` are Fréchet differentiable, the first Lie derivative of
`V - W` equals the difference of their first Lie derivatives. -/
theorem orbitalDeriv_sub {V W : E → ℝ} (F : E → E) {x : E}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    orbitalDeriv (V - W) F x = orbitalDeriv V F x - orbitalDeriv W F x := by
  simp [sub_eq_add_neg, orbitalDeriv_add F hV hW.neg]

/-- Second Lie (iterated orbital) derivative of `V : E → ℝ` along `F : E → E` at `x : E`, given by
`fderiv ℝ (orbitalDeriv V F) x (F x)`. -/
noncomputable def secondOrbitalDeriv (V : E → ℝ) (F : E → E) (x : E) : ℝ :=
  fderiv ℝ (orbitalDeriv V F) x (F x)

/-- Defining formula for `ODE.secondOrbitalDeriv`. -/
theorem secondOrbitalDeriv_def (V : E → ℝ) (F : E → E) (x : E) :
    secondOrbitalDeriv V F x = fderiv ℝ (orbitalDeriv V F) x (F x) := by
  rfl

/-- The second Lie derivative of `V` along `F` is the first Lie derivative of `orbitalDeriv V F`
along `F`. -/
theorem secondOrbitalDeriv_eq_orbitalDeriv_orbitalDeriv (V : E → ℝ) (F : E → E) (x : E) :
    secondOrbitalDeriv V F x = orbitalDeriv (orbitalDeriv V F) F x := by
  rfl

@[simp, grind =]
theorem secondOrbitalDeriv_zero_left (F : E → E) (x : E) :
    secondOrbitalDeriv (0 : E → ℝ) F x = 0 := by
  have h : orbitalDeriv (0 : E → ℝ) F = 0 := by ext y; simp
  simp [secondOrbitalDeriv_def, h]

@[simp, grind =]
theorem secondOrbitalDeriv_zero_right (V : E → ℝ) (x : E) :
    secondOrbitalDeriv V (0 : E → E) x = 0 := by
  simp [secondOrbitalDeriv_def]

@[simp]
theorem secondOrbitalDeriv_const (c : ℝ) (F : E → E) (x : E) :
    secondOrbitalDeriv (fun _ ↦ c) F x = 0 := by
  have h : orbitalDeriv (fun _ : E ↦ c) F = 0 := by ext y; simp
  simp [secondOrbitalDeriv_def, h]

/-- Negating the scalar observable negates its second Lie derivative everywhere. -/
@[simp, grind =]
theorem secondOrbitalDeriv_neg (V : E → ℝ) (F : E → E) (x : E) :
    secondOrbitalDeriv (-V) F x = -secondOrbitalDeriv V F x := by
  have h : orbitalDeriv (-V) F = -orbitalDeriv V F := by ext y; exact orbitalDeriv_neg V F y
  rw [secondOrbitalDeriv_eq_orbitalDeriv_orbitalDeriv, h, orbitalDeriv_neg,
    ← secondOrbitalDeriv_eq_orbitalDeriv_orbitalDeriv]

@[simp]
theorem secondOrbitalDeriv_fun_neg (V : E → ℝ) (F : E → E) (x : E) :
    secondOrbitalDeriv (fun y ↦ -V y) F x = -secondOrbitalDeriv V F x :=
  secondOrbitalDeriv_neg V F x

@[simp, grind =]
theorem secondOrbitalDeriv_smul (c : ℝ) (V : E → ℝ) (F : E → E) (x : E) :
    secondOrbitalDeriv (c • V) F x = c * secondOrbitalDeriv V F x := by
  have h : orbitalDeriv (c • V) F = c • orbitalDeriv V F := by
    ext y
    exact orbitalDeriv_smul c V F y
  rw [secondOrbitalDeriv_eq_orbitalDeriv_orbitalDeriv, h, orbitalDeriv_smul,
    ← secondOrbitalDeriv_eq_orbitalDeriv_orbitalDeriv]

@[simp, grind =_]
theorem secondOrbitalDeriv_const_mul (c : ℝ) (V : E → ℝ) (F : E → E) (x : E) :
    secondOrbitalDeriv (fun y ↦ c * V y) F x = c * secondOrbitalDeriv V F x :=
  secondOrbitalDeriv_smul c V F x

/-- A curve `γ : ℝ → E` is a forward trajectory of the autonomous vector field `F : E → E` in
`U : Set E` starting at time `a : ℝ` if for every `t ≥ a`, `γ t ∈ U` and `γ` has derivative
`F (γ t)` within `[a, ∞)` at `t`. -/
def IsForwardTrajectoryOn (F : E → E) (U : Set E) (a : ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ≥ a, γ t ∈ U ∧ HasDerivWithinAt γ (F (γ t)) (Ici a) t

/-- Defining formula for `ODE.IsForwardTrajectoryOn`. -/
theorem isForwardTrajectoryOn_def (F : E → E) (U : Set E) (a : ℝ) (γ : ℝ → E) :
    IsForwardTrajectoryOn F U a γ =
      (∀ t ≥ a, γ t ∈ U ∧ HasDerivWithinAt γ (F (γ t)) (Ici a) t) := by
  rfl

@[simp, grind =]
theorem isForwardTrajectoryOn_iff {F : E → E} {U : Set E} {a : ℝ} {γ : ℝ → E} :
    IsForwardTrajectoryOn F U a γ ↔
      ∀ t ≥ a, γ t ∈ U ∧ HasDerivWithinAt γ (F (γ t)) (Ici a) t := by
  rfl

/-- A forward trajectory of `F` in `U` starting at `a` remains in `U` at every time `t ≥ a`. -/
theorem IsForwardTrajectoryOn.mem {F : E → E} {U : Set E} {a : ℝ} {γ : ℝ → E}
    (hγ : IsForwardTrajectoryOn F U a γ) {t : ℝ} (ht : a ≤ t) :
    γ t ∈ U :=
  (hγ t ht).1

/-- A forward trajectory of `F` in `U` starting at `a` has derivative `F (γ t)` within `[a, ∞)` at
every `t ≥ a`. -/
theorem IsForwardTrajectoryOn.hasDerivWithinAt {F : E → E} {U : Set E} {a : ℝ} {γ : ℝ → E}
    (hγ : IsForwardTrajectoryOn F U a γ) {t : ℝ} (ht : a ≤ t) :
    HasDerivWithinAt γ (F (γ t)) (Ici a) t :=
  (hγ t ht).2

/-- At every strictly interior time `t > a`, a forward trajectory starting at `a` has two-sided
derivative `F (γ t)`. -/
theorem IsForwardTrajectoryOn.hasDerivAt {F : E → E} {U : Set E} {a : ℝ} {γ : ℝ → E}
    (hγ : IsForwardTrajectoryOn F U a γ) {t : ℝ} (ht : a < t) :
    HasDerivAt γ (F (γ t)) t :=
  (hγ.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- A forward trajectory starting at `a` is continuous on `[a, ∞)`. -/
theorem IsForwardTrajectoryOn.continuousOn {F : E → E} {U : Set E} {a : ℝ} {γ : ℝ → E}
    (hγ : IsForwardTrajectoryOn F U a γ) :
    ContinuousOn γ (Ici a) :=
  fun _ ht ↦ (hγ.hasDerivWithinAt ht).continuousWithinAt

/-- Any curve staying in `U` on `[a, ∞)` with two-sided derivative `F (γ t)` for all `t ≥ a` is a
forward trajectory on `[a, ∞)`. -/
theorem IsForwardTrajectoryOn.of_hasDerivAt {F : E → E} {U : Set E} {a : ℝ} {γ : ℝ → E}
    (hmem : ∀ t ≥ a, γ t ∈ U) (hderiv : ∀ t ≥ a, HasDerivAt γ (F (γ t)) t) :
    IsForwardTrajectoryOn F U a γ :=
  fun t ht ↦ ⟨hmem t ht, (hderiv t ht).hasDerivWithinAt⟩

/-- Enlarging the ambient target set preserves `ODE.IsForwardTrajectoryOn`. -/
theorem IsForwardTrajectoryOn.mono_set {F : E → E} {U U' : Set E} {a : ℝ} {γ : ℝ → E}
    (hγ : IsForwardTrajectoryOn F U a γ) (hUU' : U ⊆ U') :
    IsForwardTrajectoryOn F U' a γ :=
  fun _ ht ↦ ⟨hUU' (hγ.mem ht), hγ.hasDerivWithinAt ht⟩

/-- Advancing the initial time from `a` to `b ≥ a` preserves `ODE.IsForwardTrajectoryOn`. -/
theorem IsForwardTrajectoryOn.mono_time {F : E → E} {U : Set E} {a b : ℝ} {γ : ℝ → E}
    (hγ : IsForwardTrajectoryOn F U a γ) (hab : a ≤ b) :
    IsForwardTrajectoryOn F U b γ :=
  fun _ ht ↦
    ⟨hγ.mem (hab.trans ht), (hγ.hasDerivWithinAt (hab.trans ht)).mono (Ici_subset_Ici.mpr hab)⟩

/-- Translating time by `s : ℝ` carries a forward trajectory starting at `a` to a forward
trajectory starting at `a - s`. -/
theorem IsForwardTrajectoryOn.shift {F : E → E} {U : Set E} {a : ℝ} {γ : ℝ → E}
    (hγ : IsForwardTrajectoryOn F U a γ) (s : ℝ) :
    IsForwardTrajectoryOn F U (a - s) (fun t ↦ γ (t + s)) := by
  intro t ht
  have hts : a ≤ t + s := by linarith
  refine ⟨hγ.mem hts, ?_⟩
  have hmap : MapsTo (fun u : ℝ ↦ u + s) (Ici (a - s)) (Ici a) := fun u hu ↦ by
    simp only [mem_Ici] at hu ⊢
    linarith
  simpa [Function.comp_def] using
    (hγ.hasDerivWithinAt hts).scomp t ((hasDerivAt_id t).add_const s).hasDerivWithinAt hmap

/-- Along a forward trajectory `γ` of `F` in an open set `U` starting at `a`, a scalar function `V`
that is Fréchet differentiable on `U` satisfies `(V ∘ γ)' = orbitalDeriv V F (γ t)` within `[a, ∞)`
at every `t ≥ a`. -/
theorem IsForwardTrajectoryOn.hasDerivWithinAt_comp_orbitalDeriv {F : E → E} {U : Set E} {a : ℝ}
    {γ : ℝ → E} (hγ : IsForwardTrajectoryOn F U a γ) {V : E → ℝ} (hU : IsOpen U)
    (hV : DifferentiableOn ℝ V U) {t : ℝ} (ht : a ≤ t) :
    HasDerivWithinAt (V ∘ γ) (orbitalDeriv V F (γ t)) (Ici a) t :=
  (hV.differentiableAt (hU.mem_nhds (hγ.mem ht))).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ.hasDerivWithinAt ht)

/-- Along a forward trajectory `γ` of `F` in an open set `U` starting at `a`, a scalar function `V`
that is Fréchet differentiable on `U` has two-sided derivative `orbitalDeriv V F (γ t)` at every
`t > a`. -/
theorem IsForwardTrajectoryOn.hasDerivAt_comp_orbitalDeriv {F : E → E} {U : Set E} {a : ℝ}
    {γ : ℝ → E} (hγ : IsForwardTrajectoryOn F U a γ) {V : E → ℝ} (hU : IsOpen U)
    (hV : DifferentiableOn ℝ V U) {t : ℝ} (ht : a < t) :
    HasDerivAt (V ∘ γ) (orbitalDeriv V F (γ t)) t :=
  (hγ.hasDerivWithinAt_comp_orbitalDeriv hU hV ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- On an open subset `U ⊆ E`, if `F` is `C¹` on `U` and `V` is `C²` on `U`, then
`orbitalDeriv V F` is `C¹` on `U`. -/
theorem contDiffOn_orbitalDeriv {U : Set E} {F : E → E} {V : E → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hV : ContDiffOn ℝ 2 V U) :
    ContDiffOn ℝ 1 (orbitalDeriv V F) U :=
  (hV.fderiv_of_isOpen hU (by norm_num)).clm_apply hF

/-- Along a forward trajectory `γ` of a `C¹` vector field `F` in an open set `U` starting at `a`, if
`V` is `C²` on `U`, then `orbitalDeriv V F ∘ γ` has derivative `secondOrbitalDeriv V F (γ t)` within
`[a, ∞)` at every `t ≥ a`. -/
theorem IsForwardTrajectoryOn.hasDerivWithinAt_comp_secondOrbitalDeriv {F : E → E} {U : Set E}
    {a : ℝ} {γ : ℝ → E} (hγ : IsForwardTrajectoryOn F U a γ) {V : E → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hV : ContDiffOn ℝ 2 V U) {t : ℝ} (ht : a ≤ t) :
    HasDerivWithinAt (orbitalDeriv V F ∘ γ) (secondOrbitalDeriv V F (γ t)) (Ici a) t :=
  hγ.hasDerivWithinAt_comp_orbitalDeriv hU
    ((contDiffOn_orbitalDeriv hU hF hV).differentiableOn one_ne_zero) ht

/-- Along a forward trajectory `γ` of a `C¹` vector field `F` in an open set `U` starting at `a`, if
`V` is `C²` on `U`, then `orbitalDeriv V F ∘ γ` has two-sided derivative
`secondOrbitalDeriv V F (γ t)` at every `t > a`. -/
theorem IsForwardTrajectoryOn.hasDerivAt_comp_secondOrbitalDeriv {F : E → E} {U : Set E} {a : ℝ}
    {γ : ℝ → E} (hγ : IsForwardTrajectoryOn F U a γ) {V : E → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hV : ContDiffOn ℝ 2 V U) {t : ℝ} (ht : a < t) :
    HasDerivAt (orbitalDeriv V F ∘ γ) (secondOrbitalDeriv V F (γ t)) t :=
  (hγ.hasDerivWithinAt_comp_secondOrbitalDeriv hU hF hV ht.le).hasDerivAt (Ici_mem_nhds ht)

end Calculus

section Coordinate

/-- Coordinate expansion of the first Lie derivative on `Fin d → ℝ` in the standard basis
`Pi.single i 1`. -/
theorem orbitalDeriv_pi_eq_sum {d : ℕ} (V : (Fin d → ℝ) → ℝ) (F : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) :
    orbitalDeriv V F x = ∑ i : Fin d, fderiv ℝ V x (Pi.single i 1) * F x i := by
  have hx : F x = ∑ i : Fin d, F x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [orbitalDeriv_def, hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- On `ℝ`, the first Lie derivative of `V : ℝ → ℝ` along `F : ℝ → ℝ` equals `deriv V x * F x`. -/
theorem orbitalDeriv_real (V F : ℝ → ℝ) (x : ℝ) :
    orbitalDeriv V F x = deriv V x * F x := by
  rw [orbitalDeriv_def, fderiv_eq_deriv_mul]

end Coordinate

section CompleteSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local Lipschitz extension and forward-trajectory flow agreement around an interior point
`xStar ∈ U` for a `C¹` vector field `F` on an open subset `U` of a real Banach space `E`. -/
theorem exists_localFlow_agreement {U : Set E} {F : E → E} {xStar : E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) (hx : xStar ∈ U) :
    ∃ (r r₀ δ : ℝ) (Φ : E → ℝ → E),
      0 < r ∧ 0 < r₀ ∧ r₀ < r ∧ 0 < δ ∧
      closedBall xStar r ⊆ U ∧
      Continuous (fun p : E × ℝ ↦ Φ p.1 p.2) ∧
      (∀ y, Φ y 0 = y) ∧
      (∀ y t s, Φ y (t + s) = Φ (Φ y t) s) ∧
      (∀ y ∈ ball xStar r₀, ∀ s ∈ Icc (-δ) δ,
        Φ y s ∈ ball xStar r ∧ HasDerivAt (Φ y) (F (Φ y s)) s) ∧
      (∀ {a : ℝ} {γ : ℝ → E}, IsForwardTrajectoryOn F U a γ →
        ∀ t₀ ≥ a + δ, γ t₀ ∈ ball xStar r₀ →
        ∀ s ∈ Icc (-δ) δ, γ (t₀ + s) = Φ (γ t₀) s) := by
  obtain ⟨K, t, ht, hFt⟩ := (hF.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem ht (hU.mem_nhds hx))
  have hrU : closedBall xStar r ⊆ U := fun y hy ↦ (hrt hy).2
  have hFlip : LipschitzOnWith K F (closedBall xStar r) := hFt.mono fun y hy ↦ (hrt hy).1
  let g : E → E := F ∘ TauCeti.centeredRadialRetraction xStar r
  have hgK : LipschitzWith (K * 2) g := hFlip.comp_centeredRadialRetraction hr.le
  have hgF : ∀ {y : E}, y ∈ closedBall xStar r → g y = F y := fun hy ↦ by
    dsimp only [g, Function.comp_apply]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall hy]
  let Φ : E → ℝ → E := ODE.globalSolution g hgK
  have hΦ_cont : Continuous fun p : E × ℝ ↦ Φ p.1 p.2 :=
    (ODE.continuous_globalSolution g hgK).comp continuous_swap
  have hΦ0 : Φ xStar 0 ∈ ball xStar (r / 2) := by
    simpa only [Φ, ODE.globalSolution_zero] using mem_ball_self (half_pos hr)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp
    ((hΦ_cont.continuousAt (x := (xStar, 0))).preimage_mem_nhds (isOpen_ball.mem_nhds hΦ0))
  let r₀ : ℝ := min ε₀ (r / 2)
  let δ : ℝ := ε₀ / 2
  have hr₀_pos : 0 < r₀ := lt_min hε₀ (half_pos hr)
  have hr₀_lt : r₀ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hδ_pos : 0 < δ := half_pos hε₀
  have hΦ_in : ∀ {y : E} {s : ℝ}, y ∈ ball xStar r₀ → s ∈ Icc (-δ) δ →
      Φ y s ∈ ball xStar (r / 2) := by
    intro y s hy hs
    refine @hball (y, s) ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(mem_ball.mp hy).trans_le (min_le_left _ _), ?_⟩
    rw [Real.dist_0_eq_abs]
    exact (abs_le.mpr hs).trans_lt (half_lt_self hε₀)
  have hΦ_ball : ∀ y ∈ ball xStar r₀, ∀ s ∈ Icc (-δ) δ,
      Φ y s ∈ ball xStar r ∧ HasDerivAt (Φ y) (F (Φ y s)) s := by
    intro y hy s hs
    have hmem : Φ y s ∈ ball xStar r :=
      ball_subset_ball (half_lt_self hr).le (hΦ_in hy hs)
    refine ⟨hmem, ?_⟩
    rw [← hgF (ball_subset_closedBall hmem)]
    exact ODE.hasDerivAt_globalSolution g hgK y s
  refine ⟨r, r₀, δ, Φ, hr, hr₀_pos, hr₀_lt, hδ_pos, hrU, hΦ_cont,
    fun y ↦ ODE.globalSolution_zero g hgK y,
    fun y t₁ s ↦ ODE.globalSolution_add g hgK y t₁ s, hΦ_ball, ?_⟩
  intro a γ hγ t₀ ht₀ hγ₀
  let I : Set ℝ := Icc (-δ) δ
  have hγ_cont : Continuous fun s : ↥I ↦ γ (t₀ + s.val) := by
    refine hγ.continuousOn.comp_continuous (continuous_const.add continuous_subtypeVal) ?_
    intro s
    simp only [mem_Ici]
    linarith [s.property.1]
  have hΦ_sub_cont : Continuous fun s : ↥I ↦ Φ (γ t₀) s.val :=
    (ODE.continuous_globalSolution_apply g hgK (γ t₀)).comp continuous_subtypeVal
  let S : Set ↥I := {s : ↥I | γ (t₀ + s.val) = Φ (γ t₀) s.val}
  have hS_closed : IsClosed S := isClosed_eq hγ_cont hΦ_sub_cont
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    have hs₀_mem : γ (t₀ + s₀.val) ∈ ball xStar r := by
      have hchange : γ (t₀ + s₀.val) = Φ (γ t₀) s₀.val := hs₀
      rw [hchange]
      exact (hΦ_ball (γ t₀) hγ₀ s₀.val s₀.property).1
    obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hγ_cont) s₀ hs₀_mem
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    refine ⟨ε', hε', fun s hs ↦ ?_⟩
    let a₁ : ℝ := max (-δ) (s₀.val - ε')
    let b₁ : ℝ := min δ (s₀.val + ε')
    have ha₁_le : a₁ ≤ s₀.val := max_le s₀.property.1 (by linarith)
    have hb₁_ge : s₀.val ≤ b₁ := le_min s₀.property.2 (by linarith)
    have hu_in_ball : ∀ u ∈ Icc a₁ b₁, γ (t₀ + u) ∈ closedBall xStar r := by
      intro u hu
      have huI : u ∈ I := ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
      have hudist : dist (⟨u, huI⟩ : ↥I) s₀ < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have h1 : s₀.val - ε' ≤ u := (le_max_right (-δ) (s₀.val - ε')).trans hu.1
        have h2 : u ≤ s₀.val + ε' := hu.2.trans (min_le_right δ (s₀.val + ε'))
        dsimp only [ε'] at h1 h2
        exact ⟨by linarith, by linarith⟩
      exact ball_subset_closedBall (hε_ball hudist)
    have hγ_u_cont : ContinuousOn (fun u ↦ γ (t₀ + u)) (Icc a₁ b₁) := by
      refine hγ.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
      intro u hu
      simp only [mem_Ici]
      linarith [(le_max_left (-δ) (s₀.val - ε')).trans hu.1]
    have hleft : EqOn (fun u ↦ γ (t₀ + u)) (Φ (γ t₀)) (Icc a₁ s₀.val) := by
      refine ODE_solution_unique_of_mem_Icc_left (v := fun _ z ↦ g z) (s := fun _ ↦ univ)
        (fun _ _ ↦ hgK.lipschitzOnWith)
        (hγ_u_cont.mono (Icc_subset_Icc_right hb₁_ge)) ?_ (fun _ _ ↦ mem_univ _)
        (ODE.continuous_globalSolution_apply g hgK (γ t₀)).continuousOn
        (fun u _ ↦ (ODE.hasDerivAt_globalSolution g hgK (γ t₀) u).hasDerivWithinAt)
        (fun _ _ ↦ mem_univ _) hs₀
      intro u hu
      have htu : a < t₀ + u := by linarith [le_max_left (-δ) (s₀.val - ε'), hu.1]
      have hd : HasDerivAt (fun v ↦ γ (t₀ + v)) (F (γ (t₀ + u))) u := by
        simpa [Function.comp_def] using
          (hγ.hasDerivAt htu).scomp u ((hasDerivAt_id u).const_add t₀)
      rw [← hgF (hu_in_ball u ⟨hu.1.le, hu.2.trans hb₁_ge⟩)] at hd
      exact hd.hasDerivWithinAt
    have hright : EqOn (fun u ↦ γ (t₀ + u)) (Φ (γ t₀)) (Icc s₀.val b₁) := by
      refine ODE_solution_unique (v := fun _ z ↦ g z) (fun _ ↦ hgK)
        (hγ_u_cont.mono (Icc_subset_Icc_left ha₁_le)) ?_
        (ODE.continuous_globalSolution_apply g hgK (γ t₀)).continuousOn
        (fun u _ ↦ (ODE.hasDerivAt_globalSolution g hgK (γ t₀) u).hasDerivWithinAt) hs₀
      intro u hu
      have htu : a ≤ t₀ + u := by linarith [s₀.property.1, hu.1]
      have hmap : MapsTo (fun v : ℝ ↦ t₀ + v) (Ici u) (Ici a) := fun v hv ↦ by
        simp only [mem_Ici] at hv ⊢
        linarith
      have hd : HasDerivWithinAt (fun v ↦ γ (t₀ + v)) (F (γ (t₀ + u))) (Ici u) u := by
        simpa [Function.comp_def] using (hγ.hasDerivWithinAt htu).scomp u
          ((hasDerivAt_id u).const_add t₀).hasDerivWithinAt hmap
      rwa [← hgF (hu_in_ball u ⟨ha₁_le.trans hu.1, hu.2.le⟩)] at hd
    have hs_dist : |s.val - s₀.val| < ε' := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hs
    rcases le_total s.val s₀.val with hle | hge
    · exact hleft ⟨max_le s.property.1 (by linarith [abs_lt.mp hs_dist]), hle⟩
    · exact hright ⟨hge, le_min s.property.2 (by linarith [abs_lt.mp hs_dist])⟩
  have hpre : PreconnectedSpace ↥I := Subtype.preconnectedSpace isPreconnected_Icc
  have h0_mem : (⟨0, ⟨by linarith, by linarith⟩⟩ : ↥I) ∈ S := by
    simp [S, Φ]
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0_mem⟩
  intro s hs
  exact Set.eq_univ_iff_forall.mp hS_univ ⟨s, hs⟩

/-- Tail-monotone cluster-point obstruction: if `V ∘ γ` is antitone on `[T, ∞)` with `T ≥ a` and
`orbitalDeriv V F < 0` on an open neighborhood `W ⊆ U` of `xStar`, then `xStar` is not an `ω`-limit
point of `γ` as `t → ∞`. -/
theorem not_mapClusterPt_atTop_of_antitoneOn_of_orbitalDeriv_lt_zero {U W : Set E} {F : E → E}
    {V : E → ℝ} {γ : ℝ → E} {a T : ℝ} {xStar : E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hV : DifferentiableOn ℝ V U) (hγ : IsForwardTrajectoryOn F U a γ) (haT : a ≤ T)
    (hanti : AntitoneOn (V ∘ γ) (Ici T)) (hW : IsOpen W) (hWU : W ⊆ U) (hxW : xStar ∈ W)
    (hneg : ∀ y ∈ W, orbitalDeriv V F y < 0) :
    ¬ MapClusterPt xStar atTop γ := by
  intro hcl
  have hγT : IsForwardTrajectoryOn F U T γ := hγ.mono_time haT
  have hxU : xStar ∈ U := hWU hxW
  obtain ⟨r, r₀, δ₀, Φ, _, hr₀_pos, _, hδ₀_pos, _, hΦ_cont, hΦ_zero, _, hΦ_sol, hΦ_agree⟩ :=
    exists_localFlow_agreement hU hF hxU
  have hΦx_cont : Continuous (Φ xStar) := hΦ_cont.comp (Continuous.prodMk_right xStar)
  have hΦx0 : Φ xStar 0 ∈ W := by rwa [hΦ_zero]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_W⟩ := Metric.mem_nhds_iff.mp
    (hΦx_cont.continuousAt.preimage_mem_nhds (hW.mem_nhds hΦx0))
  let δ : ℝ := min δ₀ (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hδ₁_pos)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hΦx_W : ∀ s ∈ Icc 0 δ, Φ xStar s ∈ W := by
    intro s hs
    apply hδ₁_W
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos))
  have hVΦ_deriv : ∀ s ∈ Icc 0 δ, HasDerivAt (fun u ↦ V (Φ xStar u))
      (orbitalDeriv V F (Φ xStar s)) s := by
    intro s hs
    have hs_Icc : s ∈ Icc (-δ₀) δ₀ := ⟨by linarith [hs.1], hs.2.trans hδ_le⟩
    have hVs : DifferentiableAt ℝ V (Φ xStar s) :=
      hV.differentiableAt (hU.mem_nhds (hWU (hΦx_W s hs)))
    exact hVs.hasFDerivAt.comp_hasDerivAt s (hΦ_sol xStar (mem_ball_self hr₀_pos) s hs_Icc).2
  have hVΦ_cont : ContinuousOn (fun u ↦ V (Φ xStar u)) (Icc 0 δ) :=
    fun s hs ↦ (hVΦ_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ V (Φ xStar u))
    (fun u ↦ orbitalDeriv V F (Φ xStar u)) hδ_pos hVΦ_cont
    (fun s hs ↦ hVΦ_deriv s (Ioo_subset_Icc_self hs))
  have hdrop : V (Φ xStar δ) < V xStar := by
    have hc_neg : orbitalDeriv V F (Φ xStar c) < 0 := hneg _ (hΦx_W c (Ioo_subset_Icc_self hc))
    rw [hc_eq, hΦ_zero, sub_zero, div_lt_iff₀ hδ_pos, zero_mul] at hc_neg
    linarith
  let ε : ℝ := (V xStar - V (Φ xStar δ)) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hV_contAt_xStar : ContinuousAt V xStar :=
    (hV.differentiableAt (hU.mem_nhds hxU)).continuousAt
  have hV_cl : MapClusterPt (V xStar) atTop (V ∘ γ) := hcl.continuousAt_comp hV_contAt_xStar
  have hV_lower : ∀ t ≥ T, V xStar ≤ V (γ t) := by
    intro t₁ ht₁
    by_contra! hlt
    let η : ℝ := (V xStar - V (γ t₁)) / 2
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    have hfreq := mapClusterPt_iff_frequently.mp hV_cl _ (ball_mem_nhds (V xStar) hη_pos)
    obtain ⟨t₂, ht₁₂, ht₂_ball⟩ := frequently_atTop.mp hfreq t₁
    have hle : V (γ t₂) ≤ V (γ t₁) := hanti ht₁ (ht₁.trans ht₁₂) ht₁₂
    rw [mem_ball, Real.dist_eq, abs_lt] at ht₂_ball
    dsimp only [Function.comp_apply, η] at ht₂_ball
    linarith
  have hVΦ_y_contAt : ContinuousAt (fun y ↦ V (Φ y δ)) xStar := by
    have hV_at : ContinuousAt V (Φ xStar δ) :=
      (hV.differentiableAt (hU.mem_nhds (hWU (hΦx_W δ ⟨hδ_pos.le, le_rfl⟩)))).continuousAt
    have hΦy_cont : Continuous fun y ↦ Φ y δ :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const)
    exact ContinuousAt.comp (f := fun y ↦ Φ y δ) hV_at hΦy_cont.continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hVΦ_y_contAt.preimage_mem_nhds (ball_mem_nhds (V (Φ xStar δ)) hε_pos))
  let r₂ : ℝ := min r₀ r₁
  have hr₂_pos : 0 < r₂ := lt_min hr₀_pos hr₁_pos
  have hfreq_γ := mapClusterPt_iff_frequently.mp hcl _ (ball_mem_nhds xStar hr₂_pos)
  obtain ⟨t₀, ht₀_T, ht₀_ball⟩ := frequently_atTop.mp hfreq_γ (T + δ₀)
  have hγ₀_r₀ : γ t₀ ∈ ball xStar r₀ :=
    ball_subset_ball (min_le_left _ _) ht₀_ball
  have hγ₀_r₁ : γ t₀ ∈ ball xStar r₁ :=
    ball_subset_ball (min_le_right _ _) ht₀_ball
  have hagree : γ (t₀ + δ) = Φ (γ t₀) δ :=
    hΦ_agree hγT t₀ ht₀_T hγ₀_r₀ δ ⟨by linarith, hδ_le⟩
  have hlow : V xStar ≤ V (γ (t₀ + δ)) := hV_lower (t₀ + δ) (by linarith)
  have hhigh : V (Φ (γ t₀) δ) < V (Φ xStar δ) + ε := by
    have hd := hr₁_ball hγ₀_r₁
    rw [mem_preimage, mem_ball, Real.dist_eq, abs_lt] at hd
    linarith
  rw [hagree] at hlow
  dsimp only [ε] at hhigh
  linarith

/-- First-order strict Lyapunov exclusion (`V̇_F < 0`): if `F` is `C¹` on an open set `U ⊆ E` in a
real Banach space and `V` is Fréchet differentiable on `U` with `orbitalDeriv V F x < 0` for all
`x ∈ U`, then no point `xStar ∈ U` is an `ω`-limit point of any forward trajectory of `F` in `U`. -/
theorem not_mapClusterPt_atTop_of_orbitalDeriv_lt_zero {U : Set E} {F : E → E} {V : E → ℝ}
    {γ : ℝ → E} {a : ℝ} {xStar : E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hV : DifferentiableOn ℝ V U) (hneg : ∀ x ∈ U, orbitalDeriv V F x < 0)
    (hγ : IsForwardTrajectoryOn F U a γ) (hx : xStar ∈ U) :
    ¬ MapClusterPt xStar atTop γ := by
  have hVγ_cont : ContinuousOn (V ∘ γ) (Ici a) :=
    fun _ ht ↦ (hγ.hasDerivWithinAt_comp_orbitalDeriv hU hV ht).continuousWithinAt
  have hanti : AntitoneOn (V ∘ γ) (Ici a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) hVγ_cont
      (fun _ ht ↦ (hγ.hasDerivWithinAt_comp_orbitalDeriv hU hV
        (interior_subset ht)).mono interior_subset)
      (fun _ ht ↦ (hneg _ (hγ.mem (interior_subset ht))).le)
  exact not_mapClusterPt_atTop_of_antitoneOn_of_orbitalDeriv_lt_zero hU hF hV hγ le_rfl hanti hU
    Subset.rfl hx hneg

/-- First-order strict Lyapunov exclusion (`V̇_F > 0`): if `F` is `C¹` on an open set `U ⊆ E` in a
real Banach space and `V` is Fréchet differentiable on `U` with `0 < orbitalDeriv V F x` for all
`x ∈ U`, then no point `xStar ∈ U` is an `ω`-limit point of any forward trajectory of `F` in `U`. -/
theorem not_mapClusterPt_atTop_of_orbitalDeriv_gt_zero {U : Set E} {F : E → E} {V : E → ℝ}
    {γ : ℝ → E} {a : ℝ} {xStar : E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hV : DifferentiableOn ℝ V U) (hpos : ∀ x ∈ U, 0 < orbitalDeriv V F x)
    (hγ : IsForwardTrajectoryOn F U a γ) (hx : xStar ∈ U) :
    ¬ MapClusterPt xStar atTop γ := by
  refine not_mapClusterPt_atTop_of_orbitalDeriv_lt_zero hU hF hV.neg (fun x hxU ↦ ?_) hγ hx
  rw [orbitalDeriv_neg]
  exact neg_lt_zero.mpr (hpos x hxU)

/-- Compact-trapping boundary accumulation (`V̇_F < 0`): if `orbitalDeriv V F < 0` on an open set
`U ⊆ E` and a forward trajectory `γ` of `F` in `U` stays in a compact set `K ⊆ E` for all `t ≥ T`,
then `γ` admits an `ω`-limit point in `K \ U` and its entire `ω`-limit set is contained in
`K \ U`. -/
theorem exists_mapClusterPt_sdiff_of_orbitalDeriv_lt_zero {U K : Set E} {F : E → E} {V : E → ℝ}
    {γ : ℝ → E} {a T : ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hV : DifferentiableOn ℝ V U) (hneg : ∀ x ∈ U, orbitalDeriv V F x < 0)
    (hγ : IsForwardTrajectoryOn F U a γ) (hK : IsCompact K) (hγK : ∀ t ≥ T, γ t ∈ K) :
    (∃ xStar ∈ K \ U, MapClusterPt xStar atTop γ) ∧
      {x | MapClusterPt x atTop γ} ⊆ K \ U := by
  have hev : ∀ᶠ t in atTop, γ t ∈ K := by
    filter_upwards [eventually_ge_atTop T] with t ht using hγK t ht
  have hsub : {x | MapClusterPt x atTop γ} ⊆ K \ U := by
    intro x hx
    have hxK : x ∈ K := hK.isClosed.closure_eq ▸ clusterPt_iff_forall_mem_closure.mp hx K hev
    refine ⟨hxK, fun hxU ↦ not_mapClusterPt_atTop_of_orbitalDeriv_lt_zero hU hF hV hneg hγ hxU hx⟩
  obtain ⟨xStar, -, hxcl⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hev)
  exact ⟨⟨xStar, hsub hxcl, hxcl⟩, hsub⟩

/-- Compact-trapping boundary accumulation (`V̇_F > 0`): symmetric version of
`ODE.exists_mapClusterPt_sdiff_of_orbitalDeriv_lt_zero` when `0 < orbitalDeriv V F` on `U`. -/
theorem exists_mapClusterPt_sdiff_of_orbitalDeriv_gt_zero {U K : Set E} {F : E → E} {V : E → ℝ}
    {γ : ℝ → E} {a T : ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hV : DifferentiableOn ℝ V U) (hpos : ∀ x ∈ U, 0 < orbitalDeriv V F x)
    (hγ : IsForwardTrajectoryOn F U a γ) (hK : IsCompact K) (hγK : ∀ t ≥ T, γ t ∈ K) :
    (∃ xStar ∈ K \ U, MapClusterPt xStar atTop γ) ∧
      {x | MapClusterPt x atTop γ} ⊆ K \ U := by
  refine exists_mapClusterPt_sdiff_of_orbitalDeriv_lt_zero hU hF hV.neg (fun x hxU ↦ ?_) hγ hK hγK
  rw [orbitalDeriv_neg]
  exact neg_lt_zero.mpr (hpos x hxU)

end CompleteSpace

section PosOrthant

/-- Positive-orthant minimum decay: if `d ≥ 1` (`[NeZero d]`) and `γ : ℝ → Fin d → ℝ` takes
strictly positive coordinate values bounded above by `β` on `[a, ∞)` and admits no `ω`-limit point
in the open positive orthant `{x | ∀ i, 0 < x i}`, then `min_i γ_i(t) → 0` as `t → ∞`. -/
theorem tendsto_inf_atTop_zero_of_not_mapClusterPt_posOrthant {d : ℕ} [NeZero d] {a β : ℝ}
    {γ : ℝ → Fin d → ℝ} (hpos : ∀ t ≥ a, ∀ i, 0 < γ t i)
    (hbdd : ∀ t ≥ a, ∀ i, γ t i ≤ β)
    (hno : ∀ x : Fin d → ℝ, (∀ i, 0 < x i) → ¬ MapClusterPt x atTop γ) :
    Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (γ t)) atTop (𝓝 0) := by
  let m : ℝ → ℝ := fun t ↦ Finset.univ.inf' Finset.univ_nonempty (γ t)
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let S : Set ℝ := {t : ℝ | a ≤ t ∧ ε ≤ m t}
  have hfreq' : ∃ᶠ t in atTop, t ∈ S := by
    refine (hfreq.and_eventually (eventually_ge_atTop a)).mono fun t ⟨htε, hta⟩ ↦ ⟨hta, ?_⟩
    have hmpos : 0 < m t :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hpos t hta i
    rwa [Real.dist_0_eq_abs, abs_of_pos hmpos] at htε
  have : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.mp hfreq'
  let K : Set (Fin d → ℝ) := Set.pi univ fun _ ↦ Icc ε β
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmaps : Tendsto γ (atTop ⊓ 𝓟 S) (𝓟 K) :=
    tendsto_principal.mpr <| eventually_inf_principal.mpr <| .of_forall fun t ht i _ ↦
      ⟨ht.2.trans (Finset.inf'_le (γ t) (Finset.mem_univ i)), hbdd t ht.1 i⟩
  obtain ⟨x, hxK, hxcl⟩ := hK.exists_mapClusterPt hmaps
  have hxcl' : MapClusterPt x atTop γ := hxcl.mono (map_mono inf_le_left)
  exact hno x (fun i ↦ hε.trans_le (hxK i (mem_univ i)).1) hxcl'

/-- First-order positive-orthant minimum decay (`V̇_F < 0`): if `F` is `C¹` and `V` is Fréchet
differentiable with `orbitalDeriv V F < 0` on the open positive orthant
`{x : Fin d → ℝ | ∀ i, 0 < x i}` (`d ≥ 1`), then any coordinatewise upper-bounded forward
trajectory `γ` in the positive orthant satisfies `lim_{t → ∞} min_i γ_i(t) = 0`. -/
theorem tendsto_inf_atTop_zero_of_orbitalDeriv_lt_zero {d : ℕ} [NeZero d]
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {γ : ℝ → Fin d → ℝ} {a β : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | ∀ i, 0 < x i})
    (hV : DifferentiableOn ℝ V {x | ∀ i, 0 < x i})
    (hneg : ∀ x : Fin d → ℝ, (∀ i, 0 < x i) → orbitalDeriv V F x < 0)
    (hγ : IsForwardTrajectoryOn F {x | ∀ i, 0 < x i} a γ)
    (hbdd : ∀ t ≥ a, ∀ i, γ t i ≤ β) :
    Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (γ t)) atTop (𝓝 0) := by
  have hU : IsOpen {x : Fin d → ℝ | ∀ i, 0 < x i} := by
    have heq : {x : Fin d → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin d, (fun x ↦ x i) ⁻¹' Ioi 0 := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  exact tendsto_inf_atTop_zero_of_not_mapClusterPt_posOrthant (fun _ ht ↦ hγ.mem ht) hbdd
    fun _ hx ↦ not_mapClusterPt_atTop_of_orbitalDeriv_lt_zero hU hF hV hneg hγ hx

/-- First-order positive-orthant minimum decay (`V̇_F > 0`): symmetric version of
`ODE.tendsto_inf_atTop_zero_of_orbitalDeriv_lt_zero` when `0 < orbitalDeriv V F` on the open
positive orthant. -/
theorem tendsto_inf_atTop_zero_of_orbitalDeriv_gt_zero {d : ℕ} [NeZero d]
    {F : (Fin d → ℝ) → Fin d → ℝ} {V : (Fin d → ℝ) → ℝ} {γ : ℝ → Fin d → ℝ} {a β : ℝ}
    (hF : ContDiffOn ℝ 1 F {x | ∀ i, 0 < x i})
    (hV : DifferentiableOn ℝ V {x | ∀ i, 0 < x i})
    (hpos : ∀ x : Fin d → ℝ, (∀ i, 0 < x i) → 0 < orbitalDeriv V F x)
    (hγ : IsForwardTrajectoryOn F {x | ∀ i, 0 < x i} a γ)
    (hbdd : ∀ t ≥ a, ∀ i, γ t i ≤ β) :
    Tendsto (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (γ t)) atTop (𝓝 0) := by
  refine tendsto_inf_atTop_zero_of_orbitalDeriv_lt_zero hF hV.neg (fun x hx ↦ ?_) hγ hbdd
  rw [orbitalDeriv_neg]
  exact neg_lt_zero.mpr (hpos x hx)

end PosOrthant

end ODE
