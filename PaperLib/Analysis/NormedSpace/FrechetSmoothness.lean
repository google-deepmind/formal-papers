module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fréchet and Gâteaux Smoothness of Norms and Power-Norm Criteria

This module defines Fréchet and Gâteaux smoothness of norms in real normed vector spaces,
establishes their analytic and duality-set characterizations, proves invariance under linear
isometric equivalences, and develops uniform slope bounds and Gâteaux smoothness criteria for
symmetric power-norm difference quotients.

A real seminormed space `E` has a **Fréchet smooth norm** (`NormedSpace.IsFrechetSmoothNorm E`) if
`norm : E → ℝ` is Fréchet differentiable at every nonzero vector `x : E` (equivalently, in a
normed space, if the symmetric second difference `(‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖` converges
to `0` as `h → 0` for all `x ≠ 0` or for all unit vectors `‖x‖ = 1`). It has a **Gâteaux smooth
norm** (`NormedSpace.IsGateauxSmoothNorm E`) if `t ↦ ‖x + t • h‖` is differentiable at `t = 0`
for every `x ≠ 0` and `h : E`, which coincides with `NormedSpace.IsSmoothNorm E` and, over any
`RCLike 𝕜`, with uniqueness of the unit-norm supporting functional `z : StrongDual 𝕜 E` satisfying
`z x = (‖x‖ : 𝕜)`.

For any `1 ≤ p`, convexity of `u ↦ u ^ p` on `[0, ∞)` implies that the symmetric power-norm
difference quotient `(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t` is nonnegative on
`(0, ∞)`, attains its maximum over `t ∈ (0, 1]` at `t = 1` with upper bound
`2 ^ p * (‖x‖ ^ p + ‖h‖ ^ p)`, and vanishes as `t → 0` for all `‖x‖ = 1` and `h : E` if and only
if `E` has a smooth norm.

## Main declarations

* `NormedSpace.IsFrechetSmoothNorm`: Fréchet differentiability of the norm away from `0`.
* `NormedSpace.isFrechetSmoothNorm_iff_hasFDerivAt`,
  `NormedSpace.isFrechetSmoothNorm_iff_tendsto_symmDiff`,
  `NormedSpace.isFrechetSmoothNorm_iff_sphere`: Fréchet derivative, symmetric difference-quotient,
  and unit-sphere characterizations of `IsFrechetSmoothNorm`.
* `NormedSpace.IsFrechetSmoothNorm.toIsSmoothNorm`: every Fréchet smooth seminormed space has a
  smooth norm.
* `LinearIsometryEquiv.isFrechetSmoothNorm_iff`,
  `LinearIsometryEquiv.isFrechetSmoothNorm_iff_of_rclike`: invariance of `IsFrechetSmoothNorm`
  under real and `RCLike` linear isometric equivalences.
* `NormedSpace.IsGateauxSmoothNorm`, `NormedSpace.isGateauxSmoothNorm_iff_tendsto_slope`,
  `NormedSpace.isGateauxSmoothNorm_iff_isSmoothNorm`, `NormedSpace.isSmoothNorm_iff_rclike_sphere`:
  Gâteaux smoothness and its equivalence with `IsSmoothNorm` and unique `RCLike` unit-norm
  supporting functionals.
* `LinearIsometryEquiv.isGateauxSmoothNorm_iff`,
  `LinearIsometryEquiv.isGateauxSmoothNorm_iff_of_rclike`,
  `LinearIsometryEquiv.isSmoothNorm_iff_of_rclike`: invariance of `IsGateauxSmoothNorm` and
  `IsSmoothNorm` under real and `RCLike` linear isometric equivalences.
* `NormedSpace.norm_add_smul_rpow_sub_div_nonneg`,
  `NormedSpace.norm_add_smul_rpow_sub_div_le_unit`, `NormedSpace.norm_add_smul_rpow_sub_div_le`,
  `NormedSpace.isGreatest_norm_add_smul_rpow_sub_div_Ioc`,
  `NormedSpace.IsSmoothNorm.tendsto_norm_rpow_symmDiff`,
  `NormedSpace.isSmoothNorm_of_forall_sphere_tendsto_norm_rpow_symmDiff`,
  `NormedSpace.isSmoothNorm_iff_forall_sphere_tendsto_norm_rpow_symmDiff`: uniform slope bounds
  and power-norm Gâteaux smoothness criterion for `1 ≤ p`.
* `InnerProductSpace.toIsFrechetSmoothNorm`, `NormedSpace.not_isFrechetSmoothNorm_pi_fin_two`:
  inner-product Fréchet smoothness instance and non-smoothness witness on `Fin 2 → ℝ`.

## References

* Mohammad Daher, *Caracterisation of Frechet differentiability norm for dual complex Banach
  spaces*, arXiv:2403.16213 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace NormedSpace

/-! ### Fréchet smoothness of norms -/

section Frechet

/-- A real seminormed space `E` has a **Fréchet smooth norm** if the norm function `E → ℝ` is
Fréchet differentiable at every nonzero vector `x : E`. -/
@[mk_iff]
class IsFrechetSmoothNorm (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  /-- The norm is Fréchet differentiable at every nonzero vector. -/
  differentiableAt_norm : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (norm : E → ℝ) x

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space has a Fréchet smooth norm if and only if the norm admits a continuous
real-linear Fréchet derivative `f : StrongDual ℝ E` at every nonzero vector. -/
theorem isFrechetSmoothNorm_iff_hasFDerivAt :
    IsFrechetSmoothNorm E ↔
      ∀ x : E, x ≠ 0 → ∃ f : StrongDual ℝ E, HasFDerivAt (norm : E → ℝ) f x := by
  rw [isFrechetSmoothNorm_iff]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ ⟨_, h.hasFDerivAt⟩, fun ⟨_, h⟩ ↦ h.differentiableAt⟩

/-- Every Fréchet smooth seminormed space has a smooth norm in the sense of `IsSmoothNorm`. -/
instance (priority := 100) IsFrechetSmoothNorm.toIsSmoothNorm [IsFrechetSmoothNorm E] :
    IsSmoothNorm E where
  dualitySet_subsingleton x := by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · intro f₁ hf₁ f₂ hf₂
      have hn1 : ‖f₁‖ = 0 := (TauCeti.mem_dualitySet_iff.mp hf₁).2.trans hx0.symm
      have hn2 : ‖f₂‖ = 0 := (TauCeti.mem_dualitySet_iff.mp hf₂).2.trans hx0.symm
      ext y
      have h1 : f₁ y = 0 := norm_le_zero_iff.mp (by simpa [hn1] using f₁.le_opNorm y)
      have h2 : f₂ y = 0 := norm_le_zero_iff.mp (by simpa [hn2] using f₂.le_opNorm y)
      rw [h1, h2]
    · have hx : x ≠ 0 := by rintro rfl; simp at hx_pos
      refine (dualitySet_subsingleton_iff_exists_hasDerivAt hx_pos).mpr ?_
      obtain ⟨f, hf⟩ := isFrechetSmoothNorm_iff_hasFDerivAt.mp ‹_› x hx
      refine ⟨f, fun y ↦ ?_⟩
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hfo : (fun z : E ↦ ‖z‖ - ‖x‖ - f (z - x)) =o[𝓝 x] fun z ↦ z - x := hf.isLittleO
      have htend : Tendsto (fun t : ℝ ↦ x + t • y) (𝓝 (0 : ℝ)) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ ↦ x + t • y) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using hc.tendsto (0 : ℝ)
      have hcomp := hfo.comp_tendsto htend
      have ho : ((fun z : E ↦ z - x) ∘ fun t : ℝ ↦ x + t • y) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t := by
        refine Asymptotics.IsBigO.of_bound ‖y‖ (Eventually.of_forall fun t ↦ ?_)
        simp [norm_smul, mul_comm]
      have h1 := hcomp.trans_isBigO ho
      simpa [Function.comp_def, add_sub_cancel_left, map_smul, smul_eq_mul] using h1

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma differentiableAt_norm_iff_tendsto_symmDiff {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (norm : E → ℝ) x ↔
      Tendsto (fun h : E ↦ (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · intro hd
    set f : StrongDual ℝ E := fderiv ℝ (norm : E → ℝ) x
    have hf : Tendsto (fun y : E ↦ ‖y - x‖⁻¹ * ‖‖y‖ - ‖x‖ - f (y - x)‖) (𝓝 x) (𝓝 0) :=
      hasFDerivAt_iff_tendsto.mp hd.hasFDerivAt
    have hadd : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
      simpa using
        (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
    have hpos_norm :
        Tendsto (fun h : E ↦ ‖(‖x + h‖ - ‖x‖ - f h) / ‖h‖‖) (𝓝 0) (𝓝 0) := by
      refine (hf.comp hadd).congr fun h ↦ ?_
      simp only [Function.comp_apply, add_sub_cancel_left, norm_mul, norm_inv, norm_norm,
        div_eq_inv_mul]
    have hpos : Tendsto (fun h : E ↦ (‖x + h‖ - ‖x‖ - f h) / ‖h‖) (𝓝 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hpos_norm
    have hneg_map : Tendsto (fun h : E ↦ -h) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : E)
    have hneg : Tendsto (fun h : E ↦ (‖x - h‖ - ‖x‖ + f h) / ‖h‖) (𝓝 0) (𝓝 0) := by
      refine (hpos.comp hneg_map).congr fun h ↦ ?_
      simp [sub_eq_add_neg, norm_neg, map_neg]
    have hsum :
        Tendsto (fun h : E ↦ (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖) (𝓝 0) (𝓝 0) := by
      have had := hpos.add hneg
      rw [add_zero] at had
      refine had.congr fun h ↦ ?_
      ring
    exact hsum.mono_left nhdsWithin_le_nhds
  · intro htend
    obtain ⟨f, hfn, hfx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    refine (hasFDerivAt_iff_tendsto (f' := f).mpr ?_).differentiableAt
    have hle :
        ∀ h : E, ‖h‖⁻¹ * ‖‖x + h‖ - ‖x‖ - f h‖ ≤
          (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖ := by
      intro h
      have h1 : 0 ≤ ‖x + h‖ - ‖x‖ - f h := by
        have hop : f (x + h) ≤ ‖x + h‖ := by
          calc
            f (x + h) ≤ ‖f (x + h)‖ := le_abs_self _
            _ ≤ ‖f‖ * ‖x + h‖ := f.le_opNorm _
            _ = ‖x + h‖ := by rw [hfn, one_mul]
        rw [map_add, hfx] at hop
        change ‖x‖ + f h ≤ ‖x + h‖ at hop
        linarith
      have h2 : 0 ≤ ‖x - h‖ - ‖x‖ + f h := by
        have hop : f (x - h) ≤ ‖x - h‖ := by
          calc
            f (x - h) ≤ ‖f (x - h)‖ := le_abs_self _
            _ ≤ ‖f‖ * ‖x - h‖ := f.le_opNorm _
            _ = ‖x - h‖ := by rw [hfn, one_mul]
        rw [map_sub, hfx] at hop
        change ‖x‖ - f h ≤ ‖x - h‖ at hop
        linarith
      rw [Real.norm_of_nonneg h1, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg h)
    have h_ne :
        Tendsto (fun h : E ↦ ‖h‖⁻¹ * ‖‖x + h‖ - ‖x‖ - f h‖) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun _ ↦ by positivity) hle
    have h_zero : Tendsto (fun h : E ↦ ‖h‖⁻¹ * ‖‖x + h‖ - ‖x‖ - f h‖) (𝓝 0) (𝓝 0) := by
      have hset : insert (0 : E) {0}ᶜ = Set.univ := by
        ext y
        simp [em]
      have hnhds : (𝓝 (0 : E)) = pure (0 : E) ⊔ 𝓝[≠] 0 := by
        rw [← nhdsWithin_univ, ← hset, nhdsWithin_insert]
      rw [hnhds, tendsto_sup, tendsto_pure_left]
      exact ⟨fun _ hs ↦ by simpa using mem_of_mem_nhds hs, h_ne⟩
    have hsub : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x := x))
    refine (h_zero.comp hsub).congr fun y ↦ ?_
    simp [add_sub_cancel]

/-- A real normed space has a Fréchet smooth norm if and only if for every `x ≠ 0`,
`(‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖ → 0` as `h → 0` (`h ≠ 0`). -/
theorem isFrechetSmoothNorm_iff_tendsto_symmDiff :
    IsFrechetSmoothNorm E ↔
      ∀ x : E, x ≠ 0 →
        Tendsto (fun h : E ↦ (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [isFrechetSmoothNorm_iff]
  exact forall₂_congr fun _ hx ↦ differentiableAt_norm_iff_tendsto_symmDiff hx

/-- A real normed space has a Fréchet smooth norm if and only if for every unit vector `‖x‖ = 1`,
`(‖x + h‖ + ‖x - h‖ - 2) / ‖h‖ → 0` as `h → 0` (`h ≠ 0`). -/
theorem isFrechetSmoothNorm_iff_sphere :
    IsFrechetSmoothNorm E ↔
      ∀ x : E, ‖x‖ = 1 →
        Tendsto (fun h : E ↦ (‖x + h‖ + ‖x - h‖ - 2) / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · intro hE x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    simpa [hx] using isFrechetSmoothNorm_iff_tendsto_symmDiff.mp hE x hx0
  · intro hsph
    rw [isFrechetSmoothNorm_iff]
    intro x hx
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    set u : E := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hxn]
    have hu0 : u ≠ 0 := by
      rintro h
      rw [h, norm_zero] at hu
      exact zero_ne_one hu
    have hdu : DifferentiableAt ℝ (norm : E → ℝ) u := by
      rw [differentiableAt_norm_iff_tendsto_symmDiff hu0]
      simpa [hu] using hsph u hu
    have hxu : ‖x‖ • u = x := by
      simp [u, smul_smul, mul_inv_cancel₀ hxn]
    simpa [hxu] using (differentiableAt_norm_smul hxn).mp hdu

end Normed

end Frechet

/-! ### Gâteaux smoothness and `RCLike` support-functional characterizations -/

section Gateaux

/-- A real normed space `E` has a **Gâteaux smooth norm** if for every nonzero vector `x : E` and
every direction `h : E`, the real function `t ↦ ‖x + t • h‖` is differentiable at `t = 0`. -/
@[mk_iff]
class IsGateauxSmoothNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  /-- Along every line through a nonzero vector, the norm is differentiable at `0`. -/
  differentiableAt_line :
    ∀ x : E, x ≠ 0 → ∀ h : E, DifferentiableAt ℝ (fun t : ℝ ↦ ‖x + t • h‖) 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Fréchet smooth normed space has a Gâteaux smooth norm. -/
instance (priority := 100) IsFrechetSmoothNorm.toIsGateauxSmoothNorm [IsFrechetSmoothNorm E] :
    IsGateauxSmoothNorm E where
  differentiableAt_line x hx h := by
    have hd := IsFrechetSmoothNorm.differentiableAt_norm x hx
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • h) 0 := by fun_prop
    have hd' : DifferentiableAt ℝ (norm : E → ℝ) (x + (0 : ℝ) • h) := by
      simpa using hd
    exact hd'.comp (0 : ℝ) hline

/-- A real normed space has a Gâteaux smooth norm if and only if for every `x ≠ 0` and `h : E`,
the directional difference quotient `(‖x + t • h‖ - ‖x‖) / t` converges as `t → 0` (`t ≠ 0`). -/
theorem isGateauxSmoothNorm_iff_tendsto_slope :
    IsGateauxSmoothNorm E ↔
      ∀ x : E, x ≠ 0 → ∀ h : E,
        ∃ L : ℝ, Tendsto (fun t : ℝ ↦ (‖x + t • h‖ - ‖x‖) / t) (𝓝[≠] 0) (𝓝 L) := by
  rw [isGateauxSmoothNorm_iff]
  refine forall₃_congr fun x _ h ↦ ?_
  have heq : slope (fun t : ℝ ↦ ‖x + t • h‖) 0 = fun t : ℝ ↦ (‖x + t • h‖ - ‖x‖) / t := by
    ext t
    simp [slope_def_field]
  constructor
  · intro hd
    refine ⟨deriv (fun t : ℝ ↦ ‖x + t • h‖) 0, ?_⟩
    rw [← heq]
    exact hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  · rintro ⟨L, hL⟩
    rw [← heq] at hL
    exact (hasDerivAt_iff_tendsto_slope.mpr hL).differentiableAt

/-- Gâteaux smoothness of the norm is equivalent to `IsSmoothNorm E`. -/
theorem isGateauxSmoothNorm_iff_isSmoothNorm :
    IsGateauxSmoothNorm E ↔ IsSmoothNorm E := by
  rw [isGateauxSmoothNorm_iff, isSmoothNorm_iff]
  constructor
  · intro hG x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx_pos]
      intro y
      have hd : HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖)
          (deriv (fun t : ℝ ↦ ‖x + t • y‖) 0) 0 := (hG x hx y).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_left_right] at hd
      have hfun :
          slope (fun t : ℝ ↦ ‖x + t • y‖) 0 = fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t := by
        ext t
        simp [slope_def_field]
      rw [hfun] at hd
      have h1 := tendsto_nhds_unique hd.1 (tendsto_norm_sub_div_nhdsLT_zero x y)
      have h2 := tendsto_nhds_unique hd.2 (tendsto_norm_sub_div_nhdsGT_zero x y)
      exact h1.symm.trans h2
  · intro hS x hx y
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have heq :=
      (dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx_pos).mp (hS x) y
    have hfun :
        slope (fun t : ℝ ↦ ‖x + t • y‖) 0 = fun t : ℝ ↦ (‖x + t • y‖ - ‖x‖) / t := by
      ext t
      simp [slope_def_field]
    have hd : HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (normTangentPos x y) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_left_right, hfun]
      exact ⟨heq ▸ tendsto_norm_sub_div_nhdsLT_zero x y, tendsto_norm_sub_div_nhdsGT_zero x y⟩
    exact hd.differentiableAt

end Gateaux

section RCLike

/-- Over `RCLike 𝕜`, a normed space has a smooth norm if and only if every nonzero vector `x : E`
admits a unique unit-norm continuous `𝕜`-linear functional `z : StrongDual 𝕜 E` satisfying
`z x = (‖x‖ : 𝕜)`. -/
theorem isSmoothNorm_iff_rclike_sphere (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    IsSmoothNorm E ↔
      ∀ x : E, x ≠ 0 → ∃! z : StrongDual 𝕜 E, ‖z‖ = 1 ∧ z x = (‖x‖ : 𝕜) := by
  constructor
  · intro hE x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxk : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hxn.ne'
    refine ⟨(‖x‖ : 𝕜)⁻¹ • dualityMap 𝕜 x, ⟨?_, ?_⟩, fun z ⟨hzn, hzx⟩ ↦ ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, norm_dualityMap,
        inv_mul_cancel₀ hxn.ne']
    · simp only [smul_apply, smul_eq_mul, dualityMap_apply_self, sq]
      exact inv_mul_cancel_left₀ hxk (‖x‖ : 𝕜)
    · have hmem : (‖x‖ : 𝕜) • z ∈ TauCeti.dualitySet 𝕜 x :=
        TauCeti.smul_mem_dualitySet hzn.le hzx
      have heq : (‖x‖ : 𝕜) • z = dualityMap 𝕜 x := eq_dualityMap_of_mem_dualitySet hmem
      rw [← heq, inv_smul_smul₀ hxk]
  · intro huniq
    rw [isSmoothNorm_iff_forall_dualitySet_subsingleton 𝕜]
    intro x f₁ hf₁ f₂ hf₂
    rcases eq_or_ne x 0 with rfl | hx
    · rw [TauCeti.dualitySet_zero] at hf₁ hf₂
      exact hf₁.trans hf₂.symm
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hxk : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hxn.ne'
      obtain ⟨hf₁x, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
      obtain ⟨hf₂x, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
      have hz₁ : ‖(‖x‖ : 𝕜)⁻¹ • f₁‖ = 1 ∧ ((‖x‖ : 𝕜)⁻¹ • f₁) x = (‖x‖ : 𝕜) := by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, hf₁n, inv_mul_cancel₀ hxn.ne']
        · simp only [smul_apply, smul_eq_mul, hf₁x, sq]
          exact inv_mul_cancel_left₀ hxk (‖x‖ : 𝕜)
      have hz₂ : ‖(‖x‖ : 𝕜)⁻¹ • f₂‖ = 1 ∧ ((‖x‖ : 𝕜)⁻¹ • f₂) x = (‖x‖ : 𝕜) := by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, hf₂n, inv_mul_cancel₀ hxn.ne']
        · simp only [smul_apply, smul_eq_mul, hf₂x, sq]
          exact inv_mul_cancel_left₀ hxk (‖x‖ : 𝕜)
      obtain ⟨z₀, _, hz₀_uniq⟩ := huniq x hx
      have heq : (‖x‖ : 𝕜)⁻¹ • f₁ = (‖x‖ : 𝕜)⁻¹ • f₂ :=
        (hz₀_uniq _ hz₁).trans (hz₀_uniq _ hz₂).symm
      exact smul_right_injective (StrongDual 𝕜 E) (inv_ne_zero hxk) heq

end RCLike

end NormedSpace

namespace LinearIsometryEquiv

private lemma isFrechetSmoothNorm_of_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    [NormedSpace.IsFrechetSmoothNorm F] : NormedSpace.IsFrechetSmoothNorm E := by
  refine ⟨fun x hx ↦ ?_⟩
  have hex : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero e).symm))
  have he_diff : DifferentiableAt ℝ e x := by fun_prop
  have hd : DifferentiableAt ℝ (fun y : E ↦ ‖e y‖) x :=
    (NormedSpace.IsFrechetSmoothNorm.differentiableAt_norm (e x) hex).comp x he_diff
  simpa only [e.norm_map] using hd

/-- Real-linear isometric equivalences preserve and reflect Fréchet smoothness of the norm. -/
theorem isFrechetSmoothNorm_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.IsFrechetSmoothNorm E ↔ NormedSpace.IsFrechetSmoothNorm F :=
  ⟨fun _ ↦ isFrechetSmoothNorm_of_linearIsometryEquiv e.symm,
    fun _ ↦ isFrechetSmoothNorm_of_linearIsometryEquiv e⟩

/-- `RCLike`-linear isometric equivalences preserve and reflect Fréchet smoothness of the norm. -/
theorem isFrechetSmoothNorm_iff_of_rclike {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.IsFrechetSmoothNorm E ↔ NormedSpace.IsFrechetSmoothNorm F :=
  ({ e.toLinearEquiv.restrictScalars ℝ with norm_map' := e.norm_map } :
    E ≃ₗᵢ[ℝ] F).isFrechetSmoothNorm_iff

/-- Real-linear isometric equivalences preserve and reflect Gâteaux smoothness of the norm. -/
theorem isGateauxSmoothNorm_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.IsGateauxSmoothNorm E ↔ NormedSpace.IsGateauxSmoothNorm F := by
  rw [NormedSpace.isGateauxSmoothNorm_iff_isSmoothNorm,
    NormedSpace.isGateauxSmoothNorm_iff_isSmoothNorm]
  exact e.isSmoothNorm_iff

/-- `RCLike`-linear isometric equivalences preserve and reflect Gâteaux smoothness of the norm. -/
theorem isGateauxSmoothNorm_iff_of_rclike {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.IsGateauxSmoothNorm E ↔ NormedSpace.IsGateauxSmoothNorm F :=
  ({ e.toLinearEquiv.restrictScalars ℝ with norm_map' := e.norm_map } :
    E ≃ₗᵢ[ℝ] F).isGateauxSmoothNorm_iff

/-- `RCLike`-linear isometric equivalences preserve and reflect smoothness of the norm. -/
theorem isSmoothNorm_iff_of_rclike {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.IsSmoothNorm E ↔ NormedSpace.IsSmoothNorm F :=
  ({ e.toLinearEquiv.restrictScalars ℝ with norm_map' := e.norm_map } :
    E ≃ₗᵢ[ℝ] F).isSmoothNorm_iff

end LinearIsometryEquiv

namespace NormedSpace

/-! ### Power-norm Gâteaux characterization and uniform slope bound -/

section PowerNorm

private lemma norm_add_smul_rpow_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 ≤ p) (x h : E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖x + t • h‖ ^ p ≤ (1 - t) * ‖x‖ ^ p + t * ‖x + h‖ ^ p := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hcomb : x + t • h = (1 - t) • x + t • (x + h) := by
    rw [sub_smul, one_smul, smul_add]
    abel
  have htri : ‖x + t • h‖ ≤ (1 - t) * ‖x‖ + t * ‖x + h‖ := by
    calc
      ‖x + t • h‖ = ‖(1 - t) • x + t • (x + h)‖ := by rw [hcomb]
      _ ≤ ‖(1 - t) • x‖ + ‖t • (x + h)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖x + h‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hrpow : ‖x + t • h‖ ^ p ≤ ((1 - t) * ‖x‖ + t * ‖x + h‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) htri hp0
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg x))
    (mem_Ici.mpr (norm_nonneg (x + h))) h1t ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv
  exact hrpow.trans hconv

/-- For `1 ≤ p` and `t > 0`, the symmetric power-norm difference quotient
`(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t` is nonnegative. -/
theorem norm_add_smul_rpow_sub_div_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) (x h : E) {t : ℝ} (ht : 0 < t) :
    0 ≤ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t := by
  refine div_nonneg (sub_nonneg.mpr ?_) ht.le
  have hcomb : (2 : ℝ) • x = (x + t • h) + (x - t • h) := by
    rw [two_smul]
    abel
  have htri : ‖x‖ ≤ (1 / 2 : ℝ) * ‖x + t • h‖ + (1 / 2 : ℝ) * ‖x - t • h‖ := by
    have h2 : 2 * ‖x‖ ≤ ‖x + t • h‖ + ‖x - t • h‖ := by
      calc
        2 * ‖x‖ = ‖(2 : ℝ) • x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        _ = ‖(x + t • h) + (x - t • h)‖ := by rw [hcomb]
        _ ≤ ‖x + t • h‖ + ‖x - t • h‖ := norm_add_le _ _
    linarith
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hrpow : ‖x‖ ^ p ≤ ((1 / 2 : ℝ) * ‖x + t • h‖ + (1 / 2 : ℝ) * ‖x - t • h‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) htri hp0
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg (x + t • h)))
    (mem_Ici.mpr (norm_nonneg (x - t • h))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  linarith [hrpow.trans hconv]

/-- For `1 ≤ p` and `t ∈ (0, 1]`, the symmetric power-norm difference quotient
`(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t` is bounded above by its value at
`t = 1`. -/
theorem norm_add_smul_rpow_sub_div_le_unit {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) (x h : E) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t ≤
      ‖x + h‖ ^ p + ‖x - h‖ ^ p - 2 * ‖x‖ ^ p := by
  rw [div_le_iff₀ ht0]
  have hpos := norm_add_smul_rpow_le hp x h ht0.le ht1
  have hneg : ‖x - t • h‖ ^ p ≤ (1 - t) * ‖x‖ ^ p + t * ‖x - h‖ ^ p := by
    simpa [sub_eq_add_neg, smul_neg] using norm_add_smul_rpow_le hp x (-h) ht0.le ht1
  linarith

/-- For `1 ≤ p` and `t ∈ (0, 1]`, the symmetric power-norm difference quotient admits the uniform
bound `(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t ≤ 2 ^ p * (‖x‖ ^ p + ‖h‖ ^ p)`. -/
theorem norm_add_smul_rpow_sub_div_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 ≤ p) (x h : E) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t ≤
      2 ^ p * (‖x‖ ^ p + ‖h‖ ^ p) := by
  refine (norm_add_smul_rpow_sub_div_le_unit hp x h ht0 ht1).trans ?_
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h1 : ‖x + h‖ ^ p ≤ (‖x‖ + ‖h‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x h) hp0
  have h2 : ‖x - h‖ ^ p ≤ (‖x‖ + ‖h‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x h) hp0
  have hmid : ‖x‖ + ‖h‖ = 2 * ((1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖h‖) := by ring
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg x))
    (mem_Ici.mpr (norm_nonneg h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hpow : (‖x‖ + ‖h‖) ^ p ≤ 2 ^ p * ((1 / 2 : ℝ) * ‖x‖ ^ p + (1 / 2 : ℝ) * ‖h‖ ^ p) := by
    rw [hmid, Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left hconv (by positivity)
  have hx0 : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg (norm_nonneg x) p
  linarith

/-- For `1 ≤ p`, the symmetric power-norm difference quotient on `Set.Ioc 0 1` attains its greatest
value at `t = 1`. -/
theorem isGreatest_norm_add_smul_rpow_sub_div_Ioc {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) (x h : E) :
    IsGreatest
      ((fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t) '' Set.Ioc 0 1)
      (‖x + h‖ ^ p + ‖x - h‖ ^ p - 2 * ‖x‖ ^ p) := by
  refine ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩, ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact norm_add_smul_rpow_sub_div_le_unit hp x h ht0 ht1

/-- In a smooth real normed space, for every `1 ≤ p`, `x ≠ 0`, and `h : E`, the symmetric
power-norm difference quotient `(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t` converges
to `0` as `t → 0` (`t ≠ 0`). -/
theorem IsSmoothNorm.tendsto_norm_rpow_symmDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsSmoothNorm E] {p : ℝ} (_ : 1 ≤ p) {x : E} (hx : x ≠ 0) (h : E) :
    Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
      (𝓝[≠] 0) (𝓝 0) := by
  have hG : IsGateauxSmoothNorm E := isGateauxSmoothNorm_iff_isSmoothNorm.mpr ‹_›
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ ‖x + t • h‖) 0 := hG.differentiableAt_line x hx h
  set L : ℝ := deriv (fun t : ℝ ↦ ‖x + t • h‖) 0
  have hgL : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖) L 0 := hg.hasDerivAt
  have hne : ‖x + (0 : ℝ) • h‖ ≠ 0 := by simpa using norm_ne_zero_iff.mpr hx
  have hp1 : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖ ^ p) (L * p * ‖x‖ ^ (p - 1)) 0 := by
    simpa using hgL.rpow_const (Or.inl hne)
  have hp1' : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖ ^ p) (L * p * ‖x‖ ^ (p - 1)) (-0) := by
    simpa using hp1
  have hp2' :
      HasDerivAt ((fun t : ℝ ↦ ‖x + t • h‖ ^ p) ∘ Neg.neg)
        ((L * p * ‖x‖ ^ (p - 1)) * (-1)) 0 :=
    hp1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hp2 :
      HasDerivAt (fun t : ℝ ↦ ‖x - t • h‖ ^ p) ((L * p * ‖x‖ ^ (p - 1)) * (-1)) 0 := by
    convert hp2' using 1
    ext t
    simp [sub_eq_add_neg, neg_smul]
  have hsum : HasDerivAt (fun t : ℝ ↦ ‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) 0 0 := by
    convert (hp1.add hp2).sub_const (2 * ‖x‖ ^ p) using 1
    ring
  have hsl := hasDerivAt_iff_tendsto_slope.mp hsum
  refine hsl.congr fun t ↦ ?_
  simp [slope_def_field]
  ring

/-- A real normed space has a smooth norm if for some `1 ≤ p`, every unit vector `‖x‖ = 1` and
direction `h : E` satisfy `(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t → 0` as `t → 0`
(`t ≠ 0`). -/
theorem isSmoothNorm_of_forall_sphere_tendsto_norm_rpow_symmDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    (∀ x : E, ‖x‖ = 1 → ∀ h : E,
      Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
        (𝓝[≠] 0) (𝓝 0)) →
      IsSmoothNorm E := by
  intro hsph
  rw [isSmoothNorm_iff]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx_pos]
    intro h
    set u : E := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hxu : x = ‖x‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
    have hpos_eq : normTangentPos x h = normTangentPos u h := by
      rw [hxu, normTangentPos_smul_left_of_pos u h hx_pos]
    have hneg_eq : normTangentNeg x h = normTangentNeg u h := by
      rw [normTangentNeg_eq_neg_normTangentPos_neg, hxu,
        normTangentPos_smul_left_of_pos u (-h) hx_pos, normTangentNeg_eq_neg_normTangentPos_neg]
    rw [hpos_eq, hneg_eq]
    let F : ℝ → ℝ := fun s ↦ s ^ p
    let Q : ℝ → ℝ := dslope F 1
    let g : ℝ → ℝ := fun t ↦ ‖u + t • h‖
    have hF : HasDerivAt F p 1 := by
      simpa [F] using Real.hasDerivAt_rpow_const (p := p) (Or.inl one_ne_zero)
    have hQ_cont : ContinuousAt Q 1 := continuousAt_dslope_same.mpr hF.differentiableAt
    have hQ_one : Q 1 = p := by
      dsimp [Q]
      rw [dslope_same, hF.deriv]
    have hg_cont : Continuous g := by fun_prop
    have hg_zero : g 0 = 1 := by simp [g, hu]
    have hQ_pos : Tendsto (fun t : ℝ ↦ Q (g t)) (𝓝[>] 0) (𝓝 p) := by
      have h1 : Tendsto g (𝓝[>] 0) (𝓝 1) :=
        hg_zero ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact (hQ_one ▸ hQ_cont.tendsto).comp h1
    have hQ_neg : Tendsto (fun t : ℝ ↦ Q (g (-t))) (𝓝[>] 0) (𝓝 p) := by
      have hc : Continuous (fun t : ℝ ↦ g (-t)) := hg_cont.comp continuous_neg
      have h1 : Tendsto (fun t : ℝ ↦ g (-t)) (𝓝[>] 0) (𝓝 1) := by
        simpa [hg_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact (hQ_one ▸ hQ_cont.tendsto).comp h1
    have hs_pos : Tendsto (fun t : ℝ ↦ (g t - 1) / t) (𝓝[>] 0) (𝓝 (normTangentPos u h)) := by
      simpa [g, hu] using tendsto_norm_sub_div_nhdsGT_zero u h
    have hs_neg :
        Tendsto (fun t : ℝ ↦ (1 - g (-t)) / t) (𝓝[>] 0) (𝓝 (normTangentNeg u h)) := by
      simpa [g, hu, neg_smul, sub_eq_add_neg] using tendsto_norm_sub_norm_sub_div_nhdsGT_zero u h
    have hcomb :
        Tendsto (fun t : ℝ ↦ (‖u + t • h‖ ^ p + ‖u - t • h‖ ^ p - 2 * ‖u‖ ^ p) / t)
          (𝓝[>] 0) (𝓝 (p * normTangentPos u h - p * normTangentNeg u h)) := by
      refine ((hQ_pos.mul hs_pos).sub (hQ_neg.mul hs_neg)).congr fun t ↦ ?_
      have hd1 : (g t - 1) * Q (g t) = g t ^ p - 1 := by
        simpa [F, Q, smul_eq_mul] using sub_smul_dslope F 1 (g t)
      have hd2 : (g (-t) - 1) * Q (g (-t)) = g (-t) ^ p - 1 := by
        simpa [F, Q, smul_eq_mul] using sub_smul_dslope F 1 (g (-t))
      rw [hu, Real.one_rpow]
      have hnum :
          ‖u + t • h‖ ^ p + ‖u - t • h‖ ^ p - 2 * 1 =
            (g t - 1) * Q (g t) + (g (-t) - 1) * Q (g (-t)) := by
        have hgt : ‖u + t • h‖ ^ p = g t ^ p := rfl
        have hgnt : ‖u - t • h‖ ^ p = g (-t) ^ p := by
          simp [g, neg_smul, sub_eq_add_neg]
        linarith [hd1, hd2, hgt, hgnt]
      rw [hnum]
      ring
    have hzero :
        Tendsto (fun t : ℝ ↦ (‖u + t • h‖ ^ p + ‖u - t • h‖ ^ p - 2 * ‖u‖ ^ p) / t)
          (𝓝[>] 0) (𝓝 0) :=
      (hsph u hu h).mono_left (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ht.ne')
    have heq0 : p * normTangentPos u h - p * normTangentNeg u h = 0 :=
      tendsto_nhds_unique hcomb hzero
    have hp0 : p ≠ 0 := by linarith
    exact mul_left_cancel₀ hp0 (sub_eq_zero.mp heq0).symm

/-- For any `1 ≤ p`, a real normed space has a smooth norm if and only if for every unit vector
`‖x‖ = 1` and direction `h : E`, `(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t → 0` as
`t → 0` (`t ≠ 0`). -/
theorem isSmoothNorm_iff_forall_sphere_tendsto_norm_rpow_symmDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    IsSmoothNorm E ↔
      ∀ x : E, ‖x‖ = 1 → ∀ h : E,
        Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
          (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨fun _ x hx h ↦ ?_, isSmoothNorm_of_forall_sphere_tendsto_norm_rpow_symmDiff hp⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  exact IsSmoothNorm.tendsto_norm_rpow_symmDiff hp hx0 h

end PowerNorm

/-- `Fin 2 → ℝ` equipped with the supremum norm does not have a Fréchet smooth norm. -/
theorem not_isFrechetSmoothNorm_pi_fin_two : ¬ IsFrechetSmoothNorm (Fin 2 → ℝ) :=
  fun _ ↦ not_isSmoothNorm_pi_fin_two inferInstance

end NormedSpace

namespace InnerProductSpace

/-- Every real inner product space has a Fréchet smooth norm. -/
instance (priority := 100) toIsFrechetSmoothNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : NormedSpace.IsFrechetSmoothNorm E where
  differentiableAt_norm _ hx := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero

end InnerProductSpace
