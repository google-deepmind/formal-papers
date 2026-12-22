module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Symmetric and Schwarz Derivatives: Definitions, Calculus Rules, and Extremum Laws

This module introduces first-order symmetric derivatives and second-order Schwarz (Riemann)
derivatives for functions `f : ℝ → E` valued in a real normed space `E`, extended-real upper and
lower Schwarz derivatives for scalar functions `g : ℝ → ℝ`, bridges from classical one-sided,
two-sided, and pointwise second derivatives, algebraic and continuous-linear calculus rules,
affine and quadratic shift identities, and second-order Fermat extremum rules.

Because `EReal` is a `CompleteLinearOrder` and `𝓝[>] (0 : ℝ)` satisfies `Filter.NeBot`, the upper
and lower Schwarz derivatives `Real.upperSchwarzDeriv` and `Real.lowerSchwarzDeriv` require no
boundedness hypotheses and carry zero totalized junk values.

## Main declarations

* `symmDiffQuot`, `HasSymmDerivAt`, `SymmDifferentiableAt`, `symmDeriv`:
  the symmetric first difference quotient `(2 * h)⁻¹ • (f (x + h) - f (x - h))`, symmetric
  differentiability predicate, and symmetric derivative with fallback `0`.
* `schwarzDiffQuot`, `HasSchwarzDerivAt`, `SchwarzDifferentiableAt`, `schwarzDeriv`:
  the Schwarz second difference quotient `(h ^ 2)⁻¹ • (f (x + h) + f (x - h) - 2 • f x)`, Schwarz
  differentiability predicate, and Schwarz second derivative with fallback `0`.
* `Real.upperSchwarzDeriv`, `Real.lowerSchwarzDeriv`,
  `Real.lowerSchwarzDeriv_le_upperSchwarzDeriv`,
  `hasSchwarzDerivAt_iff_lowerSchwarzDeriv_eq_upperSchwarzDeriv`:
  the `EReal`-valued upper and lower Schwarz derivatives along `𝓝[>] 0` and their exact agreement
  characterization of `HasSchwarzDerivAt`.
* `HasDerivAt.hasSymmDerivAt`, `DifferentiableAt.symmDeriv_eq_deriv`,
  `HasSymmDerivAt.of_hasDerivWithinAt`, `HasSchwarzDerivAt.of_hasDerivAt_deriv`,
  `ContDiffAt.hasSchwarzDerivAt`:
  bridges from classical one-sided, two-sided, and pointwise second derivatives to symmetric and
  Schwarz derivatives.
* `ContinuousLinearMap.comp_hasSymmDerivAt`, `ContinuousLinearMap.comp_hasSchwarzDerivAt`,
  `schwarzDiffQuot_add_mul_sq`, `Real.upperSchwarzDeriv_add_mul_sq`,
  `Real.lowerSchwarzDeriv_add_mul_sq`:
  functoriality and affine/quadratic shift laws.
* `IsLocalMax.upperSchwarzDeriv_nonpos`, `IsLocalMin.lowerSchwarzDeriv_nonneg`:
  second-order Fermat extremum rules for upper and lower Schwarz derivatives.

## References

* Kirill V. Golubnichiy, Tianyang Wang, Andrey V. Nikitin, *An Evaluation of novel method of
  Ill-Posed Problem for the Black-Scholes Equation solution*, arXiv:2011.09136 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

/-! ### 1. Symmetric and Schwarz Difference Quotients and Derivatives -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The symmetric first difference quotient `(2 * h)⁻¹ • (f (x + h) - f (x - h))` of `f : ℝ → E` at
`x` with step `h`. At `h = 0`, totalized scalar inversion gives `0`. -/
noncomputable def symmDiffQuot (f : ℝ → E) (x h : ℝ) : E :=
  (2 * h)⁻¹ • (f (x + h) - f (x - h))

/-- At step `h = 0`, the symmetric first difference quotient vanishes. -/
@[simp high]
theorem symmDiffQuot_zero (f : ℝ → E) (x : ℝ) : symmDiffQuot f x 0 = 0 := by
  simp [symmDiffQuot]

/-- Pointwise evaluation formula for `symmDiffQuot`. -/
@[simp, grind =]
theorem symmDiffQuot_apply (f : ℝ → E) (x h : ℝ) :
    symmDiffQuot f x h = (2 * h)⁻¹ • (f (x + h) - f (x - h)) := rfl

/-- `symmDiffQuot f x` is an even function of the step `h`. -/
theorem symmDiffQuot_neg (f : ℝ → E) (x h : ℝ) :
    symmDiffQuot f x (-h) = symmDiffQuot f x h := by
  rw [symmDiffQuot_apply, symmDiffQuot_apply, mul_neg, inv_neg, neg_smul, sub_neg_eq_add,
    ← sub_eq_add_neg, ← smul_neg, neg_sub]

/-- `f : ℝ → E` has symmetric derivative `v` at `x` if the symmetric difference quotient
`symmDiffQuot f x h` tends to `v` as `h → 0` with `h ≠ 0`. -/
def HasSymmDerivAt (f : ℝ → E) (v : E) (x : ℝ) : Prop :=
  Filter.Tendsto (symmDiffQuot f x) (𝓝[≠] 0) (𝓝 v)

/-- Definitional characterization of `HasSymmDerivAt`. -/
@[simp, grind =]
theorem hasSymmDerivAt_iff {f : ℝ → E} {v : E} {x : ℝ} :
    HasSymmDerivAt f v x ↔ Filter.Tendsto (symmDiffQuot f x) (𝓝[≠] 0) (𝓝 v) := Iff.rfl

private lemma map_neg_nhdsLT_zero_eq : Filter.map Neg.neg (𝓝[<] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
  simpa [image_neg_Iio] using
    (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (Set.Iio (0 : ℝ)) (0 : ℝ)

private lemma tendsto_nhdsNE_zero_iff_nhdsGT {α : Type*} [TopologicalSpace α] {u : ℝ → α} {a : α}
    (heven : ∀ h : ℝ, u (-h) = u h) :
    Filter.Tendsto u (𝓝[≠] 0) (𝓝 a) ↔ Filter.Tendsto u (𝓝[>] 0) (𝓝 a) := by
  rw [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hcomp : Filter.Tendsto (u ∘ Neg.neg) (𝓝[<] 0) (𝓝 a) :=
    tendsto_map'_iff.mp (by rwa [map_neg_nhdsLT_zero_eq])
  exact hcomp.congr fun t ↦ heven t

/-- Because `symmDiffQuot f x` is even in `h`, `HasSymmDerivAt f v x` is equivalent to convergence
of `symmDiffQuot f x` along the one-sided filter `𝓝[>] 0`. -/
theorem hasSymmDerivAt_iff_tendsto_nhdsGT {f : ℝ → E} {v : E} {x : ℝ} :
    HasSymmDerivAt f v x ↔ Filter.Tendsto (symmDiffQuot f x) (𝓝[>] 0) (𝓝 v) :=
  tendsto_nhdsNE_zero_iff_nhdsGT (symmDiffQuot_neg f x)

/-- `f : ℝ → E` is symmetrically differentiable at `x` if it admits a symmetric derivative at `x`.
-/
def SymmDifferentiableAt (f : ℝ → E) (x : ℝ) : Prop :=
  ∃ v : E, HasSymmDerivAt f v x

/-- Definitional characterization of `SymmDifferentiableAt`. -/
@[simp, grind =]
theorem symmDifferentiableAt_iff {f : ℝ → E} {x : ℝ} :
    SymmDifferentiableAt f x ↔ ∃ v : E, HasSymmDerivAt f v x := Iff.rfl

/-- The symmetric derivative of `f : ℝ → E` at `x`, or `0` if `f` is not symmetrically
differentiable at `x`. -/
noncomputable def symmDeriv (f : ℝ → E) (x : ℝ) : E := by
  classical exact if h : SymmDifferentiableAt f x then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `symmDeriv`. -/
theorem symmDeriv_def (f : ℝ → E) (x : ℝ) [Decidable (SymmDifferentiableAt f x)] :
    symmDeriv f x = if h : SymmDifferentiableAt f x then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Uniqueness of the symmetric derivative at `x`. -/
theorem HasSymmDerivAt.unique {f : ℝ → E} {v₁ v₂ : E} {x : ℝ}
    (h₁ : HasSymmDerivAt f v₁ x) (h₂ : HasSymmDerivAt f v₂ x) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Symmetric differentiability witness from `HasSymmDerivAt`. -/
theorem HasSymmDerivAt.symmDifferentiableAt {f : ℝ → E} {v : E} {x : ℝ}
    (h : HasSymmDerivAt f v x) : SymmDifferentiableAt f x :=
  ⟨v, h⟩

/-- `symmDeriv f x` is the symmetric derivative of `f` at `x` whenever `SymmDifferentiableAt f x`
holds. -/
theorem SymmDifferentiableAt.hasSymmDerivAt {f : ℝ → E} {x : ℝ}
    (h : SymmDifferentiableAt f x) : HasSymmDerivAt f (symmDeriv f x) x := by
  classical
  rw [symmDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any symmetric derivative `v` of `f` at `x` equals `symmDeriv f x`. -/
theorem HasSymmDerivAt.symmDeriv {f : ℝ → E} {v : E} {x : ℝ} (h : HasSymmDerivAt f v x) :
    symmDeriv f x = v :=
  h.symmDifferentiableAt.hasSymmDerivAt.unique h

/-- Totalized fallback: `symmDeriv f x = 0` when `f` is not symmetrically differentiable at `x`. -/
theorem symmDeriv_zero_of_not_symmDifferentiableAt {f : ℝ → E} {x : ℝ}
    (h : ¬ SymmDifferentiableAt f x) : symmDeriv f x = 0 := by
  classical
  rw [symmDeriv_def, dite_eq_right h]

/-- The Schwarz (Riemann) second difference quotient
`(h ^ 2)⁻¹ • (f (x + h) + f (x - h) - 2 • f x)` of `f : ℝ → E` at `x` with step `h`. -/
noncomputable def schwarzDiffQuot (f : ℝ → E) (x h : ℝ) : E :=
  (h ^ 2)⁻¹ • (f (x + h) + f (x - h) - (2 : ℝ) • f x)

/-- At step `h = 0`, the Schwarz second difference quotient vanishes. -/
@[simp high]
theorem schwarzDiffQuot_zero (f : ℝ → E) (x : ℝ) : schwarzDiffQuot f x 0 = 0 := by
  simp [schwarzDiffQuot]

/-- Pointwise evaluation formula for `schwarzDiffQuot`. -/
@[simp, grind =]
theorem schwarzDiffQuot_apply (f : ℝ → E) (x h : ℝ) :
    schwarzDiffQuot f x h = (h ^ 2)⁻¹ • (f (x + h) + f (x - h) - (2 : ℝ) • f x) := rfl

/-- `schwarzDiffQuot f x` is an even function of the step `h`. -/
theorem schwarzDiffQuot_neg (f : ℝ → E) (x h : ℝ) :
    schwarzDiffQuot f x (-h) = schwarzDiffQuot f x h := by
  rw [schwarzDiffQuot_apply, schwarzDiffQuot_apply, neg_sq, sub_neg_eq_add, ← sub_eq_add_neg,
    add_comm (f (x - h))]

/-- `f : ℝ → E` has Schwarz second derivative `w` at `x` if `schwarzDiffQuot f x h` tends to `w` as
`h → 0` with `h ≠ 0`. -/
def HasSchwarzDerivAt (f : ℝ → E) (w : E) (x : ℝ) : Prop :=
  Filter.Tendsto (schwarzDiffQuot f x) (𝓝[≠] 0) (𝓝 w)

/-- Definitional characterization of `HasSchwarzDerivAt`. -/
@[simp, grind =]
theorem hasSchwarzDerivAt_iff {f : ℝ → E} {w : E} {x : ℝ} :
    HasSchwarzDerivAt f w x ↔ Filter.Tendsto (schwarzDiffQuot f x) (𝓝[≠] 0) (𝓝 w) := Iff.rfl

/-- Because `schwarzDiffQuot f x` is even in `h`, `HasSchwarzDerivAt f w x` is equivalent to
convergence of `schwarzDiffQuot f x` along `𝓝[>] 0`. -/
theorem hasSchwarzDerivAt_iff_tendsto_nhdsGT {f : ℝ → E} {w : E} {x : ℝ} :
    HasSchwarzDerivAt f w x ↔ Filter.Tendsto (schwarzDiffQuot f x) (𝓝[>] 0) (𝓝 w) :=
  tendsto_nhdsNE_zero_iff_nhdsGT (schwarzDiffQuot_neg f x)

/-- `f : ℝ → E` is Schwarz second-differentiable at `x` if it admits a Schwarz second derivative at
`x`. -/
def SchwarzDifferentiableAt (f : ℝ → E) (x : ℝ) : Prop :=
  ∃ w : E, HasSchwarzDerivAt f w x

/-- Definitional characterization of `SchwarzDifferentiableAt`. -/
@[simp, grind =]
theorem schwarzDifferentiableAt_iff {f : ℝ → E} {x : ℝ} :
    SchwarzDifferentiableAt f x ↔ ∃ w : E, HasSchwarzDerivAt f w x := Iff.rfl

/-- The Schwarz second derivative of `f : ℝ → E` at `x`, or `0` if `f` is not Schwarz
differentiable at `x`. -/
noncomputable def schwarzDeriv (f : ℝ → E) (x : ℝ) : E := by
  classical exact if h : SchwarzDifferentiableAt f x then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `schwarzDeriv`. -/
theorem schwarzDeriv_def (f : ℝ → E) (x : ℝ) [Decidable (SchwarzDifferentiableAt f x)] :
    schwarzDeriv f x = if h : SchwarzDifferentiableAt f x then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Uniqueness of the Schwarz second derivative at `x`. -/
theorem HasSchwarzDerivAt.unique {f : ℝ → E} {w₁ w₂ : E} {x : ℝ}
    (h₁ : HasSchwarzDerivAt f w₁ x) (h₂ : HasSchwarzDerivAt f w₂ x) : w₁ = w₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Schwarz differentiability witness from `HasSchwarzDerivAt`. -/
theorem HasSchwarzDerivAt.schwarzDifferentiableAt {f : ℝ → E} {w : E} {x : ℝ}
    (h : HasSchwarzDerivAt f w x) : SchwarzDifferentiableAt f x :=
  ⟨w, h⟩

/-- `schwarzDeriv f x` is the Schwarz second derivative of `f` at `x` whenever
`SchwarzDifferentiableAt f x` holds. -/
theorem SchwarzDifferentiableAt.hasSchwarzDerivAt {f : ℝ → E} {x : ℝ}
    (h : SchwarzDifferentiableAt f x) : HasSchwarzDerivAt f (schwarzDeriv f x) x := by
  classical
  rw [schwarzDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any Schwarz second derivative `w` of `f` at `x` equals `schwarzDeriv f x`. -/
theorem HasSchwarzDerivAt.schwarzDeriv {f : ℝ → E} {w : E} {x : ℝ} (h : HasSchwarzDerivAt f w x) :
    schwarzDeriv f x = w :=
  h.schwarzDifferentiableAt.hasSchwarzDerivAt.unique h

/-- Totalized fallback: `schwarzDeriv f x = 0` when `f` is not Schwarz differentiable at `x`. -/
theorem schwarzDeriv_zero_of_not_schwarzDifferentiableAt {f : ℝ → E} {x : ℝ}
    (h : ¬ SchwarzDifferentiableAt f x) : schwarzDeriv f x = 0 := by
  classical
  rw [schwarzDeriv_def, dite_eq_right h]

end Defs

/-! ### 2. Extended-Real Upper and Lower Schwarz Derivatives -/

namespace Real

/-- The upper Schwarz second derivative
`limsup_{h → 0⁺} ((g (x + h) + g (x - h) - 2 * g x) / h ^ 2)` of `g : ℝ → ℝ` at `x`, valued in
`EReal`. -/
noncomputable def upperSchwarzDeriv (g : ℝ → ℝ) (x : ℝ) : EReal :=
  Filter.limsup (fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal)) (𝓝[>] 0)

/-- The lower Schwarz second derivative
`liminf_{h → 0⁺} ((g (x + h) + g (x - h) - 2 * g x) / h ^ 2)` of `g : ℝ → ℝ` at `x`, valued in
`EReal`. -/
noncomputable def lowerSchwarzDeriv (g : ℝ → ℝ) (x : ℝ) : EReal :=
  Filter.liminf (fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `Real.upperSchwarzDeriv`. -/
theorem upperSchwarzDeriv_def (g : ℝ → ℝ) (x : ℝ) :
    upperSchwarzDeriv g x =
      Filter.limsup (fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal)) (𝓝[>] 0) := rfl

/-- Definitional unfolding of `Real.lowerSchwarzDeriv`. -/
theorem lowerSchwarzDeriv_def (g : ℝ → ℝ) (x : ℝ) :
    lowerSchwarzDeriv g x =
      Filter.liminf (fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal)) (𝓝[>] 0) := rfl

/-- At every point `x : ℝ`, the lower Schwarz derivative is at most the upper Schwarz derivative. -/
theorem lowerSchwarzDeriv_le_upperSchwarzDeriv (g : ℝ → ℝ) (x : ℝ) :
    lowerSchwarzDeriv g x ≤ upperSchwarzDeriv g x := Filter.liminf_le_limsup

end Real

section ERealBridge

/-- If `g : ℝ → ℝ` has Schwarz derivative `w` at `x`, then its upper Schwarz derivative equals
`(w : EReal)`. -/
theorem HasSchwarzDerivAt.upperSchwarzDeriv_eq {g : ℝ → ℝ} {w x : ℝ}
    (h : HasSchwarzDerivAt g w x) : Real.upperSchwarzDeriv g x = w :=
  (EReal.tendsto_coe.mpr (hasSchwarzDerivAt_iff_tendsto_nhdsGT.mp h)).limsup_eq

/-- If `g : ℝ → ℝ` has Schwarz derivative `w` at `x`, then its lower Schwarz derivative equals
`(w : EReal)`. -/
theorem HasSchwarzDerivAt.lowerSchwarzDeriv_eq {g : ℝ → ℝ} {w x : ℝ}
    (h : HasSchwarzDerivAt g w x) : Real.lowerSchwarzDeriv g x = w :=
  (EReal.tendsto_coe.mpr (hasSchwarzDerivAt_iff_tendsto_nhdsGT.mp h)).liminf_eq

/-- `g : ℝ → ℝ` has finite Schwarz second derivative `w` at `x` if and only if both its lower and
upper Schwarz derivatives at `x` equal `(w : EReal)`. -/
theorem hasSchwarzDerivAt_iff_lowerSchwarzDeriv_eq_upperSchwarzDeriv {g : ℝ → ℝ} {w x : ℝ} :
    HasSchwarzDerivAt g w x ↔
      Real.lowerSchwarzDeriv g x = w ∧ Real.upperSchwarzDeriv g x = w := by
  refine ⟨fun h ↦ ⟨h.lowerSchwarzDeriv_eq, h.upperSchwarzDeriv_eq⟩, fun ⟨hinf, hsup⟩ ↦ ?_⟩
  rw [hasSchwarzDerivAt_iff_tendsto_nhdsGT, ← EReal.tendsto_coe]
  exact tendsto_of_liminf_eq_limsup hinf hsup

end ERealBridge

/-! ### 3. Calculus Rules, Second-Derivative Bridge, and Extremum Laws -/

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `f : ℝ → E` has right derivative `v_pos` and left derivative `v_neg` at `x`, then `f` has
symmetric derivative `(2 : ℝ)⁻¹ • (v_pos + v_neg)` at `x`. -/
theorem HasSymmDerivAt.of_hasDerivWithinAt {f : ℝ → E} {v_pos v_neg : E} {x : ℝ}
    (hpos : HasDerivWithinAt f v_pos (Set.Ici x) x)
    (hneg : HasDerivWithinAt f v_neg (Set.Iic x) x) :
    HasSymmDerivAt f ((2 : ℝ)⁻¹ • (v_pos + v_neg)) x := by
  rw [hasSymmDerivAt_iff_tendsto_nhdsGT]
  have hp : Filter.Tendsto (slope f x) (𝓝[>] x) (𝓝 v_pos) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hpos.Ioi_of_Ici
  have hm : Filter.Tendsto (slope f x) (𝓝[<] x) (𝓝 v_neg) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hneg.Iio_of_Iic
  have hp0 : Filter.Tendsto (fun h : ℝ ↦ slope f x (x + h)) (𝓝[>] 0) (𝓝 v_pos) := by
    refine hp.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Continuous fun h : ℝ ↦ x + h := continuous_const.add continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right x hh
  have hm0 : Filter.Tendsto (fun h : ℝ ↦ slope f x (x - h)) (𝓝[>] 0) (𝓝 v_neg) := by
    refine hm.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Continuous fun h : ℝ ↦ x - h := continuous_const.sub continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact sub_lt_self x hh
  refine ((hp0.add hm0).const_smul (2 : ℝ)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (_ : 0 < h)
  rw [symmDiffQuot_apply, slope_def_module, slope_def_module, add_sub_cancel_left,
    sub_sub_cancel_left, inv_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_right,
    smul_smul, ← mul_inv, mul_comm]

/-- Classical differentiability at `x` implies symmetric differentiability with the same derivative.
-/
theorem HasDerivAt.hasSymmDerivAt {f : ℝ → E} {v : E} {x : ℝ} (h : HasDerivAt f v x) :
    HasSymmDerivAt f v x := by
  have havg := HasSymmDerivAt.of_hasDerivWithinAt
    (h.hasDerivWithinAt (s := Set.Ici x)) (h.hasDerivWithinAt (s := Set.Iic x))
  have htwo : (2 : ℝ)⁻¹ • (v + v) = v := by
    rw [← two_smul ℝ v, smul_smul]; norm_num
  rwa [htwo] at havg

/-- If `f` is differentiable at `x`, then `f` is symmetrically differentiable at `x`. -/
theorem DifferentiableAt.symmDifferentiableAt {f : ℝ → E} {x : ℝ} (h : DifferentiableAt ℝ f x) :
    SymmDifferentiableAt f x :=
  h.hasDerivAt.hasSymmDerivAt.symmDifferentiableAt

/-- If `f` is differentiable at `x`, its symmetric derivative equals its classical derivative. -/
theorem DifferentiableAt.symmDeriv_eq_deriv {f : ℝ → E} {x : ℝ} (h : DifferentiableAt ℝ f x) :
    symmDeriv f x = deriv f x :=
  h.hasDerivAt.hasSymmDerivAt.symmDeriv

/-- Local evenness around `x` implies vanishing symmetric derivative at `x`. -/
theorem HasSymmDerivAt.of_eventually_even {f : ℝ → E} {x : ℝ}
    (heven : ∀ᶠ h in 𝓝 0, f (x + h) = f (x - h)) : HasSymmDerivAt f 0 x := by
  rw [hasSymmDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds heven] with h hh
  simp [hh]

/-- Local midpoint oddness around `x` (`f (x + h) + f (x - h) = 2 • f x` near `h = 0`) implies
vanishing Schwarz derivative at `x`. -/
theorem HasSchwarzDerivAt.of_eventually_odd {f : ℝ → E} {x : ℝ}
    (hodd : ∀ᶠ h in 𝓝 0, f (x + h) + f (x - h) = (2 : ℝ) • f x) : HasSchwarzDerivAt f 0 x := by
  rw [hasSchwarzDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hodd] with h hh
  simp [hh]

/-- **Pointwise Second-Derivative Bridge**: if `f : ℝ → E` has classical first derivative `f'` on a
neighborhood of `x` and `f'` has classical derivative `w` at `x`, then `f` has Schwarz second
derivative `w` at `x`. -/
theorem HasSchwarzDerivAt.of_hasDerivAt_deriv {f f' : ℝ → E} {w : E} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' w x) :
    HasSchwarzDerivAt f w x := by
  rw [hasSchwarzDerivAt_iff_tendsto_nhdsGT, Metric.tendsto_nhds]
  intro ε hε
  have hf'lim : ∀ᶠ y in 𝓝 x, ‖f' y - f' x - (y - x) • w‖ ≤ (ε / 4) * ‖y - x‖ := by
    have ho := hf'.hasFDerivAt.isLittleO.bound (show 0 < ε / 4 by linarith)
    filter_upwards [ho] with y hy
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using hy
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hf'lim
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with h ⟨hh0, hhδ⟩
  have hh1 : h < δ₁ := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hh2 : h < δ₂ := lt_of_lt_of_le hhδ (min_le_right _ _)
  let φ : ℝ → E := fun t ↦ f (x + t) + f (x - t) - (2 : ℝ) • f x - (t ^ 2) • w
  let φ' : ℝ → E := fun t ↦ f' (x + t) - f' (x - t) - (2 * t) • w
  have hφ : ∀ t ∈ Icc 0 h, HasDerivWithinAt φ (φ' t) (Icc 0 h) t := by
    intro t ht
    have hp : dist (x + t) x < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]; linarith [ht.2]
    have hm : dist (x - t) x < δ₁ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ f (x + s)) (f' (x + t)) t := by
      simpa [Function.comp_def] using (hb₁ hp).scomp t ((hasDerivAt_id t).const_add x)
    have hd2 : HasDerivAt (fun s : ℝ ↦ f (x - s)) (-f' (x - t)) t := by
      simpa [Function.comp_def] using
        (hb₁ hm).scomp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))
    have hd3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2) • w) ((2 * t) • w) t := by
      simpa [Nat.cast_ofNat] using (hasDerivAt_pow 2 t).smul_const w
    exact (((hd1.add hd2).sub_const ((2 : ℝ) • f x)).sub hd3).hasDerivWithinAt.congr_deriv
      (by simp [φ', sub_eq_add_neg])
  have hbound : ∀ t ∈ Icc 0 h, ‖φ' t‖ ≤ (ε / 2) * h := by
    intro t ht
    have hp : dist (x + t) x < δ₂ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]; linarith [ht.2]
    have hm : dist (x - t) x < δ₂ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.1]; linarith [ht.2]
    have hsplit : φ' t = (f' (x + t) - f' x - ((x + t) - x) • w) -
        (f' (x - t) - f' x - ((x - t) - x) • w) := by
      dsimp [φ']
      rw [add_sub_cancel_left, sub_sub_cancel_left, neg_smul, two_mul, add_smul]
      abel
    rw [hsplit]
    calc ‖(f' (x + t) - f' x - ((x + t) - x) • w) -
            (f' (x - t) - f' x - ((x - t) - x) • w)‖
      _ ≤ ‖f' (x + t) - f' x - ((x + t) - x) • w‖ +
            ‖f' (x - t) - f' x - ((x - t) - x) • w‖ := norm_sub_le _ _
      _ ≤ (ε / 4) * ‖(x + t) - x‖ + (ε / 4) * ‖(x - t) - x‖ := add_le_add (hb₂ hp) (hb₂ hm)
      _ = (ε / 2) * t := by
            rw [add_sub_cancel_left, sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ht.1]; ring
      _ ≤ (ε / 2) * h := by gcongr; exact ht.2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound (convex_Icc 0 h)
    (left_mem_Icc.mpr hh0.le) (right_mem_Icc.mpr hh0.le)
  have hφ0 : φ 0 = 0 := by simp [φ, two_smul]
  rw [hφ0, sub_zero, sub_zero, Real.norm_of_nonneg hh0.le] at hmvt
  have hquot : schwarzDiffQuot f x h - w = (h ^ 2)⁻¹ • φ h := by
    have hh2ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh0.ne'
    rw [schwarzDiffQuot_apply]
    change _ = (h ^ 2)⁻¹ • (f (x + h) + f (x - h) - (2 : ℝ) • f x - (h ^ 2) • w)
    rw [smul_sub, smul_sub, inv_smul_smul₀ hh2ne, ← smul_sub]
  rw [dist_eq_norm, hquot, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hh0]
  calc (h ^ 2)⁻¹ * ‖φ h‖ ≤ (h ^ 2)⁻¹ * ((ε / 2) * h * h) := by gcongr
    _ = ε / 2 := by field_simp [hh0.ne']
    _ < ε := by linarith

/-- If `f : ℝ → E` is $C^2$ at `x`, then `f` has Schwarz second derivative `iteratedDeriv 2 f x` at
`x`. -/
theorem ContDiffAt.hasSchwarzDerivAt {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasSchwarzDerivAt f (iteratedDeriv 2 f x) x := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hdf : ∀ᶠ y in 𝓝 x, HasDerivAt f (deriv f y) y :=
    hev.mono fun y hy ↦ (hy.differentiableAt (by norm_num)).hasDerivAt
  have hdf' : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact HasSchwarzDerivAt.of_hasDerivAt_deriv hdf hdf'

/-- Linearity of `symmDiffQuot` under pointwise addition. -/
theorem symmDiffQuot_add (f₁ f₂ : ℝ → E) (x h : ℝ) :
    symmDiffQuot (fun t ↦ f₁ t + f₂ t) x h = symmDiffQuot f₁ x h + symmDiffQuot f₂ x h := by
  rw [symmDiffQuot_apply, symmDiffQuot_apply, symmDiffQuot_apply, ← smul_add]; congr 1; abel

/-- Linearity of `symmDiffQuot` under pointwise negation. -/
theorem symmDiffQuot_neg_fun (f : ℝ → E) (x h : ℝ) :
    symmDiffQuot (fun t ↦ -f t) x h = -symmDiffQuot f x h := by
  rw [symmDiffQuot_apply, symmDiffQuot_apply, ← smul_neg]; congr 1; abel

/-- Linearity of `symmDiffQuot` under pointwise subtraction. -/
theorem symmDiffQuot_sub (f₁ f₂ : ℝ → E) (x h : ℝ) :
    symmDiffQuot (fun t ↦ f₁ t - f₂ t) x h = symmDiffQuot f₁ x h - symmDiffQuot f₂ x h := by
  rw [symmDiffQuot_apply, symmDiffQuot_apply, symmDiffQuot_apply, ← smul_sub]; congr 1; abel

/-- Linearity of `symmDiffQuot` under scalar multiplication. -/
theorem symmDiffQuot_const_smul (c : ℝ) (f : ℝ → E) (x h : ℝ) :
    symmDiffQuot (fun t ↦ c • f t) x h = c • symmDiffQuot f x h := by
  rw [symmDiffQuot_apply, symmDiffQuot_apply, ← smul_sub, smul_comm]

/-- Pointwise addition of symmetric derivatives. -/
theorem HasSymmDerivAt.add {f₁ f₂ : ℝ → E} {v₁ v₂ : E} {x : ℝ}
    (h₁ : HasSymmDerivAt f₁ v₁ x) (h₂ : HasSymmDerivAt f₂ v₂ x) :
    HasSymmDerivAt (fun t ↦ f₁ t + f₂ t) (v₁ + v₂) x :=
  (Filter.Tendsto.add h₁ h₂).congr fun h ↦ (symmDiffQuot_add f₁ f₂ x h).symm

/-- Pointwise negation of symmetric derivatives. -/
theorem HasSymmDerivAt.neg {f : ℝ → E} {v : E} {x : ℝ} (hf : HasSymmDerivAt f v x) :
    HasSymmDerivAt (fun t ↦ -f t) (-v) x :=
  (Filter.Tendsto.neg hf).congr fun h ↦ (symmDiffQuot_neg_fun f x h).symm

/-- Pointwise subtraction of symmetric derivatives. -/
theorem HasSymmDerivAt.sub {f₁ f₂ : ℝ → E} {v₁ v₂ : E} {x : ℝ}
    (h₁ : HasSymmDerivAt f₁ v₁ x) (h₂ : HasSymmDerivAt f₂ v₂ x) :
    HasSymmDerivAt (fun t ↦ f₁ t - f₂ t) (v₁ - v₂) x :=
  (Filter.Tendsto.sub h₁ h₂).congr fun h ↦ (symmDiffQuot_sub f₁ f₂ x h).symm

/-- Scalar multiplication of symmetric derivatives. -/
theorem HasSymmDerivAt.const_smul (c : ℝ) {f : ℝ → E} {v : E} {x : ℝ}
    (hf : HasSymmDerivAt f v x) : HasSymmDerivAt (fun t ↦ c • f t) (c • v) x :=
  (Filter.Tendsto.const_smul hf c).congr fun h ↦ (symmDiffQuot_const_smul c f x h).symm

/-- Post-composition with a continuous linear map preserves symmetric derivatives. -/
theorem ContinuousLinearMap.comp_hasSymmDerivAt (L : E →L[ℝ] F) {f : ℝ → E} {v : E} {x : ℝ}
    (hf : HasSymmDerivAt f v x) : HasSymmDerivAt (fun t ↦ L (f t)) (L v) x :=
  ((L.continuous.tendsto v).comp hf).congr fun h ↦ by
    dsimp [Function.comp_def, symmDiffQuot]
    rw [map_smul, map_sub]

/-- Linearity of `schwarzDiffQuot` under pointwise addition. -/
theorem schwarzDiffQuot_add (f₁ f₂ : ℝ → E) (x h : ℝ) :
    schwarzDiffQuot (fun t ↦ f₁ t + f₂ t) x h =
      schwarzDiffQuot f₁ x h + schwarzDiffQuot f₂ x h := by
  rw [schwarzDiffQuot_apply, schwarzDiffQuot_apply, schwarzDiffQuot_apply, ← smul_add]
  congr 1; rw [smul_add]; abel

/-- Linearity of `schwarzDiffQuot` under pointwise negation. -/
theorem schwarzDiffQuot_neg_fun (f : ℝ → E) (x h : ℝ) :
    schwarzDiffQuot (fun t ↦ -f t) x h = -schwarzDiffQuot f x h := by
  rw [schwarzDiffQuot_apply, schwarzDiffQuot_apply, ← smul_neg]
  congr 1; rw [smul_neg]; abel

/-- Linearity of `schwarzDiffQuot` under pointwise subtraction. -/
theorem schwarzDiffQuot_sub (f₁ f₂ : ℝ → E) (x h : ℝ) :
    schwarzDiffQuot (fun t ↦ f₁ t - f₂ t) x h =
      schwarzDiffQuot f₁ x h - schwarzDiffQuot f₂ x h := by
  rw [schwarzDiffQuot_apply, schwarzDiffQuot_apply, schwarzDiffQuot_apply, ← smul_sub]
  congr 1; rw [smul_sub]; abel

/-- Linearity of `schwarzDiffQuot` under scalar multiplication. -/
theorem schwarzDiffQuot_const_smul (c : ℝ) (f : ℝ → E) (x h : ℝ) :
    schwarzDiffQuot (fun t ↦ c • f t) x h = c • schwarzDiffQuot f x h := by
  rw [schwarzDiffQuot_apply, schwarzDiffQuot_apply, smul_comm c (h ^ 2)⁻¹]
  congr 1; rw [smul_sub, smul_add, smul_comm c (2 : ℝ)]

/-- Pointwise addition of Schwarz second derivatives. -/
theorem HasSchwarzDerivAt.add {f₁ f₂ : ℝ → E} {w₁ w₂ : E} {x : ℝ}
    (h₁ : HasSchwarzDerivAt f₁ w₁ x) (h₂ : HasSchwarzDerivAt f₂ w₂ x) :
    HasSchwarzDerivAt (fun t ↦ f₁ t + f₂ t) (w₁ + w₂) x :=
  (Filter.Tendsto.add h₁ h₂).congr fun h ↦ (schwarzDiffQuot_add f₁ f₂ x h).symm

/-- Pointwise negation of Schwarz second derivatives. -/
theorem HasSchwarzDerivAt.neg {f : ℝ → E} {w : E} {x : ℝ} (hf : HasSchwarzDerivAt f w x) :
    HasSchwarzDerivAt (fun t ↦ -f t) (-w) x :=
  (Filter.Tendsto.neg hf).congr fun h ↦ (schwarzDiffQuot_neg_fun f x h).symm

/-- Pointwise subtraction of Schwarz second derivatives. -/
theorem HasSchwarzDerivAt.sub {f₁ f₂ : ℝ → E} {w₁ w₂ : E} {x : ℝ}
    (h₁ : HasSchwarzDerivAt f₁ w₁ x) (h₂ : HasSchwarzDerivAt f₂ w₂ x) :
    HasSchwarzDerivAt (fun t ↦ f₁ t - f₂ t) (w₁ - w₂) x :=
  (Filter.Tendsto.sub h₁ h₂).congr fun h ↦ (schwarzDiffQuot_sub f₁ f₂ x h).symm

/-- Scalar multiplication of Schwarz second derivatives. -/
theorem HasSchwarzDerivAt.const_smul (c : ℝ) {f : ℝ → E} {w : E} {x : ℝ}
    (hf : HasSchwarzDerivAt f w x) : HasSchwarzDerivAt (fun t ↦ c • f t) (c • w) x :=
  (Filter.Tendsto.const_smul hf c).congr fun h ↦ (schwarzDiffQuot_const_smul c f x h).symm

/-- Post-composition with a continuous linear map preserves Schwarz second derivatives. -/
theorem ContinuousLinearMap.comp_hasSchwarzDerivAt (L : E →L[ℝ] F) {f : ℝ → E} {w : E} {x : ℝ}
    (hf : HasSchwarzDerivAt f w x) : HasSchwarzDerivAt (fun t ↦ L (f t)) (L w) x :=
  ((L.continuous.tendsto w).comp hf).congr fun h ↦ by
    dsimp [Function.comp_def, schwarzDiffQuot]
    rw [map_smul, map_sub, map_add, map_smul]

end Calculus

section ScalarCalculus

/-- Adding an affine function `t ↦ m * t + d` leaves every Schwarz second difference quotient
unchanged. -/
theorem schwarzDiffQuot_add_affine (g : ℝ → ℝ) (m d x h : ℝ) :
    schwarzDiffQuot (fun t ↦ g t + (m * t + d)) x h = schwarzDiffQuot g x h := by
  simp only [schwarzDiffQuot_apply, smul_eq_mul]
  congr 1
  ring

/-- Adding `t ↦ c * t ^ 2` shifts the Schwarz second difference quotient by `2 * c` at any nonzero
step `h`. -/
theorem schwarzDiffQuot_add_mul_sq (g : ℝ → ℝ) (c x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    schwarzDiffQuot (fun t ↦ g t + c * t ^ 2) x h = schwarzDiffQuot g x h + 2 * c := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  simp only [schwarzDiffQuot_apply, smul_eq_mul]
  field_simp [hh2]
  ring

namespace Real

/-- Negating `g` exchanges upper and lower Schwarz derivatives with a sign flip. -/
@[simp]
theorem upperSchwarzDeriv_neg (g : ℝ → ℝ) (x : ℝ) :
    upperSchwarzDeriv (fun t ↦ -g t) x = -lowerSchwarzDeriv g x := by
  simp_rw [upperSchwarzDeriv_def, lowerSchwarzDeriv_def, schwarzDiffQuot_neg_fun, EReal.coe_neg]
  exact EReal.limsup_neg

/-- Negating `g` exchanges lower and upper Schwarz derivatives with a sign flip. -/
@[simp]
theorem lowerSchwarzDeriv_neg (g : ℝ → ℝ) (x : ℝ) :
    lowerSchwarzDeriv (fun t ↦ -g t) x = -upperSchwarzDeriv g x := by
  simp_rw [lowerSchwarzDeriv_def, upperSchwarzDeriv_def, schwarzDiffQuot_neg_fun, EReal.coe_neg]
  exact EReal.liminf_neg

/-- Adding an affine function `t ↦ m * t + d` leaves `upperSchwarzDeriv` unchanged. -/
@[simp]
theorem upperSchwarzDeriv_add_affine (g : ℝ → ℝ) (m d x : ℝ) :
    upperSchwarzDeriv (fun t ↦ g t + (m * t + d)) x = upperSchwarzDeriv g x := by
  simp only [upperSchwarzDeriv_def, schwarzDiffQuot_add_affine]

/-- Adding an affine function `t ↦ m * t + d` leaves `lowerSchwarzDeriv` unchanged. -/
@[simp]
theorem lowerSchwarzDeriv_add_affine (g : ℝ → ℝ) (m d x : ℝ) :
    lowerSchwarzDeriv (fun t ↦ g t + (m * t + d)) x = lowerSchwarzDeriv g x := by
  simp only [lowerSchwarzDeriv_def, schwarzDiffQuot_add_affine]

/-- Adding `t ↦ c * t ^ 2` shifts `upperSchwarzDeriv` unconditionally by `(2 * c : EReal)`. -/
@[simp]
theorem upperSchwarzDeriv_add_mul_sq (g : ℝ → ℝ) (c x : ℝ) :
    upperSchwarzDeriv (fun t ↦ g t + c * t ^ 2) x =
      upperSchwarzDeriv g x + ((2 * c : ℝ) : EReal) := by
  rw [upperSchwarzDeriv_def, upperSchwarzDeriv_def]
  have hev :
      (fun h : ℝ ↦ ((schwarzDiffQuot (fun t ↦ g t + c * t ^ 2) x h : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal) + ((2 * c : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [schwarzDiffQuot_add_mul_sq g c x hh.ne', EReal.coe_add]
  rw [Filter.limsup_congr hev]
  exact ((EReal.addRightCoeOrderIso (2 * c)).limsup_apply
    (u := fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal)) (f := 𝓝[>] 0)).symm

/-- Adding `t ↦ c * t ^ 2` shifts `lowerSchwarzDeriv` unconditionally by `(2 * c : EReal)`. -/
@[simp]
theorem lowerSchwarzDeriv_add_mul_sq (g : ℝ → ℝ) (c x : ℝ) :
    lowerSchwarzDeriv (fun t ↦ g t + c * t ^ 2) x =
      lowerSchwarzDeriv g x + ((2 * c : ℝ) : EReal) := by
  rw [lowerSchwarzDeriv_def, lowerSchwarzDeriv_def]
  have hev :
      (fun h : ℝ ↦ ((schwarzDiffQuot (fun t ↦ g t + c * t ^ 2) x h : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal) + ((2 * c : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [schwarzDiffQuot_add_mul_sq g c x hh.ne', EReal.coe_add]
  rw [Filter.liminf_congr hev]
  exact ((EReal.addRightCoeOrderIso (2 * c)).liminf_apply
    (u := fun h : ℝ ↦ ((schwarzDiffQuot g x h : ℝ) : EReal)) (f := 𝓝[>] 0)).symm

end Real

/-- At a local maximum `x`, the upper Schwarz derivative of `g : ℝ → ℝ` is nonpositive. -/
theorem IsLocalMax.upperSchwarzDeriv_nonpos {g : ℝ → ℝ} {x : ℝ} (hmax : IsLocalMax g x) :
    Real.upperSchwarzDeriv g x ≤ 0 := by
  rw [Real.upperSchwarzDeriv_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  have hle : ∀ᶠ y in 𝓝 x, g y ≤ g x := hmax
  have hc_add : Continuous fun h : ℝ ↦ x + h := continuous_const.add continuous_id
  have hc_sub : Continuous fun h : ℝ ↦ x - h := continuous_const.sub continuous_id
  have hp : ∀ᶠ h in 𝓝 (0 : ℝ), g (x + h) ≤ g x :=
    (hc_add.tendsto 0).eventually (by simpa using hle)
  have hm : ∀ᶠ h in 𝓝 (0 : ℝ), g (x - h) ≤ g x :=
    (hc_sub.tendsto 0).eventually (by simpa using hle)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hp.and hm)] with h ⟨h1, h2⟩
  rw [EReal.coe_nonpos, schwarzDiffQuot_apply, smul_eq_mul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg h)) (by linarith)

/-- At a local maximum `x`, any finite Schwarz second derivative `w` of `g` satisfies `w ≤ 0`. -/
theorem IsLocalMax.hasSchwarzDerivAt_nonpos {g : ℝ → ℝ} {w x : ℝ} (hmax : IsLocalMax g x)
    (hg : HasSchwarzDerivAt g w x) : w ≤ 0 := by
  have hle := hmax.upperSchwarzDeriv_nonpos
  rwa [hg.upperSchwarzDeriv_eq, EReal.coe_nonpos] at hle

/-- At a local minimum `x`, the lower Schwarz derivative of `g : ℝ → ℝ` is nonnegative. -/
theorem IsLocalMin.lowerSchwarzDeriv_nonneg {g : ℝ → ℝ} {x : ℝ} (hmin : IsLocalMin g x) :
    0 ≤ Real.lowerSchwarzDeriv g x := by
  simpa using hmin.neg.upperSchwarzDeriv_nonpos

/-- At a local minimum `x`, any finite Schwarz second derivative `w` of `g` satisfies `0 ≤ w`. -/
theorem IsLocalMin.hasSchwarzDerivAt_nonneg {g : ℝ → ℝ} {w x : ℝ} (hmin : IsLocalMin g x)
    (hg : HasSchwarzDerivAt g w x) : 0 ≤ w := by
  have hle := hmin.lowerSchwarzDeriv_nonneg
  rwa [hg.lowerSchwarzDeriv_eq, EReal.coe_nonneg] at hle

end ScalarCalculus
