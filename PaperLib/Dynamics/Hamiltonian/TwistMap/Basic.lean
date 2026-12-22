module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Exact Area-Preserving Monotone Twist Maps and Generating Functions

This module introduces exact area-preserving monotone twist maps of the cylinder cover `ℝ × ℝ`
together with their generating-function duality:

- Exact monotone twist maps (`Dynamics.IsExactMonotoneTwistMap`), the Chirikov–Taylor standard map
  (`Dynamics.chirikovStandardMap`, `Dynamics.chirikovPotential`) as an explicit positive witness,
  and twistless horizontal shifts as negative witnesses.
- Symplectic unit-Jacobian determinant (`Dynamics.jacobian_det_eq_one_of_exact`) for `C²` exact
  maps, global fiberwise strict monotonicity and bijectivity (`Dynamics.twistFiberInv`), joint `C¹`
  (and `C²`) regularity via `TauCeti`'s `HasStrictFDerivAt.jointImplicitFunctionOfProdDomain`, and
  the generating-function relations (`Dynamics.twistGeneratingFunction`) including negativity and
  symmetry of the mixed second partial derivatives.

## Main declarations

- `Dynamics.IsExactMonotoneTwistMap`, `Dynamics.chirikovStandardMap`, `Dynamics.chirikovPotential`:
  exact monotone twist predicate and the Chirikov–Taylor standard map.
- `Dynamics.jacobian_det_eq_one_of_exact`, `Dynamics.twistFiberInv`,
  `Dynamics.twistGeneratingFunction`: unit Jacobian determinant, global fiber inverse, and
  generating function.
- `Dynamics.IsExactMonotoneTwistMap.contDiff_uncurry_twistFiberInv`,
  `Dynamics.IsExactMonotoneTwistMap.neg_deriv_fst_twistGeneratingFunction`,
  `Dynamics.IsExactMonotoneTwistMap.deriv_snd_twistGeneratingFunction`,
  `Dynamics.IsExactMonotoneTwistMap.deriv_deriv_twistGeneratingFunction`,
  `Dynamics.IsExactMonotoneTwistMap.deriv_deriv_symm_twistGeneratingFunction`: generating-function
  regularity and first/second partial derivative laws.

## References

* David Blessing, J. D. Mireles James, *Weighted Birkhoff Averages and the Parameterization
  Method*, arXiv:2306.16597 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter Function Topology
open scoped ContDiff

/-! ### Exact area-preserving monotone twist maps and the Chirikov–Taylor standard map -/

section ExactMonotoneTwist

/-- A map `F : ℝ × ℝ → ℝ × ℝ` with potential `S : ℝ × ℝ → ℝ` is an **exact monotone twist map**
with twist constant `β₀ > 0` if `F` and `S` are `C¹`, `F` lifts a `2π`-periodic cylinder map with
`2π`-periodic potential `S`, `dS = Y dX - y dx` holds everywhere (`(X, Y) = F`), and
`∂_y X (x, y) ≥ β₀` everywhere on `ℝ × ℝ`. -/
def IsExactMonotoneTwistMap (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (β₀ : ℝ) : Prop :=
  0 < β₀ ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 S ∧
    (∀ x y : ℝ,
      (F (x + 2 * Real.pi, y)).1 = (F (x, y)).1 + 2 * Real.pi ∧
        (F (x + 2 * Real.pi, y)).2 = (F (x, y)).2 ∧
        S (x + 2 * Real.pi, y) = S (x, y)) ∧
    (∀ z dz : ℝ × ℝ,
      fderiv ℝ S z dz = (F z).2 * fderiv ℝ (Prod.fst ∘ F) z dz - z.2 * dz.1) ∧
    ∀ x y : ℝ, β₀ ≤ deriv (fun y' ↦ (F (x, y')).1) y

/-- Definitional equality for `IsExactMonotoneTwistMap`. -/
lemma isExactMonotoneTwistMap_def (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (β₀ : ℝ) :
    IsExactMonotoneTwistMap F S β₀ =
      (0 < β₀ ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 S ∧
        (∀ x y : ℝ,
          (F (x + 2 * Real.pi, y)).1 = (F (x, y)).1 + 2 * Real.pi ∧
            (F (x + 2 * Real.pi, y)).2 = (F (x, y)).2 ∧
            S (x + 2 * Real.pi, y) = S (x, y)) ∧
        (∀ z dz : ℝ × ℝ,
          fderiv ℝ S z dz = (F z).2 * fderiv ℝ (Prod.fst ∘ F) z dz - z.2 * dz.1) ∧
        ∀ x y : ℝ, β₀ ≤ deriv (fun y' ↦ (F (x, y')).1) y) :=
  rfl

/-- Unfolding characterization of `IsExactMonotoneTwistMap`. -/
@[simp, grind =]
lemma isExactMonotoneTwistMap_iff {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} :
    IsExactMonotoneTwistMap F S β₀ ↔
      0 < β₀ ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 S ∧
        (∀ x y : ℝ,
          (F (x + 2 * Real.pi, y)).1 = (F (x, y)).1 + 2 * Real.pi ∧
            (F (x + 2 * Real.pi, y)).2 = (F (x, y)).2 ∧
            S (x + 2 * Real.pi, y) = S (x, y)) ∧
        (∀ z dz : ℝ × ℝ,
          fderiv ℝ S z dz = (F z).2 * fderiv ℝ (Prod.fst ∘ F) z dz - z.2 * dz.1) ∧
        ∀ x y : ℝ, β₀ ≤ deriv (fun y' ↦ (F (x, y')).1) y :=
  Iff.rfl

/-- Strict positivity `0 < β₀` of the monotone twist constant. -/
lemma IsExactMonotoneTwistMap.pos {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) : 0 < β₀ :=
  h.1

/-- `C¹` smoothness of the twist map `F`. -/
lemma IsExactMonotoneTwistMap.contDiff_map {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) : ContDiff ℝ 1 F :=
  h.2.1

/-- `C¹` smoothness of the action potential `S`. -/
lemma IsExactMonotoneTwistMap.contDiff_potential {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) : ContDiff ℝ 1 S :=
  h.2.2.1

/-- Degree-one `2π`-equivariance of the angular coordinate `(F (x, y)).1`. -/
lemma IsExactMonotoneTwistMap.fst_add_two_pi {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) :
    (F (x + 2 * Real.pi, y)).1 = (F (x, y)).1 + 2 * Real.pi :=
  (h.2.2.2.1 x y).1

/-- `2π`-periodicity of the vertical coordinate `(F (x, y)).2`. -/
lemma IsExactMonotoneTwistMap.snd_add_two_pi {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) :
    (F (x + 2 * Real.pi, y)).2 = (F (x, y)).2 :=
  (h.2.2.2.1 x y).2.1

/-- `2π`-periodicity of the potential `S` in the angular coordinate. -/
lemma IsExactMonotoneTwistMap.potential_add_two_pi {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) :
    S (x + 2 * Real.pi, y) = S (x, y) :=
  (h.2.2.2.1 x y).2.2

/-- Exactness identity `dS_z (dz) = Y dX_z (dz) - y dx`. -/
lemma IsExactMonotoneTwistMap.fderiv_potential_apply {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (z dz : ℝ × ℝ) :
    fderiv ℝ S z dz = (F z).2 * fderiv ℝ (Prod.fst ∘ F) z dz - z.2 * dz.1 :=
  h.2.2.2.2.1 z dz

/-- Uniform positive twist lower bound `β₀ ≤ ∂_y X (x, y)`. -/
lemma IsExactMonotoneTwistMap.twist_le {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) :
    β₀ ≤ deriv (fun y' ↦ (F (x, y')).1) y :=
  h.2.2.2.2.2 x y

/-- Strict positivity `0 < ∂_y X (x, y)` at every point. -/
lemma IsExactMonotoneTwistMap.deriv_fst_pos {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) :
    0 < deriv (fun y' ↦ (F (x, y')).1) y :=
  h.pos.trans_le (h.twist_le x y)

/-- The **Chirikov–Taylor standard map** `(x, y) ↦ (x + y + k sin x, y + k sin x)` with parameter
`k : ℝ`. -/
noncomputable def chirikovStandardMap (k : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2 + k * Real.sin z.1, z.2 + k * Real.sin z.1)

/-- Definitional equality for `chirikovStandardMap`. -/
lemma chirikovStandardMap_def (k : ℝ) (z : ℝ × ℝ) :
    chirikovStandardMap k z = (z.1 + z.2 + k * Real.sin z.1, z.2 + k * Real.sin z.1) :=
  rfl

/-- First (angular) coordinate of `Dynamics.chirikovStandardMap`. -/
@[simp, grind =]
lemma chirikovStandardMap_fst (k : ℝ) (z : ℝ × ℝ) :
    (chirikovStandardMap k z).1 = z.1 + z.2 + k * Real.sin z.1 :=
  rfl

/-- Second (vertical) coordinate of `Dynamics.chirikovStandardMap`. -/
@[simp, grind =]
lemma chirikovStandardMap_snd (k : ℝ) (z : ℝ × ℝ) :
    (chirikovStandardMap k z).2 = z.2 + k * Real.sin z.1 :=
  rfl

/-- Action potential `S_k (x, y) = (1 / 2) (y + k sin x)² - k cos x` of the Chirikov–Taylor
standard map. -/
noncomputable def chirikovPotential (k : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z.2 + k * Real.sin z.1) ^ 2 - k * Real.cos z.1

/-- Definitional equality for `chirikovPotential`. -/
lemma chirikovPotential_def (k : ℝ) :
    chirikovPotential k = fun z ↦ (1 / 2 : ℝ) * (z.2 + k * Real.sin z.1) ^ 2 - k * Real.cos z.1 :=
  rfl

/-- Pointwise evaluation of `Dynamics.chirikovPotential`. -/
@[simp, grind =]
lemma chirikovPotential_apply (k : ℝ) (z : ℝ × ℝ) :
    chirikovPotential k z = (1 / 2 : ℝ) * (z.2 + k * Real.sin z.1) ^ 2 - k * Real.cos z.1 :=
  rfl

/-- For every kick amplitude `k : ℝ`, the Chirikov–Taylor standard map is an exact monotone twist
map with potential `chirikovPotential k` and twist constant `1`. -/
theorem isExactMonotoneTwistMap_chirikovStandardMap (k : ℝ) :
    IsExactMonotoneTwistMap (chirikovStandardMap k) (chirikovPotential k) 1 := by
  refine ⟨one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · have hF : chirikovStandardMap k =
        fun z : ℝ × ℝ ↦ (z.1 + z.2 + k * Real.sin z.1, z.2 + k * Real.sin z.1) :=
      funext (chirikovStandardMap_def k)
    rw [hF]
    fun_prop
  · rw [chirikovPotential_def]
    fun_prop
  · intro x y
    simp only [chirikovStandardMap_fst, chirikovStandardMap_snd, chirikovPotential_apply,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
    refine ⟨by ring, trivial, trivial⟩
  · intro z dz
    have hsin : HasFDerivAt (fun w : ℝ × ℝ ↦ k * Real.sin w.1)
        ((k * Real.cos z.1) • fst ℝ ℝ ℝ) z := by
      have hs : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sin w.1)
          (Real.cos z.1 • fst ℝ ℝ ℝ) z := by
        simpa [Function.comp_def] using
          (Real.hasStrictDerivAt_sin z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
      simpa [mul_smul] using hs.const_mul k
    have hcos : HasFDerivAt (fun w : ℝ × ℝ ↦ k * Real.cos w.1)
        ((-(k * Real.sin z.1)) • fst ℝ ℝ ℝ) z := by
      have hc : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.cos w.1)
          ((-Real.sin z.1) • fst ℝ ℝ ℝ) z := by
        simpa [Function.comp_def] using
          (Real.hasStrictDerivAt_cos z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
      simpa only [smul_neg, mul_smul, neg_smul] using hc.const_mul k
    have hv : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 + k * Real.sin w.1)
        (snd ℝ ℝ ℝ + (k * Real.cos z.1) • fst ℝ ℝ ℝ) z :=
      hasFDerivAt_snd.add hsin
    have hS : HasFDerivAt (chirikovPotential k)
        ((1 / 2 : ℝ) • ((z.2 + k * Real.sin z.1) •
            (snd ℝ ℝ ℝ + (k * Real.cos z.1) • fst ℝ ℝ ℝ) +
          (z.2 + k * Real.sin z.1) •
            (snd ℝ ℝ ℝ + (k * Real.cos z.1) • fst ℝ ℝ ℝ)) -
          (-(k * Real.sin z.1)) • fst ℝ ℝ ℝ) z := by
      have hpow : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.2 + k * Real.sin w.1) ^ 2)
          ((z.2 + k * Real.sin z.1) • (snd ℝ ℝ ℝ + (k * Real.cos z.1) • fst ℝ ℝ ℝ) +
            (z.2 + k * Real.sin z.1) • (snd ℝ ℝ ℝ + (k * Real.cos z.1) • fst ℝ ℝ ℝ)) z := by
        exact (hv.mul hv).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ sq _)
      exact (hpow.const_mul (1 / 2 : ℝ)).sub hcos
    have hX : HasFDerivAt (Prod.fst ∘ chirikovStandardMap k)
        (fst ℝ ℝ ℝ + (snd ℝ ℝ ℝ + (k * Real.cos z.1) • fst ℝ ℝ ℝ)) z := by
      have hsum : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 + (w.2 + k * Real.sin w.1))
          (fst ℝ ℝ ℝ + (snd ℝ ℝ ℝ + (k * Real.cos z.1) • fst ℝ ℝ ℝ)) z :=
        hasFDerivAt_fst.add hv
      refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      simp only [Function.comp_apply, chirikovStandardMap_fst]
      ring
    rw [hS.fderiv, hX.fderiv]
    simp only [sub_apply, add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
      chirikovStandardMap_snd]
    ring
  · intro x y
    have hd : HasDerivAt (fun y' : ℝ ↦ (chirikovStandardMap k (x, y')).1) 1 y := by
      have h1 : HasDerivAt (fun y' : ℝ ↦ y' + (x + k * Real.sin x)) 1 y := by
        simpa using (hasDerivAt_id y).add_const (x + k * Real.sin x)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ ?_)
      simp only [chirikovStandardMap_fst]
      ring
    rw [hd.deriv]

/-- A twistless horizontal translation `(x, y) ↦ (x + 1, y)` fails `IsExactMonotoneTwistMap` for
every potential `S` and constant `β₀`. -/
theorem not_isExactMonotoneTwistMap_horizontal_shift (S : ℝ × ℝ → ℝ) (β₀ : ℝ) :
    ¬ IsExactMonotoneTwistMap (fun z : ℝ × ℝ ↦ (z.1 + 1, z.2)) S β₀ := by
  intro h
  have hpos := h.pos
  have htw := h.twist_le 0 0
  dsimp only at htw
  rw [deriv_const] at htw
  linarith

/-- Non-vacuity and non-tautology separation witness for `IsExactMonotoneTwistMap` on `ℝ × ℝ`. -/
theorem exists_isExactMonotoneTwistMap_and_not :
    ∃ (F₁ F₂ : ℝ × ℝ → ℝ × ℝ) (S₁ : ℝ × ℝ → ℝ),
      IsExactMonotoneTwistMap F₁ S₁ 1 ∧
        ∀ (S : ℝ × ℝ → ℝ) (β₀ : ℝ), ¬ IsExactMonotoneTwistMap F₂ S β₀ :=
  ⟨chirikovStandardMap 1, fun z ↦ (z.1 + 1, z.2), chirikovPotential 1,
    isExactMonotoneTwistMap_chirikovStandardMap 1,
    not_isExactMonotoneTwistMap_horizontal_shift⟩

/-! ### Symplectic unit Jacobian determinant and generating-function duality -/

/-- **Unit Jacobian determinant of `C²` exact maps.** If `F : ℝ × ℝ → ℝ × ℝ` and `S : ℝ × ℝ → ℝ`
are `C²` and satisfy `dS = Y dX - y dx` (`(X, Y) = F`), then `det DF (x, y) = 1` everywhere:
`∂_x X · ∂_y Y - ∂_y X · ∂_x Y = 1`. -/
theorem jacobian_det_eq_one_of_exact {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hS : ContDiff ℝ 2 S)
    (hexact : ∀ z dz : ℝ × ℝ,
      fderiv ℝ S z dz = (F z).2 * fderiv ℝ (Prod.fst ∘ F) z dz - z.2 * dz.1)
    (x y : ℝ) :
    deriv (fun x' ↦ (F (x', y)).1) x * deriv (fun y' ↦ (F (x, y')).2) y -
      deriv (fun y' ↦ (F (x, y')).1) y * deriv (fun x' ↦ (F (x', y)).2) x = 1 := by
  set X : ℝ × ℝ → ℝ := Prod.fst ∘ F
  set Y : ℝ × ℝ → ℝ := Prod.snd ∘ F
  have hX : ContDiff ℝ 2 X := contDiff_fst.comp hF
  have hY : ContDiff ℝ 2 Y := contDiff_snd.comp hF
  have hX1 : Differentiable ℝ X := hX.differentiable two_ne_zero
  have hY1 : Differentiable ℝ Y := hY.differentiable two_ne_zero
  have hdS : Differentiable ℝ (fderiv ℝ S) :=
    (hS.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hdX : Differentiable ℝ (fderiv ℝ X) :=
    (hX.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  set z : ℝ × ℝ := (x, y)
  set e₁ : ℝ × ℝ := (1, 0)
  set e₂ : ℝ × ℝ := (0, 1)
  have hslice_Xx : deriv (fun x' ↦ (F (x', y)).1) x = fderiv ℝ X z e₁ :=
    (TauCeti.hasDerivAt_slice_left (hX1 z)).deriv
  have hslice_Xy : deriv (fun y' ↦ (F (x, y')).1) y = fderiv ℝ X z e₂ :=
    (TauCeti.hasDerivAt_slice_right (hX1 z)).deriv
  have hslice_Yx : deriv (fun x' ↦ (F (x', y)).2) x = fderiv ℝ Y z e₁ :=
    (TauCeti.hasDerivAt_slice_left (hY1 z)).deriv
  have hslice_Yy : deriv (fun y' ↦ (F (x, y')).2) y = fderiv ℝ Y z e₂ :=
    (TauCeti.hasDerivAt_slice_right (hY1 z)).deriv
  have hd1_lhs : HasDerivAt (fun y' ↦ fderiv ℝ S (x, y') e₁)
      (fderiv ℝ (fderiv ℝ S) z e₂ e₁) y :=
    TauCeti.hasDerivAt_fderiv_apply_snd (hdS z) e₁
  have hd1_rhs : HasDerivAt (fun y' ↦ Y (x, y') * fderiv ℝ X (x, y') e₁ - y')
      (fderiv ℝ Y z e₂ * fderiv ℝ X z e₁ + Y z * fderiv ℝ (fderiv ℝ X) z e₂ e₁ - 1) y := by
    have hmul := (TauCeti.hasDerivAt_slice_right (hY1 z)).mul
      (TauCeti.hasDerivAt_fderiv_apply_snd (hdX z) e₁)
    exact hmul.sub (hasDerivAt_id y)
  have heq1 : (fun y' ↦ fderiv ℝ S (x, y') e₁) =
      fun y' ↦ Y (x, y') * fderiv ℝ X (x, y') e₁ - y' := by
    ext y'
    simpa [Y, X, e₁] using hexact (x, y') e₁
  have hrel1 : fderiv ℝ (fderiv ℝ S) z e₂ e₁ =
      fderiv ℝ Y z e₂ * fderiv ℝ X z e₁ + Y z * fderiv ℝ (fderiv ℝ X) z e₂ e₁ - 1 := by
    rw [heq1] at hd1_lhs
    exact hd1_lhs.unique hd1_rhs
  have hd2_lhs : HasDerivAt (fun x' ↦ fderiv ℝ S (x', y) e₂)
      (fderiv ℝ (fderiv ℝ S) z e₁ e₂) x :=
    TauCeti.hasDerivAt_fderiv_apply_fst (hdS z) e₂
  have hd2_rhs : HasDerivAt (fun x' ↦ Y (x', y) * fderiv ℝ X (x', y) e₂)
      (fderiv ℝ Y z e₁ * fderiv ℝ X z e₂ + Y z * fderiv ℝ (fderiv ℝ X) z e₁ e₂) x :=
    (TauCeti.hasDerivAt_slice_left (hY1 z)).mul
      (TauCeti.hasDerivAt_fderiv_apply_fst (hdX z) e₂)
  have heq2 : (fun x' ↦ fderiv ℝ S (x', y) e₂) =
      fun x' ↦ Y (x', y) * fderiv ℝ X (x', y) e₂ := by
    ext x'
    simpa [Y, X, e₂] using hexact (x', y) e₂
  have hrel2 : fderiv ℝ (fderiv ℝ S) z e₁ e₂ =
      fderiv ℝ Y z e₁ * fderiv ℝ X z e₂ + Y z * fderiv ℝ (fderiv ℝ X) z e₁ e₂ := by
    rw [heq2] at hd2_lhs
    exact hd2_lhs.unique hd2_rhs
  have hsymS : fderiv ℝ (fderiv ℝ S) z e₂ e₁ = fderiv ℝ (fderiv ℝ S) z e₁ e₂ :=
    (hS.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  have hsymX : fderiv ℝ (fderiv ℝ X) z e₂ e₁ = fderiv ℝ (fderiv ℝ X) z e₁ e₂ :=
    (hX.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  rw [hsymS, hsymX] at hrel1
  rw [hslice_Xx, hslice_Xy, hslice_Yx, hslice_Yy]
  linarith

/-- Unit Jacobian determinant specialization for a `C²` exact monotone twist map. -/
theorem IsExactMonotoneTwistMap.jacobian_det_eq_one {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (hF2 : ContDiff ℝ 2 F) (hS2 : ContDiff ℝ 2 S)
    (x y : ℝ) :
    deriv (fun x' ↦ (F (x', y)).1) x * deriv (fun y' ↦ (F (x, y')).2) y -
      deriv (fun y' ↦ (F (x, y')).1) y * deriv (fun x' ↦ (F (x', y)).2) x = 1 :=
  jacobian_det_eq_one_of_exact hF2 hS2 h.fderiv_potential_apply x y

/-- Differentiability of the vertical fiber slice `y ↦ (F (x, y)).1` of an exact monotone twist
map. -/
lemma IsExactMonotoneTwistMap.differentiable_fst_snd {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℝ) :
    Differentiable ℝ (fun y ↦ (F (x, y)).1) := by
  have hX : Differentiable ℝ (Prod.fst ∘ F) :=
    (contDiff_fst.comp h.contDiff_map).differentiable one_ne_zero
  exact fun y ↦ (TauCeti.hasDerivAt_slice_right (hX (x, y))).differentiableAt

/-- **Global fiberwise strict monotonicity.** For each `x : ℝ`, `y ↦ (F (x, y)).1` is strictly
increasing on `ℝ`. -/
theorem IsExactMonotoneTwistMap.strictMono_fst {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℝ) :
    StrictMono (fun y ↦ (F (x, y)).1) :=
  strictMono_of_deriv_pos (h.deriv_fst_pos x)

/-- **Global fiberwise bijectivity.** Uniform monotone twist `∂_y X ≥ β₀ > 0` makes every fiber map
`y ↦ (F (x, y)).1` a bijection `ℝ → ℝ`. -/
theorem IsExactMonotoneTwistMap.bijective_fst {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x : ℝ) :
    Function.Bijective (fun y ↦ (F (x, y)).1) := by
  refine ⟨(h.strictMono_fst x).injective, ?_⟩
  set g : ℝ → ℝ := fun y ↦ (F (x, y)).1
  have hg_diff : Differentiable ℝ g := h.differentiable_fst_snd x
  have hg_cont : Continuous g := hg_diff.continuous
  have hlin : ∀ a b : ℝ, a < b → β₀ * (b - a) ≤ g b - g a := by
    intro a b hab
    obtain ⟨c, -, hc⟩ :=
      exists_deriv_eq_slope g hab hg_cont.continuousOn hg_diff.differentiableOn
    have hbc : 0 < b - a := sub_pos.mpr hab
    have hge : β₀ ≤ (g b - g a) / (b - a) := hc ▸ h.twist_le x c
    exact (le_div_iff₀ hbc).mp hge
  have htop : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun y : ℝ ↦ g 0 + β₀ * y) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have h := hlin 0 y hy
      linarith
    · exact tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop h.pos tendsto_id)
  have hbot : Tendsto g atBot atBot := by
    refine tendsto_atBot_mono' atBot (f₁ := fun y : ℝ ↦ g 0 + β₀ * y) ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
      have h := hlin y 0 hy
      linarith
    · exact tendsto_const_nhds.add_atBot (Tendsto.const_mul_atBot h.pos tendsto_id)
  exact hg_cont.surjective htop hbot

/-- The **fiberwise twist inverse** `twistFiberInv F x x'`, solving `(F (x, y)).1 = x'` for `y` at
fixed initial angle `x`. -/
noncomputable def twistFiberInv (F : ℝ × ℝ → ℝ × ℝ) (x x' : ℝ) : ℝ :=
  Function.invFun (fun y ↦ (F (x, y)).1) x'

/-- Definitional equality for `twistFiberInv`. -/
lemma twistFiberInv_def (F : ℝ × ℝ → ℝ × ℝ) (x x' : ℝ) :
    twistFiberInv F x x' = Function.invFun (fun y ↦ (F (x, y)).1) x' :=
  rfl

/-- The **twist generating function** `h (x, x') = S (x, twistFiberInv F x x')` on `ℝ × ℝ`. -/
noncomputable def twistGeneratingFunction (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x x' : ℝ) : ℝ :=
  S (x, twistFiberInv F x x')

/-- Definitional equality for `twistGeneratingFunction`. -/
lemma twistGeneratingFunction_def (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) :
    twistGeneratingFunction F S = fun x x' ↦ S (x, twistFiberInv F x x') :=
  rfl

/-- Pointwise evaluation of `Dynamics.twistGeneratingFunction`. -/
@[simp, grind =]
lemma twistGeneratingFunction_apply (F : ℝ × ℝ → ℝ × ℝ) (S : ℝ × ℝ → ℝ) (x x' : ℝ) :
    twistGeneratingFunction F S x x' = S (x, twistFiberInv F x x') :=
  rfl

/-- Left-inverse identity `twistFiberInv F x (F (x, y)).1 = y`. -/
theorem IsExactMonotoneTwistMap.twistFiberInv_fst {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x y : ℝ) :
    twistFiberInv F x (F (x, y)).1 = y :=
  Function.leftInverse_invFun (h.bijective_fst x).injective y

/-- Right-inverse identity `(F (x, twistFiberInv F x x')).1 = x'`. -/
theorem IsExactMonotoneTwistMap.fst_twistFiberInv {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ}
    (h : IsExactMonotoneTwistMap F S β₀) (x x' : ℝ) :
    (F (x, twistFiberInv F x x')).1 = x' :=
  Function.rightInverse_invFun (h.bijective_fst x).surjective x'

/-- Characterization `(F (x, y)).1 = x' ↔ y = twistFiberInv F x x'`. -/
theorem IsExactMonotoneTwistMap.fst_eq_iff_eq_twistFiberInv {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ}
    {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀) {x y x' : ℝ} :
    (F (x, y)).1 = x' ↔ y = twistFiberInv F x x' :=
  ⟨fun hx' ↦ hx' ▸ (h.twistFiberInv_fst x y).symm, fun hy ↦ hy ▸ h.fst_twistFiberInv x x'⟩

/-- Diagonal `2π`-invariance of `twistFiberInv`. -/
theorem IsExactMonotoneTwistMap.twistFiberInv_add_two_pi {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ}
    {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀) (x x' : ℝ) :
    twistFiberInv F (x + 2 * Real.pi) (x' + 2 * Real.pi) = twistFiberInv F x x' := by
  symm
  rw [← h.fst_eq_iff_eq_twistFiberInv, h.fst_add_two_pi, h.fst_twistFiberInv]

/-- **Diagonal `2π`-periodicity of the generating function.** -/
theorem IsExactMonotoneTwistMap.twistGeneratingFunction_add_two_pi {F : ℝ × ℝ → ℝ × ℝ}
    {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀) (x x' : ℝ) :
    twistGeneratingFunction F S (x + 2 * Real.pi) (x' + 2 * Real.pi) =
      twistGeneratingFunction F S x x' := by
  rw [twistGeneratingFunction_apply, h.twistFiberInv_add_two_pi, h.potential_add_two_pi,
    twistGeneratingFunction_apply]

/-- Joint `C^n` smoothness (`n ≠ 0`) of `Function.uncurry (twistFiberInv F)` whenever `F` is
`ContDiff ℝ n`, proved via `TauCeti`'s joint implicit function theorem. -/
theorem IsExactMonotoneTwistMap.contDiff_uncurry_twistFiberInv_of_contDiff
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} {n : ℕ∞ω}
    (h : IsExactMonotoneTwistMap F S β₀) (hFn : ContDiff ℝ n F) (hn : n ≠ 0) :
    ContDiff ℝ n (Function.uncurry (twistFiberInv F)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x, x'⟩
  set y : ℝ := twistFiberInv F x x'
  set u : ℝ × ℝ := (x, y)
  set X : ℝ × ℝ → ℝ := Prod.fst ∘ F
  have hX : ContDiffAt ℝ n X u := (contDiff_fst.comp hFn).contDiffAt
  have dfu : HasStrictFDerivAt X (fderiv ℝ X u) u := hX.hasStrictFDerivAt_fderiv hn
  have hX1 : DifferentiableAt ℝ X u :=
    ((contDiff_fst.comp h.contDiff_map).differentiable one_ne_zero) u
  have hval : (fderiv ℝ X u ∘L inr ℝ ℝ ℝ) 1 = deriv (fun y' ↦ (F (x, y')).1) y := by
    simpa [X, u] using (TauCeti.hasDerivAt_slice_right hX1).deriv.symm
  have if₂u : (fderiv ℝ X u ∘L inr ℝ ℝ ℝ).IsInvertible :=
    ⟨Units.mk0 _ (hval ▸ (h.deriv_fst_pos x y).ne') • ContinuousLinearEquiv.refl ℝ ℝ,
      ContinuousLinearMap.ext_ring (by simp)⟩
  have hev_u : Function.uncurry (twistFiberInv F) =ᶠ[𝓝 (u.1, X u)]
      dfu.jointImplicitFunctionOfProdDomain if₂u :=
    dfu.eventuallyEq_jointImplicitFunctionOfProdDomain if₂u
      (Eventually.of_forall fun v ↦ h.twistFiberInv_fst v.1 v.2)
  have hx' : (u.1, X u) = (x, x') := Prod.ext rfl (h.fst_twistFiberInv x x')
  have hcd := dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u hX
  rw [hx'] at hev_u hcd
  exact hcd.congr_of_eventuallyEq hev_u

/-- **Joint `C¹` smoothness of `Function.uncurry (twistFiberInv F)`.** -/
theorem IsExactMonotoneTwistMap.contDiff_uncurry_twistFiberInv
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀) :
    ContDiff ℝ 1 (Function.uncurry (twistFiberInv F)) :=
  h.contDiff_uncurry_twistFiberInv_of_contDiff h.contDiff_map one_ne_zero

/-- **Joint `C¹` smoothness of `Function.uncurry (twistGeneratingFunction F S)`.** -/
theorem IsExactMonotoneTwistMap.contDiff_uncurry_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀) :
    ContDiff ℝ 1 (Function.uncurry (twistGeneratingFunction F S)) :=
  h.contDiff_potential.comp (contDiff_fst.prodMk h.contDiff_uncurry_twistFiberInv)

/-- **Joint `C²` smoothness of `Function.uncurry (twistGeneratingFunction F S)`** when `F` and `S`
are `C²`. -/
theorem IsExactMonotoneTwistMap.contDiff_two_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (hF2 : ContDiff ℝ 2 F) (hS2 : ContDiff ℝ 2 S) :
    ContDiff ℝ 2 (Function.uncurry (twistGeneratingFunction F S)) :=
  hS2.comp (contDiff_fst.prodMk (h.contDiff_uncurry_twistFiberInv_of_contDiff hF2 two_ne_zero))

/-- Derivative of `u' ↦ twistFiberInv F x u'` at `u' = (F (x, y)).1` is `(∂_y X (x, y))⁻¹`. -/
theorem IsExactMonotoneTwistMap.hasDerivAt_twistFiberInv_snd
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (x y : ℝ) :
    HasDerivAt (fun u' ↦ twistFiberInv F x u')
      ((deriv (fun y' ↦ (F (x, y')).1) y)⁻¹) (F (x, y)).1 := by
  have hd : HasDerivAt (fun y' ↦ (F (x, y')).1) (deriv (fun y' ↦ (F (x, y')).1) y) y :=
    (h.differentiable_fst_snd x y).hasDerivAt
  have hcont : ContinuousAt (fun u' ↦ twistFiberInv F x u') (F (x, y)).1 := by
    have hc : Continuous (fun u' ↦ Function.uncurry (twistFiberInv F) (x, u')) :=
      h.contDiff_uncurry_twistFiberInv.continuous.comp (continuous_const.prodMk continuous_id)
    exact hc.continuousAt
  have heq_y : twistFiberInv F x (F (x, y)).1 = y := h.twistFiberInv_fst x y
  have hd_at : HasDerivAt (fun y' ↦ (F (x, y')).1)
      (deriv (fun y' ↦ (F (x, y')).1) y) (twistFiberInv F x (F (x, y)).1) := by
    rwa [heq_y]
  exact hd_at.of_local_left_inverse hcont (h.deriv_fst_pos x y).ne'
    (Eventually.of_forall fun u' ↦ h.fst_twistFiberInv x u')

/-- **First generating-function partial in `x`.** For an exact monotone twist map,
`u ↦ twistGeneratingFunction F S u x'` has derivative `-twistFiberInv F x x'` at `x`. -/
theorem IsExactMonotoneTwistMap.hasDerivAt_fst_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (x x' : ℝ) :
    HasDerivAt (fun u ↦ twistGeneratingFunction F S u x') (-twistFiberInv F x x') x := by
  set y : ℝ := twistFiberInv F x x'
  have hy_diff : DifferentiableAt ℝ (fun u ↦ twistFiberInv F u x') x := by
    have hc : Differentiable ℝ (Function.uncurry (twistFiberInv F)) :=
      h.contDiff_uncurry_twistFiberInv.differentiable one_ne_zero
    exact (TauCeti.hasDerivAt_slice_left (hc (x, x'))).differentiableAt
  set yx : ℝ := deriv (fun u ↦ twistFiberInv F u x') x
  have hcurve : HasDerivAt (fun u : ℝ ↦ (u, twistFiberInv F u x')) (1, yx) x :=
    (hasDerivAt_id x).prodMk hy_diff.hasDerivAt
  have hS_diff : DifferentiableAt ℝ S (x, y) :=
    (h.contDiff_potential.differentiable one_ne_zero) (x, y)
  have hS_comp : HasDerivAt (fun u ↦ twistGeneratingFunction F S u x')
      (fderiv ℝ S (x, y) (1, yx)) x :=
    hS_diff.hasFDerivAt.comp_hasDerivAt x hcurve
  have hX_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (F z).1) (x, y) :=
    ((contDiff_fst.comp h.contDiff_map).differentiable one_ne_zero) (x, y)
  have hX_comp := hX_diff.hasFDerivAt.comp_hasDerivAt x hcurve
  have hX_const : HasDerivAt ((fun z : ℝ × ℝ ↦ (F z).1) ∘
      fun u : ℝ ↦ (u, twistFiberInv F u x')) 0 x := by
    have heq : ((fun z : ℝ × ℝ ↦ (F z).1) ∘ fun u : ℝ ↦ (u, twistFiberInv F u x')) =
        fun _ ↦ x' := funext fun u ↦ h.fst_twistFiberInv u x'
    rw [heq]
    exact hasDerivAt_const x x'
  have hX_zero : fderiv ℝ (Prod.fst ∘ F) (x, y) (1, yx) = 0 := hX_comp.unique hX_const
  refine hS_comp.congr_deriv ?_
  rw [h.fderiv_potential_apply (x, y) (1, yx), hX_zero]
  ring

/-- Generating relation `-∂_x h (x, x') = twistFiberInv F x x'`. -/
theorem IsExactMonotoneTwistMap.neg_deriv_fst_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (x x' : ℝ) :
    -deriv (fun u ↦ twistGeneratingFunction F S u x') x = twistFiberInv F x x' := by
  rw [(h.hasDerivAt_fst_twistGeneratingFunction x x').deriv, neg_neg]

/-- **First generating-function partial in `x'`.** For an exact monotone twist map,
`u' ↦ twistGeneratingFunction F S x u'` has derivative `(F (x, twistFiberInv F x x')).2` at `x'`. -/
theorem IsExactMonotoneTwistMap.hasDerivAt_snd_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (x x' : ℝ) :
    HasDerivAt (fun u' ↦ twistGeneratingFunction F S x u')
      (F (x, twistFiberInv F x x')).2 x' := by
  set y : ℝ := twistFiberInv F x x'
  have hy_diff : DifferentiableAt ℝ (fun u' ↦ twistFiberInv F x u') x' := by
    have hc : Differentiable ℝ (Function.uncurry (twistFiberInv F)) :=
      h.contDiff_uncurry_twistFiberInv.differentiable one_ne_zero
    exact (TauCeti.hasDerivAt_slice_right (hc (x, x'))).differentiableAt
  set yx' : ℝ := deriv (fun u' ↦ twistFiberInv F x u') x'
  have hcurve : HasDerivAt (fun u' : ℝ ↦ (x, twistFiberInv F x u')) (0, yx') x' :=
    (hasDerivAt_const x' x).prodMk hy_diff.hasDerivAt
  have hS_diff : DifferentiableAt ℝ S (x, y) :=
    (h.contDiff_potential.differentiable one_ne_zero) (x, y)
  have hS_comp : HasDerivAt (fun u' ↦ twistGeneratingFunction F S x u')
      (fderiv ℝ S (x, y) (0, yx')) x' :=
    hS_diff.hasFDerivAt.comp_hasDerivAt x' hcurve
  have hX_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (F z).1) (x, y) :=
    ((contDiff_fst.comp h.contDiff_map).differentiable one_ne_zero) (x, y)
  have hX_comp := hX_diff.hasFDerivAt.comp_hasDerivAt x' hcurve
  have hX_id : HasDerivAt ((fun z : ℝ × ℝ ↦ (F z).1) ∘
      fun u' : ℝ ↦ (x, twistFiberInv F x u')) 1 x' := by
    have heq : ((fun z : ℝ × ℝ ↦ (F z).1) ∘ fun u' : ℝ ↦ (x, twistFiberInv F x u')) =
        id := funext fun u' ↦ h.fst_twistFiberInv x u'
    rw [heq]
    exact hasDerivAt_id x'
  have hX_one : fderiv ℝ (Prod.fst ∘ F) (x, y) (0, yx') = 1 := hX_comp.unique hX_id
  refine hS_comp.congr_deriv ?_
  rw [h.fderiv_potential_apply (x, y) (0, yx'), hX_one]
  ring

/-- Generating relation `∂_{x'} h (x, x') = (F (x, twistFiberInv F x x')).2`. -/
theorem IsExactMonotoneTwistMap.deriv_snd_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (x x' : ℝ) :
    deriv (fun u' ↦ twistGeneratingFunction F S x u') x' =
      (F (x, twistFiberInv F x x')).2 :=
  (h.hasDerivAt_snd_twistGeneratingFunction x x').deriv

/-- **Mixed partial twist identity.** At `x' = (F (x, y)).1`,
`∂_{x'} ∂_x h (x, (F (x, y)).1) = -(∂_y X (x, y))⁻¹`. -/
theorem IsExactMonotoneTwistMap.deriv_deriv_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (x y : ℝ) :
    deriv (fun u' ↦ deriv (fun u ↦ twistGeneratingFunction F S u u') x) (F (x, y)).1 =
      -(deriv (fun y' ↦ (F (x, y')).1) y)⁻¹ := by
  have heq : (fun u' ↦ deriv (fun u ↦ twistGeneratingFunction F S u u') x) =
      fun u' ↦ -twistFiberInv F x u' := by
    ext u'
    exact (h.hasDerivAt_fst_twistGeneratingFunction x u').deriv
  rw [heq]
  exact (h.hasDerivAt_twistFiberInv_snd x y).neg.deriv

/-- Strict negativity `∂_{x'} ∂_x h (x, (F (x, y)).1) < 0` of the generating-function mixed
partial. -/
theorem IsExactMonotoneTwistMap.deriv_deriv_twistGeneratingFunction_lt_zero
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (x y : ℝ) :
    deriv (fun u' ↦ deriv (fun u ↦ twistGeneratingFunction F S u u') x) (F (x, y)).1 < 0 := by
  rw [h.deriv_deriv_twistGeneratingFunction x y]
  exact neg_neg_of_pos (inv_pos.mpr (h.deriv_fst_pos x y))

/-- For `C²` `F` and `S`, both mixed partials of `twistGeneratingFunction F S` agree and equal
`-(∂_y X (x, y))⁻¹`. -/
theorem IsExactMonotoneTwistMap.deriv_deriv_symm_twistGeneratingFunction
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {β₀ : ℝ} (h : IsExactMonotoneTwistMap F S β₀)
    (hF2 : ContDiff ℝ 2 F) (hS2 : ContDiff ℝ 2 S) (x y : ℝ) :
    deriv (fun u ↦ deriv (fun u' ↦ twistGeneratingFunction F S u u') (F (x, y)).1) x =
      -(deriv (fun y' ↦ (F (x, y')).1) y)⁻¹ := by
  set H : ℝ × ℝ → ℝ := Function.uncurry (twistGeneratingFunction F S)
  set x' : ℝ := (F (x, y)).1
  have hH2 : ContDiff ℝ 2 H := h.contDiff_two_twistGeneratingFunction hF2 hS2
  have hH1 : Differentiable ℝ H := hH2.differentiable two_ne_zero
  have hdH : Differentiable ℝ (fderiv ℝ H) :=
    (hH2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h1 : (fun u ↦ deriv (fun u' ↦ twistGeneratingFunction F S u u') x') =
      fun u ↦ fderiv ℝ H (u, x') (0, 1) := by
    ext u
    exact (TauCeti.hasDerivAt_slice_right (hH1 (u, x'))).deriv
  have h2 : (fun u' ↦ deriv (fun u ↦ twistGeneratingFunction F S u u') x) =
      fun u' ↦ fderiv ℝ H (x, u') (1, 0) := by
    ext u'
    exact (TauCeti.hasDerivAt_slice_left (hH1 (x, u'))).deriv
  have hd_left : deriv (fun u ↦ deriv (fun u' ↦ twistGeneratingFunction F S u u') x') x =
      fderiv ℝ (fderiv ℝ H) (x, x') (1, 0) (0, 1) := by
    rw [h1]
    exact (TauCeti.hasDerivAt_fderiv_apply_fst (hdH (x, x')) (0, 1)).deriv
  have hd_right : deriv (fun u' ↦ deriv (fun u ↦ twistGeneratingFunction F S u u') x) x' =
      fderiv ℝ (fderiv ℝ H) (x, x') (0, 1) (1, 0) := by
    rw [h2]
    exact (TauCeti.hasDerivAt_fderiv_apply_snd (hdH (x, x')) (1, 0)).deriv
  have hsym : fderiv ℝ (fderiv ℝ H) (x, x') (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ H) (x, x') (0, 1) (1, 0) :=
    (hH2.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  rw [hd_left, hsym, ← hd_right, h.deriv_deriv_twistGeneratingFunction x y]

end ExactMonotoneTwist

end Dynamics
