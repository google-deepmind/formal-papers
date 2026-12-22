module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Super-Reflexive Normed Spaces, Equivariant Renorming, Day's Theorem, and Chebyshev Centers

This module develops the isometric and isomorphic geometry of uniformly convex and super-reflexive
real normed spaces on top of `UniformConvexSpace` and `TauCeti.modulusOfConvexity`: super-reflexive
spaces and reflexivity via Milman–Pettis, uniform modulus-of-convexity lower bounds, contraction
midpoint inequalities, `G`-invariant uniformly convex renorming, Day's theorem for `lp E 2` and
quantitative uniform convexity for `MeasureTheory.Lp E 2 μ`, Chebyshev centers and bounded-orbit
fixed point theorems for isometric and affine isometric group actions, and nontrivial witnesses.

## Main declarations

- `NormedSpace.IsSuperReflexive`, `NormedSpace.isSuperReflexive_def`,
  `NormedSpace.isSuperReflexive_iff`, `NormedSpace.isSuperReflexive_of_uniformConvexSpace`,
  `NormedSpace.IsSuperReflexive.of_continuousLinearEquiv`, `NormedSpace.isSuperReflexive_congr`,
  `NormedSpace.IsSuperReflexive.surjective_inclusionInDoubleDual`.
- `NormedSpace.HasModulusOfConvexityLowerBound`,
  `NormedSpace.hasModulusOfConvexityLowerBound_def`,
  `NormedSpace.hasModulusOfConvexityLowerBound_iff`,
  `NormedSpace.uniformConvexSpace_of_hasModulusOfConvexityLowerBound`,
  `NormedSpace.hasModulusOfConvexityLowerBound_modulusOfConvexity`,
  `NormedSpace.HasModulusOfConvexityLowerBound.of_linearIsometry`,
  `NormedSpace.HasModulusOfConvexityLowerBound.submodule`.
- `NormedSpace.norm_add_div_two_le_of_contraction_sub_ge`,
  `NormedSpace.norm_sub_lt_of_contraction_add_div_two_gt`,
  `NormedSpace.norm_add_div_two_le_of_contraction_sub_ge_of_lowerBound`,
  `NormedSpace.norm_sub_lt_of_contraction_add_div_two_gt_of_lowerBound`.
- `NormedSpace.IsSuperReflexive.exists_invariant_uniformConvex_equiv`.
- `NormedSpace.exists_modulus_lp_two_of_hasModulusOfConvexityLowerBound`,
  `NormedSpace.uniformConvexSpace_lp_two_of_hasModulusOfConvexityLowerBound`,
  `NormedSpace.exists_modulus_Lp_two_of_hasModulusOfConvexityLowerBound`,
  `NormedSpace.uniformConvexSpace_Lp_two_of_hasModulusOfConvexityLowerBound`.
- `NormedSpace.existsUnique_chebyshevCenter_of_uniformConvexSpace`,
  `NormedSpace.exists_fixedPoint_of_bounded_orbit_uniformConvexSpace`,
  `NormedSpace.exists_fixedPoint_of_bounded_orbit_affineIsometryEquiv`.
- `NormedSpace.isSuperReflexive_real`, `NormedSpace.isSuperReflexive_pi_fin_two`,
  `NormedSpace.not_uniformConvexSpace_pi_fin_two`,
  `NormedSpace.not_hasModulusOfConvexityLowerBound_pi_fin_two`,
  `NormedSpace.not_isSuperReflexive_lp_one`.

## References

* Izhar Oppenheim, *Banach property (T) for $\rm SL_n (\mathbb{Z})$ and its applications*,
  arXiv:2207.04407 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set
open scoped ENNReal Topology

namespace NormedSpace

universe u v w

/-! ### Private Orbit-Supremum Renorming Construction -/

section InvariantRenormAux

private structure InvariantRenorm (E : Type u) (G : Type w) (N₁ : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
    [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
    (e₁ : E ≃L[ℝ] N₁) (π : G →* (E ≃ₗᵢ[ℝ] E)) : Type u where
  val : E

private lemma completeSpace_of_continuousLinearEquiv {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] (e : E ≃L[ℝ] F) : CompleteSpace F :=
  (UniformEquiv.mk e.toEquiv e.toContinuousLinearMap.uniformContinuous
    e.symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp ‹_›

namespace InvariantRenorm

variable {E : Type u} {G : Type w} {N₁ : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  {e₁ : E ≃L[ℝ] N₁} {π : G →* (E ≃ₗᵢ[ℝ] E)}

private abbrev Carrier (e₁ : E ≃L[ℝ] N₁) (π : G →* (E ≃ₗᵢ[ℝ] E)) : Type u :=
  InvariantRenorm E G N₁ e₁ π

private def equivBase : Carrier e₁ π ≃ E where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance : AddCommGroup (Carrier e₁ π) := equivBase.addCommGroup

private instance : Module ℝ (Carrier e₁ π) where
  smul r x := ⟨r • x.val⟩
  one_smul x := by cases x; exact congrArg mk (one_smul ℝ _)
  mul_smul r s x := by cases x; exact congrArg mk (mul_smul r s _)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := by cases x; cases y; exact congrArg mk (smul_add r _ _)
  add_smul r s x := by cases x; exact congrArg mk (add_smul r s _)
  zero_smul x := by cases x; exact congrArg mk (zero_smul ℝ _)

private noncomputable instance : Norm (Carrier e₁ π) where
  norm x := sSup (range fun g : G ↦ ‖e₁ (π g x.val)‖)

private lemma norm_apply_le (g : G) (x : E) :
    ‖e₁ (π g x)‖ ≤ (‖(e₁ : E →L[ℝ] N₁)‖ + 1) * ‖x‖ := by
  calc ‖e₁ (π g x)‖ ≤ ‖(e₁ : E →L[ℝ] N₁)‖ * ‖π g x‖ := e₁.toContinuousLinearMap.le_opNorm _
    _ = ‖(e₁ : E →L[ℝ] N₁)‖ * ‖x‖ := by rw [(π g).norm_map]
    _ ≤ (‖(e₁ : E →L[ℝ] N₁)‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg x]

private lemma norm_le_mul_apply (g : G) (x : E) :
    ‖x‖ ≤ (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) * ‖e₁ (π g x)‖ := by
  calc ‖x‖ = ‖π g x‖ := ((π g).norm_map x).symm
    _ = ‖e₁.symm (e₁ (π g x))‖ := by rw [e₁.symm_apply_apply]
    _ ≤ ‖(e₁.symm : N₁ →L[ℝ] E)‖ * ‖e₁ (π g x)‖ := e₁.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) * ‖e₁ (π g x)‖ := by nlinarith [norm_nonneg (e₁ (π g x))]

private lemma bddAbove_orbit (x : E) : BddAbove (range fun g : G ↦ ‖e₁ (π g x)‖) :=
  ⟨(‖(e₁ : E →L[ℝ] N₁)‖ + 1) * ‖x‖, by rintro _ ⟨g, rfl⟩; exact norm_apply_le g x⟩

private lemma orbit_nonempty (x : E) : (range fun g : G ↦ ‖e₁ (π g x)‖).Nonempty :=
  ⟨‖e₁ (π 1 x)‖, 1, rfl⟩

private lemma le_norm (g : G) (x : Carrier e₁ π) : ‖e₁ (π g x.val)‖ ≤ ‖x‖ :=
  le_csSup (bddAbove_orbit x.val) ⟨g, rfl⟩

private lemma norm_le_upper (x : Carrier e₁ π) :
    ‖x‖ ≤ (‖(e₁ : E →L[ℝ] N₁)‖ + 1) * ‖x.val‖ :=
  csSup_le (orbit_nonempty x.val) (by rintro _ ⟨g, rfl⟩; exact norm_apply_le g x.val)

private lemma val_norm_le_lower (x : Carrier e₁ π) :
    ‖x.val‖ ≤ (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) * ‖x‖ := by
  have h1 := norm_le_mul_apply (e₁ := e₁) (π := π) 1 x.val
  have h2 : ‖e₁ (π 1 x.val)‖ ≤ ‖x‖ := le_norm 1 x
  nlinarith [norm_nonneg (e₁.symm : N₁ →L[ℝ] E)]

private lemma norm_smul_eq (r : ℝ) (x : Carrier e₁ π) : ‖r • x‖ = ‖r‖ * ‖x‖ := by
  have h1 : ‖r • x‖ ≤ ‖r‖ * ‖x‖ := by
    refine csSup_le (orbit_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    change ‖e₁ (π g (r • x.val))‖ ≤ ‖r‖ * ‖x‖
    rw [map_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (le_norm g x) (norm_nonneg r)
  rcases eq_or_ne r 0 with rfl | hr
  · refine le_antisymm (by simpa using h1) ?_
    simpa only [zero_smul, norm_zero, zero_mul] using
      (norm_nonneg (e₁ (π 1 (0 : E)))).trans (le_norm (e₁ := e₁) (π := π) 1 0)
  · have hrp : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have h2 : ‖x‖ ≤ ‖r‖⁻¹ * ‖r • x‖ := by
      refine csSup_le (orbit_nonempty _) ?_
      rintro _ ⟨g, rfl⟩
      have hg : ‖e₁ (π g (r • x.val))‖ ≤ ‖r • x‖ := le_norm g (r • x)
      rw [map_smul, map_smul, norm_smul] at hg
      rwa [le_inv_mul_iff₀ hrp]
    rw [le_inv_mul_iff₀ hrp] at h2
    exact le_antisymm h1 h2

private lemma core : NormedSpace.Core ℝ (Carrier e₁ π) where
  norm_nonneg x := (norm_nonneg (e₁ (π 1 x.val))).trans (le_norm 1 x)
  norm_smul := norm_smul_eq
  norm_triangle x y := by
    refine csSup_le (orbit_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    change ‖e₁ (π g (x.val + y.val))‖ ≤ ‖x‖ + ‖y‖
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_norm g x) (le_norm g y))
  norm_eq_zero_iff x := by
    constructor
    · intro hx
      have h0 : ‖x.val‖ ≤ 0 := by
        have := val_norm_le_lower x; rw [hx, mul_zero] at this; exact this
      cases x with | mk v => exact congrArg mk (norm_le_zero_iff.mp h0)
    · rintro rfl
      refine le_antisymm (csSup_le (orbit_nonempty _) ?_)
        ((norm_nonneg (e₁ (π 1 (0 : E)))).trans (le_norm 1 (0 : Carrier e₁ π)))
      rintro _ ⟨g, rfl⟩
      change ‖e₁ (π g 0)‖ ≤ 0; simp

private noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Carrier e₁ π) :=
  NormedAddCommGroup.ofCore core

private noncomputable instance instNormedSpace : NormedSpace ℝ (Carrier e₁ π) :=
  NormedSpace.ofCore core

private lemma norm_invariant (h : G) (x : E) :
    ‖(⟨π h x⟩ : Carrier e₁ π)‖ = ‖(⟨x⟩ : Carrier e₁ π)‖ := by
  have hle (k : G) (y : E) : ‖(⟨π k y⟩ : Carrier e₁ π)‖ ≤ ‖(⟨y⟩ : Carrier e₁ π)‖ := by
    refine csSup_le (orbit_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    dsimp only
    have hmul : π g (π k y) = π (g * k) y := by simp
    rw [hmul]
    exact le_norm (g * k) ⟨y⟩
  refine le_antisymm (hle h x) ?_
  have hinv : π h⁻¹ (π h x) = x := by simp
  simpa only [hinv] using hle h⁻¹ (π h x)

private noncomputable def equiv : E ≃L[ℝ] Carrier e₁ π :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (LinearMap.mkContinuous { toFun := mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (‖(e₁ : E →L[ℝ] N₁)‖ + 1) (fun x ↦ norm_le_upper (e₁ := e₁) (π := π) ⟨x⟩))
    (LinearMap.mkContinuous { toFun := val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) (fun x ↦ val_norm_le_lower (e₁ := e₁) (π := π) x))
    (by ext; rfl) (by ext; rfl)

private lemma completeSpace [CompleteSpace E] : CompleteSpace (Carrier e₁ π) :=
  completeSpace_of_continuousLinearEquiv (equiv (e₁ := e₁) (π := π))

private lemma uniformConvexSpace [UniformConvexSpace N₁] :
    UniformConvexSpace (Carrier e₁ π) := by
  refine ⟨fun ε hε ↦ ?_⟩
  set C := ‖(e₁ : E →L[ℝ] N₁)‖ + 1
  set M := ‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1
  have hC : 0 < C := by linarith [norm_nonneg (e₁ : E →L[ℝ] N₁)]
  have hM : 0 < M := by linarith [norm_nonneg (e₁.symm : N₁ →L[ℝ] E)]
  obtain ⟨δ, hδ, hUC⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub N₁ (div_pos hε (mul_pos hC hM))
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ csSup_le (orbit_nonempty _) ?_⟩
  rintro _ ⟨g, rfl⟩
  change ‖e₁ (π g (x.val + y.val))‖ ≤ 2 - δ
  rw [map_add, map_add]
  have hsep : ε / (C * M) ≤ ‖e₁ (π g x.val) - e₁ (π g y.val)‖ := by
    rw [← map_sub, ← map_sub, div_le_iff₀ (mul_pos hC hM)]
    have h1 : ε ≤ C * ‖x.val - y.val‖ := hxy.trans (norm_le_upper (x - y))
    have h2 : ‖x.val - y.val‖ ≤ M * ‖e₁ (π g (x.val - y.val))‖ :=
      norm_le_mul_apply g (x.val - y.val)
    nlinarith
  exact hUC ((le_norm g x).trans hx.le) ((le_norm g y).trans hy.le) hsep

end InvariantRenorm

end InvariantRenormAux

/-! ### 1. Super-Reflexive Normed Spaces -/

section SuperReflexive

/-- A real normed space `E` is *super-reflexive* (by Enflo's renorming theorem, equivalently
admitting an equivalent uniformly convex norm) when there exists a uniformly convex real normed
space `N` in the same universe continuously linearly equivalent to `E`. -/
def IsSuperReflexive (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N) (_ : UniformConvexSpace N),
    Nonempty (E ≃L[ℝ] N)

/-- Definitional unfolding of `NormedSpace.IsSuperReflexive`. -/
theorem isSuperReflexive_def (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSuperReflexive E =
      ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N) (_ : UniformConvexSpace N),
        Nonempty (E ≃L[ℝ] N) := by
  rfl

/-- Characterization of `NormedSpace.IsSuperReflexive` by existence of an equivalent uniformly
convex real normed space. -/
@[simp, grind =]
theorem isSuperReflexive_iff (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSuperReflexive E ↔
      ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N) (_ : UniformConvexSpace N),
        Nonempty (E ≃L[ℝ] N) := by
  rfl

/-- Every uniformly convex real normed space is super-reflexive. -/
theorem isSuperReflexive_of_uniformConvexSpace (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] : IsSuperReflexive E :=
  ⟨E, ‹_›, ‹_›, ‹_›, ⟨ContinuousLinearEquiv.refl ℝ E⟩⟩

/-- Super-reflexivity is transported across continuous linear equivalences between real normed
spaces in arbitrary universes. -/
theorem IsSuperReflexive.of_continuousLinearEquiv {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsSuperReflexive E) (e : E ≃L[ℝ] F) : IsSuperReflexive F := by
  obtain ⟨N, _, _, _, ⟨eN⟩⟩ := h
  let e' : F ≃L[ℝ] N := e.symm.trans eN
  let π : PUnit.{1} →* (F ≃ₗᵢ[ℝ] F) := 1
  exact ⟨InvariantRenorm.Carrier e' π, InvariantRenorm.instNormedAddCommGroup,
    InvariantRenorm.instNormedSpace, InvariantRenorm.uniformConvexSpace,
    ⟨InvariantRenorm.equiv⟩⟩

/-- Continuous linear equivalences preserve super-reflexivity. -/
theorem isSuperReflexive_congr {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) : IsSuperReflexive E ↔ IsSuperReflexive F :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Every complete super-reflexive real normed space is reflexive, by the Milman–Pettis theorem
and isomorphism invariance of reflexivity. -/
theorem IsSuperReflexive.surjective_inclusionInDoubleDual {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : IsSuperReflexive E) :
    Surjective (inclusionInDoubleDual ℝ E) := by
  obtain ⟨N, _, _, _, ⟨e⟩⟩ := hE
  have : CompleteSpace N := completeSpace_of_continuousLinearEquiv e
  exact (e.surjective_inclusionInDoubleDual_iff).mpr
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end SuperReflexive

/-! ### 2. Quantitative Modulus of Convexity Lower Bounds -/

section ModulusLowerBound

/-- A seminormed group `E` satisfies `HasModulusOfConvexityLowerBound δ₀ E` when `δ₀ ε`
bounds `TauCeti.modulusOfConvexity E ε` from below for all `ε ∈ (0, 2]`. -/
def HasModulusOfConvexityLowerBound (δ₀ : ℝ → ℝ) (E : Type*)
    [SeminormedAddCommGroup E] : Prop :=
  ∀ ε, 0 < ε → ε ≤ 2 → δ₀ ε ≤ TauCeti.modulusOfConvexity E ε

/-- Definitional unfolding of `NormedSpace.HasModulusOfConvexityLowerBound`. -/
theorem hasModulusOfConvexityLowerBound_def (δ₀ : ℝ → ℝ) (E : Type*)
    [SeminormedAddCommGroup E] :
    HasModulusOfConvexityLowerBound δ₀ E =
      ∀ ε, 0 < ε → ε ≤ 2 → δ₀ ε ≤ TauCeti.modulusOfConvexity E ε := by
  rfl

/-- Characterization of `NormedSpace.HasModulusOfConvexityLowerBound`. -/
@[simp, grind =]
theorem hasModulusOfConvexityLowerBound_iff (δ₀ : ℝ → ℝ) (E : Type*)
    [SeminormedAddCommGroup E] :
    HasModulusOfConvexityLowerBound δ₀ E ↔
      ∀ ε, 0 < ε → ε ≤ 2 → δ₀ ε ≤ TauCeti.modulusOfConvexity E ε := by
  rfl

/-- A strictly positive lower bound on `(0, 2]` for the modulus of convexity implies uniform
convexity. -/
theorem uniformConvexSpace_of_hasModulusOfConvexityLowerBound {δ₀ : ℝ → ℝ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε)
    (hE : HasModulusOfConvexityLowerBound δ₀ E) : UniformConvexSpace E := by
  refine (TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos E).mpr fun ε hε ↦ ?_
  by_cases hε2 : ε ≤ 2
  · exact (hδ₀ ε hε hε2).trans_le (hE ε hε hε2)
  · push Not at hε2
    rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt E hε2]
    exact zero_lt_one

/-- Every seminormed group satisfies `HasModulusOfConvexityLowerBound` with its own modulus
of convexity. -/
theorem hasModulusOfConvexityLowerBound_modulusOfConvexity (E : Type*)
    [SeminormedAddCommGroup E] :
    HasModulusOfConvexityLowerBound (TauCeti.modulusOfConvexity E) E :=
  fun _ _ _ ↦ le_rfl

/-- A lower bound on the modulus of convexity passes backward along any linear isometry. -/
theorem HasModulusOfConvexityLowerBound.of_linearIsometry {δ₀ : ℝ → ℝ} {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : HasModulusOfConvexityLowerBound δ₀ F) (f : E →ₗᵢ[ℝ] F) :
    HasModulusOfConvexityLowerBound δ₀ E :=
  fun ε hε0 hε2 ↦ (hF ε hε0 hε2).trans (f.modulusOfConvexity_le ε)

/-- Every submodule inherits any modulus of convexity lower bound of the ambient space. -/
theorem HasModulusOfConvexityLowerBound.submodule {δ₀ : ℝ → ℝ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasModulusOfConvexityLowerBound δ₀ E) (S : Submodule ℝ E) :
    HasModulusOfConvexityLowerBound δ₀ S :=
  hE.of_linearIsometry S.subtypeₗᵢ

end ModulusLowerBound

/-! ### 3. Contraction Midpoint Inequalities -/

section ContractionInequalities

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_add_le_of_norm_le_of_sub_ge {x y : E} {ε : ℝ}
    (hyx : ‖y‖ ≤ ‖x‖) (hsep : ε * ‖x‖ ≤ ‖x - y‖) :
    ‖x + y‖ ≤ (2 - 2 * TauCeti.modulusOfConvexity E ε) * ‖x‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx0 | hx0
  · have hy0 : ‖y‖ = 0 := le_antisymm (hx0 ▸ hyx) (norm_nonneg y)
    simpa [← hx0, hy0] using norm_add_le x y
  · have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hx0
    have hx1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hinv.le, inv_mul_cancel₀ hx0.ne']
    have hy1 : ‖‖x‖⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hinv.le, inv_mul_le_iff₀ hx0, mul_one]; exact hyx
    have hxy : ε ≤ ‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hinv.le, le_inv_mul_iff₀ hx0, mul_comm]
      exact hsep
    have hmod := TauCeti.modulusOfConvexity_le E hx1 hy1 hxy
    rw [← smul_add, norm_smul, Real.norm_of_nonneg hinv.le] at hmod
    have hmul : ‖x‖ * (‖x‖⁻¹ * ‖x + y‖) = ‖x + y‖ := by field_simp [hx0.ne']
    nlinarith

/-- For a linear contraction `T : E →L[ℝ] E`, if `ξ` and `T ξ` are separated by at least
`ε * ‖ξ‖`, then their midpoint has norm at most `(1 - δ_E(ε)) * ‖ξ‖`. -/
theorem norm_add_div_two_le_of_contraction_sub_ge (T : E →L[ℝ] E)
    (hT : ∀ x : E, ‖T x‖ ≤ ‖x‖) (ξ : E) {ε : ℝ}
    (hsep : ε * ‖ξ‖ ≤ ‖ξ - T ξ‖) :
    ‖(2 : ℝ)⁻¹ • (ξ + T ξ)‖ ≤ (1 - TauCeti.modulusOfConvexity E ε) * ‖ξ‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith [norm_add_le_of_norm_le_of_sub_ge (hT ξ) hsep]

/-- Contrapositive midpoint contraction bound: if the midpoint `(ξ + T ξ) / 2` has norm strictly
larger than `(1 - δ_E(ε)) * ‖ξ‖`, then `‖ξ - T ξ‖ < ε * ‖ξ‖`. -/
theorem norm_sub_lt_of_contraction_add_div_two_gt (T : E →L[ℝ] E)
    (hT : ∀ x : E, ‖T x‖ ≤ ‖x‖) (ξ : E) {ε : ℝ}
    (hmid : (1 - TauCeti.modulusOfConvexity E ε) * ‖ξ‖ < ‖(2 : ℝ)⁻¹ • (ξ + T ξ)‖) :
    ‖ξ - T ξ‖ < ε * ‖ξ‖ := by
  by_contra! hsep
  linarith [norm_add_div_two_le_of_contraction_sub_ge T hT ξ hsep]

/-- Quantitative midpoint contraction bound using a modulus of convexity lower bound `δ₀` on
`(0, 2]`. -/
theorem norm_add_div_two_le_of_contraction_sub_ge_of_lowerBound {δ₀ : ℝ → ℝ}
    (hE : HasModulusOfConvexityLowerBound δ₀ E) (T : E →L[ℝ] E)
    (hT : ∀ x : E, ‖T x‖ ≤ ‖x‖) (ξ : E) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hsep : ε * ‖ξ‖ ≤ ‖ξ - T ξ‖) :
    ‖(2 : ℝ)⁻¹ • (ξ + T ξ)‖ ≤ (1 - δ₀ ε) * ‖ξ‖ := by
  have h1 := norm_add_div_two_le_of_contraction_sub_ge T hT ξ hsep
  have h2 := hE ε hε0 hε2
  nlinarith [norm_nonneg ξ]

/-- Quantitative contrapositive midpoint contraction bound using a modulus of convexity lower
bound `δ₀` on `(0, 2]`. -/
theorem norm_sub_lt_of_contraction_add_div_two_gt_of_lowerBound {δ₀ : ℝ → ℝ}
    (hE : HasModulusOfConvexityLowerBound δ₀ E) (T : E →L[ℝ] E)
    (hT : ∀ x : E, ‖T x‖ ≤ ‖x‖) (ξ : E) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hmid : (1 - δ₀ ε) * ‖ξ‖ < ‖(2 : ℝ)⁻¹ • (ξ + T ξ)‖) :
    ‖ξ - T ξ‖ < ε * ‖ξ‖ := by
  by_contra! hsep
  linarith [norm_add_div_two_le_of_contraction_sub_ge_of_lowerBound hE T hT ξ hε0 hε2 hsep]

end ContractionInequalities

/-! ### 4. Equivariant Uniformly Convex Renorming -/

section InvariantRenorming

/-- **Equivariant uniformly convex renorming.** If a group `G` acts by linear isometries on a
complete super-reflexive real normed space `E`, then `E` admits a `G`-invariant equivalent norm
that is complete and uniformly convex. -/
theorem IsSuperReflexive.exists_invariant_uniformConvex_equiv {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : IsSuperReflexive E) {G : Type w} [Group G] (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
      (_ : CompleteSpace N) (_ : UniformConvexSpace N) (e : E ≃L[ℝ] N),
      ∀ (g : G) (x : E), ‖e (π g x)‖ = ‖e x‖ := by
  obtain ⟨N₁, _, _, _, ⟨e₁⟩⟩ := hE
  refine ⟨InvariantRenorm.Carrier e₁ π, InvariantRenorm.instNormedAddCommGroup,
    InvariantRenorm.instNormedSpace, InvariantRenorm.completeSpace,
    InvariantRenorm.uniformConvexSpace, InvariantRenorm.equiv, fun g x ↦ ?_⟩
  exact InvariantRenorm.norm_invariant (e₁ := e₁) (π := π) g x

end InvariantRenorming

/-! ### 5. Day's Theorem for `lp E 2` and Quantitative Uniform Convexity for `Lp E 2 μ` -/

section DayTheorem

private lemma exists_sq_clarkson_const_of_lowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E],
      HasModulusOfConvexityLowerBound δ₀ E →
      ∀ a b : E, ‖a + b‖ ^ 2 + κ * ‖a - b‖ ^ 2 ≤ (2 + κ * η) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  set ε₁ := min (Real.sqrt η) 2
  have hε₁_pos : 0 < ε₁ := lt_min (Real.sqrt_pos.mpr hη) zero_lt_two
  have hε₁_le : ε₁ ≤ 2 := min_le_right _ _
  have hδ₁ : 0 < 2 * δ₀ ε₁ := mul_pos two_pos (hδ₀ ε₁ hε₁_pos hε₁_le)
  obtain ⟨κ, hκ, hreal⟩ :=
    Real.exists_rpow_le_of_le_add_of_le_two_sub_mul (q := 2) (δ := 2 * δ₀ ε₁) one_lt_two hδ₁
  refine ⟨κ, hκ, fun {E} _ _ hE a b ↦ ?_⟩
  have hmean (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [norm_add_le x y, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y),
      norm_nonneg x, norm_nonneg y]
  have hfar_ord (x y : E) (hyx : ‖y‖ ≤ ‖x‖) (hsep : η * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x - y‖ ^ 2) :
      ‖x + y‖ ^ 2 ≤ (1 - κ) * 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hr := hreal ‖x‖ ‖y‖ ‖x + y‖ (norm_nonneg x) (norm_nonneg y)
      (norm_nonneg _) (norm_add_le x y) ?_
    · simpa [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num] using hr
    · have hsq_sep : (Real.sqrt η * ‖x‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hη.le]; nlinarith [sq_nonneg ‖y‖]
      have hsub_ge : Real.sqrt η * ‖x‖ ≤ ‖x - y‖ := by
        nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg η, norm_nonneg x]
      have hsep1 : ε₁ * ‖x‖ ≤ ‖x - y‖ :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x)).trans hsub_ge
      have hmod := norm_add_le_of_norm_le_of_sub_ge hyx hsep1
      have hlb := hE ε₁ hε₁_pos hε₁_le
      nlinarith [norm_nonneg x]
  have hS : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
  by_cases hab : η * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a - b‖ ^ 2
  · have hadd : ‖a + b‖ ^ 2 ≤ (1 - κ) * 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rcases le_total ‖b‖ ‖a‖ with hba | hab'
      · exact hfar_ord a b hba hab
      · have := hfar_ord b a hab' (by rwa [norm_sub_rev, add_comm (‖b‖ ^ 2)])
        rwa [add_comm b, add_comm (‖b‖ ^ 2)] at this
    have hsub : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      simpa [sub_eq_add_neg] using hmean a (-b)
    nlinarith [mul_nonneg hκ.le hη.le]
  · push Not at hab
    nlinarith [hmean a b]

private lemma modulus_lowerBound_of_sq_clarkson {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) :
    ∃ δ₀' : ℝ → ℝ, (∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀' ε) ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 2 →
        ∃ κ : ℝ, 0 < κ ∧
          (∀ {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E],
            HasModulusOfConvexityLowerBound δ₀ E →
            ∀ a b : E,
              ‖a + b‖ ^ 2 + κ * ‖a - b‖ ^ 2 ≤
                (2 + κ * (ε ^ 2 / 4)) * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ∧
          ∀ {F : Type v} [SeminormedAddCommGroup F],
            (∀ f g : F,
              ‖f + g‖ ^ 2 + κ * ‖f - g‖ ^ 2 ≤
                (2 + κ * (ε ^ 2 / 4)) * (‖f‖ ^ 2 + ‖g‖ ^ 2)) →
            δ₀' ε ≤ TauCeti.modulusOfConvexity F ε := by
  classical
  let getκ : ∀ ε : ℝ, 0 < ε → ℝ := fun ε hε ↦
    (exists_sq_clarkson_const_of_lowerBound.{u} hδ₀ (div_pos (sq_pos_of_pos hε) four_pos)).choose
  let hspec (ε : ℝ) (hε : 0 < ε) :=
    (exists_sq_clarkson_const_of_lowerBound.{u} hδ₀
      (div_pos (sq_pos_of_pos hε) four_pos)).choose_spec
  let δ₀' : ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then 1 - Real.sqrt (max (4 - getκ ε hε * ε ^ 2 / 2) 0) / 2 else 0
  refine ⟨δ₀', fun ε hε _ ↦ ?_, fun ε hε _ ↦ ?_⟩
  · have hκ : 0 < getκ ε hε := (hspec ε hε).1
    have hA : max (4 - getκ ε hε * ε ^ 2 / 2) 0 < 4 :=
      max_lt (by nlinarith [sq_pos_of_pos hε]) four_pos
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsqrt : Real.sqrt (max (4 - getκ ε hε * ε ^ 2 / 2) 0) < 2 :=
      (Real.sqrt_lt_sqrt (le_max_right _ _) hA).trans_eq h4
    simp only [δ₀', hε, ↓reduceDIte]; linarith
  · have hκ : 0 < getκ ε hε := (hspec ε hε).1
    refine ⟨getκ ε hε, hκ, (hspec ε hε).2, fun {F} _ hF ↦ ?_⟩
    simp only [δ₀', hε, ↓reduceDIte]
    refine (TauCeti.le_modulusOfConvexity_iff F).mpr
      ⟨by linarith [Real.sqrt_nonneg (max (4 - getκ ε hε * ε ^ 2 / 2) 0)], fun f g hf hg hfg ↦ ?_⟩
    have hfg' := hF f g
    have hf2 : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    have hg2 : ‖g‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g]
    have hsub2 : ε ^ 2 ≤ ‖f - g‖ ^ 2 := by nlinarith [norm_nonneg (f - g)]
    have hκsub : getκ ε hε * ε ^ 2 ≤ getκ ε hε * ‖f - g‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsub2 hκ.le
    have hκrhs : (2 + getκ ε hε * (ε ^ 2 / 4)) * (‖f‖ ^ 2 + ‖g‖ ^ 2) ≤
        (2 + getκ ε hε * (ε ^ 2 / 4)) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hadd2 : ‖f + g‖ ^ 2 ≤ max (4 - getκ ε hε * ε ^ 2 / 2) 0 :=
      le_max_of_le_left (by linarith)
    have hadd : ‖f + g‖ ≤ Real.sqrt (max (4 - getκ ε hε * ε ^ 2 / 2) 0) :=
      (Real.sqrt_sq (norm_nonneg (f + g))).symm.trans_le (Real.sqrt_le_sqrt hadd2)
    linarith

/-- **Day's theorem for `ℓ²`-direct sums (quantitative form).** Given a strictly positive lower
bound `δ₀` on `(0, 2]`, there exists a single strictly positive lower bound `δ₀'` on `(0, 2]`
such that for every index type `ι` and every family `E : ι → Type v` whose fibers all satisfy
`HasModulusOfConvexityLowerBound δ₀ (E i)`, the `ℓ²`-sum `lp E 2` satisfies
`HasModulusOfConvexityLowerBound δ₀' (lp E 2)`. -/
theorem exists_modulus_lp_two_of_hasModulusOfConvexityLowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) :
    ∃ δ₀' : ℝ → ℝ, (∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀' ε) ∧
      ∀ {ι : Type u} {E : ι → Type v}
        [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)],
        (∀ i, HasModulusOfConvexityLowerBound δ₀ (E i)) →
        HasModulusOfConvexityLowerBound δ₀' (lp E 2) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨δ₀', hδ₀', hstep⟩ := modulus_lowerBound_of_sq_clarkson hδ₀
  refine ⟨δ₀', hδ₀', fun {ι} {E} _ _ hE ε hε0 hε2 ↦ ?_⟩
  obtain ⟨κ, _, hpt, hmod⟩ := hstep ε hε0 hε2
  refine hmod fun f g ↦ ?_
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum (h : lp E 2) : HasSum (fun i ↦ ‖h i‖ ^ 2) (‖h‖ ^ 2) := by
    simpa only [h2eq, Real.rpow_two] using lp.hasSum_norm h2pos h
  exact hasSum_le (fun i ↦ hpt (hE i) (f i) (g i))
    ((hsum (f + g)).add ((hsum (f - g)).mul_left κ))
    (((hsum f).add (hsum g)).mul_left _)

/-- **Day's theorem for `ℓ²`-direct sums (qualitative form).** If a family of real normed spaces
shares a strictly positive lower bound `δ₀` on their moduli of convexity on `(0, 2]`, then their
`ℓ²`-sum `lp E 2` is uniformly convex. -/
theorem uniformConvexSpace_lp_two_of_hasModulusOfConvexityLowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε)
    {ι : Type u} {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (hE : ∀ i, HasModulusOfConvexityLowerBound δ₀ (E i)) :
    UniformConvexSpace (lp E 2) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨δ₀', hδ₀', hlp⟩ := exists_modulus_lp_two_of_hasModulusOfConvexityLowerBound hδ₀
  exact uniformConvexSpace_of_hasModulusOfConvexityLowerBound hδ₀' (hlp hE)

/-- **Quantitative uniform convexity of `L²(μ; E)`.** Given a strictly positive lower bound `δ₀`
on `(0, 2]`, there exists a single strictly positive lower bound `δ₀'` on `(0, 2]` such that for
every measure space `(X, μ)` and every real normed space `E` with
`HasModulusOfConvexityLowerBound δ₀ E`, the Bochner space `MeasureTheory.Lp E 2 μ` satisfies
`HasModulusOfConvexityLowerBound δ₀' (MeasureTheory.Lp E 2 μ)`. -/
theorem exists_modulus_Lp_two_of_hasModulusOfConvexityLowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε) :
    ∃ δ₀' : ℝ → ℝ, (∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀' ε) ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
        {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E],
        HasModulusOfConvexityLowerBound δ₀ E →
        HasModulusOfConvexityLowerBound δ₀' (MeasureTheory.Lp E 2 μ) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨δ₀', hδ₀', hstep⟩ := modulus_lowerBound_of_sq_clarkson hδ₀
  refine ⟨δ₀', hδ₀', fun {X} _ μ {E} _ _ hE ε hε0 hε2 ↦ ?_⟩
  obtain ⟨κ, _, hpt, hmod⟩ := hstep ε hε0 hε2
  refine hmod fun f g ↦ ?_
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hint (h : MeasureTheory.Lp E 2 μ) : MeasureTheory.Integrable (fun x ↦ ‖h x‖ ^ 2) μ := by
    simpa only [h2eq, Real.rpow_two] using
      (MeasureTheory.Lp.memLp h).integrable_norm_rpow hp0 hp_top
  have hnorm (h : MeasureTheory.Lp E 2 μ) : ‖h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂μ := by
    simpa only [h2eq, Real.rpow_two] using
      (MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top h).symm
  rw [hnorm (f + g), hnorm (f - g), hnorm f, hnorm g,
    ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint _) ((hint _).const_mul _),
    ← MeasureTheory.integral_add (hint _) (hint _),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_ae ((hint _).add ((hint _).const_mul _))
    (((hint _).add (hint _)).const_mul _) ?_
  filter_upwards [MeasureTheory.Lp.coeFn_add f g, MeasureTheory.Lp.coeFn_sub f g] with x hadd hsub
  simpa only [hadd, hsub, Pi.add_apply, Pi.sub_apply] using hpt hE (f x) (g x)

/-- If a real normed space `E` has a strictly positive modulus of convexity lower bound on
`(0, 2]`, then `MeasureTheory.Lp E 2 μ` is uniformly convex for any measure `μ`. -/
theorem uniformConvexSpace_Lp_two_of_hasModulusOfConvexityLowerBound {δ₀ : ℝ → ℝ}
    (hδ₀ : ∀ ε, 0 < ε → ε ≤ 2 → 0 < δ₀ ε)
    {X : Type u} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasModulusOfConvexityLowerBound δ₀ E) :
    UniformConvexSpace (MeasureTheory.Lp E 2 μ) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨δ₀', hδ₀', hLp⟩ := exists_modulus_Lp_two_of_hasModulusOfConvexityLowerBound hδ₀
  exact uniformConvexSpace_of_hasModulusOfConvexityLowerBound hδ₀' (hLp μ hE)

end DayTheorem

/-! ### 6. Chebyshev Center Theorem and Bounded-Orbit Fixed Point Theorems -/

section ChebyshevCenter

variable {E : Type*} [NormedAddCommGroup E]

private lemma bddAbove_norm_sub_image {S : Set E} (hSbdd : Bornology.IsBounded S) (x : E) :
    BddAbove ((fun s ↦ ‖x - s‖) '' S) := by
  obtain ⟨R, hR⟩ := hSbdd.subset_closedBall x
  refine ⟨R, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hmem := hR hs
  rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem

private lemma chebyshevRadius_nonneg {S : Set E} (hSne : S.Nonempty)
    (hSbdd : Bornology.IsBounded S) (x : E) :
    0 ≤ sSup ((fun s ↦ ‖x - s‖) '' S) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  exact (norm_nonneg (x - s₀)).trans
    (le_csSup (bddAbove_norm_sub_image hSbdd x) ⟨s₀, hs₀, rfl⟩)

private lemma chebyshevRadius_lipschitz {S : Set E} (hSne : S.Nonempty)
    (hSbdd : Bornology.IsBounded S) (x y : E) :
    |sSup ((fun s ↦ ‖x - s‖) '' S) - sSup ((fun s ↦ ‖y - s‖) '' S)| ≤ ‖x - y‖ := by
  have hle (a b : E) :
      sSup ((fun s ↦ ‖a - s‖) '' S) ≤ sSup ((fun s ↦ ‖b - s‖) '' S) + ‖a - b‖ := by
    refine csSup_le (hSne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hbs : ‖b - s‖ ≤ sSup ((fun t ↦ ‖b - t‖) '' S) :=
      le_csSup (bddAbove_norm_sub_image hSbdd b) ⟨s, hs, rfl⟩
    have htri : ‖a - s‖ ≤ ‖a - b‖ + ‖b - s‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - s)
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [hle x y], by rw [norm_sub_rev]; linarith [hle y x]⟩

variable [NormedSpace ℝ E]

/-- **Chebyshev center theorem.** Every nonempty bounded subset `S` of a complete uniformly convex
real normed space `E` admits a unique Chebyshev center `c`, minimizing `sSup {‖x - s‖ | s ∈ S}`
over all `x : E`. -/
theorem existsUnique_chebyshevCenter_of_uniformConvexSpace [CompleteSpace E]
    [UniformConvexSpace E] {S : Set E} (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S) :
    ∃! c : E, ∀ x : E,
      sSup ((fun s ↦ ‖c - s‖) '' S) ≤ sSup ((fun s ↦ ‖x - s‖) '' S) := by
  set r : E → ℝ := fun x ↦ sSup ((fun s ↦ ‖x - s‖) '' S)
  have hr_nn (x : E) : 0 ≤ r x := chebyshevRadius_nonneg hSne hSbdd x
  have hr_bdd : BddBelow (range r) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hr_nn x⟩
  set R₀ : ℝ := sInf (range r)
  have hR₀_le (x : E) : R₀ ≤ r x := csInf_le hr_bdd ⟨x, rfl⟩
  have hR₀_nn : 0 ≤ R₀ := le_csInf (range_nonempty r) (by rintro _ ⟨x, rfl⟩; exact hr_nn x)
  rcases hR₀_nn.eq_or_lt with hR₀_zero | hR₀_pos
  · obtain ⟨s₀, hs₀⟩ := hSne
    have hS_sub : ∀ s ∈ S, s = s₀ := by
      intro s hs
      refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
      rw [zero_add, dist_eq_norm]
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
        (csInf_lt_iff hr_bdd (range_nonempty r)).mp (by linarith : R₀ < ε / 2)
      have hx1 : ‖x - s₀‖ ≤ r x := le_csSup (bddAbove_norm_sub_image hSbdd x) ⟨s₀, hs₀, rfl⟩
      have hx2 : ‖x - s‖ ≤ r x := le_csSup (bddAbove_norm_sub_image hSbdd x) ⟨s, hs, rfl⟩
      have htri : ‖s - s₀‖ ≤ ‖x - s‖ + ‖x - s₀‖ := by
        simpa only [sub_sub_sub_cancel_left, add_comm] using norm_sub_le (x - s₀) (x - s)
      linarith
    have hrs₀ : r s₀ = 0 := by
      refine le_antisymm (csSup_le ⟨‖s₀ - s₀‖, s₀, hs₀, rfl⟩ ?_) (hr_nn s₀)
      rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [hS_sub s hs, sub_self, norm_zero]
    refine ⟨s₀, fun x ↦ hrs₀.le.trans (hr_nn x), fun c hc ↦ ?_⟩
    have hcs₀ : ‖c - s₀‖ ≤ 0 :=
      (le_csSup (bddAbove_norm_sub_image hSbdd c) ⟨s₀, hs₀, rfl⟩).trans ((hc s₀).trans hrs₀.le)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hcs₀)
  · have hnear : ∀ ε > 0, ∃ η > 0, ∀ x y : E, r x ≤ R₀ + η → r y ≤ R₀ + η → ‖x - y‖ < ε := by
      intro ε hε
      have hε' : 0 < ε / (R₀ + 1) := div_pos hε (by linarith)
      obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε'
      set η := min 1 (δ / 4 * R₀)
      have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
      refine ⟨η, hη_pos, fun x y hx hy ↦ ?_⟩
      by_contra! hxy
      set M := R₀ + η
      have hM_pos : 0 < M := by linarith
      have hM_le : M ≤ R₀ + 1 := by linarith [min_le_left 1 (δ / 4 * R₀)]
      have hmid : r ((2 : ℝ)⁻¹ • (x + y)) ≤ (1 - δ / 2) * M := by
        refine csSup_le (hSne.image _) ?_
        rintro _ ⟨s, hs, rfl⟩; dsimp only
        have hinv : 0 < M⁻¹ := inv_pos.mpr hM_pos
        have hscale (z : E) (hz : ‖z‖ ≤ M) : ‖M⁻¹ • z‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg hinv.le, inv_mul_le_iff₀ hM_pos, mul_one]; exact hz
        have hxs1 := hscale (x - s)
          ((le_csSup (bddAbove_norm_sub_image hSbdd x) ⟨s, hs, rfl⟩).trans hx)
        have hys1 := hscale (y - s)
          ((le_csSup (bddAbove_norm_sub_image hSbdd y) ⟨s, hs, rfl⟩).trans hy)
        have hsep : ε / (R₀ + 1) ≤ ‖M⁻¹ • (x - s) - M⁻¹ • (y - s)‖ := by
          rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hinv.le,
            le_inv_mul_iff₀ hM_pos]
          calc M * (ε / (R₀ + 1)) ≤ (R₀ + 1) * (ε / (R₀ + 1)) := by gcongr
            _ = ε := mul_div_cancel₀ ε (by linarith)
            _ ≤ ‖x - y‖ := hxy
        have hsum := hUC hxs1 hys1 hsep
        rw [← smul_add, norm_smul, Real.norm_of_nonneg hinv.le, inv_mul_le_iff₀ hM_pos] at hsum
        have heq : (2 : ℝ)⁻¹ • (x + y) - s = (2 : ℝ)⁻¹ • ((x - s) + (y - s)) := by module
        rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith
      have hR₀_mid : R₀ ≤ (1 - δ / 2) * M := (hR₀_le _).trans hmid
      have hη_le : η ≤ δ / 4 * R₀ := min_le_right _ _
      nlinarith
    have hex : ∀ n : ℕ, ∃ x : E, r x ≤ R₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (csInf_lt_iff hr_bdd (range_nonempty r)).mp
        (lt_add_of_pos_right R₀ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
      exact ⟨x, hx.le⟩
    choose seq hseq using hex
    have hcauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨η, hη, hη_close⟩ := hnear ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hle_η (k : ℕ) (hk : N ≤ k) : 1 / ((k : ℝ) + 1) ≤ η :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
      exact hη_close (seq m) (seq n) ((hseq m).trans (by linarith [hle_η m hm]))
        ((hseq n).trans (by linarith [hle_η n hn]))
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hr_cont : Continuous r :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
        exact chebyshevRadius_lipschitz hSne hSbdd x y).continuous
    have hrc_le : r c ≤ R₀ := le_of_tendsto_of_tendsto ((hr_cont.tendsto c).comp hc)
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := R₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall hseq)
    refine ⟨c, fun x ↦ hrc_le.trans (hR₀_le x), fun c' hc' ↦ ?_⟩
    have hrc' : r c' ≤ R₀ := le_csInf (range_nonempty r) (by rintro _ ⟨x, rfl⟩; exact hc' x)
    refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
    rw [zero_add, dist_eq_norm]
    obtain ⟨η, hη, hη_close⟩ := hnear ε hε
    exact (hη_close c' c (by linarith) (by linarith)).le

/-- **Bounded-orbit fixed point theorem for isometric group actions.** If a group `G` acts by
surjective isometries on a complete uniformly convex real normed space `E` and some point has a
bounded orbit, then `G` fixes a point (the unique Chebyshev center of that orbit). -/
theorem exists_fixedPoint_of_bounded_orbit_uniformConvexSpace [CompleteSpace E]
    [UniformConvexSpace E] {G : Type*} [Group G] (ρ : G →* (E ≃ᵢ E))
    (hbdd : ∃ x₀ : E, Bornology.IsBounded (range fun g : G ↦ ρ g x₀)) :
    ∃ c : E, ∀ g : G, ρ g c = c := by
  obtain ⟨x₀, hx₀⟩ := hbdd
  set S : Set E := range fun g : G ↦ ρ g x₀
  have hSne : S.Nonempty := ⟨ρ 1 x₀, 1, rfl⟩
  obtain ⟨c, hc_min, hc_uniq⟩ :=
    existsUnique_chebyshevCenter_of_uniformConvexSpace hSne hx₀
  have hdist (h g : G) : ‖ρ h c - ρ (h * g) x₀‖ = ‖c - ρ g x₀‖ := by
    have hmul : ρ h (ρ g x₀) = ρ (h * g) x₀ := by change (ρ h * ρ g) x₀ = _; rw [← map_mul]
    rw [← dist_eq_norm, ← hmul, (ρ h).dist_eq, dist_eq_norm]
  refine ⟨c, fun h ↦ hc_uniq (ρ h c) fun x ↦ ?_⟩
  have himg : (fun s ↦ ‖ρ h c - s‖) '' S = (fun s ↦ ‖c - s‖) '' S := by
    ext t
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨ρ (h⁻¹ * g) x₀, ⟨h⁻¹ * g, rfl⟩, ?_⟩
      simpa only [mul_inv_cancel_left] using (hdist h (h⁻¹ * g)).symm
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨ρ (h * g) x₀, ⟨h * g, rfl⟩, hdist h g⟩
  rw [himg]
  exact hc_min x

/-- **Bounded-orbit fixed point theorem for affine isometric group actions.** Any group action by
affine isometries on a complete uniformly convex real normed space with a bounded orbit has a
global fixed point. -/
theorem exists_fixedPoint_of_bounded_orbit_affineIsometryEquiv [CompleteSpace E]
    [UniformConvexSpace E] {G : Type*} [Group G] (ρ : G →* (E ≃ᵃⁱ[ℝ] E))
    (hbdd : ∃ x₀ : E, Bornology.IsBounded (range fun g : G ↦ ρ g x₀)) :
    ∃ c : E, ∀ g : G, ρ g c = c := by
  let ρ' : G →* (E ≃ᵢ E) :=
    { toFun := fun g ↦ (ρ g).toIsometryEquiv
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp }
  exact exists_fixedPoint_of_bounded_orbit_uniformConvexSpace ρ' hbdd

end ChebyshevCenter

/-! ### 7. Nontrivial Witnesses -/

section Witnesses

private lemma pi_fin_two_corner_norms :
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, -1]
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (2 : ℝ) ≤ ‖x - y‖ ∧ (2 : ℝ) ≤ ‖x + y‖ := by
  intro x y
  have hx : ‖x‖ = 1 := le_antisymm
    (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [x])
    (by simpa [x] using norm_le_pi_norm x 0)
  have hy : ‖y‖ = 1 := le_antisymm
    (by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [y])
    (by simpa [y] using norm_le_pi_norm y 0)
  exact ⟨hx, hy, (by norm_num [x, y] : (2 : ℝ) = ‖(x - y) 1‖).trans_le (norm_le_pi_norm _ 1),
    (by norm_num [x, y] : (2 : ℝ) = ‖(x + y) 0‖).trans_le (norm_le_pi_norm _ 0)⟩

/-- `ℝ` is super-reflexive. -/
theorem isSuperReflexive_real : IsSuperReflexive ℝ :=
  isSuperReflexive_of_uniformConvexSpace ℝ

/-- `Fin 2 → ℝ` (with its `ℓ∞` product norm) is super-reflexive, being continuously linearly
equivalent to `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSuperReflexive_pi_fin_two : IsSuperReflexive (Fin 2 → ℝ) :=
  (isSuperReflexive_of_uniformConvexSpace (EuclideanSpace ℝ (Fin 2))).of_continuousLinearEquiv
    (EuclideanSpace.equiv (Fin 2) ℝ)

/-- `Fin 2 → ℝ` with its `ℓ∞` product norm is not uniformly convex, witnessing that
super-reflexivity is strictly weaker than uniform convexity on nontrivial normed spaces. -/
theorem not_uniformConvexSpace_pi_fin_two : ¬ UniformConvexSpace (Fin 2 → ℝ) := by
  intro hUC
  obtain ⟨δ, hδ, h⟩ := exists_forall_sphere_dist_add_le_two_sub (Fin 2 → ℝ) two_pos
  obtain ⟨hx, hy, hsub, hadd⟩ := pi_fin_two_corner_norms
  linarith [h hx hy hsub]

/-- `Fin 2 → ℝ` with its `ℓ∞` product norm fails `HasModulusOfConvexityLowerBound δ₀` whenever
`δ₀ 2 > 0`. -/
theorem not_hasModulusOfConvexityLowerBound_pi_fin_two {δ₀ : ℝ → ℝ} (h2 : 0 < δ₀ 2) :
    ¬ HasModulusOfConvexityLowerBound δ₀ (Fin 2 → ℝ) := by
  intro h
  obtain ⟨hx, hy, hsub, hadd⟩ := pi_fin_two_corner_norms
  have hmod : δ₀ 2 ≤ TauCeti.modulusOfConvexity (Fin 2 → ℝ) 2 := h 2 two_pos le_rfl
  have hle := TauCeti.modulusOfConvexity_le (Fin 2 → ℝ) hx.le hy.le hsub
  linarith

/-- On any infinite index type `ι`, `ℓ¹(ι, ℝ)` is not super-reflexive because it is complete
and non-reflexive. -/
theorem not_isSuperReflexive_lp_one {ι : Type u} [Infinite ι] :
    ¬ IsSuperReflexive (lp (fun _ : ι ↦ ℝ) 1) :=
  fun h ↦ lp.not_surjective_inclusionInDoubleDual_one h.surjective_inclusionInDoubleDual

end Witnesses

end NormedSpace
