module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Krylov Parabolic Hölder Spaces

This module develops the parabolic Hölder regularity predicates `IsParabolicHolderOn` and
`IsLocalParabolicHolder` of positive real order `α > 0` (corresponding to spatial Hölder order
`2 α` under parabolic scaling `(x, t) ↦ (r • x, r ^ 2 * t)`) for vector-valued functions
`u : E × ℝ → F` between universe-polymorphic normed real vector spaces `E` and `F`, following the
hierarchy of Krylov's parabolic Hölder spaces under standard Lean axioms.

## Main declarations

* `ParabolicHolder.IsParabolicHolderOn`: parabolic Hölder regularity of order `α` on `S ×ˢ T`,
  with recursive parabolic differentiation `(∂_t u, D_x^2 u)` for `α > 1`, separated temporal,
  spatial-gradient, and mixed difference quotients for `1 / 2 < α ≤ 1`, and joint parabolic
  distance Hölder continuity for `0 < α ≤ 1 / 2`.
* `ParabolicHolder.isParabolicHolderOn_iff_of_le_half`,
  `ParabolicHolder.isParabolicHolderOn_iff_of_gt_half_le_one`, and
  `ParabolicHolder.isParabolicHolderOn_iff_of_gt_one`: regime-by-regime characterizations of
  `IsParabolicHolderOn`, together with
  `ParabolicHolder.isParabolicHolderOn_comp_linearIsometryEquiv_iff`,
  `ParabolicHolder.IsParabolicHolderOn.pos`, and
  `ParabolicHolder.not_isParabolicHolderOn_of_nonpos`.
* `ParabolicHolder.IsLocalParabolicHolder`: local parabolic Hölder regularity on `U ⊆ E × ℝ` via
  backward-compatible parabolic cylinders `Metric.ball p.1 r ×ˢ Set.Icc a b`, with
  `ParabolicHolder.isLocalParabolicHolder_def`, `ParabolicHolder.isLocalParabolicHolder_iff`, and
  `ParabolicHolder.IsLocalParabolicHolder.pos`.
* `ParabolicHolder.IsParabolicHolderOn.mono`, `ParabolicHolder.IsParabolicHolderOn.congr`,
  `ParabolicHolder.IsParabolicHolderOn.add`, `ParabolicHolder.IsParabolicHolderOn.smul`,
  `ParabolicHolder.IsLocalParabolicHolder.add`, `ParabolicHolder.IsLocalParabolicHolder.smul`, and
  `ParabolicHolder.IsLocalParabolicHolder.inter_isOpen`: monotonicity, congruence, and algebraic
  closure properties.
* `ParabolicHolder.IsParabolicHolderOn.comp_add_right`,
  `ParabolicHolder.IsParabolicHolderOn.comp_linearIsometryEquiv_fst`,
  `ParabolicHolder.IsParabolicHolderOn.parabolicScale`, and their local counterparts: invariance
  under space-time translations, spatial linear isometries, and parabolic scaling.

## References

* Wenxiong Chen, Lingwei Ma, *Gibbons' conjecture for entire solutions of master equations*,
  arXiv:2304.07888 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace ParabolicHolder

section Core

universe u v w w₁ w₂

private def isParabolicHolderOnAux {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → ℝ → ∀ {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G],
      Set E → Set ℝ → (E × ℝ → G) → Prop
  | 0, α, _, _, _, S, T, u =>
    (0 < α ∧ α ≤ 1 / 2 ∧
      ∃ C ≥ 0, ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        ‖u (x₁, t₁) - u (x₂, t₂)‖ ≤
          C * (‖x₁ - x₂‖ + |t₁ - t₂| ^ (1 / 2 : ℝ)) ^ (2 * α)) ∨
    (1 / 2 < α ∧
      (∀ x ∈ S, ∀ t ∈ T, DifferentiableAt ℝ (fun y ↦ u (y, t)) x) ∧
      (∃ Ct ≥ 0, ∀ x ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        ‖u (x, t₁) - u (x, t₂)‖ ≤ Ct * |t₁ - t₂| ^ α) ∧
      (∃ Cxx ≥ 0, ∀ t ∈ T, ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        ‖fderiv ℝ (fun y ↦ u (y, t)) x₁ - fderiv ℝ (fun y ↦ u (y, t)) x₂‖ ≤
          Cxx * ‖x₁ - x₂‖ ^ (2 * α - 1)) ∧
      (∃ Cxt ≥ 0, ∀ x ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        ‖fderiv ℝ (fun y ↦ u (y, t₁)) x - fderiv ℝ (fun y ↦ u (y, t₂)) x‖ ≤
          Cxt * |t₁ - t₂| ^ (α - 1 / 2)))
  | k + 1, α, _, _, _, S, T, u =>
    ∃ ut : E × ℝ → _,
      (∀ x ∈ S, ∀ t ∈ T, HasDerivWithinAt (fun τ ↦ u (x, τ)) (ut (x, t)) T t) ∧
      (∀ t ∈ T, ContDiffOn ℝ 2 (fun y ↦ u (y, t)) S) ∧
      (∀ x ∈ S, ∀ t ∈ T, DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
        DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (y, t))) x) ∧
      isParabolicHolderOnAux k (α - 1) S T ut ∧
      isParabolicHolderOnAux k (α - 1) S T
        (fun p ↦ iteratedFDeriv ℝ 2 (fun y ↦ u (y, p.2)) p.1)

/-- Parabolic Hölder regularity of real order `α` (corresponding to spatial Hölder exponent `2 α`)
for `u : E × ℝ → F` on the product set `S ×ˢ T`. -/
def IsParabolicHolderOn {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (S : Set E) (T : Set ℝ) (u : E × ℝ → F) : Prop :=
  isParabolicHolderOnAux.{u, v} ⌈α - 1⌉₊ α S T
    (fun p ↦ (LinearIsometryEquiv.ulift.{0, v, u} ℝ F).symm (u p))

private def compMultilinearLIE (E : Type u) {G₁ : Type w₁} {G₂ : Type w₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₁ ≃ₗᵢ[ℝ] G₂) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) G₁ ≃ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) G₂ :=
  { toLinearEquiv :=
      { toFun := fun M ↦ L.toLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap M
        map_add' := fun M₁ M₂ ↦ by ext m; simp
        map_smul' := fun c M ↦ by ext m; simp
        invFun := fun M ↦
          L.symm.toLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap M
        left_inv := fun M ↦ by ext m; simp
        right_inv := fun M ↦ by ext m; simp }
    norm_map' := fun M ↦ LinearIsometry.norm_compContinuousMultilinearMap L.toLinearIsometry M }

private lemma compMultilinearLIE_symm_apply (E : Type u) {G₁ : Type w₁} {G₂ : Type w₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₁ ≃ₗᵢ[ℝ] G₂) (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) G₂) (m : Fin 2 → E) :
    (compMultilinearLIE E L).symm M m = L.symm (M m) :=
  rfl

private lemma norm_comp_lie_le {E : Type u} {G₁ : Type w₁} {G₂ : Type w₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₁ ≃ₗᵢ[ℝ] G₂) (C : E →L[ℝ] G₁) :
    ‖L.toLinearIsometry.toContinuousLinearMap.comp C‖ ≤ ‖C‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun x ↦ ?_
  simpa using C.le_opNorm x

private lemma norm_comp_lie_sub {E : Type u} {G₁ : Type w₁} {G₂ : Type w₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₁ ≃ₗᵢ[ℝ] G₂) (A B : E →L[ℝ] G₁) :
    ‖L.toLinearIsometry.toContinuousLinearMap.comp A -
        L.toLinearIsometry.toContinuousLinearMap.comp B‖ = ‖A - B‖ := by
  rw [← ContinuousLinearMap.comp_sub]
  refine le_antisymm (norm_comp_lie_le L (A - B)) ?_
  calc
    ‖A - B‖ = ‖L.symm.toLinearIsometry.toContinuousLinearMap.comp
        (L.toLinearIsometry.toContinuousLinearMap.comp (A - B))‖ := by
      congr 1; ext x; simp
    _ ≤ ‖L.toLinearIsometry.toContinuousLinearMap.comp (A - B)‖ := norm_comp_lie_le L.symm _

private lemma isParabolicHolderOnAux_comp_lie {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∀ (α : ℝ) {G₁ : Type (max u w₁)} {G₂ : Type (max u w₂)}
      [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
      (L : G₁ ≃ₗᵢ[ℝ] G₂) {S : Set E} {T : Set ℝ} {u : E × ℝ → G₁},
      isParabolicHolderOnAux.{u, w₂} k α S T (fun p ↦ L (u p)) ↔
        isParabolicHolderOnAux.{u, w₁} k α S T u := by
  induction k with
  | zero =>
    intro α G₁ G₂ _ _ _ _ L S T u
    dsimp only [isParabolicHolderOnAux]
    have hsub : ∀ p q : E × ℝ, ‖L (u p) - L (u q)‖ = ‖u p - u q‖ := fun p q ↦ by
      rw [← map_sub, L.norm_map]
    have hdiff : ∀ x t, DifferentiableAt ℝ (fun y ↦ L (u (y, t))) x ↔
        DifferentiableAt ℝ (fun y ↦ u (y, t)) x :=
      fun x t ↦ L.comp_differentiableAt_iff (f := fun y ↦ u (y, t))
    have hfd : ∀ x t, fderiv ℝ (fun y ↦ L (u (y, t))) x =
        L.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ u (y, t)) x) :=
      fun x t ↦ L.comp_fderiv (f := fun y ↦ u (y, t))
    simp only [hsub, hdiff, hfd, norm_comp_lie_sub]
  | succ k ih =>
    intro α G₁ G₂ _ _ _ _ L S T u
    dsimp only [isParabolicHolderOnAux]
    have hfeq : ∀ t, fderiv ℝ (fun y ↦ L (u (y, t))) =
        ((ContinuousLinearEquiv.refl ℝ E).arrowCongr L.toContinuousLinearEquiv) ∘
          fderiv ℝ (fun y ↦ u (y, t)) := by
      intro t; funext y; apply ContinuousLinearMap.ext; intro v
      exact DFunLike.congr_fun (L.comp_fderiv (f := fun z ↦ u (z, t)) (x := y)) v
    have hiter : (fun p : E × ℝ ↦ iteratedFDeriv ℝ 2 (fun y ↦ L (u (y, p.2))) p.1) =
        (fun p ↦ (compMultilinearLIE E L)
          (iteratedFDeriv ℝ 2 (fun y ↦ u (y, p.2)) p.1)) := by
      funext p; apply ContinuousMultilinearMap.ext; intro m
      have h := L.toContinuousLinearEquiv.iteratedFDeriv_comp_left
        (f := fun y ↦ u (y, p.2)) (x := p.1) (i := 2)
      exact DFunLike.congr_fun h m
    constructor
    · rintro ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
      refine ⟨fun p ↦ L.symm (ut p), ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht
        have h1 := L.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
          t (hut x hx t ht)
        simpa [Function.comp_def] using h1
      · intro t ht
        simpa [Function.comp_def] using L.symm.contDiff.comp_contDiffOn (hcd t ht)
      · intro x hx t ht
        refine ⟨(L.comp_differentiableAt_iff (f := fun y ↦ u (y, t))).mp (hd x hx t ht).1, ?_⟩
        have h2 := (hd x hx t ht).2
        rw [hfeq t] at h2
        exact (((ContinuousLinearEquiv.refl ℝ E).arrowCongr
          L.toContinuousLinearEquiv).comp_differentiableAt_iff).mp h2
      · have hLS : (fun p ↦ L (L.symm (ut p))) = ut := by funext p; simp
        exact (ih (α - 1) L).mp (by rwa [hLS])
      · rw [hiter] at ih₂
        exact (ih (α - 1) (compMultilinearLIE E L)).mp ih₂
    · rintro ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
      refine ⟨fun p ↦ L (ut p), ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht
        have h1 := L.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
          t (hut x hx t ht)
        simpa [Function.comp_def] using h1
      · intro t ht
        exact L.contDiff.comp_contDiffOn (hcd t ht)
      · intro x hx t ht
        refine ⟨(L.comp_differentiableAt_iff (f := fun y ↦ u (y, t))).mpr (hd x hx t ht).1, ?_⟩
        rw [hfeq t]
        exact (((ContinuousLinearEquiv.refl ℝ E).arrowCongr
          L.toContinuousLinearEquiv).comp_differentiableAt_iff).mpr (hd x hx t ht).2
      · exact (ih (α - 1) L).mpr ih₁
      · rw [hiter]
        exact (ih (α - 1) (compMultilinearLIE E L)).mpr ih₂

private lemma isParabolicHolderOnAux_pos {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u : E × ℝ → G},
      isParabolicHolderOnAux.{u, w} k α S T u → 0 < α := by
  induction k with
  | zero =>
    rintro α G _ _ S T u (⟨h0, -⟩ | ⟨h0, -⟩) <;> linarith
  | succ k ih =>
    rintro α G _ _ S T u ⟨_, _, _, _, h1, _⟩
    have h0 := ih h1
    linarith

private lemma ceil_sub_one_of_gt_one {α : ℝ} (h : 1 < α) :
    ⌈α - 1⌉₊ = ⌈α - 1 - 1⌉₊ + 1 := by
  by_cases h2 : α - 1 ≤ 1
  · have h0 : 0 < α - 1 := sub_pos.mpr h
    have hc1 : ⌈α - 1⌉₊ = 1 := by
      refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr h0).ne')
      exact Nat.ceil_le.mpr (by simpa using h2)
    have hc0 : ⌈α - 1 - 1⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
    rw [hc1, hc0]
  · push Not at h2
    refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le]
      have hle : α - 1 - 1 ≤ (⌈α - 1 - 1⌉₊ : ℝ) := Nat.le_ceil _
      push_cast; linarith
    · rw [← Nat.lt_iff_add_one_le, Nat.lt_ceil]
      by_cases hk : ⌈α - 1 - 1⌉₊ = 0
      · simp [hk]; linarith
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hlt : (m : ℝ) < α - 1 - 1 := by
          rw [← Nat.lt_ceil, hm]
          exact Nat.lt_succ_self m
        rw [hm]; push_cast; linarith

end Core

section Characterizations

universe u v v'

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Post-composing with a linear isometric equivalence preserves `IsParabolicHolderOn`. -/
theorem isParabolicHolderOn_comp_linearIsometryEquiv_iff {F' : Type v'}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F ≃ₗᵢ[ℝ] F')
    {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F} :
    IsParabolicHolderOn α S T (fun p ↦ L (u p)) ↔ IsParabolicHolderOn α S T u := by
  let L₁ := (LinearIsometryEquiv.ulift.{0, v, u} ℝ F).symm
  let L₂ := (LinearIsometryEquiv.ulift.{0, v', u} ℝ F').symm
  let M : ULift.{u, v} F ≃ₗᵢ[ℝ] ULift.{u, v'} F' := L₁.symm.trans (L.trans L₂)
  have heq : (fun p ↦ L₂ (L (u p))) = fun p ↦ M (L₁ (u p)) := by
    ext p; simp [M, L₁, L₂]
  change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L₂ (L (u p))) ↔
    isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L₁ (u p))
  rw [heq]
  exact isParabolicHolderOnAux_comp_lie ⌈α - 1⌉₊ α M

/-- Parabolic Hölder regularity implies strict positivity of the order `α`. -/
theorem IsParabolicHolderOn.pos {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (h : IsParabolicHolderOn α S T u) : 0 < α :=
  isParabolicHolderOnAux_pos ⌈α - 1⌉₊ h

@[simp]
theorem not_isParabolicHolderOn_of_nonpos {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (hα : α ≤ 0) : ¬ IsParabolicHolderOn α S T u :=
  fun h ↦ (not_lt_of_ge hα) h.pos

/-- Characterization of `IsParabolicHolderOn` in the low-exponent regime `0 < α ≤ 1 / 2`. -/
theorem isParabolicHolderOn_iff_of_le_half {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (h₀ : 0 < α) (h₁ : α ≤ 1 / 2) :
    IsParabolicHolderOn α S T u ↔
      ∃ C ≥ 0, ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        ‖u (x₁, t₁) - u (x₂, t₂)‖ ≤
          C * (‖x₁ - x₂‖ + |t₁ - t₂| ^ (1 / 2 : ℝ)) ^ (2 * α) := by
  let L := (LinearIsometryEquiv.ulift.{0, v, u} ℝ F).symm
  have hc : ⌈α - 1⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
  change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L (u p)) ↔ _
  rw [hc]
  dsimp only [isParabolicHolderOnAux]
  have hsub : ∀ p q : E × ℝ, ‖L (u p) - L (u q)‖ = ‖u p - u q‖ := fun p q ↦ by
    rw [← map_sub, L.norm_map]
  simp only [hsub]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨hgt, -⟩)
    · exact h
    · linarith
  · intro h
    exact Or.inl ⟨h₀, h₁, h⟩

/-- Characterization of `IsParabolicHolderOn` in the intermediate regime `1 / 2 < α ≤ 1`. -/
theorem isParabolicHolderOn_iff_of_gt_half_le_one {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (h₀ : 1 / 2 < α) (h₁ : α ≤ 1) :
    IsParabolicHolderOn α S T u ↔
      (∀ x ∈ S, ∀ t ∈ T, DifferentiableAt ℝ (fun y ↦ u (y, t)) x) ∧
      (∃ Ct ≥ 0, ∀ x ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        ‖u (x, t₁) - u (x, t₂)‖ ≤ Ct * |t₁ - t₂| ^ α) ∧
      (∃ Cxx ≥ 0, ∀ t ∈ T, ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        ‖fderiv ℝ (fun y ↦ u (y, t)) x₁ - fderiv ℝ (fun y ↦ u (y, t)) x₂‖ ≤
          Cxx * ‖x₁ - x₂‖ ^ (2 * α - 1)) ∧
      (∃ Cxt ≥ 0, ∀ x ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        ‖fderiv ℝ (fun y ↦ u (y, t₁)) x - fderiv ℝ (fun y ↦ u (y, t₂)) x‖ ≤
          Cxt * |t₁ - t₂| ^ (α - 1 / 2)) := by
  let L := (LinearIsometryEquiv.ulift.{0, v, u} ℝ F).symm
  have hc : ⌈α - 1⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
  change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L (u p)) ↔ _
  rw [hc]
  dsimp only [isParabolicHolderOnAux]
  have hsub : ∀ p q : E × ℝ, ‖L (u p) - L (u q)‖ = ‖u p - u q‖ := fun p q ↦ by
    rw [← map_sub, L.norm_map]
  have hdiff : ∀ x t, DifferentiableAt ℝ (fun y ↦ L (u (y, t))) x ↔
      DifferentiableAt ℝ (fun y ↦ u (y, t)) x :=
    fun x t ↦ L.comp_differentiableAt_iff (f := fun y ↦ u (y, t))
  have hfd : ∀ x t, fderiv ℝ (fun y ↦ L (u (y, t))) x =
      L.toLinearIsometry.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ u (y, t)) x) :=
    fun x t ↦ L.comp_fderiv (f := fun y ↦ u (y, t))
  simp only [hsub, hdiff, hfd, norm_comp_lie_sub]
  constructor
  · rintro (⟨_, hle, -⟩ | ⟨_, h⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨h₀, h⟩

/-- Recursive characterization of `IsParabolicHolderOn` in the higher-order regime `1 < α`. -/
theorem isParabolicHolderOn_iff_of_gt_one {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (h : 1 < α) :
    IsParabolicHolderOn α S T u ↔
      ∃ ut : E × ℝ → F,
        (∀ x ∈ S, ∀ t ∈ T, HasDerivWithinAt (fun τ ↦ u (x, τ)) (ut (x, t)) T t) ∧
        (∀ t ∈ T, ContDiffOn ℝ 2 (fun y ↦ u (y, t)) S) ∧
        (∀ x ∈ S, ∀ t ∈ T, DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
          DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (y, t))) x) ∧
        IsParabolicHolderOn (α - 1) S T ut ∧
        IsParabolicHolderOn (α - 1) S T
          (fun p ↦ iteratedFDeriv ℝ 2 (fun y ↦ u (y, p.2)) p.1) := by
  let L := (LinearIsometryEquiv.ulift.{0, v, u} ℝ F).symm
  let L₂ := (LinearIsometryEquiv.ulift.{0, max u v, u} ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F)).symm
  let M := (compMultilinearLIE E L).symm.trans L₂
  have hc := ceil_sub_one_of_gt_one h
  have hiter : (fun p : E × ℝ ↦ L₂ (iteratedFDeriv ℝ 2 (fun y ↦ u (y, p.2)) p.1)) =
      (fun p ↦ M (iteratedFDeriv ℝ 2 (fun y ↦ L (u (y, p.2))) p.1)) := by
    funext p
    have hi := L.toContinuousLinearEquiv.iteratedFDeriv_comp_left
      (f := fun y ↦ u (y, p.2)) (x := p.1) (i := 2)
    change L₂ _ = L₂ ((compMultilinearLIE E L).symm _)
    congr 1
    apply ContinuousMultilinearMap.ext; intro m
    rw [compMultilinearLIE_symm_apply E]
    have hm := congr_arg L.symm (DFunLike.congr_fun hi m)
    simpa [L, Function.comp_def] using hm.symm
  have hfeq : ∀ t, fderiv ℝ (fun y ↦ L (u (y, t))) =
      ((ContinuousLinearEquiv.refl ℝ E).arrowCongr L.toContinuousLinearEquiv) ∘
        fderiv ℝ (fun y ↦ u (y, t)) := by
    intro t; funext y; apply ContinuousLinearMap.ext; intro v
    exact DFunLike.congr_fun (L.comp_fderiv (f := fun z ↦ u (z, t)) (x := y)) v
  change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L (u p)) ↔ _
  rw [hc]
  dsimp only [isParabolicHolderOnAux]
  constructor
  · rintro ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    refine ⟨fun p ↦ L.symm (ut p), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      have h1 := L.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
        t (hut x hx t ht)
      simpa [Function.comp_def, L] using h1
    · intro t ht
      simpa [Function.comp_def, L] using L.symm.contDiff.comp_contDiffOn (hcd t ht)
    · intro x hx t ht
      refine ⟨(L.comp_differentiableAt_iff (f := fun y ↦ u (y, t))).mp (hd x hx t ht).1, ?_⟩
      have h2 := (hd x hx t ht).2
      rw [hfeq t] at h2
      exact (((ContinuousLinearEquiv.refl ℝ E).arrowCongr
        L.toContinuousLinearEquiv).comp_differentiableAt_iff).mp h2
    · change isParabolicHolderOnAux _ _ _ _ (fun p ↦ L (L.symm (ut p)))
      simpa [L] using ih₁
    · change isParabolicHolderOnAux _ _ _ _ (fun p ↦ L₂ _)
      rw [hiter]
      exact (isParabolicHolderOnAux_comp_lie _ (α - 1) M).mpr ih₂
  · rintro ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    refine ⟨fun p ↦ L (ut p), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      have h1 := L.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
        t (hut x hx t ht)
      simpa [Function.comp_def, L] using h1
    · intro t ht
      exact L.contDiff.comp_contDiffOn (hcd t ht)
    · intro x hx t ht
      refine ⟨(L.comp_differentiableAt_iff (f := fun y ↦ u (y, t))).mpr (hd x hx t ht).1, ?_⟩
      rw [hfeq t]
      exact (((ContinuousLinearEquiv.refl ℝ E).arrowCongr
        L.toContinuousLinearEquiv).comp_differentiableAt_iff).mpr (hd x hx t ht).2
    · exact ih₁
    · change isParabolicHolderOnAux _ _ _ _ (fun p ↦ L₂ _) at ih₂
      rw [hiter] at ih₂
      exact (isParabolicHolderOnAux_comp_lie _ (α - 1) M).mp ih₂

/-- Local parabolic Hölder regularity of real order `α > 0` on `U ⊆ E × ℝ`: around every `p ∈ U`
there exists a backward-compatible parabolic cylinder `Metric.ball p.1 r ×ˢ Set.Icc a b ⊆ U`
(`a < p.2 ≤ b`) that is a relative neighborhood of `p` in `U` and on which `u` satisfies
`IsParabolicHolderOn`. -/
def IsLocalParabolicHolder (α : ℝ) (U : Set (E × ℝ)) (u : E × ℝ → F) : Prop :=
  0 < α ∧ ∀ p ∈ U, ∃ r > 0, ∃ a < p.2, ∃ b ≥ p.2,
    Metric.ball p.1 r ×ˢ Set.Icc a b ⊆ U ∧
    Metric.ball p.1 r ×ˢ Set.Icc a b ∈ nhdsWithin p U ∧
    IsParabolicHolderOn α (Metric.ball p.1 r) (Set.Icc a b) u

theorem isLocalParabolicHolder_def :
    IsLocalParabolicHolder (E := E) (F := F) = fun α U u ↦
      0 < α ∧ ∀ p ∈ U, ∃ r > 0, ∃ a < p.2, ∃ b ≥ p.2,
        Metric.ball p.1 r ×ˢ Set.Icc a b ⊆ U ∧
        Metric.ball p.1 r ×ˢ Set.Icc a b ∈ nhdsWithin p U ∧
        IsParabolicHolderOn α (Metric.ball p.1 r) (Set.Icc a b) u := by
  rfl

@[simp]
theorem isLocalParabolicHolder_iff {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F} :
    IsLocalParabolicHolder α U u ↔
      0 < α ∧ ∀ p ∈ U, ∃ r > 0, ∃ a < p.2, ∃ b ≥ p.2,
        Metric.ball p.1 r ×ˢ Set.Icc a b ⊆ U ∧
        Metric.ball p.1 r ×ˢ Set.Icc a b ∈ nhdsWithin p U ∧
        IsParabolicHolderOn α (Metric.ball p.1 r) (Set.Icc a b) u := by
  rfl

/-- Local parabolic Hölder regularity implies strict positivity of the order `α`. -/
theorem IsLocalParabolicHolder.pos {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F}
    (h : IsLocalParabolicHolder α U u) : 0 < α :=
  h.1

end Characterizations

section AlgebraAndMono

universe u v w

private lemma isParabolicHolderOnAux_lt {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u : E × ℝ → G},
      isParabolicHolderOnAux.{u, w} k α S T u → (k : ℝ) < α := by
  induction k with
  | zero =>
    rintro α G _ _ S T u (⟨h0, -⟩ | ⟨h0, -⟩) <;> simp <;> linarith
  | succ k ih =>
    rintro α G _ _ S T u ⟨_, _, _, _, h1, _⟩
    have h0 := ih h1
    push_cast; linarith

private lemma isParabolicHolderOnAux_mono {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S S' : Set E} {T T' : Set ℝ} {u : E × ℝ → G},
      S' ⊆ S → T' ⊆ T → isParabolicHolderOnAux.{u, w} k α S T u →
        isParabolicHolderOnAux.{u, w} k α S' T' u := by
  induction k with
  | zero =>
    rintro α G _ _ S S' T T' u hS hT (⟨h0, h1, C, hC0, hC⟩ | ⟨h0, hd, ⟨Ct, hCt0, hCt⟩,
      ⟨Cxx, hCxx0, hCxx⟩, ⟨Cxt, hCxt0, hCxt⟩⟩)
    · exact Or.inl ⟨h0, h1, C, hC0, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦
        hC x₁ (hS hx₁) x₂ (hS hx₂) t₁ (hT ht₁) t₂ (hT ht₂)⟩
    · exact Or.inr ⟨h0, fun x hx t ht ↦ hd x (hS hx) t (hT ht),
        ⟨Ct, hCt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ hCt x (hS hx) t₁ (hT ht₁) t₂ (hT ht₂)⟩,
        ⟨Cxx, hCxx0, fun t ht x₁ hx₁ x₂ hx₂ ↦ hCxx t (hT ht) x₁ (hS hx₁) x₂ (hS hx₂)⟩,
        ⟨Cxt, hCxt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ hCxt x (hS hx) t₁ (hT ht₁) t₂ (hT ht₂)⟩⟩
  | succ k ih =>
    rintro α G _ _ S S' T T' u hS hT ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    exact ⟨ut, fun x hx t ht ↦ (hut x (hS hx) t (hT ht)).mono hT,
      fun t ht ↦ (hcd t (hT ht)).mono hS,
      fun x hx t ht ↦ hd x (hS hx) t (hT ht),
      ih hS hT ih₁, ih hS hT ih₂⟩

private lemma isParabolicHolderOnAux_congr {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u₁ u₂ : E × ℝ → G},
      IsOpen S → EqOn u₁ u₂ (S ×ˢ T) →
        isParabolicHolderOnAux.{u, w} k α S T u₁ →
        isParabolicHolderOnAux.{u, w} k α S T u₂ := by
  induction k with
  | zero =>
    rintro α G _ _ S T u₁ u₂ hS heq h
    have hev : ∀ x ∈ S, ∀ t ∈ T, (fun y ↦ u₁ (y, t)) =ᶠ[nhds x] (fun y ↦ u₂ (y, t)) := by
      intro x hx t ht
      filter_upwards [hS.mem_nhds hx] with y hy using heq ⟨hy, ht⟩
    rcases h with ⟨h0, h1, C, hC0, hC⟩ | ⟨h0, hd, ⟨Ct, hCt0, hCt⟩,
      ⟨Cxx, hCxx0, hCxx⟩, ⟨Cxt, hCxt0, hCxt⟩⟩
    · refine Or.inl ⟨h0, h1, C, hC0, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      rw [← heq ⟨hx₁, ht₁⟩, ← heq ⟨hx₂, ht₂⟩]
      exact hC x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂
    · refine Or.inr ⟨h0, fun x hx t ht ↦ (hev x hx t ht).differentiableAt_iff.mp (hd x hx t ht),
        ⟨Ct, hCt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩,
        ⟨Cxx, hCxx0, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩,
        ⟨Cxt, hCxt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
      · rw [← heq ⟨hx, ht₁⟩, ← heq ⟨hx, ht₂⟩]; exact hCt x hx t₁ ht₁ t₂ ht₂
      · rw [← (hev x₁ hx₁ t ht).fderiv_eq, ← (hev x₂ hx₂ t ht).fderiv_eq]
        exact hCxx t ht x₁ hx₁ x₂ hx₂
      · rw [← (hev x hx t₁ ht₁).fderiv_eq, ← (hev x hx t₂ ht₂).fderiv_eq]
        exact hCxt x hx t₁ ht₁ t₂ ht₂
  | succ k ih =>
    rintro α G _ _ S T u₁ u₂ hS heq ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    have hev : ∀ x ∈ S, ∀ t ∈ T, (fun y ↦ u₁ (y, t)) =ᶠ[nhds x] (fun y ↦ u₂ (y, t)) := by
      intro x hx t ht
      filter_upwards [hS.mem_nhds hx] with y hy using heq ⟨hy, ht⟩
    refine ⟨ut, ?_, ?_, ?_, ih₁, ?_⟩
    · intro x hx t ht
      exact (hut x hx t ht).congr (fun τ hτ ↦ (heq ⟨hx, hτ⟩).symm) (heq ⟨hx, ht⟩).symm
    · intro t ht
      exact (hcd t ht).congr fun y hy ↦ (heq ⟨hy, ht⟩).symm
    · intro x hx t ht
      refine ⟨(hev x hx t ht).differentiableAt_iff.mp (hd x hx t ht).1, ?_⟩
      have hfev : fderiv ℝ (fun y ↦ u₁ (y, t)) =ᶠ[nhds x] fderiv ℝ (fun y ↦ u₂ (y, t)) := by
        filter_upwards [hS.mem_nhds hx] with y hy using (hev y hy t ht).fderiv_eq
      exact hfev.differentiableAt_iff.mp (hd x hx t ht).2
    · refine ih hS ?_ ih₂
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact (Filter.EventuallyEq.iteratedFDeriv ℝ (hev x hx t ht) 2).eq_of_nhds

private lemma isParabolicHolderOnAux_const {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} (c : G),
      (k : ℝ) < α → isParabolicHolderOnAux.{u, w} k α S T (fun _ ↦ c) := by
  induction k with
  | zero =>
    intro α G _ _ S T c hα
    simp only [Nat.cast_zero] at hα
    by_cases h1 : α ≤ 1 / 2
    · exact Or.inl ⟨hα, h1, 0, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp⟩
    · push Not at h1
      exact Or.inr ⟨h1, fun _ _ _ _ ↦ differentiableAt_const c,
        ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩,
        ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩,
        ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩⟩
  | succ k ih =>
    intro α G _ _ S T c hα
    have hα' : (k : ℝ) < α - 1 := by push_cast at hα; linarith
    refine ⟨fun _ ↦ 0, fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ c,
      fun _ _ ↦ contDiffOn_const,
      fun _ _ _ _ ↦ ⟨differentiableAt_const c, ?_⟩, ih 0 hα', ?_⟩
    · have h0 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := by ext; simp
      rw [h0]; exact differentiableAt_const 0
    · have h0 : (fun p : E × ℝ ↦ iteratedFDeriv ℝ 2 (fun _ : E ↦ c) p.1) = fun _ ↦ 0 := by
        ext p m
        simp [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0) c]
      rw [h0]
      exact ih 0 hα'

private lemma isParabolicHolderOnAux_smul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u : E × ℝ → G} (c : ℝ),
      isParabolicHolderOnAux.{u, w} k α S T u →
        isParabolicHolderOnAux.{u, w} k α S T (fun p ↦ c • u p) := by
  induction k with
  | zero =>
    rintro α G _ _ S T u c (⟨h0, h1, C, hC0, hC⟩ | ⟨h0, hd, ⟨Ct, hCt0, hCt⟩,
      ⟨Cxx, hCxx0, hCxx⟩, ⟨Cxt, hCxt0, hCxt⟩⟩)
    · refine Or.inl ⟨h0, h1, |c| * C, by positivity, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂) (abs_nonneg c)
    · refine Or.inr ⟨h0, fun x hx t ht ↦ (hd x hx t ht).const_smul c, ?_, ?_, ?_⟩
      · refine ⟨|c| * Ct, by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCt x hx t₁ ht₁ t₂ ht₂) (abs_nonneg c)
      · refine ⟨|c| * Cxx, by positivity, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        have hf : fderiv ℝ (fun y ↦ c • u (y, t)) = c • fderiv ℝ (fun y ↦ u (y, t)) :=
          fderiv_const_smul_field (f := fun y ↦ u (y, t)) c
        rw [hf, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCxx t ht x₁ hx₁ x₂ hx₂) (abs_nonneg c)
      · refine ⟨|c| * Cxt, by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        have hf1 : fderiv ℝ (fun y ↦ c • u (y, t₁)) = c • fderiv ℝ (fun y ↦ u (y, t₁)) :=
          fderiv_const_smul_field (f := fun y ↦ u (y, t₁)) c
        have hf2 : fderiv ℝ (fun y ↦ c • u (y, t₂)) = c • fderiv ℝ (fun y ↦ u (y, t₂)) :=
          fderiv_const_smul_field (f := fun y ↦ u (y, t₂)) c
        rw [hf1, hf2, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCxt x hx t₁ ht₁ t₂ ht₂) (abs_nonneg c)
  | succ k ih =>
    rintro α G _ _ S T u c ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    refine ⟨fun p ↦ c • ut p,
      fun x hx t ht ↦ (hut x hx t ht).const_smul c,
      fun t ht ↦ contDiffOn_const.smul (hcd t ht),
      fun x hx t ht ↦ ⟨(hd x hx t ht).1.const_smul c, ?_⟩,
      ih c ih₁, ?_⟩
    · have hf : fderiv ℝ (fun y ↦ c • u (y, t)) = c • fderiv ℝ (fun y ↦ u (y, t)) :=
        fderiv_const_smul_field (f := fun y ↦ u (y, t)) c
      rw [hf]
      exact (hd x hx t ht).2.const_smul c
    · by_cases hc : c = 0
      · subst hc
        have h0 : (fun p : E × ℝ ↦ iteratedFDeriv ℝ 2 (fun y ↦ (0 : ℝ) • u (y, p.2)) p.1) =
            fun _ ↦ 0 := by
          ext p m
          simp [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0) (0 : G)]
        rw [h0]
        exact isParabolicHolderOnAux_const k 0 (isParabolicHolderOnAux_lt k ih₁)
      · let e : G ≃L[ℝ] G := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
        have hiter : (fun p : E × ℝ ↦ iteratedFDeriv ℝ 2 (fun y ↦ c • u (y, p.2)) p.1) =
            fun p ↦ c • iteratedFDeriv ℝ 2 (fun y ↦ u (y, p.2)) p.1 := by
          funext p; apply ContinuousMultilinearMap.ext; intro m
          have h := e.iteratedFDeriv_comp_left (f := fun y ↦ u (y, p.2)) (x := p.1) (i := 2)
          exact DFunLike.congr_fun h m
        rw [hiter]
        exact ih c ih₂

private lemma isParabolicHolderOnAux_add_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {T : Set ℝ} {u v : E × ℝ → G}
    (hu : isParabolicHolderOnAux.{u, w} 0 α S T u)
    (hv : isParabolicHolderOnAux.{u, w} 0 α S T v) :
    isParabolicHolderOnAux.{u, w} 0 α S T (fun p ↦ u p + v p) := by
  rcases hu with ⟨h0, h1, Cu, hCu0, hCu⟩ | ⟨h0, hdu, ⟨Ctu, hCtu0, hCtu⟩,
    ⟨Cxxu, hCxxu0, hCxxu⟩, ⟨Cxtu, hCxtu0, hCxtu⟩⟩
  · rcases hv with ⟨_, _, Cv, hCv0, hCv⟩ | ⟨hgt, -⟩
    · refine Or.inl ⟨h0, h1, Cu + Cv, by positivity, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      calc
        ‖(u (x₁, t₁) + v (x₁, t₁)) - (u (x₂, t₂) + v (x₂, t₂))‖
            = ‖(u (x₁, t₁) - u (x₂, t₂)) + (v (x₁, t₁) - v (x₂, t₂))‖ := by abel_nf
        _ ≤ ‖u (x₁, t₁) - u (x₂, t₂)‖ + ‖v (x₁, t₁) - v (x₂, t₂)‖ := norm_add_le _ _
        _ ≤ (Cu + Cv) * (‖x₁ - x₂‖ + |t₁ - t₂| ^ (1 / 2 : ℝ)) ^ (2 * α) := by
            have := add_le_add (hCu x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂)
              (hCv x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂)
            linarith
    · linarith
  · rcases hv with ⟨_, hle, -⟩ | ⟨_, hdv, ⟨Ctv, hCtv0, hCtv⟩,
      ⟨Cxxv, hCxxv0, hCxxv⟩, ⟨Cxtv, hCxtv0, hCxtv⟩⟩
    · linarith
    · refine Or.inr ⟨h0, fun x hx t ht ↦ (hdu x hx t ht).add (hdv x hx t ht), ?_, ?_, ?_⟩
      · refine ⟨Ctu + Ctv, by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        calc
          ‖(u (x, t₁) + v (x, t₁)) - (u (x, t₂) + v (x, t₂))‖
              = ‖(u (x, t₁) - u (x, t₂)) + (v (x, t₁) - v (x, t₂))‖ := by abel_nf
          _ ≤ ‖u (x, t₁) - u (x, t₂)‖ + ‖v (x, t₁) - v (x, t₂)‖ := norm_add_le _ _
          _ ≤ (Ctu + Ctv) * |t₁ - t₂| ^ α := by
              have := add_le_add (hCtu x hx t₁ ht₁ t₂ ht₂) (hCtv x hx t₁ ht₁ t₂ ht₂)
              linarith
      · refine ⟨Cxxu + Cxxv, by positivity, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        dsimp only
        rw [fderiv_fun_add (hdu x₁ hx₁ t ht) (hdv x₁ hx₁ t ht),
          fderiv_fun_add (hdu x₂ hx₂ t ht) (hdv x₂ hx₂ t ht)]
        calc
          ‖(fderiv ℝ (fun y ↦ u (y, t)) x₁ + fderiv ℝ (fun y ↦ v (y, t)) x₁) -
              (fderiv ℝ (fun y ↦ u (y, t)) x₂ + fderiv ℝ (fun y ↦ v (y, t)) x₂)‖
              = ‖(fderiv ℝ (fun y ↦ u (y, t)) x₁ - fderiv ℝ (fun y ↦ u (y, t)) x₂) +
                  (fderiv ℝ (fun y ↦ v (y, t)) x₁ - fderiv ℝ (fun y ↦ v (y, t)) x₂)‖ := by
              abel_nf
          _ ≤ _ := norm_add_le _ _
          _ ≤ (Cxxu + Cxxv) * ‖x₁ - x₂‖ ^ (2 * α - 1) := by
              have := add_le_add (hCxxu t ht x₁ hx₁ x₂ hx₂) (hCxxv t ht x₁ hx₁ x₂ hx₂)
              linarith
      · refine ⟨Cxtu + Cxtv, by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        dsimp only
        rw [fderiv_fun_add (hdu x hx t₁ ht₁) (hdv x hx t₁ ht₁),
          fderiv_fun_add (hdu x hx t₂ ht₂) (hdv x hx t₂ ht₂)]
        calc
          ‖(fderiv ℝ (fun y ↦ u (y, t₁)) x + fderiv ℝ (fun y ↦ v (y, t₁)) x) -
              (fderiv ℝ (fun y ↦ u (y, t₂)) x + fderiv ℝ (fun y ↦ v (y, t₂)) x)‖
              = ‖(fderiv ℝ (fun y ↦ u (y, t₁)) x - fderiv ℝ (fun y ↦ u (y, t₂)) x) +
                  (fderiv ℝ (fun y ↦ v (y, t₁)) x - fderiv ℝ (fun y ↦ v (y, t₂)) x)‖ := by
              abel_nf
          _ ≤ _ := norm_add_le _ _
          _ ≤ (Cxtu + Cxtv) * |t₁ - t₂| ^ (α - 1 / 2) := by
              have := add_le_add (hCxtu x hx t₁ ht₁ t₂ ht₂) (hCxtv x hx t₁ ht₁ t₂ ht₂)
              linarith

private lemma isParabolicHolderOnAux_add {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u v : E × ℝ → G},
      IsOpen S →
      isParabolicHolderOnAux.{u, w} k α S T u →
      isParabolicHolderOnAux.{u, w} k α S T v →
        isParabolicHolderOnAux.{u, w} k α S T (fun p ↦ u p + v p) := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ hu hv; exact isParabolicHolderOnAux_add_zero hu hv
  | succ k ih =>
    rintro α G _ _ S T u v hS ⟨ut, hutu, hcdu, hdu, ihu₁, ihu₂⟩ ⟨vt, hutv, hcdv, hdv, ihv₁, ihv₂⟩
    refine ⟨fun p ↦ ut p + vt p,
      fun x hx t ht ↦ (hutu x hx t ht).add (hutv x hx t ht),
      fun t ht ↦ (hcdu t ht).add (hcdv t ht),
      fun x hx t ht ↦ ⟨(hdu x hx t ht).1.add (hdv x hx t ht).1, ?_⟩,
      ih hS ihu₁ ihv₁, ?_⟩
    · have hfev : (fun y ↦ fderiv ℝ (fun z ↦ u (z, t)) y + fderiv ℝ (fun z ↦ v (z, t)) y) =ᶠ[nhds x]
          fderiv ℝ (fun z ↦ u (z, t) + v (z, t)) := by
        filter_upwards [hS.mem_nhds hx] with y hy
        exact (fderiv_fun_add (hdu y hy t ht).1 (hdv y hy t ht).1).symm
      exact hfev.differentiableAt_iff.mp ((hdu x hx t ht).2.add (hdv x hx t ht).2)
    · refine isParabolicHolderOnAux_congr k hS ?_ (ih hS ihu₂ ihv₂)
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have hcu : ContDiffAt ℝ 2 (fun y ↦ u (y, t)) x := (hcdu t ht).contDiffAt (hS.mem_nhds hx)
      have hcv : ContDiffAt ℝ 2 (fun y ↦ v (y, t)) x := (hcdv t ht).contDiffAt (hS.mem_nhds hx)
      exact (iteratedFDeriv_add_apply hcu hcv).symm

section PublicAlgebra

universe u' v'

variable {E : Type u'} {F : Type v'} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Monotonicity of `IsParabolicHolderOn` with respect to shrinking `S` and `T`. -/
theorem IsParabolicHolderOn.mono {α : ℝ} {S S' : Set E} {T T' : Set ℝ} {u : E × ℝ → F}
    (hS : S' ⊆ S) (hT : T' ⊆ T) (hu : IsParabolicHolderOn α S T u) :
    IsParabolicHolderOn α S' T' u :=
  isParabolicHolderOnAux_mono ⌈α - 1⌉₊ hS hT hu

/-- Congruence of `IsParabolicHolderOn` on `S ×ˢ T` when the spatial domain `S` is open. -/
theorem IsParabolicHolderOn.congr {α : ℝ} {S : Set E} {T : Set ℝ} {u₁ u₂ : E × ℝ → F}
    (hS : IsOpen S) (heq : EqOn u₁ u₂ (S ×ˢ T)) (hu : IsParabolicHolderOn α S T u₁) :
    IsParabolicHolderOn α S T u₂ :=
  isParabolicHolderOnAux_congr ⌈α - 1⌉₊ hS (fun p hp ↦ by simp [heq hp]) hu

/-- Constant functions belong to `IsParabolicHolderOn` for every `0 < α`. -/
theorem IsParabolicHolderOn.const {α : ℝ} {S : Set E} {T : Set ℝ} (hα : 0 < α) (c : F) :
    IsParabolicHolderOn α S T (fun _ ↦ c) := by
  refine isParabolicHolderOnAux_const ⌈α - 1⌉₊ _ ?_
  by_cases h1 : α ≤ 1
  · rw [Nat.ceil_eq_zero.mpr (by linarith)]; simpa using hα
  · push Not at h1
    have hlt := Nat.ceil_lt_add_one (sub_pos.mpr h1).le
    linarith

/-- The zero function belongs to `IsParabolicHolderOn` for every `0 < α`. -/
theorem IsParabolicHolderOn.zero {α : ℝ} {S : Set E} {T : Set ℝ} (hα : 0 < α) :
    IsParabolicHolderOn α S T (0 : E × ℝ → F) :=
  IsParabolicHolderOn.const hα 0

/-- Scalar multiplication preserves `IsParabolicHolderOn`. -/
theorem IsParabolicHolderOn.smul {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F} (c : ℝ)
    (hu : IsParabolicHolderOn α S T u) :
    IsParabolicHolderOn α S T (c • u) := by
  let L := (LinearIsometryEquiv.ulift.{0, v', u'} ℝ F).symm
  have heq : (fun p ↦ L ((c • u) p)) = fun p ↦ c • L (u p) := by ext p; simp
  change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L ((c • u) p))
  rw [heq]
  exact isParabolicHolderOnAux_smul ⌈α - 1⌉₊ c hu

/-- Negation preserves `IsParabolicHolderOn`. -/
theorem IsParabolicHolderOn.neg {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (hu : IsParabolicHolderOn α S T u) :
    IsParabolicHolderOn α S T (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Addition preserves `IsParabolicHolderOn` on open spatial sets `S`. -/
theorem IsParabolicHolderOn.add {α : ℝ} {S : Set E} {T : Set ℝ} {u v : E × ℝ → F}
    (hS : IsOpen S) (hu : IsParabolicHolderOn α S T u) (hv : IsParabolicHolderOn α S T v) :
    IsParabolicHolderOn α S T (u + v) := by
  let L := (LinearIsometryEquiv.ulift.{0, v', u'} ℝ F).symm
  have heq : (fun p ↦ L ((u + v) p)) = fun p ↦ L (u p) + L (v p) := by ext p; simp
  change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L ((u + v) p))
  rw [heq]
  exact isParabolicHolderOnAux_add ⌈α - 1⌉₊ hS hu hv

/-- Addition preserves `IsParabolicHolderOn` on arbitrary `S` when `α ≤ 1`. -/
theorem IsParabolicHolderOn.add_of_le_one {α : ℝ} {S : Set E} {T : Set ℝ} {u v : E × ℝ → F}
    (hα : α ≤ 1) (hu : IsParabolicHolderOn α S T u) (hv : IsParabolicHolderOn α S T v) :
    IsParabolicHolderOn α S T (u + v) := by
  let L := (LinearIsometryEquiv.ulift.{0, v', u'} ℝ F).symm
  have hc : ⌈α - 1⌉₊ = 0 := Nat.ceil_eq_zero.mpr (by linarith)
  have heq : (fun p ↦ L ((u + v) p)) = fun p ↦ L (u p) + L (v p) := by ext p; simp
  have hu0 : isParabolicHolderOnAux 0 α S T (fun p ↦ L (u p)) := by
    change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L (u p)) at hu
    rwa [hc] at hu
  have hv0 : isParabolicHolderOnAux 0 α S T (fun p ↦ L (v p)) := by
    change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L (v p)) at hv
    rwa [hc] at hv
  change isParabolicHolderOnAux ⌈α - 1⌉₊ α S T (fun p ↦ L ((u + v) p))
  rw [hc, heq]
  exact isParabolicHolderOnAux_add_zero hu0 hv0

/-- Subtraction preserves `IsParabolicHolderOn` on open spatial sets `S`. -/
theorem IsParabolicHolderOn.sub {α : ℝ} {S : Set E} {T : Set ℝ} {u v : E × ℝ → F}
    (hS : IsOpen S) (hu : IsParabolicHolderOn α S T u) (hv : IsParabolicHolderOn α S T v) :
    IsParabolicHolderOn α S T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hS hv.neg

/-- Subtraction preserves `IsParabolicHolderOn` on arbitrary `S` when `α ≤ 1`. -/
theorem IsParabolicHolderOn.sub_of_le_one {α : ℝ} {S : Set E} {T : Set ℝ} {u v : E × ℝ → F}
    (hα : α ≤ 1) (hu : IsParabolicHolderOn α S T u) (hv : IsParabolicHolderOn α S T v) :
    IsParabolicHolderOn α S T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add_of_le_one hα hv.neg

omit [NormedSpace ℝ E] in
private lemma ball_prod_Icc_inter (x : E) (r₁ r₂ a₁ b₁ a₂ b₂ : ℝ) :
    (Metric.ball x r₁ ×ˢ Icc a₁ b₁) ∩ (Metric.ball x r₂ ×ˢ Icc a₂ b₂) =
      Metric.ball x (min r₁ r₂) ×ˢ Icc (max a₁ a₂) (min b₁ b₂) := by
  ext ⟨y, t⟩
  simp only [mem_inter_iff, mem_prod, Metric.mem_ball, lt_min_iff, Icc_inter_Icc.symm]
  tauto

/-- Addition preserves `IsLocalParabolicHolder` on arbitrary subsets `U ⊆ E × ℝ`. -/
theorem IsLocalParabolicHolder.add {α : ℝ} {U : Set (E × ℝ)} {u v : E × ℝ → F}
    (hu : IsLocalParabolicHolder α U u) (hv : IsLocalParabolicHolder α U v) :
    IsLocalParabolicHolder α U (u + v) := by
  refine ⟨hu.1, fun p hp ↦ ?_⟩
  obtain ⟨r₁, hr₁, a₁, ha₁, b₁, hb₁, hsub₁, hnhds₁, hu₁⟩ := hu.2 p hp
  obtain ⟨r₂, hr₂, a₂, ha₂, b₂, hb₂, _, hnhds₂, hv₂⟩ := hv.2 p hp
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max a₁ a₂, max_lt ha₁ ha₂, min b₁ b₂, le_min hb₁ hb₂,
    ?_, ?_, ?_⟩
  · rw [← ball_prod_Icc_inter]
    exact inter_subset_left.trans hsub₁
  · rw [← ball_prod_Icc_inter]
    exact Filter.inter_mem hnhds₁ hnhds₂
  · refine (hu₁.mono (Metric.ball_subset_ball (min_le_left _ _))
        (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).add Metric.isOpen_ball
      (hv₂.mono (Metric.ball_subset_ball (min_le_right _ _))
        (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)))

/-- Scalar multiplication preserves `IsLocalParabolicHolder`. -/
theorem IsLocalParabolicHolder.smul {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F} (c : ℝ)
    (hu : IsLocalParabolicHolder α U u) :
    IsLocalParabolicHolder α U (c • u) := by
  refine ⟨hu.1, fun p hp ↦ ?_⟩
  obtain ⟨r, hr, a, ha, b, hb, hsub, hnhds, h⟩ := hu.2 p hp
  exact ⟨r, hr, a, ha, b, hb, hsub, hnhds, h.smul c⟩

/-- Negation preserves `IsLocalParabolicHolder`. -/
theorem IsLocalParabolicHolder.neg {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F}
    (hu : IsLocalParabolicHolder α U u) :
    IsLocalParabolicHolder α U (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Subtraction preserves `IsLocalParabolicHolder`. -/
theorem IsLocalParabolicHolder.sub {α : ℝ} {U : Set (E × ℝ)} {u v : E × ℝ → F}
    (hu : IsLocalParabolicHolder α U u) (hv : IsLocalParabolicHolder α U v) :
    IsLocalParabolicHolder α U (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Constant functions belong to `IsLocalParabolicHolder` on any open set `U ⊆ E × ℝ`. -/
theorem IsLocalParabolicHolder.const_isOpen {α : ℝ} {U : Set (E × ℝ)} (hα : 0 < α)
    (hU : IsOpen U) (c : F) :
    IsLocalParabolicHolder α U (fun _ ↦ c) := by
  refine ⟨hα, fun p hp ↦ ?_⟩
  have hmem : U ∈ nhds p := hU.mem_nhds hp
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨s₁, hs₁, s₂, hs₂, hprod⟩ := hmem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨δ, hδ, htball⟩ := Metric.mem_nhds_iff.mp hs₂
  refine ⟨r, hr, p.2 - δ / 2, by linarith, p.2 + δ / 2, by linarith, ?_, ?_,
    IsParabolicHolderOn.const hα c⟩
  · refine (prod_mono hball ?_).trans hprod
    intro t ht
    apply htball
    rw [Metric.mem_ball, Real.dist_eq]
    cases abs_cases (t - p.2) <;> linarith [ht.1, ht.2]
  · refine nhdsWithin_le_nhds ?_
    rw [nhds_prod_eq]
    refine Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hr) ?_
    exact Icc_mem_nhds (by linarith) (by linarith)

/-- Constant functions belong to `IsLocalParabolicHolder` on `Set.univ`. -/
theorem IsLocalParabolicHolder.const {α : ℝ} (hα : 0 < α) (c : F) :
    IsLocalParabolicHolder α (univ : Set (E × ℝ)) (fun _ ↦ c) :=
  IsLocalParabolicHolder.const_isOpen hα isOpen_univ c

/-- The zero function belongs to `IsLocalParabolicHolder` on any open set `U ⊆ E × ℝ`. -/
theorem IsLocalParabolicHolder.zero_isOpen {α : ℝ} {U : Set (E × ℝ)} (hα : 0 < α)
    (hU : IsOpen U) :
    IsLocalParabolicHolder α U (0 : E × ℝ → F) :=
  IsLocalParabolicHolder.const_isOpen hα hU 0

/-- The zero function belongs to `IsLocalParabolicHolder` on `Set.univ`. -/
theorem IsLocalParabolicHolder.zero {α : ℝ} (hα : 0 < α) :
    IsLocalParabolicHolder α (univ : Set (E × ℝ)) (0 : E × ℝ → F) :=
  IsLocalParabolicHolder.const hα 0

/-- Intersecting the domain with an open set `V` preserves `IsLocalParabolicHolder`. -/
theorem IsLocalParabolicHolder.inter_isOpen {α : ℝ} {U V : Set (E × ℝ)} {u : E × ℝ → F}
    (hV : IsOpen V) (hu : IsLocalParabolicHolder α U u) :
    IsLocalParabolicHolder α (U ∩ V) u := by
  refine ⟨hu.1, fun p ⟨hpU, hpV⟩ ↦ ?_⟩
  obtain ⟨r₁, hr₁, a₁, ha₁, b₁, hb₁, hsub₁, hnhds₁, hu₁⟩ := hu.2 p hpU
  have hmem : V ∈ nhds p := hV.mem_nhds hpV
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨s₁, hs₁, s₂, hs₂, hprod⟩ := hmem
  obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨δ, hδ, htball⟩ := Metric.mem_nhds_iff.mp hs₂
  let r := min r₁ r₂
  let a := max a₁ (p.2 - δ / 2)
  let b := min b₁ (p.2 + δ / 2)
  refine ⟨r, lt_min hr₁ hr₂, a, max_lt ha₁ (by linarith), b, le_min hb₁ (by linarith),
    ?_, ?_, ?_⟩
  · refine subset_inter ?_ ?_
    · exact (prod_mono (Metric.ball_subset_ball (min_le_left _ _))
        (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).trans hsub₁
    · refine (prod_mono ((Metric.ball_subset_ball (min_le_right _ _)).trans hball) ?_).trans hprod
      intro t ht
      apply htball
      rw [Metric.mem_ball, Real.dist_eq]
      have hta : p.2 - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
      have htb : t ≤ p.2 + δ / 2 := ht.2.trans (min_le_right _ _)
      cases abs_cases (t - p.2) <;> linarith
  · have hQ₁ : Metric.ball p.1 r₁ ×ˢ Icc a₁ b₁ ∈ nhdsWithin p (U ∩ V) :=
      nhdsWithin_mono p inter_subset_left hnhds₁
    have hO : Metric.ball p.1 r ×ˢ Ioo (p.2 - δ / 2) (p.2 + δ / 2) ∈ nhdsWithin p (U ∩ V) := by
      refine nhdsWithin_le_nhds ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 (lt_min hr₁ hr₂))
        (Ioo_mem_nhds (by linarith) (by linarith))
    refine Filter.mem_of_superset (Filter.inter_mem hQ₁ hO) ?_
    rintro ⟨y, t⟩ ⟨⟨_, ht₁⟩, ⟨hyr, ht₂⟩⟩
    exact ⟨hyr, max_le ht₁.1 ht₂.1.le, le_min ht₁.2 ht₂.2.le⟩
  · exact hu₁.mono (Metric.ball_subset_ball (min_le_left _ _))
      (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))

/-- Restriction of `IsLocalParabolicHolder` to an open subset `V ⊆ U`. -/
theorem IsLocalParabolicHolder.mono_isOpen {α : ℝ} {U V : Set (E × ℝ)} {u : E × ℝ → F}
    (hV : IsOpen V) (hVU : V ⊆ U) (hu : IsLocalParabolicHolder α U u) :
    IsLocalParabolicHolder α V u := by
  simpa only [inter_eq_right.mpr hVU] using hu.inter_isOpen hV

end PublicAlgebra

end AlgebraAndMono

section Symmetries

universe u v w

private def precompMultilinearLIE {E : Type u} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : E ≃ₗᵢ[ℝ] E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) G ≃ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) G :=
  { toLinearEquiv :=
      { toFun := fun M ↦
          M.compContinuousLinearMap fun _ ↦ Q.toLinearIsometry.toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by ext m; simp
        map_smul' := fun c M ↦ by ext m; simp
        invFun := fun M ↦
          M.compContinuousLinearMap fun _ ↦ Q.symm.toLinearIsometry.toContinuousLinearMap
        left_inv := fun M ↦ by
          ext m; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          congr 1; ext i; simp
        right_inv := fun M ↦ by
          ext m; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          congr 1; ext i; simp }
    norm_map' := fun M ↦ by
      have hle : ∀ (R : E ≃ₗᵢ[ℝ] E) (N : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) G),
          ‖N.compContinuousLinearMap fun _ ↦ R.toLinearIsometry.toContinuousLinearMap‖ ≤ ‖N‖ := by
        intro R N
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg N) fun m ↦ ?_
        simpa [Fin.prod_univ_two] using N.le_opNorm (fun i ↦ R (m i))
      refine le_antisymm (hle Q M) ?_
      calc
        ‖M‖ = ‖(M.compContinuousLinearMap fun _ ↦ Q.toLinearIsometry.toContinuousLinearMap)
            |>.compContinuousLinearMap fun _ ↦ Q.symm.toLinearIsometry.toContinuousLinearMap‖ := by
          congr 1; ext m; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          congr 1; ext i; simp
        _ ≤ _ := hle Q.symm _ }

private lemma norm_precomp_lie_le {E : Type u} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] G) :
    ‖A.comp Q.toLinearIsometry.toContinuousLinearMap‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  simpa using A.le_opNorm (Q x)

private lemma isParabolicHolderOnAux_comp_add_right {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (x₀ : E) (t₀ : ℝ) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u : E × ℝ → G},
      isParabolicHolderOnAux.{u, w} k α S T u →
        isParabolicHolderOnAux.{u, w} k α ((· + x₀) ⁻¹' S) ((· + t₀) ⁻¹' T)
          (fun p ↦ u (p.1 + x₀, p.2 + t₀)) := by
  induction k with
  | zero =>
    rintro α G _ _ S T u (⟨h0, h1, C, hC0, hC⟩ | ⟨h0, hd, ⟨Ct, hCt0, hCt⟩,
      ⟨Cxx, hCxx0, hCxx⟩, ⟨Cxt, hCxt0, hCxt⟩⟩)
    · refine Or.inl ⟨h0, h1, C, hC0, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      simpa only [add_sub_add_right_eq_sub] using hC (x₁ + x₀) hx₁ (x₂ + x₀) hx₂ (t₁ + t₀) ht₁
        (t₂ + t₀) ht₂
    · refine Or.inr ⟨h0, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht
        exact DifferentiableAt.comp (g := fun z ↦ u (z, t + t₀)) x
          (hd (x + x₀) hx (t + t₀) ht) (differentiableAt_fun_id.add_const x₀)
      · refine ⟨Ct, hCt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        simpa only [add_sub_add_right_eq_sub] using hCt (x + x₀) hx (t₁ + t₀) ht₁ (t₂ + t₀) ht₂
      · refine ⟨Cxx, hCxx0, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        have hf1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ u (z, t + t₀)) (x := x₁) x₀
        have hf2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ u (z, t + t₀)) (x := x₂) x₀
        dsimp only
        rw [hf1, hf2]
        simpa only [add_sub_add_right_eq_sub] using hCxx (t + t₀) ht (x₁ + x₀) hx₁ (x₂ + x₀) hx₂
      · refine ⟨Cxt, hCxt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        have hf1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ u (z, t₁ + t₀)) (x := x) x₀
        have hf2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ u (z, t₂ + t₀)) (x := x) x₀
        dsimp only
        rw [hf1, hf2]
        simpa only [add_sub_add_right_eq_sub] using hCxt (x + x₀) hx (t₁ + t₀) ht₁ (t₂ + t₀) ht₂
  | succ k ih =>
    rintro α G _ _ S T u ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    refine ⟨fun p ↦ ut (p.1 + x₀, p.2 + t₀), ?_, ?_, ?_, ih ih₁, ?_⟩
    · intro x hx t ht
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ + t₀) 1 t := by
        simpa using (hasDerivAt_id t).add_const t₀
      have h1 := (hut (x + x₀) hx (t + t₀) ht).scomp (s := (· + t₀) ⁻¹' T) t
        hlin.hasDerivWithinAt (fun τ hτ ↦ hτ)
      simpa [Function.comp_def] using h1
    · intro t ht
      exact (hcd (t + t₀) ht).comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy ↦ hy)
    · intro x hx t ht
      refine ⟨DifferentiableAt.comp (g := fun z ↦ u (z, t + t₀)) x
        (hd (x + x₀) hx (t + t₀) ht).1 (differentiableAt_fun_id.add_const x₀), ?_⟩
      have hfeq : fderiv ℝ (fun y ↦ u (y + x₀, t + t₀)) =
          fun y ↦ fderiv ℝ (fun z ↦ u (z, t + t₀)) (y + x₀) := by
        funext y
        exact fderiv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ u (z, t + t₀)) (x := y) x₀
      rw [hfeq]
      exact DifferentiableAt.comp (g := fderiv ℝ (fun z ↦ u (z, t + t₀))) x
        (hd (x + x₀) hx (t + t₀) ht).2 (differentiableAt_fun_id.add_const x₀)
    · have hiter : (fun p : E × ℝ ↦ iteratedFDeriv ℝ 2 (fun y ↦ u (y + x₀, p.2 + t₀)) p.1) =
          fun p ↦ iteratedFDeriv ℝ 2 (fun y ↦ u (y, p.2 + t₀)) (p.1 + x₀) := by
        funext p
        exact iteratedFDeriv_comp_add_right (f := fun z ↦ u (z, p.2 + t₀)) 2 x₀ p.1
      rw [hiter]
      exact ih ih₂

private lemma isParabolicHolderOnAux_comp_lie_fst {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (Q : E ≃ₗᵢ[ℝ] E) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u : E × ℝ → G},
      isParabolicHolderOnAux.{u, w} k α S T u →
        isParabolicHolderOnAux.{u, w} k α (Q ⁻¹' S) T (fun p ↦ u (Q p.1, p.2)) := by
  induction k with
  | zero =>
    rintro α G _ _ S T u (⟨h0, h1, C, hC0, hC⟩ | ⟨h0, hd, ⟨Ct, hCt0, hCt⟩,
      ⟨Cxx, hCxx0, hCxx⟩, ⟨Cxt, hCxt0, hCxt⟩⟩)
    · refine Or.inl ⟨h0, h1, C, hC0, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have hQ : ‖Q x₁ - Q x₂‖ = ‖x₁ - x₂‖ := by rw [← map_sub, Q.norm_map]
      simpa only [← hQ] using hC (Q x₁) hx₁ (Q x₂) hx₂ t₁ ht₁ t₂ ht₂
    · refine Or.inr ⟨h0, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht
        exact (Q.toContinuousLinearEquiv.comp_right_differentiableAt_iff
          (f := fun z ↦ u (z, t))).mpr (hd (Q x) hx t ht)
      · exact ⟨Ct, hCt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ hCt (Q x) hx t₁ ht₁ t₂ ht₂⟩
      · refine ⟨Cxx, hCxx0, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        have hf1 : fderiv ℝ (fun y ↦ u (Q y, t)) x₁ =
            (fderiv ℝ (fun z ↦ u (z, t)) (Q x₁)).comp Q.toLinearIsometry.toContinuousLinearMap :=
          Q.toContinuousLinearEquiv.comp_right_fderiv (f := fun z ↦ u (z, t)) (x := x₁)
        have hf2 : fderiv ℝ (fun y ↦ u (Q y, t)) x₂ =
            (fderiv ℝ (fun z ↦ u (z, t)) (Q x₂)).comp Q.toLinearIsometry.toContinuousLinearMap :=
          Q.toContinuousLinearEquiv.comp_right_fderiv (f := fun z ↦ u (z, t)) (x := x₂)
        dsimp only
        rw [hf1, hf2, ← ContinuousLinearMap.sub_comp]
        have hQ : ‖Q x₁ - Q x₂‖ = ‖x₁ - x₂‖ := by rw [← map_sub, Q.norm_map]
        have hbound := hCxx t ht (Q x₁) hx₁ (Q x₂) hx₂
        rw [hQ] at hbound
        exact (norm_precomp_lie_le Q _).trans hbound
      · refine ⟨Cxt, hCxt0, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        have hf1 : fderiv ℝ (fun y ↦ u (Q y, t₁)) x =
            (fderiv ℝ (fun z ↦ u (z, t₁)) (Q x)).comp Q.toLinearIsometry.toContinuousLinearMap :=
          Q.toContinuousLinearEquiv.comp_right_fderiv (f := fun z ↦ u (z, t₁)) (x := x)
        have hf2 : fderiv ℝ (fun y ↦ u (Q y, t₂)) x =
            (fderiv ℝ (fun z ↦ u (z, t₂)) (Q x)).comp Q.toLinearIsometry.toContinuousLinearMap :=
          Q.toContinuousLinearEquiv.comp_right_fderiv (f := fun z ↦ u (z, t₂)) (x := x)
        dsimp only
        rw [hf1, hf2, ← ContinuousLinearMap.sub_comp]
        exact (norm_precomp_lie_le Q _).trans (hCxt (Q x) hx t₁ ht₁ t₂ ht₂)
  | succ k ih =>
    rintro α G _ _ S T u ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    refine ⟨fun p ↦ ut (Q p.1, p.2), ?_, ?_, ?_, ih ih₁, ?_⟩
    · exact fun x hx t ht ↦ hut (Q x) hx t ht
    · intro t ht
      exact (hcd t ht).comp Q.contDiff.contDiffOn (fun y hy ↦ hy)
    · intro x hx t ht
      refine ⟨(Q.toContinuousLinearEquiv.comp_right_differentiableAt_iff
        (f := fun z ↦ u (z, t))).mpr (hd (Q x) hx t ht).1, ?_⟩
      let clmR : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
        ContinuousLinearMap.compL ℝ E E G |>.flip Q.toLinearIsometry.toContinuousLinearMap
      have hfeq : fderiv ℝ (fun y ↦ u (Q y, t)) =
          fun y ↦ clmR (fderiv ℝ (fun z ↦ u (z, t)) (Q y)) := by
        funext y
        exact Q.toContinuousLinearEquiv.comp_right_fderiv (f := fun z ↦ u (z, t)) (x := y)
      rw [hfeq]
      exact clmR.differentiableAt.comp x
        (DifferentiableAt.comp (g := fderiv ℝ (fun z ↦ u (z, t))) x
          (hd (Q x) hx t ht).2 Q.differentiableAt)
    · have hiter : (fun p : E × ℝ ↦ iteratedFDeriv ℝ 2 (fun y ↦ u (Q y, p.2)) p.1) =
          fun p ↦ precompMultilinearLIE Q
            (iteratedFDeriv ℝ 2 (fun z ↦ u (z, p.2)) (Q p.1)) := by
        funext p; apply ContinuousMultilinearMap.ext; intro m
        have h := Q.toContinuousLinearEquiv.iteratedFDeriv_comp_right
          (fun z ↦ u (z, p.2)) p.1 2
        exact DFunLike.congr_fun h m
      rw [hiter]
      exact (isParabolicHolderOnAux_comp_lie k (α - 1) (precompMultilinearLIE Q)).mpr (ih ih₂)

private lemma isParabolicHolderOnAux_parabolicScale {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ {α : ℝ} {G : Type (max u w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {S : Set E} {T : Set ℝ} {u : E × ℝ → G},
      isParabolicHolderOnAux.{u, w} k α S T u →
        isParabolicHolderOnAux.{u, w} k α ((r • ·) ⁻¹' S) ((r ^ 2 * ·) ⁻¹' T)
          (fun p ↦ u (r • p.1, r ^ 2 * p.2)) := by
  induction k with
  | zero =>
    rintro α G _ _ S T u (⟨h0, h1, C, hC0, hC⟩ | ⟨h0, hd, ⟨Ct, hCt0, hCt⟩,
      ⟨Cxx, hCxx0, hCxx⟩, ⟨Cxt, hCxt0, hCxt⟩⟩)
    · refine Or.inl ⟨h0, h1, C * r ^ (2 * α), by positivity,
        fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have hdist : ‖r • x₁ - r • x₂‖ + |r ^ 2 * t₁ - r ^ 2 * t₂| ^ (1 / 2 : ℝ) =
          r * (‖x₁ - x₂‖ + |t₁ - t₂| ^ (1 / 2 : ℝ)) := by
        have ht : |r ^ 2 * t₁ - r ^ 2 * t₂| ^ (1 / 2 : ℝ) = r * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
          rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hr),
            Real.mul_rpow (sq_nonneg r) (abs_nonneg _), ← Real.rpow_natCast r 2,
            ← Real.rpow_mul hr.le]
          norm_num
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ht, mul_add]
      calc
        ‖u (r • x₁, r ^ 2 * t₁) - u (r • x₂, r ^ 2 * t₂)‖
            ≤ C * (‖r • x₁ - r • x₂‖ + |r ^ 2 * t₁ - r ^ 2 * t₂| ^ (1 / 2 : ℝ)) ^ (2 * α) :=
            hC _ hx₁ _ hx₂ _ ht₁ _ ht₂
        _ = C * r ^ (2 * α) * (‖x₁ - x₂‖ + |t₁ - t₂| ^ (1 / 2 : ℝ)) ^ (2 * α) := by
            rw [hdist, Real.mul_rpow hr.le (by positivity)]; ring
    · refine Or.inr ⟨h0, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht
        exact DifferentiableAt.comp (g := fun z ↦ u (z, r ^ 2 * t)) x
          (hd (r • x) hx (r ^ 2 * t) ht) (differentiableAt_fun_id.const_smul r)
      · refine ⟨Ct * (r ^ 2) ^ α, by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        calc
          ‖u (r • x, r ^ 2 * t₁) - u (r • x, r ^ 2 * t₂)‖
              ≤ Ct * |r ^ 2 * t₁ - r ^ 2 * t₂| ^ α := hCt _ hx _ ht₁ _ ht₂
          _ = Ct * (r ^ 2) ^ α * |t₁ - t₂| ^ α := by
              rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hr),
                Real.mul_rpow (sq_nonneg r) (abs_nonneg _)]; ring
      · refine ⟨r * Cxx * r ^ (2 * α - 1), by positivity, fun t ht x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        have hf1 := fderiv_comp_smul (𝕜 := ℝ) (f := fun z ↦ u (z, r ^ 2 * t)) (x := x₁) r
        have hf2 := fderiv_comp_smul (𝕜 := ℝ) (f := fun z ↦ u (z, r ^ 2 * t)) (x := x₂) r
        dsimp only
        rw [hf1, hf2, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        calc
          r * ‖fderiv ℝ (fun z ↦ u (z, r ^ 2 * t)) (r • x₁) -
              fderiv ℝ (fun z ↦ u (z, r ^ 2 * t)) (r • x₂)‖
              ≤ r * (Cxx * ‖r • x₁ - r • x₂‖ ^ (2 * α - 1)) :=
              mul_le_mul_of_nonneg_left (hCxx _ ht _ hx₁ _ hx₂) hr.le
          _ = r * Cxx * r ^ (2 * α - 1) * ‖x₁ - x₂‖ ^ (2 * α - 1) := by
              rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
                Real.mul_rpow hr.le (norm_nonneg _)]; ring
      · refine ⟨r * Cxt * (r ^ 2) ^ (α - 1 / 2), by positivity, fun x hx t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        have hf1 := fderiv_comp_smul (𝕜 := ℝ) (f := fun z ↦ u (z, r ^ 2 * t₁)) (x := x) r
        have hf2 := fderiv_comp_smul (𝕜 := ℝ) (f := fun z ↦ u (z, r ^ 2 * t₂)) (x := x) r
        dsimp only
        rw [hf1, hf2, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        calc
          r * ‖fderiv ℝ (fun z ↦ u (z, r ^ 2 * t₁)) (r • x) -
              fderiv ℝ (fun z ↦ u (z, r ^ 2 * t₂)) (r • x)‖
              ≤ r * (Cxt * |r ^ 2 * t₁ - r ^ 2 * t₂| ^ (α - 1 / 2)) :=
              mul_le_mul_of_nonneg_left (hCxt _ hx _ ht₁ _ ht₂) hr.le
          _ = r * Cxt * (r ^ 2) ^ (α - 1 / 2) * |t₁ - t₂| ^ (α - 1 / 2) := by
              rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hr),
                Real.mul_rpow (sq_nonneg r) (abs_nonneg _)]; ring
  | succ k ih =>
    rintro α G _ _ S T u ⟨ut, hut, hcd, hd, ih₁, ih₂⟩
    refine ⟨fun p ↦ (r ^ 2) • ut (r • p.1, r ^ 2 * p.2), ?_, ?_, ?_,
      isParabolicHolderOnAux_smul k (r ^ 2) (ih ih₁), ?_⟩
    · intro x hx t ht
      have hlin : HasDerivAt (fun τ : ℝ ↦ r ^ 2 * τ) (r ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (r ^ 2)
      exact (hut (r • x) hx (r ^ 2 * t) ht).scomp t hlin.hasDerivWithinAt (fun τ hτ ↦ hτ)
    · intro t ht
      exact (hcd (r ^ 2 * t) ht).comp (contDiff_const.smul contDiff_id).contDiffOn (fun y hy ↦ hy)
    · intro x hx t ht
      refine ⟨DifferentiableAt.comp (g := fun z ↦ u (z, r ^ 2 * t)) x
        (hd (r • x) hx (r ^ 2 * t) ht).1 (differentiableAt_fun_id.const_smul r), ?_⟩
      have hfeq : fderiv ℝ (fun y ↦ u (r • y, r ^ 2 * t)) =
          fun y ↦ r • fderiv ℝ (fun z ↦ u (z, r ^ 2 * t)) (r • y) := by
        funext y
        exact fderiv_comp_smul (𝕜 := ℝ) (f := fun z ↦ u (z, r ^ 2 * t)) (x := y) r
      rw [hfeq]
      exact (DifferentiableAt.comp (g := fderiv ℝ (fun z ↦ u (z, r ^ 2 * t))) x
        (hd (r • x) hx (r ^ 2 * t) ht).2 (differentiableAt_fun_id.const_smul r)).const_smul r
    · have hiter : (fun p : E × ℝ ↦ iteratedFDeriv ℝ 2 (fun y ↦ u (r • y, r ^ 2 * p.2)) p.1) =
          fun p ↦ (r ^ 2) • iteratedFDeriv ℝ 2 (fun z ↦ u (z, r ^ 2 * p.2)) (r • p.1) := by
        funext p
        exact TauCeti.iteratedFDeriv_comp_const_smul_apply (fun z ↦ u (z, r ^ 2 * p.2)) r p.1 2
      rw [hiter]
      exact isParabolicHolderOnAux_smul k (r ^ 2) (ih ih₂)

section PublicSymmetries

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Space-time translation invariance of `IsParabolicHolderOn`. -/
theorem IsParabolicHolderOn.comp_add_right {α : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (x₀ : E) (t₀ : ℝ) (hu : IsParabolicHolderOn α S T u) :
    IsParabolicHolderOn α ((· + x₀) ⁻¹' S) ((· + t₀) ⁻¹' T)
      (fun p ↦ u (p.1 + x₀, p.2 + t₀)) :=
  isParabolicHolderOnAux_comp_add_right ⌈α - 1⌉₊ x₀ t₀ hu

/-- Space-time translation invariance of `IsParabolicHolderOn` on `Set.univ ×ˢ Set.univ`. -/
theorem IsParabolicHolderOn.comp_add_right_univ {α : ℝ} {u : E × ℝ → F}
    (x₀ : E) (t₀ : ℝ) (hu : IsParabolicHolderOn α univ univ u) :
    IsParabolicHolderOn α univ univ (fun p ↦ u (p.1 + x₀, p.2 + t₀)) :=
  hu.comp_add_right x₀ t₀

/-- Spatial linear-isometry invariance of `IsParabolicHolderOn`. -/
theorem IsParabolicHolderOn.comp_linearIsometryEquiv_fst {α : ℝ} {S : Set E} {T : Set ℝ}
    {u : E × ℝ → F} (Q : E ≃ₗᵢ[ℝ] E) (hu : IsParabolicHolderOn α S T u) :
    IsParabolicHolderOn α (Q ⁻¹' S) T (fun p ↦ u (Q p.1, p.2)) :=
  isParabolicHolderOnAux_comp_lie_fst ⌈α - 1⌉₊ Q hu

/-- Spatial linear-isometry invariance of `IsParabolicHolderOn` on `Set.univ ×ˢ Set.univ`. -/
theorem IsParabolicHolderOn.comp_linearIsometryEquiv_fst_univ {α : ℝ} {u : E × ℝ → F}
    (Q : E ≃ₗᵢ[ℝ] E) (hu : IsParabolicHolderOn α univ univ u) :
    IsParabolicHolderOn α univ univ (fun p ↦ u (Q p.1, p.2)) :=
  hu.comp_linearIsometryEquiv_fst Q

/-- Parabolic scaling invariance `(x, t) ↦ (r • x, r ^ 2 * t)` (`r > 0`) for
`IsParabolicHolderOn`. -/
theorem IsParabolicHolderOn.parabolicScale {α r : ℝ} {S : Set E} {T : Set ℝ} {u : E × ℝ → F}
    (hr : 0 < r) (hu : IsParabolicHolderOn α S T u) :
    IsParabolicHolderOn α ((r • ·) ⁻¹' S) ((r ^ 2 * ·) ⁻¹' T)
      (fun p ↦ u (r • p.1, r ^ 2 * p.2)) :=
  isParabolicHolderOnAux_parabolicScale ⌈α - 1⌉₊ hr hu

/-- Parabolic scaling invariance of `IsParabolicHolderOn` on `Set.univ ×ˢ Set.univ`. -/
theorem IsParabolicHolderOn.parabolicScale_univ {α r : ℝ} {u : E × ℝ → F}
    (hr : 0 < r) (hu : IsParabolicHolderOn α univ univ u) :
    IsParabolicHolderOn α univ univ (fun p ↦ u (r • p.1, r ^ 2 * p.2)) :=
  hu.parabolicScale hr

/-- Space-time translation invariance of `IsLocalParabolicHolder`. -/
theorem IsLocalParabolicHolder.comp_add_right {α : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F}
    (x₀ : E) (t₀ : ℝ) (hu : IsLocalParabolicHolder α U u) :
    IsLocalParabolicHolder α {p | (p.1 + x₀, p.2 + t₀) ∈ U}
      (fun p ↦ u (p.1 + x₀, p.2 + t₀)) := by
  refine ⟨hu.1, fun p hp ↦ ?_⟩
  obtain ⟨r, hr, a, ha, b, hb, hsub, hnhds, h⟩ := hu.2 (p.1 + x₀, p.2 + t₀) hp
  have hpreS : Metric.ball p.1 r ⊆ (· + x₀) ⁻¹' Metric.ball (p.1 + x₀) r := by
    intro y hy
    simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
  have hpreT : Icc (a - t₀) (b - t₀) ⊆ (· + t₀) ⁻¹' Icc a b := by
    rintro t ⟨ht1, ht2⟩; exact ⟨by linarith, by linarith⟩
  refine ⟨r, hr, a - t₀, by linarith, b - t₀, by linarith, ?_, ?_,
    (h.comp_add_right x₀ t₀).mono hpreS hpreT⟩
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact hsub ⟨hpreS hy, hpreT ht⟩
  · let φ : E × ℝ → E × ℝ := fun q ↦ (q.1 + x₀, q.2 + t₀)
    have hcont : Continuous φ := (continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const)
    have htend : Filter.Tendsto φ (nhdsWithin p (φ ⁻¹' U)) (nhdsWithin (φ p) U) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin⟩
    refine Filter.mem_of_superset (htend hnhds) ?_
    rintro ⟨y, t⟩ ⟨hy, ht1, ht2⟩
    refine ⟨?_, by linarith, by linarith⟩
    simpa [φ, Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy

/-- Spatial linear-isometry invariance of `IsLocalParabolicHolder`. -/
theorem IsLocalParabolicHolder.comp_linearIsometryEquiv_fst {α : ℝ} {U : Set (E × ℝ)}
    {u : E × ℝ → F} (Q : E ≃ₗᵢ[ℝ] E) (hu : IsLocalParabolicHolder α U u) :
    IsLocalParabolicHolder α {p | (Q p.1, p.2) ∈ U} (fun p ↦ u (Q p.1, p.2)) := by
  refine ⟨hu.1, fun p hp ↦ ?_⟩
  obtain ⟨r, hr, a, ha, b, hb, hsub, hnhds, h⟩ := hu.2 (Q p.1, p.2) hp
  have hpreS : Metric.ball p.1 r ⊆ Q ⁻¹' Metric.ball (Q p.1) r := by
    intro y hy
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm, ← map_sub, Q.norm_map, ← dist_eq_norm]
    exact hy
  refine ⟨r, hr, a, ha, b, hb, ?_, ?_, (h.comp_linearIsometryEquiv_fst Q).mono hpreS Subset.rfl⟩
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact hsub ⟨hpreS hy, ht⟩
  · let φ : E × ℝ → E × ℝ := fun q ↦ (Q q.1, q.2)
    have hcont : Continuous φ := (Q.continuous.comp continuous_fst).prodMk continuous_snd
    have htend : Filter.Tendsto φ (nhdsWithin p (φ ⁻¹' U)) (nhdsWithin (φ p) U) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin⟩
    refine Filter.mem_of_superset (htend hnhds) ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    refine ⟨?_, ht⟩
    simpa [φ, Metric.mem_ball, dist_eq_norm, ← map_sub, Q.norm_map] using hy

/-- Parabolic scaling invariance `(x, t) ↦ (r • x, r ^ 2 * t)` (`r > 0`) for
`IsLocalParabolicHolder`. -/
theorem IsLocalParabolicHolder.parabolicScale {α r : ℝ} {U : Set (E × ℝ)} {u : E × ℝ → F}
    (hr : 0 < r) (hu : IsLocalParabolicHolder α U u) :
    IsLocalParabolicHolder α {p | (r • p.1, r ^ 2 * p.2) ∈ U}
      (fun p ↦ u (r • p.1, r ^ 2 * p.2)) := by
  refine ⟨hu.1, fun p hp ↦ ?_⟩
  obtain ⟨R, hR, a, ha, b, hb, hsub, hnhds, h⟩ := hu.2 (r • p.1, r ^ 2 * p.2) hp
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpreS : Metric.ball p.1 (R / r) ⊆ (r • ·) ⁻¹' Metric.ball (r • p.1) R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hr] at hy
    simpa [Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_comm] using hy
  have hpreT : Icc (a / r ^ 2) (b / r ^ 2) ⊆ (r ^ 2 * ·) ⁻¹' Icc a b := by
    rintro t ⟨ht1, ht2⟩
    rw [div_le_iff₀ hr2] at ht1
    rw [le_div_iff₀ hr2] at ht2
    exact ⟨by linarith, by linarith⟩
  refine ⟨R / r, div_pos hR hr, (a / r ^ 2), (div_lt_iff₀ hr2).mpr (by linarith),
    (b / r ^ 2), (le_div_iff₀ hr2).mpr (by linarith), ?_, ?_,
    (h.parabolicScale hr).mono hpreS hpreT⟩
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact hsub ⟨hpreS hy, hpreT ht⟩
  · let φ : E × ℝ → E × ℝ := fun q ↦ (r • q.1, r ^ 2 * q.2)
    have hcont : Continuous φ := (continuous_const.smul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)
    have htend : Filter.Tendsto φ (nhdsWithin p (φ ⁻¹' U)) (nhdsWithin (φ p) U) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin⟩
    refine Filter.mem_of_superset (htend hnhds) ?_
    rintro ⟨y, t⟩ ⟨hy, ht1, ht2⟩
    refine ⟨?_, (div_le_iff₀ hr2).mpr (by linarith), (le_div_iff₀ hr2).mpr (by linarith)⟩
    have hy' : ‖r • y - r • p.1‖ < R := by simpa [φ, Metric.mem_ball, dist_eq_norm] using hy
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hy'
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hr]
    linarith

end PublicSymmetries

end Symmetries

end ParabolicHolder
